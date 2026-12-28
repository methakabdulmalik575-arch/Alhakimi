"""Alhakimi100 V1.6.2 — BingX RSI-6 alerts with guarded optional execution.
Continuous mode requires a persistent Linux host and a private state directory.
"""
import argparse
import asyncio
import gzip
import hashlib
import hmac
import io
import json
import logging
import math
import os
import signal
import sqlite3
import time
import uuid
from collections import Counter
from dataclasses import dataclass, field
from datetime import datetime, timezone, timedelta
from decimal import Decimal, ROUND_DOWN, ROUND_UP, localcontext
from pathlib import Path

import aiohttp

try:
    from PIL import Image, ImageDraw, ImageFont
    PILLOW_AVAILABLE = True
except ImportError:  # pragma: no cover - the workflow installs Pillow
    Image = ImageDraw = ImageFont = None
    PILLOW_AVAILABLE = False

API = 'https://open-api.bingx.com'
WS = 'wss://open-api-swap.bingx.com/swap-market'
VERSION = '1.6.2'
NETWORK_RETRY_LIMIT = 5
NETWORK_RETRY_MAX_DELAY = 30
# Pre-order checks may be repeated after a temporary private-API failure.
# The order-creation request itself is deliberately never retried.
TRADE_PREFLIGHT_RETRY_LIMIT = 5
TRADE_PREFLIGHT_MAX_DELAY = 16
# Connection failures are transport errors, not exchange/order decisions.
# Retry only those errors; HTTP/API rejections must still surface normally.
TRANSIENT_NETWORK_ERRORS = (
    aiohttp.ClientConnectionError,
    aiohttp.ClientPayloadError,
    asyncio.TimeoutError,
    asyncio.IncompleteReadError,
    ConnectionError,
    OSError,
)
H = 3_600_000
# 1H RSI-6 gates for the approved development strategy.
# The direct live-threshold path is intentionally unchanged.  The independent
# closed-candle RS-deceleration path has its own, wider RSI gates.
LONG_MAX, SHORT_MIN = 1.40, 99.37
DECELERATION_LONG_MAX, DECELERATION_SHORT_MIN = 2.00, 98.60
DECELERATION_D1_MIN = 40.0
DECELERATION_D2_MIN = 60.0
DECELERATION_G3_MAX = 20.0
FRAMES = {'1h': (H, LONG_MAX, SHORT_MIN),
          '1d': (24*H, 5.0, 96.0)}
REPORT_PERIOD = 20*H
REPORT_MINUTE = 60_000
REPORT_LEVERAGE = Decimal(20)
REPORT_ENTRY_MARGIN_USDT = Decimal('1')
REPORT_EARLY_MS = 30*REPORT_MINUTE
REPORT_FREEZE_MS = 5*REPORT_MINUTE
REPORT_SEND_RESERVE_MS = 90_000
SIGNAL_IMAGE_SIZE = (1080, 1350)
REPORT_IMAGE_WIDTH = 1080
REPORT_ROWS_PER_PAGE = 8
IMAGE_PNG_COMPRESS_LEVEL = 6
BTC_PERIOD = 6*H
BTC_FRESH_MS = 15_000
BTC_TOPIC = 'BTC-USDT@kline_6h'
TZ = timezone(timedelta(hours=3))
HISTORY, MIN_HISTORY, MIN_AGE_DAYS, GROUP = 250, 100, 7, 25
FRESH_MS, BOUNDARY_GRACE_MS = 90_000, 3000
STRICT = os.getenv('STRICT_BOUNDARY', '0') == '1'
SAMPLE = os.getenv('SCAN_SAMPLE', '0') == '1'
EXCLUDED = {s+'-USDT' for s in 'ICEBERG NAIWA BTR CLANKER ALM AWE SWARMS STRN'.split()}
logging.basicConfig(level=logging.INFO, format='%(asctime)s %(message)s')
log = logging.getLogger('Alhakimi100')


LIVE_API_URLS = {'https://open-api.bingx.com', 'https://open-api-vst.bingx.com'}
TRADE_ORDER_PATH = '/openApi/swap/v2/trade/order'
TRADE_ORDER_DETAILS_PATH = '/openApi/swap/v2/trade/order'
TRADE_POSITIONS_PATH = '/openApi/swap/v2/user/positions'
TRADE_CONTRACTS_PATH = '/openApi/swap/v2/quote/contracts'
TRADE_LEVERAGE_PATH = '/openApi/swap/v2/trade/leverage'
TRADE_MARGIN_PATH = '/openApi/swap/v2/trade/marginType'
TRADE_POSITION_MODE_PATH = '/openApi/swap/v1/positionSide/dual'
TRADE_CLOSE_ALL_PATH = '/openApi/swap/v2/trade/closeAllPositions'
TRADE_CANCEL_ALL_PATH = '/openApi/swap/v2/trade/allOpenOrders'


def env_decimal(name, default):
    try:
        value = Decimal(os.getenv(name, str(default)))
    except (ArithmeticError, TypeError, ValueError):
        raise ValueError(f'invalid {name}') from None
    if not value.is_finite() or value <= 0:
        raise ValueError(f'invalid {name}')
    return value


def quantize_trade(value, places, rounding=ROUND_DOWN):
    places = int(places)
    if places < 0 or places > 18:
        raise ValueError('invalid exchange precision')
    quantum = Decimal(1).scaleb(-places)
    return Decimal(value).quantize(quantum, rounding=rounding)


def trade_quantity(margin, leverage, price, quantity_precision, min_quantity, min_usdt):
    """Return a contract quantity only when exchange minimums are satisfied."""
    margin, leverage, price = map(Decimal, (margin, leverage, price))
    if not all(v.is_finite() and v > 0 for v in (margin, leverage, price)):
        raise ValueError('invalid trade sizing')
    raw = margin * leverage / price
    quantity = quantize_trade(raw, quantity_precision, ROUND_DOWN)
    notional = quantity * price
    if quantity < Decimal(str(min_quantity)) or notional < Decimal(str(min_usdt)):
        raise ValueError('trade below BingX minimum order')
    return quantity


def trade_take_profit(entry, quantity, margin, profit_percent, direction, price_precision):
    """Convert profit-on-margin into a market TP trigger price."""
    entry, quantity, margin = map(Decimal, (entry, quantity, margin))
    profit_percent = Decimal(str(profit_percent)) / Decimal(100)
    if not all(v.is_finite() and v > 0 for v in (entry, quantity, margin, profit_percent)):
        raise ValueError('invalid take-profit sizing')
    target_profit = margin * profit_percent
    price_delta = target_profit / quantity
    if direction == 'LONG':
        return quantize_trade(entry + price_delta, price_precision, ROUND_UP)
    if direction == 'SHORT':
        return quantize_trade(entry - price_delta, price_precision, ROUND_DOWN)
    raise ValueError('invalid trade direction')


def trade_client_order_id(signal_id):
    """Stable, <=40-character id used to reconcile an uncertain request."""
    return 'ak' + hashlib.sha256(str(signal_id).encode()).hexdigest()[:30]


def classify_trade_positions(positions, bot_position_symbols, inflight_symbols):
    """Separate account positions from the bot's tracked positions.

    BingX returns account-level positions, so manual positions are identified
    only when their symbol is not currently owned or reserved by this bot.
    A manual position on a symbol already used by the bot is intentionally not
    treated as independent; the executor must never merge that symbol again.
    """
    current = set()
    for position in positions or ():
        try:
            if abs(float(position.get('positionAmt') or 0)) > 0 and position.get('symbol'):
                current.add(position['symbol'])
        except (AttributeError,TypeError,ValueError):
            continue
    bot_active = current & set(bot_position_symbols)
    inflight = set(inflight_symbols)
    manual = current - bot_active - inflight
    bot_slots = bot_active | inflight
    return current,bot_active,manual,bot_slots


def now_ms():
    return time.time_ns() // 1_000_000


def hour():
    return now_ms() // H * H


def clock(ms):
    return datetime.fromtimestamp(ms/1000, TZ).strftime('%Y-%m-%d %H:%M:%S.%f')[:-3]


def short_clock(ms):
    return datetime.fromtimestamp(ms/1000, TZ).strftime('%H:%M:%S.%f')[:-3]


def candle_clock(ms):
    return datetime.fromtimestamp(ms/1000, TZ).strftime('%I:%M %p')


def report_price_text(value):
    """Format a report price without losing useful small-coin decimals."""
    value = Decimal(format(Decimal(str(value)), '.15g'))
    text = format(value.normalize(), 'f')
    return text.rstrip('0').rstrip('.') if '.' in text else text


def performance_price_fields(row):
    """Recover entry/high/low prices from the stored report result.

    The report already stores the leveraged best/worst percentages. Reversing
    that calculation keeps the database schema unchanged while exposing the
    actual observed prices in the report image.
    """
    if len(row) < 8 or row[5] != 'ready':
        return None
    _, direction, best, worst, _, _, _, entry = row[:8]
    try:
        entry = Decimal(str(entry))
        best = Decimal(str(best))
        worst = Decimal(str(worst))
        scale = Decimal(100) * REPORT_LEVERAGE
        if not all(v.is_finite() for v in (entry, best, worst)) or entry <= 0:
            return None
        if direction == 'LONG':
            high = entry * (1 + best / scale)
            low = entry * (1 + worst / scale)
        elif direction == 'SHORT':
            low = entry * (1 - best / scale)
            high = entry * (1 - worst / scale)
        else:
            return None
        if not all(v.is_finite() and v > 0 for v in (high, low)) or high < low:
            return None
        return (report_price_text(entry), report_price_text(high),
                report_price_text(low))
    except (ArithmeticError, TypeError, ValueError):
        return None


def performance_dollar_fields(row):
    """Convert observed leveraged percentages into USD at the report margin.

    ``best`` and ``worst`` are already leveraged returns on margin.  The
    report therefore converts them with percentage / 100 * 1 USDT, while
    keeping positive profit and negative loss separate.  These are observed
    extrema, not a claim that the trade was actually closed at either value.
    """
    if len(row) < 6 or row[5] != 'ready':
        return None
    try:
        best = Decimal(str(row[2]))
        worst = Decimal(str(row[3]))
        hundred = Decimal(100)
        profit = max(best, Decimal(0)) * REPORT_ENTRY_MARGIN_USDT / hundred
        loss = min(worst, Decimal(0)) * REPORT_ENTRY_MARGIN_USDT / hundred
        if not all(v.is_finite() for v in (best,worst,profit,loss)):
            return None
        return profit, loss
    except (ArithmeticError, TypeError, ValueError):
        return None


def minutes(ms):
    return f'{max(0,ms)/60_000:.5f} minutes'


def format_alert(s,t,d,p,stamp,volume,btc_arrow,timeframe='1h'):
    # Snapshot of BTC direction at detection, not at eventual dispatch.
    title = 'BingX (VIP trading coins)' + (' '+btc_arrow if btc_arrow else '')
    vol = 'N/A' if volume is None or not math.isfinite(volume) or volume < 0 else f'{volume:,.2f} USDT'
    emoji = '🟢' if d == 'LONG' else '🔴'
    return (f'{title}\n\nCoin: {s}\nTimeframe: {timeframe.upper()}\nSignal: {d} {emoji}\n\n'
            f'Price: {p:.15g} USDT\nSignal detected: {short_clock(stamp)}\n'
            'Telegram sent: Pending\nDelay: Pending\n\n'
            f'Volume: 24h Volume {vol}\nAlert Delay: Pending\n'
            f'Candle time: {candle_clock(t)}\n\nDeveloper: AlHakimi🥇')


def timing_fields(text,dispatch_ms,accepted_ms=None,stamp=None):
    # Keep V1.2 queued text compatible with restored state. New text has
    # named placeholders, never guessed acceptance time. No change to schema.
    if 'Telegram sent: Pending\nDelay: Pending' not in text:
        result = text+f'\nDispatch delay: {dispatch_ms} ms'
        if dispatch_ms > 5000:
            result += '\nDelayed delivery — check current market before use.'
        if accepted_ms is not None:
            result += f'\nTelegram accepted: {clock(accepted_ms)}\nDelay: {max(0,accepted_ms-stamp)} ms'
        return result
    result = text.replace('Alert Delay: Pending',f'Alert Delay: {minutes(dispatch_ms)}',1)
    if accepted_ms is not None:
        result = result.replace('Telegram sent: Pending\nDelay: Pending',
            f'Telegram sent: {short_clock(accepted_ms)}\nDelay: {minutes(accepted_ms-stamp)}',1)
    if dispatch_ms > 5000 or (accepted_ms is not None and accepted_ms-stamp > 5000):
        result += '\nDelayed delivery — check current market before use.'
    return result


class GoldenImageEngine:
    """Small, in-memory renderer for the approved AlHakimi gold card.

    Static artwork is prepared once per process. Only signal/report values are
    drawn for each message, so image creation never blocks the RSI scanner on
    disk I/O or an external design service.
    """
    GOLD = (255, 215, 0)
    GOLD_LIGHT = (255, 231, 138)
    GOLD_DARK = (151, 117, 43)
    GOLD_LINE = (196, 155, 31)
    BLACK = (3, 3, 3)
    GREEN = (57, 255, 133)
    RED = (255, 69, 69)
    WHITE = (245, 245, 245)
    MUTED = (222, 183, 78)
    _fonts = {}
    _static = {}

    FONT_PATHS = {
        'script': (
            '/usr/share/fonts/truetype/artifacts/caveat/Caveat_700Bold.ttf',
            '/usr/share/fonts/truetype/dejavu/DejaVuSerifCondensed-BoldItalic.ttf',
            '/usr/share/fonts/truetype/liberation/LiberationSerif-BoldItalic.ttf'),
        'serif': (
            '/usr/share/fonts/truetype/artifacts/playfair-display/PlayfairDisplay_700Bold.ttf',
            '/usr/share/fonts/truetype/dejavu/DejaVuSerifCondensed-Bold.ttf',
            '/usr/share/fonts/truetype/liberation/LiberationSerif-Bold.ttf'),
        'sans': (
            '/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf',
            '/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf'),
    }

    @classmethod
    def font(cls, size, kind='sans'):
        if not PILLOW_AVAILABLE:
            raise RuntimeError('Pillow is required for Golden Image Engine')
        key = (int(size), kind)
        if key in cls._fonts:
            return cls._fonts[key]
        path = next((p for p in cls.FONT_PATHS[kind] if Path(p).exists()), None)
        if path is None:
            raise RuntimeError(f'No usable {kind} font found')
        cls._fonts[key] = ImageFont.truetype(path, int(size))
        return cls._fonts[key]

    @classmethod
    def check(cls):
        if not PILLOW_AVAILABLE:
            raise RuntimeError('Pillow is required for Golden Image Engine')
        cls.font(40, 'sans')
        cls.font(40, 'serif')
        cls.font(40, 'script')

    @classmethod
    def _base(cls, width, height):
        cls.check()
        key = ('frame', width, height)
        if key in cls._static:
            return cls._static[key].copy()
        im = Image.new('RGB', (width, height), cls.BLACK)
        d = ImageDraw.Draw(im)
        # The reference design uses a clean double gold frame, with generous
        # black breathing room around the content.
        d.rounded_rectangle((22, 22, width-22, height-22), radius=28,
                            outline=cls.GOLD, width=6)
        d.rounded_rectangle((38, 38, width-38, height-38), radius=20,
                            outline=cls.GOLD_DARK, width=2)
        cls._static[key] = im
        return im.copy()

    @classmethod
    def _gold_text(cls, im, xy, text, size, kind='sans', anchor='mm', fill=None,
                   stroke=0, stroke_fill=None):
        d = ImageDraw.Draw(im)
        d.text(xy, str(text), font=cls.font(size, kind), fill=fill or cls.GOLD,
               anchor=anchor, stroke_width=stroke,
               stroke_fill=stroke_fill or cls.BLACK)

    @classmethod
    def _center_fit(cls, im, y, text, max_width, size, kind='serif', fill=None):
        d = ImageDraw.Draw(im)
        n = int(size)
        while n > 18:
            f = cls.font(n, kind)
            box = d.textbbox((0, 0), str(text), font=f)
            if box[2] - box[0] <= max_width:
                break
            n -= 2
        d.text((im.width//2, y), str(text), font=cls.font(n, kind),
               fill=fill or cls.GOLD, anchor='mm')

    @classmethod
    def _decorative_header(cls, im, title, subtitle, arrow=''):
        w = im.width
        d = ImageDraw.Draw(im)
        y = 88
        # Diamonds and crown are drawn as vector shapes so their appearance is
        # stable even when Telegram or the runner lacks an emoji font.
        for x in (80, w-80):
            d.polygon([(x, y), (x+18, y-18), (x+36, y), (x+18, y+18)],
                      fill=cls.GOLD)
        d.line((125, y, w//2-70, y), fill=cls.GOLD_LINE, width=5)
        d.line((w//2+70, y, w-125, y), fill=cls.GOLD_LINE, width=5)
        crown = [(w//2-24, y+6), (w//2-16, y-28), (w//2, y-12),
                 (w//2+16, y-28), (w//2+24, y+6)]
        d.polygon(crown, fill=cls.GOLD)
        cls._center_fit(im, 178, 'AlHakimi', 680, 78, 'script')
        cls._center_fit(im, 255, subtitle, 820, 45, 'serif')
        cls._center_fit(im, 322, title, 760, 34, 'serif')
        if arrow:
            x0, y0 = w-240, 292
            d.rounded_rectangle((x0,y0,x0+64,y0+54),radius=8,fill=(255,165,0))
            if arrow == '⏫':
                points = [(x0+32,y0+10),(x0+50,y0+34),(x0+39,y0+34),
                          (x0+39,y0+46),(x0+25,y0+46),(x0+25,y0+34),(x0+14,y0+34)]
            else:
                points = [(x0+14,y0+20),(x0+25,y0+20),(x0+25,y0+8),(x0+39,y0+8),
                          (x0+39,y0+20),(x0+50,y0+20),(x0+32,y0+44)]
            d.polygon(points,fill=cls.WHITE)
        d.line((82, 365, w-82, 365), fill=cls.GOLD_LINE, width=3)

    @classmethod
    def _row(cls, im, y, value, label, value_size=34, label_size=31):
        d = ImageDraw.Draw(im)
        # Match the approved reference: value on the left and field label on
        # the right, with a stable baseline for easy mobile scanning.
        d.text((82, y), str(value), font=cls.font(value_size, 'sans'),
               fill=cls.GOLD, anchor='lm')
        d.text((im.width-82, y), str(label), font=cls.font(label_size, 'serif'),
               fill=cls.MUTED, anchor='rm')

    @classmethod
    def _footer(cls, im, y):
        d = ImageDraw.Draw(im)
        d.line((82, y, im.width-82, y), fill=cls.GOLD_LINE, width=3)
        # Medal icon drawn as primitives; this avoids depending on an emoji
        # font that may not exist on a GitHub runner.
        mx, my = im.width//2-260, y+70
        d.polygon([(mx+20,my-18),(mx+34,my+2),(mx+6,my+2)], fill=(38,126,220))
        d.ellipse((mx,my-2,mx+42,my+40),fill=(242,176,30),outline=cls.GOLD,width=2)
        cls._center_fit(im, y+68, 'Developer: AlHakimi', 700, 37, 'serif')
        yy = y+132
        d.line((150, yy, im.width-150, yy), fill=cls.GOLD, width=5)
        for x in (125, im.width-125):
            d.polygon([(x, yy), (x+18, yy-18), (x+36, yy),
                       (x+18, yy+18)], fill=cls.GOLD)

    @classmethod
    def alert(cls, spec, dispatch_ms=None, accepted_ms=None):
        """Render one signal image; no Telegram caption is ever needed."""
        cls.check()
        im = cls._base(*SIGNAL_IMAGE_SIZE)
        direction_name = spec['direction']
        arrow = spec.get('btc_arrow') or ''
        title = 'BINGX ELITE SIGNALS'
        cls._decorative_header(im, title, 'VIP TRADING', arrow)
        d = ImageDraw.Draw(im)
        cls._center_fit(im, 455, spec['symbol'], 850, 56, 'serif')
        color = cls.GREEN if direction_name == 'LONG' else cls.RED
        dot_x, dot_y = 410, 555
        d.ellipse((dot_x-34, dot_y-34, dot_x+34, dot_y+34), fill=color)
        d.text((470,555),direction_name,font=cls.font(56,'serif'),fill=color,anchor='lm')
        sent = 'Pending' if accepted_ms is None else short_clock(accepted_ms)
        delay = 'Pending' if accepted_ms is None else f'{max(0, accepted_ms-spec["stamp"])/60_000:.5f} min'
        alert_delay = 'Pending' if dispatch_ms is None else f'{max(0, dispatch_ms)/60_000:.5f} min'
        volume = spec.get('volume')
        volume_text = 'N/A' if volume is None or not math.isfinite(volume) or volume < 0 else f'{volume:,.2f} USDT'
        rows = [
            (spec['timeframe'].upper(), 'Timeframe'),
            (f"{spec['price']:.15g} USDT", 'Price'),
            (short_clock(spec['stamp']), 'Signal detected'),
            (sent, 'Telegram sent'),
            (delay, 'Delay'),
            (volume_text, '24H Volume'),
            (alert_delay, 'Alert Delay'),
            (candle_clock(spec['candle']), 'Candle time'),
        ]
        y = 630
        for value, label in rows:
            cls._row(im, y, value, label, value_size=34, label_size=31)
            y += 65
        cls._footer(im, 1160)
        out = io.BytesIO()
        # Fast PNG path: lossless, but avoid optimize's CPU-heavy second pass.
        im.save(out, format='PNG', optimize=False, compress_level=IMAGE_PNG_COMPRESS_LEVEL)
        return out.getvalue()

    @classmethod
    def report(cls, rows, start_ms, end_ms, duplicates=0, closeout=False, page=1, pages=1,
               summary_rows=None):
        cls.check()
        # Keep the approved vertical card readable. Large cohorts are split
        # into image pages, never into captions or text messages.
        height = max(1350, 2105 + len(rows)*88)
        im = cls._base(REPORT_IMAGE_WIDTH, height)
        title = 'VIP PERFORMANCE'
        cls._decorative_header(im, title, 'VIP TRADING')
        d = ImageDraw.Draw(im)
        heading = '20 HOURS REPORT' if not closeout else 'END OF CAMPAIGN REPORT'
        cls._center_fit(im, 425, heading, 900, 52, 'serif')
        span = f'{clock(start_ms)[:10]} • {short_clock(start_ms)} — {short_clock(end_ms)}'
        cls._center_fit(im, 500, span, 900, 29, 'serif', fill=cls.MUTED)
        y = 570
        d.line((82, y, im.width-82, y), fill=cls.GOLD_LINE, width=3)
        cls._row(im, y+45, f'{REPORT_ENTRY_MARGIN_USDT:g} USDT', 'Entry Margin',
                 value_size=31, label_size=29)
        y += 66
        summary_rows = summary_rows or rows
        total = len(summary_rows)
        wins = losses = neutral = missing = 0
        observed_profit = Decimal(0)
        observed_loss = Decimal(0)
        for row in summary_rows:
            symbol, direction_name, best, worst, approximate, status = row[:6]
            if status != 'ready':
                missing += 1
            else:
                value = Decimal(best)
                wins += value > 0
                losses += value < 0
                neutral += value == 0
                dollars = performance_dollar_fields(row)
                if dollars is not None:
                    observed_profit += dollars[0]
                    observed_loss += dollars[1]
        stats = [('Total Signals', total+duplicates), ('Unique Coins', total),
                 ('Duplicates Removed', duplicates),
                 ('Winning Coins', wins), ('Losing Coins', losses),
                 ('Missing Data', missing),
                 ('Observed Profit', f'+${observed_profit:.2f}'),
                 ('Observed Loss', f'${observed_loss:.2f}')]
        for label, value in stats:
            cls._row(im, y+45, value, label, value_size=31, label_size=29)
            y += 66
        y += 18
        d.line((82, y, im.width-82, y), fill=cls.GOLD_LINE, width=3)
        y += 48
        for index, row in enumerate(rows, 1):
            symbol, direction_name, best, worst, approximate, status = row[:6]
            color = cls.GREEN if direction_name == 'LONG' else cls.RED
            if status == 'ready':
                best_text = f'{Decimal(best):+.2f}%'
                worst_text = f'{Decimal(worst):+.2f}%'
            else:
                best_text = worst_text = 'N/A'
            dollars = performance_dollar_fields(row)
            if approximate and status == 'ready':
                best_text += '*'
                worst_text += '*'
            if dollars is None:
                profit_text = loss_text = 'N/A'
            else:
                profit_text = f'${dollars[0]:+.2f}'
                loss_text = f'${dollars[1]:+.2f}'
            d.text((82, y), f'Profit {profit_text} | {best_text}',
                   font=cls.font(24, 'sans'), fill=color, anchor='lm')
            d.text((520, y), '20×', font=cls.font(27, 'sans'), fill=cls.WHITE, anchor='lm')
            d.ellipse((592, y-15, 622, y+15), fill=color)
            d.text((im.width-82, y), f'{index}. {symbol}', font=cls.font(28, 'serif'),
                   fill=cls.GOLD, anchor='rm')
            d.text((82, y+31), f'Loss {loss_text} | {worst_text}', font=cls.font(24, 'sans'),
                   fill=cls.RED if status == 'ready' and Decimal(worst or 0) < 0 else cls.MUTED,
                   anchor='lm')
            prices = performance_price_fields(row)
            if prices is None:
                entry_text = high_text = low_text = 'N/A'
            else:
                entry_text, high_text, low_text = prices
            d.text((82, y+58), f'Entry {entry_text} USDT',
                   font=cls.font(19, 'sans'), fill=cls.MUTED, anchor='lm')
            d.text((82, y+83), f'High {high_text} USDT  |  Low {low_text} USDT',
                   font=cls.font(19, 'sans'), fill=cls.MUTED, anchor='lm')
            y += 118
        d.line((82, y+3, im.width-82, y+3), fill=cls.GOLD_LINE, width=3)
        y += 48
        counted = wins + losses + neutral
        win_rate = (wins / counted * 100) if counted else 0
        loss_rate = (losses / counted * 100) if counted else 0
        # Compact donut chart matching the approved reference.
        cx, cy, radius, width = im.width//2, y+112, 92, 28
        d.ellipse((cx-radius, cy-radius, cx+radius, cy+radius), outline=cls.RED, width=width)
        if counted:
            d.arc((cx-radius, cy-radius, cx+radius, cy+radius), -90,
                  -90+360*win_rate/100, fill=cls.GREEN, width=width)
        cls._center_fit(im, cy-4, f'{win_rate:.0f}%', 240, 42, 'sans')
        cls._center_fit(im, cy+36, 'WIN RATE', 240, 17, 'sans', fill=cls.MUTED)
        cls._center_fit(im, cy+190, f'{loss_rate:.0f}%  LOSS RATE       {win_rate:.0f}%  PROFIT RATE',
                        880, 27, 'serif')
        cls._footer(im, cy+248)
        out = io.BytesIO()
        im.save(out, format='PNG', optimize=False, compress_level=IMAGE_PNG_COMPRESS_LEVEL)
        return out.getvalue()


def alert_spec(s, t, d, p, stamp, volume, btc_arrow, timeframe):
    return {'symbol': s, 'candle': int(t), 'direction': d, 'price': float(p),
            'stamp': int(stamp), 'volume': volume, 'btc_arrow': btc_arrow or '',
            'timeframe': timeframe}


def render_legacy_image(text):
    """Turn a pre-image queued alert into an image during state migration."""
    fields = {}
    for line in text.splitlines():
        if ': ' in line:
            key, value = line.split(': ', 1)
            fields[key.strip()] = value.strip()
    symbol = fields.get('Coin', 'UNKNOWN-USDT')
    direction_name = fields.get('Signal', 'LONG').split()[0]
    try:
        price = float(fields.get('Price', '0').split()[0])
    except ValueError:
        price = 1.0
    stamp = now_ms()
    spec = alert_spec(symbol, stamp, direction_name, price, stamp, None, '',
                      fields.get('Timeframe', '1H').lower())
    return GoldenImageEngine.alert(spec)


def positive(v):
    v = float(v)
    if not math.isfinite(v) or v <= 0:
        raise ValueError('invalid price')
    return v


def parse_klines(data,period=H):
    # Same linear-swap list / nested K formats exercised in V1.1.
    if isinstance(data, list):
        items = [(k, 't' if period != H and 't' in k and int(k['t']) % min(H,period) == 0 else 'T' if 'T' in k else 't') for k in data]
    elif isinstance(data, dict) and isinstance(data.get('K'), dict):
        items = [(data['K'], 't')]
    elif isinstance(data, dict):
        items = [(data, 't' if 't' in data else 'T')]
    else:
        raise ValueError('unknown kline envelope')
    rows = [(int(k[key]), positive(k['c'])) for k,key in items]
    if not rows or any(t <= 0 or t % min(H,period) for t,_ in rows):
        raise ValueError('unaligned kline')
    return sorted(rows)


@dataclass
class BTCTrend:
    # Independent, optional live 6H candle. Never blocks or gates RSI signals.
    candle: int = 0
    opening: float = 0.0
    closing: float = 0.0
    received: int = 0
    event: int = 0

    def update(self,frame,received):
        if frame.get('dataType') != BTC_TOPIC:
            return False
        event = int(frame.get('ts') or 0)
        if event and (event < self.event or event > received+5000 or received-event > BTC_FRESH_MS):
            return False
        data = frame['data']
        if isinstance(data,list):
            items = [(k,('T','t')) for k in data]
        elif isinstance(data,dict) and isinstance(data.get('K'),dict):
            items = [(data['K'],('t',))]
        elif isinstance(data,dict):
            items = [(data,('t','T'))]
        else:
            raise ValueError('unknown BTC 6H kline envelope')
        candidates = []
        for k,keys in items:
            for key in keys:
                if key not in k:
                    continue
                t = int(k[key])
                # BingX supplies the opening timestamp. Ignore closed candles,
                # future candles and close-time fields, even during rollover.
                if t > 0 and t % H == 0 and t <= received < t+BTC_PERIOD:
                    candidates.append((t,positive(k['o']),positive(k['c'])))
                    break
        if not candidates:
            return False
        t,o,c = max(candidates,key=lambda row:row[0])
        if t < self.candle:
            return False
        self.candle,self.opening,self.closing,self.received = t,o,c,received
        self.event = max(self.event,event)
        return True

    def arrow(self,stamp):
        if not (self.candle > 0 and self.candle <= stamp < self.candle+BTC_PERIOD and
                0 <= stamp-self.received <= BTC_FRESH_MS):
            return ''
        return '⏫' if self.closing > self.opening else '⏬' if self.closing < self.opening else ''


def advance(g, l, old, new):
    d = new-old
    return (5*g+max(d,0))/6, (5*l+max(-d,0))/6


def seed(rows):
    p = [v for _,v in rows]
    if len(p) < 7:
        raise ValueError('RSI needs seven prices')
    d = [b-a for a,b in zip(p,p[1:])]
    g = sum(max(x,0) for x in d[:6])/6
    l = sum(max(-x,0) for x in d[:6])/6
    for a,b in zip(p[6:],p[7:]):
        g,l = advance(g,l,a,b)
    return g,l


def rsi(g,l):
    if l == 0:
        return 100.0 if g else 50.0
    return 100-100/(1+g/l)


def reference_rsi(prices):
    # Independent Decimal calculation; NOT a BingX chart reference.
    with localcontext() as ctx:
        ctx.prec = 40
        p = [Decimal(str(x)) for x in prices]
        d = [b-a for a,b in zip(p,p[1:])]
        u = [max(x,Decimal(0)) for x in d]
        v = [max(-x,Decimal(0)) for x in d]
        a,b = sum(u[:6])/6,sum(v[:6])/6
        for x,y in zip(u[6:],v[6:]):
            a = a*Decimal(5)/6+x/6
            b = b*Decimal(5)/6+y/6
        return float(100*a/(a+b)) if a+b else 50.0


def direction(v,timeframe='1h'):
    _,low,high = FRAMES[timeframe]
    return 'LONG' if v <= low else 'SHORT' if v >= high else None


def closed_rsi_history(rows):
    """Return Wilder RSI values aligned to the supplied closed candles.

    The live candle is deliberately excluded.  The first value is available
    at the seventh close, after the six initial price changes have seeded the
    Wilder averages.
    """
    if len(rows) < 7:
        return []
    prices = [float(p) for _,p in rows]
    changes = [b-a for a,b in zip(prices,prices[1:])]
    gain = sum(max(x,0) for x in changes[:6])/6
    loss = sum(max(-x,0) for x in changes[:6])/6
    values = [rsi(gain,loss)]
    for old,new in zip(prices[6:],prices[7:]):
        gain,loss = advance(gain,loss,old,new)
        values.append(rsi(gain,loss))
    return values


def deceleration_metrics_from_rsi(values,direction_name):
    """Calculate the first and second RS-growth decelerations.

    SHORT uses RS = RSI/(100-RSI).  LONG mirrors the same strength as
    downside RS = (100-RSI)/RSI, so both directions are measured in their
    own impulse direction rather than comparing raw RSI points.
    """
    if len(values) < 4 or direction_name not in ('LONG','SHORT'):
        return None
    strengths = []
    for value in values[-4:]:
        value = float(value)
        if not math.isfinite(value) or value <= 0 or value >= 100:
            return None
        if direction_name == 'SHORT':
            strength = value/(100-value)
        else:
            strength = (100-value)/value
        if not math.isfinite(strength) or strength <= 0:
            return None
        strengths.append(strength)
    growth = [100*(strengths[i]/strengths[i-1]-1)
              for i in range(1,len(strengths))]
    if any(not math.isfinite(x) or x <= 0 for x in growth):
        return None
    d1 = 100*(1-growth[1]/growth[0])
    d2 = 100*(1-growth[2]/growth[1])
    if not all(math.isfinite(x) for x in (d1,d2)):
        return None
    if d1 < DECELERATION_D1_MIN or d2 < DECELERATION_D2_MIN:
        return None
    if not 0 <= growth[2] <= DECELERATION_G3_MAX:
        return None
    return {
        'growth': tuple(growth),
        'd1': d1,
        'd2': d2,
        'strength': strengths[-1],
        'rsi': float(values[-1]),
    }


def deceleration_signal(rows):
    """Evaluate the approved closed-candle RS-deceleration path.

    This intentionally removes EXHAUSTION REVERSAL.  This path remains
    independent of the direct live RSI threshold path.  It compares only
    completed hourly candles: the latest closed RSI must pass the deceleration
    gate, RS growth must slow through D1/D2 while G3 stays within its limit,
    and the latest close must confirm weakening in the signal direction.
    It returns None until every condition is true.
    """
    if len(rows) < 10:
        return None
    values = closed_rsi_history(rows)
    if len(values) < 4:
        return None
    latest = values[-1]
    previous_close = float(rows[-2][1])
    latest_close = float(rows[-1][1])
    candidates = []
    if latest >= DECELERATION_SHORT_MIN:
        candidates.append(('SHORT', latest_close < previous_close))
    if latest <= DECELERATION_LONG_MAX:
        candidates.append(('LONG', latest_close > previous_close))
    for direction_name, price_confirmed in candidates:
        if not price_confirmed:
            continue
        metrics = deceleration_metrics_from_rsi(values,direction_name)
        if metrics is not None:
            metrics['direction'] = direction_name
            metrics['price_confirmed'] = True
            metrics['trigger'] = 'RS_DECELERATION'
            return metrics
    return None


def direct_impulse_signal(rows, live_value):
    """Return a direct 1H signal when the live RSI crosses an impulse gate.

    The direct path is deliberately separate from the closed-candle
    deceleration path.  It uses the current in-progress RSI value, so it can
    alert as soon as the threshold is reached; the deceleration path still
    waits for a closed candle and its D1/D2/G3 and price-confirmation rules.
    """
    try:
        live_value = float(live_value)
    except (TypeError, ValueError):
        return None
    if not math.isfinite(live_value) or not 0 <= live_value <= 100 or len(rows) < 7:
        return None
    closed_values = closed_rsi_history(rows)
    if not closed_values:
        return None
    previous_closed = closed_values[-1]
    if previous_closed < SHORT_MIN <= live_value:
        return {
            'direction': 'SHORT', 'rsi': live_value, 'growth': (),
            'd1': None, 'd2': None, 'price_confirmed': False,
            'trigger': 'RSI_THRESHOLD_DIRECT',
        }
    if previous_closed > LONG_MAX >= live_value:
        return {
            'direction': 'LONG', 'rsi': live_value, 'growth': (),
            'd1': None, 'd2': None, 'price_confirmed': False,
            'trigger': 'RSI_THRESHOLD_DIRECT',
        }
    return None


def valid_rows(rows, last=None, period=H):
    # Daily alignment is learned from exchange candle openings, never local time.
    offset = rows[-1][0] % period if rows and period > H else 0
    return (MIN_HISTORY <= len(rows) <= HISTORY and
            all(t > 0 and (t-offset) % period == 0 and t % min(H,period) == 0 and math.isfinite(p) and p > 0 for t,p in rows) and
            all(b[0]-a[0] == period for a,b in zip(rows,rows[1:])) and
            (last is None or rows[-1][0] == last))


@dataclass
class State:
    rows: list = field(default_factory=list)
    g: float = 0.0
    l: float = 0.0
    source: str = 'REST'
    live: tuple = (0,0.0)
    seen: dict = field(default_factory=dict)
    trades: dict = field(default_factory=dict)
    connected: bool = False
    continuity: bool = False
    ready: bool = False
    pending: bool = False
    quarantine: bool = False
    failures: int = 0
    last_kline: int = 0
    last_event: int = 0
    rsi_value: float | None = None
    boundary: int = 0
    first_live: int = 0
    audited_at: int = 0
    sent: set = field(default_factory=set)

    def load(self, rows, source='REST'):
        self.rows = rows[-HISTORY:]
        self.g,self.l = seed(self.rows)
        self.source = source
        self.ready = True

    def roll(self,t,p):
        # Reseed on the same bounded window to keep REST and WS paths aligned.
        self.load(self.rows+[(t,p)], 'WS-INFERRED')

    def value(self,p):
        return rsi(*advance(self.g,self.l,self.rows[-1][1],p))


def merge_performance_candles(candles,data,begin,finish):
    if not isinstance(data,list):
        raise ValueError('invalid historical minute envelope')
    for x in data:
        t = int(x['time'])
        if not begin <= t <= finish:
            continue
        high,low = Decimal(str(x['high'])),Decimal(str(x['low']))
        if t%REPORT_MINUTE or not high.is_finite() or not low.is_finite() or not high>=low>0:
            raise ValueError('invalid historical minute OHLC')
        if t in candles and candles[t]!=(high,low):
            raise ValueError('conflicting minute OHLC')
        candles[t] = (high,low)


def performance_extrema(candles,start,end,direction,entry,partial=False):
    # Full closed minutes strictly inside the exact window give certified
    # observed extrema. Partial boundary candles may include outside trades.
    # Never treat such trades as in-window. Flag an uncertain extreme if an
    # overlapping boundary could improve/worsen the measured value.
    entry = Decimal(str(entry))
    if not entry.is_finite() or entry<=0 or direction not in ('LONG','SHORT') or not (0 < end-start <= REPORT_PERIOD if partial else end-start == REPORT_PERIOD):
        raise ValueError('invalid performance window')
    first = start//REPORT_MINUTE*REPORT_MINUTE
    last = (end-1)//REPORT_MINUTE*REPORT_MINUTE
    all_times = range(first,last+1,REPORT_MINUTE)
    if any(t not in candles for t in all_times):
        raise ValueError('incomplete historical minute coverage')
    inside = [candles[t] for t in all_times if start<=t and t+REPORT_MINUTE<=end]
    if not inside:
        raise ValueError('no complete minute inside observation window')
    high = max(x[0] for x in inside)
    low = min(x[1] for x in inside)
    approximate = any(candles[t][0]>high or candles[t][1]<low for t in all_times if not (start<=t and t+REPORT_MINUTE<=end))
    with localcontext() as ctx:
        ctx.prec = 40
        if direction=='LONG':
            best,worst = (high-entry)/entry*100*REPORT_LEVERAGE,(low-entry)/entry*100*REPORT_LEVERAGE
        else:
            best,worst = (entry-low)/entry*100*REPORT_LEVERAGE,(entry-high)/entry*100*REPORT_LEVERAGE
    return best,worst,approximate


def performance_messages(rows,closeout=False):
    title = ('🚨Monitoring Period: Up to 20 Hours :-\n⚠️ End-of-Campaign Report'
             if closeout else '🚨Monitoring Period: 20 Hours :-')
    lines = []
    positive_count = negative_count = flat_count = unknown = 0
    marked = False
    for i,row in enumerate(rows,1):
        symbol,direction,best,worst,approximate,status = row[:6]
        emoji = '🟢' if direction=='LONG' else '🔴'
        if status!='ready':
            result='N/A'; unknown+=1
        else:
            v=Decimal(best)
            w=Decimal(worst)
            # Count sign before formatting; exactly zero is neutral.
            positive_count += v>0
            negative_count += v<0
            flat_count += v==0
            result=f'{v:+.2f}%' if v else '0.00%'
            if approximate:
                result+='*'; marked=True
            dollars = performance_dollar_fields(row)
            if dollars is None:
                result = f'P/L N/A | best {result} / worst {w:+.2f}%'
            else:
                result = (f'Profit ${dollars[0]:+.2f} / {result} | '
                          f'Loss ${dollars[1]:+.2f} / {w:+.2f}%')
        suffix = ''
        if closeout:
            duration = max(0,row[6])//REPORT_MINUTE
            suffix = f' | Window: {duration//60}h {duration%60}m' + (' (partial)' if row[6]<REPORT_PERIOD else '')
        lines.append(f'{i}- Coin: {symbol} {emoji} ×20 / {result}{suffix}')
    n=positive_count+negative_count+flat_count
    rate_prefix = '' if closeout else '20-hour '
    observed_profit = Decimal(0)
    observed_loss = Decimal(0)
    for row in rows:
        dollars = performance_dollar_fields(row)
        if dollars is not None:
            observed_profit += dollars[0]
            observed_loss += dollars[1]
    summary = [f'• {rate_prefix}profit rate = {positive_count/n*100:.2f}%' if n else f'• {rate_prefix}profit rate = N/A',
               f'• {rate_prefix}loss rate = {negative_count/n*100:.2f}%' if n else f'• {rate_prefix}loss rate = N/A',
               f'• Observed profit = ${observed_profit:+.2f}',
               f'• Observed loss = ${observed_loss:+.2f}']
    if flat_count: summary.append(f'• Neutral signals = {flat_count}')
    if unknown: summary.append(f'• N/A signals = {unknown} (excluded from rates)')
    if marked: summary.append('* Conservative observed return; partial boundary minute may contain a better price or a worse loss.')
    # Telegram 4096 limit; leave room for UTF-16 surrogate pairs and headers.
    parts=[]; block=title
    for line in lines+summary:
        if len((block+'\n'+line).encode('utf-16-le'))//2>3800:
            parts.append(block); block=title
        block+='\n'+line
    parts.append(block)
    return parts


class Store:
    def __init__(self, filename):
        self.lock = None
        self.report_end_ms = 0  # Only the selected final finite session sets this.
        if filename != ':memory:':
            import fcntl
            p = Path(filename).expanduser().resolve()
            p.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            os.umask(0o077)
            self.lock = open(str(p)+'.lock','a')
            try:
                fcntl.flock(self.lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError:
                self.lock.close()
                raise RuntimeError('STATE_ALREADY_IN_USE') from None
            filename = str(p)
        # Keep the resolved path so housekeeping can use a short-lived
        # connection. A locked cleanup must never stop the live scanner.
        self.filename = filename
        self.db = sqlite3.connect(filename,timeout=5)
        self.db.execute('PRAGMA journal_mode=WAL')
        self.db.execute('PRAGMA synchronous=FULL')
        self.db.execute('PRAGMA foreign_keys=ON')
        self.db.executescript('''
        CREATE TABLE IF NOT EXISTS candles (
          symbol TEXT PRIMARY KEY, rows_json TEXT NOT NULL, source TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS quarantine (
          symbol TEXT PRIMARY KEY, at INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS signals (
          id TEXT PRIMARY KEY, stamp INTEGER NOT NULL, candle INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS outbox (
          id TEXT NOT NULL REFERENCES signals(id), chat TEXT NOT NULL,
          label TEXT NOT NULL, text TEXT NOT NULL, stamp INTEGER NOT NULL,
          state TEXT NOT NULL DEFAULT 'pending', attempts INTEGER NOT NULL DEFAULT 0,
          due INTEGER NOT NULL DEFAULT 0, priority INTEGER NOT NULL DEFAULT 0,
          photo BLOB, image_spec TEXT, telegram_message_id INTEGER,
          accepted INTEGER, dispatch_ms INTEGER,
          media_state TEXT NOT NULL DEFAULT 'not_sent',
          PRIMARY KEY(id,chat));
        CREATE INDEX IF NOT EXISTS outbox_due ON outbox(chat,state,due,stamp);
        CREATE INDEX IF NOT EXISTS outbox_stamp_state ON outbox(state,stamp);
        CREATE INDEX IF NOT EXISTS signals_stamp ON signals(stamp);
        ''')

        self.db.executescript("""
        CREATE TABLE IF NOT EXISTS performance_candidates (
          id TEXT PRIMARY KEY, symbol TEXT NOT NULL, direction TEXT NOT NULL,
          entry TEXT NOT NULL, timeframe TEXT NOT NULL, stamp INTEGER NOT NULL);
        CREATE INDEX IF NOT EXISTS performance_candidates_stamp ON performance_candidates(stamp);
        CREATE TABLE IF NOT EXISTS performance_tracking (
          id TEXT PRIMARY KEY, symbol TEXT NOT NULL, direction TEXT NOT NULL,
          entry TEXT NOT NULL, timeframe TEXT NOT NULL, accepted INTEGER NOT NULL,
          deadline INTEGER NOT NULL, batch INTEGER NOT NULL,
          best TEXT, worst TEXT, approximate INTEGER, attempts INTEGER NOT NULL DEFAULT 0,
          retry_at INTEGER NOT NULL DEFAULT 0, status TEXT NOT NULL DEFAULT 'pending');
        CREATE INDEX IF NOT EXISTS performance_due ON performance_tracking(status,deadline,retry_at);
        CREATE TABLE IF NOT EXISTS performance_meta (key TEXT PRIMARY KEY, value INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS performance_reports (
          batch INTEGER PRIMARY KEY, created INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS performance_delivery (
          batch INTEGER NOT NULL, part INTEGER NOT NULL, chat TEXT NOT NULL,
          label TEXT NOT NULL, text TEXT NOT NULL, state TEXT NOT NULL DEFAULT 'pending',
          attempts INTEGER NOT NULL DEFAULT 0, due INTEGER NOT NULL DEFAULT 0,
          photo BLOB,
          PRIMARY KEY(batch,part,chat));
        CREATE TABLE IF NOT EXISTS trade_orders (
          signal_id TEXT PRIMARY KEY, symbol TEXT NOT NULL, direction TEXT NOT NULL,
          client_order_id TEXT NOT NULL UNIQUE, status TEXT NOT NULL,
          order_id TEXT, quantity TEXT NOT NULL, entry_price TEXT NOT NULL,
          leverage INTEGER NOT NULL, tp_price TEXT NOT NULL,
          created INTEGER NOT NULL, updated INTEGER NOT NULL,
          last_error TEXT);
        CREATE INDEX IF NOT EXISTS trade_orders_status ON trade_orders(status,symbol);
        CREATE TABLE IF NOT EXISTS trade_control (
          key TEXT PRIMARY KEY, value TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS trade_position_state (
          symbol TEXT PRIMARY KEY, direction TEXT, quantity TEXT,
          active INTEGER NOT NULL DEFAULT 0, updated INTEGER NOT NULL);
        """)
        # Add the media columns when a pre-image SQLite state is being reused.
        # This is deliberately additive: no existing signal, candle, or RSI
        # state is rewritten or discarded.
        for table, column, definition in (
            ('outbox', 'priority', 'INTEGER NOT NULL DEFAULT 0'),
            ('outbox', 'photo', 'BLOB'),
            ('outbox', 'image_spec', 'TEXT'),
            ('outbox', 'telegram_message_id', 'INTEGER'),
            ('outbox', 'accepted', 'INTEGER'),
            ('outbox', 'dispatch_ms', 'INTEGER'),
            ('outbox', 'media_state', "TEXT NOT NULL DEFAULT 'not_sent'"),
            ('performance_delivery', 'photo', 'BLOB'),
        ):
            columns = {row[1] for row in self.db.execute(f'PRAGMA table_info({table})')}
            if column not in columns:
                self.db.execute(f'ALTER TABLE {table} ADD COLUMN {column} {definition}')
        # Telegram cannot guarantee exactly-once on an interrupted HTTP request.
        # Never blindly resend a report with an unknown delivery outcome.
        with self.db:
            self.db.execute("INSERT OR IGNORE INTO trade_control VALUES('paused','0')")
            self.db.execute("INSERT OR IGNORE INTO trade_control VALUES('telegram_update_offset','0')")
            self.db.execute("UPDATE performance_delivery SET state='unknown' WHERE state='sending'")
            # Migrate only unqueued legacy results. Keep already queued/sent
            # reports immutable, and never send an old pending VIP report.
            self.db.execute("UPDATE performance_delivery SET state='cancelled' WHERE label!='BOT' AND state='pending'")
            anchor_row = self.db.execute("SELECT value FROM performance_meta WHERE key='anchor'").fetchone()
            if anchor_row:
                anchor = anchor_row[0]
                self.db.execute("""UPDATE performance_tracking
                  SET deadline=?+((accepted-?)/?)*?+?,
                      batch=?+((accepted-?)/?)*?+?
                  WHERE batch>0 AND NOT EXISTS
                    (SELECT 1 FROM performance_reports r WHERE r.batch=performance_tracking.batch)""",
                  (anchor,anchor,REPORT_PERIOD,REPORT_PERIOD,REPORT_PERIOD,
                   anchor,anchor,REPORT_PERIOD,REPORT_PERIOD,REPORT_PERIOD))

    def close(self):
        self.db.close()
        if self.lock:
            self.lock.close()

    def control_value(self,key,default='0'):
        row = self.db.execute('SELECT value FROM trade_control WHERE key=?',(key,)).fetchone()
        return row[0] if row else default

    def set_control_value(self,key,value):
        with self.db:
            self.db.execute('INSERT OR REPLACE INTO trade_control(key,value) VALUES(?,?)',
                            (key,str(value)))

    def reserve_trade_order(self,signal_id,symbol,direction,client_order_id,quantity,
                            entry_price,leverage,tp_price,stamp):
        """Reserve once; an uncertain request is never submitted a second time."""
        active = ('reserved','submitting','unknown','PENDING','NEW','PARTIALLYFILLED','FILLED')
        with self.db:
            if self.db.execute('SELECT 1 FROM trade_orders WHERE signal_id=?',(signal_id,)).fetchone():
                return False
            if self.db.execute('SELECT 1 FROM trade_orders WHERE symbol=? AND status IN (%s)' %
                               ','.join('?'*len(active)),(symbol,*active)).fetchone():
                return False
            self.db.execute('''INSERT INTO trade_orders
                (signal_id,symbol,direction,client_order_id,status,quantity,entry_price,
                 leverage,tp_price,created,updated,last_error)
                VALUES(?,?,?,?,?,?,?,?,?,?,?,NULL)''',
                (signal_id,symbol,direction,client_order_id,'reserved',str(quantity),
                 str(entry_price),int(leverage),str(tp_price),int(stamp),int(stamp)))
        return True

    def update_trade_order(self,signal_id,status,order_id=None,error=None,stamp=None):
        with self.db:
            self.db.execute('''UPDATE trade_orders SET status=?,order_id=COALESCE(?,order_id),
                updated=?,last_error=? WHERE signal_id=?''',
                (status,order_id,int(stamp or now_ms()),error,signal_id))

    def trade_order_by_client(self,client_order_id):
        return self.db.execute('SELECT * FROM trade_orders WHERE client_order_id=?',
                               (client_order_id,)).fetchone()

    def unknown_trade_orders(self):
        return self.db.execute('''SELECT signal_id,symbol,direction,client_order_id,status
            FROM trade_orders WHERE status IN
            ('reserved','submitting','unknown','PENDING','NEW','PARTIALLYFILLED')
            ORDER BY created''').fetchall()

    def active_trade_order_count(self):
        return self.db.execute("""SELECT count(DISTINCT symbol) FROM trade_orders
            WHERE status IN ('reserved','submitting','unknown','PENDING','NEW','PARTIALLYFILLED')""").fetchone()[0]

    def trade_symbols_by_status(self,statuses):
        statuses = tuple(statuses)
        if not statuses:
            return set()
        return {row[0] for row in self.db.execute(
            "SELECT DISTINCT symbol FROM trade_orders WHERE status IN (%s)" %
            ','.join('?'*len(statuses)),statuses)}

    def bot_position_symbols(self):
        return {row[0] for row in self.db.execute(
            "SELECT symbol FROM trade_position_state WHERE active=1")}

    def bot_position_details(self):
        return self.db.execute(
            "SELECT symbol,direction,quantity FROM trade_position_state WHERE active=1"
        ).fetchall()

    def set_bot_position(self,symbol,active,direction=None,quantity=None,stamp=None):
        with self.db:
            if active:
                self.db.execute('''INSERT OR REPLACE INTO trade_position_state
                    (symbol,direction,quantity,active,updated) VALUES(?,?,?,?,?)''',
                    (symbol,direction,str(quantity) if quantity is not None else None,1,
                     int(stamp or now_ms())))
            else:
                self.db.execute('''INSERT OR REPLACE INTO trade_position_state
                    (symbol,direction,quantity,active,updated)
                    VALUES(?,?,?,?,?)''',
                    (symbol,direction,str(quantity) if quantity is not None else None,0,
                     int(stamp or now_ms())))

    def load(self,s,period=H):
        x = self.db.execute('SELECT rows_json,source FROM candles WHERE symbol=?',(s,)).fetchone()
        if x:
            try:
                rows = [(int(t),positive(p)) for t,p in json.loads(x[0])]
                if valid_rows(rows,period=period) and rows[-1][0]+period <= now_ms():
                    return rows,x[1]
            except (ValueError,TypeError):
                pass
        return None

    def save(self,s,st):
        with self.db:
            self.db.execute('INSERT OR REPLACE INTO candles VALUES(?,?,?)',
                            (s,json.dumps(st.rows,separators=(',',':')),st.source))

    def invalidate(self,s):
        with self.db:
            self.db.execute('DELETE FROM candles WHERE symbol=?',(s,))

    def quarantined(self):
        return {r[0] for r in self.db.execute('SELECT symbol FROM quarantine')}

    def quarantine(self,s):
        with self.db:
            self.db.execute('INSERT OR IGNORE INTO quarantine VALUES(?,?)',(s,now_ms()))

    def add(self,s,t,d,stamp,text,chats,entry=None,timeframe=None,
            photo=None,image_spec=None,priority=0):
        # Approved final five-minute admission gate; shared by both frames.
        if self.report_end_ms and stamp >= self.report_end_ms-REPORT_FREEZE_MS:
            return False
        key = f'{s}:{t}:{d}'
        with self.db:
            cur = self.db.execute('INSERT OR IGNORE INTO signals VALUES(?,?,?)',(key,stamp,t))
            if cur.rowcount != 1:
                return False
            self.db.executemany('''INSERT INTO outbox
                (id,chat,label,text,stamp,due,priority,photo,image_spec)
                VALUES(?,?,?,?,?,?,?,?,?)''',
                [(key,c,label,text,stamp,stamp,int(priority),photo,image_spec)
                 for label,c in chats.items()])
            if entry is not None and 'BOT' in chats:
                symbol = s.split(':')[-1]
                self.db.execute('INSERT INTO performance_candidates VALUES(?,?,?,?,?,?)',
                                (key,symbol,d,format(entry,'.15g'),timeframe,stamp))
        return True

    def next(self,chat):
        return self.db.execute('''SELECT id,text,photo,image_spec,stamp,attempts FROM outbox
            WHERE chat=? AND state='pending' AND due<=?
            ORDER BY priority,stamp,id LIMIT 1''',
            (chat,now_ms())).fetchone()

    def finish(self,key,chat,state,accepted=None,label=None,message_id=None,dispatch_ms=None):
        with self.db:
            self.db.execute('''UPDATE outbox SET state=?,telegram_message_id=?,accepted=?,
                dispatch_ms=?,media_state=? WHERE id=? AND chat=?''',
                (state,message_id,accepted,dispatch_ms,
                 'pending' if state == 'sent' and message_id else 'not_sent',key,chat))
            if state == 'sent' and label == 'BOT' and accepted is not None:
                row = self.db.execute('SELECT symbol,direction,entry,timeframe FROM performance_candidates WHERE id=?',(key,)).fetchone()
                if row:
                    self.db.execute("INSERT OR IGNORE INTO performance_meta VALUES('anchor',?)",(accepted,))
                    anchor = self.db.execute("SELECT value FROM performance_meta WHERE key='anchor'").fetchone()[0]
                    # Fixed, half-open 20-hour cohorts. Every coin accepted in
                    # one cohort is measured until the same cohort end; no
                    # coin receives an independent 20-hour deadline.
                    cycle_start = anchor + max(0, (accepted-anchor)//REPORT_PERIOD)*REPORT_PERIOD
                    deadline = cycle_start + REPORT_PERIOD
                    batch = deadline
                    symbol,direction_name,entry,timeframe = row
                    duplicate = self.db.execute('''SELECT 1 FROM performance_tracking
                        WHERE batch=? AND symbol=? AND status!='duplicate' LIMIT 1''',
                        (batch,symbol)).fetchone() is not None
                    self.db.execute('''INSERT OR IGNORE INTO performance_tracking
                      (id,symbol,direction,entry,timeframe,accepted,deadline,batch)
                      VALUES(?,?,?,?,?,?,?,?)''',
                        (key,symbol,direction_name,entry,timeframe,accepted,deadline,batch))
                    if duplicate:
                        self.db.execute("UPDATE performance_tracking SET status='duplicate' WHERE id=?",(key,))
                    self.db.execute('DELETE FROM performance_candidates WHERE id=?',(key,))

    def performance_due(self,stamp):
        return self.db.execute("""SELECT id,symbol,direction,entry,accepted,deadline,attempts
          FROM performance_tracking WHERE status='pending' AND deadline+?<=? AND retry_at<=?
          ORDER BY deadline,id LIMIT 1""",(REPORT_MINUTE,stamp,stamp)).fetchone()

    def performance_result(self,key,best,worst,approximate):
        with self.db:
            self.db.execute("UPDATE performance_tracking SET status='ready',best=?,worst=?,approximate=? WHERE id=? AND status='pending'",
                            (str(best),str(worst),int(approximate),key))

    def performance_retry(self,key,attempts,stamp):
        with self.db:
            # Missing prices must never be reported as fabricated wins/losses.
            # After repeated failures, include an explicit N/A in the report.
            self.db.execute("UPDATE performance_tracking SET attempts=?,retry_at=?,status=? WHERE id=?",
                            (attempts+1,stamp+min(900_000,60_000*2**min(attempts,4)),
                             'unavailable' if attempts>=7 else 'pending',key))

    def performance_batches(self,stamp):
        return self.db.execute("""SELECT DISTINCT batch FROM performance_tracking t
          WHERE batch+?<=? AND NOT EXISTS (SELECT 1 FROM performance_reports r WHERE r.batch=t.batch)
          AND NOT EXISTS (SELECT 1 FROM performance_tracking p WHERE p.batch=t.batch AND p.status='pending')
          ORDER BY batch""",(REPORT_MINUTE,stamp)).fetchall()

    def queue_performance(self,batch,chats,stamp):
        rows = self.db.execute("""SELECT symbol,direction,best,worst,approximate,status,deadline-accepted,entry
          FROM performance_tracking WHERE batch=? AND status!='duplicate' ORDER BY accepted,id""",(batch,)).fetchall()
        if not rows or not chats.get('BOT'):
            return False
        duplicates = self.db.execute("SELECT count(*) FROM performance_tracking WHERE batch=? AND status='duplicate'",(batch,)).fetchone()[0]
        if batch > 0:
            start_ms, end_ms = batch-REPORT_PERIOD, batch
        else:
            start_ms = self.db.execute("SELECT min(accepted) FROM performance_tracking WHERE batch=?",(batch,)).fetchone()[0]
            end_ms = self.db.execute("SELECT max(deadline) FROM performance_tracking WHERE batch=?",(batch,)).fetchone()[0]
        if start_ms is None or end_ms is None:
            return False
        parts = []
        for offset in range(0, len(rows), REPORT_ROWS_PER_PAGE):
            page_rows = rows[offset:offset+REPORT_ROWS_PER_PAGE]
            parts.append(GoldenImageEngine.report(page_rows,start_ms,end_ms,duplicates=duplicates,
                                                  closeout=batch<0,
                                                  page=offset//REPORT_ROWS_PER_PAGE+1,
                                                  pages=(len(rows)+REPORT_ROWS_PER_PAGE-1)//REPORT_ROWS_PER_PAGE,
                                                  summary_rows=rows))
        with self.db:
            cur = self.db.execute('INSERT OR IGNORE INTO performance_reports VALUES(?,?)',(batch,stamp))
            if cur.rowcount!=1:
                return False
            self.db.executemany('''INSERT INTO performance_delivery
              (batch,part,chat,label,text,due,photo) VALUES(?,?,?,?,?,?,?)''',
              [(batch,i,chats['BOT'],'BOT','gold-image',stamp,photo)
               for i,photo in enumerate(parts,1)])
        return True

    def closeout_snapshot(self,stamp):
        """Seal unqueued signals once, without touching queued/sent batches."""
        cutoff = stamp
        batch = -max(1,stamp)
        with self.db:
            while self.db.execute('SELECT 1 FROM performance_tracking WHERE batch=? UNION ALL SELECT 1 FROM performance_reports WHERE batch=?',(batch,batch)).fetchone():
                batch -= 1
            cur = self.db.execute("""UPDATE performance_tracking SET batch=?,
                deadline=CASE WHEN status='pending' THEN MAX(accepted,MIN(deadline,?)) ELSE deadline END,
                retry_at=CASE WHEN status='pending' THEN 0 ELSE retry_at END
                WHERE batch>0 AND NOT EXISTS (SELECT 1 FROM performance_reports r WHERE r.batch=performance_tracking.batch)""",(batch,cutoff))
            count = cur.rowcount
            # Never invent a return for a sub-minute or otherwise unmeasurable window.
            self.db.execute("""UPDATE performance_tracking SET status='unavailable'
                WHERE batch=? AND status='pending' AND ((accepted+? - 1)/?)*?+?>deadline""",
                (batch,REPORT_MINUTE,REPORT_MINUTE,REPORT_MINUTE,REPORT_MINUTE))
        return count

    def closeout_unavailable(self):
        # Reserve enough time to send a truthful N/A rather than omit a signal.
        with self.db:
            return self.db.execute("UPDATE performance_tracking SET status='unavailable' WHERE batch<0 AND status='pending'").rowcount

    def closeout_counts(self):
        # Check inclusion separately from price availability and confirmed delivery.
        missing = self.db.execute("""SELECT count(*) FROM outbox o WHERE label='BOT' AND state='sent'
            AND NOT EXISTS (SELECT 1 FROM performance_tracking t WHERE t.id=o.id)""").fetchone()[0]
        unqueued = self.db.execute("""SELECT count(*) FROM performance_tracking t WHERE NOT EXISTS
            (SELECT 1 FROM performance_reports r WHERE r.batch=t.batch)""").fetchone()[0]
        pending = self.db.execute("SELECT count(*) FROM performance_tracking WHERE status='pending'").fetchone()[0]
        unsent = self.db.execute("SELECT count(*) FROM performance_delivery WHERE label='BOT' AND state!='sent'").fetchone()[0]
        empty = self.db.execute("""SELECT count(*) FROM performance_reports r WHERE NOT EXISTS
            (SELECT 1 FROM performance_delivery d WHERE d.batch=r.batch AND d.label='BOT')""").fetchone()[0]
        unavailable = self.db.execute("SELECT count(*) FROM performance_tracking WHERE status='unavailable'").fetchone()[0]
        return dict(missing=missing,unqueued=unqueued,pending=pending,unsent=unsent,empty=empty,
                    alert_pending=self.pending(),unavailable=unavailable)

    def next_performance(self,chat,stamp):
        return self.db.execute("""SELECT batch,part,photo,attempts FROM performance_delivery
          WHERE chat=? AND label='BOT' AND state='pending' AND due<=? ORDER BY batch<0,CASE WHEN batch<0 THEN -batch ELSE batch END,part LIMIT 1""",(chat,stamp)).fetchone()

    def mark_media(self,key,chat,state):
        with self.db:
            self.db.execute('UPDATE outbox SET media_state=? WHERE id=? AND chat=?',(state,key,chat))

    def set_photo(self,key,chat,photo):
        with self.db:
            self.db.execute('UPDATE outbox SET photo=? WHERE id=? AND chat=?',(photo,key,chat))

    def pending_media(self):
        return self.db.execute('''SELECT id,chat,label,telegram_message_id,image_spec,stamp,accepted,dispatch_ms
            FROM outbox WHERE state='sent' AND media_state='pending'
            AND telegram_message_id IS NOT NULL AND image_spec IS NOT NULL''').fetchall()

    def performance_delivery(self,batch,part,chat,state,due=0):
        with self.db:
            self.db.execute('UPDATE performance_delivery SET state=?,due=?,attempts=attempts+? WHERE batch=? AND part=? AND chat=?',
              (state,due,int(state=='sending'),batch,part,chat))

    def retry(self,key,chat,delay):
        with self.db:
            self.db.execute('UPDATE outbox SET attempts=attempts+1,due=? WHERE id=? AND chat=?',
                            (now_ms()+int(delay*1000),key,chat))

    def prune(self,ttl):
        # Housekeeping is optional. Use a short-lived connection with bounded
        # batches so a locked or large SQLite table cannot freeze the asyncio
        # event loop that drives WebSocket monitoring and trading.
        db = self.db
        close = False
        if self.filename != ':memory:':
            try:
                db = sqlite3.connect(self.filename,timeout=1)
                db.execute('PRAGMA busy_timeout=1000')
                close = True
            except sqlite3.Error as exc:
                log.warning('PRUNE_SKIPPED type=%s detail=%s',type(exc).__name__,str(exc)[:120])
                return 0
        try:
            with db:
                cur = db.execute("""UPDATE outbox SET state='expired'
                    WHERE rowid IN (SELECT rowid FROM outbox
                    WHERE state='pending' AND stamp<? LIMIT 1000)""",(now_ms()-ttl,))
                expired = cur.rowcount
                cutoff = now_ms()-7*24*H
                db.execute("""DELETE FROM outbox WHERE rowid IN
                    (SELECT rowid FROM outbox WHERE state!='pending' AND stamp<? LIMIT 1000)""",(cutoff,))
                db.execute('''DELETE FROM signals WHERE rowid IN
                    (SELECT s.rowid FROM signals s WHERE s.stamp<?
                     AND NOT EXISTS (SELECT 1 FROM outbox o WHERE o.id=s.id) LIMIT 1000)''',(cutoff,))
                db.execute("""DELETE FROM performance_candidates WHERE rowid IN
                    (SELECT p.rowid FROM performance_candidates p WHERE p.stamp<?
                     AND NOT EXISTS (SELECT 1 FROM outbox o
                       WHERE o.id=p.id AND o.label='BOT' AND o.state='pending') LIMIT 1000)""",(cutoff,))
            return expired
        except sqlite3.Error as exc:
            log.warning('PRUNE_SKIPPED type=%s detail=%s',type(exc).__name__,str(exc)[:120])
            return 0
        finally:
            if close:
                db.close()

    def pending(self):
        return self.db.execute("SELECT count(*) FROM outbox WHERE state='pending'").fetchone()[0]


class TelegramError(Exception):
    def __init__(self,code,retry=0):
        self.code,self.retry = code,retry
        super().__init__(f'Telegram code {code}')


class BingXTradeError(Exception):
    def __init__(self,code,message='',body=None):
        self.code,self.message,self.body = code,message,body
        super().__init__(f'BingX code {code}: {message}')


class BingXTradeExecutor:
    """Guarded USDⓢ-M execution using only BingX's signed API.

    The executor is inert unless LIVE_TRADING_ENABLED=1 and both API secrets
    exist. Network ambiguity is reconciled by clientOrderId; it is never
    resolved by blindly submitting the same order again.
    """
    # FILLED stays in the historical no-repeat set, but it is not counted as
    # an open position: BingX positions remain the source of truth for that.
    ACTIVE_STATUSES = {'reserved','submitting','unknown','PENDING','NEW','PARTIALLYFILLED','FILLED'}
    OPEN_STATUSES = {'reserved','submitting','unknown','PENDING','NEW','PARTIALLYFILLED'}
    MANUAL_ACCOUNT_MODE = 'SAME_ACCOUNT_MANUAL'

    def __init__(self,scanner):
        self.scanner = scanner
        self.http = scanner.http
        self.store = scanner.store
        self.api_key = os.getenv('BINGX_API_KEY','').strip()
        self.secret = os.getenv('BINGX_SECRET_KEY','').strip()
        self.enabled = os.getenv('LIVE_TRADING_ENABLED','0').strip() == '1'
        self.base_url = os.getenv('BINGX_API_URL',API).rstrip('/')
        self.margin_type = os.getenv('TRADE_MARGIN_TYPE','CROSSED').upper()
        self.max_margin = env_decimal('TRADE_MAX_MARGIN_USDT','0.51')
        self.leverage_cap = int(env_decimal('TRADE_LEVERAGE_CAP','20'))
        self.tp_margin_pct = env_decimal('TRADE_TP_MARGIN_PCT','50')
        self.max_open_symbols = int(env_decimal('TRADE_MAX_OPEN_SYMBOLS','3'))
        self.manual_account_mode = os.getenv(
            'TRADE_MANUAL_ACCOUNT_MODE',self.MANUAL_ACCOUNT_MODE).upper()
        self.rules = {}
        self.dual_side = None
        self.lock = asyncio.Lock()
        if self.base_url not in LIVE_API_URLS:
            raise ValueError('BINGX_API_URL must be an official BingX endpoint')
        if self.margin_type not in ('CROSSED','ISOLATED'):
            raise ValueError('TRADE_MARGIN_TYPE must be CROSSED or ISOLATED')
        if self.manual_account_mode != self.MANUAL_ACCOUNT_MODE:
            raise ValueError('TRADE_MANUAL_ACCOUNT_MODE must be SAME_ACCOUNT_MANUAL')

    @property
    def configured(self):
        return bool(self.api_key and self.secret)

    def validate_config(self):
        if not self.enabled:
            return
        if not self.configured:
            raise RuntimeError('LIVE_TRADING_ENABLED requires BINGX_API_KEY and BINGX_SECRET_KEY')
        if not self.scanner.chats.get('BOT'):
            raise RuntimeError('Live trading requires the private Telegram BOT destination')

    @staticmethod
    def _order_object(data):
        if isinstance(data,dict) and isinstance(data.get('order'),dict):
            return data['order']
        return data if isinstance(data,dict) else {}

    async def _private(self,method,path,params=None,retry=True):
        if not self.configured:
            raise RuntimeError('BingX private API credentials are missing')
        attempts = NETWORK_RETRY_LIMIT if retry else 1
        for attempt in range(attempts):
            values = {k:v for k,v in (params or {}).items() if v is not None}
            values['timestamp'] = now_ms()
            values['recvWindow'] = 5000
            # BingX verifies the canonical parameter order. Sign the sorted
            # parameters and send that exact same order; passing the original dict
            # to aiohttp can otherwise reorder the query string and cause 100001.
            ordered = sorted(values.items(), key=lambda item: item[0])
            source = '&'.join(f'{key}={value}' for key,value in ordered)
            signature = hmac.new(self.secret.encode(),source.encode(),hashlib.sha256).hexdigest()
            request_params = ordered + [('signature',signature)]
            try:
                async with self.http.request(method,self.base_url+path,
                                             params=request_params,
                                             headers={'X-BX-APIKEY':self.api_key}) as resp:
                    body = await resp.json()
            except TRANSIENT_NETWORK_ERRORS as exc:
                if attempt + 1 >= attempts:
                    log.error('BINGX_PRIVATE_CONNECT_FAILED method=%s path=%s attempts=%d retry=%s type=%s detail=%s',
                              method,path,attempts,retry,type(exc).__name__,str(exc)[:160])
                    raise
                delay = min(NETWORK_RETRY_MAX_DELAY,2**attempt)
                log.warning('BINGX_PRIVATE_CONNECT_RETRY method=%s path=%s attempt=%d/%d delay=%ss',
                            method,path,attempt+1,attempts,delay)
                await asyncio.sleep(delay)
                continue
            if str(body.get('code')) != '0':
                raise BingXTradeError(body.get('code'),body.get('msg',''),body)
            return body.get('data',{})
        raise RuntimeError('BingX private request exhausted')

    async def _positions(self,retry=True):
        data = await self._private('GET',TRADE_POSITIONS_PATH,{'currency':'USDT'},retry=retry)
        if isinstance(data,dict):
            data = data.get('positions',data.get('data',[]))
        return data if isinstance(data,list) else []

    async def _sync_position_ownership(self,positions):
        """Refresh bot-owned positions without counting unrelated manual coins."""
        active = self.store.bot_position_symbols()
        inflight = self.store.trade_symbols_by_status(self.OPEN_STATUSES)
        current,bot_active,manual,bot_slots = classify_trade_positions(
            positions,active,inflight)
        for symbol in active-current:
            # The bot position has disappeared from BingX. Keep its order
            # history for the no-repeat rule, but release the active slot.
            self.store.set_bot_position(symbol,False,stamp=now_ms())
        if active-current:
            active = self.store.bot_position_symbols()
            current,bot_active,manual,bot_slots = classify_trade_positions(
                positions,active,inflight)
        return current,bot_active,manual,bot_slots

    async def _contract(self,symbol):
        if symbol not in self.rules:
            rows = await self.scanner.rest(TRADE_CONTRACTS_PATH,symbol=symbol)
            row = next((x for x in rows if x.get('symbol') == symbol),None)
            if not row:
                raise BingXTradeError('NO_CONTRACT',f'No contract rules for {symbol}')
            self.rules[symbol] = row
        return self.rules[symbol]

    async def _leverage(self,symbol,direction,retry=True):
        data = await self._private('GET',TRADE_LEVERAGE_PATH,{'symbol':symbol},retry=retry)
        key = 'maxLongLeverage' if direction == 'LONG' else 'maxShortLeverage'
        maximum = int(data.get(key) or 0)
        if maximum <= 0:
            raise BingXTradeError('NO_LEVERAGE',f'No maximum leverage returned for {symbol}')
        return min(self.leverage_cap,maximum)

    async def _ensure_margin(self,symbol,retry=True):
        current = await self._private('GET',TRADE_MARGIN_PATH,{'symbol':symbol},retry=retry)
        current_type = str(current.get('marginType','')).upper() if isinstance(current,dict) else ''
        if current_type != self.margin_type:
            await self._private('POST',TRADE_MARGIN_PATH,
                                {'symbol':symbol,'marginType':self.margin_type},retry=retry)

    async def _ensure_leverage(self,symbol,direction,leverage,retry=True):
        if self.dual_side is None:
            mode = await self._private('GET',TRADE_POSITION_MODE_PATH,{},retry=retry)
            self.dual_side = bool(mode.get('dualSidePosition')) if isinstance(mode,dict) else False
        side = direction if self.dual_side else 'BOTH'
        await self._private('POST',TRADE_LEVERAGE_PATH,
                            {'symbol':symbol,'side':side,'leverage':leverage},retry=retry)

    async def _trade_slot_check(self,symbol):
        """Read BingX positions immediately before a trade-preflight step."""
        positions = await self._positions(retry=False)
        _,_,manual,bot_slots = await self._sync_position_ownership(positions)
        if symbol in manual:
            return {
                'status':'manual_position_conflict',
                'message':f'⏭ Skipped {symbol}: manual position exists; it is not counted in bot slots'
            }
        if symbol in bot_slots:
            return {
                'status':'existing_bot_position',
                'message':f'⏭ Skipped {symbol}: existing bot position/order'
            }
        if len(bot_slots) >= self.max_open_symbols:
            return {
                'status':'max_open_symbols',
                'message':f'⛔ Skipped {symbol}: bot maximum of {self.max_open_symbols} symbols reached'
            }
        return {'status':'ready'}

    async def _prepare_trade(self,symbol,direction,entry_price):
        """Run one complete, non-ordering preflight attempt.

        Every attempt starts with a fresh position read.  The order POST is
        intentionally outside this method so it can remain single-shot.
        """
        slot = await self._trade_slot_check(symbol)
        if slot['status'] != 'ready':
            return slot

        contract = await self._contract(symbol)
        if str(contract.get('status')) != '1' or str(contract.get('apiStateOpen')).lower() != 'true':
            return {
                'status':'contract_closed',
                'message':f'⛔ Skipped {symbol}: opening is not allowed by BingX'
            }

        leverage = await self._leverage(symbol,direction,retry=False)
        await self._ensure_margin(symbol,retry=False)
        await self._ensure_leverage(symbol,direction,leverage,retry=False)

        # A manual or bot position could have appeared while the contract and
        # account settings were being checked. Re-read before calculating and
        # reserving the order.
        slot = await self._trade_slot_check(symbol)
        if slot['status'] != 'ready':
            return slot

        price = Decimal(str(entry_price))
        min_quantity = Decimal(str(contract.get('tradeMinQuantity') or '0'))
        min_usdt = Decimal(str(contract.get('tradeMinUSDT') or contract.get('tradeMinLimit') or '0'))
        try:
            quantity = trade_quantity(self.max_margin,leverage,price,
                                      int(contract.get('quantityPrecision') or 0),
                                      min_quantity,min_usdt)
            tp_price = trade_take_profit(price,quantity,self.max_margin,
                                         self.tp_margin_pct,direction,
                                         int(contract.get('pricePrecision') or 0))
        except ValueError as exc:
            log.info('TRADE_MINIMUM_REJECT %s detail=%s',symbol,str(exc)[:120])
            return {
                'status':'below_exchange_minimum',
                'message':f'⛔ Skipped {symbol}: 0.51 USDT margin is below BingX minimum or precision rules'
            }
        return {
            'status':'ready',
            'contract':contract,
            'leverage':leverage,
            'price':price,
            'quantity':quantity,
            'tp_price':tp_price
        }

    async def startup_check(self):
        self.validate_config()
        if not self.enabled:
            return
        await self._private('GET',TRADE_POSITION_MODE_PATH,{})
        await self._positions()
        log.info('LIVE_TRADING_API_CHECK PASS margin=%s max_margin=%s leverage_cap=%dx tp_margin=%s%%',
                 self.margin_type,self.max_margin,self.leverage_cap,self.tp_margin_pct)

    async def _query_order(self,symbol,client_order_id):
        return self._order_object(await self._private(
            'GET',TRADE_ORDER_DETAILS_PATH,
            {'symbol':symbol,'clientOrderId':client_order_id}))

    async def execute_signal(self,signal_id,symbol,direction,entry_price,stamp):
        if not self.enabled:
            return {'status':'disabled'}
        self.validate_config()
        if self.store.control_value('paused') == '1':
            await self.scanner.notify_trade(f'⏸ Trading paused; skipped {symbol} {direction}')
            return {'status':'paused'}
        async with self.lock:
            prepared = None
            for attempt in range(TRADE_PREFLIGHT_RETRY_LIMIT):
                try:
                    prepared = await self._prepare_trade(symbol,direction,entry_price)
                except TRANSIENT_NETWORK_ERRORS as exc:
                    if attempt + 1 < TRADE_PREFLIGHT_RETRY_LIMIT:
                        delay = min(TRADE_PREFLIGHT_MAX_DELAY,2**attempt)
                        log.warning(
                            'TRADE_PREFLIGHT_RETRY symbol=%s attempt=%d/%d type=%s delay=%ss',
                            symbol,attempt+1,TRADE_PREFLIGHT_RETRY_LIMIT,type(exc).__name__,delay)
                        await asyncio.sleep(delay)
                        continue
                    log.error(
                        'TRADE_PREFLIGHT_FAILED symbol=%s attempts=%d type=%s detail=%s',
                        symbol,TRADE_PREFLIGHT_RETRY_LIMIT,type(exc).__name__,str(exc)[:160])
                    await self.scanner.notify_trade(
                        f'⚠️ {symbol}: trade was not opened; BingX pre-trade connection failed '
                        f'after {TRADE_PREFLIGHT_RETRY_LIMIT} attempts.')
                    return {'status':'preflight_network_failed'}
                except BingXTradeError as exc:
                    await self.scanner.notify_trade(
                        f'❌ {symbol}: BingX pre-trade check rejected: {exc.code} {exc.message}')
                    return {'status':'preflight_rejected','code':exc.code}

                if prepared.get('status') != 'ready':
                    await self.scanner.notify_trade(prepared['message'])
                    return {'status':prepared['status']}
                break

            if not prepared or prepared.get('status') != 'ready':
                return {'status':'preflight_failed'}
            leverage = prepared['leverage']
            price = prepared['price']
            quantity = prepared['quantity']
            tp_price = prepared['tp_price']
            client_id = trade_client_order_id(signal_id)
            if not self.store.reserve_trade_order(signal_id,symbol,direction,client_id,
                                                  quantity,price,leverage,tp_price,stamp):
                log.info('TRADE_DUPLICATE_OR_ACTIVE %s',signal_id)
                return {'status':'duplicate_or_active'}
            side = 'BUY' if direction == 'LONG' else 'SELL'
            position_side = direction if self.dual_side else 'BOTH'
            take_profit = json.dumps({
                'type':'TAKE_PROFIT_MARKET',
                'stopPrice':float(tp_price),
                'workingType':'MARK_PRICE'
            },separators=(',',':'))
            params = {
                'symbol':symbol, 'side':side, 'positionSide':position_side,
                'type':'MARKET', 'quantity':str(quantity),
                'clientOrderId':client_id, 'takeProfit':take_profit
            }
            self.store.update_trade_order(signal_id,'submitting',stamp=now_ms())
            try:
                # This is the only opening-order submission. If its response
                # is uncertain, the caller records UNKNOWN and reconciles by
                # clientOrderId; it is never retried automatically.
                data = await self._private('POST',TRADE_ORDER_PATH,params,retry=False)
                order = self._order_object(data)
                # Always reconcile the returned order; never treat a transport
                # response alone as proof of a fill.
                try:
                    order = await self._query_order(symbol,client_id)
                except (aiohttp.ClientError,asyncio.TimeoutError,BingXTradeError):
                    self.store.update_trade_order(signal_id,'unknown',
                                                  order_id=order.get('orderId'),
                                                  error='order status could not be verified')
                    await self.scanner.notify_trade(
                        f'⚠️ {symbol} order sent but status is UNKNOWN. No retry was made. ID: {client_id}')
                    return {'status':'unknown','client_order_id':client_id}
            except TRANSIENT_NETWORK_ERRORS as exc:
                self.store.update_trade_order(signal_id,'unknown',error=type(exc).__name__)
                await self.scanner.notify_trade(
                    f'⚠️ {symbol} network uncertainty. Order was NOT resent. Reconciliation ID: {client_id}')
                return {'status':'unknown','client_order_id':client_id}
            except BingXTradeError as exc:
                self.store.update_trade_order(signal_id,'failed',error=f'{exc.code}:{exc.message}')
                await self.scanner.notify_trade(f'❌ {symbol} order rejected: {exc.code} {exc.message}')
                return {'status':'failed','code':exc.code}
            status = str(order.get('status') or 'UNKNOWN').upper()
            if status not in {'NEW','PENDING','FILLED','PARTIALLYFILLED','CANCELLED','FAILED'}:
                self.store.update_trade_order(signal_id,'unknown',
                                              order_id=str(order.get('orderId') or ''),
                                              error='unrecognized order status',stamp=now_ms())
                await self.scanner.notify_trade(
                    f'⚠️ {symbol} order status is UNKNOWN. No retry was made. ID: {client_id}')
                return {'status':'unknown','client_order_id':client_id}
            self.store.update_trade_order(signal_id,status,order_id=str(order.get('orderId') or ''),stamp=now_ms())
            if status in {'FILLED','PARTIALLYFILLED'}:
                self.store.set_bot_position(symbol,True,direction,quantity,now_ms())
            elif status in {'CANCELLED','FAILED'}:
                latest_positions = await self._positions()
                current_positions,_,_,_ = await self._sync_position_ownership(latest_positions)
                if symbol not in current_positions:
                    self.store.set_bot_position(symbol,False,direction,quantity,now_ms())
            icon = '✅' if status in {'NEW','PENDING','FILLED','PARTIALLYFILLED'} else '❌'
            await self.scanner.notify_trade(
                f'{icon} {symbol} {direction} {status}\nQty: {quantity}\nLeverage: {leverage}x\n'
                f'TP target: {tp_price}\nOrder ID: {order.get("orderId",client_id)}')
            return {'status':status,'order':order,'client_order_id':client_id}

    async def reconcile_unknown(self):
        if not self.enabled or not self.configured:
            return
        for signal_id,symbol,direction,client_id,status in self.store.unknown_trade_orders():
            try:
                order = await self._query_order(symbol,client_id)
            except BingXTradeError as exc:
                # A missing order is not permission to resubmit it. Keep it
                # unknown until the operator verifies it from BingX.
                log.warning('TRADE_RECONCILE_UNRESOLVED %s code=%s',client_id,exc.code)
                continue
            except (aiohttp.ClientError,asyncio.TimeoutError):
                continue
            new_status = str(order.get('status') or 'UNKNOWN').upper()
            self.store.update_trade_order(signal_id,new_status,order_id=str(order.get('orderId') or ''),stamp=now_ms())
            if new_status in {'FILLED','PARTIALLYFILLED'}:
                row = self.store.trade_order_by_client(client_id)
                if row:
                    self.store.set_bot_position(symbol,True,row[2],row[6],now_ms())
            elif new_status in {'CANCELLED','FAILED'}:
                positions = await self._positions()
                current,_,_,_ = await self._sync_position_ownership(positions)
                if symbol not in current:
                    self.store.set_bot_position(symbol,False,stamp=now_ms())
            await self.scanner.notify_trade(f'🔎 Reconciled {symbol} {new_status}; no duplicate order sent')

    async def status_text(self):
        if not self.enabled or not self.configured:
            return 'Trading executor is disabled or API credentials are missing.'
        positions = await self._positions()
        _,_,_,bot_slots = await self._sync_position_ownership(positions)
        rows = [p for p in positions if p.get('symbol') in bot_slots]
        if not rows:
            return 'No open bot positions. Manual positions are excluded.'
        return '\n'.join(
            f'{p.get("symbol")} {p.get("positionSide")} qty={p.get("positionAmt")} '
            f'entry={p.get("avgPrice")} pnl={p.get("unrealizedProfit")} '
            f'liq={p.get("liquidationPrice")}' for p in rows)

    async def close_all(self):
        if not self.enabled or not self.configured:
            return 'Trading executor is disabled or API credentials are missing.'
        positions = await self._positions()
        _,_,_,bot_slots = await self._sync_position_ownership(positions)
        self.store.set_control_value('paused','1')
        if not bot_slots:
            return 'No open bot positions. Manual positions were not touched.'
        results = []
        for symbol in sorted(bot_slots):
            await self._private('DELETE',TRADE_CANCEL_ALL_PATH,{'symbol':symbol})
            result = await self._private('POST',TRADE_CLOSE_ALL_PATH,{'symbol':symbol})
            results.append(f'{symbol}: {str(result)[:300]}')
        return ('Bot close-all requests sent; manual positions on other symbols were not touched.\n' +
                '\n'.join(results))


class Scanner:
    def __init__(self,session,store,continuous=False,timeframe='1h',parent=None):
        self.http,self.store,self.continuous = session,store,continuous
        self.timeframe,self.parent = timeframe,parent
        self.period,self.low,self.high = FRAMES[timeframe]
        self.offsets = {}
        self.extra_frames = []
        self.history_short = set()
        self.frame_gate = False
        self.states,self.vol = {},{}
        self.btc = BTCTrend()
        self.jobs = asyncio.PriorityQueue()
        self.serial = 0
        self.rest_lock = asyncio.Lock()
        self.last_rest = 0.0
        self.token = os.getenv('TELEGRAM_BOT_TOKEN','').strip()
        self.chats = {k:v for k,v in {'BOT':os.getenv('TELEGRAM_CHAT_ID','').strip(),
                     'VIP':os.getenv('TELEGRAM_VIP_CHAT_ID','').strip()}.items() if v}
        if not self.token:
            self.chats = {}
        self.wake = {k:asyncio.Event() for k in self.chats}
        self.stats = Counter()
        self.examples = set()
        self.started = time.monotonic()
        self.empty_since = self.good_since = None
        self.rsi_min,self.rsi_max = 100.,0.
        self.ttl = int(os.getenv('ALERT_TTL_SECONDS','300'))*1000
        if self.ttl < 10_000:
            raise ValueError('ALERT_TTL_SECONDS too small')
        self.retry_handles = set()
        self.media_tasks = set()
        self.trade_tasks = set()
        self.trade_executor = BingXTradeExecutor(self)
        self.control_task = None
        self.trade_reconcile_task = None
        heartbeat = os.getenv('SCANNER_HEARTBEAT','').strip()
        self.heartbeat_path = Path(heartbeat) if heartbeat else None
        if self.heartbeat_path:
            self.heartbeat_path.parent.mkdir(parents=True,exist_ok=True)

    def storage_symbol(self,s):
        return s if self.parent is None else f'{self.timeframe}:{s}'

    def write_heartbeat(self,marker='alive'):
        """Publish a cheap liveness marker for the workflow watchdog."""
        if self.heartbeat_path is None or self.parent is not None:
            return
        tmp = self.heartbeat_path.with_name(self.heartbeat_path.name+'.tmp')
        try:
            tmp.write_text(f'{now_ms()} {marker}\n',encoding='ascii')
            os.replace(tmp,self.heartbeat_path)
        except OSError as exc:
            log.warning('HEARTBEAT_WRITE_ERROR type=%s detail=%s',type(exc).__name__,str(exc)[:120])

    def boundary(self,s,stamp=None):
        if self.timeframe == '1h' and stamp is None:
            return hour()
        stamp = now_ms() if stamp is None else stamp
        offset = self.offsets.get(s,0)
        return (stamp-offset)//self.period*self.period+offset

    def blocked(self,s):
        return self.states[s].quarantine or (self.parent is not None and self.parent.states[s].quarantine)

    async def rest(self,path,**params):
        if self.parent is not None:
            # Share the original REST limiter, prioritizing initial 1H history.
            while any(st.pending and not st.rows for st in self.parent.states.values() if not st.quarantine):
                await asyncio.sleep(.25)
            return await self.parent.rest(path,**params)
        async with self.rest_lock:
            for attempt in range(NETWORK_RETRY_LIMIT):
                try:
                    await asyncio.sleep(max(0,1.1-(time.monotonic()-self.last_rest)))
                    self.last_rest = time.monotonic()
                    async with self.http.get(API+path,params=params) as resp:
                        if resp.status == 429:
                            await asyncio.sleep(5)
                        resp.raise_for_status()
                        body = await resp.json()
                    if str(body.get('code')) != '0':
                        raise RuntimeError('BingX code '+str(body.get('code')))
                    return body['data']
                except TRANSIENT_NETWORK_ERRORS as exc:
                    if attempt + 1 >= NETWORK_RETRY_LIMIT:
                        log.error('REST_CONNECT_FAILED path=%s attempts=%d type=%s detail=%s',
                                  path,NETWORK_RETRY_LIMIT,type(exc).__name__,str(exc)[:160])
                        raise
                    delay = min(NETWORK_RETRY_MAX_DELAY,2**attempt)
                    log.warning('REST_CONNECT_RETRY path=%s attempt=%d/%d type=%s delay=%ss',
                                path,attempt+1,NETWORK_RETRY_LIMIT,type(exc).__name__,delay)
                    await asyncio.sleep(delay)

    async def universe(self):
        trad = await self.rest('/openApi/swap/v1/quote/tradingSchedule')
        noncrypto = {x['symbol'] for x in trad}
        rows = await self.rest('/openApi/swap/v2/quote/contracts')
        result = []
        for x in rows:
            s = x['symbol']
            launch = int(x.get('launchTime') or 0)
            if (s.endswith('-USDT') and s not in EXCLUDED and s not in noncrypto and
                str(x.get('status')) == '1' and 0 < launch <= now_ms()-MIN_AGE_DAYS*24*H):
                result.append(s)
        if SAMPLE:
            result = [s for s in result if s in ('BTC-USDT','ETH-USDT','SOL-USDT','XRP-USDT','ADA-USDT')]
        if len(result) < (3 if SAMPLE else 1):
            raise RuntimeError('No eligible markets')
        return list(dict.fromkeys(result))

    def schedule(self,s,priority=0):
        st = self.states[s]
        if st.pending or self.blocked(s):
            return
        st.pending = True
        self.serial += 1
        self.jobs.put_nowait((priority,self.serial,s))

    def retry_history(self,s,delay):
        # Keep failed symbols out of the way of other history requests.
        loop = asyncio.get_running_loop()
        handle = None
        def later():
            self.retry_handles.discard(handle)
            self.states[s].pending = False
            self.schedule(s,20)
        handle = loop.call_later(delay,later)
        self.retry_handles.add(handle)

    async def markets(self):
        syms = await self.universe() if self.parent is None else list(self.parent.states)
        excluded = self.store.quarantined()
        for s in syms:
            st = self.states[s] = State()
            if self.storage_symbol(s) in excluded or (self.parent is not None and self.parent.states[s].quarantine):
                st.quarantine = True
                continue
            cached = self.store.load(self.storage_symbol(s),self.period)
            if cached:
                rows,source = cached
                self.offsets[s] = rows[-1][0] % self.period
                st.load(rows,source)
                # Only confirmed REST cache can become ready without repair.
                st.ready = rows[-1][0] == self.boundary(s)-self.period and source in ('REST','REST-TAIL')
                if st.ready:
                    self.stats['cache_hit'] += 1
                    continue
                if source not in ('REST','REST-TAIL'):
                    st.source = 'CACHE-UNVERIFIED'
            self.schedule(s,10)
        if all(st.quarantine for st in self.states.values()):
            raise RuntimeError('All markets quarantined')
        log.info(('MARKET' if self.parent is None else 'FRAME_MARKET '+self.timeframe)+' eligible=%d strict=%s sample=%s cache_ready=%d persisted_quarantine=%d',
                 len(self.states),STRICT,SAMPLE,self.stats['cache_hit'],len(excluded))

    async def history_worker(self):
        while True:
            _,_,s = await self.jobs.get()
            st = self.states[s]
            try:
                if self.blocked(s) or (st.ready and st.rows and st.rows[-1][0] == self.boundary(s)-self.period):
                    st.pending = False
                    continue
                h = self.boundary(s)
                if now_ms()-h < 2500:
                    await asyncio.sleep(max(0,(2500-(now_ms()-h))/1000))
                h = self.boundary(s)
                old = dict(st.rows)
                gap = (h-st.rows[-1][0])//self.period if st.rows else HISTORY
                # On restart, recheck the entire cached window if inferred.
                # During a live boundary repair verify only a small tail.
                limit = HISTORY+1 if not st.rows or gap > 20 else max(4,gap+3)
                if st.source == 'CACHE-UNVERIFIED':
                    limit = HISTORY+1
                data = await self.rest('/openApi/swap/v3/quote/klines',symbol=s,interval=self.timeframe,limit=limit)
                self.stats['rest_history'] += 1
                if self.timeframe == '1d' and data:
                    offsets = {int(x['time']) % self.period for x in data}
                    if len(offsets) != 1 or next(iter(offsets)) % H:
                        raise ValueError('inconsistent daily candle alignment')
                    offset = next(iter(offsets))
                    if s in self.offsets and self.offsets[s] != offset:
                        raise ValueError('daily candle alignment changed')
                    self.offsets[s] = offset
                    # First discovery may have a different offset than UTC midnight.
                    h = self.boundary(s) if not st.rows else h
                fresh = {int(x['time']):positive(x['close']) for x in data if int(x['time']) < h}
                if self.boundary(s) != h:
                    st.pending = False
                    self.schedule(s)
                    continue
                # If a WS roll completed while REST was in flight, reconcile current state.
                old = dict(st.rows)
                corrections = sum(t in old and old[t] != p for t,p in fresh.items())
                old.update(fresh)
                rows = sorted(old.items())[-HISTORY:]
                if self.timeframe == '1d' and 0 < len(rows) < MIN_HISTORY and h-self.period in fresh:
                    st.ready = False
                    st.pending = False
                    st.quarantine = True  # session-only, retry on next session
                    self.history_short.add(s)
                    log.info('FRAME_SHORT_HISTORY %s %s candles=%d required=%d',self.timeframe,s,len(rows),MIN_HISTORY)
                    continue
                if h-self.period not in fresh or not valid_rows(rows,h-self.period,self.period):
                    raise ValueError('missing or non-contiguous candles')
                if self.blocked(s):
                    st.pending = False
                    continue
                prior_source = st.source
                source = 'REST' if limit >= HISTORY+1 else ('REST-TAIL' if prior_source in ('REST','REST-TAIL') else 'REST-TAIL-UNVERIFIED')
                st.load(rows,source)
                self.store.save(self.storage_symbol(s),st)
                st.failures = 0
                st.pending = False
                if corrections:
                    self.stats['corrections'] += corrections
                    log.warning('REST_CORRECTION %s count=%d',self.storage_symbol(s),corrections)
                log.info('READY %s candles=%d source=%s',self.storage_symbol(s),len(rows),st.source)
                self.evaluate(s)
            except (aiohttp.ClientError, asyncio.TimeoutError, ValueError, KeyError, TypeError, RuntimeError) as e:
                # A live WS rollover may have made the history request obsolete.
                if st.ready and st.rows and st.rows[-1][0] == self.boundary(s)-self.period:
                    st.pending = False
                    continue
                # BingX code 100410 is a symbol/timeframe data rejection seen
                # on some daily-history requests. Retrying it repeatedly only
                # wastes the shared REST slot; the 1D overlay can safely skip
                # that symbol while the 1H scanner continues.
                if self.timeframe == '1d' and 'BingX code 100410' in str(e):
                    st.ready = False
                    st.pending = False
                    st.quarantine = True
                    self.history_short.add(s)
                    log.warning('FRAME_1D_SKIP %s reason=BINGX_CODE_100410',s)
                    continue
                st.ready = False
                st.failures += 1
                log.warning('HISTORY %s attempt=%d error=%s detail=%s',self.storage_symbol(s),st.failures,type(e).__name__,str(e)[:120])
                if st.failures >= 3:
                    st.quarantine = True
                    st.pending = False
                    self.store.quarantine(self.storage_symbol(s))
                    log.warning('QUARANTINED %s',self.storage_symbol(s))
                else:
                    self.retry_history(s, min(30,2**st.failures))
            finally:
                self.jobs.task_done()

    def evaluate(self,s):
        st = self.states[s]
        h = self.boundary(s)
        t,p = st.live
        if self.blocked(s) or not st.connected or t != h or not st.rows or now_ms()-st.last_kline > FRESH_MS:
            return
        last = st.rows[-1][0]
        if last != h-self.period:
            previous = st.seen.get(h-self.period)
            tr_time,tr_price = st.trades.get(h-self.period,(0,0.))
            clean = (not STRICT and st.ready and st.continuity and last == h-2*self.period and
                     previous is not None and h-self.period <= tr_time < h and
                     math.isclose(previous,tr_price,rel_tol=1e-12,abs_tol=0))
            if clean:
                st.roll(h-self.period,previous)
                self.store.save(self.storage_symbol(s),st)
                self.stats['roll_ws'] += 1
                log.info('ROLLOVER %s source=WS-INFERRED delay_ms=%d',self.storage_symbol(s),now_ms()-h)
            else:
                if now_ms()-h >= BOUNDARY_GRACE_MS:
                    self.schedule(s)
                return
        if not st.ready:
            return
        if st.boundary != h:
            previous_boundary = st.boundary
            st.boundary = h
            log.info('%s %s source=%s delay_ms=%d', 'BOUNDARY_READY' if previous_boundary else 'INITIAL_READY',self.storage_symbol(s),st.source,max(0,now_ms()-h))
        start = time.monotonic_ns()
        v = st.value(p)
        st.rsi_value = v
        self.stats['rsi_evaluations'] += 1
        self.rsi_min = min(self.rsi_min,v)
        self.rsi_max = max(self.rsi_max,v)
        # Periodic independent numeric checks, plus every ordinary threshold
        # candidate.  The live value is audited, but it is never used as the
        # final 1H signal value: the deceleration path uses closed candles.
        live_direction = direction(v,self.timeframe)
        candidate = live_direction is not None and (t,live_direction) not in st.sent
        if candidate or min(abs(v-self.low),abs(v-self.high)) < 1e-10 or now_ms()-st.audited_at >= 60_000:
            ref = reference_rsi([x[1] for x in st.rows]+[p])
            err = abs(ref-v)
            self.stats['rsi_audits'] += 1
            st.audited_at = now_ms()
            if err > 1e-7 or (direction(ref,self.timeframe) != live_direction and min(abs(v-self.low),abs(v-self.high)) > 1e-10):
                self.stats['rsi_mismatch'] += 1
                st.ready = False
                self.store.invalidate(self.storage_symbol(s))
                self.schedule(s)
                log.error('RSI_MISMATCH %s error=%.10g',self.storage_symbol(s),err)
                return
            if min(abs(v-self.low),abs(v-self.high)) < 1e-10:
                v = ref
                live_direction = direction(v,self.timeframe)
        if self.timeframe == '1h':
            # The direct impulse path fires on the live RSI threshold
            # crossing.  If it does not fire, keep evaluating the independent
            # closed-candle RS-deceleration path.
            signal = direct_impulse_signal(st.rows,v) or deceleration_signal(st.rows)
        else:
            # Keep the existing 1D overlay informational and unchanged.
            signal = None
            if live_direction is not None:
                signal = {'direction': live_direction, 'rsi': v,
                          'growth': (), 'd1': None, 'd2': None,
                          'price_confirmed': True}
        if not signal:
            return
        d = signal['direction']
        self.stats['threshold_hits'] += 1
        st.sent = {k for k in st.sent if k[0] >= t-self.period}
        if (t,d) in st.sent:
            return
        stamp = now_ms()
        volume = (self.vol if self.parent is None else self.parent.vol).get(s)
        btc_arrow = (self.btc if self.parent is None else self.parent.btc).arrow(stamp)
        text = format_alert(s,t,d,p,stamp,volume,btc_arrow,self.timeframe)
        spec = alert_spec(s,t,d,p,stamp,volume,btc_arrow,self.timeframe)
        try:
            photo = GoldenImageEngine.alert(spec)
        except Exception as exc:
            # Keep the no-caption image contract even if a runner has a font
            # problem: the compatibility card is still generated in memory.
            log.error('GOLDEN_IMAGE_RENDER_ERROR type=%s',type(exc).__name__)
            photo = render_legacy_image(text)
        inserted = self.store.add(self.storage_symbol(s),t,d,stamp,text,self.chats,
                                   entry=p,timeframe=self.timeframe,photo=photo,
                                   image_spec=json.dumps(spec,separators=(',',':')),
                                   priority=0)
        st.sent.add((t,d))
        if inserted:
            self.stats['detected'] += 1
            self.stats[d] += 1
            if self.timeframe == '1h':
                if signal.get('trigger') == 'RSI_THRESHOLD_DIRECT':
                    log.info('IMPULSE_THRESHOLD_PASS %s direction=%s RSI=%.8f trigger=live_threshold',
                             self.storage_symbol(s),d,signal['rsi'])
                else:
                    g1,g2,g3 = signal['growth']
                    log.info('DECELERATION_PASS %s direction=%s RSI=%.8f G=%.2f,%.2f,%.2f D1=%.2f D2=%.2f',
                             self.storage_symbol(s),d,signal['rsi'],g1,g2,g3,
                             signal['d1'],signal['d2'])
            log.info('SIGNAL %s %s RSI=%.8f calc_and_store_ms=%.3f base=%s',
                     self.storage_symbol(s),d,signal['rsi'],(time.monotonic_ns()-start)/1e6,st.source)
            # Only 1H signals can open a live position. The 1D overlay remains
            # an informational alert and is never submitted to BingX.
            if self.timeframe == '1h' and self.trade_executor.enabled:
                signal_id = f'{self.storage_symbol(s)}:{t}:{d}'
                task = asyncio.create_task(
                    self.execute_trade_signal(signal_id,s,d,p,stamp))
                self.trade_tasks.add(task)
                task.add_done_callback(self.trade_tasks.discard)
            for event in self.wake.values():
                event.set()
            if not self.chats:
                log.info('DRY_RUN %s %s',s,d)

    async def execute_trade_signal(self,signal_id,symbol,direction_name,entry_price,stamp):
        """Run one guarded trade and keep failures visible to the operator."""
        try:
            return await self.trade_executor.execute_signal(
                signal_id,symbol,direction_name,entry_price,stamp)
        except asyncio.CancelledError:
            raise
        except Exception as exc:
            log.error('TRADE_TASK_ERROR %s type=%s detail=%s',
                      signal_id,type(exc).__name__,str(exc)[:160])
            await self.notify_trade(
                f'❌ Trade was not opened for {symbol}: {type(exc).__name__}')
            return {'status':'error','error':type(exc).__name__}

    def kline(self,s,t,p):
        st = self.states[s]
        h = self.boundary(s)
        if self.blocked(s) or (self.timeframe == '1d' and s not in self.offsets) or (t-self.offsets.get(s,0)) % self.period or not h-self.period <= t <= h:
            return
        if t == h-self.period:
            st.seen[t] = p
            if st.rows and st.rows[-1][0] == t and st.source == 'WS-INFERRED' and st.rows[-1][1] != p:
                st.ready = False
                st.continuity = False
                self.store.invalidate(self.storage_symbol(s))
                self.schedule(s)
                self.stats['late_corrections'] += 1
                log.warning('LATE_CORRECTION %s',self.storage_symbol(s))
            self.evaluate(s)
            return
        if st.last_kline and now_ms()-st.last_kline > FRESH_MS:
            st.continuity = False
        if st.live[0] != t:
            st.first_live = now_ms()
        st.live = (t,p)
        st.seen[t] = p
        st.seen = {k:v for k,v in st.seen.items() if k >= h-self.period}
        st.last_kline = now_ms()
        self.evaluate(s)
        if st.ready and st.rows and st.rows[-1][0] == h-self.period:
            st.continuity = True

    def observe(self,kind,detail):
        self.stats[kind] += 1
        if kind not in self.examples:
            self.examples.add(kind)
            log.info('WS_SAMPLE %s %s',kind,str(detail)[:350])

    def frame(self,x,active):
        topic = x.get('dataType','')
        s = topic.split('@')[0]
        if s not in self.states or s not in active:
            self.observe('unknown',{'keys':list(x),'topic':topic})
            return
        st = self.states[s]
        if self.blocked(s):
            return
        data = x.get('data')
        if topic.endswith('@kline_'+self.timeframe):
            rows = parse_klines(data,self.period)
            self.observe('kline_list' if isinstance(data,list) else 'kline_dict',{'topic':topic,'data':data})
            event = int(x.get('ts') or 0)
            if event and event < st.last_event:
                self.stats['out_of_order'] += 1
                return
            if event:
                st.last_event = event
            for t,p in rows:
                self.kline(s,t,p)
        elif topic.endswith('@trade'):
            trades = data if isinstance(data,list) else [data]
            if not trades:
                return
            for tr in trades:
                tt = int(tr['T'])
                th = self.boundary(s,tt)
                if self.boundary(s)-self.period <= th <= self.boundary(s) and tt >= st.trades.get(th,(0,0))[0] and tt <= now_ms()+5000:
                    price = positive(tr['p'])
                    old_trade = st.trades.get(th,(0,0.))
                    st.trades[th] = (tt,price)
                    if (th == self.boundary(s)-self.period and st.source == 'WS-INFERRED' and st.rows and
                        st.rows[-1][0] == th and tt > old_trade[0] and
                        not math.isclose(st.rows[-1][1],price,rel_tol=1e-12,abs_tol=0)):
                        st.ready = False
                        st.continuity = False
                        self.store.invalidate(self.storage_symbol(s))
                        self.schedule(s)
                        self.stats['late_corrections'] += 1
                        log.warning('LATE_TRADE_CORRECTION %s',self.storage_symbol(s))
                    st.trades = {k:v for k,v in st.trades.items() if k >= self.boundary(s)-self.period}
            self.observe('trade',{'topic':topic,'data':data})
            if st.rows and st.rows[-1][0] != self.boundary(s)-self.period:
                self.evaluate(s)
        else:
            self.observe('unknown_topic',topic)

    async def socket(self,symbols):
        delay = 1
        while True:
            active = [s for s in symbols if not self.blocked(s)]
            if not active:
                return
            try:
                async with self.http.ws_connect(WS,heartbeat=25,max_msg_size=8*1024*1024) as ws:
                    ids = {}
                    active_set = set(active)
                    self.stats['connections'] += 1
                    log.info('WS_CONNECTED group=%s symbols=%d',active[0],len(active))
                    last_market = time.monotonic()
                    for s in active:
                        st = self.states[s]
                        st.connected = True
                        st.continuity = False
                        st.live = (0,0.)
                        st.last_kline = st.last_event = 0
                        st.seen.clear()
                        st.trades.clear()
                        if st.rows and st.rows[-1][0] != self.boundary(s)-self.period:
                            st.ready = False
                            self.schedule(s)
                    async def subscribe():
                        for s in active:
                            for topic in ('kline_'+self.timeframe,'trade'):
                                i = uuid.uuid4().hex
                                ids[i] = (s,topic)
                                await ws.send_json({'id':i,'reqType':'sub','dataType':s+'@'+topic})
                                await asyncio.sleep(.08)
                    sub = asyncio.create_task(subscribe())
                    try:
                        while True:
                            m = await asyncio.wait_for(ws.receive(),timeout=45)
                            if sub.done():
                                sub.result()
                            if m.type == aiohttp.WSMsgType.BINARY:
                                raw = gzip.decompress(m.data).decode() if m.data[:2] == b'\x1f\x8b' else m.data.decode()
                            elif m.type == aiohttp.WSMsgType.TEXT:
                                raw = m.data
                            else:
                                break
                            self.stats['frames'] += 1
                            if time.monotonic()-last_market > 90:
                                raise RuntimeError('No market frames for 90s')
                            if raw.strip() == 'Ping':
                                self.stats['ping'] += 1
                                await ws.send_str('Pong')
                                continue
                            try:
                                x = json.loads(raw)
                                if not isinstance(x,dict):
                                    raise ValueError('non-object')
                                if str(x.get('code',0)) != '0':
                                    self.stats['rejected'] += 1
                                    log.warning('WS_REJECT group=%s code=%s',active[0],x.get('code'))
                                    raise RuntimeError('subscription rejected')
                                if x.get('id') in ids and not x.get('data'):
                                    self.stats['ack'] += 1
                                    continue
                                before = sum(self.stats[k] for k in ('kline_list','kline_dict','trade'))
                                self.frame(x,active_set)
                                if sum(self.stats[k] for k in ('kline_list','kline_dict','trade')) > before:
                                    last_market = time.monotonic()
                                    delay = 1
                            except (ValueError,KeyError,TypeError,AttributeError) as e:
                                self.stats['bad'] += 1
                                if self.stats['bad'] <= 10 or self.stats['bad']%100 == 0:
                                    log.warning('BAD_WS_FRAME %s',type(e).__name__)
                    finally:
                        sub.cancel()
                        await asyncio.gather(sub,return_exceptions=True)
            except (aiohttp.ClientError,asyncio.TimeoutError,RuntimeError,ValueError,OSError) as e:
                self.stats['reconnect'] += 1
                log.warning('WS_RECONNECT group=%s error=%s',active[0],type(e).__name__)
            finally:
                for s in active:
                    self.states[s].connected = False
                    self.states[s].continuity = False
            await asyncio.sleep(delay)
            delay = min(30,delay*2)

    async def btc_socket(self):
        # Own socket; a rejected subscription or disconnect cannot reset the
        # hourly scanner's sockets, and no extra REST quota is consumed.
        backoff = 1
        while True:
            self.btc = BTCTrend()
            try:
                async with self.http.ws_connect(WS,heartbeat=25,max_msg_size=1024*1024) as ws:
                    await ws.send_json({'id':uuid.uuid4().hex,'reqType':'sub','dataType':BTC_TOPIC})
                    last_market = time.monotonic()
                    while True:
                        m = await asyncio.wait_for(ws.receive(),timeout=45)
                        if m.type == aiohttp.WSMsgType.BINARY:
                            raw = gzip.decompress(m.data).decode() if m.data[:2] == b'\x1f\x8b' else m.data.decode()
                        elif m.type == aiohttp.WSMsgType.TEXT:
                            raw = m.data
                        else:
                            break
                        if raw.strip() == 'Ping':
                            await ws.send_str('Pong')
                        else:
                            try:
                                x = json.loads(raw)
                                if not isinstance(x,dict):
                                    raise ValueError('non-object')
                                if str(x.get('code',0)) != '0':
                                    raise RuntimeError('BTC 6H subscription rejected')
                                if not x.get('data'):
                                    if time.monotonic()-last_market > 45:
                                        raise RuntimeError('No current BTC 6H data for 45s')
                                    continue
                                previous = self.btc.candle
                                if self.btc.update(x,now_ms()):
                                    last_market = time.monotonic()
                                    backoff = 1
                                    if self.btc.candle != previous:
                                        log.info('BTC_6H_READY candle=%s open=%s close=%s',clock(self.btc.candle),self.btc.opening,self.btc.closing)
                            except (ValueError,KeyError,TypeError,AttributeError,OverflowError) as e:
                                self.stats['btc_bad'] += 1
                                if self.stats['btc_bad'] <= 5:
                                    log.warning('BTC_6H_BAD_FRAME type=%s',type(e).__name__)
                        if time.monotonic()-last_market > 45:
                            raise RuntimeError('No current BTC 6H data for 45s')
            except (aiohttp.ClientError,asyncio.TimeoutError,RuntimeError,ValueError,OSError,EOFError) as e:
                self.stats['btc_reconnect'] += 1
                log.warning('BTC_6H_RECONNECT type=%s',type(e).__name__)
            finally:
                self.btc = BTCTrend()
            await asyncio.sleep(backoff)
            backoff = min(30,backoff*2)

    async def ticker(self):
        while True:
            try:
                data = await self.rest('/openApi/swap/v2/quote/ticker')
                self.vol = {x['symbol']:float(x['quoteVolume']) for x in data if x.get('quoteVolume') is not None}
            except (aiohttp.ClientError,asyncio.TimeoutError,RuntimeError,ValueError,KeyError,TypeError) as e:
                log.warning('TICKER %s',type(e).__name__)
            await asyncio.sleep(60)

    async def tg(self,method,payload):
        endpoint = 'https://api.telegram.org/bot'+self.token+'/'+method
        for attempt in range(NETWORK_RETRY_LIMIT):
            try:
                async with self.http.post(endpoint,json=payload) as resp:
                    try:
                        body = await resp.json()
                    except (aiohttp.ContentTypeError,ValueError):
                        raise TelegramError(resp.status) from None
                    if not body.get('ok'):
                        raise TelegramError(int(body.get('error_code') or resp.status),
                                            float(body.get('parameters',{}).get('retry_after',0)))
                    return body['result']
            except TRANSIENT_NETWORK_ERRORS as exc:
                if attempt + 1 >= NETWORK_RETRY_LIMIT:
                    log.error('TELEGRAM_CONNECT_FAILED method=%s attempts=%d type=%s detail=%s',
                              method,NETWORK_RETRY_LIMIT,type(exc).__name__,str(exc)[:160])
                    raise
                delay = min(NETWORK_RETRY_MAX_DELAY,2**attempt)
                log.warning('TELEGRAM_CONNECT_RETRY method=%s attempt=%d/%d type=%s delay=%ss',
                            method,attempt+1,NETWORK_RETRY_LIMIT,type(exc).__name__,delay)
                await asyncio.sleep(delay)

    async def notify_trade(self,text):
        """Send execution state only to the private BOT chat."""
        chat = self.chats.get('BOT')
        if not chat or not self.token:
            return
        try:
            await self.tg('sendMessage',{'chat_id':chat,'text':str(text)[:3900]})
        except (TelegramError,aiohttp.ClientError,asyncio.TimeoutError) as exc:
            log.warning('TRADE_TELEGRAM_NOTIFY_FAILED type=%s',type(exc).__name__)

    async def send_trade_control_panel(self):
        if not self.trade_executor.enabled or not self.chats.get('BOT'):
            return
        paused = self.store.control_value('paused') == '1'
        await self.tg('sendMessage',{
            'chat_id':self.chats['BOT'],
            'text':('⚙️ AlHakimi automatic trading control\n'
                     f'State: {"PAUSED" if paused else "ACTIVE"}\n'
                     'Use the buttons only for emergency control.'),
            'reply_markup':{'inline_keyboard':[
                [{'text':'⏸ Pause new trades','callback_data':'trade_pause'},
                 {'text':'▶️ Resume trades','callback_data':'trade_resume'}],
                [{'text':'🚨 Close all positions','callback_data':'trade_close_prompt'},
                 {'text':'📊 Status','callback_data':'trade_status'}]
            ]}
        })

    @staticmethod
    def _update_chat_id(update):
        message = update.get('message') or update.get('callback_query',{}).get('message') or {}
        return str(message.get('chat',{}).get('id',''))

    async def _handle_trade_control(self,update):
        if self._update_chat_id(update) != str(self.chats.get('BOT','')):
            return
        callback = update.get('callback_query')
        if callback:
            await self.tg('answerCallbackQuery',{'callback_query_id':callback.get('id','')})
            action = callback.get('data','')
        else:
            message = update.get('message') or {}
            action = str(message.get('text','')).split()[0].lower()
        if action in ('trade_pause','/pause'):
            self.store.set_control_value('paused','1')
            await self.notify_trade('⏸ New automatic entries are paused.')
        elif action in ('trade_resume','/resume'):
            self.store.set_control_value('paused','0')
            await self.notify_trade('▶️ Automatic entries resumed.')
        elif action in ('trade_close_prompt','/close_all'):
            await self.tg('sendMessage',{
                'chat_id':self.chats['BOT'],
                'text':'⚠️ Confirm emergency close of all BingX positions:',
                'reply_markup':{'inline_keyboard':[
                    [{'text':'✅ Confirm close all','callback_data':'trade_close_confirm'},
                     {'text':'❌ Cancel','callback_data':'trade_close_cancel'}]
                ]}
            })
        elif action == 'trade_close_confirm':
            try:
                await self.notify_trade(await self.trade_executor.close_all())
            except (BingXTradeError,aiohttp.ClientError,asyncio.TimeoutError) as exc:
                await self.notify_trade(f'❌ Emergency close failed: {type(exc).__name__}')
        elif action in ('trade_close_cancel',):
            await self.notify_trade('Emergency close cancelled.')
        elif action in ('trade_status','/status'):
            try:
                await self.notify_trade(await self.trade_executor.status_text())
            except (BingXTradeError,aiohttp.ClientError,asyncio.TimeoutError) as exc:
                await self.notify_trade(f'❌ Status query failed: {type(exc).__name__}')

    async def telegram_control_loop(self):
        """Poll private Telegram updates for the emergency control buttons."""
        offset = int(self.store.control_value('telegram_update_offset','0'))
        while True:
            try:
                updates = await self.tg('getUpdates',{
                    'offset':offset, 'timeout':10,
                    'allowed_updates':['message','callback_query']
                })
                for update in updates:
                    update_id = int(update.get('update_id',offset))
                    offset = max(offset,update_id+1)
                    self.store.set_control_value('telegram_update_offset',offset)
                    await self._handle_trade_control(update)
            except asyncio.CancelledError:
                raise
            except (TelegramError,aiohttp.ClientError,asyncio.TimeoutError,ValueError) as exc:
                log.warning('TRADE_TELEGRAM_CONTROL_ERROR type=%s',type(exc).__name__)
                await asyncio.sleep(2)

    async def tg_photo(self,method,chat,photo,message_id=None):
        """Call sendPhoto/editMessageMedia with no caption field."""
        form = aiohttp.FormData()
        form.add_field('chat_id', str(chat))
        if method == 'editMessageMedia':
            if message_id is None:
                raise ValueError('message_id required for editMessageMedia')
            form.add_field('message_id', str(message_id))
            form.add_field('media', json.dumps({'type':'photo','media':'attach://photo'}),
                           content_type='application/json')
        form.add_field('photo', photo, filename='alhakimi.png', content_type='image/png')
        async with self.http.post('https://api.telegram.org/bot'+self.token+'/'+method,data=form) as resp:
            try:
                body = await resp.json()
            except (aiohttp.ContentTypeError,ValueError):
                raise TelegramError(resp.status) from None
            if not body.get('ok'):
                raise TelegramError(int(body.get('error_code') or resp.status),
                                    float(body.get('parameters',{}).get('retry_after',0)))
            return body['result']

    def _schedule_media_update(self,key,chat,label,message_id,image_spec,stamp,accepted,dispatch_ms):
        task = asyncio.create_task(self.update_media(key,chat,label,message_id,image_spec,
                                                     stamp,accepted,dispatch_ms))
        self.media_tasks.add(task)
        task.add_done_callback(self.media_tasks.discard)

    def recover_media_updates(self):
        for key,chat,label,message_id,image_spec,stamp,accepted,dispatch_ms in self.store.pending_media():
            self._schedule_media_update(key,chat,label,message_id,image_spec,stamp,accepted,dispatch_ms)

    async def update_media(self,key,chat,label,message_id,image_spec,stamp,accepted,dispatch_ms):
        """Replace Pending fields in the already-delivered image in background."""
        try:
            spec = json.loads(image_spec) if image_spec else None
            if not spec:
                row = self.store.db.execute('SELECT text FROM outbox WHERE id=? AND chat=?',(key,chat)).fetchone()
                photo = render_legacy_image(row[0] if row else 'Coin: UNKNOWN-USDT')
            else:
                photo = GoldenImageEngine.alert(spec,dispatch_ms=dispatch_ms,accepted_ms=accepted)
            for attempt in range(3):
                try:
                    await self.tg_photo('editMessageMedia',chat,photo,message_id=message_id)
                    self.store.set_photo(key,chat,photo)
                    self.store.mark_media(key,chat,'sent')
                    log.info('MEDIA_UPDATED %s destination=%s message_id=%s',key,label,message_id)
                    return
                except TelegramError as exc:
                    if exc.code in (400,401,403,404):
                        self.store.mark_media(key,chat,'failed')
                        log.warning('MEDIA_UPDATE_ERROR %s destination=%s code=%s permanent=1',key,label,exc.code)
                        return
                    if exc.code == 429:
                        await asyncio.sleep(max(1,exc.retry))
                    else:
                        await asyncio.sleep(0.25*(attempt+1))
                except (aiohttp.ClientError,asyncio.TimeoutError):
                    await asyncio.sleep(0.25*(attempt+1))
            self.store.mark_media(key,chat,'unknown')
            log.warning('MEDIA_UPDATE_UNKNOWN %s destination=%s',key,label)
        except Exception as exc:
            self.store.mark_media(key,chat,'failed')
            log.warning('MEDIA_UPDATE_ERROR %s destination=%s type=%s',key,label,type(exc).__name__)

    async def check_telegram(self,send=False):
        if not self.token or set(self.chats) != {'BOT','VIP'} or len(set(self.chats.values())) != 2:
            raise RuntimeError('Missing or duplicate Telegram destinations')
        bot = await self.tg('getMe',{})
        if bot.get('username','').lower() != 'alhakimi7_bot':
            raise RuntimeError('Unexpected bot username')
        async def check(label,chat):
            info = await self.tg('getChat',{'chat_id':chat})
            if info.get('type') != ('private' if label == 'BOT' else 'channel'):
                raise RuntimeError('Wrong Telegram chat type')
            if label == 'VIP':
                member = await self.tg('getChatMember',{'chat_id':chat,'user_id':bot['id']})
                if member.get('status') != 'administrator' or not member.get('can_post_messages'):
                    raise RuntimeError('VIP posting permission missing')
            if send:
                await self.tg('sendMessage',{'chat_id':chat,'text':
                    f'Alhakimi100 V{VERSION}\nTELEGRAM CONNECTION TEST\nRSI-6 | Timeframe: 1H\n'
                    f'DIRECT LIVE LONG <= {LONG_MAX:g}\nDIRECT LIVE SHORT >= {SHORT_MIN:g}\n'
                    f'RS DECEL LONG <= {DECELERATION_LONG_MAX:g} | RS DECEL SHORT >= {DECELERATION_SHORT_MIN:g}\n'
                    f'RS DECEL D1 >= {DECELERATION_D1_MIN:g}% | D2 >= {DECELERATION_D2_MIN:g}% | G3 <= {DECELERATION_G3_MAX:g}%\n'
                    '1D LONG <= 5 | SHORT >= 96\nTEST ONLY - NOT A TRADE SIGNAL\nDeveloper: AlHakimi🥇'})
            log.info('TELEGRAM_%s PASS',label)
        await asyncio.gather(*(check(k,v) for k,v in self.chats.items()))
        log.info('TELEGRAM_CONNECTION_PASS')

    async def sender(self,label,chat):
        wake = self.wake[label]
        while True:
            wake.clear()
            row = self.store.next(chat)
            if row is None:
                try:
                    await asyncio.wait_for(wake.wait(),timeout=1)
                except asyncio.TimeoutError:
                    pass
                continue
            key,text,photo,image_spec,stamp,attempts = row
            if now_ms()-stamp > self.ttl:
                self.store.finish(key,chat,'expired')
                self.stats['expired'] += 1
                log.warning('ALERT_EXPIRED %s destination=%s',key,label)
                continue
            start = time.monotonic_ns()
            try:
                dispatch_ms = max(0,now_ms()-stamp)
                if not photo:
                    spec = json.loads(image_spec) if image_spec else None
                    photo = GoldenImageEngine.alert(spec) if spec else render_legacy_image(text)
                    self.store.set_photo(key,chat,photo)
                result = await self.tg_photo('sendPhoto',chat,photo)
            except (TelegramError,aiohttp.ClientError,asyncio.TimeoutError) as e:
                code = e.code if isinstance(e,TelegramError) else 0
                if code in (400,401,403,404):
                    self.store.finish(key,chat,'failed')
                    self.stats['telegram_failed'] += 1
                    log.error('TELEGRAM_ERROR %s destination=%s code=%s permanent=1',key,label,code)
                else:
                    retry = max(1,getattr(e,'retry',0),min(60,2**min(attempts,6)))
                    self.store.retry(key,chat,retry)
                    self.stats['telegram_retry'] += 1
                    log.warning('TELEGRAM_RETRY %s destination=%s code=%s delay=%s',key,label,code,retry)
                    if code == 429:
                        await asyncio.sleep(retry)
                continue
            accepted = now_ms()
            self.store.finish(key,chat,'sent',accepted=accepted,label=label,
                              message_id=result.get('message_id'),dispatch_ms=dispatch_ms)
            self.stats['delivered'] += 1
            log.info('SENT %s destination=%s delay=%dms request_ms=%.3f',key,label,max(0,accepted-stamp),(time.monotonic_ns()-start)/1e6)
            # The first photo is already visible. This low-priority update only
            # replaces Pending timing fields and never delays the next signal.
            if result.get('message_id') is not None:
                self._schedule_media_update(key,chat,label,result['message_id'],image_spec,
                                            stamp,accepted,dispatch_ms)
            await asyncio.sleep(3 if label == 'VIP' else 1)

    async def performance_history(self,symbol,start,end,direction,entry,partial=False):
        first = start//REPORT_MINUTE*REPORT_MINUTE
        last = (end-1)//REPORT_MINUTE*REPORT_MINUTE
        candles = {}
        for begin in range(first,last+1,400*REPORT_MINUTE):
            finish = min(last,begin+399*REPORT_MINUTE)
            data = await self.rest('/openApi/swap/v3/quote/klines',symbol=symbol,interval='1m',
                                   startTime=max(0,begin-1),endTime=finish+REPORT_MINUTE-1,limit=400)
            merge_performance_candles(candles,data,begin,finish)
        return performance_extrema(candles,start,end,direction,entry,partial=partial)

    async def performance_worker(self):
        early_done = freeze_logged = False
        while True:
            try:
                stamp = now_ms()
                end_ms = self.store.report_end_ms
                frozen = bool(end_ms and stamp >= end_ms-REPORT_FREEZE_MS)
                reserve = bool(end_ms and stamp >= end_ms-REPORT_SEND_RESERVE_MS)
                if end_ms and not early_done and stamp >= end_ms-REPORT_EARLY_MS:
                    count = self.store.closeout_snapshot(stamp)
                    log.info('PERFORMANCE_CLOSEOUT_EARLY count=%d',count)
                    early_done = True
                if frozen:
                    if not freeze_logged:
                        log.info('PERFORMANCE_CLOSEOUT_ADMISSION_CLOSED')
                        freeze_logged = True
                    # Drain old outbox first when possible; capture even late accepts
                    # before shutdown. Repeated snapshots only take unqueued rows.
                    if not self.store.pending() or stamp >= end_ms-4*REPORT_MINUTE:
                        count = self.store.closeout_snapshot(stamp)
                        if count:
                            log.info('PERFORMANCE_CLOSEOUT_SUPPLEMENT count=%d',count)
                if reserve:
                    count = self.store.closeout_unavailable()
                    if count:
                        log.warning('PERFORMANCE_CLOSEOUT_UNAVAILABLE count=%d',count)
                row = None if reserve else self.store.performance_due(stamp)
                if row:
                    key,symbol,direction,entry,start,end,attempts = row
                    try:
                        # Limit requests only near the end of the selected final session.
                        request = self.performance_history(symbol,start,end,direction,entry,partial=end-start<REPORT_PERIOD)
                        if end_ms:
                            # Also wake near the 30m/5m gates instead of being stuck
                            # in a historical request when a gate becomes due.
                            gates = [x for x in (end_ms-REPORT_EARLY_MS,end_ms-REPORT_FREEZE_MS,end_ms-REPORT_SEND_RESERVE_MS) if x>now_ms()]
                            if gates:
                                best,worst,approximate = await asyncio.wait_for(request,max(.01,(min(gates)-now_ms())/1000))
                            else:
                                best,worst,approximate = await request
                        else:
                            best,worst,approximate = await request
                        self.store.performance_result(key,best,worst,approximate)
                        log.info('PERFORMANCE_READY %s best=%s worst=%s approximate=%d',key,best,worst,approximate)
                    except (aiohttp.ClientError,asyncio.TimeoutError,ValueError,ArithmeticError,TypeError,KeyError,RuntimeError) as e:
                        self.store.performance_retry(key,attempts,now_ms())
                        log.warning('PERFORMANCE_HISTORY_RETRY %s attempt=%d type=%s',key,attempts+1,type(e).__name__)
                for (batch,) in self.store.performance_batches(now_ms()):
                    if self.store.queue_performance(batch,self.chats,now_ms()):
                        log.info('PERFORMANCE_REPORT_QUEUED batch=%d',batch)
                await asyncio.sleep(1 if row or frozen else 10)
            except asyncio.CancelledError:
                raise
            except Exception as e:
                log.error('PERFORMANCE_WORKER_ERROR type=%s',type(e).__name__)
                await asyncio.sleep(30)

    async def send_performance(self,label,chat):
        if label != 'BOT' or chat != self.chats.get('BOT'):
            return
        while True:
            # Ordinary alerts always have priority. Separate report worker does
            # not edit the message or share the short alert TTL.
            if self.store.next(chat) is not None:
                await asyncio.sleep(1)
                continue
            row = self.store.next_performance(chat,now_ms())
            if not row:
                await asyncio.sleep(2)
                continue
            batch,part,photo,attempts = row
            self.store.performance_delivery(batch,part,chat,'sending')
            try:
                await self.tg_photo('sendPhoto',chat,photo)
            except TelegramError as e:
                if e.code in (400,401,403,404):
                    self.store.performance_delivery(batch,part,chat,'failed')
                elif e.code==429:
                    self.store.performance_delivery(batch,part,chat,'pending',now_ms()+int(max(1,e.retry)*1000))
                    await asyncio.sleep(max(1,e.retry))
                else:
                    self.store.performance_delivery(batch,part,chat,'unknown')
                log.warning('PERFORMANCE_DELIVERY_ERROR batch=%d part=%d destination=%s code=%s',batch,part,label,e.code)
            except (aiohttp.ClientError,asyncio.TimeoutError):
                self.store.performance_delivery(batch,part,chat,'unknown')
                log.warning('PERFORMANCE_DELIVERY_UNKNOWN batch=%d part=%d destination=%s',batch,part,label)
            else:
                self.store.performance_delivery(batch,part,chat,'sent')
                log.info('PERFORMANCE_REPORT_SENT batch=%d part=%d destination=%s',batch,part,label)
            await asyncio.sleep(3 if label=='VIP' else 1)

    async def monitor(self):
        last_report = last_prune = last_heartbeat = 0.
        while True:
            m = time.monotonic()
            if m-last_heartbeat >= 10:
                self.write_heartbeat('monitor')
                last_heartbeat = m
            h = hour()
            for s,st in self.states.items():
                if st.quarantine:
                    continue
                if st.last_kline and now_ms()-st.last_kline > FRESH_MS:
                    st.continuity = False
                if st.rows and st.rows[-1][0] != h-H and now_ms()-h >= BOUNDARY_GRACE_MS:
                    self.evaluate(s)
                    if st.rows[-1][0] != h-H:
                        self.schedule(s)
            m = time.monotonic()
            if m-last_report >= 10:
                last_report = m
                eligible = sum(not st.quarantine for st in self.states.values())
                ready = sum(not st.quarantine and st.ready and st.connected and st.rows and st.rows[-1][0] == h-H
                            and st.live[0] == h and now_ms()-st.last_kline <= FRESH_MS for st in self.states.values())
                q = len(self.states)-eligible
                log.info('PROGRESS ready=%d/%d quarantined=%d detected=%d delivered=%d queue=%d outbox=%d',
                         ready,len(self.states),q,self.stats['detected']+sum(x.stats['detected'] for x in self.extra_frames),self.stats['delivered'],self.jobs.qsize(),self.store.pending())
                log.info('WS_STATS frames=%d ack=%d kline_list=%d kline_dict=%d trade=%d bad=%d unknown=%d reconnect=%d rejected=%d eligible=%d',
                         *(self.stats[k] for k in ('frames','ack','kline_list','kline_dict','trade','bad','unknown','reconnect','rejected')),eligible)
                log.info('BTC_6H_STATUS arrow=%s candle=%s age_ms=%s reconnect=%d bad=%d',
                         self.btc.arrow(now_ms()) or 'NONE',clock(self.btc.candle) if self.btc.candle else 'N/A',
                         now_ms()-self.btc.received if self.btc.received else 'N/A',self.stats['btc_reconnect'],self.stats['btc_bad'])
                log.info('RSI_AUDIT evaluations=%d audits=%d mismatch=%d min=%.8f max=%.8f threshold_hits=%d long=%d short=%d ws_roll=%d rest_history=%d corrections=%d',
                         self.stats['rsi_evaluations'],self.stats['rsi_audits'],self.stats['rsi_mismatch'],
                         self.rsi_min if self.stats['rsi_evaluations'] else float('nan'),
                         self.rsi_max if self.stats['rsi_evaluations'] else float('nan'),
                         *(self.stats[k] for k in ('threshold_hits','LONG','SHORT','roll_ws','rest_history','corrections')))
                if self.extra_frames:
                    log.info('MULTIFRAME_TOTAL detected=%d delivered=%d outbox=%d',
                             self.stats['detected']+sum(x.stats['detected'] for x in self.extra_frames),
                             self.stats['delivered'],self.store.pending())
                if not eligible:
                    raise RuntimeError('FAIL_FAST all markets quarantined')
                if m-self.started > 90 and not (self.stats['kline_list'] or self.stats['kline_dict']):
                    raise RuntimeError('FAIL_FAST no parsed kline within 90s')
                if not any(st.pending for st in self.states.values()):
                    if ready == 0:
                        if self.empty_since is None:
                            self.empty_since = m
                        elif m-self.empty_since >= 60:
                            raise RuntimeError('FAIL_FAST zero readiness after history')
                    else:
                        self.empty_since = None
                    if ready/eligible >= .95 and self.stats['trade'] and (not SAMPLE or ready == len(self.states)):
                        if self.good_since is None:
                            self.good_since = m
                        elif m-self.good_since >= 30:
                            log.info('LIVE_GATE PASS ready=%d eligible=%d',ready,eligible)
                            if SAMPLE and self.extra_frames and all(x.frame_gate for x in self.extra_frames):
                                return
                    else:
                        self.good_since = None
            if m-last_prune >= 60:
                last_prune = m
                log.info('PRUNE_START')
                try:
                    expired = self.store.prune(self.ttl)
                except Exception as exc:
                    # Housekeeping must never terminate market monitoring.
                    log.error('PRUNE_ERROR type=%s detail=%s',type(exc).__name__,str(exc)[:120])
                    expired = 0
                else:
                    log.info('PRUNE_END expired=%d',expired)
                    if expired:
                        self.stats['expired'] += expired
                        log.warning('ALERT_EXPIRED count=%d',expired)
            await asyncio.sleep(.25)

    async def frame_monitor(self):
        last_report = 0.
        while True:
            for s,st in self.states.items():
                if self.blocked(s):
                    continue
                h = self.boundary(s)
                if st.last_kline and now_ms()-st.last_kline > FRESH_MS:
                    st.continuity = False
                if st.rows and st.rows[-1][0] != h-self.period and now_ms()-h >= BOUNDARY_GRACE_MS:
                    self.evaluate(s)
                    if st.rows[-1][0] != h-self.period:
                        self.schedule(s)
            m = time.monotonic()
            if m-last_report >= 10:
                last_report = m
                eligible = sum(not self.blocked(s) for s in self.states)
                ready = sum(bool(not self.blocked(s) and st.ready and st.connected and st.rows and
                            st.rows[-1][0] == self.boundary(s)-self.period and st.live[0] == self.boundary(s) and
                            now_ms()-st.last_kline <= FRESH_MS) for s,st in self.states.items())
                log.info('FRAME_PROGRESS %s ready=%d/%d eligible=%d short_history=%d detected=%d queue=%d',
                         self.timeframe,ready,len(self.states),eligible,len(self.history_short),self.stats['detected'],self.jobs.qsize())
                log.info('FRAME_AUDIT %s evaluations=%d audits=%d mismatch=%d min=%.8f max=%.8f long=%d short=%d ws_roll=%d reconnect=%d bad=%d',
                         self.timeframe,self.stats['rsi_evaluations'],self.stats['rsi_audits'],self.stats['rsi_mismatch'],
                         self.rsi_min if self.stats['rsi_evaluations'] else float('nan'),
                         self.rsi_max if self.stats['rsi_evaluations'] else float('nan'),
                         *(self.stats[k] for k in ('LONG','SHORT','roll_ws','reconnect','bad')))
                self.frame_gate = bool(eligible and ready/eligible >= .95 and self.stats['trade'] and not any(st.pending for st in self.states.values()))
                if self.frame_gate:
                    log.info('FRAME_GATE %s PASS ready=%d eligible=%d',self.timeframe,ready,eligible)
            await asyncio.sleep(.25)

    async def run_extra_frame(self):
        # No duplicate sender, ticker, BTC stream, database or REST rate limiter.
        self.chats,self.wake = self.parent.chats,self.parent.wake
        await self.markets()
        syms = list(self.states)
        tasks = [asyncio.create_task(self.history_worker()),asyncio.create_task(self.frame_monitor())]
        tasks += [asyncio.create_task(self.socket(syms[i:i+GROUP])) for i in range(0,len(syms),GROUP)]
        try:
            done,_ = await asyncio.wait(tasks,return_when=asyncio.FIRST_EXCEPTION)
            for task in done:
                task.result()
        finally:
            for handle in self.retry_handles:
                handle.cancel()
            for task in tasks:
                task.cancel()
            await asyncio.gather(*tasks,return_exceptions=True)

    async def trade_reconcile_loop(self):
        """Resolve uncertain orders by clientOrderId; never submit a retry."""
        while True:
            try:
                positions = await self.trade_executor._positions()
                await self.trade_executor._sync_position_ownership(positions)
                await self.trade_executor.reconcile_unknown()
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                log.error('TRADE_RECONCILE_LOOP_ERROR type=%s',type(exc).__name__)
            await asyncio.sleep(15)

    async def refresh(self):
        while True:
            await asyncio.sleep(3600)
            try:
                latest = set(await self.universe())
            except (aiohttp.ClientError,asyncio.TimeoutError,RuntimeError,ValueError,KeyError,TypeError) as e:
                log.warning('MARKET_REFRESH_ERROR %s',type(e).__name__)
                continue
            if latest != set(self.states):
                log.info('MARKET_UNIVERSE_CHANGED restart_required=1')
                raise RuntimeError('MARKET_UNIVERSE_CHANGED')

    async def drain_closeout(self, seconds=45):
        """Finish the final report cohort before worker cancellation.

        A timeout signal can arrive just as the performance worker is about to
        queue or send the final report.  Give the worker a bounded graceful
        drain so the database, Telegram delivery, and closeout log agree.
        """
        if not self.store.report_end_ms or not self.chats.get('BOT'):
            return
        deadline = time.monotonic()+seconds
        last_counts = None
        while time.monotonic() < deadline:
            stamp = now_ms()
            self.store.closeout_snapshot(stamp)
            self.store.closeout_unavailable()
            for batch in self.store.performance_batches(stamp):
                self.store.queue_performance(batch,self.chats,stamp)
            counts = self.store.closeout_counts()
            last_counts = counts
            if not any(value for key,value in counts.items() if key != 'unavailable'):
                log.info('PERFORMANCE_CLOSEOUT_DRAIN_PASS counts=%s',counts)
                return
            await asyncio.sleep(1)
        log.error('PERFORMANCE_CLOSEOUT_DRAIN_TIMEOUT counts=%s',last_counts)

    async def run(self,stop):
        self.trade_executor.validate_config()
        self.write_heartbeat('run_start')
        if self.trade_executor.enabled:
            # Verify private API access before any market scan can create a
            # signal, then expose the emergency controls before trading starts.
            await self.trade_executor.startup_check()
        await self.markets()
        self.recover_media_updates()
        syms = list(self.states)
        if self.trade_executor.enabled:
            await self.send_trade_control_panel()
        monitor = asyncio.create_task(self.monitor())
        stop_task = asyncio.create_task(stop.wait())
        critical = [monitor,asyncio.create_task(self.history_worker()),asyncio.create_task(self.ticker())]
        critical += [asyncio.create_task(self.sender(k,v)) for k,v in self.chats.items()]
        trade_workers = []
        if self.trade_executor.enabled:
            self.control_task = asyncio.create_task(self.telegram_control_loop())
            self.trade_reconcile_task = asyncio.create_task(self.trade_reconcile_loop())
            trade_workers = [self.control_task,self.trade_reconcile_task]
            critical += trade_workers
        if self.continuous:
            critical.append(asyncio.create_task(self.refresh()))
        sockets = [asyncio.create_task(self.socket(syms[i:i+GROUP])) for i in range(0,len(syms),GROUP)]
        # An all-quarantined socket can finish normally; critical worker exit cannot.
        btc_task = asyncio.create_task(self.btc_socket())
        self.extra_frames = [Scanner(self.http,self.store,timeframe=f,parent=self) for f in ('1d',)]
        extra_tasks = {asyncio.create_task(x.run_extra_frame()):x for x in self.extra_frames}
        report_tasks = []
        if self.chats.get('BOT'):
            report_tasks = [asyncio.create_task(self.performance_worker()),
                            asyncio.create_task(self.send_performance('BOT',self.chats['BOT']))]
        watched = set(critical+sockets+[stop_task,btc_task]+list(extra_tasks)+report_tasks)
        try:
            while watched:
                done,_ = await asyncio.wait(watched,return_when=asyncio.FIRST_COMPLETED)
                for task in done:
                    watched.discard(task)
                    if task == stop_task:
                        await self.drain_closeout()
                        return
                    if task in extra_tasks:
                        frame = extra_tasks[task]
                        try:
                            task.result()
                        except Exception as e:
                            log.error('FRAME_WORKER_EXIT %s type=%s',frame.timeframe,type(e).__name__)
                        else:
                            log.warning('FRAME_WORKER_EXIT %s normal=1',frame.timeframe)
                        # Failures of an added frame must not kill the original 1H scan.
                        continue
                    if task in report_tasks:
                        try:
                            task.result()
                        except Exception as e:
                            log.error('PERFORMANCE_TASK_EXIT type=%s',type(e).__name__)
                        else:
                            log.error('PERFORMANCE_TASK_EXIT normal=1')
                        continue
                    if task == btc_task:
                        # An unexpected optional-worker failure is visible but
                        # cannot abort the scanner or invent a BTC direction.
                        self.btc = BTCTrend()
                        try:
                            task.result()
                        except Exception as e:
                            log.error('BTC_6H_WORKER_EXIT type=%s',type(e).__name__)
                        else:
                            log.warning('BTC_6H_WORKER_EXIT normal=1')
                        continue
                    task.result()
                    if task == monitor and SAMPLE:
                        return
                    if task in critical:
                        raise RuntimeError('critical worker ended')
        finally:
            for handle in self.retry_handles:
                handle.cancel()
            for task in critical+sockets+[stop_task,btc_task]+list(extra_tasks)+report_tasks:
                task.cancel()
            await asyncio.gather(*critical,*sockets,stop_task,btc_task,*extra_tasks,*report_tasks,return_exceptions=True)
            trade_calls = list(self.trade_tasks)
            for task in trade_calls:
                task.cancel()
            if trade_calls:
                await asyncio.gather(*trade_calls,return_exceptions=True)
            media = list(self.media_tasks)
            for task in media:
                task.cancel()
            if media:
                await asyncio.gather(*media,return_exceptions=True)


def trade_self_test():
    """Local tests for sizing, TP math, idempotency, and minimum rejection."""
    quantity = trade_quantity(Decimal('0.51'),20,Decimal('1'),3,'0.001','2')
    assert quantity == Decimal('10.200')
    assert trade_quantity(Decimal('0.51'),20,Decimal('123.456'),3,'0.001','2') == Decimal('0.082')
    assert trade_take_profit(Decimal('100'),Decimal('0.102'),Decimal('0.51'),50,'LONG',2) == Decimal('102.50')
    assert trade_take_profit(Decimal('100'),Decimal('0.102'),Decimal('0.51'),50,'SHORT',2) == Decimal('97.50')
    try:
        trade_quantity(Decimal('0.51'),20,Decimal('1'),3,'0.001','20')
    except ValueError as exc:
        assert 'minimum' in str(exc)
    else:
        raise AssertionError('exchange minimum was not enforced')
    client_id = trade_client_order_id('BTC-USDT:123:LONG')
    assert client_id == trade_client_order_id('BTC-USDT:123:LONG') and len(client_id) <= 40
    current,bot_active,manual,bot_slots = classify_trade_positions(
        [{'symbol':'MANUAL-USDT','positionAmt':'1'},
         {'symbol':'BOT-USDT','positionAmt':'2'},
         {'symbol':'FLAT-USDT','positionAmt':'0'}],
        {'BOT-USDT'},{'PENDING-USDT'})
    assert current == {'MANUAL-USDT','BOT-USDT'}
    assert bot_active == {'BOT-USDT'} and manual == {'MANUAL-USDT'}
    assert bot_slots == {'BOT-USDT','PENDING-USDT'}
    store = Store(':memory:')
    try:
        store.set_bot_position('BOT-USDT',True,'LONG','0.2',1)
        assert store.bot_position_symbols() == {'BOT-USDT'}
        store.set_bot_position('BOT-USDT',False,stamp=2)
        assert not store.bot_position_symbols()
        assert store.reserve_trade_order('signal-1','BTC-USDT','LONG',client_id,
                                         quantity,Decimal('1'),20,Decimal('1.1'),1)
        assert not store.reserve_trade_order('signal-1','BTC-USDT','LONG',client_id,
                                             quantity,Decimal('1'),20,Decimal('1.1'),2)
        assert not store.reserve_trade_order('signal-2','BTC-USDT','SHORT',
                                             trade_client_order_id('signal-2'),quantity,
                                             Decimal('1'),20,Decimal('.9'),2)
        store.update_trade_order('signal-1','unknown',error='test')
        assert store.unknown_trade_orders()[0][3] == client_id
    finally:
        store.close()
    print('TRADE_GUARD_SELF_TEST PASS: minimums, precision, TP math, stable client id, duplicate reservation, unknown reconciliation, manual-position isolation')


def closeout_self_test():
    start = 100_000*H
    chats = {'BOT':'1','VIP':'-1001'}
    store = Store(':memory:')
    def insert(symbol, stamp, direction_name='LONG'):
        spec = alert_spec(symbol, stamp, direction_name, 1.0, stamp, 10., '', '1h')
        key = f'{symbol}:{stamp}:{direction_name}'
        assert store.add(symbol,stamp,direction_name,stamp,'alert',chats,entry=1.,timeframe='1h',
                         photo=b'png',image_spec=json.dumps(spec))
        store.finish(key,'1','sent',accepted=stamp,label='BOT',message_id=1,dispatch_ms=2)
        store.finish(key,'-1001','sent',accepted=stamp,label='VIP',message_id=2,dispatch_ms=3)
        return key
    first = insert('FIRST-USDT',start)
    second = insert('SECOND-USDT',start+H)
    duplicate = insert('FIRST-USDT',start+2*H)
    next_cycle = insert('NEXT-USDT',start+21*H,'SHORT')
    rows = store.db.execute('SELECT id,batch,deadline,status FROM performance_tracking ORDER BY accepted,id').fetchall()
    assert rows[0][1] == rows[1][1] == rows[2][1] == start+REPORT_PERIOD
    assert rows[2][3] == 'duplicate'
    assert rows[3][1] == start+2*REPORT_PERIOD
    for key in (first,second,next_cycle):
        store.performance_result(key,Decimal('40'),Decimal('-20'),False)
    assert store.queue_performance(start+REPORT_PERIOD,chats,start+REPORT_PERIOD+REPORT_MINUTE)
    queued = store.next_performance('1',start+REPORT_PERIOD+REPORT_MINUTE)
    assert queued and queued[2].startswith(b'\x89PNG')
    assert store.next_performance('-1001',start+REPORT_PERIOD+REPORT_MINUTE) is None
    assert not store.queue_performance(start+REPORT_PERIOD,chats,start+REPORT_PERIOD+REPORT_MINUTE)
    store.close()
    print('REPORT_COHORT_SELF_TEST PASS: fixed 20h cohort, one row per coin, BOT-only PNG report, no VIP report')


def performance_self_test():
    start = 100_000*H
    end = start+REPORT_PERIOD
    minute = REPORT_MINUTE
    rows = {t:(Decimal('1.01'),Decimal('.99')) for t in range(start,end,minute)}
    rows[start+8*H] = (Decimal('1.12'),Decimal('.99'))
    rows[end-minute] = (Decimal('.85'),Decimal('.80'))
    assert performance_extrema(rows,start,end,'LONG','1') == (Decimal('240'),Decimal('-400'),False)
    assert performance_extrema(rows,start,end,'SHORT','1') == (Decimal('400'),Decimal('-240'),False)
    missing = dict(rows); del missing[start+minute]
    try:
        performance_extrema(missing,start,end,'LONG','1')
    except ValueError:
        pass
    else:
        raise AssertionError('missing minute accepted')
    async def mock_history():
        sc = Scanner(None,Store(':memory:'))
        calls=[]
        async def fake(path,**params):
            calls.append(params)
            assert params['interval']=='1m' and params['limit']==400
            return [{'time':t,'high':str(h),'low':str(l)} for t,(h,l) in reversed(list(rows.items()))
                    if params['startTime']<=t<=params['endTime']]
        sc.rest = fake
        assert await sc.performance_history('CORE-USDT',start,end,'LONG','1') == (Decimal('240'),Decimal('-400'),False)
        assert len(calls)==3
        sc.store.close()
    asyncio.run(mock_history())
    GoldenImageEngine.check()
    spec = alert_spec('CORE-USDT',start,'LONG',1.,start,181110.18,'⏫','1h')
    from io import BytesIO
    image = Image.open(BytesIO(GoldenImageEngine.alert(spec)))
    assert image.size == SIGNAL_IMAGE_SIZE and image.mode == 'RGB'
    report = GoldenImageEngine.report([('CORE-USDT','LONG','40','-20',0,'ready',REPORT_PERIOD,'1')],start,end)
    assert Image.open(BytesIO(report)).width == REPORT_IMAGE_WIDTH
    dollars = performance_dollar_fields(('CORE-USDT','LONG','40','-20',0,'ready',REPORT_PERIOD,'1'))
    assert dollars == (Decimal('.4'),Decimal('-.2'))
    assert 'Observed profit = $+0.40' in '\n'.join(performance_messages(
        [('CORE-USDT','LONG','40','-20',0,'ready',REPORT_PERIOD,'1')]))
    async def test_report_delivery():
        store=Store(':memory:')
        sc=Scanner(None,store)
        sc.chats={'BOT':'1','VIP':'-1001'}
        stamp=now_ms(); photo=GoldenImageEngine.alert(alert_spec('TEST-USDT',stamp,'LONG',1.,stamp,10.,'', '1h'))
        with store.db:
            store.db.execute("INSERT INTO performance_reports VALUES(?,?)",(stamp,stamp))
            store.db.execute("INSERT INTO performance_delivery(batch,part,chat,label,text,due,photo) VALUES(?,?,?,?,?,?,?)",
                             (stamp,1,'1','BOT','gold-image',stamp,photo))
        delivered=asyncio.Event(); calls=[]
        async def fake(method,chat,photo,message_id=None):
            assert method=='sendPhoto' and photo.startswith(b'\x89PNG') and message_id is None
            calls.append(chat); delivered.set(); return {'message_id':1}
        sc.tg_photo=fake
        task=asyncio.create_task(sc.send_performance('BOT','1'))
        try:
            await asyncio.wait_for(delivered.wait(),2)
            await asyncio.sleep(0)
            assert calls==['1']
            assert store.db.execute("SELECT count(*) FROM performance_delivery WHERE state='sent'").fetchone()[0]==1
            assert store.next_performance('-1001',stamp+1) is None
        finally:
            task.cancel(); await asyncio.gather(task,return_exceptions=True); store.close()
    asyncio.run(test_report_delivery())
    print('PERFORMANCE_SELF_TEST PASS: extrema, fixed cohort media, PNG quality, BOT-only SendPhoto, missing data rejection')


def self_test():
    import tempfile
    import random
    t = 300*H
    up = [(t-(250-i)*H,float(1000+i)) for i in range(250)]
    down = [(a,2000-b) for a,b in up]
    flat = [(a,5.) for a,b in up]
    assert rsi(*seed(up)) == 100 and rsi(*seed(down)) == 0 and rsi(*seed(flat)) == 50
    assert [direction(v) for v in (1.399,1.40,1.401,99.369,99.37,99.371)] == ['LONG','LONG',None,None,'SHORT','SHORT']
    short_metrics = deceleration_metrics_from_rsi(
        [98.0392157,99.009901,99.337748,99.378882],'SHORT')
    long_metrics = deceleration_metrics_from_rsi(
        [1.9607843,.990099,.6622517,.621118],'LONG')
    assert short_metrics and short_metrics['d1'] >= 50 and short_metrics['d2'] >= 86
    assert long_metrics and long_metrics['d1'] >= 50 and long_metrics['d2'] >= 86
    # The deceleration path now admits its independent RSI gates without
    # changing the direct 99.37/1.40 impulse gates.  Patch only the closed-RSI
    # provider here so the test isolates the gate and price-confirmation logic.
    short_gate_values = [95.652173913,97.777777778,98.507462687,98.6]
    long_gate_values = [4.761904762,2.439024390,1.639344262,1.538461538]
    short_gate_rows = [(t+i*H,100.0) for i in range(9)] + [(t+9*H,99.0)]
    long_gate_rows = [(t+i*H,100.0) for i in range(9)] + [(t+9*H,101.0)]
    old_closed_history = globals()['closed_rsi_history']
    try:
        globals()['closed_rsi_history'] = lambda rows: short_gate_values
        short_signal = deceleration_signal(short_gate_rows)
        assert short_signal and short_signal['direction'] == 'SHORT'
        globals()['closed_rsi_history'] = lambda rows: long_gate_values
        long_signal = deceleration_signal(long_gate_rows)
        assert long_signal and long_signal['direction'] == 'LONG'
    finally:
        globals()['closed_rsi_history'] = old_closed_history
    direct_short_rows = [(t+i*H,p) for i,p in enumerate((100.,99.,100.,101.,102.,103.,104.))]
    direct_long_rows = [(t+i*H,p) for i,p in enumerate((100.,101.,100.,99.,98.,97.,96.))]
    assert direct_impulse_signal(direct_short_rows,99.37)['direction'] == 'SHORT'
    assert direct_impulse_signal(direct_long_rows,1.40)['direction'] == 'LONG'
    assert parse_klines([{'T':t,'c':'123'}]) == [(t,123.)]
    assert parse_klines({'K':{'t':t,'T':t+H-1,'c':'123'}}) == [(t,123.)]
    assert direction(0) == 'LONG' and direction(100) == 'SHORT' and direction(5) is None
    btc = BTCTrend()
    b = (t//BTC_PERIOD)*BTC_PERIOD
    def btc_frame(o,c,when=b,nested=False,event=b+1000):
        k = {'o':str(o),'c':str(c)}
        if nested:
            k.update(t=when,T=when+BTC_PERIOD-1)
            data = {'K':k}
        else:
            k['T'] = when
            data = [k]
        return {'dataType':BTC_TOPIC,'ts':event,'data':data}
    assert btc.update(btc_frame(100,101),b+1000) and btc.arrow(b+1000) == '⏫'
    assert btc.arrow(b+1000+BTC_FRESH_MS+1) == ''
    assert not btc.update(btc_frame(100,99,event=b+999),b+2000)
    assert btc.update(btc_frame(100,99,nested=True,event=b+2000),b+2000) and btc.arrow(b+2000) == '⏬'
    assert btc.update(btc_frame(100,100,event=b+3000),b+3000) and btc.arrow(b+3000) == ''
    assert not btc.update(btc_frame(100,101,when=b-BTC_PERIOD,event=b+4000),b+4000)
    assert btc.arrow(b+BTC_PERIOD) == ''
    assert btc.update(btc_frame(100,101,when=b+BTC_PERIOD,event=b+BTC_PERIOD+1),b+BTC_PERIOD+1)
    assert btc.arrow(b+BTC_PERIOD+1) == '⏫'
    for d in ('LONG','SHORT'):
        for arrow in ('⏫','⏬',''):
            msg = format_alert('CORE-USDT',t,d,.006696,t+1000,181110.18,arrow)
            assert msg.splitlines()[0] == 'BingX (VIP trading coins)'+(' '+arrow if arrow else '')
            assert f'Signal: {d}' in msg and 'Timeframe: 1H' in msg
            assert 'Volume: 24h Volume 181,110.18 USDT' in msg and msg.endswith('Developer: AlHakimi🥇')
            pending = timing_fields(msg,764)
            assert 'Telegram sent: Pending' in pending and 'Alert Delay: 0.01273 minutes' in pending
            final = timing_fields(msg,764,t+2050,t+1000)
            assert 'Pending' not in final and 'Delay: 0.01750 minutes' in final
    assert 'Telegram accepted:' in timing_fields('legacy text',1,t+2,t)
    rng = random.Random(17)
    for _ in range(100):
        prices = [rng.uniform(1,100) for _ in range(251)]
        rows = [(t-(250-i)*H,p) for i,p in enumerate(prices[:-1])]
        st = State(); st.load(rows)
        assert abs(st.value(prices[-1])-reference_rsi(prices)) < 1e-7
    global hour,now_ms
    old_hour,old_now = hour,now_ms
    try:
        current = t
        hour = lambda: current
        now_ms = lambda: current+1000
        with tempfile.TemporaryDirectory() as tmp:
            path = str(Path(tmp)/'state.sqlite3')
            store = Store(path)
            sc = Scanner(None,store)
            sc.chats = {'BOT':'1','VIP':'-1001'}
            sc.states['UP-USDT'] = st = State(); st.load(up); st.connected = True
            sc.kline('UP-USDT',t,1250.)
            sc.kline('UP-USDT',t,1250.)
            # A monotonic rally is intentionally rejected: RSI alone is no
            # longer enough after the closed-candle deceleration gate.
            assert sc.stats['SHORT'] == 0 and store.pending() == 0
            st.trades[t] = (t+H-1000,1250.)
            now_ms = lambda: current+H-500
            sc.kline('UP-USDT',t,1250.)
            current += H
            now_ms = lambda: current+1000
            sc.kline('UP-USDT',current,1251.)
            if STRICT:
                assert st.rows[-1][0] != current-H
            else:
                assert st.rows[-1][0] == current-H and sc.stats['roll_ws'] == 1
                sc.kline('UP-USDT',t,1249.)
                assert not st.ready and store.load('UP-USDT') is None
            sc.states['DOWN-USDT'] = st2 = State()
            st2.load([(a+H,b) for a,b in down]); st2.connected = True
            sc.kline('DOWN-USDT',current,749.)
            assert sc.stats['LONG'] == 0
            store.save('DOWN-USDT',st2)
            store.quarantine('EXCLUDED-USDT')
            assert store.add('MANUAL-USDT',current,'LONG',now_ms(),'manual',sc.chats)
            row = store.next('1'); assert row
            store.finish(row[0],'1','sent')
            before = store.pending()
            try:
                Store(path)
            except RuntimeError as e:
                assert str(e) == 'STATE_ALREADY_IN_USE'
            else:
                raise AssertionError('duplicate instance lock failed')
            store.close()
            store = Store(path)
            assert store.load('DOWN-USDT') and 'EXCLUDED-USDT' in store.quarantined()
            assert store.pending() == before
            assert not store.add('MANUAL-USDT',current,'LONG',now_ms(),'duplicate',sc.chats)
            assert store.next('-1001')
            store.close()
    finally:
        hour,now_ms = old_hour,old_now
    async def test_senders():
        store = Store(':memory:')
        sc = Scanner(None,store)
        sc.chats = {'BOT':'1','VIP':'-1001'}
        sc.wake = {k:asyncio.Event() for k in sc.chats}
        now = now_ms()
        test_msg = format_alert('TEST-USDT',hour(),'LONG',1.,now,10.,'⏫')
        spec = alert_spec('TEST-USDT',hour(),'LONG',1.,now,10.,'⏫','1h')
        photo = GoldenImageEngine.alert(spec)
        assert store.add('TEST-USDT',hour(),'LONG',now,test_msg,sc.chats,
                         photo=photo,image_spec=json.dumps(spec))
        seen = asyncio.Event()
        release = asyncio.Event()
        edits = []
        async def fake_photo(method,chat,photo,message_id=None):
            assert photo.startswith(b'\x89PNG')
            if method == 'sendPhoto':
                if chat == '1':
                    await release.wait()
                    raise TelegramError(403)
                assert message_id is None
                seen.set()
            elif method == 'editMessageMedia':
                assert message_id == 1
                edits.append(chat)
                raise TelegramError(400) # Editing failure must not re-send.
            return {'message_id':1}
        sc.tg_photo = fake_photo
        tasks = [asyncio.create_task(sc.sender(k,v)) for k,v in sc.chats.items()]
        try:
            await asyncio.wait_for(seen.wait(),2)
            # VIP progresses even though personal is still blocked.
            await asyncio.sleep(0)
            assert sc.stats['delivered'] == 1
            release.set()
            await asyncio.sleep(.05)
            assert sc.stats['telegram_failed'] == 1 and store.pending() == 0
            assert edits == ['-1001'] and sc.stats['delivered'] == 1
            assert store.add('OLD-USDT',hour(),'SHORT',now-600_000,'old',sc.chats)
            assert store.prune(300_000) == 2
        finally:
            for task in tasks:
                task.cancel()
            await asyncio.gather(*tasks,return_exceptions=True)
            store.close()
    asyncio.run(test_senders())
    for f,lo,hi in [('1d',5.,96.)]:
        assert [direction(v,f) for v in (lo-.001,lo,lo+.001,hi-.001,hi,hi+.001)] == ['LONG','LONG',None,None,'SHORT','SHORT']
    old_hour,old_now = hour,now_ms
    try:
        t = 300*24*H  # same instant for both frames
        hour = lambda: t
        now_ms = lambda: t+1000
        store = Store(':memory:')
        root = Scanner(None,store)
        root.chats = {'BOT':'1','VIP':'-1001'}
        root.wake = {}
        root.states['TEST-USDT'] = State()
        for f in ('1h','1d'):
            sc = root if f == '1h' else Scanner(None,store,timeframe=f,parent=root)
            sc.chats = root.chats
            sc.wake = root.wake
            sc.offsets['TEST-USDT'] = 0
            period = sc.period
            st = sc.states['TEST-USDT'] = State()
            st.load([(t-(250-i)*period,float(1000+i)) for i in range(250)])
            st.connected = True
            sc.kline('TEST-USDT',t,1250.)
            sc.kline('TEST-USDT',t,1250.)
            if f == '1h':
                assert sc.stats['SHORT'] == 0
            else:
                assert sc.stats['SHORT'] == 1
            store.save(sc.storage_symbol('TEST-USDT'),st)
            assert store.load(sc.storage_symbol('TEST-USDT'),period)
            assert parse_klines([{'T':t,'c':'123'}],period) == [(t,123.)]
        assert store.pending() == 2
        keys = {r[0] for r in store.db.execute('SELECT id FROM signals')}
        assert keys == {f'1d:TEST-USDT:{t}:SHORT'}
        texts = {r[0] for r in store.db.execute('SELECT text FROM outbox')}
        assert any('Timeframe: 1D' in x for x in texts)
        assert not any('Timeframe: 1H' in x for x in texts)
        daily = Scanner(None,store,timeframe='1d',parent=root)
        daily.offsets['TEST-USDT'] = 16*H
        assert daily.boundary('TEST-USDT',t+H) == t-8*H
        assert valid_rows([(t-8*H-i*24*H,1.) for i in reversed(range(100))],period=24*H)
        store.close()
    finally:
        hour,now_ms = old_hour,old_now
    trade_self_test()
    performance_self_test()
    closeout_self_test()
    print('MULTIFRAME_SELF_TEST PASS: 1H/1D thresholds, separate storage, duplicate prevention, alert timeframe, daily alignment')
    print('SELF_TEST PASS: RSI reference, thresholds, rollover, late correction, SQLite restore, outbox, lock, independent destinations, expiry, BTC 6H, alert layout and timing, edit failure')


async def main(args):
    filename = os.getenv('SCANNER_DB',':memory:')
    if args.continuous and filename == ':memory:':
        raise RuntimeError('Set SCANNER_DB to a persistent private path')
    if args.continuous and SAMPLE:
        raise RuntimeError('Continuous mode cannot use SCAN_SAMPLE')
    store = Store(filename)
    stop = asyncio.Event()
    loop = asyncio.get_running_loop()
    for sig in (signal.SIGTERM,signal.SIGINT):
        loop.add_signal_handler(sig,stop.set)
    try:
        connector = aiohttp.TCPConnector(limit=0,ttl_dns_cache=300,enable_cleanup_closed=True)
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15),connector=connector) as session:
            scanner = Scanner(session,store,args.continuous)
            if args.trade_check:
                if not scanner.trade_executor.enabled:
                    raise RuntimeError('Use LIVE_TRADING_ENABLED=1 for --trade-check')
                await scanner.trade_executor.startup_check()
                log.info('TRADE_CHECK_ONLY PASS; no order was submitted')
                return
            if not (args.telegram_test or args.telegram_check or args.continuous):
                store.report_end_ms = int(os.getenv('REPORT_FINAL_END_MS','0'))
                if store.report_end_ms:
                    if not scanner.chats.get('BOT') or store.report_end_ms <= now_ms():
                        raise RuntimeError('Invalid final report deadline or missing BOT')
                    log.info('PERFORMANCE_CLOSEOUT_ARMED end=%s',clock(store.report_end_ms))
            if args.telegram_test or args.telegram_check or args.continuous:
                await scanner.check_telegram(send=args.telegram_test)
            if not (args.telegram_test or args.telegram_check or args.trade_check):
                log.info('START version=%s continuous=%s persistent=%s telegram=%s',VERSION,args.continuous,filename!=':memory:',bool(scanner.chats))
                await scanner.run(stop)
    finally:
        if store.report_end_ms:
            counts = store.closeout_counts()
            log.info('PERFORMANCE_CLOSEOUT_COUNTS %s',counts)
            if now_ms() >= store.report_end_ms-REPORT_FREEZE_MS and not any(v for k,v in counts.items() if k!='unavailable'):
                log.info('PERFORMANCE_CLOSEOUT_DELIVERY_PASS')
                if counts['unavailable']:
                    log.warning('PERFORMANCE_CLOSEOUT_VALUES_INCOMPLETE count=%d',counts['unavailable'])
            else:
                log.error('PERFORMANCE_CLOSEOUT_INCOMPLETE')
        store.close()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--self-test',action='store_true')
    modes.add_argument('--telegram-test',action='store_true')
    modes.add_argument('--telegram-check',action='store_true')
    modes.add_argument('--trade-check',action='store_true')
    modes.add_argument('--continuous',action='store_true')
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        try:
            asyncio.run(main(args))
        except Exception as e:
            # Never print an exception traceback containing a Bot API URL/token.
            detail = str(e)[:160] if isinstance(e,TRANSIENT_NETWORK_ERRORS) else ''
            log.error('FATAL type=%s code=%s detail=%s',
                      type(e).__name__,getattr(e,'code','-'),detail)
            raise SystemExit(1) from None

