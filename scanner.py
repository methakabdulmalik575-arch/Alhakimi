
import logging
import os
import signal
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from datetime import datetime
from pathlib import Path
from zoneinfo import ZoneInfo

import requests
from requests.adapters import HTTPAdapter
from bingx_client import BingXClient
from scan_engine import scan_pairs, next_cycle_delay

from market_data import MarketDataError, active_contracts, validate_klines, number, integer, MIN_EPOCH_MS
from rsi_engine import calculate_rsi as wilder_rsi
from message_formatter import build_message, volume_text as format_volume_snapshot
from delivery_state import new_record, restore_fields
from state_store import load_checkpoint, save_checkpoint
from manual_publisher import ManualPublisher
from security import METHODS, validate_config, protect_logging
from monitoring import SessionMetrics, private_summary
import json


# ============================================================
# BingX RSI 6 Telegram Scanner
# REST API + Telegram Private Message Forwarding
# GitHub Actions - Bounded Continuous Session
# ============================================================

BASE_URL = "https://open-api.bingx.com"
TELEGRAM_API = "https://api.telegram.org/bot"

STATE_FILE = Path("alert_state.json")
MANUAL_STATE_FILE = Path("manual_state.json")
LOCAL_TZ = ZoneInfo("Asia/Aden")


# ============================================================
# ORIGINAL RSI SETTINGS - PRESERVED
# ============================================================

RSI_LENGTH = 6

TIMEFRAMES = {
    "1h": {
        "interval": "1h",
        "long": 5.0,
        "short": 98.0,
    },
    "1d": {
        "interval": "1d",
        "long": 8.0,
        "short": 96.0,
    },
}

KLINE_LIMIT = 100
MAX_WORKERS = 4  # P06: bounded in-flight pairs; P05 serializes HTTP transport



# ============================================================
# TELEGRAM CONFIGURATION
# ============================================================

TELEGRAM_BOT_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "")
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_CHAT_ID", "")
TELEGRAM_CHANNEL_ID = os.getenv("TELEGRAM_CHANNEL_ID", "")
try:
    TELEGRAM_ALLOWED_USER_ID = int(os.getenv("TELEGRAM_ALLOWED_USER_ID", ""))
except ValueError:
    TELEGRAM_ALLOWED_USER_ID = None  # fail closed at startup without exposing input


# ============================================================
# LOGGING
# ============================================================

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s %(levelname)s %(message)s",
)
protect_logging(TELEGRAM_BOT_TOKEN)


# ============================================================
# THREADING AND RATE LIMITERS
# ============================================================

_thread_local = threading.local()

_bingx_client = BingXClient(BASE_URL)

_telegram_stop_event = threading.Event()
_session_stop_event = threading.Event()
_session_deadline = None
_telegram_update_offset = None
_metrics = SessionMetrics()


# ============================================================
# HTTP SESSION
# ============================================================

def get_session():
    """One reusable HTTP session per worker thread."""

    if not hasattr(_thread_local, "session"):

        session = requests.Session()
        session.trust_env = False

        # P05: the client owns every retry; adapters must not bypass pacing.
        adapter = HTTPAdapter(max_retries=0, pool_connections=30, pool_maxsize=30)

        session.mount("https://", adapter)

        _thread_local.session = session

    return _thread_local.session


# ============================================================
# BINGX REQUEST PACING
# ============================================================

def bingx_get(path, params=None):
    return _bingx_client.get(get_session, path, params, stop_requested=session_stopping)


# ============================================================
# STATE MANAGEMENT
# ============================================================

def load_state():
    return load_checkpoint(STATE_FILE)


def save_state(state):
    save_checkpoint(STATE_FILE, state)


# ============================================================
# BINGX CONTRACTS
# ============================================================

def get_active_usdt_contracts():

    data = bingx_get(
        "/openApi/swap/v2/quote/contracts"
    )

    return active_contracts(data)


def get_24h_ticker_map():

    data = bingx_get(
        "/openApi/swap/v2/quote/ticker"
    )

    if isinstance(data, dict):
        data = [data]

    if not isinstance(data, list):
        logging.warning("Invalid ticker list; 24h volume unavailable")
        return {}

    result = {}
    duplicates = set()
    for item in data:
        if not isinstance(item, dict) or not isinstance(item.get("symbol"), str) or not item["symbol"].strip():
            logging.warning("Invalid ticker row; 24h volume unavailable for row")
            continue
        symbol = item["symbol"].upper()
        if symbol in result or symbol in duplicates:
            duplicates.add(symbol)
            result.pop(symbol, None)
            logging.warning("Duplicate ticker for %s; 24h volume unavailable", symbol)
            continue
        item = dict(item)
        try:
            raw_volume = item.get("quoteVolume")
            item["quoteVolume"] = number(raw_volume, "quoteVolume", allow_zero=True)
            item["quoteVolume_decimal"] = str(raw_volume)
        except MarketDataError:
            logging.warning("Invalid 24h quote volume for %s; using N/A", symbol)
            item["quoteVolume"] = None
            item["quoteVolume_decimal"] = None
        try:
            close_ms = integer(item.get("closeTime"), "ticker closeTime")
            if close_ms < MIN_EPOCH_MS:
                raise MarketDataError("Invalid ticker closeTime epoch")
            item["quoteVolume_close_ms"] = close_ms
        except MarketDataError:
            item["quoteVolume_close_ms"] = None
            logging.warning("Invalid/missing ticker closeTime for %s; freshness unavailable", symbol)
        result[symbol] = item
    return result


# ============================================================
# KLINES
# ============================================================

def get_klines(symbol, interval):

    requested_ms = time.time_ns() // 1_000_000
    data = bingx_get(
        "/openApi/swap/v3/quote/klines",
        {"symbol": symbol, "interval": interval, "limit": KLINE_LIMIT},
    )
    observed_ms = time.time_ns() // 1_000_000
    try:
        candles = validate_klines(
            data, interval, min_count=RSI_LENGTH + 1, limit=KLINE_LIMIT,
            requested_ms=requested_ms, observed_ms=observed_ms,
        )
    except MarketDataError as exc:
        raise MarketDataError(f"{symbol} {interval}: {exc}") from exc
    if len(candles) < KLINE_LIMIT:
        logging.warning("Short candle history %s %s: %s/%s; RSI warm-up not guaranteed",
                        symbol, interval, len(candles), KLINE_LIMIT)
    return candles


# ============================================================
# RSI CALCULATION - WILDER METHOD (P04)
# ============================================================

def calculate_rsi(closes, length=RSI_LENGTH):
    return wilder_rsi(closes, length)


# ============================================================
# SCAN ONE SYMBOL
# ============================================================

def scan_one_timeframe(symbol, timeframe):
    """One pair; propagate failures so P06 can account for and reschedule them."""
    candles = get_klines(symbol, TIMEFRAMES[timeframe]["interval"])
    rsi = calculate_rsi([candle.get("close_decimal", candle["close"]) for candle in candles])
    return {
        "symbol": symbol,
        "timeframe": timeframe,
        "rsi": rsi,
        "detected_at": datetime.now(LOCAL_TZ),
        "detected_monotonic": time.monotonic(),
        "signal_price": candles[-1]["close"],
        "signal_price_decimal": candles[-1].get("close_decimal", str(candles[-1]["close"])),
        "candle_time": candles[-1]["time"],
        "candle_status": candles[-1]["status"],
        "candle_count": len(candles),
        "rsi_history_status": ("short_history" if len(candles) < KLINE_LIMIT else "requested_history"),
    }


def scan_one_symbol(symbol):
    """Compatibility helper for earlier tests/tools; production uses pair scheduler."""
    output = []
    for timeframe in TIMEFRAMES:
        try:
            output.append(scan_one_timeframe(symbol, timeframe))
        except Exception as exc:
            logging.warning("Skip %s %s: %s", symbol, timeframe, type(exc).__name__)
    return output


# ============================================================
# LATEST PRICE
# ============================================================

def get_latest_price(symbol):

    data = bingx_get(
        "/openApi/swap/v1/ticker/price",
        {"symbol": symbol},
    )

    if isinstance(data, list):

        matches = [item for item in data if isinstance(item, dict) and item.get("symbol") == symbol]
        if len(matches) != 1:
            raise MarketDataError(f"Expected one latest price for {symbol}, got {len(matches)}")
        data = matches[0]

    if (
        not isinstance(data, dict)
        or data.get("price") is None
    ):

        raise RuntimeError(
            f"Could not get latest price for {symbol}"
        )

    if data.get("symbol") != symbol:
        raise MarketDataError(f"Latest price symbol mismatch for {symbol}")
    return number(data["price"], "latest price")


# ============================================================
# MESSAGE FORMATTING
# ============================================================

def format_number(value):

    return (
        f"{value:,.10f}"
        .rstrip("0")
        .rstrip(".")
    )


def format_clock(milliseconds):

    dt = datetime.fromtimestamp(
        milliseconds / 1000,
        tz=LOCAL_TZ,
    )

    return dt.strftime("%I:%M %p")


def format_timestamp(dt):

    return dt.astimezone(
        LOCAL_TZ
    ).strftime("%H:%M:%S.%f")[:-3]


# ============================================================
# SIGNAL SETTINGS - ORIGINAL THRESHOLDS PRESERVED
# ============================================================

def get_signal(timeframe, rsi):

    settings = TIMEFRAMES[timeframe]

    if rsi <= settings["long"]:

        return (
            "long",
            "LONG <= 🟢",
        )

    if rsi >= settings["short"]:

        return (
            "short",
            "SHORT >= 🔴",
        )

    return None, None


# ============================================================
# UNIFIED MESSAGE DESIGN - LONG AND SHORT
# BOTH SIGNALS USE THE SAME TEMPLATE
# ============================================================

# ============================================================
# TELEGRAM API HELPER
# ============================================================

class TelegramRejected(RuntimeError):
    """Explicit Bot API rejection, not an ambiguous transport failure."""
    def __init__(self, code, retry_after=0):
        super().__init__(f"Telegram rejected request ({code})")
        self.code = code
        self.retry_after = retry_after


def _telegram_post(url, payload, timeout):
    # Separate transport: no environment proxies/netrc, no redirects, TLS on.
    with requests.Session() as session:
        session.trust_env = False
        return session.post(url, json=payload, timeout=timeout,
                            allow_redirects=False, verify=True)


def telegram_api_request(method, payload=None, timeout=25):
    if method not in METHODS:
        raise ValueError("Unsupported Telegram API method")
    url = f"{TELEGRAM_API}{TELEGRAM_BOT_TOKEN}/{method}"
    # Never propagate raw URLs, response descriptions, or exception chains.
    failure = None
    try:
        response = _telegram_post(url, payload or {}, timeout)
    except requests.exceptions.ConnectTimeout:
        failure = requests.exceptions.ConnectTimeout("Telegram connect timeout")
    except requests.exceptions.RequestException:
        failure = requests.exceptions.RequestException("Telegram transport failure")
    if failure is not None:
        raise failure
    status = response.status_code
    try:
        body = response.json()
    except ValueError:
        body = None
    if method in ("sendMessage", "copyMessage", "copyMessages"):
        if isinstance(body, dict) and body.get("ok") is False:
            code = body.get("error_code")
            if type(code) is int and 400 <= code < 500 and 400 <= status < 500:
                params = body.get("parameters")
                delay = params.get("retry_after", 0) if isinstance(params, dict) else 0
                delay = delay if type(delay) is int and delay >= 0 else 0
                raise TelegramRejected(code, delay)
    if not 200 <= status < 300:
        raise requests.HTTPError(f"Telegram HTTP {status}")
    if not isinstance(body, dict) or body.get("ok") is not True or "result" not in body:
        raise RuntimeError("Invalid or unsuccessful Telegram API response")
    return body["result"]


# ============================================================
# TELEGRAM RSI ALERTS
# PRIVATE CHAT + VIP CHANNEL
# ============================================================

def send_telegram_alert(
    symbol, timeframe, signal_label, direction, price, detected_at,
    volume_text, candle_time, *, rsi, candle_status, detected_monotonic,
    destinations=None, on_delivery=None,
):
    # signal_label remains in the interface for compatibility; approved display
    # is derived from direction and the unrounded RSI snapshot.
    if destinations is None:
        destinations = [str(TELEGRAM_CHAT_ID), str(TELEGRAM_CHANNEL_ID)]
    destinations = list(dict.fromkeys(destinations))
    fields = dict(symbol=symbol, timeframe=timeframe, direction=direction,
                  rsi=rsi, price=price, detected_at=detected_at,
                  volume_text=volume_text, candle_time=candle_time, candle_status=candle_status)
    initial_text = build_message(**fields)
    sent_messages = []
    send_errors = []
    # Send both initial alerts before any edit; avoid delaying the second
    # destination just to populate acknowledgement fields in the first.
    for destination in destinations:
        # P15: never start a new destination request once shutdown begins.
        if session_stopping():
            send_errors.append(destination)
            _metrics.add("alert_shutdown_deferred")
            break
        role = "private" if destination == str(TELEGRAM_CHAT_ID) else "VIP"
        # Persist intent before crossing the network. If this save fails, do not send.
        if on_delivery:
            on_delivery(destination, "in_flight")
        _metrics.add("alert_attempt_" + role)
        try:
            result = telegram_api_request("sendMessage", {
                "chat_id": destination, "text": initial_text, "parse_mode": "HTML",
            })
            message_id = result["message_id"]
            if type(message_id) is not int or message_id <= 0:
                raise RuntimeError("Invalid Telegram message ID")
            acknowledged_mono = time.monotonic()
            acknowledged_at = datetime.now(LOCAL_TZ)
        except Exception as exc:
            send_errors.append(destination)
            confirmed = isinstance(exc, (TelegramRejected, requests.exceptions.ConnectTimeout))
            status = "pending" if confirmed else "uncertain"
            _metrics.add("alert_" + status + "_" + role)
            retry_after = exc.retry_after if isinstance(exc, TelegramRejected) else 0
            if on_delivery:
                on_delivery(destination, status, retry_after=retry_after)
            logging.error("P09 send outcome status=%s type=%s", status, type(exc).__name__)
            continue
        elapsed = None if detected_monotonic is None else acknowledged_mono - detected_monotonic
        _metrics.acknowledgement(role, elapsed)
        # Record the acknowledged ID BEFORE editing or proceeding to the next send.
        if on_delivery:
            on_delivery(destination, "acknowledged", message_id=message_id)
        timing = (acknowledged_at, elapsed if elapsed is not None and elapsed >= 0 else None)
        sent_messages.append((destination, message_id, *timing))
        logging.info("P09 Telegram acknowledgement destination=%s elapsed=%s",
                     "private" if destination == str(TELEGRAM_CHAT_ID) else "VIP", elapsed)
    for destination, message_id, acknowledged_at, elapsed in sent_messages:
        if session_stopping():
            _metrics.add("alert_edit_shutdown_deferred")
            continue
        try:
            telegram_api_request("editMessageText", {
                "chat_id": destination, "message_id": message_id,
                "text": build_message(**fields, sent_at=acknowledged_at, delay_seconds=elapsed),
                "parse_mode": "HTML",
            })
        except Exception as exc:
            _metrics.add("alert_edit_failed")
            # Message already exists. Never send it again just because its edit failed.
            logging.error("P08 timing edit failed destination=%s type=%s",
                          "private" if destination == str(TELEGRAM_CHAT_ID) else "VIP", type(exc).__name__)
    if send_errors:
        raise RuntimeError("RSI alert not acknowledged by all destinations")


# ============================================================
# TELEGRAM WEBHOOK CHECK
# ============================================================

def check_telegram_webhook():

    result = telegram_api_request(
        "getWebhookInfo"
    )

    webhook_url = result.get("url", "")

    if webhook_url:

        logging.error(
            "Telegram Webhook is active. "
            "getUpdates cannot run simultaneously. "
            "Webhook was NOT deleted or modified."
        )

        return False

    logging.info(
        "Telegram Webhook check passed. "
        "Long polling can be used."
    )

    return True


# ============================================================
# TELEGRAM PRIVATE MESSAGE FORWARDING
# ============================================================

def process_telegram_updates(updates, publisher):
    global _telegram_update_offset
    if _telegram_stop_event.is_set():
        return
    next_offset = publisher.ingest(updates)
    if next_offset is not None:
        _telegram_update_offset = max(_telegram_update_offset or 0, next_offset)


def telegram_receiver():
    global _telegram_update_offset
    _telegram_update_offset = None  # do not carry old offsets across sessions
    try:
        publisher = ManualPublisher(MANUAL_STATE_FILE, TELEGRAM_ALLOWED_USER_ID,
                                    TELEGRAM_CHANNEL_ID, telegram_api_request, TelegramRejected, metrics=_metrics)
    except Exception as exc:
        logging.error("P11 manual state unavailable; receiver stopped type=%s", type(exc).__name__)
        return
    while not _telegram_stop_event.is_set():
        try:
            if not check_telegram_webhook():
                return
            break
        except Exception as exc:
            _metrics.add("webhook_errors")
            logging.warning("P11 webhook check failed type=%s", type(exc).__name__)
            _telegram_stop_event.wait(5)
    while not _telegram_stop_event.is_set():
        try:
            payload = {"timeout": publisher.poll_timeout(), "allowed_updates": ["message"]}
            if _telegram_update_offset is not None:
                payload["offset"] = _telegram_update_offset
            updates = telegram_api_request("getUpdates", payload, timeout=35)
        except Exception as exc:
            _metrics.add("poll_errors")
            logging.warning("P11 polling failed type=%s", type(exc).__name__)
            _telegram_stop_event.wait(5)
            # A temporary polling failure must not block already stored work.
            updates = []
        if _telegram_stop_event.is_set():
            break
        try:
            if updates:
                process_telegram_updates(updates, publisher)
            if not _telegram_stop_event.is_set():
                publisher.run_one()
        except Exception as exc:
            # Durable checkpoint failure is fail-closed; never confirm or resend blindly.
            logging.error("P11 manual receiver stopped type=%s", type(exc).__name__)
            return
    logging.info("Telegram private message receiver stopped.")


def start_telegram_receiver():

    def run_receiver():
        try:
            telegram_receiver()
        finally:
            if not _telegram_stop_event.is_set():
                _metrics.add("receiver_unexpected_exit")
    receiver_thread = threading.Thread(
        target=run_receiver,
        name="TelegramPrivateReceiver",
        daemon=True,
    )

    receiver_thread.start()

    logging.info(
        "Telegram receiver thread started."
    )

    return receiver_thread


# ============================================================
# BINGX SCAN CYCLE
# ============================================================

def process_scan_result(state, item, ticker_map, ticker_requested_mono=None):
    """Single-writer active-zone deduplication, with independent destination receipts."""
    symbol, timeframe = item["symbol"], item["timeframe"]
    state_key = f"{symbol}|{timeframe}"
    zones = state["zones"]
    records = state.setdefault("deliveries", {})
    direction, signal_label = get_signal(timeframe, item["rsi"])
    _metrics.add("signal_matches" if direction is not None else "neutral_observations")
    record = records.get(state_key)
    if direction is None:
        if state_key in zones or record is not None:
            if record is not None:
                logging.info("P09 zone ended %s; outstanding destinations retired: %s", state_key,
                             list(e["status"] for e in record["destinations"].values()))
            zones.pop(state_key, None)
            records.pop(state_key, None)
            save_state(state)
            return "rearmed"
        return "neutral"
    # Old completed zones are backward compatible. Opposite-zone transition
    # starts a new episode even if the intervening episode was not fully sent.
    if record is None and zones.get(state_key) == direction:
        return "duplicate_suppressed"
    if record is not None and record["direction"] != direction:
        logging.info("P09 zone reversed %s; previous destinations retired: %s", state_key,
                     list(e["status"] for e in record["destinations"].values()))
        records.pop(state_key)
        record = None
    zones.pop(state_key, None)
    if record is None:
        try:
            price = number(item.get("signal_price"), "signal snapshot price")
            price = item.get("signal_price_decimal", price)
            ticker = ticker_map.get(symbol, {})
            quote_volume = ticker.get("quoteVolume_decimal", ticker.get("quoteVolume"))
            local_age = None if ticker_requested_mono is None else time.monotonic() - ticker_requested_mono
            close_ms = ticker.get("quoteVolume_close_ms")
            source_age = None if close_ms is None else (time.time_ns() // 1_000_000 - close_ms) / 1000
            age = max(local_age, source_age) if local_age is not None and source_age is not None and local_age >= 0 and source_age >= 0 else None
            fields = dict(symbol=symbol, timeframe=timeframe, signal_label=signal_label,
                          direction=direction.upper(), price=price, detected_at=item["detected_at"],
                          volume_text=format_volume_snapshot(quote_volume, age), candle_time=item["candle_time"],
                          rsi=item["rsi"], candle_status=item.get("candle_status", "Unknown"),
                          detected_monotonic=item["detected_monotonic"])
            destinations = list(dict.fromkeys([str(TELEGRAM_CHAT_ID), str(TELEGRAM_CHANNEL_ID)]))
            record = new_record(direction, fields, destinations)
            records[state_key] = record
            _metrics.add("new_alert_episodes")
        except Exception as exc:
            logging.error("P09 invalid alert %s %s: %s", symbol, timeframe, type(exc).__name__)
            return "send_failed"
    else:
        fields = restore_fields(record)
    # Do not send stored alerts to a destination removed from configuration.
    configured = list(dict.fromkeys([str(TELEGRAM_CHAT_ID), str(TELEGRAM_CHANNEL_ID)]))
    entries = record["destinations"]
    for old in list(entries):
        if old not in configured:
            del entries[old]
    for dest in configured:
        entries.setdefault(dest, {"status": "pending"})
    if all(entries[d]["status"] == "acknowledged" for d in configured):
        zones[state_key] = direction
        records.pop(state_key)
        save_state(state)
        return "duplicate_suppressed"
    targets = [d for d in configured if entries[d]["status"] == "pending"
               and entries[d].get("retry_not_before", 0) <= time.time()]
    if not targets:
        return "delivery_uncertain" if any(e["status"] in ("uncertain", "in_flight") for e in entries.values()) else "retry_deferred"

    def update(destination, status, *, message_id=None, retry_after=0):
        entry = {"status": status}
        if message_id is not None:
            entry["message_id"] = message_id
        if retry_after:
            entry["retry_not_before"] = time.time() + retry_after
        previous = entries[destination]
        entries[destination] = entry
        try:
            save_state(state)
        except Exception:
            if status == "in_flight":
                # No network request has started: safe to try again later.
                entries[destination] = previous
            raise

    try:
        send_telegram_alert(**fields, destinations=targets, on_delivery=update)
    except Exception as exc:
        # A local save error or unexpected interruption leaves in_flight blocked.
        # Keep any receipts already obtained in memory and save again at cycle end.
        logging.error("P09 alert incomplete %s %s: %s", symbol, timeframe, type(exc).__name__)
        if any(e["status"] == "acknowledged" for e in entries.values()):
            return "partial_delivery"
        if any(e["status"] in ("uncertain", "in_flight") for e in entries.values()):
            return "delivery_uncertain"
        return "send_failed"
    # Successful return alone is not enough: require recorded receipts.
    if any(entries[d]["status"] != "acknowledged" for d in targets):
        logging.error("P09 send returned without recorded acknowledgements")
        return "send_failed"
    if all(entries[d]["status"] == "acknowledged" for d in configured):
        zones[state_key] = direction
        records.pop(state_key)
        save_state(state)
        return "sent"
    return "partial_delivery"


def scan_cycle(state, *, priority=(), deadline=None):

    cycle_started = time.monotonic()

    if session_stopping():
        raise RuntimeError("Session stopping")

    logging.info(
        "Loading active BingX USDT perpetual contracts..."
    )

    symbols = get_active_usdt_contracts()

    logging.info(
        "Found %s active USDT contracts",
        len(symbols),
    )

    logging.info(
        "Loading 24h ticker information..."
    )

    ticker_requested_mono = time.monotonic()
    try:
        ticker_map = get_24h_ticker_map()
    except Exception as exc:
        _metrics.add("ticker_errors")
        logging.warning("Ticker snapshot unavailable: %s; using N/A", type(exc).__name__)
        ticker_map = {}

    # A single dispatch worker owns the zone state throughout this cycle.
    # One queued item per validated pair; no Telegram or price HTTP calls in
    # the scheduler callback. Drain before the next cycle to retain zone ordering.
    futures = []
    def dispatch(snapshot):
        if session_stopping() or (deadline is not None and time.monotonic() >= deadline):
            return "shutdown_deferred"
        return process_scan_result(state, snapshot, ticker_map, ticker_requested_mono)

    with ThreadPoolExecutor(max_workers=1, thread_name_prefix="alert-dispatch") as delivery:
        def enqueue(item):
            snapshot = dict(item)
            snapshot.setdefault("detected_at", datetime.now(LOCAL_TZ))
            snapshot.setdefault("detected_monotonic", time.monotonic())
            pair = (snapshot["symbol"], snapshot["timeframe"])
            futures.append((pair, delivery.submit(dispatch, snapshot)))

        report = scan_pairs(
            symbols, TIMEFRAMES, scan_one_timeframe, priority=priority,
            max_workers=MAX_WORKERS, deadline=deadline,
            cooldown_remaining=lambda: _bingx_client.snapshot()["cooldown_remaining_seconds"],
            on_result=enqueue, stop_requested=session_stopping,
        )
        logging.info("P06 coverage: validated %s/%s (%.2f%%); missing %s; "
                     "attempted pairs %s; pair attempts %s; first-pass successes %s; recovered %s; unattempted %s; "
                     "scan %.2fs; stop=%s",
                     len(report.results), len(report.expected), report.coverage, len(report.missing),
                     len(report.attempts), sum(report.attempts.values()), report.first_pass_successes, report.recovered,
                     len(report.unattempted), report.elapsed_seconds, report.stop_reason or "none")
        for symbol, timeframe in report.missing:
            failure = report.failures.get((symbol, timeframe))
            logging.warning("P06 incomplete scan: %s %s: %s", symbol, timeframe,
                            failure.reason if failure else "not scheduled (cycle stopped)")
        counts = Counter()
        deferred = []
        for pair, future in futures:
            try:
                outcome = future.result()
                counts[outcome] += 1
                if outcome in ("shutdown_deferred", "partial_delivery", "send_failed") and session_stopping():
                    deferred.append(pair)
                elif outcome == "shutdown_deferred":
                    deferred.append(pair)
            except Exception as exc:
                deferred.append(pair)
                counts["worker_error"] += 1
                logging.error("P07 unexpected dispatch worker error: %s", type(exc).__name__)
        report.dispatch_counts = dict(counts)
    report.dispatch_deferred = tuple(deferred)
    state["scan_priority"] = [list(pair) for pair in report.next_priority]
    save_state(state)
    logging.info("P07 dispatch outcomes: %s", report.dispatch_counts)

    logging.info("P05 cumulative API metrics: %s", _bingx_client.snapshot())
    logging.info(
        "Scan cycle ended. State saved. Total cycle %.2fs; see P06 coverage above.",
        time.monotonic() - cycle_started,
    )
    _metrics.cycle(report, time.monotonic() - cycle_started)
    return report


# ============================================================
# MAIN
# ============================================================

def session_stopping():
    return _session_stop_event.is_set() or (_session_deadline is not None and time.monotonic() >= _session_deadline)


def main():
    global _session_deadline, _metrics

    try:
        run_minutes = int(os.getenv("RUN_MINUTES", "345"))
        pause_seconds = float(os.getenv("CYCLE_PAUSE_SECONDS", "1"))
    except ValueError:
        raise ValueError("Invalid runtime configuration") from None
    validate_config(TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID, TELEGRAM_CHANNEL_ID,
                    TELEGRAM_ALLOWED_USER_ID, run_minutes, pause_seconds)

    run_seconds = max(
        60,
        run_minutes * 60,
    )

    stop_at = (
        time.monotonic() + run_seconds
    )

    _metrics = SessionMetrics()
    _session_deadline = stop_at
    session_started = time.monotonic()
    state = load_state()

    logging.info(
        "Starting BingX scanner and Telegram receiver. "
        "Run duration: %s minutes. "
        "Pause between scans: %s seconds.",
        run_minutes,
        pause_seconds,
    )

    receiver_thread = start_telegram_receiver()

    cycle_number = 0
    priority = tuple(tuple(pair) for pair in state.get("scan_priority", []))
    outage_streak = 0

    try:
        while not _session_stop_event.is_set() and time.monotonic() < stop_at:

            cycle_number += 1
            _metrics.add("cycles_started")
            cycle_started = time.monotonic()

            logging.info(
                "========== SCAN CYCLE %s ==========",
                cycle_number,
            )

            try:

                report = scan_cycle(state, priority=priority, deadline=stop_at)
                priority = report.next_priority
                if report.stop_reason in ("shared_cooldown", "systemic_failures") or not report.results:
                    outage_streak += 1
                else:
                    outage_streak = 0

            except Exception as exc:

                outage_streak += 1
                _metrics.add("cycle_errors")
                logging.error("Scan cycle %s failed; scanner will retry. type=%s", cycle_number, type(exc).__name__)

            elapsed = (
                time.monotonic() - cycle_started
            )

            remaining = (
                stop_at - time.monotonic()
            )

            if remaining <= 0:
                break

            cooldown = _bingx_client.snapshot()["cooldown_remaining_seconds"]
            sleep_for = next_cycle_delay(pause_seconds, outage_streak, cooldown, remaining)

            logging.info(
                "Cycle %s took %.1f seconds. "
                "Next full pass starts after %.1f second(s).",
                cycle_number,
                elapsed,
                sleep_for,
            )

            if sleep_for:
                _session_stop_event.wait(sleep_for)

    finally:
        _telegram_stop_event.set()
        receiver_thread.join(timeout=100)
        if receiver_thread.is_alive():
            raise RuntimeError("Manual receiver did not stop; refusing clean handoff")
        save_state(state)
        logging.info("Scanner session finished; local state saved and receiver stopped.")
        publish_session_report(time.monotonic() - session_started)


def publish_session_report(elapsed):
    """Administrative summary after safe local save. Never publish to VIP."""
    try:
        report = _metrics.snapshot(_bingx_client.snapshot(), elapsed)
        logging.info("P14 session report %s", json.dumps(report, sort_keys=True, allow_nan=False))
        if os.getenv("PRIVATE_SESSION_REPORT", "1") == "1":
            result = telegram_api_request("sendMessage", {"chat_id": TELEGRAM_CHAT_ID, "text": private_summary(report)}, timeout=(3, 8))
            if not isinstance(result, dict) or type(result.get("message_id")) is not int or result["message_id"] <= 0:
                raise RuntimeError("Invalid administrative report receipt")
            logging.info("P14 private administrative report acknowledged")
    except Exception as exc:
        logging.warning("P14 administrative report failed type=%s", type(exc).__name__)


def request_session_stop(signum=None, frame=None):
    _session_stop_event.set()
    _telegram_stop_event.set()


if __name__ == "__main__":

    try:
        signal.signal(signal.SIGTERM, request_session_stop)
        signal.signal(signal.SIGINT, request_session_stop)
        main()
    except Exception as exc:
        logging.error("Scanner stopped: %s", type(exc).__name__)
        raise SystemExit(1) from None
