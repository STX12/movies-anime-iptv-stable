#!/usr/bin/env python3
"""Rebuild the curated Russian movies/anime IPTV playlist from live sources.

Every run downloads public playlists, matches them against channels.json,
checks every candidate stream (HLS playlist + variant + first segment),
and writes only the currently working channels.
"""
from __future__ import annotations

import base64
import concurrent.futures
import gzip
import json
import os
import pathlib
import re
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timezone

ROOT = pathlib.Path(__file__).resolve().parent
CATALOG_PATH = ROOT / "channels.json"
OUT_PATH = ROOT / "Filmy-i-Anime.m3u"
PUBLIC_DIR = ROOT / "public"
BAD_URL_PARTS = (
    "/blocked", "blocked.m3u8", "rtk_block",
    "ott.watch", "stream.mcquack.net", "fs.uplink.kz", "dtv.vol.net.ua",
    "shift03.isp.bg", "188.113.190.15", "31.148.48.15", "212.70.131.37",
    "213.91.179.28", "185.46.16.239", "31.210.208.171", "195.64.140.147",
    "46.53.200.153", "92.114.85.87", "cdn.rostelekom-tv.xyz",
)

PORTAL_BASE = "http://me.mdmfista.com"
PORTAL_MAC = "00:1B:79:F0:AA:B5"


def is_bad_url(url: str) -> bool:
    low = url.lower()
    return any(part in low for part in BAD_URL_PARTS)


def portal_fresh_urls(stream_ids: list[int]) -> dict[int, str]:
    """Ask the portal for fresh play tokens and return HLS URLs for the given stream IDs."""
    if not stream_ids:
        return {}
    cookie = "mac=" + urllib.parse.quote(PORTAL_MAC, safe="") + "; stb_lang=ru; timezone=Europe%2FBerlin"
    ua = ("Mozilla/5.0 (QtEmbedded; U; Linux; C) AppleWebKit/533.3 (KHTML, like Gecko) "
          "MAG200 stbapp ver: 2 rev: 250 Safari/533.3")
    headers = {"User-Agent": ua, "Cookie": cookie, "X-User-Agent": "Model: MAG250; Link: WiFi"}
    try:
        hs_url = PORTAL_BASE + "/portal.php?" + urllib.parse.urlencode(
            {"type": "stb", "action": "handshake", "token": "", "JsHttpRequest": "1-xml"})
        with urllib.request.urlopen(urllib.request.Request(hs_url, headers=headers), timeout=20) as r:
            token = json.loads(r.read().decode("utf-8", "replace"))["js"]["token"]
    except Exception as exc:
        log(f"[portal] handshake failed: {exc}")
        return {}
    h2 = dict(headers)
    h2["Authorization"] = "Bearer " + token
    out: dict[int, str] = {}
    for sid in stream_ids:
        for attempt in (1, 2):
            try:
                params = {
                    "type": "itv", "action": "create_link",
                    "cmd": f"ffmpeg http://localhost/ch/{sid}_",
                    "series": "0", "forced_storage": "undefined",
                    "disable_ad": "0", "download": "0",
                    "force_ch_link_check": "0", "JsHttpRequest": "1-xml",
                }
                u = PORTAL_BASE + "/portal.php?" + urllib.parse.urlencode(params)
                with urllib.request.urlopen(urllib.request.Request(u, headers=h2), timeout=20) as r:
                    payload = json.loads(r.read().decode("utf-8", "replace"))
                cmd = payload.get("js", {}).get("cmd", "")
                if " " not in cmd:
                    raise ValueError("create_link returned no stream URL")
                url = cmd.split(" ", 1)[1].strip()
                if not url.startswith(("http://", "https://")):
                    raise ValueError("invalid stream URL")
                url = re.sub(r"([?&]extension=)ts\b", r"\1m3u8", url)
                if "extension=" not in url:
                    url += ("&" if "?" in url else "?") + "extension=m3u8"
                out[sid] = url
                break
            except Exception as exc:
                if attempt == 1:
                    time.sleep(0.7)
                else:
                    log(f"[portal] stream {sid} failed: {exc}")
        time.sleep(0.05)
    log(f"[portal] fresh HLS URLs: {len(out)}/{len(stream_ids)}")
    return out


_RATE_LOCK = threading.Lock()
_RATE_NEXT: dict[str, float] = {}


def throttle(url: str) -> None:
    host = urllib.parse.urlparse(url).netloc
    if host == "138.201.201.47":
        with _RATE_LOCK:
            wait = _RATE_NEXT.get(host, 0.0) - time.monotonic()
            if wait > 0:
                time.sleep(wait)
            _RATE_NEXT[host] = time.monotonic() + 6.0


UA = "VLC/3.0.20 LibVLC/3.0.20"
TIMEOUT = 10
MAX_SOURCE_BYTES = 8_000_000
MAX_CANDIDATES = 12

VIASAT_HOST = "138.201.201.47"
VIASAT_STREAM_URL = "https://uk.ukrainske.tv/{slug}/index.m3u8?token={token}"
VIASAT_REFERER = "http://138.201.201.47/"
VIASAT_BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/156.0.0.0 Safari/537.36"
)


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def viasat_stream_url(slug: str, token: str) -> str:
    return VIASAT_STREAM_URL.format(slug=slug, token=urllib.parse.quote(token, safe="._-"))


def jwt_expiry(token: str) -> float:
    """Return the JWT exp claim as a unix timestamp (0 if unparseable)."""
    try:
        payload = token.split(".")[1]
        payload += "=" * (-len(payload) % 4)
        data = json.loads(base64.urlsafe_b64decode(payload).decode("utf-8", "replace"))
        return float(data.get("exp") or 0)
    except Exception:
        return 0.0


def resolve_viasat_token(sources: list[tuple[str, list[str]]]) -> str | None:
    """Fetch one reusable HLS token for all Viasat Kino UA channels.

    The playlist.php proxy occasionally rate-limits token generation (HTTP 500
    wrapping an upstream 429). A single token is valid for all four channels
    and ~24h, so we only ask for one fresh token per build. When refresh
    fails, the previous playlist's tokenized URLs remain valid candidates.
    """
    env = os.environ.get("VIASAT_TOKEN", "").strip()
    if env and jwt_expiry(env) > time.time() + 300:
        return env
    if not sources:
        return None
    opener = urllib.request.build_opener(_NoRedirect)
    for attempt in (1, 2):
        url, opts = sources[0]
        headers = {
            "User-Agent": VIASAT_BROWSER_UA,
            "Referer": VIASAT_REFERER,
            "Accept": "*/*",
        }
        for opt in opts:
            if opt.lower().startswith("http-user-agent="):
                headers["User-Agent"] = opt.split("=", 1)[1]
        throttle(url)
        try:
            opener.open(urllib.request.Request(url, headers=headers), timeout=15).close()
        except urllib.error.HTTPError as exc:
            location = exc.headers.get("Location", "") if exc.headers else ""
            match = re.search(r"[?&]token=([^&\s]+)", location)
            if match:
                token = urllib.parse.unquote(match.group(1))
                if jwt_expiry(token) > time.time() + 300:
                    return token
        except Exception:
            pass
        if attempt == 1:
            time.sleep(8)
    return None

SOURCES = [
    ("iptv-org: Russia streams", "https://raw.githubusercontent.com/iptv-org/iptv/master/streams/ru.m3u"),
    ("Free-TV IPTV", "https://raw.githubusercontent.com/Free-TV/IPTV/master/playlist.m3u8"),
    ("iptv-org: Movies", "https://iptv-org.github.io/iptv/categories/movies.m3u"),
    ("iptv-org: Animation", "https://iptv-org.github.io/iptv/categories/animation.m3u"),
    ("iptv-org: Series", "https://iptv-org.github.io/iptv/categories/series.m3u"),
    ("iptv-org: Kids", "https://iptv-org.github.io/iptv/categories/kids.m3u"),
    ("iptv-org: Russia", "https://iptv-org.github.io/iptv/countries/ru.m3u"),
    ("iptv-org: Russian language", "https://iptv-org.github.io/iptv/languages/rus.m3u"),
    ("ngrch/iptv", "https://raw.githubusercontent.com/ngrch/iptv/main/ru.m3u"),
    ("ngrch/iptv full", "https://raw.githubusercontent.com/ngrch/iptv/main/ru_full.m3u"),
    ("tv-rus", "https://tv-rus.github.io/ru.m3u"),
    ("ivamakker/iptv-ru-am", "https://raw.githubusercontent.com/ivamakker/iptv-ru-am/main/iptv-ru-am.m3u"),
]


def log(*args: object) -> None:
    print(*args, flush=True)


def clean_title(title: str) -> str:
    return re.sub(r"\s+", " ", title).strip().lower()


def parse_m3u(text: str) -> list[dict]:
    entries: list[dict] = []
    cur: dict | None = None
    for raw in text.splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith("#EXTINF"):
            m = re.match(r"#EXTINF:[-0-9.]+\s*(.*),(.*)$", line)
            attrs = dict(re.findall(r'([\w-]+)="([^"]*)"', m.group(1))) if m else {}
            title = m.group(2).strip() if m else ""
            cur = {"attrs": attrs, "title": title, "opts": []}
        elif line.startswith("#EXTVLCOPT:") and cur is not None:
            cur["opts"].append(line.split(":", 1)[1].strip())
        elif line.startswith(("http://", "https://")) and cur is not None:
            cur["url"] = line
            entries.append(cur)
            cur = None
    return entries


def fetch_text(url: str, timeout: int = 25) -> str | None:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "Mozilla/5.0 (compatible; kino-anime-playlist-updater/1.0)",
            "Accept": "*/*",
            "Accept-Encoding": "identity",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            data = resp.read(MAX_SOURCE_BYTES + 1)
        if len(data) > MAX_SOURCE_BYTES:
            data = data[:MAX_SOURCE_BYTES]
        return data.decode("utf-8", "ignore")
    except Exception as exc:
        log(f"[source] {url}: {exc}")
        return None


def fetch_stream(
    url: str,
    opts: list[str] | None = None,
    *,
    timeout: int = TIMEOUT,
    max_bytes: int = 150_000,
    range_bytes: int | None = None,
) -> tuple[int, str, str, bytes]:
    headers = {
        "User-Agent": UA,
        "Accept": "*/*",
        "Accept-Encoding": "identity",
        "Connection": "close",
    }
    for opt in opts or []:
        low = opt.lower()
        if low.startswith("http-referrer="):
            headers["Referer"] = opt.split("=", 1)[1]
        elif low.startswith("http-user-agent="):
            headers["User-Agent"] = opt.split("=", 1)[1]
    if range_bytes:
        headers["Range"] = f"bytes=0-{range_bytes - 1}"
    req = urllib.request.Request(url, headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            data = resp.read(max_bytes)
            status = resp.getcode()
            ctype = resp.headers.get("Content-Type", "")
            final = resp.geturl()
        if data[:2] == b"\x1f\x8b":
            try:
                data = gzip.decompress(data)
            except Exception:
                pass
        return status, ctype, final, data
    except urllib.error.HTTPError as exc:
        try:
            body = exc.read(4096)
        except Exception:
            body = b""
        ctype = exc.headers.get("Content-Type", "") if exc.headers else ""
        return exc.code, ctype, url, body
    except Exception:
        return 0, "", url, b""


def verify_stream(url: str, opts: list[str] | None = None) -> tuple[bool, str]:
    """Check that a URL serves usable HLS/MPEG-TS media, not just HTTP 200."""
    last_detail = ""
    for attempt in (1, 2, 3):
        if is_bad_url(url):
            return False, "blocked source"
        throttle(url)
        code, ctype, base, data = fetch_stream(url, opts, max_bytes=150_000)
        if is_bad_url(base):
            return False, "redirected to blocked page"
        if code not in (200, 206):
            last_detail = f"http={code}"
            if code in (0, 429, 500, 502, 503, 504) and attempt < 3:
                time.sleep(2.0 * attempt)
                continue
            return False, last_detail
        if not data:
            last_detail = "empty response"
            if attempt == 1:
                time.sleep(0.5)
                continue
            return False, last_detail

        # Continuous MPEG-TS sources are intentionally rejected: they get cut
        # off after a short time by the portal and make players jump channels.
        if data[:1] == b"\x47" and b"#EXTM3U" not in data[:512]:
            return False, f"direct-ts rejected ({len(data)}B)"

        if b"#EXTM3U" not in data[:512]:
            return False, f"not HLS ({ctype or 'no type'}, {len(data)}B)"

        current_base = base
        current_data = data
        retryable = False
        result: tuple[bool, str] | None = None
        for _depth in range(4):
            txt = current_data.decode("utf-8", "ignore")
            lines = txt.splitlines()

            if "#EXT-X-STREAM-INF" in txt:
                variant = None
                for i, line in enumerate(lines):
                    if line.strip().startswith("#EXT-X-STREAM-INF"):
                        for nxt in lines[i + 1 :]:
                            s = nxt.strip()
                            if s and not s.startswith("#"):
                                variant = s
                                break
                        break
                if not variant:
                    result = (False, "variant URI missing")
                    break
                variant_url = urllib.parse.urljoin(current_base, variant)
                vcode, vctype, current_base, current_data = fetch_stream(
                    variant_url, opts, max_bytes=250_000
                )
                if is_bad_url(current_base):
                    result = (False, "variant redirected to blocked page")
                    break
                if vcode not in (200, 206) or not current_data:
                    retryable = vcode == 0 or vcode >= 500 or vcode == 429
                    result = (False, f"variant http={vcode} {len(current_data)}B")
                    break
                if current_data[:1] == b"\x47" and b"#EXTM3U" not in current_data[:512]:
                    result = (False, f"variant direct-ts rejected ({len(current_data)}B)")
                    break
                if b"#EXTM3U" not in current_data[:512]:
                    result = (False, f"variant not HLS ({vctype}, {len(current_data)}B)")
                    break
                # Whether this is a media playlist or a nested master, parse it next.
                continue

            key_line = next((ln.strip() for ln in lines if ln.strip().startswith("#EXT-X-KEY")), "")
            if key_line:
                km = re.search(r'URI="([^"]+)"', key_line)
                if km:
                    key_url = urllib.parse.urljoin(current_base, km.group(1))
                    kcode, _, kbase, kdata = fetch_stream(key_url, opts, max_bytes=64)
                    if is_bad_url(kbase) or kcode not in (200, 206) or len(kdata) < 16:
                        result = (False, f"encrypted key failed http={kcode}")
                        break

            segments = [ln.strip() for ln in lines if ln.strip() and not ln.strip().startswith("#")]
            if not segments:
                result = (False, "segment missing")
                break
            picks = [segments[0], segments[-1]]
            if len(segments) > 2:
                picks.insert(1, segments[len(segments) // 2])
            seen_segments: set[str] = set()
            seg_ok = False
            seg_detail = "segment failed"
            seg_retryable = False
            for segment in picks:
                if segment in seen_segments:
                    continue
                seen_segments.add(segment)
                segment_url = urllib.parse.urljoin(current_base, segment)
                scode, sctype, _, sdata = fetch_stream(
                    segment_url, opts, max_bytes=4096, range_bytes=4096
                )
                if scode == 416:
                    scode, sctype, _, sdata = fetch_stream(segment_url, opts, max_bytes=4096)
                if scode not in (200, 206):
                    seg_detail = f"segment http={scode}"
                    seg_retryable = scode == 0 or scode >= 500 or scode == 429
                    continue
                if len(sdata) < 188:
                    seg_detail = f"segment too short ({len(sdata)}B)"
                    seg_retryable = True
                    continue
                head = sdata[:256].lower()
                if sdata.lstrip()[:1] == b"<" or b"<html" in head or b"<body" in head:
                    seg_detail = "segment is HTML"
                    seg_retryable = False
                    continue
                if sdata[:1] == b"\x47" or len(sdata) >= 1024:
                    seg_ok = True
                    seg_detail = f"ok ({len(sdata)}B segment)"
                    break
                seg_detail = f"segment invalid ({len(sdata)}B)"
                seg_retryable = True
            retryable = seg_retryable
            result = (seg_ok, seg_detail)
            break

        if result is None:
            result = (False, "playlist nested too deep")
        ok, detail = result
        last_detail = detail
        if ok:
            return True, detail
        if retryable and attempt < 3:
            time.sleep(2.0 * attempt)
            continue
        return False, detail

    return False, last_detail


def load_media_playlist(url: str, opts: list[str] | None = None) -> tuple[bool, str, dict | None]:
    """Load an HLS master/media playlist, following redirects and the first variant.

    Returns (ok, detail, info) where info holds the redirected base URL, the
    media playlist text and timing fields needed for a live refresh check.
    """
    current = url
    for _depth in range(5):
        if is_bad_url(current):
            return False, "blocked source", None
        last_detail = ""
        code = 0
        ctype = ""
        base = current
        data = b""
        for attempt in (1, 2):
            code, ctype, base, data = fetch_stream(current, opts, max_bytes=300_000)
            if is_bad_url(base):
                return False, "redirected to blocked page", None
            if code in (200, 206) and data:
                break
            last_detail = f"http={code} {len(data)}B"
            if attempt == 1 and code in (0, 429, 500, 502, 503, 504):
                time.sleep(1.5)
                continue
            return False, last_detail, None
        if data[:1] == b"\x47" and b"#EXTM3U" not in data[:512]:
            return False, f"direct-ts rejected ({len(data)}B)", None
        if b"#EXTM3U" not in data[:512]:
            return False, f"not HLS ({ctype or 'no type'}, {len(data)}B)", None
        txt = data.decode("utf-8", "ignore")
        lines = txt.splitlines()
        if "#EXT-X-STREAM-INF" in txt:
            variant = None
            for i, line in enumerate(lines):
                if line.strip().startswith("#EXT-X-STREAM-INF"):
                    for nxt in lines[i + 1:]:
                        n = nxt.strip()
                        if n and not n.startswith("#"):
                            variant = n
                            break
                    break
            if not variant:
                return False, "variant URI missing", None
            current = urllib.parse.urljoin(base, variant)
            continue

        key_line = next((ln.strip() for ln in lines if ln.strip().startswith("#EXT-X-KEY")), "")
        if key_line:
            km = re.search(r'URI="([^"]+)"', key_line)
            if km:
                key_url = urllib.parse.urljoin(base, km.group(1))
                kcode, _, kbase, kdata = fetch_stream(key_url, opts, max_bytes=64)
                if is_bad_url(kbase) or kcode not in (200, 206) or len(kdata) < 16:
                    return False, f"encrypted key failed http={kcode}", None

        segments = [ln.strip() for ln in lines if ln.strip() and not ln.strip().startswith("#")]
        if not segments:
            return False, "segment missing", None
        tmatch = re.search(r"#EXT-X-TARGETDURATION:\s*([0-9.]+)", txt)
        target = float(tmatch.group(1)) if tmatch else 10.0
        smatch = re.search(r"#EXT-X-MEDIA-SEQUENCE:\s*(\d+)", txt)
        seq = int(smatch.group(1)) if smatch else 0
        return True, "hls", {
            "base": base,
            "text": txt,
            "target": target,
            "seq": seq,
            "last": segments[-1],
            "segments": segments,
        }
    return False, "playlist nested too deep", None


def check_segment(base: str, segment: str, opts: list[str] | None = None) -> tuple[bool, str]:
    segment_url = urllib.parse.urljoin(base, segment)
    scode, sctype, _, sdata = fetch_stream(segment_url, opts, max_bytes=4096, range_bytes=4096)
    if scode == 416:
        scode, sctype, _, sdata = fetch_stream(segment_url, opts, max_bytes=4096)
    if scode not in (200, 206):
        return False, f"segment http={scode}"
    if len(sdata) < 188:
        return False, f"segment too short ({len(sdata)}B)"
    head = sdata[:256].lower()
    if sdata.lstrip()[:1] == b"<" or b"<html" in head or b"<body" in head:
        return False, "segment is HTML"
    if sdata[:1] == b"\x47" or len(sdata) >= 1024:
        return True, f"segment ok ({len(sdata)}B)"
    return False, f"segment invalid ({len(sdata)}B)"


def verify_live_hls(url: str, opts: list[str] | None = None) -> tuple[bool, str]:
    """Verify that an HLS URL plays now AND survives a playlist refresh.

    The portal redirects live.php to a short-lived token URL (about 1-2
    minutes). Players must keep refreshing the original URL and follow a new
    redirect each time. This check reproduces that: load playlist + segment,
    wait one target duration, load the original URL again, require the media
    sequence/segment to advance, then fetch a segment from the new redirect.
    """
    ok, detail, info = load_media_playlist(url, opts)
    if not ok or not info:
        return False, detail
    ok, seg_detail = check_segment(info["base"], info["last"], opts)
    if not ok:
        return False, seg_detail
    first_seq = info["seq"]
    first_last = info["last"]
    target = info["target"]
    wait = min(max(target + 1.5, 4.0), 14.0)
    time.sleep(wait)
    ok2, detail2, info2 = load_media_playlist(url, opts)
    if not ok2 or not info2:
        return False, f"refresh failed: {detail2}"
    if info2["seq"] == first_seq and info2["last"] == first_last:
        return False, f"playlist did not advance (seq {first_seq})"
    ok3, seg_detail3 = check_segment(info2["base"], info2["last"], opts)
    if not ok3:
        return False, f"refreshed {seg_detail3}"
    return True, f"hls live seq {first_seq}->{info2['seq']} {seg_detail3}"



def main() -> int:
    catalog = json.loads(CATALOG_PATH.read_text(encoding="utf-8"))["channels"]
    for c in catalog:
        c["_regex"] = [re.compile(p, re.IGNORECASE) for p in c.get("match", [])]
        c["_clean_title"] = clean_title(c["title"])

    mdm_stream_ids = sorted({int(c["mdm_stream"]) for c in catalog if c.get("mdm_stream")})
    fresh_mdm = portal_fresh_urls(mdm_stream_ids)

    viasat_sources: list[tuple[str, list[str]]] = []
    for c in catalog:
        if not c.get("viasat_id"):
            continue
        opts = c.get("opts", {})
        for url in c.get("urls", []):
            if VIASAT_HOST in url:
                viasat_sources.append((url, opts.get(url, [])))
                break
    viasat_token = resolve_viasat_token(viasat_sources)
    if viasat_token:
        expires = datetime.fromtimestamp(jwt_expiry(viasat_token), timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
        log(f"[viasat] fresh token acquired (valid until {expires})")
    else:
        log("[viasat] token refresh unavailable; using previous playlist token if still valid")

    source_entries: list[tuple[str, list[dict]]] = []
    previous_text = OUT_PATH.read_text(encoding="utf-8") if OUT_PATH.exists() else ""
    if previous_text.strip():
        source_entries.append(("previous playlist", parse_m3u(previous_text)))

    for label, url in SOURCES:
        text = fetch_text(url)
        if text:
            entries = parse_m3u(text)
            source_entries.append((label, entries))
            log(f"[source] {label}: {len(entries)} entries")

    def matches(entry_title: str, c: dict) -> bool:
        t = clean_title(entry_title)
        if not t:
            return False
        if t == c["_clean_title"]:
            return True
        return any(rx.search(t) for rx in c["_regex"])

    def make_candidate(url: str, opts: list[str] | None = None, attrs: dict | None = None) -> dict:
        return {"url": url, "opts": opts or [], "attrs": attrs or {}}

    for c in catalog:
        cands: list[dict] = []
        seen: set[tuple[str, tuple[str, ...]]] = set()

        def add_candidate(entry: dict) -> None:
            url = entry.get("url", "")
            if not url.startswith(("http://", "https://")):
                return
            if "mdmfista.com" in url:
                url = re.sub(r"([?&]extension=)ts\b", r"\1m3u8", url)
                entry = dict(entry)
                entry["url"] = url
            opts = tuple(entry.get("opts", []))
            key = (url, opts)
            if key in seen:
                return
            seen.add(key)
            cands.append(entry)

        # 0. Fresh portal HLS URL (short-lived redirect is refreshed by player).
        if c.get("mdm_stream"):
            fresh_url = fresh_mdm.get(int(c["mdm_stream"]))
            if fresh_url:
                add_candidate(make_candidate(
                    fresh_url, [],
                    {"tvg-id": c.get("tvg_id", ""), "tvg-logo": c.get("logo", "")},
                ))

        # 1. Explicit curated URLs from channels.json (checked first).
        explicit_opts = c.get("opts", {})
        slug = c.get("viasat_id")
        if slug and viasat_token:
            source_url = next((u for u in c.get("urls", []) if VIASAT_HOST in u), "")
            add_candidate(
                make_candidate(
                    viasat_stream_url(slug, viasat_token),
                    explicit_opts.get(source_url, []),
                    {"tvg-id": c.get("tvg_id", ""), "tvg-logo": c.get("logo", "")},
                )
            )
        for url in c.get("urls", []):
            # Viasat playlist.php URLs are only token sources (flaky redirect);
            # the playlist itself carries direct tokenized HLS URLs.
            if slug:
                continue
            if not is_bad_url(url):
                add_candidate(
                    make_candidate(
                        url,
                        explicit_opts.get(url, []),
                        {"tvg-id": c.get("tvg_id", ""), "tvg-logo": c.get("logo", "")},
                    )
                )

        # 2. Matching entries from the previous playlist and public sources.
        for label, entries in source_entries:
            if c.get("mdm_stream") and label != "previous playlist":
                continue
            for e in entries:
                if matches(e["title"], c):
                    add_candidate(make_candidate(e["url"], e.get("opts", []), e.get("attrs", {})))
                    if label != "previous playlist" and len(cands) >= MAX_CANDIDATES:
                        break
            if len(cands) >= MAX_CANDIDATES:
                break

        c["_candidates"] = cands[: MAX_CANDIDATES + len(c.get("urls", []))]

    def check_one(c: dict) -> tuple[dict, dict | None, str]:
        tried = 0
        last = "no candidates"
        for cand in c["_candidates"]:
            tried += 1
            ok, detail = verify_live_hls(cand["url"], cand.get("opts", []))
            last = detail
            if ok:
                return c, cand, detail
        return c, None, f"{last} ({tried} tried)"

    mdm_items = [c for c in catalog if c.get("mdm_stream")]
    other_items = [c for c in catalog if not c.get("mdm_stream")]
    results_by_title: dict[str, tuple[dict, dict | None, str]] = {}

    # Portal channels share one MAC; check them one at a time so the portal's
    # session limit does not invalidate another channel's check mid-flight.
    if mdm_items:
        log(f"[check] {len(mdm_items)} portal channels, sequential live HLS check")
        for idx, c in enumerate(mdm_items, 1):
            result = check_one(c)
            results_by_title[c["title"]] = result
            state = "OK" if result[1] else "MISS"
            log(f"[check] {idx}/{len(mdm_items)} {state} {c['title']} — {result[2]}")

    if other_items:
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            checked = list(pool.map(check_one, other_items))
        for c, result in zip(other_items, checked):
            results_by_title[c["title"]] = result
            state = "OK" if result[1] else "MISS"
            log(f"[check] {state} {c['title']} — {result[2]}")

    results = [results_by_title[c["title"]] for c in catalog]
    used_urls: set[str] = set()
    output_entries: list[dict] = []
    missing: list[str] = []

    for c, chosen, detail in results:
        if chosen and chosen["url"] in used_urls:
            # A duplicate brand slot picked the same URL; try its other candidates.
            chosen = None
            for cand in c["_candidates"]:
                if cand["url"] in used_urls:
                    continue
                ok, d = verify_live_hls(cand["url"], cand.get("opts", []))
                if ok:
                    chosen, detail = cand, d
                    break
                detail = d
        if not chosen:
            missing.append(c["title"])
            log(f"MISS {c['title']} — {detail}")
            continue
        used_urls.add(chosen["url"])
        attrs = chosen.get("attrs", {})
        tvg_id = c.get("tvg_id") or attrs.get("tvg-id", "")
        logo = c.get("logo") or attrs.get("tvg-logo", "")
        entry = {
            "title": c["title"],
            "group": c.get("group", ""),
            "tvg_id": tvg_id,
            "logo": logo,
            "url": chosen["url"],
            "opts": chosen.get("opts", []),
        }
        output_entries.append(entry)
        log(f"OK   {c['title']} — {detail} — {chosen['url'][:100]}")

    lines = ["#EXTM3U"]
    for e in output_entries:
        parts = ["-1"]
        if e["tvg_id"]:
            parts.append(f'tvg-id="{e["tvg_id"]}"')
        if e["logo"]:
            parts.append(f'tvg-logo="{e["logo"]}"')
        if e["group"]:
            parts.append(f'group-title="{e["group"]}"')
        lines.append("#EXTINF:" + " ".join(parts) + f',{e["title"]}')
        opts = list(e["opts"])
        for extra in ("http-reconnect=true", "input-repeat=65535"):
            key = extra.split("=", 1)[0].lower() + "="
            if not any(o.lower().startswith(key) for o in opts):
                opts.append(extra)
        for opt in opts:
            lines.append("#EXTVLCOPT:" + opt)
        lines.append(e["url"])
    text = "\n".join(lines) + "\n"

    OUT_PATH.write_text(text, encoding="utf-8")
    PUBLIC_DIR.mkdir(parents=True, exist_ok=True)
    (PUBLIC_DIR / OUT_PATH.name).write_text(text, encoding="utf-8")

    stamp = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    (PUBLIC_DIR / "index.html").write_text(
        f"""<!doctype html>
<html lang="ru"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Фильмы и аниме на русском — IPTV</title>
<style>body{{font-family:system-ui,sans-serif;max-width:720px;margin:40px auto;padding:0 16px;line-height:1.5}}code{{background:#eee;padding:2px 5px;border-radius:4px;word-break:break-all}}</style>
</head><body>
<h1>Фильмы и аниме на русском</h1>
<p>Стабильный автообновляемый плейлист (HLS, проверка обновления плейлиста): <a href="Filmy-i-Anime.m3u">Filmy-i-Anime.m3u</a></p>
<p>Ссылка для IPTV-плеера: <code><script>document.write(location.href.replace(/index\\.html$/, '') + 'Filmy-i-Anime.m3u')</script></code></p>
<p>Русскоязычные каналы: TV1000 (Русское, Кино, Action, Megahit, Premium), Kinohit, Kinopremiera, Дом кино, Евро Кино, Родное Кино, Наше Новое Кино, Русский Роман, Русский Иллюзион, Русский Экстрим, Русский Детектив, Русский Бестселлер, Amedia, FOX, Kinoseriya, Sarafan, 2x2, Наше Аниме, Ретро Аниме, ANTENNA Anime, КАДР Аниме, Nickelodeon, Мульт.</p>
<p>Потоки переведены на HLS: плеер сам обновляет плейлист и получает свежий токен, поэтому канал не обрывается через 1–2 минуты. Обновление каждые 2 часа.</p>
<p>Каналов в плейлисте: {len(output_entries)}. Обновлено: {stamp}.</p>
</body></html>
""",
        encoding="utf-8",
    )

    log(f"SUMMARY {len(output_entries)}/{len(catalog)} channels, missing: {', '.join(missing) or 'none'}")
    return 0 if output_entries else 1


if __name__ == "__main__":
    sys.exit(main())
