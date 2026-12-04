#!/usr/bin/env python3
"""
HasProject Watchdog & FFmpeg 9.1 GPL Orchestrator
Implements all 8 backend safety locks:
1. AES-256-GCM (PBKDF2-HMAC-SHA256 100k, v1||salt16||iv12||ct+tag) compatible with Native Android
2. ffprobe codec/resolution check with independent Video Copy vs Audio Copy
3. Even-dimension rounding (trunc(W/2)*2) on canvas & overlays
4. -reconnect* strictly on HTTP/HTTPS URLs only (never local files)
5. Live + VOD mixing safety (PTS-STARTPTS, eof_action=repeat, amix normalize=0 + alimiter, anullsrc)
6. Multi-stream tee muxer (+global_header, [f=flv:onfail=ignore], URL escaping)
7. Atomic .txt cloud overlay updates + textfile= for all texts + safe 404 image omission
8. Watchdog Fast Restart (ETag Gist polling, pre-swap probe, freeze detect 30s, SIGTERM->SIGKILL, Log Sanitizer)
"""

import os
import re
import sys
import time
import json
import math
import base64
import signal
import shutil
import hashlib
import threading
import subprocess
from datetime import datetime, timezone
from pathlib import Path

try:
    import requests
except ImportError:
    requests = None

try:
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
except ImportError:
    AESGCM = None

WORK_DIR = Path("/tmp/hasproject")
FONT_CANDIDATES = [
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
]
MAX_JOB_SECONDS = 21000  # 5h 50m (safe margin before 6h GitHub limit)
FREEZE_THRESHOLD_SEC = 35
GIST_POLL_SEC = 12

SENSITIVE_STRINGS = set()
RTMP_REGEX = re.compile(r"rtmps?://[^\s'\"|\]]+", re.IGNORECASE)


def now_iso():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def register_secret(val):
    if not val:
        return
    s = str(val).strip()
    if len(s) >= 4:
        SENSITIVE_STRINGS.add(s)
        print(f"::add-mask::{s}", flush=True)


def sanitize_log(text):
    if not text:
        return ""
    out = RTMP_REGEX.sub("[RTMP-REDACTED]", str(text))
    for s in sorted(SENSITIVE_STRINGS, key=len, reverse=True):
        if s in out:
            out = out.replace(s, "[REDACTED]")
    return out


def log(msg):
    print(f"[{datetime.now(timezone.utc).strftime('%H:%M:%S')}] {sanitize_log(msg)}", flush=True)


def even_int(v, minimum=2):
    n = int(round(float(v)))
    n = max(minimum, n)
    return n - (n % 2)


def find_font():
    for fp in FONT_CANDIDATES:
        if os.path.exists(fp):
            return fp
    return FONT_CANDIDATES[0]


# ==============================================================================
# AES-256-GCM DECRYPTION (Matches Java HasNativeBridge byte-for-byte)
# Format: base64( 0x01 || salt(16) || iv(12) || ciphertext+tag(16) )
# ==============================================================================
def decrypt_aes_gcm(b64_payload, secret):
    if AESGCM is None:
        raise RuntimeError("cryptography library not installed")
    raw = base64.b64decode(b64_payload.strip())
    if len(raw) < 1 + 16 + 12 + 16:
        raise ValueError("Payload terlalu pendek atau rusak")
    version = raw[0]
    if version != 1:
        raise ValueError(f"Versi enkripsi tidak didukung: {version}")
    salt = raw[1:17]
    iv = raw[17:29]
    ct_and_tag = raw[29:]
    key = hashlib.pbkdf2_hmac("sha256", secret.encode("utf-8"), salt, 100000, dklen=32)
    aesgcm = AESGCM(key)
    plain = aesgcm.decrypt(iv, ct_and_tag, None)
    return json.loads(plain.decode("utf-8"))


def encrypt_aes_gcm(obj, secret):
    if AESGCM is None:
        raise RuntimeError("cryptography library not installed")
    salt = os.urandom(16)
    iv = os.urandom(12)
    key = hashlib.pbkdf2_hmac("sha256", secret.encode("utf-8"), salt, 100000, dklen=32)
    aesgcm = AESGCM(key)
    ct_and_tag = aesgcm.encrypt(iv, json.dumps(obj, separators=(",", ":")).encode("utf-8"), None)
    return base64.b64encode(b"\x01" + salt + iv + ct_and_tag).decode("ascii")


# ==============================================================================
# GIST CONTROL PLANE (ETag polling = 0 rate limit on 304)
# ==============================================================================
class GistClient:
    def __init__(self, gist_id, token, secret):
        self.gist_id = gist_id.strip()
        self.token = (token or "").strip()
        self.secret = secret
        self.etag = None
        self.last_payload_raw = None
        if self.token:
            register_secret(self.token)

    def _headers(self, use_etag=False):
        h = {
            "Accept": "application/vnd.github+json",
            "User-Agent": "HasProject-Watchdog/1.0",
        }
        if self.token:
            h["Authorization"] = f"Bearer {self.token}"
        if use_etag and self.etag:
            h["If-None-Match"] = self.etag
        return h

    def fetch_config(self, use_etag=False):
        """Returns (changed: bool, config_dict or None)"""
        url = f"https://api.github.com/gists/{self.gist_id}"
        r = requests.get(url, headers=self._headers(use_etag=use_etag), timeout=20)
        if r.status_code == 304:
            return False, None
        if r.status_code != 200:
            raise RuntimeError(f"Gagal membaca Gist (HTTP {r.status_code})")
        if "ETag" in r.headers:
            self.etag = r.headers["ETag"]
        files = r.json().get("files", {})
        pf = files.get("payload.enc")
        if not pf:
            raise RuntimeError("File payload.enc tidak ditemukan di Gist")
        enc_content = pf.get("content", "")
        if pf.get("truncated") and pf.get("raw_url"):
            rr = requests.get(pf["raw_url"], timeout=20)
            enc_content = rr.text
        if use_etag and enc_content == self.last_payload_raw:
            return False, None
        cfg = decrypt_aes_gcm(enc_content, self.secret)
        self.last_payload_raw = enc_content
        # Register sensitive fields immediately
        for t in cfg.get("targets", []):
            register_secret(t.get("key", ""))
            register_secret(t.get("url", ""))
        for v in cfg.get("videos", []):
            hdr = v.get("headers") or {}
            register_secret(hdr.get("cookie", ""))
        return True, cfg

    def push_status(self, status_obj):
        """Overwrites compact <2KB status.json on Gist (skipped gracefully if no GIST_TOKEN)"""
        if not self.token:
            return
        try:
            url = f"https://api.github.com/gists/{self.gist_id}"
            body = {
                "files": {
                    "status.json": {
                        "content": json.dumps(status_obj, ensure_ascii=False, indent=2)[:1950]
                    }
                }
            }
            requests.patch(url, headers=self._headers(use_etag=False), json=body, timeout=15)
        except Exception:
            pass


# ==============================================================================
# MEDIA RESOLVER (Direct, Cloud, HLS, DASH, yt-dlp) & FFPROBE
# ==============================================================================
DIRECT_EXTS = (".mp4", ".mkv", ".mov", ".webm", ".flv", ".ts", ".m3u8", ".mpd", ".mp3", ".aac", ".m4a", ".ogg", ".wav", ".opus")


def normalize_cloud_url(url):
    url = (url or "").strip()
    if not url:
        return ""
    # GitHub blob -> raw
    m = re.match(r"^https?://github\.com/([^/]+)/([^/]+)/blob/(.+)$", url)
    if m:
        return f"https://raw.githubusercontent.com/{m.group(1)}/{m.group(2)}/{m.group(3)}"
    # Google Drive file/d/ID
    m = re.search(r"drive\.google\.com/file/d/([a-zA-Z0-9_-]+)", url)
    if m:
        return f"https://drive.google.com/uc?export=download&id={m.group(1)}"
    # Dropbox dl=0 -> dl=1
    if "dropbox.com" in url and "dl=0" in url:
        return url.replace("dl=0", "dl=1")
    return url


_FFMPEG_CAPS_CACHE = None


def probe_ffmpeg_caps():
    """Detect supported HLS demuxer & FIFO muxer flags on the installed FFmpeg build."""
    global _FFMPEG_CAPS_CACHE
    if _FFMPEG_CAPS_CACHE is not None:
        return _FFMPEG_CAPS_CACHE
    caps = {"hls_persistent": False, "hls_multiple": False, "hls_live_start": False, "hls_max_reload": False, "fifo_muxer": False}
    try:
        r = subprocess.run(["ffmpeg", "-hide_banner", "-h", "demuxer=hls"], capture_output=True, text=True, timeout=10)
        out = (r.stdout or "") + (r.stderr or "")
        caps["hls_persistent"] = "http_persistent" in out
        caps["hls_multiple"] = "http_multiple" in out
        caps["hls_live_start"] = "live_start_index" in out
        caps["hls_max_reload"] = "max_reload" in out
    except Exception:
        pass
    try:
        r2 = subprocess.run(["ffmpeg", "-hide_banner", "-h", "muxer=fifo"], capture_output=True, text=True, timeout=10)
        out2 = (r2.stdout or "") + (r2.stderr or "")
        caps["fifo_muxer"] = "fifo_format" in out2 and "drop_pkts_on_overflow" in out2
    except Exception:
        pass
    _FFMPEG_CAPS_CACHE = caps
    return caps


def is_hls_url(path):
    low = str(path or "").lower()
    clean = low.split("?")[0]
    return clean.endswith(".m3u8") or ".m3u8" in low or "hls_playlist" in low or "hls_chunklist" in low


def is_http_url(path):
    return str(path).lower().startswith(("http://", "https://"))


def build_header_string(headers_dict):
    if not headers_dict:
        return ""
    lines = []
    if headers_dict.get("referer"):
        lines.append(f"Referer: {headers_dict['referer']}")
    if headers_dict.get("userAgent"):
        lines.append(f"User-Agent: {headers_dict['userAgent']}")
    if headers_dict.get("cookie"):
        lines.append(f"Cookie: {headers_dict['cookie']}")
    return "\r\n".join(lines) + ("\r\n" if lines else "")


def detect_live_from_manifest(url, headers_dict=None):
    low = url.lower().split("?")[0]
    req_headers = {"User-Agent": (headers_dict or {}).get("userAgent") or "Mozilla/5.0"}
    if (headers_dict or {}).get("referer"):
        req_headers["Referer"] = headers_dict["referer"]
    if (headers_dict or {}).get("cookie"):
        req_headers["Cookie"] = headers_dict["cookie"]
    try:
        if low.endswith(".m3u8"):
            r = requests.get(url, headers=req_headers, timeout=12)
            txt = r.text
            if "#EXT-X-STREAM-INF" in txt:
                # Master playlist; peek first variant if relative/absolute
                for line in txt.splitlines():
                    line = line.strip()
                    if line and not line.startswith("#"):
                        sub = line if line.startswith("http") else requests.compat.urljoin(url, line)
                        r2 = requests.get(sub, headers=req_headers, timeout=12)
                        return "#EXT-X-ENDLIST" not in r2.text
            return "#EXT-X-ENDLIST" not in txt
        if low.endswith(".mpd"):
            r = requests.get(url, headers=req_headers, timeout=12)
            return 'type="dynamic"' in r.text.lower()
    except Exception:
        pass
    return False


def needs_ytdlp(url):
    low = url.lower().split("?")[0]
    if low.endswith(DIRECT_EXTS):
        return False
    if any(k in low for k in ("drive.google.com", "raw.githubusercontent.com", "dropbox.com", "dl.dropboxusercontent.com")):
        return False
    return is_http_url(url)


def resolve_media_url(url, mode="auto", headers_dict=None, is_audio_only=False, preferred_height=0, source_url=""):
    """
    Returns dict: {url, auto_audio_url, is_live, headers}
    Supports exact quality selection (preferred_height) & anti-IP-lock resolution via source_url.
    """
    url = normalize_cloud_url(url)
    # If URL is IP-locked googlevideo.com and we have original YouTube page URL, resolve fresh from runner IP
    if source_url and "googlevideo.com" in url.lower():
        url = normalize_cloud_url(source_url)
    hdr = dict(headers_dict or {})
    auto_audio = ""
    detected_live = False

    if needs_ytdlp(url) and shutil.which("yt-dlp"):
        cmd = ["yt-dlp", "--no-playlist", "--no-warnings", "--print", "is_live", "-g"]
        if shutil.which("node"):
            cmd += ["--js-runtimes", "node"]
        ph = int(preferred_height or 0)
        if is_audio_only or ph == -1:
            cmd += ["-f", "bestaudio[ext=m4a]/bestaudio/best"]
        elif ph > 0:
            cmd += ["-f", f"bestvideo[height<={ph}][ext=mp4]+bestaudio[ext=m4a]/bestvideo[height<={ph}]+bestaudio/best[height<={ph}]/best"]
        else:
            cmd += ["-f", "bestvideo[ext=mp4]+bestaudio[ext=m4a]/bestvideo+bestaudio/best[ext=mp4]/best"]
        if hdr.get("referer"):
            cmd += ["--add-header", f"Referer:{hdr['referer']}"]
        if hdr.get("userAgent"):
            cmd += ["--user-agent", hdr["userAgent"]]
        if hdr.get("cookie"):
            cmd += ["--add-header", f"Cookie:{hdr['cookie']}"]
        cmd.append(url)
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=35)
            if proc.returncode == 0:
                lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
                if lines:
                    first = lines[0].lower()
                    if first in ("true", "false", "none", "na"):
                        detected_live = (first == "true")
                        urls = lines[1:]
                    else:
                        urls = lines
                    if len(urls) >= 1 and urls[0].startswith("http"):
                        url = urls[0]
                    if len(urls) >= 2 and urls[1].startswith("http") and not is_audio_only:
                        auto_audio = urls[1]
        except Exception as e:
            log(f"Info yt-dlp fallback ke URL langsung: {e}")

    if mode == "live":
        is_live = True
    elif mode == "vod":
        is_live = False
    else:
        is_live = detected_live or detect_live_from_manifest(url, hdr)

    return {
        "url": url,
        "auto_audio_url": auto_audio,
        "is_live": is_live,
        "headers": hdr,
    }


def ffprobe_media(url, headers_dict=None, timeout=20):
    cmd = ["ffprobe", "-v", "error", "-print_format", "json", "-show_streams", "-show_format"]
    if is_http_url(url):
        hstr = build_header_string(headers_dict)
        if hstr:
            cmd += ["-headers", hstr]
        cmd += ["-rw_timeout", "12000000"]
    cmd.append(url)
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        if p.returncode != 0:
            return None
        data = json.loads(p.stdout)
        v_stream = next((s for s in data.get("streams", []) if s.get("codec_type") == "video"), None)
        a_stream = next((s for s in data.get("streams", []) if s.get("codec_type") == "audio"), None)
        fps = 30.0
        if v_stream:
            rfr = v_stream.get("avg_frame_rate") or v_stream.get("r_frame_rate") or "30/1"
            try:
                num, den = rfr.split("/")
                if float(den) > 0:
                    val = float(num) / float(den)
                    if 5.0 <= val <= 120.0:
                        fps = round(val, 2)
            except Exception:
                pass
        return {
            "has_video": v_stream is not None,
            "has_audio": a_stream is not None,
            "vcodec": (v_stream or {}).get("codec_name", ""),
            "acodec": (a_stream or {}).get("codec_name", ""),
            "width": int((v_stream or {}).get("width") or 1280),
            "height": int((v_stream or {}).get("height") or 720),
            "fps": fps,
            "bitrate": int((data.get("format") or {}).get("bit_rate") or 0),
        }
    except Exception:
        return None


def download_asset(url, dest_path, headers_dict=None, timeout=20):
    url = normalize_cloud_url(url)
    if not url:
        return False
    req_h = {"User-Agent": (headers_dict or {}).get("userAgent") or "Mozilla/5.0"}
    if (headers_dict or {}).get("referer"):
        req_h["Referer"] = headers_dict["referer"]
    if (headers_dict or {}).get("cookie"):
        req_h["Cookie"] = headers_dict["cookie"]
    try:
        with requests.get(url, headers=req_h, stream=True, timeout=timeout) as r:
            if r.status_code != 200:
                return False
            tmp = str(dest_path) + ".tmp"
            with open(tmp, "wb") as f:
                for chunk in r.iter_content(chunk_size=65536):
                    if chunk:
                        f.write(chunk)
            if os.path.getsize(tmp) == 0:
                os.remove(tmp)
                return False
            os.replace(tmp, dest_path)
            return True
    except Exception:
        return False


def atomic_write_text(dest_path, content):
    tmp = str(dest_path) + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(content)
    os.replace(tmp, dest_path)


# ==============================================================================
# CLOUD TEXT SYNC THREAD (Atomic write every 10s)
# ==============================================================================
class CloudTextSyncer:
    def __init__(self):
        self.items = []  # list of (url, path)
        self.stop_event = threading.Event()
        self.thread = None

    def register(self, url, path):
        self.items.append((normalize_cloud_url(url), path))

    def sync_once(self):
        for url, path in self.items:
            try:
                r = requests.get(url, timeout=10, headers={"Cache-Control": "no-cache"})
                if r.status_code == 200:
                    atomic_write_text(path, r.text.strip())
                elif not os.path.exists(path):
                    atomic_write_text(path, "")
            except Exception:
                if not os.path.exists(path):
                    atomic_write_text(path, "")

    def start(self):
        if not self.items:
            return
        self.sync_once()
        self.stop_event.clear()
        self.thread = threading.Thread(target=self._loop, daemon=True)
        self.thread.start()

    def _loop(self):
        while not self.stop_event.wait(10):
            self.sync_once()

    def stop(self):
        self.stop_event.set()
        if self.thread and self.thread.is_alive():
            self.thread.join(timeout=2)


# ==============================================================================
# TEE MUXER URL ESCAPING & RTMP BUILDER
# ==============================================================================
def build_rtmp_url(target):
    base = (target.get("url") or "").strip().rstrip("/")
    key = (target.get("key") or "").strip().lstrip("/")
    if not base:
        return ""
    if not key:
        return base
    return f"{base}/{key}"


def escape_tee_url(url):
    # Escape characters special to FFmpeg tee muxer option parser
    out = url.replace("\\", "\\\\")
    for ch in (":", "|", "[", "]", "'"):
        out = out.replace(ch, "\\" + ch)
    return out


# ==============================================================================
# FFMPEG COMMAND BUILDER
# ==============================================================================
def compute_canvas_size(cfg, primary_probe):
    canvas = cfg.get("canvas") or {}
    quality = cfg.get("quality") or {}
    ratio = canvas.get("ratio", "source")
    res_pref = quality.get("resolution", "source")

    src_w = primary_probe["width"] if primary_probe else 1280
    src_h = primary_probe["height"] if primary_probe else 720
    src_ar = src_w / max(1, src_h)

    target_ar = src_ar
    if ratio == "16:9":
        target_ar = 16 / 9
    elif ratio == "9:16":
        target_ar = 9 / 16
    elif ratio == "1:1":
        target_ar = 1.0
    elif ratio == "4:5":
        target_ar = 4 / 5
    elif ratio == "4:3":
        target_ar = 4 / 3
    elif ratio == "custom":
        cw = float(canvas.get("customW") or 16)
        ch = float(canvas.get("customH") or 9)
        target_ar = max(0.2, min(5.0, cw / max(1.0, ch)))

    if res_pref == "source":
        if ratio == "source":
            w, h = src_w, src_h
        else:
            # Keep similar pixel height/long edge as source
            base_short = min(src_w, src_h)
            if target_ar >= 1.0:
                h = base_short
                w = h * target_ar
            else:
                w = base_short
                h = w / target_ar
    else:
        preset_short = {"360p": 360, "480p": 480, "720p": 720, "1080p": 1080}.get(res_pref, 720)
        if target_ar >= 1.0:
            h = preset_short
            w = h * target_ar
        else:
            w = preset_short
            h = w / target_ar

    return even_int(w), even_int(h)


def add_input_flags(cmd, path_or_url, is_live, loop_vod, headers_dict, reconnect_enabled, dry_run=False):
    http = is_http_url(path_or_url)
    hls = http and is_hls_url(path_or_url)
    caps = {"hls_persistent": True, "hls_multiple": True, "hls_live_start": True, "hls_max_reload": True, "fifo_muxer": True} if dry_run else probe_ffmpeg_caps()

    cmd += ["-fflags", "+genpts+discardcorrupt"]
    if is_live:
        cmd += ["-analyzeduration", "3000000", "-probesize", "3000000"]

    if http:
        hstr = build_header_string(headers_dict)
        if hstr:
            cmd += ["-headers", hstr]
        if hls:
            if caps["hls_persistent"]:
                cmd += ["-http_persistent", "1"]
            if caps["hls_multiple"]:
                cmd += ["-http_multiple", "1"]
            if is_live and caps["hls_live_start"]:
                cmd += ["-live_start_index", "-1"]
            if is_live and caps["hls_max_reload"]:
                cmd += ["-max_reload", "10"]
        if reconnect_enabled:
            cmd += [
                "-reconnect", "1",
                "-reconnect_streamed", "1",
                "-reconnect_delay_max", "5",
                "-rw_timeout", "15000000",
            ]
    if not is_live:
        cmd += ["-re"]
        if loop_vod:
            cmd += ["-stream_loop", "-1"]
    cmd += ["-i", path_or_url]


def build_audio_filter_chain(in_label, out_label, mixer):
    m = mixer or {}
    vol = max(0.0, min(2.0, float(m.get("volume", 100)) / 100.0))
    delay_ms = int(m.get("delayMs") or 0)
    normalize = bool(m.get("normalize", False))
    fade_in = float(m.get("fadeIn") or 0)
    fade_out = float(m.get("fadeOut") or 0)

    parts = ["asetpts=PTS-STARTPTS", "aresample=async=1:first_pts=0", "aformat=sample_rates=44100:channel_layouts=stereo"]
    if abs(vol - 1.0) > 0.005:
        parts.append(f"volume={vol:.3f}")
    if delay_ms > 0:
        parts.append(f"adelay={delay_ms}|{delay_ms}")
    if normalize:
        parts.append("dynaudnorm=f=150:g=15")
    if fade_in > 0:
        parts.append(f"afade=t=in:st=0:d={fade_in:.2f}")
    if fade_out > 0:
        parts.append(f"afade=t=out:st=0:d={fade_out:.2f}")
    return f"[{in_label}]{','.join(parts)}[{out_label}]"


def build_color_filters(vis):
    if not vis or not vis.get("enabled"):
        return []
    flts = []
    br = max(-1.0, min(1.0, float(vis.get("brightness", 0)) / 100.0))
    ct = max(0.1, min(3.0, float(vis.get("contrast", 100)) / 100.0))
    sa = max(0.0, min(3.0, float(vis.get("saturation", 100)) / 100.0))
    gm = max(0.1, min(3.0, float(vis.get("gamma", 100)) / 100.0))
    if any([abs(br) > 0.005, abs(ct - 1.0) > 0.005, abs(sa - 1.0) > 0.005, abs(gm - 1.0) > 0.005]):
        flts.append(f"eq=brightness={br:.3f}:contrast={ct:.3f}:saturation={sa:.3f}:gamma={gm:.3f}")
    hue = float(vis.get("hue", 0))
    if abs(hue) > 0.5:
        flts.append(f"hue=h={hue:.1f}")
    blur = float(vis.get("blur", 0))
    if blur > 0.1:
        flts.append(f"gblur=sigma={min(20.0, blur):.2f}")
    op = max(0.0, min(1.0, float(vis.get("opacity", 100)) / 100.0))
    if op < 0.995:
        flts.append(f"format=rgba,colorchannelmixer=aa={op:.3f}")
    return flts


def prepare_and_build_ffmpeg(cfg, text_syncer, progress_path, dry_run=False):
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    videos_cfg = [v for v in (cfg.get("videos") or []) if (v.get("url") or "").strip()]
    if not videos_cfg:
        raise RuntimeError("Link Video Utama kosong!")

    targets_raw = [build_rtmp_url(t) for t in (cfg.get("targets") or [])]
    targets = [u for u in targets_raw if u]
    if not targets:
        raise RuntimeError("Belum ada tujuan RTMP / Stream Key yang valid!")

    wd_cfg = cfg.get("watchdog") or {}
    reconnect_enabled = bool(wd_cfg.get("reconnect", True))
    quality = cfg.get("quality") or {}
    canvas = cfg.get("canvas") or {}
    bg_mode = canvas.get("bgMode", "direct")

    # 1. Resolve & probe primary video
    v0 = videos_cfg[0]
    res0 = {"url": v0["url"], "auto_audio_url": "", "is_live": v0.get("mode") == "live", "headers": v0.get("headers") or {}} if dry_run else resolve_media_url(v0["url"], v0.get("mode", "auto"), v0.get("headers"), preferred_height=v0.get("preferredHeight", 0), source_url=v0.get("sourceUrl", ""))
    probe0 = {"has_video": True, "has_audio": True, "vcodec": "h264", "acodec": "aac", "width": 1280, "height": 720, "fps": 30.0, "bitrate": 3000000} if dry_run else ffprobe_media(res0["url"], res0["headers"])
    if not probe0 or not probe0["has_video"]:
        raise RuntimeError("Video Utama gagal dibaca / tidak memiliki aliran video valid.")

    out_w, out_h = compute_canvas_size(cfg, probe0)
    fps_pref = quality.get("fps", "source")
    out_fps = probe0["fps"] if fps_pref == "source" else float(fps_pref)

    # 2. Validate secondary videos
    resolved_videos = [(v0, res0, probe0)]
    for idx, v in enumerate(videos_cfg[1:], start=1):
        rv = {"url": v["url"], "auto_audio_url": "", "is_live": v.get("mode") == "live", "headers": v.get("headers") or {}} if dry_run else resolve_media_url(v["url"], v.get("mode", "auto"), v.get("headers"), preferred_height=v.get("preferredHeight", 0), source_url=v.get("sourceUrl", ""))
        pv = probe0 if dry_run else ffprobe_media(rv["url"], rv["headers"], timeout=15)
        if pv and pv["has_video"]:
            resolved_videos.append((v, rv, pv))
        else:
            log(f"Peringatan: Video {idx + 1} gagal diakses — layer dilewati, siaran tetap jalan.")

    # 3. Download & verify images (skip 404/broken cleanly -> zero black box)
    valid_images = []
    for idx, img in enumerate(cfg.get("images") or []):
        url = (img.get("url") or "").strip()
        if not url:
            continue
        dest = WORK_DIR / f"img_{idx}"
        if dry_run:
            valid_images.append((img, str(dest)))
        elif download_asset(url, dest, img.get("headers")) and ffprobe_media(str(dest), timeout=10):
            valid_images.append((img, str(dest)))
        else:
            log(f"Peringatan: Gambar {idx + 1} tidak ditemukan/rusak (404) — dilewati bersih transparan.")

    # 4. Prepare text files (ALL texts use textfile= for safety)
    valid_texts = []
    font_file = find_font()
    for idx, txt in enumerate(cfg.get("texts") or []):
        src_type = txt.get("sourceType", "static")
        tpath = WORK_DIR / f"text_{idx}.txt"
        if src_type == "cloud":
            curl = (txt.get("url") or "").strip()
            if not curl:
                continue
            atomic_write_text(tpath, "")
            text_syncer.register(curl, str(tpath))
            valid_texts.append((txt, str(tpath)))
        else:
            content = txt.get("content", "")
            if not content:
                continue
            atomic_write_text(tpath, content)
            valid_texts.append((txt, str(tpath)))

    # 5. Resolve standalone BG audios (skip broken cleanly)
    valid_bg_audios = []
    for idx, au in enumerate(cfg.get("audios") or []):
        url = (au.get("url") or "").strip()
        if not url:
            continue
        ra = {"url": url, "is_live": au.get("mode") == "live", "headers": au.get("headers") or {}} if dry_run else resolve_media_url(url, au.get("mode", "auto"), au.get("headers"), is_audio_only=True)
        pa = {"has_audio": True} if dry_run else ffprobe_media(ra["url"], ra["headers"], timeout=15)
        if pa and pa["has_audio"]:
            valid_bg_audios.append((au, ra))
        else:
            log(f"Peringatan: Audio BG {idx + 1} gagal diakses — dilewati, siaran tetap jalan.")

    # 6. Separate audio links per video (manual or yt-dlp split DASH)
    video_sep_audios = {}
    for idx, (v, rv, pv) in enumerate(resolved_videos):
        man_audio = (v.get("audioUrl") or "").strip()
        cand_audio = normalize_cloud_url(man_audio) if man_audio else rv.get("auto_audio_url", "")
        if cand_audio:
            pa = {"has_audio": True} if dry_run else ffprobe_media(cand_audio, rv["headers"], timeout=15)
            if pa and pa["has_audio"]:
                video_sep_audios[idx] = cand_audio
            else:
                log(f"Peringatan: Link audio terpisah pada Video {idx + 1} gagal dibaca — fallback audio bawaan.")

    # 7. Independent Video Copy & Audio Copy checks
    v0_rect = v0.get("rect") or {"x": 0, "y": 0, "w": 100, "h": 100}
    v0_full = (abs(float(v0_rect.get("x", 0))) < 0.5 and abs(float(v0_rect.get("y", 0))) < 0.5 and abs(float(v0_rect.get("w", 100)) - 100) < 0.5 and abs(float(v0_rect.get("h", 100)) - 100) < 0.5)
    v0_color_on = bool((v0.get("visual") or {}).get("enabled", False))
    can_video_copy = (
        bg_mode == "direct"
        and len(resolved_videos) == 1
        and len(valid_images) == 0
        and len(valid_texts) == 0
        and v0_full
        and not v0_color_on
        and canvas.get("ratio", "source") == "source"
        and quality.get("resolution", "source") == "source"
        and quality.get("fps", "source") == "source"
        and quality.get("bitrate", "source") == "source"
        and probe0["vcodec"] == "h264"
    )

    v0_mix = v0.get("audio") or {}
    v0_mix_clean = (
        not v0_mix.get("mute", False)
        and abs(float(v0_mix.get("volume", 100)) - 100.0) < 0.5
        and int(v0_mix.get("delayMs") or 0) == 0
        and not v0_mix.get("normalize", False)
        and float(v0_mix.get("fadeIn") or 0) == 0
        and float(v0_mix.get("fadeOut") or 0) == 0
    )
    can_audio_copy = (
        len(resolved_videos) == 1
        and len(valid_bg_audios) == 0
        and 0 not in video_sep_audios
        and probe0["has_audio"]
        and probe0["acodec"] == "aac"
        and v0_mix_clean
        and quality.get("audioBitrate", "source") == "source"
    )

    # 8. Assemble FFmpeg command
    cmd = ["ffmpeg", "-hide_banner", "-loglevel", "warning", "-nostats", "-progress", str(progress_path)]
    input_idx = 0
    vid_in_map = {}
    sep_aud_in_map = {}
    img_in_map = {}
    bg_aud_in_map = {}

    for idx, (v, rv, pv) in enumerate(resolved_videos):
        add_input_flags(cmd, rv["url"], rv["is_live"], bool(v.get("loop", True)), rv["headers"], reconnect_enabled, dry_run=dry_run)
        vid_in_map[idx] = input_idx
        input_idx += 1

        if idx in video_sep_audios:
            add_input_flags(cmd, video_sep_audios[idx], rv["is_live"], bool(v.get("loop", True)), rv["headers"], reconnect_enabled, dry_run=dry_run)
            sep_aud_in_map[idx] = input_idx
            input_idx += 1

    for idx, (img, ipath) in enumerate(valid_images):
        cmd += ["-i", ipath]
        img_in_map[idx] = input_idx
        input_idx += 1

    for idx, (au, ra) in enumerate(valid_bg_audios):
        add_input_flags(cmd, ra["url"], ra["is_live"], bool(au.get("loop", True)), ra["headers"], reconnect_enabled, dry_run=dry_run)
        bg_aud_in_map[idx] = input_idx
        input_idx += 1

    # Check if we need silent audio fallback
    active_audio_sources = []
    for idx, (v, rv, pv) in enumerate(resolved_videos):
        m = v.get("audio") or {}
        if m.get("mute", False):
            continue
        if idx in sep_aud_in_map:
            active_audio_sources.append((f"{sep_aud_in_map[idx]}:a:0", m))
        elif pv["has_audio"]:
            active_audio_sources.append((f"{vid_in_map[idx]}:a:0", m))

    for idx, (au, ra) in enumerate(valid_bg_audios):
        m = au.get("audio") or au
        if m.get("mute", False):
            continue
        active_audio_sources.append((f"{bg_aud_in_map[idx]}:a:0", m))

    anull_idx = None
    if len(active_audio_sources) == 0:
        cmd += ["-f", "lavfi", "-i", "anullsrc=channel_layout=stereo:sample_rate=44100"]
        anull_idx = input_idx
        input_idx += 1
        can_audio_copy = False

    # Build filter_complex if needed
    fc = []
    video_map = f"{vid_in_map[0]}:v:0"
    audio_map = f"{vid_in_map[0]}:a:0" if anull_idx is None else f"{anull_idx}:a:0"

    if not can_video_copy:
        # Build base canvas
        if bg_mode == "black":
            fc.append(f"color=c=black:s={out_w}x{out_h}:r={out_fps:.2f}[base0]")
            cur_v = "base0"
            start_overlay_idx = 0
        else:
            # Direct Video Utama as base (scaled to canvas or positioned on black if moved/resized)
            if v0_full:
                v0_flts = ["setpts=PTS-STARTPTS", f"scale={out_w}:{out_h}:force_original_aspect_ratio=decrease", f"pad={out_w}:{out_h}:(ow-iw)/2:(oh-ih)/2:black", "setsar=1"]
                v0_flts += build_color_filters(v0.get("visual"))
                fc.append(f"[{vid_in_map[0]}:v:0]{','.join(v0_flts)}[base0]")
                cur_v = "base0"
                start_overlay_idx = 1
            else:
                fc.append(f"color=c=black:s={out_w}x{out_h}:r={out_fps:.2f}[base0]")
                cur_v = "base0"
                start_overlay_idx = 0

        # Collect visual overlay layers sorted by zIndex
        layers = []
        for idx in range(start_overlay_idx, len(resolved_videos)):
            v, rv, pv = resolved_videos[idx]
            layers.append((int(v.get("zIndex", 10 + idx)), "video", idx, v))
        for idx, (img, ipath) in enumerate(valid_images):
            layers.append((int(img.get("zIndex", 30 + idx)), "image", idx, img))
        layers.sort(key=lambda x: x[0])

        step = 1
        for _, kind, idx, item in layers:
            rect = item.get("rect") or {"x": 0, "y": 0, "w": 100, "h": 100}
            lx = int(round(out_w * float(rect.get("x", 0)) / 100.0))
            ly = int(round(out_h * float(rect.get("y", 0)) / 100.0))
            lw = even_int(out_w * max(2.0, float(rect.get("w", 30))) / 100.0)
            lh = even_int(out_h * max(2.0, float(rect.get("h", 30))) / 100.0)

            if kind == "video":
                flts = ["setpts=PTS-STARTPTS", f"scale={lw}:{lh}", "setsar=1"]
                flts += build_color_filters(item.get("visual"))
                fc.append(f"[{vid_in_map[idx]}:v:0]{','.join(flts)}[lv{step}]")
                fc.append(f"[{cur_v}][lv{step}]overlay=x={lx}:y={ly}:eof_action=repeat:shortest=0[v{step}]")
            else:
                flts = [f"scale={lw}:{lh}", "format=rgba"]
                op = max(0.0, min(1.0, float(item.get("opacity", 100)) / 100.0))
                if op < 0.995:
                    flts.append(f"colorchannelmixer=aa={op:.3f}")
                fc.append(f"[{img_in_map[idx]}:v]{','.join(flts)}[li{step}]")
                fc.append(f"[{cur_v}][li{step}]overlay=x={lx}:y={ly}:shortest=0[v{step}]")
            cur_v = f"v{step}"
            step += 1

        # Apply texts (all via textfile= + reload=1)
        for idx, (txt, tpath) in enumerate(valid_texts):
            rect = txt.get("rect") or {"x": 5, "y": 82, "w": 90, "h": 12}
            tx = int(round(out_w * float(rect.get("x", 5)) / 100.0))
            ty = int(round(out_h * float(rect.get("y", 82)) / 100.0))
            fsize = max(12, int(round(float(txt.get("fontSize", 32)) * (out_h / 720.0))))
            color = (txt.get("color") or "#ffffff").strip()
            running = bool(txt.get("running", False))
            speed = max(20, int(txt.get("speed", 90)))
            x_expr = f"w-mod(t*{speed}\\,w+tw)" if running else str(tx)
            box_part = ""
            if txt.get("box", False):
                bcol = (txt.get("boxColor") or "black@0.55").strip()
                box_part = f":box=1:boxcolor={bcol}:boxborderw=8"
            esc_path = tpath.replace("\\", "/").replace(":", "\\:")
            esc_font = font_file.replace("\\", "/").replace(":", "\\:")
            fc.append(
                f"[{cur_v}]drawtext=fontfile={esc_font}:textfile={esc_path}:reload=1"
                f":fontsize={fsize}:fontcolor={color}:x={x_expr}:y={ty}"
                f":shadowcolor=black@0.7:shadowx=2:shadowy=2{box_part}[v{step}]"
            )
            cur_v = f"v{step}"
            step += 1

        # Final yuv420p normalization
        fc.append(f"[{cur_v}]format=yuv420p[vout]")
        video_map = "[vout]"

    if not can_audio_copy:
        if anull_idx is not None:
            audio_map = f"{anull_idx}:a:0"
        elif len(active_audio_sources) == 1:
            src_ref, mix_cfg = active_audio_sources[0]
            fc.append(build_audio_filter_chain(src_ref, "aout", mix_cfg))
            audio_map = "[aout]"
        else:
            mix_inputs = []
            for i, (src_ref, mix_cfg) in enumerate(active_audio_sources):
                lbl = f"am{i}"
                fc.append(build_audio_filter_chain(src_ref, lbl, mix_cfg))
                mix_inputs.append(f"[{lbl}]")
            fc.append(f"{''.join(mix_inputs)}amix=inputs={len(mix_inputs)}:duration=first:dropout_transition=2:normalize=0,alimiter=limit=0.95[aout]")
            audio_map = "[aout]"

    if fc:
        cmd += ["-filter_complex", ";".join(fc)]

    cmd += ["-map", video_map, "-map", audio_map]

    # Encoding parameters
    if can_video_copy:
        cmd += ["-c:v", "copy"]
    else:
        preset = quality.get("preset", "veryfast")
        if preset not in ("ultrafast", "superfast", "veryfast", "faster", "fast", "medium"):
            preset = "veryfast"
        br_pref = quality.get("bitrate", "source")
        if br_pref == "source":
            k = max(1200, min(8000, int(probe0["bitrate"] / 1000))) if probe0["bitrate"] > 0 else (4500 if out_h >= 1080 else 2800)
            vbr = f"{k}k"
            buf = f"{k * 2}k"
        else:
            k = int(str(br_pref).lower().replace("k", "").replace("kbps", "").strip() or "3000")
            vbr = f"{k}k"
            buf = f"{k * 2}k"
        gop = max(24, int(round(out_fps * 2)))
        cmd += [
            "-c:v", "libx264",
            "-preset", preset,
            "-tune", "zerolatency",
            "-pix_fmt", "yuv420p",
            "-r", f"{out_fps:.2f}",
            "-fps_mode", "cfr",
            "-g", str(gop),
            "-keyint_min", str(gop),
            "-sc_threshold", "0",
            "-b:v", vbr,
            "-maxrate", vbr,
            "-bufsize", buf,
        ]

    if can_audio_copy:
        cmd += ["-c:a", "copy"]
    else:
        abr = quality.get("audioBitrate", "source")
        abr_val = "128k" if abr == "source" else (abr if str(abr).endswith("k") else f"{abr}k")
        cmd += ["-c:a", "aac", "-b:a", abr_val, "-ar", "44100", "-ac", "2"]

    # Output target(s) with non-blocking FIFO thread buffer to prevent RTMP stalls from expiring HLS segments
    caps = {"fifo_muxer": True} if dry_run else probe_ffmpeg_caps()
    cmd += ["-max_muxing_queue_size", "2048", "-avoid_negative_ts", "make_zero"]
    if len(targets) == 1:
        if caps.get("fifo_muxer"):
            cmd += [
                "-flags", "+global_header",
                "-f", "fifo",
                "-fifo_format", "flv",
                "-format_opts", "flvflags=no_duration_filesize",
                "-queue_size", "1024",
                "-drop_pkts_on_overflow", "1",
                "-attempt_recovery", "1",
                "-recovery_wait_time", "1",
                targets[0],
            ]
        else:
            cmd += ["-flvflags", "no_duration_filesize", "-f", "flv", targets[0]]
    else:
        tee_entries = [f"[f=flv:onfail=ignore]{escape_tee_url(u)}" for u in targets]
        cmd += ["-flags", "+global_header", "-f", "tee", "|".join(tee_entries)]

    mode_label = "COPY" if (can_video_copy and can_audio_copy) else ("V-COPY/A-ENC" if can_video_copy else "ENCODE")
    meta = {
        "mode": mode_label,
        "resolution": f"{out_w}x{out_h}",
        "fps": out_fps,
        "targets": len(targets),
        "is_live_primary": res0["is_live"],
    }
    return cmd, meta


# ==============================================================================
# PROCESS CONTROL (Anti-Zombie SIGTERM -> 3s -> SIGKILL) & PROGRESS PARSER
# ==============================================================================
def kill_ffmpeg_cleanly(proc):
    if proc is None or proc.poll() is not None:
        return
    try:
        proc.terminate()
        try:
            proc.wait(timeout=3)
        except subprocess.TimeoutExpired:
            log("FFmpeg tidak merespons SIGTERM — mengirim SIGKILL...")
            proc.kill()
            proc.wait(timeout=3)
    except Exception:
        pass


def read_progress(progress_path):
    info = {"frame": 0, "fps": "0", "bitrate": "0kbits/s", "speed": "0x", "out_time": "00:00:00"}
    if not os.path.exists(progress_path):
        return info
    try:
        with open(progress_path, "r", encoding="utf-8", errors="ignore") as f:
            lines = f.readlines()[-25:]
        for ln in lines:
            if "=" in ln:
                k, v = ln.strip().split("=", 1)
                if k == "frame" and v.isdigit():
                    info["frame"] = int(v)
                elif k in ("fps", "bitrate", "speed", "out_time"):
                    info[k] = v
    except Exception:
        pass
    return info


# ==============================================================================
# MAIN WATCHDOG LOOP
# ==============================================================================
def run_watchdog():
    gist_id = os.environ.get("GIST_ID", "").strip()
    app_secret = os.environ.get("APP_SECRET", "").strip()
    gist_token = os.environ.get("GIST_TOKEN", "").strip()
    run_id = os.environ.get("GITHUB_RUN_ID", "").strip()
    run_number = os.environ.get("GITHUB_RUN_NUMBER", "").strip()

    if not gist_id or not app_secret:
        log("ERROR: GIST_ID atau APP_SECRET kosong.")
        sys.exit(1)

    register_secret(app_secret)
    gist = GistClient(gist_id, gist_token, app_secret)
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    progress_path = WORK_DIR / "progress.txt"

    def push_st(state_name, revision, extra=None):
        payload = {
            "state": state_name,
            "revision": revision,
            "run_id": run_id,
            "run_number": run_number,
            "updated_at": now_iso(),
        }
        if extra:
            payload.update(extra)
        gist.push_status(payload)

    log(f"HasProject Watchdog dimulai [Run #{run_number or '-'} | ID {run_id or '-'}]. Membaca Secret Gist...")
    _, current_cfg = gist.fetch_config(use_etag=False)
    current_rev = int(current_cfg.get("revision", 1))
    session_name = (current_cfg.get("sessionName") or "").strip()

    # Check if STOP was already sent while runner was booting
    if current_cfg.get("action") == "stop":
        log("Perintah STOP sudah aktif sebelum stream dimulai. Keluar dengan bersih.")
        push_st("stopped", current_rev, {"session_name": session_name})
        return

    # Immediately report run_id so app can target THIS exact Action for Stop
    push_st("starting", current_rev, {"session_name": session_name})

    wd_cfg = current_cfg.get("watchdog") or {}
    max_retries = int(wd_cfg.get("maxRetries", 5))  # 0 = unlimited
    retry_delay = max(2, int(wd_cfg.get("retryDelay", 5)))

    job_start = time.time()
    retries = 0
    stop_requested = False

    def handle_sig(signum, frame):
        nonlocal stop_requested
        stop_requested = True
    signal.signal(signal.SIGTERM, handle_sig)
    signal.signal(signal.SIGINT, handle_sig)

    while not stop_requested:
        if time.time() - job_start >= MAX_JOB_SECONDS:
            log("Batas aman 5 jam 50 menit tercapai. Menghentikan siaran dengan rapi.")
            push_st("completed_limit", current_rev, {"session_name": session_name})
            break

        text_syncer = CloudTextSyncer()
        proc = None
        try:
            if progress_path.exists():
                progress_path.unlink()
            cmd, meta = prepare_and_build_ffmpeg(current_cfg, text_syncer, progress_path)
            text_syncer.start()

            log(f"Memulai FFmpeg [{session_name or 'Live'} | Rev {current_rev}] | Mode: {meta['mode']} | {meta['resolution']}@{meta['fps']}fps | Target: {meta['targets']} RTMP")
            push_st("live", current_rev, {
                "session_name": session_name,
                "mode": meta["mode"],
                "resolution": meta["resolution"],
                "targets": meta["targets"],
                "retries": retries,
            })

            proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)

            # Drain stderr asynchronously with Log Sanitizer so pipe never blocks
            stderr_tail = []
            def drain_stderr(p):
                for line in p.stderr:
                    clean = sanitize_log(line.strip())
                    if clean:
                        stderr_tail.append(clean)
                        if len(stderr_tail) > 12:
                            stderr_tail.pop(0)
                        log(f"[FFmpeg] {clean}")

            t_err = threading.Thread(target=drain_stderr, args=(proc,), daemon=True)
            t_err.start()

            stream_started_at = time.time()
            last_progress_time = time.time()
            last_frame_marker = ""
            last_gist_poll = time.time()
            last_status_push = time.time()
            hot_swap_requested = False

            while proc.poll() is None and not stop_requested:
                time.sleep(2)
                now = time.time()

                # Check job time limit
                if now - job_start >= MAX_JOB_SECONDS:
                    break

                # Reset retry counter once healthy for >120s
                if retries > 0 and (now - stream_started_at) > 120:
                    retries = 0

                # Freeze detection via -progress file
                prog = read_progress(progress_path)
                marker = f"{prog['frame']}|{prog['out_time']}"
                if marker != last_frame_marker and (prog["frame"] > 0 or prog["out_time"] not in ("00:00:00", "N/A", "00:00:00.000000")):
                    last_frame_marker = marker
                    last_progress_time = now
                elif (now - last_progress_time) >= FREEZE_THRESHOLD_SEC and (now - stream_started_at) >= FREEZE_THRESHOLD_SEC:
                    log(f"Watchdog mendeteksi stream freeze selama {FREEZE_THRESHOLD_SEC} detik! Melakukan restart...")
                    kill_ffmpeg_cleanly(proc)
                    break

                # Push lightweight telemetry snapshot every 20s
                if (now - last_status_push) >= 20:
                    last_status_push = now
                    push_st("live", current_rev, {
                        "session_name": session_name,
                        "mode": meta["mode"],
                        "resolution": meta["resolution"],
                        "fps": prog["fps"],
                        "bitrate": prog["bitrate"],
                        "speed": prog["speed"],
                        "uptime": prog["out_time"],
                        "retries": retries,
                    })

                # Poll Secret Gist with ETag for Hot-Swap (Restart Cepat)
                if (now - last_gist_poll) >= GIST_POLL_SEC:
                    last_gist_poll = now
                    try:
                        changed, new_cfg = gist.fetch_config(use_etag=True)
                        if changed and new_cfg:
                            if new_cfg.get("action") == "stop":
                                log("Perintah STOP diterima dari aplikasi HasProject.")
                                stop_requested = True
                                kill_ffmpeg_cleanly(proc)
                                break
                            new_rev = int(new_cfg.get("revision", current_rev))
                            if new_rev > current_rev:
                                log(f"Terdeteksi pembaruan sumber [Rev {new_rev}] — memvalidasi link baru sebelum ganti...")
                                nvids = [v for v in (new_cfg.get("videos") or []) if (v.get("url") or "").strip()]
                                if nvids:
                                    nres = resolve_media_url(nvids[0]["url"], nvids[0].get("mode", "auto"), nvids[0].get("headers"), preferred_height=nvids[0].get("preferredHeight", 0), source_url=nvids[0].get("sourceUrl", ""))
                                    nprobe = ffprobe_media(nres["url"], nres["headers"], timeout=15)
                                    if nprobe and nprobe["has_video"]:
                                        log(f"Link baru valid ({nprobe['width']}x{nprobe['height']}). Menjalankan Restart Cepat...")
                                        current_cfg = new_cfg
                                        current_rev = new_rev
                                        if (new_cfg.get("sessionName") or "").strip():
                                            session_name = new_cfg["sessionName"].strip()
                                        retries = 0
                                        hot_swap_requested = True
                                        kill_ffmpeg_cleanly(proc)
                                        break
                                    else:
                                        log("Link pengganti gagal diverifikasi! Mempertahankan siaran lama.")
                                        push_st("live", current_rev, {
                                            "session_name": session_name,
                                            "mode": meta["mode"],
                                            "resolution": meta["resolution"],
                                            "warning": f"Ganti sumber Rev {new_rev} ditolak (link tidak valid), siaran lama dipertahankan.",
                                        })
                    except Exception as e:
                        log(f"Info polling Gist: {e}")

            kill_ffmpeg_cleanly(proc)
            text_syncer.stop()

            if stop_requested:
                push_st("stopped", current_rev, {"session_name": session_name})
                break

            if hot_swap_requested:
                time.sleep(1)
                continue

            rc = proc.returncode if proc else -1
            log(f"Proses FFmpeg berhenti (exit code {rc}).")

        except Exception as e:
            text_syncer.stop()
            kill_ffmpeg_cleanly(proc)
            log(f"Error saat menyiapkan/menjalankan stream: {e}")

        retries += 1
        if max_retries > 0 and retries > max_retries:
            log(f"Batas maksimal retry ({max_retries}x) tercapai. Watchdog berhenti.")
            push_st("failed", current_rev, {"session_name": session_name, "retries": retries - 1})
            sys.exit(1)

        log(f"Watchdog menyambung ulang ({retries}/{'∞' if max_retries == 0 else max_retries}) dalam {retry_delay} detik...")
        push_st("reconnecting", current_rev, {"session_name": session_name, "retries": retries})
        time.sleep(retry_delay)

    log("HasProject Watchdog selesai dengan bersih.")


if __name__ == "__main__":
    run_watchdog()
