"""In-app updater: GitHub Releases of eclectique/PriceMonitor (portable EXE).

Flow: fetch the latest stable release -> find the "Price Monitor Portable vX.Y.Z.exe"
asset -> download over HTTPS from GitHub hosts only -> verify size and SHA-256 ->
swap the running EXE in place (same path, so autostart keeps working) -> restart.
No tkinter here; monitor.py/pm_ui.py drive it.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any, Callable, Optional
from urllib.parse import urlsplit

REPO = "eclectique/PriceMonitor"
LATEST_API = f"https://api.github.com/repos/{REPO}/releases/latest"
RELEASES_PAGE = f"https://github.com/{REPO}/releases"
# GitHub turns spaces in asset names into dots, so accept any separator.
ASSET_RE = re.compile(r"^price[ ._-]*monitor[ ._-]*portable[ ._-]*v(\d+(?:\.\d+)+)\.exe$", re.I)
SHA_RE = re.compile(r"sha-?256[^0-9a-f]{0,40}([0-9a-f]{64})", re.I)
ALLOWED_HOSTS = {
    "api.github.com", "github.com", "objects.githubusercontent.com",
    "release-assets.githubusercontent.com", "github-releases.githubusercontent.com",
}
MAX_SIZE = 250 * 1024 * 1024
FREQUENCIES = {"daily": 86400, "weekly": 7 * 86400}


class UpdateError(Exception):
    pass


def _check_url(url: str) -> None:
    parts = urlsplit(str(url))
    if parts.scheme != "https" or (parts.hostname or "").lower() not in ALLOWED_HOSTS:
        raise UpdateError(f"Refusing update URL outside GitHub: {parts.hostname or url}")


def _request(url: str, app_version: str, accept: str) -> urllib.request.Request:
    _check_url(url)
    return urllib.request.Request(url, headers={
        "Accept": accept,
        "User-Agent": f"PriceMonitor/{app_version} (+{RELEASES_PAGE})",
        "X-GitHub-Api-Version": "2022-11-28",
    })


def fetch_latest_release(app_version: str, timeout: float = 20) -> dict[str, Any]:
    """Return metadata of the latest stable release that carries a portable EXE."""
    try:
        with urllib.request.urlopen(_request(LATEST_API, app_version, "application/vnd.github+json"), timeout=timeout) as r:
            _check_url(r.geturl())
            data = json.loads(r.read(4_000_000).decode("utf-8"))
    except UpdateError:
        raise
    except urllib.error.HTTPError as e:
        if e.code == 404:
            raise UpdateError("No releases have been published yet") from e
        raise UpdateError(f"GitHub returned HTTP {e.code}") from e
    except Exception as e:
        raise UpdateError(f"Could not reach GitHub: {e}") from e
    if data.get("draft") or data.get("prerelease"):
        raise UpdateError("The latest release is not a stable release")
    asset, version = None, ""
    for a in data.get("assets") or []:
        m = ASSET_RE.match(str(a.get("name") or "")) or ASSET_RE.match(str(a.get("label") or ""))
        if m:
            asset, version = a, m.group(1)
            break
    if asset is None:
        raise UpdateError("The latest release has no Price Monitor EXE")
    body = str(data.get("body") or "")
    digest = str(asset.get("digest") or "")
    sha = digest.split(":", 1)[1].lower() if digest.lower().startswith("sha256:") else ""
    if not sha:
        m = SHA_RE.search(body)
        sha = m.group(1).lower() if m else ""
    url = str(asset.get("browser_download_url") or "")
    _check_url(url)
    return {
        "version": version or str(data.get("tag_name") or "").lstrip("vV"),
        "tag": str(data.get("tag_name") or ""),
        "title": str(data.get("name") or ""),
        "notes": body,
        "published_at": str(data.get("published_at") or ""),
        "html_url": str(data.get("html_url") or RELEASES_PAGE),
        "asset_name": str(asset.get("label") or asset.get("name") or ""),
        "asset_url": url,
        "size": int(asset.get("size") or 0),
        "sha256": sha,
    }


def file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def download_update(info: dict, dest_dir: Path, app_version: str,
                    progress: Optional[Callable[[int, int], None]] = None,
                    cancelled: Optional[Callable[[], bool]] = None) -> Path:
    """Download the release EXE and verify its size and SHA-256. Returns the verified file."""
    sha = str(info.get("sha256") or "").lower()
    if not re.fullmatch(r"[0-9a-f]{64}", sha):
        raise UpdateError("The release has no SHA-256 checksum, so it cannot be verified")
    size = int(info.get("size") or 0)
    if size <= 0 or size > MAX_SIZE:
        raise UpdateError("The release file size is not valid")
    dest_dir = Path(dest_dir)
    dest_dir.mkdir(parents=True, exist_ok=True)
    version = re.sub(r"[^0-9.]", "", str(info.get("version") or "")) or "new"
    final = dest_dir / f"Price Monitor Portable v{version}.exe"
    if final.exists() and final.stat().st_size == size and file_sha256(final) == sha:
        if progress:
            progress(size, size)
        return final
    part = final.with_name(final.name + ".part")
    h = hashlib.sha256()
    done = 0
    try:
        with urllib.request.urlopen(_request(str(info.get("asset_url")), app_version, "application/octet-stream"), timeout=60) as r:
            _check_url(r.geturl())
            with part.open("wb") as f:
                while True:
                    if cancelled and cancelled():
                        raise UpdateError("Download cancelled")
                    chunk = r.read(256 * 1024)
                    if not chunk:
                        break
                    done += len(chunk)
                    if done > MAX_SIZE or done > size:
                        raise UpdateError("The download is larger than the release says")
                    h.update(chunk)
                    f.write(chunk)
                    if progress:
                        progress(done, size)
        if done != size:
            raise UpdateError(f"Download incomplete ({done} of {size} bytes)")
        if h.hexdigest() != sha:
            raise UpdateError("Checksum mismatch — the download was not installed")
        with part.open("rb") as f:
            if f.read(2) != b"MZ":
                raise UpdateError("The download is not a Windows program")
        os.replace(part, final)
        return final
    except UpdateError:
        part.unlink(missing_ok=True)
        raise
    except Exception as e:
        part.unlink(missing_ok=True)
        raise UpdateError(f"Download failed: {e}") from e


def apply_update(new_exe: Path, current_exe: Path, pid: int) -> Path:
    """Swap the running EXE for ``new_exe`` and start it once ``pid`` has exited.

    Windows allows renaming a running EXE, so the old file is moved aside to
    ``<name>.old`` and the new one is copied to the original path.  On any
    failure the old file is put back.  Returns the path of the moved-aside file.
    """
    current = Path(current_exe).resolve()
    old = current.with_name(current.name + ".old")
    if old.exists():
        try:
            old.unlink()
        except OSError:
            old = current.with_name(f"{current.name}.{int(time.time())}.old")
    os.replace(current, old)
    try:
        shutil.copy2(new_exe, current)
        if file_sha256(current) != file_sha256(new_exe):
            raise UpdateError("Copied file does not match the download")
    except Exception:
        try:
            current.unlink(missing_ok=True)
        finally:
            os.replace(old, current)
        raise
    launch_after_exit(pid, current)
    return old


def independent_process_env() -> dict[str, str]:
    """Environment for starting a fresh, independent copy of a PyInstaller onefile app.

    A onefile app marks its environment (_PYI_ARCHIVE_FILE, _PYI_APPLICATION_HOME_DIR, ...).
    A process that inherits those markers and has the same EXE path is treated by the
    bootloader as a sub-process and reuses the parent's _MEI temp folder — which is deleted
    when the old app exits, giving "Failed to load Python DLL ... _MEIxxxx\\python312.dll".
    """
    env = {k: v for k, v in os.environ.items() if not (k.upper().startswith("_PYI_") or k.upper() == "_MEIPASS2")}
    env["PYINSTALLER_RESET_ENVIRONMENT"] = "1"
    return env


def launch_after_exit(pid: int, exe: Path) -> None:
    def q(value: Any) -> str:
        return "'" + str(value).replace("'", "''") + "'"
    script = (
        f"try {{ Wait-Process -Id {int(pid)} -Timeout 120 -ErrorAction SilentlyContinue }} catch {{}}; "
        f"Start-Sleep -Milliseconds 1200; Start-Process -FilePath {q(exe)} -WorkingDirectory {q(Path(exe).parent)}"
    )
    flags = 0x08000000 | 0x00000200  # CREATE_NO_WINDOW | CREATE_NEW_PROCESS_GROUP
    subprocess.Popen(["powershell.exe", "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass",
                      "-WindowStyle", "Hidden", "-Command", script], creationflags=flags, close_fds=True,
                     env=independent_process_env())


def cleanup_old_binaries(current_exe: Path) -> int:
    """Delete EXEs left behind by a previous update (best effort)."""
    current = Path(current_exe).resolve()
    removed = 0
    for path in current.parent.glob(current.name + "*.old"):
        try:
            path.unlink()
            removed += 1
        except OSError:
            pass
    return removed


def notes_to_text(markdown: str) -> str:
    """Light Markdown -> plain text for the in-app 'What's new' box."""
    out = []
    for line in str(markdown or "").replace("\r\n", "\n").split("\n"):
        s = line.rstrip()
        s = re.sub(r"^#{1,6}\s*", "", s)
        s = re.sub(r"^\s*[-*]\s+", "•  ", s)
        s = s.replace("**", "").replace("`", "")
        s = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", s)
        out.append(s)
    return re.sub(r"\n{3,}", "\n\n", "\n".join(out)).strip()
