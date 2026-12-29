# PyInstaller spec for "Price Monitor Portable vX.Y.Z.exe" (used by build_release.ps1).
# Keeps the EXE under Telegram's 50 MB bot upload limit by leaving out bundled parts
# the app never loads (verified by --self-test and a live check cycle):
#   - Pillow codecs/engines: AVIF, WebP, FreeType text rendering, colour management
#   - Playwright developer tools: trace viewer, recorder, test report, dashboard, .d.ts types
#   - Tcl time-zone database (Tk's clock command is not used)
# -*- mode: python ; coding: utf-8 -*-

EXCLUDED_MODULES = [
    "PIL.AvifImagePlugin", "PIL._avif", "PIL.WebPImagePlugin", "PIL._webp",
    "PIL._imagingft", "PIL.ImageCms", "PIL._imagingcms",  # ImageFont itself stays: ImageDraw imports it
    "unittest", "pydoc", "doctest", "lib2to3", "xmlrpc", "sqlite3", "idlelib", "turtledemo", "ensurepip", "venv",
]
EXCLUDED_DATA_PREFIXES = (
    "playwright/driver/package/lib/vite/traceViewer",
    "playwright/driver/package/lib/vite/recorder",
    "playwright/driver/package/lib/vite/htmlReport",
    "playwright/driver/package/lib/vite/dashboard",
    "playwright/driver/package/types/",
    "_tcl_data/tzdata",
)


def _keep(entry):
    dest = entry[0].replace("\\", "/")
    return not dest.startswith(EXCLUDED_DATA_PREFIXES)


a = Analysis(
    ["monitor.py"],
    pathex=[],
    binaries=[],
    datas=[
        ("default_settings.json", "."), ("price_monitor.ico", "."),
        ("products_example.csv", "."), ("PORTABLE_README_UA.txt", "."),
    ],
    hiddenimports=["pystray._win32", "pm_ui", "pm_update", "pm_features"],
    hookspath=[],
    runtime_hooks=[],
    excludes=EXCLUDED_MODULES,
    noarchive=False,
)
a.datas = [d for d in a.datas if _keep(d)]
a.binaries = [b for b in a.binaries if _keep(b)]
pyz = PYZ(a.pure)

exe = EXE(
    pyz,
    a.scripts,
    a.binaries,
    a.datas,
    [],
    name="PriceMonitor",
    debug=False,
    strip=False,
    upx=False,
    runtime_tmpdir=None,
    console=False,
    icon="price_monitor.ico",
)
