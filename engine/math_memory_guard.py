"""Foreground Math Engine RAM-pressure checks; no fixed input/proof item ceilings.

Reads effective cgroup memory and system MemAvailable. The reserve is memory
headroom for the Python interpreter, MCP serialization and system safety, not
an arbitrary maximum arithmetic problem size. No worker or timer is started.
"""
from __future__ import annotations
from pathlib import Path

_MB = 1024 * 1024


def _read_int(path):
    try:
        return int(Path(path).read_text().strip())
    except (OSError, ValueError):
        return None


def _memory_available():
    avail = None
    total = None
    if Path('/proc/meminfo').is_file():
        try:
            for line in Path('/proc/meminfo').read_text().splitlines():
                if line.startswith('MemAvailable:'):
                    avail = int(line.split()[1]) * 1024
                if line.startswith('MemTotal:'):
                    total = int(line.split()[1]) * 1024
        except (OSError, ValueError, IndexError):
            pass
    else:
        try:
            import ctypes

            class _MEMORYSTATUSEX(ctypes.Structure):
                _fields_ = [
                    ('dwLength', ctypes.c_ulong),
                    ('dwMemoryLoad', ctypes.c_ulong),
                    ('ullTotalPhys', ctypes.c_ulonglong),
                    ('ullAvailPhys', ctypes.c_ulonglong),
                    ('ullTotalPageFile', ctypes.c_ulonglong),
                    ('ullAvailPageFile', ctypes.c_ulonglong),
                    ('ullTotalVirtual', ctypes.c_ulonglong),
                    ('ullAvailVirtual', ctypes.c_ulonglong),
                    ('ullAvailExtendedVirtual', ctypes.c_ulonglong),
                ]

            stat = _MEMORYSTATUSEX()
            stat.dwLength = ctypes.sizeof(_MEMORYSTATUSEX)
            if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(stat)):  # type: ignore[attr-defined]
                # On Windows, physical standby cache is reclaimable; if substantial
                # commit/pagefile headroom exists, use physical avail with a lighter reserve.
                avail = int(stat.ullAvailPhys)
                total = int(stat.ullTotalPhys)
                page_avail = int(stat.ullAvailPageFile)
                if page_avail >= 512 * _MB:
                    avail = max(avail, min(page_avail // 2, total // 4))
        except Exception:
            pass
    for base in ('/sys/fs/cgroup',):
        limit = _read_int(f'{base}/memory.max')
        current = _read_int(f'{base}/memory.current')
        if limit is None or current is None or limit <= 0 or limit >= 1 << 60:
            continue
        # Reclaimable file cache is excluded from committed working memory.
        inactive_file = 0
        try:
            for line in Path(f'{base}/memory.stat').read_text().splitlines():
                if line.startswith('inactive_file '):
                    inactive_file = int(line.split()[1]); break
        except (OSError, ValueError, IndexError):
            pass
        remaining = max(0, limit - max(0, current - inactive_file))
        avail = remaining if avail is None else min(avail, remaining)
        total = limit if total is None else min(total, limit)
    return avail, total


def require_ram():
    """Defer only when actual reported available RAM approaches exhaustion.

    Protect a proportional 8% process/output headroom (floor 64 MiB), or an
    explicit MATH_ENGINE_MIN_RAM_MB override. If this environment has no
    readable RAM accounting, rely on ordinary MemoryError.
    """
    import os
    override = os.environ.get('MATH_ENGINE_MIN_RAM_MB')
    avail, total = _memory_available()
    if avail is not None and total is not None:
        if override is not None:
            reserve = max(0, int(override)) * _MB
        else:
            reserve = max(64 * _MB, total * 8 // 100)
        if avail <= reserve:
            raise ValueError('QA02B_RESOURCE_DEFERRED_AVAILABLE_RAM')
    return avail


class RamProgress:
    """Amortized foreground guard: observe actual RAM every 256 allocations."""
    def __init__(self):
        self.count = 0
        require_ram()

    def tick(self):
        self.count += 1
        if not (self.count & 255):
            require_ram()


def ram_status() -> dict:
    """Return non-throwing RAM headroom snapshot for diagnostics."""
    avail, total = _memory_available()
    ok = True
    try:
        require_ram()
    except ValueError:
        ok = False
    return {
        'ok': ok,
        'available_mb': round(avail / _MB, 1) if avail is not None else None,
        'total_mb': round(total / _MB, 1) if total is not None else None,
    }
