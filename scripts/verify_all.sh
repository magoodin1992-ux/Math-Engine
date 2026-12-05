#!/usr/bin/env bash
# Math Engine v2.1 — Cross-Platform Verification Wrapper
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
exec python3 "$SCRIPT_DIR/verify_all.py" "$@"
