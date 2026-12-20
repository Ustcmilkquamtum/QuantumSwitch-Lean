#!/usr/bin/env bash
# Run from any location after a successful clean lake build Verification.
set -euo pipefail
cd "$(dirname "$0")/../.."
base="$PWD/scripts/replay"
out="$PWD/.lake/replay"
python3 scripts/modules.py
python3 scripts/replay/prepare.py "$out"
python3 scripts/bootstrap.py --replay --fetch
(
  cd "$base"
  lake --no-cache build switchReplay
)
python3 scripts/bootstrap.py --replay
export LEAN_NUM_THREADS=1
lake env "$base/.lake/build/bin/switchReplay" "$out/deps.txt" "$out/modules.txt" | tee "$out/log.txt"
python3 scripts/replay/validate.py "$out"
