#!/usr/bin/env bash
# Only run on a trusted checkout. The comparison is a mathematical check.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$(realpath "${QS_TOOLS:-$PWD/.lake/comparison}")
out="$PWD/.lake/reports"
mkdir -p "$out"
python3 scripts/contracts.py
export COMPARATOR_LANDRUN="$root/landrun/bin/landrun"
export COMPARATOR_LEAN4EXPORT="$root/lean4export/.lake/build/bin/lean4export"
comparator="$root/comparator/.lake/build/bin/comparator"
export LEAN_NUM_THREADS=1
test -x "$COMPARATOR_LANDRUN" && test -x "$COMPARATOR_LEAN4EXPORT"
test -x "$comparator"
if [[ $# == 0 ]]; then set -- letter note; fi
for group in "$@"; do
  case "$group" in
    letter|note|exact) ;;
    *) echo "Expected letter, note or exact" >&2; exit 1 ;;
  esac
  log="$out/comparator-$group.log"
  lake env "$comparator" "$PWD/ComparatorChallenges/$group.json" 2>&1 | tee "$log"
  grep -Fxq "Lean default kernel accepts the solution" "$log"
  grep -Fxq "Your solution is okay!" "$log"
done
