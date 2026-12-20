#!/usr/bin/env bash
# Install the pinned comparison tools into an isolated Linux build tree.
set -euo pipefail
cd "$(dirname "$0")/../.."
root="${QS_TOOLS:-$PWD/.lake/comparison}"
mkdir -p "$root"
root=$(realpath "$root")
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
fetch_source() {
  local dir="$1" url="$2" rev="$3"
  if [[ ! -e "$dir" ]]; then
    mkdir -p "$dir"
    git -C "$dir" init -q
    git -C "$dir" remote add origin "$url"
  fi
  test "$(git -C "$dir" remote get-url origin)" = "$url"
  if ! git -C "$dir" rev-parse --verify --quiet HEAD >/dev/null; then
    git -C "$dir" fetch --depth=1 --no-tags origin "$rev"
    git -C "$dir" checkout --detach "$rev"
  fi
  test "$(git -C "$dir" rev-parse HEAD)" = "$rev"
  test -z "$(git -C "$dir" status --porcelain --untracked-files=no)"
  echo "Verified $url $rev"
}

cmp=d03acab154d269c06e60e4de7e4cc85deebff94b
exp=076e8e57707e813375e8f9da8bf989799ace9680
land=573aa723afb16bb1da2dbe24fc00df46cd0ad13b
fetch_source "$root/comparator" https://github.com/leanprover/comparator.git "$cmp"
fetch_source "$root/lean4export" https://github.com/leanprover/lean4export.git "$exp"
fetch_source "$root/landrun" https://github.com/Zouuup/landrun.git "$land"
for tool in lean4export comparator; do
  cmp -s lean-toolchain "$root/$tool/lean-toolchain"
  (cd "$root/$tool" && lake --no-cache build "$tool")
done
test "$(git -C "$root/comparator/.lake/packages/lean4export" rev-parse HEAD)" = "$exp"
(
  cd "$root/landrun"
  export CGO_ENABLED=0 GOTOOLCHAIN=local
  go version
  go build -mod=readonly -trimpath -o bin/landrun ./cmd/landrun
  go mod verify
  bin/landrun --version
)
