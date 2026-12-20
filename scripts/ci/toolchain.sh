#!/usr/bin/env bash
# GitHub-hosted Linux x86_64 runner. The developer build uses lean-toolchain.
set -euo pipefail
: "${RUNNER_TEMP:?}" "${GITHUB_PATH:?}"
cd "$(dirname "$0")/../.."
test "$(uname -sm)" = "Linux x86_64"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.34.0"
target=$(mktemp -d "$RUNNER_TEMP/qs-tools.XXXXXXXX")
cd "$target"
archive=lean-4.34.0-linux.tar.zst
curl -fsSL --retry 4 --retry-all-errors -o "$archive" \
  "https://github.com/leanprover/lean4/releases/download/v4.34.0/$archive"
echo "caaa98356098c85dc0fcbbd28e1ec66f39eb6551829972b752ff20e1286b646b  $archive" | sha256sum -c -
tar --zstd -xf "$archive"
unlink "$archive"
echo "$target/lean-4.34.0-linux/bin" >> "$GITHUB_PATH"
"$target/lean-4.34.0-linux/bin/lean" --version | grep -F 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b
# The archives are no longer needed once the toolchains have been extracted.
archive=go1.26.12.linux-amd64.tar.gz
curl -fsSL --retry 4 --retry-all-errors -o "$archive" "https://go.dev/dl/$archive"
echo "625e6b3f7170876645a980a9c5813c1bba8b3182ba2d06f002b8dcbb599b9f1f  $archive" | sha256sum -c -
tar -xzf "$archive"
unlink "$archive"
echo "$target/go/bin" >> "$GITHUB_PATH"
"$target/go/bin/go" version
