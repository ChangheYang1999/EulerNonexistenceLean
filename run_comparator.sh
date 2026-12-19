#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

if [[ "$(uname -s)" == "Linux" ]] && command -v bwrap >/dev/null 2>&1; then
  exec lake comparator --config=comparator.json "$@"
else
  echo "Note: bubblewrap (bwrap) sandbox is unavailable on $(uname -s); running lake comparator with --inadvisably-no-sandbox."
  exec lake comparator --config=comparator.json --inadvisably-no-sandbox "$@"
fi
