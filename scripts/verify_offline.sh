set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$PWD/.local/lean-4.34.1-linux/bin:$PATH"
export MATHLIB_CACHE_DIR="$PWD/.local/cache"
export GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
test -x .local/lean-4.34.1-linux/bin/lean
python3 scripts/check_sources.py
bash scripts/verify_general.sh
date -u '+%Y-%m-%dT%H:%M:%SZ'
