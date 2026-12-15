set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p logs
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
{
  date -u '+%Y-%m-%dT%H:%M:%SZ'
  lean --version
  lake --version
  git -C .local/upstream rev-parse HEAD
  git -C .lake/packages/mathlib rev-parse HEAD
  printf 'LEAN_NUM_THREADS=%s\n' "$LEAN_NUM_THREADS"
  free -h
  df -h .
  cat /proc/sys/vm/max_map_count
  du -sh .lake/packages
} | tee logs/environment.log
time lake build CheckBaseline 2>&1 | tee logs/build.log
lake env lean -DautoImplicit=false CheckBaseline.lean 2>&1 | tee logs/audit.log
find .lake/build/lib/lean/OAI -name '*.olean' | sort | tee logs/compiled.log
