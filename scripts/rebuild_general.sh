set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p logs
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
{
  date -u '+%Y-%m-%dT%H:%M:%SZ'
  lean --version
  lake --version
  printf 'LEAN_NUM_THREADS=%s\n' "$LEAN_NUM_THREADS"
  free -h
  df -h .
  if [[ -d .lake/build ]]; then
    printf '初始工程编译文件数 '
    find .lake/build -name '*.olean' -type f | wc -l
  else
    printf '本工程尚无编译文件\n'
  fi
  python3 scripts/general.py
} | tee logs/rebuild-environment.log
lake build +JacobsthalResearch.Results 2>&1 | tee logs/rebuild.log
for tag in Window General GeneralTransfer Intervals Distance Paper; do
  lake env lean -DautoImplicit=false "Audit$tag.lean" > "logs/$tag-audit.log" 2>&1
  grep -E 'depends on axioms:|does not depend on any axioms|检查通过|^ Classical.choice|^ Quot.sound' \
    "logs/$tag-audit.log" | tee "logs/$tag-axioms.log"
  gzip -cn "logs/$tag-audit.log" > "logs/$tag-audit.log.gz"
done
date -u '+%Y-%m-%dT%H:%M:%SZ' | tee logs/rebuild-finished.log
