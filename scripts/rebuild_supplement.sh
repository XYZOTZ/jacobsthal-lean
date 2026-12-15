set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p logs
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
date -u '+%Y-%m-%dT%H:%M:%SZ'
lake build +JacobsthalResearch.Peak 2>&1 | tee logs/supplement-build.log
for tag in Precision Peak; do
  lake env lean -DautoImplicit=false Audit$tag.lean > logs/$tag-audit.log 2>&1
  grep -E 'depends on axioms:|does not depend on any axioms|检查通过|^ Classical.choice|^ Quot.sound' \
      logs/$tag-audit.log | tee logs/$tag-axioms.log
  gzip -cn logs/$tag-audit.log > logs/$tag-audit.log.gz
done
date -u '+%Y-%m-%dT%H:%M:%SZ'
