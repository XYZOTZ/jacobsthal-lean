set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p logs
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
date -u '+%Y-%m-%dT%H:%M:%SZ'
lake build +JacobsthalResearch.MovingUniform 2>&1 | tee logs/moving-build.log
lake env lean -DautoImplicit=false AuditMoving.lean > logs/Moving-audit.log 2>&1
grep -E 'depends on axioms:|does not depend on any axioms|检查通过|^ Classical.choice|^ Quot.sound' \
    logs/Moving-audit.log | tee logs/Moving-axioms.log
gzip -cn logs/Moving-audit.log > logs/Moving-audit.log.gz
date -u '+%Y-%m-%dT%H:%M:%SZ'
