set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p logs
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
date -u '+%Y-%m-%dT%H:%M:%SZ'
lake build +JacobsthalResearch.SharpRemainder 2>&1 | tee logs/remainder-build.log
lake env lean -DautoImplicit=false AuditRemainder.lean > logs/Remainder-audit.log 2>&1
grep -E 'depends on axioms:|does not depend on any axioms|检查通过|^ Classical.choice|^ Quot.sound' \
    logs/Remainder-audit.log | tee logs/Remainder-axioms.log
gzip -cn logs/Remainder-audit.log > logs/Remainder-audit.log.gz
date -u '+%Y-%m-%dT%H:%M:%SZ'
