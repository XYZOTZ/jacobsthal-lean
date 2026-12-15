set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
mkdir -p logs/inventory
lake env lean -DautoImplicit=false scripts/Describe.lean 2>&1 | tee logs/inventory/General-types.log
gzip -cn logs/inventory/General-types.jsonl > logs/inventory/General-types.jsonl.gz
