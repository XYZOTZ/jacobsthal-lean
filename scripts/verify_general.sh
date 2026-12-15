set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
bash scripts/rebuild_general.sh
bash scripts/rebuild_supplement.sh
bash scripts/rebuild_remainder.sh
bash scripts/rebuild_moving.sh
python3 scripts/compare_audits.py --current-general
bash scripts/inventory.sh General
python3 scripts/catalogue.py General
bash scripts/describe.sh
python3 scripts/reader.py --out .local/定理索引.html
