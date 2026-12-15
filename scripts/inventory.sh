set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
mkdir -p logs/inventory
lake build +JacobsthalResearch.Inspection
for tag in "$@"; do
  case "$tag" in
    General) target=JacobsthalResearch.MovingUniform ;;
    Fixed) target=JacobsthalResearch.Statement ;;
    Scale) target=JacobsthalResearch.ScaledResult ;;
    Original) target=OAI.NumberTheory.Jacobsthal.Main ;;
    *) exit 2 ;;
  esac
  lake build "+$target" > "logs/inventory/$tag-build.log" 2>&1
  lake env lean -DautoImplicit=false "scripts/Inventory$tag.lean" 2>&1 | tee "logs/inventory/$tag.log"
  gzip -cn "logs/inventory/$tag.jsonl" > "logs/inventory/$tag.jsonl.gz"
done
