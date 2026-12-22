#!/bin/bash
set -euo pipefail
delta="$(cd -- "$(dirname -- "$0")" && pwd)"
: "${1:?Usage: bash verify-delta.sh /path/to/already-restored/scratch/jacobsthal-lean-9710e2a}"
cd "$1"
test -e JacobsthalResearch/Semantics.lean
test -x .local/lean-4.34.1-linux/bin/lean
export PATH="$PWD/.local/lean-4.34.1-linux/bin:$PATH" LEAN_NUM_THREADS=2 OMP_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1 MATHLIB_CACHE_DIR="$PWD/.local/cache"
lean --version
python3 -B scripts/check_sources.py
if [[ ! -f .local/generated/JacobsthalGeneral/Conclusions/SourceRootCompletion.lean ]]; then python3 -B scripts/general.py; fi
lake build +JacobsthalResearch.GeneralTransfer +JacobsthalResearch.FineCertificates +OAI.NumberTheory.Jacobsthal.Estimates.StandardBoundaryCoefficient +OAI.NumberTheory.Jacobsthal.Analysis.WeightFutureIntegrals
mods=(CriticalScales ExactConstant PathAccounting StrictThreshold FiniteSurvivor BenchmarkSlope SieveTransfer FixedGain158 FlowContraction FlowOrder FixedPrefix GainAE SmoothFlow FixedPointFlow FlowTail FlowBrackets WeightedShift AreaGain FlowEnvelope AbsoluteGain FlowSummary FlowDerivative ErrorDerivative InitialArea UniformTail ActualGain AreaCancellation WeightTails FullCancellation PinnedReference PinnedDecay FiniteCutLipschitz FiniteCutIntegral AlignedEnvelope LocalLeibniz CutContinuity PointBounds ImproperLeibniz MovingArea RateIntegration ReadyGain Pinned215 SquareLengths SquareDeletion StrongTransfer226 CanonicalStrong FixedPowers212 SampleKernel SampleLaw SampleVariance SampleTest PrimeSampling PrimeCell170 PinnedCell170 SignedCell170 SieveMesh170)
objs=.lake/build/lib/lean
mkdir -p "$objs"
for m in "${mods[@]}"; do
  lake env lean -R "$delta" -DautoImplicit=false -o "$objs/$m.olean" "$delta/$m.lean"
done
for a in AuditJac AuditExtra AuditExist AuditTail AuditGain AuditReference AuditPinned Audit215 AuditTransfer226 AuditSampling AuditCell; do
  lake env lean -R "$delta" -DautoImplicit=false "$delta/$a.lean"
done
for m in "${mods[@]}"; do lake env leanchecker -v "$m"; done
