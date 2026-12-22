import StrongTransfer226
import FixedPowers212
import CanonicalStrong
open Lean in
run_cmd do
  let ts := [``JacobsthalResearch.Sieve.Lower212, ``JacobsthalResearch.Sieve.all_critical_of_lower212,
    ``JacobsthalResearch.Sieve.fixed_power_of_lower212, ``JacobsthalQueue.j970_eq_pinned,
    ``JacobsthalQueue.h970_eq_pinned, ``JacobsthalQueue.pinned_square_of_rows,
    ``JacobsthalQueue.squareLength, ``JacobsthalQueue.squareRate, ``JacobsthalQueue.square_length_bounds,
    ``JacobsthalQueue.square_log_gap, ``JacobsthalQueue.square_slope_scale, ``JacobsthalQueue.full_square_deletion,
    ``JacobsthalQueue.SquareSurplus, ``JacobsthalQueue.square_of_surplus, ``JacobsthalQueue.Lower226,
    ``JacobsthalQueue.square_growth, ``JacobsthalQueue.square_benchmark,
    ``JacobsthalQueue.surplus_of_lower226, ``JacobsthalQueue.strong_of_lower226]
  let allowed := [``propext,``Classical.choice,``Quot.sound]
  for nm in ts do
    let xs ← collectAxioms nm
    logInfo m!"{nm}: {xs}"
    for a in xs do
      unless allowed.contains a do throwError "unexpected axiom {a} in {nm}"
  logInfo m!"{ts.length} named declarations passed the explicit dependency audit"
