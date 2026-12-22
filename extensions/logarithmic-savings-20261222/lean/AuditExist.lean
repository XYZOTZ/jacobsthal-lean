import FixedPointFlow

open Lean in
run_cmd do
  let ts := [``JacobsthalQueue.Flow.kernel_cont,``JacobsthalQueue.Flow.smooth_cont,``JacobsthalQueue.Flow.threshold_cut,``JacobsthalQueue.Flow.extend_step,``JacobsthalQueue.Flow.continuous_section,``JacobsthalQueue.Flow.clip_in,``JacobsthalQueue.Flow.clip_eq,``JacobsthalQueue.Flow.lift_cont,``JacobsthalQueue.Flow.mapped_cont,``JacobsthalQueue.Flow.part_dist,``JacobsthalQueue.Flow.mapped_change,``JacobsthalQueue.Flow.mapped_zero,``JacobsthalQueue.Flow.half_contract,``JacobsthalQueue.Flow.exists_flow]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for nm in ts do
    let xs ← collectAxioms nm
    logInfo m!"{nm}: {xs}"
    for a in xs do
      unless allowed.contains a do throwError "unexpected axiom {a}, in {nm}"
  logInfo m!"{ts.length} named declarations passed the explicit dependency audit"