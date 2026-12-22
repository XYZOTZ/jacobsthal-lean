import FlowBrackets

open Lean in
run_cmd do
  let ts := [``JacobsthalQueue.Flow.moment,``JacobsthalQueue.Flow.flat_cont,``JacobsthalQueue.Flow.flat_step,``JacobsthalQueue.Flow.freeze_cont,``JacobsthalQueue.Flow.freeze_at,``JacobsthalQueue.Flow.deep_tail,``JacobsthalQueue.Flow.diagonal_tail,``JacobsthalQueue.Flow.compare_flat,``JacobsthalQueue.Flow.odd_le_one,``JacobsthalQueue.Flow.even_lower,``JacobsthalQueue.Flow.odd_boundary]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for nm in ts do
    let xs ← collectAxioms nm
    logInfo m!"{nm}: {xs}"
    for a in xs do
      unless allowed.contains a do throwError "unexpected axiom {a}, in {nm}"
  logInfo m!"{ts.length} named declarations passed the explicit dependency audit"