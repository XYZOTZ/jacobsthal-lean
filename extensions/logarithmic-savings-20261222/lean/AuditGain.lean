import FlowSummary

open Lean in
run_cmd do
  let ts := [``JacobsthalQueue.Fixed.shift_one,``JacobsthalQueue.Fixed.translated_gain,``JacobsthalQueue.Fixed.area_lower,``JacobsthalQueue.Flow.exp_envelope,``JacobsthalQueue.Fixed.absTail_of_flow,``JacobsthalQueue.Fixed.area_lower_of_flow,``JacobsthalQueue.Fixed.exists_unconditional_area_gain,``JacobsthalQueue.Fixed.gain_from_kernels]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for nm in ts do
    let xs ← collectAxioms nm
    logInfo m!"{nm}: {xs}"
    for a in xs do
      unless allowed.contains a do throwError "unexpected axiom {a}, in {nm}"
  logInfo m!"{ts.length} named declarations passed the explicit dependency audit"