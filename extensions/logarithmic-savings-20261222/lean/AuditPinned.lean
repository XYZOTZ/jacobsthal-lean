import PinnedDecay

open Lean in
run_cmd do
  let ts := [``JacobsthalQueue.Fixed.pinned_initial_area,``JacobsthalQueue.Fixed.pinned_even_error_der,``JacobsthalQueue.Fixed.pinned_odd_error_inside,``JacobsthalQueue.Fixed.pinned_odd_error_outside,``JacobsthalQueue.Fixed.pinned_four_cancel,``JacobsthalQueue.Fixed.pinned_gain_of_leibniz]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for nm in ts do
    let xs ← collectAxioms nm
    logInfo m!"{nm}: {xs}"
    for a in xs do
      unless allowed.contains a do throwError "unexpected axiom {a}, in {nm}"
  logInfo m!"{ts.length} named declarations passed the explicit dependency audit"