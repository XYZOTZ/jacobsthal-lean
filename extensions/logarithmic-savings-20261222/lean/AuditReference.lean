import ErrorDerivative
import ActualGain
import FullCancellation

open Lean in
run_cmd do
  let ts := [``JacobsthalQueue.Flow.even_der,``JacobsthalQueue.Flow.odd_der_inside,``JacobsthalQueue.Flow.odd_der_outside,``JacobsthalQueue.Flow.scaled_ref_der,``JacobsthalQueue.Flow.even_error_der,``JacobsthalQueue.Flow.odd_error_der_inside,``JacobsthalQueue.Flow.odd_error_der_outside,``JacobsthalQueue.Fixed.true_initial,``JacobsthalQueue.Flow.uniform_exp_envelope,``JacobsthalQueue.Fixed.kernels_nonneg,``JacobsthalQueue.Fixed.actual_gain_of_identification,``JacobsthalQueue.Fixed.shift_real,``JacobsthalQueue.Fixed.cancel_four,``JacobsthalQueue.Fixed.flow_residual,``JacobsthalQueue.Fixed.clipped_residual,``JacobsthalQueue.Fixed.ref_residual,``JacobsthalQueue.Fixed.weighted_residual_integrable,``JacobsthalQueue.Fixed.cancel_four_of_decay]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for nm in ts do
    let xs ← collectAxioms nm
    logInfo m!"{nm}: {xs}"
    for a in xs do
      unless allowed.contains a do throwError "unexpected axiom {a}, in {nm}"
  logInfo m!"{ts.length} named declarations passed the explicit dependency audit"