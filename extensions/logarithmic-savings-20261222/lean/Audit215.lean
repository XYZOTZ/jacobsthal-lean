import Pinned215

open Lean in
run_cmd do
  let ts := [``JacobsthalQueue.Fixed.finite_cut_estimate,``JacobsthalQueue.Fixed.finite_cut_integral_deriv,``JacobsthalQueue.Fixed.aligned_envelope,``JacobsthalQueue.Fixed.cutE,``JacobsthalQueue.Fixed.cutO,``JacobsthalQueue.Fixed.derivE,``JacobsthalQueue.Fixed.derivO,``JacobsthalQueue.Fixed.RefODE,``JacobsthalQueue.Fixed.weights_der,``JacobsthalQueue.Fixed.deriv_cutE,``JacobsthalQueue.Fixed.deriv_cutO,``JacobsthalQueue.Fixed.cut_even_eq,``JacobsthalQueue.Fixed.cut_odd_eq,``JacobsthalQueue.Fixed.quadrant,``JacobsthalQueue.Fixed.cut_joint_cont,``JacobsthalQueue.Fixed.PointWindow,``JacobsthalQueue.Fixed.four_point_bounds,``JacobsthalQueue.Fixed.dens,``JacobsthalQueue.Fixed.rateD,``JacobsthalQueue.Fixed.rate_meas,``JacobsthalQueue.Fixed.strip_majorant,``JacobsthalQueue.Fixed.differentiable_half_integral,``JacobsthalQueue.Fixed.half_integral_cont,``JacobsthalQueue.Fixed.restrict_cut,``JacobsthalQueue.Fixed.area_two_halves,``JacobsthalQueue.Fixed.area_cont,``JacobsthalQueue.Fixed.two_rates_eq,``JacobsthalQueue.Fixed.weight_terms,``JacobsthalQueue.Fixed.moving_area_hasDerivAt,``JacobsthalQueue.Fixed.increase_on_interval,``JacobsthalQueue.Fixed.primFloor_deriv,``JacobsthalQueue.Fixed.continuous_gain_comparison,``JacobsthalQueue.Fixed.sieveRef,``JacobsthalQueue.Fixed.sieveRef_reg,``JacobsthalQueue.Fixed.sieveRef_decay,``JacobsthalQueue.Fixed.full_pinned_gain,``JacobsthalQueue.Fixed.exists_pinned_gain]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for nm in ts do
    let xs ← collectAxioms nm
    logInfo m!"{nm}: {xs}"
    for a in xs do
      unless allowed.contains a do throwError "unexpected axiom {a} in {nm}"
  logInfo m!"{ts.length} named declarations passed the explicit dependency audit"
