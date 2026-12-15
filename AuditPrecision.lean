import JacobsthalResearch.Supplement

open Lean JacobsthalResearch
open JacobsthalResearch.Precision

#print coefficient
#print boundaryI
#print meanCost
#print Precision.c₆
#print Precision.c₈
#print Precision.corrected
#print Precision.slope
#print Precision.c₆_deriv
#print axioms Precision.c₆_deriv
#print Precision.c₈_deriv
#print axioms Precision.c₈_deriv
#print Precision.step₆_deriv
#print axioms Precision.step₆_deriv
#print Precision.step₈_deriv
#print axioms Precision.step₈_deriv
#print Precision.step₆_nonpos
#print axioms Precision.step₆_nonpos
#print Precision.step₈_nonneg
#print axioms Precision.step₈_nonneg
#print Precision.difference
#print axioms Precision.difference
#print Precision.corrected_limit
#print axioms Precision.corrected_limit
#print Precision.euler_interval
#print axioms Precision.euler_interval
#print Precision.log_two
#print axioms Precision.log_two
#print Precision.log_chosen
#print axioms Precision.log_chosen
#print Precision.log_near_peak
#print axioms Precision.log_near_peak
#print Precision.gamma
#print axioms Precision.gamma
#print Precision.exp_gamma
#print axioms Precision.exp_gamma
#print Precision.cost
#print axioms Precision.cost
#print Precision.integral_chosen
#print axioms Precision.integral_chosen
#print Precision.integral_two
#print axioms Precision.integral_two
#print Precision.integral_near_peak
#print axioms Precision.integral_near_peak
#print Precision.section147_table
#print axioms Precision.section147_table
#print Precision.K_near_peak
#print axioms Precision.K_near_peak
#print Precision.adjusted_deriv
#print axioms Precision.adjusted_deriv
#print Precision.adjustedSlope_deriv
#print axioms Precision.adjustedSlope_deriv
#print Precision.anti_slope
#print axioms Precision.anti_slope
#print Precision.slope_interval
#print axioms Precision.slope_interval
#print Precision.quadratic_envelope
#print axioms Precision.quadratic_envelope
#print Precision.slope_near_peak
#print axioms Precision.slope_near_peak
#print Precision.maximizer
#print axioms Precision.maximizer
#print Precision.optimal_ceiling
#print axioms Precision.optimal_ceiling
#print Precision.refined_power
#print axioms Precision.refined_power
#print Precision.refined_intervals
#print axioms Precision.refined_intervals
#print Precision.refined_coverage
#print axioms Precision.refined_coverage

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``Precision.c₆_deriv,
    ``Precision.c₈_deriv,
    ``Precision.step₆_deriv,
    ``Precision.step₈_deriv,
    ``Precision.step₆_nonpos,
    ``Precision.step₈_nonneg,
    ``Precision.difference,
    ``Precision.corrected_limit,
    ``Precision.euler_interval,
    ``Precision.log_two,
    ``Precision.log_chosen,
    ``Precision.log_near_peak,
    ``Precision.gamma,
    ``Precision.exp_gamma,
    ``Precision.cost,
    ``Precision.integral_chosen,
    ``Precision.integral_two,
    ``Precision.integral_near_peak,
    ``Precision.section147_table,
    ``Precision.K_near_peak,
    ``Precision.adjusted_deriv,
    ``Precision.adjustedSlope_deriv,
    ``Precision.anti_slope,
    ``Precision.slope_interval,
    ``Precision.quadratic_envelope,
    ``Precision.slope_near_peak,
    ``Precision.maximizer,
    ``Precision.optimal_ceiling,
    ``Precision.refined_power,
    ``Precision.refined_intervals,
    ``Precision.refined_coverage]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
