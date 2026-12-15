import JacobsthalResearch.DistanceResults

open Lean JacobsthalResearch
open JacobsthalResearch.Distance

#print W
#print potential
#print density
#print Distance.error
#print envelope
#print cut
#print Distance.count
#print score
#print Compatible
#print automatic
#print automaticSet
#print choices
#print best
#print M
#print L
#print T_M
#print T_L
#print Distance.main
#print upper
#print potential_deriv
#print axioms potential_deriv
#print density_deriv
#print axioms density_deriv
#print affine_log
#print axioms affine_log
#print density_eventually
#print axioms density_eventually
#print good_eventually
#print axioms good_eventually
#print Good.potential_step
#print axioms Good.potential_step
#print Good.potential_mono
#print axioms Good.potential_mono
#print log_gap
#print axioms log_gap
#print denominator_gap
#print axioms denominator_gap
#print sqrt_error
#print axioms sqrt_error
#print compare_bound
#print axioms compare_bound
#print prefix_bound
#print axioms prefix_bound
#print score_step
#print axioms score_step
#print Good.envelope_step
#print axioms Good.envelope_step
#print sum_by_parts
#print axioms sum_by_parts
#print score_bound
#print axioms score_bound
#print potential_sub
#print axioms potential_sub
#print score_217535
#print axioms score_217535
#print Compatible.sparse
#print axioms Compatible.sparse
#print Compatible.mono
#print axioms Compatible.mono
#print sparse_iff_compatible
#print axioms sparse_iff_compatible
#print compatible_iff_coprime
#print axioms compatible_iff_coprime
#print automatic_subset
#print axioms automatic_subset
#print automatic_compatible
#print axioms automatic_compatible
#print mem_choices
#print axioms mem_choices
#print best_attained
#print axioms best_attained
#print score_le_best
#print axioms score_le_best
#print M_attained
#print axioms M_attained
#print T_M_attained
#print axioms T_M_attained
#print M_le_T_M
#print axioms M_le_T_M
#print T_M_isGreatest
#print axioms T_M_isGreatest
#print L_le_T_L
#print axioms L_le_T_L
#print T_L_isGreatest
#print axioms T_L_isGreatest
#print L_le_M
#print axioms L_le_M
#print T_L_le_T_M
#print axioms T_L_le_T_M
#print M_difference
#print axioms M_difference
#print L_difference
#print axioms L_difference
#print T_M_difference
#print axioms T_M_difference
#print T_L_difference
#print axioms T_L_difference
#print theorem201
#print axioms theorem201
#print increments
#print axioms increments
#print integer_increments
#print axioms integer_increments
#print power_main
#print axioms power_main
#print theorem201_power
#print axioms theorem201_power

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``potential_deriv,
    ``density_deriv,
    ``affine_log,
    ``density_eventually,
    ``good_eventually,
    ``Good.potential_step,
    ``Good.potential_mono,
    ``log_gap,
    ``denominator_gap,
    ``sqrt_error,
    ``compare_bound,
    ``prefix_bound,
    ``score_step,
    ``Good.envelope_step,
    ``sum_by_parts,
    ``score_bound,
    ``potential_sub,
    ``score_217535,
    ``Compatible.sparse,
    ``Compatible.mono,
    ``sparse_iff_compatible,
    ``compatible_iff_coprime,
    ``automatic_subset,
    ``automatic_compatible,
    ``mem_choices,
    ``best_attained,
    ``score_le_best,
    ``M_attained,
    ``T_M_attained,
    ``M_le_T_M,
    ``T_M_isGreatest,
    ``L_le_T_L,
    ``T_L_isGreatest,
    ``L_le_M,
    ``T_L_le_T_M,
    ``M_difference,
    ``L_difference,
    ``T_M_difference,
    ``T_L_difference,
    ``theorem201,
    ``increments,
    ``integer_increments,
    ``power_main,
    ``theorem201_power]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
