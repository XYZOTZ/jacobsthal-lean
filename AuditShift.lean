import JacobsthalResearch.ShiftedResult

open Lean JacobsthalResearch
open JacobsthalResearch.Occupation JacobsthalResearch.Shifted
open OAI.Erdos970

#print NumberTheoryLean.Targets.IsJacobsthalBound
#print ImprovedJacobsthal
#print validLengths
#print j
#print values
#print h
#print CriticalLower
#print Covered
#print Scale
#print Gate
#print refinedChild
#print polynomial
#print Family
#print mainTerm
#print coefficient
#print meanCost
#print boundaryI
#print h_isGreatest
#print axioms h_isGreatest
#print bound_iff_h_le
#print axioms bound_iff_h_le
#print improved_iff_h
#print axioms improved_iff_h
#print Cost.costMass_eq
#print axioms Cost.costMass_eq
#print fixed_margin
#print axioms fixed_margin
#print restricted_decomposition
#print axioms restricted_decomposition
#print Family.correction_limit
#print axioms Family.correction_limit
#print Family.residual_limit
#print axioms Family.residual_limit
#print reference_error_eq
#print axioms reference_error_eq
#print Family.reference_limit
#print axioms Family.reference_limit
#print Erdos970Final.scaled_survivor_error
#print axioms Erdos970Final.scaled_survivor_error
#print root_family
#print axioms root_family
#print error_at_root
#print axioms error_at_root
#print main_limit
#print axioms main_limit
#print uniform_error
#print axioms uniform_error
#print critical
#print axioms critical
#print critical_217535
#print axioms critical_217535
#print jacobsthal_of_critical
#print axioms jacobsthal_of_critical
#print improved_jacobsthal
#print axioms improved_jacobsthal
#print h_017535
#print axioms h_017535
#print coverage_217535
#print axioms coverage_217535

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``h_isGreatest,
    ``bound_iff_h_le,
    ``improved_iff_h,
    ``Cost.costMass_eq,
    ``fixed_margin,
    ``restricted_decomposition,
    ``Family.correction_limit,
    ``Family.residual_limit,
    ``reference_error_eq,
    ``Family.reference_limit,
    ``Erdos970Final.scaled_survivor_error,
    ``root_family,
    ``error_at_root,
    ``main_limit,
    ``uniform_error,
    ``critical,
    ``critical_217535,
    ``jacobsthal_of_critical,
    ``improved_jacobsthal,
    ``h_017535,
    ``coverage_217535]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
