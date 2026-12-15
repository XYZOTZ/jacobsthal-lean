import JacobsthalResearch.ScaledResult

open Lean JacobsthalResearch JacobsthalResearch.Scaled
open OAI.Erdos970

#print NumberTheoryLean.Targets.IsJacobsthalBound
#print validLengths
#print j
#print values
#print h
#print Scale
#print CriticalLower
#print ErdosInverseBoxHeight.sourceY
#print ErdosCorrectionLimit.sourceRootNode
#print Erdos970Final.scaled_survivor_error
#print axioms Erdos970Final.scaled_survivor_error
#print ErdosSourceReferenceMargin.root_sourceReference_tendsto
#print axioms ErdosSourceReferenceMargin.root_sourceReference_tendsto
#print EulerUpper.meanCost_upper
#print axioms EulerUpper.meanCost_upper
#print critical_of_normalized
#print axioms critical_of_normalized
#print uniform_error
#print axioms uniform_error
#print scaled_critical
#print axioms scaled_critical
#print positive_margin
#print axioms positive_margin
#print critical_06426
#print axioms critical_06426
#print jacobsthal_06426
#print axioms jacobsthal_06426
#print h_06426
#print axioms h_06426

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``uniform_error, ``scaled_critical, ``critical_06426, ``jacobsthal_06426, ``h_06426] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo "原分界推广公理检查通过"
