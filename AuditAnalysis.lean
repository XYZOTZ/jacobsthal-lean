import JacobsthalResearch.Family
import JacobsthalResearch.Normalization
import JacobsthalResearch.EulerUpper

open Lean JacobsthalResearch
open JacobsthalResearch.Occupation

#print stripSection
#print basePayoff
#print average
#print Family
#print total
#print EulerUpper.gamma_upper
#print axioms EulerUpper.gamma_upper
#print EulerUpper.exp_gamma_upper
#print axioms EulerUpper.exp_gamma_upper
#print EulerUpper.meanCost_upper
#print axioms EulerUpper.meanCost_upper
#print critical_of_normalized
#print axioms critical_of_normalized
#print base_integrals
#print axioms base_integrals
#print strip_integral
#print axioms strip_integral
#print average_radial
#print axioms average_radial
#print base_average
#print axioms base_average
#print loss_average
#print axioms loss_average
#print upper_at_node
#print axioms upper_at_node
#print sum_le_upper
#print axioms sum_le_upper
#print Family.loss_limit
#print axioms Family.loss_limit
#print Family.base_limit
#print axioms Family.base_limit
#print Family.correction_limit
#print axioms Family.correction_limit

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``EulerUpper.gamma_upper,
    ``EulerUpper.exp_gamma_upper,
    ``EulerUpper.meanCost_upper,
    ``critical_of_normalized,
    ``base_integrals,
    ``strip_integral,
    ``average_radial,
    ``base_average,
    ``loss_average,
    ``upper_at_node,
    ``sum_le_upper,
    ``Family.loss_limit,
    ``Family.base_limit,
    ``Family.correction_limit]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
