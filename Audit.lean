import JacobsthalResearch.Semantics
import JacobsthalResearch.Coefficient
import JacobsthalResearch.Transfer
import JacobsthalResearch.Coverage
import JacobsthalResearch.FixedGate
import JacobsthalResearch.Terminal
import JacobsthalResearch.Scale
import JacobsthalResearch.CostMass

open Lean JacobsthalResearch

#print OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound
#print ImprovedJacobsthal
#print validLengths
#print j
#print values
#print h
#print criticalLength
#print CriticalLower
#print Covered
#print meanCost
#print boundaryI
#print coefficient
#print Scale
#print Gate
#print ShortGate
#print refinedChild
#print refinedPath
#print refinedPrefixes
#print polynomial
#print boundaryLoss

#print j_isLeast
#print axioms j_isLeast
#print h_isGreatest
#print axioms h_isGreatest
#print bound_iff_h_le
#print axioms bound_iff_h_le
#print improved_iff_h
#print axioms improved_iff_h
#print correctedHarmonic_le_gamma
#print axioms correctedHarmonic_le_gamma
#print gamma_lower
#print axioms gamma_lower
#print exp_gamma_lower
#print axioms exp_gamma_lower
#print fixed_parameters
#print axioms fixed_parameters
#print fixed_margin
#print axioms fixed_margin
#print critical_length_bounds
#print axioms critical_length_bounds
#print critical_deletion
#print axioms critical_deletion
#print deletion_separation
#print axioms deletion_separation
#print jacobsthal_of_critical
#print axioms jacobsthal_of_critical
#print improved_of_critical
#print axioms improved_of_critical
#print cover_length_lt
#print axioms cover_length_lt
#print critical_three_halves
#print axioms critical_three_halves
#print critical_log_error
#print axioms critical_log_error
#print critical_ratio
#print axioms critical_ratio
#print no_two_further_steps
#print axioms no_two_further_steps
#print boundaryLoss_eq
#print axioms boundaryLoss_eq
#print coefficient_from_loss
#print axioms coefficient_from_loss
#print refined_recurrence
#print axioms refined_recurrence
#print excluded_polynomial
#print axioms excluded_polynomial
#print uniform_source_prime_sum
#print axioms uniform_source_prime_sum
#print sum_gate_bound
#print axioms sum_gate_bound
#print gate_comparison
#print axioms gate_comparison

#print restrictedValue
#print signedSum
#print restricted_residual
#print axioms restricted_residual
#print benchmark_residual
#print axioms benchmark_residual
#print restricted_decomposition
#print axioms restricted_decomposition

#print DickmanIntegral.transform_ode
#print axioms DickmanIntegral.transform_ode
#print DickmanIntegral.paired_one
#print axioms DickmanIntegral.paired_one
#print DickmanIntegral.rho_integral_exact
#print axioms DickmanIntegral.rho_integral_exact
#print Cost.weighted_total
#print axioms Cost.weighted_total
#print Cost.costMass_eq
#print axioms Cost.costMass_eq

-- 同时核查上述声明引用的本项目辅助定理。
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (decl, info) in env.constants do
    if (`JacobsthalResearch).isPrefixOf decl && info.isTheorem then
      let axs ← collectAxioms decl
      for ax in axs do
        unless allowed.contains ax do
          throwError "{decl} 依赖未许可的公理 {ax}"
      count := count + 1
  if count == 0 then throwError "未找到本项目定理"
  logInfo m!"检查通过，共 {count} 项定理声明（含 Lean 自动生成的定理）"
