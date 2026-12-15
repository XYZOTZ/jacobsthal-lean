import JacobsthalResearch.OddVisit
import JacobsthalResearch.SieveAnalysis

open Lean JacobsthalResearch
open JacobsthalResearch.Visit
open JacobsthalResearch.Sieve

#print Gate
#print ArithmeticGate
#print Window
#print Sieve.survivors
#print N
#print V
#print w
#print B
#print s
#print r
#print P
#print model
#print Expansion
#print UniformComparison
#print coefficient_two
#print axioms coefficient_two
#print coefficient_deriv
#print axioms coefficient_deriv
#print coefficient_antitone
#print axioms coefficient_antitone
#print coefficient_truncate
#print axioms coefficient_truncate
#print length_bounds
#print axioms length_bounds
#print boundedLength_eq
#print axioms boundedLength_eq
#print odd_hit_limit
#print axioms odd_hit_limit
#print odd_closed_nohit_le_failure
#print axioms odd_closed_nohit_le_failure
#print wait_tail
#print axioms wait_tail
#print odd_hit_failure
#print axioms odd_hit_failure
#print moving_missing_visit
#print axioms moving_missing_visit
#print Sieve.mem_survivors
#print axioms Sieve.mem_survivors
#print V_eq
#print axioms V_eq
#print V_log
#print axioms V_log
#print w_tendsto
#print axioms w_tendsto
#print B_tendsto
#print axioms B_tendsto
#print model_deriv
#print axioms model_deriv
#print moving_slope
#print axioms moving_slope
#print model_shift
#print axioms model_shift
#print small_product_limit
#print axioms small_product_limit
#print large_product_limit
#print axioms large_product_limit

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``coefficient_two,
    ``coefficient_deriv,
    ``coefficient_antitone,
    ``coefficient_truncate,
    ``length_bounds,
    ``boundedLength_eq,
    ``odd_hit_limit,
    ``odd_closed_nohit_le_failure,
    ``wait_tail,
    ``odd_hit_failure,
    ``moving_missing_visit,
    ``Sieve.mem_survivors,
    ``V_eq,
    ``V_log,
    ``w_tendsto,
    ``B_tendsto,
    ``model_deriv,
    ``moving_slope,
    ``model_shift,
    ``small_product_limit,
    ``large_product_limit]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
