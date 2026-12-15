import JacobsthalResearch.GeneralTransfer

open Lean JacobsthalResearch
open JacobsthalResearch.Sieve

#print ImprovedJacobsthal
#print criticalLength
#print CriticalLower
#print Covered
#print h
#print j
#print values
#print validLengths
#print critical_log_gap
#print axioms critical_log_gap
#print critical_growth
#print axioms critical_growth
#print critical_benchmark
#print axioms critical_benchmark
#print critical_survivors
#print axioms critical_survivors
#print critical_of_coefficient
#print axioms critical_of_coefficient
#print cover_of_coefficient
#print axioms cover_of_coefficient
#print h_power
#print axioms h_power
#print corollary203
#print axioms corollary203
#print h_power_01753501
#print axioms h_power_01753501

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``critical_log_gap,
    ``critical_growth,
    ``critical_benchmark,
    ``critical_survivors,
    ``critical_of_coefficient,
    ``cover_of_coefficient,
    ``h_power,
    ``corollary203,
    ``h_power_01753501]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
