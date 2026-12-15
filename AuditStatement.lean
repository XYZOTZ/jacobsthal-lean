import JacobsthalResearch.Statement

open Lean JacobsthalResearch


#print OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound
#print ImprovedJacobsthal
#print validLengths
#print j
#print values
#print h
#print improved_jacobsthal
#print axioms improved_jacobsthal
#print h_017535
#print axioms h_017535
#print all_integer_intervals
#print axioms all_integer_intervals
#print jacobsthal_isBigO
#print axioms jacobsthal_isBigO
#print coverage_217535
#print axioms coverage_217535

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``improved_jacobsthal,
    ``h_017535,
    ``all_integer_intervals,
    ``jacobsthal_isBigO,
    ``coverage_217535]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
