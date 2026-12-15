import OAI.NumberTheory.Jacobsthal.Main

open Lean OAI.Erdos970 OAI.Erdos970.Erdos970Final

#print NumberTheoryLean.Targets.IsJacobsthalBound
#print NumberTheoryLean.Targets.JacobsthalQuadratic
#print NumberTheoryLean.Targets.JacobsthalIteratedLog
#print source_root_survivor_lower
#print axioms source_root_survivor_lower
#print erdos_970_quadratic
#print axioms erdos_970_quadratic
#print erdos_970_iterated_log
#print axioms erdos_970_iterated_log

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``source_root_survivor_lower, ``erdos_970_quadratic, ``erdos_970_iterated_log] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo "上游三项定理公理检查通过"
