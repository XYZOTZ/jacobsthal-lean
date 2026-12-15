import OAI.NumberTheory.Jacobsthal.Conclusions.IteratedLogModel
import OAI.NumberTheory.Jacobsthal.Conclusions.JacobsthalFinite

open OAI.Erdos970.NumberTheoryLean

-- 只检查上游定义和已有的有限界。此处没有引入新筛法的假设。
#print Targets.IsJacobsthalBound
#print axioms Targets.IsJacobsthalBound
#print Targets.JacobsthalIteratedLog
#print axioms Targets.JacobsthalIteratedLog
#print JacobsthalFinite.factorial_isJacobsthalBound
#print axioms JacobsthalFinite.factorial_isJacobsthalBound
#print JacobsthalFinite.exists_isJacobsthalBound
#print axioms JacobsthalFinite.exists_isJacobsthalBound

-- 检查结果只用于审计，不作为任何定理的证明。
open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``Targets.IsJacobsthalBound, ``Targets.JacobsthalIteratedLog,
      ``JacobsthalFinite.factorial_isJacobsthalBound,
      ``JacobsthalFinite.exists_isJacobsthalBound] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
