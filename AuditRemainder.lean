import JacobsthalResearch.SharpRemainder

open Lean JacobsthalResearch
open JacobsthalResearch.Paper

#print Paper.gap
#print Paper.signedDifference
#print Sieve.model_shift_real
#print axioms Sieve.model_shift_real
#print Sieve.reference_gain_real
#print axioms Sieve.reference_gain_real
#print Paper.gap_eq
#print axioms Paper.gap_eq
#print Paper.remainder_eventually
#print axioms Paper.remainder_eventually
#print Paper.remainder_uniform
#print axioms Paper.remainder_uniform
#print Paper.expansion_real
#print axioms Paper.expansion_real
#print Paper.strong_lemma200
#print axioms Paper.strong_lemma200
#print Paper.gap_pos
#print axioms Paper.gap_pos
#print Paper.lemma200_zero
#print axioms Paper.lemma200_zero

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``Sieve.model_shift_real,
    ``Sieve.reference_gain_real,
    ``Paper.gap_eq,
    ``Paper.remainder_eventually,
    ``Paper.remainder_uniform,
    ``Paper.expansion_real,
    ``Paper.strong_lemma200,
    ``Paper.gap_pos,
    ``Paper.lemma200_zero]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
