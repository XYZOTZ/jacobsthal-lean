import JacobsthalResearch.MovingUniform

open Lean JacobsthalResearch
open JacobsthalResearch.Moving

#print Moving.N
#print Moving.s
#print Moving.r
#print Moving.root
#print Moving.error
#print Moving.gain
#print Moving.rounding
#print Moving.node
#print Moving.referenceGain
#print Moving.signedDifference
#print Moving.comparison
#print Moving.length_above
#print axioms Moving.length_above
#print Moving.floor_log
#print axioms Moving.floor_log
#print Moving.floor_growth
#print axioms Moving.floor_growth
#print Moving.floor_shift
#print axioms Moving.floor_shift
#print Moving.fine_scale
#print axioms Moving.fine_scale
#print Moving.count_bound
#print axioms Moving.count_bound
#print Moving.count_ratio
#print axioms Moving.count_ratio
#print Moving.model_mvt
#print axioms Moving.model_mvt
#print Moving.model_difference
#print axioms Moving.model_difference
#print Moving.rounding_limit
#print axioms Moving.rounding_limit
#print Moving.gain_compare
#print axioms Moving.gain_compare
#print Moving.gain_bound
#print axioms Moving.gain_bound
#print Moving.theorem199
#print axioms Moving.theorem199
#print Moving.family
#print axioms Moving.family
#print Moving.raw_eq
#print axioms Moving.raw_eq
#print Moving.raw_limit
#print axioms Moving.raw_limit
#print Moving.expansion
#print axioms Moving.expansion
#print Moving.ratio_identity
#print axioms Moving.ratio_identity
#print Moving.ratio_limit
#print axioms Moving.ratio_limit
#print Moving.model_shift
#print axioms Moving.model_shift
#print Moving.reference_limit
#print axioms Moving.reference_limit
#print Moving.gain_difference
#print axioms Moving.gain_difference
#print Moving.remainder
#print axioms Moving.remainder
#print Moving.lemma200
#print axioms Moving.lemma200
#print Moving.uniform_compact
#print axioms Moving.uniform_compact
#print Moving.theorem199_uniform
#print axioms Moving.theorem199_uniform
#print Moving.comparison_eventually
#print axioms Moving.comparison_eventually
#print Moving.lemma200_uniform
#print axioms Moving.lemma200_uniform
#print Moving.lemma200_interval
#print axioms Moving.lemma200_interval
#print Moving.nat_inputs
#print axioms Moving.nat_inputs
#print Moving.positive_length
#print axioms Moving.positive_length
#print Moving.recover_theorem199
#print axioms Moving.recover_theorem199
#print Moving.recover_lemma200
#print axioms Moving.recover_lemma200

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``Moving.length_above,
    ``Moving.floor_log,
    ``Moving.floor_growth,
    ``Moving.floor_shift,
    ``Moving.fine_scale,
    ``Moving.count_bound,
    ``Moving.count_ratio,
    ``Moving.model_mvt,
    ``Moving.model_difference,
    ``Moving.rounding_limit,
    ``Moving.gain_compare,
    ``Moving.gain_bound,
    ``Moving.theorem199,
    ``Moving.family,
    ``Moving.raw_eq,
    ``Moving.raw_limit,
    ``Moving.expansion,
    ``Moving.ratio_identity,
    ``Moving.ratio_limit,
    ``Moving.model_shift,
    ``Moving.reference_limit,
    ``Moving.gain_difference,
    ``Moving.remainder,
    ``Moving.lemma200,
    ``Moving.uniform_compact,
    ``Moving.theorem199_uniform,
    ``Moving.comparison_eventually,
    ``Moving.lemma200_uniform,
    ``Moving.lemma200_interval,
    ``Moving.nat_inputs,
    ``Moving.positive_length,
    ``Moving.recover_theorem199,
    ``Moving.recover_lemma200]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
