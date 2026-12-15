import JacobsthalResearch.GeneralResults

open Lean JacobsthalResearch
open JacobsthalResearch.Sieve

#print Gate
#print coefficient
#print meanCost
#print boundaryI
#print f₀
#print Sieve.s
#print Sieve.r
#print Sieve.w
#print Sieve.B
#print Sieve.P
#print Sieve.N
#print Sieve.V
#print Sieve.survivors
#print model
#print OAI.Erdos970.NumberTheoryLean.FinitePathGeometry.weight
#print σ
#print d
#print rate
#print Growth
#print Expansion
#print UniformComparison
#print bounds
#print referenceGain
#print gain
#print floor_square_growth
#print axioms floor_square_growth
#print uniform_of_functions
#print axioms uniform_of_functions
#print all_sequences
#print axioms all_sequences
#print general_family
#print axioms general_family
#print raw_eq
#print axioms raw_eq
#print Occupation.Family.correction_limit
#print axioms Occupation.Family.correction_limit
#print Occupation.Family.reference_limit
#print axioms Occupation.Family.reference_limit
#print raw_limit
#print axioms raw_limit
#print OAI.Erdos970.NumberTheoryLean.ContinuousOccupationIdentification.startResponse_odd
#print axioms OAI.Erdos970.NumberTheoryLean.ContinuousOccupationIdentification.startResponse_odd
#print OAI.Erdos970.NumberTheoryLean.LiteralCountErrorLedger.oriented_stopped_bound
#print axioms OAI.Erdos970.NumberTheoryLean.LiteralCountErrorLedger.oriented_stopped_bound
#print OAI.Erdos970.NumberTheoryLean.SourceRootErrorLower.source_root_lower_with_stopped_correction
#print axioms OAI.Erdos970.NumberTheoryLean.SourceRootErrorLower.source_root_lower_with_stopped_correction
#print OAI.Erdos970.Erdos970Final.scaled_survivor_error
#print axioms OAI.Erdos970.Erdos970Final.scaled_survivor_error
#print root_count
#print axioms root_count
#print window_comparison
#print axioms window_comparison
#print direct_comparison
#print axioms direct_comparison
#print expansion
#print axioms expansion
#print reference_gain_limit
#print axioms reference_gain_limit
#print gain_difference
#print axioms gain_difference
#print gain_of_comparison
#print axioms gain_of_comparison
#print comparison_of_gain
#print axioms comparison_of_gain
#print gain_bound
#print axioms gain_bound
#print uniform_comparison
#print axioms uniform_comparison
#print bounds_eventually
#print axioms bounds_eventually
#print theorem199_uniform
#print axioms theorem199_uniform
#print theorem199
#print axioms theorem199
#print lemma200
#print axioms lemma200
#print reference_order
#print axioms reference_order
#print lemma200_liminf
#print axioms lemma200_liminf

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``floor_square_growth,
    ``uniform_of_functions,
    ``all_sequences,
    ``general_family,
    ``raw_eq,
    ``Occupation.Family.correction_limit,
    ``Occupation.Family.reference_limit,
    ``raw_limit,
    ``OAI.Erdos970.NumberTheoryLean.ContinuousOccupationIdentification.startResponse_odd,
    ``OAI.Erdos970.NumberTheoryLean.LiteralCountErrorLedger.oriented_stopped_bound,
    ``OAI.Erdos970.NumberTheoryLean.SourceRootErrorLower.source_root_lower_with_stopped_correction,
    ``OAI.Erdos970.Erdos970Final.scaled_survivor_error,
    ``root_count,
    ``window_comparison,
    ``direct_comparison,
    ``expansion,
    ``reference_gain_limit,
    ``gain_difference,
    ``gain_of_comparison,
    ``comparison_of_gain,
    ``gain_bound,
    ``uniform_comparison,
    ``bounds_eventually,
    ``theorem199_uniform,
    ``theorem199,
    ``lemma200,
    ``reference_order,
    ``lemma200_liminf]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
