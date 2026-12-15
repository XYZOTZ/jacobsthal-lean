import JacobsthalResearch.Peak

open Lean JacobsthalResearch
open JacobsthalResearch.Paper

#print CanCover
#print Paper.Kmax
#print Paper.lengthScale
#print joint_residue
#print axioms joint_residue
#print canCover_iff
#print axioms canCover_iff
#print h_pos
#print axioms h_pos
#print longest_prime_cover
#print axioms longest_prime_cover
#print Paper.Kmax_attained
#print axioms Paper.Kmax_attained
#print Paper.theorem199_peak
#print axioms Paper.theorem199_peak
#print Paper.compare_scales
#print axioms Paper.compare_scales
#print Paper.h_littleO
#print axioms Paper.h_littleO
#print Paper.h_littleO_refined
#print axioms Paper.h_littleO_refined
#print Paper.floor_bound
#print axioms Paper.floor_bound
#print Paper.explicit_intervals
#print axioms Paper.explicit_intervals
#print Paper.arbitrary_prime_cover
#print axioms Paper.arbitrary_prime_cover

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``joint_residue,
    ``canCover_iff,
    ``h_pos,
    ``longest_prime_cover,
    ``Paper.Kmax_attained,
    ``Paper.theorem199_peak,
    ``Paper.compare_scales,
    ``Paper.h_littleO,
    ``Paper.h_littleO_refined,
    ``Paper.floor_bound,
    ``Paper.explicit_intervals,
    ``Paper.arbitrary_prime_cover]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
