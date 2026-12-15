import JacobsthalResearch.Progressions
import JacobsthalResearch.Diameter

open Lean JacobsthalResearch
open JacobsthalResearch.Interval

#print Interval.InBlock
#print SparseAt
#print Sparse
#print Interval.D
#print Interval.bound
#print primesIn
#print sparseAt_mono
#print axioms sparseAt_mono
#print sparse_mono
#print axioms sparse_mono
#print card_le_length
#print axioms card_le_length
#print sparse_sieve
#print axioms sparse_sieve
#print D_pos
#print axioms D_pos
#print D_mono
#print axioms D_mono
#print product_upper
#print axioms product_upper
#print inv_le_log_sq
#print axioms inv_le_log_sq
#print tangent_upper
#print axioms tangent_upper
#print absorb_upper
#print axioms absorb_upper
#print sqrt_ratio
#print axioms sqrt_ratio
#print sqrt_sieve
#print axioms sqrt_sieve
#print interval_upper
#print axioms interval_upper
#print interval_217535
#print axioms interval_217535
#print omit_one_residue
#print axioms omit_one_residue
#print omit_residues
#print axioms omit_residues
#print totient_ratio
#print axioms totient_ratio
#print complete_sparse
#print axioms complete_sparse
#print progression_upper
#print axioms progression_upper
#print corollary202
#print axioms corollary202
#print prime_indices_sparse
#print axioms prime_indices_sparse
#print prime_indices_upper
#print axioms prime_indices_upper
#print mem_primesIn
#print axioms mem_primesIn
#print index_block
#print axioms index_block
#print ceil_bound
#print axioms ceil_bound
#print ceil_tendsto
#print axioms ceil_tendsto
#print primes_in_progression
#print axioms primes_in_progression
#print primes_upper_eventually
#print axioms primes_upper_eventually
#print length_from_bound
#print axioms length_from_bound
#print span_lower
#print axioms span_lower
#print diameter_sparse
#print axioms diameter_sparse
#print diameter_admissible
#print axioms diameter_admissible

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``sparseAt_mono,
    ``sparse_mono,
    ``card_le_length,
    ``sparse_sieve,
    ``D_pos,
    ``D_mono,
    ``product_upper,
    ``inv_le_log_sq,
    ``tangent_upper,
    ``absorb_upper,
    ``sqrt_ratio,
    ``sqrt_sieve,
    ``interval_upper,
    ``interval_217535,
    ``omit_one_residue,
    ``omit_residues,
    ``totient_ratio,
    ``complete_sparse,
    ``progression_upper,
    ``corollary202,
    ``prime_indices_sparse,
    ``prime_indices_upper,
    ``mem_primesIn,
    ``index_block,
    ``ceil_bound,
    ``ceil_tendsto,
    ``primes_in_progression,
    ``primes_upper_eventually,
    ``length_from_bound,
    ``span_lower,
    ``diameter_sparse,
    ``diameter_admissible]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
