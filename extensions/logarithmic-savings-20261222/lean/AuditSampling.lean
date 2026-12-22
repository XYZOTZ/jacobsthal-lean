import PrimeSampling

open Lean in
run_cmd do
  let ts := [``JacobsthalQueue.Sampling.tuple_kernel_sum,``JacobsthalQueue.Sampling.pairK,``JacobsthalQueue.Sampling.W,``JacobsthalQueue.Sampling.V,``JacobsthalQueue.Sampling.pair_sums,``JacobsthalQueue.Sampling.row_covariance_bound,``JacobsthalQueue.Sampling.difference_bound,``JacobsthalQueue.Sampling.Pick,``JacobsthalQueue.Sampling.coin,``JacobsthalQueue.Sampling.activation,``JacobsthalQueue.Sampling.factor,``JacobsthalQueue.Sampling.law,``JacobsthalQueue.Sampling.score,``JacobsthalQueue.Sampling.avg,``JacobsthalQueue.Sampling.one_coin,``JacobsthalQueue.Sampling.probability_law,``JacobsthalQueue.Sampling.expected_score,``JacobsthalQueue.Sampling.expected_pair,``JacobsthalQueue.Sampling.avg_sum,``JacobsthalQueue.Sampling.avg_scale,``JacobsthalQueue.Sampling.center,``JacobsthalQueue.Sampling.pathWeight,``JacobsthalQueue.Sampling.sample,``JacobsthalQueue.Sampling.total,``JacobsthalQueue.Sampling.sample_unbiased,``JacobsthalQueue.Sampling.sample_raw_second,``JacobsthalQueue.Sampling.true_variance_bound,``JacobsthalQueue.Sampling.Chebyshev_fin,``JacobsthalQueue.Sampling.normalized_variance,``JacobsthalQueue.Sampling.sample_probability,``JacobsthalQueue.Sampling.total_univ,``JacobsthalQueue.Sampling.one_step_replacement,``JacobsthalQueue.Sampling.prime_sample_probability]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for nm in ts do
    let xs ← collectAxioms nm
    logInfo m!"{nm}: {xs}"
    for a in xs do
      unless allowed.contains a do throwError "unexpected axiom {a} in {nm}"
  logInfo m!"{ts.length} named declarations passed the explicit dependency audit"
