import ExactConstant
import PathAccounting
import StrictThreshold
import FiniteSurvivor
import BenchmarkSlope
import SieveTransfer
import FixedGain158
import FlowContraction

open Lean in
run_cmd do
  let ts := [``JacobsthalQueue.loglogNat,``JacobsthalQueue.squareScale_vs_power,
    ``JacobsthalQueue.all_powers_of_one_square,``JacobsthalQueue.cutoff_absorption,
    ``JacobsthalQueue.constant_interval,``JacobsthalQueue.criticalConstantEuler_interval,
    ``JacobsthalQueue.suffix_abel,``JacobsthalQueue.sum_increments,
    ``JacobsthalQueue.bounded_weighted_suffix,``JacobsthalQueue.primitive_step,
    ``JacobsthalQueue.sampling_path_identity,``JacobsthalQueue.admissible_coefficient_iff,
    ``JacobsthalQueue.simultaneous_slack,``JacobsthalQueue.survivor_to_coprime,
    ``JacobsthalQueue.per_prime_budget,``JacobsthalQueue.log_one_sub_bounds,
    ``JacobsthalQueue.exact_benchmark,``JacobsthalQueue.normalizedLoss_bounds,
    ``JacobsthalQueue.loss_near_two,``JacobsthalQueue.cutoff_grows,``JacobsthalQueue.trialLen_pos,``JacobsthalQueue.deletion_separation,``JacobsthalQueue.square_interval_of_rows,``JacobsthalQueue.h970_of_interval,``JacobsthalQueue.h970_square_of_rows,``JacobsthalQueue.Fixed.gain_deriv,``JacobsthalQueue.Fixed.gain_integral,``JacobsthalQueue.Fixed.gain_integral_lower,``JacobsthalQueue.Fixed.log_three_lt,``JacobsthalQueue.Fixed.gain_strict,``JacobsthalQueue.Fixed.exists_fixed_gain,``JacobsthalQueue.Flow.edge_lipschitz,``JacobsthalQueue.Flow.contraction,``JacobsthalQueue.Flow.unique]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for nm in ts do
    let xs ← collectAxioms nm
    logInfo m!"{nm}: {xs}"
    for a in xs do
      unless allowed.contains a do throwError "unexpected axiom {a}, in {nm}"
  logInfo m!"{ts.length} named declarations passed the explicit dependency audit"