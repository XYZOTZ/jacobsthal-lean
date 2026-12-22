import FixedPrefix
import FlowOrder
import GainAE

open Lean in
run_cmd do
  let ts := [``JacobsthalQueue.Flow.max_defect,``JacobsthalQueue.Flow.oneSided,``JacobsthalQueue.Flow.order_of_solution,``JacobsthalQueue.Prefix.next_good,``JacobsthalQueue.Prefix.retained_prefix,``JacobsthalQueue.Prefix.budget,``JacobsthalQueue.Prefix.product_spent,``JacobsthalQueue.Prefix.product_prefix,``JacobsthalQueue.Fixed.dFloor_integral,``JacobsthalQueue.Fixed.fixed_gain_from_AE]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for nm in ts do
    let xs ← collectAxioms nm
    logInfo m!"{nm}: {xs}"
    for a in xs do
      unless allowed.contains a do throwError "unexpected axiom {a}, in {nm}"
  logInfo m!"{ts.length} named declarations passed the explicit dependency audit"