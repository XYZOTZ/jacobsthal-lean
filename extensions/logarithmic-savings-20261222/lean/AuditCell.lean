import SieveMesh170

open Lean in
run_cmd do
  let ts := [``JacobsthalQueue.Cell.next,``JacobsthalQueue.Cell.next_pos,``JacobsthalQueue.Cell.next_ge,``JacobsthalQueue.Cell.next_mass,``JacobsthalQueue.Cell.reciprocal_primitive,``JacobsthalQueue.Cell.prime_integral,``JacobsthalQueue.Cell.one_cell,``JacobsthalQueue.Cell.mesh_sum,``JacobsthalQueue.Cell.extendedEven,``JacobsthalQueue.Cell.even_formula,``JacobsthalQueue.Cell.even_mass,``JacobsthalQueue.Cell.odd_mass,``JacobsthalQueue.Cell.C,``JacobsthalQueue.Cell.even_cell_der,``JacobsthalQueue.Cell.odd_cell_der,``JacobsthalQueue.Cell.improved_ratio,``JacobsthalQueue.Cell.lower_order,``JacobsthalQueue.Cell.upper_order,``JacobsthalQueue.Cell.retained_even,``JacobsthalQueue.Cell.retained_odd,``JacobsthalQueue.Cell.omitted_odd,``JacobsthalQueue.Cell.productV,``JacobsthalQueue.Cell.beta,``JacobsthalQueue.Cell.product_pos,``JacobsthalQueue.Cell.actual_next,``JacobsthalQueue.Cell.lower_mesh,``JacobsthalQueue.Cell.upper_mesh]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for nm in ts do
    let xs ← collectAxioms nm
    logInfo m!"{nm}: {xs}"
    for a in xs do
      unless allowed.contains a do throwError "unexpected axiom {a} in {nm}"
  logInfo m!"{ts.length} named declarations passed the explicit dependency audit"
