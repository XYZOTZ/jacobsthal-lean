import ColumnJointMoments160

/-! Expand the actual (1934) weighted-count observable to arbitrary order,
on the single common tested residue b mod t. No independence shortcut between
overlapping columns and no replacement of H by the presieved W. -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq232ActualH
noncomputable section
open JacobsthalQueue.ColumnJointMoments
variable {P C : Type*} [Fintype P] [DecidableEq P] [DecidableEq C]

def testedPositions (J t b : ℕ) : Finset ℕ := (range J).filter (fun j => j%t = b%t)

def H (J t b : ℕ) (q : P→ℕ) (G : Finset C) (I : C→Finset P) (d : C→ℝ)
    (dextra : ℝ) (ω : ∀ p, Fin (q p)) : ℝ :=
  dextra * ∑ i ∈ G,d i * ((hitPositions (testedPositions J t b) q (I i) ω).card:ℝ)

omit [DecidableEq C] in
theorem actual_raw_H (J t b k : ℕ) (q : P→ℕ) (A : ∀ p, Finset (Fin (q p)))
    (G : Finset C) (I : C→Finset P) (d : C→ℝ) (dextra : ℝ) :
    ∑ ω ∈ Fintype.piFinset A, (H J t b q G I d dextra ω)^k =
      dextra^k * ∑ g ∈ Fintype.piFinset (fun _ : Fin k => G),
       (∏ j, d (g j)) *
       ∑ x ∈ Fintype.piFinset (fun _ : Fin k => testedPositions J t b),
          ∏ p, ((positionChoices q A (fun j => I (g j)) x p).card:ℝ) := by
  classical
  let S := testedPositions J t b
  let T := Fintype.piFinset (fun _ : Fin k => G)
  let Z (ω : ∀ p, Fin (q p)) (i : C) : ℝ := (hitPositions S q (I i) ω).card
  have prow (ω : ∀ p, Fin (q p)) :
      (∑ i∈G,d i * Z ω i)^k = ∑ g∈T, (∏ j,d (g j)) * ∏ j,Z ω (g j) := by
    have h := Finset.prod_univ_sum (fun _ : Fin k => G) (fun _ i => d i * Z ω i)
    simpa [T, Finset.prod_mul_distrib] using h
  have hm (g : Fin k → C) :
      (∑ ω ∈ Fintype.piFinset A, ∏ j, Z ω (g j)) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin k => S), ∏ p, ((positionChoices q A (fun j => I (g j)) x p).card:ℝ) := by
    have h := congrArg (fun n : ℕ => (n:ℝ)) (joint_raw_moment k S q A (fun j => I (g j)))
    simpa only [Z,Nat.cast_sum,Nat.cast_prod] using h
  change ∑ ω ∈ Fintype.piFinset A, (dextra * ∑ i∈G,d i * Z ω i)^k = _
  simp_rw [mul_pow,prow]
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.mul_sum,hm]

omit [DecidableEq C] in
theorem nonneg {J t b : ℕ} {q : P→ℕ} {G : Finset C} {I : C→Finset P} {d : C→ℝ}
    {dextra : ℝ} (he : 0 ≤ dextra) (hd : ∀ i ∈ G, 0≤d i) (ω : ∀ p, Fin (q p)) :
    0 ≤ H J t b q G I d dextra ω :=
  mul_nonneg he (Finset.sum_nonneg (fun i hi => mul_nonneg (hd i hi) (Nat.cast_nonneg _)))

end
end DotJac20261227.Eq232ActualH
#print axioms DotJac20261227.Eq232ActualH.actual_raw_H
#print axioms DotJac20261227.Eq232ActualH.nonneg