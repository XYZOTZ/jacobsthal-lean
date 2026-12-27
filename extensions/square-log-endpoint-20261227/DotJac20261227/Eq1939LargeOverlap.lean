import DotJac20261227.Eq1939Covariance

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1939LargeOverlap
noncomputable section
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ConditionedColumn
open JacobsthalQueue.ColumnExpectation JacobsthalQueue.ProductIndependence160
open DotJac20261227.Eq1939Covariance
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- High-overlap block: the actual first-column count is constant when its
own residue coordinates are fixed. Integrate the sum bound of second columns
over those exact fibers, retaining the weight of the first column. -/
theorem conditional_large_sum {q : P→ℕ} (hq : ∀p,0<q p) (U : Finset P)
    (f g : (∀p,Fin (q p))→ℝ) (hf : depends U f) (hf0 : ∀ω,0≤f ω)
    (B : ℝ) (h : ∀fixed,
      ∑ω∈Fintype.piFinset (allowed U fixed),g ω ≤
      ((Fintype.piFinset (allowed U fixed)).card:ℝ)*B) :
    ∑ω∈assignments q,f ω*g ω≤B*(∑ω∈assignments q,f ω) := by
  classical
  have h' := rectangle_average_upper hq U (fun ω=>f ω*g ω-B*f ω) 0 ?_
  · rw [mul_zero,sum_sub_distrib,← mul_sum] at h'
    exact sub_nonpos.mp h'
  intro fixed
  let Q:=Fintype.piFinset (allowed U fixed)
  have hfconst : ∀ω∈Q,f ω=f fixed := by
    intro ω hω
    apply hf
    intro p hp
    have := Fintype.mem_piFinset.mp hω p
    simpa [allowed,hp] using this
  change (∑ω∈Q,(f ω*g ω-B*f ω)) ≤_
  have hsumg : ∑ω∈Q,f ω*g ω = f fixed*(∑ω∈Q,g ω) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro ω hw
    rw [hfconst ω hw]
  have hsumf : ∑ω∈Q,B*f ω=(Q.card:ℝ)*B*f fixed := by
    calc
      _ = ∑_ω∈Q,B*f fixed := by
        apply sum_congr rfl
        intro ω hw
        rw [hfconst ω hw]
      _ = _ := by simp only [sum_const,nsmul_eq_mul];ring
  rw [sum_sub_distrib,hsumg,hsumf,mul_zero]
  have he := mul_le_mul_of_nonneg_left (h fixed) (hf0 fixed)
  change f fixed*(∑ω∈Q,g ω)≤f fixed*((Q.card:ℝ)*B) at he
  linarith only [he]

/-- Exact conditional formulation of the large-overlap part of (1939);
after choosing large-neighbor columns, no separate independence assumption
is needed. Numerical bound on their conditional sum is (1942), not assumed
to be already proved by this lemma. -/
theorem true_weighted_large_sum {C : Type*} [DecidableEq C] {q : P→ℕ} (hq : ∀p,0<q p)
    (S : Finset ℕ) (G : Finset C) (I : C→Finset P) (Δ : C→ℝ) (i : C)
    (hi : 0≤Δ i) (B : ℝ)
    (h : ∀fixed,
      ∑ω∈Fintype.piFinset (allowed (I i) fixed),∑ j∈G,
        Δ j*((hitPositions S q (I j) ω).card:ℝ) ≤
      ((Fintype.piFinset (allowed (I i) fixed)).card:ℝ)*B) :
    ∑ω∈assignments q, (Δ i*((hitPositions S q (I i) ω).card:ℝ)) *
      (∑ j∈G,Δ j*((hitPositions S q (I j) ω).card:ℝ)) ≤
      B*(∑ω∈assignments q,Δ i*((hitPositions S q (I i) ω).card:ℝ)) := by
  apply conditional_large_sum hq (I i) _ _ _ (fun ω=>mul_nonneg hi (Nat.cast_nonneg _)) B h
  intro ω η he
  exact congrArg (fun x=>Δ i*x) (hit_depends S (I i) ω η he)

end
end DotJac20261227.Eq1939LargeOverlap
#print axioms DotJac20261227.Eq1939LargeOverlap.conditional_large_sum
#print axioms DotJac20261227.Eq1939LargeOverlap.true_weighted_large_sum