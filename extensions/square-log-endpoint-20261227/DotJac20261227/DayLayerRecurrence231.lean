import DotJac20261227.DayBernoulli231

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayLayerRecurrence231
open DotJac20261227.DayBernoulli231
noncomputable section
open Classical

variable {T : Type*} [DecidableEq T]

def sign (e:Bool) (x:ℝ) := if e then x else -x

omit [DecidableEq T] in
/-- Exact conditional mean of the true next-layer selected-column
score: each singleton selection probability cancels its actual Δ_p. -/
theorem layer_expectation (P:Finset ℕ) (F:Finset T)
    (rows:T→Finset ℕ) (d:T→ℝ) (Δ:ℕ→ℝ) (z:T→ℕ→ℝ)
    (hrow:∀I∈F,rows I ⊆ P) (hΔ:∀p∈P,0 < Δ p) :
    (∑S∈P.powerset,weight P (fun p=>(Δ p)⁻¹) S*
      (∑I∈F,∑p∈(rows I).filter (fun p=>p∈S),d I*Δ p*z I p)) =
        ∑I∈F,∑p∈rows I,d I*z I p := by
  let W:=weight P (fun p=>(Δ p)⁻¹)
  calc
    _=∑S∈P.powerset,∑I∈F,∑p∈rows I,if p∈S then W S*(Δ p*(d I*z I p)) else 0:=by
      apply sum_congr rfl
      intro S hS
      rw [mul_sum]
      apply sum_congr rfl
      intro I hI
      rw [mul_sum,sum_filter]
      apply sum_congr rfl
      intro p hp
      by_cases h:p∈S
      · simp only [ite_eq_left h];ring
      · simp [h]
    _=∑I∈F,∑p∈rows I,∑S∈P.powerset,if p∈S then W S*(Δ p*(d I*z I p)) else 0:=by
      rw [sum_comm]
      apply sum_congr rfl
      intro I _
      rw [sum_comm]
    _=_:=by
      apply sum_congr rfl
      intro I hI
      apply sum_congr rfl
      intro p hp
      rw [←sum_filter]
      have hA:({p}:Finset ℕ) ⊆ P:=singleton_subset_iff.mpr (hrow I hI hp)
      have hθ:=exact_selection_cancel P {p} Δ hA
        (fun q hq=>hΔ q (hA hq)) (d I*z I p)
      simpa only [Finset.prod_singleton,singleton_subset_iff,W] using hθ

/-- The precise layer loss in (1936) using its two actual W-tests.
This form keeps the sign and terminal mass, unlike a sum of individually
clipped local defects. The final height layer can use child=0. -/
theorem layer_signed_budget (G L:Finset T) (hL:L ⊆ G)
    (e:Bool) (d base mass z child:T→ℝ) (η K:ℝ)
    (_hη:0 ≤ η) (hd:∀I∈G,0 ≤ d I)
    (hW:|∑I∈G,(d I*(base I-mass I))| ≤ η)
    (hWL:|∑I∈L,(d I*(base I-mass I))| ≤ η)
    (hstep:∀I∈G\L,sign e (base I-mass I)+child I ≤ z I)
    (hterm:∀I∈L,-(base I+K*mass I) ≤ z I) :
    (∑I∈G\L,d I*child I)-3*η-(K+1)*(∑I∈L,d I*mass I) ≤ ∑I∈G,d I*z I := by
  let B:=G\L
  have hsplitDiff : (∑I∈B,d I*(base I-mass I))+
      (∑I∈L,d I*(base I-mass I))=∑I∈G,d I*(base I-mass I):=sum_sdiff hL
  have hsplitZ : (∑I∈B,d I*z I)+(∑I∈L,d I*z I)=∑I∈G,d I*z I:=sum_sdiff hL
  have hdiff : |∑I∈B,d I*(base I-mass I)| ≤ 2*η:=by
    apply abs_le.mpr
    obtain ⟨h1,h2⟩:=abs_le.mp hW
    obtain ⟨h3,h4⟩:=abs_le.mp hWL
    constructor  <;> linarith only [hsplitDiff,h1,h2,h3,h4]
  have hsign : (-2*η) ≤ ∑I∈B,d I*sign e (base I-mass I):=by
    cases e with
    | false =>
      simp only [sign,Bool.false_eq_true,ite_false,mul_neg,sum_neg_distrib]
      linarith only [(abs_le.mp hdiff).2]
    | true =>
      simp only [sign,ite_true]
      linarith only [(abs_le.mp hdiff).1]
  have hBD : (∑I∈B,d I*sign e (base I-mass I))+(∑I∈B,d I*child I) ≤ ∑I∈B,d I*z I:=by
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro I hI
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (hstep I hI) (hd I (mem_sdiff.mp hI).1)
  have hLD : -(∑I∈L,d I*base I)-K*(∑I∈L,d I*mass I) ≤ ∑I∈L,d I*z I:=by
    calc
      _=∑I∈L,d I*(-(base I+K*mass I)):=by
        rw [←sum_neg_distrib,mul_sum,←sum_sub_distrib]
        apply sum_congr rfl
        intro I _
        ring
      _ ≤ _:=sum_le_sum fun I hI=>mul_le_mul_of_nonneg_left (hterm I hI) (hd I (hL hI))
  have hLtest: (∑I∈L,d I*base I) ≤ (∑I∈L,d I*mass I)+η:=by
    have hh:=(abs_le.mp hWL).2
    simp_rw [mul_sub,sum_sub_distrib] at hh
    linarith only [hh]
  linarith only [hsplitZ,hsign,hBD,hLD,hLtest]

/-- Exact (1936) aggregate including the independent conditional next
layer. The per-column hypotheses are precisely the actual un-clipped
Buchstab comparison and terminal bound; no probability loss is assumed. -/
theorem conditional_layer (P:Finset ℕ) (G L:Finset T) (hL:L ⊆ G)
    (rows:T→Finset ℕ) (e:Bool) (d base mass z:T→ℝ) (Δ:ℕ→ℝ) (znext:T→ℕ→ℝ)
    (η K:ℝ) (hη:0 ≤ η) (hd:∀I∈G,0 ≤ d I)
    (hW:|∑I∈G,(d I*(base I-mass I))| ≤ η)
    (hWL:|∑I∈L,(d I*(base I-mass I))| ≤ η)
    (hstep:∀I∈G\L,sign e (base I-mass I)+∑p∈rows I,znext I p ≤ z I)
    (hterm:∀I∈L,-(base I+K*mass I) ≤ z I)
    (hrow:∀I∈G\L,rows I ⊆ P) (hΔ:∀p∈P,0 < Δ p) :
    (∑S∈P.powerset,weight P (fun p=>(Δ p)⁻¹) S*
      (∑I∈G\L,∑p∈(rows I).filter (fun p=>p∈S),d I*Δ p*znext I p))-
      3*η-(K+1)*(∑I∈L,d I*mass I) ≤ ∑I∈G,d I*z I := by
  rw [layer_expectation P (G\L) rows d Δ znext hrow hΔ]
  simp_rw [←mul_sum]
  exact layer_signed_budget G L hL e d base mass z (fun I=>∑p∈rows I,znext I p) η K
    hη hd hW hWL hstep hterm

#print axioms layer_expectation
#print axioms layer_signed_budget
#print axioms conditional_layer
end
end DotJac20261227.DayLayerRecurrence231
