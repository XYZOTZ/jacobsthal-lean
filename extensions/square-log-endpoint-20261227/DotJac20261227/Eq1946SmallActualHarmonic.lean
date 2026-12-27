import DotJac20261227.Eq1946SmallPrimeBad

/-! Pending follow-up: actual literal prime bad subset and its actual
harmonic mass, plus exact equal-log-grid widening-free parameter bridge.
This module needs a formal receipt after the core PrimeBad theorem. -/
namespace DotJac20261227.Eq1946SmallActualHarmonic
open Finset
open OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1946SmallLiteralSource DotJac20261227.Eq1946SmallPrimeBad
open DotJac20261227.Eq1946SmallMovingScales DotJac20261227.Eq1946RelativeMoments
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1946ActualRelative
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I]

def literalBadSet (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hq : ∀i,(q i).Prime)
    (P : Finset ℕ) (H qProd : ℕ) (C0 b : ℤ) (a : ℕ→ℤ) (hP : ∀p∈P,p.Prime)
    (E : Ω A q→Prop) : Finset ℕ :=
  ((univ : Finset (goodPrimes P H)).filter
    (fun p=>E (literalDecoder A hA q hq p.val qProd (primeK P H C0 hP p) b a))).image Subtype.val

omit [Fintype I] in
theorem literal_bad_subset (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hq : ∀i,(q i).Prime)
    (P : Finset ℕ) (H qProd : ℕ) (C0 b : ℤ) (a : ℕ→ℤ) (hP : ∀p∈P,p.Prime) (E : Ω A q→Prop) :
    literalBadSet A hA q hq P H qProd C0 b a hP E⊆P := by
  classical
  intro p hp
  unfold literalBadSet at hp
  obtain ⟨r,_,rfl⟩ := mem_image.mp hp
  exact (mem_filter.mp r.property).1

omit [Fintype I] in
/-- The actual bad-prime harmonic mass is bounded by the same true bin
harmonic mass times the cardinality-bound loss and exactly 1+η. -/
theorem literal_bad_harmonic (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ) (hq : ∀i,(q i).Prime)
    (P : Finset ℕ) (H qProd : ℕ) (C0 b : ℤ) (a : ℕ→ℤ) (hP : ∀p∈P,p.Prime) (E : Ω A q→Prop)
    (R η ε : ℝ) (hR : 0<R) (hη : 0≤η) (hε : 0≤ε)
    (hbin : ∀p∈P,R<(p:ℝ) ∧ (p:ℝ)≤(1+η)*R)
    (hCount : (((univ : Finset (goodPrimes P H)).filter
      (fun p=>E (literalDecoder A hA q hq p.val qProd (primeK P H C0 hP p) b a))).card:ℝ)/
      (P.card:ℝ)≤ε) :
    (∑p∈literalBadSet A hA q hq P H qProd C0 b a hP E,1/(p:ℝ))≤
      (1+η)*ε*(∑p∈P,1/(p:ℝ)) := by
  apply harmonic_bad_from_ratio P (literalBadSet A hA q hq P H qProd C0 b a hP E)
    (literal_bad_subset A hA q hq P H qProd C0 b a hP E) R η ε hR hη hε hbin
  unfold literalBadSet
  rw [Finset.card_image_of_injective _ Subtype.val_injective]
  exact hCount

/-- Exact log-grid ratio width exp θ−1, with θ between one half and one
full ξ of the paper. We retain the true grid and denominator. -/
theorem log_grid_width (v θ : ℝ) (hv : 1≤v) (hθl : xi v/2≤θ) (hθu : θ≤xi v) :
    xi v/3≤Real.exp θ-1 ∧ Real.exp θ-1≤1 := by
  have hxi := (xi_bounds v (by linarith)).1
  have he := Real.add_one_le_exp θ
  have hlow : xi v/3≤xi v/2 := by linarith
  refine ⟨by linarith only [hlow,hθl,he],?_⟩
  have hvexp : 2≤Real.exp v := by linarith [Real.add_one_le_exp v]
  have hPow : 2≤(Real.exp v)^20 := hvexp.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hxhalf : xi v≤1/2 := by
    unfold xi
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPow
  have hE : Real.exp (1/2:ℝ)≤2 := by
    have he := Real.add_one_le_exp (-(1/2:ℝ))
    rw [Real.exp_neg] at he
    have hh : (1/2:ℝ)≤1/Real.exp (1/2:ℝ) := by
      rw [one_div (Real.exp (1/2:ℝ))]
      linarith only [he]
    have hm := (le_div_iff₀ (Real.exp_pos _)).mp hh
    linarith only [hm]
  linarith only [(Real.exp_le_exp.mpr (hθu.trans hxhalf)).trans hE]

end
end DotJac20261227.Eq1946SmallActualHarmonic
