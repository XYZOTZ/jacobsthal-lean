import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set Real
namespace JacobsthalQueue.Fixed
noncomputable section
/-- A finite set of moving cutoff points costs nothing for the Lipschitz
constant. Only continuity, not differentiability, is required at the cuts. -/
theorem finite_cut_estimate (f : ℝ→ℝ) (C : ℝ) (S : Finset ℝ) {x y : ℝ}
    (hxy : x≤y) (hc : ContinuousOn f (Icc x y))
    (hd : ∀ z∈Ioo x y, z∉S → ∃ v, HasDerivAt f v z ∧ |v|≤C) :
    |f y-f x| ≤ C*(y-x) := by
  classical
  induction S using Finset.induction_on generalizing x y with
  | empty =>
    rcases eq_or_lt_of_le hxy with rfl|hlt
    · simp
    have hdiff : DifferentiableOn ℝ f (Ioo x y) := fun z hz =>
      (hd z hz (by simp)).choose_spec.1.differentiableAt.differentiableWithinAt
    obtain ⟨z,hz,hsl⟩ := exists_deriv_eq_slope f hlt hc hdiff
    obtain ⟨v,hvd,hv⟩ := hd z hz (by simp)
    rw [hvd.deriv] at hsl
    have hE := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl
    rw [←hE,abs_mul,abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hxy)
  | insert q S hq ih =>
    by_cases hqxy : q∈Ioo x y
    · have left := ih hqxy.1.le (hc.mono (Icc_subset_Icc_right hqxy.2.le)) (by
        intro z hz hs
        apply hd z ⟨hz.1,hz.2.trans hqxy.2⟩
        simp [Finset.mem_insert,hz.2.ne,hs])
      have right := ih hqxy.2.le (hc.mono (Icc_subset_Icc_left hqxy.1.le)) (by
        intro z hz hs
        apply hd z ⟨hqxy.1.trans hz.1,hz.2⟩
        simp [Finset.mem_insert,hz.1.ne',hs])
      exact (abs_sub_le (f y) (f q) (f x)).trans
        ((add_le_add right left).trans_eq (by ring))
    · apply ih hxy hc
      intro z hz hs
      apply hd z hz
      exact fun hh => (Finset.mem_insert.mp hh).elim (fun h => hqxy (h ▸ hz)) hs
end
end JacobsthalQueue.Fixed