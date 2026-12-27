import FlowTail
open Real Set MeasureTheory Filter
open scoped Topology
namespace JacobsthalQueue.Flow
noncomputable section

theorem compare_flat {F : Pair} {D K : ℝ} (hD : 1≤D) (hK : 0≤K) (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |F i r x|≤K)
    (r : ℝ) {b : ℝ} (hb : b∈Icc 1 D) :
    F false r b ≤ 1/b ∧ 1/b ≤ F true r b := by
  obtain ⟨he,ho⟩ := order_of_solution F hK (continuous_section hf D) fixed bounded hb
  have hh (n : ℕ) : F false r b-1/b ≤ ((K+1)*(1/2:ℝ)^n)*b^2 ∧
      1/b-F true r b ≤ ((K+1)*(1/2:ℝ)^n)*b^2 := by
    let R := ((n:ℝ)+3)*D+|r|
    have hRD : ((n:ℝ)+3)*D ≤ R := le_add_of_nonneg_right (abs_nonneg _)
    have hR : r≤R := by
      dsimp [R]; linarith [le_abs_self r, mul_nonneg (show 0 ≤ (n:ℝ)+3 by positivity)
        (show 0 ≤ D by linarith)]
    have hneg := abs_le.mp (deep_tail hD hK hf fixed bounded 1 n true hRD hb)
    have hpos := abs_le.mp (deep_tail hD hK hf fixed bounded 1 n false hRD hb)
    norm_num [flat,max_eq_right hb.1] at hneg hpos
    rw [one_div b]
    constructor
    · linarith only [he hR,hpos.2]
    · linarith only [ho hR,hneg.1]
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).const_mul (K+1)).mul_const (b^2)
  rw [mul_zero,zero_mul] at lim
  exact ⟨sub_nonpos.mp (ge_of_tendsto lim (Eventually.of_forall fun n => (hh n).1)),
         sub_nonpos.mp (ge_of_tendsto lim (Eventually.of_forall fun n => (hh n).2))⟩

theorem odd_le_one {F : Pair} {D b : ℝ} (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (r : ℝ) (hb : b∈Icc 1 D) : F true r b≤1 := by
  rw [fixed _ _ _ hb]
  apply sub_le_self
  apply intervalIntegral.integral_nonneg hb.1
  intro x hx
  change 0 ≤ (if 3*x≤r then max (F false (r-x+1) x) 0 else 0)/x
  apply div_nonneg _ (zero_le_one.trans hx.1)
  split_ifs <;> first | exact le_max_right .. | exact le_refl 0

theorem even_lower {F : Pair} {D b : ℝ} (hf : SectionOK D F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (r : ℝ) (hb : b∈Icc 1 D) : 1-log b≤F false r b := by
  have h0 {x : ℝ} (hx : x ∈ uIcc 1 b) : 0<x := by
    rw [uIcc_of_le hb.1] at hx; exact zero_lt_one.trans_le hx.1
  have hi : IntervalIntegrable (fun x:ℝ => 1/x) volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx; have hp := h0 hx; fun_prop (disch := positivity)
  have hm := intervalIntegral.integral_mono_on hb.1 (hf false r b hb) hi
    (fun x hx => div_le_div_of_nonneg_right (odd_le_one fixed (r-x+1) ⟨hx.1,hx.2.trans hb.2⟩)
      (zero_le_one.trans hx.1))
  rw [integral_one_div (show (0:ℝ) ∉ uIcc 1 b from fun h => (lt_irrefl 0 (h0 h))),div_one] at hm
  rw [fixed _ _ _ hb]; unfold step
  linarith

/-- The boundary inequality used explicitly in (1758), now obtained from
the flow and not taken as a separate analytic hypothesis. -/
theorem odd_boundary {F : Pair} {D K r b : ℝ} (hD : 1≤D) (hK : 0≤K) (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |F i r x|≤K)
    (hb : b∈Icc 1 D) (hr : 3≤r) (h3 : r≤3*b) :
    F true r b = F true r (r/3) ∧ 3/r ≤ F true r b := by
  have hs : r/3 ∈ Icc 1 D := ⟨by linarith,by linarith [hb.2]⟩
  have he : F true r b = F true r (r/3) := by
    rw [fixed _ _ _ hb,fixed _ _ _ hs,←extend_step hb.1,←extend_step hs.1]
    dsimp only [smooth,capped]
    simp only [ite_true,min_eq_right (show r/3≤b by linarith),min_self]
  refine ⟨he,?_⟩
  rw [he]
  have hl := (compare_flat hD hK hf fixed bounded r hs).2
  convert hl using 1; ring
end
end JacobsthalQueue.Flow
