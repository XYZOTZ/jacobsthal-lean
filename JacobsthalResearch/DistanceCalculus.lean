import JacobsthalResearch.IntervalScale

open Filter Real
open scoped Topology

namespace JacobsthalResearch.Distance
noncomputable section

open JacobsthalResearch.Interval

def W (x : ℝ) := (1+log (log x))/log x

def potential (C x : ℝ) := 2*log (log x) + 2*C*W x + 2/log x

def density (C x : ℝ) := 2*(log x-C*log (log x)-1)/(log x)^2

theorem potential_deriv (C : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (potential C) (density C x / x) x := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  have h := hasDerivAt_log hp.ne'
  have h' := h.log hl.ne'
  unfold potential W density
  convert (((h'.const_mul 2).add (((h'.const_add 1).div h hl.ne').const_mul (2*C))).add
    ((hasDerivAt_const x (2:ℝ)).div h hl.ne')) using 1
  field_simp
  ring

theorem density_deriv (C : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (density C) (2*(-log x + 2*C*log (log x)+2-C)/(x * (log x)^3)) x := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  have h := hasDerivAt_log hp.ne'
  have h' := h.log hl.ne'
  unfold density
  convert ((((h.sub (h'.const_mul C)).sub_const 1).const_mul 2).div (h.pow 2) (show (log x)^2 ≠ 0 by positivity))
    using 1
  simp only [Pi.pow_apply,Pi.sub_apply]
  field_simp
  ring

theorem affine_log (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ v : ℝ in atTop, a*log v+b ≤ δ*v := by
  have h := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul a).add
    ((tendsto_const_nhds (x := b)).div_atTop tendsto_id)
  rw [mul_zero,add_zero] at h
  filter_upwards [h.eventually_le_const hδ, eventually_gt_atTop (0:ℝ)] with v h₁ hv
  simp only [id_eq] at h₁
  rwa [← mul_div_assoc,← add_div,div_le_iff₀ hv] at h₁

/-- 由 C 与 K 之间的严格间隔，直接得到递减密度的上界。 -/
theorem density_eventually {C K : ℝ} (hc : 0 ≤ C) (hk : C < K) :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧ 1 < log x ∧ 0 ≤ density C x ∧
      2 / D K x ≤ density C x ∧ -log x + 2*C*log (log x)+2-C ≤ 0 := by
  have hK := hc.trans hk.le
  have he : 0 < (K-C)/2 := by linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (affine_log (2*C) 2 zero_lt_one),
    tendsto_log_atTop.eventually (affine_log (K*C) K he),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1/((K-C)/2))]
    with x hx hl h₁ h₂ h₃
  have hv := log_pos hx
  have hw := log_pos hl
  change 1/((K-C)/2) ≤ log (log x) at h₃
  have h₄ := (div_le_iff₀ he).mp h₃
  have hd := D_pos hK hl
  have hb : 2 / D K x ≤ density C x := by
    unfold density
    rw [div_le_div_iff₀ hd (sq_pos_of_pos hv),D]
    linarith only [mul_le_mul_of_nonneg_right h₂ hw.le, mul_le_mul_of_nonneg_right h₄ hv.le]
  exact ⟨hx,hl,le_trans (by positivity) hb,hb,by linarith⟩

structure Good (C K T : ℝ) : Prop where
  large : 1 < T
  log_gt : 1 < log T
  nonneg : ∀ x, T ≤ x → 0 ≤ density C x
  covers : ∀ x, T ≤ x → 2 / D K x ≤ density C x
  anti : ∀ x y, T ≤ x → x ≤ y → density C y ≤ density C x

theorem good_eventually {C K : ℝ} (hc : 0 ≤ C) (hk : C < K) :
    ∀ᶠ T : ℝ in atTop, Good C K T := by
  obtain ⟨R,h⟩ := eventually_atTop.mp (density_eventually hc hk)
  filter_upwards [eventually_ge_atTop R] with T ht
  have ht' := h T ht
  refine ⟨ht'.1,ht'.2.1,fun x hx => (h x (ht.trans hx)).2.2.1,
    fun x hx => (h x (ht.trans hx)).2.2.2.1,?_⟩
  intro x y hx hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h1 := ht'.1.trans_le hx
  obtain ⟨u,⟨hu,_⟩,he⟩ := exists_hasDerivAt_eq_slope (density C)
    (fun x => 2*(-log x + 2*C*log (log x)+2-C)/(x * (log x)^3))
    hlt (fun t hh => (density_deriv C (h1.trans_le hh.1)).continuousAt.continuousWithinAt)
      (fun t hh => density_deriv C (h1.trans hh.1))
  have h₁ := h u (ht.trans (hx.trans hu.le))
  have hu₀ := zero_lt_one.trans h₁.1
  have hv := log_pos h₁.1
  have hn : (density C y - density C x)/(y-x) ≤ 0 := by
    rw [← he]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h₁.2.2.2.2) (by positivity)
  exact sub_nonpos.mp (by simpa only [zero_mul] using (div_le_iff₀ (sub_pos.mpr hlt)).mp hn)

theorem Good.potential_step {C K T x y : ℝ} (h : Good C K T) (hx : T ≤ x) (hy : x < y) :
    density C y / y * (y-x) ≤ potential C y - potential C x := by
  have h1 := h.large.trans_le hx
  obtain ⟨u,⟨hu,huy⟩,he⟩ := exists_hasDerivAt_eq_slope (potential C)
    (fun x => density C x / x) hy
    (fun t ht => (potential_deriv C (h1.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => potential_deriv C (h1.trans ht.1))
  have hp := zero_lt_one.trans (h1.trans hu)
  rw [← le_div_iff₀ (sub_pos.mpr hy),← he]
  exact (div_le_div_of_nonneg_left (h.nonneg y (hx.trans hy.le)) hp huy.le).trans
    (div_le_div_of_nonneg_right (h.anti u y (hx.trans hu.le) huy.le) hp.le)

theorem Good.potential_mono {C K T x y : ℝ} (h : Good C K T) (hx : T ≤ x) (hy : x ≤ y) :
    potential C x ≤ potential C y := by
  rcases hy.eq_or_lt with rfl | hy
  · exact le_rfl
  exact sub_nonneg.mp ((mul_nonneg
    (div_nonneg (h.nonneg y (hx.trans hy.le)) (zero_lt_one.trans_le
      (h.large.le.trans (hx.trans hy.le))).le) (sub_nonneg.mpr hy.le)).trans (h.potential_step hx hy))

end
end JacobsthalResearch.Distance
