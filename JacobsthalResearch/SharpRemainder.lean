import JacobsthalResearch.Peak

open Real Filter OAI.Erdos970 NumberTheoryLean FinitePathGeometry
open scoped Topology

namespace JacobsthalResearch
noncomputable section

namespace Sieve

/-- 平移量可以取任意符号。负平移时把割线端点交换。 -/
theorem model_shift_real {Y : ℝ → ℕ} (h : Growth Y) (i : Side) (u a : ℝ) :
    Tendsto (fun z => σ i * B z * (model i (r u a (Y z) z / B z) - model i (s (Y z) z))) atTop
      (𝓝 (exp eulerMascheroniConstant * d i * (u-a))) := by
  rcases lt_trichotomy a u with ha | rfl | ha
  · exact model_shift h i ha
  · simp only [sub_self, mul_zero]
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ),w_tendsto.eventually_gt_atTop 1] with z hz hw
    simp only [ratio_identity _ _ _ hz hw, sub_self, zero_div, add_zero, mul_zero]
  have hh : ∀ᶠ z in atTop, r u a (Y z) z / B z < s (Y z) z := by
    filter_upwards [eventually_gt_atTop (1:ℝ),w_tendsto.eventually_gt_atTop 1,
      B_tendsto.eventually_gt_atTop 0] with z hz hw hb
    rw [ratio_identity _ _ _ hz hw]
    exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos (sub_neg.mpr ha) hb)
  have ht := (moving_slope i (ratio_limit h u a) h hh).const_mul (σ i * (u-a))
  rw [show σ i * (u-a) * (σ i * exp eulerMascheroniConstant * d i) =
      exp eulerMascheroniConstant * d i * (u-a) by
        linear_combination (exp eulerMascheroniConstant * d i * (u-a)) * σ_sq i] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),w_tendsto.eventually_gt_atTop 1,
    B_tendsto.eventually_gt_atTop 0] with z hz hw hb
  rw [ratio_identity _ _ _ hz hw, sub_add_cancel_left, ← neg_div_neg_eq,
    neg_neg, neg_sub]
  have hp := (sub_neg.mpr ha).ne
  field_simp

theorem reference_gain_real (g : Gate) (i : Side) (a : ℝ)
    {Y : ℝ → ℕ} (h : Growth Y) :
    Tendsto (fun z => referenceGain g i a (Y z) z) atTop (𝓝 (d i * (coefficient g.u - a))) := by
  have ht := (small_product_limit.mul (raw_limit g i a h)).add
    (large_product_limit.mul (model_shift_real h i g.u a))
  rw [show (exp eulerMascheroniConstant)⁻¹ *
      (exp eulerMascheroniConstant * d i * (g.u * boundaryI g.u / meanCost)) +
      (exp eulerMascheroniConstant)⁻¹ * (exp eulerMascheroniConstant * d i * (g.u-a)) =
      d i * (coefficient g.u - a) by
      unfold coefficient
      field_simp
      ring] at ht
  apply ht.congr'
  filter_upwards [B_tendsto.eventually_gt_atTop 0, rate_pos] with z hb hr
  have hv := V_pos (w z)
  dsimp only [referenceGain, rawTerm]
  field_simp
  ring

end Sieve

namespace Paper

/-- 引理 200 第二行的定量下界，方向由 up 指定。 -/
def gap (u : ℝ) (up : Bool) (a : ℝ) :=
  E * (if up then (1/2:ℝ) else 1) * (Kmax - K u + a)

def signedDifference (u : ℝ) (up : Bool) (a : ℝ) (Y : ℕ) (z : ℝ) (A : ℕ → ℤ) :=
  σ up * (B z)^2 * ((N Y z A:ℝ) / ((Y:ℝ)*V (w z)) - root u up a Y z)

theorem gap_eq (u : ℝ) (up : Bool) (a : ℝ) :
    gap u up a = exp eulerMascheroniConstant * Sieve.d (side up) * (Kmax - coefficient u + a) := by
  cases up <;> rfl

theorem remainder_eventually (g : Gate) (up : Bool) (a : ℝ) {Y : ℝ → ℕ} (h : Sieve.Growth Y)
    {b : ℝ} (hb : b < gap g.u up a) :
    ∀ᶠ z in atTop, ∀ A : ℕ → ℤ, b < signedDifference g.u up a (Y z) z A := by
  obtain ⟨v,hv,hv',he,_⟩ := Kmax_attained
  have hl : (exp eulerMascheroniConstant)⁻¹ * b + Sieve.d (side up) * (coefficient g.u - a)
      < Sieve.d (side up) * coefficient v := by
    rw [inv_mul_eq_div, ← lt_sub_iff_add_lt, div_lt_iff₀ (exp_pos _), ← K_eq v, he]
    rw [gap_eq] at hb
    linarith
  obtain ⟨t,ht,ht'⟩ := exists_between hl
  have hm := (Sieve.small_product_limit.mul_const b).add (Sieve.reference_gain_real g (side up) a h)
  filter_upwards [hm.eventually_lt_const ht,
    Sieve.gain_bound ⟨v,hv.le,hv'⟩ (side up) h t ht',
    Sieve.B_tendsto.eventually_gt_atTop 0,Sieve.rate_pos] with z hx hg hB hr
  intro A
  have hd := lt_sub_iff_add_lt.mpr (hx.trans_le (hg (residue A)))
  rw [Sieve.gain_difference g _ a _ _ _ hB hr] at hd
  rw [signedDifference,count_eq,V_eq,sigma_eq,root_eq]
  exact lt_of_mul_lt_mul_left hd (div_pos (Sieve.V_pos _) (mul_pos (sq_pos_of_pos hB) hr)).le

/-- 先选定余量 b，之后同一邻域适用于一切余数，以及同时变化的 z 和 Y。 -/
theorem remainder_uniform {u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (up : Bool) (a : ℝ)
    {b : ℝ} (hb : b < gap u up a) :
    ∃ δ z₀ : ℝ, 0 < δ ∧ 1 < z₀ ∧
      ∀ z : ℝ, z₀ ≤ z → ∀ Y : ℕ, |s Y z-2| < δ → ∀ A : ℕ → ℤ,
        b < signedDifference u up a Y z A := by
  obtain ⟨δ,hδ,h⟩ := Sieve.uniform_of_functions
    (fun z y => ∀ A : ℕ → ℤ, b < signedDifference u up a y z A)
    (fun _ h => remainder_eventually ⟨u,hu,hu'⟩ up a h hb)
  obtain ⟨z₀,hz₀⟩ := eventually_atTop.mp h
  exact ⟨δ,max z₀ 2,hδ,lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun z hz => hz₀ z ((le_max_left _ _).trans hz)⟩

variable {ι : Type*} {l : Filter ι} {Z : ι → ℝ} {Y : ι → ℕ}

theorem expansion_real (g : Gate) (up : Bool) (a : ℝ)
    (hz : Tendsto Z l atTop) (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) :
    Tendsto (fun t => (B (Z t))^2 * error g.u up a (Y t) (Z t)) l (𝓝 0) := by
  let i := side up
  change Tendsto (fun t => Sieve.s (Y t) (Z t)) l (𝓝 2) at hy
  have hi := Sieve.all_sequences hz hy
    (fun z y => 1 < Sieve.r g.u a y z / Sieve.B z ∧ Sieve.r g.u a y z / Sieve.B z < 3)
    (fun _ h => (Sieve.ratio_limit h g.u a).eventually
      (Ioo_mem_nhds (show (1:ℝ)<2 by norm_num) (show (2:ℝ)<3 by norm_num)))
  have hh : Tendsto (fun t => (Sieve.B (Z t))^2 * (Sieve.P g i a (Y t) (Z t) -
      Sieve.V (Z t) / Sieve.V (Sieve.w (Z t)) *
        Sieve.model i (Sieve.r g.u a (Y t) (Z t) / Sieve.B (Z t)) -
      Sieve.σ i * weight i (Sieve.r g.u a (Y t) (Z t) / Sieve.B (Z t)) /
        (Sieve.r g.u a (Y t) (Z t))^2 * (g.u * boundaryI g.u / meanCost))) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact Sieve.all_sequences hz hy (fun z y => dist ((Sieve.B z)^2 * (Sieve.P g i a y z -
      Sieve.V z / Sieve.V (Sieve.w z) * Sieve.model i (Sieve.r g.u a y z / Sieve.B z) -
      Sieve.σ i * weight i (Sieve.r g.u a y z / Sieve.B z) / (Sieve.r g.u a y z)^2 *
        (g.u * boundaryI g.u / meanCost))) 0 < ε)
      (fun _ h => (Metric.tendsto_nhds.mp (Sieve.expansion g i a h)) ε hε)
  apply hh.congr'
  filter_upwards [hi] with n h
  unfold error
  dsimp only
  rw [root_eq,r_eq,V_eq,V_eq,show B = Sieve.B from rfl,f_eq up h.1 h.2,phi_eq up h.1 h.2,sigma_eq]
  rfl

/-- 引理 200 的加强版。a 为任意固定实数，极限可沿任意滤子取得。 -/
theorem strong_lemma200 {u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (up : Bool) (a : ℝ)
    (hz : Tendsto Z l atTop) (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) :
    Tendsto (fun t => (B (Z t))^2 * error u up a (Y t) (Z t)) l (𝓝 0) ∧
    (gap u up a : EReal) ≤ liminf (fun t => ⨅ A : ℕ → ℤ,
      (signedDifference u up a (Y t) (Z t) A : EReal)) l := by
  refine ⟨expansion_real ⟨u,hu,hu'⟩ up a hz hy, ?_⟩
  have hc : Tendsto (fun b : ℝ => (b : EReal)) (𝓝[<] gap u up a) (𝓝 (gap u up a : EReal)) :=
    continuous_coe_real_ereal.continuousAt.continuousWithinAt
  refine le_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  refine le_liminf_of_le (by isBoundedDefault) ?_
  change Tendsto (fun t => Sieve.s (Y t) (Z t)) l (𝓝 2) at hy
  filter_upwards [Sieve.all_sequences hz hy
    (fun z y => ∀ A : ℕ → ℤ, b < signedDifference u up a y z A)
    (fun _ h => remainder_eventually ⟨u,hu,hu'⟩ up a h hb)] with t ht
  exact le_iInf (fun A => EReal.coe_le_coe_iff.mpr (ht A).le)

/-- a 为正时下界严格为正。 -/
theorem gap_pos {u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (up : Bool) {a : ℝ} (ha : 0 < a) :
    0 < gap u up a := by
  obtain ⟨_,_,_,_,hm,_⟩ := Kmax_attained
  rw [gap_eq,← K_eq]
  exact mul_pos (mul_pos (exp_pos _) (Sieve.d_pos _))
    (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hm u hu hu'.le)) ha)

/-- 即使取消位移损失 a，引理 200 的原下界仍然成立。 -/
theorem lemma200_zero {u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (up : Bool)
    (hz : Tendsto Z l atTop) (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) :
    Tendsto (fun t => (B (Z t))^2 * error u up 0 (Y t) (Z t)) l (𝓝 0) ∧
    0 ≤ liminf (fun t => ⨅ A : ℕ → ℤ,
      ((σ up * (B (Z t))^2 * ((N (Y t) (Z t) A:ℝ) / ((Y t:ℝ)*V (w (Z t))) -
        root u up 0 (Y t) (Z t)) : ℝ) : EReal)) l := by
  obtain ⟨hl,hr⟩ := strong_lemma200 hu hu' up 0 hz hy
  obtain ⟨_,_,_,_,hm,_⟩ := Kmax_attained
  refine ⟨hl, le_trans (EReal.coe_nonneg.mpr ?_) hr⟩
  rw [gap_eq,← K_eq,add_zero]
  exact mul_nonneg (mul_pos (exp_pos _) (Sieve.d_pos _)).le (sub_nonneg.mpr (hm u hu hu'.le))

end Paper
end
end JacobsthalResearch
