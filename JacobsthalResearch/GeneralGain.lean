import JacobsthalResearch.GeneralReference

open Real Filter OAI.Erdos970 NumberTheoryLean FinitePathGeometry
open scoped Topology

namespace JacobsthalResearch.Sieve
noncomputable section

theorem expansion (g : Gate) (i : Side) (a : ℝ) {Y : ℝ → ℕ} (h : Growth Y) :
    Expansion g i a Y := by
  have hd := (modelD_cont i).tendsto.comp (ratio_limit h g.u a)
  have ht := ((raw_limit g i a h).const_mul (σ i)).sub
    (hd.mul_const (g.u * boundaryI g.u / meanCost))
  rw [modelD_two, show σ i * (exp eulerMascheroniConstant * d i * (g.u * boundaryI g.u / meanCost)) -
    σ i * exp eulerMascheroniConstant * d i * (g.u * boundaryI g.u / meanCost) = 0 by ring] at ht
  apply ht.congr'
  filter_upwards [B_tendsto.eventually_gt_atTop 0] with z hb
  simp only [rawTerm, Function.comp_apply, modelD, div_pow]
  rw [div_div_eq_mul_div]
  linear_combination (B z ^ 2 * (P g i a (Y z) z -
    V z / V (w z) * model i (r g.u a (Y z) z / B z))) * σ_sq i

def referenceGain (g : Gate) (i : Side) (a : ℝ) (Y : ℕ) (z : ℝ) : ℝ :=
  σ i * (V (w z) * P g i a Y z - V z * model i (s Y z)) / rate z

def gain (i : Side) (Y : ℕ) (z : ℝ) (A : ℕ → ℕ) : ℝ :=
  σ i * ((N Y z A : ℝ) / Y - V z * model i (s Y z)) / rate z

/-- (1632) 保留 a 和方向，区间长度可随 z 任意变化。 -/
theorem reference_gain_limit (g : Gate) (i : Side) {a : ℝ} (ha : a < g.u)
    {Y : ℝ → ℕ} (h : Growth Y) :
    Tendsto (fun z => referenceGain g i a (Y z) z) atTop (𝓝 (d i * (coefficient g.u - a))) := by
  have ht := (small_product_limit.mul (raw_limit g i a h)).add
    (large_product_limit.mul (model_shift h i ha))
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

theorem gain_difference (g : Gate) (i : Side) (a : ℝ) (Y : ℕ) (z : ℝ) (A : ℕ → ℕ)
    (hb : 0 < B z) (hr : 0 < rate z) :
    gain i Y z A - referenceGain g i a Y z =
      V (w z) / (B z ^ 2 * rate z) *
        (σ i * B z ^ 2 * ((N Y z A : ℝ) / ((Y : ℝ) * V (w z)) - P g i a Y z)) := by
  have hv := V_pos (w z)
  by_cases hy : (Y:ℝ) = 0
  · unfold gain referenceGain
    rw [hy, zero_mul, div_zero]
    field_simp
    ring
  unfold gain referenceGain
  field_simp
  ring

theorem gain_of_comparison (g : Gate) (i : Side) {a b : ℝ} (ha : a < g.u)
    {Y : ℝ → ℕ} (h : Growth Y) (hc : UniformComparison g i a Y)
    (hb : b < d i * (coefficient g.u - a)) :
    ∀ᶠ z : ℝ in atTop, ∀ A : ℕ → ℕ, b ≤ gain i (Y z) z A := by
  let E := exp eulerMascheroniConstant
  let t := d i * (coefficient g.u - a)
  let δ := (t-b)*E/2
  have hp : 0 < E := exp_pos _
  have ht : b < t := hb
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hl := (reference_gain_limit g i ha h).sub (small_product_limit.mul_const δ)
  have hh : b < t - E⁻¹ * δ := by
    rw [show E⁻¹ * δ = (t-b)/2 by dsimp [δ]; field_simp]
    linarith
  filter_upwards [hl.eventually_const_le hh, hc δ hd, B_tendsto.eventually_gt_atTop 0, rate_pos]
    with z hm he hB hr
  intro A
  have hk := mul_le_mul_of_nonneg_left (he A)
    (div_nonneg (V_pos (w z)).le (mul_pos (sq_pos_of_pos hB) hr).le)
  rw [← gain_difference g i a _ z A hB hr] at hk
  linarith only [hk,hm]

theorem comparison_of_gain (g : Gate) (i : Side) {a : ℝ} (ha : 0 < a) (ha' : a < g.u)
    {Y : ℝ → ℕ} (h : Growth Y)
    (hbound : ∀ b : ℝ, b < d i * coefficient g.u →
      ∀ᶠ z : ℝ in atTop, ∀ A : ℕ → ℕ, b ≤ gain i (Y z) z A) :
    ∀ᶠ z in atTop, ∀ A : ℕ → ℕ,
      0 ≤ σ i * (B z)^2 * ((N (Y z) z A : ℝ) / ((Y z : ℝ) * V (w z)) - P g i a (Y z) z) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show d i * (coefficient g.u-a) < d i * coefficient g.u
    from mul_lt_mul_of_pos_left (by linarith) (d_pos i))
  filter_upwards [(reference_gain_limit g i ha' h).eventually_le_const hb, hbound b hb',
    B_tendsto.eventually_gt_atTop 0, rate_pos] with z hm hg hB hr
  intro A
  have hk := sub_nonneg.mpr (hm.trans (hg A))
  rw [gain_difference g i a _ z A hB hr] at hk
  exact nonneg_of_mul_nonneg_right hk (div_pos (V_pos _) (mul_pos (sq_pos_of_pos hB) hr))

end
end JacobsthalResearch.Sieve
