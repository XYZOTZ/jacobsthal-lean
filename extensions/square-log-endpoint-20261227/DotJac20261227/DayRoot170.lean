import DotJac20261227.DayFinalComparison226
import DotJac20261227.OddPrimeMertens177

open Filter Real Finset Set JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayRoot170
noncomputable section
open OAI.Erdos970.ErdosPrimeInputs.MertensStrong

/-- Same sieve product as in the source strong Mertens estimate, including a prime at z. -/
theorem product_eq_source (z : ℝ) : V z = primeProduct z := by
  classical
  unfold V primeProduct
  congr 1
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h,p'⟩
    exact ⟨⟨p'.pos,h⟩,p'⟩
  · rintro ⟨⟨_,h⟩,p'⟩
    exact ⟨h,p'⟩

def normProduct (z : ℝ) : ℝ := E * V z * log z

theorem normProduct_eq_ratio (z : ℝ) :
    normProduct z = primeProduct z / (exp (-eulerMascheroniConstant) / log z) := by
  unfold normProduct E
  rw [product_eq_source,exp_neg]
  simp only [div_div_eq_mul_div,div_inv_eq_mul]
  ring

/-- The actual Mertens relative error is o(1/log z). This strength,
not Mertens' main-term equivalence alone, is needed for (1899). -/
theorem relative_error_times_log :
    Tendsto (fun z : ℝ => (normProduct z-1) * log z) atTop (𝓝 0) := by
  obtain ⟨c,C,x₀,hc,_,_,hb⟩ := prime_product_strong
  have raw := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp
    (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  have ht : Tendsto (fun z : ℝ => C*(log z*exp (-c*sqrt (log z)))) atTop (𝓝 0) := by
    have h := raw.const_mul C
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [rate_pos] with z hz
    simp only [Function.comp_apply,rpow_two,sq_sqrt hz.2.2.le]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun _ => norm_nonneg _)
  · filter_upwards [eventually_ge_atTop x₀,rate_pos] with z hz hp
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp.2.2,normProduct_eq_ratio]
    exact (mul_le_mul_of_nonneg_right (hb z hz) hp.2.2.le).trans_eq (by ring)

theorem normProduct_limit : Tendsto normProduct atTop (𝓝 1) := by
  have h := relative_error_times_log.mul (tendsto_inv_atTop_zero.comp tendsto_log_atTop)
  simp only [mul_zero] at h
  have h' : Tendsto (fun z : ℝ => normProduct z-1) atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [rate_pos] with z hz
    change (normProduct z-1) * log z * (log z)⁻¹ = _
    field_simp [hz.2.2.ne']
  simpa using h'.add_const 1

theorem product_main : Tendsto (fun z => V z*log z) atTop (𝓝 (1/E)) := by
  have h := normProduct_limit.div_const E
  apply h.congr'
  filter_upwards with z
  unfold normProduct
  field_simp [E_pos.ne']

theorem normProduct_shift_error :
    Tendsto (fun z => (normProduct z-1)/shiftScale z) atTop (𝓝 0) := by
  have hv := tendsto_log_atTop.comp tendsto_log_atTop
  have hv2 : Tendsto (fun z : ℝ => (log (log z))^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2≠0)).comp hv
  have h := relative_error_times_log.mul (tendsto_inv_atTop_zero.comp hv2)
  simp only [mul_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun z => by
    change (normProduct z-1)*log z*((log (log z))^2)⁻¹ = _
    unfold shiftScale
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring)

/-- The literal root expression in (1899), with β(z)=1/(EvV(z)). -/
def rootRatio (lam : ℝ) (Y : ℝ→ℕ) (z : ℝ) :=
  (log (Y z : ℝ) / log (log z) + lam * log (log z)) /
    (1 / (E * log (log z) * V z))

theorem root_eq (lam : ℝ) (Y : ℝ→ℕ) :
    ∀ᶠ z : ℝ in atTop, rootRatio lam Y z =
      (s (Y z) z + lam * shiftScale z) * normProduct z := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0,rate_pos] with z hv hz
  change 0 < log (log z) at hv
  unfold rootRatio s shiftScale normProduct
  field_simp [hv.ne',hz.2.2.ne']

theorem actual_1899 {Y : ℝ→ℕ} (hY : Growth Y) (lam : ℝ) :
    Tendsto (fun z => (rootRatio lam Y z - s (Y z) z)/shiftScale z) atTop (𝓝 lam) := by
  have h := (hY.mul normProduct_shift_error).add (normProduct_limit.const_mul lam)
  simp only [mul_zero,mul_one,zero_add] at h
  apply h.congr'
  filter_upwards [root_eq lam Y,rate_pos] with z hr hz
  rw [hr]
  field_simp [hz.2.1.ne']
  ring

theorem lower_of_actual_root {Y : ℝ→ℕ} {error : ℝ→ℝ} {lam C : ℝ}
    (hY : Growth Y) (hC : C < lam) (hlam : 0 < lam)
    (herr : Tendsto (fun z=>error z/squareRate z) atTop (𝓝 0))
    (hcompare : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*lowerReference (rootRatio lam Y z)-error z ≤ (N (Y z) z A:ℝ)/(Y z)) :
    ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*lowerReference (s (Y z) z)+C*squareRate z ≤ (N (Y z) z A:ℝ)/(Y z) :=
  actual_lower_of_1898_1899 hY hC hlam (actual_1899 hY lam) product_main herr hcompare

end
end DotJac20261227.DayRoot170
