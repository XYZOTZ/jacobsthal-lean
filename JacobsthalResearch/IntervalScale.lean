import JacobsthalResearch.SieveAnalysis

open Real Filter OAI.Erdos970 NumberTheoryLean
open scoped Topology

namespace JacobsthalResearch.Interval
noncomputable section

def D (C x : ℝ) := log x + C * log (log x)

def bound (C x : ℝ) := 2 * x / D C x

theorem D_pos {C x : ℝ} (hC : 0 ≤ C) (hx : 1 < log x) : 0 < D C x := by
  have hll := log_pos hx
  have hl : 0 < log x := by linarith
  unfold D
  positivity

theorem D_mono {C x y : ℝ} (hC : 0 ≤ C) (hx : 1 < x) (hxy : x ≤ y) :
    D C x ≤ D C y := by
  have h := log_le_log (zero_lt_one.trans hx) hxy
  exact add_le_add h (mul_le_mul_of_nonneg_left (log_le_log (log_pos hx) h) hC)

/-- 把强 Mertens 余项换成足够用于区间上界的显式形式。 -/
theorem product_upper :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z : ℝ in atTop,
      Sieve.V z * exp eulerMascheroniConstant ≤ 1/log z + M/(log z)^2 := by
  obtain ⟨c,C,x₀,hc,hC,hx₀,h⟩ := ErdosPrimeInputs.MertensStrong.prime_product_strong
  refine ⟨2*C/c^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop x₀] with z hz
  have hl := log_pos (show 1 < z by linarith)
  have hp := Real.pow_div_factorial_le_exp (c*√(log z)) (by positivity) 2
  rw [mul_pow,Real.sq_sqrt hl.le] at hp
  norm_num at hp
  have he : C * exp (-c*√(log z)) ≤ (2*C/c^2)/log z := by
    rw [neg_mul, exp_neg]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hp hC.le]
  have hm := ((le_abs_self _).trans (h z hz)).trans he
  rw [← ErdosInverseEuler.smallEuler_eq_primeProduct,exp_neg] at hm
  unfold Sieve.V
  field_simp at hm ⊢
  linarith only [hm]

theorem inv_le_log_sq {z : ℝ} (hz : 1 < z) : 1/z ≤ 2/(log z)^2 := by
  have hl := log_pos hz
  have hz' : 0 < z := by linarith
  have hp := Real.pow_div_factorial_le_exp (log z) hl.le 2
  rw [exp_log hz'] at hp
  norm_num at hp
  field_simp
  linarith

theorem tangent_upper {x y : ℝ} (hx : 0 < x) (hp : 0 < x + y) :
    1/x - y/x^2 ≤ 1/(x+y) := by
  field_simp
  nlinarith [sq_nonneg y]

/-- 第二项系数的严格余量同时吸收 Euler 乘积误差和删去的例外点。 -/
theorem absorb_upper {C K : ℝ} (hC : 0 ≤ C) (hK : C < K) :
    ∀ᶠ z : ℝ in atTop,
      Sieve.V z * exp eulerMascheroniConstant - K * Sieve.rate z / 2 + 1/z ≤
        2 / D C (z^2) := by
  obtain ⟨M,_,h⟩ := product_upper
  filter_upwards [h, eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop
      ((2*(M+2)+C*log 2)/(K-C))] with z hv hz hl ht
  change (2*(M+2)+C*log 2)/(K-C) ≤ log (log z) at ht
  have hi := (div_le_iff₀ (sub_pos.mpr hK)).mp ht
  have hl' : 0 < log z := by linarith
  have hq := log_pos (show 1 < 2 * log z by linarith)
  have hpos : 0 < log z + C * log (2 * log z)/2 := by positivity
  have hb : (M+2)/(log z)^2 - K*Sieve.rate z/2 ≤ -(C*log (2*log z)/2)/(log z)^2 := by
    rw [Sieve.rate, log_mul (by norm_num) hl'.ne']
    field_simp
    linarith
  calc
    _ ≤ 1/log z - (C*log (2*log z)/2)/(log z)^2 := by
      rw [neg_div] at hb
      linarith only [hv,inv_le_log_sq hz,hb,
        show (M+2)/(log z)^2 = M/(log z)^2 + 2/(log z)^2 by ring]
    _ ≤ 1/(log z + C*log (2*log z)/2) := tangent_upper hl' hpos
    _ = _ := by
      rw [D, log_pow]
      push_cast
      rw [show 2 * log z + C * log (2 * log z) = 2 * (log z + C * log (2 * log z)/2) by ring]
      rw [mul_comm 2 (log z + _),div_mul_eq_div_div_swap]
      norm_num

end
end JacobsthalResearch.Interval
