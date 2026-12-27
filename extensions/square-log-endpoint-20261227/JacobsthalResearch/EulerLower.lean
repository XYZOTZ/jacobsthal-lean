import Mathlib

open Filter Real Set
open scoped Topology

namespace JacobsthalResearch
noncomputable section

-- 在 Hₙ - log n 上加修正项。取 n = 8 已能达到需要的精度。
def correction (x : ℝ) : ℝ := -x / 2 + x ^ 2 / 12 - x ^ 4 / 120

def correctedHarmonic (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - log n + correction (n : ℝ)⁻¹

private def increment (x : ℝ) : ℝ :=
  x / (1 + x) - log (1 + x) + correction (x / (1 + x)) - correction x

private theorem correction_deriv {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) :
    HasDerivAt (fun u => correction (f u))
      (-d / 2 + (2 * f x * d) / 12 - (4 * f x ^ 3 * d) / 120) x := by
  have hd := ((hf.neg.div_const 2).add ((hf.pow 2).div_const 12)).sub
    ((hf.pow 4).div_const 120)
  norm_num at hd
  exact hd

private theorem increment_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt increment (x ^ 6 * (x ^ 2 + 5 * x + 5) / (30 * (1+x) ^ 5)) x := by
  have ht := hasDerivAt_id' x
  have hs := ht.const_add 1
  have hp : 1 + x ≠ 0 := by positivity
  have hq := ht.div hs hp
  have hd := (((hq.sub (hs.log hp)).add (correction_deriv hq)).sub (correction_deriv ht))
  convert hd using 1
  · rfl
  dsimp
  field_simp
  ring

private theorem increment_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ increment x := by
  have hm : MonotoneOn increment (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact fun u hu => (increment_deriv hu).continuousAt.continuousWithinAt
    · exact fun u hu => (increment_deriv (interior_subset hu : u ∈ Ici (0:ℝ))).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(increment_deriv hu0).deriv]
      positivity
  simpa [show increment 0 = 0 by norm_num [increment, correction]] using
    hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

theorem correctedHarmonic_step (n : ℕ) (hn : 1 ≤ n) :
    correctedHarmonic n ≤ correctedHarmonic (n + 1) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hi := increment_nonneg (x := (n : ℝ)⁻¹) (by positivity)
  have h1 : 1 + (n : ℝ)⁻¹ = ((n : ℝ) + 1) / n := by field_simp
  have h2 : (n : ℝ)⁻¹ / (1 + (n : ℝ)⁻¹) = ((n : ℝ) + 1)⁻¹ := by
    rw [h1]
    field_simp
  rw [increment, h2, h1, log_div (by positivity) hn0.ne'] at hi
  rw [correctedHarmonic, correctedHarmonic, harmonic_succ]
  push_cast
  linarith

theorem correctedHarmonic_le_gamma (n : ℕ) (hn : 1 ≤ n) :
    correctedHarmonic n ≤ eulerMascheroniConstant := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Continuous correction := by unfold correction; fun_prop
  have hlim : Tendsto correctedHarmonic atTop (𝓝 eulerMascheroniConstant) := by
    have h := tendsto_harmonic_sub_log.add (hc.continuousAt.tendsto.comp ht)
    rw [show correction 0 = 0 by norm_num [correction], add_zero] at h
    exact h
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n] with m hm
  exact Nat.rel_of_forall_rel_succ_of_le_of_le (· ≤ ·) (f := correctedHarmonic)
    correctedHarmonic_step hn hm

theorem gamma_lower : 0.5772156 < eulerMascheroniConstant := by
  apply lt_of_lt_of_le _ (correctedHarmonic_le_gamma 8 (by norm_num))
  have h8 : log 8 = 3 * log 2 := by
    have h := log_pow (2 : ℝ) 3
    norm_num at h
    exact h
  norm_num [correctedHarmonic, correction]
  linarith [log_two_lt_d9]

theorem exp_gamma_lower : 1.781072 < exp eulerMascheroniConstant := by
  refine lt_trans ?_ (exp_lt_exp.mpr gamma_lower)
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 10)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

end
end JacobsthalResearch
