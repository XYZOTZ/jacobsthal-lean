import JacobsthalResearch.Coefficient

open Filter Real Set
open scoped Topology

namespace JacobsthalResearch.EulerUpper
noncomputable section

-- 取相邻阶的修正项，得到从上方逼近的数列。
def correction (x : ℝ) : ℝ := -x / 2 + x ^ 2 / 12

def correctedHarmonic (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - log n + correction (n : ℝ)⁻¹

private def increment (x : ℝ) : ℝ :=
  x / (1 + x) - log (1 + x) + correction (x / (1 + x)) - correction x

private theorem correction_deriv {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) :
    HasDerivAt (fun u => correction (f u))
      (-d / 2 + (2 * f x * d) / 12) x := by
  have hd := (hf.neg.div_const 2).add ((hf.pow 2).div_const 12)
  norm_num at hd
  exact hd

private theorem increment_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt increment (-(x ^ 4 / (6 * (1+x) ^ 3))) x := by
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

private theorem increment_nonpos {x : ℝ} (hx : 0 ≤ x) : increment x ≤ 0 := by
  have hm : AntitoneOn increment (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    · exact fun u hu => (increment_deriv hu).continuousAt.continuousWithinAt
    · exact fun u hu => (increment_deriv (interior_subset hu : u ∈ Ici (0:ℝ))).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(increment_deriv hu0).deriv]
      exact neg_nonpos.mpr (by positivity)
  simpa [show increment 0 = 0 by norm_num [increment, correction]] using
    hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

theorem correctedHarmonic_step (n : ℕ) (hn : 1 ≤ n) :
    correctedHarmonic (n + 1) ≤ correctedHarmonic n := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hi := increment_nonpos (x := (n : ℝ)⁻¹) (by positivity)
  have h1 : 1 + (n : ℝ)⁻¹ = ((n : ℝ) + 1) / n := by field_simp
  have h2 : (n : ℝ)⁻¹ / (1 + (n : ℝ)⁻¹) = ((n : ℝ) + 1)⁻¹ := by
    rw [h1]
    field_simp
  rw [increment, h2, h1, log_div (by positivity) hn0.ne'] at hi
  rw [correctedHarmonic, correctedHarmonic, harmonic_succ]
  push_cast
  linarith

theorem gamma_le_correctedHarmonic (n : ℕ) (hn : 1 ≤ n) :
    eulerMascheroniConstant ≤ correctedHarmonic n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Continuous correction := by unfold correction; fun_prop
  have hlim : Tendsto correctedHarmonic atTop (𝓝 eulerMascheroniConstant) := by
    have h := tendsto_harmonic_sub_log.add (hc.continuousAt.tendsto.comp ht)
    rw [show correction 0 = 0 by norm_num [correction], add_zero] at h
    exact h
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n] with m hm
  exact Nat.rel_of_forall_rel_succ_of_le_of_le (· ≥ ·) (f := correctedHarmonic)
    correctedHarmonic_step hn hm

theorem gamma_upper : eulerMascheroniConstant < 0.577216 := by
  apply lt_of_le_of_lt (gamma_le_correctedHarmonic 16 (by norm_num))
  have h16 : log 16 = 4 * log 2 := by
    have h := log_pow (2 : ℝ) 4
    norm_num at h
    exact h
  norm_num [correctedHarmonic, correction]
  linarith [log_two_gt_d9]

theorem exp_gamma_upper : exp eulerMascheroniConstant < 1.781074 := by
  refine lt_trans (exp_lt_exp.mpr gamma_upper) ?_
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by norm_num)) ?_
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

theorem meanCost_upper : meanCost < 4.564603 := by
  unfold meanCost
  have h1 := exp_gamma_lower
  have h2 := exp_gamma_upper
  nlinarith only [mul_pos (sub_pos.mpr h2)
    (show 0 < exp eulerMascheroniConstant + 1.781074 - 1 by linarith)]

end
end JacobsthalResearch.EulerUpper
