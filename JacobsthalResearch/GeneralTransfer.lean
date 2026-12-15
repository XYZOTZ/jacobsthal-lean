import JacobsthalResearch.GeneralResults
import JacobsthalResearch.Semantics
import JacobsthalResearch.Transfer
import JacobsthalResearch.Coverage

open Filter Real OAI.Erdos970 NumberTheoryLean
open LargePrimeDeletion SurvivorResidueShift
open scoped Topology Asymptotics

namespace JacobsthalResearch.Sieve
noncomputable section

theorem critical_log_gap {C : ℝ} (hC : 0 < C) :
    Tendsto (fun z => (2*log z - log (criticalLength C z:ℝ))/log (log z)) atTop (𝓝 C) := by
  have ht := ((tendsto_const_nhds (x := log 2)).div_atTop
    (tendsto_log_atTop.comp tendsto_log_atTop)).const_add C
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [critical_length_bounds hC,eventually_gt_atTop (1:ℝ),
      tendsto_log_atTop.eventually_gt_atTop 1] with z hy hz hl
    have hz' := zero_lt_one.trans hz
    have hY := lt_of_lt_of_le (by positivity : 0 < 2*z*√z) hy.1
    have hh := log_le_log hY hy.2.1
    rw [log_div (by positivity) (by positivity),log_pow,log_rpow (log_pos hz)] at hh
    push_cast at hh
    exact (le_div_iff₀ (log_pos hl)).mpr (by linarith)
  · filter_upwards [critical_length_bounds hC,eventually_gt_atTop (1:ℝ),
      tendsto_log_atTop.eventually_gt_atTop 1] with z hy hz hl
    have hz' := zero_lt_one.trans hz
    have h1 := one_le_sqrt.mpr hz.le
    have hY : 1 ≤ (criticalLength C z:ℝ) := by nlinarith [hy.1]
    have hh : z^2/(log z)^C/2 ≤ (criticalLength C z:ℝ) := by
      have hf := Nat.lt_floor_add_one (z^2/(log z)^C)
      unfold criticalLength at *
      linarith
    have ht := log_le_log (by positivity) hh
    rw [log_div (by positivity) (by norm_num),log_div (by positivity) (by positivity),
      log_pow,log_rpow (log_pos hz)] at ht
    push_cast at ht
    have hll := log_pos hl
    simp only [Function.comp_apply]
    field_simp
    linarith

theorem critical_growth {C : ℝ} (hC : 0 < C) : Growth (criticalLength C) := by
  have h := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop)
  have ht := ((critical_log_gap hC).mul h).const_sub 2
  rw [mul_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1] with z hl
  have hll := log_pos hl
  have hl' : 0 < log z := by linarith
  simp only [s,Function.comp_apply,id_eq]
  field_simp
  ring

theorem critical_benchmark {C : ℝ} (hC : 0 < C) :
    Tendsto (fun z => V z * f₀ (s (criticalLength C z) z) / rate z) atTop (𝓝 (-C)) := by
  have hu : ∀ᶠ z in atTop, s (criticalLength C z) z < 2 := by
    filter_upwards [(critical_log_gap hC).eventually_const_lt hC,
      tendsto_log_atTop.eventually_gt_atTop 1] with z hz hl
    have hh := (lt_div_iff₀ (log_pos hl)).mp hz
    exact (div_lt_iff₀ (by linarith : 0 < log z)).mpr (by linarith)
  have hm := moving_slope .even (critical_growth hC) (tendsto_const_nhds (x := (2:ℝ))) hu
  have ht := ((V_log.mul hm).mul (critical_log_gap hC)).neg
  rw [σ,d,one_mul,mul_one,inv_mul_cancel₀ (exp_pos _).ne',one_mul] at ht
  apply ht.congr'
  filter_upwards [hu,tendsto_log_atTop.eventually_gt_atTop 1] with z hlt hl
  rw [model_even (by norm_num : (2:ℝ) ≤ 4),model_even (hlt.le.trans (by norm_num)),
    show f₀ 2 = 0 by norm_num [f₀]]
  have hlog : 0 < log z := by linarith
  have hn := log_pos hl
  have hlt' := sub_pos.mpr hlt
  rw [show 2 * log z - log (criticalLength C z:ℝ) =
      (2-s (criticalLength C z) z)*log z by
    rw [s,sub_mul,div_mul_cancel₀ _ hlog.ne']]
  unfold rate
  field_simp
  ring

/-- (1678) 的精确主系数。先量化任意严格较小的常数，再量化余数。 -/
theorem critical_survivors {C u b : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hC : 0 < C)
    (hb : b < coefficient u - C) :
    ∀ᶠ z : ℝ in atTop, ∀ A : ℕ → ℕ,
      b * (criticalLength C z : ℝ) * log (log z) / (log z)^2 ≤ (N (criticalLength C z) z A:ℝ) := by
  obtain ⟨e,he,he'⟩ := exists_between (show b + C < coefficient u by linarith)
  have hl := bounds_eventually ⟨u,hu,hu'⟩ (critical_growth hC) (sub_pos.mpr he')
  filter_upwards [hl,(critical_benchmark hC).eventually_const_lt (show b-e < -C by linarith),
    rate_pos,critical_length_bounds hC,eventually_gt_atTop (1:ℝ)] with z hz hm hr hy hz'
  intro A
  have hv := (lt_div_iff₀ hr).mp hm
  have hz0 := zero_lt_one.trans hz'
  have hY := lt_of_lt_of_le (by positivity : 0 < 2*z*√z) hy.1
  have ht := (hz A).1
  have hi : b * rate z ≤ (N (criticalLength C z) z A : ℝ) / (criticalLength C z) := by
    change V z * f₀ (s _ z) + (coefficient u - (coefficient u - e)) * rate z ≤ _ at ht
    linarith only [ht,hv]
  apply le_trans _ ((le_div_iff₀ hY).mp hi)
  unfold rate
  exact le_of_eq (by ring)

theorem critical_of_coefficient {C u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hC : 0 < C)
    (hk : C < coefficient u) : CriticalLower C := by
  obtain ⟨b,hb,hb'⟩ := exists_between (sub_pos.mpr hk)
  refine ⟨b,hb,?_⟩
  filter_upwards [critical_survivors hu hu' hC hb'] with z hz
  intro A
  let _ : ArithmeticGate := ⟨2,le_rfl,by norm_num⟩
  have hh := hz (successorResidues A)
  rwa [N,survivors,positive_survivors_card] at hh

theorem cover_of_coefficient {C u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hC : 0 < C)
    (hk : C < coefficient u) :
    ∀ᶠ z : ℝ in atTop, ∀ (a : ℕ → ℤ) (b : ℤ) (H : ℕ),
      Covered z a b H → (H : ℝ) < z^2 / (log z)^C :=
  cover_length_lt hC (critical_of_coefficient hu hu' hC hk)

/-- 每个正 C < K 都给出一个一般 Jacobsthal 上界。 -/
theorem h_power {C u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hC : 0 < C) (hk : C < coefficient u) :
    (fun k : ℕ => (h k : ℝ)) =O[atTop] (fun k : ℕ =>
      (k:ℝ)^2 / ((log k)^(C-2) * log (log k)^2)) := by
  obtain ⟨D,hD,hh⟩ := jacobsthal_of_critical hC (critical_of_coefficient hu hu' hC hk)
  refine Asymptotics.IsBigO.of_bound D ?_
  filter_upwards [hh] with k hk
  obtain ⟨m,hm,hm'⟩ := hk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs]
  rw [mul_div_assoc] at hm'
  exact (Nat.cast_le.mpr ((bound_iff_h_le k m).mp hm)).trans
    (hm'.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hD.le))

theorem corollary203 : ImprovedJacobsthal :=
  improved_of_critical (critical_of_coefficient (u := 2219/1000) (by norm_num) (by norm_num)
    (by norm_num) (by linarith [fixed_margin]))

/-- 用原来的严格余量即可再提高 1/10000000，无需更换分界。 -/
theorem h_power_01753501 :
    (fun k : ℕ => (h k : ℝ)) =O[atTop] (fun k : ℕ =>
      (k:ℝ)^2 / ((log k)^((1753501/10000000:ℚ):ℝ) * log (log k)^2)) := by
  have hh := h_power (C := 21753501/10000000) (u := 2219/1000)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [fixed_margin])
  rw [show (21753501:ℝ)/10000000-2 = ((1753501/10000000:ℚ):ℝ) by norm_num] at hh
  exact hh

end
end JacobsthalResearch.Sieve
