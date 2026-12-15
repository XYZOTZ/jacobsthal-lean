import JacobsthalResearch.Critical

open Real Filter
open scoped Topology

namespace JacobsthalResearch

/-- 两个独立参数。没有把主项为正或余数误差为小量放进假设。 -/
class Scale where
  C : ℝ
  a : ℝ
  hC : 0 < C
  ha : 0 < a
  ha1 : a ≤ 1

theorem critical_three_halves {C : ℝ} (hC : 0 < C) :
    ∀ᶠ z : ℝ in atTop, z ^ ((3 : ℝ) / 2) ≤ (criticalLength C z : ℝ) := by
  filter_upwards [critical_length_bounds hC, eventually_gt_atTop (0 : ℝ)] with z hb hz
  refine le_trans ?_ hb.1
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hz, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  nlinarith [mul_nonneg hz.le (Real.sqrt_nonneg z)]

noncomputable def rawLength (C L : ℝ) := Real.exp (2 * L) / L ^ C

theorem rawLength_tendsto (C : ℝ) : Tendsto (rawLength C) atTop atTop :=
  tendsto_exp_mul_div_rpow_atTop C 2 (by norm_num)

theorem log_floor_limit (C : ℝ) :
    Tendsto (fun L => log (⌊rawLength C L⌋₊ : ℝ) - (2 * L - C * log L)) atTop (𝓝 0) := by
  have hratio := (tendsto_nat_floor_div_atTop (R := ℝ)).comp (rawLength_tendsto C)
  have hh := (continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
  simp only [log_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), (rawLength_tendsto C).eventually_ge_atTop 2]
    with L hL hY
  have hYpos : 0 < rawLength C L := by linarith
  have hfloor : 0 < (⌊rawLength C L⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr (by linarith : 1 ≤ rawLength C L)
  change log ((⌊rawLength C L⌋₊ : ℝ) / rawLength C L) = _
  rw [log_div hfloor.ne' hYpos.ne']
  congr 1
  rw [rawLength, log_div (exp_ne_zero _) (rpow_pos_of_pos hL C).ne', log_exp, log_rpow hL]

theorem critical_exp (C L : ℝ) :
    criticalLength C (exp L) = ⌊rawLength C L⌋₊ := by
  unfold criticalLength rawLength
  rw [log_exp, pow_two, ← exp_add, two_mul]

theorem critical_log_error (C : ℝ) :
    Tendsto (fun z => log (criticalLength C z : ℝ) - (2 * log z - C * log (log z)))
      atTop (𝓝 0) := by
  apply ((log_floor_limit C).comp tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  simp only [Function.comp_apply, ← critical_exp, exp_log hz]

theorem critical_ratio (C : ℝ) :
    Tendsto (fun z => log (criticalLength C z : ℝ) / log z) atTop (𝓝 2) := by
  have hr : Tendsto (fun z => log (log z) / log z) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have he := (critical_log_error C).div_atTop tendsto_log_atTop
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).sub (hr.const_mul C) |>.add he
  simp only [mul_zero, sub_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have hl := log_pos hz
  field_simp
  ring

end JacobsthalResearch
