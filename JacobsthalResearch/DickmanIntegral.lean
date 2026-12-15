import OAI.NumberTheory.Jacobsthal.Renewal.DickmanMoments

open Real Set Filter MeasureTheory
open scoped Topology
open OAI.Erdos970 ErdosAverageCertificates
open NumberTheoryLean.Dickman Erdos970Dependency.StandardBoundary

namespace JacobsthalResearch.DickmanIntegral
noncomputable section

def kernel (t x : ℝ) := rho x * exp (-t * x)
def transform (t : ℝ) := ∫ x in Ioi 0, kernel t x

theorem rho_int : IntegrableOn rho (Ioi 0) := by
  simpa only [pow_zero, one_mul] using rho_moment_integrable 0

theorem xrho_int : IntegrableOn (fun x => x * rho x) (Ioi (0:ℝ)) := by
  simpa only [pow_one] using rho_moment_integrable 1

theorem kernel_cont (t : ℝ) : Continuous (kernel t) :=
  rho_continuous.mul (by fun_prop)

theorem kernel_le {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) : ‖kernel t x‖ ≤ rho x := by
  rw [kernel, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rho_nonneg _) (exp_pos _).le)]
  exact mul_le_of_le_one_right (rho_nonneg _) (exp_le_one_iff.mpr (by nlinarith))

theorem kernel_int {t : ℝ} (ht : 0 ≤ t) : IntegrableOn (kernel t) (Ioi 0) := by
  apply rho_int.mono' (kernel_cont t).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact kernel_le ht (le_of_lt hx)

theorem kernel_moment_int {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x => x * kernel t x) (Ioi 0) := by
  apply xrho_int.mono' (continuous_id.mul (kernel_cont t)).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  change ‖x * kernel t x‖ ≤ x * rho x
  rw [norm_mul, Real.norm_of_nonneg hx0]
  exact mul_le_mul_of_nonneg_left (kernel_le ht hx0) hx0

theorem transform_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt transform (-(∫ x in Ioi 0, x * kernel t x)) t := by
  let F' := fun s x : ℝ => -(x * kernel s x)
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (kernel s) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun s => (kernel_cont s).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (F' t) (volume.restrict (Ioi 0)) :=
    (continuous_id.mul (kernel_cont t)).neg.aestronglyMeasurable
  have hb : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), ∀ s ∈ Ioi (0:ℝ),
      ‖F' s x‖ ≤ x * rho x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro s hs
    have hx0 : 0 ≤ x := le_of_lt hx
    simp only [F', norm_neg, norm_mul, Real.norm_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_left (kernel_le (le_of_lt hs) hx0) hx0
  have hd : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), ∀ s ∈ Ioi (0:ℝ),
      HasDerivAt (kernel · x) (F' s x) s := by
    filter_upwards with x
    intro s _
    apply (((hasDerivAt_id' s).neg.mul_const x).exp.const_mul (rho x)).congr_deriv
    dsimp [F', kernel]
    ring
  rw [← integral_neg]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel) (F' := F') (Ioi_mem_nhds ht) hm (kernel_int ht.le) hm' hb xrho_int hd).2

theorem transform_zero : Tendsto transform (𝓝[>] (0:ℝ)) (𝓝 (∫ x in Ioi 0, rho x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (F := kernel) rho
    (.of_forall fun t => (kernel_cont t).aestronglyMeasurable) ?_ rho_int ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact kernel_le (le_of_lt ht) (le_of_lt hx)
  · filter_upwards with x
    have h : Continuous (fun t : ℝ => kernel t x) := by unfold kernel; fun_prop
    simpa [ContinuousWithinAt, kernel] using (h.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)

theorem transform_top : Tendsto (fun t => t * transform t) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t : ℝ => 1 - exp (-t))
    (h := fun _ => 1) (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_exp_neg_atTop_nhds_zero) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi (kernel_int ht.le) (zero_le_one' ℝ)
    have hpart : (∫ x : ℝ in 0..1, kernel t x) = ∫ x : ℝ in 0..1, exp (-t*x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (zero_le_one' ℝ)] at hx
      rw [kernel, rho_initial hx.2, one_mul]
    have hn : 0 ≤ ∫ x in Ioi 1, kernel t x :=
      setIntegral_nonneg measurableSet_Ioi (fun x _ => mul_nonneg (rho_nonneg _) (exp_pos _).le)
    rw [hpart, intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr ht.ne'),
        integral_exp, mul_one, mul_zero, exp_zero, smul_eq_mul] at hsub
    have he : t * ((-t)⁻¹ * (exp (-t) - 1)) = 1 - exp (-t) := by field_simp; ring
    unfold transform
    rw [← he, ← hsub]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hn) ht.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have h : transform t ≤ ∫ x in Ioi (0:ℝ), exp (-t*x) := by
      refine setIntegral_mono_on (kernel_int ht.le) (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0)
        measurableSet_Ioi ?_
      intro x hx
      have hr : rho x ≤ 1 := by
        simpa [rho_initial (zero_le_one' ℝ)] using rho_antitone (show 0 ≤ x from le_of_lt hx)
      exact mul_le_of_le_one_left (exp_pos _).le hr
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ht), mul_zero, exp_zero, neg_div_neg_eq] at h
    exact (mul_le_mul_of_nonneg_left h ht.le).trans_eq (by field_simp)

theorem unit_identity (t : ℝ) :
    (∫ x : ℝ in 0..1, kernel t x - t * (x * kernel t x)) = exp (-t) := by
  have h : (∫ x : ℝ in 0..1, kernel t x - t * (x * kernel t x)) =
      1 * exp (-t * 1) - 0 * exp (-t * 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x => x * exp (-t*x)) zero_le_one (by fun_prop) ?_
      (((kernel_cont t).sub (continuous_const.mul (continuous_id.mul
        (kernel_cont t)))).intervalIntegrable _ _)
    intro x hx
    rw [kernel, rho_initial hx.2.le]
    apply ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_mul (-t)).exp).congr_deriv
    ring
  simpa using h

theorem transform_ode {t : ℝ} (ht : 0 < t) :
    t * deriv transform t = (exp (-t) - 1) * transform t := by
  let g := fun x => kernel t x - t * (x * kernel t x)
  let q := fun x => exp (-t) * kernel t (x-1)
  have hint := kernel_int ht.le
  have hxi := kernel_moment_int ht.le
  have hgi : IntegrableOn g (Ioi 0) := hint.sub (hxi.const_mul t)
  have hqi : IntegrableOn q (Ioi 1) := by
    have hh : IntegrableOn (fun x => kernel t (x - 1)) (Ioi 1) := by
      simpa only [← sub_eq_add_neg] using (halfline_shift 1 (-1) (kernel t)).2.mp
        (by simpa only [show (1:ℝ) + -1 = 0 by norm_num] using hint)
    exact hh.const_mul _
  have heq : (∫ x in Ioi 1, q x) = exp (-t) * transform t := by
    unfold q transform
    rw [integral_const_mul]
    congr 1
    simpa only [show (1:ℝ) + -1 = 0 by norm_num, ← sub_eq_add_neg] using
      (halfline_shift 1 (-1) (kernel t)).1.symm
  have hd : ∀ x ∈ Ioi (1:ℝ), HasDerivAt (fun y => y * kernel t y) (g x - q x) x := by
    intro x hx
    have h0 : x ≠ 0 := by have : 1 < x := hx; linarith
    apply ((hasDerivAt_id' x).mul ((rho_hasDerivAt hx).mul
      ((hasDerivAt_id' x).const_mul (-t)).exp)).congr_deriv
    have hs : exp (-t * (x-1)) = exp (-t * x) / exp (-t) := by
      rw [← Real.exp_sub]; congr 1; ring
    dsimp only [g, q, kernel, Pi.mul_apply]
    rw [hs]
    field_simp
    ring
  have hl : Tendsto (fun x => x * kernel t x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x => x * rho x) atTop (𝓝 0) := by
      simpa only [pow_one] using rho_moment_tendsto_zero 1
    have h2 := tendsto_exp_atBot.comp (tendsto_const_nhds (x := -t) |>.neg_mul_atTop (neg_lt_zero.mpr ht) tendsto_id)
    simpa only [Function.comp_def, id_eq, kernel, mul_assoc, zero_mul] using h1.mul h2
  have hgi' := hgi.mono_set (Ioi_subset_Ioi (zero_le_one' ℝ))
  have hc : Continuous (fun x => x * kernel t x) := continuous_id.mul (kernel_cont t)
  have htail := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd (hgi'.sub hqi) hl
  change (∫ x in Ioi 1, g x - q x) = 0 - 1 * kernel t 1 at htail
  rw [integral_sub hgi' hqi, heq, show kernel t 1 = exp (-t) by simp [kernel, rho_initial]] at htail
  have hu := intervalIntegral.integral_Ioi_sub_Ioi hgi (zero_le_one' ℝ)
  have hg : (∫ x in Ioi 0, g x) = transform t + t * deriv transform t := by
    rw [(transform_deriv ht).deriv]
    unfold g transform
    rw [integral_sub hint (hxi.const_mul t), integral_const_mul]
    ring
  rw [hg, show (∫ x : ℝ in 0..1, g x) = exp (-t) from unit_identity t] at hu
  linarith

-- 两个互补延迟方程的 Laplace 变换相乘，归一化后导数为零。
def paired (t : ℝ) := t * transform t * (1 + buchstabLaplace t)

theorem paired_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt paired 0 t := by
  have hD := (transform_deriv ht).differentiableAt.hasDerivAt
  have hW := (hasDerivAt_buchstabLaplace ht).differentiableAt.hasDerivAt
  apply (((hasDerivAt_id' t).mul hD).mul (hW.const_add 1)).congr_deriv
  simp only [Pi.mul_apply]
  linear_combination (1 + buchstabLaplace t) * transform_ode ht +
    transform t * buchstabLaplace_ode ht

theorem paired_one {t : ℝ} (ht : 0 < t) : paired t = 1 := by
  have htop : Tendsto paired atTop (𝓝 1) := by
    unfold paired
    simpa only [add_zero, mul_one] using
      transform_top.mul (tendsto_buchstabLaplace_atTop.const_add 1)
  have heq : paired =ᶠ[atTop] (fun _ => paired t) := by
    filter_upwards [eventually_ge_atTop t] with x hx
    have hc : ContinuousOn paired (Icc t x) :=
      fun u hu => (paired_deriv (ht.trans_le hu.1)).continuousAt.continuousWithinAt
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun _ => (0:ℝ)) hx hc (fun u hu => paired_deriv (ht.trans hu.1))
      intervalIntegrable_const
    exact sub_eq_zero.mp (by simpa using hi.symm)
  exact tendsto_nhds_unique tendsto_const_nhds (htop.congr' heq)

theorem rho_integral_exact : (∫ x in Ioi 0, rho x) = exp eulerMascheroniConstant := by
  have hz : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := transform_zero.mul (hz.add tendsto_mul_buchstabLaplace_zero_right)
  have hl : Tendsto (fun _ => (1:ℝ)) (𝓝[>] (0:ℝ))
      (𝓝 ((∫ x in Ioi 0, rho x) * (0 + buchstabLimit))) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← paired_one (show 0 < t from ht), paired]
    ring
  have he := tendsto_nhds_unique hl (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add, buchstabLimit_eq_exp_neg_eulerMascheroniConstant,
      Real.exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_pos _).ne', one_mul] at he
  exact he

end
end JacobsthalResearch.DickmanIntegral
