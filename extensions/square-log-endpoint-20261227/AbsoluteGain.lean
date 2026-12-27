import FlowEnvelope
import AreaGain
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Real Set MeasureTheory Filter
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

theorem absTail_of_flow {F : Pair} {D K b : ℝ} (hb : 2≤b) (hstrip : b≤D)
    (hK : 0≤K) (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |F i r x|≤K) : AbsTail F b := by
  have hbi : b∈Icc 1 D := ⟨by linarith,hstrip⟩
  have hD := hbi.1.trans hbi.2
  have hb0 : 0<b := by linarith
  obtain ⟨a,C,ha,hC,hest⟩ := exp_envelope hD hK hf fixed bounded hbi
  have hGauss : IntegrableOn (fun x:ℝ => x^2*exp (-a*x)) (Ioi b) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(2:ℝ)) (p:=1) (by norm_num) (by norm_num) ha
    simpa only [rpow_two,rpow_one] using h.mono_set (Ioi_subset_Ioi hb0.le)
  have hint (v w : ℝ) (hv : v∈Icc 0 1) (hw : 0≤w) :
      IntegrableOn (fun x:ℝ => wt b (x-v)*residual F b (x+w)) (Ioi b) := by
    have hcont : Continuous (fun x:ℝ => wt b (x-v)*residual F b (x+w)) := by
      have hh := (hf true).comp (show Continuous (fun x:ℝ => (x+w,b)) by fun_prop)
      change Continuous (fun x:ℝ => ((x-v)^2/b^2-1)*(F true (x+w) b-1/b))
      exact ((((continuous_id.sub continuous_const).pow 2).div_const _).sub continuous_const).mul
        (hh.sub continuous_const)
    apply (hGauss.const_mul (2*C)).mono' hcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hx2 : 2≤x := hb.trans hx.le
    have hx0 : 0≤x := by linarith
    have hbase : 1≤b^2 := one_le_pow₀ hbi.1
    have hxe : 1≤x^2 := one_le_pow₀ (by linarith)
    have hs : (x-v)^2≤x^2 := by
      nlinarith [mul_nonneg hv.1 (show 0≤2*x-v by linarith [hv.2])]
    have hq : (x-v)^2/b^2 ≤ x^2 := (div_le_iff₀ (sq_pos_of_pos hb0)).mpr
      (hs.trans (le_mul_of_one_le_right (sq_nonneg x) hbase))
    have hwt : |wt b (x-v)| ≤ 2*x^2 := by
      unfold wt; apply abs_le.mpr
      constructor <;> linarith [div_nonneg (sq_nonneg (x-v)) (sq_nonneg b)]
    have he : |residual F b (x+w)|≤C*exp (-a*x) := by
      apply (hest true (x+w)).trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg ha.le hw]
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ (2*x^2)*(C*exp (-a*x)) := mul_le_mul hwt he (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨?_,?_,?_⟩
  · simpa using hint 0 0 (by constructor <;> norm_num) (le_refl _)
  · simpa using hint 0 1 (by constructor <;> norm_num) (by norm_num)
  · simpa using (hint 1 0 (by constructor <;> norm_num) (le_refl _)).mono_set
      (Ioi_subset_Ioi (show b≤b+1 by linarith))

/-- Actual uniform correction from the original flow, with no weighted
integrability or Gaussian-decay premises. The remaining identification of
A′ with the sum of the two kernels is a separate analytic step. -/
theorem area_lower_of_flow {F : Pair} {D K b : ℝ} (hb : 2≤b) (hstrip : b≤D)
    (hK : 0≤K) (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |F i r x|≤K) :
    dFloor b ≤ OddArea F b + EvenArea F b :=
  area_lower hb hstrip hK hf fixed bounded (absTail_of_flow hb hstrip hK hf fixed bounded)

end
end JacobsthalQueue.Fixed
