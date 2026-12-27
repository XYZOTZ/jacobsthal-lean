import InitialArea
import FlowSummary
open Real Set MeasureTheory Filter
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

/-- The two exact derivative kernels are nonnegative already on 1≤b≤2,
where the stronger corrected lower bound need not be positive. -/
theorem kernels_nonneg {Q : Pair} {D K b : ℝ} (hb : b∈Icc 1 D)
    (hK : 0≤K) (hf : PairCont Q)
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K) :
    0≤OddArea Q b + EvenArea Q b := by
  obtain ⟨he,ho⟩ := order_of_solution Q hK (continuous_section hf D) fixed bounded hb
  have hb0 : 0<b := by linarith [hb.1]
  apply add_nonneg
  · apply setIntegral_nonneg measurableSet_Ioi
    intro r hr
    change b<r at hr
    have hwt : 0≤wt b r := by
      unfold wt; apply sub_nonneg.mpr
      apply (le_div_iff₀ (sq_pos_of_pos hb0)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr (show b≤r from hr.le)) (show 0≤r+b by linarith [hr.le])]
    exact mul_nonneg hwt (sub_nonneg.mpr (ho (show r≤r+1 by linarith)))
  · apply setIntegral_nonneg measurableSet_Ioi
    intro r _
    exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (sub_nonneg.mpr ((he (show r≤r+1 by linarith)).trans (le_max_left ..)))

/-- Full (1755) for the genuine area, conditional only on the reference
coefficient and the integration/Leibniz identification, not A(2) or A′ bounds. -/
theorem actual_gain_of_identification {Q : Pair} {D K b : ℝ} (L U : ℝ→ℝ)
    (hb : 2≤b) (hstrip : b≤D) (hK : 0≤K) (hf : PairCont Q)
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |Q i r x|≤K)
    (literal : (∫ x in Ioi 1,(x^2-1)*(1-L (x+1))) -
      (∫ x in Ioi 0,x^2*(1-U (x+1)))=8/3)
    (hac12 : AbsolutelyContinuousOnInterval (Area Q L U) 1 2)
    (hac2b : AbsolutelyContinuousOnInterval (Area Q L U) 2 b)
    (idA : ∀ᵐ x ∂volume.restrict (Icc 1 b), deriv (Area Q L U) x = OddArea Q x + EvenArea Q x) :
    8/3+4*log (b/2)-(2+3*log 3)*(1/2-1/b) ≤ Area Q L U b ∧
    4*log (b/2)<Area Q L U b := by
  have h01 : (1:ℝ) ≤ 2 := by norm_num
  have sub12 : Icc (1:ℝ) 2 ⊆ Icc 1 b := Icc_subset_Icc_right hb
  have sub2b : Icc (2:ℝ) b ⊆ Icc 1 b := Icc_subset_Icc_left h01
  have hA12 := ae_mono (Measure.restrict_mono sub12 (le_refl volume)) idA
  have hA2b := ae_mono (Measure.restrict_mono sub2b (le_refl volume)) idA
  have non : (fun _ : ℝ => (0:ℝ)) ≤ᵐ[volume.restrict (Icc 1 2)] deriv (Area Q L U) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc,hA12] with x hx h
    exact h ▸ kernels_nonneg ⟨hx.1,hx.2.trans (hb.trans hstrip)⟩ hK hf fixed bounded
  have hm := intervalIntegral.integral_mono_ae_restrict h01 intervalIntegrable_const
    hac12.intervalIntegrable_deriv non
  rw [hac12.integral_deriv_eq_sub] at hm
  have h1 := true_initial (h01.trans (hb.trans hstrip)) fixed L U literal
  simp only [intervalIntegral.integral_zero] at hm
  exact gain_from_kernels hb hstrip hK hf fixed bounded (by linarith) hac2b hA2b
end
end JacobsthalQueue.Fixed