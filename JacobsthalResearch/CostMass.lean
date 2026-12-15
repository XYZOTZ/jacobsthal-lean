import JacobsthalResearch.CostIntegrals

open Real Set Filter MeasureTheory
open scoped Topology
open OAI.Erdos970 NumberTheoryLean
open FinitePathGeometry BuchstabBridge DerivativeWeights NormalizedDeficits
open Erdos970Dependency.StandardBoundary Erdos970Dependency.InvariantCostBound
open Erdos970Dependency.InvariantDensities Erdos970Dependency.InvariantFiniteness

namespace JacobsthalResearch.Cost
noncomputable section

-- 把两次分部积分合并为逐点原函数，奇数项在 3 处分段。
def primitiveE (s : ℝ) :=
  (s-2) * phiEven s * log s + s * (s-2) * lowerDeficit s

def primitiveO (s : ℝ) :=
  (s+1/s-2) * phiOdd s * log s + (s-1)^2 * upperDeficit s

def diffE (s : ℝ) :=
  densityLog evenDensity s - futureLog oddDensity s + weighted lowerDeficit s

def diffO (s : ℝ) :=
  densityLog oddDensity s - futureLog evenDensity s + weighted upperDeficit s

theorem contE : ContinuousOn primitiveE (Ici 2) := by
  intro s hs
  have hs2 : 2 ≤ s := hs
  have hp := phiEven_continuousAt (show 1 < s by linarith)
  have ha := lowerDeficit_continuous.continuousAt (x := s)
  have h0 : s ≠ 0 := by linarith
  unfold primitiveE
  apply ContinuousAt.continuousWithinAt
  fun_prop

theorem contO : ContinuousOn primitiveO (Ici 1) := by
  intro s hs
  have hs1 : 1 ≤ s := hs
  have hp := phiOdd_continuous.continuousAt (x := s)
  have hc := upperDeficit_continuousOn s hs
  have h0 : s ≠ 0 := by linarith
  unfold primitiveO
  fun_prop

theorem derivE {s : ℝ} (hs : 2 < s) : HasDerivAt primitiveE (diffE s) s := by
  have h0 : s ≠ 0 := by linarith
  have h1 : s - 1 ≠ 0 := by linarith
  have hd := hasDerivAt_id' s
  have hm := hd.sub_const 2
  apply (((hm.mul (phiEven_hasDerivAt (by linarith : 1 < s))).mul (hd.log h0)).add
    ((hd.mul hm).mul (lowerDeficit_hasDerivAt hs))).congr_deriv
  simp only [Pi.mul_apply, diffE, densityLog, futureLog, weighted]
  rw [evenDensity, indicator_of_mem (show s ∈ Ici (2:ℝ) from hs.le),
    oddDensity, indicator_of_mem (show s-1 ∈ Ici (1:ℝ) from (show 1 ≤ s-1 by linarith))]
  dsimp [oddFactor]
  field_simp
  ring

theorem odd_deriv_off {s : ℝ} (h3 : s ≠ 3) :
    HasDerivAt phiOdd (-s / (s-1)^2 * evenDensity (s-1)) s := by
  rcases lt_or_gt_of_ne h3 with h|h
  · rw [evenDensity, indicator_of_notMem (show s-1 ∉ Ici (2:ℝ) from
      not_le.mpr (show s-1 < 2 by linarith)), mul_zero]
    apply (hasDerivAt_const s sieveA).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with t ht
    exact phiOdd_initial (le_of_lt ht)
  · rw [evenDensity, indicator_of_mem (show s-1 ∈ Ici (2:ℝ) from (show 2 ≤ s-1 by linarith))]
    exact phiOdd_hasDerivAt h

theorem derivO {s : ℝ} (hs : 1 < s) (h3 : s ≠ 3) : HasDerivAt primitiveO (diffO s) s := by
  have h0 : s ≠ 0 := by linarith
  have h1 : s - 1 ≠ 0 := by linarith
  have hd := hasDerivAt_id' s
  apply (((((oddFactor_hasDerivAt h0).sub_const 2).mul (odd_deriv_off h3)).mul
    (hd.log h0)).add (((hd.sub_const 1).pow 2).mul (upperDeficit_hasDerivAt hs))).congr_deriv
  simp only [Pi.mul_apply, diffO, densityLog, futureLog, weighted]
  rw [oddDensity, indicator_of_mem (show s ∈ Ici (1:ℝ) from hs.le)]
  dsimp [oddFactor]
  field_simp
  ring

theorem decay (f : ℝ → ℝ) {U D : ℝ}
    (h : ∀ s, U ≤ s → 0 ≤ f s ∧ f s ≤ D * exp (-s)) :
    Tendsto (fun s => s^2 * f s) atTop (𝓝 0) := by
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul D
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop U] with s hs
    exact mul_nonneg (sq_nonneg _) (h s hs).1
  · filter_upwards [eventually_ge_atTop U] with s hs
    exact (mul_le_mul_of_nonneg_left (h s hs).2 (sq_nonneg s)).trans_eq (by ring)

theorem gap_decay : Tendsto (fun s => s^2 * gap s) atTop (𝓝 0) := by
  apply decay gap (U := 2) (D := sieveA * exp 3)
  intro s hs
  have hs1 : 1 ≤ s := by linarith
  rw [gap_eq_rho hs1]
  have hpos := mul_nonneg sieveA_pos.le (Dickman.rho_nonneg (s-1))
  refine ⟨div_nonneg hpos (by linarith), (div_le_self hpos hs1).trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (rho_exp_bound (by linarith : 0 ≤ s-1)) sieveA_pos.le).trans_eq
  rw [mul_assoc sieveA (exp 3), ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

theorem limits : Tendsto primitiveE atTop (𝓝 0) ∧ Tendsto primitiveO atTop (𝓝 0) := by
  obtain ⟨D,U,_,hU,h⟩ := weights_exp_majorant
  have he := decay phiEven (U := U) (D := D) (fun s hs => ⟨(phiEven_pos (by linarith)).le, (h s hs).1⟩)
  have ho := decay phiOdd (U := U) (D := D) (fun s hs => ⟨(phiOdd_pos s).le, (h s hs).2⟩)
  have hEl := he.add gap_decay
  have hOl := ho.add gap_decay
  rw [zero_add] at hEl hOl
  constructor
  · apply squeeze_zero' _ _ hEl
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs
      have h1 : 1 ≤ s := by linarith
      have hp := phiEven_pos (show 1 < s by linarith)
      have ha := (deficits_pos h1).1
      have hl := log_nonneg h1
      unfold primitiveE
      positivity
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs
      have h1 : 1 ≤ s := by linarith
      have h0 : 0 < s := by linarith
      have hp := phiEven_pos (show 1 < s by linarith)
      obtain ⟨ha,hc⟩ := deficits_pos h1
      have hl := log_nonneg h1
      have hu : log s ≤ s := by linarith [log_le_sub_one_of_pos h0]
      unfold primitiveE
      rw [← deficit_sum, sq]
      apply add_le_add
      · rw [mul_right_comm (s-2)]
        gcongr
        linarith
      · gcongr <;> linarith
  · apply squeeze_zero' _ _ hOl
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs
      have h1 : 1 ≤ s := by linarith
      have hp := phiOdd_pos s
      have ha := (deficits_pos h1).2
      have hl := log_nonneg h1
      have hx : 0 ≤ s+1/s-2 := by linarith [show 0 < 1/s by positivity]
      unfold primitiveO
      positivity
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs
      have h1 : 1 ≤ s := by linarith
      have h0 : 0 < s := by linarith
      have hp := phiOdd_pos s
      obtain ⟨ha,hc⟩ := deficits_pos h1
      have hl := log_nonneg h1
      have hu : log s ≤ s := by linarith [log_le_sub_one_of_pos h0]
      have hx : 0 ≤ s+1/s-2 := by linarith [show 0 < 1/s by positivity]
      have hxs : s+1/s-2 ≤ s := by linarith [div_le_self (zero_le_one' ℝ) h1]
      unfold primitiveO
      rw [← deficit_sum]
      apply add_le_add
      · rw [mul_right_comm (s+1/s-2), sq]
        gcongr
      · gcongr <;> linarith

theorem formulaE :
    (∫ s, densityLog evenDensity s) - ((∫ s, oddCost s) + ∫ s, densityLog oddDensity s) +
      (∫ s in Ioi 2, weighted lowerDeficit s) = 0 := by
  have h1 := log_int.1.integrableOn (s := Ioi 2)
  have h2 := shift_odd.1
  have h3 := weighted_int.1.mono_set (Ioi_subset_Ioi (by norm_num : (1:ℝ) ≤ 2))
  have hi : IntegrableOn diffE (Ioi 2) := (h1.sub h2).add h3
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (contE 2 (by simp))
    (fun _ hs => derivE hs) hi limits.1
  unfold diffE at h
  erw [integral_add (h1.sub h2) h3, integral_sub h1 h2, log_even, shift_odd.2,
    show primitiveE 2 = 0 by simp [primitiveE], sub_zero] at h
  exact h

theorem formulaO :
    (∫ s, densityLog oddDensity s) - ((∫ s, evenCost s) + ∫ s, densityLog evenDensity s) +
      (∫ s in Ioi 1, weighted upperDeficit s) = 0 := by
  have h1 := log_int.2.integrableOn (s := Ioi 1)
  have h2 := shift_even.1
  have h3 := weighted_int.2
  have hi : IntegrableOn diffO (Ioi 1) := (h1.sub h2).add h3
  have h13 : (1:ℝ) ≤ 3 := by norm_num
  have hfirst := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := diffO) h13 (contO.mono Icc_subset_Ici_self)
    (fun _ hs => derivO hs.1 hs.2.ne)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h13).mpr (hi.mono_set Ioc_subset_Ioi_self))
  have hlast := integral_Ioi_of_hasDerivAt_of_tendsto
    ((contO 3 h13).mono (Ici_subset_Ici.mpr h13))
    (fun x (hx : x ∈ Ioi (3:ℝ)) => derivO (h13.trans_lt hx) (ne_of_gt hx))
    (hi.mono_set (Ioi_subset_Ioi h13)) limits.2
  have h : (∫ s in Ioi 1, diffO s) = 0 := by
    have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hi h13
    rw [show primitiveO 1 = 0 by norm_num [primitiveO]] at hfirst
    linarith
  unfold diffO at h
  erw [integral_add (h1.sub h2) h3, integral_sub h1 h2, log_odd, shift_even.2] at h
  exact h

/-- 第 147.1 节的平均量，左端直接使用上游的归一化常数。 -/
theorem costMass_eq : costMass = meanCost := by
  unfold costMass
  linarith [formulaE, formulaO, weighted_total]

end
end JacobsthalResearch.Cost
