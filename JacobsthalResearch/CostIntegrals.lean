import JacobsthalResearch.DickmanIntegral
import JacobsthalResearch.Coefficient
import OAI.NumberTheory.Jacobsthal.Estimates.OnePairCost

open Real Set Filter MeasureTheory
open scoped Topology
open OAI.Erdos970 NumberTheoryLean
open FinitePathGeometry BuchstabBridge DerivativeWeights NormalizedDeficits
open Erdos970Dependency.StandardBoundary Erdos970Dependency.InvariantCostBound
open Erdos970Dependency.InvariantDensities Erdos970Dependency.InvariantFiniteness

namespace JacobsthalResearch.Cost
noncomputable section

def weighted (f : ℝ → ℝ) (s : ℝ) := 2 * (s - 1) * f s
def densityLog (d : ℝ → ℝ) (s : ℝ) := d s * log s
def futureLog (d : ℝ → ℝ) (s : ℝ) := d (s-1) * log s

theorem weighted_gap :
    IntegrableOn (weighted gap) (Ioi 1) ∧ (∫ s in Ioi 1, weighted gap s) = meanCost + 1 := by
  have hsh := halfline_shift 0 1 (weighted gap)
  rw [zero_add] at hsh
  have he : ∀ y ∈ Ioi (0:ℝ), weighted gap (y+1) =
      2 * sieveA * (Dickman.rho y - Dickman.rho y / (y+1)) := by
    intro y hy
    have hp : 0 < y := hy
    rw [weighted, gap_eq_rho (by linarith), add_sub_cancel_right]
    field_simp
    ring
  have hi := DickmanIntegral.rho_int.sub rho_quotient_integral.1
  constructor
  · have hh : IntegrableOn (fun y => 2 * sieveA * (Dickman.rho y - Dickman.rho y / (y+1)))
        (Ioi 0) := hi.const_mul (2*sieveA)
    exact hsh.2.mpr (hh.congr_fun (fun y hy => (he y hy).symm) measurableSet_Ioi)
  · rw [hsh.1, setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
      integral_sub DickmanIntegral.rho_int rho_quotient_integral.1,
      rho_quotient_integral.2, DickmanIntegral.rho_integral_exact, meanCost, sieveA]
    ring

theorem weighted_int : IntegrableOn (weighted lowerDeficit) (Ioi 1) ∧
    IntegrableOn (weighted upperDeficit) (Ioi 1) := by
  have hl : ContinuousOn (weighted lowerDeficit) (Ioi 1) :=
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul lowerDeficit_continuous.continuousOn
  have hu : ContinuousOn (weighted upperDeficit) (Ioi 1) :=
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul
      (upperDeficit_continuousOn.mono Ioi_subset_Ici_self)
  constructor
  · apply weighted_gap.1.mono' (hl.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    obtain ⟨ha,hc⟩ := deficits_pos (le_of_lt hs)
    have h0 : 0 ≤ 2 * (s-1) := by linarith [show 1 < s from hs]
    rw [weighted, Real.norm_of_nonneg (mul_nonneg h0 ha.le), weighted, ← deficit_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc.le) h0
  · apply weighted_gap.1.mono' (hu.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    obtain ⟨ha,hc⟩ := deficits_pos (le_of_lt hs)
    have h0 : 0 ≤ 2 * (s-1) := by linarith [show 1 < s from hs]
    rw [weighted, Real.norm_of_nonneg (mul_nonneg h0 hc.le), weighted, ← deficit_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha.le) h0

theorem weighted_total :
    (∫ s in Ioi 2, weighted lowerDeficit s) + (∫ s in Ioi 1, weighted upperDeficit s) = meanCost := by
  have he : (∫ s : ℝ in 1..2, weighted lowerDeficit s) = 1 := by
    calc
      _ = ∫ s : ℝ in 1..2, 2*(s-1) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hs
        rw [weighted, lowerDeficit, LinearSieveFunctions.f_initial sieveA hs.2, sub_zero, mul_one]
      _ = 1 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          (show IntervalIntegrable (fun s : ℝ => s) volume 1 2 from continuous_id.intervalIntegrable _ _) intervalIntegrable_const]
        norm_num
  have hsum : weighted gap = fun s => weighted lowerDeficit s + weighted upperDeficit s := by
    ext s
    simp only [weighted, ← deficit_sum, mul_add]
  have h := weighted_gap.2
  rw [hsum, integral_add weighted_int.1 weighted_int.2] at h
  linarith [intervalIntegral.integral_Ioi_sub_Ioi weighted_int.1 (by norm_num : (1:ℝ) ≤ 2)]

theorem density_log_int (d : ℝ → ℝ) (hi : Integrable d) (hn : ∀ s, 0 ≤ d s)
    (hz : ∀ s, s < 1 → d s = 0)
    {U D : ℝ} (hu : 2 ≤ U) (hD : 0 < D) (hb : ∀ s, U ≤ s → d s ≤ D * exp (-s)) :
    Integrable (densityLog d) := by
  have htail : IntegrableOn (fun x : ℝ => x * exp (-x)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1)
      (by norm_num) (by norm_num) (by norm_num : (0:ℝ)<1)
    simpa only [Real.rpow_one, neg_one_mul] using! h
  have hI : Integrable ((Ioi (0:ℝ)).indicator (fun x : ℝ => D * (x * exp (-x)))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (htail.const_mul D)
  apply ((hi.mul_const U).add hI).mono' (hi.aestronglyMeasurable.mul measurable_log.aestronglyMeasurable)
  filter_upwards with s
  change ‖d s * log s‖ ≤ d s * U + (Ioi (0:ℝ)).indicator (fun x : ℝ => D * (x * exp (-x))) s
  have hp : 0 ≤ (Ioi (0:ℝ)).indicator (fun x : ℝ => D * (x * exp (-x))) s := by
    apply indicator_nonneg
    intro x hx
    have : 0 < x := hx
    positivity
  rcases lt_or_ge s 1 with hs|hs
  · rw [hz s hs, zero_mul, norm_zero, zero_mul, zero_add]; exact hp
  have hs0 : 0 < s := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg (hn s) (log_nonneg hs))]
  have hlog : log s ≤ s := by linarith [log_le_sub_one_of_pos hs0]
  rcases le_total s U with hsU|hsU
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hlog.trans hsU) (hn s)) hp
  rw [indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs0)]
  refine le_add_of_nonneg_of_le (mul_nonneg (hn s) (by linarith)) ?_
  exact (mul_le_mul (hb s hsU) hlog (log_nonneg hs) (by positivity)).trans_eq (by ring)

theorem log_int : Integrable (densityLog evenDensity) ∧ Integrable (densityLog oddDensity) := by
  obtain ⟨D,U,hD,hU,h⟩ := weights_exp_majorant
  constructor
  · apply density_log_int _ evenDensity_integrable evenDensity_nonneg _ hU hD
    · intro s hs
      rw [evenDensity, indicator_of_mem (show s ∈ Ici (2:ℝ) from hU.trans hs)]
      exact (h s hs).1
    · intro s hs
      rw [evenDensity, indicator_of_notMem (show s ∉ Ici (2:ℝ) from not_le.mpr (show s < 2 by linarith))]
  · apply density_log_int _ oddDensity_integrable oddDensity_nonneg _ hU hD
    · intro s hs
      have hs1 : 1 ≤ s := by linarith
      rw [oddDensity, indicator_of_mem (show s ∈ Ici (1:ℝ) from hs1)]
      exact (mul_le_of_le_one_left (phiOdd_pos _).le (oddFactor_bounds hs1).2).trans (h s hs).2
    · intro s hs
      rw [oddDensity, indicator_of_notMem (show s ∉ Ici (1:ℝ) from not_le.mpr hs)]

theorem support_integral {a : ℝ} {f : ℝ → ℝ} (hz : ∀ s, s < a → f s = 0) :
    (∫ s in Ioi a, f s) = ∫ s, f s := by
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1
  ext s
  by_cases hs : s ∈ Ici a
  · exact indicator_of_mem hs f
  rw [indicator_of_notMem hs, hz s (lt_of_not_ge hs)]

theorem shift_log (a : ℝ) (d : ℝ → ℝ) (hz : ∀ s, s < a → d s = 0)
    (hz1 : ∀ s, s < 1 → d s = 0)
    (hl : Integrable (densityLog d)) (hc : Integrable (fun s => d s * cost s)) :
    IntegrableOn (futureLog d) (Ioi (a+1)) ∧
      (∫ s in Ioi (a+1), futureLog d s) =
        (∫ s, d s * cost s) + ∫ s, densityLog d s := by
  let g := fun s => d s * cost s + densityLog d s
  have hg : Integrable g := hc.add hl
  have he : (fun s => futureLog d (s+1)) = g := by
    ext s
    simp only [g, futureLog, add_sub_cancel_right, densityLog, cost]
    rcases lt_or_ge s 1 with hs|hs
    · simp [hz1 s hs]
    have hs0 : 0 < s := by linarith
    rw [show 1 + 1 / s = (s+1) / s by field_simp, log_div (by linarith) hs0.ne']
    ring
  have hsh := halfline_shift a 1 (futureLog d)
  rw [he] at hsh
  refine ⟨hsh.2.mpr hg.integrableOn, ?_⟩
  rw [hsh.1, support_integral (f := g) (fun s hs => by simp [g, densityLog, hz s hs])]
  exact integral_add hc hl

theorem shift_odd : IntegrableOn (futureLog oddDensity) (Ioi 2) ∧
    (∫ s in Ioi 2, futureLog oddDensity s) =
      (∫ s, oddCost s) + ∫ s, densityLog oddDensity s := by
  have hz : ∀ s, s < 1 → oddDensity s = 0 :=
    fun s hs => indicator_of_notMem (show s ∉ Ici (1:ℝ) from not_le.mpr hs) _
  simpa only [one_add_one_eq_two, oddCost] using
    shift_log 1 oddDensity hz hz log_int.2 oddCost_integrable

theorem shift_even : IntegrableOn (futureLog evenDensity) (Ioi 1) ∧
    (∫ s in Ioi 1, futureLog evenDensity s) =
      (∫ s, evenCost s) + ∫ s, densityLog evenDensity s := by
  have hz : ∀ s, s < 2 → evenDensity s = 0 :=
    fun s hs => indicator_of_notMem (show s ∉ Ici (2:ℝ) from not_le.mpr hs) _
  simpa only [zero_add, evenCost] using shift_log 0 evenDensity
    (fun s hs => hz s (by linarith)) (fun s hs => hz s (by linarith)) log_int.1 evenCost_integrable

theorem log_even : (∫ s in Ioi 2, densityLog evenDensity s) = ∫ s, densityLog evenDensity s := by
  apply support_integral
  intro s hs
  rw [densityLog, evenDensity, indicator_of_notMem (show s ∉ Ici (2:ℝ) from not_le.mpr hs),zero_mul]

theorem log_odd : (∫ s in Ioi 1, densityLog oddDensity s) = ∫ s, densityLog oddDensity s := by
  apply support_integral
  intro s hs
  rw [densityLog, oddDensity, indicator_of_notMem (show s ∉ Ici (1:ℝ) from not_le.mpr hs),zero_mul]

end
end JacobsthalResearch.Cost
