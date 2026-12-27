import FlowBrackets
import GainAE
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! §158.2: translate the unbounded first integral and keep its boundary
gain; signs outside the finite window are justified, not discarded by fiat. -/
open Real Set MeasureTheory
namespace JacobsthalQueue.Fixed
noncomputable section

theorem shift_one (f : ℝ→ℝ) (b : ℝ) :
    (∫ x in Ioi b,f (x+1)) = ∫ x in Ioi (b+1), f x := by
  rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioi]
  have h : (Ioi b).indicator (fun x => f (x+1)) =
      fun x => (Ioi (b+1)).indicator f (x+1) := by
    funext x
    by_cases hx : b<x
    · have hh : b+1<x+1 := by linarith
      simp [indicator_of_mem,mem_Ioi,hx,hh]
    · have hh : ¬b+1<x+1 := by linarith
      simp [indicator_of_notMem,mem_Ioi,hx,hh]
  rw [h,integral_add_right_eq_self]

def wt (b x : ℝ) := x^2/b^2-1

theorem translated_gain {b : ℝ} (hb : 2≤b) (U : ℝ→ℝ)
    (hU : ∀ x, b≤x → 0≤U x)
    (hshort : ∀ x, b+1≤x → x≤3*b → 3/x-1/b ≤ U x)
    (h0 : IntegrableOn (fun x => wt b x * U x) (Ioi b))
    (h1 : IntegrableOn (fun x => wt b x * U (x+1)) (Ioi b))
    (h2 : IntegrableOn (fun x => wt b (x-1) * U x) (Ioi (b+1))) :
    (∫ x in (b+1)..(3*b),gainDensity b x) ≤
      ∫ x in Ioi b, wt b x*(U x-U (x+1)) := by
  let t (x : ℝ) := wt b x*U x
  let v (x : ℝ) := wt b (x-1)*U x
  let d (x : ℝ) := (wt b x-wt b (x-1))*U x
  have h01 : b≤b+1 := by linarith
  have h03 : b+1≤3*b := by linarith
  have hb0 : 0<b := by linarith
  have h0' : IntegrableOn t (Ioi (b+1)) := h0.mono_set (Ioi_subset_Ioi h01)
  have hv : IntegrableOn v (Ioi (b+1)) := h2
  have hid : d=t-v := by funext x; simp [d,t,v,sub_mul]
  have hdi : IntegrableOn d (Ioi (b+1)) := hid ▸ h0'.sub hv
  have sh := shift_one v b
  have hs : (∫ x in Ioi b, wt b x*U (x+1)) = ∫ x in Ioi (b+1),v x := by
    simpa [v] using sh
  have hid' : (∫ x in Ioi b, wt b x*(U x-U (x+1))) =
      (∫ x in b..(b+1),t x) + ∫ x in Ioi (b+1),d x := by
    simp_rw [mul_sub]
    rw [integral_sub h0 h1,hs,hid]
    rw [show (∫ x in Ioi (b+1), (t-v) x) = (∫ x in Ioi (b+1),t x)-(∫ x in Ioi (b+1),v x)
      from integral_sub h0' hv]
    linarith only [intervalIntegral.integral_interval_add_Ioi h0 h0']
  have head : 0≤∫ x in b..(b+1),t x := by
    apply intervalIntegral.integral_nonneg h01; intro x hx
    apply mul_nonneg _ (hU x hx.1)
    unfold wt
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (sq_pos_of_pos hb0)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (show 0≤x+b by linarith [hx.1])]
  have coeff (x : ℝ) : wt b x-wt b (x-1)=(2*x-1)/b^2 := by dsimp [wt]; ring
  have nonneg (x : ℝ) (hx : b+1≤x) : 0≤d x := by
    dsimp [d]; rw [coeff]
    exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (hU _ (by linarith))
  have tail : 0≤∫ x in Ioi (3*b),d x :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => nonneg x (h03.trans hx.le))
  have hadd := intervalIntegral.integral_interval_add_Ioi hdi (hdi.mono_set (Ioi_subset_Ioi h03))
  have short : (∫ x in (b+1)..(3*b),gainDensity b x) ≤ ∫ x in (b+1)..(3*b),d x := by
    apply intervalIntegral.integral_mono_on h03
    · apply ContinuousOn.intervalIntegrable; intro x hx; rw [uIcc_of_le h03] at hx
      have hp : 0<x := by linarith [hx.1]
      unfold gainDensity; fun_prop (disch := positivity)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h03]; exact hdi.mono_set Ioc_subset_Ioi_self
    · intro x hx; dsimp only [gainDensity,d]; rw [coeff]
      apply mul_le_mul_of_nonneg_left (hshort _ hx.1 hx.2)
      exact div_nonneg (by linarith [hx.1]) (sq_nonneg _)
  rw [hid']; linarith only [short,head,tail,hadd]

end
end JacobsthalQueue.Fixed
