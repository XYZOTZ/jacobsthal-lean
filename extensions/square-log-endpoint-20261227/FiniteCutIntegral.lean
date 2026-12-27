import FiniteCutLipschitz
import Mathlib.Analysis.Calculus.ParametricIntegral
open Real Set MeasureTheory Filter Topology
namespace JacobsthalQueue.Fixed
noncomputable section

/-- Differentiation under the integral with finitely many movable break
points on each parameter line. No derivative is required at a break;
the single slice of breakpoints at the evaluation point must be null. -/
theorem finite_cut_integral_deriv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F dF : ℝ→α→ℝ) (cuts : α→Finset ℝ) (M : α→ℝ) {a b x : ℝ} (hx : x∈Ioo a b)
    (hFmeas : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (F y) μ)
    (hFint : Integrable (F x) μ) (hdmeas : AEStronglyMeasurable (dF x) μ)
    (hint : Integrable M μ)
    (hcont : ∀ᵐ r ∂μ, ContinuousOn (fun y => F y r) (Icc a b))
    (hder : ∀ᵐ r ∂μ, ∀ y∈Ioo a b,y∉cuts r →
      HasDerivAt (fun z => F z r) (dF y r) y ∧ |dF y r|≤M r)
    (hnocut : ∀ᵐ r ∂μ,x∉cuts r) :
    Integrable (dF x) μ ∧ HasDerivAt (fun y => ∫ r,F y r ∂μ) (∫ r,dF x r ∂μ) x := by
  refine hasDerivAt_integral_of_dominated_loc_of_lip (s:=Icc a b)
    (Icc_mem_nhds hx.1 hx.2) hFmeas hFint hdmeas ?_ hint ?_
  · filter_upwards [hcont,hder] with r hcr hdr
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    have sub (u v : ℝ) (hu : u∈Icc a b) (hv : v∈Icc a b) (huv : u≤v) :
        |F v r-F u r|≤M r*(v-u) := by
      apply finite_cut_estimate _ (M r) (cuts r) huv (hcr.mono (Icc_subset_Icc hu.1 hv.2))
      intro z hz hs; exact ⟨_,hdr z ⟨hu.1.trans_lt hz.1,hz.2.trans_le hv.2⟩ hs⟩
    rw [Real.dist_eq,Real.dist_eq,Real.coe_nnabs]
    rcases le_total p q with hpq|hqp
    · rw [abs_sub_comm p q,abs_sub_comm (F p r) (F q r),abs_of_nonneg (sub_nonneg.mpr hpq)]
      exact (sub _ _ hp hq hpq).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr hpq))
    · rw [abs_of_nonneg (sub_nonneg.mpr hqp)]
      exact (sub _ _ hq hp hqp).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr hqp))
  · filter_upwards [hder,hnocut] with r hr hn
    exact (hr x hx hn).1
end
end JacobsthalQueue.Fixed