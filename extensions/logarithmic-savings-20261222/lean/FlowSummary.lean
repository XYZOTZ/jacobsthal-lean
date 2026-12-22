import AbsoluteGain
import FixedPointFlow

open Real Set MeasureTheory Filter
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

/-- A single flow supplies the lower correction simultaneously at every
point b of the strip, without an assumed tail or integrability certificate. -/
theorem exists_unconditional_area_gain {D : ℝ} (hD : 1≤D) :
    ∃ F : Pair, PairCont F ∧
      (∀ i r x, x∈Icc 1 D → F i r x=step F i r x) ∧
      (∀ b∈Icc 2 D, dFloor b ≤ OddArea F b + EvenArea F b) := by
  obtain ⟨F,hf,⟨K,hK,hbound⟩,hfix,_⟩ := exists_flow hD
  exact ⟨F,hf,hfix,fun _ hb => area_lower_of_flow hb.1 hb.2 hK hf hfix hbound⟩

/-- Once the weighted-area identity (1757) and the initial value have
been identified for the manuscript's A, the full explicit gain follows. -/
theorem gain_from_kernels {F : Pair} {A : ℝ → ℝ} {D K b : ℝ}
    (hb : 2≤b) (hstrip : b≤D) (hK : 0≤K) (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |F i r x|≤K)
    (h2 : (8/3:ℝ) ≤ A 2) (hac : AbsolutelyContinuousOnInterval A 2 b)
    (idA : ∀ᵐ x ∂volume.restrict (Icc 2 b), deriv A x = OddArea F x + EvenArea F x) :
    8/3+4*log (b/2)-(2+3*log 3)*(1/2-1/b) ≤ A b ∧ 4*log (b/2)<A b := by
  apply fixed_gain_from_AE hb h2 hac
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc, idA] with x hx he
  exact he ▸ area_lower_of_flow hx.1 (hx.2.trans hstrip) hK hf fixed bounded
end
end JacobsthalQueue.Fixed