import WeightedShift
open Real Set MeasureTheory Filter
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section
def residual (F : Pair) (b r : ℝ) := F true r b-1/b
def OddArea (F : Pair) (b : ℝ) := ∫ r in Ioi b,wt b r*(F true r b-F true (r+1) b)
def EvenArea (F : Pair) (b : ℝ) := ∫ r in Ioi (2*b),
  (r^2/b^2)*(max (F false (r+1) b) 0-F false r b)
def AbsTail (F : Pair) (b : ℝ) := 
  IntegrableOn (fun r => wt b r*residual F b r) (Ioi b) ∧
  IntegrableOn (fun r => wt b r*residual F b (r+1)) (Ioi b) ∧
  IntegrableOn (fun r => wt b (r-1)*residual F b r) (Ioi (b+1))

/-- If A′ has the manuscript's pair of kernels (1757), the correction is
at least the explicit slope appearing in (1758). Flow existence and the
short-window estimate 3/r have already been proved separately. -/
theorem area_lower {F : Pair} {D K b : ℝ} (hb : 2≤b) (hstrip : b≤D)
    (hK : 0≤K) (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (bounded : ∀ i r x, x∈Icc 1 D → |F i r x|≤K)
    (habs : AbsTail F b) : dFloor b ≤ OddArea F b + EvenArea F b := by
  have hb1 : b∈Icc 1 D := ⟨by linarith,hstrip⟩
  have hD : 1≤D := hb1.1.trans hb1.2
  have hres (x : ℝ) (_ : b≤x) : 0≤residual F b x :=
    sub_nonneg.mpr (compare_flat hD hK hf fixed bounded x hb1).2
  have hshort (x : ℝ) (h1 : b+1≤x) (h3 : x≤3*b) : 3/x-1/b≤residual F b x :=
    sub_le_sub_right (odd_boundary hD hK hf fixed bounded hb1 (by linarith) h3).2 _
  have hh := translated_gain hb (residual F b) hres hshort habs.1 habs.2.1 habs.2.2
  have he : (∫ x in Ioi b,wt b x*(residual F b x-residual F b (x+1))) = OddArea F b := by
    unfold OddArea; apply integral_congr_ae
    exact Eventually.of_forall fun x => by unfold residual; ring
  rw [he] at hh
  have hnon : 0≤EvenArea F b := by
    apply setIntegral_nonneg measurableSet_Ioi; intro r _
    apply mul_nonneg (div_nonneg (sq_nonneg r) (sq_nonneg b))
    apply sub_nonneg.mpr
    have hm := (order_of_solution F hK (continuous_section hf D) fixed bounded hb1).1
    exact (hm (show r≤r+1 by linarith)).trans (le_max_left ..)
  exact (gain_integral_lower hb).trans (hh.trans (le_add_of_nonneg_right hnon))
end
end JacobsthalQueue.Fixed
