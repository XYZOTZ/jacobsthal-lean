import SmoothFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Real Set MeasureTheory Filter Topology
namespace JacobsthalQueue.Flow
noncomputable section

private theorem iv_der {F : Pair} (hf : PairCont F) (i : Bool) (r b : ℝ) :
    HasDerivAt (fun y => 1 - ∫ x in 1..y, kernel F i r x) (-kernel F i r b) b := by
  have hc : Continuous (fun x : ℝ => kernel F i r x) :=
    (kernel_cont hf i).comp (continuous_const.prodMk continuous_id)
  simpa using (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub (1:ℝ)

theorem even_der {F : Pair} {D r b : ℝ} (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (hb : b∈Ioo 1 D) :
    HasDerivAt (F false r) (-(F true (r-b+1) b)/b) b := by
  have h := iv_der hf false r b
  have he : F false r =ᶠ[𝓝 b] fun y => 1-∫ x in 1..y,kernel F false r x := by
    filter_upwards [Ioo_mem_nhds hb.1 hb.2] with y hy
    rw [fixed _ _ _ ⟨hy.1.le,hy.2.le⟩,←extend_step hy.1.le]
    simp [smooth,max_eq_right hy.1.le]
  simpa [kernel,max_eq_right hb.1.le,neg_div] using h.congr_of_eventuallyEq he

theorem odd_der_inside {F : Pair} {D r b : ℝ} (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (hb : b∈Ioo 1 D) (hr : 3*b<r) :
    HasDerivAt (F true r) (-(max (F false (r-b+1) b) 0)/b) b := by
  have h := iv_der hf true r b
  have he : F true r =ᶠ[𝓝 b] fun y => 1-∫ x in 1..y,kernel F true r x := by
    filter_upwards [Ioo_mem_nhds hb.1 hb.2,Iio_mem_nhds (show b<r/3 by linarith)] with y hy hyr
    rw [fixed _ _ _ ⟨hy.1.le,hy.2.le⟩,←extend_step hy.1.le]
    simp [smooth,capped,min_eq_left (show y≤r/3 from hyr.le),max_eq_right hy.1.le]
  simpa [kernel,max_eq_right hb.1.le,neg_div] using h.congr_of_eventuallyEq he

theorem odd_der_outside {F : Pair} {D r b : ℝ}
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (hb : b∈Ioo 1 D) (hr : r<3*b) :
    HasDerivAt (F true r) 0 b := by
  apply (hasDerivAt_const b (1-∫ x in 1..max 1 (r/3),kernel F true r x)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hb.1 hb.2,Ioi_mem_nhds (show r/3<b by linarith)] with y hy hyr
  rw [fixed _ _ _ ⟨hy.1.le,hy.2.le⟩,←extend_step hy.1.le]
  simp [smooth,capped,min_eq_right (show r/3≤y from hyr.le)]

end
end JacobsthalQueue.Flow