import FlowDerivative
open Real Set MeasureTheory Filter Topology
namespace JacobsthalQueue.Flow
noncomputable section

/-- Differentiate a radially rescaled upper or lower reference sieve via
the derivative of s*f(s); no differentiability of f itself is assumed. -/
theorem scaled_ref_der (f : ℝ → ℝ) {r b m : ℝ} (hr : r≠0) (hb : b≠0)
    (hder : HasDerivAt (fun t => t*f t) m (r/b)) :
    HasDerivAt (fun y => f (r/y)/y) (-m/b^2) b := by
  have hu := (hasDerivAt_const b r).div (hasDerivAt_id b) hb
  have h := (hder.comp b hu).div_const r
  convert h.congr_of_eventuallyEq (f₁ := fun y => f (r/y)/y) (by
    filter_upwards [eventually_ne_nhds hb] with y hy
    dsimp; field_simp) using 1 <;> dsimp <;> field_simp <;> ring

theorem even_error_der {F : Pair} {D r b : ℝ} (f U : ℝ→ℝ) (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (hb : b∈Ioo 1 D) (hr : 2*b<r)
    (hbase : HasDerivAt (fun t => t*f t) (U (r/b-1)) (r/b)) :
    HasDerivAt (fun y => F false r y - f (r/y)/y)
      ((U ((r-b)/b)/b-F true (r-b+1) b)/b) b := by
  have hb0 : b≠0 := ne_of_gt (by linarith [hb.1])
  have hr0 : r≠0 := ne_of_gt (by linarith [hb.1])
  have hh := (even_der (r:=r) hf fixed hb).fun_sub (scaled_ref_der f hr0 hb0 hbase)
  rw [show (r-b)/b = r/b-1 by field_simp] 
  convert hh using 1 <;> field_simp <;> ring

theorem odd_error_der_inside {F : Pair} {D r b : ℝ} (f U : ℝ→ℝ) (hf : PairCont F)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (hb : b∈Ioo 1 D) (hr : 3*b<r)
    (hbase : HasDerivAt (fun t => t*U t) (f (r/b-1)) (r/b)) :
    HasDerivAt (fun y => U (r/y)/y - F true r y)
      ((max (F false (r-b+1) b) 0-f ((r-b)/b)/b)/b) b := by
  have hb0 : b≠0 := ne_of_gt (by linarith [hb.1])
  have hr0 : r≠0 := ne_of_gt (by linarith [hb.1])
  have hh := (scaled_ref_der U hr0 hb0 hbase).fun_sub (odd_der_inside hf fixed hb hr)
  rw [show (r-b)/b = r/b-1 by field_simp]
  convert hh using 1 <;> field_simp <;> ring

theorem odd_error_der_outside {F : Pair} {D r b : ℝ} (U : ℝ→ℝ)
    (fixed : ∀ i r x, x∈Icc 1 D → F i r x=step F i r x)
    (hb : b∈Ioo 1 D) (hr : b<r) (hr' : r<3*b)
    (hbase : HasDerivAt (fun t => t*U t) 0 (r/b)) :
    HasDerivAt (fun y => U (r/y)/y - F true r y) 0 b := by
  have hb0 : b≠0 := ne_of_gt (by linarith [hb.1])
  have hr0 : r≠0 := ne_of_gt (by linarith [hb.1])
  simpa using (scaled_ref_der U hr0 hb0 hbase).fun_sub (odd_der_outside fixed hb hr')

end
end JacobsthalQueue.Flow