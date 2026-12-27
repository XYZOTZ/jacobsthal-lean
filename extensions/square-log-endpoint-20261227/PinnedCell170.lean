import PrimeCell170
open Real Set MeasureTheory Filter Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions Erdos970Dependency.StandardBoundary
namespace JacobsthalQueue.Cell
noncomputable section

/-- Parent's even branch is extended below two; the lower child still uses
the ordinary f, which is zero at and below two. -/
def extendedEven (s : ℝ) : ℝ := if s≤2 then sieveA*log (s-1)/s else f sieveA s

theorem even_formula {s : ℝ} (hs : s≤4) : extendedEven s = sieveA*log (s-1)/s := by
  unfold extendedEven
  split_ifs with h
  · rfl
  · exact f_first_formula _ (le_of_not_ge h) hs

theorem even_mass {s : ℝ} (hs : 1<s) :
    HasDerivAt (fun t => t*extendedEven t) (F sieveA (s-1)) s := by
  by_cases h : 2<s
  · apply (mass_f_hasDerivAt sieveA h).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [extendedEven,if_neg (not_le.mpr ht)]
  · have hs2 := le_of_not_gt h
    have hp : 0<s-1 := by linarith
    rw [F_initial _ hp (by linarith)]
    have hlog := (((hasDerivAt_id s).sub_const 1).log hp.ne').const_mul sieveA
    have h' : HasDerivAt (fun t : ℝ => sieveA*log (t-1)) (sieveA/(s-1)) s := by
      convert hlog using 1 <;> simp <;> ring
    apply h'.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs (by linarith : s<4)] with t ht
    rw [even_formula ht.2.le];field_simp [show t≠0 by linarith [ht.1]]

theorem odd_mass {s : ℝ} (hs : 0<s) :
    HasDerivAt (fun t => t*F sieveA t) (f sieveA (s-1)) s := by
  by_cases h : 2<s
  · exact mass_F_hasDerivAt _ h
  · have hs2 := le_of_not_gt h
    rw [f_initial _ (by linarith)]
    apply (hasDerivAt_const s sieveA).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs (by linarith : s<3)] with t ht
    rw [F_initial _ ht.1 ht.2.le];field_simp [ht.1.ne']

def C (κ : ℝ) (f : ℝ→ℝ) (R a : ℝ) := κ*(f (R/a)/a)

theorem even_cell_der {R a : ℝ} (κ : ℝ) (ha : 0<a) (hr : 1<R/a) :
    HasDerivAt (C κ extendedEven R) (-κ/a^2 * F sieveA (R/a-1)) a := by
  have hR : R≠0 := by intro h;rw [h,zero_div] at hr;linarith
  convert (Flow.scaled_ref_der extendedEven hR ha.ne' (even_mass hr)).const_mul κ using 1 <;> first | rfl | (simp only [div_eq_mul_inv]; ring)

theorem odd_cell_der {R a : ℝ} (κ : ℝ) (ha : 0<a) (hr : 0<R) :
    HasDerivAt (C κ (F sieveA) R) (-κ/a^2 * f sieveA (R/a-1)) a := by
  convert (Flow.scaled_ref_der (F sieveA) hr.ne' ha.ne' (odd_mass (div_pos hr ha))).const_mul κ using 1 <;> first | rfl | (simp only [div_eq_mul_inv]; ring)

theorem improved_ratio {R R' a x : ℝ} (hR : 0≤R) (ha : 0<a) (hx : a≤x) (hc : R-a≤R') :
    R/x-1 ≤ R'/a := by
  have t := div_le_div_of_nonneg_left hR ha hx
  apply (le_div_iff₀ ha).mpr
  nlinarith only [mul_le_mul_of_nonneg_right t ha.le,div_mul_cancel₀ R ha.ne',hc]

end
end JacobsthalQueue.Cell
