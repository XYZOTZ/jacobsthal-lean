import InitialArea
import ErrorDerivative
import OAI.NumberTheory.Jacobsthal.Estimates.StandardBoundaryCoefficient
open Real Set MeasureTheory Filter Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions Erdos970Dependency.StandardBoundary
namespace JacobsthalQueue.Fixed
open Flow
noncomputable section

/-- The reference sieve is the locked upstream one; the initial value of
the actual moving integral is exactly 8/3 with no numerical premise. -/
theorem pinned_initial_area {Q : Pair} {D : ℝ} (hD : 1≤D)
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x) :
    Area Q (f sieveA) (F sieveA) 1=8/3 :=
  true_initial hD fixed _ _ literal_standard_coefficient

theorem pinned_even_error_der {Q : Pair} {D r b : ℝ} (hQ : PairCont Q)
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (hb : b∈Ioo 1 D) (hr : 2*b<r) :
    HasDerivAt (fun y => Q false r y - f sieveA (r/y)/y)
      ((F sieveA ((r-b)/b)/b-Q true (r-b+1) b)/b) b := by
  apply even_error_der (f sieveA) (F sieveA) hQ fixed hb hr
  exact mass_f_hasDerivAt _ ((lt_div_iff₀ (show 0<b by linarith [hb.1])).mpr hr)

theorem pinned_odd_error_inside {Q : Pair} {D r b : ℝ} (hQ : PairCont Q)
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (hb : b∈Ioo 1 D) (hr : 3*b<r) :
    HasDerivAt (fun y => F sieveA (r/y)/y - Q true r y)
      ((max (Q false (r-b+1) b) 0-f sieveA ((r-b)/b)/b)/b) b := by
  apply odd_error_der_inside (f sieveA) (F sieveA) hQ fixed hb hr
  exact mass_F_hasDerivAt _ ((lt_div_iff₀ (show 0<b by linarith [hb.1])).mpr (by linarith [hb.1]))

theorem pinned_odd_error_outside {Q : Pair} {D r b : ℝ}
    (fixed : ∀ i r x, x∈Icc 1 D → Q i r x=step Q i r x)
    (hb : b∈Ioo 1 D) (hr : b<r) (hr' : r<3*b) :
    HasDerivAt (fun y => F sieveA (r/y)/y - Q true r y) 0 b := by
  apply odd_error_der_outside (F sieveA) fixed hb hr hr'
  have hb0 : 0<b := by linarith [hb.1]
  have hlo : 0<r/b := div_pos (hb0.trans hr) hb0
  have hhi : r/b<3 := (div_lt_iff₀ hb0).mpr hr'
  apply (hasDerivAt_const (r/b) sieveA).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hlo hhi] with x hx
  rw [F_initial _ hx.1 hx.2.le]; field_simp [hx.1.ne']

end
end JacobsthalQueue.Fixed