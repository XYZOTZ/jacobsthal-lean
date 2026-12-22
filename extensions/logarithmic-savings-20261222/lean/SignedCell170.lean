import PinnedCell170
import OAI.NumberTheory.Jacobsthal.Analysis.WeightFutureIntegrals
open Real Set MeasureTheory Filter Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions NormalizedDeficits DeficitFutureIntegrals DerivativeWeights
namespace JacobsthalQueue.Cell
noncomputable section

theorem lower_order : Monotone (f sieveA) := by
  have tail : MonotoneOn (f sieveA) (Ici 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 2) (f_continuous _).continuousOn
    · intro s hs
      rw [interior_Ici] at hs
      exact (f_hasDerivAt hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      change 2<s at hs
      rw [(f_hasDerivAt hs).deriv]
      exact div_nonneg (phiEven_pos (by linarith)).le (sq_nonneg _)
  intro x y hxy
  by_cases hy : y≤2
  · rw [f_initial sieveA hy,f_initial sieveA (hxy.trans hy)]
  · have hy2 : 2≤y := le_of_not_ge hy
    by_cases hx : x≤2
    · have ht := tail (show (2:ℝ)∈Ici 2 by norm_num) hy2 hy2
      simpa only [f_initial sieveA hx,f_initial sieveA (le_refl (2:ℝ))] using ht
    · exact tail (le_of_not_ge hx) hy2 hxy

theorem upper_order : AntitoneOn (F sieveA) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro s hs
    exact (F_continuousAt sieveA (ne_of_gt hs)).continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    exact (F_hasDerivAt hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    change deriv (F sieveA) s≤0
    rw [(F_hasDerivAt hs).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (phiOdd_pos s).le) (sq_nonneg _)

/-- Lower parent retained cell, including the parent extension around ratio two. -/
theorem retained_even {a p κ R R' : ℝ} (ha : 0<a) (hp : 1<p) (hk : 0≤κ)
    (strip : next a p<R) (step : R-a≤R') :
    0≤C κ extendedEven R a - C κ (F sieveA) R' a/p - C κ extendedEven R (next a p) := by
  have hR := (next_pos ha hp).trans strip
  have dom (x : ℝ) (hx : x∈Icc a (next a p)) : 1<R/x :=
    (one_lt_div (ha.trans_le hx.1)).mpr (hx.2.trans_lt strip)
  have h := one_cell (σ:=1) (v:=F sieveA (R'/a)) ha hp hk
    (C κ extendedEven R) (fun x => F sieveA (R/x-1))
    (fun x hx => (even_cell_der κ (ha.trans_le hx.1) (dom x hx)).continuousAt.continuousWithinAt)
    (fun x hx => even_cell_der κ (ha.trans hx.1) (dom x ⟨hx.1.le,hx.2.le⟩)) (by
      intro x hx
      have hb := improved_ratio hR.le ha hx.1.le step
      have hr := sub_pos.mpr (dom x ⟨hx.1.le,hx.2.le⟩)
      simpa only [one_mul,sub_nonneg] using upper_order (show R/x-1∈Ioi 0 from hr)
        (show R'/a∈Ioi 0 from hr.trans_le hb) hb)
  simp only [one_mul] at h
  convert h using 1 <;> unfold C <;> ring

/-- Upper parent retained cell. Its child uses ordinary f, not the extension. -/
theorem retained_odd {a p κ R R' : ℝ} (ha : 0<a) (hp : 1<p) (hk : 0≤κ)
    (hR : 0<R) (step : R-a≤R') :
    C κ (F sieveA) R a - C κ (f sieveA) R' a/p - C κ (F sieveA) R (next a p) ≤ 0 := by
  have h := one_cell (σ:=-1) (v:=f sieveA (R'/a)) ha hp hk
    (C κ (F sieveA) R) (fun x => f sieveA (R/x-1))
    (fun x hx => (odd_cell_der κ (ha.trans_le hx.1) hR).continuousAt.continuousWithinAt)
    (fun x hx => odd_cell_der κ (ha.trans hx.1) hR) (by
      intro x hx
      have ho := lower_order (improved_ratio hR.le ha hx.1.le step)
      linarith)
  simp only [neg_one_mul, neg_nonneg] at h
  convert h using 1 <;> unfold C <;> ring

/-- If R≤3a on an upper row the child integrand vanishes, even when its
argument falls below zero. Omitting this cell has exactly zero cost. -/
theorem omitted_odd {a p κ R : ℝ} (ha : 0<a) (hp : 1<p) (hR : 0<R) (hs : R≤3*a) :
    C κ (F sieveA) R a = C κ (F sieveA) R (next a p) := by
  have hc (x : ℝ) (hx : a≤x) : C κ (F sieveA) R x=κ*(sieveA/R) := by
    have hx0 := ha.trans_le hx
    unfold C
    rw [F_initial _ (div_pos hR hx0) ((div_le_iff₀ hx0).mpr (by linarith))]
    field_simp [hR.ne',hx0.ne']
  rw [hc _ le_rfl, hc _ (next_ge ha hp)]
end
end JacobsthalQueue.Cell
