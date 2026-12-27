import DotJac20261227.Eq1916AllLinks
import DotJac20261227.Eq1916PhysicalWindow
namespace DotJac20261227.Eq1916PairGeometry
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel HarmonicKernelDensities ArrivalKernelGeometry RegeneratingInverseBands
open Erdos970Dependency.MarkedVisits Eq1916AllLinks
noncomputable section

/-- A literal pairHitTest on the actual history, not on an independent
record sample, forces the *exponent at the marked position itself* into
the inner interval. Uses only one exact adjacent conservation identity. -/
theorem pair_to_exponent {a k n:ℕ} (hk:a+2*k+1 ≤ n) {r lo hi:ℝ}
    (hr:0<r) (hlo:0<lo) (hhi:0<hi) (h:RawHistory n)
    (hm:h ∈ pairHitTest a k n hk (Real.log (r/hi)) (Real.log (hi/(10*lo))))
    (hf:gapValue (Real.log r) (atIdx h (a+2*k) (by omega)) =
      gapValue (Real.log r) (atIdx h (a+2*k+1) hk)+currentExponent (Real.log r) (atIdx h (a+2*k+1) hk)) :
    ∃t:EvenState,(atIdx h (a+2*k+1) hk).1=.inl t ∧ 209/100 ≤ t.1 ∧ t.1 ≤ 213/100 ∧
      2*lo ≤ currentExponent (Real.log r) (atIdx h (a+2*k+1) hk) ∧
      currentExponent (Real.log r) (atIdx h (a+2*k+1) hk) ≤ hi/2 := by
  let z:=atIdx h (a+2*k) (by omega)
  let y:=atIdx h (a+2*k+1) hk
  have hmark:firstArrivalMark y=true:=hm.2.1
  have hs:= (marked_cost_window hr hlo hhi z.2).mpr hm.2.2
  change gapValue (Real.log r) z=gapValue (Real.log r) y+currentExponent (Real.log r) y at hf
  obtain ⟨t,hy,hl,hu⟩ : ∃t:EvenState,y.1=.inl t ∧ 209/100 ≤ t.1 ∧ t.1 ≤ 213/100 := by
    rcases hy:y.1 with t|s
    · refine ⟨t,rfl,?_⟩
      simpa [firstArrivalMark,sourceMark,hy] using hmark
    · simp [firstArrivalMark,hy] at hmark
  have hpos:0<t.1:=by linarith [t.2]
  have hden:0<t.1+1:=by linarith
  have hp:gapValue (Real.log r) y=currentExponent (Real.log r) y*t.1:=by
    unfold currentExponent
    rw [hy]; change _=_/t.1*t.1
    rw [div_mul_cancel₀ _ hpos.ne']
  have he:currentExponent (Real.log r) y=nextExponent (gapAt r z.2) t.1 := by
    unfold nextExponent
    apply (eq_div_iff hden.ne').mpr
    rw [←gapValue_log_eq_gapAt hr z]
    linarith only [hf,hp]
  have slack:=marked_draw_slack hlo hs.1 hs.2 hl hu
  exact ⟨t,hy,hl,hu,by rw [he]; exact slack.2.2.1,by rw [he]; exact slack.2.2.2.1⟩

/-- Consequently any pair hit on a genuine finite harmonic path witnesses
the actual original post-step coordinate, for either parity/start index. -/
theorem any_hit_coordinate (a n:ℕ) (root:Hist CostState 0) {r lo hi:ℝ}
    (hr:0<r) (hlo:0<lo) (hhi:0<hi) :
    ∀ᵐ h ∂pathKernel harmonicKernel n root,
      h ∈ anyPairHit a n (Real.log (r/hi)) (Real.log (hi/(10*lo))) → ∃i:Fin n,∃t:EvenState,(atIdx h (i.val+1) i.isLt).1=.inl t ∧
        209/100 ≤ t.1 ∧ t.1 ≤ 213/100 ∧ 2*lo ≤ currentExponent (Real.log r) (atIdx h (i.val+1) i.isLt) ∧
        currentExponent (Real.log r) (atIdx h (i.val+1) i.isLt) ≤ hi/2 := by
  filter_upwards [all_mass_flow (Real.log r) root n] with h hf
  rintro ⟨k,hk,hm⟩
  let i:Fin n:=⟨a+2*k,hk⟩
  exact ⟨i,pair_to_exponent hk hr hlo hhi h hm (hf i)⟩
end
end DotJac20261227.Eq1916PairGeometry



