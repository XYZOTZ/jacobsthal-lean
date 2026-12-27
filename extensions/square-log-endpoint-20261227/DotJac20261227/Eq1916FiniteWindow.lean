import DotJac20261227.Eq1916PhysicalWindow
import OAI.NumberTheory.Jacobsthal.Paths.CanonicalUniformMissingVisit

namespace DotJac20261227.Eq1916FiniteWindow
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open OAI.Erdos970
open NumberTheoryLean.FinitePathMeasures NumberTheoryLean.TransitionKernels
open NumberTheoryLean.FinitePathGeometry
open Erdos970Dependency.MarkedVisits
noncomputable section

/-- The saving holds for **every finite observation horizon**, simultaneously
in the even root in a compact set, without an assumption on how quickly a
fixed number of cycles finishes. The prefix has already closed (its gap
crossed the lower end of the window or its exponent fell below ell).
This compares the genuine stopped and canonical path laws. -/
theorem finite_closed_nohit_power (S a b c : ℝ) (hab : a < b) (hbc : b < c) :
    ∃ κ M : ℝ, 0<κ ∧ 0<M ∧ ∀ w : ℝ, 1≤w →
      Real.log 10 ≤ (b-a)*Real.log w → ∀ r : ℝ, w^c ≤ r →
      ∀ (s : EvenState), s.1 ≤ S → ∀ (N : ℕ) (ell : ℝ), ell < 2*w^a →
      finitePathMeasure (Sum.inl s) N (closedNoHitEvent 1 N r (w^a) (w^b) ell) ≤
        ENNReal.ofReal (M*w^(-κ)) := by
  obtain ⟨κ,M,hκ,hM,hbound⟩ := Eq1916PhysicalWindow.compact_even_genuine_power S a b c hab hbc
  refine ⟨κ,M,hκ,hM,?_⟩
  intro w hw hW r hR s hS N ell hEll
  have h0 : 0<w := lt_of_lt_of_le zero_lt_one hw
  have hr0 : 0<r := lt_of_lt_of_le (Real.rpow_pos_of_pos h0 _) hR
  refine (canonical_closed_nohit_le_failure hr0 (Real.rpow_pos_of_pos h0 a)
    (Real.rpow_pos_of_pos h0 b) hEll s N).trans ?_
  let h : RawHistory 0 := fun _ => (Sum.inl s,0)
  have hs : rawLast 0 h = (Sum.inl s,0) := rfl
  have hh := hbound w hw hW r hR 0 h s hs hS
  rwa [genuineMarkedVisit_mass,rawEvenMarkedHit_mass 0 _ _ h s hs] at hh

end
end DotJac20261227.Eq1916FiniteWindow

