import DotJac20261227.Eq1916HarmonicHistory

namespace DotJac20261227.Eq1916WeightedCut
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open KernelWeightTransform HarmonicWeightKernel InvariantInverseWeights
open OAI.Erdos970.Erdos970Dependency.MarkedVisits
open Eq1916HarmonicHistory Eq1906PinnedWeights Eq1906Prefix
noncomputable section

def evenFlag : State → Bool := Sum.elim (fun _ => true) (fun _ => false)
def phys (r0 T:ℝ) : ℝ := r0*Real.exp (-T)

lemma phi_state (x:State) : phi (evenFlag x) (stateRatio x)=stateWeight x := by
  cases x with
  | inl s =>
    have h:1<s.1:=by linarith [s.2]
    exact phi_even h
  | inr s => exact phi_odd s.1

lemma state_pos_ratio (x:State) : 0<stateRatio x := valid_pos (stateRatio_valid x)

theorem ratio_phys (x:State) (z:CostState) (r0:ℝ) (hr:0<r0) :
    harmonicWeight z / harmonicWeight (x,0) =
    ENNReal.ofReal ((stateWeight x/stateWeight z.1)*(phys r0 z.2/r0)^2) := by
  rw [div_eq_mul_inv,initial_weight_inv]
  change ENNReal.ofReal (Real.exp (-2*z.2)/stateWeight z.1)*ENNReal.ofReal (stateWeight x) = _
  rw [←ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (stateWeight_pos _).le)]
  congr 1
  have hE:Real.exp (-2*z.2)=Real.exp (-z.2)*Real.exp (-z.2):=by rw [←Real.exp_add]; congr 1;ring
  rw [hE]
  unfold phys
  field_simp [hr.ne', (stateWeight_pos z.1).ne']

/-- The full cost-history change of weight with the actual bounded terminal
continuation mass. The coefficient has the necessary exact (K/r0)^2 factor.
The event A can depend on the entire prefix; its right-hand mass is
the genuine unconditioned finite probability, not a proxy. -/
theorem actual_weighted_cut (s:State) (j N:ℕ) (r0 K S T:ℝ) (hr:0<r0) (hS:1 ≤ S)
    (hs0:if evenFlag s then (199/100:ℝ) ≤ stateRatio s else (99/100:ℝ) ≤ stateRatio s)
    (A:Set (Hist CostState j)) (hA:MeasurableSet A)
    (hcompact:∀h ∈ A,stateRatio (last j h).1 ≤ T ∧
      ((199/100:ℝ) ≤ stateRatio (last j h).1 ∨ evenFlag (last j h).1=false)) :
    (∫⁻ h in A,tailMass (evenFlag (last j h).1) (stateRatio (last j h).1)
      (phys r0 (last j h).2) K S N ∂pathKernel harmonicKernel j (fun _ => (s,0))) ≤ ENNReal.ofReal ((upperWeight/lowerWeight T)*((4*(N:ℝ)+1)*(K/r0)^2*S)) *
      finitePathMeasure s j A := by
  let U (h:Hist CostState j) := ENNReal.ofReal ((4*(N:ℝ)+1)*(K/phys r0 (last j h).2)^2*S)
  have hp (h:Hist CostState j) : 0<phys r0 (last j h).2 := mul_pos hr (Real.exp_pos _)
  have hu : Measurable U := by
    unfold U phys
    have h := (measurable_snd.comp (last_measurable (X:=CostState) j))
    fun_prop
  apply event_harmonic_domination s j A hA _ U hu
  · intro h hh
    exact tailMass_bound _ (hcompact h hh).2 (hp h) hS N
  · intro h hh
    rw [ratio_phys _ _ _ hr]
    have hR0 : stateWeight s ≤ upperWeight := by rw [←phi_state]; exact phi_upper _ _ hs0
    have hRl : lowerWeight T ≤ stateWeight (last j h).1 := by
      rw [←phi_state]
      exact phi_lower T _ _ (state_pos_ratio _) (hcompact h hh).1 (hcompact h hh).2
    have hRat : stateWeight s/stateWeight (last j h).1 ≤ upperWeight/lowerWeight T :=
      (div_le_div_of_nonneg_right hR0 (stateWeight_pos _).le).trans
        (div_le_div_of_nonneg_left ((stateWeight_pos _).le.trans hR0) (lowerWeight_pos T) hRl)
    dsimp only [U]
    rw [←ENNReal.ofReal_mul (mul_nonneg (div_nonneg (stateWeight_pos _).le (stateWeight_pos _).le) (sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (stateWeight s/stateWeight (last j h).1)*
          ((phys r0 (last j h).2/r0)^2*((4*(N:ℝ)+1)*(K/phys r0 (last j h).2)^2*S)) := by ring
      _ = (stateWeight s/stateWeight (last j h).1)*((4*(N:ℝ)+1)*(K/r0)^2*S) := by rw [radius_cancel hr.ne' (hp h).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hRat (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith))

/-- At an even compact root, closed missed-mark prefix events carry a
polynomially small *harmonic extension mass*, with (K/r0)^2 intact.
This theorem already includes both a genuine finite hitting law and a
true bounded sum over continuation lengths. -/
theorem even_missed_weighted (S0 a b c:ℝ) (hab:a<b) (hbc:b<c) :
    ∃κ M:ℝ,0<κ ∧ 0<M ∧ ∀w:ℝ,1 ≤ w → Real.log 10 ≤ (b-a)*Real.log w → ∀r0:ℝ,w^c ≤ r0 → ∀s:EvenState,s.1 ≤ S0 → 199/100 ≤ s.1 → ∀(j N:ℕ) (K S T ell:ℝ),1 ≤ S → ell<2*w^a → ∀A:Set (Hist CostState j),MeasurableSet A → A⊆closedNoHitEvent 1 j r0 (w^a) (w^b) ell → (∀h ∈ A,stateRatio (last j h).1 ≤ T ∧
      ((199/100:ℝ) ≤ stateRatio (last j h).1 ∨ evenFlag (last j h).1=false)) → (∫⁻ h in A,tailMass (evenFlag (last j h).1) (stateRatio (last j h).1)
      (phys r0 (last j h).2) K S N ∂pathKernel harmonicKernel j (fun _ => (Sum.inl s,0))) ≤ ENNReal.ofReal ((upperWeight/lowerWeight T)*((4*(N:ℝ)+1)*(K/r0)^2*S)) *
      ENNReal.ofReal (M*w^(-κ)) := by
  obtain ⟨κ,M,hκ,hM,hwin⟩ := Eq1916FiniteWindow.finite_closed_nohit_power S0 a b c hab hbc
  refine ⟨κ,M,hκ,hM,?_⟩
  intro w hw hW r0 hr s hs hs' j N K S T ell hS he A hA hsub hc
  have hr0:0<r0 := (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hw) c).trans_le hr
  apply (actual_weighted_cut (Sum.inl s) j N r0 K S T hr0 hS hs' A hA hc).trans
  exact mul_le_mul_of_nonneg_left ((measure_mono hsub).trans (hwin w hw hW r0 hr s hs j ell he)) zero_le
end
end DotJac20261227.Eq1916WeightedCut



