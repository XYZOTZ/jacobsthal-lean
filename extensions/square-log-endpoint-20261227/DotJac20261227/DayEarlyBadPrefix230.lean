import DotJac20261227.Eq1905Calibration
import DotJac20261227.Eq1916WeightedUnion
import DotJac20261227.Eq1916WordRows
import DotJac20261227.DayEarlySplit230

namespace DotJac20261227.DayEarlyBadPrefix230
open Set Filter MeasureTheory ProbabilityTheory Real Finset
open scoped Topology ENNReal ProbabilityTheory BigOperators
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands
open Erdos970Dependency.MarkedVisits
open DotJac20261227.Eq1905GrowingRaw DotJac20261227.Eq1905Calibration
open DotJac20261227.Eq1916PrefixTail DotJac20261227.Eq1916WeightedCut
open DotJac20261227.Eq1916WeightedUnion DotJac20261227.Eq1906Prefix DotJac20261227.Eq1916TailRow DotJac20261227.Eq1916TailTransfer
open DotJac20261227.Eq1906PinnedWeights
noncomputable section

def μ : ℝ := 1/(2*Cstar)

def badPrefix (n:ℕ) (v ε:ℝ) : Set (Hist CostState n) :=
  ⋃ a:Finset.Iic n,⋃ b:Finset.Iic n,badWindow a b μ (ε*v)

lemma badPrefix_measurable (n:ℕ) (v ε:ℝ) : MeasurableSet (badPrefix n v ε) :=
  MeasurableSet.iUnion fun a=>MeasurableSet.iUnion fun b=>badWindow_measurable a b μ (ε*v)

def compactBad (n:ℕ) (v ε T:ℝ) : Set (Hist CostState n) :=
  badPrefix n v ε ∩
    {h | stateRatio (last n h).1  ≤  T  ∧  ((199/100:ℝ)  ≤  stateRatio (last n h).1  ∨  evenFlag (last n h).1=false)}

lemma compactBad_measurable (n:ℕ) (v ε T:ℝ) : MeasurableSet (compactBad n v ε T) := by
  apply (badPrefix_measurable n v ε).inter
  exact (measurableSet_le ((stateRatio_measurable.comp measurable_fst).comp (last_measurable _)) measurable_const).inter
    ((measurableSet_le measurable_const ((stateRatio_measurable.comp measurable_fst).comp (last_measurable _))).union
      (measurableSet_eq_fun ((Eq1916WordRows.bit_meas.comp measurable_fst).comp (last_measurable _)) measurable_const))

/-- Uniform actual probability of every failing prefix, even at a moving
prefix length and arbitrary actual initial ratio. The raw and finite
probability trajectories are literally the same pinned partialTraj. -/
theorem bad_prefix_exponential (ε:ℝ) (hε:0<ε) :
    ∃ c C:ℝ,0<c  ∧  0  ≤  C  ∧  ∀ᶠ v:ℝ in atTop,∀ n:ℕ,(n:ℝ)  ≤  100*v+1→∀ s:State,
      finitePathMeasure s n (badPrefix n v ε)  ≤  ENNReal.ofReal (C*exp (-c*v)) := by
  obtain ⟨c,C,hc,hC,hprob⟩:=Eq1905Speed.true_exponential ε hε
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hprob] with v hv
  intro n hn s
  have ht:=hv n hn (fun _=>(s,0))
  rw [Eq1905Calibration.drift_critical_reciprocal] at ht
  have h' : (finitePathMeasure s n (badPrefix n v ε)).toReal  ≤  C*exp (-c*v) := by
    simpa only [Eq1905Speed.bad,badPrefix,μ,Cstar,finitePathMeasure,finitePathKernel,rawExtension] using ht
  rw [←ENNReal.ofReal_toReal (show finitePathMeasure s n (badPrefix n v ε) ≠ ⊤ by finiteness)]
  exact ENNReal.ofReal_le_ofReal h'

/-- Exact split tail for a fixed terminal length. The only remaining
premise is geometric containment in actual failing compact prefixes and
the actual endpoint box; the probability in this statement is proved. -/
theorem actual_bad_harmonic_tail (ε:ℝ) (hε:0<ε) :
    ∃c C:ℝ,0<c  ∧  0  ≤  C  ∧  ∀ᶠ v:ℝ in atTop,∀ (s:State) (r K S T:ℝ),0<r→1  ≤  S→
      (if evenFlag s then (199/100:ℝ)  ≤  stateRatio s else (99/100:ℝ)  ≤  stateRatio s)→
      ∀n N:ℕ,n  ≤  N→(N:ℝ)  ≤  100*v+1→
      ∀ E:Set (Hist CostState n),
      (∀ᵐ h ∂pathKernel harmonicKernel n (fun _=>(s,0)),
        h∈E→∃j:Fin (n+1),histPrefix (Nat.lt_succ_iff.mp j.isLt) h∈compactBad j.val v ε T  ∧  last n h∈terminal (log r) K S) →
      pathKernel harmonicKernel n (fun _=>(s,0)) E  ≤  (n+1:ℕ)*ENNReal.ofReal ((upperWeight/lowerWeight T)*((4*(N:ℝ)+1)*(K/r)^2*S))*
          ENNReal.ofReal (C*exp (-c*v)) := by
  obtain ⟨c,C,hc,hC,hprob⟩:=bad_prefix_exponential ε hε
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hprob] with v hv
  intro s r K S T hr hS hs n N hn hN E hcov
  rw [mul_assoc]
  exact weighted_union s r K S T hr hS hs n N hn
    (fun j=>compactBad j.val v ε T) (fun j=>compactBad_measurable j.val v ε T)
    (fun j h hh=>hh.2) _ (fun j=>(measure_mono Set.inter_subset_left).trans
      (hv j.val ((by exact_mod_cast ((Nat.lt_succ_iff.mp j.isLt).trans hn) :
        (j.val:ℝ)  ≤  (N:ℝ)).trans hN) s)) E hcov

#print axioms bad_prefix_exponential
#print axioms actual_bad_harmonic_tail
end
end DotJac20261227.DayEarlyBadPrefix230
