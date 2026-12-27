import DotJac20261227.Eq1905Cycles
import OAI.NumberTheory.Jacobsthal.Paths.RawIncreasingPrefix

/-! Transfer the duration/cost law to actual variable-length raw path histories.
The pinned raw return kernel is a sum of actual first-return cylinders, so
this is a genuine stopping-path projection rather than a manufactured iid law. -/
namespace DotJac20261227.Eq1905RawCycle
open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open OAI.Erdos970
open NumberTheoryLean.PairedCostProcess NumberTheoryLean.PairedCostGrouping
open NumberTheoryLean.FinitePathMeasures NumberTheoryLean.CostReturnLaw
open NumberTheoryLean.MarkedCycleLaw NumberTheoryLean.CycleDurationMoments
open Erdos970Dependency.MarkedVisits DotJac20261227.Eq1905Cycles
noncomputable section

/-- Duration and cumulative cost difference from the actual return signature. -/
def signatureIncrement (T : ℝ) (x : ReturnSignature) : ℕ×ℝ := (x.1,x.2.2.2-T)
lemma signatureIncrement_measurable (T : ℝ) : Measurable (signatureIncrement T) :=
  measurable_fst.prodMk (((measurable_snd.comp measurable_snd).comp measurable_snd).sub measurable_const)

def rawIncrement (a : ℕ) (T : ℝ) (r : RawReturnTrace a) : ℕ×ℝ :=
  signatureIncrement T (rawReturnSignature a r)
lemma rawIncrement_measurable (a : ℕ) (T : ℝ) : Measurable (rawIncrement a T) :=
  (signatureIncrement_measurable T).comp (rawReturnSignature_measurable a)

def markedIncrement (T : ℝ) (x : MarkedReturn) : ℕ×ℝ := (x.1,x.2.2-T)
lemma markedIncrement_measurable (T : ℝ) : Measurable (markedIncrement T) :=
  measurable_fst.prodMk ((measurable_snd.comp measurable_snd).sub measurable_const)

/-- Exact uncentered law from every actual odd-ended raw past, without
assuming that the past already lies at a regeneration. -/
theorem raw_cycle_increment_projection (a : ℕ) (past : RawHistory a) (z : OddCost)
    (hz : rawLast a past=embedOdd z) :
    (rawReturnTraceKernel a past).map (rawIncrement a z.2) =
      (markedReturnLaw z).map (markedIncrement z.2) := by
  calc
    _ = ((rawReturnTraceKernel a past).map (rawReturnSignature a)).map (signatureIncrement z.2) := by
      rw [Measure.map_map (signatureIncrement_measurable z.2) (rawReturnSignature_measurable a)]
      rfl
    _ = ((sourceCycleWitnessKernel z).map (sourceReturnSignature z)).map (signatureIncrement z.2) := by
      rw [rawReturnTrace_signature a past z hz]
    _ = ((sourceCycleWitnessKernel z).map Prod.snd).map (markedIncrement z.2) := by
      rw [Measure.map_map (signatureIncrement_measurable z.2) (sourceReturnSignature_measurable z),
        Measure.map_map (markedIncrement_measurable z.2) measurable_snd]
      rfl
    _ = _ := by rw [sourceCycleWitness_duration_law]

/-- At every actual regenerative raw past, the full joint duration/reward law
is precisely the fixed common cycle law of Eq1905Cycles. -/
theorem raw_regenerative_increment_law (a : ℕ) (past : RawHistory a) (z : OddCost)
    (hz : rawLast a past=embedOdd z) (hreg : z∈returnSet) :
    (rawReturnTraceKernel a past).map (rawIncrement a z.2) = jointCycleLaw := by
  rw [raw_cycle_increment_projection a past z hz]
  have he : markedIncrement z.2 = durationCost ∘ Eq1905Cycles.markedShift (-z.2) := by
    funext x
    simp [markedIncrement,durationCost,Eq1905Cycles.markedShift,shiftCost,Function.comp_apply,sub_eq_add_neg]
  rw [he,←Measure.map_map durationCost_measurable (Eq1905Cycles.markedShift_measurable (-z.2)),
    marked_increment_law z.1 hreg z.2,jointCycleLaw]

/-- Consequently any measurable nonnegative test (including a genuine tilted
cycle reward/duration) integrates against the actual raw path with that law. -/
theorem raw_regenerative_increment_integral (a : ℕ) (past : RawHistory a) (z : OddCost)
    (hz : rawLast a past=embedOdd z) (hreg : z∈returnSet)
    {F : ℕ×ℝ→ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r,F (rawIncrement a z.2 r) ∂rawReturnTraceKernel a past) =
      ∫⁻ u,F u ∂jointCycleLaw := by
  rw [←lintegral_map (g:=rawIncrement a z.2) hF (rawIncrement_measurable a z.2),
    raw_regenerative_increment_law a past z hz hreg]

/-- Keep the exact first-even-window mark in the same projection; its
correlation with the duration and cost is deliberately retained. -/
def signatureTriple (T : ℝ) (x : ReturnSignature) : Bool×(ℕ×ℝ) :=
  (returnSignatureMark x,signatureIncrement T x)
lemma signatureTriple_measurable (T : ℝ) : Measurable (signatureTriple T) :=
  returnSignatureMark_measurable.prodMk (signatureIncrement_measurable T)

def rawTriple (a : ℕ) (T : ℝ) (r : RawReturnTrace a) : Bool×(ℕ×ℝ) :=
  signatureTriple T (rawReturnSignature a r)

def sourceTriple (T : ℝ) (w : SourceCycleWitness) : Bool×(ℕ×ℝ) :=
  (sourceMark w.1,markedIncrement T w.2)

theorem raw_mark_duration_cost_projection (a : ℕ) (past : RawHistory a) (z : OddCost)
    (hz : rawLast a past=embedOdd z) :
    (rawReturnTraceKernel a past).map (rawTriple a z.2) =
      (sourceCycleWitnessKernel z).map (sourceTriple z.2) := by
  calc
    _ = ((rawReturnTraceKernel a past).map (rawReturnSignature a)).map (signatureTriple z.2) := by
      rw [Measure.map_map (signatureTriple_measurable z.2) (rawReturnSignature_measurable a)]
      rfl
    _ = ((sourceCycleWitnessKernel z).map (sourceReturnSignature z)).map (signatureTriple z.2) := by
      rw [rawReturnTrace_signature a past z hz]
    _ = _ := by
      rw [Measure.map_map (signatureTriple_measurable z.2) (sourceReturnSignature_measurable z)]
      congr 1

end
end DotJac20261227.Eq1905RawCycle


