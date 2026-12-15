import JacobsthalResearch.GeneralReference
import JacobsthalGeneral.Conclusions.SourceRootCompletion
import JacobsthalGeneral.Estimates.RootCutoffSurvivors

open Real Filter OAI.Erdos970 NumberTheoryLean FinitePathGeometry
open StoppedCountVertex StoppedCountAdapters LogarithmicBinPartition
open LargePrimeDeletion RootCutoffSurvivors FlatStoppedIdentity ErdosCorrectionLimit
open scoped Topology JacobsthalResearch.ArithmeticGate

namespace JacobsthalResearch.Sieve
noncomputable section

section
variable [ag : ArithmeticGate]

theorem root_count (Y : ℕ) (A : ℕ → ℕ) {z : ℝ} (hz : w z < z)
    (start : PrimeHistories.Node) (μ : ℝ) :
    countSurvivors Y (cutoffPrimes ⌊w z⌋₊) A
      (rootVertex start ∅ (sourcePrimeSet (w z) z) μ) = (N Y z A : ℝ) := by
  change ((SievePartition.survivors (SievePartition.residueCandidates Y ∅ (cutoffPrimes ⌊w z⌋₊) A)
    (sourcePrimeSet (w z) z) (SievePartition.residueBad A)).card:ℝ)=_
  rw [residue_survivors_union, source_cutoff_union hz.le]
  rfl

theorem window_comparison [sc : Window] :
    UniformComparison ArithmeticGate.toGate sc.i sc.a sc.Y := by
  intro ε hε
  filter_upwards [Erdos970Final.scaled_survivor_error ε hε, W_lt] with z he hz
  intro A
  have hh := he A
  dsimp only at hh
  change sideSign sc.i * ((B z)^2 * P ArithmeticGate.toGate sc.i sc.a (sc.Y z) z) - ε ≤
    sideSign sc.i * (((B z)^2 / ((sc.Y z:ℝ)*V (w z))) *
      countSurvivors (sc.Y z) (cutoffPrimes ⌊w z⌋₊) A
        (rootVertex (sourceRootNode sc.a z) ∅ (sourcePrimeSet (w z) z) ((sc.Y z:ℝ)*V (w z)))) at hh
  have hs : sideSign sc.i = σ sc.i := by cases sc.i <;> rfl
  rw [root_count _ _ hz, hs] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]
end

theorem direct_comparison (g : Gate) (hu : g.u ≤ 7/3) (i : Side)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {Y : ℝ → ℕ} (h : Growth Y) :
    UniformComparison g i a Y := by
  let ag : ArithmeticGate := ⟨g.u, g.h₂, hu⟩
  let sc : Window := Window.of (Y := Y) h i a ha ha'
  have he : UniformComparison g i a (boundedLength Y) := window_comparison
  intro ε hε
  filter_upwards [he ε hε, boundedLength_eq h] with z hz heq
  rw [heq] at hz
  exact hz

end
end JacobsthalResearch.Sieve
