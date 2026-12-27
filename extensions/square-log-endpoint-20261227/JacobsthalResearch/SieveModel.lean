import JacobsthalResearch.Window
import JacobsthalResearch.Monotonicity
import OAI.NumberTheory.Jacobsthal.Sieve.ClosedEulerIndividualUpper
import OAI.NumberTheory.Jacobsthal.Estimates.ReferenceWeightedQuadrature
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Real OAI.Erdos970 NumberTheoryLean FinitePathGeometry
open LargePrimeDeletion SievePartition BuchstabBridge LinearSieveFunctions ReferenceDifferentiation
open scoped Topology

namespace JacobsthalResearch.Sieve
noncomputable section
attribute [local instance] Classical.propDecidable

/-- 手稿 (1624) 的区间为 1 到 Y，包含两端。 -/
def survivors (Y : ℕ) (z : ℝ) (a : ℕ → ℕ) :=
  residueCandidates Y ∅ (cutoffPrimes ⌊z⌋₊) a

theorem mem_survivors {Y n : ℕ} {z : ℝ} {a : ℕ → ℕ} :
    n ∈ survivors Y z a ↔
      1 ≤ n ∧ n ≤ Y ∧ ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → ¬ Nat.ModEq p n (a p) := by
  rw [survivors, mem_residueCandidates]
  simp only [Finset.notMem_empty, false_implies, forall_const, true_and]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h p hp hpz =>
    h p (mem_cutoffPrimes.mpr ⟨hp, Nat.le_floor hpz⟩), ?_⟩
  intro h p hp
  obtain ⟨hP,hl⟩ := mem_cutoffPrimes.mp hp
  have hz : 0 ≤ z := by
    by_contra! hn
    rw [Nat.floor_of_nonpos hn.le] at hl
    exact (Nat.not_le_of_gt hP.pos) hl
  exact h p hP ((Nat.cast_le.mpr hl).trans (Nat.floor_le hz))

def N (Y : ℕ) (z : ℝ) (a : ℕ → ℕ) : ℕ := (survivors Y z a).card

def V (z : ℝ) := SmallSieveFinite.smallEuler ⌊z⌋₊

def w (z : ℝ) := log z / (log (log z))^2

def B (z : ℝ) := log z / log (w z)

def s (Y : ℕ) (z : ℝ) := log (Y : ℝ) / log z

def r (u a : ℝ) (Y : ℕ) (z : ℝ) := log (Y : ℝ) / log (w z) - a + u

def f₀ (x : ℝ) := 2 * exp eulerMascheroniConstant * log (x-1) / x

def σ : Side → ℝ | .even => 1 | .odd => -1

def d : Side → ℝ | .even => 1 | .odd => 1/2

def model (i : Side) (x : ℝ) := parentBenchmark i x

def rate (z : ℝ) := log (log z) / (log z)^2

/-- (1630) 的有限路径展开，空路径的项为 1。 -/
def P (g : Gate) (i : Side) (a : ℝ) (Y : ℕ) (z : ℝ) : ℝ :=
  @polynomial g (w z) (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w z⌋₊) i (r g.u a Y z)

def Growth (Y : ℝ → ℕ) : Prop := Tendsto (fun z => s (Y z) z) atTop (𝓝 2)

/-- (1631) 第一行的余项乘以 B 的平方后趋于零。 -/
def Expansion (g : Gate) (i : Side) (a : ℝ) (Y : ℝ → ℕ) : Prop :=
  Tendsto (fun z => (B z)^2 * (P g i a (Y z) z -
    V z / V (w z) * model i (r g.u a (Y z) z / B z) -
    σ i * weight i (r g.u a (Y z) z / B z) / (r g.u a (Y z) z)^2 *
      (g.u * boundaryI g.u / meanCost))) atTop (𝓝 0)

/-- (1631) 第二行。门槛先于指定余数选择。 -/
def UniformComparison (g : Gate) (i : Side) (a : ℝ) (Y : ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℝ in atTop, ∀ A : ℕ → ℕ,
    -ε ≤ σ i * (B z)^2 * ((N (Y z) z A : ℝ) / ((Y z : ℝ) * V (w z)) - P g i a (Y z) z)

theorem model_even {t : ℝ} (ht : t ≤ 4) : model .even t = f₀ t :=
  parent_even_eq_starting ht

theorem model_odd {t : ℝ} (hl : 0 < t) (ht : t ≤ 3) :
    model .odd t = 2 * exp eulerMascheroniConstant / t := F_initial _ hl ht

theorem V_pos (z : ℝ) : 0 < V z := by
  rw [V, ErdosInverseEuler.smallEuler_eq_primeProduct]
  exact ReferenceProductsBasics.actual_primeProduct_pos _

theorem V_eq (z : ℝ) :
    V z = ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - (p:ℝ)⁻¹) := by
  rw [V, ErdosInverseEuler.smallEuler_eq_primeProduct, ReferenceProductsBasics.primeProduct_eq_survivor]
  rfl

end
end JacobsthalResearch.Sieve
