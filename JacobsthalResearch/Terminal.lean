import JacobsthalResearch.GateComparison
import OAI.NumberTheory.Jacobsthal.Paths.ReferenceHistoryAdmission

open Real OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open FinitePathGeometry PrimeHistories PrimeTiltGeometry ReferenceAdmission ReferenceCancellation
open ReferenceLocalResidual ReferenceSourcePrimeSets ReferenceForestTelescoping
open ReferencePruning ReferenceMertens ReferenceEulerRecurrence ReferenceBenchmarkDecay
open ErdosPrimeInputs.HarmonicPrimeMeasure

namespace JacobsthalResearch
noncomputable section
attribute [local instance] Classical.propDecidable

-- 比较树的基数为 v，实际筛法的基数为 v²。
theorem exponent_square {v : ℝ} (p : ℕ) :
    primeExponent (v ^ 2) p = primeExponent v p / 2 := by
  simp only [primeExponent, log_pow, Nat.cast_ofNat]
  ring

theorem high_eq_source {v : ℝ} (hv : 1 < v) (b : ℝ) (closed : Bool) :
    highPrimes v b closed = sourcePrimes (v ^ 2) (b / 2) closed := by
  have hv2 : 1 < v ^ 2 := one_lt_pow₀ hv (by norm_num)
  ext p
  rw [highPrimes_membership hv, sourcePrimes_membership hv2, exponent_square]
  cases closed <;> simp only [capGuard, Bool.false_eq_true, ite_false, ite_true]
    <;> constructor <;> rintro ⟨hp, h1, h2⟩ <;> exact ⟨hp, by linarith, by linarith⟩

variable [gate : Gate]

def outside (z : Node) : Prop :=
  z.side = .even ∧ extraExclusion gate.u (z.cutoff / 2) (z.gap / 2)

def terminalLoss (P : Finset ℕ) (z : Node) : ℝ :=
  if outside z then 1 - ∑ p ∈ P, (p : ℝ)⁻¹ else 0

def restrictedValue (v : ℝ) (P : Finset ℕ) (z : Node) : ℝ :=
  polynomial (v ^ 2) P z.side (z.gap / 2) - terminalLoss P z

theorem excluded_zero {v : ℝ} {P : Finset ℕ} {z : Node}
    (hp : ∀ p ∈ P, 2 < primeExponent v p) (hz : outside z) :
    restrictedValue v P z = 0 := by
  have h (p : ℕ) (h : p ∈ P) : 1 ≤ primeExponent (v ^ 2) p := by
    rw [exponent_square]
    linarith [hp p h]
  rw [restrictedValue, terminalLoss, ite_eq_left hz, hz.1, excluded_polynomial h hz.2, sub_self]

theorem restricted_child {v : ℝ} (P : Finset ℕ) (z : Node)
    (hp : ∀ p ∈ P, 2 < primeExponent v p) (p : ℕ) (h : p ∈ P) :
    (if childAdmitted z.side z.gap (primeExponent v p) then
        (p : ℝ)⁻¹ * restrictedValue v (P.filter (fun q => q < p)) (step v z p) else 0) =
    (if refinedChild z.side (z.gap / 2) (primeExponent (v ^ 2) p) then
        (p : ℝ)⁻¹ * polynomial (v ^ 2) (P.filter (fun q => q < p)) z.side.flip
          (z.gap / 2 - primeExponent (v ^ 2) p) else 0) := by
  have he : (step v z p).gap / 2 = z.gap / 2 - primeExponent (v ^ 2) p := by
    rw [exponent_square]
    change (z.gap - primeExponent v p) / 2 = _
    ring
  have hiff : refinedChild z.side (z.gap / 2) (primeExponent (v ^ 2) p) ↔
      childAdmitted z.side z.gap (primeExponent v p) ∧ ¬outside (step v z p) := by
    rw [exponent_square]
    unfold outside extraExclusion
    simp only [step]
    cases hi : z.side with
    | even => simp [Side.flip, childAdmitted, refinedChild]
    | odd =>
      rw [upper_admission_above_two (hp p h).le]
      simp only [refinedChild, Side.flip, true_and, max_le_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, fun ht => by linarith [ht.2]⟩
      · rintro ⟨h1, h2⟩
        refine ⟨by linarith, le_of_not_gt (fun hh => h2 ⟨by linarith, by linarith⟩)⟩
  by_cases hc : childAdmitted z.side z.gap (primeExponent v p)
  · rw [ite_eq_left hc]
    by_cases hm : outside (step v z p)
    · rw [ite_eq_right (fun hg => (hiff.mp hg).2 hm),
          excluded_zero (fun q hq => hp q (Finset.mem_filter.mp hq).1) hm, mul_zero]
    · rw [ite_eq_left (hiff.mpr ⟨hc,hm⟩), restrictedValue, terminalLoss, ite_eq_right hm, sub_zero, he]
      rfl
  · rw [ite_eq_right hc, ite_eq_right (fun hg => hc (hiff.mp hg).1)]

theorem restricted_residual {v : ℝ} (P : Finset ℕ) (z : Node)
    (hp : ∀ p ∈ P, 2 < primeExponent v p) :
    recurrenceResidual v (restrictedValue v) P z = 1 - terminalLoss P z := by
  rw [recurrenceResidual, Finset.sum_congr rfl (restricted_child P z hp), restrictedValue,
      refined_recurrence]
  ring

omit gate in
theorem benchmark_residual {v : ℝ} (hv : 1 < v) (z : Node) (hb : 2 < z.cutoff) :
    recurrenceResidual v (fun _ y => nodeBenchmark v y) (highPrimes v z.cutoff z.closed) z =
      referenceProduct v 2 true * benchmark z.side (z.gap / 2) - sourceResidual v z := by
  have hi := source_insertion_identity hv z hb
  have he : survivorProduct (boundaryPrimes v) = referenceProduct v 2 true := by
    rw [referenceProduct_eq_survivor, sourcePrimes_boundary]
  rw [sourceInsertion, BoundaryAnomaly.anomaly, he] at hi
  unfold recurrenceResidual
  linarith

open PrimeBinMembership ActualPrimeHigh ReferenceHistoryAdmission
open ReferenceWeightedRecurrence ErdosPrimeInputs.PrimePrefixMass

-- 上游 ReferenceSourceDecomposition 中的两个有限路径引理。
-- 这里单独复用，避免同时引入两份使用不同停止规则的后续证明。
omit gate in
private theorem suffix_highPrimes {w : ℝ} (hw : 1 < w) {z : Node} (hs : Valid z.side z.ratio)
    (hr : 0 < z.gap) (hz : Consistent z) {ps : List ℕ} (hp : uncappedAllowed w 2 z ps) :
    suffixPrimes (highPrimes w z.cutoff z.closed) ps=
      highPrimes w (terminal w z ps).cutoff (terminal w z ps).closed := by
  induction ps generalizing z with
  | nil => simp only [suffixPrimes_nil,terminal_nil]
  | cons p ps ih =>
    obtain ⟨hchild,htail⟩ := hp
    have hpH := ((uncapped_child_iff hw hs hz p).mp hchild).1
    have hpS : p ∈ sourcePrimes w z.cutoff z.closed := (Finset.mem_filter.mp hpH).1
    obtain ⟨hvs,hrs,hzs⟩ := uncapped_child_invariants hs hr hchild
    rw [suffixPrimes_cons,terminal_cons,← highPrimes_at_selected hw z.closed hpS]
    exact ih (z := step w z p) hvs hrs hzs htail

omit gate in
private theorem uncapped_cutoff_gt_two {w : ℝ} {z : Node} (hb : 2 < z.cutoff) {ps : List ℕ}
    (hp : uncappedAllowed w 2 z ps) : 2 < (terminal w z ps).cutoff := by
  induction ps generalizing z with
  | nil => exact hb
  | cons p ps ih =>
    obtain ⟨hc,ht⟩ := hp
    have hx : 2 < primeExponent w p := (Finset.mem_filter.mp hc).2.1
    exact ih hx ht

def signedSum (v : ℝ) (z : Node) (f : Node → ℝ) : ℝ :=
  ∑ ps ∈ uncappedPrefixes v 2 z,
    prefixWeight ps * ((-1:ℝ)^ps.length * f (terminal v z ps))

def baseReward (z : Node) : ℝ := 1 - benchmark z.side (z.gap / 2)

def lossReward (v : ℝ) (z : Node) : ℝ :=
  terminalLoss (highPrimes v z.cutoff z.closed) z

theorem restricted_decomposition {v : ℝ} (hv : 1 < v) {z : Node} (hs : Valid z.side z.ratio)
    (hr : 0 < z.gap) (hz : Consistent z) (hb : 2 < z.cutoff) (ho : ¬outside z) :
    referenceProduct v 2 true *
        polynomial (v ^ 2) (sourcePrimes (v ^ 2) (z.cutoff/2) z.closed) z.side (z.gap/2) -
        nodeBenchmark v z =
      signedSum v z (sourceResidual v) +
        referenceProduct v 2 true * (signedSum v z baseReward - signedSum v z (lossReward v)) := by
  have he : polynomial (v ^ 2) (sourcePrimes (v ^ 2) (z.cutoff/2) z.closed) z.side (z.gap/2) =
      restrictedValue v (highPrimes v z.cutoff z.closed) z := by
    rw [restrictedValue, terminalLoss, ite_eq_right ho, sub_zero, high_eq_source hv]
  rw [he, ← actual_forest_telescoping v (restrictedValue v) (highPrimes v z.cutoff z.closed) z,
    ← actual_forest_telescoping v (fun _ y => nodeBenchmark v y)
    (highPrimes v z.cutoff z.closed) z]
  unfold forestSum weightedValue signedSum
  rw [reference_family_eq_uncapped hv hs hr hz, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ps hp
  have hpA : uncappedAllowed v 2 z ps := (Finset.mem_filter.mp hp).2
  have hcap := uncapped_cutoff_gt_two hb hpA
  dsimp only
  rw [suffix_highPrimes hv hs hr hz hpA, restricted_residual _ _ (fun p h =>
    ((highPrimes_membership hv _ _ p).mp h).2.1), benchmark_residual hv _ hcap]
  unfold signedWeight baseReward lossReward
  ring

end
end JacobsthalResearch
