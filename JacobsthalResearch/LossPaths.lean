import JacobsthalResearch.LossOccupation

open Real Filter Set MeasureTheory
open scoped Topology ENNReal
open OAI.Erdos970 NumberTheoryLean
open FinitePathGeometry FinitePathMeasures PrimeHistories PrimeBinMembership
open PrimeOccupationDensity OccupationDensityIntegral InvariantInverseWeights
open CompactLogOccupationTest NormalizedOccupationLimit
open ErdosCorrectionLimit ErdosCorrectionOccupation ErdosContinuousAnomaly
open Erdos970Dependency.StateKernelInvariance Erdos970Dependency.OrdinaryKernelInvariance
open Erdos970Dependency.InvariantDensities Erdos970Dependency.InvariantCostBound
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.PrimePrefixTail

namespace JacobsthalResearch.Occupation
noncomputable section
attribute [local instance] Classical.propDecidable
open ActualPrimeHigh ReferenceHistoryAdmission ReferenceSourcePrimeSets
open SourceNodeCoordinates PrimeTiltGeometry

def admittedEnd (y : Node) : Prop :=
  Consistent y ∧ 2 < y.cutoff ∧ (y.side = .even → 2 ≤ y.ratio ∨ 14 ≤ y.gap)

theorem end_preserved {v : ℝ} {z : Node} (hz : admittedEnd z) (hv : Valid z.side z.ratio)
    (hr : 0 < z.gap) {ps : List ℕ} (hp : uncappedAllowed v 2 z ps) :
    admittedEnd (terminal v z ps) := by
  induction ps generalizing z with
  | nil => exact hz
  | cons p ps ih =>
    obtain ⟨hch,ht⟩ := hp
    obtain ⟨hc,hr',he⟩ := uncapped_child_invariants hv hr hch
    apply ih _ hc hr' ht
    obtain ⟨_,hx,_,hm⟩ := Finset.mem_filter.mp hch
    refine ⟨he,hx,?_⟩
    intro hi
    left
    change minRatio z.side z.ratio ≤ childRatio v z.gap p at hm
    cases hside : z.side with
    | even => simp [step,hside,Side.flip] at hi
    | odd =>
      rw [hside] at hm
      exact (le_max_left _ _).trans hm

variable [gate : Gate]

def primeError (v K : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → ∀ closed : Bool,
    |(∑ p ∈ sourcePrimes (v^2) x closed, (p:ℝ)⁻¹) - log x| ≤ K⁻¹

omit gate in
theorem eventually_prime_error {K : ℝ} (hK : 0 < K) :
    ∀ᶠ v : ℝ in atTop, primeError v K := by
  exact (tendsto_pow_atTop (α := ℝ) (by norm_num : (2:ℕ) ≠ 0)).eventually
    (uniform_source_prime_sum (inv_pos.mpr hK))

theorem large_not_outside {y : Node} (hy : 14 ≤ y.gap) : ¬outside y := by
  rintro ⟨_,h₂,h₁⟩
  linarith [gate.h₃]

theorem upper_at_node {v K σ : ℝ} (hv : 1 < v) (hK : 0 < K) (hs : |σ| ≤ 1)
    (he : primeError v K) {y : Node} (hy : admittedEnd y) :
    σ * (sideSign y.side * lossReward v y) ≤ upperTest gate.u σ K y.side (y.gap,y.ratio) := by
  rcases hy with ⟨hc,hb,hy⟩
  cases hi : y.side with
  | odd =>
    have hn : ¬outside y := fun h => by have heq := h.1; rw [hi] at heq; cases heq
    simp [sideSign,lossReward,terminalLoss,ite_eq_right hn,upperTest,clip]
  | even =>
    rw [sideSign, one_mul, upperTest, clip, ite_eq_left rfl, lossReward, terminalLoss]
    rcases hy hi with hratio|hg
    · let p := (y.gap,y.ratio)
      have hp : 0 < y.ratio := by linarith
      have hidx : index p = y.cutoff/2 := by
        change y.cutoff = y.gap / y.ratio at hc
        change (y.gap/2) / max 1 y.ratio = _
        rw [hc, max_eq_right (by linarith)]
        ring
      have hgap : y.gap = y.cutoff * y.ratio :=
        ((eq_div_iff hp.ne').mp (show y.cutoff = y.gap / y.ratio from hc)).symm
      have h2 : 2 * (y.cutoff/2) ≤ y.gap/2 := by nlinarith
      have hd : distance gate.u p = y.gap/2 - y.cutoff/2 - gate.u := by
        rw [distance, hidx]
      have hiff : outside y ↔ distance gate.u p < 0 := by
        rw [outside, extraExclusion, hi, hd]
        simp only [true_and, and_iff_right h2]
        constructor <;> intro h <;> linarith
      have henv := envelope_major K (amount σ p) (distance gate.u p)
      by_cases hy : outside y
      · have hlt := hiff.mp hy
        rw [ite_eq_left hy, high_eq_source hv]
        have hx : 1 ≤ y.cutoff/2 := by linarith
        have hx' : y.cutoff/2 ≤ 3 := by linarith [gate.h₃]
        have hcut := (compactCutoff_spec 12).2.2.1 y.gap y.ratio (by linarith)
          (by linarith [gate.h₃]) hp.le (by nlinarith [gate.h₃])
        rw [hcut, one_mul]
        rw [ite_eq_left hlt] at henv
        refine le_trans ?_ (add_le_add_left henv K⁻¹)
        rw [amount,hidx,max_eq_right hx,min_eq_right hx']
        have hsum := he (y.cutoff/2) hx y.closed
        have hmul := (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans
          (show 1 * |(∑ q ∈ sourcePrimes (v^2) (y.cutoff/2) y.closed, (q:ℝ)⁻¹) -
            log (y.cutoff/2)| ≤ K⁻¹ by simpa using hsum)
        rw [← abs_mul] at hmul
        linarith [(abs_le.mp hmul).1]
      · rw [ite_eq_right hy, mul_zero]
        rw [ite_eq_right (mt hiff.mpr hy)] at henv
        exact mul_nonneg ((compactCutoff_spec 12).2.1 _).1 (add_nonneg henv (inv_pos.mpr hK).le)
    · rw [ite_eq_right (large_not_outside hg),
        (compactCutoff_spec 12).2.2.2 _ _ (Or.inr (by linarith)),zero_mul,mul_zero]

theorem sum_le_upper {v K σ : ℝ} (hv : 1 < v) (hK : 0 < K) (hs : |σ| ≤ 1)
    (he : primeError v K) {z : Node} (hz : 14 ≤ z.cutoff) (hi : z.side = .even)
    (hl : 199/100 ≤ z.ratio) (hu : z.ratio ≤ 23/10) (hc : Consistent z) :
    σ * signedSum v z (lossReward v) ≤ total (upperTest gate.u σ K) v z := by
  obtain ⟨hvz,hr,hg,_⟩ := source_node_bounds (by linarith : 0 < z.cutoff) z hi hl hu hc rfl
  have ha : admittedEnd z := ⟨hc,by linarith,fun _ => Or.inr (hz.trans hg)⟩
  unfold signedSum total
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ps hp
  have hps : uncappedAllowed v 2 z ps := (Finset.mem_filter.mp hp).2
  rw [source_parity_sign v z hi, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (upper_at_node hv hK hs he (end_preserved ha hvz hr hps))
    (prefixWeight_nonneg _)

end
end JacobsthalResearch.Occupation
