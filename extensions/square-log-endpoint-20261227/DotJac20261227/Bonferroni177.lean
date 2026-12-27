import Mathlib

namespace DotJac20261227.Bonferroni177
open Finset
open scoped BigOperators Classical
noncomputable section

/-- For any positive number of hits the exact truncated inclusion-exclusion
polynomial is (-1)^r choose(n-1,r). In particular the even and odd partial
sums bracket zero at every truncation order, not just a fixed r. -/
theorem truncated_choose (n r : ℕ) :
    (∑ j ∈ range (r+1), (-1:ℝ)^j * (Nat.choose (n+1) j : ℝ)) =
      (-1:ℝ)^r * (Nat.choose n r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

/-- Pointwise signed indicator with arbitrary truncation order. -/
def truncated (n r : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (-1:ℝ)^j * (Nat.choose n j : ℝ)

theorem truncated_zero (r : ℕ) : truncated 0 r = 1 := by
  induction r with
  | zero => simp [truncated]
  | succ r ih =>
      rw [truncated, sum_range_succ]
      change truncated 0 r + _ = _
      rw [ih, Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ r)]
      simp

theorem even_upper (n r : ℕ) : (if n=0 then 1 else 0 : ℝ) ≤ truncated n (2*r) := by
  cases n with
  | zero => simp [truncated_zero]
  | succ n =>
      simp only [Nat.succ_ne_zero, ite_false, truncated, truncated_choose, pow_mul]
      norm_num

theorem odd_lower (n r : ℕ) : truncated n (2*r+1) ≤ (if n=0 then 1 else 0 : ℝ) := by
  cases n with
  | zero => simp [truncated_zero]
  | succ n =>
      simp only [Nat.succ_ne_zero, ite_false, truncated, truncated_choose, pow_succ, pow_mul]
      norm_num

/-- Genuine finite family of forbidden events. No independence hypothesis. -/
abbrev hitSet {I Ω : Type*} [DecidableEq I]
    (S : Finset I) (event : I → Ω → Prop) (ω : Ω) : Finset I :=
  S.filter (fun i ↦ event i ω)

def intersectionMass {I Ω : Type*} [DecidableEq I] [DecidableEq Ω]
    (T : Finset Ω) (μ : Ω→ℝ) (event : I→Ω→Prop) (A : Finset I) : ℝ :=
  ∑ ω ∈ T, if ∀ i ∈ A, event i ω then μ ω else 0

def survivingMass {I Ω : Type*} [DecidableEq I] [DecidableEq Ω]
    (S : Finset I) (T : Finset Ω) (μ : Ω→ℝ) (event : I→Ω→Prop) : ℝ :=
  ∑ ω ∈ T, if (hitSet S event ω).card=0 then μ ω else 0

def orderMass {I Ω : Type*} [DecidableEq I] [DecidableEq Ω]
    (S : Finset I) (T : Finset Ω) (μ : Ω→ℝ) (event : I→Ω→Prop) (j : ℕ) : ℝ :=
  ∑ A ∈ S.powersetCard j, intersectionMass T μ event A

/-- This is the actual double-counting identity exchanging subsets of
forbidden residues against actual finite weighted sample points. -/
theorem orderMass_eq {I Ω : Type*} [DecidableEq I] [DecidableEq Ω]
    (S : Finset I) (T : Finset Ω) (μ : Ω→ℝ) (event : I→Ω→Prop) (j : ℕ) :
    orderMass S T μ event j =
      ∑ ω ∈ T, μ ω * (Nat.choose (hitSet S event ω).card j : ℝ) := by
  classical
  unfold orderMass intersectionMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω hω
  have H : (S.powersetCard j).filter (fun A ↦ ∀ i ∈ A, event i ω) =
      (hitSet S event ω).powersetCard j := by
    ext A
    simp only [mem_filter, mem_powersetCard, hitSet]
    constructor
    · rintro ⟨⟨hAS, hcard⟩, hev⟩
      exact ⟨fun i hi ↦ mem_filter.mpr ⟨hAS hi, hev i hi⟩, hcard⟩
    · rintro ⟨hAS, hcard⟩
      exact ⟨⟨fun i hi ↦ (mem_filter.mp (hAS hi)).1, hcard⟩,
        fun i hi ↦ (mem_filter.mp (hAS hi)).2⟩
  rw [←sum_filter, H, sum_const, nsmul_eq_mul, card_powersetCard]
  ring

def sievePolynomial {I Ω : Type*} [DecidableEq I] [DecidableEq Ω]
    (S : Finset I) (T : Finset Ω) (μ : Ω→ℝ) (event : I→Ω→Prop) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (-1:ℝ)^j * orderMass S T μ event j

theorem sievePolynomial_eq {I Ω : Type*} [DecidableEq I] [DecidableEq Ω]
    (S : Finset I) (T : Finset Ω) (μ : Ω→ℝ) (event : I→Ω→Prop) (r : ℕ) :
    sievePolynomial S T μ event r =
      ∑ ω∈T, μ ω * truncated (hitSet S event ω).card r := by
  classical
  unfold sievePolynomial truncated
  simp_rw [orderMass_eq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω hω
  apply sum_congr rfl
  intro j hj
  ring

/-- Weighted Bonferroni on true finite intersections, any growing order. -/
theorem lowerUpper {I Ω : Type*} [DecidableEq I] [DecidableEq Ω]
    (S : Finset I) (T : Finset Ω) (μ : Ω→ℝ) (event : I→Ω→Prop)
    (hμ : ∀ ω∈T, 0≤μ ω) (r : ℕ) :
    sievePolynomial S T μ event (2*r+1) ≤ survivingMass S T μ event ∧
    survivingMass S T μ event ≤ sievePolynomial S T μ event (2*r) := by
  classical
  simp_rw [sievePolynomial_eq, survivingMass]
  constructor
  · apply sum_le_sum
    intro ω hω
    have h := mul_le_mul_of_nonneg_left
      (odd_lower (hitSet S event ω).card r) (hμ ω hω)
    simpa only [mul_ite, mul_one, mul_zero] using h
  · apply sum_le_sum
    intro ω hω
    have h := mul_le_mul_of_nonneg_left
      (even_upper (hitSet S event ω).card r) (hμ ω hω)
    simpa only [mul_ite, mul_one, mul_zero] using h

/-- The two actual bounding polynomials differ by precisely one intersection
order, allowing arbitrary truncation-gap control. -/
theorem boundingGap {I Ω : Type*} [DecidableEq I] [DecidableEq Ω]
    (S : Finset I) (T : Finset Ω) (μ : Ω→ℝ) (event : I→Ω→Prop) (r : ℕ) :
    sievePolynomial S T μ event (2*r) - sievePolynomial S T μ event (2*r+1) =
      orderMass S T μ event (2*r+1) := by
  unfold sievePolynomial
  rw [sum_range_succ (fun j ↦ (-1:ℝ)^j * orderMass S T μ event j) (2*r+1)]
  rw [pow_succ, pow_mul]
  norm_num

end
end DotJac20261227.Bonferroni177

