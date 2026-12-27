import Mathlib

open Finset
open scoped BigOperators
namespace DotJac20261227.StopGroupMargin177

/-- The actual finite count loss when removing a small set with nearly
constant reference mass. No assumption that remaining counts are equally
spread. This captures the deterministic last comparison in §177.3. -/
theorem reference_bad_mass {ι : Type*} [DecidableEq ι] (B G : Finset ι)
    (_hG : G ⊆ B) (J : ι → ℝ) (L U : ℝ)
    (hL : ∀ p ∈ B, L ≤ J p) (hU : ∀ p ∈ B, J p ≤ U)
    (hLp : 0 ≤ L) (hnear : U ≤ (101/100:ℝ)*L)
    (hbad : ((B\G).card:ℝ) ≤ (6/100:ℝ)*(B.card:ℝ)) :
    (∑ p ∈ B\G, J p) ≤ (606/10000:ℝ)*∑ p ∈ B,J p := by
  have hsumL : (B.card:ℝ)*L ≤ ∑ p ∈ B,J p := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum hL
  have hsumU : (∑ p ∈ B\G,J p) ≤ ((B\G).card:ℝ)*U := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun p hp ↦ hU p (mem_sdiff.mp hp).1)
  calc
    _ ≤ _ := hsumU
    _ ≤ ((B\G).card:ℝ)*((101/100:ℝ)*L) := mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg _)
    _ ≤ ((6/100:ℝ)*(B.card:ℝ))*((101/100:ℝ)*L) := mul_le_mul_of_nonneg_right hbad (mul_nonneg (by norm_num) hLp)
    _ = (606/10000:ℝ)*((B.card:ℝ)*L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsumL (by norm_num)

/-- Concrete positive margin .2988 > .26 after discarding at most six
percent of the prime population and allowing a 1% J variation. T is the
literal number of admissible integers, not a normalized stochastic variable. -/
theorem stopping_group_margin {ι : Type*} [DecidableEq ι] (B G : Finset ι)
    (hG : G ⊆ B) (J : ι → ℝ) (T : ι → ℕ) (V L U : ℝ)
    (hV : 0 ≤ V) (hL : ∀ p ∈ B, L ≤ J p) (hU : ∀ p ∈ B, J p ≤ U)
    (hLp : 0 ≤ L) (hnear : U ≤ (101/100:ℝ)*L)
    (hbad : ((B\G).card:ℝ) ≤ (6/100:ℝ)*(B.card:ℝ))
    (hLower : (42/100:ℝ)*V*(∑ p ∈ B,J p) ≤ ∑ p ∈ B,(T p:ℝ))
    (hUpper : ∀ p∈B, (T p:ℝ) ≤ 2*V*J p) :
    (2988/10000:ℝ)*V*(∑ p ∈ B,J p) ≤ ∑ p ∈ G,(T p:ℝ) := by
  have hMass := reference_bad_mass B G hG J L U hL hU hLp hnear hbad
  have hLoss : (∑ p ∈ B\G,(T p:ℝ)) ≤ 2*V*(∑ p ∈ B\G,J p) := by
    rw [mul_sum]
    exact sum_le_sum (fun p hp ↦ hUpper p (mem_sdiff.mp hp).1)
  have hLoss' := hLoss.trans (mul_le_mul_of_nonneg_left hMass (by positivity : 0≤2*V))
  have heq : (∑ p ∈ B\G,(T p:ℝ)) + (∑ p ∈ G,(T p:ℝ)) = ∑ p ∈ B,(T p:ℝ) := sum_sdiff hG
  nlinarith only [hLower,hLoss',heq]

#print axioms reference_bad_mass
#print axioms stopping_group_margin
end DotJac20261227.StopGroupMargin177
