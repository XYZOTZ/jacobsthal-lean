import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact finite, distribution-free identities behind §173.2, equations (1927)
and (1928). Does not assert the concentration bound from §171. -/
open scoped BigOperators
namespace JacobsthalQueue
noncomputable section

theorem suffix_abel (n : ℕ) (q T : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, q (i+1)*(T i - T (i+1)) =
      q 0*T 0 - q n*T n +
        ∑ i ∈ Finset.range n, (q (i+1)-q i)*T i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

theorem sum_increments (n : ℕ) (q : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (q (i+1)-q i) = q n-q 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- One-sided tail bounds suffice: no hypothesis on the sign of any individual
centered reward, and no independence assumption, is used. -/
theorem bounded_weighted_suffix (n : ℕ) (q T : ℕ → ℝ) (ε : ℝ)
    (hq : 0 ≤ q 0) (hm : Monotone q) (hend : T n = 0)
    (hs : ∀ i ≤ n, T i ≤ ε) :
    ∑ i ∈ Finset.range n, q (i+1)*(T i - T (i+1)) ≤ q n*ε := by
  have hsum : ∑ i ∈ Finset.range n, (q (i+1)-q i)*T i ≤
      ∑ i ∈ Finset.range n, (q (i+1)-q i)*ε := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (hs i (Nat.le_of_lt (Finset.mem_range.mp hi)))
      (sub_nonneg.mpr (hm (Nat.le_succ i)))
  rw [← Finset.sum_mul, sum_increments] at hsum
  rw [suffix_abel,hend,mul_zero,sub_zero]
  linarith [mul_le_mul_of_nonneg_left (hs 0 n.zero_le) hq]

/-- Polynomial primitive of the affine sampling weight; the additive constant
in an antiderivative cancels between the endpoints. -/
def samplePrimitive (a v x : ℝ) := (1-a/v)*x-x^2/(2*v)

theorem primitive_step (a : ℝ) {v : ℝ} (hv : v ≠ 0) (x y : ℝ) :
    (1-(a+x)/v)*(x-y) =
      samplePrimitive a v x - samplePrimitive a v y - (x-y)^2/(2*v) := by
  unfold samplePrimitive
  field_simp
  ring

/-- Exact finite identity (1928) after evaluating the integral of its affine
integrand. The quadratic correction is subtracted, not added. -/
theorem sampling_path_identity (n : ℕ) (t : ℕ → ℝ) (a : ℝ) {v : ℝ} (hv : v ≠ 0) :
    ∑ i ∈ Finset.range n, (1-(a+t i)/v)*(t i-t (i+1)) =
      samplePrimitive a v (t 0) - samplePrimitive a v (t n) -
        (∑ i ∈ Finset.range n, (t i - t (i+1))^2)/(2*v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, primitive_step _ hv]
    ring

end
end JacobsthalQueue