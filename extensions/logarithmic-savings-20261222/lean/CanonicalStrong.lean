import SieveTransfer
import JacobsthalResearch.Semantics
open Filter
namespace JacobsthalQueue
theorem j970_eq_pinned (n : ℕ) : j970 n = JacobsthalResearch.j n := rfl
theorem h970_eq_pinned (k : ℕ) : h970 k = JacobsthalResearch.h k := rfl
/-- The strong conditional transfer has literally the same h as the
previous (fixed-power) certified project; there is no indexing alteration. -/
theorem pinned_square_of_rows {c d b A : ℝ} (hc : 0<c) (hcd : c<d)
    (hb : 0<b) (hA : 0≤A)
    (input : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 0<n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, SampleRows d b A k n a) :
    ∀ᶠ k : ℕ in atTop, (JacobsthalResearch.h k:ℝ) ≤ squareScale c k :=
  h970_square_of_rows hc hcd hb hA input
end JacobsthalQueue
