import DotJac20261227.DayOuter1893

open Finset
open scoped BigOperators
namespace DotJac20261227.DayOuterTelescope
open DotJac20261227.DayOuter1893
noncomputable section
open Classical

abbrev Reference := Finset ℕ → Finset ℕ → Bool → ℝ

/-- `Branch` describes a prescribed finite tree, indexed by actual already-hit
primes, current admissible prime rows, sign, stop sum, and combined terminal
loss. At a retained child, the next integer row, strict cutoff, parity and
local count are fixed by the original Y and A. Only (1888) is needed locally;
the count part is never a premise. A stopped upper node is not a constructor. -/
inductive Branch (Y : ℕ) (low : Finset ℕ) (a : ℕ→ℤ) (r b : Reference) :
    Finset ℕ → Finset ℕ → Bool → ℝ → ℝ → Prop where
  | stop (s Q : Finset ℕ) :
      Branch Y low a r b s Q true (node Y s low Q a-r s Q true) 0
  | even (s Q : Finset ℕ) (st ls : ℕ→ℝ)
      (model : r s Q true ≤ b s Q true-
        ∑ p∈Q,r (insert p s) (Q.filter (·<p)) false)
      (kids : ∀ p∈Q, Branch Y low a r b (insert p s) (Q.filter (·<p)) false (st p) (ls p)) :
      Branch Y low a r b s Q true (∑ p∈Q,st p)
        (max 0 (b s Q true-base Y s low a) + ∑ p∈Q,ls p)
  | odd (s Q T : Finset ℕ) (sub : T⊆Q) (st ls : ℕ→ℝ)
      (model : b s Q false-∑ p∈T,r (insert p s) (Q.filter (·<p)) true ≤ r s Q false)
      (kids : ∀ p∈T,Branch Y low a r b (insert p s) (Q.filter (·<p)) true (st p) (ls p)) :
      Branch Y low a r b s Q false (∑ p∈T,st p)
        (max 0 (base Y s low a-b s Q false) + ∑ p∈T,ls p)

theorem actual_1893 {Y : ℕ} {low s Q : Finset ℕ} {a : ℕ→ℤ} {r b : Reference}
    {kind : Bool} {st ls : ℝ} (tree : Branch Y low a r b s Q kind st ls) :
    st-ls ≤ if kind then node Y s low Q a-r s Q true else r s Q false-node Y s low Q a := by
  induction tree with
  | stop s Q => simp
  | even s Q st ls model kids ih =>
    have hs : ∑ p∈Q,(st p-ls p) ≤ ∑ p∈Q,(r (insert p s) (Q.filter (·<p)) false-child Y s low Q a p) :=
      sum_le_sum fun p hp=>by simpa [child] using ih p hp
    have localBound := even_step Y s low Q a (b s Q true) (r s Q true) _ model
    simp only [sum_sub_distrib] at hs localBound
    change _ ≤ node Y s low Q a-r s Q true
    linarith only [hs,localBound]
  | odd s Q T sub st ls model kids ih =>
    have hs : ∑ p∈T,(st p-ls p) ≤ ∑ p∈T,(child Y s low Q a p-r (insert p s) (Q.filter (·<p)) true) :=
      sum_le_sum fun p hp=>by simpa [child] using ih p hp
    have localBound := odd_step Y s low Q T a sub (b s Q false) (r s Q false) _ model
    simp only [sum_sub_distrib] at hs localBound
    change _ ≤ r s Q false-node Y s low Q a
    linarith only [hs,localBound]

/-- At the root this controls exactly N(Y,z,A), in either sign, with the true
positive integer interval and congruence convention of theorem 226. It does
not assert that the paper's stopping policy has nonnegative stop total. -/
theorem actual_root_1893 {Y : ℕ} {z : ℝ} {low Q : Finset ℕ} {A : ℕ→ℕ} {r b : Reference}
    {kind : Bool} {st ls : ℝ} (hcover : low∪Q=Nat.primesLE ⌊z⌋₊)
    (tree : Branch Y low (fun p=>(A p:ℤ)) r b ∅ Q kind st ls) :
    st-ls ≤ if kind then (JacobsthalQueue.FinalBridge226.N Y z A:ℝ)-r ∅ Q true
      else r ∅ Q false-(JacobsthalQueue.FinalBridge226.N Y z A:ℝ) := by
  simpa only [root_is_true_count Y z low Q A hcover] using actual_1893 tree

end
end DotJac20261227.DayOuterTelescope
