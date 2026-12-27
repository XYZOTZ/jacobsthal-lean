import DotJac20261227.DayPathFamilies170

open Finset
open scoped BigOperators
namespace DotJac20261227.DayPathSums170
open DotJac20261227.DayOuterTelescope DotJac20261227.DayFirstStop170
open DotJac20261227.DayVisitedLoss170 DotJac20261227.DayPathFamilies170 DotJac20261227.DayOuter1893
noncomputable section
open Classical

def sumScore (stop : Stop) (rows : Rows) (terminal : Bool) (x : Reference)
    (n : ℕ) (s Q : Finset ℕ) (e : Bool) : ℝ :=
  ∑ a∈ visit stop rows terminal n s Q e,x a.1 a.2.1 a.2.2

theorem score_rootSet (terminal h : Bool) (x : Reference) (s Q : Finset ℕ) (e : Bool) :
    (∑ a∈ rootSet terminal h s Q e,x a.1 a.2.1 a.2.2) =
      if terminal=h then x s Q e else 0 := by
  by_cases hh : terminal=h <;> simp [rootSet,hh]

theorem score_zero (stop : Stop) (rows : Rows) (terminal : Bool) (x : Reference)
    (s Q : Finset ℕ) (e : Bool) : sumScore stop rows terminal x 0 s Q e =
      if terminal=halted stop s Q e then x s Q e else 0 := by
  unfold sumScore
  rw [visit,score_rootSet]

theorem score_succ (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (terminal : Bool) (x : Reference) (n : ℕ) (s Q : Finset ℕ) (e : Bool)
    (hd : Disjoint s Q) : sumScore stop rows terminal x (n+1) s Q e =
      if halted stop s Q e then (if terminal=true then x s Q e else 0) else
        (if terminal=false then x s Q e else 0)+
        ∑ p∈ nextRows rows s Q e,sumScore stop rows terminal x n (insert p s) (Q.filter (·< p)) (!e) := by
  unfold sumScore
  rw [visit]
  by_cases hh : halted stop s Q e=true
  · simp only [hh,ite_true,score_rootSet]
  · simp only [hh,Bool.false_eq_true,ite_false]
    rw [Finset.sum_union (root_child_disjoint stop rows hrows terminal n s Q e hd),
      score_rootSet,Finset.sum_biUnion]
    intro p hp q hq hpq
    apply disjoint_left.mpr
    intro a ha hb
    exact sibling_selected_disjoint stop rows hrows terminal n s Q e hd
      (next_sub rows hrows s Q e hp) (next_sub rows hrows s Q e hq) hpq ha hb rfl

/-- A finite sum on the actual distinct internal states, not merely a
formal sum over an independently supplied family. -/
theorem internal_sum_eq (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (x : Reference) (n : ℕ) (s Q : Finset ℕ) (e : Bool) (hd : Disjoint s Q) :
    tally stop rows x n s Q e=sumScore stop rows false x n s Q e := by
  induction n generalizing s Q e with
  | zero =>
    rw [score_zero]
    cases e
    · simp [tally,halted]
    · cases hs : stop s Q <;> simp [tally,halted,hs]
  | succ n ih =>
    rw [score_succ stop rows hrows false x n s Q e hd]
    cases e
    · simp only [tally,halted,Bool.false_and,Bool.false_eq_true,ite_false,ite_true,nextRows,
        Bool.not_false]
      congr 1
      apply sum_congr rfl
      intro p hp
      exact ih _ _ _ (child_disjoint hd p)
    · cases hs : stop s Q
      · simp only [tally,halted,hs,Bool.true_and,Bool.false_eq_true,ite_false,ite_true,nextRows,
          Bool.not_true]
        congr 1
        apply sum_congr rfl
        intro p hp
        exact ih _ _ _ (child_disjoint hd p)
      · simp [tally,halted,hs]

/-- The stopping term of (1893) is exactly the sum over the disjoint
first-stopping nodes. Upper-type nodes never occur in this family. -/
theorem stop_sum_eq (Y : ℕ) (low : Finset ℕ) (a : ℕ→ℤ) (r b : Reference) (stop : Stop)
    (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q) (n : ℕ) (s Q : Finset ℕ) (e : Bool)
    (hd : Disjoint s Q) :
    (eval Y low a r b stop rows n s Q e).1=
      sumScore stop rows true (fun s Q e=> node Y s low Q a-r s Q e) n s Q e := by
  induction n generalizing s Q e with
  | zero =>
    rw [score_zero]
    cases e
    · simp [eval,halted]
    · cases hs : stop s Q <;> simp [eval,halted,hs]
  | succ n ih =>
    rw [score_succ stop rows hrows true _ n s Q e hd]
    cases e
    · simp only [eval,halted,Bool.false_and,Bool.false_eq_true,Bool.true_eq_false,ite_false,zero_add,nextRows,
        Bool.not_false]
      apply sum_congr rfl
      intro p hp
      exact ih _ _ _ (child_disjoint hd p)
    · cases hs : stop s Q
      · simp only [eval,halted,hs,Bool.true_and,Bool.false_eq_true,Bool.true_eq_false,ite_false,zero_add,ite_true,
          nextRows,Bool.not_true]
        apply sum_congr rfl
        intro p hp
        exact ih _ _ _ (child_disjoint hd p)
      · simp [eval,halted,hs]

theorem loss_sum_eq (Y : ℕ) (low : Finset ℕ) (a : ℕ→ℤ) (r b : Reference) (stop : Stop)
    (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q) (n : ℕ) (s Q : Finset ℕ) (e : Bool)
    (hd : Disjoint s Q) :
    (eval Y low a r b stop rows n s Q e).2 =
      sumScore stop rows false (rowLoss Y low a b) n s Q e := by
  rw [tally_is_actual_loss,internal_sum_eq stop rows hrows _ n s Q e hd]

end
end DotJac20261227.DayPathSums170
