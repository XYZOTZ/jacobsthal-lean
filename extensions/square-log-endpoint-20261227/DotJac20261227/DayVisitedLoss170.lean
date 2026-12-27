import DotJac20261227.DayFirstStop170

open Finset
open scoped BigOperators
namespace DotJac20261227.DayVisitedLoss170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayOuterTelescope DotJac20261227.DayOuter1893
noncomputable section

/-- Sum any specified row observable over exactly the non-stopped visits of
the same policy/fuel as eval. No abstract independent family is supplied. -/
def tally (stop : Stop) (rows : Rows) (x : Reference) :
    ℕ→Finset ℕ→Finset ℕ→Bool→ℝ
  | 0,s,Q,true => if stop s Q then 0 else x s Q true
  | 0,s,Q,false => x s Q false
  | n+1,s,Q,true => if stop s Q then 0 else
      x s Q true + ∑ p∈ Q,tally stop rows x n (insert p s) (Q.filter (·< p)) false
  | n+1,s,Q,false => x s Q false+
      ∑ p∈ rows s Q,tally stop rows x n (insert p s) (Q.filter (·< p)) true

def rowLoss (Y : ℕ) (low : Finset ℕ) (a : ℕ→ℤ) (b : Reference) : Reference :=
  fun s Q e=> if e then max 0 (b s Q true-base Y s low a) else max 0 (base Y s low a-b s Q false)

theorem tally_is_actual_loss (Y : ℕ) (low : Finset ℕ) (a : ℕ→ℤ) (r b : Reference)
    (stop : Stop) (rows : Rows) (n : ℕ) (s Q : Finset ℕ) (e : Bool) :
    (eval Y low a r b stop rows n s Q e).2=tally stop rows (rowLoss Y low a b) n s Q e := by
  induction n generalizing s Q e with
  | zero =>
    cases e
    · rfl
    · cases hh : stop s Q <;> simp [eval,tally,rowLoss,hh]
  | succ n ih =>
    cases e
    · simp only [eval,tally,rowLoss,Bool.false_eq_true,ite_false,ih]
    · cases hh : stop s Q <;> simp [eval,tally,rowLoss,hh,ih]

theorem tally_zero (stop : Stop) (rows : Rows) (n : ℕ) (s Q : Finset ℕ) (e : Bool) :
    tally stop rows (fun _ _ _=>0) n s Q e=0 := by
  induction n generalizing s Q e with
  | zero => cases e <;> simp [tally]
  | succ n ih => cases e <;> simp [tally,ih]

theorem tally_add (stop : Stop) (rows : Rows) (f g : Reference) (n : ℕ) (s Q : Finset ℕ) (e : Bool) :
    tally stop rows (fun s Q e=> f s Q e+g s Q e) n s Q e =
      tally stop rows f n s Q e+tally stop rows g n s Q e := by
  induction n generalizing s Q e with
  | zero =>
    cases e
    · rfl
    · cases hh : stop s Q <;> simp [tally,hh]
  | succ n ih =>
    cases e
    · simp only [tally,ih,sum_add_distrib]; ring
    · cases hh : stop s Q
      · simp [tally,hh,ih,sum_add_distrib]; ring
      · simp [tally,hh]

theorem tally_const_mul (stop : Stop) (rows : Rows) (c : ℝ) (f : Reference) (n : ℕ)
    (s Q : Finset ℕ) (e : Bool) : tally stop rows (fun s Q e=> c*f s Q e) n s Q e =
      c*tally stop rows f n s Q e := by
  induction n generalizing s Q e with
  | zero =>
    cases e
    · rfl
    · cases hh : stop s Q <;> simp [tally,hh]
  | succ n ih =>
    cases e
    · simp only [tally,ih,mul_add,mul_sum]
    · cases hh : stop s Q <;> simp [tally,hh,ih,mul_add,mul_sum]

/-- Exact positive part of the underlying integer row, not the error in a
surrogate count. The finite actual tree need not satisfy any independence. -/
theorem tally_mono (stop : Stop) (rows : Rows) (f g : Reference)
    (h : ∀ s Q e,f s Q e≤ g s Q e) (n : ℕ) (s Q : Finset ℕ) (e : Bool) :
    tally stop rows f n s Q e ≤ tally stop rows g n s Q e := by
  induction n generalizing s Q e with
  | zero =>
    cases e
    · exact h _ _ _
    · cases hh : stop s Q <;> simp [tally,hh,h]
  | succ n ih =>
    cases e
    · exact add_le_add (h _ _ _) (sum_le_sum fun _ _=> ih _ _ _)
    · cases hh : stop s Q
      · simp only [tally,hh,Bool.false_eq_true,ite_false]
        exact add_le_add (h _ _ _) (sum_le_sum fun _ _=> ih _ _ _)
      · simp [tally,hh]

end
end DotJac20261227.DayVisitedLoss170