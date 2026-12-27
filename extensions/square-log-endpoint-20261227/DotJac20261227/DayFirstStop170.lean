import DotJac20261227.DayOuterTelescope

open Finset
open scoped BigOperators
namespace DotJac20261227.DayFirstStop170
open DotJac20261227.DayOuter1893 DotJac20261227.DayOuterTelescope
noncomputable section
open Classical

abbrev Stop := Finset ℕ → Finset ℕ → Bool
abbrev Rows := Finset ℕ → Finset ℕ → Finset ℕ

/-- First-stop evaluation with explicit fuel. If the active set has size at
most n, every recursive child has enough fuel: a hit removes its own prime.
The zero-fuel case only matters when Q is empty. -/
def eval (Y : ℕ) (low : Finset ℕ) (a : ℕ→ℤ) (r b : Reference) (stop : Stop) (rows : Rows) :
    ℕ → Finset ℕ → Finset ℕ → Bool → ℝ×ℝ
  | 0,s,Q,true => if stop s Q then (node Y s low Q a-r s Q true,0)
      else (0,max 0 (b s Q true-base Y s low a))
  | 0,s,Q,false => (0,max 0 (base Y s low a-b s Q false))
  | n+1,s,Q,true => if stop s Q then (node Y s low Q a-r s Q true,0) else
      ((∑ p∈ Q,(eval Y low a r b stop rows n (insert p s) (Q.filter (·< p)) false).1),
      max 0 (b s Q true-base Y s low a)+
      ∑ p∈ Q,(eval Y low a r b stop rows n (insert p s) (Q.filter (·< p)) false).2)
  | n+1,s,Q,false =>
      ((∑ p∈ rows s Q,(eval Y low a r b stop rows n (insert p s) (Q.filter (·< p)) true).1),
      max 0 (base Y s low a-b s Q false)+
      ∑ p∈ rows s Q,(eval Y low a r b stop rows n (insert p s) (Q.filter (·< p)) true).2)

theorem child_smaller {Q : Finset ℕ} {p : ℕ} (hp : p∈ Q) :
    (Q.filter (·< p)).card< Q.card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Finset.filter_subset ..)).mpr
  exact ⟨p,hp,fun hf=>(lt_irrefl p) (Finset.mem_filter.mp hf).2⟩

/-- Reached states are identified by an invariant closed only on the
non-stopped, retained edges. At stopped nodes no model or child hypothesis
is requested. The value is the actual computed sum, not an arbitrary
existential tree witness. -/
theorem eval_branch (Y : ℕ) (low : Finset ℕ) (a : ℕ→ℤ) (r b : Reference)
    (stop : Stop) (rows : Rows) (I : Finset ℕ→Finset ℕ→Bool→Prop)
    (ev : ∀ s Q,I s Q true → stop s Q=false →
      (r s Q true ≤ b s Q true-∑ p∈ Q,r (insert p s) (Q.filter (·< p)) false) ∧
      (∀ p∈ Q,I (insert p s) (Q.filter (·< p)) false))
    (od : ∀ s Q,I s Q false → rows s Q⊆ Q ∧
      (b s Q false-∑ p∈ rows s Q,r (insert p s) (Q.filter (·< p)) true ≤ r s Q false) ∧
      (∀ p∈ rows s Q,I (insert p s) (Q.filter (·< p)) true))
    (n : ℕ) (s Q : Finset ℕ) (e : Bool) (hn : Q.card≤ n) (hi : I s Q e) :
    Branch Y low a r b s Q e (eval Y low a r b stop rows n s Q e).1
      (eval Y low a r b stop rows n s Q e).2 := by
  induction n generalizing s Q e with
  | zero =>
    have hz : Q=∅ := Finset.card_eq_zero.mp (by omega)
    subst Q
    cases e with
    | false =>
      obtain ⟨hs,hm,_⟩ := od s ∅ hi
      have ht : rows s ∅=∅ := by
        ext p; constructor
        · exact fun hp=> hs hp
        · intro hp; simp at hp
      have hb := Branch.odd (Y:=Y) (low:=low) (a:=a) (r:=r) (b:=b) s ∅ (rows s ∅) hs
        (fun _=>0) (fun _=>0) hm (by simp [ht])
      simpa [eval,ht] using hb
    | true =>
      cases h : stop s ∅ with
      | true => simpa [eval,h] using (Branch.stop (Y:=Y) (low:=low) (a:=a) (r:=r) (b:=b) s ∅)
      | false =>
        obtain ⟨hm,_⟩ := ev s ∅ hi h
        have hb := Branch.even (Y:=Y) (low:=low) (a:=a) (r:=r) (b:=b) s ∅ (fun _=>0)
          (fun _=>0) hm (by simp)
        simpa [eval,h] using hb
  | succ n ih =>
    cases e with
    | false =>
      obtain ⟨hs,hm,hchild⟩ := od s Q hi
      apply Branch.odd s Q (rows s Q) hs _ _ hm
      intro p hp
      have ht := child_smaller (hs hp)
      exact ih _ _ _ (by omega) (hchild p hp)
    | true =>
      cases h : stop s Q with
      | true => simpa [eval,h] using (Branch.stop (Y:=Y) (low:=low) (a:=a) (r:=r) (b:=b) s Q)
      | false =>
        obtain ⟨hm,hchild⟩ := ev s Q hi h
        simp only [eval,h,Bool.false_eq_true,ite_false]
        apply Branch.even s Q _ _ hm
        intro p hp
        have ht := child_smaller hp
        exact ih _ _ _ (by omega) (hchild p hp)

end
end DotJac20261227.DayFirstStop170