import DotJac20261227.DayVisitedLoss170

open Finset
open scoped BigOperators
namespace DotJac20261227.DayPathFamilies170
open DotJac20261227.DayOuterTelescope DotJac20261227.DayFirstStop170 DotJac20261227.DayVisitedLoss170
open DotJac20261227.DayOuter1893
noncomputable section
open Classical

abbrev State := Finset ℕ × Finset ℕ × Bool

def halted (stop : Stop) (s Q : Finset ℕ) (e : Bool) : Bool := e && stop s Q

def nextRows (rows : Rows) (s Q : Finset ℕ) (e : Bool) : Finset ℕ :=
  if e then Q else rows s Q

def rootSet (terminal : Bool) (h : Bool) (s Q : Finset ℕ) (e : Bool) : Finset State :=
  if terminal=h then {(s,Q,e)} else ∅

def visit (stop : Stop) (rows : Rows) (terminal : Bool) :
    ℕ → Finset ℕ → Finset ℕ → Bool → Finset State
  | 0,s,Q,e => rootSet terminal (halted stop s Q e) s Q e
  | n+1,s,Q,e =>
    if halted stop s Q e then rootSet terminal true s Q e else
      rootSet terminal false s Q e ∪ (nextRows rows s Q e).biUnion
        (fun p => visit stop rows terminal n (insert p s) (Q.filter (·< p)) (!e))

theorem next_sub (rows : Rows) (hrows : ∀ s Q, rows s Q ⊆ Q) (s Q : Finset ℕ) (e : Bool) :
    nextRows rows s Q e ⊆ Q := by
  cases e
  · simpa [nextRows] using hrows s Q
  · simp [nextRows]

/-- Reached nodes contain exactly a subset of the available primes together
with their ancestral hits. This does not give an independent free path
family. -/
theorem visit_bounds (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (terminal : Bool) (n : ℕ) (s Q : Finset ℕ) (e : Bool) {a : State}
    (ha : a∈ visit stop rows terminal n s Q e) : s⊆ a.1 ∧ a.1⊆ s∪Q ∧ a.2.1⊆ Q := by
  induction n generalizing s Q e a with
  | zero =>
    simp only [visit,rootSet] at ha
    split at ha
    · simp only [mem_singleton] at ha
      subst a
      exact ⟨Subset.rfl,subset_union_left,Subset.rfl⟩
    · simp at ha
  | succ n ih =>
    simp only [visit] at ha
    split at ha
    · simp only [rootSet] at ha
      split at ha
      · simp only [mem_singleton] at ha
        subst a
        exact ⟨Subset.rfl,subset_union_left,Subset.rfl⟩
      · simp at ha
    · rcases mem_union.mp ha with ha|ha
      · simp only [rootSet] at ha
        split at ha
        · simp only [mem_singleton] at ha
          subst a
          exact ⟨Subset.rfl,subset_union_left,Subset.rfl⟩
        · simp at ha
      · rcases mem_biUnion.mp ha with ⟨p,hp,ha⟩
        have hpQ := next_sub rows hrows s Q e hp
        obtain ⟨h1,h2,h3⟩ := ih (insert p s) (Q.filter (·< p)) (!e) ha
        refine ⟨(subset_insert p s).trans h1,h2.trans ?_,h3.trans (filter_subset _ _)⟩
        intro j hj
        rcases mem_union.mp hj with hj|hj
        · rcases mem_insert.mp hj with rfl|hj
          · exact mem_union_right _ hpQ
          · exact mem_union_left _ hj
        · exact mem_union_right _ (mem_filter.mp hj).1

/-- Distinct immediate retained hits have disjoint descendant selected sets,
because all subsequent hits are strictly smaller than that first hit. -/
theorem sibling_selected_disjoint (stop : Stop) (rows : Rows)
    (hrows : ∀ s Q,rows s Q⊆ Q) (terminal : Bool) (n : ℕ)
    (s Q : Finset ℕ) (e : Bool) (hd : Disjoint s Q) {p q : ℕ}
    (hp : p∈ Q) (hq : q∈ Q) (hpq : p≠q) {a b : State}
    (ha : a∈ visit stop rows terminal n (insert p s) (Q.filter (·< p)) (!e))
    (hb : b∈ visit stop rows terminal n (insert q s) (Q.filter (·< q)) (!e)) :
    a.1≠b.1 := by
  obtain ⟨a1,a2,_⟩ := visit_bounds stop rows hrows terminal n _ _ _ ha
  obtain ⟨b1,b2,_⟩ := visit_bounds stop rows hrows terminal n _ _ _ hb
  have hps : p∉ s := fun h=> disjoint_left.mp hd h hp
  have hqs : q∉ s := fun h=> disjoint_left.mp hd h hq
  intro hab
  rcases lt_or_gt_of_ne hpq with hlt|hgt
  · have hqA : q∈ a.1 := by rw [hab]; exact b1 (mem_insert_self _ _)
    rcases mem_union.mp (a2 hqA) with hh|hh
    · rcases mem_insert.mp hh with hh|hh
      · exact hpq hh.symm
      · exact hqs hh
    · exact (not_lt_of_ge hlt.le) (mem_filter.mp hh).2
  · have hpB : p∈ b.1 := by rw [←hab]; exact a1 (mem_insert_self _ _)
    rcases mem_union.mp (b2 hpB) with hh|hh
    · rcases mem_insert.mp hh with hh|hh
      · exact hpq hh
      · exact hps hh
    · exact (not_lt_of_ge hgt.le) (mem_filter.mp hh).2

theorem child_disjoint {s Q : Finset ℕ} (hd : Disjoint s Q) (p : ℕ) :
    Disjoint (insert p s) (Q.filter (·< p)) := by
  apply disjoint_left.mpr
  intro j hj hQ
  rcases mem_insert.mp hj with rfl|hj
  · exact lt_irrefl _ (mem_filter.mp hQ).2
  · exact disjoint_left.mp hd hj (mem_filter.mp hQ).1

theorem root_child_disjoint (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (terminal : Bool) (n : ℕ) (s Q : Finset ℕ) (e : Bool) (hd : Disjoint s Q) :
    Disjoint (rootSet terminal false s Q e)
      ((nextRows rows s Q e).biUnion (fun p=> visit stop rows terminal n (insert p s) (Q.filter (·< p)) (!e))) := by
  apply disjoint_left.mpr
  intro a ha hb
  simp only [rootSet] at ha
  split at ha
  · simp only [mem_singleton] at ha
    subst a
    rcases mem_biUnion.mp hb with ⟨p,hp,hpV⟩
    have hpQ := next_sub rows hrows s Q e hp
    have hm := (visit_bounds stop rows hrows terminal n _ _ _ hpV).1
    exact disjoint_left.mp hd (hm (mem_insert_self _ _)) hpQ
  · simp at ha

/-- Projection from reached states to selected finite prime sets is injective,
even with a history-dependent first stopping rule and discarded odd rows. -/
theorem selected_inj (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (terminal : Bool) (n : ℕ) (s Q : Finset ℕ) (e : Bool) (hd : Disjoint s Q) :
    Set.InjOn (fun a:State=> a.1) ↑(visit stop rows terminal n s Q e) := by
  induction n generalizing s Q e with
  | zero =>
    intro a ha b hb _
    change a∈ visit stop rows terminal 0 s Q e at ha
    change b∈ visit stop rows terminal 0 s Q e at hb
    simp only [visit,rootSet] at ha hb
    split at ha
    · rename_i hh
      simp only [hh,ite_true,mem_singleton] at hb
      simp only [mem_singleton] at ha
      exact ha.trans hb.symm
    · simp at ha
  | succ n ih =>
    intro a ha b hb hab
    change a.1=b.1 at hab
    change a∈ visit stop rows terminal (n+1) s Q e at ha
    change b∈ visit stop rows terminal (n+1) s Q e at hb
    by_cases hs : halted stop s Q e=true
    · simp only [visit,hs,ite_true,rootSet] at ha hb
      split at ha
      · rename_i hh
        simp only [hh,ite_true,mem_singleton] at hb
        simp only [mem_singleton] at ha
        exact ha.trans hb.symm
      · simp at ha
    · simp only [visit,hs] at ha hb
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
      · simp only [rootSet] at ha hb
        split at ha
        · rename_i hh
          simp only [hh,ite_true,mem_singleton] at hb
          simp only [mem_singleton] at ha
          exact ha.trans hb.symm
        · simp at ha
      · simp only [rootSet] at ha
        split at ha
        · simp only [mem_singleton] at ha
          subst a
          rcases mem_biUnion.mp hb with ⟨q,hq,hb⟩
          have hm := (visit_bounds stop rows hrows terminal n _ _ _ hb).1 (mem_insert_self q s)
          have hqm : q∈ s := by rw [←hab] at hm; exact hm
          exact (disjoint_left.mp hd hqm (next_sub rows hrows s Q e hq)).elim
        · simp at ha
      · simp only [rootSet] at hb
        split at hb
        · simp only [mem_singleton] at hb
          subst b
          rcases mem_biUnion.mp ha with ⟨p,hp,ha⟩
          have hm := (visit_bounds stop rows hrows terminal n _ _ _ ha).1 (mem_insert_self p s)
          have hpm : p∈ s := by rw [hab] at hm; exact hm
          exact (disjoint_left.mp hd hpm (next_sub rows hrows s Q e hp)).elim
        · simp at hb
      · rcases mem_biUnion.mp ha with ⟨p,hp,ha⟩
        rcases mem_biUnion.mp hb with ⟨q,hq,hb⟩
        by_cases hpq : p=q
        · subst q
          exact ih _ _ _ (child_disjoint hd p) ha hb hab
        · exact (sibling_selected_disjoint stop rows hrows terminal n s Q e hd
            (next_sub rows hrows s Q e hp) (next_sub rows hrows s Q e hq) hpq ha hb hab).elim

def weight (s : Finset ℕ) : ℝ := ∏ p∈ s,(1/(p:ℝ))

theorem total_path_weight (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (terminal : Bool) (n : ℕ) (all : Finset ℕ) (e : Bool) :
    (∑ a∈ visit stop rows terminal n ∅ all e,weight a.1) ≤
       ∏ p∈ all,(1+1/(p:ℝ)) := by
  let H := visit stop rows terminal n ∅ all e
  have hsub : H.image (fun a:State=> a.1) ⊆ all.powerset := by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    apply mem_powerset.mpr
    simpa using (visit_bounds stop rows hrows terminal n ∅ all e ha).2.1
  rw [←Finset.sum_image (selected_inj stop rows hrows terminal n ∅ all e (disjoint_empty_left _))]
  calc
    _ ≤ ∑ s∈ all.powerset,weight s := sum_le_sum_of_subset_of_nonneg hsub (by
      intro s _ _
      unfold weight
      exact prod_nonneg fun p _=> by positivity)
    _ = _ := by
      unfold weight
      simpa only [add_comm] using (Finset.prod_add_one (f:=fun p:ℕ=>1/(p:ℝ)) all).symm

end
end DotJac20261227.DayPathFamilies170

