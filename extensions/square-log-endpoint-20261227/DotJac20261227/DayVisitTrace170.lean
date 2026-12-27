import DotJac20261227.DayStateSemantics170

open Finset
open scoped BigOperators
namespace DotJac20261227.DayVisitTrace170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
noncomputable section
open Classical

def haltState (stop : Stop) (a : State) := halted stop a.1 a.2.1 a.2.2
def available (rows : Rows) (a : State) := nextRows rows a.1 a.2.1 a.2.2
def childState (a : State) (p : ℕ) : State := (insert p a.1,a.2.1.filter (·< p),!a.2.2)

/-- A concrete selected-prime trace of the exact running first-stop tree.
A halted state cannot have a further step. -/
def follows (stop : Stop) (rows : Rows) : State → List ℕ → State → Prop
  | s,[],a=> a=s
  | s,p::ps,a=> haltState stop s=false ∧ p∈ available rows s ∧ follows stop rows (childState s p) ps a

theorem rootSet_mem {term h : Bool} {s Q : Finset ℕ} {e : Bool} {a : State} :
    a∈ rootSet term h s Q e ↔ term=h ∧ a=(s,Q,e) := by
  by_cases hh : term=h <;> simp [rootSet,hh]

/-- Exact finite traversal semantics in both directions. In particular a
first-stop path cannot still be counted in the non-stopped loss family. -/
theorem visit_iff_trace (stop : Stop) (rows : Rows) (term : Bool)
    (fuel : ℕ) (s Q : Finset ℕ) (e : Bool) (a : State) :
    a∈ visit stop rows term fuel s Q e ↔
      ∃ path : List ℕ,path.length≤ fuel ∧ follows stop rows (s,Q,e) path a ∧ haltState stop a=term := by
  induction fuel generalizing s Q e a with
  | zero =>
    rw [visit,rootSet_mem]
    constructor
    · rintro ⟨hh,rfl⟩
      exact ⟨[],by simp,rfl,hh.symm⟩
    · rintro ⟨path,hlen,htr,hh⟩
      have h0 : path=[] := List.length_eq_zero_iff.mp (by omega)
      subst path
      have he : a=(s,Q,e) := htr
      subst a
      exact ⟨hh.symm,rfl⟩
  | succ n ih =>
    by_cases hh : halted stop s Q e=true
    · simp only [visit,hh,ite_true,rootSet_mem]
      constructor
      · rintro ⟨he,rfl⟩
        exact ⟨[],by simp,rfl,by simpa [haltState,hh] using he.symm⟩
      · rintro ⟨path,hlen,htr,he⟩
        cases path with
        | nil =>
          have hEq : a=(s,Q,e) := htr
          subst a
          exact ⟨by simpa [haltState,hh] using he.symm,rfl⟩
        | cons p ps =>
          have hfalse : haltState stop (s,Q,e)=false := htr.1
          simp [haltState,hh] at hfalse
    · have hfalse : haltState stop (s,Q,e)=false := by
        cases h : halted stop s Q e <;> simp [haltState,h] at hh ⊢
      simp only [visit,hh,Bool.false_eq_true,ite_false,mem_union,rootSet_mem,mem_biUnion]
      constructor
      · rintro (⟨ht,rfl⟩|⟨p,hp,hv⟩)
        · exact ⟨[],by simp,rfl,hfalse.trans ht.symm⟩
        · obtain ⟨ps,hlen,htr,hend⟩ := (ih _ _ _ _).mp hv
          exact ⟨p::ps,by simpa using Nat.succ_le_succ hlen,⟨hfalse,hp,htr⟩,hend⟩
      · rintro ⟨path,hlen,htr,he⟩
        cases path with
        | nil =>
          have hEq : a=(s,Q,e) := htr
          subst a
          exact Or.inl ⟨he.symm.trans hfalse,rfl⟩
        | cons p ps =>
          apply Or.inr
          have hsteps : haltState stop (s,Q,e)=false ∧ p∈ available rows (s,Q,e) ∧
              follows stop rows (childState (s,Q,e) p) ps a := htr
          exact ⟨p,hsteps.2.1,(ih _ _ _ _).mpr ⟨ps,by simpa using hlen,hsteps.2.2,he⟩⟩

theorem follows_selection (stop : Stop) (rows : Rows) (s a : State) (path : List ℕ)
    (htr : follows stop rows s path a) : a.1=s.1∪path.toFinset := by
  induction path generalizing s a with
  | nil =>
    have he : a=s := htr
    subst a
    simp
  | cons p ps ih =>
    have hEq := ih (childState s p) a htr.2.2
    calc
      a.1 = insert p s.1∪ps.toFinset := hEq
      _ = s.1∪(p::ps).toFinset := by
        ext q
        simp only [mem_union,mem_insert,List.toFinset_cons]
        tauto

theorem follows_available (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (s a : State) (path : List ℕ) (htr : follows stop rows s path a) :
    path.toFinset⊆ s.2.1 := by
  induction path generalizing s a with
  | nil => simp
  | cons p ps ih =>
    have hps := ih (childState s p) a htr.2.2
    have hp : p∈ s.2.1 := next_sub rows hrows _ _ _ htr.2.1
    rw [List.toFinset_cons]
    exact insert_subset_iff.mpr ⟨hp,hps.trans (filter_subset _ _)⟩

/-- Actual trace is strictly decreasing, including when two selected primes
originate from the same mesh cell; no distinct-bin hypothesis is inserted. -/
theorem follows_descending (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (s a : State) (path : List ℕ) (htr : follows stop rows s path a) :
    path.Pairwise (fun p q=> q< p) := by
  induction path generalizing s a with
  | nil => simp
  | cons p ps ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih (childState s p) a htr.2.2⟩
    intro q hq
    have h := follows_available stop rows hrows (childState s p) a ps htr.2.2
      (List.mem_toFinset.mpr hq)
    exact (mem_filter.mp h).2

theorem follows_nodup (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (s a : State) (path : List ℕ) (htr : follows stop rows s path a) : path.Nodup :=
  (follows_descending stop rows hrows s a path htr).imp (fun h=> ne_of_gt h)

theorem root_trace_card (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (all : Finset ℕ) (a : State) (path : List ℕ) (htr : follows stop rows (∅,all,true) path a) :
    path.length=a.1.card := by
  rw [follows_selection stop rows (∅,all,true) a path htr]
  simp only [empty_union]
  exact (List.toFinset_card_of_nodup (follows_nodup stop rows hrows _ a path htr)).symm

end
end DotJac20261227.DayVisitTrace170
