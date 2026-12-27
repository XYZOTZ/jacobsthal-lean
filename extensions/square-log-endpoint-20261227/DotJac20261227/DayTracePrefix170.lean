import DotJac20261227.DayVisitTrace170
import DotJac20261227.DayStopPolicy177

open Finset
open scoped BigOperators
namespace DotJac20261227.DayTracePrefix170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayVisitTrace170 DotJac20261227.DayStateSemantics170
open DotJac20261227.DayStopPolicy177
noncomputable section
open Classical

def afterPath : State→List ℕ→State
  | s,[]=> s
  | s,p::ps=> afterPath (childState s p) ps

theorem follows_end (stop : Stop) (rows : Rows) (s a : State) (path : List ℕ)
    (h : follows stop rows s path a) : a=afterPath s path := by
  induction path generalizing s a with
  | nil => exact h
  | cons p ps ih => exact ih (childState s p) a h.2.2

theorem follows_take (stop : Stop) (rows : Rows) (s a : State) (path : List ℕ)
    (h : follows stop rows s path a) (k : ℕ) :
    follows stop rows s (path.take k) (afterPath s (path.take k)) := by
  induction path generalizing k s a with
  | nil => simp only [List.take_nil,afterPath,follows]
  | cons p ps ih =>
    cases k
    · simp [afterPath,follows]
    · change haltState stop s=false ∧ p∈ available rows s ∧
        follows stop rows (childState s p) (ps.take _) (afterPath (childState s p) (ps.take _))
      exact ⟨h.1,h.2.1,ih (childState s p) a h.2.2 _⟩

theorem prefix_not_halted (stop : Stop) (rows : Rows) (s a : State) (path : List ℕ)
    (h : follows stop rows s path a) (k : ℕ) (hk : k< path.length) :
    haltState stop (afterPath s (path.take k))=false := by
  induction path generalizing k s a with
  | nil => simp at hk
  | cons p ps ih =>
    cases k
    · simpa [afterPath] using h.1
    · change haltState stop (afterPath (childState s p) (ps.take _))=false
      exact ih (childState s p) a h.2.2 _ (by simpa using hk)

/-- Every proper prefix of an actual trace appears in the same non-stopped
visit family, rather than an auxiliary independent family. -/
theorem proper_prefix_internal (stop : Stop) (rows : Rows) (fuel : ℕ)
    (all : Finset ℕ) (a : State) (path : List ℕ) (h : follows stop rows (∅,all,true) path a)
    (hfuel : path.length≤ fuel) (k : ℕ) (hk : k< path.length) :
    afterPath (∅,all,true) (path.take k)∈ visit stop rows false fuel ∅ all true := by
  apply (visit_iff_trace stop rows false fuel ∅ all true _).mpr
  refine ⟨path.take k,?_,follows_take stop rows (∅,all,true) a path h k,
    prefix_not_halted stop rows (∅,all,true) a path h k hk⟩
  simpa only [List.length_take] using min_le_right k path.length |>.trans hfuel

theorem prefix_selection (stop : Stop) (rows : Rows) (all : Finset ℕ)
    (a : State) (path : List ℕ) (h : follows stop rows (∅,all,true) path a) (k : ℕ) :
    (afterPath (∅,all,true) (path.take k)).1=(path.take k).toFinset := by
  have htr := follows_take stop rows (∅,all,true) a path h k
  simpa using follows_selection stop rows (∅,all,true) _ (path.take k) htr

theorem source_stop_even {Y : ℕ} {lam z δ α₁ α₂ α₃ : ℝ} {A : ℕ→ℤ}
    {s Q : Finset ℕ} (h : sourceStop Y lam z δ α₁ α₂ α₃ A s Q=true) :
    s.card%2=0 := by
  change decide (sourceShape Y lam z δ α₁ α₂ s ∧ _) = true at h
  exact (of_decide_eq_true h).1.1

/-- The precise source stopping test is false on every earlier actual prefix,
not just on the earlier even nodes of some external path. The test itself
requires even depth. -/
theorem source_first_stop_trace (Y : ℕ) (lam z δ α₁ α₂ α₃ : ℝ) (A : ℕ→ℤ)
    (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q) (fuel : ℕ) (all : Finset ℕ)
    {a : State} (ha : a∈ visit (sourceStop Y lam z δ α₁ α₂ α₃ A) rows true fuel ∅ all true) :
    let stop := sourceStop Y lam z δ α₁ α₂ α₃ A
    ∃ path : List ℕ, path.length≤ fuel ∧ path.length=a.1.card ∧ path.Pairwise (fun p q=> q< p) ∧
      a.1=path.toFinset ∧ follows stop rows (∅,all,true) path a ∧
      stop path.toFinset ∅=true ∧ (∀ k< path.length,stop (path.take k).toFinset ∅=false) := by
  let stop := sourceStop Y lam z δ α₁ α₂ α₃ A
  obtain ⟨path,hL,htr,hend⟩ := (visit_iff_trace stop rows true fuel ∅ all true a).mp ha
  have hSel : a.1=path.toFinset := by simpa using follows_selection stop rows (∅,all,true) a path htr
  have hst := (terminal_halted stop rows fuel ∅ all true ha).2
  have hterm : stop path.toFinset ∅=true := by
    rw [←hSel]
    exact hst
  refine ⟨path,hL,root_trace_card stop rows hrows all a path htr,
    follows_descending stop rows hrows (∅,all,true) a path htr,hSel,htr,hterm,?_⟩
  intro k hk
  let q := afterPath (∅,all,true) (path.take k)
  have hq : q∈ visit stop rows false fuel ∅ all true :=
    proper_prefix_internal stop rows fuel all a path htr hL k hk
  have hsel := prefix_selection stop rows all a path htr k
  have hpar := (visited_state stop rows hrows false fuel all hq).2.2
  have hn : haltState stop q=false := prefix_not_halted stop rows (∅,all,true) a path htr k hk
  by_contra! hbad
  have hbad' : stop q.1 q.2.1=true := by rw [show q.1=(path.take k).toFinset from hsel]; exact Bool.eq_true_of_not_eq_false hbad
  have heven := source_stop_even hbad'
  have htype : q.2.2=true := by simp [hpar,heven]
  simp [haltState,halted,htype,hbad'] at hn

end
end DotJac20261227.DayTracePrefix170
