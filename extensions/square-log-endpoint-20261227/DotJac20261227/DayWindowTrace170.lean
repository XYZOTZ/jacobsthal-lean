import DotJac20261227.DayTracePrefix170
import DotJac20261227.DaySourceGrid170
import DotJac20261227.Eq1916TrueLeaves
import DotJac20261227.Eq1908GridAlignment

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayWindowTrace170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayVisitTrace170 DotJac20261227.DayTracePrefix170
open DotJac20261227.DayStateSemantics170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayActualMesh170 DotJac20261227.DaySourceGrid170 DotJac20261227.DayCutoffs170
noncomputable section
open Classical

theorem follows_at (stop : Stop) (rows : Rows) (s a : State) (path : List ℕ)
    (htr : follows stop rows s path a) (j : ℕ) (hj : j< path.length) :
    let q := afterPath s (path.take j)
    let p := path[j]
    haltState stop q=false ∧ p∈ available rows q ∧
      afterPath s (path.take (j+1))=childState q p := by
  induction path generalizing s a j with
  | nil => simp at hj
  | cons p ps ih =>
    cases j with
    | zero =>
      simp only [List.take_zero,afterPath,List.getElem_cons_zero,List.take_succ_cons]
      exact ⟨htr.1,htr.2.1,True.intro⟩
    | succ j =>
      have hj' : j< ps.length := by simpa using hj
      simpa only [List.take_succ_cons,List.getElem_cons_succ,afterPath] using
        ih (childState s p) a htr.2.2 j hj'

theorem pairwise_index {path : List ℕ} (h : path.Pairwise (fun p q=> q< p))
    {i j : ℕ} (hij : i< j) (hj : j< path.length) :
    path[j]< path[i]'(hij.trans hj) := by
  induction path generalizing i j with
  | nil => simp at hj
  | cons p ps ih =>
    obtain ⟨hall,hpair⟩ := List.pairwise_cons.mp h
    cases j with
    | zero => omega
    | succ j =>
      have hj' : j< ps.length := by simpa using hj
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero,List.getElem_cons_succ]
        exact hall _ (List.getElem_mem hj')
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact ih hpair (by omega) hj'

def pathChoice (path : List ℕ) (j : Fin path.length) := path[j.val]

theorem pathChoice_mem (path : List ℕ) (j : Fin path.length) :
    pathChoice path j∈ path.toFinset := List.mem_toFinset.mpr (List.getElem_mem j.isLt)

theorem pathChoice_image (path : List ℕ) : (Finset.univ.image (pathChoice path))=path.toFinset := by
  ext p
  constructor
  · rintro hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact pathChoice_mem path j
  · intro hp
    obtain ⟨i,hi,hv⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
    exact mem_image.mpr ⟨⟨i,hi⟩,mem_univ _,hv⟩

theorem pathChoice_strict (path : List ℕ) (h : path.Pairwise (fun p q=> q< p)) :
    StrictAnti (pathChoice path) := by
  intro i j hij
  exact pairwise_index h hij j.isLt

theorem pathChoice_product (path : List ℕ) (h : path.Pairwise (fun p q=> q< p)) :
    (∏ j : Fin path.length,pathChoice path j)=∏ p∈ path.toFinset,p := by
  rw [←pathChoice_image path,Finset.prod_image]
  exact (pathChoice_strict path h).injective.injOn

/-- An actual internal node satisfying the small-R/short/distinct-cell and
missing-window predicates determines a literal discrete prime trace of the
sibling (1916) theorem. No first-terminal crossing is imposed. -/
theorem internal_as_window_trace {w δ R₁ K lo hi : ℝ} (hw : 1< w)
    (hn : 0< DotJac20261227.MorningEqualLogBins170.count w δ)
    (all : Finset ℕ) (hlo : all=outer ⌊cutoff w δ⌋₊ ⌊exp w⌋₊)
    (stop : Stop) (nFuel : ℕ)
    (a : State)
    (ha : a∈ visit stop (keep R₁ (1/w^10) (tag w δ)) false nFuel ∅ all true)
    (hdist : Set.InjOn (idx w δ) ↑a.1)
    (hend : param R₁ (1/w^10) (tag w δ) a.1 a.2.1 a.2.2≤ K)
    (hmiss : ∀ path : List ℕ, follows stop (keep R₁ (1/w^10) (tag w δ)) (∅,all,true) path a →
      ∀ j : Fin path.length,
      let q := afterPath (∅,all,true) (path.take (j.val+1))
      let l := tag w δ (pathChoice path j)
      ¬(q.2.2=true ∧ lo≤ l ∧ l≤ hi ∧ 206/100≤ param R₁ (1/w^10) (tag w δ) q.1 q.2.1 q.2.2/l ∧
        param R₁ (1/w^10) (tag w δ) q.1 q.2.1 q.2.2/l≤216/100)) :
    ∃ f : Fin a.1.card→ℕ,∃ u : DotJac20261227.Eq1916OriginalLabels.Word w (w^δ) a.1.card,
      ∃ r : ℕ→ℝ,∃ e : ℕ→Bool,
      DotJac20261227.Eq1916TrueLeaves.Leaf f u R₁ (1/w^10) K lo hi true r e ∧
        (∏ j,f j) = ∏ p∈ a.1,p := by
  let rows := keep R₁ (1/w^10) (tag w δ)
  have hrows : ∀ s Q,rows s Q⊆ Q := fun _ _=> filter_subset .. 
  obtain ⟨path,hFuel,htr,_⟩ := (visit_iff_trace stop rows false nFuel ∅ all true a).mp ha
  have hcard := root_trace_card stop rows hrows all a path htr
  have hsel : a.1=path.toFinset := by simpa using follows_selection stop rows (∅,all,true) a path htr
  let f := pathChoice path
  have hpath := follows_descending stop rows hrows (∅,all,true) a path htr
  have hf : StrictAnti f := pathChoice_strict path hpath
  have hsub : path.toFinset⊆ all := follows_available stop rows hrows (∅,all,true) a path htr
  have hbin (j : Fin path.length) : binMatches w δ (f j) (idx w δ (f j)) := by
    have hp := hsub (pathChoice_mem path j)
    rw [hlo] at hp
    obtain ⟨hpL,hpU⟩ := mem_filter.mp hp
    have hprime := (Nat.mem_primesLE.mp hpL).2
    exact idx_matches hprime hn hpU ((Nat.le_floor_iff' hprime.ne_zero).mp (Nat.mem_primesLE.mp hpL).1)
  let u : DotJac20261227.Eq1916OriginalLabels.Word w (w^δ) path.length :=
    fun j => ⟨idx w δ (f j),(show idx w δ (f j)< DotJac20261227.Eq1908OriginalGrid.segments w (w^δ) by
      rw [DotJac20261227.Eq1908GridAlignment.count_eq (zero_lt_one.trans hw)]
      exact (hbin j).1)⟩
  have hlabel (j : Fin path.length) : DotJac20261227.Eq1916OriginalLabels.repr u j=tag w δ (f j) := by
    exact DotJac20261227.Eq1908GridAlignment.representative_eq hw (idx w δ (f j))
  let q := fun k=> afterPath (∅,all,true) (path.take k)
  let r := fun k=> param R₁ (1/w^10) (tag w δ) (q k).1 (q k).2.1 (q k).2.2
  let e := fun k=>(q k).2.2
  have hat (j : Fin path.length) := follows_at stop rows (∅,all,true) a path htr j.val j.isLt
  have htrace : DotJac20261227.Eq1916TrueLeaves.Leaf f u R₁ (1/w^10) K lo hi true r e := by
    constructor
    · intro j
      apply (DotJac20261227.Eq1908GridAlignment.actual_bin_iff hw (idx w δ (f j)) (f j)).mpr
      have hp := hsub (pathChoice_mem path j)
      rw [hlo] at hp
      exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,(hbin j).2.1,(hbin j).2.2⟩
    · exact hf
    · intro i j hh
      apply hf.injective
      exact hdist (hsel.symm ▸ pathChoice_mem path i) (hsel.symm ▸ pathChoice_mem path j)
        (congrArg Fin.val hh)
    · simp [r,q,afterPath,param]
    · rfl
    · intro j
      have hchild := (hat j).2.2
      change q (j.val+1)=childState (q j.val) (f j) at hchild
      have hq := proper_prefix_internal stop rows nFuel all a path htr hFuel j.val j.isLt
      have hv := visited_state stop rows hrows false nFuel all hq
      have hp : f j∈(q j.val).2.1 := next_sub rows hrows _ _ _ (hat j).2.1
      have hnot : f j∉(q j.val).1 := by
        rw [hv.2.1] at hp
        exact fun hh=> lt_irrefl (f j) ((mem_filter.mp hp).2 _ hh)
      change param R₁ (1/w^10) (tag w δ) (q (j.val+1)).1 (q (j.val+1)).2.1 (q (j.val+1)).2.2 =
        r j.val-(DotJac20261227.Eq1916OriginalLabels.repr u j-1/w^10)
      rw [hchild,hlabel j]
      exact param_update R₁ (1/w^10) (tag w δ) hnot _ _ _ _
    · intro j
      change (q (j.val+1)).2.2= !(q j.val).2.2
      rw [show q (j.val+1)=childState (q j.val) (f j) from (hat j).2.2]
      rfl
    · intro j he
      have hp := (hat j).2.1
      change f j∈ nextRows rows (q j.val).1 (q j.val).2.1 (q j.val).2.2 at hp
      change (q j.val).2.2=false at he
      rw [he] at hp
      change f j∈ rows (q j.val).1 (q j.val).2.1 at hp
      rw [hlabel j]
      exact (mem_filter.mp hp).2
    · have hq : q path.length=a := by
        dsimp only [q]
        rw [List.take_length]
        exact (follows_end stop rows (∅,all,true) a path htr).symm
      dsimp only [r]
      rw [hq]
      exact hend
    · intro j
      rw [hlabel j]
      exact hmiss path htr j
  have hprod := pathChoice_product path hpath
  rw [←hcard]
  exact ⟨f,u,r,e,htrace,hprod.trans (by rw [hsel])⟩

end
end DotJac20261227.DayWindowTrace170
