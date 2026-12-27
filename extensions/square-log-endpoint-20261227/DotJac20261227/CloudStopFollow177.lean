import DotJac20261227.CloudStopSwap177
import DotJac20261227.DayVisitTrace170

open Real Finset
open scoped BigOperators
namespace DotJac20261227.CloudStopFollow177
open DotJac20261227.CloudStopSwap177 DotJac20261227.DayVisitTrace170
open DotJac20261227.DayStateSemantics170 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayStopPolicy177
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DaySourceGrid170
open DotJac20261227.DayGenuineRoot170 DotJac20261227.MorningStopTrace177
noncomputable section
open Classical

def mappedState (all:Finset ℕ) (φ:ℕ→ℕ) (s:State):State :=
  (s.1.image φ,belowSelection all (s.1.image φ),s.2.2)

theorem mapped_root (all:Finset ℕ) (φ:ℕ→ℕ) :
    mappedState all φ (∅,all,true)=(∅,all,true) := by
  simp [mappedState,belowSelection]

theorem mapped_child (all:Finset ℕ) (φ:ℕ→ℕ) (s:State) (q:ℕ) :
    mappedState all φ (childState s q)=childState (mappedState all φ s) (φ q) := by
  simp only [mappedState,childState,Finset.image_insert,below_insert]

/-- Every selected transition of the actual running outer tree survives the
same-cell replacement. The new active-prime set is the *true* strict suffix
below its new selected primes, not a mapped copy of the old active set. -/
theorem follows_swap (Y:ℕ) (lam z δ α₁ α₂ α₃:ℝ) (A:ℕ→ℤ)
    {S all:Finset ℕ} {p t:ℕ} {f:Fraction}
    (hfirst:firstMarked (primeRecord (log z) δ α₃ Y A) A S p f)
    (hall:∀ q∈S,agrees A f q) (ht:agrees A f t)
    (hidx:idx (log z) δ t=idx (log z) δ p)
    (hm:MapShape (log z) δ S (swapMap p t))
    (hmapall:∀ q∈S,swapMap p t q∈all)
    (s a:State) (path:List ℕ) (hs:s.1⊆S)
    (hsQ:s.2.1=belowSelection all s.1) (hpath:path.toFinset⊆S)
    (htr:follows (sourceStop Y lam z δ α₁ α₂ α₃ A)
      (keep (initial Y lam z) (1/(log z)^10) (tag (log z) δ)) s path a) :
    follows (sourceStop Y lam z δ α₁ α₂ α₃ A)
      (keep (initial Y lam z) (1/(log z)^10) (tag (log z) δ))
      (mappedState all (swapMap p t) s) (path.map (swapMap p t))
      (mappedState all (swapMap p t) a) := by
  let φ:=swapMap p t
  let w:=log z
  let l:=tag w δ
  let R₁:=initial Y lam z
  let Γ:=1/w^10
  let stop:=sourceStop Y lam z δ α₁ α₂ α₃ A
  let rows:=keep R₁ Γ l
  have sub:∀ s Q, rows s Q⊆Q:=fun _ _=>filter_subset .. 
  change follows stop rows s path a at htr
  change follows stop rows (mappedState all φ s) (path.map φ) (mappedState all φ a)
  induction path generalizing s a with
  | nil =>
    have h:a=s:=htr
    subst a
    rfl
  | cons q qs ih =>
    change haltState stop s=false ∧ q∈available rows s ∧
      follows stop rows (childState s q) qs a at htr
    have hqS:q∈S:=hpath (List.mem_toFinset.mpr (by simp))
    have hqQ:q∈s.2.1:=next_sub rows sub _ _ _ htr.2.1
    rw [hsQ] at hqQ
    have hqNew:φ q∈belowSelection all (s.1.image φ):=by
      apply mem_filter.mpr
      refine ⟨hmapall q hqS,?_⟩
      intro r hr
      obtain ⟨r',hr',rfl⟩:=mem_image.mp hr
      exact (hm.order q hqS r' (hs hr')).mpr ((mem_filter.mp hqQ).2 r' hr')
    have hsMap:=mapped_subset hm hs
    have hstop:stop (mappedState all φ s).1 (mappedState all φ s).2.1=stop s.1 s.2.1:=
      swap_sourceStop Y lam z δ α₁ α₂ α₃ A hs hfirst hall ht hidx hm
    have hhalt:haltState stop (mappedState all φ s)=false:=by
      change (s.2.2 && stop (mappedState all φ s).1 (mappedState all φ s).2.1)=false
      rw [hstop]
      exact htr.1
    have hnew:q∈available rows s → φ q∈available rows (mappedState all φ s):=by
      intro hq
      have hTag:l (φ q)=l q:=mapped_tag hm hqS
      have hParam:param R₁ Γ l (s.1.image φ) (belowSelection all (s.1.image φ)) false=
        param R₁ Γ l s.1 s.2.1 false:=mapped_param hsMap false false
      cases he:s.2.2
      · have hq':q∈keep R₁ Γ l s.1 s.2.1:=by simpa only [available,nextRows,he,Bool.false_eq_true,ite_false,rows] using hq
        obtain ⟨_,hineq⟩:=mem_filter.mp hq'
        change φ q∈(if s.2.2 then belowSelection all (s.1.image φ)
          else keep R₁ Γ l (s.1.image φ) (belowSelection all (s.1.image φ)))
        simp only [he,Bool.false_eq_true,ite_false]
        apply mem_filter.mpr
        refine ⟨hqNew,?_⟩
        rw [hTag,hParam]
        exact hineq
      · change φ q∈(if s.2.2 then belowSelection all (s.1.image φ)
          else keep R₁ Γ l (s.1.image φ) (belowSelection all (s.1.image φ)))
        simp only [he,ite_true]
        exact hqNew
    have hs':(childState s q).1⊆S:=insert_subset_iff.mpr ⟨hqS,hs⟩
    have hsQ':(childState s q).2.1=belowSelection all (childState s q).1:=by
      change s.2.1.filter (·<q)=belowSelection all (insert q s.1)
      rw [hsQ,below_insert]
    have hpath':qs.toFinset⊆S:=fun x hx=>hpath (List.mem_toFinset.mpr (by simp [List.mem_toFinset.mp hx]))
    change haltState stop (mappedState all φ s)=false ∧
      φ q∈available rows (mappedState all φ s) ∧
      follows stop rows (childState (mappedState all φ s) (φ q)) (qs.map φ) (mappedState all φ a)
    refine ⟨hhalt,hnew htr.2.1,?_⟩
    rw [←mapped_child all φ s q]
    exact ih (childState s q) a hs' hsQ' hpath' htr.2.2

/-- A true terminal visit remains a true terminal visit after replacing
its remembered prime by a conforming prime in its actual grid segment.
Earlier source stops and actual odd-type retention decisions are preserved;
the new selected set is exactly the image under the replacement. -/
theorem terminal_swap (Y:ℕ) (lam z δ α₁ α₂ α₃:ℝ) (A:ℕ→ℤ)
    (all:Finset ℕ) (fuel:ℕ) {a:State} {p t:ℕ} {f:Fraction}
    (hvis:a∈visit (sourceStop Y lam z δ α₁ α₂ α₃ A)
      (keep (initial Y lam z) (1/(log z)^10) (tag (log z) δ)) true fuel ∅ all true)
    (hfirst:firstMarked (primeRecord (log z) δ α₃ Y A) A a.1 p f)
    (hall:∀ q∈a.1,agrees A f q) (ht:agrees A f t)
    (hidx:idx (log z) δ t=idx (log z) δ p)
    (hm:MapShape (log z) δ a.1 (swapMap p t))
    (hmapall:∀ q∈a.1,swapMap p t q∈all) :
    mappedState all (swapMap p t) a∈visit (sourceStop Y lam z δ α₁ α₂ α₃ A)
      (keep (initial Y lam z) (1/(log z)^10) (tag (log z) δ)) true fuel ∅ all true := by
  let φ:=swapMap p t
  let stop:=sourceStop Y lam z δ α₁ α₂ α₃ A
  let rows:=keep (initial Y lam z) (1/(log z)^10) (tag (log z) δ)
  obtain ⟨path,hL,htr,hend⟩:=(visit_iff_trace stop rows true fuel ∅ all true a).mp hvis
  have hSel:a.1=path.toFinset:=by
    simpa using follows_selection stop rows (∅,all,true) a path htr
  have hnew:=follows_swap Y lam z δ α₁ α₂ α₃ A hfirst hall ht hidx hm hmapall
    (∅,all,true) a path (empty_subset _) (by simp [belowSelection]) (by rw [←hSel]) htr
  rw [mapped_root] at hnew
  have hh:stop (mappedState all φ a).1 (mappedState all φ a).2.1=stop a.1 a.2.1:=
    swap_sourceStop Y lam z δ α₁ α₂ α₃ A (Subset.rfl) hfirst hall ht hidx hm
  have hhalt:haltState stop (mappedState all φ a)=true:=by
    change (a.2.2 && stop (mappedState all φ a).1 (mappedState all φ a).2.1)=true
    rw [hh]
    exact hend
  exact (visit_iff_trace stop rows true fuel ∅ all true _).mpr
    ⟨path.map φ,by simpa using hL,hnew,hhalt⟩

#print axioms mappedState
#print axioms mapped_root
#print axioms mapped_child
#print axioms follows_swap
#print axioms terminal_swap
end
end DotJac20261227.CloudStopFollow177
