import DotJac20261227.CloudStopFollow177

open Finset Real
open scoped BigOperators
namespace DotJac20261227.CloudStopKeys177
open DotJac20261227.DayStopPolicy177 DotJac20261227.DaySourceGrid170
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningEqualLogBins170
open DotJac20261227.CloudStopSwap177 DotJac20261227.CloudStopFollow177
open DotJac20261227.DayVisitTrace170 DotJac20261227.DayStateSemantics170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayGenuineRoot170
noncomputable section
open Classical

def firstPrime (records:ℕ→Option Fraction) (A:ℕ→ℤ) (S:Finset ℕ) : ℕ :=
  if h : ∃ p f,firstMarked records A S p f then Classical.choose h else 0

theorem firstPrime_eq {records:ℕ→Option Fraction} {A:ℕ→ℤ} {S:Finset ℕ} {p:ℕ} {f:Fraction}
    (hp:firstMarked records A S p f) : firstPrime records A S=p := by
  unfold firstPrime
  have h : ∃ q g,firstMarked records A S q g := ⟨p,f,hp⟩
  rw [dite_eq_left h]
  obtain ⟨g,hg⟩:=Classical.choose_spec h
  exact (selected_first_unique hg hp).1

abbrev StopKey := Finset ℕ × ℕ

def stopKey (w δ:ℝ) (records:ℕ→Option Fraction) (A:ℕ→ℤ) (a:State) : StopKey :=
  let p:=firstPrime records A a.1
  (a.1.erase p,idx w δ p)

theorem stopKey_eq (w δ:ℝ) {records:ℕ→Option Fraction} {A:ℕ→ℤ} {a:State} {p:ℕ} {f:Fraction}
    (hp:firstMarked records A a.1 p f) : stopKey w δ records A a=(a.1.erase p,idx w δ p) := by
  unfold stopKey
  rw [firstPrime_eq hp]

theorem swap_image_eq {S:Finset ℕ} {p t:ℕ} (hp:p∈S) :
    S.image (swapMap p t)=insert t (S.erase p) := by
  ext q
  simp only [mem_image,mem_insert,mem_erase]
  constructor
  · rintro ⟨r,hr,rfl⟩
    by_cases h:r=p
    · exact Or.inl (by simp [swapMap,h])
    · exact Or.inr ⟨by simp [swapMap,h],by simpa [swapMap,h] using hr⟩
  · rintro (rfl|⟨hne,hq⟩)
    · exact ⟨p,hp,by simp [swapMap]⟩
    · exact ⟨q,hq,by simp [swapMap,hne]⟩

theorem distinct_cell_not_fixed {w δ:ℝ} {S:Finset ℕ} {p t:ℕ}
    (hp:p∈S) (hidx:idx w δ t=idx w δ p) (hinj:Set.InjOn (idx w δ) ↑S) :
    t∉S.erase p := by
  intro ht
  obtain ⟨hne,ht⟩:=mem_erase.mp ht
  exact hne (hinj ht hp hidx)

theorem erase_swap_image {S:Finset ℕ} {p t:ℕ} (hp:p∈S) (ht:t∉S.erase p) :
    (S.image (swapMap p t)).erase t=S.erase p := by
  rw [swap_image_eq hp]
  ext q
  simp only [mem_erase,mem_insert]
  constructor
  · rintro ⟨hn,h|h⟩
    · exact (hn h).elim
    · exact h
  · intro hq
    exact ⟨fun he=>ht (by subst q;exact mem_erase.mpr hq),Or.inr hq⟩

theorem swapped_firstMarked {w δ:ℝ} {records:ℕ→Option Fraction} {A:ℕ→ℤ} {s:Finset ℕ} {p t:ℕ} {f:Fraction}
    (hfirst:firstMarked records A s p f)
    (hrt:records t=some f) (hat:agrees A f t)
    (hm:MapShape w δ s (swapMap p t)) :
    firstMarked records A (s.image (swapMap p t)) t f := by
  refine ⟨mem_image.mpr ⟨p,hfirst.1,by simp [swapMap]⟩,hrt,hat,?_⟩
  intro q hq hgt g
  obtain ⟨q',hq',rfl⟩:=mem_image.mp hq
  have hgt':p<q':=(hm.order p hfirst.1 q' hq').mp (by simpa [swapMap] using hgt)
  simpa [swapMap,ne_of_gt hgt'] using hfirst.2.2.2 q' hq' hgt' g

theorem mapped_selection_inj (all S:Finset ℕ) (p:ℕ) (a:State) (hp:p∈a.1)
    (hsep:∀ t∈S,t∉a.1.erase p) :
    Set.InjOn (fun t=>mappedState all (swapMap p t) a) ↑S := by
  intro t ht r hr he
  have hh := congrArg (fun b:State=>b.1) he
  change a.1.image (swapMap p t)=a.1.image (swapMap p r) at hh
  rw [swap_image_eq hp,swap_image_eq hp] at hh
  have htr:t∈insert r (a.1.erase p):=hh ▸ mem_insert_self _ _
  rcases mem_insert.mp htr with h|h
  · exact h
  · exact (hsep t ht h).elim

/-- Exact group fiber: in the genuine terminal visit family, fixing the
first record's grid index and every other selected prime leaves precisely
the same-cell conforming primes. Both directions include actual first
stopping and actual odd-type path retention. No assumed closure of the
fiber or independently supplied candidate set remains. -/
theorem actual_terminal_fiber (Y:ℕ) (lam z δ α₁ α₂ α₃:ℝ) (A:ℕ→ℤ)
    (all:Finset ℕ) (fuel:ℕ) {a:State} {p:ℕ} {f:Fraction}
    (ha:a∈visit (sourceStop Y lam z δ α₁ α₂ α₃ A)
      (keep (initial Y lam z) (1/(log z)^10) (tag (log z) δ)) true fuel ∅ all true)
    (hfirst:firstMarked (primeRecord (log z) δ α₃ Y A) A a.1 p f)
    (hall:∀ q∈a.1,agrees A f q)
    (hstep:0 ≤ step (log z) δ)
    (hbin:∀ q∈all,binMatches (log z) δ q (idx (log z) δ q)) :
    let w:=log z
    let records:=primeRecord w δ α₃ Y A
    let stop:=sourceStop Y lam z δ α₁ α₂ α₃ A
    let rows:=keep (initial Y lam z) (1/w^10) (tag w δ)
    let H:=visit stop rows true fuel ∅ all true
    let B:=all.filter (fun t=>idx w δ t=idx w δ p)
    let G:=B.filter (agrees A f)
    let key:=stopKey w δ records A
    H.filter (fun b=>key b=key a)=G.image (fun t=>mappedState all (swapMap p t) a) := by
  dsimp only
  let w:=log z
  let records:=primeRecord w δ α₃ Y A
  let stop:=sourceStop Y lam z δ α₁ α₂ α₃ A
  let rows:=keep (initial Y lam z) (1/w^10) (tag w δ)
  let H:=visit stop rows true fuel ∅ all true
  let B:=all.filter (fun t=>idx w δ t=idx w δ p)
  let G:=B.filter (agrees A f)
  let key:=stopKey w δ records A
  change H.filter (fun b=>key b=key a)=G.image (fun t=>mappedState all (swapMap p t) a)
  have hrows:∀ s Q,rows s Q⊆Q:=fun _ _=>filter_subset ..
  have haAll:a.1⊆all:=(visited_state stop rows hrows true fuel all ha).1
  have hshape : sourceShape Y lam z δ α₁ α₂ a.1 := (of_decide_eq_true
    (show decide (sourceShape Y lam z δ α₁ α₂ a.1 ∧ recordOK records A a.1)=true
      from (terminal_halted stop rows fuel ∅ all true ha).2)).1
  have hinj:Set.InjOn (idx w δ) ↑a.1:=hshape.2.2.1
  have hfam (t:ℕ) (ht:t∈G):
      mappedState all (swapMap p t) a∈H ∧ key (mappedState all (swapMap p t) a)=key a := by
    obtain ⟨htB,htagree⟩:=mem_filter.mp ht
    obtain ⟨htall,htidx⟩:=mem_filter.mp htB
    have hm:=swap_shape haAll hfirst.1 htall htidx hstep hbin hinj
    have hmAll (q:ℕ)(hq:q∈a.1):swapMap p t q∈all:=by
      by_cases h:q=p
      · simp [swapMap,h,htall]
      · simp [swapMap,h,haAll hq]
    have hrt:records t=some f:=by
      dsimp only [records,primeRecord]
      rw [htidx]
      exact hfirst.2.1
    have hmark:=swapped_firstMarked hfirst hrt htagree hm
    have hnew:=terminal_swap Y lam z δ α₁ α₂ α₃ A all fuel ha hfirst hall htagree htidx hm hmAll
    refine ⟨hnew,?_⟩
    change stopKey w δ records A (mappedState all (swapMap p t) a)=stopKey w δ records A a
    rw [stopKey_eq w δ (a:=mappedState all (swapMap p t) a) hmark,stopKey_eq w δ hfirst]
    change ((a.1.image (swapMap p t)).erase t,idx w δ t)=(a.1.erase p,idx w δ p)
    rw [erase_swap_image hfirst.1 (distinct_cell_not_fixed hfirst.1 htidx hinj),htidx]
  ext b
  constructor
  · intro hb
    obtain ⟨hbH,hkey⟩:=mem_filter.mp hb
    have hbrec:recordOK records A b.1:=(of_decide_eq_true
      (show decide (sourceShape Y lam z δ α₁ α₂ b.1 ∧ recordOK records A b.1)=true
        from (terminal_halted stop rows fuel ∅ all true hbH).2)).2
    obtain ⟨t,g,hbt,_⟩:=hbrec
    change stopKey w δ records A b=stopKey w δ records A a at hkey
    rw [stopKey_eq w δ hbt,stopKey_eq w δ hfirst] at hkey
    have hfixed:b.1.erase t=a.1.erase p:=congrArg Prod.fst hkey
    have htidx:idx w δ t=idx w δ p:=congrArg Prod.snd hkey
    have hrt:records t=some f:=by
      dsimp only [records,primeRecord]
      rw [htidx]
      exact hfirst.2.1
    have hgf:g=f:=Option.some.inj (hbt.2.1.symm.trans hrt)
    subst g
    have htG:t∈G:=by
      apply mem_filter.mpr
      exact ⟨mem_filter.mpr ⟨(visited_state stop rows hrows true fuel all hbH).1 hbt.1,htidx⟩,hbt.2.2.1⟩
    refine mem_image.mpr ⟨t,htG,?_⟩
    apply selected_inj stop rows hrows true fuel ∅ all true (disjoint_empty_left _) (hfam t htG).1 hbH
    change a.1.image (swapMap p t)=b.1
    rw [swap_image_eq hfirst.1,←hfixed,insert_erase hbt.1]
  · intro hb
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hb
    exact mem_filter.mpr (hfam t ht)

/-- No duplicated grouping and no missing terminal node: each exact key is
counted once, and all selected-set score contributions stay in its fiber. -/
theorem sum_key_partition (H:Finset State) (key:State→StopKey) (score:State→ℝ) :
    (∑ a∈H,score a)=∑ k∈H.image key,∑ a∈H.filter (fun a=>key a=k),score a := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  symm
  rw [sum_eq_single (key a)]
  · simp
  · intro k _hk hne
    simp [Ne.symm hne]
  · intro h
    exact (h (mem_image_of_mem key ha)).elim

#print axioms firstPrime
#print axioms firstPrime_eq
#print axioms stopKey
#print axioms stopKey_eq
#print axioms swap_image_eq
#print axioms distinct_cell_not_fixed
#print axioms erase_swap_image
#print axioms swapped_firstMarked
#print axioms mapped_selection_inj
#print axioms actual_terminal_fiber
#print axioms sum_key_partition
end
end DotJac20261227.CloudStopKeys177
