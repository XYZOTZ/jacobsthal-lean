import DotJac20261227.DayThinBetaWalkFields230
import DotJac20261227.Eq1907LongWeights

open Real Filter Finset
open scoped Topology BigOperators
namespace DotJac20261227.DayThinTestingLeaves230
open DotJac20261227.DayThinActualRetention230 DotJac20261227.DayThinRates230
open DotJac20261227.DayThinRetention230 DotJac20261227.DayThinBetaWalkFields230
open DotJac20261227.Eq1907LongWeights
noncomputable section
open Classical

def listsAt (P:Finset ℕ) (n:ℕ) : Finset (List ℕ) :=
  (univ:Finset (Fin n → P)).image (fun f=>List.ofFn (fun j=>(f j).val))

theorem mem_listsAt (P:Finset ℕ) (n:ℕ) (I:List ℕ) :
    I∈listsAt P n ↔ I.length=n  ∧  ∀p∈I,p∈P := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩:=mem_image.mp h
    refine ⟨by simp,?_⟩
    intro p hp
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp hp
    rw [←hi]
    exact (f i).property
  · rintro ⟨hlen,hmem⟩
    subst n
    let f:Fin I.length→P:=fun j=>⟨I[j.val],hmem _ (List.getElem_mem j.isLt)⟩
    refine mem_image.mpr ⟨f,mem_univ _,?_⟩
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp [f]

def terminalAt (w δ R lam:ℝ) (e₀:Bool) (n:ℕ):Finset (List ℕ) :=
  (listsAt (testP w δ) n).filter (fun I=>∃ (r b C:ℝ) (e:Bool),
    ActualWalk w δ R lam e₀ I r b C e  ∧ 
      (n=height w ∨ (r  ≤  10*log w  ∧  C  <  lam*log w+2*parameterA w)))

def pathWeight (I:List ℕ) : ℝ := ∏j∈range I.length,1/(pick I j:ℝ)

theorem pathWeight_nonneg (I:List ℕ) : 0  ≤  pathWeight I := by
  unfold pathWeight
  exact prod_nonneg fun _ _=>by positivity

theorem walk_pairwise {P:Finset ℕ} {β c:ℕ→ℝ} {R B g A v:ℝ} {h:ℕ} {e₀:Bool}
    {I:List ℕ} {r b C:ℝ} {e:Bool} (path:Walk P β c R B g A v h e₀ I r b C e) :
    I.Pairwise (fun p q=>q  <  p) := by
  induction path with
  | root=>simp
  | @step I r b C e p path hn ht hp hord hkeep ih=>
    rw [List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb
    have he:=List.mem_singleton.mp hb
    subst b
    exact hord a ha

/-- A descending trace is uniquely recovered from its selected finite set.
Thus no multiplicity is lost when the terminal family is counted. -/
theorem descending_inj {I J:List ℕ} (hI:I.Pairwise (fun p q=>q  <  p))
    (hJ:J.Pairwise (fun p q=>q  <  p)) (hset:I.toFinset=J.toFinset) : I=J := by
  induction I generalizing J with
  | nil =>
    cases J with
    | nil=>rfl
    | cons q J=>
      have hh:q∈(q::J).toFinset:=by simp
      rw [←hset] at hh
      simp at hh
  | cons p I ih=>
    cases J with
    | nil=>
      have hh:p∈(p::I).toFinset:=by simp
      rw [hset] at hh
      simp at hh
    | cons q J=>
      obtain ⟨hpt,hIp⟩:=List.pairwise_cons.mp hI
      obtain ⟨hqt,hJp⟩:=List.pairwise_cons.mp hJ
      have hp:p∈q::J:=by
        apply List.mem_toFinset.mp
        rw [←hset]
        simp
      have hq:q∈p::I:=by
        apply List.mem_toFinset.mp
        rw [hset]
        simp
      have he:p=q:=by
        by_contra hpq
        have hp':p∈J:=(List.mem_cons.mp hp).resolve_left hpq
        have hq':q∈I:=(List.mem_cons.mp hq).resolve_left (Ne.symm hpq)
        exact (lt_asymm (hqt p hp')) (hpt q hq')
      subst q
      have hpn:p∉I.toFinset:=fun hp=>lt_irrefl p (hpt p (List.mem_toFinset.mp hp))
      have hqn:p∉J.toFinset:=fun hp=>lt_irrefl p (hqt p (List.mem_toFinset.mp hp))
      have he: I.toFinset=J.toFinset:=by
        have hh:=congrArg (fun s:Finset ℕ=>s.erase p) hset
        simpa only [List.toFinset_cons,erase_insert hpn,erase_insert hqn] using hh
      rw [ih hIp hJp he]

theorem walk_finset_fields {P:Finset ℕ} {β c:ℕ→ℝ} {R B g A v:ℝ} {h:ℕ} {e₀:Bool}
    {I:List ℕ} {r b C:ℝ} {e:Bool} (path:Walk P β c R B g A v h e₀ I r b C e) :
    I.toFinset ⊆ P  ∧  I.toFinset.card=I.length  ∧  pathWeight I=rawWeight I.toFinset := by
  induction path with
  | root=>simp [pathWeight,rawWeight]
  | @step I r b C e p path hn ht hp hord hkeep ih=>
    obtain ⟨hsub,hcard,hw⟩:=ih
    have hpn:p∉I.toFinset:=fun hh=>lt_irrefl p (hord p (List.mem_toFinset.mp hh))
    have hset:(I++[p]).toFinset=insert p I.toFinset:=by ext x;simp
    have hlen:(I++[p]).length=I.length+1:=by simp
    refine ⟨by rw [hset];exact insert_subset hp hsub,?_,?_⟩
    · rw [hset,card_insert_of_notMem hpn,hcard,hlen]
    · rw [pathWeight,hlen,Finset.prod_range_succ,pick_append_last]
      have he:(∏j∈range I.length,1/(pick (I++[p]) j:ℝ))=pathWeight I:=by
        unfold pathWeight
        apply prod_congr rfl
        intro j hj
        rw [pick_append_left I p j (mem_range.mp hj)]
      rw [he,hw,hset]
      unfold rawWeight
      rw [prod_insert hpn]
      ring

/-- The height-h and first early-trigger terms literally enumerate every
source truncated leaf once. -/
theorem terminalAt_iff {w δ R lam:ℝ} {e₀:Bool} {n:ℕ} {I:List ℕ} :
    I∈terminalAt w δ R lam e₀ n ↔ I.length=n  ∧ 
      ∃ (r b C:ℝ) (e:Bool),ActualWalk w δ R lam e₀ I r b C e  ∧ 
      (n=height w ∨ (r  ≤  10*log w  ∧  C  <  lam*log w+2*parameterA w)) := by
  unfold terminalAt
  rw [mem_filter,mem_listsAt]
  constructor
  · rintro ⟨⟨hlen,_⟩,h⟩
    exact ⟨hlen,h⟩
  · rintro ⟨hlen,r,b,C,e,h,hstop⟩
    have hsub: I.toFinset ⊆ testP w δ:=(walk_finset_fields h).1
    exact ⟨⟨hlen,fun p hp=>hsub (List.mem_toFinset.mpr hp)⟩,r,b,C,e,h,hstop⟩

#print axioms mem_listsAt
#print axioms descending_inj
#print axioms walk_finset_fields
#print axioms terminalAt_iff
end
end DotJac20261227.DayThinTestingLeaves230
