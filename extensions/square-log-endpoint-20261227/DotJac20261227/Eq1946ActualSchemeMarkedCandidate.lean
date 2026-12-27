import DotJac20261227.Eq1946ActualSchemeMarkedTransport
import DotJac20261227.CloudRecordExceptions177

/-! A literal violated marked visit carrying an admissible aligned candidate
cannot contain a clean shape prefix. The shape is produced by the true
negative noShapeMark predicate, not supplied as an additional assumption. -/
namespace DotJac20261227.Eq1946ActualSchemeMarkedCandidate
open Finset Real
open scoped BigOperators Classical
open DotJac20261227.Eq1946ActualSchemeMarkedTransport
open DotJac20261227.DayCanonicalFinalCore177 DotJac20261227.DayCanonicalOuterMiss1916
open DotJac20261227.DayCanonicalOuterMass1911 DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DayStopPolicy177 DotJac20261227.DaySourceGrid170 DotJac20261227.MorningEqualLogBins170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayGenuineRoot170 DotJac20261227.DayFirstStop170 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayVisitTrace170 DotJac20261227.DayWindowTrace170 DotJac20261227.DayTracePrefix170
open DotJac20261227.DayStateSemantics170 DotJac20261227.CloudRecordExceptions177
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopScales177
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual reached marked states have a genuine legal geometric prefix.
All parity, length, minimum-prime, separation and param fields follow
from the visited tree and the original marked predicate itself. -/
theorem marked_shape_prefix {d lam δ α₁ α₂ α₃ z : ℝ} {A : ℕ→ℕ} {t : State}
    (hw : 1<log z) (ht : t∈markedBad d lam δ α₁ α₂ α₃ z A) :
    let w:=log z
    let Y:=Yd d z
    let all:=outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
    let rows:=keep (initial Y lam z) (1/w^10) (tag w δ)
    let stop:=genuineStop d lam δ α₁ α₂ α₃ z A
    ∃ path : List ℕ, follows stop rows (∅,all,true) path t ∧
      path.toFinset=t.1 ∧ ∃ k≤path.length,sourceShape Y lam z δ α₁ α₂ (path.take k).toFinset := by
  dsimp only
  let w:=log z
  let Y:=Yd d z
  let all:=outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  let rows:=keep (initial Y lam z) (1/w^10) (tag w δ)
  let stop:=genuineStop d lam δ α₁ α₂ α₃ z A
  have hw0:=zero_lt_one.trans hw
  obtain ⟨hvisit,hsize,hdist,_⟩:=mem_filter.mp (marked_subset_short d lam δ α₁ α₂ α₃ z A ht)
  have hnot := (mem_filter.mp ht).2.2.2
  unfold noShapeMark at hnot
  dsimp only at hnot
  push Not at hnot
  obtain ⟨path,hTrace,j,hmark⟩:=hnot
  have hTrace' : follows stop rows (∅,all,true) path t := hTrace
  let k:=j.val+1
  have hk:k≤path.length:=j.isLt
  let q:=afterPath (∅,all,true) (path.take k)
  let S:=(path.take k).toFinset
  let P:=pathChoice path j
  have hS : q.1=S := prefix_selection stop rows all t path hTrace' k
  have hrows:∀s Q,rows s Q⊆Q:=fun _ _=>filter_subset .. 
  have hsel:t.1=path.toFinset:=by simpa using follows_selection stop rows (∅,all,true) t path hTrace'
  have hsub:S⊆t.1:=by
    rw [hsel]
    intro p hp
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hp))
  have hcard:path.length=t.1.card:=root_trace_card stop rows hrows all t path hTrace'
  have hFuel:path.length≤all.card:=by
    obtain ⟨path',hFuel',htr',_⟩:=(visit_iff_trace stop rows false all.card ∅ all true t).mp hvisit
    rw [hcard,←root_trace_card stop rows hrows all t path' htr']
    exact hFuel'
  have hq:q∈visit stop rows false all.card ∅ all true:=by
    rcases lt_or_eq_of_le hk with hlt|he
    · exact proper_prefix_internal stop rows all.card all t path hTrace' hFuel k hlt
    · have heq:q=t:=by
        dsimp only [q]
        rw [he,List.take_length]
        exact (follows_end stop rows (∅,all,true) t path hTrace').symm
      rwa [heq]
  have hqParity:q.2.2=true:=hmark.1
  have hqEven : q.1.card%2=0 := by
    have h := (visited_state stop rows hrows false all.card all hq).2.2
    rw [hqParity] at h
    exact of_decide_eq_true h.symm
  have hDesc:=follows_descending stop rows hrows (∅,all,true) t path hTrace'
  have hGet:P=path[j.val]:=rfl
  have hPlen:j.val<(path.take k).length:=by
    rw [List.length_take,min_eq_left hk];exact Nat.lt_succ_self _
  have hP:P∈S:=by
    apply List.mem_toFinset.mpr
    apply List.mem_iff_getElem.mpr
    exact ⟨j.val,hPlen,by simpa only [List.getElem_take] using hGet.symm⟩
  have hmin : ∀p∈S,P≤p := by
    intro p hp
    obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
    have hi':i≤j.val:=by rwa [List.length_take,min_eq_left hk,Nat.lt_succ_iff] at hi
    have hil:i<path.length:=hi'.trans_lt j.isLt
    have he':path[i]=p:=by simpa only [List.getElem_take] using he
    rcases lt_or_eq_of_le hi' with hlt|heq
    · rw [hGet,←he']
      exact (pairwise_index hDesc hlt j.isLt).le
    · subst i
      exact le_of_eq (hGet.trans he')
  have hlo:w^α₁≤tag w δ P:=hmark.2.1
  have hhi:tag w δ P≤w^α₂:=hmark.2.2.1
  have hpositive:0<tag w δ P:=(rpow_pos_of_pos hw0 _).trans_le hlo
  have hlow:(206/100:ℝ)*tag w δ P≤param (initial Y lam z) (1/w^10) (tag w δ) q.1 q.2.1 q.2.2 :=
    (le_div_iff₀ hpositive).mp hmark.2.2.2.1
  have hhigh:param (initial Y lam z) (1/w^10) (tag w δ) q.1 q.2.1 q.2.2≤(216/100:ℝ)*tag w δ P :=
    (div_le_iff₀ hpositive).mp hmark.2.2.2.2
  refine ⟨path,hTrace',hsel.symm,k,hk,?_⟩
  change S.card%2=0 ∧ S.card≤⌈100*log w⌉₊ ∧ Set.InjOn (idx w δ) ↑S ∧ _
  refine ⟨hS ▸ hqEven,(card_le_card hsub).trans hsize,hdist.mono hsub,P,hP,hmin,hlo,hhi,?_,?_⟩
  · change (206/100:ℝ)*tag w δ P≤param (initial Y lam z) (1/w^10) (tag w δ) S ∅ true
    simpa only [param,hS] using hlow
  · change param (initial Y lam z) (1/w^10) (tag w δ) S ∅ true≤(216/100:ℝ)*tag w δ P
    simpa only [param,hS] using hhigh

/-- The actual missed-record or earlier-wrong-record dichotomy on every
markedBad state with the original aligned candidate. The hypotheses on
scalar grid width and Cs are simple genuine scale conditions. -/
theorem marked_candidate_exception {d lam δ α₁ α₂ α₃ z : ℝ} {A : ℕ→ℕ} {t : State}
    (hw : 1<log z) (hz : 1<z)
    (hgrid:0<count (log z) δ) (hstep : 0 ≤ DotJac20261227.MorningEqualLogBins170.step (log z) δ) (h23:α₂<α₃)
    (hsmall:cs (log z) δ<(log z)^α₁)
    (ht : t∈markedBad d lam δ α₁ α₂ α₃ z A) (f:Fraction)
    (hCandidate:∀p∈t.1,cs (log z) δ<tag (log z) δ p → agrees (fun p=>(A p:ℤ)) f p) :
    (∀p∈t.1,primeRecord (log z) δ α₃ (Yd d z) (fun p=>(A p:ℤ)) p≠some f) ∨
    (∃p∈t.1,∃g:Fraction,g≠f ∧
      primeRecord (log z) δ α₃ (Yd d z) (fun p=>(A p:ℤ)) p=some g ∧
      agrees (fun p=>(A p:ℤ)) f p ∧ agrees (fun p=>(A p:ℤ)) g p) := by
  let w:=log z
  let Y:=Yd d z
  let all:=outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  let rows:=keep (initial Y lam z) (1/w^10) (tag w δ)
  let stop:=genuineStop d lam δ α₁ α₂ α₃ z A
  have hrows:∀s Q,rows s Q⊆Q:=fun _ _=>filter_subset ..
  have hvisit : t∈visit stop rows false all.card ∅ all true := (mem_filter.mp (marked_subset_short d lam δ α₁ α₂ α₃ z A ht)).1
  obtain ⟨path,htrace,hsel,k,hk,hshape⟩:=marked_shape_prefix hw ht
  have hbin:∀q∈all,binMatches w δ q (idx w δ q):=by
    intro q hq
    obtain ⟨hup,hlo⟩:=mem_filter.mp hq
    have hpr: q.Prime:=(Nat.mem_primesLE.mp hup).2
    have hu:(q:ℝ)≤z:=(Nat.le_floor_iff' hpr.ne_zero).mp (Nat.mem_primesLE.mp hup).1
    exact idx_matches hpr hgrid hlo (by rw [exp_log (zero_lt_one.trans hz)];exact hu)
  have hcand : ∀ p∈path.toFinset,cs w δ<tag w δ p → agrees (fun p=>(A p:ℤ)) f p := by
    rw [hsel]
    exact hCandidate
  have hh := internal_candidate_exception Y lam z δ α₁ α₂ α₃ (fun p=>(A p:ℤ)) rows hrows all.card all hvisit hw hstep h23 hbin hsmall path htrace k hk f hshape hcand
  simpa only [hsel] using hh

end
end DotJac20261227.Eq1946ActualSchemeMarkedCandidate
