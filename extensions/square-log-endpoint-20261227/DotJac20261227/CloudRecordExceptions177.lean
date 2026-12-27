import DotJac20261227.CloudCleanStop177
import DotJac20261227.CloudStopGridPath177

open Finset Real
open scoped BigOperators
namespace DotJac20261227.CloudRecordExceptions177
open DotJac20261227.CloudCleanStop177 DotJac20261227.DaySourceGrid170
open DotJac20261227.DayStopPolicy177 DotJac20261227.MorningEqualLogBins170
open DotJac20261227.CloudStopSwap177 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayStateSemantics170
open DotJac20261227.DayVisitTrace170 DotJac20261227.DayWindowTrace170
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopCertifiedPath177
open DotJac20261227.MorningStopScales177
noncomputable section
open Classical
set_option maxHeartbeats 1500000

/-- True labels respect weak prime order even when the two chosen primes
are in the same cell. -/
theorem tag_mono_on {w δ:ℝ} {all:Finset ℕ}
    (hw:1<w) (hstep:0≤ step w δ)
    (hbin:∀ q∈all,binMatches w δ q (idx w δ q))
    {p q:ℕ} (hp:p∈all) (hq:q∈all) (hpq:p≤q) :
    tag w δ p≤tag w δ q := by
  have hi:idx w δ p≤ idx w δ q:=by
    by_contra! h
    exact (not_lt_of_ge hpq) (bin_lt_of_index hstep (hbin q hq) (hbin p hp) h)
  unfold tag
  exact div_le_div_of_nonneg_right
    (log_le_log (exp_pos _) (edges_mono hstep hi)) (log_pos hw).le

/-- Every actual stored record is from a large cell: this follows from
the literal sourceAllowed predicate rather than an extra memory flag. -/
theorem stored_large {w δ α:ℝ} {Y:ℕ} {A:ℕ→ℤ} {p:ℕ} {f:Fraction}
    (h:primeRecord w δ α Y A p=some f) : w^α≤tag w δ p := by
  have hh:sourceAllowed w δ α Y (idx w δ p) f:=(buildRecords_sound h).1
  exact hh.1

/-- At the actual source shape prefix of a strictly descending path, all
large cells have already occurred. Moreover, every selected prime of
that prefix has exponent at least w^α₁. This is the deterministic
geometry needed for the final (177.4) candidate argument. -/
theorem prefix_tags {w δ α₁ α₂ α₃:ℝ} {all:Finset ℕ}
    (hw:1<w) (hstep:0≤ step w δ)
    (hbin:∀ q∈all,binMatches w δ q (idx w δ q))
    (h23:α₂<α₃) (path:List ℕ) (hDesc:path.Pairwise (fun p q=>q<p))
    (hAll:path.toFinset⊆all) (k:ℕ) (hk:k≤path.length)
    {P:ℕ} (hP:P∈(path.take k).toFinset)
    (hMin:∀ p∈(path.take k).toFinset,P≤p)
    (hLo:w^α₁≤tag w δ P) (hHi:tag w δ P≤w^α₂) :
    (∀ p∈(path.take k).toFinset,w^α₁≤tag w δ p) ∧
    (∀ p∈path.toFinset,w^α₃≤tag w δ p → p∈(path.take k).toFinset) := by
  have hsub:(path.take k).toFinset⊆path.toFinset:=by
    intro p hp
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hp))
  refine ⟨fun p hp=>hLo.trans (tag_mono_on hw hstep hbin (hAll (hsub hP)) (hAll (hsub hp)) (hMin p hp)),?_⟩
  intro p hp hlarge
  obtain ⟨j,hj,hGet⟩:=List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
  by_cases hjk:j<k
  · have hj':j<(path.take k).length:=by simpa [List.length_take,hk] using hjk
    exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨j,hj',by simpa only [List.getElem_take] using hGet⟩)
  · obtain ⟨i,hi,hGetP⟩:=List.mem_iff_getElem.mp (List.mem_toFinset.mp hP)
    have hik:i<k:=by simpa [List.length_take,hk] using hi
    have hij:i<j:=hik.trans_le (Nat.le_of_not_gt hjk)
    have hd:=pairwise_index hDesc hij hj
    have hPget:path[i]=P:=by simpa only [List.getElem_take] using hGetP
    rw [hPget,hGet] at hd
    have htag:=tag_mono_on hw hstep hbin (hAll hp) (hAll (hsub hP)) hd.le
    exact ((not_lt_of_ge (hlarge.trans (htag.trans hHi))) (rpow_lt_rpow_of_exponent_lt hw h23)).elim

/-- The two candidate-based exceptional cases of §177.4 are exhaustive
for a genuine nonterminal path once the candidate (1948) and the
geometric (1915) prefix exist. Otherwise the actual source rule stops
on that prefix, contradicting the true first-stop traversal. -/
theorem internal_candidate_exception (Y:ℕ) (lam z δ α₁ α₂ α₃:ℝ) (A:ℕ→ℤ)
    (rows:Rows) (hrows:∀ s Q,rows s Q⊆Q) (fuel:ℕ) (all:Finset ℕ) {a:State}
    (ha:a∈visit (sourceStop Y lam z δ α₁ α₂ α₃ A) rows false fuel ∅ all true)
    (hw:1<log z) (hstep:0≤ step (log z) δ) (h23:α₂<α₃)
    (hbin:∀ q∈all,binMatches (log z) δ q (idx (log z) δ q))
    (hsmall:cs (log z) δ<(log z)^α₁)
    (path:List ℕ) (hTrace:follows (sourceStop Y lam z δ α₁ α₂ α₃ A) rows (∅,all,true) path a)
    (k:ℕ) (hk:k≤path.length) (f:Fraction)
    (hshape:sourceShape Y lam z δ α₁ α₂ (path.take k).toFinset)
    (hCandidate:∀ p∈path.toFinset,cs (log z) δ<tag (log z) δ p → agrees A f p) :
    (∀ p∈path.toFinset,primeRecord (log z) δ α₃ Y A p≠some f) ∨
    (∃ p∈path.toFinset,∃ g:Fraction,g≠f ∧
      primeRecord (log z) δ α₃ Y A p=some g ∧ agrees A f p ∧ agrees A g p) := by
  let w:=log z
  let stop:=sourceStop Y lam z δ α₁ α₂ α₃ A
  let S:=(path.take k).toFinset
  let records:=primeRecord w δ α₃ Y A
  have hSel:a.1=path.toFinset:=by simpa using follows_selection stop rows (∅,all,true) a path hTrace
  have hAll:path.toFinset⊆all:=hSel ▸ (visited_state stop rows hrows false fuel all ha).1
  have hDesc:=follows_descending stop rows hrows (∅,all,true) a path hTrace
  have hshape' := hshape
  obtain ⟨_,_,_,P,hP,hMin,hLo,hHi,_,_⟩:=hshape'
  have hTags:=prefix_tags hw hstep hbin h23 path hDesc hAll k hk hP hMin hLo hHi
  have hSub:S⊆path.toFinset:=by
    intro p hp
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hp))
  have hGood (p:ℕ)(hp:p∈S):agrees A f p:=
    hCandidate p (hSub hp) (hsmall.trans_le (hTags.1 p hp))
  by_cases hSome:∃ p∈path.toFinset,records p=some f
  · right
    by_contra! hWrong
    obtain ⟨p,hp,hrec⟩:=hSome
    have hLarge:w^α₃≤tag w δ p:=stored_large hrec
    have hpS:p∈S:=hTags.2 p hp hLarge
    have hClean (q:ℕ)(hq:q∈S)(g:Fraction)(hgr:records q=some g)(hga:agrees A g q):g=f:=by
      by_contra hne
      exact hWrong q (hSub hq) g hne hgr (hGood q hq) hga
    exact internal_trace_no_clean_prefix Y lam z δ α₁ α₂ α₃ A rows hrows fuel all ha path hTrace
      k hk f hshape hGood ⟨p,hpS,hrec⟩ hClean
  · left
    intro p hp hrec
    exact hSome ⟨p,hp,hrec⟩

#print axioms tag_mono_on
#print axioms stored_large
#print axioms prefix_tags
#print axioms internal_candidate_exception
end
end DotJac20261227.CloudRecordExceptions177
