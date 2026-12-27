import DotJac20261227.CloudStopFollow177
import DotJac20261227.DayWindowTrace170
import DotJac20261227.DayTracePrefix170

open Finset Real
open scoped BigOperators
namespace DotJac20261227.CloudStopGridPath177
open DotJac20261227.DaySourceGrid170 DotJac20261227.MorningEqualLogBins170
open DotJac20261227.DayStopPolicy177 DotJac20261227.DayCutoffs170
open DotJac20261227.MorningStopGroup177 DotJac20261227.MorningStopTrace177
open DotJac20261227.MorningStopCertifiedPath177 DotJac20261227.CloudStopSwap177
open DotJac20261227.DayWindowTrace170
noncomputable section
open Classical

/-- Every actual cell population is exactly the true outer-prime set
filtered by its unique numbered cell, including both integer endpoints. -/
theorem bin_population_exact {w δ:ℝ} {i:ℕ} (hstep:0 ≤ step w δ)
    (hn:0<count w δ) (hi:i<count w δ)
    (hend:edge w δ (i+1) ≤ Real.exp w) :
    binPopulation w δ i=(outer ⌊cutoff w δ⌋₊ ⌊Real.exp w⌋₊).filter (fun q=>idx w δ q=i) := by
  ext q
  have hb:0<edge w δ (i+1):=Real.exp_pos _
  unfold binPopulation
  rw [mem_primePopulation_iff hb.le]
  simp only [mem_filter]
  constructor
  · rintro ⟨hq,hL,hU⟩
    have hL':edge w δ i<(q:ℝ):=by linarith only [hL]
    have hcut:cutoff w δ ≤ edge w δ i:=edges_mono hstep (Nat.zero_le i)
    have hlo:⌊cutoff w δ⌋₊<q:=by
      by_contra! h
      exact (not_lt_of_ge ((Nat.le_floor_iff' hq.ne_zero).mp h)) (hcut.trans_lt hL')
    have hhi:q ≤ ⌊Real.exp w⌋₊:=(Nat.le_floor_iff' hq.ne_zero).mpr (hU.trans hend)
    exact ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hhi,hq⟩,hlo⟩,
      idx_of_matches hstep ⟨hi,hL',hU⟩⟩
  · rintro ⟨hout,hidx⟩
    obtain ⟨hup,hpr⟩:=Nat.mem_primesLE.mp (mem_filter.mp hout).1
    have hbin:=idx_matches hpr hn (mem_filter.mp hout).2 ((Nat.le_floor_iff' hpr.ne_zero).mp hup)
    rw [hidx] at hbin
    exact ⟨hpr,by linarith only [hbin.2.1],hbin.2.2⟩

/-- Total natural-index version of the original descending trace. All
actual indices are mapped to their true prime; outside the finite path
the arbitrary zero is never selected. -/
def natPath (path:List ℕ) (j:ℕ) : ℕ :=
  if h:j<path.length then path[j] else 0

theorem natPath_get (path:List ℕ) {j:ℕ} (hj:j<path.length) :
    natPath path j=path[j] := by simp [natPath,hj]

theorem natPath_prefix (path:List ℕ) {k:ℕ} (hk:k ≤ path.length) :
    (range k).image (natPath path)=(path.take k).toFinset := by
  ext q
  have hlen:(path.take k).length=k:=by simp [List.length_take,hk]
  constructor
  · intro hq
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hq
    have hjk:j<k:=mem_range.mp hj
    have hjL:j<path.length:=hjk.trans_le hk
    have hjT:j<(path.take k).length:=by rwa [hlen]
    rw [natPath_get path hjL]
    apply List.mem_toFinset.mpr
    simpa only [List.getElem_take] using (List.getElem_mem hjT)
  · intro hq
    obtain ⟨j,hj,hv⟩:=List.mem_iff_getElem.mp (List.mem_toFinset.mp hq)
    have hjk:j<k:=by rwa [hlen] at hj
    have hjL:j<path.length:=hjk.trans_le hk
    refine mem_image.mpr ⟨j,mem_range.mpr hjk,?_⟩
    rw [natPath_get path hjL]
    simpa only [List.getElem_take] using hv

theorem natPath_all (path:List ℕ) :
    (range path.length).image (natPath path)=path.toFinset := by
  rw [natPath_prefix path le_rfl,List.take_length]

theorem natPath_descending (path:List ℕ) (h:path.Pairwise (fun p q=>q<p)) {k:ℕ}
    (hk:k ≤ path.length) : descending (natPath path) k := by
  intro i j hij hj
  rw [natPath_get path (hj.trans_le hk),natPath_get path ((hij.trans hj).trans_le hk)]
  exact pairwise_index h hij (hj.trans_le hk)

/-- Transfer the actual source terminal and every earlier failed prefix
into the literal firstStop used by the certified (1965) group theorem. -/
theorem original_firstStop_natPath (Y:ℕ) (lam z δ α₁ α₂ α₃:ℝ) (A:ℕ→ℤ)
    (path:List ℕ) (hdesc:path.Pairwise (fun p q=>q<p))
    (hend:sourceStop Y lam z δ α₁ α₂ α₃ A path.toFinset ∅=true)
    (hbefore:∀ k<path.length,sourceStop Y lam z δ α₁ α₂ α₃ A (path.take k).toFinset ∅=false) :
    let f:=natPath path
    let sh:=fun k=>sourceShape Y lam z δ α₁ α₂ ((range k).image f)
    let records:=primeRecord (log z) δ α₃ Y A ∘ f
    firstStop sh records A f path.length := by
  dsimp only
  constructor
  · apply (stop_at_prefix Y lam z δ α₁ α₂ α₃ A (natPath path) path.length ∅
      (natPath_descending path hdesc le_rfl)).mp
    rwa [natPath_all]
  · intro k hk hstop
    have hh:sourceStop Y lam z δ α₁ α₂ α₃ A ((range k).image (natPath path)) ∅=true :=
      (stop_at_prefix Y lam z δ α₁ α₂ α₃ A (natPath path) k ∅
        (natPath_descending path hdesc hk.le)).mpr hstop
    rw [natPath_prefix path hk.le,hbefore k hk] at hh
    contradiction

/-- The numbered cells in a true stopped path are genuinely ordered and
separated, so replacements inside one cell cannot move the path position. -/
theorem path_bins_ordered {w δ:ℝ} (hstep:0 ≤ step w δ) (hn:0<count w δ)
    (hends:∀ i<count w δ,edge w δ (i+1) ≤ Real.exp w)
    (path:List ℕ) (hdesc:path.Pairwise (fun p q=>q<p))
    (hsub:path.toFinset⊆outer ⌊cutoff w δ⌋₊ ⌊Real.exp w⌋₊)
    (hinj:Set.InjOn (idx w δ) ↑path.toFinset) :
    orderedBins (fun j=>binPopulation w δ (idx w δ (natPath path j))) path.length := by
  have hbin (q:ℕ) (hq:q∈outer ⌊cutoff w δ⌋₊ ⌊Real.exp w⌋₊) :
      binMatches w δ q (idx w δ q) := by
    obtain ⟨hL,hU⟩:=mem_filter.mp hq
    obtain ⟨hup,hpr⟩:=Nat.mem_primesLE.mp hL
    exact idx_matches hpr hn hU ((Nat.le_floor_iff' hpr.ne_zero).mp hup)
  intro j k hjk hk p hp q hq
  have hj:j<path.length:=hjk.trans hk
  have hmem (i:ℕ) (hi:i<path.length) : natPath path i∈path.toFinset:=by
    rw [natPath_get path hi]
    exact List.mem_toFinset.mpr (List.getElem_mem hi)
  have hjbin:=hbin _ (hsub (hmem j hj))
  have hkbin:=hbin _ (hsub (hmem k hk))
  have hdescJK:=natPath_descending path hdesc le_rfl j k hjk hk
  have hnidx:idx w δ (natPath path k) ≠ idx w δ (natPath path j):=
    fun h=>(ne_of_lt hdescJK) (hinj (hmem k hk) (hmem j hj) h)
  have hidx:= (bin_index_order hstep hkbin hjbin hnidx).mp hdescJK
  change p∈binPopulation w δ (idx w δ (natPath path j)) at hp
  change q∈binPopulation w δ (idx w δ (natPath path k)) at hq
  rw [bin_population_exact hstep hn hjbin.1 (hends _ hjbin.1)] at hp
  rw [bin_population_exact hstep hn hkbin.1 (hends _ hkbin.1)] at hq
  obtain ⟨hpAll,hpIdx⟩:=mem_filter.mp hp
  obtain ⟨hqAll,hqIdx⟩:=mem_filter.mp hq
  exact bin_lt_of_index hstep (hbin _ hqAll) (hbin _ hpAll) (by rwa [hqIdx,hpIdx])

/-- The last selected prime really is the unique least prime, rather
than a separately supplied endpoint of the stopping group. -/
theorem natPath_last_min (path:List ℕ) (hdesc:path.Pairwise (fun p q=>q<p))
    {P:ℕ} (hP:P∈path.toFinset) (hmin:∀ p∈path.toFinset,P ≤ p) :
    0<path.length ∧ natPath path (path.length-1)=P := by
  obtain ⟨j,hj,hget⟩:=List.mem_iff_getElem.mp (List.mem_toFinset.mp hP)
  have hlen:0<path.length:=by omega
  have hlast:path.length-1<path.length:=by omega
  have hjlast:j=path.length-1:=by
    by_contra h
    have hlt:j<path.length-1:=by omega
    have hd:=pairwise_index hdesc hlt hlast
    rw [hget] at hd
    exact (not_lt_of_ge (hmin _ (List.mem_toFinset.mpr (List.getElem_mem hlast)))) hd
  refine ⟨hlen,?_⟩
  rw [←hjlast,natPath_get path hj,hget]

#print axioms bin_population_exact
#print axioms natPath
#print axioms natPath_get
#print axioms natPath_prefix
#print axioms natPath_all
#print axioms natPath_descending
#print axioms original_firstStop_natPath
#print axioms path_bins_ordered
#print axioms natPath_last_min

end
end DotJac20261227.CloudStopGridPath177
