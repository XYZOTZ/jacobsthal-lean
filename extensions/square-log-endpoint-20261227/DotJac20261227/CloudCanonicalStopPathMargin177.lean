import DotJac20261227.CloudStopGridPath177
import DotJac20261227.CloudStopKeys177
import DotJac20261227.CloudCanonicalHighVisitedLoss170
import DotJac20261227.MorningStopCertifiedGroup177

open Finset Real Filter JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.CloudCanonicalStopPathMargin177
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayStopPolicy177
open DotJac20261227.MorningEqualLogBins170 DotJac20261227.DayCutoffs170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayStateSemantics170 DotJac20261227.DayTracePrefix170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayGenuineRoot170
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopCertifiedPath177
open DotJac20261227.MorningStopCertifiedGroup177 DotJac20261227.MorningStopTracking1891
open DotJac20261227.MorningStopBeta177 DotJac20261227.MorningStopSemantic177
open DotJac20261227.OddPrimeProduct177 DotJac20261227.CloudStopGridPath177
open DotJac20261227.CloudStopSwap177 DotJac20261227.CloudStopKeys177
open DotJac20261227.CloudCanonicalHighVisitedLoss170 DotJac20261227.PrimeNearFull177
open DotJac20261227.MorningStopScales177
noncomputable section
open Classical
set_option maxHeartbeats 2000000

/-- The set of other primes in a genuinely ordered finite path is exactly
the erase of the remembered prime from its actual selected prime set. -/
theorem other_eq_erase {path:ℕ→ℕ} {i n:ℕ} (hi:i<n)
    (hd:descending path n) :
    otherPrimes path n i=((range n).image path).erase (path i) := by
  have hinj:Set.InjOn path ↑(range n) := by
    intro j hj k hk he
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact (ne_of_lt (hd j k h (mem_range.mp hk))) he.symm
    · exact (ne_of_lt (hd k j h (mem_range.mp hj))) he
  ext t
  simp only [otherPrimes,mem_image,mem_erase]
  constructor
  · rintro ⟨j,⟨hj,hjn⟩,rfl⟩
    exact ⟨fun he=>hj (hinj hjn (mem_range.mpr hi) he),⟨j,hjn,rfl⟩⟩
  · rintro ⟨hne,j,hjn,rfl⟩
    exact ⟨j,⟨fun h=>hne (congrArg path h),hjn⟩,rfl⟩

/-- On the true stopped visit family, the local arithmetic certificate over
the actual original prime population is exactly a lower bound for the
actual same-bin conforming group. All certificate inputs are generated
by sourceStop and the genuine fixed grid. -/
theorem eventual_actual_path_margin {δ α₁ α₂ α₃ lam:ℝ}
    (hd:0≤δ) (hd1:δ<α₁) (h12:α₁≤α₂) (h23:α₂<α₃) (hδ':δ<1) :
    ∀ᶠ z:ℝ in atTop,∀ (Y:ℕ) (A:ℕ→ℤ),0<Y →
    let w:=log z
    let v:=log w
    let all:=outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
    let l:=tag w δ
    let R:=param (initial Y lam z) (1/w^10) l
    let records:=primeRecord w δ α₃ Y A
    let stop:=sourceStop Y lam z δ α₁ α₂ α₃ A
    let rows:=keep (initial Y lam z) (1/w^10) l
    let H:=visit stop rows true all.card ∅ all true
    ∀ a∈H,∃ (P p:ℕ) (f:Fraction),
      P∈a.1 ∧ (∀ t∈a.1,P≤t) ∧ P≠p ∧
      firstMarked records A a.1 p f ∧ (∀ t∈a.1,agrees A f t) ∧
      let B:=all.filter (fun t=>idx w δ t=idx w δ p)
      let G:=B.filter (agrees A f)
      let S:=a.1.erase p
      let J:=fun t:ℕ=>(Y:ℝ)/((t:ℝ)*((∏ q∈S,q:ℕ):ℝ))
      let rat:=R a.1 ∅ true / betaMinus v P
      2≤rat ∧ rat≤217/100 ∧
      (388/10000:ℝ)*primeBase P*(∑ t∈B,J t) ≤
        (∑ t∈G,((nodePopulation Y P (insert t S) A).card:ℝ))-
        ∑ t∈B,(primeBase P*J t)*(2*E*Real.log (rat-1)/rat) := by
  obtain ⟨P₀,_,hbeta⟩:=eventual_true_stop_ratio
  have hα:0<α₁:=hd.trans_lt hd1
  filter_upwards [tendsto_log_atTop.eventually (actual_record_group (lam:=lam) hd hd1 h12 h23),
    tendsto_log_atTop.eventually (eventual_grid hδ'),
    tendsto_log_atTop.eventually (actual_grid_labels hd hδ'),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (2:ℝ),
    (DotJac20261227.CloudHighScale170.U_tends_atTop δ hd).comp tendsto_log_atTop |>.eventually_ge_atTop P₀,
    ((tendsto_rpow_atTop hα).comp tendsto_log_atTop).eventually_ge_atTop (100:ℝ),
    eventually_gt_atTop (1:ℝ)] with z hGroup hg hlabels hv hw hU hα100 hz
  intro Y A hY
  dsimp only
  let w:=log z
  let v:=log w
  let all:=outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  let l:=tag w δ
  let R:=param (initial Y lam z) (1/w^10) l
  let records:=primeRecord w δ α₃ Y A
  let stop:=sourceStop Y lam z δ α₁ α₂ α₃ A
  let rows:=keep (initial Y lam z) (1/w^10) l
  let H:=visit stop rows true all.card ∅ all true
  have hv0:0<v:=by change 1≤v at hv;linarith
  have hw0:0<w:=by change 2≤w at hw;linarith
  have hz0:0<z:=by linarith
  have hexp:exp w=z:=exp_log hz0
  have hcut:cutoff w δ=CloudSieveScalar170.U w δ:=edge_zero w δ hw0
  have hallEq:all=outer ⌊cutoff w δ⌋₊ ⌊exp w⌋₊:=by rw [hexp]
  have hlabels' (p:ℕ) (hp:p∈all):p.Prime ∧ CloudSieveScalar170.U w δ<(p:ℝ) ∧ 1≤l p ∧
      v*l p≤Real.log (p:ℝ) ∧ Real.log (p:ℝ)≤v*l p+1/w^20 := by
    apply hlabels p
    simpa only [hallEq,hcut] using hp
  have hbin (p:ℕ) (hp:p∈all):binMatches w δ p (idx w δ p):=by
    have hh:=mem_filter.mp hp
    obtain ⟨hpz,hpr⟩:=Nat.mem_primesLE.mp hh.1
    exact idx_matches hpr hg.1 hh.2 (by rw [hexp];exact (Nat.le_floor_iff' hpr.ne_zero).mp hpz)
  have hlogedge (j:ℕ):log (edge w δ j)=lo w δ+(j:ℝ)*step w δ:=by simp [edge]
  have hstep:0≤ step w δ:=by
    have h:1/(2*w^20)≤log (edge w δ (0+1))-log (edge w δ 0):=(hg.2 0 hg.1).2.2.1
    rw [hlogedge,hlogedge] at h
    norm_num at h
    exact (by positivity : 0≤(w^20)⁻¹*(1/2:ℝ)).trans h
  have hends (j:ℕ)(hj:j<count w δ):edge w δ (j+1)≤exp w:=by
    rw [←grid_end hg.1]
    exact edges_mono hstep hj
  have hpop (j:ℕ)(hj:j<count w δ):
      binPopulation w δ j=all.filter (fun q=>idx w δ q=j):=by
    rw [hallEq,bin_population_exact hstep hg.1 hj (hends j hj)]
  have hrows:∀ s Q,rows s Q⊆Q:=fun _ _=>filter_subset .. 
  intro a ha
  change a∈H at ha
  have haAll:a.1⊆all:=(visited_state stop rows hrows true all.card all ha).1
  have hst:= (terminal_halted stop rows all.card ∅ all true ha).2
  change decide (sourceShape Y lam z δ α₁ α₂ a.1 ∧ recordOK records A a.1)=true at hst
  obtain ⟨hsh,p,f,hfirst,hagree⟩:=of_decide_eq_true hst
  obtain ⟨_hEven,hLen,hInj,P,hP,hmin,hPlo,hPhi,hRlo,hRhi⟩:=hsh
  obtain ⟨path,_hFuel,hCard,hDesc,hSel,_hTrace,hStop,hBefore⟩:=
    source_first_stop_trace Y lam z δ α₁ α₂ α₃ A rows hrows all.card all ha
  let n:=path.length
  let pathf:=natPath path
  let seg:=fun j=>binPopulation w δ (idx w δ (pathf j))
  let eligible:=fun j=>w^α₃≤l (pathf j)
  let shape:=fun k=>sourceShape Y lam z δ α₁ α₂ ((range k).image pathf)
  let recs:=buildRecords seg A (fun j f=>eligible j ∧ admissible w (cs w δ) Y f)
  have hrecEq:records ∘ pathf=recs:=by funext j;rfl
  have hSelected:(range n).image pathf=a.1:=(natPath_all path).trans hSel.symm
  have hpImage:p∈(range n).image pathf:=hSelected.symm ▸ hfirst.1
  obtain ⟨i,hiMem,hiEq⟩:=mem_image.mp hpImage
  have hi:i<n:=mem_range.mp hiMem
  have hdes:descending pathf n:=natPath_descending path hDesc le_rfl
  have hFirst:firstRecord recs A pathf i f n:=by
    rw [←hrecEq]
    apply (first_mark_iff records A pathf n i f hdes hi).mp
    rwa [hSelected,hiEq]
  have hFirstStop:firstStop shape recs A pathf n:=by
    rw [←hrecEq]
    exact original_firstStop_natPath Y lam z δ α₁ α₂ α₃ A path hDesc hStop hBefore
  have hMem (j:ℕ)(hj:j<n):pathf j∈a.1:=hSelected ▸ mem_image_of_mem pathf (mem_range.mpr hj)
  have hChosen (j:ℕ)(hj:j<n):pathf j ∈ seg j:=by
    have hq:=hbin _ (haAll (hMem j hj))
    change pathf j∈binPopulation w δ (idx w δ (pathf j))
    rw [hpop _ hq.1]
    exact mem_filter.mpr ⟨haAll (hMem j hj),rfl⟩
  have hPth:(∀ j<n,(pathf j).Prime ∧ P≤pathf j ∧ pathf j∈seg j):=
    fun j hj=>⟨(hlabels' _ (haAll (hMem j hj))).1,hmin _ (hMem j hj),hChosen j hj⟩
  have hOrder:orderedBins seg n:=by
    apply path_bins_ordered hstep hg.1 hends path hDesc
    · rw [←hSel,←hallEq];exact haAll
    · rwa [←hSel]
  have hLast:=natPath_last_min path hDesc (hSel ▸ hP) (by rwa [←hSel])
  have hLast':pathf (n-1)=P:=hLast.2
  have hLen':n≤⌈100*v⌉₊:=by change path.length≤_;rwa [hCard]
  have hpTag:w^α₃≤l p:=by
    have h:sourceAllowed w δ α₃ Y (idx w δ p) f := (buildRecords_sound hfirst.2.1).1
    exact h.1
  have hPne:P≠p:=by
    intro h;rw [h] at hPhi
    have hstrict:=Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1<w) h23
    exact (not_lt_of_ge (hpTag.trans hPhi)) hstrict
  let B:=all.filter (fun t=>idx w δ t=idx w δ p)
  let G:=B.filter (agrees A f)
  let S:=a.1.erase p
  let J:=fun t:ℕ=>(Y:ℝ)/((t:ℝ)*((∏ q∈S,q:ℕ):ℝ))
  let rat:=R a.1 ∅ true / betaMinus v P
  have hOther:otherPrimes pathf n i=S:=by rw [other_eq_erase hi hdes,hSelected,hiEq]
  have hF:insert (pathf i) (otherPrimes pathf n i)=a.1:=by
    rw [hiEq,hOther,insert_erase hfirst.1]
  have hR:parameter (insert (pathf i) (otherPrimes pathf n i)) l w Y (lam*v)=R a.1 ∅ true:=by
    rw [hF];exact (parameter_exact Y z lam a.1 ∅ l true).symm
  have hPlo':w^α₁≤l P:=hPlo
  have hPhi':l P≤w^α₂:=hPhi
  have hRlo':(206/100:ℝ)*l P≤R a.1 ∅ true:=hRlo
  have hRhi':R a.1 ∅ true≤(216/100:ℝ)*l P:=hRhi
  have hlabel (t:ℕ)(ht:t∈seg i):l t=l (pathf i):=by
    change t∈binPopulation w δ (idx w δ (pathf i)) at ht
    rw [hpop _ (hbin _ (haAll (hMem i hi))).1] at ht
    unfold l tag
    rw [(mem_filter.mp ht).2]
  let x:=edge w δ (idx w δ p)
  let b:=edge w δ (idx w δ p+1)
  have hpBin:=hbin p (haAll hfirst.1)
  have hx:0<x:=Real.exp_pos _
  have hb:b≤exp w:=hends _ hpBin.1
  have hBi:seg i=primePopulation b (b-x):=by change binPopulation w δ (idx w δ (pathf i))=_;rw [hiEq];rfl
  have hBx:primePopulation b (b-x)=B:=hpop _ hpBin.1
  have hlx:log x=v*l (pathf i):=by
    rw [hiEq]
    change log (edge w δ (idx w δ p))=log w*(log (edge w δ (idx w δ p))/log w)
    rw [mul_comm,div_mul_cancel₀ _ hv0.ne']
  have hWidth:=hg.2 (idx w δ p) hpBin.1
  obtain ⟨num,den⟩:=f
  have hc:=hGroup P den Y i n num A pathf seg eligible shape l x b hY hx hb hBi hlabel hFirst hFirstStop hPth hOrder
    hLast' hLen'
    (fun t ht=>(hlabels' t (haAll (hF ▸ ht))).2.2.2.1)
    (fun t ht=>(hlabels' t (haAll (hF ▸ ht))).2.2.2.2)
    hPlo' hPhi' (hR.symm ▸ hRlo') (hR.symm ▸ hRhi') (hiEq.symm ▸ hpTag) hlx
    hWidth.2.2.1 hWidth.2.2.2
  dsimp only at hc
  have hRat:=hbeta P v (l P) (R a.1 ∅ true)
    (hU.trans (hlabels' P (haAll hP)).2.1.le) (hlabels' P (haAll hP)).1 hv
    (hα100.trans hPlo') (hlabels' P (haAll hP)).2.2.2.1
    (by nlinarith only [(hlabels' P (haAll hP)).2.2.2.2,
      (show 1/w^20≤(1:ℝ) by apply (div_le_one (pow_pos hw0 _)).mpr; exact one_le_pow₀ (by linarith : 1≤w))])
    hRlo' hRhi'
  let test:=fun t=>firstRecord recs A (replace pathf i t) i (num,den) n ∧
        firstStop shape recs A (replace pathf i t) n
  have hFiber:G=B.filter (fun t=>test t ∧ orderedSelection seg (replace pathf i t) n):=by
    have hBseg:seg i=B:=hBi.trans hBx
    have hh:=firstStop_fiber B hFirst hFirstStop
    change G = _ at hh
    rw [hh]
    ext t
    simp only [mem_filter,test]
    constructor
    · rintro ⟨ht,hfst,hst⟩
      exact ⟨ht,⟨hfst,hst⟩,ordered_replace hOrder hChosen (hBseg.symm ▸ ht)⟩
    · rintro ⟨ht,⟨hfst,hst⟩,_⟩
      exact ⟨ht,hfst,hst⟩
  have hreplace (t:ℕ):(range n).image (replace pathf i t)=insert t S:=by
    rw [selected_after_replace pathf t hi,hOther]
  have hinotlast:n-1≠i:=by
    intro h;apply hPne
    rw [←hLast',h,hiEq]
  have hreplaceLast (t:ℕ):replace pathf i t (n-1)=P:=by simp [replace,hinotlast,hLast']
  have hstable (t:ℕ)(ht:t∈B):
      parameter ((range n).image (replace pathf i t)) l w Y (lam*v)=R a.1 ∅ true:=by
    have hti:idx w δ t=idx w δ p:=(mem_filter.mp ht).2
    have hm:=swap_shape haAll hfirst.1 (mem_filter.mp ht).1 hti hstep hbin hInj
    rw [hreplace,←swap_image_eq hfirst.1]
    rw [←parameter_exact Y z lam _ ∅ l true]
    exact mapped_param hm true true
  have hweights:(∑ t∈B,(primeBase P*J t)*
      (2*E*log (parameter ((range n).image (replace pathf i t)) l w Y (lam*v)/
        betaMinus v (replace pathf i t (n-1))-1)/
        (parameter ((range n).image (replace pathf i t)) l w Y (lam*v)/
        betaMinus v (replace pathf i t (n-1)))))=
      ∑ t∈B,(primeBase P*J t)*(2*E*log (rat-1)/rat):=by
    apply sum_congr rfl
    intro t ht
    rw [hstable t ht,hreplaceLast]
  have hcert:=hc.2
  change (388/10000:ℝ)*primeBase P*(∑ t∈primePopulation b (b-x),
      (Y:ℝ)/((t:ℝ)*((∏ q∈otherPrimes pathf n i,q:ℕ):ℝ))) ≤ _ at hcert
  rw [hBx,hOther] at hcert
  change (388/10000:ℝ)*primeBase P*(∑ t∈B,J t) ≤
    (∑ t∈B.filter (fun t=>test t ∧ orderedSelection seg (replace pathf i t) n),
      ((nodePopulation Y (replace pathf i t (n-1)) ((range n).image (replace pathf i t)) A).card:ℝ))-
    ∑ t∈B,(primeBase P*J t)*
      (2*E*log (parameter ((range n).image (replace pathf i t)) l w Y (lam*v)/
        betaMinus v (replace pathf i t (n-1))-1)/
        (parameter ((range n).image (replace pathf i t)) l w Y (lam*v)/
        betaMinus v (replace pathf i t (n-1)))) at hcert
  rw [←hFiber,hweights] at hcert
  simp_rw [hreplaceLast,hreplace] at hcert
  exact ⟨P,p,(num,den),hP,hmin,hPne,hfirst,hagree,hRat.1,hRat.2,hcert⟩

#print axioms other_eq_erase
#print axioms eventual_actual_path_margin
end
end DotJac20261227.CloudCanonicalStopPathMargin177
