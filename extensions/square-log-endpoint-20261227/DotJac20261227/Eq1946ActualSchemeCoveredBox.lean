import DotJac20261227.Eq1946ActualSchemePairExact
import DotJac20261227.Eq1946ActualSchemeRecordRate

/-! Apply the already verified record-exception law to exactly the large
coordinates of a genuine marked denominator's full label box. All other
coordinates are marginalized with exact reciprocal weights. -/
namespace DotJac20261227.Eq1946ActualSchemeCoveredBox
open Finset Filter Real
open scoped BigOperators Classical Topology
open DotJac20261227.Eq1946ActualSchemePairExact DotJac20261227.Eq1946ActualSchemeRecordRate
open DotJac20261227.Eq1946ActualSchemeRecordProjection DotJac20261227.Eq1946ActualSchemeMarkedCandidate
open DotJac20261227.Eq1946ActualSchemeMarkedTransport DotJac20261227.Eq1946ActualSchemeBoxTransport
open DotJac20261227.Eq1949CofactorProducts DotJac20261227.Eq1916OriginalLabels
open DotJac20261227.Eq1908OriginalGrid DotJac20261227.Eq1908SelectedCells
open DotJac20261227.DayCanonicalFinalCore177 DotJac20261227.DayCanonicalActualDesignated1913
open DotJac20261227.DayCanonicalOuterMass1911 DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayStopPolicy177
open DotJac20261227.CloudStopGridPath177 DotJac20261227.CloudBigRecordCell177
open DotJac20261227.CloudRecordExceptions177 DotJac20261227.CloudRecordProbability177
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopScales177
open DotJac20261227.MorningStopCertifiedPath177
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayProductTraceMass170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayFirstStop170 DotJac20261227.DayStateSemantics170
open DotJac20261227.MorningEqualLogBins170 DotJac20261227.DayScheduledOuter170 DotJac20261227.DayGenuineRoot170
noncomputable section
set_option maxHeartbeats 6000000

def largeIndices {w δ:ℝ} {n:ℕ} (u:Word w (w^δ) n) (α:ℝ):Finset (Fin n) :=
  univ.filter (fun i=>w^α≤repr u i)

theorem numbered_cell {w δ:ℝ} (hw:1<w) {n:ℕ} (u:Word w (w^δ) n) (i:Fin n):
    designatedBin u i=binPopulation w δ (u i).val := by
  rw [record_cell_eq_harmonic hw]
  unfold designatedBin Eq1916OriginalLabels.repr labelAt
  rw [←DotJac20261227.Eq1908GridAlignment.representative_eq hw,
    ←DotJac20261227.Eq1908GridAlignment.representative_eq hw]
  rfl

theorem tuple_numbered {w δ:ℝ} (hw:1<w)
    (hgrid:0<MorningEqualLogBins170.count w δ ∧ ∀i<MorningEqualLogBins170.count w δ,
      0<MorningEqualLogBins170.edge w δ i ∧ MorningEqualLogBins170.edge w δ (i+1)≤exp w ∧
      1/(2*w^20)≤log (MorningEqualLogBins170.edge w δ (i+1))-log (MorningEqualLogBins170.edge w δ i) ∧
      log (MorningEqualLogBins170.edge w δ (i+1))-log (MorningEqualLogBins170.edge w δ i)≤1/w^20)
    (hstep:0≤MorningEqualLogBins170.step w δ)
    {n:ℕ} (u:Word w (w^δ) n) {f:Fin n→ℕ} (hf:f∈cofactorTuples u) (i:Fin n) :
    idx w δ (f i)=(u i).val ∧ tag w δ (f i)=repr u i := by
  have hi : (u i).val<MorningEqualLogBins170.count w δ := by
    rw [←DotJac20261227.Eq1908GridAlignment.count_eq (zero_lt_one.trans hw)]
    exact (u i).isLt
  have hf' : f i∈designatedBin u i:=Fintype.mem_piFinset.mp hf i
  rw [numbered_cell hw u i,bin_population_exact hstep hgrid.1 hi (hgrid.2 _ hi).2.1] at hf'
  have he:idx w δ (f i)=(u i).val:=(mem_filter.mp hf').2
  refine ⟨he,?_⟩
  unfold tag
  rw [he]
  exact (DotJac20261227.Eq1908GridAlignment.representative_eq hw _).symm

/-- A true pair witnessed by a marked state identifies the entire
selected prime set of any representing full tuple. -/
theorem marked_tuple_set {d lam δ α₁ α₂ α₃ z:ℝ} {A:ℕ→ℕ}
    (hw:1<log z) (hg:(log z)^(-20:ℝ)≤log z-(log z)^δ*log (log z))
    {n:ℕ} {u:Word (log z) ((log z)^δ) n} (hu:StrictAnti u) (j:Fin n)
    {f:Fin n→ℕ} (hf:f∈cofactorTuples u)
    (hm:splitTuple j f∈markedPairs d lam δ α₁ α₂ α₃ z A u j):
    ∃t∈markedBad d lam δ α₁ α₂ α₃ z A,t.1=univ.image f := by
  obtain ⟨_,_,t,ht,_,hp⟩:=mem_filter.mp hm
  have hvisit :=(mem_filter.mp (marked_subset_short d lam δ α₁ α₂ α₃ z A ht)).1
  let w:=log z
  let all:=outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  let stop:=genuineStop d lam δ α₁ α₂ α₃ z A
  let rows:=keep (initial (Yd d z) lam z) (1/w^10) (tag w δ)
  have hrows:∀s Q,rows s Q⊆Q:=fun _ _=>filter_subset ..
  have hpr:∀p∈t.1,p.Prime:=by
    intro p hp
    have h:= (visit_bounds stop rows hrows false all.card ∅ all true hvisit).2.1 hp
    have h' : p∈all:=by simpa using h
    exact (Nat.mem_primesLE.mp (mem_filter.mp h').1).2
  obtain ⟨_,_,hfactors⟩:=tuple_product_factors hw hg hu hf
  rw [←split_product j f] at hp
  exact ⟨t,ht,(Nat.primeFactors_prod hpr).symm.trans ((congrArg Nat.primeFactors hp).trans hfactors)⟩

/-- Rate on the actual covered (aligned candidate present) portion of
each marked-pair box. The table is the only supplied finite family; the
count of large cells and exact record classification are derived. -/
theorem actual_covered_box_rate {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hδ:0<δ) (hδ1:δ<α₁) (h12:α₁<α₂) (h23:α₂<α₃) (hα:α₃<1)
    (hYscale:∀ᶠ z:ℝ in atTop, (Yd d z:ℝ)≤exp (3*log z)) :
    ∃ c:ℝ,0<c ∧ ∀ᶠ z:ℝ in atTop,∀A:ℕ→ℕ,∀n:ℕ,
      ∀u:Word (log z) ((log z)^δ) n,StrictAnti u → ∀j:Fin n,∀T:Finset Fraction,
      (T.card:ℝ)≤(log z)^67 → (∀f∈T,admissible (log z) (cs (log z) δ) (Yd d z) f) →
      ∑pq∈coveredPairs d lam δ α₁ α₂ α₃ z A u j T,pairWeight pq≤
        (1/(log z)^150+(941/1000:ℝ)⁻¹*(log z)^(c*log (941/1000))+(n:ℝ)*(T.card:ℝ)*(1/(log z)^300))*
          (∑pq∈boxPairs u j,pairWeight pq) := by
  have hδ3:=hδ1.trans (h12.trans h23)
  have hδ':δ<1:=hδ3.trans hα
  have hα0:0<α₃:=hδ.trans hδ3
  obtain ⟨c,hc,hdesign⟩:=actual_designated_large (lam:=lam) hd hδ hδ3 hα
  refine ⟨c,hc,?_⟩
  filter_upwards [hdesign,hYscale,tendsto_log_atTop.eventually (gap_eventually hδ'),
    tendsto_log_atTop.eventually (MorningEqualLogBins170.eventual_grid hδ'),
    tendsto_log_atTop.eventually (eventual_cs_margin hδ.le hδ1),
    tendsto_log_atTop.eventually (actual_record_exceptions hδ' hα0),
    tendsto_log_atTop.eventually_gt_atTop (1:ℝ),eventually_gt_atTop (1:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with z hdesign hY hg hgrid hcs hrate hw hz hv
  intro A n u hu j T hT hAllowed
  let w:=log z
  let v:=log w
  let Y:=Yd d z
  let A' (p:ℕ):ℤ:=A p
  let B:=fun i:Fin n=>designatedBin u i
  let I:=largeIndices u α₃
  let C:=coveredPairs d lam δ α₁ α₂ α₃ z A u j T
  have hw0:=zero_lt_one.trans hw
  have hstep:0≤MorningEqualLogBins170.step w δ:=by
    rw [←DotJac20261227.Eq1908GridAlignment.step_eq hw0]
    exact (by positivity : 0≤w^(-20:ℝ)/2).trans (step_bounds hw hg).2.1
  have hsmall:cs w δ<w^α₁:=by
    have hpos:0≤cs w δ:=by unfold cs;positivity
    linarith only [hpos,hcs]
  have hsmall3:cs w δ<w^α₃:=hsmall.trans (rpow_lt_rpow_of_exponent_lt hw (h12.trans h23))
  have hCsub:C⊆boxPairs u j:=fun p hp=>(mem_filter.mp (mem_filter.mp hp).1).1
  by_cases he:C.Nonempty
  · obtain ⟨pq,hpq⟩:=he
    have hpq':pq∈boxPairs u j:=hCsub hpq
    rw [←split_image_exact] at hpq'
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hpq'
    obtain ⟨t,ht,htset⟩:=marked_tuple_set hw hg hu j hf (mem_filter.mp hpq).1
    have htshort:=marked_subset_short d lam δ α₁ α₂ α₃ z A ht
    have hlarge: c*v≤((t.1.filter (fun p=>w^α₃≤tag w δ p)).card:ℝ):=(hdesign (genuineStop d lam δ α₁ α₂ α₃ z A) t htshort).2.1
    obtain ⟨_,hfAnti,_⟩:=tuple_product_factors hw hg hu hf
    have hI : I.image f=t.1.filter (fun p=>w^α₃≤tag w δ p):=by
      ext p
      constructor
      · rintro hp
        obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
        exact mem_filter.mpr ⟨htset.symm ▸ mem_image_of_mem f (mem_univ _),
          (tuple_numbered hw hgrid hstep u hf i).2.symm ▸ (mem_filter.mp hi).2⟩
      · rintro hp
        obtain ⟨htp,hptag⟩:=mem_filter.mp hp
        obtain ⟨i,_,rfl⟩:=mem_image.mp (htset ▸ htp)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(tuple_numbered hw hgrid hstep u hf i).2 ▸ hptag⟩,rfl⟩
    have hIc:c*v≤(I.card:ℝ):=by rw [←hI,card_image_of_injOn hfAnti.injective.injOn] at hlarge;exact hlarge
    have hIpos:0<I.card:=by
      have hv':1≤v:=hv
      exact_mod_cast (mul_pos hc (by linarith : 0<v)).trans_le hIc
    let k:=I.card-1
    have hk:I.card=k+1:=by dsimp [k];omega
    let e:Fin (k+1)↪Fin n:=(I.orderEmbOfFin hk).toEmbedding
    let idxs:Fin (k+1)→ℕ:=fun i=>(u (e i)).val
    let B' (i:Fin (k+1)):=binPopulation w δ (idxs i)
    let records (i:Fin (k+1)):=buildRecords (binPopulation w δ) A' (sourceAllowed w δ α₃ Y) (idxs i)
    let E:=exceptions B' A' T records
    have hem (i:Fin (k+1)):e i∈I:=I.orderEmbOfFin_mem hk i
    have hidx (i:Fin (k+1)):idxs i<MorningEqualLogBins170.count w δ ∧ w^α₃≤labelAt w δ (idxs i):=by
      refine ⟨?_,?_⟩
      · rw [←DotJac20261227.Eq1908GridAlignment.count_eq hw0];exact (u (e i)).isLt
      · change w^α₃≤log (MorningEqualLogBins170.edge w δ (u (e i)).val)/log w
        rw [←DotJac20261227.Eq1908GridAlignment.representative_eq hw]
        exact (mem_filter.mp (hem i)).2
    have hB' : B'=(fun i=>B (e i)):=by funext i;exact (numbered_cell hw u (e i)).symm
    have hE:E⊆Fintype.piFinset B':=by
      intro f hf
      rcases mem_union.mp hf with hn|hw
      · exact (mem_filter.mp hn).1
      · exact (mem_filter.mp hw).1
    have hrate' := hrate Y A' T k idxs hY hT hAllowed hidx
    have hsub:(cofactorTuples u).filter (fun f=>splitTuple j f∈C)⊆pullback B e E:=by
      intro a ha
      obtain ⟨haF,haC⟩:=mem_filter.mp ha
      obtain ⟨t',ht',hta⟩:=marked_tuple_set hw hg hu j haF (mem_filter.mp haC).1
      obtain ⟨g,hgT,hagree⟩:=(mem_filter.mp haC).2
      obtain ⟨_,_,hfac⟩:=tuple_product_factors hw hg hu haF
      have hcand:∀p∈t'.1,cs w δ<tag w δ p→agrees A' g p:=by
        intro p hp hp'
        apply hagree p _ hp'
        rw [←split_product,hfac,←hta]
        exact hp
      have hEx:=marked_candidate_exception hw hz hgrid.1 hstep h23 hsmall ht' g hcand
      have hsel (i:Fin n):a i∈t'.1:=hta.symm ▸ mem_image_of_mem a (mem_univ _)
      have hproj:(fun i=>a (e i))∈Fintype.piFinset B':=by
        rw [hB']
        exact Fintype.mem_piFinset.mpr (fun i=>Fintype.mem_piFinset.mp haF (e i))
      have hr (i:Fin (k+1)):primeRecord w δ α₃ Y A' (a (e i))=records i:=by
        unfold primeRecord records
        rw [(tuple_numbered hw hgrid hstep u haF (e i)).1]
      refine mem_filter.mpr ⟨haF,?_⟩
      apply mem_union.mpr
      rcases hEx with hno|hwrong
      · left
        refine mem_filter.mpr ⟨hproj,g,hgT,fun i=>⟨?_,?_⟩⟩
        · rw [←hr i]
          exact hno _ (hsel (e i))
        · apply hcand _ (hsel (e i))
          exact hsmall3.trans_le ((tuple_numbered hw hgrid hstep u haF (e i)).2.symm ▸ (mem_filter.mp (hem i)).2)
      · right
        obtain ⟨p,hp,g',hne,hrec,hag,hag'⟩:=hwrong
        obtain ⟨i,_,rfl⟩:=mem_image.mp (hta ▸ hp)
        have hi:i∈I:=mem_filter.mpr ⟨mem_univ _,(tuple_numbered hw hgrid hstep u haF i).2 ▸ stored_large hrec⟩
        have hemap:univ.map e=I:=I.map_orderEmbOfFin_univ hk
        obtain ⟨l,_,hel⟩:=mem_map.mp (hemap.symm ▸ hi)
        subst i
        exact mem_filter.mpr ⟨hproj,l,g',(hr l) ▸ hrec,g,hgT,Ne.symm hne,hag,hag'⟩
    let r:=1/w^150+(941/1000:ℝ)^k+(k+1:ℝ)*(T.card:ℝ)*(1/w^300)
    have hsmallE:∑a∈E,CloudRecordProbability177.tupleWeight a≤r*(∏i,pmass (B (e i))):=by
      have heq : (∏i,pmass (B (e i)))=∏i,pmass (B' i):=prod_congr rfl (fun i _=>congrArg pmass (congrFun hB' i).symm)
      rw [heq]
      exact hrate'
    have hE':E⊆Fintype.piFinset (fun i=>B (e i)):=hB' ▸ hE
    have hsum := pullback_mass_le B e E hE' r hsmallE
    have hkn : c*v-1≤(k:ℝ):=by
      have hcast : (I.card:ℝ)=(k:ℝ)+1:=by exact_mod_cast hk
      linarith only [hcast,hIc]
    have hkr : (k+1:ℝ)≤(n:ℝ):=by
      have h := card_le_univ I
      rw [hk,Fintype.card_fin] at h
      exact_mod_cast h
    have hgeom:=DotJac20261227.CloudWrongRecord177.geometric_to_power hw0
      (show 0<(941/1000:ℝ) by norm_num) (show (941/1000:ℝ)<1 by norm_num) hkn
    have hrle:r≤1/w^150+(941/1000:ℝ)⁻¹*w^(c*log (941/1000))+(n:ℝ)*(T.card:ℝ)*(1/w^300):=by
      dsimp only [r]
      have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkr (Nat.cast_nonneg T.card)) (by positivity : 0≤1/w^300)
      linarith only [hgeom,hh]
    calc
      _=∑a∈(cofactorTuples u).filter (fun a=>splitTuple j a∈C),CloudRecordProbability177.tupleWeight a:=
        subset_pair_mass_exact hw hg hu j C hCsub
      _≤∑a∈pullback B e E,CloudRecordProbability177.tupleWeight a:=
        sum_le_sum_of_subset_of_nonneg hsub (fun a _ _=>CloudRecordProbability177.tupleWeight_nonneg a)
      _≤r*(∏i,pmass (B i)):=hsum
      _≤(1/w^150+(941/1000:ℝ)⁻¹*w^(c*log (941/1000))+(n:ℝ)*(T.card:ℝ)*(1/w^300))*(∏i,pmass (B i)):=
        mul_le_mul_of_nonneg_right hrle (prod_nonneg (fun i _=>pmass_nonneg (B i)))
      _=_:=by rw [full_pair_mass_exact hw hg hu j]
  · have hEmpty:C=∅:=not_nonempty_iff_eq_empty.mp he
    change ∑pq∈C,pairWeight pq≤_
    rw [hEmpty,sum_empty]
    exact mul_nonneg (by positivity) (sum_nonneg (fun pq _=>by unfold pairWeight; positivity))

end
end DotJac20261227.Eq1946ActualSchemeCoveredBox
