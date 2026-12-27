import DotJac20261227.Eq1946ActualSchemeBoxTransport
import DotJac20261227.DayCanonicalFinalOnlyMarked177
import DotJac20261227.DayCanonicalActualDesignated1913

/-! Canonical §177.4 transport. The variable p of §176 is the genuine
large designated segment from (1913), not the geometric marked-stop
prime. A bad pair is tied to an actually reached markedBad state; the
full independent label box may contain other choices. Its uniform
relative bad-weight estimate is exactly the remaining per-box input. -/
namespace DotJac20261227.Eq1946ActualSchemeMarkedTransport
open Finset Filter Real
open scoped BigOperators Topology Classical
open DotJac20261227.Eq1946ActualSchemeBoxTransport
open DotJac20261227.Eq1908OriginalGrid DotJac20261227.Eq1908SelectedCells
open DotJac20261227.Eq1916OriginalLabels DotJac20261227.Eq1911AllTerminal
open DotJac20261227.Eq1949CofactorProducts DotJac20261227.DayProductTraceMass170
open DotJac20261227.DayCanonicalFinalCore177 DotJac20261227.DayCanonicalFinalOnlyMarked177
open DotJac20261227.DayCanonicalActualDesignated1913 DotJac20261227.DayCanonicalOuterMass1911
open DotJac20261227.DayCanonicalCriticalActual170 DotJac20261227.DayWindowRoot170
open DotJac20261227.DayWindowTrace170 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayFirstStop170 DotJac20261227.DaySourceGrid170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayGenuineRoot170 DotJac20261227.DayLossScale170
open DotJac20261227.MorningEqualLogBins170
open OAI.Erdos970.NumberTheoryLean JacobsthalQueue.FinalBridge226
noncomputable section
set_option maxHeartbeats 10000000

/-- The real source designated segment (1913) lower and upper log_w
endpoints, independent of the (1915) marked prefix opportunity. -/
def designatedOK {w D : ℝ} {n : ℕ} (u : Word w D n) (j : Fin n) : Prop :=
  (w/Real.log w)/(10^5*(Real.log w)^2)≤repr u j ∧ repr u j≤(w/Real.log w)/100

/-- Exactly the pairs from the full independent label box that are
witnessed by an actual violating reached state with a marked opportunity.
The variable p lies in a true named large segment, q is the product of all
remaining distinct prime choices. No hypothetical stopping is assumed. -/
def markedPairs (d lam δ α₁ α₂ α₃ z : ℝ) (A : ℕ → ℕ) {n : ℕ}
    (u : Word (log z) ((log z)^δ) n) (j : Fin n) : Finset (ℕ×ℕ) :=
  (boxPairs u j).filter (fun pq=>designatedOK u j ∧ ∃ t∈markedBad d lam δ α₁ α₂ α₃ z A,
    t.1.card=n ∧ primeProduct t.1=pq.1*pq.2)

/-- Any actual markedBad state is a genuine short distinct low visit. -/
theorem marked_subset_short (d lam δ α₁ α₂ α₃ z : ℝ) (A : ℕ → ℕ) :
    markedBad d lam δ α₁ α₂ α₃ z A ⊆ shortDistinctLow (Yd d z) lam z δ (genuineStop d lam δ α₁ α₂ α₃ z A) := by
  intro t ht
  obtain ⟨hbad,hsize,hdist,_⟩:=mem_filter.mp ht
  obtain ⟨hvisit,hlow,_⟩:=mem_filter.mp hbad
  exact mem_filter.mpr ⟨hvisit,hsize,hdist,hlow⟩

/-- The product witness in markedPairs identifies its designated prime
and squarefree cofactor as exactly the true visited state's prime set
with one selected prime removed. -/
theorem marked_pair_witness {d lam δ α₁ α₂ α₃ z : ℝ} {A : ℕ → ℕ} (hw : 1<log z)
    (hg:(log z)^(-20:ℝ)≤log z-(log z)^δ*log (log z))
    {n : ℕ} {u : Word (log z) ((log z)^δ) n} (hu:StrictAnti u) (j : Fin n)
    {pq : ℕ×ℕ} (hpq:pq∈markedPairs d lam δ α₁ α₂ α₃ z A u j) :
    pq.1.Prime ∧ Squarefree pq.2 ∧ pq.2.Coprime pq.1 ∧ designatedOK u j ∧
    ∃ t∈markedBad d lam δ α₁ α₂ α₃ z A,t.1.card=n ∧ pq.1∈t.1 ∧
      pq.2=primeProduct (t.1.erase pq.1) ∧ pq.2.primeFactors=t.1.erase pq.1 := by
  obtain ⟨hpair,hname,t,ht,hcard,hprod⟩ := mem_filter.mp hpq
  obtain ⟨hp,hq,hcop,_⟩ := pair_actual_primes hw hg u hu j pq hpair
  let w:=log z
  let all:=outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  let rows:=keep (initial (Yd d z) lam z) (1/w^10) (tag w δ)
  let stop:=genuineStop d lam δ α₁ α₂ α₃ z A
  have hrows : ∀ s Q,rows s Q⊆Q := fun _ _=>filter_subset _ _
  have hvisit : t∈visit stop rows false all.card ∅ all true := (mem_filter.mp (marked_subset_short d lam δ α₁ α₂ α₃ z A ht)).1
  have hpr : ∀p∈t.1,p.Prime := by
    intro p hp'
    have hh := (visit_bounds stop rows hrows false all.card ∅ all true hvisit).2.1 hp'
    have hpall:p∈all := by simpa using hh
    exact (Nat.mem_primesLE.mp (mem_filter.mp hpall).1).2
  have hpd : pq.1∣primeProduct t.1 := by rw [hprod];exact dvd_mul_right _ _
  have hmem := prime_dvd_selected hp t.1 hpr hpd
  have he : pq.2=primeProduct (t.1.erase pq.1) := by
    have hh := Finset.mul_prod_erase t.1 (fun p:ℕ=>p) hmem
    change pq.1*primeProduct (t.1.erase pq.1)=primeProduct t.1 at hh
    exact (Nat.eq_of_mul_eq_mul_left hp.pos (hh.trans hprod)).symm
  have hpr' : ∀p∈t.1.erase pq.1,p.Prime := fun p hp'=>hpr p (mem_of_mem_erase hp')
  refine ⟨hp,hq,hcop,hname,t,ht,hcard,hmem,he,?_⟩
  rw [he]
  exact Nat.primeFactors_prod hpr'

/-- Reconstruct the true named coordinate from an actual tuple and the
original grid's unique containing bin. -/
theorem tuple_tag_exact {w δ : ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-w^δ*log w)
    (hn : 0< DotJac20261227.MorningEqualLogBins170.count w δ)
    {n : ℕ} (u : Word w (w^δ) n) (f : Fin n → ℕ) (hf : f∈cofactorTuples u)
    (houter : ∀j,f j∈outer ⌊cutoff w δ⌋₊ ⌊exp w⌋₊) (j : Fin n) : repr u j=tag w δ (f j) := by
  have hp := houter j
  obtain ⟨hup,hlo⟩:=mem_filter.mp hp
  have hprime: (f j).Prime := (Nat.mem_primesLE.mp hup).2
  have hcanonical := idx_matches hprime hn hlo ((Nat.le_floor_iff' hprime.ne_zero).mp (Nat.mem_primesLE.mp hup).1)
  let i : Fin (segments w (w^δ)) := ⟨idx w δ (f j),by
    rw [DotJac20261227.Eq1908GridAlignment.count_eq (zero_lt_one.trans hw)]
    exact hcanonical.1⟩
  have hi : f j∈actualBin w (lower w (w^δ) i) (upper w (w^δ) i) :=
    (DotJac20261227.Eq1908GridAlignment.actual_bin_iff hw (idx w δ (f j)) (f j)).mpr ⟨hprime,hcanonical.2.1,hcanonical.2.2⟩
  have hj : f j∈actualBin w (repr u j) (upper w (w^δ) (u j)) := Fintype.mem_piFinset.mp hf j
  have he : u j=i := by
    by_contra hne
    have hs : upper w (w^δ) (u j)≤lower w (w^δ) i ∨ upper w (w^δ) i≤repr u j := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact Or.inl (separated hw hg h)
      · exact Or.inr (separated hw hg h)
    exact Finset.disjoint_left.mp (actualBin_disjoint hs) hj hi
  unfold DotJac20261227.Eq1916OriginalLabels.repr
  rw [he]
  exact DotJac20261227.Eq1908GridAlignment.representative_eq hw (idx w δ (f j))

/-- Every genuine marked violated state inhabits a true terminal label
box with its original named p coordinate, and its denominator is exactly
p*q for a witnessed actualMarkedPair. -/
theorem actual_marked_products {d lam δ α₁ α₂ α₃ : ℝ}
    (hd:0<d) (hδ:0<δ) (hδα:δ<α₃) (hα:α₃<1) :
    ∀ᶠ z:ℝ in atTop,∀ A:ℕ → ℕ,∀ t∈markedBad d lam δ α₁ α₂ α₃ z A,
      let w:=log z
      let v:=log w
      let R₁:=initial (Yd d z) lam z
      let K:=w^δ*v^2
      t.1.card≤⌈100*v⌉₊ ∧
      primeProduct t.1∈badProducts w (w^δ) R₁ (w^(-10:ℝ)) K true t.1.card (markedPairs d lam δ α₁ α₂ α₃ z A) := by
  have hδ':δ<1 := hδα.trans hα
  obtain ⟨_c,_hc,hdesign⟩:=actual_designated_large (lam:=lam) hd hδ hδα hα
  filter_upwards [hdesign,tendsto_log_atTop.eventually (gap_eventually hδ'),
    tendsto_log_atTop.eventually (eventual_grid hδ'),tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_gt_atTop (1:ℝ)] with z hdesign hg hgrid hw hz
  intro A t ht
  let w:=log z
  let v:=log w
  let Y:=Yd d z
  let R₁:=initial Y lam z
  let K:=w^δ*v^2
  let all:=outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  let rows:=keep R₁ (1/w^10) (tag w δ)
  let stop:=genuineStop d lam δ α₁ α₂ α₃ z A
  have hz0:=zero_lt_one.trans hz
  have hw0:=zero_lt_one.trans hw
  have hrows : ∀s Q,rows s Q⊆Q := fun _ _=>filter_subset _ _
  have htShort := marked_subset_short d lam δ α₁ α₂ α₃ z A ht
  obtain ⟨hvisit,hsize,hdist,hlow⟩:=mem_filter.mp htShort
  obtain ⟨⟨p,hp,hplo,hphi⟩,_,_⟩:=hdesign stop t htShort
  have hall : all=outer ⌊cutoff w δ⌋₊ ⌊exp w⌋₊ := by simp only [all,w,exp_log hz0]
  obtain ⟨f,u,r,e,htrace,hprod⟩:=internal_as_window_trace (lo:=1) (hi:=0) hw hgrid.1 all hall stop all.card t hvisit hdist hlow (by
    intro path hp j
    dsimp only
    rintro ⟨_,hlo,hhi,_⟩
    linarith only [hlo,hhi])
  have hΓ : w^(-10:ℝ)=1/w^10 := gamma_eq hw0
  have hf : f∈cofactorTuples u := Fintype.mem_piFinset.mpr htrace.atom
  have hu : u∈terminalLabels w (w^δ) R₁ (w^(-10:ℝ)) K true t.1.card := by
    rw [hΓ,terminalLabels_iff]
    have hfields:=DotJac20261227.Eq1916TrueLeaves.trace_fields htrace
    refine ⟨DotJac20261227.Eq1916TrueLeaves.trace_label_order hw hg htrace,?_,?_⟩
    · intro j hj
      rw [←(hfields j.val j.isLt.le).1]
      exact htrace.kept j ((hfields j.val j.isLt.le).2.trans hj)
    · rw [←(hfields t.1.card le_rfl).1]
      exact htrace.last
  have hselAll : t.1⊆all := by
    intro p hp
    simpa using (visit_bounds stop rows hrows false all.card ∅ all true hvisit).2.1 hp
  have hpr : ∀p∈t.1,p.Prime := fun p hp=>(Nat.mem_primesLE.mp (mem_filter.mp (hselAll hp)).1).2
  have hprf : ∀i,(f i).Prime := fun i=>(Nat.mem_primesLE.mp (mem_filter.mp (htrace.atom i)).1).2
  have hFprod : primeProduct (univ.image f)=∏i,f i := by unfold primeProduct;exact prod_image htrace.descending.injective.injOn
  have heq : univ.image f=t.1 := prime_product_inj (fun p hp=>by obtain ⟨i,_,rfl⟩:=mem_image.mp hp;exact hprf i) hpr (hFprod.trans hprod)
  have hfp : p∈univ.image f := heq.symm ▸ hp
  obtain ⟨j,_,rfl⟩:=mem_image.mp hfp
  have htag := tuple_tag_exact hw hg hgrid.1 u f hf (fun i=>hall ▸ hselAll (heq ▸ mem_image_of_mem f (mem_univ i))) j
  have hname : designatedOK u j := by unfold designatedOK;rw [htag];exact ⟨hplo,hphi⟩
  have hpair : splitTuple j f∈boxPairs u j := by rw [←split_image_exact];exact mem_image.mpr ⟨f,hf,rfl⟩
  have hM : splitTuple j f∈markedPairs d lam δ α₁ α₂ α₃ z A u j :=
    mem_filter.mpr ⟨hpair,hname,t,ht,rfl,hprod.symm.trans (split_product j f)⟩
  refine ⟨hsize,?_⟩
  unfold badProducts
  exact mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨splitTuple j f,hM,(split_product j f).symm.trans hprod⟩⟩⟩

/-- Actual marked-state harmonic mass transported from every full true
box's relative bad-pair estimate. The cap factor pays for all possible
named coordinates instead of assuming a unique designated position. -/
theorem marked_mass_of_box_rate {d lam δ α₁ α₂ α₃ : ℝ} (hd:0<d) (hδ:0<δ) (hδα:δ<α₃) (hα:α₃<1)
    (ε : ℝ → ℝ) (hε : ∀ᶠ z:ℝ in atTop,0≤ε z)
    (hbad : ∀ᶠ z:ℝ in atTop,∀ A:ℕ → ℕ,∀n≤⌈100*log (log z)⌉₊,
      ∀u∈terminalLabels (log z) ((log z)^δ) (initial (Yd d z) lam z) ((log z)^(-10:ℝ)) ((log z)^δ*(log (log z))^2) true n,
      ∀j, ∑pq∈markedPairs d lam δ α₁ α₂ α₃ z A u j,pairWeight pq≤ε z*(∑pq∈boxPairs u j,pairWeight pq)) :
    ∀ᶠ z:ℝ in atTop,∀ A:ℕ → ℕ,
      ∑t∈markedBad d lam δ α₁ α₂ α₃ z A,weight t.1≤
        ε z*(⌈100*log (log z)⌉₊:ℝ)*(3240*Real.exp 1)*(log z)^(2*δ)*(log (log z))^7/(rootWindow z)^2 := by
  have hδ':δ<1:=hδα.trans hα
  have hY : Growth (Yd d):=JacobsthalQueue.Canonical226.square_growth hd
  filter_upwards [actual_marked_products (lam:=lam) (α₁:=α₁) (α₂:=α₂) hd hδ hδα hα,hbad,hε,
    tendsto_log_atTop.eventually (DotJac20261227.Eq1911Scale.outer_1911 hδ hδ'),tendsto_log_atTop.eventually (gap_eventually hδ'),
    source_window_root hY lam δ hδ',root_above_K hY lam δ hδ',tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_gt_atTop (1:ℝ)] with z hprod hbad hε hmain hg hroot hKR hw hz
  intro A
  let Y:=Yd d z
  let w:=log z
  let v:=log w
  let D:=w^δ
  let K:=D*v^2
  let cap:=⌈100*v⌉₊
  let R:=initial Y lam z
  let r:=shiftedR Y lam z
  let B:=rootWindow z
  let all:=outer ⌊cutoff w δ⌋₊ ⌊z⌋₊
  let rows:=keep R (1/w^10) (tag w δ)
  let stop:=genuineStop d lam δ α₁ α₂ α₃ z A
  let H:=markedBad d lam δ α₁ α₂ α₃ z A
  let Ps (n:ℕ):=badProducts w D R (w^(-10:ℝ)) K true n (markedPairs d lam δ α₁ α₂ α₃ z A)
  let P (n:ℕ):=terminalProducts w D R (w^(-10:ℝ)) K true n
  have hw0:=zero_lt_one.trans hw
  have hB : 0<B := div_pos hw0 (log_pos hw)
  obtain ⟨hrlo,hrhi,_,_,hinit⟩:=hroot
  have hr : 0<r := by
    have hh := (le_div_iff₀ hB).mp (show 199/100≤r/B from hrlo)
    nlinarith only [hh,hB]
  have hBr : B≤r := by
    have hh := (le_div_iff₀ hB).mp (show 199/100≤r/B from hrlo)
    nlinarith only [hh,hB]
  let s : FinitePathMeasures.State:=Sum.inl (⟨shiftedRatio Y lam z,by linarith only [hrlo]⟩:TransitionKernels.EvenState)
  have hs : (199/100:ℝ)≤FinitePathMeasures.stateRatio s ∨ DotJac20261227.Eq1916WordRows.bit s=false := Or.inl hrlo
  have hExp : B≤ArrivalKernelGeometry.currentExponent (log r) (s,0) := by
    unfold ArrivalKernelGeometry.currentExponent
    change B≤exp (log r-0)/shiftedRatio Y lam z
    rw [sub_zero,exp_log hr,←hinit]
  have hpr : ∀p∈all,p.Prime := fun p hp=>(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hrows : ∀ t Q,rows t Q⊆Q := fun _ _=>filter_subset _ _
  have hH : H⊆visit stop rows false all.card ∅ all true := fun t ht=>(mem_filter.mp (marked_subset_short d lam δ α₁ α₂ α₃ z A ht)).1
  have hPmass := hmain R r s hr (by rfl) hKR hBr hExp hs
  have hDp : D^2=w^(2*δ) := by change (w^δ)^2=w^(2*δ);rw [←rpow_natCast (w^δ) 2,←rpow_mul hw0.le];congr 1;ring
  have hbound : ∑n∈range (cap+1),∑d∈P n,1/(d:ℝ)≤(3240*exp 1)*D^2*v^7/B^2 := hPmass
  calc
    _ ≤ ∑n∈range (cap+1),∑d∈Ps n,1/(d:ℝ) := actual_weight_le_product_envelope stop rows hrows all all.card cap false hpr H hH Ps (hprod A)
    _ ≤ ∑n∈range (cap+1),ε z*(n:ℝ)*(∑d∈P n,1/(d:ℝ)) := sum_le_sum (fun n hn=>bad_products_mass_le hw hg true n (markedPairs d lam δ α₁ α₂ α₃ z A) (ε z) hε (fun u hu j=>hbad A n (Nat.lt_succ_iff.mp (mem_range.mp hn)) u hu j))
    _ ≤ ∑n∈range (cap+1),ε z*(cap:ℝ)*(∑d∈P n,1/(d:ℝ)) := by
      apply sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hn)) hε) (by positivity)
    _ = ε z*(cap:ℝ)*(∑n∈range (cap+1),∑d∈P n,1/(d:ℝ)) := by rw [mul_sum]
    _ ≤ ε z*(cap:ℝ)*((3240*exp 1)*D^2*v^7/B^2) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by rw [hDp];ring

end
end DotJac20261227.Eq1946ActualSchemeMarkedTransport