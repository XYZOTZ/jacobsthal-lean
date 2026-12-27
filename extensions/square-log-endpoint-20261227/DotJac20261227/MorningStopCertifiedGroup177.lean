import DotJac20261227.MorningRecordMesh177
import DotJac20261227.MorningStopBeta177
import DotJac20261227.MorningStopSemantic177
import DotJac20261227.MorningStopReference177

namespace DotJac20261227.MorningStopCertifiedPath177
open Finset MorningStopTrace177 MorningStopSemantic177 MorningStopReference177 OddPrimeProduct177 StopJointLower177
open scoped BigOperators Classical
noncomputable section

/-- The defining 94% test, stated only for a segment that actually stores
a fraction. Nothing about unrecorded segments or probability is needed. -/
def validRecord (seg : ℕ→Finset ℕ) (rec : ℕ→Option Fraction) (a : ℕ→ℤ) : Prop :=
  ∀ j f, rec j=some f →
    (94/100:ℝ)*((seg j).card:ℝ)≤(((seg j).filter (agrees a f)).card:ℝ)

/-- The actual manuscript's qualifying reduced fractions. -/
def admissible (w c : ℝ) (Y : ℕ) (f : Fraction) : Prop :=
  0<f.2 ∧ f.1.natAbs.Coprime f.2 ∧ (f.2:ℝ)≤w^c ∧ |(f.1:ℝ)|≤(Y:ℝ)*w^(c+2)

/-- Actually record any qualifying fraction passing the test. The
proof below does not need uniqueness of the candidate to be postulated. -/
def buildRecords (seg : ℕ→Finset ℕ) (a : ℕ→ℤ) (allowed : ℕ→Fraction→Prop) (i : ℕ) :
    Option Fraction := by
  classical
  exact if h : ∃ f : Fraction, allowed i f ∧ (94/100:ℝ)*((seg i).card:ℝ)≤(((seg i).filter (agrees a f)).card:ℝ) then some (Classical.choose h) else none

theorem buildRecords_sound {seg : ℕ→Finset ℕ} {a : ℕ→ℤ} {allowed : ℕ→Fraction→Prop} {i : ℕ} {f : Fraction}
    (hf : buildRecords seg a allowed i = some f) : allowed i f ∧
    (94/100:ℝ)*((seg i).card:ℝ)≤(((seg i).filter (agrees a f)).card:ℝ) := by
  classical
  unfold buildRecords at hf
  split at hf
  next he =>
    obtain rfl := Option.some.inj hf
    exact Classical.choose_spec he
  next => contradiction

theorem buildRecords_valid (seg : ℕ→Finset ℕ) (a : ℕ→ℤ) (allowed : ℕ→Fraction→Prop) :
    validRecord seg (buildRecords seg a allowed) a := fun _ _ hf ↦ (buildRecords_sound hf).2

#print axioms buildRecords_valid
/-- Primes selected from the frozen segments in genuine strictly decreasing order. -/
def orderedSelection (seg : ℕ→Finset ℕ) (path : ℕ→ℕ) (n : ℕ) : Prop :=
  (∀ j<n,path j∈seg j) ∧ ∀ j k, j<k → k<n → path k<path j

def orderedBins (seg : ℕ→Finset ℕ) (n : ℕ) : Prop :=
  ∀ j k, j<k → k<n → ∀ u∈seg j,∀ t∈seg k,t<u

theorem orderedBins_disjoint {seg : ℕ→Finset ℕ} {n : ℕ} (hs : orderedBins seg n)
    {j k : ℕ} (hj : j<n) (hk : k<n) (hne : j≠k) : Disjoint (seg j) (seg k) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  rcases lt_or_gt_of_ne hne with h|h
  · exact (lt_irrefl p) (hs j k h hk p hp p hq)
  · exact (lt_irrefl p) (hs k j h hj p hq p hp)

theorem ordered_replace {seg : ℕ→Finset ℕ} {path : ℕ→ℕ} {i n v : ℕ}
    (hs : orderedBins seg n) (hp : ∀ j<n,path j∈seg j) (hv : v∈seg i) :
    orderedSelection seg (replace path i v) n := by
  have chosen (j : ℕ) (hj : j<n) : replace path i v j∈seg j := by
    by_cases h:j=i
    · subst j; simpa [replace] using hv
    · simpa [replace,h] using hp j hj
  exact ⟨chosen,fun j k hjk hk ↦ hs j k hjk hk _ (chosen j (hjk.trans hk)) _ (chosen k hk)⟩

theorem ordered_fiber {seg : ℕ→Finset ℕ} {path : ℕ→ℕ} {i n : ℕ} {B : Finset ℕ}
    (eqB : seg i=B) (hs : orderedBins seg n) (hp : ∀ j<n,path j∈seg j) (test : ℕ→Prop) :
    B.filter test = B.filter (fun t ↦ test t ∧ orderedSelection seg (replace path i t) n) := by
  classical
  ext t
  simp only [mem_filter]
  constructor
  · rintro ⟨hb,ht⟩
    exact ⟨hb,ht,ordered_replace hs hp (eqB.symm ▸ hb)⟩
  · exact fun h ↦ ⟨h.1,h.2.1⟩

#print axioms ordered_fiber
/-- The actual set selected by a replacement path, not an independent
choice of the denominator prime set. -/
theorem selected_after_replace (path : ℕ→ℕ) (v : ℕ) {i n : ℕ} (hi : i<n) :
    (range n).image (replace path i v) = insert v (otherPrimes path n i) := by
  have hcong : ((range n).erase i).image (replace path i v)=((range n).erase i).image path := by
    apply Finset.image_congr
    intro j hj
    simp [replace,(mem_erase.mp hj).1]
  calc
    _ = (insert i ((range n).erase i)).image (replace path i v) := by rw [Finset.insert_erase (mem_range.mpr hi)]
    _ = _ := by rw [Finset.image_insert,hcong]; simp [replace,otherPrimes]

#print axioms selected_after_replace
/-- Given the **two** estimates in (1965) over one real mesh, the original
first-stop fiber and reported sieve function genuinely give .0388 surplus.
The accepted alternative mesh already proves the two inputs with .42 and 2.
Both the .26 and 'node = T_p' comparisons are derived in this statement. -/
theorem real_path_margin {P Q Y i n : ℕ} {A : ℤ} {shape : ℕ→Prop}
    {rec : ℕ→Option Fraction} {a : ℕ→ℤ} {path : ℕ→ℕ}
    (seg : ℕ→Finset ℕ) (jlo jhi : ℝ) (rat : ℕ→ℝ)
    (hfirst : firstRecord rec a path i (A,Q) n) (hst : firstStop shape rec a path n)
    (hrec : validRecord seg rec a) (hQ : 0<Q) (hQP : Q<P)
    (hp : ∀ j<n,(path j).Prime ∧ P≤path j ∧ path j∈seg j)
    (hdis : ∀ j<n, ∀ l<n, j≠l → Disjoint (seg j) (seg l))
    (hB : ∀ p∈seg i,p.Prime ∧ Q<p)
    (hr : ∀ p∈seg i,2≤rat p ∧ rat p≤217/100) :
    let B := seg i
    let S := otherPrimes path n i
    let q' := ∏ t∈S,t
    let J := fun p : ℕ ↦ (Y:ℝ)/((p:ℝ)*(q':ℝ))
    let T := fun p : ℕ ↦ (actualT Q Y P p q' A a).card
    let fiber := B.filter fun p ↦ firstRecord rec a (replace path i p) i (A,Q) n ∧ firstStop shape rec a (replace path i p) n
    (∀ p∈B,jlo≤J p) → (∀ p∈B,J p≤jhi) → 0≤jlo → jhi≤(101/100:ℝ)*jlo →
    (42/100:ℝ)*primeBase P*(∑ p∈B,J p)≤∑ p∈B,(T p:ℝ) →
    (∀ p∈B,(T p:ℝ)≤2*primeBase P*J p) →
    (388/10000:ℝ)*primeBase P*(∑ p∈B,J p) ≤
      (∑ p∈fiber,((nodePopulation Y P (insert p S) a).card:ℝ))-
      ∑ p∈B, (primeBase P*J p)*(2*Real.exp Real.eulerMascheroniConstant*Real.log (rat p-1)/rat p) := by
  dsimp only
  let B := seg i
  let S := otherPrimes path n i
  let J := fun p : ℕ ↦ (Y:ℝ)/((p:ℝ)*((∏ t∈S,t:ℕ):ℝ))
  let T := fun p : ℕ ↦ (actualT Q Y P p (∏ t∈S,t) A a).card
  let G := B.filter (agrees a (A,Q))
  intro hlo hhi hj hratio hm hu
  have hV := (primeBase_pos P).le
  have hG : G⊆B := filter_subset _ _
  have hcount := hrec i (A,Q) hfirst.2.1.1
  have hcard : ((B\G).card:ℝ)=(B.card:ℝ)-(G.card:ℝ) := by
    rw [Finset.card_sdiff_of_subset hG,Nat.cast_sub (Finset.card_le_card hG)]
  have hbad : ((B\G).card:ℝ)≤(6/100:ℝ)*(B.card:ℝ) := by
    change (94/100:ℝ)*(B.card:ℝ)≤(G.card:ℝ) at hcount
    rw [hcard]; linarith only [hcount]
  have hb := StopGroupMargin177.stopping_group_margin B G hG J T (primeBase P)
    jlo jhi hV hlo hhi hj hratio hbad hm hu
  obtain ⟨hs,hf,_,_,_⟩ := actual_path_other_primes seg hfirst hst hQP hp hdis
  have hc := transfer_to_first_stop_nodes (Y:=Y) (P:=P) B S hfirst hst hQ hs hf hB
  have hbound :
      (∑ p∈B,(primeBase P*J p)*(2*Real.exp Real.eulerMascheroniConstant*Real.log (rat p-1)/rat p))
      ≤(26/100:ℝ)*primeBase P*(∑ p∈B,J p) := by
    rw [Finset.mul_sum]; apply sum_le_sum
    intro p hmem
    have hJ : 0≤J p := hj.trans (hlo p hmem)
    have e := mul_le_mul_of_nonneg_left (true_f_le_26 (hr p hmem).1 (hr p hmem).2) (mul_nonneg hV hJ)
    simpa only [mul_comm (26/100:ℝ),mul_assoc] using e
  rw [←hc]
  change (388/10000:ℝ)*primeBase P*(∑ p∈B,J p) ≤ (∑ p∈G,(T p:ℝ))-
    ∑ p∈B, (primeBase P*J p)*(2*Real.exp Real.eulerMascheroniConstant*Real.log (rat p-1)/rat p)
  linarith only [hb,hbound]

/-- The manuscript's even-stop label window directly supplies the range of the
linear-sieve argument; unlike prime populations it depends only on labels. -/
theorem stop_label_ratio {r l : ℝ} (hl : 0<l)
    (hlo : (206/100:ℝ)*l≤r) (hhi : r≤(216/100:ℝ)*l) :
    2≤r/l ∧ r/l≤217/100 := by
  constructor
  · apply (le_div_iff₀ hl).2; linarith only [hl,hlo]
  · apply (div_le_iff₀ hl).2; linarith only [hl,hhi]

/-- The full-bin comparison is stronger than the source's comparison restricted
to conforming primes, since the actual linear-sieve value is nonnegative. -/
theorem drop_outside_fiber (B G : Finset ℕ) (J u : ℕ→ℝ) (V count margin : ℝ)
    (sub : G⊆B) (hV : 0≤V) (hJ : ∀ t∈B,0≤J t) (hu : ∀ t∈B,2≤u t) :
    let ref := fun t ↦ (V*J t)*(2*Real.exp Real.eulerMascheroniConstant*Real.log (u t-1)/u t)
    margin≤count-∑ t∈B,ref t → margin≤count-∑ t∈G,ref t := by
  dsimp only
  let ref := fun t ↦ (V*J t)*(2*Real.exp Real.eulerMascheroniConstant*Real.log (u t-1)/u t)
  intro h
  change margin≤count-∑ t∈B,ref t at h
  change margin≤count-∑ t∈G,ref t
  have hs : (∑ t∈G,ref t)≤∑ t∈B,ref t := by
    apply Finset.sum_le_sum_of_subset_of_nonneg sub
    intro t ht _
    have hx := hu t ht
    have hl := Real.log_nonneg (show 1≤u t-1 by linarith)
    dsimp [ref]
    exact mul_nonneg (mul_nonneg hV (hJ t ht))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hl) (by linarith))
  linarith only [hs,h]

#print axioms drop_outside_fiber
#print axioms stop_label_ratio
#print axioms real_path_margin
end
end DotJac20261227.MorningStopCertifiedPath177









open Finset Filter
open scoped BigOperators Topology Classical
namespace DotJac20261227.MorningStopCertifiedGroup177
open MorningStopBeta177 MorningStopTrace177 MorningStopSemantic177 MorningStopReference177 MorningStopCertifiedPath177
open MorningStopTracking1891 MorningStopScales177 MorningStopGroup177 MorningRecordMesh177
open StopLiftClasses177 StopJointLower177 PrimeNearFull177 OddPrimeProduct177
noncomputable section
set_option maxHeartbeats 1200000

/-- Full nonempty source group in (1965) and its following comparison. The
integer residue populations are summed over *all and only* the actual
first-stop alternatives. The certified record is built from its 94% rule,
not supplied with a lower-bound, uniqueness, or missing-mass oracle. -/
theorem actual_record_group {δ α₁ α₂ α₃ lam : ℝ}
    (hd : 0≤δ) (hd1 : δ<α₁) (h12 : α₁≤α₂) (h23 : α₂<α₃) :
    ∀ᶠ w : ℝ in atTop, ∀ (P Q Y i n : ℕ) (A : ℤ) (a : ℕ→ℤ)
      (path : ℕ→ℕ) (seg : ℕ→Finset ℕ) (eligible : ℕ→Prop) (shape : ℕ→Prop)
      (label : ℕ→ℝ) (x b : ℝ),
      let v := Real.log w
      let p := path i
      let S := otherPrimes path n i
      let q := ∏ t∈S,t
      let F := insert p S
      let R := parameter F label w Y (lam*v)
      let B := primePopulation b (b-x)
      let records := buildRecords seg a (fun j f ↦ eligible j ∧ admissible w (cs w δ) Y f)
      let J := fun t : ℕ ↦ (Y:ℝ)/((t:ℝ)*(q:ℝ))
      let fiber := B.filter fun t ↦ (firstRecord records a (replace path i t) i (A,Q) n ∧
        firstStop shape records a (replace path i t) n) ∧ orderedSelection seg (replace path i t) n
      let ratio := fun t:ℕ ↦ parameter ((range n).image (replace path i t)) label w Y (lam*v)/betaMinus v (replace path i t (n-1))
      0<Y → 0<x → b≤Real.exp w → seg i=B → (∀ t∈seg i,label t=label p) →
      firstRecord records a path i (A,Q) n → firstStop shape records a path n →
      (∀ j<n,(path j).Prime ∧ P≤path j ∧ path j∈seg j) →
      orderedBins seg n →
      path (n-1)=P → n≤⌈100*v⌉₊ →
      (∀ t∈F,v*label t≤Real.log (t:ℝ)) →
      (∀ t∈F,Real.log (t:ℝ)≤v*label t+1/w^20) →
      w^α₁≤label P → label P≤w^α₂ →
      (206/100:ℝ)*label P≤R → R≤(216/100:ℝ)*label P →
      w^α₃≤label p → Real.log x=v*label p →
      1/(2*w^20)≤Real.log b-Real.log x → Real.log b-Real.log x≤1/w^20 →
      let trueCount := ∑ t∈fiber, ((nodePopulation Y (replace path i t (n-1)) ((range n).image (replace path i t)) a).card:ℝ)
      (2988/10000:ℝ)*primeBase P*(∑ t∈B,J t)≤trueCount ∧
      (388/10000:ℝ)*primeBase P*(∑ t∈B,J t)≤
        trueCount-∑ t∈B, (primeBase P*J t)*(2*Real.exp Real.eulerMascheroniConstant*Real.log (ratio t-1)/ratio t) := by
  have hα₁ : 0<α₁ := hd.trans_lt hd1
  obtain ⟨P₀,_,hβ⟩:=eventual_true_stop_ratio
  filter_upwards [eventually_ge_atTop P₀,(tendsto_rpow_atTop hα₁).eventually_ge_atTop (100:ℝ),uniform_record_group (lam:=lam) hd hd1 h12 h23,
    eventual_record_mesh hd hd1 h12 h23,eventual_tagged_bin (lam:=lam) hα₁ h12,
    eventually_ge_atTop (10000:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hwP hl100 hgroup hmesh htag hw hwlog
  intro P Q Y i n A a path seg eligible shape label x b
  dsimp only
  let v:=Real.log w
  let p:=path i
  let S:=otherPrimes path n i
  let q:=∏ t∈S,t
  let F:=insert p S
  let B:=primePopulation b (b-x)
  let G:=B.filter (agrees a (A,Q))
  let records:=buildRecords seg a (fun j f ↦ eligible j ∧ admissible w (cs w δ) Y f)
  let R:=parameter F label w Y (lam*v)
  let J:=fun t:ℕ ↦ (Y:ℝ)/((t:ℝ)*(q:ℝ))
  intro hY hx hbmax hBi hlabel first st hp hord last len lb ub tagL tagU rlo rhi tagp lx dl du
  have iLt := first.1
  have iMem : i∈range n := mem_range.mpr iLt
  have hF : F=(range n).image path := by
    change insert (path i) (((range n).erase i).image path)=(range n).image path
    rw [←Finset.image_insert,Finset.insert_erase iMem]
  have hpF (t : ℕ) (ht : t∈F) : t.Prime ∧ P≤t := by
    rw [hF] at ht
    obtain ⟨j,hj,rfl⟩:=mem_image.mp ht
    exact ⟨(hp j (mem_range.mp hj)).1,(hp j (mem_range.mp hj)).2.1⟩
  have hPF : P∈F := by
    rw [hF,←last]; exact mem_image_of_mem path (mem_range.mpr (by omega))
  have pF : p∈F := mem_insert_self _ _
  have pB : p∈B := by
    change p∈primePopulation b (b-x)
    rw [←hBi]
    exact (hp i iLt).2.2
  have hb : 0<b := by
    by_contra! hn
    have hem : ∀ t∈B, t≤⌊b⌋₊ := fun t ht ↦ Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ht).1)
    have hflo : ⌊b⌋₊=0 := Nat.floor_of_nonpos hn
    have hz := hem p pB; rw [hflo] at hz
    exact (hpF p pF).1.ne_zero (by omega)
  have pm := (mem_primePopulation_iff hb.le).mp pB
  have xple : x≤(p:ℝ) := by have hh:=pm.2.1; change b-(b-x)<(p:ℝ) at hh; linarith
  obtain ⟨⟨_,hgood⟩,hrecord⟩ := buildRecords_sound first.2.1.1
  obtain ⟨hQ,hcop,hQm,hAm⟩ := hgood
  have pprime: P.Prime := (hpF P hPF).1
  obtain ⟨_,hPl,hPu,hLogOne⟩ := htag (label P) P tagL tagU (lb _ hPF) (ub _ hPF)
  have hX : v*w^α₃≤Real.log x := by rw [lx]; exact mul_le_mul_of_nonneg_left tagp (by dsimp [v];linarith)
  obtain ⟨_,hPx,_,hQP,_,_,_,_,_,_⟩ := hmesh P Q Y A x b hQ hY hx hb pprime.pos hPl hPu hX dl du hQm hAm
  obtain ⟨hsep,hbase,hq,hmin,_⟩ := actual_path_other_primes seg first st hQP hp (fun _ hj _ hk hne ↦ orderedBins_disjoint hord hj hk hne)
  have hprod : (∏ t∈F,t)=p*q := by
    change (∏ t∈insert p S,t)=p*(∏ t∈S,t)
    rw [prod_insert (hsep p ((hp i iLt).2.2))]
  have hlen : F.card≤⌈100*v⌉₊ := by rw [hF]; exact (card_image_le.trans (by simpa using len))
  have hG : G⊆B := filter_subset _ _
  have hbad : ((B\G).card:ℝ)≤(6/100:ℝ)*(B.card:ℝ) := by
    rw [hBi] at hrecord
    rw [Finset.card_sdiff_of_subset hG,Nat.cast_sub (Finset.card_le_card hG)]
    change (94/100:ℝ)*(B.card:ℝ)≤(G.card:ℝ) at hrecord
    linarith only [hrecord]
  obtain ⟨_,_,hsum⟩ := hgroup P Q Y q p A a F G label x b pprime hQ hY hq hcop hmin hQm hAm hPF pF
    (fun t ht ↦ (hpF t ht).1.pos) hprod hlen lb ub tagL tagU rlo rhi hx xple pm.2.2 hbmax tagp lx dl du hG hbad
  have hB t (ht : t∈B) : t.Prime ∧ Q<t := by
    obtain ⟨htp,htlo,_⟩ := (mem_primePopulation_iff hb.le).mp ht
    change b-(b-x)<(t:ℝ) at htlo
    have hPt : P≤t := by exact_mod_cast (by linarith : (P:ℝ)≤(t:ℝ))
    exact ⟨htp,hQP.trans_le hPt⟩
  have htrans := transfer_to_first_stop_nodes (Y:=Y) (P:=P) B S first st hQ
    (fun t ht ↦ hsep t (hBi.symm ▸ ht)) hbase hB
  have hlast : n-1≠i := by
    intro e
    have he : p=P := by change path i=P; rw [←e,last]
    have hlt := pm.2.1
    change b-(b-x)<(p:ℝ) at hlt
    rw [he] at hlt
    linarith only [hPx,hlt]
  have hlast' (t : ℕ) : replace path i t (n-1)=P := by simp [replace,hlast,last]
  have hstable (t : ℕ) (ht : t∈B) :
      parameter ((range n).image (replace path i t)) label w Y (lam*v)=R := by
    have ht' : t∈seg i := hBi.symm ▸ ht
    change parameter _ label w Y (lam*v)=parameter (insert p S) label w Y (lam*v)
    rw [selected_after_replace path t iLt,parameter_insert (hsep t ht'),
      parameter_insert (hsep p ((hp i iLt).2.2)),hlabel t ht']
  let u := fun t:ℕ ↦ parameter ((range n).image (replace path i t)) label w Y (lam*v)/betaMinus v (replace path i t (n-1))
  have hweights : (∑ t∈B, (primeBase P*J t)*(2*Real.exp Real.eulerMascheroniConstant*Real.log (u t-1)/u t)) =
      ∑ t∈B, (primeBase P*J t)*(2*Real.exp Real.eulerMascheroniConstant*Real.log (R/betaMinus v P-1)/(R/betaMinus v P)) := by
    apply sum_congr rfl
    intro t ht
    dsimp [u]
    rw [hstable t ht,hlast']
  rw [hweights]
  simp_rw [hlast',selected_after_replace path _ iLt]
  let test := fun t ↦ firstRecord records a (replace path i t) i (A,Q) n ∧
    firstStop shape records a (replace path i t) n
  let count := ∑ t∈B.filter (fun t ↦ test t ∧ orderedSelection seg (replace path i t) n),
    ((nodePopulation Y P (insert t S) a).card:ℝ)
  have hcount : count = ∑ t∈G, ((actualT Q Y P t q A a).card:ℝ) := by
    dsimp only [count]
    calc
      _ = ∑ t∈B.filter test, ((nodePopulation Y P (insert t S) a).card:ℝ) := by
        apply sum_congr ?_ (fun _ _ ↦ rfl)
        ext t
        simp only [mem_filter]
        constructor
        · rintro ⟨hb,ht,_⟩
          exact ⟨hb,ht⟩
        · rintro ⟨hb,ht⟩
          have htbin : t∈seg i := by
            rw [hBi]
            exact hb
          exact ⟨hb,ht,ordered_replace hord (fun j hj ↦ (hp j hj).2.2) htbin⟩
      _ = _ := htrans.symm
  change (2988/10000:ℝ)*primeBase P*(∑ t∈B,J t) ≤ count ∧
    (388/10000:ℝ)*primeBase P*(∑ t∈B,J t) ≤ count-
      ∑ t∈B, (primeBase P*J t)*(2*Real.exp Real.eulerMascheroniConstant*Real.log (R/betaMinus v P-1)/(R/betaMinus v P))
  rw [hcount]
  refine ⟨hsum,?_⟩
  have hlw : Real.log w≤Real.log w*w^α₁ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_rpow (by linarith : 1≤w) hα₁.le) (by linarith : 0≤Real.log w)
  have hPw : w≤(P:ℝ) := (Real.log_le_log_iff (by linarith : 0<w) (by exact_mod_cast pprime.pos)).mp (hlw.trans hPl)
  obtain ⟨hrlo,hrhi⟩ := hβ P v (label P) R (hwP.trans hPw) pprime hwlog (hl100.trans tagL) (lb _ hPF) hLogOne rlo rhi
  have hf := true_f_le_26 hrlo hrhi
  have href : (∑ t∈B,(primeBase P*J t)*(2*Real.exp Real.eulerMascheroniConstant*Real.log (R/betaMinus v P-1)/(R/betaMinus v P))) ≤
      (26/100:ℝ)*primeBase P*(∑ t∈B,J t) := by
    rw [Finset.mul_sum]; apply sum_le_sum
    intro t _
    have pos : 0≤primeBase P*J t := mul_nonneg (primeBase_pos P).le (by dsimp [J];positivity)
    calc
      _ ≤ (primeBase P*J t)*(26/100) := mul_le_mul_of_nonneg_left hf pos
      _ = _ := by ring
  change (388/10000:ℝ)*primeBase P*(∑ t∈B,J t) ≤
    (∑ t∈G,((actualT Q Y P t q A a).card:ℝ))-
    ∑ t∈B, (primeBase P*J t)*(2*Real.exp Real.eulerMascheroniConstant*Real.log (R/betaMinus v P-1)/(R/betaMinus v P))
  change (2988/10000:ℝ)*primeBase P*(∑ t∈B,J t)≤(∑ t∈G,((actualT Q Y P t q A a).card:ℝ)) at hsum
  linarith only [hsum,href]

#print axioms actual_record_group
end
end DotJac20261227.MorningStopCertifiedGroup177







