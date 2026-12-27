import DotJac20261227.Eq1946ActualSchemeFinite
import DotJac20261227.Eq232RatesGeometry
import DotJac20261227.DayCanonicalActualRetention230

/-! Genuine (1933), (1934) finite selected columns of the actual retained
canonical tree. Their descending prime order is certified from Walk,
not inserted as a new filtering or probability hypothesis. -/
namespace DotJac20261227.Eq1946ActualSchemeTests
open Finset Filter
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq232IndependentDensity
open DotJac20261227.DayCanonicalActualRetention230 DotJac20261227.DayCanonicalRetention230
open DotJac20261227.Eq232RatesGeometry DotJac20261227.Eq1944Integrated
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 10000000

/-- Every actual walk is strictly decreasing in the primes. -/
theorem walk_decreasing {P:Finset ℕ} {β c:ℕ → ℝ} {R B g A v:ℝ} {h:ℕ} {e₀:Bool}
    {I:List ℕ} {r b C:ℝ} {e:Bool} (path:Walk P β c R B g A v h e₀ I r b C e) :
    I.Pairwise (fun p q => q<p) := by
  induction path with
  | root => simp
  | @step I r b C e p hpath hm ht hp hord hkeep ih =>
    exact List.pairwise_append.mpr ⟨ih,by simp,by simpa using hord⟩

def numList {h m : ℕ} (L : Fin h → Finset ℕ) (f : Fin m → Coord L) : List ℕ :=
  List.ofFn (fun i=>value L (f i))

theorem numList_strict {h m : ℕ} (L : Fin h → Finset ℕ) (f : Fin m → Coord L)
    (hf : (numList L f).Pairwise (fun p q=>q<p)) : StrictMono f := by
  intro i j hij
  have hg := (List.pairwise_iff_getElem.mp hf) (i:=i.val) (j:=j.val)
    (by simp [numList]) (by simp [numList]) (show i.val<j.val from hij)
  change value L (f j)<value L (f i)
  simpa [numList] using hg

theorem numList_product {h m : ℕ} (L : Fin h → Finset ℕ) (f : Fin m → Coord L)
    (hf : StrictMono f) (d : ℕ → ℝ) : (∏p∈col f,d (value L p))=((numList L f).map d).prod := by
  calc
    _ = ∏i:Fin m,d (value L (f i)) := by
      unfold col
      exact Finset.prod_image (f:=fun p=>d (value L p)) (hf.injective.injOn)
    _ = _ := by rw [numList,List.map_ofFn,List.prod_ofFn]; rfl

/-- Exact source selected-column family. No other predicate (including
independent assignment or overlap quality) has been imposed on it. -/
def columns {h : ℕ} (L : Fin h → Finset ℕ) (w : ℝ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ))
    (m : ℕ) (hm : m≤h) (R : List ℕ → Prop) : Columns (P:=Coord L) (G (Real.log w)) where
  depth:=m
  family:=(univ : Finset (Fin m → Coord L)).filter (fun f=>R (numList L f) ∧ ∀i,value L (f i)∈L ⟨i.val,i.isLt.trans_le hm⟩)
  layer:=fun i=>layer L ⟨i.val,i.isLt.trans_le hm⟩
  group:=group L w hf

/-- Both ways, the columns are exactly the original retained and sampled
lists, with an order-reversed index preserving the actual numeric order. -/
theorem mem_columns {h m : ℕ} (L : Fin h → Finset ℕ) (w : ℝ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ))
    (hm : m≤h) (R : List ℕ → Prop) (f : Fin m → Coord L) :
    f∈(columns L w hf m hm R).family ↔ R (numList L f) ∧
      ∀i,value L (f i)∈L ⟨i.val,i.isLt.trans_le hm⟩ := by
  change f∈(univ : Finset (Fin m → Coord L)).filter (fun f=>R (numList L f) ∧ ∀i,value L (f i)∈L ⟨i.val,i.isLt.trans_le hm⟩) ↔ _
  exact ⟨fun hh=>(mem_filter.mp hh).2,fun hh=>mem_filter.mpr ⟨mem_univ _,hh⟩⟩

theorem columns_qualified {h m : ℕ} (L : Fin h → Finset ℕ) (w δ : ℝ)
    (hw : 1<w) (hm : m≤h) (hdepth : (h:ℝ)≤8*Real.log w+1)
    (hL : ∀i,L i⊆testP w δ)
    (hx : ∀p:Coord L,0<x w (value L p))
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ))
    (hQ : ∀ (i : Fin h) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3)
    (R : List ℕ → Prop) (hR : ∀I,R I → I.Pairwise (fun p q=>q<p)) :
    qualified (columns L w hf m hm R) (Real.log w) (value L) (Δ w ∘ value L) := by
  unfold qualified
  refine ⟨(by exact_mod_cast hm : (m:ℝ)≤h).trans hdepth,actual_group_monotone L w hw (fun p=>(support_prime L w δ hL p).pos) hx hf,?_,?_⟩
  · intro f hmem
    obtain ⟨hr,hsel⟩ := (mem_columns L w hf hm R f).mp hmem
    exact ⟨numList_strict L f (hR _ hr),fun i=>mem_filter.mpr ⟨mem_univ _,hsel i⟩⟩
  · intro i j
    exact actual_layer_weight L w hf hQ ⟨i.val,i.isLt.trans_le hm⟩ j

/-- Root-to-column retained list and its literal subset of first truncated
states. Each term is an actual state of the manuscript's finite walk. -/
def isW (w δ R lam : ℝ) (e₀ trunc : Bool) (I : List ℕ) : Prop :=
  ∃r b C e, ActualWalk w δ R lam e₀ I r b C e ∧
    (trunc=true → I.length=DayCanonicalActualRetention230.height w ∨ (r≤10*Real.log w ∧ C<lam*Real.log w+2*parameterA w))

/-- Exact predecessor family in (1934), with t the original actual next
prime. Its numerator includes all retained predecessor columns, not only
truncated leaves or those surviving the small primes. -/
def canExtend (w δ R lam : ℝ) (e₀ : Bool) (t : ℕ) (I : List ℕ) : Prop :=
  ∃r b C e, ActualWalk w δ R lam e₀ I r b C e ∧
    I.length<DayCanonicalActualRetention230.height w ∧
    ¬(r≤10*Real.log w ∧ C<lam*Real.log w+2*parameterA w) ∧ t∈testP w δ ∧
    (∀p∈I,t<p) ∧ (e=true∨3*MorningBetaMesh170.betaMinus w t<r)

theorem isW_decreasing (w δ R lam : ℝ) (e₀ trunc : Bool) (I : List ℕ)
    (hi : isW w δ R lam e₀ trunc I) : I.Pairwise (fun p q=>q<p) := by
  obtain ⟨r,b,C,e,hw,_⟩ := hi
  exact walk_decreasing hw

theorem extend_decreasing (w δ R lam : ℝ) (e₀ : Bool) (t : ℕ) (I : List ℕ)
    (hi : canExtend w δ R lam e₀ t I) : I.Pairwise (fun p q=>q<p) := by
  obtain ⟨r,b,C,e,hw,_⟩ := hi
  exact walk_decreasing hw

/-- A genuine W test, including both all-retained and first-truncated
variants. The empty column requires only the true (1917) root budget. -/
theorem actual_W_geometry {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) :
    ∀ᶠ w : ℝ in atTop, ∀ (R : ℝ) (J : ℕ) (e₀ : Bool), 0<J  → 
      R-lam*Real.log w-1≤Real.log J/Real.log w  → 
      (if e₀ then 2*cutoffBeta w δ≤R else cutoffBeta w δ≤R)  → 
      1≤(J:ℝ)*Real.exp (-(Real.log w*parameterA w/2))  → 
      ∀ (L : Fin (DayCanonicalActualRetention230.height w) → Finset ℕ),
      (∀i,L i⊆testP w δ)  → 
      (∀ (i : Fin (DayCanonicalActualRetention230.height w)) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3)  → 
      ∀ (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
        ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) (m : ℕ) (hm : m≤DayCanonicalActualRetention230.height w) (trunc : Bool),
      qualified (columns L w hf m hm (isW w δ R lam e₀ trunc)) (Real.log w) (value L) (Δ w ∘ value L) ∧
      Wgeometry (columns L w hf m hm (isW w δ R lam e₀ trunc)) (Real.log w) J (value L) (Δ w ∘ value L) := by
  filter_upwards [actual_retained_product_bound hδ hδ' hlam,DayRates230.actual_sampling_rates hδ hδ',
    eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (2:ℝ)] with w hret hrates hw hv
  intro R J e₀ hJ hJlog hB hEmpty L hL hQ hf m hm trunc
  have hv0 : 0<Real.log w := Real.log_pos hw
  have hvlog : 0<Real.log (Real.log w) := Real.log_pos (by linarith)
  have hheight : (DayCanonicalActualRetention230.height w:ℝ)≤8*Real.log w+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hRate (p : Coord L) := hrates (value L p) (support_test L w δ hL p)
  have hx (p : Coord L) : 0<x w (value L p) := (by norm_num : (0:ℝ)<9/10).trans_le (hRate p).2.1
  let D := columns L w hf m hm (isW w δ R lam e₀ trunc)
  have hqual : qualified D (Real.log w) (value L) (Δ w ∘ value L) :=
    columns_qualified L w δ hw hm hheight hL hx hf hQ _ (isW_decreasing w δ R lam e₀ trunc)
  have hwalkprod (I : List ℕ) (r b C : ℝ) (e : Bool) (hwalk : ActualWalk w δ R lam e₀ I r b C e) :
      (I.map (Δ w)).prod≤(J:ℝ)*Real.exp (-(Real.log w*parameterA w/2)) := by
    cases hwalk with
    | root => simpa using hEmpty
    | @step I r b C e p hpath hlen hnot hp hord hkeep =>
      have hh := hret R J e₀ (by exact_mod_cast hJ) hJlog hB I r b C e p hpath hlen hnot hp hord hkeep
      have hxp : 0≤DayRates230.x w p := (by norm_num : (0:ℝ)≤9/10).trans (hrates p hp).2.1
      apply hh.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hv0.le hxp])
  have hprod (f : Fin D.depth → Coord L) (hmem : f∈D.family) : ∏p∈col f,Δ w (value L p)≤
      (J:ℝ)*Real.exp (-(Real.log w*parameterA w/2)) := by
    have hmono := (hqual.2.2.1 f hmem).1
    rw [numList_product L f hmono]
    obtain ⟨r,b,C,e,hwalk,_⟩ := ((mem_columns L w hf hm _ f).mp hmem).1
    exact hwalkprod _ _ _ _ _ hwalk
  refine ⟨hqual,?_,hprod⟩
  apply low_overlap_geometry (Real.log w) hv0 hvlog J D.family (value L)
    (fun p=>(hRate p).1.pos) (Δ w ∘ value L) (rate w ∘ value L)
    (fun p=>(hRate p).2.2.2.2.2.1.le) (fun p=>(hRate p).2.2.2.2.1.le)
  · intro p
    have hh := (hRate p).2.2.2.2.2.2.1
    change (value L p:ℝ)=DayRates230.Δ w (value L p)*Real.exp (Real.log w*DayRates230.rate w (value L p))
    rwa [Real.rpow_def_of_pos (zero_lt_one.trans hw)] at hh
  · exact hprod

/-- The real next-layer H test. The actual extra prime must be smaller
than every predecessor and the (1921) product bound is inherited from
the true child, not from a simulated independent sample. -/
def actualH {h : ℕ} (L : Fin h → Finset ℕ) (w δ R lam : ℝ) (e₀ : Bool)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ))
    (m : ℕ) (hm : m≤h) (t b : ℕ) : HTest (P:=Coord L) (G (Real.log w)) where
  D:=columns L w hf m hm (canExtend w δ R lam e₀ t)
  t:=t
  b:=b
  x:=x w t
  order:=⌈1000*(x w t+1)⌉₊
  extra:=Δ w t

def Hfields {P : Type*} [Fintype P] [LinearOrder P] {G : ℕ} (Hj : HTest (P:=P) G) (v b0 : ℝ) (J : ℕ) (q : P → ℕ) (d : P → ℝ) : Prop :=
  0≤Hj.x ∧ (Hj.order:ℝ)≤1000*(Hj.x+1)+1 ∧ 0<Hj.t ∧
    (∀f∈Hj.D.family,∀p∈col f,Hj.t.Coprime (q p)) ∧ 0≤Hj.extra ∧
    Hj.extra/(Hj.t:ℝ)≤Real.exp (-b0*v) ∧
    ∀f∈Hj.D.family,Hj.extra*(∏p∈col f,d p)≤
      (J:ℝ)*Real.exp (-v*(v/Real.sqrt (Real.log v))/2-(2:ℝ)/5*v*Hj.x)

theorem actual_H_fields {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) :
    ∀ᶠ w : ℝ in atTop, ∀ (R : ℝ) (J : ℕ) (e₀ : Bool), 0<J  → 
      R-lam*Real.log w-1≤Real.log J/Real.log w  → 
      (if e₀ then 2*cutoffBeta w δ≤R else cutoffBeta w δ≤R)  → 
      ∀ (L : Fin (DayCanonicalActualRetention230.height w) → Finset ℕ),
      (∀i,L i⊆testP w δ)  → 
      (∀ (i : Fin (DayCanonicalActualRetention230.height w)) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3)  → 
      ∀ (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
        ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) (m : ℕ) (hm : m≤DayCanonicalActualRetention230.height w) (t b : ℕ),
      t∈testP w δ → 
      qualified (actualH L w δ R lam e₀ hf m hm t b).D (Real.log w) (value L) (Δ w ∘ value L) ∧
      Hfields (actualH L w δ R lam e₀ hf m hm t b) (Real.log w) ((1-δ)/2) J (value L) (Δ w ∘ value L) := by
  filter_upwards [actual_retained_product_bound hδ hδ' hlam,DayRates230.actual_sampling_rates hδ hδ',
    eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (2:ℝ)] with w hret hrates hw hv
  intro R J e₀ hJ hJlog hB L hL hQ hf m hm t b ht
  have hv0 : 0<Real.log w := Real.log_pos hw
  have hheight : (DayCanonicalActualRetention230.height w:ℝ)≤8*Real.log w+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hRate (p : Coord L) := hrates (value L p) (support_test L w δ hL p)
  have hx (p : Coord L) : 0<x w (value L p) := (by norm_num : (0:ℝ)<9/10).trans_le (hRate p).2.1
  let H := actualH L w δ R lam e₀ hf m hm t b
  have hqual : qualified H.D (Real.log w) (value L) (Δ w ∘ value L) :=
    columns_qualified L w δ hw hm hheight hL hx hf hQ _ (extend_decreasing w δ R lam e₀ t)
  have htRate := hrates t ht
  have hxt : 0≤x w t := (by norm_num : (0:ℝ)≤9/10).trans htRate.2.1
  have htextra : 0≤Δ w t := zero_le_one.trans htRate.2.2.2.2.2.1.le
  refine ⟨hqual,hxt,(Nat.ceil_lt_add_one (by positivity)).le,htRate.1.pos,?_,htextra,htRate.2.2.2.2.2.2.2.1,?_⟩
  · intro f hfmem p hp
    obtain ⟨hr,_⟩ := (mem_columns L w hf hm _ f).mp hfmem
    obtain ⟨r,b,C,e,hwalk,hlen,hnot,ht',hord,hkeep⟩ := hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    have hp' : value L (f i)∈numList L f := by simp [numList]
    exact (Nat.coprime_primes htRate.1 (hRate (f i)).1).mpr (hord _ hp').ne
  · intro f hfmem
    have hmono := (hqual.2.2.1 f hfmem).1
    change Δ w t*(∏p∈col f,(Δ w ∘ value L) p)≤_
    rw [show (∏p∈col f,(Δ w ∘ value L) p)=((numList L f).map (Δ w)).prod from numList_product L f hmono (Δ w)]
    obtain ⟨hr,_⟩ := (mem_columns L w hf hm _ f).mp hfmem
    obtain ⟨r,b,C,e,hwalk,hlen,hnot,ht',hord,hkeep⟩ := hr
    have hh := hret R J e₀ (by exact_mod_cast hJ) hJlog hB (numList L f) r b C e t hwalk hlen hnot ht' hord hkeep
    simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,mul_one] at hh
    change DayRates230.Δ w t * (List.map (DayRates230.Δ w) (numList L f)).prod≤
      (J:ℝ)*Real.exp (-Real.log w*(Real.log w/Real.sqrt (Real.log (Real.log w)))/2-(2:ℝ)/5*Real.log w*DayRates230.x w t)
    rw [mul_comm (DayRates230.Δ w t)]
    refine hh.trans_eq ?_
    congr 1
    unfold parameterA
    congr 1
    ring

theorem actual_H_geometry {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) :
    ∀ᶠ w : ℝ in atTop, ∀ (R : ℝ) (J : ℕ) (e₀ : Bool), 0<J  → 
      R-lam*Real.log w-1≤Real.log J/Real.log w  → 
      (if e₀ then 2*cutoffBeta w δ≤R else cutoffBeta w δ≤R)  → 
      ∀ (L : Fin (DayCanonicalActualRetention230.height w) → Finset ℕ),
      (∀i,L i⊆testP w δ)  → 
      (∀ (i : Fin (DayCanonicalActualRetention230.height w)) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3)  → 
      ∀ (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
        ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) (m : ℕ) (hm : m≤DayCanonicalActualRetention230.height w) (t b : ℕ),
      t∈testP w δ  →  x w t≤4*(8*Real.log w+1)+10  → 
      qualified (actualH L w δ R lam e₀ hf m hm t b).D (Real.log w) (value L) (Δ w ∘ value L) ∧
      Hgeometry (actualH L w δ R lam e₀ hf m hm t b) (Real.log w) ((1-δ)/2) J (value L) (Δ w ∘ value L) := by
  filter_upwards [actual_H_fields hδ hδ' hlam] with w h
  intro R J e₀ hJ hJlog hB L hL hQ hf m hm t b ht hsmall
  obtain ⟨hqual,hx,hord,htp,hcop,hex,htr,hprod⟩ := h R J e₀ hJ hJlog hB L hL hQ hf m hm t b ht
  exact ⟨hqual,hx,hsmall,hord,htp,hcop,hex,htr,hprod⟩

end
end DotJac20261227.Eq1946ActualSchemeTests