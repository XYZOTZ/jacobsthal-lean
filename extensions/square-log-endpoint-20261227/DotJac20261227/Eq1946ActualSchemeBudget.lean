import DotJac20261227.Eq1946ActualSchemeFinite
import DotJac20261227.DayRates230

/-! Genuine variable finite test population, the modulus bound (1932),
actual per-(layer,floor x) multiplicity, and the true moment-order budget.
None of the counts is a fixed-population asymptotic. -/
namespace DotJac20261227.Eq1946ActualSchemeBudget
open Finset Filter
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946SmallPrimeBad
open DotJac20261227.Eq1946SmallSourceMeasureGlueDraft DotJac20261227.Eq1946SmallClassApproxDraft
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 9000000

theorem source_rate_log (w : ℝ) (p : ℕ) (hw : 1<w) (hp : 0<p) (hx : 0<x w p) :
    Real.log (p:ℝ)=w/(Real.log w)^12*(Δ w p/(p:ℝ)) := by
  have hv:=Real.log_pos hw
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have he : w^(rate w p)=w/((Real.log w)^13*x w p) := DayRates230.rate_identity hw hx
  unfold Δ
  rw [he]
  unfold x
  field_simp [hv.ne',hp'.ne', (zero_lt_one.trans hw).ne', (show Real.log (p:ℝ)≠0 by
    intro he; unfold x at hx;rw [he,zero_div] at hx;exact (lt_irrefl 0) hx)]

theorem true_scheme_modulus {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∀ᶠ w : ℝ in atTop, ∀ (L : Fin (height w) → Finset ℕ),
      (∀i,L i⊆testP w δ)  → 
      (∀ (i : Fin (height w)) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3)  → 
      ∀H : ℕ, Real.log ((selectedT0 (smallPrimes w) (value L) H*selectedT1 (smallPrimes w) (value L) H:ℕ):ℝ)≤55*w/(Real.log w)^10 := by
  filter_upwards [DayRates230.actual_sampling_rates hδ hδ',eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (6:ℝ)] with w hrates hw hv
  intro L hL hQ H
  have hv0 := Real.log_pos hw
  have hw0 := zero_lt_one.trans hw
  have hRate (p : Coord L) := hrates (value L p) (support_test L w δ hL p)
  have hxp (p : Coord L) : 0<x w (value L p) := (by norm_num : (0:ℝ)<9/10).trans_le (hRate p).2.1
  let hf (p : Coord L) := floor_logx_bounds hw hδ'.le (value L p) (hRate p).2.1 (hRate p).2.2.1
  have hheight : (height w:ℝ)≤8*Real.log w+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hg : (G (Real.log w):ℝ)≤Real.log w+4 := by
    unfold G
    push_cast
    linarith [Nat.ceil_lt_add_one hv0.le]
  have hA : ∀t∈smallPrimes w,t.Prime∧(t:ℝ)≤Real.exp (Real.log w)/(Real.log w)^12 := by
    rw [Real.exp_log hw0]
    exact small_primes_actual w
  have hb := selected_log_budget (Real.log w) hv hheight hg (smallPrimes w) hA (value L)
    (fun p=>(hRate p).1.pos) (value_injective L) (small_large_disjoint L w δ hL)
    (fun p=>Δ w (value L p)/(value L p:ℝ)) (fun p=>div_nonneg (zero_le_one.trans (hRate p).2.2.2.2.2.1.le) (by positivity)) (layer L) (group L w hf)
    (layer_cover L) (fun p=>by rw [Real.exp_log hw0]; exact source_rate_log w (value L p) hw (hRate p).1.pos (hxp p))
    (actual_layer_weight L w hf hQ) H
  simpa only [Real.exp_log hw0] using hb

/-- Actual test labels. There are two W tests per layer incl. root,
while the H labels include every b<t, regardless of whether t was sampled. -/
abbrev WTag (w : ℝ) := Fin (height w+1) × Bool
abbrev HTag (w : ℝ) := Fin (height w) × (ℕ×ℕ)
abbrev Band (w : ℝ) := Fin (height w) × ℕ

def WTags (w : ℝ) : Finset (WTag w) := univ

def Htags (w δ : ℝ) : Finset (HTag w) :=
  ((univ : Finset (Fin (height w))).product ((testP w δ).biUnion (fun t=>(range t).image (fun b=>(t,b))))).filter
    (fun i=>x w i.2.1≤4*(height w:ℝ)+10)

def band (w : ℝ) (i : HTag w) : Band w := (i.1,⌊x w i.2.1⌋₊)
def bands (w : ℝ) : Finset (Band w) := univ.product (range (4*height w+11))
def order (w : ℝ) (i : HTag w) : ℕ := ⌈1000*(x w i.2.1+1)⌉₊

theorem mem_Htags (w δ : ℝ) (i : HTag w) : i∈Htags w δ ↔
    i.2.1∈testP w δ ∧ i.2.2 < i.2.1 ∧ x w i.2.1≤4*(height w:ℝ)+10 := by
  change i∈(((univ : Finset (Fin (height w))) ×ˢ ((testP w δ).biUnion (fun t=>(range t).image (fun b=>(t,b))))).filter
    (fun i=>x w i.2.1≤4*(height w:ℝ)+10)) ↔ _
  rw [mem_filter,mem_product]
  simp only [mem_univ,true_and,mem_biUnion,mem_image,mem_range]
  constructor
  · rintro ⟨⟨t,ht,b,hb,he⟩,hx⟩
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    change t=i.2.1 at he1
    change b=i.2.2 at he2
    exact ⟨he1 ▸ ht,by rw [←he1,←he2]; exact hb,hx⟩
  · rintro ⟨ht,hb,hx⟩
    exact ⟨⟨i.2.1,ht,i.2.2,hb,rfl⟩,hx⟩

theorem actual_band_membership (w δ : ℝ) (i : HTag w) (hi : i∈Htags w δ) : band w i∈bands w := by
  obtain ⟨_,_,hx⟩ := (mem_Htags w δ i).mp hi
  unfold band bands
  apply mem_product.mpr
  refine ⟨mem_univ _,mem_range.mpr ?_⟩
  have hh : ⌊x w i.2.1⌋₊≤4*height w+10 := by
    by_cases h0 : x w i.2.1<0
    · rw [Nat.floor_of_nonpos h0.le]
      omega
    · have hf := Nat.floor_le (le_of_not_gt h0)
      by_contra! hn
      have hcast : ((4*height w+10:ℕ):ℝ)<(⌊x w i.2.1⌋₊:ℝ) := by exact_mod_cast hn
      push_cast at hcast
      linarith only [hcast,hf,hx]
  omega

theorem actual_order_lower (w : ℝ) (i : HTag w) (hx : 0≤x w i.2.1) :
    1000*((band w i).2+1)≤order w i := by
  have hf := Nat.floor_le hx
  have hc := Nat.le_ceil (1000*(x w i.2.1+1))
  unfold band order
  exact_mod_cast (show (1000:ℝ)*((⌊x w i.2.1⌋₊:ℝ)+1)≤(⌈1000*(x w i.2.1+1)⌉₊:ℝ) by linarith)

/-- Exact band-cardinality exponent (no spurious factor h). A fixed
band fixes the layer, and t−1,b inject into a floor(w^(j+1)) square. -/
theorem actual_band_card (w δ : ℝ) (hw : 1<w) (l : Band w) :
    (((Htags w δ).filter (band w ·=l)).card:ℝ)≤w^(2*(l.2+1)) := by
  let S := (Htags w δ).filter (band w ·=l)
  let N : ℕ := ⌊w^(l.2+1)⌋₊
  have hw0:=zero_lt_one.trans hw
  have hv0:=Real.log_pos hw
  have hmem (i : HTag w) (hi : i∈S) : i.1=l.1 ∧ 0 < i.2.1 ∧ i.2.1≤N ∧ i.2.2 < i.2.1 := by
    obtain ⟨hI,hband⟩ := mem_filter.mp hi
    obtain ⟨hp,hb,hx⟩ := (mem_Htags w δ i).mp hI
    have hpr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hBand : ⌊x w i.2.1⌋₊=l.2 := congrArg Prod.snd hband
    have hiX := Nat.lt_floor_add_one (x w i.2.1)
    rw [hBand] at hiX
    have hlog : Real.log (i.2.1:ℝ)<((l.2:ℝ)+1)*Real.log w := (div_lt_iff₀ hv0).mp hiX
    have hP : (i.2.1:ℝ)≤w^(l.2+1) := by
      apply (Real.log_le_log_iff (by exact_mod_cast hpr.pos) (pow_pos hw0 _)).mp
      rw [Real.log_pow]
      push_cast
      linarith
    exact ⟨congrArg Prod.fst hband,hpr.pos,(Nat.le_floor_iff' hpr.ne_zero).mpr hP,hb⟩
  have hcard : S.card≤((range N) ×ˢ (range N)).card := by
    apply card_le_card_of_injOn (fun i : HTag w => (i.2.1-1,i.2.2))
    · intro i hi
      obtain ⟨_,hp,hN,hb⟩ := hmem i hi
      apply mem_product.mpr
      refine ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩
      · change i.2.1-1<N;omega
      · change i.2.2<N;omega
    · intro i hi j hj he
      obtain ⟨hi',hip,_,_⟩ := hmem i hi
      obtain ⟨hj',hjp,_,_⟩ := hmem j hj
      have he1 := congrArg Prod.fst he
      have he2 := congrArg Prod.snd he
      apply Prod.ext (hi'.trans hj'.symm)
      exact Prod.ext (by dsimp at he1;omega) he2
  have hNc : (N:ℝ)≤w^(l.2+1) := Nat.floor_le (by positivity)
  have hcast : (S.card:ℝ)≤(N:ℝ)^2 := by
    rw [card_product,card_range,←pow_two] at hcard
    exact_mod_cast hcard
  calc
    _ ≤ (N:ℝ)^2 := hcast
    _ ≤ (w^(l.2+1))^2 := pow_le_pow_left₀ (by positivity) hNc 2
    _ = _ := by rw [←pow_mul,mul_comm (l.2+1) 2]

def Ntest (w : ℝ) : ℕ := ⌈360000*(Real.log w)^2⌉₊

/-- Original W/H and group budgets at once. Counts depend on w and the
exact actual label type, never on a population frozen before eventually. -/
theorem true_test_budgets (δ : ℝ) : ∀ᶠ w : ℝ in atTop,
    ((WTags w).card:ℝ)≤w^2 ∧ ((bands w).card:ℝ)≤w^2 ∧
    (Ntest w:ℝ)≤400000*(Real.log w)^2 ∧
    (∀i∈WTags w,2*i.1.val≤Ntest w) ∧
    (∀i∈Htags w δ,order w i*i.1.val≤Ntest w) := by
  have hE : ∀ᶠ v : ℝ in atTop, 400*v^2≤Real.exp v := by
    have h := (Real.isLittleO_pow_exp_atTop (n:=2)).bound (by norm_num : (0:ℝ)<1/400)
    filter_upwards [h,eventually_ge_atTop (0:ℝ)] with v h hv
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0≤v^2 by positivity),abs_of_nonneg (Real.exp_pos _).le] at h
    linarith
  filter_upwards [Real.tendsto_log_atTop.eventually hE,Real.tendsto_log_atTop.eventually_ge_atTop (6:ℝ),
    eventually_gt_atTop (1:ℝ)] with w he hv hw
  let v:=Real.log w
  have hv0 : 0<v := by linarith
  have hw0:=zero_lt_one.trans hw
  have hh : (height w:ℝ)≤9*v := by
    have hc := Nat.ceil_lt_add_one (show 0≤8*v by positivity)
    unfold height
    change 6≤v at hv
    linarith only [hc,hv]
  have he' : 400*v^2≤w := by simpa only [Real.exp_log hw0] using he
  have hNlow : 360000*v^2≤(Ntest w:ℝ) := Nat.le_ceil _
  have hNup : (Ntest w:ℝ)<360000*v^2+1 := Nat.ceil_lt_add_one (by positivity)
  have hw2 : w≤w^2 := le_self_pow₀ hw.le (by norm_num)
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold WTags
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    exact (show ((height w:ℝ)+1)*2≤400*v^2 by nlinarith only [hh,hv,sq_nonneg (v-1)]).trans (he'.trans hw2)
  · unfold bands
    change (((univ : Finset (Fin (height w))) ×ˢ range (4*height w+11)).card:ℝ)≤w^2
    rw [card_product,card_univ,Fintype.card_fin,card_range]
    push_cast
    have hm := mul_le_mul_of_nonneg_right hh (show 0≤4*(height w:ℝ)+11 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hh (show 0≤9*v*4 by positivity)
    exact (show (height w:ℝ)*(4*(height w:ℝ)+11)≤400*v^2 by nlinarith only [hm,hm2,hv,sq_nonneg (v-1)]).trans (he'.trans hw2)
  · change (Ntest w:ℝ)≤400000*v^2
    nlinarith only [hNup,hv,sq_nonneg (v-1)]
  · intro i _
    have hi : (i.1.val:ℝ)≤height w := by exact_mod_cast (show i.1.val≤height w from by omega)
    have hh' : 2*(i.1.val:ℝ)≤(Ntest w:ℝ) := by nlinarith only [hi,hh,hNlow,hv,sq_nonneg (v-1)]
    exact_mod_cast hh'
  · intro i hi
    have hm : (i.1.val:ℝ)≤9*v := (by exact_mod_cast i.1.isLt.le : (i.1.val:ℝ)≤height w).trans hh
    obtain ⟨hp,_,hx⟩ := (mem_Htags w δ i).mp hi
    have hx0 : 0≤x w i.2.1 := div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.one_lt.le)) hv0.le
    have hOrd : (order w i:ℝ)≤40000*v := by
      unfold order
      have hc := Nat.ceil_lt_add_one (show 0≤1000*(x w i.2.1+1) by positivity)
      linarith only [hh,hx,hc,hv]
    exact_mod_cast (show (order w i:ℝ)*(i.1.val:ℝ)≤(Ntest w:ℝ) from
      (mul_le_mul hOrd hm (by positivity) (by positivity)).trans (by nlinarith only [hNlow]))

end
end DotJac20261227.Eq1946ActualSchemeBudget