import DotJac20261227.Eq1946SmallPrimeBad


/-! Real selected scheme (§174.1), using distinct union of the sampled
layers, reverse order for descending prime columns, and the actual
floor(log x) bands. No assignment family or group cardinality is assumed
to be abstractly qualified. -/
namespace DotJac20261227.Eq1946ActualSchemeFinite
open Finset Filter

open DotJac20261227.Eq1946SmallPrimeBad DotJac20261227.Eq1946SmallClassApproxDraft
open DotJac20261227.Eq1946SmallSourceMeasureGlueDraft
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Literal source definitions of (1918), definitionally identical to
DayRates230. Kept here without the duplicate old JacobsthalGeneral import
closure, so the actual selected scheme can be checked against the pin. -/
def testP (w δ : ℝ) : Finset ℕ := (Nat.primesLE ⌊w^(w^δ)⌋₊).filter (fun p=>w/(Real.log w)^12<(p:ℝ))
def x (w : ℝ) (p : ℕ) := Real.log (p:ℝ)/Real.log w
def rate (w : ℝ) (p : ℕ) := 1-(13*Real.log (Real.log w)+Real.log (x w p))/Real.log w
def Δ (w : ℝ) (p : ℕ) := (p:ℝ)/w^(rate w p)
def height (w : ℝ) := ⌈8*Real.log w⌉₊
abbrev support {h : ℕ} (L : Fin h→Finset ℕ) := (univ : Finset (Fin h)).biUnion L
abbrev Coord {h : ℕ} (L : Fin h→Finset ℕ) := OrderDual {p // p∈support L}

def value {h : ℕ} (L : Fin h→Finset ℕ) (p : Coord L) : ℕ := p.val

def layer {h : ℕ} (L : Fin h→Finset ℕ) (i : Fin h) : Finset (Coord L) :=
  (univ : Finset (Coord L)).filter (fun p=>value L p∈L i)

theorem value_injective {h : ℕ} (L : Fin h→Finset ℕ) : Function.Injective (value L) := by
  intro p q he
  exact Subtype.ext he

theorem layer_cover {h : ℕ} (L : Fin h→Finset ℕ) (p : Coord L) : ∃i,p∈layer L i := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp p.property
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem support_prime {h : ℕ} (L : Fin h→Finset ℕ) (w δ : ℝ)
    (hL : ∀i,L i⊆testP w δ) (p : Coord L) : (value L p).Prime := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp p.property
  exact (Nat.mem_primesLE.mp (mem_filter.mp (hL i hi)).1).2

theorem support_test {h : ℕ} (L : Fin h→Finset ℕ) (w δ : ℝ)
    (hL : ∀i,L i⊆testP w δ) (p : Coord L) : value L p∈testP w δ := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp p.property
  exact hL i hi

def smallPrimes (w : ℝ) : Finset ℕ := Nat.primesLE ⌊w/(Real.log w)^12⌋₊

theorem small_primes_actual (w : ℝ) (t : ℕ) (ht : t∈smallPrimes w) :
    t.Prime ∧ (t:ℝ)≤w/(Real.log w)^12 := by
  obtain ⟨hlo,hp⟩ := Nat.mem_primesLE.mp ht
  exact ⟨hp,(Nat.le_floor_iff' hp.ne_zero).mp hlo⟩

theorem small_large_disjoint {h : ℕ} (L : Fin h→Finset ℕ) (w δ : ℝ)
    (hL : ∀i,L i⊆testP w δ) : Disjoint (smallPrimes w) ((univ : Finset (Coord L)).image (value L)) := by
  apply Finset.disjoint_left.mpr
  intro t ht hlarge
  obtain ⟨p,_,rfl⟩ := mem_image.mp hlarge
  exact not_lt_of_ge (small_primes_actual w _ ht).2 (mem_filter.mp (support_test L w δ hL p)).2

/-- Actual integer floor group index in [−1,ceil v]. -/
theorem floor_logx_bounds {w δ : ℝ} (hw : 1<w) (hδ : δ≤1) (p : ℕ)
    (hlo : (9/10:ℝ)≤x w p) (hhi : x w p≤w^δ) :
    (-1:ℤ)≤⌊Real.log (x w p)⌋ ∧ ⌊Real.log (x w p)⌋≤(⌈Real.log w⌉₊:ℤ) := by
  have hv : 0<Real.log w := Real.log_pos hw
  have hx : 0<x w p := by linarith
  have he2 : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hel : Real.exp (-1)≤9/10 := by
    rw [Real.exp_neg]
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) he2
    simpa only [one_div] using hh.trans (by norm_num : (1/2:ℝ)≤9/10)
  have hloglo := Real.log_le_log (Real.exp_pos (-1)) (hel.trans hlo)
  rw [Real.log_exp] at hloglo
  have hloghi := Real.log_le_log hx hhi
  rw [Real.log_rpow (zero_lt_one.trans hw)] at hloghi
  have huv : δ*Real.log w≤Real.log w := by nlinarith only [mul_le_mul_of_nonneg_right hδ hv.le]
  refine ⟨Int.le_floor.mpr (by exact_mod_cast hloglo),?_⟩
  have hh := (Int.floor_le (Real.log (x w p))).trans (hloghi.trans (huv.trans (Nat.le_ceil _)))
  exact_mod_cast hh

def G (v : ℝ) : ℕ := ⌈v⌉₊+3

def groupInt (v : ℝ) (z : ℤ) : ℤ := (⌈v⌉₊:ℤ)+1-z

def groupFin (v : ℝ) (z : ℤ) (hlo : (-1:ℤ)≤z) (hhi : z≤(⌈v⌉₊:ℤ)) : Fin (G v) :=
  ⟨(groupInt v z).toNat,by
    unfold groupInt G
    omega⟩

theorem groupFin_val (v : ℝ) (z : ℤ) (hlo : (-1:ℤ)≤z) (hhi : z≤(⌈v⌉₊:ℤ)) :
    ((groupFin v z hlo hhi).val:ℤ)=groupInt v z :=
  Int.toNat_of_nonneg (by unfold groupInt;omega)

theorem groupFin_eq_iff (v : ℝ) (a b : ℤ) (ha : (-1:ℤ)≤a) (ha' : a≤(⌈v⌉₊:ℤ))
    (hb : (-1:ℤ)≤b) (hb' : b≤(⌈v⌉₊:ℤ)) :
    groupFin v a ha ha'=groupFin v b hb hb' ↔ a=b := by
  constructor
  · intro he
    have hh := congrArg (fun f : Fin (G v)=>(f.val:ℤ)) he
    rw [groupFin_val,groupFin_val] at hh
    unfold groupInt at hh
    omega
  · intro he
    subst b
    rfl

/-- Reverse group index, so the true strictly decreasing numeric prime
columns are strictly increasing in Coord and group is monotone. -/
def group {h : ℕ} (L : Fin h→Finset ℕ) (w : ℝ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) (p : Coord L) : Fin (G (Real.log w)) :=
  groupFin (Real.log w) ⌊Real.log (x w (value L p))⌋ (hf p).1 (hf p).2

theorem group_eq_iff {h : ℕ} (L : Fin h→Finset ℕ) (w : ℝ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) (p q : Coord L) :
    group L w hf p=group L w hf q ↔ ⌊Real.log (x w (value L p))⌋=⌊Real.log (x w (value L q))⌋ :=
  groupFin_eq_iff _ _ _ _ _ _ _

theorem actual_group_monotone {h : ℕ} (L : Fin h→Finset ℕ) (w : ℝ) (hw : 1<w)
    (hp : ∀p:Coord L,0<value L p) (hx : ∀p:Coord L,0<x w (value L p))
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) : Monotone (group L w hf) := by
  intro p q hpq
  have hpq' : value L q≤value L p := hpq
  have hxq : x w (value L q)≤x w (value L p) := by
    unfold x
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp q) (by exact_mod_cast hpq')) (Real.log_pos hw).le
  have hh : ⌊Real.log (x w (value L q))⌋≤⌊Real.log (x w (value L p))⌋ :=
    Int.floor_mono (Real.log_le_log (hx q) hxq)
  change (group L w hf p).val≤(group L w hf q).val
  apply Int.ofNat_le.mp
  unfold group
  rw [groupFin_val,groupFin_val]
  unfold groupInt
  omega

/-- The original sampling qualification on real numeric prime layers
implies the exact finite `qualified` layer/group sum. -/
theorem actual_layer_weight {h : ℕ} (L : Fin h→Finset ℕ) (w : ℝ)
    (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ))
    (hQ : ∀ (i : Fin h) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3)
    (i : Fin h) (j : Fin (G (Real.log w))) :
    ∑p∈(layer L i).filter (fun p=>group L w hf p=j),Δ w (value L p)/(value L p:ℝ)≤3 := by
  classical
  let T := (layer L i).filter (fun p=>group L w hf p=j)
  by_cases hT : T.Nonempty
  · obtain ⟨p,hp⟩ := hT
    let z := ⌊Real.log (x w (value L p))⌋
    have hgp : group L w hf p=j := (mem_filter.mp hp).2
    have him : T.image (value L)=(L i).filter (fun t=>⌊Real.log (x w t)⌋=z) := by
      ext t
      rw [mem_image,mem_filter]
      constructor
      · rintro ⟨r,hr,rfl⟩
        have hgr : group L w hf r=j := (mem_filter.mp hr).2
        refine ⟨(mem_filter.mp (mem_filter.mp hr).1).2,?_⟩
        exact (group_eq_iff L w hf r p).mp (hgr.trans hgp.symm)
      · rintro ⟨ht,hz⟩
        let r : Coord L := ⟨t,mem_biUnion.mpr ⟨i,mem_univ _,ht⟩⟩
        have hgr : group L w hf r=group L w hf p := (group_eq_iff L w hf r p).mpr hz
        exact ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,hgr.trans hgp⟩,rfl⟩
    change ∑p∈T,Δ w (value L p)/(value L p:ℝ)≤3
    rw [←Finset.sum_image (f:=fun t=>Δ w t/(t:ℝ)) (fun p _ r _ he=>value_injective L he),him]
    exact hQ i z
  · change ∑p∈T,Δ w (value L p)/(value L p:ℝ)≤3
    rw [not_nonempty_iff_eq_empty.mp hT,sum_empty]
    norm_num

end
end DotJac20261227.Eq1946ActualSchemeFinite
