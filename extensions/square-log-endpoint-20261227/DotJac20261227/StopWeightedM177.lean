import DotJac20261227.StopGeometry177
import DotJac20261227.SharpSmoothMass177
import DotJac20261227.PrimeSieveActualLower177

namespace DotJac20261227.StopWeightedM177
open Finset Filter
open scoped BigOperators Topology Classical
open StopGeometry177 SharpSmoothMass177
open OAI.Erdos970.EulerWeightedLower
noncomputable section

/-- Actual integer images of the retained prime components. -/
def signedM (L R e : ℝ) (d : ℕ) : Finset ℤ :=
  ((posPrimes L R e d).image (fun p ↦ ((d*p:ℕ):ℤ))) ∪
  ((negPrimes L R e d).image (fun p ↦ -((d*p:ℕ):ℤ)))

theorem component_prime {lo hi e : ℝ} {d p : ℕ}
    (hp : p∈componentPrimes lo hi e d) : p.Prime := by
  unfold componentPrimes at hp
  split_ifs at hp
  · exact (mem_filter.mp hp).2.2
  · simp at hp

/-- The two signed images are disjoint, and each is injective, so
the sum of the actual prime component cardinalities is exactly the
cardinality of the retained integer population. -/
theorem signed_card (L R e : ℝ) {d : ℕ} (hd : 0<d) :
    (signedM L R e d).card=(posPrimes L R e d).card+(negPrimes L R e d).card := by
  unfold signedM
  have hdis : Disjoint
    ((posPrimes L R e d).image (fun p ↦ ((d*p:ℕ):ℤ)))
    ((negPrimes L R e d).image (fun p ↦ -((d*p:ℕ):ℤ))) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨p,hp,hpz⟩ := mem_image.mp hz
    obtain ⟨q,hq,hqz⟩ := mem_image.mp hz'
    have hp' : p.Prime := component_prime hp
    have hq' : q.Prime := component_prime hq
    have hzpos : 0<((d*p:ℕ):ℤ) := by exact_mod_cast Nat.mul_pos hd hp'.pos
    have hzneg : 0<((d*q:ℕ):ℤ) := by exact_mod_cast Nat.mul_pos hd hq'.pos
    rw [hpz] at hzpos
    omega
  rw [card_union_of_disjoint hdis]
  have hinj : Function.Injective (fun p : ℕ ↦ ((d*p:ℕ):ℤ)) := by
    intro p q he
    change ((d*p:ℕ):ℤ)=((d*q:ℕ):ℤ) at he
    have hn : d*p=d*q := by exact_mod_cast he
    exact mul_left_cancel₀ hd.ne' hn
  have hinj' : Function.Injective (fun p : ℕ ↦ -((d*p:ℕ):ℤ)) := by
    intro p q he
    apply hinj
    exact neg_inj.mp he
  rw [card_image_of_injective _ hinj,card_image_of_injective _ hinj']

/-- Every actual signed m belongs to the open original intersection;
its absolute value equals d times a prime >P. -/
theorem signedM_sound {L R e P : ℝ} {d : ℕ} {m : ℤ}
    (hd : 0<d) (he : 0<e) (hcut : P<e/(d:ℝ))
    (hm : m∈signedM L R e d) :
    L<(m:ℝ) ∧ (m:ℝ)<R ∧ ∃ p : ℕ,p.Prime ∧ P<(p:ℝ) ∧ m.natAbs=d*p := by
  unfold signedM at hm
  rcases mem_union.mp hm with hp | hn
  · obtain ⟨p,hpMem,rfl⟩ := mem_image.mp hp
    obtain ⟨hprime,hpl,hL,hR⟩ := pos_prime_sound hd he hcut hpMem
    refine ⟨?_,?_,p,hprime,hpl,by rfl⟩
    · exact_mod_cast hL
    · exact_mod_cast hR
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hprime,hpl,hL,hR⟩ := neg_prime_sound hd he hcut hp
    refine ⟨?_,?_,p,hprime,hpl,?_⟩
    · simpa only [Int.cast_neg,Int.cast_natCast] using hL
    · simpa only [Int.cast_neg,Int.cast_natCast] using hR
    · exact (Int.natAbs_neg ((d*p:ℕ):ℤ)).trans rfl

/-- True distinct smooth divisors below P index disjoint integer
populations, not just disjoint prime representations. -/
theorem signedM_disjoint {L R e P : ℝ} {d d' : ℕ}
    (hd : 0<d) (hd' : 0<d') (hdd : d≠d')
    (hds : (d:ℝ)<P) (hd's : (d':ℝ)<P) (he : 0<e)
    (hcut : P<e/(d:ℝ)) (hcut' : P<e/(d':ℝ)) :
    Disjoint (signedM L R e d) (signedM L R e d') := by
  apply disjoint_left.mpr
  intro m hm hm'
  obtain ⟨_,_,p,hp,hpl,heq⟩ := signedM_sound hd he hcut hm
  obtain ⟨_,_,p',hp',hp'l,heq'⟩ := signedM_sound hd' he hcut' hm'
  exact hdd (unique_divisor_prime hd hd' hp hp' hds hd's hpl hp'l (heq.symm.trans heq')).1

theorem actual_paperWeight_nonneg (E : Finset ℕ) (hE : ∀ p∈E,p.Prime) (d : ℕ) :
    0 ≤ paperWeight E d := by
  unfold paperWeight
  apply prod_nonneg
  intro p hp
  have hh := (PrimeSieveActualLower177.local_density_bounds (hE p (mem_filter.mp hp).1)).2
  exact sub_nonneg.mpr (by simpa only [PrimeSieveActualLower177.unitHitDensity,one_div] using hh)

/-- Exact weighted summation into the ORIGINAL weightedSmallSum.
No extra independent distribution or averaged lower-density premise. -/
theorem weighted_count_transfer (E : Finset ℕ) (hE : ∀ p∈E,p.Prime)
    (N : ℕ) (L R e c : ℝ)
    (hcount : ∀ d∈supportedIntegers E N,c/(d:ℝ)≤((signedM L R e d).card:ℝ)) :
    c*weightedSmallSum E N≤
      ∑ d∈supportedIntegers E N,paperWeight E d*((signedM L R e d).card:ℝ) := by
  unfold weightedSmallSum
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  calc
    _ = paperWeight E d*(c/(d:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcount d hd) (actual_paperWeight_nonneg E hE d)

/-- Actual lower weighted retained-m total at cutoff floor(P^a), for
all original E⊆primesThrough P. It integrates the genuine prime count,
integer sign images, exact weight summation and the *proved* sharp A24.
Only source interval geometry remains: endpoint bounds, relative width,
and large enough e/d for every d≤P^a. -/
theorem uniform_weighted_signed_lower {α ε δ : ℝ}
    (hα : 0<α) (hα1 : α<1) (hε : 0<ε) (hδ : 0<δ) (hδ1 : δ≤1) :
    ∀ᶠ P : ℝ in atTop, ∀ (E : Finset ℕ) (L R e B s : ℝ),
      E⊆primesThrough P → 0<e → 6*e≤R-L →
      max R (-L)≤B → 0<B → 0<s → B≤P^s →
      P^(α+1)<e → P^(-(1/100):ℝ)≤e/B →
      ((1-δ)*(R-L-6*e)/(s*Real.log P))*
        (Real.exp (-Real.eulerMascheroniConstant)*(α-ε)) ≤
      ∑ d∈supportedIntegers E ⌊P^α⌋₊,
        paperWeight E d*((signedM L R e d).card:ℝ) := by
  obtain ⟨P₀,hP₀,hgeom⟩ := uniform_signed_count hδ hδ1
  filter_upwards [eventually_ge_atTop P₀,weightedSmallSum_sharp_uniform hα hα1.le hε]
    with P hP hmass
  intro E L R e B s hE he hI hmax hB hs hBP hlarge hratio
  have hP1 : 1<P := by linarith
  have hP0 : 0<P := by linarith
  let c := (1-δ)*(R-L-6*e)/(s*Real.log P)
  have hc : 0≤c := div_nonneg
    (mul_nonneg (sub_nonneg.mpr hδ1) (sub_nonneg.mpr hI))
    (mul_nonneg hs.le (Real.log_nonneg hP1.le))
  have hcount (d : ℕ) (hd : d∈supportedIntegers E ⌊P^α⌋₊) :
      c/(d:ℝ)≤((signedM L R e d).card:ℝ) := by
    have hdi := mem_Icc.mp (mem_filter.mp hd).1
    have hdpos : 0<d := hdi.1
    have hd0 : 0<(d:ℝ) := by exact_mod_cast hdpos
    have hdP : (d:ℝ)≤P^α :=
      (Nat.cast_le.mpr hdi.2).trans (Nat.floor_le (Real.rpow_nonneg hP0.le _))
    have hcut : P<e/(d:ℝ) := by
      apply (lt_div_iff₀ hd0).mpr
      calc
        P*(d:ℝ)≤P*P^α := mul_le_mul_of_nonneg_left hdP hP0.le
        _ = P^α * P^(1:ℝ) := by rw [Real.rpow_one,mul_comm]
        _ = P^(α+1) := by rw [←Real.rpow_add hP0]
        _ < e := hlarge
    have hh := hgeom P hP L R e B s d hdpos he (by linarith)
      hmax hB hs hBP hcut hratio
    rw [signed_card L R e hdpos,Nat.cast_add]
    convert hh using 1
    unfold c
    field_simp [hd0.ne',hs.ne',(Real.log_pos hP1).ne']
  have htransfer := weighted_count_transfer E (fun p hp ↦ primesThrough_prime (hE hp))
    ⌊P^α⌋₊ L R e c hcount
  exact (mul_le_mul_of_nonneg_left (hmass E hE) hc).trans htransfer

#print axioms signed_card
#print axioms signedM_sound
#print axioms signedM_disjoint
#print axioms weighted_count_transfer
#print axioms uniform_weighted_signed_lower
end
end DotJac20261227.StopWeightedM177
