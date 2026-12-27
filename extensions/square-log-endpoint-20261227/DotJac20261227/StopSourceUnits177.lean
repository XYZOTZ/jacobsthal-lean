import DotJac20261227.StopWeightedM177
import Mathlib

open Finset
open scoped BigOperators Classical
namespace DotJac20261227.StopSourceUnits177
open StopWeightedM177 OAI.Erdos970.EulerWeightedLower
noncomputable section

/-- The literal original residue sets: nonconforming small primes not
 dividing Q, and conforming small primes not dividing Q. -/
def nonconforming (P Q : ℕ) (A : ℤ) (a : ℕ→ℤ) : Finset ℕ :=
  (range P).filter fun t ↦ t.Prime ∧ ¬t∣Q ∧ (Q:ZMod t)*(a t:ZMod t)-(A:ZMod t)≠0

def conforming (P Q : ℕ) (A : ℤ) (a : ℕ→ℤ) : Finset ℕ :=
  (range P).filter fun t ↦ t.Prime ∧ ¬t∣Q ∧ (Q:ZMod t)*(a t:ZMod t)-(A:ZMod t)=0

lemma nonconforming_spec {P Q t : ℕ} {A : ℤ} {a : ℕ→ℤ} (ht : t∈nonconforming P Q A a) :
    t.Prime ∧ t<P ∧ Q.Coprime t ∧ (Q:ZMod t)*(a t:ZMod t)-(A:ZMod t)≠0 := by
  obtain ⟨hlt,hp,hnd,hne⟩ := mem_filter.mp ht
  exact ⟨hp,mem_range.mp hlt,((hp.coprime_iff_not_dvd).mpr hnd).symm,hne⟩
lemma conforming_spec {P Q t : ℕ} {A : ℤ} {a : ℕ→ℤ} (ht : t∈conforming P Q A a) :
    t.Prime ∧ t<P ∧ Q.Coprime t ∧ (Q:ZMod t)*(a t:ZMod t)-(A:ZMod t)=0 := by
  obtain ⟨hlt,hp,hnd,heq⟩ := mem_filter.mp ht
  exact ⟨hp,mem_range.mp hlt,((hp.coprime_iff_not_dvd).mpr hnd).symm,heq⟩
lemma small_prime_cover {P Q t : ℕ} {A : ℤ} {a : ℕ→ℤ} (hQ : 0<Q) (ht : t.Prime) (hlt : t<P) :
    t∈Q.primeFactors ∨ t∈nonconforming P Q A a ∨ t∈conforming P Q A a := by
  by_cases hdiv : t∣Q
  · exact Or.inl (Nat.mem_primeFactors.mpr ⟨ht,hdiv,hQ.ne'⟩)
  · by_cases hc : (Q:ZMod t)*(a t:ZMod t)-(A:ZMod t)=0
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_range.mpr hlt,ht,hdiv,hc⟩))
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_range.mpr hlt,ht,hdiv,hc⟩))
lemma conforming_disjoint_nonconforming (P Q : ℕ) (A : ℤ) (a : ℕ→ℤ) :
    Disjoint (conforming P Q A a) (nonconforming P Q A a) := by
  apply disjoint_left.mpr
  intro t ht ht'
  exact (nonconforming_spec ht').2.2.2 (conforming_spec ht).2.2.2

lemma isUnit_intCast_of_natAbs_coprime {z : ℤ} {Q : ℕ} (hc : z.natAbs.Coprime Q) :
    IsUnit (z:ZMod Q) := by
  cases z with
  | ofNat n =>
    change IsUnit ((n:ℤ):ZMod Q)
    rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime n Q).mpr hc
  | negSucc n =>
    have hu : IsUnit ((n+1:ℕ):ZMod Q) := (ZMod.isUnit_iff_coprime _ _).mpr hc
    simpa only [Int.cast_negSucc,Nat.cast_add,Nat.cast_one] using hu.neg

lemma intCast_zero_of_natAbs_dvd {z : ℤ} {t : ℕ} (h : t∣z.natAbs) : (z:ZMod t)=0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_natAbs.mp (by exact_mod_cast h))

lemma small_not_dvd {P q' t : ℕ} (hq : 0<q') (ht : t.Prime) (hlt : t<P)
    (hmin : ∀ r∈q'.primeFactors,P≤r) : ¬t∣q' := by
  intro h
  exact (not_le_of_gt hlt) (hmin t (Nat.mem_primeFactors.mpr ⟨ht,h,hq.ne'⟩))
lemma small_not_dvd_prime {P t l : ℕ} (ht : t.Prime) (hl : l.Prime) (hlt : t<P) (hPl : P<l) : ¬t∣l := by
  intro h
  exact (Nat.ne_of_lt (hlt.trans hPl)) ((Nat.prime_dvd_prime_iff_eq ht hl).mp h)

/-- Exact original unit/zero facts from actual signed cofactor support,
q' prime factors ≥P and Q<P. No unit assumptions on the new m. -/
theorem source_units_from_factorization {P Q q' d l : ℕ} {m A : ℤ} {a : ℕ→ℤ}
    (hQ : 0<Q) (hQP : Q<P) (hq : 0<q') (hd : 0<d) (hl : l.Prime) (hPl : P<l)
    (hm : m.natAbs=d*l) (hqmin : ∀ t∈q'.primeFactors,P≤t)
    (hds : d.primeFactors⊆nonconforming P Q A a) :
    IsUnit (((q':ℤ)*m:ℤ):ZMod Q) ∧
    (∀ t∈Q.primeFactors,IsUnit (((q':ℤ)*m:ℤ):ZMod t)) ∧
    (∀ t∈nonconforming P Q A a,t∣d→(((q':ℤ)*m:ℤ):ZMod t)=0) ∧
    (∀ t∈nonconforming P Q A a,¬t∣d→IsUnit (((q':ℤ)*m:ℤ):ZMod t)) ∧
    (∀ t∈conforming P Q A a,IsUnit (((q':ℤ)*m:ℤ):ZMod t)) := by
  let c : ℤ := (q':ℤ)*m
  have hcabs : c.natAbs=q'*(d*l) := by simp [c,Int.natAbs_mul,hm]
  have hQq : Q.Coprime q' := Nat.coprime_of_dvd (fun t ht htQ ↦
    small_not_dvd hq ht ((Nat.le_of_dvd hQ htQ).trans_lt hQP) hqmin)
  have hQl : Q.Coprime l := Nat.coprime_of_dvd (fun t ht htQ ↦
    small_not_dvd_prime ht hl ((Nat.le_of_dvd hQ htQ).trans_lt hQP) hPl)
  have hdQ : d.Coprime Q := Nat.coprime_of_dvd (fun t ht htd ↦ by
    have htE := hds (Nat.mem_primeFactors.mpr ⟨ht,htd,hd.ne'⟩)
    exact (ht.coprime_iff_not_dvd.mp (nonconforming_spec htE).2.2.1.symm))
  have hcQ : c.natAbs.Coprime Q := by
    rw [hcabs]
    exact hQq.symm.mul_left (hdQ.mul_left hQl.symm)
  have hsmall (t : ℕ) (ht : t.Prime) (htP : t<P) (htd : ¬t∣d) : IsUnit (c:ZMod t) := by
    have h1 := (ht.coprime_iff_not_dvd.mpr (small_not_dvd hq ht htP hqmin)).symm
    have h2 := (ht.coprime_iff_not_dvd.mpr htd).symm
    have h3 := (ht.coprime_iff_not_dvd.mpr (small_not_dvd_prime ht hl htP hPl)).symm
    apply isUnit_intCast_of_natAbs_coprime
    rw [hcabs]
    exact h1.mul_left (h2.mul_left h3)
  refine ⟨isUnit_intCast_of_natAbs_coprime hcQ,?_,?_,?_,?_⟩
  · intro t ht
    exact isUnit_intCast_of_natAbs_coprime (hcQ.of_dvd_right (Nat.dvd_of_mem_primeFactors ht))
  · intro t ht htd
    apply intCast_zero_of_natAbs_dvd
    rw [hcabs]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left htd l) q'
  · intro t ht htd
    have hh := nonconforming_spec ht
    exact hsmall t hh.1 hh.2.1 htd
  · intro t ht
    have hh := conforming_spec ht
    apply hsmall t hh.1 hh.2.1
    intro htd
    have htE := hds (Nat.mem_primeFactors.mpr ⟨hh.1,htd,hd.ne'⟩)
    exact disjoint_left.mp (conforming_disjoint_nonconforming P Q A a) ht htE

/-- Actual retained m population, not a hypothetical independent residue
sample. Its signed factorization establishes every required unit fact. -/
theorem source_units_from_signedM {P Q q' d : ℕ} {L R e : ℝ} {m A : ℤ} {a : ℕ→ℤ}
    (hQ : 0<Q) (hQP : Q<P) (hq : 0<q') (hd : 0<d) (he : 0<e) (hcut : (P:ℝ)<e/(d:ℝ))
    (hm : m∈signedM L R e d) (hqmin : ∀ t∈q'.primeFactors,P≤t)
    (hds : d.primeFactors⊆nonconforming P Q A a) :
    IsUnit (((q':ℤ)*m:ℤ):ZMod Q) ∧
    (∀ t∈Q.primeFactors,IsUnit (((q':ℤ)*m:ℤ):ZMod t)) ∧
    (∀ t∈nonconforming P Q A a,t∣d→(((q':ℤ)*m:ℤ):ZMod t)=0) ∧
    (∀ t∈nonconforming P Q A a,¬t∣d→IsUnit (((q':ℤ)*m:ℤ):ZMod t)) ∧
    (∀ t∈conforming P Q A a,IsUnit (((q':ℤ)*m:ℤ):ZMod t)) := by
  obtain ⟨_,_,l,hl,hPl,heq⟩ := signedM_sound hd he hcut hm
  exact source_units_from_factorization hQ hQP hq hd hl (by exact_mod_cast hPl) heq hqmin hds

#print axioms nonconforming_spec
#print axioms small_prime_cover
#print axioms source_units_from_factorization
#print axioms source_units_from_signedM
end
end DotJac20261227.StopSourceUnits177
