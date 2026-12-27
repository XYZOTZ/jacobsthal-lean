import OAI.NumberTheory.Jacobsthal.Estimates.SquarefreeHarmonic
import OAI.NumberTheory.Jacobsthal.Estimates.UniformLower
import OAI.NumberTheory.Jacobsthal.Primes.PrimeProductOmissions

open Finset
open scoped BigOperators
namespace DotJac20261227.SelbergNormalization177
open OAI.Erdos970
open OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.NumberTheoryLean.SquarefreeHarmonic
open OAI.Erdos970.EulerWeightedLower
open OAI.Erdos970.EulerPrimeLaw
noncomputable section

def rad (n : ℕ) : ℕ := ∏ p∈n.primeFactors,p

lemma rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n
lemma rad_pos (n : ℕ) : 0<rad n := Finset.prod_pos fun _p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
lemma rad_support (n : ℕ) : (rad n).primeFactors=n.primeFactors := Nat.primeFactors_prod_primeFactors n
lemma rad_squarefree (n : ℕ) : Squarefree (rad n) :=
  IntervalBoundingSieve.squarefree_primeSet_product _ (fun _p hp ↦ Nat.prime_of_mem_primeFactors hp)

/-- The exact normalized geometric product law has total mass one. -/
lemma eventMass_true (E : Finset ℕ) (hE : ∀ p∈E, Nat.Prime p) :
    eventMass E (fun _ ↦ True)=1 := by
  have h := product_marginal E (fun p hp ↦ (hE p hp).two_le)
    (fun _ _ ↦ True) (fun _ ↦ (1:ℝ)) (by
      intro p
      simpa only [ite_true] using
        (jointMass_hasSum (by exact_mod_cast (hE p p.property).two_le)).tsum_eq)
  simpa using h

lemma ordinary_mass_le_one (E : Finset ℕ) (hE : ∀ p∈E,Nat.Prime p) (R : ℕ) :
    ordinarySmallSum E R≤1 := by
  rw [ordinarySmallSum_eq_event E hE,←eventMass_true E hE]
  unfold eventMass
  apply Summable.tsum_le_tsum _ (product_event_summable E (fun p hp ↦ (hE p hp).two_le) _)
    (product_event_summable E (fun p hp ↦ (hE p hp).two_le) _)
  intro s
  simp only [ite_true]
  split_ifs
  · exact le_rfl
  · exact productMass_nonneg E (fun p hp ↦ (hE p hp).two_le) s

lemma ordinaryProduct_pos (E : Finset ℕ) (hE : ∀ p∈E,Nat.Prime p) :
    0<ordinaryProduct E := by
  unfold ordinaryProduct
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2:ℝ)≤p := by exact_mod_cast (hE p hp).two_le
  exact sub_pos.mpr (div_lt_one (by linarith : (0:ℝ)<p) |>.mpr (by linarith))

lemma totient_as_ordinary (d : ℕ) : (d.totient:ℝ)=(d:ℝ)*ordinaryProduct d.primeFactors := by
  unfold ordinaryProduct
  have h := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at h
  simpa only [one_div] using h

/-- Actual fibre of the radical map. Division by d injects the fibre into
supported positive integers with prime set d.primeFactors. -/
def fibre (R d : ℕ) : Finset ℕ := (Icc 1 R).filter fun n ↦ rad n=d

lemma fibre_mass_le (R d : ℕ) (hd : Squarefree d) :
    (∑ n∈fibre R d,1/(n:ℝ))≤1/(d.totient:ℝ) := by
  let E := d.primeFactors
  let F := fibre R d
  let f := fun n : ℕ ↦ n/d
  have hd0 : 0<d := Nat.pos_of_ne_zero hd.ne_zero
  have hdR : (0:ℝ)<d := by exact_mod_cast hd0
  have hE : ∀ p∈E,Nat.Prime p := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hn (n : ℕ) (hn : n∈F) : 0<n ∧ n≤R ∧ rad n=d := by
    obtain ⟨hm,he⟩ := mem_filter.mp hn
    exact ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2,he⟩
  have hdiv (n : ℕ) (hn' : n∈F) : d∣n := by
    rw [←(hn n hn').2.2]
    exact rad_dvd n
  have hmul (n : ℕ) (hn' : n∈F) : f n*d=n := Nat.div_mul_cancel (hdiv n hn')
  have hf (n : ℕ) (hn' : n∈F) : f n∈supportedIntegers E R := by
    have hpos : 0<f n := Nat.pos_of_ne_zero (fun h ↦ by
      have hh := hmul n hn'; rw [h,zero_mul] at hh; exact (hn n hn').1.ne' hh.symm)
    have hfd : f n∣n := ⟨d,(hmul n hn').symm⟩
    have hle : f n≤R := (Nat.le_of_dvd (hn n hn').1 hfd).trans (hn n hn').2.1
    have hsub : (f n).primeFactors⊆E := by
      have hh := Nat.primeFactors_mono hfd (hn n hn').1.ne'
      rwa [←rad_support n,(hn n hn').2.2] at hh
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hle⟩,hsub⟩
  have hi : Set.InjOn f F := by
    intro a ha b hb hab
    rw [←hmul a ha,←hmul b hb,hab]
  have hsub : F.image f ⊆ supportedIntegers E R := by
    intro m hm
    obtain ⟨n,hn',rfl⟩ := mem_image.mp hm
    exact hf n hn'
  have hm : ordinaryProduct E * (∑ m∈supportedIntegers E R,1/(m:ℝ))≤1 := ordinary_mass_le_one E hE R
  have hOp := ordinaryProduct_pos E hE
  have hΦ : 0<(d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
  have heΦ : (d.totient:ℝ)=(d:ℝ)*ordinaryProduct E := totient_as_ordinary d
  have hsum : (∑ m∈supportedIntegers E R,1/(m:ℝ))≤1/ordinaryProduct E :=
    (le_div_iff₀ hOp).mpr (by nlinarith only [hm])
  calc
    _ = ∑ n∈F,(1/(d:ℝ))*(1/(f n:ℝ)) := by
      apply sum_congr rfl
      intro n hn'
      have he : (n:ℝ)=(f n:ℝ)*(d:ℝ) := by exact_mod_cast (hmul n hn').symm
      rw [he,one_div_mul_one_div]
      ring
    _ = (1/(d:ℝ))*(∑ n∈F,1/(f n:ℝ)) := by rw [mul_sum]
    _ = (1/(d:ℝ))*(∑ m∈F.image f,1/(m:ℝ)) := by
      rw [sum_image hi]
    _ ≤ (1/(d:ℝ))*(∑ m∈supportedIntegers E R,1/(m:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ ≤ (1/(d:ℝ))*(1/ordinaryProduct E) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1/(d.totient:ℝ) := by rw [heΦ,one_div_mul_one_div]

/-- Full harmonic lower, without the factor 2 loss in the earlier archive. -/
theorem harmonic_le_squarefree_totient (R : ℕ) :
    (harmonic R:ℝ)≤∑ d∈squarefreeUpTo R,1/(d.totient:ℝ) := by
  have hmaps : ∀ n∈Icc 1 R,rad n∈squarefreeUpTo R := by
    intro n hn
    obtain ⟨hn0,hnR⟩ := mem_Icc.mp hn
    exact mem_squarefreeUpTo.mpr ⟨rad_pos n,(Nat.le_of_dvd hn0 (rad_dvd n)).trans hnR,rad_squarefree n⟩
  rw [EulerWeightedLower.harmonic_real_eq,←sum_fiberwise_of_maps_to hmaps (fun n : ℕ ↦ 1/(n:ℝ))]
  exact sum_le_sum (fun d hd ↦ fibre_mass_le R d (mem_squarefreeUpTo.mp hd).2.2)

lemma interval_selbergTerms_totient (z d : ℕ) (hdiv : d∣IntervalBoundingSieve.cutoffProduct z) :
    (IntervalBoundingSieve.intervalSieve 0 0 (IntervalBoundingSieve.cutoffProduct z)
      (IntervalBoundingSieve.cutoffProduct_squarefree z)).selbergTerms d = 1/(d.totient:ℝ) := by
  let s := IntervalBoundingSieve.intervalSieve 0 0 (IntervalBoundingSieve.cutoffProduct z)
    (IntervalBoundingSieve.cutoffProduct_squarefree z)
  have hd0 : 0<d := by
    by_contra h
    have hdZ : d=0 := by omega
    rw [hdZ,zero_dvd_iff] at hdiv
    exact (IntervalBoundingSieve.cutoffProduct_squarefree z).ne_zero hdiv
  have hdR : (0:ℝ)<d := by exact_mod_cast hd0
  have hE : ∀ p∈d.primeFactors,Nat.Prime p := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hOp := ordinaryProduct_pos d.primeFactors hE
  change s.selbergTerms d = _
  rw [s.selbergTerms_apply,totient_as_ordinary]
  change (d:ℝ)⁻¹ * (∏ p∈d.primeFactors,(1-(p:ℝ)⁻¹)⁻¹)=1/((d:ℝ)*ordinaryProduct d.primeFactors)
  simp only [one_div,ordinaryProduct,mul_inv_rev,Finset.prod_inv_distrib]
  ring

theorem harmonic_le_cutoffNormalization {R z : ℕ} (hRz : R≤z) :
    (harmonic R:ℝ)≤SelbergOptimization.cutoffNormalization z R := by
  let s := IntervalBoundingSieve.intervalSieve 0 0 (IntervalBoundingSieve.cutoffProduct z)
    (IntervalBoundingSieve.cutoffProduct_squarefree z)
  let D := s.prodPrimes.divisors.filter fun d ↦ d≤R
  have hsub : squarefreeUpTo R⊆D := squarefreeUpTo_subset_cutoff_divisors hRz
  calc
    _ ≤ ∑ d∈squarefreeUpTo R,1/(d.totient:ℝ) := harmonic_le_squarefree_totient R
    _ = ∑ d∈squarefreeUpTo R,s.selbergTerms d := by
      apply sum_congr rfl
      intro d hd
      exact (interval_selbergTerms_totient z d (Nat.dvd_of_mem_divisors (mem_filter.mp (hsub hd)).1)).symm
    _ ≤ ∑ d∈D,s.selbergTerms d := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro d hd _
      exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).le
    _ = _ := sum_filter _ _

#print axioms fibre_mass_le
#print axioms harmonic_le_squarefree_totient
#print axioms interval_selbergTerms_totient
#print axioms harmonic_le_cutoffNormalization
end
end DotJac20261227.SelbergNormalization177
