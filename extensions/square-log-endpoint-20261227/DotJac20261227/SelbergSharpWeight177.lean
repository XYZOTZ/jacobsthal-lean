import OAI.NumberTheory.Jacobsthal.Estimates.SquarefreeHarmonic
import OAI.NumberTheory.Jacobsthal.Primes.PrimeProductOmissions
import DotJac20261227.OddPrimeMertens177

namespace DotJac20261227.SelbergSharpWeight177
open Finset Nat
open scoped BigOperators ArithmeticFunction.Moebius Classical
open OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.NumberTheoryLean.SelbergOptimization
open OAI.Erdos970.ErdosPrimeInputs.MertensStrong
open OddPrimeProduct177 OddPrimeMertens177
noncomputable section

/-- Exact complementary divisor identity needed to retain the fixed
divisor d in the Mobius-inversion bound. -/
theorem complementary_mul (P d u : ℕ) (hP : 0<P) (hd : d∣P)
    (hu : u∣P/d) : P/((P/d)/u)=d*u := by
  have htP : (P/d)/u∣P := (Nat.div_dvd_of_dvd hu).trans (Nat.div_dvd_of_dvd hd)
  have htpos := Nat.pos_of_dvd_of_pos htP hP
  apply mul_right_cancel₀ htpos.ne'
  rw [Nat.div_mul_cancel htP]
  calc
    P = d*(P/d) := by rw [mul_comm,Nat.div_mul_cancel hd]
    _ = d*(((P/d)/u)*u) := by rw [Nat.div_mul_cancel hu]
    _ = _ := by ring

theorem abs_diagonal (s : BoundingSieve) {R l : ℕ} (hR : 1≤R) (hl : l∣s.prodPrimes) :
    |diagonalTarget s R l| =
      (if l≤R then s.selbergTerms l else 0)/normalization s R := by
  have hH := normalization_pos s hR
  have hg := s.selbergTerms_pos hl
  have hmu : |(μ l:ℝ)|=1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (s.prodPrimes_squarefree.squarefree_of_dvd hl)
  unfold diagonalTarget
  split_ifs
  · rw [abs_div,abs_mul,hmu,one_mul,abs_of_pos hg,abs_of_pos hH]
  · simp

/-- Critical improvement of the actual optimized Selberg weights.
The Mobius-inversion sum is over multiples of d, not all elements:
multiplicativity supplies its missing selbergTerms d factor. -/
theorem inverseMultiples_abs_le_selbergTerms (s : BoundingSieve)
    {R d : ℕ} (hR : 1≤R) (hd : d∣s.prodPrimes) :
    |inverseMultiples s.prodPrimes (diagonalTarget s R) d| ≤ s.selbergTerms d := by
  let P := s.prodPrimes
  have hP : 0<P := Nat.pos_of_ne_zero s.prodPrimes_squarefree.ne_zero
  have hdp : 0<d := Nat.pos_of_dvd_of_pos hd hP
  have hH : 0<normalization s R := normalization_pos s hR
  have hg : 0<s.selbergTerms d := s.selbergTerms_pos hd
  have hterm (u : ℕ) (hu : u∈(P/d).divisors) :
      |diagonalTarget s R (d*u)|≤
        (s.selbergTerms d/normalization s R)*(if u≤R then s.selbergTerms u else 0) := by
    have hud := Nat.dvd_of_mem_divisors hu
    have huP : u∣P := hud.trans (Nat.div_dvd_of_dvd hd)
    have hduP : d*u∣P := by
      simpa only [mul_comm] using (Nat.dvd_div_iff_mul_dvd hd).mp hud
    have hsf : Squarefree (d*u) := s.prodPrimes_squarefree.squarefree_of_dvd hduP
    have hcop : d.Coprime u := coprime_of_squarefree_mul hsf
    have hmul : s.selbergTerms (d*u)=s.selbergTerms d*s.selbergTerms u :=
      s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
    rw [abs_diagonal s hR hduP]
    by_cases hdu : d*u≤R
    · have huR : u≤R := (Nat.le_mul_of_pos_left u hdp).trans hdu
      simp only [ite_eq_left hdu,ite_eq_left huR,hmul]
      ring_nf
      exact le_rfl
    · rw [ite_eq_right hdu,zero_div]
      apply mul_nonneg (div_nonneg hg.le hH.le)
      split_ifs
      · exact (s.selbergTerms_pos huP).le
      · norm_num
  unfold inverseMultiples
  change |lowerMobius (fun t ↦ diagonalTarget s R (P/t)) (P/d)|≤_
  calc
    _ ≤ ∑ t∈(P/d).divisors, |diagonalTarget s R (P/t)| := lowerMobius_abs_le _ _
    _ = ∑ u∈(P/d).divisors, |diagonalTarget s R (P/((P/d)/u))| := by
      symm
      exact Nat.sum_div_divisors (P/d) (fun t ↦ |diagonalTarget s R (P/t)|)
    _ = ∑ u∈(P/d).divisors, |diagonalTarget s R (d*u)| := by
      apply sum_congr rfl
      intro u hu
      rw [complementary_mul P d u hP hd (Nat.dvd_of_mem_divisors hu)]
    _ ≤ ∑ u∈(P/d).divisors,
        (s.selbergTerms d/normalization s R)*(if u≤R then s.selbergTerms u else 0) :=
      sum_le_sum hterm
    _ ≤ ∑ u∈P.divisors,
        (s.selbergTerms d/normalization s R)*(if u≤R then s.selbergTerms u else 0) := by
      apply sum_le_sum_of_subset_of_nonneg
        (Nat.divisors_subset_of_dvd s.prodPrimes_squarefree.ne_zero (Nat.div_dvd_of_dvd hd))
      intro u hu hn
      apply mul_nonneg (div_nonneg hg.le hH.le)
      split_ifs
      · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hu)).le
      · norm_num
    _ = _ := by
      rw [←mul_sum]
      change s.selbergTerms d/normalization s R*normalization s R=s.selbergTerms d
      exact div_mul_cancel₀ _ hH.ne'

theorem optimizedWeight_abs_le_g_over_nu (s : BoundingSieve)
    {R d : ℕ} (hR : 1≤R) (hd : d∣s.prodPrimes) :
    |optimizedWeight s R d| ≤ s.selbergTerms d/s.nu d := by
  unfold optimizedWeight
  rw [abs_div,abs_of_pos (s.nu_pos_of_dvd_prodPrimes hd)]
  exact div_le_div_of_nonneg_right (inverseMultiples_abs_le_selbergTerms s hR hd)
    (s.nu_pos_of_dvd_prodPrimes hd).le

/-- For the actual 1/d density, recover exactly d/φ(d) rather than d.
No independent bound on optimized λ is assumed. -/
theorem optimizedWeight_abs_le_prime_product (s : BoundingSieve)
    {R d : ℕ} (hR : 1≤R) (hd : d∣s.prodPrimes)
    (hnu : ∀ t,t∣s.prodPrimes → s.nu t=(t:ℝ)⁻¹) :
    |optimizedWeight s R d| ≤ (∏ p∈d.primeFactors,base p)⁻¹ := by
  refine (optimizedWeight_abs_le_g_over_nu s hR hd).trans_eq ?_
  have hnu0 := (s.nu_pos_of_dvd_prodPrimes hd).ne'
  rw [s.selbergTerms_apply]
  have hprod : (∏ p∈d.primeFactors,(1-s.nu p)⁻¹) =
      ∏ p∈d.primeFactors,(base p)⁻¹ := by
    apply prod_congr rfl
    intro p hp
    rw [hnu p ((Nat.dvd_of_mem_primeFactors hp).trans hd)]
    rfl
  rw [hprod,Finset.prod_inv_distrib]
  field_simp [hnu0]

theorem optimizedWeight_abs_le_totient (s : BoundingSieve)
    {R d : ℕ} (hR : 1≤R) (hd : d∣s.prodPrimes)
    (hnu : ∀ t,t∣s.prodPrimes → s.nu t=(t:ℝ)⁻¹) :
    |optimizedWeight s R d|≤(d:ℝ)/(d.totient:ℝ) := by
  refine (optimizedWeight_abs_le_prime_product s hR hd hnu).trans_eq ?_
  have hd0 : 0<d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero s.prodPrimes_squarefree.ne_zero)
  have hdR : (d:ℝ)≠0 := by exact_mod_cast hd0.ne'
  have he := OAI.Erdos970.ErdosPrimeInputs.PrimeProductOmissions.totient_euler d
  change (d.totient:ℝ) = (d:ℝ)*∏ p∈d.primeFactors,(1-(p:ℝ)⁻¹) at he
  change (d.totient:ℝ) = (d:ℝ)*∏ p∈d.primeFactors,base p at he
  rw [he]
  have hp : 0<∏ p∈d.primeFactors,base p :=
    prod_pos (fun p hp ↦ (base_bounds (Nat.prime_of_mem_primeFactors hp).two_le).1)
  field_simp [hdR,hp.ne']

/-- Same-pin Mertens lower bound applied to every actual divisor d≤R
uniformly gives |λ_d|≪log R. -/
theorem weight_uniform_log :
    ∃ C X₀ : ℝ, 0<C ∧ 2≤X₀ ∧ ∀ (R : ℕ), X₀≤(R:ℝ) →
      ∀ s : BoundingSieve, (∀ d,d∣s.prodPrimes → s.nu d=(d:ℝ)⁻¹) →
      ∀ d : ℕ, d∣s.prodPrimes → d≤R →
        |optimizedWeight s R d|≤C*Real.log (R:ℝ) := by
  obtain ⟨X₀,hX₀,hM⟩ := eventual_prime_product_lower
  let E := Real.exp (-Real.eulerMascheroniConstant)
  have hE : 0<E := Real.exp_pos _
  refine ⟨2/E,X₀,by positivity,hX₀,?_⟩
  intro R hR s hnu d hd hdR
  have hR2 : (2:ℝ)≤R := hX₀.trans hR
  have hR1 : 1≤R := by exact_mod_cast (show (1:ℝ)≤R by linarith)
  have hlog : 0<Real.log (R:ℝ) := Real.log_pos (by linarith)
  have hd0 : 0<d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero s.prodPrimes_squarefree.ne_zero)
  have hbase : primeProduct (R:ℝ)≤∏ p∈d.primeFactors,base p := by
    unfold primeProduct
    rw [Nat.floor_natCast]
    simp only [one_div]
    change (∏ p∈(Ioc 0 R).filter Nat.Prime,base p)≤∏ p∈d.primeFactors,base p
    apply subset_product_lower d.primeFactors ((Ioc 0 R).filter Nat.Prime)
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos,(Nat.le_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hp)).trans hdR⟩,hprime⟩
    · intro p hp
      have h := base_bounds (mem_filter.mp hp).2.two_le
      exact ⟨h.1.le,h.2⟩
  have hlow : E/(2*Real.log (R:ℝ))≤∏ p∈d.primeFactors,base p :=
    (hM R hR).trans hbase
  refine (optimizedWeight_abs_le_prime_product s hR1 hd hnu).trans ?_
  calc
    _ ≤ (E/(2*Real.log (R:ℝ)))⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (div_pos hE (by positivity : 0<2*Real.log (R:ℝ))) hlow
    _ = _ := by field_simp [hE.ne',hlog.ne']

/-- Actual optimized error norm is O(R² log² R), not O(R⁴). -/
theorem optimized_lambda_error_sharp :
    ∃ C X₀ : ℝ, 0<C ∧ 2≤X₀ ∧ ∀ (R : ℕ), X₀≤(R:ℝ) →
      ∀ s : BoundingSieve, (∀ d,d∣s.prodPrimes → s.nu d=(d:ℝ)⁻¹) →
      (∑ d∈s.prodPrimes.divisors, |BoundingSieve.lambdaSquared (optimizedWeight s R) d|)≤
      (C*(R:ℝ)*Real.log (R:ℝ))^2 := by
  obtain ⟨C,X₀,hC,hX₀,hpoint⟩ := weight_uniform_log
  refine ⟨C,X₀,hC,hX₀,?_⟩
  intro R hR s hnu
  let D := s.prodPrimes.divisors.filter fun d ↦ d≤R
  have hrestrict : (∑ d∈s.prodPrimes.divisors, |optimizedWeight s R d|) =
      ∑ d∈D,|optimizedWeight s R d| := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd hnot
    have hRd : R<d := lt_of_not_ge (fun hle ↦ hnot (mem_filter.mpr ⟨hd,hle⟩))
    rw [optimizedWeight_eq_zero_of_cutoff_lt s (Nat.dvd_of_mem_divisors hd) hRd,abs_zero]
  have hDsub : D⊆Icc 1 R := by
    intro d hd
    obtain ⟨hdP,hdR⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP,hdR⟩
  have hDcard : D.card≤R := by simpa using card_le_card hDsub
  have hlog : 0≤Real.log (R:ℝ) := Real.log_nonneg (by linarith [hX₀.trans hR])
  have hsum : (∑ d∈s.prodPrimes.divisors, |optimizedWeight s R d|)≤C*(R:ℝ)*Real.log (R:ℝ) := by
    rw [hrestrict]
    calc
      _ ≤ ∑ _d∈D,C*Real.log (R:ℝ) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hdP,hdR⟩ := mem_filter.mp hd
        exact hpoint R hR s hnu d (Nat.dvd_of_mem_divisors hdP) hdR
      _ = (D.card:ℝ)*(C*Real.log (R:ℝ)) := by simp
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (show (D.card:ℝ)≤R by exact_mod_cast hDcard)
          (mul_nonneg hC.le hlog)
        nlinarith only [hh]
  exact (sum_abs_lambdaSquared_le _ _).trans
    (pow_le_pow_left₀ (sum_nonneg (fun d hd ↦ abs_nonneg _)) hsum 2)

/-- The actual residue-avoidance upper sieve with improved remainder;
normalization is left EXACT, for the separately proved harmonic lower. -/
theorem cutoffSurvivors_le_sharp_error :
    ∃ C X₀ : ℝ, 0<C ∧ 2≤X₀ ∧ ∀ (R : ℕ), X₀≤(R:ℝ) →
      ∀ J z : ℕ, ∀ residue : ℕ→ℕ,
      ((LargePrimeDeletion.cutoffSurvivors J z residue).card:ℝ)≤
        (J:ℝ)/cutoffNormalization z R+(C*(R:ℝ)*Real.log (R:ℝ))^2 := by
  obtain ⟨C,X₀,hC,hX₀,hErr⟩ := optimized_lambda_error_sharp
  refine ⟨C,X₀,hC,hX₀,?_⟩
  intro R hR J z residue
  have hR1 : 1≤R := by exact_mod_cast (show (1:ℝ)≤R by linarith [hX₀.trans hR])
  let s := IntervalBoundingSieve.intervalSieve 0 0
    (IntervalBoundingSieve.cutoffProduct z) (IntervalBoundingSieve.cutoffProduct_squarefree z)
  let muPlus := BoundingSieve.lambdaSquared (optimizedWeight s R)
  have hmu : BoundingSieve.IsUpperMoebius muPlus := optimized_upperMoebius s hR1
  have hs := IntervalBoundingSieve.cutoffSurvivors_card_le_upperMoebius J z residue muPlus hmu
  have hmain : (∑ d∈(IntervalBoundingSieve.cutoffProduct z).divisors,muPlus d/d) =
      (cutoffNormalization z R)⁻¹ := by
    change (∑ d∈s.prodPrimes.divisors,muPlus d/d)=(normalization s R)⁻¹
    have heq : (∑ d∈s.prodPrimes.divisors,muPlus d/d)=s.mainSum muPlus := rfl
    rw [heq]
    exact optimized_mainSum s hR1
  have herr : (∑ d∈(IntervalBoundingSieve.cutoffProduct z).divisors,|muPlus d|)≤
      (C*(R:ℝ)*Real.log (R:ℝ))^2 := hErr R hR s (fun d hd ↦ rfl)
  rw [hmain,←div_eq_mul_inv] at hs
  exact hs.trans (add_le_add le_rfl herr)

#print axioms inverseMultiples_abs_le_selbergTerms
#print axioms optimizedWeight_abs_le_totient
#print axioms weight_uniform_log
#print axioms optimized_lambda_error_sharp
#print axioms cutoffSurvivors_le_sharp_error
end
end DotJac20261227.SelbergSharpWeight177
