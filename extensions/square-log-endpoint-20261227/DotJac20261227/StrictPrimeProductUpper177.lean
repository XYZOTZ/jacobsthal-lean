import DotJac20261227.OddPrimeMertens177

namespace DotJac20261227.StrictPrimeProductUpper177
open Finset Filter
open scoped BigOperators Topology Classical
open OddPrimeProduct177 OddPrimeMertens177
open OAI.Erdos970.ErdosPrimeInputs.MertensStrong
noncomputable section

/-- Exact change of endpoint at a prime; strictly smaller primes are not
silently replaced by the inclusive product from Mertens. -/
theorem primeProduct_eq_strict_mul {P : ℕ} (hP : P.Prime) :
    primeProduct (P:ℝ)=primeBase P*base P := by
  unfold primeProduct primeBase
  rw [Nat.floor_natCast]
  simp only [one_div]
  change (∏ p∈(Ioc 0 P).filter Nat.Prime,base p)=(∏ p∈allPrimes P,base p)*base P
  have he : (Ioc 0 P).filter Nat.Prime=insert P (allPrimes P) := by
    ext p
    simp only [allPrimes,mem_filter,mem_Ioc,mem_insert,mem_range]
    constructor
    · rintro ⟨⟨hp0,hpP⟩,hp⟩
      by_cases heq : p=P
      · exact Or.inl heq
      · exact Or.inr ⟨by omega,hp⟩
    · rintro (rfl | ⟨hpP,hp⟩)
      · exact ⟨⟨hP.pos,le_rfl⟩,hP⟩
      · exact ⟨⟨hp.pos,hpP.le⟩,hp⟩
  have hnot : P∉allPrimes P := by simp [allPrimes]
  rw [he,prod_insert hnot,mul_comm]

/-- From same-pin strong Mertens, the corresponding upper bound for the
strict product holds uniformly at all sufficiently large prime cutoffs. -/
theorem strict_product_upper {δ : ℝ} (hδ : 0<δ) :
    ∃ X₀ : ℝ, 2≤X₀ ∧ ∀ P : ℕ, X₀≤(P:ℝ) → P.Prime →
      primeBase P≤(1+δ)*Real.exp (-Real.eulerMascheroniConstant)/Real.log (P:ℝ) := by
  let η := δ/(2+δ)
  have hη : 0<η := by dsimp [η]; positivity
  have hηeq : η*(2+δ)=δ := div_mul_cancel₀ _ (by linarith : 2+δ≠0)
  obtain ⟨c,C,x₀,hc,hC,hx₀,hbound⟩ := prime_product_strong
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))
  have hdec : Tendsto (fun x : ℝ ↦ Real.exp (-c*Real.sqrt (Real.log x))) atTop (𝓝 0) := by
    convert ht using 1
    funext x
    simp only [Function.comp_apply,neg_mul]
  have hs : Tendsto (fun x : ℝ ↦ C*Real.exp (-c*Real.sqrt (Real.log x))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdec.const_mul C
  obtain ⟨x₁,hx₁⟩ := eventually_atTop.mp (hs.eventually (gt_mem_nhds hη))
  refine ⟨max (max x₀ x₁) (1/η),hx₀.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro P hP hPrime
  have hx : max x₀ x₁≤(P:ℝ) := (le_max_left _ _).trans hP
  have hx2 : (2:ℝ)≤P := hx₀.trans ((le_max_left _ _).trans hx)
  have hP0 : 0<(P:ℝ) := by linarith
  have hl : 0<Real.log (P:ℝ) := Real.log_pos (by linarith)
  have hErr := (hbound P ((le_max_left _ _).trans hx)).trans
    (hx₁ P ((le_max_right _ _).trans hx)).le
  let E := Real.exp (-Real.eulerMascheroniConstant)
  have hE : 0<E := Real.exp_pos _
  have hratio : primeProduct P/(E/Real.log (P:ℝ))≤1+η := by
    change primeProduct P/(Real.exp (-Real.eulerMascheroniConstant)/Real.log (P:ℝ))≤1+η
    linarith [(abs_le.mp hErr).2]
  have hmul := (div_le_iff₀ (div_pos hE hl)).mp hratio
  have hsmall : (1:ℝ)/(P:ℝ)≤η := by
    have hPη : 1/η≤(P:ℝ) := (le_max_right _ _).trans hP
    have hm := (div_le_iff₀ hη).mp hPη
    exact (div_le_iff₀ hP0).mpr (by nlinarith only [hm])
  have hbase : 1-η≤base P := by
    unfold base
    rw [←one_div]
    linarith
  have hbasepos := (base_bounds hPrime.two_le).1
  have he : 1+η=(1+δ)*(1-η) := by nlinarith only [hηeq]
  rw [primeProduct_eq_strict_mul hPrime] at hmul
  have htarget : primeBase P*base P≤((1+δ)*E/Real.log (P:ℝ))*base P := by
    calc
      _ ≤ (1+η)*(E/Real.log (P:ℝ)) := hmul
      _ = ((1+δ)*E/Real.log (P:ℝ))*(1-η) := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)
  by_contra! hn
  exact (not_lt_of_ge htarget) (mul_lt_mul_of_pos_right hn hbasepos)

#print axioms primeProduct_eq_strict_mul
#print axioms strict_product_upper
end
end DotJac20261227.StrictPrimeProductUpper177

