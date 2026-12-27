import DotJac20261227.OddPrimeProduct177
import OAI.NumberTheory.Jacobsthal.Primes.HighPrimeRemoval

namespace DotJac20261227.OddPrimeMertens177
open Finset Filter
open scoped BigOperators Topology Classical
open OddPrimeProduct177 OAI.Erdos970.ErdosPrimeInputs.MertensStrong
noncomputable section

/-- Match the actual finite cutoff (strictly less than natural P) to the
accepted Mertens product (at most P). Monotonicity correctly handles
a prime exactly at the cutoff without replacing a strict endpoint. -/
theorem actual_primeProduct_le (P : ℕ) :
    primeProduct (P:ℝ)≤primeBase P := by
  unfold primeBase primeProduct
  rw [Nat.floor_natCast]
  simp only [one_div]
  change (∏ p∈(Ioc 0 P).filter Nat.Prime,base p)≤∏ p∈allPrimes P,base p
  apply subset_product_lower (allPrimes P) ((Ioc 0 P).filter Nat.Prime)
  · intro p hp
    obtain ⟨hpP,hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos,(mem_range.mp hpP).le⟩,hprime⟩
  · intro p hp
    have h := base_bounds (mem_filter.mp hp).2.two_le
    exact ⟨h.1.le,h.2⟩

/-- Derive the concrete lower side of Mertens from the exact accepted
strong remainder, not an imported Euler-product-size hypothesis. -/
theorem eventual_prime_product_lower :
    ∃ X₀ : ℝ, 2≤X₀ ∧ ∀ x : ℝ, X₀≤x →
      Real.exp (-Real.eulerMascheroniConstant)/(2*Real.log x)≤primeProduct x := by
  obtain ⟨c,C,x₀,hc,hC,hx₀,hbound⟩ := prime_product_strong
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))
  have hdec : Tendsto (fun x : ℝ ↦ Real.exp (-c*Real.sqrt (Real.log x))) atTop (𝓝 0) := by
    convert ht using 1
    funext x
    simp only [Function.comp_apply,neg_mul]
  have hs : Tendsto (fun x : ℝ ↦ C*Real.exp (-c*Real.sqrt (Real.log x))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdec.const_mul C
  obtain ⟨x₁,hx₁⟩ := eventually_atTop.mp (hs.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)))
  refine ⟨max x₀ x₁,hx₀.trans (le_max_left _ _),?_⟩
  intro x hx
  have hx2 : 2≤x := hx₀.trans ((le_max_left _ _).trans hx)
  have hl : 0<Real.log x := Real.log_pos (by linarith)
  have hErr := (hbound x ((le_max_left _ _).trans hx)).trans
    (hx₁ x ((le_max_right _ _).trans hx)).le
  have hratio : (1/2:ℝ)≤primeProduct x/(Real.exp (-Real.eulerMascheroniConstant)/Real.log x) := by
    linarith [(abs_le.mp hErr).1]
  have hmul := (le_div_iff₀ (div_pos (Real.exp_pos _) hl)).mp hratio
  convert hmul using 1
  field_simp [hl.ne']

/-- Fully uniform finite subset budget from the same-pin Mertens theorem.
Includes empty sets and cutoffs at an actual prime. Positive density
requires p≥3; if the forbidden prime 2 occurs, the lower sieve is zero and
the positive-density estimates are not invoked. -/
theorem uniform_odd_prime_budget :
    ∃ c C X₀ : ℝ, 0<c ∧ 0<C ∧ 2≤X₀ ∧ ∀ (P : ℕ), X₀≤(P:ℝ) →
      ∀ S : Finset ℕ, (∀ p∈S,p.Prime ∧ 3≤p ∧ p<P) →
      c/Real.log (P:ℝ)≤W S ∧ U S≤C*Real.log (P:ℝ) ∧
      Λ S≤2*Real.log (C*Real.log (P:ℝ)) := by
  obtain ⟨X₀,hX₀,hbound⟩ := eventual_prime_product_lower
  let e := Real.exp (-Real.eulerMascheroniConstant)
  have he : 0<e := Real.exp_pos _
  refine ⟨e/4,2/e,X₀,by positivity,by positivity,hX₀,?_⟩
  intro P hP S hS
  have hl : 0<Real.log (P:ℝ) := Real.log_pos (by linarith)
  have hb : e/(2*Real.log (P:ℝ))≤primeBase P :=
    (hbound P hP).trans (actual_primeProduct_le P)
  have hW := W_lower S P hS
  have hU := U_upper S P hS
  have hbase : 0<primeBase P := primeBase_pos P
  have hU' : U S≤(2/e)*Real.log (P:ℝ) := by
    refine hU.trans ?_
    calc
      _ ≤ (e/(2*Real.log (P:ℝ)))⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le
          (div_pos he (by positivity : 0<2*Real.log (P:ℝ))) hb
      _ = _ := by field_simp [he.ne',hl.ne']
  constructor
  · calc
      _ = (e/(2*Real.log (P:ℝ)))/2 := by field_simp [hl.ne']; ring
      _ ≤ primeBase P/2 := div_le_div_of_nonneg_right hb (by norm_num)
      _ ≤ _ := hW
  constructor
  · exact hU'
  · have hUp : 0<U S := prod_pos (fun p hp ↦ by
      have hh := (β_bounds (hS p hp).2.1).1
      linarith)
    exact (Λ_log_U S (fun p hp ↦ (hS p hp).2.1)).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hUp hU') (by norm_num))

#print axioms actual_primeProduct_le
#print axioms eventual_prime_product_lower
#print axioms uniform_odd_prime_budget
end
end DotJac20261227.OddPrimeMertens177


