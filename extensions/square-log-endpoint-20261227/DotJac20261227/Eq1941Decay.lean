import DotJac20261227.OddPrimeMertens177
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Finset
open scoped BigOperators
namespace DotJac20261227.Eq1941Decay
noncomputable section
open DotJac20261227.OddPrimeProduct177 DotJac20261227.OddPrimeMertens177

/-- Applying the published strong Mertens input once bounds ALL THREE
products needed below, including the prime 2 and arbitrary omitted small primes. -/
theorem small_prime_products :
    ∃ c : ℝ,0<c ∧ ∀ᶠ v : ℝ in atTop,
      ∀ S : Finset ℕ,(∀ t∈S,t.Prime ∧ (t:ℝ)≤Real.exp v) →
        c/v ≤ ∏t∈S,(1-(t:ℝ)⁻¹) ∧
        (∏t∈S,(1+(t:ℝ)⁻¹)) ≤ v/c ∧ (∑t∈S,(t:ℝ)⁻¹) ≤ 2*Real.log v := by
  classical
  obtain ⟨X,hX,hmert⟩ := eventual_prime_product_lower
  let c := Real.exp (-Real.eulerMascheroniConstant)/4
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (1/c),
    Real.tendsto_exp_atTop.eventually_ge_atTop X] with v hv hvc hvX
  intro S hS
  let P : ℕ := ⌊Real.exp v⌋₊+2
  have hep : 0 < Real.exp v := Real.exp_pos v
  have hP : Real.exp v < (P:ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp v)
    dsimp [P];push_cast;linarith
  have hPup : (P:ℝ) ≤ Real.exp v+2 := by
    dsimp [P];push_cast
    linarith [Nat.floor_le hep.le]
  have hlogP : Real.log (P:ℝ) ≤ 2*v := by
    rw [← Real.log_exp (2*v)]
    apply Real.log_le_log (hep.trans hP)
    rw [two_mul,Real.exp_add]
    have hh := Real.add_one_le_exp v
    nlinarith [sq_nonneg (Real.exp v-2)]
  have hbase : primeBase P ≤ ∏t∈S,(1-(t:ℝ)⁻¹) := by
    unfold primeBase
    apply subset_product_lower S (allPrimes P)
    · intro t ht
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by exact_mod_cast (hS t ht).2.trans_lt hP),(hS t ht).1⟩
    · intro t ht
      exact ⟨(base_bounds (mem_filter.mp ht).2.two_le).1.le,(base_bounds (mem_filter.mp ht).2.two_le).2⟩
  have hVp' := (hmert (P:ℝ) (hvX.trans hP.le)).trans ((actual_primeProduct_le P).trans hbase)
  have hVp : c/v ≤ ∏t∈S,(1-(t:ℝ)⁻¹) := by
    apply le_trans _ hVp'
    dsimp [c]
    have hh : 0<Real.log (P:ℝ) := Real.log_pos ((Real.one_lt_exp_iff.mpr (by linarith : (0:ℝ)<v)).trans hP)
    apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlogP (Real.exp_pos (-Real.eulerMascheroniConstant)).le]
  have hbasepos (t : ℕ) (ht : t∈S) : 0 < 1-(t:ℝ)⁻¹ := (base_bounds (hS t ht).1.two_le).1
  have hprod : (∏t∈S,(1+(t:ℝ)⁻¹))*(∏t∈S,(1-(t:ℝ)⁻¹)) ≤ 1 := by
    rw [← prod_mul_distrib]
    apply prod_le_one₀
    · intro t ht
      exact mul_nonneg (by positivity) (hbasepos t ht).le
    · intro t _
      nlinarith [sq_nonneg (t:ℝ)⁻¹]
  have hu : (∏t∈S,(1+(t:ℝ)⁻¹)) ≤ v/c := by
    have hu0 : 0≤∏t∈S,(1+(t:ℝ)⁻¹) := prod_nonneg (fun t _ => by positivity)
    have hs := mul_le_mul_of_nonneg_left hVp hu0
    have hl : (∏t∈S,(1+(t:ℝ)⁻¹))*c/v ≤ 1 := by
      rw [mul_div_assoc]
      exact hs.trans hprod
    apply (le_div_iff₀ hc).mpr
    simpa using (div_le_iff₀ (by linarith : 0<v)).mp hl
  have hlog : Real.log (∏t∈S,(1-(t:ℝ)⁻¹)) ≤ -(∑t∈S,(t:ℝ)⁻¹) := by
    rw [Real.log_prod (fun t ht => (hbasepos t ht).ne'),← sum_neg_distrib]
    apply sum_le_sum
    intro t ht
    linarith [Real.log_le_sub_one_of_pos (hbasepos t ht)]
  have cv : 0<c/v := div_pos hc (by linarith)
  have hvc2 : -(Real.log (c/v)) ≤ 2*Real.log v := by
    rw [Real.log_div hc.ne' (by linarith)]
    have hvpos : 0<v := by linarith
    have hcl := Real.log_le_log (div_pos one_pos hc) hvc
    rw [Real.log_div one_ne_zero hc.ne',Real.log_one] at hcl
    linarith
  exact ⟨hVp,hu,by linarith [Real.log_le_log cv hVp]⟩

/-- With truncation order ≥ v/(24√log v), the *next-order* elementary
symmetric sum charged by Bonferroni is smaller than every fixed w^-N.
Uses T=√v and w=exp v; no unproved prime distribution estimate. -/
theorem tilt_small (N C : ℝ) (hC : 0<C) :
    ∀ᶠ v : ℝ in atTop,∀ (k : ℕ) (L : ℝ), v/(24*Real.sqrt (Real.log v))≤(k:ℝ) →
      L≤C*Real.log v →
      Real.exp (Real.sqrt v * L)/(Real.sqrt v)^k ≤ Real.exp (-N*v) := by
  have hlog := (isLittleO_log_rpow_atTop (r := (1:ℝ)/2) (by norm_num)).bound
    (show 0<(1/C:ℝ) by positivity)
  have hg := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (48*(N+1))
  filter_upwards [hlog,hg,eventually_gt_atTop (1:ℝ)] with v hv hg hv1
  intro k L hk hL
  have vp : 0<v := by linarith
  have lp : 0<Real.log v := Real.log_pos hv1
  have sp : 0<Real.sqrt v := Real.sqrt_pos.mpr vp
  have tp : 0<Real.sqrt (Real.log v) := Real.sqrt_pos.mpr lp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos lp,abs_of_pos (Real.rpow_pos_of_pos vp _),
    ← Real.sqrt_eq_rpow] at hv
  have hsm : C*Real.log v ≤ Real.sqrt v := by
    calc
      _ ≤ C*((1/C)*Real.sqrt v) := mul_le_mul_of_nonneg_left hv hC.le
      _ = _ := by field_simp [hC.ne']
  have htop : Real.sqrt v*L ≤ v := by
    have hh := mul_le_mul_of_nonneg_left (hL.trans hsm) sp.le
    nlinarith [Real.sq_sqrt vp.le]
  have hka := (div_le_iff₀ (by positivity : 0<24*Real.sqrt (Real.log v))).mp hk
  have hh := mul_le_mul_of_nonneg_right hka tp.le
  have hs := Real.sq_sqrt lp.le
  have h1 : v*Real.sqrt (Real.log v) ≤ 24*(k:ℝ)*Real.log v := by
    calc
      _ ≤ ((k:ℝ)*(24*Real.sqrt (Real.log v)))*Real.sqrt (Real.log v) := hh
      _ = 24*(k:ℝ)*(Real.sqrt (Real.log v))^2 := by ring
      _ = _ := by rw [hs]
  have h2 : v*(48*(N+1)) ≤ v*Real.sqrt (Real.log v) := mul_le_mul_of_nonneg_left hg vp.le
  have hex : Real.sqrt v*L - (k:ℝ)*Real.log (Real.sqrt v) ≤ -N*v := by
    rw [Real.log_sqrt vp.le]
    change 48*(N+1) ≤ Real.sqrt (Real.log v) at hg
    nlinarith only [htop,h1,h2]
  have hpow : (Real.sqrt v)^k = Real.exp ((k:ℝ)*Real.log (Real.sqrt v)) := by
    rw [Real.exp_nat_mul,Real.exp_log sp]
  rw [hpow,← Real.exp_sub]
  exact Real.exp_le_exp.mpr hex

end
end DotJac20261227.Eq1941Decay
#print axioms DotJac20261227.Eq1941Decay.small_prime_products
#print axioms DotJac20261227.Eq1941Decay.tilt_small