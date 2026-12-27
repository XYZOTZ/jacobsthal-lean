import DotJac20261227.Eq175ChooseBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Finset
open scoped BigOperators
namespace DotJac20261227.Eq175Numeric
noncomputable section
open DotJac20261227.Eq175ChooseBudget

theorem two_exp : (2:ℝ)≤Real.exp (7/10) := by
  have h:=Real.sum_le_exp_of_nonneg (x:=(7:ℝ)/10) (by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith
theorem three_exp : (3:ℝ)≤Real.exp (11/10) := by
  have h:=Real.sum_le_exp_of_nonneg (x:=(11:ℝ)/10) (by norm_num) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

/-- Source (1931), literal constants 3, h=ceil(8v), at most ceil(v)+3 groups. -/
theorem source_grouping_budget (v : ℝ) (hv : 6≤v) (m G : ℕ)
    (hm : (m:ℝ)≤8*v+1) (hG : (G:ℝ)≤v+4) :
    (3:ℝ)^m * (2:ℝ)^(m+G) ≤ Real.exp (16*v) := by
  calc
    _ ≤ (Real.exp (11/10))^m * (Real.exp (7/10))^(m+G) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) three_exp _)
        (pow_le_pow_left₀ (by norm_num) two_exp _) (by positivity) (by positivity)
    _ = Real.exp (((m:ℝ)*11/10)+(((m:ℝ)+(G:ℝ))*7/10)) := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,←Real.exp_add]
      push_cast
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem A_lower (v : ℝ) (hv : 1<v) :
    Real.sqrt v ≤ v/Real.sqrt (Real.log v) := by
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (Real.log_pos hv))).mpr
  calc
    _ ≤ Real.sqrt v*Real.sqrt v := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0<v)])) (Real.sqrt_nonneg _)
    _ = v := Real.mul_self_sqrt (by linarith)

/-- Uniform in moving x, k, m, n. The use of k*m is exact for previously
fixed actual columns of length m; no presumed bounded support dimension.
Both overlap sums are genuinely absorbed at the source scales. -/
theorem high_overlap_budgets (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop,∀ (m k n : ℕ) (x : ℝ),
      x≥0 → (m:ℝ)≤8*v+1 → x≤4*(8*v+1)+10 →
      (k:ℝ)≤1000*(x+1)+1 → n≤k*m →
      (∑j∈range (m+1),(Nat.choose n j:ℝ)*(Nat.choose m j:ℝ)*(Real.exp (-b0*v))^j) ≤
        Real.exp (6*v) ∧
      Real.exp (-v*(v/Real.sqrt (Real.log v))/2-(2:ℝ)/5*v*x)*
        (∑j∈range (m+1),(Nat.choose n j:ℝ)*(Nat.choose m j:ℝ))≤1 := by
  let C:=Real.log 100000+1
  have hC : 0<C := by dsimp [C]; positivity
  have hs := (isLittleO_pow_exp_pos_mul_atTop 1 hb0).bound (show 0<(1/4500000:ℝ) by norm_num)
  filter_upwards [hs,Real.tendsto_sqrt_atTop.eventually_ge_atTop (18*C),
    eventually_gt_atTop (10:ℝ)] with v he hA hv
  intro m k n x hx hm hxhi hk hn
  have vp : 0<v := by linarith
  have hA' := hA.trans (A_lower v (by linarith : 1<v))
  have hnv : (n:ℝ)≤450000*v^2 := by
    have hm' : (m:ℝ)≤9*v := by linarith
    have hk' : (k:ℝ)≤50000*v := by linarith
    have hn' : (n:ℝ)≤(k:ℝ)*(m:ℝ) := by exact_mod_cast hn
    exact hn'.trans (by nlinarith [mul_le_mul hk' hm' (Nat.cast_nonneg _) (by positivity : 0≤50000*v)])
  rw [pow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg vp.le,
    abs_of_nonneg (Real.exp_pos _).le] at he
  have he' : v*Real.exp (-b0*v)≤1/4500000 := by
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    exact he
  have hex : (n:ℝ)*Real.exp (-b0*v) ≤ v/10 := by
    have h1 := mul_le_mul_of_nonneg_right hnv (Real.exp_pos (-b0*v)).le
    have h2 := mul_le_mul_of_nonneg_left he' (show 0≤450000*v by positivity)
    nlinarith only [h1,h2]
  constructor
  · apply (penalized_choose n m _ (Real.exp_pos _).le).trans
    calc
      _ ≤ (Real.exp (7/10))^m*(Real.exp (Real.exp (-b0*v)))^n :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) two_exp _)
          (pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (Real.exp (-b0*v))) _)
          (by positivity) (by positivity)
      _ = Real.exp ((m:ℝ)*(7/10)+(n:ℝ)*Real.exp (-b0*v)) := by rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hkp : 0<(k:ℝ)+1 := by positivity
    have hlog : Real.log ((k:ℝ)+1)+1 ≤ C+x/100 := by
      have hlog0:=Real.log_le_sub_one_of_pos (show 0<(1/100000:ℝ)*((k:ℝ)+1) by positivity)
      rw [Real.log_mul (by norm_num : (1/100000:ℝ)≠0) hkp.ne',Real.log_div (by norm_num : (1:ℝ)≠0)
        (by norm_num : (100000:ℝ)≠0),Real.log_one] at hlog0
      dsimp [C]
      linarith
    have hm' : (m:ℝ)≤9*v := by linarith
    have hlogp : 0≤Real.log ((k:ℝ)+1)+1 := by
      have := Real.log_nonneg (show (1:ℝ)≤(k:ℝ)+1 by exact_mod_cast (show 1≤k+1 by omega))
      linarith
    have hmult := mul_le_mul hm' hlog hlogp (show 0≤9*v by positivity)
    have hA'' := mul_le_mul_of_nonneg_left hA' (show 0≤v/2 by positivity)
    let β:= -v*(v/Real.sqrt (Real.log v))/2-(2:ℝ)/5*v*x
    calc
      _ ≤ Real.exp β*(Real.exp (m:ℝ)*((k:ℝ)+1)^m) :=
        mul_le_mul_of_nonneg_left (unweighted_choose n m k hn) (Real.exp_pos _).le
      _ = Real.exp (β+(m:ℝ)*(1+Real.log ((k:ℝ)+1))) := by
        have hpow : ((k:ℝ)+1)^m=Real.exp ((m:ℝ)*Real.log ((k:ℝ)+1)) := by rw [Real.exp_nat_mul,Real.exp_log hkp]
        rw [hpow,←Real.exp_add,←Real.exp_add]
        congr 1
        ring
      _ ≤ 1 := by
        have hβ : β+(m:ℝ)*(1+Real.log ((k:ℝ)+1))≤0 := by
          dsimp [β]
          nlinarith only [hmult,hA'',mul_nonneg vp.le hx]
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hβ

end
end DotJac20261227.Eq175Numeric
#print axioms DotJac20261227.Eq175Numeric.source_grouping_budget
#print axioms DotJac20261227.Eq175Numeric.high_overlap_budgets