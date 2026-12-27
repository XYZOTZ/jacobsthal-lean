import DotJac20261227.Eq1946SmallRealRows

/-! Quantitative small-H joint event error, with an elementary replacement
for Mertens in this part of the argument. A crude O(log w) total local hit
weight suffices because the Bonferroni order is quadratic in log w.
The resulting scalar floor budget is explicit. -/
namespace DotJac20261227.Eq1946SmallBudget
open Finset DotJac20261227.Eq1946SmallRows DotJac20261227.Eq1946SmallJoint
open DotJac20261227.Eq1946SmallRealRows DotJac20261227.Eq1946SmallAffine
open scoped BigOperators Classical
noncomputable section

theorem floor_budget (S : Finset ℕ) (F : ℕ→Finset ℕ)
    (hS : ∀ t∈S,t.Prime) (W : ℝ) (hW : 1≤W)
    (hWt : ∀ t∈S,(t:ℝ)≤W) (k : ℕ) (E L ε : ℝ) (hE : 0≤E)
    (hb : E*W^(2*k+1)≤ε*L) (D : Finset ℕ) (hD : D∈S.powerset)
    (hk : D.card≤2*k+1) :
    E*(∏ t∈D,((F t).card:ℝ)) ≤ ε*L*(∏ t∈D,density F t) := by
  have hp : 0<∏ t∈D,(t:ℝ) :=
    prod_pos (fun t ht=>by exact_mod_cast (hS t (mem_powerset.mp hD ht)).pos)
  have hprod : ∏ t∈D,(t:ℝ)≤W^(2*k+1) := calc
    _ ≤ ∏ _t∈D,W := prod_le_prod₀ (fun _ _=>by positivity)
      (fun t ht=>hWt t (mem_powerset.mp hD ht))
    _ = W^D.card := by rw [prod_const]
    _ ≤ _ := pow_le_pow_right₀ hW hk
  have h1 : E≤ε*L/(∏ t∈D,(t:ℝ)) :=
    (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hprod hE).trans hb)
  calc
    _ ≤ (ε*L/(∏ t∈D,(t:ℝ)))*(∏ t∈D,((F t).card:ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by unfold density; rw [Finset.prod_div_distrib]; ring

theorem product_upper (S : Finset ℕ) (b : ℕ→ℝ) (h : ∀ t∈S,0≤b t) :
    (∏ t∈S,(1+b t))≤Real.exp (∑ t∈S,b t) := calc
  _ ≤ ∏ t∈S,Real.exp (b t) := prod_le_prod₀ (fun t ht=>by linarith [h t ht])
    (fun t _=>by linarith [Real.add_one_le_exp (b t)])
  _ = _ := (Real.exp_sum _ _).symm

theorem local_lower (b : ℝ) (hb : 0≤b) (hB : b≤2/3) :
    Real.exp (-3*b)≤1-b := by
  have h0 : 0≤1-b := by linarith
  have hpoly : 1≤(1-b)*(1+3*b) := by nlinarith [mul_nonneg hb (show 0≤2-3*b by linarith)]
  have he : 1+3*b≤Real.exp (3*b) := by linarith [Real.add_one_le_exp (3*b)]
  have hh : 1≤(1-b)*Real.exp (3*b) := hpoly.trans (mul_le_mul_of_nonneg_left he h0)
  rw [show -3*b=-(3*b) by ring,Real.exp_neg,←one_div]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hh

theorem product_lower (S : Finset ℕ) (b : ℕ→ℝ)
    (h : ∀ t∈S,0≤b t ∧ b t≤2/3) :
    Real.exp (-3*(∑ t∈S,b t))≤∏ t∈S,(1-b t) := by
  rw [mul_sum,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _=>Real.exp_nonneg _) (fun t ht=>local_lower _ (h t ht).1 (h t ht).2)

theorem harmonic_bound (N : ℕ) :
    (∑ n∈range (N+1),(n:ℝ)⁻¹)≤1+Real.log N := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases h : n=0
    · subst n; norm_num
    · have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have hn1 : 0<(n:ℝ)+1 := by positivity
      have hl := Real.log_le_sub_one_of_pos (div_pos hn hn1)
      rw [Real.log_div hn.ne' hn1.ne'] at hl
      have he : (n:ℝ)/((n:ℝ)+1)-1 = -((n:ℝ)+1)⁻¹ := by field_simp; ring
      rw [he] at hl
      rw [sum_range_succ]
      push_cast
      linarith

theorem density_nonneg (P : Finset ℤ) (t : ℕ) : 0≤actualDensity P t := by
  unfold actualDensity
  positivity

theorem density_le_two_thirds (P : Finset ℤ) (hP : P.card≤2) (t : ℕ)
    (ht : t.Prime) (hzero : (P.image (fun j:ℤ=>(j:ZMod t))).card<t) :
    actualDensity P t≤2/3 := by
  have hc : (P.image (fun j:ℤ=>(j:ZMod t))).card≤2 := card_image_le.trans hP
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht.pos
  unfold actualDensity
  apply (div_le_iff₀ ht').mpr
  by_cases h : t=2
  · have hc' : (P.image (fun j:ℤ=>(j:ZMod t))).card≤1 := by omega
    have hh : ((P.image (fun j:ℤ=>(j:ZMod t))).card:ℝ)≤1 := by exact_mod_cast hc'
    have ht2 : (t:ℝ)=2 := by exact_mod_cast h
    nlinarith only [hh,ht2]
  · have ht3 : 3≤t := by have := ht.two_le; omega
    have hh : (3:ℝ)≤t := by exact_mod_cast ht3
    have hc' : ((P.image (fun j:ℤ=>(j:ZMod t))).card:ℝ)≤2 := by exact_mod_cast hc
    linarith

theorem total_density_bound (S : Finset ℕ) (P : Finset ℤ) (hP : P.card≤2)
    (_hS : ∀ t∈S,t.Prime) (N : ℕ) (hN : 0<N) (hSN : ∀ t∈S,t≤N)
    (v : ℝ) (hv : (N:ℝ)≤Real.exp v) :
    (∑ t∈S,actualDensity P t)≤2*(1+v) := by
  have hs : S⊆range (N+1) := fun t ht=>mem_range.mpr (Nat.lt_succ_of_le (hSN t ht))
  have hsum : (∑ t∈S,(t:ℝ)⁻¹) ≤ 1+Real.log N := by
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>by positivity)).trans (harmonic_bound N)
  have hm : Real.log N≤v := by
    rw [← Real.log_exp v]
    exact Real.log_le_log (by exact_mod_cast hN) hv
  calc
    _ ≤ ∑ t∈S,2*(t:ℝ)⁻¹ := by
      apply sum_le_sum
      intro t ht
      have hc : (P.image (fun j:ℤ=>(j:ZMod t))).card≤2 := card_image_le.trans hP
      unfold actualDensity
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = 2*(∑ t∈S,(t:ℝ)⁻¹) := by rw [mul_sum]
    _ ≤ _ := by linarith

/-- q=w^-1000 is easy even using the weak O(v) reciprocal sum and
exp(-O(v)) retention. This eliminates any use of Mertens here.
The row error is e^-2000v; order 2k+1 may be taken quadratic in v. -/
theorem relative_budget (S : Finset ℕ) (b : ℕ→ℝ)
    (hb : ∀ t∈S,0≤b t ∧ b t≤2/3)
    (v : ℝ) (hv : 1≤v) (hsum : ∑ t∈S,b t≤2*(1+v))
    (k : ℕ) (hk : ((2*k+1:ℕ):ℝ)*Real.log 2≥2000*v) :
    Real.exp (-2000*v)*(∏ t∈S,(1+b t))+
      Real.exp (2*(∑ t∈S,b t))/2^(2*k+1) ≤
      Real.exp (-1000*v)*(∏ t∈S,(1-b t)) := by
  let a := -1000*v-6*(1+v)
  have he1 : Real.exp (-1)≤(2:ℝ)⁻¹ := by
    rw [Real.exp_neg,←one_div,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  have hhalf : Real.exp (a-1)≤Real.exp a/2 := by
    rw [sub_eq_add_neg,Real.exp_add,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left he1 (Real.exp_nonneg _)
  have h1 : Real.exp (-2000*v)*(∏ t∈S,(1+b t))≤Real.exp a/2 := calc
    _ ≤ Real.exp (-2000*v)*Real.exp (∑ t∈S,b t) :=
      mul_le_mul_of_nonneg_left (product_upper S b (fun t ht=>(hb t ht).1)) (Real.exp_nonneg _)
    _ = Real.exp (-2000*v+(∑ t∈S,b t)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (a-1) := Real.exp_le_exp.mpr (by dsimp [a]; linarith)
    _ ≤ _ := hhalf
  have he2 : (2:ℝ)^(2*k+1)=Real.exp (((2*k+1:ℕ):ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have h2 : Real.exp (2*(∑ t∈S,b t))/2^(2*k+1)≤Real.exp a/2 := calc
    _ = Real.exp (2*(∑ t∈S,b t)-((2*k+1:ℕ):ℝ)*Real.log 2) := by rw [he2,Real.exp_sub]
    _ ≤ Real.exp (a-1) := Real.exp_le_exp.mpr (by dsimp [a]; linarith)
    _ ≤ _ := hhalf
  have h3 : Real.exp a≤Real.exp (-1000*v)*(∏ t∈S,(1-b t)) := calc
    _ ≤ Real.exp (-1000*v-3*(∑ t∈S,b t)) := Real.exp_le_exp.mpr (by dsimp [a]; linarith)
    _ = Real.exp (-1000*v)*Real.exp (-3*(∑ t∈S,b t)) := by rw [sub_eq_add_neg,Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (product_lower S b hb) (Real.exp_nonneg _)
  linarith

/-- The prescribed quadratic order indeed meets the scalar moment budget
eventually, without assuming any prime-distribution estimate. -/
theorem quadratic_order (v : ℝ) (hv : 2000≤v) (k : ℕ) (hk : v^2≤k) :
    ((2*k+1:ℕ):ℝ)*Real.log 2≥2000*v := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Real.log_one] at h
  have hlog : (1:ℝ)/2≤Real.log 2 := by linarith
  have h1 : (k:ℝ)≤((2*k+1:ℕ):ℝ)*Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_left hlog (show 0≤((2*k+1:ℕ):ℝ) by positivity)
    push_cast at hh ⊢
    linarith
  exact (show 2000*v≤(k:ℝ) from (by nlinarith : 2000*v≤v^2).trans hk).trans h1

end
end DotJac20261227.Eq1946SmallBudget


