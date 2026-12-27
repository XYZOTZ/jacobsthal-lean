import DotJac20261227.Eq1941ActualCRT
import DotJac20261227.Eq1941Decay

open Filter Finset
open scoped BigOperators
namespace DotJac20261227.Eq1941Integrated
noncomputable section
open DotJac20261227.Eq1941ActualCRT DotJac20261227.Eq1941Decay DotJac20261227.Bonferroni177

/-- Uniform version of (1941) on the literal common-prime progression in
the source. Uniform over its class, every small prime's forbidden residue,
and all Q coprime to these primes. Only the displayed length condition
(1940) remains; no intersection estimates, distribution assumption or
Bonferroni truncation budget is handed to this theorem. -/
theorem true_sieved_progression (N : ℕ) :
    ∀ᶠ v : ℝ in atTop,∀ (J Q r : ℕ),0<Q →
      Real.exp (v*(v/Real.sqrt (Real.log v))/4) ≤ (J:ℝ)/Q →
      ∀ S : Finset ℕ,(∀ t∈S,t.Prime ∧ (t:ℝ)≤Real.exp v) →
      (∀ t∈S,Q.Coprime t) → ∀ a : ℕ→ℕ,
      |survivingMass S (prog J Q r) (fun _ => 1) (fun t n => n≡a t [MOD t]) -
        ((J:ℝ)/Q)*(∏t∈S,(1-(t:ℝ)⁻¹))| ≤
        ((J:ℝ)/Q)*(∏t∈S,(1-(t:ℝ)⁻¹))*Real.exp (-(N:ℝ)*v) := by
  classical
  obtain ⟨c,hc,hsmall⟩ := small_prime_products
  have growth : ∀ᶠ v : ℝ in atTop, v/c+1 ≤ Real.exp v := by
    have h := (Real.isLittleO_pow_exp_atTop (n:=1)).bound (show 0<c/2 by positivity)
    filter_upwards [h,eventually_ge_atTop c] with v hv hvc
    have vp : 0<v := hc.trans_le hvc
    rw [pow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos vp,abs_of_pos (Real.exp_pos _)] at hv
    rw [div_add_one hc.ne']
    apply (div_le_iff₀ hc).mpr
    nlinarith only [hv,hvc]
  filter_upwards [hsmall,growth,tilt_small ((N:ℝ)+3) 2 (by norm_num),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (100+8*(N:ℝ)),eventually_gt_atTop (2:ℝ)] with v hsm hgr htilt hs hv
  intro J Q r hQ hlong S hS hcQ a
  have vp : 0<v := by linarith
  have sp : 0<Real.sqrt v := Real.sqrt_pos.mpr vp
  have lp : 0<Real.log v := Real.log_pos (by linarith)
  have tp : 0<Real.sqrt (Real.log v) := Real.sqrt_pos.mpr lp
  let A := v/Real.sqrt (Real.log v)
  have hA : Real.sqrt v ≤ A := by
    apply (le_div_iff₀ tp).mpr
    calc
      _ ≤ Real.sqrt v * Real.sqrt v := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos vp])) sp.le
      _ = v := Real.mul_self_sqrt vp.le
  let k : ℕ := ⌊A/20⌋₊
  have hk0 : (k:ℝ) ≤ A/20 := Nat.floor_le (by dsimp [A]; positivity)
  have hk1 : A/20 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkhi : ((2*k+1:ℕ):ℝ) ≤ A/8 := by push_cast;linarith
  have hklo : v/(24*Real.sqrt (Real.log v)) ≤ ((2*k+1:ℕ):ℝ) := by
    have h : v/(24*Real.sqrt (Real.log v)) = A/24 := by dsimp [A];ring
    rw [h];push_cast;linarith
  let ε := Real.exp (-(v*A/8))
  have hp : ∀ t∈S,t.Prime := fun t ht => (hS t ht).1
  have hsize (D : Finset ℕ) (hD : D∈S.powerset) (hd : D.card≤2*k+1) :
      1 ≤ ε*((J:ℝ)/Q)*(∏t∈D,(t:ℝ)⁻¹) := by
    have hcD : (D.card:ℝ) ≤ A/8 := (show (D.card:ℝ)≤((2*k+1:ℕ):ℝ) by exact_mod_cast hd).trans hkhi
    have hposD : 0 < ∏t∈D,(t:ℝ) := prod_pos (fun t ht => by exact_mod_cast (hp t (mem_powerset.mp hD ht)).pos)
    have hprod : (∏t∈D,(t:ℝ)) ≤ Real.exp (v*A/8) := by
      calc
        _ ≤ ∏_t∈D, Real.exp v := prod_le_prod₀ (fun t _ => Nat.cast_nonneg t) (fun t ht => (hS t (mem_powerset.mp hD ht)).2)
        _ = Real.exp ((D.card:ℝ)*v) := by rw [prod_const,Real.exp_nat_mul]
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hcD vp.le])
    have hinv : ε ≤ ∏t∈D,(t:ℝ)⁻¹ := by
      rw [prod_inv_distrib]
      dsimp [ε]
      rw [Real.exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le hposD hprod
    calc
      (1:ℝ) = ε*Real.exp (v*A/4)*ε := by
        dsimp [ε];rw [← Real.exp_add,← Real.exp_add,show -(v*A/8)+v*A/4+ -(v*A/8)=0 by ring,Real.exp_zero]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hlong (Real.exp_pos _).le) hinv
        (Real.exp_pos _).le (by positivity)
  have sieve := actual_sieve J Q r hQ S hp hcQ a ε (Real.sqrt v) (Real.exp_pos _).le sp k hsize
  obtain ⟨hv0,hv1,hv2⟩ := hsm S hS
  have ht := htilt (2*k+1) _ hklo hv2
  have he : ε ≤ Real.exp (-((N:ℝ)+3)*v) := Real.exp_le_exp.mpr (by
    have h : (N:ℝ)+3 ≤ A/8 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h vp.le])
  have hvrel : Real.exp (-v) ≤ ∏t∈S,(1-(t:ℝ)⁻¹) := by
    rw [Real.exp_neg]
    apply le_trans _ hv0
    rw [← one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) vp).mpr
    have h' : v/c ≤ Real.exp v := by linarith
    simpa only [one_mul,mul_one,mul_comm] using (div_le_iff₀ hc).mp h'
  have hfactor : ε*(∏t∈S,(1+(t:ℝ)⁻¹))+
       Real.exp (Real.sqrt v*(∑t∈S,(t:ℝ)⁻¹))/(Real.sqrt v)^(2*k+1)
       ≤ (∏t∈S,(1-(t:ℝ)⁻¹))*Real.exp (-(N:ℝ)*v) := by
    calc
      _ ≤ Real.exp (-((N:ℝ)+3)*v)*(v/c) + Real.exp (-((N:ℝ)+3)*v) :=
        add_le_add (mul_le_mul he hv1 (prod_nonneg (fun _ _ => by positivity)) (Real.exp_pos _).le) ht
      _ = Real.exp (-((N:ℝ)+3)*v)*(v/c+1) := by ring
      _ ≤ Real.exp (-((N:ℝ)+3)*v)*Real.exp v := mul_le_mul_of_nonneg_left hgr (Real.exp_pos _).le
      _ ≤ Real.exp (-v)*Real.exp (-(N:ℝ)*v) := by
        rw [← Real.exp_add,← Real.exp_add]; apply Real.exp_le_exp.mpr;linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hvrel (Real.exp_pos _).le
  have hj : 0≤(J:ℝ)/Q := by positivity
  calc
    _ ≤ _ := sieve
    _ = ((J:ℝ)/Q)*(ε*(∏t∈S,(1+(t:ℝ)⁻¹))+
       Real.exp (Real.sqrt v*(∑t∈S,(t:ℝ)⁻¹))/(Real.sqrt v)^(2*k+1)) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hfactor hj

end
end DotJac20261227.Eq1941Integrated
#print axioms DotJac20261227.Eq1941Integrated.true_sieved_progression