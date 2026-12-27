import OAI.NumberTheory.Jacobsthal.Sieve.IntegerSlopeConstruction

open Real Finset Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayPolynomial1953
open OAI.Erdos970.ErdosAuxiliaryPolynomial
noncomputable section
open Classical

/-- The moving lower endpoint in (1913), despite not being a fixed
positive exponent of z, dominates the fixed polynomial powers used
by the coefficient estimates. -/
theorem moving_lower_pow200 :
    ∀ᶠ w : ℝ in atTop,∀ R : ℝ,exp (w/(10^5*(log w)^2))≤R → w^200≤R := by
  have h := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1/20000000 by norm_num)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with w hsmall hw
  intro R hR
  have hv : 0<log w:=log_pos hw
  have hp : (log w)^3≤w/20000000 := by
    simpa only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast,rpow_one,
      norm_eq_abs,abs_of_pos (pow_pos hv 3),abs_of_pos (zero_lt_one.trans hw),one_div,one_mul,mul_comm,div_eq_mul_inv] using hsmall
  have he : 200*log w≤w/(10^5*(log w)^2) := by
    apply (le_div_iff₀ (show 0<10^5*(log w)^2 by positivity)).mpr
    nlinarith only [hp]
  calc
    _=exp (200*log w) := by rw [show (200:ℝ)=((200:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log (zero_lt_one.trans hw)]
    _≤exp (w/(10^5*(log w)^2)) := exp_le_exp.mpr he
    _≤_ := hR

/-- Literal degree floor R/w^150 from §176.2. The logarithmic cost
O(R² w^-420) suffices to force the polynomial value budget below
R/w^88, in the manuscript's moving lower endpoint regime. -/
theorem degree_height_value {w R S cost : ℝ} (H : ℕ)
    (hw : 4≤w) (hRlo : w^200≤R) (hRhi : R≤exp w)
    (hS : S≤exp (3*w)) (hH : 0<H)
    (_hcost0 : 0≤cost) (hcost : cost≤4*R^2/w^420)
    (hheight : log (2*(H:ℝ))≤log 4+2/(((⌊R/w^150⌋₊:ℕ):ℝ)+2)*cost) :
    logarithmicValueBudget ⌊R/w^150⌋₊ H S < R/w^88 := by
  let D:=⌊R/w^150⌋₊
  have hw0:0<w:=by linarith
  have hw1:1≤w:=by linarith
  have hR0:0<R := (pow_pos hw0 200).trans_le hRlo
  have hR1:2≤R := (show (2:ℝ)≤w by linarith).trans
    ((le_self_pow₀ hw1 (by norm_num : 200≠0)).trans hRlo)
  have hD0 : (D:ℝ)≤R/w^150 := Nat.floor_le (by positivity)
  have hD1 : R/w^150≤(D:ℝ)+2 := by
    have hh:=Nat.lt_floor_add_one (R/w^150)
    linarith
  have hDplus:(D:ℝ)+2≤2*R := by
    have hd:=hD0.trans (div_le_self hR0.le (one_le_pow₀ hw1))
    linarith
  have hlogD : log ((D:ℝ)+2)≤2*w := by
    have h2 : (2:ℝ)≤exp w := by linarith only [add_one_le_exp w,hw]
    have he : (D:ℝ)+2≤exp (2*w) := by
      calc
        _≤2*R := hDplus
        _≤exp w*exp w := mul_le_mul h2 hRhi hR0.le (by positivity)
        _=exp (2*w) := by rw [←exp_add]; congr 1; ring
    simpa only [log_exp] using log_le_log (by positivity : 0<(D:ℝ)+2) he
  have hN : (0:ℝ)<((D+2).choose 2:ℝ) := by exact_mod_cast dimension_pos D
  have hNle : ((D+2).choose 2:ℝ)≤((D:ℝ)+2)^2 := by
    exact_mod_cast Nat.choose_le_pow (D+2) 2
  have hlogN : log ((D+2).choose 2:ℝ)≤4*w := by
    have hh:=log_le_log hN hNle
    rw [log_pow] at hh
    norm_num at hh
    linarith
  have hH0:(0:ℝ)<H:=by exact_mod_cast hH
  have hHeight : log (H:ℝ)≤log 4+8*R/w^270 := by
    have hhh : 2/((D:ℝ)+2)≤2*w^150/R := by
      apply (div_le_div_iff₀ (by positivity) hR0).mpr
      have hh := (div_le_iff₀ (show 0<w^150 by positivity)).mp hD1
      nlinarith only [hh]
    calc
      _≤log (2*(H:ℝ)) := log_le_log hH0 (by linarith)
      _≤log 4+2/((D:ℝ)+2)*cost := hheight
      _≤log 4+(2*w^150/R)*(4*R^2/w^420) := by gcongr
      _=log 4+8*R/w^270 := by
        rw [show w^420=w^150*w^270 by rw [←pow_add]]
        field_simp [hw0.ne',hR0.ne']
        ring
  have hSlog : log (max 1 S)≤3*w := by
    have hmax : max 1 S≤exp (3*w) := max_le (by
      rw [←exp_zero];exact exp_le_exp.mpr (by linarith)) hS
    simpa only [log_exp] using log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hmax
  have hSlog0 : 0≤log (max 1 S) := log_nonneg (le_max_left _ _)
  have hprod : (D:ℝ)*log (max 1 S)≤3*R/w^149 := by
    calc
      _≤(R/w^150)*(3*w) := mul_le_mul hD0 hSlog hSlog0 (by positivity)
      _=_ := by rw [show w^150=w^149*w by rw [←pow_succ]];field_simp [hw0.ne']
  have hvbound : logarithmicValueBudget D H S≤4*w+log 4+8*R/w^270+3*R/w^149 := by
    unfold logarithmicValueBudget
    linarith only [hlogN,hHeight,hprod]
  have hpow (n:ℕ) (hn:3≤n) : 32≤w^n := by
    calc
      (32:ℝ)≤(4:ℝ)^3 := by norm_num
      _≤w^3 := pow_le_pow_left₀ (by norm_num) hw 3
      _≤w^n := pow_le_pow_right₀ hw1 hn
  have hA : 4*w+log 4≤(1/4)*R/w^100 := by
    have hlog4 : log 4≤3 := by linarith only [log_le_sub_one_of_pos (show 0<(4:ℝ) by norm_num)]
    have hp : 32*w≤w^100 := by
      calc
        _≤w^99*w := mul_le_mul_of_nonneg_right (hpow 99 (by norm_num)) hw0.le
        _=_ := by rw [←pow_succ]
    have hR' : (32*w)*w^100≤R := by
      calc
        _≤w^100*w^100 := mul_le_mul_of_nonneg_right hp (by positivity)
        _=w^200 := by rw [←pow_add]
        _≤R := hRlo
    apply (le_div_iff₀ (show 0<w^100 by positivity)).mpr
    nlinarith only [hR',mul_le_mul_of_nonneg_right (show 4*w+log 4≤8*w by linarith) (show 0≤w^100 by positivity)]
  have hB : 8*R/w^270≤(1/4)*R/w^100 := by
    apply (div_le_div_iff₀ (show 0<w^270 by positivity) (show 0<w^100 by positivity)).mpr
    have hh : 32*w^100≤w^270 := by
      calc
        _≤w^170*w^100 := mul_le_mul_of_nonneg_right (hpow 170 (by norm_num)) (by positivity)
        _=_ := by rw [←pow_add]
    nlinarith only [mul_le_mul_of_nonneg_right hh hR0.le]
  have hC : 3*R/w^149≤(1/4)*R/w^100 := by
    apply (div_le_div_iff₀ (show 0<w^149 by positivity) (show 0<w^100 by positivity)).mpr
    have hh : 12*w^100≤w^149 := by
      calc
        _≤w^49*w^100 := mul_le_mul_of_nonneg_right (by linarith only [hpow 49 (by norm_num)]) (by positivity)
        _=_ := by rw [←pow_add]
    nlinarith only [mul_le_mul_of_nonneg_right hh hR0.le]
  have hs := add_le_add (add_le_add hA hB) hC
  have hs' : 4*w+log 4+8*R/w^270+3*R/w^149≤(3/4)*R/w^100 := hs.trans_eq (by ring)
  refine lt_of_le_of_lt (hvbound.trans hs') ?_
  have hpow': w^88≤w^100 := pow_le_pow_right₀ hw1 (by norm_num)
  have hratio : R/w^100≤R/w^88:=div_le_div_of_nonneg_left hR0.le (by positivity) hpow'
  have hpos : 0<R/w^100 := div_pos hR0 (by positivity)
  calc
    _=(3/4)*(R/w^100) := by ring
    _<1*(R/w^100) := mul_lt_mul_of_pos_right (by norm_num) hpos
    _=R/w^100 := one_mul _
    _≤_ := hratio

/-- The polynomial-existence and rich-point vanishing part of §176.2
using the genuine manuscript degree and moving lower endpoint.
The actual density/PNT cost and rich incidence inputs are explicit;
the subsequent rich line and rational tightening are separate. -/
theorem actual_degree_polynomial
    (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (T : P→Finset ℤ) (a : P→ℤ) {w R S : ℝ}
    (hw : 4≤w) (hRlo : w^200≤R) (hRhi : R≤exp w) (hS : S≤exp (3*w))
    (hc : (∑ p:P,((T p).card:ℝ)*log (p.val:ℝ))≤4*R^2/w^420) :
    ∃ Q : MvPolynomial (Fin 2) ℤ,
      Q≠0 ∧ Q.totalDegree≤⌊R/w^150⌋₊ ∧
      ∀ x y : ℤ, (0≤(x:ℝ) ∧ (x:ℝ)≤S) → (0≤(y:ℝ) ∧ (y:ℝ)≤S) →
      ∀ (I : Finset ℕ) (hIP:I⊆P),
      (∀ p:I,IntegerLineIncidence P T a x y ⟨p.val,hIP p.property⟩) →
      R/w^88≤∑ p∈I,log (p:ℝ) → MvPolynomial.eval ![x,y] Q=0 := by
  let D:=⌊R/w^150⌋₊
  obtain ⟨Q,H,hQ,hD,hH,hcoeff,hline,hheight,hzero⟩ :=
    exists_integer_auxiliary_polynomial_lifting P hP T a D
  have hc0 : 0≤∑ p:P,((T p).card:ℝ)*log (p.val:ℝ) :=
    sum_nonneg fun p _=>mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast (hP p.val p.property).one_le))
  have hv := degree_height_value H hw hRlo hRhi hS hH hc0 hc hheight
  refine ⟨Q,hQ,hD,?_⟩
  intro x y hx hy I hIP hinc hRich
  exact hzero S x y hx hy I hIP hinc (hv.trans_le hRich)

end
end DotJac20261227.DayPolynomial1953