import OAI.NumberTheory.Jacobsthal.Estimates.RichLinearFactor

open Real Finset Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayRichFactor1953
open OAI.Erdos970.ErdosRichLine OAI.Erdos970.ErdosComplexCurveFactors
open OAI.Erdos970.ErdosCriticalGeometry
noncomputable section
open Classical

/-- The manuscript value Z=exp(w/v^5) eventually obeys both strict
scale inequalities used in the rich-line reduction. -/
theorem actual_Z_bounds :
    ∀ᶠ w : ℝ in atTop, let Z:=exp (w/(log w)^5)
      0<Z ∧ 2≤Z^2 ∧ Z^4≤exp (w/100) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (5:ℝ) (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [hsmall,eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_ge_atTop (10:ℝ)] with w hs hw hv
  dsimp only
  have hw0 : 0<w:=by linarith
  have hv0 : 0<log w:=by linarith
  have hpow : (log w)^5≤w := by
    simpa only [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,rpow_natCast,rpow_one,
      norm_eq_abs,abs_of_pos (pow_pos hv0 5),abs_of_pos hw0,one_mul] using hs
  have hpow' : 400≤(log w)^5 := by
    calc
      (400:ℝ)≤(10:ℝ)^5 := by norm_num
      _≤_ := pow_le_pow_left₀ (by norm_num) hv 5
  refine ⟨exp_pos _,?_,?_⟩
  · rw [←exp_nat_mul]
    have hh : (1:ℝ)≤w/(log w)^5 := (le_div_iff₀ (pow_pos hv0 5)).mpr (by simpa only [one_mul] using hpow)
    have h2 : (2:ℝ)≤((2:ℕ):ℝ)*(w/(log w)^5) := by norm_num; linarith
    exact (show (2:ℝ)≤exp (2:ℝ) by linarith only [add_one_le_exp (2:ℝ)]).trans
      (exp_le_exp.mpr h2)
  · rw [←exp_nat_mul]
    apply exp_le_exp.mpr
    have hh : 4*(w/(log w)^5)≤w/100 := by
      calc
        _≤4*(w/400) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hw0.le (by norm_num) hpow') (by norm_num)
        _=_ := by ring
    simpa only [Nat.cast_ofNat] using hh

/-- Rich factor extraction at the exact manuscript order of magnitude.
The coarse true bounds R≤exp(w/100), exp(1.9w)≤Q₊≤exp(2.1w)
already suffice, so no fixed positive lower bound on α is required.
The hypotheses still require the actual many polynomial-zero points. -/
theorem actual_rich_factor
    (P : MvPolynomial (Fin 2) ℂ) (hP : P≠0) (D : ℕ) (hD : P.totalDegree≤D)
    {w R S Z:ℝ} (hw : 2000≤w) (hR : 0<R) (hRD : (D:ℝ)≤R)
    (hRu : R≤exp (w/100)) (hSlo : exp ((19/10:ℝ)*w)≤S)
    (hSHi : S≤exp ((21/10:ℝ)*w)) (hZ : 0<Z)
    (hZ2 : 2≤Z^2) (hZ4 : Z^4≤exp (w/100))
    (X : Finset (ℤ×ℤ)) (hX : X⊆complexSquarePoints P S)
    (hXlarge : S/Z^4≤(X.card:ℝ)) :
    ∃ F : MvPolynomial (Fin 2) ℂ, Irreducible F ∧ F∣P ∧ F.totalDegree=1 ∧
      S/(R*Z^6)<((X∩complexSquarePoints F S).card:ℝ) := by
  have hw0:0<w:=by linarith
  have hS0:0<S:=(exp_pos _).trans_le hSlo
  let M := S/(R*Z^6)
  have hM : 0≤M := by dsimp [M]; positivity
  have hd4 : (D:ℝ)^4≤exp (w/25) := by
    calc
      _≤R^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRD _
      _≤(exp (w/100))^4 := pow_le_pow_left₀ hR.le hRu _
      _=_ := by rw [←exp_nat_mul]; congr 1; push_cast; ring
  have hSp : S^((2:ℝ)/3)≤exp ((7/5:ℝ)*w) := by
    calc
      _≤(exp ((21/10:ℝ)*w))^((2:ℝ)/3) := rpow_le_rpow hS0.le hSHi (by norm_num)
      _=_ := by rw [rpow_def_of_pos (exp_pos _),log_exp];congr 1;ring
  have he1 : 1≤exp ((7/5:ℝ)*w) := by
    rw [←exp_zero];exact exp_le_exp.mpr (by linarith)
  have hnlin : 182*(D:ℝ)^4*(1+S^((2:ℝ)/3))≤364*exp ((36/25:ℝ)*w) := by
    calc
      _≤182*exp (w/25)*(2*exp ((7/5:ℝ)*w)) := by
        gcongr
        linarith
      _=364*exp ((36/25:ℝ)*w) := by
        rw [show 182*exp (w/25)*(2*exp ((7/5:ℝ)*w))=364*(exp (w/25)*exp ((7/5:ℝ)*w)) by ring,
          ←exp_add]
        congr 2; ring
  have hSratio : exp ((189/100:ℝ)*w)≤S/Z^4 := by
    apply (le_div_iff₀ (pow_pos hZ 4)).mpr
    calc
      _≤exp ((189/100:ℝ)*w)*exp (w/100) := mul_le_mul_of_nonneg_left hZ4 (exp_pos _).le
      _=exp ((19/10:ℝ)*w) := by rw [←exp_add];congr 1;ring
      _≤S := hSlo
  have hstrict : 364*exp ((36/25:ℝ)*w)<(1/2)*(S/Z^4) := by
    have hh : (728:ℝ)<exp ((45/100:ℝ)*w) := by
      linarith only [add_one_le_exp ((45/100:ℝ)*w),hw]
    have hp:=mul_lt_mul_of_pos_right hh (exp_pos ((36/25:ℝ)*w))
    rw [←exp_add,show (45/100:ℝ)*w+(36/25:ℝ)*w=(189/100:ℝ)*w by ring] at hp
    nlinarith only [hp,hSratio]
  have hlines : (D:ℝ)*M≤(1/2)*(S/Z^4) := by
    have hm : (D:ℝ)*M≤R*M := mul_le_mul_of_nonneg_right hRD hM
    calc
      _≤R*M := hm
      _=S/Z^6 := by dsimp [M];field_simp [hR.ne',hZ.ne']
      _≤_ := by
        rw [show (1/2:ℝ)*(S/Z^4)=(S/2)/Z^4 by ring]
        apply (div_le_div_iff₀ (pow_pos hZ 6) (pow_pos hZ 4)).mpr
        have h := mul_le_mul_of_nonneg_right hZ2 (show 0≤S*Z^4 by positivity)
        rw [show Z^6=Z^2*Z^4 by rw [←pow_add]] 
        nlinarith only [h]
  have hlarge : 182*(D:ℝ)^4*(1+S^((2:ℝ)/3))+(D:ℝ)*M<(X.card:ℝ) := by
    calc
      _≤364*exp ((36/25:ℝ)*w)+(D:ℝ)*M := add_le_add_left hnlin _
      _<(1/2)*(S/Z^4)+(D:ℝ)*M := add_lt_add_left hstrict _
      _≤S/Z^4 := by linarith only [hlines]
      _≤_ := hXlarge
  exact exists_rich_linear_factor P hP D hD S hS0.le X hX M hM hlarge

end
end DotJac20261227.DayRichFactor1953