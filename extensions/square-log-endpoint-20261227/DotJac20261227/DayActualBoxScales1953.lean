import DotJac20261227.DayFirstStructured1953
import DotJac20261227.DayFinalCandidateAggregate1948
import DotJac20261227.DayCriticalDecimal
import DotJac20261227.Eq1946ActualSchemeCofactorGeometry

open Finset Filter Real
open scoped BigOperators Topology
namespace DotJac20261227.DayActualBoxScales1953
open DotJac20261227.DayActualCRTGroup1953 DotJac20261227.DayCanonicalCommonScale1951
open DotJac20261227.Eq1946ActualSchemeBoxTransport DotJac20261227.DayFinalCandidateAggregate1948
noncomputable section
open Classical

theorem actual_box_scales:∀ᶠ w:ℝ in atTop,
    2≤(groupScale w)^2 ∧ (groupScale w)^4≤exp (w/100) ∧ exp (enclosure w)≤2:=by
  have hsmall:=(isLittleO_log_rpow_rpow_atTop (5:ℝ) (show 0<(1:ℝ) by norm_num)).bound (show 0<(1:ℝ) by norm_num)
  filter_upwards [hsmall,eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_ge_atTop (10:ℝ)] with w hs hw hv
  let v:=log w
  have hw0:0<w:=by linarith
  have hv0:0<v:=by change 10≤v at hv;linarith
  have hs':v^5≤w:=by
    have h : |v^5|≤w := by
      simpa only [v,Real.norm_eq_abs,abs_of_pos hw0,one_mul,rpow_one,show (5:ℝ)=(5:ℕ) by norm_num,rpow_natCast] using hs
    exact (le_abs_self _).trans h
  have hvbig:400≤v^5:=by
    calc
      _≤(10:ℝ)^5:=by norm_num
      _≤_:=pow_le_pow_left₀ (by norm_num) hv _
  have hZ:2≤groupScale w:=by
    unfold groupScale
    have h1:1≤w/v^5:=(one_le_div (pow_pos hv0 _)).mpr hs'
    calc
      _≤exp 1:=by have h:=Real.add_one_le_exp (1:ℝ); norm_num at h;exact h
      _≤_:=exp_le_exp.mpr h1
  have hZ4:(groupScale w)^4≤exp (w/100):=by
    unfold groupScale
    rw [←exp_nat_mul]
    apply exp_le_exp.mpr
    push_cast
    apply (le_div_iff₀ (show 0<(100:ℝ) by norm_num)).mpr
    change 4*(w/v^5)*100≤w
    calc
      _=(400*w)/v^5:=by ring
      _≤w:=(div_le_iff₀ (pow_pos hv0 5)).mpr (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hvbig hw0.le)
  have hvle:v≤w:=log_le_self (by linarith)
  have hη:enclosure w≤1/2:=by
    unfold enclosure
    apply (div_le_iff₀ (pow_pos hw0 _)).mpr
    have hceil:=Nat.ceil_lt_add_one (show 0≤100*log w by positivity)
    have h1:100*v+1≤101*w:=by linarith
    have hpow:202≤w^19:=by
      calc
        _≤(2:ℝ)^19:=by norm_num
        _≤_:=pow_le_pow_left₀ (by norm_num) hw _
    rw [show w^20=w^19*w by rw [←pow_succ]]
    nlinarith only [hceil,h1,mul_le_mul_of_nonneg_right hpow hw0.le]
  refine ⟨by nlinarith [sq_nonneg (groupScale w-2)],hZ4,?_⟩
  rw [←exp_log (show 0<(2:ℝ) by norm_num)]
  exact exp_le_exp.mpr (hη.trans (by linarith only [DotJac20261227.DayCriticalDecimal.log_two_precise.1]))

lemma box_weight_enclosure {w R L:ℝ} {P Q:Finset ℕ} (_hw:1<w)
    (hR:0<R) (hL:0<L) (hexp:exp (enclosure w)≤2)
    (h:∀pq∈P×ˢQ,R*L≤(pq.1*pq.2:ℕ) ∧ (pq.1*pq.2:ℕ)≤exp (enclosure w)*(R*L)):
    let lo:=1/(exp (enclosure w)*(R*L))
    0<lo ∧ ∀pq∈P×ˢQ,lo≤pairWeight pq ∧ pairWeight pq≤2*lo:=by
  dsimp only
  let lo:=1/(exp (enclosure w)*(R*L))
  have hlo:0<lo:=by dsimp [lo];positivity
  refine ⟨hlo,?_⟩
  intro pq hpq
  have hp0:0<((pq.1*pq.2:ℕ):ℝ):=(mul_pos hR hL).trans_le (h pq hpq).1
  have hRL:0<R*L:=mul_pos hR hL
  refine ⟨?_,?_⟩
  · unfold pairWeight
    exact one_div_le_one_div_of_le hp0 (h pq hpq).2
  · calc
      _≤1/(R*L):=one_div_le_one_div_of_le hRL (h pq hpq).1
      _=exp (enclosure w)*lo:=by unfold lo;field_simp [hR.ne',hL.ne',(exp_pos _).ne']
      _≤2*lo:=mul_le_mul_of_nonneg_right hexp hlo.le

lemma candidate_power {w:ℝ} (hw:2≤w):1/w^6+2/w^23≤w^(-5:ℝ):=by
  have hw0:0<w:=by linarith
  have hw1:1≤w:=by linarith
  have hpow:2≤w^17:=by
    calc
      _≤w:=hw
      _=w^1:=by simp
      _≤_:=pow_le_pow_right₀ hw1 (by norm_num)
  have hsmall:2/w^23≤1/w^6:=by
    apply (div_le_div_iff₀ (pow_pos hw0 _) (pow_pos hw0 _)).mpr
    rw [one_mul,show w^23=w^17*w^6 by rw [←pow_add]]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  calc
    _≤2/w^6:=by linarith only [hsmall,show (2:ℝ)/w^6=1/w^6+1/w^6 by ring]
    _≤w/w^6:=div_le_div_of_nonneg_right hw (by positivity)
    _=w^(1:ℝ)/w^(6:ℝ):=by
      rw [rpow_one]
      have h6 : w^(6:ℝ)=w^(6:ℕ) := rpow_natCast w 6
      rw [h6]
    _=w^(-5:ℝ):=by rw [←rpow_sub hw0];norm_num

#print axioms actual_box_scales
#print axioms box_weight_enclosure
#print axioms candidate_power
end
end DotJac20261227.DayActualBoxScales1953