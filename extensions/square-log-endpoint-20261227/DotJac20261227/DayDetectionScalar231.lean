import DotJac20261227.DayThinTestingTotal230
import DotJac20261227.DayThinTerminal231

open Real Filter Finset
open scoped Topology BigOperators
namespace DotJac20261227.DayDetectionScalar231
open DotJac20261227.DayThinTestingTotal230 DotJac20261227.DayEarlyBadPrefix230
open DotJac20261227.DayThinActualRetention230
noncomputable section

/-- Actual asymptotic error budget in (1938), at the exact original
strict slack. The polynomial first-failure and per-layer losses are
absorbed uniformly with room, without weakening the target coefficient. -/
theorem detection_error_budget {δ lam C K:ℝ} (hδ:0 < δ) (hδ':δ < 1)
    (hSlack:μ*lam < δ-δ^2/2) (hC:0 ≤ C) (hK:0 ≤ K):
    ∀ᶠ w:ℝ in atTop,∀ (R:ℝ) (e₀:Bool),
      (4/5:ℝ)*w^δ ≤ R → R ≤ 2*w^δ*(log w)^2 →
      (if e₀ then 2*cutoffBeta w δ ≤ R else cutoffBeta w δ ≤ R) →
      ((height w+1:ℕ):ℝ)*(C/w^6+(K+1)/w^9)+C*terminalMass w δ R lam e₀ <
        1/((w^δ)^2*(log w)^12) := by
  let η:ℝ:=1/(4*(C+1))
  have hη:0 < η:=by dsimp [η];positivity
  have hlim : Tendsto (fun v:ℝ=>10*(C+K+1)*(v^13*exp (-4*v))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (exp_absorbs_pow 13 (show 0 < (4:ℝ) by norm_num)).const_mul (10*(C+K+1))
  filter_upwards [actual_truncation_little_o hδ hδ' hSlack η hη,
    (hlim.comp tendsto_log_atTop).eventually_lt_const (show (0:ℝ) < 1/4 by norm_num),
    tendsto_log_atTop.eventually_ge_atTop (1:ℝ),eventually_gt_atTop (1:ℝ)] with w htr hsmall hv hw
  intro R e₀ hRlo hRhi hroot
  let v:=log w
  let D:=w^δ
  have hw0:=zero_lt_one.trans hw
  have hv0:0 < v:=log_pos hw
  have hD0:0 < D:=rpow_pos_of_pos hw0 _
  have hD:D ≤ w:= (rpow_le_rpow_of_exponent_le hw.le hδ'.le).trans_eq (rpow_one w)
  have hn:((height w+1:ℕ):ℝ) ≤ 10*v:=by
    unfold height
    push_cast
    have hh:=Nat.ceil_lt_add_one (show 0 ≤ 8*v by positivity)
    linarith
  have hratio:(K+1)/w^9 ≤ (K+1)/w^6:=div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ hw.le (by norm_num))
  have hpoly:((height w+1:ℕ):ℝ)*(C/w^6+(K+1)/w^9) ≤ (10*v)*((C+K+1)/w^6):=by
    calc
      _ ≤ (10*v)*(C/w^6+(K+1)/w^9):=mul_le_mul_of_nonneg_right hn (by positivity)
      _ ≤ (10*v)*(C/w^6+(K+1)/w^6):=mul_le_mul_of_nonneg_left (by linarith only [hratio]) (by positivity)
      _=_:=by ring
  have hexp:exp (-4*v)=1/w^4:=by
    rw [show -4*v = -(4*v) by ring,exp_neg,show (4:ℝ)*v=(4:ℕ)*v by norm_num,exp_nat_mul]
    change (exp (log w)^4)⁻¹=1/w^4
    rw [exp_log hw0,one_div]
  have hscale:((height w+1:ℕ):ℝ)*(C/w^6+(K+1)/w^9)*(D^2*v^12) < 1/4:=by
    calc
      _ ≤ (10*v)*((C+K+1)/w^6)*(D^2*v^12):=mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ ≤ (10*v)*((C+K+1)/w^6)*(w^2*v^12):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0.le hD 2) (by positivity)) (by positivity)
      _=10*(C+K+1)*(v^13*exp (-4*v)):=by rw [hexp];field_simp [hw0.ne']
      _ < _:=hsmall
  have hterm:=htr R e₀ hRlo hRhi hroot
  have hCη:C*η ≤ 1/4:=by
    dsimp [η]
    have hh:0 < 4*(C+1):=by positivity
    rw [mul_one_div]
    exact (div_le_iff₀ hh).mpr (by nlinarith)
  have hterm' : C*terminalMass w δ R lam e₀*(D^2*v^12) ≤ 1/4:=by
    calc
      _=C*(terminalMass w δ R lam e₀*D^2*v^12):=by ring
      _ ≤ C*η:=mul_le_mul_of_nonneg_left hterm hC
      _ ≤ _:=hCη
  have hscalePos:0 < D^2*v^12:=by positivity
  change _ < 1/(D^2*v^12)
  apply (lt_div_iff₀ hscalePos).mpr
  rw [add_mul]
  linarith only [hscale,hterm']

#print axioms detection_error_budget
end
end DotJac20261227.DayDetectionScalar231
