import DotJac20261227.Eq1946ActualSchemeCandidateClosure
import DotJac20261227.DayCanonicalCommonScale1951

/-! Tight genuine selected denominator scale at every low reached node:
its real product is exp((2+o(1)) log z), not a guessed independent bound. -/
namespace DotJac20261227.Eq1946ActualSchemeLowProduct
open Finset Filter Real
open scoped Topology BigOperators
open DotJac20261227.DayCanonicalActualOuterLow1912 DotJac20261227.DayCanonicalCriticalActual170
open DotJac20261227.DayCanonicalOuterMass1911 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayProductTraceMass170
open JacobsthalQueue.FinalBridge226
noncomputable section

theorem actual_Y_upper_two {d:ℝ} (hd:0<d) :
    ∀ᶠ z:ℝ in atTop,(Yd d z:ℝ)≤exp (2*log z) := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz
  have hz0:=zero_lt_one.trans hz
  unfold Yd JacobsthalQueue.squareLength JacobsthalQueue.squareScale
  calc
    _≤z^2*exp (-d*(log (log z))^2):=Nat.floor_le (by positivity)
    _≤z^2:=mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hd.le (sq_nonneg (log (log z)))]))
    _=exp (2*log z):=by
      rw [←rpow_natCast z 2,rpow_def_of_pos hz0]
      congr 1
      push_cast
      ring

theorem actual_low_product_bounds {d lam δ:ℝ}
    (hd:0<d) (hlam:0<lam) (hδ:0<δ) (hδ':δ<1) :
    ∀ᶠ z:ℝ in atTop,∀stop:Stop,∀t∈outerH (Yd d z) lam z δ stop,
      outerR (Yd d z) lam z δ t≤(log z)^δ*(log (log z))^2 →
      exp ((198/100:ℝ)*log z)≤(primeProduct t.1:ℝ) ∧
      (primeProduct t.1:ℝ)≤exp (2*log z) := by
  have hy:= JacobsthalQueue.Canonical226.square_growth hd
  have hYlo:=hy.eventually_const_lt (show (199/100:ℝ)<2 by norm_num)
  have hsm:=(isLittleO_log_rpow_rpow_atTop (3:ℝ) (show 0<1-δ by linarith)).bound (show 0<(1/200:ℝ) by norm_num)
  filter_upwards [actual_outer_low_fields hd hδ hδ' hlam,actual_Y_upper_two hd,hYlo,
    tendsto_log_atTop.eventually hsm,tendsto_log_atTop.eventually_gt_atTop (1:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with z hfields hYhi hYlow hsmall hw hv
  intro stop t ht hlow
  let w:=log z
  let v:=log w
  let Y:=Yd d z
  let p:ℝ:=primeProduct t.1
  let r:=log ((Y:ℝ)/p)/v
  have hw0:=zero_lt_one.trans hw
  change 1≤v at hv
  have hv0:0<v:=by linarith
  obtain ⟨hY,hsel,_,_,hrhi,hrlo,_,_,_⟩:=hfields stop t ht hlow
  have hY0:0<(Y:ℝ):=by exact_mod_cast hY
  have hp0:0<p:=by
    unfold p primeProduct
    rw [Nat.cast_prod]
    exact prod_pos (fun q hq=>by exact_mod_cast (hsel q hq).1.pos)
  have hrhi':r≤2*w^δ*v^2:=by
    change log ((Y:ℝ)/p)/v≤_
    simpa only [p,primeProduct,Nat.cast_prod,mul_assoc] using hrhi
  have hrlo':v^6<r:=by
    change v^6<log ((Y:ℝ)/p)/v
    simpa only [p,primeProduct,Nat.cast_prod] using hrlo
  have hrv : 0≤log ((Y:ℝ)/p) := by
    have hr0:0<r:=(by positivity : 0<v^6).trans hrlo'
    exact (div_pos_iff.mp hr0).elim (fun h=>h.1.le) (fun h=>False.elim ((not_lt_of_ge hv0.le) h.2))
  have hrbound:log ((Y:ℝ)/p)≤w/100:=by
    have hh:log ((Y:ℝ)/p)≤(2*w^δ*v^2)*v:=(div_le_iff₀ hv0).mp hrhi'
    have hs':v^3≤(1/200:ℝ)*w^(1-δ):=by
      simpa only [v,w,Real.norm_eq_abs,abs_of_nonneg (show 0≤v^3 by positivity),abs_of_pos (rpow_pos_of_pos hw0 _),
        show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast] using hsmall
    calc
      _≤_:=hh
      _=2*w^δ*v^3:=by ring
      _≤2*w^δ*((1/200:ℝ)*w^(1-δ)):=mul_le_mul_of_nonneg_left hs' (by positivity)
      _=w/100:=by rw [show 2*w^δ*((1/200:ℝ)*w^(1-δ))=(1/100:ℝ)*(w^δ*w^(1-δ)) by ring,←rpow_add hw0];norm_num [w,div_eq_mul_inv,mul_comm]
  have hYlow':(199/100:ℝ)*w≤log (Y:ℝ):=by
    change (199/100:ℝ)<log (Y:ℝ)/w at hYlow
    exact (lt_div_iff₀ hw0).mp hYlow |>.le
  rw [log_div hY0.ne' hp0.ne'] at hrv hrbound
  have hpLog:(198/100:ℝ)*w≤log p:=by linarith only [hYlow',hrbound]
  have hpLe : p≤(Y:ℝ):=(log_le_log_iff hp0 hY0).mp (by linarith only [hrv])
  exact ⟨(exp_le_exp.mpr hpLog).trans_eq (exp_log hp0),hpLe.trans hYhi⟩

end
end DotJac20261227.Eq1946ActualSchemeLowProduct
