import DotJac20261227.DayUpper170
import DotJac20261227.DayLossScale170

open Filter Real JacobsthalQueue.FinalBridge226
open scoped Topology
namespace DotJac20261227.DayWindowRoot170
open DotJac20261227.DayLossScale170
noncomputable section

def shiftedR (Y : ℕ) (lam z : ℝ) := log (Y:ℝ)/log (log z)+lam*log (log z) + (log z)^(-8:ℝ)

def shiftedRatio (Y : ℕ) (lam z : ℝ) := shiftedR Y lam z / rootWindow z

/-- Unlike rootRatio of the sieve model, this is the genuine source
continuous history's shifted radius divided by the previous cutoff B. -/
theorem shifted_ratio_tends_two {Y : ℝ→ℕ} (hY : Growth Y) (lam : ℝ) :
    Tendsto (fun z=>shiftedRatio (Y z) lam z) atTop (𝓝 2) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (show 0<(9:ℝ) by norm_num)).tendsto_div_nhds_zero.comp tendsto_log_atTop
  have hs : Tendsto (fun z : ℝ => log (log z)/(log z)^(9:ℕ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one,show (9:ℝ)=((9:ℕ):ℝ) by norm_num,rpow_natCast] using hsmall
  have h := (hY.add (shiftScale_zero.const_mul lam)).add hs
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [rate_pos,(tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with z hz hv
  change 0<log (log z) at hv
  unfold s shiftScale shiftedRatio shiftedR rootWindow
  rw [rpow_neg hz.2.2.le,show (8:ℝ)=((8:ℕ):ℝ) by norm_num,rpow_natCast]
  field_simp [hz.2.2.ne',hv.ne']

/-- All genuine starting assumptions used by the fixed/growing horizon
missed-window estimates hold at actual Y, even including the fixed positive
shift w^-8. No chosen abstract root ratio is an additional input. -/
theorem source_window_root {Y : ℝ→ℕ} (hY : Growth Y) (lam c : ℝ) (hc : c<1) :
    ∀ᶠ z : ℝ in atTop,
      199/100≤ shiftedRatio (Y z) lam z ∧ shiftedRatio (Y z) lam z≤3 ∧
      (log z)^c≤ shiftedR (Y z) lam z ∧ rootWindow z/2≤ shiftedR (Y z) lam z ∧
      rootWindow z=shiftedR (Y z) lam z/shiftedRatio (Y z) lam z := by
  have h := shifted_ratio_tends_two hY lam
  have hpow := (isLittleO_log_rpow_atTop (show 0<1-c by linarith)).bound (show (0:ℝ)<1 by norm_num)
  have hpow' : ∀ᶠ z : ℝ in atTop, ‖log (log z)‖ ≤ 1 * ‖(log z)^(1-c)‖ := tendsto_log_atTop.eventually hpow
  filter_upwards [h.eventually_const_lt (show (199/100:ℝ)<2 by norm_num),
    h.eventually_lt_const (show (2:ℝ)<3 by norm_num),hpow',
    tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with z hr htop hpow hw hv
  let w:=log z
  let v:=log w
  have hw0 : 0<w := zero_lt_one.trans hw
  have hv0 : 0<v := hv
  have hB : 0<rootWindow z := div_pos hw0 hv0
  have hR : rootWindow z<shiftedR (Y z) lam z := by
    have h1 : 1<shiftedR (Y z) lam z/rootWindow z := by
      change 199/100 < shiftedR (Y z) lam z/rootWindow z at hr
      linarith only [hr]
    simpa only [one_mul] using (lt_div_iff₀ hB).mp h1
  have hV : v≤w^(1-c) := by
    simpa only [v,w,Function.comp_apply,Real.norm_eq_abs,abs_of_pos hv0,
     abs_of_pos (rpow_pos_of_pos hw0 _),one_mul] using hpow
  have hbase : w^c≤ rootWindow z := by
    change _≤w/v
    apply (le_div_iff₀ hv0).mpr
    exact (mul_le_mul_of_nonneg_left hV (rpow_pos_of_pos hw0 _).le).trans_eq
      (by rw [←rpow_add hw0,show c+(1-c)=1 by ring,rpow_one])
  refine ⟨hr.le,htop.le,hbase.trans hR.le,by linarith only [hB,hR],?_⟩
  have hRpos : 0<shiftedR (Y z) lam z := hB.trans hR
  unfold shiftedRatio
  field_simp [hB.ne',hRpos.ne']

end
end DotJac20261227.DayWindowRoot170
