import DotJac20261227.Eq1946SmallPrimeBridgeDraft
import DotJac20261227.Eq1962SparsePrimeBin

/-! Actual moving ξ=w⁻²⁰ and Z=exp(w/v⁵). Unlike the old fixed ξ
source estimates, every finite small-height width, integer envelope,
and tested-modulus bound is uniform in the source bin and population. -/
namespace DotJac20261227.Eq1946SmallMovingScales
open Finset Filter
open OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1946SmallPrimeBridgeDraft
open DotJac20261227.Eq1962SparsePrimeBin
open scoped BigOperators Topology
noncomputable section

def xi (v : ℝ) : ℝ := 1/(Real.exp v)^20
def Z (v : ℝ) : ℝ := Real.exp (Real.exp v/v^5)

theorem xi_log (v : ℝ) : Real.log (xi v)=-20*v := by
  unfold xi
  rw [Real.log_div (by norm_num) (pow_ne_zero _ (Real.exp_ne_zero _)),Real.log_one,Real.log_pow,Real.log_exp]
  norm_num

theorem xi_bounds (v : ℝ) (hv : 0≤v) : 0<xi v ∧ xi v≤1 := by
  unfold xi
  refine ⟨by positivity,?_⟩
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (Real.one_le_exp hv))

theorem xi_ge_inverse_Z (v : ℝ) (hv : 0<v) (he : 20*v^6≤Real.exp v) : 1/Z v≤xi v := by
  have hZpos : 0<Z v := by unfold Z; positivity
  have hxipos := (xi_bounds v hv.le).1
  apply (Real.log_le_log_iff (by positivity) hxipos).mp
  rw [Real.log_div (by norm_num) hZpos.ne',Real.log_one,xi_log,Z,Real.log_exp]
  have hh : 20*v≤Real.exp v/v^5 := (le_div_iff₀ (by positivity)).mpr (by
    convert he using 1; ring)
  linarith

theorem actual_modulus_bound (v R C : ℝ) (M0 : ℕ) (hv : 0<v) (hR : 1<R) (hM : 0<M0)
    (_hC : 0≤C) (hlog : Real.log (M0:ℝ)≤C*Real.exp v/v^10)
    (hRlog : Real.exp v/(10^5*v^2)≤Real.log R) (hpow : 2000000*C≤v^8) :
    (M0:ℝ)≤R^((1:ℝ)/20) := by
  have hRpos : 0<R := by linarith
  apply (Real.log_le_log_iff (by exact_mod_cast hM) (Real.rpow_pos_of_pos hRpos _)).mp
  rw [Real.log_rpow hRpos]
  have h1 : C*Real.exp v/v^10≤(1:ℝ)/20*(Real.exp v/(10^5*v^2)) := by
    have he : (1:ℝ)/20*(Real.exp v/(10^5*v^2))=Real.exp v/(2000000*v^2) := by ring
    rw [he]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hpow (show 0≤Real.exp v*v^2 by positivity)
    nlinarith only [hh]
  exact hlog.trans (h1.trans (mul_le_mul_of_nonneg_left hRlog (by norm_num)))

/-- The real geometric envelope has enough integer rows even inside the
very small shrinking bin. Original scale T*>w^(D v^4), equivalently
log T*>D v^5, yields the exact floor-model budgets used by SmallScale. -/
theorem actual_integer_model (v D R : ℝ) (H : ℕ) (C0 : ℤ)
    (hv : 100≤v) (hD : 1≤D) (hR : 0<R) (hH : 0<H)
    (hTlog : D*v^5≤Real.log (totalScale R (H:ℝ) (C0:ℝ))) :
    2≤ modelLength R (xi v) (H:ℝ) (C0:ℝ) ∧
    0<envelopeSize R (xi v) H C0 ∧
    D*v^5-21*v≤Real.log (envelopeSize R (xi v) H C0) ∧
    Real.log H≤Real.log (envelopeSize R (xi v) H C0)+v := by
  let Y := modelLength R (xi v) (H:ℝ) (C0:ℝ)
  let T := totalScale R (H:ℝ) (C0:ℝ)
  let J := envelopeSize R (xi v) H C0
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  obtain ⟨hxi,hxi1⟩ := xi_bounds v (by linarith)
  have hYL := modelLength_bounds R (xi v) (H:ℝ) (C0:ℝ) hR hxi.le hxi1 hHr
  have hYp : 0<Y := hHr.trans_le hYL.1
  have hTp : 0<T := hHr.trans_le (le_max_left _ _)
  have hlog := Real.log_le_log (mul_pos hxi hTp) hYL.2
  rw [Real.log_mul hxi.ne' hTp.ne',xi_log] at hlog
  have hLow : D*v^5-20*v≤Real.log Y := by linarith only [hTlog,hlog]
  have hlog2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hv1 : 1≤v := by linarith
  have hv4 : 100^4≤v^4 := pow_le_pow_left₀ (by norm_num) hv 4
  have hpow : 100^4*v≤v^5 := by
    have hh := mul_le_mul_of_nonneg_right hv4 (show 0≤v by linarith)
    rw [show v^4*v=v^5 by ring] at hh
    exact hh
  have hDv : v^5≤D*v^5 := le_mul_of_one_le_left (by positivity) hD
  have hY2 : 2≤Y := (Real.log_le_log_iff (by norm_num) hYp).mp (by
    nlinarith only [hLow,hlog2,hpow,hDv,hv])
  have hArea := integer_area R (xi v) H C0 hR hxi hH hY2
  have hJp : 0<(J:ℝ) := by exact_mod_cast hArea.1
  have hJlog := Real.log_le_log (show 0<Y/2 by positivity) hArea.2.1
  rw [Real.log_div hYp.ne' (by norm_num : (2:ℝ)≠0)] at hJlog
  have hHlog := Real.log_le_log hHr hYL.1
  refine ⟨hY2,hArea.1,?_,?_⟩
  · linarith only [hLow,hJlog,hlog2,hv1]
  · linarith only [hHlog,hJlog,hlog2,hv1]

/-- All scalar hypotheses are simultaneous and moving; constants are
independent of the source selected finite set. C is the absolute (1932)
log-product constant, not a function of the particular population. -/
theorem actual_small_scales (C : ℝ) (hC : 0≤C) :
    ∀ᶠ v : ℝ in atTop, ∀ (R D : ℝ) (H M0 : ℕ) (C0 : ℤ),
      1<R → 1≤D → 0<H → 0<M0 →
      Real.exp v/(10^5*v^2)≤Real.log R →
      Real.log (M0:ℝ)≤C*Real.exp v/v^10 →
      totalScale R (H:ℝ) (C0:ℝ)/(H:ℝ)≤(Z v)^12 →
      D*v^5≤Real.log (totalScale R (H:ℝ) (C0:ℝ)) →
      (M0:ℝ)≤R^((1:ℝ)/20) ∧ R^((19:ℝ)/20)≤primeWidth R (xi v) (H:ℝ) (C0:ℝ) ∧
      2≤ modelLength R (xi v) (H:ℝ) (C0:ℝ) ∧
      0<envelopeSize R (xi v) H C0 ∧
      D*v^5-21*v≤Real.log (envelopeSize R (xi v) H C0) ∧
      Real.log H≤Real.log (envelopeSize R (xi v) H C0)+v := by
  have hE : ∀ᶠ v : ℝ in atTop,20*v^6≤Real.exp v := by
    have h := (Real.isLittleO_pow_exp_atTop (n:=6)).bound (by norm_num : (0:ℝ)<1/20)
    filter_upwards [h,eventually_ge_atTop (0:ℝ)] with v hv hp
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (Real.exp_pos _).le] at hv
    linarith
  filter_upwards [hE,eventually_ge_atTop (max 26000000 (max 100 (2000000*C)))] with v he hv
  intro R D H M0 C0 hR hD hH hM hRlog hMlog hratio hTlog
  have hv100 : 100≤v := (le_max_left _ _).trans ((le_max_right _ _).trans hv)
  have hv1 : 1≤v := by linarith
  have hvp : 0<v := by linarith
  have hp8 : 2000000*C≤v^8 := ((le_max_right _ _).trans ((le_max_right _ _).trans hv)).trans (le_self_pow₀ hv1 (by norm_num))
  have hp3 : 26000000≤v^3 := ((le_max_left _ _).trans hv).trans (le_self_pow₀ hv1 (by norm_num))
  obtain ⟨hxpos,hxle⟩ := xi_bounds v hvp.le
  have hMbound := actual_modulus_bound v R C M0 hvp hR hM hC hMlog hRlog hp8
  have hZLog := actual_logZ_bound (Real.exp v) v R (Z v) (Real.exp_pos _) hvp
    (by unfold Z; rw [Real.log_exp]) hRlog hp3
  have hWidth := width_lower_from_log R (xi v) (H:ℝ) (C0:ℝ) (Z v) hR hxpos hxle
    (by exact_mod_cast hH) (by unfold Z; positivity) (xi_ge_inverse_Z v hvp he) hratio hZLog
  exact ⟨hMbound,hWidth,actual_integer_model v D R H C0 hv100 hD (by linarith) hH hTlog⟩

end
end DotJac20261227.Eq1946SmallMovingScales
