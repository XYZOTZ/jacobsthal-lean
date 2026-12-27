import DotJac20261227.DayThinBetaRectangle230

open Filter Real
open scoped Topology
namespace DotJac20261227.DayThinEarlyScales230
open DotJac20261227.DayThinBetaRectangle230
noncomputable section

/-- The actual (1917) starting radius and early terminal 10v lead to
exactly the logarithmic scales required by the §173.2 split. -/
theorem actual_log_scales {δ ε:ℝ} (hδ:0  <  δ) (hε:0  <  ε) :
    ∀ᶠ w:ℝ in atTop,∀ R:ℝ,
      (4/5:ℝ)*w^δ  ≤  R → R  ≤  2*w^δ*(log w)^2 →
      0 < R+shift w ∧ δ*log w-1 ≤ log (R+shift w) ∧
      log (R+shift w) ≤ δ*log w+3*log (log w) ∧
      (∀ r : ℝ, (0 < r) → (r ≤ 10*log w+shift w) → log r ≤ ε*log w) := by
  have hlim : Tendsto (fun v:ℝ=>log v/v) atTop (𝓝 0) := by
    simpa only [rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (1:ℝ) (show 0  <  (1:ℝ) by norm_num)).tendsto_div_nhds_zero
  filter_upwards [uniform_shift_budget,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (max 10 (20/ε)),
    (hlim.comp tendsto_log_atTop).eventually_lt_const (half_pos hε)] with w hs hw hv hsmall
  intro R hRl hRu
  let v:=log w
  let D:=w^δ
  let r₀:=R+shift w
  change (4/5:ℝ)*D ≤ R at hRl
  change R ≤ 2*D*v^2 at hRu
  have hw0:0  <  w:=zero_lt_one.trans hw
  have hv10:10  ≤  v:=(le_max_left _ _).trans hv
  have hv0:0  <  v:=by linarith
  have hD:1  ≤  D:=one_le_rpow hw.le hδ.le
  have hD0:0  <  D:=zero_lt_one.trans_le hD
  have hr0:0  <  r₀:=by
    dsimp only [r₀]
    nlinarith only [hRl,hD,hs.1]
  have hσ1:shift w  ≤  1:=hs.2.2.1
  have hrLower:(4/5:ℝ)*D  ≤  r₀:=by dsimp [r₀];linarith only [hRl,hs.1]
  have hD2:1  ≤  D*v^2:=by
    have hv2:1  ≤  v^2:=by nlinarith only [hv10]
    simpa only [one_mul] using mul_le_mul hD hv2 (by norm_num : (0:ℝ) ≤ 1) hD0.le
  have hrUpper:r₀  ≤  3*D*v^2:=by dsimp [r₀];linarith only [hRu,hσ1,hD2]
  refine ⟨hr0,?_,?_,?_⟩
  · have hlog:=log_le_log (mul_pos (by norm_num : 0 < (4/5:ℝ)) hD0) hrLower
    rw [log_mul (by norm_num : (4/5:ℝ)≠0) hD0.ne',show log D=δ*v by
      unfold D v;rw [log_rpow hw0]] at hlog
    have hlow : -1  ≤  log (4/5:ℝ):=by
      have hh:=log_le_sub_one_of_pos (by norm_num : 0 < (5/4:ℝ))
      rw [show (5/4:ℝ)=(4/5:ℝ)⁻¹ by norm_num,log_inv] at hh
      norm_num at hh
      linarith
    linarith only [hlog,hlow]
  · have hlog:=log_le_log hr0 hrUpper
    rw [log_mul (by positivity : (3*D:ℝ)≠0) (pow_ne_zero _ hv0.ne'),
      log_mul (by norm_num : (3:ℝ)≠0) hD0.ne',
      show log D=δ*v by unfold D v;rw [log_rpow hw0],
      log_pow] at hlog
    have h3:log 3 ≤ log v:=log_le_log (by norm_num) (by linarith)
    norm_num at hlog
    linarith only [hlog,h3]
  · intro r hr hrU
    have h11:r ≤ 11*v:=by linarith only [hrU,hσ1,hv10]
    have hlog:=log_le_log hr h11
    rw [log_mul (by norm_num : (11:ℝ)≠0) hv0.ne'] at hlog
    have hlogv : log v ≤ ε*v/2:=by
      have hh:= (div_le_iff₀ hv0).mp hsmall.le
      linarith
    have hεv:20 ≤ ε*v:=by
      have hh:= (div_le_iff₀ hε).mp ((le_max_right _ _).trans hv)
      linarith
    have h11log:log 11 ≤ 10:=by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 11)]
    linarith only [hlog,hlogv,hεv,h11log]

#print axioms actual_log_scales
end
end DotJac20261227.DayThinEarlyScales230
