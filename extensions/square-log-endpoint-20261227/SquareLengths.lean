import SieveTransfer
import Mathlib.Tactic.LinearCombination
open Filter Real
open scoped Topology
namespace JacobsthalQueue
noncomputable section
def squareLength (d z : ℝ) : ℕ := ⌊squareScale d z⌋₊
def squareRate (z : ℝ) := (log (log z))^2 / (log z)^2

theorem square_length_bounds {d : ℝ} (hd : 0<d) :
    ∀ᶠ z : ℝ in atTop, 2*z*√z ≤ (squareLength d z:ℝ) ∧
      squareScale d z / 2 ≤ (squareLength d z:ℝ) ∧
      (squareLength d z:ℝ) ≤ squareScale d z ∧ (squareLength d z:ℝ) ≤ z^2/4 := by
  have hw := tendsto_log_atTop
  have hv := hw.comp hw
  have hs := hw.eventually ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ)<1 by norm_num)).bound
    (show 0<1/(4*d) by positivity))
  filter_upwards [hs,eventually_ge_atTop (4:ℝ),hw.eventually_ge_atTop (4*log 4),
    hv.eventually_ge_atTop 1,hv.eventually_ge_atTop (log 4/d)] with z h hz hl hv1 hv2
  change 1≤log (log z) at hv1
  change log 4/d≤log (log z) at hv2
  have hz0 : 0<z := by linarith
  have hz1 : 1<z := by linarith
  have hw0 := log_pos hz1
  have hsqr := sqrt_pos.mpr hz0
  have hsqr1 := one_le_sqrt.mpr hz1.le
  have hx : (log (log z))^2 ≤ 1/(4*d) * log z := by
    simpa only [rpow_two,rpow_one,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hw0.le] using h
  have hx' := (le_div_iff₀ (show 0<4*d by positivity)).mp (show (log (log z))^2 ≤ log z/(4*d) from hx.trans_eq (by ring))
  have he := exp_le_exp.mpr (show log 4-log z/2≤ -d*(log (log z))^2 by linarith)
  rw [exp_sub, exp_log (by norm_num : (0:ℝ)<4),←log_sqrt hz0.le,exp_log hsqr] at he
  have hlo : 4*z*√z ≤ squareScale d z := by
    calc
      _ = z^2*(4/√z) := by
        rw [←mul_div_assoc]
        apply (eq_div_iff hsqr.ne').mpr
        calc
          _ = 4*z*(√z)^2 := by ring
          _ = _ := by rw [Real.sq_sqrt hz0.le];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg z)
  have hh := (div_le_iff₀ hd).mp hv2
  have hh' : log 4≤d*(log (log z))^2 := by
    have hq : log (log z)≤(log (log z))^2 := by nlinarith [sq_nonneg (log (log z)-1)]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hq hd.le]
  have hu := exp_le_exp.mpr (neg_le_neg hh')
  rw [exp_neg (log 4),exp_log (by norm_num : (0:ℝ)<4)] at hu
  have hu' : exp (-d*(log (log z))^2) ≤ (4:ℝ)⁻¹ := by simpa only [neg_mul] using hu
  have hs0 : 0≤squareScale d z := by unfold squareScale; positivity
  have hfloor := Nat.lt_floor_add_one (squareScale d z)
  have hmul : 1≤z*√z := one_le_mul_of_one_le_of_one_le hz1.le hsqr1
  unfold squareLength
  refine ⟨by nlinarith only [hfloor,hlo,hmul],by nlinarith only [hfloor,hlo,hmul],Nat.floor_le hs0,?_⟩
  apply (Nat.floor_le hs0).trans
  calc
    _ ≤ z^2*(4:ℝ)⁻¹ := mul_le_mul_of_nonneg_left hu' (sq_nonneg z)
    _ = _ := by ring

theorem square_log_gap {d : ℝ} (hd : 0<d) :
    Tendsto (fun z => (2*log z-log (squareLength d z:ℝ))/(log (log z))^2) atTop (𝓝 d) := by
  have hv := tendsto_log_atTop.comp tendsto_log_atTop
  have hv2 : Tendsto (fun z : ℝ => (log (log z))^2) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hv
    filter_upwards [hv.eventually_ge_atTop 1] with z hz
    change 1≤log (log z) at hz
    change log (log z) ≤ (log (log z))^2
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (by linarith : 0 ≤ log (log z))]
  have hup := ((tendsto_const_nhds (x:=log 2)).div_atTop hv2).const_add d
  rw [add_zero] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  all_goals
    filter_upwards [square_length_bounds hd,eventually_gt_atTop (1:ℝ),hv.eventually_gt_atTop 0] with z hz hz1 hp
    change 0<log (log z) at hp
    have hz0 := zero_lt_one.trans hz1
    have hY : 0<(squareLength d z:ℝ) := lt_of_lt_of_le (by positivity : 0<2*z*√z) hz.1
    have hs : 0<squareScale d z := by unfold squareScale; positivity
    have he : log (squareScale d z)=2*log z-d*(log (log z))^2 := by
      unfold squareScale;rw [log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp];push_cast;ring
  · have hh := log_le_log hY hz.2.2.1
    rw [he] at hh
    exact (le_div_iff₀ (sq_pos_of_pos hp)).mpr (by linarith)
  · have hh := log_le_log (half_pos hs) hz.2.1
    rw [log_div hs.ne' (by norm_num),he] at hh
    try dsimp
    rw [div_le_iff₀ (sq_pos_of_pos hp)]
    rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')]
    linarith

theorem square_slope_scale : Tendsto (fun z : ℝ => (log (log z))^2/log z) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero.comp tendsto_log_atTop
  simpa only [Function.comp_def,rpow_two,rpow_one] using h
end
end JacobsthalQueue
