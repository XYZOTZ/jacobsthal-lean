import SquareDeletion
import JacobsthalResearch.SieveAnalysis
import OAI.NumberTheory.Jacobsthal.Sieve.SurvivorResidueShift

open Filter Real OAI.Erdos970 NumberTheoryLean
open LargePrimeDeletion SurvivorResidueShift
open scoped Topology Asymptotics
namespace JacobsthalQueue.Canonical226
open JacobsthalResearch JacobsthalResearch.Sieve
noncomputable section

theorem square_growth {d : ℝ} (hd : 0<d) : Growth (squareLength d) := by
  have ht := ((square_log_gap hd).mul square_slope_scale).const_sub 2
  rw [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1] with z hz
  have hv := log_pos hz
  have hw : 0<log z := by linarith
  simp only [s]
  field_simp;ring

/-- Scaling the pinned near-critical benchmark at the actual floored
stretched-exponential length loses exactly d (not d/2). -/
theorem square_benchmark {d : ℝ} (hd : 0<d) :
    Tendsto (fun z => V z*f₀ (s (squareLength d z) z)/squareRate z) atTop (𝓝 (-d)) := by
  have hu : ∀ᶠ z in atTop,s (squareLength d z) z<2 := by
    filter_upwards [(square_log_gap hd).eventually_const_lt hd,
      tendsto_log_atTop.eventually_gt_atTop 1] with z hz hl
    have hh := (lt_div_iff₀ (sq_pos_of_pos (log_pos hl))).mp hz
    exact (div_lt_iff₀ (by linarith : 0<log z)).mpr (by linarith)
  have hm := moving_slope .even (square_growth hd) (tendsto_const_nhds (x:=(2:ℝ))) hu
  have ht := ((V_log.mul hm).mul (square_log_gap hd)).neg
  rw [σ,JacobsthalResearch.Sieve.d,one_mul,mul_one,inv_mul_cancel₀ (exp_pos _).ne',one_mul] at ht
  apply ht.congr'
  filter_upwards [hu,tendsto_log_atTop.eventually_gt_atTop 1] with z hlt hl
  rw [model_even (by norm_num : (2:ℝ)≤4),model_even (hlt.le.trans (by norm_num)),
    show f₀ 2=0 by norm_num [f₀]]
  have hlog : 0<log z := by linarith
  have hn := log_pos hl
  have hlt' := sub_pos.mpr hlt
  rw [show 2*log z-log (squareLength d z:ℝ)=(2-s (squareLength d z) z)*log z by
    rw [s,sub_mul,div_mul_cancel₀ _ hlog.ne']]
  unfold squareRate
  field_simp;ring

end
end JacobsthalQueue.Canonical226
