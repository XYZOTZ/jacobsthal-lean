import SquareDeletion
import JacobsthalResearch.GeneralTransfer
open Filter Real OAI.Erdos970 NumberTheoryLean
open LargePrimeDeletion SurvivorResidueShift
open scoped Topology Asymptotics
namespace JacobsthalQueue
open JacobsthalResearch JacobsthalResearch.Sieve
noncomputable section

/-- Lower half only of (1879), with the research constant quantified
before the growing length and before every residue assignment. -/
def Lower226 (cstar : ℝ) : Prop := ∀ e : ℝ,0<e → e<cstar → ∀ Y : ℝ→ℕ,Growth Y →
    ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*f₀ (s (Y z) z)+e*squareRate z ≤ (N (Y z) z A : ℝ)/(Y z)

theorem square_growth {d : ℝ} (hd : 0<d) : Growth (squareLength d) := by
  have ht := ((square_log_gap hd).mul square_slope_scale).const_sub 2
  rw [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1] with z hz
  have hv := log_pos hz
  have hw : 0<log z := by linarith
  simp only [s,Function.comp_apply,id_eq]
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

theorem surplus_of_lower226 {cstar e d : ℝ} (input : Lower226 cstar) (hd : 0<d)
    (hde : d<e) (he : e<cstar) : ∃ b : ℝ,0<b ∧ SquareSurplus d b := by
  let b := (e-d)/2
  have hb : 0<b := half_pos (sub_pos.mpr hde)
  have hbe : b-e < -d := by dsimp [b];linarith
  refine ⟨b,hb,?_⟩
  have low := input e (hd.trans hde) he (squareLength d) (square_growth hd)
  have lim := (square_benchmark hd).eventually_const_lt hbe
  filter_upwards [low,lim,square_length_bounds hd,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_gt_atTop 1] with z hz hm hy hz' hl
  intro a
  have hr : 0<squareRate z := div_pos (sq_pos_of_pos (log_pos hl)) (sq_pos_of_pos (by linarith))
  have hv := (lt_div_iff₀ hr).mp hm
  have hz0 := zero_lt_one.trans hz'
  have hY : 0<(squareLength d z:ℝ) := lt_of_lt_of_le (by positivity : 0<2*z*√z) hy.1
  let _ : ArithmeticGate := ⟨2,le_rfl,by norm_num⟩
  have hN := hz (successorResidues a)
  have hh : b*squareRate z ≤ (N (squareLength d z) z (successorResidues a):ℝ)/(squareLength d z) := by
    linarith only [hN,hv]
  have hc := (le_div_iff₀ hY).mp hh
  rw [N,survivors,positive_survivors_card] at hc
  unfold squareRate at hc
  exact (le_of_eq (by ring : b*(squareLength d z:ℝ)*(log (log z))^2/(log z)^2 =
    b*((log (log z))^2/(log z)^2)*(squareLength d z))).trans hc

/-- In particular cstar can be the precise constant (1876).
No separate assumptions about large primes, primality in progressions,
Mertens asymptotics, or the floor are needed at this transfer stage. -/
theorem strong_of_lower226 {cstar c : ℝ} (input : Lower226 cstar) (hc : 0<c) (hcut : c<cstar) :
    ∀ᶠ k : ℕ in atTop, (JacobsthalResearch.h k:ℝ) ≤ squareScale c k := by
  obtain ⟨d,hcd,hd⟩ := exists_between hcut
  obtain ⟨e,hde,he⟩ := exists_between hd
  obtain ⟨b,hb,hl⟩ := surplus_of_lower226 input (hc.trans hcd) hde he
  exact square_of_surplus hc hcd hb hl
end
end JacobsthalQueue
