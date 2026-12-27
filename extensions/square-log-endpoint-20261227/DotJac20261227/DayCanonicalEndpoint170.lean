import DotJac20261227.DayRoot170
import DotJac20261227.DayCriticalDecimal
import DotJac20261227.CanonicalTransferBase226

open Filter Real Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open LargePrimeDeletion SurvivorResidueShift
open scoped Topology BigOperators

namespace DotJac20261227.DayCanonicalEndpoint170
open DotJac20261227.DayRoot170

noncomputable section

/-- Certify the actual closed small-prime product in the older h(k) transfer
is exactly the new product, not merely asymptotic to it. -/
theorem same_V (z : ℝ) : JacobsthalResearch.Sieve.V z = JacobsthalQueue.FinalBridge226.V z := by
  classical
  unfold JacobsthalResearch.Sieve.V SmallSieveFinite.smallEuler JacobsthalQueue.FinalBridge226.V
  simp only [one_div]
  congr 1

/-- The original residueCandidates uses inclusive rows 1..Y. -/
theorem same_N (Y : ℕ) (z : ℝ) (a : ℕ→ℕ) : JacobsthalResearch.Sieve.N Y z a = JacobsthalQueue.FinalBridge226.N Y z a := by
  classical
  unfold JacobsthalResearch.Sieve.N JacobsthalQueue.FinalBridge226.N
  congr 1
  ext n
  rw [JacobsthalResearch.Sieve.mem_survivors]
  simp only [JacobsthalQueue.FinalBridge226.trueSurvivors,mem_filter,mem_Icc,and_assoc]

/-- For h(k) only, specialize the random-stopping comparison to one actual
length and one root type; no separate row-deletion or Mertens premises. -/
theorem h_of_one_critical_root {c d lam : ℝ}
    (hc : 0<c) (hcd : c<d) (hdlam : d<lam)
    {loss : ℝ→ℝ}
    (hloss : Tendsto (fun z=>loss z/JacobsthalQueue.FinalBridge226.squareRate z) atTop (𝓝 0))
    (hcompare : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      JacobsthalQueue.FinalBridge226.V z*JacobsthalQueue.FinalBridge226.lowerReference (rootRatio lam (JacobsthalQueue.squareLength d) z)-loss z
        ≤ (JacobsthalQueue.FinalBridge226.N (JacobsthalQueue.squareLength d z) z A:ℝ)/(JacobsthalQueue.squareLength d z)) :
    ∀ᶠ k : ℕ in atTop,(JacobsthalResearch.h k : ℝ) ≤ JacobsthalQueue.squareScale c k := by
  let e := (d+lam)/2
  have hd : 0<d := hc.trans hcd
  have hde : d<e := by dsimp [e];linarith
  have hel : e<lam := by dsimp [e];linarith
  have low := lower_of_actual_root (Y:=JacobsthalQueue.squareLength d)
    (show JacobsthalQueue.FinalBridge226.Growth (JacobsthalQueue.squareLength d) from JacobsthalQueue.Canonical226.square_growth hd)
    hel (hd.trans hdlam) hloss hcompare
  let b := (e-d)/2
  have hb : 0<b := half_pos (sub_pos.mpr hde)
  apply JacobsthalQueue.square_of_surplus hc hcd hb
  have hbe : b-e < -d := by dsimp [b];linarith
  have lim := (JacobsthalQueue.Canonical226.square_benchmark hd).eventually_const_lt hbe
  filter_upwards [low,lim,JacobsthalQueue.square_length_bounds hd,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_gt_atTop 1] with z hz hm hy hz' hl
  intro a
  have hr : 0<JacobsthalQueue.squareRate z :=
    div_pos (sq_pos_of_pos (log_pos hl)) (sq_pos_of_pos (by linarith))
  have hv := (lt_div_iff₀ hr).mp hm
  have hz0 := zero_lt_one.trans hz'
  have hY : 0<(JacobsthalQueue.squareLength d z:ℝ) :=
    lt_of_lt_of_le (by positivity : 0<2*z*√z) hy.1
  let _ : JacobsthalResearch.ArithmeticGate := ⟨2,le_rfl,by norm_num⟩
  have hN := hz (successorResidues a)
  rw [←same_V,←same_N] at hN
  change JacobsthalResearch.Sieve.V z * JacobsthalResearch.Sieve.f₀ (JacobsthalResearch.Sieve.s _ z) + e * JacobsthalQueue.squareRate z ≤ _ at hN
  have hh : b*JacobsthalQueue.squareRate z ≤
      (JacobsthalResearch.Sieve.N (JacobsthalQueue.squareLength d z) z (successorResidues a):ℝ)/(JacobsthalQueue.squareLength d z) := by
    linarith only [hN,hv]
  have hcount := (le_div_iff₀ hY).mp hh
  rw [JacobsthalResearch.Sieve.N,JacobsthalResearch.Sieve.survivors,positive_survivors_card] at hcount
  unfold JacobsthalQueue.squareRate at hcount
  exact (le_of_eq (by ring : b*(JacobsthalQueue.squareLength d z:ℝ)*(log (log z))^2/(log z)^2 =
      b*((log (log z))^2/(log z)^2)*(JacobsthalQueue.squareLength d z))).trans hcount

/-- The one remaining arithmetic comparison, at an actual floored critical
length and actual residue-filtered count. Not an equivalence with h(k). -/
def CriticalRootInput (d lam : ℝ) : Prop := ∃ loss : ℝ→ℝ,
  Tendsto (fun z=>loss z/JacobsthalQueue.FinalBridge226.squareRate z) atTop (𝓝 0) ∧
  ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
    JacobsthalQueue.FinalBridge226.V z*JacobsthalQueue.FinalBridge226.lowerReference
      (rootRatio lam (JacobsthalQueue.squareLength d) z)-loss z ≤
      (JacobsthalQueue.FinalBridge226.N (JacobsthalQueue.squareLength d z) z A:ℝ)/(JacobsthalQueue.squareLength d z)

/-- Includes equality with the printed finite decimal, explicitly conditional
on root domination (1898). The strict numerical margin has a kernel proof. -/
theorem h_at_printed_cut {c : ℝ} (hc : 0<c) (hcut : c≤1.4994651597155250443)
    (hroot : ∀ d lam : ℝ,c<d → d<lam → lam<JacobsthalQueue.FinalBridge226.Cstar →
      CriticalRootInput d lam) :
    ∀ᶠ k : ℕ in atTop,(JacobsthalResearch.h k : ℝ) ≤ JacobsthalQueue.squareScale c k := by
  have hlt : c<JacobsthalQueue.FinalBridge226.Cstar :=
    hcut.trans_lt DotJac20261227.DayCriticalDecimal.critical_decimal_interval.1
  obtain ⟨d,hcd,hd⟩ := exists_between hlt
  obtain ⟨lam,hdl,hl⟩ := exists_between hd
  obtain ⟨loss,h0,hm⟩ := hroot d lam hcd hdl hl
  exact h_of_one_critical_root hc hcd hdl h0 hm

end
end DotJac20261227.DayCanonicalEndpoint170