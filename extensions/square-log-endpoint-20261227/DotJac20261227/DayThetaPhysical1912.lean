import DotJac20261227.DayThetaStrong1912
import DotJac20261227.DayInnerBeta1912

open Real Filter Topology
open scoped Topology
open JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
namespace DotJac20261227.DayThetaPhysical1912
open DotJac20261227.DayThetaStrong1912 DotJac20261227.DayInnerStrong1912
open DotJac20261227.DayInnerBeta1912 DotJac20261227.MorningMertens1890
noncomputable section

/-- For the real outer endpoint U=w^D the error margin is small enough
to retain the physical ratio of an arbitrary inner root. -/
theorem actual_outer_beta_tight_lower {δ : ℝ} (hδ : 0< δ) :
    ∀ᶠ w : ℝ in atTop,
      (999/1000:ℝ)*w^δ≤ beta E (log w) (Nat.primesLE ⌊w^(w^δ)⌋₊) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (inclusive_log_power 0)
  filter_upwards [eventually_ge_atTop (max T 2),
    tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (1000:ℝ)] with w hw hv hd
  have hw1 : 1≤ w := by linarith [le_max_right T (2:ℝ)]
  have hw0 : 0< w := by linarith
  have hv0 : 0< log w := by linarith
  have hU : w≤ w^(w^δ) := by
    conv_lhs => rw [←rpow_one w]
    exact rpow_le_rpow_of_exponent_le hw1 (by linarith)
  have hh := hT (w^(w^δ)) ((le_max_left T (2:ℝ)).trans (hw.trans hU))
  simp only [rpow_zero,one_mul,log_rpow hw0] at hh
  have hDv : 1000≤ w^δ*log w := by
    nlinarith only [hd,mul_le_mul_of_nonneg_left hv (by linarith : 0≤ w^δ)]
  rw [real_closed_beta_eq]
  apply (le_div_iff₀ hv0).mpr
  linarith only [(abs_le.mp hh).1,hDv]

theorem actual_outer_to_inner_physical {δ : ℝ} (hδ : 0< δ) (C : ℝ) (hC : 0≤ C) :
    ∀ᶠ w : ℝ in atTop, ∀ (R R' : ℝ) (e : Bool),
      let b := beta E (log w) (Nat.primesLE ⌊w^(w^δ)⌋₊)
      sideTheta (999/1000:ℝ) e*b≤ R →
      |R-R'|≤ C*log w → sideMin e≤ R'/w^δ := by
  filter_upwards [actual_outer_beta_tight_lower hδ,eventual_shift_budget hδ C hC,
    eventually_ge_atTop (2:ℝ)] with w hb hbudget hw
  intro R R' e
  dsimp only
  intro hR hs
  have hD := rpow_pos_of_pos (show 0< w by linarith) δ
  apply (le_div_iff₀ hD).mpr
  cases e
  · simp only [sideTheta,sideMin,Bool.false_eq_true,ite_false] at hR ⊢
    have hm := mul_le_mul_of_nonneg_left hb (show 0≤(999/1000:ℝ) by norm_num)
    linarith only [hR,hm,(abs_le.mp hs).2,hbudget,hD.le]
  · simp only [sideTheta,sideMin,ite_true] at hR ⊢
    have hm := mul_le_mul_of_nonneg_left hb (show 0≤(1+999/1000:ℝ) by norm_num)
    linarith only [hR,hm,(abs_le.mp hs).2,hbudget,hD.le]

#print axioms actual_outer_beta_tight_lower
#print axioms actual_outer_to_inner_physical
end
end DotJac20261227.DayThetaPhysical1912
