import DotJac20261227.MorningMertens1890
import DotJac20261227.DayOuterModel170

open Real Filter Topology
open scoped Topology
open JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
namespace DotJac20261227.DayInnerBeta1912
open DotJac20261227.MorningMertens1890
noncomputable section

theorem real_closed_beta_eq (v u : ℝ) :
    beta E v (Nat.primesLE ⌊u⌋₊)=closedInv u/v := by
  unfold beta productV closedInv V
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

/-- Exact inner cutoff U₀=w^(v^4) uses the closed Euler product at its
real endpoint; the same pinned Mertens bound gives its proper β scale. -/
theorem actual_inner_beta_bounds :
    ∀ᶠ w : ℝ in atTop,
      let v := log w
      let D₀ := v^4
      let U₀ := w^D₀
      D₀/2≤ beta E v (Nat.primesLE ⌊U₀⌋₊) ∧
        beta E v (Nat.primesLE ⌊U₀⌋₊)≤2*D₀ := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (inclusive_log_power 0)
  filter_upwards [eventually_ge_atTop (max T 2),
    tendsto_log_atTop.eventually_ge_atTop (2:ℝ)] with w hw hv
  dsimp only
  have hw1 : 1≤ w := by linarith [le_max_right T (2:ℝ)]
  have hw0 : 0< w := by linarith
  have hv0 : 0< log w := by linarith
  have hv1 : 1≤ log w := by linarith
  have hd : 1≤(log w)^4 := one_le_pow₀ hv1
  have hU : w≤ w^((log w)^4) := by
    conv_lhs => rw [←rpow_one w]
    exact rpow_le_rpow_of_exponent_le hw1 hd
  have hh := hT (w^((log w)^4)) ((le_max_left T (2:ℝ)).trans (hw.trans hU))
  simp only [rpow_zero,one_mul,Real.log_rpow hw0] at hh
  have hvD : 2≤(log w)^4*log w := by
    nlinarith only [mul_le_mul_of_nonneg_right hd hv0.le,hv]
  rw [real_closed_beta_eq]
  constructor
  · apply (le_div_iff₀ hv0).mpr
    linarith only [(abs_le.mp hh).1,hvD]
  · apply (div_le_iff₀ hv0).mpr
    linarith only [(abs_le.mp hh).2,hvD]

#print axioms real_closed_beta_eq
#print axioms actual_inner_beta_bounds
end
end DotJac20261227.DayInnerBeta1912
