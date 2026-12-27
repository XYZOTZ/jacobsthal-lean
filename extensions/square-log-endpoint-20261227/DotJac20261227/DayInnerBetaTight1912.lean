import DotJac20261227.DayInnerBeta1912

open Real Filter
open scoped Topology
open JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
namespace DotJac20261227.DayInnerBetaTight1912
open DotJac20261227.DayInnerBeta1912 DotJac20261227.MorningMertens1890
noncomputable section

/-- Sharp enough for *all* newly visited inner nodes to have real
index interval length logarithm at least .9D₀, after the unit tracking
error. This uses the same real closed-point Mertens theorem. -/
theorem actual_inner_beta_tight :
    ∀ᶠ w : ℝ in atTop,
      let v := log w
      let D₀ := v^4
      let U₀ := w^D₀
      (99/100:ℝ)*D₀≤ beta E v (Nat.primesLE ⌊U₀⌋₊) ∧
        beta E v (Nat.primesLE ⌊U₀⌋₊)≤(101/100:ℝ)*D₀ := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (inclusive_log_power 0)
  filter_upwards [eventually_ge_atTop (max T 2),
    tendsto_log_atTop.eventually_ge_atTop (4:ℝ)] with w hw hv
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
  have hvD : 100≤(log w)^4*log w := by
    calc
      (100:ℝ)≤(4:ℝ)^5 := by norm_num
      _≤(log w)^5 := pow_le_pow_left₀ (by norm_num) hv 5
      _=_ := by ring
  rw [real_closed_beta_eq]
  constructor
  · apply (le_div_iff₀ hv0).mpr
    linarith only [(abs_le.mp hh).1,hvD]
  · apply (div_le_iff₀ hv0).mpr
    linarith only [(abs_le.mp hh).2,hvD]

#print axioms actual_inner_beta_tight
end
end DotJac20261227.DayInnerBetaTight1912
