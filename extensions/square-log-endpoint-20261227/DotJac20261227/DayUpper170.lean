import DotJac20261227.DayRoot170

open Filter Real Finset JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayUpper170
open DotJac20261227.DayRoot170
noncomputable section

/-- The exact root ratio converges to 2 on any source growth family. -/
theorem root_tends_two {Y : ℝ→ℕ} (hY : Growth Y) (lam : ℝ) :
    Tendsto (rootRatio lam Y) atTop (𝓝 2) := by
  have h := (hY.add (shiftScale_zero.const_mul lam)).mul normProduct_limit
  simp only [mul_zero,add_zero,mul_one] at h
  apply h.congr'
  filter_upwards [root_eq lam Y] with z hz
  exact hz.symm

/-- At the true root the upper reference drops by λ/2 in squareRate units.
This calculation uses F(s)=2e^γ/s and the actual product V. -/
theorem upper_reference_drop {Y : ℝ→ℕ} (hY : Growth Y) (lam : ℝ) :
    Tendsto (fun z => V z*(upperReference (s (Y z) z)-
        upperReference (rootRatio lam Y z))/squareRate z) atTop (𝓝 (lam/2)) := by
  have hr := root_tends_two hY lam
  have h := (((product_main.const_mul (2*E)).mul (actual_1899 hY lam)).div
    (hY.mul hr) (by norm_num : (2:ℝ)*2 ≠ 0))
  have hconstant : (2*E*(1/E)*lam)/(2*2)=lam/2 := by field_simp [E_pos.ne']
  rw [hconstant] at h
  apply h.congr'
  filter_upwards [hY.eventually_const_lt (by norm_num : (0:ℝ)<2),
    hr.eventually_const_lt (by norm_num : (0:ℝ)<2),rate_pos,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with z hs hroot hp hv
  change 0 < s (Y z) z at hs
  change 0 < rootRatio lam Y z at hroot
  change 0 < log (log z) at hv
  change (2*E*(V z*log z)*((rootRatio lam Y z-s (Y z) z)/shiftScale z))/(s (Y z) z*rootRatio lam Y z)=_
  unfold upperReference squareRate shiftScale
  field_simp [hs.ne',hroot.ne',hp.2.2.ne',hv.ne']

/-- Upper half of (1879) from the upper comparison in (1898); the exact
factor 1/2 is retained and no asymptotic premise about the root or V remains. -/
theorem upper_of_actual_root {Y : ℝ→ℕ} {error : ℝ→ℝ} {lam C : ℝ}
    (hY : Growth Y) (hC : C < lam)
    (herr : Tendsto (fun z=>error z/squareRate z) atTop (𝓝 0))
    (hcompare : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      (N (Y z) z A:ℝ)/(Y z) ≤ V z*upperReference (rootRatio lam Y z)+error z) :
    ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      (N (Y z) z A:ℝ)/(Y z) ≤ V z*upperReference (s (Y z) z)-(C/2)*squareRate z := by
  have ht := (upper_reference_drop hY lam).sub herr
  simp only [sub_zero] at ht
  filter_upwards [ht.eventually_const_lt (show C/2<lam/2 by linarith),rate_pos,hcompare] with z hz hp h
  intro A
  have H : (C/2)*squareRate z < V z*(upperReference (s (Y z) z)-
        upperReference (rootRatio lam Y z))-error z := by
    apply (lt_div_iff₀ hp.1).mp
    rw [sub_div]
    exact hz
  linarith only [h A,H]

/-- Both conclusions for the same actual residue assignment, with each remaining
sign-specific (1898) assumption visible; this theorem is not an unconditional
proof that the stopping tree supplies either comparison. -/
theorem both_at_actual_root {Y : ℝ→ℕ} {errL errU : ℝ→ℝ} {lam C : ℝ}
    (hY : Growth Y) (hC : C<lam) (hlam : 0<lam)
    (hL0 : Tendsto (fun z=>errL z/squareRate z) atTop (𝓝 0))
    (hU0 : Tendsto (fun z=>errU z/squareRate z) atTop (𝓝 0))
    (hL : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*lowerReference (rootRatio lam Y z)-errL z ≤ (N (Y z) z A:ℝ)/(Y z))
    (hU : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      (N (Y z) z A:ℝ)/(Y z) ≤ V z*upperReference (rootRatio lam Y z)+errU z) :
    ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*lowerReference (s (Y z) z)+C*squareRate z ≤ (N (Y z) z A:ℝ)/(Y z) ∧
      (N (Y z) z A:ℝ)/(Y z) ≤ V z*upperReference (s (Y z) z)-(C/2)*squareRate z := by
  filter_upwards [lower_of_actual_root hY hC hlam hL0 hL,upper_of_actual_root hY hC hU0 hU] with z hl hu
  exact fun A=>⟨hl A,hu A⟩

end
end DotJac20261227.DayUpper170