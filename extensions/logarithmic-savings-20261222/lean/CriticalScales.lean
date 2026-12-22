import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Research §169.2, eq. (1882). Analytic change of scale only.
The arbitrary-residue sieve (1879) is deliberately not asserted. -/

open Filter Real
namespace JacobsthalQueue
noncomputable section

def squareScale (c x : ℝ) : ℝ := x^2 * exp (-c * (log (log x))^2)
def logPowerScale (a x : ℝ) : ℝ := x^2 / ((log x)^a)

theorem loglogNat : Tendsto (fun k : ℕ => log (log (k:ℝ))) atTop atTop := by
  exact tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- The comparison has arbitrary multiplicative slack and no restrictions on the
logarithmic exponent. This is stronger than merely taking one Big-O constant. -/
theorem squareScale_vs_power {c : ℝ} (hc : 0 < c) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, squareScale c k ≤ ε * logPowerScale a k := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop 1, loglogNat.eventually_ge_atTop 1,
    loglogNat.eventually_ge_atTop ((a+1)/c), loglogNat.eventually_ge_atTop (-log ε)]
    with k hk hv hv₁ hv₂
  let v := log (log (k:ℝ))
  have hp : 0 ≤ v := by change 1 ≤ v at hv; linarith
  have hh : a+1 ≤ v*c := (div_le_iff₀ hc).mp hv₁
  have hgap : -c*v^2 ≤ log ε - v*a := by
    change -log ε ≤ v at hv₂
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) hp]
  have he := exp_le_exp.mpr hgap
  rw [exp_sub, exp_log hε] at he
  have hlog := log_pos hk
  unfold squareScale logPowerScale
  rw [Real.rpow_def_of_pos hlog]
  change (k:ℝ)^2 * exp (-c*v^2) ≤ ε * ((k:ℝ)^2 / exp (v*a))
  calc
    _ ≤ (k:ℝ)^2 * (ε / exp (v*a)) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := by ring

/-- A proved stretched-exponential estimate on a specified function gives
all fixed log powers. This implication does not supply its sieve premise. -/
theorem all_powers_of_one_square {H : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hb : ∀ᶠ k : ℕ in atTop, H k ≤ squareScale c k) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, H k ≤ ε * logPowerScale a k := by
  filter_upwards [hb,squareScale_vs_power hc a hε] with k h₁ h₂ using h₁.trans h₂

/-- Moving the sieve cutoff from k to at most k log k consumes only an
arbitrarily small fixed gap in the square coefficient, including the floor. -/
theorem cutoff_absorption {c d : ℝ} (hc : 0 < c) (hcd : c < d) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℝ, (k:ℝ) ≤ z → z ≤ k * log (k:ℝ) →
      (⌊squareScale d z⌋₊ : ℝ) ≤ squareScale c k := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop 1, loglogNat.eventually_ge_atTop 1,
      loglogNat.eventually_ge_atTop (2/(d-c))] with k hk hv hv₁
  intro z hz hz'
  have hk₀ : 0 < (k:ℝ) := zero_lt_one.trans hk
  have hw := log_pos hk
  let v := log (log (k:ℝ))
  have h0 : 0 ≤ v := by change 1 ≤ v at hv; linarith
  have h2 : 2 ≤ v*(d-c) := (div_le_iff₀ (sub_pos.mpr hcd)).mp hv₁
  have hcost : 2*v + (-d*v^2) ≤ -c*v^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) h0]
  have hzv : v ≤ log (log z) := log_le_log hw (log_le_log hk₀ hz)
  have hsq : v^2 ≤ (log (log z))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hzv) (add_nonneg h0 (h0.trans hzv))]
  have he : exp (-d * (log (log z))^2) ≤ exp (-d*v^2) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsq (by linarith))
  have hzsq : z^2 ≤ ((k:ℝ)*log (k:ℝ))^2 := by
    have hz₀ := hk₀.le.trans hz
    nlinarith [mul_nonneg (sub_nonneg.mpr hz') (add_nonneg hz₀ (hz₀.trans hz'))]
  have hexp : exp (2*v) = (log (k:ℝ))^2 := by
    rw [two_mul, exp_add, exp_log hw, sq]
  calc
    _ ≤ squareScale d z := Nat.floor_le (by unfold squareScale; positivity)
    _ ≤ ((k:ℝ)*log (k:ℝ))^2 * exp (-d*v^2) :=
      mul_le_mul hzsq he (exp_pos _).le (sq_nonneg _)
    _ = (k:ℝ)^2 * exp (2*v + (-d*v^2)) := by rw [exp_add,hexp]; ring
    _ ≤ squareScale c k := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hcost) (sq_nonneg _)

def criticalConstant (E : ℝ) := (4*E^2+1)/(2*(4*E^2-4*E-1))
/-- Pure rational interval certificate. The input is exactly the endpoint
witness already proved in JacobsthalResearch.Precision.exp_gamma. -/
theorem constant_interval {e : ℝ}
    (hl : 1.781072417990197 < e) (hu : e < 1.781072417990206) :
    1.49946515971548 < criticalConstant e ∧ criticalConstant e < 1.49946515971556 := by
  have h0 : 0 ≤ e := by linarith
  have hs₁ : (1.781072417990197:ℝ)^2 ≤ e^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl.le)
      (show 0 ≤ e+1.781072417990197 by linarith)]
  have hs₂ : e^2 ≤ (1.781072417990206:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.le)
      (show 0 ≤ 1.781072417990206+e by linarith)]
  have hd : 0 < 2*(4*e^2-4*e-1) := by nlinarith
  unfold criticalConstant
  constructor
  · apply (lt_div_iff₀ hd).mpr
    nlinarith
  · apply (div_lt_iff₀ hd).mpr
    nlinarith

end
end JacobsthalQueue