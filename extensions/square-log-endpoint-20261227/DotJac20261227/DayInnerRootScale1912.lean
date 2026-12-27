import DotJac20261227.DayInnerGrid170
import DotJac20261227.DayInnerShift1912
import DotJac20261227.DayLossScale170
import DotJac20261227.DayRootAssembly170

open Filter Real Finset JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayInnerRootScale1912
open DotJac20261227.DayLossScale170 DotJac20261227.DayRootAssembly170
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayInnerGrid170
open DotJac20261227.DayInnerShift1912 DotJac20261227.DayOuterModel170
noncomputable section

/-- The original retained-prime normalizing factor has κ→1, and the
actual second-grid cutoffs are the same real U₀,U as the paper. -/
theorem eventual_inner_scales {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ z : ℝ in atTop,
      let w:=log z
      let _v:=log w
      let w₀:=retained z
      let U₀:=lower w
      let U:=DaySourceGrid170.cutoff w δ
      let κ:=endpointBeta z w₀
      0<κ ∧ κ≤2 ∧ w₀≤U₀ ∧ U=upper w δ ∧ ⌊U₀⌋₊≤⌊U⌋₊ := by
  have ht : Tendsto (fun z=>E*(V (retained z)*log (log z))) atTop (𝓝 1) := by
    have h := retained_product_rate.const_mul E
    have he : E*(1/E)=1 := by field_simp [E_pos.ne']
    rw [he] at h
    exact h
  filter_upwards [ht.eventually_const_lt (show (1/2:ℝ)<1 by norm_num),
    tendsto_log_atTop.eventually (inner_grid_eventually hδ),
    tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with z ht hg hw hv
  dsimp only
  let w:=log z
  let v:=log w
  let w₀:=retained z
  let U₀:=lower w
  let U:=DaySourceGrid170.cutoff w δ
  let κ:=endpointBeta z w₀
  have hv1 : 1≤v := hv
  have hw0 : 0<w := zero_lt_one.trans hw
  have hv0 : 0<v := by linarith
  have hd : 1/2<E*v*V w₀ := by
    change 1/2<E*(V w₀*v) at ht
    nlinarith only [ht]
  have hκ0 : 0<κ := by
    change 0<1/(E*v*V w₀)
    exact one_div_pos.mpr (by linarith)
  have hκ2 : κ≤2 := by
    change 1/(E*v*V w₀)≤2
    exact (div_le_iff₀ (show 0<E*v*V w₀ by linarith)).mpr (by linarith)
  have hU : U=upper w δ := edge_zero w δ hw0
  have hU0 : w₀≤U₀ := by
    calc
      w₀=w/v^12 := rfl
      _≤w := div_le_self hw0.le (one_le_pow₀ hv1)
      _=w^(1:ℝ) := (rpow_one w).symm
      _≤_ := rpow_le_rpow_of_exponent_le hw.le (one_le_pow₀ hv1)
  refine ⟨hκ0,hκ2,hU0,hU,?_⟩
  change ⌊U₀⌋₊≤⌊U⌋₊
  rw [hU]
  exact Nat.floor_mono hg.2.1

/-- Actual outer tracking controls the shift for *all* node depths.
No upper bound n≤100v enters this deduction. -/
theorem tracking_to_inner_scales {R r lam v K : ℝ}
    (hv : 1≤v) (hK : 1≤K) (hlam : 0≤lam)
    (htrack : |R-(r+lam*v)|≤1) (hend : R≤K) :
    r≤2*K ∧ |R-r|≤(lam+1)*v := by
  have h₁ := (abs_le.mp htrack).1
  have h₂ := (abs_le.mp htrack).2
  constructor
  · nlinarith only [h₁,hend,hK,mul_nonneg hlam (show 0≤v by linarith)]
  · rw [abs_le]
    constructor <;> nlinarith only [h₁,h₂,hv,mul_nonneg hlam (show 0≤v by linarith)]

end
end DotJac20261227.DayInnerRootScale1912