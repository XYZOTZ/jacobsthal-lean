import DotJac20261227.Eq1946ActualSchemeMarkedTransport

/-! Any fixed positive power saving on each literal independent box
suffices for the exact canonical remaining global weighted estimate. -/
namespace DotJac20261227.Eq1946ActualSchemeMarkedRateFinal
open Finset Filter Real
open scoped Topology BigOperators
open DotJac20261227.Eq1946ActualSchemeMarkedTransport DotJac20261227.Eq1946ActualSchemeBoxTransport
open DotJac20261227.Eq1911AllTerminal DotJac20261227.DayCanonicalFinalOnlyMarked177
open DotJac20261227.DayCanonicalFinalCore177 DotJac20261227.DayLossScale170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayGenuineRoot170
open DotJac20261227.DayCanonicalCriticalActual170
open JacobsthalQueue.FinalBridge226
noncomputable section
open Classical
set_option maxHeartbeats 3000000

/-- A polynomial saving is stronger than the exact q v^14→0 requirement
after every real label/n/coordinate overcount in the canonical proof. -/
theorem marked_budget_of_box_power {d lam δ α₁ α₂ α₃ κ C : ℝ}
    (hd:0<d) (hδ:0<δ) (hδα:δ<α₃) (hα:α₃<1) (hκ:0<κ) (hC:0≤C)
    (hbad : ∀ᶠ z:ℝ in atTop,∀ A:ℕ → ℕ,∀n≤⌈100*log (log z)⌉₊,
      ∀u∈terminalLabels (log z) ((log z)^δ) (initial (Yd d z) lam z) ((log z)^(-10:ℝ)) ((log z)^δ*(log (log z))^2) true n,
      ∀j, ∑pq∈markedPairs d lam δ α₁ α₂ α₃ z A u j,pairWeight pq≤
        (C*(log z)^(-κ))*(∑pq∈boxPairs u j,pairWeight pq)) :
    MarkedBudget d lam δ α₁ α₂ α₃ := by
  let q (z:ℝ):= (101*3240*exp 1)*C * (log (log z))^8 * (log z)^(-κ)
  have hε:∀ᶠ z:ℝ in atTop,0≤C*(log z)^(-κ):=by
    filter_upwards [tendsto_log_atTop.eventually_gt_atTop (0:ℝ)] with z hw
    exact mul_nonneg hC (rpow_nonneg hw.le _)
  have hmass:=marked_mass_of_box_rate hd hδ hδα hα (fun z=>C*(log z)^(-κ)) hε hbad
  refine ⟨q,?_,?_,?_⟩
  · filter_upwards [tendsto_log_atTop.eventually_gt_atTop (0:ℝ)] with z hw
    dsimp only [q]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC) (by positivity)) (rpow_nonneg hw.le _)
  · have hzero:= (isLittleO_log_rpow_rpow_atTop (22:ℝ) hκ).tendsto_div_nhds_zero.comp tendsto_log_atTop
    have hzero' : Tendsto (fun z:ℝ=>(log (log z))^22*(log z)^(-κ)) atTop (𝓝 0):=by
      apply hzero.congr'
      filter_upwards [tendsto_log_atTop.eventually_gt_atTop (1:ℝ)] with z hw
      change log (log z)^(22:ℝ)/(log z)^κ=_
      rw [show (22:ℝ)=(22:ℕ) by norm_num,rpow_natCast,rpow_neg (zero_lt_one.trans hw).le,div_eq_mul_inv]
    have hlimit : Tendsto (fun z:ℝ=>((101*3240*exp 1)*C)*((log (log z))^22*(log z)^(-κ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hzero'
    apply hlimit.congr'
    filter_upwards [] with z
    dsimp only [q]
    ring
  · filter_upwards [hmass,tendsto_log_atTop.eventually_gt_atTop (1:ℝ),
      (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1:ℝ)] with z hz hw hv
    intro A
    let w:=log z
    let v:=log w
    let D:=w^δ
    let B:=rootWindow z
    change 1≤v at hv
    have hcap:(⌈100*v⌉₊:ℝ)≤101*v:=by
      have hh:=Nat.ceil_lt_add_one (show 0≤100*v by positivity)
      linarith only [hh,hv]
    have hdp : w^(2*δ)=D^2:=by
      change w^(2*δ)=(w^δ)^2
      rw [←rpow_natCast (w^δ) 2,←rpow_mul (zero_lt_one.trans hw).le]
      congr 1
      ring
    have hnonneg:0≤C*w^(-κ):=mul_nonneg hC (rpow_nonneg (zero_lt_one.trans hw).le _)
    calc
      _≤(C*w^(-κ))*(⌈100*v⌉₊:ℝ)*(3240*exp 1)*w^(2*δ)*v^7/B^2:=hz A
      _=(C*w^(-κ))*(⌈100*v⌉₊:ℝ)*((3240*exp 1)*D^2*v^7/B^2):=by rw [hdp];ring
      _≤(C*w^(-κ))*(101*v)*((3240*exp 1)*D^2*v^7/B^2):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap hnonneg) (by dsimp [D,v,w,B];positivity)
      _=q z*D^2/B^2:=by dsimp only [q,v,w];ring

end
end DotJac20261227.Eq1946ActualSchemeMarkedRateFinal
