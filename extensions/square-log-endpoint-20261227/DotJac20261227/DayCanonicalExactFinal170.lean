import DotJac20261227.DayCanonicalCriticalActual170
import DotJac20261227.DayLossPartition170
import DotJac20261227.DayStopPolicy177

open Filter Finset Real JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology
namespace DotJac20261227.DayCanonicalExactFinal170
open DotJac20261227.DayCanonicalCriticalActual170 DotJac20261227.DayLossPartition170
open DotJac20261227.DayStopPolicy177 DotJac20261227.DayGenuineRoot170
open DotJac20261227.DayRootAssembly170 DotJac20261227.DaySourceGrid170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayPathFamilies170
open DotJac20261227.DayFirstStop170 DotJac20261227.DayLossScale170 DotJac20261227.DayLogMiss170
noncomputable section
open Classical

/-- Real remaining four estimates, plus the stop-group positivity, for the
literal paper's one critical-length tree. No unspecified stop policy or
alternative arithmetic input can silently pass this statement. -/
def SourceBudgets (d lam δ α₁ α₂ α₃ C J high : ℝ) (q : ℝ→ℝ) (z : ℝ)
    (A : ℕ→ℕ) : Prop :=
  let Y := Yd d z
  let w := log z
  let v := log w
  let B := rootWindow z
  let D := w^δ
  let K := D*v^2
  let w₀ := retained z
  let u := ⌊cutoff w δ⌋₊
  let zₙ := ⌊z⌋₊
  let low := u.primesLE
  let all := outer u zₙ
  let l := tag w δ
  let Γ := 1/w^10
  let R₁ := initial Y lam z
  let R := param R₁ Γ l
  let M := (Y:ℝ)*V w₀
  let κ := endpointBeta z w₀
  let stop := sourceStop Y lam z δ α₁ α₂ α₃ (fun p=>(A p:ℤ))
  let rows := keep R₁ Γ l
  let H := visit stop rows false all.card ∅ all true
  let R' := fun a : State => R a.1 a.2.1 a.2.2
  let df := defect Y M E v κ low (fun p=>(A p:ℤ)) R
  0≤(actualScore d lam δ z A stop).1 ∧
  (∑ a∈ H.filter (fun a=> R' a≤ K),weight a.1)≤ C*D^2*v^7/B^2 ∧
  (∑ a∈ H.filter (fun a=> R' a≤ K ∧ 2/(D^2*v^12)< df a),weight a.1)≤ q z*D^2/B^2 ∧
  (∀ a∈ H,R' a≤ K → df a≤ J*v^15/D^2) ∧
  (∑ a∈ H.filter (fun a=> K< R' a),weight a.1*df a)≤ high/B^2

def lossEnvelope (C J high : ℝ) (q : ℝ→ℝ) (z : ℝ) :=
  (2*C/(log (log z))^5+J*(q z*(log (log z))^15)+high)/(rootWindow z)^2

theorem envelope_scale {C J high : ℝ} (hC : 0≤ C) (hJ : 0≤ J) (hh : 0≤ high) {q : ℝ→ℝ}
    (hq0 : ∀ᶠ z : ℝ in atTop,0≤ q z)
    (hq : Tendsto (fun z=> q z*(log (log z))^14) atTop (𝓝 0)) :
    Tendsto (fun z=> lossEnvelope C J high q z*(rootWindow z)^2/log (log z)) atTop (𝓝 0) := by
  have hextra : Tendsto (fun z : ℝ=> high/log (log z)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp tendsto_log_atTop)).const_mul high
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using h
  apply normalized_from_logarithmic_miss (q:=q) (extra:=fun _=> high) (C:=C) (K:=J) ?_ hq hextra
  filter_upwards [hq0,rate_pos,(tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with z hqz hr hv
  have hv0 : 0< log (log z) := hv
  have hB : 0< rootWindow z := div_pos hr.2.2 hv0
  refine ⟨by unfold lossEnvelope; positivity,?_⟩
  unfold lossEnvelope
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hB.ne')]

/-- Exact final reduction of the original problem (lower half) to the
five genuine estimates (1893),(1895),(1896),(1897),(177.4), all on the same
first-stop traversal. Every purely analytic scalar limit from the aggregate
budget to h(k) is discharged. -/
theorem h_of_source_budgets {c d lam δ α₁ α₂ α₃ C J high : ℝ}
    (hc : 0< c) (hcd : c< d) (hdl : d< lam) (hδ : 0< δ) (hδ' : δ<1)
    (hC : 0≤ C) (hJ : 0≤ J) (hh : 0≤ high)
    {q : ℝ→ℝ} (hq0 : ∀ᶠ z : ℝ in atTop,0≤ q z)
    (hq : Tendsto (fun z=> q z*(log (log z))^14) atTop (𝓝 0))
    (hbudget : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,SourceBudgets d lam δ α₁ α₂ α₃ C J high q z A) :
    ∀ᶠ k : ℕ in atTop,(JacobsthalResearch.h k : ℝ)≤ JacobsthalQueue.squareScale c k := by
  apply h_of_actual_tree_budgets hc hcd hdl hδ hδ' (L:=lossEnvelope C J high q)
    (envelope_scale hC hJ hh hq0 hq)
  filter_upwards [hbudget,JacobsthalQueue.square_length_bounds (hc.trans hcd),
    eventually_gt_atTop (1:ℝ),rate_pos,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with z hbud hYb hz hr hv
  intro A
  let Y := Yd d z
  let w := log z
  let v := log w
  let B := rootWindow z
  let D := w^δ
  let K := D*v^2
  let w₀ := retained z
  let u := ⌊cutoff w δ⌋₊
  let zₙ := ⌊z⌋₊
  let low := u.primesLE
  let all := outer u zₙ
  let l := tag w δ
  let Γ := 1/w^10
  let R₁ := initial Y lam z
  let M := (Y:ℝ)*V w₀
  let κ := endpointBeta z w₀
  let stop := sourceStop Y lam z δ α₁ α₂ α₃ (fun p=>(A p:ℤ))
  have hY : 0<(Y:ℝ) := lt_of_lt_of_le (by positivity : 0<2*z*√z) hYb.1
  have hM : 0< M := mul_pos hY (true_product_pos _)
  have hpr : ∀ p∈ all,p.Prime := fun p hp=>(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hB : 0< B := div_pos hr.2.2 hv
  have hD : 0< D := rpow_pos_of_pos hr.2.2 _
  obtain ⟨hst,hlo,hbad,hmax,hhi⟩ := hbud A
  have hL := actual_loss_budget Y M E v κ R₁ Γ low all (fun p=>(A p:ℤ)) l stop
    hM hpr (B:=B) (D:=D) (K:=K) (C:=C) (J:=J) (q:=q z) (extra:=high) hB hv hD hJ
    hlo hbad hmax hhi
  refine ⟨stop,hst,?_⟩
  have hLbound := (le_div_iff₀ (sq_pos_of_pos hB)).mpr hL.2
  change (actualScore d lam δ z A stop).2/M≤ lossEnvelope C J high q z at hLbound
  have hh' := (div_le_iff₀ hM).mp hLbound
  simpa only [mul_comm _ M] using hh'

end
end DotJac20261227.DayCanonicalExactFinal170
