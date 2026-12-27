import DotJac20261227.DaySourceGrid170
import DotJac20261227.DayInnerMesh170

open Filter Finset Real JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DayInnerGrid170
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayInnerMesh170
open DotJac20261227.MorningBetaMesh170
noncomputable section
open Classical

def lowLog (w : ℝ) := (log w)^4*log w
def highLog (w δ : ℝ) := w^δ*log w
def count (w δ : ℝ) : ℕ := ⌈(highLog w δ-lowLog w)/(1/w^20)⌉₊
def step (w δ : ℝ) := (highLog w δ-lowLog w)/(count w δ:ℝ)
def edge (w δ : ℝ) (i : ℕ) := exp (lowLog w+(i:ℝ)*step w δ)
def lower (w : ℝ) := w^((log w)^4:ℝ)
def upper (w δ : ℝ) := w^(w^δ)

theorem edge_zero_inner {w δ : ℝ} (hw : 0< w) : edge w δ 0=lower w := by
  simp only [edge,lowLog,Nat.cast_zero,zero_mul,add_zero,lower]
  rw [rpow_def_of_pos hw ((log w)^4)]
  congr 1
  ring

theorem edge_end_inner {w δ : ℝ} (hw : 0< w) (hn : 0< count w δ) :
    edge w δ (count w δ)=upper w δ := by
  have hn0 : 0<(count w δ:ℝ) := by exact_mod_cast hn
  unfold edge step upper highLog
  rw [←mul_div_assoc,mul_div_cancel_left₀ _ hn0.ne',rpow_def_of_pos hw (w^δ)]
  congr 1
  ring

/-- Actual second-grid endpoints remain log U0=v^5 and log U=v D, with
the same ξ=1/w^20 as the first grid. The small fixed δ exponent is not
mistakenly reused as the lower inner cutoff. -/
theorem inner_grid_eventually {δ : ℝ} (hδ : 0< δ) :
    ∀ᶠ w : ℝ in atTop,
      0< count w δ ∧ lower w≤ upper w δ ∧
      (∀ i< count w δ,
        0< edge w δ i ∧ 1/(2*w^20)≤ log (edge w δ (i+1))-log (edge w δ i) ∧
          log (edge w δ (i+1))-log (edge w δ i)≤1/w^20 ∧
          (log w)^4≤ log (edge w δ i)/log w) := by
  have hpow := (isLittleO_log_rpow_rpow_atTop (4:ℝ) hδ).bound (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [hpow,eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (4:ℝ)] with w hp hw hv hbig
  have hw0 : 0< w := by linarith
  have hv0 : 0< log w := by linarith
  have hw1 : 1≤ w := by linarith
  have hD0 : (log w)^4≤(1/2)*w^δ := by
    simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (show 0≤(log w)^4 by positivity),abs_of_pos (rpow_pos_of_pos hw0 _)] using hp
  have hsize : 2≤ highLog w δ-lowLog w := by
    have hh : 2≤ w^δ-(log w)^4 := by linarith
    unfold highLog lowLog
    nlinarith only [mul_le_mul_of_nonneg_right hh hv0.le,hv]
  let d := highLog w δ-lowLog w
  let ξ := 1/w^20
  let n := count w δ
  have hξ0 : 0< ξ := by dsimp [ξ]; positivity
  have hξ1 : ξ≤1 := by
    dsimp [ξ]
    simpa only [one_div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (one_le_pow₀ hw1 (n:=20))
  have hdξ : 1≤ d/ξ := (le_div_iff₀ hξ0).mpr (by linarith)
  have hnlo : d/ξ≤(n:ℝ) := Nat.le_ceil _
  have hnup : (n:ℝ)≤2*(d/ξ) := by
    have h := Nat.ceil_lt_add_one (show 0≤ d/ξ by linarith)
    change (⌈d/ξ⌉₊:ℝ)≤_
    linarith
  have hnpos : 0<(n:ℝ) := by linarith
  have hsU : step w δ≤ ξ := by
    apply (div_le_iff₀ hnpos).mpr
    nlinarith only [(div_le_iff₀ hξ0).mp hnlo]
  have hsL : ξ/2≤ step w δ := by
    apply (le_div_iff₀ hnpos).mpr
    have hu := mul_le_mul_of_nonneg_right hnup hξ0.le
    have hc := div_mul_cancel₀ d hξ0.ne'
    nlinarith only [hu,hc]
  have hs0 : 0≤ step w δ := by linarith
  have hlU : lower w≤ upper w δ := by
    unfold lower upper
    apply rpow_le_rpow_of_exponent_le hw1
    linarith only [hD0,hbig]
  refine ⟨by exact_mod_cast hnpos,hlU,?_⟩
  intro i hi
  have hdiff : log (edge w δ (i+1))-log (edge w δ i)=step w δ := by
    simp only [edge,log_exp,Nat.cast_add,Nat.cast_one]
    ring
  rw [hdiff]
  refine ⟨exp_pos _,?_,hsU,?_⟩
  · calc
      1/(2*w^20)=ξ/2 := by dsimp [ξ]; field_simp [hw0.ne']
      _≤ step w δ := hsL
  · apply (le_div_iff₀ hv0).mpr
    simp only [edge,log_exp,lowLog]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hs0)

def binInner (w δ : ℝ) (p i : ℕ) : Prop :=
  i< count w δ ∧ edge w δ i<(p:ℝ) ∧ (p:ℝ)≤ edge w δ (i+1)
def innerIdx (w δ : ℝ) (p : ℕ) :=
  if h : ∃ i,binInner w δ p i then h.choose else 0
def innerTag (w δ : ℝ) (p : ℕ) := log (edge w δ (innerIdx w δ p))/log w

theorem inner_idx_ok {w δ : ℝ} (hw : 0< w) (hn : 0< count w δ) {p : ℕ}
    (hp : p.Prime) (hl : ⌊lower w⌋₊< p) (hu : (p:ℝ)≤ upper w δ) :
    binInner w δ p (innerIdx w δ p) := by
  have hL : edge w δ 0<(p:ℝ) := by
    rw [edge_zero_inner hw]
    by_contra! h
    exact (not_le_of_gt hl) ((Nat.le_floor_iff' hp.ne_zero).mpr h)
  obtain ⟨i,hi,hlo,hup⟩ := bin_exists (edge w δ) p (count w δ) hL (by
    simpa only [edge_end_inner hw hn] using hu)
  have h : ∃ i,binInner w δ p i := ⟨i,hi,hlo,hup⟩
  simpa only [innerIdx,dite_eq_left h] using h.choose_spec

/-- The true inner prime grid gives the exact finite Cells hypothesis for
the reused no-stop recurrence. This statement does not yet assert its
small-radius total weight or the residual (1912) estimate. -/
theorem actual_inner_cells {δ : ℝ} (hδ : 0< δ) :
    ∀ᶠ w : ℝ in atTop,
      ⌊lower w⌋₊≤⌊upper w δ⌋₊ ∧
      Cells E (log w) (1/w^10) (innerTag w δ)
        (Nat.primesLE ⌊lower w⌋₊) (outer ⌊lower w⌋₊ ⌊upper w δ⌋₊) := by
  filter_upwards [inner_grid_eventually hδ,inner_uniform_source_cell,
    eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_gt_atTop (0:ℝ)] with w hg hc hw hv
  have hw0 : 0< w := zero_lt_one.trans hw
  refine ⟨Nat.floor_mono hg.2.1,?_⟩
  apply cells_of_actual_pairs E (log w) (1/w^10) (innerTag w δ) _ _
  intro p hp
  obtain ⟨hpL,hpu⟩ := mem_filter.mp hp
  obtain ⟨hpu',hpr⟩ := Nat.mem_primesLE.mp hpL
  have hb := inner_idx_ok hw0 hg.1 hpr hpu ((Nat.le_floor_iff' hpr.ne_zero).mp hpu')
  let i := innerIdx w δ p
  let l := innerTag w δ p
  obtain ⟨hpos,_,hwidth,hlo⟩ := hg.2.2 i hb.1
  have hl : log w*l=log (edge w δ i) := by
    dsimp only [l,innerTag,i]
    field_simp [hv.ne']
  have hL : log w*l≤ log (p:ℝ) := by rw [hl]; exact log_le_log hpos hb.2.1.le
  have hU : log (p:ℝ)≤ log w*l+1/w^20 := by
    rw [hl]
    have hp0 : (0:ℝ)< p := by exact_mod_cast hpr.pos
    linarith only [log_le_log hp0 hb.2.2,hwidth]
  have hcell (R : ℝ) := hc p l R hpr hlo hL hU
  refine ⟨?_,?_,?_⟩
  · simpa only [betaMinus_source,l] using (hcell 0).1
  · intro R hR; simpa only [betaMinus_source] using (hcell R).2.1 hR
  · intro R hR; simpa only [betaPlus_source,l] using (hcell R).2.2 hR

end
end DotJac20261227.DayInnerGrid170
