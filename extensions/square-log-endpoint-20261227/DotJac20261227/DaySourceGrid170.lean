import DotJac20261227.DayScheduledOuter170
import DotJac20261227.MorningBetaMesh170
import DotJac20261227.DayLossScale170

open Finset Filter Real JacobsthalQueue.FinalBridge226
open scoped Topology BigOperators
namespace DotJac20261227.DaySourceGrid170
open DotJac20261227.MorningEqualLogBins170 DotJac20261227.DayCutoffs170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.MorningBetaMesh170
noncomputable section
open Classical

def binMatches (w δ : ℝ) (p i : ℕ) : Prop :=
  i< count w δ ∧ edge w δ i<(p:ℝ) ∧ (p:ℝ)≤ edge w δ (i+1)

def idx (w δ : ℝ) (p : ℕ) : ℕ :=
  if h : ∃ i,binMatches w δ p i then h.choose else 0

def tag (w δ : ℝ) (p : ℕ) : ℝ := log (edge w δ (idx w δ p))/log w

def cutoff (w δ : ℝ) := edge w δ 0

theorem edge_zero (w δ : ℝ) (hw : 0< w) :
    cutoff w δ=w^(w^δ) := by
  simp only [cutoff,edge,Nat.cast_zero,zero_mul,add_zero,lo]
  rw [show w^(w^δ)=exp (log w*(w^δ)) from rpow_def_of_pos hw (w^δ)]
  congr 1
  ring

theorem grid_end {w δ : ℝ} (hn : 0< count w δ) :
    edge w δ (count w δ)=exp w := by
  have hnr : 0<(count w δ:ℝ) := by exact_mod_cast hn
  unfold edge step
  rw [←mul_div_assoc,mul_div_cancel_left₀ _ hnr.ne']
  congr 1
  ring

theorem bin_exists (edge' : ℕ→ℝ) (x : ℝ) (n : ℕ) (hl : edge' 0< x) (hu : x≤ edge' n) :
    ∃ i< n,edge' i< x ∧ x≤ edge' (i+1) := by
  induction n with
  | zero => exact (not_lt_of_ge hu hl).elim
  | succ n ih =>
    by_cases hn : x≤ edge' n
    · obtain ⟨i,hi,hL,hU⟩ := ih hn
      exact ⟨i,hi.trans (Nat.lt_succ_self n),hL,hU⟩
    · exact ⟨n,Nat.lt_succ_self n,lt_of_not_ge hn,hu⟩

theorem idx_matches {w δ : ℝ} {p : ℕ} (hp : p.Prime)
    (hn : 0< count w δ) (hL : ⌊cutoff w δ⌋₊< p) (hu : (p:ℝ)≤ exp w) :
    binMatches w δ p (idx w δ p) := by
  have hlt : edge w δ 0<(p:ℝ) := by
    by_contra! h
    exact (not_le_of_gt hL) ((Nat.le_floor_iff' hp.ne_zero).mpr h)
  obtain ⟨i,hi,hlo,hup⟩ := bin_exists (edge w δ) p (count w δ) hlt (by
    simpa only [grid_end hn] using hu)
  have h : ∃ i,binMatches w δ p i := ⟨i,hi,hlo,hup⟩
  simpa only [idx,dite_eq_left h] using h.choose_spec

/-- Assign every prime in the actual outer interval an actual numbered
closed-right bin. The same label is used at every depth and for all residue
assignments. The true finite prime-grid model follows uniformly. -/
theorem actual_cells_eventually {δ : ℝ} (hδ : 0< δ) (hδ' : δ<1) :
    ∀ᶠ z : ℝ in atTop,
      let w := log z
      let U := cutoff w δ
      let l := tag w δ
      ⌊U⌋₊≤⌊z⌋₊ ∧ Cells E (log w) (1/w^10) l (Nat.primesLE ⌊U⌋₊) (outer ⌊U⌋₊ ⌊z⌋₊) := by
  filter_upwards [tendsto_log_atTop.eventually (uniform_indexed_cell hδ hδ'),
    tendsto_log_atTop.eventually (eventual_grid hδ'),eventually_gt_atTop (1:ℝ)] with z hm hg hz
  let w := log z
  let U := cutoff w δ
  let l := tag w δ
  have hu : U≤ z := by
    have h0 := hg.2 0 hg.1
    have hh := h0.2.1
    have hw := (show 0< w from log_pos hz)
    have hstep : 0≤ step w δ := by
      have hi : log (edge w δ (0+1))-log (edge w δ 0)=step w δ := by
        simp [edge]
      rw [hi] at h0
      exact (show 0≤1/(2*w^20) by positivity).trans h0.2.2.1
    have hx : U≤ edge w δ 1 := by
      unfold U cutoff edge
      apply exp_le_exp.mpr
      simp
      linarith
    exact hx.trans (by simpa [w,exp_log (zero_lt_one.trans hz)] using hh)
  refine ⟨Nat.floor_mono hu,?_⟩
  apply cells_of_actual_pairs E (log w) (1/w^10) l _ _
  intro p hp
  have hpu := (mem_filter.mp hp).2
  obtain ⟨hpz,hpr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have hprz : (p:ℝ)≤ z := (Nat.le_floor_iff' hpr.ne_zero).mp hpz
  have hbin := idx_matches hpr hg.1 hpu (by simpa [w,exp_log (zero_lt_one.trans hz)] using hprz)
  have hh (R : ℝ) := hm (idx w δ p) p R hbin.1 hpr hbin.2.1 hbin.2.2
  refine ⟨?_,?_,?_⟩
  · simpa only [betaMinus_source,l,tag,w] using (hh 0).1
  · intro R hR; simpa only [betaMinus_source,l,tag,w] using (hh R).2.1 hR
  · intro R hR; simpa only [betaPlus_source,l,tag,w] using (hh R).2.2 hR

theorem edges_mono {w δ : ℝ} (hs : 0≤ step w δ) : Monotone (edge w δ) := by
  intro i j h
  unfold edge
  apply exp_le_exp.mpr
  have hij : (i:ℝ)≤ (j:ℝ) := by exact_mod_cast h
  exact add_le_add_right (mul_le_mul_of_nonneg_right hij hs) _

theorem bin_unique {w δ : ℝ} (hs : 0≤ step w δ) {p i j : ℕ}
    (hi : binMatches w δ p i) (hj : binMatches w δ p j) : i=j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have he := edges_mono hs (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hi.2.2.trans he)) hj.2.1
  · have he := edges_mono hs (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hj.2.2.trans he)) hi.2.1

theorem idx_of_matches {w δ : ℝ} (hs : 0≤ step w δ) {p i : ℕ}
    (hi : binMatches w δ p i) : idx w δ p=i := by
  have h : ∃ j,binMatches w δ p j := ⟨i,hi⟩
  unfold idx
  rw [dite_eq_left h]
  exact bin_unique hs h.choose_spec hi

theorem tag_eq_of_matches {w δ : ℝ} (hs : 0≤ step w δ) {p i : ℕ}
    (hi : binMatches w δ p i) : tag w δ p=log (edge w δ i)/log w := by
  rw [tag,idx_of_matches hs hi]
end
end DotJac20261227.DaySourceGrid170
