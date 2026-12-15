import JacobsthalResearch.SieveModel

open Filter Real
open scoped Topology

namespace JacobsthalResearch.Sieve

theorem floor_square_growth : Growth (fun z => ⌊z^2⌋₊) := by
  have hl : Tendsto (fun z : ℝ => 2 - log 2 / log z) atTop (𝓝 2) := by
    simpa only [sub_zero] using
      (((tendsto_const_nhds (x := log 2)).div_atTop tendsto_log_atTop).const_sub 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (2:ℝ)] with z hz
    have hz' : 0 < z := by linarith
    have hy : z^2/2 ≤ (⌊z^2⌋₊:ℝ) := by nlinarith [Nat.lt_floor_add_one (z^2)]
    have hp := Real.log_le_log (by positivity) hy
    rw [log_div (by positivity) (by norm_num),log_pow] at hp
    push_cast at hp
    unfold s
    have h := log_pos (show 1 < z by linarith)
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (2:ℝ)] with z hz
    have hy := Nat.lt_floor_add_one (z^2)
    have hp := log_le_log (by nlinarith : 0 < (⌊z^2⌋₊:ℝ)) (Nat.floor_le (sq_nonneg z))
    rw [log_pow] at hp
    push_cast at hp
    exact (div_le_iff₀ (log_pos (show 1 < z by linarith))).mpr hp

/-- 若对任意允许的长度函数最终成立，则长宽比在 2 的某个邻域内可以统一选择门槛。 -/
theorem uniform_of_functions (R : ℝ → ℕ → Prop)
    (h : ∀ Y : ℝ → ℕ, Growth Y → ∀ᶠ z : ℝ in atTop, R z (Y z)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z : ℝ in atTop, ∀ y : ℕ, |s y z-2| < δ → R z y := by
  classical
  by_contra hn
  have bad (n : ℕ) (x : ℝ) :
      ∃ z : ℝ, x+1 ≤ z ∧ ∃ y : ℕ, |s y z-2| < ((n:ℝ)+1)⁻¹ ∧ ¬ R z y := by
    by_contra! hb
    exact hn ⟨((n:ℝ)+1)⁻¹, by positivity, eventually_atTop.mpr ⟨x+1,hb⟩⟩
  choose f hf using bad
  let Z : ℕ → ℝ := Nat.rec (f 0 0) (fun n t => f (n+1) t)
  have hz0 : 0+1 ≤ Z 0 := (hf 0 0).1
  have hz (n : ℕ) : Z n + 1 ≤ Z (n+1) := (hf (n+1) (Z n)).1
  have hm : StrictMono Z := strictMono_nat_of_lt_succ fun n => by linarith [hz n]
  have hbig : Tendsto Z atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    induction n with
    | zero => push_cast; linarith
    | succ n ih => push_cast; linarith [hz n]
  have hw (n : ℕ) : ∃ y : ℕ, |s y (Z n)-2| < ((n:ℝ)+1)⁻¹ ∧ ¬ R (Z n) y := by
    cases n with
    | zero => exact (hf 0 0).2
    | succ n => exact (hf (n+1) (Z n)).2
  choose y hy using hw
  let Y : ℝ → ℕ := Function.extend Z y (fun z => ⌊z^2⌋₊)
  have he (n : ℕ) : Y (Z n) = y n := hm.injective.extend_apply _ _ _
  have hY : Growth Y := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    obtain ⟨n,hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 ε hε)
    filter_upwards [eventually_ge_atTop (Z n), (Metric.tendsto_nhds.mp floor_square_growth) ε hε]
      with z hz hf
    rcases Classical.em (∃ k : ℕ, Z k = z) with hr | hr
    · obtain ⟨k,rfl⟩ := hr
      rw [he, Real.dist_eq]
      exact (hy k).1.trans (hN k (hm.le_iff_le.mp hz))
    · have hfall : Y z = ⌊z^2⌋₊ := by simp [Y,hr]
      rw [hfall]
      exact hf
  obtain ⟨n,hgood⟩ := (hbig.eventually (h Y hY)).exists
  rw [he] at hgood
  exact (hy n).2 hgood

theorem all_sequences {ι : Type*} {l : Filter ι} {Z : ι → ℝ} {Y : ι → ℕ}
    (hz : Tendsto Z l atTop) (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2))
    (R : ℝ → ℕ → Prop) (h : ∀ y : ℝ → ℕ, Growth y → ∀ᶠ z : ℝ in atTop, R z (y z)) :
    ∀ᶠ t in l, R (Z t) (Y t) := by
  obtain ⟨δ,hδ,hh⟩ := uniform_of_functions R h
  filter_upwards [hz.eventually hh, (Metric.tendsto_nhds.mp hy) δ hδ] with t ht hv
  exact ht _ (by rwa [Real.dist_eq] at hv)

end JacobsthalResearch.Sieve
