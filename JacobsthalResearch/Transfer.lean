import JacobsthalResearch.Critical

open Filter Real OAI.Erdos970.NumberTheoryLean
open ProgressionSieve

namespace JacobsthalResearch

noncomputable def sieveTop (A x : ℝ) : ℝ := A * x * log x / log (log x)

theorem sieveTop_bounds {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ x : ℝ in atTop,
      1 < x ∧ 1 ≤ log (log x) ∧ x ≤ sieveTop A x ∧ sieveTop A x ≤ x ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hs := isLittleO_log_id_atTop.bound (inv_pos.mpr hA0)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1, hs] with x hx hll hs
  change 1 ≤ log (log x) at hll
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have hll0 : 0 < log (log x) := by linarith
  have hb : log x ≤ A⁻¹ * x := by
    simpa only [id, Real.norm_eq_abs, abs_of_pos hl, abs_of_pos hx0] using hs
  have hAl : A * log x ≤ x := by
    rw [← div_eq_inv_mul] at hb
    rw [mul_comm]
    exact (le_div_iff₀ hA0).mp hb
  refine ⟨hx, hll, ?_, ?_⟩
  · apply (le_div_iff₀ hll0).mpr
    calc
      _ ≤ x * log x := mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hl]) hx0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hx0.le hA) hl.le
  · apply (div_le_iff₀ hll0).mpr
    calc
      _ = (A * log x) * x := by ring
      _ ≤ x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hAl hx0.le
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg x) hll

theorem sieveTop_tendsto {A : ℝ} (hA : 1 ≤ A) : Tendsto (sieveTop A) atTop atTop :=
  tendsto_atTop_mono' atTop ((sieveTop_bounds hA).mono fun _ h => h.2.2.1) tendsto_id

theorem critical_at_sieveTop {C A x : ℝ} (hC : 0 < C) (hA : 1 ≤ A)
    (hx : 1 < x) (hll : 1 ≤ log (log x)) (hlo : x ≤ sieveTop A x) :
    (criticalLength C (sieveTop A x) : ℝ) ≤
      A ^ 2 * x ^ 2 / ((log x) ^ (C - 2) * log (log x) ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have hzl := log_pos (hx.trans_le hlo)
  have hll0 : 0 < log (log x) := by linarith
  have hA0 : 0 < A := by linarith
  calc
    _ ≤ (sieveTop A x) ^ 2 / (log (sieveTop A x)) ^ C := Nat.floor_le (by positivity)
    _ ≤ (sieveTop A x) ^ 2 / (log x) ^ C :=
      div_le_div_of_nonneg_left (sq_nonneg _) (rpow_pos_of_pos hl _)
        (rpow_le_rpow hl.le (log_le_log hx0 hlo) hC.le)
    _ = _ := by
      have he : (log x) ^ C = (log x) ^ (C - 2) * (log x) ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_add hl, sub_add_cancel]
      rw [he]
      unfold sieveTop
      field_simp

theorem deletion_separation {A c x z Y : ℝ} (hc : 0 < c) (hA : 2550 < c * A)
    (hx : 1 < x) (hll : 1 ≤ log (log x)) (hz : z = sieveTop A x)
    (hlo : x ≤ z) (hhi : z ≤ x ^ 2) (hY : 0 < Y) :
    x * (1275 * Y / (z * log z)) < c * Y * log (log z) / (log z) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hz0 := hx0.trans_le hlo
  have hl := log_pos hx
  have hzl := log_pos (hx.trans_le hlo)
  have hll0 : 0 < log (log x) := by linarith
  have hlog : log z ≤ 2 * log x := by
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log hz0 hhi
  have hloglog := log_le_log hl (log_le_log hx0 hlo)
  have hsep : 1275 * x * log z < c * z * log (log z) := by
    calc
      _ ≤ 1275 * x * (2 * log x) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2550 * (x * log x) := by ring
      _ < c * A * (x * log x) := mul_lt_mul_of_pos_right hA (by positivity)
      _ = c * z * log (log x) := by rw [hz, sieveTop]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hloglog (by positivity)
  field_simp
  linarith

/-- 将任意固定的临界指数 C 转成 Jacobsthal 上界，损失恰好两个对数幂。 -/
theorem jacobsthal_of_critical {C : ℝ} (hC : 0 < C) (lower : CriticalLower C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
      ∃ m : ℕ, Targets.IsJacobsthalBound k m ∧
        (m : ℝ) ≤ D * (k : ℝ) ^ 2 /
          ((log (k : ℝ)) ^ (C - 2) * log (log (k : ℝ)) ^ 2) := by
  obtain ⟨c, hc, hlower⟩ := lower
  let A := max 1 (2551 / c)
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := by linarith
  have hsep : 2550 < c * A := by
    have h := (div_le_iff₀ hc).mp (le_max_right (1 : ℝ) (2551 / c))
    dsimp [A]
    linarith
  refine ⟨A ^ 2, sq_pos_of_pos hA0, ?_⟩
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := (sieveTop_tendsto hA).comp hcast
  filter_upwards [hcast.eventually (sieveTop_bounds hA), hu.eventually hlower,
    hu.eventually (critical_deletion hC), hu.eventually (critical_length_bounds hC)]
    with k hb hd he hy
  obtain ⟨hx, hll, hlo, hhi⟩ := hb
  let z := sieveTop A k
  have hz : 0 < z := zero_lt_one.trans (hx.trans_le hlo)
  have hY : 0 < (criticalLength C z : ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < 2 * z * √z) hy.1
  refine ⟨criticalLength C z, ?_, critical_at_sieveTop hC hA hx hll hlo⟩
  apply isJacobsthalBound_of_cutoff_lower _ _ k he.1 hd
  exact (mul_le_mul_of_nonneg_left he.2 (Nat.cast_nonneg k)).trans_lt
    (deletion_separation hc hsep hx hll rfl hlo hhi hY)

theorem improved_of_critical (lower : CriticalLower (43507 / 20000)) :
    ImprovedJacobsthal := by
  have h := jacobsthal_of_critical (by norm_num) lower
  rw [show (43507 / 20000 : ℝ) - 2 = ((3507 / 20000 : ℚ) : ℝ) by norm_num] at h
  exact h

end JacobsthalResearch
