import JacobsthalResearch.IntervalUpper

open Filter Real Finset

namespace JacobsthalResearch.Interval
noncomputable section

theorem length_from_bound {k H C K : ℝ} (hC : 0 ≤ C) (hk : 1 < k)
    (hK : C < K) (hlarge : 2 / (K-C) ≤ k) (hl : 1 < log k)
    (hll : 1 ≤ log (log k)) (hkH : k ≤ H) (hb : k ≤ bound K H) :
    k/2 * (log k + (1+C) * log (log k) - log 2) ≤ H - 1 := by
  have hk' := zero_lt_one.trans hk
  have hK' := hC.trans hK.le
  have hlog := log_le_log hk' hkH
  have hlog' : 0 < log k := log_pos hk
  have hlogH : 1 < log H := hl.trans_le hlog
  have hloglog := log_le_log hlog' hlog
  have hd := (le_div_iff₀ (D_pos hK' hlogH)).mp hb
  have hH : k * log k / 2 ≤ H := by
    have ht : log k ≤ D K H := hlog.trans (le_add_of_nonneg_right
      (mul_nonneg hK' (log_pos hlogH).le))
    linarith [mul_le_mul_of_nonneg_left ht hk'.le]
  have h := log_le_log (by positivity) hH
  rw [log_div (by positivity) (by norm_num),log_mul hk'.ne' hlog'.ne'] at h
  have he : 2 ≤ k * (K-C) * log (log k) :=
    ((div_le_iff₀ (sub_pos.mpr hK)).mp hlarge).trans
      (le_mul_of_one_le_right (mul_nonneg hk'.le (sub_pos.mpr hK).le) hll)
  have hmain : log k + log (log k) - log 2 + K * log (log k) ≤ D K H :=
    add_le_add h (mul_le_mul_of_nonneg_left hloglog hK')
  linarith only [hd,he,mul_le_mul_of_nonneg_left hmain hk'.le]

theorem span_lower {C u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hC : 0 ≤ C)
    (hc : C < coefficient u) :
    ∀ᶠ k : ℕ in atTop, ∀ (S : Finset ℤ) (b : ℤ) (H : ℕ),
      S.card = k → InBlock S b H → Sparse S →
      (k:ℝ)/2 * (log k + (1+C) * log (log k) - log 2) ≤ (H:ℝ) - 1 := by
  obtain ⟨K,hK,hK'⟩ := exists_between hc
  obtain ⟨H₀,hh⟩ := eventually_atTop.mp (interval_upper hu hu' (hC.trans hK.le) hK')
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop H₀,ht.eventually_gt_atTop 1,
    ht.eventually_ge_atTop (2/(K-C)),(tendsto_log_atTop.comp ht).eventually_gt_atTop 1,
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp ht)).eventually_ge_atTop 1]
    with k h₀ hk hlarge hl hll
  intro S b H hcard hs hp
  have hkH : k ≤ H := hcard ▸ card_le_length hs
  have hb := hh H (h₀.trans hkH) b S hs hp
  rw [hcard] at hb
  exact length_from_bound hC hk hK hlarge hl hll (Nat.cast_le.mpr hkH) hb

/-- (1675) 对允许每个指定类出现一次的集合也成立。 -/
theorem diameter_sparse :
    ∀ᶠ k : ℕ in atTop, ∀ (S : Finset ℤ) (hn : S.Nonempty),
      S.card = k → Sparse S →
      (k:ℝ)/2 * (log k + 63507/20000 * log (log k) - log 2) ≤
        ((S.max' hn - S.min' hn : ℤ):ℝ) := by
  have ht := span_lower (u := 2219/1000) (C := 43507/20000)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [fixed_margin])
  filter_upwards [ht] with k hk
  intro S hn hcard hs
  let d := S.max' hn - S.min' hn
  have hd : 0 ≤ d := sub_nonneg.mpr (S.min'_le _ (S.max'_mem hn))
  have he : (d.toNat:ℤ) = d := Int.toNat_of_nonneg hd
  have hh : InBlock S (S.min' hn) (d.toNat+1) := by
    intro n h
    have h₁ := S.min'_le n h
    have h₂ := S.le_max' n h
    unfold d at *
    omega
  have hu := hk S _ _ hcard hh hs
  rw [show (1:ℝ)+43507/20000 = 63507/20000 by norm_num] at hu
  apply hu.trans_eq
  change _ = (d:ℝ)
  push_cast
  exact_mod_cast (by omega : (d.toNat:ℤ) + 1 - 1 = d)

/-- 缺少一个余数类的手稿原式。 -/
theorem diameter_admissible :
    ∀ᶠ k : ℕ in atTop, ∀ (S : Finset ℤ) (hn : S.Nonempty),
      S.card = k → (∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ n ∈ S, ¬ Int.ModEq (p:ℤ) n a) →
      (k:ℝ)/2 * (log k + 63507/20000 * log (log k) - log 2) ≤
        ((S.max' hn - S.min' hn : ℤ):ℝ) := by
  filter_upwards [diameter_sparse] with k hk
  intro S hn hcard hs
  apply hk S hn hcard
  intro p hp
  obtain ⟨a,ha⟩ := hs p hp
  refine ⟨a,card_le_one.mpr ?_⟩
  intro n hn' m hm
  exact (ha n (mem_filter.mp hn').1 (mem_filter.mp hn').2).elim

end
end JacobsthalResearch.Interval
