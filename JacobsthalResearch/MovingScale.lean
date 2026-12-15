import JacobsthalResearch.SharpRemainder

open Filter Real Set OAI.Erdos970 NumberTheoryLean FinitePathGeometry
open scoped Topology

namespace JacobsthalResearch.Moving
noncomputable section

variable {ι : Type*} {l : Filter ι} {Z Y : ι → ℝ}

/-- 实数长度下，所数的整数仍为 1 到 Y 向下取整。 -/
def N (Y z : ℝ) (A : ℕ → ℤ) := Paper.N ⌊Y⌋₊ z A

def s (Y z : ℝ) := log Y / log z

def r (u a Y z : ℝ) := log Y / log (Paper.w z) + u - a

def root (u : ℝ) (up : Bool) (a Y z : ℝ) :=
  Paper.P u (Paper.w z) up (r u a Y z)
    (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊Paper.w z⌋₊)

def error (u : ℝ) (up : Bool) (a Y z : ℝ) :=
  let t := r u a Y z / Paper.B z
  root u up a Y z - Paper.V z / Paper.V (Paper.w z) * Paper.f up t -
    Paper.σ up * Paper.φ up t / (r u a Y z)^2 * (u * Paper.I u / Paper.M)

theorem length_above (hz : Tendsto Z l atTop) (hp : ∀ᶠ t in l, 0 < Y t)
    (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) :
    ∀ᶠ t in l, Z t < Y t := by
  filter_upwards [hz.eventually_gt_atTop 1,hp,(tendsto_order.mp hy).1 1 (by norm_num)] with t h p hs
  rw [s,lt_div_iff₀ (log_pos h),one_mul] at hs
  exact (log_lt_log_iff (zero_lt_one.trans h) p).mp hs

theorem floor_log (h : Tendsto Y l atTop) :
    Tendsto (fun t => log (Y t) - log (⌊Y t⌋₊ : ℝ)) l (𝓝 0) := by
  have hq := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp h).log (by norm_num : (1 : ℝ) ≠ 0)
  rw [log_one] at hq
  simpa only [neg_zero] using hq.neg.congr' (f₂ := fun t => log (Y t) - log (⌊Y t⌋₊ : ℝ)) (by
    filter_upwards [h.eventually_gt_atTop 1] with t ht
    have hf : 0 < (⌊Y t⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr ht.le
    simp only [Function.comp_apply,log_div hf.ne' (zero_lt_one.trans ht).ne',neg_sub])

theorem floor_growth (hz : Tendsto Z l atTop) (hp : ∀ᶠ t in l, 0 < Y t)
    (hy : Tendsto (fun t => s (Y t) (Z t)) l (𝓝 2)) :
    Tendsto (fun t => Sieve.s ⌊Y t⌋₊ (Z t)) l (𝓝 2) := by
  have ht := tendsto_atTop_mono' l ((length_above hz hp hy).mono fun _ h => h.le) hz
  have h := hy.sub ((floor_log ht).div_atTop (tendsto_log_atTop.comp hz))
  rw [sub_zero] at h
  apply h.congr
  intro t
  simp only [Function.comp_apply,s,Sieve.s,sub_div, sub_sub_cancel]

theorem floor_shift (hz : Tendsto Z l atTop) (ht : Tendsto Y l atTop) :
    Tendsto (fun t => Sieve.B (Z t) * (s (Y t) (Z t) - Sieve.s ⌊Y t⌋₊ (Z t))) l (𝓝 0) := by
  apply ((floor_log ht).div_atTop (tendsto_log_atTop.comp (Sieve.w_tendsto.comp hz))).congr'
  filter_upwards [hz.eventually_gt_atTop 1] with t h
  have hv := log_pos h
  simp only [Function.comp_apply,s,Sieve.s,Sieve.B,← sub_div]
  rw [div_mul_div_comm,mul_comm (log (Z t)),mul_div_mul_right _ _ hv.ne']

theorem fine_scale :
    Tendsto (fun z : ℝ => (1 / z) / Sieve.rate z) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (s:=1) (by norm_num)).tendsto_div_nhds_zero
  simp only [rpow_ofNat,rpow_one] at ht
  apply (ht.div_atTop (tendsto_log_atTop.comp tendsto_log_atTop)).congr
  intro z
  simp only [Function.comp_apply,Sieve.rate]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, one_mul]

theorem count_bound (Y z : ℝ) (A : ℕ → ℤ) : N Y z A ≤ ⌊Y⌋₊ := by
  classical
  unfold N Paper.N
  apply (Finset.card_filter_le _ _).trans
  simp

theorem count_ratio {z Y : ℝ} (hz : 1 < z) (hy : z < Y) (A : ℕ → ℤ) :
    |(N Y z A : ℝ) / Y - (N Y z A : ℝ) / (⌊Y⌋₊ : ℝ)| ≤ 1/z := by
  have hY := zero_lt_one.trans (hz.trans hy)
  have hf : 0 < (⌊Y⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr (hz.trans hy).le
  have h₁ := Nat.floor_le hY.le
  have h₂ := Nat.lt_floor_add_one Y
  have hN : (N Y z A : ℝ) ≤ ⌊Y⌋₊ := Nat.cast_le.mpr (count_bound Y z A)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left
    (Nat.cast_nonneg _) hf h₁))]
  apply le_trans _ (one_div_le_one_div_of_le (zero_lt_one.trans hz) hy.le)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : Y - (⌊Y⌋₊:ℝ) ≤ 1)
    (Nat.cast_nonneg (N Y z A) : 0 ≤ (N Y z A : ℝ))]

/-- 即使两个端点重合或次序改变，仍可选取导数表示差商乘以增量。 -/
theorem model_mvt (i : Side) {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    ∃ c ∈ uIcc x y, Sieve.model i y - Sieve.model i x = Sieve.modelD i c * (y-x) := by
  have h {a b : ℝ} (ha : 1 < a) (hab : a < b) :
      ∃ c ∈ Icc a b, Sieve.model i b - Sieve.model i a = Sieve.modelD i c * (b-a) := by
    obtain ⟨c,⟨hl,hu⟩,hc⟩ := exists_hasDerivAt_eq_slope (Sieve.model i) (Sieve.modelD i) hab
      (fun t ht => (Sieve.model_deriv i (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => Sieve.model_deriv i (ha.trans ht.1))
    exact ⟨c,⟨hl.le,hu.le⟩,(eq_div_iff (sub_pos.mpr hab).ne').mp hc |>.symm⟩
  rcases lt_trichotomy x y with hxy|rfl|hxy
  · rw [uIcc_of_le hxy.le]
    exact h hx hxy
  · exact ⟨x,left_mem_uIcc,by simp⟩
  · obtain ⟨c,hc,he⟩ := h hy hxy
    rw [uIcc_of_ge hxy.le]
    exact ⟨c,hc,by linarith⟩

theorem model_difference (i : Side) {X D : ι → ℝ} {v : ℝ}
    (hx : Tendsto X l (𝓝 2)) (hy : Tendsto Y l (𝓝 2))
    (hv : Tendsto (fun t => D t * (Y t - X t)) l (𝓝 v)) :
    Tendsto (fun t => Sieve.σ i * D t * (Sieve.model i (Y t) - Sieve.model i (X t))) l
      (𝓝 (exp eulerMascheroniConstant * Sieve.d i * v)) := by
  classical
  have hh (t : ι) : ∃ c ∈ uIcc (X t) (Y t), 1 < X t → 1 < Y t →
      Sieve.model i (Y t) - Sieve.model i (X t) = Sieve.modelD i c * (Y t-X t) := by
    by_cases h : 1 < X t ∧ 1 < Y t
    · obtain ⟨c,hc,he⟩ := model_mvt i h.1 h.2
      exact ⟨c,hc,fun _ _ => he⟩
    exact ⟨X t,left_mem_uIcc,fun x y => (h ⟨x,y⟩).elim⟩
  choose c hc hd using hh
  have hct : Tendsto c l (𝓝 2) := by
    have h₁ := hx.min hy
    have h₂ := hx.max hy
    rw [min_self] at h₁
    rw [max_self] at h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun t => (hc t).1) (fun t => (hc t).2)
  have hl := (((Sieve.modelD_cont i).tendsto.comp hct).const_mul (Sieve.σ i)).mul hv
  rw [Sieve.modelD_two,← mul_assoc,← mul_assoc,Sieve.σ_sq,one_mul] at hl
  apply hl.congr'
  filter_upwards [(tendsto_order.mp hx).1 1 (by norm_num),(tendsto_order.mp hy).1 1 (by norm_num)]
    with t h₁ h₂
  rw [hd t h₁ h₂]
  simp only [Function.comp_apply]
  ring

end
end JacobsthalResearch.Moving
