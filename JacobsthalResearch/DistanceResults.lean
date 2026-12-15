import JacobsthalResearch.DistanceModel

open Filter Real Finset JacobsthalResearch.Interval

namespace JacobsthalResearch.Distance
noncomputable section

theorem L_le_M (T Y : ℕ) (a : ℕ → ℤ) : L T Y a ≤ M T Y a :=
  score_le_best (automatic_subset T Y a) (automatic_compatible T Y a)

theorem T_L_le_T_M (T Y : ℕ) : T_L T Y ≤ T_M T Y := by
  obtain ⟨a,ha⟩ := (T_L_isGreatest T Y).1
  exact ha.symm.trans_le ((L_le_M T Y a).trans (M_le_T_M T Y a))

theorem M_difference (T Y : ℕ) (a : ℕ → ℤ) : M 0 Y a - M 0 T a ≤ M T Y a := by
  obtain ⟨S,hs,hc,he⟩ := M_attained 0 Y a
  have h₁ : cut S T ⊆ Ioc ((0:ℕ):ℤ) (T:ℤ) := by
    intro d hd
    obtain ⟨hd,ht⟩ := mem_filter.mp hd
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hs hd)).1,ht⟩
  have h₂ : (S.filter fun n => ¬ n ≤ (T:ℤ)) ⊆ Ioc (T:ℤ) (Y:ℤ) := by
    intro d hd
    obtain ⟨hd,ht⟩ := mem_filter.mp hd
    exact mem_Ioc.mpr ⟨lt_of_not_ge ht,(mem_Ioc.mp (hs hd)).2⟩
  have hu : score (cut S T) ≤ M 0 T a := score_le_best h₁ (hc.mono (filter_subset _ _))
  have hv : score (S.filter fun n => ¬ n ≤ (T:ℤ)) ≤ M T Y a :=
    score_le_best h₂ (hc.mono (filter_subset _ _))
  have hs' : score (cut S T) + score (S.filter fun n => ¬ n ≤ (T:ℤ)) = score S :=
    sum_filter_add_sum_filter_not S (fun n => n ≤ (T:ℤ)) (fun n => 1/(n:ℝ))
  linarith

theorem L_difference {T Y : ℕ} (hy : T ≤ Y) (a : ℕ → ℤ) :
    L 0 Y a - L 0 T a = L T Y a := by
  have h₁ : (automaticSet 0 Y a).filter (fun n => n ≤ (T:ℤ)) = automaticSet 0 T a := by
    ext d
    by_cases h : automatic a d <;> simp [automaticSet,h]
    omega
  have h₂ : (automaticSet 0 Y a).filter (fun n => ¬ n ≤ (T:ℤ)) = automaticSet T Y a := by
    ext d
    by_cases h : automatic a d <;> simp [automaticSet,h]
    omega
  have he := sum_filter_add_sum_filter_not (automaticSet 0 Y a)
    (fun n => n ≤ (T:ℤ)) (fun n => 1/(n:ℝ))
  rw [h₁,h₂] at he
  unfold L score
  linarith

theorem T_M_difference (T Y : ℕ) : T_M 0 Y - T_M 0 T ≤ T_M T Y := by
  obtain ⟨a,ha⟩ := (T_M_isGreatest 0 Y).1
  linarith [M_le_T_M 0 T a, M_difference T Y a, M_le_T_M T Y a]

theorem T_L_difference {T Y : ℕ} (hy : T ≤ Y) : T_L 0 Y - T_L 0 T ≤ T_L T Y := by
  obtain ⟨a,ha⟩ := (T_L_isGreatest 0 Y).1
  linarith [L_le_T_L 0 T a, L_difference hy a, L_le_T_L T Y a]

/-- 原式 (1670) 的误差可加强到 24/(log T)^2。 -/
theorem theorem201 :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℕ, T ≤ Y →
      T_M T Y ≤ 2*log (log Y/log T) - 2*(43507/20000)*(W T-W Y)
        - 2*(1/log T-1/log Y) + 24/(log T)^2 := by
  filter_upwards [score_217535] with T ht
  intro Y hy
  obtain ⟨S,hs,hp,he⟩ := T_M_attained T Y
  exact he.symm.trans_le (ht Y hy S hs hp)

def upper (T Y : ℕ) := main (43507/20000) T Y + 24/(log T)^2

theorem increments :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℕ, T ≤ Y →
      T_L T Y ≤ upper T Y ∧
      T_M 0 Y - T_M 0 T ≤ upper T Y ∧ T_L 0 Y - T_L 0 T ≤ upper T Y ∧
      ∀ a : ℕ → ℤ, M T Y a ≤ upper T Y ∧ L T Y a ≤ upper T Y ∧
        M 0 Y a - M 0 T a ≤ upper T Y ∧ L 0 Y a - L 0 T a ≤ upper T Y := by
  filter_upwards [theorem201] with T ht
  intro Y hy
  have hu : T_M T Y ≤ upper T Y := ht Y hy
  have hv := (T_L_le_T_M T Y).trans hu
  refine ⟨hv,(T_M_difference T Y).trans hu,(T_L_difference hy).trans hv,?_⟩
  intro a
  have hm := (M_le_T_M T Y a).trans hu
  have hl := (L_le_T_L T Y a).trans hv
  exact ⟨hm,hl,(M_difference T Y a).trans hm,(L_difference hy a).trans_le hl⟩

/-- 在实际整数 n 上取余数 r(p)=n mod p。 -/
theorem integer_increments :
    ∀ᶠ T : ℕ in atTop, ∀ Y n : ℕ, T ≤ Y → Y < n →
      M 0 Y (fun _ => (n:ℤ)) - M 0 T (fun _ => (n:ℤ)) ≤ upper T Y ∧
      L 0 Y (fun _ => (n:ℤ)) - L 0 T (fun _ => (n:ℤ)) ≤ upper T Y := by
  filter_upwards [increments] with T ht
  exact fun Y n hy _ => ((ht Y hy).2.2.2 (fun _ => (n:ℤ))).2.2

theorem power_main {a T : ℝ} (ha : 1 < a) (ht : 1 < T)
    (hl : 12/(1-1/a) ≤ log T) :
    main (43507/20000) T (T^a) + 24/(log T)^2 ≤
      2*log a - (43507/10000)*(1-1/a)*log (log T)/log T := by
  have hp := zero_lt_one.trans ha
  have hT := zero_lt_one.trans ht
  have hv := log_pos ht
  have hd : 0 < 1-1/a := sub_pos.mpr ((div_lt_one hp).mpr ha)
  have he : 24/(log T)^2 ≤ 2*(1/log T - 1/(a*log T)) := by
    have h := (div_le_iff₀ hd).mp hl
    field_simp at h ⊢
    linarith only [h]
  have hw : (1-1/a)*log (log T)/log T ≤ W T - W (T^a) := by
    unfold W
    rw [log_rpow hT,log_mul hp.ne' hv.ne']
    field_simp
    linarith only [log_le_sub_one_of_pos hp]
  rw [main, log_rpow hT, mul_div_cancel_right₀ _ hv.ne']
  simp only [div_eq_mul_inv] at he hw ⊢
  linarith only [he,hw]

/-- (1671) 的严格版本，对固定 a>1 不需写出 o(1) 项。 -/
theorem theorem201_power {a : ℝ} (ha : 1 < a) :
    ∀ᶠ T : ℕ in atTop, T_M T ⌊(T:ℝ)^a⌋₊ ≤
      2*log a - (43507/10000)*(1-1/a)*log (log T)/log T := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [theorem201, ht.eventually
    (good_eventually (C := 43507/20000) (K := 3) (by norm_num) (by norm_num)),
    (tendsto_log_atTop.comp ht).eventually_ge_atTop (12/(1-1/a))] with T hu hg hl
  have he : (T:ℝ) ≤ (T:ℝ)^a := by
    simpa only [Real.rpow_one] using rpow_le_rpow_of_exponent_le hg.large.le ha.le
  have hY : T ≤ ⌊(T:ℝ)^a⌋₊ := Nat.le_floor he
  have hy : (T:ℝ) ≤ (⌊(T:ℝ)^a⌋₊:ℝ) := Nat.cast_le.mpr hY
  have hy' := Nat.floor_le (show 0 ≤ (T:ℝ)^a by positivity)
  refine (hu _ hY).trans (le_trans ?_ (power_main ha hg.large hl))
  change main (43507/20000) T ⌊(T:ℝ)^a⌋₊ + 24/(log T)^2 ≤ _
  rw [← potential_sub hg.large hy, ← potential_sub hg.large he]
  linarith only [hg.potential_mono hy hy']

end
end JacobsthalResearch.Distance
