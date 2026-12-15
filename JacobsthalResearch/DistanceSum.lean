import JacobsthalResearch.DistanceCount

open Filter Real Finset JacobsthalResearch.Interval

namespace JacobsthalResearch.Distance
noncomputable section

def score (S : Finset ℤ) := ∑ n ∈ S, 1/(n:ℝ)

theorem score_step (S : Finset ℤ) (n : ℕ) :
    score (cut S (n+1)) =
      score (cut S n) + (count S (n+1) - count S n) / ((n:ℝ)+1) := by
  by_cases hn : (n:ℤ)+1 ∈ S
  · have he : cut S (n+1) = insert ((n:ℤ)+1) (cut S n) := by
      ext i
      simp only [cut,mem_filter,mem_insert]
      constructor
      · rintro ⟨hi,hl⟩
        exact or_iff_not_imp_left.mpr (fun h => ⟨hi,by omega⟩)
      · rintro (rfl | ⟨hi,hl⟩)
        · exact ⟨hn,by omega⟩
        · exact ⟨hi,by omega⟩
    have hm : (n:ℤ)+1 ∉ cut S n := by simp [cut]
    unfold score count
    rw [he,sum_insert hm, card_insert_of_notMem hm]
    push_cast
    ring
  · have he : cut S (n+1) = cut S n := by
      ext i
      simp only [cut,mem_filter]
      refine and_congr_right fun hi => ?_
      have h : i ≠ (n:ℤ)+1 := fun he => hn (he ▸ hi)
      omega
    simp [count,he]

theorem Good.envelope_step {C K T x : ℝ} (h : Good C K T) (hx : T ≤ x) :
    (envelope C K T (x+1) - envelope C K T x)/(x+1) ≤
      potential C (x+1) - potential C x := by
  have hxy : x < x+1 := by linarith
  have hpos := zero_lt_one.trans (h.large.trans_le (hx.trans hxy.le))
  have hp := h.potential_step hx hxy
  rw [add_sub_cancel_left,mul_one] at hp
  apply le_trans _ hp
  apply div_le_div_of_nonneg_right _ hpos.le
  unfold envelope
  linarith only [mul_le_mul_of_nonneg_left (h.anti x (x+1) hx hxy.le) (sub_nonneg.mpr hx)]

/-- 每增加一个整数，将已积累的分数与尚可使用的计数余量一起估计。 -/
theorem sum_by_parts {C K : ℝ} {T : ℕ} (h : Good C K T) (S : Finset ℤ)
    (hs : ∀ n ∈ S, (T:ℤ) < n)
    (hc : ∀ t : ℕ, T ≤ t → count S t ≤ envelope C K T t) (Y : ℕ) (hy : T ≤ Y) :
    score (cut S Y) + (envelope C K T Y - count S Y)/Y ≤
      potential C Y - potential C T + error K T / T := by
  induction Y,hy using Nat.le_induction with
  | base =>
    have he : cut S T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨hn,hnt⟩ := mem_filter.mp hn
      exact not_lt.mpr hnt (hs n hn)
    simp [he,score,count,envelope]
  | succ n hn ih =>
    have hl : (T:ℝ) ≤ n := Nat.cast_le.mpr hn
    have hp := zero_lt_one.trans (h.large.trans_le hl)
    have ha := div_le_div_of_nonneg_left (sub_nonneg.mpr (hc n hn)) hp
      (show (n:ℝ) ≤ n+1 by linarith)
    rw [score_step,Nat.cast_succ]
    have hb := h.envelope_step hl
    simp only [div_eq_mul_inv] at ha hb ih ⊢
    linarith only [ha,hb,ih]

theorem score_bound {C K u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hc : 0 ≤ C)
    (hk : C < K) (hk' : K < coefficient u) :
    ∀ᶠ T : ℕ in atTop, Good C K T ∧ ∀ Y : ℕ, T ≤ Y → ∀ (S : Finset ℤ),
      S ⊆ Ioc (T:ℤ) (Y:ℤ) → Sparse S →
        score S ≤ potential C Y - potential C T + (8+4*(1+K))/(log T)^2 := by
  filter_upwards [prefix_bound hu hu' hc hk hk'] with T ht
  refine ⟨ht.1,?_⟩
  intro Y hy S hs hp
  have hl := fun n hn => (mem_Ioc.mp (hs (show n ∈ S from hn))).1
  have he : cut S Y = S := filter_true_of_mem (fun n hn => (mem_Ioc.mp (hs hn)).2)
  have hb := ht.2 S hp hl
  have hh := (le_add_of_nonneg_right (div_nonneg
    (sub_nonneg.mpr (hb Y hy)) (Nat.cast_nonneg Y))).trans (sum_by_parts ht.1 S hl hb Y hy)
  have hT := zero_lt_one.trans ht.1.large
  rw [he, error, div_right_comm, mul_div_cancel_right₀ _ hT.ne'] at hh
  exact hh

def main (C T Y : ℝ) := 2*log (log Y/log T) - 2*C*(W T - W Y) - 2*(1/log T-1/log Y)

theorem potential_sub {C T Y : ℝ} (ht : 1 < T) (hy : T ≤ Y) :
    potential C Y - potential C T = main C T Y := by
  unfold potential main
  rw [log_div (log_pos (ht.trans_le hy)).ne' (log_pos ht).ne']
  ring

theorem score_217535 :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℕ, T ≤ Y → ∀ (S : Finset ℤ), S ⊆ Ioc (T:ℤ) (Y:ℤ) →
      Sparse S → score S ≤ main (43507/20000) T Y + 24 / (log T)^2 := by
  have hs := score_bound (u := 2219/1000) (C := 43507/20000) (K := 21753501/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith [fixed_margin])
  filter_upwards [hs] with T ht
  intro Y hy S hS hp
  have hh := ht.2 Y hy S hS hp
  rw [potential_sub ht.1.large (Nat.cast_le.mpr hy)] at hh
  exact hh.trans (add_le_add_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)) _)

end
end JacobsthalResearch.Distance
