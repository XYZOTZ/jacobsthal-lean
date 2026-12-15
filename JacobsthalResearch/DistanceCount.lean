import JacobsthalResearch.IntervalUpper
import JacobsthalResearch.DistanceCalculus

open Filter Real Finset JacobsthalResearch.Interval

namespace JacobsthalResearch.Distance
noncomputable section

theorem log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*(log y - log x) ≤ y-x := by
  rw [← log_div hy.ne' hx.ne']
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  simpa only [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] using h

theorem denominator_gap {K x y : ℝ} (hk : 0 ≤ K) (hx : 1 < x)
    (hl : 1 < log x) (hy : x ≤ y) :
    x*(D K y - D K x) ≤ (1+K)*(y-x) := by
  have hp := zero_lt_one.trans hx
  have hp' := hp.trans_le hy
  have h₁ := log_le_log hp hy
  have h₂ := log_le_log (log_pos hx) h₁
  have h₃ := log_gap (log_pos hx) (log_pos (hx.trans_le hy))
  have h₄ : log (log y) - log (log x) ≤ log y - log x :=
    (le_mul_of_one_le_left (sub_nonneg.mpr h₂) hl.le).trans h₃
  have h₅ := log_gap hp hp'
  have h₆ := (mul_le_mul_of_nonneg_left h₄ hp.le).trans h₅
  unfold D
  linarith only [h₅, mul_le_mul_of_nonneg_left h₆ hk]

def error (K T : ℝ) := (8+4*(1+K))*T/(log T)^2

theorem sqrt_error {K T : ℝ} (hk : 0 ≤ K) (ht : 1 < T) : √T ≤ error K T := by
  have hp := zero_lt_one.trans ht
  have hl := log_pos ht
  have hq : 1 < √T := by nlinarith [sq_sqrt hp.le, sqrt_nonneg T]
  have hs := sq_sqrt hp.le
  have ha := inv_le_log_sq hq
  rw [log_sqrt hp.le] at ha
  field_simp at ha
  unfold error
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left ha (sqrt_nonneg T), mul_nonneg hk hp.le]

theorem compare_bound {K x T : ℝ} (hk : 0 ≤ K) (ht : 1 < T)
    (hl : 1 < log √T) (hx : √T ≤ x) :
    bound K x ≤ 2*x / D K (T+x) + error K T := by
  have hp := zero_lt_one.trans ht
  have h₁ : 1 < x := by nlinarith [sq_sqrt hp.le,sqrt_nonneg T]
  have hx' := zero_lt_one.trans h₁
  have h₂ := log_le_log (sqrt_pos.mpr hp) hx
  have h₃ := hl.trans_le h₂
  have h₄ := log_le_log hp (show T ≤ T+x by linarith)
  have h₅ := log_le_log hx' (show x ≤ T+x by linarith)
  have hax : log T / 2 ≤ D K x := by
    rw [log_sqrt hp.le] at h₂
    exact h₂.trans (le_add_of_nonneg_right (mul_nonneg hk (log_pos h₃).le))
  have hay : log T ≤ D K (T+x) :=
    h₄.trans (le_add_of_nonneg_right (mul_nonneg hk (log_pos (h₃.trans_le h₅)).le))
  have hxy := denominator_gap hk h₁ h₃ (show x ≤ T+x by linarith)
  have hd := D_pos hk h₃
  have hd' := D_pos hk (h₃.trans_le h₅)
  have hl' := log_pos ht
  have hprod : (log T)^2/2 ≤ D K x * D K (T+x) := by
    rw [show (log T)^2 / 2 = log T / 2 * log T by ring]
    exact mul_le_mul hax hay hl'.le hd.le
  rw [bound, ← sub_le_iff_le_add', div_sub_div _ _ hd.ne' hd'.ne']
  unfold error
  rw [div_le_div_iff₀ (mul_pos hd hd') (sq_pos_of_pos hl')]
  have hn : 2*x*D K (T+x) - 2*x*D K x ≤ (8+4*(1+K))*T/2 := by linarith only [hxy,hp]
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (log T)),
    mul_le_mul_of_nonneg_left hprod (show 0 ≤ (8+4*(1+K))*T by positivity)]

def cut (S : Finset ℤ) (t : ℕ) := S.filter (fun n => n ≤ (t:ℤ))

def count (S : Finset ℤ) (t : ℕ) := ((cut S t).card:ℝ)

def envelope (C K T t : ℝ) := (t-T)*density C t + error K T

theorem prefix_bound {C K u : ℝ} (hu : 2 ≤ u) (hu' : u < 3) (hc : 0 ≤ C)
    (hk : C < K) (hk' : K < coefficient u) :
    ∀ᶠ T : ℕ in atTop, Good C K T ∧
      ∀ (S : Finset ℤ), Sparse S → (∀ n ∈ S, (T:ℤ) < n) →
      ∀ t : ℕ, T ≤ t → count S t ≤ envelope C K T t := by
  have hK := hc.trans hk.le
  obtain ⟨H₀,hh⟩ := eventually_atTop.mp (interval_upper hu hu' hK hk')
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := tendsto_sqrt_atTop.comp ht
  filter_upwards [ht.eventually (good_eventually hc hk),hs.eventually_ge_atTop (H₀:ℝ),
    (tendsto_log_atTop.comp hs).eventually_gt_atTop 1] with T hg h₀ hl
  refine ⟨hg,?_⟩
  intro S hp hS t ht
  let H := t-T
  have ht' : (T:ℝ) ≤ t := Nat.cast_le.mpr ht
  have he : (t:ℝ) = T + (H:ℝ) := by dsimp [H]; rw [Nat.cast_sub ht]; ring
  have hInt : InBlock (cut S t) (T+1) H := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    have hn'' := hS n hn
    unfold H
    omega
  have hsub : cut S t ⊆ S := filter_subset _ _
  rcases le_total (H:ℝ) √(T:ℝ) with h | h
  · have hn : count S t ≤ (H:ℝ) := Nat.cast_le.mpr (card_le_length hInt)
    exact ((hn.trans h).trans (sqrt_error hK hg.large)).trans
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht') (hg.nonneg t ht')))
  · have hH : H₀ ≤ H := by exact_mod_cast h₀.trans h
    have hb := hh H hH _ _ hInt (sparse_mono hsub hp)
    have hu := compare_bound hK hg.large hl h
    apply (hb.trans hu).trans
    rw [← he, envelope, show (t:ℝ)-T = H by linarith, mul_comm 2, mul_div_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hg.covers t ht') (Nat.cast_nonneg _)) _

end
end JacobsthalResearch.Distance
