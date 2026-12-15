import JacobsthalResearch.Monotonicity
import JacobsthalResearch.FineCertificates

open Real Set

namespace JacobsthalResearch.Precision
noncomputable section

def slope (u : ℝ) := (meanCost + 2 - 3*u + u*(log u-1)^2)/meanCost

def adjusted (u : ℝ) := coefficient u + u^2/4

def adjustedSlope (u : ℝ) := slope u + u/2

theorem adjusted_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt adjusted (adjustedSlope u) u := by
  convert (coefficient_deriv hu).add (((hasDerivAt_id' u).pow 2).div_const 4) using 1
  · rfl
  dsimp [adjustedSlope,slope]
  ring

theorem adjustedSlope_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt adjustedSlope (((log u)^2-4)/meanCost + 1/2) u := by
  have hi := hasDerivAt_id' u
  have hl := hi.log hu.ne'
  have h := (((hasDerivAt_const u (meanCost+2)).sub (hi.const_mul 3)).add
    (hi.mul ((hl.sub_const 1).pow 2))).div_const meanCost
  convert h.add (hi.div_const 2) using 1
  · rfl
  dsimp
  have hm := meanCost_pos
  field_simp
  ring

theorem anti_slope : AntitoneOn adjustedSlope (Icc 2 3) := by
  have hp : ∀ u ∈ Icc (2:ℝ) 3, 0 < u := fun u h => by linarith [h.1]
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun u h => (adjustedSlope_deriv (hp u h)).continuousAt.continuousWithinAt
  · exact fun u h =>
      (adjustedSlope_deriv (hp u (interior_subset h))).differentiableAt.differentiableWithinAt
  intro u hu
  have h := interior_subset hu
  have hl : 0 ≤ log u := log_nonneg (by linarith [h.1])
  have hh : log u < 6/5 := (log_le_log (hp u h) h.2).trans_lt (show log 3 < 6/5 by linarith [log_three_lt_d9])
  rw [(adjustedSlope_deriv (hp u h)).deriv,← le_sub_iff_add_le,div_le_iff₀ meanCost_pos]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hh.le) (show 0 ≤ 6/5 + log u by linarith),cost.2]

theorem slope_interval {x y : ℝ} (hx : x ∈ Icc (2:ℝ) 3) (hy : y ∈ Icc (2:ℝ) 3)
    (hxy : x < y) :
    adjustedSlope y * (y-x) ≤ adjusted y - adjusted x ∧
      adjusted y - adjusted x ≤ adjustedSlope x * (y-x) := by
  have h1 : 0 < x := by linarith [hx.1]
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := exists_hasDerivAt_eq_slope adjusted adjustedSlope hxy
    (fun t hh => (adjusted_deriv (h1.trans_le hh.1)).continuousAt.continuousWithinAt)
    (fun t hh => adjusted_deriv (h1.trans hh.1))
  have h : t ∈ Icc (2:ℝ) 3 := ⟨hx.1.trans ht.le,ht'.le.trans hy.2⟩
  rw [← le_div_iff₀ (sub_pos.mpr hxy), ← div_le_iff₀ (sub_pos.mpr hxy),← he]
  exact ⟨anti_slope h hy ht'.le,anti_slope hx h ht.le⟩

/-- 一条在整个 [2,3] 上有效的二次上界。 -/
theorem quadratic_envelope {x y : ℝ} (hx : x ∈ Icc (2:ℝ) 3) (hy : y ∈ Icc (2:ℝ) 3) :
    coefficient y ≤ coefficient x + slope x * (y-x) - (y-x)^2/4 := by
  have h : adjusted y - adjusted x ≤ adjustedSlope x * (y-x) := by
    rcases lt_trichotomy x y with h | rfl | h
    · exact (slope_interval hx hy h).2
    · simp
    · linarith only [(slope_interval hy hx h).1]
  unfold adjusted adjustedSlope at h
  linarith only [h]

theorem slope_near_peak :
    0 < slope 2.21869624 ∧ slope 2.21869624 < 0.00000000045 := by
  obtain ⟨hl,hu⟩ := log_near_peak
  unfold slope
  rw [lt_div_iff₀ meanCost_pos,div_lt_iff₀ meanCost_pos]
  constructor
  · nlinarith only [cost.1,hu,sq_nonneg (log 2.21869624 - 0.79691974408888617)]
  · nlinarith only [cost.2,hl,mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]

/-- 定位最优固定分界，并证明其唯一性和所能给出的系数范围。 -/
theorem maximizer :
    ∃ v : ℝ, 2.21869624 < v ∧ v < 2.218696241 ∧ slope v = 0 ∧
      (∀ u : ℝ, 2 ≤ u → u ≤ 3 → u ≠ v → coefficient u < coefficient v) ∧
      2.17535032556622 < coefficient v ∧ coefficient v < 2.17535032556623 := by
  have ha : (2.21869624:ℝ) ∈ Icc (2:ℝ) 3 := by norm_num
  have hb : (2.218696241:ℝ) ∈ Icc (2:ℝ) 3 := by norm_num
  have hd := anti_slope ha hb (by norm_num)
  unfold adjustedSlope at hd
  obtain ⟨hl,hu⟩ := slope_near_peak
  have ht : slope 2.218696241 < 0 := by linarith only [hd,hu]
  have hc : ContinuousOn slope (Icc 2.21869624 2.218696241) := by
    intro x hx
    have hp : 0 < x := by linarith [hx.1]
    unfold slope
    exact (by fun_prop : ContinuousAt (fun u =>
      (meanCost+2-3*u+u*(log u-1)^2)/meanCost) x).continuousWithinAt
  obtain ⟨v,⟨hv,hv'⟩,he⟩ := intermediate_value_Ioo' (by norm_num) hc
    (show (0:ℝ) ∈ Ioo (slope 2.218696241) (slope 2.21869624) from ⟨ht,hl⟩)
  have hmem : v ∈ Icc (2:ℝ) 3 := ⟨ha.1.trans hv.le,hv'.le.trans hb.2⟩
  have hmax (u : ℝ) (h₁ : 2 ≤ u) (h₂ : u ≤ 3) (hne : u ≠ v) :
      coefficient u < coefficient v := by
    have h := quadratic_envelope hmem (show u ∈ Icc (2:ℝ) 3 from ⟨h₁,h₂⟩)
    rw [he,zero_mul] at h
    linarith only [h,sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  refine ⟨v,hv,hv',he,hmax,K_near_peak.1.trans (hmax _ ha.1 ha.2 hv.ne),?_⟩
  have hi := quadratic_envelope ha hmem
  linarith only [hi,K_near_peak.2, mul_lt_mul_of_pos_right hu (sub_pos.mpr hv),hv',sq_nonneg (v-2.21869624)]

theorem optimal_ceiling {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) :
    coefficient u < 2.17535032556623 := by
  obtain ⟨v,_,_,_,h,_,hh⟩ := maximizer
  rcases eq_or_ne u v with rfl | hn
  · exact hh
  · exact (h u hu hu' hn).trans hh

end
end JacobsthalResearch.Precision
