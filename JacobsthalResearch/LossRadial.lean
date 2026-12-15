import JacobsthalResearch.Gate

open Real MeasureTheory Set

namespace JacobsthalResearch
noncomputable section
attribute [local instance] Classical.propDecidable

def stripValue (u t s : ℝ) : ℝ := if t - t/s ≤ u then 1 - log (t/s) else 0

def stripSection (u t : ℝ) : ℝ := ∫ s in Ico (2:ℝ) t, stripValue u t s

theorem strip_interval {t b : ℝ} (ht : 0 < t) (hb : 2 ≤ b) :
    (∫ s in Ico (2:ℝ) b, 1 - log (t/s)) = 2 * log (t/2) - b * log (t/b) := by
  have hd : ∀ s ∈ uIcc (2:ℝ) b, HasDerivAt (fun x => -(x * log (t/x))) (1 - log (t/s)) s := by
    rw [uIcc_of_le hb]
    intro s hs
    have hp : 0 < s := by linarith [hs.1]
    have hv := hasDerivAt_id' s
    apply (hv.mul (((hasDerivAt_const s t).div hv hp.ne').log (show t/s ≠ 0 by positivity))).neg.congr_deriv
    simp only [Pi.div_apply]
    field_simp
    ring
  have hi : IntervalIntegrable (fun s => 1 - log (t/s)) volume 2 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    intro s hs
    have hp : 0 < s := by linarith [hs.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

theorem strip_short {u t : ℝ} (ht : 2 < t) (hu : t ≤ u + 1) :
    stripSection u t = 2 * log (t/2) := by
  have hp : 0 < t := by linarith
  unfold stripSection
  have he : ∀ s ∈ Ico (2:ℝ) t, stripValue u t s = 1 - log (t/s) := by
    intro s hs
    have hsp : 0 < s := by linarith [hs.1]
    have h : 1 ≤ t/s := (one_le_div hsp).mpr hs.2.le
    rw [stripValue, ite_eq_left (show t - t/s ≤ u by linarith)]
  rw [setIntegral_congr_fun measurableSet_Ico he, strip_interval hp ht.le,
    div_self hp.ne', log_one, mul_zero, sub_zero]

theorem strip_long {u t : ℝ} (ht : u + 1 < t) (hu : 2 ≤ u) (h2 : t ≤ 2*u) :
    stripSection u t = 2 * log (t/2) - t/(t-u) * log (t-u) := by
  have ht0 : 0 < t := by linarith
  have hd : 0 < t-u := by linarith
  let b := t/(t-u)
  have hb : 2 ≤ b := (le_div_iff₀ hd).mpr (by linarith)
  have hbt : b < t := (div_lt_iff₀ hd).mpr (by nlinarith)
  have he : ∀ s ∈ Ico (2:ℝ) t, stripValue u t s =
      (Iic b).indicator (fun x => 1 - log (t/x)) s := by
    intro s hs
    have hsp : 0 < s := by linarith [hs.1]
    have hiff : t - t/s ≤ u ↔ s ≤ b := by
      unfold b
      rw [sub_le_comm, le_div_iff₀ hsp, le_div_iff₀ hd, mul_comm]
    simp only [stripValue, indicator_apply, mem_Iic, hiff]
  have hi : Ico (2:ℝ) t ∩ Iic b = Icc 2 b := by
    ext s
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, h.2.trans_lt hbt⟩, h.2⟩⟩
  unfold stripSection
  rw [setIntegral_congr_fun measurableSet_Ico he, setIntegral_indicator measurableSet_Iic, hi,
    integral_Icc_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc, strip_interval ht0 hb]
  have hdiv : t / b = t-u := by unfold b; field_simp
  rw [hdiv]

theorem strip_empty {u t : ℝ} (hu : 2*u < t) :
    stripSection u t = 0 := by
  unfold stripSection
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  have hsp : 0 < s := by linarith [hs.1]
  have hx : t/s ≤ t/2 := by
    have ht : 0 < t := hsp.trans hs.2
    gcongr
    exact hs.1
  rw [stripValue, ite_eq_right (show ¬ t - t/s ≤ u by linarith)]

def radialA (r : ℝ) := 2 * r * log (r/4)
def radialB (u r : ℝ) := r * ((r/2) / (r/2-u)) * log (r/2-u)

theorem strip_radial {u : ℝ} (hu : 2 ≤ u) (r : ℝ) :
    r * stripSection u (r/2) = (Ioc 4 (4*u)).indicator radialA r -
      (Ioc (2*(u+1)) (4*u)).indicator (radialB u) r := by
  by_cases h4 : 4 < r
  · by_cases h2 : r ≤ 4*u
    · rw [indicator_of_mem (show r ∈ Ioc 4 (4*u) from ⟨h4,h2⟩)]
      rcases le_or_gt r (2*(u+1)) with h|h
      · rw [indicator_of_notMem (show r ∉ Ioc (2*(u+1)) (4*u) from fun h' => not_lt_of_ge h h'.1),
          strip_short (by linarith) (by linarith), radialA, show r/2/2 = r/4 by ring]
        ring
      · rw [indicator_of_mem (show r ∈ Ioc (2*(u+1)) (4*u) from ⟨h,h2⟩),
          strip_long (by linarith) hu (by linarith), radialA, radialB, show r/2/2 = r/4 by ring]
        ring
    · rw [indicator_of_notMem (show r ∉ Ioc 4 (4*u) from fun h => h2 h.2),
        indicator_of_notMem (show r ∉ Ioc (2*(u+1)) (4*u) from fun h => h2 h.2),
        strip_empty (by linarith), mul_zero, sub_zero]
  · have h : r ≤ 2*(u+1) := by linarith
    rw [indicator_of_notMem (show r ∉ Ioc 4 (4*u) from fun h => h4 h.1),
      indicator_of_notMem (show r ∉ Ioc (2*(u+1)) (4*u) from fun h' => not_lt_of_ge h h'.1),
      stripSection, Ico_eq_empty_of_le (by linarith : r/2 ≤ 2)]
    simp

def antiderivativeA (r : ℝ) := r^2 * (log (r/4) - 1/2)
def antiderivativeB (u r : ℝ) :=
  let x := r/2-u
  4 * (x^2/2 * log x - x^2/4 + 2*u*(x*log x-x) + u^2/2 * log x ^ 2)

theorem derivA {r : ℝ} (hr : 0 < r) :
    HasDerivAt antiderivativeA (radialA r) r := by
  have hd := hasDerivAt_id' r
  apply ((hd.pow 2).mul (((hd.div_const 4).log
    (show r/4 ≠ 0 by positivity)).sub_const (1/2))).congr_deriv
  dsimp only [Pi.pow_apply, Pi.div_apply, radialA]
  field_simp
  ring

set_option maxHeartbeats 600000 in
theorem derivB {r u : ℝ} (hr : 0 < r/2-u) :
    HasDerivAt (antiderivativeB u) (radialB u r) r := by
  have hd : HasDerivAt (fun t : ℝ => t/2-u) (1/2) r :=
    ((hasDerivAt_id' r).div_const 2).sub_const u
  have hl := hd.log hr.ne'
  have h₁ := (((hd.pow 2).div_const 2).mul hl).sub ((hd.pow 2).div_const 4)
  have h₂ := ((hd.mul hl).sub hd).const_mul (2*u)
  have h₃ := (hl.pow 2).const_mul (u^2/2)
  apply (((h₁.add h₂).add h₃).const_mul 4).congr_deriv
  dsimp only [Pi.pow_apply, Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, radialB]
  generalize hx : r/2-u = x at hr ⊢
  rw [show r = 2*(x+u) by linarith]
  field_simp
  ring

theorem radial_integrable {u : ℝ} (hu : 2 ≤ u) :
    IntervalIntegrable radialA volume 4 (4*u) ∧ IntervalIntegrable (radialB u) volume (2*(u+1)) (4*u) := by
  constructor
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : 4 ≤ 4*u)]
    intro r hr
    have hp : 0 < r := by linarith [hr.1]
    apply ContinuousAt.continuousWithinAt
    unfold radialA
    fun_prop (disch := positivity)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : 2*(u+1) ≤ 4*u)]
    intro r hr
    have hp : r/2-u ≠ 0 := by linarith [hr.1]
    apply ContinuousAt.continuousWithinAt
    unfold radialB
    fun_prop (disch := assumption)

theorem strip_integral {u : ℝ} (hu : 2 ≤ u) :
    (∫ r in Ioi 4, r * stripSection u (r/2)) = 4 * boundaryLoss u := by
  have h₁ : 4 ≤ 4*u := by linarith
  have h₂ : 2*(u+1) ≤ 4*u := by linarith
  have h₃ : 4 ≤ 2*(u+1) := by linarith
  obtain ⟨hiA,hiB⟩ := radial_integrable hu
  have hdA : ∀ r ∈ uIcc 4 (4*u), HasDerivAt antiderivativeA (radialA r) r := by
    rw [uIcc_of_le h₁]
    exact fun r hr => derivA (by linarith [hr.1])
  have hdB : ∀ r ∈ uIcc (2*(u+1)) (4*u), HasDerivAt (antiderivativeB u) (radialB u r) r := by
    rw [uIcc_of_le h₂]
    exact fun r hr => derivB (by linarith [hr.1])
  have ha := (integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h₁).mp hiA)
  have hb := (integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h₂).mp hiB)
  simp_rw [strip_radial hu]
  rw [integral_sub ha.integrableOn hb.integrableOn,
    setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
    inter_eq_self_of_subset_right (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h₃)),
    ← intervalIntegral.integral_of_le h₁, ← intervalIntegral.integral_of_le h₂,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdA hiA,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdB hiB]
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  rw [show boundaryLoss u = 8/3-u*boundaryI u by linarith [boundaryLoss_eq hu1]]
  unfold antiderivativeA antiderivativeB boundaryI
  dsimp only
  rw [show 4*u/4 = u by ring, show (4:ℝ)/4 = 1 by norm_num,
    show 4*u/2-u = u by ring, show 2*(u+1)/2-u = 1 by ring, log_one]
  field_simp
  ring

end
end JacobsthalResearch
