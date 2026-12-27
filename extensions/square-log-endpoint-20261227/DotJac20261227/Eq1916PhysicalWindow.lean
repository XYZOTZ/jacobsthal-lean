import OAI.NumberTheory.Jacobsthal.Probability.GenuineMarkedVisit
import OAI.NumberTheory.Jacobsthal.Probability.RawMarkedVisitGeometry

/-! Logarithmic radius, rather than a deterministic count of steps, provides
a separating clock for the interior marked window of §172.4. -/
namespace DotJac20261227.Eq1916PhysicalWindow
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open OAI.Erdos970
open NumberTheoryLean.FinitePathMeasures NumberTheoryLean.TransitionKernels
open NumberTheoryLean.FinitePathGeometry
open Erdos970Dependency.MarkedVisits
noncomputable section

/-- Uniform polynomial saving on the *genuine* path measure. Starting at a
bounded even state, place both boundaries strictly inside the polynomial
scales and start at a radius above the upper boundary by a fixed exponent.
A hit records an actual even draw, not a Bernoulli proxy. -/
theorem compact_even_genuine_power (S a b c : ℝ) (hab : a < b) (hbc : b < c) :
    ∃ κ M : ℝ, 0 < κ ∧ 0 < M ∧ ∀ w : ℝ, 1 ≤ w →
      Real.log 10 ≤ (b-a)*Real.log w →
      ∀ r : ℝ, w^c ≤ r →
      ∀ (j : ℕ) (h : RawHistory j) (s : EvenState),
        rawLast j h = (Sum.inl s,0) → s.1 ≤ S →
        1 - rawEvenMarkedHitKernel j (Real.log (r/w^b)) (Real.log (w^b/(10*w^a))) h
          (genuineMarkedVisitEvent j (Real.log (r/w^b)) (Real.log (w^b/(10*w^a)))) ≤
          ENNReal.ofReal (M*w^(-κ)) := by
  obtain ⟨η,C,η₀,B,hη,hC,hη₀,hB,hu⟩ := genuineMarkedVisit_exponential S
  let κ := min (η*(b-a)) (η₀*(c-b))
  have hk : 0<κ := lt_min (mul_pos hη (sub_pos.mpr hab)) (mul_pos hη₀ (sub_pos.mpr hbc))
  refine ⟨κ,C*Real.exp (η*Real.log 10)+B,hk,by positivity,?_⟩
  intro w hw hwidth r hr j h s hs hS
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hL : 0 ≤ Real.log w := Real.log_nonneg hw
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hw0 _) hr
  have hlogr := Real.log_le_log (Real.rpow_pos_of_pos hw0 _) hr
  rw [Real.log_rpow hw0] at hlogr
  have h1 : Real.log (r/w^b)=Real.log r-b*Real.log w := by
    rw [Real.log_div hr0.ne' (Real.rpow_pos_of_pos hw0 _).ne', Real.log_rpow hw0]
  have h2 : Real.log (w^b/(10*w^a)) = (b-a)*Real.log w-Real.log 10 := by
    rw [Real.log_div (Real.rpow_pos_of_pos hw0 _).ne' (by positivity),
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hw0 _).ne',
      Real.log_rpow hw0, Real.log_rpow hw0]
    ring
  have hH : 0 ≤ Real.log (w^b/(10*w^a)) := by rw [h2]; linarith
  refine (hu j h s hs hS _ _ hH).trans (ENNReal.ofReal_le_ofReal ?_)
  have hA := mul_le_mul_of_nonneg_right (min_le_left (η*(b-a)) (η₀*(c-b))) hL
  have hB' := mul_le_mul_of_nonneg_right (min_le_right (η*(b-a)) (η₀*(c-b))) hL
  change κ*Real.log w ≤ _ at hA hB'
  have u : Real.exp (-η*Real.log (w^b/(10*w^a))) ≤ Real.exp (η*Real.log 10)*w^(-κ) := by
    rw [h2, Real.rpow_def_of_pos hw0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hA]
  have v : Real.exp (-η₀*Real.log (r/w^b)) ≤ w^(-κ) := by
    rw [h1, Real.rpow_def_of_pos hw0]
    apply Real.exp_le_exp.mpr
    nlinarith only [hB', mul_le_mul_of_nonneg_left hlogr hη₀.le]
  nlinarith only [mul_le_mul_of_nonneg_left u hC.le,mul_le_mul_of_nonneg_left v hB]

/-- On this same successful path law, the original next exponent and ratio
meet (1915) with room on both sides (no proxy for the physical record). -/
theorem genuine_draw_slack {w r a b : ℝ} (hw : 0<w) (hr : 0<r)
    (j : ℕ) (h : RawHistory j) :
    ∀ᵐ z ∂rawEvenMarkedHitKernel j (Real.log (r/w^b)) (Real.log (w^b/(10*w^a))) h,
      ∃ t : EvenState,
        recordFirst (rawEvenHitRecord j z) =
          (Sum.inl t,(rawEvenHitRecord j z).1+cost t.1) ∧
        2*w^a ≤ nextExponent (gapAt r (rawEvenHitRecord j z).1) t.1 ∧
        nextExponent (gapAt r (rawEvenHitRecord j z).1) t.1 ≤ w^b/2 ∧
        gapAt r (recordFirst (rawEvenHitRecord j z)).2 /
          nextExponent (gapAt r (rawEvenHitRecord j z).1) t.1 = t.1 ∧
        209/100 ≤ t.1 ∧ t.1 ≤ 213/100 := by
  filter_upwards [rawEvenHit_ae_geometric hr (Real.rpow_pos_of_pos hw a)
    (Real.rpow_pos_of_pos hw b) j h] with z hz
  obtain ⟨t,ht0,ht1,hF,_,_,_,_,hx,hx',_,he⟩ := hz
  exact ⟨t,hF,hx,hx',he,ht0,ht1⟩

end
end DotJac20261227.Eq1916PhysicalWindow

