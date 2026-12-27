import DotJac20261227.Eq1906Prefix
import OAI.NumberTheory.Jacobsthal.Probability.TransitionKernels

namespace DotJac20261227.Eq1906PinnedWeights
open Set MeasureTheory
open DotJac20261227.Eq1906Prefix
open OAI.Erdos970.NumberTheoryLean.DerivativeWeights
open OAI.Erdos970.NumberTheoryLean.TransitionKernels
open scoped ENNReal
noncomputable section

/-- Actual derivative weights, positively extended only on inadmissible even states. -/
def phi : Weights := fun e s => if e then (if 1 < s then phiEven s else 1) else phiOdd s

lemma phi_even {s : ℝ} (hs : 1 < s) : phi true s = phiEven s := by simp [phi,hs]
lemma phi_odd (s : ℝ) : phi false s = phiOdd s := by simp [phi]

lemma phi_pos (e : Bool) (s : ℝ) : 0 < phi e s := by
  cases e
  · rw [phi_odd]
    exact phiOdd_pos s
  · by_cases hs : 1 < s
    · rw [phi_even hs]
      exact phiEven_pos hs
    · simp [phi,hs]

def upperWeight : ℝ := max (phiEven (199/100)) (phiOdd (99/100))
def lowerWeight (T : ℝ) : ℝ :=
  min (phiEven (max T (199/100))) (phiOdd T)

lemma lowerWeight_pos (T : ℝ) : 0 < lowerWeight T := by
  unfold lowerWeight
  exact lt_min (phiEven_pos (by linarith [le_max_right T (199/100 : ℝ)])) (phiOdd_pos T)

lemma phi_upper (e : Bool) (s : ℝ)
    (hs : if e then (199/100 : ℝ) ≤ s else (99/100 : ℝ) ≤ s) :
    phi e s ≤ upperWeight := by
  cases e
  · rw [phi_odd]
    exact (phiOdd_antitone (by simpa using hs)).trans (le_max_right _ _)
  · have h : (199/100 : ℝ) ≤ s := by simpa using hs
    rw [phi_even (by linarith)]
    exact (phiEven_strictAntiOn.antitoneOn (by norm_num) (by change 1 < s; linarith) h).trans
      (le_max_left _ _)

lemma phi_lower (T : ℝ) (e : Bool) (s : ℝ) (_hs0 : 0 < s) (hsT : s ≤ T)
    (hs : (199/100 : ℝ) ≤ s ∨ e = false) :
    lowerWeight T ≤ phi e s := by
  cases e
  · rw [phi_odd]
    exact (min_le_right _ _).trans (phiOdd_antitone hsT)
  · have hs' : (199/100 : ℝ) ≤ s := hs.resolve_right (by decide)
    rw [phi_even (by linarith)]
    exact (min_le_left _ _).trans
      (phiEven_strictAntiOn.antitoneOn (by change 1 < s; linarith)
        (by change 1 < max T (199/100 : ℝ); linarith [le_max_right T (199/100 : ℝ)])
        (hsT.trans (le_max_left _ _)))

/-- The nested probability law uses exactly the pinned transitions on both admissible parities. -/
theorem probKernel_even (s : EvenState) (t : ℝ) :
    probKernel phi false s.1 t = ENNReal.ofReal (evenDensity s t) := by
  have hs : 1 < s.1 := by linarith [s.2]
  unfold probKernel DotJac20261227.Eq1906Path.kernel
  change ENNReal.ofReal (phi false t / phi true s.1) *
    (if s.1-1 ≤ t then DotJac20261227.Eq1906.w t else 0) = _
  rw [phi_odd,phi_even hs]
  unfold evenDensity tailDensity
  by_cases ht : s.1-1 ≤ t
  · rw [ite_eq_left ht,indicator_of_mem (show t ∈ Ici (s.1-1) from ht)]
    unfold DotJac20261227.Eq1906.w
    rw [←ENNReal.ofReal_mul (div_nonneg (phiOdd_pos t).le (phiEven_pos hs).le)]
    congr 1
    change phiOdd t / phiEven s.1 * W t = W t * phiOdd t / phiEven s.1
    ring
  · rw [ite_eq_right ht,indicator_of_notMem (show t ∉ Ici (s.1-1) from ht)]
    simp

theorem probKernel_odd (s : OddState) (t : ℝ) :
    probKernel phi true s.1 t = ENNReal.ofReal (oddDensity s t) := by
  unfold probKernel DotJac20261227.Eq1906Path.kernel
  change ENNReal.ofReal (phi true t / phi false s.1) *
    (if max 2 (s.1-1) ≤ t then DotJac20261227.Eq1906.w t else 0) = _
  rw [phi_odd]
  unfold oddDensity tailDensity
  by_cases ht : max 2 (s.1-1) ≤ t
  · have ht1 : 1 < t := by linarith [le_max_left (2:ℝ) (s.1-1)]
    rw [phi_even ht1,ite_eq_left ht,indicator_of_mem (show t ∈ Ici (max 2 (s.1-1)) from ht)]
    unfold DotJac20261227.Eq1906.w
    rw [←ENNReal.ofReal_mul (div_nonneg (phiEven_pos ht1).le (phiOdd_pos s.1).le)]
    congr 1
    change phiEven t / phiOdd s.1 * W t = W t * phiEven t / phiOdd s.1
    ring
  · rw [ite_eq_right ht,indicator_of_notMem (show t ∉ Ici (max 2 (s.1-1)) from ht)]
    simp

theorem probKernel_even_mass (s : EvenState) : ∫⁻ t, probKernel phi false s.1 t = 1 := by
  simp only [probKernel_even]
  rw [←ofReal_integral_eq_lintegral_ofReal (evenDensity_integrable s)
    (Filter.Eventually.of_forall (evenDensity_nonneg s)),evenDensity_integral,ENNReal.ofReal_one]

theorem probKernel_odd_mass (s : OddState) : ∫⁻ t, probKernel phi true s.1 t = 1 := by
  simp only [probKernel_odd]
  rw [←ofReal_integral_eq_lintegral_ofReal (oddDensity_integrable s)
    (Filter.Eventually.of_forall (oddDensity_nonneg s)),oddDensity_integral,ENNReal.ofReal_one]

/-- Actual §171.3 prefix estimate, no external derivative-weight premises. -/
theorem pinned_prefix_eq1906 {T r0 s0 K S : ℝ} (hr0 : 0 < r0) (hS : 1 ≤ S)
    (E : Event) (j N : ℕ) (startEven : Bool)
    (hs : if startEven then (199/100 : ℝ) ≤ s0 else (99/100 : ℝ) ≤ s0) :
    prefixExtended E T j N startEven r0 s0 K S ≤
      ENNReal.ofReal ((upperWeight/lowerWeight T)*((4*(N:ℝ)+1)*(K/r0)^2*S)) *
        prefixProb phi E T j startEven r0 s0 :=
  prefix_eq1906 phi phi_pos (lowerWeight_pos T) hr0 hS (phi_lower T) E j N startEven
    (phi_upper startEven s0 hs)

end
end DotJac20261227.Eq1906PinnedWeights