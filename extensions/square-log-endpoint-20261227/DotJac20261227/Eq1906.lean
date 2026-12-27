import Mathlib

/-! Raw endpoint density proof for Jacobsthal (1906), no derivative weights or
stationary probability measure. All integrals are genuine Lebesgue lintegrals.
The positive-step index n below corresponds to a path of length n+1. -/
namespace DotJac20261227.Eq1906
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

abbrev Density := ℝ → ℝ≥0∞

def W (t : ℝ) : ℝ := (t+1)/t^2

def w (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (W t)

def evenEnvelope (t : ℝ) : ℝ≥0∞ := if 2≤t then 1 else 0

def oddEnvelope (t : ℝ) : ℝ≥0∞ :=
  if 1≤t then ENNReal.ofReal (1-1/t^2) else 0

def envelope (even : Bool) : Density := if even then evenEnvelope else oddEnvelope

lemma W_split {t : ℝ} (ht : t ≠ 0) : W t=1/t+1/t^2 := by
  unfold W
  field_simp

lemma W_nonneg {t : ℝ} (ht : 0<t) : 0≤W t := by
  unfold W
  positivity

lemma W_antitone {a b : ℝ} (ha : 0<a) (hab : a≤b) : W b≤W a := by
  have hb := ha.trans_le hab
  rw [W_split ha.ne', W_split hb.ne']
  have h1 := one_div_le_one_div_of_le ha hab
  have h2 := one_div_le_one_div_of_le (show 0<a^2 by positivity)
    (show a^2≤b^2 by nlinarith)
  linarith

lemma W_even_odd {t : ℝ} (ht : 1≤t) : W t*(t-1)=1-1/t^2 := by
  unfold W
  field_simp [show t≠0 by linarith]
  ring

lemma W_odd_even {t : ℝ} (ht : 2≤t) :
    W t*((t+1)+1/(t+1)-2)=1 := by
  unfold W
  field_simp [show t≠0 by linarith,show t+1≠0 by linarith]
  ring

lemma W_relaxed_bound : W (99/100)≤21/10 := by norm_num [W]

lemma W_relaxed_step_bound {t : ℝ} (ht : 2≤t) :
    W t * (21/10*(t+1/100)) ≤ 4 := by
  have ht0 : 0<t := by linarith
  have h1 : 1/t≤1/2 := one_div_le_one_div_of_le (by norm_num) ht
  have h2 : 1/(100*t)≤1/200 := by
    apply (div_le_div_iff₀ (by positivity : 0<100*t) (by norm_num : (0:ℝ)<200)).2
    linarith
  have he : W t*(t+1/100)=(1+1/t)*(1+1/(100*t)) := by
    unfold W
    field_simp [ht0.ne']
  have hh : (1+1/t)*(1+1/(100*t)) ≤ (3/2)*(201/200) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  calc
    W t*(21/10*(t+1/100)) = 21/10*(W t*(t+1/100)) := by ring
    _ ≤ 4 := by rw [he]; linarith

lemma evenEnvelope_le_one (t : ℝ) : evenEnvelope t≤1 := by
  unfold evenEnvelope; split <;> simp

lemma oddEnvelope_le_one (t : ℝ) : oddEnvelope t≤1 := by
  unfold oddEnvelope
  split
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
  · simp

lemma envelope_le_one (even : Bool) (t : ℝ) : envelope even t≤1 := by
  cases even <;> simp [envelope,evenEnvelope_le_one,oddEnvelope_le_one]

def evenStep (a : Density) (t : ℝ) : ℝ≥0∞ :=
  if 2≤t then w t * ∫⁻ s in Ioc 1 (t+1), a s else 0

def oddStep (a : Density) (t : ℝ) : ℝ≥0∞ :=
  if 1≤t then w t * ∫⁻ s in Ioc 2 (t+1), a s else 0

/-- Only used immediately after a relaxed even root. -/
def relaxedEvenStep (a : Density) (t : ℝ) : ℝ≥0∞ :=
  if 2≤t then w t * ∫⁻ s in Ioc (99/100 : ℝ) (t+1), a s else 0

def step (even : Bool) (a : Density) : Density :=
  if even then evenStep a else oddStep a

lemma oddArea {b : ℝ} (hb : 1≤b) :
    (∫⁻ s in Ioc (1:ℝ) b, oddEnvelope s) =
      ENNReal.ofReal (b+1/b-2) := by
  let f : ℝ → ℝ := fun s => 1-1/s^2
  have hcont : ContinuousOn f (uIcc (1:ℝ) b) := by
    rw [uIcc_of_le hb]
    intro x hx
    have hx0 : x≠0 := by linarith [hx.1]
    exact ((continuousAt_const.sub (continuousAt_const.div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hx0))).continuousWithinAt)
  have hi : IntervalIntegrable f volume 1 b := hcont.intervalIntegrable
  have hI : IntegrableOn f (Ioc (1:ℝ) b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1 hi
  have hn : 0≤ᵐ[volume.restrict (Ioc (1:ℝ) b)] f := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
    have hs0 : 0<s := by linarith [hs.1]
    dsimp [f]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : 0<s^2)).2
    nlinarith [hs.1]
  have heq : oddEnvelope =ᵐ[volume.restrict (Ioc (1:ℝ) b)]
      (fun s => ENNReal.ofReal (f s)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
    simp [oddEnvelope,hs.1.le,f]
  rw [lintegral_congr_ae heq,←ofReal_integral_eq_lintegral_ofReal hI hn,
    ←intervalIntegral.integral_of_le hb]
  have hder : ∀ s ∈ uIcc (1:ℝ) b,
      HasDerivAt (fun s:ℝ => s+1/s) (f s) s := by
    intro s hs
    rw [uIcc_of_le hb] at hs
    have hs0 : s≠0 := by linarith [hs.1]
    have h := (hasDerivAt_id s).add ((hasDerivAt_const s (1:ℝ)).div (hasDerivAt_id s) hs0)
    have hEq : (fun x : ℝ => x+1/x) = id + (fun _ : ℝ => 1) / id := by
      funext x
      rfl
    rw [hEq]
    convert h using 1
    simp [f,id_eq,sub_eq_add_neg]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi]
  norm_num

lemma evenArea {b : ℝ} (_hb : 2≤b) :
    (∫⁻ s in Ioc (2:ℝ) b, evenEnvelope s)=ENNReal.ofReal (b-2) := by
  have he : evenEnvelope =ᵐ[volume.restrict (Ioc (2:ℝ) b)] (fun _ => (1:ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
    simp [evenEnvelope,hs.1.le]
  rw [lintegral_congr_ae he,lintegral_const]
  simp [Real.volume_Ioc]

lemma evenStep_envelope (t : ℝ) : evenStep oddEnvelope t=evenEnvelope t := by
  by_cases ht : 2≤t
  · rw [evenStep,ite_eq_left ht,oddArea (by linarith : (1:ℝ)≤t+1),w,
      ←ENNReal.ofReal_mul (W_nonneg (by linarith)), W_odd_even ht]
    simp [evenEnvelope,ht]
  · simp [evenStep,evenEnvelope,ht]

lemma oddStep_envelope (t : ℝ) : oddStep evenEnvelope t=oddEnvelope t := by
  by_cases ht : 1≤t
  · rw [oddStep,ite_eq_left ht,evenArea (by linarith : (2:ℝ)≤t+1),w,
      ←ENNReal.ofReal_mul (W_nonneg (by linarith))]
    have h : t+1-2=t-1 := by ring
    rw [h,W_even_odd ht]
    simp [oddEnvelope,ht]
  · simp [oddStep,oddEnvelope,ht]

lemma measurable_evenEnvelope : Measurable evenEnvelope := by
  unfold evenEnvelope
  exact measurable_const.piecewise measurableSet_Ici measurable_const

lemma measurable_oddEnvelope : Measurable oddEnvelope := by
  unfold oddEnvelope
  exact (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal (1-1/t^2))).piecewise
    measurableSet_Ici measurable_const

lemma step_bound {q : Bool} {a : Density} {c : ℝ≥0∞}
    (ha : ∀ s, a s≤ c*envelope (!q) s) (t : ℝ) :
    step q a t≤c*envelope q t := by
  cases q
  · simp only [Bool.false_eq_true,ite_false,step,envelope,Bool.not_false,ite_true] at ha ⊢
    by_cases ht : 1≤t
    · rw [oddStep,ite_eq_left ht,←oddStep_envelope t,oddStep,ite_eq_left ht]
      calc
        _ ≤ w t * (∫⁻ s in Ioc 2 (t+1), c*evenEnvelope s) :=
          mul_le_mul_of_nonneg_left (lintegral_mono ha) (by positivity)
        _ = _ := by rw [lintegral_const_mul _ measurable_evenEnvelope]; ac_rfl
    · simp [oddStep,oddEnvelope,ht]
  · simp only [step,envelope,Bool.not_true,ite_true] at ha ⊢
    by_cases ht : 2≤t
    · rw [evenStep,ite_eq_left ht,←evenStep_envelope t,evenStep,ite_eq_left ht]
      calc
        _ ≤ w t * (∫⁻ s in Ioc 1 (t+1), c*oddEnvelope s) :=
          mul_le_mul_of_nonneg_left (lintegral_mono ha) (by positivity)
        _ = _ := by rw [lintegral_const_mul _ measurable_oddEnvelope]; ac_rfl
    · simp [evenStep,evenEnvelope,ht]

/-- True first endpoint densities: e starts yield odd, o starts yield even. -/
def first (startEven : Bool) (s t : ℝ) : ℝ≥0∞ :=
  if startEven then (if s-1≤t then w t else 0)
  else (if max 2 (s-1)≤t then w t else 0)

def phase (startEven : Bool) : ℕ → Bool
  | 0 => !startEven
  | n+1 => !(phase startEven n)

def density (startEven : Bool) (s : ℝ) : ℕ → Density
  | 0 => first startEven s
  | 1 => if startEven then relaxedEvenStep (first true s) else oddStep (first false s)
  | n+2 => step (phase startEven (n+2)) (density startEven s (n+1))

lemma first_odd_bound {s : ℝ} (hs : (199 / 100 : ℝ) ≤ s) (t : ℝ) :
    first true s t≤ENNReal.ofReal (21/10) := by
  change (if s-1≤t then w t else 0) ≤ _
  split
  · rename_i ht
    exact ENNReal.ofReal_le_ofReal ((W_antitone (by norm_num) (by linarith : (99 / 100 : ℝ) ≤ t)).trans W_relaxed_bound)
  · simp

lemma first_even_bound (s t : ℝ) : first false s t≤4*evenEnvelope t := by
  change (if max 2 (s-1)≤t then w t else 0) ≤ _
  split
  · rename_i ht
    have h2 : 2≤t := (le_max_left _ _).trans ht
    rw [evenEnvelope,ite_eq_left h2,mul_one,w]
    have h := W_antitone (by norm_num : (0:ℝ)<2) h2
    have h4 : W t≤4 := h.trans (by norm_num [W])
    simpa using ENNReal.ofReal_le_ofReal h4
  · simp
lemma relaxedEvenStep_bound {s : ℝ} (hs : (199 / 100 : ℝ) ≤ s) (t : ℝ) :
    relaxedEvenStep (first true s) t≤4*evenEnvelope t := by
  by_cases ht : 2≤t
  · rw [relaxedEvenStep,ite_eq_left ht,evenEnvelope,ite_eq_left ht,mul_one]
    calc
      _ ≤ w t * (∫⁻ _ in Ioc (99/100:ℝ) (t+1), ENNReal.ofReal (21/10)) :=
        mul_le_mul_of_nonneg_left (lintegral_mono (first_odd_bound hs)) (by positivity)
      _ = ENNReal.ofReal (W t*(21/10*(t+1/100))) := by
        rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,w,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤21/10),
          ←ENNReal.ofReal_mul (W_nonneg (by linarith))]
        congr 2
        ring
      _ ≤ 4 := by simpa using ENNReal.ofReal_le_ofReal (W_relaxed_step_bound ht)
  · simp [relaxedEvenStep,evenEnvelope,ht]

/-- Explicit equations avoid recursive simplification of either density or parity. -/
lemma density_second_eq (e : Bool) (s : ℝ) : density e s 1 =
    if e then relaxedEvenStep (first true s) else oddStep (first false s) :=
  density.eq_2 e s

lemma density_next_eq (e : Bool) (s : ℝ) (n : ℕ) :
    density e s (n+2) = step (phase e (n+2)) (density e s (n+1)) :=
  density.eq_3 e s n

lemma phase_second_eq (e : Bool) : phase e 1=e := by
  change Bool.not (Bool.not e)=e
  exact Bool.not_not _

lemma phase_next_cancel (e : Bool) (n : ℕ) : Bool.not (phase e (n+2))=phase e (n+1) := by
  change Bool.not (Bool.not (phase e (n+1)))=phase e (n+1)
  exact Bool.not_not _

lemma density_ordinary_bound (startEven : Bool) {s : ℝ}
    (hs : (199 / 100 : ℝ) ≤ s ∨ startEven=false) (n : ℕ) :
    ∀ t : ℝ, density startEven s (n+1) t≤4*envelope (phase startEven (n+1)) t := by
  induction n with
  | zero =>
    intro t
    simp only [Nat.zero_add]
    rw [density_second_eq startEven s,phase_second_eq startEven]
    cases startEven
    · have h := step_bound (q:=false) (a:=first false s) (c:=4) (first_even_bound s) t
      simpa only [step, Bool.false_eq_true, ite_false] using h
    · have h := relaxedEvenStep_bound (hs.resolve_right (by decide)) t
      simpa only [envelope, ite_true] using h
  | succ n ih =>
    intro t
    rw [show n.succ+1=n+2 by rfl, density_next_eq startEven s n]
    apply step_bound
    intro u
    rw [phase_next_cancel startEven n]
    exact ih u
lemma density_le_four (startEven : Bool) {s : ℝ}
    (hs : (199 / 100 : ℝ) ≤ s ∨ startEven=false) (n : ℕ) (t : ℝ) :
    density startEven s n t≤4 := by
  cases n
  · cases startEven
    · exact (first_even_bound s t).trans (by simpa using mul_le_mul_of_nonneg_left (evenEnvelope_le_one t) (by norm_num : (0:ℝ≥0∞)≤4))
    · exact (first_odd_bound (hs.resolve_right (by simp)) t).trans (by norm_num)
  · exact (density_ordinary_bound startEven hs _ t).trans
      (by simpa using mul_le_mul_of_nonneg_left (envelope_le_one _ t) (by norm_num : (0:ℝ≥0∞)≤4))

/-- Raw renormalized terminal marginal on ratios 0<t≤S. -/
def terminalMarginal (startEven : Bool) (s : ℝ) (n : ℕ) (S : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc 0 S, density startEven s n t

lemma terminalMarginal_le (startEven : Bool) {s : ℝ}
    (hs : (199 / 100 : ℝ) ≤ s ∨ startEven=false) (n : ℕ) {S : ℝ} (_hS : 0≤S) :
    terminalMarginal startEven s n S≤ENNReal.ofReal (4*S) := by
  unfold terminalMarginal
  calc
    _ ≤ ∫⁻ _ in Ioc (0:ℝ) S, (4:ℝ≥0∞) := lintegral_mono (density_le_four startEven hs n)
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,sub_zero]
      norm_num [ENNReal.ofReal_mul,show (0:ℝ)≤4 by norm_num]

/-- Exact step-wise Jacobian/radius cancellation for the ratio coordinate. -/
lemma raw_jacobian_eq {r t : ℝ} (_hr : 0<r) (ht : 0<t) :
    (t/(t+1))^2*W t = 1/(t+1) := by
  unfold W
  field_simp [ht.ne',show t+1≠0 by positivity]

/-- Positive-step contribution after the path-radius endpoint restriction, bounded
by dropping the remaining endpoint-radius condition and retaining the marginal. -/
def endpointBound (startEven : Bool) (s r K S : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((K/r)^2)*terminalMarginal startEven s n S

lemma endpointBound_le (startEven : Bool) {s r K S : ℝ}
    (hs : (199 / 100 : ℝ) ≤ s ∨ startEven=false) (hS : 0≤S) (n : ℕ) :
    endpointBound startEven s r K S n≤ENNReal.ofReal (4*(K/r)^2*S) := by
  unfold endpointBound
  calc
    _ ≤ ENNReal.ofReal ((K/r)^2)*ENNReal.ofReal (4*S) :=
      mul_le_mul_of_nonneg_left (terminalMarginal_le startEven hs n hS) (by positivity)
    _ = _ := by rw [←ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring

/-- Literal zero-step contribution. -/
def zeroStep (s r K S : ℝ) : ℝ≥0∞ :=
  if r≤K ∧ s≤S then 1 else 0

lemma zeroStep_le {s r K S : ℝ} (hr : 0<r) (hS : 1≤S) :
    zeroStep s r K S≤ENNReal.ofReal ((K/r)^2*S) := by
  unfold zeroStep
  split
  · rename_i h
    have hh : 1≤K/r := (le_div_iff₀ hr).2 (by simpa using h.1)
    have hh2 : 1≤(K/r)^2 := by nlinarith
    have hh3 := mul_le_mul hh2 hS (by norm_num : (0:ℝ)≤1) (sq_nonneg (K/r))
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by simpa using hh3)
  · simp

/-- Actual summed endpoint marginal majorant, including path length zero. The
separate raw path Tonelli identity identifies this majorant with the upper bound
on the original path weight; this theorem does not assert that identity alone. -/
theorem summed_endpointBound_le (startEven : Bool) {s r K S : ℝ}
    (hs : (199 / 100 : ℝ) ≤ s ∨ startEven=false) (hr : 0<r) (hS : 1≤S) (N : ℕ) :
    zeroStep s r K S + ∑ n ∈ Finset.range N, endpointBound startEven s r K S n ≤
      ENNReal.ofReal ((4*(N:ℝ)+1)*(K/r)^2*S) := by
  have hA := zeroStep_le (s:=s) (K:=K) hr hS
  have hB : (∑ n ∈ Finset.range N, endpointBound startEven s r K S n) ≤
      ∑ _n ∈ Finset.range N, ENNReal.ofReal (4*(K/r)^2*S) :=
    Finset.sum_le_sum (fun n _ => endpointBound_le startEven hs (by linarith) n)
  calc
    _ ≤ ENNReal.ofReal ((K/r)^2*S) + ∑ _n ∈ Finset.range N, ENNReal.ofReal (4*(K/r)^2*S) :=
      add_le_add hA hB
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←ENNReal.ofReal_natCast,
        ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end
end DotJac20261227.Eq1906







