import DotJac20261227.Eq1906

namespace DotJac20261227.Eq1906Path
open Set MeasureTheory DotJac20261227.Eq1906
open scoped ENNReal BigOperators
noncomputable section

/-- `q` is the new type: true means even. This is the exact ratio cutoff. -/
def cutoff (q : Bool) (s : ℝ) : ℝ := if q then max 2 (s-1) else s-1

def kernel (q : Bool) (s t : ℝ) : ℝ≥0∞ := if cutoff q s≤t then w t else 0

lemma measurable_cutoff (q : Bool) : Measurable (cutoff q) := by
  cases q
  · change Measurable (fun s : ℝ => s-1)
    fun_prop
  · change Measurable (fun s : ℝ => max 2 (s-1))
    fun_prop

lemma measurable_kernel (q : Bool) : Measurable (Function.uncurry (kernel q)) := by
  unfold kernel Function.uncurry
  exact (by unfold w W; fun_prop : Measurable (fun p : ℝ×ℝ => w p.2)).piecewise
    (measurableSet_le ((measurable_cutoff q).comp measurable_fst) measurable_snd) measurable_const

lemma kernel_measurable_right (q : Bool) (s : ℝ) : Measurable (kernel q s) := by
  exact (measurable_kernel q).comp (measurable_const.prodMk measurable_id)

lemma kernel_measurable_left (q : Bool) (t : ℝ) : Measurable (fun s => kernel q s t) := by
  exact (measurable_kernel q).comp (measurable_id.prodMk measurable_const)

/-- True terminal payoff of a nested ratio path, with the current radius carried
as a state coordinate. It uses all transitions, no future endpoint conditioning. -/
def pathIntegral : ℕ → Bool → ℝ → ℝ → (ℝ → ℝ → ℝ≥0∞) → ℝ≥0∞
  | 0, _, r, s, F => F r s
  | n+1, even, r, s, F => ∫⁻ t, kernel (!even) s t *
      pathIntegral n (!even) (r*t/(t+1)) t F

/-- Ratio-only payoff version, also genuinely a nested nonnegative integral. -/
def ratioIntegral : ℕ → Bool → ℝ → Density → ℝ≥0∞
  | 0, _, s, F => F s
  | n+1, even, s, F => ∫⁻ t, kernel (!even) s t * ratioIntegral n (!even) t F

lemma pathIntegral_mono (n : ℕ) (even : Bool) (r s : ℝ)
    {F H : ℝ → ℝ → ℝ≥0∞} (h : ∀ r s, F r s≤H r s) :
    pathIntegral n even r s F≤pathIntegral n even r s H := by
  induction n generalizing even r s with
  | zero => exact h r s
  | succ n ih =>
    unfold pathIntegral
    exact lintegral_mono (fun t => mul_le_mul_of_nonneg_left (ih (!even) _ t) (by positivity))

lemma pathIntegral_ratio (n : ℕ) (even : Bool) (r s : ℝ) (F : Density) :
    pathIntegral n even r s (fun _ t => F t)=ratioIntegral n even s F := by
  induction n generalizing even r s with
  | zero => rfl
  | succ n ih => simp only [pathIntegral,ratioIntegral,ih]

lemma ratioIntegral_measurable (n : ℕ) (even : Bool) {F : Density}
    (hF : Measurable F) : Measurable (fun s => ratioIntegral n even s F) := by
  induction n generalizing even with
  | zero => exact hF
  | succ n ih =>
    simp only [ratioIntegral]
    apply Measurable.lintegral_prod_right
    exact (measurable_kernel (!even)).mul ((ih (!even)).comp measurable_snd)

/-- Genuine forward marginal on the ratio coordinate. -/
def forward (q : Bool) (a : Density) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, a s * kernel q s t

lemma forward_measurable (q : Bool) {a : Density} (ha : Measurable a) :
    Measurable (forward q a) := by
  unfold forward
  apply Measurable.lintegral_prod_left
  exact (ha.comp measurable_fst).mul (measurable_kernel q)

lemma first_measurable (startEven : Bool) (s : ℝ) : Measurable (first startEven s) := by
  have he : first startEven s = kernel (!startEven) s := by
    cases startEven <;> rfl
  rw [he]
  exact kernel_measurable_right _ _

/-- Tonelli: reversing one nonnegative next-step integration gives exactly
its forward marginal, no finite-mass assumption. -/
lemma forward_duality (q : Bool) {a F : Density} (ha : Measurable a)
    (hF : Measurable F) :
    (∫⁻ s, a s * (∫⁻ t, kernel q s t * F t)) =
      ∫⁻ t, forward q a t * F t := by
  calc
    _ = ∫⁻ s, ∫⁻ t, a s * kernel q s t * F t := by
      apply lintegral_congr
      intro s
      have hm : Measurable (fun t : ℝ => kernel q s t*F t) := (kernel_measurable_right q s).mul hF
      rw [←lintegral_const_mul (a s) hm]
      apply lintegral_congr
      intro t
      ac_rfl
    _ = ∫⁻ t, ∫⁻ s, a s * kernel q s t * F t := by
      apply lintegral_lintegral_swap
      exact (((ha.comp measurable_fst).mul (measurable_kernel q)).mul
        (hF.comp measurable_snd)).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro t
      have hm : Measurable (fun s : ℝ => a s*kernel q s t) := ha.mul (kernel_measurable_left q t)
      rw [lintegral_mul_const (F t) hm]
      rfl

lemma ae_ne_real (l : ℝ) : ∀ᵐ s : ℝ ∂volume, s≠l := by
  rw [ae_iff]
  simp

/-- A density supported at or above l, and one step in which the constant
minimum cutoff (if any) is satisfied. Integrating over the previous ratio
leads to precisely the one-dimensional endpoint recurrence. -/
lemma forward_interval (q : Bool) {a : Density} (ha : Measurable a) (l t : ℝ)
    (hsupp : ∀ s<l, a s=0) (ht : q=false ∨ 2≤t) :
    forward q a t = w t * ∫⁻ s in Ioc l (t+1), a s := by
  unfold forward
  have hcut : ∀ s : ℝ, cutoff q s≤t ↔ s≤t+1 := by
    intro s
    cases q
    · simp [cutoff]
    · have h2 := ht.resolve_left (by simp)
      simp [cutoff,h2]
  calc
    _ = ∫⁻ s, (Ioc l (t+1)).indicator (fun s => w t*a s) s := by
      apply lintegral_congr_ae
      filter_upwards [ae_ne_real l] with s hs
      by_cases hsl : l<s
      · by_cases hst : s≤t+1
        · simp [kernel,hcut s,hst,Set.indicator_of_mem,Set.mem_Ioc.mpr ⟨hsl,hst⟩,mul_comm]
        · simp [kernel,hcut s,hst]
      · have hlt : s<l := lt_of_le_of_ne (le_of_not_gt hsl) hs
        simp [hsupp s hlt,Set.indicator_of_notMem (show s∉Ioc l (t+1) from fun h => hsl h.1)]
    _ = _ := by rw [lintegral_indicator measurableSet_Ioc,lintegral_const_mul _ ha]

lemma forward_even_lt_two {a : Density} {t : ℝ} (ht : t<2) : forward true a t=0 := by
  unfold forward
  calc
    _ = ∫⁻ _ : ℝ, 0 := by
      apply lintegral_congr
      intro s
      simp [kernel,cutoff,not_le.mpr ht]
    _ = 0 := lintegral_zero

lemma forward_odd_lt_one {a : Density} {t : ℝ}
    (hsupp : ∀ s<2, a s=0) (ht : t<1) : forward false a t=0 := by
  unfold forward
  calc
    _ = ∫⁻ _ : ℝ, 0 := by
      apply lintegral_congr
      intro s
      by_cases hs : s<2
      · simp [hsupp s hs]
      · have hh : ¬s-1≤t := by linarith
        simp [kernel,cutoff,hh]
    _ = 0 := lintegral_zero

lemma forward_even_eq {a : Density} (ha : Measurable a) (hsupp : ∀ s<1, a s=0) :
    forward true a=evenStep a := by
  funext t
  by_cases ht : 2≤t
  · rw [forward_interval true ha 1 t hsupp (Or.inr ht),evenStep,ite_eq_left ht]
  · rw [forward_even_lt_two (lt_of_not_ge ht),evenStep,ite_eq_right ht]

lemma forward_odd_eq {a : Density} (ha : Measurable a) (hsupp : ∀ s<2, a s=0) :
    forward false a=oddStep a := by
  funext t
  by_cases ht : 1≤t
  · rw [forward_interval false ha 2 t hsupp (Or.inl rfl),oddStep,ite_eq_left ht]
  · rw [forward_odd_lt_one hsupp (lt_of_not_ge ht),oddStep,ite_eq_right ht]

lemma forward_even_relaxed_eq {a : Density} (ha : Measurable a)
    (hsupp : ∀ s<(99/100:ℝ), a s=0) : forward true a=relaxedEvenStep a := by
  funext t
  by_cases ht : 2≤t
  · rw [forward_interval true ha (99/100) t hsupp (Or.inr ht),relaxedEvenStep,ite_eq_left ht]
  · rw [forward_even_lt_two (lt_of_not_ge ht),relaxedEvenStep,ite_eq_right ht]

/-- Forward density from the initial root, with positive length n+1. -/
def actualDensity (startEven : Bool) (s : ℝ) : ℕ → Density
  | 0 => first startEven s
  | n+1 => forward (phase startEven (n+1)) (actualDensity startEven s n)

lemma actualDensity_measurable (startEven : Bool) (s : ℝ) (n : ℕ) :
    Measurable (actualDensity startEven s n) := by
  induction n with
  | zero => exact first_measurable _ _
  | succ n ih => exact forward_measurable _ ih

lemma density_even_support {a : Density} {t : ℝ} (ht : t<2) : evenStep a t=0 := by
  simp [evenStep,not_le.mpr ht]

lemma density_odd_support {a : Density} {t : ℝ} (ht : t<1) : oddStep a t=0 := by
  simp [oddStep,not_le.mpr ht]

lemma density_relaxed_support {a : Density} {t : ℝ} (ht : t<2) : relaxedEvenStep a t=0 := by
  simp [relaxedEvenStep,not_le.mpr ht]

lemma first_true_support {s : ℝ} (hs : (199 / 100 : ℝ) ≤ s) {t : ℝ} (ht : t < (99 / 100 : ℝ)) :
    first true s t=0 := by
  have h : ¬s-1≤t := by linarith
  simp [first,h]

lemma first_false_support (s : ℝ) {t : ℝ} (ht : t<2) : first false s t=0 := by
  simp [first,not_le.mpr ht]

lemma density_support (startEven : Bool) (s : ℝ) (n : ℕ) :
    ∀ t < (if phase startEven (n+1) then 2 else 1), density startEven s (n+1) t=0 := by
  intro t ht
  cases n with
  | zero =>
    simp only [Nat.zero_add] at ht ⊢
    rw [phase_second_eq] at ht
    rw [density_second_eq]
    cases startEven
    · exact density_odd_support ht
    · exact density_relaxed_support ht
  | succ n =>
    rw [show n+1+1=n+2 by omega,density_next_eq]
    cases hp : phase startEven (n+2)
    · have h : t<1 := by simpa [hp] using ht
      simp [step,density_odd_support h]
    · have h : t<2 := by simpa [hp] using ht
      simp [step,density_even_support h]
/-- The density recurrences proved in Eq1906 are not a surrogate: they equal
the true nested path forward marginal. -/
lemma actualDensity_eq (startEven : Bool) {s : ℝ}
    (hs : (199 / 100 : ℝ) ≤ s ∨ startEven=false) (n : ℕ) :
    actualDensity startEven s n=density startEven s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [actualDensity.eq_2,ih]
    have hm : Measurable (density startEven s n) := by
      rw [←ih]
      exact actualDensity_measurable _ _ _
    cases n with
    | zero =>
      simp only [Nat.zero_add]
      rw [phase_second_eq,density_second_eq]
      cases startEven
      · exact forward_odd_eq hm (fun t ht => first_false_support s ht)
      · exact forward_even_relaxed_eq hm (fun t ht => first_true_support (hs.resolve_right (by decide)) ht)
    | succ n =>
      rw [show n+1+1=n+2 by omega,density_next_eq]
      cases hp : phase startEven (n+2)
      · have hp' : phase startEven (n+1)=true := by
          simpa [hp] using (phase_next_cancel startEven n).symm
        exact forward_odd_eq hm (fun t ht =>
          density_support startEven s n t (by simpa [hp'] using ht))
      · have hp' : phase startEven (n+1)=false := by
          simpa [hp] using (phase_next_cancel startEven n).symm
        exact forward_even_eq hm (fun t ht =>
          density_support startEven s n t (by simpa [hp'] using ht))
lemma phase_shift (e : Bool) (n : ℕ) : phase (!e) n=phase e (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [phase,ih]

lemma ratioIntegral_append (n : ℕ) (even : Bool) (s : ℝ) (F : Density) :
    ratioIntegral n even s (fun x => ∫⁻ t, kernel (phase even n) x t * F t) =
      ratioIntegral (n+1) even s F := by
  induction n generalizing even s with
  | zero => rfl
  | succ n ih =>
    simp only [ratioIntegral]
    apply lintegral_congr
    intro t
    rw [←phase_shift even n,ih (!even) t]
    rfl

/-- General path law from any current density, composing future steps by Tonelli. -/
lemma integrate_actualDensity (startEven : Bool) (s : ℝ) (n : ℕ)
    {F : Density} (hF : Measurable F) :
    (∫⁻ t, actualDensity startEven s n t * F t) = ratioIntegral (n+1) startEven s F := by
  induction n generalizing F with
  | zero => cases startEven <;> rfl
  | succ n ih =>
    let q := phase startEven (n+1)
    let H : Density := fun x => ∫⁻ t, kernel q x t * F t
    have hH : Measurable H := by
      unfold H
      apply Measurable.lintegral_prod_right
      exact (measurable_kernel q).mul (hF.comp measurable_snd)
    rw [actualDensity,←forward_duality q (actualDensity_measurable _ _ _) hF]
    exact (ih hH).trans (ratioIntegral_append (n+1) startEven s F)
/-- Pointwise multiplication of exact ratio-coordinate Jacobians on a finite
path. This is the iterated triangular change of variables factor. -/
lemma list_jacobian (L : List ℝ) (hL : ∀ t ∈ L, 0<t) :
    (L.map (fun t => 1/(t+1))).prod =
      (L.map (fun t => t/(t+1))).prod^2 * (L.map W).prod := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have ht := hL t (by simp)
    have hL' : ∀ u ∈ L, 0<u := fun u hu => hL u (by simp [hu])
    simp only [List.map_cons,List.prod_cons,ih hL']
    rw [←raw_jacobian_eq (r:=1) (by norm_num) ht]
    ring

/-- Renormalized genuine nested path integral, then multiplying by the actual
terminal radius-square relative to the initial radius. The cutoff 0≤r' keeps the
payoff nonnegative on all reals and is automatic along valid positive paths. -/
def rawEndpointMass (n : ℕ) (startEven : Bool) (r s K S : ℝ) : ℝ≥0∞ :=
  pathIntegral n startEven r s (fun r' t =>
    if 0≤r' ∧ r'≤K ∧ 0<t ∧ t≤S then ENNReal.ofReal ((r'/r)^2) else 0)

lemma payoff_bound {r K S : ℝ} (hr : 0<r) (r' t : ℝ) :
    (if 0≤r' ∧ r'≤K ∧ 0<t ∧ t≤S then ENNReal.ofReal ((r'/r)^2) else 0) ≤
    ENNReal.ofReal ((K/r)^2)*(Ioc 0 S).indicator (fun _ => 1) t := by
  split
  · rename_i h
    have he : t∈Ioc 0 S := ⟨h.2.2.1,h.2.2.2⟩
    rw [Set.indicator_of_mem he,mul_one]
    have h1 : 0≤r'/r := div_nonneg h.1 hr.le
    have h2 : r'/r≤K/r := (div_le_div_iff₀ hr hr).2 (by nlinarith [h.2.1])
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · simp

/-- Exact actual ratio law gives the raw endpoint estimate at any positive
length; the final dependence on r is not an input assumption. -/
theorem rawEndpointMass_le (startEven : Bool) {s r K S : ℝ}
    (hs : (199 / 100 : ℝ) ≤ s ∨ startEven=false) (hr : 0<r) (n : ℕ) :
    rawEndpointMass (n+1) startEven r s K S≤endpointBound startEven s r K S n := by
  let c := ENNReal.ofReal ((K/r)^2)
  let F : Density := fun t => c*(Ioc 0 S).indicator (fun _ => 1) t
  have hF : Measurable F := measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  unfold rawEndpointMass
  calc
    _ ≤ pathIntegral (n+1) startEven r s (fun _ t => F t) :=
      pathIntegral_mono _ _ _ _ (payoff_bound hr)
    _ = _ := by
      rw [pathIntegral_ratio,←integrate_actualDensity startEven s n hF,actualDensity_eq startEven hs n]
      unfold endpointBound terminalMarginal
      change (∫⁻ t, density startEven s n t * F t) = c * ∫⁻ t in Ioc 0 S, density startEven s n t
      have hm : Measurable (density startEven s n) := by
        rw [←actualDensity_eq startEven hs n]
        exact actualDensity_measurable _ _ _
      calc
        _ = ∫⁻ t, (Ioc 0 S).indicator (fun t => c*density startEven s n t) t := by
          apply lintegral_congr
          intro t
          by_cases ht : t∈Ioc 0 S <;> simp [F,ht,mul_comm]
        _ = _ := by rw [lintegral_indicator measurableSet_Ioc,lintegral_const_mul _ hm]

/-- Literal (1906), with actual nested path mass and explicit constant. -/
theorem eq1906 (startEven : Bool) {s r K S : ℝ}
    (hs : (199 / 100 : ℝ) ≤ s ∨ startEven=false) (hr : 0<r) (hS : 1≤S) (N : ℕ) :
    zeroStep s r K S + ∑ n ∈ Finset.range N, rawEndpointMass (n+1) startEven r s K S ≤
      ENNReal.ofReal ((4*(N:ℝ)+1)*(K/r)^2*S) := by
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum ?_)) (summed_endpointBound_le startEven hs hr hS N)
  intro n _
  exact rawEndpointMass_le startEven hs hr n

end
end DotJac20261227.Eq1906Path



