import DotJac20261227.Eq1906Path

namespace DotJac20261227.Eq1906Prefix
open Set MeasureTheory DotJac20261227.Eq1906 DotJac20261227.Eq1906Path
open scoped ENNReal BigOperators
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

abbrev Weights := Bool → ℝ → ℝ
abbrev Payoff := Bool → List ℝ → ℝ → ℝ → ℝ≥0∞
abbrev Event := Bool → List ℝ → ℝ → ℝ → Prop

/-- The exact normalized (1900) kernel after multiplying by the positive
ratio of derivative weights. Outside the admissible states the weights can
be extended positively without changing any path law. -/
def probKernel (φ : Weights) (q : Bool) (s t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (φ q t / φ (!q) s) * kernel q s t

/-- History is kept explicitly (reverse order). Every path event at fixed step
can be tested by a terminal predicate on this list and its endpoint state. -/
def rawHistory : ℕ → Bool → List ℝ → ℝ → ℝ → Payoff → ℝ≥0∞
  | 0, e, L, r, s, F => F e L r s
  | n+1, e, L, r, s, F => ∫⁻ t, kernel (!e) s t *
      rawHistory n (!e) (t::L) (r*t/(t+1)) t F

def probHistory (φ : Weights) : ℕ → Bool → List ℝ → ℝ → ℝ → Payoff → ℝ≥0∞
  | 0, e, L, r, s, F => F e L r s
  | n+1, e, L, r, s, F => ∫⁻ t, probKernel φ (!e) s t *
      probHistory φ n (!e) (t::L) (r*t/(t+1)) t F

lemma probHistory_mono (φ : Weights) (n : ℕ) (e : Bool) (L : List ℝ) (r s : ℝ)
    {F H : Payoff} (h : ∀ q L r s, F q L r s≤H q L r s) :
    probHistory φ n e L r s F≤probHistory φ n e L r s H := by
  induction n generalizing e L r s with
  | zero => exact h e L r s
  | succ n ih =>
    unfold probHistory
    exact lintegral_mono (fun t => mul_le_mul_of_nonneg_left (ih (!e) _ _ t) (by positivity))

lemma probHistory_const_mul (φ : Weights) (n : ℕ) (e : Bool) (L : List ℝ) (r s : ℝ)
    (c : ℝ≥0∞) (hc : c≠∞) (F : Payoff) :
    probHistory φ n e L r s (fun q L r s => c*F q L r s) = c*probHistory φ n e L r s F := by
  induction n generalizing e L r s with
  | zero => rfl
  | succ n ih =>
    simp only [probHistory,ih]
    rw [←lintegral_const_mul' c _ hc]
    apply lintegral_congr
    intro t
    ac_rfl

lemma ofReal_recip_cancel {a : ℝ} (ha : 0<a) :
    ENNReal.ofReal a * ENNReal.ofReal (1/a)=1 := by
  rw [←ENNReal.ofReal_mul ha.le, mul_one_div_cancel ha.ne',ENNReal.ofReal_one]

lemma ofReal_ratio_cancel {a b : ℝ} (ha : 0<a) (_hb : 0<b) :
    ENNReal.ofReal a * ENNReal.ofReal (b/a)=ENNReal.ofReal b := by
  rw [←ENNReal.ofReal_mul ha.le]
  congr 1
  field_simp

/-- Exact likelihood ratio telescoping, over the actual nested path law.
No assumptions about stationary measures, prefix duration, or future events. -/
theorem history_likelihood (φ : Weights) (hφ : ∀ e s, 0<φ e s)
    (n : ℕ) (e : Bool) (L : List ℝ) (r s : ℝ) (F : Payoff) :
    rawHistory n e L r s F = ENNReal.ofReal (φ e s) *
    probHistory φ n e L r s (fun q L r s => ENNReal.ofReal (1/φ q s)*F q L r s) := by
  induction n generalizing e L r s with
  | zero =>
    simp only [rawHistory,probHistory,←mul_assoc,ofReal_recip_cancel (hφ e s),one_mul]
  | succ n ih =>
    simp only [rawHistory,probHistory,ih]
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro t
    unfold probKernel
    have he : Bool.not (Bool.not e)=e := Bool.not_not e
    rw [he]
    rw [←mul_assoc (ENNReal.ofReal (φ e s))]
    rw [←mul_assoc (ENNReal.ofReal (φ e s))]
    rw [ofReal_ratio_cancel (hφ e s) (hφ (!e) t)]
    rw [←mul_assoc,mul_comm (kernel (!e) s t) (ENNReal.ofReal (φ (!e) t))]

/-- All subsequent path lengths from 0 through N, using actual raw endpoint
masses, not the envelope substitute. -/
def tailMass (e : Bool) (s r K S : ℝ) (N : ℕ) : ℝ≥0∞ :=
  zeroStep s r K S + ∑ n ∈ Finset.range N, rawEndpointMass (n+1) e r s K S

lemma tailMass_bound (e : Bool) {s r K S : ℝ}
    (hs : (199 / 100 : ℝ) ≤ s ∨ e=false) (hr : 0<r) (hS : (1 : ℝ) ≤ S) (N : ℕ) :
    tailMass e s r K S N≤ENNReal.ofReal ((4*(N:ℝ)+1)*(K/r)^2*S) :=
  eq1906 e hs hr hS N

/-- The event includes precisely the compact terminal ratio, a valid parity
state, and positive radius; all of these are automatic when an admissible
prefix is selected at the bounded-ratio split used in §171.3. -/
def selected (E : Event) (T : ℝ) (e : Bool) (L : List ℝ) (r s : ℝ) : Prop :=
  E e L r s ∧ 0<r ∧ 0<s ∧ s≤T ∧ ((199 / 100 : ℝ) ≤ s ∨ e=false)

def eventIndicator (E : Event) (T : ℝ) : Payoff :=
  fun e L r s => if selected E T e L r s then 1 else 0

def prefixProb (φ : Weights) (E : Event) (T : ℝ)
    (j : ℕ) (startEven : Bool) (r0 s0 : ℝ) : ℝ≥0∞ :=
  probHistory φ j startEven [] r0 s0 (eventIndicator E T)

/-- Genuine prefix-extension raw weight: exact radius-square from the prefix,
then the sum over all allowed continuation lengths. The event tests the actual
path history, not a future-conditioned probability. -/
def prefixExtended (E : Event) (T : ℝ) (j N : ℕ) (startEven : Bool)
    (r0 s0 K S : ℝ) : ℝ≥0∞ :=
  rawHistory j startEven [] r0 s0 (fun e L r s =>
    if selected E T e L r s then ENNReal.ofReal ((r/r0)^2) * tailMass e s r K S N else 0)

lemma radius_cancel {r0 r K S : ℝ} (hr0 : r0≠0) (hr : r≠0) (N : ℕ) :
    (r/r0)^2 * ((4*(N:ℝ)+1)*(K/r)^2*S) =
      (4*(N:ℝ)+1)*(K/r0)^2*S := by
  field_simp

/-- Terminal payoff comparison, including exact radius-square cancellation. -/
lemma prefixPayoff_bound (φ : Weights) (_hφ : ∀ e s, 0<φ e s)
    {m T r0 K S : ℝ} (hm : (0 : ℝ) < m) (hr0 : (0 : ℝ) < r0) (hS : (1 : ℝ) ≤ S)
    (hmin : ∀ e s, 0<s → s≤T → ((199 / 100 : ℝ) ≤ s ∨ e=false) → m≤φ e s)
    (E : Event) (N : ℕ) (e : Bool) (L : List ℝ) (r s : ℝ) :
    ENNReal.ofReal (1/φ e s) *
      (if selected E T e L r s then ENNReal.ofReal ((r/r0)^2)*tailMass e s r K S N else 0)
      ≤ ENNReal.ofReal ((1/m)*((4*(N:ℝ)+1)*(K/r0)^2*S))*eventIndicator E T e L r s := by
  by_cases h : selected E T e L r s
  · rcases h with ⟨hE,hr,hs0,hsT,hs⟩
    have hsel : selected E T e L r s := ⟨hE,hr,hs0,hsT,hs⟩
    rw [ite_eq_left hsel,eventIndicator,ite_eq_left hsel,mul_one]
    have h1 := one_div_le_one_div_of_le hm (hmin e s hs0 hsT hs)
    have h2 := tailMass_bound e (K := K) hs hr hS N
    calc
      _ ≤ ENNReal.ofReal (1/m) * (ENNReal.ofReal ((r/r0)^2)*
          ENNReal.ofReal ((4*(N:ℝ)+1)*(K/r)^2*S)) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal h1) (mul_le_mul_of_nonneg_left h2 zero_le) zero_le zero_le
      _ = _ := by
        rw [←ENNReal.ofReal_mul (sq_nonneg _),radius_cancel hr0.ne' hr.ne' N,
          ←ENNReal.ofReal_mul (by positivity : 0≤1/m)]
  · simp [h,eventIndicator]

/-- Compact-prefix weighted extension estimate: literal bound by actual prefix
probability. The only φ premises are positivity and the genuine compact lower
bound/uniform initial upper bound, already established from pinned delay weights. -/
theorem prefix_eq1906 (φ : Weights) (hφ : ∀ e s, 0<φ e s)
    {M m T r0 s0 K S : ℝ} (hm : (0 : ℝ) < m) (hr0 : (0 : ℝ) < r0) (hS : (1 : ℝ) ≤ S)
    (hmin : ∀ e s, 0<s → s≤T → ((199 / 100 : ℝ) ≤ s ∨ e=false) → m≤φ e s)
    (E : Event) (j N : ℕ) (startEven : Bool) (hmax : φ startEven s0≤M) :
    prefixExtended E T j N startEven r0 s0 K S ≤
      ENNReal.ofReal ((M/m)*((4*(N:ℝ)+1)*(K/r0)^2*S))*
        prefixProb φ E T j startEven r0 s0 := by
  let c := ENNReal.ofReal ((1/m)*((4*(N:ℝ)+1)*(K/r0)^2*S))
  unfold prefixExtended prefixProb
  rw [history_likelihood φ hφ]
  calc
    _ ≤ ENNReal.ofReal M * probHistory φ j startEven [] r0 s0
        (fun q L r s => c*eventIndicator E T q L r s) := by
      refine mul_le_mul (ENNReal.ofReal_le_ofReal hmax) ?_ zero_le zero_le
      apply probHistory_mono
      exact prefixPayoff_bound φ hφ hm hr0 hS hmin E N
    _ = _ := by
      rw [probHistory_const_mul φ j startEven [] r0 s0 c ENNReal.ofReal_ne_top]
      rw [←mul_assoc]
      have hM : 0≤M := (hφ startEven s0).le.trans hmax
      dsimp [c]
      rw [←ENNReal.ofReal_mul hM]
      congr 2
      ring

end
end DotJac20261227.Eq1906Prefix


