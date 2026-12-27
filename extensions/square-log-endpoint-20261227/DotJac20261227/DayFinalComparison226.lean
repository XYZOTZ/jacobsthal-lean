import Mathlib
open Filter Real Set Finset
open scoped Topology BigOperators
namespace JacobsthalQueue.FinalBridge226
noncomputable section
open Classical

def E : ℝ := Real.exp Real.eulerMascheroniConstant
def Cstar : ℝ := (4*E^2+1)/(2*(4*E^2-4*E-1))
theorem E_pos : 0 < E := exp_pos _

def lowerReference (s : ℝ) := 2*E*log (s-1)/s
def lowerDerivative (s : ℝ) := (2*E*(s/(s-1)-log (s-1)))/s^2
def upperReference (s : ℝ) := 2*E/s
def upperDerivative (s : ℝ) := -(2*E)/s^2

theorem lower_derivative {s : ℝ} (hs : 1 < s) :
    HasDerivAt lowerReference (lowerDerivative s) s := by
  have hs1 : s-1 ≠ 0 := by linarith
  have hs0 : s ≠ 0 := by linarith
  have h := ((hasDerivAt_id s).sub_const 1).log hs1
  have hd := (h.const_mul (2*E)).div (hasDerivAt_id s) hs0
  convert hd using 1
  · rfl
  · simp only [lowerDerivative,id_eq]
    field_simp

theorem lower_derivative_at_two : lowerDerivative 2=E := by norm_num [lowerDerivative]; ring
theorem lower_derivative_cont : ContinuousAt lowerDerivative 2 := by
  unfold lowerDerivative
  fun_prop (disch := norm_num)

theorem lower_reference_at_two : lowerReference 2=0 := by norm_num [lowerReference]

theorem upper_derivative {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt upperReference (upperDerivative s) s := by
  unfold upperReference upperDerivative
  convert (hasDerivAt_const s (2*E)).div (hasDerivAt_id s) hs using 1
  · rfl
  · simp
theorem upper_derivative_at_two : upperDerivative 2= -E/2 := by unfold upperDerivative; ring
theorem upper_derivative_cont : ContinuousAt upperDerivative 2 := by unfold upperDerivative;fun_prop (disch := norm_num)

/-- Secant limit for the two moving root lengths, both converging to 2.
Only a local continuous derivative is used; no uniformity of the
discrete sieve is smuggled into the real-variable calculation. -/
theorem moving_secant {f df x y : ℝ→ℝ} {r : ℝ}
    (hr : 0 < r)
    (hd : ∀ t ∈ Ioo (2-r) (2+r),HasDerivAt f (df t) t)
    (hc : ContinuousAt df 2)
    (hx : Tendsto x atTop (𝓝 2)) (hy : Tendsto y atTop (𝓝 2))
    (hxy : ∀ᶠ z : ℝ in atTop,x z < y z) :
    Tendsto (fun z=>(f (y z)-f (x z))/(y z-x z)) atTop (𝓝 (df 2)) := by
  rw [Metric.tendsto_nhds]
  intro e he
  have hnear : ∀ᶠ t in 𝓝 (2:ℝ), dist (df t) (df 2) < e :=
    hc.eventually (Metric.ball_mem_nhds _ he)
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let ρ := min δ r
  have hρ : 0<ρ := lt_min hδ hr
  filter_upwards [hx.eventually (Ioo_mem_nhds (show 2-ρ<2 by linarith) (show 2 < 2+ρ by linarith)),
    hy.eventually (Ioo_mem_nhds (show 2-ρ<2 by linarith) (show 2 < 2+ρ by linarith)),hxy] with z ha hb hab
  have hsub : Icc (x z) (y z) ⊆ Ioo (2-r) (2+r) := by
    intro u hu
    have hρr : ρ≤r := min_le_right _ _
    exact ⟨by linarith [ha.1,hu.1],by linarith [hb.2,hu.2]⟩
  have hcont : ContinuousOn f (Icc (x z) (y z)) := fun t ht=>
    (hd t (hsub ht)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hte⟩ := exists_hasDerivAt_eq_slope f df hab hcont
    (fun u hu=>hd u (hsub ⟨hu.1.le,hu.2.le⟩))
  rw [←hte]
  apply hball
  change dist t 2<δ
  rw [Real.dist_eq,abs_lt]
  have hρδ : ρ≤δ := min_le_left _ _
  constructor <;> linarith [ha.1,hb.2,ht.1,ht.2]

def trueSurvivors (Y : ℕ) (z : ℝ) (A : ℕ→ℕ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter fun n=> ∀ p : ℕ,Nat.Prime p → (p:ℝ) ≤ z → ¬Nat.ModEq p n (A p)
def N (Y : ℕ) (z : ℝ) (A : ℕ→ℕ) : ℕ := (trueSurvivors Y z A).card
def V (z : ℝ) := ∏ p ∈ Nat.primesLE ⌊z⌋₊,(1-(1:ℝ)/p)
def s (Y : ℕ) (z : ℝ) := log (Y:ℝ)/log z
def shiftScale (z : ℝ) := (log (log z))^2/log z
def squareRate (z : ℝ) := (log (log z))^2/(log z)^2
def Growth (Y : ℝ→ℕ) := Tendsto (fun z=>s (Y z) z) atTop (𝓝 2)

theorem shiftScale_zero : Tendsto shiftScale atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp tendsto_log_atTop
  unfold shiftScale
  simpa only [Function.comp_def,rpow_two,rpow_one] using h

theorem rate_pos : ∀ᶠ z : ℝ in atTop,0 < squareRate z ∧ 0 < shiftScale z ∧ 0 < log z := by
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with z h1 h2
  change 0 < log (log z) at h2
  exact ⟨by unfold squareRate;positivity,by unfold shiftScale;positivity,by linarith⟩

/-- The numerical shift (1899) and Mertens main product are
sufficient for the scaled reference change λ. -/
theorem normalized_reference_gain {Y : ℝ→ℕ} {R : ℝ→ℝ} {lam : ℝ}
    (hY : Growth Y) (hlam : 0 < lam)
    (hshift : Tendsto (fun z=>(R z-s (Y z) z)/shiftScale z) atTop (𝓝 lam))
    (hV : Tendsto (fun z=>V z*log z) atTop (𝓝 (1/E))) :
    Tendsto (fun z=>V z*(lowerReference (R z)-lowerReference (s (Y z) z))/squareRate z) atTop (𝓝 lam) := by
  have hdelta : Tendsto (fun z=>R z-s (Y z) z) atTop (𝓝 0) := by
    have ht := hshift.mul shiftScale_zero
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [rate_pos] with z hz
    exact div_mul_cancel₀ _ hz.2.1.ne'
  have hR : Tendsto R atTop (𝓝 2) := by
    have ht := hdelta.add hY
    rw [zero_add] at ht
    apply ht.congr'
    exact Eventually.of_forall (fun z=>sub_add_cancel _ _)
  have hlt : ∀ᶠ z : ℝ in atTop,s (Y z) z < R z := by
    filter_upwards [hshift.eventually_const_lt hlam,rate_pos] with z hz hp
    change 0 < (R z-s (Y z) z)/shiftScale z at hz
    exact sub_pos.mp ((div_pos_iff_of_pos_right hp.2.1).mp hz)
  have hsec := moving_secant (r:=1/2) (by norm_num)
    (fun t ht=>lower_derivative (by linarith [ht.1])) lower_derivative_cont hY hR hlt
  rw [lower_derivative_at_two] at hsec
  have ht := (hV.mul hsec).mul hshift
  rw [one_div,inv_mul_cancel₀ E_pos.ne',one_mul] at ht
  apply ht.congr'
  filter_upwards [rate_pos,hlt] with z hrate h
  unfold squareRate shiftScale
  have hlog := hrate.2.2.ne'
  have hdiff := sub_ne_zero.mpr h.ne'
  have hv : log (log z) ≠ 0 := by
    intro hh
    simp [squareRate,hh] at hrate
  field_simp

/-- (1898) is the literal one-sided discrete comparison; (1899) is its
numeric root shift. Once those analytic inputs are independently
established, the lower half of (1879) follows at the original N,V. -/
theorem actual_lower_of_1898_1899 {Y : ℝ→ℕ} {R error : ℝ→ℝ} {lam C : ℝ}
    (hY : Growth Y) (hC : C < lam) (hlam : 0 < lam)
    (hshift : Tendsto (fun z=>(R z-s (Y z) z)/shiftScale z) atTop (𝓝 lam))
    (hV : Tendsto (fun z=>V z*log z) atTop (𝓝 (1/E)))
    (herr : Tendsto (fun z=>error z/squareRate z) atTop (𝓝 0))
    (hcompare : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*lowerReference (R z)-error z ≤ (N (Y z) z A:ℝ)/(Y z)) :
    ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*lowerReference (s (Y z) z)+C*squareRate z ≤ (N (Y z) z A:ℝ)/(Y z) := by
  have ht := (normalized_reference_gain hY hlam hshift hV).sub herr
  rw [sub_zero] at ht
  filter_upwards [ht.eventually_const_lt hC,rate_pos,hcompare] with z hz hr hc
  intro A
  have he : C*squareRate z <
      V z*(lowerReference (R z)-lowerReference (s (Y z) z))-error z := by
    apply (lt_div_iff₀ hr.1).mp
    rw [sub_div]
    exact hz
  linarith only [hc A,he]

/-- Exact independent Mathlib-only restatement of the locked Lower226
interface: fixed coefficient e, then growth family, then eventual z,
then all forbidden residue assignments. -/
def Lower226 (cstar : ℝ) : Prop :=
    ∀ e : ℝ,0 < e → e < cstar → ∀ Y : ℝ→ℕ,Growth Y →
      ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
        V z*lowerReference (s (Y z) z)+e*squareRate z ≤ (N (Y z) z A:ℝ)/(Y z)

/-- The genuinely missing input is the uniform stopped-growth comparison
(1898) with the chosen root increment (1899) and a negligible residual.
It does not assert Lower226 or a bound on h(k). -/
def StoppedComparisonInput (cstar : ℝ) : Prop :=
    ∀ lam : ℝ,0 < lam → lam < cstar → ∀ Y : ℝ→ℕ,Growth Y →
      ∃ R error : ℝ→ℝ,
        Tendsto (fun z=>(R z-s (Y z) z)/shiftScale z) atTop (𝓝 lam) ∧
        Tendsto (fun z=>error z/squareRate z) atTop (𝓝 0) ∧
        ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
          V z*lowerReference (R z)-error z ≤ (N (Y z) z A:ℝ)/(Y z)

theorem lower226_from_stopped_input {cstar : ℝ}
    (hV : Tendsto (fun z=>V z*log z) atTop (𝓝 (1/E)))
    (hinput : StoppedComparisonInput cstar) : Lower226 cstar := by
  intro e he he' Y hY
  obtain ⟨lam,hlam,hlam'⟩ := exists_between he'
  obtain ⟨R,error,hshift,herr,hcomp⟩ := hinput lam (he.trans hlam) hlam' Y hY
  exact actual_lower_of_1898_1899 hY hlam (he.trans hlam) hshift hV herr hcomp

/-- The uniform statement is stronger than the critical-length statement:
for the ultimate h(k) bound, only this one family per d is needed. -/
def squareScale (d z : ℝ) := z^2*exp (-d*(log (log z))^2)
def squareLength (d z : ℝ) : ℕ := ⌊squareScale d z⌋₊

def CriticalComparisonInput (cstar : ℝ) : Prop :=
    ∀ d lam : ℝ,0 < d → d < lam → lam < cstar →
      ∃ R error : ℝ→ℝ,
        Tendsto (fun z=>(R z-s (squareLength d z) z)/shiftScale z) atTop (𝓝 lam) ∧
        Tendsto (fun z=>error z/squareRate z) atTop (𝓝 0) ∧
        ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
          V z*lowerReference (R z)-error z ≤ (N (squareLength d z) z A:ℝ)/(squareLength d z)

end
end JacobsthalQueue.FinalBridge226




