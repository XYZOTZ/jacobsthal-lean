import DotJac20261227.DayTrueLocalLoss170
import DotJac20261227.Eq1906PinnedWeights
import DotJac20261227.MorningMertens1890
import FiniteCutLipschitz

open Real Set Filter Finset Topology
open scoped BigOperators
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions DerivativeWeights
open JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
namespace DotJac20261227.DayInnerShift1912
open DotJac20261227.DayOuterModel170 DotJac20261227.DayTrueLocalLoss170
open DotJac20261227.DayOuter1893
open DotJac20261227.Eq1906PinnedWeights DotJac20261227.MorningMertens1890
noncomputable section

def cutoff (e : Bool) : ℝ := if e then 199/100 else 99/100
def kindDer (e : Bool) (s : ℝ) : ℝ :=
  if e then phi e s/s^2 else -(phi e s/s^2)

theorem extendedEven_hasDerivAt {s : ℝ} (hs : 1< s) :
    HasDerivAt extendedEven (phiEven s/s^2) s := by
  by_cases h : 2< s
  · apply (f_hasDerivAt h).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [extendedEven,ite_eq_right (not_le.mpr ht)]
  · rw [phiEven_initial (le_of_not_gt h)]
    apply (startingExtension_hasDerivAt hs).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show s<4 by linarith)] with t ht
    simp only [even_formula ht.le,startingExtension]

theorem kind_hasDerivAt {e : Bool} {s : ℝ} (hs : cutoff e≤ s) :
    HasDerivAt (kindF e) (kindDer e s) s := by
  cases e
  · have hs0 : 0< s := by simp [cutoff] at hs; linarith
    simpa [kindF,kindDer,phi_odd,neg_div] using (F_hasDerivAt hs0)
  · have hs1 : 1< s := by simp [cutoff] at hs; linarith
    simpa [kindF,kindDer,phi_even hs1] using (extendedEven_hasDerivAt hs1)

theorem upperWeight_nonneg : 0≤ upperWeight :=
  (phiEven_pos (by norm_num : 1<(199/100:ℝ))).le.trans (le_max_left _ _)

theorem kindDer_abs_le {e : Bool} {s : ℝ} (hs : cutoff e≤ s) :
    |kindDer e s|≤2*upperWeight := by
  have hmin : (99/100:ℝ)≤ s := by cases e <;> simp [cutoff] at hs <;> linarith
  have hden : (1/2:ℝ)≤ s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmin) (show 0≤ s+(99/100:ℝ) by linarith)]
  have hd0 : 0< s^2 := by linarith
  have hphi := phi_upper e s (by cases e <;> simpa [cutoff] using hs)
  have hpos := phi_pos e s
  have hval : |kindDer e s|=phi e s/s^2 := by
    cases e <;> simp [kindDer,abs_of_nonneg (div_nonneg hpos.le (sq_nonneg s))]
  rw [hval]
  apply (div_le_iff₀ hd0).mpr
  nlinarith only [hphi,mul_le_mul_of_nonneg_left hden (show 0≤2*upperWeight by linarith [upperWeight_nonneg])]

theorem kind_ordered_lipschitz (e : Bool) {x y : ℝ} (hx : cutoff e≤ x) (hxy : x≤ y) :
    |kindF e y-kindF e x|≤2*upperWeight*(y-x) := by
  have hc : ContinuousOn (kindF e) (Icc x y) := fun z hz =>
    (kind_hasDerivAt (hx.trans hz.1)).continuousAt.continuousWithinAt
  apply JacobsthalQueue.Fixed.finite_cut_estimate _ _ ∅ hxy hc
  intro z hz _
  have h := hx.trans hz.1.le
  exact ⟨_,kind_hasDerivAt h,kindDer_abs_le h⟩

/-- Uniform on the full admissible half-lines, not merely a compact
bounded-ratio interval. This is necessary when R'/β(U) grows with v. -/
theorem kind_lipschitz (e : Bool) {x y : ℝ} (hx : cutoff e≤ x) (hy : cutoff e≤ y) :
    |kindF e x-kindF e y|≤2*upperWeight*|x-y| := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm (kindF e x) (kindF e y),abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h)]
    exact kind_ordered_lipschitz e hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact kind_ordered_lipschitz e hy h

theorem reference_shift_bound (e : Bool) {κ a R R' : ℝ} (hk : 0≤ κ) (ha : 0< a)
    (hR : cutoff e≤ R/a) (hR' : cutoff e≤ R'/a) :
    |C κ (kindF e) R a-C κ (kindF e) R' a|≤
      2*upperWeight*κ/a^2*|R-R'| := by
  have h := kind_lipschitz e hR hR'
  rw [←sub_div,abs_div,abs_of_pos ha] at h
  calc
    _ = (κ/a)*|kindF e (R/a)-kindF e (R'/a)| := by
      unfold C
      rw [←mul_sub,←sub_div,abs_mul,abs_of_nonneg hk,abs_div,abs_of_pos ha]
      ring
    _ ≤ (κ/a)*(2*upperWeight*(|R-R'|/a)) :=
      mul_le_mul_of_nonneg_left h (div_nonneg hk ha.le)
    _ = _ := by ring

theorem positive_part_shift (x y : ℝ) : max 0 x≤ max 0 y+|x-y| := by
  apply max_le
  · exact add_nonneg (le_max_left _ _) (abs_nonneg _)
  · linarith only [le_max_right 0 y,le_abs_self (x-y)]

/-- Transfer the exact same actual count and reference mass between
R'=log_w J_d and the outer scheduled R_d, for both parities. -/
theorem localDefect_shift (Y : ℕ) (M E v κ : ℝ) (s low Q : Finset ℕ)
    (a : ℕ→ℤ) (R R' : StateRef) (e : Bool)
    (hk : 0≤ κ) (hb : 0< beta E v low)
    (hr : cutoff e≤ R s Q e/beta E v low)
    (hr' : cutoff e≤ R' s Q e/beta E v low) :
    localDefect Y M E v κ s low Q a R e≤
      localDefect Y M E v κ s low Q a R' e+
      2*upperWeight*κ/(beta E v low)^2*|R s Q e-R' s Q e| := by
  let q := base Y s low a/mass M s
  let b := beta E v low
  let f := C κ (kindF e) (R s Q e) b
  let g := C κ (kindF e) (R' s Q e) b
  have h : |f-g|≤2*upperWeight*κ/b^2*|R s Q e-R' s Q e| :=
    reference_shift_bound e hk hb hr hr'
  cases e
  · change max 0 (q-f)≤ max 0 (q-g)+_
    refine (positive_part_shift (q-f) (q-g)).trans ?_
    apply add_le_add_right
    rw [show q-f-(q-g)=g-f by ring,abs_sub_comm]
    exact h
  · change max 0 (f-q)≤ max 0 (g-q)+_
    refine (positive_part_shift (f-q) (g-q)).trans ?_
    apply add_le_add_right
    rw [show f-q-(g-q)=f-g by ring]
    exact h

/-- Actual real cutoff U=w^D, including the nonintegral real endpoint.
Closed Mertens already gives beta(U)≥ D/2 uniformly. -/
theorem actual_beta_U_lower {δ : ℝ} (hδ : 0< δ) :
    ∀ᶠ w : ℝ in atTop, w^δ/2≤
      1/(E*log w*V (w^(w^δ))) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (inclusive_log_power 0)
  filter_upwards [eventually_ge_atTop (max T 2),
    tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (2:ℝ)] with w hw hv hd
  have hw1 : 1≤ w := by linarith [le_max_right T (2:ℝ)]
  have hw0 : 0< w := by linarith
  have hv0 : 0< log w := by linarith
  have hU : w≤ w^(w^δ) := by
    conv_lhs => rw [←rpow_one w]
    exact rpow_le_rpow_of_exponent_le hw1 (by linarith)
  have hh := hT (w^(w^δ)) ((le_max_left T (2:ℝ)).trans (hw.trans hU))
  simp only [rpow_zero,one_mul,Real.log_rpow hw0] at hh
  have hvD : 2≤ w^δ*log w := by
    nlinarith only [hd,mul_le_mul_of_nonneg_left hv (show 0≤ w^δ by linarith)]
  have hs : (w^δ/2)*log w≤ closedInv (w^(w^δ)) := by
    linarith only [(abs_le.mp hh).1,hvD]
  have he : closedInv (w^(w^δ))/log w=1/(E*log w*V (w^(w^δ))) := by
    simp only [closedInv,div_eq_mul_inv,mul_inv_rev,one_mul]
    ring
  rw [←he]
  exact (le_div_iff₀ hv0).mpr hs

#print axioms extendedEven_hasDerivAt
#print axioms kind_lipschitz
#print axioms reference_shift_bound
#print axioms localDefect_shift
#print axioms actual_beta_U_lower
end
end DotJac20261227.DayInnerShift1912
