import DotJac20261227.FixedHalfPlaneAP

open scoped BigOperators Topology
open Filter Complex

namespace OAI.Erdos970.Erdos970Dependency.SiegelWalfisz

lemma fixedPlane_theta_small {q : ℕ} (a : ZMod q) {Y : ℝ} (hY : Y<1) :
    residueTheta a Y=0 := by
  unfold residueTheta
  rw [Nat.floor_eq_zero.mpr hY]
  simp [residuePrimeWeight]

/-- Uniform interval difference. Includes zero or arbitrarily small lower
endpoints; no short interval restriction enters the absolute inequality. -/
theorem fixedPlane_intervalTheta_error :
    ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ (X h : ℝ), 1≤X → 0<h → h≤X →
      |residueTheta a X-residueTheta a (X-h)-h/(q.totient:ℝ)|≤
        K*(modulusHeight q X)^3*X^(31/32:ℝ) := by
  obtain ⟨C,hC,hprefix⟩ := fixedPlane_residueTheta_error
  let K : ℝ := max C 1
  have hK : 0<K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨2*K,by positivity,?_⟩
  intro q _ a ha X h hX hh hhX
  let Y : ℝ := X-h
  let H := modulusHeight q X
  let Q := X^(31/32:ℝ)
  have hY0 : 0≤Y := by dsimp [Y]; linarith
  have hYX : Y≤X := by dsimp [Y]; linarith
  have hH : 1≤H := modulusHeight_ge_one q X
  have hQ : 1≤Q := Real.one_le_rpow hX (by norm_num)
  have hH0 : 0 ≤ H := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hH3 : 1≤H^3 := by calc
    (1:ℝ)=1^3 := by norm_num
    _≤H^3 := by gcongr
  have hE : 1≤K*H^3*Q := by
    have hK1 : 1≤K := le_max_right _ _
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hH3) hQ
  have hφ : (0:ℝ)<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφ1 : (1:ℝ)≤(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have h1 : |residueTheta a X-X/(q.totient:ℝ)|≤K*H^3*Q :=
    (hprefix q a ha X hX).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hH0 3)) hQ0)
  have h2 : |residueTheta a Y-Y/(q.totient:ℝ)|≤K*H^3*Q := by
    by_cases hY : 1≤Y
    · have hHY := modulusHeight_le_of_abs_le q X (by linarith : 0≤X)
        (show |Y|≤X by rwa [abs_of_nonneg hY0])
      have hHY0 := zero_le_one.trans (modulusHeight_ge_one q Y)
      have hQY := Real.rpow_le_rpow hY0 hYX (show (0:ℝ)≤31/32 by norm_num)
      calc
        _≤C*(modulusHeight q Y)^3*Y^(31/32:ℝ) := hprefix q a ha Y hY
        _≤K*H^3*Q := by gcongr; exact le_max_left C 1
    · rw [fixedPlane_theta_small a (lt_of_not_ge hY),zero_sub,abs_neg,
          abs_of_nonneg (div_nonneg hY0 hφ.le)]
      exact ((div_le_one hφ).mpr (by linarith)).trans hE
  change |residueTheta a X-residueTheta a Y-h/(q.totient:ℝ)|≤_
  have he : residueTheta a X-residueTheta a Y-h/(q.totient:ℝ) =
      (residueTheta a X-X/(q.totient:ℝ))-(residueTheta a Y-Y/(q.totient:ℝ)) := by
    dsimp [Y]
    ring
  rw [he]
  calc
    _ ≤ |residueTheta a X-X/(q.totient:ℝ)|+
        |residueTheta a Y-Y/(q.totient:ℝ)| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
        (residueTheta a X-X/(q.totient:ℝ)) (-(residueTheta a Y-Y/(q.totient:ℝ)))
    _ ≤ K*H^3*Q+K*H^3*Q := add_le_add h1 h2
    _ = _ := by ring

/-- Relative error at the exact interval endpoints (including h=X). -/
theorem fixedPlane_interval_relative_error :
    ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ X h : ℝ, 1≤X → 0<h → h≤X →
      |(residueTheta a X-residueTheta a (X-h))/(h/(q.totient:ℝ))-1|≤
        K*(modulusHeight q X)^3*((q:ℝ)*X/h)*X^(-(1/32):ℝ) := by
  obtain ⟨K,hK,hbound⟩ := fixedPlane_intervalTheta_error
  refine ⟨K,hK,?_⟩
  intro q _ a ha X h hX hh hhX
  have hXp : 0<X := by linarith
  have hφ : (0:ℝ)<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφq : (q.totient:ℝ)≤q := by exact_mod_cast Nat.totient_le q
  have hd : 0<h/(q.totient:ℝ) := div_pos hh hφ
  have hH : 0 ≤ modulusHeight q X := zero_le_one.trans (modulusHeight_ge_one q X)
  have he : (residueTheta a X-residueTheta a (X-h))/(h/(q.totient:ℝ))-1 =
      (residueTheta a X-residueTheta a (X-h)-h/(q.totient:ℝ))/(h/(q.totient:ℝ)) := by
    field_simp
  rw [he,abs_div,abs_of_pos hd]
  calc
    _≤K*(modulusHeight q X)^3*X^(31/32:ℝ)/(h/(q.totient:ℝ)) :=
      div_le_div_of_nonneg_right (hbound q a ha X h hX hh hhX) hd.le
    _=K*(modulusHeight q X)^3*X^(31/32:ℝ)*((q.totient:ℝ)/h) := by rw [div_div_eq_mul_div]; ring
    _≤K*(modulusHeight q X)^3*X^(31/32:ℝ)*((q:ℝ)/h) := by gcongr
    _=K*(modulusHeight q X)^3*((q:ℝ)*X/h)*X^(-(1/32):ℝ) := by
      have hp : X*X^(-(1/32):ℝ)=X^(31/32:ℝ) := by
        calc
          X*X^(-(1/32):ℝ)=X^(1:ℝ)*X^(-(1/32):ℝ) := by rw [Real.rpow_one]
          _=X^(31/32:ℝ) := by rw [←Real.rpow_add hXp]; congr 1; norm_num
      rw [←hp]
      ring

lemma fixedPlane_exponents_eventually {a2 a3 C : ℝ} (ha : a2<a3) (_hC : 0<C) :
    ∀ᶠ w : ℝ in atTop, C*Real.log w*w^a2≤(Real.log w*w^a3)/64 := by
  have hd : 0<a3-a2 := sub_pos.mpr ha
  have ht := (tendsto_rpow_atTop hd).eventually_ge_atTop (64*C)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht] with w hw hwp
  have hwp0 : 0<w := by linarith
  have hl : 0≤Real.log w := Real.log_nonneg hw
  have hpow : w^a3=w^a2*w^(a3-a2) := by rw [←Real.rpow_add hwp0]; congr 1; ring
  rw [hpow]
  nlinarith only [mul_le_mul_of_nonneg_left hwp (mul_nonneg hl (Real.rpow_nonneg hwp0.le a2))]

/-- For each fixed positive exponent a, exponentials in w^a dominate every
required polynomial accuracy. -/
lemma fixedPlane_exp_domination {a A D : ℝ} (ha : 0<a) (hA : 0<A) (_hD : 0<D) :
    ∀ᶠ w : ℝ in atTop, D*w^3*Real.exp (-(w^a)/64)≤w^(-A) := by
  have hlim : Tendsto (fun w:ℝ => (w^a)^((A+3)/a)*Real.exp (-(1/64:ℝ)*(w^a)))
      atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((A+3)/a) (1/64) (by norm_num)).comp
      (tendsto_rpow_atTop ha)
  have hlimD : Tendsto (fun w:ℝ => D*((w^a)^((A+3)/a)*Real.exp (-(1/64:ℝ)*(w^a)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul D
  filter_upwards [eventually_ge_atTop (1:ℝ),hlimD.eventually (gt_mem_nhds zero_lt_one)] with w hw hsmall
  have hw0 : 0<w := by linarith
  have he : (w^a)^((A+3)/a)=w^(A+3) := by
    rw [←Real.rpow_mul hw0.le]
    congr 1
    field_simp
  change D*((w^a)^((A+3)/a)*Real.exp (-(1/64:ℝ)*(w^a)))<1 at hsmall
  rw [he,Real.rpow_add hw0,show -(1/64:ℝ)*(w^a)=-(w^a)/64 by ring] at hsmall
  have hAw : 0<w^A := Real.rpow_pos_of_pos hw0 A
  rw [Real.rpow_neg hw0.le,←one_div]
  apply (le_div_iff₀ hAw).mpr
  have h3 : w^(3:ℝ)=w^3 := by norm_num
  rw [h3] at hsmall
  nlinarith only [hsmall]

/-- Actual Eq.1963 scale: qX/h has logarithm O(log w w^a2) while log X
is at least log w w^a3, with a2<a3. Under the original upper scale
log X≤2w, the relative error is eventually at most every fixed w^-A.
The parameter W here corresponds to manuscript w, not the interval width. -/
theorem fixedPlane_eq1963_scale {a2 a3 C A : ℝ}
    (ha : a2<a3) (ha3 : 0<a3) (hC : 0<C) (hA : 0<A) :
    ∀ᶠ w : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ X h : ℝ, 1≤X → 0<h → h≤X →
      Real.log w*w^a3≤Real.log X → Real.log X≤2*w →
      Real.log ((q:ℝ)*X/h)≤C*Real.log w*w^a2 →
      |(residueTheta a X-residueTheta a (X-h))/(h/(q.totient:ℝ))-1|≤w^(-A) := by
  obtain ⟨K,hK,hbound⟩ := fixedPlane_interval_relative_error
  have hdom := fixedPlane_exp_domination ha3 hA (show 0<K*64 by positivity)
  filter_upwards [eventually_ge_atTop (4:ℝ),fixedPlane_exponents_eventually ha hC,hdom]
    with w hw hexp hdom'
  intro q _ a ha X h hX hh hhX hlow hhigh hL
  have hw0 : 0<w := by linarith
  have hXp : 0<X := by linarith
  have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hlogw : 1≤Real.log w :=
    (Real.le_log_iff_exp_le hw0).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hl : Real.log ((q:ℝ)*X/h)≤Real.log X/64 := by linarith [hL.trans hexp,hlow]
  have hratio : (q:ℝ)*X/h≤Real.exp (Real.log X/64) :=
    (Real.log_le_iff_le_exp (by positivity)).mp hl
  have hlogq : Real.log (q:ℝ)≤Real.log X/64 := by
    apply (Real.log_le_log hq0 _).trans hl
    apply (le_div_iff₀ hh).mpr
    gcongr
  have hlogX6 : Real.log (X+6)≤Real.log X+Real.log 7 := by
    have hl' := Real.log_le_log (by positivity : 0<X+6) (show X+6≤X*7 by linarith)
    rwa [Real.log_mul hXp.ne' (by norm_num : (7:ℝ)≠0)] at hl'
  have hlog7 : Real.log 7≤6 := by simpa only [show (7:ℝ)-1=6 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<7)
  have hH : modulusHeight q X≤4*w := by
    unfold modulusHeight
    rw [abs_of_nonneg hXp.le]
    linarith
  have hH0 := zero_le_one.trans (modulusHeight_ge_one q X)
  have hwA : w^a3≤Real.log X := by
    have hh' := mul_le_mul_of_nonneg_right hlogw (Real.rpow_nonneg hw0.le a3)
    simpa only [one_mul] using hh'.trans hlow
  have hpower : Real.exp (Real.log X/64)*X^(-(1/32):ℝ)=
      Real.exp (-(Real.log X)/64) := by
    rw [Real.rpow_def_of_pos hXp,←Real.exp_add]
    congr 1
    ring
  calc
    _≤K*(modulusHeight q X)^3*((q:ℝ)*X/h)*X^(-(1/32):ℝ) :=
      hbound q a ha X h hX hh hhX
    _≤K*(4*w)^3*Real.exp (Real.log X/64)*X^(-(1/32):ℝ) := by gcongr
    _=K*64*w^3*Real.exp (-(Real.log X)/64) := by rw [mul_assoc (K*(4*w)^3),hpower]; ring
    _≤K*64*w^3*Real.exp (-(w^a3)/64) := by
      gcongr
    _≤w^(-A) := hdom'

end OAI.Erdos970.Erdos970Dependency.SiegelWalfisz
