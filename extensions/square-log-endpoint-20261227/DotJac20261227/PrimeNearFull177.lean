import DotJac20261227.FixedHalfPlaneEq1963Sum
namespace DotJac20261227.PrimeNearFull177
open Filter Finset
open scoped BigOperators Topology Classical
open OAI.Erdos970.Erdos970Dependency.SiegelWalfisz
noncomputable section

/-- Actual unweighted prime population of a real half-open interval. -/
def primePopulation (X h : ℝ) : Finset ℕ :=
  (range (⌊X⌋₊+1)).filter (fun n : ℕ ↦ X-h<(n:ℝ) ∧ n.Prime)

theorem modulus_one_weight (X h : ℝ) :
    primeIntervalLogWeight (1:ZMod 1) X h = ∑ p∈primePopulation X h, Real.log p := by
  unfold primeIntervalLogWeight primePopulation
  congr 1
  ext p
  simp only [mem_filter]
  have hz : (p:ZMod 1)=1 := Subsingleton.elim _ _
  simp [hz]

/-- Dividing the actual log-weighted prime count by the upper interval
logarithm is valid even when the logarithm varies over the interval. -/
theorem weight_le_count (X h : ℝ) (hX : 1≤X) :
    primeIntervalLogWeight (1:ZMod 1) X h ≤
      ((primePopulation X h).card:ℝ)*Real.log X := by
  rw [modulus_one_weight,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p hp
  have hprime := (mem_filter.mp hp).2.2
  have hpX : p≤⌊X⌋₊ := by
    unfold primePopulation at hp
    have hh := mem_range.mp (mem_filter.mp hp).1
    omega
  have hpX' : (p:ℝ)≤X := (Nat.cast_le.mpr hpX).trans (Nat.floor_le (by linarith))
  exact Real.log_le_log (by exact_mod_cast hprime.pos) hpX'

/-- The actual modulus-one theorem for a near-full interval, with a fixed
63/64 lower exponent. This does NOT require the manuscript's more
restrictive p-segment α₂,α₃ bounds and hence applies to m/d₀ intervals. -/
theorem near_full_interval_error :
    ∃ K : ℝ,0<K ∧ ∀ X h : ℝ, 1≤X → 0<h → h≤X →
      X^(63/64:ℝ)≤h →
      |primeIntervalLogWeight (1:ZMod 1) X h / h-1|≤
        K*(Real.log (X+6))^3*X^(-(1/64):ℝ) := by
  obtain ⟨K,hK,hbound⟩ := fixedPlane_interval_relative_error
  refine ⟨K,hK,?_⟩
  intro X h hX hh hhX hnear
  have hXp : 0<X := by linarith
  have he := hbound 1 (1:ZMod 1) isUnit_one X h hX hh hhX
  rw [fixedPlane_theta_interval_identity (1:ZMod 1) X h hh.le hhX] at he
  have hb : |primeIntervalLogWeight (1:ZMod 1) X h / h-1|≤
      K*(Real.log (X+6))^3*(X/h)*X^(-(1/32):ℝ) := by
    simpa [modulusHeight,abs_of_nonneg hXp.le] using he
  have hpow : X^(1/64:ℝ)*X^(63/64:ℝ)=X := by
    rw [←Real.rpow_add hXp,show (1/64:ℝ)+63/64=1 by norm_num,Real.rpow_one]
  have hratio : X/h≤X^(1/64:ℝ) := by
    apply (div_le_iff₀ hh).mpr
    calc
      X = X^(1/64:ℝ)*X^(63/64:ℝ) := hpow.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hnear (Real.rpow_nonneg hXp.le _)
  have hlog : 0≤Real.log (X+6) := Real.log_nonneg (by linarith)
  calc
    _ ≤ K*(Real.log (X+6))^3*(X/h)*X^(-(1/32):ℝ) := hb
    _ ≤ K*(Real.log (X+6))^3*X^(1/64:ℝ)*X^(-(1/32):ℝ) := by gcongr
    _ = _ := by rw [mul_assoc,←Real.rpow_add hXp]; norm_num

/-- The concrete error tends uniformly to zero, rather than relying on an
unquantified 'relative PNT' premise. -/
theorem near_full_error_vanishes (K ε : ℝ) (hK : 0<K) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop,
      K*(Real.log (X+6))^3*X^(-(1/64):ℝ)≤ε := by
  have hlim : Tendsto (fun u : ℝ ↦ u^(3:ℝ)*Real.exp (-(1/64:ℝ)*u))
      atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (1/64) (by norm_num)
  have hloglim := hlim.comp Real.tendsto_log_atTop
  have hscaled : Tendsto (fun X : ℝ ↦
      8*K*((Real.log X)^(3:ℝ)*Real.exp (-(1/64:ℝ)*Real.log X))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using hloglim.const_mul (8*K)
  filter_upwards [eventually_ge_atTop (Real.exp 6),hscaled.eventually (gt_mem_nhds hε)]
    with X hX hsmall
  have hXp : 0<X := (Real.exp_pos _).trans_le hX
  have hlog6 : 6≤Real.log X := (Real.le_log_iff_exp_le hXp).mpr hX
  have hX1 : 1≤X := by
    have he := Real.one_le_exp (by norm_num : (0:ℝ)≤6)
    exact he.trans hX
  have hlog0 : 0≤Real.log X := by linarith
  have hlogX6 : Real.log (X+6)≤Real.log X+Real.log 7 := by
    have hl := Real.log_le_log (by positivity : 0<X+6) (show X+6≤X*7 by linarith)
    rwa [Real.log_mul hXp.ne' (by norm_num : (7:ℝ)≠0)] at hl
  have hlog7 : Real.log 7≤6 := by
    simpa only [show (7:ℝ)-1=6 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<7)
  have hlogX6' : Real.log (X+6)≤2*Real.log X := by linarith
  have hlogX6nonneg : 0≤Real.log (X+6) := Real.log_nonneg (by linarith)
  change 8*K*((Real.log X)^(3:ℝ)*Real.exp (-(1/64:ℝ)*Real.log X))<ε at hsmall
  have he : (Real.log X)^(3:ℝ)=(Real.log X)^3 := by norm_num
  rw [he] at hsmall
  calc
    _ ≤ K*(2*Real.log X)^3*X^(-(1/64):ℝ) := by gcongr
    _ = 8*K*((Real.log X)^3*Real.exp (-(1/64:ℝ)*Real.log X)) := by
      rw [Real.rpow_def_of_pos hXp,show Real.log X*(-(1/64):ℝ)=-(1/64:ℝ)*Real.log X by ring]
      ring
    _ ≤ _ := hsmall.le

/-- Uniform actual count lower bound for all near-full real intervals as
X→∞, suitable for the new η=1/v deletion in (A25)--(A26). -/
theorem near_full_prime_count (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℝ, 0<h → h≤X → X^(63/64:ℝ)≤h →
      (1-ε)*h/Real.log X ≤ ((primePopulation X h).card:ℝ) := by
  obtain ⟨K,hK,hAP⟩ := near_full_interval_error
  filter_upwards [eventually_ge_atTop (2:ℝ),near_full_error_vanishes K ε hK hε]
    with X hX hsmall
  intro h hh hhX hnear
  have hErr := (hAP X h (by linarith) hh hhX hnear).trans hsmall
  have hL : 0<Real.log X := Real.log_pos (by linarith)
  have hweight := weight_le_count X h (by linarith)
  have hratio := (abs_le.mp hErr).1
  have hlow : 1-ε≤primeIntervalLogWeight (1:ZMod 1) X h /h := by linarith
  have hlow' := (le_div_iff₀ hh).mp hlow
  exact (div_le_iff₀ hL).mpr (hlow'.trans hweight)

#print axioms modulus_one_weight
#print axioms weight_le_count
#print axioms near_full_interval_error
#print axioms near_full_error_vanishes
#print axioms near_full_prime_count

end
end DotJac20261227.PrimeNearFull177

