import OAI.NumberTheory.Jacobsthal.Primes.HighPrimeRemoval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace DotJac20261227.Eq1908PrimeCells
open Set Filter
open scoped Topology
open OAI.Erdos970
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
noncomputable section

/-- Actual integral mass (log u differences) of each interior or end cell is
at least one half w^-21, with the paper's exact exponent-coordinate width. -/
theorem cell_reference_min {w a b : ℝ} (hw : 1<w) (ha : 0<a) (hab : a≤b)
    (hwidth : w^(-20:ℝ)/2 ≤ (b-a)*Real.log w) (hend : b*Real.log w ≤ w) :
    w^(-21:ℝ)/2 ≤ Real.log b-Real.log a := by
  have hb := ha.trans_le hab
  have hw0 := zero_lt_one.trans hw
  have hl := Real.log_pos hw
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hlog
  have hI : 0 ≤ Real.log b-Real.log a := sub_nonneg.mpr (Real.log_le_log ha hab)
  have ht := mul_le_mul_of_nonneg_right hlog hb.le
  simp only [sub_mul, div_mul_cancel₀ _ hb.ne',one_mul] at ht
  have h_lo : b-a ≤ (Real.log b-Real.log a)*b := by linarith
  have h0 : w^(-20:ℝ)/2 ≤ (Real.log b-Real.log a)*w := by
    calc
      _ ≤ _ := hwidth
      _ ≤ _ := mul_le_mul_of_nonneg_right h_lo hl.le
      _ = (Real.log b-Real.log a)*(b*Real.log w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hend hI
  have he : w^(-21:ℝ)*w=w^(-20:ℝ) := by
    calc
      _ = w^(-21:ℝ)*w^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hw0]; norm_num
  apply (mul_le_mul_iff_left₀ hw0).mp
  nlinarith only [he,h0]

/-- The exact uniform single-cell relative-error version of (1908), for
every fixed requested power. No PNT premise: uses the actual pinned
all-endpoints prime harmonic measure theorem. -/
theorem actual_cell_relative {δ : ℝ} (hδ : 0<δ) {A : ℝ} (hA : 0≤A) :
    ∀ᶠ w : ℝ in atTop, ∀ a b : ℝ, w^δ≤a → a≤b →
      w^(-20:ℝ)/2 ≤ (b-a)*Real.log w → b*Real.log w ≤ w →
      |harmonicMass w false true a b-(Real.log b-Real.log a)| ≤
        w^(-A)*(Real.log b-Real.log a) := by
  obtain ⟨c,C,W,hc,hC,hW,habs⟩ := harmonic_prime_measure
  let K : ℝ := A+23
  have hK : 0<K := by dsimp [K]; linarith
  have hko : 0 < (c/K)^2 := by positivity
  have hsmall := (isLittleO_log_rpow_atTop hδ).bound hko
  filter_upwards [hsmall,eventually_ge_atTop W,eventually_ge_atTop C,eventually_ge_atTop (2:ℝ)] with w hp hwW hwC hw2
  intro a b ha hab hwidth hend
  have hw : 1<w := by linarith
  have hw0 := zero_lt_one.trans hw
  have hL := Real.log_pos hw
  have hpow := Real.rpow_pos_of_pos hw0 δ
  have ha0 := hpow.trans_le ha
  have haHalf : 1/2≤a := by linarith [Real.one_le_rpow hw.le hδ.le]
  have hp' : Real.log w ≤ (c/K)^2*w^δ := by
    simpa only [Real.norm_eq_abs,abs_of_pos hpow,abs_of_pos hL] using hp
  have h1 : K^2*Real.log w ≤ c^2*w^δ := calc
    _ ≤ K^2*((c/K)^2*w^δ) := mul_le_mul_of_nonneg_left hp' (sq_nonneg _)
    _ = _ := by field_simp
  have h2 := mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg c))) hL.le
  have hlpos : 0 ≤ a*Real.log w := mul_nonneg ha0.le hL.le
  have hsq : (K*Real.log w)^2 ≤ (c*Real.sqrt (a*Real.log w))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hlpos]
    nlinarith only [h2]
  have hs : K*Real.log w ≤ c*Real.sqrt (a*Real.log w) :=
    (sq_le_sq₀ (mul_nonneg hK.le hL.le) (mul_nonneg hc.le (Real.sqrt_nonneg _))).mp hsq
  have he : Real.exp (-c*Real.sqrt (a*Real.log w)) ≤ w^(-K) := by
    rw [Real.rpow_def_of_pos hw0]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3 := (habs w hwW a b haHalf hab false true).trans
    (mul_le_mul hwC he (Real.exp_pos _).le hw0.le)
  have hre : w*w^(-K) = w^(-A)*w^(-21:ℝ)*w⁻¹ := by
    rw [←Real.rpow_neg_one w,←Real.rpow_add hw0,←Real.rpow_add hw0]
    conv_lhs => lhs; rw [←Real.rpow_one w]
    rw [←Real.rpow_add hw0]
    congr 1
    dsimp [K]
    ring
  rw [hre] at h3
  have hi : w⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) hw2
  refine h3.trans ?_
  calc
    _ ≤ (w^(-A)*w^(-21:ℝ))*((2:ℝ)⁻¹) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = w^(-A)*(w^(-21:ℝ)/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cell_reference_min hw ha0 hab hwidth hend) (by positivity)

end
end DotJac20261227.Eq1908PrimeCells
