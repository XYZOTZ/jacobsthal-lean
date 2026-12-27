import DotJac20261227.Eq1908PrimeCells
import DotJac20261227.Eq1908SelectedCells

namespace DotJac20261227.DayInnerMass1908
open Set Filter
open scoped Topology BigOperators
open OAI.Erdos970
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open DotJac20261227.Eq1908PrimeCells
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

/-- The true inner grid has the much lower cutoff x >= (log w)^4.
The *actual* all-endpoint harmonic prime measure estimate already gives
arbitrary power relative accuracy here. No new prime distribution theorem
or assumption is used. -/
theorem inner_cell_relative {A : ℝ} (hA : 0≤A) :
    ∀ᶠ w : ℝ in atTop, ∀ a b : ℝ, (Real.log w)^4≤a → a≤b →
      w^(-20:ℝ)/2 ≤ (b-a)*Real.log w → b*Real.log w ≤ w →
      |harmonicMass w false true a b-(Real.log b-Real.log a)| ≤
        w^(-A)*(Real.log b-Real.log a) := by
  obtain ⟨c,C,W,hc,hC,hW,habs⟩ := harmonic_prime_measure
  let K : ℝ := A+23
  have hK : 0<K := by dsimp [K]; linarith
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (K/c)),
    eventually_ge_atTop W,eventually_ge_atTop C,eventually_ge_atTop (2:ℝ)] with w hvlarge hwW hwC hw2
  intro a b ha hab hwidth hend
  have hw : 1<w := by linarith
  have hw0 := zero_lt_one.trans hw
  have hL := Real.log_pos hw
  have hv1 : 1≤Real.log w := (le_max_left _ _).trans hvlarge
  have hvK : K/c≤Real.log w := (le_max_right _ _).trans hvlarge
  have ha1 : 1≤a := (one_le_pow₀ hv1 (n:=4)).trans ha
  have ha0 : 0<a := zero_lt_one.trans_le ha1
  have haHalf : 1/2≤a := by linarith
  have hcv : K≤c*Real.log w := by
    simpa only [mul_comm c (Real.log w)] using (div_le_iff₀ hc).mp hvK
  have hvpow : (Real.log w)^3≤(Real.log w)^4 := by
    calc
      _ ≤ (Real.log w)^3*Real.log w := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hv1 (by positivity : 0≤(Real.log w)^3)
      _ = _ := by ring
  have h1 : K^2*Real.log w ≤ c^2*(Real.log w)^4 := calc
    _ ≤ (c*Real.log w)^2*Real.log w :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK.le hcv 2) hL.le
    _ = c^2*(Real.log w)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hvpow (sq_nonneg c)
  have h2 := mul_le_mul_of_nonneg_right
    (h1.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg c))) hL.le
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


open Finset
open DotJac20261227.Eq1908SelectedCells
open DotJac20261227.Eq1916BinTransfer

/-- Arbitrarily many separated actual inner label boxes: their true
prime tuple weight is bounded by the relative cell error raised only to
their common path length, not by the number of labels. -/
theorem inner_actual_boxes_relative {A : ℝ} (hA : 0≤A) :
    ∀ᶠ w : ℝ in atTop, ∀ n : ℕ, ∀ {ι : Type} [DecidableEq ι] (L : Finset ι)
      (a b : ι → Fin n → ℝ),
    (∀ u∈L, ∀ i, (Real.log w)^4≤a u i ∧ a u i≤b u i ∧
        w^(-20:ℝ)/2 ≤ (b u i-a u i)*Real.log w ∧ b u i*Real.log w ≤ w) →
    (∀ u∈L, ∀ u'∈L, u≠u' → ∃ j, b u j≤a u' j ∨ b u' j≤a u j) →
    (∑ f ∈ L.biUnion (fun u => atoms (fun i => actualBin w (a u i) (b u i))),
        1/((∏ i, f i : ℕ):ℝ)) ≤
      (1+w^(-A))^n * ∑ u∈L, ∏ i, (Real.log (b u i)-Real.log (a u i)) := by
  filter_upwards [inner_cell_relative hA,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with w hcell hw hv
  intro n ι inst L a b hgrid hsep
  apply selected_mass_le
  · intro u hu u' hu' hne
    obtain ⟨j,hj⟩ := hsep u hu u' hu' hne
    exact ⟨j,actualBin_disjoint hj⟩
  · exact (Real.rpow_pos_of_pos (by linarith : 0<w) _).le
  · intro u hu i
    obtain ⟨ha,hab,_,_⟩ := hgrid u hu i
    have ha0 : 0<a u i := (zero_lt_one.trans_le (one_le_pow₀ hv (n:=4))).trans_le ha
    exact sub_nonneg.mpr (Real.log_le_log ha0 hab)
  · intro u hu i
    obtain ⟨ha,hab,hh,he⟩ := hgrid u hu i
    rw [actualBin_mass]
    have he' := (abs_le.mp (hcell _ _ ha hab hh he)).2
    linarith

#print axioms inner_actual_boxes_relative

#print axioms inner_cell_relative
end
end DotJac20261227.DayInnerMass1908
