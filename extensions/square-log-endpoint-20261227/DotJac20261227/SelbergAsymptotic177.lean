import DotJac20261227.SelbergSharpWeight177
import DotJac20261227.SelbergNormalization177
import DotJac20261227.SieveScale177

open Finset Filter
open scoped BigOperators Topology Classical
namespace DotJac20261227.SelbergAsymptotic177
open OddPrimeProduct177 OddPrimeMertens177 SelbergSharpWeight177 SelbergNormalization177 SieveScale177
open OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.NumberTheoryLean.SelbergOptimization
open OAI.Erdos970.ErdosPrimeInputs.MertensStrong
noncomputable section

theorem strict_product_lower {δ : ℝ} (hδ : 0<δ) (_hδ1 : δ<1) :
    ∃ X₀ : ℝ, 2≤X₀ ∧ ∀ P : ℕ, X₀≤(P:ℝ) →
      (1-δ)*Real.exp (-Real.eulerMascheroniConstant)/Real.log (P:ℝ)≤primeBase P := by
  obtain ⟨c,C,x₀,hc,hC,hx₀,hbound⟩ := prime_product_strong
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))
  have hdec : Tendsto (fun x : ℝ ↦ Real.exp (-c*Real.sqrt (Real.log x))) atTop (𝓝 0) := by
    convert ht using 1
    funext x
    simp only [Function.comp_apply,neg_mul]
  have hs : Tendsto (fun x : ℝ ↦ C*Real.exp (-c*Real.sqrt (Real.log x))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdec.const_mul C
  obtain ⟨x₁,hx₁⟩ := eventually_atTop.mp (hs.eventually (gt_mem_nhds hδ))
  refine ⟨max x₀ x₁,hx₀.trans (le_max_left _ _),?_⟩
  intro P hP
  have hx2 : (2:ℝ)≤P := hx₀.trans ((le_max_left _ _).trans hP)
  have hl : 0<Real.log (P:ℝ) := Real.log_pos (by linarith)
  have hErr := (hbound P ((le_max_left _ _).trans hP)).trans
    (hx₁ P ((le_max_right _ _).trans hP)).le
  have hratio : 1-δ≤primeProduct P/(Real.exp (-Real.eulerMascheroniConstant)/Real.log (P:ℝ)) := by
    linarith [(abs_le.mp hErr).1]
  have hmul := (le_div_iff₀ (div_pos (Real.exp_pos _) hl)).mp hratio
  exact (show (1-δ)*Real.exp (-Real.eulerMascheroniConstant)/Real.log (P:ℝ)≤primeProduct P by
    rw [mul_div_assoc]; exact hmul).trans (actual_primeProduct_le P)

/-- Actual unweighted interval survivor upper bound, uniform in J≥P² and
all forbidden residues. Both optimized error and full normalization have
been proved in the same pinned library. No analytic sieve black box. -/
theorem uniform_upper_budget {b δ : ℝ} (hb : 0<b) (hb1 : b<1) (hδ : 0<δ) (hδ1 : δ<1) :
    ∃ P₀ : ℝ, ∀ P J : ℕ, P₀≤(P:ℝ) → P^2≤J → ∀ residue : ℕ→ℕ,
      ((LargePrimeDeletion.cutoffSurvivors J (P-1) residue).card:ℝ)≤
        (1/(b*(1-δ)*Real.exp (-Real.eulerMascheroniConstant))+δ)*(J:ℝ)*primeBase P := by
  obtain ⟨C,X₀,hC,hX₀,hsharp⟩ := cutoffSurvivors_le_sharp_error
  obtain ⟨Y₀,hY₀,hM⟩ := strict_product_lower hδ hδ1
  let E := Real.exp (-Real.eulerMascheroniConstant)
  have hE : 0<E := Real.exp_pos _
  let a : ℝ := (1-b)/2
  have ha : 0<a := by dsimp [a]; linarith
  have htR := (tendsto_rpow_atTop hb).eventually_ge_atTop (X₀+1)
  have htA := (tendsto_rpow_atTop (show 0<1-b by linarith)).eventually_ge_atTop (C^2/(δ*((1-δ)*E)))
  have hF : ∀ᶠ x : ℝ in atTop, Y₀≤x ∧ 1<Real.log x ∧ X₀+1≤x^b ∧
      C^2/(δ*((1-δ)*E))≤x^(1-b) ∧ (Real.log x)^2+2≤x^a := by
    filter_upwards [eventually_ge_atTop Y₀,Real.tendsto_log_atTop.eventually_ge_atTop (2:ℝ),htR,htA,log_sq_add_two_eventually ha] with x hy hl hr hA hsq
    exact ⟨hy,by linarith,hr,hA,hsq⟩
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.mp hF
  refine ⟨P₀,?_⟩
  intro P J hP hJ residue
  obtain ⟨hPY,hlog1,hRbig,hA,hsq⟩ := hP₀ (P:ℝ) hP
  have hP2 : (2:ℝ)≤P := hY₀.trans hPY
  have hP0 : 0<(P:ℝ) := by linarith
  have hP1 : (1:ℝ)<P := by linarith
  let R := ⌊(P:ℝ)^b⌋₊
  have hpowpos : 0<(P:ℝ)^b := Real.rpow_pos_of_pos hP0 _
  have hRle : (R:ℝ)≤(P:ℝ)^b := Nat.floor_le hpowpos.le
  have hRplus : (P:ℝ)^b<(R:ℝ)+1 := Nat.lt_floor_add_one _
  have hRX : X₀≤(R:ℝ) := by linarith
  have hR2 : (2:ℝ)≤R := hX₀.trans hRX
  have hRpos : 0<(R:ℝ) := by linarith
  have hRltP : (R:ℝ)<P := hRle.trans_lt (by
    calc
      (P:ℝ)^b < (P:ℝ)^(1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt hP1 hb1
      _ = _ := Real.rpow_one _)
  have hRz : R≤P-1 := by
    have hh : R<P := by exact_mod_cast hRltP
    omega
  have hlogP : 0<Real.log (P:ℝ) := by linarith
  have hlogR : 0≤Real.log (R:ℝ) := Real.log_nonneg (by linarith)
  have hlogle : Real.log (R:ℝ)≤Real.log (P:ℝ) := Real.log_le_log hRpos hRltP.le
  have hG : b*Real.log (P:ℝ)≤cutoffNormalization (P-1) R := by
    have hlog := Real.log_le_log hpowpos hRplus.le
    rw [Real.log_rpow hP0] at hlog
    have hH : Real.log ((R:ℝ)+1)≤(harmonic R:ℝ) := by
      simpa only [Nat.cast_add,Nat.cast_one] using log_add_one_le_harmonic R
    exact hlog.trans (hH.trans (harmonic_le_cutoffNormalization hRz))

  have hV := hM P hPY
  change (1-δ)*E/Real.log (P:ℝ)≤primeBase P at hV
  have hVmul := (div_le_iff₀ hlogP).mp hV

  have hGinv : 1/cutoffNormalization (P-1) R≤(1/(b*(1-δ)*E))*primeBase P := by
    calc
      _ ≤ 1/(b*Real.log (P:ℝ)) := one_div_le_one_div_of_le (mul_pos hb hlogP) hG
      _ ≤ _ := by
        apply (div_le_iff₀ (mul_pos hb hlogP)).mpr
        have hm := mul_le_mul_of_nonneg_left hVmul (show 0≤b/(b*(1-δ)*E) by positivity)
        have he : b/(b*(1-δ)*E)*((1-δ)*E)=1 := by field_simp [hb.ne',sub_ne_zero.mpr (ne_of_gt hδ1),hE.ne']
        rw [he] at hm
        convert hm using 1; ring
  have hJreal : (P:ℝ)^2≤(J:ℝ) := by exact_mod_cast hJ
  have hJ0 : 0≤(J:ℝ) := by positivity
  have hlogA : Real.log (P:ℝ)≤(P:ℝ)^a := by nlinarith only [hsq,sq_nonneg (Real.log (P:ℝ)-1)]
  have hlogcube : (Real.log (P:ℝ))^3≤(P:ℝ)^(1-b) := by
    calc
      _ ≤ (P:ℝ)^a*(P:ℝ)^a := by
        have hm := mul_le_mul (show (Real.log (P:ℝ))^2≤(P:ℝ)^a by linarith) hlogA hlogP.le (by positivity : 0≤(P:ℝ)^a)
        nlinarith only [hm]
      _ = _ := by rw [←Real.rpow_add hP0]; congr 1; dsimp [a]; ring
  have hdelta : C^2≤δ*((1-δ)*E)*(P:ℝ)^(1-b) := by
    have hh := (div_le_iff₀ (by positivity : 0<δ*((1-δ)*E))).mp hA
    convert hh using 1; ring
  have hErr1 : (C*(R:ℝ)*Real.log (R:ℝ))^2*Real.log (P:ℝ)≤C^2*(P:ℝ)^(1+b) := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hRle hC.le) hlogle hlogR (by positivity : 0≤C*(P:ℝ)^b)
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0≤C*(R:ℝ)*Real.log (R:ℝ)) hmul 2) hlogP.le
    refine hh.trans ?_
    calc
      _ = C^2*((P:ℝ)^b)^2*(Real.log (P:ℝ))^3 := by ring
      _ ≤ C^2*((P:ℝ)^b)^2*(P:ℝ)^(1-b) := mul_le_mul_of_nonneg_left hlogcube (by positivity)
      _ = _ := by
        have hpw : ((P:ℝ)^b)^2=(P:ℝ)^(b*(2:ℝ)) := by
          rw [←Real.rpow_natCast,←Real.rpow_mul hP0.le]
          norm_num
        rw [hpw]
        rw [mul_assoc,←Real.rpow_add hP0]
        congr 2
        ring
  have hErr2 : C^2*(P:ℝ)^(1+b)≤δ*((1-δ)*E)*(P:ℝ)^2 := by
    calc
      _ ≤ δ*((1-δ)*E)*(P:ℝ)^(1-b)*(P:ℝ)^(1+b) := mul_le_mul_of_nonneg_right hdelta (by positivity)
      _ = _ := by
        rw [mul_assoc (δ*((1-δ)*E)),←Real.rpow_add hP0,show 1-b+(1+b)=2 by ring]
        norm_num
  have hErr : (C*(R:ℝ)*Real.log (R:ℝ))^2≤δ*(J:ℝ)*primeBase P := by
    have hweighted : (C*(R:ℝ)*Real.log (R:ℝ))^2*Real.log (P:ℝ)≤
        (δ*(J:ℝ)*primeBase P)*Real.log (P:ℝ) := by
      calc
        _ ≤ δ*((1-δ)*E)*(P:ℝ)^2 := hErr1.trans hErr2
        _ ≤ δ*((1-δ)*E)*(J:ℝ) := mul_le_mul_of_nonneg_left hJreal (by positivity)
        _ ≤ _ := by
          have hm := mul_le_mul_of_nonneg_left hVmul (show 0≤δ*(J:ℝ) by positivity)
          convert hm using 1 <;> ring
    by_contra! hn
    exact (not_lt_of_ge hweighted) (mul_lt_mul_of_pos_right hn hlogP)
  have hactual := hsharp R hRX J (P-1) residue
  refine hactual.trans ?_
  have hmain := mul_le_mul_of_nonneg_left hGinv hJ0
  have hmain' : (J:ℝ)/cutoffNormalization (P-1) R≤(1/(b*(1-δ)*E))*(J:ℝ)*primeBase P := by
    convert hmain using 1 <;> ring
  nlinarith only [hmain',hErr]

#print axioms strict_product_lower
#print axioms uniform_upper_budget
end
end DotJac20261227.SelbergAsymptotic177







