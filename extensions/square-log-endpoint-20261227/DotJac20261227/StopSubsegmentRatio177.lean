import DotJac20261227.StopOriginalLower177
import DotJac20261227.StrictPrimeProductUpper177

open Finset Filter
open scoped BigOperators Topology Classical
namespace DotJac20261227.StopSubsegmentRatio177
open StopJointLower177 StopOriginalLower177 StopLiftClasses177
open PrimeNearFull177 OddPrimeProduct177 StrictPrimeProductUpper177
open OAI.Erdos970.Erdos970Dependency.SiegelWalfisz
noncomputable section

/-- Actual subsegment prime count upper from verified modulus-one Eq1963,
with the precise real lower and upper endpoints. -/
theorem uniform_subsegment_count_upper {α₂ α₃ C δ : ℝ}
    (hα₂ : 0≤α₂) (hα : α₂<α₃) (hC : 0<C) (hδ : 0<δ) :
    ∀ᶠ w : ℝ in atTop, ∀ X h : ℝ,
      1<X-h → 0<h → h≤X → Real.log w*w^α₃≤Real.log X → Real.log X≤2*w →
      Real.log (X/h)≤C*Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log X≤(1+δ)*Real.log (X-h) →
      ((primePopulation X h).card:ℝ)≤(1+δ)^2*h/Real.log X := by
  have hα' : α₂+(α₃-α₂)/4<α₃ := by linarith
  have hα₃ : 0<α₃ := by linarith
  have hAP := fixedPlane_eq1963_actual_sum (a2:=α₂+(α₃-α₂)/4) (a3:=α₃) (C:=C) (A:=1) hα' hα₃ hC (by norm_num)
  filter_upwards [hAP,eventually_ge_atTop (max 1 (1/δ))] with w hAP hw
  intro X h hlo hh hhX hlow hhigh hscale hlogwidth
  have hX : 1<X := by linarith
  have hw0 : 0<w := by linarith [(le_max_left 1 (1/δ)).trans hw]
  have hwδ : w^(-1:ℝ)≤δ := by
    rw [Real.rpow_neg hw0.le,Real.rpow_one,←one_div]
    exact (div_le_iff₀ hw0).mpr (by
      have := (div_le_iff₀ hδ).mp ((le_max_right 1 (1/δ)).trans hw)
      nlinarith only [this])
  have hAPbound := hAP 1 (1:ZMod 1) isUnit_one X h hX.le hh hhX hlow hhigh (by simpa using hscale)
  simp only [Nat.totient_one,Nat.cast_one,div_one] at hAPbound
  have hu : primeIntervalLogWeight (1:ZMod 1) X h ≤ (1+δ)*h :=
    (div_le_iff₀ hh).mp (by linarith [(abs_le.mp (hAPbound.trans hwδ)).2])
  have hs : ((primePopulation X h).card:ℝ)*Real.log (X-h) ≤ primeIntervalLogWeight (1:ZMod 1) X h := by
    rw [modulus_one_weight,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro p hp
    exact Real.log_le_log (by linarith : 0<X-h) (mem_filter.mp hp).2.1.le
  have hXlog := Real.log_pos hX
  have hh' := mul_le_mul_of_nonneg_left hlogwidth (Nat.cast_nonneg (primePopulation X h).card)
  have hh'' := mul_le_mul_of_nonneg_left (hs.trans hu) (show 0≤1+δ by linarith)
  apply (le_div_iff₀ hXlog).mpr
  nlinarith only [hh',hh'']

/-- The exact original reference mass Σ Y/(p q') is bounded by the
prime population times J°=Y/((X-h)q'). -/
theorem reference_sum_le_population (Y q' : ℕ) (hq : 0<q') {X h : ℝ} (hlo : 0<X-h) :
    (∑ p∈primePopulation X h,(Y:ℝ)/((p:ℝ)*(q':ℝ)))≤
      ((primePopulation X h).card:ℝ)*((Y:ℝ)/((X-h)*(q':ℝ))) := by
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p hp
  have hq' : (0:ℝ)<q' := by exact_mod_cast hq
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hlo hq')
    (mul_le_mul_of_nonneg_right (mem_filter.mp hp).2.1.le hq'.le)

/-- Genuine .42 normalized lower bound on an actual subsegment. Compared
with the previous .39 lower, this uses the sharp .99 cutoff and rigorous
true integer m→n transfer. All remaining assumptions are literal source
geometry (including common interval and uniform width/height), not any
prime count or arithmetic sieve premise. -/
theorem uniform_original_ratio_lower {α₂ α₃ C : ℝ}
    (hα₂ : 0≤α₂) (hα : α₂<α₃) (hC : 0<C) :
    ∃ P₀ : ℝ,2≤P₀ ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (P Q Y q' : ℕ) (A : ℤ) (a : ℕ→ℤ) (X h L R e B s : ℝ),
      P₀≤(P:ℝ) → P.Prime → 0<Q → Q<P → 0<q' → A.natAbs.Coprime Q →
      (∀ t∈q'.primeFactors,P≤t) →
      0<e → 6*e≤R-L → max R (-L)≤B → 0<B → 0<s → s≤(222/100:ℝ) → B≤(P:ℝ)^s →
      (P:ℝ)^(199/100:ℝ)<e → (P:ℝ)^(-(1/100):ℝ)≤e/B →
      0<h → h≤X → (P:ℝ)≤X-h →
      (1-1/1000:ℝ)*(Q:ℝ)*((Y:ℝ)/((X-h)*(q':ℝ)))≤R-L →
      6*e≤(1/1000:ℝ)*(Q:ℝ)*((Y:ℝ)/((X-h)*(q':ℝ))) →
      (∀ m : ℝ, L < m → m < R → ∀ p : ℝ, X-h < p → p ≤ X →
        (Q:ℝ)≤(A:ℝ)+p*(q':ℝ)*m ∧ (A:ℝ)+p*(q':ℝ)*m≤(Q:ℝ)*(Y:ℝ)) →
      Real.log w*w^α₃≤Real.log X → Real.log X≤2*w →
      Real.log (P:ℝ)≤Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log ((Q*radical Q:ℕ):ℝ)+Real.log (X/h)≤C*Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log X≤(1+1/1000:ℝ)*Real.log (X-h) →
      (42/100:ℝ)*primeBase P*(∑ p∈primePopulation X h,(Y:ℝ)/((p:ℝ)*(q':ℝ)))≤
      ∑ p∈primePopulation X h,((actualT Q Y P p q' A a).card:ℝ) := by
  obtain ⟨P₁,hP₁,hLower⟩ := uniform_original_subsegment_lower hα₂ hα hC (α:=99/100) (ε:=1/1000) (δ:=1/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨P₂,hP₂,hV⟩ := strict_product_upper (δ:=1/1000) (by norm_num)
  let P₀ := max P₁ P₂
  refine ⟨P₀,hP₁.trans (le_max_left _ _),?_⟩
  filter_upwards [hLower,uniform_subsegment_count_upper (δ:=1/1000) hα₂ hα hC (by norm_num)] with w hLower hN
  intro P Q Y q' A a X h L R e B s hP hp hQ hQP hq hA hqmin he hI hmax hB hs hsU hBP hlarge hratio hh hhX hXP hlen helen hIcommon hlow hhigh hPscale hQscale hlogwidth
  have hP1' := hP₁.trans ((le_max_left P₁ P₂).trans hP)
  have hlo : 1<X-h := by linarith
  have hX : 1<X := by linarith
  have hQ' : (0:ℝ)<Q := by exact_mod_cast hQ
  have hq' : (0:ℝ)<q' := by exact_mod_cast hq
  have hPX : 0<Real.log (P:ℝ) := Real.log_pos (by linarith)
  have hLX : 0<Real.log X := Real.log_pos hX
  let J := (Y:ℝ)/((X-h)*(q':ℝ))
  let E := Real.exp (-Real.eulerMascheroniConstant)
  let M := (h*J*E)/(Real.log X*Real.log P)
  have hJ : 0≤J := by dsimp [J]; positivity
  have hE : 0<E := Real.exp_pos _
  have hM : 0≤M := by dsimp [M]; positivity
  have hRpos : 0<radical Q := radical_pos Q
  have hQrad : (1:ℝ)≤((Q*radical Q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hQ hRpos
  have hscale : Real.log (X/h)≤C*Real.log w*w^(α₂+(α₃-α₂)/4) := by
    have := Real.log_nonneg hQrad
    linarith only [hQscale,this]
  have hN' := hN X h hlo hh hhX hlow hhigh hscale hlogwidth
  have hV' := hV P ((le_max_right P₁ P₂).trans hP) hp
  have hRsum : (∑ p∈primePopulation X h,(Y:ℝ)/((p:ℝ)*(q':ℝ)))≤((1+1/1000:ℝ)^2*h/Real.log X)*J := by
    exact (reference_sum_le_population Y q' hq (by linarith)).trans (mul_le_mul_of_nonneg_right hN' hJ)
  have hRef : primeBase P*(∑ p∈primePopulation X h,(Y:ℝ)/((p:ℝ)*(q':ℝ)))≤(1+1/1000:ℝ)^3*M := by
    calc
      _ ≤ ((1+1/1000:ℝ)*E/Real.log P)*(((1+1/1000:ℝ)^2*h/Real.log X)*J) :=
        mul_le_mul hV' hRsum (sum_nonneg (fun _ _ ↦ by positivity)) (by positivity)
      _ = _ := by dsimp [M]; ring
  have hLow := hLower P Q Y q' A a X h L R e B s ((le_max_left P₁ P₂).trans hP) hQ hQP hq hA hqmin he hI hmax hB hs hBP (by norm_num at hlarge ⊢; exact hlarge) hratio hX hh hhX hXP hIcommon hlow hhigh hPscale hQscale
  have hlen' : (1-2/1000:ℝ)*(Q:ℝ)*J≤R-L-6*e := by dsimp [J] at hlen helen ⊢; nlinarith only [hlen,helen]
  have hS : (1/(222/100:ℝ))≤1/s := one_div_le_one_div_of_le hs hsU
  have hLow' : ((1-1/1000:ℝ)^2*(1-2/1000)*(99/100-1/1000)/(222/100))*M≤
      ∑ p∈primePopulation X h,((actualT Q Y P p q' A a).card:ℝ) := by
    refine le_trans ?_ hLow
    calc
      _ = ((1-1/1000:ℝ)*(h/(Q:ℝ))*(((1-1/1000)*( (1-2/1000)*(Q:ℝ)*J)/( (222/100:ℝ)*Real.log P))*(E*(99/100-1/1000))))/Real.log X := by
        dsimp [M]
        field_simp [hQ'.ne',hPX.ne',hLX.ne']
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hLX.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ (1-1/1000:ℝ)*(R-L-6*e)/((222/100:ℝ)*Real.log P) := by gcongr
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos hs hPX) (by gcongr)
  calc
    _≤(42/100:ℝ)*((1+1/1000:ℝ)^3*M) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hRef (by norm_num : 0≤(42/100:ℝ))
    _≤_ := by
      have hnum : (42/100:ℝ)*(1+1/1000)^3≤(1-1/1000)^2*(1-2/1000)*(99/100-1/1000)/(222/100) := by norm_num
      have hstep : (42/100:ℝ)*((1+1/1000)^3*M)≤((1-1/1000)^2*(1-2/1000)*(99/100-1/1000)/(222/100))*M := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hnum hM
      exact hstep.trans hLow'

#print axioms uniform_subsegment_count_upper
#print axioms reference_sum_le_population
#print axioms uniform_original_ratio_lower
end
end DotJac20261227.StopSubsegmentRatio177
