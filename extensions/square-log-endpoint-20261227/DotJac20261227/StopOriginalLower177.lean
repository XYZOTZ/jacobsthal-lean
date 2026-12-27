import DotJac20261227.StopJointLower177
import DotJac20261227.StopSourceUnits177

open Finset Filter
open scoped BigOperators Topology Classical
namespace DotJac20261227.StopOriginalLower177
open StopJointLower177 StopSourceUnits177 StopWeightedM177 StopLiftClasses177
open OAI.Erdos970.EulerWeightedLower
noncomputable section

/-- Original literal lower subsegment count: E and F are determined by
actual a_t and A/Q; all unit/zero hypotheses are derived from retained
signed m = ±dℓ, q' prime factors≥P, and reduced Q<P. The only retained
hypotheses are the precise source geometric scales and common real m band. -/
theorem uniform_original_subsegment_lower {α₂ α₃ C α ε δ : ℝ}
    (hα₂ : 0≤α₂) (hα23 : α₂<α₃) (hC : 0<C)
    (hα : 0<α) (hα1 : α<1) (hε : 0<ε) (hδ : 0<δ) (hδ1 : δ≤1) :
    ∃ P₀ : ℝ,2≤P₀ ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (P Q Y q' : ℕ) (A : ℤ) (a : ℕ→ℤ) (X h L R e B s : ℝ),
      P₀≤(P:ℝ) → 0<Q → Q<P → 0<q' → A.natAbs.Coprime Q →
      (∀ t∈q'.primeFactors,P≤t) →
      0<e → 6*e≤R-L → max R (-L)≤B → 0<B → 0<s → B≤(P:ℝ)^s →
      (P:ℝ)^(α+1)<e → (P:ℝ)^(-(1/100):ℝ)≤e/B →
      1<X → 0<h → h≤X → (P:ℝ)≤X-h →
      (∀ m : ℝ, L < m → m < R → ∀ p : ℝ, X-h < p → p ≤ X →
        (Q:ℝ)≤(A:ℝ)+p*(q':ℝ)*m ∧ (A:ℝ)+p*(q':ℝ)*m≤(Q:ℝ)*(Y:ℝ)) →
      Real.log w*w^α₃≤Real.log X → Real.log X≤2*w →
      Real.log (P:ℝ)≤Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log ((Q*radical Q:ℕ):ℝ)+Real.log (X/h)≤C*Real.log w*w^(α₂+(α₃-α₂)/4) →
      ((1-δ)*(h/(Q:ℝ))*(((1-δ)*(R-L-6*e)/(s*Real.log P))*
        (Real.exp (-Real.eulerMascheroniConstant)*(α-ε))))/Real.log X ≤
      ∑ p∈PrimeNearFull177.primePopulation X h,((actualT Q Y P p q' A a).card:ℝ) := by
  obtain ⟨P₀,hP₀,hjoint⟩ := uniform_actual_joint_lower hα₂ hα23 hC hα hα1 hε hδ hδ1
  refine ⟨P₀,hP₀,?_⟩
  filter_upwards [hjoint] with w hjoint
  intro P Q Y q' A a X h L R e B s hP hQ hQP hq hA hqmin he hI hmax hB hs hBP hlarge hratio hX hh hhX hXP hIcommon hlow hhigh hPscale hQscale
  let E := nonconforming P Q A a
  let F := conforming P Q A a
  have hP1 : 1<(P:ℝ) := by linarith [hP₀.trans hP]
  have hP0 : 0<(P:ℝ) := by linarith
  have hunit (d : ℕ) (hd : d∈supportedIntegers E ⌊(P:ℝ)^α⌋₊)
      (m : ℤ) (hm : m∈signedM L R e d) :
        IsUnit (((q':ℤ)*m:ℤ):ZMod Q) ∧
        (∀ t∈Q.primeFactors,IsUnit (((q':ℤ)*m:ℤ):ZMod t)) ∧
        (∀ t∈E, t ∣ d → (((q':ℤ)*m:ℤ):ZMod t)=0) ∧
        (∀ t∈E, ¬ t ∣ d → IsUnit (((q':ℤ)*m:ℤ):ZMod t)) ∧
        (∀ t∈F,IsUnit (((q':ℤ)*m:ℤ):ZMod t)) := by
    have hdi := mem_Icc.mp (mem_filter.mp hd).1
    have hdpos : 0<d := hdi.1
    have hd0 : 0<(d:ℝ) := by exact_mod_cast hdpos
    have hdP : (d:ℝ)≤(P:ℝ)^α := (Nat.cast_le.mpr hdi.2).trans (Nat.floor_le (Real.rpow_nonneg hP0.le _))
    have hcut : (P:ℝ)<e/(d:ℝ) := by
      apply (lt_div_iff₀ hd0).mpr
      calc
        (P:ℝ)*(d:ℝ)≤(P:ℝ)*(P:ℝ)^α := mul_le_mul_of_nonneg_left hdP hP0.le
        _ = (P:ℝ)^α*(P:ℝ)^(1:ℝ) := by rw [Real.rpow_one,mul_comm]
        _ = (P:ℝ)^(α+1) := by rw [←Real.rpow_add hP0]
        _ < e := hlarge
    exact source_units_from_signedM hQ hQP hq hdpos he hcut hm hqmin (mem_filter.mp hd).2
  exact hjoint E F P Q Y q' A a X h L R e B s hP hQ hq (isUnit_intCast_of_natAbs_coprime hA)
    (fun t ht ↦ nonconforming_spec ht) (fun t ht ↦ conforming_spec ht)
    (fun t ht hlt ↦ small_prime_cover hQ ht hlt) he hI hmax hB hs hBP hlarge hratio hX hh hhX hXP hIcommon hunit hlow hhigh hPscale hQscale

#print axioms uniform_original_subsegment_lower
end
end DotJac20261227.StopOriginalLower177
