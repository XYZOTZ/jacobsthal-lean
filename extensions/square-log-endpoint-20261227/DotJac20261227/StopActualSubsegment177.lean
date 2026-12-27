import DotJac20261227.StopSubsegmentRatio177
import DotJac20261227.StopSourceGeometry177

open Finset Filter
open scoped BigOperators Topology Classical
namespace DotJac20261227.StopActualSubsegment177
open StopSubsegmentRatio177 StopSourceGeometry177 StopCommonInterval177
open StopLiftClasses177 StopJointLower177 PrimeNearFull177 OddPrimeProduct177

/-- Literal actual .42 lower for subsegments, with the common interval and
trim chosen by formula. The residual hypotheses are only numerical bounds
on the original parameters (1964), (1967), and (1969); no interval existence,
prime-distribution, sieve, or signed mass assumption. -/
theorem uniform_actual_subsegment {α₂ α₃ C : ℝ}
    (hα₂ : 0 ≤ α₂) (hα : α₂ < α₃) (hC : 0 < C) :
    ∃ P₀ : ℝ,2 ≤ P₀ ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (P Q Y q' : ℕ) (A : ℤ) (a : ℕ→ℤ) (X h s : ℝ),
      P₀ ≤ (P:ℝ) → P.Prime → 0 < Q → Q < P → 0 < q' → A.natAbs.Coprime Q →
      (∀ t∈q'.primeFactors,P ≤ t) → 2000 ≤ Y →
      0 < h → h ≤ X → (P:ℝ) ≤ X-h →
      0 < s → s ≤ (222/100:ℝ) →
      (P:ℝ)^2 ≤ (Y:ℝ)/((X-h)*(q':ℝ)) →
      ((Q:ℝ)*(Y:ℝ)+|(A:ℝ)|)/((X-h)*(q':ℝ)) ≤ (P:ℝ)^s →
      ((Q:ℝ)*(Y:ℝ)+|(A:ℝ)|)/((X-h)*(q':ℝ)) ≤
        (Q:ℝ)*((Y:ℝ)/((X-h)*(q':ℝ)))*(P:ℝ)^((1:ℝ)/200) →
      (((Q:ℝ)*(Y:ℝ)+|(A:ℝ)|)/((X-h)*(q':ℝ)))*(h/X) ≤
        (Q:ℝ)*((Y:ℝ)/((X-h)*(q':ℝ)))/4000 →
      8000 < (P:ℝ)^((1:ℝ)/200) →
      Real.log w*w^α₃ ≤ Real.log X → Real.log X ≤ 2*w →
      Real.log (P:ℝ) ≤ Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log ((Q*radical Q:ℕ):ℝ)+Real.log (X/h) ≤ C*Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log X ≤ (1+1/1000:ℝ)*Real.log (X-h) →
      (42/100:ℝ)*primeBase P*(∑ p∈primePopulation X h,(Y:ℝ)/((p:ℝ)*(q':ℝ))) ≤
      ∑ p∈primePopulation X h,((actualT Q Y P p q' A a).card:ℝ) := by
  obtain ⟨P₀,hP₀,hLower⟩ := uniform_original_ratio_lower hα₂ hα hC
  refine ⟨P₀,hP₀,?_⟩
  filter_upwards [hLower] with w hw
  intro P Q Y q' A a X h s hP hp hQ hQP hq hA hqmin hY hh hhX hXP hs hsu hJ hHeight hBbound hwidth hlarge hlow hhigh hPscale hQscale hlogwidth
  let x := X-h
  let J := (Y:ℝ)/(x*(q':ℝ))
  let B := ((Q:ℝ)*(Y:ℝ)+|(A:ℝ)|)/(x*(q':ℝ))
  let e := (Q:ℝ)*J/8000
  let L := lowerCommon Q A q' x h
  let R := upperCommon Q Y A q' x h
  have hP2 : (2:ℝ) ≤ P := hP₀.trans hP
  have hx : 0 < x := by dsimp [x]; linarith
  have hxX : x+h=X := by dsimp [x]; ring
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hq' : (0:ℝ) < q' := by exact_mod_cast hq
  have hY' : (2000:ℝ) ≤ Y := by exact_mod_cast hY
  have hB : 0 < B := by dsimp [B]; positivity
  have hJ' : 0 < J := by dsimp [J]; positivity
  have hQJ := mul_pos hQ' hJ'
  have hLoss := common_loss (Q:=(Q:ℝ)) (Y:=(Y:ℝ)) (A:=(A:ℝ)) (q:=(q':ℝ)) (x:=x) (h:=h)
    hQ' hY' hq' hx hh.le (by rw [hxX]; exact hwidth)
  have hGeom := actual_geometry (P:=(P:ℝ)) (s:=s) (η:=1/1000) hQ' (by linarith) hq' hx hh.le hLoss hHeight
  have hlen : (1-1/1000:ℝ)*(Q:ℝ)*J ≤ R-L := hGeom.1
  have hLR : L ≤ R := by linarith [show 0 ≤ (1-1/1000:ℝ)*(Q:ℝ)*J by positivity]
  have hLheight : |L| ≤ B := common_height hQ'.le (by linarith) hq' hx hh.le le_rfl hLR
  have hRheight : |R| ≤ B := common_height hQ'.le (by linarith) hq' hx hh.le hLR le_rfl
  have hmax : max R (-L) ≤ B := max_le ((le_abs_self R).trans hRheight) ((neg_le_abs L).trans hLheight)
  have htrim := actual_trim (P:=(P:ℝ)) (Q:=(Q:ℝ)) (J:=J) (B:=B)
    (by linarith) (by exact_mod_cast hQ) hJ hB hBbound hlarge
  have he : 0 < e := htrim.1
  have h6 : 6*e ≤ (1/1000:ℝ)*(Q:ℝ)*J := htrim.2.1
  have h6I : 6*e ≤ R-L := by linarith only [h6,hlen,hQJ]
  refine hw P Q Y q' A a X h L R e B s hP hp hQ hQP hq hA hqmin he h6I hmax hB hs hsu hHeight htrim.2.2.1 htrim.2.2.2 hh hhX hXP hlen h6 ?_ hlow hhigh hPscale hQscale hlogwidth
  intro m hm hm' p hp hp'
  exact common_band hq' hx hh.le hp.le (by rw [hxX]; exact hp') hm.le hm'.le

#print axioms uniform_actual_subsegment
end DotJac20261227.StopActualSubsegment177
