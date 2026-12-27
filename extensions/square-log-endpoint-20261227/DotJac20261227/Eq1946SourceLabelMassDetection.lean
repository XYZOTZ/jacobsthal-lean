import DotJac20261227.Eq1946SourceLabelMass
import DotJac20261227.DaySchemeSelection1953

/-! Exact common-scheme argument from the genuine per-scheme rare event
of Lemma232 to the bad actual inner count in Lemma231, and the final
reciprocal weight across the finite rational labels of each cofactor.
The sole detection input is Lemma231's pointwise true report probability,
not an independent model or an assumed small bad-prime population. -/
namespace DotJac20261227.Eq1946SourceLabelMassDetection
open Finset
open DotJac20261227.Eq1946SourceLabelMass DotJac20261227.DaySchemeSelection1953
open DotJac20261227.Eq1946SmallPrimeBad
open scoped BigOperators Classical
noncomputable section

/-- True finite measure: if every genuinely bad p is detected with
qualified probability ≥w^-60, but every fixed qualified scheme reports
at most half w^-150 of the original bin, bad p have fraction ≤w^-90. -/
theorem detected_bad_rate {S : Type*} [DecidableEq S] (P B : Finset ℕ) (Schemes : Finset S)
    (μ : S  →  ℝ) (qual : S  →  Prop) (report : ℕ → S → Prop) (w : ℝ) (hw : 0<w) (hB : B⊆P)
    (hμ : ∀s∈Schemes,0≤μ s) (hm : ∑s∈Schemes,μ s=1)
    (hdet : ∀p∈B,1/w^60≤∑s∈Schemes.filter (fun s=>qual s ∧ report p s),μ s)
    (hrare : ∀s∈Schemes,qual s → (((P.filter fun p=>report p s).card:ℝ)/(P.card:ℝ))≤1/(2*w^150)) :
    (B.card:ℝ)/(P.card:ℝ)≤1/w^90 := by
  by_cases hP : P.Nonempty
  · have hp : 0<P.card := card_pos.mpr hP
    have hpc : 0<(P.card:ℝ) := by exact_mod_cast hp
    by_contra! hh
    have hBig : (B.card:ℝ)>(P.card:ℝ)/w^90 := by
      have h := (lt_div_iff₀ hpc).mp hh
      simpa only [div_mul_eq_mul_div,one_mul] using h
    have hb : 0<B.card := by
      exact_mod_cast ((by positivity : 0<(P.card:ℝ)/w^90).trans hBig)
    obtain ⟨s,hs,hq,hr⟩:=common_qualified_scheme B Schemes μ qual report hμ hm (by positivity : 0<1/w^60) hb hdet
    let U:=P.filter (fun p=>report p s)
    have hsub : B.filter (fun p=>report p s)⊆U := fun p hp=>mem_filter.mpr ⟨hB (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    have hcard : (((B.filter fun p=>report p s).card):ℝ)≤U.card := by exact_mod_cast card_le_card hsub
    have hc : (U.card:ℝ)≥(B.card:ℝ)/(2*w^60) := by
      calc
        _ = (1/w^60)*(B.card:ℝ)/2 := by ring
        _ ≤ _ := hr.trans hcard
    exact common_scheme_contradiction P B U w hw hp hBig hc (hrare s hs hq)
  · have hPe:=not_nonempty_iff_eq_empty.mp hP
    have hBe : B=∅ := by simpa [hPe] using hB
    simp [hBe,hPe]
    positivity

/-- The same result in the original bin's harmonic mass, without a
uniform p^-1 approximation. -/
theorem detected_bad_harmonic {S : Type*} [DecidableEq S] (P B : Finset ℕ) (Schemes : Finset S)
    (μ : S  →  ℝ) (qual : S  →  Prop) (report : ℕ → S → Prop) (w R η : ℝ) (hw : 0<w) (hR : 0<R)
    (hη : 0≤η) (hη1 : η≤1) (hB : B⊆P) (hbin : ∀p∈P,R<(p:ℝ)∧(p:ℝ)≤(1+η)*R)
    (hμ : ∀s∈Schemes,0≤μ s) (hm : ∑s∈Schemes,μ s=1)
    (hdet : ∀p∈B,1/w^60≤∑s∈Schemes.filter (fun s=>qual s ∧ report p s),μ s)
    (hrare : ∀s∈Schemes,qual s → (((P.filter fun p=>report p s).card:ℝ)/(P.card:ℝ))≤1/(2*w^150)) :
    ∑p∈B,1/(p:ℝ)≤2/w^90*(∑p∈P,1/(p:ℝ)) := by
  have hfrac:=detected_bad_rate P B Schemes μ qual report w hw hB hμ hm hdet hrare
  refine (harmonic_bad_from_ratio P B hB R η (1/w^90) hR hη (by positivity) hbin hfrac).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Actual rational-table multiplicity at most w^67 and label-specific
bad-prime mass at most 2w^-90 produce the full w^-23 harmonic loss;
no independence between a cofactor and its labels is assumed. -/
theorem detected_table_harmonic {I : Type*} [DecidableEq I] (P Q : Finset ℕ)
    (L : ℕ → Finset I) (B : ℕ → I → Finset ℕ) (w : ℝ) (hw : 0<w)
    (hL : ∀q∈Q,((L q).card:ℝ)≤w^67)
    (hB : ∀q∈Q,∀i∈L q,∑p∈B q i,1/(p:ℝ)≤2/w^90*(∑p∈P,1/(p:ℝ))) :
    ∑q∈Q,(1/(q:ℝ))*(∑p∈(L q).biUnion (B q),1/(p:ℝ))≤
      2/w^23*(∑p∈P,1/(p:ℝ))*(∑q∈Q,1/(q:ℝ)) := by
  have h:=label_harmonic_union P Q L B (2/w^90) (w^67) (by positivity) (by positivity) hL hB
  rw [show w^67*(2/w^90)=2/w^23 by rw [show w^90=w^67*w^23 by rw [←pow_add]];field_simp] at h
  exact h

end
end DotJac20261227.Eq1946SourceLabelMassDetection