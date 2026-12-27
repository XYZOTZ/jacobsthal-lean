import DotJac20261227.DayThinPassing231
import DotJac20261227.Eq1946ActualSchemeDetection

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayThinQualifyMeasure231
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinPassing231
open DotJac20261227.DayThinPrefixLaw231 DotJac20261227.DayThinQualification231
open DotJac20261227.DayThinQualificationTiny231 DotJac20261227.DayBernoulli231
open DotJac20261227.Eq1946ActualSchemeFinite (height testP Δ x)
open DotJac20261227.Eq1946ActualSchemeDetection (qualifies)
noncomputable section
open Classical

/-- The (1930) Bernoulli group statistic is precisely the original
selected-prime group weight of that actual layer, not a proxy event. -/
theorem actual_group_value {w δ:ℝ} (S:Selection w) (hS:S⊆population w δ) (i:LayerIx w) (z:ℤ):
    (∑p∈(layerSample w δ S i).filter (fun p=>⌊log (x w p)⌋=z),Δ w p/(p:ℝ))=
    ∑a∈S,groupValue w i z a := by
  let F:Finset ℕ:=(layerSample w δ S i).filter (fun p=>⌊log (x w p)⌋=z)
  let g:ℕ → LayerIx w×ℕ:=fun p=>(i,p)
  have hset:F.image g=S.filter (fun a=>a.1=i ∧ ⌊log (x w a.2)⌋=z):=by
    ext a
    constructor
    · intro ha
      obtain ⟨p,hp,rfl⟩:=mem_image.mp ha
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2,rfl,(mem_filter.mp hp).2⟩
    · intro ha
      obtain ⟨hs,hi,hz⟩:=mem_filter.mp ha
      have hp:a.2∈testP w δ:=(mem_product.mp (hS hs)).2
      refine mem_image.mpr ⟨a.2,mem_filter.mpr ⟨mem_filter.mpr ⟨hp,?_⟩,hz⟩,?_⟩
      · rcases a with ⟨j,p⟩;dsimp only at hi;subst j;exact hs
      · exact Prod.ext hi.symm rfl
  unfold groupValue
  have hg:Function.Injective g:=fun p q hp=>congrArg Prod.snd hp
  have hh: (∑a∈S,if a.1=i ∧ ⌊log (x w a.2)⌋=z then Δ w a.2/(a.2:ℝ) else 0)=
      ∑p∈F,Δ w p/(p:ℝ):=by
    rw [←sum_filter,←hset,sum_image hg.injOn]
  exact hh.symm

/-- Exact qualification complement under the true actual sample law.
The previously proved uniform exponentially small bound applies to
precisely this event; it is at most w^-61. -/
theorem actual_bad_qualification {δ:ℝ} (hδ:0 < δ) (hδ':δ < 1):
    ∀ᶠ w:ℝ in atTop,
      (∑S∈(omega w δ).filter (fun S=>¬qualifies w δ (layerSample w δ S)),probability w δ S)  ≤  w^(-61:ℝ) := by
  filter_upwards [actual_qualification_tiny hδ hδ'] with w h
  have hset:(omega w δ).filter (fun S=>¬qualifies w δ (layerSample w δ S))=
      (omega w δ).filter (fun S=>∃(i:LayerIx w) (z:ℤ),3 < ∑a∈S,groupValue w i z a):=by
    ext S
    constructor
    · intro hS0
      obtain ⟨hS,hbad⟩:=mem_filter.mp hS0
      refine mem_filter.mpr ⟨hS,?_⟩
      unfold qualifies at hbad
      have hsub:∀i,layerSample w δ S i⊆testP w δ:=layerSample_subset w δ S
      have hneg : ¬∀(i:LayerIx w) (z:ℤ),∑p∈(layerSample w δ S i).filter (fun p=>⌊log (x w p)⌋=z),Δ w p/(p:ℝ) ≤ 3 := fun hgood=>hbad ⟨hsub,hgood⟩
      push Not at hneg
      obtain ⟨i,z,hab⟩:=hneg
      exact ⟨i,z,hab.trans_eq (actual_group_value S (mem_powerset.mp hS) i z)⟩
    · intro hS0
      obtain ⟨hS,i,z,hbad⟩:=mem_filter.mp hS0
      refine mem_filter.mpr ⟨hS,fun h=>?_⟩
      have hg:=h.2 i z
      have hg' := (actual_group_value S (mem_powerset.mp hS) i z).symm.trans_le hg
      exact not_le_of_gt hbad hg'
  rw [hset]
  exact h

#print axioms actual_group_value
#print axioms actual_bad_qualification
end
end DotJac20261227.DayThinQualifyMeasure231
