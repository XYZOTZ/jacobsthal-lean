import DotJac20261227.DayThinNextExpectation231
import DotJac20261227.DayBernoulliPartition231

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayThinPrefixLaw231
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinNextExpectation231
open DotJac20261227.DayThinQualification231 DotJac20261227.DayBernoulli231
open DotJac20261227.DayBernoulliPartition231
open DotJac20261227.Eq1946ActualSchemeFinite (height testP Δ)
noncomputable section
open Classical

abbrev LayerIx (w:ℝ):=Fin (height w)

def population (w δ:ℝ):Selection w := (univ:Finset (LayerIx w))×ˢtestP w δ
def prob (w:ℝ) (a:LayerIx w×ℕ):ℝ := (Δ w a.2)⁻¹

def past (w δ:ℝ) (i:LayerIx w):Selection w:= (population w δ).filter fun a=>a.1.val < i.val

def future (w δ:ℝ) (i:LayerIx w):Selection w:= (population w δ).filter fun a=>i.val < a.1.val

def tagged {w:ℝ} (i:LayerIx w) (P:Finset ℕ):Selection w:=P.image (fun p=>(i,p))

lemma mem_tagged {w:ℝ} {i:LayerIx w} {P:Finset ℕ} {a:LayerIx w×ℕ}:
    a∈tagged i P ↔ a.1=i ∧ a.2∈P:=by
  rcases a with ⟨j,p⟩
  simp only [tagged,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨q,hq,rfl,rfl⟩;exact ⟨rfl,hq⟩
  · rintro ⟨rfl,hp⟩;exact ⟨p,hp,rfl,rfl⟩

lemma tagged_inj {w:ℝ} (i:LayerIx w):Function.Injective (tagged i):=by
  intro P Q h
  ext p
  have he:=congrArg (fun S:Selection w=>(i,p)∈S) h
  simpa only [mem_tagged,true_and,eq_self] using iff_of_eq he

lemma actual_partition {w δ:ℝ} (i:LayerIx w):
    Disjoint (past w δ i) (tagged i (testP w δ)) ∧
    Disjoint (past w δ i ∪ tagged i (testP w δ)) (future w δ i) ∧
    (past w δ i∪tagged i (testP w δ))∪future w δ i=population w δ := by
  refine ⟨?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro a ha hb
    exact lt_irrefl i.val ((mem_tagged.mp hb).1 ▸ (mem_filter.mp ha).2)
  · apply disjoint_left.mpr
    intro a ha hb
    have ht: i.val < a.1.val:=(mem_filter.mp hb).2
    rcases mem_union.mp ha with hp|hm
    · exact lt_asymm (mem_filter.mp hp).2 ht
    · rw [(mem_tagged.mp hm).1] at ht
      exact lt_irrefl _ ht
  · ext a
    simp only [mem_union,past,future,mem_filter,mem_tagged]
    have hC:a∈population w δ ↔ a.2∈testP w δ:=by unfold population; simp
    rw [hC]
    constructor
    · tauto
    · intro hp
      rcases lt_trichotomy a.1.val i.val with hlt|he|hgt
      · exact Or.inl (Or.inl ⟨hp,hlt⟩)
      · exact Or.inl (Or.inr ⟨Fin.ext he,hp⟩)
      · exact Or.inr ⟨hp,hgt⟩

lemma tagged_powerset {w:ℝ} (i:LayerIx w) (P:Finset ℕ):
    (tagged i P).powerset=P.powerset.image (tagged i):=by
  ext A
  constructor
  · intro hA
    have hsub:=mem_powerset.mp hA
    let B:=A.image Prod.snd
    have hB:B⊆P:=by
      intro p hp
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hp
      exact (mem_tagged.mp (hsub ha)).2
    have he:tagged i B=A:=by
      ext a
      rw [mem_tagged]
      constructor
      · rintro ⟨hi,hp⟩
        obtain ⟨b,hb,he⟩:=mem_image.mp hp
        have hbi: b.1=i:=(mem_tagged.mp (hsub hb)).1
        have hab:b=a:=Prod.ext (hbi.trans hi.symm) he
        rwa [←hab]
      · intro ha
        exact ⟨(mem_tagged.mp (hsub ha)).1,mem_image_of_mem _ ha⟩
    exact mem_image.mpr ⟨B,mem_powerset.mpr hB,he⟩
  · rintro hA
    obtain ⟨B,hB,rfl⟩:=mem_image.mp hA
    exact mem_powerset.mpr (image_subset_image (mem_powerset.mp hB))

lemma weight_tagged {w:ℝ} (i:LayerIx w) (P S:Finset ℕ):
    weight (tagged i P) (prob w) (tagged i S)=weight P (fun p=>(Δ w p)⁻¹) S := by
  have he:tagged i P\tagged i S=tagged i (P\S):=by
    ext a
    simp only [mem_sdiff,mem_tagged]
    tauto
  have hinj:Function.Injective (fun p:ℕ=>(i,p)):=fun p q h=>congrArg Prod.snd h
  unfold weight
  rw [he]
  unfold tagged
  rw [prod_image hinj.injOn,prod_image hinj.injOn]
  rfl

/-- Exact source prefix law for the moving full layer-prime sample.
This is a conditional integral identity over a real finite independent
sample; all later coordinates are rigorously normalized away. -/
theorem actual_prefix_integral {w δ:ℝ} (i:LayerIx w) (F:Selection w→Selection w→ℝ):
    (∑S∈(population w δ).powerset,weight (population w δ) (prob w) S*
      F (S∩past w δ i) (S∩tagged i (testP w δ)))=
      ∑A∈(past w δ i).powerset,weight (past w δ i) (prob w) A*
        (∑B∈(testP w δ).powerset,weight (testP w δ) (fun p=>(Δ w p)⁻¹) B*F A (tagged i B)) := by
  obtain ⟨hd,ht,he⟩:=actual_partition (δ:=δ) i
  have hh:=marginal_split (past w δ i) (tagged i (testP w δ)) (future w δ i) hd ht (prob w) F
  change (∑S∈((past w δ i∪tagged i (testP w δ))∪future w δ i).powerset,_)=_ at hh
  rw [he] at hh
  rw [hh]
  apply sum_congr rfl
  intro A _
  congr 1
  rw [tagged_powerset,sum_image (tagged_inj i).injOn]
  simp_rw [weight_tagged]

lemma layerSample_past {w δ:ℝ} (S:Selection w) (i j:LayerIx w) (h:j.val < i.val):
    layerSample w δ (S∩past w δ i) j=layerSample w δ S j:=by
  ext p
  simp only [layerSample,past,mem_filter,mem_inter]
  have he: (j,p)∈population w δ ↔ p∈testP w δ:=by unfold population;simp
  rw [he]
  tauto

lemma layerSample_now {w δ:ℝ} (S:Selection w) (i:LayerIx w):
    (S∩tagged i (testP w δ)).image Prod.snd=layerSample w δ S i:=by
  ext p
  simp only [mem_image,mem_inter,mem_tagged,layerSample,mem_filter]
  constructor
  · rintro ⟨a,⟨ha,hi,hp⟩,rfl⟩
    rcases a with ⟨j,q⟩
    dsimp only at hi hp
    subst j
    exact ⟨hp,ha⟩
  · rintro ⟨hp,hs⟩
    exact ⟨(i,p),⟨hs,rfl,hp⟩,rfl⟩

lemma tagged_snd {w:ℝ} (i:LayerIx w) (S:Finset ℕ):
    (tagged i S).image Prod.snd=S:=by
  rw [tagged,image_image]
  exact image_id

lemma layer_replace_match {w δ:ℝ} (S:Selection w) (i j:LayerIx w) (h:j.val ≤ i.val):
    replaceLayer (layerSample w δ (S∩past w δ i)) i ((S∩tagged i (testP w δ)).image Prod.snd) j=
      layerSample w δ S j:=by
  by_cases hji:j=i
  · subst j
    unfold replaceLayer
    rw [ite_eq_left rfl,layerSample_now]
  · unfold replaceLayer
    rw [ite_eq_right hji]
    exact layerSample_past S i j (lt_of_le_of_ne h (fun hh=>hji (Fin.ext hh)))

/-- A statistic that depends only on the actual sampled layers through i
has exactly the past-conditioned finite next-layer integral. -/
theorem actual_layer_integral {w δ:ℝ} (i:LayerIx w) (F:LayerSample w→ℝ)
    (hF:∀L L':LayerSample w,(∀j:LayerIx w,j.val ≤ i.val→L j=L' j)→F L=F L'):
    (∑S∈(population w δ).powerset,weight (population w δ) (prob w) S*F (layerSample w δ S))=
      ∑A∈(past w δ i).powerset,weight (past w δ i) (prob w) A*
        (∑B∈(testP w δ).powerset,weight (testP w δ) (fun p=>(Δ w p)⁻¹) B*
          F (replaceLayer (layerSample w δ A) i B)) := by
  let F' (A B:Selection w):= F (replaceLayer (layerSample w δ A) i (B.image Prod.snd))
  have hh:=actual_prefix_integral (δ:=δ) i F'
  calc
    _=∑S∈(population w δ).powerset,weight (population w δ) (prob w) S*
      F' (S∩past w δ i) (S∩tagged i (testP w δ)):=by
      apply sum_congr rfl
      intro S hS
      congr 1
      symm
      exact hF _ _ (fun j hj=>layer_replace_match S i j hj)
    _=_:=by rw [hh];simp only [F',tagged_snd]

theorem population_eq_choices (w δ:ℝ): population w δ = DotJac20261227.DayThinQualification231.choices w δ := rfl
theorem prob_eq_rate (w:ℝ): prob w = DotJac20261227.DayThinQualification231.selectionRate w := rfl

#print axioms actual_partition
#print axioms weight_tagged
#print axioms actual_prefix_integral
#print axioms actual_layer_integral
end
end DotJac20261227.DayThinPrefixLaw231
