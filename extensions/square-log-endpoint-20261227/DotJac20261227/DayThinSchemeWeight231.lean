import DotJac20261227.DayThinActualFamily231
import DotJac20261227.DayThinGrouping231

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayThinSchemeWeight231
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946ActualSchemeTests
open DotJac20261227.Eq1946ActualSchemeEquiv DotJac20261227.Eq1944Integrated
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinObservationBridge231
open DotJac20261227.DayThinObservables231 DotJac20261227.DayThinCanonicalWalk230
open DotJac20261227.DayThinGrouping231 DotJac20261227.DayThinTestingLeaves230
noncomputable section
open Classical

/-- Original (1931) on the actual selected retained lists used by
Z_m and the W test, not just arbitrary abstract grouped columns. -/
theorem actual_sPrime_bound {δ:ℝ} (hδ:0 < δ) (hδ':δ < 1):
    ∀ᶠ w:ℝ in atTop,∀ (R lam:ℝ) (e₀:Bool) (L:LayerSample w),
      (∀i,L i⊆testP w δ)→
      (∀(i:Fin (height w)) (z:ℤ),∑p∈(L i).filter (fun p=>⌊log (x w p)⌋=z),Δ w p/(p:ℝ) ≤ 3)→
      ∀n ≤ height w,sPrime w (GAt w δ R lam e₀ L n) ≤ w^16 := by
  filter_upwards [actual_grouping_budget hδ hδ',
      DotJac20261227.DayThinRates230.actual_x_bounds hδ,eventually_gt_atTop (1:ℝ)] with w hG hx hw
  intro R lam e₀ L hL hQ n hn
  have hf (p : Coord L):(-1:ℤ) ≤ ⌊log (x w (value L p))⌋ ∧
      ⌊log (x w (value L p))⌋ ≤ (⌈log w⌉₊:ℤ):=
    floor_logx_bounds hw hδ'.le _ (hx _ (support_test L w δ hL p)).2.1
      (hx _ (support_test L w δ hL p)).2.2
  let F:Finset (Fin n → Coord L):=(columns L w hf n hn (isW w δ R lam e₀ false)).family
  have hF:∀f∈F,StrictMono f ∧ ∀i,f i∈layer L (Fin.castLE hn i):=by
    intro f h
    obtain ⟨hW,hS⟩:=(mem_columns L w hf hn _ f).mp h
    exact ⟨numList_strict L f (isW_decreasing w δ R lam e₀ false _ hW),fun i=>mem_filter.mpr ⟨mem_univ _,hS i⟩⟩
  have hbound:=hG L hL hQ n hn F hF
  have hfamily:F.image (numList L)=GAt w δ R lam e₀ L n:=(Wfamily_eq e₀ L hf hn).1
  unfold sPrime
  rw [←hfamily,sum_image (DayThinObservationBridge231.numList_injective L).injOn]
  apply le_trans _ hbound
  apply sum_le_sum
  intro f hf'
  obtain ⟨hW,_⟩:=(mem_columns L w hf hn _ f).mp hf'
  obtain ⟨r,b,C,e,hp,_⟩:=hW
  have hp':=actual_walk_iff.mpr hp
  have hweight:=mass_from_pathWeight hp' 1
  unfold DotJac20261227.DayOuterModel170.mass at hweight
  simp only [one_mul] at hweight
  have hmono:StrictMono f:=(hF f hf').1
  calc
    _= (∏p∈(numList L f).toFinset,Δ w p/(p:ℝ)):=by
      rw [←hweight,prod_div_distrib]
      change (∏p∈(numList L f).toFinset,Δ w p)*(1/(∏p∈(numList L f).toFinset,(p:ℝ)))=_
      ring
    _=∏p∈col f,Δ w (value L p)/(value L p:ℝ):=(product_eq L f (fun p=>Δ w p/(p:ℝ))).symm
    _=∏i,Δ w (value L (f i))/(value L (f i):ℝ):=by unfold col;exact prod_image (hmono.injective.injOn)
    _≤_:=le_rfl

/-- The exact predecessor family for every literal H_{m,t,b} test,
including the extra row membership on which the real conditional
second moment depends. -/
theorem Hfamily_eq {w δ R lam:ℝ} (e₀:Bool) (L:LayerSample w)
    (hf:∀p : Coord L,(-1:ℤ) ≤ ⌊log (x w (value L p))⌋ ∧
      ⌊log (x w (value L p))⌋ ≤ (⌈log w⌉₊:ℤ)) {n:ℕ} (hn:n ≤ height w) (t:ℕ):
    ((columns L w hf n hn (canExtend w δ R lam e₀ t)).family.image (numList L))=
      (GAt w δ R lam e₀ L n).filter (fun I=>t∈row w δ R lam e₀ I) := by
  ext I
  rw [column_image_exact,mem_filter,mem_GAt]
  constructor
  · rintro ⟨hcan,hsel⟩
    obtain ⟨hlen,hs⟩:=hsel
    have hcan':=hcan
    obtain ⟨r,b,C,e,hp,_,_,ht,_,_⟩:=hcan'
    exact ⟨⟨hlen,⟨r,b,C,e,hp⟩,(picked_iff_selected L hn hlen).mpr ⟨hlen,hs⟩⟩,
      mem_filter.mpr ⟨ht,hcan⟩⟩
  · rintro ⟨⟨hlen,_,hs⟩,hrow⟩
    exact ⟨(mem_filter.mp hrow).2,(picked_iff_selected L hn hlen).mp hs⟩

#print axioms actual_sPrime_bound
#print axioms Hfamily_eq
end
end DotJac20261227.DayThinSchemeWeight231
