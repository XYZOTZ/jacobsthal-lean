import DotJac20261227.Eq1946ActualSchemePairExact
import DotJac20261227.DayRichLineFull1953
import DotJac20261227.Eq1946EffectiveSource

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayFinalCandidateAggregate1948
open OAI.Erdos970
open ErdosInverseAlignment ErdosInverseStructured ErdosVarianceSmallModel
open DotJac20261227.Eq1946ActualSchemeBoxTransport DotJac20261227.Eq1946ActualSchemePairExact
open DotJac20261227.Eq1946EffectiveSource
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopScales177
open DotJac20261227.DaySourceGrid170 DotJac20261227.DayRichLineFull1953
open DotJac20261227.MorningStopCertifiedPath177
noncomputable section
open Classical

def candidateTable (w δ:ℝ) (Y:ℕ) (T:Finset ℚ):Finset Fraction :=
  (T.image (fun r=>(r.num,r.den))).filter (admissible w (cs w δ) Y)


-- Source table and first exceptions use exactly the reduced-rational
-- incidence predicate of (1953), shared by the rich-line contradiction.
def nonstructuredBad (w R S Z:ℝ) (P:Finset ℕ) (a:ℕ→ℕ) (B:Finset (ℕ×ℕ)) :=
  B.filter (fun pq=>Nonstructured P (fun t=>(a t:ℤ)) S R Z (threshold w) pq.1 pq.2)

def heightBad (w δ R Z:ℝ) (a:ℕ→ℕ) (B:Finset (ℕ×ℕ)) (r:ℚ) :=
  B.filter (fun pq=>aligns (fun t=>(a t:ℤ)) r pq.1 ∧
    ((r.den*qE a r pq.2 :ℕ):ℝ)≤R*Z^10 ∧
    w^(cs w δ)<totalScale R (H a r pq.2:ℝ) (C0 a r pq.2:ℝ))

def uncovered (w δ:ℝ) (a:ℕ→ℕ) (B:Finset (ℕ×ℕ)) (T:Finset Fraction) :=
  B.filter (fun pq=>¬alignedPair w δ (fun t=>(a t:ℤ)) T pq)

lemma nonnegative_pair (pq:ℕ×ℕ):0≤pairWeight pq:=by unfold pairWeight;positivity

lemma pair_weight_product (p q:ℕ):pairWeight (p,q)=(1/(p:ℝ))*(1/(q:ℝ)):=by
  unfold pairWeight
  simp only [Nat.cast_mul,one_div,mul_inv_rev,mul_comm]

/-- Exact weighted Fubini on an arbitrary subset of the literal
independent source pair box. No comparison of cardinal measure with
reciprocal measure is needed here. -/
theorem pair_fibre_sum (P Q:Finset ℕ) (B:Finset (ℕ×ℕ)) (hB:B⊆P×ˢQ):
    ∑pq∈B,pairWeight pq=∑q∈Q,(1/(q:ℝ))*(∑p∈P.filter (fun p=>(p,q)∈B),1/(p:ℝ)):=by
  let f:=fun pq:ℕ×ℕ=>if pq∈B then pairWeight pq else 0
  have he:∑pq∈B,pairWeight pq=∑pq∈P×ˢQ,f pq:=by
    calc
      _=∑pq∈B,f pq:=sum_congr rfl (fun pq hp=>by simp [f,hp])
      _=_:=sum_subset hB (fun pq _ hp=>by simp [f,hp])
  rw [he,sum_product,sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [mul_sum,sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h:(p,q)∈B
  · simp [f,h,pair_weight_product,mul_comm]
  · simp [f,h]

theorem full_pair_fibre_sum (P Q:Finset ℕ):
    ∑pq∈P×ˢQ,pairWeight pq=(∑q∈Q,1/(q:ℝ))*(∑p∈P,1/(p:ℝ)):=by
  rw [pair_fibre_sum P Q (P×ˢQ) Subset.rfl,Finset.sum_mul]
  apply sum_congr rfl
  intro q hq
  rw [show P.filter (fun p=>(p,q)∈P×ˢQ)=P from by ext p;simp [hq]]

lemma sum_union_bound (S T:Finset (ℕ×ℕ)):
    ∑x∈S∪T,pairWeight x≤(∑x∈S,pairWeight x)+(∑x∈T,pairWeight x):=by
  have he:S∪T=S∪(T\S):=by ext x;simp
  rw [he,sum_union (disjoint_left.mpr fun x hx hxs=> (mem_sdiff.mp hxs).2 hx)]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (sdiff_subset ..) (fun x _ _=>nonnegative_pair x))

/-- Final finite candidate table transport. The only inputs are the
already established first nonstructured weight bound and each true
fixed-fraction high-height fibre bound. If the true effective height is
small, the corresponding genuine reduced fraction is admissible and
aligns every large factor. The table does not depend on selected p,q. -/
theorem actual_candidate_aggregate (w δ R S Z:ℝ) (Y:ℕ) (a:ℕ→ℕ)
    (P Q:Finset ℕ) (B:Finset (ℕ×ℕ)) (hB:B⊆P×ˢQ) (hw:2≤w)
    (hfirst:∑pq∈nonstructuredBad w R S Z P a B,pairWeight pq≤1/w^6*(∑pq∈P×ˢQ,pairWeight pq))
    (hcard:((sourceRationalList P (fun t=>(a t:ℤ)) S R Z (threshold w)).card:ℝ)≤w^67)
    (hhigh:∀r∈sourceRationalList P (fun t=>(a t:ℤ)) S R Z (threshold w),∀q∈Q,
      ∑p∈P.filter (fun p=>(p,q)∈heightBad w δ R Z a B r),1/(p:ℝ)≤
       (2/w^90)*(∑p∈P,1/(p:ℝ)))
    (hsmall:∀pq∈B,∀r∈sourceRationalList P (fun t=>(a t:ℤ)) S R Z (threshold w),
       aligns (fun t=>(a t:ℤ)) r pq.1 →
       totalScale R (H a r pq.2:ℝ) (C0 a r pq.2:ℝ)≤w^(cs w δ) →
       admissible w (cs w δ) Y (r.num,r.den) ∧
       ∀t∈(pq.1*pq.2).primeFactors,cs w δ<tag w δ t→agrees (fun t=>(a t:ℤ)) (r.num,r.den) t):
    let T:=sourceRationalList P (fun t=>(a t:ℤ)) S R Z (threshold w)
    let T':=candidateTable w δ Y T
    (T'.card:ℝ)≤w^67 ∧
      (∀f∈T',admissible w (cs w δ) Y f) ∧
      ∑pq∈uncovered w δ a B T',pairWeight pq≤
        (1/w^6+2/w^23)*(∑pq∈P×ˢQ,pairWeight pq):=by
  dsimp only
  let T:=sourceRationalList P (fun t=>(a t:ℤ)) S R Z (threshold w)
  let T':=candidateTable w δ Y T
  let F:=nonstructuredBad w R S Z P a B
  let G:=T.biUnion (heightBad w δ R Z a B)
  let W:=∑pq∈P×ˢQ,pairWeight pq
  have hw0:0<w:=by linarith
  have hTcard:(T'.card:ℝ)≤(T.card:ℝ):=by
    exact_mod_cast (card_filter_le ..).trans card_image_le
  have hTallow:∀f∈T',admissible w (cs w δ) Y f:=fun f hf=>(mem_filter.mp hf).2
  refine ⟨hTcard.trans hcard,hTallow,?_⟩
  have hUn:uncovered w δ a B T'⊆F∪G:=by
    intro pq hpq
    obtain ⟨hBpq,hun⟩:=mem_filter.mp hpq
    by_cases hnon:Nonstructured P (fun t=>(a t:ℤ)) S R Z (threshold w) pq.1 pq.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hBpq,hnon⟩)
    unfold Nonstructured at hnon
    obtain ⟨r,hr,ha,hD⟩:=not_not.mp hnon
    by_cases hH:totalScale R (H a r pq.2:ℝ) (C0 a r pq.2:ℝ)≤w^(cs w δ)
    · obtain ⟨hA,hall⟩:=hsmall pq hBpq r hr ha hH
      have hf:(r.num,r.den)∈T':=mem_filter.mpr ⟨mem_image.mpr ⟨r,hr,rfl⟩,hA⟩
      exact False.elim (hun ⟨(r.num,r.den),hf,hall⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hBpq,ha,hD,lt_of_not_ge hH⟩⟩)
  have hW:0≤W:=sum_nonneg fun x _=>nonnegative_pair x
  have hG:∑pq∈G,pairWeight pq≤(2/w^23)*W:=by
    calc
      _≤∑r∈T,∑pq∈heightBad w δ R Z a B r,pairWeight pq:=
        sum_biUnion_nonneg T (heightBad w δ R Z a B) pairWeight nonnegative_pair
      _≤∑r∈T,(2/w^90)*W:=by
        apply sum_le_sum
        intro r hr
        have hsub:heightBad w δ R Z a B r⊆P×ˢQ:=(filter_subset ..).trans hB
        rw [pair_fibre_sum P Q (heightBad w δ R Z a B r) hsub,show W=∑pq∈P×ˢQ,pairWeight pq from rfl,full_pair_fibre_sum,mul_left_comm (2/w^90),Finset.sum_mul]
        apply sum_le_sum
        intro q hq
        exact mul_le_mul_of_nonneg_left (hhigh r hr q hq) (by positivity)
      _=(T.card:ℝ)*((2/w^90)*W):=by simp
      _≤w^67*((2/w^90)*W):=mul_le_mul_of_nonneg_right hcard (by positivity)
      _=(2/w^23)*W:=by rw [show w^90=w^67*w^23 by rw [←pow_add]];field_simp [hw0.ne']
  have hsum:∑pq∈uncovered w δ a B T',pairWeight pq≤(∑pq∈F,pairWeight pq)+(∑pq∈G,pairWeight pq):=
    (sum_le_sum_of_subset_of_nonneg hUn (fun x _ _=>nonnegative_pair x)).trans (sum_union_bound F G)
  calc
    _≤_:=hsum
    _≤1/w^6*W+2/w^23*W:=add_le_add hfirst hG
    _=_:=by unfold W;ring

#print axioms candidateTable
#print axioms pair_fibre_sum
#print axioms full_pair_fibre_sum
#print axioms actual_candidate_aggregate
end
end DotJac20261227.DayFinalCandidateAggregate1948