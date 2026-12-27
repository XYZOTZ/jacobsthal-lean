import DotJac20261227.Eq1946ActualSchemeMarkedCandidate
import DotJac20261227.CloudRecordProbability177

/-! Complete weighted equivalence between true label-box tuples and the
designated prime/product-of-other-coordinates pair. This also identifies
the original aligned candidate test on the actual primeFactors of p*q. -/
namespace DotJac20261227.Eq1946ActualSchemePairExact
open Finset Real
open scoped BigOperators Classical
open DotJac20261227.Eq1946ActualSchemeBoxTransport DotJac20261227.Eq1946ActualSchemeMarkedTransport
open DotJac20261227.Eq1949CofactorProducts DotJac20261227.Eq1916OriginalLabels
open DotJac20261227.Eq1908OriginalGrid DotJac20261227.Eq1908SelectedCells
open DotJac20261227.DayProductTraceMass170
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopScales177
open DotJac20261227.DaySourceGrid170
noncomputable section
set_option maxHeartbeats 4000000

theorem tuple_product_factors {w D:ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-D*log w)
    {n:ℕ} {u:Word w D n} (hu:StrictAnti u) {f:Fin n→ℕ} (hf:f∈cofactorTuples u):
    (∀i,(f i).Prime) ∧ StrictAnti f ∧ (∏i,f i:ℕ).primeFactors=univ.image f := by
  have hh:=tuple_prime_strictAnti hw (repr u) (fun i=>upper w D (u i)) (fun i j hij=>separated hw hg (hu hij)) hf
  have he:primeProduct (univ.image f)=∏i,f i:=by
    unfold primeProduct
    exact prod_image hh.2.injective.injOn
  refine ⟨hh.1,hh.2,?_⟩
  rw [←he]
  exact Nat.primeFactors_prod (fun p hp=>by obtain ⟨i,_,rfl⟩:=mem_image.mp hp;exact hh.1 i)

theorem split_tuple_inj {w D:ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-D*log w)
    {n:ℕ} {u:Word w D n} (hu:StrictAnti u) (j:Fin n) :
    Set.InjOn (splitTuple j) ↑(cofactorTuples u) := by
  intro f hf g hg' he
  have hz:=congrArg (fun pq:ℕ×ℕ=>pq.1*pq.2) he
  rw [←split_product j f,←split_product j g] at hz
  obtain ⟨_,hfanti,hff⟩:=tuple_product_factors hw hg hu hf
  obtain ⟨_,hganti,hgg⟩:=tuple_product_factors hw hg hu hg'
  exact strictAnti_image_inj hfanti hganti (hff.symm.trans ((congrArg Nat.primeFactors hz).trans hgg))

theorem pair_tuple_weight {n:ℕ} (j:Fin n) (f:Fin n→ℕ) :
    pairWeight (splitTuple j f)=CloudRecordProbability177.tupleWeight f := by
  unfold pairWeight CloudRecordProbability177.tupleWeight
  rw [←split_product,Nat.cast_prod,one_div,←Finset.prod_inv_distrib]
  simp only [one_div]

/-- For any subset of pairs in a genuine independent box, weighted
pullback along its split tuple is exact, with no positional multiplicity. -/
theorem subset_pair_mass_exact {w D:ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-D*log w)
    {n:ℕ} {u:Word w D n} (hu:StrictAnti u) (j:Fin n) (S:Finset (ℕ×ℕ)) (hS:S⊆boxPairs u j) :
    ∑pq∈S,pairWeight pq=∑f∈(cofactorTuples u).filter (fun f=>splitTuple j f∈S),CloudRecordProbability177.tupleWeight f := by
  let F:=(cofactorTuples u).filter (fun f=>splitTuple j f∈S)
  have hI:F.image (splitTuple j)=S:=by
    ext pq
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩:=mem_image.mp h
      exact (mem_filter.mp hf).2
    · intro hp
      have h:=hS hp
      rw [←split_image_exact] at h
      obtain ⟨f,hf,rfl⟩:=mem_image.mp h
      exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,hp⟩,rfl⟩
  change _=∑f∈F,CloudRecordProbability177.tupleWeight f
  calc
    _=∑pq∈F.image (splitTuple j),pairWeight pq:=by rw [hI]
    _=∑f∈F,pairWeight (splitTuple j f):=sum_image ((split_tuple_inj hw hg hu j).mono (filter_subset ..))
    _=_:=sum_congr rfl (fun f _=>pair_tuple_weight j f)
theorem full_pair_mass_exact {w D:ℝ} (hw:1<w) (hg:w^(-20:ℝ)≤w-D*log w)
    {n:ℕ} {u:Word w D n} (hu:StrictAnti u) (j:Fin n) :
    ∑pq∈boxPairs u j,pairWeight pq=∏i,CloudRecordProbability177.pmass (designatedBin u i) := by
  rw [subset_pair_mass_exact hw hg hu j _ Subset.rfl]
  have hF : (cofactorTuples u).filter (fun f=>splitTuple j f∈boxPairs u j)=cofactorTuples u:=by
    apply filter_eq_self.mpr
    intro f hf
    rw [←split_image_exact]
    exact mem_image.mpr ⟨f,hf,rfl⟩
  rw [hF]
  exact CloudRecordProbability177.box_mass (fun i=>designatedBin u i)

/-- Table candidates are tested against the actual prime divisors of
the full p*q denominator, not against fixed hypothetical list indices. -/
def alignedPair (w δ:ℝ) (A:ℕ→ℤ) (T:Finset Fraction) (pq:ℕ×ℕ) : Prop :=
  ∃f∈T,∀p∈(pq.1*pq.2).primeFactors,cs w δ<tag w δ p → agrees A f p

def uncoveredPairs (d lam δ α₁ α₂ α₃ z:ℝ) (A:ℕ→ℕ) {n:ℕ} (u:Word (log z) ((log z)^δ) n)
    (j:Fin n) (T:Finset Fraction) :=
  (markedPairs d lam δ α₁ α₂ α₃ z A u j).filter (fun pq=>¬alignedPair (log z) δ (fun p=>(A p:ℤ)) T pq)

def coveredPairs (d lam δ α₁ α₂ α₃ z:ℝ) (A:ℕ→ℕ) {n:ℕ} (u:Word (log z) ((log z)^δ) n)
    (j:Fin n) (T:Finset Fraction) :=
  (markedPairs d lam δ α₁ α₂ α₃ z A u j).filter (alignedPair (log z) δ (fun p=>(A p:ℤ)) T)

theorem marked_pair_partition (d lam δ α₁ α₂ α₃ z:ℝ) (A:ℕ→ℕ) {n:ℕ} (u:Word (log z) ((log z)^δ) n)
    (j:Fin n) (T:Finset Fraction):
    ∑pq∈markedPairs d lam δ α₁ α₂ α₃ z A u j,pairWeight pq=
      (∑pq∈uncoveredPairs d lam δ α₁ α₂ α₃ z A u j T,pairWeight pq)+
      (∑pq∈coveredPairs d lam δ α₁ α₂ α₃ z A u j T,pairWeight pq) := by
  unfold uncoveredPairs coveredPairs
  rw [add_comm,Finset.sum_filter_add_sum_filter_not]

end
end DotJac20261227.Eq1946ActualSchemePairExact
