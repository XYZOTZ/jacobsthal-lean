import DotJac20261227.Eq1946ActualSchemeBoxTransport
import DotJac20261227.CloudRecordProbability177

/-! Exact sub-coordinate marginals of a finite weighted prime box. This
moves the already verified large-segment suppression bound to all selected
prime coordinates, without an independence premise for reached states. -/
namespace DotJac20261227.Eq1946ActualSchemeRecordProjection
open Finset
open scoped BigOperators Classical
open DotJac20261227.CloudRecordProbability177
noncomputable section
set_option maxHeartbeats 4000000

def fixedFiber {n k:ℕ} (B:Fin n→Finset ℕ) (e:Fin k↪Fin n) (g:Fin k→ℕ) : Finset (Fin n→ℕ) :=
  (Fintype.piFinset B).filter (fun f=>(fun j=>f (e j))=g)

def pullback {n k:ℕ} (B:Fin n→Finset ℕ) (e:Fin k↪Fin n) (T:Finset (Fin k→ℕ)) :=
  (Fintype.piFinset B).filter (fun f=>(fun j=>f (e j))∈T)

def complementMass {n k:ℕ} (B:Fin n→Finset ℕ) (e:Fin k↪Fin n) :=
  ∏ i∈(univ:Finset (Fin n))\(univ.map e),pmass (B i)

theorem complement_nonneg {n k:ℕ} (B:Fin n→Finset ℕ) (e:Fin k↪Fin n) :
    0≤complementMass B e := prod_nonneg (fun _ _=>pmass_nonneg _)

theorem full_mass_split {n k:ℕ} (B:Fin n→Finset ℕ) (e:Fin k↪Fin n):
    (∏ i,pmass (B i))=complementMass B e*(∏j,pmass (B (e j))) := by
  unfold complementMass
  rw [←Finset.prod_map (s:=univ) (e:=e) (f:=fun i=>pmass (B i))]
  exact (Finset.prod_sdiff (subset_univ (univ.map e))).symm

theorem fixed_fiber_mass {n k:ℕ} (B:Fin n→Finset ℕ) (e:Fin k↪Fin n) (g:Fin k→ℕ)
    (hg:g∈Fintype.piFinset (fun j=>B (e j))) :
    ∑f∈fixedFiber B e g,tupleWeight f=complementMass B e*tupleWeight g := by
  let C (i:Fin n) := if h:∃ j,e j=i then {g (Classical.choose h)} else B i
  have hCsel (j:Fin k):C (e j)={g j} := by
    unfold C
    rw [dite_eq_left (show ∃ l,e l=e j from ⟨j,rfl⟩)]
    congr 2
    exact e.injective (Classical.choose_spec (show ∃l,e l=e j from ⟨j,rfl⟩))
  have hCsub (i:Fin n):C i⊆B i := by
    by_cases hi:∃j,e j=i
    · obtain ⟨j,rfl⟩:=hi
      rw [hCsel]
      exact singleton_subset_iff.mpr (Fintype.mem_piFinset.mp hg j)
    · simp [C,hi]
  have hbox:fixedFiber B e g=Fintype.piFinset C := by
    ext f
    rw [fixedFiber,mem_filter,Fintype.mem_piFinset,Fintype.mem_piFinset]
    constructor
    · rintro ⟨hf,he⟩ i
      by_cases hi:∃j,e j=i
      · obtain ⟨j,rfl⟩:=hi
        rw [hCsel,mem_singleton]
        exact congrFun he j
      · simpa only [C,dite_eq_right hi] using hf i
    · intro hf
      refine ⟨fun i=>hCsub i (hf i),funext fun j=>?_⟩
      have hh:=hf (e j)
      rwa [hCsel,mem_singleton] at hh
  rw [hbox,box_mass]
  let I:Finset (Fin n):=univ.map e
  have hProd: (∏i,pmass (C i))=(∏i∈univ\I,pmass (C i))*(∏i∈I,pmass (C i)):=
    (Finset.prod_sdiff (subset_univ I)).symm
  rw [hProd]
  congr 1
  · unfold complementMass
    apply prod_congr rfl
    intro i hi
    have hn:¬∃j,e j=i:=by
      rintro ⟨j,rfl⟩
      exact (mem_sdiff.mp hi).2 (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
    simp [C,hn]
  · unfold I tupleWeight
    rw [prod_map]
    apply prod_congr rfl
    intro j _
    rw [hCsel]
    simp [pmass]

theorem pullback_mass_eq {n k:ℕ} (B:Fin n→Finset ℕ) (e:Fin k↪Fin n) (T:Finset (Fin k→ℕ))
    (hT:T⊆Fintype.piFinset (fun j=>B (e j))) :
    ∑f∈pullback B e T,tupleWeight f=complementMass B e*(∑g∈T,tupleWeight g) := by
  have heq:pullback B e T=T.biUnion (fixedFiber B e) := by
    ext f
    simp only [pullback,fixedFiber,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨hf,hg⟩
      exact ⟨_,hg,hf,rfl⟩
    · rintro ⟨g,hg,hf,he⟩
      exact ⟨hf,he.symm ▸ hg⟩
  have hdis:∀g∈T,∀h∈T,g≠h→Disjoint (fixedFiber B e g) (fixedFiber B e h) := by
    intro g _ h _ hne
    apply disjoint_left.mpr
    intro f hfg hfh
    exact hne ((mem_filter.mp hfg).2.symm.trans (mem_filter.mp hfh).2)
  rw [heq,sum_biUnion hdis,mul_sum]
  exact sum_congr rfl (fun g hg=>fixed_fiber_mass B e g (hT hg))

/-- A genuine sub-box event with small relative reciprocal mass has
the same relative mass when projected back to the complete prime box. -/
theorem pullback_mass_le {n k:ℕ} (B:Fin n→Finset ℕ) (e:Fin k↪Fin n) (T:Finset (Fin k→ℕ))
    (hT:T⊆Fintype.piFinset (fun j=>B (e j))) (ε:ℝ)
    (hsmall:∑g∈T,tupleWeight g≤ε*(∏j,pmass (B (e j)))) :
    ∑f∈pullback B e T,tupleWeight f≤ε*(∏i,pmass (B i)) := by
  rw [pullback_mass_eq B e T hT,full_mass_split B e]
  calc
    _≤complementMass B e*(ε*(∏j,pmass (B (e j)))):=mul_le_mul_of_nonneg_left hsmall (complement_nonneg B e)
    _=_:=by ring

end
end DotJac20261227.Eq1946ActualSchemeRecordProjection
