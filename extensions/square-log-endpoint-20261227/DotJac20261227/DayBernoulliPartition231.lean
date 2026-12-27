import DotJac20261227.DayBernoulli231

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayBernoulliPartition231
open DotJac20261227.DayBernoulli231
noncomputable section
open Classical
variable {I:Type*} [DecidableEq I]

/-- Splitting the literal Bernoulli universe into disjoint parts gives
factorization of every single sample weight, including both the chosen
and the unchosen coordinates. -/
theorem split_weight (P Q A B:Finset I) (hPQ:Disjoint P Q) (hA:A⊆P) (hB:B⊆Q) (θ:I→ℝ):
    weight (P∪Q) θ (A∪B)=weight P θ A*weight Q θ B := by
  have hAB:=hPQ.mono hA hB
  have hdiff : (P∪Q)\(A∪B)=(P\A)∪(Q\B) := by
    ext i
    simp only [mem_sdiff,mem_union]
    have h₀:¬(i∈P∧i∈Q):=fun ⟨hp,hq⟩=>disjoint_left.mp hPQ hp hq
    have h₁:i∈A→i∈P:=fun h=>hA h
    have h₂:i∈B→i∈Q:=fun h=>hB h
    tauto
  have hd:=hPQ.mono (sdiff_subset : P\A⊆P) (sdiff_subset : Q\B⊆Q)
  unfold weight
  rw [hdiff,prod_union hAB,prod_union hd]
  ring

lemma split_inter_left (P Q A B:Finset I) (hPQ:Disjoint P Q) (hA:A⊆P) (hB:B⊆Q):
    (A∪B)∩P=A := by
  ext i
  simp only [mem_inter,mem_union]
  have h₀:¬(i∈B∧i∈P):=fun ⟨h1,h2⟩=>disjoint_left.mp hPQ h2 (hB h1)
  have h₁:i∈A→i∈P:=fun h=>hA h
  tauto

/-- The exact finite product law, on moving sample sets without any
fixed type size hypothesis. This is the conditioning needed for the
first-failure proof, not just unconditional Bernoulli moments. -/
theorem split_integral (P Q:Finset I) (hPQ:Disjoint P Q) (θ:I→ℝ)
    (F:Finset I→Finset I→ℝ):
    (∑S∈(P∪Q).powerset,weight (P∪Q) θ S*F (S∩P) (S∩Q))=
      ∑A∈P.powerset,weight P θ A*(∑B∈Q.powerset,weight Q θ B*F A B) := by
  let g:Finset I×Finset I→Finset I:=fun x=>x.1∪x.2
  let D:=P.powerset×ˢQ.powerset
  have hinj:Set.InjOn g (D:Set (Finset I×Finset I)):=by
    intro a ha b hb he
    obtain ⟨ha1,ha2⟩:=mem_product.mp ha
    obtain ⟨hb1,hb2⟩:=mem_product.mp hb
    have hA: a.1=b.1:=by
      rw [←split_inter_left P Q a.1 a.2 hPQ (mem_powerset.mp ha1) (mem_powerset.mp ha2),
          ←split_inter_left P Q b.1 b.2 hPQ (mem_powerset.mp hb1) (mem_powerset.mp hb2)]
      exact congrArg (fun S=>S∩P) he
    have hB: a.2=b.2:=by
      rw [←split_inter_left Q P a.2 a.1 hPQ.symm (mem_powerset.mp ha2) (mem_powerset.mp ha1),
          ←split_inter_left Q P b.2 b.1 hPQ.symm (mem_powerset.mp hb2) (mem_powerset.mp hb1)]
      conv_lhs => rw [union_comm]
      conv_rhs => rw [union_comm]
      exact congrArg (fun S=>S∩Q) he
    exact Prod.ext hA hB
  have hset : D.image g=(P∪Q).powerset:=by
    ext S
    constructor
    · intro hS
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hS
      obtain ⟨ha1,ha2⟩:=mem_product.mp ha
      exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha1) (mem_powerset.mp ha2))
    · intro hS
      refine mem_image.mpr ⟨(S∩P,S∩Q),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩,?_⟩
      ext i
      simp only [g,mem_union,mem_inter]
      have hi:i∈S→i∈P∨i∈Q:=fun h=>mem_union.mp (mem_powerset.mp hS h)
      tauto
  rw [←hset,sum_image hinj]
  unfold D
  rw [sum_product]
  apply sum_congr rfl
  intro A hA
  rw [mul_sum]
  apply sum_congr rfl
  intro B hB
  have ha:=mem_powerset.mp hA
  have hb:=mem_powerset.mp hB
  simp only [g,split_weight P Q A B hPQ ha hb,split_inter_left P Q A B hPQ ha hb]
  rw [union_comm A B,split_inter_left Q P B A hPQ.symm hb ha]
  ring

/-- Exact past × next-layer law in the full sample of a larger universe;
all remaining coordinates are marginalized with mass one. -/
theorem marginal_split (P Q T:Finset I) (hPQ:Disjoint P Q) (hT:Disjoint (P∪Q) T)
    (θ:I→ℝ) (F:Finset I→Finset I→ℝ):
    (∑S∈((P∪Q)∪T).powerset,weight ((P∪Q)∪T) θ S*F (S∩P) (S∩Q))=
      ∑A∈P.powerset,weight P θ A*(∑B∈Q.powerset,weight Q θ B*F A B) := by
  have hleft (S:Finset I):(S∩(P∪Q))∩P=S∩P :=by
    ext i;simp only [mem_inter,mem_union];tauto
  have hright (S:Finset I):(S∩(P∪Q))∩Q=S∩Q :=by
    ext i;simp only [mem_inter,mem_union];tauto
  calc
    _=∑S∈((P∪Q)∪T).powerset,weight ((P∪Q)∪T) θ S*
        F ((S∩(P∪Q))∩P) ((S∩(P∪Q))∩Q):=by simp only [hleft,hright]
    _=∑A∈(P∪Q).powerset,weight (P∪Q) θ A*(∑B∈T.powerset,weight T θ B*F (A∩P) (A∩Q)):=
      split_integral (P∪Q) T hT θ (fun A _=>F (A∩P) (A∩Q))
    _=∑A∈(P∪Q).powerset,weight (P∪Q) θ A*F (A∩P) (A∩Q):=by simp_rw [←sum_mul,DotJac20261227.DayBernoulli231.normalize,one_mul]
    _=_:=split_integral P Q hPQ θ F

#print axioms split_weight
#print axioms split_integral
#print axioms marginal_split
end
end DotJac20261227.DayBernoulliPartition231
