import DotJac20261227.Eq1944Column
import DotJac20261227.Eq175Overlap
import DotJac20261227.Eq175ChooseBudget

/-! The actual (1934) H after conditioning an arbitrary old-coordinate
rectangle. Every weighted row is the exact tested AP; the overlap sum is
over the actual injective ordered columns. The only projected bound is the
structural (1931) selected-layer budget, independent of residue assignments. -/
open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1944Integrated
noncomputable section
open DotJac20261227.Eq1944Column DotJac20261227.Eq175PatternSum
open DotJac20261227.Eq175Overlap DotJac20261227.Eq175ChooseBudget
open DotJac20261227.Eq232ActualH
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ConditionedColumn
variable {P : Type*} [Fintype P] [LinearOrder P]

def col {m : ℕ} (f : Fin m→P) : Finset P := univ.image f

omit [Fintype P] in
theorem old_eq {m:ℕ} (U : Finset P) (f : Fin m→P) :
    oldPrimes U f = col f∩U := by
  ext p
  simp only [oldPrimes,oldSlots,col,mem_inter,mem_image,mem_univ,mem_filter,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,hi⟩
  · rintro ⟨⟨i,hi⟩,hu⟩
    exact ⟨i,by rw [hi];exact hu,hi⟩

omit [Fintype P] in
theorem oldcard_eq {m:ℕ} (U : Finset P) (f : Fin m→P) (hf : StrictMono f) :
    (oldSlots U f).card=(col f∩U).card := by
  rw [←old_eq,old_length U f hf]

omit [Fintype P] in
theorem unused_prod_eq {m:ℕ} (U : Finset P) (f : Fin m→P) (hf : StrictMono f)
    (τ : P→ℝ) :
    ∏p∈col f\U,τ p = ∏i : {i // i∉oldSlots U f},τ (f i.1) := by
  classical
  let g := fun i : {i : Fin m // i∉oldSlots U f} => f i.1
  have hp : (univ : Finset {i : Fin m // i∉oldSlots U f}).image g = col f\U := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,_,rfl⟩:=mem_image.mp hp
      apply mem_sdiff.mpr
      refine ⟨mem_image_of_mem f (mem_univ i.1),?_⟩
      intro hu
      exact i.property (mem_filter.mpr ⟨mem_univ _,hu⟩)
    · intro hp
      obtain ⟨hc,hu⟩:=mem_sdiff.mp hp
      obtain ⟨i,_,hi⟩:=mem_image.mp hc
      have hiT : i∉oldSlots U f := by
        intro h
        exact hu (hi ▸ (mem_filter.mp h).2)
      exact mem_image.mpr ⟨⟨i,hiT⟩,mem_univ _,hi⟩
  rw [←hp,prod_image (fun i _ j _ he=>Subtype.ext (hf.injective he))]

/-- Full actual conditional H bound at all higher-moment prefixes from
finite layer and weight budgets. n=|U|, m=number of selected layers,
extra- and residual penalties charged exactly as in (1944). -/
theorem conditional_H {m : ℕ} (F : Finset (Fin m→P)) (U : Finset P)
    (q : P→ℕ) (hq : ∀p,0<q p) (hF : ∀f∈F,StrictMono f)
    (J t b : ℕ) (h_t : 0<t)
    (hc : ∀p r : P,p≠r→(q p).Coprime (q r))
    (ht : ∀p,t.Coprime (q p))
    (Δ : P→ℝ) (Δt a a0 tail W : ℝ) (ha : 0≤a) (ha0 : 0≤a0) (_hTail : 0≤tail)
    (hΔ : ∀p,0≤Δ p) (htΔ : 0≤Δt)
    (h1 : Δt/t≤a0) (h2 : ∀p,Δ p/(q p:ℝ)≤a)
    (h3 : ∀f∈F,Δt*(∏p∈col f∩U,Δ p)≤(J:ℝ)*tail)
    (_hW : 0≤W)
    (hproj : ∀j B T,B∈U.powersetCard j → T∈(Finset.univ : Finset (Fin m)).powersetCard j →
       ∑r∈(fibre F U B T).image (projectFree T),∏i,Δ (r i)/(q (r i):ℝ)≤W)
    (fixed : ∀p,Fin (q p)) :
      let Q:=Fintype.piFinset (allowed U fixed)
      (∑ω∈Q,H J t b q F col (fun f=>∏p∈col f,Δ p) Δt ω)/(Q.card:ℝ) ≤
      (J:ℝ)*W*
       (a0*(∑j∈range (m+1),(Nat.choose U.card j:ℝ)*(Nat.choose m j:ℝ)*a^j)+
        tail*(∑j∈range (m+1),(Nat.choose U.card j:ℝ)*(Nat.choose m j:ℝ))) := by
  classical
  dsimp only
  let Q:=Fintype.piFinset (allowed U fixed)
  let τ:=fun p=>Δ p/(q p:ℝ)
  let wt:=fun f : Fin m→P => ∏i : {i // i∉oldSlots U f},τ (f i.1)
  let Fw:=fun f : Fin m→P =>
     (a0*a^((oldSlots U f).card)+tail)*wt f
  have hQ : 0<(Q.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨fixed,Fintype.mem_piFinset.mpr (fun p=>by by_cases hp:p∈U <;> simp [allowed,hp])⟩
  have hfib (j : ℕ) :
      ∑ f∈F.filter (fun f=>(oldSlots U f).card=j),wt f ≤
      (Nat.choose U.card j:ℝ)*(Nat.choose m j:ℝ)*W := by
    simpa [wt,τ] using overlap_bound F U j τ W hF (fun B T hB hT=>hproj j B T hB hT)
  have hsum : ∑ f∈F,Fw f ≤
      W*(a0*∑j∈range (m+1),(Nat.choose U.card j:ℝ)*(Nat.choose m j:ℝ)*a^j +
        tail*∑j∈range (m+1),(Nat.choose U.card j:ℝ)*(Nat.choose m j:ℝ)) := by
    have hm : ∀f∈F,(oldSlots U f).card∈range (m+1) := by
      intro f _
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (by simpa using card_le_card (subset_univ (oldSlots U f)))
    calc
      _ = ∑j∈range (m+1),∑f∈F.filter (fun f=>(oldSlots U f).card=j),Fw f :=
        (sum_fiberwise_of_maps_to hm _).symm
      _ ≤ ∑j∈range (m+1),(a0*a^j+tail)*((Nat.choose U.card j:ℝ)*(Nat.choose m j:ℝ)*W) := by
        apply sum_le_sum
        intro j hj
        have heq : ∑f∈F.filter (fun f=>(oldSlots U f).card=j),Fw f =
           (a0*a^j+tail)*∑f∈F.filter (fun f=>(oldSlots U f).card=j),wt f := by
          rw [mul_sum]
          apply sum_congr rfl
          intro f hf
          unfold Fw
          rw [(mem_filter.mp hf).2]
        rw [heq]
        exact mul_le_mul_of_nonneg_left (hfib j) (by positivity)
      _ = _ := by
        rw [mul_add,←mul_assoc W a0,←mul_assoc W tail,mul_sum,mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro j _
        ring
  have hmain :
      (∑ω∈Q,H J t b q F col (fun f=>∏p∈col f,Δ p) Δt ω)/(Q.card:ℝ) ≤
      (J:ℝ)*∑f∈F,Fw f := by
    have he : (∑ω∈Q,H J t b q F col (fun f=>∏p∈col f,Δ p) Δt ω) =
       ∑f∈F,(Δt*(∏p∈col f,Δ p))*(∑ω∈Q,((hitPositions (testedPositions J t b) q (col f) ω).card:ℝ)) := by
      calc
        _ = ∑ω∈Q,∑f∈F,(Δt*(∏p∈col f,Δ p))*((hitPositions (testedPositions J t b) q (col f) ω).card:ℝ) := by
          apply sum_congr rfl
          intro ω _
          unfold H
          rw [mul_sum]
          apply sum_congr rfl
          intro f _
          ring
        _ = ∑f∈F,∑ω∈Q,(Δt*(∏p∈col f,Δ p))*((hitPositions (testedPositions J t b) q (col f) ω).card:ℝ) := sum_comm
        _ = _ := by simp_rw [mul_sum]
    rw [he,sum_div,mul_sum]
    apply sum_le_sum
    intro f hf
    rw [mul_div_assoc]
    have hc' : ∀p∈col f∩U,∀r∈col f∩U,p≠r→(q p).Coprime (q r) :=
      fun p _ r _ hpr=>hc p r hpr
    have hb := actual_fixed_weighted J t b q hq (col f) U fixed h_t hc'
      (fun p _=>ht p) Δ Δt a a0 tail ha ha0 (fun p _=>hΔ p) htΔ h1
      (fun p _=>h2 p) (h3 f hf)
    rw [←oldcard_eq U f (hF f hf),unused_prod_eq U f (hF f hf) τ] at hb
    simpa only [τ,Fw,wt,mul_assoc] using hb
  exact hmain.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg J))

end
end DotJac20261227.Eq1944Integrated
#print axioms DotJac20261227.Eq1944Integrated.old_eq
#print axioms DotJac20261227.Eq1944Integrated.conditional_H