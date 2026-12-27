import DotJac20261227.DayBernoulli231

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayMoment231
open DotJac20261227.DayBernoulli231
noncomputable section
open Classical
variable {I:Type*} [DecidableEq I]

def layerSum (S:Finset I) (Δ Y:I→ℝ) := ∑i∈S,Δ i*Y i

/-- Actual first moment of the next independent Bernoulli layer. -/
theorem first_moment (P:Finset I) (Δ Y:I→ℝ) (hΔ:∀i∈P,0<Δ i) :
    ∑S∈P.powerset,weight P (fun i=>(Δ i)⁻¹) S*layerSum S Δ Y=∑i∈P,Y i := by
  have hh := expected_columns P P (fun i=>{i}) Δ Y
    (fun i hi=>singleton_subset_iff.mpr hi) hΔ
  apply Eq.trans _ hh
  apply sum_congr rfl
  intro S hS
  congr 1
  have hsub : P.filter (fun i=>({i}:Finset I)⊆S)=S := by
    ext i
    simp only [mem_filter,singleton_subset_iff]
    exact ⟨fun h=>h.2,fun hi=>⟨mem_powerset.mp hS hi,hi⟩⟩
  simp only [hsub,prod_singleton,layerSum]

/-- Direct finite pair expansion: selection of both distinct coordinates
is independent; the diagonal has only one selection factor.
This proves the actual second-moment upper bound used in (1937). -/
theorem second_moment (P:Finset I) (Δ Y:I→ℝ)
    (hΔ:∀i∈P,0<Δ i) (_hY:∀i∈P,0≤ Y i) :
    ∑S∈P.powerset,weight P (fun i=>(Δ i)⁻¹) S*(layerSum S Δ Y)^2≤
      (∑i∈P,Y i)^2+∑i∈P,Δ i*(Y i)^2 := by
  let F:=P×ˢP
  let col:I×I→Finset I:=fun u=>{u.1,u.2}
  let z:I×I→ℝ:=fun u=>(Δ u.1*Y u.1)*(Δ u.2*Y u.2)/(∏i∈col u,Δ i)
  have hcol : ∀u∈F,col u⊆P := by
    intro u hu
    obtain ⟨hu1,hu2⟩:=mem_product.mp hu
    exact insert_subset_iff.mpr ⟨hu1,singleton_subset_iff.mpr hu2⟩
  have hprod (u:I×I) (hu:u∈F) :0<∏i∈col u,Δ i:=
    prod_pos (fun i hi=>hΔ i (hcol u hu hi))
  have hselected (S:Finset I) (hS:S⊆P) :
      F.filter (fun u=>col u⊆S)=S×ˢS := by
    ext u
    simp only [mem_filter,mem_product,col,insert_subset_iff,singleton_subset_iff,F]
    exact ⟨fun h=>h.2,fun h=>⟨⟨hS h.1,hS h.2⟩,h⟩⟩
  have hterm (u:I×I) (hu:u∈F) :
      (∏i∈col u,Δ i)*z u=(Δ u.1*Y u.1)*(Δ u.2*Y u.2) := by
    dsimp [z]
    field_simp [(hprod u hu).ne']
  have hsum (S:Finset I) (hS:S⊆P) :
      (∑u∈F.filter (fun u=>col u⊆S),(∏i∈col u,Δ i)*z u)=(layerSum S Δ Y)^2 := by
    calc
      _=∑u∈F.filter (fun u=>col u⊆S),(Δ u.1*Y u.1)*(Δ u.2*Y u.2):=
        sum_congr rfl (fun u hu=>hterm u (mem_filter.mp hu).1)
      _=∑u∈S×ˢS,(Δ u.1*Y u.1)*(Δ u.2*Y u.2):=by rw [hselected S hS]
      _=_:=by
        rw [sum_product]
        simp_rw [←mul_sum]
        rw [←sum_mul]
        unfold layerSum
        ring
  have hmean := expected_columns P F col Δ z hcol hΔ
  have hexact : ∑S∈P.powerset,weight P (fun i=>(Δ i)⁻¹) S*(layerSum S Δ Y)^2=
      ∑u∈F,z u := by
    rw [←hmean]
    apply sum_congr rfl
    intro S hS
    rw [hsum S (mem_powerset.mp hS)]
  have hpair (u:I×I) (hu:u∈F) :
      z u ≤  Y u.1*Y u.2+(if u.1=u.2 then Δ u.1*(Y u.1)^2 else 0) := by
    rcases u with ⟨i,j⟩
    obtain ⟨hi,hj⟩:=mem_product.mp hu
    dsimp [z,col]
    by_cases he:i=j
    · subst j
      simp only [insert_eq_of_mem (mem_singleton_self i),prod_singleton,ite_true]
      have heq : (Δ i*Y i)*(Δ i*Y i)/Δ i=Δ i*(Y i)^2:=by
        field_simp [(hΔ i hi).ne']
      rw [heq]
      nlinarith only [sq_nonneg (Y i)]
    · rw [prod_insert (by simpa only [mem_singleton] using he),prod_singleton,ite_eq_right he,add_zero]
      have heq:(Δ i*Y i)*(Δ j*Y j)/(Δ i*Δ j)=Y i*Y j:=by
        field_simp [(hΔ i hi).ne',(hΔ j hj).ne']
      exact heq.le
  rw [hexact]
  calc
    _≤∑u∈F,(Y u.1*Y u.2+(if u.1=u.2 then Δ u.1*(Y u.1)^2 else 0)):=
      sum_le_sum hpair
    _=(∑i∈P,Y i)^2+∑i∈P,Δ i*(Y i)^2:=by
      rw [sum_add_distrib]
      dsimp [F]
      rw [sum_product,sum_product]
      simp_rw [←mul_sum]
      rw [←sum_mul]
      have hdiag : (∑i∈P,∑j∈P,if i=j then Δ i*(Y i)^2 else 0)=
          ∑i∈P,Δ i*(Y i)^2:=by
        apply sum_congr rfl
        intro i hi
        simp [hi]
      rw [hdiag,pow_two]

/-- Exact normalized conditional second moment under the two actual
count budgets in (1937): mean ≤ 2 M w^16 and Δ_tY_t ≤  M w^25. -/
theorem count_layer_1937 (P:Finset I) (Δ Y:I→ℝ) {M w:ℝ}
    (hM:0≤ M) (hw:1≤ w) (hΔ:∀i∈P,0<Δ i) (hY:∀i∈P,0≤ Y i)
    (hsum:∑i∈P,Y i ≤ 2*M*w^16) (hrow:∀i∈P,Δ i*Y i ≤  M*w^25) :
    ∑S∈P.powerset,weight P (fun i=>(Δ i)⁻¹) S*(layerSum S Δ Y)^2≤6*M^2*w^42 := by
  have hsum0:0≤∑i∈P,Y i:=sum_nonneg hY
  have h1:(∑i∈P,Y i)^2≤4*M^2*w^32:=by
    have hh:=pow_le_pow_left₀ hsum0 hsum 2
    convert hh using 1; ring
  have h2:∑i∈P,Δ i*(Y i)^2≤2*M^2*w^41:=by
    calc
      _≤∑i∈P,(M*w^25)*Y i := by
        apply sum_le_sum
        intro i hi
        have hh:=mul_le_mul_of_nonneg_right (hrow i hi) (hY i hi)
        nlinarith only [hh]
      _=(M*w^25)*(∑i∈P,Y i):=by rw [mul_sum]
      _≤(M*w^25)*(2*M*w^16):=mul_le_mul_of_nonneg_left hsum (by positivity)
      _=2*M^2*w^41:=by ring
  have h32:w^32≤ w^42:=pow_le_pow_right₀ hw (by norm_num)
  have h41:w^41≤ w^42:=pow_le_pow_right₀ hw (by norm_num)
  have hh:=second_moment P Δ Y hΔ hY
  nlinarith only [hh,h1,h2,mul_le_mul_of_nonneg_left h32
    (show 0≤4*M^2 by positivity),mul_le_mul_of_nonneg_left h41
    (show 0≤2*M^2 by positivity)]

#print axioms first_moment
#print axioms second_moment
#print axioms count_layer_1937
end
end DotJac20261227.DayMoment231




