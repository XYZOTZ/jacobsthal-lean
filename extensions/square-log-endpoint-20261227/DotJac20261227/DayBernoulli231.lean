import Mathlib

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayBernoulli231
noncomputable section
open Classical
variable {I : Type*} [DecidableEq I]

/-- Literal finite product Bernoulli measure on selections from a finite
set. This may be the entire moving layer-prime universe, not fixed sample
size without replacement. -/
def weight (P : Finset I) (θ : I→ℝ) (S : Finset I) : ℝ :=
  (∏i∈S,θ i)*(∏i∈P\S,(1-θ i))

theorem weight_nonneg (P:Finset I) (θ:I→ℝ)
    (hθ:∀i∈P,0≤θ i ∧ θ i≤1) {S:Finset I} (hS:S⊆P) :
    0≤weight P θ S := by
  unfold weight
  exact mul_nonneg (prod_nonneg (fun i hi=>(hθ i (hS hi)).1))
    (prod_nonneg (fun i hi=>sub_nonneg.mpr (hθ i (mem_sdiff.mp hi).1).2))

theorem normalize (P:Finset I) (θ:I→ℝ) :
    ∑S∈P.powerset,weight P θ S=1 := by
  unfold weight
  rw [←Finset.prod_add]
  simp

/-- Exact joint event for any required set A of layer/prime coordinates.
The product-of-probabilities identity does not require fixed |P|. -/
theorem contains_mass (P A:Finset I) (θ:I→ℝ) (hA:A⊆P) :
    ∑S∈P.powerset.filter (fun S=>A⊆S),weight P θ S=∏i∈A,θ i := by
  let g:I→ℝ:=fun i=>if i∈A then 0 else 1-θ i
  have ht := Finset.prod_add θ g P
  have hleft : ∏i∈P,(θ i+g i)=∏i∈A,θ i := by
    rw [←prod_sdiff (f:=fun i=>θ i+g i) hA]
    have hs : ∏i∈P\A,(θ i+g i)=(1:ℝ) := by
      apply prod_eq_one
      intro i hi
      simp [g,(mem_sdiff.mp hi).2]
    have ha : ∏i∈A,(θ i+g i)=∏i∈A,θ i := by
      apply prod_congr rfl
      intro i hi
      simp [g,hi]
    rw [hs,ha,one_mul]
  have hright : ∑S∈P.powerset,(∏i∈S,θ i)*(∏i∈P\S,g i)=
      ∑S∈P.powerset.filter (fun S=>A⊆S),weight P θ S := by
    rw [sum_filter]
    apply sum_congr rfl
    intro S hS
    by_cases h: A⊆S
    · rw [ite_eq_left h]
      unfold weight
      congr 1
      apply prod_congr rfl
      intro i hi
      have hn : i∉A :=fun ha=>(mem_sdiff.mp hi).2 (h ha)
      simp [g,hn]
    · rw [ite_eq_right h]
      have hex : ∃i∈A,i∉S := by
        by_contra! hn
        exact h (fun i hi=>hn i hi)
      obtain ⟨i,hiA,hiS⟩:=hex
      have hi : i∈P\S:=mem_sdiff.mpr ⟨hA hiA,hiS⟩
      have hzero : ∏j∈P\S,g j=0:=prod_eq_zero hi (by simp [g,hiA])
      rw [hzero,mul_zero]
  rw [hleft,hright] at ht
  exact ht.symm

/-- (1935)/(1936) actual selection cancellation for a prescribed column
of distinct layer/prime entries: θ_i=1/Δ_i, so the weighted selected-column
mass is precisely its original unweighted count. -/
theorem exact_selection_cancel (P A:Finset I) (Δ:I→ℝ) (hA:A⊆P)
    (hΔ:∀i∈A,0<Δ i) (z:ℝ) :
    ∑S∈P.powerset.filter (fun S=>A⊆S),weight P (fun i=>(Δ i)⁻¹) S*
      ((∏i∈A,Δ i)*z)=z := by
  rw [←sum_mul,contains_mass P A _ hA,prod_inv_distrib]
  have hprod:0<∏i∈A,Δ i:=prod_pos hΔ
  rw [←mul_assoc,inv_mul_cancel₀ hprod.ne',one_mul]

/-- Unlike a fixed-dimensional model, this deterministic aggregate is
an exact sum over arbitrary finite column families. -/
theorem expected_columns {C:Type*} [DecidableEq C] (P:Finset I) (F:Finset C)
    (col:C→Finset I) (Δ:I→ℝ) (z:C→ℝ)
    (hcol:∀f∈F,col f⊆P) (hΔ:∀i∈P,0<Δ i) :
    ∑S∈P.powerset,weight P (fun i=>(Δ i)⁻¹) S*
      (∑f∈F.filter (fun f=>col f⊆S),(∏i∈col f,Δ i)*z f)=∑f∈F,z f := by
  calc
    _=∑S∈P.powerset,∑f∈F,if col f⊆S then
        weight P (fun i=>(Δ i)⁻¹) S*((∏i∈col f,Δ i)*z f) else 0:=by
      apply sum_congr rfl
      intro S _
      rw [mul_sum,sum_filter]
    _=∑f∈F,∑S∈P.powerset,if col f⊆S then
        weight P (fun i=>(Δ i)⁻¹) S*((∏i∈col f,Δ i)*z f) else 0:=sum_comm
    _=∑f∈F,z f:=by
      apply sum_congr rfl
      intro f hf
      rw [←sum_filter]
      exact exact_selection_cancel P (col f) Δ (hcol f hf)
        (fun i hi=>hΔ i (hcol f hf hi)) (z f)

/-- Exact exponential generating function for one Bernoulli layer.
This is the actual independent selection measure of (1930). -/
theorem exponential_moment (P:Finset I) (θ c:I→ℝ) :
    ∑S∈P.powerset,weight P θ S*exp (∑i∈S,c i)=
      ∏i∈P,(1-θ i+θ i*exp (c i)) := by
  calc
    _=∑S∈P.powerset,(∏i∈S,θ i*exp (c i))*(∏i∈P\S,(1-θ i)):=by
      apply sum_congr rfl
      intro S _
      rw [weight,exp_sum,prod_mul_distrib]
      ring
    _=∏i∈P,(θ i*exp (c i)+(1-θ i)) := (Finset.prod_add _ _ _).symm
    _=_:=by apply prod_congr rfl;intro i _;ring

/-- Pointwise exponential chord (0≤x≤1), used without any numerical
probability approximation. -/
theorem exp_chord {x:ℝ} (hx:0≤x) (hx1:x≤1) :
    exp x≤1+(exp 1-1)*x := by
  have hh := convexOn_exp.2 (show (0:ℝ)∈Set.univ by simp)
    (show (1:ℝ)∈Set.univ by simp) (show 0≤1-x by linarith) hx
    (show 1-x+x=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,exp_zero] at hh
  linarith

/-- Markov qualification tail, with the actual finite Bernoulli group
sum and deterministic local bound scale. With b=w^b0 and c_i=b Δ_i/t_i,
the numerator is exp(b*(e-1)*Σ 1/t), exactly as (1930). -/
theorem group_tail (P:Finset I) (θ X:I→ℝ) (b:ℝ) (hb:0<b)
    (hθ:∀i∈P,0≤θ i ∧ θ i≤1)
    (hX:∀i∈P,0≤X i ∧ b*X i≤1) (T:ℝ) :
    ∑S∈P.powerset.filter (fun S=>T<∑i∈S,X i),weight P θ S≤
      exp (-b*T+(exp 1-1)*b*(∑i∈P,θ i*X i)) := by
  let c:=fun i=>b*X i
  have hmoment : ∑S∈P.powerset,weight P θ S*exp (∑i∈S,c i)≤
      exp ((exp 1-1)*b*(∑i∈P,θ i*X i)) := by
    rw [exponential_moment]
    calc
      _≤∏i∈P,exp ((exp 1-1)*b*(θ i*X i)) := by
        apply prod_le_prod₀
        · intro i hi
          exact add_nonneg (sub_nonneg.mpr (hθ i hi).2)
            (mul_nonneg (hθ i hi).1 (exp_pos _).le)
        · intro i hi
          have hh:=exp_chord (mul_nonneg hb.le (hX i hi).1) (hX i hi).2
          have hh' := mul_le_mul_of_nonneg_left hh (hθ i hi).1
          have he:=add_one_le_exp ((exp 1-1)*b*(θ i*X i))
          dsimp [c]
          nlinarith only [hh',he]
      _=exp ((exp 1-1)*b*(∑i∈P,θ i*X i)):=by
        rw [←exp_sum,mul_sum]
  have hE:0<exp (b*T):=exp_pos _
  -- No probability denominator other than normalized total measure.
  have hs :
      (∑S∈P.powerset.filter (fun S=>T<∑i∈S,X i),weight P θ S)*exp (b*T)≤
        ∑S∈P.powerset,weight P θ S*exp (∑i∈S,c i):=by
    rw [sum_mul]
    calc
      _≤∑S∈P.powerset.filter (fun S=>T<∑i∈S,X i),
          weight P θ S*exp (∑i∈S,c i):=by
        apply sum_le_sum
        intro S hS
        have hmem:=mem_filter.mp hS
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg P θ hθ (mem_powerset.mp hmem.1))
        apply exp_le_exp.mpr
        dsimp [c]
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left hmem.2.le hb.le
      _≤_:=sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun S hS _=>
        mul_nonneg (weight_nonneg P θ hθ (mem_powerset.mp hS)) (exp_pos _).le)
  have hh: (∑S∈P.powerset.filter (fun S=>T<∑i∈S,X i),weight P θ S)≤
      exp ((exp 1-1)*b*(∑i∈P,θ i*X i))/exp (b*T):=
    (le_div_iff₀ hE).mpr (hs.trans hmoment)
  rw [←exp_sub,show (exp 1-1)*b*(∑i∈P,θ i*X i)-b*T=
      -b*T+(exp 1-1)*b*(∑i∈P,θ i*X i) by ring] at hh
  exact hh

#print axioms normalize
#print axioms contains_mass
#print axioms exact_selection_cancel
#print axioms expected_columns
#print axioms exponential_moment
#print axioms exp_chord
#print axioms group_tail
end
end DotJac20261227.DayBernoulli231



