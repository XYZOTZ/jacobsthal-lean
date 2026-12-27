import DotJac20261227.Eq1939Covariance

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1939SmallOverlap
noncomputable section
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ConditionedColumn
open JacobsthalQueue.ColumnExpectation DotJac20261227.Eq1939Covariance
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Conditional mean of a true weighted column, centered around the original
mean M·Δ_I/d_I. Only the count on the literal shared progression remains.
This algebra is valid for every presieved set (not assumed to have exactly M
points) and every fixed common-coordinate assignment. -/
theorem centered_mean {q : P→ℕ} (hq : ∀p,0<q p) (S : Finset ℕ)
    (I U : Finset P) (fixed : ∀p,Fin (q p)) (M Δ : ℝ) :
    let Q:=Fintype.piFinset (allowed U fixed)
    let μ:= M*Δ/(∏p∈I,(q p:ℝ))
    (∑ω∈Q,(Δ*((hitPositions S q I ω).card:ℝ)-μ))/(Q.card:ℝ) =
    (Δ/∏p∈I\U,(q p:ℝ))*
      (((hitPositions S q (I∩U) fixed).card:ℝ)-M/∏p∈I∩U,(q p:ℝ)) := by
  classical
  dsimp only
  let Q:= Fintype.piFinset (allowed U fixed)
  let a:=∏p∈I\U,(q p:ℝ)
  let b:=∏p∈I∩U,(q p:ℝ)
  have hc : (Q.card:ℝ) ≠0 := by
    rw [show Q.card=∏p∈univ\U,q p from allowed_size U fixed]
    push_cast
    exact (prod_pos (fun p _=>by exact_mod_cast hq p)).ne'
  have ha : a≠0 := (prod_pos (fun p _=>by exact_mod_cast hq p)).ne'
  have hb : b≠0 := (prod_pos (fun p _=>by exact_mod_cast hq p)).ne'
  have hprod : ∏p∈I,(q p:ℝ)=a*b := by
    have hh := Finset.prod_sdiff (f := fun p => (q p:ℝ)) (show I∩U⊆I from Finset.inter_subset_left)
    simpa only [a,b,Finset.sdiff_inter_self_left] using hh.symm
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,sub_div,mul_div_assoc,
    conditional_column_expectation S q hq I U fixed,hprod]
  change Δ*(_/a) - (Q.card:ℝ)*(M*Δ/(a*b))/(Q.card:ℝ)=(Δ/a)*(_ - M/b)
  field_simp

/-- For any pair with a shared-progression relative count bound, both
conditional means are correspondingly small; multiply them using the exact
conditional independence lemma, then average every actual residue state. -/
theorem low_overlap_corr {q : P→ℕ} (hq : ∀p,0<q p) (S : Finset ℕ)
    (I J : Finset P) (M Δ Θ ε : ℝ)
    (hM : 0≤M) (hΔ : 0≤Δ) (hΘ : 0≤Θ) (he : 0≤ε)
    (hsmall : ∀fixed : ∀p,Fin (q p),
      |((hitPositions S q (I∩J) fixed).card:ℝ)-M/(∏p∈I∩J,(q p:ℝ))|≤
      ε*M/(∏p∈I∩J,(q p:ℝ))) :
    let μ:=M*Δ/(∏p∈I,(q p:ℝ))
    let ν:=M*Θ/(∏p∈J,(q p:ℝ))
    |∑ω∈assignments q,
      (Δ*((hitPositions S q I ω).card:ℝ)-μ)*(Θ*((hitPositions S q J ω).card:ℝ)-ν)| ≤
      ((assignments q).card:ℝ)*(ε^2*μ*ν) := by
  classical
  dsimp only
  let μ:=M*Δ/(∏p∈I,(q p:ℝ))
  let ν:=M*Θ/(∏p∈J,(q p:ℝ))
  let f:=fun ω : ∀p,Fin (q p)=>Δ*((hitPositions S q I ω).card:ℝ)-μ
  let g:=fun ω : ∀p,Fin (q p)=>Θ*((hitPositions S q J ω).card:ℝ)-ν
  let U:=I∩J
  have hI : I∩U=U := by ext p; simp [U]
  have hJ : J∩U=U := by ext p; simp [U]
  have hc : ∀fixed : ∀p,Fin (q p),0<((Fintype.piFinset (allowed U fixed)).card:ℝ) := by
    intro fixed
    rw [allowed_size]
    push_cast
    exact prod_pos (fun p _=>by exact_mod_cast hq p)
  change |∑ω∈assignments q,f ω*g ω|≤_
  apply rectangle_average hq U _ (ε^2*μ*ν)
  intro fixed
  let Q:=Fintype.piFinset (allowed U fixed)
  have hcf := centered_mean hq S I U fixed M Δ
  have hcg := centered_mean hq S J U fixed M Θ
  dsimp only at hcf hcg
  rw [hI] at hcf
  rw [hJ] at hcg
  change (∑ω∈Q,f ω)/(Q.card:ℝ) = _ at hcf
  change (∑ω∈Q,g ω)/(Q.card:ℝ) = _ at hcg
  have haux (K : Finset P) (x : ℝ) (_hx : 0≤x) (hK : U⊆K) :
      (x/(∏p∈K\U,(q p:ℝ)))*(ε*M/(∏p∈U,(q p:ℝ))) =
      ε*(M*x/(∏p∈K,(q p:ℝ))) := by
    have hprod := Finset.prod_sdiff (f:=fun p => (q p:ℝ)) hK
    rw [← hprod]
    have h1 : (∏p∈K\U,(q p:ℝ)) ≠0 := (prod_pos (fun p _=>by exact_mod_cast hq p)).ne'
    have h2 : (∏p∈U,(q p:ℝ)) ≠0 := (prod_pos (fun p _=>by exact_mod_cast hq p)).ne'
    field_simp
  have hff : |∑ω∈Q,f ω| ≤ (Q.card:ℝ)*(ε*μ) := by
    have hfabs := congrArg abs hcf
    rw [abs_div,abs_of_pos (hc fixed),abs_mul,abs_of_nonneg (show 0≤Δ/(∏p∈I\U,(q p:ℝ)) from div_nonneg hΔ (prod_nonneg (fun p _=>Nat.cast_nonneg _)))] at hfabs
    rw [mul_comm (Q.card:ℝ)]
    apply (div_le_iff₀ (hc fixed)).mp
    rw [hfabs]
    exact (mul_le_mul_of_nonneg_left (hsmall fixed) (by positivity)).trans_eq
      (haux I Δ hΔ inter_subset_left)
  have hgg : |∑ω∈Q,g ω| ≤ (Q.card:ℝ)*(ε*ν) := by
    have hgabs := congrArg abs hcg
    rw [abs_div,abs_of_pos (hc fixed),abs_mul,abs_of_nonneg (show 0≤Θ/(∏p∈J\U,(q p:ℝ)) from div_nonneg hΘ (prod_nonneg (fun p _=>Nat.cast_nonneg _)))] at hgabs
    rw [mul_comm (Q.card:ℝ)]
    apply (div_le_iff₀ (hc fixed)).mp
    rw [hgabs]
    exact (mul_le_mul_of_nonneg_left (hsmall fixed) (by positivity)).trans_eq
      (haux J Θ hΘ inter_subset_right)
  have hind := congrArg abs (conditioned_pair S I J fixed Δ Θ μ ν)
  change |(Q.card:ℝ)*(∑ω∈Q,f ω*g ω)| = |(∑ω∈Q,f ω)*(∑ω∈Q,g ω)| at hind
  rw [abs_mul,abs_of_pos (hc fixed),abs_mul] at hind
  have hr := mul_le_mul hff hgg (abs_nonneg _) (by positivity : 0≤(Q.card:ℝ)*(ε*μ))
  apply le_of_mul_le_mul_left _ (hc fixed)
  rw [hind]
  exact hr.trans_eq (by ring)

end
end DotJac20261227.Eq1939SmallOverlap
#print axioms DotJac20261227.Eq1939SmallOverlap.centered_mean
#print axioms DotJac20261227.Eq1939SmallOverlap.low_overlap_corr