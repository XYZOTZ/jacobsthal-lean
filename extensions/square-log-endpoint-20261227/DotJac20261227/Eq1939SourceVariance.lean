import DotJac20261227.Eq1941ActualColumn
import DotJac20261227.Eq1939SmallOverlap
import DotJac20261227.Eq1939LargeOverlap
import DotJac20261227.Eq1939Variance
import DotJac20261227.Eq232MixedMoments
import DotJac20261227.Eq1944Integrated
import DotJac20261227.Eq175Numeric

open Filter Finset
open scoped BigOperators
namespace DotJac20261227.Eq1939SourceVariance
noncomputable section
open JacobsthalQueue.ResidueMoments JacobsthalQueue.ColumnJointMoments
open JacobsthalQueue.ColumnExpectation JacobsthalQueue.ConditionedColumn
open DotJac20261227.Eq1941ActualColumn DotJac20261227.Eq1939SmallOverlap
open DotJac20261227.Eq1939LargeOverlap DotJac20261227.Eq1939Variance
open DotJac20261227.Eq232MixedMoments
open DotJac20261227.Eq175Numeric DotJac20261227.Eq1944Integrated

variable {P : Type*} [Fintype P] [LinearOrder P]

abbrev Small (A : Finset ℕ) := (t : {t // t∈A}) → Fin t.val

def specified (A : Finset ℕ) (σ : Small A) (t : ℕ) : ℕ :=
  if ht : t∈A then (σ ⟨t,ht⟩).val else 0

def survivorCount (J : ℕ) (A : Finset ℕ) (σ : Small A) :=
  survivors (range J) (fun t : {t // t∈A}=>t.val) σ

/-- The independent small-prime sample uses exactly the actual residue
exclusions of the manuscript, not a fixed cardinality surrogate. -/
theorem survivors_actual (J : ℕ) (A : Finset ℕ) (σ : Small A) :
    survivorCount J A σ = actualSmall J A (specified A σ) := by
  classical
  ext j
  simp only [survivorCount,survivors,actualSmall,mem_filter]
  constructor
  · rintro ⟨hj,h⟩
    refine ⟨hj,fun t ht=>?_⟩
    have hv := h ⟨t,ht⟩
    have he : specified A σ t = (σ ⟨t,ht⟩).val := by simp [specified,ht]
    rw [Nat.ModEq,he,Nat.mod_eq_of_lt (σ ⟨t,ht⟩).isLt]
    exact hv
  · rintro ⟨hj,h⟩
    refine ⟨hj,fun t=>?_⟩
    have hv := h t.val t.property
    have he : specified A σ t.val = (σ t).val := by simp [specified,t.property]
    rwa [Nat.ModEq,he,Nat.mod_eq_of_lt (σ t).isLt] at hv

def mass (J : ℕ) (A : Finset ℕ) : ℝ := (J:ℝ)*(∏t∈A,(1-(t:ℝ)⁻¹))

theorem small_density (A : Finset ℕ) (hA : ∀t∈A,t.Prime) :
    (∏t : {t // t∈A}, (((t.val-1:ℕ):ℝ)/(t.val:ℝ)))=∏t∈A,(1-(t:ℝ)⁻¹) := by
  classical
  change (∏t∈A.attach,(((t.val-1:ℕ):ℝ)/(t.val:ℝ)))=_
  calc
    _ = ∏t∈A.attach,(1-(t.val:ℝ)⁻¹) := by
      apply prod_congr rfl
      intro t _
      rw [Nat.cast_sub (hA t.val t.property).one_le]
      have hp : (t.val:ℝ)≠0 := by exact_mod_cast (hA t.val t.property).ne_zero
      field_simp; ring
    _ = _ := prod_attach A (fun t=>1-(t:ℝ)⁻¹)

def pop (A : Finset ℕ) (q : P→ℕ) : Finset (Small A × (∀p,Fin (q p))) := univ ×ˢ assignments q

def Z {m : ℕ} (J : ℕ) (A : Finset ℕ) (q : P→ℕ) (Δ : P→ℝ)
    (f : Fin m→P) (ω : Small A × (∀p,Fin (q p))) : ℝ :=
  (∏p∈col f,Δ p)*((hitPositions (survivorCount J A ω.1) q (col f) ω.2).card:ℝ)

def μ {m : ℕ} (J : ℕ) (A : Finset ℕ) (q : P→ℕ) (Δ : P→ℝ) (f : Fin m→P) : ℝ :=
  mass J A*(∏p∈col f,Δ p)/(∏p∈col f,(q p:ℝ))

theorem population_pos (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : P→ℕ) (hq : ∀p,0<q p) : 0<(pop A q).card := by
  classical
  apply card_pos.mpr
  refine ⟨(fun t=>⟨0,(hA t.val t.property).pos⟩,fun p=>⟨0,hq p⟩),mem_product.mpr ⟨mem_univ _,?_⟩⟩
  simp [assignments]

theorem actual_mean {m : ℕ} (J : ℕ) (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : P→ℕ) (hq : ∀p,0<q p) (Δ : P→ℝ) (f : Fin m→P) :
    mean (pop A q) (Z J A q Δ f)=μ J A q Δ f := by
  classical
  let r:=fun t : {t // t∈A}=>t.val
  have hr : ∀t,0<r t := fun t=>(hA t.val t.property).pos
  have hh := weighted_mixed_mean ({f}:Finset (Fin m→P)) (range J) r hr q hq col (fun f=>∏p∈col f,Δ p)
  simp only [sum_singleton,card_range] at hh
  unfold mean pop Z
  rw [sum_product,card_product,card_univ,Fintype.card_pi]
  have hc : ((assignments q).card:ℝ)=∏p:P,(q p:ℝ) := by
    unfold assignments
    simp only [Fintype.card_piFinset,card_univ,Fintype.card_fin,Nat.cast_prod]
  simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_prod,hc]
  simp only [r] at hh
  rw [small_density A hA] at hh
  convert hh using 1
  · rfl
  · unfold μ mass
    ring

theorem mass_nonneg (J : ℕ) (A : Finset ℕ) (hA : ∀t∈A,t.Prime) : 0 ≤ mass J A :=
  mul_nonneg (Nat.cast_nonneg _) (prod_nonneg (fun t ht=>by
    have ht' : (1:ℝ)≤t := by exact_mod_cast (hA t ht).one_le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ ht')))

/-- Low-overlap covariance on the entire true random population, from
actual (1941). The only hypothesis is the geometric length of the common
prime progression, source (1940), not a count estimate. -/
theorem low_population_cov {m : ℕ} (N : ℕ) :
    ∀ᶠ v : ℝ in atTop,∀ (J : ℕ) (A : Finset ℕ),
    (∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v) →
    ∀ (q : P→ℕ),(∀p,0<q p) →
    (∀p r : P,p≠r→(q p).Coprime (q r)) →
    (∀t∈A,∀p,t.Coprime (q p)) →
    ∀ (Δ : P→ℝ),(∀p,0≤Δ p) →
    ∀ f g : Fin m→P,
    Real.exp (v*(v/Real.sqrt (Real.log v))/4)≤(J:ℝ)/(∏p∈col f∩col g,(q p:ℝ)) →
    |∑ω∈pop A q,(Z J A q Δ f ω-μ J A q Δ f)*(Z J A q Δ g ω-μ J A q Δ g)| ≤
    ((pop A q).card:ℝ)*((Real.exp (-(N:ℝ)*v))^2*μ J A q Δ f*μ J A q Δ g) := by
  classical
  filter_upwards [true_column_count (P:=P) N] with v hv
  intro J A hA q hq hc hs Δ hΔ f g hgeo
  let ε:=Real.exp (-(N:ℝ)*v)
  let M:=mass J A
  let d:=fun f : Fin m→P=>∏p∈col f,Δ p
  have hM:=mass_nonneg J A (fun t ht=>(hA t ht).1)
  have hD (f : Fin m→P) : 0≤d f := prod_nonneg (fun p _=>hΔ p)
  have hh (σ : Small A) :
      |∑ω∈assignments q,(Z J A q Δ f (σ,ω)-μ J A q Δ f)*(Z J A q Δ g (σ,ω)-μ J A q Δ g)| ≤
      ((assignments q).card:ℝ)*(ε^2*μ J A q Δ f*μ J A q Δ g) := by
    have hsmall (fixed : ∀p,Fin (q p)) := hv J A (specified A σ) hA q hq (col f∩col g)
      (fun p _ r _ hpr=>hc p r hpr) (fun t ht p _=>hs t ht p) hgeo fixed
    have hsmall' (fixed : ∀p,Fin (q p)) :
      |((hitPositions (survivorCount J A σ) q (col f∩col g) fixed).card:ℝ)-M/(∏p∈col f∩col g,(q p:ℝ))|≤
        ε*M/(∏p∈col f∩col g,(q p:ℝ)) := by
      rw [survivors_actual]
      exact hsmall fixed
    exact low_overlap_corr hq (survivorCount J A σ) (col f) (col g) M (d f) (d g) ε hM
      (hD f) (hD g) (Real.exp_pos _).le hsmall'
  rw [pop,sum_product,card_product,Nat.cast_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑_σ : Small A,((assignments q).card:ℝ)*(ε^2*μ J A q Δ f*μ J A q Δ g) :=
      sum_le_sum (fun σ _=>hh σ)
    _ = _ := by simp only [sum_const,nsmul_eq_mul];ring

/-- High-overlap population covariance bound by a genuinely small first
moment of the selected second columns, conditional on the actual old
residue classes. This explicitly removes the small-class randomness. -/
theorem large_population_sum {m:ℕ} (J : ℕ) (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : P→ℕ) (hq : ∀p,0<q p) (Δ : P→ℝ) (hΔ : ∀p,0≤Δ p)
    (F : Finset (Fin m→P)) (f : Fin m→P) (B : ℝ)
    (hrow : ∀ (σ : Small A) (fixed : ∀p,Fin (q p)),
      let Q:=Fintype.piFinset (allowed (col f) fixed)
      (∑ω∈Q,∑g∈F,Z J A q Δ g (σ,ω)) ≤ (Q.card:ℝ)*B) :
    ∑ω∈pop A q,Z J A q Δ f ω*(∑g∈F,Z J A q Δ g ω) ≤
      ((pop A q).card:ℝ)*μ J A q Δ f*B := by
  classical
  have hh (σ : Small A) :
      ∑ω∈assignments q,Z J A q Δ f (σ,ω)*(∑g∈F,Z J A q Δ g (σ,ω)) ≤
      B*(∑ω∈assignments q,Z J A q Δ f (σ,ω)) := by
    exact true_weighted_large_sum hq (survivorCount J A σ) F col
      (fun f=>∏p∈col f,Δ p) f (prod_nonneg (fun p _=>hΔ p)) B (hrow σ)
  have hmean := actual_mean J A hA q hq Δ f
  have hp : 0<((pop A q).card:ℝ) := by exact_mod_cast population_pos A hA q hq
  unfold mean at hmean
  have hm := (div_eq_iff hp.ne').mp hmean
  calc
    _ = ∑σ:Small A,∑ω∈assignments q,Z J A q Δ f (σ,ω)*(∑g∈F,Z J A q Δ g (σ,ω)) := by rw [pop,sum_product]
    _ ≤ ∑σ:Small A,B*(∑ω∈assignments q,Z J A q Δ f (σ,ω)) := sum_le_sum (fun σ _=>hh σ)
    _ = B*(∑ω∈pop A q,Z J A q Δ f ω) := by rw [pop,sum_product,mul_sum]
    _ = _ := by rw [hm];ring

end
end DotJac20261227.Eq1939SourceVariance
#print axioms DotJac20261227.Eq1939SourceVariance.actual_mean
#print axioms DotJac20261227.Eq1939SourceVariance.low_population_cov
#print axioms DotJac20261227.Eq1939SourceVariance.large_population_sum