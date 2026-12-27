import DotJac20261227.Eq1939SourceVariance

open Filter Finset
open scoped BigOperators
namespace DotJac20261227.Eq1939UniformLow
noncomputable section
set_option maxHeartbeats 5000000
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1941ActualColumn
open DotJac20261227.Eq1939SmallOverlap DotJac20261227.Eq1944Integrated
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ColumnExpectation
variable {P : Type*} [Fintype P] [LinearOrder P]

/-- Low-overlap covariance on the entire true random population, from
actual (1941). The only hypothesis is the geometric length of the common
prime progression, source (1940), not a count estimate. -/
theorem low_population_cov_uniform (N : ℕ) :
    ∀ᶠ v : ℝ in atTop,∀ (m J : ℕ) (A : Finset ℕ),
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
  intro m J A hA q hq hc hs Δ hΔ f g hgeo
  let ε:=Real.exp (-(N:ℝ)*v)
  let M:=mass J A
  let d:=fun f : Fin m→P=>∏p∈col f,Δ p
  have hM:=mass_nonneg J A (fun t ht=>(hA t ht).1)
  have hD (f : Fin m→P) : 0≤d f := prod_nonneg (fun p _=>hΔ p)
  have hh (σ : Eq1939SourceVariance.Small A) :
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
    _ ≤ ∑_σ : Eq1939SourceVariance.Small A,((assignments q).card:ℝ)*(ε^2*μ J A q Δ f*μ J A q Δ g) :=
      sum_le_sum (fun σ _=>hh σ)
    _ = _ := by simp only [sum_const,nsmul_eq_mul];ring


end
end DotJac20261227.Eq1939UniformLow
#print axioms DotJac20261227.Eq1939UniformLow.low_population_cov_uniform