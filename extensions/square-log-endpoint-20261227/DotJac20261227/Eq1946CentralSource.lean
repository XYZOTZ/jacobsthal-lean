import DotJac20261227.Eq1946ActualRelative
import DotJac20261227.Eq1939FullVariance

open Finset Filter
open scoped BigOperators
namespace DotJac20261227.Eq1946CentralSource
noncomputable section
open DotJac20261227.Eq1946RelativeMoments DotJac20261227.Eq1946ActualRelative
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1939Variance DotJac20261227.Eq1939FullVariance
open DotJac20261227.Eq232IndependentDensity DotJac20261227.Eq175Numeric
set_option maxHeartbeats 8000000
variable {P : Type*} [Fintype P] [LinearOrder P]

def uniform (A : Finset ℕ) (q : P→ℕ) (_ω : Ω A q) : ℝ := 1/((pop A q).card:ℝ)

theorem uniform_integral (A : Finset ℕ) (q : P→ℕ) (F : Ω A q→ℝ) :
    integ (pop A q) (uniform A q) F = (∑ω∈pop A q,F ω)/((pop A q).card:ℝ) := by
  unfold integ uniform
  rw [←mul_sum,one_div,div_eq_mul_inv,mul_comm]

theorem uniform_mass (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : P→ℕ) (hq : ∀p,0<q p) :
    integ (pop A q) (uniform A q) (fun _=>1)=1 := by
  rw [uniform_integral,sum_const,nsmul_eq_mul,mul_one]
  apply div_self
  exact_mod_cast (population_pos A hA q hq).ne'

theorem uniform_W_mean {G : ℕ} (D : Columns (P:=P) G) (J : ℕ) (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : P→ℕ) (hq : ∀p,0<q p) (Δ : P→ℝ) :
    integ (pop A q) (uniform A q) (Wobs D J A q Δ)=Wtarget D J A q Δ := by
  classical
  rw [uniform_integral]
  unfold Wobs Wtarget
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro f _
  exact actual_mean J A hA q hq Δ f

/-- True (1946) central second-moment estimate at arbitrary actual qualified
selected family. The sole approximate-distribution assumption is its
relative probability agreement on the finite class events of §175.3.
Both original independent mean and variance are proved in previous modules. -/
theorem original_central (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop,∀ (G J : ℕ) (A : Finset ℕ),
      (G:ℝ)≤v+4 → (∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v) →
      (J:ℝ)≤ mass J A*Real.exp v/2 →
      ∀ (q : P→ℕ),(∀p,0<q p) → (∀p r,p≠r→(q p).Coprime (q r)) →
      (∀t∈A,∀p,t.Coprime (q p)) →
      ∀ (Δ : P→ℝ),(∀p,1≤Δ p) → (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      ∀ (D : Columns (P:=P) G),qualified D v q Δ → Wgeometry D v J q Δ →
      ∀ (ν : Ω A q→ℝ) (K : ℕ),2*D.depth≤K →
      classApprox J A q ν (uniform A q) K (Real.exp (-1000*v)) →
      integ (pop A q) ν (fun ω=>(Wobs D J A q Δ ω-Wtarget D J A q Δ)^2) ≤
       6*(mass J A)^2*Real.exp (-968*v) := by
  classical
  filter_upwards [original_variance (P:=P) b0 hb0 1000,eventually_ge_atTop (6:ℝ)] with v hv h6
  intro G J A hG hA hJ q hq hc hcop Δ hΔ hratio D hd hw ν K hK ht
  let M:=mass J A
  let a:=Wtarget D J A q Δ
  let W:=Wobs D J A q Δ
  let u:=uniform A q
  let ε:=Real.exp (-1000*v)
  let S:=pop A q
  have hp : ∀t∈A,t.Prime := fun t ht=>(hA t ht).1
  have hpop : 0<(S.card:ℝ) := by exact_mod_cast population_pos A hp q hq
  have hM : 0≤M := mass_nonneg J A hp
  have hΔ0 : ∀p,0≤Δ p := fun p=>by linarith [hΔ p]
  have ha : 0≤a := sum_nonneg (fun f _=>div_nonneg (mul_nonneg hM (prod_nonneg (fun p _=>hΔ0 p))) (prod_nonneg (fun p _=>Nat.cast_nonneg _)))
  obtain ⟨hm,hg,hF,hgood⟩:=hd
  obtain ⟨hgeo,hret⟩:=hw
  have hma : a≤M*Real.exp (16*v) :=
    (sum_mean_bound J A hp q hq Δ hΔ0 D.family D.layer D.group hg hF hgood).trans
      (mul_le_mul_of_nonneg_left (source_grouping_budget v h6 D.depth G hm hG) hM)
  have hV : integ S u (fun ω=>(W ω-a)^2) ≤ M^2*Real.exp (-1000*v) := by
    rw [uniform_integral]
    apply (div_le_iff₀ hpop).mpr
    have hvar := hv D.depth G J A hm hG hA hJ q hq hc hcop D.family D.layer D.group hg hF hgeo Δ hΔ hratio hret hgood
    change (∑ω∈pop A q,(W ω-a)^2) ≤ _ at hvar
    simpa only [S,M,Nat.cast_ofNat,mul_comm ((pop A q).card:ℝ)] using hvar
  have hu : integ S u (fun _=>1)=1 := uniform_mass A hp q hq
  have hmean : integ S u W=a := uniform_W_mean D J A hp q hq Δ
  have hmom (k : ℕ) (hk : k≤2) :
      |integ S ν (fun ω=>W ω^k)-integ S u (fun ω=>W ω^k)|≤ε*integ S u (fun ω=>W ω^k) :=
    actual_W_relative D J A q Δ ν u K k ε hΔ0 hk ((Nat.mul_le_mul_right D.depth hk).trans hK) ht
  have h0 : |integ S ν (fun _=>1)-1|≤ε := by simpa only [pow_zero,hu,mul_one] using hmom 0 (by decide)
  have h1 : |integ S ν W-a|≤ε*a := by simpa only [pow_one,hmean] using hmom 1 (by decide)
  have h2 := hmom 2 (by decide)
  exact scale v M a _ _ (by linarith) hM ha hma hV (central_transfer S ν u W a ε ha (Real.exp_pos _).le hu hmean h0 h1 h2)

end
end DotJac20261227.Eq1946CentralSource
#print axioms DotJac20261227.Eq1946CentralSource.uniform_W_mean
#print axioms DotJac20261227.Eq1946CentralSource.original_central