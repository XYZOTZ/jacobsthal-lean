import DotJac20261227.Eq1946CentralSource
import DotJac20261227.Eq1945Local

open Finset Filter
open scoped BigOperators
namespace DotJac20261227.Eq1946HighSource
noncomputable section
open DotJac20261227.Eq1946RelativeMoments DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1946CentralSource
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq232IndependentDensity
open DotJac20261227.Eq1945Local DotJac20261227.Eq232ActualH DotJac20261227.Eq1944Integrated
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ColumnExpectation
set_option maxHeartbeats 8000000
variable {P : Type*} [Fintype P] [LinearOrder P]

/-- Actual approximate high moment, from the original conditional row
bound and the §175.3 fixed-class comparison only. No assumptions about
small-prime survival in H are made. -/
theorem original_approx_H (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop,∀ (G J : ℕ) (A : Finset ℕ),
      (G:ℝ)≤v+4 → (∀t∈A,t.Prime) →
      0 < mass J A → (J:ℝ)≤ mass J A*Real.exp v/2 →
      ∀ (q : P→ℕ),(∀p,0<q p) → (∀p r,p≠r→(q p).Coprime (q r)) →
      ∀ (Δ : P→ℝ),(∀p,1≤Δ p) → (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      ∀ (Y : HTest (P:=P) G),qualified Y.D v q Δ → Hgeometry Y v b0 J q Δ →
      ∀ (ν : Ω A q→ℝ) (K : ℕ),Y.order*Y.D.depth≤K →
      classApprox J A q ν (uniform A q) K (Real.exp (-1000*v)) →
      integ (pop A q) ν (fun ω=>Hobs Y J A q Δ ω^Y.order) ≤
       2*(mass J A * (Real.exp v)^23)^Y.order := by
  classical
  filter_upwards [original_H_moment_local (P:=P) b0 hb0,eventually_ge_atTop (0:ℝ)] with v hhigh hv
  intro G J A hG hA hM hJ q hq hc Δ hΔ hratio Y hd hy ν K hK hclass
  let M:=mass J A
  let w:=Real.exp v
  let T:ℝ:=(M*w^23)^Y.order
  let u:=uniform A q
  let S:=pop A q
  let ε:=Real.exp (-1000*v)
  obtain ⟨hm,hg,hF,hgood⟩:=hd
  obtain ⟨hx,hxhi,hk,ht,hct,htΔ,h1,hret⟩:=hy
  have hΔ0 : ∀p,0≤Δ p := fun p=>by linarith [hΔ p]
  have hpop : 0<(S.card:ℝ) := by exact_mod_cast population_pos A hA q hq
  have hh := hhigh Y.D.depth Y.order J Y.t Y.b G Y.x M
    hx hm hxhi hk hG hM hJ ht q hq hc Y.D.family Y.D.layer Y.D.group hg hF hct Δ Y.extra htΔ hΔ h1 hratio hret hgood
  dsimp only at hh
  have h' : ∑ω∈assignments q,(H J Y.t Y.b q Y.D.family col (fun f=>∏p∈col f,Δ p) Y.extra ω)^Y.order≤T*((assignments q).card:ℝ) := by
    simpa only [T,w,←Real.exp_nat_mul,Nat.cast_ofNat,mul_comm (23:ℝ) v] using hh
  have hi : integ S u (fun ω=>Hobs Y J A q Δ ω^Y.order)≤T := by
    rw [uniform_integral]
    apply (div_le_iff₀ hpop).mpr
    change (∑ω∈pop A q,Hobs Y J A q Δ ω^Y.order)≤T*((pop A q).card:ℝ)
    unfold pop Hobs
    rw [sum_product,card_product,Nat.cast_mul]
    simp only [sum_const,nsmul_eq_mul,card_univ]
    have he:=mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (Fintype.card (Eq1939SourceVariance.Small A)))
    nlinarith only [he]
  have hrel := actual_H_relative Y J A q Δ ν u K Y.order ε hΔ0 htΔ hK hclass
  have hrel' := (abs_le.mp hrel).2
  have hε : ε≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hT : 0≤T := by dsimp [T,w];positivity
  have hε0 : 0≤ε := (Real.exp_pos _).le
  have hh1:=mul_le_mul_of_nonneg_left hi hε0
  have hh2:=mul_le_mul_of_nonneg_right hε hT
  change integ S ν (fun ω=>Hobs Y J A q Δ ω^Y.order)≤2*T
  linarith only [hrel',hi,hh1,hh2]

end
end DotJac20261227.Eq1946HighSource
#print axioms DotJac20261227.Eq1946HighSource.original_approx_H