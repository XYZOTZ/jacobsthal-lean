import DotJac20261227.Eq232IndependentDensity
import DotJac20261227.Eq1943Deterministic
import DotJac20261227.Eq175Grouping
import DotJac20261227.Eq175Numeric

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1943LargeX
noncomputable section
open DotJac20261227.Eq232ActualH DotJac20261227.Eq1944Integrated
open DotJac20261227.Eq175Grouping DotJac20261227.Eq175Numeric
open DotJac20261227.Eq232IndependentDensity DotJac20261227.Eq1943Deterministic
open JacobsthalQueue.ColumnExpectation
set_option maxHeartbeats 5000000
variable {P : Type*} [Fintype P] [LinearOrder P]

/-- Original large-x regime of (1943) from literal layer qualification,
the retained-column geometry (1921), and both source bounds c≤1 and c≥b0
on the rate. The combinatorial selected-column count is derived, not
postulated. It is safe to omit all these tests from the bad set. -/
theorem all_large_x {G : ℕ} (D : HTest (P:=P) G) (v b0 M : ℝ) (J : ℕ)
    (hv : 6≤v) (hb0 : 0<b0) (hG : (G:ℝ)≤v+4) (hM : (J:ℝ)≤M*Real.exp v)
    (q : P→ℕ) (hq : ∀p,0<q p) (hc : ∀p r,p≠r→(q p).Coprime (q r))
    (Δ : P→ℝ) (hΔ : ∀p,0≤Δ p) (hr : ∀p,Real.exp (-v)≤Δ p/(q p:ℝ))
    (hd : qualified D.D v q Δ) (hx : 4*(D.D.depth:ℝ)+10<D.x)
    (ht : 0<D.t) (hct : ∀f∈D.D.family,∀p∈col f,D.t.Coprime (q p))
    (htΔ : 0≤D.extra) (htr : D.extra/(D.t:ℝ)≤Real.exp (-b0*v))
    (hret : ∀f∈D.D.family,D.extra*(∏p∈col f,Δ p)≤
      (J:ℝ)*Real.exp (-v*(v/Real.sqrt (Real.log v))/2-(2:ℝ)/5*v*D.x))
    (ω : ∀p,Fin (q p)) :
    H J D.t D.b q D.D.family col (fun f=>∏p∈col f,Δ p) D.extra ω≤M*(Real.exp v)^25 := by
  classical
  let w:=Real.exp v
  let τ:=fun p=>Δ p/(q p:ℝ)
  let a:=Real.exp (-b0*v)
  let T:=Real.exp (-v*(v/Real.sqrt (Real.log v))/2-(2:ℝ)/5*v*D.x)
  obtain ⟨hm,hg,hF,hgood⟩:=hd
  have he (f : Fin D.D.depth→P) (hf : f∈D.D.family) : ∏p∈col f,τ p=∏i,τ (f i) := by
    rw [col,prod_image (hF f hf).1.injective.injOn]
  have hs : ∑f∈D.D.family,∏p∈col f,τ p ≤ w^16 := by
    rw [←Real.exp_nat_mul]
    have h := layer_groups D.D.family D.D.layer τ D.D.group 3 (by norm_num)
      (fun p=>div_nonneg (hΔ p) (Nat.cast_nonneg _)) hg hF hgood
    have hh:=h.trans (source_grouping_budget v hv D.D.depth G hm hG)
    rw [sum_congr rfl he]
    exact hh
  have hp (f : Fin D.D.depth→P) (hf : f∈D.D.family) : Real.exp (-v*(D.D.depth:ℝ))≤∏p∈col f,τ p := by
    rw [he f hf]
    calc
      _ = ∏_i : Fin D.D.depth,Real.exp (-v) := by rw [prod_const,card_univ,Fintype.card_fin,←Real.exp_nat_mul];congr 1;ring
      _ ≤ _ := prod_le_prod₀ (fun _ _=>(Real.exp_pos _).le) (fun i _=>hr (f i))
  have hcard : (D.D.family.card:ℝ)*Real.exp (-v*(D.D.depth:ℝ)) ≤ w^16 := by
    calc
      _ = ∑_f∈D.D.family,Real.exp (-v*(D.D.depth:ℝ)) := by simp
      _ ≤ _ := (sum_le_sum hp).trans hs
  have htail : T≤Real.exp (-v*(D.D.depth:ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hA : 0 ≤ v/Real.sqrt (Real.log v) := by positivity
    have hv' : 0≤v := by linarith
    have hX := mul_le_mul_of_nonneg_right (show (D.D.depth:ℝ)≤(2:ℝ)/5*D.x by linarith) hv'
    nlinarith only [hX,mul_nonneg hv' hA]
  have hw : 2≤w := two_exp.trans (Real.exp_le_exp.mpr (by linarith))
  apply deterministic_bound J D.t D.b q hq D.D.family col Δ D.extra T a w M ht hw hΔ htΔ
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith)) htr
    (fun _ _ p _ r _ hp=>hc p r hp) hct hs hret _ hM ω
  exact (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)).trans hcard

end
end DotJac20261227.Eq1943LargeX
#print axioms DotJac20261227.Eq1943LargeX.all_large_x