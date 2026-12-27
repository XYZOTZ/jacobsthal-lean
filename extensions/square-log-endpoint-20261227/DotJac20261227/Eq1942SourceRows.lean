import DotJac20261227.Eq1942Rows
import DotJac20261227.Eq175Grouping
import DotJac20261227.Eq175Numeric

open Filter Finset
open scoped BigOperators
namespace DotJac20261227.Eq1942SourceRows
noncomputable section
open DotJac20261227.Eq1942Rows DotJac20261227.Eq175Grouping DotJac20261227.Eq175Numeric
open DotJac20261227.Eq1944Integrated DotJac20261227.Eq175PatternSum
open JacobsthalQueue.ConditionedColumn JacobsthalQueue.ColumnJointMoments

theorem large_budget (b0 : ℝ) (hb0 : 0<b0) (N : ℕ) :
    ∀ᶠ v : ℝ in atTop,∀m:ℕ,(m:ℝ)≤8*v+1 →
      ∀J M : ℝ,0≤J → 0≤M → J≤M*Real.exp v/2 →
      J*(Real.exp (-(b0*v*(v/Real.sqrt (Real.log v))/4))+
         Real.exp (-(v*(v/Real.sqrt (Real.log v))/2)))*
        Real.exp (16*v)*(Real.exp (m:ℝ)*(2:ℝ)^m)≤M*Real.exp (-(N:ℝ)*v) := by
  let L:ℝ:=(N:ℝ)+34
  filter_upwards [eventually_ge_atTop (6:ℝ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (max (4*L/b0) (2*L))] with v hv hs
  intro m hm J M hJ hM hj
  have vp : 0<v := by linarith
  have hA := hs.trans (A_lower v (by linarith : 1<v))
  have h1 : 4*L/b0≤v/Real.sqrt (Real.log v) := (le_max_left _ _).trans hA
  have h2 : 2*L≤v/Real.sqrt (Real.log v) := (le_max_right _ _).trans hA
  have h1' : 4*L≤(v/Real.sqrt (Real.log v))*b0 := (div_le_iff₀ hb0).mp h1
  have hp1 := mul_le_mul_of_nonneg_left h1' vp.le
  have hp2 := mul_le_mul_of_nonneg_left h2 vp.le
  have ha : Real.exp (-(b0*v*(v/Real.sqrt (Real.log v))/4))≤Real.exp (-L*v) :=
    Real.exp_le_exp.mpr (by nlinarith only [hp1])
  have ht : Real.exp (-(v*(v/Real.sqrt (Real.log v))/2))≤Real.exp (-L*v) :=
    Real.exp_le_exp.mpr (by nlinarith only [hp2])
  have hcomb : Real.exp (m:ℝ)*(2:ℝ)^m≤Real.exp (16*v) := by
    calc
      _ ≤ Real.exp (m:ℝ)*(Real.exp (7/10))^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) two_exp _) (Real.exp_pos _).le
      _ = Real.exp ((m:ℝ)+(m:ℝ)*(7/10)) := by rw [←Real.exp_nat_mul,←Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ J*(2*Real.exp (-L*v))*Real.exp (16*v)*Real.exp (16*v) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [ha,ht]) hJ) (Real.exp_pos _).le)
        hcomb (by positivity) (by positivity)
    _ ≤ M*Real.exp v*Real.exp (-L*v)*Real.exp (16*v)*Real.exp (16*v) := by
      have hj' : 2*J≤M*Real.exp v := by linarith
      have h := mul_le_mul_of_nonneg_right hj' (show 0≤Real.exp (-L*v)*Real.exp (16*v)*Real.exp (16*v) by positivity)
      nlinarith only [h]
    _ = M*Real.exp ((1-L+16+16)*v) := by
      rw [show Real.exp ((1-L+16+16)*v)=Real.exp v*Real.exp (-L*v)*Real.exp (16*v)*Real.exp (16*v) by rw [←Real.exp_add,←Real.exp_add,←Real.exp_add];congr 1;ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [L];nlinarith)) hM

variable {P : Type*} [Fintype P] [LinearOrder P]

/-- Actual source (1942): the entire conditional sum of the truly
large-overlap selected columns is negligible to arbitrarily fixed power.
S may be any actual presieved subset, uniform over all fixed old residues. -/
theorem original_large_sum (b0 : ℝ) (hb0 : 0<b0) (N : ℕ) :
    ∀ᶠ v : ℝ in atTop,∀ (m G J : ℕ) (M : ℝ),
      (m:ℝ)≤8*v+1 → (G:ℝ)≤v+4 → 0≤M → (J:ℝ)≤M*Real.exp v/2 →
      ∀ (S : Finset ℕ),(∀j∈S,j≤J) →
      ∀ (q : P→ℕ),(∀p,0<q p) → (∀p r : P,p≠r→(q p).Coprime (q r)) →
      ∀ (F : Finset (Fin m→P)) (U : Finset P) (A : Fin m→Finset P) (g : P→Fin G),
      U.card ≤ m → Monotone g → (∀f∈F,StrictMono f ∧ ∀i,f i∈A i) →
      (∀f∈F,(v/Real.sqrt (Real.log v))/4≤((col f∩U).card:ℝ)) →
      ∀ (Δ : P→ℝ),(∀p,1≤Δ p) →
      (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      (∀f∈F,(∏p∈col f,Δ p)≤(J:ℝ)*Real.exp (-(v*(v/Real.sqrt (Real.log v))/2))) →
      (∀i j,∑p∈(A i).filter (fun p=>g p=j),Δ p/(q p:ℝ)≤3) →
      ∀fixed : ∀p,Fin (q p),
      let Q:=Fintype.piFinset (allowed U fixed)
      (∑ω∈Q,∑f∈F,(∏p∈col f,Δ p)*((hitPositions S q (col f) ω).card:ℝ))/(Q.card:ℝ)≤
      M*Real.exp (-(N:ℝ)*v) := by
  classical
  filter_upwards [large_budget b0 hb0 N,eventually_ge_atTop (6:ℝ)] with v hbud hv
  intro m G J M hm hG hM hj S hS q hq hc F U A g hU hg hF hlarge Δ hΔ hr hret hgood fixed
  dsimp only
  let a0:=Real.exp (-(b0*v*(v/Real.sqrt (Real.log v))/4))
  let tail:=Real.exp (-(v*(v/Real.sqrt (Real.log v))/2))
  let W:ℝ:=3^m*2^(m+G)
  have vp:0≤v := by linarith
  have hh1 (f : Fin m→P) (hf : f∈F) : (∏p∈col f∩U,Δ p/(q p:ℝ))≤a0 := by
    calc
      _ ≤ ∏_p∈col f∩U,Real.exp (-b0*v) :=
        prod_le_prod₀ (fun p _=>div_nonneg (by linarith [hΔ p]) (Nat.cast_nonneg _)) (fun p _=>hr p)
      _ = Real.exp (((col f∩U).card:ℝ)*(-b0*v)) := by rw [prod_const,Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (hlarge f hf) (mul_nonneg hb0.le vp)])
  have hh2 (f : Fin m→P) (hf : f∈F) : (∏p∈col f∩U,Δ p)≤(J:ℝ)*tail := by
    apply le_trans _ (hret f hf)
    have he := prod_sdiff (f:=Δ) (show col f∩U⊆col f from inter_subset_left)
    rw [←he]
    have hge : (1:ℝ)≤∏p∈col f\(col f∩U),Δ p := by
      calc
        _ = ∏_p∈col f\(col f∩U),(1:ℝ) := by simp
        _ ≤ _ := prod_le_prod₀ (fun p _=>by norm_num) (fun p _=>hΔ p)
    exact le_mul_of_one_le_left (prod_nonneg (fun p _=>by linarith [hΔ p])) hge
  have hcond := conditional_large_rows S J hS F U q hq hc (fun f hf=>(hF f hf).1)
    Δ (fun p=>by linarith [hΔ p]) a0 tail W (by positivity) hU hh1 hh2 (by positivity)
    (fun j B T hB hT=>projected_groups F A (fun p=>Δ p/(q p:ℝ)) g 3 (by norm_num)
      (fun p=>div_nonneg (by linarith [hΔ p]) (Nat.cast_nonneg _)) hg hF hgood U B T) fixed
  apply hcond.trans
  apply le_trans _ (hbud m hm J M (Nat.cast_nonneg _) hM hj)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (source_grouping_budget v hv m G hm hG) (by positivity)) (by positivity)

end
end DotJac20261227.Eq1942SourceRows
#print axioms DotJac20261227.Eq1942SourceRows.large_budget
#print axioms DotJac20261227.Eq1942SourceRows.original_large_sum