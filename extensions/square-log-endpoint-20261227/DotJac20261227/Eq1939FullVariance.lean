import DotJac20261227.Eq1939UniformLow
import DotJac20261227.Eq1942SourceRows

open Filter Finset
open scoped BigOperators
namespace DotJac20261227.Eq1939FullVariance
noncomputable section
set_option maxHeartbeats 5000000
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1939UniformLow DotJac20261227.Eq1939Variance
open DotJac20261227.Eq1942SourceRows DotJac20261227.Eq175Grouping DotJac20261227.Eq175Numeric
open DotJac20261227.Eq1944Integrated
open JacobsthalQueue.ResidueMoments JacobsthalQueue.ConditionedColumn
open JacobsthalQueue.ColumnExpectation JacobsthalQueue.ColumnJointMoments
variable {P : Type*} [Fintype P] [LinearOrder P]

omit [Fintype P] in
theorem sum_mean_bound {m G : ℕ} (J : ℕ) (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (q : P→ℕ) (_hq : ∀p,0<q p) (Δ : P→ℝ) (hΔ : ∀p,0≤Δ p)
    (F : Finset (Fin m→P)) (D : Fin m→Finset P) (g : P→Fin G)
    (hg : Monotone g) (hF : ∀f∈F,StrictMono f ∧ ∀i,f i∈D i)
    (hgood : ∀i j,∑p∈(D i).filter (fun p=>g p=j),Δ p/(q p:ℝ)≤3) :
    ∑f∈F,μ J A q Δ f ≤ mass J A*((3:ℝ)^m*(2:ℝ)^(m+G)) := by
  classical
  have hM := mass_nonneg J A hA
  let τ:=fun p=>Δ p/(q p:ℝ)
  have he : ∑f∈F,μ J A q Δ f = mass J A*(∑f∈F,∏i,τ (f i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro f hf
    unfold μ
    rw [mul_div_assoc,←prod_div_distrib]
    change mass J A*(∏p∈col f,τ p)=_
    rw [col,prod_image (hF f hf).1.injective.injOn]
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (layer_groups F D τ g 3 (by norm_num) (fun p=>div_nonneg (hΔ p) (Nat.cast_nonneg _)) hg hF hgood) hM

/-- Exact second identity estimate (1939) for the actual independent
residue population. Inputs are the actual qualifying selected layers and
the numerical geometric conditions (1918),(1921),(1940). Neither a mean,
variance, moment, nor conditional-count bound is an input. -/
theorem original_variance (b0 : ℝ) (hb0 : 0<b0) (N : ℕ) :
    ∀ᶠ v : ℝ in atTop,∀ (m G J : ℕ) (A : Finset ℕ),
      (m:ℝ)≤8*v+1 → (G:ℝ)≤v+4 →
      (∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v) →
      (J:ℝ)≤ mass J A*Real.exp v/2 →
      ∀ (q : P→ℕ),(∀p,0<q p) →
      (∀p r : P,p≠r→(q p).Coprime (q r)) →
      (∀t∈A,∀p,t.Coprime (q p)) →
      ∀ (F : Finset (Fin m→P)) (D : Fin m→Finset P) (g : P→Fin G),
      Monotone g → (∀f∈F,StrictMono f ∧ ∀i,f i∈D i) →
      (∀f∈F,∀g∈F,((col f∩col g).card:ℝ)≤(v/Real.sqrt (Real.log v))/4 →
        Real.exp (v*(v/Real.sqrt (Real.log v))/4)≤(J:ℝ)/(∏p∈col f∩col g,(q p:ℝ))) →
      ∀ (Δ : P→ℝ),(∀p,1≤Δ p) →
      (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      (∀f∈F,(∏p∈col f,Δ p)≤(J:ℝ)*Real.exp (-(v*(v/Real.sqrt (Real.log v))/2))) →
      (∀i j,∑p∈(D i).filter (fun p=>g p=j),Δ p/(q p:ℝ)≤3) →
      ∑ω∈pop A q,((∑f∈F,Z J A q Δ f ω)-(∑f∈F,μ J A q Δ f))^2 ≤
        ((pop A q).card:ℝ)*((mass J A)^2*Real.exp (-(N:ℝ)*v)) := by
  classical
  let L := N+40
  filter_upwards [low_population_cov_uniform (P:=P) L,
    original_large_sum (P:=P) b0 hb0 L,eventually_ge_atTop (6:ℝ)] with v hsmall hlarge hv
  intro m G J A hm hG hA hj q hq hc hcop F D g hg hF hgeo Δ hΔ hratio hret hgood
  let M:=mass J A
  let ε:=Real.exp (-(L:ℝ)*v)
  let B:=M*ε
  let large:=fun f g : Fin m→P => (v/Real.sqrt (Real.log v))/4<((col f∩col g).card:ℝ)
  have hM : 0≤M := mass_nonneg J A (fun t ht=>(hA t ht).1)
  have hp := population_pos A (fun t ht=>(hA t ht).1) q hq
  have hΔ0 : ∀p,0≤Δ p := fun p=>by linarith [hΔ p]
  have hμ : ∀f∈F,0≤μ J A q Δ f := fun f _=>
    div_nonneg (mul_nonneg hM (prod_nonneg (fun p _=>hΔ0 p))) (prod_nonneg (fun p _=>Nat.cast_nonneg _))
  have hmeans : ∀f∈F,mean (pop A q) (Z J A q Δ f)=μ J A q Δ f :=
    fun f _=>actual_mean J A (fun t ht=>(hA t ht).1) q hq Δ f
  have hs (f : Fin m→P) (hf : f∈F) (g : Fin m→P) (hgf : g∈F) (hl : ¬large f g) :
      |∑ω∈pop A q,(Z J A q Δ f ω-μ J A q Δ f)*(Z J A q Δ g ω-μ J A q Δ g)| ≤
      ((pop A q).card:ℝ)*(ε^2*μ J A q Δ f*μ J A q Δ g) :=
    hsmall m J A hA q hq hc hcop Δ hΔ0 f g (hgeo f hf g hgf (le_of_not_gt hl))
  have hb (f : Fin m→P) (hf : f∈F) :
      ∑ω∈pop A q,Z J A q Δ f ω*(∑r∈F.filter (large f),Z J A q Δ r ω) ≤
        ((pop A q).card:ℝ)*μ J A q Δ f*B := by
    apply large_population_sum J A (fun t ht=>(hA t ht).1) q hq Δ hΔ0 _ f B
    intro σ fixed
    let T:=F.filter (large f)
    let S:=survivorCount J A σ
    have hU : (col f).card ≤ m := by
      simpa only [col,card_univ,Fintype.card_fin] using (card_image_le (s:=(univ : Finset (Fin m))) (f:=f))
    have hh (r : Fin m→P) (hr : r∈T) : (v/Real.sqrt (Real.log v))/4≤((col r∩col f).card:ℝ) := by
      rw [inter_comm]
      exact (mem_filter.mp hr).2.le
    have hS : ∀j∈S,j≤J := by
      intro j hj
      exact (mem_range.mp (mem_filter.mp hj).1).le
    have hrow := hlarge m G J M hm hG hM hj S hS q hq hc T (col f) D g hU hg
      (fun r hr=>hF r (mem_filter.mp hr).1) hh Δ hΔ hratio (fun r hr=>hret r (mem_filter.mp hr).1) hgood fixed
    dsimp only at hrow
    let Q:=Fintype.piFinset (allowed (col f) fixed)
    have hQ : 0<(Q.card:ℝ) := by
      exact_mod_cast card_pos.mpr ⟨fixed,Fintype.mem_piFinset.mpr (fun p=>by by_cases h:p∈col f <;> simp [allowed,h])⟩
    change ∑ω∈Q,∑r∈T,Z J A q Δ r (σ,ω)≤_
    rw [mul_comm]
    apply (div_le_iff₀ hQ).mp
    exact hrow
  have hvar := raw_variance (pop A q) F (Z J A q Δ) (μ J A q Δ) large
    hp hμ hmeans ε B (Real.exp_pos _).le hs hb
  have hsum : ∑f∈F,μ J A q Δ f≤M*Real.exp (16*v) :=
    (sum_mean_bound J A (fun t ht=>(hA t ht).1) q hq Δ hΔ0 F D g hg hF hgood).trans
      (mul_le_mul_of_nonneg_left (source_grouping_budget v hv m G hm hG) hM)
  have hsum0 : 0≤∑f∈F,μ J A q Δ f := sum_nonneg hμ
  have hex1 : ε^2*(∑f∈F,μ J A q Δ f)^2≤M^2*Real.exp (-(N:ℝ)*v-v) := by
    calc
      _ ≤ ε^2*(M*Real.exp (16*v))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 hsum _) (sq_nonneg _)
      _ = M^2*Real.exp ((-2*(L:ℝ)+32)*v) := by
        dsimp [ε]
        rw [mul_pow,←Real.exp_nat_mul,←Real.exp_nat_mul]
        rw [show Real.exp ((-2*(L:ℝ)+32)*v)=Real.exp (2*(-(L:ℝ)*v))*Real.exp (2*(16*v)) by rw [←Real.exp_add];congr 1;ring]
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [L];push_cast;nlinarith)) (sq_nonneg _)
  have hex2 : B*(∑f∈F,μ J A q Δ f)≤M^2*Real.exp (-(N:ℝ)*v-v) := by
    calc
      _ ≤ B*(M*Real.exp (16*v)) := mul_le_mul_of_nonneg_left hsum (mul_nonneg hM (Real.exp_pos _).le)
      _ = M^2*Real.exp ((-(L:ℝ)+16)*v) := by
        dsimp [B,ε]
        rw [show Real.exp ((-(L:ℝ)+16)*v)=Real.exp (-(L:ℝ)*v)*Real.exp (16*v) by rw [←Real.exp_add];congr 1;ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [L];push_cast;nlinarith)) (sq_nonneg _)
  apply hvar.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ 2*M^2*Real.exp (-(N:ℝ)*v-v) := by linarith only [hex1,hex2]
    _ = M^2*Real.exp (-(N:ℝ)*v)*(2*Real.exp (-v)) := by rw [Real.exp_sub,Real.exp_neg];ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right (by positivity)
      rw [Real.exp_neg,←div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      simpa only [one_mul] using two_exp.trans (Real.exp_le_exp.mpr (by linarith))

end
end DotJac20261227.Eq1939FullVariance
#print axioms DotJac20261227.Eq1939FullVariance.sum_mean_bound
#print axioms DotJac20261227.Eq1939FullVariance.original_variance