import DotJac20261227.Eq232IndependentDensity

import DotJac20261227.Eq1941ActualColumn

import DotJac20261227.Eq1939UniformLow

import DotJac20261227.Eq1942SourceRows


/-! Moving population quantifier repair. No threshold depending on its type. -/

universe uP uB uT uK

open Filter Finset

open scoped BigOperators


namespace DotJac20261227.Eq1941ActualColumn

noncomputable section

set_option maxHeartbeats 5000000

open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ConditionedColumn

open DotJac20261227.Eq1941ActualCRT DotJac20261227.Eq1941Integrated DotJac20261227.Bonferroni177

theorem true_column_count_all (N : ℕ) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [DecidableEq P],
    ∀ (J : ℕ) (A : Finset ℕ) (a : ℕ→ℕ),
    (∀p∈A,p.Prime ∧ (p:ℝ)≤Real.exp v) →
    ∀ (q : P→ℕ), (∀p,0<q p) →
    ∀ (I : Finset P), (∀p∈I,∀t∈I,p≠t→(q p).Coprime (q t)) →
    (∀s∈A,∀p∈I,s.Coprime (q p)) →
    Real.exp (v*(v/Real.sqrt (Real.log v))/4) ≤ (J:ℝ)/(∏p∈I,(q p:ℝ)) →
    ∀fixed : ∀p,Fin (q p),
      |((hitPositions (actualSmall J A a) q I fixed).card:ℝ)-
        ((J:ℝ)*(∏t∈A,(1-(t:ℝ)⁻¹)))/(∏p∈I,(q p:ℝ))| ≤
        Real.exp (-(N:ℝ)*v)*((J:ℝ)*(∏t∈A,(1-(t:ℝ)⁻¹)))/(∏p∈I,(q p:ℝ)) := by
  filter_upwards [true_sieved_progression N] with v h
  intro P _ _
  classical
  intro J A a hA q hq I hc hs hlarge fixed
  let d:=∏p∈I,q p
  have hd : 0<d := prod_pos (fun p _=>hq p)
  have hdc : ∀s∈A,d.Coprime s := fun s hs' =>
    (Nat.coprime_prod_right_iff.mpr (hs s hs')).symm
  obtain ⟨b,hb⟩ := actual_column_crt q hq I fixed hc
  have hset :
      hitPositions (actualSmall J A a) q I fixed =
        (prog J d b).filter (fun n=>∀t∈A,¬n≡a t [MOD t]) := by
    ext n
    simp only [hitPositions,actualSmall,prog,mem_filter]
    rw [hb]
    tauto
  have hzero (n : ℕ) : (hitSet A (fun t n=>n≡a t [MOD t]) n).card=0 ↔
      ∀t∈A,¬n≡a t [MOD t] := by
    rw [card_eq_zero]
    simp [hitSet,Finset.filter_eq_empty_iff]
  have hmass : (survivingMass A (prog J d b) (fun _ => 1) (fun t n=>n≡a t [MOD t])) =
      ((hitPositions (actualSmall J A a) q I fixed).card:ℝ) := by
    unfold survivingMass
    simp_rw [hzero]
    rw [← sum_filter,← hset]
    simp
  have hlocal := h J d b hd (by simpa [d] using hlarge) A hA hdc a
  rw [hmass] at hlocal
  convert hlocal using 1 <;> simp only [d,Nat.cast_prod] <;> ring

end

end DotJac20261227.Eq1941ActualColumn

#print axioms DotJac20261227.Eq1941ActualColumn.true_column_count_all


namespace DotJac20261227.Eq1939UniformLow

noncomputable section

set_option maxHeartbeats 5000000

open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1941ActualColumn

open DotJac20261227.Eq1939SmallOverlap DotJac20261227.Eq1944Integrated

open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ColumnExpectation

theorem low_population_cov_uniform_all (N : ℕ) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P],
    ∀ (m J : ℕ) (A : Finset ℕ),
    (∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v) →
    ∀ (q : P→ℕ),(∀p,0<q p) →
    (∀p r : P,p≠r→(q p).Coprime (q r)) →
    (∀t∈A,∀p,t.Coprime (q p)) →
    ∀ (Δ : P→ℝ),(∀p,0≤Δ p) →
    ∀ f g : Fin m→P,
    Real.exp (v*(v/Real.sqrt (Real.log v))/4)≤(J:ℝ)/(∏p∈col f∩col g,(q p:ℝ)) →
    |∑ω∈pop A q,(Z J A q Δ f ω-μ J A q Δ f)*(Z J A q Δ g ω-μ J A q Δ g)| ≤
    ((pop A q).card:ℝ)*((Real.exp (-(N:ℝ)*v))^2*μ J A q Δ f*μ J A q Δ g) := by
  filter_upwards [true_column_count_all.{uP} N] with v hv
  intro P _ _
  classical
  have hv := hv P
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

#print axioms DotJac20261227.Eq1939UniformLow.low_population_cov_uniform_all


namespace DotJac20261227.Eq1942SourceRows

noncomputable section

set_option maxHeartbeats 5000000

open DotJac20261227.Eq1942Rows DotJac20261227.Eq175Grouping DotJac20261227.Eq175Numeric

open DotJac20261227.Eq1944Integrated DotJac20261227.Eq175PatternSum

open JacobsthalQueue.ConditionedColumn JacobsthalQueue.ColumnJointMoments

theorem original_large_sum_all (b0 : ℝ) (hb0 : 0<b0) (N : ℕ) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P],
    ∀ (m G J : ℕ) (M : ℝ),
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
  filter_upwards [large_budget b0 hb0 N,eventually_ge_atTop (6:ℝ)] with v hbud hv
  intro P _ _
  classical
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

#print axioms DotJac20261227.Eq1942SourceRows.original_large_sum_all


namespace DotJac20261227.Eq1939FullVariance

noncomputable section

set_option maxHeartbeats 5000000

open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1939UniformLow DotJac20261227.Eq1939Variance

open DotJac20261227.Eq1942SourceRows DotJac20261227.Eq175Grouping DotJac20261227.Eq175Numeric

open DotJac20261227.Eq1944Integrated

open JacobsthalQueue.ResidueMoments JacobsthalQueue.ConditionedColumn

open JacobsthalQueue.ColumnExpectation JacobsthalQueue.ColumnJointMoments

theorem original_variance_all (b0 : ℝ) (hb0 : 0<b0) (N : ℕ) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P],
    ∀ (m G J : ℕ) (A : Finset ℕ),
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
  let L := N+40
  filter_upwards [low_population_cov_uniform_all.{uP} L,
    original_large_sum_all.{uP} b0 hb0 L,eventually_ge_atTop (6:ℝ)] with v hsmall hlarge hv
  intro P _ _
  classical
  have hsmall := hsmall P
  have hlarge := hlarge P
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

#print axioms DotJac20261227.Eq1939FullVariance.original_variance_all


namespace DotJac20261227.Eq1945Local

noncomputable section

set_option maxHeartbeats 5000000

open DotJac20261227.Eq1944Integrated DotJac20261227.Eq1944Local DotJac20261227.Eq175Grouping

open DotJac20261227.Eq175Numeric DotJac20261227.Eq232ActualH

open DotJac20261227.Eq232Conditioning

open JacobsthalQueue.ColumnExpectation JacobsthalQueue.ConditionedColumn

theorem original_H_moment_local_all (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P],
    ∀ (m k J t b G : ℕ) (x M : ℝ),
      x≥0 → (m:ℝ)≤8*v+1 → x≤4*(8*v+1)+10 →
      (k:ℝ)≤1000*(x+1)+1 → (G:ℝ)≤v+4 →
      0<M → (J:ℝ)≤M*Real.exp v/2 → 0<t →
      ∀ (q : P→ℕ),(∀p,0<q p) →
      (∀p r : P,p≠r→(q p).Coprime (q r)) →
      ∀ (F : Finset (Fin m→P)) (A : Fin m→Finset P) (g : P→Fin G),
      Monotone g → (∀f∈F,StrictMono f ∧ ∀i,f i∈A i) →
      (∀f∈F,∀p∈col f,t.Coprime (q p)) →
      ∀ (Δ : P→ℝ) (Δt : ℝ),0≤Δt → (∀p,1≤Δ p) →
      Δt/t≤Real.exp (-b0*v) → (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      (∀f∈F,Δt*(∏p∈col f,Δ p)≤
         (J:ℝ)*Real.exp (-v*(v/Real.sqrt (Real.log v))/2-(2:ℝ)/5*v*x)) →
      (∀i j,∑p∈(A i).filter (fun p=>g p=j),Δ p/(q p:ℝ)≤3) →
      let Q:=assignments q
      ∑ω∈Q,(H J t b q F col (fun f=>∏p∈col f,Δ p) Δt ω)^k ≤
       (M*Real.exp (23*v))^k*(Q.card:ℝ) := by
  filter_upwards [high_overlap_budgets b0 hb0,eventually_ge_atTop (6:ℝ)] with v hbud hv
  intro P _ _
  classical
  intro m k J t b G x M hx hm hxhi hk hG hM hJ ht q hq hc F A g hg hF hct
    Δ Δt htΔ hΔ h1 h2 h3 hgood
  dsimp only
  let a:=Real.exp (-b0*v)
  let tail:=Real.exp (-v*(v/Real.sqrt (Real.log v))/2-(2:ℝ)/5*v*x)
  let W:ℝ:= 3^m*2^(m+G)
  have ha : 0<a := Real.exp_pos _
  have ha1 : a≤1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb0.le (show 0≤v by linarith)])
  have hW : W≤Real.exp (16*v) := source_grouping_budget v hv m G hm hG
  have hcard (f : Fin m→P) (hf : f∈F) : (col f).card≤ m := by
    simpa [col] using card_image_le (s:=Finset.univ) (f:=f)
  have hproj (j : ℕ) (U B : Finset P) (T : Finset (Fin m))
      (hB : B∈U.powersetCard j) (hT : T∈(Finset.univ : Finset (Fin m)).powersetCard j) :
      ∑r∈(DotJac20261227.Eq175PatternSum.fibre F U B T).image
          (DotJac20261227.Eq175PatternSum.projectFree T),
        ∏i,Δ (r i)/(q (r i):ℝ)≤W := by
    exact projected_groups F A (fun p=>Δ p/(q p:ℝ)) g 3 (by norm_num)
      (fun p=>div_nonneg (by linarith [hΔ p]) (Nat.cast_nonneg _)) hg hF hgood U B T
  apply H_moment_from_rectangles J t b k m q F col (fun f=>∏p∈col f,Δ p)
    Δt (M*Real.exp (23*v)) (fun f _=>prod_nonneg (fun p _=>by linarith [hΔ p]))
    htΔ (by positivity) hcard
  intro U hU fixed
  let Q:=Fintype.piFinset (allowed U fixed)
  have hQ : 0<(Q.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨fixed,Fintype.mem_piFinset.mpr (fun p=>by by_cases hp:p∈U <;> simp [allowed,hp])⟩
  have h3' (f : Fin m→P) (hf : f∈F) :
      Δt*(∏p∈col f∩U,Δ p) ≤ (J:ℝ)*tail := by
    have hprod : (∏p∈col f∩U,Δ p)≤∏p∈col f,Δ p := by
      have he := prod_sdiff (f:=Δ) (show col f∩U⊆col f from inter_subset_left)
      rw [←he]
      have hge : (1:ℝ)≤∏p∈col f\(col f∩U),Δ p := by
        calc
          _ = ∏_p∈col f\(col f∩U),(1:ℝ) := by simp
          _ ≤ _ := prod_le_prod₀ (fun p _=>by norm_num) (fun p _=>hΔ p)
      exact le_mul_of_one_le_left (prod_nonneg (fun p _=>by linarith [hΔ p])) hge
    exact (mul_le_mul_of_nonneg_left hprod htΔ).trans (h3 f hf)
  have hcond := conditional_H_local F U q hq (fun f hf=>(hF f hf).1)
    J t b ht hc hct Δ Δt a a tail W ha.le ha.le (Real.exp_pos _).le
    (fun p=>by linarith [hΔ p]) htΔ h1 h2 h3' (by positivity)
    (fun j B T hB hT=>hproj j U B T hB hT) fixed
  dsimp only at hcond
  obtain ⟨hP,hT⟩ := hbud m k U.card x hx hm hxhi hk hU
  let Psum:=∑j∈range (m+1),(Nat.choose U.card j:ℝ)*(Nat.choose m j:ℝ)*a^j
  let Tsum:=∑j∈range (m+1),(Nat.choose U.card j:ℝ)*(Nat.choose m j:ℝ)
  have hP0 : 0≤Psum := sum_nonneg (fun _ _=>by positivity)
  have hc' : a*Psum+tail*Tsum≤Real.exp (6*v)+1 := by
    exact add_le_add ((mul_le_mul_of_nonneg_right ha1 hP0).trans (by simpa only [Psum,a,neg_mul,one_mul] using hP)) hT
  have hJ0 : 0≤(J:ℝ) := Nat.cast_nonneg _
  have he6 : 1≤Real.exp (6*v) := Real.one_le_exp (by linarith)
  change (∑ω∈Q,H J t b q F col (fun f=>∏p∈col f,Δ p) Δt ω)≤_
  apply (div_le_iff₀ hQ).mp
  apply hcond.trans
  calc
    _ ≤ (J:ℝ)*Real.exp (16*v)*(Real.exp (6*v)+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hW hJ0) hc' (by positivity) (by positivity)
    _ ≤ (J:ℝ)*Real.exp (16*v)*(2*Real.exp (6*v)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = 2*(J:ℝ)*Real.exp (22*v) := by
      rw [show Real.exp (22*v)=Real.exp (16*v)*Real.exp (6*v) by rw [←Real.exp_add];congr 1;ring]
      ring
    _ ≤ M*Real.exp v*Real.exp (22*v) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,←Real.exp_add];congr 2;ring

end

end DotJac20261227.Eq1945Local

#print axioms DotJac20261227.Eq1945Local.original_H_moment_local_all


namespace DotJac20261227.Eq232IndependentDensity

noncomputable section

set_option maxHeartbeats 5000000

open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1939FullVariance

open DotJac20261227.Eq1945Local DotJac20261227.Eq232FiniteTests

open DotJac20261227.Eq232ActualH DotJac20261227.Eq1944Integrated

open JacobsthalQueue.ColumnExpectation

theorem independent_bad_all (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P] (B : Type uB) [DecidableEq B] (T : Type uT) [DecidableEq T] (K : Type uK) [DecidableEq K],
    ∀ (G J : ℕ) (A : Finset ℕ),
      (G:ℝ)≤v+4 → (∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v) →
      0 < mass J A → (J:ℝ)≤ mass J A*Real.exp v/2 →
      ∀ (q : P→ℕ),(∀p,0<q p) → (∀p r : P,p≠r→(q p).Coprime (q r)) →
      (∀t∈A,∀p,t.Coprime (q p)) →
      ∀ (Δ : P→ℝ),(∀p,1≤Δ p) → (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      ∀ (bs : Finset B) (ts : Finset T) (bands : Finset K)
        (D : B → Columns (P:=P) G) (Y : T → HTest (P:=P) G)
        (band : T→K) (index : K→ℕ),
      (∀i∈bs,qualified (D i) v q Δ ∧ Wgeometry (D i) v J q Δ) →
      (∀j∈ts,qualified (Y j).D v q Δ ∧ Hgeometry (Y j) v b0 J q Δ) →
      (∀j∈ts,band j∈bands) →
      (bs.card:ℝ)≤(Real.exp v)^2 → (bands.card:ℝ)≤(Real.exp v)^2 →
      (∀l∈bands,((ts.filter (band ·=l)).card:ℝ)≤(Real.exp v)^(2*(index l+1))) →
      (∀j∈ts,1000*(index (band j)+1)≤(Y j).order) →
      ((actualBad bs ts D Y J A q Δ (Real.exp v)).card:ℝ) ≤
        ((pop A q).card:ℝ)*(2/(Real.exp v)^500) := by
  filter_upwards [original_variance_all.{uP} b0 hb0 1000,
    original_H_moment_local_all.{uP} b0 hb0,eventually_ge_atTop (0:ℝ)] with v hvar hhigh hv
  intro P _ _ B _ T _ K _
  classical
  have hvar := hvar P
  have hhigh := hhigh P
  intro G J A hG hA hM hJ q hq hc hcop Δ hΔ hratio bs ts bands D Y band index
    hD hY hmaps hb hk hn horder
  let w:=Real.exp v
  let M:=mass J A
  have hw : 1≤w := Real.one_le_exp hv
  have hfW (i : B) (hi : i∈bs) :
      ∑ω∈pop A q,(Wobs (D i) J A q Δ ω - Wtarget (D i) J A q Δ)^2≤
      ((pop A q).card:ℝ)*(1*M^2/w^1000) := by
    obtain ⟨⟨hm,hg,hF,hgood⟩,hgeo,hret⟩ := hD i hi
    have hv' := hvar (D i).depth G J A hm hG hA hJ q hq hc hcop (D i).family
      (D i).layer (D i).group hg hF hgeo Δ hΔ hratio hret hgood
    have he : Real.exp (-(1000:ℝ)*v)=1/(w^1000) := by
      dsimp [w]
      rw [←Real.exp_nat_mul,one_div,←Real.exp_neg]
      push_cast
      rw [neg_mul]
    unfold Wobs Wtarget
    apply hv'.trans_eq
    simp only [Nat.cast_ofNat]
    rw [he]
    ring
  have hfH (j : T) (hj : j∈ts) :
      ∑ω∈pop A q,Hobs (Y j) J A q Δ ω ^ (Y j).order ≤
      ((pop A q).card:ℝ)*(M*w^23)^((Y j).order) := by
    obtain ⟨⟨hm,hg,hF,hgood⟩,hx,hxhi,hk,ht,hct,htΔ,h1,hret⟩:=hY j hj
    have hh := hhigh (Y j).D.depth (Y j).order J (Y j).t (Y j).b G (Y j).x M
      hx hm hxhi hk hG hM hJ ht q hq hc (Y j).D.family (Y j).D.layer (Y j).D.group hg hF
      hct Δ (Y j).extra htΔ hΔ h1 hratio hret hgood
    dsimp only at hh
    have h' :
      ∑ω∈assignments q,(H J (Y j).t (Y j).b q (Y j).D.family col
        (fun f=>∏p∈col f,Δ p) (Y j).extra ω)^((Y j).order) ≤
      (M*w^23)^((Y j).order)*((assignments q).card:ℝ) := by
      simpa only [w,←Real.exp_nat_mul,Nat.cast_ofNat,mul_comm (23:ℝ) v] using hh
    unfold pop Hobs
    rw [sum_product,card_product,Nat.cast_mul]
    simp only [sum_const,nsmul_eq_mul,card_univ]
    have he := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (Fintype.card (Eq1939SourceVariance.Small A)))
    nlinarith only [he]
  have hpos (j : T) (hj : j∈ts) (ω : Eq1939SourceVariance.Small A × (∀p,Fin (q p))) (_hω : ω∈pop A q) :
      0≤Hobs (Y j) J A q Δ ω :=
    by
      obtain ⟨_,_,_,_,_,hΔt,_,_⟩:=(hY j hj).2
      exact Eq232ActualH.nonneg hΔt (fun f _=>prod_nonneg (fun p _=>by linarith [hΔ p])) _
  unfold actualBad
  simpa only [w,M,show (1:ℝ)+1=2 by norm_num] using
    full_test_budget (pop A q) bs ts bands band index
      (fun i=>Wobs (D i) J A q Δ) (fun i=>Wtarget (D i) J A q Δ)
      (fun j=>Hobs (Y j) J A q Δ) (fun j=>(Y j).order)
      M w 1 hM hw (by norm_num) hpos hfW hfH hmaps hb hk hn horder

end

end DotJac20261227.Eq232IndependentDensity

#print axioms DotJac20261227.Eq232IndependentDensity.independent_bad_all
