import DotJac20261227.DayMovingPopulationUniform

import DotJac20261227.Eq1946ApproxSource

import DotJac20261227.Eq1962ActualDeviation

/-! Uniform moving population approximation and actual prime-bin transfer. -/

universe uP uB uT uK

open Filter Finset

open scoped BigOperators

namespace DotJac20261227.Eq1946CentralSource

noncomputable section

set_option maxHeartbeats 8000000

open DotJac20261227.Eq1946RelativeMoments DotJac20261227.Eq1946ActualRelative

open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1939Variance DotJac20261227.Eq1939FullVariance

open DotJac20261227.Eq232IndependentDensity DotJac20261227.Eq175Numeric

open DotJac20261227.Eq1939FullVariance

theorem original_central_all (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P],
    ∀ (G J : ℕ) (A : Finset ℕ),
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
  filter_upwards [original_variance_all.{uP} b0 hb0 1000,eventually_ge_atTop (6:ℝ)] with v hv h6
  intro P _ _
  classical
  have hv := hv P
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

#print axioms DotJac20261227.Eq1946CentralSource.original_central_all

namespace DotJac20261227.Eq1946HighSource

noncomputable section

set_option maxHeartbeats 8000000

open DotJac20261227.Eq1946RelativeMoments DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1946CentralSource

open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq232IndependentDensity

open DotJac20261227.Eq1945Local DotJac20261227.Eq232ActualH DotJac20261227.Eq1944Integrated

open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ColumnExpectation

open DotJac20261227.Eq1945Local

theorem original_approx_H_all (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P],
    ∀ (G J : ℕ) (A : Finset ℕ),
      (G:ℝ)≤v+4 → (∀t∈A,t.Prime) →
      0 < mass J A → (J:ℝ)≤ mass J A*Real.exp v/2 →
      ∀ (q : P→ℕ),(∀p,0<q p) → (∀p r,p≠r→(q p).Coprime (q r)) →
      ∀ (Δ : P→ℝ),(∀p,1≤Δ p) → (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      ∀ (Y : HTest (P:=P) G),qualified Y.D v q Δ → Hgeometry Y v b0 J q Δ →
      ∀ (ν : Ω A q→ℝ) (K : ℕ),Y.order*Y.D.depth≤K →
      classApprox J A q ν (uniform A q) K (Real.exp (-1000*v)) →
      integ (pop A q) ν (fun ω=>Hobs Y J A q Δ ω^Y.order) ≤
       2*(mass J A * (Real.exp v)^23)^Y.order := by
  filter_upwards [original_H_moment_local_all.{uP} b0 hb0,eventually_ge_atTop (0:ℝ)] with v hhigh hv
  intro P _ _
  classical
  have hhigh := hhigh P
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

#print axioms DotJac20261227.Eq1946HighSource.original_approx_H_all

namespace DotJac20261227.Eq1946ApproxSource

noncomputable section

set_option maxHeartbeats 8000000

open DotJac20261227.Eq1946RelativeMoments DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1946CentralSource

open DotJac20261227.Eq1946HighSource DotJac20261227.Eq1946WeightedUnion

open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq232IndependentDensity

open DotJac20261227.Eq232ActualH DotJac20261227.Eq1944Integrated DotJac20261227.Eq232FiniteTests

theorem actual_approx_bad_all (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P] (B : Type uB) [DecidableEq B] (T : Type uT) [DecidableEq T] (K : Type uK) [DecidableEq K],
    ∀ (G J : ℕ) (A : Finset ℕ),
      (G:ℝ)≤v+4 → (∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v) →
      0 < mass J A → (J:ℝ)≤ mass J A*Real.exp v/2 →
      ∀ (q : P→ℕ),(∀p,0<q p) → (∀p r,p≠r→(q p).Coprime (q r)) →
      (∀t∈A,∀p,t.Coprime (q p)) →
      ∀ (Δ : P→ℝ),(∀p,1≤Δ p) → (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      ∀ (bs : Finset B) (ts : Finset T) (bands : Finset K)
        (D : B → Columns (P:=P) G) (Y : T → HTest (P:=P) G) (band : T→K) (index : K→ℕ),
      (∀i∈bs,qualified (D i) v q Δ ∧ Wgeometry (D i) v J q Δ) →
      (∀j∈ts,qualified (Y j).D v q Δ ∧ Hgeometry (Y j) v b0 J q Δ) →
      (∀j∈ts,band j∈bands) → (bs.card:ℝ)≤(Real.exp v)^2 → (bands.card:ℝ)≤(Real.exp v)^2 →
      (∀l∈bands,((ts.filter (band ·=l)).card:ℝ)≤(Real.exp v)^(2*(index l+1))) →
      (∀j∈ts,1000*(index (band j)+1)≤(Y j).order) →
      ∀ (ν : Ω A q→ℝ) (N : ℕ), (∀ω∈pop A q,0≤ν ω) →
      (∀i∈bs,2*(D i).depth≤N) → (∀j∈ts,(Y j).order*(Y j).D.depth≤N) →
      classApprox J A q ν (uniform A q) N (Real.exp (-1000*v)) →
      massEvent (pop A q) ν (fun ω=>ω∈actualBad bs ts D Y J A q Δ (Real.exp v))≤8/(Real.exp v)^500 := by
  filter_upwards [original_central_all.{uP} b0 hb0,original_approx_H_all.{uP} b0 hb0,eventually_ge_atTop (0:ℝ)] with v hv hhigh hv0
  intro P _ _ B _ T _ K _
  classical
  have hv := hv P
  have hhigh := hhigh P
  intro G J A hG hA hM hJ q hq hc hcop Δ hΔ hratio bs ts bands D Y band index hD hY hmaps hb hk hn horder
    ν N hν hW hH hclass
  let w:=Real.exp v
  let M:=mass J A
  have hw : 1≤w := Real.one_le_exp hv0
  have hvar (i : B) (hi : i∈bs) : integ (pop A q) ν (fun ω=>(Wobs (D i) J A q Δ ω-Wtarget (D i) J A q Δ)^2)≤6*M^2/w^968 := by
    obtain ⟨hd,hg⟩:=hD i hi
    have hh := hv G J A hG hA hJ q hq hc hcop Δ hΔ hratio (D i) hd hg ν N (hW i hi) hclass
    have hExp : Real.exp (-968*v)=1/w^968 := by
      dsimp [w]
      rw [←Real.exp_nat_mul,one_div,←Real.exp_neg]
      push_cast
      rw [neg_mul]
    simpa only [M,hExp,div_eq_mul_inv,one_div,one_mul] using hh
  have hmom (j : T) (hj : j∈ts) : integ (pop A q) ν (fun ω=>Hobs (Y j) J A q Δ ω^(Y j).order)≤2*(M*w^23)^((Y j).order) := by
    obtain ⟨hd,hg⟩:=hY j hj
    exact hhigh G J A hG (fun t ht=>(hA t ht).1) hM hJ q hq hc Δ hΔ hratio (Y j) hd hg ν N (hH j hj) hclass
  have hpos (j : T) (hj : j∈ts) (ω : Ω A q) (_hω : ω∈pop A q) : 0≤Hobs (Y j) J A q Δ ω := by
    obtain ⟨_,_,_,_,_,hΔt,_,_⟩ := (hY j hj).2
    exact Eq232ActualH.nonneg hΔt (fun f _=>prod_nonneg (fun p _=>by linarith [hΔ p])) _
  let E := fun ω : Ω A q=>(∃i∈bs,M/w^6 < |Wobs (D i) J A q Δ ω-Wtarget (D i) J A q Δ|) ∨ (∃j∈ts,M*w^25<Hobs (Y j) J A q Δ ω)
  have he : massEvent (pop A q) ν (fun ω=>ω∈actualBad bs ts D Y J A q Δ w)=massEvent (pop A q) ν E := by
    unfold massEvent integ
    apply sum_congr rfl
    intro ω hω
    have hh : ω∈actualBad bs ts D Y J A q Δ w ↔ E ω := by
      simp [actualBad,above,E,M,hω]
    simp [hh]
  change massEvent (pop A q) ν (fun ω=>ω∈actualBad bs ts D Y J A q Δ w)≤8/w^500
  rw [he]
  exact approx_test_budget (pop A q) ν bs ts bands band index
    (fun i=>Wobs (D i) J A q Δ) (fun i=>Wtarget (D i) J A q Δ) (fun j=>Hobs (Y j) J A q Δ)
    (fun j=>(Y j).order) M w hM hw hν hpos hvar hmom hmaps hb hk hn horder

end

end DotJac20261227.Eq1946ApproxSource

#print axioms DotJac20261227.Eq1946ApproxSource.actual_approx_bad_all

namespace DotJac20261227.Eq1962ActualDeviation

noncomputable section

set_option maxHeartbeats 8000000

open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean

open OAI.Erdos970.ErdosVarianceLargeMap OAI.Erdos970.ErdosVarianceSmallModel

open OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceLargeCount

open DotJac20261227.Eq1962SparsePattern DotJac20261227.Eq1962SparseAffine

open DotJac20261227.Eq1962SparsePrimeBin DotJac20261227.Eq1962SparseLaw

open DotJac20261227.Eq1962ActualSplit DotJac20261227.Eq232IndependentDensity

open DotJac20261227.Eq1939SourceVariance

theorem actual_deviation_all (b0 L ε : ℝ) (hb0 : 0<b0) (hε : 0<ε) :
    ∃ R0 : ℝ,1<R0 ∧ ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P] (B : Type uB) [DecidableEq B] (T : Type uT) [DecidableEq T] (K : Type uK) [DecidableEq K],
    ∀ (R xi Zs : ℝ), R0≤R → 0<xi → xi≤1 →
      Real.exp v/(100000*v^2)≤Real.log R → 1/(4*(Real.exp v)^20)≤xi →
      2≤Zs → Real.log Zs≤Real.exp v/v^5 →
      ∀ (H G J : ℕ) (A : Finset ℕ), 2≤H →
      (G:ℝ)≤v+4 → (∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v) →
      ∀ (hA : ∀t∈A,t.Prime), 0 < mass J A → (J:ℝ)≤ mass J A*Real.exp v/2 →
      ∀ (q : P→ℕ) (hq : ∀p,0<q p) (hc : ∀p r,p≠r→(q p).Coprime (q r)),
      ∀ (hcross : ∀t∈A,∀p,t.Coprime (q p)),
      ∀ (h0 : 0<sourceT0 A q H) (h1 : 0<sourceT1 A q H), Squarefree (sourceT0 A q H) →
      (∀t : ℕ,t.Prime → t∣sourceT0 A q H → t∣H) → (sourceT1 A q H).Coprime (H*sourceT0 A q H) →
      R^((4:ℝ)/5)≤(H:ℝ) → (H:ℝ)≤R*Zs^10 →
      Real.log ((sourceT0 A q H*sourceT1 A q H:ℕ):ℝ)≤L*Real.exp v/v^10 →
      ∀ C0 : ℤ, Int.gcd C0 (H:ℤ)=1 → max (H:ℝ) (|(C0:ℝ)|/R)/(H:ℝ)≤Zs^12 →
      ∀ (hP : ∀p∈primeBin R xi,p.Prime)
        (beta : ZMod (sourceT0 A q H)) (delta : ZMod (sourceT1 A q H)) (qu uH : (ZMod (sourceT1 A q H))ˣ),
      ∀ (Δ : P→ℝ),(∀p,1≤Δ p) → (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      ∀ (bs : Finset B) (ts : Finset T) (bands : Finset K)
        (D : B → Columns (P:=P) G) (Y : T → HTest (P:=P) G) (band : T→K) (index : K→ℕ),
      (∀i∈bs,qualified (D i) v q Δ ∧ Wgeometry (D i) v J q Δ) →
      (∀j∈ts,qualified (Y j).D v q Δ ∧ Hgeometry (Y j) v b0 J q Δ) →
      (∀j∈ts,band j∈bands) →
      (bs.card:ℝ)≤(Real.exp v)^2 → (bands.card:ℝ)≤(Real.exp v)^2 →
      (∀l∈bands,((ts.filter (band ·=l)).card:ℝ)≤(Real.exp v)^(2*(index l+1))) →
      (∀j∈ts,1000*(index (band j)+1)≤(Y j).order) →
      ((event R xi H (sourceT0 A q H) (sourceT1 A q H) C0 hP (fromForbidden h0 h1 beta delta qu uH
        (sourceForbidden A hA q hq hc hcross H (actualBad bs ts D Y J A q Δ (Real.exp v))))).card:ℝ)/((primeBin R xi).card:ℝ)≤ε/(Real.exp v)^150 := by
  obtain ⟨R0,hR0,htransfer⟩ := original_test_negligible L 2 ε (by norm_num) hε
  refine ⟨R0,hR0,?_⟩
  filter_upwards [htransfer,independent_bad_all.{uP,uB,uT,uK} b0 hb0] with v ht hi
  intro P _ _ B _ T _ K _
  classical
  have hi := hi P B T K
  intro R xi Zs hR hxi hxi1 hlog hxi0 hZ hzlog H G J A hH hG hAs hA hM hJ
    q hq hc hcop h0 h1 hsq hdiv hcp hHlo hHhi hmod C0 hC0 hheight hP beta delta qu uH
    Δ hΔ hratio bs ts bands D Y band index hD hY hm hb hk hn horder
  apply ht R xi Zs hR hxi hxi1 hlog hxi0 hZ hzlog H (sourceT0 A q H) (sourceT1 A q H) hH h0 h1 hsq hdiv hcp
    hHlo hHhi hmod C0 hC0 hheight hP beta delta qu uH
  apply sourceForbidden_budget A hA q hq hc hcop H _ _ h0 h1
  exact hi G J A hG hAs hM hJ q hq hc hcop Δ hΔ hratio bs ts bands D Y band index hD hY hm hb hk hn horder

end

end DotJac20261227.Eq1962ActualDeviation

#print axioms DotJac20261227.Eq1962ActualDeviation.actual_deviation_all
