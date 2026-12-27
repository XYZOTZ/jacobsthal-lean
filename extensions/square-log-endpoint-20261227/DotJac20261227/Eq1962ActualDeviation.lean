import DotJac20261227.Eq1962ActualSplit
import DotJac20261227.Eq232IndependentDensity

open Filter Finset
open scoped BigOperators
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosVarianceLargeMap OAI.Erdos970.ErdosVarianceSmallModel
open OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceLargeCount

namespace DotJac20261227.Eq1962ActualDeviation
noncomputable section
open DotJac20261227.Eq1962SparsePattern DotJac20261227.Eq1962SparseAffine
open DotJac20261227.Eq1962SparsePrimeBin DotJac20261227.Eq1962SparseLaw
open DotJac20261227.Eq1962ActualSplit DotJac20261227.Eq232IndependentDensity
open DotJac20261227.Eq1939SourceVariance
set_option maxHeartbeats 8000000

variable {P : Type*} [Fintype P] [LinearOrder P]

/-- The actual small/large independent assignments are lifted to CRT
moduli T0/T1 by actual divisibility by H, canonically. Therefore the true (1933), small-x (1934) bad
sets transfer to the actual source-prime-bin event (1959), with uniform
arbitrary error constant, instead of assuming rarity on the sampled primes.
The geometric hypotheses are those of §175/(1959) and exact layer
qualification; no moment, independent-density or actual prime-bin rarity
is assumed. Large-x tests are handled separately by (1943). -/
theorem actual_deviation {B T K : Type*} [DecidableEq B] [DecidableEq T] [DecidableEq K]
    (b0 L ε : ℝ) (hb0 : 0<b0) (hε : 0<ε) :
    ∃ R0 : ℝ,1<R0 ∧ ∀ᶠ v : ℝ in atTop,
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
  filter_upwards [htransfer,independent_bad (P:=P) (B:=B) (T:=T) (K:=K) b0 hb0] with v ht hi
  intro R xi Zs hR hxi hxi1 hlog hxi0 hZ hzlog H G J A hH hG hAs hA hM hJ
    q hq hc hcop h0 h1 hsq hdiv hcp hHlo hHhi hmod C0 hC0 hheight hP beta delta qu uH
    Δ hΔ hratio bs ts bands D Y band index hD hY hm hb hk hn horder
  apply ht R xi Zs hR hxi hxi1 hlog hxi0 hZ hzlog H (sourceT0 A q H) (sourceT1 A q H) hH h0 h1 hsq hdiv hcp
    hHlo hHhi hmod C0 hC0 hheight hP beta delta qu uH
  apply sourceForbidden_budget A hA q hq hc hcop H _ _ h0 h1
  exact hi G J A hG hAs hM hJ q hq hc hcop Δ hΔ hratio bs ts bands D Y band index hD hY hm hb hk hn horder

end
end DotJac20261227.Eq1962ActualDeviation
#print axioms DotJac20261227.Eq1962ActualDeviation.actual_deviation