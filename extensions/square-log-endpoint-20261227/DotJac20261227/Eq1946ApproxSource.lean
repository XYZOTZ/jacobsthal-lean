import DotJac20261227.Eq1946HighSource
import DotJac20261227.Eq1946WeightedUnion

open Finset Filter
open scoped BigOperators
namespace DotJac20261227.Eq1946ApproxSource
noncomputable section
open DotJac20261227.Eq1946RelativeMoments DotJac20261227.Eq1946ActualRelative DotJac20261227.Eq1946CentralSource
open DotJac20261227.Eq1946HighSource DotJac20261227.Eq1946WeightedUnion
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq232IndependentDensity
open DotJac20261227.Eq232ActualH DotJac20261227.Eq1944Integrated DotJac20261227.Eq232FiniteTests
set_option maxHeartbeats 8000000
variable {P : Type*} [Fintype P] [LinearOrder P]

/-- Actual approximate-measure version of Lemma232 on the same source
selected families and actual testing events as the independent theorem.
Only the stated finite joint-probability comparisons are additional:
no overall event domination, moment, or normalization is assumed. -/
theorem actual_approx_bad {B T K : Type*} [DecidableEq B] [DecidableEq T] [DecidableEq K]
    (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop,∀ (G J : ℕ) (A : Finset ℕ),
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
  classical
  filter_upwards [original_central (P:=P) b0 hb0,original_approx_H (P:=P) b0 hb0,eventually_ge_atTop (0:ℝ)] with v hv hhigh hv0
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
#print axioms DotJac20261227.Eq1946ApproxSource.actual_approx_bad