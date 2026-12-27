import DotJac20261227.Eq1939FullVariance
import DotJac20261227.Eq1945Local
import DotJac20261227.Eq232FiniteTests

open Filter Finset
open scoped BigOperators
namespace DotJac20261227.Eq232IndependentDensity
noncomputable section
set_option maxHeartbeats 5000000
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq1939FullVariance
open DotJac20261227.Eq1945Local DotJac20261227.Eq232FiniteTests
open DotJac20261227.Eq232ActualH DotJac20261227.Eq1944Integrated
open JacobsthalQueue.ColumnExpectation

variable {P : Type*} [Fintype P] [LinearOrder P]

structure Columns (G : ℕ) where
  depth : ℕ
  family : Finset (Fin depth→P)
  layer : Fin depth→Finset P
  group : P→Fin G

def qualified {G : ℕ} (D : Columns (P:=P) G) (v : ℝ) (q : P→ℕ) (Δ : P→ℝ) : Prop :=
  (D.depth:ℝ)≤8*v+1 ∧ Monotone D.group ∧
  (∀f∈D.family,StrictMono f ∧ ∀i,f i∈D.layer i) ∧
  ∀i j,∑p∈(D.layer i).filter (fun p=>D.group p=j),Δ p/(q p:ℝ)≤3

def Wgeometry {G : ℕ} (D : Columns (P:=P) G) (v : ℝ) (J : ℕ) (q : P→ℕ) (Δ : P→ℝ) : Prop :=
  (∀f∈D.family,∀g∈D.family,((col f∩col g).card:ℝ)≤(v/Real.sqrt (Real.log v))/4 →
      Real.exp (v*(v/Real.sqrt (Real.log v))/4)≤(J:ℝ)/(∏p∈col f∩col g,(q p:ℝ))) ∧
  ∀f∈D.family,(∏p∈col f,Δ p)≤(J:ℝ)*Real.exp (-(v*(v/Real.sqrt (Real.log v))/2))

structure HTest (G : ℕ) where
  D : Columns (P:=P) G
  t : ℕ
  b : ℕ
  x : ℝ
  order : ℕ
  extra : ℝ

def Hgeometry {G : ℕ} (Hj : HTest (P:=P) G) (v b0 : ℝ) (J : ℕ)
    (q : P→ℕ) (Δ : P→ℝ) : Prop :=
  Hj.x≥0 ∧ Hj.x≤4*(8*v+1)+10 ∧
  (Hj.order:ℝ)≤1000*(Hj.x+1)+1 ∧ 0<Hj.t ∧
  (∀f∈Hj.D.family,∀p∈col f,Hj.t.Coprime (q p)) ∧
  0≤Hj.extra ∧ Hj.extra/(Hj.t:ℝ)≤Real.exp (-b0*v) ∧
  ∀f∈Hj.D.family,Hj.extra*(∏p∈col f,Δ p)≤
      (J:ℝ)*Real.exp (-v*(v/Real.sqrt (Real.log v))/2-(2:ℝ)/5*v*Hj.x)

def Wobs {G : ℕ} (D : Columns (P:=P) G) (J : ℕ) (A : Finset ℕ) (q : P→ℕ) (Δ : P→ℝ)
    (ω : Eq1939SourceVariance.Small A × (∀p,Fin (q p))) : ℝ :=
  ∑f∈D.family,Z J A q Δ f ω

def Wtarget {G : ℕ} (D : Columns (P:=P) G) (J : ℕ) (A : Finset ℕ) (q : P→ℕ) (Δ : P→ℝ) : ℝ :=
  ∑f∈D.family,μ J A q Δ f

def Hobs {G : ℕ} (Hj : HTest (P:=P) G) (J : ℕ) (A : Finset ℕ) (q : P→ℕ) (Δ : P→ℝ)
    (ω : Eq1939SourceVariance.Small A × (∀p,Fin (q p))) : ℝ :=
  H J Hj.t Hj.b q Hj.D.family col (fun f=>∏p∈col f,Δ p) Hj.extra ω.2

/-- Bad set of actual source (1933) and the small-x tests (1934), on
the full independently uniform residue sample. Each W uses actual S and
true expectation; each H uses the literal extra AP restriction. -/
def actualBad {B T : Type*} [DecidableEq B] [DecidableEq T] {G : ℕ}
    (bs : Finset B) (ts : Finset T) (D : B → Columns (P:=P) G) (Y : T → HTest (P:=P) G)
    (J : ℕ) (A : Finset ℕ) (q : P→ℕ) (Δ : P→ℝ) (w : ℝ) : Finset (Eq1939SourceVariance.Small A × (∀p,Fin (q p))) :=
  (bs.biUnion (fun i=>above (pop A q) (fun ω=>|Wobs (D i) J A q Δ ω-Wtarget (D i) J A q Δ|) (mass J A/w^6))) ∪
  (ts.biUnion (fun j=>above (pop A q) (Hobs (Y j) J A q Δ) (mass J A*w^25)))

/-- Genuine independent-residue part of Lemma 232. All moment estimates
are derived from (1939),(1945) on the literal selected columns and actual
prime assignments. The numerical conditions are original (1918),(1921),
(1931),(1940) and the finite band-size budget; large-x H tests must be
separately removed by the deterministic (1943) lemma. -/
theorem independent_bad {B T K : Type*} [DecidableEq B] [DecidableEq T] [DecidableEq K]
    (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop,∀ (G J : ℕ) (A : Finset ℕ),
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
  classical
  filter_upwards [original_variance (P:=P) b0 hb0 1000,
    original_H_moment_local (P:=P) b0 hb0,eventually_ge_atTop (0:ℝ)] with v hvar hhigh hv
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
#print axioms DotJac20261227.Eq232IndependentDensity.independent_bad