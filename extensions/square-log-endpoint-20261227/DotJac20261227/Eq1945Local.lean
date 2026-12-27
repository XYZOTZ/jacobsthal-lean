import DotJac20261227.Eq1944Local
import DotJac20261227.Eq175Grouping
import DotJac20261227.Eq175Numeric
import DotJac20261227.Eq232Conditioning

open Filter Finset
open scoped BigOperators
namespace DotJac20261227.Eq1945Local
noncomputable section
open DotJac20261227.Eq1944Integrated DotJac20261227.Eq1944Local DotJac20261227.Eq175Grouping
open DotJac20261227.Eq175Numeric DotJac20261227.Eq232ActualH
open DotJac20261227.Eq232Conditioning
open JacobsthalQueue.ColumnExpectation JacobsthalQueue.ConditionedColumn

variable {P : Type*} [Fintype P] [LinearOrder P]

/-- Source (1945) itself, with the numerical (1918),(1921) retained-column
hypotheses and actual selected-layer group qualification (1931).
No moment or conditional count estimate is a hypothesis. The extra prime t
is coprime to every column prime (take the universe of primes above t),
and H uses the literal original fixed test residue b in the integer window. -/
theorem original_H_moment_local (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop,∀ (m k J t b G : ℕ) (x M : ℝ),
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
  classical
  filter_upwards [high_overlap_budgets b0 hb0,eventually_ge_atTop (6:ℝ)] with v hbud hv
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
#print axioms DotJac20261227.Eq1945Local.original_H_moment_local