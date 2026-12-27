import DotJac20261227.PrimeSieveActualLower177
import DotJac20261227.OddPrimeMertens177
import DotJac20261227.SieveScale177

namespace DotJac20261227.PrimeSieveAsymptotic177
open Finset Filter
open scoped BigOperators Topology Classical
open OddPrimeProduct177 OddPrimeMertens177 PrimeSieveActualLower177
open PrimeAPIntersection177 SieveScale177 Bonferroni177
noncomputable section

/-- Choose the odd order k=2r+1 to lie in [v²,v²+2].
Using ceil(v²/2) would have the weaker upper endpoint v²+3 and
would not match the accepted growing CRT scale lemma verbatim. -/
def lowerOrder (v : ℝ) : ℕ := ⌈(v^2-1)/2⌉₊

theorem lowerOrder_bounds (v : ℝ) (hv : 1≤v) :
    v^2≤(2*lowerOrder v+1:ℕ) ∧
    ((2*lowerOrder v+1:ℕ):ℝ)≤v^2+2 := by
  have hn : 0≤(v^2-1)/2 := by nlinarith [sq_nonneg (v-1)]
  have h1 : (v^2-1)/2≤(lowerOrder v:ℝ) := Nat.le_ceil _
  have h2 : (lowerOrder v:ℝ)<(v^2-1)/2+1 := Nat.ceil_lt_add_one hn
  push_cast
  constructor <;> linarith

/-- A completely quantitative relative error budget from the true
Mertens subset bounds. Y=log P, v=log w, A=2a+2, k actual odd.
The parameters W,U,Z are arbitrary real values satisfying the proved
lower/upper inequalities, not unknown asymptotics. -/
theorem eventual_relative_budget {a c C δ : ℝ}
    (ha : 0≤a) (hc : 0<c) (hC : 0<C) (hδ : 0<δ) :
    ∀ᶠ w : ℝ in atTop, ∀ (Y W U Z : ℝ),
      0<Y → Y≤Real.log w*w^a → c/Y≤W → U≤C*Y →
      Z≤2*Real.log (C*Y) →
      w^(-(2*a+2))*U+
        Real.exp (Real.log w*Z)/(Real.log w)^(2*lowerOrder (Real.log w)+1) ≤ δ*W := by
  let K : ℝ := 2*(|Real.log C|+1+a)
  have hK : 0<K := by dsimp [K]; linarith [abs_nonneg (Real.log C)]
  have hvlim := Real.tendsto_log_atTop
  have hlogvlim := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (max (2*C/(c*δ)) (2/(c*δ))),
    eventually_ge_atTop (1:ℝ),hvlim.eventually_ge_atTop (max 1 (a+2)),
    hlogvlim.eventually_ge_atTop (K+1),log_sq_add_two_eventually (by norm_num : (0:ℝ)<1)]
    with w hbig hw hv' hlogv hvpow
  intro Y W U Z hY hYup hW hU hZ
  let v := Real.log w
  have hw0 : 0<w := by linarith
  have hv : 1≤v := (le_max_left _ _).trans hv'
  have hv0 : 0<v := by linarith
  have hva : a+2≤v := (le_max_right _ _).trans hv'
  have hlogv' : K+1≤Real.log v := hlogv
  have hv2 : v^2≤w := by
    dsimp [v]
    rw [Real.rpow_one] at hvpow
    linarith
  have hYup' : Y≤v*w^a := hYup
  have hε0 : 0≤w^(-(2*a+2)) := Real.rpow_nonneg hw0.le _
  have hmax1 : 2*C/(c*δ)≤w := (le_max_left _ _).trans hbig
  have hmax2 : 2/(c*δ)≤w := (le_max_right _ _).trans hbig
  have hscale1 : C/w≤δ*c/2 := by
    apply (div_le_iff₀ hw0).mpr
    have hh := (div_le_iff₀ (mul_pos hc hδ)).mp hmax1
    nlinarith only [hh]
  have hscale2 : 1/w≤δ*c/2 := by
    apply (div_le_iff₀ hw0).mpr
    have hh := (div_le_iff₀ (mul_pos hc hδ)).mp hmax2
    nlinarith only [hh]
  have hE1 : w^(-(2*a+2))*U*Y≤C/w := by
    calc
      _ ≤ w^(-(2*a+2))*(C*Y)*Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hε0) hY.le
      _ = C*Y^2*w^(-(2*a+2)) := by ring
      _ ≤ C*(v*w^a)^2*w^(-(2*a+2)) := by gcongr
      _ = C*v^2*w^(-2:ℝ) := by
        have hpw : (w^a)^2=w^(a*(2:ℝ)) := by
          rw [←Real.rpow_natCast,←Real.rpow_mul hw0.le]
          norm_num
        have he : w^(a*2)*w^(-(2*a+2))=w^(-2:ℝ) := by
          rw [←Real.rpow_add hw0]
          congr 1
          ring
        calc
          _ = C*v^2*((w^a)^2*w^(-(2*a+2))) := by ring
          _ = _ := by rw [hpw,he]
      _ ≤ C*w*w^(-2:ℝ) := by gcongr
      _ = C/w := by
        rw [show w^(-2:ℝ)=(w^2)⁻¹ by rw [Real.rpow_neg hw0.le]; norm_num]
        field_simp [hw0.ne']
  have hEsmall1 : w^(-(2*a+2))*U≤δ/2*W := by
    have hh : w^(-(2*a+2))*U≤(δ*c/2)/Y :=
      (le_div_iff₀ hY).mpr (hE1.trans hscale1)
    calc
      _ ≤ (δ*c/2)/Y := hh
      _ = δ/2*(c/Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)
  have hlogY : Real.log (C*Y)≤Real.log (C*(v*w^a)) :=
    Real.log_le_log (mul_pos hC hY) (mul_le_mul_of_nonneg_left hYup' hC.le)
  have hlogCV : Real.log (C*(v*w^a))=Real.log C+Real.log v+a*v := by
    rw [Real.log_mul hC.ne' (by positivity),Real.log_mul hv0.ne' (by positivity),
      Real.log_rpow hw0]
    dsimp [v]
    ring
  have hlogC : Real.log C≤|Real.log C| * v :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hv)
  have hlogv_le : Real.log v≤v := by linarith [Real.log_le_sub_one_of_pos hv0]
  have hZ' : Z≤K*v := by
    rw [hlogCV] at hlogY
    dsimp [K]
    linarith only [hZ,hlogY,hlogC,hlogv_le]
  let k : ℕ := 2*lowerOrder v+1
  have hk : v^2≤(k:ℝ) := (lowerOrder_bounds v hv).1
  have hlogv0 : 0≤Real.log v := Real.log_nonneg hv
  have ht_exp : v*Z-(k:ℝ)*Real.log v≤-v^2 := by
    have hzv := mul_le_mul_of_nonneg_left hZ' hv0.le
    have hkv := mul_le_mul_of_nonneg_right hk hlogv0
    have hkl := mul_le_mul_of_nonneg_left hlogv' (sq_nonneg v)
    nlinarith only [hzv,hkv,hkl]
  have ht : Real.exp (v*Z)/v^k≤Real.exp (-v^2) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos hv0,←Real.exp_sub]
    apply Real.exp_le_exp.mpr
    linarith only [ht_exp]
  have htilt : Real.exp (v*Z)/v^k*Y≤1/w := by
    have htilt0 : 0≤Real.exp (v*Z)/v^k := by positivity
    calc
      _ ≤ Real.exp (-v^2)*(v*w^a) :=
        mul_le_mul ht hYup' hY.le (Real.exp_nonneg _)
      _ = v*Real.exp (a*v-v^2) := by
        rw [Real.rpow_def_of_pos hw0]
        dsimp [v]
        rw [show Real.exp (-(Real.log w)^2)*(Real.log w*Real.exp (Real.log w*a)) =
          Real.log w*(Real.exp (Real.log w*a)*Real.exp (-(Real.log w)^2)) by ring,←Real.exp_add]
        congr 1
        ring
      _ ≤ v*Real.exp (-2*v) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hva hv0.le])) hv0.le
      _ ≤ Real.exp v*Real.exp (-2*v) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp v]) (Real.exp_nonneg _)
      _ = 1/w := by
        rw [←Real.exp_add,show v+ -2*v= -v by ring,Real.exp_neg]
        dsimp [v]
        rw [Real.exp_log hw0,one_div]
  have hEsmall2 : Real.exp (v*Z)/v^k≤δ/2*W := by
    calc
      _ ≤ (δ*c/2)/Y := (le_div_iff₀ hY).mpr (htilt.trans hscale2)
      _ = δ/2*(c/Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)
  change w^(-(2*a+2))*U+Real.exp (v*Z)/v^k≤δ*W
  linarith only [hEsmall1,hEsmall2]

/-- Actual uniform lower sieve from accepted prime input, Mertens product
and scale enlargement. No independent-prime approximation is a hypothesis.
The single retained geometric scale on log(QX/h) and log P is precisely the
source bound after absorbing lower-scale factors. -/
theorem uniform_prime_sieve_lower {α₂ α₃ C δ : ℝ}
    (hα₂ : 0≤α₂) (hα : α₂<α₃) (hC : 0<C) (hδ : 0<δ) :
    ∃ P₀ : ℝ, 2≤P₀ ∧
      ∀ᶠ w : ℝ in atTop, ∀ (S : Finset ℕ) (P Q b : ℕ) (a : ℕ→ℕ) (X h : ℝ),
      P₀≤(P:ℝ) → (∀ t∈S,t.Prime ∧ 3≤t ∧ t<P) →
      0<Q → (∀ t∈S,Q.Coprime t) → b.Coprime Q → (∀ t∈S,(a t).Coprime t) →
      1≤X → 0<h → h≤X →
      Real.log w*w^α₃≤Real.log X → Real.log X≤2*w →
      Real.log (P:ℝ)≤Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log (Q:ℝ)+Real.log (X/h)≤C*Real.log w*w^(α₂+(α₃-α₂)/4) →
      (1-δ)*(h/(Q.totient:ℝ))*W S ≤
        survivingMass S (primeSample X h Q b) (fun p ↦ Real.log p) (forbiddenEvent a) := by
  obtain ⟨c,C',P₀,hc,hC',hP₀,hMertens⟩ := uniform_odd_prime_budget
  let a' := α₂+(α₃-α₂)/4
  have ha' : 0≤a' := by dsimp [a']; linarith
  have hmid : (α₂+α₃)/2<α₃ := by linarith
  have hα₃ : 0<α₃ := by linarith
  have hC1 : 0<C+1 := by linarith
  have hA : 0<2*a'+2 := by linarith
  refine ⟨P₀,hP₀,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
    growing_crt_scale hα hC,
    prime_lower_growing hmid hα₃ hC1 hA,
    eventual_relative_budget ha' hc hC' hδ]
    with w hwlog hscale hAP hbudget
  intro S P Q b a X h hP hS hQ hcQ hb ha hX hh hhX hlow hhigh hPscale hQscale
  let v := Real.log w
  have hv : 1≤v := hwlog
  have hv0 : 0<v := by linarith
  have hP2 : (2:ℝ)≤P := hP₀.trans hP
  have hM := hMertens P hP S hS
  have hErr := hbudget (Real.log (P:ℝ)) (W S) (U S) (Λ S)
    (Real.log_pos (by linarith)) hPscale hM.1 hM.2.1 hM.2.2
  have hmod (D : Finset ℕ) (hD : D∈S.powerset) (hd : D.card≤2*lowerOrder v+1) :
      Real.log ((jointMod Q D:ℝ)*X/h)≤(C+1)*Real.log w*w^((α₂+α₃)/2) := by
    have hDS := mem_powerset.mp hD
    have hcard : (D.card:ℝ)≤v^2+2 :=
      (by exact_mod_cast hd : (D.card:ℝ)≤((2*lowerOrder v+1:ℕ):ℝ)).trans
        (lowerOrder_bounds v hv).2
    exact hscale Q D P X h hQ (fun t ht ↦ (hS t (hDS ht)).1.pos)
      (by linarith) (fun t ht ↦ by exact_mod_cast (hS t (hDS ht)).2.2.le)
      (by linarith) hh hcard hPscale hQscale
  have hActual := hAP S Q b a X h (lowerOrder v) v
    (fun t ht ↦ (hS t ht).1) hQ hcQ hb ha hX hh hhX hv0 hlow hhigh hmod
  let L := h/(Q.totient:ℝ)
  have hL : 0≤L := by positivity
  change L*W S-(w^(-(2*a'+2))*L*U S+L*(Real.exp (v*Λ S)/v^(2*lowerOrder v+1)))≤_ at hActual
  change w^(-(2*a'+2))*U S+Real.exp (v*Λ S)/v^(2*lowerOrder v+1)≤δ*W S at hErr
  have hmul := mul_le_mul_of_nonneg_left hErr hL
  change (1-δ)*L*W S≤_
  nlinarith only [hActual,hmul]

#print axioms lowerOrder_bounds
#print axioms eventual_relative_budget
#print axioms uniform_prime_sieve_lower
end
end DotJac20261227.PrimeSieveAsymptotic177
