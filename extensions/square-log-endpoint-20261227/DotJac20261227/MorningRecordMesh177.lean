import DotJac20261227.MorningStopScales177
import DotJac20261227.MorningStopGroup177
import DotJac20261227.MorningStopTracking1891

open Finset Filter
open scoped BigOperators Topology
namespace DotJac20261227.MorningRecordMesh177
open MorningStopTracking1891 MorningStopScales177 MorningStopGroup177
open StopLiftClasses177 StopJointLower177 PrimeNearFull177 OddPrimeProduct177
noncomputable section

/-- Use literal source record, not (1964), (1967), (1969), or an assumed
(1891): all the numerical inputs for the whole-group bound follow from
the selected positive primes and their log-bin labels. No threshold on
P or Y is an input. The selected group population and its missing .06
fraction remain here: those belong to the separate first-stop layer. -/
theorem uniform_record_group {δ α₁ α₂ α₃ lam : ℝ}
    (hd : 0≤δ) (hd1 : δ<α₁) (h12 : α₁≤α₂) (h23 : α₂<α₃) :
    ∀ᶠ w : ℝ in atTop, ∀ (P Q Y q p : ℕ) (A : ℤ) (a : ℕ→ℤ)
      (S G : Finset ℕ) (label : ℕ→ℝ) (x b : ℝ),
      let v := Real.log w
      let R := parameter S label w Y (lam*v)
      let B := primePopulation b (b-x)
      let J := fun t : ℕ ↦ (Y:ℝ)/((t:ℝ)*(q:ℝ))
      let T := fun t : ℕ ↦ (actualT Q Y P t q A a).card
      P.Prime → 0<Q → 0<Y → 0<q → A.natAbs.Coprime Q →
      (∀ t∈q.primeFactors, P≤t) →
      (Q:ℝ)≤w^(cs w δ) → |(A:ℝ)|≤(Y:ℝ)*w^(cs w δ+2) →
      P∈S → p∈S → (∀ t∈S, 0<t) → (∏ t∈S,t)=p*q →
      S.card≤⌈100*v⌉₊ →
      (∀ t∈S,v*label t≤Real.log (t:ℝ)) →
      (∀ t∈S,Real.log (t:ℝ)≤v*label t+1/w^20) →
      w^α₁≤label P → label P≤w^α₂ →
      (206/100:ℝ)*label P≤R → R≤(216/100:ℝ)*label P →
      0<x → x≤(p:ℝ) → (p:ℝ)≤b → b≤Real.exp w →
      w^α₃≤label p → Real.log x=v*label p →
      1/(2*w^20)≤Real.log b-Real.log x → Real.log b-Real.log x≤1/w^20 →
      G⊆B → ((B\G).card:ℝ)≤(6/100:ℝ)*(B.card:ℝ) →
      (42/100:ℝ)*primeBase P*(∑ t∈B,J t) ≤ ∑ t∈B,(T t:ℝ) ∧
      (∀ t∈B,(T t:ℝ)≤2*primeBase P*J t) ∧
      (2988/10000:ℝ)*primeBase P*(∑ t∈B,J t) ≤ ∑ t∈G,(T t:ℝ) := by
  have hα1 : 0<α₁ := lt_of_le_of_lt hd hd1
  have hα2 : 0≤α₂ := hα1.le.trans h12
  obtain ⟨P₀,_,hgroup⟩ := uniform_mesh_stop_group hα2 h23 (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop P₀,eventually_ge_atTop (10000:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ),hgroup,eventual_record_mesh hd hd1 h12 h23,
    eventual_tagged_bin (lam:=lam) hα1 h12] with w hwP hw hv hgroup hmesh htag
  intro P Q Y q p A a S G label x b
  dsimp only
  intro hP hQ hY hq hcop hmin hQm hAm hPS hpS hpos hprod hcard hbinL hbinU
    htagL htagU hRlo hRhi hx hxp hpb hwmax htagp hxl hwidL hwidU hG hbad
  let v := Real.log w
  let R := parameter S label w Y (lam*v)
  let k := meshCount w (cs w δ)
  let h := (b-x)/(k:ℝ)
  have hw1 : 1≤w := by linarith
  have hw0 : 0<w := by linarith
  have hv0 : 0≤v := by dsimp [v]; linarith
  have hPr : (0:ℝ)<P := by exact_mod_cast hP.pos
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hpr : (0:ℝ)<p := by exact_mod_cast hpos p hpS
  have hb : 0<b := hpr.trans_le hpb
  obtain ⟨hg,hPl,hPu,hP1⟩ := htag (label P) P htagL htagU (hbinL _ hPS) (hbinU _ hPS)
  have hX : v*w^α₃≤Real.log x := by rw [hxl]; exact mul_le_mul_of_nonneg_left htagp hv0
  obtain ⟨hh,hPx,hnear,hQP,hcoeff,hthin,hbig,hPlog,hcost,hlog⟩ :=
    hmesh P Q Y A x b hQ hY hx hb hP.pos hPl hPu hX hwidL hwidU hQm hAm
  have htrack := source_tracking S label (g:=lam*v) (by linarith : 1000≤w) hv hYr
    hcard hpos hbinL hbinU
  rw [hprod,Nat.cast_mul] at htrack
  have hξ : 1/w^20≤1 := by
    simpa only [one_div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ hw1 (n:=20))
  have hlen := hwidU.trans hξ
  obtain ⟨hJlo,hJhi⟩ := J_endpoints hx hxp hpb hYr hqr hPr hv hg
    (hbinL _ hPS) hP1 hlen hRlo hRhi htrack
  have hlogw : Real.log w ≤ Real.log w*w^α₁ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_rpow hw1 hα1.le) hv0
  have hwP' : w≤(P:ℝ) := (Real.log_le_log_iff hw0 hPr).mp (hlogw.trans hPl)
  have hk : 0<(k:ℝ) := (Real.rpow_pos_of_pos hw0 _).trans_le (Nat.le_ceil _)
  have hend : endpoint x h k=b := by dsimp only [endpoint,h]; field_simp [hk.ne']; ring
  have hXhi : Real.log b≤2*w := by
    have hh' := Real.log_le_log hb hwmax
    rw [Real.log_exp] at hh'; linarith
  have hYbig : 2000≤Y := by
    have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
    have hb1 : 1≤b := by linarith
    have hmul := one_le_mul_of_one_le_of_one_le hb1 hq1
    have hY' := (le_div_iff₀ (mul_pos hb hqr)).mp hJlo
    have hPP : (2000:ℝ)≤(P:ℝ)^2 := by nlinarith only [hw,hwP',sq_nonneg ((P:ℝ)-1000)]
    have hmul' := mul_le_mul_of_nonneg_left hmul (sq_nonneg (P:ℝ))
    exact_mod_cast (by nlinarith only [hPP,hmul',hY'] : (2000:ℝ) ≤ Y)
  have doneG := hgroup P Q Y q A a x h k G
  dsimp only at doneG
  rw [hend] at doneG
  exact doneG (hwP.trans hwP') hP hQ hQP hq hcop hmin hYbig hh hPx hnear hJlo hJhi
    hcoeff hthin hbig hX hXhi hPlog hcost hlog hG hbad

#print axioms uniform_record_group
end
end DotJac20261227.MorningRecordMesh177