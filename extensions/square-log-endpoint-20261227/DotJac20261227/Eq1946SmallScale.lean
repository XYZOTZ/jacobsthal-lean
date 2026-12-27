import DotJac20261227.Eq1946SmallJoint

/-! A crude elementary substitute for the divisor-times-Euler-factor
estimate in §176.4. Small prime factors have a fixed huge cost; all large
prime factors pay for their own logarithmic contribution. No PNT. -/
namespace DotJac20261227.Eq1946SmallScale
open Finset DotJac20261227.Eq1946SmallJoint
open scoped BigOperators Classical
noncomputable section

theorem retained_half (H : ℕ) :
    (1/2:ℝ)^H.primeFactors.card≤retained H.primeFactors := by
  rw [←prod_const]
  unfold retained
  apply prod_le_prod₀
  · intro t _
    norm_num
  · intro t ht
    have hp : (2:ℝ)≤t := by exact_mod_cast (Nat.prime_of_mem_primeFactors ht).two_le
    have hpos : (0:ℝ)<t := by linarith
    have hi : (t:ℝ)⁻¹≤(1:ℝ)/2 := by
      rw [←one_div]
      exact one_div_le_one_div_of_le (by norm_num) hp
    linarith

theorem divisor_factor_log (H : ℕ) (hH : 0<H) :
    Real.log (((2:ℝ)^H.primeFactors.card)*(H:ℝ)/H.totient) ≤
      65536*Real.log 4+(Real.log H)/8 := by
  let S := H.primeFactors
  have hφ : 0<(H.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hH
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  have hV := retained_half H
  rw [retained_totient H hH] at hV
  have hprod : ((2:ℝ)^S.card)*(H:ℝ)/H.totient≤(4:ℝ)^S.card := by
    have hhalf : 0<(1/2:ℝ)^S.card := by positivity
    calc
      _ = ((2:ℝ)^S.card)/((H.totient:ℝ)/H) := by field_simp
      _ ≤ ((2:ℝ)^S.card)/((1/2:ℝ)^S.card) :=
        div_le_div_of_nonneg_left (by positivity) hhalf hV
      _ = (4:ℝ)^S.card := by rw [←div_pow]; norm_num
  have hpos : 0<((2:ℝ)^S.card)*(H:ℝ)/H.totient := by positivity
  have hlog := Real.log_le_log hpos hprod
  rw [Real.log_pow] at hlog
  let small := S.filter (fun t=>t<65536)
  have hsm : small.card≤65536 := by
    have hs : small⊆range 65536 := fun t ht=>mem_range.mpr (mem_filter.mp ht).2
    simpa using card_le_card hs
  have hsmall (t : ℕ) (ht : t∈S) :
      8*Real.log 4 ≤ Real.log t + if t<65536 then 8*Real.log 4 else 0 := by
    by_cases hl : t<65536
    · rw [ite_eq_left hl]
      have ht1 : (1:ℝ)≤t := by exact_mod_cast (Nat.prime_of_mem_primeFactors ht).one_le
      linarith [Real.log_nonneg ht1]
    · rw [ite_eq_right hl,add_zero]
      have ht' : (65536:ℝ)≤t := by exact_mod_cast Nat.le_of_not_gt hl
      have hx := Real.log_le_log (by norm_num : (0:ℝ)<65536) ht'
      rw [show (65536:ℝ)=4^8 by norm_num,Real.log_pow] at hx
      norm_num at hx
      exact hx
  have hsum : (S.card:ℝ)*(8*Real.log 4) ≤
      ∑ t∈S,Real.log t + (small.card:ℝ)*(8*Real.log 4) := by
    have hs := sum_le_sum (s:=S) hsmall
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul] at hs
    exact hs
  have hsmallr : (small.card:ℝ)≤65536 := by exact_mod_cast hsm
  have hlog4 : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  have hsmul := mul_le_mul_of_nonneg_right hsmallr (show 0≤8*Real.log 4 by positivity)
  have hpsum : (∑ t∈S,Real.log t)≤Real.log H := by
    have hdiv : ∏ t∈S,t∣H := Nat.prod_primeFactors_dvd H
    have hp : 0<∏ t∈S,(t:ℝ) := prod_pos (fun t ht=>by exact_mod_cast Nat.pos_of_mem_primeFactors ht)
    have hle : (∏ t∈S,(t:ℝ))≤(H:ℝ) := by
      rw [←Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hH hdiv
    have hl := Real.log_le_log hp hle
    rw [Real.log_prod (fun t ht=>by exact_mod_cast (Nat.pos_of_mem_primeFactors ht).ne')] at hl
    exact hl
  change Real.log (((2:ℝ)^S.card)*(H:ℝ)/H.totient)≤_
  linarith

/-- True logarithmic denominator-budget estimate when the m interval has
the manuscript's height exponent D*v^4, and the big CRT modulus has the
D*v^2 exponent. The generous scalar premises allow absolute constants
and integer endpoint rounding. -/
theorem floor_from_scale (H J Q N : ℕ) (hH : 0<H) (hJ : 0<J) (hQ : 0<Q) (hN : 0<N)
    (v D C : ℝ) (hD : 1≤D) (hC : 0≤C) (hv : 10000*(C+1)≤v)
    (k : ℕ) (hK : ((2*k+1:ℕ):ℝ)≤4*v^2)
    (hJscale : D*v^5-21*v≤Real.log J)
    (hHscale : Real.log H≤Real.log J+C*v)
    (hQscale : Real.log Q≤C*D*v^3)
    (hNscale : Real.log N≤v) :
    (2:ℝ)^H.primeFactors.card*(N:ℝ)^(2*k+1) ≤
      Real.exp (-2000*v)*((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q)) := by
  have hφ : 0<(H.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hH
  have hbH : 0<(H:ℝ) := by exact_mod_cast hH
  have hbJ : 0<(J:ℝ) := by exact_mod_cast hJ
  have hbQ : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hbN : 0<(N:ℝ) := by exact_mod_cast hN
  let E := ((2:ℝ)^H.primeFactors.card)*(H:ℝ)/H.totient
  have hE : 0<E := by dsimp [E]; positivity
  have hv1 : 1≤v := by linarith
  have hv0 : 10000≤v := by linarith
  have hvp : 0<v := by linarith
  have hlog4 : Real.log 4≤3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hDv3 : 1≤D*v^3 := by
    have hpp : 1≤v^3 := one_le_pow₀ hv1
    nlinarith
  have hv2 : (10000:ℝ)^2≤v^2 := by
    gcongr
  have hv3 : v≤v^3 := by nlinarith [mul_nonneg (show 0≤v by positivity) (show 0≤v^2-1 by nlinarith)]
  have hv3' : v^3≤D*v^3 := by nlinarith only [mul_nonneg (show 0≤D-1 by linarith) (show 0≤v^3 by positivity)]
  have hconst : 65536*Real.log 4≤D*v^3 := by
    have h1 : v^2≤v^3 := by nlinarith only [mul_nonneg (show 0≤v-1 by linarith) (show 0≤v^2 by positivity)]
    linarith
  have hcv : C*v/8≤C*D*v^3 := by
    have hh := mul_le_mul_of_nonneg_left (hv3.trans hv3') hC
    nlinarith only [hh,show 0≤C*v by positivity]
  have hkv : ((2*k+1:ℕ):ℝ)*Real.log N≤4*v^3 := calc
    _ ≤ ((2*k+1:ℕ):ℝ)*v := mul_le_mul_of_nonneg_left hNscale (by positivity)
    _ ≤ 4*v^2*v := mul_le_mul_of_nonneg_right hK hvp.le
    _ = _ := by ring
  have hD5 : D*v^5 = D*v^3*v^2 := by ring
  have hCsmall : 2*C+2026≤v^2/2 := by
    have hc' : C≤v/10000 := by linarith
    nlinarith [mul_nonneg (show 0≤v-10000 by linarith) (show 0≤v by positivity)]
  have hsize := mul_le_mul_of_nonneg_right hCsmall (show 0≤D*v^3 by positivity)
  have hgap : 65536*Real.log 4+C*v/8+C*D*v^3+4*v^3+2000*v ≤ (7/8)*Real.log J := by
    have hh : (21:ℝ)*v≤(D*v^3)*21 := by linarith [hv3.trans hv3']
    have hmain : D*v^5-21*v≤Real.log J := hJscale
    rw [hD5] at hmain
    have hx : 0≤D*v^3*v^2 := by positivity
    have hy : 0≤D*v^3 := by positivity
    nlinarith only [hconst,hcv,hv3',hv3.trans hv3',hsize,hh,hmain,hx,hy]
  have hElog : Real.log E≤65536*Real.log 4+Real.log H/8 :=
    divisor_factor_log H hH
  have hlogs : Real.log E+Real.log Q+((2*k+1:ℕ):ℝ)*Real.log N ≤
      Real.log J-2000*v := by linarith
  have hres : E*(Q:ℝ)*(N:ℝ)^(2*k+1)≤Real.exp (-2000*v)*(J:ℝ) := by
    apply (Real.log_le_log_iff (by positivity : 0<E*(Q:ℝ)*(N:ℝ)^(2*k+1))
      (by positivity : 0<Real.exp (-2000*v)*(J:ℝ))).mp
    rw [Real.log_mul (by positivity) hbJ.ne',Real.log_exp,
      Real.log_mul (by positivity) (by positivity),Real.log_mul hE.ne' hbQ.ne',Real.log_pow]
    linarith
  dsimp [E] at hres
  have hd : 0<(H:ℝ)*Q/H.totient := by positivity
  have hmul : ((2:ℝ)^H.primeFactors.card*(N:ℝ)^(2*k+1))*((H:ℝ)*Q/H.totient) ≤
      (Real.exp (-2000*v)*((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q)))*((H:ℝ)*Q/H.totient) := by
    have hl : ((2:ℝ)^H.primeFactors.card*(N:ℝ)^(2*k+1))*((H:ℝ)*Q/H.totient) =
        (((2:ℝ)^H.primeFactors.card)*(H:ℝ)/H.totient)*(Q:ℝ)*(N:ℝ)^(2*k+1) := by ring
    have hr : (Real.exp (-2000*v)*((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q)))*((H:ℝ)*Q/H.totient) =
        Real.exp (-2000*v)*(J:ℝ) := by field_simp
    rw [hl,hr]
    exact hres
  by_contra! hn
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hn hd)

end
end DotJac20261227.Eq1946SmallScale


