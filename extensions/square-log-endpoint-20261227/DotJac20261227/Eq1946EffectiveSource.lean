import DotJac20261227.Eq1946SmallPrimeBad
import OAI.NumberTheory.Jacobsthal.Primes.SmallEffectivePrimeSplit

/-! The actual reduced-rational table entry and chosen squarefree outer
cofactor, not arbitrary q_A,H,C0. The old pinned effective-coordinate
identities are exactly (1957)–(1959), and (1953) implies the needed
finite (1958) geometry, without a fixed-alpha scale assumption. -/
namespace DotJac20261227.Eq1946EffectiveSource
open Finset
open OAI.Erdos970
open ErdosVarianceEffective ErdosInverseAlignment ErdosPrimitiveIntercept ErdosInverseCells
open ErdosVarianceSmallModel
open DotJac20261227.Eq1946SmallClassApproxDraft DotJac20261227.Eq1946SmallLiteralSource
open DotJac20261227.Eq1946SmallMovingScales DotJac20261227.Eq1946SmallPrimeBridgeDraft
open scoped BigOperators Classical
noncomputable section

abbrev qA (a : ℕ→ℕ) (r : ℚ) (qf : ℕ) := alignedCofactor (fun t=>(a t:ℤ)) r qf
abbrev qE (a : ℕ→ℕ) (r : ℚ) (qf : ℕ) := badPrimeProduct (fun t=>(a t:ℤ)) r qf
abbrev H (a : ℕ→ℕ) (r : ℚ) (qf : ℕ) := effectiveModulus a r qf
abbrev C0 (a : ℕ→ℕ) (r : ℚ) (qf : ℕ) := effectiveIntercept a r qf
abbrev bq (a : ℕ→ℕ) (qf : ℕ) := cofactorHit qf a

/-- Real paper (1957) arithmetic from the actual squarefree cofactor,
its unique hit representative and the reduced rational fraction. -/
theorem effective_source_parameters (a : ℕ→ℕ) (r : ℚ) (qf : ℕ) (hq : Squarefree qf) :
    qf=qA a r qf*qE a r qf ∧ H a r qf=r.den*qE a r qf ∧
    C0 a r qf*(qA a r qf:ℤ)=(r.den:ℤ)*(bq a qf:ℤ)-r.num ∧
    0<H a r qf ∧ 0<qA a r qf ∧ 0<qE a r qf ∧
    (qA a r qf).Coprime (H a r qf) ∧ Int.gcd (C0 a r qf) (H a r qf:ℤ)=1 := by
  refine ⟨(alignedCofactor_mul_bad _ r qf hq).symm,rfl,?_,effectiveModulus_pos a r qf,
    alignedCofactor_pos _ r qf hq,badPrimeProduct_pos _ r qf,
    alignedCofactor_coprime_effectiveModulus a r qf hq,effective_coordinates_gcd a r qf hq⟩
  rw [mul_comm]
  exact effectiveIntercept_identity a r qf hq

variable {I : Type*} [Fintype I]

/-- Every inner selected prime genuinely avoids the squarefree outer
cofactor because its actual cutoff is below all outer factors. -/
theorem effective_source_test_coprime (A : Finset ℕ) (hA : ∀t∈A,t.Prime) (q : I→ℕ)
    (hqP : ∀i,(q i).Prime) (qf : ℕ) (hq : Squarefree qf) (U : ℝ)
    (hOuter : ∀u∈qf.primeFactors,U<(u:ℝ)) (hInner : ∀t∈testPrimes A q,(t:ℝ)≤U) :
    ∀t∈testPrimes A q,qf.Coprime t := by
  intro t ht
  exact full_cofactor_coprime_small qf hq U hOuter t (test_prime A q hA hqP t ht) (hInner t ht)

omit [Fintype I] in
/-- The tested integers are the literal original effective progression,
with precisely the primeK from both small- and large-H counting. -/
theorem effective_literal_label (a : ℕ→ℕ) (r : ℚ) (qf : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P,p.Prime) (p : goodPrimes P (H a r qf)) (t : ℕ)
    (hcop : (p.val*qf).Coprime t) (j : ℤ) :
    let _ : NeZero p.val := ⟨(hP _ (mem_filter.mp p.property).1).ne_zero⟩
    (j:ZMod t)=literalLabel p.val qf (primeK P (H a r qf) (C0 a r qf) hP p)
      (bq a qf:ℤ) (fun t=>(a t:ℤ)) t ↔
    (effectiveInteger a r qf p.val (mem_filter.mp p.property).2 j:ZMod t)=(a t:ZMod t) := by
  dsimp only
  rw [literal_label_eq _ _ _ _ _ _ _ hcop]
  simp only [effectiveInteger,primeK,Int.cast_natCast]

/-- The two finite numerical bounds in (1953), plus Q+/q≤2, imply the
actual (1958) effective-height bounds. Uses b_q∈[1,q] and the exact
signed numerator, not a separately assumed small C0. -/
theorem effective_source_height (a : ℕ→ℕ) (r : ℚ) (qf : ℕ) (hq : Squarefree qf)
    (R Zs Qplus : ℝ) (hR : 1<R) (hZ : 2≤Zs) (hQ : Qplus≤2*(qf:ℝ))
    (hDenBad : ((r.den*qE a r qf:ℕ):ℝ)≤R*Zs^10)
    (hNum : |(r.num:ℝ)|≤Qplus*R*Zs^10) :
    (H a r qf:ℝ)≤R*Zs^10 ∧ totalScale R (H a r qf:ℝ) (C0 a r qf:ℝ)/(H a r qf:ℝ)≤Zs^12 := by
  obtain ⟨_,_,hC,hHp,hAp,hEp,_,_⟩ := effective_source_parameters a r qf hq
  have hqpos : 0<(qf:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq.ne_zero
  have hDpos : 0<(r.den:ℝ) := by exact_mod_cast r.pos
  have hD1 : 1≤(r.den:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr r.pos)
  have hHpos : 0<(H a r qf:ℝ) := by exact_mod_cast hHp
  have hApos : 0<(qA a r qf:ℝ) := by exact_mod_cast hAp
  have hRpos : 0<R := by linarith
  have hZp : 0<Zs := by linarith
  have hZ1 : 1≤Zs := by linarith
  have hb : (bq a qf:ℝ)≤(qf:ℝ) := by exact_mod_cast (cofactorHit_spec qf hq a).2.1
  have hCcast := congrArg (fun n:ℤ=>(n:ℝ)) hC
  push_cast at hCcast
  have hQH : (r.den:ℝ)*(qf:ℝ)=(qA a r qf:ℝ)*(H a r qf:ℝ) := by
    exact_mod_cast denominator_full_cofactor a r qf hq
  have habs : |(C0 a r qf:ℝ)| * (qA a r qf:ℝ) ≤
      (r.den:ℝ)*(qf:ℝ)+Qplus*R*Zs^10 := by
    calc
      _ = |(C0 a r qf:ℝ)*(qA a r qf:ℝ)| := by rw [abs_mul,abs_of_pos hApos]
      _ = |(r.den:ℝ)*(bq a qf:ℝ)-(r.num:ℝ)| := by rw [hCcast]
      _ ≤ (r.den:ℝ)*(bq a qf:ℝ)+|(r.num:ℝ)| := by
        simpa only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (show 0≤(r.den:ℝ)*(bq a qf:ℝ) by positivity)]
          using abs_sub_le ((r.den:ℝ)*(bq a qf:ℝ)) 0 (r.num:ℝ)
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hb hDpos.le) hNum
  have hQ' : Qplus≤2*((r.den:ℝ)*(qf:ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hqpos.le hD1) (show (0:ℝ)≤2 by norm_num)
    nlinarith only [hQ,hh]
  have hRZ : 1+2*(R*Zs^10)≤R*Zs^12 := by
    have hh : 4≤Zs^2 := by nlinarith [sq_nonneg (Zs-2)]
    have hz10 : 1≤Zs^10 := one_le_pow₀ hZ1
    have hrz : 1≤R*Zs^10 := hz10.trans (le_mul_of_one_le_left (by positivity) hR.le)
    have hm := mul_le_mul_of_nonneg_left hh (show 0≤R*Zs^10 by positivity)
    rw [show Zs^12=Zs^10*Zs^2 by ring]
    nlinarith only [hm,hrz]
  have hCupper : |(C0 a r qf:ℝ)|≤R*(H a r qf:ℝ)*Zs^12 := by
    apply (mul_le_mul_iff_left₀ hApos).mp
    have he : (qA a r qf:ℝ)*|(C0 a r qf:ℝ)| ≤
        ((r.den:ℝ)*(qf:ℝ))*(1+2*(R*Zs^10)) := by
      have hh := mul_le_mul_of_nonneg_right hQ' (show 0≤R*Zs^10 by positivity)
      nlinarith only [habs,hh]
    calc
      _ = (qA a r qf:ℝ)*|(C0 a r qf:ℝ)| := by ring
      _ ≤ ((r.den:ℝ)*(qf:ℝ))*(1+2*(R*Zs^10)) := he
      _ ≤ ((r.den:ℝ)*(qf:ℝ))*(R*Zs^12) := mul_le_mul_of_nonneg_left hRZ (by positivity)
      _ = _ := by rw [hQH]; ring
  refine ⟨hDenBad,?_⟩
  apply (div_le_iff₀ hHpos).mpr
  unfold totalScale interceptScale
  apply max_le
  · exact le_mul_of_one_le_left hHpos.le (one_le_pow₀ hZ1)
  · exact (div_le_iff₀ hRpos).mpr (by nlinarith only [hCupper])

/-- When H<R², at most one literal prime in the strict bin can divide
H, even if H itself is highly non-squarefree. -/
theorem excluded_prime_card_one (P : Finset ℕ) (Hn : ℕ) (R : ℝ)
    (hR : 0<R) (hH : 0<Hn) (hHlt : (Hn:ℝ)<R^2) (hP : ∀p∈P,p.Prime ∧ R<(p:ℝ)) :
    (P.filter (fun p=>¬Hn.Coprime p)).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpP,hpBad⟩ := mem_filter.mp hp
  obtain ⟨hqP,hqBad⟩ := mem_filter.mp hq
  by_contra hpq
  obtain ⟨hpPrime,hpR⟩ := hP p hpP
  obtain ⟨hqPrime,hqR⟩ := hP q hqP
  have hpd : p∣Hn := by
    by_contra hn
    exact hpBad (hpPrime.coprime_iff_not_dvd.mpr hn).symm
  have hqd : q∣Hn := by
    by_contra hn
    exact hqBad (hqPrime.coprime_iff_not_dvd.mpr hn).symm
  have hprod : p*q∣Hn := ((Nat.coprime_primes hpPrime hqPrime).mpr hpq).mul_dvd_of_dvd_of_dvd hpd hqd
  have hh : (p:ℝ)*(q:ℝ)≤(Hn:ℝ) := by exact_mod_cast Nat.le_of_dvd hH hprod
  have hRprod : R^2<(p:ℝ)*(q:ℝ) := by
    calc
      _ = R*R := by ring
      _ < (p:ℝ)*R := mul_lt_mul_of_pos_right hpR hR
      _ < _ := mul_lt_mul_of_pos_left hqR (hR.trans hpR)
  exact (hRprod.trans_le hh).not_ge hHlt.le

end
end DotJac20261227.Eq1946EffectiveSource
