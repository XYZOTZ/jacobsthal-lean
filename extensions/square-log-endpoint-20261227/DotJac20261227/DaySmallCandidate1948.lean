import DotJac20261227.Eq1946EffectiveSource
import DotJac20261227.DaySourceGrid170
import DotJac20261227.MorningStopScales177
import DotJac20261227.MorningStopCertifiedGroup177

namespace DotJac20261227.DaySmallCandidate1948
open Finset Real OAI.Erdos970
open ErdosVarianceSmallModel ErdosInverseAlignment ErdosPrimitiveIntercept ErdosInverseCells
open DotJac20261227.Eq1946EffectiveSource DotJac20261227.DaySourceGrid170
open DotJac20261227.MorningStopScales177 DotJac20261227.MorningStopTrace177
open DotJac20261227.MorningStopCertifiedPath177
open scoped BigOperators Classical
noncomputable section

theorem aligned_agrees (A : ℕ→ℕ) (r : ℚ) (p : ℕ) :
    aligns (fun t=>(A t:ℤ)) r p ↔ agrees (fun t=>(A t:ℤ)) (r.num,r.den) p := by
  rw [aligns_iff_modEq]
  unfold agrees
  exact ⟨fun h=> Int.modEq_iff_dvd.mp h.symm,
    fun h=>(Int.modEq_iff_dvd.mpr h).symm⟩

/-- A small *effective height* really gives an admissible reduced rational
and agreement at every actual prime factor whose log-bin label exceeds Cs.
No separately assumed numerator/denominator bound or all-factor agreement. -/
theorem small_actual_candidate (A : ℕ→ℕ) (r : ℚ) (q p Y : ℕ) (w δ X : ℝ)
    (hw : 2≤ w) (hX : 0< X) (hq : Squarefree q) (hp : p.Prime)
    (hpa : aligns (fun t=>(A t:ℤ)) r p)
    (hqY : (q:ℝ)≤ Y) (hXq : X*(q:ℝ)≤ Y)
    (hT : totalScale X (H A r q:ℝ) (C0 A r q:ℝ)≤ w^(cs w δ))
    (htag : ∀t∈(p*q).primeFactors,tag w δ t≤ log (t:ℝ)/log w) :
    admissible w (cs w δ) Y (r.num,r.den) ∧
      ∀t∈(p*q).primeFactors,cs w δ< tag w δ t→
        agrees (fun t=>(A t:ℤ)) (r.num,r.den) t := by
  obtain ⟨hqe,hHe,hCe,hHp,hAp,hEp,_,_⟩ := effective_source_parameters A r q hq
  let u := w^(cs w δ)
  have hw0 : 0< w := by linarith
  have hw1 : 1< w := by linarith
  have hu : 0< u := Real.rpow_pos_of_pos hw0 _
  have hdenp : 0< r.den := r.pos
  have hden1 : 1≤(r.den:ℝ) := by exact_mod_cast hdenp
  have hden0 : 0≤(r.den:ℝ) := by positivity
  have hHbound : (H A r q:ℝ)≤ u := (le_max_left _ _).trans hT
  have hCbound : |(C0 A r q:ℝ)|≤ X*u := by
    have hh : |(C0 A r q:ℝ)| /X≤ u := (le_max_right _ _).trans hT
    exact (by simpa only [mul_comm] using (div_le_iff₀ hX).mp hh)
  have hApos : 0<(qA A r q:ℝ) := by exact_mod_cast hAp
  have hE1 : 1≤(qE A r q:ℝ) := by exact_mod_cast hEp
  have hqr : (q:ℝ)=(qA A r q:ℝ)*(qE A r q:ℝ) := by exact_mod_cast hqe
  have hHr : (H A r q:ℝ)=(r.den:ℝ)*(qE A r q:ℝ) := by exact_mod_cast hHe
  have hAle : (qA A r q:ℝ)≤ q := by
    rw [hqr]
    exact le_mul_of_one_le_right hApos.le hE1
  have hEle : (qE A r q:ℝ)≤ H A r q := by
    rw [hHr]
    exact le_mul_of_one_le_left (by positivity) hden1
  have hdenle : (r.den:ℝ)≤ u := by
    apply le_trans _ hHbound
    rw [hHr]
    exact le_mul_of_one_le_right hden0 hE1
  have hbq : (bq A q:ℝ)≤ q := by exact_mod_cast (cofactorHit_spec q hq A).2.1
  have hCcast := congrArg (fun n:ℤ=>(n:ℝ)) hCe
  push_cast at hCcast
  have hnumEq : (r.num:ℝ)=(r.den:ℝ)*(bq A q:ℝ)-(C0 A r q:ℝ)*(qA A r q:ℝ) := by
    linarith only [hCcast]
  have hn1 : |(r.num:ℝ)|≤(r.den:ℝ)*(bq A q:ℝ)+|(C0 A r q:ℝ)| *(qA A r q:ℝ) := by
    rw [hnumEq]
    calc
      _ ≤ |(r.den:ℝ)*(bq A q:ℝ)|+|(C0 A r q:ℝ)*(qA A r q:ℝ)| := by
        simpa only [sub_zero,zero_sub,abs_neg] using
          abs_sub_le ((r.den:ℝ)*(bq A q:ℝ)) 0 ((C0 A r q:ℝ)*(qA A r q:ℝ))
      _ = _ := by rw [abs_of_nonneg (by positivity : 0≤(r.den:ℝ)*(bq A q:ℝ)),
        abs_mul,abs_of_pos hApos]
  have hn2 : |(r.num:ℝ)|≤2*(Y:ℝ)*u := by
    calc
      _ ≤ (r.den:ℝ)*(q:ℝ)+|(C0 A r q:ℝ)| *(q:ℝ) :=
        hn1.trans (add_le_add (mul_le_mul_of_nonneg_left hbq hden0)
          (mul_le_mul_of_nonneg_left hAle (abs_nonneg _)))
      _ ≤ u*(q:ℝ)+(X*u)*(q:ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hdenle (by positivity))
          (mul_le_mul_of_nonneg_right hCbound (by positivity))
      _ = (q:ℝ)*u+(X*(q:ℝ))*u := by ring
      _ ≤ (Y:ℝ)*u+(Y:ℝ)*u :=
        add_le_add (mul_le_mul_of_nonneg_right hqY hu.le)
          (mul_le_mul_of_nonneg_right hXq hu.le)
      _ = _ := by ring
  have hn : |(r.num:ℝ)|≤(Y:ℝ)*w^(cs w δ+2) := by
    apply hn2.trans
    rw [Real.rpow_add hw0,Real.rpow_two]
    change 2*(Y:ℝ)*u≤(Y:ℝ)*(u*w^2)
    have hw2 : 2≤ w^2 := by nlinarith only [hw,sq_nonneg (w-2)]
    have hh := mul_le_mul_of_nonneg_left hw2 (show 0≤(Y:ℝ)*u by positivity)
    nlinarith only [hh]
  refine ⟨⟨hdenp,r.reduced,hdenle,hn⟩,?_⟩
  intro t ht htag'
  have htP := Nat.prime_of_mem_primeFactors ht
  have htt : 0<(t:ℝ) := by exact_mod_cast htP.pos
  have hlog : log u < log (t:ℝ) := by
    dsimp [u]
    rw [Real.log_rpow hw0]
    exact (lt_div_iff₀ (Real.log_pos hw1)).mp (htag'.trans_le (htag t ht))
  have htlarge : u<(t:ℝ) := (Real.log_lt_log_iff hu htt).mp hlog
  have htd := Nat.dvd_of_mem_primeFactors ht
  apply (aligned_agrees A r t).mp
  rcases htP.dvd_mul.mp htd with htp|htq
  · have he : t=p := (Nat.dvd_prime hp).mp htp |>.resolve_left htP.ne_one
    simpa only [he] using hpa
  · by_contra hbad
    have htf : t∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨htP,htq,hq.ne_zero⟩
    have htb : t∈ badPrimeFactors (fun j=>(A j:ℤ)) r q := Finset.mem_filter.mpr ⟨htf,hbad⟩
    have htd' : t∣qE A r q := dvd_prod_of_mem id htb
    have htle : (t:ℝ)≤(qE A r q:ℝ) := by exact_mod_cast (Nat.le_of_dvd hEp htd')
    exact htlarge.not_ge (htle.trans (hEle.trans hHbound))

end
end DotJac20261227.DaySmallCandidate1948
