import SignedPrimeCRT177
import DotJac20261227.Eq1941ActualCRT

namespace DotJac20261227.Eq1950SharedCRT
open Set Finset Real
open scoped BigOperators
open JacobsthalQueue.SignedPrimeCRT177
noncomputable section
open Classical

/-- The genuine least positive representative of one residue class, in
1..q rather than 0..q-1. -/
theorem positive_representative (q b:ℕ) (hq:0<q):
    ∃ t:ℕ,0<t ∧ t≤q ∧ t≡b [MOD q] := by
  let r:=b%q
  by_cases hz:r=0
  · refine ⟨q,hq,le_rfl,?_⟩
    change q%q=b%q
    simp only [Nat.mod_self]
    exact hz.symm
  · refine ⟨r,Nat.pos_of_ne_zero hz,(Nat.mod_lt b hq).le,?_⟩
    exact Nat.mod_mod _ _

/-- A positive n in a congruence class has the exact nonnegative-index
progression representation from its least positive representative. -/
theorem positive_progression {q t n:ℕ} (_hq:0<q) (_ht:0<t) (htq:t≤q) (hn:0<n):
    n≡t [MOD q] ↔ ∃ k:ℕ,n=t+q*k := by
  constructor
  · intro h
    change n%q=t%q at h
    have he:=Nat.mod_add_div n q
    by_cases hh:t=q
    · rw [hh,Nat.mod_self] at h
      rw [h,zero_add] at he
      have hk:0<n/q:=by
        by_contra! hz
        rw [Nat.eq_zero_of_le_zero hz,mul_zero] at he
        omega
      refine ⟨n/q-1,?_⟩
      rw [hh]
      calc
        n=q*(n/q):=he.symm
        _=q*(n/q-1+1):=congrArg (fun x=>q*x) (by omega)
        _=q+q*(n/q-1):=by ring
    · have hlt:t<q:=lt_of_le_of_ne htq hh
      rw [Nat.mod_eq_of_lt hlt] at h
      exact ⟨n/q,by rw [←h];exact he.symm⟩
  · rintro ⟨k,rfl⟩
    change (t+q*k)%q=t%q
    simp [Nat.add_mod]

/-- The actual CRT residue b_q for all genuine selected primes in q. -/
theorem cofactor_class (S:Finset ℕ) (A:ℕ→ℕ) (hS:∀t∈S,t.Prime):
    let q:=∏t∈S,t
    ∃ b:ℕ,0<b ∧ b≤q ∧
      ∀n:ℕ,n≡b [MOD q] ↔ ∀t∈S,n≡A t [MOD t] := by
  dsimp only
  let q:=∏t∈S,t
  have hq:0<q:=prod_pos (fun t ht=>(hS t ht).pos)
  obtain ⟨b,hb⟩:=crt_class S hS 1 0 A (by norm_num) (by simp)
  have hh:∀n:ℕ,n≡b [MOD q]↔∀t∈S,n≡A t [MOD t]:=by
    intro n
    simpa [q,Nat.ModEq,Nat.mod_one] using hb n
  obtain ⟨b',hb0,hbq,hbb⟩:=positive_representative q b hq
  refine ⟨b',hb0,hbq,?_⟩
  intro n
  exact ⟨fun h=>(hh n).mp (h.trans hbb),fun h=>((hh n).mpr h).trans hbb.symm⟩

/-- Literal (1950) for the genuine set of distinct prime factors, including
the exact 0≤s_p<p and 1≤n_first≤pq. No independent CRT coordinates. -/
theorem actual_pq_progression (S:Finset ℕ) (A:ℕ→ℕ) (hS:∀t∈S,t.Prime)
    {p:ℕ} (hp:p.Prime) (hnot:p∉S):
    let q:=∏t∈S,t
    ∃ b s first:ℕ,0<b ∧ b≤q ∧ s<p ∧ first=b+q*s ∧ 0<first ∧ first≤p*q ∧
      (∀n:ℕ,n≡b [MOD q]↔∀t∈S,n≡A t [MOD t]) ∧ first≡A p [MOD p] ∧
      ∀n:ℕ,0<n → ((∀t∈insert p S,n≡A t [MOD t])↔
        ∃j:ℕ,n=b+q*(s+p*j)) := by
  dsimp only
  let q:=∏t∈S,t
  have hq:0<q:=prod_pos (fun t ht=>(hS t ht).pos)
  obtain ⟨b,hb,hbq,hbc⟩:=cofactor_class S A hS
  have hSp:∀t∈insert p S,t.Prime:=by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact hp
    · exact hS t ht
  obtain ⟨first,hf0,hfmod,hfc⟩:=cofactor_class (insert p S) A hSp
  rw [prod_insert hnot] at hfmod hfc
  have hfS:∀t∈insert p S,first≡A t [MOD t]:=(hfc first).mp Nat.ModEq.rfl
  have hfb:first≡b [MOD q]:=(hbc first).mpr (fun t ht=>hfS t (mem_insert_of_mem ht))
  obtain ⟨s,hs⟩:=(positive_progression hq hb hbq hf0).mp hfb
  have hsp:s<p:=by
    change first≤p*q at hfmod
    by_contra! h
    have hh:=Nat.mul_le_mul_left q h
    rw [Nat.mul_comm q p] at hh
    omega
  refine ⟨b,s,first,hb,hbq,hsp,hs,hf0,hfmod,hbc,hfS p (mem_insert_self _ _),?_⟩
  intro n hn
  have hpq:0<p*q:=Nat.mul_pos hp.pos hq
  rw [←hfc n,positive_progression hpq hf0 hfmod hn]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,by rw [hj,hs];ring⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,by rw [hj,hs];ring⟩

/-- The count of actual admissible j values, including the empty case.
Its finite range is exact, not a surrogate interval. -/
def indexCount (Y first pq:ℕ):ℕ:=if first≤Y then (Y-first)/pq+1 else 0
def commonJ (Y:ℕ) (R Qminus:ℝ):ℕ:=⌈(Y:ℝ)/(R*Qminus)⌉₊

theorem index_mem_iff {Y first pq j:ℕ} (hpq:0<pq):
    j < indexCount Y first pq ↔ first+pq*j≤Y := by
  unfold indexCount
  by_cases h:first≤Y
  · rw [ite_eq_left h,Nat.lt_succ_iff]
    rw [Nat.le_div_iff_mul_le hpq,Nat.mul_comm j pq]
    omega
  · rw [ite_eq_right h]
    omega

theorem index_count_bounds {Y first pq:ℕ} (hpq:0<pq) (hfirst:0<first) (hfirstpq:first≤pq):
    (Y:ℝ)/(pq:ℝ)-1≤(indexCount Y first pq:ℝ) ∧
      indexCount Y first pq≤⌈(Y:ℝ)/(pq:ℝ)⌉₊ := by
  have hpqr:0<(pq:ℝ):=by exact_mod_cast hpq
  by_cases h:first≤Y
  · have hfY:(first:ℝ)≤Y:=by exact_mod_cast h
    have hfp:(first:ℝ)≤pq:=by exact_mod_cast hfirstpq
    let k:ℕ:=(Y-first)/pq
    have hklo:k*pq≤Y-first:=Nat.div_mul_le_self _ _
    have hkhi:Y-first<(k+1)*pq:=by
      have hm:=Nat.mod_add_div (Y-first) pq
      have hl:=Nat.mod_lt (Y-first) hpq
      change (Y-first)%pq+pq*k=Y-first at hm
      rw [Nat.add_mul,one_mul,Nat.mul_comm k pq]
      omega
    have hkl:(k:ℝ)*(pq:ℝ)≤(Y:ℝ)-(first:ℝ):=by
      exact_mod_cast (show k*pq≤Y-first from hklo)
    have hkh:(Y:ℝ)-(first:ℝ)<((k:ℝ)+1)*(pq:ℝ):=by
      exact_mod_cast hkhi
    have hcount:indexCount Y first pq=k+1:=by simp [indexCount,h,k]
    refine ⟨?_,?_⟩
    · rw [hcount,Nat.cast_add,Nat.cast_one]
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hpqr).mpr
      nlinarith only [hkh,hfp]
    · rw [hcount]
      have hkY:(k:ℝ)<(Y:ℝ)/(pq:ℝ):=(lt_div_iff₀ hpqr).mpr (by
        have hfpos:0<(first:ℝ):=by exact_mod_cast hfirst
        linarith)
      have hceil:((Y:ℝ)/(pq:ℝ))≤(⌈(Y:ℝ)/(pq:ℝ)⌉₊:ℝ):=Nat.le_ceil _
      exact Nat.succ_le_of_lt (by exact_mod_cast hkY.trans_le hceil)
  · simp only [indexCount,ite_eq_right h,Nat.cast_zero,zero_le,and_true]
    have hY:(Y:ℝ)≤pq:=by exact_mod_cast (le_of_lt (lt_of_not_ge h)).trans hfirstpq
    exact sub_nonpos.mpr ((div_le_one hpqr).mpr hY)

/-- The common source J contains each genuine prime-product interval. The
exact extension bound is at most η·J+2 whenever pq/(RQ_-)≤exp η.
This is the integer-rounding geometric part of §176.1, not its small
sieve-count bound. -/
theorem common_J_contains {Y first pq:ℕ} {R Qminus η:ℝ}
    (hpq:0<pq) (hf:0<first) (hfp:first≤pq) (hR:0<R) (hQ:0<Qminus)
    (hη:0≤η) (hl:R*Qminus≤(pq:ℝ)) (hu:(pq:ℝ)≤exp η*(R*Qminus)):
    range (indexCount Y first pq)⊆range (commonJ Y R Qminus) ∧
      ((commonJ Y R Qminus-indexCount Y first pq:ℕ):ℝ)≤η*(commonJ Y R Qminus:ℝ)+2 := by
  let base:=R*Qminus
  let J:=commonJ Y R Qminus
  let L:=indexCount Y first pq
  have hb:0<base:=mul_pos hR hQ
  have hp:0<(pq:ℝ):=by exact_mod_cast hpq
  obtain ⟨hLlo,hLhi⟩:=index_count_bounds hpq hf hfp
  have hLJ:L≤J:=hLhi.trans (Nat.ceil_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb hl))
  refine ⟨fun x hx=>mem_range.mpr ((mem_range.mp hx).trans_le hLJ),?_⟩
  have hJhi:(J:ℝ)≤(Y:ℝ)/base+1:=(Nat.ceil_lt_add_one (by positivity)).le
  have hJlo:(Y:ℝ)/base≤(J:ℝ):=Nat.le_ceil _
  have hdiv:(Y:ℝ)/base*exp (-η)≤(Y:ℝ)/pq:=by
    calc
      _=(Y:ℝ)/(exp η*base):=by
        rw [exp_neg]
        field_simp [(exp_pos η).ne',hb.ne']
      _≤_:=div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp hu
  have hE:1-exp (-η)≤η:=by
    linarith [Real.add_one_le_exp (-η)]
  have hdiff:(Y:ℝ)/base-(Y:ℝ)/pq≤η*(Y:ℝ)/base:=by
    calc
      _≤(Y:ℝ)/base-(Y:ℝ)/base*exp (-η):=sub_le_sub_left hdiv _
      _=(Y:ℝ)/base*(1-exp (-η)):=by ring
      _≤_:=by
        simpa only [mul_comm,mul_div_assoc] using mul_le_mul_of_nonneg_left hE (div_nonneg (Nat.cast_nonneg _) hb.le)
  change ((J-L:ℕ):ℝ)≤η*(J:ℝ)+2
  rw [Nat.cast_sub hLJ]
  change (Y:ℝ)/pq-1≤(L:ℝ) at hLlo
  have hterm:=mul_le_mul_of_nonneg_left hJlo hη
  calc
    _≤((Y:ℝ)/base+1)-((Y:ℝ)/pq-1):=sub_le_sub hJhi hLlo
    _=(Y:ℝ)/base-(Y:ℝ)/pq+2:=by ring
    _≤η*((Y:ℝ)/base)+2:=add_le_add (by simpa only [mul_div_assoc] using hdiff) le_rfl
    _≤_:=add_le_add hterm le_rfl

end
end DotJac20261227.Eq1950SharedCRT
