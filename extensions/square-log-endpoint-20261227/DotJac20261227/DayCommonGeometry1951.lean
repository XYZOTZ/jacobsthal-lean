import DotJac20261227.DayCommonJ1951
import DotJac20261227.Eq1950SharedCRT

open Real Finset JacobsthalQueue.FinalBridge226
open scoped BigOperators
namespace DotJac20261227.DayCommonGeometry1951
open DotJac20261227.DayCommonJ1951 DotJac20261227.Eq1950SharedCRT
noncomputable section
open Classical

def padding (η : ℝ) (J : ℕ) : ℕ := ⌈η*J⌉₊+2

/-- Exact CRT extension geometry and true padded lengths.
The only new hypotheses beyond the checked multiplicative enclosure are
genuine Jstar≥2 and numerical lower bounds on its half and ηJ. -/
theorem geometry {Y first pq : ℕ} {R Qminus η u : ℝ}
    (hpq : 0<pq) (hf : 0<first) (hfp : first≤pq) (hR : 0<R) (hQ:0<Qminus)
    (hη:0≤η) (hl:R*Qminus≤(pq:ℝ)) (hu:(pq:ℝ)≤exp η*(R*Qminus))
    (hu1:1<u)
    (hstar2:2≤(Y:ℝ)/pq)
    (hLbig:u^(9/10:ℝ)≤((Y:ℝ)/pq)/2)
    (hPbig:u^(9/10:ℝ)≤η*(commonJ Y R Qminus:ℝ)) :
    let Jstar:ℝ := (Y:ℝ)/pq
    let L:=indexCount Y first pq
    let J:=commonJ Y R Qminus
    let pad:=padding η J
    let ε:=η+3/(J:ℝ)
    0<L ∧ 0<pad ∧ L≤J ∧ J≤L+pad ∧ 0<Jstar ∧ Jstar≤(J:ℝ) ∧
      (L:ℝ)≤2*Jstar ∧ 0≤ε ∧ (J:ℝ)-Jstar≤ε*J ∧ (pad:ℝ)≤ε*J ∧
      (9/10:ℝ)≤log (L:ℝ)/log u ∧ (9/10:ℝ)≤log (pad:ℝ)/log u := by
  dsimp only
  let Jstar:ℝ := (Y:ℝ)/pq
  let L:=indexCount Y first pq
  let J:=commonJ Y R Qminus
  let pad:=padding η J
  let ε:=η+3/(J:ℝ)
  obtain ⟨hrange,hpad⟩:=common_J_contains hpq hf hfp hR hQ hη hl hu
  obtain ⟨hLlo,hLhi⟩:=index_count_bounds hpq hf hfp
  have hLJ:L≤J := by
    rw [←card_range L,←card_range J]
    exact card_le_card hrange
  have hb:0<R*Qminus:=mul_pos hR hQ
  have hp:0<(pq:ℝ):=by exact_mod_cast hpq
  have hstar:0<Jstar:=by dsimp [Jstar];linarith
  have hL2: Jstar/2≤(L:ℝ):=by
    change Jstar-1≤(L:ℝ) at hLlo
    linarith only [hstar2,hLlo]
  have hL0:0<L:=by exact_mod_cast (lt_of_lt_of_le (half_pos hstar) hL2)
  have hJ0:0<(J:ℝ):=by exact_mod_cast hL0.trans_le hLJ
  have hJlo : (Y:ℝ)/(R*Qminus)≤(J:ℝ):=Nat.le_ceil _
  have hJstar:Jstar≤(J:ℝ):=(div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb hl).trans hJlo
  have hLu:(L:ℝ)≤2*Jstar:=by
    have hh : (L:ℝ)≤(⌈Jstar⌉₊:ℝ):=by exact_mod_cast hLhi
    have hc := (Nat.ceil_lt_add_one hstar.le).le
    linarith only [hh,hc,hstar2]
  have hpad0:0<pad:=by simp [pad,padding]
  have hpadlow : η*(J:ℝ)+2≤(pad:ℝ):=by
    dsimp [pad,padding]
    push_cast
    have hh : η*(J:ℝ)≤(⌈η*(J:ℝ)⌉₊:ℝ):=Nat.le_ceil _
    linarith only [hh]
  have hpadupper : (pad:ℝ)≤η*(J:ℝ)+3:=by
    dsimp [pad,padding]
    push_cast
    have hh := (Nat.ceil_lt_add_one (show 0≤η*(J:ℝ) by positivity)).le
    linarith only [hh]
  have hcontains : J≤L+pad := by
    have hpad' : (J:ℝ)-(L:ℝ)≤η*(J:ℝ)+2:=by
      change (((J-L:ℕ):ℝ))≤η*(J:ℝ)+2 at hpad
      rw [Nat.cast_sub hLJ] at hpad
      exact hpad
    exact_mod_cast (show (J:ℝ)≤(L:ℝ)+pad by linarith only [hpad',hpadlow])
  have hgap : (J:ℝ)-Jstar≤η*(J:ℝ)+1:=by
    have hJhi:(J:ℝ)≤(Y:ℝ)/(R*Qminus)+1:=(Nat.ceil_lt_add_one (by positivity)).le
    have hdiv : (Y:ℝ)/(R*Qminus)*exp (-η)≤Jstar:=by
      calc
        _=(Y:ℝ)/(exp η*(R*Qminus)):=by
          rw [exp_neg];field_simp [(exp_pos η).ne',hb.ne']
        _≤_:=div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp hu
    have he:1-exp (-η)≤η:=by linarith only [add_one_le_exp (-η)]
    have hs: (Y:ℝ)/(R*Qminus)-Jstar≤η*((Y:ℝ)/(R*Qminus)):=by
      calc
        _≤(Y:ℝ)/(R*Qminus)-(Y:ℝ)/(R*Qminus)*exp (-η):=sub_le_sub_left hdiv _
        _=((Y:ℝ)/(R*Qminus))*(1-exp (-η)):=by ring
        _≤_:=by
          have hnonneg:0≤(Y:ℝ)/(R*Qminus):=div_nonneg (Nat.cast_nonneg _) hb.le
          exact (mul_le_mul_of_nonneg_left he hnonneg).trans_eq (mul_comm _ _)
    linarith only [hJhi,hs,mul_le_mul_of_nonneg_left hJlo hη]
  have hε0:0≤ε:=by dsimp [ε]; positivity
  have hεeq:ε*(J:ℝ)=η*(J:ℝ)+3:=by dsimp [ε];field_simp [hJ0.ne']
  have hu0:0<u:=zero_lt_one.trans hu1
  have hlog0:0<log u:=log_pos hu1
  have hLlog:(9/10:ℝ)≤log (L:ℝ)/log u:=by
    apply (le_div_iff₀ hlog0).mpr
    have hh:=log_le_log (rpow_pos_of_pos hu0 (9/10:ℝ)) (hLbig.trans hL2)
    rwa [log_rpow hu0] at hh
  have hPlog:(9/10:ℝ)≤log (pad:ℝ)/log u:=by
    apply (le_div_iff₀ hlog0).mpr
    have hlow : u^(9/10:ℝ)≤(pad:ℝ):=hPbig.trans (by linarith only [hpadlow])
    have hh:=log_le_log (rpow_pos_of_pos hu0 (9/10:ℝ)) hlow
    rwa [log_rpow hu0] at hh
  exact ⟨hL0,hpad0,hLJ,hcontains,hstar,hJstar,hLu,hε0,
    by rw [hεeq];linarith only [hgap],by rw [hεeq];exact hpadupper,hLlog,hPlog⟩

/-- Common-J padding loss with the true CRT lengths and explicit η+3/J.
The same reference is evaluated at the common fixed label radius. -/
theorem actual_common_J_error :
    ∃ C u₀:ℝ,0<C ∧ 2≤u₀ ∧ ∀ u:ℝ,u₀≤u→∀ (P:Finset ℕ) (a:ℕ→ℤ)
      (Y first pq:ℕ) (R Qminus η:ℝ),
      Nat.primesLE ⌊u⌋₊⊆P → 0<pq → 0<first → first≤pq →
      0<R→0<Qminus→0≤η→R*Qminus≤(pq:ℝ)→(pq:ℝ)≤exp η*(R*Qminus)→
      2≤(Y:ℝ)/pq → u^(9/10:ℝ)≤((Y:ℝ)/pq)/2 →
      u^(9/10:ℝ)≤η*(commonJ Y R Qminus:ℝ) →
      let L:=indexCount Y first pq
      let J:=commonJ Y R Qminus
      |((avoidInterval 0 J P a).card:ℝ)/(J*V u)-
        ((avoidInterval 0 L P a).card:ℝ)/(((Y:ℝ)/pq)*V u)|≤C*(η+3/(J:ℝ)) :=by
  obtain ⟨C,u₀,hC,hu₀,hup⟩:=actual_normalized_padding
  refine ⟨C,u₀,hC,hu₀,?_⟩
  intro u hu P a Y first pq R Qminus η hs hpq hf hfp hR hQ hη hl hh h2 hL hP
  dsimp only
  let J:=commonJ Y R Qminus
  let L:=indexCount Y first pq
  let Jstar:ℝ:=(Y:ℝ)/pq
  let pad:=padding η J
  let ε:=η+3/(J:ℝ)
  have hg := geometry hpq hf hfp hR hQ hη hl hh
    (show 1<u by linarith only [hu₀,hu]) h2 hL hP
  dsimp only at hg
  obtain ⟨hL0,hpad0,hLJ,hpad,hstar,hstarJ,hLu,hε0,hgap,hpadU,hLlog,hPlog⟩:=hg
  exact hup u hu P a L J pad Jstar ε hs hL0 hpad0 hLJ hpad hstar hstarJ hLu
    hε0 hgap hpadU hLlog hPlog

/-- Both parity signs, including the strict input and output deviation.
The actual application must show the source error bound ≤T. -/
theorem signed_transfer {A B C T : ℝ} (e:Bool) (herr:|B-A|≤T)
    (hbad:(if e then (1:ℝ) else -1)*(A-C)< -2*T) :
    (if e then (1:ℝ) else -1)*(B-C)< -T := by
  have h := abs_le.mp herr
  cases e <;> simp at hbad ⊢
  all_goals linarith only [hbad,h.1,h.2]

#print axioms geometry
#print axioms actual_common_J_error
#print axioms signed_transfer
end
end DotJac20261227.DayCommonGeometry1951


