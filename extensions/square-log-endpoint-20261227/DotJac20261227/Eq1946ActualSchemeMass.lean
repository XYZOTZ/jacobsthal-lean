import DotJac20261227.Eq1946ActualSchemeFinite

/-! Actual scale of the small-prime reference mass and test modulus.
An elementary telescoping lower bound suffices for J≤Mw/2; no Mertens
asymptotic is needed at this stage. -/
namespace DotJac20261227.Eq1946ActualSchemeMass
open Finset Filter
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946SmallClassApproxDraft
open DotJac20261227.Eq1939SourceVariance
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 5000000

theorem prime_product_lower (n : ℕ) (hn : 1≤n) :
    1/(n:ℝ)≤∏t∈Nat.primesLE n,(1-(t:ℝ)⁻¹) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n=0
    · subst n
      have he : Nat.primesLE 1=∅ := by
        ext t
        simp only [Nat.mem_primesLE,notMem_empty,iff_false]
        exact fun ⟨ht,hp⟩ => (not_le_of_gt hp.one_lt) ht
      simp [he]
    · have hn' : 1≤n := by omega
      have hnp : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      by_cases hp : (n+1).Prime
      · have he : Nat.primesLE (n+1)=insert (n+1) (Nat.primesLE n) := by
          ext t
          rw [Nat.mem_primesLE,mem_insert,Nat.mem_primesLE]
          constructor
          · intro ⟨ht,hpr⟩
            by_cases h : t=n+1
            · exact Or.inl h
            · exact Or.inr ⟨by omega,hpr⟩
          · rintro (rfl|⟨ht,hpr⟩)
            · exact ⟨le_rfl,hp⟩
            · exact ⟨by omega,hpr⟩
        have hnot : n+1∉Nat.primesLE n := fun hh=>(Nat.not_succ_le_self n) (Nat.mem_primesLE.mp hh).1
        rw [he,prod_insert hnot]
        have hbase : 0≤1-((n+1:ℕ):ℝ)⁻¹ := sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr (by exact_mod_cast (Nat.succ_pos n)))
        calc
          _ = (1-((n+1:ℕ):ℝ)⁻¹)*(1/(n:ℝ)) := by push_cast; field_simp [hnp.ne']; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (ih hn') hbase
      · have he : Nat.primesLE (n+1)=Nat.primesLE n := by
          ext t
          rw [Nat.mem_primesLE,Nat.mem_primesLE]
          constructor
          · intro ⟨ht,hpr⟩
            have hne : t≠n+1 := fun e=>hp (e▸hpr)
            exact ⟨by omega,hpr⟩
          · intro ⟨ht,hpr⟩;exact ⟨by omega,hpr⟩
        rw [he]
        exact (one_div_le_one_div_of_le hnp (by exact_mod_cast Nat.le_succ n)).trans (ih hn')

/-- Exact reference product exceeds 2/w for all sufficiently large w,
not just for a fixed finite population. -/
theorem actual_small_mass (w : ℝ) (hw : 1<w) (hv : 6≤Real.log w) (J : ℕ) (hJ : 0<J) :
    (∀t∈smallPrimes w,t.Prime∧(t:ℝ)≤w) ∧
    0 < mass J (smallPrimes w) ∧ (J:ℝ)≤ mass J (smallPrimes w)*w/2 := by
  let v:=Real.log w
  let n := ⌊w/v^12⌋₊
  have hv1 : 1≤v := by linarith
  have hv0 : 0<v := by linarith
  have hw0 := zero_lt_one.trans hw
  have hw2 : 2≤w := by
    rw [←Real.exp_log hw0]
    linarith [Real.add_one_le_exp (Real.log w)]
  have hpow : 2≤v^12 := (show 2≤v by linarith).trans (le_self_pow₀ hv1 (by norm_num))
  have hn : (n:ℝ)≤w/2 := (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_left hw0.le (by norm_num) hpow)
  have hsmall : ∀t∈smallPrimes w,t.Prime∧(t:ℝ)≤w := by
    intro t ht
    obtain ⟨hp,ht'⟩ := small_primes_actual w t ht
    exact ⟨hp,ht'.trans (div_le_self hw0.le (one_le_pow₀ hv1))⟩
  have hD : 2/w≤∏t∈smallPrimes w,(1-(t:ℝ)⁻¹) := by
    change 2/w≤∏t∈Nat.primesLE n,(1-(t:ℝ)⁻¹)
    by_cases h0:n=0
    · have he : Nat.primesLE 0=∅ := by
        ext t
        simp only [Nat.mem_primesLE,notMem_empty,iff_false]
        exact fun ⟨ht,hp⟩ => (not_le_of_gt hp.pos) ht
      rw [h0,he,prod_empty]
      exact (div_le_one hw0).mpr hw2
    · have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      refine le_trans ?_ (prime_product_lower n (by omega))
      apply (div_le_div_iff₀ hw0 hn').mpr
      linarith only [hn]
  have hD0 : 0<∏t∈smallPrimes w,(1-(t:ℝ)⁻¹) := (by positivity : 0<2/w).trans_le hD
  refine ⟨hsmall,mul_pos (by exact_mod_cast hJ) hD0,?_⟩
  unfold mass
  have hh := (div_le_iff₀ hw0).mp hD
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤(J:ℝ) by positivity)]

/-- Every tested prime really is at most U=w^(w^δ), including selected
and small primes. This is enough for coprimality with actual outer factors. -/
theorem scheme_test_cutoff {h : ℕ} (L : Fin h → Finset ℕ) (w δ : ℝ)
    (hw : 1<w) (hv : 6≤Real.log w) (hδ : 0<δ) (hL : ∀i,L i⊆testP w δ) :
    (∀t∈testPrimes (smallPrimes w) (value L),(t:ℝ)≤w^(w^δ)) ∧
      ∀i,Real.log (value L i:ℝ)≤w^δ*Real.log w := by
  have hw0:=zero_lt_one.trans hw
  have hv1 : 1≤Real.log w := by linarith
  have hD : 1≤w^δ := Real.one_le_rpow hw.le hδ.le
  have hU : w≤w^(w^δ) := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hw.le hD
  have hlarge (i : Coord L) : (value L i:ℝ)≤w^(w^δ) := by
    obtain ⟨hlo,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp (support_test L w δ hL i)).1
    exact (Nat.le_floor_iff' hp.ne_zero).mp hlo
  refine ⟨?_,?_⟩
  · intro t ht
    rcases mem_union.mp ht with hsmall|hbig
    · exact ((small_primes_actual w t hsmall).2.trans (div_le_self hw0.le (one_le_pow₀ hv1))).trans hU
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hbig
      exact hlarge i
  · intro i
    have hh := Real.log_le_log (show 0<(value L i:ℝ) by exact_mod_cast (support_prime L w δ hL i).pos) (hlarge i)
    rwa [Real.log_rpow hw0] at hh

/-- At the real outer prime-bin scale, U is eventually strictly smaller
than every bin lower end R, with a threshold uniform in R and in L. -/
theorem real_outer_cutoff {δ : ℝ} (hδ : δ<1) :
    ∀ᶠ w : ℝ in atTop, ∀ R : ℝ, 1<R →
      w/(10^5*(Real.log w)^2)≤Real.log R → w^(w^δ)≤R := by
  let c:=1-δ
  have hc:0<c := by unfold c;linarith
  have ht : ∀ᶠ v : ℝ in atTop,100000*v^3≤Real.exp (c*v) := by
    have he := ((tendsto_const_mul_atTop_of_pos hc).2 tendsto_id).eventually
      ((Real.isLittleO_pow_exp_atTop (n:=3)).bound (show 0<c^3/100000 by positivity))
    filter_upwards [he,eventually_ge_atTop (0:ℝ)] with v he hv
    simp only [id_eq] at he
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0≤(c*v)^3 by positivity),abs_of_nonneg (Real.exp_pos _).le] at he
    apply (mul_le_mul_iff_of_pos_left (show 0<c^3 by positivity)).mp
    nlinarith only [he]
  filter_upwards [Real.tendsto_log_atTop.eventually ht,eventually_gt_atTop (1:ℝ)] with w ht hw
  intro R hR hLog
  have hw0:=zero_lt_one.trans hw
  have hv:=Real.log_pos hw
  have hRp:=zero_lt_one.trans hR
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hw0 _) hRp).mp
  rw [Real.log_rpow hw0]
  refine le_trans ?_ hLog
  rw [Real.rpow_def_of_pos hw0]
  apply (le_div_iff₀ (by positivity)).mpr
  have hm:=mul_le_mul_of_nonneg_left ht (Real.exp_pos (Real.log w*δ)).le
  rw [←Real.exp_add,show Real.log w*δ+c*Real.log w=Real.log w by unfold c;ring,Real.exp_log hw0] at hm
  nlinarith only [hm]

end
end DotJac20261227.Eq1946ActualSchemeMass