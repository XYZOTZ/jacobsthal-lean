import DotJac20261227.Eq1946SmallRows

/-! Actual small-H row inclusion-exclusion. The error depends on the number
of divisors of rad H (2^omega), not phi(H), and handles arbitrary translated
forbidden residues, so the integer interval need not start at zero. -/
namespace DotJac20261227.Eq1946SmallJoint
open Finset DotJac20261227.Eq1941ActualCRT DotJac20261227.Eq1946SmallRows
open DotJac20261227.Bonferroni177 DotJac20261227.BonferroniBudget177
open scoped BigOperators Classical
noncomputable section

def avoiding (J Q r : ℕ) (D : Finset ℕ) (F : ℕ → Finset ℕ)
    (T : Finset ℕ) (g : ℕ→ℕ) : Finset ℕ :=
  (rows J Q r D F).filter (fun n => ∀ t∈T, n%t≠g t)

def retained (T : Finset ℕ) : ℝ := ∏ t∈T, (1-(t:ℝ)⁻¹)

/-- Arbitrary multi-forbidden residue intersections in an actual row of
integers, with simultaneous exclusions at a disjoint set of prime factors.
The floor error is exactly 2^|T| times the product of local hit counts. -/
theorem coprime_rows (J : ℕ) (D T : Finset ℕ) (F : ℕ→Finset ℕ) (g : ℕ→ℕ)
    (hD : ∀ t∈D,t.Prime) (hT : ∀ t∈T,t.Prime)
    (hF : ∀ t∈D,∀ a∈F t,a<t) (hg : ∀ t∈T,g t<t)
    (hdis : Disjoint D T) (Q r : ℕ) (hQ : 0<Q)
    (hcD : ∀ t∈D,Q.Coprime t) (hcT : ∀ t∈T,Q.Coprime t) :
    |((avoiding J Q r D F T g).card:ℝ)-
       (J:ℝ)/Q*(∏ t∈D,density F t)*retained T| ≤
       2^T.card*(∏ t∈D,((F t).card:ℝ)) := by
  classical
  induction T using Finset.induction_on generalizing Q r with
  | empty =>
    simpa [avoiding,retained] using allowed_rows J D F hD hF Q r hQ hcD
  | @insert t T ht ih =>
    have htP : t.Prime := hT t (mem_insert_self _ _)
    have hT' : ∀ s∈T,s.Prime := fun s hs => hT s (mem_insert_of_mem hs)
    have hg' : ∀ s∈T,g s<s := fun s hs => hg s (mem_insert_of_mem hs)
    have hd' : Disjoint D T := hdis.mono_right (subset_insert _ _)
    have hc' : ∀ s∈T,Q.Coprime s := fun s hs => hcT s (mem_insert_of_mem hs)
    have hct := hcT t (mem_insert_self _ _)
    obtain ⟨b,hb⟩ := crt_pair Q t r (g t) hct
    have hglt := hg t (mem_insert_self _ _)
    have hh : ∀ n:ℕ, n≡g t [MOD t] ↔ n%t=g t := by
      intro n
      change n%t=g t%t ↔ _
      rw [Nat.mod_eq_of_lt hglt]
    have hcD' : ∀ s∈D,(Q*t).Coprime s := by
      intro s hs
      apply Nat.Coprime.mul_left (hcD s hs)
      exact htP.coprime_iff_not_dvd.mpr (fun hd =>
        (Finset.disjoint_left.mp hdis hs) ((Nat.prime_dvd_prime_iff_eq htP (hD s hs)).mp hd ▸ mem_insert_self t T))
    have hcT' : ∀ s∈T,(Q*t).Coprime s := by
      intro s hs
      apply Nat.Coprime.mul_left (hc' s hs)
      exact htP.coprime_iff_not_dvd.mpr (fun hd =>
        ht ((Nat.prime_dvd_prime_iff_eq htP (hT' s hs)).mp hd ▸ hs))
    let A := avoiding J Q r D F T g
    let B := avoiding J (Q*t) b D F T g
    let C := avoiding J Q r D F (insert t T) g
    have hB : B=A.filter (fun n=>n%t=g t) := by
      ext n
      simp only [A,B,avoiding,rows,prog,mem_filter,hb,hh]
      tauto
    have hC : C=A.filter (fun n=>¬ n%t=g t) := by
      ext n
      simp only [A,C,avoiding,rows,prog,mem_filter,mem_insert,forall_eq_or_imp]
      tauto
    have hcards : B.card+C.card=A.card := by
      rw [hB,hC]
      have hd : Disjoint (A.filter (fun n=>n%t=g t)) (A.filter (fun n=>¬ n%t=g t)) := by
        apply Finset.disjoint_left.mpr
        intro n hn hm
        exact (mem_filter.mp hm).2 (mem_filter.mp hn).2
      rw [←card_union_of_disjoint hd]
      congr 1
      ext n
      simp only [mem_union,mem_filter]
      tauto
    have hcast : (C.card:ℝ)=(A.card:ℝ)-(B.card:ℝ) := by
      have hc : (B.card:ℝ)+(C.card:ℝ)=(A.card:ℝ) := by exact_mod_cast hcards
      linarith
    have hmain : (J:ℝ)/Q*(∏ s∈D,density F s)*retained (insert t T) =
        (J:ℝ)/Q*(∏ s∈D,density F s)*retained T -
        (J:ℝ)/(Q*t:ℕ)*(∏ s∈D,density F s)*retained T := by
      unfold retained
      rw [prod_insert ht]
      push_cast
      ring
    have h1 := ih hT' hg' hd' Q r hQ hcD hc'
    have h2 := ih hT' hg' hd' (Q*t) b (Nat.mul_pos hQ htP.pos) hcD' hcT'
    change |(C.card:ℝ)-_|≤_
    rw [hcast,hmain,card_insert_of_notMem ht,pow_succ]
    have he :
        (A.card:ℝ)-(B.card:ℝ)-
          ((J:ℝ)/Q*(∏ s∈D,density F s)*retained T-
            (J:ℝ)/(Q*t:ℕ)*(∏ s∈D,density F s)*retained T) =
        ((A.card:ℝ)-(J:ℝ)/Q*(∏ s∈D,density F s)*retained T)-
          ((B.card:ℝ)-(J:ℝ)/(Q*t:ℕ)*(∏ s∈D,density F s)*retained T) := by ring
    rw [he]
    apply (abs_sub _ _).trans
    calc
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring

/-- Exact Euler denominator for the actual integer H, not a squarefree
proxy. Non-squarefree H contributes each prime once. -/
theorem retained_totient (H : ℕ) (hH : 0<H) :
    retained H.primeFactors = (H.totient:ℝ)/H := by
  obtain h := Nat.totient_eq_mul_prod_factors H
  have hR : (H.totient:ℝ)=(H:ℝ)*retained H.primeFactors := by
    unfold retained
    have hcast := congrArg (fun q : ℚ => (q:ℝ)) h
    push_cast at hcast
    exact hcast
  apply (eq_div_iff (by exact_mod_cast hH.ne' : (H:ℝ) ≠ 0)).mpr
  rw [mul_comm,_root_.eq_comm]
  exact hR

/-- The exact arithmetical row estimate of §176.4. g assigns the translated
zero class for each factor of H. a supplies any subset of other local hits;
the factor 2^omega(H) is ≤ tau(H). -/
theorem actual_intersections (J Q r H : ℕ) (hH : 0<H) (hQ : 0<Q)
    (D : Finset ℕ) (F : ℕ→Finset ℕ) (g : ℕ→ℕ)
    (hD : ∀ t∈D,t.Prime) (hF : ∀ t∈D,∀ a∈F t,a<t)
    (hg : ∀ t∈H.primeFactors,g t<t) (hdis : Disjoint D H.primeFactors)
    (hcD : ∀ t∈D,Q.Coprime t) (hcH : Q.Coprime H) :
    |((avoiding J Q r D F H.primeFactors g).card:ℝ)-
      ((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q))*(∏ t∈D,density F t)| ≤
      2^H.primeFactors.card*(∏ t∈D,((F t).card:ℝ)) := by
  have h := coprime_rows J D H.primeFactors F g hD
    (fun t ht => Nat.prime_of_mem_primeFactors ht) hF hg hdis Q r hQ hcD
    (fun t ht => hcH.coprime_dvd_right (Nat.dvd_of_mem_primeFactors ht))
  rw [retained_totient H hH] at h
  convert h using 2; ring

/-- Actual finite intersection masses with the H-coprime restriction.
Their exact floor errors are inherited from integer rows, not sampled from
an imagined independent law. -/
theorem actual_mass (J Q r H : ℕ) (hH : 0<H) (hQ : 0<Q)
    (D : Finset ℕ) (F : ℕ→Finset ℕ) (g : ℕ→ℕ)
    (hD : ∀ t∈D,t.Prime) (hF : ∀ t∈D,∀ a∈F t,a<t)
    (hg : ∀ t∈H.primeFactors,g t<t) (hdis : Disjoint D H.primeFactors)
    (hcD : ∀ t∈D,Q.Coprime t) (hcH : Q.Coprime H) :
    |intersectionMass (avoiding J Q r ∅ F H.primeFactors g) (fun _ => 1)
       (fun t n=>n%t∈F t) D-
       ((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q))*(∏ t∈D,density F t)| ≤
       2^H.primeFactors.card*(∏ t∈D,((F t).card:ℝ)) := by
  have he : intersectionMass (avoiding J Q r ∅ F H.primeFactors g) (fun _ => 1)
       (fun t n=>n%t∈F t) D = ((avoiding J Q r D F H.primeFactors g).card:ℝ) := by
    have he' : intersectionMass (avoiding J Q r ∅ F H.primeFactors g) (fun _=>1)
        (fun t n=>n%t∈F t) D =
        ∑n∈(avoiding J Q r ∅ F H.primeFactors g).filter (fun n=>∀ t∈D,n%t∈F t),(1:ℝ) := by
      unfold intersectionMass
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro n _
      split_ifs <;> rfl
    rw [he']
    have hf : (avoiding J Q r ∅ F H.primeFactors g).filter
        (fun n=>∀ t∈D,n%t∈F t)=avoiding J Q r D F H.primeFactors g := by
      ext n
      simp only [avoiding,rows,mem_filter,notMem_empty]
      tauto
    rw [hf]
    simp
  rw [he]
  exact actual_intersections J Q r H hH hQ D F g hD hF hg hdis hcD hcH

/-- True two-sided small-H sieve with finite order 2k+1. All assumptions
beyond primality and disjointness concern only scalar sizes. The allowed
sets may have two classes per prime (or more); zero retained local factors
are handled by the separate exact-empty case. -/
theorem actual_joint_sieve (J Q r H : ℕ) (hH : 0<H) (hQ : 0<Q)
    (S : Finset ℕ) (F : ℕ→Finset ℕ) (g : ℕ→ℕ)
    (hS : ∀ t∈S,t.Prime) (hF : ∀ t∈S,∀ a∈F t,a<t)
    (hg : ∀ t∈H.primeFactors,g t<t) (hdis : Disjoint S H.primeFactors)
    (hcS : ∀ t∈S,Q.Coprime t) (hcH : Q.Coprime H)
    (ε T : ℝ) (he : 0≤ε) (hT : 0<T) (k : ℕ)
    (hsize : ∀ D∈S.powerset,D.card≤2*k+1 →
      2^H.primeFactors.card*(∏ t∈D,((F t).card:ℝ)) ≤
      ε*((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q))*(∏ t∈D,density F t)) :
    |survivingMass S (avoiding J Q r ∅ F H.primeFactors g) (fun _=>1)
      (fun t n=>n%t∈F t) -
      ((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q))*(∏ t∈S,(1-density F t))| ≤
      ε*((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q))*(∏ t∈S,(1+density F t)) +
      ((J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q))*Real.exp (T*(∑ t∈S,density F t))/T^(2*k+1) := by
  let L := (J:ℝ)*(H.totient:ℝ)/((H:ℝ)*Q)
  have hL : 0≤L := by dsimp [L]; positivity
  have hβ (t : ℕ) (ht : t∈S) : 0≤density F t ∧ density F t≤1 := by
    have hcard : (F t).card≤t := by
      have hs : F t ⊆ range t := fun a ha => mem_range.mpr (hF t ht a ha)
      simpa using card_le_card hs
    unfold density
    have ht' : 0<(t:ℝ) := by exact_mod_cast (hS t ht).pos
    exact ⟨by positivity,(div_le_one ht').mpr (by exact_mod_cast hcard)⟩
  have hrow (D : Finset ℕ) (hD : D∈S.powerset) (hk : D.card≤2*k+1) :=
    (actual_mass J Q r H hH hQ D F g
      (fun t ht=>hS t (mem_powerset.mp hD ht))
      (fun t ht=>hF t (mem_powerset.mp hD ht)) hg
      (hdis.mono_left (mem_powerset.mp hD)) (fun t ht=>hcS t (mem_powerset.mp hD ht)) hcH).trans
      (hsize D hD hk)
  have hbound := two_sided S (avoiding J Q r ∅ F H.primeFactors g) (fun _=>1)
    (fun t n=>n%t∈F t) (fun _ _=>by norm_num) (density F) L ε hL he hβ k hrow
  have htail := next_order_tilt S (density F) (fun t ht=>(hβ t ht).1) (2*k+1) T hT
  apply hbound.trans
  apply add_le_add (le_refl _)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left htail hL

end
end DotJac20261227.Eq1946SmallJoint




