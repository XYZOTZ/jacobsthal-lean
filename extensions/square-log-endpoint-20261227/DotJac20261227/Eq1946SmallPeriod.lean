import DotJac20261227.Eq1946SmallRows

/-! Exact independent-count law on the T0 column: a true complete
integer residue period, with arbitrary local retained subsets.
This is a proof of factorization, not a distributional assumption. -/
namespace DotJac20261227.Eq1946SmallPeriod
open Finset DotJac20261227.Eq1941ActualCRT DotJac20261227.Eq1946SmallRows
open scoped BigOperators Classical
noncomputable section

theorem single_period (Q r : ℕ) (hQ : 0<Q) : (prog Q Q r).card=1 := by
  have he : prog Q Q r = {r%Q} := by
    ext n
    simp only [prog,mem_filter,mem_range,mem_singleton]
    constructor
    · rintro ⟨hn,hr⟩
      change n%Q=r%Q at hr
      simpa only [Nat.mod_eq_of_lt hn] using hr
    · intro he
      subst n
      exact ⟨Nat.mod_lt _ hQ,by simp [Nat.ModEq]⟩
  simp [he]

/-- Exact CRT independence on the whole common period; the actual
small-H k0 column has precisely this form. -/
theorem period_rows (D : Finset ℕ) (F : ℕ→Finset ℕ)
    (hD : ∀ t∈D,t.Prime) (hF : ∀ t∈D,∀ a∈F t,a<t)
    (Q r : ℕ) (hQ : 0<Q) (hc : ∀ t∈D,Q.Coprime t) :
    (rows (Q*∏ t∈D,t) Q r D F).card=∏ t∈D,(F t).card := by
  classical
  induction D using Finset.induction_on generalizing Q r with
  | empty => simp [rows,single_period Q r hQ]
  | @insert t D ht ih =>
    have htD : ∀ s∈D,s.Prime := fun s hs => hD s (mem_insert_of_mem hs)
    have hPt := hD t (mem_insert_self _ _)
    have hFc : ∀ s∈D,∀ a∈F s,a<s := fun s hs => hF s (mem_insert_of_mem hs)
    have hct := hc t (mem_insert_self _ _)
    have hmod : ∀ a : ℕ, ∃ b : ℕ, ∀ n : ℕ,
        n ≡ b [MOD Q*t] ↔ n ≡ r [MOD Q] ∧ n ≡ a [MOD t] :=
      fun a => crt_pair Q t r a hct
    choose b hb using hmod
    have hc' : ∀ s∈D,(Q*t).Coprime s := by
      intro s hs
      apply Nat.Coprime.mul_left (hc s (mem_insert_of_mem hs))
      exact hPt.coprime_iff_not_dvd.mpr (fun h => ht ((Nat.prime_dvd_prime_iff_eq hPt (htD s hs)).mp h ▸ hs))
    let J := Q*∏ s∈insert t D,s
    let A := rows J Q r (insert t D) F
    have hJ : J = (Q*t)*∏ s∈D,s := by dsimp [J]; rw [prod_insert ht,mul_assoc]
    have hm : ∀ n∈A,n%t∈F t := by
      intro n hn
      exact (mem_filter.mp hn).2 t (mem_insert_self _ _)
    have heq (a : ℕ) (ha : a∈F t) :
        A.filter (fun n => n%t=a) = rows J (Q*t) (b a) D F := by
      have ha' := hF t (mem_insert_self _ _) a ha
      ext n
      simp only [A,rows,prog,mem_filter,mem_insert,forall_eq_or_imp,hb a]
      change (((n ∈ range J ∧ n ≡ r [MOD Q]) ∧ (n%t ∈ F t ∧ ∀ s∈D,n%s∈F s)) ∧ n%t=a) ↔
        ((n∈range J ∧ n ≡ r [MOD Q] ∧ n ≡ a [MOD t]) ∧ ∀ s∈D,n%s∈F s)
      have hh : n ≡ a [MOD t] ↔ n%t=a := by
        change n%t=a%t ↔ _
        rw [Nat.mod_eq_of_lt ha']
      rw [hh]
      constructor
      · rintro ⟨⟨hn,hF'⟩,he⟩
        exact ⟨⟨hn.1,hn.2,he⟩,hF'.2⟩
      · rintro ⟨⟨hn,hr,ha''⟩,hF'⟩
        exact ⟨⟨⟨hn,hr⟩,ha'' ▸ ha,hF'⟩,ha''⟩
    have hcard : A.card = ∑ a∈F t,(rows J (Q*t) (b a) D F).card := by
      rw [card_eq_sum_card_fiberwise hm]
      exact sum_congr rfl (fun a ha => by rw [heq a ha])
    change A.card=_
    rw [hcard,prod_insert ht,hJ]
    simp_rw [ih htD hFc (Q*t) _ (Nat.mul_pos hQ hPt.pos) hc']
    simp

/-- Probabilities of all simultaneous retained classes in the actual
complete squarefree period. -/
theorem uniform_period (D : Finset ℕ) (F : ℕ→Finset ℕ)
    (hD : ∀ t∈D,t.Prime) (hF : ∀ t∈D,∀ a∈F t,a<t) :
    ((rows (∏ t∈D,t) 1 0 D F).card:ℝ)/(∏ t∈D,(t:ℝ)) =
      ∏ t∈D,density F t := by
  have h := period_rows D F hD hF 1 0 (by norm_num) (by simp)
  simp only [one_mul] at h
  rw [h,Nat.cast_prod]
  unfold density
  exact (Finset.prod_div_distrib _ _).symm

end
end DotJac20261227.Eq1946SmallPeriod

