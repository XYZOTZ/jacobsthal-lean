import DotJac20261227.Eq1941ActualCRT

/-! Actual §176.4 integer-row intersections: arbitrary finite permitted
residue sets, common prescribed class, and independent coprimality exclusions.
No distribution of the actual rows is assumed. -/
namespace DotJac20261227.Eq1946SmallRows
open Finset DotJac20261227.Eq1941ActualCRT
open scoped BigOperators Classical
noncomputable section

def rows (J Q r : ℕ) (D : Finset ℕ) (F : ℕ → Finset ℕ) : Finset ℕ :=
  (prog J Q r).filter (fun n => ∀ t ∈ D, n % t ∈ F t)

def density (F : ℕ → Finset ℕ) (t : ℕ) : ℝ := ((F t).card : ℝ)/t

theorem crt_pair (Q t r a : ℕ) (hc : Q.Coprime t) :
    ∃ b : ℕ, ∀ n : ℕ, n ≡ b [MOD Q*t] ↔
      n ≡ r [MOD Q] ∧ n ≡ a [MOD t] := by
  let b := Nat.chineseRemainder hc r a
  refine ⟨b, ?_⟩
  intro n
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1.trans b.property.1,h2.trans b.property.2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨h1.trans b.property.1.symm,h2.trans b.property.2.symm⟩

/-- Each actual residue row has error at most one. The disjoint union over
all local forbidden classes has error at most their product of cardinalities. -/
theorem allowed_rows (J : ℕ) (D : Finset ℕ) (F : ℕ → Finset ℕ)
    (hD : ∀ t∈D, t.Prime) (hF : ∀ t∈D, ∀ a∈F t,a<t)
    (Q r : ℕ) (hQ : 0<Q) (hc : ∀ t∈D,Q.Coprime t) :
    |((rows J Q r D F).card:ℝ)-(J:ℝ)/Q*(∏ t∈D,density F t)| ≤
      ∏ t∈D,((F t).card:ℝ) := by
  classical
  induction D using Finset.induction_on generalizing Q r with
  | empty =>
    simpa [rows] using progression_error J Q r hQ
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
    let A := rows J Q r (insert t D) F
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
    have hsum : ((A.card:ℕ):ℝ) = ∑ a∈F t,((rows J (Q*t) (b a) D F).card:ℝ) := by
      rw [hcard,Nat.cast_sum]
    have hdiff :
        ((A.card:ℕ):ℝ)-(J:ℝ)/Q*(∏ s∈insert t D,density F s) =
        ∑ a∈F t, (((rows J (Q*t) (b a) D F).card:ℝ)-(J:ℝ)/(Q*t:ℕ)*(∏ s∈D,density F s)) := by
      rw [hsum,prod_insert ht,sum_sub_distrib,sum_const,nsmul_eq_mul]
      unfold density
      push_cast
      ring
    change |((A.card:ℕ):ℝ)-_|≤_
    rw [hdiff,prod_insert ht]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ a∈F t,∏ s∈D,((F s).card:ℝ) := sum_le_sum (fun a _ =>
        ih htD hFc (Q*t) (b a) (Nat.mul_pos hQ hPt.pos) hc')
      _ = _ := by simp [nsmul_eq_mul]

end
end DotJac20261227.Eq1946SmallRows
