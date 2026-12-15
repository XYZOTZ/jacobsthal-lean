import JacobsthalResearch.IntervalFinite
import Mathlib.Data.Nat.Totient

open Finset

namespace JacobsthalResearch.Interval
noncomputable section

theorem omit_one_residue (S : Finset ℤ) {p : ℕ} (hp : 0 < p) :
    ∃ T : Finset ℤ, T ⊆ S ∧ SparseAt T p ∧
      (1 - (p:ℝ)⁻¹) * S.card ≤ (T.card:ℝ) := by
  let R := Finset.Ico (0:ℤ) (p:ℤ)
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp
  have hp'' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hr : R.Nonempty := ⟨0,mem_Ico.mpr ⟨le_rfl,hp'⟩⟩
  have hc : R.card = p := by simp [R]
  let f := fun n : ℤ => n % p
  have hm : Set.MapsTo f (S : Set ℤ) R := fun n _ =>
    mem_Ico.mpr ⟨Int.emod_nonneg _ hp'.ne',Int.emod_lt_of_pos _ hp'⟩
  have hs := card_eq_sum_card_fiberwise hm
  have hsum : ∑ a ∈ R, (S.filter (fun n => f n = a)).card * p ≤ ∑ _ ∈ R, S.card := by
    rw [← sum_mul, ← hs, sum_const, hc, smul_eq_mul, mul_comm]
  obtain ⟨a,ha,ha'⟩ := exists_le_of_sum_le hr hsum
  let T := S.filter (fun n => ¬ f n = a)
  refine ⟨T, filter_subset _ _, ⟨a,?_⟩,?_⟩
  · have he : T.filter (fun n => Int.ModEq (p:ℤ) n a) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨hnt,hm⟩ := mem_filter.mp hn
      apply (mem_filter.mp hnt).2
      exact (show n % (p:ℤ) = a % p from hm).trans (Int.emod_eq_of_lt
        (mem_Ico.mp ha).1 (mem_Ico.mp ha).2)
    rw [he]
    simp
  · have hle : ((S.filter (fun n => f n = a)).card : ℝ) * p ≤ S.card := by exact_mod_cast ha'
    have he : ((S.filter (fun n => f n = a)).card:ℝ) + T.card = S.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := S) (fun n => f n = a)
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * p) he]

/-- 对需要补充的素数逐次删除出现次数最少的余数类。 -/
theorem omit_residues (S : Finset ℤ) (P : Finset ℕ) (h : ∀ p ∈ P, 0 < p) :
    ∃ T : Finset ℤ, T ⊆ S ∧ (∀ p ∈ P, SparseAt T p) ∧
      (∏ p ∈ P, (1 - (p:ℝ)⁻¹)) * S.card ≤ (T.card:ℝ) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨S,by simp,by simp,by simp⟩
  | @insert p P hp ih =>
    have hpos := h p (mem_insert_self p P)
    obtain ⟨U,hu,hpU,he⟩ := ih (fun q hq => h q (mem_insert_of_mem hq))
    obtain ⟨T,ht,htp,hl⟩ := omit_one_residue U hpos
    refine ⟨T,ht.trans hu,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact htp
      · exact sparseAt_mono ht (hpU q hq)
    · rw [prod_insert hp, mul_assoc]
      refine (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ?_)).trans hl
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hpos)

theorem totient_ratio {Q : ℕ} (hQ : 0 < Q) :
    (Q.totient:ℝ)/Q = ∏ p ∈ Q.primeFactors, (1 - (p:ℝ)⁻¹) := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors Q)
  push_cast at h
  rw [div_eq_iff (by positivity : (Q:ℝ) ≠ 0), mul_comm]
  exact h

/-- 为 Q 的素因子补充余数条件，同时保留至少 φ(Q)/Q 比例的点。 -/
theorem complete_sparse {S : Finset ℤ} {Q : ℕ} (hQ : 0 < Q)
    (h : ∀ p : ℕ, p.Prime → ¬ p ∣ Q → SparseAt S p) :
    ∃ T : Finset ℤ, T ⊆ S ∧ Sparse T ∧ (Q.totient:ℝ)/Q * S.card ≤ (T.card:ℝ) := by
  obtain ⟨T,ht,hs,hc⟩ := omit_residues S Q.primeFactors (fun _ hp => Nat.pos_of_mem_primeFactors hp)
  rw [totient_ratio hQ]
  refine ⟨T,ht,?_,hc⟩
  intro p hp
  by_cases hd : p ∣ Q
  · exact hs _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hQ.ne'⟩)
  · exact sparseAt_mono ht (h _ hp hd)

end
end JacobsthalResearch.Interval
