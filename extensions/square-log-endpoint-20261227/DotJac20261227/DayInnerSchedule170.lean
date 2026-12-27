import DotJac20261227.DayScheduledOuter170

open Finset Real JacobsthalQueue.Cell
open scoped BigOperators
namespace DotJac20261227.DayInnerSchedule170
open DotJac20261227.DayActualMesh170 DotJac20261227.DayOuterModel170
open DotJac20261227.DayOuterTelescope DotJac20261227.DayFirstStop170
open DotJac20261227.DayScheduledOuter170
noncomputable section
open Classical

/-- Initial selected primes may come from the *previous* outer sieve.
They need not belong to the active inner-prime list. This is the exact
reuse needed at (1912), on the same integer interval and same residue list. -/
def GeneralInvariant (E v R₀ Γ : ℝ) (l : ℕ→ℝ) (low all s Q : Finset ℕ) (e : Bool) :=
  Prefix all Q ∧ Q⊆ all ∧ Disjoint s Q ∧
    if e then beta E v (low∪Q)< param R₀ Γ l s Q true else 0< param R₀ Γ l s Q false

theorem general_child {s Q all : Finset ℕ} {p : ℕ} (hq : Q⊆ all)
    (hd : Disjoint s Q) (hp : p∈ Q) : prBelow Q p⊆ all ∧ Disjoint (insert p s) (prBelow Q p) := by
  refine ⟨fun _ h=> hq (mem_filter.mp h).1,?_⟩
  apply disjoint_left.mpr
  intro j hj hQ
  rcases mem_insert.mp hj with rfl|hj
  · exact lt_irrefl _ (mem_filter.mp hQ).2
  · exact disjoint_left.mp hd hj (mem_filter.mp hQ).1

theorem scheduled_from (Y : ℕ) (low all : Finset ℕ) (A : ℕ→ℤ) (M E v κ R₀ Γ : ℝ)
    (l : ℕ→ℝ) (stop : Stop) (hM : 0< M) (hE : 0< E) (hv : 0< v) (hk : 0≤ κ)
    (hdis : Disjoint low all) (primes : ∀ p∈ low∪all,Nat.Prime p)
    (s₀ Q₀ : Finset ℕ) (e₀ : Bool)
    (hstart : GeneralInvariant E v R₀ Γ l low all s₀ Q₀ e₀)
    (cells : Cells E v Γ l low all) :
    let R := param R₀ Γ l
    let r := ref M E v κ low R
    let b := baseRef M E v κ low R
    let score := eval Y low A r b stop (keep R₀ Γ l) Q₀.card s₀ Q₀ e₀
    score.1-score.2 ≤
      if e₀ then DotJac20261227.DayOuter1893.node Y s₀ low Q₀ A-r s₀ Q₀ true
      else r s₀ Q₀ false-DotJac20261227.DayOuter1893.node Y s₀ low Q₀ A := by
  let R := param R₀ Γ l
  let r := ref M E v κ low R
  let b := baseRef M E v κ low R
  let row := keep R₀ Γ l
  let I := GeneralInvariant E v R₀ Γ l low all
  have pm (Q : Finset ℕ) (hq : Q⊆ all) : ∀ p∈ low∪Q,p.Prime := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact primes p (mem_union_left _ h)
    · exact primes p (mem_union_right _ (hq h))
  have massOK (s : Finset ℕ) : 0≤ mass M s := by
    apply div_nonneg hM.le
    apply Finset.prod_nonneg
    intro p _
    exact Nat.cast_nonneg p
  have cap (Q : Finset ℕ) (hq : Q⊆ all) (j : ℕ) :
      coord E v low Q j≤ beta E v (low∪Q) := by
    apply beta_mono hE hv _ (pm Q hq)
    intro p h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mp h).1
  have plus (Q : Finset ℕ) (hq : Q⊆ all) (j : ℕ) :
      coord E v low Q j≤ coord E v low Q (j+1) := by
    apply beta_mono hE hv
    · intro p h
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,Nat.lt_succ_of_lt (mem_filter.mp h).2⟩)
    · exact pm _ (fun _ h=> hq (mem_filter.mp h).1)
  have ev : ∀ s Q,I s Q true → stop s Q=false →
      (r s Q true≤ b s Q true-∑p∈ Q,r (insert p s) (Q.filter (·< p)) false) ∧
      (∀p∈ Q,I (insert p s) (Q.filter (·< p)) false) := by
    intro s Q hI _
    rcases hI with ⟨hpre,hq,hf,hr⟩
    change beta E v (low∪Q)< R s Q true at hr
    have upd (p : ℕ) (h : p∈ Q) := param_update R₀ Γ l
      (show p∉ s from fun hh=> disjoint_left.mp hf hh h) Q (prBelow Q p) true false
    constructor
    · apply even_model R (massOK s) hE hv hk (hdis.mono_right hq) (pm Q hq) hf
      intro p h
      refine ⟨(cap Q hq (p+1)).trans_lt hr,?_⟩
      change _≤ param R₀ Γ l (insert p s) (prBelow Q p) false
      rw [upd p h]
      exact sub_le_sub_left (cells Q hpre p h).1 _
    · intro p h
      obtain ⟨hq',hf'⟩ := general_child hq hf h
      refine ⟨prefix_child hpre h,hq',hf',?_⟩
      change 0< param R₀ Γ l (insert p s) (prBelow Q p) false
      rw [upd p h]
      exact sub_pos.mpr (((cells Q hpre p h).1.trans (cap Q hq p)).trans_lt hr)
  have od : ∀ s Q,I s Q false → row s Q⊆ Q ∧
      (b s Q false-∑p∈ row s Q,r (insert p s) (Q.filter (·< p)) true≤ r s Q false) ∧
      (∀p∈ row s Q,I (insert p s) (Q.filter (·< p)) true) := by
    intro s Q hI
    rcases hI with ⟨hpre,hq,hf,hr⟩
    change 0< R s Q false at hr
    have sub : row s Q⊆ Q := Finset.filter_subset ..
    have upd (p : ℕ) (h : p∈ Q) := param_update R₀ Γ l
      (show p∉ s from fun hh=> disjoint_left.mp hf hh h) Q (prBelow Q p) false true
    have double (p : ℕ) (h : p∈ row s Q) : 2*coord E v low Q p≤ R (insert p s) (prBelow Q p) true := by
      have hp := sub h
      have hb := (cells Q hpre p hp).2.2 (R s Q false) (Finset.mem_filter.mp h).2
      change _ ≤ param R₀ Γ l (insert p s) (prBelow Q p) true
      rw [upd p hp]
      exact (mul_le_mul_of_nonneg_left (plus Q hq p) (by norm_num : (0:ℝ)≤2)).trans hb
    refine ⟨sub,?_,?_⟩
    · apply odd_model R (massOK s) hE hv hk hr (hdis.mono_right hq) (pm Q hq) sub hf
      · intro p h
        constructor
        · intro _
          change _≤ param R₀ Γ l (insert p s) (prBelow Q p) true
          rw [upd p h]
          exact sub_le_sub_left (cells Q hpre p h).1 _
        · intro hn
          apply (cells Q hpre p h).2.1
          exact lt_of_not_ge (fun hh=> hn (Finset.mem_filter.mpr ⟨h,hh⟩))
      · intro p h
        exact (le_div_iff₀ (coord_pos hE hv (pm Q hq) p)).mpr (double p h)
    · intro p h
      have hp := sub h
      obtain ⟨hq',hf'⟩ := general_child hq hf hp
      refine ⟨prefix_child hpre hp,hq',hf',?_⟩
      change coord E v low Q p< R (insert p s) (prBelow Q p) true
      linarith only [coord_pos hE hv (pm Q hq) p,double p h]
  have htree := eval_branch Y low A r b stop row I ev od Q₀.card s₀ Q₀ e₀ le_rfl hstart
  exact actual_1893 htree
end
end DotJac20261227.DayInnerSchedule170
