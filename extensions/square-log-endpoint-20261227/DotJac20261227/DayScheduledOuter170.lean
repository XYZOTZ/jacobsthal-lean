import DotJac20261227.DayOuterModel170
import DotJac20261227.DayFirstStop170
import DotJac20261227.DayCutoffs170
import DotJac20261227.OddPrimeProduct177

open Finset Real JacobsthalQueue.Cell
open scoped BigOperators
namespace DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayActualMesh170 DotJac20261227.DayOuterModel170
open DotJac20261227.DayOuterTelescope DotJac20261227.DayFirstStop170
noncomputable section
open Classical

def param (R₀ Γ : ℝ) (l : ℕ→ℝ) : Reference :=
  fun s _ _ => R₀-∑p∈ s,(l p-Γ)
def keep (R₀ Γ : ℝ) (l : ℕ→ℝ) : Rows :=
  fun s Q => Q.filter (fun p=>3*l p-Γ/2≤ param R₀ Γ l s Q false)

theorem param_update (R₀ Γ : ℝ) (l : ℕ→ℝ) {s : Finset ℕ} {p : ℕ} (hf : p∉ s)
    (Q T : Finset ℕ) (i j : Bool) :
    param R₀ Γ l (insert p s) T j=param R₀ Γ l s Q i-(l p-Γ) := by
  simp only [param,sum_insert hf]
  ring

theorem beta_mono {E v : ℝ} {S T : Finset ℕ} (hE : 0< E) (hv : 0< v)
    (sub : S⊆ T) (hp : ∀ p∈ T,p.Prime) : beta E v S≤ beta E v T := by
  have hprod := OddPrimeProduct177.subset_product_lower S T sub (fun p:ℕ=>1-1/(p:ℝ)) (by
    intro p h
    have h1 : 1<(p:ℝ) := by exact_mod_cast (hp p h).one_lt
    exact ⟨sub_nonneg.mpr ((div_le_one (zero_lt_one.trans h1)).mpr h1.le),
      sub_le_self _ (by positivity)⟩)
  apply one_div_le_one_div_of_le (mul_pos (mul_pos hE hv) (product_pos hp))
  exact mul_le_mul_of_nonneg_left hprod (mul_pos hE hv).le

def Prefix (all Q : Finset ℕ) : Prop := Q=all ∨ ∃ P : ℕ,Q=prBelow all P

theorem prefix_child {all Q : Finset ℕ} {p : ℕ} (h : Prefix all Q) (hp : p∈ Q) :
    Prefix all (prBelow Q p) := by
  right
  refine ⟨p,?_⟩
  rcases h with h|⟨P,h⟩
  · rw [h]
  · subst Q
    exact DotJac20261227.DayCutoffs170.nest_cut all (mem_filter.mp hp).2.le

def Invariant (E v R₀ Γ : ℝ) (l : ℕ→ℝ) (low all s Q : Finset ℕ) (e : Bool) :=
  Prefix all Q ∧ s⊆ all ∧ Q⊆ all ∧ Disjoint s Q ∧
    if e then beta E v (low∪Q)< param R₀ Γ l s Q true else 0< param R₀ Γ l s Q false

/-- Cell precision sufficient for a concrete retained/omitted decision for
all R. The incoming Mertens/grid estimate is only required on true p rows;
no output of the counting recursion occurs in this assumption. -/
def Cells (E v Γ : ℝ) (l : ℕ→ℝ) (low all : Finset ℕ) :=
  ∀ (Q : Finset ℕ),Prefix all Q → ∀ p∈ Q,
    l p-Γ≤ coord E v low Q p ∧
    (∀ R : ℝ, R<3*l p-Γ/2 → R≤3*coord E v low Q p) ∧
    (∀ R : ℝ, 3*l p-Γ/2≤ R → 2*coord E v low Q (p+1)≤ R-(l p-Γ))

/-- Uniform cells on the one canonical outer prime list automatically hold
on every strict descendant prefix, without an extra uniformity hypothesis
over arbitrary subsets of primes. -/
theorem cells_of_actual_pairs (E v Γ : ℝ) (l : ℕ→ℝ) (u z : ℕ)
    (h : ∀ p∈ DayCutoffs170.outer u z,
      l p-Γ ≤ 1/(E*v*OddPrimeProduct177.primeBase p) ∧
      (∀ R : ℝ,R<3*l p-Γ/2 → R≤3*(1/(E*v*OddPrimeProduct177.primeBase p))) ∧
      (∀ R : ℝ,3*l p-Γ/2≤ R → 2*(1/(E*v*JacobsthalQueue.FinalBridge226.V (p:ℝ)))≤ R-(l p-Γ))) :
    Cells E v Γ l u.primesLE (DayCutoffs170.outer u z) := by
  intro Q hpre p hp
  rcases hpre with hQ|⟨P,hQ⟩
  · subst Q
    obtain ⟨a,b⟩ := DayCutoffs170.actual_pair E v hp
    rw [a,b,DayCutoffs170.strict_V_is_primeBase]
    exact h p hp
  · subst Q
    obtain ⟨a,b⟩ := DayCutoffs170.actual_pair_desc E v hp
    rw [a,b,DayCutoffs170.strict_V_is_primeBase]
    exact h p (Finset.mem_filter.mp hp).1

/-- The set-only part of the invariant is automatic after a strict hit. -/
theorem set_child {s Q all : Finset ℕ} {p : ℕ} (hs : s⊆ all) (hq : Q⊆ all)
    (hd : Disjoint s Q) (hp : p∈ Q) :
    insert p s⊆ all ∧ prBelow Q p⊆ all ∧ Disjoint (insert p s) (prBelow Q p) := by
  refine ⟨Finset.insert_subset_iff.mpr ⟨hq hp,hs⟩,fun _ h=> hq (mem_filter.mp h).1,?_⟩
  apply disjoint_left.mpr
  intro j hj hq'
  rcases mem_insert.mp hj with he|hh
  · subst j
    exact (lt_irrefl p) (mem_filter.mp hq').2
  · exact disjoint_left.mp hd hh (mem_filter.mp hq').1

theorem scheduled_bound (Y : ℕ) (low all : Finset ℕ) (A : ℕ→ℤ) (M E v κ R₀ Γ : ℝ)
    (l : ℕ→ℝ) (stop : Stop) (hM : 0< M) (hE : 0< E) (hv : 0< v) (hk : 0≤ κ)
    (hdis : Disjoint low all) (primes : ∀ p∈ low∪all,Nat.Prime p)
    (root : beta E v (low∪all)< R₀) (cells : Cells E v Γ l low all) :
    let R := param R₀ Γ l
    let r := ref M E v κ low R
    let b := baseRef M E v κ low R
    let score := eval Y low A r b stop (keep R₀ Γ l) all.card ∅ all true
    score.1-score.2 ≤ DotJac20261227.DayOuter1893.node Y ∅ low all A-r ∅ all true := by
  let R := param R₀ Γ l
  let r := ref M E v κ low R
  let b := baseRef M E v κ low R
  let row := keep R₀ Γ l
  let I := Invariant E v R₀ Γ l low all
  have pm (Q : Finset ℕ) (hq : Q⊆ all) : ∀ p∈ low∪Q,p.Prime := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact primes p (mem_union_left _ h)
    · exact primes p (mem_union_right _ (hq h))
  have massOK (s : Finset ℕ) (_hs : s⊆ all) : 0≤ mass M s := by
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
    rcases hI with ⟨hpre,hs,hq,hf,hr⟩
    change beta E v (low∪Q)< R s Q true at hr
    have upd (p : ℕ) (h : p∈ Q) := param_update R₀ Γ l
      (show p∉ s from fun hh=> disjoint_left.mp hf hh h) Q (prBelow Q p) true false
    constructor
    · apply even_model R (massOK s hs) hE hv hk (hdis.mono_right hq) (pm Q hq) hf
      intro p h
      refine ⟨(cap Q hq (p+1)).trans_lt hr,?_⟩
      change _≤ param R₀ Γ l (insert p s) (prBelow Q p) false
      rw [upd p h]
      exact sub_le_sub_left (cells Q hpre p h).1 _
    · intro p h
      obtain ⟨hs',hq',hf'⟩ := set_child hs hq hf h
      refine ⟨prefix_child hpre h,hs',hq',hf',?_⟩
      change 0< param R₀ Γ l (insert p s) (prBelow Q p) false
      rw [upd p h]
      exact sub_pos.mpr (((cells Q hpre p h).1.trans (cap Q hq p)).trans_lt hr)
  have od : ∀ s Q,I s Q false → row s Q⊆ Q ∧
      (b s Q false-∑p∈ row s Q,r (insert p s) (Q.filter (·< p)) true≤ r s Q false) ∧
      (∀p∈ row s Q,I (insert p s) (Q.filter (·< p)) true) := by
    intro s Q hI
    rcases hI with ⟨hpre,hs,hq,hf,hr⟩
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
    · apply odd_model R (massOK s hs) hE hv hk hr (hdis.mono_right hq) (pm Q hq) sub hf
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
      obtain ⟨hs',hq',hf'⟩ := set_child hs hq hf hp
      refine ⟨prefix_child hpre hp,hs',hq',hf',?_⟩
      change coord E v low Q p< R (insert p s) (prBelow Q p) true
      linarith only [coord_pos hE hv (pm Q hq) p,double p h]
  have hroot : I ∅ all true := by
    refine ⟨Or.inl rfl,empty_subset _,Subset.rfl,Finset.disjoint_empty_left _,?_⟩
    simpa [param] using root
  have htree := eval_branch Y low A r b stop row I ev od all.card ∅ all true le_rfl hroot
  exact actual_1893 htree

end
end DotJac20261227.DayScheduledOuter170