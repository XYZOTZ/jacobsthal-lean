import DotJac20261227.DayInnerPoint1912
import DotJac20261227.DayProductTraceMass170

open Finset Real
open scoped BigOperators
namespace DotJac20261227.DayInnerRelative170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayPathSums170 DotJac20261227.DayLossPartition170
open DotJac20261227.DayOuterModel170 DotJac20261227.DayTrueLocalLoss170
open DotJac20261227.DayProductTraceMass170
noncomputable section
open Classical

theorem union_relative {s₀ s : Finset ℕ} (h : s₀⊆ s) : s₀∪(s\s₀)=s := by
  ext p
  constructor
  · intro hp
    rcases mem_union.mp hp with h₀|h₁
    · exact h h₀
    · exact (mem_sdiff.mp h₁).1
  · intro hp
    by_cases h₀ : p∈ s₀
    · exact mem_union_left _ h₀
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h₀⟩)

theorem relative_bounds (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (term : Bool) (n : ℕ) (s₀ Q₀ : Finset ℕ) (e₀ : Bool) {a : State}
    (ha : a∈ visit stop rows term n s₀ Q₀ e₀) : a.1\s₀⊆ Q₀ := by
  intro p hp
  obtain ⟨hA,hnot⟩ := mem_sdiff.mp hp
  have hsub := (visit_bounds stop rows hrows term n s₀ Q₀ e₀ ha).2.1 hA
  exact (mem_union.mp hsub).resolve_left hnot

theorem relative_selected_inj (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (term : Bool) (n : ℕ) (s₀ Q₀ : Finset ℕ) (e₀ : Bool) (hdis : Disjoint s₀ Q₀) :
    Set.InjOn (fun a:State=> a.1\s₀) ↑(visit stop rows term n s₀ Q₀ e₀) := by
  intro a ha b hb hEq
  apply selected_inj stop rows hrows term n s₀ Q₀ e₀ hdis ha hb
  change a.1=b.1
  calc
    a.1=s₀∪(a.1\s₀) := (union_relative (visit_bounds stop rows hrows term n s₀ Q₀ e₀ ha).1).symm
    _=s₀∪(b.1\s₀) := congrArg (fun t=> s₀∪t) hEq
    _=b.1 := union_relative (visit_bounds stop rows hrows term n s₀ Q₀ e₀ hb).1

/-- A true second-tree weight always counts only newly selected primes.
Using all primes in a state instead would silently divide by the outer d
again. -/
theorem relative_total_weight (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (term : Bool) (n : ℕ) (s₀ Q₀ : Finset ℕ) (e₀ : Bool) (hdis : Disjoint s₀ Q₀) :
    (∑ a∈ visit stop rows term n s₀ Q₀ e₀,weight (a.1\s₀))≤∏ p∈ Q₀,(1+1/(p:ℝ)) := by
  let H := visit stop rows term n s₀ Q₀ e₀
  have hsub : H.image (fun a:State=> a.1\s₀)⊆ Q₀.powerset := by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (relative_bounds stop rows hrows term n s₀ Q₀ e₀ ha)
  rw [←sum_image (relative_selected_inj stop rows hrows term n s₀ Q₀ e₀ hdis)]
  calc
    _≤∑ s∈ Q₀.powerset,weight s := sum_le_sum_of_subset_of_nonneg hsub (fun s _ _=> weight_nonneg s)
    _=_ := by unfold weight; simpa only [add_comm] using
      (Finset.prod_add_one (f:=fun p:ℕ=>1/(p:ℝ)) Q₀).symm

theorem relative_mass_exact {M : ℝ} {s₀ s : Finset ℕ} (hM : 0< M) (hsub : s₀⊆ s)
    (hp : ∀ p∈ s,p.Prime) : mass M s/mass M s₀=weight (s\s₀) := by
  have h0 : 0<∏ p∈ s₀,(p:ℝ) := prod_pos fun p hp' => by exact_mod_cast (hp p (hsub hp')).pos
  have hn : 0<∏ p∈ s\s₀,(p:ℝ) := prod_pos fun p hp' => by exact_mod_cast (hp p (mem_sdiff.mp hp').1).pos
  have he : (∏ p∈ s\s₀,(p:ℝ))*(∏ p∈ s₀,(p:ℝ))=∏ p∈ s,(p:ℝ) := prod_sdiff hsub
  rw [weight_eq_inverse]
  unfold mass
  rw [←he]
  field_simp [hM.ne',h0.ne',hn.ne']

/-- Exact raw loss per inner mass, over actual reachable non-stopped states
and *relative* reciprocal products of new hits. -/
theorem relative_loss_sum (Y : ℕ) (M E v κ : ℝ) (low s₀ Q₀ : Finset ℕ) (A : ℕ→ℤ)
    (R : StateRef) (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (n : ℕ) (e₀ : Bool) (hM : 0< M) (hpr : ∀ p∈ s₀∪Q₀,p.Prime) (hdis : Disjoint s₀ Q₀) :
    let r := ref M E v κ low R
    let b := baseRef M E v κ low R
    (eval Y low A r b stop rows n s₀ Q₀ e₀).2/mass M s₀ =
      ∑ a∈ visit stop rows false n s₀ Q₀ e₀,weight (a.1\s₀)*defect Y M E v κ low A R a := by
  let r := ref M E v κ low R
  let b := baseRef M E v κ low R
  change (eval Y low A r b stop rows n s₀ Q₀ e₀).2/mass M s₀=_
  rw [loss_sum_eq Y low A r b stop rows hrows n s₀ Q₀ e₀ hdis]
  unfold sumScore
  rw [sum_div]
  apply sum_congr rfl
  intro a ha
  obtain ⟨hsub,hS,_⟩ := visit_bounds stop rows hrows false n s₀ Q₀ e₀ ha
  have hs : ∀ p∈ a.1,p.Prime := fun p hp=> hpr p (hS hp)
  change rawLoss Y M E v κ a.1 low a.2.1 A R a.2.2/mass M s₀=_
  rw [actual_raw_loss Y E v κ low a.2.1 A R a.2.2 hM hs, mul_comm (mass M a.1),mul_div_assoc,
    relative_mass_exact hM hsub hs]
  unfold defect
  ring

/-- Pass a subfamily of genuine inner visits to a product envelope by
relative hit count, without any independent fake path array. -/
theorem relative_weight_le_product_envelope (stop : Stop) (rows : Rows) (hrows : ∀ s Q,rows s Q⊆ Q)
    (s₀ Q₀ : Finset ℕ) (fuel cap : ℕ) (e₀ term : Bool) (hpr : ∀ p∈ Q₀,p.Prime)
    (hdis : Disjoint s₀ Q₀) (H : Finset State) (hsub : H⊆ visit stop rows term fuel s₀ Q₀ e₀)
    (P : ℕ→Finset ℕ)
    (hmem : ∀ a∈ H,(a.1\s₀).card≤ cap ∧ primeProduct (a.1\s₀)∈ P (a.1\s₀).card) :
    (∑ a∈ H,weight (a.1\s₀))≤∑ n∈ range (cap+1),∑ d∈ P n,1/(d:ℝ) := by
  let key := fun a:State=>((a.1\s₀).card,primeProduct (a.1\s₀))
  let U := (range (cap+1)).biUnion (fun n=>(P n).image (fun d=>(n,d)))
  have hkey : Set.InjOn key ↑H := by
    intro a ha b hb he
    apply relative_selected_inj stop rows hrows term fuel s₀ Q₀ e₀ hdis (hsub ha) (hsub hb)
    exact prime_product_inj
      (fun p hp=> hpr p (relative_bounds stop rows hrows term fuel s₀ Q₀ e₀ (hsub ha) hp))
      (fun p hp=> hpr p (relative_bounds stop rows hrows term fuel s₀ Q₀ e₀ (hsub hb) hp))
      (congrArg Prod.snd he)
  have hU : H.image key⊆ U := by
    intro a ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨hn,hd⟩ := hmem s hs
    exact mem_biUnion.mpr ⟨(s.1\s₀).card,mem_range.mpr (Nat.lt_succ_of_le hn),
      mem_image.mpr ⟨primeProduct (s.1\s₀),hd,rfl⟩⟩
  calc
    _=∑ a∈ H.image key,1/(a.2:ℝ) := by
      rw [sum_image hkey]
      exact sum_congr rfl fun a _=> weight_product (a.1\s₀)
    _≤∑ a∈ U,1/(a.2:ℝ) := sum_le_sum_of_subset_of_nonneg hU (fun _ _ _=> by positivity)
    _=_ := by
      unfold U
      rw [sum_biUnion]
      · apply sum_congr rfl
        intro n _
        rw [sum_image]
        intro a _ b _ h
        exact congrArg Prod.snd h
      · intro n hn m hm hnm
        apply disjoint_left.mpr
        intro a ha hb
        obtain ⟨x,_,hx⟩ := mem_image.mp ha
        obtain ⟨y,_,hy⟩ := mem_image.mp hb
        exact hnm (congrArg Prod.fst (hx.trans hy.symm))

end
end DotJac20261227.DayInnerRelative170
