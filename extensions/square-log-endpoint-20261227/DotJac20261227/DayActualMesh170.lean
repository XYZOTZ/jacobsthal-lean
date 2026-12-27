import SieveMesh170

open Real Finset JacobsthalQueue.Cell
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions
open scoped BigOperators
namespace DotJac20261227.DayActualMesh170
noncomputable section
open Classical

def prBelow (Q : Finset ℕ) (j : ℕ) := Q.filter (·<j)
def afterLast (Q : Finset ℕ) := Q.sup id+1
def coord (E v : ℝ) (low Q : Finset ℕ) (j : ℕ) := beta E v (low∪prBelow Q j)

theorem prefix_succ_in {Q : Finset ℕ} {j : ℕ} (h : j∈Q) :
    prBelow Q (j+1)=insert j (prBelow Q j) := by
  apply Finset.ext
  intro p
  simp only [prBelow,mem_filter,mem_insert,Nat.lt_succ_iff]
  constructor
  · rintro ⟨hp,hj⟩
    rcases eq_or_lt_of_le hj with he|hl
    · exact Or.inl he
    · exact Or.inr ⟨hp,hl⟩
  · rintro (rfl|⟨hp,hj⟩)
    · exact ⟨h,le_rfl⟩
    · exact ⟨hp,hj.le⟩

theorem prefix_succ_out {Q : Finset ℕ} {j : ℕ} (h : j∉Q) :
    prBelow Q (j+1)=prBelow Q j := by
  apply Finset.ext
  intro p
  simp only [prBelow,mem_filter,Nat.lt_succ_iff]
  constructor
  · rintro ⟨hp,hj⟩
    exact ⟨hp,lt_of_le_of_ne hj (fun h' => h (h' ▸ hp))⟩
  · exact fun hp=>⟨hp.1,hp.2.le⟩

theorem prefix_full (Q : Finset ℕ) : prBelow Q (afterLast Q)=Q := by
  apply filter_eq_self.mpr
  intro p hp
  exact Nat.lt_succ_of_le (show p≤Q.sup id from Finset.le_sup (f:=id) hp)

theorem coord_pos {E v : ℝ} {low Q : Finset ℕ} (hE : 0<E) (hv : 0<v)
    (hp : ∀ p∈low∪Q,Nat.Prime p) (j : ℕ) : 0<coord E v low Q j := by
  apply one_div_pos.mpr
  apply mul_pos (mul_pos hE hv)
  apply product_pos
  intro p h
  rcases mem_union.mp h with h|h
  · exact hp p (mem_union_left _ h)
  · exact hp p (mem_union_right _ (mem_filter.mp h).1)

theorem coord_jump {E v : ℝ} {low Q : Finset ℕ} (hE : 0<E) (hv : 0<v)
    (hd : Disjoint low Q) (hp : ∀ p∈low∪Q,Nat.Prime p) {j : ℕ} (hj : j∈Q) :
    coord E v low Q (j+1)=next (coord E v low Q j) j := by
  unfold coord
  rw [prefix_succ_in hj,Finset.union_insert]
  refine actual_next hE hv ?_ (hp j (mem_union_right _ hj)) ?_
  · intro p h
    rcases mem_union.mp h with h|h
    · exact hp p (mem_union_left _ h)
    · exact hp p (mem_union_right _ (mem_filter.mp h).1)
  · intro h
    rcases mem_union.mp h with h|h
    · exact Finset.disjoint_left.mp hd h hj
    · exact (lt_irrefl j) (mem_filter.mp h).2

/-- Telescopes potentials over exactly the finite set of active prime levels;
all integer gaps cost zero, and the largest active level is included. -/
theorem prime_prefix_telescope (Q : Finset ℕ) (σ : ℝ) (P t : ℕ→ℝ)
    (hit : ∀ j∈Q,0≤σ*(P j-t j-P (j+1)))
    (miss : ∀ j∉Q,P (j+1)=P j) :
    0≤σ*(P 0-(∑ j∈Q,t j)-P (afterLast Q)) := by
  have h (m : ℕ) : 0≤σ*(P 0-(∑ p∈prBelow Q m,t p)-P m) := by
    induction m with
    | zero => simp [prBelow]
    | succ j ih =>
      by_cases hj : j∈Q
      · have hnot : j∉prBelow Q j := fun hh=>(lt_irrefl j) (mem_filter.mp hh).2
        rw [prefix_succ_in hj,sum_insert hnot]
        nlinarith only [ih,hit j hj]
      · simpa only [prefix_succ_out hj,miss j hj] using ih
  simpa only [prefix_full] using h (afterLast Q)

theorem even_prime_model {E v κ R : ℝ} {low Q : Finset ℕ} (ch : ℕ→ℝ)
    (hE : 0<E) (hv : 0<v) (hk : 0≤κ) (hd : Disjoint low Q)
    (hp : ∀ p∈low∪Q,Nat.Prime p)
    (hgeom : ∀ p∈Q,coord E v low Q (p+1)<R ∧ R-coord E v low Q p≤ch p) :
    C κ extendedEven R (beta E v (low∪Q)) ≤ C κ extendedEven R (beta E v low) -
      ∑ p∈Q,C κ (F sieveA) (ch p) (coord E v low Q p)/p := by
  let P := fun j=>C κ extendedEven R (coord E v low Q j)
  let t := fun p : ℕ=>C κ (F sieveA) (ch p) (coord E v low Q p)/p
  have h := prime_prefix_telescope Q 1 P t (by
    intro p hq
    have hj := coord_jump hE hv hd hp hq
    have hg := hgeom p hq
    rw [hj] at hg
    have h1 : 1<(p:ℝ) := by exact_mod_cast (hp p (mem_union_right _ hq)).one_lt
    simpa only [P,t,one_mul,hj] using
      retained_even (coord_pos hE hv hp p) h1 hk hg.1 hg.2) (by
    intro j hj
    simp only [P,coord,prefix_succ_out hj])
  have hfirst : coord E v low Q 0=beta E v low := by simp [coord,prBelow]
  have hlast : coord E v low Q (afterLast Q)=beta E v (low∪Q) := by rw [coord,prefix_full]
  simpa only [P,t,hfirst,hlast,one_mul,sub_nonneg] using h

theorem odd_prime_model {E v κ R : ℝ} {low Q T : Finset ℕ} (ch : ℕ→ℝ)
    (hE : 0<E) (hv : 0<v) (hk : 0≤κ) (hR : 0<R) (hd : Disjoint low Q)
    (hp : ∀ p∈low∪Q,Nat.Prime p) (sub : T⊆Q)
    (hgeom : ∀ p∈Q,(p∈T → R-coord E v low Q p≤ch p) ∧ (p∉T → R≤3*coord E v low Q p)) :
    C κ (F sieveA) R (beta E v low)-
      ∑ p∈T,C κ (f sieveA) (ch p) (coord E v low Q p)/p ≤ C κ (F sieveA) R (beta E v (low∪Q)) := by
  let P := fun j=>C κ (F sieveA) R (coord E v low Q j)
  let t := fun p : ℕ=>C κ (f sieveA) (ch p) (coord E v low Q p)/p
  have h := prime_prefix_telescope Q (-1) P (fun p=>if p∈T then t p else 0) (by
    intro p hq
    have hj := coord_jump hE hv hd hp hq
    have h1 : 1<(p:ℝ) := by exact_mod_cast (hp p (mem_union_right _ hq)).one_lt
    by_cases hT : p∈T
    · simpa only [P,t,hj,ite_eq_left hT,neg_one_mul,neg_nonneg] using
        retained_odd (coord_pos hE hv hp p) h1 hk hR ((hgeom p hq).1 hT)
    · have hz := omitted_odd (κ:=κ) (coord_pos hE hv hp p) h1 hR ((hgeom p hq).2 hT)
      simp only [P,t,hj,ite_eq_right hT,sub_zero,hz,sub_self,mul_zero,le_refl]) (by
    intro j hj
    simp only [P,coord,prefix_succ_out hj])
  have hset : Q.filter (·∈T)=T := by
    apply Finset.ext
    intro p
    exact mem_filter.trans (and_iff_right_of_imp (fun h=>sub h))
  rw [←sum_filter,hset] at h
  have hfirst : coord E v low Q 0=beta E v low := by simp [coord,prBelow]
  have hlast : coord E v low Q (afterLast Q)=beta E v (low∪Q) := by rw [coord,prefix_full]
  simpa only [P,t,hfirst,hlast,neg_one_mul,neg_nonneg,sub_nonpos] using h

end
end DotJac20261227.DayActualMesh170
