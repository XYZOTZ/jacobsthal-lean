import DotJac20261227.DayActualMesh170

open Real Finset JacobsthalQueue.Cell
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open BuchstabBridge LinearSieveFunctions
open scoped BigOperators
namespace DotJac20261227.DayOuterModel170
open DotJac20261227.DayActualMesh170
noncomputable section
open Classical

abbrev StateRef := Finset ℕ→Finset ℕ→Bool→ℝ

def mass (M : ℝ) (s : Finset ℕ) : ℝ := M / ∏ p∈s,(p:ℝ)

theorem mass_insert (M : ℝ) {s : Finset ℕ} {p : ℕ} (hf : p∉s) :
    mass M (insert p s)=mass M s / p := by
  simp only [mass,prod_insert hf,div_div]
  congr 1
  ring

def kindF (e : Bool) : ℝ→ℝ := if e then extendedEven else F sieveA

def ref (M E v κ : ℝ) (low : Finset ℕ) (R : StateRef) : StateRef :=
  fun s Q e=>mass M s*C κ (kindF e) (R s Q e) (beta E v (low∪Q))
def baseRef (M E v κ : ℝ) (low : Finset ℕ) (R : StateRef) : StateRef :=
  fun s Q e=>mass M s*C κ (kindF e) (R s Q e) (beta E v low)

theorem ordinary_at_even {s : ℝ} (h : 2≤ s) : extendedEven s=f sieveA s := by
  rcases eq_or_lt_of_le h with he|ht
  · subst s
    norm_num [extendedEven,f_initial sieveA (le_refl (2:ℝ)),Real.log_one]
  · simp only [extendedEven,ite_eq_right (not_le.mpr ht)]

theorem even_model {M E v κ : ℝ} {low Q s : Finset ℕ} (R : StateRef)
    (hm : 0≤mass M s) (hE : 0<E) (hv : 0<v) (hk : 0≤κ) (hd : Disjoint low Q)
    (hp : ∀ p∈low∪Q,Nat.Prime p) (fresh : Disjoint s Q)
    (geom : ∀ p∈Q,coord E v low Q (p+1)<R s Q true ∧
      R s Q true-coord E v low Q p≤R (insert p s) (prBelow Q p) false) :
    ref M E v κ low R s Q true ≤ baseRef M E v κ low R s Q true-
      ∑ p∈Q,ref M E v κ low R (insert p s) (prBelow Q p) false := by
  let ch := fun p=>R (insert p s) (prBelow Q p) false
  have h := mul_le_mul_of_nonneg_left (even_prime_model ch hE hv hk hd hp geom) hm
  rw [mul_sub,Finset.mul_sum] at h
  have hs : (∑ p∈Q, mass M s*(C κ (F sieveA) (ch p) (coord E v low Q p)/p)) =
      ∑ p∈Q,ref M E v κ low R (insert p s) (prBelow Q p) false := by
    apply sum_congr rfl
    intro p hq
    have hf : p∉s := fun h'=>Finset.disjoint_left.mp fresh h' hq
    change mass M s*(C κ (F sieveA) _ _/p)=mass M (insert p s)*C κ (F sieveA) _ _
    rw [mass_insert M hf]
    dsimp only [ch,coord]
    ring
  rw [hs] at h
  exact h

theorem odd_model {M E v κ : ℝ} {low Q T s : Finset ℕ} (R : StateRef)
    (hm : 0≤mass M s) (hE : 0<E) (hv : 0<v) (hk : 0≤κ) (hR : 0<R s Q false)
    (hd : Disjoint low Q) (hp : ∀ p∈low∪Q,Nat.Prime p) (sub : T⊆Q) (fresh : Disjoint s Q)
    (geom : ∀ p∈Q,
      (p∈T → R s Q false-coord E v low Q p≤R (insert p s) (prBelow Q p) true) ∧
      (p∉T → R s Q false≤3*coord E v low Q p))
    (child_dom : ∀ p∈T,2≤ R (insert p s) (prBelow Q p) true / coord E v low Q p) :
    baseRef M E v κ low R s Q false-
      ∑ p∈T,ref M E v κ low R (insert p s) (prBelow Q p) true ≤ ref M E v κ low R s Q false := by
  let ch := fun p=>R (insert p s) (prBelow Q p) true
  have h := mul_le_mul_of_nonneg_left (odd_prime_model ch hE hv hk hR hd hp sub geom) hm
  rw [mul_sub,Finset.mul_sum] at h
  have hs : (∑ p∈T,mass M s*(C κ (f sieveA) (ch p) (coord E v low Q p)/p)) =
      ∑ p∈T,ref M E v κ low R (insert p s) (prBelow Q p) true := by
    apply sum_congr rfl
    intro p hq
    have hf : p∉s := fun h'=>Finset.disjoint_left.mp fresh h' (sub hq)
    change mass M s*(C κ (f sieveA) (ch p) (coord E v low Q p)/p)=
      mass M (insert p s)*C κ extendedEven (ch p) (coord E v low Q p)
    rw [mass_insert M hf]
    simp only [C]
    rw [ordinary_at_even (show 2≤ch p/coord E v low Q p from child_dom p hq)]
    ring
  rw [hs] at h
  exact h

end
end DotJac20261227.DayOuterModel170