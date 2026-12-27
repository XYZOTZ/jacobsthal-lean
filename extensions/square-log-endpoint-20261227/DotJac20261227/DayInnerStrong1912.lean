import DotJac20261227.DayInnerSchedule170
import DotJac20261227.DayVisitTrace170
import DotJac20261227.DayInnerBetaTight1912

open Real Finset Set JacobsthalQueue.Cell
open scoped BigOperators
namespace DotJac20261227.DayInnerStrong1912
open DotJac20261227.DayActualMesh170 DotJac20261227.DayOuterModel170
open DotJac20261227.DayScheduledOuter170 DotJac20261227.DayInnerSchedule170
open DotJac20261227.DayPathFamilies170 DotJac20261227.DayFirstStop170
open DotJac20261227.DayOuterTelescope DotJac20261227.DayOuter1893
noncomputable section
open Classical

/-- These two relaxed root ratios are preserved by *every* inner visit,
including the root and its first step. No exceptional first-step
argument or postulated terminal length is needed. -/
def sideMin (e : Bool) : ℝ := if e then 199/100 else 99/100

def Strong (E v R₀ Γ : ℝ) (l : ℕ→ℝ) (low all s Q : Finset ℕ) (e : Bool) : Prop :=
  Prefix all Q ∧ Q ⊆ all ∧ Disjoint s Q ∧
    sideMin e*beta E v (low∪Q) ≤ param R₀ Γ l s Q e

theorem beta_positive {E v : ℝ} {S : Finset ℕ} (hE : 0< E) (hv : 0< v)
    (hp : ∀ p∈ S,p.Prime) : 0< beta E v S :=
  one_div_pos.mpr (mul_pos (mul_pos hE hv) (product_pos hp))

theorem strong_child (E v R₀ Γ : ℝ) (l : ℕ→ℝ) (low all : Finset ℕ)
    (hE : 0< E) (hv : 0< v) (primes : ∀ p∈ low∪all,p.Prime)
    (cells : Cells E v Γ l low all) {s Q : Finset ℕ} {e : Bool} {p : ℕ}
    (hI : Strong E v R₀ Γ l low all s Q e)
    (hp : p∈ nextRows (keep R₀ Γ l) s Q e) :
    Strong E v R₀ Γ l low all (insert p s) (prBelow Q p) (!e) := by
  obtain ⟨hpre,hq,hdis,hr⟩ := hI
  have hpQ : p∈ Q := next_sub (keep R₀ Γ l) (fun _ _ => filter_subset ..) s Q e hp
  have pm : ∀ q∈ low∪Q,q.Prime := fun q h => primes q (by
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (hq h))
  have hcell := cells Q hpre p hpQ
  obtain ⟨hq',hdis'⟩ := general_child hq hdis hpQ
  refine ⟨prefix_child hpre hpQ,hq',hdis',?_⟩
  have hcap : coord E v low Q p≤ beta E v (low∪Q) := by
    apply beta_mono hE hv _ pm
    intro q h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mp h).1
  have hplus : coord E v low Q p≤ coord E v low Q (p+1) := by
    apply beta_mono hE hv
    · intro q h
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,Nat.lt_succ_of_lt (mem_filter.mp h).2⟩)
    · intro q h
      apply pm q
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mp h).1
  have hp0 := coord_pos hE hv pm p
  have hnew := param_update R₀ Γ l
    (show p∉ s from fun hh => disjoint_left.mp hdis hh hpQ) Q (prBelow Q p) e (!e)
  cases e
  · have hrkeep : 3*l p-Γ/2≤ param R₀ Γ l s Q false := by
      have hh : p∈ keep R₀ Γ l s Q := by simpa only [nextRows,Bool.false_eq_true,ite_false] using hp
      exact (mem_filter.mp hh).2
    have hstrong := hcell.2.2 (param R₀ Γ l s Q false) hrkeep
    change (199/100:ℝ)*coord E v low Q p≤ param R₀ Γ l (insert p s) (prBelow Q p) true
    change param R₀ Γ l (insert p s) (prBelow Q p) true=
      param R₀ Γ l s Q false-(l p-Γ) at hnew
    rw [hnew]
    nlinarith only [hstrong,mul_le_mul_of_nonneg_left hplus (show 0≤(2:ℝ) by norm_num),hp0.le]
  · change (199/100:ℝ)*beta E v (low∪Q)≤ param R₀ Γ l s Q true at hr
    change (99/100:ℝ)*coord E v low Q p≤ param R₀ Γ l (insert p s) (prBelow Q p) false
    change param R₀ Γ l (insert p s) (prBelow Q p) false=
      param R₀ Γ l s Q true-(l p-Γ) at hnew
    rw [hnew]
    nlinarith only [hcap,hcell.1,hr]

/-- Universal actual visit invariant for a no-stop inner tree, with
arbitrary already-selected outer primes. -/
theorem strong_visit (E v R₀ Γ : ℝ) (l : ℕ→ℝ) (low all : Finset ℕ)
    (hE : 0< E) (hv : 0< v) (primes : ∀ p∈ low∪all,p.Prime)
    (cells : Cells E v Γ l low all) (term : Bool) (n : ℕ) (s Q : Finset ℕ) (e : Bool)
    (hI : Strong E v R₀ Γ l low all s Q e) {a : State}
    (ha : a∈ visit (fun _ _=> false) (keep R₀ Γ l) term n s Q e) :
    Strong E v R₀ Γ l low all a.1 a.2.1 a.2.2 := by
  induction n generalizing s Q e a with
  | zero =>
    simp only [visit,rootSet] at ha
    split at ha
    · simp only [Finset.mem_singleton] at ha
      subst a
      exact hI
    · simp at ha
  | succ n ih =>
    simp only [visit,halted,Bool.and_false] at ha
    rcases mem_union.mp ha with ha|ha
    · simp only [rootSet] at ha
      split at ha
      · simp only [Finset.mem_singleton] at ha
        subst a
        exact hI
      · simp at ha
    · rcases mem_biUnion.mp ha with ⟨p,hp,hp'⟩
      have hc := strong_child E v R₀ Γ l low all hE hv primes cells hI hp
      exact ih _ _ _ hc hp'

theorem visited_radius_lower (E v R₀ Γ : ℝ) (l : ℕ→ℝ) (low all : Finset ℕ)
    (hE : 0< E) (hv : 0< v) (primes : ∀ p∈ low∪all,p.Prime)
    (cells : Cells E v Γ l low all) (term : Bool) (n : ℕ) (s Q : Finset ℕ) (e : Bool)
    (hI : Strong E v R₀ Γ l low all s Q e) {a : State}
    (ha : a∈ visit (fun _ _=> false) (keep R₀ Γ l) term n s Q e) :
    (99/100:ℝ)*beta E v low≤ param R₀ Γ l a.1 a.2.1 a.2.2 := by
  obtain ⟨_,hq,_,hr⟩ := strong_visit E v R₀ Γ l low all hE hv primes cells term n s Q e hI ha
  have pm : ∀ p∈ low∪a.2.1,p.Prime := fun p h=> primes p (by
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (hq h))
  have mono : beta E v low≤ beta E v (low∪a.2.1) := beta_mono hE hv subset_union_left pm
  have hb := (beta_positive hE hv pm).le
  calc
    _ ≤ (99/100:ℝ)*beta E v (low∪a.2.1) := mul_le_mul_of_nonneg_left mono (by norm_num)
    _ ≤ sideMin a.2.2 * beta E v (low∪a.2.1) := by
      apply mul_le_mul_of_nonneg_right _ hb
      cases a.2.2 <;> norm_num [sideMin]
    _ ≤ _ := hr

/-- Once the true inner β scale and unit tracking error have been
proved, all inner real index intervals have log-length at least .9D₀. -/
theorem inner_length_scalar {v D₀ R L : ℝ} (hv : 0< v) (hD : 100≤ D₀)
    (hR : (99/100:ℝ)*(99/100:ℝ)*D₀≤ R) (htrack : |R-L/v|≤1) :
    (9/10:ℝ)≤ L/(D₀*v) := by
  have hD0 : 0< D₀ := by linarith
  apply (le_div_iff₀ (mul_pos hD0 hv)).mpr
  have ht : (9/10:ℝ)*D₀≤ L/v := by linarith only [hD,hR,(abs_le.mp htrack).2]
  have hh := (le_div_iff₀ hv).mp ht
  convert hh using 1; ring

#print axioms strong_child
#print axioms strong_visit
#print axioms visited_radius_lower
#print axioms inner_length_scalar
end
end DotJac20261227.DayInnerStrong1912
