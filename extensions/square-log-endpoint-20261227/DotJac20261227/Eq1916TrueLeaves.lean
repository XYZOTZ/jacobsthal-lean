import DotJac20261227.Eq1916OriginalLabels
namespace DotJac20261227.Eq1916TrueLeaves
open Set Finset
open scoped BigOperators
open OAI.Erdos970 ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open Eq1908OriginalGrid Eq1908SelectedCells Eq1916OriginalLabels Eq1916LabelFlow Eq1916BinTransfer
noncomputable section
local instance : ∀p:Prop,Decidable p:=Classical.propDecidable

/-- Trace of actual prime choices and stored node fields at any node with budget ≤ K. Legacy name Leaf retained for compatibility. No first-arrival condition: later descendants with budget ≤ K are included. -/
structure Leaf {w D:ℝ} {n:ℕ} (f:Fin n → ℕ) (u:Word w D n)
    (R Γ K lo hi:ℝ) (start:Bool) (r:ℕ → ℝ) (e:ℕ → Bool) : Prop where
  atom : ∀j,f j ∈ actualBin w (repr u j) (upper w D (u j))
  descending : StrictAnti f
  distinct : Function.Injective u
  initial : r 0=R
  side_initial : e 0=start
  step : ∀ j:Fin n,r (j.val+1)=r j.val-(repr u j-Γ)
  side_step : ∀ j:Fin n,e (j.val+1) = !(e j.val)
  kept : ∀j:Fin n,e j.val=false → 3*repr u j-Γ/2 ≤ r j.val
  last : r n ≤ K
  missed : ∀j:Fin n,¬(e (j.val+1)=true ∧ lo ≤ repr u j ∧ repr u j ≤ hi ∧
    206/100 ≤ r (j.val+1)/repr u j ∧ r (j.val+1)/repr u j ≤ 216/100)

lemma before_succ {n j:ℕ} (hj:j<n) :
    before n (j+1)=insert (⟨j,hj⟩:Fin n) (before n j) := by
  classical
  apply Finset.ext
  intro i
  simp only [before,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · intro hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|h
    · exact Or.inr h
    · exact Or.inl (Fin.ext h)
  · rintro (rfl|h)
    · exact Nat.lt_succ_self _
    · omega
lemma budget_step {w D R Γ:ℝ} {n:ℕ} (u:Word w D n) (j:Fin n) :
    discrete u R Γ (j.val+1)=discrete u R Γ j.val-(repr u j-Γ) := by
  classical
  have h:j ∉ before n j.val:=by simp [before]
  simp only [discrete,labelRadius,before_succ j.isLt,sum_insert h]
  ring

theorem trace_fields {w D R Γ K lo hi:ℝ} {n:ℕ} {f:Fin n → ℕ} {u:Word w D n}
    {s:Bool} {r:ℕ → ℝ} {e:ℕ → Bool} (h:Leaf f u R Γ K lo hi s r e) :
    ∀j ≤ n,r j=discrete u R Γ j ∧ e j=parityAt s j := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨by simpa [discrete,labelRadius,before] using h.initial,by simpa [parityAt] using h.side_initial⟩
  | succ j ih =>
    intro hj
    let i:Fin n:=⟨j,hj⟩
    obtain ⟨hR,hE⟩:=ih (Nat.le_of_succ_le hj)
    refine ⟨?_,?_⟩
    · exact (h.step i).trans ((congrArg (fun a=>a-(repr u i-Γ)) hR).trans (budget_step u i).symm)
    · rw [show e (j+1) = !(e j) from h.side_step i,hE]
      cases s <;> by_cases hp:Even j <;> simp [parityAt,Nat.even_add_one,hp]

/-- The ordering of *actual* distinct prime cells is deduced from the
strictly ordered primes, not assumed as a post-hoc property of words. -/
theorem trace_label_order {w D R Γ K lo hi:ℝ} (hw:1<w) (hg:w^(-20:ℝ) ≤ w-D*Real.log w)
    {n:ℕ} {f:Fin n → ℕ} {u:Word w D n} {s:Bool} {r:ℕ → ℝ} {e:ℕ → Bool}
    (h:Leaf f u R Γ K lo hi s r e) : StrictAnti u := by
  intro i j hij
  by_contra! hle
  have hs:=separated hw hg (lt_of_le_of_ne hle (h.distinct.ne hij.ne))
  have h1:repr u i<primeExponent w (f i) ∧ primeExponent w (f i) ≤ upper w D (u i):=(mem_filter.mp (h.atom i)).2
  have h2:repr u j<primeExponent w (f j) ∧ primeExponent w (f j) ≤ upper w D (u j):=(mem_filter.mp (h.atom j)).2
  have hp:0<(f j:ℝ):=by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp (h.atom j)).1).2.pos
  have hF:primeExponent w (f j)<primeExponent w (f i):=div_lt_div_of_pos_right
    (Real.log_lt_log hp (by exact_mod_cast h.descending hij)) (Real.log_pos hw)
  change upper w D (u i) ≤ repr u j at hs
  linarith

theorem trace_product_mem {w D R Γ K lo hi:ℝ} (hw:1<w) (hg:w^(-20:ℝ) ≤ w-D*Real.log w)
    {n:ℕ} {f:Fin n → ℕ} {u:Word w D n} {s:Bool} {r:ℕ → ℝ} {e:ℕ → Bool}
    (h:Leaf f u R Γ K lo hi s r e) :
    (∏j,f j) ∈ actualProducts w D R Γ K lo hi s n := by
  classical
  have fld:=trace_fields h
  have hu:u ∈ missedLabels w D R Γ K lo hi s n:=by
    apply mem_filter.mpr
    refine ⟨mem_univ _,trace_label_order hw hg h,?_,?_,?_⟩
    · intro j he
      rw [←(fld j.val j.isLt.le).1]
      exact h.kept j ((fld j.val j.isLt.le).2.trans he)
    · rw [←(fld n le_rfl).1]; exact h.last
    · intro j hh
      exact h.missed j (by simpa only [(fld (j.val+1) j.isLt).1,(fld (j.val+1) j.isLt).2] using hh)
  exact mem_image.mpr ⟨f,mem_biUnion.mpr ⟨u,hu,Fintype.mem_piFinset.mpr h.atom⟩,rfl⟩

/-- No equality-of-selectors claim: every witnessed genuine terminal trace is
included, and the 1/d sum over any such true leaf family is dominated by
the static overcount. -/
theorem true_leaf_sum_le {w D R Γ K lo hi:ℝ} (hw:1<w) (hg:w^(-20:ℝ) ≤ w-D*Real.log w)
    (s:Bool) (n:ℕ) (L:Finset ℕ)
    (hL:∀d ∈ L,∃f:Fin n → ℕ,∃u:Word w D n,∃r:ℕ → ℝ,∃e:ℕ → Bool,
      Leaf f u R Γ K lo hi s r e ∧ d=∏j,f j) :
    (∑d ∈ L,1/(d:ℝ)) ≤ ∑d ∈ actualProducts w D R Γ K lo hi s n,1/(d:ℝ) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨f,u,r,e,h,rfl⟩:=hL d hd
    exact trace_product_mem hw hg h
  · intro d _ _; positivity

end
end DotJac20261227.Eq1916TrueLeaves





