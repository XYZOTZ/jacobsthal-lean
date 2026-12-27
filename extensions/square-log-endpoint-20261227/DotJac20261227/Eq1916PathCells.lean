import DotJac20261227.Eq1916ActualRow

namespace DotJac20261227.Eq1916PathCells
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators
open OAI.Erdos970.NumberTheoryLean.FiniteHistoryTransport
noncomputable section

def trim {X:Type*} (n:ℕ) (h:Hist X (n+1)) : Hist X n := fun k =>
  h ⟨k.val,Finset.mem_Iic.mpr ((Finset.mem_Iic.mp k.2).trans n.le_succ)⟩

lemma trim_meas {X:Type*} [MeasurableSpace X] (n:ℕ) :
    Measurable (trim (X:=X) n) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

lemma trim_extend {X:Type*} [MeasurableSpace X] (n:ℕ) (h:Hist X n) (x:X) :
    trim n (extend n h x)=h := by
  funext k; exact extend_previous n h x k

/-- Events record all coordinates, not only the endpoint of the box. -/
def word {X:Type*} (A:ℕ → Set X) : (n:ℕ) → Set (Hist X n)
  | 0 => univ
  | n+1 => {h | trim n h ∈ word A n ∧ last (n+1) h ∈ A n}

lemma measurable_word {X:Type*} [MeasurableSpace X] {A:ℕ → Set X}
    (hA:∀i,MeasurableSet (A i)) (n:ℕ) : MeasurableSet (word A n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih => exact ((trim_meas n) ih).inter ((last_measurable _) (hA n))

lemma extend_mem_word {X:Type*} [MeasurableSpace X] (A:ℕ → Set X) (n:ℕ)
    (h:Hist X n) (x:X) :
    extend n h x ∈ word A (n+1) ↔ h ∈ word A n ∧ x ∈ A n := by
  change trim n (extend n h x) ∈ word A n ∧ last _ (extend n h x) ∈ A n ↔ _
  rw [trim_extend,extend_last]

/-- A kernel need not be Markov or independent. It is enough that on each
actual selected prefix its next row gives the prescribed mass to the next
cell, almost everywhere. This yields equality of full finite path mass,
including all n coordinates. -/
theorem word_mass {X:Type*} [MeasurableSpace X] (K:Kernel X X) [IsSFiniteKernel K]
    (root:Hist X 0) (A:ℕ → Set X) (hA:∀i,MeasurableSet (A i)) (m:ℕ → ℝ≥0∞)
    (N:ℕ) (hstep:∀j<N,∀ᵐ h ∂pathKernel K j root,
      h ∈ word A j → K (last j h) (A j) = m j) :
    pathKernel K N root (word A N)=∏ j ∈ Finset.range N,m j := by
  induction N with
  | zero => simp [pathKernel,word]
  | succ n ih =>
    let E:=word A (n+1)
    have hE:MeasurableSet E:=measurable_word hA _
    have hm : Measurable (E.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hE
    calc
      _ = ∫⁻ h,E.indicator (fun _ => (1:ℝ≥0∞)) h ∂pathKernel K (n+1) root :=
        (lintegral_indicator_one hE).symm
      _ = _ := lintegral_pathKernel_succ K n root hm
      _ = ∫⁻ h,(word A n).indicator (fun _ => m n) h ∂pathKernel K n root := by
        apply lintegral_congr_ae
        filter_upwards [hstep n n.lt_succ_self] with h hrow
        by_cases hh:h ∈ word A n
        · have hn : (fun x => E.indicator (fun _ => (1:ℝ≥0∞)) (extend n h x)) =
              (A n).indicator (fun _ => 1) := by
            funext x; by_cases hx:x ∈ A n <;> simp [E,Set.indicator,extend_mem_word,hh,hx]
          rw [hn]
          change (∫⁻ x,(A n).indicator (1:X → ℝ≥0∞) x ∂K (last n h)) = _
          rw [lintegral_indicator_one (hA n),hrow hh,indicator_of_mem hh]
        · have hn : (fun x => E.indicator (fun _ => (1:ℝ≥0∞)) (extend n h x)) =
              (fun _ => 0) := by
            funext x; simp [E,Set.indicator,extend_mem_word,hh]
          rw [hn,lintegral_zero,indicator_of_notMem hh]
      _ = m n*pathKernel K n root (word A n) := by
        rw [lintegral_indicator (measurable_word hA n)]; simp
      _ = _ := by rw [ih (fun j hj => hstep j (hj.trans n.lt_succ_self)),Finset.prod_range_succ,mul_comm]
/-- Coordinate recovery in the actual dependent history type. -/
theorem mem_word_at {X:Type*} [MeasurableSpace X] (A:ℕ → Set X) :
    ∀ (n:ℕ) (h:Hist X n), h ∈ word A n → ∀i:ℕ,∀hi:i<n,
      h ⟨i+1,Finset.mem_Iic.mpr hi⟩ ∈ A i := by
  intro n
  induction n with
  | zero => intro h _ i hi; omega
  | succ k ih =>
    intro h hh i hi
    by_cases hik:i<k
    · exact ih (trim k h) hh.1 i hik
    · have he:i=k:=by omega
      subst i
      exact hh.2

theorem disjoint_words {X:Type*} [MeasurableSpace X] (A B:ℕ → Set X)
    {n i:ℕ} (hi:i<n) (hd:Disjoint (A i) (B i)) :
    Disjoint (word A n) (word B n) := by
  apply Set.disjoint_left.mpr
  intro h hA hB
  exact Set.disjoint_left.mp hd (mem_word_at A n h hA i hi) (mem_word_at B n h hB i hi)

/-- Exact addition of disjoint full original cylinders indexed by a finite
selector; returns the actual harmonic path mass of their union. -/
theorem disjoint_word_union {X L:Type*} [MeasurableSpace X] {n:ℕ} (μ:Measure (Hist X n))
    (S:Finset L) (A:L → ℕ → Set X) (hm:∀u ∈ S,∀i,MeasurableSet (A u i))
    (hsep:∀u ∈ S,∀u' ∈ S,u ≠ u' → ∃i<n,Disjoint (A u i) (A u' i)) :
    μ (⋃u ∈ S,word (A u) n)=∑u ∈ S,μ (word (A u) n) := by
  apply measure_biUnion_finset
  · intro u hu u' hu' hne
    obtain ⟨i,hi,hd⟩:=hsep u hu u' hu' hne
    exact disjoint_words _ _ hi hd
  · exact fun u hu => measurable_word (hm u hu) n

end
end DotJac20261227.Eq1916PathCells





