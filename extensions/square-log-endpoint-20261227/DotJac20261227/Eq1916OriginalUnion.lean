import DotJac20261227.Eq1916DiscreteHarmonic
namespace DotJac20261227.Eq1916OriginalUnion
open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory BigOperators
open OAI.Erdos970.NumberTheoryLean
open FiniteHistoryTransport FinitePathMeasures FinitePathGeometry TransitionKernels
open HarmonicWeightKernel ArrivalKernelGeometry RegeneratingInverseBands
open Eq1908OriginalGrid Eq1916OriginalLabels Eq1916LabelFlow Eq1916WordRows Eq1916PathCells
open Eq1916DiscreteHarmonic
noncomputable section

def unionLabels {w D:ℝ} (R Γ K lo hi v:ℝ) (e:Bool) (n:ℕ):Set (Hist CostState n):=
  ⋃u ∈ missedLabels w D R Γ K lo hi e n,cyl v u

/-- Distinct original label words are genuinely disjoint in the same
canonical history; no overcount is lost in the PNT-to-harmonic bridge. -/
theorem union_mass {w D R K lo hi:ℝ} (hw:500 ≤ w) (hv:1 ≤ Real.log w)
    (hg:w^(-20:ℝ) ≤ w-D*Real.log w) (hD:1 ≤ D)
    {n:ℕ} (hn:n ≤ ⌈100*Real.log w⌉₊) (e:Bool)
    (v:ℝ) (root:Hist CostState 0) (hr:gapValue v (last 0 root)=R+w^(-8:ℝ))
    (hb:w/Real.log w ≤ currentExponent v (last 0 root)) (he:bit (last 0 root).1=e) :
    pathKernel harmonicKernel n root (unionLabels (w:=w) (D:=D) R (w^(-10:ℝ)) K lo hi v e n)=
      ENNReal.ofReal (∑ u ∈ missedLabels w D R (w^(-10:ℝ)) K lo hi e n,
        ∏ j, (Real.log (upper w D (u j))-Real.log (repr u j))) := by
  let L:=missedLabels w D R (w^(-10:ℝ)) K lo hi e n
  let A (u:Word w D n):=cells v (pad (repr u)) (pad (fun i=>upper w D (u i)))
  let μ:=pathKernel harmonicKernel n root
  have hw':1<w:=by linarith
  have hsep (u:Word w D n) (_hu:u ∈ L) (u':Word w D n) (_hu':u' ∈ L) (hne:u ≠ u') :
      ∃i<n,Disjoint (A u i) (A u' i) := by
    obtain ⟨i,hi⟩:=labels_separated hw' hg hne
    refine ⟨i.val,i.isLt,?_⟩
    apply Set.disjoint_left.mpr
    intro x hx hy
    change currentExponent v x ∈ Ioc (pad (repr u) i.val) (pad (fun j=>upper w D (u j)) i.val) at hx
    change currentExponent v x ∈ Ioc (pad (repr u') i.val) (pad (fun j=>upper w D (u' j)) i.val) at hy
    rw [pad_coord,pad_coord] at hx hy
    rcases hi with hi|hi <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hpos (u:Word w D n) (j:Fin n):0 ≤ Real.log (upper w D (u j))-Real.log (repr u j):=by
    have hcell:=cells_fit hw' hg (u j)
    exact sub_nonneg.mpr (Real.log_le_log (show 0 < lower w D (u j) by linarith [hcell.1]) hcell.2.1)
  change μ (⋃u ∈ L,word (A u) n)=_
  rw [disjoint_word_union μ L A (fun u _ i=>cells_meas _ _ _ _) hsep,
    ENNReal.ofReal_sum_of_nonneg (fun u _=>prod_nonneg (fun j _=>hpos u j))]
  apply Finset.sum_congr rfl
  intro u hu
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _=>hpos u j)]
  exact original_cylinder hw hv hg hD hn hu v root hr hb he

end
end DotJac20261227.Eq1916OriginalUnion




