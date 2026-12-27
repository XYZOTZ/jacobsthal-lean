import DotJac20261227.DayRichLineFull1953
import DotJac20261227.DayActualCRTGroup1953
import DotJac20261227.Eq1952ActualTable

/-! Exact bridge from the manuscript's actual rational list to the
actual integer-pair (1952) table. No artificial candidate enumeration,
density approximation or fixed scale. -/
namespace DotJac20261227.DayActualRationalTable1952
open Finset OAI.Erdos970
open ErdosInverseAlignment
open DotJac20261227.MorningStopTrace177
open scoped BigOperators Classical
noncomputable section

def ratPair (r : ℚ) : Fraction := (r.num,r.den)

theorem ratPair_injective : Function.Injective ratPair := by
  intro r s h
  have hn : r.num=s.num := congrArg Prod.fst h
  have hd : r.den=s.den := congrArg Prod.snd h
  rw [←Rat.num_div_den r,←Rat.num_div_den s,hn,hd]

theorem ratPair_reduced (r : ℚ) : Eq1952RationalTable.reduced (ratPair r) :=
  ⟨r.pos,r.reduced⟩

/-- The alignment equality is literal for arbitrary integer residues,
not just natural residues cast to integers. -/
theorem aligns_agrees (A : ℕ→ℤ) (r : ℚ) (p : ℕ) :
    aligns A r p ↔ agrees A (ratPair r) p := by
  rw [aligns_iff_modEq]
  unfold agrees ratPair
  exact ⟨fun h=>Int.modEq_iff_dvd.mp h.symm,fun h=>(Int.modEq_iff_dvd.mpr h).symm⟩

theorem support_eq (P : Finset ℕ) (A : ℕ→ℤ) (r : ℚ) :
    Eq1952RationalTable.support P A (ratPair r)=P.filter (aligns A r) := by
  ext p
  unfold Eq1952RationalTable.support
  rw [mem_filter,mem_filter,aligns_agrees]

theorem threshold_eq (w : ℝ) : DayRichLineFull1953.threshold w=Eq1952ActualTable.density w := rfl

theorem groupScale_eq (w : ℝ) : DayActualCRTGroup1953.groupScale w=Eq1952ActualTable.Z w := rfl

/-- Every actual reduced rational in the original source list maps into
the exact density/numerator/denominator filtered (1952) table. -/
theorem actual_rational_mem (P : Finset ℕ) (A : ℕ→ℤ) (w a S : ℝ)
    (hw : 1 < w) (hS : 0 ≤ S) (r : ℚ)
    (hr : r∈sourceRationalList P A S (w^a) (DayActualCRTGroup1953.groupScale w)
      (DayRichLineFull1953.threshold w)) :
    ratPair r∈Eq1952ActualTable.sourceTable w a S P A := by
  have hR : 0 ≤ w^a := (Real.rpow_pos_of_pos (zero_lt_one.trans hw) _).le
  obtain ⟨hnum,hden,hdens⟩ := (mem_sourceRationalList P A hS hR r).mp hr
  rw [groupScale_eq] at hnum hden
  rw [threshold_eq] at hdens
  unfold Eq1952ActualTable.sourceTable
  apply (Eq1952RationalTable.mem_originalTable _ _ _ _ _ _).mpr
  refine ⟨ratPair_reduced r,?_,hden,?_⟩
  · change |(r.num:ℝ)| ≤ S*(w^a)*(Eq1952ActualTable.Z w)^10
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hnum
  · rw [support_eq]
    exact hdens

/-- The actual rational list's cardinality is bounded by the already
proved actual original integer-pair table. -/
theorem actual_rational_list_card (P : Finset ℕ) (A : ℕ→ℤ) (w a S : ℝ)
    (hw : 1 < w) (hS : 0 ≤ S) :
    (sourceRationalList P A S (w^a) (DayActualCRTGroup1953.groupScale w)
      (DayRichLineFull1953.threshold w)).card ≤ (Eq1952ActualTable.sourceTable w a S P A).card := by
  let L:=sourceRationalList P A S (w^a) (DayActualCRTGroup1953.groupScale w)
    (DayRichLineFull1953.threshold w)
  have hsub : L.image ratPair⊆Eq1952ActualTable.sourceTable w a S P A := by
    intro f hf
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hf
    exact actual_rational_mem P A w a S hw hS r hr
  change L.card≤_
  rw [←card_image_of_injective L ratPair_injective]
  exact card_le_card hsub

end
end DotJac20261227.DayActualRationalTable1952
#print axioms DotJac20261227.DayActualRationalTable1952.ratPair_injective
#print axioms DotJac20261227.DayActualRationalTable1952.ratPair_reduced
#print axioms DotJac20261227.DayActualRationalTable1952.aligns_agrees
#print axioms DotJac20261227.DayActualRationalTable1952.support_eq
#print axioms DotJac20261227.DayActualRationalTable1952.threshold_eq
#print axioms DotJac20261227.DayActualRationalTable1952.groupScale_eq
#print axioms DotJac20261227.DayActualRationalTable1952.actual_rational_mem
#print axioms DotJac20261227.DayActualRationalTable1952.actual_rational_list_card