import DotJac20261227.Eq1946ActualSchemeRecordProjection
import DotJac20261227.CloudActualRecordSuppression177

/-! The two actual record exceptions on all large segments. The first
candidate ambiguity is paid only once, and the other coordinates are
handled by exact weighted projection. -/
namespace DotJac20261227.Eq1946ActualSchemeRecordRate
open Finset Real Filter
open scoped BigOperators Classical Topology
open DotJac20261227.CloudRecordProbability177 DotJac20261227.CloudWrongRecord177
open DotJac20261227.CloudActualRecordSuppression177
open DotJac20261227.MorningStopTrace177 DotJac20261227.MorningStopCertifiedPath177
open DotJac20261227.DayStopPolicy177 DotJac20261227.MorningEqualLogBins170
open DotJac20261227.MorningStopScales177
noncomputable section
set_option maxHeartbeats 4000000

def noRecord {n:ℕ} (B:Fin n→Finset ℕ) (A:ℕ→ℤ) (T:Finset Fraction) (rec:Fin n→Option Fraction) :=
  (Fintype.piFinset B).filter (fun f=>∃g∈T,∀j,rec j≠some g ∧ agrees A g (f j))

def wrongRecord {n:ℕ} (B:Fin n→Finset ℕ) (A:ℕ→ℤ) (T:Finset Fraction) (rec:Fin n→Option Fraction) :=
  (Fintype.piFinset B).filter (fun f=>∃j,∃g,rec j=some g ∧ ∃h∈T,h≠g ∧ agrees A h (f j) ∧ agrees A g (f j))

def exceptions {n:ℕ} (B:Fin n→Finset ℕ) (A:ℕ→ℤ) (T:Finset Fraction) (rec:Fin n→Option Fraction) :=
  noRecord B A T rec ∪ wrongRecord B A T rec

theorem noRecord_first_split {n:ℕ} (B:Fin (n+1)→Finset ℕ) (A:ℕ→ℤ) (T:Finset Fraction)
    (rec:Fin (n+1)→Option Fraction) :
    ∑f∈noRecord B A T rec,tupleWeight f≤
      ∑p∈B 0,(1/(p:ℝ))*(∑q∈noRecordTail (fun j=>B j.succ) A T (fun j=>rec j.succ) p,tupleWeight q) := by
  let C (p:ℕ):=noRecordTail (fun j=>B j.succ) A T (fun j=>rec j.succ) p
  let U:=(B 0).biUnion (fun p=>(C p).image (fun q:Fin n→ℕ=>(Fin.cons p q:Fin (n+1)→ℕ)))
  have hs:noRecord B A T rec⊆U:=by
    intro f hf
    obtain ⟨hfB,g,hg,hall⟩:=mem_filter.mp hf
    let p:=f 0
    let q:Fin n→ℕ:=fun j=>f j.succ
    have hp:p∈B 0:=Fintype.mem_piFinset.mp hfB 0
    have hq:q∈C p:=mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j=>Fintype.mem_piFinset.mp hfB j.succ),
      g,hg,(hall 0).2,fun j=>hall j.succ⟩
    exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨q,hq,by funext j; refine Fin.cases ?_ (fun i=>?_) j <;> simp [p,q]⟩⟩
  calc
    _≤∑f∈U,tupleWeight f:=sum_le_sum_of_subset_of_nonneg hs (fun f _ _=>tupleWeight_nonneg f)
    _≤∑p∈B 0,∑f∈(C p).image (fun q:Fin n→ℕ=>(Fin.cons p q:Fin (n+1)→ℕ)),tupleWeight f:=
      DotJac20261227.Eq1946ActualSchemeBoxTransport.sum_biUnion_nonneg _ _ _ tupleWeight_nonneg
    _≤∑p∈B 0,∑q∈C p,tupleWeight (Fin.cons p q:Fin (n+1)→ℕ):=
      sum_le_sum (fun p _=>sum_image_le_of_nonneg (fun f _=>tupleWeight_nonneg f))
    _=_:=by
      apply sum_congr rfl
      intro p hp
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      unfold tupleWeight
      rw [Fin.prod_univ_succ]
      simp

theorem wrongRecord_as_original {n:ℕ} (B:Fin n→Finset ℕ) (A:ℕ→ℤ) (T:Finset Fraction)
    (rec:Fin n→Option Fraction) :
    wrongRecord B A T rec=(Fintype.piFinset B).filter
      (fun f=>∃j,f j∈match rec j with | none=>∅ | some g=>wrongCell (B j) A T g) := by
  ext f
  simp only [wrongRecord,mem_filter]
  constructor
  · rintro ⟨hB,j,g,hrec,h,hh,hne,h1,h2⟩
    refine ⟨hB,j,?_⟩
    rw [hrec]
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hB j,h,hh,hne,h1,h2⟩
  · rintro ⟨hB,j,hj⟩
    cases hr:rec j with
    | none=>simp [hr] at hj
    | some g=>
      rw [hr] at hj
      obtain ⟨_,h,hh,hne,h1,h2⟩:=mem_filter.mp hj
      exact ⟨hB,j,g,hr,h,hh,hne,h1,h2⟩

theorem actual_record_exceptions {δ α:ℝ} (hδ':δ<1) (hα:0<α) :
    ∀ᶠ w:ℝ in atTop,∀(Y:ℕ) (A:ℕ→ℤ) (T:Finset Fraction) (n:ℕ) (idxs:Fin (n+1)→ℕ),
      (Y:ℝ)≤exp (3*w) → (T.card:ℝ)≤w^67 → (∀f∈T,admissible w (cs w δ) Y f) →
      (∀j,idxs j<count w δ ∧ w^α≤labelAt w δ (idxs j)) →
      let B:=fun j=>binPopulation w δ (idxs j)
      let records:=fun j=>buildRecords (binPopulation w δ) A (sourceAllowed w δ α Y) (idxs j)
      ∑f∈exceptions B A T records,tupleWeight f≤
        (1/w^150+(941/1000:ℝ)^n+(n+1:ℝ)*(T.card:ℝ)*(1/w^300))*(∏j,pmass (B j)) := by
  filter_upwards [actual_noRecord_box (δ:=δ) hδ' hα,actual_wrongRecord_box (δ:=δ) hδ' hα] with w hn hw
  intro Y A T n idxs hY hT hAllowed hi
  dsimp only
  let B:=fun j=>binPopulation w δ (idxs j)
  let records:=fun j=>buildRecords (binPopulation w δ) A (sourceAllowed w δ α Y) (idxs j)
  have hN:=hn Y A T n (idxs 0) (fun j=>idxs j.succ) hY hT hAllowed (hi 0).1 (hi 0).2 (fun j=>hi j.succ)
  have hW:=hw Y A T (n+1) idxs hY hAllowed hi
  have heq:(∏j,pmass (B j))=pmass (B 0)*(∏j:Fin n,pmass (B j.succ)):=Fin.prod_univ_succ _
  have hfirst:(∑f∈noRecord B A T records,tupleWeight f)≤(1/w^150+(941/1000:ℝ)^n)*(∏j,pmass (B j)):=by
    rw [heq,←mul_assoc]
    exact (noRecord_first_split B A T records).trans hN
  have hwrong:(∑f∈wrongRecord B A T records,tupleWeight f)≤(n+1:ℝ)*(T.card:ℝ)*(1/w^300)*(∏j,pmass (B j)):=by
    rw [wrongRecord_as_original]
    convert hW using 1; simp [B,Nat.cast_add,Nat.cast_one]
  have hInter:0≤∑f∈noRecord B A T records∩wrongRecord B A T records,tupleWeight f :=
    sum_nonneg (fun f _=>tupleWeight_nonneg f)
  have hUnion:=Finset.sum_union_inter (s₁:=noRecord B A T records) (s₂:=wrongRecord B A T records) (f:=tupleWeight)
  unfold exceptions
  rw [add_mul,add_mul]
  linarith only [hInter,hUnion,hfirst,hwrong]

end
end DotJac20261227.Eq1946ActualSchemeRecordRate
