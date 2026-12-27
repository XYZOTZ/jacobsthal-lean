import DotJac20261227.CloudBigRecordCell177
import DotJac20261227.CloudWrongRecord177

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.CloudActualRecordSuppression177
open DotJac20261227.CloudBigRecordCell177 DotJac20261227.CloudRecordCross177
open DotJac20261227.CloudRecordProbability177 DotJac20261227.CloudWrongRecord177
open DotJac20261227.DayStopPolicy177 DotJac20261227.DaySourceGrid170
open DotJac20261227.MorningEqualLogBins170 DotJac20261227.MorningStopScales177
open DotJac20261227.MorningStopCertifiedPath177 DotJac20261227.MorningStopTrace177
noncomputable section
open Classical
set_option maxHeartbeats 2000000

/-- The genuine original large-cell common-agreement exceptional
proportion is ≤w^-300, uniformly in the two admissible fractions.
The 88% uniqueness test is also satisfied. No analytic input beyond
the already verified true prime harmonic measure is retained. -/
theorem actual_large_pair {δ α:ℝ} (hδ':δ<1) (hα:0<α):
    ∀ᶠ w:ℝ in atTop,∀ (Y:ℕ) (A:ℕ→ℤ) i,(Y:ℝ)≤exp (3*w) →
      i<count w δ → w^α≤labelAt w δ i →
      ∀ f g:Fraction,admissible w (cs w δ) Y f → admissible w (cs w δ) Y g → f≠g →
      let B:=binPopulation w δ i
      ((conformBoth B A f g).card:ℝ)<(88/100:ℝ)*B.card ∧
      pmass (conformBoth B A f g)≤(1/w^300)*pmass B := by
  filter_upwards [large_record_cell (δ:=δ) hδ' hα,eventual_original_cross_height hδ',
    eventually_ge_atTop (1000:ℝ)] with w hcell hheight hw
  intro Y A i hY hi hlarge f g hf hg hne
  dsimp only
  let B:=binPopulation w δ i
  let C:=conformBoth B A f g
  obtain ⟨_hx,hp,hmass,hcard⟩:=hcell i hi hlarge
  have hw0:0<w:=by linarith
  have hcross:=both_count_le B A (fun p hp' => (hp p hp').1)
    (show reduced f from ⟨hf.1,hf.2.1⟩) (show reduced g from ⟨hg.1,hg.2.1⟩)
    hne (admissible_cross_height hf hg hw0 hY hheight)
  have hC:((C.card:ℝ)≤8*w):=hcross
  have hM:pmass C≤8*w/w^2000:=by
    calc
      _≤∑ p∈C,1/w^2000:=sum_le_sum (fun p hpc=>one_div_le_one_div_of_le
        (pow_pos hw0 _) (hp p (mem_filter.mp hpc).1).2.2.2)
      _=(C.card:ℝ)/w^2000:=by simp [div_eq_mul_inv]
      _≤_:=div_le_div_of_nonneg_right hC (pow_nonneg hw0.le _)
  have hPow:32*w^322≤w^2000:=by
    calc
      _≤w^5*w^322:=mul_le_mul_of_nonneg_right
        ((by norm_num:(32:ℝ)≤1000^5).trans (pow_le_pow_left₀ (by norm_num) hw 5)) (by positivity)
      _=w^327:=by ring
      _≤w^2000:=pow_le_pow_right₀ (by linarith : 1≤w) (by norm_num)
  have hRatio:8*w/w^2000≤(1/w^300)*(1/(4*w^21)):=by
    rw [show (1/w^300)*(1/(4*w^21))=1/(4*w^321) by field_simp [hw0.ne']]
    apply (div_le_div_iff₀ (pow_pos hw0 _) (show 0<4*w^321 by positivity)).mpr
    rw [one_mul,show (8*w)*(4*w^321)=32*w^322 by ring]
    exact hPow
  change 1/(4*w^21)≤pmass B at hmass
  exact ⟨by linarith only [hC,hcard,hw0],hM.trans (hRatio.trans (mul_le_mul_of_nonneg_left hmass (by positivity)))⟩

/-- The actual recorded fraction on a big cell, and the original table
candidate, share the same admissible size. If the candidate is not the
actual stored value, its true reciprocal mass is ≤.941 of the cell. -/
theorem actual_unstored_941 {δ α:ℝ} (hδ':δ<1) (hα:0<α) :
    ∀ᶠ w:ℝ in atTop,∀ (Y:ℕ) (A:ℕ→ℤ) i,(Y:ℝ)≤exp (3*w) →
      i<count w δ → w^α≤labelAt w δ i →
      ∀ f:Fraction,admissible w (cs w δ) Y f →
      buildRecords (binPopulation w δ) A (sourceAllowed w δ α Y) i≠some f →
      pmass (conform (binPopulation w δ i) A f)≤(941/1000:ℝ)*pmass (binPopulation w δ i) := by
  filter_upwards [large_record_cell (δ:=δ) hδ' hα,actual_large_pair (δ:=δ) hδ' hα] with w hc hp
  intro Y A i hY hi hlarge f hf hrec
  obtain ⟨hx,hpr,_,_⟩:=hc i hi hlarge
  apply narrow_weight_941 (filter_subset ..) hx
    (fun p hq=>⟨(hpr p hq).2.1,(hpr p hq).2.2.1⟩)
  apply unstored_card (binPopulation w δ) A (sourceAllowed w δ α Y) i f ⟨hlarge,hf⟩ hrec
  intro g hg hne
  exact (hp Y A i hY hi hlarge f g hf hg.2 (Ne.symm hne)).1

/-- With the actual candidate table from Lemma 233 supplied, the no-record
family on the true big-segment boxes pays w^-150 + .941^n, where n is the
number of subsequent big segments. Neither cell counts, ratio, admissible
record uniqueness nor independence remains an input. -/
theorem actual_noRecord_box {δ α:ℝ} (hδ':δ<1) (hα:0<α) :
    ∀ᶠ w:ℝ in atTop,∀ (Y:ℕ) (A:ℕ→ℤ) (T:Finset Fraction) (n:ℕ) (i₀:ℕ) (idxs:Fin n→ℕ),
      (Y:ℝ)≤exp (3*w) → (T.card:ℝ)≤w^67 →
      (∀ f∈T,admissible w (cs w δ) Y f) →
      i₀<count w δ → w^α≤labelAt w δ i₀ →
      (∀ j,idxs j<count w δ ∧ w^α≤labelAt w δ (idxs j)) →
      let B₀:=binPopulation w δ i₀
      let B:Fin n→Finset ℕ:=fun j=>binPopulation w δ (idxs j)
      let records:Fin n→Option Fraction:=fun j=>buildRecords (binPopulation w δ) A (sourceAllowed w δ α Y) (idxs j)
      (∑ p∈B₀,(1/(p:ℝ))*(∑ q∈noRecordTail B A T records p,tupleWeight q))≤
        (1/w^150+(941/1000:ℝ)^n)*pmass B₀*(∏ j,pmass (B j)) := by
  filter_upwards [actual_large_pair (δ:=δ) hδ' hα,actual_unstored_941 (δ:=δ) hδ' hα,
    eventually_ge_atTop (2:ℝ)] with w hp hm hw
  intro Y A T n i₀ idxs hY hT hAllowed hi₀ hlarge₀ hidxs
  dsimp only
  let B₀:=binPopulation w δ i₀
  let B:Fin n→Finset ℕ:=fun j=>binPopulation w δ (idxs j)
  let records:Fin n→Option Fraction:=fun j=>buildRecords (binPopulation w δ) A (sourceAllowed w δ α Y) (idxs j)
  have hw0:0<w:=by linarith
  have hA:=ambiguous_mass_bound B₀ A T (η:=1/w^300) (by positivity)
    (fun f hf g hg hne=>(hp Y A i₀ hY hi₀ hlarge₀ f g (hAllowed f hf) (hAllowed g hg) hne).2)
  have hRatio:(T.card:ℝ)^2*(1/w^300)≤1/w^150:=by
    have hs:((T.card:ℝ)^2)≤(w^67)^2:=pow_le_pow_left₀ (Nat.cast_nonneg _) hT 2
    calc
      _≤(w^67)^2*(1/w^300):=mul_le_mul_of_nonneg_right hs (by positivity)
      _≤_:=by
        rw [show (w^67)^2=w^134 by ring]
        rw [←div_eq_mul_one_div]
        apply (div_le_div_iff₀ (pow_pos hw0 _) (pow_pos hw0 _)).mpr
        rw [show w^134*w^150=w^284 by ring,one_mul]
        exact pow_le_pow_right₀ (by linarith : 1≤w) (by norm_num)
  have hBad:pmass (ambiguous B₀ A T)≤(1/w^150)*pmass B₀:=
    hA.trans (mul_le_mul_of_nonneg_right hRatio (pmass_nonneg B₀))
  exact noRecord_total_bound B₀ B A T records (by norm_num) (by positivity) hBad
    (fun f hf j hnone=>hm Y A (idxs j) hY (hidxs j).1 (hidxs j).2 f (hAllowed f hf) hnone)

/-- The original earlier-wrong-record exceptional proportion is also
bounded for the genuine large-cell populations. There is only one
actual recorded fraction per cell; it can lie outside the table. -/
theorem actual_wrongRecord_box {δ α:ℝ} (hδ':δ<1) (hα:0<α) :
    ∀ᶠ w:ℝ in atTop,∀ (Y:ℕ) (A:ℕ→ℤ) (T:Finset Fraction) (n:ℕ) (idxs:Fin n→ℕ),
      (Y:ℝ)≤exp (3*w) → (∀ f∈T,admissible w (cs w δ) Y f) →
      (∀ j,idxs j<count w δ ∧ w^α≤labelAt w δ (idxs j)) →
      let B:Fin n→Finset ℕ:=fun j=>binPopulation w δ (idxs j)
      let records:Fin n→Option Fraction:=fun j=>buildRecords (binPopulation w δ) A (sourceAllowed w δ α Y) (idxs j)
      let C:Fin n→Finset ℕ:=fun j=>match records j with | none=>∅ | some g=>wrongCell (B j) A T g
      (∑ f∈(Fintype.piFinset B).filter (fun f=>∃ j:Fin n,f j∈C j),tupleWeight (ι:=Fin n) f)≤
        (n:ℝ)*(T.card:ℝ)*(1/w^300)*(∏ i,pmass (B i)) := by
  filter_upwards [actual_large_pair (δ:=δ) hδ' hα,eventually_ge_atTop (2:ℝ)] with w hp hw
  intro Y A T n idxs hY hAllowed hidxs
  dsimp only
  let B:Fin n→Finset ℕ:=fun j=>binPopulation w δ (idxs j)
  let records:Fin n→Option Fraction:=fun j=>buildRecords (binPopulation w δ) A (sourceAllowed w δ α Y) (idxs j)
  have hw0:0<w:=by linarith
  apply earlier_wrong_record_bound B A T records (by positivity : (0:ℝ)≤1/w^300)
  intro j g hg f hf hne
  have hgAllowed:(sourceAllowed w δ α Y (idxs j) g):=(buildRecords_sound hg).1
  exact (hp Y A (idxs j) hY (hidxs j).1 (hidxs j).2 f g (hAllowed f hf) hgAllowed.2 hne).2

#print axioms actual_large_pair
#print axioms actual_unstored_941
#print axioms actual_noRecord_box
#print axioms actual_wrongRecord_box
end
end DotJac20261227.CloudActualRecordSuppression177
