import DotJac20261227.DayThinDetection231
import DotJac20261227.DayActualSchemeMeasure231
import DotJac20261227.DayThinReportBridge231
import DotJac20261227.Eq1946ActualSchemeResidueMap

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayThinSchemeDetection231
open OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinPassing231
open DotJac20261227.DayThinDetection231 DotJac20261227.DayActualSchemeMeasure231
open DotJac20261227.DayThinReportBridge231 DotJac20261227.DayThinLayer231
open DotJac20261227.DayThinIntegrated231
open DotJac20261227.DayEarlyBadPrefix230 (μ)
open DotJac20261227.Eq1946ActualSchemeDetection DotJac20261227.Eq1946ActualSchemeReport
open DotJac20261227.Eq1946ActualSchemeResidueMap DotJac20261227.Eq1946ActualSchemeFinite
open DotJac20261227.Eq1946SmallLiteralSource DotJac20261227.Eq1939SourceVariance
open DotJac20261227.Eq1946EffectiveSource
noncomputable section
open Classical

/-- The actual Lemma231 probability in exactly the same finite scheme
population used in Lemma232 and Lemma233. No abstract scheme measure
or new detection premise is introduced. -/
theorem qualified_detection_schemes {δ lam:ℝ} (hδ:0 < δ) (hδ':δ < 1)
    (hSlack:μ*lam < δ-δ^2/2):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R M:ℝ) (e₀:Bool) (a:ℕ → ℕ),
      (4/5:ℝ)*w^δ  ≤  R  →  R  ≤  2*w^δ*(log w)^2  → 
      (if e₀ then 2*DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R else DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R) → 
      0 < M  →  (∀p∈testP w δ,a p < p)  → 
      zList J w δ R M e₀ (fun p=>(a p:ℤ)) []/M < -1/((w^δ)^2*(log w)^12)  → 
      1/w^60  ≤  ∑L∈(schemes w δ).filter (fun L=>qualifies w δ L ∧
        ¬passed J w δ R lam M e₀ a L (height w)),schemeProb w δ L := by
  filter_upwards [qualified_detection hδ hδ' hSlack] with w h
  intro J R M e₀ a hRlo hRhi hroot hM ha hneg
  have he:=scheme_event_mass w δ (fun L=>qualifies w δ L ∧ ¬passed J w δ R lam M e₀ a L (height w))
  apply (h J R M e₀ a hRlo hRhi hroot hM ha hneg).trans_eq
  convert he.symm using 1 <;> congr 1 <;> ext x <;> simp

lemma actual_mass_pos (J:ℕ) (w:ℝ) (hJ:0 < J):0 < mass J (smallPrimes w) := by
  unfold mass
  apply mul_pos (by exact_mod_cast hJ)
  apply prod_pos
  intro p hp
  have hprime: p.Prime:=(small_primes_actual w p hp).1
  have hp':(1:ℝ) < p:=by exact_mod_cast hprime.one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')

/-- Literal effective-rational alignment produces an actual report
probability on the certified scheme measure, from a true violated
common-interval signed discrepancy. This is the hdet input in
actual_detected_label, now computed rather than assumed. -/
theorem effective_detection_report {δ lam:ℝ} (hδ:0 < δ) (hδ':δ < 1)
    (hSlack:μ*lam < δ-δ^2/2) (hlam:lam  ≤  3/2):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R:ℝ) (e₀:Bool),0 < J  → 
      (4/5:ℝ)*w^δ  ≤  R  →  R  ≤  2*w^δ*(log w)^2  → 
      R-lam*log w-1  ≤  log J/log w  → 
      (if e₀ then 2*DotJac20261227.DayCanonicalActualRetention230.cutoffBeta w δ  ≤  R else DotJac20261227.DayCanonicalActualRetention230.cutoffBeta w δ  ≤  R) → 
      ∀(X η:ℝ) (a:ℕ → ℕ) (r:ℚ) (qf:ℕ) (hP:∀p∈primeBin X η,p.Prime)
        (p:goodPrimes (primeBin X η) (H a r qf)),
      let A:=effectiveResidues a r qf (primeBin X η) hP p
      let M:=mass J (smallPrimes w)
      zList J w δ R M e₀ (fun t=>(A t:ℤ)) []/M < -1/((w^δ)^2*(log w)^12)  → 
      1/w^60  ≤  ∑L∈(schemes w δ).filter (fun L=>qualifies w δ L ∧
        reports w δ R lam J e₀ X η a r qf hP p.val L),schemeProb w δ L := by
  filter_upwards [qualified_detection_schemes hδ hδ' hSlack,all_test_report_iff_bad hδ hδ' hlam,
    DotJac20261227.DayThinRates230.actual_sampling_rates hδ hδ',eventually_gt_atTop (1:ℝ)] with w hdet hreport hrate hw
  intro J R e₀ hJ hRlo hRhi hJlog hroot X η a r qf hP p
  dsimp only
  intro hneg
  let A:=effectiveResidues a r qf (primeBin X η) hP p
  let M:=mass J (smallPrimes w)
  have hM:0 < M:=actual_mass_pos J w hJ
  have ha:∀t∈testP w δ,A t<t:=by
    intro t ht
    have hprime: t.Prime:=(hrate t ht).1
    let : NeZero t:=⟨hprime.ne_zero⟩
    unfold A effectiveResidues
    exact ZMod.val_lt _
  have hh:=hdet J R M e₀ A hRlo hRhi hroot hM ha hneg
  apply hh.trans
  apply sum_le_sum_of_subset_of_nonneg _
    (fun L hL _=>schemeProb_nonneg (fun t ht=>(hrate t ht).2.2.2.2.2.1.le) L (mem_filter.mp hL).1)
  intro L hL
  obtain ⟨hmem,hqual,hfail⟩:=mem_filter.mp hL
  have hf (t : Coord L) : (-1:ℤ)  ≤  ⌊log (x w (value L t))⌋ ∧ ⌊log (x w (value L t))⌋  ≤  (⌈log w⌉₊:ℤ) :=
    floor_logx_bounds hw hδ'.le (value L t) (hrate _ (support_test L w δ hqual.1 t)).2.1 (hrate _ (support_test L w δ hqual.1 t)).2.2.1
  let ω:=literalDecoder (smallPrimes w) (fun t ht=>(small_primes_actual w t ht).1) (value L) (support_prime L w δ hqual.1)
          p.val qf (primeK (primeBin X η) (H a r qf) (C0 a r qf) hP p) (bq a qf:ℤ) (fun t=>(a t:ℤ))
  have hcoord:=decoder_coordinate_eq (smallPrimes w) (fun t ht=>(small_primes_actual w t ht).1)
    (value L) (support_prime L w δ hqual.1) a r qf (primeBin X η) hP p
  change (∀t:{t//t∈smallPrimes w},(ω.1 t).val=A t.val) ∧ (∀t,(ω.2 t).val=A (value L t)) at hcoord
  have hA:∀t∈smallPrimes w,A t=specified (smallPrimes w) ω.1 t:=by
    intro t ht
    unfold specified
    rw [dite_eq_left ht]
    exact (hcoord.1 ⟨t,ht⟩).symm
  have hfail':allTestFails w δ R lam J e₀ L hf ω:=by
    by_contra hno
    exact hfail ((passed_iff_no_report J w δ R lam e₀ L hqual hf A ω hA (fun t=>(hcoord.2 t).symm)).mpr hno)
  have hscheme:ω∈Eq1946ActualSchemeRarity.schemeBad w δ R lam J e₀ L hf:=
    (hreport R J e₀ hJ hJlog hroot L hqual hf ω).mp hfail'
  exact mem_filter.mpr ⟨hmem,hqual,(reports_iff w δ R lam J e₀ X η a r qf hP p.val L hqual.1 hf).mpr
    ((literal_good_report_iff w δ R lam J e₀ L hqual.1 hf X η a r qf hP p).mpr hscheme)⟩

#print axioms qualified_detection_schemes
#print axioms actual_mass_pos
#print axioms effective_detection_report
end
end DotJac20261227.DayThinSchemeDetection231
