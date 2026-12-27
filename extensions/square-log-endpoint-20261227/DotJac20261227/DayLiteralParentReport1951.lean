import DotJac20261227.DayThinSchemeDetection231
import DotJac20261227.DayActualSlopeRarity1955

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayLiteralParentReport1951
open DotJac20261227.DayThinActualFamily231 DotJac20261227.DayThinPassing231
open DotJac20261227.DayThinSchemeDetection231 DotJac20261227.DayActualSchemeMeasure231
open DotJac20261227.DayThinReportBridge231 DotJac20261227.DayThinLayer231
open DotJac20261227.DayThinIntegrated231
open DotJac20261227.DayEarlyBadPrefix230 (μ)
open DotJac20261227.Eq1946ActualSchemeDetection DotJac20261227.Eq1946ActualSchemeReport
open DotJac20261227.Eq1946ActualSchemeFinite
open DotJac20261227.Eq1946SmallLiteralSource DotJac20261227.Eq1939SourceVariance
open DotJac20261227.DayActualSlopeRarity1955
open OAI.Erdos970.ErdosVarianceSmallModel
noncomputable section
open Classical

def literalResidues (p q k:ℕ) (b:ℤ) (a:ℕ→ℤ) (t:ℕ):ℕ :=
  (literalLabel p q k b a t).val

def parentReports (w δ R lam:ℝ) (J:ℕ) (e₀:Bool)
    (p q k:ℕ) (b:ℤ) (a:ℕ→ℤ) (L:LayerSample w):Prop:=
    ∃ (hL:∀i,L i⊆testP w δ) (hf:∀t:Coord L,(-1:ℤ)≤⌊log (x w (value L t))⌋ ∧
      ⌊log (x w (value L t))⌋≤(⌈log w⌉₊:ℤ)),
        k∈actualReportSlopes w δ R lam J e₀ L hL hf p q b a

theorem parentReports_iff (w δ R lam:ℝ) (J:ℕ) (e₀:Bool)
    (p q k:ℕ) (b:ℤ) (a:ℕ→ℤ) (L:LayerSample w)
    (hL:∀i,L i⊆testP w δ) (hf:∀t:Coord L,(-1:ℤ)≤⌊log (x w (value L t))⌋ ∧
      ⌊log (x w (value L t))⌋≤(⌈log w⌉₊:ℤ)):
    parentReports w δ R lam J e₀ p q k b a L ↔ k∈actualReportSlopes w δ R lam J e₀ L hL hf p q b a:=by
  constructor
  · rintro ⟨hl,hf',hh⟩
    exact hh
  · exact fun hh=>⟨hL,hf,hh⟩

/-- Exact report probability for the literal parent slope (1950), in the
identical finite scheme population of the true 1955 rarity theorem. -/
theorem actual_parent_detection {δ lam:ℝ} (hδ:0<δ) (hδ':δ<1)
    (hSlack:μ*lam<δ-δ^2/2):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R:ℝ) (e₀:Bool),0<J →
      (4/5:ℝ)*w^δ≤R → R≤2*w^δ*(log w)^2 →
      (if e₀ then 2*DotJac20261227.DayThinActualRetention230.cutoffBeta w δ≤R else DotJac20261227.DayThinActualRetention230.cutoffBeta w δ≤R) →
      ∀ (p q k:ℕ) (b:ℤ) (a:ℕ→ℤ),k<p →
      let A:=literalResidues p q k b a
      let M:=mass J (smallPrimes w)
      zList J w δ R M e₀ (fun t=>(A t:ℤ)) []/M < -1/((w^δ)^2*(log w)^12) →
      1/w^60 ≤ ∑L∈(schemes w δ).filter (fun L=>qualifies w δ L ∧
        parentReports w δ R lam J e₀ p q k b a L),schemeProb w δ L:=by
  filter_upwards [qualified_detection_schemes hδ hδ' hSlack,
    DotJac20261227.DayThinRates230.actual_sampling_rates hδ hδ',eventually_gt_atTop (1:ℝ)] with w hdet hrate hw
  intro J R e₀ hJ hRlo hRhi hroot p q k b a hk
  dsimp only
  intro hneg
  let A:=literalResidues p q k b a
  let M:=mass J (smallPrimes w)
  have hM:0<M:=actual_mass_pos J w hJ
  have ha:∀t∈testP w δ,A t<t:=by
    intro t ht
    have hprime:t.Prime:=(hrate t ht).1
    let : NeZero t:=⟨hprime.ne_zero⟩
    unfold A literalResidues
    exact ZMod.val_lt _
  have hh:=hdet J R M e₀ A hRlo hRhi hroot hM ha hneg
  apply hh.trans
  apply sum_le_sum_of_subset_of_nonneg _
    (fun L hL _=>schemeProb_nonneg (fun t ht=>(hrate t ht).2.2.2.2.2.1.le) L (mem_filter.mp hL).1)
  intro L hL
  obtain ⟨hmem,hqual,hfail⟩:=mem_filter.mp hL
  have hf (t:Coord L):(-1:ℤ)≤⌊log (x w (value L t))⌋ ∧ ⌊log (x w (value L t))⌋≤(⌈log w⌉₊:ℤ):=
    floor_logx_bounds hw hδ'.le (value L t) (hrate _ (support_test L w δ hqual.1 t)).2.1 (hrate _ (support_test L w δ hqual.1 t)).2.2.1
  let ω:=literalDecoder (smallPrimes w) (fun t ht=>(small_primes_actual w t ht).1) (value L) (support_prime L w δ hqual.1) p q k b a
  have hA:∀t∈smallPrimes w,A t=specified (smallPrimes w) ω.1 t:=by
    intro t ht
    unfold specified
    rw [dite_eq_left ht]
    rfl
  have hfail':allTestFails w δ R lam J e₀ L hf ω:=by
    by_contra hno
    exact hfail ((passed_iff_no_report J w δ R lam e₀ L hqual hf A ω hA (fun _=>rfl)).mpr hno)
  exact mem_filter.mpr ⟨hmem,hqual,hqual.1,hf,mem_filter.mpr ⟨mem_range.mpr hk,hfail'⟩⟩

#print axioms parentReports_iff
#print axioms actual_parent_detection
end
end DotJac20261227.DayLiteralParentReport1951