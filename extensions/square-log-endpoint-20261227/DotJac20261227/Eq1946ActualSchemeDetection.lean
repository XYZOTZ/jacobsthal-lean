import DotJac20261227.Eq1946ActualSchemeRarity
import DotJac20261227.Eq1946SourceLabelMassDetection

/-! Genuine selected-scheme version of the common selection step at the
end of §176.3. The only outstanding detection premise is exactly the
pointwise probability of Lemma231 for its actual test report. All
Lemma232 rarity, actual test/mass/geometry, and finite aggregation are
proved from the original moving source. -/
namespace DotJac20261227.Eq1946ActualSchemeDetection
open Finset Filter
open OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1946ActualSchemeFinite DotJac20261227.Eq1946ActualSchemeRarity
open DotJac20261227.Eq1946EffectiveSource DotJac20261227.Eq1946SmallMovingScales
open DotJac20261227.Eq1946SourceLabelMassDetection DotJac20261227.Eq1946SmallPrimeBad
open DotJac20261227.DayCanonicalActualRetention230 (cutoffBeta)
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 9000000

/-- Literal source qualification of a sampled scheme, no abstract
column assumption and no restriction on the samples outside support. -/
def qualifies (w δ : ℝ) (L : Fin (height w) → Finset ℕ) : Prop :=
  (∀i,L i⊆testP w δ) ∧
    ∀ (i : Fin (height w)) (z : ℤ),∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3

def reports (w δ R lam : ℝ) (J : ℕ) (e₀ : Bool) (X η : ℝ) (a : ℕ → ℕ) (r : ℚ) (qf : ℕ)
    (hP : ∀p∈primeBin X η,p.Prime) (p : ℕ) (L : Fin (height w) → Finset ℕ) : Prop :=
  ∃ (hL : ∀i,L i⊆testP w δ) (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
    ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)),p∈actualLabelBad w δ R lam J e₀ L hL hf X η a r qf hP

theorem reports_iff (w δ R lam : ℝ) (J : ℕ) (e₀ : Bool) (X η : ℝ) (a : ℕ → ℕ) (r : ℚ) (qf : ℕ)
    (hP : ∀p∈primeBin X η,p.Prime) (p : ℕ) (L : Fin (height w) → Finset ℕ)
    (hL : ∀i,L i⊆testP w δ) (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)) :
    reports w δ R lam J e₀ X η a r qf hP p L ↔ p∈actualLabelBad w δ R lam J e₀ L hL hf X η a r qf hP :=
  ⟨fun ⟨_,_,h⟩=>h,fun h=>⟨hL,hf,h⟩⟩

/-- Genuine §176.3 bad-prime fraction for each actual reduced-rational
label and cofactor; actual sampled schemes may have varying support.
Every p in B is only assumed to have the original Lemma231 detection
probability under the supplied true finite scheme measure. -/
theorem actual_detected_label {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) :
    ∃ X0 : ℝ, 2≤X0 ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (R : ℝ) (J : ℕ) (e₀ : Bool), 0<J  →  (4:ℝ)/5*w^δ≤R  → 
      R-lam*Real.log w-1≤Real.log J/Real.log w  → 
      (if e₀ then 2*cutoffBeta w δ≤R else cutoffBeta w δ≤R)  → 
      ∀ (X η Qplus : ℝ) (a : ℕ → ℕ) (r : ℚ) (qf : ℕ) (hP : ∀p∈primeBin X η,p.Prime),
        X0≤X  →  xi (Real.log w)/3≤η  →  η≤1  →  Squarefree qf  → 
        (∀p∈qf.primeFactors,w^(w^δ)<(p:ℝ))  →  Qplus≤2*(qf:ℝ)  → 
        ((r.den*qE a r qf:ℕ):ℝ)≤X*(Z (Real.log w))^10  → 
        |(r.num:ℝ)|≤Qplus*X*(Z (Real.log w))^10  → 
        w/(10^5*(Real.log w)^2)≤Real.log X  → 
        w^δ*(Real.log w)^5≤Real.log (totalScale X (H a r qf:ℝ) (C0 a r qf:ℝ))  → 
      ∀ (B : Finset ℕ) (Schemes : Finset (Fin (height w) → Finset ℕ)) (μ : (Fin (height w) → Finset ℕ) → ℝ),
        B⊆primeBin X η  →  (∀L∈Schemes,0≤μ L)  →  (∑L∈Schemes,μ L=1)  → 
        (∀p∈B,1/w^60≤∑L∈Schemes.filter (fun L=>qualifies w δ L ∧ reports w δ R lam J e₀ X η a r qf hP p L),μ L)  → 
        (B.card:ℝ)/((primeBin X η).card:ℝ)≤1/w^90 ∧
        ∑p∈B,1/(p:ℝ)≤2/w^90*(∑p∈primeBin X η,1/(p:ℝ)) := by
  obtain ⟨X0,hX0,hrare⟩:=actual_selected_rarity hδ hδ' hlam (1/2) (by norm_num)
  refine ⟨X0,hX0,?_⟩
  filter_upwards [hrare,DayRates230.actual_sampling_rates hδ hδ',eventually_gt_atTop (1:ℝ)] with w hrare hrate hw
  intro R J e₀ hJ hRlo hJlog hB X η Qplus a r qf hP hX hη hη1 hq hOuter hQplus hDen hNum hXlog hT B Schemes μ hsub hμ hmass hdet
  let P:=primeBin X η
  have hw0:=zero_lt_one.trans hw
  have hXp : 0<X := by linarith [hX0.trans hX]
  have hηp : 0<η := (moving_width_log (Real.log w) η (Real.log_pos hw).le hη).1
  have hbin : ∀p∈P,X<(p:ℝ)∧(p:ℝ)≤(1+η)*X := fun p hp=>((mem_primeBin hXp.le hηp.le p).mp hp).2
  have hs : ∀L∈Schemes,qualifies w δ L → (((P.filter fun p=>reports w δ R lam J e₀ X η a r qf hP p L).card:ℝ)/(P.card:ℝ))≤1/(2*w^150) := by
    intro L _ hLQ
    obtain ⟨hL,hQ⟩:=hLQ
    let hf (p : Coord L) := floor_logx_bounds hw hδ'.le (value L p)
      (hrate (value L p) (support_test L w δ hL p)).2.1 (hrate (value L p) (support_test L w δ hL p)).2.2.1
    obtain ⟨hsub',hcount,_⟩:=hrare R J e₀ hJ hRlo hJlog hB L hL hQ hf X η Qplus a r qf hP hX hη hη1 hq hOuter hQplus hDen hNum hXlog hT
    have hinc : P.filter (fun p=>reports w δ R lam J e₀ X η a r qf hP p L)⊆actualLabelBad w δ R lam J e₀ L hL hf X η a r qf hP := by
      intro p hp
      exact (reports_iff w δ R lam J e₀ X η a r qf hP p L hL hf).mp (mem_filter.mp hp).2
    have hcard : (((P.filter fun p=>reports w δ R lam J e₀ X η a r qf hP p L).card):ℝ)≤(actualLabelBad w δ R lam J e₀ L hL hf X η a r qf hP).card := by exact_mod_cast card_le_card hinc
    refine (div_le_div_of_nonneg_right hcard (by positivity)).trans ?_
    simpa only [div_div,mul_comm (2:ℝ)] using hcount
  exact ⟨detected_bad_rate P B Schemes μ (qualifies w δ) (reports w δ R lam J e₀ X η a r qf hP) w hw0 hsub hμ hmass hdet hs,
    detected_bad_harmonic P B Schemes μ (qualifies w δ) (reports w δ R lam J e₀ X η a r qf hP) w X η hw0 hXp hηp.le hη1 hsub hbin hμ hmass hdet hs⟩

end
end DotJac20261227.Eq1946ActualSchemeDetection