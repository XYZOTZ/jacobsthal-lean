import DotJac20261227.DayLiteralCommon1951
import DotJac20261227.Eq1946ActualSchemeAlignedCount
import DotJac20261227.Eq1946ActualSchemeDetection

open Finset Real Filter
open scoped BigOperators Topology
namespace DotJac20261227.DayFixedFraction1958
open OAI.Erdos970 OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceSmallModel
open ErdosVarianceMoments ErdosVarianceEffective ErdosHypotheticalTag ErdosInverseHits ErdosInverseCells ErdosInverseAlignment
open DotJac20261227.DayLiteralCommon1951 DotJac20261227.DayLiteralParentReport1951
open DotJac20261227.DayThinSchemeDetection231 DotJac20261227.DayActualSchemeMeasure231
open DotJac20261227.Eq1946ActualSchemeDetection DotJac20261227.Eq1946EffectiveSource
open DotJac20261227.Eq1946ActualSchemeResidueMap DotJac20261227.Eq1946ActualSchemeFinite
open DotJac20261227.Eq1946SmallMovingScales DotJac20261227.Eq1939SourceVariance
open DotJac20261227.DayThinLayer231
open DotJac20261227.DayEarlyBadPrefix230 (μ)
noncomputable section
open Classical

lemma actual_effective_slope (a:ℕ→ℕ) (r:ℚ) (q:ℕ) (hq:Squarefree q)
    (P:Finset ℕ) (hP:∀p∈P,p.Prime) (p:goodPrimes P (H a r q))
    (hc:q.Coprime p.val) (halign:aligns (fun t=>(a t:ℤ)) r p.val):
    primeK P (H a r q) (C0 a r q) hP p = parentK p.val q a:=by
  have hp: p.val.Prime:=hP p.val (mem_filter.mp p.property).1
  let :NeZero p.val:=⟨hp.ne_zero⟩
  let :Fact p.val.Prime:=⟨hp⟩
  have hD:=ErdosAlignedProgression.aligned_den_coprime_prime a r p.val hp halign
  have hD0:(r.den:ZMod p.val)≠0:=by
    intro he
    exact (hp.coprime_iff_not_dvd.mp hD.symm) ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have hA:=hypothetical_aligns a r p.val hp hD
  have hcast:(hypotheticalClass a r p.val p.val:ZMod p.val)=(a p.val:ZMod p.val):=by
    unfold aligns at hA halign
    push_cast at hA halign
    exact mul_left_cancel₀ hD0 (hA.trans halign.symm)
  rw [parentK_eq a hp hc]
  change intervalK p.val (H a r q) (mem_filter.mp p.property).2 (C0 a r q)=_
  rw [effective_k_eq_parentSlope a r q hq p.val hp hc (mem_filter.mp p.property).2]
  unfold parentSlope
  rw [hcast]

lemma actual_effective_residues (a:ℕ→ℕ) (r:ℚ) (q:ℕ) (hq:Squarefree q)
    (P:Finset ℕ) (hP:∀p∈P,p.Prime) (p:goodPrimes P (H a r q))
    (hc:q.Coprime p.val) (halign:aligns (fun t=>(a t:ℤ)) r p.val):
    effectiveResidues a r q P hP p =
      literalResidues p.val q (parentK p.val q a) (cofactorHit q a:ℤ) (fun t=>(a t:ℤ)):=by
  funext t
  unfold effectiveResidues literalResidues
  rw [actual_effective_slope a r q hq P hP p hc halign]

/-- Fixed rational fraction and actual cofactor: all genuinely aligned
primes having a violated literal common interval are rare whenever the
effective height exceeds the manuscript's physical cutoff. The
pointwise detection probability is now derived by Lemma231. -/
theorem actual_fixed_fraction_rare {δ lam:ℝ} (hδ:0<δ) (hδ':δ<1)
    (hSlack:μ*lam<δ-δ^2/2) (hlam:lam≤3/2):
    ∃X0:ℝ,2≤X0 ∧ ∀ᶠ w:ℝ in atTop,
      ∀ (R:ℝ) (J:ℕ) (e₀:Bool),0<J → (4/5:ℝ)*w^δ≤R →
      R≤2*w^δ*(log w)^2 → R-lam*log w-1≤log J/log w →
      (if e₀ then 2*DayCanonicalActualRetention230.cutoffBeta w δ≤R else DayCanonicalActualRetention230.cutoffBeta w δ≤R) →
      ∀ (X η Qplus:ℝ) (a:ℕ→ℕ) (r:ℚ) (q:ℕ) (_hP:∀p∈primeBin X η,p.Prime),
       X0≤X → xi (log w)/3≤η → η≤1 → Squarefree q →
       (∀t∈q.primeFactors,w^(w^δ)<(t:ℝ)) → Qplus≤2*(q:ℝ) →
       ((r.den*qE a r q:ℕ):ℝ)≤X*(Z (log w))^10 →
       |(r.num:ℝ)|≤Qplus*X*(Z (log w))^10 →
       w/(10^5*(log w)^2)≤log X →
       w^δ*(log w)^5≤log (totalScale X (H a r q:ℝ) (C0 a r q:ℝ)) →
       ∀B:Finset ℕ,B⊆primeBin X η →
       (∀p∈B,q.Coprime p ∧ aligns (fun t=>(a t:ℤ)) r p ∧
         let A:=literalResidues p q (parentK p q a) (cofactorHit q a:ℤ) (fun t=>(a t:ℤ))
         let M:=mass J (smallPrimes w)
         zList J w δ R M e₀ (fun t=>(A t:ℤ)) []/M < -1/((w^δ)^2*(log w)^12)) →
       (B.card:ℝ)/((primeBin X η).card:ℝ)≤1/w^90 ∧
       ∑p∈B,1/(p:ℝ)≤2/w^90*(∑p∈primeBin X η,1/(p:ℝ)):=by
  obtain ⟨X0,hX0,hrare⟩:=actual_detected_label hδ hδ' hlam
  refine ⟨X0,hX0,?_⟩
  filter_upwards [hrare,effective_detection_report hδ hδ' hSlack hlam,
    DayThinRates230.actual_sampling_rates hδ hδ'] with w hrare hdet hrate
  intro R J e₀ hJ hRlo hRhi hJlog hroot X η Qplus a r q hP hX hη hη1 hq hOuter hQplus hDen hNum hXlog hTall B hsub hbad
  apply hrare R J e₀ hJ hRlo hJlog hroot X η Qplus a r q hP hX hη hη1 hq hOuter hQplus hDen hNum hXlog hTall B (schemes w δ) (schemeProb w δ) hsub
    (schemeProb_nonneg (fun t ht=>(hrate t ht).2.2.2.2.2.1.le)) (schemeProb_normalized w δ)
  intro p hp
  obtain ⟨hc,halign,hdev⟩:=hbad p hp
  let P:=primeBin X η
  have hpp:=hP p (hsub hp)
  have hHp: (H a r q).Coprime p:=aligned_isolated_coprime_effective a r q hq p hpp hc halign
  let pg:goodPrimes P (H a r q):=⟨p,mem_filter.mpr ⟨hsub hp,hHp⟩⟩
  have heq:=actual_effective_residues a r q hq P hP pg hc halign
  apply hdet J R e₀ hJ hRlo hRhi hJlog hroot X η a r q hP pg
  rw [heq]
  exact hdev

#print axioms actual_effective_slope
#print axioms actual_effective_residues
#print axioms actual_fixed_fraction_rare
end
end DotJac20261227.DayFixedFraction1958