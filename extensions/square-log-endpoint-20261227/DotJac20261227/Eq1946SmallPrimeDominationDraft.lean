import DotJac20261227.Eq1946SmallPrimeBridgeDraft

/-! DRAFT ONLY; NOT COMPILED. Final source-specific packaging of the
arithmetic/geometric/AP fibre bridge for actual selected-plan T0,T1.
This uses strong old pinned source, which must be audited first. -/
namespace DotJac20261227.Eq1946SmallPrimeDominationDraft
open Finset
open OAI.Erdos970.ErdosHyperbolaError
open OAI.Erdos970.ErdosVarianceSmallModel
open DotJac20261227.Eq1946SmallPrimeBridgeDraft
open DotJac20261227.Eq1946SmallClassApproxDraft
open DotJac20261227.Eq1946SmallPushMass DotJac20261227.Eq1946SmallPushforward
open DotJac20261227.Eq1946RelativeMoments DotJac20261227.Eq1939SourceVariance
open scoped BigOperators Classical
noncomputable section

def btConstant : ℝ := Classical.choose finite_residue_log_bound
def btThreshold : ℝ := Classical.choose (Classical.choose_spec finite_residue_log_bound)

theorem btSpecification : 0<btConstant ∧ 1<btThreshold ∧
    ∀ (P : Finset ℕ) (R xi H C0 : ℝ) (m : ℤ) (M : ℕ) (b : ℤ),
      1<R → 0<xi → xi≤1 → 0<H → 0<M →
      R^((19:ℝ)/20)≤primeWidth R xi H C0 →
      (M:ℝ)≤R^((17:ℝ)/20) → btThreshold≤R^((1:ℝ)/10) →
      (∀ p∈P,p.Prime ∧ R<(p:ℝ) ∧ (p:ℝ)≤(1+xi)*R) →
      ((residueFibre P H C0 m M b).card:ℝ)≤
         btConstant*primeWidth R xi H C0/((M.totient:ℝ)*Real.log R) :=
  Classical.choose_spec (Classical.choose_spec finite_residue_log_bound)

/-- If the manuscript bin includes its lower endpoint, at most one
integer prime is removed by making the old BT lower endpoint strict.
The loss is an explicit additive 1/n_p, not silently omitted. -/
theorem omitted_lower_endpoint (P : Finset ℕ) (R : ℝ) (hP : ∀p∈P,R≤(p:ℝ)) :
    (P.filter (fun p : ℕ => ¬ R < (p:ℝ))).card≤1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have hp' : p∈P ∧ ¬R<(p:ℝ) := mem_filter.mp hp
  have hq' : q∈P ∧ ¬R<(q:ℝ) := mem_filter.mp hq
  have he : (p:ℝ)=(q:ℝ) := by
    have hp0 := hP p hp'.1
    have hq0 := hP q hq'.1
    exact le_antisymm ((not_lt.mp hp'.2).trans hq0) ((not_lt.mp hq'.2).trans hp0)
  exact_mod_cast he

def atomWeightJ (H T0 T1 Jm : ℕ) : ℝ :=
  (H:ℝ)/((Jm:ℝ)*(H.totient:ℝ)*(T0:ℝ)*(T1.totient:ℝ))

/-- Actual source-specific prime domination for arbitrary qualified-plan
T0,T1 and actual primeM/K. Uses the old universal BT constant and true
prime fibres. np is the number of primes in the original bin before
discarding p|H/boundary, hence not the number of survivors/good primes.

R and xi need not correspond to fixed exponents: only finite inequalities
below are used. hX comes from width_lower_from_log, hMod from (1932),
and hNplow from the actual source prime-bin lower bound.
-/
theorem actual_prime_event_domination (P : Finset ℕ) (R xi : ℝ)
    (H T0 T1 : ℕ) [NeZero H] [NeZero T0] [NeZero T1] (C0 : ℤ)
    (hP : ∀p∈P,p.Prime) (hT1 : ∀p : goodPrimes P H,p.val.Coprime T1)
    (hR : 1<R) (hxi : 0<xi) (hxi1 : xi≤1)
    (hH : 0<H) (hC0 : Int.gcd C0 (H:ℤ)=1)
    (hbin : ∀p∈P,R<(p:ℝ) ∧ (p:ℝ)≤(1+xi)*R)
    (hd : T0∣H) (hc : (H*T0).Coprime T1)
    (hHsmall : (H:ℝ)≤R^((4:ℝ)/5))
    (hMod : (T0:ℝ)*(T1:ℝ)≤R^((1:ℝ)/20))
    (hX : R^((19:ℝ)/20)≤primeWidth R xi (H:ℝ) (C0:ℝ))
    (hB : btThreshold≤R^((1:ℝ)/10))
    (hY : 2≤ modelLength R xi (H:ℝ) (C0:ℝ))
    (np c : ℝ) (hnp : 0<np) (hcpos : 0<c)
    (hNplow : c*xi*R/Real.log R≤np)
    (E : Sample T1→Prop) :
    (((univ : Finset (goodPrimes P H)).filter
        (fun p=>E (actualSample P R xi H T0 T1 C0 hP hT1 p))).card:ℝ)/np ≤
      (4*btConstant/c)*
        (∑ _s∈(sourceSamples R xi H T0 T1 C0).filter E,
          atomWeightJ H T0 T1 (envelopeSize R xi H C0)) := by
  classical
  let Jm := envelopeSize R xi H C0
  let X := primeWidth R xi (H:ℝ) (C0:ℝ)
  let M := H*T0*T1
  let den := (H.totient:ℝ)*(T0:ℝ)*(T1.totient:ℝ)
  let V := sourceSamples R xi H T0 T1 C0
  let f := actualSample P R xi H T0 T1 C0 hP hT1
  let W := atomWeightJ H T0 T1 Jm
  have hRpos : 0<R := by linarith
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  have hTc0 : 0<T0 := Nat.pos_of_ne_zero (NeZero.ne T0)
  have hTc1 : 0<T1 := Nat.pos_of_ne_zero (NeZero.ne T1)
  have hM : 0<M := by dsimp [M]; positivity
  have hφ : M.totient=H.totient*T0*T1.totient := by
    unfold M
    rw [Nat.totient_mul hc,source_totient_product H T0 hd hTc0]
    ring
  have hφR : (M.totient:ℝ)=den := by
    rw [hφ]
    simp only [Nat.cast_mul,den]
  have hden : 0<den := by
    have h0 : 0<(H.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hH
    have h1 : 0<(T0:ℝ) := by exact_mod_cast hTc0
    have h2 : 0<(T1.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hTc1
    exact mul_pos (mul_pos h0 h1) h2
  have hM17 : (M:ℝ)≤R^((17:ℝ)/20) := by
    dsimp [M]
    push_cast
    calc
      _ = (H:ℝ)*((T0:ℝ)*(T1:ℝ)) := by ring
      _ ≤ R^((4:ℝ)/5)*R^((1:ℝ)/20) :=
        mul_le_mul hHsmall hMod (by positivity) (Real.rpow_nonneg hRpos.le _)
      _ = _ := by rw [←Real.rpow_add hRpos]; norm_num
  have hArea := integer_area R xi H C0 hRpos hxi hH hY
  have hXpos : 0≤X := (primeWidth_pos R xi (H:ℝ) (C0:ℝ) hRpos hxi hHr).le
  have hMaps : ∀ a∈(univ : Finset (goodPrimes P H)),f a∈V :=
    fun a _=>actualSample_mem P R xi H T0 T1 C0 hP hT1 hRpos hxi.le hH hC0 hbin a
  have hBound (s : Sample T1) (hs : s∈V) :
      ((((univ : Finset (goodPrimes P H)).filter (fun p=>f p=s)).card:ℝ)/np)≤
        (4*btConstant/c)*W := by
    have hm : (envelopeLeft R xi C0+(s.2.1:ℤ)).natAbs.Coprime H := by
      have hrow := (mem_product.mp (mem_product.mp hs).2).1
      exact (mem_filter.mp hrow).2
    let b := reducedClass H T0 T1 hd hc C0 hC0 (envelopeLeft R xi C0+(s.2.1:ℤ))
          hm s.1 (s.2.2:ZMod T0)
    have hsub := fibre_subset P R xi H T0 T1 C0 hP hT1 hRpos hxi.le hH hC0 hbin hd hc s hm
    have hcard : (sampleFibre P R xi H T0 T1 C0 hP hT1 s).card≤
        (residueFibre P (H:ℝ) (C0:ℝ) (envelopeLeft R xi C0+(s.2.1:ℤ)) M (b:ℤ)).card := by
      calc
        _ = ((sampleFibre P R xi H T0 T1 C0 hP hT1 s).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ _ := card_le_card hsub
    have hBT := btSpecification.2.2 P R xi (H:ℝ) (C0:ℝ)
      (envelopeLeft R xi C0+(s.2.1:ℤ)) M (b:ℤ) hR hxi hxi1 hHr hM hX hM17 hB
      (fun p hp=>⟨hP p hp,(hbin p hp).1,(hbin p hp).2⟩)
    rw [hφR] at hBT
    have hcount : ((sampleFibre P R xi H T0 T1 C0 hP hT1 s).card:ℝ)≤
        btConstant*X/(den*Real.log R) :=
      (show ((sampleFibre P R xi H T0 T1 C0 hP hT1 s).card:ℝ)≤_ by exact_mod_cast hcard).trans hBT
    have hb := normalized_atom (sampleFibre P R xi H T0 T1 C0 hP hT1 s).card
      Jm R xi X c btConstant (H:ℝ) den hR hxi hXpos hcpos btSpecification.1.le
      hHr hden hArea.1 np hnp hNplow hArea.2.2 hcount
    change _≤(4*btConstant/c)*(H/((Jm:ℝ)*(H.totient:ℝ)*(T0:ℝ)*(T1.totient:ℝ)))
    simpa only [atomWeightJ,sampleFibre,f,den,mul_assoc] using hb
  exact sum_event_domination (univ : Finset (goodPrimes P H)) V f E np W
    (4*btConstant/c) hnp hMaps hBound

end
end DotJac20261227.Eq1946SmallPrimeDominationDraft
