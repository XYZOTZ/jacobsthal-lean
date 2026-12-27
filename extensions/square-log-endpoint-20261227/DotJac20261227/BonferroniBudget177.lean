import DotJac20261227.Bonferroni177

namespace DotJac20261227.BonferroniBudget177
open Finset Bonferroni177
open scoped BigOperators Classical
noncomputable section

variable {I Ω : Type*} [DecidableEq I] [DecidableEq Ω]

def modelWeight (S D : Finset I) (β : I→ℝ) : ℝ :=
  (∏ t∈D, β t)*(∏ t∈S\D, (1-β t))

def modelEvent (t : I) (D : Finset I) : Prop := t∈D

/-- Exact independent-model forbidden intersection, including β=0,1.
The true sample is not assumed independent; this separate comparison model
is used only to identify its reference polynomial and truncation gap. -/
theorem model_intersection (S D : Finset I) (β : I→ℝ) (hD : D⊆S) :
    intersectionMass S.powerset (fun U ↦ modelWeight S U β) modelEvent D =
      ∏ t∈D, β t := by
  classical
  let g : I→ℝ := fun t ↦ if t∈D then 0 else 1-β t
  have he : (∏ t∈S, (β t+g t)) = ∏ t∈D, β t := by
    have hf : (S.filter (fun t ↦ t∈D))=D := by
      ext t; simp only [mem_filter]; exact and_iff_right_of_imp (fun ht ↦ hD ht)
    rw [←hf,prod_filter]
    apply prod_congr rfl
    intro t ht
    by_cases hm : t∈D <;> simp [g,hm]
  rw [←he,Finset.prod_add]
  unfold intersectionMass modelWeight
  apply sum_congr rfl
  intro U hU
  by_cases h : D⊆U
  · have hnot : ∀ t∈S\U, t∉D :=
      fun t ht htd ↦ (mem_sdiff.mp ht).2 (h htd)
    have htrue : ∀ t∈D, modelEvent t U := h
    rw [ite_eq_left htrue]
    change (∏ t∈U,β t)*(∏ t∈S\U,(1-β t)) =
      (∏ t∈U,β t)*(∏ t∈S\U,g t)
    rw [show (∏ t∈S\U,(1-β t))=(∏ t∈S\U,g t) from
      prod_congr rfl (fun t ht ↦ by simp [g,hnot t ht])]
  · have he' : ¬∀ t∈D,modelEvent t U := h
    rw [ite_eq_right he']
    have h' : ∃ t∈D,t∉U := by
      by_contra hn
      apply h
      intro t ht
      by_contra htu
      exact hn ⟨t,ht,htu⟩
    obtain ⟨t,ht,htu⟩ := h'
    have ht' : t∈S\U := mem_sdiff.mpr ⟨hD ht,htu⟩
    rw [prod_eq_zero ht' (by simp [g,ht]),mul_zero]

theorem model_nonneg (S : Finset I) (β : I→ℝ)
    (hβ : ∀ t∈S, 0≤β t ∧ β t≤1) (U : Finset I) (hU : U∈S.powerset) :
    0 ≤ modelWeight S U β := by
  unfold modelWeight
  exact mul_nonneg
    (prod_nonneg (fun t ht ↦ (hβ t ((mem_powerset.mp hU) ht)).1))
    (prod_nonneg (fun t ht ↦ sub_nonneg.mpr (hβ t (mem_sdiff.mp ht).1).2))

theorem model_survival (S : Finset I) (β : I→ℝ) :
    survivingMass S S.powerset (fun U ↦ modelWeight S U β) modelEvent =
      ∏ t∈S, (1-β t) := by
  classical
  unfold survivingMass
  have hhit (U : Finset I) (hU : U∈S.powerset) :
      hitSet S modelEvent U=U := by
    ext t
    unfold hitSet
    rw [mem_filter]
    change t∈S ∧ t∈U ↔ t∈U
    exact and_iff_right_of_imp (fun ht ↦ (mem_powerset.mp hU) ht)
  have he :
      (∑ U∈S.powerset, if (hitSet S modelEvent U).card=0 then modelWeight S U β else 0) =
      ∑ U∈S.powerset, if U=∅ then modelWeight S U β else 0 := by
    apply sum_congr rfl
    intro U hU
    simp only [hhit U hU,card_eq_zero]
  rw [he,Finset.sum_eq_single ∅]
  · simp [modelWeight]
  · intro U hU hne
    simp [hne]
  · simp

/-- The exact total density of all intersection monomials. -/
theorem total_density (S : Finset I) (β : I→ℝ) :
    (∑ D∈S.powerset, ∏ t∈D, β t)=∏ t∈S,(1+β t) := by
  rw [show (∏ t∈S, (1+β t)) = ∏ t∈S,(β t+1) by
    apply prod_congr rfl; intro t ht; ring,Finset.prod_add]
  simp

/-- A finite truncated-order budget is bounded by the all-orders density,
with no multiplicative factor depending on the number of orders. -/
theorem truncated_density_le (S : Finset I) (β : I→ℝ) (hβ : ∀ t∈S, 0≤β t) (r : ℕ) :
    (∑ j∈range (r+1),∑ D∈S.powersetCard j,∏ t∈D, β t)≤
      ∏ t∈S,(1+β t) := by
  let F := S.powerset.filter (fun D ↦ D.card≤r)
  have hm : (F:Set (Finset I)).MapsTo Finset.card (range (r+1)) := by
    intro D hD
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2)
  have he (j : ℕ) (hj : j∈range (r+1)) :
      F.filter (fun D ↦ D.card=j)=S.powersetCard j := by
    ext D
    simp only [F,mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · rintro ⟨⟨hDS,_⟩,hcard⟩
      exact ⟨hDS,hcard⟩
    · rintro ⟨hDS,hcard⟩
      exact ⟨⟨hDS,hcard.symm ▸ Nat.le_of_lt_succ (mem_range.mp hj)⟩,hcard⟩
  have hsum := sum_fiberwise_of_maps_to hm (fun D ↦ ∏ t∈D, β t)
  have hsum' : (∑ j∈range (r+1), ∑ D∈F.filter (fun D ↦ D.card=j), ∏ t∈D, β t) =
      ∑ D∈F, ∏ t∈D, β t := hsum
  have htr : (∑ j∈range (r+1),∑ D∈S.powersetCard j,∏ t∈D, β t) =
      ∑ D∈F,∏ t∈D, β t := by
    rw [←hsum']
    exact sum_congr rfl (fun j hj ↦ by rw [he j hj])
  rw [htr,←total_density]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun D hD _ ↦
    prod_nonneg (fun t ht ↦ hβ t ((mem_powerset.mp hD) ht)))

/-- A growing-order tail estimate using a positive tilting parameter T.
Taking T=v, k≈v² avoids a separate factorial bound in the manuscript. -/
theorem next_order_tilt (S : Finset I) (β : I→ℝ) (hβ : ∀ t∈S,0≤β t)
    (k : ℕ) (T : ℝ) (hT : 0<T) :
    (∑ D∈S.powersetCard k,∏ t∈D, β t)≤
      Real.exp (T*∑ t∈S, β t)/T^k := by
  apply (le_div_iff₀ (pow_pos hT k)).mpr
  have he : (∑ D∈S.powersetCard k,∏ t∈D, β t)*T^k =
      ∑ D∈S.powersetCard k,∏ t∈D, T*β t := by
    rw [sum_mul]
    apply sum_congr rfl
    intro D hD
    rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hD).2]
    ring
  rw [he]
  calc
    _ ≤ ∑ D∈S.powerset,∏ t∈D, T*β t := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro D hD
        exact mem_powerset.mpr (mem_powersetCard.mp hD).1
      · intro D hD _
        exact prod_nonneg (fun t ht ↦ mul_nonneg hT.le (hβ t ((mem_powerset.mp hD) ht)))
    _ = ∏ t∈S,(1+T*β t) := total_density S (fun t ↦ T*β t)
    _ ≤ ∏ t∈S,Real.exp (T*β t) := by
      apply prod_le_prod₀
      · intro t ht; exact add_nonneg zero_le_one (mul_nonneg hT.le (hβ t ht))
      · intro t ht; simpa [add_comm] using Real.add_one_le_exp (T*β t)
    _ = _ := by rw [←Real.exp_sum,mul_sum]

/-- Direct error transfer for an arbitrary actual finite sample.
Only bounded intersection errors are required, not independence of
the true sample. The main and error are derived by exact signed expansion. -/
theorem polynomial_error (S : Finset I) (U : Finset Ω) (μ : Ω→ℝ) (E : I→Ω→Prop)
    (β : I→ℝ) (L ε : ℝ) (hL : 0≤L) (hε : 0≤ε) (hβ : ∀ t∈S,0≤β t)
    (r : ℕ) (hrow : ∀ D∈S.powerset, D.card≤r →
      |intersectionMass U μ E D - L*(∏ t∈D, β t)|≤ε*L*(∏ t∈D, β t)) :
    |sievePolynomial S U μ E r -
      L*(∑ j∈range (r+1),(-1:ℝ)^j*(∑ D∈S.powersetCard j,∏ t∈D, β t))|≤
      ε*L*(∏ t∈S,(1+β t)) := by
  unfold sievePolynomial orderMass
  rw [mul_sum,←sum_sub_distrib]
  calc
    _ ≤ ∑ j∈range (r+1),∑ D∈S.powersetCard j, ε*L*(∏ t∈D, β t) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro j hj
      rw [show L*((-1:ℝ)^j*∑ D∈S.powersetCard j,∏ t∈D, β t) =
        (-1:ℝ)^j*(L*∑ D∈S.powersetCard j,∏ t∈D, β t) by ring,
        ←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,mul_sum,←sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro D hD
      have hd := mem_powersetCard.mp hD
      exact hrow D (mem_powerset.mpr hd.1) (hd.2.symm ▸ Nat.le_of_lt_succ (mem_range.mp hj))
    _ = ε*L*(∑ j∈range (r+1),∑ D∈S.powersetCard j,∏ t∈D, β t) := by simp_rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (truncated_density_le S β hβ r) (mul_nonneg hε hL)

theorem model_order_eq (S : Finset I) (β : I→ℝ) (j : ℕ) :
    orderMass S S.powerset (fun U ↦ modelWeight S U β) modelEvent j =
      ∑ D∈S.powersetCard j,∏ t∈D, β t := by
  unfold orderMass
  apply sum_congr rfl
  intro D hD
  exact model_intersection S D β (mem_powersetCard.mp hD).1

theorem model_poly_eq (S : Finset I) (β : I→ℝ) (r : ℕ) :
    sievePolynomial S S.powerset (fun U ↦ modelWeight S U β) modelEvent r =
      ∑ j∈range (r+1),(-1:ℝ)^j*(∑ D∈S.powersetCard j,∏ t∈D, β t) := by
  unfold sievePolynomial
  simp_rw [model_order_eq]

/-- Exact true lower sieve for arbitrary growing Bonferroni truncation,
deduced from the ACTUAL intersection errors. The reference gap is bounded
by the next order, not estimated by absolute values of the whole polynomial. -/
theorem actual_lower (S : Finset I) (U : Finset Ω) (μ : Ω→ℝ) (E : I→Ω→Prop)
    (hμ : ∀ ω∈U, 0≤μ ω) (β : I→ℝ) (L ε : ℝ)
    (hL : 0≤L) (hε : 0≤ε) (hβ : ∀ t∈S,0≤β t ∧ β t≤1)
    (r : ℕ) (hrow : ∀ D∈S.powerset,D.card≤2*r+1 →
      |intersectionMass U μ E D-L*(∏ t∈D,β t)|≤ε*L*(∏ t∈D,β t)) :
    L*(∏ t∈S,(1-β t)) -
      (ε*L*(∏ t∈S,(1+β t)) +
       L*(∑ D∈S.powersetCard (2*r+1),∏ t∈D,β t)) ≤
      survivingMass S U μ E := by
  have hmodel := lowerUpper S S.powerset (fun D ↦ modelWeight S D β)
    modelEvent (model_nonneg S β hβ) r
  have hgap := boundingGap S S.powerset (fun D ↦ modelWeight S D β) modelEvent r
  rw [model_order_eq] at hgap
  rw [model_survival] at hmodel
  let M := sievePolynomial S S.powerset (fun D ↦ modelWeight S D β) modelEvent (2*r+1)
  have hM : (∏ t∈S,(1-β t)) ≤ M+∑ D∈S.powersetCard (2*r+1),∏ t∈D,β t := by
    dsimp [M]
    linarith only [hmodel.2,hgap]
  have hmul := mul_le_mul_of_nonneg_left hM hL
  rw [mul_add] at hmul
  have herror := polynomial_error S U μ E β L ε hL hε (fun t ht ↦ (hβ t ht).1)
    (2*r+1) hrow
  rw [←model_poly_eq] at herror
  change |sievePolynomial S U μ E (2*r+1)-L*M|≤_ at herror
  have htrue := (lowerUpper S U μ E hμ r).1
  linarith only [hmul,(abs_le.mp herror).1,htrue]

/-- The nonnegative tilted tail gives a concrete exponentially improved
remainder for growing-order prime sieve without a factorial lemma. -/
theorem actual_lower_tilt (S : Finset I) (U : Finset Ω) (μ : Ω→ℝ) (E : I→Ω→Prop)
    (hμ : ∀ ω∈U, 0≤μ ω) (β : I→ℝ) (L ε : ℝ)
    (hL : 0≤L) (hε : 0≤ε) (hβ : ∀ t∈S,0≤β t ∧ β t≤1)
    (r : ℕ) (T : ℝ) (hT : 0<T)
    (hrow : ∀ D∈S.powerset,D.card≤2*r+1 →
      |intersectionMass U μ E D-L*(∏ t∈D,β t)|≤ε*L*(∏ t∈D,β t)) :
    L*(∏ t∈S,(1-β t)) -
      (ε*L*(∏ t∈S,(1+β t)) + L*(Real.exp (T*∑ t∈S,β t)/T^(2*r+1))) ≤
      survivingMass S U μ E := by
  have htail := mul_le_mul_of_nonneg_left
    (next_order_tilt S β (fun t ht ↦ (hβ t ht).1) (2*r+1) T hT) hL
  exact (by linarith only [htail] : _ ≤
    L*(∏ t∈S,(1-β t))-(ε*L*(∏ t∈S,(1+β t))+L*(∑ D∈S.powersetCard (2*r+1),∏ t∈D,β t))).trans
      (actual_lower S U μ E hμ β L ε hL hε hβ r hrow)

#print axioms model_intersection
#print axioms model_survival
#print axioms total_density
#print axioms truncated_density_le
#print axioms next_order_tilt
#print axioms polynomial_error
#print axioms actual_lower
#print axioms actual_lower_tilt

end
end DotJac20261227.BonferroniBudget177
