import OAI.NumberTheory.Jacobsthal.Estimates.UniformLower

namespace DotJac20261227.SharpSmoothMass177
open Finset Filter
open scoped BigOperators Topology Classical
open OAI.Erdos970.EulerWeightedLower OAI.Erdos970.EulerPrimeLaw
noncomputable section

/-- General source cutoff implication. In the pinned source this is
specialized to (94/100,95/100); the logarithmic coupling itself is not. -/
theorem cutoff_implication (E : Finset ℕ) (hE : ∀ p∈E,p.Prime)
    {P a b : ℝ} (hP : 1<P) (s : Outcomes E)
    (hl : (lowerInteger E s:ℝ)≤P^b)
    (hz : excessLog E s≤(a-b)*Real.log P) :
    (upperInteger E s:ℝ)≤P^a := by
  have hu : 0<(upperInteger E s:ℝ) := by
    exact_mod_cast integerProduct_pos E hE (fun p ↦ upperExponent (s p))
  have hl0 : 0<(lowerInteger E s:ℝ) := by
    exact_mod_cast integerProduct_pos E hE (fun p ↦ lowerExponent (s p))
  apply (Real.log_le_log_iff hu (Real.rpow_pos_of_pos (by linarith) _)).mp
  rw [upper_log_eq_lower_add_excess E hE]
  have hh := Real.log_le_log hl0 hl
  rw [Real.log_rpow (by linarith : 0<P)] at hh ⊢
  linarith

/-- The actual normalized finite-coordinate joint product measure is
already constructed in the pinned source, with a uniform expectation
bound on the excess log. This generalizes its Markov transfer to ANY
fixed positive exponent gap a-b, without repeating the probability law. -/
theorem product_coupling_lower (E : Finset ℕ) (hE : ∀ p∈E,p.Prime)
    {P a b : ℝ} (hP : 1<P) (hba : b<a) :
    eventMass E (fun s ↦ (lowerInteger E s:ℝ)≤P^b) -
      uniformMomentBound/((a-b)*Real.log P) ≤
    eventMass E (fun s ↦ (upperInteger E s:ℝ)≤P^a) := by
  have htwo : ∀ p∈E,2≤p := fun p hp ↦ (hE p hp).two_le
  let L : Outcomes E→Prop := fun s ↦ (lowerInteger E s:ℝ)≤P^b
  let U : Outcomes E→Prop := fun s ↦ (upperInteger E s:ℝ)≤P^a
  let B : Outcomes E→Prop := fun s ↦ (a-b)*Real.log P<excessLog E s
  have hi : eventMass E L≤eventMass E U+eventMass E B := by
    rw [eventMass,eventMass,eventMass,←Summable.tsum_add
      (product_event_summable E htwo U) (product_event_summable E htwo B)]
    apply Summable.tsum_le_tsum _ (product_event_summable E htwo L)
      ((product_event_summable E htwo U).add (product_event_summable E htwo B))
    intro s
    have hw := productMass_nonneg E htwo s
    by_cases hl : L s
    · by_cases hz : B s
      · simp only [ite_eq_left hl,ite_eq_left hz]
        split_ifs <;> linarith
      · have hu : U s := cutoff_implication E hE hP s hl (le_of_not_gt hz)
        simp only [ite_eq_left hl,ite_eq_left hu,ite_eq_right hz,add_zero,le_refl]
    · simp only [ite_eq_right hl]
      split_ifs <;> linarith
  have ht := excess_tail_le E htwo
    (mul_pos (sub_pos.mpr hba) (Real.log_pos hP))
  change eventMass E L - _≤eventMass E U
  change eventMass E B≤_ at ht
  linarith

/-- Exact real cutoff to natural floor, now for arbitrary exponents. -/
theorem weightedSmallSum_coupling_general (E : Finset ℕ) (hE : ∀ p∈E,p.Prime)
    {P a b : ℝ} (hP : 1<P) (hba : b<a) :
    ordinarySmallSum E ⌊P^b⌋₊ - uniformMomentBound/((a-b)*Real.log P) ≤
      weightedSmallSum E ⌊P^a⌋₊ := by
  rw [ordinarySmallSum_eq_event E hE,weightedSmallSum_eq_event E hE]
  have he (f : Outcomes E→ℕ) (e : ℝ) :
      eventMass E (fun s ↦ f s≤⌊P^e⌋₊)=eventMass E (fun s ↦ (f s:ℝ)≤P^e) := by
    apply eventMass_congr E
    intro s
    exact Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)
  rw [he,he]
  exact product_coupling_lower E hE hP hba

/-- True uniform Mertens lower envelope with arbitrary exponent b<a.
The full ordinary prime-through family includes all integers at the lower
cutoff b≤1, and the archived antitone exact measure proof transfers it. -/
def envelope (a b P : ℝ) : ℝ :=
  b*Real.log P*ordinaryProduct (primesThrough P) -
    uniformMomentBound/((a-b)*Real.log P)

theorem uniform_lower_general {P a b : ℝ} (hP : 1<P) (hba : b<a) (hb1 : b≤1)
    (E : Finset ℕ) (hE : E⊆primesThrough P) :
    envelope a b P≤weightedSmallSum E ⌊P^a⌋₊ := by
  have hpr : ∀ p∈primesThrough P,p.Prime := fun p hp ↦ primesThrough_prime hp
  have hEs : ∀ p∈E,p.Prime := fun p hp ↦ hpr p (hE hp)
  have hpow : P^b≤P := Real.rpow_le_self_of_one_le hP.le hb1
  have hfloor := Nat.floor_mono hpow
  have hm := ordinarySmallSum_antitone hE hpr ⌊P^b⌋₊
  rw [ordinarySmallSum_primesThrough hfloor] at hm
  have hh := log_le_harmonic_floor (P^b) (Real.rpow_nonneg (by linarith) _)
  rw [Real.log_rpow (by linarith : 0<P)] at hh
  have hl := mul_le_mul_of_nonneg_left hh (ordinaryProduct_nonneg _ hpr)
  have hcpl := weightedSmallSum_coupling_general E hEs hP hba
  unfold envelope
  nlinarith only [hm,hl,hcpl]

theorem envelope_limit (a b : ℝ) :
    Tendsto (envelope a b) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant)*b)) := by
  have he3 : Tendsto _root_.Erdos970.Mertens.E₃ atTop (𝓝 (0:ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp _root_.Erdos970.Mertens.E₃.bound'
  have hm : Tendsto (fun P : ℝ ↦ Real.log P*ordinaryProduct (primesThrough P))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
    have h := he3.rexp.const_mul (Real.exp (-Real.eulerMascheroniConstant))
    simp only [Real.exp_zero,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with P hP
    rw [ordinaryProduct,primesThrough,_root_.Erdos970.Mertens.prod_one_minus_div_prime_eq hP]
    field_simp [ne_of_gt (Real.log_pos hP)]
  have hz : Tendsto (fun P : ℝ ↦ uniformMomentBound/((a-b)*Real.log P))
      atTop (𝓝 0) := by
    have h := Real.tendsto_log_atTop.const_div_atTop (uniformMomentBound/(a-b))
    convert h using 1
    funext P
    rw [div_div]
  convert (hm.const_mul b).sub hz using 1
  · funext P; unfold envelope; ring
  · congr 1; ring

/-- The sharp uniform arbitrary-cutoff lower in (A24), with exactly
the original weightedSmallSum and the actual normalized product measure.
No assumption about smooth-number density, no infinite correction product,
and no fixed loss .01 in the coefficient. This establishes the lower
side a−ε (not an asymptotic upper/optimality statement). -/
theorem weightedSmallSum_sharp_uniform {a ε : ℝ} (ha : 0<a) (ha1 : a≤1) (hε : 0<ε) :
    ∀ᶠ P : ℝ in atTop, ∀ E : Finset ℕ, E⊆primesThrough P →
      Real.exp (-Real.eulerMascheroniConstant)*(a-ε)≤
        weightedSmallSum E ⌊P^a⌋₊ := by
  let b : ℝ := a-min (ε/2) (a/2)
  have hmin : 0<min (ε/2) (a/2) := lt_min (by positivity) (by positivity)
  have hba : b<a := by dsimp [b]; linarith
  have hb1 : b≤1 := hba.le.trans ha1
  have hbε : a-ε<b := by dsimp [b]; linarith [min_le_left (ε/2) (a/2)]
  have he := Real.exp_pos (-Real.eulerMascheroniConstant)
  have hgap := mul_lt_mul_of_pos_left hbε he
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (envelope_limit a b).eventually (lt_mem_nhds hgap)] with P hP hbound
  intro E hE
  exact hbound.le.trans (uniform_lower_general hP hba hb1 E hE)

#print axioms cutoff_implication
#print axioms product_coupling_lower
#print axioms weightedSmallSum_coupling_general
#print axioms uniform_lower_general
#print axioms envelope_limit
#print axioms weightedSmallSum_sharp_uniform
end
end DotJac20261227.SharpSmoothMass177
