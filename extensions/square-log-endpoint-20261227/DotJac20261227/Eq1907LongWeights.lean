import DotJac20261227.Eq1908SelectedCells
namespace DotJac20261227.Eq1907LongWeights
open Set Finset Filter Real
open scoped BigOperators Topology
open OAI.Erdos970 ErdosPrimeInputs.HarmonicPrimeMeasure
open DotJac20261227.Eq1908SelectedCells
noncomputable section
local instance : ∀ p:Prop, Decidable p:=Classical.propDecidable

def rawWeight (S:Finset ℕ):ℝ:=∏p ∈ S,1/(p:ℝ)
def harmonicTotal (Q:Finset ℕ):ℝ:=∑p ∈ Q,1/(p:ℝ)

lemma rawWeight_nonneg (S:Finset ℕ):0  ≤  rawWeight S:=by
  unfold rawWeight
  exact prod_nonneg (fun p _=>by positivity)

lemma harmonicTotal_nonneg (S:Finset ℕ):0  ≤  harmonicTotal S:=by
  unfold harmonicTotal
  exact sum_nonneg (fun p _=>by positivity)

/-- Actual finite selected subsets, retaining each true reciprocal-prime
product once. This lemma is equally applicable to the outer tree's selected
set or the inner tree's newly selected relative set. -/
theorem selected_family_bound {ι:Type*} (F:Finset ι) (sel:ι → Finset ℕ)
    (Q:Finset ℕ) (Bad:Finset ℕ → Prop)
    (hsub:∀x ∈ F,sel x⊆Q) (hinj:Set.InjOn sel ↑F)
    (hBad:∀x ∈ F,Bad (sel x)) :
    ∑x ∈ F,rawWeight (sel x)  ≤  ∑S ∈ Q.powerset.filter Bad, rawWeight S := by
  classical
  rw [←Finset.sum_image hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hS
    exact mem_filter.mpr ⟨mem_powerset.mpr (hsub x hx),hBad x hx⟩
  · intro S _ _;exact rawWeight_nonneg S

/-- Exact exponential tilt of the true finite powerset weight, i.e. the
generating function for selecting pairwise distinct actual primes. -/
theorem tilted_power_set (Q:Finset ℕ) (t:ℝ) :
    (∑ S ∈ Q.powerset,t^S.card*rawWeight S)=∏p ∈ Q,(1+t/(p:ℝ)) := by
  calc
    _ = ∑ S ∈ Q.powerset,∏p ∈ S,t*(1/(p:ℝ)) := by
      apply sum_congr rfl
      intro S _
      simp [rawWeight,Finset.prod_mul_distrib]
    _ = _ := by
      simpa only [mul_one_div,add_comm] using (Finset.prod_add_one (f:=fun p:ℕ=>t*(1/(p:ℝ))) Q).symm

theorem tilted_weight_bound (Q:Finset ℕ) {t:ℝ} (ht:0 ≤ t):
    (∑ S ∈ Q.powerset,t^S.card*rawWeight S) ≤ Real.exp (t*harmonicTotal Q) := by
  rw [tilted_power_set]
  calc
    _  ≤  ∏p ∈ Q,Real.exp (t/(p:ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro p _;positivity
      · intro p _;simpa only [add_comm] using Real.add_one_le_exp (t/(p:ℝ))
    _ = _ := by
      rw [←Real.exp_sum,harmonicTotal,mul_sum]
      congr 1
      apply sum_congr rfl
      intro p _
      ring

/-- Uniform tail for the literal cardinality of the chosen actual primes.
No factorial approximation or assumed independent inclusion event. -/
theorem cardinal_tail (Q:Finset ℕ) {t:ℝ} (ht:1 ≤ t) (N:ℕ):
    (∑ S ∈ Q.powerset.filter (fun S=>N ≤ S.card),rawWeight S) ≤ 
      Real.exp (t*harmonicTotal Q)/t^N := by
  have hp:0<t^N:=pow_pos (zero_lt_one.trans_le ht) _
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm,Finset.mul_sum]
  calc
    _  ≤  ∑S ∈ Q.powerset.filter (fun S=>N ≤ S.card),t^S.card*rawWeight S := by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (mem_filter.mp hS).2) (rawWeight_nonneg S)
    _  ≤  ∑S ∈ Q.powerset,t^S.card*rawWeight S := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro S _ _
      exact mul_nonneg (pow_nonneg (by linarith) _) (rawWeight_nonneg S)
    _  ≤  _ := tilted_weight_bound Q (by linarith)

lemma log_eight_lower:(3:ℝ)/2 ≤ Real.log 8:=by
  have h:=Real.log_le_sub_one_of_pos (by norm_num : 0<(1:ℝ)/2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
  rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,Real.log_pow]
  nlinarith only [h]

/-- The true long-path exceptional denominator mass has the *original*
w^-100 power (indeed w^-126 under this conservative harmonic-total bound). -/
theorem long_mass_bound (Q:Finset ℕ) {w:ℝ} (hw:1<w)
    (hH:harmonicTotal Q ≤ 3*Real.log w) :
    (∑S ∈ Q.powerset.filter (fun S=>⌈100*Real.log w⌉₊ ≤ S.card),rawWeight S)  ≤  w^(-100:ℝ) := by
  let N:=⌈100*Real.log w⌉₊
  have hw0:=zero_lt_one.trans hw
  have hv:=Real.log_pos hw
  have hn:100*Real.log w  ≤  (N:ℝ):=Nat.le_ceil _
  have hpow:w^(150:ℝ)  ≤  (8:ℝ)^N := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hw0 _) (by positivity)).mp
    rw [Real.log_rpow hw0,Real.log_pow]
    calc
      _ = (100*Real.log w)*(3/2) := by ring
      _  ≤  (N:ℝ)*(3/2):=mul_le_mul_of_nonneg_right hn (by norm_num)
      _  ≤  _:=mul_le_mul_of_nonneg_left log_eight_lower (Nat.cast_nonneg _)
  have hExp:Real.exp (8*harmonicTotal Q) ≤ w^(24:ℝ):=by
    rw [Real.rpow_def_of_pos hw0]
    exact Real.exp_le_exp.mpr (by linarith)
  have h0:0<(8:ℝ)^N:=by positivity
  have hp:=Real.rpow_pos_of_pos hw0 (150:ℝ)
  calc
    _  ≤  Real.exp (8*harmonicTotal Q)/(8:ℝ)^N := cardinal_tail Q (by norm_num) N
    _  ≤  w^(24:ℝ)/(8:ℝ)^N:=div_le_div_of_nonneg_right hExp h0.le
    _  ≤  w^(24:ℝ)/w^(150:ℝ):=div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hw0 _).le hp hpow
    _ = w^(-126:ℝ):=by rw [←Real.rpow_sub hw0];norm_num
    _  ≤  _:=Real.rpow_le_rpow_of_exponent_le hw.le (by norm_num)

/-- The actual reciprocal mass of any subfamily of the original outer OR
inner prime range is at most 2 log w, eventually. This is a consequence of
the pinned all-endpoint harmonic PNT, not a premise about the chosen tree. -/
theorem actual_active_total :
    ∀ᶠ w:ℝ in atTop,∀a b:ℝ,1 ≤ a  →  a ≤ b  →  b ≤ w/Real.log w  → 
      ∀Q:Finset ℕ,Q⊆actualBin w a b  →  harmonicTotal Q ≤ 2*Real.log w := by
  obtain ⟨c,C,W,hc,hC,hW,habs⟩:=harmonic_prime_measure
  filter_upwards [eventually_ge_atTop W,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 C)] with w hwW hw2 hL
  intro a b ha hab hb Q hsub
  have hw:1<w:=by linarith
  have hw0:=zero_lt_one.trans hw
  have hv:=Real.log_pos hw
  have hv1:1 ≤ Real.log w:=(le_max_left _ _).trans hL
  have hvC:C ≤ Real.log w:=(le_max_right _ _).trans hL
  have ha0:0<a:=zero_lt_one.trans_le ha
  have hb0:0<b:=ha0.trans_le hab
  have hbw:b ≤ w:=hb.trans (by exact (div_le_self hw0.le hv1))
  have hvol:Real.log b-Real.log a ≤ Real.log w:=by
    linarith [Real.log_nonneg ha,Real.log_le_log hb0 hbw]
  have herr:Real.exp (-c*Real.sqrt (a*Real.log w)) ≤ 1:=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _))
  have herrC:C*Real.exp (-c*Real.sqrt (a*Real.log w)) ≤ C:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left herr hC.le
  have hpnt:=(abs_le.mp (habs w hwW a b (by linarith) hab false true)).2
  calc
    harmonicTotal Q ≤ ∑p ∈ actualBin w a b,1/(p:ℝ):=by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _;positivity
    _ = harmonicMass w false true a b:=actualBin_mass w a b
    _  ≤  2*Real.log w:=by linarith [hpnt,herrC]

/-- Long visited histories on either actual range, using the genuine
selected-set injection. Exponent -100 is proved at the original scale. -/
theorem actual_long_visited :
    ∀ᶠ w:ℝ in atTop,∀a b:ℝ,1 ≤ a  →  a ≤ b  →  b ≤ w/Real.log w  → 
      ∀Q:Finset ℕ,Q⊆actualBin w a b  → 
      ∀{ι:Type} (F:Finset ι) (sel:ι → Finset ℕ),
      (∀x ∈ F,sel x⊆Q)  →  Set.InjOn sel ↑F  → 
      (∑x ∈ F.filter (fun x=>⌈100*Real.log w⌉₊ ≤ (sel x).card),rawWeight (sel x))  ≤  w^(-100:ℝ) := by
  filter_upwards [actual_active_total,eventually_gt_atTop (1:ℝ)] with w h hw
  intro a b ha hab hb Q hsub ι F sel hF hi
  let G:=F.filter (fun x=>⌈100*Real.log w⌉₊ ≤ (sel x).card)
  have hg:∀x ∈ G,sel x⊆Q:=fun x hx=>hF x (mem_filter.mp hx).1
  have hinj:Set.InjOn sel ↑G:=hi.mono (by intro x hx;exact (mem_filter.mp hx).1)
  have hbad:∀x ∈ G,⌈100*Real.log w⌉₊ ≤ (sel x).card:=fun x hx=>(mem_filter.mp hx).2
  have hm:=long_mass_bound Q hw (by linarith [h a b ha hab hb Q hsub,Real.log_pos hw])
  apply (selected_family_bound G sel Q (fun S=>⌈100*Real.log w⌉₊ ≤ S.card) hg hinj hbad).trans
  convert hm using 2
  ext S; simp only [mem_filter]

end
end DotJac20261227.Eq1907LongWeights
