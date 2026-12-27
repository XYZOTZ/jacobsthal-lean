import DotJac20261227.DayRoot170

open Finset Real Filter JacobsthalQueue.FinalBridge226
open scoped BigOperators Topology

namespace DotJac20261227.CloudEulerWeight170
noncomputable section
open Classical

def actualOuter (u z:ℝ) := (Nat.primesLE ⌊z⌋₊).filter (⌊u⌋₊<·)

theorem product_positive (u:ℝ) : 0<V u := by
  unfold V
  apply Finset.prod_pos
  intro p hp
  have hprime := (Nat.mem_primesLE.mp hp).2
  have hp1 : (1:ℝ)<p := by exact_mod_cast hprime.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr hp1)

/-- Exact finite outer-prime product for (1895), with the source cutoff
including U in the lower product and excluding it from the outer one. -/
theorem actual_outer_product_le_ratio (u z:ℝ) (huz:⌊u⌋₊≤⌊z⌋₊) :
    (∏ p∈actualOuter u z,(1+(p:ℝ)⁻¹))≤V u/V z := by
  let O := actualOuter u z
  let L := Nat.primesLE ⌊u⌋₊
  let m := fun p:ℕ=>1-(p:ℝ)⁻¹
  let r := fun p:ℕ=>1+(p:ℝ)⁻¹
  have hs : Disjoint L O := by
    apply disjoint_left.mpr
    intro p hp hq
    have hp' := (Nat.mem_primesLE.mp hp).1
    exact (not_lt_of_ge hp') (mem_filter.mp hq).2
  have hcover : L∪O=Nat.primesLE ⌊z⌋₊ := by
    ext p
    simp only [L,O,actualOuter,mem_union,mem_filter,Nat.mem_primesLE]
    constructor
    · rintro (⟨h1,h2⟩|⟨h1,_⟩)
      · exact ⟨h1.trans huz,h2⟩
      · exact h1
    · intro hp
      rcases le_or_gt p ⌊u⌋₊ with h|h
      · exact Or.inl ⟨h,hp.2⟩
      · exact Or.inr ⟨hp,h⟩
  have hV : V z=V u*(∏ p∈O,m p) := by
    simp only [V,one_div]
    change ∏ p∈Nat.primesLE ⌊z⌋₊,m p=(∏ p∈L,m p)*(∏ p∈O,m p)
    rw [←Finset.prod_union hs,hcover]
  have hp (p:ℕ) (hp:p∈O) : 0<(p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹<1 := by
    have hprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hp1 : (1:ℝ)<p := by exact_mod_cast hprime.one_lt
    exact ⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ hp1⟩
  have h : ∏ p∈O,r p*m p ≤ ∏ _p∈O,(1:ℝ) := by
    apply prod_le_prod₀
    · intro p hp'
      exact mul_nonneg (by dsimp [r]; positivity) (by dsimp [m]; linarith [(hp p hp').2])
    · intro p _
      dsimp [r,m]
      nlinarith [sq_nonneg ((p:ℝ)⁻¹)]
  rw [prod_mul_distrib] at h
  simp only [prod_const_one] at h
  apply (le_div_iff₀ (product_positive z)).mpr
  rw [hV]
  change (∏ p∈O,r p)*(V u*(∏ p∈O,m p))≤V u
  nlinarith only [mul_le_mul_of_nonneg_left h (product_positive u).le]

/-- Actual product bound, depending only on the given real cutoff tending
to infinity and its exact log coordinate. Our source cutoff meets both
properties without any local prime estimate. -/
theorem product_mass_bound (δ:ℝ) (cutoff:ℝ→ℝ)
    (hcutoff:Tendsto cutoff atTop atTop)
    (hlog:∀ w:ℝ,0<w→Real.log (cutoff w)=Real.log w*w^δ) :
    ∀ᶠ w:ℝ in atTop, ⌊cutoff w⌋₊≤⌊Real.exp w⌋₊ →
      (∏ p∈actualOuter (cutoff w) (Real.exp w),(1+(p:ℝ)⁻¹))
        ≤4*(w/Real.log w)/w^δ := by
  have hU := DotJac20261227.DayRoot170.product_main.comp hcutoff
  have hZ := DotJac20261227.DayRoot170.product_main.comp Real.tendsto_exp_atTop
  have hE := E_pos
  have hlo : 1/(2*E)<1/E := one_div_lt_one_div_of_lt hE (by linarith)
  have hhi : 1/E<2/E := (div_lt_div_iff_of_pos_right hE).mpr (by norm_num)
  filter_upwards [hU.eventually (Iio_mem_nhds hhi),
    hZ.eventually (Ioi_mem_nhds hlo),eventually_ge_atTop (2:ℝ)] with w hu hz hw
  intro hzcut
  have hw0:0<w:=by linarith
  have hv:0<Real.log w:=Real.log_pos (by linarith)
  have hd0:0<w^δ:=Real.rpow_pos_of_pos hw0 _
  change V (cutoff w)*Real.log (cutoff w)<2/E at hu
  change 1/(2*E)<V (Real.exp w)*Real.log (Real.exp w) at hz
  rw [hlog w hw0] at hu
  rw [Real.log_exp] at hz
  apply (actual_outer_product_le_ratio _ _ hzcut).trans
  rw [show 4*(w/Real.log w)/w^δ=4*w/(Real.log w*w^δ) by ring]
  apply (div_le_div_iff₀ (product_positive _) (mul_pos hv hd0)).mpr
  have hU2 := (lt_div_iff₀ hE).mp hu
  have hZ1 := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hE)).mp hz
  by_contra! hh
  have hh' := mul_lt_mul_of_pos_left hh hE
  nlinarith only [hU2,hZ1,hh']

#print axioms product_positive
#print axioms actual_outer_product_le_ratio
#print axioms product_mass_bound

end
end DotJac20261227.CloudEulerWeight170
