import DotJac20261227.MorningStopScales177
open Filter
open scoped Topology
namespace DotJac20261227.MorningEqualLogBins170
noncomputable section

/-- The exact equal-log grid of §170.2. No lower- or upper-mesh-width
assumption is necessary. The lower cutoff is log U = w^δ log w. -/
def lo (w δ : ℝ) := w^δ*Real.log w
def count (w δ : ℝ) : ℕ := ⌈(w-lo w δ)/(1/w^20)⌉₊
def step (w δ : ℝ) := (w-lo w δ)/(count w δ:ℝ)
def edge (w δ : ℝ) (i : ℕ) := Real.exp (lo w δ+(i:ℝ)*step w δ)

theorem eventual_grid {δ : ℝ} (hd : δ<1) :
    ∀ᶠ w : ℝ in atTop, 0<count w δ ∧
      (∀ i : ℕ, i<count w δ →
        0<edge w δ i ∧ edge w δ (i+1)≤Real.exp w ∧
        1/(2*w^20)≤Real.log (edge w δ (i+1))-Real.log (edge w δ i) ∧
        Real.log (edge w δ (i+1))-Real.log (edge w δ i)≤1/w^20) := by
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (2:ℝ),
    SieveScale177.log_sq_add_two_eventually (show 0<1-δ by linarith)] with w hw hv hp
  have hw1 : 1≤w := by linarith
  have hw0 : 0<w := by linarith
  have hd' : 0<w^δ := Real.rpow_pos_of_pos hw0 _
  have hsum : w^δ*w^(1-δ)=w := by
    rw [←Real.rpow_add hw0,show δ+(1-δ)=1 by ring,Real.rpow_one]
  have hv2 : 2*Real.log w≤w^(1-δ) := by nlinarith only [hp,sq_nonneg (Real.log w-1)]
  have hleft : 2*lo w δ≤w := by
    have h := mul_le_mul_of_nonneg_left hv2 hd'.le
    dsimp [lo]; nlinarith only [h,hsum]
  let d := w-lo w δ
  let ξ := 1/w^20
  let n := count w δ
  have hd0 : 1≤d := by dsimp [d]; linarith
  have hξ0 : 0<ξ := by dsimp [ξ]; positivity
  have hξ1 : ξ≤1 := by
    dsimp [ξ]; simpa only [one_div_one] using
      one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ hw1 (n:=20))
  have hbig : 1≤d/ξ := (le_div_iff₀ hξ0).mpr (by linarith)
  have hnlo : d/ξ≤(n:ℝ) := Nat.le_ceil _
  have hnup : (n:ℝ)≤2*(d/ξ) := by
    have h := Nat.ceil_lt_add_one (show 0≤d/ξ by linarith)
    change (⌈d/ξ⌉₊:ℝ)≤_; linarith
  have hnpos : 0<(n:ℝ) := by linarith
  have hlenU : step w δ≤ξ := by
    apply (div_le_iff₀ hnpos).mpr
    have h := (div_le_iff₀ hξ0).mp hnlo
    nlinarith only [h]
  have hlenL : ξ/2≤ step w δ := by
    apply (le_div_iff₀ hnpos).mpr
    have hu := mul_le_mul_of_nonneg_right hnup hξ0.le
    have h := div_mul_cancel₀ d hξ0.ne'
    nlinarith only [hu,h]
  have hlen0 : 0≤ step w δ := by linarith
  have hnstep : (n:ℝ)*step w δ=d := by
    change (n:ℝ)*(d/(n:ℝ))=d
    field_simp [hnpos.ne']
  refine ⟨by exact_mod_cast hnpos,?_⟩
  intro i hi
  have hnext : (i:ℝ)+1≤(n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
  have hfull := mul_le_mul_of_nonneg_right hnext hlen0
  have hupper : edge w δ (i+1)≤Real.exp w := by
    dsimp only [edge]; apply Real.exp_le_exp.mpr; push_cast
    dsimp only [d] at hnstep; linarith
  have hdiff : Real.log (edge w δ (i+1))-Real.log (edge w δ i)=step w δ := by
    simp only [edge,Real.log_exp,Nat.cast_add,Nat.cast_one]; ring
  rw [hdiff]
  refine ⟨Real.exp_pos _,hupper,?_,hlenU⟩
  calc
    1/(2*w^20)=ξ/2 := by dsimp only [ξ]; field_simp [hw0.ne']
    _ ≤ _ := hlenL

#print axioms eventual_grid
end
end DotJac20261227.MorningEqualLogBins170