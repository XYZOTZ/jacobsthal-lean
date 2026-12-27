import DotJac20261227.Eq1905Rate
import DotJac20261227.Eq1905Compact

/-! The finite-window exponential upper deviation (1905) on the actual cost clock.
Its sharp scalar drift is the actual invariant ratio; identification with the
paper's displayed numerical constant is a separate calibration. -/
namespace DotJac20261227.Eq1905Speed
open Filter Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Topology
open OAI.Erdos970 NumberTheoryLean.FinitePathMeasures Erdos970Dependency.MarkedVisits
open Eq1905Growing Eq1905GrowingRaw Eq1905Compact Eq1905Rate Eq1905CycleTilt
noncomputable section

def bad {N : ℕ} (past : RawHistory 0) (μ δ : ℝ) : ℝ≥0∞ :=
  rawExtension 0 N past (⋃ a : Finset.Iic N, ⋃ b : Finset.Iic N, badWindow a b μ δ)

lemma actual_drift_pos : 0<drift := by
  have h := NumberTheoryLean.CycleRenewalInputs.cycle_mean_pos
  rw [Eq1905Cycles.actual_mean_ratio] at h
  change 0<drift*(∫ n : ℕ,(n:ℝ) ∂NumberTheoryLean.MarkedCycleLaw.durationLaw) at h
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn mean_duration_pos.le)) h

theorem true_polynomial_prefactor (ε : ℝ) (he : 0<ε) :
    ∃ c : ℝ, ∃ J B : ℝ≥0∞, 0<c ∧ J≠∞ ∧ B≠∞ ∧
      ∀ (v : ℝ) (N : ℕ), 1≤v → (N:ℝ)≤100*v+1 → ∀ past : RawHistory 0,
        bad (N:=N) past drift (ε*v) ≤
          ((N+1:ℕ):ℝ≥0∞)^2 * (ENNReal.ofReal (Real.exp (-c*v))*(J*(1+(N:ℝ≥0∞)*B))) := by
  have hμ := actual_drift_pos
  let κ := drift+ε/202
  have hk : drift<κ := by dsimp [κ]; linarith
  obtain ⟨θ,J,B,hθ,hJ,hB,hmg⟩ := actual_compact_mgf (1+drift⁻¹) κ (hμ.trans hk) hk
  refine ⟨θ*ε/2,J,B,by positivity,hJ,hB,?_⟩
  intro v N hv hN past
  have heq : -(θ*ε/2)*v = -θ*(ε*v/2) := by ring
  rw [heq]
  apply actual_all_windows_of_compact_mgf past drift ε θ v _ hμ he hθ hv hN
  intro n hn z hz
  apply (hmg n z hz).trans
  gcongr

lemma absorb_cubic {c : ℝ} (hc : 0<c) :
    ∀ᶠ v : ℝ in atTop,v^3*Real.exp (-c*v) ≤ Real.exp (-(c/2)*v) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 3 (by positivity : 0<c/2)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with v hv hvpos
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hvpos _),abs_of_pos (Real.exp_pos _),one_mul] at hv
  calc
    _ ≤ Real.exp ((c/2)*v)*Real.exp (-c*v) := mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

/-- The actual one-sided (1905) upper-deviation failure probability is
O_ε(exp(-c_ε v)), simultaneously over all subintervals, all initial states,
and all horizons N≤100v+1. -/
theorem true_exponential (ε : ℝ) (he : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ᶠ v : ℝ in atTop,
      ∀ N : ℕ, (N:ℝ)≤100*v+1 → ∀ past : RawHistory 0,
        (bad (N:=N) past drift (ε*v)).toReal ≤ C*Real.exp (-c*v) := by
  obtain ⟨a,J,B,ha,hJ,hB,hp⟩ := true_polynomial_prefactor ε he
  let C := (102:ℝ)^2*J.toReal*(1+101*B.toReal)
  refine ⟨a/2,C,by positivity,by dsimp [C]; positivity,?_⟩
  filter_upwards [absorb_cubic ha,eventually_ge_atTop (1:ℝ)] with v hab hv
  intro N hN past
  have hv0 : 0≤v := by linarith
  have hn : (N:ℝ)≤101*v := by linarith
  have hn1 : (N:ℝ)+1≤102*v := by linarith
  have hsum : 1+(N:ℝ)*B.toReal ≤ v*(1+101*B.toReal) := by
    nlinarith [mul_le_mul_of_nonneg_right hn (ENNReal.toReal_nonneg : 0≤B.toReal)]
  have hb := (ENNReal.toReal_mono (by finiteness) (hp v N hv hN past))
  have hNtop : (N:ℝ≥0∞)≠∞ := by finiteness
  have hprodtop : (N:ℝ≥0∞)*B≠∞ := by finiteness
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.exp_pos _).le,Nat.cast_add,Nat.cast_one] at hb
  rw [ENNReal.toReal_add hNtop ENNReal.one_ne_top,ENNReal.toReal_add ENNReal.one_ne_top hprodtop,
    ENNReal.toReal_mul] at hb
  simp only [ENNReal.toReal_natCast,ENNReal.toReal_one] at hb
  calc
    _ ≤ _ := hb
    _ ≤ (102*v)^2*(Real.exp (-a*v)*(J.toReal*(v*(1+101*B.toReal)))) := by gcongr
    _ = C*(v^3*Real.exp (-a*v)) := by dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hab (by dsimp [C]; positivity)

end
end DotJac20261227.Eq1905Speed
