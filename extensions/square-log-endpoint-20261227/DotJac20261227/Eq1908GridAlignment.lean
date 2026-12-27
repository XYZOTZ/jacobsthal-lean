import DotJac20261227.Eq1908OriginalGrid
import DotJac20261227.Eq1908SelectedCells
import DotJac20261227.MorningEqualLogBins170
namespace DotJac20261227.Eq1908GridAlignment
open Set Finset
open OAI.Erdos970 ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open Eq1908OriginalGrid Eq1908SelectedCells
noncomputable section

lemma xi_eq {w:ℝ} (hw:0<w):w^(-20:ℝ)=1/w^20:=by
  have h20 : w^(20:ℝ)=w^(20:ℕ) := Real.rpow_natCast w 20
  calc
    _ = (w^(20:ℝ))⁻¹ := by rw [Real.rpow_neg hw.le]
    _ = (w^(20:ℕ))⁻¹ := congrArg Inv.inv h20
    _ = _ := (one_div (w^(20:ℕ))).symm

/-- The two separately formalized versions of the original ceiling log-grid
are literally the same, not merely of comparable size. -/
theorem count_eq {w δ:ℝ} (hw:0<w):
    segments w (w^δ)=MorningEqualLogBins170.count w δ:=by
  simp only [segments,MorningEqualLogBins170.count,MorningEqualLogBins170.lo,xi_eq hw]

theorem step_eq {w δ:ℝ} (hw:0<w):
    step w (w^δ)=MorningEqualLogBins170.step w δ:=by
  simp only [step,MorningEqualLogBins170.step,MorningEqualLogBins170.lo,count_eq hw]

theorem edge_exponent {w δ:ℝ} (hw:1<w) (i:ℕ):
    w^(lower w (w^δ) i)=MorningEqualLogBins170.edge w δ i:=by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hw)]
  unfold lower MorningEqualLogBins170.edge MorningEqualLogBins170.lo
  rw [step_eq (zero_lt_one.trans hw)]
  congr 1
  field_simp [(Real.log_pos hw).ne']

/-- The original representative exponent is exactly log(left edge)/log w. -/
theorem representative_eq {w δ:ℝ} (hw:1<w) (i:ℕ):
    lower w (w^δ) i=Real.log (MorningEqualLogBins170.edge w δ i)/Real.log w:=by
  rw [←edge_exponent hw i,Real.log_rpow (zero_lt_one.trans hw)]
  exact (mul_div_cancel_right₀ _ (Real.log_pos hw).ne').symm
/-- Membership in the actual prime bin matches the common original
equal-log grid, including the strict left and closed right endpoint. -/
theorem actual_bin_iff {w δ:ℝ} (hw:1<w) (i:ℕ) (p:ℕ):
    p ∈ actualBin w (lower w (w^δ) i) (upper w (w^δ) i) ↔ p.Prime ∧ MorningEqualLogBins170.edge w δ i<(p:ℝ) ∧
      (p:ℝ) ≤ MorningEqualLogBins170.edge w δ (i+1) := by
  classical
  have hw0:=zero_lt_one.trans hw
  have hv:=Real.log_pos hw
  let a:=lower w (w^δ) i
  let b:=upper w (w^δ) i
  have ha:w^a=MorningEqualLogBins170.edge w δ i:=edge_exponent hw i
  have hb:w^b=MorningEqualLogBins170.edge w δ (i+1):=edge_exponent hw (i+1)
  rw [←ha,←hb]
  change p ∈ actualBin w a b ↔ _
  constructor
  · intro h
    obtain ⟨hmem,hguard⟩:=mem_filter.mp h
    have hp:Nat.Prime p:=(Nat.mem_primesLE.mp hmem).2
    have hpos:0<(p:ℝ):=by exact_mod_cast hp.pos
    change a<Real.log (p:ℝ)/Real.log w ∧ Real.log (p:ℝ)/Real.log w ≤ b at hguard
    refine ⟨hp,?_,?_⟩
    · apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hw0 _) hpos).mp
      rw [Real.log_rpow hw0]
      nlinarith [(lt_div_iff₀ hv).mp hguard.1]
    · apply (Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hw0 _)).mp
      rw [Real.log_rpow hw0]
      nlinarith [(div_le_iff₀ hv).mp hguard.2]
  · rintro ⟨hp,hl,hu⟩
    have hpos:0<(p:ℝ):=by exact_mod_cast hp.pos
    apply mem_filter.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hu,hp⟩,?_⟩
    change a<Real.log (p:ℝ)/Real.log w ∧ Real.log (p:ℝ)/Real.log w ≤ b
    have hl':=Real.log_lt_log (Real.rpow_pos_of_pos hw0 _) hl
    have hu':=Real.log_le_log hpos hu
    rw [Real.log_rpow hw0] at hl' hu'
    exact ⟨(lt_div_iff₀ hv).mpr (by nlinarith),(div_le_iff₀ hv).mpr (by nlinarith)⟩
end
end DotJac20261227.Eq1908GridAlignment







