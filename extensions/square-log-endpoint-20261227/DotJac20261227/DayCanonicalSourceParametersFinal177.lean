import DotJac20261227.DayCriticalDecimal
import DotJac20261227.DayCanonicalEndpoint170

open Real
namespace DotJac20261227.DayCanonicalSourceParametersFinal177
open JacobsthalQueue.FinalBridge226
noncomputable section

/-- The exact rational decimal used in the stated theorem lies strictly
below the actual invariant-drift critical constant. Every requested
positive coefficient below it admits the original choices λ,δ and
the three actual stopping bands. -/
theorem source_scale_choice {c:ℝ} (hc : 0<c) (hc' : c<1.4994651597155250443) :
    ∃ d lam δ α₁ α₂ α₃ : ℝ,
      c<d ∧ d<lam ∧ lam<Cstar ∧ 0<δ ∧ δ<α₁ ∧ α₁<α₂ ∧ α₂<α₃ ∧ α₃<1 ∧
      (1/(2*Cstar))*lam<δ-δ^2/2 := by
  have hC : (1.4994651597155250443:ℝ)<Cstar :=
    DotJac20261227.DayCriticalDecimal.critical_decimal_interval.1
  have hcC : c<Cstar:=hc'.trans hC
  have hC0 : 0<Cstar:=hc.trans hcC
  let d:ℝ:=c+(Cstar-c)/3
  let lam:ℝ:=c+2*(Cstar-c)/3
  have hcd : c<d := by dsimp [d]; linarith
  have hdl : d<lam := by dsimp [d,lam]; linarith
  have hlC : lam<Cstar := by dsimp [lam]; linarith
  have hl : 0<lam := hc.trans (hcd.trans hdl)
  let t:ℝ:=(1/(2*Cstar))*lam
  have ht : 0<t := by dsimp [t]; positivity
  have ht' : t<1/2 := by
    dsimp [t]
    rw [one_div,mul_comm,←div_eq_mul_inv]
    apply (div_lt_iff₀ (show 0<2*Cstar by positivity)).mpr
    linarith
  let ε:ℝ:=1/2-t
  let δ:ℝ:=1-ε
  have hε : 0<ε := by dsimp [ε]; linarith
  have hε' : ε<1/2 := by dsimp [ε]; linarith
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hδ' : δ<1 := by dsimp [δ]; linarith
  let α₁:ℝ:=δ+(1-δ)/4
  let α₂:ℝ:=δ+2*(1-δ)/4
  let α₃:ℝ:=δ+3*(1-δ)/4
  refine ⟨d,lam,δ,α₁,α₂,α₃,hcd,hdl,hlC,hδ,?_,?_,?_,?_,?_⟩
  · dsimp [α₁]; linarith
  · dsimp [α₁,α₂]; linarith
  · dsimp [α₂,α₃]; linarith
  · dsimp [α₃]; linarith
  · change t<δ-δ^2/2
    have hid : t=1/2-ε := by dsimp [ε]; ring
    rw [hid]
    dsimp only [δ]
    nlinarith only [mul_pos hε (show 0<2-ε by linarith)]

end
end DotJac20261227.DayCanonicalSourceParametersFinal177