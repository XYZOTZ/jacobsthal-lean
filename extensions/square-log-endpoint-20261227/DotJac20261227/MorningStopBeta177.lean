import DotJac20261227.StrictPrimeProductUpper177
import DotJac20261227.SelbergAsymptotic177

namespace DotJac20261227.MorningStopBeta177
open OddPrimeProduct177 StrictPrimeProductUpper177 SelbergAsymptotic177
noncomputable section

def betaMinus (v : ℝ) (P : ℕ) := 1/(Real.exp Real.eulerMascheroniConstant*v*primeBase P)

/-- The two different manuscript denominators do not get identified by
definition: compare R/β⁻(P) with the label stop inequalities via strict
Mertens at the actual last prime P. -/
theorem eventual_true_stop_ratio :
    ∃ P₀:ℝ, 2≤P₀ ∧ ∀ (P : ℕ) (v l R : ℝ),
    P₀≤(P:ℝ) → P.Prime → 1≤v → 100≤l →
    v*l≤Real.log (P:ℝ) → Real.log (P:ℝ)≤v*l+1 →
    (206/100:ℝ)*l≤R → R≤(216/100:ℝ)*l →
    2≤R/betaMinus v P ∧ R/betaMinus v P≤217/100 := by
  obtain ⟨P₁,h₁,L⟩ := strict_product_lower (δ:=1/1000) (by norm_num) (by norm_num)
  obtain ⟨P₂,_,U⟩ := strict_product_upper (δ:=1/1000) (by norm_num)
  refine ⟨max P₁ P₂,h₁.trans (le_max_left _ _),?_⟩
  intro P v l R hP hp hv hl hlogL hlogU hRlo hRhi
  let z := Real.exp Real.eulerMascheroniConstant*(primeBase P*Real.log (P:ℝ))
  have hvl : 100≤v*l := by nlinarith only [hl,mul_le_mul_of_nonneg_right hv (by linarith : 0≤l)]
  have hlog : 0<Real.log (P:ℝ) := by linarith
  have hv' : 0≤v := by linarith
  have hγ := Real.exp_pos Real.eulerMascheroniConstant
  have hV := (primeBase_pos P).le
  have hLo := (div_le_iff₀ hlog).mp (L P ((le_max_left _ _).trans hP))
  have hHi := (le_div_iff₀ hlog).mp (U P ((le_max_right _ _).trans hP) hp)
  have mulInv (c : ℝ) : Real.exp Real.eulerMascheroniConstant*(c*Real.exp (-Real.eulerMascheroniConstant))=c := by
    rw [Real.exp_neg]; field_simp
  have zl : (999/1000:ℝ)≤z := by
    have h:=mul_le_mul_of_nonneg_left hLo hγ.le
    rw [mulInv] at h
    dsimp [z]; norm_num at h ⊢; exact h
  have zu : z≤(1001/1000:ℝ) := by
    have h:=mul_le_mul_of_nonneg_left hHi hγ.le
    rw [mulInv] at h
    dsimp [z]; norm_num at h ⊢; exact h
  have rl : (203/100:ℝ)≤R*v/Real.log (P:ℝ) := by
    apply (le_div_iff₀ hlog).2
    nlinarith only [mul_le_mul_of_nonneg_right hRlo hv',hlogU,hvl]
  have ru : R*v/Real.log (P:ℝ)≤(216/100:ℝ) := by
    apply (div_le_iff₀ hlog).2
    nlinarith only [mul_le_mul_of_nonneg_right hRhi hv',hlogL]
  have eq : R/betaMinus v P=z*(R*v/Real.log (P:ℝ)) := by
    dsimp [betaMinus,z]; rw [div_div_eq_mul_div,div_one]; field_simp
  rw [eq]
  constructor
  · exact le_trans (by norm_num : (2:ℝ)≤999/1000*(203/100)) (mul_le_mul zl rl (by norm_num) (by linarith))
  · exact le_trans (mul_le_mul zu ru (by linarith) (by norm_num)) (by norm_num)

/-- Exact source identity M_d C_e = J V(P⁻) f(R/β⁻) using
κ=1/(e^γ v V(w₀)), M_d=J V(w₀). -/
theorem true_reference_identity (P : ℕ) (v R V₀ J : ℝ) (f : ℝ→ℝ) (hv : 0<v) (hV₀ : 0<V₀) :
    (J*V₀)*((1/(Real.exp Real.eulerMascheroniConstant*v*V₀))/betaMinus v P*f (R/betaMinus v P))
      = (primeBase P*J)*f (R/betaMinus v P) := by
  unfold betaMinus
  field_simp

#print axioms eventual_true_stop_ratio
#print axioms true_reference_identity
end
end DotJac20261227.MorningStopBeta177
