import DotJac20261227.Eq232IndependentDensity

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1946RelativeMoments
noncomputable section
set_option maxHeartbeats 5000000

/-- A genuine finite positive measure, not assumed to have mass exactly one. -/
def integ {Ω : Type*} (S : Finset Ω) (ν X : Ω→ℝ) := ∑ω∈S,ν ω*X ω

def massEvent {Ω : Type*} (S : Finset Ω) (ν : Ω→ℝ) (E : Ω→Prop) : ℝ := by
  classical
  exact integ S ν (fun ω=>if E ω then 1 else 0)

def obs {Ω U : Type*} (G : Finset U) (c : U→ℝ) (E : U→Ω→Prop) (ω : Ω) : ℝ := by
  classical
  exact ∑u∈G,if E u ω then c u else 0

/-- Expand an arbitrary moment of the weighted nonnegative observable
into joint events; repeated or overlapping coordinates retained exactly. -/
theorem power_expansion {Ω U : Type*} (S : Finset Ω) (ν : Ω→ℝ) (G : Finset U)
    (c : U→ℝ) (E : U→Ω→Prop) (k : ℕ) :
    integ S ν (fun ω=>obs G c E ω ^ k) =
      ∑f∈Fintype.piFinset (fun _ : Fin k=>G),(∏i,c (f i))*massEvent S ν (fun ω=>∀i,E (f i) ω) := by
  classical
  let T:=Fintype.piFinset (fun _ : Fin k=>G)
  have hx (ω : Ω) : obs G c E ω ^ k = ∑f∈T,(∏i,c (f i))*(if ∀i,E (f i) ω then (1:ℝ) else 0) := by
    unfold obs
    have h:=Finset.prod_univ_sum (fun _ : Fin k=>G) (fun _ u=>if E u ω then c u else 0)
    simp only [prod_const,card_univ,Fintype.card_fin] at h
    rw [h]
    apply sum_congr rfl
    intro f _
    by_cases hf : ∀i,E (f i) ω
    · rw [ite_eq_left hf,mul_one]
      apply prod_congr rfl
      intro i _
      rw [ite_eq_left (hf i)]
    · rw [ite_eq_right hf,mul_zero]
      push Not at hf
      obtain ⟨i,hi⟩:=hf
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  unfold massEvent integ
  simp_rw [hx,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro ω _
  ring

/-- (1946): per-joint-event relative error transfers to any nonnegative
moment, including the varying high-order moment. No independence of
row tests is required. -/
theorem relative_power {Ω U : Type*} (S : Finset Ω) (ν u : Ω→ℝ) (G : Finset U)
    (c : U→ℝ) (E : U→Ω→Prop) (k : ℕ) (ε : ℝ) (hc : ∀i∈G,0≤c i)
    (ha : ∀f∈Fintype.piFinset (fun _ : Fin k=>G),
      |massEvent S ν (fun ω=>∀i,E (f i) ω)-massEvent S u (fun ω=>∀i,E (f i) ω)|≤
        ε*massEvent S u (fun ω=>∀i,E (f i) ω)) :
    |integ S ν (fun ω=>obs G c E ω ^ k)-integ S u (fun ω=>obs G c E ω ^ k)|≤
      ε*integ S u (fun ω=>obs G c E ω ^ k) := by
  classical
  rw [power_expansion S ν G c E k,power_expansion S u G c E k,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro f hf
  have hp : 0≤∏i,c (f i) := prod_nonneg (fun i _=>hc _ (Fintype.mem_piFinset.mp hf i))
  rw [←mul_sub,abs_mul,abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (ha f hf) hp).trans_eq (by ring)

/-- Central variance is the cancellation of three moments. If the
approximate measure need not have mass one, retaining the zeroth-moment
error gives exactly the 4 ε a² contribution, not a false relative error
claim for a signed expansion. -/
theorem central_transfer {Ω : Type*} (S : Finset Ω) (ν u W : Ω→ℝ) (a ε : ℝ)
    (ha : 0≤a) (_he : 0≤ε) (hu : integ S u (fun _=>1)=1)
    (hmean : integ S u W=a)
    (h0 : |integ S ν (fun _=>1)-1|≤ε)
    (h1 : |integ S ν W-a|≤ε*a)
    (h2 : |integ S ν (fun ω=>W ω^2)-integ S u (fun ω=>W ω^2)|≤
      ε*integ S u (fun ω=>W ω^2)) :
    integ S ν (fun ω=>(W ω-a)^2) ≤
      (1+ε)*integ S u (fun ω=>(W ω-a)^2)+4*ε*a^2 := by
  have expand (ρ : Ω→ℝ) : integ S ρ (fun ω=>(W ω-a)^2)=
      integ S ρ (fun ω=>W ω^2)-2*a*integ S ρ W+a^2*integ S ρ (fun _=>1) := by
    unfold integ
    simp_rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro ω _
    ring
  rw [expand ν,expand u,hu,hmean]
  have h0' := mul_le_mul_of_nonneg_left (abs_le.mp h0).2 (sq_nonneg a)
  have h1' := mul_le_mul_of_nonneg_left (abs_le.mp h1).1 (show 0≤2*a by positivity)
  have h2' := (abs_le.mp h2).2
  nlinarith only [h0',h1',h2']

/-- Literal (1946) scale after (1939) and (1931). A fixed 1000th
exponential error is sufficient despite the moving number of columns. -/
theorem scale (v M a V V' : ℝ) (hv : 0≤v) (_hM : 0≤M) (ha : 0≤a)
    (hma : a≤M*Real.exp (16*v)) (hV : V≤M^2*Real.exp (-1000*v))
    (hV' : V'≤(1+Real.exp (-1000*v))*V+4*Real.exp (-1000*v)*a^2) :
    V'≤6*M^2*Real.exp (-968*v) := by
  have he : Real.exp (-1000*v)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp := mul_le_mul_of_nonneg_left hV (show 0≤1+Real.exp (-1000*v) by positivity)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hma 2) (show 0≤4*Real.exp (-1000*v) by positivity)
  calc
    _ ≤ (1+Real.exp (-1000*v))*(M^2*Real.exp (-1000*v)) +
          4*Real.exp (-1000*v)*(M*Real.exp (16*v))^2 := by linarith only [hV',hp,hq]
    _ ≤ 2*(M^2*Real.exp (-1000*v))+4*Real.exp (-1000*v)*(M*Real.exp (16*v))^2 := by
      have h:=mul_le_mul_of_nonneg_right (show 1+Real.exp (-1000*v)≤2 by linarith) (show 0≤M^2*Real.exp (-1000*v) by positivity)
      linarith only [h]
    _ = 2*M^2*Real.exp (-1000*v)+4*M^2*Real.exp (-968*v) := by
      rw [mul_pow,←Real.exp_nat_mul]
      rw [show Real.exp (-968*v)=Real.exp (-1000*v)*Real.exp (2*(16*v)) by rw [←Real.exp_add];congr 1;ring]
      norm_num;ring
    _ ≤ _ := by
      have h:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -1000*v≤-968*v by linarith)) (show 0≤2*M^2 by positivity)
      linarith only [h]

end
end DotJac20261227.Eq1946RelativeMoments
#print axioms DotJac20261227.Eq1946RelativeMoments.power_expansion
#print axioms DotJac20261227.Eq1946RelativeMoments.relative_power
#print axioms DotJac20261227.Eq1946RelativeMoments.central_transfer
#print axioms DotJac20261227.Eq1946RelativeMoments.scale