import DotJac20261227.Eq1946RowEvents

open Finset
open scoped BigOperators
namespace DotJac20261227.Eq1946ActualRelative
noncomputable section
open DotJac20261227.Eq1946RelativeMoments DotJac20261227.Eq1946RowEvents
open DotJac20261227.Eq1939SourceVariance DotJac20261227.Eq232IndependentDensity
open DotJac20261227.Eq1944Integrated DotJac20261227.Eq232ActualH
open JacobsthalQueue.ColumnJointMoments JacobsthalQueue.ColumnExpectation
set_option maxHeartbeats 8000000

variable {P : Type*} [Fintype P] [LinearOrder P]

abbrev Ω (A : Finset ℕ) (q : P→ℕ) := Eq1939SourceVariance.Small A × (∀p,Fin (q p))

def classEvent (J : ℕ) (A : Finset ℕ) (q : P→ℕ) (X : Finset ℕ) (C : Finset P)
    (fix : ∀p,Fin (q p)) (ω : Ω A q) : Prop :=
    (∀j∈X,j∈survivorCount J A ω.1) ∧ ∀p∈C,ω.2 p=fix p

def classApprox (J : ℕ) (A : Finset ℕ) (q : P→ℕ) (ν u : Ω A q→ℝ) (K : ℕ) (ε : ℝ) : Prop :=
  ∀ (X : Finset ℕ) (C : Finset P),X.card≤2 → C.card≤K → ∀fix : ∀p,Fin (q p),
      |massEvent (pop A q) ν (classEvent J A q X C fix)-massEvent (pop A q) u (classEvent J A q X C fix)|≤
      ε*massEvent (pop A q) u (classEvent J A q X C fix)

/-- An impossible conjunction has zero mass even for a nonnormalized
finite measure. -/
theorem empty_event {U : Type*} (S : Finset U) (ρ : U→ℝ) (E : U→Prop) (h : ∀ω,¬E ω) :
    massEvent S ρ E=0 := by
  classical
  unfold massEvent integ
  simp [h]

/-- Actual W moments of order 0,1,2 inherit relative error using only the
joint events in §175.3. No comparison of singleton full assignments. -/
theorem actual_W_relative {G : ℕ} (D : Columns (P:=P) G) (J : ℕ) (A : Finset ℕ)
    (q : P→ℕ) (Δ : P→ℝ) (ν u : Ω A q→ℝ) (K k : ℕ) (ε : ℝ)
    (hΔ : ∀p,0≤Δ p) (hk : k≤2) (hK : k*D.depth≤K) (h : classApprox J A q ν u K ε) :
    |integ (pop A q) ν (fun ω=>Wobs D J A q Δ ω^k)-integ (pop A q) u (fun ω=>Wobs D J A q Δ ω^k)|≤
      ε*integ (pop A q) u (fun ω=>Wobs D J A q Δ ω^k) := by
  classical
  simp_rw [W_as_rows]
  apply relative_power _ _ _ _ _ _ _ _ (fun f _=>prod_nonneg (fun p _=>hΔ p))
  intro f _
  rcases joint_class (survivorCount J A) q f with hz|⟨X,C,fix,hX,hC,hh⟩
  · rw [empty_event _ _ _ hz,empty_event _ _ _ hz]
    simp
  · have he : (fun ω=>∀i,rowEvent (survivorCount J A) q (f i) ω)=classEvent J A q X C fix := by
      funext ω
      exact propext (hh ω)
    rw [he]
    exact h X C (hX.trans hk) (hC.trans hK) fix

/-- Actual high H moment requires only the large-prime part of the same
joint probability comparison: its J,t,b range is deterministic and all
small-prime restrictions are absent. -/
theorem actual_H_relative {G : ℕ} (Y : HTest (P:=P) G) (J : ℕ) (A : Finset ℕ)
    (q : P→ℕ) (Δ : P→ℝ) (ν u : Ω A q→ℝ) (K k : ℕ) (ε : ℝ)
    (hΔ : ∀p,0≤Δ p) (he : 0≤Y.extra) (hK : k*Y.D.depth≤K) (h : classApprox J A q ν u K ε) :
    |integ (pop A q) ν (fun ω=>Hobs Y J A q Δ ω^k)-integ (pop A q) u (fun ω=>Hobs Y J A q Δ ω^k)|≤
      ε*integ (pop A q) u (fun ω=>Hobs Y J A q Δ ω^k) := by
  classical
  simp_rw [H_as_rows]
  apply relative_power _ _ _ _ _ _ _ _ (fun f _=>mul_nonneg he (prod_nonneg (fun p _=>hΔ p)))
  intro f _
  let S:=fun _ : Eq1939SourceVariance.Small A => testedPositions J Y.t Y.b
  rcases joint_class S q f with hz|⟨X,C,fix,_hX,hC,hh⟩
  · rw [empty_event _ _ _ hz,empty_event _ _ _ hz]
    simp
  · by_cases hx : ∀j∈X,j∈testedPositions J Y.t Y.b
    · have heq : (fun ω=>∀i,rowEvent S q (f i) ω)=classEvent J A q ∅ C fix := by
        funext ω
        apply propext
        rw [hh ω]
        unfold classEvent
        constructor
        · intro hω; exact ⟨fun _ hj=>by simp at hj,hω.2⟩
        · intro hω; exact ⟨hx,hω.2⟩
      rw [heq]
      exact h ∅ C (by simp) (hC.trans hK) fix
    · have hz : ∀ω,¬∀i,rowEvent S q (f i) ω := by
        intro ω hw
        exact hx ((hh ω).mp hw).1
      rw [empty_event _ _ _ hz,empty_event _ _ _ hz]
      simp

end
end DotJac20261227.Eq1946ActualRelative
#print axioms DotJac20261227.Eq1946ActualRelative.actual_W_relative
#print axioms DotJac20261227.Eq1946ActualRelative.actual_H_relative