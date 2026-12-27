import DotJac20261227.Eq1911InnerGrid
import DotJac20261227.Eq1916MeshBudget

namespace DotJac20261227.Eq1911InnerGeometry
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators Topology
open OAI.Erdos970.NumberTheoryLean
open FinitePathMeasures FinitePathGeometry ArrivalKernelGeometry
open Eq1916WordRows Eq1916DiscreteHarmonic Eq1916LabelFlow Eq1911InnerGrid
noncomputable section

/-- Converting actual lower representatives to a full legal harmonic rectangle
requires only the original width, parity, and finite discrete budget. The
cumulative shift is proved to absorb all endpoint errors, independent of the
upper cutoff. This is equally valid for the re-expanded lower grid v^4. -/
theorem legal_from_discrete {w R D K:ℝ} (hw:500≤w) (hv:1≤Real.log w)
    {n:ℕ} (hn:n≤⌈100*Real.log w⌉₊) (s:State) (a b:Fin n→ℝ)
    (hlo:∀i,D≤a i) (hab:∀i,a i≤b i) (hwid:∀i,b i-a i≤w^(-20:ℝ)/Real.log w)
    (hfirst:pad b 0 ≤ currentExponent (Real.log (R+w^(-8:ℝ))) (s,0))
    (horder:∀j,j+1<n→pad b (j+1)≤pad a j)
    (hkeep:∀j<n,bitAt (bit s) j=false → 3*pad a j-w^(-10:ℝ)/2 ≤
      labelRadius (range j) R (w^(-10:ℝ)) (pad a))
    (hterm:labelRadius (range n) R (w^(-10:ℝ)) (pad a)≤K) :
    LegalBox s (R+w^(-8:ℝ)) D (K+w^(-8:ℝ)) a b := by
  let Δ:=w^(-20:ℝ)/Real.log w
  let Γ:=w^(-10:ℝ)
  let sh:=w^(-8:ℝ)
  have hw0:0<w:=by linarith
  have hΔ:0≤Δ:=div_nonneg (Real.rpow_pos_of_pos hw0 _).le (by linarith)
  have hΓ:0≤Γ:=(Real.rpow_pos_of_pos hw0 _).le
  obtain ⟨hb,_,_⟩:=Eq1916MeshBudget.budget hw hv hΔ le_rfl hn
  have hcoord (j:ℕ) (hj:j<n):pad a j≤pad b j ∧ pad b j≤pad a j+Δ := by
    let i:Fin n:=⟨j,hj⟩
    change pad a i.1≤pad b i.1 ∧ pad b i.1≤pad a i.1+Δ
    rw [pad_coord,pad_coord]
    exact ⟨hab i,by linarith [hwid i]⟩
  refine ⟨hlo,hab,hfirst,horder,?_,?_⟩
  · intro j hj he
    have hcard:((range j).card:ℝ)≤n:=by rw [card_range]; exact_mod_cast hj.le
    have hsafe:((range j).card:ℝ)*(Γ+Δ)+3*Δ+Γ/2≤ sh := by
      have hm:=mul_le_mul_of_nonneg_right hcard (add_nonneg hΓ hΔ)
      change (n:ℝ)*(Γ+Δ)+3*Δ+Γ/2≤ sh at hb
      linarith
    exact odd_admission (range j) R sh Γ Δ (pad a j) (pad b j) (pad a) (pad b) hΓ
      (fun i hi=>hcoord i ((mem_range.mp hi).trans hj)) (hcoord j hj).2 hsafe (hkeep j hj he)
  · have h:= (prefix_sandwich (range n) R sh Γ Δ (pad a) (pad a) hΓ
      (fun i hi=>⟨le_rfl,by linarith⟩)).2
    change radius (range n) R sh (pad a)-labelRadius (range n) R Γ (pad a)≤ sh at h
    change labelRadius (range n) R Γ (pad a)≤K at hterm
    change radius (range n) R sh (pad a)≤K+sh
    linarith

end
end DotJac20261227.Eq1911InnerGeometry
