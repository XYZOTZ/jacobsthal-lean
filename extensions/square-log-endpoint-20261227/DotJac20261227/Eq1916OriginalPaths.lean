import DotJac20261227.Eq1916OriginalLabels
import DotJac20261227.Eq1916MeshBudget

namespace DotJac20261227.Eq1916OriginalPaths
open Set Filter Finset
open Eq1908OriginalGrid Eq1916OriginalLabels Eq1916LabelFlow
open scoped Topology BigOperators
noncomputable section

theorem geometry {w D R K lo hi:ℝ} (hw:500 ≤ w) (hv:1 ≤ Real.log w)
    (hg:w^(-20:ℝ) ≤ w-D*Real.log w) (hD:1 ≤ D)
    {n:ℕ} (hn:n ≤ ⌈100*Real.log w⌉₊) {e:Bool} {u:Word w D n}
    (hu:u ∈ missedLabels w D R (w^(-10:ℝ)) K lo hi e n)
    (x:Fin n → ℝ) (hx:∀i,x i ∈ Ioc (repr u i) (upper w D (u i))) :
    (∀i:Fin n,parityAt e i.val=false → 3*x i ≤ radius (before n i.val) R (w^(-8:ℝ)) x) ∧
    radius (before n n) R (w^(-8:ℝ)) x ≤ K+w^(-8:ℝ) ∧
    (∀i:Fin n,0<lo → parityAt e (i.val+1)=true → ¬(2*lo ≤ x i ∧ x i ≤ hi/2 ∧
        209/100 ≤ radius (before n (i.val+1)) R (w^(-8:ℝ)) x/x i ∧
        radius (before n (i.val+1)) R (w^(-8:ℝ)) x/x i ≤ 213/100)) := by
  obtain ⟨_,hod,hterm,hmiss⟩:=
    (Finset.mem_filter.mp hu).2
  have hw':1<w:=by linarith
  have hw0:=zero_lt_one.trans hw'
  let Δ:=w^(-20:ℝ)/Real.log w
  let Γ:=w^(-10:ℝ)
  let shift:=w^(-8:ℝ)
  have hΔ:0 ≤ Δ:=div_nonneg (Real.rpow_pos_of_pos hw0 _).le (by linarith)
  have hΓ:0 ≤ Γ:=(Real.rpow_pos_of_pos hw0 _).le
  obtain ⟨hbudget,hshift,hwidth⟩:=Eq1916MeshBudget.budget hw hv hΔ le_rfl hn
  have hpt (j:Fin n) : repr u j ≤ x j ∧ x j ≤ repr u j+Δ := by
    have hCell:=cells_fit hw' hg (u j)
    have hDelt:= (le_div_iff₀ (show 0<Real.log w by linarith)).mpr hCell.2.2.2.1
    refine ⟨(hx j).1.le,?_⟩
    change x j ≤ lower w D (u j) + w^(-20:ℝ)/Real.log w
    linarith [(hx j).2]
  have hcard (j:ℕ) : ((before n j).card:ℝ) ≤ n := by
    exact_mod_cast (show (before n j).card ≤ n by simpa using (Finset.card_le_univ (before n j)))
  have hsafe (j:ℕ) : ((before n j).card:ℝ)*(Γ+Δ)+3*Δ+Γ/2 ≤ shift := by
    have hmul:=mul_le_mul_of_nonneg_right (hcard j) (add_nonneg hΓ hΔ)
    change (n:ℝ)*(Γ+Δ)+3*Δ+Γ/2 ≤ shift at hbudget
    linarith
  have hsafe' (j:ℕ) : ((before n j).card:ℝ)*(Γ+Δ) ≤ shift := by linarith [hsafe j]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact odd_admission (before n i.val) R shift Γ Δ (repr u i) (x i) (repr u) x
      hΓ (fun j _=>hpt j) (hpt i).2 (hsafe i.val) (hod i hi)
  · have hS:=(prefix_sandwich (before n n) R shift Γ Δ (repr u) x hΓ (fun j _=>hpt j)).2
    change labelRadius (before n n) R Γ (repr u) ≤ K at hterm
    linarith
  · intro i hlo hi ⟨hx0,hx1,hl,hh⟩
    have h1 : 1 ≤ x i := (hD.trans (cells_fit hw' hg (u i)).1).trans (hx i).1.le
    have hj : i ∈ before n (i.val+1):=by simp [before]
    obtain ⟨h0,h1',h2,h3⟩:=genuine_to_discrete_label (before n (i.val+1)) R shift Γ Δ
      (repr u) x i hj hΓ (fun j _=>hpt j) (hsafe' _) (by linarith : shift ≤ x i/100)
      (by linarith : Δ ≤ x i/100) hlo hx0 hx1 hl hh
    exact hmiss i ⟨hi,h0,h1',h2,h3⟩
end
end DotJac20261227.Eq1916OriginalPaths



