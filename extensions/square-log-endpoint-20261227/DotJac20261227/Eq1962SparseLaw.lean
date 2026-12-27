import DotJac20261227.Eq1962SparsePrimeBin
import DotJac20261227.Eq1962SparseAffine

open Filter Finset OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosVarianceLargeMap OAI.Erdos970.ErdosVarianceSmallModel
open OAI.Erdos970.ErdosInversePrimeBin OAI.Erdos970.ErdosVarianceLargeCount
open DotJac20261227.Eq1962SparsePattern DotJac20261227.Eq1962SparseAffine
open DotJac20261227.Eq1962SparsePrimeBin

namespace DotJac20261227.Eq1962SparseLaw

noncomputable def fromForbidden {T0 T1 : ℕ} (h0 : 0<T0) (h1 : 0<T1)
    (beta : ZMod T0) (delta : ZMod T1) (q uH : (ZMod T1)ˣ)
    (A : Finset (ZMod T0 × ZMod T1)) : Finset Pattern := by
  letI : NeZero T0 := ⟨h0.ne'⟩
  letI : NeZero T1 := ⟨h1.ne'⟩
  exact testedPatterns beta delta q uH A

/-- Normalized, summed and pushed forward through the exact (1959) affine test.
Only the independent forbidden-assignment probability bound (Lemma 232), besides
the listed source geometry, is needed for this branch's little-o conclusion. -/
theorem original_test_negligible (L D ε : ℝ) (hD : 0≤D) (hε : 0<ε) :
    ∃ R0 : ℝ, 1 < R0 ∧ ∀ᶠ v : ℝ in atTop,
      ∀ R xi Z : ℝ, R0 ≤ R → 0<xi → xi≤1 →
      Real.exp v/(100000*v^2) ≤ Real.log R → 1/(4*(Real.exp v)^20) ≤ xi →
      2≤Z → Real.log Z ≤ Real.exp v/v^5 →
      ∀ H T0 T1 : ℕ, 2≤H → ∀ (h0 : 0<T0) (h1 : 0<T1), Squarefree T0 →
      (∀ t : ℕ,t.Prime → t∣T0 → t∣H) → T1.Coprime (H*T0) →
      R^((4:ℝ)/5) ≤ (H:ℝ) → (H:ℝ) ≤ R*Z^10 →
      Real.log ((T0*T1:ℕ):ℝ) ≤ L*Real.exp v/v^10 →
      ∀ C0 : ℤ, Int.gcd C0 (H:ℤ)=1 → max (H:ℝ) (|(C0:ℝ)|/R)/(H:ℝ)≤Z^12 →
      ∀ (hP : ∀ p ∈ primeBin R xi, p.Prime) (beta : ZMod T0) (delta : ZMod T1) (q uH : (ZMod T1)ˣ)
        (A : Finset (ZMod T0 × ZMod T1)),
      (A.card:ℝ)/((T0:ℝ)*(T1:ℝ)) ≤ D/(Real.exp v)^500 →
      ((event R xi H T0 T1 C0 hP (fromForbidden h0 h1 beta delta q uH A)).card:ℝ)/((primeBin R xi).card:ℝ)
        ≤ ε/(Real.exp v)^150 := by
  obtain ⟨B,hB,h⟩ := sparse_transfer_negligible L D ε hD hε
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with v he
  intro R xi Z hR hxi hxi1 hlog hhxi hZ hzlog H T0 T1 hH hT hT1 hsf hs hcop hHlo hHhi hm
    C0 hC0 hheight hP beta delta q uH A ha
  let : NeZero T0 := ⟨hT.ne'⟩
  let : NeZero T1 := ⟨hT1.ne'⟩
  apply he R xi Z hR hxi hxi1 hlog hhxi hZ hzlog H T0 T1 hH hT hT1 hsf hs hcop hHlo hHhi hm
    C0 hC0 hheight hP (testedPatterns beta delta q uH A) (tested_subset _ _ _ _ _)
  rw [tested_fraction]
  exact ha

#print axioms original_test_negligible
end DotJac20261227.Eq1962SparseLaw