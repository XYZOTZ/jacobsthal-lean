import DotJac20261227.DayScheduledOuter170
import DotJac20261227.DayRootAssembly170
import DotJac20261227.DayUpper170

open Real Finset JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean BuchstabBridge LinearSieveFunctions
open scoped BigOperators
namespace DotJac20261227.DayGenuineRoot170
open DotJac20261227.DayActualMesh170 DotJac20261227.DayOuter1893 DotJac20261227.DayOuterModel170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayFirstStop170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.DayRootAssembly170 DotJac20261227.DayRoot170
noncomputable section

def initial (Y : ℕ) (lam z : ℝ) := log (Y:ℝ)/log (log z)+lam*log (log z)

theorem endpoint_product (t : ℝ) : productV (Nat.primesLE ⌊t⌋₊)=V t := rfl

/-- The finite tree's true root ordinate is exactly the one used by the
analytic lower transfer, including the negative sign of f₀ immediately
below a critical ratio of two. -/
theorem ref_root (Y : ℕ) (u : ℕ) (lam z w₀ Γ : ℝ) (l : ℕ→ℝ) (huz : u≤⌊z⌋₊)
    (hv : log (log z)≠0) (hr : rootRatio lam (fun _=> Y) z≤4) :
    ref ((Y:ℝ)*V w₀) E (log (log z)) (endpointBeta z w₀) u.primesLE
      (param (initial Y lam z) Γ l) ∅ (outer u ⌊z⌋₊) true =
      (Y:ℝ)*V z*lowerReference (rootRatio lam (fun _=> Y) z) := by
  let rr := rootRatio lam (fun _=> Y) z
  have hrat : initial Y lam z / beta E (log (log z)) (Nat.primesLE ⌊z⌋₊)=rr := rfl
  change mass ((Y:ℝ)*V w₀) ∅ * C (endpointBeta z w₀) extendedEven
    (param (initial Y lam z) Γ l ∅ (outer u ⌊z⌋₊) true) (beta E (log (log z)) (u.primesLE∪outer u ⌊z⌋₊)) = _
  simp only [mass,prod_empty,div_one,param,sum_empty,sub_zero,cover huz,C,hrat]
  rw [even_formula (show rr≤4 from hr)]
  calc
    _ = rootComparison Y lam z w₀ := by
      unfold rootComparison lowerReference
      change _= (Y:ℝ)*V w₀ * (endpointBeta z w₀/endpointBeta z z*(2*E*log (rr-1)/rr))
      change (Y:ℝ)*V w₀*(endpointBeta z w₀*(2*E*log (rr-1)/rr/endpointBeta z z))=_
      ring
    _ = _ := rootComparison_exact Y lam z w₀ hv

/-- The finite-tree root domain follows at actual growing Y; it is not
an additional global distributional estimate. -/
theorem eventual_root_band {Y : ℝ→ℕ} (hy : Growth Y) (lam : ℝ) :
    ∀ᶠ z : ℝ in Filter.atTop,
      beta E (log (log z)) (Nat.primesLE ⌊z⌋₊)< initial (Y z) lam z ∧
      rootRatio lam Y z≤4 := by
  have h := DotJac20261227.DayUpper170.root_tends_two hy lam
  filter_upwards [h.eventually_const_lt (by norm_num : (1:ℝ)<2),
    h.eventually_lt_const (by norm_num : (2:ℝ)<4),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with z h1 h4 hv
  have hpos : 0< beta E (log (log z)) (Nat.primesLE ⌊z⌋₊) :=
    one_div_pos.mpr (mul_pos (mul_pos E_pos hv) (true_product_pos z))
  exact ⟨(one_lt_div hpos).mp h1,h4.le⟩

/-- Put the actual finite first-stop evaluation into (1898). The two
remaining inputs are *its own* computed stop sum and aggregate raw loss;
there is no arbitrary tree, assumed root equality, or signed-row recursion. -/
theorem genuine_lower (Y : ℕ) (u : ℕ) (lam z w₀ Γ : ℝ) (l : ℕ→ℝ) (stop : Stop) (A : ℕ→ℕ)
    (L : ℝ) (hY : 0<(Y:ℝ)) (hv : 0< log (log z)) (huz : u≤⌊z⌋₊)
    (hroot : beta E (log (log z)) (Nat.primesLE ⌊z⌋₊)< initial Y lam z)
    (hband : rootRatio lam (fun _=> Y) z≤4)
    (cells : Cells E (log (log z)) Γ l u.primesLE (outer u ⌊z⌋₊)) :
    let M := (Y:ℝ)*V w₀
    let v := log (log z)
    let κ := endpointBeta z w₀
    let all := outer u ⌊z⌋₊
    let R := param (initial Y lam z) Γ l
    let r := ref M E v κ u.primesLE R
    let b := baseRef M E v κ u.primesLE R
    let score := eval Y u.primesLE (fun p=>(A p:ℤ)) r b stop (keep (initial Y lam z) Γ l) all.card ∅ all true
    0≤ score.1 → score.2≤ M*L →
    V z*lowerReference (rootRatio lam (fun _=> Y) z)-V w₀*L≤(N Y z A:ℝ)/Y := by
  let all := outer u ⌊z⌋₊
  have hc : u.primesLE∪all=Nat.primesLE ⌊z⌋₊ := cover huz
  have hk : 0≤ endpointBeta z w₀ := (one_div_pos.mpr (mul_pos (mul_pos E_pos hv) (true_product_pos w₀))).le
  have hb := scheduled_bound Y u.primesLE all (fun p=>(A p:ℤ)) _ E (log (log z)) (endpointBeta z w₀)
    (initial Y lam z) Γ l stop (mul_pos hY (true_product_pos w₀)) E_pos hv hk (separate _ _)
    (fun p hp=>(Nat.mem_primesLE.mp (hc ▸ hp)).2) (hc ▸ hroot) cells
  dsimp only at hb ⊢
  rw [root_is_true_count Y z u.primesLE all A hc,ref_root Y u lam z w₀ Γ l huz hv.ne' hband] at hb
  intro hstop hloss
  apply (le_div_iff₀ hY).mpr
  linarith only [hb,hstop,hloss]

end
end DotJac20261227.DayGenuineRoot170