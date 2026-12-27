import DotJac20261227.DayOuterTelescope

open Filter Real Finset JacobsthalQueue.FinalBridge226
open scoped Topology
namespace DotJac20261227.DayRootAssembly170
open DotJac20261227.DayOuter1893 DotJac20261227.DayOuterTelescope DotJac20261227.DayRoot170
noncomputable section

theorem true_product_pos (z : ℝ) : 0<V z := by
  unfold V
  apply prod_pos
  intro p hp
  have prime := (Nat.mem_primesLE.mp hp).2
  have h1 : 1<(p:ℝ) := by exact_mod_cast prime.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h1)

def endpointBeta (z t : ℝ) := 1/(E*log (log z)*V t)

/-- M_root C_e(R_root,β(z)), with κ=β(w₀) and M_root=Y V(w₀),
using literal source definitions. (No target inequality is put into it.) -/
def rootComparison (Y : ℕ) (lam z w₀ : ℝ) :=
  (Y:ℝ)*V w₀ * (endpointBeta z w₀/endpointBeta z z *
    lowerReference (rootRatio lam (fun _=>Y) z))

theorem rootComparison_exact (Y : ℕ) (lam z w₀ : ℝ) (hv : log (log z)≠0) :
    rootComparison Y lam z w₀ =
      Y*V z*lowerReference (rootRatio lam (fun _=>Y) z) := by
  unfold rootComparison endpointBeta
  field_simp [E_pos.ne',hv,(true_product_pos w₀).ne',(true_product_pos z).ne']

/-- Lower (1898) for a supplied concrete finite signed tree. The stopping
sum and interior defect are its two index outputs; unlike a localOK premise,
its children are the actual integer rows. This does not construct the
paper's stopping policy or assert its estimates or (1888). -/
theorem lower_1898_from_actual_tree {Y : ℕ} {z lam w₀ L : ℝ} {A : ℕ→ℕ}
    {low Q : Finset ℕ} {r b : Reference} {st ls : ℝ}
    (hY : 0<(Y:ℝ)) (hv : log (log z)≠0) (hcover : low∪Q=Nat.primesLE ⌊z⌋₊)
    (tree : Branch Y low (fun p=>(A p:ℤ)) r b ∅ Q true st ls)
    (hr : r ∅ Q true=rootComparison Y lam z w₀)
    (hst : 0≤ st) (hloss : ls ≤ (Y:ℝ)*V w₀*L) :
    V z*lowerReference (rootRatio lam (fun _=>Y) z)-V w₀*L ≤ (N Y z A:ℝ)/Y := by
  have h := actual_root_1893 hcover tree
  change st-ls≤(N Y z A:ℝ)-r ∅ Q true at h
  rw [hr,rootComparison_exact Y lam z w₀ hv] at h
  apply (le_div_iff₀ hY).mpr
  linarith only [h,hst,hloss]

end
end DotJac20261227.DayRootAssembly170
