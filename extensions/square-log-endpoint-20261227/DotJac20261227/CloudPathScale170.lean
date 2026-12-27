import DotJac20261227.CloudHighScale170
import DotJac20261227.MorningStopTracking1891
import DotJac20261227.CloudWholeTracking170
import DotJac20261227.CloudEulerWeight170
import DotJac20261227.DayScheduledOuter170

open Finset Real Filter JacobsthalQueue.Cell JacobsthalQueue.FinalBridge226
open DotJac20261227.CloudBaseSieve170 DotJac20261227.CloudHighScale170
open DotJac20261227.DayCutoffs170 DotJac20261227.DayScheduledOuter170
open DotJac20261227.MorningStopTracking1891
open scoped BigOperators Topology

namespace DotJac20261227.CloudPathScale170
noncomputable section

/-- Exact transfer of the proved entire-tree (1891) drift to the original
selected-prime parameter. -/
theorem tracking_whole_tree (S:Finset ℕ) (label:ℕ→ℝ) (w Y g:ℝ)
    (hw:1000≤w) (hv:1≤Real.log w) (hY:0<Y) (hroot:Real.log Y/Real.log w+g≤3*w)
    (hR:0≤parameter S label w Y g)
    (hpos:∀ p∈S,0<p) (hlabel:∀ p∈S,1≤label p)
    (hlo:∀ p∈S,Real.log w*label p≤Real.log (p:ℝ))
    (hhi:∀ p∈S,Real.log (p:ℝ)≤Real.log w*label p+1/w^20) :
    |parameter S label w Y g-(Real.log (Y/((∏ p∈S,p:ℕ):ℝ))/Real.log w+g)|≤1 :=
  CloudWholeTracking170.tracking_whole_tree S label w Y g hw hv hY hroot hR hpos hlabel hlo hhi
/-- Actual parameter of the finite outer recursion is identical to the
tracking parameter (1891). This is definitionally true for the same grid. -/
theorem scheduled_parameter (S Q:Finset ℕ) (label:ℕ→ℝ) (w Y g:ℝ) (e:Bool) :
    param (Real.log Y/Real.log w+g) (1/w^10) label S Q e =
      parameter S label w Y g := rfl

/-- (1895) in the outer recursion's exact prime cutoff coordinates. -/
theorem outer_product_le_ratio (u z:ℝ) (huz:⌊u⌋₊≤⌊z⌋₊) :
    (∏ p∈outer ⌊u⌋₊ ⌊z⌋₊,(1+(p:ℝ)⁻¹))≤V u/V z :=
  CloudEulerWeight170.actual_outer_product_le_ratio u z huz

theorem actual_outer_mass (δ:ℝ)(hd:0≤δ) :
    ∀ᶠ w:ℝ in atTop, ⌊U w δ⌋₊≤⌊Real.exp w⌋₊ →
      (∏ p∈outer ⌊U w δ⌋₊ ⌊Real.exp w⌋₊,(1+(p:ℝ)⁻¹))
        ≤4*(w/Real.log w)/D w δ :=
  CloudEulerWeight170.product_mass_bound δ (fun w => U w δ)
    (U_tends_atTop δ hd) (fun w h => log_U w δ h)
#print axioms tracking_whole_tree
#print axioms scheduled_parameter
#print axioms outer_product_le_ratio
#print axioms actual_outer_mass

end
end DotJac20261227.CloudPathScale170
