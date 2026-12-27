import DotJac20261227.CloudPathScale170

open Finset Real Filter DotJac20261227.CloudHighScale170
open scoped BigOperators Topology

namespace DotJac20261227.CloudHighLoss170
noncomputable section

theorem cutoff_lt_root (δ:ℝ) (hd:δ<1) :
    ∀ᶠ w:ℝ in atTop, U w δ<Real.exp w :=
  CloudSieveScalar170.cutoff_lt_root δ hd

theorem high_weight_loss_negligible (δ C:ℝ) (hd:0≤δ) (hC:0≤C) :
    Tendsto (fun w:ℝ => (w/Real.log w)^2 *
      (4*(w/Real.log w)/D w δ)*(C/D w δ*Real.exp (-(Real.log w)^2/384))) atTop (𝓝 0) :=
  CloudSieveScalar170.high_weight_loss_negligible δ C hd hC

#print axioms cutoff_lt_root
#print axioms high_weight_loss_negligible
end
end DotJac20261227.CloudHighLoss170
