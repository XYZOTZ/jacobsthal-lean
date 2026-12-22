import CriticalScales
import JacobsthalResearch.FineCertificates

namespace JacobsthalQueue
/-- The paper's constant now has an unconditional, kernel-certifiable concrete
interval (not a numerical script and not a proof that h attains this bound). -/
theorem criticalConstantEuler_interval :
    1.49946515971548 < criticalConstant (Real.exp Real.eulerMascheroniConstant) ∧
      criticalConstant (Real.exp Real.eulerMascheroniConstant) < 1.49946515971556 :=
  constant_interval JacobsthalResearch.Precision.exp_gamma.1
    JacobsthalResearch.Precision.exp_gamma.2
end JacobsthalQueue