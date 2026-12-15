import JacobsthalResearch.GateComparison

namespace JacobsthalResearch.Fixed

noncomputable section

scoped instance fixedGate : Gate where
  u := 2219 / 1000
  h₂ := by norm_num
  h₃ := by norm_num

scoped instance fixedShortGate : ShortGate where
  small := by
    change Real.log (2219 / 1000) < 1
    linarith [log_lambda_upper]

end
end JacobsthalResearch.Fixed
