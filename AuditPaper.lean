import JacobsthalResearch.Results

open Lean JacobsthalResearch


#print OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound
#print ImprovedJacobsthal
#print j
#print h
#print validLengths
#print values
#print Paper.N
#print Paper.V
#print Paper.E
#print Paper.M
#print Paper.I
#print Paper.K
#print Paper.s
#print Paper.f₀
#print Paper.F
#print Paper.Theorem199
#print Paper.w
#print Paper.B
#print Paper.r
#print Paper.x
#print Paper.P
#print Paper.root
#print Paper.σ
#print Paper.f
#print Paper.φ
#print Paper.error
#print Paper.Lemma200
#print Paper.count_eq
#print axioms Paper.count_eq
#print Paper.V_eq
#print axioms Paper.V_eq
#print Paper.K_eq
#print axioms Paper.K_eq
#print Paper.r_eq
#print axioms Paper.r_eq
#print Paper.side_flip
#print axioms Paper.side_flip
#print Paper.sigma_eq
#print axioms Paper.sigma_eq
#print Paper.recurrence_eq
#print axioms Paper.recurrence_eq
#print Paper.root_eq
#print axioms Paper.root_eq
#print Paper.f_eq
#print axioms Paper.f_eq
#print Paper.phi_eq
#print axioms Paper.phi_eq
#print Paper.theorem199
#print axioms Paper.theorem199
#print Paper.lemma200
#print axioms Paper.lemma200
#print Paper.sieve_and_jacobsthal
#print axioms Paper.sieve_and_jacobsthal
#print Paper.all_integer_intervals
#print axioms Paper.all_integer_intervals
#print Paper.jacobsthal_isBigO
#print axioms Paper.jacobsthal_isBigO
#print Paper.coverage
#print axioms Paper.coverage
#print Sieve.h_power_01753501
#print axioms Sieve.h_power_01753501
#print Interval.interval_217535
#print axioms Interval.interval_217535
#print Distance.theorem201
#print axioms Distance.theorem201
#print Distance.theorem201_power
#print axioms Distance.theorem201_power
#print Interval.corollary202
#print axioms Interval.corollary202
#print Interval.primes_in_progression
#print axioms Interval.primes_in_progression
#print Interval.diameter_admissible
#print axioms Interval.diameter_admissible
#print Sieve.corollary203
#print axioms Sieve.corollary203
#print h_isGreatest
#print axioms h_isGreatest
#print j_isLeast
#print axioms j_isLeast
#print bound_iff_h_le
#print axioms bound_iff_h_le

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``Paper.count_eq,
    ``Paper.V_eq,
    ``Paper.K_eq,
    ``Paper.r_eq,
    ``Paper.side_flip,
    ``Paper.sigma_eq,
    ``Paper.recurrence_eq,
    ``Paper.root_eq,
    ``Paper.f_eq,
    ``Paper.phi_eq,
    ``Paper.theorem199,
    ``Paper.lemma200,
    ``Paper.sieve_and_jacobsthal,
    ``Paper.all_integer_intervals,
    ``Paper.jacobsthal_isBigO,
    ``Paper.coverage,
    ``Sieve.h_power_01753501,
    ``Interval.interval_217535,
    ``Distance.theorem201,
    ``Distance.theorem201_power,
    ``Interval.corollary202,
    ``Interval.primes_in_progression,
    ``Interval.diameter_admissible,
    ``Sieve.corollary203,
    ``h_isGreatest,
    ``j_isLeast,
    ``bound_iff_h_le]
  for decl in declarations do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} 依赖未许可的公理 {ax}"
  logInfo m!"公理检查通过，共 {declarations.length} 项声明"
