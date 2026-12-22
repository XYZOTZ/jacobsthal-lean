# Jacobsthal #970: smallest remaining input and reusable parts

## Status
No known counterexample is asserted. The certified reduction is not a proof of either full sieve inequality. All mathematical and proof-engineering work stated here is AI work; it is not an independent human check. These notes are about the Jacobsthal manuscript only.

## Fixed arbitrary logarithmic power (§157)
Write L=log z, v=log L, s=log Y/L. For each fixed C>0, fixed growth function with s→2, and all sufficiently large z one needs, **for every** assignment A of one forbidden residue per prime p≤z,
    
    N(Y,z;A)/Y ≥ V(z) f₀(s) + C v/L².

The endpoint uses only this LOWER inequality, and in fact only the critical tests Y=floor(z²/L^(a+2)). Baseline GeneralResults.bounds_eventually has identical quantifier order but a different, fixed coefficient (coefficient u−ε), with 2≤u<3; gain_bound even truncates u to min(u,7/3). This parameter is NOT the new free D≥2 in (1751). Substituting D for u or reordering the limits is invalid. GeneralTransfer.h_power_01753501 certifies exponent 0.1753501, not all arbitrarily large exponents.

The most precise factorization for the *present written proof*:
1. The reference expansion (1811)/(1819) for the new recurrence (1810) with source U_i(r) from (1808), not the older fixed-gate source. We have genuinely proved existence, a continuous limit, and the unbounded A(D) for that source. The discrete-reference expansion / uniform error for arbitrary fixed D still needs a bridge. The older Family.reference_limit/GeneralResults.lemma200 targets a different recurrence.
2. One-sided uniform stopping comparison (1818) between the ACTUAL count and this new reference. This cannot be supplied by a lower bound on A(D).
   - §159: sample separate primes at each layer, preserve any allowed path’s expectation, and bound fluctuations before the first bad event. Concretely, (1765)–(1767)'s path weight and (1773)→(1774)'s fresh independent layer are finite Bernoulli calculations. These must not be confused with the probability model of §160.
   - §160: on fixed admissible schemes use instead independent residue classes. Need high moments for random **counts**, including overlaps with already fixed residues, sufficient to make the false-positive probability ≤w^(−A) for every chosen A. A second-moment bound for sampling prime layers is not such a high-moment result.
   - §§161–162 use that false-positive bound and geometry to infer a short list of rationals; for nearly all genuinely exceptional paths, all their large primes fit one common fraction (1807).
   - §163.3–4 use a first stopping prefix, preserve it on varying the chosen prime, pay for stopped families with actual counts and control exceptional path weight; this is what yields (1818).
3. Feed (1818)+(1819) into (1755) and pick D as a function of C, **before** taking z→∞; then use the verified FixedPowers212 endpoint.
The fixed-D proof does not require Granville. Neither an unbounded numerical area estimate alone nor a fixed-gate asymptotic is a substitute for step 2.

## Stretched-exponential saving (§169)
For 0<e<C* one needs the same uniformly lower direction with e v²/L². For the transfer to h it suffices to prove it along Y=floor(z²exp(−d v²)) with c<d<e (or directly establish its positive surplus, SquareSurplus). Candidate 05 proves the rounding, slope and the *unconditional* per-large-prime deletion estimate 1275Y/(zL).
1. §§170–172: telescoping comparison (1886)–(1888), drift in the growing window D=w^δ, and quantitative bounds on weights of path families.
2. §§173–175: variable-length prefix budget and sampling **uniform with the growing parameters**, detected-bias and false-alarm estimates including truncated overlaps.
3. §176: rational candidate lists and compatible large primes, now with quantitative errors adequate for that growing window.
4. §177: (1963) is a short-interval prime-in-progression estimate uniform in the varying modulus, not a generic ordinary PNT. The manuscript invokes Granville Corollary 2 **and** Thorner–Zaman Theorem 1.1 / Remark 1.3. Then (1965), preservation of first stops, and control of remaining weight establish (1898)–(1899), yielding the lower half of (1879).
5. The fallback §178 supposes one integer n for all residues, n≥Y+1 and log n ≤ exp(w/(2L_v)). CRT only gives a representative modulo the product of the primes; it does not guarantee this size. One cannot use §178 alone to deduce the arbitrary-residue version.
This is not a missing one-line import: the state-of-the-art gap is a uniform discrete comparison plus arithmetic, not another numerical computation of C*. A fresh unconditional theorem would require these estimates or a genuinely different argument.

Stage 07 update: The exact one-prime Euler mass, both pinned parent derivatives, the retained and omitted cell comparisons, and their finite signed telescope (1886)–(1888) are now kernel checked. What remains in row 1 above is to place the actual growing stopping tree in the stated mesh, control its drift, and bound the surviving weights. This does not provide the missing uniform inequality (1879).
