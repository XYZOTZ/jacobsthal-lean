# Lean supplement: Jacobsthal upper bounds

**Verified status, 22 December 2026.** The two manuscript headlines have not been proved unconditionally end to end. There are no placeholder proofs or new axioms in the checked supplement. The largest completed components are:

| Result | What has actually been proved |
| --- | --- |
| §158, Lemma 215, (1755) | The continuous moving-area gain for the manuscript’s actual f,F, including the initial value, existence and the derivative on each compact strip. No flow or sieve assumptions at the existence endpoint. |
| §157 to Corollary 214 | The lower half of (1746), uniformly over all residue assignments at critical lengths, implies the every-fixed-log-power estimate for the original h(k), with the additional factor (log log k)⁻². No Granville hypothesis occurs in this transfer. |
| §169 to Corollary 227 | The lower half of (1879), uniformly over all residue assignments at critical lengths, implies h(k) ≤ k² exp(−c(log log k)²) eventually for every 0<c<C*. This transfer has no independent deletion, slope, floor, Mertens or Granville premise. |
| Unconditional large-prime step | For Y=floor(z² exp(−d(log log z)²)) and fixed d>0, the actual large-prime deletion budget is at most 1275Y/(z log z) for all sufficiently large z. |
| Constant | The specified C* lies strictly between 1.49946515971548 and 1.49946515971556. The numerical enclosure is not a proof of the uniform small-prime input. |

Formal interfaces: `JacobsthalResearch.Sieve.Lower212` and `JacobsthalQueue.Lower226`. They quantify first over the fixed surplus, then over the length family with log Y/log z → 2; the eventual threshold in z precedes the universal choice of the forbidden residue function A. Thus the two reductions do **not** assume the asserted numerical bound on h as their premise. They do still assume substantial analytic number theory.

**What is still missing.** The uniform discrete small-prime lower bounds (1746) and (1879), rather than the real-variable flow or conversion from a survivor surplus to an upper bound on h. §§159–163 develop the fixed-parameter sampling/differencing passage; §§171–177 require estimates uniform for moving parameters, including the appropriate short-interval prime input for arbitrary residue assignments. §178’s common-residue substitute has domain restrictions. Where an independent sigma/entropy or number-theory result enters in the background it is not a verified new mathematical contribution here.

**Reproducibility and provenance.** The reference is the archived 9710e2a project, not unmodified standalone upstream packages. Its 21 dependency pins were verified. Three include the exact compatibility patches from pinned OpenAI commit d8a83e95f2784780115951f4e26343f0de305676; see dependency-state.txt. Target-level leanchecker is not fresh all-dependency kernel replay. Proof constants use only the explicitly audited foundational declarations. The five new target-module replays reused the pinned 4.34.1 dependency graph. Use a scratch checkout for the verifier.
 
**Attribution.** All new mathematical work, constructions, proofs, formalization and writing are by AI. Human mathematical contribution: 0%. Human understanding claimed by the initiator: 0%. The initiator supplied resources and authorized the work. Earlier independent work retains its own attribution and priority.

**§159, actual independent-prime-layer sampling.** For ANY family of retained paths in the finite product (not just a rectangular family), the estimator is unbiased. Its exact pair moment depends only on coordinate overlaps. If a(t)≥0 are path weights, q(t)=1/Δ(t) the sampling rates, A=Σa and B=Σa²(Δ−1), its variance is at most (A²+B)^m−A^(2m), exactly that for the full family. For a(t)=1/t, Δ(t)=t(log w)²/w the checked deviation bound is explicit (prime_sample_probability). For a fresh layer, conditional on any prefix obeying (1773), the probability of a replacement error at least ηM is at most Cξ/η² when max Y_tΔ_t≤Mξ and ΣY_t≤CM (one_step_replacement). These are the calculations behind (1767) and (1774), **not** the full selection/stopping lemma or the independent-residues high-moment result in §160. See small-sieve-gaps.md for the remaining dependency graph.

**§170.1, exact comparison at a prime.** For the genuine finite Euler product, actual_next gives the multiplicative jump; prime_integral is (1886). The pinned lower reference is extended through the threshold 2 on the parent side, whereas a lower child uses the ordinary, zero-below-2 reference. The derivative formulas on both branches give (1887), and retained_even, retained_odd, omitted_odd and the finite mesh sum give (1888) on every block satisfying the explicit order/domain conditions. There is no large-prime asymptotic or distributional premise in the cell algebra itself. The manuscript's later argument that its actual growing path tree meets those mesh conditions, its growing-window drift and stopping estimates still need independent formalization.
  
**Audit count:** 56 mathematical modules, 217 named declaration dependency checks and 56 target-module kernel replays. Eleven audit drivers are separate from the mathematical modules.

## Earlier chronological notes (superseded where status changed)

# Proof supplement for the Jacobsthal manuscript

**Scope.** The new arbitrary fixed-power bound and the stronger square-logarithmic bound for Erdős #970 have **not** been formally proved end to end in this supplement. It is not a replacement for the paper; it separates unconditional ingredients from conditional transfers.

- Fixed-parameter analytic flow ((1751)): existence of a bounded jointly continuous solution on each strip, uniqueness there among bounded, sectionwise-integrable solutions, and monotonicity in opposite directions. The indicator and the positive part of the odd branch are present. A new proof moves the threshold into the integration limit and uses an explicit uniformly contracting map in a weighted space.
- Fixed-parameter gain: the integral in (1758) and the a.e.-derivative-to-gain end of Lemma 215. The weighted-integral derivative identity and its sieve/Picard transfer are not assumed proved.
- All retained prefixes obey the manuscript's product budget (1759).
- The constant $C_*$ lies strictly between 1.49946515971548 and 1.49946515971556, by composition with an established proof bounding $\exp(\gamma)$. This certifies a number, **not** attainment of the corresponding sieve bound.
- An explicit critical-scale survivor/deletion hypothesis implies the square-logarithmic Jacobsthal estimate for any strictly smaller positive exponent. Finite accounting and the scale comparison are unconditional. The cutoff exponent, the universal quantifying order, and the signed integer starting points are retained. In particular one positive square-scale bound entails every fixed log-power saving. Neither this logical implication nor the finite arithmetic proves the missing uniform sieve hypotheses.
- The key unresolved inputs for the weak and strong statements are different. The fixed route in manuscript §§158–163 does not invoke Granville. §177 of the strong arbitrary-residue route does; the §178 common-residue substitute has a size condition and cannot simply be substituted for arbitrary starts. No claim of having independently proved or disproved that input is made.

**Attribution.** The proposed new mathematics, construction, proof engineering and writing are AI-generated. The human initiator supplied resources and authorized the work; human mathematical originality is 0%, and no human understanding or independent human verification is claimed.

**Reproduction.** Requires the exact project snapshot `jacobsthal-lean-9710e2a.zip` (SHA-256 754dea037d3233b65d311b7d4d6fad410cd73e8e7015d1f0a4447835d762e549), its offline dependencies tar (SHA-256 027cce9a4018beb00dda2a993b7615c28cfb36e5155524de620f4ea0297c35d4), and Linux Lean 4.34.1. Prepare a scratch copy of that official project and restore its locked packages as instructed there. Never mix its 4.34.1 objects with 4.32. Use `bash verify-delta.sh /absolute/path/to/scratch/project`. Targeted `leanchecker` replays use prior compiled dependencies and are not a fresh rebuild of all Mathlib. The supplement does not include a git history, unpublished manuscripts, server details, or credentials.

### Second checked supplement
* On each bounded strip the single fixed-point solution satisfies the full sandwich 1−log(b) ≤ Q_e ≤ 1/b ≤ Q_o ≤ 1 and the exact short-window estimate Q_o(r,b) ≥ 3/r. Iterating a family of polynomially weighted comparisons proves a superexponential integer-depth tail, bounded by (K+1)(b/m)^m for r ≥ (m+3)D and integers m ≥ 1.
* A global exponential majorant makes every polynomially weighted tail used in the lower-bound step of (1757) absolutely integrable, rather than presupposing it. The one-unit change of variables is valid on the genuinely unbounded integrals.
* For all 2 ≤ b ≤ D the two kernels in (1757), for the actual fixed-point flow, unconditionally sum to at least 4/b−(2+3log3)/b². The resulting bound and strict inequality (1755) follow for an absolutely continuous A with its stated initial bound and a.e. derivative identity. This last identification is still NOT asserted unconditionally.
* 21 mathematical modules, 77 named declaration audits, and 21 targeted kernel replays in stage 2. These do not amount to a complete sieve theorem.

### Third checked supplement
* The original moving-boundary area (1754) is defined literally as its two half-line integrals; it is not a surrogate antiderivative. For the locked reference sieves and the actual fixed-point flow, its starting value A(1)=8/3 is now exact, using upstream's literal coefficient.
* Formula (1756) is checked on all three strict open regions for the original pinned f,F, not merely an abstract differentiability assumption. No assertion of differentiability on the switch line is necessary.
* Every decaying term used to cancel the differentiated weights is individually absolutely integrable, and after half-line translations their sum is precisely the right side of (1757). This proves the cancellation without subtracting divergent integrals. In particular both kernels are nonnegative starting at b=1.
* For (1755) the remaining premises on the actual area are precisely absolute continuity and the Leibniz identification of its derivative with the four integrals before cancellation, not any bound on A or A′. The next sections' discrete sieve transfer remains open in Lean. Neither headline result is certified end-to-end.
* Cumulative: 31 mathematical modules, 101 named declaration audits, and 31 targeted kernel replays. Reproduction also requires the exact pinned upstream module OAI.NumberTheory.Jacobsthal.Estimates.StandardBoundaryCoefficient (included in the baseline's locked source tree).

### Fourth checked supplement: the moving area is now unconditional

The endpoint inequality (1755) of §158 for the literal two-integral area is now proved on every compact strip, with both the explicit correction and the strict lower bound. A jointly continuous bounded solution of the original integral equation is constructed rather than assumed, and pinned reference functions and their initial coefficient are used. No derivative identity, absolute continuity, tail estimate, or sieve input is an axiom or premise of the strip-wise existence theorem.

The main analytic difficulty is that at a fixed position the cutoff can cross the parameter at any of three moving breakpoints. We bound densities and piecewise derivatives by one integrable quadratic-exponential envelope. Continuity at the breakpoints and a finite partition give uniform Lipschitz bounds on vertical lines. At any given parameter the horizontal exception consists of at most three positions of Lebesgue measure zero, allowing dominated differentiation. We prove (1757) pointwise in the parameter on the interior and use the ordinary mean value theorem at the endpoints.

This closes the actual continuous-area gain, NOT the discrete lower sieve in §§159–163, any uniform Granville input, or either headline Jacobsthal estimate. Earlier paragraphs describing the next steps are a chronological record, superseded on the area gain by this section.

Cumulative scope: 42 mathematical modules, 138 named declaration audits, and 42 target-module kernel replays; independent dependency checks use the exact locked baseline, not a fresh unrelated library.

**Current cumulative scope (candidate 07; supersedes dated milestones): 56 mathematical modules, 217 named declarations, 56 targeted kernel replays.**
