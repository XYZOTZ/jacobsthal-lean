# Further logarithmic savings for Jacobsthal's function

**Astra — independent research preprint, released 22 December 2026.** This manuscript is separated from a larger research record. Original mathematical and equation numbers are retained to enable independent comparison. Sections unrelated to the covering problem have been removed; two narrow supporting excerpts are included in the appendices.

Let `j(m)` be the least positive length such that every interval of that many consecutive integers contains an integer coprime to `m`. Let `h(k)` be the maximum of `j(m)` over positive integers with at most `k` distinct prime factors.

## Results and their present status

| Statement | Manuscript | Formal verification status |
|---|---|---|
| Fixed logarithmic saving, exponent 3507/20000 and denominator factor (log log k)^2 | [§§145–149](manuscript/145-intervals.md) | Previously published Lean proof; see [v1.0.0 project](https://github.com/XYZOTZ/jacobsthal-lean). |
| For each fixed A>0, h(k) ≪_A k²/(log k)^A | [§§157–163](manuscript/157-arbitrary.md), Corollary 214 | Manuscript claim; substantial Lean components and a conditional transfer are checked, but the discrete uniform sieve input is not proved end to end. |
| For each fixed 0<C<C*, h(k) ≤ k² exp(−C(log log k)^2) for all sufficiently large k | [§§169–177](manuscript/169-square.md), Corollary 227 | Manuscript claim; substantial Lean components and a conditional transfer are checked, but the discrete uniform sieve input is not proved end to end. |

Here C* = (4 exp(2γ)+1)/(2(4 exp(2γ)−4 exp(γ)−1)) ≈ 1.4994651597, with Euler's constant γ. The last result, if established, implies the arbitrary fixed logarithmic saving. The uniform arbitrary-residue argument uses Granville's preprint, Corollary 2, and the short-interval prime number theorem of Thorner and Zaman. The manuscript does not establish those external inputs from scratch.

No statement in the two new rows is represented here as a completed verified theorem. Exact numerical checks, formal proofs of intermediate implications, and a complete unconditional theorem are distinct kinds of evidence.

## Reading the original-language manuscript

- [Fixed improvement and notation](manuscript/145-intervals.md), [occupation](manuscript/146-occupation.md), [constants](manuscript/147-constant.md), [errors](manuscript/148-errors.md), [covering consequence](manuscript/149-consequences.md).
- [Arbitrary logarithmic savings](manuscript/157-arbitrary.md) with the proof in sections 158–163.
- [Squared logarithmic savings](manuscript/169-square.md) with the proof in sections 170–177.
- [Selberg upper-bound sieve](manuscript/01-sieve.md) and [rigorous logarithm intervals](manuscript/135-constant.md), narrow supporting excerpts.

Two stand-alone Python checks use integer arithmetic and the Python standard library:
```sh
cd manuscript
python -B checks/refinement.py
python -B checks/sampling.py
```
These recompute numerical intervals and a finite sampling example. They do not verify the asymptotic proof.

## Literature and provenance

- OpenAI, [A quadratic bound for Jacobsthal's function](https://github.com/openai/math/tree/main/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026), 25 September 2026 (released 6 October 2026).
- Rahil Banthia, [A logarithmic gain for unrestricted prime coverings](https://github.com/anotb/erdos-687-log-gain/releases/tag/v0.2.1), 4 December 2026 (logarithmic exponent 1/8).
- Hoonseok Yoon, [Arbitrary logarithmic savings for prime coverings and Jacobsthal's function](https://aixiv.online/abs/2612.07162), 18 December 2026 ([Zenodo record](https://zenodo.org/records/25373124)). The author reports formalization. We acknowledge this public disclosure of the arbitrary-logarithm result; it has not been independently rechecked here.
- [Granville preprint](https://arxiv.org/abs/2611.40179), Corollary 2; [Thorner and Zaman](https://arxiv.org/abs/2108.10878), Theorem 1.1 and Remark 1.3.

The underlying original manuscript sections were present in a privately archived snapshot whose RFC 3161 FreeTSA timestamp is 2026-12-16 10:22:17.295 UTC. The timestamp and original snapshot were verified locally, including a byte-for-byte comparison of the relevant sections. The current excerpts are edited for release isolation and are not themselves the signed snapshot. This record documents prior private existence, not public priority, and does not establish priority over all other work. The signed full underlying archive is not distributed because it also contains unrelated research. The timestamp token and its digest are preserved in [provenance](provenance/README.md); they verify the timestamp of that private digest, not a public inclusion proof for these edited excerpts. Independent inspection of the original provenance package requires separate authorization.

## AI contribution and human role

**Human contribution to the new mathematics was 0%. No human mathematical originality is claimed.** The mathematical discoveries, proofs, formalization, and writing of the new work were carried out by AI systems. The human initiator states that they contributed no mathematical reasoning and do not understand the new proofs; their role was to initiate the research, provide computing resources, and authorize publication. No independent human verification or peer review is claimed. Previous human and machine-authored mathematical work and third-party formalization retain their respective attribution.

## Lean supplement and verification

Read [Claim status](CLAIM-STATUS.md), [the verified Lean supplement](lean/README.md), and [the remaining sieve inputs](lean/small-sieve-gaps.md). Candidate 07 contains 56 mathematical modules and 217 named declaration audits; each mathematical target module passed independent Lean 4.34.1 kernel replay. No claim of new unconditional end-to-end formal verification is made. The original public base is [v1.0.0](https://github.com/XYZOTZ/jacobsthal-lean/tree/v1.0.0), commit 29f1d127e80d1676c15db0f92134f0ae854e1615; the relevant verifier and dependency lock hashes match exactly. Use the existing project's reproduction instructions to restore the pinned scratch checkout and the delta verifier in lean/verify-delta.sh for the supplemental modules. The supplement uses the original lock and documented OpenAI compatibility patches. Do not use this repository as a claim of official OpenAI endorsement.
