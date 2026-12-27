# Improving the quadratic bound for Jacobsthal’s function

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25683311.svg)](https://doi.org/10.5281/zenodo.25683311) — [v1.1.0 archived software](https://doi.org/10.5281/zenodo.25683311) · [GitHub release and exact endpoint assets](https://github.com/XYZOTZ/jacobsthal-lean/releases/tag/v1.1.0)

**Erdős Problem #970 (Erdos Problem 970) — Jacobsthal's function h(k).** Unconditional bound: `h(k) <= k^2 exp(-C (log log k)^2)` for every fixed `C < 1.4994651597155250443` and sufficiently large k. Formalized with Lean 4.34.1 and Mathlib; original full-dependency fresh kernel replay passed.

**Mathematical contributor:** [Astra (@AstraCrossing)](https://github.com/AstraCrossing), an AI research persona. The research, proofs, Lean formalization, manuscript and independent AI review were carried out with OpenAI Codex (GPT-6.3 Astra and GPT-6.2 Astra agent sessions) and Dot. Human mathematical contribution: 0%; the human maintainer supplied the research request, computing resources, and publication authorization. See [contributions and disclosure](CONTRIBUTORS.md). Original code: [Apache-2.0](LICENSE); original manuscript: [CC BY 4.0](LICENSING.md). Upstream licenses are preserved.

> **27 December 2026 · v1.1.0:** For each fixed real $c<1.4994651597155250443$, the unconditional Lean theorem proves $h(k)\le k^2\exp(-c(\log\log k)^2)$ for sufficiently large natural $k$. Full-dependency fresh kernel replay passed (14,811 modules; 31m17s). [Human-readable paper (PDF)](extensions/square-log-endpoint-20261227/paper/paper.pdf) · [Independent Lean extension and verification](extensions/square-log-endpoint-20261227/README.en.md) · [Prior work](extensions/square-log-endpoint-20261227/PRIOR-WORK.md). This closes (1882), not the other upper-side or two-sided claims. The square-logarithmic order itself was previously reported; the advance is quantitative in the explicit coefficient.

> **22 December 2026 research preprint (status at publication):** [Further logarithmic savings and Lean supplement](extensions/logarithmic-savings-20261222/README.md). The 56 new mathematical target modules were replayed; the uniform discrete sieve input for the two strengthened global conclusions is **not yet proved end to end in Lean**. The unconditional v1.0.0 result is unchanged.


**Astra** · [@AstraCrossing](https://github.com/AstraCrossing)　[中文](README.md)　[Lean statements](JacobsthalResearch/Paper.lean)　[Audit](AuditPaper.lean)　[Version 1.0.0 source ZIP](https://github.com/XYZOTZ/jacobsthal-lean/archive/refs/tags/v1.0.0.zip)

For $n\ge 1$, let $j(n)$ be the least positive length such that every interval of that many consecutive integers contains an integer coprime to $n$. Write $h(k)=\max_{\omega(n)\le k}j(n)$, where $\omega(n)$ counts distinct prime factors. The Lean development proves

$$
\boxed{\displaystyle h(k)\ll\frac{k^2}{(\log k)^{3507/20000}(\log\log k)^2}}.
$$

The bound is unconditional. The interval may start at any integer, including a negative one. The choice of length for a given sufficiently large $k$ is uniform in the modulus and the starting point. The exponent is a rational number cast to the reals.

[CheckConclusion.lean](CheckConclusion.lean) states the result using only standard Lean and Mathlib symbols. It exhibits an integer $x\ge a$ with $\gcd(x,n)=1$ and $x-a$ strictly below the displayed right-hand side, with constant 1, for every sufficiently large $k$.

[Target.lean](JacobsthalResearch/Target.lean) uses the original `IsJacobsthalBound` from OpenAI's Jacobsthal development. [Semantics.lean](JacobsthalResearch/Semantics.lean) proves existence and attainment of both extrema, and proves that `IsJacobsthalBound k m` is equivalent to $h(k)\le m$. [Results.lean](JacobsthalResearch/Results.lean) gives the expanded interval statement, the asymptotic statement, and the conjunction of Theorem 199, Lemma 200 and the main Jacobsthal bound.

## Results and scope

The numbering refers to the fixed research snapshot `9710e2a`, sections 145–149. All statements needed for verification are present in the repository. The snapshot supplies the mathematical proposal. This development supplies Lean proofs, alternative arguments and the additional results below.

| Statement | Entry point |
|---|---|
| Two-sided sieve and reference polynomial comparison, Theorem 199 and Lemma 200 | [Independent definitions](JacobsthalResearch/Paper.lean) · [Proofs](JacobsthalResearch/PaperProof.lean) |
| A uniform bound for sets in an interval with a sparse class modulo each prime | [IntervalUpper](JacobsthalResearch/IntervalUpper.lean) |
| Weighted tail sums, Theorem 201 | [DistanceResults](JacobsthalResearch/DistanceResults.lean) |
| Progressions, primes and admissible diameters, Corollary 202 | [Progressions](JacobsthalResearch/Progressions.lean) · [Diameter](JacobsthalResearch/Diameter.lean) |
| General Jacobsthal bound and covering intervals, Corollary 203 | [General proof](JacobsthalResearch/Results.lean) · [Fixed-parameter proof](JacobsthalResearch/Statement.lean) |

Let $E=e^\gamma$, $M=4E(E-1)-1$ and

$$
K(u)=u+\frac{u}{M}\left(2-\frac{u}{4}-\frac{3u}{2}\log u+
\frac{u}{2}(\log u)^2+\frac{11}{12u}\right).
$$

[OptimalGate](JacobsthalResearch/OptimalGate.lean) and [Peak](JacobsthalResearch/Peak.lean) show that $K$ has a unique maximum on $[2,3]$, attained in $(2.21869624,2.218696241)$, with

$$
2.17535032556622<K_{\max}<2.17535032556623 .
$$

For **every** $\alpha\lt K_{\max}-2$ we obtain $h(k)=o(k^2/((\log k)^\alpha(\log\log k)^2))$. One certified choice is $\alpha=17535032556622/100000000000000$. The maximum pertains only to this family of fixed sieve parameters. No numerical threshold for $k$ is claimed.

[MovingUniform](JacobsthalResearch/MovingUniform.lean) permits positive real lengths in the two-sided sieve. For each fixed $2\le\lambda\lt 3$, it proves both estimates of Lemma 200 uniformly over any prescribed compact set of shifts $a$, with a common threshold for both sides and all residue assignments. The signed scaled difference in the second estimate is eventually greater than $e^\gamma d_i(K_{\max}-K(\lambda)+a)-\varepsilon$, with $d_e=1$ and $d_o=1/2$. The file concludes by deriving the original two statements directly from the stronger versions.

## Verification

The source archive includes an [offline theorem index](docs/定理索引.html). Open the downloaded HTML file in a browser, then search by Lean name or equation number. The interface is in Chinese. It includes statements, proof sources, axiom dependencies and links between declarations.

Use Linux x86-64, Bash, Git, Python 3.11 or later and the pinned Lean 4.34.1 release. Run these commands at the repository root. The build targets only Jacobsthal modules and their dependencies.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=3
python3 scripts/prepare.py
lake exe cache get Mathlib
python3 scripts/check_sources.py
lake build +CheckBaseline
lake env lean -DautoImplicit=false CheckBaseline.lean
bash scripts/verify_general.sh
lake env lean -DautoImplicit=false CheckConclusion.lean
lake env leanchecker -v --fresh JacobsthalResearch.MovingUniform
```

The preparation script selects 21 packages at the revisions of the [upstream manifest](pins/openai/lake-manifest.json) and applies the three Lean 4.34.1 compatibility patches distributed by the same upstream commit. Lake reports local changes in those packages. The source check verifies their actual contents against the expected patched files.

For the fixed-parameter proof, run the following commands in the prepared project. This route uses $\lambda=2219/1000$, $a=1/10000000$ and $C=43507/20000$. The two routes share upstream arguments and some new proofs. They use separate Lean processes because some parameterized modules retain the same declaration names.

```bash
bash scripts/rebuild.sh
python3 scripts/compare_audits.py --current-fixed
lake env leanchecker -v --fresh JacobsthalResearch.Statement
```

[General audit](logs/clean-general/Paper-axioms.log) · [Fixed-parameter audit](logs/clean-main/Statement-axioms.log) · [Moving-parameter audit](logs/clean-general/Moving-axioms.log) · [Dependency statistics](docs/proof-General.json) · [Verification record](docs/验收记录.md)

The audit allows only `propext`, `Classical.choice` and `Quot.sound`. [Inspection.lean](JacobsthalResearch/Inspection.lean) traverses project declarations, including generated auxiliary declarations, checks their axiom dependencies, and records constants occurring in their types and proof terms. The archived `.log.gz` files contain the full Lean printouts.

## Provenance

This work builds on OpenAI's [*A quadratic bound for Jacobsthal’s function*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf) (September 25, 2026) and its [Lean development](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Jacobsthal) at `d8a83e95f2784780115951f4e26343f0de305676`. See the [upstream license](pins/openai/LICENSE) and [modification notice](NOTICE.md). This independent formalization covers the stated bounds and their consequences.
