# Jacobsthal: explicit square-logarithmic saving (v1.1.0)

This independent extension supplies the complete machine proof of **(1882)** from the [previous manuscript](https://github.com/XYZOTZ/jacobsthal-lean/tree/4769ea20375717d7299bc4bfac12e0b9d0b8515a/extensions/logarithmic-savings-20261222/manuscript), §§169–177.

For every fixed real $c<1.4994651597155250443$, eventually as $k\to\infty$ through natural numbers,
$$h(k)\le k^2\exp\{-c(\log\log k)^2\}.$$
Here $h(k)$ is the least length guaranteeing an integer coprime to any individual positive modulus with at most $k$ distinct prime factors, uniformly over signed starting points. The threshold is not made explicit. The exact Lean statement is:

```lean
import DotJac20261227.DayActualCandidateCoverage177
#check DotJac20261227.DayActualCandidateCoverage177.actual_global_decimal
#print axioms DotJac20261227.DayActualCandidateCoverage177.actual_global_decimal
```

```
actual_global_decimal {c : ℝ} (hc : c < 1.4994651597155250443) :
  ∀ᶠ (k : ℕ) in Filter.atTop,
    ↑(JacobsthalResearch.h k) ≤ JacobsthalQueue.squareScale c ↑k
```

The certified arithmetic statement `DayCriticalDecimal.critical_decimal_interval` proves the strict bracket $1.4994651597155250443<C_*<1.4994651597155250444$ for $C_*=(4E^2+1)/(2(4E^2-4E-1))$, $E=e^\gamma$. The printed cutoff is downward-rounded, not a numerical approximation fed into Lean. We assert the exact formal conclusion above, not equality at the analytic endpoint.

## Status and scope

- Actual original-workspace target Lake build: RC0 (12,994 jobs); strict source elaboration with warnings-as-errors: RC0; direct target kernel check: RC0; separate three-declaration audit: RC0, only `propext`, `Classical.choice`, `Quot.sound`.
- Complete transitive **fresh kernel replay RC0**: 31:17.22, 14,811 imported module names, 863,380 constant-map entries; actual and static closure sets identical. [Original-workspace evidence and scope](verification/fresh-status.md).
- The former v1.1.0-pre.1 statement that (1882) remained conditional is superseded for this exact theorem. Historical evidence remains unchanged. This is not a declaration that all of (1879) (the full two-sided uniform asymptotic) or the independent upper-side conclusions (1877)/(1881) are machine-proved. It is not a fixed power saving in k or resolution of the optimal-order question.
- The same square-log order was already reported in December 2026. The contribution here is a much larger **explicit coefficient** than a known tiny explicit coefficient and the complete machine implementation of this manuscript's (1882) route. No global priority claim and no comparison with unspecified existential constants. See [prior-work notes](PRIOR-WORK.md).

The [human-readable manuscript (PDF)](paper/paper.pdf) is accompanied by [Markdown](paper/paper.md) and [LaTeX](paper/paper.tex) sources. It underwent independent AI review; this is not human peer review. Read [MACHINE-TO-PAPER.md](MACHINE-TO-PAPER.md) for the actual theorem/module map and exact signature excerpts. The dependency ledger comprises 14,811 imported source modules, including 469 internal modules, 3,548 pinned OpenAI modules, 8,530 Mathlib modules, 1,836 Lean/Lake toolchain modules and other exact packages. There are no generated compatibility modules in the final closure. The extension includes only its own 469 sources plus the independent endpoint audit; external files are fetched on demand. It is deliberately not a mirror of an entire research workspace.

The core analytic AP input in (1963) is proved here using the verified fixed half-plane nonvanishing theorem, fixed contour and de-smoothing, leading to $O(X^{31/32}\log^3(qX))$ and then to the actual shrinking-interval relative error. This differs from the manuscript's original use of external analytic results.

## Reproduce (Linux x86_64)

Use Git, Python 3.9+, Bash and elan. Expect a substantial mathematical-library build, tens of GiB of disk, and a large-memory machine for fresh replay. Original verification used pinned Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The manifest hash is `42f3acc349503b52b142c71341b0a11aa06877c2b46ce114fbd6a26d42679fe6`.

From **this extension directory**:

```sh
# Offline check and read-only dependency plan:
python3 scripts/check_sources.py --internal-only
python3 scripts/prepare.py --plan
# Install declared toolchain and fetch exact dependencies:
elan toolchain install leanprover/lean4:v4.34.1
python3 scripts/prepare.py
# Target build + strict source + direct kernel + independent audit:
bash scripts/verify.sh
# Separate optional transitive fresh replay:
bash scripts/verify.sh --fresh
```

If useful, `CACHE_GET=1 bash scripts/verify.sh` requests the matching Mathlib cache before building. The target build uses `--no-cache`. All 22 Git revisions, four official Lean 4.34.1 compatibility patches and every source hash in this proof closure are locked. The setup script fetches OpenAI's exact repository sparsely and applies its publicly pinned compatibility patches. No private server or prebuilt artifacts are necessary. Do **not** use `lake update`. Do not run bare `lake build`: the preserved original lakefile's unrelated historical default target is outside this minimal endpoint closure; explicit `+DotJac20261227.DayActualCandidateCoverage177` is the build verified.

The internal-source check, 22-pin offline plan and audit parser have been exercised in the release staging directory. No new cold build from the minimal reconstruction is asserted merely from the archival original-workspace results; these scripts are a reproducibility recipe against exact source hashes, and a separate cold reproduction remains welcome. The project sources have mixed LF/CRLF; do not normalize bytes when comparing hashes.

See [pins](provenance/pins.json), [source-closure.tsv](provenance/source-closure.tsv), [original-workspace receipt](verification/original-workspace-receipt.json) and [NOTICE.md](NOTICE.md). This is independent AI research/formalization, not an official OpenAI announcement or endorsement.
