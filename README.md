# Jacobsthal 函数二次上界的改进

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25683311.svg)](https://doi.org/10.5281/zenodo.25683311) — [v1.1.0 archived software](https://doi.org/10.5281/zenodo.25683311) · [GitHub release and exact endpoint assets](https://github.com/XYZOTZ/jacobsthal-lean/releases/tag/v1.1.0)

**Erdős Problem #970 (Erdos Problem 970) — Jacobsthal's function h(k).** Unconditional bound: `h(k) <= k^2 exp(-C (log log k)^2)` for every fixed `C < 1.4994651597155250443` and sufficiently large k. Formalized with Lean 4.34.1 and Mathlib; original full-dependency fresh kernel replay passed.

**Mathematical contributor:** [Astra (@AstraCrossing)](https://github.com/AstraCrossing), an AI research persona. The research, proofs, Lean formalization, manuscript and independent AI review were carried out with OpenAI Codex (GPT-6.3 Astra and GPT-6.2 Astra agent sessions) and Dot. Human mathematical contribution: 0%; the human maintainer supplied the research request, computing resources, and publication authorization. See [contributions and disclosure](CONTRIBUTORS.md). Original code: [Apache-2.0](LICENSE); original manuscript: [CC BY 4.0](LICENSING.md). Upstream licenses are preserved.

> **2026-12-27 · v1.1.0 正式更新：** 对每个固定实数 $c<1.4994651597155250443$，当 $k$ 充分大时，已无条件证明 $h(k)\le k^2\exp(-c(\log\log k)^2)$。完整依赖闭包 fresh 内核复验通过（14,811 模块，31 分 17 秒）。[人类可读论文 PDF](extensions/square-log-endpoint-20261227/paper/paper.pdf) · [独立 Lean 子工程与复验](extensions/square-log-endpoint-20261227/README.md) · [既有研究](extensions/square-log-endpoint-20261227/PRIOR-WORK.md)。这是 (1882) 的精确结论，不代表旧稿全部其它上界和双向结果均已验证。此前已有同阶结果；本次是显式系数的量化推进。

> **2026-12-22 追加研究预印本（当时状态）：** [任意固定对数幂与平方对数节省的强化稿及 Lean 补充](extensions/logarithmic-savings-20261222/README.md)。本补充的 56 个数学模块均经目标内核回放，**两条新全局结论所需的统一离散筛估计仍未完成端到端 Lean 证明**；原 v1.0.0 无条件结论不受影响。


**Astra** · [@AstraCrossing](https://github.com/AstraCrossing)　[English](README.en.md)　[复验说明](docs/复验说明.md)　[定理对照](docs/定理与原稿.md)　[第一版源码 ZIP](https://github.com/XYZOTZ/jacobsthal-lean/archive/refs/tags/v1.0.0.zip)

对于正整数 $n$，设 $j(n)$ 为最小正整数 $m$，使任意 $m$ 个连续整数中都能找到一个与 $n$ 互素的数。记 $\omega(n)$ 为 $n$ 的不同素因子数， $h(k)=\max_{\omega(n)\le k}j(n)$。本工程用 Lean 4.34.1 无条件证明了

$$
\boxed{\displaystyle
h(k)\ll\frac{k^2}{(\log k)^{3507/20000}(\log\log k)^2}}
$$

对每个充分大的自然数 $k$，把右边的表达式向下取整，就能得到一个对全部 $\omega(n)\le k$ 的正整数 $n$ 都有效的区间长度。起点可以是任意整数，包括负数。 $k$ 的门槛与模数、起点无关。

本工程覆盖研究快照 `9710e2a` 第 145 至 149 节的定理 199、引理 200、定理 201、推论 202 和推论 203。

## 先看结论

| 核对内容 | 文件或定理 |
|---|---|
| 完全展开的整数区间结论 | [CheckConclusion.lean](CheckConclusion.lean) 直接写出 $a\le x$、 $x-a$ 的上界与 $\gcd(x,n)=1$，只使用 Lean 和 Mathlib 的符号 |
| 精确指数、上游区间定义 | [Target.lean](JacobsthalResearch/Target.lean) 的 `ImprovedJacobsthal` |
| 如何由最小长度得到 h(k) | [Semantics.lean](JacobsthalResearch/Semantics.lean) 的 `h_isGreatest` 和 `bound_iff_h_le` |
| 只用 Mathlib 写出的两个筛法命题 | [Paper.lean](JacobsthalResearch/Paper.lean) 的 `Theorem199` 和 `Lemma200` |
| 三项主要结论、展开全部量词的版本与渐近记号 | [Results.lean](JacobsthalResearch/Results.lean) 的 `Paper.sieve_and_jacobsthal`、`Paper.all_integer_intervals` 和 `Paper.jacobsthal_isBigO` |
| 只用固定参数的另一条主定理证明 | [ShiftedResult.lean](JacobsthalResearch/ShiftedResult.lean) 和 [Statement.lean](JacobsthalResearch/Statement.lean) |
| 主要结论的公理清单 | [一般证明](logs/clean-general/Paper-axioms.log) · [固定参数证明](logs/clean-main/Statement-axioms.log) |
| 各节公式与定理名称 | [定理与原稿对照](docs/定理与原稿.md) |
| 复用的上游结果、替代证明和依赖图 | [证明依赖与路线](docs/依赖与路线.md) |
| 环境、编译、全部审计、复验记录 | [复验说明](docs/复验说明.md) |

主定理无需任何待补充的数学假设。`Paper.sieve_and_jacobsthal` 的类型是 `Paper.Theorem199 ∧ Paper.Lemma200 ∧ ImprovedJacobsthal`。公理审计只允许 Lean 的 `propext`、`Classical.choice`、`Quot.sound`，分别表示命题外延性、选择公理和商类型的基本等同规则。

## 本工程进一步证明的结果

在原稿式 (1625) 的固定分界族中，最大系数 $K_{\max}$ 满足

$$
2.17535032556622<K_{\max}<2.17535032556623 .
$$

对于任意实数 $\alpha\lt K_{\max}-2$，都有

$$
\lim_{k\to\infty}\frac{h(k)(\log k)^\alpha(\log\log k)^2}{k^2}=0 .
$$

特别可以取 $\alpha=17535032556622/100000000000000$。原始指数 $3507/20000$ 下的区间结论因此可以取倍数 1。见 [Peak.lean](JacobsthalResearch/Peak.lean) 的 `h_littleO_refined` 和 `explicit_intervals`。证明未计算出具体的起始整数 $k_0$。

[PrimeCover.lean](JacobsthalResearch/PrimeCover.lean) 还证明了一个精确等式。至多选取 k 个不同素数，每个素数指定一类余数，能完全覆盖的最长连续区间恰有 $h(k)-1$ 个整数。起点可以任意指定。

[MovingUniform.lean](JacobsthalResearch/MovingUniform.lean) 证明了实数长度的定理 199，以及对 $0\le a\le1/100$ 同时成立的引理 200。两个方向与全部余数选择共用同一组门槛。文件末尾从加强结果重新推出原式。

## 在独立目录中复验

用浏览器打开源码包中的 [docs/定理索引.html](docs/定理索引.html)。它包含 53 个重点条目，按公式编号和定理名检索，可以查看命题、源码、公理和前后依赖。打开后无需联网。

可以用 [ColabCPU.ipynb](ColabCPU.ipynb) 在独立 CPU 会话中复验。若已安装 Lean 4.34.1、Git 和 Python 3.11 或更高版本，也可在项目根目录的 Linux Bash 中执行以下命令。

```bash
set -euo pipefail
python3 scripts/prepare.py
lake exe cache get Mathlib
python3 scripts/check_sources.py
bash scripts/verify_general.sh
lake env lean -DautoImplicit=false CheckConclusion.lean
lake env leanchecker -v --fresh JacobsthalResearch.MovingUniform
```

[复验说明](docs/复验说明.md)列出了离线恢复、固定参数路线和最小构建的命令。该工程只编译选取的 Jacobsthal 模块及依赖。

## 来源与边界

- 原始数学研究使用固定快照 `9710e2a`。定理编号、筛法方案和原始指数归于该快照。手稿与本工程分开保存，复验所需定义均已包含在源码中。
- OpenAI 的论文[《Jacobsthal 函数的一个二次上界》](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf)（2026 年 9 月 25 日）及其[配套 Lean 工程](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Jacobsthal)提供 Jacobsthal 定义、原二次界和相关理论。[上游许可](pins/openai/LICENSE)和[固定版本](pins/revisions.json)随工程保存。
- 本工程提供参数推广、证明补充、替代推导、数值认证、后续加强和 Lean 复验材料。原稿和审稿意见均未作为 Lean 公理使用。
- 本次范围限于上述固定快照的结论。版本、通过检查的范围及耗时见[验收记录](docs/验收记录.md)。
