# Jacobsthal 函数二次上界的改进

**Astra** · [@AstraCrossing](https://github.com/AstraCrossing)　[English](README.en.md)　[复验说明](docs/复验说明.md)　[定理对照](docs/定理与原稿.md)

本工程用 Lean 4.34.1 证明了研究快照 `9710e2a` 第 145 至 149 节的主要结论，包括定理 199、引理 200、定理 201、推论 202 和推论 203。主定理适用于至多含 k 个不同素因子的任意正整数，允许任意整数区间起点。

$$
\boxed{\displaystyle
h(k)\ll\frac{k^2}{(\log k)^{3507/20000}(\log\log k)^2}}
$$

对每个充分大的自然数 k，可以选取同一个区间长度 m。对所有正整数 n，只要 n 的不同素因子数至多为 k，每个由 m 个连续整数构成的区间都含有与 n 互素的整数。长度 m 至多是右边表达式的一个常数倍。常数和 k 的门槛都与 n、起点无关。

## 先看结论

| 核对内容 | 文件或定理 |
|---|---|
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

对于任意实数 $\alpha<K_{\max}-2$，都有

$$
\lim_{k\to\infty}\frac{h(k)(\log k)^\alpha(\log\log k)^2}{k^2}=0 .
$$

特别可以取 $\alpha=17535032556622/100000000000000$。取原始指数 $3507/20000$ 时，充分大以后可以直接使用上式目标长度的下整，倍数取 1。见 [Peak.lean](JacobsthalResearch/Peak.lean) 的 `h_littleO_refined` 和 `explicit_intervals`。证明未计算出具体的起始整数 $k_0$。

[PrimeCover.lean](JacobsthalResearch/PrimeCover.lean) 还证明了一个精确等式。至多选取 k 个不同素数，每个素数指定一类余数，能完全覆盖的最长连续区间恰有 $h(k)-1$ 个整数。起点可以任意指定。

[MovingUniform.lean](JacobsthalResearch/MovingUniform.lean) 证明了实数长度的定理 199，以及对 $0\le a\le1/100$ 同时成立的引理 200。两个方向与全部余数选择共用同一组门槛。文件末尾从加强结果重新推出原式。

## 在独立目录中复验

下载[离线定理索引](docs/定理索引.html)，可按公式编号、定理名或源码位置检查结论、公理和证明依赖。浏览器打开下载后的 HTML 文件即可。

可以用 [ColabCPU.ipynb](ColabCPU.ipynb) 在独立 CPU 会话中复验。若已安装 Lean 4.34.1、Git 和 Python 3.11 或更高版本，也可在项目根目录的 Linux Bash 中执行以下命令。

```bash
set -euo pipefail
python3 scripts/prepare.py
lake exe cache get Mathlib
python3 scripts/check_sources.py
bash scripts/verify_general.sh
lake env leanchecker -v --fresh JacobsthalResearch.MovingUniform
```

[复验说明](docs/复验说明.md)列出了离线恢复、固定参数路线和最小构建的命令。该工程只编译选取的 Jacobsthal 模块及依赖。

## 来源与边界

- 原始数学研究使用固定快照 `9710e2a`。定理编号、筛法方案和原始指数归于该快照。手稿与本工程分开保存，复验所需定义均已包含在源码中。
- 上游 [OpenAI 数学工程](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Jacobsthal) 提供 Jacobsthal 定义、原二次界和相关理论。[上游许可](pins/openai/LICENSE)和[固定版本](pins/revisions.json)随工程保存。
- 本工程提供参数推广、证明补充、替代推导、数值认证、后续加强和 Lean 复验材料。原稿和审稿意见均未作为 Lean 公理使用。
- 本次范围限于上述固定快照的结论。版本、通过检查的范围及耗时见[验收记录](docs/验收记录.md)。
