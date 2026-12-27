# Jacobsthal：显式的双对数平方指数节省（v1.1.0）

本独立子工程完成旧稿第 169–177 节的 **(1882)**：对每个固定实数 c < 1.4994651597155250443，当自然数 k 充分大时，
```
h(k) ≤ k² exp(−c(log log k)²).
```
这里的 h(k) 是最大 Jacobsthal 函数：任给至多 k 个不同素因子的任意正整数模数及任意有符号起点，长度 h(k) 的整数区间总含一个与模数互素的整数。Lean 终点为 `DotJac20261227.DayActualCandidateCoverage177.actual_global_decimal`，除了 c 的严格范围不再有数学假设。机器证明的常数包络为 1.4994651597155250443 < C* < 1.4994651597155250444；所报下界是向下截断，不是以浮点数替代证书。

这是 (1882) 特定下界路线的完整验证，不把另一条独立 AP 上界或完整双向 (1879)、(1877)/(1881) 一并称为已证，也不声称最优数量级或固定多项式幂节省。旧 pre.1 证据保留。2026 年 12 月已有同阶超对数节省的独立报告；这里强调明确的、显著提高的显式系数及实际形式化闭合，不宣称全球首创。详见[既有工作与量化比较](PRIOR-WORK.md)。

论文：[PDF](paper/paper.pdf) · [Markdown](paper/paper.md) · [LaTeX](paper/paper.tex)（独立 AI 审稿，并非人类同行评议）。

核对 [英文说明](README.en.md)、[原稿—Lean 定理对照](MACHINE-TO-PAPER.md)、[实际验证收据](verification/original-workspace-receipt.json) 和[整图 fresh 状态](verification/fresh-status.md)。原工作区四项均 RC0：12994 任务目标构建、严格检查、直接内核回放、独立公理审计（仅三标准公理）。整图 fresh 也独立通过，退出码 0，31 分 17.22 秒，14,811 个依赖模块及 863,380 个环境常量；真实闭包与静态清单逐项完全一致。

复现请在本目录的 x86_64 Linux 上按英文说明使用精确 Lean 4.34.1、22 锁定依赖、四份上游公开兼容补丁与 14,811 模块源码 SHA。不要执行 lake update，也不要执行无目标的 lake build。实际命令：
```sh
python3 scripts/check_sources.py --internal-only
python3 scripts/prepare.py --plan
elan toolchain install leanprover/lean4:v4.34.1
python3 scripts/prepare.py
bash scripts/verify.sh --fresh
```
本包不含外部库镜像、.olean 或任何其它私有研究仓库。源码哈希、锁、复现计划和独立 audit 解析已在 staging 独立检查；不冒充最小包的全新冷构建已经运行。

新增论证和源码遵循原仓库署名约定（Astra/AI 形式化）；保留 pinned OpenAI Math 工作及其它依赖许可和引用。版本 v1.1.0，发布日期 2026-12-27；保留旧仓库许可与署名，不新增独立代码的通用许可授权。
