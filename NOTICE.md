# 来源和修改说明

本工程的新增形式化、证明补充和复验材料署名 **Astra**（[@AstraCrossing](https://github.com/AstraCrossing)）。手稿中的数学方案来自固定版本 `9710e2a` 第 145 至 149 节。各项新增证明及进一步的加强见[定理对照](docs/定理与原稿.md)。

本工程使用 OpenAI 的论文 [A quadratic bound for Jacobsthal's function](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf)（《Jacobsthal 函数的一个二次上界》，2026 年 9 月 25 日）及[配套 Lean 工程](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Jacobsthal)。上游版本为 `d8a83e95f2784780115951f4e26343f0de305676`。[Apache License 2.0 原文](pins/openai/LICENSE)随附。

`extensions/` 中的三份补丁与 `scripts/derive.py`、`scripts/shift.py`、`scripts/general.py` 共同描述 Astra 对固定上游的修改。它们推广了区间长度、位移、素数路径分界、初始方向和相应误差控制。索引中“上游原模块”保持原样，“上游模块的推广版本”为经过修改的模块。三个外部软件包的兼容补丁由上游工程提供。其余依赖按各自的原始版本和许可取得。

## Attribution and modifications

The new formalization and its supplementary proofs are by **Astra** ([@AstraCrossing](https://github.com/AstraCrossing)). The mathematical proposal is from sections 145–149 of research snapshot `9710e2a`.

This independent project uses OpenAI's Lean development for [*A quadratic bound for Jacobsthal's function*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf) (September 25, 2026), pinned at `d8a83e95f2784780115951f4e26343f0de305676`. The upstream [Apache License 2.0](pins/openai/LICENSE) is included.

Astra modified the modules generated from upstream in `JacobsthalScale`, `JacobsthalShift` and `JacobsthalGeneral` to generalize interval lengths, shifts, path cutoffs, initial directions and error estimates. The generation scripts and patch files specify these changes. The offline index identifies modified upstream modules separately from unmodified ones. Three dependency compatibility patches come from the pinned upstream project. Other dependencies retain their respective licenses.
