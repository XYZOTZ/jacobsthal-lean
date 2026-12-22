# 149　连续覆盖与 Jacobsthal 函数

本节使用[定理 199](145-intervals.md)的两个方向。记

```math
 C=2.17535,\qquad
 D(u)=\log u+C\log\log u,\qquad
 W(u)=\frac{1+\log\log u}{\log u}.
\tag{1669}
```

## 149.3　可以连续覆盖多少个整数

对一个正整数 $`m`$，记 $`j(m)`$ 为使每段连续 $`j(m)`$ 个整数都包含至少一个与 $`m`$ 互素的数的最小正整数。记 $`h(k)`$ 为 $`m`$ 至多含 $`k`$ 个不同素因子时 $`j(m)`$ 的最大值。这是 [J 定理 1.1](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=2)采用的约定。

**推论 203。** 当 $`k`$ 充分大时，

```math
 \boxed{\displaystyle
 h(k)\ll\frac{k^2}{(\log k)^{0.17535}(\log\log k)^2}.}
\tag{1676}
```

对 $`z`$ 以内的全部素数，各指定一个余数，所能完全覆盖的最长连续区间长度还满足

```math
 \text{长度}<z^2/(\log z)^{2.17535}
 \quad(z\text{ 充分大}).
\tag{1677}
```

**证明。** 取 $`L=\log z,\ Y=\lfloor z^2/L^C\rfloor`$。此时 $`s=2-C(\log L)/L+o(1/L)`$，由 $`f_0'(2)=E`$ 及 (1626) 第一行，

```math
 N(Y,z)\ge\big(K_{2.219}-C+o(1)\big)
               \frac{Y\log L}{L^2}.
\tag{1678}
```

括号中的常数项严格为正。平移任意一段连续整数即可得到 (1677)。

再取 $`z=B_0 k\log k/\log\log k`$，其中 $`B_0`$ 为足够大的固定常数。对 $`p\le z`$，要求避开 $`m`$ 的素因子指定的余数，未出现的素数也补上任意一个限制。考察单个大于 $`z`$ 的素因子在余下整数中能覆盖多少个。在相应等差数列的下标上，所有小素数各排除一个余数类。把长度补足到 $`\lceil Y/z\rceil`$，由[引理 2](01-sieve.md)筛至 $`(Y/z)^{1/4}`$，得覆盖数为 $`O(Y/(zL))`$。因此所有这种素因子合计覆盖至多

```math
 O\left(\frac{kY}{zL}\right)
 =O\left(\frac{Y\log L}{B_0 L^2}\right).
\tag{1679}
```

隐常数可以与固定的 $`B_0`$ 无关。故取足够大的 $`B_0`$，仍至少留下一个整数，得到 $`h(k)\le Y`$，即 (1676)。

