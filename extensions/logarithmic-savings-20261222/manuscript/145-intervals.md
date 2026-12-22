# 145　区间上界的分母可以增加一个二重对数

在连续 $`Y`$ 个整数中，每个素数指定一类余数。要求集合 $`S`$ 在每个指定类里至多出现一次。则对充分大的 $`Y`$，

```math
\boxed{\displaystyle
 |S|\le\frac{2Y}{\log Y+2.17535\log\log Y}.}
\tag{1623}
```

这里的门槛与区间位置及所选余数无关。这个上界改进的是第二项，没有改变主项中的系数 2。

证明以 OpenAI 的 [《Jacobsthal 函数的一个二次上界》](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf)为基础。下文简称这篇论文为 J，并沿用其 2026 年 9 月 25 日稿的章节、公式编号。这里需要 J 第 3 至 10 节的论证。J 的定理 1.2 本身给出特定长度上的**下界**。从该定理的陈述不能直接推出 (1623)。

下面给出扩展的三个环节。

* 让交替计算从上界或下界开始。上界开始时，第一步恰好就处于 J 中每一轮重新开始的状态。详见[第 146 节](146-occupation.md)。
* 改变最后几步使用的分界，求出两个积分的精确值。详见[第 147 节](147-constant.md)。
* 比较真实计数与积分。用原来给下界提供正贡献的同一批位置，在计算上界时减去贡献。详见[第 148 节](148-errors.md)。

[第 149 节](149-consequences.md)给出对 Jacobsthal 函数的推论。本文的扩展是纸笔证明，数值不等式另有整数程序复核。

## 145.1　两种方向共用的系数

对每个 $`p\le z`$ 指定一个余数 $`a_p`$。记

```math
 N(Y,z)=\#\{1\le j\le Y:\ j\not\equiv a_p\bmod p
                   \text{ 对每个素数 }p\le z\}.
\tag{1624}
```

令 $`E=e^\gamma,\ A=2E`$。使用 J 第 4.1 节的线性筛函数 $`f,F`$。在 $`s\le2`$ 时 $`f(s)=0`$，在 $`1\le s\le3`$ 时 $`F(s)=A/s`$。以后依次由 $`(sf(s))'=F(s-1)`$、$`(sF(s))'=f(s-1)`$ 延长。为在起点两侧使用同一个导数，记 $`f_0(s)=A\log(s-1)/s`$，它在 $`2\le s\le4`$ 与 $`f`$ 相同。

**定理 199。** 任取固定 $`2\le \lambda<3`$。定义

```math
\begin{aligned}
 M_g&=4E(E-1)-1,\\
 I_\lambda&=2-\frac{\lambda}{4}-\frac{3\lambda}2\log\lambda
             +\frac{\lambda}2(\log\lambda)^2+\frac{11}{12\lambda},\\
 K_\lambda&=\lambda+\lambda I_\lambda/M_g .
\end{aligned}
\tag{1625}
```

设 $`L=\log z,\ s=(\log Y)/L=2+o(1)`$。当 $`z\to\infty`$，对全部指定余数有

```math
\begin{aligned}
 \frac{N(Y,z)}Y&\ge V(z) f_0(s)
                  +\big(K_\lambda+o(1)\big)\frac{\log L}{L^2},\\
 \frac{N(Y,z)}Y&\le V(z) F(s)
                  -\big(K_\lambda+o(1)\big)\frac{\log L}{2L^2}.
\end{aligned}
\tag{1626}
```

这里的 $`o(1)`$ 对任何满足 $`s\to2`$ 的序列都成立。代入 $`\lambda=2219/1000`$，有 $`K_\lambda>2.17535`$。即使固定原来的分界 $`\lambda=2`$，也有 $`K_2>2.15744`$。

**由 (1626) 得到 (1623)。** 平移区间，取 $`z=\sqrt Y`$。先删去集合中落在 $`p\le z`$ 的指定类的数，至多删去 $`\pi(z)`$ 个。用 $`F(2)=E`$ 及 $`V(z)=(EL)^{-1}(1+O(\exp(-c_0\sqrt L)))`$，得

```math
 |S|/Y\le\frac2{\log Y}
   -(2K_\lambda+o(1))\frac{\log\log Y}{(\log Y)^2}.
\tag{1627}
```

对任一 $`C<K_\lambda`$，右边最终小于 $`2/(\log Y+C\log\log Y)`$，所需结论随之成立。

## 145.2　计算上界与下界的同一个递推式

用 J 式 (1.2) 的参数 $`w=L/(\log L)^2,\ B=L/\log w,\ V_0=V(w)`$。固定任意 $`0<a\le1/100`$，先令 $`z`$ 趋于无穷。把严格递减的素数列 $`z\ge p_1>\cdots>p_m>w`$ 看成一个节点，记其乘积为 $`d`$，空列对应 $`d=1`$。定义

```math
 x(p)=\frac{\log p}{\log w},\quad J_d=\frac Yd,\quad
 r_d=\log_w J_d+\lambda-a,\quad \mu_d=J_dV_0,\quad
 H(x)=\max(2x,x+\lambda).
\tag{1628}
```

用 $`b`$ 表示当前的指数上界。空列时 $`b=B`$，包含端点。其余时候 $`b=x(p_m)`$，不含端点。写 $`r_0=\log_w Y+\lambda-a`$ 表示空列的 $`r_d`$。

在 $`[1,Y]`$ 中要求命中 $`p\mid d`$ 的全部指定类，避开 $`p\le w`$ 的全部指定类，计数为 $`N_d`$。再避开 $`w<p\le w^b`$ 的指定类，按前述端点约定计数为 $`S_d(b)`$。按最小的新增命中素数分类，有

```math
 S_d(b)=N_d-\sum_{p} S_{dp}(x(p)).
\tag{1629}
```

和只用上一步的可用素数。区分两种节点，$`e`$ 计算下界，$`o`$ 计算上界。空列可任选一种，每走一步交换类型。在 $`e`$ 处保留全部子项，在 $`o`$ 处只保留 $`r_d-x(p)\ge H(x(p))`$ 的子项。因为略去的是所减的非负数，(1629) 确实给出所需方向。每个非空的 $`e`$ 节点都有 $`r_d\ge b+\lambda`$，故其子节点有 $`r_{dp}\ge\lambda`$。下界开始时第一步还有 $`r_0-B\to\infty`$。于是所有保留节点都有 $`J_d\ge w^a`$。

若把每个 $`N_d`$ 换成 $`\mu_d`$，并把每个节点算出的结果除以本节点的 $`\mu_d`$，得到两个参考值

```math
\begin{aligned}
 P_e(r,b)&=1-\sum_p P_o(r-x(p),x(p))/p,\\
 P_o(r,b)&=1-\sum_{p:\,r-x(p)\ge H(x(p))}
                          P_e(r-x(p),x(p))/p .
\end{aligned}
\tag{1630}
```

这里没有假设参考值本身非负。令 $`\sigma_e=1,\ \sigma_o=-1`$，记 $`f_e=f,\ f_o=F`$，仅在下界的空列将 $`f`$ 延长为 $`f_0`$。取 $`\phi_i(t)=\sigma_i t^2 f_i'(t)`$，在 $`e`$ 的端点 2 用右导数。

**引理 200。** 对 $`i=e,o`$，在定理 199 的范围内，

```math
\begin{aligned}
 P_i(r_0,B)&=\frac{V(z)}{V_0}f_i(r_0/B)
  +\sigma_i\frac{\phi_i(r_0/B)}{r_0^2}\frac{\lambda I_\lambda}{M_g}
  +o(B^{-2}),\\
 \liminf_{z\to\infty}\ \inf_{(a_p)}
  \sigma_i B^2\left(\frac{N(Y,z)}{YV_0}-P_i(r_0,B)\right)&\ge0 .
\end{aligned}
\tag{1631}
```

第一行由[第 146 节](146-occupation.md)和[第 147 节](147-constant.md)证明。第二行由[第 148 节](148-errors.md)证明。

## 145.3　换回区间长度

注意 $`r_0/B=s+(\lambda-a)/B`$，且 $`f_0'(2)=E,\ F'(2)=-E/2`$。第一行乘以 $`V_0`$，用 $`V_0\sim1/(E\log w)`$、$`V(z)\sim1/(EL)`$、$`\log w\sim\log L`$，得到

```math
 V_0P_i(r_0,B)=V(z)f_i(s)
   +\frac{f_i'(2)}{E}\left(K_\lambda-a+o(1)\right)
          \frac{\log L}{L^2}.
\tag{1632}
```

式 (1631) 第二行允许下界方向向上、上界方向向下的额外变化。先对固定 $`a`$ 使用该行，再让 $`a\downarrow0`$，便得到 (1626)。整个过程中不需要任何估计对随 $`z`$ 改变的 $`a`$ 一致。
