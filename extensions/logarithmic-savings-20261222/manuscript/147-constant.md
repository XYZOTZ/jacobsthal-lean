# 147　求出两项积分的精确值

本节计算[式 (1635) 与 (1645)](146-occupation.md)。在 $`\lambda=2`$ 时，后一项就是 [J 式 (6.12)](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=32)。以下将整列积分求和，不必逐个估计余项。

## 147.1　平均量

由 J 式 (4.14)、(4.15)，几乎处处有

```math
 \pi_o(t-1)=-(t-2)\phi_e'(t)\quad(t\ge2),\qquad
 \pi_e(t-1)=-\frac{(t-1)^2}t\phi_o'(t)\quad(t\ge3).
\tag{1647}
```

第二式的右侧在 $`1\le t<3`$ 为零。对 $`g(s)=\log(s+1)-\log s`$ 的第一项令 $`t=s+1`$，应用 (1647)，再分部积分。两个下端点前的因子恰好为零，上端点由 J 引理 4.2 的衰减为零。求导落在 $`t-2`$ 与 $`(t-1)^2/t`$ 上的部分正好消掉第二项，故

```math
 M_g=\int_2^\infty (1-2/s)\phi_e(s)\,ds
        +\int_1^\infty(1-1/s)^2\phi_o(s)\,ds .
\tag{1648}
```

写 $`a_1(s)=1-f(s),\ c_1(s)=F(s)-1`$。代入 $`\phi_e(s)=-s^2a_1'(s)`$、$`\phi_o(s)=-s^2c_1'(s)`$，再分部积分。由 $`a_1=1`$ 在 $`[1,2]`$ 上成立，以及 [J 引理 4.1](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=13) 的 $`a_1(s)+c_1(s)=A\rho(s-1)/s`$，得到

```math
 M_g=2\int_1^\infty (s-1)(a_1(s)+c_1(s))\,ds-1
     =2A\int_0^\infty\frac{y\rho(y)}{y+1}\,dy-1.
\tag{1649}
```

其中 $`\rho`$ 是 Dickman 函数，在 $`[0,1]`$ 上为 1，随后满足 $`y\rho'(y)=-\rho(y-1)`$。故 $`\int_0^\infty\rho(y)/(y+1)\,dy=1`$，而 $`\int_0^\infty\rho(y)\,dy=E`$。为核对后者，对 $`D(t)=\int_0^\infty e^{-ty}\rho(y)\,dy`$ 分部积分，得 $`(\log D)'(t)=(e^{-t}-1)/t`$。由 $`tD(t)\to1`$ 和

```math
 \int_0^t\frac{1-e^{-v}}v\,dv-\log t\to\gamma
```

即得 $`D(0)=E`$。最后一个极限在 $`t=n`$ 为整数时可将 $`e^{-v}`$ 换成 $`(1-v/n)^n`$，积分变为调和和。两者的差除以 $`v`$ 后在 $`[0,1]`$ 上至多为 1，在其余部分至多为 $`e^{-v}/v`$，故误差趋于零。一般的 $`t`$ 再与其整数部分比较。这样由 (1649) 得到 $`M_g=4E(E-1)-1`$。

## 147.2　按最早被省去的项分类

若式 (1645) 中的 $`l,u`$ 均换成 1，所得积分为 $`8/3`$。事实上，由 J 式 (4.5) 在 $`s=1`$ 的值，$`\int_2^\infty a_1=A-3`$。又由 $`y\rho(y)=\int_{\max(0,y-1)}^y\rho(t)\,dt`$ 得 $`\int_0^\infty y\rho(y)\,dy=\int_0^\infty\rho(y)\,dy`$。故替换后的值为

```math
 A\int_0^\infty\frac{y^2\rho(y)}{y+1}\,dy-\frac13-\int_2^\infty a_1
 =A-\frac13-(A-3)=\frac83 .
\tag{1650}
```

这是因为在 $`[1,\lambda]`$ 中若保留全部子项，交替和为 $`\exp(-\int_1^\lambda dx/x)=1/\lambda`$，乘回 $`\lambda`$ 后正好是 1。

令 $`\lambda\ge x_1\ge\cdots\ge x_m\ge1`$。记

```math
 A_m=x_1+\cdots+x_{m-1}+2x_m,\qquad A_0=\lambda,\quad A_{-1}=0 .
\tag{1651}
```

从 $`r=\lambda(y+1)`$ 开始，第 $`m`$ 步若是下界孩子，就须有 $`\lambda y\ge A_m`$。由于 $`A_2\ge3>\lambda`$，且 $`m\ge3`$ 时 $`A_m-A_{m-2}=x_{m-1}+2x_m-x_{m-2}\ge3-\lambda>0`$，每隔两步这些门槛都增加。因此首个省去的下界孩子出现在第 $`m`$ 步的条件是 $`A_{m-2}\le\lambda y<A_m`$。下界起点对应偶数 $`m`$，上界起点对应奇数 $`m`$。这也解释了两种起点各自的第一个积分下限。

该项余下的完整交替和为 $`1/x_m`$。在上述 $`y`$ 的区间上分别积 $`y^2-1`$ 与 $`y^2`$，得到

```math
 \frac83-I_\lambda=
 \sum_{m\ge1}\int
  \left(\frac{A_m^3-A_{m-2}^3}{3\lambda^2}
       -\mathbf1_{2\mid m}(A_m-A_{m-2})\right)
        \frac1{x_m}\prod_{j=1}^m\frac{dx_j}{x_j}.
\tag{1652}
```

积分域为 (1651) 前的有序区间。拆开的各项也绝对可和，因为它们的绝对值积分至多为 $`O((m+1)^3(\log\lambda)^m/m!)`$。

## 147.3　跨过两步后求和

把含 $`A_{m-2}`$ 的项向前移动两步。若前面至少还有一个指数，设其最后一个为 $`t`$，新增两步提供的权重是

```math
 \int_1^t\frac{du}u\int_1^u\frac{dv}{v^2}
   =\log t+1/t-1 .
\tag{1653}
```

原有权重为 $`1/t`$，相减得到 $`1-\log t`$。只剩 $`m=2`$ 的 $`A_0`$ 项要单独加入 $`(2\lambda/3)(\log\lambda+1/\lambda-1)`$。

现在固定末端 $`t`$。把它前面的指数之和记为 $`X`$。对前面所有长度、全部有序区域求积分，相当于对每一种长度 $`j`$ 在 $`[t,\lambda]^j`$ 上积分并除以 $`j!`$，因为用到的表达式对这 $`j`$ 个变量对称。因此 $`\exp(v(2t+X))`$ 的积分之和，允许给每步乘权 $`q=\pm1`$，为

```math
 Z_q(v)=\exp\left(2tv+q\int_t^\lambda e^{vx}\frac{dx}x\right).
\tag{1654}
```

三次项用 $`Z_1'''(0)`$。一次项只取前面有奇数步的情形，用 $`(Z_1'(0)-Z_{-1}'(0))/2`$。直接求导得

```math
\begin{aligned}
 Z_1'''(0)&=\frac{\lambda}t\left(
 (\lambda+t)^3+\frac32(\lambda+t)(\lambda^2-t^2)
      +\frac{\lambda^3-t^3}3\right),\\
 Z_1'(0)-Z_{-1}'(0)&=\frac{\lambda}t(\lambda+t)
                        -\frac t\lambda(3t-\lambda).
\end{aligned}
\tag{1655}
```

于是无穷级数变为一个单积分

```math
 \frac83-I_\lambda=
 \frac{2\lambda}3(\log\lambda+1/\lambda-1)
 +\int_1^\lambda(1-\log t)
    \left(\frac{4\lambda^2}{9t}+\lambda+\frac{11t^2}{9\lambda}\right)
                  \frac{dt}t .
\tag{1656}
```

三个积分分别只需用到 $`(\log t)/t`$、$`\log t-(\log t)^2/2`$ 和 $`3t^2/4-(t^2\log t)/2`$ 这三个原函数。代入上下端点就得到 (1625)，并完成 (1631) 第一行的证明。

## 147.4　数值复核

例如在 J 原分界处，$`I_2=47/24-3\log 2+(\log 2)^2=0.3593448055\ldots`$。调整分界时，求导可得

```math
 K_\lambda'=1+
 \frac{2+\lambda((\log\lambda-1)^2-3)}{M_g}.
\tag{1657}
```

由此选取 $`\lambda=2219/1000`$。只要验证这个值给出的下界，就不需要定位极值点。

[整数程序](checks/refinement.py)沿用[第 135 节](135-constant.md)的对数界。对于欧拉常数，取 $`m=10^5`$，利用

```math
 \frac1{2(m+1)}
 \le \sum_{j=1}^m\frac1j-\log m-\gamma\le\frac1{2m}.
\tag{1658}
```

这是将 $`\log(1+1/j)-1/(j+1)=\int_0^1(1-t)/((j+t)(j+1))\,dt`$ 从 $`j=m`$ 起相加，分别用 $`1/(2(j+1)^2)`$ 与 $`1/(2j(j+1))`$ 估计。指数函数计算到第 24 次，余项小于 $`2/25!<10^{-20}`$。执行 `python -B checks/refinement.py` 得到

| 量 | 下界 | 上界 |
|---|---:|---:|
| $`M_g`$ | 4.56458616038 | 4.56458616131 |
| $`I_{2.219}`$ | −0.08978947953 | −0.08978947952 |
| $`K_2`$ | 2.15744901854 | 2.15744901858 |
| $`K_{2.219}`$ | 2.17535029155 | 2.17535029157 |

在第二个分界处 $`I_\lambda<0`$。它给第一项 $`\lambda`$ 带来的修正是减少约 $`0.04365`$。
