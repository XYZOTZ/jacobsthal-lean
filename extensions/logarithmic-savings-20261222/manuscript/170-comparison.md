# 170　逐个素数的精确比较式

为证明[定理 226](169-square.md)，固定 $`0<C<\lambda<C_*`$。取 $`\mu=1/(2C_*)`$，再取一个足够接近 1 的固定数 $`0<\delta<1`$，使得

```math
 \mu\lambda<\delta-\tfrac12\delta^2 .
 \tag{1883}
```

在本节及后续证明中，使用

```math
 \begin{gathered}
 w=\log z,\qquad v=\log w,\qquad B=w/v,\qquad w_0=w/v^{12},\\
 D=w^\delta,\qquad U=w^D,\qquad K=Dv^2,\qquad
 C_s=Dv^4,\qquad g=\lambda v .
 \end{gathered}
 \tag{1884}
```

特别地 $`v=o(D)`$ 且 $`C_s=o(B)`$。$`w_0`$ 是全部保留其余数信息的素数上限，$`U`$ 是分开两部分递推的端点。预先把 $`g`$ 加到根节点的长度参数上，后面的工作是证明这个增量可以保留下来。

## 170.1　两个方向的比较

令 $`E=e^\gamma`$。用 $`f,F`$ 表示 [J 第 4.1 节](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=12)的线性筛函数。对任一素数 $`p>w_0`$ 定义

```math
 \beta^-(p)=\frac1{EvV(p^-)},\qquad
 \beta^+(p)=\frac1{EvV(p)},\qquad
 \beta(u)=\frac1{EvV(u)},\qquad
 \kappa=\beta(w_0).
 \tag{1885}
```

$`V(p^-)`$ 的乘积只取严格小于 $`p`$ 的素数。写 $`\rho(u)=V(u)/V(w_0)=\kappa/\beta(u)`$，并对 $`\rho(p^-)`$ 使用相同端点约定。乘积在素数 $`p`$ 处恰好给出

```math
 \int_{\beta^-(p)}^{\beta^+(p)}\frac{\kappa}{a^2}\,da
     =\frac{\rho(p^-)}p .
 \tag{1886}
```

对于类型 $`i=e,o`$（分别对应下界和上界），记 $`f_e=f,\ f_o=F`$，$`\sigma_e=1,\ \sigma_o=-1`$。在根节点附近把 $`f_e`$ 延伸为 $`f_0`$。用作 $`o\to e`$ 的子函数时，仍取 $`f(t)=0`$（$`t\le2`$）。对 $`.95\le t<1`$，取 $`F(t)=2E/t`$。对略去的下界子项，即便自变量为负也令 $`f=0`$。从 J 的延迟方程得到

```math
 C_i(R,a)=\frac{\kappa}{a}f_i(R/a),\qquad
 \frac{\partial C_i}{\partial a}(R,a)
       =-\frac{\kappa}{a^2} f_{i'}(R/a-1),
 \tag{1887}
```

其中 $`i'`$ 为另一类型，且方程用于 $`e`$ 型比值至少 $`1.98`$、$`o`$ 型比值至少 $`.95`$ 的区间。$`f`$ 非减，$`F`$ 非增，且 $`0\le f\le1\le F`$ 在各自的通常定义域内成立。大比值时两者都以 $`O(\exp(-c_1s))`$ 的速度趋近 1。以上事实见 [J 第 4.1、4.2 节](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=12)。

设父节点在素数 $`p`$ 处转到参数为 $`R'`$ 的子节点，且 $`R'\ge R-\beta^-(p)`$。对每个 $`a\in[\beta^-(p),\beta^+(p)]`$，

```math
 R'/\beta^-(p)\ \ge\ R/a-1.
```

由 (1886) 和单调性，将 (1887) 的积分替换为 $`C_{i'}(R',\beta^-(p))/p`$ 时，$`e\to o`$ 的替换项不大于原积分，$`o\to e`$ 的替换项不小于原积分。如果 $`i=o`$ 且 $`R\le3\beta^-(p)`$，原积分为零，该项可以略去。把这一比较在从下端点 $`b_-`$ 到当前端点 $`b_+`$ 的素数上相加，就有

```math
 \sigma_i\left(C_i(R,b_-)
       -\sum_{p\ \mathrm{保留}}\frac{C_{i'}(R',\beta^-(p))}{p}
       -C_i(R,b_+)\right)\ \ge\ 0 .
 \tag{1888}
```

这里 $`e`$ 型保留全部素数，$`o`$ 型可略去积分为零的素数。闭端点时纳入该端点素数，严格端点时排除它。相邻素数之间的 $`\beta`$ 值恒定，故 (1887) 的积分确实等于这些逐项积分的和。

## 170.2　展开实际计数

记 $`x(p)=\log_w p`$。将 $`(U,z]`$ 在对数坐标上等分，分段数为 $`\lceil (w-Dv)/\xi\rceil`$，其中 $`\xi=w^{-20}`$。分段一律左开右闭，每段对数宽度介于 $`\xi/2`$ 和 $`\xi`$，其指数下端为 $`x_-`$。设 $`\Gamma=w^{-10}`$，并给一段内所有素数同一扣减量

```math
 y=x_--\Gamma .
 \tag{1889}
```

沿路径选择严格递减的素数，已经选取的乘积记为 $`d`$。初始 $`R_1=\log_w Y+g`$。选取 $`p`$ 后置 $`R_{dp}=R_d-y`$。起点任选 $`e`$ 或 $`o`$，以后每步改变类型。$`e`$ 型保留全部可用素数，$`o`$ 型仅保留满足 $`R_d\ge3x_- -\Gamma/2`$ 的段中可用的素数。同段可能连续出现，下一步仍必须小于上一步的实际素数。

由 [J 引理 2.2(i)](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=6)，对 $`x(p)\ge.9`$ 一致有

```math
 \beta^\pm(p)=x(p)+O\bigl(x(p)e^{-c_2\sqrt{vx(p)}}\bigr)
             =x(p)+o(1).
 \tag{1890}
```

最后一个误差在 $`x(p)\ge.9`$ 时为 $`O_A(v^{-A})`$，在 $`x(p)\ge v^4`$ 时为 $`O_A(w^{-A})`$，其中 $`A`$ 可以取任意固定正数。于是 $`y\le\beta^-(p)`$。$`o`$ 型略去的项满足 $`R_d<3\beta^-(p)`$，而其保留的子节点满足 $`R_{dp}\ge2\beta^+(p)`$。除根节点外，$`e`$ 型都有 $`R_d\ge2\beta^-(P)`$（$`P`$ 是最后选取的素数），所以该类型的每个子节点满足 $`R_{dp}\ge\beta^-(p)`$。只有从 $`e`$ 型根节点走出的第一步可能到达比值低于 1 的 $`o`$ 型节点，其比值仍至少为 $`.99`$，因为 $`R_1/B=2+o(1)`$。因此外层每一步都适用 (1888)。

各节点参数均为正，每步至少减去 $`D/2`$，故路径长度为 $`O(B/D)`$。若 $`J_d=Y/d`$，则

```math
 R_d=\log_w J_d+g+O(B\Gamma/D)
       =\log_w J_d+g+o(1).
 \tag{1891}
```

尤其全树有 $`\log_w J_d\ge .9D`$。所有非空节点除第一步的例外外，都有 $`R_d\ge \beta(U)`$，而第一步自身有 $`R_d\gg B`$。对 $`R_d\le K`$ 的节点，令 $`r=\log_w J_d`$，则 $`.9D\le r\le 2K`$，并且比较式所需的 $`R_d\ge2\beta(U)`$（类型 $`e`$）或 $`R_d\ge\beta(U)`$（类型 $`o`$）都成立。

用 $`M_d=J_d V(w_0)`$ 归一化。令 $`A_d`$ 为命中 $`d`$ 中各指定类并且避开 $`p\le U`$ 的计数。令 $`S_d`$ 为再避开当前端点以内的其余可用素数后的计数。根节点的端点为 $`z`$，其余节点的端点严格小于最后选取的素数 $`P`$。记当前端点的 $`\beta`$ 值为 $`b_d`$，即根节点取 $`\beta(z)`$，其余节点取 $`\beta^-(P)`$。按新命中的最小素数分类，得到严格等式

```math
 S_d=A_d-\sum_{p\ \mathrm{可用}}S_{dp} .
 \tag{1892}
```

在 $`o`$ 型略去非负的子项，得到上界。在 $`e`$ 型节点可以选择停止，直接保留 $`S_d`$。用 (1888) 逐步与 (1892) 比较。由于 $`M_{dp}=M_d/p`$，每一步换型也换符号。令 $`\mathcal S`$ 为首次停止的节点，$`\mathcal T`$ 为仍用 (1892) 的节点。对根节点的类型 $`i_0`$ 有

```math
 \begin{aligned}
 \sigma_{i_0}\bigl(N(Y,z)-YV(w_0)C_{i_0}(R_1,b_1)\bigr)
 &\ge \sum_{d\in\mathcal S}
          \bigl(S_d-M_d C_e(R_d,b_d)\bigr)\\
 &\quad-\sum_{d\in\mathcal T} M_d
       \left[\sigma_i\bigl(C_i(R_d,\beta(U))-A_d/M_d\bigr)\right]_+ .
 \end{aligned}
 \tag{1893}
```

这可以从叶子向根节点归纳。$`i`$ 在末项表示节点 $`d`$ 自身的类型，$`[u]_+=\max(u,0)`$。整个外层比较保留了 (1886) 的精确质量。

## 170.3　待控制的节点与根节点的增量

对任一节点，$`d`$ 确定一个模 $`d`$ 的等差数列，其下标区间长度为 $`J_d+O(1)`$。步长与所有 $`p\le U`$ 互素。由 [J 引理 2.3](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=8) 和 (1891)，

```math
 A_d/M_d=O(1/D).
 \tag{1894}
```

若 $`R_d>K`$，实际计数除以 $`M_d`$ 与 $`C_i(R_d,\beta(U))`$ 分别等于 $`\rho(U)(1+O(e^{-c_3v^2}))`$，因为两处的长度参数至少为 $`v^2/2`$。全部路径的权重和至多

```math
 \prod_{U<p\le z}(1+1/p)\ll B/D .
 \tag{1895}
```

故这些节点在 (1893) 的损失，除以 $`YV(w_0)`$，为 $`o(B^{-2})`$。称 $`R_d\le K`$ 的节点为末端范围内的节点。只有这类节点需要进一步检查。若它违反

```math
 \sigma_i\bigl(A_d/M_d-C_i(R_d,\beta(U))\bigr)\ge-2D^{-2}v^{-12},
 \tag{1896}
```

称其为偏差节点。[第 172 节](172-paths.md)将证明

```math
 \sum_{R_d\le K}\frac1d\ll\frac{D^2v^7}{B^2},
 \qquad
 \left[\sigma_i\big(C_i(R_d,\beta(U))-A_d/M_d\big)\right]_+
        \ll v^{15}/D^2\qquad(R_d\le K).
 \tag{1897}
```

第一式配合 (1896) 就能控制未出现偏差的节点。对于其余节点，第二式使我们只需要额外节省 $`w`$ 的任意一个固定正幂。

[第 177 节](177-stops.md)将给出停止规则，使 (1893) 中的停止项之和非负，并且没有停止前缀的偏差节点总权为 $`O(w^{-c}D^2/B^2)`$，其中 $`c>0`$ 可以依赖于 $`\delta,\lambda`$。把以上估计代入 (1893)，就得到两种起始类型都满足

```math
 \sigma_i\left(\frac{N(Y,z)}Y
       -V(z) f_i\left(\frac{\log_w Y+g}{\beta(z)}\right)\right)
        \ge -o\bigl(V(w_0)/B^2\bigr).
 \tag{1898}
```

根节点的下界使用 $`f_0`$。由 (1890)，$`\beta(z)=B(1+O(e^{-c_2\sqrt w}))`$，故根节点比值为

```math
 s+\lambda\frac{v^2}{w}+o(v^2/w).
 \tag{1899}
```

又有 $`f_0'(2)=E`$，$`F'(2)=-E/2`$，$`V(z)\sim 1/(Ew)`$，$`V(w_0)/B^2=O(v/w^2)`$。由 $`C<\lambda`$ 即得 (1879)。
