# 146　从上界开始时的权重和极限

本节证明[引理 200](145-intervals.md)第一行中边界贡献的形式。计算用到 [J 第 4 至 6 节](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=12)。J 从下界开始，最后一段的指数分界为 2。这里既要处理上界开始，又允许分界在 $`[2,3)`$ 中移动。以下把需要改动的初始分布、素数求和与边界权重分别写出。

## 146.1　连续的选择过程

先只要求 $`o`$ 到 $`e`$ 的一步满足 $`r-x\ge2x`$，即采用 J 所称的标准路径。它包含 (1630) 的全部路径。在 $`x>\lambda`$ 时两个规则完全相同。

记 $`i'`$ 为与 $`i`$ 相反的类型。由 [J 引理 4.2](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=15)，对一个节点的比值 $`s=r/b`$，令

```math
 m_e(s)=s-1,\qquad m_o(s)=\max(2,s-1),\qquad
 W(t)=\frac{t+1}{t^2}.
```

下一步的新比值 $`t=r/x-1`$ 有概率密度

```math
 \mathbf 1_{t\ge m_i(s)}\, W(t)\frac{\phi_{i'}(t)}{\phi_i(s)}.
\tag{1633}
```

这是因为 $`\phi_i(s)=\int_{m_i(s)}^\infty W(t)\phi_{i'}(t)\,dt`$。新指数为 $`x=r/(t+1)`$，新的 $`r`$ 为 $`rt/(t+1)`$。于是 $`\log r`$ 减少 $`g(t)=\log(1+1/t)`$。把原来的正权 $`|dx|/x=dt/(t+1)`$ 除以 (1633)，沿路径相乘，得到

```math
 \text{原权重}=\text{概率权重}\cdot
     \frac{\phi_{i_0}(s_0)}{r_0^2}\frac{r^2}{\phi_i(s)}.
\tag{1634}
```

下标 0 表示起点。起点为 $`e`$ 时最终 $`1.99\le s_0\le2.3`$，在 J 的范围内。起点为 $`o`$ 时更直接。在这个范围，$`\phi_o(s_0)=A,\ m_o(s_0)=2`$。因此第一步的密度是 $`W(t)\phi_e(t)/A`$，$`t\ge2`$。它正是 J 第 4.3 节中从一次再生时刻出发的分布。所谓再生，是说到达 $`o`$ 且比值不超过 3 时，下一步的分布完全相同。

因此在 J 命题 4.5 的证明中，直接从式 (4.25) 开始，不需要补上第一次再生前的路径。初始节点在 $`r_0\to\infty`$ 时不落入任何固定有界区间。J 引理 4.6 的第一种情形本来就从再生时刻出发。其引理 4.8 中等待第一轮开始的时间在此为零，其余证明也适用。两种起点共用的密度和归一因子为

```math
\begin{gathered}
 \pi_e(s)=\phi_e(s)\quad(s\ge2),\qquad
 \pi_o(s)=(1-s^{-2})\phi_o(s)\quad(s\ge1),\\
 M_g=\sum_{i=e,o}\int \pi_i(s)g(s)\,ds .
\end{gathered}
\tag{1635}
```

按 J 引理 4.4，这里的密度还没有归一化成概率。因此 (1635) 中不应再除以两种密度的总积分。

## 146.2　素数与连续指数

令 $`1\le\ell<3`$ 固定，只展开 $`x>\ell`$ 的标准路径。节点的权重为 $`h(d)=1/d`$。将 $`r=r_d,\ s=r/b`$ 用作末端参数。对支集在固定紧区间内的连续函数 $`\Psi_i(r,s)`$，有

```math
 \frac{r_0^2}{\phi_{i_0}(s_0)}
 \sum_d h(d)\Psi_i(r,s)\ \longrightarrow\
 \frac1{M_g}\sum_{i=e,o}\int_0^\infty
 \int_{s<r/\ell}\frac{r^2\pi_i(s)}{\phi_i(s)}
               \Psi_i(r,s)\,ds\,\frac{dr}r .
\tag{1636}
```

左侧的 $`i`$ 指对应节点的类型。右侧的 $`s`$ 在 (1635) 的相应范围内。可乘以固定区间的指示函数。另有

```math
 \sum_{r\le K}h(d)\ll_K B^{-2},\qquad
 \lim_{K\to\infty}\limsup_{z\to\infty}
 B^2\sum_{r>K}h(d)e^{-c_1r}=0\quad(c_1>0).
\tag{1637}
```

这就是 [J 命题 5.5](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=27)在这里的形式。下面核对它的假设和改动。

**分界。** 只须证明 $`\ell=1`$。因为指数严格递减，非空路径的最后一个指数 $`r/s>\ell`$ 就能保证整条路径合格。(1637) 是非负和，缩小范围即可。对 (1636)，直线 $`r=\ell s`$ 在右边的面积测度下为零。用两侧连续函数逼近指示函数，就可加上此条件。连续路径也同样处理。

**第一步。** 仍取 J 式 (5.1) 的 $`S=(\log B)^2`$。经过任一比值超过 $`S`$ 的路径，用 J 引理 5.2 去掉。理由是其后的每个指数都不超过当时的 $`r/S`$，要把 $`r`$ 减半至少需要 $`S/2`$ 步。总权重由 $`\sum_{j\ge S/2}(\log B+O(1))^j/j!`$ 乘以 $`O(B)`$ 控制。没有减半的路径在 (1637) 的尾部有指数衰减。这与初始类型无关。

余下路径至多有 $`N=O((\log B)^3)`$ 步，因为每步的 $`g(t)\gg1/S`$，末端 $`r`$ 仍有正常数下界。给每个允许的素数分配质量

```math
 q(p)=\frac1p\left(\frac{t+1}t\right)^2
                \frac{\phi_{i'}(t)}{\phi_i(s)}.
\tag{1638}
```

[J 命题 5.3](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=25)按宽度 $`h=1/\lceil\exp(c_2\sqrt{\log w})\rceil`$ 的小区间比较这些质量与 (1633)。它只需要 $`\log B\sim\log w`$、起点 $`r_0\asymp B`$、引理 4.2 给出的导数界、支持端点 $`m_i(s)`$ 的变化不超过 $`s`$ 的变化，以及引理 5.1 的素数调和和估计。这里从 $`o`$ 开始时第一个支持端点为 2，恰好在分点上，分母为常数 $`A`$。以后每一步都是该命题证明中的通常转移。于是每步总质量至多为 $`1+\epsilon_w`$，$`\epsilon_w=\exp(-c_3\sqrt{\log w})`$。除以该值并将剩余概率用作终止概率，两种路径可以一起取样。除概率 $`O(\exp(-c_4\sqrt{\log w}))`$ 外，类型、步数相同，两个比值相差至多 $`h`$，两个 $`\log r`$ 相差 $`O(Nh)`$。式 (1634) 此时要乘以 $`(1+\epsilon_w)^m=1+o(1)`$，其中 $`m`$ 为步数。

**比值很大的部分。** J 引理 5.4 需要逐个小区间的概率上界。按孩子的类型写，其两个上界为

```math
 Ch\phi_e(t),\qquad
 Ch\phi_o(t)\big(1-t^{-2}+3hW(t)\big).
\tag{1639}
```

起点为 $`o`$ 时，第一个孩子为 $`e`$。由 (1638) 和 J 式 (5.8)，概率至多为 $`ChW(t)\phi_e(t)/A`$，$`t\ge2`$，故从第一步起就有 (1639)。之后从 $`e`$ 到 $`o`$ 用 $`W(t)(t-1)=1-t^{-2}`$，反向用 $`W(t)\int_1^{t+1}(1-u^{-2})\,du=1`$。如该引理所证，分段及取整在全部 $`N`$ 步只增加因子 $`1+o(1)`$。

因此 J 命题 5.5 的四项证明均适用。具体说，固定紧区间内每一步的原权至多为其概率乘 $`O_K(B^{-2})`$，到达次数有界。于是由 (1635)、J 命题 4.5 和 (1634) 得到 (1636)。在 (1637) 的第二项中，用 (1639) 抵消 $`1/\phi_i`$，J 式 (5.13) 控制 $`r>C\log\log B`$ 的部分，其余用连续路径的引理 4.6。在下文还会用到 J 式 (5.9) 的形式。对一个概率不超过 $`\delta`$ 的路径事件，满足它的全部 $`r\le K`$ 的末端总权至多为 $`(C_K\delta+o(1))B^{-2}`$。

## 146.3　把参考值的偏差传到起点

记 $`V_b`$ 为可用素数上 $`1-1/p`$ 的乘积，$`V_x^-`$ 表示上端点不计入。对 $`b>\lambda`$，把 (1630) 在 $`x=\lambda`$ 处分开。以 $`V_b f_i(r/b)`$ 为比较值，记 $`g_i=f_i-1`$。遇到不允许的下界孩子，把其 $`g_e`$ 取成 $`-1`$。在此只处理 $`x>\lambda`$，故这种情况正对应 $`r/x-1<2`$。利用乘积的逐项展开，单个节点扣除比较值后的余项是

```math
 R_i(r,b)=V_\lambda g_i(r/\lambda)-V_b g_i(r/b)-
 \sum_{\lambda<x\le b}\frac{V_x^-}p g_{i'}(r/x-1).
\tag{1640}
```

端点仍按 (1628) 后的规定。若将乘积换成 $`(E V_0\log w)^{-1}/b`$ 等相应表达式，将素数调和和换成 $`dx/x`$，(1640) 为零。这是 J 式 (6.3) 的积分形式。在所有展开节点上，

```math
 \sum_d h(d)|R_i(r,b)|=o(B^{-2}).
\tag{1641}
```

为核对 [J 引理 6.1](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=29)的适用范围，注意分界从 2 改为固定的 $`\lambda\ge2`$，各段的素数估计仍可用下端点 2。对 $`b\le(\log B)^4`$ 且比值不超过 $`S`$ 的节点，J 式 (6.5) 给 $`r^2|R_i|/\phi_i(s)\ll(\log B)^C\exp(-c\sqrt{\log w})`$。对更大的 $`b`$ 在 $`\sqrt b`$ 分开，下面用 Dickman 函数的衰减，上面用素数定理，得到比任意固定次 $`1/B`$ 更小的界。此处起点 $`\phi_{i_0}(s_0)/r_0^2\asymp B^{-2}`$ 可直接代入 (1634)。超过 $`S`$ 的历史按 J 式 (6.6) 和引理 5.2 的阶乘尾和处理。以上论证还包含起点 $`o`$，其导数权重为正常数，且当 $`s_0<3`$ 时该点省略的孩子在 (1640) 中都已取 $`g_e=-1`$。

令 $`Q_i(r,b)`$ 为 (1630) 的连续版本。各步用 $`dx/x`$，仍保留同一条 $`H`$ 限制。定义

```math
 \delta_i^{(w)}(r)=P_i(r,\lambda)-V_\lambda f_i(r/\lambda),
 \qquad
 \delta_i(r)=Q_i(r,\lambda)-\lambda^{-1}f_i(r/\lambda).
\tag{1642}
```

所需范围为 $`r\ge2\lambda`$（类型 $`e`$）及 $`r\ge\lambda`$（类型 $`o`$）。紧区间内路径长度有界，等号边界的连续测度为零，故 $`\delta_i^{(w)}\to\delta_i`$ 局部一致。若在第 $`m`$ 步首次略去一个孩子，须有 $`r<(m+2)\lambda`$。故与不作省略的完整乘积之差，至多为 $`\sum_{m>r/\lambda-2}(\log\lambda+o(1))^m/m!`$。再用 J 引理 4.1，得到

```math
 |\delta_i^{(w)}(r)|+|\delta_i(r)|\ll\exp(-c r\log(r+2)).
\tag{1643}
```

这也说明 J 引理 6.2 的证明在本分界上成立。

现在迭代 (1630)，每个节点贡献 (1640) 和 (1642) 第一项所定义的偏差。沿路径的符号为 $`\sigma_{i_0}\sigma_i`$。由 (1641)、(1636)、(1637) 和 (1643)，

```math
\begin{aligned}
 &\frac{\sigma_{i_0} r_0^2}{\phi_{i_0}(s_0)}
    (P_{i_0}(r_0,B)-V_B f_{i_0}(s_0))\\
 &\longrightarrow\frac1{M_g}
 \left(\int_{2\lambda}^\infty r\delta_e(r)
              \int_2^{r/\lambda}ds\,dr
  -\int_\lambda^\infty r\delta_o(r)
              \int_1^{r/\lambda}(1-s^{-2})\,ds\,dr\right).
\end{aligned}
\tag{1644}
```

令 $`y=r/\lambda-1`$，写 $`l(y)=\lambda Q_e(\lambda(y+1),\lambda)`$、$`u(y)=\lambda Q_o(\lambda(y+1),\lambda)`$。两个内层积分分别为 $`y-1`$ 与 $`y^2/(y+1)`$，故极限是 $`\lambda I_\lambda/M_g`$，其中

```math
 I_\lambda=\int_1^\infty(y^2-1)(l(y)-f(y+1))\,dy
       -\int_0^\infty y^2(u(y)-F(y+1))\,dy .
\tag{1645}
```

下一节验证 (1635)、(1645) 的值就是 (1625)。

## 146.4　中途停止时需要的局部估计

另记一条 [J 引理 6.5](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=35)在本分界下的结论。若 $`2\le r/b\le2.22`$，对任意充分大的固定 $`b_0`$ 和固定 $`b_1>b_0`$，在 $`b_0-1\le b\le b_1`$ 有

```math
 P_e(r,b)/V_b=f(r/b)+O(1/b)+o_{w\to\infty}(1).
\tag{1646}
```

这里 $`O`$ 的常数不依赖所取窗口。事实上，在连续情形 (1640) 为零，按 (1634) 与 (1643) 计算偏差绝对值，用 J 引理 4.6 的单位区间估计求和，得到 $`Q_e(r,b)=f(r/b)/b+O(b^{-2})`$。具体说，在 $`R\le r_d\le eR`$ 内，去掉起点因子 $`O(b^{-2})`$ 后的上界为 $`O((R+1)R^2\exp(-cR\log(R+2)))`$，可按几何级数分段相加。在固定窗口内再用有限长度的逐项积分逼近及 $`V_b\to1/b`$ 即得 (1646)。
