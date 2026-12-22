# 173　按素数的大小分配抽样概率

以下在一段包含 $`J`$ 个整数的下标区间 $`0\le j<J`$ 上工作。取 $`M=JV(w_0)`$。给定起始类型 $`i`$ 和参数 $`R`$，满足

```math
 \begin{gathered}
 .8D\le R\le2K,\qquad \log_w J\ge R-g-o(1),\\
 R\ge 2\beta(U)\ \ (i=e),\qquad
 R\ge \beta(U)\ \ (i=o).
 \end{gathered}
 \tag{1917}
```

每个 $`t\le U`$ 的素数有一个指定类。把 $`t\le w_0`$ 的指定类全部保留，避开它们的下标组成集合 $`S`$。还需要处理的素数构成 $`\mathcal P=\{t:w_0<t\le U,\ t\text{ 为素数}\}`$。

令 $`x=x(t)=\log_w t`$。对每个 $`t\in\mathcal P`$ 定义

```math
 c(x)=1-\frac{13\log v+\log x}{v},\qquad
 \Delta_t=\frac{t}{w^{c(x)}},\qquad
 \frac1{\Delta_t}=\frac{w}{xv^{13}t}.
 \tag{1918}
```

最后一个量是每层选取该素数的概率。因为 $`1-12(\log v)/v\le x\le D`$，充分大时有 $`b_0=(1-\delta)/2\le c(x)<1`$ 且 $`w^{c(x)}<w_0<t`$。这里的选择使 $`\log t`$ 与 $`\Delta_t/t`$ 成正比。

## 173.1　提前截断的规则

先写出抽样之前的树。可用素数逐步严格递减，初始上端点为 $`U`$。对已取的列 $`I`$，记

```math
 \begin{gathered}
 d_I=\prod_{t\in I}t,\qquad
 \Delta_I=\prod_{t\in I}\Delta_t,\qquad
 P_I=\sum_{t\in I}c(x(t)),\qquad
 R_I=R-\sum_{t\in I}\beta^-(t),\\
 A=v/\sqrt{\log v},\qquad h=\lceil8v\rceil .
 \end{gathered}
 \tag{1919}
```

用 $`b_I`$ 表示上端点的 $`\beta`$ 值，空列为 $`\beta(U)`$，非空列为最后一个素数的 $`\beta^-`$。令 $`i_I`$ 为当前类型。$`e`$ 型保留全部子项，$`o`$ 型只保留满足 $`R_I>3\beta^-(t)`$ 的子项。沿保留步骤换型。由归纳可知 $`e`$ 型始终有 $`R_I\ge2b_I`$，$`o`$ 型始终有 $`R_I\ge b_I`$，所以 (1888) 适用。

到达第 $`h`$ 层时截断。在此以前，遇到

```math
 R_I\le 10v,\qquad P_I<g+2A
 \tag{1920}
```

同时成立也立即截断。记全部截断列为 $`\mathcal L`$，深度 $`m`$ 的全部保留列为 $`\mathcal F_m`$，其中包括在该层截断的列。自然用尽素数而未触发上述条件的节点仍按普通递推处理，子项和为零。

**引理 230。** 对任一非空保留列 $`I`$，令 $`x`$ 为最后一个素数的指数，则

```math
 \Delta_B\le\Delta_I\le Jw^{-A/2-.4x}
            \qquad(B\subseteq I).
 \tag{1921}
```

并且

```math
 \sum_{I\in\mathcal L}1/d_I=o(D^{-2}v^{-12}).
 \tag{1922}
```

**证明第一式。** 由 (1890) 对 $`x\ge.9`$ 的一致误差和 $`h=O(v)`$，

```math
 \log_w(J/\Delta_I)\ge R_I-g+P_I-o(1).
```

若父节点参数大于 $`10v`$，则 $`R_I>5v`$。又因 $`g<1.5v`$ 及 $`R_I\ge x-o(1)`$，右边至少为 $`A/2+.4x`$。若父节点参数不超过 $`10v`$，父节点未截断，必有 $`P_I\ge g+2A`$，同一结论成立。因为所有 $`\Delta_t>1`$，子集也有此上界。

## 173.2　截断列的总权

第 $`h`$ 层的总权至多为

```math
 \frac{(\sum_{t\in\mathcal P}1/t)^h}{h!}
 \le \frac{(\delta v+o(1))^h}{h!}\ll w^{-8}.
 \tag{1923}
```

这里用 $`8\log(8/e)>8`$。下面处理 (1920)。这些路径的素数可以接近 $`w_0`$，故直接使用每个素数对应的积分区间。对列中的第 $`j`$ 个素数 $`t_j`$ 取连续指数 $`u_j\in[\beta^-(t_j),\beta^+(t_j)]`$，并置

```math
 r_0=R+w^{-1/2},\quad s_0=r_0/\beta(U),\quad
 r_j=r_{j-1}-u_j,\quad s_j=r_j/u_j .
 \tag{1924}
```

由于 $`\beta^+(t)-\beta^-(t)=\beta^-(t)/(t-1)\ll v^{12}/w`$，至多 $`h`$ 步的宽度之和为 $`o(w^{-1/2})`$。对每个前缀 $`I_j`$ 有 $`(1-o(1))w^{-1/2}\le r_j-R_{I_j}\le w^{-1/2}`$。于是每个保留的 $`o\to e`$ 步骤满足 $`r_{j-1}\ge3u_j`$。不同素数的区间仅可能在端点相交，指数递减。因此这些都是第 171 节的连续路径。同一步数的不同素数列对应互不重叠的积分区域，且

```math
 \int_{\beta^-(t)}^{\beta^+(t)}\frac{du}u
       =\log\frac t{t-1}\ge\frac1t .
 \tag{1925}
```

取 $`\epsilon>0`$ 充分小，使 $`2\epsilon<\delta`$、$`\mu\lambda+5\epsilon<\delta-\delta^2/2`$。触发 (1920) 的路径必须经过 $`w^\epsilon\le r\le w^{2\epsilon}`$。与第 172.4 节的论证一样，里面必有一处 $`s_m\le T_*`$，其中 $`T_*`$ 是只依赖 $`\epsilon`$ 的常数。现从起点看到这一步。

设 $`l_j=\log r_j`$，$`q_j=1-(13\log v+l_{j-1})/v`$。在这个前缀内 $`q_j`$ 非负、递增且小于 1，因为 $`r_0\le3K`$、$`r_m\ge w^\epsilon`$。由 (1890)、(1924) 及 $`u_j\le r_{j-1}`$，

```math
 P_{I_m}\ge\sum_{j=1}^m q_j-o(1).
 \tag{1926}
```

若引理 228 的 (1905) 对此步以前各段成立，则对以 $`m`$ 结束的所有后缀分部求和，得到

```math
 \sum_{j=1}^m q_j G(s_j)\le
      \mu\sum_{j=1}^m q_j+\epsilon v .
 \tag{1927}
```

事实上，将左边减去右边的第一项，展开为第一段总和乘以 $`q_1`$，再加各后缀的中心化总和乘以 $`q_j-q_{j-1}`$。非负系数之和为 $`q_m\le1`$。

另一方面，$`l_{j-1}-l_j=G(s_j)\le .71`$，故有精确式

```math
 \begin{aligned}
 \sum_{j=1}^m q_j G(s_j)
  &=\int_{l_m}^{l_0}\left(1-\frac{13\log v+u}{v}\right)\,du
                 -\frac1{2v}\sum_{j=1}^m G(s_j)^2\\
  &\ge (\delta-\delta^2/2-2\epsilon)v-O(\log v).
 \end{aligned}
 \tag{1928}
```

最后一步用 $`l_0\ge\delta v-O(1)`$、$`l_m\le2\epsilon v`$ 和 $`m\le h`$。由 (1926) 至 (1928)，充分大时 $`P_{I_m}>g+2A`$，以后也不会减小。这与 (1920) 矛盾。

因此在上述拆分位置 $`m`$ 以前，必有一段违反 (1905)，概率为 $`O(w^{-c_9})`$，其中 $`c_9>0`$。这一事件只看前缀。末端的 $`r\le11v,\ s\le20v`$，因为最后一个指数至少为 $`.9`$。对每个拆分位置使用 (1906) 后的估计，起点参数为 $`r_0\ge.8D`$。对至多 $`h`$ 个位置求和，再由 (1925)，得到提前截断的总权至多为

```math
 O_\epsilon(w^{-c_9}v^5/D^2)=o(D^{-2}v^{-12}).
```

结合 (1923)，即得 (1922)。证毕。
