# 159　用少量余数检验整段筛选

固定 $`D\ge2,\ a=1/100,\ K>D`$，让 $`w\to\infty`$。取整数 $`w^a\le J\le w^K`$。在 $`\mathcal J=\{0,\ldots,J-1\}`$ 中，每个素数 $`t\le w^D`$ 指定一类命中位置 $`j\equiv e_t\bmod t`$。令 $`S`$ 为避开 $`t\le w`$ 的全部指定类的位置集合，$`N`$ 为再避开其余指定类后的位置个数。写

```math
 M=JV(w),\qquad r=\log_w J+2-a,\qquad
 \mathcal P=\{t\ \mathrm{prime}:w<t\le w^D\}.
 \tag{1760}
```

类型 $`i=e`$ 时要求 $`r\ge2D`$，类型 $`i=o`$ 时要求 $`r\ge D`$。取任意固定 $`\epsilon>0`$。称以下相应事件为越界。

```math
 N/M<Q_e(r,D)-\epsilon\quad(i=e),\qquad
 N/M>Q_o(r,D)+\epsilon\quad(i=o).
 \tag{1761}
```

**引理 216。** 存在下述随机选取的检验。抽样方案的分布与实际指定的余数无关。

1. 概率 $`1-o(1)`$ 的方案合格。合格方案的检验只用到 $`t\le w`$ 的指定类及 $`\mathcal P`$ 中一些素数的指定类。所用素数的乘积 $`M_0`$ 满足 $`\log M_0=O_D(w)`$。
2. 在任意满足 (1761) 的实际指定下，以 $`1-o(1)`$ 的概率得到合格方案且检验报出异常。
3. 固定任一合格方案，改为让所用素数的指定类独立均匀分布。对任意固定 $`A>0`$，报出异常的概率至多为 $`O_A(w^{-A})`$。

以上结论对所述 $`J`$ 及允许的类型一致。常数另可依赖固定的 $`D,K,a,\epsilon`$。本节证明前两项，[第 160 节](160-moments.md)证明第三项。第 2 项中的随机性来自抽样方案，第 3 项中的随机性来自余数。这两个概率各有用途。

## 159.1　只展开固定层数

给定正整数 $`h`$。用实际素数计算 (1751) 的有限次迭代。开始时取 $`b=D`$，允许 $`x(t)=\log_w t\le b`$。新节点的上端点取 $`x(t)`$，以后只允许严格小于该端点的指数。令 $`P_{e,0}=0,\ P_{o,0}=1`$，递推

```math
 \begin{aligned}
 P_{e,l}(r,b)&=1-\sum_t
   \frac{P_{o,l-1}(r-x(t)+1,x(t))}{t},\\
 P_{o,l}(r,b)&=1-\sum_{t:\,3x(t)\le r}
   \frac{[P_{e,l-1}(r-x(t)+1,x(t))]_+}{t}.
 \end{aligned}
 \tag{1762}
```

两式只用当前可用的 $`t\in\mathcal P`$。对固定 $`l`$，两个函数一致逼近第 158.1 节的 $`Q_{i,l}`$，其中 $`r`$ 在固定紧区间，$`1\le b\le D`$。这是因为素数倒数和在指数区间 $`[1,b]`$ 上一致趋于 $`\log b`$。连续的被积函数族可在紧区间上一致地用阶梯函数逼近，正部运算保持一致逼近，第二行的限制只改变积分上端点。单个素数的质量至多为 $`1/w`$，故端点约定不影响极限。逐层归纳即可。

先取 $`h`$ 足够大，再取 $`w`$ 足够大，则由 (1752)

```math
 |P_{i,h}(r,D)-Q_i(r,D)|<\epsilon/4 .
 \tag{1763}
```

依照 (1762) 展开。类型 $`o`$ 在第二行只保留正部内严格为正的子项。到达的长度为 $`m`$ 的素数列全体记为 $`\mathcal F_m`$，$`0\le m\le h`$，其中 $`\mathcal F_0`$ 仅含空列。全体列由数值递推事先确定。每一列都满足[式 (1759)](158-flow.md)。记

```math
 d_I=\prod_{t\in I}t,\qquad
 s_m=\sum_{I\in\mathcal F_m}1/d_I,\qquad
 m_I=\#\{j\in S:j\equiv e_t\bmod t\ (t\in I)\}.
 \tag{1764}
```

在第 $`h`$ 层，若类型为 $`o`$，令 $`\lambda_h=1`$，否则令 $`\lambda_h=0`$。较早各层都取 $`\lambda_m=1`$。于是 $`P_{i,h}(r,D)=\sum_{m=0}^h(-1)^m\lambda_m s_m`$。

## 159.2　抽样方案

在每一层 $`1\le l\le h`$，对每个 $`t\in\mathcal P`$ 独立地以 $`1/\Delta_t`$ 的概率选取它，其中

```math
 \Delta_t=t(\log w)^2/w,\qquad
 \Delta_I=\prod_{t\in I}\Delta_t .
 \tag{1765}
```

不同层也独立。若 $`I=(t_1,\ldots,t_m)`$ 的每个 $`t_l`$ 都在第 $`l`$ 层被选中，就称 $`I`$ 被选中。空列总被选中。令 $`\mathcal G_m`$ 为 $`\mathcal F_m`$ 中被选中的列，记

```math
 s'_m=\sum_{I\in\mathcal G_m}\Delta_I/d_I,\qquad
 \eta=\frac{\epsilon}{20(h+1)} .
 \tag{1766}
```

方案合格是指下列条件全部成立。

* 各层选取的素数个数之和不超过 $`w/(\log w)^{3/2}`$。
* 每一层所选素数的 $`\Delta_t/t`$ 之和至多为 $`2+\log D`$。
* 每个 $`0\le m\le h`$ 都有 $`|s'_m-s_m|\le\eta`$。

第一项由期望 $`O_{h,D}(w/(\log w)^2)`$ 及马尔可夫不等式以概率 $`1-o(1)`$ 成立。它与 $`\sum_{p\le w}\log p=O(w)`$ 一起给出 $`\log M_0=O_D(w)`$。第二项中期望为 $`\log D+o(1)`$，方差至多为

```math
 \sum_{t\in\mathcal P}\frac{\Delta_t}{t^2}
      \ll_D\frac{(\log w)^2}w .
 \tag{1767}
```

第三项中 $`\mathbb E s'_m=s_m`$。两列只有在某一相同层使用同一素数时才有非零协方差。指定两列相同的层，对每个这样的层，两列权重乘积的期望求和至多为 (1767)。对其他层用 $`(\sum_{t\in\mathcal P}1/t)^2`$ 即可。共有至多 $`2^h`$ 种相同层的选法，故 $`\operatorname{Var}s'_m\ll_{h,D}(\log w)^2/w`$。由切比雪夫不等式，合格的概率趋于 1。

## 159.3　检验内容

记 $`\delta=a/2`$。对每个非空的素数集合 $`U`$，只要它包含在一条 $`\mathcal F_m`$ 中的列里，由 (1759) 及 $`t>w`$ 得到

```math
 \begin{aligned}
 \Delta_U\left(\frac J{d_U}+1\right)
 &\le (\log w)^{2h}\left(\frac Jw+\frac J{w^a}\right)
 \le M w^{-\delta}.
 \end{aligned}
 \tag{1768}
```

这里对集合的两个乘积与对列的定义相同。最后一步用了 $`M\asymp J/\log w`$ 和 $`h`$ 固定。

检验有两类。只要有一个不等式不满足，就报出异常。第一类对每一层要求

```math
 W_m=\sum_{I\in\mathcal G_m}\Delta_I m_I,\qquad
 |W_m-Ms'_m|\le\eta M
 \quad(0\le m\le h).
 \tag{1769}
```

第二类对每个 $`m<h,\ t\in\mathcal P`$ 以及每个模 $`t`$ 的余数 $`v`$ 要求

```math
 H_{m,t,v}=
 \Delta_t\sum_{\substack{I\in\mathcal G_m\\It\in\mathcal F_{m+1}}}
 \Delta_I\#\{j\in\mathcal J:j\equiv v\bmod t,\
                    j\equiv e_q\bmod q\ (q\in I)\}
 \le M w^{-\delta/2}.
 \tag{1770}
```

$`It`$ 表示在列尾添加素数 $`t`$。这里允许 $`j`$ 遍及整个区间，不要求它在 $`S`$ 中。尤其重要的是，(1770) 检查全部 $`v`$，无须知道待添加的素数 $`t`$ 的实际指定类。两类检验在第 $`m`$ 层都只用到前 $`m`$ 层的抽样以及 $`t\le w`$ 的指定类。

## 159.4　逐层替换实际计数

对 $`I\ne\varnothing`$，令 $`S_I`$ 为 $`m_I`$ 中还避开了 $`\mathcal P`$ 内小于列尾素数的全部指定类的位置数。令 $`S_\varnothing=N`$。将命中的位置按最小的新增命中素数分类，就有

```math
 S_I=m_I-\sum_{t\ \text{可用}}S_{It}.
 \tag{1771}
```

右侧包括所有可用的 $`t`$。不同子项涉及的位置互不相交。在类型 $`e`$ 处保留全部子项，在类型 $`o`$ 处仅保留 (1762) 所选的子项。前者仍为等式，后者给 $`S_I`$ 的上界。

现在固定任意实际余数，不对它们作任何分布假设。在第 $`m`$ 层考虑表达式

```math
 X_m=\sum_{l<m}(-1)^l W_l+
      (-1)^m\sum_{I\in\mathcal G_m}\Delta_I S_I .
 \tag{1772}
```

开始时 $`X_0=N`$。对每个保留的 $`I`$ 应用 (1771)，先依 (1762) 取舍子项，暂不在下一层抽样。这样得到的表达式在起点为 $`e`$ 时不超过 $`X_m`$，起点为 $`o`$ 时不小于 $`X_m`$。这是因为列长度每增加 1，类型与符号同时改变。下一层需要估计的非负和为 $`\sum_t Y_t`$，其中

```math
 Y_t=\sum_{\substack{I\in\mathcal G_m\\It\in\mathcal F_{m+1}}}
          \Delta_I S_{It}.
```

仅给定前 $`m`$ 层的抽样结果。若这些层的素数权重和满足第 159.2 节第二项，且至今尚未报出异常，则由子项互不相交及 (1769)、(1770)，

```math
 \sum_tY_t\le W_m\ll_{h,D,\epsilon} M,\qquad
 \Delta_tY_t\le H_{m,t,e_t}\le M w^{-\delta/2}.
 \tag{1773}
```

此处 $`s'_m\le(2+\log D)^m`$。对下一层独立抽样，以 $`\sum_{t\ \mathrm{选中}}\Delta_t Y_t`$ 替换 $`\sum_tY_t`$。条件期望不变，条件方差至多为

```math
 \sum_t\Delta_tY_t^2\ll_{h,D,\epsilon}M^2 w^{-\delta/2}.
 \tag{1774}
```

故这次替换的绝对误差大于 $`\eta M`$ 的条件概率为 $`o(1)`$。替换得到的正是 $`X_{m+1}`$。上述论证没有预先给定以后的抽样，也没有以整套方案合格作为条件。

合并有限多层。除概率 $`o(1)`$ 外，方案合格，且若全程没有报出异常，则各次替换的绝对误差均不超过 $`\eta M`$。到第 $`h`$ 层时，用 $`0`$ 作为 $`S_I`$ 的下界，或用 $`m_I`$ 作为上界，按该层类型选择。结合 (1769) 与合格条件的第三项，得到

```math
 \sigma_i\big(N/M-P_{i,h}(r,D)\big)
       \ge -h\eta-2(h+1)\eta,
 \qquad \sigma_e=1,\quad\sigma_o=-1 .
 \tag{1775}
```

由 (1763) 和 $`\eta`$ 的取值，这与 (1761) 矛盾。因此发生越界时，以趋于 1 的概率会报出异常。引理 216 的前两项证毕。
