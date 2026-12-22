# 161　从检验结果得到一张有限的分数表

这里把[引理 216](159-sampling.md)用于 [J 第 8 节](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=43)的代数论证。直接检验末端所需的全部计数，无须另选一对相邻节点。

## 161.1　取值范围

沿用[第 157 节](157-arbitrary.md)的 $`D,w,B,a`$。固定 $`K>2D+2,\ C_{\rm len}>0,\ \alpha_0>0`$。按[第 148.2 节](148-errors.md)划分素数小段，宽度参数为 $`0<\xi\le1`$。指定至多 $`C_{\rm len}\log B`$ 个小段，允许重数。每段选出相应数目的互异素数，按递减次序排列。全体选择组成一个乘积集合。假设全部所用小段均在 $`(w^D,z]`$ 中。

指定一段只用一次的素数 $`p`$，其余素数的乘积为 $`q`$。记 $`p\in\mathcal B,\ q\in\mathcal Q`$，令 $`R`$ 为 $`\mathcal B`$ 的下端点，$`n_p=\#\mathcal B`$，$`S_q`$ 为其余各段上端点的乘积，按重数计。要求

```math
 \begin{gathered}
 z^{\alpha_0}\le R\le z^{1/100},\quad
 n_p\asymp \xi R/\log R,\quad
 1\le S_q/q\le(1+\xi)^{C_{\rm len}\log B},\\
 J_{pq}=Y/(pq),\quad r_{pq}=\log_w J_{pq}+2-a\le K,\qquad
 r_{pq}\ge
 \begin{cases}
  2D,&i=e,\\
  D,&i=o
 \end{cases}
 \quad\text{对所有选择成立}.
 \end{gathered}
 \tag{1783}
```

类型 $`i`$ 固定。集合内的概率按 $`1/(pq)`$ 成比例分配。$`p,q`$ 的选择独立。取 $`1\le b_q\le q`$ 为同时命中 $`q`$ 的各个指定类的代表。记 $`R_{pq}`$ 为区间 $`[1,Y]`$ 中同时命中 $`pq`$ 的各个指定类，且避开 $`t\le w^D`$ 的全部指定类的数目。令 $`\sigma_e=1,\ \sigma_o=-1`$。给定固定 $`\epsilon>0`$，称以下情况为计数越界。

```math
 \sigma_i\left(\frac{R_{pq}}{J_{pq}V(w)}-Q_i(r_{pq},D)\right)<-\epsilon .
 \tag{1784}
```

对于既约分数 $`A_*/D_*,\ D_*>0`$，称素数 $`t`$ 符合这个分数，若 $`D_*a_t\equiv A_*\pmod t`$。这蕴含 $`t\nmid D_*`$。令 $`q_E`$ 为 $`q`$ 的素因子中不符合者的乘积，令 $`Z=\exp(L/\log L)`$。

**引理 218。** 给定 $`0<\sigma<1`$，在充分小的固定 $`\xi`$ 下，当 $`z`$ 充分大，每个上述集合有一张至多 $`F_0`$ 个既约分数的表。对集合中除去至多 $`\sigma`$ 的权重以后的所有选择，凡有 (1784)，必有表上一个分数满足

```math
 p\text{ 符合 }A_*/D_*,\qquad
 D_*q_E\le RZ^{10},\qquad |A_*|\le S_q RZ^{10}.
 \tag{1785}
```

这里 $`F_0`$ 与 $`\xi`$ 无关。例外比例相对于整个集合计算。

**证明。** 记 $`\alpha=(\log R)/L`$，则由 (1783) 和 $`Y=z^{2+o(1)}`$，

```math
 q,\ S_q=z^{2-\alpha+o(1)},\qquad
 \#\mathcal Q\ge S_q/Z^{o(1)} .
 \tag{1786}
```

第二式中，若某段上端点为 $`P_j`$，要选取 $`m_j`$ 个素数，则其素数个数 $`n_j\gg_\xi P_j/\log P_j`$ 至少为 $`2m_j`$。由唯一分解，选择数为 $`\prod_j\binom{n_j}{m_j}\ge\prod_j(n_j/2)^{m_j}/m_j!`$，相对于 $`S_q`$ 的损失的对数至多 $`O_\xi((\log L)^2)=o(\log Z)`$。

预先把满足 $`D_*\le RZ^{10},\ |A_*|\le S_qRZ^{10}`$ 且至少有 $`c n_p`$ 个 $`p`$ 符合的所有既约分数放入表中，其中 $`c=\sigma/2^{15}`$。同时符合两个不同分数的素数整除二者交叉相乘之差。它的绝对值至多为 $`2S_qR^2Z^{20}=z^{2+\alpha+o(1)}`$，故处在该段的这种素数只有 $`O_{\alpha_0}(1)`$ 个。如果表中有 $`\lceil 2/c\rceil`$ 个分数，仅扣除两两交集就得出其并集超过 $`n_p`$，矛盾。可以取 $`F_0=\lceil2/c\rceil`$。

## 161.2　共用区间与抽样方案

假设计数越界且表上没有分数满足 (1785) 的选择的权重比例大于 $`\sigma`$，记这些选择为 $`\mathcal E`$。把 $`q`$ 按端点比不超过 $`1+\xi`$ 的数值区间分组，共需 $`O(1+C_{\rm len}\log B)`$ 组。由 (1783)、(1786)，少于 $`S_q/Z`$ 个数的各组的总权重比例为 $`o(1)`$，因为 $`1/q`$ 在全部组中变化的倍数只有 $`Z^{o(1)}`$。故某一余下的组 $`\mathcal C`$ 的条件权重比例至少为 $`\sigma/2`$。在 $`\mathcal B\times\mathcal C`$ 内改按个数算，$`\mathcal E`$ 的比例仍至少为 $`\sigma/8`$。

同时命中 $`p,q`$ 的正整数为

```math
 n=b_q+q(s_p(q)+pj),\quad j\ge0,\quad
 s_p(q)\equiv(a_p-b_q)q^{-1}\pmod p,\quad 0\le s_p(q)<p .
 \tag{1787}
```

首项介于 $`1`$ 与 $`pq`$ 之间。若 $`Q_-`$ 是这一组的数值下端点，取整个组共用的整数长度

```math
 J=\left\lceil\frac{Y}{R Q_-}\right\rceil,\qquad
 r^*=\log_w J+2-a .
 \tag{1788}
```

则 $`w^a\le J\le w^{K+1}`$，$`r^*\ge r_{pq}`$，且两者相差 $`o(1)`$。把实际的 $`j`$ 区间换成 $`0\le j<J`$，多出的长度为 $`O(\xi J+1)`$。用长度为 $`O(\xi J)`$ 且至少为 $`w^{a/2}`$ 的区间覆盖多出部分。仅考虑 $`t\le w`$ 的筛选，由 [J 式 (2.5)](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=8)，增加的计数至多为 $`O_a(\xi JV(w))`$。分母的相对变化为 $`O(\xi)`$，原比值也由同一上界控制。由 $`Q_i`$ 在紧区间上的一致连续性，当 $`\xi`$ 充分小时，(1784) 使共用区间满足[式 (1761)](159-sampling.md)，阈值取 $`\epsilon/2`$。

现在对整组使用同一个随机方案。由引理 216 前两项及期望的可加性，存在合格方案，使属于 $`\mathcal E`$ 且检验报出异常的数对至少占 $`\sigma/16`$，记这些数对为 $`\mathcal I`$。这时才按 $`(q,b_q)\bmod M_0`$ 再分组。因 $`\log M_0=O_D(w)=o(\log Z)`$，至多分成 $`Z^{o(1)}`$ 组。少于 $`S_q/Z^3`$ 个数的组占 $`\mathcal C`$ 的比例趋于零，故某个保留组 $`\mathcal C'`$ 中，$`\mathcal I`$ 的比例至少为 $`\sigma/32`$。

固定 $`p`$。在组 $`\mathcal C'`$ 中，检验仅取决于 $`s=s_p(q)\bmod M_0`$，因为它使用的每个命中类为

```math
 e_t\equiv(a_t-b_q-qs)(pq)^{-1}\pmod t,\qquad t\mid M_0 .
 \tag{1789}
```

这里和以下凡以 $`t`$ 为模数取类，$`t`$ 均为素数。所有所用素数都不超过 $`w^D`$，所以 (1789) 中 $`s`$ 的系数为单位。让 $`s`$ 取遍模 $`M_0`$ 的全部余数，所得各类恰好独立均匀。由引理 216 第三项，能报出异常的 $`0\le s<p`$ 构成一个集合 $`\mathcal T_p`$，大小 $`K_p`$ 满足

```math
 K_p\ll p w^{-10}+M_0\le p/L^7 .
 \tag{1790}
```

取 $`c_1=\sigma/128`$。至少 $`c_1`$ 比例的 $`q\in\mathcal C'`$ 各有至少 $`c_1 n_p`$ 个 $`p`$ 使 $`(p,q)\in\mathcal I`$。把这些 $`q`$ 对应的整点组成集合 $`\mathcal X`$。于是

```math
 \#\mathcal X\ge S_q/Z^4,\quad
 \#\{p:(p,q)\in\mathcal I\}\ge c_1 n_p
       \quad((q,b_q)\in\mathcal X),\quad
 \sum_{p\in\mathcal B}K_p\le n_pR/L^6 .
 \tag{1791}
```

每个这样的数对都给出 $`b_q\equiv a_p-sq\pmod p`$，其中 $`s\in\mathcal T_p`$。

## 161.3　整点所在的直线

式 (1791) 是 [J 式 (8.25)](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=50)所需的三个条件。下面给出从这些条件推出矛盾的过程。

令 $`d_0=\lfloor R/L^2\rfloor`$。选总次数不超过 $`d_0`$ 的非零整系数多项式 $`P(X_1,X_2)`$，使每个 $`p\in\mathcal B,\ s\in\mathcal T_p`$ 都有

```math
 P(X_1,a_p-sX_1)\equiv0\pmod p
 \quad\text{作为多项式成立}.
```

每条直线要求至多 $`d_0+1`$ 个线性同余式，未知系数有 $`N_0=\binom{d_0+2}2`$ 个。令所有同余式的值所能组成的向量数为 $`I_0`$，则 $`I_0\le\prod_p p^{(d_0+1)K_p}`$。在边长 $`\lceil I_0^{1/N_0}\rceil`$ 的整数立方体中找两个值相同的系数向量，相减即得所需多项式。由 (1791)，系数绝对值的最大值 $`H_P`$ 满足

```math
 \log(2H_P)\ll1+d_0^{-1}\sum_p K_p\log p=O(R/L^4).
 \tag{1792}
```

若 $`P(q,b_q)\ne0`$，则其绝对值的对数至多为 $`\log N_0+\log H_P+d_0\log S_q=O(R/L)`$。对 $`\mathcal X`$ 中的每一点，它却被至少 $`c_1n_p`$ 个不同的素数整除，这些素数的乘积的对数至少为 $`c_1n_p\log R\gg_{\xi,c_1}R`$。所以 $`P`$ 在 $`\mathcal X`$ 上处处为零。

由 [J 引理 8.3](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=45)，落在非直线的不可约分支上的整点数至多为

```math
 O\big(d_0^4(1+S_q^{2/3})\big)=o(S_q/Z^4).
```

这里 $`R^4 S_q^{-1/3} Z^4=z^{(13\alpha-2)/3+o(1)}\to0`$。直线至多有 $`d_0`$ 条，故其中一条至少含有 $`N\ge S_q/(R Z^6)`$ 个所选点。每个 $`q`$ 只取一个 $`b_q`$，故这条线不竖直。由两个整点可写出其方程

```math
 D'b_q=A'q+B',\qquad D'>0,\quad (A',D')=1,
 \qquad D',A',B'\in\mathbb Z .
 \tag{1793}
```

不同点之间的差向量是 $`(D',A')`$ 的整数倍。由两坐标范围至多为 $`S_q`$，

```math
 D',|A'|\ll S_q/N\ll R Z^6,\qquad |B'|\ll S_q R Z^6 .
 \tag{1794}
```

将截距约成 $`B'/D'=A_*/D_*`$，令 $`g=(B',D')`$。由 (1793)，$`g\mid q`$。若 $`t\mid q,\ t\nmid g`$，在 (1793) 中模 $`t`$ 除以 $`g`$ 即知 $`t`$ 符合截距。因此对直线上每一个所选点，$`q_E\mid g`$，有 $`D_*q_E\le D'\le RZ^{10}`$。分子也符合 (1785) 的要求。

## 161.4　符合截距的素数个数

忽略 $`\mathcal B`$ 中整除 $`D'`$ 的 $`O_{\alpha_0}(1)`$ 个素数。若其余的 $`p`$ 不符合截距，则

```math
 (A'/D'+s)q\equiv a_p-B'/D'\pmod p,\qquad s\in\mathcal T_p
```

的右边非零。每个 $`s`$ 至多允许一个模 $`p`$ 的 $`q`$ 类。在该直线上，记能满足同余式的所选点数为 $`N_p`$。在这里仅对不符合截距且未被忽略的素数求和。两个不同点的 $`q`$ 之差非零，绝对值至多为 $`S_q`$，可被这一段中至多 $`O_{\alpha_0}(1)`$ 个素数整除。按同余类计算有序点对，在各个类的个数上用柯西不等式，得到

```math
 \left(\sum_pN_p\right)^2
 \le\left(\sum_p K_p\right)
            \left(O_{\alpha_0}(N^2)+\sum_pN_p\right).
 \tag{1795}
```

右边除以 $`n_p^2 N^2`$，用 $`\sum_pN_p\le n_pN`$ 和 (1791)，至多为

```math
 O_{\alpha_0}\left(\frac{R}{n_pL^6}+\frac R{NL^6}\right)=o(1),
```

因为 $`R^2Z^6/S_q=z^{3\alpha-2+o(1)}`$。于是这些素数在直线上只能提供 $`o(n_pN)`$ 个属于 $`\mathcal I`$ 的数对。被忽略的素数只提供 $`O_{\alpha_0}(N)`$ 个。由 (1791)，至少有 $`(c_1-o(1))n_p`$ 个素数符合截距。所以截距必在预先确定的表中。对这条直线上符合截距的数对，已证明 (1785)。这与 $`\mathcal I\subseteq\mathcal E`$ 及 (1791) 矛盾。引理 218 证毕。
