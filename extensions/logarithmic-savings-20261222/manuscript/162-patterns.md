# 162　符合分数的素数能产生多少偏差

固定[引理 218](161-lines.md)中的乘积集合、$`q`$ 和表上的一个分数 $`A_*/D_*`$。只让 $`p`$ 在 $`\mathcal B`$ 中变化。假设 (1785) 中两个大小条件满足。记

```math
 q_A=q/q_E,\quad H=D_*q_E,\quad
 C_0=\frac{D_* b_q-A_*}{q_A},\quad
 T=\max(H,|C_0|/R).
 \tag{1796}
```

**引理 219。** 给定 $`\sigma_2>0`$。存在固定 $`C_s`$，使得当 $`T>w^{C_s}`$ 时，同时符合所选分数并满足 (1784) 的素数少于 $`\sigma_2 n_p`$ 个。此结论对所有充分小的固定 $`\xi`$，当 $`z`$ 充分大时成立。$`C_s`$ 与 $`\xi`$ 无关。

证明使用 [J 第 9 节](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=53)的两种计数。需要检查的变化有两处。一是允许抽样涉及 $`w`$ 以上的素数，二是除了至多两个位置同时避开第一批指定类以外，还允许指定若干个抽样素数的类。下面给出所需的联合估计。

## 162.1　同时命中的坐标

由符合的定义，$`C_0`$ 是整数，$`(q_A,H)=1`$。对 $`t\mid D_*`$，分子模 $`t`$ 不为零。对 $`t\mid q_E,\ t\nmid D_*`$，由不符合也有相同结论。故

```math
 (C_0,H)=1,\qquad H\le RZ^{10},\qquad
 \frac{|C_0|}{RH}\le\frac1R+\frac{S_q}q Z^{10}\le Z^{12}.
 \tag{1797}
```

忽略 $`p\mid H`$ 的 $`O_{\alpha_0}(1)`$ 个素数。对其余素数，暂时强制 $`p`$ 使用所选分数给出的类。若原本就符合，计数完全不变。取唯一的 $`0\le k_0<p`$ 使 $`C_0+Hk_0\equiv0\pmod p`$，写

```math
 \begin{aligned}
 m_0&=(C_0+Hk_0)/p\in[C_0/p,C_0/p+H),\qquad pm_0\equiv C_0\pmod H,\\
 n&=b_q+q(k_0+pj),\quad D_*n-A_*=p q_A(m_0+Hj).
 \end{aligned}
 \tag{1798}
```

每个 $`p`$ 恰对应一个 $`m_0`$。使用 (1788)，这次取 $`Q_-=q`$。由第 161.2 节的区间比较，(1784) 仍导致共用区间在 $`\epsilon/2`$ 下越界。

若引理结论不成立，由引理 216 前两项，对 $`z`$ 充分大，存在同一套合格抽样方案，使至少 $`\sigma_2 n_p/2`$ 个未忽略的素数报出异常。固定这套方案。令

```math
 T_0=\prod_{\substack{t\mid M_0\\t\mid H}}t,\qquad T_1=M_0/T_0 .
```

这些乘积只取素数。$`T_0`$ 的每个素因子都整除 $`H`$，$`(T_1,HT_0)=1`$，且 $`T_0T_1=\exp(O_D(w))=R^{o(1)}`$。所有 $`q`$ 的素因子均大于 $`w^D`$。由 (1798)，检验使用的命中类由以下同余式给出。

```math
 \begin{cases}
 k_0+pj\equiv(a_t-b_q)q^{-1}\pmod t,& t\mid T_0,\\
 p q_A(m_0+Hj)\equiv D_*a_t-A_*\pmod t,& t\mid T_1 .
 \end{cases}
 \tag{1799}
```

第二行中 $`t\nmid D_*`$，所以乘法可逆。记号 $`p`$ 在这里的各个模数下都是单位。

## 162.2　当 $`H\le R^{4/5}`$

所有 $`m_0`$ 落在长度为 $`Y_1\asymp H+\xi |C_0|/R`$ 的同一区间 $`I`$ 中，且 $`(m_0,H)=1`$。固定 $`m_0`$ 后，$`C_0/p`$ 须落在长度为 $`H`$ 的区间中。由其导数，可能的 $`p`$ 落在长度为 $`O(X_1)`$ 的区间中，其中

```math
 X_1=\min(\xi R,R^2H/|C_0|),\qquad
 X_1Y_1\ll\xi RH,\quad Y_1\gg\xi T,\quad X_1=R^{1-o(1)} .
 \tag{1800}
```

若 $`C_0=0`$ 只取第一项。最后一式用 (1797)。规定 $`p\bmod T_1`$ 的单位类和 $`k_0\bmod T_0`$ 的任意一类。由

```math
 p m_0\equiv C_0+Hk_0\pmod{HT_0},
```

这就规定了 $`p`$ 模 $`HT_0T_1`$ 的一个单位类。因模数至多 $`R^{4/5+o(1)}`$，由 [J 引理 2.2](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=6) 的 Brun–Titchmarsh 上界，每种选择下的素数个数至多为

```math
 O\left(\frac{X_1}{\log R\ \varphi(H)T_0\varphi(T_1)}\right).
```

定义一个有限正测度 $`\nu`$。对 $`m\in I\cap\mathbb Z,\ (m,H)=1`$ 的每一个值赋予质量 $`H/(\varphi(H)Y_1)`$。在此值下，$`p\bmod T_1`$ 的单位类及 $`k_0\bmod T_0`$ 的任意类独立均匀分布，$`p\bmod T_0`$ 由 $`pm\equiv C_0\pmod{T_0}`$ 确定。用 (1799) 给出各命中类，把 $`m_0`$ 换成 $`m`$。由 (1800)，对检验所能区分的任何事件 $`\mathcal A`$，

```math
 \frac{\#\{p\in\mathcal B:p\nmid H,\ \mathcal A\text{ 成立}\}}{n_p}
       \le C_{\rm dom}\,\nu(\mathcal A).
 \tag{1801}
```

这是将上述素数个数除以 $`n_p\gg\xi R/\log R`$，再逐项比较。常数 $`C_{\rm dom}`$ 独立于充分小的固定 $`\xi`$。

对 $`\sigma_2/(4C_{\rm dom})`$ 使用[引理 217](160-moments.md)，确定 $`k,\zeta`$。为验证该引理的条件，固定至多两个位置，要求它们都避开 $`t\le w`$ 的命中类。另外，固定至多 $`kh`$ 个抽样素数的命中类。给定 $`m`$ 后，所有 $`t\mid T_0`$ 通过独立均匀的 $`k_0\bmod t`$ 给出恰好所需的独立均匀因子。这些因子与 $`m`$ 的值无关。

现在固定 $`p\bmod T_1`$ 的单位类。由 (1799) 第二行，整除 $`T_1`$ 的那部分已指定命中类的抽样素数，共同给 $`m`$ 指定模 $`l`$ 的一类，其中 $`l`$ 为它们的乘积，$`l\le w^{Dkh}`$。对 $`t\le w,\ t\mid T_1`$，另有 $`\nu_t`$ 个禁止的 $`m`$ 类，$`\nu_t`$ 恰是所选位置模 $`t`$ 的不同余数个数。若任何局部因子为零，实际条件也不可能满足。其余情形下，令 $`d`$ 为这些 $`t`$ 中若干个的无平方因子乘积。计算在模 $`l`$ 的指定类内，同时落入每个 $`t\mid d`$ 的禁止类，且与 $`H`$ 互素的 $`m`$ 的个数，得到

```math
 \frac{Y_1\varphi(H)}{Hl}
      \prod_{t\mid d}\frac{\nu_t}t
 + O\left(\tau(H)\prod_{t\mid d}\nu_t\right).
 \tag{1802}
```

这里 $`(l,d)=(ld,H)=1`$，故只要对 $`H`$ 的因子作容斥，再用中国剩余定理。每个类的取整误差至多为 1。

应用 [J 引理 2.1](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=6)，令筛法的等级为 $`w^{A_1}`$，固定 $`A_1`$ 充分大使相对主项误差至多为 $`\zeta/2`$。局部密度至多为 $`2/t`$，在 2 处至多为 $`1/2`$。余项加权之和为 $`O(\tau(H)w^{A_2})`$，其中 $`A_2`$ 只依赖 $`A_1`$ 及该引理的绝对常数。这由 (1802) 中 $`\prod_{t\mid d}\nu_t\le\tau(d)`$ 立即得到。保留比例的乘积 $`\gg(\log w)^{-2}`$，而 $`\tau(H)H/\varphi(H)\ll Y_1^{1/4}`$，故相对余项至多为

```math
 O\big(Y_1^{-3/4}w^{A_2+Dkh}(\log w)^2\big)
 \ll_\xi w^{A_2+Dkh-3C_s/4}(\log w)^2=o(1)
 \tag{1803}
```

只须先选 $`C_s>2(A_2+Dkh)+10`$。乘以 $`m`$ 的质量以后，主项是 $`l^{-1}\prod_{t\le w,\,t\mid T_1}(1-\nu_t/t)`$。它与固定的单位类无关。再计入 $`T_0`$ 的精确因子，得出引理 217 要求的全部联合估计，包括所选位置和所指定的类均为空的情形。因此 (1801) 给出的异常比例小于 $`\sigma_2/4`$，与第 162.1 节所得的比例矛盾。

## 162.3　当 $`R^{4/5}<H\le R Z^{10}`$

把 $`\mathcal B`$ 所在的实区间等分，使每一段中 $`C_0/p`$ 的变化量至多为 $`H`$。由 (1797)，只需 $`Z^{O(1)}=R^{o(1)}`$ 段。若段长为 $`X`$，该段内的 $`m_0`$ 落在一个长度 $`Y_2\le3H`$ 的区间中。在这两个区间所成的矩形内固定

```math
 p\bmod T_0,\quad k_0\bmod T_0,\quad p\bmod T_1,\quad m_0\bmod T_1 .
 \tag{1804}
```

两处 $`p`$ 都取单位类，另两处任意，选择总数 $`M_{\rm pat}=T_0\varphi(T_0)T_1\varphi(T_1)=R^{o(1)}`$。令 $`N_0=HT_0`$，其中 $`\varphi(N_0)=\varphi(H)T_0`$。

暂时允许 $`p`$ 为整数。对每个与 $`HT_1`$ 互素的无平方因子整数 $`d\le R^{1/10}`$，计算满足 (1804)、$`d\mid p`$ 和 $`pm_0\equiv C_0+Hk_0\pmod{N_0}`$ 的整数对。由 [J 引理 A.1 式 (A.5)](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=74)，数目为

```math
 \frac{XY_2\varphi(N_0)}{dT_1^2N_0^2\varphi(T_0)}
       +O(R^{3/5+o(1)}).
 \tag{1805}
```

这一步只要求 $`(C_0,H)=1`$，$`T_0`$ 无平方因子且其素因子都整除 $`H`$，$`(T_1,HT_0)=1`$，以及上面列明的大小界和 $`X\ll R`$。因而抽样后使用的模数完全适用。

对第一坐标作上界筛选，排除所有不整除 $`HT_1`$ 且至多为 $`R^{c_2}`$ 的素数因子。取足够小的固定 $`c_2>0`$，等级为 $`R^{1/10}`$。由 (1805) 每个相交密度为 $`1/d`$，J 引理 2.1 的余项之和至多为 $`R^{7/10+o(1)}`$。主项的筛选比例至多为

```math
 O\left(\frac1{\log R}\frac H{\varphi(H)}
                              \frac{T_1}{\varphi(T_1)}\right).
```

乘上 (1805) 中 $`d=1`$ 的主项，用 $`Y_2\le3H`$。每段每种选择对应的素数个数至多为

```math
 O\left(\frac{X}{M_{\rm pat}\log R}\right)+O(R^{9/10}).
 \tag{1806}
```

因为每个实际素数都有 (1798) 中的整数对，这个上界容许矩形内多算其他点。全部余项之和为 $`R^{9/10+o(1)}=o(n_p)`$，而各段总长为 $`O(\xi R)`$。故异常素数的比例至多为 (1804) 中异常选择的均匀比例乘以绝对常数，再加上 $`o(1)`$。

令 (1804) 均匀分布。给定两个单位类后，在 $`T_0`$ 的素因子上用 $`k_0`$，在 $`T_1`$ 的素因子上用 $`m_0`$，由 (1799) 及中国剩余定理，各个命中类独立均匀。引理 216 第三项给出异常选择的比例为 $`o(1)`$。这再次矛盾，引理 219 证毕。

## 162.4　整个集合的结论

对各个 $`q`$ 和表中的每个分数应用引理 219。同一段内 $`p`$ 的倒数之比至多为 2。因此除去整个乘积集合中权重比例至多 $`\sigma+2F_0\sigma_2`$ 的选择以外，凡有 (1784)，均有表中的一个分数满足 $`T\le w^{C_s}`$ 以及 (1785)。特别地，

```math
 \begin{gathered}
 D_*\le w^{C_s},\qquad |A_*|\le Yw^{C_s+2},\\
 t\mid pq,\quad x(t)>C_s
 \quad\Longrightarrow\quad t\text{ 符合 }A_*/D_* .
 \end{gathered}
 \tag{1807}
```

确实，$`q_E\le H\le w^{C_s}`$，$`p`$ 本身符合分数。由 (1796)，$`|A_*|\le D_*q+q_A R w^{C_s}\le2Yw^{C_s}`$。这给出[第 148.4 节](148-errors.md)停止规则所需的全部算术条件。
