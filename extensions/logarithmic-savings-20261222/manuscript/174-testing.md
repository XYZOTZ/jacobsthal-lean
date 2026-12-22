# 174　用首次出现异常以前的条件期望检验实际计数

沿用[第 173 节](173-rates.md)的区间和树，令 $`N_{\rm in}`$ 为其中避开全部指定类的整数个数。在本节，余数任意给定，随机性只来自选取素数。

**引理 231。** 有一种检验，对任何满足 (1917) 的参数，若

```math
 \sigma_i\big(N_{\rm in}/M-C_i(R,\beta(U))\big)<-D^{-2}v^{-12},
 \tag{1929}
```

则随机抽到合格方案且检验报出异常的概率至少为 $`w^{-60}`$。每个合格方案只用到一组素数的余数，这组素数的乘积 $`M_0`$ 满足 $`\log M_0\ll w/v^{10}`$。对固定的合格方案，[第 175 节](175-variance.md)将证明均匀独立取余数时的异常概率为 $`O(w^{-500})`$。

## 174.1　合格方案

在每一层 $`1,\ldots,h`$，对每个 $`t\in\mathcal P`$ 以概率 $`1/\Delta_t`$ 选取它。各素数和各层的选择相互独立。称一列被选中，若每个素数在它所占的层上都已选中。第 $`m`$ 层保留且选中的列组成 $`\mathcal G_m`$，包括 $`\mathcal G_0=\{\varnothing\}`$。

按 $`\lfloor\log x(t)\rfloor`$ 把素数分成至多 $`\lceil v\rceil+3`$ 组。要求每一层的每一组内，选中素数的 $`\Delta_t/t`$ 之和至多为 3。满足这个要求的方案称为合格方案。每组的期望至多为 $`1+o(1)`$，由 Mertens 公式得到。每一个独立加数 $`X`$ 介于 0 和 $`w^{-b_0}`$ 之间。利用 $`e^{w^{b_0}X}\le1+(e-1)w^{b_0}X`$，指数矩估计给出不合格的总概率至多为

```math
 O\big(v^2\exp(-w^{b_0})\big).
 \tag{1930}
```

对任意 $`m`$ 个已检查的层，只要这些层均满足要求，按层的顺序组成全部严格递减的选中列，不附加保留条件，就有

```math
 \sum_I\frac{\Delta_I}{d_I}
   \le 3^m\binom{\lceil v\rceil+3+m}{m}\le w^{16}.
 \tag{1931}
```

这是因为组号非增，固定组号后可按层独立求和，且 $`m\le h=\lceil8v\rceil`$，$`8\log3+9\log2<16`$。由 (1918)，$`\log t=(w/v^{12})\Delta_t/t`$。对全部层、全部组求和，再计入 $`t\le w_0`$ 的全部素数，所得不同素数的乘积即为 $`M_0`$，且

```math
 \log M_0\ll w_0+(w/v^{12})v^2\ll w/v^{10}.
 \tag{1932}
```

## 174.2　检验内容

对一列 $`I`$，以 $`m_I`$ 表示 $`S`$ 中同时命中该列全部指定类的下标个数。对 $`\mathcal B=\mathcal G_m`$ 和 $`\mathcal B=\mathcal G_m\cap\mathcal L`$ 分别要求

```math
 s'(\mathcal B)=\sum_{I\in\mathcal B}\frac{\Delta_I}{d_I},\qquad
 W(\mathcal B)=\sum_{I\in\mathcal B}\Delta_I m_I,\qquad
 |W(\mathcal B)-Ms'(\mathcal B)|\le Mw^{-6}.
 \tag{1933}
```

还对 $`m<h,\ t\in\mathcal P`$ 和每个 $`b\bmod t`$ 要求

```math
 \begin{aligned}
 H_{m,t,b}
 &=\Delta_t\!\!\sum_{\substack{I\in\mathcal G_m\\It\in\mathcal F_{m+1}}}
       \Delta_I\,\#\{0\le j<J:j\equiv b\bmod t,\
                 j\equiv a_q^{\rm in}\bmod q\ (q\in I)\}\\
 &\le Mw^{25}.
 \end{aligned}
 \tag{1934}
```

其中 $`It`$ 表示在列尾添加 $`t`$，$`a_q^{\rm in}`$ 是素数 $`q`$ 的下标指定类。(1934) 不使用 $`S`$ 的限制，也无须知道 $`t`$ 的实际指定类，因为逐一检验了每个 $`b`$。因此只需知道模 $`M_0`$ 的余数信息。任何一项不满足就报出异常。

## 174.3　只在已经通过检验的节点向下计算

令 $`S_I`$ 表示 $`m_I`$ 中再避开 $`\mathcal P`$ 中所有小于列尾素数的指定类的位置数。空列取 $`S_\varnothing=N_{\rm in}`$。定义带符号的差

```math
 Z_m=\sum_{I\in\mathcal G_m}\Delta_I\sigma_{i_I}
       \left(S_I-\frac{M}{d_I}C_{i_I}(R_I,b_I)\right).
 \tag{1935}
```

$`Z_m`$ 只在证明中使用，检验无须计算它。令 $`E_m`$ 表示到第 $`m`$ 层为止，各层的分组要求和 (1933)、(1934) 均成立。记 $`\mathbb E_m`$ 为给定前 $`m`$ 层抽样后的条件期望。若 $`E_m`$ 成立，则对 $`0\le m\le h`$ 有

```math
 Z_m\ge\mathbb E_m Z_{m+1}
       -O(Mw^{-6})-O\big(Ms'(\mathcal G_m\cap\mathcal L)\big),
 \qquad Z_{h+1}=0.
 \tag{1936}
```

事实上，对未截断的列按最小新增命中素数展开 $`S_I=m_I-\sum_{t\ {\rm 可用}}S_{It}`$。结合 (1888)，用 $`C_e(R_I,\kappa)\le1\le C_o(R_I,\kappa)`$，单列贡献至少为

```math
 \Delta_I\sigma_{i_I}(m_I-M/d_I)+
 \sum_{It\in\mathcal F_{m+1}}\Delta_I\sigma_{i_{It}}
        \left(S_{It}-\frac M{d_{It}}C_{i_{It}}(R_{It},b_{It})\right).
```

后一项对各列求和就是 $`\mathbb E_m Z_{m+1}`$，因为下一层选取的概率正好抵消新增的 $`\Delta_t`$。同一层的符号相同，前一项由 (1933) 的两个检验相减，损失至多为 $`2Mw^{-6}`$。截断列用 $`0\le S_I\le m_I`$、$`C_{i_I}=O(1)`$ 和 (1933) 的第二个检验。这就得到 (1936)。

接着给出条件二次矩估计。若 $`E_m`$ 成立且 $`m<h`$，则

```math
 \mathbb E_m |Z_{m+1}|^2\ll M^2 w^{42}.
 \tag{1937}
```

先考虑真实计数。令

```math
 Y_t=\sum_{\substack{I\in\mathcal G_m\\It\in\mathcal F_{m+1}}}
                   \Delta_I S_{It}.
```

每一列的子项两两不交，所以 $`\sum_tY_t\le W(\mathcal G_m)\le 2Mw^{16}`$，且 $`\Delta_tY_t\le H_{m,t,a_t^{\rm in}}\le Mw^{25}`$。下一层的选中和 $`\sum_{t\ {\rm 选中}}\Delta_tY_t`$ 的条件期望为 $`\sum_tY_t`$，方差至多为 $`\sum_t\Delta_tY_t^2\le 2M^2w^{41}`$。对于比较项，把 $`S_{It}`$ 换成 $`M|C_{i_{It}}|/d_{It}`$。此时 $`Y_t\ll M w^{16}/t`$，故总和为 $`O(Mw^{16}v)`$，且 $`\Delta_tY_t\ll Mw^{16}`$。合并两个二次矩即得 (1937)。

## 174.4　偏差被发现的概率

令 $`p_*=\Pr(E_h^c)`$。若第零层已经失败，检验必报异常。其余情形在 (1936) 乘以 $`\mathbf1_{E_m}`$ 后取期望。由 (1937) 和柯西不等式，

```math
 \mathbb E\left(\mathbf1_{E_m\setminus E_{m+1}}|Z_{m+1}|\right)
         \ll Mw^{21}\sqrt{p_*}.
```

这里在发生首次失败以前使用条件二次矩，失败本身可以依赖第 $`m+1`$ 层的全部选择。又由 $`\mathbb E s'(\mathcal G_m\cap\mathcal L)=\sum_{I\in\mathcal F_m\cap\mathcal L}1/d_I`$，逐层相加并用 (1922)，得到

```math
 Z_0/M\ge -O\big((h+1)w^{-6}+hw^{21}\sqrt{p_*}\big)
                 -o(D^{-2}v^{-12}).
 \tag{1938}
```

若 $`p_*\le2w^{-60}`$，右边的损失为 $`o(D^{-2}v^{-12})`$，因为 $`D<w`$。这与 (1929) 矛盾。在全部失败中，方案本身不合格的概率由 (1930) 至多为 $`o(w^{-60})`$。所以合格而报出异常的概率至少为 $`w^{-60}`$。证毕。
