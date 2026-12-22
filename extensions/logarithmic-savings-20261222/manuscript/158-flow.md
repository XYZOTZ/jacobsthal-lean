# 158　每步少减去 1 带来的增量

本节只讨论实变量。固定 $`D\ge2`$。在 $`1\le b\le D`$ 和实数 $`r`$ 上定义两个函数

```math
 \begin{aligned}
 Q_e(r,b)&=1-\int_1^b Q_o(r-x+1,x)\,\frac{dx}x,\\
 Q_o(r,b)&=1-\int_1^b
   \mathbf1_{3x\le r}\,[Q_e(r-x+1,x)]_+\,\frac{dx}x .
 \end{aligned}
 \tag{1751}
```

其中 $`[u]_+=\max(u,0)`$。相对于[第 145 节](145-intervals.md)的连续递推，子项使用 $`r-x+1`$。计算上界时，若预计某个要减去的下界非正，就略去它。这个操作在计数上成立，因为每个子项的真实计数非负。

## 158.1　存在性与单调性

从 $`Q_{e,0}=0,\ Q_{o,0}=1`$ 出发，把 (1751) 右侧用第 $`j`$ 次的函数计算，得到第 $`j+1`$ 次的两个函数。两个初值对之间的最大差若至多为 $`M`$，则各迭代 $`j`$ 次后，差至多为

```math
 M\frac{(\log b)^j}{j!}.
 \tag{1752}
```

这是因为正部运算不增加差的绝对值，每一步对上一次的界用 $`dx/x`$ 积分。用它比较相邻两次迭代，得到一致极限及有界解的唯一性。各次迭代均连续，因指示函数的不连续处在积分变量中至多是一个点。由唯一性，不同 $`D`$ 给出的函数在重叠区域一致。

每次迭代中，$`Q_e`$ 关于 $`r`$ 不减，$`Q_o`$ 关于 $`r`$ 不增。第二行的指示函数与正部都是非负不减的。因而极限也有此性质。当 $`r\ge(j+3)D`$，前 $`j`$ 层不会因 $`3x>r`$ 而略去子项。去掉该指示函数的方程有解 $`Q_e=Q_o=1/b`$。用 (1752) 比较前 $`j`$ 层以下的两个有界解，可得

```math
 \begin{gathered}
 1-\log b\le Q_e(r,b)\le 1/b\le Q_o(r,b)\le1,\\
 |Q_i(r,b)-1/b|\ll_D\exp(-c_D r\log(r+2))
 \quad(r\ge1,\quad i=e,o).
 \end{gathered}
 \tag{1753}
```

这里先由第二行求出极限，再用单调性及 (1751) 得到第一行。$`c_D>0`$ 可以依赖 $`D`$。

## 158.2　两个积分的导数

用[第 145.1 节](145-intervals.md)的线性筛函数 $`f,F`$，令

```math
 \begin{aligned}
 E_e(r,b)&=Q_e(r,b)-f(r/b)/b,\\
 E_o(r,b)&=F(r/b)/b-Q_o(r,b),\\
 A(b)&=\int_{2b}^\infty (r^2/b-2r)E_e(r,b)\,dr
          +\int_b^\infty (r^2/b-2r+b)E_o(r,b)\,dr .
 \end{aligned}
 \tag{1754}
```

这正是 (1644) 的两个内层积分算出后，未除以 $`M_g`$ 的形式。第二项的符号已经放入 $`E_o`$。由 (1753) 和 [J 引理 4.1](https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf#page=13)，两项都绝对可积。

**引理 215。** 当 $`b\ge2`$ 时，

```math
 A(b)\ge\frac83+4\log(b/2)-(2+3\log3)(1/2-1/b)
                  >4\log(b/2).
 \tag{1755}
```

**证明。** 两个权重在各自积分下端都为零。固定 $`r`$，在相应的积分范围中，对几乎处处的 $`b`$ 有

```math
 \begin{aligned}
 \partial_b E_e(r,b)
  &=\frac1b\left(\frac{F((r-b)/b)}b-Q_o(r-b+1,b)\right),\\
 \partial_b E_o(r,b)
  &=\frac{\mathbf1_{r\ge3b}}b
         \left([Q_e(r-b+1,b)]_+-\frac{f((r-b)/b)}b\right).
 \end{aligned}
 \tag{1756}
```

这是 (1751) 和 $`(sf(s))'=F(s-1),\ (sF(s))'=f(s-1)`$ 在各自区间的直接应用。特别是 $`1\le s<3`$ 时 $`sF(s)`$ 为常数。由 (1753)，当 $`r`$ 充分大，正部中的值为正，(1756) 中各差也有一致的快速衰减。因此在 $`b`$ 的每个紧区间上，可先对有限的 $`r`$ 范围积分求导，再让截点趋于无穷。所得 $`A`$ 局部绝对连续。

将 (1756) 中的积分变量改为 $`R=r-b`$。在第一项中，原权重除以 $`b`$ 变为 $`R^2/b^2-1`$，恰好是第二个权重在 $`R`$ 处对 $`b`$ 的偏导数的相反数。第二项对应得到 $`R^2/b^2`$，抵消第一个权重的偏导数。因此

```math
 \begin{aligned}
 A'(b)={}&\int_b^\infty\left(\frac{R^2}{b^2}-1\right)
            \big(Q_o(R,b)-Q_o(R+1,b)\big)\,dR\\
 &+\int_{2b}^\infty\frac{R^2}{b^2}
            \big([Q_e(R+1,b)]_+-Q_e(R,b)\big)\,dR.
 \end{aligned}
 \tag{1757}
```

由单调性，两个积分都非负。在 $`b=1`$ 时两个 $`Q`$ 均为 1，令 $`y=r-1`$，由[式 (1650)](147-constant.md)得 $`A(1)=8/3`$。

对 $`b\ge2`$，只保留第一个积分。写 $`U(R)=Q_o(R,b)-1/b\ge0`$。含 $`U(R+1)`$ 的部分平移一单位，舍去 $`[b,b+1]`$ 上的非负贡献。在 $`b+1\le R\le3b`$ 有 $`1\le R/3\le b`$，(1751) 第二行给出

```math
 Q_o(R,b)=Q_o(R,R/3)\ge3/R .
```

故

```math
 \begin{aligned}
 A'(b)&\ge\int_{b+1}^{3b}\frac{2R-1}{b^2}
                         \left(\frac3R-\frac1b\right)\,dR\\
 &=\frac{4b-2-3\log(3b/(b+1))}{b^2}
 \ge\frac4b-\frac{2+3\log3}{b^2}.
 \end{aligned}
 \tag{1758}
```

从 2 积到 $`b`$，用 $`A(2)\ge A(1)`$ 及 $`\log3<10/9`$，即得 (1755)。证毕。

## 158.3　与计数有关的范围

从类型 $`e`$ 的 $`r\ge2b`$ 或类型 $`o`$ 的 $`r\ge b,\ b\ge2`$ 开始使用 (1751)。每一步令上端点变成 $`x`$，类型互换。

* 由 $`e`$ 走向 $`o`$ 时，$`r-x+1\ge x+1\ge2`$。
* 由 $`o`$ 走向 $`e`$ 时，保留的项满足 $`r-x+1\ge2x+1`$。

所以每个保留的节点都有 $`r\ge2`$。若起点是 $`r=\log_w J+2-a`$，沿路径使用 $`x_j=\log_w t_j`$，就得到对每个前缀都成立的乘积界

```math
 \prod_{j=1}^m\frac{t_j}w
 =w^{\sum_{j=1}^m(x_j-1)}
 \le J/w^a .
 \tag{1759}
```

下一节从这个不等式出发，说明 (1751) 为什么能用来约束真实的计数。
