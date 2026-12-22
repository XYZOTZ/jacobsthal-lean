# Appendix B: rigorous logarithm intervals (excerpt)

取公共分母 $`Q=10^{20}`$。所有上下界分别向外取整。开平方时对 $`a/b`$ 使用 $`\lfloor\sqrt{\lfloor Q^2a/b\rfloor}\rfloor`$ 和它加 1 作为分子。对数先提出 2 的整数次幂。对 $`1\le x\le2`$，令 $`t=(x-1)/(x+1)`$，用

```math
0\le \log x-\sum_{j=0}^{23}\frac{2t^{2j+1}}{2j+1}
\le \frac{2t^{49}}{49(1-t^2)}<\frac1Q.
```

程序取 $`v=\lfloor Qt\rfloor`$，从 $`a_0=v`$ 递推 $`a_{j+1}=\lfloor a_jv^2/Q^2\rfloor`$。若 $`0\le Qt^{2j+1}-a_j\le3`$，则下一步误差至多为 $`3/9+2/3+1<3`$。故每个 $`\lfloor2a_j/(2j+1)\rfloor`$ 的误差不超过 7，加上余项后总误差小于 200。这里的误差均以分子为单位。
