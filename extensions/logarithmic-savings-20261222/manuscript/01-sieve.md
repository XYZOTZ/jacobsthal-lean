# Appendix A: Selberg upper-bound sieve (original lemma 2)

## 1.2　任意余数的逐段上界

**引理 2（Selberg 上界）。** 长度为 $`H`$ 的任意实区间中，避开每个 $`p\le z`$ 的一个指定余数的整数个数至多为

```math
\frac H{\log z}+O(z^2)\qquad(z\ge 2).
\tag{3}
```

**证明。** 记 $`\mu`$ 为 Möbius 函数，$`\varphi`$ 为欧拉函数。以下 $`a,b,h`$ 限制在不超过 $`z`$ 的正平方自由整数，即不含任何素数平方因子的正整数。令 $`E_a(d)`$ 表示对每个 $`p\mid a`$ 都有 $`d\equiv r_p\bmod p`$ 的指示函数。若 $`\lambda_1=1`$，则 $`(\sum_a\lambda_a E_a(d))^2`$ 是所求指示函数的上界。中国剩余定理给出它的区间总和为

```math
H\sum_{a,b}\frac{\lambda_a\lambda_b}{[a,b]}+
O\left(\left(\sum_a|\lambda_a|\right)^2\right).
```

这里 $`[a,b]`$ 为最小公倍数。利用 $`(a,b)=\sum_{h\mid a,\,h\mid b}\varphi(h)`$，二次型等于
$`\sum_h\varphi(h)(\sum_{a:\,h\mid a}\lambda_a/a)^2`$。
令 $`J=\sum_h1/\varphi(h)`$，选取

```math
\frac{\lambda_a}{a}=\sum_{h:\,a\mid h}\mu(h/a)\frac{\mu(h)}{\varphi(h)J}.
```

反演给出 $`\sum_{a:\,h\mid a}\lambda_a/a=\mu(h)/(\varphi(h)J)`$，故二次型为 $`1/J`$，且 $`\lambda_1=1`$。又有

```math
|\lambda_a|=\frac a{\varphi(a)J}
\sum_{\substack{k\le z/a\\(k,a)=1}}\frac{\mu^2(k)}{\varphi(k)}
\le1.
```

最后的不等式来自把 $`a/\varphi(a)`$ 展开为 $`\sum_{b\mid a}1/\varphi(b)`$，所生各项 $`bk`$ 互异且均计入 $`J`$。按不同素因子的乘积对 $`\sum_{m\le z}1/m`$ 分组，同一组延伸到无限的和等于 $`1/\varphi(h)`$，故 $`J\ge\sum_{m\le z}1/m\ge\log z`$。证毕。
