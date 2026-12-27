# An explicit coefficient in a bound for Jacobsthal’s function

*Research manuscript · 27 December 2026*

AI-generated research: Astra and Dot. Human mathematical contribution: 0%; the repository maintainer initiated and resourced the work and authorized publication. The manuscript was independently reviewed by another AI session. No claim of human authorship, human peer review or independent human endorsement is made.

## Abstract

Write $h(k)$ for the maximum, over positive integers with at most $k$ distinct prime factors, of the least length guaranteeing a coprime integer in every interval. We prove that for each fixed real $c<1.4994651597155250443$,

$$
 h(k)\le k^2\exp\{-c(\log\log k)^2\}
$$

for all sufficiently large natural numbers $k$. The threshold may depend on $c$. The square of the iterated logarithm already occurs in earlier bounds. Our contribution is the range of explicit coefficients. We use exact Euler-product coordinates in an alternating sieve. A renewal calculation determines the cost of reaching small scales, and a finite randomized test locates the exceptional residue assignments. A rational approximation argument then groups actual first stops of the sieve. We obtain the needed prime estimate from a fixed zero-free half-plane for Dirichlet $L$-functions. The companion Lean development proves the stated bound. The manuscript gives a human-readable argument, including some alternative paper-level estimates; a successful Lean check of the theorem does not itself certify each line of this exposition.

## 1. Statement, context and constant

For $n\ge1$ put

$$
 \begin{aligned}
 j(n)&=\min\{m\in\mathbb N_{>0}:\ \forall a\in\mathbb Z\ \exists i\in\mathbb N,\ i<m,\ \gcd(|a+i|,n)=1\},
 \\
 h(k)&=\max_{\substack{n\ge1\\\omega(n)\le k}}j(n).
 \end{aligned}
$$

Here $\omega$ counts distinct prime divisors. Indeed, for any set of at most $k$ primes, inclusion-exclusion in an interval of length $m$ gives at least $m2^{-k}-2^k$ survivors of one forbidden class per prime. This bounds the nonempty set of possible integer values of $j$ and justifies the maximum.

**Theorem (1882).** For every fixed real $c<c_{\rm dec}=1.4994651597155250443$ there is a $k_0(c)$ such that

$$
 \boxed{\ h(k)\le k^2\exp\bigl(-c(\log\log k)^2\bigr)\quad (k\ge k_0(c)).\ } \tag{1882}
$$

All logarithms are natural unless a base is indicated. The modulus may have any prime factors and any multiplicities. In particular, there is no primorial restriction. For prescribed residues $a_p$ choose $b\equiv-a_p\bmod p$ simultaneously. A survivor $u\in[1,m]\cap\mathbb Z$ corresponds to $b+u=(b+1)+(u-1)$ coprime to the product. Conversely an interval starting at $a$ prescribes $a_p\equiv1-a\bmod p$ on $[1,m]$. This also covers $n=1$, with no constraints. A completely covered interval can have length at most $h(k)-1$.

Iwaniec obtained $h(k)\ll k^2(\log k)^2$ [I]. The September work [J] gives $h(k)\ll k^2/(\log\log(3k))^2$ and develops the alternating sieve used here. Banthia [B1] obtained a factor $(\log k)^{-1/8}$ relative to $k^2$. Yoon [Y] obtained $(\log k)^{-A}$ for every fixed $A>0$, with the threshold allowed to depend on $A$. He also gives a survivor estimate for each fixed $A\ge2$. The present proof shares the use of sampling, rational alignment and early stopping with that work.

Two December results already give the scale $\exp(-c(\log\log k)^2)$ for some $c>0$. The 14 December release of xiao-qiu-qiu [X] gives a positive coefficient, made explicit as $2^{-10^{140}}$ on 15 December. For example, (1882) allows $c=1.499$, a larger explicit coefficient. On 21 December Banthia [B2] also proved a uniform counting result. With one absolute $c_B>0$, for large $k$ and every integer $m\ge k^2\exp(-c_B(\log\log k)^2)$, at least $c_Bm(\log\log m)^2/(\log m)^2$ positions survive arbitrary classes at any set of at most $k$ primes. His proof uses a positive parameter without a specified numerical value. Our comparison of coefficients is with [X] only. We make no claim of improving the counting theorem of [B2] or of determining the optimal order.

The public preprint [A] of 22 December stated (1882) and included a conditional formal transfer. The present companion supplies its missing inputs for the range stated here. The 16 December FreeTSA record establishes only the existence of a private digest at that time.

Put

$$
 E=e^\gamma,\qquad
 \mu=\frac{4E^2-4E-1}{4E^2+1},\qquad
 C_*=\frac1{2\mu}.
$$

Section 4 derives $\mu$ as the mean decrease of a logarithmic length. The exact rational inequalities

$$
 1.4994651597155250443<C_*<1.4994651597155250444
$$

can be checked as follows. For $n=256$ the Euler–Maclaurin bounds put $\gamma$ between $T-1/(240n^8)$ and $T$, where

$$
 T=\sum_{j=1}^n\frac1j-8\log 2-\frac1{2n}
     +\frac1{12n^2}-\frac1{120n^4}+\frac1{252n^6}.
$$

Use $0.6931471805599453094172321<\log2<0.6931471805599453094172322$. Exponentiation gives
$1.78107241799019798523649<E<1.78107241799019798523692$.
For both checks one can bound $\exp x$ on $[0,1]$ by its sum through degree 30 and that sum plus $32x^{31}/(31\cdot31!)$. Substitution and clearing the positive denominator give the displayed bracket. The corresponding certificate is `DayCriticalDecimal.critical_decimal_interval`. The theorem uses strict inequality at the lower decimal. We give no endpoint assertion or numerical threshold.

## 2. The survivor estimate needed for (1882)

For a real cutoff $z$ and an assignment of classes write

$$
 V(z)=\prod_{p\le z}(1-1/p),\quad
 N(Y,z)=\#\{1\le u\le Y:\ u\not\equiv a_p\bmod p\quad(p\le z)\}.
$$

Here and below $p$ in prime products or sieve conditions ranges over primes. For $0<c<c_{\rm dec}$ fix

$$
 c<d<d_2<\lambda<C_*,\qquad
 0<\delta<\alpha_1<\alpha_2<\alpha_3<1,\qquad
 \mu\lambda<\delta-\delta^2/2. \tag{2.1}
$$

Such choices exist since the right side tends to $1/2$ as $\delta\uparrow1$. In particular $\lambda<3/2$. Write

$$
 w=\log z,\quad v=\log w,\quad
 Y=\lfloor z^2 e^{-dv^2}\rfloor,\quad s=\frac{\log Y}{w},
 \qquad f_0(t)=\frac{2E\log(t-1)}t\quad(t>1).
$$

We will prove, for all sufficiently large real $z$ and **every** assignment,

$$
 \frac{N(Y,z)}Y\ge V(z)f_0(s)+d_2\frac{v^2}{w^2}. \tag{2.2}
$$

The length here is fixed by $d$. All thresholds below may depend on the fixed parameters in (2.1) and on explicitly fixed auxiliary constants. They precede the choices of residues, paths, cells, test populations and fractions.

To deduce the theorem take $z=k\log k$. The floor changes $\log Y$ by $O(1/Y)$, so
$s=2-dv^2/w+O(1/(wY))$. Since $f_0(2)=0$, $f_0'(2)=E$ and $V(z)\sim1/(Ew)$, (2.2) gives at least $(d_2-d+o(1))Yv^2/w^2$ survivors. For any given modulus extend its classes at primes $\le z$ to all primes $\le z$. A further divisor prime $q>z$ hits a progression whose indices lie in an interval of at most $T=\lceil Y/(\lfloor z\rfloor+1)\rceil$ consecutive positions. Extend it to exactly $T$ positions. We have $\sqrt z\le T\le z$ eventually, and $T\ll Y/z$. Each prime $\le T$ forbids one index class since $q$ is invertible modulo it. The interval upper sieve recalled below bounds this deletion by $O(T/\log T)=O(Y/(zw))$, even when $q>Y$. Thus at most $k$ further primes remove

$$
 O(kY/(zw))=O(Y/w^2)=o(Yv^2/w^2).
$$

Consequently $h(k)\le Y$. Finally

$$
 \log Y=2\log k+2\log\log k-d(\log(\log k+\log\log k))^2+O(1/Y)
       =2\log k-(d+o(1))(\log\log k)^2 .
$$

The slack $d-c>0$ gives (1882) with its real right side, hence also with its floor. For $c\le0$ use the bound for any one fixed positive coefficient below $c_{\rm dec}$.

### Sieve estimates used below

We specify the standard inputs to keep track of uniformity. The fundamental lemma [J, Lemma 2.1] applies to nonnegative weighted counts with intersection mass $Xg(l)+r_l$ on squarefree products of primes $\le u$, where $g$ is multiplicative, $0\le g(p)\le2/p$, $g(p)<1$ and $g(2)\le1/2$ when present. For $s_0$ sufficiently large, at level $u^{s_0}$ it gives

$$
 X\prod_p(1-g(p))(1+O(e^{-c_0s_0}))
 +O\left(\sum_{l\le u^{s_0}}\tau(l)^{C_{\rm sv}}|r_l|\right). \tag{2.3}
$$

Here the product and squarefree sums use the sieve primes, $\tau$ is the divisor count and $c_0,C_{\rm sv}>0$ are absolute. An impossible local condition is handled separately. For every fixed $a>0$, $\sum_{l\le L}\tau(l)^a\ll_a L(1+\log L)^{O_a(1)}$ on squarefree $l$, by comparison with the ordered divisor function of any integer order $\ge2^a$.

On a progression of real index length $J$ with step coprime to all primes $\le u$, one excluded class per prime gives $g(p)=1/p$ and $r_l=O(1)$ by the Chinese remainder theorem (CRT). For $\log J/\log u=t$ large, level $J^{1/2}$ in (2.3) gives $JV(u)(1+O(e^{-c_1t}))$. For $t\ge\eta>0$, sieve only up to $u^{\eta'}$ for a sufficiently small fixed $\eta'>0$ to obtain $O_\eta(JV(u))$ by Mertens’ theorem. These are [J, Lemma 2.3]. They allow a bounded error at the ends of the index interval. We use the prime number theorem and Mertens product with relative errors $O(e^{-c_2\sqrt{\log u}})$ as in [J, Lemma 2.2(i)].

## 3. Exact prime coordinates and the outer sieve

Set

$$
 B=w/v,\quad w_0=w/v^{12},\quad D=w^\delta,\quad U=w^D,\quad
 K=Dv^2,\quad C_s=Dv^4,\quad g=\lambda v,\quad
 \xi=w^{-20},\quad\Gamma=w^{-10}.
$$

In particular $K,C_s=o(B)$ and $V_0:=V(w_0)\sim1/(Ev)$. The symbol $\log_w t$ means $\log t/v$.

### 3.1 Local comparison

Write $V(p^-)=\prod_{t<p}(1-1/t)$, $\beta(u)=1/(EvV(u))$, $\beta^-(p)=1/(EvV(p^-))$, $\beta^+(p)=\beta(p)$ and $\kappa=\beta(w_0)$. Then $\kappa\sim1$, $\rho(u)=V(u)/V_0=\kappa/\beta(u)$ and

$$
 \int_{\beta^-(p)}^{\beta^+(p)}\frac{\kappa}{a^2}\,da=\frac{\rho(p^-)}p .
$$

Use the linear sieve functions of [J, §4]. Recall $f(t)=0$ for $t\le2$, $F(t)=2E/t$ for $0<t\le3$, $(tf(t))'=F(t-1)$ for $t>2$ and $(tF(t))'=f(t-1)$ for $t>3$. The latter identity also holds below 3 with the zero convention. On their ordinary ranges $f$ increases and $F$ decreases towards 1 with exponentially small errors. For evaluation of a lower **parent** close to 2 extend $f$ to the left by $f_0$, which agrees with $f$ on $[2,4]$. In the delay equation for an upper parent always use the ordinary zero extension of $f$, including at negative arguments.

Let $i=e,o$ denote lower and upper types, with $\sigma_e=1,\sigma_o=-1$, $f_e=f$, $f_o=F$ subject to these conventions. For a parent of radius $R$ put $C_i(R,a)=(\kappa/a)f_i(R/a)$. For ratios at least $1.99$ and $.99$ respectively, differentiation gives

$$
 \partial_a C_i(R,a)=-\frac{\kappa}{a^2}f_{i'}(R/a-1)
$$

with $i'$ the other type. If $R'_p\ge R-\beta^-(p)$, then $R'_p/\beta^-(p)\ge R/a-1$ throughout the prime interval. Thus the child comparison term divided by $p$ is at most the integral of $-\partial_a C_e$ for an $e$ parent and at least the integral of $-\partial_a C_o$ for an $o$ parent. In the latter case a term with $R\le3\beta^-(p)$ can be omitted because the integrand is zero. Retained lower children have ratio at least 2. Summing adjacent prime intervals from $b_-$ to $b_+$ gives

$$
 \sigma_i\left(C_i(R,b_-)-\sum_{p\ {\rm retained}}
       \frac{C_{i'}(R'_p,\beta^-(p))}{p}-C_i(R,b_+)\right)\ge0 . \tag{3.1}
$$

### 3.2 Actual nodes

Divide $(U,z]$ into $\lceil(w-Dv)/\xi\rceil$ equal logarithmic cells, open on the left and closed on the right. Their logarithmic widths lie in $[\xi/2,\xi]$. Denote the lower exponent of the cell of $p$ by $l(p)$, so $0<x(p)-l(p)\le\xi/v$ for $x(p)=\log_w p$. Its decrement is $y_p=l(p)-\Gamma$. Start at type $e$ with $R_1=\log_wY+g$ and endpoint $\beta(z)$. A node is a strictly decreasing word of primes in $(U,z]$, identified by its squarefree product $m$. The next prime must be smaller than the last prime $P$ if there is one. Set $R_{mp}=R_m-y_p$, switch type, and take endpoint $b_{mp}=\beta^-(p)$. Retain all children of an $e$ parent. At an $o$ parent retain exactly those with

$$
 R_m\ge3l(p)-\Gamma/2.
$$

Repeated cells are permitted here. A set of selected primes specifies its order, the remaining primes and the type uniquely.

By the product estimate, uniformly for $x(p)\ge.9$,

$$
 \beta^\pm(p)=x(p)+O\left(x(p)e^{-c_3\sqrt{vx(p)}}\right).
$$

The additive error is $O_A(v^{-A})$ for each fixed $A$ and $O_A(w^{-A})$ when $x(p)\ge v^4$. The strict product changes the closed value by a factor $1-1/p$. Thus $y_p\le\beta^-(p)$ on the outer grid. Omitted children satisfy $R_m<3\beta^-(p)$, and retained $o\to e$ transitions give $R_{mp}\ge2l(p)+\Gamma/2\ge2\beta^+(p)$. At a nonroot $e$ parent with last prime $P$, the bound $R_m\ge2\beta^+(P)$ and $y_p\le\beta^-(p)\le\beta^+(P)$ imply $R_{mp}\ge\beta^-(p)$ for every available $p$. The first step from the root has ratio at least $.99$ since $R_1/B\to2$ and $\beta(z)/B\to1$. This verifies (3.1) at every step.

Each decrement is at least $D/2$, so the length is $O(B/D)$. With $J_m=Y/m$ we have the exact identity

$$
 R_m=\log_w J_m+g+\sum_{p\mid m}(x(p)-y_p),\qquad
 0\le\sum_{p\mid m}(x(p)-y_p)\ll(B/D)(\Gamma+\xi/v)=o(1). \tag{3.2}
$$

The root and every first child have radius $\gg B>K$. Every low node ($R_m\le K$) therefore satisfies the **exact** inequalities

$$
 R_m\ge 2\beta(U)\ (e),\qquad R_m\ge\beta(U)\ (o).
 \tag{3.3}
$$

Indeed its last prime exceeds $U$. In particular $\log_w J_m\ge.9D$ throughout the tree. Here $U$ is a closed cutoff.

Let $A_m$ count positions in $[1,Y]$ hitting the classes at all primes of $m$ and avoiding the classes at all primes $\le U$. Let $S_m$ impose avoidance also at the remaining available primes, through $z$ at the root and strictly below $P$ otherwise. Hitting the selected classes fixes one progression modulo $m$. Its index count is $J_m+O(1)$. Partitioning the hits among remaining primes by the least such prime gives

$$
 S_m=A_m-\sum_{p\ {\rm available}} S_{mp}.
$$

This equality includes children even if subsequently omitted. At upper nodes dropping nonnegative subtracted counts gives an upper bound. We may stop at a lower node and use its actual $S_m$.

Write $[u]_+=\max(u,0)$, $M_m=J_mV_0$ and

$$
 L_m=[\sigma_i(C_i(R_m,\beta(U))-A_m/M_m)]_+ .
$$

For a continuing node the signed difference $\sigma_i(S_m-M_m C_i(R_m,b_m))$ is bounded below by the sum of the retained child differences minus $M_mL_m$, by (3.1) and $M_{mp}=M_m/p$. Induction gives, with $\mathcal S$ the first stops and $\mathcal T$ the reached nodes evaluated by the recursion, including continuing leaves,

$$
 N(Y,z)-YV_0 C_e(R_1,\beta(z))
 \ge \sum_{m\in\mathcal S}(S_m-M_mC_e(R_m,b_m))
       -YV_0\sum_{m\in\mathcal T} L_m/m . \tag{3.4}
$$

A stopped node and all its descendants are excluded from $\mathcal T$.

### 3.3 Size of the permitted loss

If $R_m>K$, both $A_m/M_m$ and the comparison at $\beta(U)$ equal $\rho(U)(1+O(e^{-c_4v^2}))$ by (3.2), the interval sieve and exponential convergence. Both ratios of length to cutoff on the logarithmic scale exceed $v^2/2$. The reciprocal mass of all words is at most $\prod_{U<p\le z}(1+1/p)\ll B/D$. Thus the high contribution to $\sum L_m/m$ is at most $B^{-2}$ eventually.

Let $\mathcal L_0$ be the low members of $\mathcal T$ and $\mathcal B_0$ those in $\mathcal L_0$ with $L_m>2/(D^2v^{12})$. We prove

$$
 \begin{gathered}
 \sum_{m\in\mathcal L_0}1/m\le C_5D^2v^7/B^2,\qquad
 L_m\le C_6 v^{15}/D^2\quad(m\in\mathcal L_0),\\
 \sum_{m\in\mathcal B_0}1/m\le q(z)D^2/B^2,\qquad q(z)v^{14}\to0 .
 \end{gathered}\tag{3.5}
$$

The first two follow in §4 and the last in §7. The stopping rule will make the first sum on the right of (3.4) nonnegative. The loss in $N/Y$, divided by $v^2/w^2=B^{-2}$, is then bounded by

$$
 V_0\left(1+2C_5v^{-5}+C_6 q(z)v^{15}\right)=o(1). \tag{3.6}
$$

In particular the factor $V_0\sim1/(Ev)$ is essential when using only the stated limit for $q$.

## 4. Drift and reciprocal mass of prime paths

### 4.1 A continuous law

At radius $r$ and exponent ceiling $r/s$, choose $0<x\le r/s$ with the extra restriction $3x\le r$ at an upper state. The next ratio is $t=(r-x)/x$ and the new radius is $rt/(t+1)$. Write

$$
 \phi_e(s)=s^2 f'(s),\quad \phi_o(s)=-s^2 F'(s),\quad
 W(t)=\frac{t+1}{t^2},\quad G(t)=\log(1+1/t).
$$

Use the right derivative at 2 and the lower-parent extension below 2. The ordinary domains are $s\ge2$ for $e$ and $s\ge1$ for $o$. Initial ratios down to $1.99$ and $.99$ respectively are allowed. We use the positivity, continuity and exponential decay of the derivative weights [J, §4.1–4.2]. Differentiating the delay equations yields
$\phi_i'(s)=-W(s-1)\phi_{i'}(s-1)$ on the active part, while $\phi_o$ is constant up to 3. Integrating to infinity proves that

$$
 K_i(s,dt)=\mathbf1_{t\ge m_i(s)}W(t)\frac{\phi_{i'}(t)}{\phi_i(s)}\,dt,\qquad
 m_e(s)=s-1,\quad m_o(s)=\max(2,s-1) \tag{4.1}
$$

is a probability kernel. The log-radius loss is $G(t)\le.71$. Dividing $|dx|/x=dt/(t+1)$ by (4.1) and multiplying gives the change of measure for each path of length $n$,

$$
 \prod_{j=1}^n\frac{|dx_j|}{x_j}
 =\frac{\phi_{i_0}(s_0)}{r_0^2}
   \frac{r_n^2}{\phi_{i_n}(s_n)}\,d\mathbb P . \tag{4.2}
$$

Here the substitution is triangular. Non-increasing exponents suffice, since coincident endpoints have zero measure.

On the ordinary domains, extended by zero elsewhere, the alternating invariant densities are

$$
 \pi_e(t)=\phi_e(t),\qquad \pi_o(t)=(1-t^{-2})\phi_o(t).
$$

Indeed, integrating the even input up to $t+1$ supplies $t-1$ in the odd output, and in the reverse direction $\int_1^{t+1}(1-s^{-2})\,ds=t^2/(t+1)$. Multiplication by $W(t)$ proves both identities.

### 4.2 Evaluation of the drift

Put $a=1-f$ with the ordinary zero extension of $f$ and $b=F-1$. The sieve equations give
$s(a(s)+b(s))=2E\rho_D(s-1)$ for $s\ge1$, where $\rho_D$ is the Dickman function, equal to 1 on $[0,1]$ and satisfying $u\rho_D'(u)=-\rho_D(u-1)$ above 1. The initial identity holds on $[1,2]$ and differentiation gives this same delay equation thereafter. The two needed integrals are

$$
 \int_0^\infty\rho_D(u)\,du=E,\qquad
 \int_0^\infty\frac{\rho_D(u)}{u+1}\,du=1.
$$

The second follows by integrating $-\rho_D'(u+1)$. For the first, the Laplace transform $L(t)$ satisfies $tL'(t)=(e^{-t}-1)L(t)$ by integration by parts. Since $tL(t)\to1$ at infinity and $\int_0^t(1-e^{-u})\,du/u=\log t+\gamma+o(1)$, it follows that $L(0)=E$. The latter integral identity follows also by comparing $H_n=\int_0^n(1-(1-u/n)^n)\,du/u$ to the exponential integral at $n$ by dominated convergence.

Integration by parts gives

$$
 M_\pi=\sum_i\int\pi_i=1+2\int_1^\infty s(a+b)\,ds=1+4E^2 .
$$

For the cost moment a useful pair of primitives, on $s\ge2$ and $s\ge1$ respectively, is

$$
 \begin{aligned}
 U_e(s)&=(s-2)\phi_e(s)\log s+s(s-2)a(s),\\
 U_o(s)&=(s+s^{-1}-2)\phi_o(s)\log s+(s-1)^2 b(s).
 \end{aligned}
$$

They vanish at their left endpoints and at infinity. Using the derivative identities above, and splitting the odd integral at 3, one obtains

$$
 U_i'(s)=(\pi_i(s)-\pi_{i'}(s-1))\log s+2(s-1)
 \begin{cases}a(s)&i=e,\\b(s)&i=o.\end{cases}
$$

For example $(s-2)W(s-1)=1-(s-1)^{-2}$ and $(s+s^{-1}-2)W(s-1)=1$. Shifting the second logarithmic term by one and summing yields

$$
 \begin{aligned}
 M_G=\sum_i\int G\pi_i
 &=2\int_1^\infty(s-1)(a+b)\,ds-1\\
 &=4E\int_0^\infty\frac{u}{u+1}\rho_D(u)\,du-1
 =4E^2-4E-1 .
 \end{aligned}
$$

The subtraction of 1 removes the even contribution on $[1,2]$. Hence $M_G/M_\pi=\mu$.

### 4.3 A uniform probability estimate

Let $\mathcal A$ be the odd states of ratio at most 3. Their next-step law is identical. Starting in $\mathcal A$, the successive blocks of arrivals up to and including the next visit to $\mathcal A$ are independent with the same law. Write $\tau$ for a block length and $Z$ for its total cost.

Here are details of the return estimate. On either state space use $V_i^*(s)=1/(s^3\phi_i(s))$, rescaled by a common constant so its infimum is at least 1. From (4.1) the ratio of its expected next value to the present value equals

$$
 s^3\int_{m_i(s)}^\infty W(t)t^{-3}\,dt\longrightarrow1/3.
$$

Outside a fixed compact interval this ratio is at most some $\rho_*<1$. Iteration up to entry gives $\Pr_s(T>n)\le V_i^*(s)\rho_*^n$ for the entry time $T$. On the compact interval the expected next value is uniformly bounded. From any state there in a bounded number $m_*$ of steps there is a uniformly positive probability of reaching $\mathcal A$. Indeed require each next ratio to be in $[m_i(s)+.1,m_i(s)+.2]$ until a visit. Outside $\mathcal A$ these steps reduce the ratio by at least $.8$, and the finitely bounded range gives a positive lower bound on the transition probabilities. Enlarge the compact interval to include $\mathcal A$. After $m_*$ steps the expected $V^*$ is bounded uniformly for a compact start, by iterating the one-step inequality $\mathbb E V^*_{\rm next}\le \rho_*V^*+O(1)$. The duration of an attempt followed by re-entry thus has a uniform exponential moment. On failed attempts its exponential moment with the failure indicator is strictly less than 1 for a sufficiently small positive exponent, by the uniform tail and the positive success probability. Summing over successive attempts gives an exponential moment for the first visit from any fixed bounded range and for the return from $\mathcal A$. Also $0\le Z\le.71\tau$.

To identify the mean, normalize $\pi$ by $M_\pi$. In the stationary chain partition an arrival by its last visit to $\mathcal A$ strictly before that arrival. The remainder with no such visit in the last $n$ steps tends to zero by stationarity and the almost sure hitting just proved. For any bounded nonnegative function $H$ the resulting sum is

$$
 \int H\,d(\pi/M_\pi)=\frac{\pi(\mathcal A)}{M_\pi}
        \mathbb E_{\mathcal A}\sum_{j=1}^{\tau} H(i_j,s_j).
$$

The subscript denotes the common law of the future from $\mathcal A$. Taking $H=G$ and $H=1$ proves $\mathbb EZ/\mathbb E\tau=\mu$.

Let $n_0=\lceil100v\rceil$. For every fixed $\epsilon>0$ and some $b_\epsilon>0$, uniformly in the starting state,

$$
 \Pr\left(\exists\,0\le a<b\le n_0:\ 
       \sum_{a<j\le b}G(s_j)>\mu(b-a)+\epsilon v\right)
   \ll_\epsilon e^{-b_\epsilon v}. \tag{4.3}
$$

Indeed $\mathbb E e^{t(Z-\mu\tau)}\le e^{C t^2}$ for small $t>0$. For a start in $\mathcal A$, the probability of excess $\epsilon v/3$ in the first $m\le n_0$ complete cycles is at most $\exp(Cn_0t^2-t\epsilon v/3)$. Choose small fixed $t$ and sum over $m$. The centered cost of an unfinished cycle is at most its full $Z$, so a union bound over $n_0+1$ cycles also gives exponential decay for this error. From a general odd start, larger truncation points in (4.1) increase the next ratio in stochastic order. Using common quantiles at each step preserves this order, and $G$ decreases. For an even start allow $.71$ for the first step. Conditioning at time $a$ now gives the same bounds for each window, and the $O(v^2)$ choices only reduce the positive exponent. This is the exponential form `Eq1905Calibration.equation1905_calibrated`. Its weaker corollary with bound $v^{-15}$ alone would not justify the truncation calculation below.

### 4.4 From probability to reciprocal mass

For $K',S'\ge1$, sum the integrals in (4.2) over lengths $0\le n\le n_0$ with $r_n\le K'$ and $s_n\le S'$. The sum is

$$
 \ll \frac{(K')^2}{r_0^2}S'v . \tag{4.4}
$$

To see this, multiply the endpoint law by $\phi_{i_0}(s_0)$. At the first step the resulting density is at most $W(t)\phi_{i_1}(t)$, sufficient by itself for this length. At an even first arrival it is $\ll\pi_e$. If the first arrival is odd, the second density is bounded by
$W(t)\phi_e(t)\int_{.99}^{t+1}W(u)\,du\ll\pi_e(t)$.
Invariance propagates this bound. Dividing by the terminal $\phi$ in (4.2) leaves a bounded density for each positive length. The zero step contributes at most 1 and only when $K'\ge r_0$.

For a fixed split time $j$, require a prefix event of probability at most $p_*$ and $s_j\le T_*$ with $T_*$ fixed. Positivity and continuity on bounded ranges make the prefix multiplier in (4.2) at most $O_{T_*}(r_j^2/r_0^2)$. Apply (4.4) to the suffix starting at $r_j$. Thus the bound in (4.4) acquires a factor $O_{T_*}(p_*)$. Sum over the possible times if necessary. This step uses an event measurable at the split, without conditioning on a future low endpoint.

### 4.5 The finite tree and a second expansion

Mertens’ estimate gives $\sum_{U<p\le z}1/p\le2v+O(1)$. The weight of all decreasing words longer than $n_0$ is at most $\sum_{j>n_0}(2v+O(1))^j/j!\ll w^{-100}$. For an outer cell $I$ partial summation of the prime number theorem gives

$$
 m_I:=\sum_{p\in I}1/p=(1+O_A(w^{-A}))\int_{l(I)}^{l(I)+\theta_I/v}\frac{dx}{x},
 \qquad \max_I m_I\ll\xi/(Dv),
$$

where $\theta_I$ is its logarithmic width. The two prime-counting endpoint errors cost at most a factor $O(\xi^{-1})$ relative to the main term, absorbed by the prime theorem at $\log p\ge Dv$. Two distinct primes in the same cell cost in total at most
$O((B/D)\sum_I m_I^2)\ll w^{-17}$, by summing all remaining factors freely.

Ignore stopping for the moment. For a short word ($n\le n_0$) in distinct cells, order and retention depend only on the labels. Each such list therefore represents a full Cartesian product of prime choices. In the corresponding rectangle of real exponents take $r_0=R_1+w^{-8}$, $s_0=r_0/B$, $r_j=r_0-\sum_{i\le j}x_i$, $s_j=r_j/x_j$. At every prefix with discrete radius $\mathcal R_j$,

$$
 w^{-8}-n_0(\Gamma+\xi/v)\le r_j-\mathcal R_j\le w^{-8}.
$$

This supplies more than the $\Gamma/2+3\xi/v$ required to obtain $r_{j-1}\ge3x_j$ at retained upper steps. The cells are ordered and disjoint up to null endpoints. At a given length, different label lists yield disjoint rectangles. The uniform relative errors in the prime masses multiply to $1+o(1)$ over at most $n_0$ steps. Low endpoints have $r_n\le2K$, $s_n\le2v^2$. Thus (4.4) and the two discarded tails give

$$
 \sum_{\substack{\text{all geometrically retained words}\\R_m\le K}}\frac1m
 \ll w^{-17}+\frac{K^2v^3}{B^2}\ll \frac{D^2v^7}{B^2}. \tag{4.5}
$$

This is a bound for the whole tree before stopping. It controls both the actual low visits and later sums over full boxes. The estimate sums over lengths, counting different prefixes separately.

For the local defect at any low visit rerun (3.4) with the same starting type on the progression hitting $m$. There is no stopping or initial gain. Replace the upper and lower cutoffs by $U,U_0=w^{D_0}$, with $D_0=v^4$ and $K_0=D_0v^2=v^6$. Use the same $w,v,w_0,\xi,\Gamma,n_0$ and an equal logarithmic grid on $(U_0,U]$. The root is $R'=\log_w J_m$. The index interval can be kept at real length $J_m$ at every counting step, since the original progression and any added conditions give exactly $Y/(m m')+O(1)$ positions by CRT. Added primes are distinct and coprime to $m$. The normalization remains $V_0$.

By (3.2)–(3.3), $R'/\beta(U)$ and $R'/D$ are at least $2-o(1)$ or $1-o(1)$ according to type, with $.9D\le R'\le2K$. Hence the extensions in §3.1 apply. Tracking error is $O(K(\Gamma+\xi/v)/D_0)=o(1)$, and all actual logarithmic lengths are at least $.9D_0$ in base $w$. At radius above $K_0$ the total normalized error is $O((D/D_0)e^{-c_7v^2})$. At a lower radius each normalized error is $O(1)$ by the interval upper bound at $U_0$ and boundedness of the references. The same rectangle proof works at $\log p\ge v^5$, starting with ceiling $D$ and radius $R'+w^{-8}$. By (4.4) the low mass is

$$
 O\left(w^{-17}+\frac{K_0^2v^3}{D^2}\right)=O(v^{15}/D^2).
$$

This controls the signed defect relative to $C_i(R',\beta(U))$. Returning to $R_m$ costs only $O(v/D^2)$ since $|R_m-R'|=O(v)$ and $|\partial_R C_i(R,\beta(U))|\ll D^{-2}$. This proves the second estimate of (3.5).

### 4.6 A designated cell and an opportunity to stop

Every discrete step retains at least $.48$ of the previous radius by the type inequalities of §3.2. On a short distinct-cell low word let $j$ be the first index with $\mathcal R_j\le B/400$. Then

$$
 B/400<\mathcal R_{j-1}\le B/192,\qquad
 \mathcal R_{j-1}\le K+n_0 l_j,\qquad
 B/(10^5v^2)\le l_j\le B/100 .
$$

Here $l_j$ denotes the cell’s lower exponent. The second inequality follows by order of later labels and the last upper bound from $l_j-\Gamma\le\mathcal R_{j-1}$. We designate this position for summation. The arguments of §6 work for any position in the displayed exponent range.

Call a cell large when $l_j\ge w^{\alpha_3}$. A short distinct-cell low word contains at least $c_8v$ large cells for some fixed $c_8>0$. Its final label is $\le K+o(1)$ by the endpoint bound. Immediately before the first smaller cell the radius is at most $K+n_0w^{\alpha_3}$. Thus the prior logarithmic decrease is at least $(1-\alpha_3)v-O(\log v)$, and each step costs at most $-\log(.48)$.

An opportunity is a nonempty even prefix with

$$
 w^{\alpha_1}\le l_j\le w^{\alpha_2},\qquad
 2.06l_j\le\mathcal R_j\le2.16l_j . \tag{4.6}
$$

The low mass missing all opportunities on short distinct-cell paths is $O(w^{-c_9}D^2/B^2)$ for some $c_9>0$. To prove this, fix
$\delta<a'<b'<\alpha_1<a<b<c'<\alpha_2$.
In the continuous embedding every low path crosses both log-radius bands $[bv,c'v]$ and $[a'v,b'v]$. In each there is a state of ratio $\le T$ for a sufficiently large fixed $T$. Otherwise the crossing loses at most $n_0/T+2(.71)$, less than the width. From the first such state in the higher band the next $\lfloor(b-a)v\rfloor$ steps stay within $[av,c'v]$ and occur before the second band. A lower arrival with ratio in $[2.09,2.13]$ there gives (4.6), since $x_j=r_j/s_j$ and the errors between $r_j,\mathcal R_j$ and $x_j,l_j$ tend uniformly to zero.

By the return estimate, the time to reach $\mathcal A$ and then complete $\lfloor\eta v\rfloor$ cycles exceeds $\lfloor(b-a)v\rfloor$ with probability $O(e^{-c_{10}v})$ for sufficiently small fixed $\eta>0$. Indeed use an exponential moment of the entry time times the $\lfloor\eta v\rfloor$-th power of that of $\tau$. Each cycle’s first step has the same positive probability of hitting $[2.09,2.13]$ by (4.1), so the probability that all miss is exponentially small too. Run this test from the first bounded state without a future endpoint condition. At each possible bounded split in the second band the completed failure is a prefix event of exponentially small probability. Applying §4.4 and summing over split times costs at most $O(K^2v^4/B^2)$ times this probability. Transfer the rectangles back as in §4.5. Polynomial powers of $v$ can be absorbed by reducing $c_9$.

## 5. Finite detection of a local deficit

### 5.1 A second tree on an integer interval

Fix an integer $J>0$, type $i_0$, and radius $R$ satisfying

$$
 .8D\le R\le 2K,\qquad \log_w J\ge R-g-1,\qquad
 R\ge\begin{cases}2\beta(U)&i_0=e,\\\beta(U)&i_0=o.\end{cases} \tag{5.1}
$$

We work on $0\le j<J$ with one residue $a_t^{\rm in}\in[0,t)$ at every prime $t\le U$. These will be the progression indices of §6. Translating to $1\le j+1\le J$ adds 1 to every residue. Set $M=JV_0$. For $w_0<t\le U$ prime, write

$$
 x=x(t),\quad c(x)=1-(13\log v+\log x)/v,\quad
 \Delta_t=t/w^{c(x)},\quad \theta_t=1/\Delta_t .
$$

Since $.9\le x\le D$ eventually, $b_0=(1-\delta)/2\le c(x)<1$, and $\Delta_t=t v^{13}x/w>1$. For a word $I$ of strictly decreasing test primes let

$$
 d_I=\prod_{t\in I}t,\quad \Delta_I=\prod_{t\in I}\Delta_t,\quad
 P_I=\sum_{t\in I}c(x(t)),\quad R_I=R-\sum_{t\in I}\beta^-(t).
$$

The current endpoint $b_I$ is $\beta(U)$ initially and $\beta^-(t)$ after appending $t$. Types alternate. Put
$h_0=\lceil8v\rceil$ and $A=v/\sqrt{\log v}$.
At depth $h_0$, or at the first earlier prefix with **both** $R_I\le10v$ and $P_I<g+2A$, truncate. At any other prefix an $e$ parent retains every smaller available test prime and an $o$ parent retains exactly those with $3\beta^-(t)<R_I$. Equality is omitted. Let $\mathcal F_m$ be the words reached at depth $m$ and $\mathcal L$ the words truncated by either rule. The truncation test precedes extension. Induction using $\beta^-(t)\le b_I$ shows $R_I\ge2b_I$ or $R_I\ge b_I$ according to type.

For any nonempty retained word ending at exponent $x$,

$$
 \log_w(J/\Delta_I)\ge R_I-g+P_I-1-o(1)\ge A/2+.4x . \tag{5.2}
$$

Indeed there are at most $9v$ subtractions, each with $\beta^-(t)=x(t)+O(v^{-3})$. The last step leaves $R_I\ge x-o(1)$. If the parent radius exceeds $10v$ it leaves at least half the parent radius, so $.6R_I>3v$ and $g<1.5v$. Otherwise the parent continued, giving $P_I\ge g+2A$. These cases prove (5.2). Every subproduct $\Delta_H$ for $H\subseteq I$ is at most $\Delta_I$, including the appended-prime subproducts used below.

### 5.2 Truncation mass

Uniformly under (5.1),

$$
 \sum_{I\in\mathcal L}1/d_I=o(D^{-2}v^{-12}). \tag{5.3}
$$

At depth $h_0$ the bound is $(\delta v+o(1))^{h_0}/h_0!\ll w^{-8}$ by Mertens and $8\log(8/e)>8$. For earlier truncation give each actual prime $t$ its own interval $[\beta^-(t),\beta^+(t)]$. It has integral $\int du/u=\log(t/(t-1))\ge1/t$. Its width is $\beta^-(t)/(t-1)\ll v^{12}/w$ since $(\log t)/t$ decreases here. Intervals are ordered and disjoint except at endpoints.

Start the continuous process at $r_0=R+w^{-1/2}$ with exponent ceiling $\beta(U)$. Choose any $u_j$ in the interval of the $j$-th prime and subtract it from the radius. The total width over $h_0$ steps, even with three extra copies of one width, is $o(w^{-1/2})$. Hence $r_j-R_{I_j}$ is between $(1-o(1))w^{-1/2}$ and $w^{-1/2}$, and $3u_j\le r_{j-1}$ at every upper step. Here $I_j$ is the length-$j$ prefix. The resulting rectangle consists of legal continuous paths. Its mass dominates $1/d_I$, with terminal radius at most $11v$ and terminal ratio at most $20v$ for early truncations.

Choose $\epsilon>0$ with $2\epsilon<\delta$ and $\mu\lambda+5\epsilon<\delta-\delta^2/2$. Every early path crosses $[\epsilon v,2\epsilon v]$ in log-radius. The argument of §4.6 gives a step $m$ in this band with $s_m\le T_\epsilon$ fixed. Write $\ell_j=\log r_j$ and $q_j=1-(13\log v+\ell_{j-1})/v$ up to $m$. Then $0\le q_1\le\cdots\le q_m\le1$, using $\ell_0=\delta v+O(\log v)$. Also $P_{I_m}\ge\sum_{j\le m}q_j-o(1)$ since $x(t_j)\le u_j+O(v^{-3})\le r_{j-1}+O(v^{-3})$.

Suppose no window ending at $m$ violates (4.3). Summing the suffix bounds with weights $q_j-q_{j-1}$ ($q_0=0$) gives
$\sum_{j\le m}q_jG(s_j)\le\mu\sum_{j\le m}q_j+\epsilon v$.
But $\ell_{j-1}-\ell_j=G(s_j)$ and exact integration of a linear function gives

$$
 \begin{aligned}
 \sum_{j\le m}q_jG(s_j)
 &=\int_{\ell_m}^{\ell_0}\left(1-\frac{13\log v+u}{v}\right)du
       -\frac1{2v}\sum_{j\le m}G(s_j)^2\\
 &\ge(\delta-\delta^2/2-2\epsilon)v-O(\log v).
 \end{aligned}
$$

It follows that $P_{I_m}>g+2A$ eventually, since $A=o(v)$. This persists to the end, contradicting early truncation. Thus every point of each early rectangle has a bounded split with a bad window already observed. The split may depend on the point. Taking the union over $m\le h_0$, applying (4.3) and the split estimate (4.4) with $K'=11v,S'=20v$ bounds the early mass by $O_\epsilon(v^6 e^{-b_\epsilon v}/D^2)$, allowing an extra factor $O(v)$ for separate lengths. The rectangles are disjoint at each length. After multiplication by $D^2v^{12}$ the two errors are $O(v^{18}e^{-b_\epsilon v}+v^{12}e^{-(8-2\delta)v})$, proving (5.3).

### 5.3 What the scheme observes

Independently for every layer $1,\dots,h_0$ and every test prime $t$, select $t$ with probability $\theta_t$. Selection of a word requires each letter in its assigned layer. Denote the selected part of $\mathcal F_m$ by $\mathcal G_m$. At depth zero the empty word is selected. A scheme is qualified if at every layer and for every integer group $\lfloor\log x(t)\rfloor$ the sum of $\Delta_t/t$ over selected primes in that group is at most 3.

There are at most $\lceil v\rceil+3$ groups, including the possible index $-1$. In each, the expected sum is $\sum1/t\le1+o(1)$ uniformly by Mertens at the two group endpoints. Each independent summand $X$ lies in $[0,w^{-b_0}]$, so
$\mathbb E\exp(w^{b_0}X)\le1+(e-1)w^{b_0}\mathbb EX$ by convexity. Thus the probability of any qualification failure is $O(v^2e^{-w^{b_0}})$. In any $m$ specified qualified layers in their original order the total weight of descending selected words satisfies

$$
 \sum_I\Delta_I/d_I
 \le 3^m\binom{\lceil v\rceil+3+m}{m}\le w^{16}. \tag{5.4}
$$

Indeed the group indices are nonincreasing. For each tuple of groups drop the remaining order restrictions and multiply the layer bounds. The last inequality follows from $8\log3+9\log2<16$, including the bounded ceiling errors. We shall use (5.4) also on the free positions of a partially specified word.

Let $M_0$ be the squarefree product of all primes $\le w_0$ and the union of the selected test primes across layers. Each prime occurs only once. Since $\log t=(w/v^{12})\Delta_t/t$, summing over the layers and groups gives $\log M_0\ll w/v^{10}$ on qualification, including the $O(w_0)$ contribution of small primes.

Let $S$ be the indices surviving the primes $\le w_0$ and $m_I$ the number in $S$ hitting all the prescribed classes for $I$. Define

$$
 W(\mathcal B)=\sum_{I\in\mathcal B}\Delta_I m_I,\qquad
 s'(\mathcal B)=\sum_{I\in\mathcal B}\Delta_I/d_I .
$$

For $0\le m\le h_0$ test both $\mathcal B=\mathcal G_m$ and $\mathcal B=\mathcal G_m\cap\mathcal L$ by

$$
 |W(\mathcal B)-Ms'(\mathcal B)|\le Mw^{-6}. \tag{5.5}
$$

For $m<h_0$, every test prime $t$ and every $0\le b<t$, test

$$
 \begin{aligned}
 H_{m,t,b}&=\Delta_t\sum_{\substack{I\in\mathcal G_m\\It\in\mathcal F_{m+1}}}
     \Delta_I\#\{0\le j<J:\ j\equiv b\bmod t,\, j\equiv a_q^{\rm in}\bmod q\ (q\in I)\}\\
 &\le Mw^{25}.
 \end{aligned}\tag{5.6}
$$

Here $It$ is concatenation. There is no small-prime avoidance in (5.6), and the prospective prime need not be selected. Testing **all** $b$ avoids requesting its actual class. Thus a report, meaning any failed (5.5) or (5.6), depends on the given classes only through primes of $M_0$.

### 5.4 Detection probability

For each word let $S_I$ count those in $m_I$ also avoiding every smaller available test prime, taking all test primes at the empty word. Put

$$
 Z_m=\sum_{I\in\mathcal G_m}\Delta_I\sigma_{i_I}
       \bigl(S_I-(M/d_I)C_{i_I}(R_I,b_I)\bigr).
$$

We prove

$$
 Z_0/M<-D^{-2}v^{-12}\quad\Longrightarrow\quad
 \Pr(\text{qualified and reporting})\ge w^{-60}. \tag{5.7}
$$

The variables $Z_m$ are used only in the proof. Let $E_m$ require qualification of the first $m$ layers and success of every applicable test through depth $m$. The events decrease and are determined by those layers. Write $\mathbb E_m$ for conditional expectation given the full history of the first $m$ layers. Set $E_{h_0+1}=E_{h_0}$ and $Z_{h_0+1}=0$.

For each nontruncated parent the exact least-hit decomposition uses all its available primes, and (3.1) with lower endpoint $\kappa$ uses its retained children. At that endpoint
$\sigma_i(1-C_i(R_I,\kappa))\ge0$, since $C_i(R_I,\kappa)=f_i(R_I/\kappa)$ and $f\le1\le F$ on the indicated domains. Thus the parent base term is at least $\sigma_i(m_I-M/d_I)$. All parents at a fixed depth have the same sign, so subtracting the two tested sums (5.5) controls this term on the nontruncated family by $2Mw^{-6}$. For truncated parents use $0\le S_I\le m_I$, bounded references and (5.5) on the truncated family. Conditional expectation of each retained child cancels its last multiplier, $\theta_t\Delta_t=1$. On $E_m$ we obtain

$$
 Z_m\ge\mathbb E_m Z_{m+1}-O(Mw^{-6})-O(Ms'(\mathcal G_m\cap\mathcal L)). \tag{5.8}
$$

For $m<h_0$ collect actual child counts by their next prime in
$Y_t=\sum_{I\in\mathcal G_m:\,It\in\mathcal F_{m+1}}\Delta_I S_{It}$.
For each parent the child sets are disjoint by the least-hit decomposition. On $E_m$ this gives $\sum_tY_t\le W(\mathcal G_m)\le2Mw^{16}$ and $\Delta_tY_t\le H_{m,t,a_t^{\rm in}}\le Mw^{25}$. The next-layer indicators are independent **across primes**. Grouping all parents with the same $t$ before taking the variance gives the bound $\sum_t\Delta_tY_t^2\le2M^2w^{41}$. For the reference terms the corresponding absolute sums satisfy $Y'_t\ll Mw^{16}/t$ by (5.4), whence $\sum_tY'_t\ll Mw^{16}v$ and $\max_t\Delta_tY'_t\ll Mw^{16}$. Adding the squared means and using $|x-y|^2\le2(|x|^2+|y|^2)$ gives

$$
 \mathbf1_{E_m}\mathbb E_m|Z_{m+1}|^2\ll M^2w^{42}.
$$

No conditional moment after a first failure is required.

Multiply (5.8) by $\mathbf1_{E_m}$ and integrate. Replacing the next indicator by $\mathbf1_{E_{m+1}}$ costs at most $O(Mw^{21}\sqrt{p_*})$ by Cauchy–Schwarz on $E_m\setminus E_{m+1}$, with $p_*=\Pr(E_{h_0}^c)$. For the nonnegative truncation error we may drop the indicator, and independence along each word gives exactly

$$
 \sum_{m=0}^{h_0}\mathbb E s'(\mathcal G_m\cap\mathcal L)
 =\sum_{I\in\mathcal L}d_I^{-1}.
$$

If $E_0$ fails then $p_*=1$. Otherwise telescoping and (5.3) give

$$
 Z_0/M\ge-O((h_0+1)w^{-6}+h_0w^{21}\sqrt{p_*})-o(D^{-2}v^{-12}).
$$

For $p_*\le2w^{-60}$ the right side is $-o(D^{-2}v^{-12})$ because $\delta<1$. A deficit as in (5.7) thus forces $p_*>2w^{-60}$. Subtracting the qualification failure probability proves (5.7). A scheme is equivalently the tuple of its selected prime sets, with exactly the same product probabilities.

## 6. Rare reports and rational coverage

### 6.1 What an independent residue assignment sees

Fix any qualified scheme satisfying the geometry of §5. Give the distinct primes dividing $M_0$ independent uniform residues, using one class per prime even when it appears in several layers. We show that the report probability is $O(w^{-500})$ uniformly.

For (5.5), $\mathbb E W=Ms'$ by summing over indices. For two words $I,I'$ let $H$ be their shared primes, at any positions. If $|H|\le A/4$, then
$d_H\le w^{|H|}\Delta_H\le J w^{-A/4}$ by (5.2), also for empty words by (5.1). Fix all shared and small-prime residues. The common-hit progression has $J/d_H+O(1)$ positions. Its small-prime survivors number

$$
 (M/d_H)(1+O_L(w^{-L})) \tag{6.1}
$$

for every fixed $L>0$, uniformly in these fixed residues. Indeed neighboring Bonferroni truncations at $\lfloor A/10\rfloor$ and one higher give a density gap bounded by $(\sum_{t\le w_0}1/t)^j/j!$ for $j=\lfloor A/10\rfloor+1$. This is $\exp(-\Omega(v\sqrt{\log v}))$ since the sum is $O(\log v)$. All endpoint errors total at most $w^{A/10+O(1)}$, by uniqueness of the squarefree product. Both errors are negligible relative to the scale in (6.1). The remaining classes for the two words are conditionally independent, and their conditional means differ from the original means by the same relative error. Summing covariance errors costs at most $M^2w^{32}$ times this relative error by (5.4).

For $j=|H|>A/4$, fix the entire first word’s residues and the small ones. Specifying the common letters and their positions costs at most $\binom{h_0}{j}^2$, since their order is forced. The shared part including the endpoint error costs at most
$\Delta_H(J/d_H+1)\le J(w^{-b_0j}+w^{-A/2})$.
The free letters have expected weights $\Delta_t/t$ and contribute at most $w^{16}$ by (5.4). Thus the conditional sum over second words is at most

$$
 Jw^{16}\sum_{j>A/4}\binom{h_0}{j}^2(w^{-b_0j}+w^{-A/2})=O_L(Mw^{-L}).
$$

Multiplying by the expectations of the first words and enlarging $L$ gives $\operatorname{Var} W\ll_L M^2w^{-L}$.

For (5.6) write $x=\log_w t$. CRT and (5.2) for $It$ give

$$
 H_{m,t,b}\le Jw^{16}\bigl(w^{-b_0}+w^{m-A/2-.4x}\bigr).
$$

Indeed each word’s floor error is at most $\Delta_{It}$ and there are at most $w^{16+m}$ words since $\Delta_I/d_I\ge w^{-m}$. If $x>4h_0+10$ this passes deterministically. Otherwise take $k_x=\lceil1000(x+1)\rceil$ and expand $H_{m,t,b}^{k_x}$. For any previously fixed tuple of words, expose its residues. In the next word let $H$ denote the letters shared with the exposed primes, $|H|=j$. The prescribed class $b$ costs no random coordinate, and $t$ is smaller than all letters in every participating word. The shared part is bounded by

$$
 \Delta_{H\cup\{t\}}(J/d_{H\cup\{t\}}+1)
 \le J(w^{-b_0(1+j)}+w^{-A/2-.4x}).
$$

The first term, summed over choices and positions of common letters (at most $k_xh_0$ primes are exposed), costs at most $J2^{h_0}(1+w^{-b_0})^{k_xh_0}\le Jw^6$. For the second the combinatorial factor is bounded by

$$
 \sum_j\binom{k_xh_0}{j}\binom{h_0}j
 =\binom{(k_x+1)h_0}{h_0}\le(e(k_x+1))^{h_0}.
$$

After multiplication by $w^{-A/2-.4x}$ it is $o(1)$ uniformly, because $h_0/v\le9$ and $9\log(e(1000(x+1)+2))-.4x$ is bounded above. Free letters cost at most $w^{16}$. Since $J/M\asymp v$, the sum for one more word is at most $Mw^{23}$. Iterating, or summing out the last word first in the expansion, gives $\mathbb E H_{m,t,b}^{k_x}\le(Mw^{23})^{k_x}$. The failure probability is at most $w^{-2k_x}$. For each fixed layer the band $j\le x<j+1$ contains at most $w^{2(j+1)}$ pairs $(t,b)$. Summation over bands and layers, and Chebyshev’s inequality for (5.5), prove the assertion.

We need one extension. Let $\nu$ be a finite positive measure on residue assignments, possibly of total mass different from 1. Require relative agreement within $w^{-1000}$ with the independent model on each event specifying

* survival at the small primes for at most two indices in $[0,J)$, and
* prescribed classes at at most $N_*$ distinct selected test primes,

where $N_*=\max(2h_0,h_0\lceil1000(4h_0+11)\rceil)=O(v^2)$. Either list may be empty. A zero probability requires zero mass. Expand $1,W,W^2$ separately into nonnegative indicator sums of this form. The error in the centered second moment is $O(M^2w^{32-1000})$ by (5.4). The nonnegative expansion for each required $H^{k_x}$ costs a factor at most $1+w^{-1000}$. The same union bound therefore gives

$$
 \nu(\text{report})\ll w^{-500}. \tag{6.2}
$$

All estimates in this subsection used only the displayed bounds on the populations and lengths. In particular the finite probability spaces may change with $w$.

### 6.2 A common index interval

Call members of $\mathcal B_0$ that are short, have distinct labels and possess an opportunity (4.6) **marked**. Fix one geometrically retained low label list of that kind and a position in the designated range of §4.6. Let $\mathcal P$ be the primes in that cell $(L,Le^\theta]$, $n_p=|\mathcal P|$, and $\mathcal Q$ the products of one prime in each of the other cells. Let $Q_-,Q_+$ be the products of their left and right endpoints. The actual marked pairs form a subset $\mathcal B\subseteq\mathcal P\times\mathcal Q$. If it is empty we may take an empty candidate set. Changing one coordinate need not preserve actual visits.

Put $\alpha=\log L/w$ and $Z=\exp(w/v^5)$. Then

$$
 \begin{gathered}
 1/(10^5v^2)\le\alpha\le .01,\quad
 \xi/2\le\theta\le\xi,\quad n_p\asymp\xi L/\log L,\qquad
 Q_+/Q_-\le e^{n_0\xi},\\
 \max_{y\in\mathcal Q\cup\{Q_+\}}|\log y-(2-\alpha)w|=o(w),\qquad
 |\mathcal Q|\ge Q_+e^{-O(v^2)}.
 \end{gathered}\tag{6.3}
$$

Indeed $\log(Y/(pq))=O(Kv)=o(w)$ by (3.2). Distinct labels make products injective by unique factorization. Each other cell contributes at least its upper endpoint times a constant times $\xi/w$ in cardinality, and there are $O(v)$ cells. These prime estimates use the actual shrinking widths. The relative width $e^\theta-1$ lies in $[\xi/2,2\xi]$ eventually.

For $q\in\mathcal Q$ choose the CRT representative $1\le b_q\le q$ of all its prescribed classes. For $p\in\mathcal P$ write

$$
 0\le s_p<p,\qquad s_p\equiv(a_p-b_q)q^{-1}\pmod p,\qquad
 n=b_q+q(s_p+pj).
$$

The first term for $j=0$ lies in $[1,pq]$, so positions $1\le n\le Y$ correspond to $0\le j<L_{pq}$ with $|L_{pq}-J_*|\le1$ and $L_{pq}\le\lceil J_*\rceil$, $J_*=Y/(pq)$. Use the common integer length

$$
 J=\left\lceil\frac{Y}{LQ_-}\right\rceil,\qquad
 0\le J-L_{pq}\le (e^{n_0\xi}-1)J+2 . \tag{6.4}
$$

The width bound includes the designated cell exactly once. Extend the added part to $\lceil(e^{n_0\xi}-1)J\rceil+2$ consecutive indices, a length at least $w^{D/2}$ eventually by (3.2). The upper sieve at $w_0$ bounds its survivors by $O((n_0\xi J+1)V_0)$. The original part has at most $O(J_*V_0)$ survivors by the same argument. The resulting normalized counts, with respective denominators $JV_0,J_*V_0$, differ by $O(n_0\xi+1/J_*)=o(D^{-2}v^{-12})$.

The common radius is the final discrete $R=R_{pq}$, fixed by the labels. By (3.2)–(3.3) and $J\ge J_*$ it satisfies (5.1). For each $t\le U$ the inner class is

$$
 a_t^{\rm in}\equiv(a_t-b_q-qs_p)(pq)^{-1}\pmod t . \tag{6.5}
$$

The full root survivor count on the original interval is exactly $A_{pq}$. Its comparison term is unchanged by extension. Thus the strict defect $>2/(D^2v^{12})$ of an actual marked pair implies $Z_0/M<-1/(D^2v^{12})$ for the common interval, for either sign. The change-of-length estimate is uniform even if the designated residue is reassigned. The detection implication is used on actual violations.

### 6.3 A preliminary list of fractions

A prime $t$ aligns with a reduced fraction $a/b$, $b>0$, if $ba_t\equiv a\bmod t$. Then $t\nmid b$. Write $q_E$ for the product of nonaligning prime factors of $q$. Set $\sigma=w^{-6}$ and $\sigma_2=w^{-90}$. Form a list $\mathcal T_0$ of reduced fractions satisfying

$$
 b\le LZ^{10},\qquad |a|\le Q_+LZ^{10},\qquad
 \#\{p\in\mathcal P:p\text{ aligns}\}\ge \frac{\sigma w^{-60}}{2^{15}}n_p .
$$

The integer heights automatically take the floors of the real bounds. The common aligners of two different fractions divide a nonzero integer of size at most $2Q_+L^2Z^{20}$, hence number $O(v^2)$ in $\mathcal P$. With $\eta=\sigma w^{-60}/2^{15}$, any $\lceil2/\eta\rceil$ such alignment sets would have union larger than $n_p$ by the first two inclusion-exclusion terms, since $v^2/\eta^2=o(n_p)$. Therefore $|\mathcal T_0|\le w^{67}$ eventually.

We claim that, except for weight at most $\sigma$ times the **whole box** weight, every pair in $\mathcal B$ admits a fraction in $\mathcal T_0$ aligned at $p$ with

$$
 bq_E\le LZ^{10}. \tag{6.6}
$$

All pair weights are $1/(pq)$. Suppose the claim fails. Weight variation in the box is at most $e^{n_0\xi}\le2$, so the pairs lacking such a fraction have cardinal fraction $>\sigma/2$. By (5.7) and averaging over the same scheme space, a single qualified scheme reports on such pairs of density at least $\sigma w^{-60}/4$ in the box. In the rest of this argument **edges** mean only these reporting pairs lacking a witness.

Group $q$ by $(q,b_q)\bmod M_0$. The at most $M_0^2=Z^{o(1)}$ groups of size below $Q_+/Z^3$ together contain fraction at most $Z^{-3+o(1)}$ by (6.3). A remaining group has edge density at least $\sigma w^{-60}/8$. In this group, for each fixed $p$, varying the slope $s_p$ in (6.5) modulo $M_0$ gives every residue assignment once by CRT, since the coefficient is $-p^{-1}$ at each prime of $M_0$. Thus the set $\mathcal T_p$ of **all** reporting slopes $0\le s<p$ has

$$
 |\mathcal T_p|\ll p w^{-500}+M_0\le p w^{-410}
$$

eventually, by $\log L\gg w/v^2$ and $\log M_0\ll w/v^{10}$ (absorbing the implied constant). In particular we may use $|\mathcal T_p|\le p w^{-400}$.

Write $\eta_1=\sigma w^{-60}/128$. At least an $\eta_1$ fraction of the group’s rows have $\ge\eta_1 n_p$ edges, since otherwise the average degree is below $2\eta_1 n_p$. Their points $(q,b_q)$ form a set $\mathcal X$ with at least $Q_+/Z^4$ elements in $[0,Q_+]^2$. Each edge satisfies $b_q\equiv a_p-sq\bmod p$ with $s\in\mathcal T_p$.

**A line with many rows.** Put $D_1=\lfloor Lw^{-150}\rfloor$. Choose a nonzero integer polynomial $P$ of total degree at most $D_1$ for which
$P(X,a_p-sX)\equiv0\bmod p$ identically for every specified slope. Indeed there are $N_1=\binom{D_1+2}2$ coefficients and at most
$\prod_p p^{(D_1+1)|\mathcal T_p|}$ possible congruence vectors. Take the coefficients in $[0,H_P]\cap\mathbb Z$ with $H_P$ the ceiling of the $N_1$-th root of this last product and subtract two different choices with identical vectors. Then

$$
 \log(2H_P)\ll 1+D_1^{-1}\sum_p|\mathcal T_p|\log p,\qquad
 \sum_p|\mathcal T_p|\log p\ll L^2w^{-420}.
$$

A nonzero value at any point of $\mathcal X$ would have log absolute value $\le\log(N_1H_P)+D_1\log Q_+\ll Lw^{-148}$, yet its prime divisors from edges have logarithms summing to at least $\eta_1n_p\log L\gg Lw^{-86}$. Thus $P$ vanishes on $\mathcal X$.

By the degree-uniform lattice-point bound [J, Lemma 8.3], the nonlinear irreducible components over $\mathbb C$ contain $O(D_1^4(1+Q_+^{2/3}))=o(Q_+/Z^4)$ points, since $13\alpha<2$ with fixed slack. The estimate is uniform in the coefficients. Among at most $D_1$ lines one contains $N\ge Q_+/(LZ^6)$ rows. It is nonvertical because the abscissae are distinct. Two integer points give a primitive equation $D'b_q=A'q+B'$ with $D'>0$, $(A',D')=1$. All differences are integer multiples of $(D',A')$, whence

$$
 D',|A'|\le 2Q_+/N,\qquad |B'|\le4Q_+^2/N.
$$

Write $d'=\gcd(B',D')$, $B'=d'a$, $D'=d'b$. Then $d'\mid q$ for each row since $(A',d')=1$. Dividing the equation by $d'$ shows that every $t\mid q$ with $t\nmid d'$ aligns with $a/b$. Squarefreeness gives $q_E\mid d'$. Thus $bq_E\le D'\le LZ^{10}$, $|a|\le Q_+LZ^{10}$.

**Forcing alignment at the designated prime.** For $p\nmid D'$ that does not align with this intercept, substitution yields
$(A'+D's)q\equiv D'a_p-B'\not\equiv0\bmod p$.
Each slope allows at most one class of $q$. If $N_p$ counts these edges, Cauchy–Schwarz over the occupied classes and primes gives

$$
 \left(\sum_p N_p\right)^2\le
 \left(\sum_p|\mathcal T_p|\right)\left(\sum_pN_p+O(v^2N^2)\right).
$$

Indeed a pair of different rows in the same class requires $p\mid q-q'$, with at most $O(v^2)$ such prime divisors by (6.3). After division by $n_p^2N^2$ the bound is
$O(v^2 Lw^{-400}/n_p+Lw^{-400}/N)=o(\eta_1^2)$,
as $L^2 Z^6/Q_+\to0$. Primes dividing $D'$ supply at most $O(v^2)N$ further edges. Hence at least $(\eta_1/2)n_pN$ edges align, on at least $(\eta_1/2)n_p$ distinct primes. Since $\eta_1/2>\eta$, the intercept belongs to $\mathcal T_0$ and supplies (6.6) on an edge defined to have no such witness. This proves the claim.

### 6.4 The true residues for a fixed fraction

Fix $a/b\in\mathcal T_0$ and $q\in\mathcal Q$ satisfying (6.6). Put

$$
 q_A=q/q_E,\qquad H=bq_E,\qquad C_0=(bb_q-a)/q_A,\qquad T_*=\max(H,|C_0|/L).
$$

Here $C_0$ is an integer by alignment and squarefreeness. We have $(q_A,H)=(C_0,H)=1$. Indeed an aligning factor cannot divide $b$, and a prime dividing $H$ cannot divide $bb_q-a$, by reduction if it divides $b$ and by nonalignment otherwise. Also

$$
 |C_0|/(LH)\le 1/L+(Q_+/q)Z^{10}\le Z^{12}.
$$

For $p\in\mathcal P$ with $p\nmid H$, impose the residue $a/b$ at $p$. Define

$$
 0\le k_0<p,\qquad C_0+Hk_0\equiv0\bmod p,\qquad
 m_0=(C_0+Hk_0)/p\in[C_0/p,C_0/p+H).
$$

Then $pm_0\equiv C_0\bmod H$, so $m_0$ is a unit modulo $H$. Substituting $n=b_q+q(k_0+pj)$ yields $bn-a=pq_A(m_0+Hj)$. For an originally aligned $p$ one automatically has $p\nmid H$ and $k_0=s_p$ by uniqueness in $[0,p)$. Thus the hypothetical and actual inner residues agree on every pair to which we apply detection.

For a fixed qualified scheme let $T_0=\gcd(M_0,H)$, $T_1=M_0/T_0$. Then $T_0$ is squarefree, $T_0\mid H$, $(T_1,HT_0)=1$, and $T_0T_1=L^{o(1)}$ uniformly by (6.3). The prescribed index classes are exactly the solutions of

$$
 \begin{aligned}
 k_0+pj&\equiv(a_t-b_q)q^{-1}\pmod t &&(t\mid T_0),\\
 pq_A(m_0+Hj)&\equiv ba_t-a\pmod t &&(t\mid T_1).
 \end{aligned} \tag{6.7}
$$

The second equation uses $t\nmid bH$.

Suppose $T_*>w^{C_s}$. We claim that at most $\sigma_2 n_p$ primes $p$ align and give a marked pair for this $q$. Otherwise (5.7) gives one qualified scheme reporting for at least $\sigma_2w^{-60}n_p/2$ of those primes. We bound reports under the imposed residue for this scheme over **all** $p\nmid H$ in $\mathcal P$ in two ranges. The bounds are uniform in the scheme.

### 6.5 The range $H\le L^{4/5}$

All $m_0$ lie in the half-open interval

$$
 I=[\min(C_0/L,C_0/(Le^\theta)),\,\max(C_0/L,C_0/(Le^\theta))+H)
$$

of length $Y_1=H+(|C_0|/L)(1-e^{-\theta})$. It contains the integers from the ceiling of its left endpoint up to, but excluding, the ceiling of its right endpoint. For a given integer $m$ in $I$, the condition $C_0/p\in(m-H,m]$ restricts $p$ to an interval of diameter $\le4X_1$, where

$$
 X_1=\min(\xi L,L^2H/|C_0|)
$$

with the second term omitted if $C_0=0$. This follows from the derivative on $[L,2L]$. Thus $X_1Y_1\ll\xi LH$, $Y_1\ge \xi T_*/4$ and $X_1\ge L\min(\xi,Z^{-12})=L^{1-o(1)}$.

For $(m,H)=1$ prescribe a unit $p_1\bmod T_1$ and any $k\bmod T_0$. The conditions

$$
 p\equiv p_1\bmod T_1,\qquad pm\equiv C_0+Hk\bmod HT_0
$$

fix a single unit class modulo $HT_0T_1$, whose totient is $\varphi(H)T_0\varphi(T_1)$. This modulus is $\le L^{.825}$ eventually, while $X_1\ge L^{.95}$. The prime progression upper bound [J, Lemma 2.2(iii)] on an enclosing interval of length $4X_1$ gives at most

$$
 O\left(\frac{X_1}{\log L\,\varphi(H)T_0\varphi(T_1)}\right)
$$

primes per triple. Dividing by $n_p$ bounds the fraction of reports by a constant times their mass under the measure giving each such triple weight

$$
 \frac{H}{Y_1\varphi(H)T_0\varphi(T_1)} .
$$

In (6.7) the value of $p\bmod T_0$ is fixed by $m$ alone since $T_0\mid H$. Hence $k$ gives independent uniform classes at these primes even conditional on $m,p_1$.

For fixed $p_1$ the second equation of (6.7) specifies a bijective affine function of $m\bmod t$ at each $t\mid T_1$. In a joint event of §6.1 the prescribed test classes here fix $m$ modulo a product $l\le w^{DN_*}=w^{O(Dv^2)}$ coprime to $H$. The small-prime restrictions here exclude $\nu_t\le2$ residues per prime. If any local survival probability vanishes, the event is empty. Otherwise the density product is $\gg v^{-2}$ by Mertens and $\prod_{t\ge3,\ t\ {\rm prime}}(1-1/(t-1)^2)>0$.

For a squarefree product $u$ of these small primes, CRT and inclusion-exclusion for $(m,H)=1$ give intersection count

$$
 \frac{Y_1\varphi(H)}{Hl}\prod_{t\mid u}\frac{\nu_t}{t}
 +O\left(\tau(H)\prod_{t\mid u}\nu_t\right).
$$

This includes $u=1$ and is uniform for signed interval endpoints. Apply (2.3) with prime ceiling $w$ and level $w^{v^2}$. Its relative main error is $O(e^{-c_{11}v^2})$. The sum of floor errors divided by the sifted main term is at most

$$
 \frac{\tau(H)H}{\varphi(H)Y_1}\,w^{O(Dv^2)}
 \ll Y_1^{-3/4}w^{O(Dv^2)},
$$

using $H\le Y_1$ and the elementary divisor bound $\tau(H)H/\varphi(H)\ll H^{1/4}$. Since $Y_1\ge \xi w^{Dv^4}/4$, both errors together are eventually below $w^{-1000}$. Averaging over $p_1$ and the independent $T_0$ coordinates verifies the exact relative criterion of (6.2), even for the empty event specification. The actual fraction reporting is $O(w^{-500})$.

### 6.6 The range $L^{4/5}<H\le LZ^{10}$

Subdivide $(L,Le^\theta]$ into $O(1+\xi |C_0|/(LH))=L^{o(1)}$ disjoint half-open intervals so that $C_0/p$ varies by at most $H$ on each. One can divide its monotone image into intervals of length at most $H$, keeping one piece for a constant image. On a piece of length $X\le L$, the possible $m_0$ lie in an interval of length $Y_2\le3H$. A pattern specifies

$$
 (p\bmod T_0,\ k_0\bmod T_0,\ p\bmod T_1,\ m_0\bmod T_1),
$$

with the two $p$ classes units. The pattern count is $M_{\rm pat}=T_0\varphi(T_0)T_1\varphi(T_1)=L^{o(1)}$.

We give the completion estimate in the strength needed here. It also explains why the pieces require no minimum width. Put $N=HT_0$, so $L^{4/5}<N\le L^{1+o(1)}$. Let $k$ represent the prescribed second coordinate and $c'=C_0+Hk$, a unit modulo $N$. For squarefree $l\le L^{1/10}$ coprime to $HT_1$, count integer pairs $(p,m)$ in the rectangle with $l\mid p$, the prescribed classes of $p,m$, and $pm\equiv c'\bmod N$. The answer is

$$
 \frac{XY_2\varphi(N)}{l T_1^2N^2\varphi(T_0)}
 +O\left(L^{o(1)}N^{3/4}
       \left(1+\frac{Y_2}N+\frac{X}{lN}\right)\right). \tag{6.8}
$$

For a proof, write $e_N(x)=\exp(2\pi i x/N)$. The complete sum
$K(a,b)=\sum_{r\bmod N}^{*}e_N(ar+bc'r^{-1})$ over units satisfies

$$
 |K(a,b)|\le N^{3/4+o(1)}\gcd(a,b,N)^{1/4}.
$$

Indeed orthogonality makes $\sum_{a,b\bmod N}|K(a,b)|^4$ equal to $N^2$ times the number of unit quadruples with equal pair sums and equal inverse pair sums. For a common sum $s$, take the two pairs $(x,s-x),(y,s-y)$. With $N'=N/\gcd(s,N)$ the inverse condition implies
$N'\mid(x-y)(s-x-y)$.
The map to these two factors modulo $N$ has fibers of size at most 2. Summing over $d\mid N'$ with the first factor divisible by $d$ and the second by $N'/d$ bounds the count by $2\tau(N')N^2/N'$. As $\sum_{s\bmod N}\gcd(s,N)\le N\tau(N)$, the fourth moment is at most $N^{4+o(1)}$. Multiplying $a$ by a unit and $b$ by its inverse preserves the sum. Its orbit has $\varphi(N/\gcd(a,b,N))$ members by reduction of units, giving the asserted bound.

Now restrict $r$ to the specified unit class modulo $T_0$ by additive orthogonality. The zero frequency in both variables counts $\varphi(N)/\varphi(T_0)$ such units. For other frequencies the shifts of $a$ are multiples of $N/T_0$, so the gcd in the last bound increases by a factor at most $T_0=L^{o(1)}$. For the first interval impose $l\mid p$ and $p\bmod T_1$ by a progression of step $lT_1$, and for the second use step $T_1$. Both steps are units modulo $N$. Expand their residue counts modulo $N$ in finite Fourier series, normalized by $1/N$. The two constant coefficients are $X/(lT_1N)+O(1/N)$ and $Y_2/(T_1N)+O(1/N)$. For either series the sum of absolute coefficients over nonzero frequencies divisible by $d\mid N$ is $O((1+\log N)/d)$ by the geometric sum bound, since multiplication by its step permutes these frequencies. Use $\gcd(a,b,N)^{1/4}\le\sum_{d\mid(a,b,N)}d^{1/4}$. Two nonzero frequencies cost $L^{o(1)}$ after summing over divisors, and one zero frequency costs additionally at most the corresponding constant coefficient. The rounding errors in the zero term are absorbed as well. This proves (6.8), a version of [J, Appendix A] sufficient for the moving rectangle.

Sieve the first coordinate by primes up to $L^{1/4800240}$ not dividing $HT_1$, at level $L^{1/10}$ as in `Eq1962LargePair.finite_rectangle`. Here $g(t)=1/t$ by (6.8). All actual designated primes survive. For the upper bound one may restrict the sieving set further to primes up to $L^{1/(10s_0)}$, taking any sufficiently large fixed $s_0\ge480024$ in (2.3) and keeping the same level. By Mertens the resulting density is at most
$O(HT_1/(\varphi(H)\varphi(T_1)\log L))$.
The divisor-weighted errors sum to at most

$$
 L^{o(1)}\bigl(N^{3/4} L^{1/10}+L N^{-1/4}\bigr)\ll L^{9/10},
$$

since $Y_2\le3H$, $X\le L$. Using $\varphi(N)=T_0\varphi(H)$ gives the upper bound per piece and pattern

$$
 O\bigl(X/(M_{\rm pat}\log L)\bigr)+O(L^{9/10}). \tag{6.9}
$$

The rectangle may count extra pairs. Every actual prime has its specified pair and pattern. Conditional on both unit $p$ classes, uniform choices of the other two pattern coordinates yield exactly independent uniform residues via (6.7). The reporting patterns thus have fraction $O(w^{-500})$. Piece lengths sum to the actual cell span and the total number of pieces times patterns is $L^{o(1)}$. The total reports are
$O(w^{-500}\xi L/\log L)+L^{9/10+o(1)}=o(w^{-150}n_p)$.
Both height ranges contradict the lower report count in §6.4.

### 6.7 Coverage of the marked pairs

Call $a/b$ admissible if reduced with $b>0$, $b\le w^{C_s}$ and $|a|\le Yw^{C_s+2}$. Let $\mathcal T$ be $\mathcal T_0$ filtered by admissibility. For each fixed fraction and cofactor satisfying (6.6) with $T_*>w^{C_s}$, the cardinal bound of §6.4 gives a reciprocal-weight bound $2w^{-90}$ times the entire designated-cell weight. Sum first with weights $1/q$ over the true cofactors, then over $\le w^{67}$ fractions. With §6.3 the total discarded weight is at most $(w^{-6}+2w^{-23})$ times the entire box weight.

On the remaining marked pairs some aligned fraction has $H,|C_0|/L\le w^{C_s}$. Then $b,q_E\le w^{C_s}$ and every factor $t\mid pq$ with **lower cell exponent** $l(t)>C_s$ aligns, since otherwise $t\mid q_E$ and $t>w^{C_s}$. Also $pq\le Y$ from (3.2), so $q_A L\le Y$ and

$$
 |a|\le bq+q_A|C_0|\le2Yw^{C_s}\le Yw^{C_s+2}.
$$

The witness therefore belongs to the same filtered list. If $\mathcal U$ denotes marked pairs admitting no fraction in $\mathcal T$ aligned on all factors with $l(t)>C_s$, we have proved

$$
 |\mathcal T|\le w^{67},\qquad
 \sum_{(p,q)\in\mathcal U}\frac1{pq}
 \le w^{-5}\sum_{(p,q)\in\mathcal P\times\mathcal Q}\frac1{pq}. \tag{6.10}
$$

The table is common to the whole list and designated position for the given residue assignment. At positions outside the designated range the corresponding marked-pair set is defined to be empty. This gives the quantifiers of `CandidateCoverageFive`, including empty boxes.

## 7. First stops and the analytic estimate

For each large cell (§4.6) record an admissible fraction if at least $.94$ of its primes by cardinality align with it. Make this choice once for the given assignment. Two distinct such fractions would have at least $.88$ of the cell in common. Their common aligners divide a nonzero cross-product difference of log magnitude $O(w)$, since $C_sv=o(w)$. They number at most $O(w/(vw^{\alpha_3}))$, whereas the cell cardinality exceeds every fixed power of $w$ uniformly. Thus the record is unique eventually.

Read the word in decreasing prime order. Remember the first prime aligning with a record of its own cell and remember that fraction permanently. Stop at the first nonempty even prefix of length at most $n_0$ in distinct cells satisfying (4.6) at which a fraction has been remembered and **every** prime in the prefix aligns with it. This test includes primes before the remembered one. It depends only on the prefix. We prove both requirements of §3.3 for this rule.

### 7.1 A prime estimate in moving intervals

We use one substantial external analytic theorem, separately from the Jacobsthal sieve. The fixed half-plane theorem [Z] gives nonvanishing of every Dirichlet $L$-function in $\Re s>7/8$ away from the principal pole, including the corresponding zeta assertion. The specific imported statements are `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re` and `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`. We derive the exact interval estimate needed here.

For each integer $q\ge1$, $(a,q)=1$ and $X\ge1$, let $\theta(X;q,a)$ sum $\log p$ over primes $p\le X$ in the class. Put $\mathcal H(q,X)=\log(q(X+6))$. Uniformly,

$$
 \theta(X;q,a)=X/\varphi(q)+O\bigl(X^{31/32}\mathcal H(q,X)^3\bigr). \tag{7.1}
$$

**Logarithmic derivatives.** For nonprincipal $\chi$ use $F_\chi=L(s,\chi)$, and for the principal character of conductor one use $F_1(s)=(s-1)\zeta(s)$ with $F_1(1)=1$. For $15/16\le\sigma\le2$ one has

$$
 |F_\chi'(\sigma+it)/F_\chi(\sigma+it)|\ll \mathcal H(q,|t|).
$$

Here is a direct disk argument. Choose center $s_0=5/4+it$ for $\sigma\le3/2$ and $7/4+it$ otherwise. The disk of radius $.37$ is inside the zero-free half-plane, and the evaluation point is within $.3125$ of the center. At the center the Euler product gives a uniform positive lower bound for $|F_\chi|$, also for $F_1$ since $|s_0-1|\ge1/4$. On the disk, partial summation using period sums bounded by $q$ gives $|L(s,\chi)|\ll q(1+|t|)$ for nonprincipal characters. For zeta the identity
$\zeta(s)=s/(s-1)-s\int_1^\infty\{u\}u^{-s-1}\,du$
gives $|F_1(s)|\ll(1+|t|)^2$. The analytic logarithm of $F_\chi(s)/F_\chi(s_0)$ vanishing at the center has real part bounded above by $O(\mathcal H(q,|t|))$. Borel–Carathéodory on radius $.34$ and Cauchy’s estimate on the smaller disk prove the assertion. The formal nonprincipal argument uses the local zero expansion at $3+it$ with radius $5/2$. Its normalized zeros have real part $\le-17/20$, separated by at least $1/40$ from the evaluation segment.

**Riesz smoothing.** Put $a_n=\chi(n)\Lambda(n)$ with $\Lambda$ the von Mangoldt function. For the two cases just considered let

$$
 \mathcal R_\chi(X)=\sum_{n\le X}a_n(1-n/X)
 =\frac1{2\pi i}\int_{(2)}-\frac{L'}L(s,\chi)\frac{X^s}{s(s+1)}\,ds .
$$

Absolute convergence on the line permits termwise integration. The kernel integral at argument $u$ is $(1-u^{-1})_+$, by the residues at $0,-1$ for $u>1$, closing to the right for $u<1$, and continuity at 1. In the zeta case split $-\zeta'/\zeta=1/(s-1)-F_1'/F_1$. The isolated pole integral on the original line equals

$$
 B(X)=X/2-1+1/(2X)\qquad(X\ge1)
$$

by the three residues at $1,0,-1$ and continuity. Shift the **regular** integral to $15/16$. The horizontal segments at $\pm T$, $T\ge2$, cost $O(X^2\mathcal H(q,T)/T^2)$, the tails on the original line are $O(X^2/T)$, and the shifted vertical integral is

$$
 \ll X^{15/16}\int_{\mathbb R}\frac{\mathcal H(q,|t|)}{1+t^2}\,dt
 \ll X^{15/16}\mathcal H(q,X).
$$

Let $T\to\infty$. In particular, with $\epsilon_\chi=1$ in the zeta case and 0 in the nonprincipal case, we have the convenient common bound

$$
 \mathcal R_\chi(X)=\epsilon_\chi B(X)+O(X^{15/16}\mathcal H(q,X)^3).
$$

**Removing the weight.** Set $\Delta=X^{-1/32}$ and $X'=(1+\Delta)X$. Direct expansion gives

$$
 \frac{(1+\Delta)\mathcal R_\chi(X')-\mathcal R_\chi(X)}{\Delta}
 =\sum_{n\le X}a_n+\sum_{X<n\le X'}a_n\frac{X'-n}{\Delta X}.
$$

The coefficient at $n=X$ is 1 even for integral $X$. The second sum has absolute value at most $(\Delta X+1)\log X'$ since $|a_n|\le\log n$. This step is valid for complex characters. The same difference quotient applied to $B$ is $X+\Delta X/2-1$. Both $X^{15/16}/\Delta$ and $\Delta X$ equal $X^{31/32}$, giving the sharp prefix estimate with main term $\epsilon_\chi X$. For the principal character modulo general $q$, remove prime powers based at primes dividing $q$, at cost at most $\omega(q)\log X$. Character orthogonality on a reduced class averages $\varphi(q)$ errors with coefficient $1/\varphi(q)$. The remaining prime powers of exponent at least two cost $O(\sqrt X\log(2X))$ by grouping by base. This proves (7.1), including $q=1$.

**Moving parameters.** For fixed $a_2<a_3$, $a_3>0$, $C,A>0$, uniformly for

$$
 vw^{a_3}\le\log X\le2w,\quad 0<h\le X,\qquad
 \log(qX/h)\le Cvw^{a_2},
$$

we obtain

$$
 \sum_{\substack{X-h<p\le X\\p\equiv a\bmod q}}\log p
   =\frac{h}{\varphi(q)}(1+O_A(w^{-A})). \tag{7.2}
$$

Subtract the two prefixes, using zero count and a bounded main term if $X-h<1$. After division by $h/\varphi(q)$ the error is
$O(X^{-1/32}e^{Cvw^{a_2}}\mathcal H(q,X)^3)$, which has the asserted decay since $a_3\le1$ on any eventually nonempty range and then $\mathcal H(q,X)=O(w)$. This is the fixed-half-plane route to (1963) of [A].

### 7.2 The actual first-stop groups

Group the first stops by the ordered cell list, remembered position and primes at all other positions. Let $\mathcal P'$ be the remembered cell’s prime population, $a/b$ its record, $q'$ the product of the fixed other primes and $P$ the last prime. The remembered label is at least $w^{\alpha_3}$ and the last at most $w^{\alpha_2}$, so they are distinct, $P\mid q'$, and $P$ is the least prime of $q'$. Every factor of $q'$ aligns, hence $(b,q')=1$.

In a nonempty group every aligned replacement $p\in\mathcal P'$ preserves the entire first-stop decision. The strict order and geometric retention follow from the distinct cells. Prefixes preceding the remembered position do not change. On every subsequent prefix the first record is still the same, and the only altered alignment test for that fraction remains true. Consequently no earlier stop is introduced and the given stop still occurs. Conversely a replacement in this group must align. Thus the group consists exactly of the aligned replacements. Each actual stop has a unique such key. The argument freezes all records under the **original** assignment.

For all replacements the same discrete radius $R$ satisfies (4.6). Tracking gives, uniformly even over the real endpoints of the remembered cell,

$$
 J_p=\frac{Y}{pq'},\qquad
 \log_P J_p=\frac{R-g+o(1)}{x(P)}\in[2,2.18],\qquad
 2\le R/\beta^-(P)\le2.17 . \tag{7.3}
$$

Indeed $x(P)=l(P)+O(\xi/v)$, $\beta^-(P)=l(P)+o(1)$ and $g=o(l(P))$. The real endpoint version follows by variation of $\log p$ by at most $\xi$. Also $b\le w^{C_s}<P$.

For all primes of $\mathcal P'$ define $T_p$ by counting $1\le n\le Y$ with $pq'\mid bn-a$ and $n\not\equiv a_t\bmod t$ for every prime $t<P$. This imposes the aligned residue on $p$ solely for counting. On the actual group $T_p=S_{pq'}$ by CRT and the strict final endpoint. We establish

$$
 \sum_{p\in\mathcal P'}T_p\ge .42 V(P^-)\sum_{p\in\mathcal P'}J_p,
 \qquad T_p\le 2J_pV(P^-). \tag{7.4}
$$

**Upper bound.** On the progression of length $J_p+O(1)$ each $t<P$ forbids one index class. Take $R_0=P^{.98}$ and $G_0=\sum_{r\le R_0}\mu_{\rm M}(r)^2/\varphi(r)$, where $\mu_{\rm M}$ is Möbius’ function. On squarefree $d\le R_0$ choose weights by

$$
 \sum_{\substack{d\le R_0\\r\mid d}}\lambda_d/d=
       \mu_{\rm M}(r)/(G_0\varphi(r))\quad(r\le R_0\text{ squarefree}).
$$

Inversion gives $\lambda_1=1$ and $|\lambda_d|\le d/\varphi(d)$, as the residual sum over squarefree multiples after removing $d$ is at most $G_0$. Using $\gcd(d,e)=\sum_{r\mid d,e}\varphi(r)$ gives $\sum_{d,e}\lambda_d\lambda_e/[d,e]=1/G_0$. Square the sum of weights for which all corresponding classes are hit. The square is 1 at a survivor and nonnegative elsewhere. CRT bounds the resulting count by $J_p/G_0+O(R_0^2\log^2 R_0)$, using $d/\varphi(d)\ll1+\log R_0$. Grouping positive integers by their radical gives $G_0=\sum_{\operatorname{rad}(m)\le R_0}1/m\ge\log R_0$. Now $J_p\ge P^2$, $V(P^-)\sim1/(E\log P)$ and $E/.98<2$ prove the upper bound.

### 7.3 Uniform lower bound on subintervals

Subdivide the full real remembered cell into $\lceil w^{2C_s+10}\rceil$ equal pieces $(X-h,X]$. Write $x=X-h$, $J^\circ=Y/(xq')$ and $s^\circ=\log_P J^\circ$. Then $h/x\asymp \xi w^{-2C_s-10}$. Let $B^\circ=(bY+|a|)/(xq')$. By $C_s=o(w^{\alpha_1})$ and admissibility,

$$
 \begin{gathered}
 2\le s^\circ\le2.18,\qquad
 B^\circ\le P^{s^\circ+.01},\\ B^\circ\le bJ^\circ P^{1/200},
 \qquad B^\circ h/X\le bJ^\circ/4000 .
 \end{gathered} \tag{7.5}
$$

In fact the last ratio to $bJ^\circ$ tends to zero, since $(1+|a|/(bY))h/X\ll(1+w^{C_s+2})\xi w^{-2C_s-10}$. Also $P^{1/200}>8000$ eventually. With $\bar\alpha=\alpha_2+(\alpha_3-\alpha_2)/4$ we have

$$
 \begin{gathered}
 vw^{\alpha_3}\le\log X\le 2w,\quad
 \log P\le vw^{\bar\alpha},\\
 \log(b\operatorname{rad}(b))+\log(X/h)\ll vw^{\bar\alpha},
 \qquad \log X\le1.001\log x.
 \end{gathered}
$$

This verifies the moving scales of the subsegment estimate, with exponent $s^\circ+.01\le2.22$.

Write $bn-a=pq'm$. The congruence $pq'm\equiv-a\bmod b$ is required as well. Take the intersection $I$ over the piece of the real intervals

$$
 -a/(pq')<m\le (bY-a)/(pq').
$$

The strict left endpoint expresses $n>0$ once integrality is imposed. One may restrict to the intersection over the closed piece. Each endpoint varies by at most $B^\circ h/X=o(bJ^\circ)$, so $|I|=(1+o(1))bJ^\circ$ and $|m|\le B^\circ$.

Let $\mathcal E$ consist of primes $t<P$ not dividing $b$ and not aligning. Use only

$$
 m=\pm d_0\ell,\qquad d_0\le P^{.95},\qquad
 t\mid d_0\Rightarrow t\in\mathcal E\quad(t\text{ prime}),\qquad \ell>P\text{ prime}.
$$

The representation is unique since $\ell$ is the only prime factor above $P$, with exponent one. All such $m$ are coprime to $b$. On each side of zero remove $|m|<P^{-.005}|I|$, and discard any remaining component shorter than $P^{-.005}|I|$. This loses $O(P^{-.005}|I|)$ in length. After absolute value and division by $d_0$, each retained interval has lower endpoint at least $P^{1.04}$ and relative length $\gg P^{-.010}$ by (7.5). Apply (7.1) with $q=1$ at both ends. Its relative error tends to zero since $1.04/32>.010$, and a change of endpoint inclusion costs at most two primes. Removing log weights using $\log\ell\le(s^\circ+.01)\log P$ yields at least

$$
 (1-o(1))\frac{|I|}{d_0(s^\circ+.01)\log P} \tag{7.6}
$$

choices for each $d_0$, counting both signs as applicable.

For a fixed such $m$, integrality first gives one unit class for $p\bmod b$. For each $t\mid b$, among its $t$ lifts modulo $bt$ exactly one makes $n\equiv a_t\bmod t$, since increasing $p$ by $b$ increases $n$ by $q'm$, a unit modulo $t$. Writing $p=p_0+bj$ and applying CRT to $j$ shows that the allowed classes modulo $Q=b\operatorname{rad}(b)$ have relative density

$$
 \frac{\prod_{t\mid b}(t-1)}{\varphi(Q)}
 =\frac1{\varphi(b)}\prod_{t\mid b}(1-1/t)=\frac1b
$$

among units, also for $b=1$. For an aligning $t<P$, $t\nmid m$, so avoidance is automatic. For $t\in\mathcal E$ dividing $d_0$ it is also automatic, since $bn-a\equiv0$ and $ba_t-a\not\equiv0\bmod t$. Each remaining $t\in\mathcal E$ forbids one unit class of $p$. Put

$$
 W_{\mathcal E}(d_0)=\prod_{\substack{t\in\mathcal E\\t\nmid d_0}}
                        (1-1/(t-1)).
$$

A zero factor makes the corresponding lower bound trivial. Otherwise all remaining primes are odd and $W_{\mathcal E}(d_0)\gg1/\log P$ by Mertens and the convergent correction product.

For each allowed class modulo $Q$ use (2.3) on the primes of the piece with weights $\log p$ and level $P^{A_2}$ for a sufficiently large **fixed** $A_2$. An intersection at squarefree $l\le P^{A_2}$ is one reduced class modulo $Ql$, with density $1/\varphi(l)$ relative to $h/\varphi(Q)$. Since $\log(QlX/h)\ll_{A_2}vw^{\bar\alpha}$, apply (7.2) with $a_2=\bar\alpha$, $a_3=\alpha_3$. The weighted error sum relative to $h/\varphi(Q)$ is

$$
 \ll_A w^{-A}\prod_{3\le t<P,\ t\ {\rm prime}}
          (1+2^{C_{\rm sv}}/(t-1))\ll w^{-A}(\log P)^{O(1)} .
$$

Choose $A_2$ to make its fundamental-lemma error less than $.001$, then $A$ to make the displayed error $o(W_{\mathcal E})$. Sum over classes, remove log weights and use (7.2) at modulus 1 to write the actual piece population as $N_{\rm sub}\sim h/\log x$. At least $.995\,N_{\rm sub}W_{\mathcal E}(d_0)/b$ primes work for the given $m$.

**Divisor mass.** Uniformly in $\mathcal E$,

$$
 \sum_{\substack{d_0\le P^{.95}\\t\mid d_0\Rightarrow t\in\mathcal E\ (t\ {\rm prime})}}
       \frac{W_{\mathcal E}(d_0)}{d_0}
 \ge (.95-o(1))e^{-\gamma}. \tag{7.7}
$$

For each $t\in\mathcal E$ take an independent exponent with probability $1-1/(t-1)$ at zero and $t^{-j}$ at each $j\ge1$. These probabilities sum to 1. The left side is the probability that the product of the prime powers is at most $P^{.95}$. Adding primes only decreases it. For the full set of primes below $P$ the product is necessarily even. Writing $T=P^{.95}$, the probability is

$$
 \prod_{2<t<P,\ t\ {\rm prime}}\left(1-\frac1{t-1}\right)
 \sum_{\substack{d\le T\\2\mid d}}\frac1d
       \prod_{\substack{t\mid d\\t>2,\ t\ {\rm prime}}}
                  \left(1+\frac1{t-2}\right).
$$

The prefactor is asymptotic to $2\mathfrak C/(E\log P)$ with
$\mathfrak C=\prod_{t>2,\ t\ {\rm prime}}(1-1/(t-1)^2)>0$.
For a fixed finite set of odd primes discard all other factors in the inner product and expand. Each squarefree product $r$ in the expansion contributes a harmonic sum over $2r\mid d$ equal to $(\log T)/(2r)+O_r(1)$. Dividing by $\log T$ and taking a lower limit gives at least half the finite product of $1+1/(t(t-2))$. Increasing the finite set to all odd primes gives $1/(2\mathfrak C)$. This proves (7.7).

For fixed $p$ different $m$ give different $n$, so (7.6)–(7.7) and the prime count give a total on the piece at least

$$
 \left(\frac{.995\cdot .95}{2.22}-o(1)\right)
      V(P^-)\sum_{p\ {\rm in\ piece}}J_p .
$$

Here $|I|/b\sim J^\circ$, $J_p/J^\circ\to1$ uniformly and $V(P^-)\sim1/(E\log P)$. The coefficient exceeds $.42$ eventually. All pieces have the same relative bound and disjoint prime endpoints. Summation proves (7.4).

### 7.4 Positivity and the remaining bad mass

At most $.06$ of the remembered primes are unaligned. The ratio of the largest $J_p$ to the smallest is at most $e^\xi\le1.01$ eventually. Subtracting the upper bound in (7.4) for unaligned replacements leaves at least

$$
 (.42-2\cdot .06\cdot1.01)V(P^-)\sum_{\mathcal P'}J_p
 =.2988\,V(P^-)\sum_{\mathcal P'}J_p
$$

in true counts. The reference at an actual stop is exactly
$J_pV(P^-)f(R/\beta^-(P))$. By (7.3) it is nonnegative and at most $.26J_pV(P^-)$ since $2E\log(1.17)/2.17<.26$. Even subtracting the references for the entire cell leaves a margin of $.0388\,V(P^-)\sum_{\mathcal P'}J_p$. The partition into actual groups therefore gives the required nonnegative stopped sum in (3.4).

It remains to bound the mass of continuing bad nodes. Long, repeated-cell and missed-opportunity words were estimated in §4. In each remaining full box, discard the exception of (6.10). Use the product probability on the full box proportional to $1/(pq)$, under which prime choices in different cells are independent. A candidate witnessing coverage aligns on all large cells, since $C_s<w^{\alpha_3}$. In the first large cell the probability of aligning with two different candidates is $O_A(w^{-A})$ for every fixed $A$. Indeed each pair shares at most $O(w/(vw^{\alpha_3}))$ primes by the cross-product bound, there are at most $w^{134}$ pairs, and weights vary by at most $e^\xi$ in the cell. Except for this event the first chosen prime fixes at most one possible candidate.

Condition only on this first prime. If there is no large cell recording the candidate, the probability that all remaining large selections align is at most $.941^{c_8v-1}$, by the cardinal threshold and $e^\xi\cdot.94\le.941$. If a cell records the candidate, a covered word must align there. Remembering a different record first would require a prime aligning with two distinct admissible fractions, one a table candidate and the other its cell record. The same cross-product bound summed over $O(v)$ cells and at most $w^{67}$ candidates makes this event $O_A(w^{-A})$. These estimates hold on the full boxes before restricting to actual marked pairs.

Otherwise the correct candidate has been remembered before the opportunity. Every label through that prefix is at least $w^{\alpha_1}>C_s$, and all large cells precede the opportunity by the decreasing order. Thus all selected primes up to that point align and the path has already stopped or stops there. It cannot give a continuing marked node. We have proved a relative bound $O(w^{-\eta})$ per box for some $\eta>0$ including (6.10).

One may use just the first crossing of §4.6 for each list. Summing over all possible designated positions increases the bound by at most a factor $n_0$, since the product decomposition is bijective at a fixed list and position and distinct lists give distinct products. The whole-box estimate (4.5) therefore gives marked mass $O(v^8w^{-\eta}D^2/B^2)$. Adding the long, repeated and missed bounds allows

$$
 q(z)\ll v^8w^{-\eta}+w^{-c_9}+(w^{-100}+w^{-17})B^2/D^2 .
$$

In particular $q(z)v^{14}\to0$. This proves the last part of (3.5).

## 8. Completion and formal scope

The root comparison in (3.4), the stopped sum of §7.4 and (3.6) yield, uniformly in the assignment,

$$
 \frac{N(Y,z)}Y\ge V(z) f_0\left(\frac{R_1}{\beta(z)}\right)-o(B^{-2})
$$

because $V_0\kappa/\beta(z)=V(z)$. The shift acts on the radius before division by the prime coordinate. In fact $R_1=Bs+\lambda v$ exactly, and $\beta(z)=B(1+O(e^{-c_{12}\sqrt w}))$. Hence

$$
 \frac{R_1}{\beta(z)}-s=\lambda v^2/w+o(v^2/w).
$$

Both arguments approach 2. The derivative $f_0'(2)=E$ and $wV(z)\to1/E$ give

$$
 V(z)\left(f_0(R_1/\beta(z))-f_0(s)\right)
     =(\lambda+o(1))v^2/w^2 .
$$

Since $d_2<\lambda$, this proves (2.2), and §2 proves (1882). $\square$

### Formal companion

The declaration in `DotJac20261227.DayActualCandidateCoverage177` has the following type.

```lean
theorem actual_global_decimal {c : ℝ} (hc : c < 1.4994651597155250443) :
    ∀ᶠ k : ℕ in atTop,
      (JacobsthalResearch.h k : ℝ) ≤ JacobsthalQueue.squareScale c k
```

Here `JacobsthalResearch.Semantics` defines the least positive valid length and its maximum over the positive moduli of §1. The eventual quantifier follows the choice of the fixed real coefficient. `squareScale` is real valued and `squareLength` uses a natural-number floor. Residue assignments in the final comparison are functions $\mathbb N\to\mathbb N$. Arbitrary signed residues are represented by their least nonnegative remainders.

The following correspondences identify the main transitions in the formal argument. The human proof sometimes uses different estimates en route to these conclusions.

| Argument | Formal location in the companion |
|---|---|
| Signed outer recurrence and loss | `DayOuter1893.real_recursion`, `DayLossPartition170.actual_loss_budget`, `DayLossScale170.normalized_tree_loss` |
| Drift, probability and finite prime mass | `Eq1905Calibration.drift_exact`, `Eq1905Calibration.equation1905_calibrated`, `Eq1911AllTerminal.actual_terminal_products_sum` |
| Second expansion and opportunity | `EqCanonical1911InnerWhole.actual_inner_low_whole`, `EqCanonical1916ResidualMissed.actual_residual_miss_weight` |
| Truncation and finite sampling | `DayThinTestingTotal230.actual_truncation_little_o`, `DayThinDetection231.qualified_detection`, `DayActualSchemeMeasure231.scheme_event_mass` |
| Common indices and rational list | `DayLiteralCommon1951.actual_literal_deviation`, `DayFirstStructured1953.first_structured_weight`, `DayFixedFraction1958.actual_fixed_fraction_rare` |
| Admissible witnesses and transport to visits | `DayActualCandidateCoverage177.actual_candidate_coverage`, `Eq1946ActualSchemeCandidateFive.marked_budget_of_coverage_five` |
| Moving prime sum | `fixedPlane_residueTheta_error`, `fixedPlane_eq1963_actual_sum` in `OAI.Erdos970.Erdos970Dependency.SiegelWalfisz` |
| True first stops | `StopActualSubsegment177.uniform_actual_subsegment`, `MorningStopCertifiedGroup177.actual_record_group`, `CloudCanonicalStopScore177.actual_stop_budget` |
| Final comparison | `DayCanonicalFinalCore177.h_of_actual_three_budgets`, `DayCanonicalSourceParametersFinal177.source_scale_choice`, `Eq1946ActualSchemeAllC.below_decimal_of_coverage_five` |

The last transfer takes a candidate-coverage premise. The companion proves it in `actual_remaining_coverage_five` and applies the transfer to that proof in `actual_global_decimal`. The final statement has no further sieve or analytic hypothesis. The proof here concerns (1882) alone.

The archived checks for the original pinned Lean 4.34.1 workspace report successful target build, strict elaboration, direct kernel check and audit of the three final declarations. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. A separate fresh kernel replay of the imported environment returned exit status 0. Its 14,811 module names match the source ledger, which includes 469 project modules. These results refer to the original workspace. A separate cold build from the reconstructed source distribution is not recorded. The full replay took 31 minutes 17.22 seconds, with 863,380 entries in the imported environment constant map (not a count of theorems). The exact pinned source, complete theorem-signature map, and replay receipts accompany this manuscript.

## References

[I] H. Iwaniec, [*On the problem of Jacobsthal*](https://doi.org/10.1515/dema-1978-0121), Demonstratio Mathematica **11** (1978), 225–232.

[J] OpenAI, [*A quadratic bound for Jacobsthal’s function*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf), 25 September 2026. See Lemmas 2.1–2.3, §4, Lemma 8.3 and Appendix A. [Formal sources](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Jacobsthal).

[Z] OpenAI, [*The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane Re s > 7/8*](https://github.com/openai/math/tree/main/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026), September 2026. [Pinned Dirichlet and zeta nonvanishing statements](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean).

[B1] R. Banthia, [*A logarithmic gain for unrestricted prime coverings*](https://github.com/anotb/erdos-687-log-gain/releases/tag/v0.2.1), 4 December 2026. PALOMAR-2026-12-04-000091, [theorem file](https://github.com/anotb/erdos-687-palomar/blob/448df91424da4b0908348bfaa4b92a6275d7cfb0/Solution.lean).

[X] xiao-qiu-qiu, [*A Superlogarithmic Saving for Jacobsthal’s Function*](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/blob/48cf4ece9f334a68ddf817efcdada2e2bf14b989/README.md), v1.0.0, 14 December 2026, and [v2.0.0](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/releases/tag/v2.0.0), 15 December 2026.

[Y] H. Yoon, [*Arbitrary logarithmic savings for prime coverings and Jacobsthal’s function*](https://doi.org/10.5281/zenodo.25373124), 18 December 2026. [Theorems 1.1 and 1.2](https://github.com/hoonseokyoon/prime-coverings/blob/169633a04d66f84de6bec4fbcf1285be6b6850ad/Solution.lean).

[B2] R. Banthia, [*A quantitative lower bound for the interval sieve of Banks, Ford and Tao*](https://github.com/anotb/erdos-687-log-gain/blob/v0.3.0/survivors/quantitative/paper/rate.tex), 21 December 2026. [PALOMAR-2026-12-21-000097 v1, theorem file](https://github.com/anotb/erdos-687-palomar/blob/9fa949f377dd460c9d3e25fa50845940d933f036/Solution.lean), especially `IntervalRate.arbitrary_primes` and `PrimeCovering.jacobsthal_rate`. [Formal Conjectures PR 11070](https://github.com/google-deepmind/formal-conjectures/pull/11070).

[A] Astra, [*Further logarithmic savings for Jacobsthal’s function*](https://github.com/XYZOTZ/jacobsthal-lean/tree/4769ea20375717d7299bc4bfac12e0b9d0b8515a/extensions/logarithmic-savings-20261222), v1.1.0-pre.1, 22 December 2026, [§§169–177](https://github.com/XYZOTZ/jacobsthal-lean/tree/4769ea20375717d7299bc4bfac12e0b9d0b8515a/extensions/logarithmic-savings-20261222/manuscript).
