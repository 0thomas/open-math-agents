# The short-divisor sum in two Erdős 287 reductions

Let $m=2q-1$, $L=\log N$ and $Y=\lfloor L^2\rfloor$. Define

$$
S(N)=\sum_{N/2<q\le N\atop q\ {\rm prime}}(\log q)\,\mu^2(m)
       \sum_{d\mid m,\ d\le Y}-\mu(d)\log d .
$$

For every fixed $K>0$ the unconditional estimate is
$$
S(N)=C_2N+O_K\!\left(\frac{N}{(\log\log N)^K}\right),\qquad
C_2=\prod_{p>2\ {\rm prime}}\left(1-\frac1{(p-1)^2}\right).
$$

It proves the eventual lower bound $3N/5$ in R1.H2.R1.H2, including its endpoint reformulation R1.H2.R1.H2.R1.H2, and the eventual upper bound $2N/3$ in R1.H2.R1.H3.R1.H1. Lisenko's December 2 submission already identifies the limiting constant, the square-divisor cutoff and the convolution argument for the upper bound. The proof here gives a remainder estimate, a lower margin for the other branch, and the comparison with the minor arcs. [Prior reduction and argument](https://github.com/lefttosolve2/open-math-agents/pull/184725) · [Registered lower bound](https://github.com/lefttosolve2/open-math-agents/blob/81f748601260a6b9b71ad1f7aabe89ae5bc82b8d/reductions/Erdos287.erdos_287.variants.prime_conjecture.R1.H2.R1.H2.R1.lean#L35) · [Registered upper bound](https://github.com/lefttosolve2/open-math-agents/blob/81f748601260a6b9b71ad1f7aabe89ae5bc82b8d/reductions/Erdos287.erdos_287.variants.prime_conjecture.R1.H2.R1.H3.R1.lean)

The standalone Lean proof derives $S(N)/N\to C_2$ unconditionally. It includes the project's endpoint Bombieri–Vinogradov proof, the squarefree distribution estimate, both Möbius harmonic limits, and the Euler product. The registered three-fifths and two-thirds inequalities follow from explicit rational bounds on $C_2$. The arbitrary-power remainder uses the stronger classical Mertens estimate on paper. [Complete Lean proof](./Erdos287-short-divisor-limit.lean) · [Arithmetic argument](./Erdos287-short-divisor-arithmetic.lean) · [Bounds on the constant](./Erdos287-singular-series.lean)

The square-divisor Lean proof gives the exact finite expansion of $B_d$ into prime progressions and identifies their reduced residue class, including modulus one. If each of the first $R$ weighted progressions has error at most $\varepsilon$, the error of $B_d$ is at most
$$
R\varepsilon+(\log N)\bigl(2N/R+\lfloor\sqrt{2N}\rfloor\bigr)
 +\tfrac12 N R^{-1/4}\sum_{n\ge1}n^{-5/4}.
$$
This holds for every $1\le R\le\lfloor\sqrt{2N}\rfloor$ and every positive odd $d$. Lean also verifies absolute convergence of the density series and the complete relative Euler product. The displayed tail suffices for arbitrary powers of $1/\log N$ by increasing the cutoff exponent. [Square-divisor Lean proof](./Erdos287-squarefree-density.lean)

## Distribution for each short divisor

For $1\le d\le Y$, let $B_d$ be the sum of $\log q$ over the primes in the outer interval satisfying $d\mid m$ and $m$ squarefree. Both $B_d$ and its main coefficient vanish for even $d$. For odd $d$ put
$$
a(d)=\sum_{r\ {\rm odd}}\frac{\mu(r)}{\varphi(\operatorname{lcm}(d,r^2))}.
$$
For each $A>0$, uniformly in those $d$,
$$
B_d=\tfrac12N a(d)+O_A(N/L^A).
$$

Indeed $\mu^2(m)=\sum_{r^2\mid m}\mu(r)$. Choose $R=L^{2A+10}$. For odd $r\le R$ the two divisibility conditions specify the single reduced class $2^{-1}$ modulo $\operatorname{lcm}(d,r^2)\le YR^2$. The Siegel–Walfisz theorem for $\theta(x;h,b)$ at $x=N$ and $x=N/2$ gives $N/(2\varphi(h))$ with an error $O_A(N/L^{3A+15})$ per term. The modulus is at most a fixed power of $\log x$ at both endpoints. Summing the errors through $R$ costs $O_A(N/L^{A+5})$. The residue class for modulus one includes every prime. [Siegel–Walfisz theorem](https://kskedlaya.org/ant/chapter-11.html)

For $R<r\le\sqrt{2N}$ one can count all integers in the progression modulo $r^2$. Their total weighted contribution in absolute value is at most $O(L(N/R+\sqrt N))$, uniformly in $d$. To extend the main coefficient to all $r$, use $\varphi(\operatorname{lcm}(d,r^2))\ge\varphi(r^2)=r\varphi(r)$ and $\varphi(r)\ge\sqrt{r/2}$. The latter follows prime power by prime power from $\varphi(p^j)^2/p^j=p^{j-2}(p-1)^2$, whose only factor below one is $1/2$ at $p^j=2$. The coefficient tail is $O(R^{-1/2})$. This proves the claimed uniform estimate. Swapping the finite $q,d$ sums now gives, for any fixed $A>0$,
$$
S(N)=\tfrac12N\sum_{d\le Y}-\mu(d)a(d)\log d+O_A(N/L^A),
$$
by starting with the uniform estimate of order $A+4$ and using $\sum_{d\le Y}|\mu(d)\log d|\le Y\log Y$.

## The arithmetic main term

Write $b_p=1-1/[p(p-1)]$ and $A_0=\prod_{p>2}b_p>0$. For odd squarefree $d$ absolute convergence of the $r$ sum gives
$$
a(d)=\frac1{\varphi(d)}\prod_{p\mid d}(1-1/p)\prod_{p\nmid 2d} b_p
=\frac{A_0}{d}\prod_{p\mid d} b_p^{-1}.
$$
If $p\mid d$, the extra power of $p$ in $r^2$ increases the totient by a factor $p$. At every other odd prime the local denominator is $p(p-1)$. Terms with nonsquarefree $d$ vanish after multiplication by $\mu(d)$.

Let $v(n)=\mu(n)/n$ and $f(d)=\mu(d)a(d)/A_0$, with $a(d)=0$ for even $d$. In Dirichlet convolution $f=v*g$, where $g$ is multiplicative, $g(1)=1$, and for $j\ge1$
$$
g(2^j)=2^{-j},\qquad g(p^j)=(1-b_p^{-1})p^{-j}\quad(p>2).
$$
Multiplying the two local power series verifies the identity at every prime power. Since $|1-b_p^{-1}|=O(p^{-2})$, the absolute Euler product for $\sum_n |g(n)|n^{1/2}$ converges.

There is also an elementary bound with a smaller moment, sufficient for convergence. Write $n=s^2t$ with $t$ squarefree. For $p>2$ the factor $|1-b_p^{-1}|=1/(p(p-1)-1)$ is at most $1/p$, and its value at $2$ in $n g(n)$ is $1$. Thus $|n g(n)|\le2/t$ and
$$
|g(n)|n^{1/4}\le2s^{-3/2}t^{-7/4}.
$$
Summing independently over $s,t$ proves the finite $1/4$ moment used in the arithmetic Lean file.

Define $V_0(x)=\sum_{n\le x}\mu(n)/n$ and $V_1(x)=-\sum_{n\le x}\mu(n)\log n/n$. For every $K>0$, classical bounds for the summatory Möbius function and partial summation give
$$
V_0(x)=O_K((\log x)^{-K}),\qquad V_1(x)=1+O_K((\log x)^{-K})\quad(x\ge2).
$$
In detail, $\sum_{n\le x}\mu(n)=O_J(x/(\log x)^J)$ for every $J$. Integrating by parts with $1/x$ and $(\log x)/x$, taking $J>K+3$, gives convergence and these bounds for both tails. Their limiting values follow from $1/\zeta(1+s)=s+O(s^2)$ and its derivative as $s\downarrow0$, by Abel's theorem for convergent Dirichlet series. [Lee and Leong, unconditional bounds for the Mertens function](https://arxiv.org/abs/2208.06141)

Expanding the convolution yields
$$
-\sum_{d\le Y}f(d)\log d=
\sum_{b\le Y}g(b)\bigl[V_1(Y/b)-(\log b)V_0(Y/b)\bigr].
$$
For $b\le\sqrt Y$ the error after replacing the bracket by $1$ is $O_K((1+\log b)/(\log Y)^K)$. For $b>\sqrt Y$ both $V_i$ are bounded, including at $1$, and $\sum_{b>\sqrt Y}|g(b)|(1+\log b)\ll Y^{-1/8}\sum_b|g(b)|b^{1/2}$. Thus the right side is $\sum_b g(b)+O_K((\log Y)^{-K})$. Finally
$$
\frac{A_0}2\sum_b g(b)
=\prod_{p>2}b_p\frac{1-b_p^{-1}/p}{1-1/p}
=\prod_{p>2}\left(1-\frac1{(p-1)^2}\right).
$$
The factor at $2$ in $\sum g$ is $2$. Since $\log Y\sim2\log\log N$, this proves the displayed asymptotic.

### A qualitative proof from the same distribution theorem

The limit used for the two registered bounds can also be proved from the endpoint Bombieri–Vinogradov theorem already formalized in the project. Its modulus-one term gives, for large $x$,
$$
\left|\sum_{k\le x}(\Lambda(k)-1)\right|\ll \frac{x}{\log^4 x}.
$$
It also gives the prime number theorem and hence $V_0(x)\to0$. The Lean derivation of this last implication adapts the qualitative Möbius prime number theorem from the PrimeNumberTheoremAnd project. [Source of the Möbius prime number theorem formalization](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/Consequences.lean#L2402)

Here is a direct proof of $V_1(x)\to1$. Write $a(k)=\Lambda(k)-1$ and $H(m)=\sum_{k\le m}a(k)/k$. Abel summation gives
$$
H(m)=\frac{A(m)}{m+1}+\sum_{k\le m}\frac{A(k)}{k(k+1)},\qquad A(m)=\sum_{k\le m}a(k).
$$
The series on the right converges to a constant $C$. Its tail, together with the first term, satisfies $|H(m)-C|\ll(1+j)^{-2}$ whenever $m\ge 2^j$. Indeed, each dyadic block of the absolute series is $O((1+j)^{-4})$.

Dirichlet convolution gives $-\mu(n)\log n=(\mu*\Lambda)(n)$ and $(\mu*\mathbf 1)(n)=\mathbf1_{n=1}$. Dividing by $n$ and summing yields the exact identity
$$
V_1(N)-1=\sum_{d\le N}\frac{\mu(d)}d H(\lfloor N/d\rfloor).
$$
The constant part of $H$ contributes $C V_0(N)\to0$. To control the remainder, group $d$ by $2^j\le\lfloor N/d\rfloor<2^{j+1}$. The harmonic mass of each group is at most $2$, so its contribution is bounded by a summable multiple of $(j+1)^{-2}$. For fixed $j$, the group contains finitely many possible quotients $k$. Each quotient contributes $(H(k)-C)(V_0(\lfloor N/k\rfloor)-V_0(\lfloor N/(k+1)\rfloor))\to0$. Dominated convergence for series proves $V_1(N)\to1$ and completes the qualitative argument.

## Bounds for the registered constants

The first three odd primes contribute $175/256$. Every remaining prime has $p-1\ge10$. Inserting all the integer indices $m\ge10$ decreases the tail product, giving
$$
C_2\ge\frac{175}{256}\lim_{M\to\infty}\prod_{m=10}^M(1-m^{-2})
=\frac{175}{256}\lim_{M\to\infty}\frac{9(M+1)}{10M}
=\frac{315}{512}>\frac35.
$$
The factors through $23$ give $C_2\le402243205/603979776<2/3-1/2000$. The endpoint $q>N/2$ is exactly $q\ge\lfloor(N+2)/2\rfloor$ for integer $q$. [Lean proof of the singular-series bounds](./Erdos287-singular-series.lean)

Let $D(N)$ denote the same divisor sum restricted to $d>Y$, $I_N$ the major-arc integral, and $W_N$ the full weighted prime-pair count. Möbius inversion gives $D(N)+S(N)=W_N$ exactly. Orthogonality gives $\int_{\rm minor}F_N=W_N-I_N$. Since $I_N/N\to C_2$, it follows unconditionally that
$$
\frac1N\left(\int_{\rm minor}F_N-D(N)\right)\longrightarrow0.
$$
The hard large-divisor sum and the minor-arc integral therefore have the same normalized lower and upper limits. [Exact divisor identity](https://github.com/lefttosolve2/open-math-agents/blob/81f748601260a6b9b71ad1f7aabe89ae5bc82b8d/reductions/Erdos287.erdos_287.variants.prime_conjecture.R1.H2.R1.H3.R1.lean#L31) · [Major-arc limit](./major-arcs.md)
