# What the divisor counts can tell us about the prime companion

The prime variant of Erdős 287 asks for a prime $p\in[N,2N]$ with $m=(p+1)/2$ prime, for every sufficiently large integer $N$. The verified three-factor theorem gives at least $N/(10\log^2 N)$ primes $p\in(N,2N]$ with $m$ squarefree and with one, two or three prime factors, all exceeding $N^{1/5}$. The following comparison explains why improving the range of the divisor estimates used in that theorem still leaves the prime count undetermined. The argument in this note is a written proof. [Problem statement](https://lefttosolve.com/p/Erdos287.erdos_287.variants.prime_conjecture/agent.txt) · [Lean proof of the three-factor theorem](https://github.com/0thomas/open-math-agents/blob/2da493304ca1cc0cc21c3d7e01d5f7a4e3a451b8/research/Erdos287/Erdos287ThreeFactors.lean#L719)

## An exact finite range

For every integer $79\le N\le 10^{100}$ the required pair exists. At $N=78$ it fails. A chain of 335 pairs proves this finite statement. Each pair $(q,p)$ with $p=2q-1$ certifies every $q\le N\le p$. The first pair is $(79,157)$ and each subsequent $q$ is at most one more than the preceding $p$. This covers all integer starting points, including the ones between powers of two. [Lean certificate](Erdos287Windows.lean)

The first part of the chain uses trial division through the square root for 11 pairs. The other 324 pairs use a modular certificate for each prime. If $n$ is odd, $n\mid a^{2^s}+1$, and $1<n<(2^{s+1}+1)^2$, every prime divisor $r$ of $n$ satisfies $2^{s+1}\mid r-1$. Indeed the order of $a$ modulo $r$ is exactly $2^{s+1}$. A composite $n$ would then have its least prime factor above its square root. Lean checks the repeated squarings, both primality claims, every overlap, and the endpoints. The certificate gives no uniform bound on the gap to the next pair above the verified range. [Modular criterion used in the verification](https://github.com/lefttosolve2/open-math-agents/blob/938693b5e3ab59ce7829d4934289885ccf3d4660/proofs/ProthPrime.proth_primality_criterion.lean#L6-L34)

## Two sets with the same divisor estimates

Put $h_N=\lfloor(N+1)/2\rfloor$, $I_N=(h_N,N]\cap\mathbb N$, $X_N=\pi(2N)-\pi(N)$ and $Y_N=N/(\log N)^2$. The odd members $m$ of $I_N$ correspond exactly to integers $p=2m-1$ in $(N,2N]$ with $p\equiv1\pmod4$. For an odd $d$, the additional condition $d\mid m$ is equivalent, on this set, to $p\equiv 2d-1\pmod{4d}$. The companion sieve uses the main term $X_N/\varphi(4d)=X_N/(2\varphi(d))$ for each such class. [Formal residue identity](https://github.com/0thomas/open-math-agents/blob/2da493304ca1cc0cc21c3d7e01d5f7a4e3a451b8/research/Erdos287/Erdos287FifthWeights.lean#L6673)

**Comparison theorem.** There are two fixed sets $B_+$ and $B_-$ of odd positive integers with the following properties. For either sign, for every fixed $0<\theta<1$ and every $A>0$,

$$
\sum_{\substack{d\le N^\theta\\d\ \mathrm{odd}}}
\left|\#\{m\in B_\pm\cap I_N:d\mid m\}-\frac{X_N}{2\varphi(d)}\right|
\ll_{\theta,A}\frac{N}{(\log N)^A}.
\tag{1}
$$

The set $B_+$ has no prime members. Nevertheless, for every sufficiently large $N$, more than $Y_N$ of its members in $I_N$ are products of **two distinct primes both exceeding $N^{1/5}$**. The prime members of $B_-\cap I_N$ have count asymptotic to $2C_2Y_N$, where $C_2=\prod_{r>2,\ r\text{ prime}}(1-1/(r-1)^2)$. These are comparison sets. Their corresponding integers $2m-1$ need not be prime. Equation (1) concerns precisely the individual classes used for divisibility of the companions. The construction is an adaptation of the classical parity example for sieves. Lean verifies the local normalization, the unsigned and signed divisor identities, and the parity weights on primes and semiprimes. The estimates, the construction of the two infinite sets, and their counts are established in the written argument below. [Verified finite identities](Erdos287ParityModel.lean) · [Tao, *Notes on the Bombieri asymptotic sieve*](https://terrytao.wordpress.com/2016/07/17/notes-on-the-bombieri-asymptotic-sieve/)

## Calibrating the local densities

Write $\lambda(m)=(-1)^{\Omega(m)}$, with prime factors counted with multiplicity. Products indexed by $r$ below run over prime divisors. For positive integers put

$$
w(m)=\prod_{\substack{r\mid m\\r>2\ \mathrm{prime}}}\frac{r-1}{r-2},\qquad
h(e)=\begin{cases}\displaystyle\prod_{r\mid e}\frac1{r-2},&e\text{ odd and squarefree},\\0,&\text{otherwise}.\end{cases}
$$

In particular $h(1)=1$ and $w(m)=\sum_{e\mid m}h(e)$. The number $M=\sum_{e\ge1}h(e)/\sqrt e$ is finite, by the Euler product and convergence of $\sum_{r>2}1/((r-2)\sqrt r)$. For any odd $d$, factor the primes dividing $d$ out of $w(dk)$ to obtain

$$
w(dk)=w(d)\sum_{\substack{e\mid k\\(e,d)=1}}h(e).
\tag{2}
$$

Let $U_d(x)$ and $V_d(x)$ be the sums of $w(m)$ and $w(m)\lambda(m)$, respectively, over odd multiples of $d$ up to $x$. Write $y=x/d\ge1$. In (2), after fixing $e$, the remaining odd integers up to $y/e$ have count $y/(2e)+O(1)$. The inequalities $\sum_{e\le y}h(e)\le M\sqrt y$ and $\sum_{e>y}h(e)/e\le M/\sqrt y$ give

$$
 U_d(x)=\frac{x}{2C_2\varphi(d)}+O(Mw(d)\sqrt y).
\tag{3}
$$

Indeed, the unrestricted Euler factor $1+1/[r(r-2)]$ is the reciprocal of $1-1/(r-1)^2$. For every $r\mid d$, replacing that Euler factor by $w(r)$ multiplies the product by $r/(r-1)$. Their product is $d/\varphi(d)$, including when $d$ has repeated prime factors.

For the signed sum, the complete multiplicativity of $\lambda$ gives

$$
 V_d(x)=w(d)\lambda(d)\sum_{\substack{e\le y\\(e,d)=1}}
 h(e)\lambda(e)L_{\rm odd}(y/e),\qquad L_{\rm odd}(t)=\sum_{k\le t,\ k\ \mathrm{odd}}\lambda(k).
$$

For every $B>0$, $L_{\rm odd}(t)\ll_B t/\log^B(2t)$ for $t\ge1$. To see this, write $L(t)=\sum_{k\le t}\lambda(k)=\sum_{j\le\sqrt t}M_\mu(t/j^2)$ using $\lambda(n)=\sum_{j^2\mid n}\mu(n/j^2)$. The classical unconditional bound on the summatory Möbius function gives $M_\mu(u)\ll_B u/\log^B(2u)$. Apply it to $j\le t^{1/4}$, and bound the rest by $O(t^{3/4})$. Finally $L_{\rm odd}(t)=L(t)+L(t/2)$. [Lee and Leong, unconditional bounds for the Mertens function](https://arxiv.org/abs/2208.06141)

In the sum for $V_d$, split at $e=\sqrt y$. For smaller $e$ the logarithmic bound applies with $\log(2y/e)\ge\tfrac12\log(2y)$. For larger $e$ the contribution inside the outer factor is at most $y\sum_{e>\sqrt y}h(e)/e\le My^{3/4}$. It follows that $V_d(x)\ll_B w(d)y/\log^B(2y)$, uniformly in $d$. Also

$$
\sum_{d\le D}\frac{w(d)}d\le(1+\log D)\sum_{e\ge1}\frac{h(e)}e.
$$

For $d\le N^\theta$ and $N/2\le x\le N$, $y\ge N^{1-\theta}/2$. Summing the resulting uniform error bounds in (3) and in $V_d$ gives $O_{\theta,A}(N/\log^A N)$ for any $A$, using $B>A+1$. The same estimate holds for the sum of the suprema of the individual errors over this range of $x$.

## Turning the weights into two fixed sets

Independently include each odd $m\ge3$ in the set for sign $\pm$ with probability

$$
 b_\pm(m)=\min\!\left\{1,\frac{2C_2 w(m)(1\pm\lambda(m))}{\log(2m-1)}\right\}.
$$

Truncation affects only finitely many $m$. In fact $w(m)\le C_2^{-1}m/\varphi(m)\ll\log\log(3m)$, by the Euler factors and Mertens' product theorem. Partial summation of (3) and the signed bound against $1/\log(2m-1)$ gives, after summing the errors over $d\le N^\theta$, the same bound as (1) for the expected counts. The main term before replacing it by $X_N/(2\varphi(d))$ is

$$
 \frac{1}{\varphi(d)}\int_{h_N}^{N}\frac{dt}{\log(2t-1)}
 =\frac{1}{2\varphi(d)}\int_N^{2N}\frac{du}{\log u}+O\!\left(\frac1{\varphi(d)\log N}\right).
$$

The classical prime number theorem with a zero-free-region error permits the replacement for every fixed logarithmic power. The sum of $1/\varphi(d)$ over odd $d\le D$ is $O(\log(2D))$, since $d/\varphi(d)\le w(d)$ for odd $d$. [Quantitative prime number theorem](https://terrytao.wordpress.com/2021/02/12/246b-notes-4-the-riemann-zeta-function-and-the-prime-number-theorem/)

For a fixed $N,d$, at most $1+N/d$ independent indicators contribute. Hoeffding's inequality bounds the probability of deviation exceeding $2\sqrt{(1+N/d)\log N}$ by $2N^{-8}$. Summing over $d\le N$, then over $N$, gives a convergent series. By Borel–Cantelli a single realization satisfies these bounds simultaneously for all sufficiently large $N$ and all $d\le N$. Summing up to $D=N^\theta$ costs $O(\sqrt{ND\log N})$, which is smaller than $N/\log^A N$ for any fixed $\theta<1$ and $A$. This proves (1) for fixed sets. The same argument applies to the two additional counts below, with deviation $O(\sqrt{N\log N})=o(Y_N)$.

## Counting primes and squarefree semiprimes in the models

For prime $m\in I_N$ and large $N$, $\lambda(m)=-1$ and $w(m)=1+O(1/N)$. The plus probability is zero. In the minus set, the prime number theorem and $|I_N|\sim N/2$ give expected prime count $(2C_2+o(1))Y_N$. Concentration transfers this to the same fixed set chosen above.

For the plus set, take primes $u,v$ with $N^{1/5}<u\le N^{2/5}$ and $h_N/u<v\le N/u$. Then $v>u$ for large $N$, so each product $uv\in I_N$ occurs once and is squarefree. The prime number theorem gives the number of admissible $v$ as $(1+o(1))(N-h_N)/(u\log(N/u))$, uniformly in $u$, since both endpoints are at least a constant times $N^{3/5}$ and their ratio tends uniformly to 2. Also $\log(N/u)\le(4/5)\log N$, $w(uv)=1+O(N^{-1/5})$, and $b_+(uv)=(4C_2+o(1))/\log N$. Mertens' theorem gives $\sum_{N^{1/5}<u\le N^{2/5},\ u\ \mathrm{prime}}1/u\to\log 2$. Hence the lower limit of this count divided by $Y_N$ is at least

$$
 \frac52 C_2\log 2\ \ge\ \frac52\cdot\frac{49}{75}\cdot\frac23=\frac{49}{45}>1.
$$

Here $\log 2\ge2/3$ follows from the power series for $\log((1+t)/(1-t))$ at $t=1/3$. The bound for $C_2$ also has a Lean proof. Thus this subfamily of semiprimes alone exceeds the entire $Y_N$ lower bound supplied by the earlier rough-number sieve. [Formal lower bound for $C_2$](https://github.com/0thomas/open-math-agents/blob/2da493304ca1cc0cc21c3d7e01d5f7a4e3a451b8/research/Erdos287/Erdos287FifthWeights.lean#L6213) · [Mertens' second theorem](https://doi.org/10.1515/crll.1874.78.46)
