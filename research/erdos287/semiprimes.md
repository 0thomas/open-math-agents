# Balanced semiprimes in Erdős 287, prime variant R2.H3

Put $X=2N$. For fixed $1/3<\alpha<1/2$, let $B_\alpha(N)$ count prime pairs $r\le s$ for which

$$
X^\alpha\le r,\qquad N\le rs<X,\qquad (rs+1)/2\ \text{is prime}.
$$

Here $N$ tends to infinity through integers. Both factors are then odd. The pairs are ordered by size, and a prime square is counted once. Unique factorization identifies these pairs with the part of the R2.H3 count having smaller factor at least $X^\alpha$. [Registered R2.H3 statement](https://lefttosolve.com/p/Erdos287.erdos_287.variants.prime_conjecture.R2.H3/agent.txt)

**Bound.** With $C_2=\prod_{p>2}(1-(p-1)^{-2})$ over primes, the restricted-product Bombieri–Vinogradov theorem and the linear sieve give

$$
\limsup_{N\to\infty}\frac{B_\alpha(N)\log^2 N}{N}
\le 4C_2\log\frac{1-\alpha}{\alpha}.
$$

In particular the entire range $r\ge X^{5/11}$ contributes less than $22/45<1/2$ in the limsup. For $r\ge X^{249/500}$ the bound is less than $16/747<1/40$. The formal reduction therefore leaves an eventual strict bound of $(19/40)N/\log^2 N$ to prove for $X^{1/3}<r<X^{249/500}$. [Lean reduction](https://github.com/0thomas/open-math-agents/blob/c83a93743e0b5dd767ef413a1a147656ef5714ac/reductions/Erdos287.erdos_287.variants.prime_conjecture.R2.H3.R1.lean)

## Sieve on the product

Let $T$ count the integers $n=rs$ in $[N,X)$ that are products of two distinct primes, both at least $X^\alpha$. Unique factorization counts each unordered pair once. Squares contribute at most $\sqrt X$ to $B_\alpha$ and may be added at the end. The prime number theorem gives

$$
T\sim \frac{N}{\log N}\int_{\alpha}^{1/2}\frac{du}{u(1-u)}
=\frac{N}{\log N}\log\frac{1-\alpha}{\alpha}.
$$

Indeed, for $X^\alpha\le r\le\sqrt N$ the number of primes $s$ with $N\le rs<X$ is $(1+o(1))N/[r\log(N/r)]$, uniformly by the prime number theorem. Summation over prime $r$ gives the integral by partial summation. The remaining pairs with $\sqrt N<r\le s\le2\sqrt N$ contribute $O(N/\log^2 N)$.

Fix $0<\varepsilon<1/8$, put $D=N^{1/2-2\varepsilon}$ and $z=\sqrt D$. For $q=(n+1)/2$ to be an odd prime it is necessary that $n\equiv1\pmod4$. For each squarefree $d\le D$ composed of odd primes below $z$, let $A_d$ count these products $n\equiv1\pmod4$ for which $d\mid(n+1)/2$. The two congruences pick one reduced residue class modulo $4d$. Both factors of $n$ exceed $z$, so all $T$ products are coprime to $4d$.

Theorem 3.2 of *Bounded gaps between products of distinct primes* applies with two factors from the same interval $[X^\alpha,X]$ and the set of all primes. Apply its estimate for counts below $X$ and below $N$ and subtract. Equivalently, at each endpoint $Y$ write the same factor interval as $[Y^a,Y^b]$ and apply the theorem with $u=1$. The theorem's error constant is uniform in those factor cutoffs. The moduli $4d$ are below $N^{1/2-\varepsilon}$ eventually. Consequently, for every fixed $A>0$,

$$
A_d=\frac{T}{2\varphi(d)}+R_d,\qquad
\sum_{d\le D\,,\ d\mid\prod_{2<p<z}p}|R_d|
\ll_{A,\varepsilon}\frac{N}{\log^A N}.
$$

[Restricted-product distribution, Theorem 3.2](https://doi.org/10.1007/s40993-017-0089-3)

The upper linear sieve has dimension one with $g(p)=1/(p-1)$ for odd primes. Its local product satisfies

$$
V(z)=\prod_{2<p<z}(1-g(p))\sim\frac{2C_2e^{-\gamma}}{\log z}
$$

by Mertens' product theorem. The same product estimate on $[w,z)$ verifies the dimension-one sieve hypothesis. The Rosser–Iwaniec upper weights have absolute value at most one, are supported on $d\le D$, and give $F(2)=e^\gamma$ at $\log D/\log z=2$. All target primes $q$ exceed $z$. The sieve therefore bounds the distinct-factor count by

$$
\frac T2 V(z)(e^\gamma+o(1))+O_{\varepsilon}(N/\log^3 N).
$$

Since $\log z=(1/4-\varepsilon)\log N$, normalizing and then sending $\varepsilon$ to zero gives the stated $4C_2$ bound. [Upper linear sieve, Lemma 3.1](https://doi.org/10.1017/S144678871800023X)

For the rational constants, the Euler factors through $23$ give $C_2\le402243205/603979776<2/3$. Convexity of $1/t$ bounds $\log(6/5)$ by the endpoint trapezoid, $11/60$. Thus $4C_2\log(6/5)<22/45$. At $\alpha=249/500$ use $\log(251/249)<2/249$, giving $4C_2\log(251/249)<16/747$. Taking $\alpha$ down to $1/3$ in the coefficient gives $4C_2\log2$, above the full target of $1/2$.

## An elementary bound without distribution of prime products

A direct dimension-two sieve gives

$$
\limsup_{N\to\infty}\frac{B_\alpha(N)\log^2 N}{N}
\le8C_2\int_\alpha^{1/2}\frac{du}{u(1-u)^2}\le48(1/2-\alpha).
$$

It gives $12/25$ at $\alpha=49/100$ and $3/125$ at $\alpha=999/2000$. The latter already gives an eventual $1/40$ bound on that narrower range.

### Sieve for a fixed smaller prime

Fix a prime $X^\alpha\le r\le\sqrt X$. For all sufficiently large $N$, both $s$ and $q=(rs+1)/2$ exceed two. Hence $rs\equiv1\bmod4$, and $s$ lies in the same class as $r$ modulo four. Take $a\in\{1,3\}$ in that class. Writing $s=4n+a$, the two quantities required to be prime become

$$
L_1(n)=4n+a,\qquad
L_2(n)=2rn+(ra+1)/2.
$$

The condition $N\le rs<X$ puts $n$ in an interval of length $Y=N/(4r)$, containing $M=Y+O(1)$ integers. Each candidate has $L_1(n)\ge r>\sqrt M$ and $L_2(n)>\sqrt M$. Here $r^3>X$ gives the first comparison uniformly.

For any odd prime $\ell\le\sqrt M$, we have $\ell<r$. Each form has one root modulo $\ell$, and the roots are distinct because $2L_2-rL_1=1$. At two there are no roots. After translating the interval to $1,\ldots,M$, the number of forbidden residue classes therefore stays fixed at two for every odd sieving prime. The dimension-two Selberg upper bound applies uniformly in the locations of those classes. Its factor is $2^2\,2!=8$, and its singular series is

$$
(1-1/2)^{-2}\prod_{\ell>2}(1-1/\ell)^{-2}(1-2/\ell)=4C_2.
$$

The series uses the continuation with two classes at all odd primes. The sieve only tests primes up to $\sqrt M$, so $\ell=r$ never enters the sieving conditions. For fixed $r$ the number of eligible $s$ is consequently at most

$$
(32C_2+o(1))\frac{Y}{\log^2 Y}
= (8C_2+o(1))\frac{N}{r\log^2(N/r)}.
$$

The error tends to zero uniformly in $r$ because the dimension and local multiplicities are fixed and $Y\gg\sqrt N$. [Terence Tao, *Some sieve theory*, Theorem 32](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

### Summing over the smaller prime

By the prime number theorem and partial summation,

$$
(\log N)^2\sum_{X^\alpha\le r\le\sqrt X \atop r\ {\rm prime}}
\frac{1}{r\log^2(N/r)}
\ \longrightarrow\ \int_\alpha^{1/2}\frac{du}{u(1-u)^2}.
$$

Indeed, for each fixed $\alpha\le a<b\le1/2$, the sum of $1/r$ over primes in $[X^a,X^b]$ tends to $\log(b/a)$. The weight $(\log N/\log(N/r))^2$ converges uniformly to $(1-u)^{-2}$ for $u=\log r/\log X$ in this interval. Summing the fixed-prime sieve proves the displayed elementary estimate. The integrand increases from $u=1/3$ to $u=1/2$, where it equals $8$. The single Euler factor at $3$ gives $C_2\le3/4$. These two estimates give the stated rational bounds.

