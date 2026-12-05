# Finite prime-pair lower bounds for Erdős 287

Let $P_N$ count nonnegative integers $k$ for which $q=6k+1$ and $2q-1=12k+1$ are prime and $N\le2q-1$, $q\le N$. The registered step R1.H2.R2.H2 asks whether $P_N(\log N)^2\ge N/3$ for every sufficiently large integer $N$. The logarithm is natural. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/81f748601260a6b9b71ad1f7aabe89ae5bc82b8d/reductions/Erdos287.erdos_287.variants.prime_conjecture.R1.H2.R2.lean#L199)

| Inequality | All verified integers $N$ | Immediately preceding integer |
| --- | --- | --- |
| $P_N(\log N)^2\ge N/3$ | $199\le N\le 2^{36}$ | $P_{198}=2$, which fails |
| $P_N(\log N)^2\ge N/6$ | $79\le N\le 2^{36}$ | $P_{78}=0$, which fails |

At $N=198$ the two values of $q$ are $139$ and $157$. Since $198<2^8$ and $\log 2<7/10$, we have $2(\log198)^2<2(28/5)^2<66$. The one-sixth bound, if established eventually, would already imply the minor-arc bound R1.H2 by the major-arc asymptotic. Both eventual prime-pair lower bounds remain open. [Major-arc argument](./major-arcs.md)

## Lean verification through 65,536

Lean 4.33.1 with the project's pinned Mathlib separately verified both inequalities for every integer from its stated lower endpoint through 65,536, together with the failures at 198 and 78. The proof checks 838 distinct prime-pair witnesses and uses them across 27 blocks for the one-third inequality and 16 for the one-sixth inequality. For an integer $363<n<364^2$, the kernel checks primality by computing $\gcd(n,363!)$. Any composite in this range has a divisor between $2$ and $363$. Small values use trial division. The witness check itself requires no axioms. The four final theorems use only the project's three permitted axioms. [Lean proof](./Erdos287-quantitative.lean)

## Certifying every integer in the interval

Write $A(x)$ for the number of qualifying prime pairs with $q\le x$, omitting the lower condition $N\le 2q-1$. Then $P_N=A(N)-A(\lfloor N/2\rfloor)$. For every $a\le N\le b$ the same witnesses give

$$
P_N\ge A(a)-A(\lfloor b/2\rfloor).
$$

For a fixed $h\in\{3,6\}$ it therefore suffices to find a rational $0\le u\le\log a$ and verify the integer inequality $h\,[A(a)-A(\lfloor b/2\rfloor)]u^2\ge b$ after clearing denominators. Each program divides the range into consecutive disjoint blocks covering every integer.

The Python program writes $e=\lfloor\log_2 a\rfloor$ and $w=2^e$. It rounds each term in
$56e/81+2(a-w)/(a+w)$ down to a multiple of $1/1000$. This gives a lower bound for $\log a$ because $\log2=2\operatorname{atanh}(1/3)\ge 56/81$, and $\log(a/w)=2\operatorname{atanh}((a-w)/(a+w))\ge2(a-w)/(a+w)$. It tests single integers below $512$ and then takes $b=\min(2^{36},a+\lfloor a/100\rfloor)$. It verified 2,185 blocks for $h=3$ and 2,305 for $h=6$. [Python verifier](./count-verify.py)

The C++ program uses $u=2e/3+1-w/a$, which follows from $\log2\ge2/3$ and $\log t\ge1-1/t$ for $t>0$. It independently partitions the two ranges, using $b=\min(2^{36},a+\lfloor a/128\rfloor)$ after the single-integer blocks. It verified 5,526 blocks in total. The cleared inequality fits in unsigned 128-bit arithmetic. Indeed $a,b\le2^{36}$, $A(a)\le a/6$, and the numerator $2ea+3(a-w)$ is at most $75a$, so both sides are less than $2^{122}$. [C++ verifier](./count-crosscheck.cpp)

## Enumerating the pairs

Both programs sieve the integer parameter $k$ in segments through $\lfloor(2^{36}-1)/6\rfloor$, excluding $k=0$. For each prime $p\ge5$ through $\sqrt{2\cdot2^{36}-1}$ and $c\in\{6,12\}$, they erase precisely the indices for which $ck+1$ is a multiple of $p$ of size at least $p^2$. Both forms are coprime to six. Every composite value has a prime divisor at most its square root, and a prime value survives every test. Thus the number of surviving indices through $\lfloor(x-1)/6\rfloor$ is exactly $A(x)$.

The Python sieve marks the residue $k\equiv-c^{-1}\pmod p$. The C++ sieve instead enumerates multiples $pm=ck+1$ with $m\ge p$ and $m\equiv p\pmod c$, using $p^2\equiv1\pmod c$. Both returned $P_{2^{36}}=72{,}664{,}442$.
