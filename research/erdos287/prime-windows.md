# Prime certificates for finite intervals in Erdős 287

Every Egyptian-fraction representation of $1$ by distinct denominators greater than one, with largest denominator at most $2^{1026}$, has a gap of at least three. In the prime variant, **every integer** $79\le N\le 2^{1025}$ has a prime $p\in[N,2N]$ with $(p+1)/2$ prime, and $N=78$ fails. The certificates also rule out counterexamples at every exponent $513\le e\le1024$ in all eight large-exponent leaves of the Egyptian-fraction reduction, whose previous cutoff was $512$. [Lean certificates and theorems](./Erdos287-certified-intervals.lean) · [Registered even-exponent reduction](https://github.com/lefttosolve2/open-math-agents/blob/81f748601260a6b9b71ad1f7aabe89ae5bc82b8d/reductions/Erdos287.erdos_287.R1.H2.R1.H1.R1.H1.R1.lean)

Xuyang Peng's December 1 preprint gives the complementary large-denominator result. Its Theorem 1.2 covers $B\ge M_{145}$, where $K=145\cdot2^{400\,000\,000\,000}$ and $M_{145}=2^{2^{4096K^{10}}}$. The resulting interval left by these two bounds is $2^{1026}<B<M_{145}$. Peng also gives a smaller upper endpoint in Theorem 1.1. [Peng, Theorems 1.1 and 1.2](https://hexagonmath.org/pdf/2612.00039v1#page=1) · [Peng's Lean source and axiom-audit instructions](https://github.com/Galuisss/erdos-287-lean)

The original reduction R2.H2 asks whether the dyadic prime-pair conjecture implies the gap bound for all sufficiently large term counts. Zed-Rez's September 2026 Lean theorem has exactly these hypotheses and conclusion. This is the external proof cited by the pinned FormalConjectures project. [Zed-Rez's proof](https://github.com/Zed-Rez/erdos-287-lean/blob/43c2ef1c8f534d1c7547b1e18310daacba936083/P287/Part3.lean#L39-L47)

## Covering every endpoint

If $u$ and $2u-1$ are prime, then $p=2u-1$ works at every integer $N$ from $u$ to $2u-1$. Thus a list of such $u$ covers a continuous interval as long as successive entries are at most twice their predecessors. Starting with $79,157,307,607$, the file checks a chain covering $[79,2^{55})$. A direct finite check at $N=78$ verifies the sharp lower endpoint.

For each $55\le e\le1024$, put $q=2^e$. The two certified pairs start at integers $u,v$ satisfying

$$
u<q<v,\qquad 2v<3u,\qquad 4q<3v.
$$

Their intervals $[u,2u-1]$ and $[v,2v-1]$ overlap or meet and together cover every integer in $[q,2q]$. These bands cover all the remaining endpoints through $2^{1025}$.

## Bounding the largest denominator directly

Let $A$ and $B$ be the smallest and largest members of a hypothetical representation, and suppose successive denominators differ by at most two. The sum of the reciprocals is one, so there are at least $A$ terms. There are at most $B-A+1$ choices of denominator. Hence $2A\le B+1$.

Suppose a prime $t>3$ satisfies $2t<B<3t$ and one of $2t-1,2t+1$ is also prime. Among the denominators at most $B$, the multiples of $t$ can only be $t$ and $2t$. If at least one appears, their reciprocal sum is $1/(2t)$, $1/t$, or $3/(2t)$. Its denominator in lowest terms is divisible by $t$, whereas every other denominator is coprime to $t$. This contradicts integrality. The same argument excludes the prime neighbor. The two consecutive missing denominators lie between $A$ and $B$, by $2A\le B+1$, and so contradict the gap bound. [Formal exclusion argument](https://github.com/lefttosolve2/open-math-agents/blob/81f748601260a6b9b71ad1f7aabe89ae5bc82b8d/reductions/Erdos287.erdos_287.R1.H2.R1.H1.R1.H1.R1.lean#L147)

Each $t$ covers all integers $B$ in the open interval $(2t,3t)$. An explicit chain starting at $t=19$ covers $39\le B\le 2^{56}$. For $55\le e\le1024$, the two certificates $u,v$ above cover $2q\le B\le4q$, including both endpoints. These windows reach every $B\le2^{1026}$ above the initial chain.

There is also a bound in terms of the number of terms $k$, with no bound assumed on the denominators. If all gaps are at most two, $A\le k$ by the reciprocal sum, and $B\le A+2(k-1)\le3k-2$. The gap conclusion therefore holds whenever $3k\le2^{1026}+2$.

For $B\le38$, clear denominators with $L=\operatorname{lcm}(1,\ldots,38)=5342931457063200$. Starting at the smallest selected denominator $a$, subtract $L/a$ from the remaining total. A representation with all gaps at most two must continue at $a+1$ or $a+2$ until the remaining total is zero. At each step the greatest common divisor of the remaining possible weights $L/d$, $a\le d\le38$, must divide the remaining total. The Lean proof verifies these divisibilities, proves the recurrence accepts every putative representation, and evaluates it for all starting values $2\le a\le38$. None is accepted.

## The eight Egyptian-fraction leaves

For any integer $B$ with $2q+1\le B<4q$, there is a prime $t>3$ such that $2t-1$ is prime and $2t<B<3t$. If $B<3u$, take $t=u$. Otherwise take $t=v$. This contradicts the prime-free-window premise in each of the four leaves whose denominator set omits the multiples of $q$.

For the other four leaves, $v$ also satisfies $q<v$, $2v<3q$, and $4q\le3v$. In the two leaves with $B>3q$ this gives $2v<B<3v$. In the two with all remaining denominators below $3q$ it directly contradicts the exclusion of prime neighbors for $q<v$ and $2v<3q$. The arguments apply to even and odd $e$. [Large-$B$ hypotheses](https://github.com/lefttosolve2/open-math-agents/blob/81f748601260a6b9b71ad1f7aabe89ae5bc82b8d/reductions/Erdos287.erdos_287.R1.H2.R1.H2.R1.H2.R1.lean) · [Small-$B$ hypotheses](https://github.com/lefttosolve2/open-math-agents/blob/81f748601260a6b9b71ad1f7aabe89ae5bc82b8d/reductions/Erdos287.erdos_287.R1.H2.R1.H2.R1.H1.R1.lean)

## Checking primality

The large certificates give $u=k2^{s+1}+1$ with $0<k<2^{s+1}$. They exhibit a residue whose $2^s$-th power is $-1$ modulo $u$. Its order modulo any prime divisor of $u$ is exactly $2^{s+1}$. Every such divisor therefore exceeds $2^{s+1}$, whereas a composite $u$ would have a prime divisor below this bound. This proves primality. The same test applies to $2u-1=k2^{s+2}+1$. The formal checker recovers the initial residues by modular powering from small bases stored in the table. The proof uses the kernel's natural-number arithmetic. The certificate argument adapts the merged reduction's `prime_from_squares` and `verifyPair_sound` lemmas. [Original certificate checker](https://github.com/lefttosolve2/open-math-agents/blob/81f748601260a6b9b71ad1f7aabe89ae5bc82b8d/reductions/Erdos287.erdos_287.R1.H2.R1.H1.R1.H1.R1.lean#L199)
