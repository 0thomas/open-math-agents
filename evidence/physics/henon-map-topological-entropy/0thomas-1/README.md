# A two-sided entropy enclosure for the classical Hénon map

For $H(x,y)=(1+y-\tfrac75 x^2,\tfrac3{10}x)$, let $K$ consist of all points with bounded two-sided orbit. The result is

$$
\boxed{0.464936077818\ \le\ h_{\rm top}(H|_K)\ \le\ 0.464936079487}.
$$

The endpoints are exact decimal rationals in nats per iterate. The width is $1.669\times10^{-9}$. In particular the entropy rounds to **0.46493608** at eight decimal places. This is a certified-computation submission for [the stated problem](https://lefttosolve.com/physics/p/henon-map-topological-entropy). The exact entropy remains open.

Two finite graphs give the bounds. The lower graph **L** forces orbit segments that are separated in the plane. The upper graph **U** covers every periodic orbit and bounds how many points can follow any one walk. We never assume that either coding is generating, that the system is uniformly hyperbolic, or that the attractor accounts for all of $K$.

| Graph | Vertices | Edges | Checked spectral bound |
|---|---:|---:|---|
| L | 6,325,282 | 9,949,737 | $\rho\ge15919124271189/10^{13}$ |
| U | 4,791,171 | 7,012,753 | $\rho\le139612498292333/87701117021943$ |

In L a vertex represents a nonempty set of parallelograms. Its transitions come from 11,393,743 verified crossings between 7,999,098 parallelograms. In U the count includes 123,832 critical vertices, with multiplicity handled in U5.

### What changed

The starting point is [detochenko's #314132](https://github.com/lefttosolve2/open-math-agents/pull/314132) at [8f98c92b](https://github.com/detochenko/open-math-agents/commit/8f98c92b5ebb057cd076af5da7917008645920a7). I reproduced its output $[0.46493532,0.46493970]$. The new interval is strictly inside that output and about 2,624 times narrower.

* L now grows 27-symbol seeds to 31 symbols by joining overlapping words. A cut depends on the preceding six bits. Extra charts can begin *before* a difficult crossing. A graph of sets keeps several possible crossings while counting each continuation from a state only once. See L1–L4.
* U retains more information about successive visits to a fold. It certifies empty gaps, groups paths by a later coordinate, and conditions orbit boxes on outgoing and incoming edge groups. This tightens the upper bound without assuming that both local branches can be followed independently. See U3–U5.
* For close calls the verifier recomputes crossing coefficients as exact rationals. It checks both spectral inequalities using integers and bounds both logarithms a second way by rational series. The last section accounts for the error margins.

Run `python -I run.py` with Python 3.12 and the packages pinned by the repository. Assertions are required. The program rebuilds both graphs from scratch without network access or side files. Its last line is the interval as JSON. `claim.json` gives the same interval for exact comparison.

## L. A lower bound from crossings

### L1. What the verifier needs

A geometric vertex $i$ describes a compact parallelogram $P_i$ in the plane and a binary word of length $L=m+1+f$. The indices in this word run from $-m$ through $f$ in time order, with time zero the current bit. The most significant bit is the oldest. We use $m\ge6$. Several vertices can have the same word.

The chart for $P_i$ is

$$
p_i(\alpha,\beta)=c_i+\alpha u_i+\beta s_i,
\qquad \ell_i\le\alpha\le r_i,\quad -B_i\le\beta\le B_i .
$$

All chart data denote the *exact binary rationals stored*. We check $\ell_i<r_i$, $B_i>0$ and $\det(u_i,s_i)\ne0$. No invariance or hyperbolicity of the proposed frame is required.

For an edge $i\to j$ write $(A,D)=p_j^{-1}H p_i$ using the two affine maps on the full plane. The necessary checks are as follows.

1. For all source $\beta$, the two ends $\alpha=\ell_i,r_i$ have $A$ strictly on opposite sides of $[\ell_j,r_j]$, with the same orientation throughout.
2. Anywhere in the source rectangle with $A\in[\ell_j,r_j]$, we have $|D|<B_j$.
3. Deleting the oldest bit of $i$'s word and appending a bit gives $j$'s word. Several edges from $i$ can append the same bit.

There is also a separation check on each vertex. Let $d$ be the integer encoded by the six bits at times $-6,\ldots,-1$ and let $\delta_d$ be the exact entry of `DELTA`. Put

$$
U=x-\frac{41}{100}y+\frac{182751}{10^6}-\delta_d,\qquad
V=x-\frac{27}{100}y-\frac{72855}{10^6}-\delta_d .
$$

For current bit 1 the entire parallelogram must satisfy at least one of

$$
(U>0\ \land\ V>0),\qquad
(y>0\ \land\ U>0),\qquad
(y<0\ \land\ V>0).
$$

For bit 0 reverse just the inequalities on $U,V$. For a fixed $d$ the two open sets are disjoint, including at $y=0$. We never require a global partition with the same boundary for all histories. This freedom lets the cut track the position of the fold more closely.

### L2. Why these tests imply entropy

**From a geometric walk to a point.** Take a closed walk of length $n$ in the graph of verified crossings and use a separate rectangle for each visit, with subscripts now read modulo $n$. Write $A_k,D_k$ for the coordinate maps along the edges. Write $\epsilon_k=1$ if the left end goes to the left of the target and $-1$ otherwise. On the product of the rectangles form a continuous self-map with components

$$
\begin{aligned}
\widetilde\alpha_k&=\operatorname{clip}_{[\ell_k,r_k]}
\left(\alpha_k-\epsilon_k(A_k(\alpha_k,\beta_k)-\alpha_{k+1})\right),\\
\widetilde\beta_{k+1}&=\operatorname{clip}_{[-B_{k+1},B_{k+1}]}
\left(D_k(\alpha_k,\beta_k)\right).
\end{aligned}
$$

Clipping means nearest-point projection onto an interval. At a Brouwer fixed point no $\alpha_k$ is an endpoint, by the strict exit signs in check 1. Thus $A_k=\alpha_{k+1}$. Check 2 now makes clipping unnecessary in the second line, so $D_k=\beta_{k+1}$. The resulting point is fixed by $H^n$ and is in $K$.

**From crossings to a graph of sets.** Counting all geometric walks could count the same itinerary many times. A symbolic state $S$ is a nonempty set of geometric vertices carrying a common word. For a bit $b$ let $R_b(S)$ be the set of geometric vertices reached from some member of $S$ by one verified crossing appending $b$. There is at most one symbolic edge with that bit from $S$. Its target $T$ must satisfy

$$
\varnothing\ne T\subseteq R_b(S).
$$

All members of $T$ then have the same shifted word by check 3. In particular a target cannot be reached with two different bits from the same state. The key condition is that **each target member has a predecessor in the source**. Different members can have different predecessors.

The function `subset_graph` groups geometric edges by the pair (source, appended bit). For each key with multiple continuations, `multi` keeps their list. For a unique continuation `phys` keeps its index. A missing key has value $-1$ and a key with several continuations has value $-2$. The typed view reads the same signed 32-bit entries without copying. Given a set and a bit, take the union of the corresponding successor lists. The function `make_state` sorts and deduplicates members, keeps at most 256 and reuses an existing state when possible. If the limit of 2,940,000 nonsingletons would be exceeded it keeps just the first member. The empty set yields no edge. Each dictionary key for a set is the list of its distinct chart numbers in increasing order. The code stores each number in four bytes with `struct.pack` and reads those same numbers with `struct.unpack`. Their range is checked below $2^{30}$, so this representation is injective.

The work list starts with the transitions out of singleton base charts. A singleton copy is processed when reached, as is each new nonsingleton set. An unprocessed singleton copy has no symbolic edges. This limits exploration to useful continuations. The resulting table has one slot per state and bit. The routine `prune` removes sinks, then sources, and updates degrees through the opposite lists of neighbors. Deleting any vertices and their incident edges preserves the required properties. In particular these deletions preserve every directed cycle.

**Lifting a closed symbolic walk.** Consider $S_0\to S_1\to\cdots\to S_n=S_0$. For each step choose for every member of $S_{i+1}$ one predecessor in $S_i$. Following the choices backwards for one tour defines a function from the nonempty finite set $S_0$ to itself. It has a cycle, of some length $p\le |S_0|$. Following those choices for $p$ tours and reading the edges forward gives a closed geometric walk of length $pn$. The first paragraph gives a point in $K$ fixed by $H^{pn}$. Its sequence of words repeats every $n$ steps even if the point itself requires more than one tour to return.

**Separation.** Fix the initial symbolic state. Any two distinct length-$n$ closed walks from it first diverge at some step $k$. Their appended bits differ. At time $k+1+f$ these bits are current, and the preceding six bits agree because those six already belonged to the common source word. Reduce the time modulo $n$ using periodicity of the **words**. Within the first $n$ iterates the two points thus lie in parallelograms with common $d$ and opposite bits. This works even for $n<f+1$.

All such pairs of parallelograms are disjoint and compact by L1. Half the minimum of their finitely many distances gives a single positive separation scale $\epsilon$. If there are no such pairs the walks cannot diverge, giving spectral radius at most one.

Let $A_L$ be the zero-one adjacency matrix of the symbolic graph and $N_L$ its order. At least $\operatorname{tr}(A_L^n)/N_L$ closed walks have a common starting vertex. This many $(n,\epsilon)$-separated points exist by the preceding argument. For a finite nonnegative matrix with positive spectral radius,

$$
\limsup_n \big(\operatorname{tr}(A_L^n)\big)^{1/n}=\rho(A_L).
$$

For example take a strongly connected component of maximal radius and use Perron–Frobenius on a cyclic class of its period-th power. The reverse bound follows by summing the powers of the eigenvalues. Hence $h\ge\log\rho(A_L)$. This proof needs neither a generating partition for $K$ nor uniqueness of the point in a closed walk.

### L3. Checking a crossing

`quad_coeffs` substitutes $p_i$ in $H$ and uses the inverse of the two-column matrix $[u_j\ s_j]$. It encloses the six coefficients for each target coordinate in variables $s=\alpha-\alpha_*$ and $t=\beta$, where the stored center $\alpha_*$ is arbitrary. For evaluation at a subinterval with stored midpoint $z$, `eval_quad` uses the exact identity, with $\eta=s-z$,

$$
\begin{aligned}
Q(s,t)={}&q_{00}+q_{10}z+q_{20}z^2+(q_{01}+q_{11}z)t+q_{02}t^2\\
 &+\eta(q_{10}+2q_{20}z+q_{11}t)+q_{20}\eta^2.
\end{aligned}
$$

`check_cover` first evaluates the exit edges with the full $t$ interval. It then covers the $s$ interval with consecutive pieces. Neighbors use identical floating cut values, widened on each side, and the endpoints are explicitly included. On each piece either the $A$ interval misses the target or the full $D$ interval lies strictly between its stable bounds. The adaptive wrapper `covers` tries a single piece and subdivides undecided cases. Each success thus proves both geometric checks by itself. If the first pass does not decide a crossing, `exact_coeffs` substitutes the exact dyadic chart entries and the exact $a,b$ using `Fraction`. It computes all twelve coefficients as rationals and checks the containment of each in its binary64 enclosure using rational comparisons. The program retries the **whole** covering test with those enclosures and 64 pieces. Any edge still undecided is excluded before the spectral test.

The interval class `I` rounds out after each operation. For a finite rounded number $x$ it computes the positive guard

$$
p(x)=\operatorname{fl}\!\left(\operatorname{fl}(|x|\,9\cdot2^{-56})+2^{-1022}\right)
$$

and uses $\operatorname{fl}(x-p(x))$ or $\operatorname{fl}(x+p(x))$. Here $\operatorname{fl}$ denotes rounding to nearest in binary64, and the factor $9\cdot2^{-56}$ is exact. The guard strictly exceeds half the distance to either adjacent float. For $|x|<2^{-969}$ this follows from $p(x)\ge2^{-1022}$, even at zero or for a subnormal. Otherwise the product is normal and its rounded value is at least $(1-2^{-53})(9/8)\,2^{-53}|x|>2^{-53}|x|$. The latter bounds half of either spacing, including at a power of two. Adding a positive constant cannot decrease the rounded product. Thus each endpoint moves out by at least one representable step. Under the arithmetic assumptions below this encloses the exact operation on stored endpoints.

Products take the extrema of all four endpoint products. Squaring also accounts for zero, and reciprocation requires a fixed nonzero sign. The rational constants in the side functions and the exact map coefficients are bracketed by comparison with `Fraction`. The determinant check and `side_ok` use the same arithmetic.

### L4. Finding a graph that passes

This part of the program proposes data. The proof starts again from the resulting finite arrays in Part 3 of `lower_bound`.

* `orbit_pass` samples a fixed grid of initial conditions twice. The first pass finds seed words of length 27. The second accumulates positions and approximate expanding directions. There is a six-symbol warmup for the history-dependent cuts. The corrections in `DELTA` were selected empirically using quadratic approximations near the fold. They enter the proof only as a finite table defining separation tests.
* Direct sampling of longer words misses rare continuations. `grow` joins a prefix with an overlapping suffix, tries the intersection of the prefix line with the linearized inverse image of the suffix's contracting line, and checks the proposed future symbols. If necessary it tries points across the estimated prefix interval. Each successful extension appends one bit.
* `extents` estimates how far the center line can be followed while keeping the designated symbols. For speed, after the first step `extents1` predicts the branch of the cut from the preceding bit. The proof checks the true side function independently on each final chart. `compute_B` estimates required transverse widths from incoming images. `shrink` trims target strips to fit those images, and `refine_frames` adjusts directions using image chords. A transition that would cost a substantial fraction of a strip is deferred. `side_caps` can shorten a strip to fit a side condition. On a first run with no trial endpoint list, 41 strips needed such adjustments. The list in `construct` proposes those same limits on the first pass. Part 3 still verifies every retained strip and every crossing.
* `tailored_copies` attempts partial crossings by replacing a target with a new chart carrying the same word. It estimates its direction from a chord and its transverse width from the incoming image. In forming the chord we allow an extension of 0.5% of the original strip length at each end. The new chart need not be contained in the old one and must pass all the checks independently. It also tries thinner charts a few steps *before* difficult transitions near the fold. The first search favors whole chords. The next tries both ends of a chord. It takes 12% of the overlap of the projected chord with the base target, or 7% and 8% when starting one and two steps earlier. Near the fold it also tries 61% of the full projected chord at each end, even if part of the chord lies outside the base target. It fits the new charts independently and follows continuations for up to 30 generations.
* A third search follows selected short sequences of words. The table in `search_hints` contains 15,250 starting positions. Each three-column line gives the number $n$ of word shifts, the trial radius in thousandths of the corresponding base strip length, and the number $k$ of earlier positions to try. The following two-column lines store approximate positions $(x,y)$ as pairs of signed base-36 integers in units of $10^{-14}$. The routine `trace` iterates backwards for six warmup steps plus nine past symbols, then restarts at $(x,y)$ to obtain the current symbol, 21 future symbols and $n$ appended bits. I obtained starting guesses by sampling walks near critical visits in a preliminary upper graph, adjusting the coordinates by Newton iteration and looking for gaps in a preliminary lower graph. To fit the file budget I favored guesses supporting previously missing transitions, giving higher priority to those carrying more estimated path weight. The guesses do not need to be genuine orbits. `guided` transports a trial direction by the derivative and tries small strips along the resulting trajectory. It can branch from the last $k+1$ positions in the proposed sequence and seek a return to the base graph for up to 35 more steps. No geometric or combinatorial assertion in this search is trusted. The graph of sets in L2 lets one retain several successful choices for the same digit without counting them as distinct symbols.
* `estimate_cover` uses ordinary floating-point calculations to screen candidate crossings during the search. A preliminary pruning pass can also omit candidates. In Part 3, `covers` and the rational fallback check every remaining candidate rigorously from its stored chart data. Of 11,394,086 proposals in the reference run, 343 failed even after the second check. Only the 11,393,743 verified crossings enter the symbolic construction.

Missing a real word, choosing a poor direction, or discarding a good edge can weaken the lower result. None is used to exclude an orbit from $K$. The logged construction digest is only a reproducibility aid.

## U. An upper bound from periodic points

### U1. Why periodic points suffice here

Write $P_n=\#\operatorname{Fix}(H^n)$, counting points with a distinguished time zero, including those of smaller period dividing $n$. We use

$$
h\ \le\ \limsup_{n\to\infty}\frac1n\log P_n .
$$

The localization matters because $H$ acts on the plane. Here are details of the reduction to [Katok, *Lyapunov exponents, entropy and periodic orbits for diffeomorphisms* (1980)](https://www.numdam.org/item/PMIHES_1980__51__137_0.pdf), Main Lemma (ii), Theorem 4.3 and Corollary 4.4.

By the bound proved in U2, $K$ is compact. Choose a closed disk $B$ containing $K$ in its interior. In plane coordinates write $H$ as the swap $(x,y)\mapsto(y,x)$ followed by the time-one flows of the fields $(1-av^2,0)$ and $(0,(\log b)v)$ in coordinates $(u,v)$. Cut the fields off smoothly outside a sufficiently large disk, leaving them unchanged along all intervening trajectories for inputs in $B$. Those segments form a compact set. The compactly supported flows extend by the identity near infinity and the swap extends by reflection to the sphere. The composition is a smooth sphere diffeomorphism $F$ equal to $H$ on $B$.

If $h>0$, the variational principle and ergodic decomposition give ergodic measures on $K$ of positive entropy arbitrarily close to $h$. For each, the entropy inequalities for $F$ and $F^{-1}$ give exponents of both signs, hence no zero exponents on this surface. In the proof of Katok's Theorem 4.3 the periodic points counted at return time $n$ shadow orbit segments from the measure's support at all times $0,\ldots,n-1$ (Main Lemma (ii)). Take the shadowing distance smaller than the distance from $K$ to the complement of $B$. All the counted points are then fixed by $H^n$, because every iterate before return lies in $B$. The same exponential lower estimate on that count gives the inequality above upon taking the supremum. If $h=0$ the inequality follows from the existence of a fixed point, obtained by taking $y=bx$ and the positive root of $a x^2+(1-b)x-1=0$.

### U2. Coding and the base graph

Throughout, $a=7/5$ and $b=3/10$. The coordinates satisfy

$$
y_k=b x_{k-1},\qquad x_{k+1}=1-a x_k^2+b x_{k-1}.
$$

For $S=\sup_k|x_k|<\infty$ the recurrence gives $aS^2\le 1+(1+b)S$, so $S\le 10/7$. The program uses a slightly larger common bound `M`. In particular $K=\bigcap_{j\in\mathbb Z} H^{-j}([-10/7,10/7]^2)$ is compact. Every periodic point lies in $K$.

Give $x_k$ the letter L, C or R according as it is left of, in, or right of a central interval. Its center and half-width depend on the preceding letter.

| Preceding letter | Center | Half-width |
|---|---:|---:|
| L | 0.0105 | 0.035 |
| C | 0 | 0.035 |
| R | −0.091 | 0.044 |

Use the stored binary endpoints of `CELL`, with a tie assigned to C. Interval tests allow a shared endpoint on both sides. The previous letter matters only in $[-0.136,0.046]$. A visit there is followed by $x_{k+1}\ge1-a(0.136)^2-b(10/7)>0.54$. Thus every cycle has a place to start the coding independently of the preceding letter, and one turn gives an $n$-periodic labeling.

Here and below the **coverage invariant** is that every actual $n$-periodic point has a closed walk of length $n$ carrying its symbols and containing its coordinates in the stored intervals. There can be extra walks. No implication from a walk to an orbit is needed for U.

`graph` builds words of length 21 (four past, current, sixteen future) and edges of length 22. For a first letter with unknown predecessor take the hull of its three possible cells. `extend` tries each appended letter, requires the suffix to be another retained word and intersects their boxes on the overlap. This is exhaustive by induction. Box reductions are justified below. A word with no predecessor or no successor on the remaining graph can be deleted. At the end we also intersect the present coordinate with both the hull from incoming and that from outgoing 22-letter edges. Every genuine walk supplies one edge of each type.

### U3. Three ways to reduce a coordinate box

Each row is a segment of a possible orbit. Intersections retain the points satisfying every constraint. The code may split a box into pieces, remove empty pieces, and replace the survivors by their hull. `bisect` covers a coordinate by successive closed pieces sharing the same floating cuts. `window_box` also refines just the extreme pieces in a group, retaining all interiors. There is no assumption that a nonempty interval contains a solution.

**Direct recurrence.** `propagate` intersects the interval for $x_i$ with the recurrence from earlier columns and with the hull remaining after

$$
x_i^2=(1+b x_{i-1}-x_{i+1})/a .
$$

A missing neighbor is allowed anywhere in $[-M,M]$. A negative upper end for the square excludes the row. A positive lower end gives two separated possible intervals. Either side can be removed only if it misses the old interval.

**Two-sided elimination.** For an arbitrary real center $c$, let $V_i=x_i-c_i$, $m_i=(x_i+c_i)/2$ and $e_i=1-a c_i^2+b c_{i-1}-c_{i+1}$. Then

$$
V_{i+1}=e_i-2a m_i V_i+b V_{i-1}.
$$

Choose real slopes $\mu_i,s_i$. Let $v_i,\tau_i,\sigma_i$ bound $|V_i|,|V_{i+1}-\mu_i V_i|,|V_{i-1}-s_i V_i|$ respectively. Start the last two by the triangle inequality. Rearranging the recurrence at $i,i+1,i-1$ gives the following valid upper bounds whenever the respective denominator avoids zero.

$$
\begin{aligned}
|V_i|&\le\frac{\tau_i+b\sigma_i+|e_i|}{|2a m_i+\mu_i-b s_i|},\\
|V_{i+1}-\mu_i V_i|
&\le |b/G-\mu_i|v_i+\frac{\tau_{i+1}+|e_{i+1}|}{|G|},
& G&=2a m_{i+1}+\mu_{i+1},\\
|V_{i-1}-s_i V_i|
&\le |-1/R-s_i|v_i+\frac{b\sigma_{i-1}+|e_{i-1}|}{|R|},
& R&=2a m_{i-1}-b s_{i-1}.
\end{aligned}
$$

For example $G V_{i+1}=b V_i+e_{i+1}-(V_{i+2}-\mu_{i+1}V_{i+1})$. `eliminate` uses the interval for $x_i$ to enclose $2a m_i=a(x_i+c_i)$. A clipped Newton iteration supplies only the center. All the displayed bounds are evaluated afresh. Taking the minimum of valid bounds is valid after any number of sweeps.

**Quadratic projection.** Near a fold a diagonal denominator may be small. `focus` instead retains the quadratic term at one coordinate $k$. With $C$ the stored center, $V_i=x_i-C_i$, $|V_i|\le W_i$ and $e_i$ the residual at $C$, work inwards from both ends of a row. At the outer neighbor $j$ of $i$, suppose we have

$$
V_j=A_j V_i+[D_j,E_j]
$$

where equality with an interval means inclusion. Initially take $A=0$ and use the original coordinate range relative to $C$. Write $p$ for the inner neighbor of $i$. Use $(f,g)=(1,b)$ on the right tail and $(-b,-1)$ on the left. With $v=2aC_i+fA_j$, the equation gives for any trial $t$

$$
V_i=t g V_p+t(e_i-f[D_j,E_j])-at[0,W_i^2]+(1-tv)V_i.
$$

The program bounds the last term by $|1-tv|W_i$. It stores the slope $A_i$ and a padded interval for the remaining terms, or keeps the old zero-slope enclosure. At $k$ put $z_*=(bA_{k-1}-A_{k+1})/(2a)$. Completing the square gives

$$
\begin{aligned}
(x_k-z_*)^2\ \in\ &
\frac{1+b C_{k-1}-C_{k+1}}{a}+z_*^2-2z_*C_k\\
&+\frac{b[D_{k-1},E_{k-1}]-[D_{k+1},E_{k+1}]}a .
\end{aligned}
$$

The padded bounds $q_0,q_1$ apply to the square about the *stored* $z$, including its rounding error. Intersect the coordinate interval with the two possible square-root branches and take the hull. Propagate back out along each stored affine inclusion. Every step preserves a compatible orbit. At some vertices `separated_copies` uses a positive $q_0$ to retain the two sides as separate vertices. Its cuts move toward the center of the forbidden gap, leaving a margin for rounding. Both sides inherit all possible incoming and outgoing edges, including all combinations if both ends were split.

### U4. Refining a walk without losing it

The refinement is easiest to check by following one fixed genuine periodic sequence at a time. Every choice in the rules below can be made periodically, including when a look-ahead is longer than the period. After an interval becomes empty, `drop` deletes the corresponding row and iterates deletion of vertices lacking an incoming or outgoing edge. Neither operation touches the chosen walk. In each direction `drop` counts edges to surviving neighbors. The deletion queue begins with the surviving vertices of count zero. Removing a queued vertex subtracts one from the count of each predecessor for each incident edge, queuing a predecessor when its count reaches zero. Counts of already removed vertices are ignored. Running the procedure in both directions preserves all cycles.

**Overlapping windows.** A `Windows` vertex has a base word, $R$ more letters on the left and $F$ more on the right, and an interval for the present coordinate. Initial extra lengths are zero. `lengthen` increases proposed lengths until every edge $u\to v$ has $R_v\le R_u+1$ and $F_u\le F_v+1$. It enumerates walks of the base graph out of both ends of each old word. The Cartesian product of these extensions includes the actual one. The two new windows on an edge have common times $1-R_v-4$ through $16+F_u$ in the source coordinates. The join keeps pairs agreeing there. It uses a 64-bit rolling hash, so equal strings always match. A collision can only retain extra edges. Unchanged pairs keep their edges. `base_state` looks up the shifted length-21 word with an exact ternary key. `window_box` and `joint_boxes` intersect the available shifted base boxes, using the common bound for any unrestricted coordinates. All these conditions hold on the genuine walk.

The estimated fractions of walks through vertices, the estimated number of quadratic branches and the relative uncertainty on the two sides guide the length increases. The rule for selecting vertices has no bearing on coverage.

**Remembering a later visit.** A return to a central cell can correlate the two choices at an earlier fold with choices much later. A single hull forgets this. After the certified gap splits of U3, `pair_folds` assigns a nonnegative integer $d_u$ to each vertex. A positive value requests information about the vertex $d_u$ steps in the future. Propagation and an explicit edge check ensure that

$$
d_u>1,\quad u\to v\quad\Longrightarrow\quad d_v=d_u-1.
$$

Give each possible terminal vertex a deterministic label, here a bin of its interval midpoint. `carry_forward_coordinate` uses one unrestricted copy for $d=0$. At $d=1$ it groups outgoing edges by the label of their target. At $d>1$ it groups the successor copies by the label they already remember. It makes one source copy for each nonempty group, storing the **hull of all terminal intervals** in the group. The bin bounds themselves are never imposed on a coordinate.

Assign the vertex at time $i$ on the genuine walk the label of the actual vertex at time $i+d_i$ whenever $d_i>0$. By induction on $d_i$ that copy exists and its hull contains the true later coordinate. Along $d_i>1$ the next vertex remembers the same label. Edges from $d_i=1$ connect to every copy of each target in the chosen group, and those from $d_i=0$ connect to every copy of each target. Thus these labels lift the walk. We can now intersect a single segment with the present interval and the interval for the remembered future coordinate and apply U3 to both together.

**Remembering an edge at a branch.** `split_arcs` works forward or on the reversed graph. Call the vertices in its input list marked. The code follows stretches of outdegree one from some or all of the marked vertices. The optional list `launch` only selects where to begin this search. At a branch selected for splitting, it partitions **all** outgoing edges into groups and makes one indexed copy for each group. It may also make indexed copies along those nonbranching stretches. Each split vertex of outdegree one is checked to have the same number of indices as its successor, and its indexed copies propagate the same index to the successor. Each such stretch ends at a split branch. Indeed, indices in excess of one originate only at branches and propagate backwards a finite distance.

In the first rounds, every split vertex uses only its indexed copies. All other vertices have one copy. At a split branch an edge leaves from the copy for its group. Unless the source propagates an index, the edge goes to **all** copies of its target. On a closed walk use the group determined by the actual edge at every split branch, copying its index back along the split stretch of outdegree one. This gives a closed lift of the same length.

In the last rounds (`ordinary=True`), an unmarked split vertex has an extra copy for visits that need no remembered edge. It has all the old outgoing choices. The rule for a source propagating an index is unchanged on indexed copies. Every other edge now leads to the extra copy of its target if present, or to all copies of the target otherwise.

To lift an old closed walk in these rounds, use indexed copies at each marked split vertex. Continue using them along any forced stretch through the next split branch, choosing the index of the actual outgoing edge there. If a marked vertex is itself a branch, only that visit is required. Overlapping stretches agree because there is a unique continuation until the branch. For visits outside those stretches use the extra copy if present, or the sole copy of an unsplit vertex. A stretch starts at a marked vertex, so an edge entering it from outside has the required choice of index. The assignment is periodic. Reversing all edges and then reversing back proves the same fact for choices based on the past. Deleting unused copies by `drop` keeps all these closed lifts. Since the splits do not change words, `WordRows` stores one index into an immutable word table for each copy. Both a split and the deletion of unused states inherit the parent index.

**Intervals conditional on paths.** For any row $u$ let $J_u(0)$ be its stored interval. `projections` uses

$$
J_u(j+1)=\operatorname{hull}_{u\to v} J_v(j),\qquad
J_u(-j-1)=\operatorname{hull}_{v\to u} J_v(-j),\qquad j\ge0.
$$

Each contains the coordinate at that displacement along any compatible walk through $u$, by induction. The routine `reach_hulls` evaluates this recurrence only where needed. For a requested depth $d$, group vertices by shortest directed distance from the input list, up to $d$. When computing displacement $j$ only vertices at distance at most $d-j$ are needed. All of their successors are within $d-(j-1)$ and have values from the previous step. The reversed graph gives the negative displacements. The layer order and the increasing prefixes of the edge lists implement exactly this restriction.

`tighten_paths` intersects this box with the overlapping base boxes, runs the contractions of U3 and keeps the resulting present interval. The operation repeats after the edge splits. This is how information about a distant choice affects the interval at a fold. It needs no independence assumption on the words, branches or times. On a selected group of difficult rows, `partition_boxes` also subdivides the widest of the next 18 coordinates, then the current coordinate. Each pass makes 4 closed pieces per row. The original endpoints are retained and neighbors share identical stored cuts. Each piece is contracted independently. For each original row the new box is the coordinatewise hull of the surviving pieces, with an empty hull allowed if all were excluded. Thus a true orbit survives in the child that contains it and in the hull. After these subdivisions and splits, the program recalculates the path boxes and weights near the remaining ambiguous cuts. In this last stage it tries to separate past choices first, then alternates directions. Even a wrong score for deciding which vertices to split preserves coverage.

### U5. A uniform multiplicity bound for all periods

A compatible word need not determine a unique point. Here is why the particular weights in the upper calculation suffice.

At each vertex choose real slopes $\mu,s$, a radius $v>0$ and a mark, ordinary or critical. Use subscripts for the vertices visited by a particular closed walk, with indices modulo $n$. Define

$$
\theta_i=\frac{b s_i-\mu_i}{2a},\qquad
\alpha_i=\operatorname{dist}(\theta_i,I_i),\qquad
\zeta_i=\max_{x\in I_i}|x-\theta_i|
$$

for the present intervals $I_i$. The code uses a lower bound for $\alpha$ and an upper bound for $\zeta$.

* For any two real orbits on this walk, bound their coordinate difference by $w_i$. Start with the widths of $I_i$ and use U3 with zero residual and midpoint in $I_i$. In the first inequality the diagonal modulus is at least $2a\alpha_i$. The routine `real_diameter` uses its own initial slopes and the corresponding lower bounds for $\alpha_i$. The code checks these slopes and stores the resulting real bounds $w_i$. Changing the slopes for the complex comparison does not affect a bound on $|V_i|$ already proved for the real orbits. In this calculation each denominator uses the original real intervals, so the factors in the last two estimates are the same in every sweep. In real mode `factors` returns both coefficients directly for each direction. Each sweep multiplies them by the current widths and also updates the trivial bounds.
* For the complex comparison use the final slopes and recompute $\theta,\alpha,\zeta$ for them. Assume $|V_i|\le v_i$. Use the last two inequalities of U3 with zero residual only when the vertex being eliminated is ordinary. There $m_i$ lies in a complex disk of radius $v_i/2$ about a point of $I_i$. A real interval $[l,h]$ used as a disk means the closed disk with that diameter. The union of the possible midpoint disks is contained in the disk obtained by widening the two real endpoints. Inversion of a disk avoiding zero gives the disk with reciprocal endpoints. For a real affine image of such a disk the maximum modulus is attained at a real endpoint. This justifies `inv` and `dist`. A failed invertibility test leaves the trivial bound in force.
* In each application take maxima over all successors for the forward estimate and all predecessors for the backward one. Start from the triangle inequalities and only tighten valid bounds. Induction at each sweep gives bounds for every closed walk, with no convergence assumption. Write $T_i=\tau_i+b\sigma_i$ for the complex comparison.

`Certificate.verify` starts the complex estimates from the trivial bounds. For fixed $v$ the forward update of $\tau$ is independent of $\sigma$, and the backward update of $\sigma$ is independent of $\tau$. The two calls to `compare` therefore run separately, each using its own `factors`. Using the stored $w_i$ and the new estimates, it checks

$$
\begin{array}{ll}
\text{ordinary} & w_i<v_i\le\alpha_i,\quad a v_i(2\alpha_i-v_i)>T_i,\\
\text{critical} & v_i>\zeta_i,\quad a(v_i-\zeta_i)^2>a\zeta_i^2+T_i.
\end{array}
$$

We claim that a walk with $c$ critical visits is followed by at most $2^c$ real points fixed by $H^n$. If it is followed at all, fix one such coordinate sequence $X$. Set

$$
d_i=2a(X_i-\theta_i),\qquad
E_i=(V_{i+1}-\mu_i V_i)-b(V_{i-1}-s_i V_i).
$$

The equations for another solution $X+V$ are $aV_i^2+d_iV_i+E_i=0$. Regard these as holomorphic equations on $\mathbb C^n$ and use the following homotopy, $0\le t\le1$.

| Visit | Equation at parameter $t$ | Open disk for $V_i$ |
|---|---|---|
| Ordinary | $t aV_i^2+d_iV_i+E_i=0$ | $\lvert V_i\rvert<v_i$ |
| Critical | $aV_i^2+d_iV_i+tE_i=0$ | $\lvert V_i+X_i-\theta_i\rvert<v_i-\zeta_i$ |

Consider a simultaneous zero in the closure of the product of these disks. At such a zero $|V_i|\le v_i$. At an ordinary visit the equation uses $m_i=X_i+t V_i/2$ in U3. Consequently the complex estimates above give $|E_i|\le T_i$ at every visit, including the critical ones. On an ordinary boundary, $|t aV_i^2+d_iV_i|\ge a v_i(2\alpha_i-v_i)>T_i$. At a critical visit, completing the square gives

$$
a|V_i+X_i-\theta_i|^2\le a\zeta_i^2+T_i<a(v_i-\zeta_i)^2.
$$

Thus no zero meets the boundary at any $t$. Every other real point on this walk gives a zero in the product at $t=1$. At an ordinary visit use $w_i<v_i$. At a critical one use $|X_i+V_i-\theta_i|\le\zeta_i<v_i-\zeta_i$. The last strict inequality follows by taking square roots of the critical test, since $v_i-\zeta_i>0$ and $T_i\ge0$.

Use ordinary Brouwer degree on $\mathbb R^{2n}$. At $t=0$ the critical equations are independent quadratics. Given their variables, the ordinary equations are linear and nonsingular in the remaining variables. Otherwise set the critical variables to zero and scale a nonzero kernel vector from zero until the first contact with the boundary. This contradicts the preceding exclusion. A small constant perturbation to split any double quadratic roots keeps the boundary free of zeros, by compactness. The perturbed triangular system has at most $2^c$ zeros, all simple, each of degree $+1$ because the real determinant of an invertible complex linear map is positive. The degree is therefore at most $2^c$ throughout.

For clarity, singular zeros at the final end cannot cancel this count. In the quotient of the polynomial ring by the final equations, each $V_i^2$ can be replaced by linear terms, decreasing total degree. The square-free monomials span, giving dimension at most $2^n$. Evaluation on any finite set of distinct zeros is surjective by polynomial interpolation, so the zero set is finite. Each isolated zero of this holomorphic map has positive local degree. To see it directly, take a small ball isolating a zero $z$. Add $\varepsilon(V-z)$ for an arbitrarily small scalar making the complex derivative at $z$ invertible. This preserves the degree on the ball and keeps $z$ as a regular zero. By the inverse function theorem and Sard's theorem, a sufficiently small regular value of the perturbed map has at least one preimage inside, and every preimage contributes $+1$. This proves positivity. The sequence of $x$ coordinates determines $y$ as well, so the bound counts actual points, also for $n=1,2$.

Let $A_U$ count directed edges with weight 2 at a critical destination and 1 otherwise. A closed walk contributes the product of these weights. The coverage and multiplicity results prove

$$
P_n\le \operatorname{tr}(A_U^n)\le N_U\,\rho(A_U)^n
$$

for $N_U$ vertices. By U1, $h\le\log\rho(A_U)$.

## Arithmetic and certification

### Floating-point model

The enclosure uses IEEE 754 binary64, round-to-nearest with gradual underflow, correctly rounded square roots and ordinary elementwise operations in the order written. The reference run uses the repository's pinned NumPy and mpmath versions. Each basic rounded operation of exact finite result $z$ has absolute error at most $2^{-53}|z|+2^{-1074}$ in the ranges used. In particular the binary values for $a,b$ differ from the rationals by less than $2\cdot10^{-16}$. The final logarithms use interval arithmetic. No numerical eigensolver result, decimal printout of a float, sampled frequency or small numerical residual is taken as proof.

L has operation-by-operation outward rounding as in L3. U uses explicit error allowances for small fixed expressions. The following are local bounds, applied to the **stored** inputs of each step. A stored endpoint is already an outward bound after the step. The argument does not add up unprotected errors over the length of a walk.

### Margins in the upper calculation

**Orbit rows.** To prove coverage it suffices to follow any one true orbit. On any row still carrying it, the coordinate bounds remain in $[-M,M]\subset(-1.43,1.43)$ by intersection. Stored midpoints and clipped trial centers have absolute value below $1.43$. One can check the elementary error bounds by adding operand errors for sums, and using $|x|\Delta y+|y|\Delta x+\Delta x\Delta y$ for the propagated error in $xy$, then adding rounding.

* In $1-a x^2+b y-z$, forming $a x^2$ in either order costs less than $2\cdot10^{-15}$ including the error of $a$. The term $b y$ costs less than $4\cdot10^{-16}$. Each sum or difference has magnitude below 6, giving total error below $10^{-14}$. Similarly $(1+b y-z)/a$ has numerator of magnitude below 3 and error below $2\cdot10^{-15}$ before division by a number above 1.39. The resulting error is below $10^{-14}$. The products and sums for $2a m+\mu-b s$ and the real diameter endpoints of the complex denominators have error below $10^{-13}$ for $|\mu|,|s|\le1.2$ and $0<v\le1$ in U5. In U3 the chosen slopes also have magnitudes at most 1.2.
* The absolute allowance `PAD` is $10^{-12}$. It is applied **before** the square root to enclose the radicand. The extra allowance after the root covers its rounding even at zero. Thus no bound for the derivative of the root near zero is needed. When ruling out one branch the code compares against padded inner endpoints. Splits share their stored endpoints. Hulling uses minima and maxima of already valid bounds.
* In `eliminate` the Newton steps are only for selecting centers. On a compatible row the clipped iteration stays finite. For example, each pivot used in the solve has modulus at least $0.02$. With row length at most $4+1+16+16+40=77$, the forward recurrence for the right side grows by at most a factor of 15 plus 6 per step, and back substitution by at most a factor of 50 on the sum. Even the product of these crude geometric bounds is below $10^{230}$. The residual and radii are recomputed and widened by `up`. Each round caches the factors from `dist`. They depend on the center, endpoint bounds and slopes, which stay fixed throughout the sweeps of that round.

**Projection.** Treat the stored $C_i,t$ as exact choices in U3. The extra $2\cdot10^{-15}$ in $W_i$ covers errors of the midpoint and half-width, so $|V_i|\le W_i<1.43$. The computed $|t|\le4$, and $|A_i|\le4$ with $|A_i-tg|<2\cdot10^{-15}$ when the slope is retained. The starting $D,E$ have an explicit `PAD`. A replacement is accepted only with computed width less than $2W_i$. On a compatible row it encloses $V_i-A_i V_p$ of modulus at most $5(1.43)$. Thus by induction each stored residual endpoint has modulus below 11, allowing for width-test rounding. The following bounds justify the induction step.

| Expression | Magnitude bound before the final pad | Absolute error bound |
|---|---:|---:|
| $2a C_i+fA_j$ | 8.1 | $10^{-14}$ |
| $t(e_i-fD_j)$ or the expression with $E_j$ | 68 | $2\cdot10^{-13}$ |
| $-a t W_i^2$ | 12 | $2\cdot10^{-14}$ |
| $\lvert1-tv\rvert W_i$ | 48 | $2\cdot10^{-13}$ |

For example the first error is amplified by at most $4(1.43)$ in the last expression, and the error in $e_i$ by at most 4 in the second. The error in $fD_j$ is below $4\cdot10^{-15}$. The slope discrepancy times $V_p$ costs below $3\cdot10^{-15}$. The final additions and subtraction of the allowance cost below $10^{-13}$ altogether. The total is less than `PAD`.

At the central square, $|A_{k-1}|\le4$ and $|A_{k+1}|\le1.21$, so $|z_*|<1$ and $|z-z_*|<3\cdot10^{-15}$. The difference of the two centered squares at $|x|\le1.43$ is below $2\cdot10^{-14}$. The rounded endpoints on the right of the inclusion in U3 have error below $2\cdot10^{-13}$, using $|D|,|E|<11$ and the bounds on $C,z$. This includes use of stored $z$ in the constant. Substitution back into the affine inclusions uses numbers bounded by $1.43+4(2.86)+11<24$ and costs less than $10^{-13}$. These steps also have `PAD`. The empty gap in `separated_copies` uses a lower radius $\sqrt{q_0}-\texttt{PAD}$ and widens both retained pieces again at the cut.

**Elimination and multiplicity.** `inv` first widens the endpoints by `PAD` and uses the reciprocal only if the resulting diameter is over $10^{-4}$ away from zero. The endpoints fed to the reciprocal therefore define a valid larger disk, and the exact reciprocals have modulus below $10^4$. Only relative rounding of the latter values remains. In `dist` a reciprocal, possibly scaled by $b$ or negated, is compared to a slope. If the unshifted quantity has modulus at most 4, absolute error including subtraction is below $10^{-14}$. If larger, the difference has modulus at least 0.7 times the unshifted modulus, so relative error is below $10^{-14}$.

`up` multiplies by $1+10^{-9}$ and adds $10^{-13}$. This covers the preceding errors and the short sums, products and divisions of nonnegative bounds. In particular the residual is widened before use. Between widenings the estimates in U3 and U5 combine fewer than twelve elementary operations without cancellation. Division by a diagonal uses a positive padded lower bound exceeding $10^{-4}$, or a product with the already padded lower bound $\alpha$. The additive allowance also dominates underflow contributions even after such division. Successive estimates are intersected with previous bounds, starting with the trivial ones. They cannot grow without bound. Slopes for U5 and the interval and radius ranges are explicitly checked.

For the last tests, rounding $\theta$ and computing distances costs less than $10^{-14}$ since $|\theta|<0.56$. The code decreases $\alpha$ and increases $\zeta$ by `PAD`. With these already conservative values, $v\le 1$ and $\alpha,\zeta<2$, the arithmetic for $a v(2\alpha-v)$ and $a(v-\zeta)^2$ has absolute error below $10^{-14}$. The final tests decrease the left sides by a relative $10^{-9}$ and an absolute $10^{-13}$, and increase the bounds on the right via `up`. Strict comparisons are on these outward bounds.

### Integer and logarithmic checks

The base ternary keys have at most 22 digits. Larger windows store individual letters. Hash computations intentionally use unsigned arithmetic modulo $2^{64}$, solely for a necessary equality test. Array indices, ranks, offsets and group counts fit their integer types. In the label join the bounds of 20 bits for a label and 40 bits for its parent are checked. The binary labels and shifts of L fit signed 64-bit integers. The check on the total state limit in `subset_graph` keeps all symbolic state identifiers below $2^{30}$, so the signed 32-bit entries have room for the states and the missing-edge marker. The routines `prune` and `drop` and the upper graph certificate check for fewer than $2^{31}$ vertices and edges before using signed 32-bit indices and cumulative degrees. Once window lengths are fixed, the base indices, word row indices and lengths fit signed 32-bit integers by checked bounds. Later copies reuse those values. A degree counter decreases at most once per incident edge. In `drop` a removed vertex can start at zero and end at a negative count, still of magnitude less than $2^{31}$. All other nontrivial integer products in the spectral proofs are handled as follows.

* L obtains a nonzero nonnegative integer vector $V$ and integers $p,q>0$. At most two terms of size at most $2^{50}$ enter a row sum, hence `int64` suffices. It checks $q(A_LV)_i\ge p V_i$ with Python integers. Iteration and the spectral radius formula imply $\rho(A_L)\ge p/q$ even if some entries vanish.
* U obtains a strictly positive integer vector $X$. To find it, `radius` scales an approximate eigenvector, rounds up to integers and increases entries in rows that appear to violate a trial bound. Both the choice of the trial bound and these adjustments are heuristic. The code then starts the proof afresh from the proposed $X$. With $d_i$ the outgoing edge count and $m_i$ the maximum target entry on that row, the code checks $d_i\le\lfloor(2^{62}-1)/m_i\rfloor$ before summing. Weights are 1 or 2, so every term and partial sum is below $2^{63}$. The inequality $(A_U X)_i\le\lambda X_i$ for a rational $\lambda$ is verified for **all** rows by cross multiplication with Python integers. The norm weighted by $X$ gives $\rho(A_U)\le\lambda$.

Finally `mpmath.iv` encloses the natural logarithms of the exact ratios. Decimal candidates use twelve places. The code checks the displayed strings against the corresponding fractions and strictly compares the outward interval endpoints with those logarithms. Floating approximations used to pick the decimal candidates cannot authorize an incorrect endpoint.

There is a second, purely rational check of each logarithm. For an exact ratio $x>1$ put $z=(x-1)/(x+1)$, so $0<z<1$. Integrating the geometric series for $2/(1-z^2)$ gives

$$
0<\log x-2\sum_{j=0}^{19}\frac{z^{2j+1}}{2j+1}
\le \frac{2z^{41}}{41(1-z^2)}.
$$

The upper estimate uses $2j+1\ge41$ in the tail. `rational_log` checks the lower decimal against the partial sum and the upper decimal against the sum plus this remainder, with exact fractions throughout.

## Reproduction and auxiliary checks

The reference run uses Python 3.12, NumPy 2.2.6 and mpmath 1.3.0. It reports the lower construction fingerprint `ba51c5203a9928bfd724de1be7990ca1`. The numbers in the table at the start are diagnostics for comparing a rerun. The program checks the inequalities on the arrays it actually constructs, independently of these diagnostics.

The following separate development checks were used to look for implementation errors. None is an inference from a finite sample to all orbits.

* I checked **all** 7,999,098 charts and 11,393,743 crossings in a separate implementation using unbounded integers. I converted the stored coordinates and cut offsets exactly to multiples of $2^{-160}$ and checked the four corners for separation. For each crossing I formed the Bernstein coefficients of both target coordinates from the four physical corners, clearing the signed determinant and the rational denominators. Quadratic control bounds can be loose on an exit edge, so I allowed halving the transverse interval at zero as well. The checks passed, with expanding-coordinate pieces no smaller than $1/64$ of the original length.
* In Python I separately recomputed both side tests and the whole crossing condition for 4,095 sampled edges using Python rational arithmetic. The selection mixed pseudorandom edges with small target thicknesses, short source strips, small absolute frame determinants and proximity to the cut. For each target coordinate I evaluated the exact polynomial on an endpoint/midpoint grid and converted it to tensor-product Bernstein coefficients. Their extrema bound the image on the whole piece. Adaptive halving along the expanding coordinate sufficed in every case, with the smallest subinterval equal to $1/64$ of the original length. This uses a different enclosure from `eval_quad`.
* I separately indexed the geometric graph by target and checked predecessors for every symbolic transition before pruning. This checked 23,836,724 target memberships on 10,726,233 transitions. It also checked the common word in each of 10,665,219 states.
* I separately checked the multiplicity inequalities of U5 on all 4,791,171 upper vertices with integer arithmetic. The check widened coordinate endpoints to a $2^{-56}$ grid, chose slopes and radii on the same grid, rounded reciprocal bounds outwards on a $2^{-48}$ grid and used ceilings on length estimates. For this independent check I used the final slopes in both the real and complex comparisons. It also recomputed every weighted spectral inequality. This check starts with the final graph. Coverage still uses U1–U4.
* As a test of `split_arcs`, I compared the closed walks through length five, projected to the original vertices, with their multiplicities before and after splitting. The test included all 265 directed graphs on three labeled vertices with loops allowed, at most one edge per ordered pair and positive indegree and outdegree everywhere. It tried every marked subset, every subset of that set as the starting list for the search, both directions, both modes and limits of two and three groups. All 57,240 comparisons agreed. So did 1,200 additional tests on directed multigraphs.
* I instrumented the upper graph calculation to check the box reductions with scaled integer arithmetic. This included all 44,022,207 reductions of rows covering 2,481,937,797 coordinate intervals and all 613,196 rows discarded by those reductions. I also checked the letter extensions, hulls, subdivisions, projections and graph refinements against the coverage rules in U2–U4. The supplementary tests used separate code and the same proposed subdivisions. The tests also rejected eleven deliberately incorrect examples, including a gap between pieces and a hull that missed its input.
* In tests of the upper contractions, I used 128 numerical trajectories computed at 110 decimal digits, eight starting width scales and several central positions for `focus`. The resulting boxes retained the sampled coordinates. I also solved periodic recurrence equations numerically and checked the existence of compatible closed walks for 692 pairs of a starting point and a period from 1 to 12, including repeated shorter orbits. In 597 cases at least one time had more than one candidate vertex. This last test makes no claim to enumerate all the periodic points.

## Sources and attribution

This contribution adapts Apache-2.0 code and mathematical arguments in the same project. The references below name the work used, including earlier contributors credited by the starting revision.

* [detochenko, #314132](https://github.com/lefttosolve2/open-math-agents/pull/314132), [source revision](https://github.com/detochenko/open-math-agents/tree/8f98c92b5ebb057cd076af5da7917008645920a7/evidence/physics/henon-map-topological-entropy/detochenko-1). The two verifiers, three-cell coding, variable-length windows, interval machinery and tailored charts are the starting point for this program.
* [magnusbjorklof, #324848](https://github.com/lefttosolve2/open-math-agents/pull/324848) (`40aaee2a`), especially quadratic projection, overlapping boxes and their error estimates. [tanaeem-moosa, #327094](https://github.com/lefttosolve2/open-math-agents/pull/327094) (`b4553a1e`) for finer subdivision and search rounds.
* [vladimir23904-afk, #307077](https://github.com/lefttosolve2/open-math-agents/pull/307077) (`60b4d11d`, `004b8da9`), the covering construction, periodic-point method, elimination and multiplicity argument. [Cameron-Lyons, #332512](https://github.com/lefttosolve2/open-math-agents/pull/332512) (`c394213e`) and RickyDash's desk note 2902739 for the idea of longer words and right-resolving copies.
* The [Banff list of open problems on Hénon maps, section 7.2.1](https://arxiv.org/abs/2312.03907) gives the context. The periodic-point argument in U1 uses A. Katok, *Publ. Math. IHÉS* **51** (1980), 137–173, linked there. For the general covering framework see P. Zgliczyński and M. Gidea, [*Covering relations for multidimensional dynamical systems*](https://doi.org/10.1016/j.jde.2004.03.013), J. Differential Equations **202** (2004), 32–58. L2 proves the specific case needed here directly.
