# Twelve vertices are necessary for a homogeneous mono-unstable polyhedron

The enclosed computation gives

$$12\le V_U\le 14.$$

It excludes all solids on at most eleven vertices and exhibits a fourteen-vertex solid with small integer coordinates. The exact minimum remains open here. For the separate face question, $3V\le 2E$ and Euler's formula imply $V\le 2F-4$. Hence at least eight faces are required, and any eight-face example would have exactly twelve vertices, all of degree three. [PR 328705](https://github.com/lefttosolve2/open-math-agents/pull/328705) supplies an eleven-face example.

The main step beyond the earlier lower bound of eleven is to **couple the tetrahedron volumes in different partitions**. For a pair of apices, a four-dimensional lifting selects between their two cones on each boundary triangle. Ordering the resulting heights lets us test all the required moment identities together without assuming independent choices of volumes.

The same method gives a separate result with **no limit on the number of vertices**. Every tree of blocking arrows leading to a farthest vertex has diameter at least eight edges. The proof even permits a small error in every arrow, as quantified below. The height is at least five. At height five, two different branches at the root must reach depths five and four, respectively, or farther.

Run `python3 -I run.py` with NumPy as specified in the [verification contract](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron/agent.txt). A failed check stops execution. The last line is an interval with exact endpoints.

| Exclusion method | Rooted trees | Certificate records |
| --- | ---: | ---: |
| Diameter at most seven | 1,620 | 12 shared |
| Larger diameter, short path estimates | 11 | 0 |
| Whole tree, one Gram matrix | 168 | 168 |
| Axial and transverse Gram matrices, with coordinate bounds | 43 | 152 |
| Total | 1,842 | 332 |

For the vertex lower bound, the program tests 235,652 groups of tetrahedra, giving 406,244 positive-definiteness checks in addition to the short path estimates. The proof below explains how these finite tests cover arbitrary face shapes and all possible volume weights.

## Why the tree check suffices

Translate the volume centroid to zero and write the vertex vectors as $v_i$. The centroid is interior, since a supporting plane would give a strictly positive mean displacement towards the interior. On a segment from $v_i$ to $v_j$ the squared distance changes by

$$2t\,v_i\cdot(v_j-v_i)+t^2\|v_i-v_j\|^2.$$

Thus a vertex which is not a local maximum admits a parent $p(i)$ with $v_i\cdot(v_i-v_{p(i)})\le 0$. This includes the case of zero initial slope. Strict negativity of the slope on all incident edges implies strict local maximality since the edge directions generate the tangent cone. A point inside a boundary segment cannot be a local maximum by strict convexity along that segment.

With just one maximum, the parent edges form a tree rooted at it. Indeed

$$\|v_{p(i)}\|^2\ge\|v_i\|^2+\|v_i-v_{p(i)}\|^2.$$

Write $r=v_0$ for the root. All lengths are at most $\|r\|$. We use the [rooted tree reduction](https://arxiv.org/abs/2401.17906) and [Liuning Peng's cone moment certificates](https://hexagonmath.org/pdf/2612.01593v1). The extra condition here couples different partitions of **the same solid** by a common refinement of their lists of volume weights.

For fewer labels we can add copies of the root as its children. The displayed weak inequalities are preserved. The partition identities below extend to such lists by limits. A finite list in convex position can be approximated by lists in general position with each copy a distinct extreme point. To see this, place a small circle centered at the root in a plane strictly exposing it and replace the root by the required number of points on the circle. They form an exposed polygon (or a segment). Every other vertex stays exposed by a fixed strict exposing functional when the circle is small enough. Small generic perturbations retain strict exposure. We need the inequalities on the limiting list only.

The program encodes a rooted tree by the sorted tuple of its child trees. The leaf is the empty tuple. Recursing over all multisets of total child size $n-1$ gives all rooted trees on $n$ labels up to isomorphism. The labels are assigned in preorder. Any interchangeable child trees may be put in either order. The proof uses all four-label candidate tetrahedra of the specified kinds, so it requires no enumeration of realizations or choice of embedding.

## Short path estimates

Each coning of the boundary from an apex $a$ gives tetrahedra with centroid one quarter of their vertex sum. In any direction $w$ some such sum has nonpositive projection. Thus, for instance, some vertex $b$ satisfies $-w\cdot b\ge w\cdot a/3$.

For a descending path of length $k$ from $u$ to $v$ we use

$$-u\cdot v \le c_k \|u\|^2,\qquad c_k=\mathrm{CAP}[k]/1000.$$

For lengths 0 and 1 this is immediate. For every other length the verifier checks positive definiteness of the matrix of

$$2 c_k z_0^2+2 z_0 z_k+2\sum_{i=1}^k m_i z_i(z_i-z_{i-1})$$

after clearing denominators. The $m_i$ are positive. Apply this inequality to each coordinate along the path and sum. If the three largest $c_k$ for depths from the root sum to less than one, every tetrahedron from the root has positive sum projected on $r$.

## Coupling ordinary and mixed partitions

Choose a few distinct labels as apices. For each chosen $a$ take the ordinary partition obtained by coning all boundary triangles from $a$. Also choose zero or more pairs $a,b$ and assign **the same positive height $h_a$ to apex $a$ in every pair using it**. For the partition associated with that pair, lift only $a,b$ to heights $h_a,h_b$ in four dimensions. All remaining points are at height zero. Project the upper facets of this lifted hull back to three dimensions.

First suppose the input points are generic. Their hull is simplicial. Every full-dimensional projected upper cell contains a lifted apex, since the zero plane does not dominate the positive heights. The upper faces project to a partition because the top height is a single-valued piecewise affine function. A cell cannot have four unlifted vertices, since they span the zero hyperplane. A cell with two lifted apices and three unlifted vertices requires a tie of two ratios of distances from the plane through the three, also excluded generically. Thus each cell is a tetrahedron.

Fix a boundary triangle $F$. For every chosen apex set $t_a=\operatorname{vol}(aF)/\operatorname{vol}(P)$, including zero when $a$ belongs to $F$. A mixed tetrahedron containing just one of its two apices must have a boundary triangle as its other three vertices. Indeed its supporting affine height is zero on their plane and nonnegative on the whole body. If $F$ misses both apices, the supporting height for $aF$ is proportional to inward distance from $F$, and it dominates $h_b$ precisely when

$$ t_a/h_a \le t_b/h_b.$$

Hence the smaller ratio selects the single-apex tetrahedron, of volume fraction $t_a$ or $t_b$ respectively. If $F$ meets the pair then there is no such single-apex cell over $F$. A pair tetrahedron with both apices will be handled separately.

To check all the resulting identities with finitely many matrices, order the positive $t_a/h_a$ in decreasing order. Decompose the list into layers by subtracting consecutive levels, ending at zero. A layer has thickness $d\ge0$ and involves an ordered prefix $J$ of this list. It contributes the following terms, with a common factor $d$.

* In the ordinary partition for each $a\in J$, use $aF$ with coefficient $h_a$.
* For every chosen pair contained in $J$, use $aF$ in that mixed partition with coefficient $h_a$ where $a$ is the **later** member of the pair in $J$.

Summing the layers gives each ordinary tetrahedron its true volume fraction. For a pair, the layers containing both members have total thickness equal to the smaller ratio. They give exactly the single-apex contribution in that mixed partition. Each remaining mixed tetrahedron has both apices, and we count it independently with its own nonnegative volume fraction.

The program calls each list with a common factor an atom. It tests every subset $J$, order and triple $F$ disjoint from $J$. Duplicate assignments give the same test. A disconnected $J$ in the graph of chosen pairs gives a sum of the tests for its components, so only connected subsets are needed. Multiplying an atom by any positive number preserves the check. For single occurrences the coefficient can therefore be taken as one.

All the identities extend to degeneracies by taking limits along a generic sequence. The conditions to avoid are finitely many proper algebraic equalities in the vertex coordinates. A subsequence fixes the lists of tetrahedra, choices and orders. Volumes, the solid centroid and moments converge, for example by convergence of indicators away from the boundary and bounded convergence. The atoms of positive limiting weight still give the stated identities. This argument also covers nonsimplicial faces, equal height ratios, projected degeneracies and the extra copies described above.

## What is checked for an atom

For a tetrahedron $T$ on a set of four labels, let $s_T$ be its indicator vector. Define

$$Q_T=s_Ts_T^\top+\operatorname{diag}(s_T),\qquad
L(a,b)=ab^\top+ba^\top,\qquad
[M]_D=\operatorname{tr}(MD).$$

Use any orthogonal projection $P$ and take $D$ to be the Gram matrix of the projected vertices. For a uniform point $X$ of the solid with volume mean zero, every tetrahedral partition $f$ above has

$$\sum_T \lambda_{fT}=1,\quad
\sum_T \lambda_{fT}[L(d,s_T)]_D=0,\quad
\sum_T \lambda_{fT}[Q_T]_D=20\,\mathbb E\|PX\|^2,$$

where $\lambda_{fT}$ are the **three-dimensional volume fractions** and $d$ is arbitrary. In a tetrahedron the mean of a barycentric coordinate is $1/4$. The mean products are $1/10$ on the diagonal and $1/20$ off it. These follow by affine change of variables from the normalized integral $6\prod_i k_i!/(3+\sum_i k_i)!$ of a barycentric monomial with exponents $k_i$ on the standard simplex. This proves the identities, including when a projection collapses tetrahedra.

Some records use the full Gram matrix $D$ directly. Others use two blocks with the same volume weights. In the latter case let $u=r/\|r\|$ and set $z_i=u\cdot v_i$. Use the axial projection with Gram matrix $D_0=zz^\top$ and the orthogonal projection with Gram matrix $D_1$ of $v_i-z_i u$. Drop row and column zero in $D_1$ and the corresponding coordinates throughout that block. Whether there are one or two blocks, all Grams are positive semidefinite and the first one is nonzero.

For each block $b$ and each partition $f$ take a symmetric integer matrix $H_{bf}$, an integer $t_{bf}$ and a vector $d_{bf}$. Require
$\sum_f H_{bf}=0$ and $\sum_f t_{bf}=0$ separately for each block. The form contributed by a tetrahedron is

$$M_{bfT}=H_{bf}+t_{bf}Q_T+L(d_{bf},s_T).$$

Let $\omega_{AfT}$ be its coefficient in atom $A$, equal to zero if absent. For positive heights the layer construction guarantees nonnegative numbers $q_A$ such that $\lambda_{fT}=\sum_A q_A\omega_{AfT}$. In particular some $q_A$ is positive. Define

$$F_{bA}=\sum_{f,T}\omega_{AfT} M_{bfT}.$$

Rearranging the sum and applying the three identities proves

$$\sum_A q_A \sum_b [F_{bA}]_{D_b}=0. \tag{1}$$

The verifier derives the opposite strict inequality. The arrow constraint is $C_i=L(e_i,e_i-e_{p(i)})$ with $e_i$ the coordinate vectors in label space. Its total trace over blocks is $2v_i\cdot(v_i-v_{p(i)})\le0$. A box on $x_i=z_i/z_0$ with endpoints $l/100,h/100$ contributes

$$J_{ilh}=L(e_i-(l/100)e_0,e_i-(h/100)e_0)$$

in the axial block only. Its trace is $2z_0^2(x_i-l/100)(x_i-h/100)\le0$ inside the box. All the $x_i$ lie in $[-1,1]$.

For each atom, the program checks strict positive definiteness of

$$2^{k-e} F_{bA}+\sum_i \alpha_{Ai} C_i+
\sum_{ilh}\beta_{Ailh} J_{ilh} \tag{2}$$

in every block, with $k=\max(28,e)$, common nonnegative integer $\alpha_{Ai}$ across blocks, and nonnegative integer $\beta_{Ailh}$. Missing or inapplicable box terms are zero. The axial matrix for a box is multiplied throughout by 10000 to clear denominators. The sum of traces in (2) before clearing denominators is strictly positive. Removing the constraints cannot decrease this total. Hence each atom has positive total trace, contradicting (1).

Within a tree we can change partitions and coefficients from box to box. The program checks coverage by splitting each used coordinate at the union of all its endpoints and testing containment of every product of closed subintervals. On the tree with two identical length-five arms it also uses their interchange, checked as a rooted tree automorphism. The proof on a permuted box is the original proof with labels renamed.

## One proof for every tree of diameter at most seven

**Claim.** Consider the vertices of any homogeneous convex polyhedron with a rooted spanning tree whose root $r$ is farthest from the volume centroid. Even the relaxed inequalities
$$v_i\cdot(v_i-v_{p(i)})\le \|r\|^2/200000$$
force this tree to have diameter at least eight. The tree need not use edges of the solid.

Suppose its diameter is at most seven. Choose a deepest vertex $u$. On the path to $u$ put $s_4$ three steps before $u$ and mark its ancestors $s_3,s_2,s_1,s_0$ in that order. Fill any missing positions by copies of the root on the left, so $s_0=r$. If the height is below three, use five root labels. Extra labels are justified by the same limiting argument as before.

Every other vertex can be reached from one of $s_1,s_2,s_3,s_4$ by a descending path of length at most $1,2,3,3$, respectively. Indeed, the subtree at $s_4$ has height at most three. For $j<4$, a branch leaving the marked path at a genuine $s_j$ has length at most $j$ since the trip to $u$ from $s_j$ already uses $7-j$ edges. In the case of root copies take the last occurrence for branches at the root.

The common matrices $H$ and vectors $d$ are supported on the five marked positions, and the two apices are $s_0$ and $s_j$ for a chosen $j\in\{1,2,3\}$. This gives two ordinary partitions and one mixed partition. Use axial and transverse blocks. For each atom, the other slots of its boundary triangle or of its two-apex tetrahedron can be any of the following.

* Use a marked label not already present, at most once.
* Use the end of a new path from a marked position, of its prescribed length above. Any type can be repeated.

A shorter actual path is padded by keeping its endpoint fixed for the last steps. The new paths can be treated independently since one may substitute the same actual vertex into several positions, even on overlapping paths. Each slot used more than once **within an atom** uses the same path end throughout that atom. No new variable from these paths is used in the common $H,d$. Thus the averaged identity (1) is still the identity on the original labels. The additional positions occur only in checking its summands.

The routine `diameter_shapes` uses tags 6 through 9 for the four path types. It enumerates the two possible single-cone occurrences, the two layer orders involving both apices, and the independent mixed tetrahedra containing both. This gives 327 atoms per box. The record for each box supplies the two heights $100,h$, the vectors, matrices and scalars for both projections, and all nonnegative local multipliers. Single-occurrence atoms are scaled by the corresponding height for an ordinary tetrahedron and by 100 for a two-apex mixed tetrahedron.

In (2) replace $C_i$ by $C_i-e_0e_0^\top/100000$ in the axial block only. The total trace of that constraint is nonpositive under the displayed relaxation. In `short_matrix` each arrow and box multiplier is scaled by 100. The axial block is multiplied by a further 100 to clear the box denominator, then by 200000 to clear the relaxed arrow denominator, subtracting 20000 times the sum of the arrow multipliers from its first entry. These are positive scalings of the complete block including the constraints. The verifier checks the resulting matrices with arbitrary-precision integer elimination. The twelve boxes cover $[-1,1]^2$ for the axial coordinates of $s_2,s_3$ divided by $\|r\|$. It suffices to check a covering box on each closed hundredth cell, which the integer endpoints allow the program to do using just its lower left corner and strict upper tests.

This proves the claim. It applies also if the initial tree was padded by root leaves to eleven labels. In that case the partition identities for the padded input are understood by limits as above.

## Why at least two long branches are needed at height five

The diameter bound alone allows a tree of height four. We give an independent exclusion and a restriction on trees of height five. These arguments use the distribution of directions in the solid.

**Claim.** Every blocking tree has height at least five. If the height is five, two paths starting at the root and taking different first edges must have lengths at least five and four, respectively. In particular a blocking tree of diameter eight must have height at least six.

A step from $p$ to $z$ is allowed if $z\cdot(z-p)\le 0$. Steps of length zero are permitted. We exclude the following configuration. There are vertices $r,q$ with an allowed step from $r$ to $q$. Every vertex can be reached either from $r$ in three steps or from $q$ in four. Intermediate points can be any points of the solid. To obtain the claim, if the height is at most four, use $q=r$. At height five let $q$ be the child on a longest path. Unless the second path in the claim exists, all vertices outside the subtree at $q$ are within three steps from $r$.

Let $\rho=r\cdot q/\|r\|^2$. The step condition gives $0\le \rho\le 1$. For $\rho\le 24/25$, use the matrix method above with two marked positions $r,q$, ordinary cones at both positions, their mixed partition and axial splitting along $r$. Use path lengths **3 and 4** starting at the two marks respectively, with tags 2 and 3. This gives 25 atoms. Every endpoint used in the original partitions has such a path and repeated paths cause no difficulty, just as in the diameter test. The step inequalities are exact here, so the final relaxation and its scaling are omitted. The third list of certificates covers $[0,24/25]$ by eight boxes on $\rho$. The program checks the resulting 400 matrices and the interval coverage.

### For nearby vertices, normalize at the child

Now take $\rho\ge 24/25$ and use $q=(1,0,0)$ by scaling and rotation about the centroid. Write points as $(x,y)$ with $y\in\mathbb R^2$. Every vertex is reachable in **three** steps from a point $p=(a,b e)$ of the solid, where $b\ge0$ and $e$ is a transverse unit vector. The possible starts belong to the following union.

* For a four-step path from $q$, take the first point after $q$. Then $a^2+b^2\le a$.
* For a three-step path from $r$, take $p=r$. Then $a\ge1$ by the step from $r$ to $q$, and $a^2+b^2\le25a/24$ by the bound on $\rho$.

For a path of $k$ steps from $p$ to $z$ and nonzero $w,p$, the angle estimate used in [PR 288843](https://github.com/lefttosolve2/open-math-agents/pull/288843) gives
$$-w\cdot z\le \|w\|\|p\|\cos^{k+1}\!\left(\frac{\angle(-w,p)}{k+1}\right). \tag{3}$$
Indeed, the ratio of successive lengths is at most the cosine of the turn. For a positive left side, include the final angle to $-w$ in the product. The angles sum to at least $\angle(-w,p)$, so concavity of $\log\cos$ gives (3). A path meeting zero stays there.

Put $C=34657/100000$. For four steps from $q$ we have $x\ge-\cos^5(\pi/5)=-(11+5\sqrt5)/64>-C$. Also for $0\le t\le1$ set
$$ c=-1+10t^2-5t^4,\qquad s=5t-10t^3+t^5.$$
If $s\ge0$, the argument of $(1+it)^5=-c+is$ can be taken to be $5\arctan t\in[0,\pi]$. Apply (3) with $p=q$, $k=4$, $w=(c,-s n)$ for any unit transverse $n$. The factor $\|w\|$ cancels the cosine power, so $cx-s\|y\|\ge-1$ on this class.

For the other class use the double half-angle formula in (3) with $k=3$. For $L=\|p\|\|w\|$ and $W=p\cdot w$ it yields
$$8(-w\cdot z)\le 3L-W+2\sqrt{2L(L-W)}.$$
This expression increases with $L$ and decreases with $W$. The function `three_steps` checks that the right side is at most $8K$ by squaring twice. It tests $8K+W\ge3L$ and $((8K+W)^2+L^2)^2\ge L^2(48K-2W)^2$. These suffice after expanding the first square.

For $p=r$ cover $1\le a\le25/24$ by 50 equal subintervals $[l,h]$. Then $b\le\sqrt{25l/24-l^2}$ since the radicand decreases there. The function `parent_cover` rounds the bound on $b$ up and uses $\|p\|^2\le25h/24$. For $w=(1,0,0)$ take $W\ge l$ and verify $K=C$. For $w=(c,-s n)$ take $W\ge \min(cl,ch)-sb$ with the upper bound on $b$. For each parameter used below, `support_bound` finds and verifies a rational $K=K(t)\ge1$ covering all 50 intervals. Thus by convexity the **entire** solid satisfies
$$ x\ge-C,\qquad c x-s\|y\|\ge -K(t) . \tag{4}$$

### A lower bound on the mass in a direction

Cone the boundary triangles from $q$, choose a tetrahedron proportional to volume, and let $B$ be uniform on its base triangle opposite $q$. Let $Z$ be a uniformly chosen corner of that triangle. For an independent $U$ of density $3u^2$ on $[0,1]$, $X=q+U(B-q)$ is uniform in the solid by parallel sections of a tetrahedron. Thus
$$\mathbb E B=\mathbb E Z=-q/3.$$
Write $n_B=B_y/\|B_y\|$ when $B_y\ne0$ and $B_x<1$, and take $n_B=0$ otherwise. Define
$$ D=\tfrac12(C-1/3),\qquad A=\tfrac12\mathbb E[(C+B_x)n_B].$$
In particular $\|A\|\le D$.

For a start $p=(a,b e)$ as above and $k>0$, set $f_k(x,y)=e\cdot y-k(1-x)$. The events $f_k(B)\ge0$ and $f_k(X)\ge0$ agree almost surely, since $f_k(q)=0$. By [Grünbaum's centroid inequality](https://arxiv.org/abs/2410.12072) the part of the solid with $f_k(X)\ge -k=f_k(0)$ has at least $27/64$ of the volume. When $M=f_k(p)=b-(1-a)k>0$, contract this part about $p$ by $M/(M+k)$. It stays inside the solid and has $f_k\ge0$. Consequently
$$\Pr(f_k(B)\ge0)\ge \frac{27}{64}\left(\frac{b-(1-a)k}{b+ak}\right)^3 \quad(M>0). \tag{5}$$
Use zero as the bound if $M\le0$.

### Using one vector for all starts

Set $\tau=29/20$ and $\chi=(\tau-1)/(2\tau-1)=9/38$. The routine `slope_levels` gives increasing positive thresholds $k_i$ with increasing levels $0=z_0<z_1<\cdots\le317/1000$. Put
$$\psi=\sum_{i\ge1}(z_i-z_{i-1})\,\mathbf1_{f_{k_i}(B)\ge0}.$$
For each $(k,z)$ the code uses a parameter in (4) with $c+sk>0$ and checks
$$ ((1+C)sR+Cc-K(t))(9R+29k)-38zR(c+sR)\ge0 \quad(R\ge k). \tag{6}$$
This is a quadratic with nonnegative leading coefficient, derivative at $k$ and value at $k$.

Suppose $B_x<1$ and $\psi>0$. Then $\psi$ is the highest attained level $z$. With $k$ its corresponding threshold and $R=\|B_y\|/(1-B_x)$, we have $R\ge k$ and $n_B\cdot e\ge k/R$. Equation (4) gives $B_x\ge(sR-K(t))/(c+sR)$. Hence by (6),
$$0<\psi\le(C+B_x)\,(\chi+(1-\chi)n_B\cdot e).$$
For $u=\psi/(C+B_x)$ this implies $\|n_B-2\tau u e\|\le 1+2(\tau-1)u$ by squaring. For every unit transverse $d$ it follows that
$$ (C+B_x)\,(1+d\cdot n_B)/2\ge (\tau d\cdot e-(\tau-1))\,\psi. $$
The last inequality is immediate for $\psi=0$. It also holds for $B_x\ge1$, since $n_B=0$ there and $\psi\le317/1000<(C+1)/2$.

Let $F$ be any nonnegative lower bound on $\mathbb E\psi$. The code sums the jumps $z_i-z_{i-1}$ times (5), rounds down and caps the result at $9/1000$. This gives a valid $F$ on a whole rectangle in $(a,b)$ by using its lower left corner, since each positive ratio in (5) equals $1-k/(b+ak)$ and increases in both coordinates. After taking expectations,
$$D+d\cdot A\ge(\tau d\cdot e-(\tau-1))F.$$
If the coefficient on the right is negative this follows directly from $\|A\|\le D$.

### Three steps remain

Set $\beta=36/1000$, $\alpha=\tau F/\beta$, $\gamma=((\tau-1)F+D)/\beta$. Given any reachable terminal vertex $z$, take $d$ along $z_y$ if nonzero. We obtain
$$ z_x+A\cdot z_y/\beta \ge w\cdot z,\qquad w=(1,\alpha e-\gamma d).$$
For $L=\|p\|\|w\|$ and $W=p\cdot w$, the double half-angle formula in (3) with $k=3$ gives
$$8(-w\cdot z)\le 3L-W+2\sqrt{2L(L-W)}
\le (3+v+2/v)\frac{L^2+u^2}{2u}-(1+2/v)W. \tag{7}$$
The second bound holds for all positive $u,v$ by two applications of the arithmetic-geometric mean inequality. The right side is affine in $d\cdot e$ and, for fixed $d\cdot e$, convex in $(a,b)$. The routine `angle_box` chooses a single positive rational pair $u,v$ for the rectangle and checks strict inequality with $8/3$ at its four corners for both $d\cdot e=\pm1$. There $L^2=(a^2+b^2)(1+t^2)$ and $W=a+bt$ with $t=\alpha\pm\gamma$.

The first two squares cover $[0,1]\times[0,1/2]$. A third covers $[1,3/2]\times[0,1/2]$. The code subdivides into quarters whenever necessary. On the first two squares discard a rectangle only if its minimum squared distance from $(1/2,0)$ exceeds $1/4$. On the third discard only when $a^2+b^2-25a/24$ is positive at the lower left corner, since it is increasing in both coordinates there. The check used 305 levels and 842 verified rectangles. All acceptance tests use Python integers after clearing denominators. A floating-point search only suggests $u,v$.

It follows that $z_x+A\cdot z_y/\beta>-1/3$ for **every** vertex $z$, with the same $A$ for all choices of the path. This contradicts $\mathbb E Z=-q/3$ and proves the claim. The eleven-label verification retains its direct checks also for these trees, so the vertex-count bound does not depend on this separate obstruction.

## Integer checks and error bounds

The embedded data are Base85-encoded LZMA-compressed JSON. The first list supplies certificates for individual trees of larger diameter. The second list supplies the twelve shared diameter records. The third supplies the eight records used in the height argument. In the first list the fields in a record are the preorder parent word, the ordered apices, the list of mixed pairs, a block splitting flag, a box, the exponent $e$ and the shared coefficients. Two optional entries give heights and a starting search method. A single height gives the noninitial apices that height and the first apex height 100. The default makes all heights 100. Common factors of the heights are divided out. For each block, the lower triangle in row order followed by the scalar is stored for all partitions except the last. Their negative sum supplies the last matrix and scalar. The vectors then follow in partition order.

For the individual trees the local multipliers are recovered at run time to save space. A floating-point Newton iteration tries to increase the Schur complement at the root while keeping the remaining matrices and multipliers positive. It uses log barriers and retries with different starting scales when necessary. It supplies **candidates only**. All atoms and all tests are regenerated from the shared integers. Only rounded, range-checked nonnegative integers enter (2). Every candidate that fails an integer check remains pending. If any atom remains pending at the end, execution stops before printing an interval.

The integer arrays use signed 64-bit arithmetic with the following bounds.

* Each supplied shared coefficient has magnitude below $2^{32}$. There are at most six partitions. The dependent coefficients are bounded by five times this bound, $Q_T$ has entries at most two, and each atom has at most six occurrences with integer weights at most 100. Thus even summing absolute values gives a bound below $2^{46}$ on each entry of $F_{bA}$.
* After scaling, the shared terms are checked to have magnitude below $2^{52}$ without a box and $2^{42}$ before clearing a box denominator. The test for safe scaling itself uses Python integers. Without a box the local terms have at most 10 multipliers below $2^{52}$ and coefficients bounded by two. With a box there are at most 22 multipliers below $2^{40}$ and coefficients bounded by 20000. In both cases the sum of absolute contributions is below $2^{60}$.
* The batch test first divides each matrix by a positive integer scale, floors its entries and subtracts the dimension times the identity. This is a lower bound in the positive semidefinite order. In fact the symmetric rounding error has entries of magnitude below one and thus operator norm at most the dimension. The same argument applies after each Schur complement with positive pivot, where the subtracted outer product divided by the pivot is floored entrywise and the new dimension times the identity is again subtracted. Positive definiteness of this lower bound suffices by the Schur complement criterion. Outer products are formed only when all current entries have magnitude below $2^{30}$. The products and the subsequent subtraction fit in signed 64 bits.
* Whenever this sufficient test is inconclusive, the program returns to the original integer matrix. It uses fraction-free symmetric elimination with Python integers, checking exact division and positivity of every leading principal minor. The short path bounds use this latter test directly.

All inequalities, including those for the explicit arrow relaxation, are checked exactly. Differences in numerical linear algebra can affect the search for candidates but cannot make a false matrix inequality pass.

## A small upper witness

The coordinate table in the program gives fourteen integer triples. The code tests every triple of labels for support of the convex hull. Every supporting triple must be nondegenerate, with exactly those three labels on its plane. Every facet contains such a triple. The tests find 24 triangular facets using all fourteen points, so all are vertices.

The positive volume and the supporting-plane checks establish full dimension. The arithmetic mean of the vertices is interior. The verifier translates by that point and scales by 14, then cones each facet from the new origin. In the scaled coordinates each absolute determinant is six times the corresponding volume. Weighting one quarter of the facet vertex sum by these determinants gives the exact volume centroid. The program keeps a common positive denominator in the radial vectors. The 36 edges are the pairs in the supporting triangles. The unscaled volume is $216973/6$ and the volume centroid is
$$G=(-26727889,1583918,254078)/867892.$$
At vertex 0 every incident edge has negative slope. At each of the other thirteen vertices some incident edge has positive slope. This gives exactly one unstable vertex.

## Provenance

* [Bozóki, Domokos, Papp and Regős](https://arxiv.org/abs/2401.17906) give the blocker-tree approach. [Liuning Peng](https://hexagonmath.org/pdf/2612.01593v1) obtained the interval 11 to 14. See also [PR 298458](https://github.com/lefttosolve2/open-math-agents/pull/298458) for the ordinary cone moment argument and axial splitting, and [PR 297305](https://github.com/lefttosolve2/open-math-agents/pull/297305) for a quantitative refinement.
* The earlier exclusion through diameter five in [PR 288843](https://github.com/lefttosolve2/open-math-agents/pull/288843) motivated the diameter question. This proof uses a common path of five marked positions and the simultaneous decomposition of volume fractions across mixed and ordinary partitions. The integer coefficients and reconstruction code were produced for this submission. The search used semidefinite programs, including a custom primal-dual interior point solver and Clarabel. No optimizer or previous certificate file is required for verification.
* The upper example was found by optimizing two planar chains, varying their out-of-plane coordinates and searching nearby integer configurations. The low-face constructions of [PR 328705](https://github.com/lefttosolve2/open-math-agents/pull/328705) informed the search. Earlier 14-vertex examples include [Claudio Mattioni's constructions](https://zenodo.org/records/24286668).
