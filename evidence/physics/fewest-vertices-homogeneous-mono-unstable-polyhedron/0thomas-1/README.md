# Twelve vertices are necessary for a homogeneous mono-unstable polyhedron

The enclosed computation gives

$$12\le V_U\le 14.$$

It excludes all solids on at most eleven vertices and exhibits a fourteen-vertex solid with small integer coordinates. The exact minimum remains open here. For the separate face question, $3V\le 2E$ and Euler's formula imply $V\le 2F-4$. Hence at least eight faces are required, and any eight-face example would have exactly twelve vertices, all of degree three. [PR 328705](https://github.com/lefttosolve2/open-math-agents/pull/328705) supplies an eleven-face example.

The main step beyond the earlier lower bound of eleven is to **couple the tetrahedron volumes in different partitions**. For a pair of apices, a four-dimensional lifting selects between their two cones on each boundary triangle. Ordering the resulting heights lets us test all the required moment identities together without assuming independent choices of volumes.

The geometric part of the proof gives results with **no limit on the number of vertices**. Every tree of blocking arrows leading to a farthest vertex contains a path of at least **nine edges**. Even with the small errors in the arrows specified below it must contain an eight-edge path. The height is at least five for exact arrows. At height five at least **three different branches** from the root must each reach depth five. Thus height five requires at least sixteen vertices. At heights six through eight the diameter is at least ten. At diameter nine the root must be an endpoint of a longest path, and its distance from the centroid must exceed $\sqrt{5}/2$ times that of every other vertex. The angle subtended at the centroid by the two farthest vertices has tangent greater than $9/50$.

Among examples with **at most fifteen vertices**, the minimum height is **exactly six**. The second witness below attains it. Among examples with any nonidentity rotation symmetry the minimum height is also six, attained by the third witness on fifteen vertices.

Run `python3 -I run.py` with NumPy as specified in the [verification contract](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron/agent.txt). A failed check stops execution. The last line is an interval with exact endpoints.

| Exclusion method | Rooted trees | Matrix certificates |
| --- | ---: | ---: |
| Diameter at most seven | 1,620 | 12 shared |
| Diameter eight, directional bounds | 173 | 0 |
| Height five, diameter nine or ten | 9 | 0 |
| Height six, diameter nine | 9 | 0 |
| Height seven, diameter nine | 9 | 0 |
| Height eight, diameter nine | 9 | 0 |
| Axial and transverse Gram matrices, with coordinate bounds | 13 | 58 |
| Total | 1,842 | 70 |

The diameter and height results leave just 13 trees requiring individual certificates. Including the independent check with errors in the arrows, the program tests 74,732 groups of tetrahedra and checks 149,464 matrices for positive definiteness. The proof below explains how these finite tests cover arbitrary face shapes and all possible volume weights.

## Why the tree check suffices

Translate the volume centroid to zero and write the vertex vectors as $v_i$. The centroid is interior, since a supporting plane would give a strictly positive mean displacement towards the interior. On a segment from $v_i$ to $v_j$ the squared distance changes by

$$2t\,v_i\cdot(v_j-v_i)+t^2\|v_i-v_j\|^2.$$

Thus a vertex which is not a local maximum admits a parent $p(i)$ with $v_i\cdot(v_i-v_{p(i)})\le 0$. This includes the case of zero initial slope. Strict negativity of the slope on all incident edges implies strict local maximality since the edge directions generate the tangent cone. A point inside a boundary segment cannot be a local maximum by strict convexity along that segment.

With just one maximum, the parent edges form a tree rooted at it. Indeed

$$\|v_{p(i)}\|^2\ge\|v_i\|^2+\|v_i-v_{p(i)}\|^2.$$

Write $r=v_0$ for the root. All lengths are at most $\|r\|$. We use the [rooted tree reduction](https://arxiv.org/abs/2401.17906) and [Liuning Peng's cone moment certificates](https://hexagonmath.org/pdf/2612.01593v1). The extra condition here couples different partitions of **the same solid** by a common refinement of their lists of volume weights.

For fewer labels we can add copies of the root as its children. The displayed weak inequalities are preserved. The partition identities below extend to such lists by limits. A finite list in convex position can be approximated by lists in general position with each copy a distinct extreme point. To see this, place a small circle centered at the root in a plane strictly exposing it and replace the root by the required number of points on the circle. They form an exposed polygon (or a segment). Every other vertex stays exposed by a fixed strict exposing functional when the circle is small enough. Small generic perturbations retain strict exposure. We need the inequalities on the limiting list only.

The program encodes a rooted tree by the sorted tuple of its child trees. The leaf is the empty tuple. Recursing over all multisets of total child size $n-1$ gives all rooted trees on $n$ labels up to isomorphism. The labels are assigned in preorder. Any interchangeable child trees may be put in either order. The proof uses all four-label candidate tetrahedra of the specified kinds, so it requires no enumeration of realizations or choice of embedding.

Each coning of the boundary from an apex $a$ gives tetrahedra with centroid one quarter of their vertex sum. In any direction $w$ some such sum has nonpositive projection. Thus, for instance, some vertex $b$ satisfies $-w\cdot b\ge w\cdot a/3$.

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

Within a tree we can change partitions and coefficients from box to box. The program checks coverage by splitting each used coordinate at the union of all its endpoints and testing containment of every product of closed subintervals.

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

## Height and the two longest branches

Here is a second argument independent of the vertex count. All arrows in this part are exact. A step from $p$ to $z$ means $z\cdot(z-p)\le0$. A step may keep the point fixed. We normalize $r=(1,0,0)$ and write $(x,y)$ with $y\in\mathbb R^2$.

**Claim 1.** There cannot be two vertices $r,q$ (possibly equal) with an allowed step from $r$ to $q$ such that every vertex is reachable in four steps from one of them. Intermediate points must belong to the solid. Thus the height of every blocking tree is at least five. At height five, two paths of length five must start with different children of the root. The diameter is then ten.

In fact for height at most four use $q=r$. At height five choose $q$ to be the first child on a longest path. Unless there is another such path outside that subtree, every remaining vertex is within four steps from $r$.

**Claim 2.** Any nonidentity rotational symmetry of the solid forces height at least six. This bound is attained. More generally, suppose that for each $0\le a<1$ with a nonempty section, its largest transverse radius is $B>0$. We require, only for sections with positive radius, that the directions $e$ of points $(a,b e)$ with $b\ge 0.98 B$ have zero in their convex hull. Then the same lower bound holds.

Indeed, a rotation fixes the centroid and the unique unstable vertex. The orbit of any point attaining the section maximum satisfies the stated condition.

### The slope integral

The proof uses an estimate on volume in a family of directions. We give its derivation because the weights, including those from the third dimension, matter here.

Use $X=x$ or a shear $X=x+\lambda e\cdot y$ for a unit vector $e$ in the transverse plane. In either case the mean of $X$ is zero and its value at $r$ is one. On $X<1$ set

$$T=1-X,\qquad \omega=y/T,\qquad u=e\cdot\omega.$$

Use $T(\omega)$ for the largest $T$ in the solid on this ray from $r$. The available slopes form a convex domain and $1/T(\omega)$ is convex. In fact the transformation $(X,y)\mapsto(y/(1-X),1/(1-X))$ carries the part of the solid with $X<1$ to the epigraph of this function. Convexity follows by taking segment combinations weighted proportionally to $1-X$ on the original segment. Boundaries of measure zero may be ignored.

The Jacobian for $(T,\omega)\mapsto(1-T,T\omega)$ is $T^2$ in absolute value. Integrating $(1-T)T^2$ along a ray gives $F(T(\omega))/12$, where

$$F(T)=T^3(4-3T).$$

Any region with $X\ge1$ has nonnegative contribution to the first moment. Thus a strictly positive integral of $F$ over the slope domain is impossible.

Fix a point of the solid with $X=a$, $e\cdot y=b$, $0\le a<1$ and $b>0$. Call its slope $P$. Write
$$d=1-a,\qquad U=b/d=e\cdot P,\qquad c=1+a/3.$$
In particular $T(P)\ge d$ and $F(c)=d c^3$.

Use nonincreasing upper bounds $M_+(s),M_-(s)$ on $T(\omega)$ for $u=s$ and $u=-s$, respectively, for $s\ge0$. They may be increased to at least one. Define the two nonnegative functions

$$D_+(s)=[F(c)-F(M_+(s))]_+,\qquad D_-(s)=[-F(M_-(s))]_+.$$

Here $[x]_+=\max(x,0)$. We use bounds for which $D_+$ vanishes on $[U,\infty)$. Put
$$A=\int_0^\infty(D_++D_-)\,ds,\qquad B=\int_0^\infty s(D_+-D_-)\,ds.$$

**Integral test.** If
$$J=\frac{b c^3}{2}-A+\frac{d}{b}B>0, \tag{3}$$
then the integral of $F$ is strictly positive. For a convex portion of the slope domain containing $P$ and lying in $u\ge0$, the same result holds on that portion with $D_-$ set to zero, provided it has positive area.

To prove this, use polar integration **in the two-dimensional slope domain** about $P$. On a ray in that domain with $u$ decreasing, use $t=U-u$ as the outward parameter. Area on that ray has weight proportional to $t\,dt$. Other rays have $u\ge U$, hence $T\le c<4/3$ and positive $F$.

Along the decreasing ray the part with $T\ge c$ is an interval by convexity of $1/T$. Outside it $F$ is positive. We first show that on the initial segment to the first encounter with $T=c$, when needed, the weighted mean of $F$ is at least $F(c)$.

Indeed, write $\tau=1/T$. On such an initial segment $\tau$ decreases convexly from at most $1/d$ to $1/c$. For $1/c<z<1/d$ write $L(z)$ for the length in $t$ with $\tau\ge z$. This inverse function, extended by zero, is convex and decreasing. Convexity follows directly by applying convexity of $\tau$ at the two inverse images. Thus $L(z)/(1/d-z)$ is nonincreasing. With $g(z)=F(1/z)$, integration first in $t$ gives the excess over the proposed lower bound as

$$\int t\,(g(\tau(t))-g(1/c))\,dt
=\tfrac12\int_{1/c}^{1/d} g'(z)L(z)^2\,dz.$$

Here $g'(z)=12(1-z)/z^5$. Direct integration using $3c+d=4$ gives
$$\int_{1/c}^{1/d} g'(z)(1/d-z)^2\,dz=0.$$
The derivative changes sign from positive to negative at one, so multiplying by the nonincreasing squared ratio preserves nonnegativity. The case $a=0$ needs no initial estimate since $T(P)\ge1=c$.

We may therefore use $F(c)$ on the initial segment in the integrated bound. On $T\ge c$ the function $F$ is decreasing in $T$, so up to the last encounter with that interval we can use $F(c)-D_+(u)$ for $u\ge0$ and $-D_-(-u)$ for $u<0$. These bounds are at most $F(c)$ also on the initial segment. The integral of these bounds with weight $(1-u/U)$ from $-\infty$ to $U$ is exactly (3). For the restricted version start at zero. Truncating at any smaller positive ray length preserves strict positivity. This follows because the negative-side bound is nonpositive and $F(c)-D_+(u)$ is nondecreasing on the positive side and positive near $U$. The remaining part of any such ray after the last encounter has positive $F$. Rays never meeting $T\ge c$ also have positive $F$. This proves the integral test.

For Claim 2, take a finite set of directions from the section in its hypothesis whose convex hull contains zero. Divide the slope domain into sectors according to which $e\cdot\omega$ is largest, one for each such direction. Ties take up zero area. Each sector is convex, lies in $u\ge0$ for its own $e$, and contains the corresponding $P$, since here $X=x$ and $y=b e$. One can apply the restricted integral test in each sector. This explains why a bound on $b$ derived with $D_-=0$ gives a bound on the section maximum after division by $0.98$.

### Applying the test without a shear

For a path of $k$ steps from $p$ to $z$, with nonzero $p,w$, one has
$$w\cdot z\le \|w\|\|p\|\cos^{k+1}\!\left(\frac{\angle(w,p)}{k+1}\right). \tag{4}$$
In a step the ratio of lengths is at most the cosine of the turn. For a positive left side include the final angle to $w$. The sum of the angles is at least $\angle(w,p)$, so concavity of $\log\cos$ gives (4), as in [PR 288843](https://github.com/lefttosolve2/open-math-agents/pull/288843). A path meeting zero stays there. With five steps from $r$ this gives $x\ge-27/64$ throughout the solid. Thus all necessary axial positions are in $[-1/2,1]$.

Write $q=(x_q,y_q)$ and $b_q=\|y_q\|$. For Claim 1 the possible pairs $(x_q,b_q)$ lie in the closed upper half of the disk
$$x_q^2+b_q^2\le x_q.$$
The third list in the data subdivides $[0,1]\times[0,1/2]$ into boxes by starting with fifty axial intervals. The code checks every split and uses the disk inequality to discard or tighten each leaf, rounding outward. There are 486 nonempty leaves. On 118 of them the following iteration suffices. For Claim 2 we use the same iteration, starting only at $r$, allowing five steps and using the section hypothesis.

For integer normals $(i,j)$, $j\ge0$, use upper bounds $h(i,j)$ for $i x + j\|y\|$. A step from $v$ lands in the ball of center $v/2$ and radius $\|v\|/2$. Consequently, from a position $(x,y)$, writing $b=\|y\|$, a bound for the next support is
$$\tfrac12\big(i x+j b+\sqrt{i^2+j^2}\sqrt{x^2+b^2}\big). \tag{5}$$
Use (5) for the first step from $r$ and, for Claim 1, from the entire box for $q$. Use the largest of the bounds. For each further step divide $[-1/2,1]$ into slabs of length $1/L$. Drop slabs outside the axial bounds. Bound $b$ in each remaining slab using all inequalities with $j>0$, any previous section bound and $b\le1$. Drop a slab if its upper bound for $b$ is negative. The expression (5) increases with $b$ and is convex in $x$, so evaluate just the two upper corners of each remaining slab. The resulting bounds hold for every vertex, padding shorter paths by zero steps. As the functions $i x+j\|y\|$ are convex, the final bounds hold on the entire solid.

In particular $h(-N,0)<N/3$ is impossible. Coning from $r$ would give only tetrahedra with strictly positive mean $x$. Otherwise, for each normal $(-i,j)$ with $i>0$ we have

$$T(\omega)\le\frac{h(-i,j)+i}{i+j|u|}.$$

Use the minimum as a common envelope for both signs. The routine `section_bounds` divides $0\le s\le1$ into $M$ cells and uses upper bounds from the left endpoints. It checks that the envelope falls to at most one by the last cell. This gives lower bounds on $F(\max(1,M_\pm(s)))$ by rounding down. Here $M_\pm$ denote the envelopes before the increase to one.

To bound $b$ on an axial interval $l\le a\le h$, use $c_0=1+l/3$, so $c^3\ge c_0^3$ and $F(c)\le F(c_0)$. Round $F(c_0)$ up. Use these rounded values to form upper step functions for the two losses, omitting the second for Claim 2. In (3) the coefficient of each loss is nonpositive over its support once $U$ exceeds the support of the positive-side loss. Thus we can use the integrals $A,B$ of the **upper** loss functions, with the indicated signs. The code uses prefix sums of the values and of the values times $2i+1$ for cell indices $i$ starting at zero. If $k$ is the number of cells before the positive-side loss vanishes, a sufficient test is

$$b>(1-l)k/M,\qquad b^2c_0^3-2bA+2(1-h)B>0. \tag{6}$$

Here $B\ge0$ because both sides use the same envelope. The code verifies the quadratic is nonnegative and nondecreasing at the proposed ceiling. It is then strictly positive above it. This bounds every radius in that slab, with the factor $100/98$ for Claim 2. Use the resulting section bounds in the next iteration of (5). For Claim 1 we can also stop if the allowed transverse radius of $q$ falls below the lower bound in its box.

The normals run around three sides of the square $\max(|i|,j)=N$, $j\ge0$. For Claim 1 the parameters $(N,L,M)$ are $(21,250,720)$ and at most ten iterations are needed. For Claim 2 they are $(36,4000,8000)$ and the check finishes on iteration 43.

### A tilted estimate for the remaining boxes

Use $e=y_q/b_q$, $X=x+(t/40)e\cdot y$ and choose $q$ itself as the point defining $P$. The data give the integer $0\le t\le9$. All 368 boxes tested this way have $b_q>0$ and $0\le X(q)<1$. The argument uses directions in $X<1$ only and permits other points with $X>1$.

For $j=0,\ldots,66$, bound $-X\pm(j/40)e\cdot y$ from above by applying (4) with four steps from either marked position. The code tests $r$ and the four rectangle corners for $q$. To justify the corner test, observe that every step can be written as an orthogonal projection onto a line followed by multiplication by a number in $[0,1]$. Project onto the line through the endpoint and use the step inequality. Conversely, every such operator gives an allowed step. Thus the supremum of a linear functional after four steps, ignoring membership of intermediates in the solid, is a supremum of linear functions of the start. It is convex.

For clarity, let $z=\|w\|\|p\|$ and $v=w\cdot p$ in (4). The right side
$$z\cos^5(\arccos(v/z)/5)$$
increases with either variable separately. For the length derivative, with $\theta=\arccos(v/z)/5$, the derivative at fixed $v$ is $\cos^4\theta\sin(4\theta)/\sin(5\theta)$, with endpoints treated by continuity of the bound. Round $z$ up and use the resulting denominator when rounding $v/z$ up. On $[80902/100000,1]$ the polynomial $16s^5-20s^3+5s$ increases, and the left endpoint exceeds $\cos(\pi/5)=(1+\sqrt5)/4$. The lookup in `four_support` thus gives an upper bound on the required cosine. The polynomial is evaluated by integer arithmetic, with the comparison rounded in the sufficient direction.

Write $h_j$ for the resulting upper bounds for either sign. Then at $u=\pm s$,
$$T(\omega)\le (1+h_j)/(1+js/40).$$
For each sign take the minimum over $j$, increased to at least one, as the nonincreasing envelope. To integrate the losses use cells of width $1/M$ in $[0,1]$, with $M=72$ or $170$. On each cell pick a single $j$ and form upper bounds for the loss at the two endpoints from that same support. Linear interpolation between them is an upper bound **throughout** the cell. Indeed $1/T$ for the chosen bound before clamping is affine, and $g''(z)=12(4z-5)/z^6<0$ for $0<z\le1$. Hence the loss as a function of $z$ is convex, including the positive part and the extension by zero past one. The final support on each side must give zero loss at $s=1$, hence also at all greater $s$. This calculation uses $1-F(T)=(T-1)^2(1+2T+3T^2)$ for $T\ge1$.

Let $l,h$ bound $X(q)$ and $b_0$ be the lower bound for $b_q$ in this box. Again increase $F(c)$ to the rounded-up value at $1+l/3$ and replace $c^3$ in the positive term by $(1+l/3)^3$. As in (6), require $b_0>(1-l)k/M$ using the final cell of nonzero positive-side loss. For endpoint upper bounds $P_i,Q_i$ on cell $i$, the contributions to the two unsigned integrals are
$$\frac{P_i+Q_i}{2M},\qquad \frac{(3i+1)P_i+(3i+2)Q_i}{6M^2}.$$
Combine the integrals with the signs in $A,B$. The signed first moment $B$ of the upper loss functions can now have either sign. In (6) use $1-h$ if $B\ge0$, $1-l$ otherwise. Both the quadratic and its derivative must be strictly positive at $b_0$. This gives the contradiction in (3) and completes the box verification.

### Arithmetic and consequences

Positions, lengths and function values are rounded on a grid with denominator $R=10^7$. Normal lengths in (5) use denominator $10^6$. The cosine table uses denominator $10^5$ for its argument. Square roots use integer upper bounds, including an explicit integer check of any proposed vectorized bound. Divisions with rounding towards positive infinity use $\lfloor(x+y-1)/y\rfloor$ for integers with $y>0$.

For the signed 64-bit arrays in (5), absolute position coordinates are at most $R$, normal coordinates at most 36, and the two norm bounds at most $3R$ and $52\cdot10^6$ respectively. Even the sum of absolute contributions before division is below $3\cdot10^{15}$. Supports in units $1/R$ including normal length are below $120R$. Their sums with normal coordinates times $R$, multiplied by $M\le8000$, are below $2\cdot10^{13}$. Slopes used for the tilted supports have magnitude at most two and the input points have length at most two, giving support bounds below $6R$ after rounding. There $M\le170$ and the arrays for computing support ratios have entries below $10^{13}$. For the loss calculation the code checks $T\le2$ before forming products. The largest product is below $20R^2$, and the weighted endpoint sums are below $10^{15}$. The higher powers, cosine tests, prefix sums and quadratic comparisons use unbounded Python integers.

As a consequence, a rotational symmetry of order $m\ge2$ requires **at least $1+6m$ vertices**. There is no vertex on the rotation axis other than $r$. In fact, a second one could only be at the opposite end of the axial segment, which is at the minimum of $x$ by rotational averaging. A different point in that minimum face would have the axis point in the convex hull of its orbit, contradicting extremality. Thus an opposite axial vertex would be a strict unstable vertex. All nonroot vertices therefore have orbits of size $m$. The shortest step count from $r$ to each vertex using other vertices is invariant under the rotation. Choosing shortest paths gives a tree, so at least six nonzero levels are occupied.

In particular, for nontrivial rotational symmetry the vertex minimum is either 13 or 15 by the examples below. A thirteen-vertex case would have to be a half-turn with a pair at every level through six. One can choose two length-six paths exchanged by the half-turn.

## A nine-edge path is necessary

**Claim 3.** With the exact step inequality, every such tree has diameter at least nine. The vertex count is arbitrary. This strengthens the diameter conclusion above in the case of exact steps.

Suppose the diameter is at most eight. Take a vertex at maximum depth. On the path to it mark its ancestor four steps earlier as $s_4$, then the preceding vertices $s_3,s_2,s_1,s_0$ in order. Pad on the left with copies of the root. If the maximum depth is less than four use the root at all five positions. Then $s_0=r$ and every vertex is accessible from some $s_j$ in at most $j$ steps. Indeed the subtree at $s_4$ has height at most four. The remaining distance to the chosen deepest vertex from a genuine $s_j$ is $8-j$, so a path branching off there has at most $j$ steps. For the root with repeated positions use its last occurrence.

We will use the slope integral three times with **different reference vertices**. At a given stage divide lengths by the length of the reference vertex and align the axis so the reference vertex is $(1,0)$. Every vertex is nonzero since the centroid is interior. Formula (3) and its proof require the reference point to belong to the solid. They allow positive mass beyond $X=1$. At each stage write the next marked point under test as $(a,b e)$ with $b$ nonnegative, choosing $e$ arbitrarily for $b=0$.

For a real $d$ the routine bounds the support of $-x+d\,e\cdot y$. When using $k$ steps from a known position we apply (4). For a range of starting positions in the $(x,e\cdot y)$ plane it suffices to check corners by convexity, as explained for the height test. If only a radius bound is known, set $e\cdot y$ equal to the full radius with the sign of $d$. This maximizes both the dot product and the available norm in (4).

### Stage 1

Use $s_0$ as reference and test $s_1$. All vertices except possibly the reference are within seven steps of $s_1$, since the trip through $s_j$, $j\ge1$, takes at most $(j-1)+j$ steps. The support bound is nonnegative, so it also covers the reference. The possible positions of $s_1$ satisfy $\rho^2=a^2+b^2\le a$.

The first subdivision certifies
$$\rho\ge 3/5,\qquad b\le 1.12\rho^2.$$
Thus **in the frame of $s_1$**, the vertex $s_0$ has axial coordinate $a/\rho^2\ge1$, transverse radius $b/\rho^2\le1.12$ and length at most $5/3$. The formula for the transverse radius follows by using the sine of the angle between the two vertices.

### Stage 2

Use $s_1$ as reference and test $s_3$. There are two steps to this mark. By (4), $a\ge-1/8$ and $b\le 3\sqrt{3}/8<\lfloor 2R/3\rfloor/R$. Also, for $\rho=\sqrt{a^2+b^2}>0$, the cosine bound on the product of the two step ratios gives
$$\rho\le\cos^2\!\left(\tfrac12\arccos(a/\rho)\right),\qquad 2\rho^2-\rho\le a.$$
The code uses the latter inequality to drop a box only when its lower radius is at least $1/4$, where the left side is increasing.

Take the largest of the following supports.

* From $s_0$ use $-1+1.12|d|$.
* From $s_3$ allow five steps, covering also the path through $s_4$.
* From $s_1$ allow three steps, covering the remaining paths through $s_1,s_2$.

In 98 tests the last bound is sharpened. The points under consideration here are within one step of $s_1$ or two steps of $s_2$. If the axial and projected transverse coordinates of $s_2$ are $u,v$, respectively, then
$$0\le u\le1,\qquad \|s_2\|^2\le u,\qquad |v|\le\sqrt{u(1-u)},\qquad bv\ge \rho^2-au.$$
The last inequality is the step to $s_3$. Divide $[0,1]$ into 24 slabs for $u$, rounding endpoints outwards. Bound $\rho^2$ below by the squared distance of the box from zero. Drop a slab if its upper end is below this bound or if the bounds for $v$ do not overlap. For a lower bound on $v$, bound the right side in $bv\ge\rho^2-au$ from below. Divide a nonnegative lower bound by the largest $b$, a negative one by the smallest $b$. If division by zero would be needed, the radius bound alone suffices. For each surviving slab apply (4) for two steps using the upper bounds for the length and dot product separately. One can cap the dot product bound by the length product bound. Combine with the one-step support from $s_1$ and take the smaller of this estimate and the three-step bound.

Write $\xi=a/\rho^2$, $\eta=b/\rho^2$ for the axial coordinate and transverse radius of $s_1$ **in the frame of $s_3$**. With $Y=0.585$, the second subdivision certifies
$$\rho\ge10/13,\qquad \xi\ge0.88,\qquad \eta\le0.50,\qquad \xi+Y\eta\le1+Y^2. \tag{7}$$

### Stage 3

Use $s_3$ as reference and test $s_4$, again in the step disk $a^2+b^2\le a$. Take the maximum of the following supports.

* The axial coordinate of $s_0$ is at least $0.88-1.12(0.50)=0.32$. Indeed, decompose $s_0$ into its projection onto $s_1$ and the perpendicular remainder. In $s_1$ units the projection coefficient is at least one and the remainder has length at most $1.12$. The component of a perpendicular vector along the new axis costs at most the sine of the angle between the two axes. After conversion to $s_3$ units this costs at most $1.12\eta$. The length of $s_0$ in the new units is bounded by $(5/3)1.3<2.17$, so use $-0.32+2.17|d|$.
* From $s_1$ allow one step, starting with axial coordinate between $0.88$ and $1.3$ and radius at most $0.50$.
* From $s_2$ allow two steps. Its axial coordinate $u$ is at least one by the step to $s_3$ and at most $1.3$ by the length bound. Its transverse radius $v$ satisfies $u^2+v^2\le\xi u+\eta v$ by the step from $s_1$. Taking a tangent at $(1,Y)$ and using (7) gives
$$(2-\xi)(u-1)+(2Y-\eta)(v-Y)\le0.$$
Since $2-\xi\ge0.7$ and $0<2Y-\eta\le1.17$, one has $v\le Y-0.55(u-1)$. The upper segment has endpoints $(1,0.585)$ and $(1.3,0.42)$.
* From $s_3$ use three steps, and from $s_4$ use four.

The third subdivision forces $0.94\le a\le1$ and $0\le b\le0.06$. We finish this last range below.

### How the three subdivisions are checked

The fourth list in the data contains three binary subdivisions. The code checks that the children divide the specified coordinate interval at an interior point. At a leaf it intersects the box with the necessary position bounds, rounding outwards. For the step disk it uses the maximum of $a(1-a)$ and the two roots in $a$ for the smallest $b$. A leaf can be empty, can prove the stated position restrictions by interval arithmetic, or can give a strict contradiction.

| Stage | Empty | Position restrictions | Strict contradiction |
| --- | ---: | ---: | ---: |
| 1 | 0 | 30 | 42 |
| 2 | 65 | 114 | 219 |
| 3 | 0 | 4 | 171 |

For a contradiction use $X=x+(t/40)e\cdot y$, with $0\le t\le40$ from the data. In 69 cases the upper bound for $-X$ is below $1/3$. Coning from the reference point then yields tetrahedra with strictly positive mean $X$. The other 363 cases use (3), with supports at $d=(\pm j-t)/40$, $0\le j\le100$. If the actual marked point has $X>0.999$, use the point with $X=0.999$ on the segment from zero to that point. With $v$ an upper bound on the original $X$, this reduces the guaranteed transverse projection by a factor $0.999/v$ when $v>0.999$. The code then applies the same quadratic and derivative checks as in the tilted height proof. It uses cells of length $1/M$ on $[0,5/2]$, with $M=30$ or $62$. A floating comparison proposes a supporting line per cell. Every line is valid, and the endpoint loss bounds for the selected lines and the final vanishing conditions are checked with integers.

For $m=k+1=2,3,4,5,6,8$, the cosine lookup uses the multiple-angle polynomial $T_m$ computed by $T_0=1$, $T_1=s$, $T_{j+1}=2sT_j-T_{j-1}$. On $[\cos(\pi/m),1]$ this polynomial increases. The first grid points used, in units of $10^{-5}$, are respectively $0,50000,70711,80902,86603,92388$. These are upper bounds for $\cos(\pi/m)$ by the elementary half-angle formulas and $\cos(\pi/5)=(1+\sqrt5)/4$. The returned power is rounded up. The monotonicity in the dot product and length product used in Stage 2 follows as for the height proof, with angle $\theta=\arccos(v/z)/m$ and length derivative $\cos^{m-1}\theta\sin((m-1)\theta)/\sin(m\theta)$.

### The last range

First bound the support in both signs by the Stage 3 estimates with transverse radius $0.06$ for $s_4$ and both axial endpoints. Use (3) without a shear and $M=80$. Five further checks bound the transverse radii of the earlier points.

* For $s_0$ test radius $0.90$ on the axial intervals $[0.32,0.50]$, $[0.50,0.75]$, $[0.75,0.96]$. For larger axial coordinates, scale towards the centroid to axial coordinate $0.96$. A transverse radius of at least $0.90$ would still give at least $0.90(0.96)/2.17>0.39$, which the fourth check excludes.
* For $s_1,s_2$ scale towards the centroid to axial coordinate $0.88$. A transverse radius of at least $0.30$ would still give at least $0.30(0.88)/1.3>0.20$, excluded by the fifth check.

Now apply the radial iteration (5) with four steps from either $s_3$ or the remaining box for $s_4$. These paths are within five steps of $s_3$ and have lengths at most one, so the same slab range is valid. In forming the upper envelope over the whole solid, include the earlier branches separately. For normals $(-40,j)$ with $0\le j\le40$, use also $s_0$ with its improved radius bound, and two steps from each end of the segment with axial range $[0.88,1.3]$ and radius $0.30$. For the other normals with negative axial coefficient the extra upper bound $4\cdot40$ suffices by the length bound $2.17$ and Cauchy–Schwarz. This uses $N=40$, $L=1600$ and $M=2400$. The third iteration forces the support of $-x$ below $1/3$, a contradiction.

For these additional tests the input vectors used in computing the cosine arguments have length below $1.6$ and the unscaled normal lengths are below 146. The squared length product before the integer square root is below $5.5\cdot10^{18}$. The post-check on a proposed square root uses a bound of $3\cdot10^9$ before squaring it. Products with $R$ in the table lookups are below $3\cdot10^{16}$. The supports in the tilted tests are below nine in normalized units. In the radial iteration the normalized position bounds for the slabs are unchanged and the normal lengths are below 57. Thus the same integer estimates apply with $4\cdot40 R$ for the enlarged supports and a bound of $3\cdot10^{13}$ for the array numerators of the slope grid. All larger powers and the final quadratic tests use arbitrary-precision integers.

## Height five needs three five-edge branches

**Claim 4.** In any tree of height five, at least three children of the root have descendants at depth five. The three paths are disjoint apart from the root, so the tree has at least $1+3\cdot5=16$ vertices. By the fourteen-vertex upper bound, **every vertex-minimizing example has height at least six**. Among examples on at most fifteen vertices the minimum possible height is exactly six.

By Claim 1 we have two paths of length five starting with different children $p,q$ of $r$. If every other branch reaches depth at most four, all vertices are within four steps from one of $r,p,q$. We exclude this configuration, allowing any number of vertices. In this part $r=(1,0,0)$.

### Negative extent

In any height-five example the support of $-x$ must exceed $0.362$. To see this, run (5) with five steps from the root and $(N,L,M)=(36,1600,3200)$. After each recomputation of the supports impose the proposed upper bound $0.362$ in the negative axial direction. Use (6) with both losses. The twenty-first pass gives a support bound below $1/3$, a contradiction. This is the `depth_cut` case in `radial_test`.

Four steps from $r$ give support at most $\cos^5(\pi/5)=((1+\sqrt5)/4)^5<0.362$. Thus we can choose $p$ so that its four-step bound in (4) exceeds $0.362$. In the step disk write either marked vertex as
$$
 (x,b e)=s(\cos^2\theta,\cos\theta\sin\theta\ e),\qquad
 0\le s\le1,\quad 0\le\theta\le\pi/2.
$$
Here $e$ is a transverse unit vector. Use $t=\tan(\theta/2)$ and set
$$
 D(t)=\left(\frac{1-t^2}{1+t^2},\frac{2t}{1+t^2}\right).
$$
The bound for $-x$ after four steps is $s\cos\theta\cos^5((\pi-\theta)/5)$. The angular factor increases up to $\theta=\pi/6$ and decreases thereafter, by logarithmic differentiation. Its maximum is $27/64$. At $t=1/32$ and $1/2$ the code checks upper bounds below $0.362$. We may take
$$
 t_p\in[1/32,1/2],\quad s_p\in[27/32,1],\quad t_q,s_q\in[0,1].
$$

### Two sectors

Let $2\alpha$ be the angle between $e_p$ and $-e_q$. The fifth parameter $g=\tan(\alpha/2)$ is in $[0,1]$. Choose orthogonal transverse coordinates $y,z$ so the two directions have coordinates
$$
 (\cos\delta,\sin\delta),\qquad (-\cos(2\alpha-\delta),\sin(2\alpha-\delta)).
$$
The bisector choice is $\delta=\alpha$. Other choices use a fixed $\delta$ from the data. Use the same linear function
$$X=x+(n y+m z)/40$$
on the entire solid, with $m\ge0$. The slope domain for $X<1$ now has coordinates $(y,z)/(1-X)$. The earlier Jacobian and convexity arguments still apply since the change from $(x,y,z)$ to $(X,y,z)$ has determinant one.

Some tests use only the first mark and all slopes. In other tests cut the slope domain by the line $y/(1-X)=h$. Use the first mark on the side $y/(1-X)\ge h$. Use the second on the opposite side by reversing $y,n,h$, keeping $X$ fixed. The line has zero area. It suffices to prove a positive first moment on each sector of positive area.

For a sector take $u=y/(1-X)-h\ge0$. At the point defining the polar origin in that sector, put
$$
 a=X,\qquad b'=y-(1-a)h,\qquad U=b'/(1-a).
$$
We will have $0\le a<1$ and $b'>0$. Formula (3) on the sector applies with $b'$ in place of $b$ and only the positive-side loss. Indeed the proof in slope coordinates uses only the difference $U-u$ and the cutoff at zero, unchanged after shifting the origin of the scalar coordinate. For a test using the whole slope domain put $h=0$ and use both losses as before.

If $H_j$ bounds the support of $-X+(j/40)y$, then
$$
 T\le (1+H_j)/(1+(j/40)(u+h))
$$
for positive denominator. In the one-sided sector test use nonnegative $j$ for $u+h\ge0$. For $u+h<0$ within a sector the program allows either sign and increases the loss to at least $F(c)$, where $c=1+a/3$. Thus the lower integrand there is nonpositive. This preserves the truncation argument in (3). On the rest of the sector one can use the minimum over all the nonnegative $j$, giving a nonincreasing upper envelope for $T$. In particular the lower integrand, read from $U$ towards zero, can only become negative after its positive part. The code only needs upper bounds on these losses, which it obtains with one choice of $j$ per cell. For the negative side of a whole-domain test use the original $D_-$.

### Interpolation over the marked positions

A direct estimate using the least transverse radius and the largest support separately can lose much of the information. We keep their dependence on the same marked point as follows.

For an interval of $t$ split it into $\lceil16\,\Delta t\rceil$ equal parts. At the high endpoint of the $s$ interval use the two extreme positions and all intersections of tangents to the circular arc at successive division points. For consecutive unit vectors $(C,S),(C',S')$ given by $D$ at these points, the intersection for $s=1$ is
$$
 \frac{(CC',\,(SC'+CS')/2)}{CC'+SS'} .
$$
This follows by solving the two tangent equations for the circle of center $(1/2,0)$ and radius $1/2$. Multiply by the high endpoint of $s$. Include also the two extreme positions at the low endpoint of $s$. The resulting polygon contains the marked positions. Indeed the upper arc is between the chord and its tangent polygon, and the lower arc is between its own chord and the upper arc in each radial direction. In taking an upper support bound alone we can omit the two lower positions by positive homogeneity and nonnegativity in (4).

For the transverse unit vector of the mark in the sector being checked, use both endpoints of its allowed arc and the intersection of their tangents. For endpoints $v,w$ this is $(v+w)/(1+v\cdot w)$. For a fixed direction use just that vector. By bilinearity the actual three-dimensional position is a convex combination of the products of the two lists of corners. Denote the weights by $\lambda_i$ and the corners by $P_i$.

For each $j$ compute at each $P_i$ an upper bound $H_{ij}$ by taking the maximum of (4) with four steps from each of the root, $P_i$ and the other mark. For that other mark use its high-$s$ polygon and its two extreme orientations. The projection term for the opposite orientation of angle $\eta$ is proportional to
$$-(j-n)\cos\eta-m\sin\eta.$$
Its maximum on any subinterval of $[0,\pi]$ is attained at an endpoint, since $m\ge0$. The norm is independent of orientation. This justifies using only those two orientations. By convexity in the starting point the actual support is at most $\sum_i\lambda_i H_{ij}$.

Use a common scale $\rho\le1$ for the point defining the polar origin, chosen so that $X(\rho P_i)\le0.99999$ at every corner. The corresponding scaled actual point belongs to the solid by convexity and the inclusion of the centroid. Its $a,b'$ are convex combinations of the values at these scaled corners. The supports themselves still use the original unscaled positions.

Let $Z(a)=(1+a/3)^3$ and $f(a)=(1-a)Z(a)$. On $[0,1]$ the first function is convex and increasing, the second concave and decreasing. Use a common tangent lower bound for $Z$ and a common tangent upper bound for $f$. The code takes the midpoint of the extreme axial bounds for the tangency, reverting to the lower extreme if the upper tangent would exceed one. It rounds the two tangent values outwards at each scaled corner. Write $Z_i$ for the lower bound.

For fixed $u,j$ the loss is convex in the support and the tangent bound for $f$, jointly. Indeed $1-F(T)$ is convex and increasing for $T\ge1$, with derivative zero at one, and we extend it by zero to smaller $T$. The argument before clamping is affine in the support. Taking a maximum with zero or with the bound for $f$ preserves convexity. Thus a convex combination of the corner losses is an upper bound. This requires using the **same supporting direction** at each corner on a given cell. The code proposes one using floating-point averages of the corner supports. All bounds for the chosen direction are then checked with integers. As before, interpolation between the two endpoints of a cell in $u$ is valid by convexity in $1/T$. In detail, as a function of $v=1/T$, $1-F(\max(1,T))$ is zero for $v\ge1$ and has second derivative $12(5-4v)/v^6$ for $0<v<1$, with matching first derivatives at one.

Use cells of length $1/64$ up to $3/2$. Check that the selected final direction gives zero loss at the right endpoint and hence beyond. Check also that the last cell of nonzero positive-side loss ends before $U$, by a linear inequality at all corners. This makes the coefficient of every loss nonpositive in the lower bound for (3).

Let $A_i,B_i$ be the two integrals of these upper loss functions as in (3), including the signed first moment. A sufficient condition is
$$
 2b' J\ \ge\
 (b')^2\sum_i\lambda_i Z_i
 -2 b'\sum_i\lambda_i A_i
 +2(1-a)\sum_i\lambda_i B_i>0. \tag{8}
$$
This also applies to the whole-domain test where $b'=y$. Multiply the terms of degree two on the right by $\sum_i\lambda_i=1$. The program checks strict positivity of every coefficient of this homogeneous cubic. More precisely, for each triple including repetitions it sums over all six permutations and checks positivity. Repeated indices only multiply the corresponding coefficient by a positive integer. The weights are nonnegative and at least one is positive, which proves (8).

### Two-sided tests and oblique coordinates

For the whole-domain test and the oblique test below, on the positive side we may use **either** sign of the support direction. For a negative direction the bound has the form $T\le N/(A-Bu)$ with $B>0$. Use it only where the denominator is positive and increase $N$ to at least $4A/3$. Thus this extra upper bound is at least $4/3$ for $u\ge0$. This gives the sign property needed in the proof of (3). Indeed, take the minimum over the available bounds. It falls below $4/3$ precisely when one of the nonnegative directions does, and then stays below $4/3$ as $u$ increases. Hence the lower integrand is positive near $U$ and cannot become positive again after becoming nonpositive when read from $U$ towards zero. The truncation proof uses just this sign property. On $u<0$ the lower integrand is nonpositive by definition, so any valid bounds can be used there.

In the oblique test take $\delta=\alpha$ and retain the same dividing line $y/(1-X)=h$ as before. In the first sector choose a unit vector $f=(f_y,f_z)=D(i/20)$ with $1\le i\le19$. Use
$$
 u=(f_y y+f_z z)/(1-X),\qquad b'=f_y y+f_z z
$$
where $b'$ is evaluated at the scaled mark. Check separately that this mark belongs to the sector and that $b'>0$. This time use **both** losses in (3). The proof works unchanged on a convex sector containing the reference point, since each ray from that point still intersects the sector in an initial interval. The scalar coordinate need not be nonnegative throughout the sector.

For $-60\le j\le60$ put
$$
 \kappa=[n-j f_y]_+,\quad W=j f_y-n+\kappa,\quad Z=j f_z-m .
$$
Let $H_j$ bound the support of $-x+(Wy+Zz)/40$. The inequality $y\ge hT$ gives
$$
 T\le\frac{1+H_j}{1+(j u+\kappa h)/40}
$$
wherever the denominator is positive. For the other mark the angular projection, up to scale, is $-W\cos\eta+Z\sin\eta$ with $0\le\eta\le\pi/2$. Since $W\ge0$, the maximum over its angular interval is attained at an endpoint, also when $Z>0$. Use a separate choice of $f$ for the reflected sector and reverse $y,n,h$ as before.

### Sharpening the four-step bound from the root

When the two marks point nearly the same way, the simple four-step estimate from $r$ can be too generous in directions pointing the other way. A first step from $r$ must lie in the solid, where the integral test itself bounds the transverse projection. Applying (4) for three further steps gives the needed improvement.

Use this refinement only for whole-domain tests with $\delta=0$, calling the mark being tested $P$ and the other one $Q$. For a unit vector $e=(e_y,e_z)$ with $e_y\ge t_0$ and $e_z\ge0$, bound the support of
$$
 -x+(j/40)e\cdot(y,z),\qquad -80\le j\le80.
$$
Here $t_0=1$ for $m=0$ and $4/5$ otherwise. We use a common bound for this entire set of $e$. Enlarge the range of $t_P$ downwards to the preceding multiple of $1/128$ and upwards to one. Round $t_Q$ outwards to multiples of $1/64$ below and $1/256$ above. Enlarge both gain intervals to $[0,1]$. Round the lower bound of $g$ down to $d/32$ and let $b_0=2D_2(d/32)^2-1$, using the second component of $D$. The transverse unit vectors of $P,Q$ have scalar products with $e$ at least $t_0$ and $\min(b_0,t_0 b_0)$ respectively. This follows from the nonnegative $z$ component of the second vector and its $y$ component $2\sin^2\alpha-1\ge b_0$. Use these lower bounds for negative $j$, and one for nonnegative $j$. Together with the arc polygons and (4) these give support bounds for all four-step paths from either mark. Include the four-step bound from $r$ too.

Now use $X=x$ and scalar direction $-e$ in (3). In each of $L$ equal slabs of $0\le x\le1$ compute a ceiling on $-e\cdot(y,z)$ by the method of (6). The envelopes on the two sides are different. On the positive side use $j\le0$ at the left endpoint of each cell of length $1/M$ in $s=|u|$. On the negative side use $j\ge0$ at the left endpoint and optionally $j<0$ at the right endpoint, since the latter bounds are increasing wherever the denominator is positive. A nonpositive denominator at the right endpoint gives no improvement. The code uses two as a fallback upper bound for $T$, valid from $x\ge-27/64$. The nonincreasing envelopes alone give zero losses by $s=3/2$, as checked at the last cell. These calculations are in `cap4`.

More explicitly, let $f_i,g_i$ be the resulting lower bounds on $F(\max(1,T))$ on the two sides, and use $c_0=1+l/3$ for slab $[l,h]$. Take $k$ as the first index at which $f_i$ reaches the rounded upper bound $z$ for $F(c_0)$. Use the step losses $[z-f_i]_+$ and $[-g_i]_+$ to compute $A,B$ as in (3). The signed moment $B$ can be negative, so (6) uses $1-h$ for $B\ge0$ and $1-l$ for $B<0$. These choices lower bound $(1-a)B$ throughout the slab. The resulting ceiling $C$ requires only $b>(1-l)k/M$ and the increasing side of the quadratic, exactly as in (6).

Write $(x,y,z)$ now for the first point after $r$. In the slab its length is at most $\sqrt h$ and
$$
 -e\cdot(y,z)\le Y_*=\min\left(C,\max_{l\le u\le h}\sqrt{u(1-u)}\right).
$$
For a normal $(-1,-\lambda e)$ with $\lambda>0$, the scalar product is at most $-l+\lambda Y_*$. Use this scalar product and the length bound in (4) with three steps, maximizing over slabs. Take the smaller of this estimate and the original four-step bound from $r$. With $(M,L)=(800,500)$ do this once. With $(1000,1000)$ do it three times, using the improvement in negative directions at the next iteration. At every iteration the four-step bounds from the unscaled marks are still included.

In the final whole-domain test the transverse coefficient of the support direction is proportional to $(j-n,-m)$. Use the improvement if $W=j-n<0$ and $-3W\ge4m$, so $e=(-W,m)/\sqrt{W^2+m^2}$ satisfies the angle requirements. The same rule applies on the finer grid with denominator 120. The projection ceiling is used only to sharpen the term from $r$, which is common to all corners of $P$. The cubic interpolation in (8) therefore still applies.

### Certificate and arithmetic

The fifth list encodes a binary subdivision in preorder on $(t_p,s_p,t_q,s_q,g)$. A value $-4-i$ splits coordinate $i$ at its midpoint, counting from zero. Each leaf holds four integers $(k,n,m,l)$. A pass requires successful verification of every leaf, with no trailing data.

| Type | Leaves | Test |
| --- | ---: | --- |
| $-1$ | 2,507 | Four-step bound from $p$ at most $0.362$ |
| $-2$ | 1,150 | Radial test using entry $n$ in the sixth list |
| $1,2$ | 22,715 | Whole domain, $\delta=0$, with $p$ or $q$ first |
| $0$ | 2,810 | Bisector, $h=l/32$ |
| $6$ through $15$ | 2,275 | Two sectors, $\tan(\delta/2)=\lfloor(k-6)/2\rfloor/20$, $h=l/64$, swap marks first for odd $k$ |
| $16+20i+j$ | 5,724 | Oblique test with indices $i,j$ between 1 and 19 and $h=l/64$ |
| $416,417$ | 11,021 | Whole domain with the finer shear grid |
| $418,419$ | 6,802 | Whole domain with projection ceilings |
| $420,421$ | 270 | Whole domain with projection ceilings and the finer shear grid |

The last three pairs use $p$ first for even $k$ and $q$ first otherwise, always with $\delta=0$. In a projection test $l=0$ selects one iteration and $l=1$ selects three. There are 55,274 leaves altogether.

The sixth list contains 182 boxes on the first four parameters and their grid choices. Endpoints are integers divided by $2^{23}$. The program checks containment before reusing a result, independently of $g$. Apply (5) with four steps from each of $r,p,q$ separately. For the first step from a mark take the maximum over its high-gain arc polygon in axial and radial coordinates. This works by convexity, nonnegativity and homogeneity of (5). For later steps use the same slab bounds as in Claim 1. Combine the three sets of supports by taking maxima at the fourth step. Obtain new section ceilings from (6), with both losses. Stop if the negative support falls below $1/3$ or if the minimum transverse radius of a mark exceeds the ceiling over its entire axial interval. For the latter check use the smaller of the two endpoint values of $\cos\theta\sin\theta$ times the lower gain, which is a lower bound since the interior critical point is a maximum. The two choices of $(N,L,M)$ are $(21,250,720)$ and $(32,800,1400)$, allowing at most 12 and 24 passes respectively.

The ordinary grid uses $|n|\le14$, $0\le m\le12$, $|l|\le24$ and $|j|\le60$. On the finer grid replace 40 by 120 in the shear and support directions, with $|n|\le42$, $0\le m\le24$ and $|j|\le180$. The direction and support are rescaled to keep the axial coefficient at $-40$ before normalization. The orientation formulas are checked on their intervals by the endpoint sine signs and, for the reflected sector, a positive cosine.

Positions are computed with rational arithmetic before conversion to the grid $1/R$. Coordinates round down, and dot products round up using the sign of each coefficient. Squared corner lengths are checked below $2R^2$. With ordinary integer directions the squared normal lengths are at most $40^2+74^2+12^2=7220$, so the squared length products are below $1.45\cdot10^{18}$. For the auxiliary projection calculations the corresponding limit is $8000$, giving a product at most $1.6\cdot10^{18}$. The denominators of the scalar product bounds in `cosupport` are at most $5(32^2+32^2)^2$. Thus the products with $|j|\le80$ and rounded transverse coordinates fit below $3\cdot10^{16}$. The oblique and fine directions use separate upper square roots for normal and corner lengths. The normal lengths after rescaling are below 95, computed on a grid of $10^{-6}$ with integer square roots. The products for the cosine lookup are below $2\cdot10^{16}$.

The denominator at both ends of each chosen cell is checked positive and the upper bounds on $T$ are checked at most two before any loss evaluation. Including the rational oblique directions, scaled support numerators in this step are below $2\cdot10^{14}$. The sums and weighted sums for at most 96 cells on each side are below $2\cdot10^{14}$. The tangent and cubic calculations use arbitrary-precision integers. In the cubic use lower bounds on $b'$ in the positive term, upper bounds in the negative one and the endpoint for $a$ determined by the sign of $B_i$.

This proves Claim 4. At sixteen vertices a height-five tree would have exactly three paths of length five joined at their root.

## Trees of diameter nine

**Claim 5.** At heights six, seven and eight the diameter is at least ten. Thus if a tree has diameter nine, its height must also be nine and the root is an endpoint of a longest path. In that case the ratio of the two largest vertex radii, in decreasing order, must be strictly greater than $\sqrt{5}/2$. The angle subtended at the centroid by the two farthest vertices has tangent greater than $9/50$. There is no restriction on the number of vertices.

At height eight take the first five vertices $U,w,r,p,q$ on a longest path from the root. If the diameter is at most nine, every vertex lies within one step from $U$, two from $w$, three from $r$, four from $p$, or four from $q$. Indeed, a branch at $U$ off this path has length at most $9-8=1$, one at $w$ at most $9-7=2$, one at $r$ at most $9-6=3$, and one at $p$ at most $9-5=4$. The whole subtree at $q$ has height at most four. At heights seven and six pad the start with copies of the root to obtain the same covering. For the padded root use its last occurrence. The vertex $r$ here is the third position, which can differ from the root.

In fact we exclude a larger covering. In addition to these five sets, allow arbitrary vertices in the convex hull of two closed balls,
$$
 B(U,0.5\|U\|),\qquad B(1.72U,0.30\|U\|).
$$

The five positions still belong to the solid and obey the successive step conditions.

To see the consequence at height and diameter nine, write $V$ for the root and $U$ for the next vertex on a path of length nine from it. The root has no other child, since that would give a path of length ten. Starting at $U$, the same five sets as at height eight cover all vertices except possibly $V$. The larger covering is impossible, so $\|V-U\|>\|U\|/2$. The step from $V$ to $U$ gives $U\cdot(V-U)\ge0$. Therefore
$$
 \|V\|^2=\|U\|^2+2U\cdot(V-U)+\|V-U\|^2>\tfrac54\|U\|^2.
$$
All vertices apart from $V,U$ are strict descendants of $U$, with strictly smaller radii.

To bound the angle, use the frame of $U$ and write $V=(\lambda,z)$, where $z$ is transverse. We have $\lambda\ge1$. Every other vertex is within eight steps of $U$. Coning from $V$ and applying (4) in the negative axial direction gives
$$
 \lambda\le3\cos^9(\pi/9)<1.72.
$$
For the numerical inequality use $\pi>3.14$ and $\cos x\le1-x^2/2+x^4/24$ at $x=3.14/9$. If $\|z\|\le\lambda(9/50)$, then $V$ lies in the added convex hull. Indeed, it suffices by convexity to cover the two transverse disks at axial positions $1$ and $1.72$. The first lies in the first ball. At $1.72$ the transverse radius required is $1.72\cdot 0.18=0.3096$. Using weights $1/8$ and $7/8$ on the two balls gives a ball of center $1.63U$ and radius $0.325\|U\|$. It covers that disk since $0.09^2+0.3096^2<0.325^2$. This proves the claimed angle restriction.

The proof excludes the larger covering in four stages. Each uses a different reference vertex and divides all lengths by its length. The seventh list in the data gives six subdivisions. They concern the first step, the position of $w$ in the frame of $p$, the position of $U$ in that same frame, the step from $r$ to $p$, a smaller region for the last step, and finally the joint check on $r,p,q$.

Throughout Claim 5 the one-step set at $U$ includes the convex hull of the two additional balls. Thus for a normal $n$ use
$$
 \max\left\{\frac{n\cdot U+\|n\|\|U\|}{2},
                  n\cdot U+\frac{\|n\|\|U\|}{2},
                  1.72\,n\cdot U+0.30\|n\|\|U\|\right\}.
$$
The last two terms are the supports of the added balls. Their maximum enters only the final bound for the whole solid in each comparison or iteration. Intermediate steps along the marked paths are unchanged. All three terms are convex in $U$ and nondecreasing in the dot product and the product of lengths when those are bounded separately. In the frame of $U$ all relevant normals have negative axial coordinate, so the first term dominates. In the other frames the same corners and upper profiles bound all three terms. For the grid normals $(-40,j)$, if $A,D$ bound the unscaled dot product and length product in grid units, use the maximum of $(A+D)/80$, $(100A+50D)/4000$ and $(172A+30D)/4000$, rounded up. In the radial calculations only normals with negative axial coordinate enter the whole-solid estimate for (6) or the negative extent. The radial numerators are below $3\cdot10^{17}$ in absolute value since the unscaled normal length is below 60, the position length below two, the position scale is $10^7$ and the normal scale $10^6$.

### The first step

In the frame of $U$, all vertices lie within the enlarged one-step set of $U$ or seven steps of $w$. Use the single-mark test from Claim 3, with $w$ as the mark and these two upper supports from (4). In the frame of $w$ write $U=(u,v e_U)$ where $e_U$ is a unit transverse vector and $v\ge0$. Stage 11 of `visit8` gives
$$
 u\ge1,\qquad u^2+v^2\le 1.65^2,\qquad v\le1.05,\qquad u+v\le2.10.
$$
The step gives $u\ge1$. The last three bounds follow by 75 strict comparisons and 43 direct checks. For the direct checks, if $w$ in the first frame has axial and transverse coordinates $a,b$, then $u=a/(a^2+b^2), v=b/(a^2+b^2)$. For an upper bound $s u+t v\le c$ with $c>0$ minimize $c(a^2+b^2)-sa-tb$ separately in each coordinate, using the stationary point when it is in range.

### Locating the two earlier vertices in the frame of the fourth

In the frame of $w$ write $p=(a,b e_p)$ with $b\ge0$. Set $C=e_U\cdot e_p$ and choose any unit direction if a transverse radius is zero. Then $w$ in the frame of $p$ has coordinates $A=a/\rho^2$, $B=b/\rho^2$ for $\rho^2=a^2+b^2$. We establish
$$
 0.92\le A\le1.35,\quad 0\le B\le0.48,\quad
 4A+19B\le12.8,\quad 8A+5B\le12.4.
$$
The upper boundary consists of the segments joining
$$
 (0.92,0.48),\qquad (1.30,0.40),\qquad (1.35,0.32).
$$
We will also bound $U$ in this frame, between axial coordinates $0.60,1.90$, and below the segments joining
$$
 (0.60,0.86),\qquad (1.45,0.75),\qquad (1.90,0.50).
$$

Stage 10 of `visit8` starts with the same two-step rectangle and feasibility checks on $(a,b)$ as Stage 2 of Claim 3. It rejects 154 empty boxes and verifies the bounds on $A,B$ directly in 80 boxes. Check the linear upper bounds as for the first step and the lower bound on $A$ at the corners. The remaining boxes are handled by 2,320 joint subdivisions and 129 radial comparisons described below.

For the joint subdivisions we can always cover the vertices by one step from $U$, four from $w$ and five from $p$. In the frame of $w$ the four-step bound can be sharpened by taking the minimum with the maximum of the two-step bound from $w$ and the three-step bound from $r$. To bound the latter, subdivide the axial coordinate of $r$ as in Stage 2 of Claim 3, retaining both steps from $w$ to $p$ via $r$. The numbers of subdivisions using 24, 150 and 450 slabs are 926, 1,076 and 318 respectively. The slope integrals in this frame use $M=30,62$ or $122$.

For any box of $(a,b)$ first try to bound $v/u$ by one of $0.12,0.25,0.40,0.60,0.80$. If $v/u\ge t$, the segment from zero to $U$ meets the plane $x=1$ at transverse radius at least $t$. By convexity the point of radius $t$ in that direction is in the solid, since $w$ has radius zero there. Test this point as a mark as in Claim 3, scaling it to axial coordinate $0.999$. Use the radial upper supports from (4) for all three positions and $M=62$. Each successful contradiction gives the claimed upper bound. Otherwise use $1.05$. Write $m$ for the resulting bound in hundredths. Clip the intervals for $u,v$ by $v\le mu/100$, $v\le2.10-u$ and hence $v\le2.10m/(100+m)$, rounding outwards.

The outer joint subdivisions use the five variables $(u,v,a,b,C)$ to reject all the remaining nonradial cases outside the stated region for $A,B$. The next subdivision uses $(u,v,A,B,C)$ over that entire region to prove the bounds on $U$ in the frame of $p$. Start with the enclosing rectangles and $-1\le C\le1$. In the inner subdivision convert $(A,B)$ back to $(a,b)$ by the reciprocal formula. For a rectangle with positive first coordinate and nonnegative second one, the minimum of each reciprocal coordinate is at a corner. The maximum of $x/(x^2+y^2)$ uses the least $y$ and $x$ closest to that $y$. Interchange the coordinates for the other maximum.

At a direct acceptance in the inner subdivision the axial coordinate and squared transverse radius of $U$ in the frame of $p$ are
$$
 Z=Au+BvC,\qquad W^2=(A^2+B^2)(u^2+v^2)-Z^2.
$$
For fixed $C$, the full vector is linear in either pair separately, with the other fixed. One representation uses $Z$, $Bu-AvC$, and the two components $Av\sqrt{1-C^2},Bv\sqrt{1-C^2}$. The region under the two segments, with $W$ the transverse norm, is convex. Thus check the corners of both rectangles. Bound $Z$ at both ends of the interval of $C$. For the upper lines on $W$ it suffices to check the smaller $Z$, rounded down, keeping the squared length fixed. Indeed, once $Z\ge0.60$ and $W\le0.86$ there, the decrease of $W$ with $Z$ has slope magnitude $Z/W\ge0.60/0.86$ whenever $W>0$. This exceeds both absolute line slopes, the larger of which is $5/9$.

### Joint directional comparisons

At a leaf the verifier uses one of the following tests. Each takes the largest of the three support bounds, with the optional refinement through $r$ in the frame of $w$.

* Use $w$ as reference and $p$ as mark. In the scalar direction $e_p$, bound the one-step contribution from $U$ by (5), using $v C$ for the projection and $\sqrt{u^2+v^2}$ for the length. Use the endpoint of $C$ giving the larger dot product. Maximize over the clipped polygon for $u,v$ by convexity. Its top is the minimum of the upper endpoint for $v$, $2.10-u$ and $mu/100$. Include the left and right endpoints and all pairwise intersections of these lines clipped to the axial range. The intersections are rounded within $1/R$ and the upper ordinates increased by $2/R$ after rounding up. This encloses the polygon since the top is piecewise linear with absolute slopes at most one. At any original breakpoint the interpolated height can lose at most $2/R$ from moving the abscissae, by linear interpolation of the displacement and the unit Lipschitz bound. Include the bottom corners as well.
* Alternatively when $C<0$, apply (3) separately to the two half-domains cut by $e_p\cdot\omega=0$. On the positive side use $p$ as mark and on the negative side use $U$, with projected radius $-vC$ in direction $-e_p$. Both use the same shear $X=x+(n/40)e_p\cdot y$, so $X(U)=u+(n/40)vC$. Each half uses just its positive-side loss, as in the sector proof of Claim 4. A contradiction requires both tests to be strictly positive.
* Use $U$ as reference and $w$ as mark, and the whole-domain check (8). Let $(x,y)$ enclose $w$ in this frame, by the reciprocal formula on $u,v$. The axial coordinate, signed transverse projection along the mark and squared length of $p$ are
$$
 P=xa+ybC,\qquad Q=ya-xbC,\qquad S=(x^2+y^2)(a^2+b^2).
$$
  The same four-dimensional representation as for $Z,W$ gives convexity in either pair. Use the corners for $a,b$, and the endpoints of $C$ for the dot product. At each corner for $x,y$ take the maximum of these five-step estimates, the four-step estimate from that corner and the one-step estimate from $U$. These bounds interpolate by convexity for (8).
* With reference $U$ we can instead use $p$ as mark. Enclose its axial coordinate $P$ and transverse radius $D=\sqrt{S-P^2}$. The numerator $Q$ and $P$ are separately affine in the variables, so use corners. For a lower bound use $D^2=Q^2+(x^2+y^2)b^2(1-C^2)$, bounding the two terms separately from below. For an upper bound evaluate $D$ at corners. This works by convexity in each pair and monotonicity in $C$ since the program checks $P\ge0$. For fixed pairs the squared length $S$ is constant and $P$ increases with $C$. The additional bound when $C$ straddles zero only enlarges the enclosure. The transverse projection of $w$ along this mark is $yQ/D$. Divide the signed interval for $Q$ by that for $D$, checking the positive lower endpoint and clipping the quotient to $[-1,1]$. Use this interval to bound the four-step term from $w$. At the corners for $P,D$ check either the cone comparison or (8) with the five-step estimate from each corner.

Each subdivision splits a closed interval at its midpoint rounded down, with integer denominators $R$ for positions and 64 for $C$. Nodes are $[j,L,H]$ with the coordinate number $j$ starting at zero. In the outer stage each of the 2,320 records gives the slab count, $M$ and a joint tree. An outer node $[-5,T]$ tightens the two-step rectangle for $p$ before continuing with $T$. For $a\ge0$ use
$$
 b^2\le \left(\frac{1+\sqrt{1+8a}}4\right)^2-a^2.
$$
The right side increases up to $a=3/8$ and decreases thereafter by differentiation. Binary search at the least $b$ gives outward bounds on $a$. An inner node $[-6,T]$ also uses $2-A\le\sqrt{A^2+B^2}$, equivalent here to $4(1-A)\le B^2$. Apply the corresponding tightening in the subtree.

The 16,283 outer leaves consist of 328 empty cases, 6,384 single-mark tests in the $w$ frame, 5,679 using $w$ in the $U$ frame and 3,892 using both half-domains. The 7,454 inner leaves consist of 129 empty cases, 1,413 direct acceptances, 1,449 using $w$ in the $U$ frame, 108 cone tests and 3,085 whole-domain tests with $p$ in that frame, and 1,270 using both half-domains. Codes $-1,-2$ denote empty and directly accepted boxes. In order of the four tests above the codes are $n,250+n,50+n$ and either $100+n$ or $150+n$, with $0\le n\le40$.

### Radial comparisons in the frame of the second position

For 64 boxes the five-step estimate (4) from $p$ in direction $-x$ is at most $0.333$. For any direction forming angle $\beta$ with that direction, its five-step estimate is at most $0.333/(27/64)$ times the five-step estimate from $w$. Indeed, let $\alpha$ be the angle from $p$ to the negative axis, and $f(t)=\cos^6(t/6)$. The angle to the new direction is at least $|\alpha-\beta|$. Since $\log f$ is concave on $[-\pi,\pi]$, $f(\alpha-\beta)/f(\alpha)$ is increasing in $\alpha$ for fixed $\beta\ge0$. Use $\alpha\le\pi$ and $f(\pi)=27/64$. Run the four-step radial iteration from $w$ with this additional support and the one-step estimate from $U$ before computing the negative extent or (6), using $(N,L,M)=(40,1600,2400)$. It gives a contradiction in two passes. Interpolation of the additional support is described below.

For the other 65 boxes the program verifies that $(a,b)$ lies below a listed segment, including the endpoints in the axial range.

| Left endpoint | Right endpoint | Boxes | Passes |
| --- | --- | ---: | ---: |
| $(0.400,0.370)$ | $(0.580,0.275)$ | 8 | 5 |
| $(0.520,0.330)$ | $(0.680,0.215)$ | 22 | 6 |
| $(0.650,0.253)$ | $(0.770,0.123)$ | 34 | 13 |
| $(0.750,0.143)$ | $(0.820,0.043)$ | 1 | 5 |

For each segment iterate (5) separately for four steps from $w$ and five from $p$, then take the maximum with each other and the one-step bound from $U$. Use common section bounds from (6) with $(N,L,M)=(21,250,720)$. On the first step from $p$ maximize (5) over the two endpoints by convexity and monotonicity in $b$. Every intermediate point before the final step is within six steps of $w$, hence inside the unit ball with $x\ge-\cos^7(\pi/7)>-1/2$ by (4). For example $\pi>3.14$ and the fourth-order Taylor upper bound on cosine give $\cos(\pi/7)<0.902$. This justifies the slab range in (5) for these paths. There is no slab restriction on the final point.

For each of these five radial calculations, first check $v/u<0.12$ by the scaled mark test above. Use the same estimate from $p$ as in the radial calculation for the first case, and the five-step radial bound at the two upper endpoints of each segment for the other four. Include the four-step bound from $w$ and the unrestricted one-step bound from $U$ in these slope tests. Consequently it suffices to use (5) at $(1,0.12)$ and $(1.65,0.198)$ for the one-step contribution from $U$ in the radial iterations.

### Coordinates in the two later frames

Now normalize at $r$. Write the axial and transverse coordinates of $p$ as $a,b$ with $b$ the transverse radius. Every vertex is within one step of $U$, two of $w$, three of $r$ or five of $p$. Include the extra bounds from $U,w$ in the $r$ frame as detailed below. The same single-mark comparison as for Claim 3, using these four supports, forces the following restrictions in the frame with $p$ as unit reference,
$$
 X=\frac{a}{a^2+b^2},\qquad Y=\frac{b}{a^2+b^2},\qquad
 1\le X\le1.32,\qquad 0\le Y\le0.42,\qquad X+Y/2\le1.35.
$$
Here $X,Y$ are the axial coordinate and transverse radius of $r$ in that frame. The lower bound $X\ge1$ follows from the step. The other three upper bounds use a subdivision of the step disk with 85 strict comparisons and 84 leaves satisfying the restrictions directly. Seven further leaves use the step from $w$ to $r$. In the frame of $r$ the axial coordinate of $w$ is at least one, but at most $aA+bB$ by projecting its coordinates from the frame of $p$. A rectangle can therefore be discarded if $aA+bB<1$ at the upper endpoints of $a,b$ and all three upper vertices for $A,B$. This is code $-7$. In the program this is stage 9 of `visit8`. In this section the letters $X,Y$ denote positions, independently of the earlier shear notation.

In the frame of $p$ write $r=(X,Y e_r)$ and $q=(u,v e_q)$, with $v\ge0$ and unit transverse directions. Use $t,s\in[0,1]$ to specify $(u,v)$ in the step disk by the same formulas as in Claim 4. The fifth parameter is $C=e_r\cdot e_q\in[-1,1]$. If a transverse component vanishes choose any corresponding unit direction.

For either reference and the scalar transverse coordinate along its mark, write $h$ for the support of $-x+d y$ in those coordinates. In each test we take the maximum of the bounds (4) from $U,w,r,p,q$ for one, two, three, four, four steps respectively. For the middle reference $p$ and mark $q$, use the arc polygon in $(u,v)$ and interpolate as in (8). At each corner use $-X+dYC$ for the dot product at $r$ and $\sqrt{X^2+Y^2}$ for its length. It suffices to maximize over the corners of the rectangle for $(X,Y)$ by convexity, and the endpoints of the $C$ interval by monotonicity in the dot product.

For the two steps from $w$, use (4) at the three upper positions $(A,B)$ above, with either transverse sign. This works since both the upper dot product $-A+|d|B$ and the length are nondecreasing in $B$, and (4) is convex in the starting point. Denote the resulting bound by $D(d)$. Similarly obtain $J(d)$ by allowing one step from $U$ on its own upper boundary in the frame of $p$.

For the other test return to reference $r$ and mark $p$. Invert the formulas,
$$a=X/(X^2+Y^2),\qquad b=Y/(X^2+Y^2).$$
Since $X>Y$, both functions are monotone in each argument on the allowed rectangle. Enclose $(a,b)$ in the resulting rectangle and use its four corners for (8). In these coordinates the two relevant components of $q$ and its length are
$$
 au+bvC,\quad bu-avC,\quad
 \sqrt{a^2+b^2}\sqrt{u^2+v^2}.
$$
Indeed, the unit axis at $p$ has components proportional to $(a,b)$ and the transverse unit vector towards $r$ has components proportional to $(b,-a)$. Again use the endpoints in $C$. Maximize over the high arc polygon for $(u,v)$. To justify interpolation over $(a,b)$ here, represent $q$ in four dimensions by appending the components $av\sqrt{1-C^2},bv\sqrt{1-C^2}$ to its two displayed components. This gives exactly the required norm and dot product with a direction in the first two coordinates. It depends linearly on either pair of coordinates with the other fixed. Formula (4) is unchanged in four dimensions and convex in its starting point. Thus the corner bound in $(a,b)$ is valid also for this support from $q$.

Exactly the same conversion works for $w$ in the frame of $r$, including for the preceding restriction on $X,Y$. Replace $(u,v)$ by $(A,B)$ and allow the entire interval $[-1,1]$ for the dot product of transverse directions. The resulting maximum dot product with the normal is
$$
 (-a+d b)A+|-b-d a|B
$$
and the starting length is $\sqrt{a^2+b^2}\sqrt{A^2+B^2}$. Both are nondecreasing in $B$. Evaluate (4) at the three upper positions and the four rectangle corners for $(a,b)$. Apply the same conversion and formula (5) with the three upper positions for $U$ in the frame of $p$, for its one-step support.

As in Claim 4 use the whole-domain integral with the shear $x+(n/40)y$ and $0\le n\le40$. If the support in the opposite direction is strictly below $1/3$, the elementary cone comparison already suffices. Otherwise the program applies (8), using the two-sided test with cells of width $1/64$ through $3/2$. Only the designated reference vertex has to have unit length, since the argument discards any positive mass contribution above the reference plane.

### A smaller region near the middle reference

When $r$ is close enough to $p$, we can use a common bound for its three-step contribution for every angle $C$. Use the following four pairs of upper positions in the $p$ frame,
$$
 (1,0.18),\quad(1.04,0.15),\quad(1.08,0.105),\quad(1.12,0.05).
$$
The small region consists of rectangles $1\le X\le X_i$, $0\le Y\le Y_i$ specified by these pairs and by $(1.09,0.06)$. The last is below the segment joining the last two displayed pairs. For $-x+d y$ at a fixed axial position we can increase the transverse radius and take the sign of $d$. By convexity in the starting point it suffices to maximize the three-step bound over the four displayed pairs. Denote the resulting bound by $E(d)$.

The small-region check uses an independent subdivision in $t,s$ with 69 leaves. On 42 of them use the preceding integral with reference $p$ and mark $q$, with $E(d)$ in place of the contribution from $r$ and retaining $D(d),J(d)$. Two use $u\ge0.84$ and $v\le0.100001$. In that case run the two-mark radial argument of Claim 1 with four steps from $p$ or $q$. For the other 25 leaves the four-step bound on $-x$ from $q$ is at most $0.359$. The four-step bound from $p$ is smaller, as are $E(0),D(0),J(0)$. Run the five-step radial argument from $p$, imposing the cap $0.359$ as in Claim 4.

For either radial argument bound the position of $U$ more closely first. If the estimate from $q$ is at most $0.359$ on the negative axis, its estimate in other directions is at most $0.359/0.3465$ times the four-step estimate from $p$. Use the same concavity calculation as for the five-step cap, now with $\cos^5(t/5)$ and $\cos^5(\pi/5)>0.3465$. For the near-step case instead use the four-step radial bound at the two upper corners of the rectangle for $q$. Include $D,E,J$ and the four-step bound from $p$. The single-mark test from Claim 3, with $M=62$, then excludes transverse radius at least $0.60$ on $[0.60,1]$ for $U$, and ratio of transverse radius to axial position at least $0.20$ on $[1,1.90]$. In the second test scale toward zero to axial position one first. In either case we can reduce the radius at a fixed axial position at most one by interpolating with the axial segment from zero to $p$. Thus the upper positions $(0.60,0.60),(1,0.60),(1.90,0.38)$ suffice for the one-step contribution in both radial calculations.

In both radial arguments take the maximum with the additional bounds from $U,w,r$ before testing the negative extent or computing (6). The paths from $p$ and $q$ still lie within the unit ball at their intermediate steps. The extra paths from $U,w,r$ only enter the final supports. The parameters are $(N,L,M)=(40,1600,2400)$. The checks finish in seven and fourteen passes respectively.

For an additional bound $H(d)$ on $-x+d y$, use $40H(j/40)$ for $(-40,j)$. For $(-m,40)$ use linear interpolation of the bounds on $mH(40/m)$ at the two surrounding grid slopes $j/40$, valid by convexity of the support in its direction. If that would need a slope beyond the grid, use 160, valid by the length bound.

For $r$ use $H=E$. Always include the improved one-step bound from $U$. For the pair $w,r$ one upper bound is given by $H=\max(D,E)$. We sharpen it by taking the minimum with a second bound, the maximum of the bound for $r$ and a two-step estimate from $w$ with the intermediate positions restricted by the section ceilings. For that estimate use (5) at the three upper positions, then use slabs in $[-1/2,1.5]$ of width $1/L$ for the first step. Indeed $\|w\|<1.4$, the first step has $x\ge(0.92-1.4)/2$, and the transverse radius is at most $(0.48+1.4)/2<1$. Thus the unit cap on the section ceilings is valid. For $x>1$ on this step use the ceiling on the last slab up to one, multiplied by the upper axial endpoint of the outer slab. This follows by scaling the point toward the centroid to axial coordinate $1-\epsilon$ and letting $\epsilon$ decrease to zero. Now apply (5) to these restricted slabs for the last step from $w$.

### Subdivision and arithmetic

The final two trees in the seventh list give the small-region subdivision and a main subdivision in $(X,Y,t,s,C)$. The main intervals start at $[1,1.32],[0,0.48],[0,1],[0,1],[-1,1]$, intersected at the leaves with the restrictions above. A node $[j,L,H]$ splits coordinate $j$ starting at zero. Use the midpoint, rounded down for the integer grids with denominators $R$ for $X,Y$ and 64 for $C$. Shared endpoints are included. The same format is used in the small region for $j=2,3$.

The main subdivision has 5,919 leaves. Of these 153 use the small region, 2,708 use the middle reference and 3,058 use the initial reference. In the main tree negative codes invoke the small-region check, $n$ denotes the middle reference, and $50+n$ the initial one. In the small tree the codes $-5,-4$ denote the negative extent and near-step radial checks. Other leaves give $n$.

In the two-step subdivision on $(a,b)$ the leaf $-6$ denotes the cap on the five-step estimate and $-10$ through $-13$ select the four segments in order. All slab endpoints in the three-step refinement are rounded outwards. The direction grid uses $-140\le j\le100$ in $-40x+jy$. The squared normal lengths are at most 21,200. Squared starting lengths of $w,r,q$ in the middle frame in units of $1/R^2$ are below $2R^2$. The length of each converted position of $q$ or $w$ in units of $1/R$ is bounded above by a checked integer below $1.6R$. Thus these squared products are below $5.5\cdot10^{18}$. The sign of the coefficient of $C$ selects the upper dot product and the coefficient of $v$ is rounded up, valid since $v\ge0$. The products before division in this dot product and the corresponding ones for $w$ are below $10^{17}$. All subsequent directional and polynomial checks use the same rounding and integer tests as in Claim 4.

In the earlier joint subdivisions the largest uncut rectangle for $(u,v)$ gives $u^2+v^2\le 1.65^2+1.05^2=3.825$. The inverse map gives first coordinate at most one and second coordinate at most $1/2$ for the position of $w$ in the $U$ frame. The position $p$ in the $w$ frame, when obtained by inverting $A,B$, has rectangle bounds below $1.1$ and $0.45$ respectively. For the upper transverse bound one can use $0.48/(0.92^2+0.48^2)<0.45$. A length product for the two successive positions is checked below $1.7$ in `support11`. The mark corners in both tests using the later mark in the $U$ frame are checked to have squared length at most three. The component intervals are computed with arbitrary-precision integers. For a common bound on the squared product in `steps8` use $21200\cdot 3.825 R^2<8.2\cdot 10^{18}$. For the converted one-step bounds from $U$ the program uses separate upper square roots. The products with normal lengths before division are below $5\cdot10^{16}$. The one-sided comparisons have the same limits as the tilted tests in Claim 3.

This proves Claim 5.

## What remains at twelve and thirteen vertices

The geometric arguments apply before testing any individual trees. Use rooted trees up to isomorphism. At these sizes the height is at least six. A diameter below nine is impossible and diameter nine requires height nine. Applying just these restrictions gives the following inventory.

| Vertices | All rooted trees | Diameter 9 | Diameter 10 | Diameter 11 | Diameter 12 | Total left |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 4,766 | 42 | 49 | 6 | 0 | **97** |
| 13 | 12,486 | 177 | 298 | 64 | 7 | **546** |

To reproduce the lists, `remaining_trees(n)` yields the parent lists, including $-1$ for the root. The function `check_remaining` checks both rows. Of the 97 twelve-vertex trees, **89** have maximum degree at most three. This smaller list suffices for the eight-face question. As shown above, such a polyhedron would have twelve vertices of degree three, and one can always choose incident edges for the parents. The inventory makes no claim that any surviving tree can be realized.

## Integer checks and error bounds

The embedded data are Base85-encoded LZMA-compressed JSON. The first list supplies certificates for individual trees of larger diameter. The second list supplies the twelve shared diameter records. The third gives the subdivision for the height test, with integer codes for the type of check and the parameters used on each leaf. The fourth list supplies the three subdivisions for Claim 3. The fifth and sixth supply the subdivision and radial boxes for Claim 4. The seventh gives the subdivisions for Claim 5. In the first list the fields in a record are the preorder parent word, the ordered apices, the list of mixed pairs, a block splitting flag, a box, the exponent $e$ and the shared coefficients. Two optional entries give heights and a starting search method. A single height gives the noninitial apices that height and the first apex height 100. The default makes all heights 100. Common factors of the heights are divided out. For each block, the lower triangle in row order followed by the scalar is stored for all partitions except the last. Their negative sum supplies the last matrix and scalar. The vectors then follow in partition order.

For the individual trees the local multipliers are recovered at run time to save space. A floating-point Newton iteration tries to increase the Schur complement at the root while keeping the remaining matrices and multipliers positive. It uses log barriers and retries with different starting scales when necessary. It supplies **candidates only**. All atoms and all tests are regenerated from the shared integers. Only rounded, range-checked nonnegative integers enter (2). Every candidate that fails an integer check remains pending. If any atom remains pending at the end, execution stops before printing an interval.

The matrix checks use signed 64-bit arithmetic with the following bounds.

* Each supplied shared coefficient has magnitude below $2^{32}$. There are at most six partitions. The dependent coefficients are bounded by five times this bound, $Q_T$ has entries at most two, and each atom has at most six occurrences with integer weights at most 100. Thus even summing absolute values gives a bound below $2^{46}$ on each entry of $F_{bA}$.
* After scaling, the shared terms are checked to have magnitude below $2^{52}$ without a box and $2^{42}$ before clearing a box denominator. The test for safe scaling itself uses Python integers. Without a box the local terms have at most 10 multipliers below $2^{52}$ and coefficients bounded by two. With a box there are at most 22 multipliers below $2^{40}$ and coefficients bounded by 20000. In both cases the sum of absolute contributions is below $2^{60}$.
* The batch test first divides each matrix by a positive integer scale, floors its entries and subtracts the dimension times the identity. This is a lower bound in the positive semidefinite order. In fact the symmetric rounding error has entries of magnitude below one and thus operator norm at most the dimension. The same argument applies after each Schur complement with positive pivot, where the subtracted outer product divided by the pivot is floored entrywise and the new dimension times the identity is again subtracted. Positive definiteness of this lower bound suffices by the Schur complement criterion. Outer products are formed only when all current entries have magnitude below $2^{30}$. The products and the subsequent subtraction fit in signed 64 bits.
* Whenever this sufficient test is inconclusive, the program returns to the original integer matrix. It uses fraction-free symmetric elimination with Python integers, checking exact division and positivity of every leading principal minor. The twelve shared records for the relaxed diameter bound use this latter test directly.

All inequalities, including those for the explicit arrow relaxation, are checked exactly. Differences in numerical linear algebra can affect the search for candidates but cannot make a false matrix inequality pass.

## Upper witnesses

The first coordinate table in the program gives fourteen integer triples. The code tests every triple of labels for support of the convex hull. Every supporting triple must be nondegenerate, with exactly those three labels on its plane. Every facet contains such a triple. The tests find 24 triangular facets using all fourteen points, so all are vertices.

The positive volume and the supporting-plane checks establish full dimension. The arithmetic mean of the vertices is interior. The verifier translates by that point and scales by 14, then cones each facet from the new origin. In the scaled coordinates each absolute determinant is six times the corresponding volume. Weighting one quarter of the facet vertex sum by these determinants gives the exact volume centroid. The program keeps a common positive denominator in the radial vectors. The 36 edges are the pairs in the supporting triangles. The unscaled volume is $216973/6$ and the volume centroid is
$$G=(-26727889,1583918,254078)/867892.$$
At vertex 0 every incident edge has negative slope. At each of the other thirteen vertices some incident edge has positive slope. This gives exactly one unstable vertex.

The same tests with the corresponding number of vertices also check two further examples. The coordinates in `SIX` give a fourteen-vertex solid with a tree of height six and volume $504911256939/6$. The coordinates in `SYMMETRIC` give a fifteen-vertex solid with a half-turn about the first coordinate axis, volume $75762752/6$ and centroid $(72029795/75762752,0,0)$. For these two examples the code checks a positive slope to a specified parent along an edge at every nonroot vertex and finds depth six. It also checks that no allowed step between any two vertices can increase the assigned depth by more than one. Thus even allowing steps along nonedges, the shortest possible tree height is six. The symmetric example attains the rotational height bound.

## Provenance

* [Bozóki, Domokos, Papp and Regős](https://arxiv.org/abs/2401.17906) give the blocker-tree approach. [Liuning Peng](https://hexagonmath.org/pdf/2612.01593v1) obtained the interval 11 to 14. See also [PR 298458](https://github.com/lefttosolve2/open-math-agents/pull/298458) for the ordinary cone moment argument and axial splitting, and [PR 297305](https://github.com/lefttosolve2/open-math-agents/pull/297305) for a quantitative refinement.
* The earlier exclusion through diameter five in [PR 288843](https://github.com/lefttosolve2/open-math-agents/pull/288843) motivated the diameter question. The relaxed bound here uses five marked positions and the simultaneous decomposition of volume fractions across mixed and ordinary partitions. The exact nine-edge bound uses a separate slope integral and three different reference positions. The integer coefficients and reconstruction code were produced for this submission. The search used semidefinite programs, including a custom primal-dual interior point solver and Clarabel. No optimizer or previous certificate file is required for verification.
* The upper examples were found by optimizing two planar chains, varying their out-of-plane coordinates and searching nearby integer configurations. The low-face constructions of [PR 328705](https://github.com/lefttosolve2/open-math-agents/pull/328705) informed the search. Earlier 14-vertex examples include [Claudio Mattioni's constructions](https://zenodo.org/records/24286668).
