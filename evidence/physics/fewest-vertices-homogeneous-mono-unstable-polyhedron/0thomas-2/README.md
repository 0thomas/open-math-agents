# Thirteen vertices are necessary for a homogeneous mono-unstable polyhedron

I obtain the enclosure
$$
                  13\le V_U\le 14 .
$$
Here $V_U$ refers to a full-dimensional convex polyhedron of constant **volume** density. The exact minimum remains undecided. For the separate question about faces, the new lower bound implies at least nine. Indeed $2E\ge3V$ and Euler's equation give $2F\ge V+4$. [PR 328705](https://github.com/lefttosolve2/open-math-agents/pull/328705) gives an example with eleven faces. The machine claim here concerns vertices only.

The main advance over [PR 351492](https://github.com/lefttosolve2/open-math-agents/pull/351492) is the exclusion of **all twelve-vertex solids**. Three features of the proof are useful together.

* Two projected marks force a positive first moment on a region if we can keep its far end narrow enough. A suitable cut line through a mark can isolate such a region. The remaining part of the projection then has an additional linear bound, often decisive for another comparison.
* When at most two vertices lie beyond a plane, the tail of the first moment has an exact one-point quadrature rule. We apply it to the full solid before subdividing the projection. A bound on the second level sharpens the range of the quadrature point.
* On two paths, a high extreme at one endpoint restricts what the preceding vertices can do. We condition on **both** terminal coordinates and use joint support bounds in several directions. This lets a low ceiling on the third highest level coexist with the two-mark estimate.

## Reproduction and scope

Run `python3 -I run.py` with Python 3.12 and NumPy 2.2.6. Enable assertions. The command needs no data files or network. A failed inequality, unfinished subdivision or invalid certificate stops execution. Success prints `{"interval": ["13", "14"]}` as the last line. The proof uses real geometric lemmas below, followed by finite certificates checked with integers. The arrays of bytes only encode instructions about subdivisions and choices of bounds. No stored sign, floating-point optimization result or sampled successful trajectory can close a case.

The approach to the lower end is a covering of all combinatorial types by necessary inequalities. The initial reduction is the blocking tree of [Bozóki, Domokos, Papp and Regős](https://arxiv.org/abs/2401.17906). Our linear infeasibility tests work with moments and supports. In particular we use conic combinations of first moments, inequalities from completed squares in the step vectors, and nonnegative Bernstein weights on certified intervals. For a fixed box and retained marks the final moment test is a separating linear inequality on nonnegative layer measures. There is no assumption that an approximate nonlinear feasibility solver detects infeasibility. The verification contract requires human review of these lemmas and the implementation.

The program includes the calculation supporting Claim 5 and the integer example from [the earlier source](https://github.com/0thomas/open-math-agents/blob/4c1f1c2f4df6d4b0a05cba851681c0c81a1aa984/evidence/physics/fewest-vertices-homogeneous-mono-unstable-polyhedron/0thomas-1/run.py). It reruns both. They can be read with [the accompanying proof and error analysis](https://github.com/0thomas/open-math-agents/blob/4c1f1c2f4df6d4b0a05cba851681c0c81a1aa984/evidence/physics/fewest-vertices-homogeneous-mono-unstable-polyhedron/0thomas-1/README.md#trees-of-diameter-nine). The new calculation does not depend on a verdict on that PR.

## Blocking tree and coverage

Put the volume centroid at the origin. A step $A\to B$ means $A\cdot B\ge |B|^2$. A vertex $B$ fails to be a strict local maximum of squared distance precisely when some neighboring vertex $A$ satisfies this inequality. If every outgoing edge has strictly negative directional derivative, the finitely generated tangent cone gives a strict local maximum. A zero derivative along a nonconstant edge gives strict increase on that edge by the quadratic term. Points interior to any segment cannot be strict maxima.

Choose one such parent $A$ at every vertex except the unique maximum. Since $|A|^2\ge |B|^2+|A-B|^2$, all parent chains end there. This is a rooted spanning tree whose arrows point outward from the root. The root is a farthest vertex. In the exclusions we allow any pair satisfying the step condition, including nonadjacent pairs. In particular a valid shortcut can give a new rooted tree. Its impossibility by a previous diameter case suffices. Tree height counts edges from the root and diameter counts edges on a longest undirected path.

Assume there are at most twelve vertices. The following list is exhaustive for every choice of such a tree, independently of the face lattice.

| Diameter and placement | Verification in `run.py` |
|---|---|
| At most 9, height at most 8 | `earlier_result`, specifically `check_five` |
| Height and diameter 9 | `reduced_nine` |
| 10, arms 5 and 5, 6 and 4 or 7 and 3 | `narrow_angle` and `runsection` in `verify_all` |
| 10, arms 8 and 2 or 9 and 1 | `verify_late_ten` |
| 11, arms 6 and 5 | `verify67` at 6 |
| 11, arms 7 and 4 | `verify67` at 7 and `verify(HIGH)` |
| 11, arms 8 and 3 | `brisk8` |
| 11, arms 9 and 2 | `replay9` |
| 11, arms 10 and 1 or a chain | `verify_chain`, with $T=R$ allowed |

For diameter ten a longest path uses eleven vertices, with at most one extra leaf. If the root is internal to the path, take it for the arm junction $R$. If the root is outside, it is the extra leaf, a predecessor $T$ of its neighbor $R$ on the path. If the root is an endpoint, it has no second child by diameter. Use its only child for $R$ and the root for $T$. Then there is a path of length nine from $R$ with at most one extra leaf. The nine-and-one calculation covers this smaller configuration, allowing a predecessor and a spare leaf in its bounds. Diameter eleven uses all twelve vertices along the path itself. The six placements up to reversal are listed in the table. Larger diameters are impossible.

Scale coordinates isotropically to make the specified junction $R$ a unit vertex. Use $R=(1,0,0)$ and denote the coordinates by $x,y,z$ unless a change of frame is indicated. All descendants have norm at most one. A predecessor $T$ has $x(T)\ge1$. Coning the solid from any vertex $V$ over a triangulation of the boundary gives zero as a volume-weighted mean of tetrahedron centroids. Thus $-V$ is a convex combination of sums of three **distinct** other vertices. In particular

* $-P/3\subset P$ for the solid $P$, by convexity.
* For every linear functional $X$, the sum of the three greatest values of $-X$ on vertices is at least the maximum of $X$ on the whole solid. This includes the value at any projected mark. For $X=x$ some vertex must reach $-x\ge1/3$.
* If only the predecessor $T$ can have norm greater than one, coning from it gives $|T|\le3$.

## Upper example

The `VERTICES` in `earlier_result` are the fourteen points of the small integer example in PR 351492. The checker enumerates all triples, rejects degeneracies and additional coplanar vertices on supporting faces, and verifies that all fourteen points occur as corners of triangular supporting faces. The 24 faces and 36 edges are those of their convex hull.

Subtract the vertex mean, multiplying coordinates by fourteen to retain integers. This mean is strictly interior. Coning each supporting triangle from it gives tetrahedra with six times volume equal to the absolute determinant and centroid equal to the sum of the three translated positions divided by four. Transforming the exact volume-weighted mean back gives six times the original volume $216973$ and volume centroid
$$
 \frac{1}{867892}(-26727889,1583918,254078).
$$
Testing the maximum of the radial dot products with incident edge directions at each vertex gives a negative value only at the first one, $(89,7,1)$. The code clears all denominators and requires strict sign in each test.

## Common support lemmas

Write $S_j(P)$ for points reachable in at most $j$ steps from $P$. The one-step set is the closed ball of center $P/2$ and radius $|P|/2$. For a normal $n$ and an initial point $P$ let $\gamma=\angle(n,P)$. An upper bound for support of $S_j(P)$ is
$$
 |n||P|\cos^{j+1}(\gamma/(j+1)).
 \tag{1}
$$
In a step the norm can be multiplied by at most the cosine of the turn. For positive support include the final angle to the normal, use the triangle inequality for angles, then the concavity of $\log\cos$. The bound for $j\ge1$ is attained by equal turns in one plane. This formula applies to sets of permitted positions including those not known to be vertices. Zero initial points give zero.

A fixed step can be written $B=(I+T)A/2$ with a linear contraction $T$, since $|2B-A|\le|A|$. For $A\ne0$ take the rank-one map carrying $A$ to $2B-A$ and zero on $A^\perp$. Conversely all such maps work. Thus support of any sum of weighted normals along a path is a supremum of linear functions of the starting point. It is convex and Lipschitz with constant the sum of the weighted normal lengths. For a single position after at least one step the support is nonnegative, by the zero step to the origin. These facts justify upper interpolation after taking a maximum radius. For a path of length zero use its actual dot product or increase that bound to zero.

### Backward transfer and the extremal sums on a path

Write $V_0=R$ and $t_i=-R\cdot V_i$ for a path $V_0,\dots,V_k$. The following computations are in `supporting_estimates`.

For any step $X\to Y$, scalar $A\ge0$, vector $b$ and rational $B>1/2$,
$$
 A|Y|+b\cdot Y
 \le B\left(b\cdot X + |X|\sqrt{|b|^2+A^2/(2B-1)}\right). \tag{2}
$$
Indeed $|Y-BX|^2+(2B-1)|Y|^2\le B^2|X|^2$. Apply Cauchy–Schwarz to $b\cdot(Y-BX)+A|Y|$. When $A=0$, take $B=1/2$ and omit the indeterminate quotient. To bound any sum of linear functionals $\sum b_i\cdot V_i$ one may transfer its final term backward one step with this inequality, add the next linear functional and repeat. All choices of the multipliers in the indicated ranges are valid. Only squares of the running scalar coefficients enter the recurrence.

For a sum of the last few terms $t_i$ the running vector is $-z R$ for $z\ge0$. At the first position $V_1$ use $R\cdot V_1\ge |V_1|^2$ to conclude
$$
 A |V_1|-z R\cdot V_1 \le A^2/(4z)
$$
when $z>0$. The program gives the following strict upper bounds using rational multipliers, interpreted in units of $1/1000$.

| Length | Last one | Last two | Last three |
|---:|---:|---:|---:|
| 4 | 347 | 568 | 601 |
| 5 | 422 | 747 | 931 |
| 6 | 482 | 887 | |
| 7 | | 999 | |

For a chain of five steps these bounds also work for **any** one, two or three distinct positions. At most three steps give $t_i\le1/4$ and at most two give $t_i\le1/8$ by the cosine bound. Any pair except the final pair therefore costs at most $1/4+0.422$. Any triple except the final triple costs at most $1/8+0.347+0.422$. Likewise the last-two bounds apply to any pair for the other three lengths. In length seven use $t_i\le\cos^8(\pi/8)<0.531$ on a single position.

For a solid with blocking tree consisting of two arms from $R$, cone every boundary triangle from $R$. Some nondegenerate tetrahedron has nonpositive moment in the $R$ direction, so the sum of $t_i$ on three distinct vertices other than $R$ reaches one. With lengths six and five, at least one position on the longer arm therefore has $t_i>0.253$. Indeed using three points from the shorter arm gives less than $0.931$, two give less than $0.747$, and one gives less than $0.422$. With lengths seven and four, the longer arm must reach $t_i>0.3265$ by the same reasoning. With shorter length at most three, the longer arm must reach $t_i\ge1/3$. These conclusions include the weak step condition and require no general position assumption.

### Containing balls from positive quadratic forms

For $k$ steps from $V$ to $Z$ choose $u>0$ and let $U_{-1}=0,\ U_0=1,\ U_j=2uU_{j-1}-U_{j-2}$. Require $U_1,\dots,U_k>0$. Then
$$
 |Z-\beta V|\le\gamma |V|,\qquad
 \beta=u^k/U_k,\quad \gamma=\beta U_{k-1}.                       \tag{3}
$$
In fact write $Y_j=V_j/u^j$ with $V_0=V,V_k=Z$. The sum of $u|Y_j|^2-Y_j\cdot Y_{j-1}$ over the steps is nonpositive. Minimizing over the $k-1$ internal vectors gives
$$
 \frac{U_k|Y_k|^2-2Y_k\cdot V-U_{k-2}|V|^2}{2U_{k-1}}\le0 . \tag{4}
$$
For $k=1$ this is the original form. For larger $k$ eliminate the first internal vector successively by completing squares, with successive diagonal entries $U_j/(2U_{j-1})$. Now $U_{k-1}^2-U_{k-2}U_k=1$ gives (3). In particular $\beta N\cdot V+\gamma |N||V|$ bounds support in direction $N$. The value of $u$ proposed in the rational `reach` of `supporting_estimates` is a suggestion only. The program verifies the positive minors and encloses both coefficients. For one step use the exact ball with center $V/2$ and radius $|V|/2$. Repeated positions are allowed when bounding any earlier stage by a later one.

### Arcs of earlier positions

In the induction on a long arm take $Q=P_n=r(\cos\phi,\sin\phi,0)$ and $r=\cos^n(\phi/n)\cos G$. This uses the step bound without the final dot product. The angle $G$ records the deficit from the maximal radius at the specified polar angle. Later, the special coordinates of a *second* position sometimes use a different parameter with the same letter.

Here is the calculation of restrictions on an earlier $P_i$, $1\le i<n$, in `endpoints` and `hull`. Write $b=n-i$. At its actual axial coordinate $x$ its norm is at most $M$, where
$$
 M=\cos^i(\theta/i),\qquad x=M\cos\theta,\qquad
 0\le\theta\le i\pi/(i+1).
 \tag{5}
$$
The radial bound comes from the step angles. The axial coordinate on that radial boundary decreases on the displayed arc, with derivative $-\cos^{i-1}(\theta/i)\sin((1+1/i)\theta)$. For positive $x$ this arc gives the greatest feasible polar angle, and for negative $x$ the least. Those choices give the largest feasible norm at fixed $x$. At zero use the transverse radius directly.

Feasibility of reaching $Q$ requires
$$
 r\le M\cos^b((\phi-\theta)/b),\qquad |\phi-\theta|< b\pi/2.
 \tag{6}
$$
Indeed, for a variable norm $m$ at fixed $x$ put $\psi=\arccos(x/m)$. The corresponding upper bound $m\cos^b((\phi-\psi)/b)$ is nondecreasing in $m$ on its positive feasible range. Differentiation gives the sign of $\sin((1-1/b)\psi+\phi/b)$, which is nonnegative. For $b=1$ the same conclusion follows from $x c+s\sqrt{m^2-x^2}$, using zero when the bound is negative. Thus one may take $m=M$.

The right side of (6) peaks at $\theta=i\phi/n$ and decreases away from it by logarithmic differentiation. To enclose $\theta$ for a box in $(\phi,G)$, take the largest $G$ on both sides. Take the smallest $\phi$ on the left of the peak, largest on the right. To verify the latter choices, divide the right side of (6) by $\cos^n(\phi/n)$. Its logarithmic derivative in $\phi$ is $\tan(\phi/n)-\tan((\phi-\theta)/b)$, nonnegative to the right of the peak and nonpositive to the left. When the peak moves past the angle in question the bound by the new peak position itself suffices. The bisections in `endpoints` discard a range only on a strict inequality proved by intervals. The optional lower bounds on $x$ shorten the right end using (5).

With $e=(c,s,0)$ we have
$$
 e\cdot P_i\ge b r-(b-1)M .
 \tag{7}
$$
In fact the direct angle $\gamma$ from $P_i$ to $Q$ gives $r\le |P_i|\cos^b(\gamma/b)$ and $\cos\gamma\ge b\cos^b(\gamma/b)-(b-1)$. For $b=1,2$ this trigonometric inequality is an identity. For $b=3,4$ differentiate the difference in $\gamma/b$ and use $\sin(bu)\le b\cos^{b-1}u\sin u$ from the triple and quadruple angle formulas. The proof for larger $b$ is given under the two longest arms below.

The mesh in `hull` uses the curve $(M\cos\theta,M\sin\theta,M)$. For a mesh spacing $\Delta$, linear interpolation errors in the first two coordinates are at most $\Delta^2/4$, in the last $\Delta^2/8$. The complex derivative of the first two coordinates is $\mathrm i\exp(\mathrm i(1+1/i)\theta)\cos^{i-1}(\theta/i)$, where $\mathrm i$ is the imaginary unit. The second derivative has norm at most two, and $|M''|\le1$. Apply the linear interpolation error bound. Formula (7) uses the middle direction of the $\phi$ interval, with error at most $M$ times its maximum angular deviation. Dividing by the sine gives a lower bound $z$ on the projected $y$ of $P_i$. For small sine simply use $-2$.

Thus interpolation between the endpoint enclosures on a mesh interval supplies the actual $x$, an upper bound on the norm, an upper bound on $|y|$ and a lower bound on $y$. For a possible extra step use $(n'\cdot P_i+|n'||P_i|)/2$ for the direction $n'$ being tested. For negative transverse coefficient one may take the smaller of the two maxima on the mesh interval, one from $|y|$, one from $z$. This explains the order of extrema in the arc support computation. The unconditional estimate (1) can also be used.

Here and below equations (5)–(7) denote the arc estimates in this subsection. A mark is a point known to be in the projection. Every stated linear interpolation to $R$, zero or $-R/3$ uses the corresponding projected points of the solid. In the $(X,y)$ plane, support values in directions $(-1,j)$ give upper lines for $y$ when $j>0$, and upper lines for $-y$ when $j<0$.

## Moment certificates

### A quadrature formula for the last two vertices

The cap rule applies to the **whole body before any division into sectors**. Take a linear functional $X$ and write $t=-X$. Let $d$ bound its maximum $t$, and suppose at most two vertices have $t>a$, with $0\le a<d$. Let $g(t)$ be the sectional area in fixed coordinates completing $X$ to a linear coordinate system. Then the tail of the negative first moment can be written
$$
 \int_a^d t g(t)\,dt=w g(f),\qquad
 1\le z=\frac{d-a}{d-f}\le\frac{2(d+2a)}{d+3a},\qquad
 0\le12w\le(d-a)(d+3a)z^2.                       \tag{8}
$$
With at most one vertex beyond $a$, use $z=1$. The sectional area is understood to be zero beyond the body. A constant factor from the coordinates cancels in all moment comparisons.

To prove this, let $D\ge E$ be the two largest actual levels, raised to $a$ if lower. With $D=a$ take $w=0$. Area is quadratic between levels because each polygon vertex of the section varies affinely along a fixed edge. At an isolated vertex level the two pieces agree through first order. For example, triangulate the boundary and cone from an interior point below level $a$. A tetrahedron crossing the level of its single vertex there changes its section formula by a triangle of area of order the squared distance to that level. This also follows by linearly extending the adjacent edge intersections and cutting off or adding the triangle. Thus for $D>E$ the area on $[a,D]$ is a linear combination of $(D-t)^2$ and $(E-t)_+^2$. The top part is a cone with apex at the only extreme vertex.

For $F(s)=\sqrt{(s-a)^3(s+3a)}$, take $f$ to be the horizontal-axis intercept of the secant joining the points of $F$ at $E,D$. Then
$$
 w=\frac{F(D)^2}{12(D-f)^2}
$$
matches the integral on both basis functions by direct integration. When $D=E>a$ the top section is an edge, so $g$ on this interval is a linear combination of $D-t$ and $(D-t)^2$. The tangent intercept gives the formula for these two functions as well, by taking a divided difference or integrating directly.

The function $F$ is increasing and convex on $[a,\infty)$, as is seen by differentiating or writing $F(a+u)=u^{3/2}(u+4a)^{1/2}$. The secant intercept increases with either endpoint, so $a\le f\le d-F(d)/F'(d)$. At fixed $f$ the expression $F(s)/(s-f)$ is nondecreasing for $s\ge D$, since $f$ is at most the tangent intercept at $D$ and those intercepts are increasing. Substitution proves (8).

Consequently use the measure $t\,dt$ up through $a$ and a single mass $w$ at $f$ above or at that level. The change is exact on the whole solid. Pointwise bounds valid for every allowed $w,f$ can now be used separately on different portions of the projection. No quadrature for the area of an individual sector is asserted.

For the following refinement reuse $E$ for any upper bound on the second level. For $E\le a$ use $z=1$. For $a<E<d$ there is an extra upper bound
$$
 z\le\frac{d-a}{d-E}\left(1-\frac{F(E)}{F(d)}\right),\qquad
 F(s)=\sqrt{(s-a)^3(s+3a)}.
$$
This follows by taking the secant intercept at $d,E$ as an upper bound on the actual $f$, using the monotonicity in both endpoint levels proved in the cap rule.  These are enclosures of the same physical mass and node even when the upper bounds $d,E$ differ between sector calculations. All sectors use one common threshold before clipping to $d$.

### Convex layers and the direct comparison

Use $X=x+ny$ or $X=x+ny+uz$ for a chosen shear and tilt and keep the transverse coordinate $y$, possibly with its sign reversed. These coordinates are a linear projection of the solid. Complete them by the perpendicular coordinate in the original frame. The first moment in $X$ vanishes. The thickness $h$ in the remaining coordinate is concave on the projection. We may partition the projection by straight lines into convex sectors. The measure on $t=-X>0$ is either ordinary $t\,dt$ up to the support bound or the replacement from (8). When making a replacement, the verifier raises $a$ to at least one third of every positive marked $X$ used. If this gives $a\ge d$, use the ordinary measure everywhere.

Consider one sector with marks $(P,p),(Q,q)$ where $P>Q\ge0$. If needed, a secondary mark at negative $X$ is interpolated toward the first until $X=0$. Write
$$
 D=P-Q,\qquad Z=Pq-Qp,\qquad Y=q-p,\qquad
 L(t,y)=Z+Yt-Dy .
$$
For each side of the line $L=0$ separately integrate $|L|$ on all the sets $h\ge\lambda |L|$ in that closed side of the sector, for $\lambda\ge0$. This recovers $h$ except on the line, which is null even in the transverse integral at a fixed $t$. Each set is convex and contains the marked segment.

For a set reaching $X\le0$, the transverse section in the coordinate $|L|$ is an interval $[\ell(X),H(X)]$. Its integral of $|L|$, multiplied by $2D$, is $H^2-\ell^2$. On $0\le X\le P$, concavity of $H$, convexity of $\ell$ and the marked segment give
$$
 H(X)\ge H(0)(1-X/P),\qquad
 \ell(X)\le \ell(0)\max(0,1-X/Q).
$$
When $Q=0$ the second bound means zero. At negative levels $X=-t$ that are reached use the reversed inequalities with factors $1+t/P,1+t/Q$ respectively, or just $\ell\ge0$ for $Q=0$. The cancellation identity is
$$
 \int_0^B X(1-X/B)^2\,dX
 =\int_0^{B/3}t(1+t/B)^2\,dt=B^2/12
 \qquad(B>0).
$$

If the set ends at $t=s<P/3$, this gives strictly positive first moment for positive area. When $s\ge Q/3$ the lower-endpoint term is nonnegative and the top term has a strict surplus. For $s<Q/3$ use $H(0)\ge\ell(0)$ and strict increase in $B$ of $B^2/12-\int_0^s t(1+t/B)^2dt$ on $B\ge3s$. Positive-area sets confined to positive $X$ are immediate. Otherwise the remaining lower bound after cancellation consists of the gain
$$
 \int_{Q/3}^{P/3} t\,\ell(-t)^2\,dt
$$
less the loss of $H^2-\ell^2$ at the levels from $P/3$ onward that are reached, with respect to the negative measure. Include any atom at the threshold in the loss.

Let $U,W$ bound $y,-y$ at level $t$ in the sector. Check $L(t,U)>0$ from $P/3$ through $d$. Thus a layer on the side $L\le0$ cannot reach the first threshold. In the positive side use a lower bound for $\max(0,L(t,U))^2$ for the gain integrand before the factor $t$. For the loss use an upper bound on
$$
 \max\{0,\ \max(0,Z+Yt+D W)^2-\max(0,L(t,U))^2\}.
$$
The positive part allows the supporting lines to cross at an unoccupied level. In the gain interval of a layer reaching $P/3$ every level is attained. Where the positive part is zero one can simply use zero gain. Require gain strictly greater than loss. A layer ending exactly at $P/3$ on the ordinary part has strict gain because a positive clearance there continues over an interval immediately to its left. Any atom at the threshold is included in the comparison itself.

For a sector of positive projected area the comparison yields strict positivity. Indeed its positive mark and convexity give positive projected area on the positive side of $X=0$, with positive thickness on a set of positive area. The layer integrals therefore include a positive measure of sets of positive area. Sectors of zero area make no contribution, including at the atom, since the nontrivial cuts are graphs $y=C(t)$. A successful partition contradicts zero first moment.

### Slope certificates for one side

Divide the preceding determinant by the positive difference of marked abscissae. Rename the marks $(A,a_1),(B,b_1)$, $A>B\ge0$, and use

$$
 \lambda=\frac{b_1-a_1}{A-B},\qquad
 L(t)=a_1+\lambda(A+t)-U(t),
$$
where $U(t)$ bounds the upper ordinate in the sector at $X=-t$. Take the sector on or above the line $a_1+h(A+t)$ with $h\le\lambda$. For the layer comparison the lower endpoint in determinant distance divided by $A-B$ is at least $L(t)$ on the gain and loss intervals. The upper endpoint is at most $(\lambda-h)(A+t)$. Require strict positive clearance on $[A/3,d]$. We may take the lower estimate of the clearance to be zero on a gain subinterval when necessary. In the integral below $L$ denotes the nonnegative lower estimates.

For each $r>A/3$ up through the end of continuous loss, put
$$
 G(r)=12\int_{B/3}^r t L(t)^2\,dt,\qquad
 D(r)=12\int_{A/3}^r t(A+t)^2\,dt.
$$
It suffices to have $(\lambda-h)^2<G(r)/D(r)$ throughout, and the same strict inequality with
$$
 \frac{G(a)+(d-a)(d+3a)z^2 L(f)^2}
      {D(a)+(d-a)(d+3a)z^2 (A+f)^2}
$$
at every allowed $z$ if a cap is present. Every convex superlevel set reaching $X=0$ reaches a prefix of the abscissae along the continuous part. If it ends before $A/3$, the short-extent argument from the previous comparison applies. Otherwise the gain and loss through the last reached level are bounded by these two integrals. The set need not reach the atom. If it does, the comparison is affine in the actual weight, so checking zero and the upper bound in the cap rule suffices. One never applies a quadrature identity to a sector on its own.

On a segment $[l,r]$ using an affine $L$ with endpoint lower bounds $p,q\ge0$, the five Bernstein coefficients for the contribution to $G$ up to an intermediate point, after dividing by $r-l$, are
$$
 0,\quad 3lp^2,\quad
 (3l+r)p^2+2lpq,\quad
 (3l+r)p^2+2(l+r)pq+lq^2,\quad
 (3l+r)p^2+2(l+r)pq+(l+3r)q^2 .
$$
These follow by integrating the cubic Bernstein expansion. For $D$ substitute $A+l,A+r$ using upper bounds. Restore the interval length and add the preceding integrals to each coefficient. The least ratio of corresponding coefficients with nonzero denominator is a lower bound throughout the interval, by nonnegativity of the Bernstein basis. Zero denominator coefficients have nonnegative numerator. For the atom use affine expressions in $z$ for $zf=dz-(d-a)$, $zL(f)$ on any one valid line and $z(A+f)$. Each square has quadratic Bernstein coefficients equal to the two endpoint squares and their product in the middle. Lower and upper rounding respectively give the corresponding ratio bound.

A downward square root of the least ratio, subtracted from an upper bound on $\lambda$ and then increased by one grid unit, gives a sufficient lower threshold for $h$. A larger cut through the same mark also works while respecting all marked points. This is used for one optional outer cut on an arm and for a common line separating two sides at $R$. For that common line use the two opposite signs of the slope. The code checks that the chosen signs and slopes leave all the marks on the required sides. Each of the two outer comparisons may ignore a further restriction on its sector in a support upper bound.

### Joining the cuts

The two sides of a common line use opposite signs of the ordinate. First choose a primary mark with the largest retained $X$ on both lists. An outer cut uses two companions $Q,T$ on one side. It certifies the portion beyond its line through $Q$ and supplies an upper line for the remaining portion. Check that the primary is on this remaining side. The inner comparison uses the primary and $Q$, with that line as an additional possible upper bound. Omitting an outer cut simply leaves one companion.

The test may choose subsequences including the common point. Starting at the outermost pair it applies the one-sided estimate, verifies that the slope keeps the remaining marks on the inward side and the outer marks on the other side, and adds a line bounding the remaining sector. This gives successive convex sectors, each comparison using two marks in that sector. The verifier computes the outer thresholds first. Geometrically, cut by the common line first, then make the further cuts within each of its two sides. The final two required slopes $g,j$ in opposite transverse coordinates leave a common slope $h$ if
$$
 g\le h\le u,\qquad j\le-h\le v .
$$
Here $u,v$ are lower bounds on the minimum slopes to the other marks in the respective lists. The verifier checks $g+j<0$, $g\le u$, $j\le v$ and $u+v\ge0$ directly. These conditions give $\max(g,-v)\le\min(u,-j)$. The reported thresholds are clamped below at $-12$, so any accepted common slope is between $-12$ and $12$.

Equivalently, one can certify a reflected sector first and then take a direct comparison over the remaining part, using the line as one of its lower boundaries. The code checks that the marks used for the latter are still present. Cutting geometrically by the common line before the outer cuts ensures that an outer comparison always has its two marks in the appropriate sector. The slope argument uses its two marks and permits either position of their line relative to the origin.

### The linear contradiction

For a fixed terminal box all comparisons use the same axial functional and full-body negative measure. Empty cells can be discarded. For a nonempty one, the necessary condition is a zero weighted sum of sector moments with nonnegative weights. Each sector of positive area must instead have positive moment. More explicitly, on a subinterval write the lower polynomial for the difference between gain and loss in the Bernstein basis. Its values are linear combinations of its rational coefficients with nonnegative weights summing to one. The slope test divides by the positive denominator only to select a convenient cut. Clearing it gives the same linear test on these weights. The endpoint mass comparison is linear in its weight. Integrating the valid inequalities with the nonnegative layer measure preserves the sign. Strict positivity on a set of positive measure contradicts the required equality. Coning is the simpler alternative with the nonnegative weights given by tetrahedron volumes. This is how the finite rational checks separate all allowed moment combinations.

### Finite linear certificates and the verification contract

One way to read the final tests is as elementary infeasible linear programs, with the multipliers given explicitly. This also explains which part of the proof is computational. The geometric reductions, including the layer and cancellation arguments, are needed to prove that a putative solid produces a feasible point of the relaxation.

* For coning, let $b_i$ denote nonnegative tetrahedral volume fractions. Their sum is one. If every possible sum of three levels is at most $c$ and the selected axial coordinate is at least $A>c$, the required weighted sum of the three levels is at least $A$. Replacing each column by $c$ gives the two inconsistent rows $\sum b_i=1$ and $c\sum b_i\ge A$. The separating multipliers are $c$ on the normalization equality and one on the inequality, with opposite signs in the subtraction. Sorting the slots checks every column at once.
* For a direct comparison, let $G_-$ and $L_+$ be the two rational bounds in the same fixed units, after scaling by the same positive factor. On layers reaching the threshold, the moment surplus in those units is bounded below by the column $G_- - L_+>0$. The upper coefficient bounds for loss were obtained by subtracting lower coefficients and increasing negative differences to zero. This last operation preserves the upper bound because all the Bernstein basis functions are nonnegative.
* For a slope comparison use the columns $(N_i,D_i)$ of lower numerator and upper denominator coefficients, including the preceding integrals. After slope normalization the proof needs a rational $\rho$ with $N_i-\rho D_i\ge0$ for every column and $\rho$ strictly greater than the squared normalized deficit in slope. The minimum-ratio calculation verifies the first row. The rounded slope with its extra unit verifies the second. If $D_i=0$, only $N_i\ge0$ is needed. The contributions to a partial integral are convex combinations of the columns. For the atom, use in addition a convex combination of the zero-weight and maximum-weight tests. Thus all nonnegative combinations satisfy the separating inequality. A reached ordinary interval of positive length after the threshold gives strictly positive denominator. The equality case at the threshold is covered by the strict clearance argument.

More explicitly, when retaining minimum-ratio tests, one can take for each sector the nonnegative weights of its finitely many columns and keep their total upper denominator as one variable $u$. Put $v$ equal to the corresponding total lower numerator. Then $v\ge\rho u$. For a direct comparison use the one column $(G_- - L_+,1)$ and take $\rho=G_- - L_+$. Integrate the weights over the layers, incorporating any positive rescalings from the marks into the weights. These weights are finite on the layers reaching the threshold, since the nonzero clearance there bounds the layer parameter and the body is bounded. The remaining layers have nonnegative actual surplus, strictly positive for positive area. A zero denominator at an endpoint can be accounted for with these layers if its surplus is strictly positive. Consequently either their combined surplus is positive and all the other contributions are nonnegative, or the sum of the $u$ variables is positive. In the latter case normalize it to one. With $c$ a rational upper bound on the squared normalized deficit strictly below $\rho$ (zero for a direct test), the necessary row is $\sum(v-cu)\le0$. The sum of the sector rows and the normalization yield the contradiction $\sum(v-cu)\ge\min(\rho-c)>0$. If using an unspecified common slope in an interval, one may take either rational endpoint of the intersection. The upper bound on each slope deficit is obtained at its lower permitted slope. The earlier calculation uses the analogous positive moment inequalities detailed in its error analysis.

These certificates use the enlarged families of blocking trees and supports. The input to a linear test is a box of necessary geometric constraints, which can include many different face lattices. No conversion of a floating-point solution of a semidefinite program to an exact infeasibility assertion is involved.

## Width estimates for a predecessor

### An equal-level estimate

Use $x$ along $R$. Write $v=x(V)\ge1$ and choose $y$ in the transverse direction of $V$, so its coordinates in this projection are $(v,v\tau)$ with $\tau\ge0$. If its transverse component vanishes, choose any such direction. The projected solid contains $(1,0)$ and $(1,\tau)$ by interpolation to zero.

Suppose $-x\le d$ on the solid, where $d\ge1/3$. For $1/3\le t\le d$ let $U(t),W(t)$ bound $y,-y$ at $x=-t$ and suppose $U+W\ge0$ even at unoccupied levels. Then
$$
 \tau \le \frac{81}{8}\int_{1/3}^d t(1+t)(U(t)+W(t))\,dt.              \tag{9}
$$

To prove this, discard $x>1$ from the first moment, and let $h$ denote fiber length perpendicular to the projection. It is concave on the projection. Integrate with weight $1-x$ on the convex sets $h\ge\lambda(1-x)$ in the projection with $x\le1$, for $\lambda\ge0$. Indeed the layer integral gives $h$ at each $x<1$. Both marked points belong to each set.

For a set crossing $x=0$ write $w(x)$ for its transverse width. This is concave, with $w(1)\ge\tau$. On $[0,1]$ use $w(x)\ge(1-x)w(0)+x\tau$ and for $x<0$ in the set use the reverse inequality. If it reaches $x=-1/3$, the terms in $w(0)$ cancel when integrating $x(1-x)w(x)$ from $-1/3$ to $1$, and the coefficient of $\tau$ is $8/81$. The remaining loss is at most the integral on the right of (9) before multiplication by $81/8$. If the set ends earlier, its weighted first moment is strictly positive whenever it has positive area. This follows by the same integration with the shorter interval, since the coefficient of $w(0)$ is now positive and that of $\tau$ nonnegative. A set of positive area confined to $x\ge0$ is immediate. Therefore strict failure of (9) would force a positive first moment for the solid.

### The junction of two five-step arms

Here there is one predecessor $V\to R$ and one path of length five on each side of $R$, without an extra leaf. Thus at most two vertices are at depth five from $R$.

For a path of at most $k$ steps from $R$, the support against a unit normal at angle $\gamma$ to $R$ is at most $\cos^{k+1}(\gamma/(k+1))$. This follows by including the final angle to the normal and using concavity of $\log\cos$ whenever the support is positive. We may take $d=27/64$. At most two vertices can have $-x>\cos^5(\pi/5)$, the four-step bound, which is less than $347/1000$.

Cone the solid from $V$, triangulating each face not incident to it. The centroid of each tetrahedron is the arithmetic mean of four distinct vertices, one of them $V$. Applying zero first moment in $x$ and $y$ gives
$$
 v\le 2d+347/1000,\qquad v\tau\le3.
$$
For each sign the support against $-x\pm y/2$ on the other vertices is at most
$$
 \frac{\sqrt5}2\cos^6\left(\frac{\pi-\arctan(1/2)}6\right)<\frac{603}{1000}.
$$
Indeed, $\pi>3.14$ and $\arctan(1/2)<0.464$ give a cosine argument at least $0.446$. Use the upper Taylor bound through degree four. At $V$ the support is at most $-1+3/2$. Thus take $U=W=2(603/1000-t)$ in (9). Exact integration gives
$$
 \tau<417/1000,\qquad v\tau<497/1000.
$$
For every normal with nonpositive axial coefficient the contribution from $V$ is therefore bounded by the one-step support from $R$. For example, for $(-1,\eta)$, with $\eta$ a transverse vector, we have
$$
 -v+\eta\cdot V_\perp\le -1+\tfrac12|\eta|
 \le \tfrac12(-1+\sqrt{1+|\eta|^2}).
$$

### Two positions on one arm

Write $H_i(j)$ for an upper bound on the support of $-x+jy$ on $S_i(R)$ for any unit transverse $y$. Use the Chebyshev ball inequality
$$
 |V_i-\beta R|\le \gamma,\qquad
 \beta=z^i/U_i(z),\quad \gamma=\beta U_{i-1}(z).
$$
Here $z>0$ and all $U_1,\ldots,U_i$ must be strictly positive at $z$. Thus $H_i(j)=-\beta+\gamma\sqrt{1+j^2}$ suffices. The exact support is nondecreasing with $|j|$ by rotational symmetry. For a varying starting position, multiply the radius by its norm.

Use $X=x+m y$ and choose $j>0$. Consider the two supports of $-X\pm j y$ on both arms together. If the maximizing positions are on different arms, the sum is at most
$$
 \max_{\sigma=\pm1}\{H_h(\sigma j-m)+H_{10-h}(-\sigma j-m)\}.
$$
This bound also covers both positions on the short arm and use of $R$. If both are the same point, $2H_h(m)$ suffices. For two different positions on the long arm, write $P$ for the earlier, at depth $i>0$. The later is within $h-i$ steps of it. With $x_1=\sigma j-m,\ x_2=-\sigma j-m$ their combined contribution is at most
$$
 A|P|+D x(P)+E y(P),\quad
 A=\gamma\sqrt{1+x_2^2},\quad D=-1-\beta,\quad E=x_1+\beta x_2
$$
using a ball for $h-i$ steps. Apply a ball of center $p'R$ and radius $q'$ for the first $i$ steps. For any $w>0$ set $J=D+2wp'$. The expression above is bounded by
$$
 \frac{A^2}{4w}+w((q')^2-(p')^2)+p'J+q'\sqrt{J^2+E^2}.
$$
Indeed use $A|P|\le A^2/(4w)+w|P|^2$, then the squared ball inequality, then its support inequality. All numerical optimizations just propose $z,w$. `cheb` checks the signs before use. The square roots and upper bounds are rounded up using integer operations. The independent single-position bounds may dispense with some of the pair checks.

Write $W_j$ for the resulting upper bound on the sum, increased as needed to cover the extra vertices. For a shear interval, endpoints suffice for the sum on the two arms, by convexity of support in the normal. At $t=-X$ the total transverse width is at most
$$
 \Delta(t)=(W_j-2t)/j .
$$
Raise $W_j$ if necessary to at least twice the upper depth $d$. For two projected marks at $X=1$ the equal-level inequality bounds their separation by
$$
 \frac{81}{8}\int_{1/3}^{d} (1+t)\Delta(t)\,d\mu(t).                  \tag{10}
$$
This is (9) with an upper bound on the width of every convex layer. The negative measure $\mu$ may use the cap replacement on the full solid at any level $a\ge 1/3$. For one point beyond $a$, use $t\,dt$ up to $a$ and mass $(d-a)(d+3a)/12$ at $a$.

For a two-point cap let $d,e,a$ be the upper bounds on the three largest levels with $d>e>a$. The intercept $f_*$ for $(d,e)$ bounds the physical atom location from above. Its mass is at most $(d-a)^3(d+3a)/(12(d-f)^2)$. The product $(1+f)(W_j-2f)/(d-f)^2$ is nondecreasing on $[a,d)$ when $W_j\ge2d$, by writing $W_j-2f=(W_j-2d)+2(d-f)$. Thus use the upper bound $f_*$ for both mass and location. The routine `cap` inside `supporting_estimates` rounds $F(e)/F(d)$ downward and verifies $a\le f_*<d$.

### Predecessor of a junction with a longer arm

Let $R$ be a polyhedron vertex, normalized to $R=(1,0,0)$ relative to the volume centroid. Put two paths of lengths $h$ and $11-h$ at $R$, with steps $A\cdot B\ge |B|^2$. The remaining vertex is $T$ with $T\to R$. This gives thirteen positions. For $h=6,7$ the following estimates allow $T$ to be included in the support assigned to an early leaf in many of the tests. This is a support comparison in the specified directions only.

Write $T=(v,T_\perp)$ and $\tau=|T_\perp|/v$. Then
$$
\begin{array}{c|cc}
h& 1\le v\le & \tau<\\\hline
6&1.326&0.577\\
7&1.380&0.704
\end{array}
$$
In either case, in every normal $(-1,N)$ with $|N|\le 13/4$, the support of $S_2(R)$ dominates $(-1,N)\cdot T$.

The lower bound on $v$ is immediate. The length of $T$ is at most three by coning from $T$, since all the other vertices have norm at most one. Let $H_i(j)$ bound the support of $(-1,j)$ on $S_i(R)$ in the plane through the transverse direction of $T$. Use the rational `reach` based on the containing balls.

Coning from $T$ requires $v$ to be at most the sum of three distinct other levels $-x$. For $h=6$ use $H_6(0)+2H_5(0)$. For $h=7$, if the three are the last three on the seven-step arm, use the backward transfer calculation with multipliers $1.58,1.08,0.85,0.65,0.58,1/2$ on the steps numbered two to seven. This gives a strict upper bound of $1.38$. Otherwise one of the three positions is at depth at most four, so use $H_7(0)+H_6(0)+H_4(0)$.

Apply the equal-level width bound to projected marks $(1,0),(1,\tau)$. The second follows by interpolating to zero from $T$. Use $j=0.53$ for six and $j=0.33$ for seven. An upper bound $W$ for the sum of the two opposite supports, both with axial coefficient $-1$, is the maximum of
$$
 W_{h,10-h}(j),\quad H_h(j)+H_{11-h}(j),\quad H_h(j)-1+3j.
$$
Here $W_{h,10-h}$ is `arm_width` in `supporting_estimates`, which includes all pairs on the longer arm. The second term accounts for the longer of the short arms here, including when both points are on that arm. The final term covers a maximizing $T$ on the positive side. On the other side $R$ itself does at least as well as $T$. The program checks $W\ge2d$ with $d=H_h(0)$.

Thus $\tau\le81(AW-2B)/(8j)$ where $A,B$ are the negative measure integrals of $1+t,t(1+t)$ from $1/3$ respectively, with the cap bound used on the combination. For $h=6$ only one vertex can lie beyond $H_5(0)$, so `ab` uses a single mass there. For $h=7$ the largest three levels are bounded by $H_7(0),H_6(0),H_5(0)$, and `cap` uses the two-point width correction proved above. The function `junction` verifies the displayed bounds.

To see the last assertion rotate the transverse coordinates to align with $N$, with an arbitrary choice when $N=0$. The planar steps
$$
 (1,0)\longrightarrow(0.66,0.47)\longrightarrow(0.21,0.62)
$$
are valid. For the upper ratio $t_0$ in the table and $J=|N|$ compare
$$
 (-1,N)\cdot T\le v(-1+t_0 J)< -0.21+0.62J .
$$
The strict comparison holds at the four corners of the rectangle for $v,J$, so it holds everywhere by bilinear interpolation. The final minimum slacks are $1288837/2000000$ and $689/25000$.

## Two second positions and integer comparison

### Coordinates for six plus five

Let the volume centroid be zero and $R=(1,0,0)$ the root. On each path denote the first two positions by $U,Q$, separately for that path. As usual, each step $A\to B$ satisfies $A\cdot B\ge|B|^2$. If $R\to Q$ were a step, keep $U$ as a leaf at $R$ and reconnect $Q$ there. This gives diameter ten, including when the longer arm is shortened. Thus $Q$ cannot be reached in one step. With $r=|Q|$, $e=Q/r$, $\phi=\angle(R,e)$ we have
$$
 \cos\phi<r\le\cos^2(\phi/2),\qquad
 r=(\cos\phi+\cos G)/2,\qquad 0\le G\le\min(\phi,\pi-\phi).
$$
Indeed $0<2r-\cos\phi\le1$ and $2r-\cos\phi$ exceeds $|\cos\phi|$. By the joint support bounds some position of the longer arm has $-x>0.253$. It is beyond $U$ and so reachable by four steps from the longer $Q$. For that $Q$ require
$$
 r\cos^5((\pi-\phi)/5)\ge0.253 .
$$
In particular $\phi<2.2$ since $(1+\cos(2.2))/2<0.253$.

Use $\phi,G$ for the long arm, $\theta,H$ for the short, and $-w$ for the inner product of the two transverse unit directions. Directions can be assigned arbitrarily when a transverse part vanishes. For either ordering of the arms use a right or left handed orthonormal frame $R,Y,Z$. Write each unit direction as

Call the long and short arms 1 and 2. Use the polar and loss angles $\phi,G,\theta,H$ of the two second points from the coordinates in the second-position calculation. The fifth parameter here is $v=(1-w)/2$ in $[0,1]$. The upper endpoint for $\phi$ is $2.2$ rounded up, by the axial argument there. The function `trim` limits each loss angle by the polar angle and its supplement. It removes boxes where the long arm cannot reach $-x>0.253$, using the largest possible radius and largest possible dot with $-R$. The joint bound requires this strict inequality. All splits are on shared integer endpoints.

Use $X=x+t z+m y$ and the ordinary ordinate $y$. In the symmetric frame the transverse coordinates of the unit directions are $(\sigma\sqrt{1-v},\sqrt v)\sin\phi$, using the arm's own polar angle and $\sigma=1,-1$ respectively. The other frames align with one arm and take $t=0$. In the aligned frame the other transverse cosine is $1-2v$ with the sign $\sigma$. Either convention has the prescribed inner product. The coefficients in `basic6` are used only with coning from $R$. In `makepair` they have $|m|,t\le1/2$. In particular the levels $-X$ of any terminal lie in $[-3,3]$.

### Marks of the first and second positions

For brevity set $d=\cos G$ on the arm under consideration. The vector $v=2U-R$ satisfies
$$
 |v|\le1,\qquad v\cdot e\ge d .
$$
Let $N$ be a physical normal, $L=|N|$, $q=N\cdot e$. Resolve $v$ parallel and perpendicular to $e$. It follows that
$$
 2N\cdot U\ \ge\ N\cdot R+
 \begin{cases}
 -L & q<-dL,\\
 dq-\sqrt{1-d^2}\sqrt{L^2-q^2} & q\ge-dL .
 \end{cases}                                                     \tag{11}
$$
This is minimization over a spherical cap. The lower bound is nondecreasing in $q,d$, nonincreasing in $L$, by differentiating in the second range and matching the two values at the transition. A lower bound for $q$ may be raised to $-L$ with an upper bound for $L$. The code takes the second branch only when its condition is verified with the bounds substituted. Reversing $N$ gives upper supports.

On a polar interval of length $\Delta$, linear interpolation errors in $e$ and $r e$ at fixed $d$ are at most $\Delta^2/8$ and $3\Delta^2/16$ in Euclidean norm. Indeed the vector curves have second derivatives bounded by one and $3/2$ respectively, by the double-angle formulas. For lower estimates on $N\cdot Q$ evaluate both endpoints allowing the whole range of $d$ and subtract the latter error times $L$. **Keep the signed formula** $(c+d)/2$ at these endpoints. At a fixed $d$ part of the polar interval may extend beyond the physical domain, but the smooth extension has the same derivative bound. For (11) use the first error times $L$.

### Bounds used in this implementation

`law` uses the backward Cauchy transfer, applying (2) to a single position or the sum of an earlier position and a positive multiple of the endpoint. With scalar linear coefficient $b$ and squared radial coefficient $c$, a transfer with $\mu>1/2$ gives
$$
 b'=\mu b,\qquad c'=\mu^2\left(b^2+c/(2\mu-1)\right).
$$
Allow $\mu=1/2$ at the last step with $c=0$ and omit the quotient there. Add one to $b$ on reaching the earlier position. For a single position the initial coefficient is one. The result is a bound $b\,u+\sqrt c\,L$ at a unit direction, with $u$ bounding the dot product and $L$ bounding the normal's length. The multiplier table is computed with arbitrary precision integers. Both endpoints for $b$ are retained so a negative dot product uses the correct one. Zero steps simply use the dot product, optionally raised to zero.

For support of the penultimate position $D$ in $N+jY$ given $N\cdot E\ge l$ at its terminal $E$, use $\lambda>0$ and
$$
 (N+jY)\cdot D \le [(1+\lambda/2)N+jY]\cdot D
         +\tfrac{\lambda}{2}|N|\,|D|-\lambda l.
$$
Here $N$ represents $-X$, and $Y$ the ordinate. This is the one-step ball bound on $E$. Use the same transfer on the right, with $c$ initially the square of $\lambda |N|/2$. In `mixed` track the two coefficients multiplying the squared length of the new normal and the initial $c$. They start at zero and one and remain nonnegative. `combine` uses these coefficients with upper bounds on both squares.

At fixed $v$ a unit direction $e$ and the signed second position $Q=(\cos\phi+\cos G)e/2$ have interpolation errors at most $\Delta^2/8,3\Delta^2/16$ respectively on a polar interval of length $\Delta$. For upper support of the continuation take the maximum allowed radius and the endpoint maximum plus the second error times a Lipschitz bound. This uses the convex homogeneous support function and the contraction proof in the terminal tests. If an endpoint is beyond zero radius, interpolate only up to the zero-radius endpoint with the nonnegative bound there. The Lipschitz bound is the norm for a single normal, or the sum of the weighted norms for a joint support. For the upper dot at either endpoint the varying transverse coefficient is of the form
$$
 c\sqrt{1-v}-b\sqrt v,\qquad b\ge0.
$$
It is nonincreasing for $c\ge0$ and convex for $c<0$, so endpoint upper estimates suffice. In an aligned frame the dependence is affine. The first point $U$ is bounded with the spherical cap formula (11) in the second-position calculation.

For a lower mark use projections $x'=x+tz$, $y'=\sigma y$. The lower bound on the transverse coefficient of $i x'+y'$ is made by taking separate interval extrema in $\sqrt{1-v}$ and $it\sqrt v$. In `form`, $i\cos\phi+\eta\sin\phi$ with $\eta\ge0$ has its minimum on $[l,r]\subset[0,\pi]$ at an endpoint. Otherwise subtract the interpolation error. When both the factor and the lower radius are nonnegative throughout, their product has minimum at an endpoint too. Both positive factors have concave logarithm, as seen by differentiation, and zeros follow by continuity. In other cases use the signed interpolation error, including a lower bound with the full norm for a negative signed radius.

`marks` uses three lower lines $y'\ge z_k-i_k x'$ for the successive pairs
$$
 (-R/3,Q),\qquad (Q,U),\qquad(U,R).
$$
Each holds on the segment between its two points. The union of the segments projects to an interval containing $[0,1]$, even if the abscissae are out of order. Thus the minimum of the three line ordinates at any proposed abscissa in this interval is a valid lower ordinate for the upper boundary. Raise it to zero using the axial segment. After shearing, `mark` moves a point at negative abscissa toward the root to abscissa zero. Otherwise it rounds the abscissa down to a multiple of three grid units, possibly truncating it further, moving toward $-R/3$. The code uses a slightly smaller absolute axial distance on the latter interpolation. This can only decrease the ordinate. The common mark lies on the axial segment at $1-2^{-24}$.

### Terminal intervals and comparison

`prove` starts from the full Cartesian product of the two terminal level intervals. If a box fails it replaces the box by two that cover it, or signals failure if the limits are reached. The exploratory point logic is disabled on replay. `terminal` uses the signed slope rule of the seven-step test. For each terminal interval $[l,h]$ and positive grid directions $i,j$, if $H_i$ bounds $\tau+iY$ and $\tau=-X$, then
$$
 \tau+jY\le b+(j/i)(H_i-b),\qquad b=l\text{ for }j\ge i,\quad b=h\text{ otherwise}.
$$
Take the minimum in both orders for each sign. Bound all other positions too, using the penultimate bound above. For the three highest levels the terminal gets its own upper endpoint. The penultimate and antepenultimate can be restricted by subtracting $\lambda l$ from their respective simultaneous upper bounds. The latter slot includes the bound on all yet earlier continuations. Raise the other two slots to at least that slot, allowing any earlier positions to occupy unused slots. Three copies of the separate first-position bound suffice. The sorted largest three entries thus dominate the three largest actual levels, coordinatewise. If their sum is less than one, coning from $R$ already contradicts the centroid.

With $q=(e-a)/(d-a)$, the bound for $z$ in the cap rule, including the limit $q=1$, is

$$
 \frac{1+q+q^2+q^3(d-a)/(d+3a)}
 {1+\sqrt{q^3(e+3a)/(d+3a)}} .
$$
Rationalizing $1-\sqrt{q^3(e+3a)/(d+3a)}$ gives this formula. It is at most two. If $d=a$ the mass vanishes.

For marks $(A,p),(B,q')$ write $s=(q'-p)/(A-B)$, $L=p+s(A+t)-U$ at $t=-X$, where $U$ is a valid upper ordinate. The code checks strict clearance from $A/3$ to $d$ with a single line. This suffices. A layer on the other side cannot reach $A/3$. A layer that does reach it on the tested side can use zero gain wherever an estimate of $L$ falls below zero on $[B/3,A/3]$. On every subinterval use a single support line or a previously proved cut. In `choose` the two endpoint lower clearances are divided by a common positive integer $b=\max(1,\lceil |s|\rceil)$, rounded down, and decreased if necessary. If either estimate is negative use zero throughout that subinterval. A nonnegative chord below the actual clearance gives a lower bound for its square. The same applies to the affine scaled quantity $zL(f)$ on each cap subinterval. For a slope test the denominator still uses $A+t$, so multiply the lower square root of the ratio by $b$ before subtracting it from $s$. For a whole-projection test scale the upper clearance by the same $b$ and bound the loss by the positive parts of the three quadratic Bernstein coefficients of the difference of the squares.

For the two sides, compute sufficient slopes starting with the outer cuts. Geometrically, split first by the common line through the axial mark. On each side the common slope must lie between the sufficient lower threshold and the slopes to the other retained marks. All of these upper limits are nonnegative. Thus two lower thresholds with strictly negative sum, each no greater than its own upper limits, leave a common choice. A chosen outer cut is used within that side and keeps the axial mark on its inner side. The entire computation also permits just one companion mark per side or a direct whole-projection comparison.

### Directed arithmetic

The base unit is $1/S$ with $S=2^{24}$. Write $D=2^{29}$ for the denominator used for squares inside the integrations. A right shift rounds toward minus infinity and negating the shifted negative rounds toward plus infinity. Square roots from NumPy are initial guesses. `root` checks both bounding squares by integer multiplication. Angles from inverse cosine, stationary point iterations, and choices of lines and marks specify candidates only. The table recurrence certifies every entry, regardless of the quality of its index. All constant multiplier selections are checked for the range required by the transfer. The table recurrence uses denominator $2^{42}$ and Python integers before outward rounding to smaller coefficients.

The angular endpoints use $\lceil S\pi\rceil=52707179$ and $\lceil S\pi/2\rceil=26353590$, with the ordinary rational bracket $3.14159265358<\pi<3.14159265360$. Regard an outward endpoint as clipped to the actual angular range. The cosine routine reflects to the first quadrant and evaluates the Taylor polynomial through degree 18 with denominator $2^{30}$. The reduced argument has absolute value below $1.571$. Its square rounds down by at most one unit at this precision. Intermediate exact values before the last multiplication are between zero and one. For order $j$ the absolute error in working units is bounded by $1+(1+2.5E)/(j(j-1))$ given preceding error $E$. Hence at most two through $j=4$ and four at the final step. The analytic error is at most $1.571^{20}/20!<10^{-13}$. Rounding to the base unit costs at most half a unit. The reflection costs less than $0.47$ base unit, and the shift for sine less than $0.27$. For a clipped endpoint, use directly the distance of the rounded argument to $0,\pi/2$ or $\pi$ in the reduced expression. In all cases two base units suffice.

For clarity, the following bounds keep the signed 64-bit products within range.

* The integer limit exceeds $32767S^2$. The cosine polynomial has arguments below $1.571\cdot2^{30}$ and products at most $2.5\cdot2^{60}$. In the spherical and geometric estimates the proposed mark slopes have magnitude at most eight, the normals used for ordinary support have norm below four, and the norms in the larger mixed comparison have squared bounds at most 200 and 160. For the weighted support tables the radial and linear bounds are below 171 and 256. In `combine` the two products inside the square root sum to less than $(64\cdot200+512\cdot160)S^2/16$. The other mixed coefficient is below 16. In particular these bounds leave room for the second multiplication by a radius after dividing by $S$.
* Mark ordinates lie in $[0,2]$, mark abscissae in $[0,1]$ after interpolation. Support intercepts entering `Envelope` are at most eight in absolute value. Levels entering integration are in $[0,1.5]$ and $1\le z\le2$. The base grid uses $j\ge7/64$ and finite slopes passed to the next comparison have magnitude at most 12. Products such as $(q'-p)(A+t)$ have at most a factor two from $z$ and the division by $A-B$ takes place before any squaring. A steep slope is handled by the positive integer normalization. In checking the slope against the two marks, a large positive rounded $g$ satisfies $g(A-B)\le (q'-p)+2(A-B)/S$ in physical units. Negative slopes have already been truncated below.
* Lower clearances used in products are in $[0,4]$ after normalization. An upper clearance for a whole comparison above four disables that sample and it is clipped before squaring. The denominator uses $z(A+f)\le5$. With the chosen $D$, the signed limit exceeds $1023DS$. A complete nonnegative continuous sum with square at most 16 is bounded apart from rounding by $12\cdot16\cdot1.5^2/2=216$ in these units. The cap adds at most $4\cdot25$ since $(d-a)(d+3a)\le3$. The cubic and quadratic Bernstein coefficient sums use nonnegative terms and satisfy the same bounds, with less than one unit of slack needed for rounding. `ratio` decreases its rescaled numerator to at most $16D$ before multiplying by $D$. This product is at most $2^{62}$. The least ratio is decreased to at most $64D$ before conversion to square-root units.

## Diameter nine and smaller

### Where the case enters

Use the blocking tree rooted at the unique unstable vertex, with uniform volume centroid at zero. Each step from $A$ to $B$ satisfies $A\cdot B\ge |B|^2$. No enumeration is needed. If the diameter is at most nine and height is at most eight, the argument verifying Claim 5 of [the earlier submission](https://github.com/0thomas/open-math-agents/blob/4c1f1c2f4df6d4b0a05cba851681c0c81a1aa984/evidence/physics/fewest-vertices-homogeneous-mono-unstable-polyhedron/0thomas-1/README.md) suffices even at small heights. In fact pad a longest path from the root on the left with copies of that root until it has eight steps. Call its first five positions $U,w,r,p,q$. The positions through $p$ have remaining lengths eight, seven, six and five. At a genuine branching position the side paths therefore have lengths at most one, two, three and four, respectively, by the diameter bound. Use the last occurrence of a repeated root. All descendants of $q$ have distance at most four from it by the height bound. This is precisely an instance of the larger covering excluded by the earlier `check_five`. If $q$ is still a copy of the root all vertices are in its four-step set.

### How the shorter-tree calculation is reused

For readers comparing the two programs, the 82 functions reused under `earlier_result` have unchanged Python syntax trees. The ten shared global assignments, including `VERTICES`, also agree. Decoding `EARLIER` gives exactly element 6, counting from zero, of the earlier `CERTIFICATE`. Its SHA-256 after `json.dumps(value,separators=(",",":")).encode()` is `3a8f8a57962eb7756906c1f9245ee8d3619bbf6b3d1b7c0ca5c3631a01c21ba5`. The hash identifies the comparison data. Inequalities are checked directly.

The larger covering tested in Claim 5 also allows the convex hull of balls of radii $0.5|U|,0.30|U|$ at $U,1.72U$. This enlargement may simply be retained here. The numerical test uses a sequence of reference points. In each frame the reference point has coordinates $(1,0,0)$ relative to the centroid. One of the moment tests takes $T=1-X$ on $X<1$ and writes the transverse coordinate as $T\omega$. Along the ray with slope $\omega$, integrating the axial coordinate with the Jacobian $T^2$ gives $T_{\max}^3(4-3T_{\max})/12$. The discarded region $X\ge1$ has nonnegative moment. The proof of the slope comparison and the radial upper estimates is in the earlier sections [The slope integral](https://github.com/0thomas/open-math-agents/blob/4c1f1c2f4df6d4b0a05cba851681c0c81a1aa984/evidence/physics/fewest-vertices-homogeneous-mono-unstable-polyhedron/0thomas-1/README.md#the-slope-integral) and [A nine-edge path is necessary](https://github.com/0thomas/open-math-agents/blob/4c1f1c2f4df6d4b0a05cba851681c0c81a1aa984/evidence/physics/fewest-vertices-homogeneous-mono-unstable-polyhedron/0thomas-1/README.md#a-nine-edge-path-is-necessary).

Here is the correspondence with the [Claim 5 calculation](https://github.com/0thomas/open-math-agents/blob/4c1f1c2f4df6d4b0a05cba851681c0c81a1aa984/evidence/physics/fewest-vertices-homogeneous-mono-unstable-polyhedron/0thomas-1/README.md#trees-of-diameter-nine).

* `visit8` at stage 11 bounds the axial and transverse coordinates $u,v$ of $U$ relative to $w$. In particular $u\ge1$, $u^2+v^2\le1.65^2$, $v\le1.05$ and $u+v\le2.10$.
* The radial cap, four radial bands, `visit8` at stage 10 and `joint11` give the bounds on $w,U$ in the frame of $p$. At stage 9 the tests constrain $r$ in that same frame. Its coordinates $X,Y$ obey $1\le X\le1.32$, $0\le Y\le0.42$, $X+Y/2\le1.35$.
* The last two subdivisions in `certified9` are the smaller region and the main region for $r,p,q$. The latter has 5,919 leaves covering the coordinates of $r$, two parameters of the step from $p$ to $q$, and the inner product of the transverse unit directions. Of these leaves 153 use the smaller region. There are 2,708 and 3,058 direct exclusions in the two different frames. No previously reported count or external file substitutes for these checks.

### The case with both height and diameter nine

Now suppose both height and diameter equal nine. The root $T$ has no second child, since that would produce diameter ten. Let $R$ be its child, scale $|R|=1$, and take the $x$ axis along $R$. Write $R,P_1,\ldots,P_8$ for the remaining longest path. There are at most two other vertices. They may form a two-step side path. The constraints on $T$ and the three bands of its possible signed transverse ratio are exactly those in the asymmetric diameter-ten argument. In particular $x(T)\ge1$ and coning from $T$ gives $|T|\le3$.

### How many copies of a support are needed

For a direction $(-1,j)$ let $D$ upper bound support of the nonpredecessor positions, and $E\le D$ upper bound their levels with at most two exceptions. This gives bounds $D,D,E$ on three distinct positions. At stage $n$ write $Q=P_n$, $k=8-n$, and $S_i(A)$ for reach in at most $i$ steps. The procedure checks two cases.

1. With three vertices at depth eight from $R$, both spare vertices are there. The three are children of $P_7$. Only the existing path positions occur before $Q$. Take three full copies of the bound for $S_k(Q)$ enlarged to include every earlier position. In this case $E=D$. Use the three targets $x(P_3)\ge0.50$, $x(P_4)\ge0.60$, $x(P_5)\ge1.01$.
2. Otherwise at most two positions have full depth eight. In stage three include $S_2(P_i)$ for all $i<n$ in both support bounds. The contributions from $Q$ are $S_k(Q)$ for $D$ and $S_{k-1}(Q)$ for $E$. In stage four keep the full two-step bound in $D$ and only the one-step bound for earlier positions in $E$. Indeed any second step off the main path uses both spare vertices, leaving at most one full-depth descendant of $Q$. The possible two-step exception and this full-depth position then use exactly the two available slots. Include the step from $R$ in all bounds. Here the two targets are $x(P_3)\ge0.50$ and $x(P_4)\ge1.01$.

In both cases the last target contradicts unit norm or less. All earlier abscissae are bounded below by the unconditional first and second step estimates, then by already established targets. The weaker lower bound $0.4$ at $P_3$ suffices for the fifth stage.

### Reach tests

Coning from $R$ gives three distinct levels $-x$ with sum at least one. In the first case all earlier levels are at most $1/8$, so $S_k(Q)$ must permit a level of at least $1/3$. In the second case the two-step branch requires some care.

At stage three a vertex reached by one further step from an earlier position has level at most $1/4$. At stage four this still holds because $x(P_3)\ge0.5$ bounds the level of any child of $P_3$ by $(|P_3|-x(P_3))/2\le1/4$. At most one remaining vertex outside the subtree of $Q$ uses two extra steps. It can reach at most $\cos^5(\pi/5)<0.347$ at stage three and at most $\cos^6(\pi/6)=27/64$ at stage four. Thus the necessary continuation levels used in the two tests are respectively $0.3265$ and $0.28$, by
$$
 0.347+2(0.3265)=1,\qquad 27/64+2(0.28)<1.
$$
Since these bounds exceed $\cos(1.3)$, the usual polar and loss-angle domain remains sufficient.

### Additional arithmetic

On each subinterval of an earlier polar arc use the endpoint bounds on the abscissa $x$, transverse magnitude $Y$, ordinate lower bound $y$ and radius $m$ from the arc construction. For $j<0$ either $-x+|j|Y$ or $-x+jy$ gives an affine upper estimate after interpolation. For $j\ge0$ use the former. The second input to the two-step estimate is the upper bound $m\sqrt{1+j^2}$. The Cauchy transfer, as in the integer comparison, produces for any choice of multipliers a linear form with nonnegative coefficients on the dot product and the product of lengths.

Here it matters that `secondary` uses **the same multipliers at both ends of a mesh interval**. The code selects them using the sum of endpoint inputs. Apply the linear form to the interpolated bounds. Its maximum is at an endpoint, so it suffices to round the product upward at each end, with the coefficient of a negative dot product rounded down. Take the smaller of the two interval bounds when both ordinate estimates apply. Finally intersect with the unconditional bound from $R$ in $i+2$ steps. In the first case the analogous computation has zero extra steps. The unused possibility of a child of $R$ is included without harm.

The additional products use the same coefficient table as the ordinary two-step estimate. The direction norm is below five, enlarged radii are below two, the absolute dot-product inputs are below 16 in physical units, and each transfer coefficient is at most 256. Thus the products and sum are below $7000\cdot 2^{48}<2^{63}$. The remaining arithmetic, interval comparisons, band coverage and integral test are unchanged from the asymmetric diameter-ten argument.

The three checks in the first case use 153, 53 and 51 angular leaves. The other two use 887 and 4,564. The total is 5,708.

## Diameter ten at the three central placements

Consider the three central placements of the junction, allowing the root one edge off the path. Write $R=(1,0,0)$ relative to the volume centroid, with arms $R,P_1,\ldots,P_h$ and $R,W_1,\ldots,W_{10-h}$, $5\le h\le7$. Allow at most one extra vertex, either a leaf off this path or a predecessor $T\to R$. The proof uses the diameter-nine exclusion, including the results on smaller diameters. It does not need the previous two-mark calculation excluding height five.

### Domains

Here $S_i(A)$ denotes the set of points reachable in at most $i$ steps from $A$. An arm can have its second point reattached directly to $R$ only if the resulting tree is possible. But the new tree, retaining the old first point with any leaf attached to it, has diameter at most nine. Its shortened side drops by one edge, and the abandoned part has depth at most two. This includes the case $h=5$ with a predecessor. Thus every second point used as a parameter has the ordinary two-step polar and loss angles. This reduction applies at all three heights.

For $h=5$ label as long the side containing a vertex with $-x\ge1/3$. Such a vertex exists by coning from $R$. All vertices not beyond one of the second positions have $-x\le1/8$ or are a predecessor. The vertex may be the extra leaf. The three-step reach from $P_2$ must therefore give at least $1/3$.

For $h=6$ require the four-step reach from $P_2$ to give at least $0.30$ in direction $-x$. If it is smaller, only the terminal of the short path and possibly one additional short terminal can exceed $0.30$. These give less than $0.347$ each, so three levels cannot sum to one. For $h=7$ require the five-step reach from $P_2$ to give at least $1/3$, since the shorter path has length three. All these restrictions imply a long second polar angle below $2.2$ whenever this angle is used as a parameter.

### Main covers

* For $h=5,6$ use the second positions on both arms and the transverse inner-product parameter as in six plus five. For $h=6$ require the long angle at least $0.12$, with a separate argument below for smaller values.
* For $h=7$ with $x(P_2)<3/4$, parameterize $P_2,W_1$ in the projected frame of $P_2$. The short position uses the one-step coordinates, with two more steps. Use the same lower bound on $x(P_2)$ for discarding boxes as in the seven-plus-four case.
* All earlier points and their possible leaves are covered by three copies of $S_2(R)$. On each side retain the full terminal support and two copies of the support with one step less. Take one additional slot equal to the larger terminal support. An extra leaf attached to a vertex from the distinguished point onward can use this last slot. Any three levels among vertices of the whole body are then dominated by the largest three slots. Use the maximum of the same bounds for the ordinate tests. There are no conditional terminal subdivisions here.
* For $h=7$ with $x(P_2)\ge3/4$, use $Q=P_3$ and the earlier marks from the high-coordinate case. As there, $-x\ge1/3$ must be attainable from $Q$, so $\cos G\ge1/3$ and $G\le1.3$. Take the angle of $Q$ to be at least $0.32$, the rest being covered below. All short positions and any earlier positions or their leaves are in $S_3(R)$. Retain two copies of the full four-step reach from $Q$ and one of the three-step reach, raising each to at least the $S_3(R)$ bound. An optional lower mark at $(0,-q/(3+B))$ follows from an upper mark $(B,q)$ by using $-(B,q)/3$ and the root. The present cover uses only whole comparisons or the two sides of the common root.

For the last mark construction use the standard centroid inclusion $-P/3\subset P$ for a solid with centroid zero, also proved by coning. Indeed in any direction coning from a maximizing vertex forces the opposite support to be at least one third of the maximum.

### Small angles

At $h=6,7$ write $Q=P_{h-4}$ and put $T_0=0.12,0.32$ respectively. Suppose the angle of $Q$ is at most $T_0$. If some vertex in the long subtree satisfies $-x\ge1/3$, take $Z=P_{h-3}$. A child of $Q$ itself has $-x\le(1-\cos T_0)/2$ by its one-step ball, and earlier leaves cannot supply the needed value. So the three-step reach from $Z$ gives at least $1/3$. Write $Z=r(\cos\psi,\sin\psi,0)$ in its own frame. Then
$$
 1/3\le r\le\cos((\psi-T_0)_+).
$$
In particular $\psi\le2$. The two parameters are bisected, always including both outer endpoints. Use $S_3(Z)$ for this continuation.

At $h=6$ take $S_4(R)$ for the short side. For the upper slots take one full and two one-step-shorter bounds on each side, plus one extra copy of the larger full bound. Earlier points and attached leaves through $Q$ are in $S_3(R)$. At $h=7$ take $S_3(R)$ for the short side and earlier points. Raise all three slots to the overall maximum. This even covers the support of a child of $Q$ itself in every direction $(-1,N)$ used. For $J=|N|$ the one-step support is at most
$$
 \tfrac12\left(-\cos T_0+J\sin T_0+\sqrt{1+J^2}\right)
 \le\max(1/4,5J/8),\qquad 0\le J\le3.71.
$$
For the first inequality use a positive part if the unscaled expression might be negative. For the second, convexity on each piece reduces to the endpoints $0,0.4,3.71$, where $\cos T_0>0.94$, $\sin T_0<0.32$ suffice. $S_3(R)$ attains $1/4$ axially by three equal turns including the final turn to the normal in the four-angle bound. It includes $(0,5/8)$ via $(0.75,0.43),(0.38,0.63)$ in the plane of the normal.

Otherwise $h=6$ and the short side supplies $-x\ge1/3$. Take $Z=W_1$, using $r\le\cos\psi$. Bound the other side by $S_4(Q)$ with the angle restriction. In the support formula at norm one for $(-1,j)$ use dot product at most $-\cos T_0+|j|\sin T_0$, and also use $1/3+|j|$ for the final support. The latter follows from the actual axial cutoff and the unit norm bound on the arms. The one-step-shorter bound uses the same dot product in the three-step formula. This upper estimate includes $S_3(R)$, so the earlier points are covered.

For $Z$ the upper support uses the two angular endpoints at the larger radius, increasing the bound by $\Delta^2/8$ times the normal length on a polar interval of length $\Delta$. The unit direction has second derivative of norm one. The direct mark is obtained by the same interpolation as for $Q$ in the high case. The small-angle comparisons use only the root and this mark.

### Predecessor and arithmetic

When $T$ occurs there is no extra leaf. At $h=5$ the predecessor bound gives $|T_\perp|<1/2$ and $x(T)\ge1$. Hence the support of $S_1(R)$ covers $T$ in all required directions. At $h=6,7$ use the longer-arm width bound. Shortening the short arm by one step preserves that bound. Its proof uses upper bounds for the shorter path and the three highest levels, unchanged on dropping the last vertex.

All directions used in the ordinary covers have $J\le13/4$. For the high case the six selected shears are at most $116/256$, and for the others $J\le\sqrt{(173/64+124/256)^2+0.40^2}$ in the moment comparisons. The small-angle cases have $J\le173/64+1<3.71$. For these, $-v+Jv\tau\le\max(1/4,5J/8)$ follows at $J=0,0.4,3.71$ from the bounds on $v,\tau$ in the predecessor estimate, so $S_3(R)$ suffices. In the short-mark case the extra cutoff $1/3+J$ also includes $T$, since $v\tau<1$.

The integer bounds for the six-plus-five implementation apply here too. The normals for ordinary support have norm below four, the loss-level bounds in the moments are at most $1.5$, and the mark and moment multiplications are the same. In the small-angle tests the first mark is the root with abscissa $1-1/S$, and other marks have abscissae rounded down to multiples of three grid units, as in the main calculation. Only the high case uses the earlier reflected points. Auxiliary choices inside the cover are checked by the directed inequalities.

`cases` begins with eight unconditional generations. A byte 50 requests further subdivision. A zero requests coning and other bytes select shears and frame choices. Coverage and all comparisons are checked on replay. The numbers of leaves were 81,951, 67,500, 31,125 and 351 on the main covers, plus 26, 14 and 18 small-angle tests.

## Diameter ten at the asymmetric placements

Take the same normalization and cases as in diameter ten. The volume centroid is zero, $R=(1,0,0)$ and $S_i(P)$ is the set accessible in at most $i$ steps $A\cdot B\ge |B|^2$ from $P$. There is a specified arm $R,P_1,\ldots,P_h$. Include $S_{10-h}(R)$ and a possible leaf off the longer arm in the support bounds. A leaf off the short arm also belongs to this set or the diameter would exceed ten. Allow a possible predecessor $T\to R$ with $x(T)\ge1$. This covers a root on the diameter, an endpoint root with $R$ its only child, and a root one step off the diameter. When $T$ is absent take $T=R$ as an auxiliary point. The bounds for coning from $T$ are valid in that case as well.

### Induction

The verified conclusions are lower bounds on $100 x(P_n)$. A bound of 101 is impossible since $|P_n|\le 1$.

| $h$ | $n=3$ | $n=4$ | $n=5$ |
|---:|---:|---:|---:|
| 8 | 50 | 101 | |
| 9 | 40 | 70 | 101 |

At each stage a position at or after $Q=P_n$, including a possible leaf in its subtree, must have $-x\ge 1/3$. Coning from $R$ requires some such position. The earlier positions and their leaves through depth three have $-x\le 1/4$. For each earlier $P_i$ with $i\ge 3$ the proved lower bound on $x(P_i)$ is at least $0.4$, so a leaf off it has $-x\le(1-0.4)/2$. The predecessor has negative level. Thus the reach from $Q$ must attain at least $1/3$.

Use polar angle $\phi$ to $R$ and norm $r=\cos^n(\phi/n)\cos G$ for $Q$. The domain is $[0,\pi]\times[0,1.3]$ because $r\ge 1/3$. Use its transverse direction for $y$, with arbitrary choice when needed. `split` removes a box only by the lower bound sought or the reach test. The arm after $Q$ has at most two vertices outside $S_{h-n-1}(Q)$, both within $S_{h-n}(Q)$. A leaf attached at $P_n$ is already covered. The function `fields` bounds all levels by $D$ and all but at most two by $E$, before accounting for $T$.

### Earlier positions and projected marks

Use equations (5) to (7) of diameter ten, with $b=n-i\le4$. `endpoints` encloses the polar arc with 13 bisections at each end, using strict exclusions at test points, and another 13 for a lower bound on the abscissa. For $i=1,2$ one may use zero and $-1/8$ respectively, by the one- and two-step supports in direction $-x$. At $n=3$ the slightly weaker $-0.13$ is used. At $n=5$ use the already proved $0.4$ for $P_3$. The terminal angle of an arc can be rounded outward, with the mesh extended to that point. Each test of its abscissa bisection uses the decreasing portion of the arc, or an endpoint within a rounding unit of its minimum. Equivalently a discard there is safe since at such an overshoot the abscissa can only have increased.

On the arc write $x=M\cos\theta$ and $M=\cos^i(\theta/i)$. In `hull` take twenty subintervals. Endpoint enclosures have extra radius $\Delta^2/4$ for the largest mesh spacing $\Delta$, sufficient for interpolation of $x,M\sin\theta,M$. Use the midpoint angle $\phi_0$ and maximum deviation $\epsilon$ in
$$
 y_i\sin\phi_0\ \ge\ b r-(b-1+\epsilon)M-x_i\cos\phi_0.
$$
This gives an interpolated lower bound on $y_i$, using $-2$ at small sine. Decreasing a lower bound to four is harmless. For each direction $(-1,j)$, `base` takes an upper bound on support after a step from the arc, namely half the sum of an upper dot product and $M\sqrt{1+j^2}$. The position itself also belongs to its one-step ball. When $j<0$ take the smaller of the two interval maxima using $|y_i|\le M\sin\theta$ and the new lower bound on $y_i$. The unconditional reach from $R$ gives another bound.

The upper support from $Q$ uses the endpoint interpolation in the seven-step calculation. For fixed $G$ the second derivative in $\phi$ of the position vector has norm at most two. The support at a fixed normal of a continued chain can be bounded by a supremum of linear functions of that position with coefficient norm at most the norm of the normal, as in the six-step calculation. Hence the larger endpoint bound at the larger allowed $\cos G$, plus $\Delta^2/4$ times the normal length, suffices.

Start with a mark interpolated from $Q$ to the root and down to the axis. For each $i=n-1,\ldots,1$ use the two lower lines
$$
 y_i\ge s(1-x_i),\qquad y_i\ge H+k(x_i-L)
$$
where $(L,H)$ is the last mark or the origin. Check them at every enlarged mesh endpoint. Choose an abscissa $v$ to the right of that mark and take the smaller of the two ordinates, rounded down. Interpolation toward $R$ when $x_i\le v$ and toward $(L,H)$ otherwise justifies this mark, using the axis to reduce its ordinate. Keep the first successful choice. At a failure repeat the previous mark. The shear $X=x+m y$ has $m$ in units of $1/256$. Reducing the unsheared ordinate to a multiple of $256/2^{24}$ makes the shear exact. The root mark in these comparisons is taken one base unit left of the actual root on the axis.

### The predecessor

Put $v=T_x$, $\tau=-T_y/v$. Then $v\ge1$ and $|T|\le 3$ by coning from $T$. For any $j$ the support bounds without $T$ give
$$
 v(1+j\tau)\le 2D(j)+E(j),
$$
since the negative of the apex is a convex combination of sums of three distinct positions. At $j=0$ this gives an upper bound on $v$, and at either sign it bounds the corresponding component of $T_y$ using $v\ge1$.

For a refinement use the equal-level width bound with the marks $(1,0),(1,-\tau)$. Put $d=\max(1/3,D(0))$. For each $j>0$ take an upper bound $C$ for the sum of supports at $j,-j$, raised to at least $2d$. If $-Y_-\le T_y\le Y_+$, take the maximum of
$$
 2d,\quad D(j)+D(-j),\quad D(j)-1+jY_-,\quad D(-j)-1+jY_+ .
$$
The predecessor cannot maximize on both sides. On $1/3\le t\le d$ the width at $x=-t$ is at most $(C-2t)/j$. Therefore
$$
 |\tau|\le \frac{81}{8j}(AC-2B),\quad
 A=\int_{1/3}^d t(1+t)\,dt,\quad B=\int_{1/3}^d t^2(1+t)\,dt .
$$
`pred` evaluates these powers with $A$ rounded up, $B$ down, then uses $v\le\min(3,3d)$ to update both component bounds. It repeats three times.

Check three closed ranges separately for every angular leaf. In each, include the predecessor's support in both $D$ and $E$.

* For $\tau\le9/16$, the ordinate interval always gives a valid bound. Only for $j\le0$ also use $v_{\max}\max(0,-1-9j/16)$.
* For $9/16\le \tau\le1$ or $1\le\tau\le3$, let $\alpha,\beta$ be the two endpoints. For positive $j$ refine the upper bound on $v$ using $1+j\alpha$. The support is at most $-1+\max(0,-j)Y_-$ and also at most $v_{\max}\max(0,-1-j\beta)$ for $j\le0$, or zero for $j>0$. When $Y_-<\alpha$ or the bound on $v$ is below one, the case is empty. Otherwise $(1,-\alpha)$ belongs to the projection by interpolation from $T/v$ toward $R$. This is an extra mark.

### Sector comparisons and arithmetic

Apply the integer comparison with the two-mark proof. With $A$ the greatest positive marked $X$ used, first try $2D+E<A$ in the sheared axial direction by coning from the mark. Otherwise use the common cap from the level bounds $D,D,E$ with threshold raised to at least $A/3$. For negative shear the comparison takes the extra predecessor mark as primary and all other marks have smaller abscissa. For nonnegative shear the predecessor mark is never needed as a primary.

For an oriented pair $(P,p),(Q,q)$ require $P>Q\ge0$ and $Pq>Qp$. The same calculation works with signed ordinates and $P$ up to $1.5$. Start the gain at the ceiling of $Q/3$ and end at the floor of $P/3$ in base units. Include loss from that floor onward. For a required slope $g$, the admissible interval begins at $g$ and ends at $(q-p)/(P-Q)$. With a third mark, first verify the outer cut, its containment of both neighboring marks on the correct sides and the inner comparison using that cut as an upper line. Intersect the interval with the upper limit to the third mark. On reflection of $y$ the sign of the central slope reverses. For two intervals $[g,u],[h,v]$ in the respective orientations check $g+h<0$ and $u+v\ge0$, with each interval individually nonempty. This ensures a common cut. A whole-projection test uses the opposite envelope directly. Each proof is a full partition for that one parameter box and one shear.

The dyadic arithmetic bounds apply with minor changes. The largest shear magnitude is $280/256$. Polar mesh coordinates and norms are bounded in magnitude by two. Before clipping, the lower ordinate computed by division by a sine at least $1/32$ up to rounding has magnitude below 512. The slopes of the two lower lines are limited to ten and checked after selection. The direction coefficient satisfies $|j|<4$. Products with that lower ordinate, affine mark tests and the width numerator after rescaling remain below $32767\cdot 2^{48}$. In the ratio proof the scaled denominator uses $z(P+f)\le 6$. As before the continuous terms and the concentrated mass stay below the signed 64-bit limit since the square is at most 36, the continuous multiplier at most $6(1.5)^2$ and the mass multiplier at most three. The larger products in the transfer table use Python integers. The square-root and support table checks remain explicit.

The compressed instructions supply subdivisions and the three shear choices only. `verify` regenerates the rectangles, including all geometric discards, and rechecks every terminal rectangle for all three predecessor ranges. The five stages together have 8,413 angular leaves.

## Diameter eleven with arms six and five or seven and four

For six and five use the two second positions already described. For seven and four split according to $x(P_2)$ at $3/4$. The domain and comparisons in each row are as follows.

### Seven and four with low second abscissa

### Parameters and trimming

If either second position can be reached directly from $R$, retain the previous first point as a leaf and reconnect the second point to $R$. The diameter drops to ten, excluded by the preceding diameter argument. Use the same parameters as in the integer six-plus-five proof, including the angle restrictions $G\le\min(\phi,\pi-\phi)$ and $H\le\min(\theta,\pi-\theta)$. The lower bound on $x(P_2)$ used in `fit` is
$$
 c(c+h)/2,\qquad c=\max(0,\cos\phi_{\max}),\quad
 h=\max(0,\cos G_{\max})
$$
when $c>0$, with both cosines rounded down. If $c=0$ the test never discards a box on this ground.

As in the high-coordinate proof, one of the long positions must satisfy $-x>0.3265$. Neither the first nor the second position can do so. Hence the five-step reach from $P_2$ in direction $-R$ must exceed this number. In particular $|P_2|>0.3265$ and $\phi<2.2$ by $|P_2|\le(1+\cos\phi)/2$. The angular bisections use this reach bound, always with an upper estimate of both the radius and the directional support.

### Two terminal bounds

Use the support, mark, moment and integer arithmetic rules for six plus five. Here the continuation lengths from the two second positions are five and two. The support at zero steps is just that of the initial point, possibly raised to zero. On the short arm the penultimate position $W_3$ uses the conditional estimate with the terminal level of $W_4$. The support of $W_2$ itself is retained unconditionally in the third slot. Specifically `Short.joint` returns the same weighted support twice, but `earlier` already bounds the actual third position $W_2$ and is used in the maximum with the second returned support. Passing to the minimum with the separate bound on $W_2$ is thus valid. On the long arm the same three-slot treatment as in six plus five applies, with all earlier positions retained in the third slot.

The shear is at most $1/2$ in absolute value and the tilt at most $0.38$ in the moment tests. In the preliminary coning test they are at most $0.9$ and $0.75$. The resulting support normals and intermediate quantities obey the same arithmetic bounds as the base calculation. The byte stream only specifies the cover and test choices. The proof does not assume the success of the original C++ calculation of the same case.

### Seven and four with high second abscissa

### Coordinates

Some $P_i$ with $i\ge3$ has $-x>0.3265$. Otherwise the three largest $-x$ values cannot sum to one, by the path sums. The optional extra point has $-x\le1/4$. In particular two original short positions contribute less than $0.568$, and one less than $0.347$. Three of them contribute less than $0.601$. Every remaining position would be bounded by $0.3265$.

Take the third position $Q=P_3=r(\cos\phi,\sin\phi,0)$ with $r=\cos^3(\phi/3)\cos G$. This covers $0\le\phi\le\pi$, $0\le G\le1.3$, since $r>0.3265$ and the three-step radius bound follows from the turn angles. The program subdivides the two angles, pruning with the four-step support of $-x$ from $Q$. Also $x(P_2)\ge3/4$ and $|y(P_2)|\le\sqrt7/4<0.662$ imply
$$
 r\le \cos\phi\, x(P_2)+\sin\phi\, y(P_2).
$$
Here and below $\sin\phi\ge0$. Use the above upper estimates on its right to prune.

Use $W_1$ as in the nine-plus-two calculation, with polar parameter $\omega\in[0,\pi/2]$, $w=1-2v$ for $v\in[0,1]$, and
$$
 x(W_1)=\cos^2\omega,\quad y(W_1)=-w\sin\omega\cos\omega,\quad |W_1|\le\cos\omega .
$$
The calculation uses the plane of $R,Q$, followed by the shear $X=x+m y$, $0\le m\le136/256$. For the short mark the lower bounds $u,z$ for $w\tan\omega,w\cot\omega$ when $w>0$ give a reflected ordinate $\min(ux,z(1-x))$ by interpolation. A nonpositive lower bound for $w$ permits the axis. For support functions the transverse coordinate hidden by the projection may be chosen so the norm reaches its upper bound. This only increases the available radial term. At fixed $w$ that extremal curve has second derivative of norm two. For $Q$ the same bound follows by expanding $\cos^3(\phi/3)e^{i\phi}$ into exponentials with nonnegative coefficients and mean squared frequency $4/3$. Thus the interpolation errors in each starting position are at most the squared interval length divided by four.

The directional and joint supports use three steps beyond $W_1$ and four beyond $Q$. Use $S_3(R)$ with three slots for earlier points, including an optional early leaf. For a predecessor all the necessary normals $(-1,N)$ have $|N|\le13/4$. Its contribution is covered by $S_2(R)$, hence $S_3(R)$, by the predecessor proof. In particular all directions for coning satisfy the same condition.

### Two earlier positions

Let $A=P_1,B=P_2$. We use a linear lower bound $y(B)\ge a-\delta x(B)$. On a polar interval $[t_0,t_1]$ of length $\Delta$, use endpoint inequalities as in the eight-step argument. More explicitly,
$$
 y(B)\ge\min_{i=0,1}
 \frac{\cos^3(t_i/3)\cos G_{\max}-\Delta^2/4-x(B)\cos t_i}{\sin t_i}
$$
when both sines are positive. Interpolation of the radius and of the direction costs $\Delta^2/8$ each. The minimum is concave in $x(B)$. Use the chord on $[3/4,1]$, rounding its slope so that the resulting line is still below the endpoint bounds. If the sines are too small or coefficients too large use $y(B)\ge-1$.

The lower bound on $x(B)$ can be increased. Write $\rho=|B|$. Two steps give $x(B)\ge2\rho^2-\rho$, so
$$
 (4z-1)\rho^2-2z x(B)-z^2\le0
$$
for any $z>1/4$, by subtracting $(\rho-z)^2$. Given a trial abscissa $b$, let $y=\max(0,\lfloor a-\delta b\rfloor_S)$ where the floor rounds to units of $1/S$. We have
$$
 \rho^2\ge b^2+y^2+2(b-\delta y)(x(B)-b).
$$
This follows by the two coordinate tangents, also when $y=0$. Thus if the displayed quadratic restriction fails with $\rho^2=b^2+y^2$ at $b$, and $(4z-1)(b-\delta y)\le z$, all $x(B)\le b$ are excluded. `lower_two` implements this check. Call the resulting lower bound $L$.

The main additional estimate uses a reflected point. Let $N=(j,1,0)$, $k=j-\delta>0$ and $q\in[0,1/2]$. Put $w_0=q/(1-q)$, $D=w_0 A+(1-w_0)B$. Then
$$
 N\cdot D\ge
 \frac{a-k/8+qj/2-q^2(1+j^2)/(2k)}{1-q}.                         \tag{12}
$$
Indeed $U=A-2B$ satisfies $|U|\le|A|$. Therefore
$$
 (1-q)N\cdot D=N\cdot B+qN\cdot U
 \ge a+\tfrac k2 x(A)-\tfrac12|kR-2qN|\,|A|.
$$
Use $x(A)\ge|A|^2$ and minimize the quadratic. This proves (12) with no assumption that $A,B$ are themselves in the projection plane. In fact for a fixed planar $Q$ and planar projections $A',B'$ the exact condition for a three-step lift is
$$
 |A'|^2\le x(A'),\quad |A'-2B'|^2\le x(A'),\quad B'\cdot Q\ge |Q|^2.
$$
Necessity follows from the same reflection. For sufficiency choose the hidden coordinate of $A$ to be $\sqrt{x(A')-|A'|^2}$ and that of $B$ to be half as large. This lift statement is about the steps alone.

### From (12) to marks

For a trial $x\in[0,1)$ at least the upper bound on $x(Q)$, a lower ordinate $p$ is valid if the support of $N=(j,1,0)$ is at least $p+jx$ for every $j$. Indeed otherwise a point above the axial segment and outside the projection could be strictly separated from the solid. A separating functional must have positive ordinate coefficient since the same abscissa on the axis is inside.

* For $j\le\delta$ use the point $Q$ at $j=\delta$ since $x(Q)\le x$.
* For $j\ge\delta$ subdivide $k$ from zero to a positive last endpoint. Use any of $R$, the estimate $N\cdot B\ge a+kL$, and (12). For each interval use the smaller lower estimate at its two endpoints after subtracting $jx$, then take the largest of the three results. Each corresponds to a single actual point throughout the interval, so this is valid by affinity. The suggested $q$ is a multiple of $1/64$ in the allowed range. At $k=0$ the term for $D$ is disabled. A finite lower placeholder $-80$ is safe as the norm of the normal is less than ten.
* Beyond the last endpoint the root gives the increasing lower estimate $j(1-x)$. This lower estimate at the last endpoint is also required. The program explicitly decreases the ordinate to this additional bound.

The direct alternative uses $x(Q)\in[l,u]$, $y(Q)\ge b$. For $u>0$ take $x\in[0,u]$ and ordinate at most $\min(bx/u,b(1-x)/(1-l))$ by moving to the origin or root. For $u\le0$ use the mark at zero from the segment toward the root. Then round and shear as in the integer six-plus-five verifier.

The same directed arithmetic, prefix Bernstein tests and coverage rules apply. Here $\delta$ and $a$ are restricted to magnitudes at most five and six, $0\le k\le4.5$, the first positive mesh point is above $0.01$, and $|j|<10$ in (12). The integer computation first bounds $(1+j^2)/(2k)$ and only then multiplies by the squared numerator of $q$. The support normals used with `mixed` have squared bounds at most 200 and 160 as in the other calculation. For the cap and moment test there is no transverse tilt before the shear.

### Verification of both five-parameter covers

### Reading the subdivision

The two data strings contain LZMA-compressed bytes in base 85. The first line after decompression is a JSON list of split instructions. The rest holds one byte per angular node from depth nine onward. At each depth `order` sorts the sums of the two integer endpoints lexicographically, last key primary. This merely permutes the entries. A byte 10 subdivides the node. Every other byte is $m+12t$ where zero $m$ invokes the separate cone test, positive $m$ selects a shear and $t$ selects a sufficient condition for contradiction. `cover67` reconstructs both children whenever subdivision is indicated. All other nodes enter `verify67`, which checks the ranges of the instructions and processes each leaf. It requires the complete stream to be consumed.

### Terminal tests

The conditions indexed by $t=0,\ldots,8$ choose one of the three slope bounds per side, independently. Cases 9 through 12 try just one of the four full projections. Cases 13 and 14 use the first slope bound on one side and two or three on the other. The last choice tries all. A failed comparison never certifies a rectangle. In `Line.pair` a floating-point minimum selects a proposed normal. The returned bounds use that normal with outward integer rounding. The choice need not be optimal.

For a fixed angular cell, start with the entire rectangle of terminal positions, each from $-3$ up to its directional bound. The split instructions at index $16m+t$ list node numbers in binary tree order from root 1, children $2i$ and $2i+1$. Every specified split visits **both** closed children. Every unsplit rectangle goes to the comparison. The check on the remaining split mask prevents a depth limit from silently removing a rectangle.

If a test fails, `prove` bisects or cuts a slice from the high end of one interval and checks both children. If many comparisons fail for a cell, or depth fourteen is reached in this phase, the program retries that **entire** cell starting from the original rectangle. This avoids relying on the chosen tests being monotone under restriction. The second pass is required to resolve all remaining cells. Exhausting its depth limit with an unresolved rectangle is a hard failure.

In each batch, `collapse` groups terminal bounds separately for each arm by the exact triple (angular index, lower endpoint, upper endpoint). All quantities in `armdata` for that arm depend only on this triple and the common constants. The inverse indices restore the original ordered pairs of terminal intervals before combining levels and comparing moments. This reuses equal values without rounding a cache key or changing a rectangle.

The combined run checked 97,165 and 188,508 angular leaves, with 5,024,369 and 11,653,099 terminal rectangle comparisons respectively. Those totals include retries. The two data streams describe subdivisions and choices of inequalities only.

## The two longest arms

Denote the unit starting point by $R$, and write $R\to P_1\to\cdots\to P_{10}$ for the long arm. In the ten-plus-one case take $R$ as the root, with the other edge $R\to W_1$. For the chain, normalize at the first child of the root, so that the root is $T$ with $T\to R$. Use the same relaxation in both cases. Allow the extra child $W_1$ and the predecessor $T$ simultaneously. When the child is absent its support bounds simply give extra slots. When the predecessor is absent, give it the auxiliary value $R$ for the inequalities involving $T$. The coning bounds excluding $T$ then still use all actual vertices, and apply to $R$.

### Induction

The thresholds below apply to $100x(P_n)$. Columns give the successive lower bounds proved, with the last one impossible.

| Test | $n=3$ | $n=4$ | $n=5$ | $n=6$ | $n=7$ |
|---|---:|---:|---:|---:|---:|
| Both placements | 30 | 36 | 50 | 59 | 101 |

At both placements use $x(P_1)\ge0$ and $x(P_2)\ge-1/8$ from unconditional reach. Using $-0.13$ instead in a bisection is valid. Every point preceding $Q=P_n$, as well as either exceptional point, has $-x<1/3$. Thus coning from $R$ requires the continuation from $Q$ to attain $-x\ge1/3$. Use the coordinates
$$
 Q=\cos^n(\phi/n)\cos G\,(\cos\phi,\sin\phi,0),
 \qquad 0\le\phi\le\pi,\quad 0\le G\le1.3.
$$
This is the same compact rectangle and the same two discards, by the proposed threshold or by insufficient reach, as for the asymmetric placements at diameter ten. $G$ is allowed up to 1.3 since $\cos(1.3)<1/3$. The induction uses only the completed earlier columns.

### Earlier constraints

For each $i<n$ enclose the earlier position by `endpoints` and `hull` as in the earlier arc calculation. The present program uses the previous bounds in the same row for every $i\ge3$. It bounds support of each earlier position itself, without adding a leaf. For $b=n-i$ up to six the same inequality
$$
 \cos\gamma\ge b\cos^b(\gamma/b)-(b-1)
$$
holds throughout $0\le\gamma\le\pi$. For $b\ge2$ write $u=\gamma/b$. Inductively $\cos(ju)\le\cos^j u$ for $1\le j\le b$, by angle addition and $0\le ju\le\pi$. Similarly $\sin(ju)\le j\cos^{j-1}(u)\sin u$. Differentiate the displayed difference with respect to $u$. Its derivative is nonnegative and its value at zero is zero. For $b=1$ the result is immediate. This proves the extension of equation (7) of diameter ten.

### Additional marks at positions three to five

Use the projected functional $N=(j,1)$, with $R=(1,0)$. A row is a lower bound for $N\cdot D$ where a single point $D$ of the projected body works across all $j$ in that row. The point can depend on the unknown configuration. The rows include the axis from $-R/3$ to $R$, the interval bounds on $Q$ and earlier positions, and the marks from the two-line interpolation in the asymmetric calculation.

Here is another useful family of rows. For $n=3,4$ let $A=P_{n-2}$ and $B=P_{n-1}$. The final step into $Q$ implies
$$
 y(B)\ge a-\delta x(B).
$$
To construct this inequality, at each end of the polar interval subtract $\Delta^2/4$ from the lower radius at the greatest allowed $G$, where $\Delta$ is the interval length. This pays for interpolating both the radius and the scalar product with $B$, each having absolute second derivative at most one. For the radius, differentiation gives
$$
 (\cos^n(\phi/n))''=\frac{n-1}{n}\cos^{n-2}(\phi/n)\sin^2(\phi/n)-\frac1n\cos^n(\phi/n).
$$
Divide the endpoint inequalities by their respective positive sines, allowing the less restrictive one for each $x$. This minimum of affine functions is concave. Evaluate it from below at $-1/8$ and $1$, then take the lower chord. The implementation rounds $\delta$ down and sets the intercept using the right endpoint, making the chord no higher. A small sine or out-of-range coefficients give the valid fallback $y\ge-1$.

For $0\le q\le 1/2$ use the fixed point
$$
 D=\frac{qA+(1-2q)B}{1-q}.
$$
Put $k=j-\delta>0$ and $g=|kR-2qN|$. As $|A-2B|\le|A|$ the following holds, including when $A,B$ have hidden components.
$$
 (1-q)N\cdot D
 \ge a+\tfrac k2 x(A)-\tfrac g2 |A|.
$$
Indeed expand $N\cdot B+qN\cdot(A-2B)$ and use $2B=A-(A-2B)$. For $n=3$ use $x(A)\ge|A|^2$. For $n=4$ use $x(A)\ge2|A|^2-|A|$ from the two-step angular bound. Completing the square gives the respective right sides
$$
 a-\frac{k}{8}+\frac{qj}{2}-\frac{q^2(1+j^2)}{2k},\qquad
 a-\frac{(k+g)^2}{16k}.
$$
`combos` uses $q=4/64,8/64,\ldots,32/64$. For $k\le0$ a dummy bound $-12$ is valid on $|j|\le6$. For $n=5$ omit this family.

The point used by a row is fixed, so the chord between any two row values remains a lower bound on that point's functional. At consecutive grid knots take the winning row at each end. At an intermediate knot chosen near the intersection of their chords take the **smaller** of the two chord ordinates. Each half can now be justified by its own winning row. Even a coincident knot is harmless. Hence the interpolated lower bound on the body's support holds for every $j$ in $[-6,6]$.

At any sample $x\in[-35/128,127/128]$ the minimum over these knots of lower support minus $jx$ is a lower bound on the upper boundary at $x$, after including the two tails $6(1-x)$ and $2+6x$ from the axis. This follows by the supporting half-planes of a convex body containing that part of the axis. Take the larger of zero and this bound. `pack` selects four such points, by areas only to choose which to keep. Rounding the ordinates down to multiples of $256/2^{24}$ makes the shear exact. At the two later stages use the earlier two-line marks directly.

### Terminal restriction and cuts

For each angular leaf choose a shear $X=x+m y$. Use the backward transfer and mixed-direction formulas on the $10-n$ remaining steps. `Line` uses the two angular endpoints of $Q$ with an interpolation remainder, as in the earlier diameter-ten calculation. This time the last level $\tau=-X(P_{10})$ is the only one requiring interval subdivision. `walk` starts from $[-3,H]$ with $H$ its certified upper bound. On a failure it splits the interval into two closed parts or fails the verification. No endpoint trial is accepted as a proof of an interval.

For a constraint $\tau\in[l,h]$ use the two separate joint bounds on the penultimate and antepenultimate levels from their sums with a multiple of $\tau$. The antepenultimate slot is raised to cover earlier positions in the continuation. Raise both other slots to at least that value. Each slot is also raised to the maximum contribution from before $Q$ or the exceptional short arm. This dominates the ordered three largest levels because there is only one terminal and one penultimate. For transverse bounds use the terminal restriction in both signs by the signed interpolation formula, the mixed bound on the penultimate, and unconditional reach to every earlier vertex. `compare` applies the ordered cap and cubic integrals of the same proof.

### Predecessor and sector tests

Write $T=(v,T_y,T_z)$ and $\tau=-T_y/v$. Then $v\ge1$ and $|T|\le3$. Apply the predecessor bounds to the supports excluding $T$, with the three-level sum $D+E+A_3$ for coning and the weaker $2D+E$ also available. Here $A_3$ bounds the third level. The starting component bounds in `pred` use the weaker sum, and `prepare` uses the stronger one for the maximum axial coordinate and the forward shear bound. In particular with $\tau\ge\alpha>0$ the bound
$$
 v\le\min_{j>0}\frac{D(j)+E(j)+A_3(j)}{1+j\alpha}
$$
holds over the sampled $j$. For any $\tau$ interval the predecessor has a single axial slot, inserted in the top three, as well as a support bound in both transverse directions. If the bound on $v$ is below one, or the bound on $-T_y$ below a positive $\alpha$, that interval is empty.

The bands in units of $1/256$ have endpoints $-768,122,170,218,256,768$. From position four onward also split the last band at $290,340,390,512$. At the first band use the upper endpoint to refine only the directions with nonpositive $j$ in $(-1,j)$. At higher bands also use the mark $(1,-\alpha)$ in unsheared coordinates. For a negative shear the mark is used as the primary one, with a direct comparison across the whole projection or an additional cut.

For the other comparisons take the greatest sheared abscissa of the regular marks as the primary one. Apply the two-sector or direct tests of the asymmetric placements. In the absence of a special reflected mark, coning from a mark $(X,Y)$ with $X\ge0$ supplies $(-X/3,-Y/3)$ and interpolation to $R$ supplies $(0,-Y/(3+X))$. Each side may use one companion or a pair with an outer cut. When using the pair, check that the primary is on the tested side and include the upper slope limit to both companions. The two sides can be combined when the lower slope limits add to a negative number and the upper limits add to a nonnegative one. All angular choices of shears and all sector choices are checked on their entire input intervals.

### Rounding and replay

The fixed-point rules are those of the six-plus-five verification and the diameter-ten verification. Some bounds for this extension follow.

* The absolute shear is at most $380/256$. Normal lengths are less than $4.4$ in the ordinary directional calculations. For mixed supports the program checks squared-length bounds of 200 and 160. The product in `combine` before the square root is bounded by $(64\cdot200+512\cdot160)2^{48}/16$.
* The new rows use $|j|\le6$, $|\delta|\le5$ and $|a|\le6$. For $k>0$ the least positive stored integer for $k$ is one. In the first penalty the largest product is no more than $32^2\lceil37\cdot2^{48}/2\rceil$, within the signed 64-bit range. In the second one $k+g<29$ up to rounding, and division by $16k$ precedes multiplication of the result by 64. Products $uj/32$ are exact because of the grid. A lower bound below $-260$ can be raised to that value as every projected position in those rows has norm at most one.
* An axial slot above 1.5 or directional bound above eight disables the corresponding comparison. For sectors the first marked abscissa is at most 1.5 when comparisons are used. The coning test itself needs no such restriction. Negative ordinates are allowed in the oriented tests with $Pq>Qp$. The denominator and integral bounds in the asymmetric calculation apply unchanged.

The program regenerates all 9,602 angular leaves over the predecessor bands. The compressed inputs give choices of subdivision and shear only.

## Nine and two

### Induction

Let the longer path be $R,P_1,\ldots,P_9$, the other $R,W_1,W_2$. The volume centroid is zero, $R=(1,0,0)$ and each step $A\to B$ satisfies $A\cdot B\ge |B|^2$. Starting with $x(P_1)\ge0$, prove the successive lower bounds
$$
 x(P_2)\ge0.16,\quad x(P_3)\ge0.34,\quad x(P_4)\ge0.41,\quad
 x(P_5)\ge0.55,\quad x(P_6)\ge1.01.
$$
Since $|P_6|\le1$, the final exclusion ends the proof. At stage $n$ only the bounds for earlier positions are used to enclose those positions. They and the two-step short branch have $-x<1/3$. Coning from $R$ requires some vertex with $-x\ge1/3$. Therefore the continuation from $Q=P_n$ must attain at least $1/3$ and $|Q|\ge1/3$.

Use the same polar coordinates $\phi,G$ as for the long paths. The formula $|Q|=\cos^n(\phi/n)\cos G$ also holds for $n=2$ since both steps obey the cosine decrease. Here $G$ is the loss angle in this formula. It runs from zero to 1.3, which suffices since $\cos(1.3)<1/3$. Discard angular boxes by the current target or inadequate reach. The angular arcs and additional marks use the earlier endpoints, support interpolation and reflected-step formulas in that proof. The code only applies the mixed rows `combos` at positions three and four.

### The second branch

At $n=2$ simply include the two-step support from $R$ in the common upper bound for earlier positions. This bound is repeated three times in the axial level estimates.

At later stages use $\omega\in[0,\pi/2]$, $v\in[0,1]$ and $w=1-2v$. The plane of $R,Q$ has coordinates $(x,y)$ with $y(Q)\ge0$. Use
$$
 x(W_1)=\cos^2\omega,\qquad -y(W_1)=w\cos\omega\sin\omega,
 \qquad |W_1|\le\cos\omega .
$$
These follow from the first step, allowing either sign of $w$. At a fixed angle the maximum against any normal in the plane uses one of the endpoints for $w$. For both angular endpoints use the reach with zero and one remaining steps, adding the angular interpolation error as for the one-step mark. Take the minimum with the corresponding unconditional bound from $R$. Include these two slots in the sorted list for the axial levels. The larger support in each tested direction covers both vertices in the ordinate bounds. There is no conditioning of the short terminal. On the long arm, condition only on $-X(P_9)$ as for the long paths, including the joint axial and mixed penultimate estimates. Here $X=x+m y/256$. The tested integer $m$ lies between zero and 380.

If $w$ has positive lower bound $w_0$, the projection of $R,W_1,0$ gives a reflected mark by taking the lower of the lines $w_0 x\tan\omega_{\min}$ and $w_0(1-x)\cot\omega_{\max}$, on $[0,1]$. A zero endpoint or an uncertain denominator can simply give the zero mark. The routine `Near.marks` rounds the two nonnegative slopes down, caps them at ten, chooses an abscissa and evaluates both lines there. Shear exactly at this mark. When the result has negative abscissa move to zero by interpolation to $R$. Otherwise an abscissa reduction uses interpolation toward $-R/3$, as in the six-plus-five integer calculation. The alternative mark at zero from a positive-side mark follows from the same centroid inclusion $-P/3\subset P$ for the whole body.

### Sector choices

All tests use the same common cap rule within each full comparison. Root comparisons can use a mark at $X=1-2^{-24}$ on the known axial segment. A coning test uses the sum of the three upper levels against a marked abscissa. A sector proof takes an oriented primary mark $(A,p)$, a companion $(B,q)$ with $A>B\ge0$ and $Aq>Bp$, and optionally a third mark. The oriented sector lower bound for the slope is returned by `orient`. The upper limit is $(q-p)/(A-B)$, reduced by the limit from a third mark if present. The outer comparison in that case also checks that the primary is on the required side. A whole comparison uses an upper line for the reflected ordinate on the other side. The two-sector joining conditions are those in the asymmetric diameter-ten argument.

The classes `LowCut`, `Lite` and `Bright` restrict the choice of marks. They use the root or the first selected upper mark as primary. `GridPoint` allows more choices, including the direct comparison. `Strong` also tries an outer restriction on the other side. For the latter, if a reflected sector has been excluded up to the separating line of slope $g$, the remaining region has
$$
 -y\le -p-g(A+t),\qquad X=-t .
$$
This is the extra upper line in `Capped`. The unreflected companion marks used in the remaining comparison have to lie on that side of the separating line. The code checks this at each such mark. Either this affine upper bound or the old supporting line can be chosen on a whole integration subinterval. Using one line on the entire subinterval retains the endpoint interpolation proof. The same calculation with signs exchanged works from the other side.

The angular split weights change after depth 18. Denser sets of positive normals in units of $1/64$ are available on some rows. The largest positive index is 225, so $|j-m/256|<5$ with $j$ the signed direction and $m$ the selected shear numerator. The mixed-support squared bounds of 200 and 160 are checked explicitly. The clipping slopes have magnitude at most 12. The additional product in the upper line has factors bounded by $12S$ and $9S$ with $S=2^{24}$. The other integer product and accumulation bounds are as in the long-path calculation. The largest ordinate errors and line choices are checked with directed integer arithmetic. The table of instructions controls subdivisions and choices of comparison. The program regenerates the angular domains and tests every required interval itself.

## Eight and three

The arms are $R,P_1,\ldots,P_8$ and $R,W_1,W_2,W_3$.

### Induction and short arm

The four successive targets are
$$
 100\,x(P_n)\ge 12,23,36,101,\qquad n=2,3,4,5
$$
respectively. The first step has $x(P_1)\ge0$. At each stage the earlier positions and the short arm have $-x<1/3$. Thus coning from $R$ requires some position at or beyond $Q=P_n$ to reach $-x\ge1/3$. In particular $|Q|\ge1/3$, so the polar and loss-angle parametrization of the nine and two argument, including the upper endpoint $1.3$ for the loss angle, applies. The final target is impossible.

For $W_1$ use the same coordinates $(\omega,v)$ as for nine and two. The continuations from $W_1$ have two, one and zero steps. The unconditional upper fields use all three lengths. `Near` uses one more step for the bound direct from $R$ at each length. Its reflected mark comes from $W_1$ and the axis, exactly as with two short steps. The new calculation allows conditioning on the terminal levels $\tau=-X(P_8)$ and $\sigma=-X(W_3)$, where $X=x+m y/256$. The integer shear numerator is between zero and 380.

### Simultaneous bounds on two early positions

Some angular boxes at the third and fourth stages use extra projected points. At $n=3$ write $B=P_2$ and at $n=4$ write $C=P_3$. Denote the relevant one by $D$. It steps directly to $Q=r(\cos\phi,\sin\phi,0)$. Thus $x(D)\cos\phi+y(D)\sin\phi\ge r$. The earlier arc and proved abscissa bounds give $L\le x(D)\le U$ inside $[0,1]$.

To find a lower affine bound $y(D)\ge\alpha-\delta x(D)$, take the two endpoints of the polar interval. At each, bound $r$ from below with the largest loss angle, subtracting another $\Delta^2/4$ for polar width $\Delta$. The error accounts for $\Delta^2/8$ each in interpolating the radius and the unit direction, since $|D|\le1$. Indeed the radius without the loss factor is a positive combination of cosines of frequencies of absolute value at most one by the binomial formula. When the endpoint sines are safely positive, solve the two inequalities for the ordinate at $x=L,U$, taking at each end the lower of the two answers. A line below both answers at both ends is below both affine functions throughout. Interpolating the two polar endpoint inequalities then proves the stated bound at the true angle. The routine `local_line` uses $-1$ if necessary.

The calculation also uses the following refinements of the bounds from earlier projected positions. Write $A=P_1$, $B=P_2$, $C=P_3$, $N=(i,1,0)$ and $P=w A+(1-w)B$, $0\le w\le1$. For $0\le t\le1$ the step inequalities give
$$
 |A-R/2-2tB|^2
 \le 1/4+2t x(B)-4t(1-t)|B|^2 .
$$
For $p>0$, set $z=1+w(2t-1)\ge0$. Completing a square yields
$$
 N\cdot P\ \ge\
 z N\cdot B+wi/2-p\big(1/4+2t x(B)-4t(1-t)|B|^2\big)
              -\frac{w^2(1+i^2)}{4p}.
$$
At stage three apply $y(B)\ge\alpha-\delta x(B)$ from `local_line`. For any $a,b$ with $b\ge0$,
$$
 |B|^2\ge 2a x(B)+2b(\alpha-\delta x(B))-a^2-b^2 .
$$
Substitution gives an affine lower bound over the entire interval for $x(B)$. This is `lens`.

At stage four eliminate $B$. Write $v=zN-2pt R$, $q=4pt(1-t)>0$. For any $s\in[0,1]$,
$$
 q|B|^2+v\cdot B\ge 4qs(1-s)|C|^2+2s v\cdot C-|v|^2/(4q).
$$
Subtract $4qs(B\cdot C-|C|^2)$ from the left side and minimize the resulting quadratic over $B$. Hence
$$
\begin{aligned}
 N\cdot P\ge{}& 2sz N\cdot C+wi/2+\frac{zi}{4(1-t)}\\
 &-p\left(\frac1{4(1-t)}+4ts x(C)-16t(1-t)s(1-s)|C|^2\right)
 -\frac{1+i^2}{p}\left(\frac{w^2}{4}+\frac{z^2}{16t(1-t)}\right).
\end{aligned}
$$
Now use the same affine bounds at $C$ in `lens`. The searches for the coefficients use floating point. Each substituted inequality uses dyadic choices with their range conditions and an outward lower bound on the result.

For both routines the same $P$ applies along a whole row of slopes $i$. Although $t,p,a,b,s$ can vary between slopes, they only certify the corresponding lower bounds for this particular point. Thus linear interpolation across slopes using the same row is valid, as required by the linear interpolation of support rows construction in the ten-plus-one proof.

Use these two completed-square estimates for $P=wP_1+(1-w)P_2$. For stage three use $w=1/8,2/8,\ldots,1$ and for stage four also use zero. For the normal $(i,1,0)$ and each fixed $w$, `lens` bounds the linear functional on this very same point $P$ over the whole angular box. Employ the affine bound on $B$ or $C$ just proved. The completed-square formulas give lower bounds at $L,U$ after replacing the squared norm by an affine minorant, and the smaller value applies everywhere. Combining different choices of multipliers **at different slopes for the same point** is valid by linear interpolation. The resulting rows supplement those for earlier arc points and the landmarks already constructed. Take the upper envelope of the interpolated lower bounds, then the guaranteed points in the projection by `pack`.

The floating optimization only proposes $t,s,p,a,b$. With $S=2^{24}$ the two mixing parameters $t,s$ are multiples of $1/128$ in $[1/32,31/32]$. The code requires $1/64\le p\le64$, $0\le a\le1$, $0\le b\le2$. Thus $4t(1-t)$ and its product with $4s(1-s)$ are exact in the working scale. It checks $|\alpha|,|\delta|\le4$, $-1/2\le i\le2$ and rounds the negative reciprocal term downward. The smallest $4t(1-t)$ exceeds $0.12$. The coefficients $1+w(2t-1)$ and $2s(1+w(2t-1))$ are exact and bounded by two and four. The affine minorant has absolute value at most $2+20+1+4=27$. Therefore the coefficient multiplied by $p$ has magnitude at most $8+4+27=39$. The squared-normal reciprocal numerator has magnitude below $5(1/4+4/(4\cdot0.12))<43$. These products are far below $32767S^2$ before division. Returned lower bounds can be raised to $-260$ and missing entries filled by $-12$ because the actual point has norm at most one and every sampled slope has magnitude at most six.

### The terminal rectangles

For one terminal, use the ordinary long-arm procedure and include all unconditional bounds on the short branch. For two, apply the level and ordinate rules separately, with the same $X$ on both arms. The short branch is treated as in the short continuation of seven plus four. It retains the unconditional bound on $W_1$ and the conditional axial and mixed bounds on $W_2$. For the sorted axial levels the short arm contributes the upper endpoint for $W_3$, the maximum of the $W_1$ and conditional $W_2$ bounds, and the $W_1$ bound itself. These are three slots for the three positions. `shared` groups equal triples of angular index and two endpoints for each arm separately, computes each bound once, then restores the matching pairs. This is the same reuse as in the paired verification.

The two-dimensional search begins at the full product with lower endpoints $-3$. A split on one axis reduces its upper interval by the smaller of half its length and a fixed step, $1/26$ or $1/22$ rounded down. Both closed children are retained. The list in `verify_grid` supplies some initial splits by binary path number. A retry starts at the full product again. Every final rectangle passes the comparison or the entire check fails.

In `tunable` let $R_0=(1-1/S,0)$, let $Q'$ be the first selected upper mark, $T'$ a further upper mark and $W'$ a mark in reflected coordinates. A lower threshold $w_*$ certifies the reflected sector with $R_0,W'$. The remaining projection satisfies $-y\le w_*(X(R_0)-X)$ and must retain $Q',T'$. The two linear inequalities involving $-w_*$ check just this. Inside the remainder, make an upper cut through $Q'$ using $T'$ and check that $R_0$ lies on the retained side. Among several eligible cuts one may take the smallest threshold, since the finite minimum is attained by an actual pair. Use these two lines as additional bounds in the direct moment comparison with $R_0,Q'$. The code computes $w_*$ and the upper cut on the same terminal rectangle. Reusing an upper bound valid on a larger region in any of these comparisons is legitimate.

### Traversal and checks

`getangles` starts with the entire four-parameter box and makes six automatic bisections. A zero instruction requests both children. Every positive instruction names a comparison to verify. `wide` groups cells by the **exact endpoints** of their first two angular coordinates and `crop` expands the resulting long-arm information before the short-arm comparison. No quantities involving the other two angular coordinates enter that grouping. Fine grids change only the set of normals available. Support selection minimizes a floating estimate and evaluates the chosen normal again in integer arithmetic. The bounds on all remaining products follow those in the nine and two and long-arm arguments.

## Reading the verifier

`verify_all` lists the complete checks. In particular it calls `supporting_estimates` with Python integers and fractions, and `earlier_result` for the earlier successive-position calculation and the example. All other code works from declared constants, subdivisions and locally checked proposals. Calling a stage separately can require earlier setup, including the coefficient of `PEN` set just before the long-arm calculation. Run the file as a whole.

The compressed literal strings are data. They are decoded with Base85 and LZMA. In `earlier_result` the line before the first newline of the expanded string is a JSON dictionary in list form. Bytes 0 through 6 are list lengths followed recursively by the entries. Codes 7 to 252 index the dictionary with offset seven. A byte $b\ge253$ also consumes the next byte $c$ and uses code $253+256(b-253)+c$. The decoded object is supplied to `check_five`. Only the storage of the table and the selection of which previous checks to run have changed in this part.

In the new calculations the angular instructions correspond to cells, in the order regenerated by the subdivision routines. `getangles` is used for eight plus three and for stages three through six of nine plus two. It sorts each generation by the sums of lower and upper endpoints in each coordinate for compression and undoes that permutation before subdivision. Each zero gives both closed children. At completed leaves, grouped processing changes only the order of checking. The two cases use distinct instruction sets, `control8` and `instruction`. The numbers 90 through 129 in `control8` select one of twenty shears and one of two integration grids at the third position. `TAG9` is an optional additional choice of marks and cuts. For a nonzero byte its quotient by sixteen selects the cut arrangement. Its remainder selects the two companions by quotient and remainder modulo four. `Routed` either takes a reflected cut at the root and a direct comparison, or a common line at an upper mark with an optional further reflected cut. In each case it checks the slopes, containment and moment comparisons anew. There is no stored success flag.

In `verify_grid` each initial path number represents a split, with the two successors numbered $2p,2p+1$ for parent $p$. All comparisons not settled by earlier bounds must still be checked in both children. If a cell exceeds the rectangle budget the verifier retries **that entire cell**, first without these preliminary splits. An optional final call to `walk2` also starts from the original rectangle. Each attempt must close every branch of a cell for that attempt to count. The retry rules explain why the number of tested rectangles can vary with changes in numerical proposals.

For clarity about arithmetic, when both endpoint multipliers equal the working unit $S$, the verifier uses $H$ directly in place of $\lceil SH/S\rceil$. Gain calculations can omit the opposite boundary, which occurs only in a loss upper bound. In `compare` the abscissae are multiples of three grid units, checked where used. `orient` instead contracts the gain interval and extends the loss interval outwards as described above. The extra sliver below the threshold is conservative. If the threshold is reached, that sliver is attained, so any lower squared clearance there is at most the corresponding upper squared distance used for loss.

For the dense grids `fine` uses $3\le J\le225$ with $j=J/64$. Even for the cap endpoints the unnormalized ordinate computed from $H$ has magnitude less than $420$ in physical units, using $|H|\le8$, multipliers at most two and $0\le zf\le3$. Before dividing by $J$ the extra factor is only 64. Ordinates entering a square are clipped or checked as above. Steep slopes are normalized before squaring. A direct upper estimate exceeding the allowed range invalidates that comparison. Where `Envelope` uses single or double precision to suggest an index, it subsequently reads the integer support and positive integer directional index at precisely that index. The minimum need not be attained by the suggestion. Any one of those lines is an upper bound. A floating square root used to suggest an integer is followed by checks of both bounding squares. An unfinished cover or failed required inequality stops the program.


In the eight-plus-three calculation `Repeated` sometimes avoids another search of the same upper lines. A lookup is local to one envelope with fixed direction indices and integer supports. It requires equality of both endpoint arrays and their scale factors. The extra midpoint argument is used solely to suggest a line, so the two previously certified ordinate bounds remain valid regardless of the midpoint suggestion.


### Local check of the combined file

The local `tools/oma.sh check` returned exit code zero in the one-core Docker sandbox after 529 seconds and compared the two endpoints exactly. The SHA-256 of `run.py` was `0766982c95d69613c18264b3a2aefb47c24447a51b62aa5e466d24b77dceaf1b`. The image used the checker’s Python 3.12 slim base. The container could not validate the package index certificate, so the pinned NumPy 2.2.6 and mpmath 1.3.0 wheels were downloaded outside Docker, verified against the package index hashes, and installed offline. Neither the checker nor its limits were changed. Runtime is machine-dependent.

The six diameter-eleven cases have separate integer and interval calculations in the research notes. For a way to check the totals from the program here, the four eight-plus-three stages have 1,672, 65,904, 38,647 and 2,043 angular leaves respectively. The stage with 65,904 leaves reaches depth 31. The counts for terminal rectangle tests can depend on which valid bounds are selected. An interval comparison by the sandbox checks reproduction of the stated endpoints. The geometric arguments and error estimates require review in addition.

## Sources and scope of the computation

The geometric starting point is the [blocking argument of Bozóki, Domokos, Papp and Regős](https://arxiv.org/abs/2401.17906). [Liuning Peng](https://hexagonmath.org/pdf/2612.01593v1) obtained bounds of 11 and 14. Related earlier work includes the cone argument in [PR 298458](https://github.com/lefttosolve2/open-math-agents/pull/298458), its refinement in [PR 297305](https://github.com/lefttosolve2/open-math-agents/pull/297305), the diameter exclusions in [PR 288843](https://github.com/lefttosolve2/open-math-agents/pull/288843) and the examples in [PR 328705](https://github.com/lefttosolve2/open-math-agents/pull/328705). Both the particular fourteen-point example and the successive-position test for the shorter trees are from [PR 351492](https://github.com/lefttosolve2/open-math-agents/pull/351492). Its proof of Claim 5 and the integer error bounds there are part of the mathematical references for this computation. Pages and programs at the fixed revision are linked in the reproduction section.

The present calculation replaces the remaining twelve-vertex search by the comparisons above. The search for effective inequalities used Python, NumPy, numerical optimization and C++ interval prototypes. None of those search logs is input to the verifier. The thirteen-vertex case is **not decided** by this calculation.
