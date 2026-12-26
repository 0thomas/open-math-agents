# Rational mono-monostatic solids, symmetry and radius bounds

For the [least possible number of faces](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-mono-monostatic-polyhedron), the interval checked here is
$$
 13\le F^\ast\le 111.
$$
In particular **yes**, a homogeneous example with fewer than a thousand faces exists. The exact minimum is still open. Earlier submissions already give this answer and interval. The additions here concern which shapes and which joint counts can achieve a small face count.

* An exact check of 60 rational polyhedra gives the table below. The smallest edge count in it is 256, with 5 different face counts at that edge count. The smallest vertex count is 114, attained at 168 faces. One example has both counts at most 131. The table improves on the supplementary counts in [#329611](https://github.com/lefttosolve2/open-math-agents/pull/329611), which include 259 edges, 137 vertices, and 179 vertices at 111 faces. Here there is a 111-face example with 176 vertices. These secondary results are existence bounds.
* With 128 faces one can attain an acute, right or obtuse angle at the centroid between the two equilibria by sliding just one supporting plane. All 1,508 edge comparisons retain their strict signs. The exactly perpendicular example has an algebraic specification. Another rational example with 184 faces has an angle of about 102.413 degrees.
* A face minimizer has no rotational symmetry of order three or higher. Order three requires at least 133 faces, order six at least 1,303 and a half-turn at least 43. More generally the lower bounds for order $q$ grow at least as $(64/\pi^2+o(1))q^3$.
* One 184-face solid permits arbitrary pointwise density changes of up to 3.0006%. One 176-face solid permits 2.7762%, one 144-face solid permits 1.4088% and one 129-face solid permits 1.0118%. At 111 faces and 218 vertices, one solid permits 142 parts per million and a second permits 133 with a larger tolerance for center displacement. Both the center and the density columns bracket the **first degeneracy** within one part per million for every row.
* The affine and joint columns bound the first degeneracy under simultaneous displacement and shape change. A 111-face example allows any affine map of condition number up to 1.000056, and another allows 1.000034 together with a center shift by 34 millionths of the original inradius in any direction before the map. At 112 faces the corresponding allowances reach 1.000324 and 197 millionths in the joint test. At 176 faces an example allows a condition number greater than 1.01 with uniform density.
* If the stable foot, centroid and unstable vertex lie on one line, then there must be at least fifteen faces and $R/r<2.85$, even for an asymmetric solid. Here $R$ is the greatest vertex distance from the centroid and $r$ the least distance to a facet plane.
* A mirror plane requires at least 16 faces. In particular a 13-, 14- or 15-face example would have **no nontrivial symmetries**. At 13 faces every plane through the centroid and both equilibria must give a section with at least two local radial minima.
* One example with 136 faces and 268 vertices has $R/r<1.985$. A thirteen-face example would have $R/r>3.17$. This uses a spherical covering calculation on 514 possible trees, with estimates for the leaves and for overlap at branch points, followed by a comparison of the two opposite volume moments.
* Comparing sections normal to the two equilibrium directions and projecting along a chord gives $R/r<22.8$ for every example. At most 28 faces implies $R/r<22.5$, at most 18 implies $R/r<22$, and thirteen faces implies $R/r<21.5$.
* An independent argument uses the face and vertex trees together. It gives quantitative lower bounds for solids close to a centered sphere. In particular a face minimizer has $R/r>1.2263$. If $R/r\le1.04$ at least 1,001 faces are needed, while $R/r\le1.01$ requires at least 5,705. It also gives an asymptotic lower bound as $R/r$ tends to one.

All five examples with 176 faces and 346 vertices have identical labeled incidences and **the same signs of all four comparisons at every one of the 520 edges**. Their radius ratios include values below two and above four. Thus even that full sign information and the face lattice do not determine which side of $R/r=3.17$ a realization lies on. This observation concerns distinct examples, with no assertion about a continuous deformation.

The additional results do not raise the unconditional lower endpoint. The radius bounds apply without any assumption that the faces are triangles or the vertices have degree three.

## What to run

Run `python -I run.py` with the repository's physics environment. No input files or network are needed. A one-core Docker run takes about eight minutes here. The first part of the output gives $F,V,E$, zero-based stable and unstable indices, and $\lfloor10^6 R/r\rfloor$ for every solid, with four tolerances in parts per million (ppm). The next lines give the symmetry and radius implications and the counts in the lower proof. Only the final JSON line claims the interval.

| Faces | Vertices | Edges | Stable | Unstable | $\lfloor10^6 R/r\rfloor$ | Center (ppm) | Density (ppm) | Affine (ppm) | Joint (ppm) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 111 | 176 | 285 | 10 | 26 | 3042696 | 2 | 2 | 1 | 0 |
| 111 | 218 | 327 | 10 | 27 | 3035266 | 69 | 142 | 36 | 23 |
| 111 | 218 | 327 | 10 | 27 | 3035271 | 82 | 133 | 39 | 27 |
| 111 | 218 | 327 | 10 | 27 | 3035243 | 68 | 103 | 56 | 30 |
| 111 | 218 | 327 | 10 | 27 | 3035245 | 75 | 106 | 50 | 34 |
| 112 | 160 | 270 | 10 | 159 | 3083728 | 22 | 32 | 10 | 7 |
| 112 | 220 | 330 | 10 | 29 | 3034482 | 401 | 824 | 209 | 137 |
| 112 | 220 | 330 | 10 | 29 | 3034357 | 395 | 594 | 324 | 178 |
| 112 | 220 | 330 | 10 | 29 | 3034377 | 437 | 616 | 289 | 197 |
| 113 | 150 | 261 | 0 | 2 | 3045892 | 12 | 17 | 8 | 5 |
| 113 | 222 | 333 | 10 | 28 | 3044670 | 711 | 1462 | 371 | 244 |
| 113 | 222 | 333 | 10 | 28 | 3044445 | 700 | 1053 | 574 | 315 |
| 113 | 222 | 333 | 10 | 28 | 3044459 | 774 | 1092 | 512 | 348 |
| 114 | 148 | 260 | 0 | 2 | 3053700 | 0 | 0 | 0 | 0 |
| 115 | 147 | 260 | 0 | 2 | 3055550 | 62 | 100 | 40 | 26 |
| 116 | 144 | 258 | 0 | 2 | 3046094 | 11 | 18 | 8 | 4 |
| 117 | 142 | 257 | 10 | 134 | 3105491 | 5 | 9 | 4 | 2 |
| 118 | 140 | 256 | 10 | 134 | 3103647 | 49 | 74 | 36 | 20 |
| 118 | 232 | 348 | 10 | 29 | 3005574 | 2496 | 3223 | 1183 | 805 |
| 119 | 139 | 256 | 10 | 134 | 3099255 | 72 | 117 | 37 | 24 |
| 120 | 138 | 256 | 10 | 134 | 3095771 | 26 | 46 | 19 | 11 |
| 120 | 236 | 354 | 10 | 29 | 3032173 | 2583 | 5303 | 1340 | 882 |
| 121 | 137 | 256 | 10 | 131 | 3101339 | 56 | 97 | 41 | 24 |
| 122 | 136 | 256 | 10 | 131 | 3100922 | 3 | 6 | 2 | 1 |
| 125 | 135 | 258 | 10 | 131 | 3086411 | 3 | 6 | 2 | 1 |
| 127 | 134 | 259 | 10 | 130 | 3096387 | 10 | 18 | 7 | 4 |
| 128 | 132 | 258 | 0 | 112 | 3009889 | 89 | 135 | 64 | 37 |
| 128 | 251 | 377 | 10 | 29 | 2566155 | 5 | 9 | 1 | 1 |
| 129 | 131 | 258 | 0 | 112 | 3016929 | 41 | 68 | 30 | 17 |
| 129 | 253 | 380 | 10 | 29 | 2565202 | 0 | 0 | 0 | 0 |
| 129 | 254 | 381 | 10 | 28 | 3045895 | 4943 | 10118 | 2553 | 1683 |
| 129 | 254 | 381 | 10 | 28 | 3045541 | 4929 | 7191 | 3963 | 2196 |
| 129 | 254 | 381 | 10 | 28 | 3044756 | 5429 | 7508 | 3540 | 2420 |
| 131 | 130 | 259 | 0 | 112 | 3012584 | 7 | 13 | 5 | 3 |
| 133 | 129 | 260 | 0 | 112 | 3001234 | 8 | 11 | 6 | 3 |
| 136 | 268 | 402 | 10 | 26 | 1984010 | 85 | 174 | 51 | 32 |
| 138 | 128 | 264 | 10 | 124 | 3085015 | 71 | 121 | 48 | 30 |
| 140 | 127 | 265 | 10 | 123 | 3087128 | 20 | 28 | 10 | 6 |
| 141 | 125 | 264 | 10 | 121 | 3101967 | 17 | 29 | 12 | 7 |
| 144 | 124 | 266 | 10 | 120 | 3079515 | 85 | 127 | 62 | 36 |
| 144 | 281 | 423 | 10 | 29 | 3045862 | 10002 | 14088 | 4602 | 3150 |
| 144 | 281 | 423 | 10 | 29 | 3046361 | 8106 | 11593 | 6407 | 3576 |
| 144 | 281 | 423 | 10 | 29 | 3045379 | 8841 | 12103 | 5227 | 3927 |
| 144 | 281 | 423 | 10 | 29 | 2607596 | 0 | 0 | 0 | 0 |
| 145 | 123 | 266 | 10 | 119 | 3079966 | 6 | 10 | 4 | 2 |
| 147 | 122 | 267 | 10 | 118 | 3075642 | 34 | 56 | 24 | 14 |
| 152 | 121 | 271 | 10 | 117 | 3104026 | 68 | 97 | 49 | 29 |
| 153 | 117 | 268 | 7 | 110 | 3082062 | 86 | 143 | 62 | 36 |
| 155 | 116 | 269 | 7 | 110 | 3067815 | 8 | 14 | 4 | 2 |
| 158 | 115 | 271 | 7 | 107 | 3083586 | 14 | 28 | 10 | 6 |
| 168 | 114 | 280 | 6 | 105 | 3075832 | 68 | 115 | 35 | 23 |
| 176 | 346 | 520 | 10 | 29 | 4036695 | 26 | 37 | 12 | 9 |
| 176 | 346 | 520 | 10 | 29 | 1987121 | 11 | 21 | 5 | 3 |
| 176 | 346 | 520 | 10 | 29 | 3020955 | 13613 | 27762 | 7049 | 4640 |
| 176 | 346 | 520 | 10 | 29 | 3027092 | 13693 | 19455 | 10783 | 6025 |
| 176 | 346 | 520 | 10 | 29 | 3019487 | 14944 | 20427 | 9706 | 6630 |
| 184 | 364 | 546 | 10 | 29 | 3011247 | 14701 | 30006 | 7643 | 5024 |
| 184 | 364 | 546 | 10 | 29 | 3026715 | 14708 | 20932 | 11572 | 6467 |
| 184 | 364 | 546 | 10 | 29 | 3015076 | 16087 | 22070 | 10456 | 7137 |
| 184 | 364 | 546 | 10 | 29 | 2702404 | 0 | 0 | 0 | 0 |

### Guide to the certificate

The upper endpoint comes from the smallest face count in the table. The program checks **all** rows. The lower endpoint comes from the monostability argument in the appendix. Each nonstable face has a face that blocks its perpendicular projection. The resulting directed tree encodes a necessary condition on every combinatorial type. An exclusion for every rooted tree on twelve labels, including padding by redundant inequalities to cover smaller sizes, rules out every solid with fewer than thirteen faces. The replay has 4,766 trees on twelve labels. It handles 4,644 by the shared tests, four by the special tests, and 118 by the path calculation. On thirteen labels only the shared test is reused before the spherical covering calculation. The collinear case uses the same tree generator on fourteen labels, with a different set of exclusion tests.

The certificate uses exact integer and rational operations or outward bounds as detailed below. Search residuals, nonlinear optimizer termination and floating plots have no role in the interval. Any failed verification stops the run before the interval is printed.

## Reading the explicit vertices

`POINTS` is Base85-encoded XZ data. After decoding it as in `solid_records`, read the resulting ASCII lines in order. The first three 111-face examples have a two-integer header giving the face and vertex counts $F,V$. The next $V$ lines are integer quadruples $(X,Y,Z,d)$ denoting the rational points $(X/d,Y/d,Z/d)$. The following $F$ lines give the vertex indices on candidate planes. Each line contains just its list of indices, with no length prefix. The order within such a list is immaterial. The program recovers the cyclic order independently.

For the supplemental examples the same rational coordinates are stored as expressions sharing determinants. These records have headers $F,V,D$, followed immediately by the $F$ incidence lists and then $F+V$ expression lines. The indices $0,\ldots,F-1$ name auxiliaries, and $F,\ldots,F+V-1$ name the vertices in order. A line gives its index, followed by any pairs $(j,t)$ of coordinate number and numerator. Apply the three-argument formula below to the already specified incident vectors and the rows $(D e_j,t)$ given by these pairs, three inputs in all. This is just an integer arithmetic expression for a quadruple. The same symmetric formula that computes a plane from three points also computes a point from three planes. Only the resulting vertices are retained. The program rebuilds and verifies all planes independently.

For example, after importing the file as a module, `next(solid_records())` in its namespace returns the first list of explicit rational vertices and its list of proposed facets. No numerical solver is used to unpack any record.

### Hull and mass

The solid is the convex hull of the listed points. Write $a/d_a,b/d_b,c/d_c$ for the first three points of a proposed facet. Its plane is
$$
 (d_a b\times c+d_b c\times a+d_c a\times b)\cdot X
 = \det(a,b,c).
$$
A zero determinant is rejected. Divide the four coefficients by their gcd and choose the sign so the right side is positive. All points must be in the resulting half-space. The zero-slack points must be exactly the proposed list, with some point strictly on the inner side. Thus the hull is three-dimensional and every proposed plane supports a true facet. The code checks distinct points and planes. Three independent incident normals at each point prove that every point is a vertex.

Two distinct supporting facets with two common vertices meet in their joining edge. For each facet these edges form one cycle through all its vertices, as checked by the code. Each vertex of the polygon therefore already has its two sides accounted for. Thus every side is shared with another listed facet. The graph of facets joined across edges of a three-dimensional convex polytope is connected, so the list is exhaustive. The Euler relation is also checked.

The origin is strictly interior by the positive plane offsets. Triangulate each facet in a fan and cone each triangle to the origin. For a triangle with ordinary rational coordinates $x,y,z$, set $D=|\det(x,y,z)|$. The tetrahedron has volume $D/6$ and centroid $(x+y+z)/4$, so
$$
 G=\frac{\sum D(x+y+z)}{4\sum D}.
$$
The implementation clears the denominators by the square of the least common multiple of the triangle denominator products. These are mass and first moments for the **solid**.

### Exact equilibrium tests

For an edge from $v$ to $w$ between facets $a\cdot X=h$ and $b\cdot X=k$, put $H=h-a\cdot G>0$, $K=k-b\cdot G>0$. The program determines the signs of
$$
 f=H(a\cdot b)-K(a\cdot a),\quad g=K(a\cdot b)-H(b\cdot b),
$$
$$
 t=(v-G)\cdot(w-v),\quad u=(w-G)\cdot(v-w).
$$
Only positive denominators are cleared. Every one of these comparisons is required to be nonzero.

The foot on the first plane violates the second inequality precisely for $f>0$. Its polygon is cut out within that plane by the inequalities across its sides, so it is stable precisely when none of its sides gives a violation. Similarly $t>0$ gives a direction of strict first-order ascent at $v$. The incident edge directions generate the tangent cone, so strictly negative tests on all incident edges are equivalent to strict negativity against **every** other vertex.

The foot on the line is in the open edge exactly when $t,u<0$. Subtracting $G$ from this foot gives a linear combination of $a,b$ with coefficients $-g/\Delta,-f/\Delta$, where $\Delta=(a\cdot a)(b\cdot b)-(a\cdot b)^2>0$. Thus the edge is a saddle exactly when all four tests are negative. Strict tests also rule out any foot on a face boundary, edge foot at an endpoint, or vertex vector on a normal-cone boundary. Every row must have exactly one stable face and one unstable vertex and no saddle. A closest supporting plane gives a stable face because the centered inscribed ball touches there and every other plane is strictly clear at that point. A farthest vertex is unstable by Cauchy–Schwarz and distinctness. These identify the radii used in the sixth column, checked by squaring and integer square root.

## Search and sources

The search started from the two families in [Cameron-Lyons #329611](https://github.com/lefttosolve2/open-math-agents/pull/329611) and [qadmium #333779](https://github.com/lefttosolve2/open-math-agents/pull/333779). The 111-face examples here all come from the second family. For the 218-vertex examples I changed the triangulations along paths in the polar and reoptimized the geometry for the density, displacement and affine guarantees. The smaller vertex count uses a sequence of edge contractions and changes to the adjacency and tree data. The 136-face example with $R/r<1.985$ uses a penalty on squared distance to the unstable vertex in a continuation of the second family. The first family provided the starting points for the small edge and small vertex counts at larger face counts. The general construction problem and the large explicit examples are in [Schettini Gherardini, arXiv:2609.07827](https://arxiv.org/abs/2609.07827). For the mechanical complexity $F+V+E-2=2E$ of this equilibrium class see [Balancing polyhedra](https://arxiv.org/abs/1810.05382).

The numerical search works simultaneously with the vertex coordinates and polar plane vectors, maintaining a pair of rooted trees and their cyclic edge orders. I varied both incidence lists through edge contractions and splits, local changes to the polygonal faces, and changes of which tree uses an edge. To vary the angle I also penalized the squared difference between the target and the scalar product of the stable plane vector and the unstable vertex, both relative to the centroid. At a fixed incidence list I optimized strict ascent margins subject to the incidence equations, positive orientations and zero volume first moment. Multipliers and second-order estimates helped choose which splits and contractions to try. The search used Python, NumPy, SciPy, C++, Eigen, CasADi and IPOPT. To get exact incidences, peel low-degree nodes of the vertex-facet incidence graph and reinsert in reverse order. At each reinsertion, round free coordinates to rationals and solve the remaining linear equations exactly. This is the rational realization technique also used in #329611. Only the resulting explicit coordinates are needed to verify the construction.

Prepared with OpenAI Codex, model GPT-6. The section on the inherited lower certificate gives the revision numbers and attribution for the reused code, data and proof notes under Apache-2.0. The hull and equilibrium checks here use the same geometric identities as the earlier work. The rotational proof builds on the inner meridian approach in [#300179](https://github.com/lefttosolve2/open-math-agents/pull/300179) and its references. The second meridian, the weighted comparison, the spherical and logarithmic estimates and the tolerance calculations are additions here. The nested-section calculation for collinear equilibria compares every pair of positive and negative heights after a homothety. The mirror-section calculation extends the transfer of #300179 to bound the maximum radius, and the argument excluding a single reflected pair uses the roof and the volume first moment.

## The angle between the two equilibrium directions

The angle $\psi$ at the centroid between the stable foot and the unstable vertex can be acute, exactly right or obtuse. All three possibilities occur with **128 faces and the same incidences**. Here are five of the rational inputs, with approximate angles for orientation. The proof uses the integer column, the floor of a billion times the cosine. This is obtained by squaring and integer square root of the normalized scalar product, rounding towards minus infinity also for negative values.

| Faces | Vertices | $\lfloor10^6 R/r\rfloor$ | $\lfloor10^9\cos\psi\rfloor$ | Approximate degrees |
|---:|---:|---:|---:|---:|
|136|268|1984010|359003177|68.961|
|128|251|2566155|−8|90.0000005|
|129|253|2565202|−14120522|90.809|
|144|281|2607596|−105345831|96.047|
|184|364|2702404|−214954040|102.413|

The nearly perpendicular example in the table has its unstable vertex strictly on the opposite side of the central plane parallel to the stable facet. Here is how to obtain an **exactly perpendicular** example by moving just one supporting plane.

Use the 128-face, 251-vertex example. Keep all plane normals fixed. For $0\le t\le1$ multiply the offset of face 25 by $1+t/10^5$, keeping all other offsets fixed. Indices start at zero. Recompute the vertices of that face by triple intersections at $t=1$. The routine **right_angle** verifies the hull there with the same incidence lists, normals and adjusted offsets. Linearly interpolate the matched vertices. Every incident equality and every strict nonincident inequality persists since all are affine in $t$. Vertex ranks persist, so the same argument as for the original hull applies throughout. The edges keep their directions because each lies on two planes with fixed normals and no edge can shrink to zero. Indeed two distinct original vertices differ in some face incidence, hence remain distinct. The origin remains interior.

The volume is a polynomial of degree at most three in $t$, and each first moment has degree at most four, by the tetrahedron formula. The determinants there cannot change sign. Write the centroid as $M(t)/D(t)$ with those degree bounds for the vector numerator and the positive denominator respectively. The routine uses the same denominator for each vertex at all five evaluation points $t=k/4$, namely four times the least common multiple of its two endpoint denominators. Thus the raw centroid computation without gcd reduction uses a single constant clearing factor.

The signs of the four equilibrium comparisons at each edge are signs of polynomials of degree at most four, allowing a fixed sign reversal for one endpoint. For each endpoint $v(t)$ take the dot product of $D(t)v(t)-M(t)$ with the fixed edge direction. For a face with inequality $a\cdot X\le h(t)$ the needed slack times $D(t)$ is $h(t)D(t)-a\cdot M(t)$. The plane comparisons are constant linear combinations of these expressions. In particular all polynomial values checked in a single row are in the same units. The factor $4\cdot10^5$ in the code clears the moving offset.

For a polynomial $P$ of degree at most four let $a,b,c,d,e$ be its five values in increasing order of $k$. Its coefficients in the basis $\binom4i t^i(1-t)^{4-i}$ are
$$
 a,\quad (-13a+48b-36c+16d-3e)/12,\quad
 (13a-64b+120c-64d+13e)/18,\quad
 (-3a+16b-36c+48d-13e)/12,\quad e,
$$
as is verified by substitution at the five distinct arguments. All coefficients for each of the $4\cdot377=1508$ comparisons have the same strict sign. Since the basis is nonnegative and sums to one, all the signs persist throughout. The solid remains nondegenerate, with just stable face 10 and unstable vertex 29.

Finally take the dot product of the fixed outward normal of face 10 with $D(t)v_{29}(t)-M(t)$. The endpoint signs are strictly negative and strictly positive. Its five Bernstein coefficients are also strictly increasing. Differentiating gives a sum in the cubic Bernstein basis with coefficients four times their successive differences. Thus this polynomial has a unique zero in $(0,1)$, specifying the algebraic parameter of the perpendicular example. The exact right angle is an additional existence result. All upper endpoint data in the main table remain explicit rationals.

## Stability under a change of mass distribution

These are additional properties of the explicit examples. Here we analyze the center and density columns in parts per million. Both use the same fixed solid and its original uniform centroid $G$. In particular one 144-face example tolerates a 1% deviation in density at every point. It also tolerates a change of center by 1% of its inradius in any direction. One 176-face example tolerates more than 2% deviation in density and one 184-face example more than 3%. The two guarantees apply separately.

* The center column $d$ means that using **any** center $X$ with $\|X-G\|\le10^{-6}d r$ preserves the equilibrium classification and nondegeneracy, where $r$ is the inradius about $G$.
* The density column $e$ means the same holds with the actual center of **any** measurable density between $1-10^{-6}e$ and $1+10^{-6}e$ times a positive constant.

In each column the displayed integer is safe, and the next integer allows degeneracy. A zero therefore means a positive tolerance smaller than one part per million. The bounds concern static equilibria with the geometry held fixed.

### Which signs suffice

Retain the two endpoint comparisons at every edge. Retain the two plane comparisons there only if the projection of $G$ onto the line of that edge lies in the open edge. These are all affine sign tests $\ell(X)=h+n\cdot X$ with the other data fixed, as listed in the function that generates the tests. The retained signs keep all vertex and saddle classifications unchanged. If a perpendicular foot onto a face plane reaches the boundary of that face, it belongs to a closed edge and must also be the foot onto its line. It cannot be an endpoint by the endpoint tests. Thus the corresponding plane test was retained and would have to vanish. Along a continuous path preserving all retained signs this cannot happen, so the stable faces stay the same as well. For center changes take the straight path. The center stays interior since $d<10^6$ in the table. For density changes interpolate the densities. Their centroids are interior and depend continuously on the interpolation parameter.

### Center and density bounds

The distance to the sign hyperplane is $|\ell(G)|/\|n\|$. Divide by $r$ and take the minimum over the tests. For the density calculation use expectation under uniform volume measure and let $Y$ be a random point in the solid. With relative density $1+\eta(Y)$ the sign is determined by
$$
 \mathbb{E}[(1+\eta(Y))\ell(Y)]=\ell(G)+\mathbb E[\eta(Y)\ell(Y)].
$$
By Cauchy–Schwarz the magnitude of the last term is at most
$$
 \|\eta\|_\infty\sqrt{\ell(G)^2+\operatorname{Var}(n\cdot Y)}
 \le \|\eta\|_\infty\sqrt{\ell(G)^2+n^\top\mathbb E[YY^\top] n}.
$$
We use this to discard tests whose resulting lower bounds are already large enough. The estimates use the minimum of
$|\ell(G)|/\sqrt{\ell(G)^2+n^\top\mathbb E[YY^\top] n}$.

For the volume tetrahedron with vertices $0,x,y,z$ and $s=x+y+z$, the average of $YY^\top$ is
$$
 (xx^\top+yy^\top+zz^\top+ss^\top)/20.
$$
This follows by integrating the quadratic barycentric monomials, whose averages are $1/10$ for the squares and $1/20$ for the distinct products. Weight by $D$ as in the centroid calculation.

For speed use integers at scale $T=10^{20}$. Floor each of the three scaled coordinates of $G$ to get $C$. With $L=\sum |n_i|>0$ the quantity $|Th+n\cdot C|-L$ is a strict lower bound on $T|\ell(G)|$ because every coordinate error is strictly less than one. Check positivity and bound the stable plane numerator from above analogously. The matrix $B$ sums the floors of the scaled, $D$-weighted second moments entry by entry over $N$ tetrahedra. With $M=\sum \lfloor TD\rfloor>0$,
$$
 n^\top\mathbb E[YY^\top]n\le(n^\top B n+NL^2)/M.
$$
This covers both signs of off-diagonal entries. For each discarded test this is enough to prove the density guarantee. For the center tolerance the program also uses the other endpoints of the enclosures for $|\ell(G)|$ and $r$. The two minima after rounding down agree.

### Sharp density threshold

For a fixed test the exact least relative density change, in supremum norm, that can make it vanish is
$$
 \frac{|\ell(G)|}{\mathbb E|\ell(Y)|}.
$$
The triangle inequality gives necessity. For sufficiency, perturb the uniform density by a multiple of $-\operatorname{sign}(\ell(G)\ell(Y))$. Its integral against $\ell$ has the required opposite sign and magnitude. We use this argument at a minimum strictly below one, so the resulting density is positive.

Either minimum over the retained tests gives the first loss of nondegeneracy. Indeed, follow a shortest center displacement, or interpolate the extremizing density. At the first zero of a retained test an edge projection reaches an endpoint, or a plane projection reaches an edge whose line foot is still in the open edge. If the line foot left that edge earlier, an endpoint test would already have vanished. In the center calculation the attained threshold is below the inradius, and all density changes here keep the centroid interior. This proves sharpness for the stated notion of degeneracy. A degenerate solid need not have different equilibrium counts.

### Integrating an absolute value

Here is the arithmetic used for tests that pass the initial screening for further evaluation. On a tetrahedron, suppose an affine function has four distinct corner values $x_i$. Four times its mean absolute value equals
$$
 2\sum_{x_i>0}\frac{x_i^4}{\prod_{j\ne i}(x_i-x_j)}
 -\sum_i x_i .
$$
For a proof let $f(t)=\max(t,0)^4/24$. Its third derivative is $\max(t,0)$. Integrating that derivative over the standard three-simplex at barycentric combinations of the $x_i$ gives the divided difference of order three of $f$. Indeed, holding the two middle weights fixed, integrate along the segment exchanging the first and last weights. The fundamental theorem of calculus gives the difference of the two lower-order integrals divided by the last minus the first value. Iteration gives the divided difference formula, whose explicit sum follows by the same recurrence. Multiply by six to average, then use $|x|=2\max(x,0)-x$.

The implementation avoids repeated arguments by using the integers
$$
 x_i=4\lfloor T\ell(v_i)/L\rfloor+i,\qquad i=0,1,2,3,
$$
starting with $v_0=0$ in each tetrahedron. They differ modulo four. Their errors as approximations to $4T\ell(v_i)/L$ are strictly below four. The same uniform bound holds after affine interpolation, and also after taking absolute values. Four times the mean therefore has error below sixteen in these units. The sum in the formula uses integer floors, so adding eight to its doubled value covers the rounding even when some denominators are negative. When all signs agree the absolute sum is used directly. Multiply the resulting nonnegative lower and upper bounds by $\lfloor TD\rfloor$ and $\lfloor TD\rfloor+1$ respectively and sum. After restoring the factor $L/(16T)$ divide by the opposite mass bounds $M+N$ and $M$.

The algorithm processes tests by increasing initial lower bound. It can stop as soon as the remaining tests cannot lower the recorded floor. The program checks that an upper bound on the minimum gives that same floor. The strict lower bound on $T|\ell(G)|$ proves the closed tolerance at the displayed integer.

## Simultaneous affine distortion and displacement

Fix $0\le t<1$ and $\kappa\ge1$. Choose **any** center $X=G+s$ with $\|s\|\le tr$ in the original coordinates. Then take the image of the solid and this center by **any** invertible affine map with linear part $L$ of Euclidean condition number at most $\kappa$. This includes arbitrary reflected and translated copies. With $t=0$ the center after the map is exactly the new volume centroid. With $t>0$ the model allows a shift of the mass center before the deformation.

For each retained test, define two nonnegative lengths $A,B$ as below. The entire family preserves nondegeneracy and the equilibrium classification if and only if
$$
 t < \min_{\rm retained}\frac{2\kappa A-(\kappa^2-1)B}{(\kappa^2+1)r}.
$$
If the inequality fails, at least one allowed choice gives a degeneracy. This is a joint bound, so it describes how the permitted displacement changes throughout the range of affine distortions.

* For an endpoint $v$ and a direction $d$ along the edge, take $A$ to be the absolute longitudinal component of $v-G$ and $B$ its perpendicular length, relative to $d$.
* For the ordered pair of planes $a,b$ with notation as in the equilibrium tests, take $A=|f|/(\|a\|\sqrt{\Delta})$ and $B=H/\|a\|$. Thus $A$ is the in-plane distance of the first foot to the line of intersection, and $B$ the perpendicular distance to that plane.

### A dot product under distortion

For any two nonzero vectors $u,v$ with nonzero dot product, its sign survives all such linear maps precisely when
$$
 2\kappa|u\cdot v|>(\kappa^2-1)\|u\times v\|.
$$
Indeed, scale $L^\top L$ by a positive constant so that its extreme eigenvalues have average one. Then the resulting matrix is $I+E$ with $\|E\|_2\le\delta=(\kappa^2-1)/(\kappa^2+1)$. The Cauchy–Schwarz bound on the change of the product is sharp. Choose a symmetric orthogonal matrix taking one unit direction to the other with the sign opposing the original product. A reflection in the plane normal to the difference of the two target unit directions works when they differ, and the identity works when they agree. Multiply that matrix by $\delta$ for $E$. The positive square root of $I+E$ has condition number at most $\kappa$. Thus strict preservation is equivalent to $|u\cdot v|>\delta\|u\|\|v\|$, giving the displayed form by squaring. At failure a zero product can be attained by scaling down $E$. The same statement holds for $L^{-\top}$ since it ranges over the same class.

### Minimizing over displacements

Follow the sign of each comparison at the starting solid. For an endpoint, apply the dot product estimate to $d,v-X$, using the initial sign in place of the absolute value. Divide by $\|d\|$. The resulting expression is the minimum over unit vectors perpendicular to $d$ of affine functions of $s$. This is because the perpendicular length is the maximum of the projections onto these vectors. Each linear coefficient has norm
$\sqrt{4\kappa^2+(\kappa^2-1)^2}=\kappa^2+1$
by orthogonality. Minimizing also over the displacement ball subtracts precisely $(\kappa^2+1)tr$ from $2\kappa A-(\kappa^2-1)B$.

For a plane comparison put $H_X=H-a\cdot s$ and $K_X=K-b\cdot s$, both positive since $t<1$. Apply the estimate to $a$ and $H_X b-K_X a$ with the inverse transpose. These are the transformed comparison vectors because the plane normals transform by the inverse transpose and the two slacks at the transformed center are unchanged. Before that transformation the product is
$$
 f+(\|a\|^2 b-(a\cdot b)a)\cdot s
$$
and the cross product length is $H_X\sqrt{\Delta}$. Divide the estimate by $\|a\|\sqrt{\Delta}$. The normalized linear coefficients of the signed product and cross product length are perpendicular unit vectors, giving exactly the same subtraction.

As before, all endpoint signs are retained. The classification therefore persists if all the strict inequalities hold. To see the converse, if a retained comparison can lose its initial sign, follow a path to such a choice, moving the center first and then varying the metric. One may interpolate from $I$ to a scaled $L^\top L$ and take positive square roots. The eigenvalue ratio stays within $\kappa^2$. A final orthogonal map, uniform scaling and translation do not affect the tests. At the first zero of a retained test an edge foot is an endpoint or a face foot belongs to an edge with its line foot still in the open edge. Either is a degeneracy, even if other tests vanish simultaneously. This also handles a change of sign caused by displacement alone.

### Table and rounding

For an entry $j$, the affine column sets $\kappa=1+j/10^6$ with $t=0$. The joint column sets that same $\kappa$ and $t=j/10^6$ **together**. The test is strict at the recorded integer and fails at the next integer in each column. The monotonicity needed for bisection follows from nesting of the allowed families.

The program again uses scale $T=10^{20}$ and the center rounded down in each coordinate. It computes the floors of the scaled lengths at that rounded center by integer square roots. Each length is 1-Lipschitz in the center, being an absolute projection, a perpendicular distance or an absolute affine function with unit gradient before taking its absolute value. This applies to the fixed stable plane distance $r$ as well. Hence adding and subtracting three covers the rounding and center errors, since $1+\sqrt3<3$. Clearing denominators, the inequality has the form $aA-bB-cr>0$ with nonnegative coefficients. For the lower check subtract $3(a+b+c)$ in scaled units, and for the upper check add it. These are the two calls with opposite errors at consecutive integers.

For related affine tests on fixed-center examples see [#372980](https://github.com/lefttosolve2/open-math-agents/pull/372980), including the references to [#332227](https://github.com/lefttosolve2/open-math-agents/pull/332227) and [#342383](https://github.com/lefttosolve2/open-math-agents/pull/342383). The joint displacement calculation and the optimized rational solids in the table are given here. There is no claim of optimal robustness over all shapes of a given size.

## What rotational symmetry costs

**Theorem.** Suppose a nonidentity proper rotation of order $q$ preserves the homogeneous mono-monostatic solid. The following lower bounds hold, with each row applying also to higher orders.

| Order $q$ | At least this many faces |
|---:|---:|
|2|43|
|3|133|
|4|357|
|5|736|
|6|1,303|
|7|2,101|
|8|3,161|
|9|4,537|
|10|6,261|
|11|8,361|
|12|10,897|
|16|26,001|
|24|88,249|

In particular a face minimizer cannot have any proper rotational symmetry other than the identity or a half-turn, because there is an example with 111 faces. And any example with fewer than a thousand faces must have $q\le 5$. As $q$ grows we have
$$
 \liminf \frac{F}{q^3}\ge \frac{64}{\pi^2}.
$$

### Two functions of height

Place the uniform solid's centroid at zero. The rotation fixes it, the unique stable face, its outward unit normal and the unique unstable vertex. Choose the positive $z$-axis in the normal direction. The stable face contains the point $z=r$ on the axis in its relative interior. The only possible position on the axis for the unstable vertex is the other end, $z=-R$. No other vertex is on the axis. No other facet normal can be axial, as the opposite support plane touches only the vertex of greatest norm. Thus
$$
 F=1+qn,\qquad V=1+qm,\qquad m\le 2n-1,
$$
using $V\le 2F-4$.

For a section at height $z$, let $f(z)$ be its centered inradius and $g(z)$ its greatest distance from the axis. Scale the solid so that $f(0)=1$. Consider the two solids of revolution of section radii $f$ and $g$ on $[-R,r]$. The former is the intersection of all axial rotations of the solid, the latter their **union**. Work in meridian coordinates $(z,x)$ with $x\ge0$ the transverse distance. The polar angle $\theta$ runs from $0$ at the positive axis to $\pi$ at the negative axis. In each meridian let $\rho(\theta)$ be the radius of the boundary point. The radius is continuous, since it is the minimum or maximum of the original continuous radial function over azimuth.

I claim that both radii are increasing and each meridian can be partitioned into pieces of angular length less than $\pi/2$ with
$$
 (\log\rho)'(\theta)\ge \tan(\theta-a)
 \tag{3}
$$
almost everywhere on a piece starting at $a$. The number of pieces is at most $n+1$ for $f$ and $m+1$ for $g$.

For $f$, write the plane inequalities with offset one. Replace each normal by $(Z,X)$ where $Z$ is its axial component and $X$ the length of its transverse part. The inequalities $Zz+Xx\le1$ describe precisely the first meridian. The strict blocking inequality for any nonroot normal survives this operation, since norms are unchanged and pairwise dot products can only increase. In particular no nonroot normal can be active in its own direction. The reciprocal of the radial function is the positive maximum of the linear forms on $(\cos\theta,\sin\theta)$. Its derivative can jump only upwards at a switch. On any active interval an interior maximum could only be in that normal's direction. A maximum at a switch would likewise require vanishing derivative there. The function decreases at the beginning and decreases near $\pi$, since at the latter end all active normals have $X>0$. Hence it decreases throughout. There are at most $n+1$ distinct inequalities. Each straight piece has $\rho(\theta)$ proportional to $\sec(\theta-\alpha)$ for an outward normal angle $\alpha\le a$, so (3) follows.

For $g$, first follow the stable plane from the axis to transverse distance $g(r)$. Then follow the graph $x=g(z)$ towards $-R$. The angle increases strictly along this graph. Indeed the contraction of the solid about the origin by any factor in $(0,1)$ is strictly interior, so two distinct points of the graph cannot have the same polar angle. For continuity of the graph one can use compactness and chords to points above or below the given height. At any height above the tip a point attaining $g(z)$ must be a vertex or on an edge. From an interior point of an edge one can move to an endpoint with strictly increasing distance to the origin by strict convexity of squared distance. At a vertex other than the unstable tip, some incident edge gives strictly positive derivative by nondegeneracy and the tangent-cone description. This ascent ends at the tip, with no vertex repeated, and passes through every lower height. Thus the radius at each lower height is strictly greater.

Between two consecutive distinct vertex heights, $g$ is convex. It is the maximum of the norms of the transverse components of intersections with crossing edges, each component vector affine in $z$. There are at most $m$ such height intervals. Use each entire interval as **one piece** even when the maximizing edge changes. At smooth points the normal angle $\alpha$ of $(-g'(z),1)$ is nonincreasing as $\theta$ increases, since $z$ then decreases. The tangent at an active edge satisfies $g-zg'>0$. Indeed the transverse unit vector at a maximizing point defines a linear functional whose maximum on the section equals $g$ at this height. Its maximum as a function of height is concave, and the crossing edge gives a supporting slope $g'$ there by linear interpolation on that edge. The supporting line majorizes the positive maximum at height zero. Equivalently, on the meridian, $|\theta-\alpha|<\pi/2$. We have $(\log\rho)'=\tan(\theta-\alpha)$, so monotonicity of $\rho$ gives $\alpha\le\theta$. Taking the left limit at the start of the piece and using monotonicity of $\alpha$ gives $\alpha\le a$ throughout. This proves (3). All these curves are piecewise smooth with finitely many pieces and switches. The length of any piece satisfying (3) is less than $\pi/2$ since $\log\rho$ is bounded and the integral of the right side diverges there.

### Integrated loss and gain

Cut at the equator and let $k,l$ be the numbers of pieces on the positive and negative halves. Both are at least two. Inequality (3) persists on further splitting, since the starting angle can be moved forward. Thus in testing $n\le n_0$ we may pad with splits until $k+l=n_0+2$ on the inner meridian and $k+l=2n_0+1$ on the outer meridian.

For either profile $p=f,g$, write $X=p(0)^2$. Put $B_X(s)=(X-s)_+$ and
$$
 L_+(s)=B_X(s)-p(\sqrt s)^2,\qquad
 L_-(s)=p(-\sqrt s)^2-B_X(s),\qquad s\ge0,
$$
extending the profile by zero outside its range. Both are nonnegative by monotonicity of the radial function. We show
$$
 \int_0^\infty L_+\,ds\ge\frac{X^2}{k+2},\qquad
 \int_0^\infty L_-\,ds\ge 2 C_l X^2.
 \tag{4}
$$
Set $u(\theta)=(\rho(\theta)/\sqrt X)^4$ and define
$$
 U=\int_0^{\pi/2}u(\theta)\sin(2\theta)\,d\theta,\qquad
 N=-\int_{\pi/2}^\pi u(\theta)\sin(2\theta)\,d\theta.
$$
Spherical integration gives positive and absolute negative axial moments $\pi X^2/4$ times $U$ and $N$, respectively. Slice integration gives the same moments as $\pi/2$ times the integrals of $p(\pm\sqrt s)^2$ over $s$. We have $u'(\theta)\ge 4(\theta-a)u(\theta)$ by (3).

On the first half $P(\theta)=\sin\theta\sqrt{u(\theta)}$ increases. Hence on each interval $[a,b]$,
$$
 2\int_a^b (\theta-a)P(\theta)^2\,d\theta
 \ \ge\ \left(\int_a^b P(\theta)\,d\theta\right)^2
$$
by integrating $P(\theta)^2\ge P(t)P(\theta)$ for $a\le t\le\theta\le b$. By parts and Cauchy–Schwarz,
$$
 1-U=\int_0^{\pi/2} \sin^2\theta\, u'(\theta)\,d\theta
 \ \ge\ \frac{2}{k}\left(\int_0^{\pi/2} P\right)^2\ \ge\ \frac{2U}{k}.
$$
Indeed, in $x=\cos\theta$ the last square is $(\int_0^1 v)^2$, where $v(x)=\sqrt{u(\arccos x)}$ is decreasing. Integrating $v(x)v(y)\ge v(x)^2$ for $0\le y\le x\le1$ gives the bound $\int_0^1 2x v(x)^2\,dx=U$.

On the second half use $u\ge1$ in $N-1=\int_{\pi/2}^\pi\sin^2\theta\,u'(\theta)\,d\theta$. For a piece $[a,b]$ set $D=1+\cos a$, $v=(\cos a-\cos\theta)/D$. Then
$$
 (\theta-a)\sin\theta\ge D\int_0^v\sqrt{\frac{1-v}{1-w}}\,dw
 =2D(\sqrt{1-v}-(1-v)).
$$
In fact the integrand before estimation is $\sin\theta/\sin t$ with $w=(\cos a-\cos t)/D$. The other factor under the square root is $(1-\cos\theta)/(1-\cos t)\ge1$. Thus if $y^2=(1+\cos b)/D$, the contribution to $(N-1)/4$ is at least
$$
 \int_a^b(\theta-a)\sin^2\theta\,d\theta\ \ge\ D^2(1/3-4y^3/3+y^4).
$$
The rest starts with scale $Dy^2$. Minimize $1/3-4y^3/3+(1+C_{l-1})y^4$ over $[0,1]$. The minimum occurs at $y=1/(1+C_{l-1})$, giving by induction
$$
 N\ge1+4C_l,\qquad C_1=1/3,\quad C_l=\tfrac13(1-(1+C_{l-1})^{-3}).
$$
Since $\int B_X=X^2/2$, the inequalities for $1-U$ and $N-1$ prove (4).

### Pointwise loss and gain

We will also use
$$
 L_+(s)\ge \min(s/k,B_X(s)),\qquad
 L_-(s)\ge s/l\quad (0\le s\le X).
 \tag{5}
$$
In fact, for any arc of angular length $\delta$ covered by $j$ pieces, the ratio of the final and initial radii is at least $\sec^j(\delta/j)$. This follows by integrating (3) and applying Jensen's inequality to $\log\sec$ with zero lengths allowed. Take $\delta$ to be angular distance to the equator. At positive height $\sqrt{s}$ in range, with $\rho^2=s+p(\sqrt s)^2$,
$$
 X/\rho^2\ge\sec^{2k}(\delta/k)\ge1+\delta^2/k\ge1+s/(k\rho^2).
$$
Beyond the positive end the first inequality in (5) holds directly. On the negative side the tip has $R^2\ge X$ and, for $s\le X$, we have $X/\rho^2\le\cos^{2l}(\delta/l)$. Write $d=\delta/l$. By the sine addition formula and Cauchy–Schwarz,
$$
 \sin^2\delta\le\sin^2 d\left(\sum_{i=0}^{l-1}\cos^i d\right)^2
 \le l(1-\cos^{2l}d).
$$
Since $s=\rho^2\sin^2\delta$, this proves the second part of (5).

### Bounding the actual section areas

Let $h=\pi/q$, $q\ge3$. At each height the section contains a disk of radius $f$ and a regular $q$-gon of circumradius $g$, so $f\ge g\cos h$. For its area $A$, choose $0<t<1$ and $0<v<1$ with $vh\le\pi/4$. We claim
$$
 b_f f^2+b_g g^2\le A/\pi\le a_f f^2+a_g g^2,\qquad
 a_f=\frac{\tan(th)}h,\quad a_g=1-t,
$$
$$
 b_f=1-v+\frac{\tan(vh)}{2h},\qquad
 b_g=\frac{\sin(2vh)}{4h},
 \tag{6}
$$
with a correction for $q=3$ below. For the upper bound use the orbit of a tangent line of the inscribed disk coming from a closest side. On angular sectors of half-angle $th$ about the $q$ outward normals the squared radial function is at most $f^2\sec^2\phi$ at offset $\phi$ from that normal. Elsewhere use $g^2$.

For the lower bound take the convex hull of the disk and the regular polygon. Write $y=f^2/g^2=\cos^2\beta$, $0\le\beta\le h$ when $g>0$. Each polygon vertex replaces one disk sector of half-angle $\beta$ by two triangles meeting at that vertex. Hence
$$
 A/(\pi g^2)\ge D_h(y)= y(1-\beta/h)+\sqrt{y(1-y)}/h .
$$
The derivative is $1-\beta/h+\tan(\beta)/(2h)$. Thus $D_h$ is convex for $\beta\le\pi/4$ and concave on the rest. The tangent at $\beta=vh$ is $b_f y+b_g$. For $q=3$ lower the intercept if necessary to
$$
 \min\left(b_g,\,\frac{\sin(2h)}{2h}-b_f/4\right).
$$
This takes care of $y=1/4$, hence of the whole concave part by the chord inequality. The same argument applies if $b_f$ is rounded down before the correction. Formula (6) also works for **higher** orders with the coefficients at the listed $q$, since for fixed $y$ in the new range the value $D_h(y)$ increases as $h$ decreases by $\tan\beta\ge\beta$, while $\tan(th)/h$ decreases.

### Weighted moment comparison

For each order in the table from three up, `rows` gives the order, a value $n_0$ to exclude, and values of $t,v$ in thousandths at the knots
$$
 s=0,\ .26,\ .43,\ .58,\ .70,\ .80,\ .87.
$$
Form the four coefficients (6) at the knots. Interpolate the **coefficients** linearly, extending their last values constantly. Inequality (6) still holds by convex combination.

Apply the lower bound on the negative half and the upper bound on the positive half. For each profile use its coefficients $a(s),b(s)$. The sum over the two profiles of
$$
 J=\int_0^\infty [b(s)p(-\sqrt{s})^2-a(s)p(\sqrt{s})^2] \,ds
$$
must be nonpositive, since the true axial moments balance. We bound $J$ from below by estimating the two nonnegative corrections to the baseline $\int_0^X(b-a)(X-s)\,ds$. For a weight $c$ put
$$
 A_c(x,u)=\frac1{1-x^2}\int_{x^2}^1 c(uy)\,dy .
$$
At $x=1$ use the limiting value. In either half let $x=|\cos\theta|$ and $Y(x)=\rho(\theta)^2/X$, so $Y(0)=1$. Changing variables in the region between the reference circle and the meridian, as detailed in the large-order proof below, gives
$$
 I=\int_0^\infty c(s)L_\pm(s)\,ds
   =X^2\int_0^1 (1-x^2)Y(x) A_c(x,XY(x)) |Y'(x)|\,dx .
$$
Use $c=a$ for $+$ and $c=b$ for $-$. In each estimate below, for a specified positive function $A(x)$ define
$$
 B=\sqrt A,\qquad W(x)=\int_0^x B(t)\,dt,\qquad L=W(1),\qquad
 K(x)=(1-x^2)A(x).
$$

**Positive side.** Test an interval $X\in[X_0,X_1]$, using both endpoints equal to one for $f$. Take $A(x)=A_a(x,X_1)$. Choose $p_0\ge2$ with $s a'(s)\le(p_0-2)a(s)$ on each linear segment. Use $p_0=2$ for the decreasing outer coefficient. Since $0<Y\le1$,
$$
 A_a(x,XY)\ge Y^{p_0-2}A_a(x,X)\ge Y^{p_0-2}A(x).
$$
The last step uses either $X=X_1$ or monotonicity of the outer coefficient.

We first have $I\ge (X^2/p_0)\int K\,|d(Y^{p_0})|$. Applying (3) also gives
$$
 I\ge 2X^2\sum_{[a_0,b_0]}\int_{a_0}^{b_0}(\theta-a_0)P(\theta)^2\,d\theta,
 \qquad P=Y^{p_0/2}\sqrt{K}.
$$
Here and below the sum is over the meridian pieces on the given half. $P$ is nondecreasing in angle, since $Y$ increases and $K=\int_{x^2}^1 a(X_1 t)\,dt$ increases. The same integral inequality and Cauchy–Schwarz as in (4) yield
$$
 I\ge\frac{X^2}{k}\left(\int_0^1 B Y^{p_0/2}\,dx\right)^2
    \ge\frac{X^2}{k}\int_0^1 Y^{p_0}\,d(W^2).
$$
The last inequality uses $Y(t)\ge Y(x)$ for $0\le t\le x$. For an upper bound $M$ on $(L^2-W^2)/K$ we have
$$
 \int_0^1(1-Y^{p_0})\,d(W^2)=\int_0^1(L^2-W^2)|d(Y^{p_0})|
 \le M p_0 I/X^2 .
$$
Consequently
$$
 \int_0^\infty a L_+\,ds\ \ge\ X^2 L^2/(k+p_0 M).
$$

**Negative side.** Now take $A(x)=A_b(x,1)$. For the inner profile $X=1$ and the code checks $2b(s)+s b'(s)\ge0$, so $u^2b(ut)$ is nondecreasing in $u$. For the outer profile $b$ itself is nondecreasing and $X\ge1$. Thus $Y^2 A_b(x,XY)\ge A(x)$ for $Y\ge1$ in both cases. Applying (3),
$$
 I\ge2X^2\sum_{[a_0,b_0]}\int_{a_0}^{b_0}(\theta-a_0)K(x)\,d\theta .
$$
The function $K/(L-W)$ is nondecreasing. In fact $K'=-2x b(x^2)$ and the code verifies
$$
 (1+x) B(x)^3 \ge 2x b(x^2)\frac{L-W(x)}{1-x}.
$$
This is exactly the derivative test after division by $1-x$.

In the last angular integral change variable to $y=W(x)$, so $dy=\sqrt{K(x)}\,d\theta$. On a piece with new endpoints $y_0,y_1$ the integral is at least
$$
 \int_{y_0}^{y_1}\int_{y_0}^y
      \sqrt{\frac{L-y}{L-w}}\,dw\,dy ,
$$
since $\theta-a_0$ integrates $1/\sqrt K$ and the required ratio follows by monotonicity. Rescale $[0,L]$ to $[0,1]$. The same recursion for $C_l$ as in (4) gives
$$
 \int_0^\infty b L_-\,ds\ \ge\ 2X^2 C_l L^2.
$$

### Replaying the rational comparisons

* Trigonometric estimates use Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ and alternating series. The cosine and sinc series use ten terms for a lower bound and eleven for an upper bound. Their omitted alternating tails decrease on the arguments used here. Both tangent ratios increase with $h$, so $a_f$ uses the upper argument and $b_f$ the lower. The sinc terms for $b_g$ use the upper argument. The coefficients of the positive moment are rounded up and those of the negative moment down at scale $T=10^{16}$. The recurrence for $C_l$ increases in its previous value and is rounded down at the same scale.
* The power condition uses both endpoints of each interval, since $s a'-(p_0-2)a$ is affine there. The decay test for the nonincreasing $b_f$ only needs the right endpoint. All the weights are positive. Each is checked to be monotone in the direction used.
* `wmean` partitions $[0,1]$ in $x$ into 2,048 equal intervals. At each endpoint `segment` evaluates $A$ by exact trapezoidal integration between the knots with one possible fractional starting segment. $A$ and $B$ have the monotonicity of the weight. Integer square root gives lower and upper values of $B$ on a cell at scale $10^8$. Summation gives a lower bound for $L$.
* For the tail average $(L-W(x))/(1-x)$, use an upper Riemann sum from the right endpoint of the cell if $B$ increases, and from the left if it decreases. This works since the tail average has the same monotonicity as $B$. The last cell is constant. On the negative side compare the smaller possible left side in the derivative test with the larger right side using these bounds. Where $x^2$ is past the last knot the test follows from $1+x\ge2x$. On the positive side, $M$ bounds the tail average times $(L+W(x))/((1+x)A(x))$. Use an upper sum through the right endpoint for $W$ and lower bounds on the denominator.
* The tested intervals for the outer $X$ cover $[1,\sec^2 h]$. For a fixed interval, take the minimum over $k,l\ge2$ with sum $n_0+2$ on the inner profile and $2n_0+1$ on the outer one. This gives a lower bound on the sum of the two corrections divided by $X^2$. The baseline integral is a quadratic in $X$ since $X$ exceeds all the knots. After adding the corrections the code tests both endpoints and the stationary point when it is a minimum within the interval. A strictly positive sum of the two profile minima rules out $n\le n_0$, hence gives $F\ge1+q(n_0+1)$.

### Large orders

Here is a sharper asymptotic estimate. Keep the notation in (6), and take new step functions for $t,v$. The cuts in $s=z^2$ are
$$
 .20,\ .37,\ .53,\ .69,\ .78,\ .87,
$$
and the successive values, in thousandths, are
$$
 t=(453,514,589,702,847,991,998),\qquad
 v=(439,485,546,638,761,918,999).
$$
Use the last values out to infinity. We work along any sequence of solids with orders $q\to\infty$. Use the exact coefficients in (6), and let $a_f^0=t,\ a_g^0=1-t,\ b_f^0=1-v/2,\ b_g^0=v/2$ denote their limits. All four are positive and bounded below independently of $q$.

As before $X=1$ for $f$ and $1\le X\le \sec^2 h=1+O(h^2)$ for $g$. Consider the two baseline terms $\int (b-a)B_X\,ds$. For $X=1$ on both profiles they sum to $-D h^2+O(h^4)$ by the expansions in (6), with
$$
 D=\int_0^1(1-s)(t^3/3+v^3/6)\,ds
   =\frac{2085337059861}{40000000000000}.
$$
The correction for using the actual outer $X$ is
$$
 (X-1)\int_0^1(t+v/2-1)\,ds+O(h^4)=(X-1)\frac{7}{200000}+O(h^4).
$$
The total comparison $\sum J\le0$ thus forces the four nonnegative weighted losses $\int c(s)L_\pm(s)\,ds$ to be $O(h^2)$, where $c=a$ for $+$ and $c=b$ for $-$.

For a limiting weight $c^0$ define
$$
 A(x)=\frac1{1-x^2}\int_{x^2}^1 c^0(s)\,ds,\qquad
 I(c^0)=\int_0^1 \sqrt{A(x)}\,dx .
$$
Use the continuous extension at one. With $j=k$ or $l$ according to the half, we claim
$$
 \liminf j\int_0^\infty c(s)L_\pm(s)\,ds\ \ge\ I(c^0)^2 .
 \tag{7}
$$

To see this put $x=|\cos\theta|$ on that half, and $T(x)=\rho(\theta)^2$, so $T(0)=X$. By (3), $T$ decreases on the positive half and increases on the negative half. The meridian radius is piecewise smooth and absolutely continuous, also in $x$ by the integrability of the derivative of arccosine. Integrate in the plane of squared axial and transverse distances. The region between the reference quarter circle of radius $\sqrt X$ and the actual meridian becomes the region of area $\int L_\pm(s)\,ds$ in this plane. The change $(s,y)=(u x^2,u(1-x^2))$ has Jacobian $2xu$. The range of $u$ lies between $X$ and $T(x)$. This gives
$$
 \int c L_\pm\,ds
 =\int_0^1 \int_{\min(X,T(x))}^{\max(X,T(x))}
          2xu c(ux^2)\,du\,dx
 =\int_0^1 |T'(x)|\int_{T(x)x^2}^{T(x)} c(s)\,ds\,dx .
$$
The last equality follows by substituting $u=T(w)$ in the inner integral, interchanging $w,x$, then renaming $w$.

On every fixed $0\le x\le1-\eta$ with $0<\eta<1$, $T(x)\to1$ uniformly. Otherwise monotonicity away from $X$ and the first double integral on the remaining tail of length at least $\eta$ would contradict the vanishing loss. The mesh of the actual pieces clipped to this compact interval tends to zero by (3), since any interval of angular length $\delta$ in a single piece multiplies $\rho$ by at least $\sec\delta$. There the inner $s$ integral is uniformly $(1+o(1))(1-x^2)A(x)$ by boundedness, uniform convergence of the coefficients and positivity. On each clipped piece, write $x_0$ for the starting end in increasing angular order. By (3) and uniform continuity of the angular derivative on this compact interval,
$$
 |T'(x)|\ge \frac{2T(x)|\theta-\theta_0|}{\sqrt{1-x^2}}
       \ge (2-o(1))\frac{|x-x_0|}{1-x^2}.
$$
Thus the contribution of any such piece $B$ of length $|B|$ in $x$ is at least $(1-o(1))|B|^2\min_B A$, uniformly. Sum and apply Cauchy–Schwarz with at most $j$ pieces. The lower Riemann sums for $\sqrt A$ converge to its integral over the compact interval. Sending $\eta$ to zero proves (7).

Use $(a^2/k+b^2/l)(k+l)\ge(a+b)^2$ on the two halves. From $k+l\le n+2$ on the inner meridian and $k+l\le2n+1$ on the outer one, the four losses have sum at least $(J_0-o(1))/n$, where
$$
 J_0=(I(t)+I(1-v/2))^2+\tfrac12(I(1-t)+I(v/2))^2
       >3.3446>64D.
$$
Here $n\to\infty$ by (7). The function `rotation_limit` checks the two baseline integrals exactly, and the last bound by 500 equal subintervals of $x$. The average defining $A$ has the same monotonicity as $c^0$, so the smaller endpoint gives a lower sum. Square roots are rounded down at scale $10^6$ using integer square root.

Balancing with the baseline requires $\liminf n h^2\ge J_0/D>64$. This proves the claimed $\liminf F/q^3\ge64/\pi^2$.

### The half-turn case

When $q=2$, the two outermost opposite points give no positive universal lower bound on $f/g$. We replace the preceding comparison with an integration of lower bounds for the actual sections at negative heights. We can take $m\le 2n-2$ now, since $1+2m\le4n-2$. Test $n\le20$. Two extra savings are available.

* At least four faces meet the tip, since they come in pairs. All their plane vectors have the same axial component. Thus in the inner meridian just one orbit with greatest transverse component suffices among these at least two orbits. This reduces the count before cutting at the equator to at most $n$.
* The stable polygon has at least four vertices since they also come in pairs. At least two nonaxial vertex orbits thus have the same height. There are at most $m$ distinct heights including the tip, so the outer meridian needs at most $m$ pieces, including the first one on the stable plane.

After cutting and padding, denote the two positive and negative piece counts by $(k,l)$ for $f$ and $(h,m')$ for $g$, with $k+l=21$ and $h+m'=39$. Here $h$ is a count. Write $a=g(0)$ and still use $f(0)=1$.

The centroid condition implies $R\le3r$. In fact $A(z)/(z+R)^2$ is nonincreasing by taking homotheties from the tip. Thus the mean height for area density $A(z)$ is at most that for density $(z+R)^2$, which is $(3r-R)/4$. The comparison follows also by multiplying the two densities' ratio minus its mean by height minus the mean height under the latter density and integrating with that density. We have $1\le a\le R\le3$.

Use $\alpha=i\pi/128$ for $0\le i\le64$. The sector upper bound with $th=\alpha$ in the original angle notation gives
$$
 A/2\le (\tan\alpha) f^2+(\pi/2-\alpha)g^2 \qquad(i<64).
$$
The convex hull of the disk and the opposite points also gives
$$
 A/2\ge f^2\arcsin(f/g)+f\sqrt{g^2-f^2}
 \ge \alpha f^2+\cos(\alpha) f g.
$$
Indeed the middle expression is the maximum of the right side over the whole angular interval. At $g=0$ use zero. Both coefficients on the lower side are nonnegative.

The code bisects $1\le a\le3$ into closed intervals $[b,c]$. Write $e_j=\cos^j(\pi/(2j))$. The growth bound leading to (5) gives
$$
 r\le r_0=\min(e_k,ce_h),\qquad R\ge R_0=\max(1/e_l,b/e_{m'}).
$$
Discard an interval if the lower tip bound exceeds three times the upper bound on $r$. For the positive moment use (4) and (5) to obtain
$$
 4\int_0^r z f(z)^2\,dz\le k/(k+2),\qquad
 4\int_0^r z g(z)^2\,dz\le 2c^2r_0^2-(1+1/h)r_0^4.
$$
The second estimate uses $g(z)^2\le c^2-(1+1/h)z^2$ in range, extended to $r_0$ where the right side is checked nonnegative. Minimize the resulting upper bound for $4\int_0^r z A(z)/2\,dz$ over the grid of $\alpha$.

#### Integrating one meridian piece at a time

For sharper tests retain where the pieces of the meridian can begin and end. Use an angle $t$ measured from the positive axis on the positive half, or from the equator towards the tip on the negative half. The squared profile integrated with weight $4|z|$ contributes $\rho(t)^4\sin(2t)\,dt$ in angular coordinates, as in the spherical integration above. For a piece $[u,v]$ write $d=v-u$ and set
$$
 C=\cos^4 d,\qquad
 Q=\cos^4d\int_u^v \sec^4(t-u)\sin(2t)\,dt
   =\frac{\sin(2d)+\sin(4d)}6\sin(2u)+\frac{1-\cos(4d)}8\cos(2u).
$$
The equality follows by substituting $\tan(t-u)$. At $d=\pi/2$ use the continuous extension in the last expression.

Use the recurrence
$$
 Y(v)=C\,Y(u)+\sigma Q,\qquad \sigma=+1\ \text{or}\ -1.
$$
Maximize over all ordered partitions with a given number of pieces and fixed endpoints, allowing repeated nodes. The angular grid calculation below bounds this maximum from above.

With the plus sign and nonnegative initial value, the result bounds the integral on this arc, plus the initial value times the fourth power of the starting radius, all divided by the fourth power of the ending radius. Indeed by (3),
$$
 \rho(t)\le\rho(v)\cos(d)\sec(t-u),\qquad u\le t\le v.
$$
This gives both terms in the recurrence by induction. Put $y=r^2$ and let $U_f,U_g$ denote the two positive moments $4\int_0^r z p(z)^2\,dz$. For the inner profile start at angle zero with value $1/4$. For the outer profile start at $\pi/4$ with value zero. End both at $\pi/2$. Calling the respective upper bounds $I_k,O_h$, we get
$$
 U_f\le I_k-y^2/4,\qquad U_g\le c^4 O_h+y^2.
$$
In the second estimate, the initial arc up to $\pi/4$ uses $\rho(t)\le r\sec t$, so its integral is at most $y^2$. The remaining arc has at most $h$ pieces. Cutting part of a piece off the left preserves (3).

For the minus sign, consider the negative half of the inner meridian up to $D=\pi/3$. Let $w=\rho(D)$ in this angle convention and $\lambda=3/20$. Starting with a trial value $K_l$ at the equator, the checker verifies that the maximum at $D$ after $l$ pieces is at most $\lambda$. This proves
$$
 \int_0^D \rho(t)^4\sin(2t)\,dt+\lambda w^4\ge K_l .
$$
Indeed, on a fixed partition the left side is minimized under (3) by the profile that starts at one and multiplies its starting radius on each piece by $\sec(t-u)$. This profile is a pointwise lower bound by forward integration. For it, the recurrence with the minus sign gives exactly the initial trial value minus the integral so far, divided by the fourth power of the current radius. The values in **trial** are tested only for $5\le l\le14$. For other counts the program uses just the chord integration below.

Convexity from the point $(z,x)=(w\sin D,w\cos D)$ to the tip gives the following lower bound on the remaining angular integral.
$$
 J(w,R)=x^2 z^2+x^2(R-z)(R+3z)/3=x^2 R(R+2z)/3.
$$
The first term integrates up to height magnitude $z$ in the part between the ray and the negative axis. More explicitly, on heights $0\le s\le z$ use transverse radii $0\le t\le sx/z$. From $z$ to $R$ use radii up to $x(R-s)/(R-z)$. Both terms use weight four times height magnitude.

We have $w\ge\sec^l(D/l)$ and $R\ge\max(R_0,w)$. Let $w_0$ be a rounded-down lower bound for $w$, reduced to at most $R_0$. Minimize $J(w,R)-\lambda w^4$ using $R=R_0$ for $w\in[w_0,R_0]$. This function is concave in $w^4$, so the minimum occurs at an endpoint. For $w\ge R_0$ use $R=w$, giving a positive constant times $w^4$. Thus **tail** adds the smaller endpoint payment to $K_l$ to bound the entire moment $N_f=4\int_0^R z f(-z)^2\,dz$ from below. In the payment use $\cos^2 D=1/4$ and $\sin D\ge86602540/10^8$, verified by squaring.

#### Controlling the angular grid

Take $M=960$ and grid spacing $\Delta=\pi/(2M)$. All the starting and ending angles are on the grid. At each step **grid_bound** maximizes over grid predecessors no larger than the current node. It starts with just the specified predecessor on the first step. We show the continuous maximum is at most the exact grid maximum plus $12j\Delta^2$ after $j$ steps.

The exact grid values have absolute value at most $3/2$. In the positive case the initial value is at most $1/4$ and each $Q$ is at most the integral of $\sin(2t)$ over its piece. In the negative case the values lie between $-1$ and the initial value, which is at most $3/2$. Adjacent grid values differ by at most $4.5\Delta$. In fact, for a fixed predecessor the derivative in $v$ is at most $2(3/2)+3/2$ in absolute value, by $|C'|\le2$ and $|Q_v|\le3/2$. A new predecessor at the right node itself gives a zero-length last piece. Its value satisfies the same estimate by induction on the preceding row, whose value at the left node is available there via a zero-length piece.

Linearly interpolate the preceding exact grid row as $P(u)$. On any grid rectangle, the function $C P(u)+\sigma Q$ has its absolute second derivatives in the order $uu,uv,vv$ bounded respectively by
$$
 6+18+41/3,\quad 6+9+25/3,\quad 6+16/3.
$$
Indeed $|C''|\le4$, and the two coefficients of $\sin(2u),\cos(2u)$ in $Q$ have absolute bounds $1/3,1/4$, first derivative bounds $1,1/2$ and second derivative bounds $10/3,2$ as functions of $d$. For the first row keep the starting point fixed and use just the $vv$ bound.

Round $u,v$ to their adjacent grid points, rounding up whenever their fractional grid positions exceed the same uniform random number in $[0,1]$. This preserves order, leaves each mean unchanged and has each variance at most $\Delta^2/4$. Taylor's theorem on the rectangle and Cauchy–Schwarz bound the absolute change in expectation by the sum of the first and third bounds plus twice the middle one, times $\Delta^2/8$. This is less than $12\Delta^2$. Every rounded value is bounded by the grid maximum at its rounded right endpoint. Its expectation is therefore bounded by the interpolated next row. By induction the previous error increases by at most $12\Delta^2$, since $0\le C\le1$. This proves the continuous bound.

In integer arithmetic let $T=10^8$. Reflection and shifting of the sine table give sine and cosine within $2/T$ at multiples of $\pi/M$, as checked by the alternating sums on $[0,\pi/2]$. Entries have magnitude at most $T$ in these units. The arrays **c24** and **q24** represent $C$ and $Q$ in units of $1/(24T)$ and $1/(24T^2)$ respectively. Use $8C=3+4\cos(2d)+\cos(4d)$. The errors in $C,Q$ are at most $(5/4)/T$ and $(8/6+6/8)/T$. The latter follows by bounding each product error one factor at a time. The stored previous value has magnitude at most two, checked after each step. Adding ten units after the floor division thus covers coefficient errors and truncation. As $C\ge0$, using a previous upper bound preserves the inequality. The signed 64-bit numerator has magnitude at most $(48+8+6)T^2<2^{63}$. Row maxima and the additional interpolation errors then give the claimed upper bounds.

#### Combining the positive moments

Besides the constant angular choices, split $0\le s=z^2\le y$ into twelve equal intervals and choose on each an angle from the same grid. Use upper coefficients $p_i,q_i$ for $\tan\alpha_i,\pi/2-\alpha_i$ with $p_i$ nondecreasing. Write $t_i=(i+1/2)/12$ with indices from zero. Denote the average over the intervals by a bar. Choose $q_0'$ equal to zero or the minimum $q_i$ and put $w_i=q_i-q_0'$.

The function $s+f(\sqrt{s})^2$ is nonincreasing by radial monotonicity on the positive half. Thus its integral against the increasing step function of coefficients $p_i$ is at most its integral times $\bar p$. This follows by integrating the product of opposite-signed differences over two independent points. Subtract the integral of $s$ with these coefficients. For $g$ use its integral bound on the constant part of the weight and (5) for the rest. We obtain the upper bound
$$
 4\int_0^r z\,A(z)/2\,dz \le
 \bar p (I_k+3y^2/4)-2\overline{pt}\,y^2
 +q_0'(c^4O_h+y^2)
 +2c^2\bar w\,y-2(1+1/h)\overline{wt}\,y^2 .
$$
The code maximizes the quadratic over $0\le y\le r_0^2$ by checking the right endpoint or the stationary point of a concave quadratic inside the interval. The linear coefficient is nonnegative. It uses upward integer rounding and clears the denominator $4h\cdot12^2$.

#### Integrating the negative profiles

At negative heights a lower profile for $p(-z)$ is the curve with coordinates
$$
 (z,x)=d\sec^j(\gamma/j)(\sin\gamma,\cos\gamma),\quad 0\le\gamma\le\pi/2,
$$
where $(p,d,j)=(f,1,l)$ or $(g,b,m')$. Indeed the actual radial length at angle $\pi/2+\gamma$ is at least this long by (3) and Jensen. Contract the radial point towards zero. The curve has increasing $z$ and slope $dx/dz=-\tan(\gamma-\gamma/j)$, so it is decreasing and concave. Hence we can round both coordinates of samples at $\gamma=i\pi/72$ downwards and take chords as lower bounds. We can also use a chord from any such sample to $(R_0,0)$. For $f$ this follows by convexity using a disk and the point on the axis. For $g$ use any transverse point at that height realizing the sample radius and the same axis point. **No concavity of the actual $g$ is required.** Select the upper polygonal chain of these points with the tip included. Every chord it uses is justified by one of the two arguments.

Merge the two lists of breakpoints, rounding chord values down again and interpolating linearly. On any interval $[z,w]$ where the two lower profiles have endpoint values $(a,b)$ and $(c,d)$ in local notation, set
$$
 L=(3z+w)a+(z+w)b,\qquad H=(z+w)a+(z+3w)b.
$$
Integrating the two linear functions' product with weight four times height gives $(w-z)(Lc+Hd)/3$. Using $a,b$ in place of $c,d$ gives the square integral. Combine them using any grid angles in the lower bound. The binary search just suggests two choices near the maximizing angle. The resulting lower bound for $4\int_0^R z A(-z)/2\,dz$ must strictly exceed the positive upper bound to exclude the interval by this test.

The integration can be strengthened by **tail**. For squared radii $X,Y\ge0$ put
$$
 H(X,Y)=\max_{0\le\alpha\le\pi/2}\bigl(\alpha X+\cos(\alpha)\sqrt{XY}\bigr).
$$
This is increasing in $Y$ in the weak sense. It equals $\pi X/2$ for $X\ge Y$. For $0<X<Y$ its derivative in $X$ is $\alpha+\frac12\cot\alpha$ with $\sin\alpha=\sqrt{X/Y}$. The minimum is $\pi/4+1/2>1.28$. By continuity, increasing $X$ anywhere increases $H$ by at least 1.28 times the increment. First increase the inner squared radius from the lower profile to the actual value, and then increase the outer one. Extend the lower profiles by zero beyond the rounded tip. This permits adding 1.28 times the positive part of the difference between the bound on $N_f$ and the integrated squared inner lower profile. The variable **sq** is three times the latter integral at scale $T^4$.

The routine uses the same alternating series as before, first rounding the enclosure of $\pi$ outwards at scale $10^{13}$. Sine is bounded below using the lower argument times sinc at the upper argument. Cosine is bounded below at the upper argument and above at the lower argument. All trigonometric coefficients and coordinates are rounded outwards at scale $T=10^8$. In the moment test both sides use scale $T^5$ and the lower side omits division by three, so the comparison uses three times the upper side. Bisection must cover each full interval or the routine fails.

## The radius test at thirteen faces

Write $r$ for the distance from the centroid to the nearest supporting plane and $R$ for the greatest distance from it to a vertex. The following restriction uses **both** equilibrium counts.

**Theorem.** A nondegenerate homogeneous mono-monostatic solid with thirteen faces has $R>3.17r$.

The lower certificate in the appendix tests a family of rooted trees with the function `common`. Its height, diameter and branch tests apply to thirteen labels. They eliminate 11,972 of the 12,486 rooted trees. The argument here covers the remaining 514 under $R\le 3.17r$. In particular the computation only uses the first classification on thirteen labels. It does not depend on the longer list of individual case exclusions in other submissions.

### Choosing the parent

Put the centroid at zero and scale to $r=1$. Write the inequalities as $q_i\cdot X\le 1$. The root is the stable face, with normal of length one. For each other face $i$, consider its plane and the foot $p$ of zero on that plane. Call a side visible when $p$ strictly violates its side inequality. There is at least one such side by nondegeneracy. If the foot on the line of a visible side is in the open side, choose that side. This prescription is unambiguous. The foot on the line is also the projection of $p$ on the closed polygon in that case, and the latter projection is unique. If no such choice is prescribed, take any visible side.

Make the face across the chosen side the parent of $i$. For a parent $j$,
$$
 q_i\cdot q_j>|q_i|^2.
$$
This follows by substituting $p=q_i/|q_i|^2$ in the parent inequality. Norms increase strictly towards the root, so this gives a tree.

On a **leaf** every nonvisible side has an endpoint from which distance to zero increases strictly to first order along the side. Otherwise the foot on its line would be in the open side, since endpoint equality is forbidden. If neither adjacent face saw this side, both plane tests would be negative and the side would be a saddle, as proved in the geometry check above. Equality of a plane test would put the plane foot on the open side. Thus the other face would see it and would have been obliged to select the leaf as its parent, a contradiction.

### Covering directions

For an assumed $R\le 3.17$ put $t=100/317$. The caps $C_i=\{u\in S^2:q_i\cdot u\ge t\}$ cover the unit sphere because $H(u)=\max_i q_i\cdot u$ is the reciprocal of the radial function. The root cap has area $2\pi(1-t)$. Charge each other node only for the part of its cap outside its parent's cap. For a leaf, charge only directions where its own face is hit by the ray from zero. These charges still cover the sphere. Indeed, start at a maximizer of $H(u)$ and follow parents as long as their caps contain $u$. If the last node reached is a leaf it must have been the starting node.

For a child and parent put $x=t/|q_i|$ and $y=t/|q_j|$, so $y<x$. If $x\ge 1$ the child and its descendants contribute zero area. Otherwise the angular separation $\theta$ of the two axes is at most $\arccos(y/x)$. Use latitude coordinate $\zeta$ equal to the dot product with the child axis. Measure azimuth $\phi$ away from the parent, so at $\zeta\ge x$ the condition for being outside the parent cap is
$$
 \zeta\cos\theta-\sqrt{1-\zeta^2}\sin\theta\cos\phi< y.
$$
It requires $\cos\phi>0$. Increasing $\theta$ to the limiting separation therefore enlarges the available region about the same child axis. At that separation the available angle is
$$
 L(\zeta)=2\arccos\left(\frac{(\zeta-x)y}
   {\sqrt{(1-\zeta^2)(x^2-y^2)}}\right)
$$
with zero used for an argument above one. The area element is $d\zeta\,d\phi$. In particular the available region can only shrink as $y$ increases for fixed $x$.

Set
$$
 C=\sqrt{\frac{x^2-y^2}{1-y^2}},\qquad \gamma=\arccos C,\qquad
 \delta=\arcsin(C/x).
$$
The ideal crescent has area
$$
 D(y,x)=2\delta+2y\gamma-\pi x.
$$
To see this, join the two cap centers to either intersection of their circles by great-circle segments. The spherical triangle has angles $\pi/2$ at the child, $\gamma$ at the parent and $\delta$ at the intersection by the spherical cosine rule. Subtract the overlap of the two caps from $2\pi(1-x)$. That overlap is the sum of the two sectors, $\pi(1-x)+2\gamma(1-y)$, less twice the spherical excess $\gamma+\delta-\pi/2$. Limits give the cases $x=y$ and $x=1$.

This already gives a general bound. For any one-stable polyhedron put $t=r/R$. The nonroot charges have to cover at least $2\pi(1+t)$. Each is at most $\max_{t\le x\le1}D(t,x)$. The same holds with the number of vertices for a one-unstable polyhedron by using the vertices as the vectors and taking the unit ball of their support function. For a nondegenerate mono-monostatic solid,
$$
 \min(F,V)-1\ \ge\ \frac{2\pi(1+t)}{\max_{t\le x\le1}D(t,x)}.
$$
We sharpen the area calculation for the thirteen-face case next.

### The part a leaf cannot cover

Rescale the solid by $t$ so it fits in the unit ball and the leaf plane has distance $x$ from zero. In that plane use the plane foot as the origin of planar polar coordinates. Its polygon is in the disk of radius $B=\sqrt{1-x^2}$. The plane foot is strictly outside the polygon, so the polygon occupies an angular span below $\pi$. The nonvisible sides form one chain, running over the radially far boundary. In fact, a ray from an outside point through a polygon enters across a visible side and exits across a nonvisible side, apart from the two extreme directions and vertices. Sides on a line through the foot have zero angular span and can be included at the ends. Equivalently, on the counterclockwise boundary the polar angle increases precisely on sides with positive outward offset from the foot. A ray meets at most one exiting side in its open segment.

Every edge of that chain has a strict direction of increasing radius by the leaf property. Its radius is strictly monotone along the edge, by convexity of squared distance. At an interior vertex $v$ of the chain there cannot be a strict local minimum. Otherwise $-v$ in planar coordinates would be in the cone of the two outward side normals. Their dot products with $v$ are both nonnegative, whereas $-v\cdot v<0$. Consequently the chain has one highest point and two runs down from that point, either of which can be empty. Their total number of sides is at most $k=\deg(i)-1$.

Write $\rho$ for the planar radius on the far boundary and $g=\log(B/\rho)$. On a straight side followed away from the peak, take a segment of angular length $\beta>0$, parametrized by angular distance $s\in[0,\beta]$. The side's outward normal is ahead of the segment, at an angle $\alpha\ge\beta$ from its start. Indeed $\rho$ is decreasing and proportional to $\sec(\alpha-s)$, with the offset positive and $|\alpha-s|<\pi/2$. Consequently
$$
 g'(s)=\tan(\alpha-s)\ge\beta-s.
$$
This works even if we stop partway along the side. It gives an increase of at least $\beta^2/2$ over the segment, and an integral of at least $\beta^3/3$ above the initial value.

On a run of at most $m$ sides, take an initial interval of angular width $d$. The integral of $g$ on this interval is at least $c_m d^3$, with
$$
 c_1=1/3,\qquad c_m=\min_{0\le z\le1}
 \left(z^2/2-z^3/6+c_{m-1}(1-z)^3\right).
$$
Indeed, a first step $zd$ contributes the cubic just derived, and a constant increase of at least $(zd)^2/2$ on the rest. The minimum occurs at $z=1-1/\sqrt{1+6c_{m-1}}$ and equals $z/3$. Zero-length steps may pad a shorter run. For initial intervals of total width $Y$ on the two runs, minimizing over their widths gives integral at least $b_kY^3$, where
$$
 b_k^{-1}=\max_{0\le m\le k}
   (c_m^{-1/2}+c_{k-m}^{-1/2})^2,\qquad c_0^{-1/2}=0.
$$

Fix $0<s<1-x$ and consider the outer strip $x\le\zeta\le x+s$. Let
$$
 b(d)=\frac{d y}{\sqrt{(1-(x+d)^2)(x^2-y^2)}}.
$$
For $b(s)\le1$ the ideal crescent has at least
$$
 s\left(\pi-\tfrac12\arcsin b(s)-\arcsin b(s/2)\right)
$$
of area in the strip. Use two equal trapezoids to upper bound the integral of $\arcsin b(d)$. This function is convex because $b$ is a product of nonnegative increasing convex functions, and arcsine is increasing and convex on $[0,1]$.

At any azimuth the outermost boundary point has
$$
 \zeta_*=\frac{x}{\sqrt{x^2+B^2\exp(-2g)}}.
$$
The azimuths with $\zeta_*\le x+s$ form initial intervals on the two runs. Give them total width $Y$. Put $f(v)=v(1-v^2)$ and let $a$ be a positive lower bound for $f(x)$ and $b$ one for $f$ throughout $[x,x+s]$. We have
$$
 g=\int_x^{\zeta_*}\frac{dv}{f(v)}
 \le \frac{\zeta_*-x}2(1/a+1/b)
$$
on the selected azimuths. Here $1/f$ is convex by positivity and concavity of $f$. Thus with $C=2ab/(a+b)$ the polygon covers at most
$$
 sY-Cb_kY^3\le\frac{2s}{3}\sqrt{\frac{s}{3Cb_k}}
$$
of strip area. We may subtract the positive part of the difference from $D(y,x)$ for each leaf. This compares the whole ideal strip with an upper bound on the part covered by its leaf. It requires no assumption that the other caps are disjoint.

### Overlap at a branch

For some trees, counting a crescent for each of two children overestimates the available area. We enlarge the cap of their parent, itself a child of the root. This can only increase the charge on its incoming edge, and can only reduce the charges at its children. The covering argument still works with these auxiliary caps. In particular a leaf is charged only when it wins and lies outside its parent's cap. We use the previous leaf bound even if that parent cap was enlarged. No actual planes or parent comparisons are changed.

Here is the calculation for an edge with cap thresholds $p$ at the parent and $v$ at the child and center separation at most $\arccos c$. The area of the child cap outside the parent is largest at the greatest separation. To see the monotonicity of the overlap, reflect the sphere across the plane bisecting the old and new parent axes, keeping the child axis fixed in the calculation. On the half containing the child axis and the nearer parent axis, the child indicator is at least that of the reflected point. Pairing across the plane proves the claim.

Set $U=1-c^2-p^2-v^2+2cpv$. For $U>0$ the two cap circles cross twice. The angles of the spherical triangle formed by the two centers and one crossing are
$$
 \alpha=\operatorname{atan2}(\sqrt U,v-cp),\quad
 \chi=\operatorname{atan2}(\sqrt U,p-cv),\quad
 \gamma=\operatorname{atan2}(\sqrt U,c-pv).
$$
Subtracting their overlap as before gives the upper bound
$$
 2(\gamma+p\alpha+v(\chi-\pi)).
$$
For $U\le0$, the caps are disjoint up to tangency if $c<pv$, and otherwise one contains the other. The difference areas are $2\pi(1-v)$ and $2\pi\max(0,p-v)$ respectively. These alternatives follow from comparing the center separation to the sum and the absolute difference of the two cap radii.

### Integer calculation

The procedure `radius_test` uses $T=2536$ and area scale $q=10^7$. At a leaf deduct an additional $\lambda k$ with $\lambda=113000/q$. At the end add back $\lambda$ times an upper bound on the sum of $k$ over the leaves. If there are $l$ leaves, $2\le k\le11$. Planarity and the degree lower bound of three give $\sum k\le 27+2l$ by $E\le33$. Also there are at most 21 edges outside the chosen tree. Each leaf has exactly one tree edge. Double counting an edge outside the tree requires adjacent leaves, so
$$
 \sum k\le 21+\begin{cases}\binom l2& l\le3,\\3l-6& l>3.\end{cases}
$$
The smaller of these bounds and $11l$ suffices. A whole subtree with zero area contributes at most $-2\lambda$ per leaf after the deduction.

For a parent cell $[i/T,(i+1)/T]$ and a child cell $[(j-1)/T,j/T]$ use $j>i$. Reduce $y$ to $i/T$ in the ordinary ideal crescent. At fixed $y$,
$$
 \partial_xD=2\frac{y}{x}\sqrt{\frac{1-x^2}{x^2-y^2}}-\pi
$$
is decreasing. Hence the tangent at $j/T$ gives an upper bound over the child cell by adding the negative part of the slope divided by $T$ to the value at $j/T$. The code bounds the positive term of the slope down in units of $1/128$.

At a leaf choose $s=h(T-j)/(10T)$ for $h=2,3,4$. For $a$ take the smaller value of $f$ at the two ends of the child cell. For $b$ take the smaller at $(j-1)/T$ and $j/T+s$. Use $(j-1)/T$ in $x^2-y^2$ and $j/T$ in $1-(x+d)^2$ to upper bound $b(d)$. For $s=0$ or an inadmissible arcsine argument, only the degree deduction is used. Compute a lower bound for $c_m$ by rounding the reciprocal square root up in trillionths in its increasing recurrence. Integer square roots rounded up bound $c_m^{-1/2}$ in millionths and the strip cost in area units. The code takes the best discount for each $k$, then maximizes the charge over $k$ after imposing the deduction. For each possible parent cell it maximizes the child charge plus the sum of the bounds below that child over all child cells. This induction gives an upper bound even when different branches take incompatible maximizing values. The root is fixed at $t$.

This first calculation leaves 24 trees with scores at least the required area. For those trees the checker tries an enlarged cap at any node with two or more nonleaf children. Write $d=\lfloor 12T/100\rfloor$. On the incoming edge, reduce the threshold at this node by $d/T$. On outgoing edges use the same reduction of the parent threshold. For the incoming charge use
$(p,v,c)=(i/T,(j-1-d)/T,i/j)$
in the general lens formula above. This shrinks the parent cap or leaves it fixed, expands the child cap and allows the largest separation.

On outgoing edges, first reduce $y$ to $i/T$ at fixed $x$, since the ideal outside condition at the limiting separation now requires
$$
 \cos\phi>\frac{(\zeta-x)y+x d/T}{\sqrt{(1-\zeta^2)(x^2-y^2)}}.
$$
This right hand side increases in $y$. Then expand the child cap to threshold $(j-1)/T$ and allow separation up to $\arccos(i/j)$. The resulting parameters are $((i-d)/T,(j-1)/T,i/j)$. For a leaf among the children we keep the ordinary bound including its discount. Only the original charges are used below these children when trying this enlargement. In the alternative without enlargement we may use the improved estimates in all subtrees. For a fixed pair of cells at an incoming edge the smaller of the two answers is valid, since these are two ways to cover the same directions in the subtree outside its parent's cap. The choices could also be made after all the original caps are fixed. An inactive branch can use the zero-area option as before.

This leaves 17 trees. The first-moment argument below excludes them.

In the ordinary angle calculation $\delta$ is the angle with tangent given by the ordered numerator and denominator $(T\sqrt{j^2-i^2},i\sqrt{T^2-j^2})$. For the original $\gamma$ use $(\sqrt{T^2-j^2},\sqrt{j^2-i^2})$. Square roots here are enclosed in units of $2^{-18}$. The strip arcsine is evaluated as an angle with the complementary leg rounded down. For the enlarged caps the lens routine forms $U T^2j^2$ exactly and brackets its square root in units of $1/64$. For a negative second argument of atan2 use $\pi/2$ plus the complementary acute angle. To bound any angle in the first quadrant, divide the smaller leg by the larger and round to adjacent multiples of $1/65536$. The table for $\arctan z$ uses $2\arctan(z/(1+\sqrt{1+z^2}))$, interval products and alternating sums through powers 17 and 19. Four times the interval at 1 bounds $\pi$.

All decisive arithmetic uses integers. The square-root function on arrays only proposes integers, corrected and checked by squaring. For this grid the scaled radicands in the ordinary test are below $2^{60}$, those in the strip below $2^{56}$ and those for active entries in the lens calculation below $2^{60}$. In the latter calculation $0<U\le1$ at a crossing. Entries below the diagonal are ignored, with nonpositive discriminant before clamping. Angle arguments are checked below $2^{45}$ before multiplication by $2^{16}$. The fixed point products and slope numerators are below $2^{54}$. In the table, products for the half-angle reduction are below $2^{52}$ and the scaled radicands are at most $2^{55}$. Cell sums over the twelve edges and products involving $q$ and the grid indices stay below $2^{52}$. These bounds allow signed 64-bit arrays. The larger rational recurrences and strip fractions use unbounded Python integers.

### Comparing the two volume moments

Return to $r=1$ and let $e$ be the outward unit normal of the stable face. For $X\in P$ write $z_X=e\cdot X$. Then $z_X\le1$. Denote by $J_+,J_-$ the integrals over $P$ of the positive and negative parts of $z_X$, respectively, each divided by $\pi$. They must agree because the volume centroid is zero.

There are at most 22 vertices by Euler's formula. Let $U$ be the farthest vertex. From any $X$ there is a path to $U$ in at most 22 steps, each starting at a point $A$ and ending at a vertex $B$ with $A\cdot B\ge |A|^2$. The first step follows from convex combination. At subsequent vertices the instability test and nondegeneracy give strict improvement until $U$. The squared norm increases by at least the squared step length. Summing and applying Cauchy gives
$$
 |X|^2+\frac{|X-U|^2}{22}\le R^2.
$$
Thus the solid lies in the ball of radius $22R/23$ centered at $U/23$. At height $z\in[0,1]$ the horizontal section lies in the disk of squared radius
$(22R/23)^2-(z-e\cdot U/23)^2$.
Enlarge the ball to radius $(22/23)3.17$ before taking sections. Since $|e\cdot U|\le3.17$, its sections throughout this interval are nonempty.

A convex polygon in a disk of radius $s$ with at most thirteen sides has area at most $13s^2\sin(2\pi/13)/2<0.963\pi s^2$. For the first inequality, maximize area by moving each vertex to the circle, using convex hulls if needed. The area of the hull with a moving point is convex in that point, being the area of the fixed hull plus the areas of triangles over its visible sides, each a positive part of an affine function. A maximizing configuration can thus be chosen on the circle. An angular gap at least $\pi$ bounds the area by that of a half disk. Otherwise apply concavity of sine to the gaps, padding by zeros to thirteen. The numerical inequality follows by $\sin t\le t-t^3/6+t^5/120$ at $t=2\pi/13$ and $3.1415<\pi<3.1417$. Almost every horizontal section has at most thirteen sides, one per cutting plane. Using $e\cdot U\le1$ in the linear term in $z$ and integrating $z$ times the area bound gives
$$
 J_+\le \frac{963}{1000}
 \left(\frac12\left(\frac{22}{23}\frac{317}{100}\right)^2-\frac14+\frac{2}{69}\right)
 <4.215.
$$

To lower bound $J_-$ put $L=12/5$, $Z=6/5$ and consider the ellipsoid
$$
 X=L Y_\perp+Z(e\cdot Y-1)e,\qquad
 |Y|\le1,\qquad Y_\perp=Y-(e\cdot Y)e.
$$
It lies entirely at nonpositive height. Integrating just inside this ellipsoid amounts to integrating the nonnegative weight $1-e\cdot Y$ in the unit ball with multiplier $L^2 Z^2/\pi$. The total before removing any pieces is $4\pi/3$ in ball coordinates, without the multiplier.

A plane constraint on $X$ has unit normal $n$, axial component $b=n\cdot e$, and distance $d=1/|q_i|$. It cuts away a ball cap with unit normal $m$, axial component $w$ and threshold $h$ given by
$$
 D_b=\sqrt{1-3b^2/4},\quad
 m=(n_\perp+b e/2)/D_b,\quad
 w=b/(2D_b),\quad h=(d+Zb)/(L D_b).
$$
We may decrease the thresholds, enlarging the removed caps. The root removes nothing. Charge each remaining cap only for its part outside its parent's cap. This covers the removed volume by the same tree argument used for area. A lower bound on $J_-$ follows by subtracting an upper bound on the charges. Here a cap always refers to the **solid ball**. There is no leaf discount in this calculation.

### Weight in a ball cut by two planes

For unit normals $n,m$ with axial components $z,w$ and dot product $v$, consider
$$
 n\cdot Y\ge a,\qquad m\cdot Y\le b,\qquad |Y|\le1,
 \qquad 0<a,b\le1 .
$$
Here $n$ denotes the transformed child normal, $m$ the transformed parent normal, and $a,b$ their cap thresholds. The weight of a single cap with threshold $a$ and axial component $z$ is
$$
 C(a,z)=\pi\left((1-a)^2(2+a)/3-z(1-a^2)^2/4\right)
$$
by slicing perpendicular to its axis. When the two boundary circles cross put
$$
 H=(1-a^2)(1-b^2)-(v-ab)^2>0,\quad
 u=va-b,\quad p=a-vb,\quad S=1-v^2,
$$
$$
 \alpha=\operatorname{atan2}(\sqrt H,u),\quad
 \beta=\operatorname{atan2}(\sqrt H,p),\quad
 \gamma=\operatorname{atan2}(\sqrt H,ab-v).
$$
The spherical area of the region is $A=2(\pi-\gamma-a\alpha+b\beta)$ by the two-cap triangle calculation above, now applied to normals $n,-m$ and thresholds $a,-b$. The same identity follows by taking the child cap minus its overlap with the original parent cap.

For the flat part on the first plane set $r_1=1-a^2$, $s_1=u/\sqrt S$, $\phi_1=\alpha$. For the other plane use $r_2=1-b^2$, $s_2=p/\sqrt S$, $\phi_2=\beta$. These are squared disk radius, directed cut coordinate and half angle. The area of each disk segment and its integral of $1-|Y|^2$ are
$$
 D_i=r_i\phi_i-s_i\sqrt{r_i-s_i^2},\qquad
 P_i=r_i^2\phi_i/2-
       s_i\sqrt{r_i-s_i^2}(5r_i-2s_i^2)/6 .
$$
These follow by integrating $2\sqrt{r_i-x^2}$ and $4(r_i-x^2)^{3/2}/3$ from $s_i$ to $\sqrt{r_i}$. The unweighted volume and the weighted volume are respectively
$$
 V=(A-aD_1+bD_2)/3,\qquad
 W=V-(zP_1-wP_2)/2.
$$
Use the divergence theorem on $Y$ for the first formula and on $-(1-|Y|^2)e/2$ for the integral of $e\cdot Y$. When the circles do not cross, the removed part is either the whole child cap if $v<ab$, or the difference of nested caps. For the latter case use $C(a,z)-C(b,w)$ if $a<b$, zero otherwise.

### Intervals for the angle

The program has a lower bound $v_0$ on $v$, with $a,b$ fixed, and intervals for $z,w$. At a crossing, differentiating the displayed formulas with respect to $v$ gives
$$
 V'=-\frac{2}{3\sqrt S}(H/S)^{3/2},\qquad
 W'=V'\left(1-\frac{z(a-vb)+w(b-va)}{1-v^2}\right).
$$
For instance, the derivative of a segment integral $P_i$ in its cut coordinate is $-4(r_i-s_i^2)^{3/2}/3$, with $r_i-s_i^2=H/S$. The derivative identities are algebraic, including for intermediate values of $v$ that need not occur with the given $z,w$.

If the actual $v$ is at a crossing, then
$$
 1-v^2-z(a-vb)-w(b-va)\ge0
$$
because the closest point of the intersection line to the origin is $((a-vb)n+(b-va)m)/S$, of norm at most one. The left side is concave in $v$. If it is nonnegative also at $v_0$ for all allowed $z,w$, and both endpoints are at crossings, it stays nonnegative between them. The program can then bound $W$ above using $v_0$, the lower endpoint of $z$ and the upper endpoint of $w$ in the volume formula, since the $P_i$ are nonnegative. If the test fails, twice the unweighted volume at $v_0$ suffices by monotonicity of $V$ and the pointwise weight bound two. A possible nested case is always covered separately. If $v_0$ is in the disjoint range, use the whole child cap. If it is already in the nested range, all larger $v$ are in that range.

### Finite moment calculation and arithmetic

Use cells $p/60\le d\le(p+1)/60$ for $60\le p<192$, covering $1\le d\le3.17$, and $j/N\le b\le(j+1)/N$, $N=45$. The root is a separate point. For a pole at depth $k$ with angle $\theta$ from $e$,
$$
 1/d\le\cos^k(\theta/k).
$$
Multiply the parent inequalities and apply concavity of log cosine and the spherical triangle inequality. If $x$ is rounded down from $(60/(p+1))^{1/k}$, then the axial cosine must be at least $\cos(k\arccos x)$ provided $k\arccos x<\pi$. The checker obtains $x$ by integer bisection and tests the sines of the successive multiples divided by $\sin(\arccos x)$ by the three-term recurrence. At the first step crossing $\pi$ this sine is nonpositive, in which case the cell is left unrestricted. Otherwise use the cosine recurrence. All depths used are checked to be at most eight.

Let the two axial cosines in the original coordinates be $x,y$. The original normals have dot product at least $K=p_{\rm parent}/(p_{\rm child}+1)$ by the parent test. Discard cells with decreasing distance indices, or with disjoint axial intervals whose closest angular endpoints make even this dot product impossible. For this last test use
$xy+\sqrt{(1-x^2)(1-y^2)}\ge K$, squaring only when $K-xy>0$. In the transformed coordinates we have
$$
 v\ge\frac{K-3xy/4}{D_xD_y}.
$$
The minimum on an axial rectangle is on its boundary. The two partial derivatives have signs $Kx-y,Ky-x$, so the only possible interior stationary point is the origin, a saddle since $0<K<1$. On a side at fixed $x$ the minimizing $y$ is $x/K$ clipped to the side. The interior value there is $\sqrt{(4K^2-3x^2)/(4-3x^2)}$. These four side calculations give $v_0$, rounded down and clipped at $-1$.

The minimum transformed threshold uses the lower endpoint of $d$ and the value $b=-4Z/(3d)$ clipped to the axial interval, by differentiation. All thresholds are positive as checked. Round them down in units $1/B$ with $B=20000$, capping at one. Use the same units for the axial components of the transformed normals and $v_0$, enclosing square roots by integer square roots and using the next integer on the upper side. At the corners for $v_0$, the square root of the product of the two integer radicands is enclosed in units $1/10000$, with the denominator chosen according to the sign of the numerator.

The following details give the rounding in the ball calculation. The angle and volume scale is $Q=10^7$. With thresholds and cosine stored as integers $x,y,t$ in units $1/B$, the crossing discriminant is computed as $B^4 H$. Its square root is bounded by the floor and the next integer. Each angle is rounded out by the same arctangent table as above, also using $\pi-\operatorname{atan2}(a,-b)$ for the opposite bound on $\operatorname{atan2}(a,b)$ with $a>0$. For instance,
$s_1\sqrt{r_1-s_1^2}=u\sqrt H/S$.
For its bounds multiply the signed integer $B^2u$ by the appropriate end of the square-root enclosure, divide by $B^2 S$ with outward rounding, then convert from scale $B^2$ to $Q$ with outward rounding. In the factor $5r_1-2s_1^2=3r_1+2H/S$ the floor of $B^2 H/S$ is used. Adding two units at scale $Q$ covers this and the final floor since $2Q/B^2<1$. The second segment works identically. All products involving signed intervals use the appropriate extremal endpoints. The program uses a lower bound on $\pi$ when subtracting the normalized removed weight.

For range checks, $B^4<2^{58}$. The squared integer discriminant terms are at most $4B^4$, and products of a signed cut numerator by the square root are below $3B^4$. The largest numerator in a stationary angle evaluation is bounded by $4N^2(192 B)^2<2^{58}$. The angle arguments are below $2^{45}$. In the disk formulas scaled areas and segment integrals have magnitude below $10Q$, and products of two quantities scaled by $Q$, or by $Q$ and $B^2$, stay below $2^{58}$. The stored nonnegative transition weights are bounded by the whole ball weight rounded up, below $5Q$. They and a negative sentinel fit signed 32-bit entries. Sums over up to twelve edges and the sentinel tests use signed 64-bit arithmetic. Powers and the per-cell rational calculations use unbounded integers.

For each subtree and parent cell the program maximizes the incoming weight plus the already computed bounds at the child cell, subject to the depth and adjacency restrictions. It may also use a zero in place of a negative result. At the root it adds the child bounds. This gives an upper bound on lost weight for every realization of the tree. The largest of the seventeen results is $25192450/Q$. Consequently
$$
 J_-\ge\left(\frac{72}{25}\right)^2
 \left(\frac43-\frac{25192450}{31415896}\right)>4.4
$$
using a lower bound on $\pi$ from the table. This contradicts $J_+<4.215$ and finishes the exclusion.

## When the two equilibria and the centroid are collinear

**Theorem.** If the stable foot, the volume centroid and the unstable vertex are collinear, then $R/r<2.85$ and there are at least **fifteen faces**. The hypothesis here permits asymmetric solids.

Take the axis and notation of the rotation argument, now scaling to $r=1$. The stable plane has height $1$ and the tip has height $-R$. In fact the two boundary points on the axis are on opposite sides since the centroid is interior. As in the half-turn case $R\le3$ by the centroid condition. Use the functions $f,g$ of the rotation proof, and write $d=f(0)$ and $a=g(0)$, so $1\le d\le a\le R$. The proofs of radial monotonicity and (3) for the two meridians work unchanged. The nonaxial facet inequalities have nonzero transverse components since the extreme points on the axis are in the stable face interior and at a single vertex.

At fourteen faces the inner meridian has at most fourteen pieces before cutting at the equator. There are at most 24 vertices. At least three have height one, so there are at most 22 distinct heights. The outer meridian has at most 21 intervals of heights and one initial piece. Thus we can pad by subdivision to positive and negative piece counts
$$
 k+l=15,\qquad h+m=23
$$
for $f$ and $g$ respectively, with each count at least two. Write $e_j=\cos^j(\pi/(2j))$. In particular $d\ge1/e_k$ and $a\le R e_m$.

### A comparison between every pair of sections

Assume $R\ge D$, first with $D=57/20$. Use the point at height $-D$ on the axis. For $0\le x,t<1$, rescale the transverse coordinates of the section at $x$ by dividing by $1+x/D$, and those of the section at $-Dt$ by dividing by $1-t$. Write $A(x)$ and $B(t)$ for the areas in these coordinates. By convexity with the chosen point all the rescaled sections are nested, decreasing under inclusion as the original height increases. In particular every section of area $A(x)$ is contained in every section of area $B(t)$.

Set
$$
 s(x)=x(1+x/D)^2,\quad w(t)=D^2t(1-t)^2,\quad
 S=\int_0^1 s(x)\,dx,\quad W=\int_0^1 w(t)\,dt .
$$
Let $J=\int sA$ and $K=\int wB$. These are the positive first moment and the absolute negative first moment down to height $-D$. Thus $K\le J$. Suppose we have $A(x)\le U(x)$ and $B(t)-A(x)\ge L(x,t)\ge0$. Necessarily
$$
 \int_0^1\!\!\int_0^1 s(x)w(t)L(x,t)\,dt\,dx
 \le S K-W J \le (S-W)\int_0^1 s(x)U(x)\,dx .
 \tag{7}
$$
In the cases here $S>W$. The pairing in (7) lets us use different geometric bounds on different pairs of sections.

Suppose the centered inradius and outer radius in the rescaled positive section are at most $P,G$, and in the rescaled negative section at least $p,u$, respectively. The positive section is in a disk of radius $G$ cut by at least one support line at distance at most $P$. The negative one contains the hull of a disk of radius $p$ and a point at distance $u$ from the axis. All these disks are centered on the axis. Denote the area cut off a disk of radius $v$ by a line at distance $b$ by $C(v,b)$, taking the smaller segment, zero for $b\ge v$. Use
$$
 U=\pi G^2-C(G,P),\qquad
 B\ge V=(\pi/2+\alpha)p^2+\cos(\alpha)pu,\quad 0\le\alpha\le\pi/2 .
$$
Indeed, for $u\ge p$ the maximum on the right, at $\sin\alpha=p/u$, is the area of that hull by the two tangents from the point. For $u<p$ the maximum gives the disk area. For any $0\le\beta<\pi/2$ we have
$$
 C(v,b)\ge\max(0,\beta v^2-b^2\tan\beta)
$$
by looking in a sector of half-angle $\beta$ normal to the line and subtracting the triangle out to the line.

For $L$ take the maximum of zero, $V-U$, $C(p,P)$, and a fourth quantity from the point at radius $u$. Put $c=\min(p,G)$. When $u>G$ the tangents from this point to the disk of radius $c$ cut off a triangle outside the positive section, of area
$$
 \frac{c(u-G)^2}{\sqrt{u^2-c^2}} .
$$
Indeed take the point to be $(u,0)$. The tangent contacts have first coordinate $c^2/u\le G$ and the triangle to the right of $G$ is wholly outside the disk of radius $G$ up to a set of area zero. When $u\le G$ use zero. Likewise the segment term $C(p,P)$ uses the half-plane containing the positive section. All of these bounds for $L$ use nesting, and each requires only the radii, even if the maximizing directions vary with height.

### Numerical bounds and subdivision

The function **aligned_slices** tests (7) and also the direct test $\int wV\le\int sU$. Divide both variables into 96 equal intervals. With $x,t$ denoting left endpoints, the bounds (5) permit
$$
 P=\frac{\sqrt{d^2-(1+1/k)x^2}}{1+x/D},\qquad
 p=\frac{\sqrt{d^2-(1-1/l)(Dt)^2}}{1-t}\quad(Dt\le d).
$$
Use $a,h,m$ in the same formulas for $G,u$. In the unrestricted case drop all four reciprocal piece counts by using radial monotonicity alone. For upper bounds use upper endpoints of the central radii, for lower bounds use lower endpoints. Take a nonnegative part inside the square root on the positive side. The positive bounds decrease in $x$. For the negative bounds keep the largest value obtained at any previous or current grid point satisfying the stated range, by nesting. The lower bounds may also be reduced to nine.

Length bounds are rounded outwards in units of $1/5000$, by integer square root with one added for upper bounds. As in the half-turn calculation the angles $i\pi/96$ and their trigonometric coefficients are enclosed by the alternating sums, using units of $10^{-5}$. The nearest-angle routine only chooses a valid inequality. Areas use the same units as angles. In the triangle calculation the denominator is rounded up in length units, checking the result by squaring. Each integral of $s,w$ on a cell is computed from its exact polynomial primitive and rounded down in units of $1/120000$. Use the lower weights for the left side of (7) and the negative moment lower bound. Add one to the positive weights when bounding the right side, and round $S-W$ up. Each comparison clears a common positive denominator.

The arrays are signed 64-bit integers. For example, with $T=5000$ and $Q=10^5$, the profile entries are at most $9T$, and the positive upper bounds at most $3T+1$. The products before division in the segment and hull formulas are below $50Q(9T)^2$. The triangle numerator is at most $Q(3T+1)(9T)^2$. The area arrays used in the comparisons are at most $400Q$ in their integer units. With the sums of upper and lower weights at most $120000$ the double sums are below $400Q(120000)^2<2^{63}$. The preliminary scalar operations for the profiles and the weights use arbitrary precision.

Bisect a longer interval of $(d,a)$, trimming by $d\le a$, until one of the two necessary inequalities fails strictly on each box. The counts in the following list include the boxes subdivided further.

* Mode 0 starts with $1\le d\le a\le3$. It excludes $D=57/20$ in 543 boxes. This proves the ratio theorem for all face counts.
* Mode 1 assumes fourteen faces and excludes $D=113/40$ in 497 boxes. For $k$ use the ranges $2$ to $8$, $9$ to $10$, $11$ to $13$. In each use the largest possible $k$ and $l$ in (5), and allow both $h,m$ up to 21. Start with $d\ge1/e_j$ for $j$ the largest possible $k$, and $a\le3$.
* Mode 2 assumes fourteen faces and $d\ge1/e_5$, justified below. It excludes $D=69/25$ in 2,024 boxes. Group $k$ into ranges $2$ to $5$, $6$ to $7$, $8$ to $9$, $10$ to $13$, and $h$ into ranges $2$ to $4$, $5$ to $7$, $8$ to $11$, $12$ to $16$, $17$ to $21$. Use the four largest counts individually in each pair of ranges. Start with $a\le(113/40)e_m$ using the largest possible $m$ in the group. The bounds involving $e_j$ use its upper estimate, since $e_j$ is increasing in $j$ by Jensen.

### Reaching the tip at fourteen faces

We finish by combining the section comparison with the spherical covering argument. Thirteen faces have already been excluded under collinearity by $R>3.17$ and $R\le3$. For fourteen, mode 1 gives $R<113/40$. Write $e$ for the positive axial unit vector, and put $t=1/R>40/113$. Use the blocking tree chosen in the spherical covering proof. In the polar hull the point $-te$ is in the relative interior of the facet of the tip, by strict instability. Indeed the vector towards the tip is in the interior of its normal cone and cutting this cone by the plane $q\cdot(-Re)=1$ gives exactly the hull of the incident plane vectors. Those vectors all have axial component $-t$. Their transverse parts surround zero in their interior.

For a node of depth $j$, the norm of its polar vector times the cosine of its angle to a given direction is at most
$$
 \cos^{j+1}\left(\frac{\theta}{j+1}\right)
$$
when the projection is positive, where $\theta$ is the angle from $e$ to that direction. Multiply the cosine bounds along the path and include the final projection, then use the angle triangle inequality and Jensen. Thus the nodes incident to the tip have depth at least five, since $\cos^5(\pi/5)<40/113$. The threshold includes the projection step.

Call the nodes of depth at least five the set $I$. If all have the same parent then the transverse vector of that parent has strictly positive scalar product with every incident transverse vector. In fact for a child of axial component $-t$, the parent has axial component at least $-t$, so the blocking inequality gives this strict sign. This is impossible by the condition around zero. If $|I|=3$, all three nodes are incident. They cannot have one member joined by tree edges to both others, since its transverse part would have strictly positive scalar product with the other two. All incident transverse vectors are nonzero since the axial point lies in the relative interior.

The function **aligned_trees** uses the same generation by unordered children as the lower endpoint. It also uses the diameter-at-least-nine theorem proved in the appendix. Of 32,973 trees, 4,531 satisfy these diameter and tip tests. Run the ordinary coverage test on them with $T=452$ and initial index 160, then $T=1356$ and initial index 480. These give the same threshold $40/113$. The test needs only coverage at this threshold. For fourteen faces allow $2\le k_{\rm leaf}\le12$ and replace the total degree budget in the previous test by
$$
 \min\left(23+E_l,\ 12l,\ 30+2l\right)
$$
for $l$ leaves, where $E_l$ is their planar edge bound from the earlier formula. Indeed there are at most 36 edges in total and 23 outside the tree. The same integer bounds apply. This leaves 112 and then 54 trees.

We claim that on all 54 trees the greatest transverse radius of a polar vector is at most $e_5$. By taking the largest transverse component in any direction, the path inequality already proves this for depth at most four. The greatest transverse radius $X$ cannot be attained at a node with negative axial component, or even below such a node. At the first node with negative axial component on a path, its squared norm is strictly below the scalar product with the parent, which is at most its transverse length times $X$. All further norms decrease. If $|I|=3$ this proves the claim.

The remaining trees are checked to have $|I|=4$, with exactly two depth-five nodes, sharing a parent of depth four. At least one of these two children is incident to the tip. If the parent has norm $v$ and axial component $z$, then $v-z\ge2t$. Indeed the child lies in the ball on the diameter from zero to the parent by the blocking inequality. The maximum negative axial projection of this ball is $(v-z)/2$.

Suppose $v\ge77/100$. The path angle to the parent is at most $4\arccos(v^{1/4})<\pi$, so
$$
 v-z\le 8v^{3/2}(1-\sqrt v)<80/113 .
$$
The function decreases for $v>9/16$, and the strict comparison at $77/100$ follows already from $\sqrt{77/100}>877/1000$. This contradicts $v-z\ge2t$. Hence both depth-five nodes and their descendants have norm below $77/100<e_5$. The numerical cosine comparisons here also follow directly from $\cos(\pi/5)=(1+\sqrt5)/4$ and the half-angle formula.

This proves $d=1/X\ge1/e_5$, since the centered radius in the equatorial section is the reciprocal of the largest transverse length of a plane vector. Now apply mode 2. At $R<69/25$ use the ordinary coverage test with $(T,\text{initial index})=(552,200)$ and then $(1656,600)$ on the surviving trees. Exactly one survives the first grid and none survives the second. This proves the face bound for collinear equilibria.

## Why nearly spherical examples require many faces

Here is a separate argument that quantifies the obstacle to constructing a small example by approximating a centered sphere. It has no case enumeration. Use the same concentric radii $r,R$. Throughout, averages over $S^2$ are for area measure divided by $4\pi$.

**Theorem.** For a nondegenerate mono-monostatic solid the following implications hold. In particular every face minimizer has $R/r>1.2263$ and $R/r\le1.04$ requires at least 1,001 faces.

| Upper limit on $R/r$ | Required faces |
|---:|---:|
|2.4|15|
|2|21|
|1.8|26|
|1.5|43|
|1.3|78|
|1.25|97|
|1.2263|112|
|1.2|132|
|1.15|181|
|1.1|301|
|1.08|411|
|1.06|550|
|1.05|739|
|1.04|1,001|
|1.0395|1,015|
|1.03|1,445|
|1.025|1,780|
|1.02|2,431|
|1.01|5,705|
|1.005|13,412|
|1.001|94,253|
|1.0001|1,401,041|

More generally, along any sequence with $R/r\le1+\varepsilon$ and $\varepsilon\to0^+$,
$$
 \liminf\frac{\varepsilon F}{\log^2(1/\varepsilon)}\ \ge\ \frac34 .
$$
These conclusions use the two unique equilibria and the common reference point. They work even if that point is specified by some other mass distribution, as long as it is interior and the nondegeneracy and equilibrium tests use that point.

### Two trees and a gap

Let $\rho$ be the radial function of $P$ about zero, our reference point, and $h_P$ its support function. In this section scale the normals of the face tree by $r$ and the vertices of the vertex tree by $1/R$. Each tree has a root of norm one. The face tree is as in the radius test. For the vertices choose one outgoing edge of strict ascent from each vertex except the unique unstable one. In either tree the vectors $a_i$, rooted at $i=0$, satisfy
$$
 a_i\cdot a_{p(i)}>|a_i|^2
$$
for the parent $p(i)$ of every other node. Their support functions, the maxima of $a_i\cdot u$ for unit $u$, are $H_1=r/\rho$ and $H_2=h_P/R$. Thus
$$
 \log(R/r)=-\log H_1-\log H_2+\log(h_P/\rho).
$$

We first bound the average of the last term. Take a face with unit normal $n$ and plane distance $d$. In directions where the face is hit by the ray from zero we have $\rho=d/\cos\theta$, where $\theta$ is the angle from $n$. On any given azimuth around $n$ these directions form an interval by planar convexity. Let $[a,b]$ be the corresponding interval for $y=\cos\theta$, with $a=\cos\eta$ at the outermost point. The support at angle $\theta$ is at least the projection of that point. Therefore
$$
 \log(h_P/\rho)\ge \log\frac{\cos\theta\cos(\eta-\theta)}{\cos\eta}
 =\int_\theta^\eta\frac{\sin\theta}{\cos t\,\cos(t-\theta)}\,dt .
$$
Put $z=\cos t$. For $a\le z\le y\le b$ the ratio $\sin\theta/\sin t$ is at least $\sqrt{(b-y)/(b-z)}$ since $b\le1$. The spherical area element at fixed azimuth uses $dy$. Integrate the bound in $y$, then reverse the order. The resulting lower bound at this azimuth, with $w=b-a$, is
$$
 \int_a^b\int_z^b\frac{1}{z}\sqrt{\frac{b-y}{b-z}}\,dy\,dz
 =\frac23\int_0^w\frac{v}{b-v}\,dv
 \ge \Psi(w)=\frac23(-\log(1-w)-w).
$$
A nonstable face as seen from its plane foot uses at most $\pi$ of azimuth, by separation. The stable face uses $2\pi$. The total of the widths $w$ integrated over these azimuths is $4\pi$, since the faces tile the sphere of directions up to their boundaries. Pad by zero widths to total azimuth $\pi(k+1)$ for any $k\ge F$. By convexity
$$
 \mathbb E\log(h_P/\rho)\ge \Psi(w_0)/w_0,\qquad w_0=4/(k+1).
$$

### Decreasing thresholds

Use either tree, with at most $k$ nodes and support function $H$. Write $n_i=a_i/|a_i|$, $y_i=u\cdot n_i$ and for a nonroot node $i$ let
$$
 c_i=n_i\cdot n_{p(i)}=\cos\theta_i>0,\qquad d_i=-\log c_i.
$$
Thus $|a_i|\le |a_{p(i)}|c_i$. Each $y_i$ is uniform on $[-1,1]$.

Choose a continuous nonincreasing piecewise linear function $p$ on $[0,L]$ with $p(0)=1$, $p(L)=-1$ and $p(w)\le e^{-w}$. Its argument distinguishes it from the parent map on tree nodes. Define
$$
 g(y)=\operatorname{length}\{w\in[0,L]: y<p(w)\},\qquad
 \mu=\mathbb E g(y_0)=\frac12\int_0^L(1+p(w))\,dw .
$$
For $y>0$ we have $g(y)\le-\log y$. A maximizing node $I$ in the definition of $H$ has $y_I>0$. Bound $|a_I|$ by the product of the edge cosines from the root to $I$, telescope $g$ on this path and keep only positive costs, extending to all edges. This gives
$$
 -\log H\ge g(y_0)-\sum_{j\ne0}\left[g(y_{p(j)})-g(y_j)-d_j\right]_+ .
$$
At an edge of angle $\theta$, write $d=-\log\cos\theta$. Its mean cost is
$$
 W(\theta,d)=\int_0^{(L-d)_+} A(p(w+d),p(w),\theta)\,dw ,
 \quad A(q,x,\theta)=\Pr(y_{\rm parent}<q,\ y_{\rm child}\ge x).
$$
Indeed, the integrand counts the event $g(y_{\rm child})\le w<g(y_{\rm parent})-d$, up to null sets. In particular $W$ decreases weakly in $d$.

### Area swept out by a spherical cap

For $-1\le q\le x\le1$, we have $A(q,x,0)=0$ and, for $0<t<\pi/2$,
$$
 \partial_t A(q,x,t)=\frac{1}{2\pi}
 \sqrt{\left[1-x^2-\frac{(x\cos t-q)^2}{\sin^2 t}\right]_+}
 =\frac{1}{2\pi}
 \sqrt{\left[1-\frac{(x+q)^2}{4\cos^2(t/2)}
              -\frac{(x-q)^2}{4\sin^2(t/2)}\right]_+}.
$$
To see this, hold the parent axis fixed and rotate the child axis $n(t)$ away from it at unit speed along a great circle. The parent is $n\cos t-n'\sin t$. Points of the moving cap boundary are
$u=xn+\sqrt{1-x^2}(n'\cos\phi+b\sin\phi)$ with $b$ perpendicular to that great circle. In the region below the fixed threshold $q$, integrate the signed outward speed $\cos\phi$ times the boundary element $\sqrt{1-x^2}\,d\phi/(4\pi)$. The condition is $\sqrt{1-x^2}\sin t\cos\phi>x\cos t-q$. Integrating gives the first expression, including zero when the whole circle or none qualifies. The area is continuous and piecewise smooth, so tangencies cause no extra term. Extreme thresholds follow by continuity.

Set $B=\sqrt{1-((x+q)/2)^2}$ and $D=x-q$. Replacing $\cos(t/2)$ by one and $2\sin(t/2)$ by $t$ gives an upper bound. On integrating it we obtain
$$
 A(q,x,\theta)\le\frac{\Phi(\theta B,D)}{2\pi},\qquad
 \Phi(a,d)=\max_{0\le s\le\pi/2}\{a\sin s-ds\}.
$$
Indeed the integral of $\sqrt{[B^2-D^2/t^2]_+}$ from zero to $\theta$ is zero for $D\ge\theta B$ and otherwise equals $\sqrt{(\theta B)^2-D^2}-D\arccos(D/(\theta B))$. This is precisely the indicated maximum. In particular $\Phi$ is convex jointly, positively homogeneous, nondecreasing in its first argument and nonincreasing in its second.

### Finite arithmetic

`polar_kernel` and `potential_bound` use the integer scale $S=10^{15}$. We write $a=3141592653589793$ in this paragraph and in the arithmetic below, so $a/S<\pi<(a+1)/S$. The code verifies this with Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ and the alternating series through degree 25 with first omitted terms. These are the details of the upper estimates.

* For $M=1024$, the table gives $K_i/S\ge\Phi(1,i/M)$. At $s_j=\pi j/(2M)$ evaluate the sine series through degree 17 at $(a+1)j/(2MS)$, adding $1/S$ for the argument uncertainty. The series is an upper bound by alternation. Subtract the slope term using $a$ and downward rounding. Taking the maximum over $j$ and allowing $1/(3M^2)$ covers the continuous maximum, since the error of linear interpolation in $s$ is at most $(\pi/(2M))^2/8$ by the second derivative bound of one. Use the exact $K_M=0$. Linear interpolation in the slope $i/M$ bounds the kernel from above by convexity. For a pair of integers $A>D\ge0$, with $DM=iA+l$ and $0\le l<A$, this yields $S\Phi(A,D)\le (A-l)K_i+lK_{i+1}$.

* In `thresholds`, knot coordinates and the requested deficit have units $10^{-12}$. The code checks that the polygonal line lies below $e^{-w}$ using a lower bound for its supporting tangent at zero on the first segment and at the midpoint $t$ for each other segment. At both ends it checks against $(1+t-w)\sum_{i=0}^{19}(-t)^i/i!$ with nonnegative first factor. The omitted tail of the exponential series is positive since $0\le t<2$. The check extends to the whole segment by linearity.

* Bisect the interval from zero to the upward rounded $\pi/2$. The runs of terminal depths in `split_depths` describe a previously found subdivision. The checker starts with the entire interval, divides cells from left to right and requires an empty stack at the end. Every terminal cell is checked. For a cell use its right endpoint as $\theta$, since $A$ increases weakly with angle. At its left endpoint $t$ use the downward rounded value of
$$
 t^2/2+t^4/12+t^6/45+17t^8/2520
$$
as $d$. This is a lower bound for $-\log\cos t$, by successive substitution of lower bounds starting with $\tan t\ge t$ into $(\tan t)'=1+\tan^2 t$, followed by integration. This estimate also applies on the last cell, where only angles below $\pi/2$ are needed. The quick bound is $W\le(L-d)_+\theta/(2\pi)$.

* For a tighter estimate partition $[0,L-d]$ at the knots and knots shifted by $-d$, with further subdivisions given by `div`. On each resulting interval $x=p(w)$ and $q=p(w+d)$ are affine. Replace $B=\sqrt{1-z^2}$, $z=(x+q)/2$, by the upper tangent
$$
 B_+(w)=\frac{1-(r/S)z}{\sqrt{1-(r/S)^2}}
$$
for one integer $|r|<S$ per interval, chosen near its middle value of $Sz$. Then $\Phi(\theta B_+(w),x-q)$ is convex in $w$, so the trapezoid rule is an upper bound.

* At each endpoint `ordinate` returns the floors $v=\lfloor Sx\rfloor$, $f=\lfloor Sq\rfloor$. Round $S^2(x-q)$ down using $S\max(0,v-f-1)$. For $SB_+$ round the following upper bound up to an integer and multiply it by the integer $S\theta$ for the first kernel argument in units of $S^{-2}$,
$$
 \frac{2S^2-r(v+f)+2\max(0,-r)}{2\lfloor\sqrt{S^2-r^2}\rfloor}.
$$
The correction in the numerator handles the sign of $r$. The code applies the kernel interpolation above, using zero whenever the second argument is at least the first. With the integer widths and both endpoints summed, `total` divided by $4aS^3$ bounds $W$ from above, including the trapezoid factor and $1/(2\pi)$.

* The integer `mean` equals $4S^2\mu$. A profile for target node count $k$ and requested deficit $h$ has integer budget $\lfloor 4aS^3(\mu-h)/(k-1)\rfloor$. Subdivision must certify this budget on the entire angle range. The resulting bound $C$ on $W$ is valid for any number of nodes. For a tree with at most $m$ nodes use the largest $\mu-(m-1)C$ over all the profiles.

In `shape_table` a row $(u,N)$ tests $R/r\le u/10000$ against $F\le N-1$. Use $m=N-1$ on the face tree and $m=2N-6$ on the vertex tree, by $V\le2F-4$. The two estimates plus $\Psi(4/N)/(4/N)$ exceed $\log(u/10000)$, giving a contradiction. For logarithms reduce by powers of two to $1\le y\le2$, set $t=(y-1)/(y+1)$ and sum $2\sum_{j=0}^{27}t^{2j+1}/(2j+1)$. The omitted tail is between zero and $2t^{57}/(57(1-t^2))$.

### Asymptotic estimate

For the limit it suffices to use a logarithmic function directly. Take either tree, with at most $k$ nodes and support function $H$. Write $n_i=a_i/|a_i|$, $c_i=n_i\cdot n_{p(i)}>0$ and $y_i=u\cdot n_i$. Each $y_i$ is uniform on $[-1,1]$. Write $I$ for the index attaining $H(u)$. We have $0<y_I\le1$. Ties and poles of the coordinates may be omitted as null sets. For parameters $s>0$ and $b\ge1$ put
$$
 G(y)=-\log y-s\log(b-y).
$$
Then
$$
 -\log H(u)\ge s\log(b-y_0)+G(y_I)
 -\sum_{j\ne0}\left[s\log\frac{b-y_{p(j)}}{b-y_j}+\log c_j\right]_+ .
 \tag{1}
$$
Indeed $|a_I|$ is bounded above by the product of the $c_j$ on the root-to-$I$ path. Use this in $H=|a_I|y_I$ and telescope $s\log(b-y_i)$ on that path. Extending the resulting costs to their positive parts over all edges proves (1).

Write $c=\cos\theta$ for the edge cosine, $a=\sin(\theta/2)$ and $m=\cos(\theta/2)$. The cost vanishes at $c=1$. For $t>0$, the probability of $\log((b-y_{p(j)})/(b-y_j))>2t$ is
$$
 \tfrac12\left(1-\frac{b\sinh t}{\sqrt{\sinh^2t+a^2}}\right)_+ .
$$
Indeed the event is the cap $(e^{2t}n_j-n_{p(j)})\cdot u>b(e^{2t}-1)$, and the formula follows by normalizing its axis. Set
$$
 z=-\frac{\log c}{2s},\quad Z=\operatorname{asinh}\frac{a}{\sqrt{b^2-1}},\quad
 p(t)=\frac{\sinh t}{\sqrt{\sinh^2t+a^2}} .
$$
Use $Z=\infty$ when $b=1$. Integrating the tail gives the mean edge cost
$$
 W=s\int_z^Z(1-bp(t))\,dt
$$
if $z<Z$, and zero otherwise. A primitive of $p$ is $\operatorname{arcosh}(\cosh t/m)$.

Take $b=1$. Then $\mathbb E\log(1-y_0)=\log 2-1$ and the minimum of $G$ is $(1+s)\log(1+s)-s\log s$. The edge cost by the same primitive is
$$
 W=s\log\left(\frac{1+d+\sqrt{(1-d)^2+2d(1-c)}}{2}\right),\qquad d=c^{1/s}.
$$
Indeed $t-\operatorname{arcosh}(\cosh t/m)\to\log m$ as $t\to\infty$. The logarithm has argument at most $1+s/2$. Substituting that upper bound into the quadratic with the displayed larger root, it suffices to show
$$
 s(1+s/2)\ge c^{1/s}(1+s-c),
$$
whose right side is largest at $c=1$. Thus
$$
 \mathbb E[-\log H]\ge s\log(2/s)-(k-1)s^2/2 .
$$
For bounded $k$ one can fix $s$ sufficiently small and obtain a positive bound, so $F$ must tend to infinity as $R/r\to1$. Use $s=(\log k)/k$ separately for $k=F,2F-4$. This gives $\log(R/r)\ge(3/4+o(1))\log^2(F)/F$. Since $\varepsilon\ge\log(R/r)$, eventually $F\ge1/\varepsilon$, proving the displayed liminf.

## Reflections and the section through the two equilibria

A **mirror plane requires at least fifteen faces**. Moreover, in any hypothetical thirteen-face solid, every central section containing both the closest point of the stable face and the unstable vertex has **at least two local radial minima**. These assertions are about the homogeneous solid, with no requirement on the centroid of a section.

The proof uses the following section results. In any plane through the volume centroid of any convex polyhedron, if the radial distance from that centroid has just one local minimum, then

1. the section has at least thirteen sides, and
2. at exactly thirteen sides the ratio of largest to smallest radial distance is strictly less than $\sqrt{73}/3$.

The first result is from [#300179](https://github.com/lefttosolve2/open-math-agents/pull/300179). The computation below rechecks it, and proves the second with an additional estimate at **both ends** of each monotone arc. The second assertion about a thirteen-face solid follows since every such central section has at most thirteen sides, contains the two extrema, and the whole solid must have $R/r>3.17$ by the covering and moment argument.

### A mirror requires at least two exchanged pairs of facets

Place the centroid at the origin. A mirror fixes the unique stable face, its foot, and the unique unstable vertex $U$. In the mirror plane the orthogonal projection of the solid is its section $Q$, by convexity and reflection. A facet invariant under reflection has normal in the mirror plane, since the reflected outward normal must be the same. Write $k$ for the number of such facets and $j$ for the number of exchanged pairs. The section has at most $k+j$ sides. A local radial minimum in the section lies in the interior of a side, as shown below. This side is either the intersection with an invariant facet or a ridge where two exchanged facets meet. In the first case its interior foot is stable in the solid. In the second it is a saddle, since the outward section normal is a positive multiple of the sum of the two reflected unit normals. In fact at an interior point of a side, any active plane contains the whole side, and the active planes form a reflection-invariant set. There are at most two such facets. No two distinct invariant facets can give the same support line. This also handles possible coincidences at the vertices of the section. Thus the section has one local radial minimum, and $k+j\ge13$.

Boundedness requires $j>0$. Suppose $j=1$. The exchanged pair must have a nonzero component of its normal in the mirror plane. Otherwise the solid is a prism with no vertex on that plane. Use orthogonal coordinates $(x,y,z)$ with common length unit chosen so that the pair is
$$
 |z|\le h(1-x),\qquad h>0.
$$
All other constraints involve only $x,y$. The section is a convex polygon $Q$ containing the origin in its interior. Since the only vertices fixed by reflection are on $x=1$, the maximum $U$ is there. The foot on the upper facet plane projects to
$$
 C=(h^2/(1+h^2),0).
$$
This point is outside $Q$. Otherwise the foot would belong to the facet, in violation of either uniqueness of the stable facet or nondegeneracy. Write $(\delta,0)$ for the right endpoint of the section on the $x$-axis, so $0<\delta<C_x<1$. Choose the sign of $y$ so that $U_y>0$. Every point of $Q$ with $x>\delta$ then has $y>0$.

On $\partial Q$ consider
$$
 q(x,y)=x^2+y^2+h^2(1-x)^2.
$$
It is squared distance in space to the upper surface point. Each local maximum on the polygon boundary lifts to an unstable vertex. Indeed $q$ is strictly convex, so any such maximum is at a vertex and its two outgoing derivatives are strictly negative. At a lifted vertex with $x<1$ the only additional incident edge is vertical downwards, with strictly negative derivative of squared distance. At $x=1$ the outgoing edges lift the boundary edges on one or both surfaces, with the same derivatives because $z=0$. Equivalently, every other upper surface point has negative directional derivative from the vertex, by the planar tangent cone and the affine upper surface. Lowering its height only decreases the scalar product with the lifted vertex. Thus $q$ has just one local maximum on the boundary, at $U$. There are finitely many local extrema and no constant pieces. Hence there is just one local minimum and $q$ increases strictly along both boundary paths from it to $U$.

Completing the square gives $q=\mathrm{const}+(1+h^2)(x-C_x)^2+y^2$. Its minimum on $Q$ occurs on the boundary, at $x\ge\delta$ by comparison to $(\delta,0)$, and on the lower boundary in $y$ at that abscissa. At $x=1$ the point $U$ must be the upper endpoint since all ordinates there are positive and $U$ maximizes distance. For each interior abscissa $x<\delta$, the lower endpoint $l(x)$ of the vertical slice in $Q$ therefore occurs before the upper endpoint $u(x)$ on the path from the minimum via the leftmost support to $U$. Thus $u(x)^2>l(x)^2$. For $\delta<x<1$ this also holds by positivity. Consequently the solid has strictly positive first moment
$$
 \int h(1-x)\big(u(x)^2-l(x)^2\big)\,dx
$$
in $y$, contradicting the centroid. This excludes one exchanged pair for **any** number of facets. Now $F=k+2j\ge13+2$ as claimed.

Together with the rotation estimates, this excludes every nonidentity Euclidean symmetry at thirteen or fourteen faces. An isometry of a bounded solid fixes the centroid, and here also the nonzero position of the unique unstable vertex. Its orthogonal action on the perpendicular plane is a rotation or reflection.

### Two monotone arcs in a central section

The argument here adapts the angular transfer in #300179. Use the inequality proved under “A section inequality” in the inherited notes below, from [#273321](https://github.com/lefttosolve2/open-math-agents/pull/273321). Polar integration of the opposite squared heights gives
$$
 \int_{-\pi}^{\pi} f(t)\rho(t)^4\,dt\ge0,\qquad
 f(t)=\begin{cases}8\sin^2t&t\le0,\\-\sin^2t&t\ge0.\end{cases}
$$
This holds for every choice of angular origin and orientation.

A vertex cannot be a local minimum of the radial function $\rho$. Its reciprocal is a maximum of normalized linear side forms on the unit circle. At a local maximum of this envelope every active form must itself have a local maximum. Two distinct forms cannot have that same positive maximum in that direction. There are finitely many extrema and no constant arcs. A unique minimum is therefore the foot inside a side, and there is a unique maximum at a vertex. Scale the minimum radius to one. The two increasing arcs from minimum to maximum have $m,n$ straight pieces, where $m+n$ is the number of sides plus one because just the side of the minimum is split.

Let the first arc have length $\alpha$ in angle. We choose the dividing line for the signed squared height with the minimum in the positive half and the maximum in the negative half, allowing equality on the line. In the parameter increasing along the arc, start at $-a$ and finish at $b$, where $a+b=\alpha$ and $0\le a,b\le\pi$. The other arc in its own increasing parameter runs from $-(\pi-a)$ to $\pi-b$, with the same weight $f$. It suffices to find a choice for which both arc contributions are negative.

On a piece starting at $s$ the radius is proportional to $\sec(v-\theta)$ with $0\le s-\theta\le v-\theta<\pi/2$. Thus $(\log\rho)'\ge\tan(v-s)$. On the first piece $\rho(v)=\sec(v+a)$ exactly, and the supporting line gives $\rho(v)\le\sec(v+a)$ wherever $0\le v+a<\pi/2$. Define
$$
 C(x)=\cos^4 x,\qquad
 K(s,t;h)=C(t-s)h+\int_s^t f(v)\frac{C(t-s)}{C(v-s)}\,dv.
$$
The limit for a step of length $\pi/2$ is zero, by integrating $\sec^4$. On the first part of the arc take a cut at $c$ with $-a\le c\le0$ and $c+a<\pi/2$. Charge an upper bound for the integral up to the cut,
$$
 \lambda=\int_{-a}^c f(v)\sec^4(v+a)\,dv=K(-a,c;0)/C(c+a).
$$
The checker uses only $0\le\lambda\le12$. For $c\le t\le\pi$ put
$$
 H_1(t)=
 \begin{cases}
 \max(0,K(-a,t;-\lambda))&t+a\le\pi/2,\\
 0&\text{otherwise},
 \end{cases}
 \qquad
 H_j(t)=\max_{\max(c,t-\pi/2)\le s\le t} K(s,t;H_{j-1}(s))\quad(j\ge2).
$$
They are continuous by compactness, the continuous limits and continuously varying domains. Zero length steps give $H_j\ge H_{j-1}\ge0$.

For a prefix using at most $j$ pieces and ending at $t\ge c$, an upper bound on
$$
 \frac{\int_{-a}^t f(v)\rho(v)^4\,dv-\lambda}{\rho(t)^4}
$$
is $H_j(t)$. For the first piece this follows from equality for the radius. If the quotient is positive, integrate back along its last piece as far as the start of that piece, the cut, or its last zero, whichever is reached first. At a start after the cut use the previous bound, and at a zero or the cut use nonnegativity of the previous bound. On this interval its derivative is $f$ minus four times the logarithmic radial derivative times the quotient. Comparison with $K$ gives the result even when the last piece started before the cut. For a nonpositive quotient the assertion holds immediately.

For $0\le t<d\le b$, a strict comparison
$$
 H_m(t)<\int_t^d\sin^2v\,dv
$$
shows that the signed contribution up through $d$ is strictly less than $\lambda$, since $\rho$ is nondecreasing. This suffices when $\lambda=0$. For $a=0$ the whole contribution is already strictly negative for every positive arc length.

### Recovering the initial charge at the maximum

Now assume the maximum radius is at least $\sqrt{1+T^2}$ with $T=8/3$, and set $\beta=\arctan T$. The convex hull of the unit disk and the point at distance $\sec\beta$ in the maximum direction belongs to the section. The tangent segment to the disk gives
$$
 \rho(b-u)\ge\sec(\beta-u),\qquad 0\le u\le\beta
$$
on the arc. On an interval $b_0\le b\le b_1$ use $h=b_0-d$ with $0<h\le\beta$. The remaining loss dominates
$$
 J(b,h)=\int_0^h\sin^2(b-u)\sec^4(\beta-u)\,du.
$$
Check $J>\lambda$ at $b_0$ and $b_1$. These suffice because the integral is a constant minus a positive multiple of $\cos(2(b-\xi))$ with $\xi\in[0,h]$. Indeed the positively weighted directions at angles $2u$ are in a sector of width $2h<\pi$. No strict minimum is possible inside $[h,\pi]$. The verifier may subdivide the $b$ interval into grid cells, using the same $d$ with the respective new $b_0,b_1$. In each case the final charge is fully recovered.

### Continuous interpolation

The transfer coefficients and second derivative calculation are adapted from #300179. We include the details since the first step now has a prescribed origin and a potentially **negative** incoming value. Consider at fixed destination $t$ the function of $s$ maximized to get $H_j(t)$ for $j\ge2$. A lower bound $-115$ on the second derivative of smooth lower supports at interior contact points gives an interpolation allowance of $115\Delta^2/8$ on a cell of width $\Delta$. Indeed adding $(115+\epsilon)s^2/2$ gives a function lying below all its chords, since a positive interior maximum above a chord would contradict the positive second derivative of the touching lower support there. Let $\epsilon$ decrease to zero.

Write $H=H_{j-1}(s)$, $y=\tan(t-s)$, $D=(1+y^2)^{-2}$. Dropping the damping on positive contributions gives $0\le H\le4\pi<13$. If $H>0$, take the last nonzero step of an attaining history. Keep its origin $r$ and earlier history fixed while varying $s$, retaining zero length padding. The step has $0<s-r<\pi/2$ and gives a local lower support with derivatives $f(s)-4xH$ and $f'(s)-4xf(s)+(12x^2-4)H$, where $x=\tan(s-r)$. This also works for the special first step on its positive branch. Differentiating the next transfer twice gives
$$
 D\big[(12x^2-32xy+12y^2-8)H-4xf(s)+I\big],\qquad
 I=\int_0^y (12y^2-32yz+20z^2)(1+z^2) f(s+\arctan z)\,dz.
$$
If $H=0$, use the constant zero lower support for the previous value. The expression then becomes $D[-8yf(s)-f'(s)+I]$.

A nonnegative primitive of the kernel multiplying $f$ is
$$
 G(z)=12y^2z-16yz^2+20z^3/3+4z^3(y-z)^2.
$$
The first three terms together are nonnegative by the discriminant. We have $G(y)=8y^3/3$. In the integral of $G(z)/(1+z^2)$ bound the first three terms by themselves, giving $7y^4/3$, and the last by $4z(y-z)^2$, giving $y^4/3$. Integration by parts with $-1\le f\le8$ and $|f'|\le8$ gives $I\ge-8y^3/3-64y^4/3$. Since $Dy,Dy^3\le3\sqrt3/16<13/40$, this gives $DI\ge-23$ and suffices when $H=0$.

For $H>0$ use
$$
 12x^2-32xy+12y^2-8\ge4x^2-20y^2-8.
$$
At $1\le H\le13$ the negative of the second derivative is at most
$$
 1+D\big[(8+20y^2)H+64/H+64y^4/3\big].
$$
The bracket is convex in $H$. At $H=1$ it is at most $114(1+y^2)^2$ by coefficient comparison. At $H=13$ the difference between $114(1+y^2)^2$ and the bracket is $66/13-32y^2+(278/3)y^4>0$.

For $0<H\le1$ and either $x\le2$ or $f(s)\le0$, the same square bound works with $4x^2H-4xf(s)\ge-64$ and $D(8+20y^2)\le9$. It remains to check $x>2$ and $r<s<0$. Let $v$ be the incoming value on the previous step, so $-12\le v\le13$. The sine integral formula below, with $\sin r\sin s\ge0$, yields
$$
 H\ge\frac{v}{(1+x^2)^2}+\frac{x f(s)}{3(1+x^2)}.
$$
Hence $12x^2H-4xf(s)\ge-16+3\min(0,v)$, using $x/(1+x^2)\le1/2$ and $x^2/(1+x^2)^2\le1/4$. Also
$$
 xH\le \max(v,0)\frac{x}{(1+x^2)^2}
       +8\frac{x^2+x^4/3}{(1+x^2)^2}
 \le \max(v,0)/8+3
$$
by integrating $\sec^4$. If $v<0$, the negative of the second derivative is at most $52+32(13/40)3+8+23<115$. For $v\ge0$ the bound is $16+32(13/40)(3+13/8)+8+23<115$. This justifies the allowance also after the modified first step.

### Exact computation of the two covers

The grid in `section_tables` consists of integer rays in (sine, cosine) order on $[-\pi,\pi]$ with $p$ steps on each half-quadrant. Angular spacings are at most $1/p$, and quarter-turns preserve the grid wherever defined. For $\ell=t-s$,
$$
 \int_s^t \sin^2 v\frac{C(\ell)}{C(v-s)}\,dv=
 \frac{\sin\ell\cos\ell}3
 \left[(\sin s\cos\ell)^2+\sin s\cos\ell\sin t+\sin^2t\right].
$$
This follows by substituting $\tan(v-s)$. Apply the appropriate multiplier and split at zero for a crossing step. The resulting coefficients are rational. For the final loss, write $b$ as the direction $(w,x)$ and $\tan h=z/q$, $q>0$. With $Z=wq-xz$ and $Y=w(q+Tz)$,
$$
 J(b,h)=\frac{z(1+T^2)^2(Z^2+ZY+Y^2)}{3(w^2+x^2)(q+Tz)^3},
$$
using $\tan u/(1+T\tan u)$ as variable.

All stored transfer upper bounds round up at scale $L=10^{11}$. Round $\lambda$ down in the first step and up in the final test. The first step needs no interpolation. At later steps the endpoints of the allowed origin range are grid points. Maximize the rational transfers of the preceding upper values on that grid, round up and add $\lceil115L/(8p^2)\rceil$ units. The rightmost winning origin cannot move backward. Indeed if an earlier origin were to beat a later origin at a later destination, it would be nonnegative there by the zero length choice, and stay nonnegative going back on the overlap by the single sign change of $f$. Once the later origin had at least that value, its smaller damping would preserve this comparison to the later destination. The tie rule and the moving domain endpoints thus allow divide and conquer.

Use a prefix sum of cellwise lower integrals for $\sin^2$, flooring each at scale $L$. For consecutive directions $(u,v),(w,x)$ of squared lengths $S,T'$ put $z=(vw-ux)/(uw+vx)$. The cell integral equals $(\arctan z+uv/S-wx/T')/2$. Use $\arctan z\ge z-z^3/3$. The prefix is nondecreasing. The first strict crossing of the minimum of the prefix plus the rounded upper transfer at nonnegative grid points gives $d$. For $a=0$ use $d=0$ directly.

For each pair count the certificate gives rows of five grid indices for $a,b_0,b_1$ and the two advances to the cuts. The complementary arc uses $\pi-a$ and $[\pi-b_1,\pi-b_0]$. Check that the closed intervals $[a+b_0,a+b_1]$ cover $[0,2\pi]$, comparing direction sums by exact dot and cross products, with the half-turn recorded separately. The actual arcs have positive length. For at most twelve sides, pad the piece counts to total thirteen, use $p=210$ and zero advances, with no maximum radius hypothesis. For thirteen sides use total fourteen, $p=144$ and the terminal test with $T=8/3$. The shorter arc by piece count may always be named first. The two checks use 171 and 132 intervals respectively. Either forbidden configuration would make both signed contributions negative for some choice of dividing line, contradicting the section inequality.

## Ruling out a mirror at fifteen faces

Here we strengthen the preceding fifteen-face bound to **sixteen**. In the case $F=15$ one would need $j=2,k=11$, with all thirteen available section lines supporting sides. Again scale the minimum radius to one. Write $D$ for the largest section radius, which is also the largest radius in space by uniqueness and reflection. We have $D<\sqrt{73}/3$.

### A restriction on successive sides

On either monotone arc, the normal angles of successive sides increase strictly when unwrapped in its orientation. Each normal angle is at or before the start of its piece by radial monotonicity. For a side after the first write $s$ for its start, $\theta$ for its normal angle, and $\theta'$ for that of the preceding side. Set
$$
 X=s-\theta',\qquad Y=s-\theta,\qquad 0\le Y<X<\pi/2.
$$
We will use two more properties of **any** thirteen-sided central section with just one radial minimum.

* The direction $\theta$ lies on the preceding piece or at its endpoint. In fact no earlier piece can contain that direction.
* One cannot have both $\tan X\ge39/40$ and $\tan Y\ge7/25$.

For the first, if the side is number $i$ and $\theta$ occurs by the end of piece $i-2$, keep the arc through $\theta$ and treat the rest up through the end of piece $i$ as a single piece for the derivative comparison. Every intervening normal angle is at most $\theta$, so the logarithmic radial derivative on this interval is at least $\tan(v-\theta)$. Its length is less than $\pi/2$. This saves at least one piece and retains the exact first step, which can be a prefix of the original first step. The check for a total of thirteen pieces already rules this out. The calculation for the second property is given below.

### Consequences for the heights of the two pairs

For either exchanged pair the inequality is
$$
 B\cdot p+h|z|\le1,\qquad p=(x,y),\quad b=|B|,\quad n=B/b,\quad h>0.
$$
Since its projected side is present, $b\ge 1/D>7/20$. It is a nonminimum side, since the minimum foot lies inside a fixed facet. Let $b'$ be the length of the normalized planar form for the preceding side, so $b'\le1$. The first property gives $1/\rho(n)=b'\cos(X-Y)$. By evaluating the two forms at their intersection one has $b=b'\cos X/\cos Y$. Put
$$
 M=b(1/\rho(n)-b)
   =b'^2 \tan Y\cos X(\sin X-\tan Y\cos X).
$$
We claim $M<(7/20)^2$. Indeed, maximizing the quadratic gives $M\le \sin^2 X/4$. For fixed $Y$, expanding $\sin X\cos X-\tan Y\cos^2 X$ in the double angle gives
$$
 M\le \tfrac12\tan Y(\sec Y-\tan Y)=\frac{\sin Y}{2(1+\sin Y)}.
$$
If $M\ge(7/20)^2$, these would give $\sin X\ge7/10$ and $\sin Y\ge49/151$, implying both forbidden tangent bounds.

The upper plane has foot $(B,h)/(b^2+h^2)$. It must violate some other inequality strictly. If a fixed one is violated, $h^2<M$. If an upper plane of the other pair with coefficients $(B_2,h_2)$ is violated, then
$$
 B\cdot B_2+h h_2>b^2+h^2,\qquad M>h(h-h_2).
$$
A lower plane violation implies the corresponding upper violation. The first strict inequality also implies that the second pair has strictly larger normal length in space. Its own upper foot must then violate a fixed plane, hence $h_2<7/20$.

Choose the pair with largest $h$. The vertical axis meets the surface at $1/h$, so $h\ge 1/D>7/20$. It must be the second case. Thus $B\cdot B_2>b^2$. Over $p=-n$, which belongs to the unit disk in the section, the more restrictive height is $(1+b)/h$. This follows from $-B_2\cdot p>b$ and $h_2<h$. Using $1+(1+b)^2/h^2\le D^2<73/9$ gives
$$
 h>\tfrac38(1+b),\qquad h(h-7/20)<M<(7/20)^2.
$$
In particular $h<567/1000$ by substitution in the increasing quadratic and $b<512/1000$.

For clarity we finish the remaining angular estimates with rational slack. Let
$$
 L(b)=\tfrac38(1+b)\left(\tfrac38(1+b)-\tfrac7{20}\right),\qquad g(b)=L(b)/b.
$$
Then $M>L(b)$, and $g$ increases for $b\ge7/20$ by differentiation. Since $L(b)/b^2$ decreases there and exceeds $1/3$ at $512/1000$,
$$
 \tan^2(X/2)\ \ge\ \tan Y\tan(X-Y)=\frac{M}{M+b^2}>\frac14.
$$
The inequality follows by maximizing the product for fixed sum $X<\pi/2$. This is more than enough for $\tan X\ge39/40$.

The identities for $M$ give $\cos(X-Y)=(b+M/b)/b'$ and $\tan Y=M/(bb'\sin(X-Y))$. Hence
$$
 \tan Y>\frac{g(b)}{\sqrt{1-(b+g(b))^2}}.
$$
Inserting $b=7/20$ on the increasing right hand side gives more than $27/100$. The radius at the start of this side is $1/(b\cos Y)\le D$, so $b>3\sqrt{1+(27/100)^2}/\sqrt{73}>363/1000$. Inserting $363/1000$ gives more than $7/25$. These comparisons use only squared positive numbers. This gives the forbidden simultaneous tangent bounds in the second case as well.

### Certification of the restriction on successive sides

We specify the extra calculation used in the second property. Use the preceding arc transfers with $\lambda=0$ and the same exact first piece. Name the arc having the supposed transition first. It may now have **any** piece count $m$ from 2 to 13, with $14-m$ on the other arc. Put $\gamma=\arctan(39/40)$ and $\beta=\arctan(7/25)$. Write $\tau=\tan\beta$. The preceding side has normal direction $r=s-X$. As in the argument saving a piece, the prefix through $r$ uses at most $i-2$ pieces. From $r$ to $s$ the derivative comparison applies with origin $r$, even if $r$ is before the start of the preceding side. Here $s-r\ge\gamma$. In the next piece the logarithmic radial derivative is at least $\tan(v-s+\beta)$. Use
$$
 K_\beta(s,t;h)=C(t-s+\beta)\left(\frac{h}{C(\beta)}
       +\int_s^t\frac{f(v)}{C(v-s+\beta)}\,dv\right)
$$
up to length $\pi/2-\beta$, with zero limiting value. The comparison only needs nonnegative prefix integrals. Whenever a prefix integral is positive, all earlier ones are nonnegative by the single sign change of $f$.

Define upper bounds $B_j$ for prefixes with a marked transition somewhere in a budget of $j$ pieces, including the possibility that the prefix ends **before** the transition. Take the maximum of the following options.

* Always allow $H_{j-1}(t)$, which covers prefixes before the marked piece.
* For $j>2$ allow any ordinary final transfer $K(s,t;B_{j-1}(s))$.
* For a mark on piece $j$ allow $K_\beta(s,t;W(s))$. Here $s\ge-a+\gamma$. At $j=2$ take $W(s)=H_1(s)$. At $j>2$ take the maximum of zero and $K(r,s;H_{j-2}(r))$ over $r\ge-a$ with $\gamma\le s-r\le\pi/2$.

Thus $B_j$ has the required property by induction, including partial pieces. For the other arc use the ordinary $H_{14-m}$. As before, compare against the undamped loss after any nonnegative test angle $t$ and cover every total arc length. The new options are continuous where defined. When a last step of the marked option first becomes possible, its zero length value is bounded by the first option. This ensures continuity of the maximum. All bounds at the continuous level stay between zero and $4\pi$.

For the grid calculation there are two adjustments to the earlier interpolation proof.

1. For an ordinary final step the lower support for the previous value could itself come from a shifted transfer. Keep its origin and history fixed and put $x=\tan(s-r+\beta)$ in the derivative calculation. Zero length marks can use the first option instead. The derivatives have the same form as before. In the one case needing extra estimates, $x>2$, $0<H\le1$ and $f(s)>0$, the incoming value is nonnegative. Substitution of the tangent in the shifted transfer gives
$$
 H\ge\frac{(x-\tau) f(s)}{3(1+x^2)},\qquad
 xH\le 13(1+\tau^2)^2/8+3.
$$
For the first bound retain just the $\sin^2s$ term of the shifted formula with both endpoints nonpositive. For the second extend the positive integral, bounded by eight times the integral of $\sec^4$, back to zero in its shifted angular coordinate. Thus $12x^2H-4xf(s)\ge-16-32\tau$. Together $16+32\tau+32(13/40)(13(1+\tau^2)^2/8+3)+8+23<115$, retaining the ordinary allowance.

2. To grid the marked option interpolate **first in $s$ with $r$ fixed**, using the nonnegative part of that previous transfer. Here the last transfer has shift $\beta$, while the previous step is ordinary. With $y=\tan(t-s+\beta)$ and $D=(1+y^2)^{-2}$ in the second derivative formula, the terms inside the bracket other than $I$ acquire a summand $4\tau f(s)$ and are multiplied by $(1+\tau^2)^2$. The integral $I$ now starts at $\tau$ and uses $f(s+\arctan z-\beta)$. This follows by differentiating $K_\beta$, including its moving lower limit. Extend $f$ by zero before $-\pi$. Integrating from zero would give the same lower bound $-8y^3/3-64y^4/3$ as before. Removing the part up to $\tau$ costs at most $24(\tau+\tau^3/3)$ after multiplying by $D$, since the absolute quadratic kernel is at most $12y^2$ for $0\le z\le y$ and $Dy^2\le1/4$. The earlier bound $-115$ used that very lower estimate for $I$. Enlarging the magnitude of the negative integral estimate by $(1+\tau^2)^2$ is safe. Thus an allowance with constant
$$
 (1+\tau^2)^2(115+4\tau)+24(\tau+\tau^3/3)<145
$$
suffices. This argument also applies when the previous value is zero by using the constant zero lower support. At the maximum possible length of either step take the continuous limit zero for that transfer, and permit the corresponding nonnegative part to stay zero beyond that length. At a contact with zero the constant zero lower support still works. For a positive previous value use its actual lower support, even if the previous step has reached its required minimum length, since we relax this length when gridding.

Now interpolate in $r$ at those grid values of $s$ by the ordinary allowance. The dependence on the incoming value is monotone. The only possible reduction in $s-r$ during both roundings is at most $2/p$. We allow $s-r\ge\arctan(19/20)$ on the grid, using
$$
 \arctan(39/40)-\arctan(19/20)=\arctan(20/1541)>2/220.
$$
This follows already from the cubic lower series. For $j=2$ only $s$ needs interpolation. Thus all endpoints needed by these interpolations are present. The upper endpoint $s=t$ and the initial arc point are grid points. The other length boundaries at the zero limits can use the extensions just described.

The calculation uses $p=220$. In the first mode with a required long step, use only origins whose angular difference has tangent at least $19/20$ or equals a quarter-turn. Include zero in each maximum. The intervals of allowed grid origins advance monotonically. If every transfer is nonpositive choose the rightmost origin for the divide and conquer rule, also when a zero value occurs at a quarter-turn. No earlier origin could give a strictly positive winning value later as its branch would have been positive on the overlap. Otherwise the same comparison proof as before applies. The shifted case also has smaller damping for a later origin. With $\ell=t-s$ and $\delta=\cos(\ell+\beta)/\cos\beta$, the shifted sine integral is
$$
 \frac{\sin\ell\,\delta}3\big[(\sin s\,\delta)^2+\sin s\,\delta\sin t+\sin^2t\big].
$$
The coefficient of the incoming value is $\delta^4$. For a crossing step the correction to the all-negative multiplier is $-9\delta^4\sin^3s/(3(\cos s+\tau\sin s))$. The denominator here is positive on the open range of crossing steps. The shifted upper values include the rounded interpolation allowance with constant 145. In the test for the undamped loss use twelve equal chord subdivisions per grid cell for its prefix sums and endpoint choices, keeping the transfer destinations on the original grid. The same lower arctangent formula applies on every subcell. The integer calculation checks 456 intervals in the twelve ordered splits. This proves the restriction, completing the mirror bound.

## An upper bound for the ratio of radii

Write $r$ for the least plane distance from the centroid and $R$ for the greatest vertex distance. Here is a bound at the opposite end from the near-sphere argument.

* Every homogeneous mono-monostatic solid in the problem has $R/r<22.8$.
* At most 28 faces implies $R/r<22.5$, at most 18 implies $R/r<22$, and thirteen faces implies $R/r<21.5$.

The simplest version gives $R/r\le27$. The improvements use estimates on parallel sections, a short chord and a volume identity. For background on other shape restrictions for bodies with unique equilibria, see [Lángi, Definition 1 and the discussion of flatness and thinness](https://real.mtak.hu/129753/1/monostable_revised_final.pdf#page=14). The argument here is self-contained.

### Two paths and a diameter bound

Put $G=0$, scale to $r=1$, and write $K=P^\circ$. Thus the unit ball lies inside $P$ and contains $K$. Write $U=Ru$ for the unstable vertex and $e$ for the unit normal of the stable facet. These are the vertices of greatest norm in $P,K$ respectively, with $|u|=|e|=1$. Indeed a greatest-norm vertex strictly maximizes scalar product with itself, and a polar vertex with that property gives a stable foot.

For $A\in P$ and $q\in K$ we have
$$
 -3\le q\cdot A\le1 .
$$
For the lower bound integrate the divergence of $(X-A)(1-q\cdot X)$ over $P$. The outward flux is nonnegative, and the integral equals $(3+q\cdot A)\operatorname{vol}(P)$ by the centroid condition. In particular $-P/3\subseteq P$ and $-K/3\subseteq K$.

In $P$ there is a path of nondecreasing norm from any nonzero point to $U$. First go to a vertex whose dot product with the point is at least the squared norm of the point. Such a choice follows by convex combination. From every vertex except $U$ one can move to another vertex with this inequality strict by nondegeneracy and the unique instability. The construction in $K$ ending at $e$ works in the same way, using a blocker at each other vertex. The squared norm is nondecreasing on each of the segments, and strictly increasing between successive distinct vertices.

Use starting points $-U/3$ and $-e/3$. The two paths have at most $V$ and $F$ steps, and stay at distances at least $R/3$ and $1/3$ from zero. Normalize the points to unit length to get two spherical paths joining antipodal pairs.

**Path observation.** Two continuous paths on the unit sphere, each joining antipodes, have a parallel or antiparallel pair of directions, one on each path. Otherwise project the second path onto the oriented plane perpendicular to a point moving along the first. The projection avoids zero. Its total signed angle change is an odd multiple of $\pi$, locally constant by continuity. For instance, use local continuous orthonormal frames and a finite subdivision of the second path with each individual angular change strictly below $\pi$ in magnitude. At the end of the first path the plane is the same with reversed orientation, a contradiction.

The path observation gives $R/9\le3$, as claimed. We will also use
$$
 \operatorname{diam}(P)\le R+9.
$$
Indeed, if $|A-B|>R+9$ then $A$ and $-B$ both have projection greater than nine on the unit direction of $A-B$. Join $A$ to $B$ through $U$ by two of the paths of increasing norm, one reversed. Then join $B$ to $-A$ by a segment. All points have norm greater than nine, and the absolute value of their dot product with any member of $K$ is at most three, including on the last segment by linear interpolation. After normalization this contradicts the path observation with the path in $K$.

### A start for the path in the solid

The path from $-U/3$ gave a lower bound $R/3$ on the norms along it. We can do better by allowing the starting direction to move. We show there is a unit vector $s$ with
$$
 hR s\in P,\qquad s\cdot u\le-1/2,\qquad h=147/400 .
$$
Let $L$ be the greatest norm in this cone in $P$. Suppose $L\le hR$. Let $B$ be the greatest norm in the central section $u^\perp$. Every point on the negative side has norm at most $B$, since the path from it to $U$ meets the section. In particular $B\ge L\ge R/3$.

Use coordinates $z=u\cdot X/R$ and two transverse coordinates scaled by $B$. Write $y$ for a transverse coordinate chosen to attain $1$ in the central section $S$. On the negative side write $z=-t$. For $t>h/2$, the whole section has norm at most $L$ in the original metric. Indeed a point with greater norm could be joined to $-U/3$, giving a point of norm just larger than $L$ still in the cone, since both heights are strictly below $-h/2$. Consequently $t\le h$, and the unscaled transverse norm for $t>h/2$ is at most
$$
 \sqrt{L^2-R^2t^2}\le B\sqrt{1-(t/h)^2}.
$$

Write the transverse coordinates in a section at $z$ as $(1-z)Y$. Convexity with $U$ implies that the allowed set of $Y$ contains $S$ for $0\le z<1$ and is contained in $S$ for $z<0$. Put $\lambda=9/200$. Integrate the linear form $z+\lambda y$ over the solid in these coordinates. The centroid requires the integral to be zero. On the positive side the cone from $S$ to $U$ contributes per unit area of $S$, at $Y$ of transverse coordinate $v$,
$$
 \int_0^1 (1-z)^2 [z+\lambda(1-z)v]\,dz=1/12+\lambda v/4.
$$
The rest of the section is inside $(1+3z)S$ in the actual scaled transverse coordinates, by joining to $-U/3$. Thus the extra area divided by the area of $S$ is at most $8z(1+z)$. The form is bounded below there by $z-\lambda(1+3z)$. Charging the loss uniformly to $S$ costs at most
$$
 \delta=4\lambda(g^2/3+g^3/6),\qquad g=\lambda/(1-3\lambda)
$$
by integration from zero to $g$.

On the negative side the permitted $Y$ satisfy
$$
 |v|(1+t)\le\begin{cases}
  1 & 0\le t<h/2,\\
  \sqrt{1-(t/h)^2} & h/2\le t\le h.
 \end{cases}
$$
A single exceptional height is immaterial. A lower bound per unit area of $S$ for the whole integral is therefore
$$
 J(v)=1/12+\lambda v/4-\delta-
 \int_{0}^{T(|v|)} (1+t)^2[t-\lambda(1+t)v]_+\,dt ,
$$
where $T$ is the supremum of permitted heights in this test.

Use rays from a point of $S$ with $v=1$. Along each ray with last coordinate $v_0<1$, the area element in the variable $v$ is proportional to $(1-v)\,dv$. The program checks
$$
 \int_{v_0}^{1}2(1-v)J(v)\,dv>0 \qquad(-1\le v_0\le0).
$$
This suffices since $J$ is nondecreasing on $[0,1]$, so the weighted average on any shorter terminal interval there is at least that on $[0,1]$. This proves the integral strictly positive, a contradiction.

Here and below the program is **wide_solid**. On a cell $[i,i+1]/n$ with $n=4096$, evaluate the linear term at the left endpoint and use that same endpoint for $v$ in the integrand. Round $T$ up on a grid of spacing $h/n$ at the smaller endpoint magnitude, using the first failed comparison or $h$. The pointer for the first failure moves only forward as the magnitude decreases. For $b=\lambda i/n$ the primitive before taking the positive part is
$$
 t^2/2+2t^3/3+t^4/4-b((1+t)^4-1)/4.
$$
Subtract its minimum at $\max(0,b/(1-b))$ from its terminal value. This bounds the integral from above even when the minimum comes after the terminal time. Multiply the resulting lower bound for $J$ by the exact cell weight, and round down in units $10^{-13}$. The suffix sums through zero and every negative grid endpoint must be positive. On a partial cell the constant lower bound with its positive weight gives a minimum at an endpoint, completing the test.

### A start for the path in the polar

Now let $c$ be the greatest norm in $K$ among directions making an angle of cosine at least $1/4$ with $-e$. We have $c\ge1/3$. Assume $c\le c_*=683/2000$. Every $q\in K$ with $-e\cdot q>c/4$ has norm at most $c$, by joining to $-e/3$ as in the previous argument. In particular $-e/c\in P$. Write $b$ for the reciprocal of the largest length of any transverse projection of a point in $K$, now transverse to $e$. The ascent path from a point attaining $c$ to $e$ meets $e^\perp$, so $b\le1/c$.

Use $z=-c\,e\cdot X$ and divide the transverse coordinates by $b$. The central section $S$ of $P$ in these coordinates contains the unit disk and has a transverse coordinate $y$ with maximum $1$, by the definition of $b$. Its minimum is at least $-3$ by the centroid inequality. Write $\mu$ for the average of $y$ in $S$. Again use the cone with sections $(1-z)S$, now for $-c\le z\le1$. The true sections of $P$ are contained in the reference sections for $z<0$ and contain them on $[0,1]$ by convexity with $-e/c$. There may also be material at $z>1$.

Divide all volume integrals by the area of $S$. In the reference cone the integral of $z$ is
$$
 -D(c)=1/12-c^2/2-2c^3/3-c^4/4
$$
and that of $y$ is $\mu(1+c)^4/4$. Thus the total gain in the integral of $z$ from all deviations is exactly $D(c)$. We first bound $\mu$ from below. Put $\lambda=7/200$, $t=\lambda/(1-3\lambda)$. For the form $z-\lambda y$, on the positive side join points to the stable foot $e$ at $z=-c$. The scaled transverse coordinates belong to $(1+z/c)S$. The extra material therefore has nonnegative integrand for $z\ge t$. Up to $t$, extra area relative to $S$ is at most $8z(1+z)$ and the form is at least $z-\lambda(1+3z)$. The loss is at most $8(1+t)\lambda t^2/6$. On the negative side at $z=-v$ the missing area relative to $S$ is at most
$$
 (1+v)^2-(1-v/c)^2\le 8v
$$
by convexity with $e$. The lost integrand is at most $-v+3\lambda(1+v)$, positive only up to $3t$. This loss is at most $36\lambda t^2$. The actual integral is zero, so
$$
 \mu\ge -G,\qquad
 G=\frac{D(c_*)+36\lambda t^2+8(1+t)\lambda t^2/6}{\lambda(4/3)^4/4}.
$$

Now divide the transverse coordinates at $0<z<1$ by $1-z$ as well. In these coordinates the section contains both $S$ and the disk of radius
$$
 w=\min\left(\frac{1-z/4}{1-z},\sqrt{\frac{1+z}{1-z}}\right).
$$
Indeed, for $-e\cdot q\le c/4$ the two terms in $q\cdot X$ are bounded above by $z/4$ and $1-z/4$ on this disk. All remaining $q\in K$ have norm at most $c$, and the second radius ensures $|X|\le1/c$ since $b\le1/c$.

Take the hull of $S$ with the point at $y=w$ on the disk. Its excess area over $S$, divided by the area of $S$, is at least
$$
 \frac{4(w-1)^2}{9(1+G)(2w-1+G)}.
$$
To see this, integrate along rays from that point, using distance $d=w-y$ in the $y$ coordinate. For a ray through $S$ the area element is proportional to $d\,dd$. Let the interval in $S$ run from $a$ to $sa$ where $a\ge w-1$ and $s>1$. The ratio of excess to original area on that ray is $1/(s^2-1)$, and the mean $\bar d$ on the original portion satisfies
$$
 \frac{3\bar d}{2(w-1)}\ge\frac{s^3-1}{s^2-1}=s+\frac1{s+1}.
$$
The square of the right side is at least $s^2+5/4$. Thus the ratio is at least
$$
 \frac{4}{9}\left((\bar d/(w-1))^2-1\right)^{-1}.
$$
This function of $\bar d$ is convex and decreasing for $\bar d>w-1$. Average with the original area weights, using Jensen's inequality and $w-\mu\le w+G$ to get the claimed result.

Integrate this lower bound against $z(1-z)^2$ from zero to one. The result exceeds $D(c_*)$, contradicting the available gain. The code checks this on 2,048 equal cells, using the left endpoint for $z$ and the increasing function $w$, and the right endpoint for $(1-z)^2$. The excess bound is increasing in $w$. The square root and cell contributions are rounded down with integer arithmetic in units $10^{-13}$. We have proved $c>c_*$.

### Obtaining a chord at a contact

Assume $R\ge21.5$. Start the path in $P$ at $Xs$, $X=hR$, and let $p$ be its normalization, going from $s$ to $u$. Put
$$
 (\sin\alpha,\cos\alpha)=(132,475)/493.
$$
We will use directions of short chords along $p$. More precisely we take the directions of sums $p(t)+p(v)$ for $0\le t\le v\le1$ with $p(t)\cdot p(v)=\cos(2\alpha)$. There are continuous paths of such directions with arbitrarily small errors in the angle, starting within $\alpha+o(1)$ of $s$ and finishing within $\alpha+o(1)$ of $u$.

Indeed triangulate the parameter triangle with mesh tending to zero. Interpolate the dot product linearly on each triangle. Take a level tending to $\cos(2\alpha)$, strictly between $s\cdot u$ and one, avoiding vertex values. The level misses the diagonal and cuts each other boundary side an odd number of times. Its segments continue in pairs across interior edges. Some component must therefore join the two sides. Normalize the sums of the two unit vectors along that component. By uniform continuity they are nonzero for fine meshes, and each summand makes angle $\alpha+o(1)$ with this new path.

Append short great-circle arcs from $-u$ to $s$, from $s$ to the start, and from the finish to $u$. In $K$ take a path of increasing norm starting at $Y_0w$, $w$ unit, $w\cdot e\le-1/4$, with either
* $Y_0=c_*$ as just proved, or
* $Y_0=1/3$ and $w=-e$.

Normalize it and prepend the short arc from $-e$ to $w$. Use the path observation, then let the mesh go to zero, passing to a subsequence of the contact parameters. Let $m,n$ be the resulting parallel or antiparallel unit vectors, with $m$ on the first path.

Here are the details excluding limiting contacts on the connecting arcs. A point on a short arc of length at most $\pi/2$ is a nonnegative linear combination of the endpoints with sum of coefficients between $1$ and $\sqrt2$, by taking norms. For any direction $n$ on the second path, including its initial arc,
$$
 n\cdot u\le3\sqrt2/R<0.21,\qquad
 n\cdot(-u)\le9\sqrt2/R<0.6,\qquad
 n\cdot s\le3\sqrt2/X<0.6 .
$$
These follow from the dot product bounds on $P,K$ applied to actual points, and also to $-e$ by changing sign. For $m$ on the arc $-u$ to $s$, one endpoint has dot product at least $1/\sqrt2$ with $m$, excluding $n=m$. Also $m\cdot u\le-1/2$, excluding $n=-m$. Within angle $\alpha$ of $s$ we have $m\cdot s\ge\cos\alpha$ and $m\cdot u\le-\cos\alpha/2+\sin\alpha<-0.21$, again excluding both signs. The cap about $u$ is immediately excluded.

Thus $m$ is the direction of a chord midpoint. We have
$$
 C\pm H\in P,\qquad C=X\cos\alpha\,m,\qquad H\perp C,\qquad |H|=X\sin\alpha
$$
by rescaling both points on the path to length $X$. If $n$ is on the initial arc of the second path, $n\cdot e\le-1/4$ whereas $m\cdot e\le1/(X\cos\alpha)<1/4$, excluding opposite signs. Also the dot products of $m$ with $-e$ and $w$ are at most $3/(X\cos\alpha)<1/\sqrt2$, excluding equal signs. So $n$ is the direction of an actual point of $K$ of norm at least $Y_0$. Equal signs would give dot product with $C$ greater than one. This proves $n=-m$.

### Using the number of facets

For unrestricted face count take $Y=c_*$, so $q=Yn\in K$. For $F\le f$, use instead the path from $-e/3$. Its angular travel to $n$ is at least $\omega=1.43$ since
$$
 (-e)\cdot n=e\cdot m\le 1/(X\cos\alpha)<\cos\omega .
$$
The last comparison uses the lower Taylor sum through degree six. Each step, including a partial final step, with angle $v$ multiplies the radius by at least $\sec v$, by the initial derivative condition. Since $-\log\cos v\ge v^2/2$, if at most $j$ steps precede and include the contact then Cauchy's inequality bounds the radius there below by
$$
 y(j)=\frac13(1+a+a^2/2),\qquad a=\omega^2/(2j).
$$
Initially $j=f$ works.

We show the contact cannot be on the very last segment to $e$. For $q_1,q_2\in K$ with $q_1\cdot C=q_2\cdot C=-d$, put $k=(q_1-q_2)/2$. Then
$$
 |k|\le 3-d .
$$
In the divergence identity at $C$ with $(q_1+q_2)/2$, bound the weight $1-(q_1+q_2)\cdot X/2$ below by $|k\cdot X|$. The resulting flux divided by volume is four times the average of $|k\cdot X|$, since $k\cdot C=0$. One may split along the zero plane. This flux is unchanged on replacing $C$ by zero. For $k\ne0$, bound $X\cdot\nu$ below by $1\ge|\nu\cdot k|/|k|$ on the boundary with outward unit normal $\nu$. Project along $k$. The sum of the two absolute endpoint values on a chord is at least its length times $|k|$. Integration proves the bound, since the absolute cosine is the area factor of the projection. Lines hitting edges have measure zero.

On that last segment the dot product $n\cdot e$ must be at least the radius at contact. This follows by nondecreasing squared norm on the line segment towards $e$. Use $q_1=y(f)n$ and $q_2=y(f)e/(n\cdot e)$, so both belong to $K$ and $d=X\cos\alpha\, y(f)$. Since $|q_2|\ge d/3$ and $q_1$ is its projection on the line of $n$, this would imply
$$
 d^2/9-y(f)^2\le4(3-d)^2.
$$
For each finite row in the code the reverse strict inequality already holds at the proposed threshold for $R$. The left side increases and the right side decreases up to $d=3$, beyond which the centroid inequality fails. Hence we can take $Y=y(f-1)$ and again $q=Yn\in K$.

### Projecting along the chord

Write $d=X\cos\alpha\,Y$, $a=d/(1+d)$, $b=4a/3$ and $k=2X\sin\alpha/(R+9)$. Project the solid orthogonally along $H$. In that plane take polar coordinates from $C$. On each ray let $t\in[0,1]$ be distance as a fraction of distance to the far boundary. Rays of zero extent contribute nothing. Write $l(t)$ for the length of the chord parallel to $H$ divided by $R+9$. By convexity and the diameter bound this is concave, at most one, with $l(0)\ge k$. All points of that chord satisfy
$$
 q\cdot X'\le -d+(1+d)t,
$$
since $q\perp H$ and the endpoint in the projection has dot product at most one. Necessarily $d\le3$, so $b\le1$.

The integral of $q\cdot X'$ over the solid would be strictly negative if every ray of positive extent satisfied
$$
 \int_0^1 t(t-a)l(t)\,dt<0.
$$
Here the factor $t$ is from the planar area element. On $[0,b]$ the integral is at most that for constant $l=k$. Indeed $(l(t)-k)/t$ is nonincreasing by concavity, and $t^2(t-a)$ has integral zero there with the negative part first. Compare with the value at $a$. On $[b,1]$ use $l\le1$. The upper bound for the displayed integral is therefore
$$
 \frac13-\frac a2+\frac{(1-k)b^3}{24}.
$$
It is strictly negative in all four cases, checked at the proposed thresholds. As $R$ increases, $a$ and $k$ increase, and the bound decreases since $b\le1$. The contradiction with the centroid proves all four strict radius bounds.

# Provenance and proof of the unconditional lower endpoint

The remainder is adapted from Apache-2.0 contributions to this repository. Historical first-person statements and credit lines have their original meaning. This submission combines the following material.

* The main source for the code through the accelerated arm checks and for the shared classifier is [ilyaVozniy #300179](https://github.com/lefttosolve2/open-math-agents/pull/300179) at `2e16d3e226e069e6664f6099ffb658cf5ee5dba5`. Its earlier sources include [#298245](https://github.com/lefttosolve2/open-math-agents/pull/298245) at `0f44dd6509b6271673bcdafa22bd6456d3c34f64`.
* The twelve-label path routines and most of the explanation are from [#329611](https://github.com/lefttosolve2/open-math-agents/pull/329611) at `c2bffe20f3f351b00e83fd826ae261e8cb7bf03c`, retaining [rongou #296967](https://github.com/lefttosolve2/open-math-agents/pull/296967) at `e5b3296d4986e6a4150ae6ee5fe62ec9d06252a5`. The shared-classifier explanation, extra-leaf bounds and implementation details for the accelerated replay come from #300179.
* The path replay caches repeated upper bounds with identical integer arguments and uses direct comparisons for the running maxima in the pair loop. In `Sharp.values`, if the running maximum over bins is already as large as the ordinary upper bound, the remaining bins may be skipped. In that case the code keeps the ordinary bound and caches no extra bound. In 7,975 boxes selected for extra multiplier bounds, an additional bit mask chooses which rows of the template to try. These choices were made by recording the rows contributing to upper envelopes in a trial run. Only the direct bounds from those rows are added in `Extended.lower`. Each is checked from scratch, and the proof uses only their validity, never the completeness of the list. Omitting a lower bound can only weaken the resulting estimate. Records 53 through 55 use newly chosen subdivision counts for the same polygon estimates. With a byte at least two, subtract two, use the low four bits for the width choice as before and the high bits as a zero-based index into the sixteen positive counts in `dualbound`. These choices change the tightness of a bound. Every polygon, active interval test and final inequality is recomputed. The code computes a few fixed powers once and rewrites several ceilings in the diameter calculation as integer floors with a known positive denominator. The run uses the full twelve-label checks, omits unrelated higher-order tests and prior constructions, and returns all thirteen-label trees surviving the original shared test for use by `radius_test`. It uses the default value of the optional siblings flag for those trees. It does not import any judgment about whether the earlier submissions should be accepted.

## Lower certificate and attribution

This section and the appendix retain the monostability argument. They adapt the exposition, code and numerical witnesses from earlier submissions under the repository’s [Apache licence](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE).

* [#287308](https://github.com/lefttosolve2/open-math-agents/pull/287308), revision `226a54c50e389d6e18e93dc790a9f2e14a65a8b4`, supplies the common tree classifier, height and diameter estimates, additional tests for branches and accelerated verifier. That contribution reports use of OpenAI Codex with GPT-6.3 Astra.
* [Gavin Lewis, #273321](https://github.com/lefttosolve2/open-math-agents/pull/273321), revision `830c0d1f52b862ca7a6e2f8fbe07cece83f9a9d5`, supplies the twelve-label proof, its numerical witnesses and the detailed arm and path arguments. It likewise reports use of OpenAI Codex with GPT-6.3 Astra. Original acknowledgments appear below.

I adapted the earlier compilation of these proofs in [#296906](https://github.com/lefttosolve2/open-math-agents/pull/296906). I omitted other constructions, comparisons on thirteen labels and supplementary exclusions, and kept the arithmetic and all the geometric tests for the lower endpoint. The exact solid and the results on refinements above are separate.

### Notation and three inputs

With centroid zero, write $P=\{X:a_i\cdot X\le1\}$, $K=\operatorname{conv}\{a_i\}$. A label for a nonstable face $i$ has a blocking parent $j$ for which its foot $a_i/|a_i|^2$ lies strictly outside $a_j\cdot X\le1$. Thus $a_i\cdot a_j>|a_i|^2$, which strictly increases norm toward the parent. Choices of parents form a tree rooted at the stable face. Distinct **weakly** blocked labels ($\ge$) still strictly increase in norm toward the parent. The root is often denoted by $e$ and normalized to have unit norm.

Three facts proved in the [appendix](#appendix-the-twelve-label-certificate) will be used. The polar satisfies $-K/3\subseteq K$, equivalently $-P/3\subseteq P$. On any plane through the centroid, the two squared moments of any linear height on the positive and negative parts of the section differ by at most a factor eight. Finally, for a unit vector $w$ a descendant $b$ at distance $k-1$ from $a$ satisfies $w\cdot b\le |a|T_k(w\cdot a/|a|)$ with $T_k(t)=\cos^k(\arccos(t)/k)$ for $k\ge2$ and $T_1(t)=\max(t,0)$. These facts concern volume centering. Replacing the solid by point masses at the vertices would change the problem.

## Every blocker tree has diameter at least nine

**In any homogeneous monostable solid as above, every choice of blocking parents gives a tree of undirected diameter at least nine.** Distances count edges. In particular every such tree has height at least five. This theorem uses no restriction on the number of labels. Its proof uses the chain bound, $-K/3\subseteq K$ and the central section inequality. The function `diameter_nine` checks the finite inequalities below by integer arithmetic, with no stored subdivision data.

### Cutting a deepest path

Assume the diameter is at most eight. Pick a deepest leaf. If its depth is at least four, let $v$ be the ancestor four edges back. Otherwise take $v$ to be the root. Write $W,A,B,C$ for the successive ancestors of $v$ when present, in that order. There are at most four. If $W$ is absent put $W=v$, and if $A$ is absent put $A=W$. Do not introduce any missing $B$ or $C$.

Every label in the subtree at $v$ is within four edges of $v$. All other labels can be grouped under $W,A,B,C$ at distances at most $3,2,1,0$ respectively, counting each ancestor in its own group. Indeed a side branch of length $j$ starting $i\ge1$ edges above $v$ ends at distance $4+i+j$ from the chosen leaf. This also shows that $C$, if present, has only one child.

### Comparing the two second moments

On a central plane take two independent support forms $a,b$, with $d=|\det(a,b)|$ in orthonormal coordinates. Use $H=(1-\lambda)a+\lambda b$, $0<\lambda<1$, and write $M_\pm=\int_Q(\pm H)_+^2$. The section inequality requires $M_-\le8M_+$. The constraints $a,b\le1$ give
$$
 12 M_+\le\frac{1}{\lambda(1-\lambda)d}.
$$
Indeed in coordinates $y=(1-\lambda)(1-a)$ and $z=\lambda(1-b)$ the positive part lies inside $y,z\ge0,\ y+z\le1$, where $H=1-y-z$.

For an integer $n$ take rays $(i,|i|-n)$ for $-n\le i<n$, followed by their negatives. Consecutive determinants are $n$. Given positive upper support bounds $B_j$ on these rays $w_j$, the points $w_j/B_j$ belong to the section. The triangles from zero to consecutive points have disjoint interiors and lie in the section. If $u_j,u_{j+1}$ are nonnegative lower bounds for $-H$ on the two rays, the contribution to $12M_-$ is at least
$$
 n\frac{(u_j B_{j+1})^2+u_j B_{j+1}u_{j+1}B_j+(u_{j+1}B_j)^2}
 {(B_j B_{j+1})^3}.
$$
This follows by integrating the squared linear interpolant on a triangle. Omit a sector if either lower bound is negative. The resulting sum can contradict $M_-\le8M_+$ even though the bounding polygons depend on the section and on the chosen pair.

### Three bounds on the outer ancestors

For each of three pairs $(X,Y)$ temporarily scale all normals so that $|X|=1$. Write $Y=R N$ with $N$ unit, and put $c=X\cdot N$, $s=\sqrt{1-c^2}$, $P=Rc$, $Q=Rs$. We prove the following bounds whenever the pair exists.

| Pair | $P$ | $Q$ | $m$ | Fan size parameter $n$ |
|---|---|---|---|---|
| $(B,C)$ | $[1,1.60]$ | $[0,1]$ | 8 | 32 |
| $(A,B)$ | $[1,1.45]$ | $[0,0.72]$ | 7 | 64 |
| $(A,C)$ | $[0.84,1.60]$ | $[0,0.80]$ | 7 | 48 |

In each case the descendants of $X$, including itself, give support at most $r T_m(X\cdot w/r)$ on a ray $w$ of length $r$. In the plane of $X,Y$ put $w=(z,x)$ with the positive second coordinate toward $Y$, $f=N\cdot w=cz+sx$, $g=|cx-sz|$. For the labels outside the group at $X$, the following are upper bounds after division by $R$.

* For $(B,C)$ use $\max(0,f)$ since only $C$ remains.
* For $(A,B)$ use $\max((r+f)/2,\max(f,1.60f)+g)$. The first term bounds the group at $B$ by $T_2$. The second bounds $C$ using the first row of the table.
* For $(A,C)$ use $r T_3(f/r)$. Every remaining label is within two edges below $C$.

Set $t=\tan(\arccos(c)/2)$. In each row
$$
 1+t^2\le R\le3T_m(-c)\le3.
$$
The lower bound follows from $1\le RT_2(c)$ by the chain of at most two edges. In the first two rows blocking further gives $P\ge1$. The upper bound follows by testing $-Y/3\in K$ on $-N$. The outside bounds there are strictly below $R/3$, so the group at $X$ must supply at least $R/3$.

The routine `paircheck` covers $0\le t\le3/2$, $1\le R\le3$, tightening these inequalities on every box. In the first two rows it verifies the stated upper bound on $Q$. In the last row it verifies both coordinates. A box entirely inside the target bounds can be dropped. Otherwise the routine tries the moment contradiction above for $a=X$, $b=Y$, $d=Rs$, with $\lambda$ an integer multiple of $1/32$ between $1/2$ and $3/4$. Only a positive lower bound on $d$ can certify a contradiction. A box without a successful test is subdivided. There are respectively 13, 29 and 345 boxes certified by the moment test.

It remains to justify the upper bounds on $P$ for the first two rows. Test $-Y/3$ on $-X$. In the first row only $C$ is outside the subtree at $B$, giving $P\le3T_8(-1)<1.60$. In the second row the group at $B$ gives at most $(R-P)/2=Q^2/(2(R+P))\le0.72^2/4$. The optional $C$ gives at most $-P+Q<0$. These are both below $P/3$, so $P\le3T_7(-1)<1.45$. This proves the rows successively.

### A support bound for all three outer groups

From now on normalize $|v|=1$. Write $A=R N$ with $|N|=1$, $c=v\cdot N$, $s=\sqrt{1-c^2}$, $p=Rc$, $q=Rs$. Write $u=v\cdot W$ and $b=|W-uv|$. Blocking gives $u\ge1$ and $A\cdot W\ge|W|^2$. These inequalities include the cases of repeated ancestors.

For a ray $w$ set $r=|w|$, $f=N\cdot w$ and $g=\sqrt{r^2-f^2}$. The three groups at $A,B,C$ give support at most $R E(r,f,g)$ where
$$
 E(r,f,g)=\max\left(
 \max(0.84f,1.60f)+0.80g,\quad
 \frac{\max(1.25r+f,1.62r+1.45f)+0.72g}{2}
 \right).
$$
The first term follows for $C$ from the last row. For $B$ and its children use the middle row and $T_2$. With $P$ the axial coefficient of $B$ relative to $A$, this gives at most
$(\sqrt{P^2+0.72^2}\,r+P f+0.72g)/2$
after division by $R$. By convexity it suffices to bound the expression at $1$ and $1.45$, giving the second term.

For the group at $A$ the same term bounds $rT_3(f/r)$. With $y=\cos(\arccos(f/r)/3)$ one has $1/2\le y\le1$, $f/r=4y^3-3y$ and $g/r=(4y^2-1)\sqrt{1-y^2}$. The required $2r y^3\le1.25r+f+0.72g$ follows by factoring twice the difference divided by $r$ as
$$
 (2y-1)\left(2y^2+y-2.5+1.44(2y+1)\sqrt{1-y^2}\right).
$$
For $y\ge0.9$ the quadratic inside is nonnegative. On $[0.5,0.9]$ it is at least $-1.5$ and the other term exceeds $1.5$ by log concavity and the endpoint values.

The bound increases in each of $r,f,g$. Given upper bounds $D,F$ for $r,f$ we can use $g\le\sqrt{D^2-\min(F,0)^2}$. The routine `outer` implements this estimate. Both arguments can be rescaled together by positive homogeneity. The two remaining groups at $v,W$ always have respective bounds $rT_5(v\cdot w/r)$ and $|W|r T_4(W\cdot w/(|W|r))$.

### Bounding the radius by a tilted ray

Take $e$ unit perpendicular to $N$ in the direction of the transverse component of $W$, arbitrary if that component is zero. Use $w=-N-(2/25)e$. The length $r$ satisfies $1\le r\le1.004$. The outer estimate is strictly below $R/3$, as checked by `controls`. Put $x=N\cdot W/|W|$. Then $0\le x\le1$, $|W|\le Rx$, and the $W$ group, divided by $R$, gives at most
$$
 x\,rT_4\left(\frac{-x-(2/25)\sqrt{1-x^2}}r\right)<1/3 .
$$
For this strict inequality the routine splits $[0,1]$ into 2048 equal intervals, taking the upper endpoint outside $T_4$, the lower endpoint in $-x$ and the upper endpoint under the square root. It uses $1.004$ for the length. The expression $rT_4(f/r)=(3r+f+2\sqrt{2r(r+f)})/8$ increases in $r,f$.

Since $-A/3$ gives $R/3$ on this ray, the $v$ group must attain that much. As $v\cdot w\le-c+0.08s$ and $t=\tan(\arccos(c)/2)$, we obtain
$$
 1+t^2\le R\le 3rT_5(v\cdot w/r)\le3.012 .
$$
The lower bound again uses the path of at most two edges. In `radius_bound` use the upper bound $-c+0.08s$ divided by $1.004$ if negative, otherwise by 1, clamping above at 1. In particular $0\le t\le3/2$ covers every case.

### The nearly axial case

Suppose $q\le0.282p$ and $b\le0.274u$. On $-v$ the outer estimate is strictly below $p/3$ and the $W$ bound is strictly below $u/3$. Indeed $R/p\le1.040$ and $|W|/u\le1.037$, and `controls` checks the two bounds after dividing by $p,u$ respectively. Testing $-A/3,-W/3,-v/3$ thus gives a label in the $v$ group with projection at least $\max(p,u,1)/3$ on $-v$. In particular $p,u\le3T_5(-1)<26/25$.

Take the first child $d$ on the path from $v$ to that label. In their plane write $v=(1,0)$ and $d=\rho(C,S)$, $C=\cos\alpha$, $S=\sin\alpha\ge0$. Use $a_0=\sin(\alpha/2)$. Blocking and the at most three remaining steps give
$$
 \frac{4}{3(1+a_0)^2}\le\rho\le C=1-2a_0^2,
 \qquad S=2a_0\sqrt{1-a_0^2},
$$
since $1/3\le\rho T_4(-C)$. The function $3(1-2a_0^2)(1+a_0)^2$ is at least four. Its derivative has the sign of $1-2a_0-4a_0^2$. The endpoint checks therefore imply $1/5<a_0<2/5$, so the plane is defined.

Use the pair $v,d$ with determinant $\rho S$. For rays $(z,x)$ with $z\le0$, separate the four possible sign choices of the second coordinates of the projected $A,W$. For $A/p$, use norm at most $1.040$ and projection at most $z+0.282|x|$ when the sign agrees with $x$, otherwise at most $z$. For $W/u$ use $1.037$ and $0.274$ in the corresponding estimates. Multiply the resulting nonnegative support bounds by $26/25$ to cover the actual factors $p,u$. This common scaling is valid even for negative axial coordinates on the ray. The `near_axis` routine uses $n=80$ and bisects the interval for $a_0$. Omitting $z>0$ leaves one artificial adjacent pair on $z=0$, with opposite signs of $H$, so that sector contributes nothing. There are 14, 27, 12 and 8 successful moment tests respectively.

### Two planes and the remaining boxes

The main calculation covers $0\le t\le3/2$, $1\le R,u\le4$ and $0\le b\le4$, tightening the radius bounds on each box. The inequality $A\cdot W\ge|W|^2$ implies
$$
 (2u-p)^2+(2b-q)^2\le R^2,
 \qquad J=u^2+b^2-pu\le bq .
$$
The program clips the ranges for $u,b$ by the disk inequality. For a lower bound on $J$ it minimizes $u^2-p_{\rm high}u$ on the allowed interval and adds the lower bound on $b^2$. The integer minimizer rounded down before clipping costs at most one unit in squared fixed-point coordinates. Drop the box if the support bound on $-v$ is below $\max(p,u)/3$ or if the nearly axial test covers it. For the $W$ term on $-v$ the program uses $u\cdot[(|W|/u)T_4(-u/|W|)]$ with $|W|/u=\sqrt{1+(b/u)^2}$.

Try the following two central planes. Both use $v=(1,0)$ and rays $(z,x)$ with $n=12$.

* In the plane of $v,A$ write $A=(p,q)$. The second coordinate $\delta$ of the projected $W$ satisfies $\max(-b,J/q)\le\delta\le b$. Thus for $x<0$ one may bound $W\cdot w$ from above using this lower endpoint. For $E$ use $f=cz+sx$ and $g=|cx-sz|$ bounded over the rectangle of $c,s$. The determinant for the pair $v,A$ is $q$.
* In the plane of $v,W$ write $W=(u,b)$. The second coordinate of the projected $A$ lies in $[\max(-q,J/b),q]$. Divide by $R$ to bound the projection of $N$, and use `outer` with that bound and the length of the ray. The determinant for $v,W$ is $b$.

The signed lower endpoints follow from the same scalar product $A\cdot W\ge |W|^2$. Only planes with determinant bounded below by $1/5$ are tried. An upper projection smaller than the negative product of upper lengths proves a box empty.

A third constraint can sharpen the positive moment bound in the first plane. When $\delta>0$ and $p<1$ put $\beta=\delta/q$, $\alpha=u-p\beta$. The third form there is $W=\alpha v+\beta A$. The corner $v=A=1$ violates its constraint by
$$
 e=\alpha+\beta-1=u-1+(1-p)\beta>0 .
$$
In the coordinates $y,z$ used for $M_+$, the triangle at the origin with axis intercepts
$$
 X=\min(1,e(1-\lambda)/\alpha),\qquad Y=\min(1,e\lambda/\beta)
$$
is removed up to its boundary. Take $X=1$ if $\alpha\le0$. Indeed on this triangle $\alpha y/(1-\lambda)+\beta z/\lambda\le e$. The same holds for any smaller nonnegative intercepts, so lower bounds on $e$ and upper bounds on $\alpha,\beta$ suffice. Integrating $(1-y-z)^2$ on that smaller triangle shows that the previous upper bound on $12M_+$ can be multiplied by
$$
 1-XY\bigl(6-4(X+Y)+X^2+XY+Y^2\bigr).
$$
The calculation uses this factor only when its hypotheses hold throughout the box.

Every accepted moment test uses a strict inequality. If neither candidate plane proves one, the box is split at the midpoint of a coordinate and both closed children are checked. The program fails at an unresolved precision limit. The final tally counts 308 boxes handled by the nearly axial case, 2,823 by the opposite projection test and 37,508 and 9,729 by the two moment tests. The tally omits boxes removed by the feasibility inequalities. This exhausts the possibilities under the assumption of diameter at most eight.

### Arithmetic of the verification

In `diameter_nine` the fixed-point unit is $1/U$ with $U=15\cdot2^{18}$. Upper bounds use ceiling division and upper square roots via integer square root plus one. The cosine and sine of the angle parametrized by $t$ are $(1-t^2)/(1+t^2)$ and $2t/(1+t^2)$. The bounds include the sine maximum at $t=1$ when necessary.

The increasing branch of the Chebyshev polynomial $\cos(k\arccos y)$ starts at $\cos(\pi/k)$. For $k=5,7,8$ the search starts just above it at $0.809017,0.900969,0.923880$ rounded upward. For 5 and 8 these bounds follow by squaring the usual radical formulas. For 7 use the largest root of $8y^3-4y^2-4y+1$, which increases for $y\ge0.9$ and is positive at $0.900969$. Binary search with the integer Chebyshev recurrence returns an upper bound on the required cosine. Raising to the power $k$ gives the bound on $T_k$. For $k=3$ use $4y^3-3y$ from $1/2$ on a grid of step $1/8192$. Using an upper radius for $rT_3(f/r)$ at fixed $f$ is valid since the derivative with respect to $r$ is $\cos^2(\theta/3)\sin(2\theta/3)/\sin\theta$ for $\theta=\arccos(f/r)$, with endpoints handled by continuity. In the fixed fan, to bound $z/r$ use the lower length for $z\ge0$ and upper otherwise. The triangle contributions are rounded down individually, so `fan_sum` returns a lower bound on $12U M_-$.

## A height-five subtree and its initial path

There is a second obstruction using a root change and two cuts from opposite corners of the positive triangle. Let $v$ be at depth $j\le3$ in the original tree, with a subtree of height five. Suppose each label outside the subtree is an ancestor of $v$, an immediate child of the original root, or an immediate child of the parent of $v$. Then **the depth-five labels measured from $v$ cannot all descend from a single depth-two label measured from $v$**. In particular with $j=0$ this concerns trees of height five, with no bound on multiplicities. All labels, including any ancestors, remain constraints on the same body.

### Bounding the extra labels

Normalize $|v|=1$. If $j>0$, write the old root as $E=RN$, with $|N|=1$, $c=N\cdot v$, $p=Rc$ and $q=R\sqrt{1-c^2}$. The routine `stem5` proves
$$
 0.85\le p\le1.27,\qquad 0\le q\le0.55 .
$$
Let $W$ be the parent of $v$. All extra labels are covered by $E,W$ and their immediate children. We have
$$
 W\cdot v\ge1,\qquad E\cdot W\ge0.84|W|^2 .
$$
For $j=1$ the second inequality follows from $W=E$, and for $j=2$ it follows by blocking. For $j=3$ use the third row of the previous pair table with $(X,Y)=(W,E)$. The path has two edges, the subtree at $W$ has height six, and every remaining label is within two edges below $E$. These are all the hypotheses used in that row.

For the pair $v,E$ use the same moment comparison with $n=32$. The path has length at most three, and $-E/3$ tested on $-N$ gives
$$
 1/T_3(c)\le R\le3T_6(-c)\le3,
$$
since the labels outside the subtree are within three steps below $E$, giving at most $R T_4(-1)=R/4$. As $T_3(-4/5)<1/3$, the half-angle parameter up to 3 suffices. In the plane of $v,E$, take $v=(1,0)$ and $E=(p,q)$. For the projected $W=(u,d)$ use $1\le u\le R$ and $|d|\le\sqrt{R^2-1}$. Also
$$
 qd\ge 0.84(u^2+d^2)-pu\ge 0.84d^2+J,
 \qquad J=\min_{u\ge1}(0.84u^2-p_{\rm high}u).
$$
Here $J=0.84-p_{\rm high}$ if $p_{\rm high}\le1.68$ and $J=-p_{\rm high}^2/3.36$ otherwise. For $J>0$ the coordinate $d$ must be positive, so take the upper $q$ and check the discriminant of the resulting quadratic. For $J\le0$ only negative $d$ need to be bounded from below, so take the lower $q$. In either case use the smaller root as a lower bound.

On a ray $(z,x)$ of length $r$, the support bound for $E$ and its children is $(Rr+pz+qx)/2$. For $W$ and its children use $(Rr+uz+dx)/2$. Use the maximum of these bounds and $r T_6(z/r)$. The first pass of `stem5` verifies $0.85\le p\le1.55$ and $q\le0.55$ with 75 successful moment tests. Hence $R\le1.65$. On $-v$ the group at $E$ gives at most $(R-p)/2\le0.55^2/(4\cdot0.85)$, and the group at $W$ gives at most $(R-1)/2\le0.325$. These are below $T_6(-1)$. Thus $p\le3T_6(-1)<1.27$.

In any plane containing $v$, the group at $E$ now has the uniform support bound
$$
 \frac{\max(1.02r+0.85z,\ 1.39r+1.27z)+0.55|x|}{2}.
$$
This uses convexity in $p$ as in the previous outer estimate. The second pass of `stem5` uses this bound and repeats the pair test for $v,W$ with $1\le|W|\le R\le1.39$, $v\cdot W\ge1$, and the ordinary $T_2$ estimate for $W$ and its children. The five successful moment tests give a transverse component of length at most $0.55$. Testing $-W/3$ on $-v$ gives $v\cdot W\le3T_6(-1)<1.27$ as before. Thus the same uniform support bound covers both groups and is strictly below $1/3$ on $-v$.

### Choosing an anchor

Measure depths from $v$. Suppose all labels at depth five descend from a single depth-two label. We use a depth-two anchor $A=r(c,s)$ in its meridian, with $s\ge0$, $v=(1,0)$. There are two cases.

1. If any depth-five label projects at least $0.322$ on $-v$, take the common anchor. Then $r T_4(-c)\ge0.322$. The subtree at $A$ has support at most $rD T_4((cz+sx)/D)$ on $(z,x)$ of length $D$. Every other label under $v$ has depth at most four.
2. Otherwise $-v/3\in K$ requires a depth-four label with projection at least $1/3$ on $-v$, since the depth-three bound is only $1/4$. Choose its depth-two ancestor as $A$, so $rT_3(-c)\ge1/3$. For labels at depth five use $DT_6(z/D)$, also applying
$$
 0.546|x|-0.322z\qquad\text{when}\qquad 10|x|\le-7z .
$$
Indeed on $(-1,\pm0.7)$ the $T_6$ bound is at most $0.7042$, checked in `single5`. Interpolating with the bound $0.322$ at $(-1,0)$ gives this linear estimate.

Both cases have $r\le(1+c)/2$ and $r\ge0.322$. Hence the parameter $\tan(\arccos(c)/2)$ is at most $3/2$. For labels of depth at most four use the common support bound $DT_5(z/D)$. We next give a way to improve either the negative or the positive moment bound.

### A threshold for the first generation

Write $p=rc$, $q=rs$ for the coordinates of $A$ in this calculation. Use $H=(1-\lambda)v+\lambda A$ with $0<\lambda<1$. Consider the restrictions of all children of $v$ to this plane. Let their coordinates be $(P,-L)$. Use constants $h=6/5$ and $T=11/5$. The low case means every child satisfies $P+TL\le h$.

In this case for $x<0$ a further upper bound applies to each label of positive depth at most $k$, for $k=4,5$. Since blocking gives squared child norm at most $P$, bound the support by
$$
 \max_{0\le P\le1}
 \sqrt P\, D T_k\left(\frac{zP-x\min(\sqrt{P-P^2},(h-P)/T)}{\sqrt P\,D}\right).
$$
Here a zero norm gives zero. The expression $R T_k(f/R)$ is increasing in both arguments for $k\ge2$ by the same derivative formula as before with $k$ replacing 3. The routine `from_child` takes 512 intervals for $P$, using the maximum of $P-P^2$ on each, and clips the upper projection to the upper norm product. For the depth-four bound include $v$ itself separately if needed. Its projection is $z$, and the displayed maximum already dominates $z$ by the choice $P=1$.

In the high case some child satisfies $P+TL>h$, hence $L>0$. Put
$$
 \delta=\frac{1-\lambda+\lambda p}{\lambda q},
 \qquad D_0=P+\delta L .
$$
Only use the next cut when $\delta>T$. Write $y=(1-\lambda)(1-v)$, $w=\lambda(1-A)$, so $H=1-y-w$. The child form in the coordinates $y,H$ is
$$
 D_0-\frac{D_0}{1-\lambda}y-\frac{L}{\lambda q}H .
$$
It removes a triangle at $y=H=0$ with intercepts $Y=(1-\lambda)(D_0-1)/D_0$ in $y$ and $X=\lambda q(D_0-1)/L$ in $H$. Both are at most one since $P\le1$ and $p\le1$. The fraction removed from the original upper integral of $H^2$ is $YX^3$. Since $D_0-h>(\delta-T)L$, it is at least
$$
 (1-\lambda)\bigl(1-\lambda+\lambda(p-Tq)\bigr)^3
 \frac{2000}{2187}.
$$
Indeed the minimum of $(D-1)^4/(D(D-h)^3)$ for $D>h$ is $2000/2187$, attained at $D=3$ by differentiation. Equivalently the formula works unconditionally using the positive part before cubing in the high case.

### A cut from the other corner

The parent of $A$ is $(v+V)/2$ with $|V|\le1$. Resolve the projection of $V$ along $(c,s)$ and $(-s,c)$ as $(\zeta,\xi)$. By blocking, $\zeta\ge\eta=2r-c$. Use this cut only if $r>c$. Then $\eta>|c|$, $|\xi|\le b=\sqrt{1-\eta^2}<s$. The parent's projected form is $\alpha v+\beta A$, where
$$
 \alpha=(1-\xi/s)/2,\qquad \beta=(s\zeta+c\xi)/(2rs).
$$
Both are positive. With $e=\alpha+\beta-1$ we have
$$
 \frac e\alpha\ge1-\frac cr,\qquad
 \frac e\beta\ge\frac{(r-c)(s-b)}{s\eta+cb}.
$$
For the first inequality replace $\zeta$ by $\eta$ and simplify. For the second, $e/\beta=1-r(s+\xi)/(s\zeta+c\xi)$ is smallest with $\zeta=\eta$ and $\xi=b$.

These ratios give lower bounds for the intercepts $(1-\lambda)e/\alpha$ and $\lambda e/\beta$, clipped at 1, for the removed triangle at $y=w=0$. Use the same polynomial integral as in the diameter test. The two cuts have disjoint interiors. Indeed the parent has positive second coordinate while the child in the high case has negative second coordinate. Both have first coordinate in $[0,1]$ by blocking, and the original axial coordinate on the positive triangle is at most one. A violation of each constraint requires the corresponding strict sign of the second coordinate.

The routine `single5` uses $n=20$ and closed subdivisions in the half-angle parameter and $r$. It applies both valid cuts, rounds each removed fraction down and tries multiples of $1/32$ for $\lambda$. The four counts of successful boxes are 33, 24 at depth four and 99, 482 at depth five, with the low case first in each pair. The bounds also allow the first case of the extension below. In these tests the Chebyshev bound for $T_6$ uses the upper starting value $0.866026>\sqrt3/2$. The contradictions exhaust the two possible choices of anchor and prove the obstruction.

### A second side step

With $j=1$ and just one depth-five label below $v$, allow depth two outside that subtree from the old root $E$. Use pair test 4 for $v,E$ as for $A,C$ above with $m=6$, $n=32$, $p\ge1$. It gives $q\le.50$. On $-v$ the outside group gives at most $p\sqrt{1.25}T_3(-1/\sqrt{1.25})<.277p$. Thus $p\le3(.422)<1.27$ and the three largest projections are bounded by $.422,.352,.352$. The coefficient cap gives $p\le1.14$.

In the single-anchor test, on each hundredth of $[1,1.14]$ also bound the outside group by $RT_3(F/R)$ with $R=D\sqrt{p^2+.25}$ and $F=pz+E_x x$, rounding both up. If $E_x<-.10$ use the high case since $(1,-.10)$ meets its threshold. If $E_x>.10$ also try the opposite cut from $(1,.10)$ with intercepts $(1-\lambda)\min(1,(1-p_A)/(10q_A-p_A)),\lambda(1-p_A)$ for anchor $(p_A,q_A)$, using 1 for a nonpositive denominator. Keep the larger parent or substitute cut. Both substitutes are valid on their removed triangles since $z\ge0$ there and the horizontal sign agrees. Accordingly bound $E_x x$ by $.50|x|$ for the second case on $x>0$ or otherwise in the high case on $x<0$, and $.10|x|$ elsewhere.

More precisely, $E_x\le.10$ uses `single5()`, imposing the high case whenever $E_x<-.10$. For $E_x>.10$ use `single5(True)`, with counts 32, 18, 66, 100 in the same order. The transverse bound in pair test 4 uses 20 boxes. Here $.277p<1/3$ after the bound $p\le1.14$, so the mark in the depth-four choice still comes from under $v$. This extension excludes tree 5809.

### Two depth-two anchors

There is a stronger exclusion when every label at depths four and five lies below one of two depth-two labels. Here $v$ still denotes the unit local root. Allow further labels outside its subtree if their support on every meridian is at most
$$
 \max(0.85z,1.27z)+0.55|x|.
$$
In particular, allow $j=0,1,2$ steps to $v$ with no side branches along this initial path. The earlier estimates for $E,W$ cover all outside labels in those cases. The case of no depth-five label reaching $0.322$ on $-v$ was handled by the preceding depth-four choice. That argument did not require a common depth-two ancestor.

Choose as $A=r(c,s)$ the one of the two depth-two labels with the larger value $M=rT_4(-c)$. Use its meridian and write $p=rc$, $q=rs$. We have
$$
 0.322\le M\le T_6(-1)=27/64,\qquad
 r\le(1+c)/2,\qquad q>0 .
$$
For the upper bound concatenate the first two turns with four equal remaining turns toward $-v$ and apply the cosine-product bound. For $s=0$ the two possibilities $c=1,-1$ give at most $1/4$. Write the projection of the other anchor $B$ as $(a,-u)$ and its full norm as $R$.

### A bound for either anchor

For an anchor of norm $R$ and vertical component $a$,
$$
 -1/8\le a\le1,\qquad
 R\le S(a)=\min\left(\frac{1+\sqrt{1+8a}}4,\,
 24m-a-\sqrt{512m^2-64ma}\right)
$$
whenever $m$ is an upper bound on $M$ in $[0.322,0.423]$. Indeed $2R^2\le R+a$ gives the first bound. The inequality $R T_4(-a/R)\le m$ gives
$$
 3R-a+2\sqrt{2R(R-a)}\le8m .
$$
Squaring after isolating the radical gives a quadratic with larger root above one and smaller root as displayed. Both upper bounds are increasing in $a$, by differentiation.

For a ray $(z,x)$ of length $D$, the subtrees at $A$ and $B$ have support at most
$$
 rD T_4((cz+sx)/D),\qquad RD T_4((az-ux)/(RD)).
$$
The background bound is the larger of $DT_4(z/D)$ for depths up to three and the allowed support outside the subtree of $v$. Define a weak bound for one of the two anchor subtrees on a half-plane where its horizontal projection contributes nonpositively. Use $S(a)$ for the norm and $az$ for the scalar product in the second expression, maximizing over $a$. A strong bound here means allowing either sign by using $az+\sqrt{S(a)^2-a^2}|x|$. In both cases also take the maximum with the background. The names refer to the allowed horizontal projections.

### Separating the two section tests

Use fixed height $F=z+d x$ with $d>0$ and $q>dp$. In the preceding positive triangle put $L=q+d(1-p)$ and $\lambda=d/L$, so that $F=(L/q)H$. The upper bound on **twelve times** the positive squared moment, before either corner is cut, is
$$
 P_d=\frac{L^4}{d q^3(q-dp)} .
$$
Apply the same corner cut from the parent of $A$, further clipping the intercept on $w$ to $\min(\lambda,\lambda(1-p))$. Write $P_d(A)$ for the remaining upper bound.

If $u>0$ and $J=a+u/d>1$, the opposite corner is cut by $B$. As in the previous triangle calculation the intercepts in $y,H$ are $(1-\lambda)(J-1)/J$ and $\lambda q(J-1)/u$. The first is at most $1-\lambda$ and the second at most $1-\lambda(1-p)$. Our extra clipping therefore keeps the two triangles disjoint since $w=1-y-H$. Multiplying the removed fraction by $P_d$ gives
$$
 C_d(B)=\frac{d^2(J-1)^4}{J u^3}.
$$
Set $C_d(B)=0$ otherwise. This quantity is independent of $A$. It is increasing in $a$ and $u$ on $u\ge0$. In the positive formula the derivative in $u$ has the sign of $(4-3a)J-a>0$.

Use the same fan lower bound on twelve times the negative squared moment, **divided by eight**, separately on $x\ge0$ and $x\le0$. Call the results $N_+$ and $N_-$. For $u\le0$ we use the strong bound for both anchors on $x\ge0$ and the weak one on $x\le0$. The program verifies
$$
 P_d(A)<N_++N_- .
$$
For $u\ge0$ use the actual $A$ bound together with the weak bound on $x\ge0$. On $x\le0$ use the actual $B$ bound together with the weak bound. Thus $N_+$ now depends only on $A$ and $N_-$ only on $B$ once the upper cutoff $m$ is fixed. With a rational budget $b$ verify separately
$$
 P_d(A)<N_+(A)+b,\qquad N_-(B)+C_d(B)>b.
$$
This contradicts the section inequality in both cases. The separation avoids a simultaneous search over both anchors.

### Rational checks

The function `two5` covers $0.322\le M\le0.422$ by eleven closed intervals. The rows give endpoints in thousandths, slopes $d$ for opposite and same sides respectively in hundredths, and $b$ in hundredths. The weak and strong bounds use 512 intervals for $a$. The subdivision for $B$ uses $a\in[-1/8,1]$ and $u\in[0,1]$. Bound $R$ by $S$ at the upper endpoint and discard boxes incompatible with $a^2+u^2\le R^2$. Products with $z$ use the appropriate endpoint according to its sign. For $z>0$ the weak bound is already covered by $DT_4(z/D)$ since $a\le1$ and $R\le1$. The strong one is then unused since $F>0$ on $x\ge0$. At the common pole both halves use the upper bound $m$. Each half-fan uses $n=26$ with integer rays $(j,\pm(n-|j|))$, $-n\le j\le n$. The closing edge between the poles contributes zero.

For $A$ subdivide $\tan(\arccos(c)/2)\in[0,3/2]$ and $1-(2r-c)\in[0,2]$, intersecting the resulting bounds on $r$ with those from the interval for $M$. The upper approximation for $U T_4$ at integer arguments has error less than two units, so subtracting two gives a lower bound when needed. For the upper moment use the smallest allowed $q$ and the worse endpoint for $p$. Indeed $P_d$ decreases in $q$, and its derivative in $p$ has the sign of $d(1+3p)-3q$, so there is no interior maximum. The parent cut uses lower bounds on both intercepts, rounding down the removed fraction. All subdivisions use the same integer scale as the preceding tests.

### Siblings of the local root

The same two-anchor exclusion holds for $j=1,2$ with additional children of $W$, the parent of $v$, and no other side branches on the initial path. The earlier estimates for the depth-four choice already allow these. For the depth-five choice include $W$ and its children in the background by the blocker-ball bound
$$
 (1.39D+\max(z,1.27z)+0.55|x|)/2,
$$
since $1\le W_z\le1.27$ and $|W|\le1.39$. The code keeps the previous background bound too. This addition leaves the common pole bound unchanged.

Only on $x\le0$ in the opposite-side test do we need a refinement. If $W_x\ge-0.20$, replace $0.55$ in this added bound by $0.20$ on that side. Otherwise $(1,-0.20)$ can replace $B$ in the opposite corner cut. Indeed the removed triangle has $y\le1-\lambda$, so $z\ge0$, and violation of the substitute constraint requires $x<0$. There $W$ gives at least the same projection. The resulting cut is $0.20/(d(d+0.20))$. The code checks that this cut plus $N_-$ exceeds $b$, using the full background and the strong bound for both anchors, bounded also by the ray length for $z>0$. The ordinary $B$ cut is not added in this case.

## Reusing geometric exclusions on thirteen labels

The same function `common` now tests rooted parent lists on twelve and thirteen labels. It first checks the height and diameter theorem. For the other cases it uses the verified `SINGLE11`, `PAIR12`, `GAP12` and first eight `PATH8` descriptors. Their tests concern the indicated groups of normals. There is no assumption on the total number of labels in the geometric inequalities. The implementation uses each descriptor only with the stated maximum depths, residual restrictions and hypotheses about the first and second parents.

A few details of the extension matter.

* In an arm with multiplicity code zero and depth limit $m$, the three highest required upper estimates correspond to depths $m,m-1,m-2$. It suffices that at most one label has depth $m$ and at most two have depth at least $m-1$. Indeed the barycentric test sees only the top three values. If two labels have depth $m-1$ and none has depth $m$, assign one of the two to the depth-$m$ slot in this test. The one-label improvement uses only the fact that at most one label can exceed the second bound. When the deepest slot is absent the excess term in that improvement may be zero. For a residual depth-four group the analogous condition is the existing $4,3,2$ rule. Codes one, two and three retain their original meaning. This relaxation concerns only the indicated geometric tests. In particular it is not applied to the separable loss calculation, which counts individual labels.
* For a shift by one or two steps in the `SINGLE11` block, require a unique child at each step and use only descriptors allowing deleted ancestors. In the later `PAIR12` and `GAP12` block the possible extra children of deleted labels are exactly the ones covered by the signed residual bounds. The root shifts are coordinate changes on the original body.
* There is a special residual check for the shifted $6+3$ pair. In the long arm, require that all vertices of depth at least four have the same ancestor at depth three. Its siblings can be leaves. In the large-angle case of record 19 they belong to the selected depth-two subtree. In the small-angle case of record 20 they are **outside** the selected depth-three subtree. The short arm may already account for the one free depth-three label. To cover the siblings as well, `verify12` replays record 20 with an extra residual group $(2,3,640,3)$. This group allows arbitrary multiplicity at depth three and uses the bound $2\arctan(640/4096)$ on the angle of their common depth-two parent. All the subdivisions and inequalities still pass. For example, in zero-based tree 4225 the shift is to vertex 2, the selected subtree is rooted at 9 and its sibling 8 is a leaf with parent 7. The free third-level position is used by 5.
* For a unique first child and height eight, use `PATH8` records 36 through 43. The second case in the depth-eight argument uses the original outside-depth conditions $2,3,4$. For the first case, in coordinates rooted at the first child, require that the top three depth bounds are $7,6,5$. Along the chosen seven-edge path the labels outside the depth-three subtree have depth at most three, with at most one at depth three. This also covers those outside the depth-two subtree. Outside the depth-four subtree all have depth at most three, with unrestricted multiplicity. These are precisely the residual groups for records 38, 39 and 40. Record 36 and the shift bound use the same top-depth restrictions before and after the shift. A second unbranched path is therefore unnecessary.

Together these restrictions exclude 11,972 rooted thirteen-label patterns. The 514 remaining cases have counts $18,36,133,251,64,11,1$ at heights six through twelve, or $253,190,64,7$ at diameters nine through twelve. Hence **every blocker tree for a thirteen-face example would have height at least six**. These counts precede the further path tests.

## Changes to the arm replay

The faster arm routines also permit an additional direct child at the root for three of the pairs. The twelve-label check only needs the original cases. The following notes from #300179 explain the additional allowance for the arm estimates and the arithmetic acceleration.

Here is why the extra leaf is allowed. Write $e$ for the unit root vector. Every additional direct child $a$ satisfies $|a|^2 \le a\cdot e$, so $|a-e/2|\le1/2$. In any direction $w$ with $z=e\cdot w$ its projection is at most $(z+|w|)/2$. The root, the two prescribed paths and all their strict edge inequalities are still present. Thus positive lower bounds obtained from their mandatory supports still hold. Upper estimates must also include the new child.

* For $(3,8)$ use the exact same angular partition as in the two-path part of the depth-eight proof below. At small short-arm angle the records 44 to 47 of `PATH8` include a free group through depth two or three. Record 48 for small long-arm angle allows one depth-three label in its free group and all its other members at depths at most two. The extra child goes in the free group throughout. Its three largest possible projections, counted with the allowed multiplicities in `Gap12`, suffice because a directional test needs at most three and a section bound needs at most two. The other outer tests, `replay8` and the long third anchor, already use a free depth-one residual. The central test `charges` for the longer arm counts the whole first-label loss **twice**. This loss bound uses just the ball above, without any condition on the position of that label relative to the second. It pays for both the actual first label and the additional leaf, even when the two paths have distinct first labels.
* For $(4,7)$ and $(5,6)$ the low-angle tests in `verify_cut12` already include a free group through depth two. For the other outer boxes, `fringe` now uses a free depth-one group. In the top-three test this estimate is supplied three times. In the section test it enters the common upper bound for both leading projections. When a previous leaf fails, the program bisects one coordinate and checks both closed children. At depth five it can switch to a different verified direction or sector. It repairs 16 and 10 outer boxes respectively, with 130 and 27 splits.
* For these last two central regions charge the extra leaf to the short arm. With the notation of the separable test below use $w=(-u-\tau x,x,d(-u-\tau x))$, so $z=-u-\tau x$ and $|d|\le1$. On the polygon $C_0=1$, $u\ge0$, `checkdual` verifies
  $$z\le 2,\qquad x^2+z^2+4z\le4$$
  at every vertex of `baseline(p,0,W,1)`. These inequalities imply $z+\sqrt{x^2+2z^2}\le2$. The left side is convex, hence the bound holds on each segment and therefore on the entire polygonal boundary under consideration. Homogeneity gives $(z+|w|)/2\le C_0(u,x)$ on the negative half-plane. The extra leaf costs zero in the negative integral. The verifier checks all allowed even weights through 114, starting at 88 for $p=4$ and 84 for $p=5$. The short-arm rectangles in `dualbound` enforce those weights and one rectangle for $p=4$ receives a further bisection. The common baseline and both arm integrals are checked again with the resulting choices.

* `paired` caches both signs of a fan for a single arm. On opposite rays the extrema of each dot product change from $(f,g)$ to $(-g,-f)$. For an arm's first bound, the integer identity $\lfloor -n/2\rfloor=-\lfloor(n+1)/2\rfloor$ gives the opposite lower bound. Only the two largest descendant bounds are needed by a section test. The tests using the three largest values still call the original support routine.
* `factors` evaluates the original knot coefficients using common integer denominators and exact partial sums. For consecutive homogeneous knots $(u,x,d),(v,y,e)$, let $A=ue$, $B=vd$ and $h=uy-vx$. The two weights have numerators $h(3A^2+2AB+B^2)$ and $h(A^2+2AB+3B^2)$ over $12(de)^3$. These are exactly the weights given below. All scale changes and floors are at the same steps as in the original proof.
* `Chords` narrows the possible first and last active knots of a single linear form in the dual estimate. Write $V_i$ for the exact rational polygon knots on the boundary of $C_i=1$ in the earlier notation. A nonempty run of strict activity contains an original polygon vertex, since the form is linear on each edge. Every original vertex between the first and last active knots must be active. Suppose $i<m<j$ and both $V_i,V_j$ are active. In the nonparallel case, expansion in their positive cone gives
$$
 \ell(V_m)>\frac{\det(V_i,V_m)+\det(V_m,V_j)}{\det(V_i,V_j)} .
$$
The two opposite horizontal endpoints cannot both be active. For each original vertex $m$, `active` keeps an upper bound for $10^8\ell(V_m)$ with the same nine units for coordinate rounding as in the older check. `table` evaluates the right side at exact rational knots, multiplies by $10^8$ and floors. It checks monotonicity of these integers for fixed $i,m$ before using binary search to shorten the list of $j$. It only cuts off indices where the comparison precludes activity. All remaining candidate endpoint pairs are checked by the original four-corner estimates.

# Appendix. The twelve-label certificate

## What the accelerated replay uses

The diameter and height-five tests replace several earlier tests. The following notes describe the acceleration in #287308. This program retains its twelve-label checks.

* Integer powers of two in denominators use right shifts for floor division, including on negative integers. The global scale is $2^{24}$ and the local path scale is $2^{22}$. The half-angle parameter denominator is $2^{12}$. Products of fixed powers give the shifts indicated in the code.
* The tests reuse determinants, endpoint projections, values of the same triangle integrals and other repeated quantities. Extrema over angular intervals still account for stationary directions and both endpoints with outward rounding. The tangent index chosen using a cosine is clamped below as before. Its admissibility is checked at the point of use by the polynomial inequalities.
* For a positive-sector upper bound, a candidate whose two positive endpoint supports are both at most those of an already used candidate can be skipped. Its reciprocal fourth-power integral is no smaller. For negative-sector improvements the summands are nonnegative. One may stop a sum at the current best minimum and cap an improvement at the first integer that suffices to prove the strict inequality. Thus changes to search order and these early exits preserve every required bound.
* The numerical archive supplies candidate choices for the verified inequalities, decoded solely as data. It contains no executable instructions for the Python interpreter. The code checks the full enumerations and rejects any unresolved twelve-label profile.

## Record map for this replay

The numbers below refer to the unchanged zero-based indices of the numerical records. The verifier reads an XZ stream in Base85 and then two-byte big-endian lengths. It checks which records are present, consumes the choices, and recomputes the inequalities and all subdivision coverage. Empty records keep the indexing stable. Records 0, 1, 4–8, 11, 21, 22, 26 and 28–31 are unused and empty. None of the omitted tests occurs in the classification. Section names refer to the detailed derivation from [#273321](https://github.com/lefttosolve2/open-math-agents/pull/273321) included below. No external data are needed.

`trees` recursively places a multiset of smaller rooted trees under the root, sorting by size and then lexicographically. At size twelve, 118 trees go to the path check first. Among the others, the shared test `common` excludes 4,644 and explicit checks on two long arms exclude four. The order is for counting and includes some overlap of *methods*. The program checks the counts and aborts on any uncovered tree. The shared test uses only diameter, the height-five subtree arguments and the geometric descriptors documented above. In particular it uses no upper bound on the number of twelve-label examples after a numerical search.

### Short trees

* Rows 2 and 3 (see “one anchor”). For maximum depth six and a common third ancestor for all vertices deeper than three, use the depth-two anchor at angle index at least 768, otherwise the third anchor. Its radius is bounded by the cosine product and, above the cutoff angle, by the cosine of its displacement from that cutoff. Up to two unique first edges can be removed by changing the frame (see “changing the root”). For two edges, row 3 first excludes second angles of index at least 2048 in the original frame. In either case the removed ancestors satisfy the projection bound $\max(0,\max(z,3z/2)+2\sqrt{x^2+y^2})$ for each probe $(z,x,y)$. This uses the three opposite-support estimates in `verify11`.
* [Rows 12–18 and 23–25](#pair-and-path-certificates). For the seven-edge path, split at the second, third and fourth anchor using the outside depth tests described there, with the three-place relaxation explained above. For $6+4$ with at most one label at depth six in the first arm use 23. If the first anchor has exactly one child, use 24 and 25 on either side of index 768, with the third vertex of the long arm as anchor on the low side. For the further exclusion of tree 10887 the first anchor may also have leaf children beside that child. Row 24 already includes them. At low angle the extra leaves lie outside the new anchor subtree. The residual bound in row 25 takes the maximum of the free depth-two bound and the bound for depth three descending from the depth-two parent at angle index at most 768. This permits any number of siblings. Where a leaf test fails with this enlarged bound, the program bisects the first angular interval once and requires the same test to pass on **both** children.
* Rows 9, 10, 19, 20 and 27 (see “bounds on deleted ancestors and their other children”). For $6+4$ after a unique first edge, row 9 excludes the high angle at 1472 and row 27 handles the shifted low case. For $6+3$ use row 10 at 1184 with first-level side leaves allowed. After shifting, row 19 handles the high angle at 640 and row 20 the low angle with the additional sibling group. In the new frame the deleted root has axial component between 1 and 1.45 or 1.30, respectively, and transverse length at most 1.20 or .83. The second case also allows its other children by the blocker ball. The estimates on the top three depths suffice for both shifted pairs.
* Rows 36–43 (see “one first child”). Shift to the unique first child in the remaining height-eight tests, subject to the outside conditions stated above. For the two alternatives the first-angle cutoffs are 1490, 1600. On the shifted side split first at 1110, 1200 respectively, then at 768. These tests use all the inequalities in the original coordinates or all of them after the frame change.

### Four long-arm exceptions

`collect12` matches the full parent lists for $3+8$ either as disjoint paths from the root (index 3446) or with the first child shared and one further leaf at the root (1425). The other two lists describe $4+7$ (4185) and $5+6$ (4532) as simple paths sharing only the root. The code checks the path shapes themselves. The numbers here just locate them.

1. For low angles (see “low angle regions of the two remaining arm pairs”), 32–33 cover either second angle at most 672 for $5+6$. For $4+7$, 34 handles the short angle at most 580 with long angle at least 944. Row 35 handles long angle at most 944, splitting the third angle at 1664. The high part uses the joint radius and direction bound in `ReducedArm`. For $3+8$ (see “two marked paths”) rows 44–50 include the depth-two through depth-five angle cuts and the two outer regions.
2. Rows 51–52 cover the remaining outer regions for $4+7,5+6$ by the support and section tests. For 53–55, use the separable integral bound (see “a separable test for two long arms”) on the central boxes. At fixed azimuth one must have $P_-\le8P_+$ for the integrals of reciprocal fourth powers of support on the two lines at signed unit height. Split the positive integral by the two half-lines. For the negative integral let $B$ be the baseline support dominating the root and $C_i\ge B$ an arm-specific bound. Write $I_H=\int H^{-4}$ on the line at height $-1$. Charge the loss $R_{ij}=\int (C_i^{-4}-\ell_{ij}^{-4})_+$ on $\ell_{ij}>C_i$ for each linear form of arm $i$. Pointwise the maximum of the two losses from $B^{-4}$ is at most their sum. Thus $8P_+-P_-\le I_B+\sum_i(8P_{+,i}-I_{C_i}+\sum_j R_{ij})$. The verifier bounds these costs by polygonal integrals and rational linear estimates, with interpolation and all rounding errors in the adverse direction as specified in [the scale convention](#integer-scales-and-coverage). It checks that every sum falls strictly short. Roots or parents counted twice are allowed in support upper bounds.

### The 118 path checks

For each possible mark, the projection on the negative root axis must reach $1/3$. That requires depth at least four and norms at least $1/3$ along its path. The first axial coordinate is at least $1/9$. The mark has negative coordinate. With the cutoffs of `collect12`, there must be a first crossing at some $k\ge2$ by the mark or by a cutoff of one. Test the crossing point in its meridian, enclosing angle and radius. Axis coordinates and angular cosines are used in separate modes. From both endpoints enclose each intermediate vertex by quadratic completion (see “bounds along a path”). Specifically, if $y_i=q^{-i}a_i$ for a chosen positive $q$, then $\sum_{i=1}^k(y_{i-1}\cdot y_i-q|y_i|^2)\ge0$. The negative quadratic part on interior variables is governed by the tridiagonal matrix with diagonal $q$ and adjacent entries $-1/2$. Its positive leading minors certify the ball bounds. Apply the crossing restrictions and bound every off-spine descendant by its ancestor and by the root.

The 605 distinct profiles in 46 groups are checked by support bounds and section integrals. These include the [additional angular and one- and two-label inequalities](#completing-the-path-checks). Nonnegative multipliers of the blocker inequalities give additional balls for positive-side witnesses by another positive quadratic form. For negative-side improvements take a tangent to the convex reciprocal-power sum and use the fact that each winning label occupies at most one interval of rays after consistent tie breaking. All admissibility, rounding and subdivision tests are repeated. The final row 56 encodes the witness rows and the traversal choices. An unresolved box at the depth limit causes rejection.

## From support planes to a rooted tree

Translate the centroid to zero. Write the solid as the intersection of the half spaces $a_i\cdot x\le1$ of its distinct facets, and $K=\operatorname{conv}\{a_i\}$. The centroid is interior, so these normalizations exist. The perpendicular foot on face plane $i$ is $a_i/|a_i|^2$. Every unstable face in a nondegenerate counterexample must have a foot strictly beyond a different plane, say that of its parent $p$. Consequently

$$
a_i\cdot a_p > |a_i|^2.
$$

The parent has greater norm. Choosing any such parent for each unstable face gives a tree rooted at the unique stable face. Rescale so its normal $e$ has unit length. The counterexample has strict blocking throughout. When a local test relaxes the blocker inequalities to weak inequalities, distinct normals still decrease strictly in norm along each edge away from the root, by the equality case of Cauchy–Schwarz. The program certifies the short and long trees by different methods.

## Centroid restrictions on the polar

Let $s_i(x)=1-a_i\cdot x$. Each $s_i$ has volume mean one. Write $V$ for the volume. On facet $F_k$ put
$$
S_{ki}=\frac{1}{V|a_k|}\int_{F_k}s_i\,dA.
$$
Applying the divergence theorem to $s_i$ times a constant vector, then to $x s_i$, gives $\sum_k S_{ki}a_k=-a_i$ and $\sum_k S_{ki}=3$. In the second identity the term $-a_i\cdot x$ integrates to zero. Thus $-K/3\subseteq K$. We also use $S_{ki}/3\le 2/5$. For any direction $w$, if $A\ge B\ge C$ are the three largest upper estimates for the projections $w\cdot a_k$, and $L$ is a lower estimate for $\max_k(-w\cdot a_k)$, then

$$
6A+6B+3C\ge5L.
$$

Indeed choose the minimizing label $i$. The convex combination for $-a_i/3$ can put at most two fifths of its weight on each of the two largest values.

### Why twelve labels suffice

Suppose there are fewer than twelve faces. Keep the original solid and blocker tree. Adjoin leaves to its root until the tree has twelve vertices. Give each new label a different normal $t e$ with $0<t<1$, avoiding the finite list of original normals. Since $e\cdot x\le 1$ on the solid, each new inequality $t e\cdot x\le 1$ is strictly redundant. Each new label is strictly blocked by the root because $t>t^2$. The normals remain distinct and their norms strictly decrease along the edges. A label need not be a facet from this step onward.

The polar hull stays fixed since $0$ is interior and the segment from zero to $e$ belongs to the hull. All support values, central sections, moments and the centroid are unchanged. Convex representations of $-a_i/3$ can be extended with zero weights on the added labels. For an added normal, express it as a convex combination of the original normals in the hull and average their capped representations. This preserves the coefficient cap. Equivalently the three largest projection upper bounds can only increase, and the actual opposite support is unchanged. The facet integrals and the coefficient argument below concern only the original facets. All subsequent exclusions use only the support bounds, sections, or the labeled tree and its blocking inequalities. Consequently a smaller counterexample would also supply one of the twelve-label cases checked here.

### Why the coefficient cap holds

**Sharp form.** For dimension $n\ge3$ define
$$
 D=\sum_{j=0}^{n-1}r^j,\quad N=\sum_{j=0}^{n-1}(j+1)r^j,\quad
 M(r)=\frac{N}{D((n+1)D-N)},\quad \kappa_n=\max_{r\ge0}M(r).
$$
For each fixed facet count $F\ge n+2$, $\kappa_n$ is the least uniform cap on individual coefficients in convex representations of $-a_i/n$ by the polar vertices of a volume-centered polytope. One may require coefficient zero at $i$. Sharpness is over **all** such polytopes without a stability condition.

For the upper bound keep the exact factor in the localization argument of Appendix A of [PR #224970](https://github.com/lefttosolve2/open-math-agents/pull/224970), as adapted in PR #273321. The two divergence identities above hold with $3$ replaced by $n$. Thus the weights $S_{ki}/n$ suffice if $S_{ki}\le n\kappa_n$, and $S_{ii}=0$.

Write $h=s_k,f=s_i$ and let $E$ be volume expectation. By parallel slicing, $S_{ki}=\lim_{u\downarrow0}E[f1_{h<u}]/u$. Suppose this exceeds $c>n\kappa_n$. For small $u$ put $g=f(1_{h<u}-cu)$, so $Eg>0$. Apply [Kannan, Lovász and Simonovits, Lemma 2.1](https://www.renyi.hu/~miki/KannanLovSimIso.pdf#page=3) to $g\pm L(h-1)$ with $Lu>\|g\|_\infty$. These functions have positive integrals and are lower semicontinuous in the interior. Extend by zero outside, taking the lesser of zero and the interior lower limit on the boundary. The lemma gives a segment with both integrals positive against a nonnegative affine density factor raised to power $n-1$. Trim to the body, which it must enter. The resulting expectation satisfies $E_*g>0$ and $|E_*h-1|<u$.

Parametrize by $t\in[0,1]$ in order of increasing $h$. The density is $q=n(1-t+rt)^{n-1}/D$ with $r\in[0,\infty]$, using limits at infinity. Integrating gives $m=E_*t=N/((n+1)D)$ and $1\le(n+1)m\le n$. As $h(0)<u$, the set $h<u$ has length at most $um/(1-2u)$. Normalize $E_*f=1$. Then $f(0)\le1/(1-m)$, both endpoint values are at most $n+1$ and $(qf)'$ is uniformly bounded for fixed $n$, even as $r\to\infty$. Thus $E_*g>0$ implies $c\le m q(0)/(1-m)+O(u)=n M(r)+O(u)$, a contradiction.

For sharpness take the frustum with sections $(1-t+rt)Q$ at heights $0\le t\le1$, with $Q$ a centered $(n-1)$-polytope with $F-2$ facets (take successive pyramids over a polygon). Translate by the centroid at height $m$. The vertical components of the bottom, top and side polar vertices are $-1/m,1/(1-m),s=(1-r)/(1-(1-r)m)$. Since $s<1/(1-m)$ for $r>0$, any representation for the top requires bottom weight at least
$$
 \frac{s+1/(n(1-m))}{s+1/m}=M(r),
$$
using $(1+n(1-r))D-(1-r)N=n$. The maximum occurs at a positive finite $r$ since $M'(0)=1/n^2$ and $M(\infty)=0$. It is unique. The ratios of the coefficients of $N$ to those of its denominator are $1/(n-j/2)$ through degree $n-1$, then zero. So $N-\kappa_n D((n+1)D-N)$ has at most two sign changes. Each positive maximizer is a root of multiplicity at least two, so Descartes' rule gives uniqueness.

For $n=3$ the maximizer solves $1+6r-6r^2-16r^3-15r^4-6r^5=0$. One has $0.36993<\kappa_3<0.37$. For the lower bound substitute $r=117/250$. For the upper, $37r^4+111r^3-78r^2-15r+11>0$ by expanding at $a=7/15$ and bounding below by $1/25-|r-a|/4+49(r-a)^2$. The original $2/5$ therefore remains valid throughout.

## A section inequality

In linear coordinates $(x,y,t)$ write $Q=P\cap\{t=0\}$. We prove
$$
\int_Q (\max(0,-x))^2\,dx\,dy\le 8\int_Q(\max(0,x))^2\,dx\,dy.
$$
The coordinate $x$ can be any nonzero linear functional on the section. Only a common area factor changes with the choice of the other coordinate.

For $v=(x,t)$ let $H(v,y)$ be the maximum of all the normalized support forms of the solid. It is convex, positively homogeneous and comparable to Euclidean norm. Define
$$
R(v)=\left(\int_{\mathbb R} H(v,y)^{-4}\,dy\right)^{-1/3}
\quad(v\ne0),\qquad R(0)=0.
$$
This is a form of [Ball’s convex body construction](https://pmc.ncbi.nlm.nih.gov/articles/PMC10756892/). Here is a direct proof. Scaling gives positive homogeneity. For $R(v)=R(w)=1$, match the cumulative probabilities of the two continuous positive densities $H(v,s)^{-4}$ and $H(w,s)^{-4}$ by an increasing map $T$. Differentiation gives $T'=(H(w,T)/H(v,s))^4$. If $a,b\ge0$ and $a+b=1$, convexity gives
$$
H(av+bw,as+bT(s))^4\le (a+bT'(s))H(v,s)^4.
$$
Integrating reciprocals with substitution $as+bT(s)$ proves $R(av+bw)\le1$ unless the vector is zero, when the inequality is immediate.

The planar convex body $L=\{R\le1\}$ has centroid zero. For unit $u$ on the circle use $(v,y)=(ru,rs)$, with volume element $r^2\,dr\,ds\,du$. The $v$-moment of the solid is $\int u R(u)^{-3}du/4$, which is three quarters of the first moment of $L$.

For any affine depth on $L$ with minimum zero and maximum $D$, the fraction having depth at least $qD$ is at least $(1-q)^2$ by contracting toward a maximizer. Thus its mean is at least $D/3$. Applying this to all support directions gives $-L/2\subseteq L$. The two radial lengths in any opposite directions therefore differ by a factor of at most two. In $Q$, the substitution $(x,y)=(\pm r,rs)$ makes the two integrals of squared height equal to $R(\pm(1,0))^{-3}/4$. Cubing the radial bound proves the inequality. The constant eight is attained for $-2\le x\le1$, $|y|\le1$, $|t|\le x+2$.

## Bounds on a chain of blockers

For unit direction $u$ and a path from a vertex $a$ to a descendant $b$ at distance $k-1$, multiplying the norm decreases and the final projection gives
$$
u\cdot b\le |a| T_k(u\cdot a/|a|),\qquad
T_k(t)=\cos(\arccos(t)/k)^k
$$
for $k\ge2$. When the left side is positive all angles are acute and sum to at least the angle of $a$ to $u$. Apply concavity of log cosine and its monotonicity. A nonpositive left side already suffices. Use $T_1(t)=\max(0,t)$ for a point itself. The same product without a final projection bounds a descendant's norm from its angle to an ancestor $k$ edges away. The bound is nondecreasing in $k$ since extra zero angles are allowed.

For $k\ge2$ the increasing function $T_k$ is concave. Write $w=\cos(\arccos(t)/k)$ and $C_k(w)=\cos(k\arccos(w))$. Then $T'_k(t)=kw^{k-1}/C'_k(w)$. The roots of $C'_k$ are $\cos(j\pi/k)$ for $1\le j<k$. Pairing opposite roots shows $C'_k(w)/w^{k-1}$ is a positive constant times a product of factors $1-c^2/w^2$ over the positive roots $c$. On $w>\cos(\pi/k)$ this is nondecreasing. Thus rational tangents give certified upper bounds. Their slopes and intercepts are nonnegative. In particular the perspective $rT_k(u/r)$ is nondecreasing in both $u$ and $r$ where $r>0, |u|\le r$.

## Two selected subtrees

The program checks the two-anchor subdivision data before using any descriptor to classify a tree. Each key $(m,j,M,J,e_*,b)$ describes two anchors. For $b=0$ choose two distinct depth-two anchors. For $b=1$ they must share a parent. For $b=2$ the first anchor is at depth three with the second as its parent. Assign the first anchor and all its descendants to the first group. The second group comprises the second anchor and its remaining descendants. Outside these groups and the two anchor parents the maximum depth must be at most $e_*$. Maximum depths within the groups are $m,j$ measured from the root. A multiplicity code of zero allows at most one label per depth. Code three permits arbitrary multiplicity. A code one or two permits that many labels at maximum depth with unrestricted shallower multiplicity.

### Directions and radii

Use coordinates $(z,x,y)$ with unit root $(1,0,0)$. Rotate or reflect so the unit directions of the two anchors have coordinates
$$
b_1=(\cos\theta,\sin\theta\cos q,\sin\theta\sin q),
\qquad b_2=(\cos\theta',-\sin\theta'\cos q,\sin\theta'\sin q).
$$
Their horizontal projections make angle $\pi-2q$ with $0\le q\le\pi/2$. Assign any azimuth to a zero horizontal projection.

For a depth-two anchor $r b_1$, its parent is $(e+v)/2$ with $|v|\le1$ by the root blocker inequality. Its radius satisfies $2r\le\cos\theta+v\cdot b_1$, so write $2r=\cos\theta+\cos\delta$ with $0\le\delta<\pi-\theta$. This gives $v\cdot b_1\ge\cos\delta$. The same reasoning applies to the other anchor. Five scalar intervals for $\theta,\theta',\delta,\delta',q$ therefore cover all configurations.

For a probe $w$ of length $R$ put $f=w\cdot b_1$. On the allowed spherical cap for $v$, the maximum of $w\cdot v$ equals the maximum over $0\le a\le\delta$ of
$$
f\cos a+\sqrt{R^2-f^2}\sin a.
$$
For the minimum use a minus sign and minimize. These extrema also work for the cut unit ball since a maximizing or minimizing point can be taken on the sphere. They are nondecreasing in $f$ and widening $R$ at fixed $f$ widens the bounds. This gives the parent estimates in `Arm.bounds`. A positive lower bound on the anchor projection $rf$ uses the worst horizontal component and largest $\delta$, then the two endpoints of $\theta$. On the region of positive radius, both positive factors are log concave. The directional factor is a sine and cosine combination with second derivative equal to its negative. For the other factor $(\log(\cos\theta+c))''=-(1+c\cos\theta)/(\cos\theta+c)^2\le0$ for $|c|\le1$. Thus the minimum of their product is at an endpoint. If the lower radius may reach zero, the lower projection used is zero. A zero placeholder for a lower estimate is only used to omit a test that needs a positive number.

When the parent is shared, a unit $v$ satisfying both cap inequalities exists. The affine space fixing the two inner products with the original $v$ intersects the unit ball and has dimension at least one. Hence it reaches the sphere. The angle between anchors is at most $\delta+\delta'$. For a cap sum less than $\pi$, `overlap` compares the cosine of its largest possible value to an upper bound on
$$
\cos\theta\cos\theta'-\cos(2q)\sin\theta\sin\theta'.
$$
The code first maximizes $-\cos(2q)$, bounds $\sin\theta'$ in the appropriate direction, and tests both bounds for $\cos\theta'$ in a maximization over $\theta$.

For a depth-three first anchor, its $\delta$ interval instead encodes an independent radius $r\in[0,1]$. The other anchor is its parent. Thus the first radius is bounded by the product of the second radius and the cosine of the angle between anchors. Nonpositive cosine is impossible. The direct $T_3$ bound on the norm from the root also applies. These give `limit` and the bounds used by `Third`.

### Support and section tests

Each subtree supplies upper projections for its parent, its deepest label and its next two deepest labels. For depth $n$ descended from depth two the envelope uses $T_{n-1}$. From depth three use $T_{n-2}$. Unassigned labels use the unrestricted depth bound from the root. For the capped comparison we keep enough copies to bound the three largest projections, repeating a depth estimate when multiplicity permits. Unused slots may overestimate these maxima. The same parent may be counted twice. A missing parent slot in `Third` has zero because the actual parent belongs to the second group. In `support11` the probes have first component $-1$. The root cannot improve the largest three estimates used. A lower estimate in the opposite direction uses the root and the negatives of upper estimates on parent projections.

The section tests use the plane $y=(d/16)z$ and height $H=z+(t/16)x$. In $(H,x)$ coordinates use the rays through $(n-|i|,i)$ for integers $-n\le i\le n$ and their negatives. Consecutive determinants equal $n$. Some probes first align the horizontal axis with the first anchor or opposite the second anchor, including probes with $d=0$. Then one arm uses azimuth zero, the other $2q$, with the signs specified above.

The endpoint of the section along ray $w$ is $w/\max_i(w\cdot a_i)$. For successive rays of heights $u,v$ and positive supports $a,b$ the triangle from zero contributes to the squared height integral
$$
\frac{n}{12}\frac{(ub)^2+ubva+(va)^2}{(ab)^3}.
$$
On the negative side upper support bounds give an inner triangle by convexity. On the positive side use one known linear form with positive lower bounds at both ends. That form remains a lower bound for the support over the whole sector by linearity, giving an outer triangle. Take the best such choice in each sector. Besides the known normals the forms can use their negatives divided by three, which belong to $K$. If no such estimate is available, the section test cannot reject the box. The inequality proved above excludes the box when the negative lower sum exceeds eight times the positive upper sum.

### An improvement when only one label can attain the extreme

Write $H_i$ for the negative support upper estimate at ray $w_i$, and $E_i$ for the estimate without a single deepest label $p$. Wherever $E_i<H_i$ the true support is at most $\max(E_i,p\cdot w_i)$. For each subtree with repeated deepest labels the corresponding improvement is zero. With no label at the deepest allowed level one may use a dummy zero vector in its place.

The function `improve` needs only the interval between the first and last indices with $E_i<H_i$. For at least two such indices, one may move the projected $p$ to increase all interior products while leaving the two horizontal ray products unchanged, until some upper estimate $H_i$ in this interval binds. The interval contains at least one interior ray unless it is a singleton, in which case no gain is used. At a binding index $i$ express $w_j$ using $w_i$ and the adjacent ray $w_k$ toward $j$. The coefficient on $w_k$ is nonnegative. This gives an upper bound on $p\cdot w_j$ via the exact value at $i$ and the estimate at $k$. Combine with $E_j$ and $H_j$. The program takes the minimum gain over possible binding indices. Gains computed independently for the two groups add since their strict improvement sets are disjoint. Each triangle term is a sum of products of nonnegative powers of the reciprocal supports with nonnegative coefficients. Cross terms of simultaneous gains are nonnegative.

## Details of the numerical tests

The following derivations are adapted from #273321. In deciding which records apply, use the record map above and the functions `common` and `collect12`. Some sufficient conditions in the original derivations are weaker in the sense of covering fewer trees. The three-place relaxation and the additional siblings covered in #287308 are justified above. The present calculation uses enlarged profiles only after rechecking their inequalities. The positive and negative signs in section tests refer to the chosen height functional.

### How to check the subdivision

The arm records are written in preorder. In the regular subdivisions used by `replay12`, `replay47` and `replay74`, zero means to bisect a weighted widest interval at the integer midpoint, taking the lowest index on ties. The weights are $(20,20,10,10,14)$ except in `replay74`, where they are $(18,18,30,13,8)$. Function `decision` reconstructs the axis. Other arm records store bisection axes zero to four directly. Both closed children must be checked. In `replay8` and `fringe`, codes 160 to 164 specify the axis for a split at the following two-byte little-endian interior pivot. Other codes from five upwards select a support or section test to recompute. All entries must be consumed. Infeasible radius intervals and incompatible shared parents are discarded directly. Equal descriptors allow interchange of the two anchors, so one can omit boxes strictly in reverse polar angle order.

The angle index $i$ from 0 to $P=4096$ means $2\arctan(i/P)$, with reflection about $\pi/2$ for indices up to $2P$. Thus all endpoint sines and cosines are rational and two angles sum to at least $\pi$ exactly when the indices sum to at least $2P$. The alternate radius coordinate for depth three is $i/(2P)$.

All support bounds use units of $1/S$ for $S=2^{24}$. The minimum of $z\cos a+x\sin a$ uses the endpoints and a possible change of derivative from negative to positive. For the latter use the negative Euclidean norm rounded down. Negation gives the upper bound. Square roots in the cap bounds round upward. A floating estimate in `tangent` proposes a rational $w$ of denominator 1024. Exact positivity of $C'_h(w)$ for $2\le h\le k$ shows $w>\cos(\pi/k)$ by induction on $k$, since all roots but the largest are below the preceding threshold. The derivative and intercept of the tangent are evaluated rationally. Rounding the slope down and adding two units to the truncated intercept covers both errors because the argument is between $-1$ and $1$.

For the projection from a depth-two anchor, `top` bounds $UV/2$ with $U=\cos\theta+\cos\delta$ and $V$ the upper tangent to $RT_k(f/R)$. Besides multiplying independent upper bounds it uses $UV\le(\beta U+V)^2/(4\beta)$ for a chosen $\beta>0$. The linear combination is maximized jointly over $\theta$. For $k=1$ a nonpositive possible projection can always be replaced by zero for the maximum test. In the triangle sums the common factor cancels. Integer division rounds down, an added unit gives an upper bound, and subtracting a unit from a difference of floors is conservative.

### Additional arm tests

The routine `verify11` checks the one-anchor certificates. All of the sector and barycentric inequalities, angular parametrizations and rounding conventions above still apply. In these tests an aligned horizontal frame may use a nonzero value of $d$. In the first alignment the horizontal directions become $(1,0)$ and $(-\cos(2q),\sin(2q))$, by rotating the coordinates through $q$. The other alignment gives $(\cos(2q),\sin(2q))$ and $(-1,0)$. Each section uses $y=(d/16)z$ in the chosen frame, a plane through the centroid for every alignment and every $d$.

A test may allow extra polar vertices, outside the rooted tree being examined, with the following common upper bound on their projections along $w=(z,x,y)$. Put $r=\sqrt{x^2+y^2}$ and set
$$
D(w)=\max(0,\max(z,3z/2)+2r).
$$
For a residual parameter $e<0$ the ordinary bound on all unassigned labels of depth at most $-1-e$ is increased to its maximum with $D$. This accounts for any number of extra vertices satisfying the bound. The barycentric test uses three copies. The extra vertices need supply no linear *lower* bound. Positive $e$ and zero have the old meaning, with no extra vertices. The function `suffix11` rounds $r$ upward by deriving it from the upper bound on $|w|$ and the exact axial coordinate.

#### One anchor

In `SINGLE11`, each key $(m,j,k,e,t)$ uses one anchor of multiplicity type $k$ with all descendants of depth at most $m$, and assigns unrestricted depth at most $j$ to everything outside its subtree. `Residual11` supplies three copies of the free depth-$j$ bound, plus a zero placeholder. The negative $e$ option allows the same extra vertices as above. In `replay_single11` the horizontal frame is aligned with the anchor and $d=0$. The direction code selects a barycentric test, or just a tilt and subdivision count for a section test. Only two of the five interval coordinates are needed. In the first part they are the polar angle $\theta_2$ of the depth-two anchor and its cap parameter $\delta$. This part covers $\theta_2$ at least the angle indexed by $t$.

* For maximum depth six with arbitrary multiplicity and a common depth-three vertex on all long paths, take $t=768$. The depth-two part covers $\theta_2\ge a=2\arctan(3/16)$. For $\theta_2\le a$ the second part uses the common depth-three anchor. The coordinates are now its angle $\theta_3$ and radius $\rho$, with radius index $i$ representing $i/(2P)$. As before, $\rho\le T_3(\cos\theta_3)$. For $\theta_3>a$, the angle between the second and third vectors is at least $\theta_3-a$. Blocking and the second norm at most one then give $\rho\le\cos(\theta_3-a)$. A negative upper bound is impossible. The code also uses this cosine bound when the entire interval is above $a$, maximizing the linear form with coefficients $\cos a,\sin a$. Both ancestors may be included in the free depth-three bound.
* The certificate $(8,2,3,2,2048)$ concerns only the range $\theta_2\ge 2\arctan(1/2)$, or $\cos\theta_2\le 3/5$. It rules out a depth-two anchor with arbitrary multiplicities through depth eight and residual depth at most two. Its use below is before any change of root.

#### Changing the root

The classifier `common` tries the original tree and up to two successive deletions of a root with a unique child. After a deletion it uses only tests permitting extra vertices and having depth bound six, measured from the new root. The deleted vertices must be justified by the bound $D$. All tests apply to the original polar body. There is no assumption that deleting a label would preserve the centroid. Normalize the new root $c$ to unit length by common scaling, and take it as the axial direction. Every remaining vertex is a descendant of $c$ or $c$ itself.

For one deletion let $b$ be the old root. Its axial component is $b_z>1$ by blocking. The direction $-c$ has maximum projection at most $T_7(-1)$ from descendants, with negative projections of $b,c$. Since $-b/3$ belongs to the polar body,
$$
 b_z\le3T_7(-1)\le 3/2.
$$
If the transverse part of $b$ is nonzero, write its direction as $u$. In the direction $-c-u$ the projections of $b,c$ are again negative, so
$$
 b_z+|b_\perp|\le 3\sqrt{2}T_7(-1/\sqrt{2})\le3.
$$
Thus $|b_\perp|\le2$, giving the bound $D$.

For two deletions the original tree has a single initial path $b,p,c$ and depth at most eight. Apply the depth-eight certificate above in the original coordinates. Consequently $b_z\ge 3|b|/5$ in the new coordinates, and $p_z>1$. The direction $-c$ gives $b_z,p_z\le3/2$ as before. In the direction $-b/|b|$ both $b$ and $p$ have negative projection by blocking. Hence
$$
 |b|\le3T_7(-3/5)\le\sqrt{5}.
$$
All three numerical bounds on $T_7$ are checked by the same rational tangents as before. Now $|p|<|b|$ implies $|p_\perp|\le2$, and $|b_\perp|\le4|b|/5\le2$. If $b_z\ge1$ both vertices satisfy $D$ immediately. If $b_z<1$ then $|b_\perp|\le(4/3)b_z$, so $b\cdot w\le b_z(z+2r)\le\max(0,z+2r)$. This proves the required bound also in that case.

## The remaining rooted trees

The verifier `verify_paths12` uses the preceding arm tests, the opposite barycentric bound with coefficient cap $2/5$, and the ratio 8 for second moments on central plane sections. Its additional test localizes the ancestors of a marked label by a quadratic form along the blocker path. The tree setup and opposite barycenter criterion follow the nine-face certificate, [PR 224970](https://github.com/lefttosolve2/open-math-agents/pull/224970).

Write $e=a_0$ for the unit root. For the proof write
$$
T_k(t)=\cos(\arccos(t)/k)^k\quad(k\ge2),\qquad T_1(t)=\max(0,t).
$$
On a path starting at $a$ and ending $h$ edges later at $b$,
$$
w\cdot b\le |w|\,|a|\, T_{h+1}(\hat a\cdot\hat w).
$$
Here hats denote unit directions. This is the cosine-product bound used for the arms. The $T_k$ are nondecreasing in $k$, by inserting a zero turning angle. With the terminal projection omitted, $|b|\le |a| T_h(\hat a\cdot\hat b)$ for $h\ge1$. Thus in direction $-e$, a depth-$d$ vertex has projection at most $T_{d+1}(-1)$. The opposite barycenter criterion gives the following test.

* Some vertex, called the mark, has $-e\cdot a\ge1/3$. Its depth is at least four. All its ancestors have length at least $1/3$.

From the one-vertex tree through size twelve, `trees` forms all rooted trees by placing a multiset of smaller trees under a root. It orders the children by size and, at equal size, lexicographically. For each tree assigned to a path check try each possible mark. Write $z_i=e\cdot a_i$ on the path to the mark, using subscripts for depths along this path. In mode zero choose the root-coordinate cutoffs $c_i$ given in `collect12`. Modes one and two replace some coordinates by angles as detailed below. The first label after the root has $z_1\ge |a_1|^2\ge1/9>c_1=\lfloor S/10\rfloor/S$. The mark has negative root coordinate. There must be a first depth $k\ge2$ where $z_k\le c_k$. If fewer thresholds than path vertices are specified, the last threshold equals 1. Hence the tests only need to consider the listed depths. Prior vertices have $z_i\ge c_i$. Thresholds are arbitrary choices for the cover and need no optimality property.

Fix an anchor $b=a_k$ at this crossing. For each vertex, `lab` records a pair $(i,j)$ where $a_i$ is its last common ancestor with $b$, and $j$ counts edges from $a_i$ to the vertex. Retain the entire multiset of pairs. The tests only use this multiset, the chosen cutoffs, and the maximum distance to a possible mark. Thus `collect12` groups cases with identical profiles. For a group it takes the largest marked depth since this only enters the necessary reach test through a $T_k$ that increases with $k$.

### Bounds along a path

Fix $k$ and write $b=r(\cos\theta,\sin\theta,0)$ in a meridional coordinate system with $e=(1,0,0)$. When $b$ is parallel to $e$, use any such meridian. One box bounds $\theta\in[0,\pi]$ and $r\in[1/3,1]$. A box can be discarded if $r>T_k(\cos\theta)$ throughout, or if $3rT_{d-k+1}(-\cos\theta)<1$ throughout for marked depth $d$.

A bound using the fixed endpoints can enclose the internal vertices in balls. Take $0<q\le1$ and form $d_0=0,d_1=1,d_{i+1}=2qd_i-d_{i-1}$, requiring $d_1,\ldots,d_k>0$. Set $y_i=q^{-i}a_i$. The blocker inequalities imply
$$
\sum_{i=1}^k(y_{i-1}\cdot y_i-q|y_i|^2)\ge0 .
$$
For fixed endpoints, the negative quadratic term on the $k-1$ interior variables has tridiagonal matrix $T$ with diagonal $q$ and neighbors $-1/2$ in every coordinate. Its leading determinant of size $m$ is $d_{m+1}/2^m$, by expansion along the last row, so $T$ is positive definite. Cofactors give $(T^{-1})_{ii}=2d_i d_{k-i}/d_k$. The critical equations give the maximizing points $\bar y_i=(d_{k-i} e+d_i y_k)/d_k$. Substitution gives the maximum
$$
V=\frac{d_{k-1}+2e\cdot y_k-d_{k+1}|y_k|^2}{2d_k}.
$$
By completing the square, the deviations from the maximizing points have total $T$-energy at most $V$. Cauchy–Schwarz in this quadratic form gives
$$
|a_i-q^i\bar y_i|^2\le q^{2i} V\,2d_i d_{k-i}/d_k.
$$
Each choice of $q$ supplies a necessary ball. `Bounds` bounds $|a_i|$ and projections onto probes $w=(z,x,0)$ from these balls, sometimes keeping just a subset. For a tag $(i,j)$ with $j>0$, it bounds projection by applying the cosine-product bound from $a_i$ and independently from the root. When estimating a maximum, `shorten` may omit a tag $(i,j)$ if another $(i',j')$ satisfies $i'\le i$, $j'>0$, $i'+j'\ge i+j$. The latter bound applies to every descendant of $a_{i'}$ through $j'$ edges by monotonicity. The capped barycentric test always keeps multiplicities.

### Using the first crossing

Let $a=a_i=(u,v,\ldots)$ be $h=k-i\ge1$ edges before $b$ and let $M$ be an upper bound on $|a|$. The tangent bound at $1$ gives
$$
a\cdot\hat b\ \ge\ h|b|-(h-1)M.
$$
For $h=1$ this is the blocker inequality. For $h\ge2$ use $T_h(t)\le(h-1+t)/h$. For any $w=(z,x,0)$ with $x\ge0$,
$$
(w\cdot a)\sin\theta\ \ge\
(z\sin\theta-x\cos\theta)u+x\left(hr-(h-1)M\right).
$$
Bound the right side below by minimizing the angular factor and using $u\in[c_i,M]$. Divide a positive lower bound by the upper sine, or a nonpositive one by the positive lower sine when available (either sine gives zero if the numerator is zero). When the sine lower bound vanishes, omit the test for nonpositive numerators, except for a zero numerator with $x=0$. In that exceptional case the zero lower bound is valid because $z\ge0$. Indeed if $z<0$ the nontrivial angular interval contains an angle with positive sine, producing a strictly negative numerator bound. For the division with positive numerator the true sine is necessarily positive by the displayed inequality. For negative $x$ apply this argument to $-w$. Function `Crossing.chain` intersects these bounds with the ball estimates and $|v|\le\min(M,\sqrt{1-c_i^2})$.

For $(i,j)$ with $0<i<k$ and $j>0$, `off` also applies the cosine-product bound from $a_i$ using a partition of its possible polar angles in $[0,\pi/2]$. For each closed interval, an upper bound $C$ on its cosine gives $|a_i|\le T_i(C)$. Omit the interval if $C\,T_i(C)<c_i$. Bound $w\cdot\hat a_i$ above by maximizing $z\cos\alpha+|x|\sin\alpha$ on the interval. Take the greatest remaining upper bound. This permits all azimuths. Assigning 0 if no interval remains is safe because that case is impossible.

### Direction and section tests

For direction $w$ let $M(w)=\max_i w\cdot a_i$. The possible lower bounds on $M(w)$ come from root and path vertices, and also their negatives divided by three since $-K/3\subseteq K$. `captest` takes the three largest upper bounds $A,B,C$ on projections in direction $w$ and a lower bound $L$ on $M(-w)$. It requires $6A+6B+3C\ge5L$.

Function `tailcap` takes the direction $-\hat b$ and divides the support values by $r$. This gives $T_{j+1}(-1)$ as an upper bound for a tag $(k,j)$. For earlier $i$, use the tangent bound just proved to bound $-\hat b\cdot a_i$ (for $i=0$ use $-\cos\theta$), followed by the $j$-step bound, and independently the full path from $e$. These nonnegative upper bounds can be divided by the lower radius. The opposite support divided by $r$ is at least $\max(1,\cos\theta/r)$.

For the section test take $H=z+tx/16$. Probe the rays through $(16(n-|i|)-ti,16i)$ for $-n\le i\le n$, and their negatives. Consecutive determinants all equal $256n$. For one consecutive pair write $u,v$ for the nonnegative heights $|H|$ on the unscaled probes and $a,b$ for positive supports. As in the arm proof, omitting the common determinant divided by 12, the triangle contributes
$$
\frac{(ub)^2+(ub)(va)+(va)^2}{(ab)^3}.
$$
On the positive side, apply the same linear support lower bound at both endpoints of the sector to obtain an outer triangle, and take the best such bound per sector. If none works, skip this test. On the negative side, separate upper bounds on the two supports yield an inner triangle by convexity. A lower negative sum exceeding eight times the upper positive sum excludes the box.

The strengthened section test for the path argument appears below under “Two exposed labels on the negative side”.

The recursive test starts with the whole angle and radius range, bisecting into both closed children whenever some profiles remain. It stops successfully only after all profiles are excluded. Compressed bytes specify which direction and moment tests to try at nontrivial nodes in preorder. Every enabled test is re-evaluated with exact bounds. Missing instructions, unused instructions, and unresolved profiles raise exceptions.

### Integer rounding

All decisions in `verify_paths12` use integers or rational numbers. The scale is $S=2^{22}$. Angles use the same rational half-angle parametrization as the arm proof. The extrema of $z\cos\theta+x\sin\theta$ are bounded using the endpoints, with the negative full norm rounded down if the derivative switches from negative to positive, and negation for the upper bound. Each cosine-product tangent is evaluated at $q=j/512$ with the above positivity check on $d_i$. The Chebyshev cosine value is $d_{k+1}-qd_k$ and the slope is $q^{k-1}/d_k$. Slopes and intercepts are nonnegative. Flooring the scaled slope and increasing the floored scaled intercept by two covers both errors for inputs in $[-1,1]$. Thus `upper` can use independent upper bounds on norm product and dot product, clipping the latter to the allowed interval. The first argument $k=1$ uses the positive part directly.

For the ball estimate, let
$$
D=d_{k-1}+(2/q^k)\,r\cos\theta-(d_{k+1}/q^{2k})r^2.
$$
`green` floors the three coefficients in units of $1/S$. The angular upper cosine replaces $\cos\theta$ in the linear term, rounding the product upward. The scaled quadratic maximum is attained at an endpoint or an interior stationary point checked exactly. Each coefficient error costs at most one unit as $0\le r\le1$ and the upper cosine is at most $1+1/S$. The latter excess, if present, only increases the unrounded linear term. The added seven units cover all three errors and the final floor. The nonnegative multiplier $q^{2i}d_i d_{k-i}/d_k^2$ of $D$ in the squared radius rounds upward. The two coefficients expressing the center as $Ae+Bb$ round down, moving the center by at most $2/S$. Adding four units to the floored square root covers that displacement and the root rounding. `rmax` uses $|Ae+Bb|^2=A^2+2AB\,e\cdot b+B^2r^2$ rounded upward, then adds the enlarged radius. Lower projections round down and upper projections round up. Finally `value` floors $S^2$ times the triangle expression for unscaled supports, implemented by multiplying by $S^6$ with scaled supports. Adding one gives an upper bound.

### Angle cuts along longer paths

The functions `verify12` and `verify_cut12` use the same moment and barycentric tests. The following describes the geometry of their additional subdivisions. An angle specified by an integer index $u$ means the one given by `point(u)`, in particular $2\arctan(u/4096)$ for $0\le u\le4096$. All thresholds below are in these indices.

If a marked path has normals $a_i$, let $\theta_i$ be the polar angle of $a_i$ about its unit root. We can use $a_k$ instead of the usual depth-two anchor. Its depth-$m$ descendants including the anchor itself have the bound
$$
 |a_k|\, |w|\, T_{m-k+1}(\hat a_k\cdot\hat w).
$$
As a result, the `Third` class with length parameter $m-k+3$ works at any of the depths used below. The ancestral vertices are included separately in the residual bound. For $k=1$ the radius is at most $\cos\theta_1$. For $k\ge3$ it is at most $T_k(\cos\theta_k)$. At $k=2$ we continue to use the original cap parametrization.

Suppose also $\theta_{k-1}\le a$, with $a<\pi/2$. For $\theta_k>a$ we have $|a_k|\le\cos(\theta_k-a)$ by blocking. For $\theta_k\ge2a$ and $k\ge3$ we use the stronger
$$
 |a_k|\le \cos(a/(k-1))^{k-1}\cos(\theta_k-a).
$$
Indeed, writing $u=\theta_{k-1}\in[0,a]$, the angular decrease through the first $k-1$ steps gives the same expression with $u$ in place of $a$. On the interval where the last cosine is positive the logarithmic derivative is $-\tan(u/(k-1))+\tan(\theta_k-u)$, nonnegative since $\theta_k\ge k a/(k-1)$. No feasible configuration can have that cosine nonpositive. The routine `limit12` implements these bounds, using the stronger one only if the box is entirely in the indicated range. A negative projection upper bound leads to exclusion of positive radii. As usual, every angular tangency is evaluated by rational bounds.

#### Pair and path certificates

For ordinary pair tests with residual depth $e\ge0$, `PAIR12` uses the earlier descriptors. In the $e=4$ test the residual vertices must include at most one vertex of depth four, and at most two of depth at least three. Hence the top three upper estimates for residual labels can use depths $4,3,2$. In the split $6,4$ test, the first subtree starts at depth two and all its deeper labels must have one common depth-three ancestor. The two records divide at $\theta_2=768$. In the low-angle record the first anchor changes to that depth-three label, so its original first two ancestors are included in the free depth-two bound. Each pair of equal arm descriptors has the original ordering symmetry.

The keys in `GAP12` are $(m,k,M,t,u,L,e)$. The selected path anchor is at depth $k$, has angle at least $t$, and if $k\ge3$ its immediate predecessor has angle at most $u$. Within its subtree the maximum depth is $m$ with multiplicity code $M$. When $M=0$, it suffices that there be at most one vertex of depth $m$ and at most one of depth $m-1$. All others then use depth $m-2$ or less, so the top three estimates still work. The test aligns the meridian with the anchor and applies the specified direction or tilt in that frame. The ordinary remaining labels are covered by the list $L$, while a negative $e$ supplies an additional bound for deleted labels explained below.

Each group $(i,d,w,s)$ in $L$ bounds labels of depth at most $d$, with at most $s$ labels at depth $d$ if $s<3$. With $i=0$ it uses the usual free depth bound. Otherwise all these labels descend from the path vertex at depth $i$ with polar angle at most $w$. In any probe direction $v$ this ancestor's unit direction has dot product at most
$$
 f=\max_{0\le\theta\le w}\bigl(v_z\cos\theta+|v_\perp|\sin\theta\bigr)
$$
and its length is at most one. Thus the directional estimate can be reduced to $|v|T_{d-i+1}(f/|v|)$ if smaller. For $d=i$ this uses the nonnegative part. The same rules apply to positions assigned depth $d-1$. The top three bounds from all groups are sorted together. For the improvement step, all groups after the first allow arbitrary multiplicity, so an improvement from deleting one position can occur only if the first group has a single possible deepest vertex and its estimate strictly exceeds all the others. It is the same label on every affected ray.

In the depth-seven test of `common` take a path of depth seven. Write $X_i$ for the depth multiset of labels outside the subtree rooted at the path's $i$th vertex, counting its ancestors as outside. The test requires $\max X_4\le5$ and one of the following alternatives.

1. $\max X_2,\max X_3\le3$ with at most one three in $X_2$.
2. $\max X_3\le3$ with at most two threes in $X_3$. Depths six and seven have at most one label each in the whole tree.
3. $\max X_2\le2$, $\max X_3\le4$ with at most two fours in $X_3$. Depths six and seven have at most one label each in the whole tree.

Take $b=1088$ for the first two alternatives and $b=896$ for the third. First use the anchor at depth two if its angle is at least $b$. Otherwise use depth three if its angle is at least $768$. Otherwise use depth four. In the second step of alternative 1 every additional depth-three label outside the new subtree descends from the previous depth-two anchor and can use its angle bound. The same holds for depth-four labels in the second step of alternative 3. In the last step any outside depth-four or depth-five label comes from the depth-two or depth-three anchor. The three groups allow arbitrary depth three, depth four from the depth-two anchor at angle at most $1088$, and depth five from the depth-three anchor at angle at most $768$. These groups cover all the stated cases.

#### Bounds on deleted ancestors and their other children

As before, no vertex is actually removed from the convex body. Normalize the new root $c$ to unit length and use it as the axial direction. Write $E$ for the original root after rescaling. With two steps denote the intermediate label by $p$. In both cases the earlier polar angles are measured against $E$. If the angle between $E,c$ is bounded by $a$, then
$$
 |E|\le E_z\sec a,\qquad |E_\perp|\le E_z\tan a.
$$
Let $h$ be the maximum permitted depth below $c$. Other than the old ancestors we allow direct children of $E$, and in some two-step cases also direct children of $p$. These have depth at most two in the original tree, hence projection at most $|E| T_3(-1)=|E|/8$ in direction $-\hat E$. The old ancestors have nonpositive projection there by blocking. The projection of $-E/3$ is larger than the bound for these side labels, so
$$
 |E|\le 3T_{h+1}(-\cos a).
$$
Similarly in direction $-c$, any such side label with parent $b$ has projection at most $(|b|-b_z)/2$. Here $|b|\le|E|$, $E_z\ge\cos a$ since $|E|\ge1$, and $p_z>1$ when present. With one step $E_z>1$.

The code `facts12` uses the following angle and numerical bounds, with all displayed terminating decimals exact. A dash signifies no side labels.

| Steps | $h$ | angle cutoff $a$ | $\lvert E\rvert$ preliminary | $\sec a$ | $\tan a$ | side parents |
|---|---|---|---|---|---|---|
| 1 | 5 | 1088 | 1.66 | 1.153 | .580 | $E$ |
| 1 | 6 | 1472 | 1.94 | 1.297 | .826 | – |
| 1 | 6 | 1184 | 1.85 | 1.184 | .632 | $E$ |
| 2 | 4 | 768 | 1.34 | 1.073 | .390 | $E,p$ |
| 2 | 5 | 1088 | 1.66 | 1.153 | .580 | $E,p$ |

The preliminary bounds put every allowed side label's projection in direction $-c$ below $T_{h+1}(-1)$, or below the rational upper estimate for it. Thus the projection of every old ancestor on $c$ is at most three times that estimate. For $h=5$ and $6$ we get $1.27$ and $1.45$ respectively. For $h=4$ we only need the case of at most two labels at depth four. Side labels have projection below $1/4$ in direction $-c$. The three largest projections are consequently bounded by two depth-four estimates and a depth-three estimate. Their capped average is below $1/3$, impossible. The high-angle alternative for this case uses a depth-two anchor under depth limit six, with all other labels at most depth two.

For a probe $(z,x,y)$ set $g=\sqrt{x^2+y^2}$ and $r=\sqrt{z^2+g^2}$. The negative parameters in `suffixX` implement the following bounds.

* Parameter $-2$ concerns the deleted root $E$ after one step, with $h=6$. For the $6+4$ test the upper bound is $D=\max(z,1.45z)+1.20g$. The high-angle test at the original depth-one anchor has depth limit seven and at most depth one outside.
* Parameter $-6$ concerns the simple pair $6+3$ after one step with angle bound $1184$. Any other children of $E$ have projection on $-c$ bounded by $1.45(1.184-1)/2<1/4$. The three largest estimates are bounded by descendant depths $6,5,4$, so the capped barycentric test gives $E_z\le1.30$. Use $\max(0,\max(z,1.30z)+.83g)$ for $E$ and $1.30(1.184r+z+.632g)/2$ for its other children. The original high-angle depth-one test uses the unique highest two levels, of depths seven and six. In the new coordinates the long arm is tested at its second anchor for angles at least $640$, otherwise at its third anchor. In the latter case the old upper bound still applies to deleted labels, and the free group allows one depth-three label and any number of depth two outside the anchored subtree.

The classifier `common` checks the tree assumptions explicitly. For overlapping groups it suffices that every label can be assigned to a valid group. Every upper bound on extra labels can be repeated three times. Projections are rounded in units $1/S$ as before, and the transverse length $g$ is bounded above from the upper estimate for $r$ and the exact $z$.

### Low-angle regions of the two remaining arm pairs

The two remaining rooted trees of depth at most seven have two simple arms. The first two records of `verify_cut12` exclude $6+5$ whenever either second angle has index at most $672$. For $7+4$, `replay47` excludes the region where the short arm has second index at most $580$ and the long arm at least $944$. In all three tests the arm with small second angle uses a depth-three anchor, with the first two vertices included in the free depth-two group. The other arm uses an ordinary depth-two anchor. The second angle and radius bound are as in `limit12`.

It remains to explain `replay74`, which excludes $7+4$ whenever the long arm has second index at most $944$. In the long arm put $a=2\arctan(944/4096)$. Up to third angle index $1664$ apply the same test. For the higher range, the code verifies the endpoint is at least $3a/2$. It compares cosines by squaring the positive sides using
$$
 \cos(3a/2)=\frac{4096\cos a-944\sin a}{\sqrt{4096^2+944^2}} .
$$
Writing $\theta$ for the third angle, the derivative argument for `limit12` shows that the radius of the depth-three anchor has the form
$$
 \rho=t C\cos(\theta-a),\qquad C=(1+\cos a)/2,\qquad 0<t\le1 .
$$
An interval entirely at $\theta\ge a+\pi/2$ is impossible. Otherwise the radius index now bounds $t$, scaled by $2P$.

The `ReducedArm` bounds use this representation. For a positive lower estimate on the third normal's dot product, take the lower endpoint of $t$ and the lower horizontal contribution, then minimize the product of the two positive trigonometric factors at the angular endpoints. Both factors are log-concave wherever positive and the bound is omitted when positivity fails. For an upper estimate along a ray, write $f(\theta)$ for the dot product of the anchor's unit direction with the ray, $r$ for the upper ray length, and $(A,B)$ for the scaled tangent coefficients as before. Apart from positive constants the result must bound
$$
 \cos(\theta-a)\, (A r+B f(\theta)).
$$
One estimate multiplies separate upper bounds. For any positive integer $b$, another upper bound is
$$
 \frac{1}{4b}\left(A r+\max_\theta(B f(\theta)+b\cos(\theta-a))\right)^2.
$$
This follows by squaring the difference, and it is safe to replace a negative parenthesis by zero because the two factors on the feasible set are nonnegative. The maximizing linear trigonometric expression uses the same endpoint and derivative tests. In code $b$ is `beta`, chosen by dividing the upper bound for the second factor by the upper bound for the first. The choice need only be positive. The other arm, projections, sector sums and improvements are unchanged.

### Additional depth-eight certificates

The numbering of angles, the free bounds and the residual group conventions are as in the earlier angle cuts. The tests are in `verify8`. Here `covered8` includes the cases of `paired8`, which also require the separate central dual verification.

#### One first child

Suppose the unique first child is $c$. Consider the following two cases.

1. The tree at $c$ is a pair of simple paths of lengths seven and three. The extension to the additional shapes is detailed in the record map and the height-eight conditions above.
2. There is a path at $c$ of length seven for which all labels outside the subtree through path position $i$ have depth at most $i$ relative to $c$, for $i=2,3,4$.

Take respectively the first-angle cutoffs $1490,1600$. The first two records in `PATH8` exclude the high alternatives, including all descendants of $c$ and allowing depth one outside. In the low alternatives normalize $c$ to unit length as before. The deleted root $E$ has $E_z>1$. In case 1 the capped barycentric test looking down the axis bounds $E_z$ by
$$
 \frac35(2T_8(-1)+2T_7(-1)+T_6(-1))\le 1.48.
$$
In case 2 use $3T_8(-1)\le1.60$. Multiplying by the corresponding tangent bound gives $|E_\perp|\le 1.25,1.50$, respectively. The checks are in `facts8`, and `Gap8` adds three copies of the resulting upper projection bound for $E$, clipped below by zero, to the residual list.

In the new frame, test the long path's second angle against $1110,1200$ respectively. Use this anchor above the threshold. Otherwise use depth three if the third angle has index at least $768$, else depth four. In case 1 the depths outside the anchor subtree are at most three, with only one possible three except in the depth-four test. In case 2 any outside label of depth three in the second test or four in the third test comes from the preceding anchor with its indicated angle bound. Other outside labels have depth at most two or three respectively. These are the records with last parameters $-7$ and $-8$.

#### Two marked paths

There are simple arms of lengths eight and three, either disjoint away from the root, or sharing their first vertex and accompanied by one more direct child of the root. The classification requires twelve labels, depth eight, two labels at depth three, and two separate simple subtrees rooted at depth two, with all other labels of depth at most one. A shared first parent can be counted twice. The additional child is bounded by a free depth-one estimate.

When the short second angle has index at most $700$, test the long path at depth two if its second angle has index at least $1336$, else depth three if the third angle reaches $1120$, else depth four if the fourth reaches $768$, and depth five otherwise. In the first three tests the short terminal uses the residual group $(2,3,700,1)$ based on the **short** second angle, with free depth two for other short labels. For depth four the long third vertex is covered by $(2,3,1336,3)$ based on the **long** second angle. For depth five all outside labels of depth at most three are free, and the long fourth vertex descends from its third vertex with angle at most $1120$.

Now take the short second index at least $700$. If the long second index is at least $1610$, use `check11` with parameters $(3,8,0,0,1,0)$, ignoring any constraint that the two first parents coincide. The only region omitted by `zone8` satisfies the following inequalities in angle indices. The half-azimuth parameter is $q\le864$, the short and long second angles are $a\in[700,3584]$ and $u\in[1610,3584]$, their respective cap angles $d,v$ are at most $1408$, $a+d\le4320$, and $u+v\le4224$. In addition $u\ge1740$ for $q>500$, and $u+v\le4140$ for $q\ge640$. This omission requires the central dual test. Here and in the next test a non-midpoint subdivision carries its pivot as two little-endian bytes, with the strict interior check in `replay8`.

For the remaining long second indices at most $1610$, use the long third anchor when its index reaches $1088$. Below that, switch to depth four at fourth index at least $768$, or to depth five otherwise. The depth-four test permits one free depth-three label (the short terminal), with the long third vertex covered by $(2,3,1610,3)$. The depth-five test reuses the previous depth-five certificate because $1088\le1120$.

#### The long third anchor

Let $a$ be the actual angle with index $1610$, $e$ the unit root, $p$ the long second label, and $b(t)=e\cos t+u\sin t$ with $u$ the unit horizontal direction of the third label. Its angle is $t$ and its radius is $\rho$. Put $C=(1+\cos a)/2$. Maximizing over the second angle $s\le a$ gives the support function for $p$ in unit directions of polar angle $t$,
$$
 F(t)=\max_{0\le s\le a}\cos^2(s/2)[\cos(t-s)]_+
 =
 \begin{cases}
 \cos^3(t/3),&t\le3a/2,\\
 C[\cos(t-a)]_+,&t\ge3a/2.
 \end{cases}
$$
The maximum follows by the logarithmic derivative argument for the earlier angle cut. Blocking gives $p\cdot b(t)\ge\rho$, so write $\rho=\lambda F(t)$ with $0<\lambda\le1$. The long radius variable in this branch indexes $2P\lambda$. Boxes past $a+\pi/2$ are impossible. The test `outer8` compares against $3a/2$ by squaring the cosine formula, using its checked positive numerator. For $t<3a/2$ the lower cosine in `size8` is verified by $4x^3-3x\le\cos t$ on the increasing branch $x\ge1/2$. Upper cosine-cube bounds use the earlier tangents.

On its positive interval $F$ is decreasing and log-concave. The two formulas have equal logarithmic derivatives at the junction. For lower third-label projections the endpoint rule therefore applies as in the earlier reduced-arm test, with zero used only where the lower bound is omitted. For upper descendant projections use the same product and squared-sum bounds with $F$ in place of the former cosine factor. Use the exact linear trigonometric expression for $F$ if the whole interval starts at or beyond $3a/2$, restricted to feasible angles. Otherwise bound $F$ by a tangent for $T_3(\cos t)$ on the entire interval. The three highest descendant estimates correspond to $T_6,T_5,T_4$.

Two more bounds on $p$ enter `Anchor8`. First, $|p|\le1$ and $p\cdot b(t)\ge D$, where $D$ is a nonnegative lower bound on $\rho$. For a direction $w$ of length $r$ and $h=w\cdot b(t)$, the support of this spherical cap is $r$ if $h\ge Dr$, otherwise
$$
 Dh+\sqrt{(r^2-h^2)(1-D^2)}.
$$
This follows by maximizing the component along $b(t)$ and the orthogonal component in the unit ball. It is nondecreasing in $r,h$ on the valid domain. Negating the probe also gives a lower bound.

Second, let $t_0$ be the angle at the left box endpoint. Only for $t_0>a$ use the additional restriction
$$
 p\cdot b(t_0)\ \ge\ \lambda C\cos(t_0-a).
$$
Indeed $p\cdot b(t)\ge\lambda C\cos(t-a)$, and
$$
 (p\cdot b(t_0))\cos(t-a)-(p\cdot b(t))\cos(t_0-a)
 =\sin(t-t_0)\big((p\cdot e)\sin a-(p\cdot u)\cos a\big)\ge0
$$
by the polar angle restriction on $p$. The needed cosines are positive. For any $g\ge0$ and lower bound $L$ on the right side,
$$
 p\cdot w\le |w+g b(t_0)| F(\angle(e,w+g b(t_0)))-gL,
$$
with zero substituted for the first term at the zero vector. The function `cap8` takes several nonnegative multipliers in each selected direction. It rounds the axial and transverse components of the shifted vector upwards, which is valid because all candidate second labels have nonnegative axial coordinate and the support maximum aligns their horizontal part. It also rounds the resulting length $U$ upwards at fixed axial coordinate $Z$, thus increasing the transverse length to $\sqrt{U^2-Z^2}$. The same rule at $-w$ supplies lower bounds. The long first vertex, along with any extra first-level label, uses the ordinary free depth-one bound.

## A separable test for two long arms

This test applies to $(p,11-p)$ with $p=3,4,5$, where the lengths count non-root labels. For $p=3$ it also permits the two depth-one labels to coincide and an extra arbitrary depth-one label. Upper estimates may count a common label twice. For $p=4,5$ the test applies after the low-angle tests above. The function `covereddual` accepts only two simple arms meeting at the root, of the two stated lengths, for these last two cases.

The remaining parts of parameter space are split into outer and central regions. The outer proofs in `fringe` for $p=4,5$ use the previous geometric tests with the same bisection format. In addition a byte $160+i$ gives an interior integer split of coordinate $i$ read in little-endian order from the next two bytes. The initial lower angle indices of the short and long arms, respectively, are $(580,944)$ for $p=4$ and $(672,672)$ for $p=5$. `zone` lists all the restrictions for bypassing an outer test. The outer tests for $p=3$ are specified separately. What follows proves that the central regions can all be discarded.

### Splitting the loss in the negative integral

Write $s=+1$ for the short arm and $s=-1$ for the long one. The coordinates of the unit depth-two direction are $(\cos\theta,s\sin\theta\cos q,\sin\theta\sin q)$. On the plane $y=dz$ take height $H=z+\tau x$. The parameter $\tau$ is the first component of `BASIS` divided by $Q=10^7$. We have $|\tau|<1/4$, $0\le d\le1$. For each interval of $q$ both arms use the same plane and height. The choice of $d$ is a rational number of denominator $Q$.

Use $h=\max_i a_i\cdot w$ as support. In coordinates $(H,x)$ write $P_\pm=\int_{\mathbb R} h(\pm1,x)^{-4}\,dx$. These are four times the respective squared-height integrals, so $P_-\le8P_+$. Split $P_+$ into halves $P_{+,i}$, one for each arm $i=0,1$, on $s x\ge0$.

On the negative side use $w(u,x)=(-u-\tau x,x,d(-u-\tau x))$, $u\ge0$. For any positive homogeneous function $B$ on this half-plane, positive off zero, let $I_B=\int B(1,x)^{-4}\,dx$. We choose a convex piecewise-linear $B$ dominating the root. Independently for each arm pick another convex piecewise-linear $C_i\ge B$. For each linear form $\ell=a_j\cdot w$ belonging to arm $i$, put
$$
R_{ij}=\int_{\ell(1,x)>C_i(1,x)}(C_i(1,x)^{-4}-\ell(1,x)^{-4})\,dx.
$$
Include the optional extra first label in the longer arm. Pointwise the inverse fourth power of the maximum of $C_i$ and its arm's forms is at least $C_i^{-4}$ less the sum of these losses, and at most $B^{-4}$. The minimum of the two inverse powers is at least their sum minus $B^{-4}$. It is also a lower bound for the true inverse fourth power because these maxima include a bound for the root. Hence
$$
0\le8P_+-P_-\le I_B+\sum_{i=0}^1
\left(8P_{+,i}-I_{C_i}+\sum_j R_{ij}\right).
$$
The right side can be bounded separately in the two pairs $(\theta,\delta)$ for a common interval of $q$. Each $C_i$ may depend on the box for that arm.

### Choosing polygons and integrating a linear estimate

The pairs in `BASIS` divided by $Q$ give freely chosen row forms in $(u,x)$. Define $B$ as the maximum of the forms $\pm 0.35 x$, the average of the two final row forms and $0.84$ times each average of consecutive forms on the same arm. For $C_i$ replace $0.84$ for that arm by $W/100\ge0.84$. This cannot decrease a positive maximum. The opposite horizontal forms already dominate $-u-\tau x$. The code computes the successive vertices of the unit polygon on $u\ge0$ by the upper envelope of lines of sorted slopes, checks the supports at each vertex, checks positive determinants and divides each edge into $n$ segments. Positivity follows also from the horizontal forms for $x\ne0$ and the final average for $u>0,x=0$.

For a positive piecewise-linear gauge $C$, write successive boundary knots as $V_j=(a,x),V_{j+1}=(b,y)$ with $C=1$, $D=ay-bx>0$. Along the segment $V(t)=(u(t),x(t))=(1-t)V_j+tV_{j+1}$ the derivative of $x(t)/u(t)$ is $D/u(t)^2$. Therefore the measure $C(1,x/u)^{-4}\,d(x/u)$ is $Du(t)^2\,dt$. The integral of a linear interpolant with respect to it uses endpoint weights
$$
D(3a^2+2ab+b^2)/12,\qquad D(a^2+2ab+3b^2)/12.
$$
This covers unbounded end intervals by limits. We use the weights first to integrate $C_i^{-4}$.

The strict activity set of $\ell$ is an interval of slopes, since $C_i$ is convex. If nonempty it contains a knot by linearity on each segment. Suppose the first and last active knots are $V_l,V_r$. Every segment between them is active. On this whole range choose a positive piecewise-linear homogeneous $T$, with positive value $t_j$ at each knot. The code takes the maximum of one and a scaled reference form there. Convexity of the inverse fourth power yields
$$
 C_i^{-4}-\ell^{-4}\le C_i^{-4}-5T^{-4}+4\ell T^{-5}.
$$
The last two terms integrate via the same weights on $V_j/t_j$ using the linear interpolant of $-5+4\ell(V_j/t_j)$. For either neighboring segment with a single active endpoint use the tangent at $C_i$. On $C_i=1$ this bounds the loss by $4(\ell-1)_+$, itself bounded by its linear endpoint interpolant. At most one endpoint contributes on each such segment. This handles the case $l=r$ too.

Thus for every possible pair $l\le r$ we obtain an affine upper estimate
$$
 a_j\cdot w(U,X)+C_0
$$
using sums of weights and weighted coordinates. In `factors` partial sums give these coefficients by adding `before[l]` and `after[r]`. The former subtracts the prefix before $l$ and includes the left edge allowance. The latter adds the prefix before $r$ and the right edge allowance. We maximize also against zero for an empty activity interval. The filter `active` retains all possible active knots using the single-label bounds from the chain argument, with $\cos\theta+\cos\delta$ and the directional projection bounded independently.

### Bounding all four corners together

For such an estimate write $(z,x,y)=w(U,X)$, and bound its length by $R$. The first label has projection at most $(z+R)/2$. For a label at depth $k+1$, $k\ge1$, set
$$
Y=\max_q(s x\cos q+y\sin q),\quad f=z\cos\theta+Y\sin\theta.
$$
Use a fixed upper tangent $A+B t$ to $T_k$ for $k\ge2$, or $(A,B)=(0,1)$ for $k=1$, with positive part taken if necessary. We may bound its projection by the positive part of
$$
 F(\theta,\delta)=\tfrac12(\cos\theta+\cos\delta)(A R+B f).
$$
Write $M=\max(0,\max f)$, $N=\max(0,\max f')$ across this $\theta$ interval, $H_0=A R+B M$ and $E=H_0+2B(M+N)$. In our central boxes both angles are between zero and $\pi/2$. Direct differentiation gives $F_{\theta\theta}\ge-E/2$ and $F_{\delta\delta}\ge-H_0/2$.

On an interval of width $b$, a function with second derivative at least $-K$ is bounded above by its linear interpolant plus $K b^2/8$, by adding a quadratic to make it convex. Applying this twice gives an upper bound by the bilinear interpolant of the corners plus
$$
\frac{E(h-l)^2+H_0(v-u)^2}{4P^2}
$$
for angle index intervals $[l,h]$ and $[u,v]$. Indeed each angle width is at most $2/P$ times the index width. Taking positive parts at corners is safe. Maxima of estimates are bounded by the same interpolation of corner maxima, with errors included. The code `charges` adds those estimates across all labels and subtracts $I_{C_i}$ at each corner.

### Positive sectors and interpolation

For one arm use rays in $(H,|x|)$ order from $(1,0)$ to the horizontal endpoint $(0,Q^2)$. The program checks orientation and nonnegative coordinates. In each sector fix one support form among root, parent, anchor. A positive lower estimate is needed on both endpoints of that sector. For a ray $(z,sx,y)$ with $x\ge0$, $y=dz$, use
$$
 f=z\cos\theta+\min_q(x\cos q+y\sin q)\sin\theta,\qquad
 g=f\cos\delta-\sqrt{R^2-f^2}\sin\delta .
$$
Here $R$ bounds the length. For the parent require $f>0$, $g\ge0$ at all four corners and use $(z+g)/2$. Indeed these conditions imply $f\ge R\sin\delta$ throughout by the endpoint minimum for a positive sinusoid. The cap bound then applies. The function $g$ is separately concave there. We have $g_{\delta\delta}=-g$ and $g_{\theta\theta}\le-g$ since $f^2+(f')^2\le R^2$. At a zero radicand the possible cusp has downward derivative jump. The code checks that the rounded coefficients respect this norm condition. For the anchor the positive lower estimate $(\cos\theta+\cos\delta) f/2$ is separately log-concave as before. A positive parent lower estimate, being separately concave, is also separately log-concave.

For successive rays of determinant $D$, heights $a,b$ and lower values $U,V$, the contribution to $P_+$ is at most
$$
 D\frac{(a V)^2+a V b U+(b U)^2}{3(UV)^3}.
$$
This is a sum of inverse monomials in positive separately log-concave functions, hence separately convex. It is therefore bounded above by the bilinear interpolation of its four corners, with the same interpolation weights as for the negative losses. The bilinear weights use the angles themselves. The index differences enter only to bound the angle widths. Thus for a fixed list of sectors we only need the maximum of four **combined** corner scores. We can then take the smallest such maximum for the different lists. Trigonometric floating estimates only propose these rational rays or the plane. The signs, order and support estimates are recomputed with integers.

### Integer scales and coverage

The coefficient unit is $1/L$ with $L=10^8$. Each of the two triples in `factors` is floored componentwise in these units and given five extra units in the constant. Indeed a unit error in $U$ changes the projection by at most $1+|d|\le2$ and one in $X$ by at most $1+|\tau|(1+|d|)<2$, since all normals have length at most one. `lift` floors the resulting axial and third coordinates and adds three units to the combined constant. For the knot filter nine units more than cover the analogous coordinate errors. The trigonometric extrema round outward. The correction for interpolation and the scaled product at the corners each round down with a total allowance of two units. The negative integral is subtracted after flooring, the common $I_B$ is rounded up, and the positive integrals round up.

`qcuts` lists adjacent closed intervals covering the full central azimuth range. `rectcap` clips boxes only by the central restrictions, using lower endpoints in the tests on sums of indices. Subdividing $[0,4096]\times[0,2048]$ therefore covers every required pair. Bytes 0 and 1 specify midpoint subdivisions and other bytes specify $W,n$. The endpoints belong to both neighboring intervals. In particular the interval ending at 500 includes the lower long-arm cutoff of 1610 for the entire slice at 500. The interval starting at 500 can use 1740. The same reasoning applies at 600 and 640. The main verifier calls `verify8` for the outer tests on $3+8$ and `checkdual` for all three central regions. Each leaf must yield a valid estimate, every byte must be read, and for each azimuth interval `jointcheck` requires the common integral plus the two upper scores to be strictly negative. This contradicts the section inequality.

## Completing the path checks

Function `verify_paths12` enumerates all rooted trees on twelve labels using the recursion above. Every remaining tree must be covered by the earlier tests or by a complete path check. The path check takes all trees of height at least nine and 54 additional trees of height eight. Zero-based tree indices only choose which tests to use. They do not certify any case. The argument through `tailcap`, including the mark and the ball enclosures, applies unchanged except for the extra choices below.

### Angular thresholds and branches

Mode 0 uses the first root-coordinate crossing. In modes 1 and 2, keep the bound $z_1\ge1/9$ and from depth two use the first $k$ with $\hat a_k\cdot e\le c_k$. This exists since the mark has negative root coordinate and the list either reaches its depth or ends in 1. Choices may depend on the particular mark, since every possible mark is examined. For $2\le i<k$ this gives $z_i\ge c_i |a_i|\ge c_i r$ with $r=|b|$. Function `set_angles` uses the lower box endpoint of $r$ rounded down to eighths and puts no further root-coordinate restriction on $b$. It checks the angle of $b$ directly. In mode 2, `earlier` may also reject a crossing if a previous angular threshold precludes the mark. Indeed at each $2\le i<k$ there must be some $t\in[c_i,1]$ with
$$
3T_i(t)T_{d-i+1}(-t)\ge1.
$$
Here $d$ is the marked depth. Bound each factor at its maximizing endpoint in successive closed subintervals of width at most $1/128$. If $c_i=1$, a later first crossing is already impossible.

For some tags with $0<i<k$ and $j>0$, `Sharp` bins $|a_i|$ into intervals $[v,t]$ of length at most $1/32$, or $1/128$ for a finer test. It intersects with known radius bounds. In such a bin the previous coordinate lower bounds can be strengthened to
$$
z_i\ge v(iv-i+1),\qquad z_i\ge c_i v\quad\text{for an earlier angular threshold.}
$$
The first follows from $|a_i|\le T_i(z_i/|a_i|)\le(i-1+z_i/|a_i|)/i$. The right-hand side of the bound for $z_i$ increases wherever positive, and $z_i\ge0$. For $i=1$ this is simply the first blocker inequality.

Write $a_i=(z_i,x_i,\ldots)$ and $h=k-i$. For any valid tangent $T_h(s)\le A+D s$ with $D>0$, $A\ge0$, the path to $b$ gives
$$
a_i\cdot\hat b\ge (r-A t)/D.
$$
Use this and the tangent at 1 to bound $x_i\sin\theta$ below by subtracting an upper bound on $z_i\cos\theta$. Divide by an upper sine for a positive numerator, or a positive lower sine for a negative one. A zero numerator is used only if the sine lower bound is positive. Also use $|x_i|\le\sqrt{t^2-(z_i^{\rm low})^2}$. These intersections give a box for $(z_i,x_i)$ and an upper norm $t$. Apply the $j$-edge projection bound in each nonempty bin and take the maximum. As before the bounds apply even to shorter descendant paths.

### Additional witnesses for the positive side

Write $a_0=e$, $a_k=b$ and $z_b=e\cdot b$. In `lengths` each integer row specifies nonnegative weights $\mu_1,\ldots,\mu_k$, $\nu_1,\ldots,\nu_{k-1}$, and weights $\lambda_1,\ldots,\lambda_{k-1}$ normalized to sum to one. They were selected by numerical optimization. The verifier checks what is needed by exact rational arithmetic. With $p_i$ the known coordinate lower bounds, the following combination is nonnegative.
$$
\sum_{i=1}^k\mu_i(a_{i-1}\cdot a_i-|a_i|^2)+\sum_{i=1}^{k-1}\nu_i(z_i-p_i).
$$
Its negative quadratic part on the interior variables uses the tridiagonal matrix $T$ with diagonal $\mu_i$ and neighboring entries $-\mu_{i+1}/2$. Exact elimination checks positive pivots and computes $U=T^{-1}$. Put $A=\nu+\mu_1 e_1$, $B=\mu_k e_{k-1}$, using coordinate vectors in $\mathbb R^{k-1}$. The linear term is given by $A e+B b$. Completing the square and applying Cauchy–Schwarz in the $T$ form gives a ball for the fixed witness $y=\sum_i\lambda_i a_i\in K$.
$$
|y-\alpha e-\beta b|^2\le C+D z_b+E r^2,
$$
where
$$
\begin{aligned}
\alpha&=\lambda^T UA/2, &\beta&=\lambda^T UB/2, & V&=\lambda^T U\lambda,\\
C&=V(A^T UA/4-\nu^T p), &D&=V A^T UB/2,& E&=V(B^T UB/4-\mu_k).
\end{aligned}
$$
For $w=(z,x,0)$, bound $w\cdot y$ below by the center projection minus $|w|$ times the radius. The opposite witness $-y/3\in K$ is also available.

Here is the rounding used by `Extended`. Floor the five coefficients $\alpha,\beta,C,D,E$ to units $1/g$, $g=10^{10}$. Increasing the floored $C$ by $4/g$ covers all three errors in the squared radius since $|z_b|,r^2\le1$. For any $\xi>0$ use $\sqrt L\le (L+\xi^2)/(2\xi)$ for this enlarged squared radius $L$. The code chooses $\xi=\mathtt{rho}/g$ near the middle of the box. The resulting affine expression in $1,z_b,r^2$ has its three coefficients floored to $1/g$, then its constant term increased by $8/g$. This covers those three errors and both center errors, which together cost at most $5|w|/g$ in the projection. The resulting nonnegative upper radius can be multiplied by the rounded-up norm. The remaining expression is a constant plus $r$ times a linear form in cosine and sine, plus a multiple of $r^2$. Take the angular lower bound and the quadratic minimum over the closed radial interval, including an interior minimum when present, rounding downward.

Each entry of the positive support list corresponds to the same witness across all probe rays in a box. Function `above` tightens the outer triangle of a sector by using several such witnesses. Represent a witness by its two endpoint lower bounds $(a,b)$. On the ray with endpoint coefficients $(L,R)\ge0$ the linear lower bound is $La+Rb$. The code sorts by decreasing first bound, drops dominated points, and uses the upper convex hull. Consecutive pairs $(a,b),(c,d)$ with $a>c$ and $d>b$ give a common lower bound $ad-bc$ on the intermediate ray $(d-b,a-c)$. The hull turn check orders these intermediate rays by increasing ratio $R/L$. On each subinterval one witness supplies both endpoints, so the same outer triangle estimate applies. Multiply the triangle expression by the determinant of its two ray coefficient pairs. Nonpositive required bounds cause this test to be skipped.

### Two exposed labels on the negative side

Select two distinct labels, usually the two deepest, or one deep label and one on a side branch. Even identical tags are removed with multiplicity. On successive negative fan rays, write $X_i,Y_i$ for upper bounds on their projections and $E_i$ for the upper bound for all remaining labels, using `shorten` only on the latter. All these bounds are scaled by $S$. Put $H_i=\max(X_i,Y_i,E_i)$ and let $a_i$ now denote the true scaled support on that ray, so $0<a_i\le H_i$.

Let $F(a)$ sum the inner triangle expressions over the negative fan, multiplied by $S^6$ when using scaled supports. Every term is a nonnegative sum of monomials $a_i^{-p}a_{i+1}^{-q}$ with $p+q=4$. They are convex since their logarithms are convex. Thus $F$ is convex and homogeneous of degree $-4$. Let $V$ sum the floors of the terms at $H$. Sum separately the floored contributions to $s_i=S(-\partial_i F(H))$, so these integer estimates are nonnegative and rounded down.

To lower bound $\sum_i s_i(H_i-a_i)$, maximize an upper estimate of $\sum_i s_i a_i$. Break support ties by fixed label order. Each label wins at most one interval of successive rays. Indeed, its comparisons are linear inequalities, weak or strict according to tie priority, and intermediate rays are positive combinations of the two extremes. The opposite endpoint rays cannot both be won by one label because both supports are positive.

Start with $\sum_i s_i E_i$. On a possible winning interval $[l,j]$ of the first selected label, combine its weighted probe directions into one vector. Before the common linear map of the fan, the probes have coordinates $q_i=(n-|i|,i)$, $-n\le i\le n$. The sum $\sum_{i=l}^j s_i q_i$ can be written as $(A q_u+B q_{u+1})/n$ for adjacent rays, by determinants since $\det(q_u,q_{u+1})=n$. The code checks $A,B\ge0$. The single winning label is fixed throughout that interval, so an upper bound on its gain over the baseline is
$$
\left\lceil (A X_u+B X_{u+1})/n\right\rceil-\sum_{i=l}^j s_i E_i .
$$
Use $Y$ for the other label. Trim either end of a winning interval whenever its derivative weight is zero or that label’s upper projection there is no greater than $E_i$. On the trimmed rays the baseline already bounds the contribution. This justifies checking only the remaining candidate endpoints, with a possibly empty interval. The arrays in `pair` record the best single interval of either type in each prefix, allowing none. For each possible last interval, add the best interval of the other type ending strictly earlier. Taking the greatest of these and zero bounds the total gain, say by $G$. In particular,
$$
W=\min\left(\left\lfloor 3V/5\right\rfloor,\left\lfloor\max(0,\sum_i s_i(H_i-E_i)-G)/S\right\rfloor\right)
\le \nabla F(H)\cdot(a-H).
$$

The test may finish immediately when $V$ already exceeds eight times the positive upper sum. Otherwise, if $V>0$, set $t=1-W/(4V)\ge17/20$. The supporting plane at $tH$ and homogeneity give
$$
F(a)\ge t^{-5}((5t-4)F(H)+\nabla F(H)\cdot(a-H))
\ge V t^{-4}.
$$
Function `pair_bound` floors this lower bound and compares it with eight times the upper positive sum.

The last numerical record begins with the witness rows for each $k$ from two to seven. A one-byte count precedes each group of rows, which consist of $3k-2$ unsigned little-endian 16-bit entries each. The next byte counts the distinct 16-bit instructions, followed by that many instructions in the same byte order. The remaining bytes index the instructions in preorder. The two low bits choose the enclosure. The next thirteen bits select tests. Bit 15 enables the additional weighted witnesses for the current depth. A zero enclosure instruction simply subdivides the full surviving list. Every child is visited unless its cases have been excluded. All exclusions are recomputed. A missing instruction, extra instruction, uncovered short tree or unresolved case fails the check.

## Credits accompanying the original derivation (Gavin Lewis, PR #273321)

Gavin Lewis, with OpenAI Codex and GPT-6.3 Astra. The program and exposition were prepared with AI assistance. The lower verification uses new section and path calculations. The rooted tree setup and capped facet estimates follow the [earlier nine-face exclusion in #224970](https://github.com/lefttosolve2/open-math-agents/pull/224970). The two five-face types were already ruled out in [the certificate in #218199](https://github.com/lefttosolve2/open-math-agents/pull/218199). Earlier partial bounds also appear in [PR 222294](https://github.com/lefttosolve2/open-math-agents/pull/222294) and [PR 261116](https://github.com/lefttosolve2/open-math-agents/pull/261116). We also consulted the earlier construction and search notes on the [problem page](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron), [Reshetov’s construction](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces), and the literature on [Grünbaum’s inequality for sections](https://arxiv.org/abs/1711.00998).
