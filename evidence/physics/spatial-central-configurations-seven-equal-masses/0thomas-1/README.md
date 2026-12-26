# The twenty spatial central configurations of seven equal masses

**Claim for review.** For the [specified Newtonian problem](https://lefttosolve.com/physics/p/spatial-central-configurations-seven-equal-masses) the certified interval is **[20, 20]**. We identify translates, positive rescalings, orthogonal images including reflections, and permutations. Every representative spans three dimensions. The computation counts only noncoplanar classes.

The last line of the program gives the exact integer interval **[20, 20]**. The repository's [recording tool](https://github.com/lefttosolve2/open-math-agents/blob/6e769758eb1ea57d0f7954330285a7e1a35e9ae8/tools/physics_record.py#L64-L73) requires distinct endpoints. For that field `claim.json` promises **[19, 20]**, the narrowest positive-width integer interval with upper endpoint 20. The [comparison rule](https://github.com/lefttosolve2/open-math-agents/blob/6e769758eb1ea57d0f7954330285a7e1a35e9ae8/tools/physics_claim.py#L105-L113) allows the computed interval to be tighter. The checker still has to verify twenty distinct representatives and exhaust the cover to succeed. Neither the stated lower bound of 20 nor the upper bound uses `claim.json` as evidence.

## What to check

Run `python3 -I run.py` with assertions enabled in the supplied environment. The file is self-contained. Success requires exit code zero and the final line

    {"interval": ["20", "20"]}

There are two independent directions to the proof.

* **At least twenty.** For each integer array in `ROOTS`, a contraction argument gives a noncoplanar solution within Euclidean distance 10⁻³⁶ of that array divided by 10⁴⁰. Squared distance sums separate their orbits. This reproduces the known lower bound.
* **At most twenty.** The new step is a global exclusion proof. Work with the three-dimensional column space of the position matrix inside the six-dimensional centered hyperplane. This eliminates the metric of the positions, which is unique at any solution on a fixed subspace. A maximal matching gives two bounded charts. A certified box cover in those nine variables uses a necessary inequality obtained by taking 21 scalar minima. Its Bernstein coefficients permit a single exclusion to apply on a large box. Near a known root, strict inequalities on 18 faces prove uniqueness throughout a whole neighborhood, including its boundary.

The numerical search that chose the two trees, their cuts, the local orderings and the tags for the force inequalities was done separately. The checker reads the resulting certificate. It never branches to look for solutions, adds subdivisions, tries alternative certificates or accepts a numerical guess. The coefficient decoder evaluates a specified finite map once per force box. Its floating-point accuracy is immaterial to soundness. A failed inequality aborts the run.

Sections 1–4 of `run.py` check the a priori inequalities, the roots and the 36 neighborhoods. Sections 5–10 implement the two domain reductions and the arithmetic of the exclusion tests. Sections 11–14 reconstruct coefficients. Section 15 reads the two trees, checks their coverage, applies the leaf tests and reports the interval only after exhausting the data. The numerical assumptions and error bounds are given below.

## Representatives

The function `proof` populates `ROOTS` from the first record using `unpack_roots`. Read the rows of each group of 21 integers as seven successive Cartesian triples, at the common scale just given. This is the complete list in the form of isolating data. Rows P01 to P20 below follow the order of those groups. For orientation, the table gives approximate centered inertia and the two extreme distances at multiplier 7. These decimals are descriptive and play no role in the proof. P07 consists of an octahedron with one mass at its center.

| Class | Inertia | Shortest distance | Diameter |
|---|---:|---:|---:|
| P01 | 3.101557641096 | 0.788577411006 | 1.305118789773 |
| P02 | 3.102423154450 | 0.783062191584 | 1.309218751816 |
| P03 | 3.102523173597 | 0.797263881408 | 1.304857927790 |
| P04 | 3.136395371612 | 0.722403312891 | 1.240545582344 |
| P05 | 3.137117452173 | 0.726615460497 | 1.253911575033 |
| P06 | 3.150848425029 | 0.653498767404 | 1.461307732742 |
| P07 | 3.151122211059 | 0.724697892350 | 1.449395784700 |
| P08 | 3.165638439740 | 0.726365201963 | 1.336673267315 |
| P09 | 3.166631152224 | 0.647836751523 | 1.335901794459 |
| P10 | 3.166742156264 | 0.676785077458 | 1.322422671942 |
| P11 | 3.183859000463 | 0.609427408108 | 1.299207746821 |
| P12 | 3.185152785790 | 0.672806508022 | 1.345613016044 |
| P13 | 3.185999432760 | 0.698941827786 | 1.356934092228 |
| P14 | 3.194355902247 | 0.626913191720 | 1.433697879371 |
| P15 | 3.256742386976 | 0.550451093567 | 1.638427410481 |
| P16 | 3.260896816391 | 0.560599492555 | 1.728990037933 |
| P17 | 3.261134369082 | 0.560032289743 | 1.723274382769 |
| P18 | 3.276477946931 | 0.546213433258 | 1.548926400053 |
| P19 | 3.368282426378 | 0.530948780627 | 1.539933701019 |
| P20 | 3.449949310443 | 0.470464466811 | 1.885701245956 |

## Cover totals

| Item | Count |
|---|---:|
| Root boxes | 2 |
| Nodes | 147,026 |
| Splits | 73,512 |
| Leaves | 73,514 |
| Empty after elementary intersections | 3 |
| Excluded by determinant | 602 |
| Excluded by separation | 3,119 |
| Constant fields | 5,470 |
| Affine fields | 64,142 |
| Contained in a unique-root neighborhood | 178 |
| Intermediate determinant trims | 45,472 |
| Maximum depth | 126 |

## Local check

Write X for the seven row vectors and let F(X) have row i equal to
7 X_i minus the sum of (X_i − X_j)/|X_i − X_j|³ over j ≠ i.
The equations imply centering. At an integer seed divided by B = 10⁴⁰, denoted X₀, form the 21-by-3 matrix A consisting of the blocks v ↦ (X₀)_i × v. On R²⁴ consider

    G(X,s) = (F(X) + A s, Aᵀ vec(X − X₀)).

Use Euclidean norms and the associated operator norms. The script checks, by integer arithmetic, that all seed distances are in (0.46, 2), and that A and the centered seed have least singular value greater than 1/2 by Sylvester's criterion. At (X₀,0) the integer F and J in the file give approximations to the residual (first 21 components) times B² and to the derivative times B respectively. The scaled reciprocal cubes are floored exactly with integer square root. Each contributes less than 2√2/B to the residual error. For a unit direction u on an edge, the differential of minus the inverse-square force is its reciprocal cube times (3uuᵀ − I). Truncating the scalar costs less than 2/B in norm and flooring the nine entries costs at most 3/B in Frobenius norm. Passing to the full matrix costs a factor of two. Consequently the residual norm is below 460/B and the derivative error at most 210/B.

The floating inverse only proposes the integer K. The tests give ‖K/B‖ < 20 and ‖I − KJ/B²‖ < 10⁻⁶ by Frobenius bounds. In particular K is invertible. Throughout a ball of radius r ≤ 5·10⁻⁷ around (X₀,0), the full derivative varies in norm by at most

    21 · 2 · 24 · √2 · r / 0.45⁴.

Indeed every edge changes by at most √2 r. Differentiating the force differential gives a second derivative bounded by (3 + 6 + 15)/|X_i − X_j|⁴. Thus the Newton map u ↦ u − (K/B)G(u) has Lipschitz constant below 0.36 on that ball and below 0.001 at r = 10⁻³⁶. Its center displacement is below 9200/B. Both balls map strictly inside themselves. The contraction principle gives existence in the smaller ball and uniqueness throughout the larger one.

For the resulting solution, the infinitesimal rotation matrix A(X) defined as A with X replacing X₀ satisfies A(X)ᵀ F(X) = 0 by cancellation of central forces. The norm of A(X) − A is at most ‖X−X₀‖. The map A(X)ᵀ A is invertible since ‖A(X)−A‖ is less than the least singular value of A (project A(X) onto the columns of A). Thus s = 0. Centered rank three persists by the same norm perturbation bound. Any actual solution within the larger radius modulo orthogonal transforms can be rotated into the slice by minimizing distance to the seed over the orthogonal group. At the minimum stationarity gives the slice equation, and uniqueness applies.

The sum of squared distances is independent of labels and orthogonal coordinates. Each true value differs from its seed value by less than 21(4 + 2·10⁻³⁶)·2·10⁻³⁶. The program checks successive seed gaps greater than 10⁻⁵. This proves pairwise inequivalence. These checks reproduce the known lower bound M₇ ≥ 20 independently.

## Scale and separation

Write Q for the matrix of position rows, centered at zero. In the description of the integer grid later, the symbol Q will instead denote its denominator. Summing the equations against those positions gives λ‖Q‖²_F = ∑\_{i<j} 1/r_ij. Thus the multiplier is positive. Rescaling every length by (λ/7)^(1/3) gives multiplier 7. We use both orthogonal orientations since reflections are allowed.

Here is the distance argument from the Left to Solve board, note 2688190 by treybeathard-jpg, with details and rational checks in `prechecks` in `run.py`. Temporarily scale to multiplier one. For any direction write x₁≤⋯≤x₇ for the centered projections and compare them with

    y = (−2254546, −1412919, −686944, 0, 686944, 1412919, 2254546) / 10⁶.

For every nontrivial suffix beginning at k, ∑\_{i≥k} y_i strictly exceeds ∑\_{i≥k>j} (y_i−y_j)⁻². The corresponding x suffix sum equals ∑\_{i≥k>j} (x_i−x_j)/r_ij³ by cancellation of internal forces.

Suppose D_k = ∑\_{i≥k}(x_i−y_i) has a positive maximum at k, including the empty and full suffixes in the comparison. Then x_k≥y_k and x_{k−1}≤y_{k−1}. Every gap at this cut is positive, so each projected force is at most the inverse square of its projected gap. Put δ_i=x_i−y_i. The difference between the x and y inverse squares on an edge across the cut is −a_ij(δ_i−δ_j), with a_ij the average of 2/t³ over the two positive gaps, using the point value if they coincide. For fixed j the weights decrease weakly with i. The partial sums of δ on the upper side starting at k are D_k−D_{i+1}≥0. Thus ∑\_{i≥k} a_ij δ_i≥0 by summation by parts. For fixed i the weights increase weakly with j and all lower-side suffixes D_j−D_k are nonpositive. Thus ∑\_{j<k} a_ij δ_j≤0. Summing proves D_k<0, a contradiction.

The largest suffix sum is therefore at most 4.354409. The projected width is at most 4.509092. Also ∑ x_i² ≤ ∑ y_i² by summation by parts against the increasing vector x+y.

Let d be the minimum distance and project along a closest pair, with coordinates relative to the midpoint −d/2 and d/2. For each other body place it on the side of its projection, breaking a midpoint tie arbitrarily. Denote by N and A its signed projected attractions on the nearer and opposite endpoints respectively, positive toward that side. Then A>0 and N≤4A. Indeed if N>0 let t d be its axial distance beyond the nearer endpoint. With b its distance to that endpoint in units d, we have b≥max(1,t). Thus

    N/A = t/(t+1) [1+(1+2t)/b²]^(3/2).

For 0<t≤1 this is bounded by 2√2 t√(t+1)≤4. For t≥1 it is bounded by (1+1/t)²≤4. The difference of the endpoint equations gives ∑(N−A)=2/d²−d. The force across the midpoint cut is at least 1/d²+∑ A≥(5/d²−d)/3. Consequently d>0.6048. Restoring multiplier 7 divides lengths by the cube root of 7. We have

    0.315 < r_ij < 2.36,     ‖Q‖_op² < 4.13.

For any orthogonal complement basis V to the columns of Q inside the centered hyperplane, any vector k and incidence vector e=e_i−e_j,

    0.315² < r_ij² = ‖Qᵀ(e−Vk)‖² ≤ 4.13 ‖e−Vk‖².

This last upper bound is convex when V is affine. It gives a direct exclusion test near collisions.

## Two nine-dimensional domains

Use orthonormal bases for the column space of Q and its centered orthogonal complement. Each is three-dimensional for a spatial solution. Among the two bases and all 105 matchings with three disjoint pairs, maximize the absolute determinant of the three row differences. This criterion is independent of orthogonal basis changes. The maximum is nonzero. In fact for a centered 7-by-3 matrix H the sum of squares of these determinants is 42 det(HᵀH). To see this, subtract its last row from the first six and call the resulting 6-by-3 matrix L. Put J=I₆−11ᵀ/7, so LᵀJL=HᵀH. Each matching difference matrix is C L for a fixed 3-by-6 truncated incidence matrix C. By Cauchy–Binet its determinant is the dot product between the vectors of 3-minors of C and L. The exact check in `prechecks` in `run.py` sums the 105 outer products of the former vectors to give 42 times the third compound of J. Cauchy–Binet twice proves the identity.

Relabel to pairs 01, 23, 45 with singleton 6. Let P have the three pair contrasts as columns. Let R be the centered matrix of pair indicators and K=I₃+2·11ᵀ. Then PᵀR=0, PᵀP=2I₃ and RᵀR=2K⁻¹. Normalize the chosen basis on the right so that its pair differences are 2I₃. All possibilities for this basis and the complementary basis are

    V = P − R K sᵀ,     U = R + P s

for real 3-by-3 s. Indeed the residual after subtracting P from V is in the span of R and UᵀV=0. Either U or V spans the positions. The other spans their centered complement. Also

    VᵀV = 2(I₃+s K sᵀ),      UᵀU = 2(K⁻¹+sᵀs).

Thus det(VᵀV)=7 det(UᵀU) by Sylvester's determinant identity. Undoing the right normalizations to compare orthonormal projections, every matching has absolute determinant of half-differences at most 1 for V and 1/√7 for U. All the inequalities are closed, so ties require no nondegeneracy assumption.

For cyclic i,j,k in {0,1,2} write

    z_i = s_ii + 2∑_l s_il,   u_i = s_ii−(s_ij+s_ik)/2−z_i/3,   v_i=(s_ij−s_ik)/2.

Equivalently s_ii=z_i/3+4u_i/7, s_ij=−3u_i/7+v_i and s_ik=−3u_i/7−v_i. Reversing pair i and restoring normalization negates row i of s. Permuting pairs permutes the rows and columns together. We may impose z₀≥z₁≥z₂≥0. Replacing either endpoint of pair i by the singleton in V gives absolute half-difference determinants |1±z_i|/2, so z₀≤1. Re-pairing the endpoints of two pairs gives |(s_ii−s_ij)±(s_jj−s_ji)|≤2 and hence each absolute difference is at most 2. Thus |u_i+z_i/3|+|v_i|≤2. In the first chart the initial intervals [0,1], [−5/2,5/2], [−2,2] suffice. Every determinant constraint is affine in the variables of each row of s separately, since varying a row changes either basis by a matrix of rank at most one.

## An inequality for an entire box

Use U for the position basis and V for the centered complementary basis in this section. Swap the preceding names when the chosen basis spans the positions. Write X=QQᵀ and let E be the matrix with a row e_i−e_j for each i<j. Define x=diag(E X Eᵀ), w=x^(−3/2)−1 componentwise, and S=Eᵀ diag(w) E. Since EᵀE acts as 7I on centered vectors, the equations of motion say S Q=0. They imply S U=0, X V=0 and x·w=tr(X S)=0. For a fixed U there can be at most one possible x. In fact given two such states each stress kills the other Gram matrix, so (x−x')·(w−w')=0. Strict decrease forces x=x'. Double centering the square distance matrix gives −2X, determining the configuration up to an orthogonal transformation.

The following test builds on Left to Solve note 3073291 by 0thomas. Take two fixed centered 7-by-3 matrices Y,Z and define

    a_ij=−(V_i·Y_j+V_j·Y_i),     b_ij=(U_i−U_j)·(Z_i−Z_j).

Then Eᵀ diag(a) E=VYᵀ+YVᵀ, as the off-diagonal entries agree and both matrices have row sums zero. Therefore a·x=0. Also b·w=tr(Zᵀ S U)=0. With L=0.315² and H=2.36² define

    φ(c,b) = min_{L≤s≤H} [c s + b s^(−3/2) − s^(−1/2) − b].

At a solution we have F=∑\_{i<j} φ(1+a_ij,b_ij) ≤ a·x+(b−x)·w=0. The left side is a concave function of the nine parameters since it is an infimum of affine functions. We may add to F nonnegative multiples of any necessary inequalities G≤0 from the chart selection, with all signs taken as indicated by those inequalities. The resulting function is still concave separately in each parameter, by separate affinity of the determinants. Linear interpolation along each coordinate then shows that strict positivity at all 512 vertices suffices to exclude a box.

The scalar objective f(s) has derivatives

    f'(s)=c+(s−3b)/(2s^(5/2)),     f''(s)=3(5b−s)/(4s^(7/2)).

For b≤L/5 the two endpoint values suffice. Otherwise the objective is convex up to 5b and concave thereafter. Any tangent at a point 0<z≤5b gives a lower bound throughout the convex part. Its minimum over [L,min(H,5b)] or over the larger interval [L,H] is a lower bound there even if z<L. The minimum over the concave part is attained at one of its endpoints, so we take the smaller of both endpoint values and the tangent minimum. The choice of z requires no root isolation. Numerical minimization only proposes z.

## Neighborhoods with a unique shape

Let t∗ be the true parameter vector for a particular solution, x∗ its 21 squared distances, w∗ the corresponding weights, h=1.5 (x∗)^(−5/2). At t∗ impose the 21 linear conditions

    a − h b = w* − h x*,

using componentwise products. The scalar derivative then vanishes at x∗. If 5b>x∗ and f(H)>f(x∗) on every edge, the curvature test above makes x∗ a global minimizer for that edge. Thus F(t∗)=0. We use no chart inequalities in this local test. In particular F is jointly concave.

Enclose t∗ strictly inside a rectangular box. For each of its 18 faces we may use different Y,Z satisfying these conditions at the same exact root. Verify strict positivity on all 256 vertices of that face. Positivity on the face follows, then strict positivity everywhere on each segment from t∗ to that face except at t∗ itself. This covers the punctured box. The fixed-subspace uniqueness argument handles t∗ itself. Consequently a leaf inside this closed neighborhood can contain only the designated solution, even if several matchings tie. The contraction proves existence and the face inequalities extend uniqueness from the contraction ball to the entire neighborhood in shape coordinates.

## Necessary conditions used to trim boxes

In this section U and V are the normalized chart bases from the global reduction, before assigning them to the position and complementary spaces. Every permissible chart point satisfies all 210 absolute determinant inequalities. These inequalities are invariant as a family under negating any subset of the three rows of s, since this exchanges endpoints of pairs and allows a basis reflection. This invariance holds for the determinants even when the changed z coordinates would no longer be ordered.

Write each determinant as a polynomial of degree at most one in each row. Average over reversing any subset of the other two rows. All terms except the constant and the chosen row disappear, and the same absolute bound still holds for the average. This supplies two extra restrictions per row, with both choices of sign on the v term.

    |6 u_i − z_i| + 6 |v_i| ≤ 9
    |750 u_i − 875 z_i| + 5250 |v_i| ≤ 5313.

The subroutine `rowchecks` verifies them directly from the 210 integer coefficient vectors. For each desired inequality σ ℓ ≤ r, it finds an averaged determinant with numerator C + k ℓ and k nonzero. Taking its sign to be sign(k σ) gives

    σ ℓ ≤ (D B − sign(k σ) C)/|k| ≤ r,

where D is the common denominator and B is the allowed bound 1 or the larger rational 377965/10⁶ in place of 1/√7. The test clears all denominators. Taking all signs of v and σ proves both restrictions.

For σ in {−1,+1}, put j = i + 1 if σ = −1 and j = i + 2 otherwise, with indices modulo three. Write A(i,σ) = z_i + 3 u_i + 3 σ v_i. Re-pairing two pairs gives

    |A(i,σ)| + |A(j,−σ)| ≤ 6.

Both signs of the sum or difference divided by six are checked against actual determinants of V. These tests are in addition to the basic ordering and the elementary row bounds of the global reduction. The program intersects the current coordinate intervals with consequences of these inequalities. In bounding a term in absolute value below, it uses zero or the distance of its interval from zero. All lower endpoints are rounded down and upper endpoints up. Doing only two rounds of reductions is sufficient for soundness.

## Coordinates of the second chart

In chart 0 the columns of U span the positions. Its parameters are z,u,v as above. In chart 1 the columns of V span the positions. Use the independent parameters z,X,Y, with X and Y in this paragraph denoting triples of scalars,

    X_i = u_i + z_i/3 + v_i,       Y_i = u_i + z_i/3 − v_i,
    u_i = (X_i+Y_i)/2 − z_i/3,    v_i = (X_i−Y_i)/2.

This is an invertible linear change within each row. Both bases still have integer affine coefficients in units of 1/21, as checked by `diag`. Each determinant is still affine in the variables of one row when the others are held fixed. The preceding row and re-pairing inequalities now imply

    |2X_i − z_i|, |2Y_i − z_i| ≤ 3,
    |8X_i − 6Y_i − 3z_i|, |8Y_i − 6X_i − 3z_i| ≤ 14.168,
    |X_i| + |Y_(i+2 mod 3)| ≤ 2.

For example, multiply the first row inequality by 1/3 and substitute. The second follows by dividing the second row inequality by 375, taking both signs of v. The ordering puts z in [0,1]³, so the first pair of bounds puts X,Y in [−3/2,2]⁶. The function `contract` propagates these linear bounds with outward integer rounding. The local argument is always in z,u,v, so `collapse` maps an entire chart-1 box back by the inverse formulas using downward rounding of lower endpoints and upward rounding of upper endpoints.

## Identities on a box

Now use U for the position basis and V for the complementary basis, interchanging names in the second chart. Use subscript e for one of the 21 edges. The vector x has entries equal to the true squared distances, and w_e = x_e^(−3/2) − 1. The global reduction proves the following identities at a solution, for every pair of centered 7-by-3 matrices Y,Z.

    a_e = −V_i · Y_j − V_j · Y_i,     b_e = (U_i − U_j) · (Z_i − Z_j)
    a · x = b · w = x · w = 0.

Each matrix can therefore depend on the parameters. With local coordinates t in [−1,1]^9, use affine fields

    Y(t) = Y₀ + ∑ t_k Y_k,      Z(t) = Z₀ + ∑ t_k Z_k.

Reorder the local coordinates so three chosen coordinates come first. Allow arbitrary coefficients in those three directions. For each other k require all rows of Y_k to be perpendicular to the row space of the derivative of V in that direction. Require the corresponding condition on Z_k and the derivative of U. The derivatives have rank at most one. These conditions set the coefficients of t_k² to zero. The decoder uses integer null vectors, checks all orthogonality equalities and also checks that the six omitted squares vanish in the edge maps. Thus each entry of a,b is in the span of 49 monomials, namely 1, the nine t_k, 36 distinct two-variable products and three squares.

A necessary signed chart inequality is written G_j ≤ 0. Its polynomial is separately affine. Choose up to twelve such inequalities. Give each a multiplier λ_j(t) that is separately affine in the first three coordinates only and nonnegative at all eight corners there. Interpolation gives nonnegativity everywhere. Then

    A(t) = ∑ λ_j(t) G_j(t)

is nonpositive at any solution and has degree at most two in the first three coordinates separately and at most one in each remaining coordinate. This same degree bound holds for a,b.

## Control coefficients

For one of the first three coordinates, write the polynomial as a linear combination of nonnegative weights indexed by −1,+1,0 in that order. The coefficient triples for the three basis monomials are as follows.

| Weight | 1 | t | t² |
|---|---:|---:|---:|
| (1 − t)²/4 | 1 | −1 | 1 |
| (1 + t)²/4 | 1 | 1 | 1 |
| (1 − t²)/2 | 1 | 0 | −1 |

These are the degree-two Bernstein coefficients after an affine change of variable and a reordering. In particular the middle coefficient of a square is **−1**. For a product of two affine factors the two end coefficients are the corresponding products of end values. The remaining one is the average of the two opposite products. This is how `penalty_scores` computes the coefficients of A. For the other six coordinates use (1−t)/2 and (1+t)/2. Form the tensor product of all nine rules. The 3³·2⁶ = 1,728 weights W_v are nonnegative and sum to one throughout the closed box. Denote the control coefficients by a_v, b_v, A_v, so that for example a(t) = ∑ W_v(t) a_v.

## Positivity implies exclusion

Choose a positive number γ_v separately at every control. Compute a lower bound for

    D_v = A_v + γ_v ∑_e φ(1 + a_{v,e}/γ_v, b_{v,e}/γ_v),

with φ as in the global reduction. At any proposed solution in the box each x_e lies in [L,H]. Using x_e as a trial value in φ gives

    D_v ≤ A_v + a_v · x + b_v · w − γ_v x · w.

The last term vanishes for every v. Taking the weighted sum gives ∑ W_v D_v ≤ A(t) ≤ 0 by the three identities. Strict positivity of all lower bounds contradicts this inequality. No assumption is made that an individual control tuple represents a physical shape, or that parameters within the box obey a chart inequality except at the proposed solution.

The ordinary 512-vertex test is the special case of constant witnesses and multipliers, linear weights in every direction and γ_v = 1. Both tests give strict exclusions, including all boundary points.

## Completeness

The checker starts from the two closed nine-dimensional boxes specified in the global reduction. Every subdivision includes its splitting face in both children. Each step either shrinks by a proved necessary condition, subdivides or justifies a leaf. It rejects missing children, unresolved regions, extra tree data and unmatched control records. For local leaves it checks containment in a previously proved neighborhood of a noncoplanar configuration in the right chart. A local leaf need not contain the root itself. It can contain no class except that of the designated root. A single root may also occur under several orderings. Every noncoplanar configuration must appear in this cover, so the upper bound is twenty. The twenty pairwise inequivalent contractions of the local check give the reverse bound independently.

## Certificate layout

The numerical data following the functions are an XZ stream in Base85. Decoding yields seventeen records, each with a four-byte unsigned little-endian length and that many bytes. Arrays use little-endian integers or IEEE binary16 scalars. No data are executed as code.

| Records | Contents |
|---|---|
| 1 | Twenty groups of 21 integer coordinates. Each uses 17 magnitude bytes and one sign byte. Divide by 10⁴⁰. |
| 2 | Weights for the coding frequencies in the tree reader. |
| 3–5 | The common field map. Layer sizes, normalizations, scales and biases, followed in separate records by a histogram and the coded integer weights. |
| 6–11 | Chart 0. Tree symbols, literal indices, ordinary tags, literal ordinary fields, mixed tag histogram and mixed tag symbols. |
| 12–17 | Chart 1 in the same format. |

The symbol streams are encoded by the range variant of asymmetric numeral systems (rANS). They have a denominator of 4,096. The first four bytes give an initial state. Its low 12 bits identify a symbol by the half-open subinterval of the cumulative frequencies that contains those bits. The decoder updates the state with the interval length and offset, absorbing bytes until it reaches 2²³. It checks the terminal state and the end of the stream. Each static histogram is a sequence of pairs of unsigned 16-bit integers giving the symbol and count. The decoder reserves one count per distinct symbol, divides the other counts in proportion to the recorded histogram, and checks the decoded histogram exactly.

### Coverage

The tree record is traversed by levels. Start with one box in the chart. Apply the necessary intersections and discard only boxes proved empty. Process remaining boxes in batches. At each of up to six rounds in a level the next cut symbol specifies no cut, a trim, or a determinant exclusion. The last two options use either an index predicted by `forecast` or the next literal index. An indicated trim must pass the exact `trim` test with a surviving box, and an indicated exclusion must pass it with an empty result. A surviving trim goes to the next round within the same level. After the sixth round all survivors receive a split or leaf symbol.

The fixed map `frequencies` determines the cumulative frequencies for split or leaf symbols using box data. This choice influences the file size. It cannot certify any inclusion or exclusion. A split specifies a coordinate from zero to eight and inserts both children into the next level. They share the integer midpoint rounded down, which must be interior. A leaf specifies a force inequality, near-collision test or containment in a listed neighborhood. A force symbol on a narrow box has a further binary symbol distinguishing a constant field from a mixed field. All other force symbols give a mixed field. An indicated neighborhood uses a literal index and must contain the entire box, with the appropriate change of variables. No unprocessed boxes may remain when the loop ends.

The procedure stores a trace indexed by the binary path to each node. A left child appends a zero and a right child appends a one. In preorder the trace is identical to that of the initial full-length certificate. The digest check catches changes to that representation, including any divergence in numerical frequency prediction. The proof of coverage comes from the two-child rule, exact geometric tests and exhaustive processing. The digest alone would say nothing about the mathematics.

| Trace byte | Meaning |
|---:|---|
| 0 through 8 | Split at the midpoint on this coordinate. |
| 9 | Empty after initial intersections. |
| 10 | Exclude with the determinant indexed by the next byte. |
| 11 | Near-collision test. |
| 12 | Contained in the neighborhood indexed by the next byte. |
| 13 | Ordinary force test. |
| 14 | Use the next byte as a determinant index to tighten this box and continue. |
| 16 | Bernstein force test. |

For a near-collision leaf we use an edge of shortest projected length at the center in the whitened position basis. Project its incidence vector onto the complementary basis and round the coefficients on the same grid. These are just proposals for an edge and vector. The test in `close_pair` checks the resulting bound at all 512 vertices. No optimality claim about the pair or vector is needed.

Both force lists have one 16-bit index per corresponding leaf, in left-to-right order. Leaves with equal indices are checked in batches. Each geometry and each inequality is still checked for the corresponding box. For each individual index, exactly one output field goes into the relevant proof test. The checker verifies the counts at all stages, including complete consumption of both trees and both lists, the node/leaf identity and the final record boundary. A result cannot be obtained by stopping at a prescribed depth or leaving a region undecided.

### Reconstruction of a specified field

A literal array of all the affine coefficients for all leaves would be large. Each leaf instead stores an index for a particular calculation of those coefficients on its known dyadic box. The formula can depend on the center and radii of the box. In a proof test the resulting coefficients are fixed throughout that box. The decoder has no input from a previous acceptance decision. The selection of the index and the entire choice of subdivisions took place offline.

* An ordinary index of zero uses a direct estimate from the box center. Positive indices have the form 1 + 16s + d. The table `optarg` gives the parameters for s, and d specifies the exact prefix of `caps(s)` to use in `flow`. A negative index k assigns the leaf to batch −2−k and supplies the final 48 parameters explicitly as signed 32-bit integers divided by 2²⁶. Batch −1 uses only explicit data. This coding keeps batch membership fixed when coefficients are stored literally. There are five such fields in chart 0 and twenty in chart 1.
* A mixed index has the form d + 16p + 256s + 2048j + 16384r. The bit r prescribes whether to apply the extra edge interpolation proved below before constructing the field. The value j chooses a triple of axes in a geometric ordering. The parameters given by `fixed(s)` and the first d entries of `STAGES[p]` determine the map. The initial estimate in `mapping` comes from a quantized feedforward network. It uses 190 inputs, a zero-terminated list of single-byte hidden widths, binary16 input normalizations and, for each layer, binary16 column scales, signed 8-bit matrix entries and binary16 biases. The last layer supplies 501 numbers. They describe two 10-by-18 arrays, 45 parameters for the positive control factors and 8-by-12 parameters for the multipliers.
* The optional residual corrections in both formulas are fixed numbers of limited-memory quasi-Newton updates without a line search. They target negative parts of approximate inequality values. Each group uses a prescribed number of low-scoring controls ranked with a deterministic perturbation. These calculations are for compression. In particular, approximate scalar minima, the squared losses, single-precision products and an intermediate rank have **no authority to exclude any part of a box**. The auxiliary `metric` routine for ordinary fields approximates a six-parameter metric at the box center in at most twelve steps, stopping early for a small correction. This routine has no role in the proof tests. There is no convergence criterion for the prescribed residual updates, alternate field, fallback subdivision or search for central configurations in the replay. The code checks every final vertex or control, including all those omitted from the intermediate ranks.
* The signed determinant and ordering constraints come from the same checked coefficient tables in every case. The indices of the constraints used for the penalties and the coordinate permutation pass range and permutation checks. The nonnegative multipliers and positive factors are interpreted at their final binary64 values. The Y,Z arrays are placed on a dyadic grid before the proof calculations. In particular, use of a neural model or of an approximate metric does not weaken any interval condition.

The intended runtime is the supplied 64-bit Linux x86-64 environment with Python 3.12 and NumPy 2.2.6. A single thread and the Haswell OpenBLAS kernels are requested for reproducibility of the untrusted formulas on AVX2/FMA processors. Different numerical kernels could make a field fail to reconstruct. A failing run proves nothing. The soundness argument only uses the checks and the arithmetic assumptions below.

## Arithmetic assumptions

The contraction for each root, the local linear corrections, the comparison bounds, the determinant cuts and the near-collision tests use integer or rational arithmetic. The face and global force tests use binary64 with explicit downward allowances. Assume rounding to nearest for elementary operations and square root, and conventional sums of products with or without fused multiply-add, without unsafe fast-math transformations. All bounds below allow arbitrary summation order. No numerical inverse, singular value computation, proposal of a tangent point or training algorithm is trusted. The integer tests use Python integers except where magnitude bounds below justify fixed-width operations.

## Local faces

The function `verify_local` checks the roots as in the local check. Each record in `REPS` supplies an index, chart choice and permutation. Verify that permutation. Existence of all possible permutations in the records is unnecessary. The global cover must still account for every point missed by these neighborhoods.

For the indicated ordering, let A be the three pair differences of the positions, L their three pair sums, q₆ the singleton row. If the chosen basis spans the positions (f=1), we have sᵀ=−L A⁻¹. Otherwise s=A(L−2·1q₆)⁻¹. Write either formula as C D⁻¹. The program checks the seed matrix inverse by the adjugate and verifies ‖D⁻¹‖∞<20 and ‖C‖∞<10 in maximum absolute row sum. Each entry of the true configuration differs from the seed by less than 10⁻³⁶. Both C and D therefore have row sum errors at most 12·10⁻³⁶, so the exact D is invertible with inverse norm below 21. Using the resolvent identity, each error in C D⁻¹ is below 10⁻³⁰. The code floors the entries at denominator T=10²⁶ and uses the stated formulas for z,u,v with integer floors. Each of the nine parameters differs from its stored value by less than 10⁻²⁴. Distances at the seeds are between 0.46 and 2. Thus squared distance errors are below 10⁻³⁴. The integers x,w,h divided by T approximate their exact counterparts within 10⁻²⁴, using exact integer square roots and the derivative bounds for s^(−3/2) and 1.5 s^(−5/2) on s≥0.2. The exact parameter is interior to the indicated box. The checker uses the exact rational endpoints to test containment in this box.

Represent Y and Z by their first six rows, completing each with minus the sum. Let p be these 36 entries. Write A(t), D(t) for the corresponding 21-by-18 linear maps to a and b. Here and below the same letters are reused for local matrices. In `corrected` the precise linear constraint for a face is

    J* p* = d*,    J* = [A(t*), −diag(h*) D(t*)],   d* = w* − h* x*.

Matrix products between the object arrays in the decisive tests use Python integers. The approximations J and d are M and v scaled by 21 T². The program checks the bounds 20 for the entries of A,D at t and 6 for the entries of each of the nine partial derivatives. Together with h≤90, x≤4, the input errors give |J∗−J|<6·10⁻²¹ entrywise and |d∗−d|<10⁻²¹. In unscaled units the checked approximate right inverse R has ∞-norm below 150, with ‖JR−I‖∞<10⁻⁸. Thus ‖J∗R−I‖∞<2·10⁻⁸ and J∗ has a right inverse of norm below 151.

The code checks 18 proposed vectors, one per face, each with entries smaller than 50 in absolute value and residual below 10⁻²¹. Their exact residuals at J∗,d∗ are below 1.1·10⁻¹⁷ in max norm. Correcting by the right inverse gives exact witnesses within 2·10⁻¹⁵ entrywise. Each edge map entry on the entire box has absolute value below 26. The correction thus changes each a or b by less than 10⁻¹².

For each witness at t∗, verify b>x∗/5 and

    f(H)−f(x*) = (H−x*)(w*−W)+(b−x*)[W−w*+(H−x*)h*] > 0,

where W=H^(−3/2)−1. This expression uses the verified stationarity. The absolute inputs used for b are at most 256, with errors below 10⁻¹⁰ as below. The error in the gap is below 10⁻⁶ by direct substitution with |h|≤90, |w|≤12, x≤4, H<6. Both checks use a margin 10⁻⁴. Finally, all vertices of each face are tested by `check_faces`, using the outward estimates below.

## A common interval formula

Cover the input by c >= c0 and b0 <= b <= b1. Bound the scalar objective below by

    l(s) = c0*s + b0*s^(-3/2) - s^(-1/2) - b1.

Use L = (63/200)^2 and H = (59/25)^2. If 5∗b0 <= L, take the smaller of the exact or rounded-down endpoint values. Otherwise use this candidate and the following additional one. Let z = r^2 at any checked radius r > 0 with z <= 5∗b0. Write v = 1/r. A tangent at z has intercept I and slope g given by

    I = (5*b0*v^3 - 3*v)/2 - b1,
    g = c0 + (v^3 - 3*b0*v^5)/2.

For s in [L,min(H,5∗b0)] the tangent is a lower bound. If I0 <= I and g0 <= g, then I0 + g0∗s <= I + g∗s, since s > 0. Minimize this lower line by taking the endpoint dictated by the sign of g0. Extending the interval outward can only lower this minimum. Take the smaller of this and the two endpoint bounds for l. This also covers [5∗b0,H] by concavity whenever that interval is nonempty.

## Vertices of the local faces

The arrays of centered affine coefficients in `check_faces` have exact denominator 21·T². The preceding 10⁻¹² correction bound applies to each vertex. The exact offsets are signed integers divided by 10⁶, of absolute value at most 0.1. Each affine coefficient has absolute value at most 256. Allow 24 roundings on any path through conversions, scaling, the nine products, summation and adding 1 to obtain c. The absolute sum is bounded by 256(1+9·0.1)+1. Thus the rounding contribution to either input is below 1.4·10⁻¹², giving total error below 3·10⁻¹². The rounded inputs are checked against 255.

For each of 165,888 vertices of the 36 sets of 18 faces, `rigorous_low` bounds all 21 scalar terms on these rounded inputs with a deduction of 2·10⁻⁸ per term. Its justification is below. The further allowance 3·10⁻⁸ per vertex covers 21·40·3·10⁻¹² of input error by the Lipschitz bound below and less than 10⁻⁹ of summation error. Every resulting face margin must exceed 10⁻⁶.

## Exact box operations

There are two closed root boxes with endpoints on a grid of denominator Q=2²². The center and half-width of any box are represented with denominator M=2Q. Intervals may be singletons. A split is checked to be interior, and the two children include the splitting hyperplane. Each node begins by intersecting the linear restrictions proved above for its particular chart. The functions `restrict` and `contract` replace real lower endpoints by floors and upper endpoints by ceilings in grid units. An empty intersection produces the terminal tag 9 in the trace and has no children.

A matching determinant is a polynomial in the nine parameters. The 64 monomials select at most one variable from each row. The function `allpoly` computes their coefficients over the integers by evaluation and three finite differences. Their denominator D is 10584. In local coordinates y_i in [−1,1], substitute t_i=(c_i+h_i y_i)/M. This gives denominator DM³. For the U determinants the absolute numerator bound is rounded up to the nearest integer above DM³/√7. The others have bound DM³.

For each proposed determinant cut, let P be its signed numerator, B its bound, and use the sign at the box center, taking either sign at zero. Put r=B−|P(0)| plus the sum of absolute nonconstant coefficients. If r<0 the box is impossible. Otherwise for any signed linear coefficient g we have

    |g| (1+sign(g) y_i) ≤ r.

Indeed bound all the other terms below by minus their absolute coefficients. This gives an outward-rounded endpoint reduction for each coordinate. The trim tag retains the resulting intersection. An exclusion by this rule requires an empty region.

For the near-collision tag the rule in `pairtest` supplies a pair and an integer vector divided by Q. The code evaluates the squared norm from the global reduction at every vertex, using denominator (21 M Q)². Every value must be strictly below 3/125. For a neighborhood tag the whole box must lie in the exact rational neighborhood of the same chart.

## Additional edge interpolation

Some mixed indices request the extra intersection in `squeeze`. Each selected G is a signed matching polynomial or ordering constraint, separately affine and necessary in the form G ≤ 0. Compute its value at each of the 512 vertices, then subtract 10⁻¹⁰. This gives lower bounds. Indeed the monomial absolute sum including separate constant terms is at most 84 as shown below. The error in the three four-term contractions, including rounding of the inputs, is below 84·64 u/(1−64 u) < 10⁻¹² with u = 2⁻⁵³. Rounding the subsequent subtraction adds less than 10⁻¹³.

Suppose that, for a given axis, all vertices at one end have strictly positive lower bounds. For each of the 256 edges in this direction let a > 0 be the bound at that end and b the opposite bound. If a point at fraction s from that end is feasible, some edge must have

    (1−s) a + s b ≤ 0.

Indeed the 256 interpolated lower bounds give a lower bound at the point by the convex combination in the other eight coordinates. Hence s is at least the minimum of a/(a−b) over the edges with b ≤ 0. A column with both ends positive can be assigned value 1 for this calculation. A pair of faces with no nonpositive bound is skipped. Multiple inequalities can be intersected, taking the strongest lower bound from each side. All of these tests use the same parent box.

The face mask uses exact sums of at most 512 integers in {−1,0,1}, even in binary32. The paired vertices in `EDGE_SIDE` differ only in the indicated bit. In the division, a−b is a sum of nonnegative magnitudes and using a larger denominator of at least 10⁻³⁰ can only decrease the ratio. The error of these two operations is below 10⁻¹⁴ in absolute terms, since the ratio is at most one. A subtraction of 10⁻¹⁰ before scaling the fraction by the nonnegative integer interval width and rounding down covers this and both further roundings. If subtraction leaves a negative number, the removed width is zero. This removes no feasible point. The result is intersected with the elementary linear bounds. Reverting an empty intersection to the old box is safe.

## Fixed-size integers

The determinants, adjugates, exact local matrix products, substitutions in trim, and squared norms after forming separation coordinates use Python arbitrary-precision integers. The array operations before conversion to object arrays for the small bases use numbers at most a few hundred. Every grid endpoint has absolute value at most 2.5 Q. In the separation test the signed 64-bit coordinate sums, even before cancellation, have magnitude at most

    (1+15·(1+9·2.5))·21 M Q < 2^63.

Indeed each coefficient of the basis has numerator at most 21 and each component of the supplied vector has absolute value at most 5 Q. Also |center|+radius ≤ 2.5 in every coordinate.

For either force test the entries defining the first six rows of Y,Z are exact dyadics with common denominator 2³⁵. In the mixed case the initial magnitudes are below 1990 before scaling. For unpromoted derivatives, the row slopes of the chart bases have a common direction with checked integer entries of absolute value at most seven. The projection in `dyadic` rounds to multiples of one largest component, then changes that component to make the inner product zero. The initial rounded integers after taking these multiples have magnitude below 2000·2³⁵. Neither a dot product of magnitude below 21·2000·2³⁵, nor its division by a nonzero component and subtraction, can overflow signed 64 bits. Exact orthogonality and the stricter final bound below are checked after projection.

The final absolute integer bound for either test is strictly less than 512·2³⁵. The absolute row sums of `FULL_OPS` are checked to be below 512. Consequently all integer products and partial sums have absolute value strictly below 2⁵³. The binary64 matrix products on these integers are exact, even with cancellation. For the six omitted squares the code also checks the actual diagonal coefficients vanish. Their exact vanishing follows from the integer orthogonality test and can equivalently be read from the exact integer edge products before scaling.

## The scalar table

For b>0 and s=b∗t put k=c∗b^(3/2). On the convex part the minimum is bounded below by

    psi(k)/sqrt(b) - b,   psi(k) = inf_{0<t<=5} k*t + (1-t)/t^(3/2).

The function psi is concave in k. At every grid point the function small_table chooses a dyadic r=p/R with r^2<=5. The tangent in t at r^2 has intercept (5-3∗r^2)/(2∗r^3) and slope k+(r^2-3)/(2∗r^5). The code floors both of these in units of 2^-38 by exact integer division. The lower intercept plus the smaller of zero and five times the lower slope is valid throughout [0,5]. The linear interpolation of adjacent lower values is below psi.

The grid variable is y=k+1/32. The grid consists of positive binary64 numbers from 2^-7 through 2^21 with 11 fraction bits, including endpoints. Slicing the bits down to those 11 locates the interval for the rounded y exactly. For |c|,|b|<=256 the upper end is sufficient. The two endpoints for the original scalar objective always remain candidates. Some branches need only endpoints.

* For b<=0.019844999 the objective is concave.
* For b above that threshold and y<0.013, k<-0.01824. At t=5 the derivative k+1/(25∗sqrt(5)) is negative. The derivative is nonpositive on the whole positive axis, since its maximum is at t=5.
* A positive derivative at L leaves only endpoint minima, as the derivative increases to 5b and then decreases. For 5b>H, a negative derivative at H makes the function decreasing throughout the interval. The tests use signs of 2∗c∗r^5+r^2-3∗b with a 10^-10 buffer, compared with evaluation errors below 10^-10 at either decimal radius. The test b>1.113920001 guarantees 5b>H.

The verifier can replace a control with a direct tangent when the interpolation leaves little slack. Either lower bound is sufficient. The decision to switch is not an acceptance test.

## Scalar evaluation errors

Write u = 2^−53. For a path of k elementary roundings use k u/(1−k u) times an absolute sum of expanded terms. The two endpoint signs in the table test use exact integer ratios rounded to binary64. Even at r=2.36 the sign test polynomial has absolute term sum below 39000 on the given input range. Eight roundings on each term give less than 4·10^−11, within the 10^−10 sign buffer. The threshold y=0.013 has slack over 0.0003 in the comparison with −1/(25√5) after subtracting 1/32. The b thresholds each have a buffer of 10^−9. Endpoint values use fewer than twelve operations on terms with absolute sum below 11000, for error below 2·10^−11.

Interpolation uses exact binary64 ordinates because scaled values are below 2^53. Grid spacing is a power of two, so each computed slope has at most one rounding in the subtraction. The checked bounds are |slope|<=5.001, |slope| · (right grid endpoint) <9000 and |intercept|<6500. These bounds, and the positive divisor above 0.13 on the interpolation branch, give additive error below 10^-9 when evaluating the secant, including its construction. More explicitly, expand the line as (y0 − a·x0) + a·y and allow 12 roundings on the expanded terms bounded by 15501+9000+9000. The contribution divided by 0.13 is below 4∗10^-10. The error in y from computing b∗sqrt(b)·c+1/32 with rounded inputs affects psi by at most 5 times that error because all defining slopes are at most 5. Dividing this contribution by sqrt(b) costs at most 5∗(5∗2^-53)·(|b∗c|+1) below 2∗10^-10. The error from the rounded square root as a divisor is smaller. The interpolation and endpoint calculations on rounded arguments are covered by subtracting 2·10^−8 per edge.

For the direct tangent regard the rounded c,b as exact. The checker verifies |c|,|b|≤256. Any vertex failing these limits is rejected. The proposed tangent radius r is a binary64 number checked between 0.30 and 2.37. The proposal algorithm need not locate a minimum. The endpoint-only tests use a threshold strictly below L/5. Otherwise the checked margin 10⁻¹¹ in the comparison between r² and 5b dominates both rounding errors. When 5b<L the endpoints already suffice and adding any further value to a minimum can only weaken the bound.

For an endpoint or a tangent put z=r². At a tangent the evaluated expression for either endpoint q of the chosen tangent interval is

    c z + (b−z)/(rz) − b + (q−z) [c + (z−3b)/(2 z² r)].

Here q can be L, H, or min(5b,H). Rounding of the decimal radius constants and their squares, and the evaluation of this minimum, perturb q by less than 4·10⁻¹⁵. The absolute slope is below 161000. The sum of absolute monomials in the displayed expression, expanding differences before bounding, is at most

    256·5.62 + (256+5.62)/0.027 + 256
    + 11.24·(256 + (5.62+768)/0.00486) < 1.82·10⁶.

Each monomial traverses fewer than 40 rounding operations, including repeated uses of rounded z in products and denominators. The product error bound 40·2⁻⁵³/(1−40·2⁻⁵³) applies to these operations and their reciprocals. All denominators here are positive products, with no subtraction. The endpoint expressions are smaller even allowing for rounding of their input decimal constants. The absolute arithmetic error per value is below 10⁻⁸ including q. Errors of magnitude below the smallest normal number can be treated additively, with negligible amplification under these same denominator bounds. Minima preserve absolute error bounds. The allowance for the scalar calculation is 2·10⁻⁸ per edge. Argument errors are accounted for separately below.

## From exact coefficients to a positive lower bound

A coefficient of a vertex argument or an unnormalized control is evaluated by integer matrix multiplication followed by division by a constant. For the ordinary test every initial unscaled coefficient has magnitude below 1500 as checked after conversion. For the mixed test it is below 128. Use 1501 and 129 respectively to include both rounding errors. In both tests |center| + radius ≤ 2.5 in every direction, and the center and radius are exact dyadics.

* In the ordinary test the sum of absolute contributions per edge is at most 1501·(1+9·2.5)+1. Allow 32 roundings along any contribution. These account for conversion and division, a multiplication by a coordinate, at most ten additions to the central term, the unit offset and addition of the radius terms. The absolute input error is below 1.4·10^−10.
* For a mixed field each of the ten terms of Y or Z contributes at most 129·(1+9·2.5) in absolute sum before collecting terms. Allow 22 roundings through forming the 49 coefficients, including the integer conversion, division, substitution and symmetrization. The resulting error in absolute sum is below 7.5·10^−11. The control matrix has entries 0,1,−1. The absolute sum of the 49 rounded coefficients is checked to be below 150. A further 52 roundings contribute less than 10^−12 to the control evaluation. The chosen γ is taken to be the exact value of the binary64 result, anywhere in [0.19,8]. The division by γ and addition of 1 have errors below 10^−13 on the checked range. In units before division by γ, the absolute argument error is below 10^−10.

For any s in [L,H] the sum |s| + |s^(−3/2)−1| is less than 40. Taking the infimum preserves this Lipschitz bound in the maximum norm on the two arguments. Even using 1.5·10^−10 for both cases and all 21 edges, the total possible increase is at most 1.26·10^−7 after multiplying back by γ. This is separate from the per-edge scalar evaluation allowance. On rounded arguments of magnitude at most 256 the true scalar minimum lies in [−11000,11000] by direct substitution of the endpoint bounds on s and s^(−3/2). Replacing a more negative lower estimate by −11000 is safe. Every value used in the final sums then has magnitude below 11001.

For a signed chart polynomial, weight each monomial coefficient by 2.5 to its total degree. Their absolute sum is checked to be less than 80, including the constant from subtracting the bound. Use 84 to allow for rounding and also for keeping the two parts of the constant separate before cancellation. The bound used for the first 105 determinants is D7/DD ≥ 1/√7, where DD = DM³ and D7 is rounded up. Both the signs and the two extra ordering polynomials use the same coefficient table in the check.

At most twelve multipliers have total less than 1801 for an ordinary box, or less than 2001 per selected corner of a mixed box. These are nonnegative binary64 numbers interpreted exactly. The evaluation `cubeval` contracts each polynomial with three four-component vectors of corner values. It orders the bits by rows 2, 1, 0, with entries z, u, v or z, X, Y within a row. The array `JWEIGHT` gives the corresponding bit values for the nine coordinates. The permutation for the first three directions uses the low bit first. For the remaining six directions it uses the high bit first. The ordinary test reverses the order of the first three bits to match `bits`. For the mixed test `MIX` groups the opposite products as in the Bernstein formula. Each control takes at most eight products of corner data with equal weights 1/8, including repetitions.

Even allowing 128 roundings on each term for forming rational coefficients, products, contractions and accumulation gives absolute error at most 84·2001·128 u/(1−128 u) < 3·10⁻⁹. When multiplying by the sparse matrix `MIX`, a row has only eight nonzero entries or fewer. Products and additions of zero are exact.

The last sum, scaling and addition to the chart term use fewer than 26 roundings on a path. Using 8·21·11001 + 84·2001 gives an error below 10^−8. The program deducts 2·10^−7 per ordinary vertex and 10^−6 per mixed control after the per-edge deductions. Both cover the input, chart and final accumulation errors with room to spare. Strictly positive results are required for every tested vertex or control. Taking the minimum of the results introduces no arithmetic error.

## Provenance and scope

The problem is [the complete list of spatial central configurations of seven equal masses](https://lefttosolve.com/physics/p/spatial-central-configurations-seven-equal-masses). Ivan Besevic's [Table 1](https://hexagonmath.org/pdf/2611.01279v1) identifies the twenty previously certified examples. This work reconstructed and checked its own coordinates. Moczurad and Zgliczyński gave the earlier [five- and six-body counts](https://arxiv.org/abs/2006.06768). Left to Solve note 2688190 by treybeathard-jpg supplied the axial comparison and separation argument. Note 3073291 by 0thomas proposed the dual force test. The calculation was made with Codex (GPT-6) on 24 December 2026. A smaller encoding of the same cover was checked on 26 December 2026. This is a computer-assisted bound submitted for mathematical review.
