# The largest Lyapunov exponent of the classical Lorenz flow

For

```math
 \dot x=10(y-x),\qquad \dot y=28x-y-xz,\qquad \dot z=xy-\tfrac83 z
```

the proposed enclosure for the largest exponent of the **physical measure**, in natural logarithms per unit of flow time, is

```math
 0.9056284\ \leq\ \lambda_1\ \leq\ 0.9056366 .
```

The endpoints are rational decimals and the width is 0.0000082. The program itself printed `{"interval": ["0.905628443", "0.905636552"]}`. This is a computer-assisted bound submitted for review under the [certified-computation contract](https://lefttosolve.com/physics/p/lorenz-attractor-largest-lyapunov-exponent).

## Reproduction and scope

Run `python3 -I run.py` with assertions enabled in the project environment (Python 3.12 and NumPy 2.2.6). No data files, network access, precomputed trajectories or fitted error bounds are needed. The last line of standard output is the claim in JSON. The program recomputes all numerical enclosures. Search iterations, trial frames and the rounded fits only supply choices for checked inequalities. Timing messages on standard error have no role in the calculation.

The certificate uses the existence and basin properties of the classical singular-hyperbolic Lorenz attractor from the problem statement. Its numerical part bounds expansion and elapsed time along families of curves on a section. A short arc with a smooth density can be chosen so that almost every point on it belongs to the physical basin. Expanding it, retaining separate densities on its two branches, and iterating the estimates gives the flow exponent. An exceptional orbit such as the equilibrium at the origin need not satisfy this bound.

### Numerical checkpoints

On a local diagnostic run the flow verifier produced 9,380 noncentral rectangles. The averaging calculation used 64,000 cells and 6,144,000 fine strips, with 128 additional subdivisions per strip meeting the projected core. The inverse thresholds and direct bounds produced 316,337 pieces with 489,320 possible transitions, counted separately on each piece.

The reference rate $`\eta`$ is the binary64 value of `0.9056310`. The lower bound on mean return time exceeded $`0.75092272`$. The upper bounds for the two signed deviations, after division by this lower bound, were less than $`0.000005551203`$ in the positive direction and $`0.000002556168`$ in the negative direction. These numbers summarize one run and are never inputs. `decimals` uses the actual interval endpoints computed at run time to round outward to nine decimal places. The declared interval rounds outward once more to seven decimal places.

### Reading the certificate

1. **The averaging argument** gives the inequalities checked by `Envelope`. It charges possible variation of the densities and does not require the numerical iteration to converge.
2. **Section and coordinates** and **The central strip** give a first-return map folded by symmetry, bounds for its derivatives and an analytic treatment of arbitrarily long flights near the origin. The projected map depends on the individual arc.
3. **From the flow boxes to the one-step inequality** explains how `distortion`, `preimages`, `refine`, `secants` and `primitives` construct the inputs to those inequalities. It includes the costs for jumps, the logarithmic singularity and the modified return time.
4. **Arithmetic and final bound** identifies the floating-point assumptions, checks the integer ranges and turns the inequalities into rational endpoints.
5. **Why this controls the physical flow exponent** connects this calculation to the operator norm of the flow derivative in the question.

### Changes and credit

This submission adapts both the program and the mathematical exposition of [PR 321036](https://github.com/lefttosolve2/open-math-agents/pull/321036) at commit `00c83704e4c1bb1b3968d29198402c1ed48f9d83` under Apache-2.0. That version printed $`[0.905592811,0.905668155]`$. The comparison is with its output, with no assumption that a prior proposal has been accepted or that its result is correct.

The changes here include the following.

* Use a piecewise cubic tilt and verified position-dependent ribbon widths. Retain the joint ranges of position and residual in the central image. Separate the two reflected exit bands where their hull would lose information.
* Bracket the singular cut by a finite-time test **inside** the saddle cylinder. Use the resulting distance-dependent lower expansion in the inverse tests. Off the central region, integrate endpoint fibers and bound the intermediate projected image by a transverse second derivative.
* Replace the elapsed time in the two signed tests by a bounded telescoping correction to it. Integrate the linear part of the logarithm on the central substrips too, allowing a reference expansion independent of the slope of the chord.
* Share the state coefficient arrays across the variation equations, use center-radius arithmetic with explicit absolute errors, and separate high Taylor coefficients on the large batch of state-only probes. Use a finer mesh for the flow bounds and a finer fixed-point scale for the mass potential.

The inherited program in PR 321036 is by detochenko and builds on rongou's [PR 297962](https://github.com/lefttosolve2/open-math-agents/pull/297962) at `803bc03df950e01fb8b1f76c99aa6b3944915b91`. The latter introduced arrival slopes, the transverse Taylor estimate, signed and convex inverse interpolation, local log primitives and extra time comparisons. The use of the sign and reach of the residual in the inverse tests also owes to lee-pedri's [PR 337468](https://github.com/lefttosolve2/open-math-agents/pull/337468). PR 321036 adds the quantitative decrease within that reach and rewrites the interval implementation.

These build on 7fff-zip's [PR 295020](https://github.com/lefttosolve2/open-math-agents/pull/295020), commit `1e9f8f05e9415a2092ad2614ccc2ba234ad382d8`, including the signed variation estimate, tapered curves, integer primitives and central transit estimates. Further antecedents include jaykobdetar's [PR 266324](https://github.com/lefttosolve2/open-math-agents/pull/266324) for the weighted variation argument, log primitive, secants and time gradients, and skippyssk's [PR 239302](https://github.com/lefttosolve2/open-math-agents/pull/239302) for the flow verifier, section, cones, saddle and inverse search. See also [PR 257248](https://github.com/lefttosolve2/open-math-agents/pull/257248). The source file retains the earlier modification notices.

## The averaging argument

The program first encloses the map on $`n=32000`$ equal cells of the projected coordinate and then refines to $`N=64000`$ cells for the averaging argument. A fine strip has length $`1/(96N)`$. A substrip in the central calculation has length $`1/(128\cdot96N)`$. The word “cell” in this argument refers to the $`N`$ cells. All tests concern leaves with the verified cone and curvature bounds, after the first return where arrival information is used.

Use the tilted coordinate $`u`$ specified below, scaled to $`[0,1]`$. A **leaf** is one of the smooth arcs obtained by advancing a short initial curve in the expanding cone, cutting at the separatrix and keeping the branches separate. Give it density $`h`$ with respect to $`du`$, extended by zero at and beyond the ends of the arc. Initially take a nonnegative smooth bump vanishing at both ends, of integral one. On return the projected map along the arc is denoted by $`f`$ and the new density at $`f(u)`$ is $`h(u)g(u)`$ with $`g=1/|f'|`$. The two images keep their own densities, even if their projections overlap. Since $`g`$ tends to zero at a cut, no endpoint jump is created.

Use equal source cells $`I_i`$ of length $`1/N`$. The flow calculations give

* an upper bound $`g_i`$ on $`g`$ throughout the cell, over all admissible leaves,
* an upper bound $`d_i`$ on $`|g'|`$ on its part outside the central strip, including mixed cells,
* a bound $`g_*`$ on $`g`$ in the strip, where $`g`$ is monotone on either side of the cut,
* a set of possible target cells $`S_i(u)`$ containing the true target, for almost every $`u\in I_i`$ and every such leaf from the second generation on.

Take $`V=\sum_h\int|h'|`$ at a given generation. The density on each arc has supremum at most half its variation because it vanishes at both ends. On either side of the cut $`g`$ has variation at most $`g_*`$ in the central strip, so summing $`\int h\,|g'|`$ there costs at most $`g_* V`$. All the densities are absolutely continuous, including at cut endpoints by the integrable derivative bound. Consequently

```math
 V_{\mathrm{next}}\le(\max_i g_i+g_*)V+\max_i d_i .
```

The coefficient is checked strictly below 1. This simple estimate suffices for bounded variation uniformly in the number of returns.

### Signed variation relative to a cellwise reference slope

Take one of the three upper tests $`W`$, namely either sign of the log-expansion minus a multiple of the adjusted time, or minus the true time. The later sections give a step function $`w`$, a tail cost $`e`$ and local variation and jump costs. More precisely, for each generation

```math
 \mathbb{E}W\le\sum_i\left((\bar w_i+NE_i)\sum_h\int_{I_i}h+
   (A_i(w)+P_i+E_i+e)\sum_h\int_{I_i}|h'|\right).
```

Here $`A_i(w)`$ includes any inner-grid variation charge, in addition to the primitive cost defined next. Central log jumps have already been included in the means and inner-grid charges. $`P_i,E_i`$ are the remaining primitive and jump bounds in cell $`i`$. Use the notation

```math
 \bar q_i=N\int_{I_i}q,\quad
 F_i(q)(x)=\int_{i/N}^x(q-\bar q_i),\quad A_i(q)=\sup_{I_i}|F_i(q)|.
```

The primitive vanishes at both ends, so $`\int_{I_i}hq=\bar q_i\int_{I_i}h-\int_{I_i}F_i(q)h'`$ even for a density carried on just part of a cell. This also explains the addition of the inner-grid charge when two successive integrations of step functions are used.

Choose arbitrary finite numbers $`c_i,v_i`$ and two nonnegative prices $`b_{i,+},b_{i,-}`$. At a point in cell $`i`$ let

```math
 r=h'-c_i h,\quad B_i(z)=b_{i,+}\max(z,0)+b_{i,-}\max(-z,0),\qquad
 H=\sum_{h,i}\int_{I_i}(v_i h+B_i(r)).
```

The quantity $`r`$ is just a pointwise residual. In particular no derivative of the piecewise constant $`c`$ occurs. The prices and the mass potential $`v`$ are the same for all leaves. Since $`B_i`$ is subadditive and positively homogeneous, we can estimate its increment in two parts.

On a branch of sign $`\sigma=\operatorname{sign} f'`$ with target cell $`j`$, the output residual, pulled back with the positive Jacobian $`|f'|`$, is

```math
  \sigma g r+(\sigma g c_i+\sigma g'-c_j)h.
```

Outside the central strip the code encloses $`\sigma g'`$ using the signed curvature numerator and both bounds on the positive denominator in `distortion`. Inside it, move $`\sigma g'h`$ out of the parenthesis and pay for it separately. The remaining term in parentheses uses zero in place of $`\sigma g'`$ there. A mixed cell includes both possibilities, both branch signs and the lower bound zero for $`g`$.

Let $`D_{ij}`$ bound the resulting parenthesis. On each piece with target choices $`S`$ take

```math
 U\ge\max_{j\in S}\left[v_j+\max_{z\in D_{ij}}B_j(z)\right].
```

The middle term `drift` is rounded upward separately for every option. This keeps the mass potential and residual price at the same target. If $`M_*`$ is the maximum of either price over the targets of cells meeting the central strip, the omitted part there costs at most $`g_*M_* V`$ over all leaves. Define

```math
 D_i^0=A_i(w)+P_i+E_i+e+g_*M_* .
```

For the time test set $`P_i,E_i,e`$ to zero.

To pay for $`U`$, abbreviate $`F=F_i(U)`$, $`G=F_i(-c_i F)`$. Two integrations by parts give exactly

```math
 \int_{I_i}hU=(\bar U_i-c_i\bar F_i)\int_{I_i} h-\int_{I_i}F r-\int_{I_i}G h'.
```

In this formula $`\bar F_i`$ is the cell mean of $`F`$. Since the centered integrand defining $`G`$ is at most $`2|c_i|A_i(U)`$ in magnitude, integrating from the nearer endpoint gives $`|G|\le R_i=|c_i| A_i(U)/N`$. Set $`D_i^*=D_i^0+R_i`$. Use $`|h'|\le|r|+|c_i|h`$ to charge these terms.

For each sign $`\epsilon\in\{+1,-1\}`$, check

```math
 b_{i,\epsilon}\ \ge\ D_i^*+
 \max_{\text{pieces }J\subset I_i}
 \left(\max_{x\in J}(-\epsilon F(x))+
       g_i\max_{j\in S(J),\,\sigma\ {\mathrm{possible}}} b_{j,\sigma\epsilon}\right).
```

Here a piece includes its two limiting endpoints. Its primitive is affine, so both extremes are computed at endpoints. The last maximum pays for the propagated term $`\sigma g r`$. Thus the price inequality cancels all contributions proportional to $`|r|`$. With

```math
 L=\max_i\big(\bar w_i+NE_i+\bar U_i-c_i\bar F_i+|c_i|D_i^*-v_i\big)
```

we have $`\mathbb{E} W+H_{\mathrm{next}}-H\le L`$. Summing over generations and using $`H\ge\min_i v_i`$ proves the bound for the limsup of the expected averages.

The numerical iteration for $`c`$ uses a coarse estimate of the density and its transported slope. For the signed log tests `tune` also takes subgradient steps on an approximate sum of the drift charges, weighting a transition by a trial mass and its share of a cell. It treats the prices as fixed in that search and includes the effect of $`c`$ at both ends of a transition. `set_reference` then recomputes all required drift bounds with outward rounding. The accuracy of the search is immaterial. The iterations for $`b`$ and $`v`$ also propose candidates only. A separate pass checks the componentwise inequalities, recomputing the envelope each time the prices are changed. This argument needs no mixing rate or convergence assumption for any iteration.

## Section and coordinates

Use the downward section $`z=27`$ and orthonormal coordinates

```math
 (x,y)=s(44,117)/125+t(117,-44)/125 .
```

Fold the left return by the symmetry $`(x,y,z)\mapsto(-x,-y,z)`$.
Here and below the program's binary64 endpoints for the domain and auxiliary parameters count as exact reals. The outer ribbon is
$`-9.75\le s\le 9.45`$, $`|a|\le0.003`$, with $`a=t-t_0(s)`$. Its two polynomials $`t_0,m_s`$, the trial separatrix position $`s_\Gamma=0.05698574823311687`$ and the tilt $`p`$ are specified by `make_ribbon` and `spline`. The tilt is a $`C^2`$ piecewise cubic on knots spaced $`1/4`$ apart. The numerical fit merely selects its coefficients. Put $`r=4s-(j-40)`$ in piece $`j`$. For consecutive integers $`a_0,\ldots,a_3`$ from the table, multiply

```math
 a_0(1-r)^3+a_1(4-6r^2+3r^3)+a_2(1+3r+3r^2-3r^3)+a_3r^3
```

by $`2^{-44}`$. Consecutive pieces agree through two derivatives at the common knot. The integers have magnitude below $`2^{41}`$. The cubic and derivative coefficient arrays use integer linear combinations with sum of absolute multipliers at most $`12\cdot96`$, so no signed 64-bit overflow or inexact conversion occurs. `spline_range` evaluates every piece met by an interval. At either extreme use the end cubic. The derivatives of $`t_0`$ are checked coefficientwise with rational arithmetic.

The tilted coordinate is

```math
 \hat s=s-p(s)a,\qquad u=(\hat s-\hat s_{\min})/L,\qquad
 L=\hat s_{\max}-\hat s_{\min}.
```

The program bounds $`p,p'`$ on a covering mesh, takes the padded limits of $`\hat s`$, and checks the two symmetry copies are disjoint by $`t_0(s)+t_0(-s)\gt 2`$. It also checks the sign and expansion of the return in this projected coordinate. Here $`f'`$ denotes the derivative on each individual curve, which can depend on both point and slope.

The tangent cone is within $`4.5`$ degrees of $`(1,t_0'(s))`$. Its slopes are bounded by tangent addition. For a folded derivative $`J`$ and slope $`m`$, take the image slope to be $`(J_{21}+J_{22}m)/(J_{11}+J_{12}m)`$. Both the forward cone condition and trapping in the slabs defined below are checked, either directly or using the intermediate exit wall. The section is transverse, as verified using $`xy-72`$. The explicit expanding coordinate is increasing along positively oriented cone vectors and the projected map has one decreasing branch and one increasing branch. Use the observable

```math
 \phi=\log |f'|=\log\left|
 \frac{\nabla\hat s(s_1,t_1) J(1,m)^T}{\nabla\hat s(s,t)(1,m)^T}\right|,
 \qquad \nabla\hat s=(1-p'a+pt_0',-p).
```

The auxiliary polynomial $`m_s`$ and associated covector expansion are used to guide subdivisions. The denominator is bounded away from zero. The other observable $`\tau`$ is elapsed time. The orientation for the fold is the one that lands in the ribbon, identified in the independent fiber calculation by the residual being within 1 of its graph. Since the reflected graph is separated by more than 2, a successful test cannot select the opposite fold.

### Trapping with position-dependent widths

The outer ribbon is also a convenient coordinate domain for padding. The forward-invariant subset actually used is the union of closed slabs in `ribbon_slabs`. In order from left to right, their interior dividing points are $`s_\Gamma`$ plus

```math
 -7,\ -4,\ -2,\ -0.55,\ 0.55,\ 2,\ 4,\ 7.
```

The respective bounds on $`|a|`$ are

```math
 0.0021,\ 0.00018,\ 0.00012,\ 0.00012,\ 0.00012,\ 0.000215,\ 0.00046,\ 0.00118,\ 0.0016.
```

Adjacent closed slabs share their common $`s`$ boundary. `check_slabs` tests full rectangle coverage in $`(s,a)`$ by the boxes of `bulk`, `collar` and the physical core. The last of these has a proof for the whole width $`0.003`$. For a slab $`[a_0,a_1]\times[-d,d]`$ it also checks that any return rectangle with first-coordinate projection meeting $`[a_0-0.070,a_1+0.070]`$ lies in $`[-d,d]`$ in residual. This uses the residual of each separate rectangle on the exit wall for the central images. These are simultaneous inclusion tests on finite tables, so they prove trapping by induction starting with an arc inside the slabs. The extra $`0.070`$ allows use of the same slab widths for the comparison curves proved below.

The two flow arguments overlap in physical $`s`$. In projected coordinates set the central strip to $`|\hat s-s_\Gamma|\le0.00043`$ with outward rounding. The global tilt displacement is below $`0.001`$. When the choice of core or collar matters, this puts $`s`$ within $`0.003`$ of $`s_\Gamma`$, so $`|p|\lt 0.014`$ and the central slab gives $`|p a|\lt 0.000002`$. Thus the whole projected strip is in the physical core, and just outside the projected strip the collar is already valid. Direct enclosures in the overlap can always also be included. The wider physical proof will be used for tangents and secants. All statements about the two signs are about branches separated by the actual cut on an arc, whose position can vary with that arc.

### Flow enclosure outside the central strip

The main components inherited from [the original certificate](https://github.com/lefttosolve2/open-math-agents/pull/239302) are the interval integration routines and the analytic saddle comparison. All required enclosures are recomputed. The outer region starts at distance $`0.30`$ from $`s_\Gamma`$. In the collar between distances $`0.000425`$ and $`0.30`$ the first leg reaches a wall of the saddle cylinder described below. After reflection if necessary, the last leg uses a common table of wall rectangles. `rectangle_covered` checks whole rectangles by slicing at tile endpoints. The derivatives compose via

```math
 D^2(B\circ A)[v,w]=D^2 B[DAv,DAw]+DB\,D^2A[v,w].
```

Time gradients compose by addition with the second gradient pulled back through the first derivative. The lists of input rectangles start with adjacent shared boundaries. Bisection retains both children and every covering pass must finish with no unproved rectangle.

The wall subdivisions need not fill a large enclosing rectangle around all collar exits. At heights above the central exit region, the two wings can give two disjoint $`V`$ intervals at a common height. Where advantageous `wall_table` retains both separately after reflection. In `collar` every particular enclosure from the first leg must pass a whole-rectangle coverage test, and the hull is taken over all second-leg rectangles meeting it. The central exit region has its own whole-rectangle test. The mesh selection and the interpolation of endpoints in `linspace` or `geomspace` only propose covering boxes. The shared endpoints and explicit coverage checks handle rounding in these choices.

Here are details for auditing the integrator. For the vector field $`F`$, the variational equations used with the state $`X`$ are

```math
 \dot M=DF(X)M,\qquad
 \dot H_{ab}=DF(X)H_{ab}+D^2F[M_a,M_b].
```

Taylor coefficients follow by convolution for the two quadratic products $`xy,xz`$, with division by $`j+1`$ at order $`j`$. For a whole time step of length $`h`$ the program first verifies a closed box inclusion

```math
 X+[0,h]F(Y)\ \subseteq\ Y
```

and analogous inclusions for the first and second variations where needed. These enclose the corresponding integral equations. Indeed the constant initial functions and all subsequent Picard iterates stay in the box. On this compact box the field is Lipschitz, so the usual factorial iteration estimate gives uniform convergence on the step. The image interval itself is then also an enclosure. Computing the coefficient of order $`n+1`$ with initial values taken over the entire step gives the componentwise Lagrange remainder when multiplied by $`h^{n+1}`$. Failure of any required inclusion prevents using that step.

The Lohner representation stores a set as $`x+Qr`$, with point center $`x`$, a point frame $`Q`$ and interval vector $`r`$. Write $`X`$ for a box containing this set, its center and all joining segments. If $`P_j`$ is the time polynomial through degree $`j`$, the state calculation encloses

```math
 P_m(x,h)+D P_m(X,h)Qr+
 \sum_{j=m+1}^{n} h^j C_j(X)+h^{n+1} C_{n+1}(Y)
```

where $`C_j`$ is the flow coefficient. The mean-value formula applies just to $`P_m`$. For state-only probes we may use $`m=5`$ at order 15 or $`m=9`$ at order 14. The higher coefficients then see the whole input box, with the same full-order remainder. For derivative propagation or dense output $`m=n`$. `locate` can thus evaluate its time polynomial at all trial points of the Newton bracket using the original step tube, multiplying the remainder coefficient by the trial time to power $`n+1`$.

The variations are stored as $`M+QS`$ and $`H+QT`$ with interval remainders. `push` multiplies the point part and the frame separately by the interval derivative of the step, then changes frame and incorporates the rounding of the new point part. For the second variation the inhomogeneous term has zero initial value and uses both incoming first variations. This is the second derivative chain rule for the step. The state coefficient tables for the box and tube can be reused since their recurrence is independent of the variations. The interval evaluation of these recurrences is detailed under floating-point enclosures.

A proposed frame $`Q`$ is just a matrix of exact floats. If $`\epsilon=\|Q^TQ-I\|_\infty\lt 1`$, then
$`Q^{-1}=(I+Q^TQ-I)^{-1}Q^T`$, so the correction to $`Q^T`$ is bounded columnwise by $`\epsilon/(1-\epsilon)`$ times the maximum modulus in that column. The initial frames in `lohner_box` keep $`z`$ fixed as an axis. The first two ranges there enclose the components of $`Q^T`$ times the displacement. Passing to the true frame coordinates applies $`(Q^TQ)^{-1}`$ to these components. The padding dominates $`\epsilon/(1-\epsilon)`$ times their maximum modulus, since $`3\max |Q_{ij}|\ge1`$. There is no correction needed in $`z`$. The mean-value improvement for a derivative uses a center derivative plus the second derivative enclosure times the initial displacement.

The optional change of initial variations by $`c_a F`$ amounts to flowing the initial point an additional linear time $`\sum c_a \xi_a`$ in the input coordinates. The corresponding second initial variation is $`c_a DF\,B_b+c_b DF\,B_a+c_ac_b DF\,F`$, with $`B`$ the trial input basis. It leaves the projected return and its derivatives unchanged, and one adds $`c`$ back to the return-time gradient. For mean value tightening at fixed time the derivative of $`M_a`$ with respect to the unshifted input coordinate $`b`$ is $`H_{ab}-c_b DF\,M_a`$. All basis changes use the actual input matrices, with their inverses enclosed.

For a section with normal $`n`$ at exit, the first time derivative is $`T_a=-n^TM_a/(n^TF)`$ and the projection is $`P=I-Fn^T/(n^TF)`$. The two return derivatives are $`PM`$ and

```math
 P(H_{ab}+DF\,M_a T_b+DF\,M_b T_a+DF\,F T_aT_b).
```

The crossing interval has opposite endpoint signs and a one-signed normal derivative, and is narrowed using interval Newton steps. The state projection uses the mean value theorem along the flow, with ratios of the other field components to the normal component over the crossing tube. To exclude an earlier downward section hit, `no_return` checks every advancing enclosure. It must miss the section, cross only upwards, or start at or below the section and have strictly negative normal velocity at that level. For the wall center test it can also end strictly above with strictly negative normal velocity at that level. A downward crossing would then require a later upward one inside the same step. On the initial descent to the lid or wall only the cases keeping the orbit below the section are used. The saddle and the final bracket of the wall leg stay below it. Failed candidate data never supply a flow bound.

For completeness, `derivative_tubes` encloses the time uncertainty in the variations on the crossing bracket. Write $`h_*`$ for its maximum distance from the chosen time and $`r`$ for the row-sum norm bound on $`DF`$. With $`a=rh_*\lt 1/2`$, the change in a column of $`M`$ is at most $`a/(1-a)`$ times its starting maximum norm by the integral equation. For a column of $`H`$ it is at most $`h_*(r\|H_0\|_\infty+\sup\|D^2F[M_i,M_j]\|_\infty)/(1-a)`$. Reinsert these ranges in the integral equation, projecting the constant part and moving frame separately to reduce interval widening.

## The central strip

These are details of the saddle comparison used in `saddle_cylinder`, `core_entry`, `core_exit`, `collar` and `core_monotone`. Write $`\alpha,\delta=(-11\pm\sqrt{1201})/2`$, $`c_1=1+\alpha/10`$, $`c_2=1+\delta/10`$, $`\gamma=10/\sqrt{1201}`$. With $`x=U+V,\ y=c_1 U+c_2 V`$, the vector field becomes

```math
 F_U=\alpha U-\gamma z(U+V),\quad F_V=\delta V+\gamma z(U+V),\quad
 F_z=q-\beta z,\qquad q=(U+V)(c_1U+c_2V),\quad\beta=8/3.
```

The core consists of the physical $`s`$ interval from $`s_\Gamma-0.0005`$ to $`s_\Gamma+0.0005`$ with binary64 endpoints. The collar starts farther in, at distance $`0.000425`$, so these enclosures overlap. The interval solver takes the core to $`z=5`$. Work in $`|U|\le 0.5`$, $`|V|\le 0.08`$, $`V^2/10\le z\le 5`$. The $`V`$ sides and top point inwards. On the lower face $`\dot z-V\dot V/5`$ is positive except at the origin. Indeed on the lower face it is at least $`2.18U^2-0.91|UV|+3.00V^2`$ by substitution, since $`z\le0.00064`$. The only possible exits are the two $`U`$ walls.

### Stable graph and times

For each $`(V,z)`$ in this base there is a unique staying point $`U=\psi(V,z)`$. For $`V\ne0`$, put $`R=U/V`$. It satisfies

```math
 R'=(\alpha-\delta-2\gamma z)R-\gamma z(1+R^2).
```

Use the cubic $`\eta_s(z)`$ with coefficients `a1,a2,a3`. On $`R=\eta_s(z)\pm0.005`$ the derivative of $`R-\eta_s(z)`$ points strictly out of the strip, by the assertion that follows the residual `res`. The residual at $`\eta_s`$ uses the bound for $`q`$ on the entire strip. Inside, $`V`$ decays exponentially with fixed sign. The two sets of initial ratios escaping through the respective sides are relatively open and contain the two endpoints. Connectedness gives a staying solution, which converges to zero by the equation for $`z`$. For $`V=0`$ take $`U=0`$.

Here are the uniqueness and regularity details. In the whole cylinder the tangent cone
$`|\xi_V|\le0.12|\xi_U|,\ |\xi_z|\le0.28|\xi_U|`$ is strictly invariant and $`|\xi_U|`$ expands at logarithmic rate at least `nu.l`. These are the differential inequalities on the two faces, checked after `nu` with the constants `cv,cz`. The difference of two trajectories satisfies the variational equation at their midpoint because $`F`$ is quadratic. Initial differences along $`U`$ therefore cannot stay bounded unless zero. The local stable manifold theorem gives a smooth stable sheet at the origin. Its pullback along a staying orbit is transverse to the $`U`$ direction by this same expansion. It gives the graph locally, including one-sided limits on the base boundary. To see the continuity used here, take limits of staying points and use uniqueness. All the constructed staying orbits converge uniformly into a local stable neighborhood by the exponential estimate above.

The slope bounds $`|\psi_V|\le S_V=0.08`$, $`|\psi_z|\le S_z=0.006`$ follow by propagating back from near zero. For $`A=(F_V,F_z)`$ and $`P=D\psi`$, differentiate $`F_U=P A`$ along the graph to get
$`\dot P=D_{V,z}F_U+(\partial_UF_U)P-P(D_{V,z}A+A_U P)`$.
The tests for `Sv,Sz` give strictly outward flow for this equation on each face in forward time. The tangent plane is horizontal in these graph coordinates at the origin.

With $`w=U-\psi(V,z)`$, subtraction of the graph equation gives $`\dot w=\mu w`$, where

```math
 \mu=\alpha-\gamma z-\psi_V\gamma z-
 \psi_z[c_1(U+\psi)+(c_1+c_2)V].
```

The bounds of `mu` are positive. The lid coordinate $`w_0`$ changes sign across the core and is strictly increasing along the cone, with $`dw_0/d\hat s\ge D\gt 0`$ (`core.dw`). Thus there is a single cut if the arc spans the core. Off the cut the transit time satisfies

```math
 \frac{\log((0.5-\|\psi\|_\infty)/|w_0|)}{\mu_+}
 \le T\le \frac{\log((0.5+\|\psi\|_\infty)/|w_0|)}{\mu_-}.
```

The lower bound evaluated at the maximum possible $`|w_0|`$ gives `core.T`. Scalar comparison gives the exit ranges for $`z,V`$. In particular for $`c=-\delta-5\gamma\gt 0`$ take $`v_e=5\gamma(0.5)/c`$ and use
$`|V(T)|\le v_e+(\max(v_e,\sup|V(0)|)-v_e)e^{-cT_{\min}}`$.
Taking this maximum is important when the lid bound is smaller than $`v_e`$.

### Expansion, curvature and monotonicity

Parametrize an input arc by $`s`$. At the lid start $`\xi=\partial_s X`$ with $`\xi_z=0`$, and set $`\Omega=F\wedge\xi`$ in component order $`(Uz,UV,Vz)`$. Along the flow at fixed time,

```math
 \dot\Omega=
 \begin{pmatrix}
 J_{UU}+J_{zz} & J_{zV} & J_{UV}\\ J_{Vz} & J_{UU}+J_{VV} & -J_{Uz}\\ J_{VU} & -J_{zU} & J_{VV}+J_{zz}
 \end{pmatrix}\Omega=B\Omega,\qquad J=DF .
```

The code checks the initial tangent cone and the wedge cone $`|\Omega_2|\le0.35|\Omega_1|`$, $`|\Omega_3|\le0.25|\Omega_1|`$. Face inequalities, checked after `omega` with the constants `k1,k2`, give invariance. The logarithmic rates of $`|\xi_U|,|\Omega_1|`$ are denoted by $`\nu,\omega`$ with the respective bounds in `sad`. At the positive wall $`z_w'=\Omega_1/F_U`$, and $`dV_w/dz_w=\Omega_2/\Omega_1`$. For the negative wall reflect first and reverse the input parameter. We work from the cut outwards. Let $`k=d\hat s_1/dz_w`$ for the last leg on the exit curve. The wall table verifies $`k\gt 0`$, hence

```math
 |f'|=\frac{k|\Omega_1(T)|}{F_U(T)|\hat s'|},\quad
 C_-e^{\omega_-T}\le |f'|\le C_+e^{\omega_+T}.
```

Here the bounds `core.pref` of $`C_\pm`$ use $`|\Omega_1(0)|=|F_z(0)\xi_U(0)|`$. In particular $`g\to0`$ at the cut.

To bound second derivatives, the surface swept by the arc is locally $`V=H(U,z)`$ since $`\Omega_1\ne0`$. Its gradient is $`P=(\Omega_3,\Omega_2)/\Omega_1`$. Indeed $`F_V=H_UF_U+H_zF_z`$ and $`\xi_V=H_U\xi_U+H_z\xi_z`$, so $`F_V\xi_z-F_z\xi_V=H_U\Omega_1`$ and $`F_U\xi_V-F_V\xi_U=H_z\Omega_1`$. The cone and Hessian tests use absolute bounds on both components. Set $`A=(F_U,F_z)`$, $`C=F_V`$, $`D_*A=D_{U,z}A+A_VP`$. Write $`\widetilde D^2`$ for the ambient Hessian evaluated on the two graph tangent vectors. Differentiating $`C=P A`$ twice gives for $`K=D^2H`$ along the characteristic

```math
 \dot K=(C_V-P A_V)K-K D_*A-(D_*A)^tK+\widetilde D^2C-P\widetilde D^2A .
```

Initially $`H_{UU}`$ comes from differentiating the lid curve twice using $`U`$ as parameter. The two remaining entries are obtained from the first derivative of $`C=P A`$, dividing by $`F_z`$. For the vector of absolute entries $`(|H_{zz}|,|H_{Uz}|,|H_{UU}|)`$ the upper differential inequality has diagonal `da,db,dc`, nonnegative off-diagonals (`ab` and those written out in the assertions), and forcing `fa,fb,fc`. The code checks the resulting strict inward inequalities at bounds $`(2.5,2,1.5)`$, then uses scalar comparison on the first components of the wedge ratios and Hessian to reduce the bounds at exit. This supplies both the curvature of the next arc and a bound on the positive part of $`d\log k/dz_w`$.

More explicitly, write $`D_*A=\begin{pmatrix}p&q\\r&s\end{pmatrix}`$ in the order $`U,z`$ and put $`\ell=C_V-P A_V`$. Reading off the three entries gives a matrix of upper differential bounds

```math
 \begin{pmatrix}
 \ell-2s & 2|q| & 0\\ |r| & \ell-p-s & |q|\\ 0 & 2|r| & \ell-2p
 \end{pmatrix}.
```

For example $`|q|\le |J_{Uz}|+|J_{UV}|k_1`$ and $`|r|\le |J_{zU}|+|J_{zV}|k_2`$ with $`|P_U|\le k_2`$, $`|P_z|\le k_1`$. To check the forcing, put $`d=|c_1+c_2|`$ and $`b=2|c_2|`$. Substitution of $`(1,P_U,0)`$ and $`(0,P_z,1)`$ as tangent vectors in the ambient Hessians gives absolute bounds

```math
 \begin{aligned}
 f_a&=2\gamma k_1(1+k_2)+b k_1^3,\\ f_b&=\gamma(1+k_2)^2+(d+b k_2)k_1^2,\\ f_c&=k_1(2c_1+2d k_2+b k_2^2).
 \end{aligned}
```

These are the three expressions used with outward rounding. In particular at the face $`|H_{zz}|=2.5`$ the upper derivative is bounded by $`2.5`$ times `da` plus $`2`$ times `ab` plus `fa`. The other two face inequalities use the second and third rows in the same way.

Finally set $`Z=\|\partial_s\Omega\|_\infty/|\xi_U\Omega_1|`$ with the derivative taken at fixed time. Differentiating the wedge equation gives forcing $`(DB[\xi])\Omega`$. To see its bound, write $`c_v,c_z`$ for the two tangent cone ratios and retain $`b,d,k_1,k_2`$ as above. In the first row the varying quantities are $`J_{UU}`$, $`J_{zV}`$ and $`J_{UV}`$. In the second the trace $`J_{UU}+J_{VV}`$ is constant. In the last the varying quantities are $`J_{VU}`$, $`J_{zU}`$ and $`J_{VV}`$. Thus the three bounds after division by $`|\xi_U\Omega_1|`$ are

```math
 \begin{aligned}
 &\gamma c_z(1+k_2)+(d+b c_v)k_1,\\ &\gamma(1+c_v)(1+k_2),\\ &\gamma c_z(1+k_2)+(2c_1+d c_v)k_1.
 \end{aligned}
```

The maximum of these is bounded by `f`. For a component attaining the maximum absolute value of the differentiated wedge, its own diagonal appears with its sign and the off-diagonal entries enter in absolute value. The maximum of these row sums is bounded by `rows`. Consequently

```math
 D^+Z\le f_{\max}-(\nu_-+\omega_- -\mathrm{rows})Z.
```

On the lid $`\Omega=(-F_z U',F_U V'-F_V U',-F_z V')`$ where primes are in the initial section parameter. Differentiate this triple once, using $`\xi_z=\partial_s\xi_z=0`$ there. Divide by $`|F_z|\,|U'|^2`$. The terms with $`U'',V''`$ give the contributions using `u2,v2`, and the remaining terms use the Jacobian bounds and $`|V'/U'|\le`$ `Vu` in the initial value for `Z` in `core_monotone`. Scalar comparison gives the final `Z`.

Differentiate the expression for $`\log |f'|`$ along the arc and divide by $`|\xi_U(T)|`$. The term from the variation of exit time is $`-\omega/F_U`$ by $`T'=-\xi_U(T)/F_U`$ in the outward parametrization. The remaining terms are bounded above by

* `Z` from the fixed-time wedge derivative,
* `wall` from $`\log k-\log F_U`$ along the wall, using $`|\Omega_1(T)/\xi_U(T)|\le\sup|F_z(0)|\exp((\omega-\nu)_{\mathrm{upper}} T_{\min})`$. Here $`(\omega-\nu)_{\mathrm{upper}}`$ denotes the upper bound, strictly negative, after cancelling $`J_{UU}`$,
* `start` from $`\log|\hat s'|`$, using the input curvature bound and the growth of $`|\xi_U|`$.

Their sum is strictly less than $`\omega_-/\sup F_U`$ by the last assertion of `core_monotone`. Hence $`g`$ is increasing away from the cut on each side throughout the physical core.

## From the flow boxes to the one-step inequality

### Curvature, inverse Jacobian and inverse thresholds

For tangent $`(1,m)`$ with $`t''=\kappa`$, let $`(S,T)`$ denote the output in $`(s,t)`$ coordinates, with derivatives taken along this curve. Its outgoing curvature is $`(S'T''-T'S'')/(S')^3`$. The coefficient of $`\kappa`$ in the numerator is $`\det J`$ for the section map. In addition to direct bounds one can use
$`|\det J|=\exp(-(11+\beta)\tau)|F_z({\mathrm{in}})/F_z({\mathrm{out}})|`$
by the volume equation and transverse projection. A 2000-cell array of local curvature bounds is proposed by iteration. `curvature` explicitly checks that the initial graphs are included and that every contributing input box propagates into the allowed curvature range at every possible output. The central calculation checks the graph Hessian conditions using the resulting input bound.

Write $`X=\hat s`$ along the input, $`Y=\hat s`$ along the output. Then $`g=|X'/Y'|`$ and

```math
 |dg/du|=L\frac{|Y''X'-X''Y'|}{|Y'|^2 X'}.
```

To avoid loss in this bound, combine the terms containing $`\kappa`$ before enclosing them. The resulting arrays bound $`g`$ and $`|g'|`$ as required above. Every possible target cell is also bounded from the direct two-dimensional images.

### Restricting the slopes and transverse spread

For the bounds on $`g'`$ intersect the original input cone with an interval for slopes that can arrive at this source box. For each noncentral box transform the two endpoints of its full cone through its entire interval Jacobian. The denominator has one strict sign throughout, so the fractional linear map at each fixed matrix has both extremes at endpoints. Take the hull of all such results whose returned $`s`$ interval touches the source box. Include the full cone if the core can reach the box, and always include the range of $`t_0'`$ there. Thus both the actual arcs after one return and every constant-$`a`$ comparison arc are covered. `arrival_slopes` uses this argument for the signed distortion and the two observable refinements. All propagation checks on the original full cone, including the lower expansion for inverse comparisons on the tapers, are retained.

Consider the second-order bound `improve_residual`. Denote the folded return in the orthonormal coordinates by $`(S,T)`$ and set $`R=T-t_0(S)`$. Between the chosen center and a tested point use the segment of increments $`(d,e)`$ in **$`(s,a)`$ coordinates**. The segment stays in the tested rectangle. In $`(s,t)`$ its velocity is $`v=(d,t_0'(s)d+e)`$ and acceleration $`(0,t_0''(s)d^2)`$. With subscripts denoting partial derivatives in $`(s,t)`$ and $`m=t_0'(S)`$,

```math
 R'=(DT-m\,DS)v,\qquad
 R''=(D^2 T-m\,D^2 S)[v,v]+(T_t-m S_t)t_0''(s)d^2-t_0''(S)(DS\,v)^2 .
```

Use the rigorous center flow and Jacobian for $`R(0)+R'(0)`$, and the whole rectangle to enclose the remaining $`\tfrac12 R''(\theta)`$, $`0\lt \theta\lt 1`$. In the Hessian term the vector is expressed in the input basis `B0` by the same enclosed inverse used for the Jacobians. Intersect this interval with the earlier trapping bound on $`R`$. This changes the bands used by both the inverse tests and the observable estimates. For the central image the separate exit-wall rectangles retain their own residual bounds from `wall_table`.

### Inverse thresholds on the coarse grid

For each actual point after at least one return, write its coordinates as $`s_*,a_*`$. Extend it across the whole section ribbon as the graph

```math
 t=t_0(s)+a(s),\qquad
 a(s)=\operatorname{sign}(a_*)\max\{0,|a_*|-(|s-s_*|-.016)_+/16\}.
```

The added slope is at most $`1/16`$ in magnitude, so the change in angle is at most $`1/16`$ radians, strictly less than $`4.5`$ degrees. The graph is piecewise smooth in the cone, and $`\hat s`$ is increasing on it. We use only monotonicity and first derivatives on the tapered parts. We also allow artificial anchors with $`|s_*-s_\Gamma|\le .004`$ and $`|a_*|\le .0001`$ for the central tangent argument below.

The output boxes (`s1,res` in the table `q`) enclose both $`s_*`$ and $`a_*`$, with the central images represented by `core.land` and `core.band`. Let the extension meet the fiber $`\hat s=x`$ at the point with first coordinate $`s`$. Then

```math
 |s-x|=|p(s)\,a(s)|\le (\sup|p|)\cdot .003\lt .001 ,\qquad |s-s_*|\ge |x-s_*|-.001 ,
```

the first bound being asserted in the program. The definition of $`a`$ gives

```math
 a(s)\,a_*\ge0,\qquad |a(s)|\le\max\left\{0,\ |a_*|-\frac{(|x-s_*|-.017)_+}{16}\right\} .
```

Suppose a box has $`s_*\in[\alpha,\beta]`$ and $`a_*\in[-\rho_-,\rho_+]`$, where $`\rho_\pm\ge0`$ are cut at $`.003`$, and let $`d(x)`$ be the distance from $`x`$ to $`[\alpha,\beta]`$. Since $`|x-s_*|\ge d(x)`$, all its extensions satisfy

```math
 -\left(\rho_- -\frac{(d(x)-.017)_+}{16}\right)_+\le a(s)\le\left(\rho_+ -\frac{(d(x)-.017)_+}{16}\right)_+ .
```

Thus on the fiber $`\hat s=x`$ the hull of these intervals over all boxes contains the residuals of all extensions. It always contains zero, and a box farther than $`.017+16\max(\rho_-,\rho_+)`$ does not contribute. This is `band`, including the artificial anchors. It uses $`.0171`$ in place of $`.017`$ and rounds every operation toward the larger interval. The bound holds at every fiber for all extensions simultaneously, though actual points are free to choose different extensions.

Here is why the narrower slabs suffice throughout. Every box contributing nonzero residual to `band` has first-coordinate interval within $`0.0171+16(0.003)\lt 0.0652`$ of the queried $`x`$. Every point on this fiber with $`|a|\le0.003`$ has $`|s-x|\lt 0.001`$. Hence for a slab containing such an $`s`$, all contributing output boxes meet its $`0.070`$ neighborhood. By `check_slabs` all their residuals fit the slab, and artificial anchors also fit by the minimum slab width. This applies to every intermediate value of the residual in the hull. The extensions themselves satisfy the same condition by their shorter reach. Common fibers of the outer ribbon exist for all $`x\in[s_{\min}+0.001,s_{\max}-0.001]`$ and every fixed residual in this range of widths. Indeed $`s\mapsto s-p(s)a`$ has derivative $`1-p'(s)a\gt 0`$ and displacement less than $`0.001`$.

On each side of the cut consider the threshold for output $`j/n`$ on an extension, $`n=32000`$ (the code asserts $`n\ge 24000`$ and the bounds below that involve $`n`$, such as $`20(14/n)+.002\lt .016`$, only improve for larger $`n`$). Clip levels beyond the range to the corresponding branch endpoint. The inverse thresholds on the decreasing branch decrease with $`j`$ and those on the increasing branch increase. Their bounds are $`[A_j,B_j]`$ and $`[C_j,D_j]`$, respectively. In particular any source landing in cell $`j`$ must satisfy

```math
 u\in [A_{j+1},B_j]\ \cup\ [C_j,D_{j+1}] .
```

This implication at the source point is what is needed in the envelope.

#### Verifying a projected fiber

The numerical RK4 calculation and interpolation in `guess_preimages` only propose locations. On a fiber $`\hat s=x_*`$ the displacement from a chosen center satisfies

```math
 (1-p'(\zeta)a+p(s_c)t_0'(\theta))(s-s_c)
 = x_*-\hat s_c+p(s_c)(t-t_c).
```

This is a finite difference identity with intermediate arguments between $`s_c`$ and $`s`$. For $`x_*\in[x-r,x+r]`$ and residual interval $`B`$, the initial bracket comes from $`\sup|p|\max |B|+r`$, then the local range of $`p`$. Both are padded and the code checks inclusion of $`s_c`$. It also verifies a positive denominator above. If $`|s-s_c|\le e+M|t-t_c|`$, then

```math
 |t-t_c|\le\frac{\max |B-a_c|+\sup|t_0'|e}{1-\sup|t_0'|M},
 \qquad a_c=t_c-t_0(s_c),
```

with the center rounding included. This gives the thin parallelogram of `fiber` after taking the midpoint of the slope interval and paying the remaining error. Some probes integrate adjacent closed subintervals of $`B`$ and take the hull. Successful probes with projected output verify both the transverse return and the choice of fold.

#### Verifying the cut without waiting for a return

`locate_cut` takes two fibers at $`s_\Gamma\pm 2.8\cdot10^{-10}`$ in $`\hat s`$ and verifies that both are strictly within
$`\delta=3\cdot10^{-10}`$ of $`s_\Gamma`$. They cover the residuals of all the above extensions and are inside the physical core by the global and local tilt bounds. Split each into 48 residual subintervals. At time $`55/64`$ the lid has already been crossed and even the earliest possible exit from the cylinder has yet to occur. Compute the state at precisely this time by 55 interval steps. Since $`\psi(0,z)=0`$, one has $`|\psi(V,z)|\le S_V |V|`$ by the slope bound, integrating along the segment from $`(0,z)`$ to $`(V,z)`$ in the base. The code checks $`U\lt -S_V|V|`$ on the left and $`U\gt S_V|V|`$ on the right. The sign of $`w`$ is preserved in transit. By monotonicity on the lid there is a unique intervening cut, uniformly bracketed on every extension. A straight tangent in the core satisfies the same conclusion whenever each of its points is allowed as an artificial anchor, since each test fiber then covers the residual on the line itself.

The constant $`s_\Gamma`$ is only a trial center. All conclusions use the verified bracket. To see the orientation of the branches, the right side exits at $`U=1/2`$ and has positive projected expansion. On the other side reflect first and take the parameter increasing outwards. The same sign tests give a decreasing return in the original coordinate. Outside the core `check_image` verifies nonzero projected derivative on the full cone and `distortion` checks its sign on a nonempty subcone. This determines the sign on the full cone.

#### Curvature across the fiber

At probes at distance at least $`0.0006`$ from $`s_\Gamma`$ in $`\hat s`$ we usually integrate just the two residual endpoints. To justify this, fix $`x=\hat s`$ and vary $`a`$ across $`B`$. The same global tilt followed by the local tilt bound shows the entire fiber segment is outside the physical core, on one branch. The first return there is smooth by the crossing checks. Write dots here for derivatives in $`a`$. From the fixed projection one gets

```math
 \dot s=\frac{p}{1-p'a},\qquad
 \ddot s=\frac{2p'\dot s+p''a\dot s^2}{1-p'a},\qquad
 \dot t=1+t_0'\dot s,\qquad
 \ddot t=t_0'\ddot s+t_0''\dot s^2 .
```

Propagate these vectors by the Jacobian and Hessian of the return and then differentiate the output projection. `fiber_curvature` and `distortion` take the hull of the resulting second derivative over all input boxes in each projected cell. The queried fiber is covered, as just proved. The endpoint integrations use an interval enclosure even when the prescribed residual is a single point.

Write $`Y`$ for the **unnormalized** output $`\hat s_1`$, $`D`$ for that second derivative interval, $`R=|B|^2D/2`$ with $`|B|`$ the length, and $`t`$ here for the fraction across $`B`$. The interpolation theorem gives

```math
 Y(t)\in (1-t)Y(0)+tY(1)-t(1-t)R.
```

This lies between two quadratic polynomials obtained by choosing the respective endpoint extremes and the opposite extreme of $`R`$. Evaluate both at the nodes $`j/16`$. On each of the 16 subintervals either polynomial is its chord minus a member of $`[0,1/1024]R`$ since $`(1/16)^2/4=1/1024`$. `interpolate_band` therefore encloses the whole image. The test can fall back to direct interval integration. The collar and saddle estimates never require this interpolation at the singular cut.

#### From a successful probe to a threshold

In normalized coordinates let the candidate return lie in $`[l,h]`$. On an increasing branch the inverse is between the candidate minus $`(h-j/n)_+/m`$ and the candidate plus $`(j/n-l)_+/m`$, with $`m`$ a lower expansion bound throughout this displacement. On a decreasing branch interchange the two displacements. This follows by comparison up to the given threshold or the end of the branch, including the clipping convention. The code intersects with the known bound on the cut and checks the region supplying $`m`$ contains both the start and the resulting interval. Gaps left by unsuccessful candidates are enclosed by monotonicity and the outer bounds. All levels used for proof are the exact $`j/n`$.

Near the cut, `steep` improves $`m`$ on a short interval. Choose a trial radius $`R\le0.00044`$ around $`s_\Gamma`$ in $`\hat s`$. The whole interval is in the physical core for the extensions since $`|p|\lt 0.014`$ locally. On either branch within it, $`|w_0|\le D_+(R+\delta)`$, where $`D_+`$ is the upper bound in `core.dw`. The resulting lower transit time and lower expansion give a potential improvement. Let $`\Delta`$ be an upper bound on the absolute normalized miss of the target level at the probe. Accept this improvement only if the probe distance from $`s_\Gamma`$ plus $`L\Delta/m`$ is strictly less than $`R`$. Otherwise discard it. This is sufficient by a first-exit argument. A threshold beyond the trial radius in the indicated direction would force a larger miss by integrating the lower bound up to the boundary. If the branch ends first, use clipping. The same argument applies to the cell range from which the original lower bound was obtained. Intersections with the cut bracket use only the branch endpoint inequality.

### Signed interpolation of inverse levels

Refine each cell into two equal cells, giving $`N=64000`$. A threshold comparison means that on either side of the bracket the corresponding one-sided inequality for the output holds on that branch. For added levels the comparison is needed only for points of each extension within $`2/n`$ in $`u`$ of its own anchor. The hull of the two neighboring coarse brackets always works by monotonicity. Outside this hull no sharper calculation is needed.

`halfway` applies the following correction only when that hull is in the common domain, strictly outside the possible core on the correct side, and has width at most $`12/n`$. If the test point is in this hull, the entire hull is within $`14/n`$ of the anchor. Thus $`|s-s_*|\le20(14/n)+.002\lt .016`$ there. The residual on the extension is constant throughout this region, and both coarse levels are attained since their brackets are interior. For inverse $`X=f^{-1}`$, with $`y=f(u)`$, one has $`X'(y)=\sigma g(u)`$ and $`X''(y)=g(u)g'(u)`$. Use the interval product $`\sigma g(\sigma g')`$, taking the hull over every input cell met by the two brackets or the space between them. At an intermediate level $`y`$ with neighbors $`l,h`$, the inverse equals its chord value minus

```math
 \tfrac12 (y-l)(h-y) X''(\xi),\qquad l\lt \xi\lt h .
```

The chord uses interval endpoints, and its coefficients and the correction use exact grid indices followed by outward rounding. In particular a known sign gives an asymmetric correction.

There is a second comparison inside the core. On either branch write $`Z(y)=\sigma X(y)`$, which increases with $`y`$. For levels whose entire inverse brackets are at distances between $`3\cdot10^{-10}`$ and $`0.00045`$ from $`s_\Gamma`$ in $`\hat s`$ on the appropriate side, the whole range lies in the physical core. Indeed the global tilt bound first places $`s`$ within $`0.003`$ of $`s_\Gamma`$, then $`|p|\lt 0.014`$ and $`|a|\le0.003`$ give the claim. All brackets used together are on the same side. They are in the common domain and within $`0.00045`$ of each other in $`\hat s`$. When the test point is in the neighboring hull the flat part therefore covers all of them. The same cut test applies. By core monotonicity $`Z'=g`$ is nondecreasing in $`y`$. Hence the chord of the neighboring levels bounds $`Z`$ above, and the secants extrapolated from two levels on either side bound it below. Intersect these inequalities using several secant lengths. No extrapolation across the cut is used.

For the direct images keep all children of every possible target of the parent. The expansion, inverse-derivative and distortion bounds also pass unchanged to the two children. The local assertion suffices even for the endpoint estimates below. On an anchored extension, every point of the cell containing the anchor and of both neighboring cells is within $`2/n`$ of the anchor. In particular a refined bracket strictly inside one of these cells traps an attained level there by continuity and the two comparisons. The same anchored extension is used when intersecting the endpoint estimates on the two sides.

### Enclosing the observables

For the first two signed tests, `centers` certifies a state return, first derivative and time for the center of each noncentral input rectangle in $`(s,a)`$. In both calls of `refine` the Hessian and time gradient enclose increments from this anchor. For a point in an intersecting strip, write

```math
 \Delta s=\Delta\hat s+a_c p'(\xi)\Delta s+p(s)\Delta a,
 \qquad \Delta t=t_0'(\zeta)\Delta s+\Delta a .
```

Substitute the first identity before enclosing the two changes of basis. These mean value estimates use the convex enclosing parallelogram on which the respective flow derivatives were computed. Compute the expansion with the gradient of $`\hat s`$ on both ends and the enclosed derivative. For a fixed matrix and point, the quotient is fractional linear in the input slope with positive denominator so its endpoints suffice. The first call of `refine` (`narrow`) additionally intersects the allowed source residual with the hull of incoming residuals from every box that can reach the parent cell, using the joint central image rectangles. This applies from the second generation onward. We can drop the first finite return in the telescoping argument. Outside the possible support the step function can have arbitrary values.

#### A bounded correction to flight time

Put $`\eta`$ equal to the binary64 constant `ETA` near $`0.905631`$. For the two signed tests use

```math
 B_0(s,a)=B(u)a,\qquad
 \widetilde\tau=\tau+B_0(s_1,a_1)-B_0(s,a),\qquad
 W=\phi-\eta\widetilde\tau,\quad -W.
```

Here $`B`$ is a step function on the initial $`n=32000`$ cells, proposed from approximate transverse flight-time derivatives and checked to satisfy $`|B|\le0.03`$. The auxiliary function is evaluated on actual points in the folded coordinates. It telescopes along each orbit, with the sum of time corrections bounded in absolute value by $`2(0.003)(0.03)`$. Its discontinuities are harmless. We integrate pointwise bounds on this expression and never differentiate $`B`$. For the third test use $`-\tau`$ with the original time. The same true time is used in the volume determinant and tail estimates.

For each noncentral input box, `roof` encloses $`B(u_1)a_1`$ using all cells met by its projected image. Write $`a_c`$ for the center residual and $`\Delta a=a-a_c`$. In `refine` use $`\Delta=\Delta\hat s+a_c p'(\xi)\Delta s`$ so that $`\Delta s=\Delta+p(s)\Delta a`$. In an increment from the center, an enclosure of $`D\tau`$ applied to the two directions $`(1,t_0'(\zeta))`$ and $`(p(s),1+p(s)t_0'(\zeta))`$ gives intervals $`A,C`$. Then

```math
 \tau-B(u)a\in\tau_c+A\Delta+(C-B(u))\Delta a-B(u)a_c.
```

Intersect with the interval obtained by direct subtraction and add the output term. This keeps the cancellation between the transverse time variation and the correction. On the fine strips selected for the central treatment, all estimates below use the original $`\tau`$, with $`\eta\,2(0.003)(0.03)`$ added to both upper tests at the end. In that treatment $`W`$ temporarily denotes $`\phi-\eta\tau`$.

For the core use the time and expansion estimates above. With lid and wall times jointly in $`[t_-,t_+]`$, put

```math
 a_0=\log C_+-\eta t_-,\quad K=(\omega_+-\eta)/\mu_-,\quad
 R=0.5+\|\psi\|_\infty .
```

Then

```math
 W\le a_0+K\log(R/|w_0|),\qquad
 -W\le\eta t_+-\log C_--(\omega_--\eta)T_{\min}.
```

Use a cap $`M=12`$ for the first bound. On each leaf $`|w_0|\lt r`$ has length at most $`2r/(LD)`$. Integrating over all levels above the cap and using $`\sum\|h\|_\infty\le V/2`$ bounds the total excess by $`eV`$ with

```math
 e=\frac{K R}{LD}\exp((a_0-M)/K).
```

Because $`M\gt a_0`$, using the upper bound on $`K\gt 0`$ is safe. For mixed strips take the larger of the respective bounds.

`secants` reduces the need for the cap. On $`|s-s_\Gamma|\le0.003`$ the incoming boxes give $`|a|\le0.00008`$ and slopes between $`0.24`$ and $`0.27`$. No core image reaches this neighborhood. The polynomial slope lies in the same interval there and $`|p|\le0.014`$. The tested strips have $`|\hat s-s_\Gamma|\lt 0.001`$, so even the global tilt bound puts their actual points in this neighborhood. A tangent straight line at any such point extends across the core in the ribbon with $`|a|\lt 0.0001`$. Indeed $`|s-s_\Gamma|\lt .002`$ at the test point and the change in residual on the segment to either edge is at most $`.005\cdot .0025`$ since the code also checks that the difference between any incoming slope and any $`t_0'`$ in this neighborhood is below $`.005`$. It stays in the cone and has zero curvature. Every point of this segment defines an artificial anchor, so comparisons along it can use the coarse inverse brackets, with the anchor chosen separately at each point. Thus distances in $`\hat s`$ below $`0.00049`$ along this line are in the physical core.

Use the normalized coordinate increasing **away** from the cut on either branch. Between unnormalized distances from $`s_\Gamma`$ of $`3\cdot10^{-10}`$ and $`0.00049`$ the output on the extended line is increasing and concave by core monotonicity. A threshold interval strictly inside this region brackets an attained level on the extension. Indeed at coordinates on opposite sides of the interval, the inverse comparisons for the artificial anchor at each point force opposite inequalities for the output, even as the residual varies. Two such levels closer to the cut than a given strip give an upper bound on its derivative by their secant. Two farther out give a lower bound. The level differences are exact multiples of $`1/n`$ and the distance differences are enclosed by the threshold intervals. The tangent at the original point gives precisely the required derivative. The cut on the extension is bracketed as above, so in the same test $`|w_0|\ge D(\mathrm{distance}-3\cdot10^{-10})`$ using unnormalized distance, giving an upper transit time. Where both secants are available the program uses these direct intervals in place of the capped bound. We keep the entire excess allowance.

We further localize the transit time on each fine strip. The entrance computation supplies $`D\le dw_0/d\hat s\le D_+`$ through the cone, by enclosing $`du_{\mathrm{lid}}-\psi_v\,dv_{\mathrm{lid}}`$ and dividing by the positive projected tangent. On the central tangent extension the cut lies within $`\delta_c=3\cdot10^{-10}`$ of $`s_\Gamma`$ in $`\hat s`$. Write $`d_-,d_+`$ for the minimum and maximum of $`|\hat s-s_\Gamma|`$ on the strip, in unnormalized units. For a point in the physical core,

```math
 D(d_--\delta_c)_+\le |w_0|\le D_+(d_++\delta_c).
```

Indeed the segment from this point to the cut stays in the physical core. The cut is interior by the tilt and residual bounds. Thus with $`R_-=0.5-\|\psi\|_\infty`$ the transit time also satisfies

```math
 T\ge\max\left(T_{\min},\frac{\log(R_-/(D_+(d_++\delta_c)))}{\mu_+}\right),\qquad
 T\le\frac{\log(R/(D(d_--\delta_c)))}{\mu_-}\quad(d_-\gt \delta_c).
```

Use the stronger lower bound for $`-W`$ and for the direct time enclosure. When available use the latter upper bound with $`a_0+(\omega_+-\eta)T`$ to lower the step cap for $`W`$. This bounds the truncated observable on each fine strip. Retain the entire global excess allowance for the original cap.

### Subdivision near the origin

Treat the consecutive fine strips meeting the projected core separately, subdividing each of them into 128 equal parts. The two-stage collar calculation starts at physical distance $`0.000425`$ while the direct core proof extends to $`0.0005`$. In consequence, where a whole substrip lies beyond projected distance $`0.000430`$ the unmodified collar enclosure already suffices. Indeed $`|s-s_\Gamma|\lt 0.003`$ follows first from the global tilt bound. The incoming bound gives $`|p a|\le0.014\cdot0.00008\lt 0.000002`$ there. Inside the overlap either valid procedure can be used, including the secant test on strips wholly within its domain. A maximal cap is retained wherever necessary. The sorted secant search evaluates the same strict comparisons as testing all admissible pairs of the specified spacings. Prefix minima and suffix maxima merely share that work across strips.

A separate mesh of tilted strips around the origin is integrated in `saddle_times`. Each strip has $`\hat s\in[x-r,x+r]`$, with the radius rounded up to contain both mesh endpoints. Use $`|a|\le0.00008`$. The fiber calculation now replaces $`x_*-\hat s_c`$ by $`[x-r,x+r]-\hat s_c`$ and enlarges the preliminary physical brackets by $`r`$. The same first-return enclosure gives an interval for the total time. `constrain_times` uses a hull of these time bounds only when a chain of successful closed strips covers the entire queried substrip, checking both endpoints and every shared boundary. Intersect with the saddle bound. Failed trials have no effect.

For each sign separately, apply `coarse` first to the 128 substeps on each affected fine strip. This yields an upper mean and a price for variation on that strip. In the call with $`k`$ affected strips, the code initially treats each as having length $`1/k`$, so the primitive price is rescaled by $`k`$ divided by the number of fine strips in the full unit interval. The maximum of the resulting prices in a cell suffices because variation adds over disjoint interiors. Next apply `coarse` to all the fine-strip means in that cell and add the first price. At each stage the upper mean is used against a nonnegative density, and the centered primitive vanishes at the strip or cell endpoints. Thus the two charges bound the same integral even on partial arcs.

### Integrating the logarithm in the central strip

The secant estimates are often much stronger for derivatives than the universal saddle estimate. The following primitive argument also avoids paying their full pointwise uncertainty in an integral. `central_log` uses it only on substrips with verified positive secant bounds, away from the possible cut. The first and last substrip of the block are disabled, as are all points too close to the cut. Where it is disabled there is no new primitive.

First enclose the output at each endpoint needed by an enabled substrip. Use the coarse inverse thresholds alone. In coordinates $`w=\sigma u`$ increasing outwards put $`V_j=\sigma X_j`$ for the interval of inverse positions of level $`j/n`$. The last level whose entire interval is below $`w`$ gives a lower bound and the first level whose entire interval is above gives an upper bound, using $`0`$ and $`1`$ as fallback output bounds. These statements hold on each of the tangent lines just described, since at each point one may choose that point as an artificial anchor.

One can tighten this bracket by concavity. Use only threshold intervals strictly within the usable core on the indicated side (in the code, within $`0.000489`$ and outside the cut uncertainty). Write $`w_a\lt w\lt w_d`$ for attained positions of the levels $`a/n,d/n`$ bracketing the endpoint. Put $`r=w-w_a`$ and $`s=w_d-w`$. The chord gives the lower bound

```math
 \frac{a}{n}+\frac{d-a}{n}\frac{r}{r+s}.
```

With another usable level $`m`$ steps to the left of $`a`$ or to the right of $`d`$, the extrapolated secants give the respective upper bounds

```math
 \frac{a}{n}+\frac{r(m/n)}{w_a-w_{a-m}},\qquad
 \frac{d}{n}-\frac{s(m/n)}{w_{d+m}-w_d}.
```

Use these only when the interval denominators are strictly positive. All of these positions are on the same line for the comparison, even though different lines may use different positions within the brackets. A line through a test point extends over this entire region and the nearest endpoint of its substrip. Let the resulting common endpoint enclosures have centers $`y_j`$ and radii $`e_j`$, now indexing the **source** substrip boundaries.

Write $`M`$ for the global number of substrips if the whole unit interval were subdivided this way, and $`F_0`$ for the chord through the two centers on one substrip. Choose $`\alpha\gt 0`$ to be a floating midpoint of the secant bounds for $`|f'|`$. Let $`\beta=\sigma/\alpha`$, $`\rho=|f'|/\alpha`$ and $`Q=\beta(f-F_0)`$. The exact identity on that substrip is

```math
 \log|f'|=\log\alpha+\beta F_0'-1+Q'-(\rho-1-\log\rho).
```

Indeed $`Q'=\rho-\beta F_0'`$. There is no need to have $`\beta F_0'=1`$. The last parenthesis lies between zero and $`\sup |\rho-1|^2/(2\min(1,\inf\rho)^2)`$ by Taylor's theorem. For either sign of the test the absolute value of the primitive is bounded by

```math
 P_j=|\beta|\max(e_j,e_{j+1})+\frac{1}{2M}\sup|\rho-\beta F_0'|.
```

To prove this at an actual point, move to the nearer endpoint **on the straight tangent line through the point**. On this whole segment the same two external secants bound the derivative, and the endpoint estimates above hold. Thus the bound applies even when the actual leaf ends within the substrip. The derivative identity itself is on the actual leaf.

At a substrip boundary the jump is at most $`E_j=e_j|\beta_j-\beta_{j-1}|`$, with $`\beta=0`$ on disabled substrips. Within each fine strip sum the jump bounds, including the left boundary, to get $`E`$. Use $`h(x)\le m_0\int_J h+\int_J|h'|`$ on a fine strip $`J`$ of length $`1/m_0`$. This inequality follows by comparison with the mean, including when $`h`$ is extended by zero. Integration by parts therefore costs an additional mass coefficient $`m_0 E`$ and variation coefficient $`E+\max_{j\subset J}P_j`$ there. The code includes these in the fine-strip mean and local variation charge respectively. There is no jump outside the block, since the outermost substrips were disabled. This estimate and the noncentral log estimate below have separate primitives, so their jump bounds can be added.

### Integrating the main log term before enclosing it

Here is the single-grid estimate used inside `primitives`. Let $`x_i=i/N`$. Use the unthinned derivative intervals in a cell in the common domain, entirely away from the possible core. If a target threshold is strictly inside, enclose $`f(x_i)`$ and $`f(x_{i+1})`$ by integrating the derivative bounds from the threshold. Intersect all such bounds, using the full $`[0,1]`$ when none are available. This gives centers $`y_i`$ and radii $`\epsilon_i`$ valid for every locally constant part of an anchored extension at the adjacent endpoints, as shown above. Let $`F_0`$ be the piecewise linear interpolant through the centers. On selected cells $`a_i=|F_0'|\gt 0`$, and $`F_0'`$ has the branch sign. Set $`\beta_i=1/F_0'`$ there and zero elsewhere. Using $`r`$ locally for a different quantity, write $`r=|f'|/a_i`$. The identity

```math
 \log|f'|=\log a_i+[\beta_i(f-F_0)]'-(r-1-\log r)
```

holds along the actual arc on selected cells. Bound the last parenthesis between zero and the larger endpoint value on the enclosed range of $`r`$, by convexity. The derivative term can be treated in the integral. For $`Q=\beta_i(f-F_0)`$,

```math
 |Q|\le P_i=|\beta_i|\max(\epsilon_i,\epsilon_{i+1})+
 \frac{1}{2N}\sup |r-1| .
```

Indeed pass through the given point on the constant part of its anchored extension and integrate from the nearer endpoint. The same unthinned derivative bounds apply there. Take $`P_i=0`$ on unused cells, where we keep the pointwise log bounds. At a grid boundary the jump is at most $`E_i=|\beta_i-\beta_{i-1}|\epsilon_i`$ by continuity, with no outer boundary terms. The cut is in an unused region. The density vanishes at leaf ends. Integrating by parts and bounding $`h(x_i)`$ by $`N\int_{I_i}h+\int_{I_i}|h'|`$ gives, for either sign, an extra mass coefficient $`NE_i`$ and variation coefficient $`P_i+E_i`$ in cell $`i`$. The extension to a second grid is detailed next.

### Two scales for the logarithm

Apply the preceding identity on two grids. The mass and variation potentials always use $`N=64000`$. For parent cells with computed midpoint within $`0.05`$ of $`s_\Gamma`$ in the projected physical coordinate, the local log calculation instead uses $`M=16N`$ intervals, with $`M`$ replacing $`N`$ in $`x_i`$, the secant slope and $`P_i`$. The midpoint test is only a choice of grid. `cell_logarithms` does the endpoint intersection on each of the two full grids before disabling one grid in each parent. The target levels are still $`j/N`$, hence target index $`16j`$ on the smaller intervals. The comparisons within $`2/n`$ of the anchor suffice on both scales. The code may also disable individual intervals, retaining pointwise log bounds there.

At an internal boundary of a parent cell we still have

```math
 h(x)\le N\int_{\mathrm{parent}}h+\int_{\mathrm{parent}} |h'|.
```

Apply this same estimate at the left parent boundary. Thus the mass correction is $`N`$ times the **sum** of all jump bounds in the half-open parent, including jumps at grid switches. The extra variation charge is that sum plus the **maximum** of the primitive bounds there. At a switch each grid separately has zero coefficient on its disabled side, so the triangle inequality justifies adding the two bounds. There are no terms at the outer ribbon ends. Each local log interval covers an integer number of the fine strips.

Finally enclose the convex remainder more closely on each fine strip, using the derivative range on actual returning points. If $`0\lt l\le r\le h`$, Taylor's theorem and the second derivative $`1/r^2`$ give

```math
 \frac{\operatorname{dist}(1,[l,h])^2}{2\max(1,h)^2}
 \le r-1-\log r \le
 \frac{\max(|1-l|,|h-1|)^2}{2\min(1,l)^2}.
```

Intersect with the earlier convexity bound. In the first call of `refine` a strip with no possible arriving point outside the core has dummy time zero. Skip this refinement there. Bounds used for the continuous primitive and its jumps always come from the unthinned comparison arcs.

### Arithmetic and final bound

`coarse` sums the fine step function in each cell with outward rounding. It uses $`A_i(w)\le\tfrac12\int_{I_i}|w-\bar w_i|`$ because the centered step has zero mean. In `Envelope` each inverse bracket is rounded outwards to multiples of $`1/(N2^{26})`$. Intersect with the direct target range and use the resulting events to split each cell into pieces. If the event list gives no choices on a piece, the code includes the entire direct target range there.

Write $`D=2^{26}`$ for the length units in one cell and $`S=2^{28}`$ for the potential scale. Each $`S v_i`$ is an integer and the rounded-up drift is added on that scale before maximizing. The code checks $`|v_i|\lt 28`$ before rounding, and a drift in $`[0,128)`$ before the scaled ceiling. Their scaled sum therefore fits in a signed 64-bit integer even before checking its magnitude. The bound $`|S U|\lt 2^{33}`$ is checked. A signed sum of values times integer lengths in a cell has absolute value below $`2^{59}`$. Let $`m`$ be its floor mean in scaled units. The prefix array accumulates lengths times $`(S U-m)`$. Each complete cell adds between zero and $`D-1`$, and the incomplete cell has magnitude below $`2^{60}`$. Subtracting the previous prefix at the cell start gives a local integer prefix $`Z`$. The corresponding $`NSD F`$ at the endpoint differs from $`Z`$ by less than $`D`$ because of flooring $`m`$. Use these bounds for both signed extrema on every piece. Signed 64-bit arithmetic suffices.

For the additional mean $`\bar F_i`$, use the trapezoid rule, exact for this piecewise affine primitive. At a piece endpoint $`NS F`$ is within one of $`\lfloor Z/D\rfloor`$ since both subtracted remainders lie in $`[0,1)`$. Multiply the sum of the two such floors by the integer piece length and add over the cell. The magnitude is below $`2^{62}`$ since each floor has magnitude at most $`2^{34}`$ and lengths sum to $`D`$. Divide by $`2D`$, widen by one on each side and scale by $`1/(NS)`$. Floating point conversions and divisions are rounded outwards. In particular a signed area or a signed primitive contribution is allowed to be negative.

### Floating-point enclosures

All finite binary64 constants count as exact reals unless a rational or elementary constant is explicitly enclosed. The assumptions are IEEE 754 binary64, round to nearest, gradual underflow, ordinary elementary arithmetic for NumPy's array operations, and no overflow or reassociation that changes the mathematical dot products. The proof does not need correctly rounded library logarithms or exponentials. Assertions must be enabled.

Put $`u_0=2^{-53}`$. For a rounded basic result $`z`$ the error is bounded by $`u_0 |z|+2^{-1075}`$. The basic padding `up` and `down` uses $`4u_0|z|+2^{-1000}`$, itself rounded and then added or subtracted. It covers a single rounded operation or a product, quotient or sum of nonnegative terms with at most two successive roundings. Indeed the relative error referred to the rounded result in the latter case is at most $`(1-u_0)^{-2}-1\lt 2.01u_0`$ away from underflow. The padding before application is at least $`3.99u_0|z|+0.99\cdot2^{-1000}`$, and the final rounding consumes at most $`1.01u_0|z|`$ plus a negligible fraction of the absolute floor. Power-of-two scalings and the small integer index arithmetic are exact in their ranges. Subtractions that can cancel use already outward bounds on the operands and a fresh outward step. Empty sentinels never supply a bound for an actual orbit.

`ratio` and `root` check the surrounding floats by rational comparisons. The log of 2 uses 24 terms of $`2\operatorname{atanh}(1/3)`$ and bounds the omitted half-series by $`10^{-17}`$ using the geometric tail. For the other logs `frexp` gives $`x=2^em`$ with $`1/2\le m\lt 1`$. Put $`v=(m\sqrt 2-1)/(m\sqrt 2+1)`$. The code uses $`(e-1/2)\log 2+2\operatorname{atanh}v`$ through $`v^{17}`$ with error at most $`2|v|^{19}/(19(1-v^2))`$. For the exponential use $`x=k\log 2+r`$, $`k`$ an integer, and a degree-14 polynomial on $`|r|\le1`$ with error at most $`3|r|^{15}/15!`$, followed by binary scaling. The choice of $`k`$ only affects efficiency. For the two angles, Machin's identity and the alternating arctangent series enclose $`\pi`$. The sine and cosine series have the next-term bound at these small arguments.

#### Taylor arithmetic in `Series`

The tables are balls $`m\pm r`$ with floating centers and nonnegative floating radii. The input radius encloses both original endpoints. The additional stored arrays are $`a=|m|`$ and $`b=\mathrm{fl}(a+r)`$. In exact arithmetic a product of two balls with centers $`x,y`$ and radii $`r,s`$ differs from $`xy`$ by at most $`r|y|+(|x|+r)s`$. Hence the three quantities returned in `product` correspond to the central dot product, the sum of those radii and the absolute majorant

```math
 H=\sum_j (|x_j|+r_j)(|y_j|+s_j).
```

All three use the same pairs. The batched `einsum` has one contracted axis of length at most 18. The error bound permits any summation order. The variation recurrences can sum up to four such products. For example, the second $`xy`$ variation has the two linear terms and the two terms obtained by differentiating each factor once. `update` adds the radii using the absolute coefficients of the Lorenz recurrence and divides by $`k+1`$. The same expression with $`|m|+r`$ and the majorants $`H`$ instead of the radii gives an absolute bound $`A`$ for the whole numerator before division. Its multiple $`2^{-46}`$ is added to the radius numerator, with $`2^{-990}`$ added after division.

Here is an error budget for that multiple. Write $`\gamma_j=ju_0/(1-ju_0)`$. A product and at most 17 additions cost $`\gamma_{18}`$ times the sum of the absolute terms. Include up to two roundings for stored magnitudes, one for adding the two radius sums, two for combining four dot products, and the linear terms, coefficient $`8/3`$, additions and final division. In every case there are fewer than 32 roundings along a path. Thus each of the center error, the possible shortfall of the radius and the error in the majorant is bounded by $`\gamma_{32} A/(k+1)`$ for the scaled quantity, before underflow. The estimate for the center is absolute, including under cancellation. The separate allowance $`128u_0`$ exceeds $`2\gamma_{32}`$ even after the relative loss in the majorant and rounding the final sum and division. The underflow error is much smaller than $`2^{-990}`$ since each product is the first potentially inexact operation on its factors after the nonnegative magnitude additions (which are exact in the subnormal range), there are fewer than 1024 terms and the fixed multipliers are at most 28. Each new radius is included as input to subsequent recurrences. The degree-one state coefficient uses the ordinary interval field directly.

For the Horner evaluation of the positive-degree part the steps $`h`$ are nonnegative and at most one. A center term goes through at most 36 roundings, and a radius term through at most 54. An allowance of $`128u_0`$ times each $`|m_j|+r_j`$ covers $`\gamma_{36}+\gamma_{54}`$ and rounding of the allowance, with the same absolute floor for subnormal errors. The last multiply and addition of the constant coefficient use ordinary interval operations.

The numerical fits, inverse guesses, basis proposals and iterations for the dual inequalities are outside this error budget. They determine which numbers to check. All inequalities needed of the resulting choices are verified independently.

For the rest of the proof let $`W`$ again include the correction to flight time. Let $`L_+,L_-,L_t`$ be the three resulting upper bounds for $`W,-W,-\tau`$. We check $`t_*=-L_t\gt 0`$. Combining with the physical-measure limit below gives the interval

```math
 \left[\eta-\frac{\max(0,L_-)}{t_*},\quad
 \eta+\frac{\max(0,L_+)}{t_*}\right].
```

The last line of `run.py` is rounded outward using exact rational conversions.

## Why this controls the physical flow exponent

Use the classical singular-hyperbolic Lorenz attractor containing the origin, as in the question. See W. Tucker, [A rigorous ODE solver and Smale's 14th problem](https://doi.org/10.1007/s002080010018) (2002), and V. Araújo, M. J. Pacífico, E. R. Pujals and M. Viana, [Singular-hyperbolic attractors are chaotic](https://arxiv.org/abs/math/0511352), Theorem B. In particular, volume almost every point in the topological basin has empirical measures converging to the physical measure $`\mu`$.

The ribbon meets the stable manifold of the origin in its interior. In fact $`w_0`$ changes sign on the central curve $`t=t_0(s)`$ inside the core. The orbit with $`w_0=0`$ tends to the origin and hence belongs to the open basin. Choose an open patch about that point with $`|a|\lt 0.0001`$ in the narrow slab. By transversality the flow-box theorem and Fubini transfer the full-measure conclusion to area on this patch. A finite time shift preserves both the empirical limit and the norm exponent, by invertibility of the finite-time derivative. Foliating by $`t=t_0(s)+\mathrm{constant}`$ and applying Fubini again gives one short arc where almost every point has the required property. Use a smooth probability bump on that arc. Its tangent is strictly inside the cone, and the curvature verification includes it. The preimages of all the cuts form a null set, since there are finitely many strictly monotone branches at each finite generation.

### A basin justification

One can use the almost-sure exponent property in the question directly. Here is also a way to obtain the needed statement from the empirical basin theorem and the singular-hyperbolic splitting. It suffices to consider the above forward orbits which return infinitely often. They approach the attractor and have compact closure.

For the upper bound put $`A_t(x)=\log\|D\Phi_t(x)\|`$. For each positive integer $`m`$, divide a long segment of length $`t`$ into blocks of length $`m`$, starting at an offset $`s`$ between $`0`$ and $`m`$. Subadditivity bounds $`A_t`$ by the sum of the block values plus a constant depending on $`m`$ for the two end pieces. Average in $`s`$. After division by $`t`$ this gives

```math
 \limsup_{t\to\infty} A_t(x)/t \le m^{-1}\int A_m\,d\mu.
```

The integrands $`A_m/m`$ are uniformly bounded on the attractor by the variational equation and its inverse. Oseledets' theorem and bounded convergence give the upper bound $`\lambda_1`$ as $`m`$ tends to infinity.

For the lower bound write $`E^s\oplus E^{cu}`$ for the invariant splitting on the attractor, with dimensions one and two. The first bundle is uniformly contracted and dominated by the second. Extend these continuous subspaces to a neighborhood, for example by extending their orthogonal projectors as symmetric matrices and taking spectral subspaces with eigenvalues above $`1/2`$. The extensions stay complementary in a small neighborhood. Take a fixed large time $`m`$ for which the contraction of the stable bundle and the product $`\|D\Phi_m|_{E^s}\|\,\|(D\Phi_m|_{E^{cu}})^{-1}\|`$ are both strictly below one.

In these coordinates the matrix for the time-$`m`$ map along a late forward orbit has off-diagonal blocks tending to zero. The diagonal blocks satisfy the same strict inequalities, with some slack, by compactness. For a graph $`L`$ from the extended two-plane to the line the new graph is

```math
 (A L+B)(C L+D)^{-1}
```

where $`A,D`$ are the respective diagonal blocks on the line and the plane. On a fixed small ball of graphs its norm is at most $`\theta\|L\|+o(1)`$ for some $`\theta\lt 1`$. This follows by the inverse perturbation estimate and the product inequality above. Thus, starting late enough, a transported plane stays in this cone and its angle to the extended two-plane tends to zero. This also holds between the block times by continuity, uniformly for the intermediate times in $`[0,m]`$.

The log rate of area of this transported plane $`P`$ is $`\mathrm{tr}(\Pi_P DF)`$, with $`\Pi_P`$ its orthogonal projector, by differentiating the Gram determinant. Its time average therefore converges to $`\int\mathrm{tr}(\Pi_{E^{cu}}DF)\,d\mu`$. The integral equals the sum of the two exponents on $`E^{cu}`$ by the area formula and invariance. This sum is $`\lambda_1`$. Indeed the stable line has a negative exponent and the nonstationary ergodic measure has flow exponent zero. For the latter, $`D\Phi_t F=F\circ\Phi_t`$ is bounded and returns to speeds bounded away from zero by recurrence, and the vector exponent exists almost everywhere.

Finally the inverse time-$`m`$ map sends a narrow cone about the extended stable line strictly inside itself, expanding vectors there by a uniform factor greater than one. This follows by the same block argument for the inverse and the contraction of $`A`$, using a sufficiently narrow cone and sufficiently late times. Pull back lines in that cone from arbitrarily late block endpoints to the fixed starting block and take a converging subsequence. The limiting line is contracted for all forward blocks and has bounded images between them. It is independent of the flow direction since the speed at the infinitely many transverse returns is bounded away from zero. The span of these two directions has uniformly bounded forward images of its unit vectors, so the second singular value of the flow derivative is bounded. The area growth just established forces the largest singular value to have lower exponential rate at least $`\lambda_1`$. This proves the claimed basin conclusion for the returning orbits used here.

### Passing from returns to fixed-time flow derivatives

Let $`T_n`$ be elapsed flow time after $`n`$ returns and let $`P_n`$ be the sum of the log projected expansions $`\phi`$ on the propagated arc. The instantaneous covector $`\nabla\hat s`$ is uniformly comparable to Euclidean length on the cone. Its quotient telescopes, so $`\exp(P_n)`$ is comparable to the norm of the iterated return derivative applied to the initial tangent. The signs from folding cancel in norm. The operator norm of that derivative is comparable to the same quantity, uniformly in $`n`$. In fact the image of the cone's oriented half lies in a single oriented half of the target cone, up to a common sign. A fixed small multiple of either unit coordinate vector may be added to or subtracted from the initial tangent while staying inside the cone. Applying the signed target covector gives the required operator bound. Expansion of $`u`$ at each step also gives $`P_j\le P_n+O(1)`$ for $`j\le n`$.

For clarity, return projection does not introduce a hidden exponential factor. On the section the projection along the flow is bounded by compactness and strict transversality. Thus

```math
 \exp(P_n)\le C\|D\Phi_{T_n}\|.
```

For the reverse estimate, the one-return time derivative has norm at most $`C\exp(C\tau)`$ by the variational equation on the compact flow region and implicit differentiation at transverse return. For fixed initial point the derivative of $`T_n`$ along the section is therefore at most $`C n\exp(P_n+C\max_{j\lt n}\tau_j)`$. Differentiating the return as a variable-time flow map shows

```math
 \|D\Phi_{T_n}\|\le C(1+n)\exp(P_n+C\max_{j\lt n}\tau_j).
```

Here the flow direction is carried to the bounded vector field at return, and together with the section it gives a uniformly conditioned splitting. Reflection is an isometry commuting with the flow.

The logarithmic saddle estimate above gives an exponentially decreasing upper bound for the probability that a return takes more than $`t`$, uniformly in the generation. Indeed on each arc the length of the set with $`|w_{\mathrm{lid}}|\lt \epsilon`$ is at most a constant times $`\epsilon`$, and the sum of density suprema is bounded by $`V/2`$. Away from the central strip return time is bounded. Hence $`\max_{j\lt n}\tau_j=o(n)`$ almost surely by summability and $`T_n/n`$ has uniformly bounded second moment. Return times are bounded below by a positive constant. It follows that $`P_n/T_n\to\lambda_1`$ almost surely. Since $`|\phi|\le C(1+\tau)`$, the quotient $`(P_n-\lambda_1T_n)/n=(T_n/n)(P_n/T_n-\lambda_1)`$ is at most $`C'(1+T_n/n)`$ in absolute value. It is therefore bounded in $`L^2`$ uniformly in $`n`$, hence uniformly integrable, and it tends to $`0`$ in probability, because $`T_n/n`$ is bounded in probability. Vitali's theorem gives

```math
 \frac1n\mathbb{E}[P_n-\lambda_1 T_n]\to0 .
```

This argument uses only finite generations of separately tracked densities. It does not require a statement about the conditional density of the limiting SRB measure on an arbitrary projected fiber.

The replacement of $`T_n`$ by the sum of the modified flight times costs $`O(1)/n`$ after normalization. In particular

```math
 \frac1n\mathbb{E}\sum_{j=0}^{n-1}(\phi_j-\eta\widetilde\tau_j)
 =(\lambda_1-\eta)\frac{\mathbb{E} T_n}{n}+o(1).
```

The time test bounds $`\liminf\mathbb{E} T_n/n`$ from below by $`t_*\gt 0`$. For $`\lambda_1\ge\eta`$ use the upper test on the displayed sum, and for $`\lambda_1\le\eta`$ use the upper test on its negative. This gives the two endpoints claimed above without requiring the mean return time itself to converge.
