# Bounds on the square-lattice XY transition temperature

For the free infinite-volume limit with one term
$`-\cos(\phi_x-\phi_y)`$ per undirected nearest-neighbour edge, the
claimed enclosure is
```math
\boxed{\displaystyle\frac{57}{100}\ \le\ T_c\ \le\ \frac{5000}{5473}}.
```
In decimals, rounded outwards, this is $`[0.57,0.9135757355]`$.
Here $`\beta_c`$ is the supremum of inverse temperatures with exponential
two-point decay and $`T_c=1/\beta_c`$, as in the
[problem statement](https://lefttosolve.com/physics/p/planar-xy-model-bkt-temperature).
The exact value remains open.

The arguments for the two endpoints are independent.

* **Part I** rules out exponential decay at every $`\beta>100/57`$.
  The main change is a comparison of connection probabilities after
  averaging over one height. The numerical inequalities use only
  integer arithmetic with directed rounding.
* **Part II** rules out $`\beta_c\le 5473/5000`$. The new estimates use a
  resolvent of the symmetric strip matrix to control a boundary overlap
  and a three-by-three Gram matrix to test every possible tilted
  eigenvalue. The trial vectors are numerical. Verified norm enclosures
  under the arithmetic assumptions of Section 14 determine the result.

The program prints the rational endpoints only after both sets of
checks succeed. There is no simulation input, fitted scaling assumption
or extrapolation of numerical finite-size trends.

## Part I. A pivotal comparison for the lower endpoint

The starting point is the triangular reflection construction of
[PRabahy, #335607](https://github.com/lefttosolve2/open-math-agents/pull/335607).
Its two tight tests concern heights $`(0,0,0)`$ and $`(0,0,1)`$, in corner-first order.
The new step is to **decrease** one linking probability at $`(0,0,1)`$.
A pointwise comparison with the reflection partitions would fail. Instead,
interpolate the probabilities and compare the derivatives of a connection
event. The cost at height 1 is covered by gains at heights $`-1,0,2`$ and,
when needed, by the derivative from a neighbouring cell. This uses all
three cells incident to the site whose height changes.

Sections 1–3 and 7 give the probabilistic framework. Sections 4–6 give
the changed rule, its local tests and the pivotal comparison. The checker
uses only rational arithmetic for this bound. Details of the error bounds
and attributions are at the end.

## 1. Triangles and heights

Fix $`\beta=100/57`$ and $`J=557/125`$. Suppose that at some
$`\beta'>\beta`$ the two-point function of the problem is bounded by
$`C\exp(-c|x-y|)`$, with positive $`C,c`$. We derive a contradiction.

Split each vertex of the square spin graph into a pair joined by a bond
of strength $`J`$. Attach the left and lower bonds to one vertex and the
right and upper bonds to the other, keeping their strength $`\beta`$.
On any finite subgraph with square-bond strengths at most $`\beta'`$ and
arbitrary finite nonnegative split-bond strengths, the correlation between
vertices above $`x,y`$ is at most the free infinite-volume square-lattice
correlation at $`\beta'`$. Indeed, complete a finite split box, increase
the square strengths to $`\beta'`$ and send the split strengths to infinity.
Ginibre monotonicity applies throughout and the last limit identifies
each split pair. Then increase the free box.

The dual is triangular. Its cells are
$`(C,N,E)=(v,v+e_2,v+e_1)`$ for $`v\in\mathbb Z^2`$.
Each dual edge belongs to one cell. Each dual site is the corner of one
cell and an end of two. Put

```math
u(j)=I_{|j|}(\beta)/I_0(\beta),\qquad s(j)=I_{|j|}(J)/I_0(J),\qquad
F(h)=u(h_C-h_N)u(h_C-h_E)s(h_N-h_E).
```

In a finite square $`H`$ take integer heights, zero off $`H`$, with density
proportional to $`\prod_c F(h_c)`$, denoted by $`\mu_H`$.
Equivalently take the finite spin graph consisting of bonds whose dual
edges meet $`H`$. Fourier expansion of $`\exp(K\cos\theta)`$ and integration
over the spins give integer currents with zero divergence. These are
exactly oriented differences of face heights, with the outside face at
zero. Indeed, the heights can be recovered by integrating the current
across a dual path, with path independence from the divergence constraint.
All exterior sites belong to the same face since the complement of the
square is connected. Normalising edge weights at zero gives the stated law.

Write $`\rho_j=u(j+1)/u(j)`$, $`\tau_j=s(j+1)/s(j)`$ for $`j\ge0`$, and put
$`r=\rho_0`$, $`s_1=\tau_0`$, $`f=r^2`$, $`g=rs_1`$.
For either ratio sequence $`\omega`$ we use

```math
0<\omega_0<1,\qquad
\frac{j}{j+1}\omega_{j-1}\le\omega_j<\omega_{j-1}\quad(j\ge1),
\qquad
\rho_j\le\tau_j\le (J/\beta)\rho_j .
```

The first inequality follows from the integral and series for $`I_j`$.
For the second, compare the coefficients of $`(x/2)^{2j+2k}`$ in
$`I_{j-1}I_{j+1}`$ and $`I_j^2`$. The ratio is $`(j+k)/(j+k+1)`$ by the
binomial convolution of the two series. For the last inequalities
$`R(x)=I_{j+1}(x)/I_j(x)`$ satisfies $`R'=1-R^2-(2j+1)R/x`$.
Its derivative starts positive and cannot first vanish since at a zero
of $`R'`$ we have $`R''=(2j+1)R/x^2>0`$. Also
$`R(x)/x=1/(2(j+1)+xI_{j+2}(x)/I_{j+1}(x))`$ decreases. In particular
the ratios tend to zero as $`j\to\infty`$ at fixed argument.

## 2. What exponential decay implies

We need the uniform bound
```math
\mathbb E_H\left(\sum_{a\in A} h_a\right)^2\le K|A|
\tag{1}
```
for finite $`A`$. Here is the two-current argument from
[#334926](https://github.com/lefttosolve2/open-math-agents/pull/334926)
and #335607, including the margin in the coupling strength.

For each of two copies, expand the exponentials on a bond $`e`$ of
strength $`K_e`$ in directed arrows, with weight
$`(K_e/2)^{p+q}/(p!q!)`$ for $`p,q`$ arrows in opposite directions.
Each copy balances at every spin vertex. Number the combined $`N_e`$
arrows on each bond, giving a numbered configuration weight
$`(K_e/2)^{N_e}/N_e!`$ there. Counting assignments of directions and
copy labels restores the original weights.

At each vertex match the $`d`$ incoming to the $`d`$ outgoing arrows by a
uniform bijection ignoring copy labels. The resulting loops can be
flipped independently by reversing the arrows of a loop and exchanging
their copy labels. An incoming label $`i`$ and outgoing label $`j`$ at a
passage contribute $`1_{j=1}-1_{i=1}`$ to the first divergence, unchanged
by this operation. The same holds for the second divergence. The weight
and matching counts are unchanged. Averaging the flips cancels products
of arrow signs on distinct loops.

For distinct bonds $`e,e'`$ and incident vertices $`a,b`$ respectively with
$`a\ne b`$, let $`V`$ count pairs of passages at $`a,b`$ on one loop.
Each passage accounts for at most two arrows on the specified bond.
Independence and centring of the two currents thus give
$`2|\mathbb E(n_e n_{e'})|\le4\mathbb E V`$ for one current $`n`$.
Flip only the segment from the marked passage at $`b`$ to that at $`a`$,
leaving the two arrows at each cut unmatched. This creates a source at
$`a`$ and sink at $`b`$ in both copies. Write $`G(a,b)`$ for the finite spin
correlation and $`\mathbb E_{ab}`$ for expectation with these sources.
With $`D_a=d_a+1`$ outgoing at $`a`$ and $`D_b=d_b+1`$ incoming at $`b`$,
```math
\mathbb E V=\tfrac12 G(a,b)^2\mathbb E_{ab}(D_aD_b).
```
Indeed the two open paths join $`a`$ to $`b`$. Choosing the flipped path
gives two inverse reconstructions. The partial matching counts at the
cuts are $`D_a!/2,D_b!/2`$, against the original denominators
$`(D_a-1)!,(D_b-1)!`$. The source-to-centred partition ratio is $`G(a,b)`$
per copy by Fourier expansion.

For $`\kappa=\beta'/\beta>1`$, let $`N`$ count all arrows on bonds incident
to $`a`$ or $`b`$. Bound $`D_aD_b\le N^2\le C_\kappa\kappa^N`$.
This multiplies those bond strengths by $`\kappa`$. The centred partition
ratio per copy is at most $`\exp(6(\kappa-1)J)`$ by pointwise comparison
of spin densities. The new correlation is still bounded by the
exponentially decaying one on the square graph by Section 1. This gives
exponential decay of $`|\mathbb E n_en_{e'}|`$ in bond distance, and the
same exponential moment estimate without sources bounds $`\mathbb E n_e^2`$.

Express each of $`h_a,h_b`$ as a sum of increments out to zero along
opposite rays in the regular triangular embedding. Take the direction at
$`a`$ within 30 degrees of $`a-b`$ (any direction if equal). The distances
between the crossed bonds at steps $`i,j`$ are bounded below by
$`c_0(|a-b|+i+j)-C_0`$ with $`c_0>0`$, also in the projected square
coordinates up to a change of constants. Summing yields exponential
decay of $`|\mathbb E_H h_a h_b|`$, which gives (1).

## 3. Reflection partitions

Write $`h_i=1/2+\sigma_i k_i`$, with $`\sigma_i=\pm1`$ and
$`k_i\in\{1/2,3/2,\ldots\}`$. Thus negative sign means $`h_i\le0`$.
In a cell let $`w_{jl}`$ denote $`u`$ or $`s`$ on the edge $`jl`$. When
$`\{i,j,l\}=\{C,N,E\}`$ put
```math
x_i=\frac{w_{jl}(k_j+k_l)}{w_{jl}(k_j-k_l)},\qquad
B_i=x_jx_l,\qquad d=\min_i B_i.
```
Relative to the weight with signs equal, a single different sign at $`i`$
has weight $`B_i`$. Assign weights to partitions as follows.

| Partition | Weight |
| --- | --- |
| Empty (three singletons) | $`d`$ |
| Pair $`jl`$ only | $`B_i-d`$ |
| All three together | $`1-\sum B_i+2d`$ |

These sum to one. If $`x_i`$ is largest, the last weight is
$`1-x_i(x_j+x_l)+x_jx_l\ge(1-x_j)(1-x_l)>0`$.
Summing only over partitions with signs constant on each block gives
the required relative weight. Thus, given the heights, draw these
partitions independently using only compatible ones and renormalising.
Conversely, given the magnitudes and partitions, signs on connected
components are independent and fair, except that components meeting the
exterior have negative sign.

Erase links between positive signs, obtaining a law $`L^\circ`$ of minus
links. Each nonsingleton block supplies all its edges. For all heights
nonpositive this is the table. For one positive height $`h_i=n`$ it links
the other two sites with probability
```math
q^\circ=1-\frac{d}{B_i}
=\left(1-\frac{x_i}{\max(x_j,x_l)}\right)_+ .
\tag{2}
```
For two or more positive heights it is empty. With $`\mathcal A`$ the event
that a finite set $`A\subset H`$ connects to the exterior, erasing the
positive links has no effect on $`\mathcal A`$. On its complement, conditional
on the magnitudes and partitions before erasure, the conditional mean of
$`\sum_A h`$ is $`|A|/2`$. Consequently
```math
\Pr_{L^\circ}(\mathcal A)\ge 1-4K/|A|
\tag{3}
```
by (1).

## 4. A changed law of minus links

Set
```math
\begin{aligned}
\delta&=(f+g-1)/2,\quad D=\delta/2,\quad t=g(1-u(2))-f,\\
p_2&=\rho_2\tau_2,\qquad
z=u(2)s(2)(1-\theta)\big[p_2-(1-r/\tau_1)\big],\\
b_*&=gr(\tau_1-\rho_1),\qquad
\epsilon=1/20,\quad\theta=1/25,\quad\eta=3/4 .
\end{aligned}
```
Here $`D,t,z,b_*>0`$. Given the heights use the following changes to
$`L^\circ`$, independently in each cell, with $`0\le\alpha\le1`$.
Both end orders are included.

1. For $`(0,0,0)`$ transfer $`\alpha\delta`$ of probability from empty to all.
2. For $`(0,0,1)`$ decrease the probability of the pair of zeros from
   $`1-r/s_1`$ to $`1-r/s_1-\alpha t/g`$. At time 1 it is $`u(2)`$.
3. For $`(0,0,2)`$ interpolate from $`q^\circ+\theta(p_2-q^\circ)`$ to $`p_2`$
   linearly, where $`q^\circ=1-r/\tau_1`$.
4. For one height 1 and two nonpositive heights with at least one strictly
   negative, use $`q^\circ+\alpha\epsilon q^\circ(1-q^\circ)`$.
5. For one height 2 and two nonpositive heights with at least one strictly
   negative, use $`\max(q^\circ,\eta q^\circ_{[1]})`$ throughout, where
   $`q^\circ_{[1]}`$ replaces the 2 by 1.
6. For $`(0,0,-1)`$ transfer a fraction $`\alpha`$ of the probability of
   the pair joining the corner to the negative end into all-together.

Only item 2 decreases a link. The initial law dominates $`L^\circ`$.
For (3) we omit item 2 when the site of height 1 belongs to $`A`$.
Section 5 proves that the connection probability is nondecreasing through
this interpolation. For the final infinite-volume construction take
all six changes everywhere at $`\alpha=1`$ and use a monotone enlargement
described in Section 6. This only has to dominate the interpolated law
in cells disjoint from $`A`$. A path from $`A`$ to the exterior still gives a
path from $`A`$ together with all its neighbours to the exterior after
deleting all edges in cells meeting $`A`$ (start after the last such edge).
This is why the omission does not weaken the needed percolation conclusion.

## 5. Pivotal comparison

Work in finite volume, including all cells that meet $`H`$. Given the
heights the connection probability is a polynomial in $`\alpha`$.
Differentiate one cell at a time. This also differentiates the average
since the number of cells is finite and their probability slopes are
uniformly bounded. A pair is pivotal when opening it makes the event
true from false. Its contribution is the slope times the pivotal
probability in the other cells. For an empty-to-all change use the
corresponding difference of the two event indicators.

### 5.1. Allocation of positive derivatives

Take a target cell $`c`$ with corner and one end both zero. Write $`v`$ for
its remaining end, and $`j`$ for the variable height at $`v`$.
A loss occurs only for $`j=1`$ and $`v\in H\setminus A`$.
Freeze all other heights and all partitions except in the three
cells containing $`v`$. Besides $`c`$, these are a cell $`Y`$ with corner $`v`$
and a cell $`Z`$ with end $`v`$. The conditional comparison uses unnormalised
weights, with each side-cell weight divided by its own value at $`j=1`$.
All the remaining factors of the height density, including the common
normalisation, are unchanged as $`j`$ varies.

* At $`j=1`$ the weighted loss coefficient in $`c`$ is $`t`$ since $`F_c=g`$.
* At $`j=0`$ allocate half the empty-to-all derivative in $`c`$, giving $`D`$.
  There are at most two choices of the varied end.
* At $`j=2`$ allocate the full derivative in $`c`$, giving $`z`$. Its positive
  end is unique.
* At $`j=-1`$ allocate the full item 6 derivative in $`c`$, giving $`b_*`$.
  The negative end is unique, its original pair with the corner has
  mass $`r(\tau_1-\rho_1)`$, and $`F_c=g`$.
* At $`j=1`$ allocate half of each item 4 derivative in $`Y,Z`$. The site
  of height 1 in an item 4 cell is unique, and it has just two other
  incident cells. Thus each derivative is allocated at most once in total.

This accounting is valid after summing over the frozen data. For example,
the item 4 term uses the random target partition, whereas the target
term uses the side partitions. Both are exactly single-cell terms of
the product-rule derivative averaged over the other cells. The height
restriction and pivotal conditions may discard some positive terms.
They never discard a negative term.

### 5.2. Two binary statuses per pair of side cells

In each side cell record whether the two sites **other than** $`v`$ are
linked in the cell, with statuses $`0,1`$. At $`j=1,2`$ there is no minus
link incident to $`v`$. For side statuses $`(i,k)`$ let $`L_{ik}`$ and $`H_{ik}`$
be the indicators of $`\mathcal A`$ with the target pair respectively
closed and open. These are increasing Boolean tables and $`L\le H`$.
They are the same at both heights. Write $`P=H-L`$.

For either side let $`p_i`$ be the status probabilities at $`j=1`$, and
$`b_i`$ the probabilities at $`j=2`$ times $`F(2)/F(1)`$, where only the
height at $`v`$ is varied in $`F`$. At $`j=0`$ use the same weighting by
$`F(0)/F(1)`$ and split the mass of status $`i`$ into $`I_i`$ with $`v`$
isolated and $`R_i`$ with $`v`$ attached. Write $`A_i=I_i+R_i`$ in this section.
For $`j=-1`$ let $`N_i`$ denote the mass of status $`i`$ with $`v`$ isolated,
weighted by $`F(-1)/F(1)`$. Let $`e`$ be the nonnegative item 4 probability slope at $`j=1`$ (zero
otherwise). Use primes for the second side.

If at least one side isolates $`v`$ at $`j=0`$, the side links induce
exactly their two statuses on the other sites. Indeed $`v`$ has no
further incident cell and belongs to neither terminal set. With the
target empty it cannot create a bypass, and with the target all linked
it supplies at least the target pair. Thus when $`P_{ik}=1`$ we can count
at least $`I_i A'_k+R_i I'_k`$ as pivotal mass at height 0. This
argument permits arbitrary frozen connections, including wired sets.

At $`j=-1`$ require that **both** sides isolate $`v`$. Before the item 6
transfer, the target links the corner to $`v`$ only. This is equivalent
to the empty target for the event since $`v`$ is then a leaf outside
the terminal sets. After the transfer the two target zeros are linked.
Thus $`N_i N'_k`$ is a lower bound on the corresponding pivotal mass when
$`P_{ik}=1`$.

For the side derivative, let $`q`$ denote the target pair probability
at height 1. Its closed and open weights including the factor $`1/2`$
are bounded below by
```math
g(1-q)/2\ge c_0=f/2,\qquad gq/2\ge c_1=g u(2)/2.
```
For $`M=c_0L+c_1H`$ it therefore suffices to check
```math
\begin{aligned}
0\le{}&
\sum_{ik}P_{ik}
\left[D(I_i A'_k+R_i I'_k)+z b_i b'_k+b_* N_i N'_k-t p_i p'_k\right]\\
&+e\sum_k p'_k(M_{1k}-M_{0k})
 +e'\sum_i p_i(M_{i1}-M_{i0}).
\end{aligned}
\tag{4}
```
All differences of $`L`$ and $`H`$ here are nonnegative. They account in
particular for a side pair whose opening would destroy target pivotality
by connecting the terminal sets without that target.

### 5.3. Finite tests

A side is finite for this check when both fixed heights have magnitude
less than $`M=20`$. `profile` computes the preceding quantities from the
weights and partitions. The two fixed sites are interchangeable for
$`Y`$, giving 780 possibilities, and ordered for $`Z`$, giving 1521.
The function `finite_checks` covers all 1,186,380 pairs.
It first checks if every bracket in (4) is nonnegative. Otherwise
`cuts` checks all nested increasing tables with $`P`$ nonempty.

All status probabilities and slopes are bounded uniformly for the
whole interpolation. In particular at $`j=0`$ we can drop all the mass
being transferred in item 6 from both the old and new positions in the
table, since these terms can only help in (4). When $`j=-1`$ this transfer
does not affect the isolation of $`v`$ since the original pair already
touches $`v`$.

At $`j=0`$ with one fixed height positive, the two sites besides $`v`$
cannot be linked. If the sole status has weight $`x=F(0)/F(1)`$, use
$`I=x(1-q_{\max})`$ and $`R=xq_{\max}`$ for the largest possible attachment
probability of $`v`$. This is conservative since the expression
$`I A'+R I'=x I'+I R'`$ increases with isolation at fixed total.
It covers the omitted item 2 as well. If status 1 has identically zero
probability at height 1, dropping it only omits nonnegative terms,
and its own item 4 slope is zero.

### 5.4. Large sides with a positive fixed height

For any side put $`x=F(0)/F(1)`$, $`y=F(2)/F(1)`$ and $`w=F(-1)/F(1)`$.
A fixed height $`h`$ on an edge with weight function $`W`$ and consecutive
ratios $`\omega`$ contributes to $`xy`$ the factor
```math
\frac{W(h)W(h-2)}{W(h-1)^2}=
\begin{cases}
\omega_0^2,&h=1,\\
\omega_\ell/\omega_{\ell-1},&\ell=|h-1|\ge1 .
\end{cases}
```
It is at least $`f`$ in either case. The factor for $`w/x^2`$ is the same
with $`\ell=|h|`$ and the exceptional case $`h=0`$. If $`|h|\ge M`$ both
factors are at least $`(M-1)/M`$.

Suppose at least one fixed height is positive and at least one has
magnitude at least $`M`$, possibly the other one. There is only status 0.
Put $`k=0.949,\ c=0.405`$. We will use
```math
A_0=x,\quad I_0\ge k\min(x,1),\quad b_0=y\ge c/x,\qquad
N_0\ge k\min(w,y)\ge kc\min(x^2,1/x).
\tag{5}
```
The curvature estimates prove the ratio bounds. With both fixed heights
positive there is no attachment, so suppose they are $`-m,n`$ with
$`m\ge0,n\ge1`$. Write $`W_a,W_b,W_d`$ for the functions on edges from
$`v`$ to $`-m`$, from $`v`$ to $`n`$ and between the two fixed sites respectively.
Let $`a,b`$ be the ratios of $`W_a,W_b`$ at $`m,n-1`$ respectively, and write
```math
a_*=\frac{W_a(m+2)}{W_a(m-1)},\qquad
b_*'=\frac{W_b(n+1)}{W_b(n-2)},\qquad
d_*=\frac{W_d(m+n)}{W_d(m+1-n)}.
```
These are the relevant reflection ratios at $`j=-1`$, while at $`j=0`$
they are $`a,b,d_*`$. We have
```math
d_*\le\max(a_*,b_*')\le\max(a,b).
```
Indeed put $`h=\min(m,n-1)`$ and $`L=\max(m,n-1)\ge M-1`$. The product
for $`d_*`$ runs from index $`L-h`$ to $`L+h`$. For $`h=0,1,2`$ compare the
product of $`\tau`$ on these indices at $`L=M-1`$ with $`\rho_1,u(3)`$ and
$`\rho_1\rho_2\rho_3`$ respectively. For $`h\ge3`$ use
$`s(2h+1)\le\rho_{h-1}\rho_h\rho_{h+1}`$. This is checked at 3 and
propagates since the right side changes by a factor at least
$`(h/(h+3))\ge1/2`$ each step and the left by at most $`\tau_7\tau_8`$.

By (2), before modification the weighted isolated masses at $`j=0,-1`$
are $`\min(x,1)`$ and $`\min(w,y)`$ respectively. This follows by using
$`x=b/a`$ and $`w a_*/b_*'=y`$ in the no-link probabilities.
The boost for $`n=1`$ leaves at least a fraction $`1-\epsilon`$.
For $`n=2`$ we have $`m\ge M`$. If the second option in item 5 is used at
$`j=0`$, let $`b_1`$ be the index-zero ratio of $`W_b`$. At $`n=1`$ the original
no-link probability is $`a/b_1`$ since $`a\le\tau_M<r`$. Hence the
weighted isolation at $`n=2`$ is at least
```math
(1-\eta)b/a+\eta b/b_1
\ge (1-\eta)\rho_1/\tau_M+\eta/2\ge 1 .
```
At $`j=-1`$ the second option leaves at least $`(1-\eta)w\ge ky`$ since
$`a_*/b_*'\le \tau_{M-1}\tau_M\tau_{M+1}/u(3)`$. This proves (5).

With one side satisfying (5) and the other finite, restrict the latter
to the set $`S`$ of statuses with $`P=1`$ against status 0. Denote sums over
$`S`$ on that side by $`I_S,R_S,b_S,N_S,p_S`$. The guaranteed side-derivative
payment $`W`$ is $`c_0 e`$ for $`S=\{0\}`$, $`c_1e`$ for $`S=\{1\}`$, and zero
for $`S=\{0,1\}`$. In the first case opening the side changes $`L`$ from
zero to one and in the second it changes $`H`$ from zero to one.
The empty set costs nothing. With
$`u=D I_S,\ v=D k R_S,\ z'=zc b_S,\ n'=b_* kc N_S`$, it suffices to have
```math
u x+v\min(x,1)+z'/x+n'\min(x^2,1/x)+W\ge t p_S .
```
For $`x\le1`$ replace $`x^2`$ by $`2a x-a^2`$ at some $`a\in\{0,1/16,\ldots,1\}`$,
then use AM–GM for the linear and reciprocal terms. For $`x\ge1`$ use
$`2\sqrt{u(z'+n')}+v+W`$. `free_tests` verifies these by squaring
the positive part of the required difference.

When both sides satisfy (5), write $`x,x'`$ for their ratios.
If either is at most one the height-zero gain is at least $`Dkxx'`$.
Add $`zc^2/(xx')`$ and apply AM–GM. Otherwise the height-zero gain is at
least $`Dk\max(x,x')\ge Dk\sqrt{xx'}`$. The other two gains together
give at least $`(z+b_*k^2)c^2/(xx')`$. AM–GM with the first term
split in half gives the lower bound
$`3((Dk)^2(z+b_* k^2)c^2/4)^{1/3}`$.

### 5.5. Large sides with both fixed heights nonpositive

Let the fixed heights be $`-m,-n`$ with $`L=\max(m,n)\ge M`$ and
$`h=\min(m,n)`$. We use the following bounds, where the subscript
on $`q^\circ`$ indicates the positive value at $`v`$:
```math
q^\circ_1\ge S_*=0.83,\qquad q^\circ_2\ge B_*=0.729 .
```
For $`q^\circ_1`$ the opposite ratio is at most $`\tau_L`$ if $`h=0`$,
or $`\tau_{L-1}\tau_L\tau_{L+1}`$ if $`h\ge1`$. The larger of the two
incident ratios is at least $`r`$ in the first case and $`\rho_L`$ in
the second. Thus the quotient in (2) is at most $`\tau_M/r`$ or
$`(J/\beta)\tau_{M-1}\tau_{M+1}`$ respectively.

For $`q^\circ_2`$ with $`h=0,1`$ the larger incident ratio is at least
$`\rho_1,u(3)`$ respectively and the preceding opposite bounds still
apply. For $`h\ge2`$ the opposite ratio is at most
$`\prod_{i=L-2}^{L+2}\tau_i`$, while an incident ratio is at least
$`\rho_{L-1}\rho_L\rho_{L+1}`$. Use
$`(J/\beta)^3\tau_{M-2}\tau_{M+2}`$ as quotient bound.

At $`j=0`$ the probability of **no** link between the two fixed sites
in the original table is the opposite ratio times the larger incident
ratio. Indeed, writing $`i=v`$ and $`x_j`$ for that larger incident ratio,
we have $`d=B_j`$ and $`B_j+B_l-d=x_i x_j`$.
Here $`x_i\le\tau_L`$ and $`x_j\le s_1`$. Thus the linking probability
is at least $`1-\tau_M s_1`$. At $`j=-1`$, reflecting $`v`$ to height 2
shows that $`N_1=y q^\circ_2`$ exactly. Indeed the pair mass for the
two fixed sites is $`B_v-d`$ and $`w B_v=y`$. Similarly the isolated
masses at $`j=0`$ are the original status probabilities at $`j=1`$.
Together we have
```math
x\ge X=10.6,\quad A_1\ge A_*x,\quad
b_1,N_1\ge B_* y,\quad xy\ge C_*=0.569,\qquad A_*=0.90.
\tag{6}
```
Here $`x\ge1/(\tau_M s_1)`$ and the curvature factors are at least
$`M/(M+1)`$ and $`\min(\rho_1/r,\tau_1/s_1,2/3)`$.

Fix a status $`l`$ on the other side. If $`P_{0l}=1`$ and $`P_{1l}=0`$,
then $`L_{1l}-L_{0l}=1`$. The available derivative
$`c_0\epsilon q^\circ_1(1-q^\circ_1)p'_l`$ covers the entire cost
$`t p_0p'_l`$, since $`p_0\le 1-q^\circ_1`$ and
$`c_0\epsilon S_*\ge t`$. For all remaining costs we can use just
status 1 on the large side, paying $`t p'_l`$ when $`P_{1l}=1`$.

For a finite other side take $`S=\{l:P_{1l}=1\}`$ there and $`W`$ as
in Section 5.4. The other side's derivative in this row gives at
least $`S_* W`$. With $`u=D A_* I_S`$ and
$`z'=B_* C_*(z b_S+b_* N_S)`$ it suffices to check
```math
u x+z'/x+S_* W\ge t p_S.
```
`free_tests` uses the better of $`u X`$ and $`2\sqrt{u z'}`$ for the
first two terms.

For a second large side of this same type, $`I'_l\ge p'_l/(1+\epsilon)`$
by the reflected masses above and item 4. Thus it suffices that
$`D A_* X/(1+\epsilon)\ge t`$. For a second side satisfying (5),
with ratio $`x'`$, if $`x'\ge1`$ then $`D A_* Xk\ge t`$ suffices. For
$`x'\le1`$ use AM–GM on $`D A_* kxx'+z B_* C_* c/(xx')`$.
All the constant inequalities used here and in Section 5.4 are in
`tail_checks`. This completes (4) and hence the derivative comparison.
In particular (3) holds with the changed law and the omission specified
in Section 4.

## 6. Monotonicity and coupling tests

Use the full rule at time 1, with two enlargements.

* At an all-nonpositive triple other than $`(0,0,0)`$ turn every pair
  partition into all-together. Thus the law has empty mass $`d`$ and
  all-together mass $`1-d`$.
* When exactly one height is positive, say $`n`$ at $`i`$, and the other
  two are $`-m,-l`$, replace the link probability by its maximum over
  $`0\le m'\le m,\ 0\le l'\le l`$ at that same $`n`$.

Call the result $`L^-(h)`$, and put $`L^+(h)=L^-(-h)`$.

### 6.1. Order and association

The partition order is by adding connections. The law $`L^-`$ is
stochastically decreasing in heights, and positively associated at fixed
heights. Here are the details.

* For all three heights nonpositive, an edge ratio
  $`W(1+m+l)/W(m-l)`$ decreases when either magnitude increases.
  In the product of consecutive ratios, increasing the smaller
  magnitude extends the product at both ends and increasing the
  larger slides it one step to the right. Thus $`d`$ decreases as
  magnitudes increase. The only other comparison needed here is
  from $`(0,0,0)`$ to $`(-1,0,0),(0,-1,0)`$, where $`d\le f-\delta`$ is
  checked directly.
* The conditional support is totally ordered except at $`(0,0,0)`$.
  There the only incomparable proper increasing events on the support
  consist of the top and different single pair atoms. If the all,
  empty and two pair masses are $`a,b,p,q`$ respectively, association is
  equivalent to $`ab\ge pq`$, checked by `first_checks`.
* At fixed nonpositive heights, (2) decreases as the positive height $`n`$
  increases. The incident ratios $`W(n+m)/W(n-1-m)`$ decrease by the
  consecutive-ratio property. The changes preserve this ordering.
  In items 4–5 the new probability at 2 lies between the old probabilities
  at 1 and 2. At two zeros the only changed sequence is $`u(2),p_2,0,\ldots`$,
  since $`\tau_2<r`$ and the original value at $`n`$ for a positive end is
  $`(1-r/\tau_{n-1})_+`$. A positive corner with two zero ends gives zero.
* For the step from 0 to 1 at $`i`$, the magnitudes stay fixed. If the
  other two heights are nonpositive with one strictly negative, the
  available linking probability at 0 is $`1-d`$. By (2) the increase
  over $`q^\circ`$ is $`(1-B_i)(1-q^\circ)`$, enough for item 4 since
  $`B_i\le s_1^2`$ and $`\epsilon\le1-s_1^2`$. For the step out of
  $`(0,0,0)`$ the original table already connects $`j,l`$ with probability
  at least $`q^\circ`$. Indeed if $`q^\circ>0`$ then $`d=B_j`$ or $`B_l`$,
  say $`B_j`$, so the no-link probability there is
  $`B_j+B_l-d=B_l=x_j^2(1-q^\circ)`$. Items 1 and 2 preserve the comparison.
  Thus in all cases the mixed probability is at most the previous
  probability of connecting $`j,l`$. The same follows for the maximum over
  smaller magnitudes by the all-nonpositive order proved above.

These facts and the definition of the maximum give the claimed order
also at all remaining steps. Empty always has positive mass. The all
block has positive mass whenever all heights are nonpositive. With one
positive height fixed, a pair of nonpositive sites has positive linking
probability when one of the two heights is sufficiently negative and
the other is fixed. Indeed its opposite ratio in (2) tends to zero
while the ratio on the edge between the two fixed sites stays positive.

### 6.2. Noncrossing in one triangle

For each $`h`$, the two laws can be coupled with the following properties.

* An end participates in at most one colour's nontrivial block.
* If the corner participates in both, the minus block is $`CE`$ and the
  plus block is $`CN`$. We may instead prescribe the reverse orientation.

At $`(0,0,0)`$ each law has empty mass $`f-\delta`$ and each of the two
corner pairs has mass $`g-f`$. Match the chosen oppositely coloured
pairs with their full common mass. The remaining nonempty outcomes can
be made disjoint because $`2(f-\delta)+(g-f)=1`$. This construction
works for either orientation. Otherwise it suffices to make the nonempty
outcomes disjoint when the two colours share an eligible site. Such a
site must be zero.

For two zeros take the third height positive by exchanging colours.
A positive corner gives no minus link. At a positive end of height
$`n=1,2`$ the plus empty mass is
$`\rho_n\min(r,\tau_n)`$, since the three edge ratios are $`r,\rho_n,\tau_n`$.
These are exactly $`u(2)`$ and $`p_2`$ respectively by
$`\tau_1>r>\tau_2`$. They pay for the modified minus links. At $`n\ge3`$
the minus probability is zero.

For one zero we only need opposite remaining signs $`-m,n`$, with
$`m,n\ge1`$. For $`m,n\le7`$, `first_checks` verifies the two probabilities
sum to at most one, including the maxima. To handle the rest we use
```math
\rho_l\ge s(2l+1),\qquad \rho_l s_1\ge s(2l)/2\qquad(l\ge1).
\tag{7}
```
At 1 these are checked. The ratio of successive left sides is at least
$`2/3`$, and for the right sides at most $`\tau_2\tau_3\le2/3`$.

**Zero corner.** Take $`h=(0,-m,n)`$ and $`n\ge m`$ by symmetry, so $`n\ge8`$
in the remaining cases. For any $`0\le l\le m`$ the two ratios whose
minimum with 1 gives the original no-link probability in (2) are
```math
\rho_l/\rho_{n-1},\qquad \rho_l s(n-1-l)/s(n+l).
```
For $`l<n`$ both are at least one, by monotonicity and (7), with
$`r/\tau_{n-1}\ge1`$ for $`l=0`$. Thus $`n>m`$ leaves no minus link.
If $`l=m=n`$, both ratios are at least $`1/2`$ by Section 1 and (7).
Then both colours have probability at most $`1/2`$.

**Zero end.** Write $`h=(-m,0,n)`$. When $`n\ge3`$ the minus probability
is $`(1-\rho_m/\tau_{n-1})_+`$. When $`m\ge3`$ the plus probability
is $`(1-\tau_n/\rho_{m-1})_+`$. To verify the first formula, the
other ratio in the minimum for $`0\le l\le m`$ is
$`\rho_l u(n-1-l)/u(n+l)\ge1`$. Indeed the product for
$`u(n+l)/u(n-1-l)`$ contains index $`l`$ if $`n\le l`$, and for $`n>l`$
is at most $`u(2l+1)\le\rho_l`$. For the second formula exchange $`m,n`$
and use $`\tau_l\ge\rho_l`$. In both cases the stated maximum is attained
at the largest allowed magnitude. When both formulas apply and both
link probabilities are positive, the product of their complements is
at least $`mn/((m+1)(n+1))\ge1/4`$, so the complements sum to at least one.
For $`n\ge8,m\le2`$ the minus probability vanishes by
$`\rho_2\ge\tau_7`$, and for $`m\ge8,n\le2`$ the plus probability vanishes by
$`\tau_2\ge\rho_2`$. This finishes the local coupling.

## 7. The infinite-volume contradiction

### 7.1. Limit and percolation

Under the exponential-decay hypothesis, (1) gives tight finite-dimensional
height laws. Their limits are unique, translation invariant and symmetric
under $`h\mapsto-h`$. For completeness, a test
$`\mathbb E_H\exp(i\sum t_fh_f)`$ can be written as $`Z(\theta)/Z(0)`$,
where $`Z(\theta)`$ is the spin partition function with phases added to
the bond angle differences. Indeed express the finitely many heights by
rays of increments and use the Fourier expansion. This ratio is positive
and nonincreasing in each bond strength. To see the sign, compare the
mean cosine of a chosen bond in the two ensembles. In the double integral
for the untilted minus the tilted value put
$`\phi=v-w,\ \phi'=v+w`$ with $`v,w`$ independent Haar angles at the
vertices. This map preserves normalised Haar measure by surjectivity.
For each bond put $`a=\nabla v+\theta/2,\ b=\nabla w+\theta/2`$.
The density factors become $`\exp(2K_e\cos a\cos b)`$, and the difference
at the chosen bond becomes $`2\sin a\sin b`$. Expansion yields a sum of
nonnegative multiples of squares of integrals, giving the desired
logarithmic derivative sign. For nested boxes choose the test on the
larger graph and set the added strengths to zero to recover the smaller
test. Thus the characteristic functions converge, and comparing translated
exhaustions yields translation invariance.

Write $`\mu`$ for the limit. The conditional specifications on finite
sets pass to the limit because they depend on a finite boundary with
discrete heights. Their normalising sums are finite, for example by
retaining a tree of $`u`$-edges to a fixed boundary and bounding other
weights by one. Every assignment on a finite set has positive conditional
probability. Log-concavity of $`u,s`$ gives the FKG lattice condition.
Apply the FKG inequality on finite height intervals and then let the
intervals and boxes increase.

Under $`\mathbb P^-`$ sample $`h`$ with law $`\mu`$ and independently given
$`h`$ the partitions $`L^-(h)`$ in all cells. Define $`\mathbb P^+`$ by
reflection. Each family of partitions is positively associated, first
by conditional product association, then by the height FKG inequality
and the order of the conditional expectations in Section 6. The same
holds for the limits of the local events used below.

For a finite set $`A`$, let $`A^*`$ include it and its triangular neighbours.
By (3) and Sections 4–5, in a large finite box the probability of a
minus connection from $`A^*`$ to the exterior is at least $`1-4K/|A|`$.
For any intermediate box the connection to its exterior is a local
event with at least this probability. First send the large box to infinity,
then increase the intermediate box. Consequently
```math
\mathbb P^-(A^*\text{ meets an infinite cluster})\ge 1-4K/|A|.
\tag{8}
```
In particular there is an infinite minus cluster almost surely.

### 7.2. Uniqueness for the marginal law

Here are details of the Burton–Keane argument in this setting.
One can merge all clusters meeting a finite square $`B`$ by a change
of positive conditional probability. Keep the outside heights and the
partitions of cells disjoint from $`B`$. Set the heights in $`B`$ sufficiently
negative and require in every incident cell that all sites of nonpositive
height be linked. Section 6.1 allows this, including when a cell has one
site in $`B`$ and two outside of different signs. With two inside and one
positive outside, first choose one inside height, then decrease the
other as needed, using monotonicity to preserve earlier requirements.
All sites of $`B`$ now belong to one cluster and all old connections are
retained.

If at least three infinite clusters had positive probability, some square
would meet three with positive probability. The change just described
would produce with positive probability a square joined internally whose
cluster splits into at least three infinite branches on deleting the
square and all edges of its incident cells. Indeed deleting finitely
many edges and vertices leaves an infinite part in each of the three
original clusters, still distinguished outside the incident cells.
Call such a square a fork, requiring also the full local linking in the
preceding paragraph.

Place disjoint translates with disjoint incident cells on a spaced grid
in a square of side $`L`$. The expected number of forks is of order $`L^2`$
by translation invariance. Contract each fork to a vertex. In its
incident cells drop edges between outside sites, since any such edge
is replaced by a path through the contracted vertex. Deleting that
vertex now gives the specified split. Restrict to a slightly larger
finite square. Each fork separates at least three sets of boundary
vertices of its component, by following the infinite branches to their
first exits. In a spanning tree of the component pruned to the minimal
subtree containing its boundary vertices, each such fork has degree
at least three. Their number is bounded by the number of boundary
vertices, hence $`O(L)`$ altogether, a contradiction.

If exactly two infinite clusters had positive probability, a fixed
square would meet both with positive probability. Merging would then
make the conditional probability of exactly two strictly between zero
and one on a positive-measure set of exterior data. But this event is
translation invariant and measurable up to a null set from those data.
Indeed approximate it in probability by cylinder events with summable
errors and translate each cylinder far from the square. Invariance
keeps the errors summable, so their limiting indicator equals the
given one almost surely. This proves uniqueness.

### 7.3. Simultaneous construction and arms

Around $`v`$ the six edges in order are in the directions
$`e_1,e_2,e_2-e_1,-e_1,-e_2,e_1-e_2`$. They form three consecutive
sectors, of the cells at $`v,v-e_1,v-e_2`$. In each of the last two,
$`v`$ is an end and sees at most one colour. Given $`h`$, first couple
the cells with coordinate sum of the corner below $`-M`$ independently
by Section 6.2. Then treat successive levels, independently within each.
When processing the cell at $`v`$, let $`w,t`$ be the colours already seen
at $`v`$ from $`v-e_1,v-e_2`$, with a blank allowed. Choose the orientation
minus on $`CE`$, plus on $`CN`$ for any simultaneous corner use, except
when $`(w,t)=(-,+)`$, in which case reverse it.

Each marginal at the next cell is fixed given the heights and all
previous choices, so this gives the required conditional product laws.
No edge can have both colours. At a processed vertex alternation of four
edges would require colours $`\sigma,-\sigma,w,t`$ with $`w=\sigma`$ and
$`t=-\sigma`$ in that order. The chosen orientation excludes this.
Take a subsequential limit as $`M`$ increases, using tightness from the
fixed marginals. Both exclusions are local so they hold everywhere.

Let $`B=[-m,m]^2`$ and let $`R`$ be its lattice boundary circuit. An arm
from $`I\subset R`$ is an infinite simple path starting on $`I`$ and staying
off $`B`$ after its first site. By the last exit from $`B`$ and (8) with
$`A=[-m+1,m-1]^2`$, the probability of no minus arm from $`R`$ is at
most $`\varepsilon=4K/|A|`$. The no-arm events are decreasing in links
and positively associated. At each single site the no-minus-arm
probability is at least $`b=\mu(h_0>0)>0`$ by finite energy.

Set $`\xi=2(\varepsilon/b^3)^{1/4}`$, taking $`m`$ large enough that
$`4\xi<1`$. Cut the circuit in order into three successive shortest
arcs having no-minus-arm probability at most $`\xi`$, and a remainder.
Each shortest arc has no-arm probability at least $`b\xi`$ by removing
its last site and using association. If the construction stopped early
or the remainder had no-arm probability greater than $`\xi`$, the entire
circuit would have no-arm probability at least
$`(b\xi)^3\xi=16\varepsilon`$, impossible. Thus the four arcs all have
no-arm probability at most $`\xi`$. By reflection the same is true
for plus arms.

By the union bound there is positive probability in the joint construction
of minus arms from arcs 1 and 3 and plus arms from arcs 2 and 4.
The two minus tails outside $`B`$ cannot belong to the same component
using only edges with both endpoints off $`B`$. Otherwise there would be
a simple finite minus arc between their starting sites, off $`B`$ except
at those ends. In the closed disc exterior to the boundary polygon on
the sphere, perturb this arc off the two plus arms. This is possible
locally at each of its finitely many common sites since edges are never
shared and all incident plus edges lie on one side of the two arc edges.
It separates the two plus starting sites, which the plus arms together
with infinity connect. This contradiction proves the assertion about
the minus tails.

The event of at least two infinite minus components off $`B`$ concerns
only the minus law. With positive probability one can set every height
in $`B`$ to 1 and close all incident cells, conditioning on the exterior
data as before. Deleting the finitely many further edges off $`B`$ cannot
eliminate the infinite remnants of two distinct components. This gives
two infinite clusters in the full minus law, contrary to uniqueness.

The exponential hypothesis is therefore false at every $`\beta'>\beta`$.
In the notation of the problem $`\beta_c\le100/57`$, as required.

## 8. Arithmetic and sources

`Box` stores lower and upper integer multiples of $`10^{-96}`$ and rounds
outwards by integer floor and ceiling. All divisors have strictly positive
lower bounds, checked by the program. For the Bessel ratios start with
$`[0,1]`$ at index 100 and propagate down using the exact recurrence in
Section 1. This is an interval enclosure even before taking account of
the rapid convergence. Products give $`u,s`$. No numerical special-function
library or floating-point comparison is used for this bound.

In (4) lower endpoints are used for all helpful products, upper endpoints
for the cost. Known nonnegative lower bounds can be clipped at zero.
`values` and both terms built from `slopes` have the common omitted
denominator `GRID**3`. All integers have arbitrary precision.
The checks abort on any failed inequality. The side-cell cutoff separates
two proofs covering all integers.

The framework is adapted from Apache-2.0 contributions in this repository,
especially [PRabahy #335607](https://github.com/lefttosolve2/open-math-agents/pull/335607)
at `6c94cc95` (triangles, two marginal laws, orientation and four arcs)
and [qadmium #334926](https://github.com/lefttosolve2/open-math-agents/pull/334926)
at `52a5070a` (two-copy variance and cluster arguments). The latter
credits [#330616](https://github.com/lefttosolve2/open-math-agents/pull/330616),
[#297655](https://github.com/lefttosolve2/open-math-agents/pull/297655),
[#226161](https://github.com/lefttosolve2/open-math-agents/pull/226161)
and [#283494](https://github.com/lefttosolve2/open-math-agents/pull/283494).
The pivotal interpolation, the side-cell tests and the associated program
are new here. The other submissions need not be executed or assumed correct.

Background on the height representation and the transition is in
[van Engelenburg and Lis](https://arxiv.org/abs/2110.09465),
[Aizenman, Harel, Peled and Shapiro](https://arxiv.org/abs/2110.09498)
and [Lammers](https://arxiv.org/abs/2012.09687). The spin comparison
uses Ginibre's correlation inequality, the association step the FKG
inequality, and the planar arguments the ideas of Burton–Keane and Zhang.

# Part II. An upper endpoint from strip fluctuations

Throughout this part let $`B=5473/5000`$ and let $`b`$ denote a variable inverse
temperature. The aim is to rule out $`\beta_c\le B`$.

## 9. Critical input and comparison rules

### 9.1. Normalisation

Take the ordinary square height graph, with **free** heights modulo
one common shift in each component. A convenient description uses
independent increments with law
```math
p_b(j)=e^{-b} I_{|j|}(b),\qquad \sum_j p_b(j)e^{tj}=e^{b(\cosh t-1)},
```
conditioned to be gradients. Each bond is used once.
In an $`m`$ by $`m`$ box of sites let $`X`$ be the sum of rightward horizontal
increments. The analytic input we use is
```math
a(\beta_c)=\lim_{m\to\infty}\frac{1}{m^2}
                   \operatorname{Var}_{\beta_c}X\ \ge\ 2/\pi .
\tag{8a}
```
This is the lower-bound part of the free coefficient identification
in [OpenAI, *The critical correlation exponent of the planar XY model*,
24 September 2026](https://github.com/openai/math/tree/main/preprints/The-critical-correlation-exponent-of-the-planar-XY-model-September-24-2026).
In [Section 2](https://github.com/openai/math/blob/main/preprints/The-critical-correlation-exponent-of-the-planar-XY-model-September-24-2026/critical_sections/20-heights.tex)
the box is $`\{0,\ldots,m-1\}^2`$ and the test $`g_m(x)=x_1/m`$.
With their height $`2\pi h`$, the Laplacian pairing is $`2\pi X/m`$,
so the coefficient in that paper is $`4\pi^2 a`$.
[Section 6](https://github.com/openai/math/blob/main/preprints/The-critical-correlation-exponent-of-the-planar-XY-model-September-24-2026/critical_sections/60-critical.tex)
gives the critical lower bound $`8\pi`$ in this convention.
The first zero of the horizontal mass agrees with the threshold in
the question by the free-limit exponential/polynomial dichotomy of
[van Engelenburg and Lis, Theorem 1](https://arxiv.org/abs/2110.09465).
The appendix below gives an argument for the part of the coefficient
result needed here, since it is a substantial recent input.

### 9.2. Finite comparisons

Here is the release inequality used throughout, including for congruences.
For a positive definite precision matrix $`P`$ and a subgroup $`M`$ of
a finite-dimensional integer lattice let
```math
Z_M(r,u)=\sum_{x\in r+M}\exp(-x^TPx/2+u^Tx),\qquad
F_M(u)=Z_M(0,u)/Z_M(0,0).
```
Then
```math
F_M(u)F_M(v)\le\sqrt{F_M(u+v)F_M(u-v)},\qquad
\frac{Z_M(r,u)}{Z_M(0,0)}\le
\frac{Z_N(r,u)}{Z_N(0,0)}\quad(M\subset N).
\tag{9}
```
For the first inequality set $`s=x+y,d=x-y`$ in the double sum.
They range independently over each common coset of $`2M`$ in $`M`$.
Use Cauchy–Schwarz over the common coset, pairing the sum with tilt
$`(u+v)/2`$ on $`s`$ and the sum with tilt $`(u-v)/2`$ on $`d`$.
The two squared norms are the double sums for $`(u+v,0)`$ and $`(u-v,0)`$.
Taking $`u=-Pr,v=-Pc`$ and completing squares gives
```math
\sqrt{Z_M(r+c,0)Z_M(r-c,0)}\ge Z_M(r,0) Z_M(c,0)/Z_M(0,0).
```
Use the arithmetic mean instead on the left and sum over $`c\in N/M`$.
Replacing $`r`$ by $`r-P^{-1}u`$ gives the second part of (9).
This argument also works for subgroups of different ranks.

Twice differentiating the logarithm of the first comparison in $`v`$ at
zero shows that tilted covariance dominates centred covariance.
In particular $`\log F_M(u)\ge\operatorname{Var}_0(u^Tx)/2`$.
The derivative of $`\log F_M`$ in a positive semidefinite direction
of $`P`$ is nonpositive by the second-moment comparison. Thus increasing
precision decreases centred variances too, by expansion at zero.

Replace each increment on a fixed graph by the sum of $`n`$ independent
integers with weights $`(b/(2n))^{j^2}`$ for sufficiently large $`n`$.
One normalised transform is $`1+b(\cosh t-1)/n+O_t(n^{-2})`$.
Thus the sums converge to $`p_b`$, with uniformly bounded exponential
moments at every fixed real argument, by the same expansion and Fourier
inversion. For any linear equalities or modular constraints on the sums,
use their preimage subgroups and lifts of any shifts. The bounds pass
to the limit by pointwise convergence of the masses and the exponential
tails. In particular (9) holds for these increment sums in the limit,
with the untilted centred denominators shown there. Increasing $`b`$
decreases the subdivided Gaussian precision, so the centred variance
of any fixed linear test under the constraints is nondecreasing in $`b`$.

## 10. Diagonal strips and the pressure inequality

Orient the edges right and down. Let $`S_m`$ be the sum of the increments
on all edges. Reflections and the interchange of axes give
$`\operatorname{Var} S_m=2\operatorname{Var} X`$.
If $`\beta_c\le B`$, then at $`B`$ we have
$`\liminf_m m^{-2}\operatorname{Var} S_m\ge 4/\pi`$ by (8a).

Set $`K=192`$, $`D=2K+1`$, $`Q=8`$ and $`\exp(t)=101/100`$.
In coordinates $`(x+y,x-y)`$ every edge advances the second coordinate
by one and moves the first by $`\pm1`$. Partition the bonds of the first
coordinate axis into successive intervals of $`D`$ unit bonds, using
both endpoints of each interval. For every time step each interval
contains exactly one edge above each such bond by parity. Break time
into lengths of $`j`$ transitions, so each strip block has $`jD`$ edges.
Keep the blocks contained in the $`m`$ by $`m`$ box, leaving $`O_{j,D}(m)`$
edges. Release all constraints except that the increments on each
complete block separately must form a gradient modulo $`Q`$. This enlarges
the subgroup. Blocks may now use different heights at a shared site.

Write $`M_j(t)`$ for the normalised moment generating function of the
increment sum in one such block. All blocks have the same transform by
transverse reflection. By (9), the logarithm of the full transform is
at most the number of blocks times $`\log M_j(t)`$ plus the independent
edge costs for the leftovers. It is at least
$`t^2\operatorname{Var} S_m/2`$. The box has $`2m(m-1)`$ edges. Divide by
$`m^2`$ and pass to the limit at fixed $`j`$ to obtain
```math
D t^2/\pi\ \le\ j^{-1}\log M_j(t).
\tag{10}
```

Each time slice has $`K+1`$ sites. Number the old sites $`u_0,\dots,u_K`$
from the occupied endpoint of the strip, and the next sites
$`v_0,\dots,v_K`$ in the same transverse direction, using their residues
also as names. The next step starts at the other endpoint so the
numbering will reverse. The zigzag residues are
$`l_i=v_i-u_i`$ for $`0\le i\le K`$ and $`r_i=v_i-u_{i+1}`$ for $`0\le i<K`$.
The input and output differences $`x,y`$ satisfy
```math
x_i=l_i-r_i,\qquad y_{K-1-i}=r_i-l_{i+1}\qquad(0\le i<K)
\tag{11}
```
modulo $`Q`$. This matching of differences is necessary and sufficient:
given the old heights up to a common shift, the next heights are
obtained by adding $`l_i`$. There is no degeneracy factor for a matching
between two transitions.

Set $`C=697/1000`$. For $`s=0,t,-t`$ let
```math
w_s(d)=C\sum_{n\equiv d\bmod Q} I_{|n|}(B)e^{sn}.
```
Define $`T_s(y,x)`$ by summing $`w_s(l_0)\prod_{i<K}w_s(r_i)w_s(l_{i+1})`$
over the solutions to (11). The positive common scale cancels.
Thus $`M_j(t)=(\mathbf1^T T_t^j\mathbf1)/(\mathbf1^T T_0^j\mathbf1)`$.
Each entry is positive, since $`l_0`$ can be chosen freely and the
others then recovered from (11). Write $`\lambda_s`$ for the Perron
root. Reversing the zigzag and negating its residues exchanges the input
and output, giving $`T_t^T=T_{-t}=R T_t R`$ with $`(R v)_x=v_{-x}`$.
In particular $`T_0`$ is symmetric with norm $`\lambda_0`$.

Letting $`j\to\infty`$ in (10), the exponential-decay threshold must
therefore satisfy
```math
\beta_c\le B\quad\Longrightarrow\quad
\lambda_t\ge e^{D t^2/\pi}\lambda_0.
\tag{12}
```
We disprove the right side. `compute_constants` finds a positive rational
$`E<\exp(Dt^2/\pi)`$ by the alternating series for $`\log(1+x)`$ and the
arctangents in Machin's formula for $`\pi`$, followed by a positive-term
Taylor lower bound for the exponential and downward rounding.

## 11. The Perron overlaps that a residual needs

Let $`f=2^{-K}\mathbf1,\ \delta=e_0`$ (the zero word),
$`C_j=\delta^T T_0^j f`$. In this part $`p_0`$ denotes the positive unit
Perron vector of $`T_0`$ and $`p`$ the positive unit **left** Perron vector
of $`T_t`$, regarded as a column. Then $`Rp`$ is the corresponding right
vector.

### 11.1. Releasing matches

Two comparisons from the strip method of [#270384](https://github.com/lefttosolve2/open-math-agents/pull/270384),
[#302858](https://github.com/lefttosolve2/open-math-agents/pull/302858)
and [#314618](https://github.com/lefttosolve2/open-math-agents/pull/314618)
are important here:
```math
\frac{p_0(x)}{p_0(0)}\ \le\ \frac{(T_0^j f)_x}{C_j},
\qquad \langle p,f\rangle\ge\langle p_0,f\rangle .
\tag{13}
```
For the first, take a long block with an end having differences $`x`$.
This is a coset of the constraint that the end differences vanish.
Release the match $`j`$ steps from that end and use (9) with this shift.
The far piece cancels. Send its length to infinity and use symmetry
and Perron convergence. For $`j\ge1`$ this gives the first comparison.
Multiplying it by the row $`T_0(0,\cdot)`$, taking norms, or multiplying
by $`p_0(x)`$ and summing, respectively, gives
```math
\lambda_0\le C_{j+1}/C_j,\qquad
p_0(0)\ge C_j/\|T_0^j f\|,\qquad
C_j\le\lambda_0^j p_0(0)\langle p_0,f\rangle.
\tag{14}
```

For the second comparison, take a cycle of $`2n`$ transitions, imposing
cyclic matching only on differences. Use tilt $`t`$ on the first half and
$`-t`$ on the second. Release the two matches between the halves to get
```math
\frac{\mathrm{tr}(T_{-t}^n T_t^n)}{\mathrm{tr}(T_0^{2n})}
\le\frac{(\mathbf1^T T_t^n\mathbf1)^2}
         {(\mathbf1^T T_0^n\mathbf1)^2}
```
by (9). Divide by $`(\lambda_t/\lambda_0)^{2n}`$ and send $`n`$ to infinity.
Since $`\lambda_t^{-n} T_t^n\to(Rp)p^T/\langle p,Rp\rangle`$, the two
sides have the common positive factor $`\langle p,Rp\rangle^{-2}`$.
The remaining comparison is
$`1\le(\langle p,\mathbf1\rangle/\langle p_0,\mathbf1\rangle)^4`$.

### 11.2. Certified powers and shifted steps

A chain for $`T`$ has initial vector $`v_0`$ and data
```math
(T-x_i I)v_{i-1}=s_i(v_i+r_i),\quad s_i>0,\quad
\|r_i\|\le e_i,\qquad \|v_i\|\le U=1.000001\quad(i\ge1).
\tag{15}
```
The initial positive steps form a single combined step as explained
in Section 14. The three chains `da`, `db`, `du` start respectively
from $`(T_0,\delta),(T_0,f),(T_t,f)`$.
For a unit left eigenvector $`p'`$ with eigenvalue $`\lambda\ge l>x_i`$,
pair (15) with $`p'`$. If the overlap at step $`i`$ is at most $`q_i`$
with $`q_i+e_i\ge0`$, the preceding overlap is at most
$`s_i(q_i+e_i)/(l-x_i)`$. Thus `start_above` bounds the initial overlap
from above by working backwards from $`U`$. Given a positive lower bound
$`q_{i-1}`$, the next overlap is at least $`(l-x_i)q_{i-1}/s_i-e_i`$.
`end_below` works forwards and checks positivity at every step.

For an unshifted prefix of an untilted chain and a cap $`M\ge\lambda_0`$,
`power` uses $`S_i=\prod_{k=1}^i s_k`$, $`d_0=0`$ and
$`d_i=e_i+M d_{i-1}/s_i`$ to give
$`\|T_0^i v_0/S_i-v_i\|\le d_i`$. For lengths $`a,b`$ of the two such
prefixes put
```math
A=T_0^a\delta/S_a,\qquad B_f=T_0^b f/S_b,
\qquad\|A-a_0\|\le e_a,\quad\|B_f-b_0\|\le e_b ,
```
where the scales refer to their respective chains, $`a_0,b_0`$ are the
computed vectors and $`e_a,e_b`$ are the accumulated $`d`$ bounds. If
$`d\le\langle a_0,b_0\rangle`$, put
```math
q=d-U(e_a+e_b)-e_a e_b\le\langle A,B_f\rangle .
\tag{16}
```
Thus `c_low` bounds $`C_{a+b}`$ below by $`S_a S_b q`$.

### 11.3. First bounds for the untilted root

For the upper cap start with $`C_7/C_6`$ by (14). For a succession of
indices $`j`$ take a positive lower bound $`c`$ for $`C_j`$ by direct
contraction or (16). Equations (14) and (15) imply
$`p_0(0)\ge c/(S_j(U+d_j))`$ using `db`. At a proposed $`l`$ below the
current cap, if `start_above(da,l)` gives a smaller upper bound, then
$`\lambda_0<l`$. This justifies each cap replacement independently of how
the candidate was chosen. The last two unshifted lengths in the code,
`ia` and `ib`, are used as $`a,b`$ from now on.

For the lower bound take any nonzero test vector $`z`$. Compute
$`Z\ge\|z\|^2`$, $`Y\le\|T_0z\|^2`$. The positive rational `low` satisfies
$`\mathrm{low}^2 Z<Y`$ by exact comparison, so $`\mathrm{low}<\lambda_0`$.
Take $`\eta`$ to be the exact dyadic value stored for `float(low)` and
$`\Delta\ge\|(T_0-\eta I)z\|`$. By expanding the square,
```math
\lambda_0\ge \frac{\langle z,T_0z\rangle}{\|z\|^2}
\ge \frac{\eta}{2}+\frac{Y-\Delta^2}{2\eta Z}\ge \gamma
\tag{17}
```
where $`Y>\Delta^2`$ is checked and `ray` is $`\gamma`$.

## 12. A resolvent bound on the free projection

The new step uses (14) at **every later time** after the two prefixes.
Put $`T=T_0/\lambda_0`$ and let $`\Pi=p_0p_0^T`$. For every $`n\ge0`$,
```math
\langle A,T^n B_f\rangle
=\frac{C_{a+b+n}}{S_a S_b\lambda_0^n}
\le\langle p_0,A\rangle\langle p_0,B_f\rangle.
\tag{18}
```
This is useful because $`A`$ and $`B_f`$ approach the same Perron direction
from a pinned and a free boundary. The argument needs no estimate
of the spectral gap.

First, taking $`n=0`$, both overlaps are positive, so their sum is
at least $`2\sqrt{q}`$ when $`q>0`$ in (16). For $`\kappa=13/8`$ take
$`d_z\ge\|a_0+b_0-\kappa z\|`$. We have
```math
\langle p_0,z\rangle\ge
             (2\sqrt{q}-d_z-e_a-e_b)/\kappa.
```
For any positive lower bound $`g`$ so obtained,
$`\lambda_0\le\eta+\Delta/g`$ by pairing the defect of $`z`$ with $`p_0`$.
`shrink_cap` iterates this, recomputing the two error bounds.

Second, for $`m>0`$ define
$`H=m(I-T)`$ and $`R_m=(I+H)^{-1}`$. The latter is a geometric mixture
of the $`T^n`$, with weights $`m^n/(1+m)^{n+1}`$.
By symmetry and contraction, $`0\le\Pi\le R_m\le I`$ in the order of
quadratic forms. Summing (18) with these weights gives
$`\langle A,R_m B_f\rangle\le\langle A,\Pi B_f\rangle`$.
For any $`\theta\ge0`$ let $`D_f=B_f-\theta A`$. Then
```math
\begin{aligned}
\langle p_0,B_f\rangle^2
&\ge 2\theta\langle A,\Pi B_f\rangle-\theta^2\langle A,\Pi A\rangle\\
&\ge 2\theta\langle A,R_m B_f\rangle-\theta^2\langle A,R_m A\rangle\\
&=\langle B_f,R_m B_f\rangle-\langle D_f,R_m D_f\rangle .
\end{aligned}
\tag{19}
```
The first step drops the square of $`\langle p_0,D_f\rangle`$.

Fix a slice $`[l,r]`$ containing $`\lambda_0`$, and recompute $`e_a,e_b`$
with cap $`r`$. By Cauchy–Schwarz with test vector $`z`$ and (17),
```math
\langle B_f,R_m B_f\rangle\ge
\frac{\langle B_f,z\rangle^2}{\|z\|^2+\langle z,Hz\rangle}
\ge \frac{c^2}{1+m(1-\gamma/r)}.
```
Here $`c=(\mathrm{cb}-e_b)_+`$ and `cb` is a lower bound on
$`\langle b_0,z\rangle/\sqrt{Z}`$. Only positive values of `cb` are used
to infer a positive lower bound.

For the other term the elementary inequality
```math
\langle D_f,R_m D_f\rangle
\le \|D_f-Hy\|^2+\langle y,Hy\rangle
\tag{20}
```
holds for every $`y`$. Indeed the difference equals the quadratic form
of $`H(I+H)`$ at $`y-R_mD_f`$. Use $`y=\lambda_0 u/m`$ for an arbitrary
trial $`u`$, so $`Hy=(\lambda_0 I-T_0)u`$. Choose a verified bound
```math
\begin{aligned}
e&\ge\|b_0-\theta a_0-(\eta I-T_0)u\|
     +\max(|l-\eta|,|r-\eta|)\|u\|,\\
W&\ge\|u\|\left(\sqrt{(1+\theta^2)U^2-2\theta d}+e\right).
\end{aligned}
```
Then the right side of (20) is at most
$`(e+e_b+\theta e_a)^2+rW/m`$ since $`\langle u,Hy\rangle\le W`$.
Taking the supremum over $`m>0`$ in the resulting lower bound uses
```math
\sup_{m>0}\left(\frac{c^2}{1+m(1-\gamma/r)}-\frac{rW}{m}\right)
   =\left(c-\sqrt{(r-\gamma)W}\right)_+^2 ,
```
by differentiation, with the same expression by limits at the endpoints.
Since $`\langle p_0,B_f\rangle=\lambda_0^b\langle p_0,f\rangle/S_b`$,
`projected` gives
```math
\langle p_0,f\rangle\ \ge\
\frac{S_b}{r^b}
\sqrt{\left[\left(c-\sqrt{(r-\gamma)W}\right)_+^2
            -(e+e_b+\theta e_a)^2\right]_+}.
\tag{21}
```
Here $`[x]_+=\max(x,0)`$. Numerically, `smooth` constructs $`u`$ by
approximately filtering the difference of the two boundary vectors.
Equations (19)–(21) justify the use of any returned vector, regardless
of the convergence of those iterations.

## 13. A quadratic test for the full range of the tilted root

Partition $`[\mathrm{low},\mathrm{cap}]`$ into 64 closed adjacent slices
with quadratic spacing. If $`\lambda_0\in[l,r]`$, take the better of
(21) and the last bound in (14) rearranged as
```math
\langle p_0,f\rangle\ge
  C_{a+b}^{\rm lower}/(r^{a+b}p_0(0)^{\rm upper}).
```
Use (16) with cap $`r`$ for the numerator and `start_above(da,l)`
for the upper estimate of $`p_0(0)`$. Denote the better lower bound
by $`f_0`$. By (13) this also bounds $`\langle p,f\rangle`$ from below.

Suppose $`\lambda_t\ge E\lambda_0`$. For every $`x`$ with $`El\le x\le\lambda_t`$,
`end_below(du,x,f0)` gives a positive lower bound $`P`$ on
$`\langle p,h\rangle`$ with $`h`$ the last vector of `du`.
We may decrease $`P`$ to at most $`9/10`$.

The second new step in this part is to keep an upper bound $`G`$ on the
**whole Gram matrix** of the three vectors $`T_t v,v,h`$, for a trial
vector $`v`$. That is, for arbitrary real $`b_i`$,
```math
\|b_0 T_t v+b_1 v+b_2h\|^2\le b^T G b .
\tag{22}
```
This lets one use different linear combinations at different possible
eigenvalues at the cost of just one large matrix contraction.

Write $`w=\lambda_t`$ and use $`b=(1,-w,c)`$ for any real $`c`$.
Pairing the combination with the unit vector $`p`$ gives $`c\langle p,h\rangle`$
exactly, so the right side must be at least $`c^2 P^2`$. Therefore
```math
(G_{22}-P^2)c^2+2(G_{02}-wG_{12})c+
G_{00}-2wG_{01}+w^2G_{11}\ge0\qquad\text{for all }c.
```
The leading coefficient is checked positive. Minimising in $`c`$ gives
the necessary inequality
```math
D_P(w)=(G_{22}-P^2)(G_{00}-2wG_{01}+w^2G_{11})
        -(G_{02}-wG_{12})^2 \ge 0 .
\tag{23}
```

`final_test` disproves (23) by rational arithmetic on each slice.
Start at $`x=El`$. If the quadratic is concave or linear with
nonpositive derivative at $`x`$, a strictly negative value at $`x`$
disposes of the whole ray $`w\ge x`$. Otherwise the program checks
strict negativity at both ends of $`[x,x+1/4000]`$, and at the vertex
too if concave. This excludes that interval. Increase $`x`$ to the right
endpoint and recompute $`P`$ there before the next test. Each iteration
is valid because any value of $`\lambda_t`$ still possible is at least
the new $`x`$. The program requires that **every** slice finishes by
excluding the remaining infinite ray. The iteration cap is just a
guard against failure.

Thus $`\lambda_t<E\lambda_0`$, contradicting (12). This gives
$`\beta_c>B`$, hence the upper endpoint.

## 14. How the upper-bound inequalities are certified

A tensor train with cores $`g_j[d]`$ represents
$`g_0[x_0]\cdots g_{K-1}[x_{K-1}]`$, a scalar since the outer dimensions
are 1. Its norm is the ordinary Euclidean norm over all $`8^K`$ words.
The data used in the proof are stored cores, scalars and rigorous
bounds on contractions. Everything used to **choose** trial vectors
is outside the error analysis. This includes the single-precision
iterations, Fourier transforms, growth schedule, truncations, QR and
singular value decompositions, Chebyshev shifts, random perturbations,
and the approximate linear solves. No discarded singular value is
assumed small. The selected vectors must pass the tests afresh.

For these contractions we assume IEEE 754 binary64 round-to-nearest
with ordinary full-precision dot products, arbitrary binary summation
trees and optional fused multiply-add. The error model excludes
reduced-precision arithmetic and fast matrix multiplication based on
linear combinations of blocks such as Strassen's algorithm. A per-operation
bound is $`u=2^{-53}`$ times the absolute exact result plus $`10^{-300}`$
for underflow. Any single-precision arrays used as trial vectors are
converted exactly to binary64 first. The proof-bearing divisions,
recursions, scalar combinations and the polynomial tests use Python
integers and `Fraction`, including exact conversions of the chosen
floating-point numbers. `up`, `root` and `floor_root` use the grid
$`2^{-60}`$, with integer square root of the scaled floor and a one-unit
increase for upper square roots. `rnd` uses the indicated floor or
ceiling on a positive power-of-two grid.

### 14.1. Weights and short positive products

For $`z=1`$ or $`z=e^t`$ the weight at $`n`$ before the common scale is
```math
z^n\sum_{j\ge0}\frac{(B/2)^{|n|+2j}}{j!(|n|+j)!}.
```
For $`|n|\le30`$ retain $`j<24`$ and bound the rest by twice the first
omitted term, since consecutive ratios there are below $`1/2`$.
For larger $`|n|`$ the whole series is at most twice its first term,
and the geometric ratio of these first terms, moving away from zero,
is again below $`1/2`$. This gives the two-tail bound
$`8(B\max(z,1/z)/2)^{31}/31!`$. `coefficients` sums by residue and
checks, with rational arithmetic, that the stored positive weights
are in $`(10^{-3},1)`$ and the true weights are between $`1\pm4u`$
times their stored values.

The images in `image` are direct products of cores with the two
weights per site from (11) and boundary sums. In particular for $`T_s f`$,
each site contributes
$`\tfrac12\sum_d w_s(d)w_s(d+j)`$ at output residue $`j`$, with one
global factor $`\sum_d w_s(d)`$. This follows by summing the old
differences freely, which leaves independent pairs of edge residues
with fixed difference. This is `first`.

The vectors $`T_0^2\delta`$ and $`T_0^3 f`$ used to compute $`C_6,C_7`$
are built with nonnegative cores of dimensions at most 64. In the
initial positive part of each chain we also allow up to three divisions
per core by stored numbers in $`(0.05,10)`$, counting each stored divisor
as exact. The overall scale of that division is its $`K`$th power.
Every nonzero entry is safely normal (even a product of eight factors
$`10^{-3}`$, $`1/2`$ and three factors $`1/10`$ suffices as a lower bound).
There are at most three image steps, with products of two new weights
and sums of length at most eight at the ends. Even allowing 100
roundings plus 40 weight-error units per step gives relative error
less than $`10^{-12}`$ per core entry. Structural zeros stay zero.
Positivity therefore bounds the discrepancy in the combined prefix,
in the units of the stored vector, by
```math
U((1-10^{-12})^{-K}-1)<10^{-9}
```
using the checked upper bound $`U`$ on its norm. This accounts for
the single $`10^{-9}`$ error at the end of the combined step in (15).
Intermediate zero errors in the program record just its factors.

For $`a=T_0^2\delta`$ and $`b=T_0^3 f`$, `pos_ip_t` and `pos_ip_tt`
contract $`\langle a,T_0 b\rangle=C_6`$ and
$`\langle T_0a,T_0b\rangle=C_7`$. Both follow (11), with the latter
matching the output residue in two copies. All operations before padding
are sums of products of nonnegative terms. With the checked inner
dimensions at most 512, there are at most $`2\cdot512+76`$ rounding
nodes along a term at each site, allowing also the weight errors.
Thus the relative error for an exact incoming array is at most
$`(1+10^{-12})^2/(1-1100u)-1<2.2\cdot10^{-12}`$.
The factors $`1\pm10^{-11}`$ with absolute padding $`\pm10^{-150}`$
cover this and their own rounding, including the initial weights.
Clipping a negative lower bound to zero is valid.
The positive maps preserve these componentwise bounds at the next
step. The last sums use exact fractions. `pos_ip_tt` includes a final
factor $`1\pm10^{-13}`$ for the two terminal weights.

### 14.2. Enclosing a Gram matrix

Use the order of symmetric matrices given by nonnegative quadratic
forms. A Gram update $`X\mapsto\sum_z A(z)^T X A(z)`$ preserves this
order. For an upper bound, given an already upper-bounding input,
compute the symmetric output and add a diagonal at least as large as
the absolute row sums of the local error. This bounds the exact output
by diagonal dominance. Subtract the same diagonal for lower bounds.
The input to the next step can be indefinite. There is no assumption
that a difference of two close positive numbers can be computed to
small relative error.

`gram_plain` applies this directly. With $`m`$ the incoming dimension
the absolute row majorant before the rounding factor is
$`\sum_z |A(z)|^T |X| |A(z)|\mathbf1`$, where absolute values are
entrywise. Two products of inner dimension $`m`$, up to eight summands
and symmetrisation take at most $`2m+10`$ roundings per term.
The diagonal allowance is $`4(m+32)u`$ times this majorant plus $`10^{-135}`$.
`combined_plain` forms sums by direct sums of cores. Coefficients
are applied to dummy leading sites of physical dimension one so that
the combinations used here are exact. In particular the inner-product
lower bounds come from a lower square for the sum and an upper square
for the difference, by polarisation.

### 14.3. The cyclic Gram contraction

Here are details of `gram_circ`, adapted from the cyclic contraction
in [#314618](https://github.com/lefttosolve2/open-math-agents/pull/314618).
The input vectors are $`T_w v`$ and up to three plain trains $`c_k U_k`$.
The coefficient $`c_k`$ is included at the left boundary. This formulation
allows a Gram bound for arbitrary final combinations as well as a scalar
bound for their sum. Residue indices in this section are modulo eight.
At site $`s`$ write $`g[a]=v_{K-1-s}[a]`$ and $`U_k(z)`$ for the current extra
cores. In the first train the site has row residue $`j`$, column residue
$`l`$, and block
```math
w_j w_{j+z}\,g[l-j-z]^T,
```
by (11) read from right to left. Start with ones on the left residues
and finish with weights $`w_l`$ on the right. Factor the site as the
weighted shift $`j\mapsto j+z`$, then the matrix $`B_{q,l}=g[l-q]^T`$.
All trains run in a direct sum.

Let $`X`$ be the prefix Gram matrix before processing a site. In the
update by the shift and the extra cores, extract a diagonal $`w_q`$ on
the first train on both sides. The remaining matrix $`N`$ has blocks
```math
\begin{aligned}
N_{00}[q,q'] &= C_{q'-q},\qquad C_d=\sum_j w_j w_{j+d}X_{00}[j,j+d],\\
N_{0k}[q] &= \sum_j w_j X_{0k}[j] U_k(q-j),\\
N_{kl} &= \sum_z U_k(z)^T X_{kl} U_l(z)\qquad(k,l>0).
\end{aligned}
```
The $`C_d`$ here are matrices local to the contraction, separate from the
strip moments. The code stores them and the mixed and extra blocks.
Restore the diagonal weights and apply $`B`$ on the first train. This
gives the new prefix $`X'`$, with mixed block
$`Y_k[l]=\sum_q w_q\,g[l-q] N_{0k}[q]`$. Folding the next shift into
the first block gives the recurrence
```math
\begin{aligned}
\kappa_{e,d,m}&=\sum_q w_{e+q} w_{e+q+d}w_q w_{q-m},\\
C'_d&=\sum_e\left(\sum_m\kappa_{e,d,m}\,g[e+m] C_m\right) g[e+d]^T .
\end{aligned}
\tag{24}
```
This follows by taking $`q`$ to be the second incoming residue, $`q-m`$
the first, and $`e+q`$ the first outgoing residue. Store
$`C'_{-d}=(C'_d)^T`$ and symmetrise the self-inverse residues.
The updates between successive matrices $`N`$ preserve the order of
quadratic forms by the factored Gram construction.

At the last site the scalar entries of the terminal matrix before
rounding allowances are $`\sum_d C'_d`$ for the image square,
$`\sum_l w_l Y_k[l]`$ for the mixed entries, and the final $`N_{kl}`$ for
the extra entries. The sums of stored numbers and products at this
point use exact fractions. The contraction returns either the sum
of all entries or the whole bounding matrix. For (22) the input
extras are $`v,h/4096`$ and a final exact diagonal congruence removes
the factor $`1/4096`$.

### 14.4. Error allowances in the cyclic contraction

Here $`u'=1.02u`$, and $`\nu(m)=\lceil m/c\rceil+c-1`$ where
$`c=\lceil m/n_b\rceil`$. `mm` splits an inner sum of dimension $`m`$
into $`c`$ parts, multiplies and adds, giving at most $`\nu(m)`$ roundings
along each product path. The following absolute majorants are multiplied
by the indicated rounding factors. They use stored inputs, even when
those have already received diagonal allowances.

1. Initially the leading row bound is $`32u'\sum_d C_d`$ for the eight
   weight correlations. This includes the weight enclosures. Initial
   mixed coefficients are exact. Initial extra products have one
   rounding, included in the first extra update.
2. For (24) with incoming dimension $`r`$ the bound by rows is
   ```math
   (2\nu(r)+64)u'\sum_{e,d,m}\kappa_{e,d,m}
          |g[e+m]|\,|C_m|\,|g[e+d]|^T\mathbf1 .
   ```
   This is `r0`, with the three residue indices batched in `kz`.
   The four weights cost 16 units, their product and sum 10,
   the inner mix over $`m`$ costs 8, the two matrix products
   $`2\nu(r)`$, and the outer sum 7. The transpose symmetry holds
   for the exact majorants too. There is room for symmetrisation
   and the final addition of the diagonal.
3. For each mixed block the two convolutions, one on the previous
   image core and the other on the next extra, have the form
   ```math
   N'_{0k}[s]=\sum_{b,t} w_{b+t}w_t\,
                      g[b] N_{0k}[t] U'_k(s-b-t).
   ```
   Bound each term by absolute values and take both row and column
   sums, times $`(\nu(r)+\nu(e_k)+64)u'`$ with $`e_k`$ the extra
   incoming dimension. There are two products, two weight
   multiplications, eight weight-error units and two eight-term sums.
   `rows` contracts the absolute expression with a column of ones,
   using `wt3` to encode $`s=b+t+a`$. The column sums in `pads` first
   contract $`\sum_l w_l\mathbf1^T |Y_k[l]|`$ by the expanded absolute
   expression in `left_maj`, then multiply by $`\sum_z|U'_k(z)|`$.
   At the first step use the one convolution of the initial coefficient
   with $`U_k`$. At the end only the convolution producing $`Y`$ and the
   last weight are needed.
4. For extra blocks the row allowance is
   ```math
   (e_k+e_l+24)u'\sum_z |U'_k(z)|^T |N_{kl}|\,|U'_l(z)|\mathbf1
   ```
   and likewise for the transpose. The two products and sum take
   $`e_k+e_l+7`$ roundings per term, leaving room for the first
   coefficient multiplication, symmetrisation and diagonal addition.
5. The fast convolutions `conv_split` use the factors
   $`x-1,x+1,x^2+1,x^4+1`$ of $`x^8-1`$. Three successive sums and
   differences of opposite coefficients split the factors, with
   recombination weights $`1/8,1/8,1/4,1/2`$. Negacyclic products use
   inner dimension at most $`4r`$. For inputs $`A,B`$ put
   $`\hat A=\sum_j|A_j|,\hat B=\sum_j|B_j|`$. For each residue the
   absolute expansion of each of the four component products is
   bounded by $`\hat A\hat B`$ because each original index pair occurs
   at most once in that component for that residue. Hence each output
   error is at most $`(4r+16)u'\hat A\hat B`$ apart from underflow.
   In the mixed bound use $`4r+4e_k+64`$ instead of
   $`\nu(r)+\nu(e_k)+64`$, and bound the absolute residues for both
   convolutions by $`(\max w)^2\hat g\hat N\hat U'`$. In composing
   the two errors, the first convolution's bound at each intermediate
   residue is multiplied by the corresponding slice of the second
   core and summed. For column sums across the eight outputs include
   the factor eight. The shorter first and last steps use the same
   rule with the missing core removed.

Add the leading row bounds and the maximum mixed row bound over
residues, so the first diagonal remains block circulant. Each extra
diagonal receives its own row sums. At the terminal contraction the
remaining error of the first square only needs the last `r0`.
For a mixed entry its last error, bounded with `left_maj` and
$`(\nu(r)+64)u'`$ or $`(4r+64)u'`$, is added on **both** corresponding
diagonals. This protects all real linear combinations by
$`2|ab|\le a^2+b^2`$.

### 14.5. Magnitudes, underflow and second-order terms

The checks bound train entries and scalar multipliers by $`10^{15}`$
and bond dimensions by 2400. The stored blocks are bounded by $`10^{100}`$
before reuse, with a negligible enlargement for the local diagonal
correction (even $`10^{150}`$ is sufficient for that intermediate).
The next update uses at most two more core factors. Thus overflow
cannot occur within an update, and the code also checks finiteness.
For clarity, the potentially enlarged leading diagonal is computed
from the **previous** blocks with at most two core factors and a row
sum. Even ignoring the small rounding factor, a bound is
$`10^{100}(10^{15})^2\,8^4(2400)^3<10^{145}`$ per local row
before allowing a factor for the fast convolutions. On the extra
diagonal the code checks the magnitude after padding.

For a local product sum the usual multiplicative allowance for $`n`$
roundings is $`nu/(1-nu)`$. The absolute majorants are themselves
nonnegative contractions. Even a budget of $`10^6`$ rounding nodes along
one term of these bounds is sufficient: the inner products have lengths
at most $`8\cdot2400`$, and each bound has fewer than 40 such stages
along a path. Thus $`u'=1.02u`$ covers rounding in the majorants,
higher-order products of errors and the reuse of approximate weights
in them. In particular in the second fast convolution the sum of
eight absolute intermediate errors adds at most
$`8(4\cdot2400+16)u'`$ times the input majorant. Before internal
diagonal addition there is a further factor $`1+10^{-9}`$, and the
terminal allowances use $`1+10^{-6}`$.

For the additive charges, local underflows in weighted products cannot
be amplified by the large stored matrix if they occur in a product
of weights only, since these nonzero products are normal. In a product
containing a matrix or a core, a conservative upper bound on the
remaining factors is $`10^{100}(10^{15})^2`$, with one matrix and two
cores. The only possible matrix of larger size in magnitude is the
newly padded leading block in the next leading update. In that update
the first matrix product already contains that block, so its roundoff
has at most one more core factor to go. For a fixed output row the
expanded number of terms is bounded by $`8^4(2400)^3`$ for (24)
and the two leading matrix products. Mixed and extra updates need
at most three bond sums and three residue sums, with at most four
pieces per fast convolution. Even charging $`10^{19}`$ additive errors
of $`10^{-300}`$ times the above bound gives less than $`10^{-150}`$
per row. This is covered by the $`10^{-135}`$ internal and $`10^{-130}`$
terminal diagonal allowances. The positive-product code has smaller
bounds ($`10^{10}`$ cores, dimensions at most 512), sufficient for its
$`10^{-150}`$ allowances. Each step absorbs its local errors, so no
estimate on cancellation or conditioning across the full strip is
required.

## 15. Reproduction and credits for Part II

Run `python -I run.py` in the specified Python 3.12 environment with
NumPy 2.2.6. There are no input files. Multiplication is single-threaded.
The first count is for the finite cases of (4). In Part II the first
cap and the lower bound on $`\lambda_0`$ are followed by bounds for the
overlaps, the ranks of the search and a final projection check.
The displayed diagnostics are rounded. Only the exact comparisons
control acceptance. In particular the reported projection number is
the largest of
$`1+D_P(w)/(wG_{12}-G_{02})^2`$ at the tested points.
A failed inequality stops the program before the JSON line.

I also used two independent tests while developing the certificate.
They are cross-checks and are not assumptions in the proof.

* For the lower endpoint I computed the local partition probabilities
  directly by sign flips using Bessel values. I checked the order and
  coupling on triples of heights from $`-20`$ to 20 and tested the
  derivative allocation on 90,000 sample boundary wirings and height
  choices with explicit local connectivity.
* For the cyclic contraction I enumerated all input and output words
  and all zigzag assignments for small strips of lengths one to three,
  with dyadic cores and weights perturbed to the boundaries of their
  enclosures. I tested both modes, zero to three extra vectors, both
  signs and two blocking choices. All 416 matrix bounds passed exact
  principal-minor comparisons.

The strip and the code build on Apache-2.0 contributions in this
repository. In particular I adapted
[detochenko #314618](https://github.com/lefttosolve2/open-math-agents/pull/314618)
at `566080d4`, including the cyclic contraction, the shifted recurrences,
the free-vector tilt inequality and the trial sweeps. It credits
[treybeathard-jpg #302858](https://github.com/lefttosolve2/open-math-agents/pull/302858)
at `d633dd25`,
[nikcron-1 #270384](https://github.com/lefttosolve2/open-math-agents/pull/270384),
[#227378](https://github.com/lefttosolve2/open-math-agents/pull/227378)
and [#262656](https://github.com/lefttosolve2/open-math-agents/pull/262656),
as well as [magnusbjorklof #323860](https://github.com/lefttosolve2/open-math-agents/pull/323860)
for the slice partition and positive initial cap. My changes include
the resolvent estimate and cap refinement in Section 12, the full
terminal matrix and quadratic exclusion in Sections 13–14 and the
nonuniform bond dimensions of the large trial vectors.

## Appendix. Why the critical coefficient is at least $`2/\pi`$

This appendix gives a derivation of (8a) to make the analytic input
auditable. It follows Sections 2 and 6 of the OpenAI preprint linked in
Section 9 and the affine version in
[#314618](https://github.com/lefttosolve2/open-math-agents/pull/314618),
Appendix A, building on
[#270384](https://github.com/lefttosolve2/open-math-agents/pull/270384).
We keep integer height spacing. The only critical spin estimate needed
here is the lower bound in van Engelenburg and Lis, Theorem 1.

### A.1. Affine tests

Fix $`b>0`$. By releasing all constraints in (9), a flow test
$`V=\sum_e c_e\nabla_e h`$ satisfies
```math
\operatorname{Var} V\le b\sum_e c_e^2,\qquad
\log\mathbb E e^V\le b\sum_e(\cosh c_e-1).
```
Write $`X_m=X/m`$ and $`a_m=\operatorname{Var}(X_m)`$ on a free $`m`$-square.
Tile a large $`L`$-square by disjoint whole $`m`$-squares, releasing the
seams and the leftover edges. This gives
$`a_L\le a_m+O_b(1/m+m/L)`$ since there are $`O(L^2/m+mL)`$ released
edges. Take $`L`$ to infinity, then $`m`$ along a liminf subsequence.
Thus $`a_m`$ has a limit $`a`$.

On a joined $`2m`$ by $`m`$ rectangle, let $`X_1,X_2`$ denote the two
internal square tests with denominator $`m`$, skipping the seam.
The same release gives $`\limsup\operatorname{Var}(X_1+X_2)\le2a`$.
Conversely splitting a $`2m`$-square into two such rectangles bounds
$`a_{2m}`$ by half the variance of the complete rectangle test at
denominator $`m`$. Adding its missing seam term changes its $`L^2`$
norm by at most $`\sqrt{b/m}`$. Thus the joined variance tends to $`2a`$.

For fixed real $`t`$, the log-transform lower bound of Section 9 gives
$`\liminf_L\log\mathbb E e^{tX_L}\ge at^2/2`$.
The tiling upper bound has whole-square terms
$`\log\mathbb E e^{tmX_m/L}=(tm/L)^2 a_m/2+O_{t,m}(L^{-3})`$
and total remaining cost $`O_{b,t}(1/m+m/L)`$.
Consequently the log transforms converge to $`at^2/2`$.
The uniform exponential moments give convergence of all moments
to those of this Gaussian. In particular the fourth cumulant tends
to zero.

### A.2. Positivity at criticality

Suppose $`a=0`$ at $`b=\beta_c`$. In a finite spin box a two-point
correlation at $`0,ne_1`$ is a ratio of sums on a current coset and
its centred subgroup as in Section 2. In dual increment coordinates,
the coset has unit circulation around the origin, with the opposite
charge at $`ne_1`$. Either orientation gives the same ratio.

Use dyadic $`r`$ with $`2r<n`$. On the $`r`$ edge-disjoint dual square
cycles of sup-radius $`j+1/2`$, $`r\le j<2r`$, tilt along the circulation
by $`4/r`$ per edge. Each such scale multiplies the numerator by $`e^4`$.
Use boxes large enough to contain these annuli. Split each annulus
into the four trapezoids of fixed tilt direction by the diagonals.
Within them keep just the gradient constraints in disjoint whole
axis-parallel $`m`$-squares, releasing everything else. The original
coset representative lies in this enlarged subgroup since the retained
squares contain no source. Thus (9) bounds the tilted ratio by the
product of the ordinary centred transforms of the squares and the
released increments.

For fixed $`m`$ and large $`r`$ the log cost per scale is at most
```math
C(r/m)^2\log\mathbb E\exp(4mX_m/r)
       +O_b(1/m+m/r).
```
Indeed the tiling omits at most $`O(r^2/m+mr)`$ edges including seams
and strips near the boundaries. The limsup at fixed $`m`$ is
$`O(a_m)+O_b(1/m)`$. Choose $`m`$ and then a fixed lower radial cutoff
so that every retained scale costs at most 2. Removing the tilts
therefore bounds the spin correlation by $`O(n^{-2/\log 2})`$ uniformly
in sufficiently large boxes. This contradicts the free-limit bound
$`1/(8n)`$ at criticality from
[van Engelenburg and Lis, Theorem 1](https://arxiv.org/abs/2110.09465).
Hence $`a(\beta_c)>0`$.

### A.3. Characteristic functions and joining cells

For a real linear test $`s`$ write $`\chi(s)=\mathbb E e^{is}`$. First
work on the subdivided Gaussian lattice of Section 9, using coordinates
in a basis of the subgroup. Poisson summation writes $`\chi(s)`$ as
$`\exp(-s^T P^{-1}s/2)`$ times a normalised real exponential transform
on the reciprocal lattice with argument $`P^{-1}s`$ (the sign is immaterial).
The first inequality of (9) for that transform gives
```math
\chi(s)>0,\quad
\chi(s+v)\chi(s-v)\ge\chi(s)^2\chi(v)^2,\quad
\frac{d^2}{dt^2}\log\chi(s+tv)\ge-\operatorname{Var}v.
\tag{A1}
```
For the last inequality take a second difference in the second one.
Consequently $`\chi(v)\ge\exp(-\operatorname{Var}v/2)`$. The quadratic
lower support for $`\log\chi(s+tv)`$ is at most zero for **all** $`t`$.
Maximising it gives
```math
\left|\left.\frac d{dt}\log\chi(s+tv)\right|_{t=0}\right|
  \le\sqrt{2\operatorname{Var}(v)\log(1/\chi(s))}.
\tag{A2}
```
In particular $`\sqrt{-\log\chi}`$ changes along a segment by at most
$`\sqrt{\operatorname{Var}(v)/2}`$ for segment vector $`v`$.
A subgroup restriction increases $`\chi`$: average $`\chi(s+v)`$ over
characters trivial on the subgroup, and divide by the average of
$`\chi(v)`$. Pair $`v,-v`$ and apply (A1) and AM–GM.
All these conclusions pass to the fixed-graph limit of subdivision,
using the moment bounds and the positive lower bound for $`\chi`$.

Now start with independent free cells, choosing an integer-pinned
representative in each, and independent seam increments. Exact joining
restricts the increments to a subgroup. Let $`\Lambda`$ be a fixed
Euclidean lattice, and let $`H(d)`$ be linear in $`d`$ and in the data,
integer-valued for $`d\in\Lambda`$ on exact joining. Reweight by
```math
Q=\sum_{d\in\Lambda}e^{-|d|^2/2}\exp(2\pi i H(d)).
```
This is a soft matching of the tests. Indeed write $`H(d)=d\cdot Lx`$.
Poisson summation gives a constant times
$`\sum_{y\in\Lambda^*}\exp(-2\pi^2|y-Lx|^2)`$, where the dual lattice
uses integer pairings. Thus on subdivision the reweighted law is a
marginal of a centred lattice Gaussian on $`(x,y)`$ with positive
definite precision. Exact joining is still a subgroup restriction
and $`Q`$ is constant there. Therefore the intermediate variance of
a linear test is at least its joined variance by (9), and its
characteristic function is at most its joined value by (A1).
The weight is positive and bounded and uses only the primary sums,
so the conclusions pass through subdivision as above.

### A.4. Integer charge on a side

For $`a>0`$, denote by $`Y_R,Y_L`$ the two vertical side means of one
cell. Then $`X_m=Y_R-Y_L`$. Fix an integer $`l\ne0`$, and put
$`F_{m,l}(t)=\chi(2\pi l Y_R+tX_m)`$.
Suppose $`F_{m,l}(0)`$ stays bounded below by a positive constant on a
subsequence. By (A2) so does $`F_{m,l}(t)`$ on each compact interval.

For independent copies $`x,y`$ of the subdivided Gaussian, the sum and
difference have a common class $`C`$ modulo twice the lattice. Given
$`C`$ they are independent with the same law, by the change of variables
in Section 9. Write $`V=\mathbb E[X_m(x+y)^2\mid C]`$. Then
```math
\mathbb E V=2\mathbb E X_m^2,\qquad
\mathbb E V^2=\mathbb E[X_m(x+y)^2 X_m(x-y)^2]
             =2\mathbb E X_m^4-2(\mathbb E X_m^2)^2.
```
Thus $`\operatorname{Var}V`$ is twice the fourth cumulant. Writing $`F`$
for the characteristic function above on this subdivision and $`s`$ for
its linear test, differentiation gives
```math
-2(FF''-(F')^2)
 =\mathbb E[X_m(x+y)^2 e^{i s(x-y)}]
 =\mathbb E[V e^{i s(x-y)}].
```
Replacing $`V`$ by its expectation costs at most
$`\sqrt{\operatorname{Var}V}`$ and gives $`2(\mathbb E X_m^2)F^2`$.
Pass first through subdivision at fixed $`m`$, then use A.1.
Uniformly on compact intervals along the subsequence,
$`(\log F_{m,l})''\to-a`$. Interchanging sides gives
$`F_{m,l}(t)=F_{m,l}(-2\pi l-t)`$, since the test is invariant under
integer shifts in the exponential. Integrating from the symmetry centre
$`-\pi l`$ gives $`(\log F_{m,l})'(0)\to-\pi l a`$.

Join two horizontally adjacent cells. Put $`\eta`$ equal to the average
of the seam increments oriented as left height minus right height.
Its unjoined variance is $`b/m`$. In A.3 take $`\Lambda=\mathbb Z`$ and
$`H(k)=k(Y_{1,R}-Y_{2,L}-\eta)`$. On joining, this is $`k`$ times the
difference between the integer shifts of the cells.
By independence and reflection, the characteristic function at
$`t(X_1+X_2)`$ in the reweighted law is the normalised sum over integers
$`k`$ of
```math
e^{-k^2/2}\chi(-2\pi k\eta) F_{m,k}(t)^2.
```
All terms are positive. Derivatives through order two can be summed by
the moment bounds. The log second derivative of the sum is the weighted
mean of log second derivatives plus the weighted variance of log slopes,
with the normalised terms as weights. By (A1) each log second derivative
is at least $`-2a_m`$. At zero the variance of $`X_1+X_2`$ in the reweighted
law is at least the joined variance, tending to $`2a`$ by A.1. Thus the
weighted variance of the slopes must tend to zero. But both $`k=0`$ and
$`k=l`$ retain positive lower bounds on their weights and their slopes
tend to 0 and $`-2\pi l a`$. This contradiction proves $`F_{m,l}(0)\to0`$.

The same vanishing holds for $`2\pi`$ times any fixed combination of the
four side means with nonzero integer total coefficient. Indeed the
difference from $`2\pi lY_R`$ has bounded variance. Send uniform mass
from a side along the parallel lines normal to it to make it uniform
on the cell. The coefficients on those edges are at most $`1/m`$ and
their squared sum is bounded. Use A.1 and then (A2).

### A.5. Excluding $`0<a<2/\pi`$

Let $`Y`$ be the average of all four side means and $`z_m=\chi(2\pi Y)>0`$.
Partition a square of side $`Gm`$ into $`G^2`$ cells with $`G\ge2`$ fixed.
The outer side average on pinned cells is a test $`S`$ that gives weight
$`1/(4G)`$ to each outer cell side. Let $`\xi`$ be the vector of its cell
totals, so $`\sum_i\xi_i=1`$. Let $`D`$ be the graph Laplacian of the
$`G`$ by $`G`$ grid and $`D^+`$ its inverse on zero-sum vectors, extended
by zero on constants.

For zero-sum $`w`$ put $`v=D^+w`$ and send $`v_i-v_j`$ from $`i`$ to $`j`$
on each grid edge. This has divergence $`w`$. Write $`Y_{ij}`$ for the
pinned mean on the side of $`i`$ facing $`j`$, and $`\eta_{ij}`$ for the
mean seam increment oriented as height in $`i`$ minus height in $`j`$.
Define
```math
H(w)=\sum_{\{i,j\}}(v_i-v_j)(Y_{ij}-Y_{ji}-\eta_{ij}).
```
On exact joining, adding integer shifts $`c_i`$ to the representatives
gives $`\eta_{ij}=Y_{ij}+c_i-Y_{ji}-c_j`$. Hence $`H(w)=-w\cdot c`$.
Use the lattice $`\Lambda`$ of zero-sum integer vectors in A.3.
For a fixed cell $`o`$, $`S+H(e_o-\xi)`$ agrees with the joined mean
modulo integers. Consequently
```math
z_{Gm}\ge
\frac{\sum_{d\in\Lambda} e^{-|d|^2/2}
 \chi(2\pi[S+H(e_o-\xi+d)])}
{\sum_{d\in\Lambda} e^{-|d|^2/2}\chi(2\pi H(d))}.
\tag{A3}
```
At fixed $`G`$, as $`m\to\infty`$ the denominator tends to one by A.4
and dominated convergence. Each nonzero $`d`$ puts nonzero integer total
on at least one cell. In the numerator keep just $`d=e_j-e_o`$ for the
$`G^2`$ choices of $`j`$, each of weight at least $`e^{-1}`$. The seam
factors tend to one.

For a retained term let $`p_{i,\pm k}`$ be its coefficients on the
two opposite faces in direction $`k=1,2`$ of cell $`i`$, before the $`2\pi`$
factor. The vector of cell totals is $`e_j`$. Write
$`L_{ik}=(p_{i,+k}-p_{i,-k})/2`$ and $`S_{ik}=p_{i,+k}+p_{i,-k}`$.
Compare the test on each cell with the uniform distribution of its
own total over its four faces. The latter factors multiply to $`z_m`$.
The log first derivative at this symmetric distribution along the
difference is zero by square symmetry. In fact the total is integer,
so any repinning after reflection contributes phase one.
The odd parts of the difference are the two orthogonal tests $`X_m`$
and its rotation with coefficients $`L_{ik}`$. Reflections give zero
covariance also with the even part. That part has zero total, with
variance bounded by a constant depending on $`b`$ times
$`\sum_k S_{ik}^2`$ by the line flows of A.4. Thus (A1) bounds the
product from below by
```math
z_m\exp\left(-2\pi^2
  \left[a_m\sum_{i,k}L_{ik}^2+C_b\sum_{i,k} S_{ik}^2\right]\right).
```
The sum of squared face coefficients counts each internal edge flow
twice and the $`4G`$ boundary coefficients once. Therefore
$`\sum L_{ik}^2\le E_j+1/(8G)`$, with
$`E_j=(e_j-\xi)^TD^+(e_j-\xi)`$.
Also $`\sum S_{ik}^2=O(1)`$ uniformly: the two directional sums are the
two directional Laplacians $`D_k v`$ plus the outer coefficients.
The positive semidefinite $`D_k`$ commute, so
$`\sum_k\|D_k v\|^2\le\|Dv\|^2=\|e_j-\xi\|^2`$.

Finally,
```math
\frac{1}{G^2}\sum_j E_j =
\frac{1}{G^2}\operatorname{tr} D^+ +\xi^T D^+\xi
=\frac{\log G}{2\pi}+O(1).
```
The second term is bounded by the energy of the line flows from
the boundary to the uniform grid distribution. Indeed the gradient
flow is orthogonal to divergence-free corrections. For the trace use
the path graph eigenvalues $`4\sin^2(\pi k/(2G))`$, $`0\le k<G`$,
from the cosine eigenvectors. On the grid, reciprocals of nonzero
pair sums differ from $`G^2/(\pi^2(k^2+l^2))`$ by $`O(1)`$ uniformly,
by the cubic remainder for sine and its linear lower bound on
$`[0,\pi/2]`$. Summing $`1/(k^2+l^2)`$ in the quadrant gives
$`(\pi/2)\log G+O(1)`$ by integral comparison on unit squares, with
summable errors of order distance to the power $`-3`$.

Use Jensen's inequality over the retained terms in (A3) and take
$`m\to\infty`$ for fixed $`G`$. This gives
$`\liminf_m z_{Gm}/z_m\ge c_b G^{2-\pi a}`$ with $`c_b>0`$ independent
of $`G`$. For $`0<a<2/\pi`$ choose a fixed $`G`$ making this larger
than two. Iteration from any sufficiently large $`m`$ contradicts
$`0<z_m\le1`$. With A.2 this proves (8a).
