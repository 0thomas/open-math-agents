"""Exact certificate checks for the mono-unstable vertex problem."""

import base64
import json
import lzma
from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from functools import cache, lru_cache
from itertools import (
    combinations,
    combinations_with_replacement,
    pairwise,
    permutations,
    product,
)
from math import ceil, gcd, isqrt

import numpy as np


def require(test, message):
    if not test:
        raise ValueError(message)


def positive(matrix):
    # Fraction-free symmetric elimination. At step k the pivot equals
    # the leading principal minor of order k+1, in arbitrary precision.
    A = matrix.tolist() if isinstance(matrix, np.ndarray) else matrix
    n = len(A)
    previous = 1
    for k in range(n):
        pivot = A[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, n):
            row = A[i]
            b = row[k]
            for j in range(k + 1, i + 1):
                row[j], remainder = divmod(row[j] * pivot - b * A[j][k], previous)
                require(not remainder, "fraction-free division")
        previous = pivot
    return True


@cache
def trees(n):
    if n == 1:
        return ((),)
    result = []

    def add(remaining, children):
        if not remaining:
            result.append(children)
            return
        for size in range(1, remaining + 1):
            for tree in trees(size):
                if not children or children[-1] <= tree:
                    add(remaining - size, children + (tree,))

    add(n - 1, ())
    return tuple(sorted(result))


def parent_list(tree):
    parents = []

    def visit(node, parent):
        i = len(parents)
        parents.append(parent)
        for child in node:
            visit(child, i)

    visit(tree, -1)
    return parents


def code(parents):
    return "".join(format(i, "X") for i in parents[1:])


def distances(p):
    d = [[0] * len(p) for _ in p]
    for i in range(1, len(p)):
        for j in range(i):
            d[i][j] = d[j][i] = 1 + d[p[i]][j]
    return d


# Common exclusion for every tree of diameter at most seven, regardless
# of the number of vertices. These tests use only Python integers.
@cache
def diameter_shapes(j):
    # A template 0..4 and further branches of lengths 1,2,3,3.
    result = []
    # Each tuple is a partition index followed by its apex label(s).
    # All occurrences in a group use the same remaining positions.
    for group in (
        ((0, 0),),
        ((1, j),),
        ((0, 0), (1, j), (2, j)),
        ((0, 0), (1, j), (2, 0)),
        ((2, 0, j),),
    ):
        used = {i for f, *a in group for i in a}
        tags = sorted({0, 1, 2, 3, 4, 6, 7, 8, 9} - used)
        for T in combinations_with_replacement(tags, 5 - len(group[0])):
            if any(T.count(i) > 1 for i in range(5)):
                continue
            p = [-1, 0, 1, 2, 3]
            base = []
            for t in T:
                if t < 5:
                    base.append(t)
                else:
                    node = t - 5
                    for _ in range(min(node, 3)):
                        p.append(node)
                        node = len(p) - 1
                    base.append(node)
            result.append((p, [(f, a + base) for f, *a in group]))
    require(len(result) == 327, "shape inventory")
    return result


def short_matrix(b, data, p, group, box, height, mult, inverse_margin):
    d, H, z = data
    # Off-spine elements get zero entries in H and d.
    n = len(p)
    A = [[0] * n for _ in range(n)]
    for f, T in group:
        # T starts with its supplying apex, or with zero for the pair.
        w = height if T[0] != 0 else 100
        for i in range(b, 5):
            for j in range(b, 5):
                A[i][j] += w * H[f][i - b][j - b]
            for j in T:
                A[i][j] += w * d[f][i - b]
                A[j][i] += w * d[f][i - b]
        for i in T:
            A[i][i] += w * z[f]
            for j in T:
                A[i][j] += w * z[f]
    for i in range(1, n):
        t = 100 * mult[i - 1]
        A[i][i] += 2 * t
        A[i][p[i]] -= t
        A[p[i]][i] -= t
    if b:
        return [r[1:] for r in A[1:]]
    for (i, l, h), t in zip(box, mult[n - 1 :]):
        A[i][i] += 200 * t
        A[i][0] -= t * (l + h)
        A[0][i] -= t * (l + h)
    # Now clear the last denominator, including the root-root box terms.
    A = [[100 * x for x in row] for row in A]
    A[0][0] += sum(2 * l * h * t for (i, l, h), t in zip(box, mult[n - 1 :]))
    A = [[inverse_margin * x for x in row] for row in A]
    A[0][0] -= 20000 * sum(mult[: n - 1])
    return A


def verify_short(r, inverse_margin):
    j, height, box, heads, local = r
    require(type(j) is int and 1 <= j <= 4, "short apex")
    require(type(height) is int and height > 0, "short height")
    require(len(heads) == 2, "two projections")
    for i, l, h in box:
        require(
            all(type(t) is int for t in (i, l, h))
            and 1 <= i <= 4
            and -100 <= l < h <= 100,
            "short box",
        )
    blocks = []
    for b, (d, H, z) in enumerate(heads):
        require(len(d) == 3 and len(H) == len(z) == 2, "short partitions")
        require(all(type(x) is int for row in d for x in row), "short vectors")
        require(
            all(type(x) is int for M in H for row in M for x in row), "short matrices"
        )
        require(all(type(x) is int for x in z), "short scalars")
        m = 5 - b
        extra = [[-H[0][i][k] - H[1][i][k] for k in range(m)] for i in range(m)]
        blocks.append((d, H + [extra], z + [-sum(z)]))
    shapes = diameter_shapes(j)
    require(len(shapes) == len(local), "short count")
    for (p, group), mult in zip(shapes, local):
        require(
            len(mult) == len(p) - 1 + len(box)
            and all(type(t) is int and t >= 0 for t in mult),
            "short multipliers",
        )
        for b, data in enumerate(blocks):
            A = short_matrix(b, data, p, group, box, height, mult, inverse_margin)
            require(
                all(A[i][k] == A[k][i] for i in range(len(A)) for k in range(i)),
                "short symmetry",
            )
            require(positive(A), "short diameter test")
    return len(local)


def check_spine(data):
    count = sum(verify_short(r, 200000) for r in data)
    # For integer endpoints, l <= i < h covers the closed cell [i,i+1].
    for i, j in product(range(-100, 100), repeat=2):
        require(
            any(
                all(k in (2, 3) and l <= (i if k == 2 else j) < h for k, l, h in r[2])
                for r in data
            ),
            "coverage",
        )
    return count


def geometric_exclusion(p):
    d = distances(p)
    height = max(d[0])
    diameter = max(map(max, d))
    return diameter <= 8 or height <= 5


def atoms(n, apex, mixed):
    # A tuple of (fan index, tetrahedron) occurrences sharing a volume.
    labels = tuple(range(n))
    count = len(apex)
    for k in range(1, count + 1):
        for P in combinations(apex, k):
            included = [(count + i, S) for i, S in enumerate(mixed) if set(S) <= set(P)]
            reached = {P[0]}
            for _ in P:
                for _, S in included:
                    if reached.intersection(S):
                        reached.update(S)
            if len(reached) < k:
                # The layer is a sum of the layers of its components.
                continue
            seen = set()
            single = tuple((apex.index(j), j) for j in P)
            for order in permutations(P):
                chosen = tuple((i, max(S, key=order.index)) for i, S in included)
                if chosen in seen:
                    continue
                seen.add(chosen)
                for F in combinations([j for j in labels if j not in P], 3):
                    yield tuple((i, F + (j,)) for i, j in single + chosen)
    for i, S in enumerate(mixed):
        for T in combinations(labels, 4):
            if len(set(T).intersection(S)) >= 2:
                yield ((count + i, T),)


def symmetric(a, b):
    return a[..., :, None] * b[..., None, :] + b[..., :, None] * a[..., None, :]


def read_heads(values, n, split, nf):
    # Each free coefficient is an integer. The omitted last matrix
    # and scalar are minus the sums of their predecessors.
    require(all(type(x) is int and abs(x) < 2**32 for x in values), "head data")
    data = np.array(values, dtype=np.int64)
    pos = 0
    out = []
    for l in range(n, n - 1 - split, -1):
        i, j = np.tril_indices(l)
        H = np.zeros((nf, l, l), dtype=np.int64)
        t = np.zeros(nf, dtype=np.int64)
        for f in range(nf - 1):
            H[f, i, j] = H[f, j, i] = data[pos : pos + len(i)]
            pos += len(i)
            t[f] = data[pos]
            pos += 1
        H[-1] = -H.sum(0)
        t[-1] = -t.sum()
        d = data[pos : pos + l * nf].reshape(nf, l)
        pos += l * nf
        out.append((H, t, d))
    require(pos == len(data), "head size")
    return out


def forms(n, apex, mixed, split, values, height=100):
    nf = len(apex) + len(mixed)
    require(1 <= len(apex) <= 3 and nf <= 6, "fan count")
    require(all(type(i) is int for i in apex), "integer labels")
    require(len(set(apex)) == len(apex) and set(apex) <= set(range(n)), "bad apex")
    for S in mixed:
        require(all(type(i) is int for i in S), "integer pair")
        require(
            len(S) == 2 and len(S) == len(set(S)) and set(S) <= set(apex), "mixed set"
        )
    heads = read_heads(values, n, split, nf)
    occurrences = list(atoms(n, apex, mixed))
    if type(height) is int:
        heights = [100] + [height] * (len(apex) - 1)
    else:
        heights = height
    require(
        len(heights) == len(apex)
        and all(type(h) is int and 1 <= h <= 100 for h in heights),
        "height",
    )
    idx, fans, vertices = zip(
        *((k, i, T) for k, g in enumerate(occurrences) for i, T in g)
    )
    if height != 100:
        unit = gcd(*heights)
        weights = np.array(
            [
                (heights[apex.index(T[-1])] // unit if len(occurrences[k]) > 1 else 1)
                for k, T in zip(idx, vertices)
            ],
            dtype=np.int64,
        )
    idx = np.array(idx)
    fans = np.array(fans)
    s = np.eye(n, dtype=np.int64)[np.array(vertices)].sum(1)
    result = []
    for b, (H, t, d) in enumerate(heads):
        v = s[:, b:]
        l = n - b
        Q = v[:, :, None] * v[:, None, :] + v[:, :, None] * np.eye(l, dtype=np.int64)
        blocks = H[fans] + Q * t[fans, None, None] + symmetric(d[fans], v)
        if height != 100:
            blocks *= weights[:, None, None]
        summed = np.zeros((len(occurrences), l, l), dtype=np.int64)
        np.add.at(summed, idx, blocks)
        result.append(summed)
    return result


def constraints(p, split, box):
    n = len(p)
    I = np.eye(n, dtype=np.int64)
    arrows = symmetric(I[1:], I[1:] - I[p[1:]])
    if not box:
        return [arrows, arrows[:, 1:, 1:]][: 1 + split]
    require(split and len(box) <= 12, "box constraints")
    extra = []
    for i, a, b in box:
        require(all(type(x) is int for x in (i, a, b)), "integer box")
        require(1 <= i < n and -100 <= a <= b <= 100, "bad interval")
        extra.append(symmetric(100 * I[i] - a * I[0], 100 * I[i] - b * I[0]))
    return [
        np.concatenate((10000 * arrows, extra)),
        np.concatenate((arrows, np.zeros_like(extra)))[:, 1:, 1:],
    ]


def check_batch(block):
    # First try an integer lower bound on each successive Schur complement.
    # Fall back to exact minors for matrices whose small margins make it loose.
    require(block.dtype == np.int64, "integer matrices")
    require(np.array_equal(block, block.swapaxes(1, 2)), "symmetric matrices")
    n = block.shape[1]
    scale = np.max(np.abs(block), axis=(1, 2)) // (1 << 29) + 1
    A = block // scale[:, None, None]
    diag = np.arange(n)
    A[:, diag, diag] -= n
    live = np.arange(len(A))
    failed = []
    for k in range(n):
        U = A[:, k:, k:]
        safe = (np.max(np.abs(U), axis=(1, 2)) < 1 << 30) & (U[:, 0, 0] > 0)
        if not np.all(safe):
            for j in live[~safe]:
                if not positive(block[j]):
                    failed.append(j)
            live = live[safe]
            A = A[safe]
            if not len(A):
                break
        if k + 1 < n:
            tail = A[:, k + 1 :, k]
            d = A[:, k, k]
            A[:, k + 1 :, k + 1 :] -= (tail[:, :, None] * tail[:, None, :]) // d[
                :, None, None
            ]
            r = diag[k + 1 :]
            A[:, r, r] -= n - k - 1
    return failed


# The next functions are only a search for candidates. Their accuracy does
# not enter any check. The exact tests resume in verify().
def initial_point(B, p, off=0.01):
    # Reverse elimination on the subtree variables to initialize the search.
    n = len(p)
    t = len(B[0])
    H = [M.copy().astype(float) for M in B]
    mu = np.zeros((t, n - 1))
    for i in range(n - 1, 0, -1):
        j = p[i]
        ds = []
        vs = []
        zz = []
        for k, R in enumerate(H):
            d = R[:, i - k, i - k].copy() / 2
            v = R[:, i - k, : i - k].copy()
            if j >= k:
                v[:, j - k] += d
            z = np.linalg.norm(v, axis=1) + off
            ds.append(d)
            vs.append(v)
            zz.append(z)
        a = np.maximum(np.maximum.reduce([z - d for z, d in zip(zz, ds)]), off)
        mu[:, i - 1] = a
        for k, (d, v, R) in enumerate(zip(ds, vs, H)):
            if j >= k:
                v[:, j - k] -= a + d
            den = 2 * (d + a)
            R[:, : i - k, : i - k] -= v[:, :, None] * v[:, None, :] / den[:, None, None]
    return mu


def lvecs(p, C):
    # Factor each constraint as a b^T + b a^T for the Newton iterations.
    n = len(p)
    I = np.eye(n)
    a = I[1:].copy()
    b = I[1:] - I[p[1:]]
    for c in C[0][n - 1 :]:
        i = 1 + int(np.argmax(np.diagonal(c)[1:]))
        t = c[0, i] * 0.5
        u = np.sqrt(max(0.0, t * t - c[0, 0] * 0.5))
        v = np.r_[0.0, c[i, 1:] * 0.5]
        a = np.vstack([a, v + I[0] * (t - u)])
        b = np.vstack([b, v + I[0] * (t + u)])
    return a, b


def trans(U):
    return U.swapaxes(-1, -2)


def stepper(p, a, b, B, C, mu, coef):
    # Increase the root Schur complement m, with log barriers on
    # the multipliers and on the two non-root submatrices.
    n = len(p)
    k = len(mu)
    l = len(a)
    E = [M + np.einsum("tq,qij->tij", mu, D) for M, D in zip(B, C)]
    D = [E[0][:, 1:, 1:], *E[1:]]
    W = [np.linalg.inv(x) for x in D]
    v = np.c_[np.ones(k), -(W[0] @ E[0][:, 1:, 0:1])[:, :, 0]]
    m = np.sum(E[0][:, 0, :] * v, axis=1)
    va = v @ a.T
    vb = v @ b.T
    G = vb[:, :, None] * a[None, :, 1:] + va[:, :, None] * b[None, :, 1:]
    g = 2 * va * vb
    H = 2 * G @ W[0] @ trans(G)
    Hg = 1.0 / mu
    Hk = np.eye(l)[None, :, :] * Hg[:, :, None] ** 2
    for z, x in enumerate(W):
        au = a[:, 1:] @ x
        bu = b[:, 1:] @ x
        if z:
            au[:, n - 1 :] = 0.0
            bu[:, n - 1 :] = 0.0
        h = au @ b[:, 1:].T
        if z:
            h[:, :, n - 1 :] = 0.0
        Hg += 2 * np.diagonal(h, axis1=-1, axis2=-2)
        T = 2 * ((au @ a[:, 1:].T) * (bu @ b[:, 1:].T) + h * trans(h))
        if z:
            T[:, :, n - 1 :] = 0.0
        Hk += T
    gamma = (
        coef[0]
        * np.clip(-m, coef[2], 0.8 * np.max(np.abs(B[0]), axis=(1, 2)))
        / (n * len(W) + l)
    )
    N = H + gamma[:, None, None] * Hk
    r = g + gamma[:, None] * Hg
    d = np.linalg.solve(N, r[:, :, None])[:, :, 0]
    la = (d / mu).min(1)
    for z, (u, F) in enumerate(zip(W, C)):
        L = np.linalg.cholesky(u)
        P = trans(L) @ np.einsum("tq,qij->tij", d, F[:, 1 - z :, 1 - z :]) @ L
        la = np.minimum(la, np.linalg.eigvalsh(P)[:, 0])
    alpha = np.minimum(coef[3], coef[1] / np.maximum(0.001, -la))
    return m, mu + d * alpha[:, None]


def solveall(p, B, C, M, off, coef):
    n = len(p)
    a, b = lvecs(p, C)
    t = len(B[0])
    mu = initial_point(B, p, off)
    if len(a) > n - 1:
        mu = np.c_[mu, np.full((len(mu), len(a) - n + 1), off)]
    J = np.arange(t)
    for it in range(M):
        m, z = stepper(p, a, b, [F[J] for F in B], C, mu[J], coef=coef)
        hit = m > 1.0e-9
        if not np.all(np.isfinite(z)):
            raise RuntimeError("step")
        if it < M - 1:
            mu[J[~hit]] = z[~hit]
        J = J[~hit]
        if not len(J):
            break
    return mu


def guess(p, B, C, settings):
    # Approximate multipliers for each test. No sign decision uses these
    # until after rounding and construction of the integer matrix.
    attempts = [
        (0.025, 1.74, 0.65, 1.0e-6, 38),
        (0.0001, 1.74, 0.65, 1.0e-9, 70),
        (0.001, 1.35, 0.58, 1.0e-9, 80),
        (0.008, 1.5, 0.48, 1.0e-9, 90),
        (0.12, 1.9, 0.55, 1.0e-8, 80),
        (0.1, 1.4, 0.75, 1.0e-9, 100),
    ]
    off, c, a, m, it = attempts[settings]
    return solveall(p, B, C, M=it, off=off, coef=(c, a, m, 1.0))


def verify(p, record):
    key, apex, mixed, split, box, e, head, *extension = record
    require(code(p) == key, "tree id")
    require(
        type(split) is int and type(e) is int and 0 <= e <= 36 and split in (0, 1),
        "record header",
    )
    height = extension[0] if extension else 100
    first = extension[1] if len(extension) > 1 else 0
    require(type(first) is int and 0 <= first < 6, "search method")
    require(len(extension) <= 2, "record size")
    F = forms(len(p), apex, mixed, split, head, height)
    C = constraints(p, split, box)
    scale = 2**e
    B = [M / scale for M in F]
    D = [M.astype(float) for M in C]
    if box:
        D[0] /= 10000
    power = max(28, e)
    factor = 2 ** (power - e)
    # Exact head bound before further int64 scaling.
    for M in F:
        require(int(np.abs(M).max()) * factor < 2 ** (42 if box else 52), "scaled head")
    pending = np.arange(len(B[0]))
    for choice in [first] + [k for k in range(6) if k != first]:
        try:
            mu = guess(p, [A[pending] for A in B], D, choice)
            trial = np.rint(mu * 2**power)
        except (FloatingPointError, np.linalg.LinAlgError, RuntimeError):
            continue
        small = np.all((trial >= 0) & (trial < 2 ** (40 if box else 52)), axis=1)
        keep = np.flatnonzero(small)
        integer = trial[small].astype(np.int64)
        require(
            np.all(integer >= 0) and np.all(integer < 2 ** (40 if box else 52)),
            "local multipliers",
        )
        if not len(keep):
            continue
        # The only operations that can discharge an atom are integer ones.
        bad = set()
        for b, (M, V) in enumerate(zip(F, C)):
            base = M[pending[keep]] * (factor * (10000 if not b and box else 1))
            base += np.einsum("tq,qij->tij", integer, V)
            bad.update(check_batch(base))
        if bad:
            small[keep[list(bad)]] = False
        pending = pending[~small]
        if not len(pending):
            break
    require(len(pending) == 0, "unverified matrix in " + key)
    return len(F[0])


def covers(records):
    # A finite set of closed boxes covers the cube if it covers all
    # products of intervals between consecutive cut positions.
    if any(not r[4] for r in records):
        return True
    dimensions = sorted({i for r in records for i, a, b in r[4]})
    cells = []
    for j in dimensions:
        values = sorted(
            {-100, 100}
            | {u for r in records for i, a, b in r[4] if i == j for u in (a, b)}
        )
        cells.append(tuple(pairwise(values)))
    for cell in product(*cells):
        block = dict(zip(dimensions, cell))
        if not any(
            all(a <= block[i][0] and block[i][1] <= b for i, a, b in r[4])
            for r in records
        ):
            return False
    return True


# Directional estimates do not use the eleven-label check. All coordinates
# below are in units of 1/R. The supports themselves include the length of
# the (integer) normal. In the tilted test only, normals are divided by S.
R = 10**7
DIR = 10**6
S = 40
D5 = 10**5


def ceil_div(x, y):
    return (x + y - 1) // y


def sqrt_up(x):
    return isqrt(x) + 1


def bounded_norm(x, y):
    t = x * x + y * y
    s = np.sqrt(t).astype(np.int64) + 1
    require(np.all((s >= 0) & (s < 3 * R)), "norm range")
    require(np.all(s * s >= t), "norm rounding")
    return s


def section_bounds(h, a, b, L, M, balanced):
    """Radial ceiling on each of L nonnegative axial intervals."""
    # T at u >= i/M. Use normals (-d,s) and d > 0.
    d = -a[: len(a) // 2]
    s = b[: len(a) // 2]
    num = (h[: len(d)] + d * R) * M
    den = d[:, None] * M + np.outer(s, np.arange(M, dtype=np.int64))
    t = ceil_div(num[:, None], den).min(axis=0)
    require(0 < t[-1] < R and t[0] < 2 * R, "slope grid")
    # Floor F(max(1,T)) in units 1/R. Prepare the integrals of the
    # resulting step function multiplied by 1 and by u, respectively.
    f = []
    integral = [0]
    first = [0]
    for i, w in enumerate(t.tolist()):
        z = max(w, R)
        val = z**3 * (4 * R - 3 * z) // R**3
        f.append(val)
        integral.append(integral[-1] + val)
        first.append(first[-1] + val * (2 * i + 1))
    require(f == sorted(f) and f[-1] == R, "ordered slope values")
    n = 0 if balanced else bisect_left(f, 0)
    ans = []
    q = (3 * L) ** 3
    for j in range(L):
        p = (3 * L + j) ** 3
        z = ceil_div(p * (L - j) * R, q * L)
        k = bisect_left(f, z)
        A = z * k - integral[k] - integral[n]
        B = z * k * k - first[k] + first[n]
        require(A >= 0 and B >= 0, "directional integrals")
        # A/(RM) and B/(2RM^2) bound the loss and give its signed
        # first moment. Certify the increasing side of the quadratic.
        aa = p * M * M * L
        bb = q * A * M * L
        cc = q * (L - j - 1) * B * R
        y = max(
            ceil_div((L - j) * k * R, L * M),
            ceil_div(bb + sqrt_up(max(0, bb * bb - aa * cc)), aa),
        )
        require(
            aa * y >= bb
            and aa * y * y - 2 * bb * y + cc >= 0
            and y * L * M >= (L - j) * k * R,
            "section bound",
        )
        if balanced:
            y = ceil_div(100 * y, 98)
        ans.append(min(y, R))
    return ans


def radial_test(box=None, fallback=None, depth_cut=False):
    """Reachable points from r and possibly q, with section constraints."""
    balanced = box is None
    if balanced:
        N, L, M, steps, limit = 36, 4000, 8000, 5, 50
    else:
        N, L, M, steps, limit = 21, 250, 720, 4, 10
    if depth_cut:
        N, L, M, limit = 36, 1600, 3200, 25
    if fallback is not None:
        N, L, M = 40, 1600, 2400
    require(R % L == 0 and L % 2 == 0, "section grid")
    u = np.arange(N, dtype=np.int64)
    a = np.r_[u * 0 - N, np.arange(-N, N + 1), u * 0 + N]
    b = np.r_[u, np.full(2 * N + 1, N), u[::-1]]
    norm = np.array([sqrt_up(v * DIR**2) for v in (a * a + b * b).tolist()], np.int64)
    lo = np.arange(-(L // 2), L, dtype=np.int64) * (R // L)
    hi = lo + R // L
    y = np.full(len(lo), R, np.int64)
    min_axial = np.minimum(np.outer(a[1:-1], lo), np.outer(a[1:-1], hi))
    h0 = ceil_div((norm + a * DIR) * R, 2 * DIR)
    if not balanced:
        l, w, r, v = box
        length = min(sqrt_up(R * r), sqrt_up(r * r + v * v))
        direct = a * np.where(a >= 0, r, l) + b * v
        h0 = np.maximum(h0, ceil_div(norm * length + DIR * direct, 2 * DIR))
    for iteration in range(limit):
        h = h0
        for _ in range(steps - 1):
            # Slice the preceding bounds into slabs. On a slab, the
            # next support is bounded using just the two top corners.
            bound = ceil_div(h[1:-1, None] - min_axial, b[1:-1, None])
            top = np.minimum(y, bound.min(axis=0))
            use = (top >= 0) & (lo * N <= h[-1]) & (-hi * N <= h[0])
            x = np.r_[lo[use], hi[use]]
            z = np.r_[top[use], top[use]]
            radius = bounded_norm(x, z)
            twice = np.outer(norm, radius) + DIR * (np.outer(a, x) + np.outer(b, z))
            h = ceil_div(twice.max(axis=1), 2 * DIR)
        if fallback is not None:
            h[: 2 * N] = np.maximum(h[: 2 * N], fallback)
        if depth_cut:
            h[0] = min(h[0], N * (362 * R // 1000))
        if 3 * h[0] < R * N:
            return iteration + 1
        new = section_bounds(h, a, b, L, M, balanced and not depth_cut)
        if not balanced and w > max(new[l * L // R : r * L // R + 1] or [0]):
            return iteration + 1
        y[-L:] = np.minimum(y[-L:], new)
    raise ValueError("radial test did not close")


@cache
def cosine_table():
    # The quintuple-angle polynomial increases on [80902/100000,1].
    return [
        ((16 * i**4 - 20 * i * i * D5**2 + 5 * D5**4) * i * R) // D5**5
        for i in range(80902, D5 + 1)
    ]


@cache
def four_support(a, b):
    out = []
    for j in range(-80, 71):
        z = sqrt_up((a * a + b * b) * (S * S + j * j))
        target = ceil_div((-a * S + b * j) * R, z)
        i = 80902 + bisect_left(cosine_table(), target)
        require(80902 <= i <= D5 and cosine_table()[i - 80902] >= target, "turn bound")
        out.append(ceil_div(z * i**5, D5**5 * S))
    return np.array(out, np.int64)


def loss(t):
    # Round up R*(1-F(max(t/R,1))).
    w = np.maximum(0, t - R)
    return ceil_div(ceil_div(w * w, R) * (R + 2 * t + 3 * ceil_div(t * t, R)), R)


def linear_losses(h, f, M):
    """Piecewise linear upper bounds for the loss on one side."""
    i = np.arange(M, dtype=np.int64)
    v = np.arange(len(h), dtype=np.int64)
    # Choose one support line per cell. Any choice works if the
    # endpoint and final support checks below succeed.
    num = ((h + R) * (2 * M * S))[:, None]
    den = 2 * M * S + np.outer(v, 2 * i + 1)
    j = (num // den).argmin(axis=0)
    u = (R + h[j]) * M * S
    w = M * S + i * j
    left = ceil_div(u, w)
    right = ceil_div(u, w + j)
    require(np.all((right > 0) & (right <= left) & (left <= 2 * R)), "support range")
    P = np.maximum(0, f - R + loss(left))
    Q = np.maximum(0, f - R + loss(right))
    require(Q[-1] == 0, "far ray")
    k = int(np.max(np.where(P + Q > 0, i + 1, 0)))
    return int((P + Q).sum()), int(((3 * i + 1) * P + (3 * i + 2) * Q).sum()), k


def tilted_test(box, t, M):
    a, b, c, e = box
    require(type(t) is int and 0 <= t <= 9, "tilt")
    l = a + t * b // S
    v = c + ceil_div(t * e, S)
    require(0 <= l <= v < R and b >= 1, "tilted start")
    h = np.maximum.reduce(
        [four_support(x, y) for x in (a, c) for y in (b, e)] + [four_support(R, 0)]
    )
    j = 80 - t
    p = (3 * R + l) ** 3
    q = (3 * R) ** 3
    f = ceil_div((R - l) * p, q)
    pos, mp, k = linear_losses(h[j : j + 67], f, M)
    neg, mn, _ = linear_losses(h[j - 66 : j + 1][::-1], 0, M)
    require(b * M > (R - l) * k, "ray anchor")
    d = R - (v if mp >= mn else l)
    aa = 3 * M * M * p
    bb = -3 * M * (pos + neg) * q
    cc = d * (mp - mn) * q
    require(2 * b * aa + bb > 0 and aa * b * b + bb * b + cc > 0, "tilted integral")


def check_box(node, box):
    a, b, c, e = box
    kind = node[0]
    if kind in (6, 7):
        _, s, first, second = node
        require(type(s) is int, "split")
        if kind == 6:
            require(a < s < c, "axial split")
            return check_box(first, (a, b, s, e)) + check_box(second, (s, b, c, e))
        require(b < s < e, "transverse split")
        return check_box(first, (a, b, c, s)) + check_box(second, (a, s, c, e))
    # Intersect with (x-1/2)^2+y^2 <= 1/4, rounding outward.
    m = min(c, max(a, R // 2))
    if kind == 0:
        require(b * b > m * (R - m), "empty box")
        return 0
    require(b * b <= m * (R - m), "nonempty box")
    h = sqrt_up(R * R - 4 * b * b)
    small = (
        max(a, (R - h) // 2),
        b,
        min(c, (R + h + 1) // 2),
        min(e, sqrt_up(m * (R - m))),
    )
    if kind == 3:
        radial_test(small)
    else:
        require(kind in (1, 2), "tilt record")
        tilted_test(small, node[1], 72 if kind == 1 else 170)
    return 1


def check_heights(data):
    require(len(data) == 50, "box list")
    count = sum(
        check_box(t, (i * R // 50, 0, (i + 1) * R // 50, R // 2))
        for i, t in enumerate(data)
    )
    require(count == 486, "height boxes")
    print("height boxes", count, "balanced iterations", radial_test())


# Exact diameter-eight exclusion. All support arguments for the
# angular comparisons have axial coefficient -1.
V8 = 40
W8 = 100
I8 = np.arange(-W8 - V8, W8 + 1, dtype=np.int64)


def vnorm(x):
    # x is a squared norm with all scales included.
    z = np.sqrt(x).astype(np.int64) + 1
    require(np.all((x >= 0) & (z > 0) & (z < 300 * R)), "support norm range")
    require(np.all(z * z >= x), "support norm")
    return z


@lru_cache(None)
def tables8(k):
    # Store lower bounds for the cosine of the multiplied angle,
    # and upper bounds for the corresponding powers of its cosine.
    n = k + 1
    b = {2: 0, 3: 50000, 4: 70711, 5: 80902, 6: 86603, 8: 92388}[n]
    D = 10**5
    ratio = []
    power = []
    for w in range(b, D + 1):
        x = 1
        y = w
        for i in range(1, n):
            x, y = y, 2 * w * y - D * D * x
        ratio.append(y * R // D**n)
        power.append(ceil_div(w**n * R, D**n))
    require(ratio[-1] == R and ratio == sorted(ratio), "Chebyshev lookup")
    return np.array(ratio, np.int64), np.array(power, np.int64)


def steps8(k, v, z):
    ratio, power = tables8(k)
    require(np.all((v <= z) & (z > 0)), "dot product and length")
    i = np.searchsorted(ratio, np.maximum(-R, ceil_div(v * R, z)))
    return ceil_div(z * power[i], R * V8)


@lru_cache(maxsize=6000)
def endpoint8(k, x, y):
    if x == 0 and y == 0:
        return I8 * 0
    z = vnorm((V8 * V8 + I8 * I8) * (x * x + y * y))
    return steps8(k, I8 * y - V8 * x, z)


def radial8(k, x, y):
    if not y:
        return endpoint8(k, x, 0)
    z = vnorm((V8 * V8 + I8 * I8) * (x * x + y * y))
    return steps8(k, abs(I8) * y - V8 * x, z)


Y8 = 585 * R // 1000


@lru_cache(None)
def prior8():
    d = abs(I8)
    return np.maximum.reduce(
        [
            endpoint8(3, R, 0),
            ceil_div((217 * d - 32 * V8) * R, 100 * V8),
            radial8(1, 88 * R // 100, R // 2),
            radial8(1, 13 * R // 10, R // 2),
            radial8(2, R, Y8),
            radial8(2, 13 * R // 10, 42 * R // 100),
        ]
    )


def near8(B):
    a, b, c, e = B
    return a >= 94 * R // 100 and e <= 6 * R // 100


def inside8(k, B):
    a, b, c, e = B
    z = a * a + b * b
    if k == 1:
        return 25 * z >= 9 * R * R and 25 * e * R <= 28 * z
    if k == 2:
        return (
            169 * z >= 100 * R**2
            and 100 * a * R >= 88 * (c * c + e * e)
            and 2 * e * R <= z
            and (c * R + e * Y8) * R**2 <= z * (R**2 + Y8**2)
        )
    return near8(B)


def clean8(k, B):
    a, b, c, e = B
    if k == 2:
        w = max(0, a, -c) ** 2 + b * b
        if w > R * R or (
            16 * w >= R * R and 2 * w - c * R > 0 and (2 * w - c * R) ** 2 > w * R**2
        ):
            return None
        return B
    m = min(c, max(a, R // 2))
    if b * b > m * (R - m):
        return None
    e = min(e, sqrt_up(m * (R - m)))
    h = sqrt_up(R * R - 4 * b * b)
    return max(a, (R - h) // 2), b, min(c, (R + h + 1) // 2), e


def second8(B, L):
    # Split the axial coordinate of s_2 while s_1 is the reference
    # point. Bound length and projection separately on each slab.
    a, b, c, e = B
    i = np.arange(L, dtype=np.int64)
    p = R * i // L
    q = ceil_div(R * (i + 1), L)
    t = np.minimum(q, np.maximum(p, R // 2))
    u = vnorm(t * (R - t))
    w = max(0, a, -c) ** 2 + b * b
    if e:
        rhs = w - np.maximum(p * c, q * c)
        lo = rhs // np.where(rhs >= 0, e, max(1, b))
        if b == 0:
            lo = np.where(rhs <= 0, -R, lo)
        lo = np.maximum(lo, -u)
    else:
        lo = -u
    ok = (R * q >= w) & (lo <= u)
    if not np.any(ok):
        return I8 * 0
    p = p[ok]
    q = q[ok]
    u = u[ok]
    lo = lo[ok]
    d = I8[:, None]
    norm = vnorm((V8 * V8 + d * d) * (R * q))
    v = d * np.where(d < 0, lo, u) - V8 * p
    return steps8(2, np.minimum(v, norm), norm).max(axis=1)


def envelope8(k, B, L=0):
    a, b, c, e = B
    h = np.maximum.reduce(
        [endpoint8((7, 5, 4)[k - 1], x, y) for x in (a, c) for y in (b, e)]
    )
    if k == 1:
        return h
    if k == 3:
        return np.maximum(h, prior8())
    base = endpoint8(3, R, 0)
    if L:
        base = np.minimum(base, np.maximum(endpoint8(1, R, 0), second8(B, L)))
    return np.maximum.reduce([h, base, ceil_div((28 * abs(I8) - 25 * V8) * R, 25 * V8)])


@lru_cache(None)
def trial8(M):
    i = np.arange(5 * M // 2)
    v = np.arange(W8 + 1)
    return i, 1.0 / (2 * M * V8 + np.outer(v, 2 * i + 1))


def deficits8(h, f, M):
    i, den = trial8(M)
    j = ((h[:, None] + R) * den).argmin(axis=0)
    U = (R + h[j]) * M * V8
    V = M * V8 + i * j
    T = ceil_div(U, V)
    W = ceil_div(U, V + j)
    if T.max() > 2 * R:
        return None
    require(np.all((W > 0) & (W <= T)), "ordered endpoints")
    P = np.maximum(0, f - R + loss(T))
    Q = np.maximum(0, f - R + loss(W))
    if Q[-1] > 0:
        return None
    K = int(np.max(np.where(P + Q > 0, i + 1, 0)))
    return int((P + Q).sum()), int(((3 * i + 1) * P + (3 * i + 2) * Q).sum()), K


def test8(B, H, t, M):
    # Return a positive integer only for a strict contradiction.
    # The first exit is the elementary one-direction cone comparison.
    j = W8 + V8 - t
    if H[j] * 3 < R:
        return R // 3 - int(H[j])
    a, b, c, e = B
    l = a + t * b // V8
    v = c + ceil_div(t * e, V8)
    if l < 0 or b < 1:
        return -R
    if v > 999 * R // 1000:
        b = b * (999 * R // 1000) // v
        v = 999 * R // 1000
        l = min(l, v)
    p = (3 * R + l) ** 3
    q = (3 * R) ** 3
    f = ceil_div((R - l) * p, q)
    A = deficits8(H[j : j + W8 + 1], f, M)
    D = deficits8(H[j - W8 : j + 1][::-1], 0, M)
    if A is None or D is None:
        return -R
    if b * M <= (R - l) * A[2]:
        return -R
    Z = A[0] + D[0]
    Y = A[1] - D[1]
    d = R - (v if Y >= 0 else l)
    a1 = 3 * M * M * p
    b1 = -3 * M * Z * q
    c1 = d * Y * q
    if 2 * b * a1 + b1 <= 0:
        return -R
    return (a1 * b * b + b1 * b + c1) // (q * 6 * M**2 * b)


def auxiliary8():
    # The last small box for s_4. First bound the transverse radii
    # of s_0, s_1 and s_2, then include their branches as extra supports.
    a = 94 * R // 100
    b = 6 * R // 100
    H = np.maximum.reduce([prior8(), radial8(4, R, b), radial8(4, a, b)])
    for p, q, v in [
        (32, 50, 90),
        (50, 75, 90),
        (75, 96, 90),
        (96, 96, 39),
        (88, 88, 20),
    ]:
        # at x>=.96, ratio .90*.96/2.17>.398; at x>=.88, .3*.88/1.3>.203.
        require(
            test8((p * R // 100, v * R // 100, q * R // 100, v * R // 100), H, 0, 80)
            > 0,
            "prior marks",
        )
    extra = np.maximum.reduce(
        [radial8(2, x, 3 * R // 10) for x in (88 * R // 100, 13 * R // 10)]
        + [ceil_div((90 * abs(I8) - 32 * V8) * R, 100 * V8)]
    )
    j = W8 + V8
    rest = np.r_[
        V8 * extra[j : j + V8 + 1], np.full(V8 - 1, 4 * V8 * R, dtype=np.int64)
    ]
    return radial_test((a, 0, R, b), rest)


def visit8(k, box, node):
    a, b, c, e = box
    if isinstance(node, list) and node[0] in (-3, -4):
        kind, q, left, right = node
        require(type(q) is int, "split value")
        if kind == -3:
            require(a < q < c, "axial range")
            A = (a, b, q, e)
            B = (q, b, c, e)
        else:
            require(b < q < e, "transverse range")
            A = (a, b, c, q)
            B = (a, q, c, e)
        return visit8(k, A, left) + visit8(k, B, right)
    box = clean8(k, box)
    if node == -1:
        require(box is None, "impossible mark")
        return 0
    require(box is not None, "valid mark box")
    if node == -2:
        require(inside8(k, box), "required position")
        return 0
    t, L, M = node
    require(all(type(s) is int for s in (t, L, M)), "test type")
    require(0 <= t <= 40 and M in (30, 62), "angular grid")
    require(L == 0 or (L == 24 and k == 2), "middle step")
    H = envelope8(k, box, L)
    require(test8(box, H, t, M) > 0, "diameter eight comparison")
    return 1


def check_diameter8(data):
    require(len(data) == 3, "three positions")
    counts = []
    for k, node in enumerate(data, 1):
        # For a two-step mark, 3 sqrt(3)/8 is below the grid ceiling.
        box = (-R // 8, 0, R, 2 * R // 3) if k == 2 else (0, 0, R, R // 2)
        counts.append(visit8(k, box, node))
    require(counts == [42, 219, 171], "diameter eight inventory")
    print("position tests", counts, "last box iterations", auxiliary8())


@lru_cache(2048)
def dir5(t):
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


@lru_cache(4096)
def arc5(t, g, high):
    # Circular sectors for the step disk. The upper arc is enclosed
    # by the tangent intersections. The two lower endpoints finish
    # the polygon, unless we only need the maximum support.
    u, v = t
    l, h = g
    L = ceil(16 * (v - u))
    a, b = dir5(u)
    pts = [(h * a * a, h * a * b)]
    for j in range(1, L + 1):
        c, d = dir5(u + (v - u) * j / L)
        m = a * c + b * d
        pts.append((h * a * c / m, h * (b * c + a * d) / (2 * m)))
        a, b = c, d
    pts.append((h * a * a, h * a * b))
    if not high:
        for w in (u, v):
            a, b = dir5(w)
            pts.append((l * a * a, l * a * b))
    return tuple(pts)


@lru_cache(1024)
def axes5(g, p):
    # Coordinates (cosine, sine) for the arm being tested and for
    # the opposite arm, before reflecting the latter horizontally.
    # For the bisector p=0. Otherwise abs(p) encodes the rotation
    # of one arm. The sign selects which arm to test.
    l, h = g
    d, e = dir5(l), dir5(h)
    if p:
        a, b = dir5(Fraction(abs(p) - 1, 20))

        def angle(y):
            u, v = y
            return (1 - 2 * v * v) * a + 2 * u * v * b, 2 * u * v * a - (
                1 - 2 * v * v
            ) * b

        f, j = angle(d), angle(e)
        require(f[1] >= 0 and j[1] >= 0, "turn angle")
        if p > 0:
            return ((a, b),), (f, j)
        require(j[0] > 0, "opposite angle")
        d, e = f, j
        other = ((a, b),)
    else:
        other = (d, e)
    s = 1 + d[0] * e[0] + d[1] * e[1]
    t = ((d[0] + e[0]) / s, (d[1] + e[1]) / s)
    return (d, t, e), other


@lru_cache(7000)
def corners5(t, g, U, opposite):
    # Cartesian coordinates rounded down and squared length rounded up.
    X = []
    Y = []
    Z = []
    S = []
    for x, b in arc5(t, g, opposite):
        for c, d in U:
            y = b * (-c if opposite else c)
            z = b * d
            l = x * R // 1
            v = y * R // 1
            w = z * R // 1
            X.append(l)
            Y.append(v)
            Z.append(w)
            s = (l + 1) ** 2 + (abs(v) + 1) ** 2 + (w + 1) ** 2
            require(s < 2 * R**2, "corner bound")
            S.append(s)
    return np.array([X, Y, Z, S], np.int64)[:, :, None]


@lru_cache(2048)
def directions5(n, m, sign):
    J = np.arange(-60 if sign else 0, 61, dtype=np.int64)
    W = J - n
    U = W * W + 1600 + m * m
    norm = vnorm(U * R**2)
    base = steps8(3, -40 * R, norm)
    return J, W, U, base


def h55(pts, W, U, m):
    # Four-step supports at the outer corners of the marked set.
    x, y, z, s = pts
    D = vnorm(U * s)
    t = -40 * x + W * y + np.maximum(0, W) - m * z
    return steps8(4, np.minimum(t, D), D)


@lru_cache(1800)
def background5(t, g, U, n, m, sign):
    _, w, z, h = directions5(n, m, sign)
    p = corners5(t, g, U, True)
    return np.maximum(h, h55(p, w, z, m).max(axis=0))


@lru_cache(1200)
def slope5(c, sign):
    J = np.arange(-60 if sign else 0, 61, dtype=np.int64)
    i = np.arange(96, dtype=np.int64)
    return i, 1.0 / np.maximum(1, 2 * 40 * 64 + np.outer(J, 2 * (i + c) + 1))


def loss55(H, F, c, sgn):
    # c is the cut in units of 1/64
    i, P = slope5(c, sgn)
    J = np.arange(-60 if sgn else 0, 61, dtype=np.int64)
    ok = (i + c < 0)[None, :] | (J[:, None] >= 0)
    # same support choice for all interpolated corners
    u = (R + H.mean(axis=0))[:, None] * P
    j = np.where(ok, u, np.inf).argmin(axis=0)
    l = J[j]
    v = (H[:, j] + R) * 2560
    require(np.all((l >= 0) | (i + c < 0)), "terminal direction")
    t = 2560 + l * (i + c)
    require(np.all((t > 0) & (t + l > 0)), "support denominators")
    T = ceil_div(v, t)
    S = ceil_div(v, t + l)
    require(np.all((T > 0) & (T <= 2 * R) & (S > 0) & (S <= 2 * R)), "slope domain")
    f = F[:, None]
    A = np.maximum(0, loss(T) + f - R)
    B = np.maximum(0, loss(S) + f - R)
    if c < 0:
        A[:, :-c] = np.maximum(A[:, :-c], f)
        B[:, :-c] = np.maximum(B[:, :-c], f)
    require(np.all(B[:, -1] == 0), "loss tail")
    k = int(np.max(np.where((A + B).max(axis=0) > 0, i + 1, 0)))
    return (A + B).sum(axis=1), ((3 * i + 1) * A + (3 * i + 2) * B).sum(axis=1), k


def poly55(A, E, Y, U, Z, H, K):
    # A,E enclose the scaled mark's axial coordinate and Y,U its
    # transverse coordinate relative to the dividing plane. All four
    # and the tangent Z to the cubic are in units of 1/R.
    # 2 b J = b^2 * Z - 2 b H/(2M) + 2(1-a)*K/(6M^2)
    m = 64
    B = (Y * m).tolist()
    Z = Z.tolist()
    # Multiply by 3 M^2 R^3
    D = (U * m).tolist()
    E = E.tolist()
    A = A.tolist()
    H = H.tolist()
    K = K.tolist()
    q = len(A)
    d = [
        [
            (-3 * D[i] * H[j] + (R - (E[i] if K[j] >= 0 else A[i])) * K[j]) * R
            for j in range(q)
        ]
        for i in range(q)
    ]
    # For each ordered triple symmetrize over the six permutations.
    # Each cubic term occurs twice with coefficient three. The ordered
    # pairs involving the loss integrals occur once each.
    V = [[d[i][j] + d[j][i] for j in range(q)] for i in range(q)]
    for i in range(q):
        for j in range(i, q):
            t = 6 * B[i] * B[j]
            u = 6 * (B[i] * Z[j] + B[j] * Z[i])
            a = V[i][j]
            for k in range(j, q):
                if t * Z[k] + u * B[k] + a + V[i][k] + V[j][k] <= 0:
                    return False
    return True


def side55(P, Q, g, p, n, m, c, full):
    # Check a single sector, or the whole slope domain for a solo test.
    U, V = axes5(g, p)
    sign = full or c < 0
    J, W, D, _ = directions5(n, m, sign)
    pts = corners5(*P, U, False)
    H = np.maximum(h55(pts, W, D, m), background5(*Q, V, n, m, sign))
    x, y, z, _ = pts[:, :, 0]
    # build linear interval coefficients of scaled marked point, scaled by a common factor
    t = 40 * x + n * y + m * z
    l = (t + min(0, n)) // 40
    h = ceil_div(t + 40 + max(0, n) + m, 40)
    d = max(R - 100, int(max(h)))
    A = l * (R - 100) // d
    E = ceil_div(h * (R - 100), d)
    B = y * (R - 100) // d
    Y = B - ceil_div(c * (R - (A if c >= 0 else E)), 64)
    Yu = ceil_div((y + 1) * (R - 100), d) - c * (R - (E if c >= 0 else A)) // 64
    require(np.all((Y > 0) & (A >= 0) & (E < R)), "mark bounds")
    a0 = (int(min(A)) + int(max(E))) // 2

    def tang(t):
        f = (3 * R + t) ** 2
        q = 27 * R**3
        return (
            np.array(
                [R * f * (3 * R + t + 3 * (v - t)) // q for v in A.tolist()], np.int64
            ),
            np.array(
                [
                    ceil_div(f * ((R - t) * (3 * R + t) - 4 * t * (v - t)), q)
                    for v in A.tolist()
                ],
                np.int64,
            ),
        )

    Z, F = tang(a0)
    if max(F) > R:
        Z, F = tang(int(min(A)))
    require(np.all((F >= 0) & (F <= R)), "tangent bounds")
    H0 = H[:, -61:] if full else H
    h0, k0, L = loss55(H0, F, c, sign and not full)
    require(np.all(64 * Y > (R - A) * L), "terminal slopes")
    if full:
        h1, k1, _ = loss55(H[:, 60::-1], F * 0, 0, False)
        h0 = h0 + h1
        k0 = k0 - k1
    # The choice of an upper or lower endpoint in the polynomial
    # accounts for the signs of both integrated terms.
    require(np.all((Yu >= Y) & (E >= A)), "mark intervals")
    return poly55(A, E, Y, Yu, Z, h0, k0)


def test55(B, P):
    # A terminal box of the five-dimensional subdivision.
    k, n, m, c = P
    t, g, u, h, w = B
    if k == -1:
        pts = corners5(t, g, ((1, 0),), True)
        require(
            int(h55(pts, np.array([0]), np.array([1600]), 0).max()) <= 362 * R // 1000,
            "short first branch",
        )
        return True
    if k == -2:
        require(20 * t[1] <= 1 and 20 * u[1] <= 1, "near root")
        return True
    require(k in (0, 1, 2) or 6 <= k <= 15, "direction type")
    require(-14 <= n <= 14 and 0 <= m <= 12 and -24 <= c <= 24, "shear")
    a = (t, g)
    b = (u, h)
    if k == 2 or k >= 6 and k % 2:
        a, b = b, a
    if k in (1, 2):
        require(c == 0, "single sector")
        return side55(a, b, w, 1, n, m, 0, True)
    p = (k - 6) // 2 + 1 if k else 0
    c = c if k else c * 2
    return side55(a, b, w, p, n, m, c, False) and side55(b, a, w, -p, -n, m, -c, False)


def stream55(keys):
    it = iter(keys)

    def visit(B):
        k = next(it)
        if k <= -4:
            i = -4 - k
            require(i in range(5), "split direction")
            a, b = B[i]
            v = (a + b) / 2
            yield from visit(B[:i] + ((a, v),) + B[i + 1 :])
            yield from visit(B[:i] + ((v, b),) + B[i + 1 :])
        else:
            yield B, (k, next(it), next(it), next(it))

    yield from visit(
        (
            (Fraction(1, 32), Fraction(1, 2)),
            (Fraction(27, 32), Fraction(1)),
            *((Fraction(0), Fraction(1)),) * 3,
        )
    )
    require(next(it, None) is None, "end of partition")


def check_two_marks(keys):
    # The first call bounds the negative extent at height five, the
    # second treats two almost-axial marks using a common rectangle.
    require(radial_test(depth_cut=True) == 21, "negative extent")
    near = radial_test((8 * R // 10, 0, R, R // 10))
    # Test the endpoints of the admissible turn range by (4).
    for s in (Fraction(1, 32), Fraction(1, 2)):
        u, v = dir5(s)
        x = u * u * R // 1
        # Use an upper norm bound independently of the rounded projection.
        z = np.array([40 * ceil(u * R)], np.int64)
        require(steps8(4, -40 * x, z)[0] <= 362 * R // 1000, "range of first turn")
    require(27 * 27 * 1000 < 362 * 32 * 64, "range of first length")
    cnt = defaultdict(int)
    for B, P in stream55(keys):
        require(test55(B, P), "two-mark comparison")
        t = P[0]
        cnt[t if t <= 0 else (1 if t <= 2 else 2)] += 1
    require(cnt == {-2: 253, -1: 351, 0: 1119, 1: 3972, 2: 1515}, "two-mark inventory")
    print("two-mark boxes", sum(cnt.values()), "near-axis iterations", near)


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b))


def inner(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def check_upper(vertices, parents=None):
    n = len(vertices)
    require(n in (14, 15) and len(set(vertices)) == n, "vertex count")
    require(
        all(len(v) == 3 and all(type(x) is int for x in v) for v in vertices),
        "integer coordinates",
    )
    total = tuple(map(sum, zip(*vertices)))
    # These are n times the vectors relative to the vertex mean.
    P = [difference(tuple(n * t for t in v), total) for v in vertices]
    volume = 0
    moment = [0, 0, 0]
    corners = set()
    facets = []
    for i, j, k in combinations(range(n), 3):
        a, b, c = P[i], P[j], P[k]
        normal = cross(difference(b, a), difference(c, a))
        val = inner(normal, a)
        delta = [inner(normal, v) - val for v in P]
        if min(delta) < 0 < max(delta):
            continue
        require(val and delta.count(0) == 3, "expected a triangular supporting face")
        corners.update((i, j, k))
        facets.append((i, j, k))
        w = abs(val)
        volume += w
        for t in range(3):
            moment[t] += w * (a[t] + b[t] + c[t])
    require(len(corners) == n and len(facets) == 2 * n - 4 and volume > 0, "hull")
    edges = {pair for face in facets for pair in combinations(face, 2)}
    require(len(edges) == 3 * n - 6, "edges")
    center = tuple(
        Fraction(moment[i] + 4 * volume * total[i], 4 * n * volume) for i in range(3)
    )
    if parents is None:
        require(n == 14 and volume == 216973 * n**3, "six times volume")
        require(
            center == tuple(Fraction(t, 867892) for t in (-26727889, 1583918, 254078)),
            "centroid",
        )
    elif n == 14:
        require(volume == 504911256939 * n**3, "second volume")
    else:
        require(
            volume == 75762752 * n**3
            and center == (Fraction(72029795, 75762752), 0, 0),
            "symmetric example",
        )
        require(
            all((x, -y, -z) in vertices for x, y, z in vertices)
            and vertices[0] == (1100, 0, 0),
            "half-turn",
        )
    # 4*n*volume times the radial vectors based at the solid centroid.
    radii = [difference(tuple(4 * volume * t for t in v), moment) for v in P]
    maxima = []
    for i, d in enumerate(radii):
        slopes = [
            inner(d, difference(v, vertices[i]))
            for j, v in enumerate(vertices)
            if (min(i, j), max(i, j)) in edges
        ]
        require(max(slopes) != 0, "zero maximum slope")
        if max(slopes) < 0:
            maxima.append(i)
    require(maxima == [0], "unstable vertex")
    if parents is not None:
        require(len(parents) == n - 1, "parent count")
        depths = [0]
        for i, j in enumerate(parents, 1):
            require(0 <= j < i and (j, i) in edges, "parent edge")
            require(
                inner(radii[i], difference(vertices[j], vertices[i])) > 0,
                "positive parent slope",
            )
            depths.append(1 + depths[j])
        require(max(depths) == 6, "height of example")
        for i, k in permutations(range(n), 2):
            if depths[i] > depths[k] + 1:
                require(
                    inner(radii[i], difference(vertices[k], vertices[i])) < 0,
                    "shorter path",
                )
    return n


def check_lower(records, short):
    nshort = check_spine(short)
    require(nshort == 3924, "diameter inventory")
    print("short diameter atoms", nshort, "matrices", 2 * nshort)
    by_tree = defaultdict(list)
    for record in records:
        by_tree[record[0]].append(record)
    easy = 0
    count = 0
    tests = 0
    for tree in trees(11):
        p = parent_list(tree)
        key = code(p)
        if geometric_exclusion(p):
            easy += 1
            continue
        group = by_tree.pop(key, [])
        require(group, "missing " + key)
        for record in group:
            tests += verify(p, record) * (1 + record[3])
        require(covers(group), "box coverage " + key)
        count += 1
    require(not by_tree and easy + count == 1842, "tree inventory")
    print(
        "geometric exclusions",
        easy,
        "matrix cases",
        count,
        "records",
        len(records),
        "matrices",
        tests,
    )
    require(easy == 1802 and count == 40 and tests == 227840, "test inventory")
    return 12


def main():
    data = json.loads(lzma.decompress(base64.b85decode(CERTIFICATE)))
    check_heights(data[2])
    check_diameter8(data[3])
    check_two_marks(data[4])
    lo = check_lower(*data[:2])
    hi = check_upper(VERTICES)
    check_upper(SIX, [0, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 5])
    check_upper(SYMMETRIC, [0, 1, 2, 3, 4, 5, 5, 0, 8, 9, 10, 11, 12, 12])
    print(json.dumps({"interval": [str(lo), str(hi)]}))


VERTICES = [
    (89, 7, 1),
    (35, 64, 0),
    (1, 78, 0),
    (-28, 79, 0),
    (-58, 66, 1),
    (-72, 55, -2),
    (-84, 36, 2),
    (-90, -20, -2),
    (-83, -40, 2),
    (-68, -59, -1),
    (-42, -75, 1),
    (-15, -79, 1),
    (21, -72, 1),
    (51, -51, 1),
]

SIX = [
    (24000, 0, 0),
    (15297, 11526, -6),
    (8556, 15289, -20),
    (1970, 16088, -40),
    (-3881, 14518, -63),
    (-8349, 11172, 94),
    (-10856, 7566, -100),
    (15285, -11529, 12),
    (8346, -15304, -2),
    (1648, -15987, -23),
    (-4297, -14178, -63),
    (-8679, -10574, 95),
    (-11097, -6315, -128),
    (-11135, 5278, 127),
]

SYMMETRIC = [
    (1100, 0, 0),
    (708, 521, 0),
    (403, 694, -1),
    (106, 734, 0),
    (-159, 668, -4),
    (-363, 524, 7),
    (-498, 270, 9),
    (-483, 360, -7),
    (708, -521, 0),
    (403, -694, 1),
    (106, -734, 0),
    (-159, -668, 4),
    (-363, -524, -7),
    (-498, -270, -9),
    (-483, -360, 7),
]

# Compressed JSON with integer certificates. No solver code is embedded.
CERTIFICATE = (
    b"{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;#v~#{#^hq=mdrsG8*B&qiPQ$8OwXESm1{D&U^`IJE)ZJe9|1^zQoV@Id{&mlE5j;tR1mI"
    b"xMsUryo7H?PWCVoR)ta<(K*4Fa#$2Mf*u_5wHI+d)n_QBOoKhnN@wI96K4Z-$1B^I7AqiT;oa@$6F_2}%Nb0&!R4Z(X7v*y;_$S<"
    b"Y{5+qr4(C>osYonu*{FAHP685^dXRPfNn}mJn+m+=FYA(DXUD}-0w*jr*F2uE7IuJ+3xHXy#qn8T=UvXG*G4@FjkaLoSz|cP!~rI"
    b"Vc@3F@Vro-qSTH&)dQgi^hP~RxD1XaK}(-gsBj6`s3Oj$_7LIw!=0;i0H3k_JvtLPOnN;%KI-U}*X|j@M@?JX-v-U&WoTI-KmGU4"
    b"j-B}}oM(_46t^Pd1UqnNUvz7w){MIhfl=c%8>>kiZ%e^OUCg`?_9F0tvOHsjWF+tX(j{Ztw0lEN;|s+ZY$_O2^%i_(iUiMxenJNA"
    b"SW$-vQL*sE_tB}+ffAeyBJ_6S98&gsd;Uun0dpTl1=D3j^DyD)@Ir3=4qCbqTy%&=?fgtr2JFC73B!gInmF2?OdW(4ODcE1Vk#4n"
    b"-rl{2IZg@Lli!n08E;}nF-SAe7a6N<x#-{8gc%08Acm})-SBr3Ay|VqQBR!v>(LfL|70}@cp)U^%{8L?0Q9a_^7$vZHpP6X7EHP<"
    b"r#WEMS3*=yT@SydaWNXerF_B9Zzk28nAfMz*kls3Wl~V^w$_j0{Nnzwn6u^__ynC_RB<Y&$t)yzX{(QN7Xmy%!$17&TH{N}g!@cL"
    b"3~`El0s3rS;**j^A3Ndb(y<GAedIDn&ZADaX7GdBHLg#y+DC@m6&75G82jY*(d`9S)1)&Ip-a7vb!RUom((rinWffF#9XUSr-qv8"
    b"C6(bGPaF6%A6M=-a@+G(ktw)$C&dR-mVnrJ<GwOIZaY}P*3D3AM-SF#<5XzY?4^Xk#ssG|+%Lw<he#dWhPtWPR+)4kQ0g}-a;4#N"
    b"o&O?jP?NE4zcfOiFtc!p0R0Qws$rFOi}lPXSxy!KS@AT%#qPYMIW$zt6K=r=o<AK<nW{ig=IrL6KjOr8&wG~-k{BOWWqQ{|$HuN?"
    b"`2ymfX%2_``ElLVLEKX4C*5vkj2O-mE}+Ug9y$dnJ<|%(BnL^Mg_-eo#*xsX&6U#ly2aBHN$$bCI!_z@UNjdHVQkiNsmPp6-KHLK"
    b"Te74gslR<rTN>Oiy^PbF(7+m_t26x{V7)96W!z3J)u|dYzXA83+4EGdnPM!}ZnLlq1s<y<@Ixo+ZmI^AQUXKKZR5<$SzHI5mc$sf"
    b"{Y8YcB|%q)*0JOEsU>J&@$YM@jVOAnXz*?G-}mPC7|W)vhD)*JlU>m&xU>?4M&in5u)ShdcC`v?H-~7slvFkIN3Pk&%Rxg5ev-@N"
    b"9H9$m+0*9KtX~vmOWXF#2-{@mux=yLIN0daul_!+17)X0Tw4A&z+LpxF4QvG0`p|dl;<W51=!BXnbMD))BeflK>h6TQJvdQ3T(%n"
    b"-{tLBS@$#gm((=iwoRfV6~W^i?r99$D(+R$CK2rF>vlsWw~0R<f3lK+@<1SCCw-73C3v{QJeUze5#CZaxDVS?kf5ri?1PVAtOojZ"
    b"q|~3%4@U`-?tF%R9t`Q?arYNf+YC}xG3&?G#?`ZgZ%0>?yIkndks_1H>hpim)d+ZL7#+;IJG6(zx{~Y^(-iG&_C8<9smgw`^DVhA"
    b"rl}OVDZ2XqaoH?Q#FP4-hkrF+qwcCT+RDttF${Ov5uel4ocy8xXNHL)^#KFaRhv&QQmH*ERpf?CE-Kn1@Iiwr2VB-b+yW8%!O-9Q"
    b"P*09-1)6Awt^0kgW3pDF<h9$WF}}9Rnz$!|k%?W*GU{h;#en1JdyU`NFq+>~a~ncvC+X10zR)dF>=RUuPN2shSZM(dE8$f`rgS@J"
    b"9t<8C=kfk~4eTXt`u&USC>-srkTLfZny#&KnA~J2NlN<|`mG6P`&l6z_6zI7gmxF+XkP-`y5y(f(AYM~TQfUn&+<ezNp-vu9JOt+"
    b"9>!|yUmr&6VzFr^4^Jdj?b=}0?tkZV^2tP1w#Z<IdG0OO`iDopJGB7mUe`Puxg+LfDp#l(it^aa=mR&z3NS_sW{%fH)Qd&3VlF=n"
    b"A>EXXtU_+&Jx0)t3vXUI31hMrT~40a^8Ke4Ty4%E;R6qfV0IJjMa$X)1%E$l`rtF;O^8-=m1>g<rl@{vX1(k8zsHqb&I~USrPx{9"
    b"-fs^M;^$j|8@;DzWge?T{zy_J*oJi?22+@B+F?AgiTsI9Hf&~3ywarj^AhEdK>xI|fF}3O>Jedhq!zpT=&sU|A2t~SzTcx9*Vg66"
    b"K$^}0Q_lMY{67|*iz!0N@E35v$xYp;<c@VUWNN9H=#(qpy^Pjh|KG$S9s#LdW$9N}$q<0vg>)0g0q0_$*Fl_~{-SRL5641z`T}Zj"
    b"M?6R%QWnCG5?b8y-A*P}$nqhOmDgTgM_tZX*vDIAQr8c@hhtV9a_T;{RdR}a-)>a2${xg;QA`I$s?m$C2zFscse&m}>^Gv-j0R+i"
    b"Mj-lFt7~oi?~fv>VVTVBzO5D%Ssyy_Ehu@PP99^Q*1NOEfWMjN;lU-v7Rku4NF_yNwN4*MJh+!D=Y89BAa(AY7x+q(IEvfDnYn&C"
    b"Gh^sm?IZ2Au^=!D5`xB3+!ExV_!_S35#!SE)Ym{J56Hh5s>rYpwlkd6Apq62`9Y_D5nDZrKJPeFLi6#;U`~Q;*O*Uu5w!!&pdM}J"
    b"YVKe%AWubpS)Onm*uZuI$9I78>#o{_igw3hwlTYIy%OSt+vB{DBJYv7GEjw`#7Z!E%uzrp?|1vS&90W;u^N7%=}jkKK#_0n*`=i3"
    b"5wKouEi7<z@#)F#VSyd}+nUB9|2Je_^0`KwY1exZ5EEhq*p_;|8#12*65AyDgQF0nFUig@w#4yg@S5>;I8&W@VIlr5U=oUF)l#Q#"
    b"rp(2GF_0tYp2RWC;y7uPggzglf7yR=oc=~1_kgn=l1Z5$L2iT>x3Du%IG}~QX<q%fHd2BpdwbQo*>#Ty)2V!ZiZ@eaE^M!VK&u%>"
    b"=UZKweV@fpL{(Vt-gEB~VFXy-?skV+0S??u5O1#+ql23~9GQ-4_b{_(ZWMtLc1JekYbqdK`|WV*L4<iTiPtqtCqMVu_;cxD^h8J*"
    b"h*yb$Kns(06ko%Iy>+Us-D=`=^W~6}dg!nvJ~SLyFgj*{3L0(#WHN;4qhMfZwk(M{T{cbZ9hM~|2~H(1NN>TYFSkHv`sWtn8Z3|v"
    b"D1iiD`>fvHTFa3%e;;E?sY5u9Y*@TQK`{SJ%=aRjhTz%O8ZU=0%w47@FKDL-mXtqNYVcB;ro}<Ew({zhS^f?P#z&BG3bP3EsaVzH"
    b"<fE>pv&kd8e6whf6}4ZL<&!v+oa{-IptOM(56er~-V>m#<jnJLB9ePU3wl!5CAF^kjJd+OM%65iOmd}50jFAmth@ggCessJ`DW-p"
    b"L!P_V-rPZid7z=Pq3|5&x8Dp-Kd?bUx1hs46N(!<K9Z7N4}yBh5EijOa@KY4XrcsX=6w8LMSi_3PZ6x!ko`>v66IY?`j=Ky5DAv`"
    b"nF0_}E0Fm*P+9Vk9ZhYHGD>Hsmg+u%g|Zm1gS+s*DJUj~KuL{5_Vof<r@7{Mqnk=)#)If$ldm$Qiq^DIECbwA{Z}tq?6t)dc1Bsx"
    b"u{pr`qLn=7hA3i(D{-5P3Lt6df=erkuQW?Aa`bRV<*#yf3%ZU&Ir}6Ed<rI(f%(f{cp)X`@woaA4^HjFDazw|z@3=0{7m-=;XpQx"
    b"i@tNM4Sm~Q&WQ#)T7a|@w0$m6$^7jd2eU;-C_*PRvD*`^9m<Kq{wE<B`nCoJ9DY6Mo<XwY<2R)*pmUrisQnZCC^;?{n+69?GZ<xU"
    b"cCNmyq}+b!LB(unCz_>YG@W^LQA9CJ95)^HbN-Vy3{km;Du(iN0cGpRe8w$_uL_X#F_KzQ1jx4{rV2I&NqPSP;Y#c_i^Y#sIxrMD"
    b"qrO$QPK4iC*tpZ|%J9=rv9Iw&75!ljHy&izEx4a>K%@tqwFOZnx*M=)#v5QG{-gsJvug71oie>zyyOOfXCbAGaVPbXE$AM?25_Th"
    b"d=lrz24SvmO?@m|6Ib$grv;U#KeK+K1}|bxNsR`SqD)S+>*WeHA?kc@-VI&Ad9PogHyF-xf4XziibLD;!3Nv<8~)06qI}6ed}H-k"
    b"J+WAT?CNY=1NZ)OF{PaPFRgeUNxmxL9M2Uk3DiUr9hiGiHEeIXD{7ewp8#~uF67o$Wlxz9Nw<0S)A=pCtg>GR%%w0wEj(eiZIcK;"
    b"Eq9&QswpZy3d_jS>6aMmK)Wvh8_TFwHcGBrTp&NIde8Yi2pG&jd9FC_n1M{>23a=|oK;*EZ$S;IY3mzVr&F)y5(x5)NqCVEjwPP@"
    b"5bT0=QNAm(=%*UHRYEsjQZ9Eb)eKdWNwx#;dt$=jyykxJQx8f6<mq?qpf$}9#@yBnfjr3*E$Fdad6S(bobGOn458{OhAXi9H@Vvg"
    b"#iav9v$_?vetEZx93T^~MJUT6RnzY+zjEabxv0~{oAxLCwVRro6w!<oD}#{YUW|V?C~Tubn=R^}+gOrltGho7!&C}G1(t)+rS!2T"
    b"9hNM$187r%&|9yLL(y0shdE33(l#jAjxq-8|87SV(|C(ef|jI+ymJfLQTFN`#@QIQZ=Z#m#s&z+i{4taU^du5H1mcW55M9DvZ3IC"
    b"bcJrpHW;w4$FI+-MpY5~KA?Yc+N5KG<_|W~bX}|on8<Kgz1Rt$rIzkT=_RnsBw-lR7xpWgn6g+8gp`g)(%A_b{f&c<@Dcb&y7SU7"
    b"DdFC(DeysWw+ioP#*k=#GBgWCP0QaPW$Uxlkb=W#BEs|FOr0b|m=Zz$!w2yKw~5(3zo%e-@0yQ5fCl!UVBYB>%~q!QP)rC@>*Fsq"
    b"h~P}>YPr)s^nb>0!U$!(vl1*E(RBa+_*lJhw?aZ$NY~s)Z(gPLopA^KA>VO+^*pEKIAm8E%>$`6MAkz`<#;Qc2%1>(XIG)Axo-a("
    b"N?lsv*$+c2yba>APz1EydbRLCoe2TjhT>t%wc8AQq!o?05V@{e@V*hpmOfQ<Ts>w^v{|btirVx|^66zW;u?b>uZWtKY5>u`1meCT"
    b"j9&d0)KvnQw7rB0PP7f9&`K@)8gHr*T=}5!>ybD|bBN=-ex+T+s{(bMf!G`%gPY@W%7w)z=r7JTLCRBJ6H78`W@u0Mu8@B_v%S_f"
    b"7toy62=6uf*@?R827ED2AWG^nR&Q5onNr5-nputkJ@<QpQY}z)La8OGZeNpA%0CoXwN3H!nU3roo2$pZ%TVX3nS|9qpAvpk#rL6Q"
    b"W^jv#i(CJZaJc`*ggwW{wx%&`|Idy1Gp0S?FwfE%cu$Mqm|8Q(!)x)ZP`57wdQiCG^s}r48<izQE^R+GFv$$?{DTt2l`SuT+UW+E"
    b"Y;HPSIkLB{9thmqO`O729|ZYl8h@*AJsbfE<7{In{jxs$K=O~7n$}|TFUZlk##R7ea75PaKem(%h;x~*YP2na1J!{YQV4dQIGvA+"
    b"-QGcEx;_;Ghb21;vmvHY?il6C5irg$CU`l^uB$KxctcXRAYUP1XM_i|fd+x>Ragze4%f01P7VXs(<G#vLLWx_ykQdE$jok|frh-A"
    b">v7kUkQV%~nNsc=|0^X+Es)~jv{rKU^7eHDP<h*CG2di{4eF@x&+5In4tef|==IhJf>*7Tt!Cnq#rga$3aISm1dbCgY{6cOlnch<"
    b"ovD(T7lZeh0?cKQyKRgcW-esH7WGQE|FO>rlJ6!n#?RfC<l>u3#aGGaE=A-}h)4F!XqM-rVCYPezi$6ia=nFC<AO3}irdKXtAh$G"
    b")5;>ik;+8jA=)o5Qs%6Xd1`7EuT?j|2aflfT(btWPqUY4_WfssZ#6kraPGK%=f7j)&dh<hE!GR(kV*Avk4actJ{l1hb$R;~K3`G_"
    b"Tw=+Xvn+izn6bgn207Be6GkpuZO<PxjD99A8>G`<`E=Sh(tJ`K(>lbfn?wjo+5krhsnE@=XhoS{mVDHn;_f#zX-wpETS}wSbm(4I"
    b"UnKWnTSAIpctN2xb5BfFZ<iT)QWEVEL>ljsy`~oLg_rHN;X@u40msaPu#5&MMeEsnm)73fT#5)7PX(rT1CXGExh@ODuzqeKXfXn~"
    b"`kf#K<Z%0iiZV2&h4yN62%C~=uka;LxkiF(*Fpt)GpdbxYh{3}K8o)}Xmbr?=nX(|xG#Z{6!aAm>-8ow^|^kW^Uyvwz|d83?jRkl"
    b"y*#*IVJDKtB|MbfuQc&Nj05}^9<%f(Fw0iOcIZM5KR3h_Y!X#R2=>{<b;Hu&U6LDNTw?s9-DZ7VF^p-2vm{)W56J=XiC{{a2*l;5"
    b")tN#(WEzJu1C*tSNOerZTmNXwFB-8csWpXYY+7Osai5E0-1!9a1Wm?`06eD6QA%OXF#>BoD)SAs{F9HAFC3eN+Tk_g&SqHr-=p?@"
    b"o@Xywv|IYb>#H^0)b|$Zr~`bJFY<B%$Jq*G)!ip&w&^=um%*C(zVH`-1wp3++I9ajzGoKn=9ft^Tmc6<w>D~W*U*1jdFI58()R?&"
    b"6r`jw6uaccD<<?|>EVGTMI&l^MwNMK&jBGO1HuQpZ<bs_U7G)BTrRzfB)vv72V~J9?-UtQWgzO@b#yR{iV6az_q4`mb9xB^RVWh-"
    b"K){KA<xet&@(!gXI!;Y5_&zLNZX&=0T4Rpwow-2gCE9F{Qk*FOS`0I0Wj!dOa;c&%*e@W+r*lPYwLHod3JyqU`Tt1%mIC!+6gh7q"
    b"l89-SP~yH##uzGvvDz5B0HPZgg|(iP8~X|YXd9)2+uT%FEIQOl+iapJA3BmO1Bs~R-G)rYq2_W}mJ)>SF!enKC&Y}dA+lO}-xME%"
    b"kf3!VKnF`1K)?1(<FH>sM_hu;Q`nAsB>`Le9JiX+IdL-|)?0S9NbIl0?%)8N*JR9Om@4ux>Vk?`o##Wmp5$kXxjCI0tfIaroj1%Y"
    b"*yW=J4dP~Q?kiLMtBsAyd*Q#9G`PW4)*D@HfHy&2u<fO8#+((kAl=fY<ku(y$^7qq$d8E$@<f(?hb8=$)8uTGEK&DE`aWj5;jljn"
    b"9{vezndXNuK*E5@ajaGy==dBN3i%~V?oIZBGIzK;B8XUph<Z1g0!q_H%?6639++gx_2i4SkdGl6(?$h1?tN@se}Z=P!)6f@KtajO"
    b"!2=6D3;K|nKPPR06hD3BfTKTrtnMW5gJ-itIh)9P+7K~KEt}267_}^kTb>p_y4J=%a;}9Ezz#j)n}8o#;M95hD4PsGO*Yh}w_vc5"
    b"-|t+hUd9Hex=>ndQs#9gj}B<>`>db3hb=h>cX*K6%Rtx^yE-q$4^6T%iU!%JrQL&DD~BW!pd_K1k~(QOStzErHgf+b7$2kDVSl&z"
    b"9s^*Ctn^ASefD7(Fk8DaHA?P=c~kPpf+rs5kNOxJt@W0O@f-Biw8Azpt#B8kI)*}FQW1B*3ZMwGRz_a4mP3`x+>ETF{*!gjkpQrm"
    b"?k8;YEFQWp`u|jaU_8m{5%n;*h6d2UQ=?Oxj(oD0*9xX8LBk0{&E#x5Yy%vz`LPR;EIyk!p%iI8z3^@SRO(6bTgY{LiiLEP6te_0"
    b"GN}hVuDo=_c5QTsPUc@Jt1VVJ!g;E2U03ne6D6JKZW&cQ`<Eq|e%wkt%VEYW2zK*mCR0`?_fx_*ya3H$B+Les4Ws@gdxBs-OnRq2"
    b"ape1`Hd(vx26epyG+G)FzT!~^C1H@KMnEd!*PVM_uOAgqo1F@Vh-QRr&aw3}ok-bYq5qAO>EYG1k|U2}ft8u$7KPl~X9^D!Pxz}-"
    b"h+~O?=kRRg&*jSF08zddh!bD=hN@QQf*+Yn4FziC6Jg+<QV|eK0$?uKN0e~Jn{{yTb4a1@xX(^>7?j+;n3$_zwyuu}q}W7?9Ff&|"
    b"c%Y0sTkbLp>lb9?xUfNvnMSSg*_H~hpXENeXt)?6!^tnPhmYl8A3z9hT6+3<4h+#}3dsh^ga-KlGm-kc-p?l9NrO2j_!_y`o8HPm"
    b"Gv$vP%*lFX*`|J~dEuuJI~pqko$>VF@ZwNcURv)I%3`>+)~yz57^b$5o`0rT5%cpo=rNk;nSJ>i+OAr~1}ORAMPL_F>9)4MyQ~JZ"
    b"vmiLjd9jf(pWwd2lfuSh`bXNnJtIB1xW=<pAHRKuwQzEZOAGy%K~2xjalZ?Y_>le;SBVsy9Z&)?mzh=d;*M5ATyEV*tk_&x>33kO"
    b"v7kfkhyKzvLsOWxG>;19b_+<8KBZEF0zm-bPPhBjZV9TX(ydIl>+IsIzEw{S$jFWOiTnk})zBr9+0jI<zuf-is%-ds79R6rsb6bC"
    b"XGJ*@f6MI}h<lP=%@KeeAP(F%Niq|GC(?Cr_d%YUe7^*!79V3dbsRcnZmi+)h76PY*C{25EQk`yv4k{m^Z2OcR!-XBdm!RW=hyRK"
    b">2QgQ#qheV1_3Z+Dsu&Q7o%siM*Y&DR-V%j#NY>+_T>`u6Pu*9ZC#>i`w?}sQgN=v!|cf5KnyB>$?#i^9r;M>vjyEPCH{LtLdJkF"
    b"IEbU_%md5f*M-mAf=L@*4oHZGNOmm&+rh?1FQ0<7V?aWGwlefR8D<Y6Nw{~ZCwCUUhnzfXMhnVPxV+j$VP*141$k*W_086c=^YT!"
    b"7Q)}Bn3)@DG9VDBn!8Y!ZvhuuEe%9sD~~G~M*{)9)vG_aPW#>&i3^M2bt5i(c|lLLd_9{k`e||?<#rjkbk(2xKBR%ss{fHJ->mC<"
    b"7^X~AOpJtOT@zvA__S=#_MgZ!IX4~~`KN2Lpd_|gV#G094t{+$q4nB1I8G<Hc(1bx6XLz5;E$%OjS0&Vd-^0UHT!F?wozI+<0!0i"
    b"pQuDnqI7TIh(gdexb3F~3UE7b%+_Oip9|_j?~QerRE+?e`k9K%Z&h(3MsUPD1AP_&`b1idLaPoW<AU})8)OE)$`c+|at~o3Re<6<"
    b"<OijxPjr=MrgX}S^#(uZ63dJ}Pf&nHn%2;#m(bbLkF4=na)C+#mfSPjCXi8l(rMAX7r4O-Xjwbpf6eZeh)fe2A0oAnql@~AVX;<&"
    b"1;XIUhwLPO9sY{;Uk>sE)Z9%%^J?d)F9KXh&;cP<CcEG9A@sIPNsrLk-WJd%itj10%seyDbE&J9YT1~(9S0mXY+xxr=*M}{=(?|R"
    b"$dYhgo<{=={9fA7R=E-?-fR|$)O=M~Jkm?0dRU~&nJ3P580N@AAfcXdfn#+<{3rI*op2S==e8%E#*^ex$XXA~<U`Iea{wI=3>n(4"
    b"{gZcFnQkn1of<2&YXa)&Q1tE=iwuUaMN)ESjV_cv$XDwdF<k-SvI(O>K?4OW2&hS2<75Kpo9eKK%%d8T5>Jc}h~4i`TdOztVv>>1"
    b"DakC&<;Z)4*bo>obBaSASZz6xY-Te<Ob|)N5;HVl0_E&jIdoE%Ri9csEa4QGcDwH7?c0(2Xr~X?MKHxt)nH;p+r7M0#=$Jk2`PY?"
    b"=L`W2r?jqpm6~(nRDZJVHFY2pF#diV27u-%xChr)PAwnP(t}Kae*L=_(OR=g8@Y~VaRwIIuzI?Gnn*Mn=`=460%bLwC$V2%|IzX9"
    b"8`II`td>5PyE}p<)zk|JufCO?hhoh6SX?u{nkiV5GJ2A2J~O^EYs1eDjucks=COd!k7}Y5^G@8x!wp|XECA*l$Q)Yw;<DHv8ZmT$"
    b"!Z4__M^M1(6*3;7vR)!_=pzo;K6}9<|9jxVFWM?x=n_RNZf`IT8KNm?*LmH5lipnzYT%P7ZN^A-MYCtNeD$t$F2ewLt>p4N%oL%2"
    b"H3z;l#gs@+vm>Ib)_dtTC&7m70hSk5L+ekw=n>JfL#=+ARvxrMb7}*PNNC$ugVKRKzGW%t5sKq8rg(h*q)#tZp9NUW+qre>LsYp`"
    b"!cM}srniEbZpfT$NuOyPdCH7Q-Qre%AO_^m0|c#xr3EAa5*gCfE&AJCtTY&buu8in;7XhQv>(IyK}+R8Wq_adJB5!O2rT)Og^J&z"
    b"SSym*y_1|`K+xwa*FwiqVehGZVTlv`8>rBbBM)E~WpAi#2~&%rp0MN&uz|OP2{AWj!=uz-i2(q=hTjL97%~bQt;2_D?Noz_hTPMX"
    b"`<V6Tb#y<5(+`}z79MlqvP=nP1v0EUqUJJKuYdb|i-9yGf1Z%~Ku$80_`UpAB!0?L^3FixFLvh!SFRouj8LrV!L8SgrGUB=U}+AT"
    b"QpPg`2i=4_LLcqon>|S>M%21&Y~WV)$qolBO*hv&FRHc__9gG~9_bKr=SVo0!&908FEB|~Git0Z4l$aXXMd6uvk@RCIkLYa;Vw-s"
    b"mi(UU_w>{1r+ea?V`kA(?jhD4wNtX`22H#{H>Y5Fp9oOq?<QI4zbi)y+XZOjpincRHpina0>uhu=r6($<6>RG7fN})@Y>jI6+SlE"
    b"QpM~))_*T})&YPL%0y9)?wuk&xikeZ*-o1-$-9RKd!r}%Zdz9QW`l5eJ2)(&OCUrI%}9YnR0DMCWm7i51n8&fs(giJbs5wl6Ma1p"
    b"6*kqHAo^5W;vL{7mzTWrY~6ShS@*Xg*!a(Mz+w!~IBq+_vDf*8x@K1>4Hr51O{TL1hJ-rHnn^=rj#w)qi-e~J_rBerZl_x=N5452"
    b"qu1&|STj<U8XSTJ1350LM?wu3wcJIX0^y>4wxISSq)P?D9>R3jS91;CQc#;8VXXA{b!ntr*Ft2*h~-Mxf>c<`VGN6?__!^qRy{Z3"
    b"2BD%N{Tw-hxmecT3lIOkL!^A_hQw(qS%#kB<$2JxE*)*9O~LmikAtoEJDF;@F1%aTU1@Cv*Q;e@;+oPz3P!nJ;EEY=(##F+$RyLU"
    b"C@W8@t*Q@_>Ie|0sqyasQ~rKVe;%hXlESZ}0tT)!mMDFaUP?z?Hu+WhJYYVT$r9lZA?70s$bUjQwRCtSD;n{eR5{cj($;~}T~}VV"
    b"lJgcaOoWS$Mx{nhu_V%`qDDa98xk+?=vFI^U&Nq?1Lv3^;TUj1-X&nI2zS~Ebere(BLrFaeA7!&n}s=DytZ3{0i^W;9uAJeVH1&g"
    b"apT4(o3Ta2`I3^{WvRjN`eR2|8AMF*Oxi-!d35TQ?40_ew2`N=m}P2C1P9H%W7#&?N*WGgHFMQ{{@wA5&4gSo%41uM`GnL=ClD~R"
    b"8Z~M)P7@7_!1myV3+JAf&Il5ZO{I`@%z#s%Atx%amZ(`3jNR1v=2S0gTV!EIb8>0wPm{C00R9k?z_A(QtV4TbYPT$iO)BOrgQ)%U"
    b"p0S%R`Ce*frDkC<1iLuW*RLjTJ6fm~pIL#rZc>V(ui%V<fgxS%Mj~>yN%u>@R$12ChZ{&Zru}Cxn2(-|7pL0mY<76RNnpJv>;nxm"
    b"Y<jT#1V#xsY$*Bg)cMONnmiOz)az!V`W3W^=>^a%-`{SP!$qA|t1Ex)Z<-BeqJy5rPzkK&IqIz%5ivjFPm-ZH#)$A>WL+i%k^{eJ"
    b"i*5K1+{1LrL=fxiC<cF-S`6NdoPmdX!aPLSZlA&u&Mv3x>Y}5}!3-ap@VJhMyz2Qv3`6x5pF$X1sbL>F;P!d@vA(d~^p;daJtDCm"
    b"5V;1+=R^pcI8>&-q^JfP6bV$x2E?pZd=C%PQiIe!lLurfH=zSx78R1XK&vxzgMOFlAQU}LjkE>C(Y#$P3w&2{Su5CfJQ^WRFc&cS"
    b"?84|g2gPnAySM3nWraem%@bxLHGPlmd|c!m!R$tb)?pX9!>`e{^3kZD(y+dPPAS6YvkG|JH_NSI_%)!h#ZE+TneFyo5s3Yk1udcJ"
    b"GMhJ>lQ317K;EuM+~#WAK!PjqzxuFL*(<}xXVq_oi7OGeEq{n|P0pWI_6-U?OTl+zljdaf7bPR08UP-4@aEZYw}+O$HhIkjq<y<I"
    b"1>$3O<(b#>F@-isXb>CuQM8BLkJKOwYlg`Y11XXD<3Rf#5hnv!@O3miFu;JfnSk0rM|T2}8`Gn7k}^(6XjbVp&T?M#=i_|qWoN|?"
    b"{ay^!ki}WK-A<HoMpxq;VEw)P>@_?<-aR&f4WaCWS+5TFlw~fbgx1d05kp7YD9w<-vPyrrDVqhUqdmVSnED8WQgAH6?I>J%eosgw"
    b"Q|ZE8+3SK{d7wP5sLj{7m1ON&elVELRX_v9@GqM!B4X!LE*p<B5$CcOK1M|hxbtO38V<ua)dqX1u95fK_V6~uXMn^nO`fg}XDaIS"
    b"|KTAV6kPJLCf^wo80}%O#Kv8zoDSc--SMO(V;%$j?rT=$-pd4F-TKUguhL^Ieb=SLBDbdk8I-UxAwDQEvRd$o@FH4%cSzKn;`4{3"
    b"7g0-oj9Vu-A9__kcef=1*jZd=ojU<BD^NZ~RHvED2Zwn9ec~tVl+SdZvaA7<s3aGv0z9#5b=r9VGA{M}I%!j5v1Dkkr)3?ZMnLLz"
    b"48)<6oTWB59`cPLiw>z99X&F|*vUl)5WEgse8N#bazs;;RUE2qGuesr`R#*5fZZf2D+3vY;~l@(@FOlAl6>Q+Wfi9N_&fUjJ5&lA"
    b"g}OXZi)5{W0&QI+!4}Ail$N`bW&UN})rX%PMHi2fkCL`SE(_FST3nih{vniz=ezGXxIc}bMWL&D1*@Ow*X*ksCe#Jn@n=n->8S~w"
    b"Aii27uWIf=6o&eq(}DKu&P(sP_Tkua*ul}i#O&9tid)^pq~kowlDO62$r@1rdrL#kC!_8lWHqp+m)ZeX*<IVBAY{R)N%zS_1s5V;"
    b"LwnX^v%7)3l-nI;yy6Mq6APkzNjq89zzQzUfle#yq5&GH!T>!5`NXCuv}GEz=>4Z6Bqzfr;(2L}pMoKe+5N8`$=k+AjL>M&*z(Uz"
    b"3~TOXKJi6ae`d~0;VMHA4#Wn~^)+-ZBcYVv7^fLh0Jb>LN~QD&&aAn*9xkXjc5(gSXxwWvjU+a!#a!_L#QCZu$g{Nrd9(}T`&PZH"
    b"^wT&*0FAcuZg-xnw~O)o5PV=$A5XOZw>YRRwS~#zl;wh0(s^8Tw3wdtx>2V?b6A0m-{A~l56~~7hPTsczcZu&u6htbqNzLjTWti#"
    b"6+-jypDTTjCNvJZ0R<J93XcUG$;hWd<jscT0JEjdvrDtji(m_O*m#}UDwQ~&NS@AC5S;^=9cm2AptDt)E0Y}vW6~7nnNM|*k-npD"
    b"JBTMB>tL;U{TelY#B9V+BgkL-%?R1G8<LQ>UHf8Jjc~)e5$L*f<HVx5MBXE;MwuI3bkn7)F=DPNdZUe$9NQT%nl$f|=bx!xXk9sZ"
    b"()m73j^Deg(scR8cf{9@h6D;Z{xS0j%y{m^hBGeoQk&%cBCR!Jd}TD##K`+44=)eaibCd^B-3plG-%YMjp<BQZ?B_B?u{R~D$%wF"
    b")U5>;MJ}nyXb1HQQH>tR%@s0&XKiw=VOxEdihBbUnisx@;->AFX;;$J1vL_9AItgZZ~twa^x7WEa8QtOzY%GoJl^JCSxJ?lz^Z%5"
    b"@m_(CzHEy&mS|bvXElV*WDFEUPGud~384Net^XvS<%cs*`}q8ZeENV5;fuj*@Xywl4JBD$#fR@B7F&+odE#MTv4xEc;!kvWKzQ(T"
    b"=$~u?+Vi_t@Gq00-r7T>qwO}=LqmJY%8X5MQ=e2+3w0fpL$y+xcT78tA$U}-+vd!W&V{l$*sO9KM$#1&<j|=yMTo;)5B&6e6~*uv"
    b"j_K|Zs=FWpPTVb`0Pii{@IiQTuEKP56)Wl-O7My{j_e|Vt?C$NoWwo~R0YsW)E&Jk)&=S6jVCvBpBW3mpsSx}xAdpE?Vk_;=&EYi"
    b"u_rVVvHM0{`V(Js`<gh?lM?jN*35$kmlUA*@XCy;t8sJ$SXaD^#>R+l5K^%^Q&o^xkS@4fYsU-_5}as4iYD{#srBfG3ZBwBGaK0F"
    b"TfBwQZMpoC8$&jsTg#stnKG|3MD?dDA7X{E3nvS;3%6qhIb^B+qRuT9L=LW_c$Phz%o`SRHigkdB`DgZ`d&f3oz+vf!tweCjaffK"
    b"G=i?jV%3b4L`n`C_+=P;>D$k~N^8NG*l|ss0A3cVV=xu9+!J37ex@i4dXzk;mras0abwpW!j{_)k%m>B$Lo%~jGnNM_-ciNJ^V+5"
    b"=)h$T+OX5iXlBu<H6%wF^<y+BLSiQBwk?En4Ey;(zGlM<3eh<}`mobm1EgD~@b}qx^E9Rb>0}W!P}*!@B+kOwx3K-nju*LFqQQyp"
    b"Hn$6>e2SwwbG_AdIecd@6o)1j;5xC!8|5+NM!GRcXuB>|x`?a#PNjWBfblAIc+08zqkmRCce9OS#PDwkHxM+vDxteV#LRTCHiw4M"
    b"hK&^kh=~3<aQ=ON)9+kYWBODib;bE<XQt%+z`nlwkj|<PqG91k?^RfSrtNT9py$NfqPx18!LxB=)U>i6KrK2uFXE9(JTRngd@meJ"
    b"`a|x$pk9q9&|VmLkTS+CM~_6}4QrU^0Jy7;5s#AncgiB)TG3gJk4~t^{{W;VVnJ+u*zPPgWdmo|02Cij_E%W<b6vvT5=EN*VQ|0)"
    b"tm%?K6X(AcT{Pm-ic*=(iN}*~l<c)ryCX5_rwiB_&v?s?^0rFoIbha|;6!t~Ra={NkzoP&?!+k0X%7we0dUagG*4aW`8IX_=usA{"
    b">bE*wre%SM^%x{3m?hzg0js<Kkiq$W&hjEA<Q@a7!O36gSnZa3j8Rvj{a}W7Emd%n7L;o&70n<POAIUQ6|TpKNQFEH)Yd<JJiybx"
    b"be)bh->7N2Zo}Ko<Iidd&Z9}=k*V7<REVP2TJN;@t2xiHy@0;zh<h_=1B*V;x-5<B(v1n<j|v9B2C`7A)MExQ89+)}!)0H%2^<{!"
    b"Ch4UtTu{VOzT_j1ujhdj0eBx~6S7bH<!%pj4T`PUe!1dG$Hbu{eypJu9}K+L0X^Yi)?E`N^!2dNS=XmY;c*O`F;itJM5tL<%Sn(&"
    b"qZ}TY_Arm3P+xg1KnJHclfOZBxLCqAXd6cVyGwO5l&7FZ08evDi=T;Kk@@V4GVQb+why$a2P@{qoJF35TpPLeng=W&T6&4Do+5-T"
    b"qd{Q@rypzw-)<$1>MCVYb(=aF3lI?$#}9NUOSYA{SW9XCPf->^Pcg67_v`-4SoRuC#FR!NtGgL*Y?OzGk*JwIwIC_<Op>p0Y5?i|"
    b"R=@;^k6jX!v;+LNFYb6&WY=-cY@6HOS2t9BA@_zYMC*v<g>;xlw-tA4Eb*4kM#1~mVM+Fo7rzshRwh!p0D+Xwkd@kjhz5Ix+f9>#"
    b"Z13jy?Q-Y&7HW0*9e05b0GNsU<%jPx#o#Y;(k$CcpAkL{HY*@^p({0M$mY5?cgGEt3wC&(-@6!r4+6eEsn>;TqM2wJlBpthWm`3I"
    b"{1xBRh>7kUn<7!20ec@y&99ag{QY&}&Y5UkWeYym&&{|X#)57(rppcYwZwc86kZ4_31+Vl8zCL9MT_kf-tXet{d@g|vwgdA`RDJ#"
    b"icCC5_S&k!PAe#+eSRI_&%@>24l}jV3HA_Nqn`tF9iZ>0o--2P>FC%Ac>T`Enh>dtgp@lIK$o#?dlRw`vJZ2SjVDXOlCB|ToY{xj"
    b"Jn&yahd4TU!I!&FNHKWKS`}AoB7suCHt{kdsGQxuX8Wi~RsD%<$(4K%9O3FjFYY@~aVs}@)|_V!gTKwWk$j%@DO3-LO_2`%XAuS7"
    b"cLbNDQz-!Zvs-UJq_=wX7vNHTeZf#`3mjS^`rK=veRG7%2yP4B@Sqk>1bPO#!GY!qT!5G3SR<Hpx@WqE>#cPc(^+_vJxfZLy<71T"
    b"vU9z7JW?`!Hyr}5w1?ysLl)VIyCbYJ?CS+zy6K*#dHG{1b3JC$%sfzz@bG3%_gzeh76dn(RxOp#Vw?{yPTug!f}&6qm>}Dx6A0=k"
    b"-Oue!Z#{>7h9i|Pgo6{66yZO1C*KSeY%M<-eSD?45c^%JDt&TB!qT;OU}i?|^;mQ&Oy-36J%!lV+wC;AQ0O9;@imxzH`V5A%p9Fe"
    b"wmd9VjA!ldw46j1qds!&cdJ5OunBB1h5#$i-kijuY2zlJndop-iv2!)Yfh!81%=n}F2_Q!XRv`Rr#|ddmA31=%mp1})v%M`j)kGq"
    b"Bg>x{kdhvbf&^%U1saEvVm}T)OxV&j&GOR|J;dC?cPrIO)#Uc|Q)r-i6|0GW#^cZsHz3y{c>WA^g0PP2ryQ~N7%P<#y??y*%*6Ix"
    b"mSF-+0?IQObq8Fi2uu>wz*KZltSbAom{>;zO2KDiIO?1N+n6qDOqXeC-9Y+T=iZ21^n&+1hrI5TR%<>2+g{ukLY1i>oDgqG<&DCj"
    b"acP1sFXoFlaz#iTPUidnc>by5QE}@><L!m|Auk;ANs#<CcU-%8suut#tcJ+_3ukbw_om2SF8=R6lW~O6p2ucPYZrp0i-XbZw8WRI"
    b"V2^*`x~dHRzcD{E1hG-fxnl+~u9BF@?@F4auH@&=F+&2fb{AVQ86S<Zp(bY%l`C0!Bm&ExriRc%^Fhz{{_v*{{`mh<+cj%>VK#I?"
    b"HJ)dhg6o~}qdbcEBB<QESP~f%bRE0eeCA*;>HuTlx9Kiiq2JPeh%+xBUgucW(monl_DbNrp9#8oPijcT^kR%$rYlni?GR+_ZHQ8M"
    b"QA@=6BYOJa$c5%9OyDvkd~*OPNf*+bnyI+5KPuzi&6Z-Wf&>JdZ>b52KK_;-^2hu2-7WP%C$=YQDdWkzn)9)u98KTR@EOcnc?_fz"
    b"H8kI0HNUM#Mq}g<#uh$elZ}3Yq`3p?&p<vi7cS+y`u1O_q37y`HU{1LU1h}3W!5NAQhWt2L3Yn+(p^|;V}W(M+h_4$@M{JJZ8j^<"
    b"mWipJcYGMYA~HhOe<%`6dB60&#YSD93oTJ3SIKd}=8>e@9g8{tsvh)bWm&{(|4DhTmB{`@k`mCenBz|@o3MHVJ?HR@Qk`;0RxO21"
    b"dd$A8f2IHFF(GDPX0stRV}a{}oghf63V?c>?(&5d+;lxaE&DF1b;L0kA9KL_%+>?e?;W5Lt}o<XNx1a>fC_UFPv2$8l4cNu8Hq@$"
    b"TOg<tVp&o)+v(jM(jWb%Sp6;kXtvLL);AS8upPmNa%krDkb~YUsPKLyZ6ag{dA$BKxNNM6Al`~e)g1O~k0xL@^ej_Ijs&i|B+5~b"
    b"BZwen>}3dmRK{VX6H@avu4LXf0^#Zl`yc-*@(iG;Zonz>I&dzlO?Gw&yF<PqAm5hnYjvXmfik2j(FC+<1lb)HBWaVMkQtyO0wV8X"
    b"wc2ZY6vSVi62YS;BtWg_&7TxWKScaZ1Hn(0fs<VF)9U{F#3}=yBH-3>%$%(d#(3Jk$|)M?HUz$q^z)5h8j?$T7#Arue{a%d4(IT|"
    b"c}eAQ$$MZ#vm~_sYWqMELI_?~l25I&0k7LS_X&2-zmvek$!=B}Rsrgx?fK}&qR>~i$7pCzofot;6ig{1{`D_aLS9OqW3!pDg<3B("
    b"!;!y|JCU^hKm>KX6v7r!ZkWAs84#&+GhNl&x=Q6cB{~g;<04esmUhkTtxzO52|)QP#r4$C0>mklU~FO$^BQ)r@Y-w8vLw<Q?G36k"
    b"D3>_<r(Yaze?KzDE&Bk)D!-~Qv483qsY>`z`NpOUMhK0W?m944>wyA{+UEwud8kum-o2|0W;0!`dg~5+hzgJcK)DO-Re?o(kem)D"
    b"UlEYMVBbl&NB@T)!hgtX6O<z#bsJIjRa+~CvbX&De%Ewbj-@_c|BMx>4Fkh{P?T}w+1#5E0HPW$X9b#7sjAV1Nr)Wx4EEB%@dX?6"
    b"H?>ey-)ZDelsCOGvoB^u6|B~mxN&eonmk*nvTlrv>S_jc_g<Z!AKJVt(+-XjYfq`Dgp`R{pIzf-l(XJ>r~0ELH43C&Kf2-QLYnxw"
    b"(2mI$9--CMq3pe2bkiGBRnN=3uT){=A)wlT|JOllkyFSs*b#R>ru4VGuma7XYVzmvGVkCq5P5Qf>F%nerU^H``e8sds!)oe3-4`P"
    b"2@l~;Zx_;yB$CuNs>pA9Jr@1FlcvI2ptG|LHLxotYH%Gu_bdiqi_pRVf0@i!w7ku^WQ>vcf2*)B6h0Y8iI7U0xQ(-L7ObTXt&NiF"
    b"4e7ItE=nO5(xBe$3iU2)bH2MSBEAAF!N$W^XC?T8s=m@p15uw{C9Qo+iV~qv3yD-ck;pGz7FS>zM}Ou$r5!m$(nK|tswKKAMmi8<"
    b"6cdk(p$pfI%m8Jm7iW)W-qG=-km&N{R+3b#)bZ!$?(1->iZES&Jv+DyStTb&6BC!|&e`rRq>x7_F|R9fv&amk@eLc_F?rJ`rn%Sl"
    b"0MXH&(Ucg^5-Ia5idew!HaAZ5%-PCW^JDUBO_>wwB$DI+Oz3<!VA#nvDhS}l6H66KDN*iVQe()b)16H)f-d~3W%WEc4DJ@`Zz|yw"
    b"Kw(fOAI$uijHT->IKL)uOc&;esQbX55;tyJ?~sQ9I~l*UMlOpDTz{i??#1;yYn+VTq{zr31zar$x7~R__ggBRC*MeZ6vf+JkcQ_G"
    b"Zmj9lbFR?|ET%U=XYXcnCdrERRz*kK3ZDx)e^q#bf-IhaI?bJx8nd6`gzreh(}AqWf2o8v0C`UR2`UsgUkcyR_wNt(bhJH<s#`(1"
    b"Hw(x2xT*A{XGk_WkWb?Du5p(yzZ-9B{A)yBfiWqYL&AfBT}1aF$-yfj+J(`dPjit}kNPnKFr)FOEln1C^>hwqdtaKSrV~wutn-m6"
    b"Xp(p&5C{q$;Mu0V<-Or>=dAjuZ<y|1EPo#fd|RV9wnXhUwZ{t94EzsmpvD2klEM!~t+%Fi_*rrr7`u4+p*E>Cusb{sS6N_Z3C<L_"
    b"JnH0Gq)_j`UDF!?+#f8KPft|ONCy3N-*jNu;;iHSlz&6b2&|2OrF$k^)wG+UZ6prHzZAg$Q*WgGC<r9c+*@c;CT*s_YC_v!jL-$f"
    b"O}H-D(L-ZhkPPu}JnU3(N8kEwo%?2NkGVZxAcUskkBz<3T(neDfD<<GhLra9)yhIW)m*}LM}){lAv!y88sf+pK=OLuYzvd`k-?&A"
    b"aE}}Xk^qmU06ik)TQ!$Ve{VTW@}IgiPS>0p5$G<$Y}nqfMn1z>B>LpcSsu25MfIrF^Nm2M_LVs<a;s+j7*@9Cz(t1rmbo%;a<lDE"
    b"YGZ35IGX|3Ncdhw_f$J8hb_KPqr>5a&JPsuD2Qwl`tSzAFq;@z9;f?slZLB*TCD5y-6g0dliA-vFZ-^!TtGJkqvB*T8Q*f*e}>H1"
    b"drDEYWl{pgg3UC){Pst#{0owRNgoM>Na&C0s^o1)2(q<-YemqmZ3yUd?_vI0Th6vmNci-O#Q0|{pQm>QPH^5k%88@v@KTy;3P>R-"
    b"B;&k%gcwoRd<(g3%TkE><J&zMKv1B-Z}!b>=XJdL!l^ik$})`Q9QYOZLq+Q%0QQ#M_Z=GQg3?j0^rBWV-Fm~+QL($fy!!t8%Lv(l"
    b"Mzj*laz44gzxw8T?0lQhh$_n}48aLs$+zt`g>>}H;Zu?d&jWx2wB9XBw&6!+93zDwvfSm}Nm~J$PYz9}kzGf(Xvs;(_;O`7T5n1{"
    b";QKWiMn#k^RW9Uxl9kNC0zxr2ZMd^rAJ6D-+#z3;wl<8|)`tYEbT3%|MODIw1ef&8Zh$kpA~!1IO2@Pp!hdrLe1h_*CQ1!KaIEw>"
    b"M$wwHmPp82!`mfCu|RwG`EzyL{mDAbsBx9%CHemDSj+Gtjds#)W2m<JSH^O$!Qx)wn%h#wiAt(lMANXKQ*5D`eUq6E+OKn;N62AA"
    b"IWHluSr1a{1sYL5DYi29d@PQzxz9~@)B|xUr<`uPY<gIT(HRa^OTcLOR*snTT`0^o8@LKV4JA;{myi>VG_^0?ymDFa$8|9x1>6kw"
    b"o;EDUemiURmRA5*Gct>8L^#0dmEfB-j7RN5$`fK^*7ENp;C<_6pYIuToGvQSVGx>H9dsOCA>_`>SbW$#tmpA?+JZcrNy)=IRkwiL"
    b"C+`ij6m+>jYlG9x=>Q^wd$|vn#Gf^{meJVLJ`(Tk?M(U>ZW@#ETUXMn(V<};Phb@)t^A#+CEe{5^~UXxze4)}!n_aMrU>$i^HBa_"
    b"GdYOr_Lz1cc=gtX{x>iC6p~R(&l`?|+9dUUQN8wPh!Yw%@K=BOk8)}k_Ub>3BfB&VYA315!^(FSea*>ndc5Ng8BlXbwjo<TK(g{e"
    b"O}y&K?`s7SGmSe`j;2LR0k_cu;EN}V73TLdYa00gJw_d=3QCQvFS6kt^%9t_2asT=8;93qA05yV)7-gAaol>VP3Y&KUABv_k9TyT"
    b"*{wEW$f;Y1iad*R*q;VeSwwfFP1abI!!c=#L+=7%M#?%&cqK<Wt|%%6M1LdUG~bzE^G?atL<X<6Rp#58P%woWFtjUZke%Zzn7s?c"
    b"x$lglIabtVju=z7<o7jg2=gCh&5Vkf7>5$bUo3kaM#kgH_VYq2X2^yJLP%N~0qnq}FD$n1pl(>e0zbILU$5~#Z)QO3zcVQNTB-fY"
    b";E^eEN>ar3SG#eY7X{hQytsj9f8<J>9ijLrBvfS-J;gh8J_6^v>a^(&WLJzT&Re(XAjh;|zAqH&BBlQ^TEWhPkKPLoiWSi#n7%$6"
    b"-gY1ZNL^@aH2{~&g$6{hk|wh1wk+Q%gd#(?w^G-D;ep??fk7nQC)ZZ=FB@F1VXz41GZv{QA`+arVDpeIy?)r_Q2UH-mk1buvwOkd"
    b"7VP3bVZ1bgTn*MUHRyNb=`$eMf@x5pkS0qHzSZ-l-j_9-knuPwUn*X@*QD<Q(IxUXq;h<8-za%81oyIr?nJN&$uge0HjOyB3u-Qe"
    b"v=H}<;-@!Qo@UEd64te%*%wq%oM=wEmbOy#rUJ~WC|TiGuDfnY@7NJS(6d46<{8%m6jQ_v?2*}t%xt5ntj`XsB}nY1>S*(Qy(9+w"
    b"+eqcv@k0O8=aMuq!996G_YxAEL|AoP&lb8gP513DD8!uii#25aM@DDw#nvtArggtC^PR1VeKfn|XS^Do>8$X7j5S7-3rT`T*k2C>"
    b"Jww?wGm=gvm=d14x2~+pNzy7C75_gr7dX`)$X4)b>dS|OBfb1mTa42Conut@Q4-%=jZzFbhRRiZ&8HecLUc_@+hKom*_A$PU&c98"
    b"mFA94$PNlT$5fni>_FqCHCH}*Q}MbH*J5<2(Ipmn&#z3|L5pw&_^-Mf{j!scq1rQ%yx+^r(XOk+G)aFne)ibefm7?}Ap_w5T_r9="
    b"%VIXg5o=~SmkE&gS!v|%)&EQ~=t5e5Uw5BZ%rS;+U9do4V?oo%!;$;z!_Br*P`-S@>q-lGhe#}i+TCbsd|WibE%YyrgC9sI<FWmA"
    b"EfD(E6P2P)%eb~EZ&M`8v7$A-Cr*fdw@%DMh^e#<m&iN`q~pm8<P&3avS=Ko`#?Tw%Bk)5VKdGJ67}kDWaG;xB6wxp_;)*Gg%S!M"
    b"{mocsY6Qs1UY#1OcV}Tq1;-zP>-raFa&#rSSJL=QbWwzAWxXrK(mtlfE1lH9VFeqAC4_&n$64^dpFhxzETpzE`Ayd42y=ESpQ!4>"
    b"$-j5Oar_W#<BEh6FxM~#=Naio4yG(EWh<iQ#HGBK-|j4&d5duGQfs}#>#Y0*R+=Gnw{=KRGi;Z}<6ePr3dzEJewi8bF@#2<VdM|g"
    b"(*py|1n%dF(1pJ|B=;bP#aN4c&7!Y^o!hg+kcMSQA=M*MVouxOz)%c-E<U{DyZ8~-3D0z>1-}3~HGW)7Lee8rDXWDwl;Xyv6<oO{"
    b"0b!N?*_RrE{*h5jqLY?-_CoR8{m8USBD&=~nNqmHeURqi(N7K0NML$Crk(Tphn8lX9RXl#S}BbNKqo+3m+DMkL?!n1z63Xmmy_C7"
    b"z#6XmfTv7JsV9K8%=wctmUki>L=wY6=jf|#EYe*fZ_+#;XmkyK+2>EIQmSSuY*~*?25z1m#V{r^Lun#tv%GZk4{&{Y#V`*6E70sh"
    b"KF4>2*;tjKWLUKYbx`BhLIqBp6W0>o^P3alUF%NEF!8wU8XPk8nYoXxr9VGE%IX37o?RbHcJM9%f+65z1*P#1ZuW&&4l`Oo{=8Y>"
    b"zX2Mw6^(8Cf=@X{8+dA1V0I%^Tm$zlJM{ORH&9Z1gF8Tur%wfHh8Hf03wptna^r;$Km-{~T#Kvmz#&HCxR>tj*T`oZA$#rb1Z>F8"
    b"x8w^D+9vU#GA?sBRr^My4<JnZ0U8F#P{WOL&R_zeJBIu2fIbg>K9QZ6Gw@S)uV@K7VU=#^kL5N9#{0ayk3th!lp0}joL=hIEM5Wk"
    b"#xe@XTtIq+3mS>A$OkTNvCQk_Sy1ZHLf-Alap=B5Wa$V8Eib4+3YR4i^L1io{vNcDWtv_>9LoB~5yb^nc7RN=l_thwlSpos6JQj}"
    b"l9C5Wy4$XGPQw*lRJgY8q8<V9DyA)6PvG&Breu>NoaK@u7d-HNU1)`Dc<XnMx%s?x7QBoj?h7{MpxX(Ws8P06cUh!w)-EckY|O$>"
    b"#o0zwb@~FRwc65}amh7-!X)DB8vHGE4h_JBcHqZ?&l$tsVmzJ@K{JuM_>GdR3vg4dG(h-HbPA9<tMVD=yv%GP9$%z3;n!k(fl_Nr"
    b"hKpm?Gr8C;{jwVF{ycp0=(=_YTG#>)q4iM0f-TQ%+klWZgk8N%CX(u_)Yz9Wkk&pPIeC)rCVOysO6Ec_aHo`lw^3STDoZaC(|Ki<"
    b"*`-Y~PqDtoTSF9XlKSOLSWvCP)q_E`9eu!)c9l|1b5N{>fS2HXO14z{u~>T1Eguxw;?8o9uCWwtrfanq>S*CyseAx?Mx=`!udn?n"
    b"abzxSkXjy6@A0y?O#~7+MG}nOl>7ggeLkyQ*@If5v9pfOvXQFi35);M52{^O25QDcw9ixyy}HAHLZOe5I6Rdf1|d+QeGb(75X^bd"
    b"!Epr<(P%sPWjbI6gJ?xb=CW+wTI~Pc*b^^5rgwV~@7}TH;+7Ill$;#@x?kfF8fI+kFi(Smf5O62T(9eXvKsYR!!lK{Ae*B3LVw+g"
    b"-HdH}fUrW6U2$-IZVW5ZXvkcZ*qh}yuya(7X%}FOrQwZGp29<dwCHyZ>Q|a5qDfhYt$yE{Th<>FkiB@fS5ECgWPTXwOVY6^-1_`}"
    b"Qk)>^olj4lkj>Rq>wrcT+J?4@tzl>L(9IF?<FWc0fH;knEy7~yK&qOovM3zG+4tUNp_+K9W464C4<-ddwLQpkC|)JI(sU+!e$9>Q"
    b"PSAa%z?dQj-MgJ>??x~;9+|~CI?R~Y7Xc=qH~t9LQQ}c;J3n@9mU&jkG8PD6$pa`HPkmG%ye|S?5eU?zSttV<E~7W`KZ?-O7BmAh"
    b"C;AtH#-T80jY~6rR%xhMw9N4diCP8fTSJt5WM&xyNe?1<?~YZqLheTypJOTv6ShZ+j=m#q?eoe@cqM5K-6Xi~6@N6%=F?Q?V)fen"
    b"9EkZlhyD^w60W_Vq{59b)~=<Oi*lU7I`!GjbQ(e%b2Hc-g}~qGAgz{PEa?rR9W+)U6ySb`4gc;G8ISDmF21(=421L-%r<l=M!o!i"
    b"9nzc7?_zA6U9P-AQ0C7^?9ywBI6Uq;pus5lpy4NW%v+tifu=i8CcZHv4yHSqfbNLAx(_WE_#i^Z^7keQgpVcN+wMT=ckb-&Bg@3+"
    b"1F{{VtWtq%q!)D$$aaAK#k~$k0|<GcknKL0jionU2})3&Wk#ri@>d(Bgc{jVm|;>Jf(|X57IniE2?AKFNVAt@>(9xSXZg*96tw_{"
    b"a!tLQBI4Q?m%esuS?NAf5Fbn(aLXIO9Z7Og(ij&HJHC#a^<k-z3%`lPh)lNKym$3vTQP0&3wwo`cp2Xw%x5JtD(lA&4?E;clBLxu"
    b"qhE{POC7I!CzdLI|H0e<TVcEJA!;!>uI<TBH7UCQBPg6lm`mRXgyeGlwKdkV=5l>9@U))la@j=)@k-`Vx1R%2LD8~6wu`D53lnPb"
    b"G*?|@43@P$>>XqZ1VDIhmw0dQ3^up5AVPS|a(S{CpLUK>>>xpn(Fzjc<fhLrj|4`LxY)iegydxA7sEsvLD}(OQewEDGHy3z-$Ha-"
    b"it?xsLtAT+Q;}d#v%=kvEz({Vn;at)Gnuo38k0gQIKpJR;BOMbt_}1AGmS=b-AFGzU+F!S5LmXuEIZrSvv6h!#;yAV8<+0(jul%="
    b"ds-PibbzEnUv)?wtd5h_BnkzGdHf;j8dbWT5V(dQ7^0GjShwt=w57th{|Tw>x}8yW@!^{IR|n;S*4Jb+TX9Q>6^$oTvgA@o+4W=0"
    b"8O$Knq}%Pd90my+PBcNikW&gk!}rERv4f$bJSv}%<%L`-TLg-3!uPeOi_dPeeNPPpXkU82ALn!~uj>m8`9)FflNYnrqdkz1W%XGY"
    b"Dxl`!Ei+XJg9EiU16>Os7i0|tnKTW4?v=>W@S)JWy&W3F5u>{U7e*6z&;C1F5OU-p6MU^w+Bp1zO*9imj1M$K*gUPNF+{@S-t_1R"
    b"Est<LV~2+=_zJdV@?x6KnhhD>*nM6c0SJLuQk}MrHr&Z!JmWQ4XV*it+To{YT&G12)l8M=Op)#TsfmDtHK7xXc>UEBDSfLa5fm`K"
    b"&8Dq(I;VbF0ypI+f0QyJJHqf#MC6)$%q9d+8UGK}t(^jY1ieo+6Hi0`<sr3K*L&lV@S6w+T`<sgKvREcSiFV3box!pQ|!Lt((2&b"
    b"ta;a$8!SKES0al!O8U`M;O3HbZqMH-`U9mrFx>}P2=RFjV^;{)ihc)!E?gSd<gG|`kzJ<n5zrpM5g^FVs=ATFJRT%%=YA-<FF$^h"
    b"ubS`b-u`0=o!>jrg!gv9d3G~5&k~!GQr5OBXtfU+zgOHQ9)QhVcber}2#%*G5##11S)+?mAee(nH#mC)E^w|v@e;EzsMqV~v`Sv<"
    b"89js292%6cH*tTqzOjzNOT%4#u4e0OsBL-P5t9{SKN!cHKjR{&a1F`cjwNNCm0B9C^`=<y1+5Q2DA?fKCS@L`3`O)|KFw_X5wU#k"
    b"#ggliM^_|^C4GGJIG+h?RXzZ$OV}ZzJHeekKA4e$cYv`*4DoJYhLGT|0odVzVT(oQV^u=>=V`7}V=pLHhTtee>vyK8Q2pdD$Uw&k"
    b"Kl4mLIjyB1S+gUi;PQdh1?78vOj>{K|6(pj0fKSd8=J7D?^sNdIem2o5Kk~TOQY%8AQU{2n!8qjiUg;?_@<pCZIEV|wb+5Vk@kg7"
    b"Qg`z;jw4GA5vVQPPXe?^nwG`R4T>=<pUEqD!|P=(u}<L*5K)<srDfa?)FGO|X(1pb9GSI_v+qal7pFvXaMWSk@4)Upv+Jf5ZX;Pn"
    b"nQpRVaZi~W7@1rqk=#-OM`Kt&v~9!26Aep^`qP|8g~Y2z4ieiNM3r=!lV;feJIz{#PlktXLKht>99R?piaFyzmiTrr+27<`iQmrc"
    b"^43_rt;Zke4Hj}?BcIGg!KRn$ef5w)$zQB1a8nDTN=H<$B$btev|G*Cyg<*cXUj*%T3EzpaNm)sLeBMfjiG0>4=2pX9VS>q%Gz+P"
    b"7kl0wOE`f(;Zpq63_j0x&H0A`F%^%!_qA1r=VAc_@tB86I#s}fvpuO8ydzC*0={<NX5M)-SD@^;S-Db%%CBhNmgYHW1nB+;t_Bl2"
    b"qm~dU3c*XCS=BTB&(U&LqQY0mXL_qhWPkNe@}U_)!>^@71i?cWPz@e1tFc}?+_M+orh#Y-tk+EXze|FZ7ot!we^_E^UJ1O#ix4nI"
    b"FW{u!3X8L2X!o=+YF>#VJQ64zF#bYSHWmlhz#^ih>}sLr>DFuVEW2YMZ*D+QK^7Z2+d#U?yKdJmZNIL7D7D}2gE~%=jK0w9(*CMk"
    b"hkk=jAjT?1S(HN>lAd*)F(gFGONYy*Cj7!?_7IS#GNBTF`-Af$KTuR)oU}{t+%7A6hXu}mz@iUGrA4}WX^QHPOub`@+a>#8ev@(j"
    b"M}`8y4AV$JA0+#wsThQ0!qF3#NI_Okb_IhO%F`dA9v$$H0mFfg3qDBu8J|3em+?UA3YUaB)UU~!4u}P*;(sz?UEpqbt+ZJFe&y@{"
    b"fJyiDzRWWUGNQYiUQ3EwY<<0(7^BAfd<AMCkA|3?4JT|hodJ28bj|a;*X2o1?LifP(#W>CI1t*In?u@WOX0M)EzaQ5`&z-@#$$#Z"
    b"D$6C1J<PW-)db`uQbr*#?QlyKj|xcKVT8CT-gKSG(6GrbY{Wk+q*~x8UtmV#fk#_wiZu_$U>~hX*^_H{0G3brnUbe{fSpc>|K@2R"
    b">qCS$c%iQ3!ptHLcMJ@1Won-{F)YBvWRb!um_tytS0lfPk?HO{_8#)6__r&<o`)9_Vs`Tx)E*7z7=#uXZ7-AA1idi|?s7a&{;S$4"
    b"B8VszBw&f#bz~Ny@^JtbR`lCXry(ySC1*doe!V#^*=ER_wjEqg$>l3w;tI?mI@$u=T0>Nxw>-sZgrk-QMn=se-X*07QhXKD1s}Ew"
    b"G*++ihx0z2JUo&n^OyTRbjf}<9T_u=T;n&#gjo9?ocY%j#u<_3YTun%D{a*SvDblD6#81!7uq`%hZ6j6ZEaVKtZ;~azTMg^0a1G^"
    b"Zn?M!8H6q(5pChBe!W+kr==dXrSxG{Cn$HyO76BZ>03ES6I&h{3&dxejgTW%ztrwn)>lJdpz|={RAzq`^pvpAp`CFjj}W!Bj|J6Y"
    b"0<LLBLM|%k8?+#6akRP@T5%k-V_ksM*^barDL86Y6YDH7@LE)w4)c)e(e|$17Z4FPj}Drz)m>&zuuYGlSI`O+kaQMFeQRN`6n#&y"
    b"4(py&lOqCBC8Rh7)N$SV=Eu-_Doxj~Xw&X%;UTA`#v>VCbMYdG2x<xw1{o5Nu2TH7AvbzsjM{#RBHeH=H{`Z4(_%zPWWp%e<#W@A"
    b")-b)LfWn($`n;paV0jAf@6Mu}(ge*<e;3~~gdYoMsU+PzfU&q8sKMIA>!|4WIfVO{Z5uXKe+`^r$BhSSN$^3+mF9#+tY)XAS@r_@"
    b"EoyFtWJ<_>xrPn_96D$e$tiLwl;b$G3v#;uab`UybdpQT$?iG05sGckio6eC5^HG=NTAG+0OQZ<IF8fSh^=u70v>A%ly>(Qw*_mv"
    b"MQawb#AyW$C+p~-`MqC+4+OGItF$k-*IDo&xD)m~6MITGEU52Z(k(2wwlYsF(w3*5J7DoBXknM6DH}Hn_PjgMeXbP}hyM>P9pF&O"
    b"g3Ox^gaHLJT_t(q!V8*n1shi)@C2=uq3HEQ-E?X<pIH1xU7`^}#de~px-pXtv<>oq94h){iH;IK6i0fV@mc-e3(jO;1d5TjqmJX>"
    b"I)0Ny&Z~p^a0}r5O11%Uc;evcu5rMw7Mu^}cR;s+qq%1gkg9+)Exx?aV{SZYQHiHNC(LN9#GMm^Qrp?*Pc`aewb%f^YG;eri%X>c"
    b"jy40Nw@Y8S?o~{D%yWbS!zC(&334cTE9fY9YHp#!4MKwQ9jF+m80MXuNPspVXZs|HNd{;f++Ham-S2m*U`N3NZXeV2x5!w)lW>)k"
    b"RD@Qt(+&qO0C&AQur+1`XPbGu33#HWb$1qojLk<!$7+*cQoSB=LF4>$GrqNMKn9I~!ycNxSzt^Zh)(ta&dS*{T|~1Cf~Y^l`_(U+"
    b"C@0Q#k+a5iH;!#S>voS3$X8cE4M)5Adu;Lso(bmz%-r0ak)Wfh+-RDA67o-uNP1g4Bv3$<tWO4GEV@0${`eXNmP;Lzb9I>$0G1W>"
    b"%{3r-2`VBXn5;+s8+7~FB>7qc(l6mSf0|w?oVcy}3{QVW&8`81Y#k-WDI~UMYp@3<gVuD<i$&~B=_wXaQi%Gb3Sznr@+Arlx^e1n"
    b"uL*g`<W_URv9OgKFw4rbZyGsOAw5@$xcZ^b6|SMEG)a&2d(2DKMeJ6JQh+VW>0o~_9vjC+sPkW^Wliy)lr?tB&AUZ;?_nfd*rY20"
    b"smLNH`-o1K2Jojdy?qhVI=cmfV8-{N?(C;B!c!0=B*E?UF1kvuMSDMJclvG;c3`}ZINy^+=@k^&rPISSRm@^fpVqm*j7Ki@`haHU"
    b"zzHsM8C?1gL`SZ0hET>8cvmBOs(f7A`P}oJ_z?(()U)nBeAmIS=%)+pP=URhLHbt3M~$H4vq1B2Uf+M>T)Y{OmfIULK5*j1Avx~z"
    b"uaTH2;0Mx`Qwfkb6SND<clcnYDP`K&He9-5zt%LO4oj&QRBAAarf8`x4xc~>%(mHMyE*}3&%!_3P_tb&b&QXgAdx127kdj0wCs;V"
    b"uEA4bBX&!WPn?i@2|b<>^-BJyj7T;-ferwOXyGjog-ASpU@KQ808QRLozIPffy)fo#GGSvTnaz?*1|0ZHUdQSCZ#D$$>D3J`}2AE"
    b"90{uQUdLX>k1aXjvYDe~RmuN&u!=WlnXbL*hDrC>!BHvtFZf5&I+hQ!$~AJ{ggT-bz3Lyy8U_^_AS{kJ#4h*VY)}ndnMIaT$R*r%"
    b"0z3b!z9opBkbxxMP2X}nNnFefLqJ?64z1(dhj$@sasfX${~N@@>yWvj?-Y`#CA5t1Km!4b==V(fZYOWY(2h#39y96jvhGH12_SG{"
    b"=z^*-rp`@D7_d#@oo9UJ+BSzmls|8obe;vZpZL}p=n6jmefhDA%>0z_ko?2+xE=4sE|%CSt~Q%@txJy17(tT^@EvZIAjbJpN$G^r"
    b"tx@T}GJjJ+TDvAbjl>v`$4(e&+wVF!%Uy1Fv1nmysTSR1`&C2wvZ2(bwm2jLk^O~rV~2glmJ82e5}LKIFk7^gX6`6b@u{IOs1%!S"
    b"fNgt-4(?ko@WD-csxt=}kY!II*RjdVtW~Kv#}$LyL|n#TbH6TuTZbxVX8(e0$0X;6!zWbZiy4-wg&#U{P~vs;RE0O?J#00hy^=T#"
    b"cYYoPuzIxB=Jh`e;ljpWf-ng|-Sq$|T+1)5dV}Wuq;=5)zL&5yDHo=T|D8dD0yc!zV31RL!UhK0OeBqQcb24sRwt<QhEzBIev%-t"
    b"WOL1&Rs$AfS1Qcy<;}3aqkTxiJys>Cv&9@)iKQpfx+w!!ro-gvUnp10f<lc$h6#%SwH@;kPLJ52WRmqaZ3QDOdgpuRzc;?yuBvZ9"
    b"sSB1_s^Mm`(Fmyi?tttvUOqN0_2G7FAy^+=Mt65zhHVOObJTs6hA3A))(rpFYUOkZi%aBxmCs9Ou`hah7>;L4SEh4;nWfDh;f#*l"
    b"^|I>{VK2P44!gJ2?96|d!zRWO=2}I}nWZ9$r))MOGEav+2x*xei`rEai{nubmml~B7MP(Q<-@_6qe{|SeAJ15duDs~8q$fwXss!t"
    b";9gGCA1*QzTr=VFSBT8#L`WQ&kyfB%-^>d?TdbzaO&oXE_&{)}v`uPDuoKIiO}|rG?z|OaJmc?M3=#XE13MNbt8kUOdJDh6@e3L+"
    b"=X+`VYC~P-b8ND&daZvfV~WKNdS76J2#fvDa%zm9-i^dlqb2FZEG<|9!@Cu^jSll(PAEnVlptv{XGqCHFS33^c@G3fs=jWvW2h6U"
    b"d4-qVIDdC6u>;4?(ku$>P=#0pZ8-|jqoA6TaNn@;Dwt5tARMzSAo-#GMBZT(5gs*PE|Wj<E5)0LZ_N)S*K`@$&+IX_(_|{NK54Gn"
    b"!&%g!xULr}c&m5}OUO!0fPSYGk620|;@CzE>$Ti%G>3s88$W>05ezK;RK@IdHzF?V7sew$cl1ZQBT&IjEU7~f;vB!|iT!cy=9%k{"
    b"R{7p?#vg*118tVnYzvP1RC5<{*eDyT``uX7GhHA4E889#BRC#ETbO8#&M|AJ@ubUwDCY*y^+_%<0J=JC?<DURcDuh`e6uSN0+qZf"
    b"Op%Q3VSZ>j43d{GFlHOU)u-;3LwRmbp0PTH2t3}(%4y!Hct1M8WDn1R%rV1Z3>Ma}J9?ahY0J&qbNGMXgDmFs*ORE7+64_V21`y%"
    b"aw~DhH}w>Dkro=`>`*>HR_}D5c6WN71=hd~i0FoB$qkH^2V?2!1#Lz9Z%Rrb7mHT5M9}(f)r{MIHEi2BR8|LI=<iQm$r&V<m7mHj"
    b"GIPIX!A{S020nR@K>Ga!bcD)X9x5dwo(@k2W9rF*virR&cxaCP4I)XWm55<GShMF5Ns9yI{6~jJW9K)S58&9QfLz6S&Y+Xun(6H>"
    b"acGZX8QztbR|fg*XX<Q2o9|}*X9Q;D!W=B4*790wOPo)A=Dq`VOF|_yYlV*?NG(@@jKA7Q>f=RKb{&clka0g&L%LDX?2&%N+&5Fk"
    b"*40?P_ob>OJfcE#vR_QbSNmz8z)VE&O*w<^w3{{z#~6QKeObF^h!duQv<s-|l<26Xk{nnr{RRURro#LW{kGf4DXQN{%SZBR(?+TD"
    b"c^_3B(ODSuC~Z3+!<7q(c#WXk;lcz*&Zh(+kv_^~Bp&`Df?pg%YvP&lJ4thQqcQ1<vt`P&{0c0pw$6Bdn(^xFvWOK?*9h=7(uiL^"
    b"8V5sD)SzwZGjDCaL0WPf@tv_Yl^+)9e$Ef)X^rFZH`h{6LXtq_pxp$zlRHJWyWV(>LG)%FCx7I1lJpdi@*_PzwV*`x1`k+ySkr-2"
    b"2M(-wBwVY9NU{%5lLs`xkzC<QF<bCF>3uhd-oii7`5utzW5q)yn}CM+8q|)WL7558FEBNm9Iw4|8!BO*PL`6gO?Gj88m3Skmaqi#"
    b"lc9jk-mMg$*CgDP&ypvJn^Q+V>M>%Xj}t2;t`M;`eNF^x7;Dq|GMiU!wbkZY%qXtwr(a6%!JikXXp?NgiK$@)!&XI;`3UV8_#)&C"
    b">hF^bb;FvcY~UXVjlz<(DKXxwd)h3j!vP&*{c=mx<Y0-=N|Q(I;GTJ4%ti1=z0MB8N-X%4IWC?)-5H0JG=Cm{FAuT3@+mtvLUnFE"
    b"j0CWFhB=}@j8IlR70%4J5|hvtG1*57{UQ`|&bro5b9b7QP~={-D<{rQLp`IHWa!`$klhtfGHJ}lONtcR0}FKZkU)6lY_w5pGnYoS"
    b"iS+Uy$uVoQ06y$r8NY4jH+ws~pAgbR$>w5e)X4bu5lC++3L?9A^TSNopDT}~{pv!{_F;@9=<j(y;|>j0y<Vnl9YmkkR0Dx0iN7gO"
    b"?U>2KblrkE0Nw;P(D_KLUIWFT{PI11mGirc+(1gd5&-Ec8fuQ!F*Sf`--2g5$?hr>4YAc~s0ThzKX&iEY>pvu*8)Gdn_V!g43{2z"
    b"2S<b3cKya^6`KCH1av`>y<z4j@JrJtlRIU;$+QI&ZhU}|Uk>Zk#{FE)W*UwfvckQpZOI0^3g<}-=Bhn5oiWh`*f8p7`vzp~vC@%^"
    b"5YGcAGXBHEg!ooZA?e?Gt);#fs-wv!v=If5aCl9%g5geW{i9weL}S9)&^lIa&29k4&$n9J#j>Iy^;h~AF}(x=+Zw7&uNHorzRT5g"
    b";B0MCOZwr#JRSH+@{U&Xnfb>;kqq|;f{k6}@FCrgXkal;>Uk9h>L+4TKX)?rNLMD)6kXINpU*~{0xX&nlAde7UJ<C<9J7k{{dI|2"
    b"5;+2&5C!%c9^rO?;XWdWbmWe8kjjUuaXus&=}Y?3z`xpV%^x;J)i?4AIEfrYG>=7EyI3PjOs=Dg>LQAoYwUuVaccZjnR8ZROeky@"
    b"nF3+N#>X!ZbSb%AUNL2K!BPpC!?$Ci{Cz+WqSrnSIv&b|Gb%bpauUI`9C4?2;E9(3T6`)egeg!ee8~EU<$nM4VwpW5)L?Okp~Ct?"
    b"VIf>9+yABK@4cLjJD#UC9#g5ag$9J|k`GA+QI^31!x!}lA__P7xI=ouxs_1pqDDG=2jk{--^^L)Y|@R(Q?x{ErVqK^I{}_;VNojt"
    b"tS7%{JN)*RfwoBLVso{IXSr+kX}Sc)iXf7p)v?p|h@QT4aBmqSXP>GSEMhpb+r0hMGYAa@blhbbSSKSV8$NyPqk3s4T;|Q?%N1Q9"
    b"4E-gd(aO9&iZM%hqW6Y!cwFlhd#7}i;~nQSUI5{2GN}hK#+x8O{}2W$8Sw008HYIW*qW=oh^w*u1`V4yU}}sfP?cAb0MJ6(@9T_5"
    b"4K5hoN*6U-ao;x6N2UP-VEn>oq~5|-nsyA8%O!qD&xza@yArhp7JpF!rGB15(i|2!E(<E-(xucXN747n03oiPmZqXW75}>Vp4Z$>"
    b"f;Gqy5Pzqng@r&TKy>`)=LSKrU%J?VIJ*}vb`#YSb_Q>Hdcb+=;;amNIgW55M%)4}J9dcS6Ul;3{SLAFr#BU5RA|+ZJ`rZi0}0cY"
    b"Ndg?Nqa(PtG54{_Ja1{mE&^Gk2F;Xk?gq#Pl*J$G<y7&{P1=-;wC;+O+F3j9Kyu5#4J+e$O_5+A;xK!|4tb6Lwwu)&$|~^ACYIf|"
    b"SK*a9#;7GA@U6~3$KHV=Tdfr9k;<U~q|}m>)(Ak*OcDxb(mC(!ewZC1Z*$KCC?KTg-B;cZ+;F!w4@~}2i{jI4BX^RJ9gkyLAIRg%"
    b"O2&|PF!>eu{a}&>0WCv_^2DDGHMX>Xco+XK?u$Y*%0P|>2na@?P(1Ha$b>TDFHPz~F1A2jQrZpXp^Yg%Wl{iBP#or>0(0pYAY0gc"
    b"518_}m(tu2eBH|^3;1U1F%1Wf8ecea*76H@r+-V#BvFX-fk>^X*0ZGX9$UkHx)xQMkGY+gb!AfqZvcWzL1p%<eEnI*pR8K6SjrUU"
    b"<;_U^r0;kkulg*lI97wH;&%LR$3*qa%X?^H*dh%2@I3`V%T0{#2=m&8g+In8bZW+WFzbyt4L45d(V!*do7r}aD6qbOcJovhkfr4w"
    b"@~TH=!2cP39||~Nac@R>yqBe{Y}h7!TQl=w-i01Q6dV>%uF<IN6cxRRO(M+$bZyG0aGYmxQU|*BNIUKlAzg%7Bs!y+J@z>;Dsnfy"
    b"RwgDYJD%PGaJi>^d91I%RQcV`vV@24%gDE&gEtRf8i!g{n{@;=ucKy}5xM_YZ*B7*^~IE+1UIYkWM5y888lF}V#>(;P`XHjW`98{"
    b"gar&?L%<2EBBbD;;3XO{Ye`B`cX1$f8dXE@)D0U@8@CUeWw~NZnDhKd@HXZwv;}&qzU(EK2IbC-x@xg=v0Il_YSjgOa~A$F!yCOr"
    b"X#m_VHN?Hn+>i+j%=`74)-AW7@hv|?`4rv}ZZQ=dClWqT`sC=wu8S$O=4}{w@S%)^m3C48Bn4<Lz%uLBf2P4?N>Kn$*4MR6jCShR"
    b"`0##_d!V^P3Okn(DGR;|s;{}OYkmC^U&hYI7H>--gvyx&Z!m8-F8WtQef1b8bkVKR4gJ#gwACG)j|+m;MLPNYHL1r$sBhw!RIYA&"
    b"#pXz%=ngH2w(RecBZ#Anvb20y1|E=k+{!O(u?qrs^4JZGo7|?@E$uQe>CUd)f!_b4tBB!@y18M)xbRD#Xy9Oq9dP+@0Mte--mj@~"
    b"r4L>8K3yZgBTtdQgH6qnO9D*FuKjB#H#k?t_HSebNpJA7g5bUc9_WT;Vtcv^5*s8t#{a;$5FL-y{c$JdTQ)0-D^TGTTMPj<#I^6E"
    b"x;>_j0Govcl1d&mypi|^3~s!c5ee#GpY*B1m2Q&wfA}KkLv&{2wt)Ccz97atNC`Kt`whed$9OJgQ~tHF#wJL!4wBOa;~(};2Z}O)"
    b"oh@Mo5@s<XelO>Nt?p%wJ!j9M^C1jiEH{MsRBk9%26T-NY~KO#kZ>7eUVc@c@PlyXzJoO25ncv8#M<4NZRQcg_yTpHz1jxS4mwqL"
    b"SD_Yf&^TpLvh+a`5%ED~U?j@;e~%8vfenkfWyzaviCCetbMh0OGZKVDUmMnRZ^l~YDhSsMByJQRL>71|3xvK?;rl`L5HuW<)SaeT"
    b"Ag)q#%d78xww@=wRfS`xi(E|#ZqeTqxLwR*>4pVxcJT062oHwk;{JncAmi4u$E7k)B(4_fex$}p(aG+}j2Bw2mN%Cey<E#`g=Vve"
    b"vW`8rblBHg5OImlQA0}LpYp`++X=SYNmhyuiW-3;t&xI|r3$ye0#|UA_Q%clQzO@21~fYva3;kM#Q@F>xuCX-{h+FYnR!(p#SQ1T"
    b"Kv37|wp^x0^vbM;K!4&A9N`d?+PQHdFUo=Z#9T0Nx=WAwv~~YZv>C+Rkn@DK`~>#mmz<H%{Tl*EFu(AMHbw#0KFoB-wW^-kKaf+<"
    b"R>*1ZF`6uVBo6v+*s~3{9TpltSWZ*$_wo6IofU$+qz`{*v?o+;dyM7<CSIUqeMn-2j7^5}KxtqBUs$Jncw$I5NJCff$BiX~Tmmuy"
    b"LHxy>P+hogwe)S$N`Z)z#AExIc0S`EIor8~l5Eni2EMd%Ol_@|g`4-?n}^zALQ$69FI_o-?8MHMJov^Kb|V>FlexLzXqMUwjL~MN"
    b"SqXhLVS*wI4s>9>jZ%za3m-iCaP#F7GNc|UQ`JJq=}7c$+h>m>1J}X`07+V=j(<f{SN_r>wA5_75|Pj%*nb={ux9X>;FRlv&$TJc"
    b"4hTB6&KXBXG}8;s7X<@Fpgql-lmmq~9SfHBNag|+KD7P1Lk9`smc@b^V28%9R}4VNaRB*08$7AdsifU!>AX1}QC=&H9H3UJj9U%n"
    b"LC%m^N##?Ib(|s7%~DY8AWY4k2Xe&I{i`1GBbvV2mUe*u^FP|`1b3`Hv>MN!pu+v$+0!l(n1o*g3DyU_3|APKAd_V_$BDwLWd5-3"
    b"Vd1T9mp0XpL+S-I6pgufe6cFWBu}VPf|LuN?0{zWKMqP55{a!}a8h`?5V7V?gZY+ebgqGsyku%kb;<RV*IXAiy*0VzAoj9~&9IUr"
    b"cA(#f3`01-^c%6)c{cq@kSPDj@;)N7{3@GkSW0L<oOX=tV8@gp1}eYgN4{D!MzB^sDj-?D6Egc?dIL|B7%SiU0RKZt4@I>XRZEIn"
    b"2K<X7)WZoWk<1~X(=b2LyI8CV%FW3Ot#85*h&)3a#Zc-T#V4k9KuP~ZYRIPg!?KO<xQLITEzf+^*5*UTu{!)Y$QmC$jQL2oHXaV7"
    b"w=Q4Qn;Jr0Jblj4clEhcTYC$q(1F<>O+<)-1K0wR)I9_mzY;xZ_9<veo7=m@k^i{v>;+1x>N*rHI8@K!ZxE43ql|siYWt8fk&B-?"
    b"qIT~_%&{69kbB(A5`z9>NLN#<<IHQ|MM5D!A+XLuFPf)WuF4{^Aa1Rk>8~?*EV2k^%|gdE%hj+OAQd7aG<VJw$Q`%i&z;t_LEkA_"
    b"IG`pBN)!ic+PBV6szXl=&;cug;#pe&JD$2`+#Y`V3A6dIs!(Ix3TfER+{`fXD4ECr)sAmn<*`4`+!dmUa%J<78PH+@BoGaBfdhj%"
    b"@C&YI;GTI<(xba_qBmsZ=MFL~$UbPhWYW%!GO{%Q^#kz{M>u|C`7F-oI%LRL=4Y{&RSH?x?L$w39sfO`izQe$k97B4%~ku;kcyDq"
    b"tNvs3VCiKC^OCBdxAaHwSL48BY(jZ_dQ=R+!$&Nf%9?+Q8O&QZ&#$jL!@>Q*wIeJyV>nwBgAY?E1HCV2@dP*q>DL29-;eJxv$zV4"
    b"0<%tNpw~O+8o-3K;5Ht5<eZ|EzdV<OQw|k3h?WI35+Omi@7QK*m*4Z&BkEq+u2NJ~BHrL<mksF$7->>}3t}<tuR3c3pSsD6xK%1e"
    b"a!s@YJY8&CQ-WOg3FN#!Lnd`m`Ba;8yU09G>l=2CJZO$Od19hxqs1U2Ysg&|Ib<M?H09?qa3aM3N2N<Ac--j74fykS5Hp4b;5+T-"
    b"$#ngDJ1r@u5b{Tg2rn{6^&&>I%PPA&otDRA16&YX_i>>UvwelGiti&^s#gu^kIxV#N!Z*cVoiPLZ2VHVEXuZ6%|G@wg+6YvCi#rj"
    b"$!L(1VR>q{?J~^hBQE5Twuj7=-fL`_wIlSm@~B`014M%DTw$0%#J5>m|M^sX_t(nAuSA5#T{J9_jN~f;@;CQ+<t%ltUQhylc1hQ>"
    b"H{`hzt9CT~^U(yOx5<BPau#vK?KBz{DegxdGITLk*;r<E!&7|G&B11pTa`d#lGs?kyE%a=Nw9sbDLt4p+I68aLYC-U0OHB8QS)9f"
    b"?05Pl%Z8R|z3)6Me0sf3H#iqlrsX9@LksMmJqw=1O+|XW4Lt3FRk;RF77`V;9v<HFTHbWr#rUHprVbP{eh;JvI^vX3JkG-!ZY3Sw"
    b"p8F@sp+Z?{h|zOF=&p3`NYLiVLO;o>0~NCRE?F@MmVj2b9UhM5we~3ib>O&J97Zo7S}>Y_3^$P>s3U^CD(?ezRdr-9_Lqm#WJI5U"
    b"U!WH<vKYWum3lFiI|L=>0ny?umntySs#o8WZeaPXFkY@H72_uVm*B3}YR0nk2uL#Y{%++~=w;yOo)AoHy`M7uMm5>TIU#9U@RRzk"
    b"m+PFAG)3#<>b<2?B?3^}K*8G*yVUh^ooqF@`+DM{Hv_e^$&EZCEJ#L!Ha}r9T4;%oA#=69z2LO`set3^U50aA(kYeoN>4*R%{gap"
    b"jLRg_N?6Wo*`He_B%sKyFvdWa6|QSQ_Iuj=;oclfoqj7y3|%gfAJn+}NoBC}q62*l#<P6_&org?YTML~vzR(q(hIu=RD$A7(?;)9"
    b"Us=+pJnD$b$sI5`Z%t+Ff_pG>4NANyg*oZNFeOPR(W!060dUdJPwwXrX3U~e?&-A`TJT7Q)`rp@a?IMgzkn2C!G(touK`0`AB*6X"
    b"C>rvxR|pJ;ajI2_#2|a$L=rSL^4q^$GP|FHBH_*OmXN!)ajEnZkNJ0q<Buu&k;S+MiK8%_&o?cv>_K{$8Xx?mW8DDYZ?G;deFhP7"
    b"G~{b}O^Qjj{>aa|9L!Oh?+FtKjBh(C<!+W=@+X;w#&+ttsp=6~<so*+h{!-s&?Y;psUdKUBDaa_On)%)x1vdmExlgkrV^Mc8O#z~"
    b"F`?-S6y(>oydb(b3GD(bl4_bsBBSg@SewqZj)J%4_nH%dZ<wNX0apqGvsc_u_~GhPb9Y?<P+4mGt7Chk&sNe*Y`$kyX|S!hM}rH+"
    b"uBShoz}p&se-XcwtMUz$fi!?n#(`I!L#U62-x>BfLujc#kLDDE-Xg0QS}OoJo!}T2xv=KfxAP#yJB5BdD^+esmZXGogvQymi-3Jg"
    b"m3sgxWnjV;w||})CnVCSu<88r|KxU!WBm)d&-&eX$mw~pIsEkywM$v7`Ri_>#ezarAxrhUUP%ap>2wDAB*Pfv{1)Mncf0;7b^i<7"
    b"%;^mdJaefUH6C$Zup8l3ASPeAejUj2p*@96$K|wn-Jvxse$6bQ&t3j}(Y^>P-P|ArqU8ifkuE{cdG+@%g5s|A=+k1K^)PVXtg8sD"
    b"e)K>JqnKwjT08jx?ooMaR9Q;C-Yj$H<9ln#%-p*Ey$Yf;X1E%1sCXs^#6BTo0w`w2eML-7aOmn+hBi9y@Y5zha>mIEl)jXvvm3Vv"
    b"nin-o)B)|Acj4J>XVgNpiJfmr)C598=h3W~j`lh9U!|Y|E4cihvv?~pZ^M3itv4D`2ZIX-5sCuIKGZQSeqdh^DIV2k-~3V-zfOfT"
    b"GX}X)Lo>odJ$`cKRP4381!c5aAI%Z5+T4$FbM7Hl#FI7RmOR?_&m+M-qi664#xxM)Ua3$$3eOFK5QoDjo_Yi&<5eD<p0mBs!@=Pk"
    b"{ylkv5J6o|OZMv%AQs+InHP;IaRgk(;gNlJRl6;FlAiRQh9{<z3wr#7i)zxBLX@%7?Uv`7oBjykYwp@Lv9N0(NNx^BNfZY)3-7`("
    b"l(Fb>M!4U%FkjIGt^@S6DPe;ZsRqh&>f~3+0%!&g8?6B}XyhJxKWkPHp?p3t#ARiQi=c7<IXGBf5bagC?3lzAS-ug00O^+^;&TM8"
    b"+oCCNm?6+Pad6OMF1|}R^-si{`p0*e83t@N1#ZpE@umA#li*mlI}R!aj>}66&0Cgt@K`~j=en>oo;9)<(J<9wweLfd-4*Xj>{1Nt"
    b"8ptbc$vt(wzBVwQzu{ZG;@opuAq)e_!dq%UIo?v%5fAb=hqA`H>_)_?%b4gSt%oM0c@&HA<s>>nDSm}WFajd6y~4=<Q{5xqAc-pB"
    b"?Wp$FbS4RJ)~F{`l*db}<xNS!rg|uqkgF0a9Q4nDUA+tXTh+Bo#y`Q40xz#yZC=_$CS!_cXpnOK$0Su4lpAWkcS5ULc{NDyjXVSt"
    b"7<iYOjxYoNhF;PF^zi13?zaVOnQ3qvk#w<wEl=u_<X3oe@N7k2_P2;!Lf^yl!_Rb*x`K?6wT8C|{CRhndWQs&bcki+eB$3^kZ*&F"
    b"%wmze-aN4_;Yb1xcH;wELqQ|Nwv4x~r5$nwHJRU;I4$at1EOo<)X>~mP$WpKwoG6vl@I)8&?VjJy9RC~SS!0=){_S|E`TkmdV6nq"
    b"O81D3)TY^`3KSk%VuD6{nc?Zmqph6nmlI=wr+B)Ku&1+YiDk2HN6*8B>$naer97lN0yTsdSS0WjK_^J-g<Rr&k<c;%l@c0oXT!1N"
    b"jf1u^FK;z@g9%5Mgh7NqnR$^7Jr2+<Xx6Vn|0TCbO7t}(;IQvElQl$aL9b6P=$OPHg1Q>YJnRs?YN;?M84!hrC5@f_S6b+syw^{{"
    b"nXz+Ps50fmFzinpog*_*s{uKL%$r5|gyi;lYv&a4rAk4uBXWt2r;OPW6<uHs4=ptXQUc``v%!?Hk<8DOT$Eyy2~!P-?D#b7_kKm1"
    b"mdt=h(r6LFxS>Ta&@_{#*usl2c#{;Nwz;WFS)V}ntfuYmap`Z%#T?@|^fQ+vtHwzE+&{@o$oF18C>MKU%H^mMU}DRhNI2PWMCXn1"
    b"iunuVsV(|3u}E7KAPJW6!jx2YOv00;{UqKhe+^}l2ZP2G;{C}YGu!_h2Wo*TrzGiy!!@iVcO5uH9~Z=0aa^)`4N?Kpyd6;(&Ee&@"
    b"86GjDeI(~BkiCv7kVY6K&#)Ay!ZX392aG!T3Yapko)f}0*`5W0)n5WKZPATU{ES7M+GqqI@Tufug-6G!ue&So@-|x0TzFSH<(U$o"
    b"f6vo8b~IL1=-;VzmXpv{Wl9?tZG6Br5!DS3Af9uQGhW4YhW|cWIf8~5fi7_Ha{m4^X*3yh5|!i$^Lmq+Ek}mF|LOVTq;B<rFFoqi"
    b"xo75>K#JF7?+L%TIuo|zN%A#q?}~p%8`QX~<*XdKcgRCHLXresWC~*LhPyWG=~h8bM_M%WkoDCin^S6yH~|1_bkAAh+eT{?^FM}H"
    b"l~b(=L^wyl<?<up#GB&sa(Zk35y<+g^YCDsIBb@jWO?Q`RM$-ozfW+YnPC+{8b+*0>h*rNkIuQlLs-Q`hek-z@+q`BDiW!Pk5@jz"
    b"N-EH|U~FOs0mge$!~f%KESoUJ5=0_*o#}g1o7y`RwsSR5tY2>@rU5aNQ4VO2=1kHt$i@tTPjqidlLU+*T<R8B7V%p#fvKB1+fEoX"
    b"DiGm~stN=Vwg#23ec*O!JJsy2c`*ogbi_s0LJwl8B}BN8b*c6eXY4%YU+Ui+E%$JT9h0#mn-HO=48Ny-4`jwehRxe>p16%R*J*m$"
    b"#B9Aj*dx?rh*{dX$d4yG_g<FM>1H@{?Q=v?irH;(Y$&m+FKE$VleaH^Y+>LNqgLiMNe`Jx2jXa)$yr97{XIPGNMBiTp=%4ii$R)o"
    b"7hcKgJIrLp_S-0|P{f$W0bjz7rkHiKJ>#A_YO0taQ(lE6L;@%~ZRrm*4X{eG64lThqVaH99hB5gKQDoRyvYO^4N9iHQfCR7s#Zq<"
    b"G0;>&1=wu1>5<?WFToW05FmnS`)!1%1E1?X8a8LX#&e)W90QI4>Gfr01e&gQb%r~gMg_DKV)WMoAhHW&p$V2^EPW4gzPYvL=AmrG"
    b"AN&cE6DZr5AcL3b-Xpu~)jdbsL^wN8e4(g$;8gj1MJpt;B|mS#=~KuAugr1(kXL68e24-lOcyzicJN@6lA(~m4pt$_aJO9sOex2)"
    b"-P2)B6;J$gOUTdug@L|1P+#z}<^DCna@SxkBN*sq#O;_d6I{k`ToCn7(%s+#XMU<ijH0);*G0AVS9$lHO@IVZJ|!NP<53iRa=~)("
    b"949`fcZgNcOyTwn{po0D^&LQvzD7;xmO?d-E~OVUa*8OHud#*Z2mJ_>TPhKL&d!Kq{HTCUzI*>3*C3;BTFj_+J1W{(^yS0IG6*K}"
    b"N=*<bi`%d3=VULAWBQ>eRwl$JDLFx{^`bGX$?>-re?%fk7(b}$na(+4z2P~{mcW)N9{(xnY)9p`x?ci=Q?EdyRV8ilt?+xL1ahHb"
    b"ZMp5O?(GNBW&q5t{E=XG+oqvl3La*7*SG<}uL@Ivs`v)J;q9Bwbsy_2*d$)|g~eFSuR}Xmh&XGR%G1AcPF6aAje@4-tO6>zpnH{I"
    b"@up62UQF<!?cN3Vj(=>3C3bT8tyscTB>*CKC_bJ6a3`Fe469(?2NoPN4n-$1rx!O(j$wyB_qRAuxd1)w;3R8LlUm@g;FJ~*OBVS1"
    b"cN0n+A*@acD#F+eQb5;-W~bsYBe06(Pi9y%N#0e|eKek9FUYD|q+_=TbVV+(*q0b~Q-0Xa-E7ToQe2fbH?p+FVQx!{1nzy=N`+EW"
    b"S!(jjgWeVs$2<`{TJOLa2w_lk2%Vj19j^Yv6FSlVD#S`?5;E?9=gNEewO*sVBj`EOXRNr}cb*&itcW(5x4x18l^eZWpFE|JI<sD?"
    b"Jy`BSWtfO*YJ`q=0{n*Ax(3Xv)BE__>|ya&0I*QuHy#*i$ED`0|9nhE>!~E8`OE?g?#!&CozQ4rM?fLr4J?*wVi95(^0$~&$eb(*"
    b"7Op>Tyg`r?Oz@iPS4jKHA$kou5EW|QsugSof<A5Sf`^ZwyyoLiT0b-J!*-W#+wxkZG3cH7{YH;GUoLSnMGsH__rOq?Lh0b+StTZ<"
    b"dE5JTt`s3)p)tmHV)$}2a&O9o_;;rY3&Fm%ubiQcGx*|9_Q8}7GbV%6*6?Nu&R4Rf*d*~3WQRz6Gl0uLOrXMFB1JW6fyt7oG!{gC"
    b"Uv`2oQ8_t50wWEB-z?$K$i!ks0wPKCH!jOi4)VZ+TgAjxeg&f<A<gCvHImM90C}>_qIUKO^YJ7;_&uWLV^grU`oG5urs@2$n!x6y"
    b"EhUE#HpBe|x+!~MvGX2rHWlLRhjc^faeUXy7MvO%=&O?`l;oYSb{K0lwngb?CDzuJYz@rJnPU<l?x9GGPGK&H#`q8{4}U)XVF_OV"
    b";8z$ppfCNk&1oZ`7g({%I>!nw;4fUQOSjAF?ENaYmu1wdlJNMXbm}c=z4sIAzsHayh**!8MNzhJgod$53lSooh{9s<>$6I?B9QR2"
    b"sq;;KatA8hZO^t=50)vrb>O(f(d>_D#3koakI(ik)F6=_?|#+OK2!yB@VaI_#<1Kh%eWgV3XeVSHnp7Y!1u@7--<9L#t#R+$6J~6"
    b"GeVyt?oQ32FF~Wk`*7yen_H^;Cu|d53GNp176BwkjFQ8Whui<2_lXfglm8TrYb<x-JBR&t3ZPUu#{b+<OsZ-N+;d&2j1l~b4)6N-"
    b"!C?{m=hDrGZ=*4R(e2(v2onO#rfD?bxfd6+&0)$s3l>iaX$BCmi!Hi>k36?i>;VW@gG(6txP;3`9VZN4!G8f_AS%*yBFXlE<NkD%"
    b"|7V<JyCmx9I%@hEMN9uPf6Fw7VV32QW5x$$f)7;{NbuJFw|d@i6K0|a?}Vj@$N<GV>-D_L*^AR$omW_Af&xZ1vyqJKv>yJmn{bi%"
    b"9q0d16?5qpcdUoC)Tj6W!qV?I!l2)!KK9>io9(2jvH>9qxR#biV+o}F76=5ezOdoEjae!Att{J$X;2waV>pxB_d?sBG$DD_nEb@V"
    b"3JMjuN=ea*C_CRCrW^UX&tXO|dG-zO<S;HSWf#$;38rXVB<_m4yQ1$->d>-az9i`m3W(uroU?_{ah3TVdnDjWaLK+}pzfW4R^ad-"
    b"BQ(Zi$FvkZUlp9Q*kHX-tDALjTGeaW*BO2~%zUAmj@^W$ITPd$37+G(%OVCddex{yN+Y&ccjkF%c%1Cn5MBQ1Rh#6};6A&I4p@el"
    b"QRpM{ibPU}0Vfn=38?ajgc#Wk2mySx%g<zCm9}PF>)*o(Il7nW4~(%<x3%R1#fhuC%QxJ9|6tsEkRL>0Gz{l5Y!WoNF4{pl*{K1i"
    b"TEHFYnWf<QW2PN^ywiSl9w7tIxsB#QA>s0c?VKO;_gP4jUb7^Z3h~dkcqxN9>pFNYOEuYpX;A~O-0l9f4W(UP6r-?UO<ikr6Ab+c"
    b"JLwM!Zs)S~h&^4to?FP4@6mo9salRXxWhmQ`ZEB*P)_X1w*li!QL5m{xq>nmzusp3EklLxRa%1FvUm7mP=dBRY%o`C%GirpMfrex"
    b"r`L^=`;WGm(#P{^Dwe0_Xb}SEwCrdl`5Gc5HbTp(Fdh6X`%DIydia!G#5=>Ufx%iU4mBq)-=v%94KjV^13BuUB$s6=V4i>%YLh;l"
    b"ul|y<^!$<SRM55ufLo(8nB2{;be#_sFDs13n()or50wq**}QS>I7f%k8&qS-wTV;#s{`+oYk;D9VQ}nbt8|`NN1?}C+RE?&D-tq@"
    b"lYP(zbd?-1ZQIChPnKgnB(8<TsiwyZV5i=5&$-EEU?W8~_t823SSCxr)XhaAQKl@;ajwcWr;B3BhB+c{Pmsvs^9dzCm(MO~M8`f_"
    b"k0$jm$z+%4?~chRPeFx9kD#KMT|RNthteJAd?;fCA*kwwRWe6l8e%9S&DC^~cUBPIcLAu7!=LKq`Hyl)p1NCF-4OmeXW{s}=3*G;"
    b"tDf{smbUavBqkQ`BSzeBUNy@H`-a;Bt%v&U7WG1{sPIib#4;amq~7?A$b^c1|B-AdjlU5aBoG?56EzzoM7fkoHT~!fZk25O7LA2|"
    b"Q0_3{lQRiiYT|lTbS`!b=!<(t(X#>0aM7yr_ezorpZxH?lt3@i9nRz14x*iKwc{{cweUKaZsykElzV?t%by2As<jcU7@#hU`y`H_"
    b"m(dix4X?=|_{~zDqBA+kK5y=4sP}elX$hnfmeD6cd06E?oU${yY%W?jTX@K!g52fn;93Wqnlf_Va+Pf{7K)c2wJ&Bjf;Rb(f+?(N"
    b"Pe4u`f1P1QK@h7GkP9H}b(+VZO`bnnFt|UHA24fD23lE+XTMQRKG+GjTAwNIjM0S(EoY*`<KTA6HLiz^JLg7ljl5|}Xn{|VShR0B"
    b"(fVJ_|F0`Uw+qP5)!9UQ1$N0}3#qlZu7A)jWLDCyP-Nj4DAY8xcmcq!_9tb?!Ja;D|0fMopU})`K64TERvBGg)atU_AGl)FrvCL)"
    b"$lpcdnaj7;t=suffWZDL7{it}l#H(U#0(a|MIHdJ(13#~u9G!~DaX{X>87_K<sx)>7~5!Kr4Ob{K0Xs8eL>xoARVLa|AJS<%Sp+%"
    b"sAucG>SJPZL8>FKV3XKEb=}_RuBb{{XeumNJiVdz7G?w`OCOMhX%dQM(3aENPt6c{W>>A<!M(bFn=cM0m~;4=+HI@tISiTsj1#Sy"
    b">}<VxtmC1Sf*9W9!MSGilK#Q9A7}#S<+JgW;Tvmnf(it1+FjI@)bHHxM_{|F=%Yctu}rAwFwP)o;QZpK9-ZQG+?Mz+=9jU9vkiUG"
    b")zhAKE=C*KP@QQuzoB1I<3U-hDw-(ijd4NETZV^`;hEN)S0g5#8&Uko$IpXhuY;T?UJvQeI#|vL;!^q<I3BGuM=D?AqLU`)h8^Lu"
    b"Fitz2-7>@pT^(1)7J4W#lbRe(1MlI@zj3duabw!TWXeh|{kt7##bu%%?jV6_Zd49<m-mGH8Geidwz=`NQf+gJ#9luotWGAC_1kB&"
    b"D13{`*v++$s;0;&khZ8~bp;m+TsXO!DJ`7c#n!#Do#_=$h4p{}4#HoaM=TKyS)sK5xK(y@DO_bJd5b0@QQiJ^sb|h>|IJ336BKPb"
    b"*E;Jj!G;-z2qmiwH>+nvd=ijUuo!3PM7;phZk;o-+_|DogL(+dEX94TP;sDT<>w0ztq)@!6;8-bnuP>TF`T3KH9Obr?$DkS9V-`6"
    b"ySOZp)F|oyl(^7|OPMmpt_k@bm2Y0Mm}onh>m&3*^=AuRIPTAUNEpWigX<4lr17+oaEhQ!oE^dnGiQ$YM&J)`G9J1c*v}SF=h8<8"
    b"5VZZx{b$9gR_pT4S-M2gvst>V9AzbcNXcd|k@}B?Fj{t{|GT231;Kr5Wr0PO)8wZg6u1`VaDROUQgsA&e+bXcGEJ`aYLEE*rXf(<"
    b"k3SF?AR&q=@n@8?XHC%CIdKo<y7UBhN9P#Az_2LV&$2}R#y$c^|8A63=YUA#r#DJ8ItN^p_!YrM?i#cDP5lFqtwuk=R_AGxO=_c9"
    b"Q~Ee+$xX`xw=vY0*F%a^y!rP0tiYz;%fOS>p-4@8O0nfbOa@|O8R4S}AE4$83E3a)xUtuUjgS4m%9zQKj*b(1=5%|BHkZOC+!=ZI"
    b"p}lp&uh$@()_9y%0lMmsL7T|@lG6RC!SFlN&(mBB655_C=;Db4QYEjQ9}5F)X=dGh7yu`;a~lp*8-AyAAF56EKdA?y69~GMq(&Cr"
    b"{Q!0FG0e@}wDS$B|CsOKosN?QOuFubtea-30>Y^9830Fi)K*g;8ZUkUrodUOcR&Giu-f@k=B{Qqx{+I5+=Th}@ra-a@(pvyj*mRq"
    b"6A`@6F3`1*=E<}hhH@Mjbau~0+&J-&Nbay4vXE~g+E3Vce!v~Bc8>D@kVE@Jk-YV&v<DSWL7utbdBj_$xW;l_Ne$-InPfBGwbhXH"
    b"C^;mwDz?~rw*j*DpG=sQ`ui)D=r?(Y7!=UScehKpl{^GHs6%cc*-Px?I~*2i@ol&5sA?<nQRAl`KYHE=Jq5T!>Amt=Qmh9NI8REJ"
    b"c(ls=A}s)b(X{;`3?(5{n=2!Q#XmBeU8JnS^5P*I0GOr=_`p4leL=DF4aAVX|E@(~;SK^v6IA&^c_0o<^3PDf$yA_wmmFmHIm0PO"
    b"&HbKwrrDvEKTLj}#st7=l=dh6uP&TFX3**bfvbi5w-|M6!Vdc*#*md09NrYYn)QcmK(?}8?ciFz38!!eR_#MUlA<6R#O{E-CyPXH"
    b"L`+0-WQx=Qv)?*=G^(miGtFwzS>ISv#l`pN2b>J!v*#ktC%Jkj^<n%+SO2EX<dULHB%c_|CCO=>sQ2XqcWn=Qzu0^J2>mGYLTT@="
    b"nBH)?{Fgv;*co_WxI&h{%>DdLCr|<gqI%!$ka?3DVjP1ixqXgG=8zqZV&BrV=m-(T+_!*^HN=Rk7p<EU5(;E}vidghQ<p<6?AfpG"
    b"7Df{pPLs5lU1}c>5W01_vNvh!Nc)P7jf-I{Vxop+?8FddcYl||j{1`$4(ijHcUTy!i|9&p+OE2*d&EQ6McB)K^c|mhspWv8cG!x6"
    b"+K)BT2zwig9-#NZ$FGi(soT1ECjTm3lV&tQ4#HX%xw0J3(zaDj@uZkkA~uSQ^sH2y+-{A2zRxg|6PejU&-Wv&=&s^Q$Nj+(XwlVm"
    b"?9;uYH4p}?I3ztlsb~E)xByiyTaV$~3_2U4)3h&ef=HQDY~y5yWG{vH>O^jiGRT4?k@<FrWrgkjgEYdla1E;;)mr>iM}Az@j#=gE"
    b"BzynbOWkhJ<ebJwNqzAI*EEz~>-G>aIR}!3Do3Y~;Eu#pdjjChKLY-wcBvFS{4n%c>RLSY+6Dd|BeB6uXjI^B*Hv|RU%vaaKDWwg"
    b"o`ZWwRvzyTbc!?<pU+c{-3)`6l_vi)SmTngC_&{9(7NgWqi`3e&e<8^V|C1a+fQi?yO|!Vj)ijumF@)O#Tq_VX6`PF_h^{5g=dGz"
    b"k_VXY%9N%AB6XUrnk*;hTa8HBzWdP2QlB_-Zy@q@)(U1*%0I^#e{j3Z-%c27AycjIf!E=s;!oC0Ao14B4{H<1v}X|OJ6^o>na{X3"
    b"j&y&b0Km;DH-Rs-zq@i+!bT1C<G3Eo^J|AL@PLD?*mo>x3rNJ<Eql9i#}AeMUqlXp`BWpI%idHRL;~x$xU|wFvkE9%{qxQC3Z7$W"
    b"R^zVlbJpLl>U8P`%n%$&O8xFGL9C*_Qgx3G<cOG~ZRi2!4I}QTT{sJ|kIZ_k9N>3|1B~X28=-LBV=rd8K2Otf{tEYy7cul0Jm+r@"
    b">~G`~<j3~U<z9cKM6@7jaB!=}qb}p7?c!0SRvRIwwC;<bH7fiw0yzu;DMxr?EA{7TP%0UWF63(dmi9&f7OQE6aY)-F2(k=_sBPa0"
    b"9GL8%kuz~(jqB<&_c4O*k_;V$4m`xh5Iy+;ZQ~G!2zy(rcSQss2v^S0ao^{J53=>Xm$UfR$jUEEc;$nlRgU`@M()kduuDtS;y$Q9"
    b"#QbcEoCrrQiF%ZwVBvC|L$%yQ>}IB|t&)Y&Rs3Lg513+qCMKf31}^c-Z@4kTSKdq@pHlNf5>j|K$wVnOf{ok35Eu9!yAKH?-#RSM"
    b"oBTAJtrHmNbpcx7Bbt@x$D?l7fV$D0M+kNTll|57{}Gzj#V4cSu3bOkIeYL%0I%aFvn6d{kh!WFA1l)mn{9#0T5iBl`-CP&kGi(n"
    b"8LWaJA}2!hu9h!}dC%MOlkitJoGOik>{uo;;-(t8(Yn-1g5a1*?1n*Rh>9!e@>rYcdXWBBaiIKV^s|CU`G)F4C43_Me?45bNqRuk"
    b"UH+o;*0~4xT1_zUw0Z1yjj+b0d~abgh|E}SCoq4a8_muOe@z%DegtdNMWOvo)<~Wc-43ya(Ag07Sq5?2a!vC6y9hvZ^`qS=$ZuPq"
    b"El|}e?U@XRsn!d0AvnHqeed}B<`AC@3=JP&zNKkfGgaVw<fPI|kA?u0kgN}XB?#B#vkNJkj#g_6s1Y4n(?w%Lyt_yleRu5EX;GN)"
    b"K25VsUo6s_?gP#L<IEGum`zt80-X*qMC8r^TJHt41U^5?85TJkkl{j5UAa;uC24jCx&ynMEryJ!J&XsU9BkGGwa)SV+oqcC2y5yu"
    b"-a*JW3E7Yu(FeOI4i#;EN2rz#Nr1;!ML|Zr6z!|m0Cq~rCLRS2qnp@0d<tMJ@u?b*X0)y&PD@Ja7!|gad)QFP<o@9D^dTX(EhrI5"
    b";N>JOWdbASKz~4elKaGeplyEg*}9FKE}bNHMZ(p$Swui8Y4%n4YcNbv@OoUngP92{%|!))S)9Z14!9K+zJU)-fe7{rDMed_-|!5G"
    b"#8dhbqLSh+N{P;ik1JOFa^DDe$}*!I#`wO3V(bUq7ycR>_X0&tz7~`#N(jK-n5`HB_-p8wcH?W$601S9ThYrtjav&*@lvZ?MS@+>"
    b"#r6scr^42Q0A<?5RXWNBNRzlGo~e7q4@iFbpdBE>nL479ela|6&b!^X3h?I1AyGuq6%>%Idfl+FR-y|Ow9L6+ew@_Qa$>t&6@;p$"
    b"5s2-T%Q#pJk~zs$g<6K!C^;us3Ep-f<C|~<4tSfg8ZlN=Dp2xol6P*rR%%d2rald|3O8paTNqsC|H)eX6829>s1X52ggI~xiqv+9"
    b"i*S3e*B3{E_*CL@I4z2XU=f7kZgY@{9~XY^a%@x#f8L8@Aj$?0e_2lwcFUwNPF6%mGN$|a-aG$dK|qw~oEDB$x|Ldxj_NK1K(0cW"
    b"m>l9C-+hYy$nXp1KFO@OgCagX8C!iIXMoed6|H&?IAW|lwsMdmw;fWgDoVuDUWAfWuQobxu%z2%Td9AyCfg&nR}npNyhml7Qwb|w"
    b"31?>JO{0x%4#;H!$*T5wziH$zJ)@@>5z@eX;l34=eZe9}@iC?TqD~Vq3#s<i66WaLHXq!sBi+8onD)K-Cq=8q>MMA30q}JHyMkKT"
    b"^PvaHh5TpXI?fB@W+70&glitpKJ+IbzqZELSo+P(b#kH;EyV4V-FgP_x>(N(W<nRCadwTw1_-y;rhW$Io<*S}RUE54<J)Co7-!+Q"
    b"a@hf)80H%6j7+RPqGWe&H$FIS&fenp!{FH-q+j*KfACOC_F-XO?^F9(Gvy5vGJen<=Q)X_g@|_?$nZ35MTa(RPPmpudw`U1bve=K"
    b"{#)NUlT4`(z^lMZi(x34v>wd-!XWt|C`8D!^~2(^7JE#t<;VNN452hf%Lnxa*m9BOBzY0JT@>SiNYnLH{n(phxXX(dJuj<(RqaJ~"
    b"T%yeT{h8RzRsYG+@s=VDeAHc_7vaT|`#%<hC*rJ6ku#c*K#}>T)>R_;pU3q!5VrNv>$l?%Kh^+y>|`ZR8E(F{P0|`IMcT-tIW}&q"
    b"=>|F!2ZCfs_5Y}Ip(a`u`GR`U)4Jn;zc92iN6RU=NQLnma#I#wPOPWEF(8H2LspStlO4(u`yBRb4tjPHSz*a_ITSEV@3F@QFrqD`"
    b"LAezU9mN=QwljflAlunHYv^S^WY+c%C@29UJo>I7i`TLfhNyBuy+<xx3VC??i!_p1_{4S*tYFNvkWHS#h7UMda}5{6Gj*x6Kt5F3"
    b"Fon<fgP+{RjJEGL5133e56lcqFg0=ZiXg*4JliyegsKD=(S)gc`(pAmR6|MEO&H*b9DwBgL!<f?Tmf!Z;ORj84xSW&s0w;AI`N@H"
    b"w{^)55T`^B=fKMnXZ=x0LJRC~4&aFvRV6Hyy?GD-8|Z{525y$oSnm~j`1<qfWu@*`w6okAns+U^mXWIZI5mqqWAdWqed?CoFhF$8"
    b"S6)3{sY0RhBG%kpP~(e?Cy1)}Q+5GhQsh-m5VY1=Z>z1@N~ddhZ)~_kG8wmI0vNo+Mg@i>UeT7@XzL^Qf0R(5Kz`t8_1i;^q^H9a"
    b"HH8?Wg<jLTBeJK~Tz{yk7oPK5$1U*<7HOHs>hKn;C={>np*_*wzot-o%FF~?B7lc33I&{&gHqQg^VVGTcCGcBJ;_-tR)ncKk$$}q"
    b"m!XD(a{h*tS}(8KrxnkN!<h0)B6umH;sH*jNM284&mjZ?ui0U$FAw;(8eddF_3MDC>yBG%g|Y+Hand{k7WO=zF}ReZ!SeNBf6i-v"
    b"(&UMv_75*H6>p7O#~6I@AWY?vXiVA-c>0LkCkbi2RN)3#g5k$VgLG?qY&O{jSH`Oq5$s@J(&#R4O(ni1Es^bk;b+FWIr-xdVWYWn"
    b"fMyW(f+y&Sl*pk+Y82o0oUk~m?GQ?I-C}+r%GFg2xr|3f?U+gB1pmLTqa?z$jXL~UpcZ^?wS=3;>gI9|DK`valTiQx^QZ#iYb@*r"
    b"%rhrr{6QF{?~4vD$$-{)uXE|Thb<i6t+gCn{5dJLFDt&keGhbRlfXWzpNQMJ^nc$877b2g);h<TG737?4Cr!{E=oCYRYPO+3{wuu"
    b"dZ1~VRiN9+MuC+~OG(>94tMxIKSM&{w*sbiQp&%<rwk68ynt&z9P@;82*Fc8yF6udmW1HFB9rx&vtM=ikL<lx5j(@gv11>LVY+Df"
    b"uIS=X>O{tL3mY&&@TkUa!-`JkTdBuMz+6O^`H$=?7j&Fbf}barD>H!Pu!PA~74EGv7Gnzh(gspCw3&Ps4-vjuA1&w`WR7cDj7+uw"
    b"1dG(T9>*<e-wN00bXkXz8uZ4hU|_%*F??XtPf|yti@+ELC4ix`)MI?RGznC(;kw^HL(f$xu3}D4!Q8KWgWi`klp7)qq&hjWB&}{N"
    b"OU*ibhDIyG4&|}_7P@-viA-dCcm3V9@yB{rXf*(-w%aMqct^f8Vw#A~^^<_R(Oy>*Cujcjtt~#60GVQ^{x>MgNe5QB@-BOs8@NtV"
    b"2TM9I%Fdg+x#=-^U&P?YGef3|u4U`qQ~cYe<s2VvxeIo9!!l9WymIvWH~=kc+W}NtT~k%%u{^pdNFMxUW$fbE_C`8ibXv$=xbJ0m"
    b"_yvj(;oP#U>-EI^Ye7>G)?dThpTRDKg#zuc_dw9l*Ll#;tT_EVO#FdB*VZ@KG+B+$kp|Z8HPvpzP&_O9tXA3SToeqAYN6m&f4N7W"
    b"kJd2$d?mjn%jXtwszO4tPH3GdR^|3RGx4WDO!9#@DIurc>9Tc=sdEL(yeAf#-|jLe&zlmsr%4{&{=vm(d=G^hgz}l9eNn4D2Xr-U"
    b"y?pN4m5yv|_ZC!}@i>gELM0O1DM@F_hq8R8jMGh}sBhVEst;_%<Jif^Wad2)iZ!k-PzSXi0{EU6NuNUW4{Zq$KVAc~jske+Qjusz"
    b"2Cp)uq2D?Hg=nQvo1_W@H%+N#nNZp2fv7o&!^PoIaKo}z=hN;OiJ!cg%oBtW8#W&RM%a9fVk|PDPfb&?0<G!G6BnDxP7qpgj`ODt"
    b"3UQz9adnewPh3N)taxEr-1JXKY3sis-0uS6k5}&bzoOL1NoThE5~_Pig?A<vtD5(g$Q7g3x$28*WFgMaMXMBk<6WLXj!*IV5gM&D"
    b"m|YCSNGYFl%o#?ke6zhxCV|}b7kIT=zN*HSrJRw_pghC!igYF_3$tju`5M!1>RDKBNdl^kMFo3Z=&Wl~{#IZ;-#?I|8w=secyy}y"
    b"vBLz{ONSNvKPl}_!dXedq*>i0Z@6%?UO-u6h|VcJB0JApKv#(JTQ&f<<yIZFOx8z?r^ti_dcqfsa|H$MRedoeiE<*%(djHgJNFcp"
    b"*Pymik3|f+H!;yk&X1;5nl=fA&XybZ2I1N1uRAO6y}}oZDRlNCv^HL$1sm?L%X;!;urU%Y%up@x@qw<Njf`5kd%d>y7m$h<J}H>7"
    b"Uel~BSV5I>nr30~42om^q59~=_>ck|1h*(tHhR-C+j)Yr99g+z8#d?`FG4}}p}U$YCARcq>%k|}&N|8TBphII5-sAu3`QtS+KtL~"
    b"N!@`098Tor0y|cmu(D<b;;;ntrX3$oLCe&G%NX3#aE7gf*?JoonpV7AFgbiKKI;1L#rSPa2AEKxZoiY6aZWK8<yHMFwkU=Z8}Ul@"
    b"PSD;oQ;9@e5U-bm8p0V!BRxZr6Xw|3fy`a!bzC$!=xbLs19Y>sdmlcZ!!M$Q4vXhX9vbeuWDIOIlJu@MDpTLz=ni0i4wzwNq3D%S"
    b"wg1>3k$g3ZLnSbJR%`F$kehV-vZBe+AIyTN0#4cN^uL*c34GEMi>`!nM_8=(&TRvK@g>w!SlxEf^$w-y3K<bbhD!K=6><q|E5pT1"
    b"|5kjChwO}JCf}<wv67AqTjD%tNUzyRb0hHUMJN#2AXB5$`t09zA=`{i>=K5@9IF0^ITT3nFb)&!v+d<bsGc#m>Q^ed#t`vBU5D8;"
    b"$|nBlTPb)xT!nBI&g}75Y16R-qP^WAH<>_XmYB1im<jyL4*=YgOY-vuyp{Ezu-MH?v@=)~xR6jHzHbD%6W)DMixDzr^%&-FQ~RAc"
    b"rd}DBJ$hJivQ>H``yoJ$KrF=-`>XP-#t6BDE{5aiZEBk_i;sWLG?nvVr2T9@yhktsaxRo{i%agY9`>3&ME?X;w{4GU2S2i8vJ5sN"
    b"auZGLe^eTNqQe|WmC9ghco^}`(qaO!K4Cbj6nY7>ms>N)EwpiCXCnsrKy4P~QGvz6<XznxybMoz<@e%mIl=}KiB7o?ew(16ue@b$"
    b"tMrr2DkYLBlrkGCxH)|;h*8%%d56E{wj?M`Cv58NB}PXAdX!XuCc4f|pmqP-UEJOg@$u$g9_wC?d==?O>!K}-;FIl2%I!^*gz&@-"
    b"I1LY<Yp^z~bzgW1EVNG+!x7OO0?$_C8YDq^yLx)h-F@YBZwHNuBv>!6%cCfKc4X|;BOYn4h|Bz8F({J=AV5*4JmT+Imo#1edAKB="
    b"7FLfuC)37BcZn#YzT?XEax%X9jWVLI`e&Y6?d?H1#w_f|!X2Ka?9Z@FgE*G{0h&1S{3ze{;dd32@eT`zq^9x~#oODy7i?R0Ja=gd"
    b"YPQ^@0$Y$i?~M$G*Opqj%R!9lNUQZH?O}l5oAy_Yv+p-F`%~qZJcYq4|DS&i++jLM3jaWw0$t1<cR95kQ_}X1+Ku6viGyvF5L6?N"
    b"r{E=*anZpa(oH=LTDriGCy9jnHgM0d4P54$sM4rbMYlSDR5<ET2}M*~aAe@54R@Lbz%FqRrT{I>6JeqYEi+uYa0z%zdNF@stR#Vt"
    b"1<`>_ku1x11K$61pVsze3ip4QVo-_XYsp08D)vX+I-O2#gW_0zduh=ye~FfjDvRV_YUK9~ogcZ%K@=r#E7ZnFhv>3%*F6Q|x+K}n"
    b"<HCLpYBFIyOK#eRE^BTT895|pc;~T}heACnYWgAgH_j~_rqRBm_m6eiz(w_@Y~;R$jXGK#L0^B;5Cxo=$Qw;yuptsA_}<+yGeB$d"
    b"RrJ!(qgrp@{Ffz9B#5f_Ss2Q2c-X9^8a?i|-~q+PF>bdlAi+)vT-5nQH{1rCf$-Qj<RBUkb`s7#h%NiruDMiE(KO{6#_uY->?!}D"
    b"Km7Qm6SDGA7U*0`vc91_p3La>%T>2?`x@IdE03v3kM`=ocuLl5*12WPK4S11q!tWVRn0SO6w3JCsBMFwz}oxz0T^c(G=ls4OIz2O"
    b"o@*6#DK;Bx(ks{Hq0*zRDQ#8T0<#-txZ(1jnmvX*WUfz{5svPvsx+;o_p^ZRnANids`I+<hj7A?6BMj_mWBkla7HXYB0}u2I#5&L"
    b"tKDM-|8zew4PofdAhR~G?&itgIotzQz+*h}4a=B0Cpngx7uC99;JgBQYlL5`uo%v$`2z*ayGiUyZ0-RY@hC{0SVpUV;iP25U_cR#"
    b"Ek%CX;^7=U<CtP<S38mBgS5mQxI$W7g5+D&Z^zhorTaWV78<Car5!Nu4jV}-H=GmOx!W8A?aD3AjxM0lUwE;JHRU7=7*J5K$0GUO"
    b"$(;^xVOnRnf@gSt<;Fb<!X@<qgXRNe)#nN3?9!W9ua*&l&}+>}OgUW<UdW^#K~{?!UL|RPM^BHW+GPs+vpoi-)pG#!H_UpfMeb~5"
    b"Ge<ouqL3Ke#rM!e0*SuR72gIqv<4p@wcTxF)9fDRMb+TezNeznER(o-mXX}DSW>6UhwtXj<RMTNJE7){>K#%Ry+ADkITrVa#?&XE"
    b"O0d2yh^K3j6NtHN#|Xvb$9B-RFGtG60o?fL#|ERn*S;vPxb<h(9oEk4hHCY(5gkTX>;Hg%lj2eLBg$_qUMeN}VM#>h;~q;Ct^+%D"
    b"$3_L#!T{*Aq8I2IKvFP7s3yH5JB%p!!V5lMkPWC{*H&{$4sIMc*B+RBJy9z1P!f1+p0i@v$ckk}n2$q^Ikbx-x@`~@mLi`e;KqP)"
    b"7vcHc-j|w`LxHt{4mxV(eB9KQ|Fr?N7DKI03q#P(btKeEig|XS8?{C-x%NXE?t_$tT?YWos{p_=F8Sq`=3!uRsb9Ool>20+#1pc;"
    b"UMDLSzM>sOLSHe|=*wW>JnioSX5@s7j{yuMLSJ`@iC{v-qarm0U$t^8u?AFc1Df!gqYH<#Dtz$jQ+4ur?659%xxxu+sNJx()W*@="
    b">78%yGVOJpa;;SH9<~d-`&asjKY%m^b>7C^d_I)%oL5#j^jT<Vs0JR!;On}bm80#$Oa_2BRy-qk#*R|;mlSlNfW7zPOA^X&h52j>"
    b"EAySHQig3hIS7jv!v^}04Qx)~TRE9_)UsbQQr9&o&MB^H1|Mu0;hh9+`=MQup%zxvr1>}jmh-=ag_Ti6G+Wr<(4aTgz^^^1CpmP1"
    b"-;)faI;j%NpKYxT0LSa)qldYIC%?O(=V%}4dHTpLBBFtQ<D0wl5IG-EYG-}++#UNm-@y(`xLCiyT^>9{MD>wSa~6;0P5}65hclAp"
    b"Wv5DvzRT~-uOkSU|9js1214T8;bJKZ^>TXdR!gx{US&F{rx#rw4_~}nFH0UxXsSBsu2#lAgRzx!&|#ACSsbVjw%DI`hh6_mANg*n"
    b"?5JB)W%I%c^(T(^d_KdhW@NdN8dk`5NuXn7+gNuGi@b@ys29Ho3DJbE5_^JXHV%ZaPsHEsR3i>;Q?t~?4hR68OalS;Eyg#{Di)|a"
    b"*Z=*3H$RU4vTU5UVmSlaNQ?)D27$~8!&svA>1+S3rPIw()-?kc`nG*s!jQ9T7#km-z_L0K*2E_r9}$r}t|PxS8>FycUn6T1GgdGn"
    b"rUCvJ)YmRMwep*)Fgx4Lp?+)qio*aq?oJ<NmIB)^XJS-KNwb+L(c7)C<1fATsL%tqGrI5I&EHGGY3#Ko)-2&i12C}Pxk~-DwW=@k"
    b"|3fN@1?}#W$!~}eLFqJ?*rZb`x&8Oi4jVR`ERy9JPOguz?!pFK@Evg7m4;#!@f@gG=W9AigW7v9N8Le^X%b&KA-umsj*h`rfqa~0"
    b"RU5SO*HO=ZhDK4URre;JT-8w|Cd4l*g&a<%r4?5@frNKUCl+Cr0G;3#K~TEa7a19YOp8jcojXo{b2hD`;8G)oGuUl+_TuI=$b!{B"
    b"p|sr!83-=Bz!o6%!rVwPnJ}lpRTZM-q6IFJ`WtH%V0y)Ukzjpe_(!rQpnqA{?-$#T!JT~BwsZv7L@$FRV5=X4XzZ!x?F7%OoFG`W"
    b"nq+4E6ioz7X%3NFAC7K*yEDRmTuiy_bi?Vg%h4cTAmx^Dd?{)xuYSwKxJvnbG<yumHZDL}9@rYxLMAX2*7Q`)-8Z$b;1qfLA`>KZ"
    b"9;u?zYSJ6yS`ww1`q(aHP&7P*Su{gmE{UOaGZ+g?3qNLPU}raja>y^GMCF5r|Fr7yRbwW;Ne4#;Zf^o5($m$BZyq{V7FEzlVK3Mz"
    b"NH0f@9vo^?Wn=6+dLi~;xnFoXkTh_8dJ;I^0UDW>T?BNbmc>2*5_c+*NVw<f1NC}~8h7HO%|ermbBTAEg&Fk~)-zz;nrXQHEOnw#"
    b"RDzxM)1t&E?q&p)paxbR0x-+NR{I&NVFaUsx_9dDw9c>(K{RK0Z@u35Cy_5f<F^MQ;eB5`J6`rz=XGt~s8TDp%cpKEdVmp*5-nvR"
    b"dJTq@x7LMB8G2`a=`_fvzJ)Cim$z2qo!4_giDx>Gfipv7?bvuYZG2K<7;{kFUiFbR0tfa3YdHaT5e#+YKQj$q{fpi0JYkRsfX5UV"
    b"u}C-WTEM)-_ZyUhero=<5Gf%9Idn=u(i>lT#*pvueX1|N#aDBrm;C=|kH~Ydh3c{>3rI&mn*mX3%)5ytKf$Owp;UZVvZ*8Zk~LFe"
    b"<tUjSqyNfce0^ty-m|PLv%$@NL{e|Z(HaC1#%1faZs9KAMh$k=;Rn#~|0*1%@tuYPaZ~_^a1-4e^P+5Co-P(B$Up4FbPxqF>r7H^"
    b"-+eeCP#V74ed{GO7F`w%miVrP7)`p-2^3$|Vq{M%X;q;B6Nb*65YDdZ1P$+}+uP3-({^4fdoo+puDgSJU<q9w7ujHydS$0V{tFu1"
    b"32Ke=?CDCWnODhuwPdSzAPx*u3z=N^gB5C|Q*FCZ>e~%BMmS*r%yw>j?`exZ<C<6OlFpFD%#c9NUIx!l`FA$r(<Bqm*N6ephdf15"
    b"7ogw{K&To_5F72dc++|n-!lew@O;8dTudv1xbAW#Xze(_wA?MJe!}b;B&n&ZWSBxBm))5S1)Oo5Q-Xi3g<Q{g{ll2+^JM32gBoDL"
    b"Bmt7&GGi$3Djt|OJWu#9WgXwaZI?J6%8%?>$o%_*V*%3%F1pym+Sq_?vDnv|GOORH4o)j+g%&Mv#5qBWLSJSvM_|Y1g=mABjM_sD"
    b"XH~tcC^*3#>uR%1yy{5<M|taVrPA=WIoSPO!^WaYu@8qb2+~Z%_w3{O?VSSz7rVu{5N;~e66o%~LeiZHJGO?DwB1=Xw&f(!8xQ7M"
    b"KaVE8f`r)1+uK_y<oHGYPjOLD60WG-ZJ+5Yc)=lO(Qxyp;&8MS88t|2zavWFW866R|Hrb9Hn|x2?8q|9B+9_+&ef8e*o(eH(hdVf"
    b"RF98?S>0DIlVEr$sz|^1pM-ddRR1*B)gRs@wZsyz@E@3~ZT3;e&ekrrs#+|+>e^>;lzJ@V1K=rRdOpx;^w>HGQ}J|IH|+2Eo>Qc1"
    b"w2k5efBMP9(no7;`o}j@+@RrhpW#Td=#O?!2!g(eLs>nPhB&(}Q+W=iJhjP58-_Q&zG%Tte2!BeeA#KP2=bz`#_P}GEOX_?0A9&w"
    b"!*xJl4=qA5GAC{MC$8qT;fnVtUOO>E!baHdL*&=u-AIpBtjoF}1#3LB#+NWBK`gN2F<9K?*C1v%gBXsA#}+8ZI7IWaC4HO37(!g8"
    b"m|WAjYFo9Ic$fnl2tXS`E8%rlSeHSF@)Pa25rrsDFn050aPWK^kSwurQzGX_DD8iHFjRN6`R0kukwSAa26~B?)kB;8>K>eY01mG6"
    b"Ihxj?aE7+?m*fb&L<zoX{{EG~qqYx?#vaHx4P=Np`eIa;l&OOq#`Rcbn7Sf5Pw14b#K^#kGzlhGX$6FsuLy1|_fAA4K@V{X{126u"
    b"bpRQn)iwdLQ+h%_Z#IHZFOmb&N6u3{G^<7X!Jt(r&`Lt7)8XgNMSqkeduTGbt01B<0&GScrc~mF-e+pKAC|A!sTsUng@=SGIHKyd"
    b"?=&kdDMY`Et3>y8@fECIUpp1CgKq2YAe@EgnYsY7gG^OZoyC%_BiSgq24OZPi3uDLc07pX_odw*30*`uM-V%z>OP3ZQZ1-^UGZ0p"
    b"D3cvSycpS79fmk~M?O(zLHQX{kMs>d#rNpD69RwTcp1GjdsEu)x*Mt=%2M<u4$Qr=Sh!P76<auVwf$kV{52u=IPurhmpszCpHZn%"
    b"-rYm>Mx8;*66lWd5i{~{V4JcIg34EExa027B7Ph8+qE}Q3W?HiuCGHb(TWRjPJoj!jMe3oBNPRd(3R8mPBM&Ke$}MM+_w=!s9F|J"
    b"J`RRkv5Pd6ax*2EG^Vz|!qq{%xy{#5sM*53!>R0d`dTT1G~xhcO$u{Zb8inhu_W=s30G551#}d&e~F_I!rQ0(wzC#Di>XE96vnug"
    b"TdkOFH{`QXXoA_niBAZa{4E)jghhPKNXL@*@Zb?1Mx5*BFs8tX%;z9CYvz7(-xg_r1Xm{~V*oXdJwL)WBC?-Iptvg7Ag0(OhOA9p"
    b"w`BqPo-Q;EME*M&2&9%x^ZWdBhlu&Vr=B;)))Ng;R~5+~3|2;8oZI`#xkXFuNYp+uO{fVz<JBh0ctQVeYjd_SehPh7Dn&Vh@;-rm"
    b"c29M{?_ipArxZEnLQS_yWuVeZ$a=0W025qKx^8y!R43rDL$)HXuUGbozHKNd+4rjyH2D;M#}RPS^flK4)VWo-&6`hHV@AUor*sVt"
    b"wWtYeB%X&D72;$huqgWgd_YX)OGzQ5P}>NAtYR35bT;iAUC`KuLs0&hfmV;SIh!Ti_?U-#;vx6N1*Ja3vQ!M-bzT*zcC1gDQn|~t"
    b"uzG88KDpt7Jm?8DtNfFGlRKSvl^H!vF_wi^##RtzZ3Cj#uXIT$jRCWum;ZiLqv<<UItf|={sg21ueLO-#OjShr74H|d+T9`xAk)C"
    b"%i(J*uP9IQf$mJ8#vnw3-lqU1VM{y=a1yD2X9+}XS$AX<>oaYT?Qf>fXO%lkN~nL=My~#HmY0MNHZ_OdF(%tOZuB`-HE8ytfiK_f"
    b"cK&JTl(7zphV7S)7Tsa8%pru<igPnmLM|dX3#Wo1Y)mU`)LKF+QybiQ4?AT>ffeG42fGiS(iExrSV%FSvDwPt64Jri107Fft6geE"
    b"j3oGNbmj_|^>FzTZ3_WyM&(i>hi1RI@MqI`iuuLsl#}=1{YAyC#`lVY{48|NJR5oZ;9fh1^|$|{G|X*u0Sw{I+HArtIPXoyG>ghi"
    b"eWD)+CDyDly3tpPHO$)R(9rzMxUlAVT1N1<MpV=&{L9y`zmB?MDotf|`&(OL9CAgbBk15?#hGA^_#7_zF<4Ky-p)XpjCkWdjAjys"
    b"N53w$cstq!RmvHwQ#o4&Nzf?6XK|yQZJw!lm>N)qm(tRJq3)t}a$-RsSDAjT!JRYro^1fce!==g56JG<TEW}!d^o*eX#7oRvMKi+"
    b"1VY|=mbrN^KcB=jwN(l%dAbG3*x`1@wv?|2#}A9jrP#pxej<#c*aar(@jK0u<|yQ;8L**wmZ+7$6<SOPAJeC{0by{VURYCYY2ihZ"
    b"A9Y11<^*=qpkBct)me0bTV5f3i{1_ga5|N6eBH=2{BqXleP%*XKc+c^i_v{+1~;4C<7EPl5=O4hEY720(KpeuKPl>)KKxqJ#n>2#"
    b"8yW7kVEtFIj?@7epfquKio=c+bkYjN9xdD7CG46;Z1d9pKKD1}DqKoq;9rOwkm71srX|{zI2u_1Gng5ZA)>h_A+7@wmd<`qcoubr"
    b"c5d~7v9Wtg-(HfI$)7G83x-IrJ^{?+ZJNXXE9v2{K0;h3QbkEA1XvpM!S4EVN|p6XuLEL^dUH@}p+hZT8u_~s0-Fn~Reht?04l8O"
    b"b!|Fqca{%TL`$eCWuJ7cjbF4yj22*f{;CcF_PpGTTYt_1{14Ck#Pre!Cx_A6;EHW#t@1vcGN*mxV~MT6D?Tovlr%7M6%=8E6zJ&_"
    b"T<9km5D*CGaU-F=!+HH|)VcCEj1l8j#ROL?*2HptiJQJBw2%KIhuR?65z47a5^Y*q;+UI&d05*F1=MfWTL5?R-%k+H$Gk^M$1$1D"
    b">YI45vO0lEWzY{)3Og_%>N?zuSGJ|_BE>XVt$k?m<0VgUfXeY~-Py4LzatlVPYZX4y045cs*a)7rtt9xjoM(~x@U>xwET_p&Rb#y"
    b"H^w4>KRN~}gp?pN)$zA5`WFvbFs-7D+~G|Cm=?^mu#)pO&>@|(ba?oWYk2Ss=YR;Mx(H<Fa{L)ht7YX#zix%Hf%PAhoMFhI`$-C5"
    b"@n4%In^MqM$a?JG>>?>g^+RoeZ6vjIY0WY?kzBPDSLNf<?M|GhqMwP8uO}R>7G<qq9tH!9eOd+Q$G>obSW-MMG^OF|iDJ{m0i@!P"
    b"{L&x_9E?F)V5+TACjqkEUE!21P_;GmG-YSZ$#Lx6<{}hcm`K+rkv{!liQ8{4sGY{pU@&R}3qiq#8ScbA6+Rh5gifT`!%o$MFMOu@"
    b"iB|h*{zX1thlHQxjaDR(aPh{66f#z)Y;iF`J`UgS#0&HJ`5sZ5ZreIW)82k&JgGe6JbW5Rv58fjHaslp8N8INh6{JE+w~e5t5n8w"
    b">U}*ZDJM<%4LM&k!iVy6VTjXN7}ulHMeDSu*YT3^^X{LV@fY9xov8K$Sd3>n$!{wG%w8WgA{IKH!1UBf9E4xoA*VIkwC1q5Q?++u"
    b"BzMADqTY%AUK6AD=syK%ZYxE)+v7kxkz8tbOLf@;e*VGN*vZ{A&Y?P%iI_>xj5A>-Uo6JqC(<fsO0ytoOLPav5HuT|nptku=2nla"
    b"om-vbBCx=9mBO~9y1dbN1ST2uA-}+o*qXUKdQqqGf<imJ`8GYh9q`Rzqp=e8l@0M;J#bh)cTq5Nc;X`yCzh6|Cno}X-!b|tf#XpG"
    b"&zKgSJ_`he^Z!`60FQ{<Sbua5DXTYwIPf=~D(qqSH`n@0*@Kw1y|KhIp54B1w5h6ra?R-Io{T9UTqI{FR+uFqnvmE?@bNhu^#$pf"
    b"@HSt!W3#7IFCI@xPmuSGH7`iswkOi6&kk3Aelz%_kD?@5%g1Dg2L^^t%29;wlZ}ILD=Kef{^>Lb3{bYp(|VGW)ewoLLKh~EV}z}^"
    b"p-fzR{O4RQH~VHUJCf<@gU_6=@o)Dhs_f+j_uP{qgo)u|j-f%LJ(#m4lck`ALQzmDe{j+E7*=QAiL@M$urj;U9qWjl6MYrFdfK#)"
    b"Y%GTus*afrtv2f(Zr6sMX9o7jqXrXK08ZH*2LCO|55Rnr2ONEgJEgplD6fybPUKvA^O@xce^f>2Yic68NP!Si^2a<r4z1()wE&ga"
    b"*SI&&3cTkui;%@^4YL|c%_H24K?Z&x0Jgc=;&C{-*%fIm0}FEdJQRXq8E^XFvywp5d4ET?wFnoZQb$xN93qiS^M<qcDV~~L;r;nU"
    b"86VcAxH&<a2wMB)2+1iXG)bJkmP1WktJcng#*lJ94P_3I>COi9-hQN2hA)2jLx}`;0vF}VOGgyPX^DrM3)^bvnU#CWqo@;)wAyja"
    b"r1!BozS99gXMv4m%#t)EFt$zK^(82#mJ!1fmj`!iAki7`TZYwD&2E)9IR}4B>arDpn%CEgx=YWQfY^x5m%7m(ZjA&&`+5w{{M)ky"
    b"tn(LYRcwPEcIipe-Ij@^n$6|7@qOt19}umkhU!+68}tGlzl@L{xpg8Th6-xH5ym=q@*~ENKKzd;2xtGspeccPRCM@c7>+9ZH=Ii5"
    b"Sfs8h^&XB&yIB46Sj;Jh{}D(w3YE~~9I61#kfn0HwWh10RP*Vk>aHM|x5+lz;IU|6#QHek2~FBe9L(}34<}h5T3=6M0duD75W=al"
    b"XD<VeraF9|2Hy-bNBNgI)8%SAV!%vUNzT0ErX#!5|5a3S27C&evwa~>c^h=$S24*6=i9lR<GHj%*;`+D&c8k9B3qy#(xfD5_elD%"
    b"<?(#hca9}QeR;@@`l9-U=H+=-bl}~+SC+rTZCvs5!XgT=uwdg$c~hL(T}t6jG0xibca5bjU3!k@WziMax{CZyd{RHBeO<tqS52Up"
    b"z;$pid=xvy;9235qTs-2599JN$}=R)dbs%C?+Z@G5?NICOY^8qf(d%O%Wdz}Z#p%{5M;FlMEiEW_z-=yZOl}LFja_8v+(U5^mlqB"
    b"yEl8>oR4msuYY^4*?$;~PfR&E<MALoo2Ktw`>FLw+(a+{JnS7(_~-@V_PLDp{EW$GWNSUdWs8V>3zi<`-phwwq5tsYxYmUuzoK*N"
    b"oDV?<d2_MM@qlDY`TY#%b@TXUYAL!Jt_N2|C)kswcPKtDvM7M2rL);#+JZ5ZjrzTk<Lz|KP^xngw7PX=)c|wdo6QFYpTML0Xo5?~"
    b"gqDwoi?(N1YHzqwuDgt56u^27gj%=)c(Xq6!RxhnbyXTKZ5Qdj%m^xju!qF&BxDe8D}f{oBNnWq23yfRkLjj}(v!yowk6QGq};wA"
    b"V65%Je8C}CWm#sQ6c9hM=w;$-PUoV7pM%}lnsLZiOZ6qyg$QM$xQRojjDEK%ngqfd1Cy_n-4HUU87buB=a9&Os=VE{sohsE9DS3o"
    b"FSnB^e{>k^TA<zgt?hibnvG`_?4RtLWGPML^K9CIuh(|A2I56wPsbX9J!C3LZe1=<;YrCQPx;aH=my6khj=XlWD1kZMj5Vl{vSt5"
    b"^W)Qqx0_evKX)pM6m2FaWddPsihW3q7}f#SdfH8$Wb%^oX-5MrrA4BxhJ8#a88L_A5BP3wW#$2kQw*<p$Z0eyeC&SvWLYu%lXC4#"
    b"ML8si789DZy0>r`5!1KO72osqN3fVsRq-3H6`~yjQ@}%xL!zu}<m<YAyO3u>6FNCVb9K4YdnrN$^1M?2Wal2TT9{7DsL%NECx2TE"
    b"zT?mF;wXh}QDFgSiz>_KYh&PG&I4P9(YF*LF;4!0O^o*r*<)tT`epfL!fTz>?4P+G%EtKx&*g7t+txNy1hAO77(uA8QrpOB_P|`b"
    b"fs{+76N754^`F7O{rTclwbr5u&X|ZT5~Db1uH(Em92OcU>MasN)d~9R*G%s$@1`>hrnUONOOBwX$?Wz#wBPi<D9ELbV)RH|II{j("
    b"-GyLmlVBe5YyXvUhrDtt@|~<F`&{?|F~LsF^C3>`!!+-mXgLT^;=fIMNXJvsI<>ZaL5B#AS+}=E;#P*3fN2b|N-H%#orvw$vVSzb"
    b"<wp@}Rr5t}6`xBY@KJBo@Gpr;1ySg_^iKA7I&XR-m55+v9qP?6-@Fm{MJ>|0^~zCedimuhL{9>(#YS{8?54A_hw09WY{&d&>)*R@"
    b"XTCeEl0yHAlugi4^d|r;>ppgBW9!YyjBMrYIa5ssq9UR_&EU>d26W<J3fa-!Ra5w5Ya%2`enfVUHPP{%QpgMrFI1)Wj5otez$DfM"
    b"1F!9Qw-pfw;`$LeBQ1F`UJBtnAVi*GRAr<Kt{cAJ!S-fggAO)4yWZ*Ih&4|7y{m|8wQs(0B+EUMelU&bBnjIZ$c=BnArD!zSGh<q"
    b"#Jv>_Jk%sWC;pge&P6B=kvXWoQ5JE{tDaXcKYOg!YsduMW5}k)USRiLXBpyLU(`>`P<b=4qOJ9T=`B`;9Fb5*#P5z+I%j<XPd_;1"
    b"P}I(AKy|@Nfz)#;|4sx6$(`orVCw;L^DPU9CI4Sy+~dkLmm6Zr!vkkhU3{q2@z9eNOQK6zEXP<Oj|xa9K8HcRd)GXE_~hRKcq)E3"
    b"mL=m`bG=SF!I82Z#%w{n#R+#OnQ7KLk`fQ4HMeF3Kz9j?2b=|Xe1ju*;51E(1lfzU0!4HbthGHOQJnw0FQRm48XXxz{T@z?fP}>|"
    b"g}|3Ht|)Y4hvkY#wa4i=uvuSnj4KU$++#HsZ^O=p?^)jja3z-v%1wB*onF~h;k&FQutY9ludU0neCcLRB~320d&6BK>7&i+&l*My"
    b"B6?*mUXmmvr~CHGb1##c>ihxy79`Pq{nuq!H-%ax1h4uT;~|~H_s#y-O?Rh&&`uC`Ps$<PD2rwotFNd#ZM*4T;}5e54(Y$YAd6+P"
    b"O0cw|UM^pzlI4MI6+N4~4#tJl*U3;<hz~zOFz)2>qNb8aqlgOY>=+eP5j^ofR&)o=uh5@g-krQthW&25QG_nkjcX!yQI&*A&V6Fb"
    b"-~t-7K&MCyJ-%N;Nq=UhCPj2?;Uit&#;w(6w3Cs20Og1IiuNlG7S>GYbnNs6llMX4H8$*RWJ(6)Tz%LA(eBc4``ZJ{#l+^_)=n}9"
    b"sQMY!&S(LY$;VzXz@gVQeBm@r<ftl_O(IC(-R5<YGAnz$LIrP(A01stO<AG>I~0-4BRuA=r{x*KH;l)I{i-l&`fag};}i`o)AP7f"
    b"X*OOfmV<zT?vx<5rxf~s+Wk}huscI(p2}YeKoj%jz)z{`RCm^0{g8p{mfG?$(GtyItf(5M8ZE9CB569IRQ0y<01Mt+Yc`D(8X;H4"
    b"-%EC}xZ0?oJ*s=UIv5qb5#V6Ow^)*`m`P;nY7{_yj71plV$vP*eo*NIn$nTZl!L*lqBwpTMi<&^RE_qkO{Q_vSdobf@-msRT|RE;"
    b"pne(!GlL|iKy=%D8XiYDFL(bVnD6a1<JXS3>v4#l8As^cS*!ga5pN$m!w~@qlb^t$g{r+jc8<Rivx%@b4(Wifr$`jhKz)QK9>}Ca"
    b"I4F8%#def*4gg(N_tU4PU!!uuz?OYcZ}ghSNR#uR5m4yAgeP@K<^9rz#G+ePNq~dJR)^2z)mvRP{taHQZF#E+?rE3M0-o7M1%qsr"
    b"fITAuHgNcGVqqWmY&bi50lG@-OEhkxym0OcbxA#%stWybYo*Vll<@LWBJ|_ol~d$N#9nrJh`dEyR)2P9F<cBd3P*11C!Kt)yA)Av"
    b"v!3=>?A=>|T%X`#S6O9^g}r=RAy!#5;s2!ATT1G{7osdZR|L8sP8@sLjy6C9f~M7X)*hmLAel3%$gH9e0rSoX^>1)f<?6(M%VX^I"
    b"qOAE1vCZhg$2l0{XOXx#f3{vqHHO#%mnN6f$FU=*7k+9}GE)DIWiR2tdwUEGZ&{Euvr#zH`Kd7~UKMZZqYWXDU_RWQIyMm=;W8E0"
    b"*YQ8y5zmZHu%-uy>Zf%9S#4?iu5-rtMsFQ^6ol6vTB(Z*p`vz2|3?vcEU#G)pjCe)$yUoHQ!(b}8HW2Tu0D<sa*A*j|5Demw;v6E"
    b"XbsfEL>-HzBdmQyWPOiPAowJUSz`wUSb#_=3^mh)lq-*2-jS-!H3JqdhFBZ6`D-}fzE5}6Fgj}7*WN~Qqv48@39|5OaJ^K72ckI2"
    b"D!??M|H>7RYX1~S8yeT)Ic^Af$=sg^K2HJyt86!)P4r)DfwG~3b19JcIV&g=uCdSccz7SIUp13?MVL$!%sXaR08>Bx0{sX8y=BI*"
    b"`!|va-?&YVI7*ZLL(dpyVlOi?WE9ZUhmfDrqxmL9+CYh99Dda(!&kOy(xLxH0lYVPPqkE9%_Q&MY;9v_jpd}wpj}eBHY6ildAvf+"
    b"`#<zZDsTL()zEsE*Z5N%TYKKtAZ5;eS1ZNaQu)X-YN`%MQ<7F;VhEZ;INZFwR`n_qYfw05S*Rbc`Yy0R1U*TUH#b<jJ(s;Hq1j*V"
    b"dpvr;Y9-!8_s1M%x#5j5#r=iJ583gmVjEtpD3!l5(Ac4dj{kWpk}F$z?ZctgWRXy?bzv3b+i#-Mw@fgy-p}(J2{(KB1OrS1iOI+0"
    b"DZ4^4k=`UCM?#`>J?Kk1_2U|nV};nV^|Banb)=wN;1`KdW$ts-F=>5DhY`fDtNOi>aFC0OsE^iI^4~vY0~gr&hsOmrUv1RN8?YMY"
    b"wI?e6EWEaJOA`o==O@!?ab4bHVyk9qpC4i~Z#?07yTi&neAT49wbr(vn_X)T>S<r?@gcAoWT*}B+)rvPYwHDC+In`i^KZTDGy85="
    b"^>DQ>k2u+s9~X`LGk9pm5pZ=Bwr%G&HB3v(Zo8KWuyOjE?;(n^=o_yR1C0)BNiXImuZ<$Oy(g^I(u%L^$g2e7D;V`BTfJ)K$aGUe"
    b"yS9e|6Hf&PXWuLiNi48L8g1Tt*>1=XbC^zvW~q~xDH(&=WE7lQz+W%~8>!#<Y0P*}na;Y2p!UN1jFOf#y_%ojM-r^nXlA&scdr6N"
    b"p9^))UFe#74sc7(#v$YfhXx_k)C5wwH6T)px->_3;X3+V&<zDfZ`!w|BUp2rYsrrBnxL-N)UUWfi;Rl&PzzF<Tp#}ZV;C^}EfJXn"
    b"Jwq4`D+6PwgIjVYidlj}_CQI@Wv*r<U%~Mgh(jK$^0vT7KZasJ>$nZu_<Jy&Y2s3ZgN~{FVE11<((ZT64nV3p8nWCjoX>dtxl^)5"
    b"Ss{hKtO<wFWp+>)BlCZimbM)T7C4oMY2mkO%u)w@LQ^)h?PZm^P4t^eB39>r)5l+O7~e$gi?+(QjW!lA+MH|$*`moUH}+V+T?nse"
    b"nZac0+N0*lE3UNsIGB;JQ=_fO|C$najdO@C%{>FLun!zW`KCWXFW|fF78M!gh%$2wIZn^sA(mxXwH@9~^cj)dGYzk!EE6^Z8zJDA"
    b"7)i?_LAF?J`ttthD$KO3@Th@#%=lbab-7*A!nq~Fhw<~GGThu(!#r$mVXwaH$J$FjqNZs>^D|l?jB|W0NAueG4#VLlBG0W&-1e$_"
    b"gWm4Mt{hb!-t6zUD+s#XTOjZ%**BTeE6@;^k{6S;2yqF1<4E3#n`+jwr;yOHFt3`w1(V{%$;%-@PpFKEqJr1m<?ygAo=diZf5B2+"
    b"QG5U($Y{&PZfi<kU@B}x1-&MY+J<tz1g2`jztF-d%{T=!uwZ;U{r!tTuz8oMKe1ECr+W{GdJi_tDRq6l*j~%vPn9Hi8)z+{<9CtT"
    b"sK2YwF^<->uRvtt5zZH1Bx3W1A_(8k;f!W8eIU}+1qW_uIC~=Ed!n+`90(S7n7xhah8@MVkP?u+lIN`v7Gp>D5mqdQNzxK7vbQR-"
    b"og#}qgCTRKhQ%9s^Aw+WltMW^*3~sTvbK6lCZ2r7BTggnr)syJunVF@I%DRi{{V*(*E{LWpUnC?)ER&z-JT}C#74&9*LiH8ldv(<"
    b"aQ!iTyFDi5l6qh3_s^+-9G7U!UaDQ5uA69+oPjQYor;7rw%LPjw_r~*AQG~ogk|hae;9iVZ(u^N0XE*RFZsprD9UBMr!Z>^*>{%p"
    b"GE4Uf=L#N9(dqjxN#n06eS=fdjiJaj(_XVoKCiv<bSS%G;}$sGJSYwA@GvMAsgl4#J^3Gpoqrj7z3yus<`HAZ0<t4&XEm<=B!4pg"
    b"r@<iS21M^!?tw1Mh$}N6E_+W`po~^%65z(1rGN8T{!M9^e?5$ux$rp4qv!Lp7|?T968U&)c&AcHOgjRmj49vMblrEFem#JgAo?+)"
    b"p&k}-;;9ZSNwGgaFaRjM1`X3344zA{7ilHK3xKyc-arNkYOSK?eudlTl&-FrK|FqP+Xbk%mkzd{(bomqv0C||GCo&$<Lx9Nm5DGh"
    b"kz&}@OiZdOulPK9RZ{+}rYOp5BBVS5sw~KX(DkM(T(Gk75qXG-SddJY*#JHYnHj79TF@I+Y??y3J1id?goh86DuM43YQVuBK~68$"
    b"(uEMHrjbi)E(5cunKsA^BGhwj_)jM{4+vF4fOK`{mVp<f>@;!olfS_->x1s&6g8A^$E+;xa$Rs{-j1B0+R8SfWYjA#5I>xEygLdh"
    b"|I#pcudORo)t{lk>*7Di&%Q^JJ^`0bU=w?dfjcMoZK^1mpIRQTnqMD%X1Y49nfRUCPU9*__G_}U*r?bbsMvot9Vje!E*XYo=KB}X"
    b"_Nmf#H+*VrnQ)0E_*CfE+!^G*-5J`A?q+F^|B*>T$E3ynE^-+J`&J2qCU#8f0c?8<#8>@b-zT&Kh|d9XqsNATCv*8sW9^yJfs5cZ"
    b"1m-chXv%Klj80e`+Z8)3(V;fQdmzkwHM!e_QpN5Y?`;hGyvxV-^>Zw+5&KFkN#CfUPB-lm!a{?wTrw2(yyW$_%_B0Rlt6TR5KUUd"
    b")t=PU5E1%7pIhosTLctHlc9N>qEh6$4#&~C+Q9$0Qh$r49TX4;(8bzv@m!F#JFIZKg`W<NVFEHZhr!jnV^JT2!S)&Z0<Y?FVYel_"
    b"1W~~`U~?m@>J=>ydKG_bc7umfm-DEp{QH(nA=|6yaJ)bj^Agx3*+>iLBhBpgbcaux4KP=gzcI0Q)iI3dHo{)L6<nCfN!v)WXOZr1"
    b"#cS~F=nBjYJ>*J0bea8o;{~(y{b21iIlL&<Hm$XJad|xKz}!uanq2H3E}Rh=l>BU1h%|rdYg+cgQbGPyDTxC3!g>gEXI&d(=|M@y"
    b"q26qgqAuR75_NrSNTE!owPxYEK#(&pur~VxGv^W`Q{p=QZz3W~1<ab@D8RU8@BC44Sl3m*j8c*@iH_)Hea7ZRO!sHmt9c>hqQJcb"
    b"V$kgQaH3?AXmc<c&MmNSON=vd%z-k*7gEb+>5zIGtj`X80iGVSwqf({i;RZP@@0uWx|!ef-yh`L<lv@0+qR9MA4!%h)5kU~ywKH7"
    b"Fg!UVVm__2GPh7})2&iq#UN{zT1vTK)vPQ1k8_866Eagog1O$L8tU7*9veJTg?pDRPIh8K{Y`->S_Z#ZE;kOBllMWkz_6iw=u;=t"
    b"i07}EsGhhNW<V1)@}&n#SZU1;xf#>nd3(e`vcu(f5H;XNzGQ>+wC?#b44K@k5~~6@)Ca7YKS@yXj=*_S#<XQ_v+F2UuO_?x{g~+y"
    b">Ko@TZqW_iKInL(U#$EI!keI2b!CyXnk^9X9~0BY@y{W|Tp&qw0@VN&Sb+O|JXb#GdK6d;$KIv&9>wtz7=@`uiPU8oG`%|+chKO7"
    b"lz%^agukq7fSwif;z(^HcRCNI#`Mte2;vV?jp9ZcR`W{DzWkJ&rYo>zF1HdkaWt`j1S!Y%*xxK_YFQdZ3p@0?MzvdF-xnY9J$<a~"
    b"5aSw|n55u=DL0IE8PAD9n#5I?pRSe>JBo0^&@>Oo!PF&sut0BUt1)kMHGW2Ks9CMc3ibR$K^FmN3^Byf=<QDJ4c-)77<IK9f;1jV"
    b"x9^fB%08;&>nnjt#m{s}G(q<1H<r_)(ZxCKCC}I1!;nbov;u(vTwmu>;~D03tWwETtn<{;B$C`{u7fcny}n<vB=XaOfiX8De@8<&"
    b"5h|t_Jci99JN`@CKU(%DxM>)K`9a=;g(dG)aSoh35Bvp&xGvX(7rn_|#4t3pT!8GgoddXLI9}1t`YLBBJ=5DDE9>J@eWT$LXBAYv"
    b"!!w*+IQRGDd*BfFH)U?D53=8-5$RxY%rsSKtSc6pW48w{8zds{KDWT~L55|u91unRBX+(D4AShWGw!6rQ@{WH7-E{RY(NCPj3FiU"
    b"_GQ=D*Q02QSGR5qcw5qju~fu_WmuULr}733`_mNgt<Alf&m9O=Q*m)yWRf11HRAmlskbP){rJ>+Eih(}?_v5O!sHGvNCf!58SNmC"
    b"jRQ~S$+@*YFu*}K09hK<yGvLp<zox?OJchQ1vohK%O^F-`#A{3j|0X4Q^2SXxHY|ToGymX#blWTdo{28#WxrT4Fm4-<q^kdF|5eK"
    b";DRF@d{hj!5aYP*i1xX?tr+gcM<}{0F}D>kIa=sKXv`<mBi{#j)FSL+fUw)<twv@LP?+-AL>Ya0fB-_GDfBmd+eg4BX@@e5yd~5k"
    b"=+7zd0Nt+T$?T=0lu8dnb5G#;9#GVkOxRni-B}#~$Ffqcnk{8Mffd6(CZ?i-H7>>UJ{T0lqeO2k(&Q#DCH-6p8vyr7q$15FWoEl6"
    b"RgA0eA6Ig8kE_sV2l3Ae0D?w2F0nZ((y>CT!`*=<(0F4g&4a@NT1Aw6+(&tX1P?2(?3*ZN-%x1~3-BG^L~fA2(Wv(KL+Awcs{h@w"
    b"W}Dj-5td~2|AJMn+vb{+7KW$|t@CU=;%^GZ5mJ6H>wik8fp$hQQ1CK|$~;n8apw`GXY!@@*4{n$eg<PE#buVRx6~avxZy#F$4ybQ"
    b"mi?A`ma?tWB=X)UmK=&rp}CH;KMIoLX2WyaouVX4a!@A}LF1F`POsXpyk@5)Ct@ayEK4qIz)m`;xX-E-rszyg`SE2cR)8Q1Uz?K_"
    b"e92iqFW4SPH^SjshArh71^LOtvT0d}?R(q!)5i0yEz?QJ9C$%I!TUl31zOhpNY`PmM37%9^^RU$^q*x)NdG|=CIDC&>g_FBEP(qo"
    b"q~b29@fh-~4hEWlUlMgYHk!C3iT~n~AsfN<wmfV)P5<nNho6$U1R@|Y63l>J_IPAAbk1_~5J-x<Pl40Op?Y@kb{^IkV%l~j(WzRQ"
    b"-C;|M6rD~2wdk(AJKcMgg4=f$<y*N(i;*fxFuX$5y1QKy_<-VPZU{k!MVK0tbu>@Lu}y0KaTecf3-qm=9+tU|8$7tVp!cxAetfQ<"
    b"HB1)kuAf7cIlZN5CF~#l31BTv=fDq&KBdl#jKs^A-RMKRRU$s}eP+7>Y;GRc_4{`Z-nhwc$26kQCSZa~fLM9O=g7vP(Qf9z1bk%n"
    b"g|?5=rqFk{(xGajYXi<B;=RGcR$Nj~)4#xr=pI#??>j7ny??*qT+e=!#a_!p;pL~c(;&X$90Kro0U;IACh%>Ci`#|KUW;V8i8FKy"
    b"0QctZdF7yAD;Y?IA8I&L(wp(w<#<wfx@5Cv0USgR!AMqlVPC7Yf}$$+(SToK8_{w~dAmIz%Ii_aBlvysYDf)G@z@?}gi2i&boB5L"
    b"y#a6V#;vInO<k~UmNCvZyuL}^p(QsFJ_!SCB@xUM+hLvc2KOswgW2g70uJcyRk2EuU(1K<uOgy5h(hSSDn}tcV2(?5YUYn~ZYEq^"
    b"-L>KLq_h!pWrOl%To1k<VzLxR&IMvsi^+cPS{-=q1XFK9U;_+TXR@NTwIXn++%{$y2lQJ{7-oqv$8vnqw>!68vG;w<w)@>lCkDQ>"
    b"LsVQ2CxRhXw@T$#LKEklrCZ2`LQ6V|-LKPSMo5wY-+`r7Usjr+OA8p6cEy#H4;PAHmpf(N<|Cw^9dH+H&2-yW5SAEQ!fCg$%--Ev"
    b"gnVjn0!8;!IBm2Dv?#!UmCGB$vzBbk^~I=^!i3`8#gO5m-`}=m90L^jo<51Cp@T|PFd|-o4+7y>&Yy$)l~I~AUA0G@uVQYE6JO32"
    b"_epQ>IB;6#HO1RM#&6tq{Pp-{JE5!GwpLfe>c{^Efb{nUnbdzfl*mVLcC*;v+Z5JrRO>dsDl#Q{uoLgD0Hu?g(U%2E6zQA%ksM9A"
    b"u=!*S|0Vw+v4pgl-i^PqsW}bx;!k;C!=eeq22OzMqgfFjO6G#rWL@5z?P+3~{87?*U#~{wsdIb$DhNhy$G!DCWb`38?j8g0K}hAR"
    b"AO%V3uN%2I)VHbA77L#Pgk|W`K0OtvL--9MCz`#Z&A5f0o5vA#IFILTLh}d<#XKq@l2F3c29g))GsMDZUp6|9+UiM({}PsK7E;kk"
    b"0z!!HSH5F1P3W#~?(V1q1ayiyh|UI9!5*%Th^}0<h5mA7R;P51LIDjeRWYG@E3A!)r)u@HM#@vuFvs`8<U=o3;Kv)s9*%QaPC0^o"
    b"lH0k{iPumn&_oqR=2QE&NA%72rY{>X1MLVAEhIZrbT~f(6_d>n#5vLFL@lfF1QPnFy0^&oWo3hc$oE?sVdWb~d^beDh{TgCFmP<T"
    b"OrjPcOX1&rUHYUx$w<II7%nJ1L29xQnV>|)8Fm84E|uuZkTMfU9~Y*uJPry>6+3)Uxabg&PxGUXU(YVvqZ>z$-5Z09VNz{ON7`6F"
    b"z)bC5SB6riNW%8xj|a<eXWJTaywc_YwhLa{b5WYps?F;$+nz{u!oQmpPXIEJ&TPOhZJw=gx6R^1L}eK%E+bVo9SP*dKN&OyaP5iu"
    b"!8q*OD9oKvfm0xRP%2px615JdJ(4l+oY0Z`rQ!0}`Bp`JgKvmP&oX1F<ZQU!{R?jS%{jt1>2Zx0<BLFii@5dx5ED`i#g_QJn)*OU"
    b"{dsNZTs9URf(h-l)sI-@L-{<6F{0GhI-G8(d_8e*A2ntiLyO9vk*#KHwlj#qchq5E&Z46$J?@jli#mC5IEG$J@doE_UpDU0P24~a"
    b"gX(wid8bEzb5z$x0=Ly@nEY%a3Y9c&nDdDRmFjqdB}IHBOv>!udSR<daruT7H5I9wQTvNIsJpE&M3Z#rPG3PP22;U})C|?n!oci?"
    b"nX%uWjpOZ)M~VgWW5uQKTgz2RJbmO&ILgHYKUKiShk)6^$<#5^T9<Q>IJb}=LH~g<)wF^i1xRGn+oxIb$)Rvocp~<y`Ag})cz$YE"
    b"pKv_7+|O%g0#5`do0N>MHErx7sAut34WLbSY7jgZAzZq@GJH-Twc7D?1H*CUeXy?1?5}H=3ww4bGo0|v9b)=O<>)A>xHwv!?GvPv"
    b"^aI4RS|Cq%-kFAI{|3GV)`gKPke@R9PaRM@5JSvoJH3;!Ed;aGm1q`<K;v6sf~2jE|H-C{Nz+Z~c5Qe1-C9f{udaK`e3JYCvy=R|"
    b"fuQhK3;y~m1O+BFg03T#y}#<6Y=@mD$d`;IR{J*g6?s-MNheo`GcdDsRtf1hwa=U{gmTHE^0*gZu&9I^vw2nDs}u#KvYd-bM7B%b"
    b"q{%ttIBl=R{nJfsacBy-Z@k}Sbl&e=Z`S~VKyXn^Hi)&Aha9zaV>=H{0*;870Qd+-CdwnTO`&CSv$w5)9ipC{;nK+^0tJiT7cY4A"
    b";K-pQUJ?Tl&mDWG=H~m<g{6U|zXkkTLs6<P5FCdhvp@4ja;$NnMq=EI3ktEfR#pj;dO%S&5l{SrN-JPnU^zpwv9hUQ0k>|S;rG!)"
    b"LgdNCbtPq;ohH~>^rt8EQa5^{cdsJD*UL?@N;5=-F_IbfJIB;g?cE26-HT(-*#6RC1&$H4$(L6w6i3R$hT<*S>XTc%p_Dl(j3<Ny"
    b"_||p}Dx#v&<8<R^<<Aify?}vP_fcSmoV}mFCvIM%*cNOSW9a^cMLRBqpj(q9IBK3@|B&j(q)?79=bG~U?kE1)zQ4e-zdN~??f*Uw"
    b"U~H4~Cww?QB+X??#dBAygZDwpLc*V5vY4jZ;MbVI9gE8h0AbhEU6hGp;nyU+q;7ee`DJjRR<T^h$t-N17g7)+13vBCz0(xyesg*y"
    b"IeXx_prAk>&@IVf$I2QRimV%sPq@Ba?GWVxS%9Oz;thWKHUVvO|8csfQ4kRGXBUNm0KkB566#d}iJACgU!id|y#CwHPp?TFN6Bef"
    b"Q1T-~?^LA!4qy|D2FGX3>lK@Q9wvxKK(DRH?9US+)PSYRZ&5r9Yei*mYk|1NXae$;(opQOWWv{IEfi$+`pKz#bsOAQXCQAJSeGOY"
    b"ZagLn)@~N(n+5#ylxZ?HU70^SI^%cMsUXFGALW_PCpsQAQu#3Ec5R$)kq`W#YVaQiQqfp-Z8v3N{e7iF$~km`=eRsEntTT>;S525"
    b"yIC*}Wpo-=LW|f03MsFA0nG=;uYJ&8OnEF~`AG-b(=Y!?dO#Et*1X2w2)AS+dRX|eS4^|_0MQa%XP^CFbf@^dp3(xuLXWU<nsUbG"
    b"mUJTw+e$g|wykBn9xbby=U^1n&fO$zGEsK@MESx0GxqHaY8lg@yCIccbQUiq#oj4)KV##$Lu0$6wcqS{g4feF?%BG|8Jn;!FQ`!8"
    b"U^u;Rz4$w53c~AS7HG(feFBr1U)Zz(@j%R=u?<12Iya)WAPFP<^57m(u=YOR$%@KNOX3@%jw_=vcxVT|-Oiyof+M7JY6}DDLFqR)"
    b"N&cn6$we_YH6Rn=MUg#qw(eU97Kh;b=3gp5Cw*(oyO9%sAwMz{Hr=&}TNRbBGfeA*gX`|-(L#>K%0$EmsP^hB3m*Q)WR-uANp;s5"
    b"12u7z%l{Ys+PX`MF+9<Szzm)0XH;C2=NL5%6l`0wb+O5g+uLAznRhFo3WOo#(Bq&>XMLZCB+YAa_(<R?*nvHq04l-uKq!#F(f7HW"
    b"`rc41x}5uWPRX*j<~jvMbkwsJDKeN1)}mXbXkd>hE0Q6-WbQ5|BYf_!GLq%;B&psp<%H3G{sHO-FiRW_5E#N8EBSL5rH(}#7SVRg"
    b"{BK^XOi{Zk2FLSfpvj&+V7^ga+cbAokk*;^XJ$q7!Si#%3uLJkui#n4VINiOaSl^i)N<B<{@$&X+1U}Tg5Jb!3i?Bw4}NpyIb98g"
    b"=DX}|t^QbHiv+9sUhWFFd%zL?<TeYdb<L&?&Fe<ugA!m02%>hR^K{9!!4;|h4A+yfcRH5n9=dD<pbT>yDuFk=Y4V;3-<TZiEyk<f"
    b"+e?4~6>+eChVyw^%Y@u(u0-HAO?$clWb@?E3A|tnx>0y%zj<Nkb@<RSnVyITTw*S&Yy6ax;OLmEkk1~=F=szo)W4Z1ym)vdT821}"
    b"ktvZg8qR|97&U{5(l5%rjE}f_l~phzMOoK;x=CJx&M6XD8K-l)S_3mpm9g(!1sYd|R|67SL2X})^ii)&SL-`h%%xt%W<rE*Qb`cK"
    b"d{91ufEs}G2Zsw=sN?FLgB<bJyC2fQDZDZSK~pg#>uO&e7l_)o-*RlCW9l0GYnFc&wBuu@q$+g()mvQpsD?YQ<_r3ss>n)RigK)g"
    b"T3zW$R_8QQHc1&bVwP<}wb)rJM5c<tkLmXm)X$|Bnelr#iPj~9RP!^tK68uAB4v|R<iXZd!anzU^_g^*Z=Rit95)M<JPj(fFQ)#J"
    b"+;ikdi|Fg&;-Ra7LFyo;`gii$QU3hLJOlUHmx!g6-o{m^5kpX1Munw#D#Tvr6}QfVX&V#q<?E#GUM*Czqpa`|;?+6Td5!m=2GY-w"
    b"<m$$sJiE$b(N!If_eET;*O!||KxZjP4@TB~T8`yf>c(~*Y()=ttRK~1T&?p&@<$#Bj1dK-&^+sZ@C(6}kEawStzvQq5%X6)NdezP"
    b"1j%9$;tY>pYdpiSs081N_t_v3QKsd4D)J!?_KCb?0?dst!cBm9#tAr64JFvW5cUglIJWfqH1<#M=M&07O{<8ewkZg&f!D(*>&|v@"
    b"4zY~@e4#@)<h$!wcZO-|-xLFWeq0%$q0)vtGW3^D#%7QB%@p7SuF;H5+$Fg1nsi{V{Ow|K1$$2nlv(5z39XbYmy}ZGo*;((=8NAn"
    b"wgfiHdfy%#vUQXbyWSXyJq^4Ijo6EkMHsj*RH5;c4u_#H=88d9j!aKc7>vbD3l1#gx5rQ7gl&K<`k}ms*mJK_05QKZkZxSF`YTa_"
    b"nmZdJE{U+%)3#&)cU*(?=fZ2?%qFI#m?9`ly?d~McK}_bmo$C2@z@@K>~s}dcrR(M5oFYF()7ckcU`1e*{Ow%8cO-NCjqWktRS_v"
    b"Bcshjj>_a7#-|u$I%hWduPi~3*C8E^4FiOFu#I_qU+^k+aZWUXbIjoj_@|reFHRfLH>jbQIowN<>f+Qy>1K=KbX_>QgcvbW-er$2"
    b"hbCv_1HkcxpWgAob#_w6ZeeSQ7nN!0N5<CDT*9hRn>PAY%|E)k+TvGUK7?7cEVGzzGi|<7*v?vCF<B?^^-My30A$?-mn(CzaA^Y^"
    b"ljk&#izu=3QOX&UXpkHmAa?dXss@R?-}VgU@g~R3DfJ+zQWH-Mv)bS>2u#q}dwDB)1OdU^2V!wixQ5wMjn{RW4g0`wVA45&W#ps<"
    b"8?RjX<JaRuRskXt!OJ+uKHg*Fct*)HDDiB2TJ5RVJ6|<xD#rrq(uYMZeG#YoZ7Eo&ZzDPHd;8D&o;QRhp`XXj8t{&W8q*p<KBd8|"
    b"gY+z?%9CA?Jps4NtQmmRLZ(JT-izxbH}Y1eLp+g?zB}Lk>51uQHtke_8yK98O;CXYdTje4?9dIue$43BPIvDVHYy8aK@h$J8_W{i"
    b"+&9dxJ-1d2;Jq_oz0IDG@`2+tg=WW<_<__k7Rj3tI|?!nq1RPc1^Zq50CP%qj`o*Mz-`%!BCqi9`-@U;i>6?pUpwf-Y`J&=DGO?f"
    b"*epbN_*}3wNAoFjE-sgZV?t}(v@Xrs6$t%R*x_P05$Yd({fx6_a;47c6gi_5dEb<`X0<xOQv>BtAmMJkr6}AP{hZ_JU<{yf4Wn6M"
    b">5@}y{7oN1n*dGSyE0&?Lgct{s*n!#1fr5iJ^|6;k%3^e;7btz(_@VZ7N;I4Z7*L+V{&zhptAoTj0z@C$HT`$s32r}SQugzs}Rbe"
    b"l!N$sL=lfN#+p-$&}13VyU8vI_8nB<z6&H5A-h6b+^*6CpamS{`JQJ)-k$@?VxRj=h96MdH4nz-*?$QaHYqVtq?IZh9E|e6QW$T4"
    b"-gKMMje)>=ZCt3EutT(19<XX#9=*T%GD`ZG3L+52WT`>*#_cHeDLcgxMs6P|t9#7S3@>4~$nTX&YJCxL?Wj9~+Jy}vQVfc$4gtRr"
    b"@%>rU@;8hqb*VmSbi0!sRFj=zwy&|J-B~N&FSE$K{2NkA_#5Nl(}M5GU8;i+<c!NgVLgTkTF_*spa^?<%~7iV#FPWi3UfQ4K&Na="
    b"(m7L<cjO<)lX@|;6k&KlFIWmub?IEw^=X;fRz3=Y@}(?ISmkr8q<7>`bwMQ`gEJ95-a1`>LscZ%@@(e&^?Cx9BO51Gq((*3p&5O!"
    b"acDatW*b@rugE-@-zStjS+s-CbqSOg2X%vH(tsxiH*cWR>uDoHR@kw)b^UvaR+AKq&~E8}x8-{zvRPS7m-e}+(`g!6q;K&y+E#hJ"
    b"5E~On#~b|JN{)&VQDj$){0^3&f|IGX!bWB^tsbWeWn~ke4HWBU8=X^>B(?}r#*TTlkzcyM;2ycHSfqewBdZ4OTj(UO1sKTkUXI+8"
    b"8)z>`l(xk6&FeSb9dn&d^xle!=|`gj2(38k>wRBAPv_O)uy{K%m#sF7Tqdq^5f0ptV}V#yOOt5hm%VJWWwXbh5{F&z3+ix^dETF="
    b"?62kl0L4hM%ykM2Z((^&m_%9RqNW}$F*e5KuZx%}aA4J_hZ{B>IJ7mtIY;*sbK79xoyuH#WJvq<KE$HT(QhYQH&ZnDD~q1do6zCe"
    b"_Xo)6c6m0hAk8Qro_4+3@R&C2<5_^H!KHqFsyAcRc1h<;p!`@a4C6U=t_-|gFybT|avwOKrY_HY&7tNV&${u}h8&r?#$`CS?$fju"
    b"j+(C9%u^+7&YSCmnVD%OEGoFwJs}&&=Ug)+YY;&~r@17^*F$1|p=8}5UHGMFrF~Z3pO#H|INZ1x3_tQe)adv4x5oH9EcK=-qBM0J"
    b"UW@_?rRM}nf`T34*SBUJ02QGEs6C}jPlsH<6mqmEnt_IpZ187JY2jF!&-BIPcZERK1A*(o`AaR;SiXm2h7>!RNjFALWWFkmWXv2a"
    b"bxvtWLZX+$oJ3dr<j4$TcWcsNp%Qrm+u<L+N&Xd}ZwN(~j3wF8lXWavQ=rS2%IdxC58V9i_nDE66D?q$tCSc}$s>=HpEEYRLA!FP"
    b"wEd7UfhVs^tg3tOvhrmC&y#)`e9gE!YdLiub56=oqlC8h$#cVeGYh9Pjf3=TAyj8YA*Z1U&eo|<WkIuPWG`9dIR#XNzYbmC8(XA+"
    b"4sytAy82pieWVF+#d?135v9E&X7jV2rybVlxIe@CRdSLD0o3@1J`K_zqk7kII)zDq*`Zob1*#V_$zDfpL{1=Aso*rQnoJDtDUvAO"
    b"$DdOq8Sgdm%61!fG80!Q_OsN8t_zawzc=c4^4pvlgN-A5Qqx|U1Kl+8ADE_b-C-&Erix6mv_=`|d7^>op2o#V!j!`E({fNwB&6JO"
    b"ZKXwWLt9D%_X7m?JxpY`)Gn7+KhCkZWxZAfQcNN2LW<mGic77hV|MEgyq(R5vH9H~chrb4us%bosaj*=dQq<m9|K&PIUA@weo7Pd"
    b"%-~`aGN#XCF^3HrPRH$Ab@4(SB%MuIoLLgX0hO_NiE1*(m7~uj21|@4hC3f$5CIcty_OmwYh4F&h|G{%XqPMzxn-q$$cI1v_eU6y"
    b"{)!@gWJNQ@A<zT?f*wYwxI$FQ*nhu0<m^AheUvn$DrUc`RtjimUgOUiSTp8vENR6=4eK68>U0U8GUx?nK4uneu~oN=I$iA_*XYs="
    b"1R72^Y?;fY#hp~q(~#Jab|2sQF?cek<~>squ0PI>Pw)c?c=hb+O=XHp!JWM@Z;YR?aPF+WAYc2)eVoZWRznYerQO=*wde%KUn8a&"
    b"_d(R>rtIIi2lX);AR*co6kAWJ&Eg*3`6pbjLi&>XjYu0*A$27*_cZ>Ji9(b5+$jmJ!0(0U@|?8=35@a@_3Meojc{{mLYzVOvaTA@"
    b"8jBn`hzN{!NCOgx`k`Nb9@WPApX@1TQu2Ziw&FhM4+MQn7|}RNmnt9Cg_W$z?43&NE7HMm?A8^GBlutDa8%F;ytr%<eMZ*P1tw-w"
    b"rpPZED_~jJYSM`tZ0m0;dY=29FTt#X0bIw}6y57CY$}#Tzj#{sy~{yKp2;#2zm-qByWoO|GC>X%Gb%3R@7g?H!vWH;4Y_8I>_Do}"
    b"4{!1X<}T9x$KG)a-O%s%vd96_h7Oh?jU)q5QvB9J@YPWyilCiv4*oobwqL{IC&z(C9TQoiALFS>9<9wo5cFH1Kt8e9&_vzUPpWWy"
    b"HPDSi%|44oooepfbf-#Jo4azHOva;Wk!{Cj<!8B2jCj9{LN_`e7FCD`#EJ=eCT7F0W@-+oN-SRPq0xh45-m10&KI6&KKXjIkpCY`"
    b"nrrwT!48E{)iz%reTB3&b=Jf?le-89_u9S>(0ZuIoCuJ6<}>;bgKoIqN4p-hiKU`RXpRCOWUHU<W$^w^s+as3RmTM#ROGpyzAyjJ"
    b"`7ekrED0qVnu&aAVD!DHaeN;sdXY@ZV(<Jb(@Q7}kVt{FgeKj!VEiQnGlo1t@ZRnTQM%Z0Mb_G{aa1;(2pMDEiC@e4+DuWGFo@d}"
    b"U0;=rSeq;*$-P)EXeMv=BcAQJ@J&4W6KA#<o)bOK22qtXp!yH_t`9HY_cXa)-kEybMz!Ow)}-Yx1Qo9EEOH3H){o?eJVosjc%O8b"
    b"wNZwMAj|u_Kr5%4{3fzYr-hGhnX_y;7+81N;T!O*c_N)tK~DfrP!ppbE*QZ7;KP&V;FLsd+s&~apLR;)ByU&vO0$;kP0o5NztmYn"
    b"g`B$Qb@G`<=!<NM7;MLSPIYi#Y24WLK=n}?zm;brz3^(5DPl_95M0v9BIa+R#arcR&8G4x)9tF+5fxx^4He!v1buUWuk>W{lQ%6b"
    b"0Pg^fIru7=$lNE@v2qT|s*klta82mrQr{r!d1@~wc3TD^j)YpJ*!*~}lb#0cq*nt|7<3QqeIzjPU%kYGhJdXaq75$JJ^ovx7D|U^"
    b"nPa3H#aE*~G#Y$Hbk`(zrCW9NY9;#OJXwJXiDOus0nqrZ362Dha|)V_4S{_Qr3Js8B7p!6+`Bz9>Ar#G40|2V4x?IzMj%Bg2@jgZ"
    b"zN<BP7@@<4ZL6YawhY`L5o})fT|UT4$kK!c)I;>ZrLH&MseW82O;6kNJivZWt7~Di6!mMm?OC&n`b{2s;{)Ty*dg3!cMK*kA3H2!"
    b"lLPnTA&r^Hc#C_bhVX*AK||O?mha>(jPa-5Uytd|rbQ$HqcYXWIdTjOsd`}{Yr*g%5te%IWSuQd4rZ0l-gL50r4sa1jpeUKAd)yy"
    b"N3PgB5C3zwwzku)icvQXeB1ApuMy!CnwKkn%^*u{3_MNy%kvhd6trLxeIeXf@FX4;TOEO50~=9X?=qdmrE^F|B$AV7y5zy;1mN2|"
    b"jUjmS3_RylOLaeh#EVil{87&Q^M=Br*-R;RZ)4=O3+sGWn^x9>;Il=t_7QQskl4QZ8>-vR*?b%eQBD4Ig`G~gwW8L@dTd<$RB?tk"
    b"r#nxyoR!<rkme<0IZ8dskMJ`u1Bx`6e`X>k3Qojx1@EF4ac;Gkn~@i;B#<)-pX*^;nW0b>o2a^RQ+zF!19-c)1p`ybG)txH`~}!*"
    b"^n1yz0DFxNupSm?eKt}Y89pC1hz!`G<5W+Kg4!36`|3Hjv|&_RCd}1s?;CWP&<zi=H$(eJu4aGI>NG@HU&$9h5(th;v;Czp{5uu="
    b"_~m&1XyNR*BqV8k1-SEXLB6oO#ol5i)r@?0O|owC@8WWoPIk~oS^0&Ngh<>%=t}>2NNGJw5LW6j5IO!=27YGtWJg;+IQK#Tu+6U6"
    b"r)PyI#<SMTK!1o<y7kAm-pe*bOOK?Wa8sCC77i-AvP@!2NS(dqoZj_{9}*ifWL2Q(!eXQGlT<aS<1rWiklEWwkZGI#d|;mKm&8$1"
    b"&aC<U<L^U=!+}{BoJFzR)E$Nf>}#Pa4(GI`Qn^t@CwQq1+S=q-noH(&SkpHVK)H9$N1=fhxC2WcWd5L_Uk6fxVCnl}3mq_3E-(Uc"
    b"U6TnN%71XukyS`59DGt3rKJ^ava3gd>73M|XnWey`yQqNSKQlX*Z~XW3nZQLIUq`VrEf;><@{Y$ht?U|j;gjkxdP0ePd^sg(xYRA"
    b"MpF_p(vq6!!qEBhjY$FdS{LGHOoJOSeYn;G@iQ_};{-eg8-SffSp$_s4@C#*$6t)OtSSTKc`KL_vq4%@=<uYIy%1krHc)FR??i`Z"
    b"t+@$u-bx>JwmKtnJb@qIoIU(Gdg>C2n_s$h3D_*%3CO_5M96W$)|xb4C#j=PMSVJ&xy|k4E+RJo&MkEmKgDtBCWtlVT(({$ZRq-l"
    b"_@cvBzUPJGQbm?t%s5pMO<4e`3Ip|_G+khM7Wu?W{Gns%4rRfL=2;1<@s^lW8X|61SNe<Je{ifYB3?0P5D}0CN3T62e|fE-M*tK`"
    b"&jq9X<OGF#iz8hL1t)wtVqnX=y(3^);FQ;OivvfzgGHDBz>UP%Rd~Xx54xRX3XLb4I_)JXI1A1!b~}q(8L8A5#K@eP<V+qUy(~Z4"
    b"O){_X?#yn!M|e<9y?5_1^0C4vwyvY59CNRu7ZppG%C6x`hGjxSR%&*>uInn;2n%oyGnk-x^00NYxusb;#d0Wc8nopSeOfLKVF+|N"
    b"C6@Wv2=Uj_4=g(x_A>obo-m<@{?lcR)Tf8TRJ@)FU}UF6>edWtW-<Nx+V_nNGQ8Iv`i9cvzL;;_AQUl}N95fk!Urn`;zX_DNk3I!"
    b"FO)ExAn~0Tj1z#S0$U85s;{xr^M{rx47+>1x&zLUvY_YBMHLmuYIxp7LN@2t0+nE(u?OlM7K-a7U;T2(pShZ*i-VB(%-2`yO-ex`"
    b"o8xBsP0g$FfnP|hdA(sBJa{PWw~y^ws<+5|o}EcU)Mm`ZFU2R<39V#4><;z8ZlnIZ21o6g9wJ}v2U2^Kul{B;8%bNRwOTzExK$zs"
    b"F_yBuhDR<O->5^uV?L4Opvb>-JpDM!e}vpYuMAm<u3GITow-W`U9ab?Z|VL+JgW8aXfe|7?$_W{dLqWwqShJ!#l=B#OUC6M(0esU"
    b"BS-h587L*P63x>d_OwPk#_?mhN(*k(bp3o^ivS^W;b`PSmyxX%dFd|VMjN49*YI){R%*ggqzuG086xR38BH~V5Xnox>^V60feWS$"
    b"e{IY&j_zI(I0Nw%w`ao|AekE4Y$Q?{_ctOn=@?&L9%DR21mtyF(Ywq6Z8Xwyq&614<jFo;-*07yO$8L6d_W2RY-?W7QrFKKD5VKU"
    b"(RU&p?c3-RSjb1ahdikcA+&2x*-W+I&+9AldYS>?=62`;M+Xb#%4{F+x8)W?&O@&8&nHxNBUQm4uPEalo4YAV*)3MuJ&e)i%?L-m"
    b"I3luLe;44|Ufc`5K%4j-vt;ty#;)aA{^FHAYBq0zUnc8`qti|{CJ_?CLJ}$5L{eqJXE$#A-cPDPHU67%7h4WFg#$hZAS(#Z()Z`c"
    b"ghfik1&JGLgT@}Zy9CLyzjLed8(cTjj=XJ3jofbF2bT>XfqhNqpv8EHlXC$>Q-6+U05YeB*Yo2(WW4(`j4-AEJT}iifpqmluIk2#"
    b"+~MOR^b^Vq|EP*xgQyvwkPnQQ`i{(ZvIrYrz=CM(@BjdzU)=K%9ErLurl2TvE5p8ozUbx)6;;3OXv`c-Mi9;oHE>!xLjItN<*gb+"
    b"ena~Eh@vO0=Qy};+nwftmNoru&IlaUlYNA}A-b7fJHGl#9LCh!!dhubc7nYqJ%6;>0FUO@WBN-Bsx<(%&Y<*8Fnp;29CA41Ms|tG"
    b"d%_zZfQX;ghX3YI!xuPi75;=0XnTj0rpc}?Rb2o85}_pGEi5q!?~8VE0mMH}9_WCSM3U8r_=5_O>}y3TV<}WQzu#3?DKk;&5K4g*"
    b"I3RO-{}>&R|4uZQ)IK;eV@IqWWkU!XRekuSdt>Iab};&k2s|<oE*l}J4eRs)-9EqiyHUc<jbV==yZ8ECYY|`1Q=|{Jo?Ckc0YZ2J"
    b"4gJK4D}sSWhDg82oz(t$(*seap~=sox7Z7JYN4RV2U7r?4O+Mh^&!+}<=0`AS~hc4K)M)mPbu?P9a;SQls5LC3p$aAcf*0xeAcuu"
    b"-1`j?{Ij!~M_j`iI%KBpnbc!Ifc*d#u<JH!yen~k^P+{hV~9hoqZjMxnhMALoiqZ~l0Q3u&!xNN3IQCPpBnikRgiql3)Eh9OXEE%"
    b"CZpMv42V64m9Br&N1#V6`LI{gXlIIb@(MPwWZR-QybUa^o1TVwR+wv6>9AVGRP@2sD`dkB3$Z^RQN6w~%;b=C{_UfY9vWFJ!eaJ*"
    b"+-{=AR2yRC_AisZ_a|#Z$;i1Pzx<*r-O>JW%_m&*h~%)$G$q8+P&H#I-oQ+tq7uHdD2M@Ag{+@R+Hz;S$qY#w(d5}v7lfeYxf%|C"
    b"IEvUqk8^K+p@u_a>?}9s1O}1LdoM86Tw5YSlN;M_{knYz8jEFmSP&TdF!AB$Dw7&TC&mzVdD!+2-hQwR+PvJC=x5v`82zC`!lSMN"
    b"opI$um8&emE=8s=0^s#xH}$-MR{VAr3Rd}WX8vwN0c3ZOf~oM9FJDqdfac=!$|iYfep&X93#YEojwKNn8+M<){K;D8PRht-c?}Q@"
    b"%gK<(8s)^PV*h3tLz9R)F6@(!ZyrdJJ71Hsi5)39UJBRrPd-E&M}=vsl8))S7gGjyzwj;Fto|eH3WXS8jRUXv6F?L3w16BXB(I_("
    b"mCo16WZ)b@!)Plv#8JckF{SjA4F{`X+@=|Xd&7)U>lLODH(Ynx?#>2ElzayF(T_F)RLn|^uzKg&JwvV}MzRSs3;0N`_aw~$Ti+ZD"
    b"eiYyD(u1TwlkQgy%~+m3+mHT=#jn-7<|cVlcAjb>n?Ou>j6q|LRbo=*@s5puft8rVhL=HF(dXle;}7wcr(~g%tgh0lt%}0P<Q@(s"
    b"x`u~13aIfpq2cCydJ5iudJLsfdT|x?3i<=Zyavp@S>x<96trY2brd#`$ZMQ4Mkb=eT&w+aVChZl67_;xi&Mx+Js$6gM<@tcbZX|T"
    b")i*+iBkpXzp#{b^vr{I))BA3Sbo!=JC9HfVTX(WT&)|KzDDQ?4Leo><jM&F)yN13yI1r)EbD?CAo)EcLJYB<PMH!72G$%rQcH^o)"
    b"mqNEKoPJ$_-r(5WpLqt#NNAAYhYf%{VrF!5PMs%?GmRY7Y`P}uSum5438zM=KDv}no_5T~j7`l3adzv6FhwCr9*cy6j0;FMFUudR"
    b"q9XQ)v@~sBWWgP+RGL%`hf*N>+*_2g>XjPfjV*~i;m;<LbrjdF38$iRz*>_5a|6tc9f-|8KW?HpKj+r%CCyHh-f`N*_sFIofbeM~"
    b"b|LTfl{z<qvn;~lU`1{kp4kIC;Y-nCXn&ehqa)!$cFY&x^OqB7fA@+miD2sPRA+ho9}GTt{jhy|gjvF&)BS$`>(Y@Ql<gRbNa3|-"
    b"=L(0SK|vzs#GM}Yz?6@nUJTt)?-#~o-S1z&%(<GynS@muWexY30+!6hBt=YveM@PGy&6HS{<t#G8x9rQ=8i<xE))LXca4-BwbvnO"
    b"X*FPrwyR5dI}J=WW!}<rFZYzeZgxy*<$B3<ey-T}Q<szf;3~fp;JWDUxvn&dF8NMt`|sGQE_M0}(Pm95x=I@6f#lVW)Cc&@2s1!P"
    b"JnQepEaf*IhER2b2ad`N)bz;8SA0TGScrW!G)~|kUVp&p*TYQ*!qO*D<2k-}&H1*{QU34mFFI#gm35^Zqg~#BZ3Pmd_0lu-%)TRz"
    b"k!*0#UwkdlA;Oe|U$sf_11jz@UTyRPC=xBii&m@VvaPv<U&4~lC?NC!*AAid=~HwTS*y6JTZ1jzcm_m4XY4w(eA*lvi53mm&#ATT"
    b"0N8~eblXPc<)J0Ul3n$Cr~*l!W%f!F7q?H7LxhDfwhEU5=pF&_EXGCy2-k(e{5E!H%DUYVF|nPm5Hxs5R3j03+&yCmIx6^4s44fp"
    b"k<)p7vfKt?Ws`m$lTCz!5pfZQp3gxX7HX#Qkc+bN$76H>6xD^s!cg?;GPJZ=G*(WFm|tIH=D)h<S!h}5a@4+nWVEH!&mx1?v-6(}"
    b"@1l9#aamb-yMGUN#~<aww94F1iDw6*0Ih+i@Vkm3`y;bDS`%%&&yU|lQd6ORD8Ihn^K0D#)&B$Dy5P_y3UN`pm&*D4bQ5p^kVt(G"
    b"w_<ROgWG-o{R?&xh&FrAN{!HCoR77$g3J0nr6bO)j9=INe*0Gu)qn776mrHLSNA+u((E^vCT73#5C3MZtD|E*iSiKP7LM5WFxRd="
    b"U;4T7xV|A+N>3>>`|DH9H{r;d{42luf&G8*coBGg*d%yZW)-9lzyD6d2sjjdNL$dj?<}v7C{hk;1FZgH)$$*8x-3lfwzxI#f!idJ"
    b"Z(4H&@)0@uZs`f`a?Rm#O`ruN6bu;Ba0V-_p|CNFj{=UjF>H{M6g)dXL?+LhVUsQPQyIrm%iJ%zsR%L&oAQopIr43+Odb~h7KJpX"
    b"z+GG96c9tfy~2r)l)=nIXn@`^h9Zbndln>&)D~>rY~P6N9V7RpcmrfXt7M~{jzQ86Q#=rYF1vKCi8onRQ@{j4fLjahXhWL1PwXu~"
    b"<Yi_tpI`BKSn+L$z;P$vvARGFPl^i|Caqo_eI@15ah<_^9Z_=$Ka;$l_~=RF`98@DSg8G{ty`3rg^t@2Up-^cq(KY3X1lka$v=gf"
    b"9T5~H&4W#N$`z^)2H5MOz^60<+F7p08+jhON_p7?x-{L&3vxyDy6||oJhOBKh<m~~fFnBy1<w`1%6VsgGM7DSsxjt%ZBfdz&-QD3"
    b"RhIJFscaYm_H5-<s~g?AM!6@gE^btGp-|H3kDUqrwyUwlwkg!ADX>4qFmp9_Xcx;ra8up5BDXJCi~Kg4wY{A4Z{6JpuMtGZo{n9$"
    b"RXT6`TX-$}=Q2`pfF3CXIst3mmB;wVbRrhaVJ*ijA6JVLBk0ax{5RCC0P)J)m{JHmA$G>%#5vA|yB{r@HlxvS>(ZnV=uZog_%VQ&"
    b"a#z0+A<f-CSDG`HgniZlHK8Q`=_|~wjH970?Amwe%_zJkL(7#H@3C@MFqNB=M2$c~y>B&C;`f&G2-9a=$3unz{4Jc|P@2VozIJSG"
    b"xex9BjXggqlhvV=&C^;xC?&y`<%1U0HYK-V$X?JMT_+1}&{Elfgb7z~y2a3w5J(Rr**O-DBh4LIXQ9Rdkiu<f5yDx3wP3<+sfPfo"
    b"7g7*I>~$M?X|5NW<9L^*mNo@bZpy-OvJqT%8xKEOO5D7eF}@L+Y{lCBot5`<hHyJ=^B+dM-JmK&VM;0+Gr-Tjh^Hn7@wV7j|68)P"
    b"iyEkOb$%lKU^1Kq)_fXjLd?nTH7DlTl0e)4ZPa~M#|p$W%H=H5JDf~6ORsib+}1)A8N@63ba&r~+KlP8`uO_!8E&Z&Sy<7aP4P9("
    b"5cy%z)6e|^VFe7}F&t<)yKs`H!gWnu8@|U#y(?gJG+~Th-3S2rgQgA=$bCJ!Jyt8=ZI{BkEoWIUy*y)kcNwJRU@2dg-+G5((YfC)"
    b"5}l#HG9eQL=e2cMyj{<K5{i|xA9kN0ATN8uF&!opo6gjoUl4timZ-p7jH6&dXmP%A3Z1AQ${_Io0PmEIMYwCYYYJQPBbx{|nM2G="
    b"jtlge8%nL~AWt>8@xoaEnC|(|^PN3!HdD9l)PIRYeEM6~17G_CZ|hZ&w_y)TxWl7%S}D3#wC&_$u;GNI{DE;2Wgxq>^{)=ecmaF#"
    b"^n6(_Mm&w%b=k4<Xj&DsH+VSWGiuQ4Fg#sYaq&U>S!|yS2GOp}5!q?tuoX6=|5k3BwZPFLTH%C+IAPby(Bc{N3j9k?bpt(H`IUBv"
    b"zo)nks81pLkgJ)eWN?HQf^N3J$HFX<RjcpUu7gd+`skMpGzZ-QhEP6T#PzS{<~yC1?=O18m8%`KO-!Qvqpsp@dQu&tDl}Y+4-DT8"
    b"a!=?fkc?E9Otb2Px5^*QZ4Xz8Q+qXmbyc}`C(3b5tCT0od2(U2W^`~U5_Nzrqy)Hd$fcU8H4*Hgma1NsN}x@(;)V_&DLi@SpIfYQ"
    b"Yy$)z2hX{r9L@;<-b4{|UbCyk90kgUUR&4~O=E*(qWki)OO+CHf<GxMIa0gViltl1c(IbzYgJ=huL#%5nal#Mei=%qO35vgwUF7`"
    b"qxr}{PnA?VLe`Anu=~ZgR1-AH--(pmPYOPt!PdDVHJ;DC6pS5gF0+&V5O032==@?S8CX*Bs9?BKaAEird)6Ie_f->I=(l3@d6;*e"
    b"X!9qOEH5BzK$n}fU82E;Zax#aksGo=bE919jpM<ZB;gK*L&0av9I;u5h2NMuU_NRfB;iL3ko@;)_+Fgq#vq_UY!zzUT-2sWHa26w"
    b"nHK;!(cu;jo}U=vuHZpZ;^~4jkUk;txDDym*~7aOsL4?ni^fAf9pF0en~c#P6sx$oUW+WXF^o<S@C31oR6Zp^F}iC@69%%2qhjmr"
    b"C}5KC10CWv53a?K5*bwMghlYA?^`sNp!s2i75J;wzJh}ffI=iHYaD4-Qse3P&TOiQ^nl6h+{Ppppgu_7f+uT&axzMpR}jiIdG+6y"
    b"QlW~3lQXD!?aBwlT{WIC4XGH*iS>Am#%4fCN6x&0IG7qzfTIh#`PfYrz(4_ZN6YAmI@%f@=z_Kus<!K%UGh|9t0G}7dLK0&&93{E"
    b"tqRmz>~OK97!TTyW_aL964xkf?y8APKzOFMRcmzpmM`lnz)<#1Oo*yQ)awcl$}fshXy6Bw3VwH+P;Nsx`r9<BRrmjfAzUFZIL2X>"
    b"YXLvZ{a$DL(v-}y&UWW4U{#PH^P`>COX9v?WT!x6P8GdTbf=faKhZiG>p{|28GY^FD$`VHcB%0cibeUZG+izlLRvG9wIOebMg38g"
    b"KrC-!2YwcNF%A@8j`u@z@OaY`n@6QAu{K*!@M)l<NJZe4#)k<bj|^9h^Q=*-BRlyuetCCo;`bR=ok0)POv5Sq+&<HOA4q09iV9-="
    b"L>n!)dE~zk;w1G1C^P_uv%gfisv7xm`0G>$a4}>P5MVR8m_>aUGX0ivUZS{8YwQXrAn9JVZFt*@ey~Kw>7Rs=au0uxrC13^H|ulj"
    b"Mhi9bZC`D>!5(AsS48cIQfumXQN58Y@Qf$2+6s{EN|$EL&saOT>Qc!+XM(5dh+z>f=Wh5_CKxjkZ$F^%DHWJ1!6*VgmEH|YWN+pS"
    b"^H$Jr7$0)$%M1A81ILuoK24%;>7wInSkD^m5a&nBnEO7y%bw4_1Uu#(opBLH>K^Et#}GJ-bPK`Uq#8CD6EMyNq*}e*lVY_ZNv^Lf"
    b"DO07CHec?)KQhV%1~gP}K8$P+CT!0H*81=C_V(!dt`P}uNDO5AYD9jny5__>h=p=>(^8O;$f4Y+V1!Xm4x*x3L%oNPuY+A~Lp|)f"
    b"E7jz}O&BfS>t$s|nI1PH{$#7@>JV6RtQ8)=GKRS~NbYR`TKwCuzJjspWPfVw&gJnMZ6CAyAZ>S>b6EbiG+#Agi+l?nEOYAVpl??F"
    b"l}&yt)jQ~fDZ#};DAn=$#l<MHTHoxZt|ro$I*yQX>P^(DX@5MFx@2E`d-Q>!HL#N}Tt}XH_`X`lLpd80={Ar?VVKTHcos4f0D&(N"
    b"Do#Fk#oiJ-W*TMN^?SIK%nblZk77m_SVmb)xIHX8b<N(R78nYtuk{a8BOk<AA0w)n?rHFyueEfR0iok)%FzW=utL@c*E#?J#wnHa"
    b"I18TO!pr~t{jLUdV*X@5&|3$Wfd#W0RPR@F1pp*eG>#<ATx;k{HQ`4zK#}B3DlUFAXde}|eet__O0(38JcV1`Yy3!{#htN#rpKoD"
    b"kf7ZE*C^}ZT3LdY3<|QVAPIVTm^xihbWeQCIi$|Ho?3Iy<8@JU$`%;$sLz)BiH4G{Do8W{(SHxUG@!2=gOb;cW#K0h;JLSaVwjne"
    b"<mrbD&@`WLj(bBUQMGQJXeYBJPPAx3IumCeh*-lp#Qf_1^{%AvgCva0<&BR4@HBC&q;md{;~<O(X}DjL=7PNGp!;;<fS*l_KMfBt"
    b"mdRS|O6HXcj9jBU9a}xp@*RpLoGjzFk7A=-+jK!eflZI0oD1h86ekNR)yTmRA7w6Q-y(&AVy&B{l_I531I!;el*C+rhF#ExK^BdA"
    b"t<@J41Fd1oFsXH|PMO=H8!<irx)kTbX3-|!CqYqMVNtr|X&i_=w|B*K=@mQJ6BW-ofa{}4eYj*2u>vS3VI$Yg);l47-U{_x5~Bmq"
    b"Ek}y#Hry7d4t~1RYs5r$=pKq?bEgu9S5m9Y4l%#CAZSGJl#UyY<NstPHUS&xyHACC1>nGpexxI-Ta!D|^Z8rKOUCmLyVSboM|_l+"
    b"t4zO2fE>7g%v?k2n1fVY7~YQl*$;FHKi~p6L9wQD6S*OW8A~MQJS)Du-RN>8!Li97UFkdcMoM2dXPG5sp{wY$))seEbPN9b(k@{="
    b"s#5VoJue=1>Wr2mBSb)t|Gg63&=nd>4U|;{46UGI6(Gvxl_p|{w-_avJ*;7&|1yLf%Ym1VUI&*9g?cL$_oB_zt@j$5_@<ZCDCdv-"
    b"Cb#5+-4y{5J1$v-^7Gg+uE-D9r{YrpbB|RV0f)Xvg4YNP8t#X#UwL>@9otB1Af+1630mtw2YDdfBV-;vjZO~VeW0`n9Xu+9zR&_!"
    b"t73#lSS@G%Aq`r6tIbrCIF8RALH+KJJilJka74a@;}?YT$(0x{Pyyc}1zPrh{YEXMsbij<o^&MNs}VJn<az=}t_7|55b2ANF*FGf"
    b"#wExJWAQE27|r+4y6#v^7dgllH%mjz9CR?Bi$dJw61#FWOP0eOLdlc`XDKJ&?Nu5Dbs5`R-rgZiz9qj?Dedp|4Fk`Tgo3O=-n?fv"
    b"IS!%X%f%Z22ZF%S>XMV-^m2K^%Axfa*6Ve)4Qo3T*g3f5)Prsy4^7K;CrE+9&}8sTwNt5i_;@{93&N_&Hg)_|&w&fL?mXUy!`m@n"
    b"+wK|i{em9#6B;L-;jglw?emz58#0IXguV}uVLxU3xagVf(Ql&8WHKNG$);c_tok?l3@7#<LzcecSI6GFZJ-BETj-nO=w29<gdG}u"
    b"qn9_-XbX)<XvG)QMOS(x5*7pyet&G|w$%RKqzgeDA4@f_VR{1f{>tzsg+|O&^R@qbNLMT8t>jo7hjZN0wcAoFxL$4)DQ*zCCCOD!"
    b"5Qdowit?ptWE=+PFd*e5u8+E1kloBHQ}~-bjc`5TwXu^bH%24G^tKrk$PqurPjZEUn(3iUMN{<SwK$O*A6>%AAod2LKuoj(lFyUI"
    b"fY+lvXjUr&3quX%;!Ol>R$o7+xd7r>4J=6y4-;tMSdu=y@id9OAwQcWBAM%rNMd~0&+lpTE!%|4xPN^JB9*`8eMDw8%+rw?Y)KXE"
    b"&sJaFE_(mjaNjY3^3yRu2Ms6J!~2pRC_JCwEya`<+=lU#<NiD5Im2aTW7-ErQMFu`5`V+i_@XP*vS}FCs_vO<^N`H-`yzIKd<{=O"
    b"ZYk!%V}N|{5}bdJ4H7p@0@5L1JNb3qjej1IpxlgJf}L$D4+rDYCUHho^_9LC{G;uuec~~Q!A!|AE_y4VNO<yFxk{f@F(l#Idp*<Z"
    b"6gd@be^*T2$9cS<kfq!e8)|cYVRMz|5Mzmd8y^as9(T1f5NUf45l8ylwaSeSm-GP8BAT!eyCle6!`x}0T@^b7pcP~xP?aM)ib$ZR"
    b"(Mkc!N%a*EzVYSRZ+r6Qp}1ei>t|fQZli5L`h{)1Fko!?PSmXayH}!lcqgu1@?ttDE{7QLDfl160`dd<i-Y_AJ#ZsePAfjSLAK?c"
    b"#JZJ7KUm#W&LD9fuqI~l8qbI)c>I-42X~?vXOhBYG7&lZkekMC$#{m(pX`1S1FIv<R)s{4?<EeTN*sLIa7bg~6R_$g9Xln<*Q%RU"
    b"6oyZUbe`uhIBHTmKukoRU!fudAG|zV*D@D$Q$?z2hJuEexjLz{QSCZU!cI@UTduDmB5Pq+l~b(Kxs=+bw&vuBfuy*`Tu%vY9VB=%"
    b"@lm!JJrBEIyHzYdoDvaWH<+C&&Fcb~i?RSe$hCY06;Z`&DR5fmNcNAXLD4Y$ae}XostBU>*s~D^VMvD1tE1EyDs-tSjE1=W3tD%C"
    b"C@El`p|%<x6|6aEV=*QgS`<Q!tHCNc<8Q{-g^yT1g=xF9M8~uR8)AW;=u>}cBNk9oq2%m!32hjdrUDn~Sz@2+*c=|;>0-ct&rIYY"
    b"#<dD^D)KjPoDIXLMk$ozcq;`oK6)u>eajgW#l^Bf0iPy3JtA&4Dy!P}P*^=7ys2a)h*lGjJHvDSXlFo5ppdMjZ!!ir`fPVoB%|;^"
    b"=|_8HSBpSgjo$9Dp_00v2ib{3w#BJ+lj9tNUNL7o;P^v~N6t@jI>5<-7@z;iEh|~jwK}j3`BpAUTJYb%0@Vw>(GA$F<1i4!$7Y_D"
    b"l3UOzV!maU071c0X)$`eznjan^ZX_F6v~l{-tay0hUUOe|GL<&oecUb)Wq~evwnNN+?Q}icmlCSMeqCDKz}@aLb^U7>>s?!A!$*{"
    b"S+@T@aHcBp1~bOCn#@=wVo3Z;bUhp1A9)HdtSQ9Xxv5~Xf%eQ^<Ew#JR~N4C{nm$||9?!glRUzXZ>0rhX8Fv)UFnu{&qh&3l*Du>"
    b"+QCWjrdF9uoB>mA{4e;##w7KT(Qpj>B-T#0)j!^ze5HCwf{Ox`p+>WqfFhd5-0_6i;${*$p7c=@cXOga>XW?tN|onZ?~LY3b(`oa"
    b">RN^y2r}(5esUfPy}Vc3CRNIA>*5U%p#;T6U3O-fD!r95(Pr2-ZTU;|EhRQLLO07TJ01@1^ZPFkJ|3aowyswdVvd9JkKqCxy<M2s"
    b"Rt}lNO}bD>-<n<2c<qqz=B|OX>1IHBXB3=d4lG@V5(9F|a-w3*^h|~t+zixhG{^7(MvPU5`Js*LgDX^gcuY1`rAKOt#W`S-PA#4s"
    b"X(6K98Bqf`^VW)Zpij!nU%Zuy4YevX=jX`F+<Zl8H3mzfW8ar4bU^sa)+GCerMX3$ly#NhY3UFp2a&g9zfcQfKJ9O_fveU<iaz?I"
    b"80aL;>KB_ptwD?cnzoE8B1^!Y*3N3yTDO4hDjt?1G`_N1<&19*F1Cx6L(%`jAL6++=+e_NeXFB^mj}y+!SAAICT&$o{@(S&@zwe1"
    b"+&D$UM^kKQ=#J)IQuR3Z#%nC0chXC{X*PihR(@~COE;XE;pX(5O$00=cBp6!!jaDm*tD{A>}+i?dZ2aBJ78!35;f3G1S6#!i7R2u"
    b"`@TVV$!nZXpC#Huo^___ZaudO?KY!m1^w*47<RCaLqZhDd>SF1`rj{IpksKtpdnY~{Wci~@wnfS;cZnND{YF|Lc)Dq*atImvvnMw"
    b"xC3OUGN5{!L@EfAPGFri7{IpK03#P#jkHZ?D}o8)?1a6hHCECjKrP?!OuTst0Ss<puyAN*Z`{wo@)^w1B?R?Cs$jR+$Np#)?OOb;"
    b"ds5M??;MTG0R8WEvZaMhhlo{@@aMvBKyn*BfzKcV=7-AyX=2ZV<?oAFv;>$2z*gnF3fhE{sYj(Ex^yf7^h@oAyV$Cq^^GP*yENTa"
    b"AW|ud{*?Ae@?hrXAIx3kxr{)l`L(b_ZJyOJJ)zAeGE1w$*Hig%_5&k(n3Pu%I+L<GjWw?KU19<c)63p~bn0nuD_-MKn_B(WXR)@G"
    b"0Ucd6o%Td$`)7Ve98AfrVb-CRLVMO-%^JM7%I3rZ^I&@FIvdoPRV3c41bS*oB~A*+g*a0ERzY|oeVV=g=bgFpLTAB$frre?ii4AS"
    b"T(t|k<=Wk#4XIpT1FQW_=i`}>Nm_HEax7JS=?i@Hd~!X|zo`#EnONM6`Dq-h>9Qz5BA@&3`0+J2(x%xJcEDiBsbyk_aykyOWCLsz"
    b"+b{+2)7B4l2bZ5)6W09klcUX)G5z5xOn!aYjBq2d@&rhhR~3lxOSZ+5l?6|u;)X3;GUGn)4(kas4}Z$QGfhH*lE_zfN`r;@gR;7Q"
    b"2T|4GQ~4O(WO_zz6a>S*rLFg0st1RT2u=@?AgbC6p_@1effK{9m7i~VN{<dSQK%4q{&i3kWgtd2#TUK$CBuN!Yr((o5{dr-{LdNi"
    b"rg%N&p8F-?qs}Z75;oo>ZJaBYQ+RC~cI;4uY$t4*^@fy<J=z2qwPCFqNlL#<rKlj{7fHkkA<2B!3O#cfXfIspwAfT*pX3{>^)NA+"
    b"cWp(B4ogo!qz6lH8NI1T+~6pOd8JH9`AwI*UjC%e5N}mv;Q&lyY&chazdw)ozz`u7tHoI^=QykN=Wv)-14q3ti$G?D*NLrGfS+`7"
    b"Xrr;z|MuCR_gGAnqNQ1f!=dL>h&0OhN$4uiq!*$amA?$*XjkOvc0o!Pg?n}VLvTo@lJ_kqmvMa2;^n}7rYEup{2-Wz4fJwI1zc2d"
    b"oDz|6gYErl=bC~lJ$~Xv>A}D$!#)ahiLR5f=plE+pBNo&KNzxLNO7B#lZd@e^yScWCMVBw;;TNI-ZQj3^tx{enbE|9FB=m6tZ7zN"
    b"!H5YT8?77Rv7uK#-cU}z`i{S}SRnLw-6-dGybDsM3Q~~JrW~SK#=R<t!$PAD_fnCx-T?;`YVQ?pLd8#Wyq-_Xue3kLGC{x<F#XTE"
    b"$V0dwzgsKbR5VtmFs(vhyv?+AdYKcf7_!UMNe4GVFDW(XHbLyO&tPyJ{4clScxS#-Mb8)@&vRw1C$0RzK~;@8?`6fCoso!)A+_qa"
    b"mQ;euaVj>%0*m=x+AHgR&AJ3j5s{|OHUTmmzAuHl!5RZQcm5I!XuisVS3F9~r*XX@`)R}{@J#O7itA?!P%|TQk!O`MX#i<W8p&e}"
    b"+{ucTCTpeQWpEv+5p~3?WGtiXk*FD>WY-4Q_#Sq~c9##Vy~E2}Naz`G*vHTEb%g{!uXA0?1tgBY08f)Gg{6*tBZR=70X8B3@fS9y"
    b"X~lk+%&!y|L;wxniU<_jUGHdSXR;fVl4*ZSnFnjR!R?d{FMV%Mq3P~A9X4^<n&`q-js;x}2X5lb;O~WAd`S!YIxcJ5vvRpMz*}U&"
    b"(>>Ss{q*`$hX|({^wS>@P35TBbZi(TZ)MApKC`jV0fZ~9%llm0V*%KI>iqAb8D}-aAZlr9&%y`<$qAnflnlG41wiO@koE~J%c3+{"
    b"zdH)8*u~7ZXs+aF;G23zL}}QHnK$S#l#=a<R$aBT&V+xiB*Sj5*ke~m-lBy3du9Av7=Zj4_s(%VX=V-90rwLMsm&e;h$;Z<@+S_`"
    b"ooS8Y&pB$FSS06bBBfNomA{CN4hm~sfZ$@MpfL`A|Mzb)i+qX9{|w*cTBI-=xG6urV%Y!=OgnxakhwjA^XYFkI>jTbFQ4y4BLNbq"
    b"k>xeHpz|LeIepG#_+@iAhN!atzA&9iqwx7DV|<G3$%~16*5I&-<?W%X3r$Y8`$$GeOCNEhHH~ae2NB>d(CKy5KSp?V^1+8xiKa0f"
    b"wQ5!+aCDI+W2EfqXmGn>CDj>s?vUua$BzuoS0<PZveno!0(u@+UnX8%7f?g?5i)Hz2lzHtvn8QAdyYW7SivS;E$E%cw7%OBWKFdU"
    b"ffen+2J!+r8+01+T;I|!7XDJ4B2kQz75|X2!aJ^=n{*BK%gUies)DRoCi{ePP8OWn;lw~&W^a1_!<kuSfNWQuv#;KeV6#IJz;ny5"
    b"WS&1u_amH_Krrj4!7V3F?em^&I!G+GluRm}b`+(T)Zmg+z_02V{M=K*B!ZS5&qvAhs;qv&Q&vn4A+#)=lOf*JH#R4{N<0ZZGEZa&"
    b"t}`6)wE_OS8bm=+pD4(Zpvf&Mt#Rm7g~0n_y?)RpJuX`C-i3kBj<eWNyR`S3aab)&lR-7>J{7Po7yyd#Id3sCu5b6Bh8X6!$=!-&"
    b"Hx^mweB{EkE?AAn(S3@7s6!DEf}hRNuSh99QX%NT0ATxnR)1@mYO14*jTg#HaojgbUHQa5p2w`P(l=^`)xTSh8~dNmL~?sFazCE9"
    b"#YSx?<BBZXKAzvnu^}L#3SgD%&X3jlQR~EIa_I8QNapy>F9r}mrVXat2lf6N2&ZP92aYp@tnvIW>&mpJ1<Gfq?G{C!oQlWJ7Ga{q"
    b"Vl3AVN%ZhObPG&DScvp1FeNB~EOMq0vztl;nW0EYT^<`+7Bxzieb`N*{6d(nq9L~epD=Q^y82Cb0H7hwR>gXJdat96Ub+wFEgP~f"
    b"vB9M_lB5|zOUX)8b>Vm@{n01em#ekbxrOB&U0qxcY8rW>HWgEnI@S=fdLwf}Ryx74G3>;AV4<@{cBNu2*pmb#ut%0r!nQ0N&$!t0"
    b"%fk*AFdz};rYAK0Uh&QXw0awpSuoZa<GQ2JhHNu0Y)?la-AE;L0zP>l&8oz!3=^@Zdt!YEO!1*(Ycib9Ts^{_b<cS4a;`v8p2odB"
    b"Tp0uv(H3!l$QQXwD10-}m;vy27KPI17NcR{=E?LjfGnN=ovM%PcGjeIPOn4v%s31DTCX>r+#9@meKst;m5fjA8)X5H)X9s)Peo)n"
    b"yY1~ld7_`oFBlnCJwyrVt&l4*fmas+azGM9y7~tZ9WiejR~djJiI<0F`C#nI$q<I*dC*f_)S%@ursKoNH`ZS8Tcucu{%-wAx6`|>"
    b";&usm2dagvoi!@T=<*M$ioNxX^qxxjF0h>z2N!*wj!?WId)%poas1=;-fDdQv1rNQ=<dT!@r$5fZ{I^bqPM6KopXfSpG7Sq@=EVK"
    b"hu3ci*k~pycDCS9oxXHLS5aQuO#N|uHH+?LN{FogKdwr*Dn8qWcumt!|8>i>MUqy!D(X|9E6<y3W?>4`LwdK-k?%N~PT~w7D3pff"
    b"iK?~MLloCAHnX9}v;Zt^Y--3zQ%DKT_01dhvygX>eq&TK<6(*<T0q)4fkR7;Ntt!xLG$cC@3mh;k*m-eXV6MM(_<~SL}*|@DX?Oo"
    b"F%y+q-x=1KaiPrcBO-mH4P3#cq4qIL`ufe^+A$1>7f*oXV%j#_PIbqN7-CJa<l!afLR#5L^hg|Ch(a}+LS*l1bkHh~_J0dF)<Y`1"
    b"==CJ`B7nNv>;?yZ;b|22+;5Q-AF%m<5Uc;?+p_$JN>|}$OK?w;^@6c$h>zi-*hCqhuv_+dKs-Bn0ozSW(A=)i7n*`n7*7l*q*yS|"
    b"L+%2qnj+z*!f$0OiAQo-h%W7NITAyW9SrwNpmgqMYq`pEL`OfaWRrYZppJHGeEp)yfmVrc0kPM&Y=`uWrL!{pS<_9YACJ(6@iW1h"
    b";qB}uiPhq|oi~hDm7E(%kEv&9GFht)hqtjS6fkhn40j<+b%3Bo%!ud%7SbR6bAK2W&m#w#jd3IawL}}fRktEGW1R`QjoNdH_$8In"
    b"+9J`-4ZOWwQ}Bk8y{j&o1$r;1rnIo!5g()}b{&W}DYUtB6ojU!qBpuXaal*v#xXcA2pM_8JDVq3xSCG<wivTNcpYoPgIhlRcEl&#"
    b"HaSD<GWAyIJ~!YKU#~!yN~RsaQT#Cl`=%061>W;#-TRIG<?=d76Z}SgQ%oCj3(CpgS?W~%<A$m!amWShq~{pRe7)nsc>cakCzXxJ"
    b"c88FCnyLJymN6nc%f=H_B89+dkPQ)wms8TE*!GAc6A5;A1o)z0y5-GbNw*?1suRNLS~J%Yz4$2E&k6$`jL4hDMcKcB>|lCqPp4gK"
    b"+5&<!&~IQ;Gpz2Zhr;Wo4!QRGUmzn#q?vXoC`IaMhmIX#f}?_Ng2*2G$BwpoYA8_Q4{P`}C}WPY0A=E~sJR+>#q4LK5ORB_F1r}$"
    b"*eAmaGec`k;ju3@570P1fRNl+pUn&Ca03zh$DnP-AR!~%SZLOS3-4ScQE38EwUqP*^maBdhZHbMw|&Gdvck<7ib>>}w0cu>>eu45"
    b"=kwfG@WBHkEymWm`6RsRqbE2nT@NXuOSlD-XG!NDWaz4u!k@G@zUc3=%v(6EuQlpQV*pLfg~x-Z+3{F1U}B^S1xV(*!2rIPZspl="
    b"jNkT%I(%u#_#3vLzrFrxcGMN`=W$yc?TBLjj=yGN{cncM70+mec2yF-S8jL!bybeds;quin={({Wjq=kl!MK2DHNfx+KgB{o1<Pr"
    b"1?*l^njrpaxA3tv(GPUd2!Cr}v<07_>^4=Jwazg-Bb%7YDr0LqX^3XWPHKx{(ikMS^!rjs#@gqP=9?vB$m#O?9BCOgYhbCAEp%pk"
    b"dg8P$;EGqj)I5WmOCLWcvjUl7!XEEZp2<%L_f_pS@u8}Z8)jv$s0V~J_WXKSuvFOT1z|4!{*1Y9B^du?+>Z4oh7mWrw*Y`@*xEXh"
    b"srSze^f{ZQm{zmRu5Y=S5$wfBz?CjMX>d7vV|ah6Q&#)-Hx-10IMRsIN@;anEuU8|gr8;vVx{#a=#=E1Q3S5^;A2+ekh2iz3z%AF"
    b")hBDtLs{IbA~34PznJ~Ov^%Ma#r_B;0HH`1){tO!=(YgS9NngTCyZ52Pu1@%1mQ-6fs1;dlI7r!D}L)QJJk|jaJU&!+`2-H>AI`e"
    b"iMw+%plwYhZ%`;LQ%$~(nn-92tp?ago*hlJKB^mz>GjUX`8}z~0oPbfnnVZx2<!2Guo=hB>0FQ-hYN~o?;f9(LzGzJZLgPC4x4qd"
    b"IS+vUD_4{6;4vmqhTB*VtaTH*;Ir4GS$qSK19K}ru~xWD_v1-e&^TF9hOzZj0hOT#k0UiyF^nI<+&(#8&G{&hfeBi-4$j$2M7W|_"
    b"5c_~#I$4nv7>aq=0{|$FeWW%1d^I_GC9c&>?#!K4TWtl%8jhTABH{G!HddI$l*ETRLR4uG0!1g27%ir@n}(qqv#Jf3!AUi7GdZl>"
    b"$^6g7x^<wD6$QW@K%@*sP->iLMBAIu#g8JcBvq43s<6KPl9`WAmp6P|`ed`qRp1qmUK)60%hZ<eQ=OZ_LvHm(P^b<Crdcdb9nym5"
    b"ZE-%89u^0TiqjgDThv?j^+|&TQ-?;ZU#$D&*Y*_1^&P3$@|t*Zua;_=p-&)-CKsVdXHtm$CP9(*?c1|rb)6zy$6ApPi*<5Vq{{=("
    b"j8Vpb)$>g1oDb_K*2QS#S7Dm6UbB1*pJTxDV71(_#5HBmM(v4H;{5NrUi{OxU?@HP#~WC<!S_HMXKCj@l)t-2H+d_iAN*R=_u>1`"
    b"{E~RyS^~1Z=;Ln0E`*jneqmT*k{bus@)L9{XYOshPMPow_HYU$fHm)Y&h1hyB!2f4+poJUatyLF_ar5}nlRx8fyc4suRJX1L)i}b"
    b"w9RvfcY&gah(GuI*_n4(0KQw32kz}>zO@8HN;Oxz=r~O&0j1s|=zKEpStqV9SGmQs#Uh*cP=E@tKuZ03L~<P*5~0iqP|sR!V5u|z"
    b"Ifk-ZLMkqte-eQqg5XncRBjjp`vUd%_7v^Yh_LWsnE*-``S0B|-sPZF=mV=Q-5E8~<(dYdc+J2pZweP~-`V*B$?YW-%$v8DK#+gq"
    b"scyNE0XZQw<<=1qIx`<!O^nuk;^XT+mY!$?Dh-{(;(=Nnq2{v=kgFzz6*{@h+ueN?F^JeGh%%8n4sHIFgAQjR4eMkR4w$>Cz&rUD"
    b"K?b$<i>{iS8VQl3j=weNBgXz-XMrYRPi=Ddk^}=>m|cGXc3+**iX-i6VmY&31?|X-b({{Ej63Z$ISx(3{l0L(=WD<Mn~+#;;P!8A"
    b">cjd5W>6}+>o9JscH2oNuS$fO7tE#QX!hr%c4FFJPlKJhRi&F8Cv&o_)Doa=bVAwgC^nucn(TRB^1gVX{!9zo2mW^6=kImgY}^%H"
    b"`p{$}_q6`(ITcWQYF~Z|=O}1eft}#;m7+^EryS`xDa8rs^K4m7K-^7GqPqynqDmkKJZgcg0pN)J1?z9*LE1&1u%Y8<ky_y57(_<-"
    b"ohZ})xB14K;h{~eFPhHAt{B=r7z21!j$Zwo+h13R=nQp#dJYdePdNT6;qYLV_1Zk`16k+UEvS-piCRhCtUAR=KCp0^^5WLCWsQiQ"
    b"gJP7<lQ89;vEv#_n+%t8dd<WCeuo%z>;;#W;^_nj4A~VkM+42<b`D+FAviTcO2SpLiroqhl1E-^*7LXu=AE`lv4WK)$|%JCS$D(M"
    b"01gx^1t&PvwtJ%>zh)RS*=A$csaQaVvV!wk5&x7oyB#fIXB{h{Uc3RM;<%qj70+yvmAs=O#(9+wR55N&uYI<YxHq3p&ZT|9H|7(_"
    b"dX)C)g5eaaITr;3BS37%F5Dq{9IEjX4!{)@YlN1XSYK++IiD!na%{2;8kM0!W<4erH`8i}eN=PEGi7wKY8rgT4f-;`Vyuw1noCq?"
    b"^@||^Ot>-TtM`7r!eFbo0rzn~C0?&%)ZghA*u~jtATfCWvt8MHP3J?a+$*k$dGB+3nf`4YmEZkD4IJ<v{YYd!wod2-nO$tB4l(CR"
    b"1fE-j6Qzd4*CTEILK&uCt8Kayey>G=goE$_7pm<)^YHQ6H{4lRId1u@{l?A;F)U~}|CkSTl(V~j1+=WTpV`u<FMJO>3so{>M+tWE"
    b"BXwcR7mXgaej&`G5|qXxZ(ya-x9~gPh1V3`-XgHvwGz*!TE}*UKN85Q%sA#|Ql^HPCy$bYZ}NEF&P{LqU=A!f7o2;HL%i91@09T-"
    b"L6oL~7qt|IbnBQQky@GCO>?&`eIw!HESuxPmk-s!V2~qXveT~E+*!j!T1&rap>KkbyLqplxRx&|BIO4=>rH_`KNkoV)Z!U+oT}N%"
    b"5-_^C6FyJ&RzuSQ)*u-NWKU4wjZo(B1Z`BKpiFyXO(3_OuZ+q(Fl2ZfluB}J-e89Iu~iXx`$4RZ$;1ro@xNAGK?f#Hq!SCM{(zVn"
    b"5-CJ39)&0SAxx~xtA|M#`r`TnGizbH#r0*^P~Jdc6sn9lmU5&!?<aW&;<+q}uCQhn(^lCE3)N9O2+U@|`>d?^+w{_jH`l$rH7QQ~"
    b"8GHJej<`}8>`5{P5Z6whEx0EUa5zgA0iMfZq#|-;A2HuA$1tT$W+jNntekioTn0jXu;G+Uf6bm4CHOtaDOA<ORO*7_$?eD#3W22m"
    b">_~bZbp((P4c^{Sm@zcCmhUV_&XuMsDVX_W7!u9z#td2>Q(*<2zWx$WM6>qex0nx4I?h#KTphj2u20xa)Jt{oS>zZFM0v#f$wMoJ"
    b"1xc5qPWD7{Ve?ZTqQ!Z&dFZa%4X6?0WS?;M{-#zx+5DQ@i#~ivx_8wsOx7i_@N(XXt4DPDy*Ra)_BUx_Y+s)(H7$`!7v4wEaP{n5"
    b"f-o)D`yey92;CUQVgk!<!m{RJ??x;b>lxpCROOaPdc(5G)#F304LzfuLAno?R(wSs0^k3#qQNhxvrc;74xrj6QmM3m2K&pcFH1|L"
    b"B96R$wuP*shxq(_hDt_YRV=48izhEl2bZ_5Un+$LzuG9ho}oksQXKNOEECOZsQ!%A^kaVRT6L_xi`onFm?sEDl!4zoJ0N3}%&^`A"
    b"5`L#zo;>@_H6?TlPsaIl0e%QgL0$;AD1}^`L@fh+`zH=ir~@8(c4x(FYd6OWupg#4a2c*%Mx0=?Dr;7GAq}$)?nERvp}-ju6KiK;"
    b"%(le~NP6Nxqapuhd<&+DLVEj{KI3zajf=R;^8gm{M}b5-Z-7ZEU(@<=aWwR_TL2%JfooXuE7_lw{l=echnxn4z&7PNxS1ful$MGw"
    b"CTP<uORCmGRy{c%A7T$GZWEQ!=Lq`$arceQ-Gx`KocsMc&1Bf*G^VReLCuaov59%P!q57A?cqQF;Q4OIfbdHDp&uR!Z5!Pu{Y?xF"
    b"L_qxVR3g69x-BU@a}KsJM@n@wmsIUf&DU{(afidB=4UdjePJM{w7_C@k6`u2qb$Y`p*4{L#SOHD-Q%q>qw6XDd<uV0Q3!nsuatR|"
    b"F(^Fd0vaI46(VDJJJO$99oz?J$eoTiqe6){94W(sEZzfJhC8p|mK+Tsg)gs={B7?u-{Ck<g#tD9N1js*#oI@g;(Wx9A~L1@%M=dq"
    b"8u8%7^GufEZ-$^F)oaFk`{aRNa!0)0iyu4A`WtF~tYSoS-PTRcI2b2jvG}N<Fpt-Wh8GQ&z-S`|altk3pnP&^m+2D?`aK!Wo&c!>"
    b"7h>G^ui}ep(<m#JNNaYTRiQ%D&A_L?>(RnyI_6Y4!?~x$=dYD5Wzun73n{TgazgPlu4`X$$s+(a&lN?_U+bDwR+5zIfN1YhrhX5h"
    b"EhXWGrZD0){T<8QoP4hzl609F$PSiwT{gunbxNomtL@78s>y{+w^$ADi12VSYba#Y2S8cf&@N$5f*$Q2@8UBFpP*vBIbz#fv}}(N"
    b"*}V4J{X-TAdUI%fiTrH*s#if$KnMv#FWzTerv<9wOPQvvM1FkKh@nl{8*!Fdxn7adEV7RJ`Ojx|-dUmEF>=L}92nvie4SnAqRU{4"
    b"M@{jy)2hbhTJa<$jWp>sp3u$a3-`jfFJj7up{O03%H+I9Rndaa&q?4sH5@#ge3XMcs|PL^s1Pg~)_2gnPt2M0?Bln#<4ywIrc0{1"
    b"eQ>9LpHXk~l(AI{2}l%K9RcT(!!y=Edib_!fl<GDXTLyQKf5Q5!%SEOxq>bY`w)1NY@78*8!Lz0MlMEA`-$Jo*>fhcN<(zIPjKN8"
    b"zWrpNl@h&pXG__}A`H4>^H}!!LF;ofoQMPMFKwMQz5}fpOpnHex|uVHO`%c8Es?zFTS6mokO(QL<w4%U7i{SrlP~jL&@ZHz{{no$"
    b"X>xw<E7Jz79pQvOrj;DXHw=1Mqc9Y4O8}`aKE+uXmpUfpb|sIE+7x8{2iTx93z$K^{z3B}<b9;e=u~+5S6qS#vA3eKt)>VfdDWyC"
    b"dO^hGbdP_n=*{zKSo-jpLQRg(y=_AN>QV4f#eyD((yB)G-ZY6&Ik4MB5eTfFwmhQQFZ+`n7ubJ9mIz&T=Lsb2+Z3(@Tu*55gn{5~"
    b"$QQwc0Ju{D(fm=75W9Y@{=->4tSpXF@(ph$;l5MTXH!b`3`;kY%zhuL#X*litDoM^5CgE+R_?Ezy1nWHE8(^j|LLz{BAM>x)UoO^"
    b"rZy~8&8+pfqaNK36J2KWL&dEOHBa@V!`N4WJv(r{o^Fv&KjvO8K=j%^D>Y~V9{aCwLZBe7X0^m?`9#r&Py)2vzWxLrnC5)(CUBGE"
    b"wiMvnL1d5;x60~3rObkuj-VlmfTq-Pz8-P`@3|+Mp)Gop@;=6gCZDS=C|A{?oS5~47Zb7I3}Nu;?LWvRCuKUbp4LqcQx8(rFJk4S"
    b"Jncy?aCC$T`@kecv1}Z8>TfUda@W~;s!|s!E_hae|BWS>B;*tqS4JD7{DEx2`^-;byUdG$eIAZr<v2A^<l;MDigW2>1(5^%4<S(F"
    b"<89nIe0+@5R)=Dd5Xl5~wR=5I(`(oBD7KlADG5t_mvEg>qg%=L(chS8+B5u`eXoU=As989Xc)X6D0bfAxJ^!&Y>uj0nSAR1&iN5K"
    b"Gn#jSN-0RTNQ$I+jueUD{zJYFmg}I~XTD|1yR_oDwqq29ab_{;ORVbkhRxQxmT&unci8H%@`nl#lododYp@@!a}f=N3nfO+#*2Ze"
    b"1^D}VrO$&aC8N2p=6M!yrBr2>M^QngZ7@)mYD||co%mg3O_`yV;~@I!G{DbPQcQW+WJv8g3Z51rS<oaFYmf*%VQlx(QQ;FlyLesc"
    b">;Hg2Hc(K6zq#CgSJ5N&5!{xD4x~D*s6HkUNp9;1Fj-}6pbos0W=S{bDHpMWp&ZLesI1us+ogDpo_Vd#!v0Z`0O)S525>oNHxi+r"
    b"rchiHZ0fNZU~SzmO~*+A5dTF4MPJyr9;IaDrekfFtn@34Sj(locSZX@#_Zw1Mn(J=n(4@YS|WKJ%5}q=(wz#MRTG0?F^n%+aS^k&"
    b"o~o;t&JYT8D&o22bkH_`Oss1MD(k1mKd4R_;g1m;I5(~LefBkI#ajd)OcqF8Wj`ceMF~qEA%<H;F=p1=*gef%Bv7d4F-9pjl|jq@"
    b"Le}7YUu~#S$F`zJT>-+_WA0)5=?=8pK)SnPpZhsF;FOTlh8WSxLN-ol2^s2r`@d00fR_jFf(s7tR}bA&n){Q@*2n&CIt+t@HyyVD"
    b"#sPVni)8QEOm?K^)oF{cCZ+0)V~po_FIOIi2?rwpcU?}E_ZQI39~3wi$81569D^*-vVj^r1_1p$ZYHh5&OU6i)r|WtA5>?tU4jAS"
    b"JBAqo?&1bJTskx(3r>grR_g<!tX>b%=2ZbZ&>!Ql!Lxl&6pSh1+m~grK`xY9#NYoS{W3(s|3K)_m{^Bcph3~tEkw4dn+-?qK6i+!"
    b"Nk2kjwBh3q2pDc5cxjOSPSP(AqI+b@ORGzld`zjpC=`Kr5G*!R=soc6xKd|H!le_VPOsn-aea<9YqTUJ2*uFfsNYC%AkwUb%@==t"
    b"aJd(?;kRb%H>LtsK?We5F%#(ViF&>1iu$m2Dt9c~WO>e1Y{pt3;iwmdg@`9MMrkGoz7++b@fT{Ro>T`?s@bZ3q6=TAw4mJo>9806"
    b"KdVG(ok|Fgi*{kaG*vz9*9b5409t1to*rq0Ar$t{5<q{sj_=1~dytP;%Py!UtGu#sU>_bjL#m~=IfQSoOU@m7xJJ3VLJ5X{BeEtY"
    b"spA&^F48)t9A$~onW`HFS6%%KUNk$BdFvM5Xjh6fK^N3kPl8Ky(w7|dO$rzNx)A37{srgZT$`p|c6LIh=8VwmG@KF6e>S0+i1Pak"
    b";`Y@Q9=2JEVZrZ-X)adw;tL!ya1dX@OloUlp9mEtY(3CZAK%9mv~rJrQE6nEhk#C})ZT*YU|pRt4`-`o{2V!`?=jNJ5ZsyKs!_f8"
    b"m1vA`B&N@W6>WKUFU_3rciC%=Ln)Qh_{$(4CZ<{88Pd&Ia@q^Tb1U;Q6y@*+yiyUF{r;$P^9LP>8S`nuvosN~gf2hPAGHO8s`V;A"
    b"$4kW-GB<@T@c#k;<fBsvKDS@oPFM`SEJPv?8oLCgV&A)CFh6b@V>QfT@ax?k%XPnM@$Y9xp!j<BT*%(QMKOL}H!ZLqJsi{t{F-Vi"
    b"7CYK%bBbHL{N(rJPowQnnyNGbGH)4@9(*E}$`sW+A&4iF@jjg0sT_vU*6HdXpvH8CAU;T$n?VL@Y1kHowP$4iLteC37WcVWN$$r0"
    b"C%~8>Q`HIYiSRq*DWWMatHFffYeKrGnCw6-sU*=V5=~v`Xo{o(Si>`R>a%iqa!AV^G1@M#8`JTJa?)i&(RyL3jsc49mB5h^n26b6"
    b"LhUjo0d!Qu1ukuTpUtmC?>o25(681<JF4xEq$T)USXw}Qs`z7Nq_Cd5sTm3&-OUg*pM`K<8%WMyUb!7_*7}v&X_0;HTN`h+sas(Y"
    b"C(Q3`;B`tlRf)bhf6AWg)ZgMzALMtX-iAW1M`HM{3OT`6R>yw~|KC@(rPZPXO>PmZCzB1COKwX>-FD)qWa5hvO=pmB0w_QE5;4X)"
    b"i4oi{n<Iv|nj68p%$>XYa9Idmz$0QKYM4<JIVmYfZH&Aen)_Xjk+PwC=J8O=*j_Kn$jytwV@10Z#+_KcFg65DItx_Et+dbOzj$!q"
    b"Vk9bAR-EKS4A~rIVf;W0YeJeg7PN%gQY<zSwyzpM&evQ1#(qSy?Ok}SR7*)PMThW{j|I%VZ&gqp1CmiBqD~KjDsW~cTnw;qmuXR)"
    b"b6M@cuS;dodS=v&R!$)>l)|yN9dW2e0u7a>Sq3Cjyie`eN7AfLI;)P5FwMc21t)&3lPnYK%*7mN4yf+KgWkE;y#otIk-NjLMn__f"
    b"5?4#2&WmuK8-{j>0R~ppq?&2O4!>b_NB@i(4l8)bqCkEX{}O@)Do#h-S{iqJ0i50V6vg%dXu&6By{%F+Q?z!wn?5>utpB2s<*T0-"
    b"OEAKOQTze+Qw>z)^|`c|auRDBL52Gm*a`+jO7Tl0bk_Hl@@9b{Dec80whBsE%D<13kN_bXcXJ{>6>YBWRGXoZu+-~fJ7c>Z4I{G4"
    b"7DYUyBK&)TOJRa#DcBI}Yc2LE-Se+0wSnrhM@K<UgTP5Zo31pwUd=|w#Nl}DNJXg)bm2$OW|VmDV;}*zf!KO+Vp2BXC}J*pdtj$e"
    b"TbysKizp4@k27P?yOsMmnIl|!3V<<#F?vsWPAa`rCc|UrIS2<`meZI-tT>)%id1^ud_XZ>wi7YUu8ynvD{#K?7MC>7xo8Zo;<Vy&"
    b"Tm6C*FBhB)&cg5PFd~;dnW0I$^w3cK{uyK=<`*Hf_!SwPK(oVo!;u-VnX4Y~PowicqMA4F_MEEi9^iG#K5<7akr8%vj4zYh1+W4G"
    b"W3-9n{QAX+;62j2Mc}s#RB|GJ>i@`{NZ5WP7&4I-d$HYXz2D>@6!M>7`vRM7o?mCHDotj1ywTJMJb2`;2*TVHaY8?mTDFOA$(OrS"
    b"7|=A=fa1y+p1t8SXjabwbCyRRS$9%o@z&0siO5;dd{lLv&LN#mIeu~}&X=hSi47C$%))WX!^}o-#)7Eeyi}}&Mh$m~YEBfd(WcVU"
    b"9Nx!)=Ifn$XRtM%+rdkmSXk(rGqo`h1%Z)JHR~}Gq;u=wn5Aw2xu*Bm#23mDKKtz2e;&M-oz!c>F^(7ch){m@WKKu}XaYYrxwR&S"
    b"C>nI(A2!Bj!9|xd*#~_tf6j$MJw@Fg$}pVc7;q&dg(Yt?nV|p<P0w!Vc=qDEw7_wI!(WFj)WW0T@8Zo38A(@;#keVS%Q3t6s@2tE"
    b"Pb|>DwSBl#E7&<>((QBrN=R)o(sAjM8^}JDx0dU|3N9<T^71{HHx+dFa^Lhu18yy?9bU71P(ydQFNTCy)D5(=VN_tlNAINdO6BDi"
    b"9M<%rZN@CRC6G1(<G+@>nD@37(qUk6IQ?qV2WhHBjg&NR*HNeb{lt#|9?z1KkKTt@M9cD3kxEyY@m50^*yFmpK-_7Y4>W4<`z0HD"
    b"CrTk~WK`&5%?!qfRz<l`jo(_{#V>~TrP`n|f>joDj;?U>cY%7_pB$QAL7Uo?_(~Z4$I2kMI~z23LbX}>8ZnwNC}x8F@hxLHpwq<&"
    b"m`j)I()6;CztjysG7C>TnbyuL_t{y&D^7^w{lkSA#y+aq*2+E3Gap=@w8QIC+vp*MX!`^y1G~|~l>B&9%hOo)oqTPKodnjL5*>(N"
    b"!@K}OE5#C6S{Ba@uiK&!1H9O;&!9ZTTiVERs@eV|HlgP4fd5uwp~-g5VtNpIS9>?8YBW)h8g(hROCFWRu13ELZJZbE@5WGXSrrW="
    b"uQs!_I3d-nadHi#D5x&647@hS17sUpkcS`9$_ZqY80gZ=9?vkR58EVXq5fZc^IvEZn~qhe;r}iH2M%jE%L~eDG&C5OYMZhzjncXS"
    b"k8q{+vatEZW#lu5Xyf0MgM`{Sig^^`T8vDH@kGE)$yJ~53&lg7-0;*ITky3qUGt-j`-DWC%r1Ks1xd^e32}z_2ywkMQf&xinnvf<"
    b"-|y5v-P=`|rwBuy?iK+&tUUJZu7g0T0T|iNj=19hB&MeUP(w<ZM&eAc&KF(6CT$y!?ljZQS=rPOXYsZ&hs6DQGi*b7DIp3><u2yt"
    b"No5AUmpU>e{N$kC7Y;yZw|x29yW6O}pUQdNt<aCLYxi(HoZAG~y(S!DsOaqvVqlwR-?aR%<4N)XlMSgE&ky-S`!Q_qu9B4_&XTTS"
    b"sgN~6BiHUmwrjpI!~MhDrUK8)Kjm_aQ`SG}5uFE1xhferJj<Ex0v_YzMqn@wS5CB#8Ojz+gGi@2JFQ66&kayOVL4&2dFMl6NTS50"
    b"*~@v==pRRiG&K<Q8Lw(q<|-3?SWBJF59ALXYa-QV=F>oY8K761Nl^@XYmmXZxL4p+Id~;aR`^J>%jYW?shXjtJwg-3o2=sk)*+N("
    b"wtBgfO};k?X3^Yb%Rwkw<ejH6L~v22@9X3Q)Z@~&n&19nlB0~(9C+1yO**`gCy+g_nb+q|6^vp=nN!IwrGNesaIg*hEIfUw4W4z@"
    b"n_3CDJ@s6wMXgoYgGR>^ye3ED41cK`ySJx}LFkYf{88ecQcpeW1+NOB*j1P>p)8--n|niI{;p;JOPywyJ79OZf79TQ)z&56oUjQT"
    b"Y|b%wZx{I7JEMfD*v1OCJK7&ZtoS)rfVF^@c>QRX+r7ZQv8rCw5^egY&nz-(F!m1)fSlNF)s|Fhi=9qNcv{AozN1!sZ0}FX&d0(y"
    b"Sdrg|6sOOB6kJPe1NgDXwSr|b2luG)%ldFs&MY2&{xl0|D3r1_49JEzTf~H8{nUQ2j(G(dR+nXOk(wdC13ZHSg5zfV;V9L^m{8Kh"
    b"wM{e%^!uE(M(+aydvLegjqxc*s8Yg~cBB{ttYJ5P75KtsR0F}hKqVV7uJSi?6{Y&>2sZA$c-%l^o<4~g)Gs@IVx9siuQDZua)ovo"
    b"^oPG}5}P{}v~+ae8z+90iMs2EJh2l_4(Q*)6|=p_rSrIQtZTCt?DtAMV&U&($9EOWgvL#(b!pVf!BLk$c*h$As|3|EIOA8EalZt{"
    b"0U;uUXv!SVFgz*ai&?sNmh#lJ{tLM5zK$ZbNJb3FhNLZAOXeXE)T`>Px3lf=A4yeCI&OQJ|Mi^500a?O#%7%WpjkH(3ULz=N0@na"
    b"n!CI#=PODfpS(E~HNLyK2dH`PKamLrZu~|Q{RTqY=b2{K{KcGZ{^7_F*q@Vml6<i+JV`KimX0x(r|;lQMNu$P5MPAN`SDh%NjJwU"
    b"%09h<nj)rl(r;9d+89{7=^P=V6i)Bl;Jq1Ti4_CHgr`8^dR#cOO(J<SB{&w<KDN?kBZpj8gY1XG+t#ToB8pH^3&d;&@RD_GK8Y;m"
    b"Ti7>X%sWH!jPLku%&q8291y~9U)uBL4n2K&RFh<zyjM0j@?05s??b7ZRpJ}RRyAFcb(lNB#Xdc^EI+$eym%c<^}fuA{x3((Y>{0)"
    b"BG=JdOBRyYvYSpGwf>b5V}As6q#amvM7zy@;EJaVV5<F3n&FM(>RDvW?5*Rdo-j?X4sx)_TX0MYapuM(N3u5WA3<WRj~UTnezkRh"
    b"tTFy(C&?m&k%ogES9aRQq?}sa^o+6Cck9IM{V#2b6^8qlj-$2&C;&;cZ0vnyv>y_bLD`xnw8A^QVfz_jDU01la})Wy3P%MlTqafA"
    b"?L^jmjy7`v(9@DK1}$C>R>Yo(HSiGE-P|K+TlFfjxjq)!h%9{*&l3&vkRGzokPb2?&?G;uC)l~fLBK-e>AY~kVwU*7^p3PyLXRe;"
    b"<n1t#(S(SS?6{?au?{EE2jlzw(008g3zvEg;D`v~iV9zqr6CfBXfzI)|DwghyrMrNyhI{UyYr2s?B^H2MC_9j3ln$Y);Y4;JNCKv"
    b"V7C%KMAMO~*KEu&ztQW1DOeR}i;G6uRaWZLyb_->F=Q}jJEr`a;t}es#m62D2=~E*uXeY>2<M{U&MkUF0J#GV*ZS|tRsNuB-Q0bI"
    b"PSsl9o>=nq2mBn|Ua?i?wI8bzPP&+LsdL4*$^hQ!)!q9b*B_AqZdlV2+4{@e@{4K!K`Fh|`k3e*a<wwuNjOf3Ch*+(%FvgWEW|*Z"
    b"*tAf`-9_XnlfrQ**EPLJ)Qf}2dr8Z7_z7h*74T~i{vIN?Agg`MOYyjI={x?UKX=R~x5h(lt{a~SXNOYWeR&h&X4jtS7ONn;ts!9*"
    b"E|?MsQP(Umn~-Pb11?k&Ya-(Z_T(j3a)f`OflgT5k1q3mhX}p?(L!QAsvlbUjsj;Y?NHyXUwNP5^~<KCJA37OPvM)41to-?)};9&"
    b";3Si(fIB*9UDCe1uyd?3M7pe|c9#XqN<V!f{OkIBB$Wy>KT-6LnBrG|>#A!-mZ44%<H9@#&zL)K_BSZMD&P)Viwc<2a1rv<FfHjV"
    b"8`KL7&T3%N>?pZS&*E@yi4K(poXhm**3P|L_O<m>xZf=iwkL1DjPS`#;XNu{nMOTa2$N(;C5WMM7OaK`wMTf@M)x0YUP0qVc`vE!"
    b"FMCE{)V?W}?tBv<N-jSnI3Y>x+2j^M6rjGN#)yG=p-^mtRL$Iqw=$9U7Gl%~I_vcnsf!Ee=#OEjX~efBhuxOE-b>#Icq7`bQv)&#"
    b"WmN!<EX}jyb$UM)R8ua!E_X_3p~JH1aGzk!%OcNWtLp^4X@jfD`ry5`*enxaflxrwxOH=Qhh``5s#JEF#nf%qu~p+EriMM}v-lnd"
    b"iDold<;9*4^w4k>ggp7}+MiebQ8LTcCjWOC%6PO~8opr=>V8Wq)2GiqUzxvU9MVrG5|znEPO#fL<9Gp=w~=ucXRG%$X3<X)fuq*x"
    b"lAU2r=ib1kanUNJytO;WcCtbt{*`s|V~l+sLernUYBHXeD&2LZAP8Oul8j&=4G6|+_?`I&*13fgY=kW6W?ghYZ30d^4V2>$gv1#x"
    b"k+qO>`kN2X`*-WEs0)5#DSazjB(>u-KBS>*Dm4C~<uVE-i)v&jBEY0+CgdRDDHPOi)u#lB*YSPKz~2Zzf4wF6j=ilc?aVW-sEMnI"
    b"Wvr(FZ6Mzt{McB1uxOK?$RV+H&TjG4iQvQ?O*my#8cJzem=a#8YXMgpf_wP_kr?8;v;WXCriyjlI4D`YF>#3%a3O9tC(DIdDuiFL"
    b"UY*a&1@|4{y7)!GI849B$NKs%g;L19_UJyJ!^z!zjO%jEOb9udG0b1)iF2rE%#NHIS{+O`UY`C}?$w1XKg%?g`bw-9Yifwq$SGu7"
    b"ZS&a#g6(&Q03php?&8Qr!$^~pmI&OoHw}>6gJdSkuwCuFtX!soIzJJ=+$eYs{=RNU#LM3HSJd+oV%eI2tdHkZq=&2JI4OT6K3il5"
    b"PR>f=0(ZBABTv$Gp?`j@{cOBhkf-_hdHs?@{l`D8g!*p%DzLFO^|%9^!lwanqWFoq*UbIa4dO6RD_dQ~2#(vgX2^1=JUXgla&lLw"
    b"GE<w#H19A!G@QuXbZEnOG3=uiOWTcyhhRT;QH@oj>kdfpB{x8RX>a@eY$lQ0U-ImE@zYnTkNXv&-M3EbW!%B^$e5G;k*b5%?Fvg|"
    b"pk@r!pB<@u2Iv53tsRQww(ATH!mjWmu*apIPY@|2asCK76o+Y^pw499eVWL?j@=Lr*Iakw8E)`aFvQe!^N<OhM;r0D)saO8vX^@L"
    b"L*GeG&^HhjPK(Q<`W?d`E-yDRWKPH3P#sguwd6iS?jD+EsxCJHr?K`55>xokL{s_Km0_A`(0OM*^x{`J20~C>B+VO;5Re66C{_V^"
    b"^>N*&?LWw(h2ieYnYdmM61J`dadDkBIzuZkvw|(Sl&PJk)Shm`cTz-UM!bu4!EzkOh_P1o-k8X9)$ia>1I>9>6PgcS-9AY<&fb)8"
    b"@KP(>x4JNaZ{f-v;yp6+8+ssVl|C$|_DB<K4D!1tbW*EJ!r&5afE}~o5?`@#w{TdlmbQbpEfrK0ItC1{5c{#LN4?P>C!h9%>{iC&"
    b"YQ@oWYKX1EWy>WN49<3(TP}`CIQ_|**^f|+;Cf&|o5D9Rlxdqn>a=a6I*8b&<>oVkun)kKQ?>{EMt-)XQ6LvXj2FeVUE$KUdWJ`}"
    b"oDboIJae`ecKYUYEpj6-cTNlgS-WRAF?H=YQRj`_a!6WzZshWJ-8*@pmgkXOP)&;ZKk?C+a>UmA%z32}7U38b^DQD>79uJmJ;%eP"
    b"i$)-3zL;NbN~S>=P$h5-3_Mkn+DNuGMZ`|ojGF_3XZwa~Zrz(ZkDmyt>oRbMnfOCnbjd-lc<XCn?R}Y*2J1x##&~%_!Ducg!3Io("
    b"h(=w5w3HFY+d>kHD3Bf~NH|62Bq1>5R8tkV^{7k%dc_W6$@{Y3IuAeVU}ulyydio=U@njw%kq~!cG?W>J7AydR2VTpA$MlXg;f5+"
    b"mCez@9KagL($JJVoqkUem-(z0<@0#3&<i#tDnES?o8Jo3sD~a2QdEVlH7;=5nHt8@U*)HaA65j8pC4Q1i99cpXLqR*5pv`%<*}Yy"
    b">!}}3Pv7D%m<4pM?@~!I^-r?pRcu!$;B{0sHE5LhSnMsjh#_t^U|rz-a}4Y&%1Iuj*ID_WyAYjI7q!A}dPkiLkgu#vj;~j$KUn}t"
    b"00Rtg7P#1(avrchV6@Uu=}UYZT1+khK58~TM>XMjF#X>6v2uYhj<03j0CP~))3(<K*+d@o0L+uy!C+9&^2BJ-36^}ChAlf~HX%WF"
    b"Dzur+dNaoz`?S7lU((JGxL1JPUF-0eDX<1BVZWfZ51WmV%GKUQY(Nm|d2Mm2kN{ZFAt}e?RC?)|DPbjFW1_VFFjyk&g0*49WR(|C"
    b"0@ITPVdjFPVBst9s>P!RELulaPbRPG%WLX0Y}$vz^E#ngzJ^MX=K;*1J7$dN=`6(?`|jWKKXQ<LMUs1wQc3!giw7`BUfTz0aoc}K"
    b"Sp^NZDYrzu>}=}a;MLE=_Wnc#)51JH?}j>owdSfC?eUIK56vtj93OIpK-Xa&7ReF<TA9A>gcfy?+TZzCT?l<Zh7!^t!Go-~`ZJtt"
    b"bGH{zvD-!W)C(-4lgE4~46V-POxVcS&XfJHWTO*>e1et<4Sbhgns+}%C$oD~2XOGe8hI%@rn!o-_A|?n{qAk=hSh8e@l|zBtne+q"
    b"Mq284-ef2|>xCkAI%aBmmy)Bgh(S(iGlLf>SH;7noA2M~GZM6w5CyN5iQzweRvBzLqGPcUvJY8<7!nckLTo-gV5e5QDgC#ft~4ze"
    b"BvSyrQdTw*y7<adb@ZNwO*(A=kb$F~c=<_FbN)VZ?yHY{;GTQ-hQpK4dWMCFkaJ-jr(gc%3r=h~;<*nr_^F_#iwToI?m3FE(;ibs"
    b"L9Fht_v+Z4f5WS6@woz7fpxi582MXkZ~W%u1Fg_`=6-IH`2KFox9oeTpr*GCUnHf@+C`hNRP9`wr`F430o+2Y*LUQ@H@fW(J$%UP"
    b"&u$@&a!B>k!IW``VE9)oqkr&#<yrc(!CaXRo_Vweb?DWWErJX?-m-KA(_OsuTFklu3N*IzsX|Rasi1l{JiD*Wq6_Nq#HcUQyP?~t"
    b"K**x0jl3p58M~ZPZ*v>do5daM6NDY)DaOA}V<A$<-%*Web<b1uhvgapwh@sCAjhZ&H#lfY$2uoNSszX>&c&B>0_Ri$+oV?ALt^2r"
    b"Xyu`F-n4*omgK#6ok2K79pifssJ^R(4wO1-$m|=;vMKy19eT0biz>$iIR+(MXBO5udZ#rdYOkMUcVFsFy)W}%qlloPpAwkd(kOq~"
    b"Mswu$^M452u=RYvIv|5*%p770Z8Y{GN|}}9?@=>&59T9{wVlqc-BhVwtm|yR!43Z5f3~D76Wk*#aILnH8@5!r*Oj8ufqy$DtvW?U"
    b"VR{60-}Md$5Cx0edFH}w?(;e**Q?w~g_GiKFPjI(2@~D(c!s>xr#?Pemh~8kuXxRS$$e-NYQ$TOXs?L3{cY;b0O}XAYgl7Q?=1lm"
    b"O|l>Zd4aT)s^fRiR(Pz`RE!cnxd6BZxVG9c$WF1@Hv&UwQFMb}s!6mcdaJ=x-PcrKq5>EKj#<}VGejKgKYm_)^=r7s5$?4KO}`A2"
    b"HOV)+08<l&*U>qzBCI$-kMI8e1)wD3%}#YG-gF|dw68!`9q(TEMSsx7GY$ueimSq>PtJ##9D2NB3_z7c)`9^j7l<QO_@$OO3*QNr"
    b"oX=3j6?!ub7wfH=#@=&x_N2k(bLKW@+1Rt|-G}1~B0{K7Mno2KjM)6Q7Hg*~H%CqFc8`RWVT#7OS?BI1vd*7qRx@%DM@<X+0?%-<"
    b"{tSaBay~N=+Wy1WY>{okNakGkQquvFc=X%@m(A{K@_ZRXOL=X^Fd@e%UB%7j#CtZiqkjldqwFGpE?fTv)YdJ)V#>MxvlAe<?x8h$"
    b"n|8L63B}#nE0LxF0*1OiT#y!tFsj@X9fj&B<5B?PZ?hm3=s80Yl3!afIs(C19Z&Vxw@Y=oJv(@z;w+}_QqbI>VT=j46r%3RF6!;q"
    b"^HhWRxEav}Hl7_o8oj~U(_J#(*>J^C9Po38G-V!#)A!QymU0jC0YKtP7$6#gKd!GcsF;DtX7*q3Q&cc=z0QJy*{Zl}m5DCqEp<mo"
    b"e8ImUkOsTBbC#J&`C6zygav#aEBN7kd*NwmNcbjVqoeDS0O+kV@GY-_Gwo-eS|5~7=3|Bh64^&$XdV`mPedW){ET=6-&y{-$G5_7"
    b"5jyIk+e6dHgU$jL^yqY`&^0li`Z@b?Uz=S&K^({<Z)~t&eP)apL{Y|GkId)bXA|YVRcGor4bW;ws8Fqb$}yi$(}Cjcy?=xjj1{^z"
    b"mvLdxrgv3BVs^=RFZrI6+>Sh>=F@aSe*EPpfhHDq!)KfUeklJX^ufq!M5ksnu1J<>Yx(!g7c`>-N4Io(0vIwRCUXXE1iS7%ii`~r"
    b"Aq;;M<CQ?FlEHd(>UK%+MSxu!Zd8%`?db`KRtq9FNTGCj#70@Q2yV}Hiq9&o7tg-oK>ZTp$u>Y;poXJ$9y7Pm{)iAqasub%03K#|"
    b"Yhk7Lwg0>X<EY=Th1TnAbLh;T<!shycHe<^O=uC0f%WluX}ibwH_}ypLuj(^O%9G2@iWs0g6?|t@)i6i1B$7l1kUz&2fOQK$twM7"
    b"IGV1pq$Z*-R(}K+=PN~bdg#j04}KTh2@xuEBK|KYx4>?zI@54?K6a}NpZT+;Cl-ahOb8ACC0tCm{e+zkiTqtrEI8Z?PtBW3#mCco"
    b"tnFUjBf*A>#-OM6`S!e=m?L!gNDxY?igBl|i&1xGP8D5689M9HuEA?bRLa4+KF4tR_r66dWspdFc@~A_7UrRcst%L1M_v>04NSf^"
    b"`AzXk5W8KU2rOAh>vd$(u+cCB14yS<ZtT+<j4MzuXw?Uij=T|-q9ZE!qDjR!+&~e)BlkM1Bcjy{oUkQx4s_9HBE>sYKBf(|<hWl$"
    b"q4wE3n2x3rXMeYe!;dF1a@2MBx##&eQ~vy!4$eMh1o0&5_eK#xGQzHMc}ZHdnq9?J{*-=DFNu6(CBOkZS<zoAA79nB8pd!3Uc352"
    b"lRMJ8XzNwjP`@S9^=~QlED|2)nwJ{In2<bNyntH_HZan!*h_HND|pV%O1N3AwQ9;>3OG(`5l={zaf1jJqV=CXkPGgY%DdnMN{A)X"
    b"G4uVwAkkgyjf=Cwz^8zqCUUI5Qk+qoHqGlxCnGdUsnSgAc!pRjEg@r^JX+LIuxVyt`Zz%SmP0H?{%LsTd8%*N&BjpOVAg1iJ^m&b"
    b"@@I$()<5w3h15LZ2zz0Ry<^(Q)f5+>Hc-4qOj=fLds@&HeZ#A;Scwxt@IpN)=4xkN(fGpN#Or)@tDj5gdJH$_ShX`Bzy%0tQvXX_"
    b"PC5b6dIk-cC3(l8Un}8>%%;cdbzb~wS$7avqda(T2M8$YCKzBfKvxIwlp$3s+;}&dlgRM=WHXSfEAACrJJ0qf)C<+5j;!-I`ZD$x"
    b"58b0mD;cKEm&$se`huCQBW>wT;jP7f>R)K<W0~KX$b!(lv@1)cV6p62r_tU>_Tf#cAi%h`oB}@MD1lVZqv=><Ravova-bPuVMkL}"
    b"Y^)=#uIr(NX47~$fpQ3Jq_`ZDsjm-?U}hB`jFw6SJx$6~c6iu}mvNkj@lmSTGKK3GEzq;ddyQJeD#F<x-zo=f{)7Bbx6Ne=ZY>u<"
    b"gnVVneobkA+F(sq()unc*UO4iIjaG1L(AlfCpRn=1M2!wK~Q4p#p~;F){$kG9LZdvFCX4y@iGY8hSA{95uUa>A}V`h7pVb54|-@{"
    b"gC^F2HaCFZ%yQzQ6#l}C5Z*;q0{IuLYV~7avyoaRGt2}oX$d@EaDpxrZ9A3ezQ-qY%L0oIh8E&7#=uwbfp17Oq#N}|`{zRW56Hm7"
    b"(IC;6K@N!rH%tYo=)fGa#%YYTaNrx>b3{^;{&3M*>V4-@yA<-eY4H63V9W<Kn0+9gA07DrVc*(UD-k!<V^LA``9K35Y@!FS9h}As"
    b"d|c`Fi?8}J&2Hy(_}o7X0n~cVf7Mts7PHiJP<XI^g-gY$IUR7U%5n<zP7jO7DU8AQ=SKgjf+=mcTQGfER}x2FHTV_dGctsJP3l{c"
    b"g_7~QLO`|*yuXe$0v>$Y$(dy1j0$cE&&NWSIW-iE|G325UbCAcN@2?-ZT4hh0OCPuY2BAfyBN71XGrQvkcI>xWW%R64_$K^2Y8W5"
    b"V2InxKMLr{@V+&cYfI<5?kdc@0&eWk65bZET>XhF<ydYvp~O!-PtP3lRR-GCLB}v;c3+~m37iS*u*m=;7}?-9R*812D&D@RyBj8C"
    b"fQ9pl;!UJg?F-#lxcmGhb*tra?Agd(3a>kgIP2w8Ro=}hitbNS5uk-D*dCeVw<|3B1gvcf8ra>R2Mah;^}GxS8bkK+wh>&U4aCjb"
    b"<3}<9@o4iB`tWx&6U&}dKCPMWdWae8-1^Pk;iOsw>ho}qJU7UQy67k`V`kS88-tW4CRn!N&PeH@&d%2xspBF6`^8x3J^{EsFZCX="
    b"*+xz?l6^jM)Ph}Y$u`@laY?w=>yHQI5bfi%CCWpkmCPXjD6Aqi)pg>bQ2ZMhPe|LexOHAdvXn<iIm|`iABR%vU$jP(n#s9F{g6J4"
    b"T@x;Z=qL>J;12vWw*9z%n&O0N5n$V$F}<@Z7&+AJAF`YoU!6e#WD;{<L{3lR?oOfBX38VA@{XHjkAX<IN%T?fL33|sx7zHAJb$7^"
    b"8uRtdB**$w!fm3w(V!yIuw>jf4@`f*!d{{hpo19m^6uJ7cPjO=F@T&xNl*7-O#3yKl5egV7Ek{GCzNx;n@SIF620QOZUznp_iTC@"
    b"Ce<r-WqEJ_(-&J#57t;{xE*Eq;mcki2E>pdd`;3!r$lwf0K`ts8x+R3d*vfKU}j|E?#^KXU$2WFY#QQ*rd{`ZC45)3@NFT>)9PaV"
    b"Hk-ww@PZi)sC3xm++Bgvr!G<%hzx|O%R!S+RxW1_^@o$U_2*)SJVxfmnOSv(CsSY6dv!7HDPUrztXmUV*>_Y6b0)K!sGukF867!<"
    b"-3mGZVnNwEn^4x0yk2=JV#_<?Xlfg#k2+y1?ghs$5#8XL<nR8X(L_`zm6NsK6$lcGXA0oV&^Uo_dMyZBywd(8H=VEZOW?oXxB)q@"
    b"!4^Mi3griT{tjhp;@c~G<M#p+sllkmsuY4xR_#K4(ar2iy6*DD$$FwC{AZ_t&K8$E$igHWVAt4=ggC&6zyE?vC62Ju=P;gh&8%tS"
    b"Smt%q<l?H&fbXgjCz@{?)jIB+Oyf2HT}6MtbhM#)^Iq(^`J6&G!Z+cNpZX|Arh8jlcxy&V@93Os&U`~2v*b`JOmSn)T(}wyz1`Sr"
    b"A|IhvI=@<~BdE#voiOEGEtDSQ3<3ssaiLl5f9Edp5Stb2H0yrLa+f|OX=@;Lf!YS)(-NRZa5DCaKpYDuKNodjW<A?)Ub41iPtZUC"
    b"WdY>?Aldjv*gM{hhX6VkW_<yaYf(q77qeb+3=;H4d^J&{0Dtf)R<Un*Q+KF*;qO>Ti&~*<@spO8&b`kjkB!s9+<0t6_X80-91(KI"
    b"1gr=Bny6Rs8NF%XlWKb8IKYvR*!Tji#d3S;o?l=}{53|me*7{joSq9%grMKdX?G4VN0sIGp26;O*ub2c>?_}0aeigT)eJyp#|G(9"
    b"j;kT8=0O|If!sPrO6<LDJ&;Gr9rb0^fHift&+@%4>MF)bx6Gh-%9M<5!CAUKp{D>}8GtB{KL)eSs9D;%SB^?Dr@fvC@#KNqMpS@8"
    b"M)PSh<Z)qj=`+RWN|YGDh#?_@f?<hCREo3qk=WjZIoMO>0~^{ufEVMV@YNzRkKobS$B%#LMME{O@S;~}rz#%DCV-F~5Rc0FMj>|U"
    b"XTo<xZ{UO$<miHGC-6Q$e`SG!rsDHohXmK<Lt{}jFSTNAMdNZg92CsEzP%+aK9m~*t4QY2Bz~Z0vRa5>q`p5e*`9MA7)iK6dr9g&"
    b"w`bM{h}BqgLVOM@9Zdzy^IMH@!l&s9*nTlnGT9Ya?w_?>+1_eM!F2UBP8G8&0K9~+YFAbgARf|+m%^ja3vrfFS}dj;Z#jjP(zrGJ"
    b"(@=^B=bGgv1qjGAlb|E3SGw!GG(!{MF3cRBV{#tiP@Tu8b@?cEr`GY9u^!IW*a2eeJ-3`(jVkQ)b6Wz4z8>bqrMxUJw#_FCelT?@"
    b"C8V@bL$>zdkvfCXIS9ciP@aq(BZoaZ6!YrW*S2l+(?f~=6GQW^$9BZp9jjh9mv$Dhg`-kg7tGP8!HbggvNeX)Fr{*15fd*MKQ(i3"
    b"=o8Z++IzC(jBnVjXmzfwfc{CXJ34xY`Cxyx?xi@Od>g^9Gc&8a(`Rp4EF5X4mPB2r8sCmjwhTE?$?c={dGkC`75_MpUEJHRQMsUC"
    b"g6Vq^iS2IU&{AD6aOXKGM=Ax^?tZ`?D1}ojO;6+VB#drTF0PNnuB;M+Ncr)-L;56A9M~-BqIY!K({~>4uDB5$<Fd(!_)^uuBcyB9"
    b"u>LrXqQ|M&-CuBMzPVyz3o-p3fdXf@?+37Ui4867qNo123VlDnqz|#`%ZTeYkoKsDLl#9!`b9<<b99Zbm>>u31rv>Fig%`3yWf1*"
    b"dJRO!wuCcU`d>B9Tr^SLN243WMff|^&+o!1aE^p=M-!i`58wW&Lg<nItE`U?0~Pfqxi|7u!>Tay3o#ak8o9*Zj`VW8b+F-L(<I1V"
    b"1IJ2OF53c7gAq-Ud!(h1eYckJ3&kU6i|S%h&i==8z|UHSZG`N)oU2@)Rj+vDYV>5wwCrRw3!@ygDpxj87bep-OxUv}vY;5NjW-Qs"
    b"8iwUiRgHF-pVjZzYD+5jW!vQbEzm5FsfwHwT&*0a?vINVt?=*`wnaac*Gsx@OjtzN#|>cW5|RhFR+_-LIZ~dkLrIbs1z_ULkuahL"
    b"Mfy?Pi7M_TntSB`s~CKU?sjVc*8#%lwWYlO9NIL#KNC*Np><ENlxiRH(SAtg?Z_oO6%F(u0`;N-IWoX`aiN#Sg+Hu8&{iy*WHT4H"
    b"oa6qHK8A5WPQ^IXp*==?52)3&s=c3qx|89RSsM_<B)0@bvPt}C`5Op2>Go1~=z_ka{7q+BGBAdfCZ8~_no9G~t%37V29rxSIjN38"
    b"x7pDtJ+j;8K!X!bvHfSNYLV|UfLMlGvmlZwM5r}jHFk18K>bXivS1veEN4Z|qdC`~kcY3x4k_7<0OiDdcJwKaph{Z|tvi_-H})J4"
    b"U`<N}1;M<bgQ5Qxw6@Hzxf&gKuB_n(vMQ+%;UORq&(^4OdeDfW3B8>sk8`tBf&iGr95{;{Q~+>TtcPsfM~}i*R$6JHltc4o5{+K$"
    b"3I5}g{77w8)q-jR?s}t-SVtIPTy-az#x=n1U5whZiv?#OXjh*98pYnwu1dwg8^Rki&R}p4t0T(OQuxh`u)6(+8p8GnI(pz=GJj+d"
    b"MJ10}p<p)4qERRTDettYH2}{<!8=y3+Z!JDR0@+%{3Pe~m(H;7;RU!sk8;NvWenF|Oyg?h#Thd6z;>=QR=xm&ym=iU9G<fc8CGjC"
    b"3Wtq*_mf<`5I<i!E6zy#y{vXm>r*Ok=;sh0C68d!H+VcMVHRE?m!G{nGx}Rf+aD3FH+xpE8-q!?A{&FQ!)1q!x{468kKMao=S9U;"
    b"R}xC5&oD<Wv7V=lSv4_Xk&0XOsSHA`{>pd+(#gSX^hT>frU{G}kaHe1S@hWv`4=APMha(uJ)C-z7CiXwuPZ>bje=x}0Pd+oZ*8@("
    b"ZAm=$6kj{PNEq?FyxmVcp@92ddn_$=UKLjWZ|^k}36?xh>?PpmHs`i+cXhlN%Q{_8!wO?p_x>vXu8S*xOqEYRejV`yVaf={7ex&-"
    b"aezmuQyEil$tJ6w`D4#y+J3&nePBiP6&?b^&*z{__gao0EW7-XX<P63D`Zg)YAe1>f~RJO?)4<=^4r^bcp^YDaz@k%i4FMzSM@X-"
    b"J<N7QmLA3@8)@o%@C6Q!5T|IDnyUEZgLp^0j1Y}fqE2o1u!bsPzh!gSK-!JUA*Q}Vj6rQ<7umf%;P7VaE;ucJC?z_k@VRd^PceEH"
    b"puL%0sBwn_hU$DxVS@r!OIeef?RFR<tc!b;u!p>@BVN<xEsJivvF)0Dj=-<u*v{Fm7i_kj@x$cUP}JsPW_4f(5v4Ga6jS@qy>Au3"
    b";lY-K99c9o6B!OF%Y1WIZgFq$M%>A{){AwdIXm#9J=k(ppO+-*PE~J&yA?dqCOLl!-G<vdbEN{+o?KLl0en-@`+sHL=z)sI${)rL"
    b"O$M<rG3(`wF-dFvwNrznvP^Eyt=xrHn{2u_099F;U%eLB$A7ft;9~%I#^5*i#r<LUXtRIR1i&yA*45`&yji=+>_|oGW3&E4{}`LM"
    b"M|NwGn9q!&FGv)c3xg*v6B0ef3Sy3=admGtvJ-KKb<-$jnk23cS#XhmJIa@8YP7Av)8nSq?3+LWxTt+<Zvq7ZQNwaN-ybQUUf^#5"
    b"8&Eo&gHin7j+_uhiL%b)yYn${qjC(~%@Bxt7)Za!zm5AuTOUEiOhk6#!2gB*w9Cq-;y{)0u>P`J#v3jb?d}H!=#O)mGuz1I<n_77"
    b"H<{w;`+JK(lgGlbe%Q<=Gsi${vS%Ky_1`G~suvPWBrz~59(UbQ`s?%RHq(->sHU{gFsT2Pbc(BfD9Jr>7k0b7DQa&&2@QoE^Q;o6"
    b"R_7K)X%3Z=_094Az&?8F+9&A1tp#<f|Bu<=h}-$cwc**yw;4b?DawI%N@vdHxzcXdd)HYTxte%w^_VMgKg*0aifpA324Er^#Fkkr"
    b"`fXP7$~=MmknWwL37mWYU^cZ8mww`q*69o3r%7sj?|L4P{&ikT&VG|E9=#^^%yc^9m4tUhSdUPZ1fJHC%1`Wj&R{9LxE|$`4hYKd"
    b"ZQ+?F(dtpc`skvs4Gv~fJNpA=XAQIXFN)L>GZMrU0lT7tMVV(gRrBBdUbFOj?KAk6MW%4z$==%@7b=LeD8BsJaCK6W)gV@UI1453"
    b"Wo1PKaE+hV8B-cs;AubGc1zx`pqiKCFM8O9>Ke5{^S5!p3eGu`<{3bL%HibiA>pfo21BEC4Rh2%!D`TECZ`hc?Zw#OyjRTitbJk9"
    b"Z*8w8YP)o2@#2Y)Z}X?Q+#xVabrNgk5UVQ%4!0Kb8hxF;ThpCcQpTD=G7y0vcrdwFG9~e6??z6iV4J?_G{f(ZDOph=wFQ4R<Wp0L"
    b"h4{++GU|gb46)opmI)d3u<`|x#EP|cF`dkRGrDHpEXr|FKzjQb#5GDZtQn9uk?m#|_RqN)u!P?V=QzNiy7q>_tn>6e*s4;cr|bXv"
    b"0%CI54)_r8<d=de9{U;~kiFxgMWd`CAdMDDtz?u#h@);6UNg&h$2}V|22L<kg>Z%rnrS-lnU-}}WRUN$($>X0F1~AIR40T5+V&NF"
    b"{gwQx`oGo6A5JTJP-<ow`$wYqvPudnDkX&-tg=_dI{2x&?Ckz`4ZUCi%x8{rE`!NPc~Ts=fy_g0F0~)WI&(mV_Mra#-Moff|5B56"
    b"nT=Ke<j|alr;)40z!E}H({^}P*KdW1)U-?hBmcjd><R6qW`}R+=ioy&#+y<ou>-vd@JLS3jo)pk^(p2S#Zf8iA$L>VL5kWyohL!("
    b"DLVuLuiucDv8L~BvSpF&Iy)9v4F5J_!9V~O!vT0Ltu@@*_u7f6sO*mK0;r_wPbeqalI|QG+kSE-8Dn!%ZAVgk8f$>1A-45K%_A^K"
    b"-uLz7IJ4|hpXj6(qRv!Q$xmn$o4Y&FH{Us@_Tdy31PkgsGfS1`tWK`jCYx9UJH0zUy9Ics<#Kr9Js`GX;s(~b@G@l9FwTvL2?Mwd"
    b"MvfG|S4{S{WkFQ;k2b&(>Ns|iZie6$NR;~Y^3Cum3@^EIJ(X5s04VGR_HTo{h%K-omTkEm<4!aZmLlIL#?}hU21;HG<_@z$siWyE"
    b"<)e>Ib`i``4va@ZHSpb#aPZ&Fx0?j9zsqcduN!CqYjt>Ju`Qz0d9B6OWLJ!ZG3+ZVsP!=2gbH_ZN6TwHEER2YpmAI2_VFK4Wb2Qq"
    b"W|j}}2-Y|xd3wL@0*k39n{c9QJ<cT8=PR`mpl|x!fZLzl$t<(<_<XTsI~9h<)ltU!M|N)I3zYyQ$UJa*k39w}a3de==VV!i^kY)T"
    b"+#+Wi-@h?^L^m^(R&$uO@i-?qcl18*w-F*kqLAu+@Z6aEA&!@j%FL6oiK_3(IA4h_q+>u`D)n*<$HpGrqJYk50*RE|x0QIPiUY>-"
    b">rWHz)w?6_@xTOg78ZmWJj#xpBKXJTE#oew6+F5yNvo~9l35Y=C~|>c@GzWfPs>kxV*SSDX!An(^rhC}8vsusAZzoW*ACQX<(=18"
    b"oxTrLXaWk_KYY&E*hSlY9B5##gr2LMjRmmH@@8cxVGrbA#gNvGl@KfUc&3J*o(Dvh4)R!#)jwM08I!RcvaCQ($b2RsYf73!@pO#9"
    b"lQh8xb9$tPYgYOh*nU^&e7kLlxBlFhPQc-l<Du);Vu)s2q^{0M=#?A0N4_LxYPY`_h?7{)^b>O?xMnX+5caR}wW|bkA<A`#NVDSj"
    b"0KYp{EO-v)?+!M@ON^X&SZ2R<mwD!OB*fOoEH)SdwIcbjwMF1rYh>R`wkmTD<t*W<xv71_ElB;;zg0Q74rMSz8bw_;cF}q^uyun0"
    b"AXK8pR;Vuxm99=g(JG3O8pfeTKi-tP;3OA@m8)!j#d$v1BH_V(F#Sowo{T(E#QX`?znqyp$&bU4%ER;hfXcrKYq8iJkz$|OD@;sa"
    b"&;z%{PW~%iEpa};^kg-*fO6_G*Lh_-D~nVu81q*pG`XO1%+4iFs41CKnHiY*vQjtvyr2Z{4UZp_FXm#VuQsOg!q>T>#L~noHq52;"
    b"1;ZJad)~cFfpgr;nQbgOL@vDiz5sae_arxlEYP@BdO&hUdz#>!)fio`H^~o=1gw^RL7k;ZZmhwoD;ZM+02(<M^ZQy>s(SKj`>D9;"
    b"U>F<~3*FWcD86UnY5#RAdl?AHQ`uNV_m;}fZsRTB=_M^qaEIA$pr<?mR%8U_{}=@(k54m@``C#y=@Y2mdKyLxCphQAzFYiVm1~)Q"
    b"Y}xH9nd!+KR!8*(aKl^yvn?^tc40*tKU8=lTTo}|JO}5jB&D~geJe0W&H};kSOabZ1|~%BNJe4UK3)L11ovZt0qQJAe-}E>aMYF1"
    b"CMb7#2$b}|>?_B{R50GyHuAf^c&P>IIj~yvAt`vg_=ACAq*V1@z;eoiiQ|X&D#!)?rY0eW$Fva}>|hY8%R=}5l8NmR^9am|G`3p~"
    b"80hjcrzU&496E>$v?hJ)M&&x>q~uBAh8l~gu*It*(f5`Q5>vW<c+~?Vp=o@B&N%(Ux#kpOc1Mjg1natQ0iBG4Q3p2BI^sFENkO!&"
    b"d;%*N8h7@`>27b}OpM!%1E*F+CA2g$Hc#Db<h9If^-PaT&gwc}7iOsH2|*2YkbM1ySe9r_`)<bZh({2`57Y4HmYMY>a%>6Iz?z-4"
    b"n9C6nz`D3Ounn8~efuH?_UFmpRHrF{d92ffxnobr-!~gPX?T?x*!@4tY9KSP|5gem&13p5-QKzRai#*C1}_9#_$r1c9n2d<4tH}x"
    b"$=6A-Gra9+h)9vrTu$+8I=P|JAHi29V^?U%=SZ!(<u#Xe)q@8d;U;F6h6SFO3^(b@UkYxcUX{>ug_clEYIl%}b{03(F{Z@Ft5(ij"
    b"wcz1;$>OZspge9R<TIGS<y+Bd^lSGheuJ^Bzb2;1D4ituh<Cle%Q>JNt-r>tFYY2wIxSTTU6jo|<o35}@DGJc8+y;wf!Nbf|F#oC"
    b"^3A=N8=ZJJyoSgeyQ3pHrbFe|gG5&DijYhv!?Kh>HN!kivP1Jq?hQqIbV2Ggo3wW(_=`dDUIdvVISoaU;mEHOp}D_2JAX40W|Qww"
    b"4`8gaJfyyvRm%vqocZ$6C)ZsN$R!++X!mu>Y}nk&3nuzaN^tO0bw{s7x3RQ;A<6*l7F}>CmU>MIZAK%gT^(1O9@-`KI$4|OGlHR<"
    b"9dSrM6T-4a;PM)p-F-WAe;70Rj2i7pFAQNQb8~K5<WS%0&<Q4SvRJMhJ#}1Bobazf_5muRHT;kzRK-d<fZ`wPbGOn;E?LXY7vG47"
    b"2X=cm6O^o5$9m_Dkm;P&_b7!Pi)mPmKjZ9h|2%;nX@&w80-&oDJK);J{{3G)x7PP-nE#&n$RGvHl^v$-gpv771_U^qy)<CU12mUF"
    b"+~p^FPg8uBT0;Ey5|_dlR#dy3%0U<dX&7yy%~LsX)+V|s;rNO5w(l?HDQwU@TA0_8O2EF>411<+L^8!K$2A9^2Drf-G-oA$p(vjN"
    b"O8dV!f@%A}k8=GwHSzG_(GmN+!D6>?3cTQ6XiYjp7QpEQ3pQC+2Z3lI0b~$Y`!wNls3LHb+-M0LAAIk`MtqhYrIkhhc=*^WW?<~k"
    b"H#TdIpfRRsQ(pqpyo>~x9ZN9J<66c>-wx2mSx+71x~%`(eH<XOg)9Kowryk3IvoTYuDv;KbBg+AZ<}8uz#FU&Xe`N{9IGpWBKLWv"
    b"3(GYXrwz5>4#HiXCV#qadfQNfg2HVgOv;DjNWWYQp>tuS9MoGet;O7iY$skLzL@!J?x^IP0J@UZU}P(-pH3>A%&7@oA1|&~wxdLj"
    b"X;%q%dTWH*^(EA_^~u!*2?Q=E05}Cj1&M$iM^%nQ`wa?lGh086RxN@a!mj}DBDa^+sPkSMGc%DM?^x_@>yq0|%ro~5U-BNRu=w?3"
    b"u9Q7UqfVUHnECsIl7T1r%t-1OJsSTr!Xs==0o8kRuAe6#xOOPE9?xasA4-k0TP%MU$zxd2OM@?Qn7?<*h_nN<!*HthNw1<v6@5`e"
    b"g_o&n(bg?dKbPMuy6L8OP!Hlu-Y6X-ju!Kxz@*nN4wS+&UEI#}E7BE;0PSY_F}>O%cfDIn9ZkuwXt7PZRzoZ=f#e8t#O(mQRyJmv"
    b"5unv19k58H0WC<m;}{#NA9<A0(b~*HBRE^5<NaJMZ1otxv}Wg$v0M<}z&+vSSTzRlby+l*h2lCqjcdEFu9%eUcKl?w@3T{5w?=@X"
    b"kFY9uI{<$2&P{PuGU@)(O<Ji+Tnp8*v=a8AywX=hUc>g8J!c1K=~M7+Am&oSlcBrY&^kH$#D@hnHUSXy%0Nu0*uZeM{a&L@->Qj0"
    b"(N+C%KkYIcfU;<Qh_s;w%N-6hbdIr?^<V99+nMQ{{i7~VS;1}e`u|6*Yvn2j>Fa1L;$d+8HR6OSDqA<v0z(v@sZdpJub1FbEpeh;"
    b"ql&74DmA6;N1WIHsJbuYrUOca3edfBvua)>E2`ku^|Ki&v0ei-l#&`+P=@X6Cai7D>rT0h6&ROE$p&&>Uhacfh`+PYI>G9fo77eb"
    b"N2W5O?zh&FS~JE=g=~<#s~pN!hBX;>R5k=<c6hY!nxML{_u-1Uiv~fa1INOIbrs%p*V7DXo(3bKneNd;;M{@8_3<4MIkE)&q~Ay|"
    b"nGw?jNgBhi{kQs!c_Q88?+w45Fz!2er861?2{w-}I9wI+#1(4YO;idbLErO%*=j)>JZic-6I3r4fTMX~d@OBd+lAQUViQ~}1-U53"
    b"H&VrP;TqJJ%LZN^%G9&Murz`e+2X;qJ=1IRO&~R=A4{EhhJZW*pp^X;u$jcoZVcrBQ#~ohuEH)w$x+7T?3XnCkl+c=)kqsy-@fek"
    b"7%ft0Orxh+pAG-P4wc5LTN;zI_$fIa+MR&AZzC(tDh;+xMTTLVQ38!12^TO+Bf3VPa!3!`^=Q>+RajCoMfHVNg24gtd4{j*O`)z_"
    b"RgpSc?awC79U0JkORGr3s%X#`svsP#^8&^)MsgJ9iRwI<Xtii37-{Ud@@Sqh-TReG6LWeuqr}#ZrBF_W$H5P@>x_CYp$$1bb=5X1"
    b"qhW#mfr0Q3`Ta`)TGInWNjJm|!#UeKs&&<{&mM^0ZZJAW-e2;ec0){D8J3OoAOWF1Iu5=1cK^PQoD{|>UC=li2!1uRor((`aNOSC"
    b"tha-iova`w;JPH?Do?{p0`u6FXQGY7xL|=6xO8*H$RpS?{n)G?7CsN4;mbPGpZ!y`m#NHU1cP{OEj}gdP?!2F&a!a#VNWoT_3L-*"
    b"(nV>wXN#4c7<VFvLD^WCzAr5>xCaQB?9EH+D(1*neC>er+E{%e3;FEbOl5zGwva0xI_CV4>*KqfLW6hSb<I0b@xsAwS6PEY+<$mP"
    b"sux5s-h+Bbe(-zK*(F`}StD3%<AbWEI#vjtq@wlj`$fX+FoDsiO9F04ueuEOQGq?2&MvuUDb`NrSPtgsTdTq35zOa(v*ftN8VTH-"
    b"w!P@eHgJt<7;P2mWlLXIhibIHJ!eFMx&B+9(07H~BVDvdvNsNWM<cH3YfA}4N?qU9uI*T2pVKV&&)7W_oh1I?n>o_|w)_97zhZop"
    b"KV(w=r`ui78$IP8&o$gE?YH%tqhi_2bGExyAG-@JDtOnB{x?VQd+Y^3Imj^wb3AC>b`b*~OJq?qzu)V|E;tx+XcvL^Kr*(J!6rQ+"
    b";%Y~XjLA3|{T&=byY*QTut0;j7h>52Amx(cP@Ey3;1xrk+F5_by^b`?@0j*|3snxY4ZOKY?i=bLtY}V^c}-vV6))t=%CiOy$S}H9"
    b"Kq1$eRj$O-t*)@B?Ngo8dj=?w;%(AW=1m3-r{Xga^R*g)u-RK6`TKUMmKGHbQ3a4KFso`_kZA&|I^B#q)2xf>_}VpIR_dti_*tHL"
    b"N3vGzOcskuxOPxa|K?fY`))-21O!N@VC;3`fMp=oiV(h{{2x@dZU{pX)q4*J-!tm0D<bj}anI%}#eSMs!JDGtstV9o9*#V9N7R&@"
    b"j~66MnyYi;r+W}(lV?kCOfa93BWkyXZGo(DNL}LpJ*L|4nX9=A*0lqzfq`8+AdW4iUua@%)<`>QROe<oJA+(GKV6cnL^H6pGZ^}I"
    b"<7+5KLo<e-%IM4J^MY~V3W!&~0$2c^!<MUMa0GyK?I?)<#L6Trfcl<{v(Nb%fIruioi*K=!95rHFT>?wbNF!!cgb1h869nQBqt(4"
    b"8#XzW5z`)`LGCQ^M0kiW>R|TIiae$KzD#wv43^A~2(N3wmD|<+vlvP_@d2-`xbg<sKC-L{#TkpS(x@LRY86p0mJot5M3MSo(4a9g"
    b"SIP1vsC`t>gh#qtI5O`&P6&i57ITC7=VI=8Rn#$ECnl8Waf@KMo5T95j*B8~T!49$5xk1M-Sy(cw+REZU2-HxLH&18B}!RRln)o?"
    b"ulRX$fEN*SG>|W3E;u69PQmAbFiz&$0{r*d4T$0nu$@dPRBD;vvoqJ8U$g(cma`Ihzm&Quk!iGS2$n@ob6u~h_5<R=t*9DCmOF)>"
    b"_Y2~LA;w0*FAmy3sWNX4+LUbf&z$_BHAx86AhZxPM)D^HPb1i`{YkD0Zm9%l7-zmJfo<<KRw%$bCb*{Tc_(H%n}=FGPPql{gUju`"
    b"N?|@ye+I-4H)QC7<$q(J@b|khhp64uFPqGVm3(0{6gbU5kPGuF7b%|&cUaur)xzn{=qztq?S=7=qkXr4M56!3CA~N>H2RJKb-pl3"
    b"WxV;I!H)rp=-NinJOZt%)hB%g(S>D0Uo%$s%z@6vQA+9i*Xd=q@m!}2-)#po6IsRblX$AK?P6abdjWOh#_^KpTv?V{Yvj|2nG7~J"
    b"9)lfW!emJdj*JR7k$YgIO~75&GDXv^KP^PNb!l^x6o{P*-EnLD-SeNv%Nzn}M?T}pR)Se4KHX*<$^t`2tD$CgMhBLrRUl(?5X}m*"
    b"27qgnrg=?C?H-_X@RT1fZ=QNI2B<(9DWU(a!iSNC-2R^Dn_L*I#+b0y6w2+9(!yLWRYs^AN2C7sthMk6J$+T)FC=Zv45ruQ6cFNN"
    b"w+_O;m74Jt2OvXvLwcEb-4gm+!h-V{O%7H{F+DSxeMH!TE%-~(TEF*w2h-w%9l*OlbUubfcAuh0s2cw@=s7|Ok$ks@ikQu()=(7U"
    b"JF*2|C<au%-aFR{H3u4ZoEPV0413F&({@D@1J{I=0;}D!>B%+@LSR!dLdf@gku26rArvuZ#IkCL`)T^ri1AZ~o=j=xOJg7|H3!FL"
    b">VO3_?HD%iV$lM(G)AUr(jQqoNnoVC2DKI3I_vmceJnMp9A+V$K55~y`)XuLs~&BRa$w1jkOqA?(>Tz*5zCv(wE(zh@1sgZR?`5>"
    b"`bmzt*TvlXe-8rE`2lPzKkrJT9-987z4F)0K+gBqEQc8RZhb^OjXK4Fr_8hwEiN&V$8@UOnQh=M>7ODWO8@EqWF}?`v<Hr18Db;V"
    b"rdK2aLbC<qGIyloB^%t+_ERN`dmf`2CmM$(KzNehy++=gi~Er&b=%ydvZ)uxFAAe<Zw3TB_G%+IWSh0`{bR@YnuJ7=Qt@IbvLdu|"
    b"v47wlDCvVeV2)Oe)9l*_0usPvB8qh*Qh&it@C{HN#wOIWJ&UmkX4C=ePbM1kn)!g3Z2soCpgT7)d|qYVP_x76+E8Y+gLF}O;K-wc"
    b"Z#%goF^9;d%SCll(iq?*{_qOiCYA2(gV2e;Y?3eEdS=>-m|mxNq0hCcH=s{Oo9G{i-FmR1dCd<|{`#3fRV$wn28i_3Db;+0pJM6w"
    b"NFT(21X)1IqinNVUE=Mul33fwbaq7J9XZ+yez->G%08Mns;;fe;*mcuWSA`oZKZ7wf^%vipnv61aK|~}5s{e!CQev02wL(gae)2L"
    b"3HK46JUY^8mfbGmCwi+>)`EtrI#74c<!Drg^#G$HVkn+_aQjBiWV;;yUU<ogeEq3az?M+yBMjT$N~AiB$VI|Va*b{v8%~Gqc1G!B"
    b"GpyMWAECOph<0^yLZ-ptsQ7ohBd9jkyyqaE-(@Tec`BOO%_fMt>ef?M#cpE`n;z$%E>$M%IvfXKZP}v#Zk^&N>bmL&F#U+JB~9!8"
    b"WJyl<IMG-D$%^?k55yOuaVx)Bm6(|=s@`i6>byAj$NI#26VW><c0x@1S)_fjq_47!K$1XF5^nrSbMDJ>UdRa~6cPDe^CT-@{npY+"
    b"*eNTI|7TWfuZh`J%yv#+-#E0wtj!J8(Sncdq2POgj_-MK)B7A}?*DF*dPxC`aGqX${8u=+m0d?F0A|miM(}QhCzU%dCADsot~Z0!"
    b"O(Ie0+$aW1Xqyt)OUXa}a3Id$g=WV`k0+ro4fYMXPpaJ3tduk^U2kjDpYnlkrB+B0Ju4e>mbYYuc2`8;RW8=OS<><SxEi<)=zCb`"
    b"AU19)=!uJh46z&J32Rd=H|{TCo6}rlN1P=o2mSJOlzVr53Oo=fAzQ1AcnRQ%Hy;~nPo`3SIZl3wA};uB``7^oIFc@mWDz#i*=91}"
    b"daJfO7r<jL>n*>-`L!7($Q8ghiDaI1^OLF{7NlzWIoB;9XL98xoc7G#!T~5~P*e-L^&~tXKw9zI^*Tq-1q7;<kkq-i;1fl<UVn7w"
    b"xVV>r_9LSaT(6iJ?id{`i)+B)GBn#1(tcK?Ig)XhfYsknXThCtiFSr6F09c3skn<iVkrkLmoaxIsbuMsKmBxZmuq4m;$>FQTvrQV"
    b"e~`#7q7R+MH-d_wfeG>A=0D#un&Lww&&z)Qfp;uqSdcq{P@Q<n`#qY8mH*c9PhI~gP5qUcU4hM}Ki`|{eYI*>`CBB1o1^K_WZ`?q"
    b"D@Qv>6jq5QS9$&x10L9VXXU!sM#IDvqtGEHIIp%^Z1V_c5=Xp<!aYK*PsIUdg0Z6zR1DkgVP;HWxv}v9I<|1c<4e%<F$OdUBj`YK"
    b"SBlP3qCg27^6*AMKs8}@D`#ShpS#BYoBCu=V?dDiFpD22fyPD#Vv|4`J|tAN($csfj2<k@U$@@VP;Bb}uH3Aa=LR2IWJQJs#Qn3i"
    b"uQr`K#`>moy~jyk>%Y_DhX=UaR&MGYf(8L2W&fj5Y`lo0i)y|4Y9t3s!)GLbFlR|<@lJ?olmw<!?i>w^k~v;kfnj0dbC(^*e%YgN"
    b"_5nAKP`yQt=sTPvikt06ar8KXs2{+af8r`AZ}+-CK?A0BkT)S7?C;z$KX)fhgSL)?8Q&uknaL?h5s+U!rUffbGtB-_nv4c~c;(eB"
    b"K}-fnFug@SW4%Kq!@HF+q%w0X^L@1#lfciVV&L2|jMzj-7z~}ctIIdoU`wm9k@zBEi`hvT$wb+3dOsf+4x8s;ueMzmQtTdu&QH&>"
    b"H;mM@X3&Ia&RrOyhs!$OzQLHMHm?eTF-e~G==v*D#GNG#&4s4fdo7`o!rLD*=r5chs%86HImbbk&J#wKanb(PANNXT<m~yVfz+&n"
    b"aH!!gfsEmj%x1mOgc4XLN^S!)ct%NOHZe-(dUA_Fz{3$CpsIiT69`_xtF&G*U3h<d06;QOy!HTMa~vnDZVnArE*l->Kth3I=fI+s"
    b"xu%~F6Ajsdn5hPub4?6Q9~8G16mMj&1DC_7CoDKZpyX2#M<9n$cdbI;L-5)?kkbasz<vaTh|s|S<)@q!flS|T4|&}Ja=Mk7)NwRS"
    b"$*44z(EaZ0agD}tbA>caSV{vYWZhWlxT74H@J@;xH~u&7>{7Wn=p3V(nJmS=isP<EX>vl6W>|oAyHv{N!ryZlgONfwq~*xb(ak(c"
    b"kI4y)CzPL=nLwn@ig>PKqhRl%tNvunR*6k@6-)FV^@_Tkz#K)roxb|0eN%A^RzQNOJ1%%3pKKl6EQEp6?V>7p|NHL&r!voJ{lJH!"
    b"`)F``+v{Fgtkwy_T+D<R0|okhWUAazM|qpMI%wtVVy#iyda%VJeT|RfdDvfN90V~AS=33MjqcAbV^$kF)<^B68vwGyxZolt)W&si"
    b"u)z*i4zBV_`tlXewyw1d`WLA0#9<!CQULMz<Yy-UaVsh<mf2^y&Up-M@QEsU@FYa$I1;4LJYEM9vIM0{RbjFk0C)(Sk&|0aeCI*-"
    b"SfJ&a(MsYyG2GOTueYPC7qD!xP^2{lrt~bVYrAiIrCJ*i5oOZ3Mpy+Cxo2}d7T+EmiI;QbN=3DezDJLZu?;;^$Ew?eOzRflD^-ze"
    b"F%a>#K4Sx|H2q{h(mKEV54-^oJBUdIxSeBqlG;Gn>PLNHeAvXwz)u;Ey7g?u4kxfr6P9_Q#}^QtJ>qAne5JiSW0vAQppGU498d#%"
    b"VAZi6{e$g>c<s;fb4x_exAm7|j==UiC2u{g#Mo-cCmDW($leX4m!Sm#?5%?<3}drSpP8AKuCz{+cRJ}%IDM(a3h2MK`)sgjMS~|c"
    b"CHg`kVv*^P4}(om&)PD_jHCCTYB~y`$v8HUd6dJnE}S7hhR}(!aw~!<_(#`Len}{+tibhqj_7`|-aOJxoppP&&#3f<Ey<#F!a4ml"
    b"7d`XX)wuagfeA6ePOAE)IUdgrcwHuH7!m1V|E6JgOt|Tm?H^EW*|{I!h{K&syJathE$Iq#IHXOa2fe9;@mcP-v<0NG6H{Z}RV50Y"
    b"e-p$mrns2oO<o$Xi&0tXd>-=FZeF9oK)L}2C43yzg0x{G6&L|*$lv)CgeoQ!F{D`Vzf<!H_W`|`aAso0vy_fhrAGt7gy!wna+;yj"
    b"VO4~*{Y$a7coC|I_kn_t%!{!((s{B9IE}Iex1_utJQ`O@8hBPqkWY&GT4c2%3uZU|lM$dTXT&bR#j`fI)Ti8_pRBQ|ZfKA8UiKjK"
    b"PN96S&0-<Kf)oH}R6<_2SPD4Cl>9oZzK*?n`*M%cU(z-(g>Z=LMqHsM3Q$o;`g2m+x&<xXR9eoVbMp6}2L;quaYe12c0<^s=p_!E"
    b"rQ~tkMTuIhCr#~c+OjHFkS^eUgiXuOQa9WD3t+HSrn&^lR+*yeZPiCMm34232rJbg>BBxC-La4I%gVyWm&DV$^ZUy-J*gwz__Z}q"
    b"ZKl8W<%|Ew&Lp>9SBFEm(t-vXQ1y}UXQe9yBIQ`Bo@~T}{1AF6aA>|GolqQPw!svhS#eK2Q%SwFd@0u!m-Zg5Qj<w&dEBTvbTIQq"
    b"iDVF7eqOW7Y}0=fIv5A8m9bHFeQr?iph02I^Tv!yk}$u(4YAmo>8Em+WY8<xNVTg>nR$OvfD%Ho@CrEkp3kLibR8V-2`t7JXe&LX"
    b"6a#doKXUXAgQyL-N2}%WCt1@MgVWh&X!b*yqHuela1OYH|4sV=117PPVJRb_8agO|9iiwAwr<-0sLY_4M2^fn)N55e!ow<+C2WAl"
    b"52vN*;H~6~#RtQUW!3eu<L3Ef$By1+(+H*#`v9zE=~MQEx8^Q%fK+mcn~I^XrM8=Kp7Slsu*H_xSx)v;{9JaKxH%fmWQJ0*cd^fD"
    b"NB2vnskrtG!$U2$1{8PsQ80#K?GQmu!ds5l2`U1pPHL&9i6K9(ymU$@n{p8TI`DA;k^q@${@JjUV*|`)O{UN-Tm&;|^B^5ZGbvab"
    b"R3STM+7{S-ASY+z2gl}XsYtpJelywfhx`t^`lj(hv@_h~_(VHaNS6A^L2BFJsjACe*~{|r@dc!Zo_Egzf=YN}C@qW_W;<RS2@`4D"
    b"$U-ZmvrG>;Z$!mdAcIx*nU<lp6jFA=6)1VZHZ}RL;i_z(0<>Kdc_u<$ii)hEeutV`HuPeYK6<$5(OmJKuq`u>%BV`Li)(+>cMG7)"
    b"oCth=!x&jB7OTm2pYk*sf?sOyzNlI2XCnv^hh*<KCdN3#{@Q=y+aVArDUktMW)I5d>i$dydfDfTqslU3E$pY^@-gKAL?g>CErS5*"
    b"kZ1UbqBK>4Qwh;hy~3IunP_}k{<mu}*}Tz-hw?xQ+0xwtsz>*w!k9-`z{laR?<V%zV_&p$xw@-20NJw2i&%X021G3Tn8_zQooEH1"
    b"tLo_aAgtv(Tw6pVizks>(WXrLbEMO~@Ei4n)1$+0Z;l446x(uQ=DJ!t_~nSj5fA>zLjA+bX$qA>x=+`8-5nVgc4@D2&GP4p7A*Bi"
    b"Oa2`2)Tz7yQ{)lk<%fQZ9)kj#uYF(`Qq)E(n+|mFTR%njz5iCh_DA|Sr49|tn>RZGja9IKpV=q|2{L1*W3Q<J*ltnW!_9~M%nHIA"
    b"%P27j1rM0P-H++U-B$M`?a^);j?oZp1_tz?^Ktz06>_A)OGTZWC29{X+eR9-aa>eosTg+Xq`BLWOpBVR8T!x$)=zZ&QS@l-ZsjJp"
    b"B2f_=H)XhY?+9!&dmZJ`0KTUqy7)($^F_(bzLk+ahB0jl%9`uD{{=R+(Po8@0M**=VVa&epg|WR^X45b%A<KxyEHeCq=B3G39$m8"
    b"KIZ~V>6?QVcUVZc!dbz0^B|iQd(+vDPsb^Ai3S?}(=A(4L&4e6U^Q0^`!`OdZq@7ZL%p=-iyr(U16Yi<GA%-H#W<^KABa<CRJ<Sw"
    b"U=m>CbN)&-HP~IC!p^?qSzHD3Fsk%%wD`MDxsQyP>XvJAs&|OjCyPSqNz1~alDl}>-qhAVUdSK!V;&&rnT<iz&O+XgnWR}yR=sk%"
    b">Jq{G2j&rT|HgyRr#&3A$mO%~qg@7UyDzS4yOG7^Hi!~BwLs1Em+r5h@=3(Aj{{PF;s}V#aO8ua=yv8RaN`SyFj5%b;XHt1dBGmV"
    b"C42Fs`GFJmg)Nxy*ImZF4cxZ=*$01I4%yQqa34Ox=%jPAfsMb2RUEM1+|8l;Uq&B-AeiiKZ-Dp)FK#kKW4PQIb|mz-ecQh+0Xs@8"
    b"x}#;N*%s%bQ4oA#(1*6F?-gIn8OdjE4&&f(&b5GI;(yj0aNP;c{`ZAZ{Kv8720yucTQofMPBjAdNF88{?t0=dhGCdvvq7)=LD-b^"
    b"Hf!q)JzOzI6PARP{2X7jI95PicH!ZTjBcq9I^MybYn_)T&h8xE-frB{_Hr8QfX(eFd)6%;$v0DJ?-|Et?B^kTzoz5Ic>469ybSZ-"
    b">*aW4$9Omol~2|RugNg~vFIql!JUfFPf~**ZbwU+BK1r*0Xt4*?WYH>Z5;BMCV;z}JLU7S>T||JcvE*|6FB$6R;@U&u@sq=UrE88"
    b"l{j~L8J*e)V7P4JqT8O?k#iTU`?H~jd%m(7DMA6%v~I=Lc4<cE#+=-L!pVEX%Nh8gM-wa}kB@BI$iK$-aNvws_Mwsgh;l~G;aQIr"
    b"(A?Np&8*o2!A`IL3W&05*@?;N=}oOu+;d8%dPJ!<AZXf8(TC__x;maOoM;5V!{R0?)tS@t_qhKI2*K}N!#<|gQNRiTk<L|*jOv*s"
    b"CW|bn<p+Z#_l}J@Tl1QiA5A_a%QVY4-A2hrbbu7#*4Ubs=hoSOhB$Hqoh04rj^J<7CB)0B$L<;ihC?RNV<rK2+t9?dTKjNgvZ7%Y"
    b"A2q;Fxqe?>#Arw+vq9*&Yg<fNsY0TM@lbl@%N6fY?et0>qh^L1T1~H!dwsEnGxHAj61MQ&xmLlWz&rMEsWkxOv@inG*yiW_J4j^i"
    b"L&z~zx0#iRINCfV<uq<b9fzF#9zbnjJRzr|Nn0ZM-^Ia$%}oFgienE{K;%!>-<7V>UsW@E6&oBGZa0pKtYDaWiES4^Yzv*ZwB#%q"
    b"A`u!gFcj6Zhimraj+{-x3J<<c7_~3>LaO9Amx~vyhPjOYF^yLvh);mEQRG0Rn!e(uar1ZupCX4v5=%$35i$O?R0u@7Rt*J9{Nq7M"
    b"C1KHJ`@+8*wH%fAe{&+knOGOKx49r-sMz6NM8cTiHMX5e34E-F1PhPWHpxPz{;r28Fh`t!m-v-(N?{RF*<lPK8p?^n>&3w8wfW!-"
    b"U}D$l`}}=kHgP3VAA+oUYk-S@EW()qdE@YxI#{6^OcL0TjRVVUUL_Z*t48mZ(<3EJmw#Nc1vV3>J%eyxY&xIkO>=+7RqcRLV;?t@"
    b"wYdhkx}%NWyz5&+o?}p0<7*6~!V#N|naY^Ow>oa;^lUpoz8&o%2{tS$x=nAoA^|uwQKEm1Ph-XCkB@<+V&>T9D=NnW;@JYc;4C8w"
    b"E%fcLVfb1tuPe&1|GLgaLpo5uGs}fH9;T*Cv?ntyWuDS4N?6R^5Ld=l^v)EeKSxyzX9$&?76zAeb<=j(bhHndjcY}ICJ$vFW=y5d"
    b"%q2~N*clpZG|{Mmxm`=#SLVN?c!LqJcsdm%a)ytk1D*aR9+(u_j`i5fQT^4na6sYwA{X34Tm4XN(#_;f{@Y*N{R@gWfQeCy!M?>1"
    b"p|A=qLk)dAC0y^BHO$dgzNMkzvR>D(S-$y`YdU1|5iQep`WA@Mb@Zz_Ue7?0FZ4d_GlKc>5#{|Vl<6D1nlVhAfhx5aqK`af?VXt?"
    b"XD31tM9fG4Q1&LsK*|KPNVWG#efHbOP}xM#G3?5|Ix0HT{n~CM)J0>22^gd>ev2k~?K<c0Xr#$qoSXj&R6RnrrB3|W`kDsxdTuSh"
    b"PB#MNY<MfDUiuz6KN>{t$2+LMj&L09w!h&(CcTNwuBM{z2l6x_)IaXa%EMzvMBytS9Ty~4W5DwT_Q`;6lr==Fr$j#58AuD{=O_6G"
    b"W!A)p3{)+2agXXl_IMmKQ~4113=%g4EuLLbE5lwpJ2e`k2pm8OCm<jcL7Vsvg4I>TLLJPV00AoXv0nbkS&Y@B3ow)K6deU|*lk~Q"
    b"MTp^eDoO)801LL75KSWKo})4iLuN+uMdQ_&QcVmy3F~gwl(>L}(_@X3<kja0L(MxLPktMQk>jS2;VV;3yJ!B<XX5rxgk}ZjEUSR;"
    b"<SpE(WKB*=-m(Yp4U$T>!Y@To#j!!<d=(K-uMIXGESYGMKJI@25qeE5pj||`>ts)iWe!!}Kr4!vs)A*6bjdT4I;=ZQA!A_ah{5N0"
    b"Q*N-2)+#79pb*aSt^?-BYp;ED#>iS3L>^<X?y$3weMFbT7hy-KF0?;csV}rixhQV-;C^5kitE0lv2~pHzy-BI5ruF|Gabb<rh+c^"
    b"bW=(Lt;RfifQj55&0t5_EF&SNytz{8i2toKIl$%xVadCkM-iI{@c_%VEtLibRPNt?^6Wt>p0^^bNTqtM{j^-bsE_`}LSCN(7ewzF"
    b"U=;>T%Eph1<I)5FfzS|@F<=I!rnq`Og(6zBi@!xiKQ$rss628cKqQgE`46b;eCsnzNmK)MyrBj>EMu@fkx~N}1v;nS*$vZTccLcK"
    b";vxf5>JAZEO$K?M!#I)n=mDw;NA0?vIpa6H)y|w0PI3@&i0Pd>r;VPxH-L;Gv`Ahuk7QM~6&dLj#_9*!YCu?T3Wm}dX3z<TA}cDV"
    b"b}A!N#$@<bH(v>}jX?Cwh~~ekU8;>pE_s;QK3=uz8F+(t>LamujveRyjVuHH7z_y}@`SZX_JhT`5V(D!Pj9-x?{q<SvFz<SQM_T>"
    b"^^2aT;!YPRPMhmF=xwQ)!%!|H!XTR#8+(6(qtc+KE}#@!KIzh^K|vn~cER{c?=gUU9E9(PL53emD2DhBZCX&@)oT4YQP4dbLFGW{"
    b"z7|&pp3hweKQR$;Y0z@Osc2E;_}gUsg116@3JB~<U{%$ZvM?k~^u2z`wnxC#HU02~ET#lMMEw@S95CbPw$;w;jQ7^oP}#yWwQA)!"
    b"#F22{a@eHBNYizquHvaw8eZGmG$v!-5y#0e_9@kwPHG|)F=>Aar0dOwA&-;HVw(XscjJ`IztUS4njqC~^{Nd+q{7$Lzb%(%SQfDN"
    b"yXKYTixJDWVc)Pb8+VR*M?eI~QH=`2)sCEtBG=!s|B93A_jqV+46K&eOOK~RvXtF!H3f-UAH5>c4j?02+7Ii-+qzs&bm?e7(Vd8W"
    b"YFl@0wdP2IBPbHiQ=Sw#P{1{K4Q@#t9VugWxO3NEU@fJ-EwAk8yY9$tbUap*3^+poXjXG*D;e^B`Lh$F?NLdP1#EgRZ-r03vX``K"
    b"h7wky>jNuVHJMB>&_$l&%+2LWQF&fu1>T|gSIa!qlIT|)XW7-GGeXo-$?CXWlRr-LMHAXyf>q8DaeM`Van44R?t+26S&kNlYArDt"
    b"uKB$lQCey2`>;Qv63k6Sk4?0{VXCEIRib2KXwkRZW-@jb6{Oz58qAg=wDHy^JAyHQ(G6e0?TgqPD#MQ+u<g6DYpXY~>?H5<h;ime"
    b"5H`?AT2<OW`qT|7kgP+xYePQ9>a->hcr?R;#x1AuU*!tR6wyW~U%@fTP5<QzrYaA*TIK{7jh1ar_g)A6aeX9PcEA>3^Km?P5DU0g"
    b"-C>9?cNX6-7jL;l9y2Mb)l%+cMgz$57zJU;#K(hB_+7rw1dK`A934FE(@;b@-Thfi52!*7<7-H?QoA3=idp=;zmt;7vj99E6llab"
    b"9gEW2-eP9rN=u*ZfL$VONpxHWu2ZexU-(=YOs(a!nS>>O>1Gp;bg5U)Rz8?|W+`hv@B#l;ygHBr)uwWGT~U`b31x|p;%Z8C#d0;8"
    b"sggR!RsTG6x@jy23Wt&;0WFTy`;qkHWeaN&lPnN%A>==Jc$(ZCI!o;&b$f3hl)0JAZMx?mVhL<jYtcEp#u{SzwZs+R+6emfsqN7e"
    b"AdQyfZm&ckdqia~mgfsB&uzUn7@?-ZK$Ns7y5qDb^9lcKf0bNEW&FFo?{J}+ZPA^%BKJm}SLAW7PeIb-8sX60H|)<>bhHJ-H10g8"
    b"X~v^`p|KE|1x#3~Q|g#mLjj_RvJ9CF4Gi^1ugIDo=6^ZT6}?Bq6Czv3wqct`_O%=kwA)T~kN=WFt@kv)Z|C|=ISQx(#~nZlp9f<9"
    b"B!}HB@mcu&s;s~&@V==lWm1(t76e`KMn^*d{CKTFdo84twd}r^cYLh8w`Lgl56G$3-0?e>-Aj?I#_S2!SfjTH4d*F&z>(8kc{anN"
    b"#l*xubVDy3Xf3J?*=V*lw8p6zeM2wD%>6iWG3;~DDTkpFrVLc$&qwWl!j<s&o0W`U#g&6?@j{WMu9pN{D6)+C>JA*(hlklThG&78"
    b"9dRW`Lscr|5Kbkesa-JjKc++C^G@y_kBrfoE`SbJBk6fsK|lafdu%j{*#ctI%os!weo@DsgTT0t-hK#R%uMwdThVPmhzD;`gG{H*"
    b"M;qQM0t7Lt5B?}u@@{??N3x#dXRgZGma|WBevz#214FAFTN~H49;@V~MOsNr-+7Mf6xz3N`_piws|um=Jia5*c@oBwUuj=@kIdi@"
    b"_28SM1+|r^h=P}Ry-~NE6>pemuv+*-Cve1nangZM%Tl-7&_aVmZ`G)+@f#d)z!c0agnppf(T2tlZ>fJ((+p5s2{}!A-Dwb)!Ktu<"
    b"b$5AYayuU1H_H?*Df8Ub>=z#F!GtRMgom!%11+ia0cb+mcm(jR3PpC>FsW>K26)yQfO)YOBPhkGRi<wX^WX!s;{|DLk918ldGRfx"
    b"WUhhR?>hZy4f}ZkPk)vke#boOj@>jo<xU!Q#~Wj@{M5*)D5($(X=6Ou*61S4u4F0SXUVg#A=JfrFgP+Dw0N;uw{qG%9%-{a+{$hx"
    b"N@7vV<PR`uN)hXnBebuObI#NM{)>9>F!6=On)X8U(C-;)?sM?<h?q>N0dC_?4}X)lHyMg=R!Yy<81>9v&JzTZguhYzP!1F5vzOj("
    b"e!Gxnbx6pjxOF>_I}Mz1RJu`*mzY?9K<r7fUS}XW<Z(r&rQS@3N^qd~2IWPanCYl?!K?j|AtglDFM;c^7f@I9`GUl%rqU6HYF9Kz"
    b"AlmxE9jIMBS#mpqSeY!3_^fu8mu%PtcmdYkJDS>cJGT}SLgn!qkS~u&%pj?_x>>|Iq%{SznuhdkM2cBpM%S}`!>9D=VPyJRNg<H9"
    b"O%)2i1RQZi!l--wC5u~^;aD2y3|a<Wd)yDxVt(_|)F%o8@KI|2TjNX>7XUnz;O**=@SfHk=Ez5igdq!Q(y~kYD^=-=c5-Hk9H3st"
    b"_H?R<?k%b>%osVx#-L$295Qth_-?=dl`;1NOXX=Iv%<48M}#DWEGQkTd98eU45)z}G_g{x;}OKB3FN4Yo}S6)GO>_F{b1uCn)LQx"
    b"gl+e&Maz&3u*n$NF2}6wiPh|le$@19!szrwFXkW_2|kO7tLoGS*~hlmbCnsh2Jji8`bp2sF{eI_HD2<X)Z}KikR(o^uWs}-zCdI+"
    b"ag2w)OsOsR5;LX;CfuJeRL=f$c!oe<Z>Z4RFM8Ie0eFG|96O)_VnmT7jP%zRCs4SDPLGV&VFW_#>#u?p=F$7<|4Y&h@}A)Jo_Sw)"
    b"#$MZA@D59)jF4KvO|;%mP0l7r&)ElKoQmQWZ<v~mUAmrNR%ZlDbUFqKS4LzZ3(f+$x28iA2yWQSuX38;0J#sEZDhW6Q+rpRQKr#v"
    b"bSG?({$r8hIbH^KK%-;c%4Zhj5qU71SmXWBe0UMRN))p%+%*qtZugX$hi-23ex*hL`d)x;r{`4>q~Ok11jq$D-DC+=8Us@=f^r0R"
    b"tB*^nYINuPVvW?*KC~n^knoO{fF!=Ce(NVW<rw<|N~9DbERFA{v(*f_?OhLM)jy*9L!(TnoerNkw8l*Z!gXw9`Gihv0OwowW-!=h"
    b"$fYy<0)c7rK)BdKoTuv@L(YxU#)lYF=zt(CV_axHW9#)fF@xRpu!Ml+l7h7e-Et!Bh%|`Q-~9$n42;Lxg|Q~%9V)GK{6Y(|J7SVW"
    b"ShK<lZ}!dpUIKoDUgpD9Z|Ep|e4|V6N9H#sc20&@v)xmOCKDGW=s(G2c`^Kt;?dRgBk_Z$d3aY+LBwYN!NGuD@Lhj=)(lC6F#=5D"
    b";zMw@uEjC<AjJ6vN^ad^YLbh8oFk#Pj7`XMvKo##)tqEa6R$E8=YkNII3ImnBmpgze4p}TYPxbsxPRu9Z#f~*YzMQQ8m^4ZL!Tpz"
    b")NSh7J&bPZERRs|z58br;pC=gAq9RtLZzQgzf4Kci)6hQ>YUxRO>H?fu6u(w8TmjLq81K-4WG%GJK~zzg&8O31hB4h1Niv>$72Z)"
    b"m$z=MWyV(>W#~r?S|^m_5E=-qZCc<&b+^r~Y=P)TwdSYCicS{o7!e5SbMd*MPM$h$^;sUcA3jU5YKGLeA=j~;ERPOvFUo5Qjl>R6"
    b"5|EIR!*Q+dQ4<+C&5$cWL{_dsGM!~@P20XHb(E%2u<^fL`iK(7nqQ+y#9S~3DF}v$FA|jBiIv|It_xz53}>vK9GZF=KFoF<GVa6U"
    b"7MaA1qaLU?ISe!0gFjNCz|c5ni*c@SB~$R*+77TiCvIwa`pBPQP46&FZW@wG9@`*5;1LA0(1Dy*7LORKN5?;D89{ijv3z!taPvus"
    b"PB^$BJ}Eq%K9+bd+aN<DO1@;H6~b%vefPLxciNOQGh=PnKfvqd3TGdL>=h>qB8|Z^!dSliKD(xRE`B`C_r2{?_OBW|8#eHaPsRxY"
    b"Iwf<Z8i~o(cbF;9!#<X-S+PnKoi8%@6`#e8hZgJM3;RzK6$HAJc)!JStq^%;Y?(x%=t40~x__~dc%J=J982}aY~{6Ex%AlW*vd6L"
    b"!3@-IoR3QfH^$87InhwyZY@K>(yz^wt#Z5AW!#41FskOZL&39qId^+O0N*&0G3us8Ajk;iUOo<dD=HQQ<x?U=BE1@9(2YrT&O9{b"
    b"v4+^41q)uTBvsa=UM;tCN{%Lp2h+F)``JJrvrMs9E@7K)YdeA{&JTpBGK<?*m>^N?k$~3%mw`OXl-b*rWLzE3_^MRdr?#F7ydb(@"
    b"ywgt>8kh_8lK#)7@)wjhOp#e1s$r1E;p8Lx(hs<acx%xPF~ID8_+%-_#J016R9*SXxCu*5h3*7;piGAP7I1>1LFn2V%SmoA_8Uln"
    b"SxJ>YRJIlkc7saZhD<}h{^Z}{JVx*dA5JmaJy?c01;4>`70DTP+Ndo3EgBY9AcnL`N3o&RW^<Wa0g0T`GL%S_!nkK}GINt1xD+%F"
    b"r}sDmZ?(veX`k|jp20o=6kfz@nmQrpW6=@Mdg1=ODZ(W}u7rd{QS865wn!F>LbrS;Zp~Tn)&7l`a91&N_VzoUHksG~EbEMCpsC=<"
    b"pp0np7X4<~ToZq_UKmiLT$_X=SaRAQOR-SmbyuUg%1X0xkHw|<{qV#`T)F?8w6)bOkI2WSS4Aql$)0_Lv7Zc5S5QJ55g?Pwb1;Nh"
    b"FWs{qf1s!4n!bjB3n+*K5@*z&s_8Mc5B~O5+2>4EK&P&Rs6G2(uPsQPW1ajA<S23^Nvb4t6MurjoDa}y9o=-sI(2=7jfPEMCfCz@"
    b"9Qr-BJ<*@xoA>JD93CYAzmhP~t-%y0)z0V?WoY}gMDn<$u9~nrU?lVGY&!0zuZa|!4=o0~x}m#!Z?mI(1xa@aI8<ha-6l-^x$gh3"
    b"$L9NqC*f(!cXwYiEc9aZf*s;bGCY|mps}5O@_N7`T28WtI^$!xVfOj!N_}M|4gx`Q6hp5x$$!{I$LeTfvNN?;dhss(cD0NC8U39I"
    b"_ioF^ni-trSK803bGhXoKH3c*wm|twn00CABPpEe_6FsPcyXjo{*TgjB4NnbBicw(i8PhL9`|Y<rV>Sz95hG=OLYauK{OTPMYaRs"
    b"#_$rc8i!jee0nh#_$c4YCEq1Si}N)&22na)owx{TSf<c9g+74$gFNe#Htr+Vkx%VQeTmpM_8={%eUXvotj1UcY)`}b{>SE>A4ja`"
    b"tQoMNDoB9{XD*OEIdCm$7ue)U<#>yNb=8xrbAT$8+M3YxgkTE|sJq0@ja?58W*Yiu#+dQm2{o559hCEp7Tce`rP|%3t|kXq+#IRF"
    b"1ws)2fRgH<i-(O?0h{P$tC|oUm?ON&v+K?q#5gT^2NYdbQo}Ba9w}w8N~TfvafzJElHPb*z%afOOm%Y<GpO{oaj`J&<(l{E<xNde"
    b"5<I@N0r%-VzL4x08qk$$?udl`mvQkzZpIvisA?<XA0di)7R<rC-m;<lRH8nIHyBUUPPa6G`kywBj&Tb3^hkwT{$620kfxh<dL1VJ"
    b"yV}{$?$B!${rL{*IsD*UrMM|j2HG12zCJOw9b>f&9Ag>beUXrBPKKtSUg{Rt2nI3)*S+dF;_Q;6%4?z4Bf!>*k$a_WZS}nex_K8E"
    b"H$sE_{aZ{$6RbAcin#OA7ypg^r<mvV>Py7FFwF*`@&lv$bj(`aJuhS~_rX<9NTkCynXsMMZl*4-p%r_EA|>EV?Yh1h-AL7(s}PB3"
    b"If99TJezL@i29<P+aTb%1&~tif^-D+&3HkIA5jXdivW6o(Kr$G45ebd`lHiHo4s*8#qo+sYv%Z+C6$%e;(9z0QTfA_yT2GCi%?k<"
    b"#ECBITdTeO4xkh!(Kyz$$7G$3JAxcwB<zVJA;V+?`c#>F>1DLe=KbMDSFwLMwHnks9~7fP0ps;>q%B0T4JlW-vTi-@qBjWrO?jYQ"
    b"o)1982a@hM@=gQ&iQHEgU{+84^&DQP$rF3y^y%D7G>kU|mW(^&IS)1+=pOuMn|RD2b=mrNnZdzzoj~>YdFZO~1@tGP`I^`A#v((S"
    b"#$N~|{fSNGe?ye79|2D<K(eHI+G`=&_KX>4hg+XGsXLeg>in3Mb8X?=q!Dcgjg!j$FPdHXZM_kGJog|GeVHB4T6XEap1`6n!ded!"
    b"o!Fw@dVve_+8maP6^#V5j2UZ7fr#ELK&l^sYjD7VG{aE~zD4=<S}6XKsji9;d}yrBJ^SM24PW?91Gn8v)8fw$=3?+0vzktY*P>A{"
    b"sfW*gl#E(N2;J=4*j*(*D0-$A-lCq?XM|xFIds@_@nNIcU7XrwZ|U7Fz0meP9e~xtDJa9pDwP0+(U^X(yB1eRX}x605__?&3TiQP"
    b"HX)DW0h8)jYCpar!<;{cjc630rH!UQ1ZQA+kY*ev%8L)ydY=1c&s32JM-#8q6+JDO=aYMU$7jG-ywVF+xLsWo-VCUy7U@#ndb6+u"
    b"P1vKLB&(0|_<FUbRqC-n{B!}>%$J*-70X@72=1TP3<`=DRdLQ!qD+bBY$g(QOnb7|+Z0%Pp7CFw{k^j}+`D}QQEyK?<R(C+Yud7O"
    b"y;)x^YON-j|9VsMcrIdJwml|*plJc4+_^m3{1$*K0#;QW>$FH;(A-;#VhAqRh+DT}P(WMVpNsh8ID^cHNz0fFbDo@z(n$TbKWUwX"
    b"AlG#@_vdf;m9BF;K4&<uZ0<~o(+4-KcZzIcu#=*f-^B&<X3I2sR;-u2rY;6)Au`3$qT5w#BH^?Sg|H5sA6=G01<Q|wDf68l8NCN>"
    b"Z$X^mgm%LWC{siaAfTAaiXic^dz2Ewesi<`y-<rVI90zH;6Ui@9hNlU-5TYiRNipykhj;UoWrJz#ap;HunELOaNKgv+>ZdZ4khQ6"
    b"Ao~`}aFXsYGx;5zVq`aLBJ+c{cKmRNMwgFJ426jdJ#75hA_}jBoxdfeoaF5sLZPD+L@w`Woi$>u!iC|6A?@mu&C&)POm)qLD}9_6"
    b"#5m`R0?iAZ!+qx{qg3EF1&7)gy`Y68o>*quFxoEeuDtjPJ|PyXS0mXoxd$eiCI6>Dj!`a^ENZ1AT)tk}h>ywaF=aUBA^kTX3!{%W"
    b"VDC6SrLu&69xVMg0AzsIjzvqrs~2GXC`IeB=bYN%3NBIkTXft<qXHQdwDJ$2s2R8Xn#ly!_s<n$?I$ZH(V6wHl=jpZiE}U)8E9^&"
    b"iHPxo>b1cly^`6*9pV!3vv6~F-hTKwzJQs_`eD^D$*@@?GDoQq!A8UqFug}D!1CCAwKel=<*WzJ?2wQelrcj{D&7XN6|V14+R1im"
    b"VyE|N__~r)5<ijud6sBqyo9sjvA8rS{k6mUX(1s#;<2>45FjevAH)y1e!ozBnLq}Np~bc@9-R27BKJ(;B-w@o6>&LG1q_cF+J=Aw"
    b"@n11K`j!^}8JuhuodI?hnI1#JXJS5M$NYTX_%MPe)4<?I){0a1aewBy(NN<o*6H?%pnQG%#Z}AMW{V%;mPzWw3dw_~tEw_rCTx!>"
    b"#~e-3k42>O5Pl`4EdF%fKZLYV-a($TF6Xs-ZU<b)a3*N9D?~Lh{T+*{*W;46^8C#Y6r5X_!OP&{u1eo2*`?}-sW9PpTJL4Fqw|xd"
    b"3NiYJ=l1i>Ily((x4THR<6cM)m{~y0WR52wHQhq7;j)!X0A=?#XLW6-Ee{F}A2E{|NzvGR-%Z4<I(F`VjPqAJMi6i(*&oAd9_HT4"
    b"s1~D>BY%&NdmXBc=Eq-!a4B);UhJN)&oyXKxnv!K0yKe6)_UFHmy7jhJ$T9ah>J>lMQsfd5^0cdkf86vQ5#L~#*?dPckD|K@n4OD"
    b"OTV{pN{iYvW%0UtSFupG3?qogxCp4WA*D_WGEo2?vMfwwQdD|8%<@8Aokz_q94;Cw5o&eqxgnlA=EeiMUb4^~=1Q|8XtUO5&Q5rd"
    b"jF*USc{G#EeXYx}@H%YAX|<RTTs6CTAVfGf;U^y#h8mh~B$_P)eq)YM)Bgyd=~|RuPIs+1dmy0~`gzYk1br16mSS7=AizInG(L=D"
    b"wk%_Pb+>;*Ky{pr8DlM+TRm?xN*7b}r_0ziFcx>QS?6nDebaJ<C0$PVAQB|8Bku+ZI*OUiv28IM$-wsgo<h6}6z48|^t<TO6p@&$"
    b"Ne_R6MktffMhcdE8HNA{BhCeOcgR_o>#yr)F}53_^+8^;pnQl|DBUTDK`74^5(64Ee<(vt=$5%Su;r?g33xR+91;!G<LINVugOvi"
    b"+{B7&a73Vd8H{1J(qL4lco2ZlGxGI;?s7>HU#=NFAoFg8(x@=o6dnNmIZPww+LRk5A?FOf8GqrZH1A9|v6Ijy{QR&ocJTJ_2y`T>"
    b"6PJZjY(#=^)<VX**#I_E>i?{Mu(DsLRn$Qj3363lb8~rAV9w6yBGbJ#F%2fZwLi3X-l{%-TtV%jPha)B4G!wD+nh7SZ@u{BO&!W~"
    b"?Mic!#2l}9o(22AWH)<%W$B*fvbS|VD*w7?JdU^Wl5l%~Uf&d(;@bekgl<*O`9tPo)Qoa{@Yg&Y3=q#^3e=;0Y%dBq6G#^|ed5Q4"
    b"lHBoVk(z+6NZB}hb<7K0!f-fA<j<RIy#%1(bd2MnP=2JZx(Cs#yOyuL;?P78==RdwivwSGt2Buw3$y$u53u#gT{zRvNIs@N|07$L"
    b"W4J?S*zF%e0q$dsGBD$>o%NhYodRI?hv=f`*A|c$P^7-JnVxWlX{SB4JgVl|&fY+8aHzVnXmRBk#$MDZV98>D7)U2uIh~C7{|zqS"
    b"Rs(u}<2n4wK=I^>r>0ExvM@N=I2~4N7SH$W7>CNqeuZh?DUG)hPrY_zTgC*wNgnAa@+$o*5NVvTT=(vIUhW{`A&1IMF~}AW5f(WM"
    b"tl4wcMHt2eo{?texEuJ8Uz_cK+g}MfzLRpN0lkDAYDY=_^&u7jWdALhk1u7+sjc#cNFjyg?DIZGBajgHa8GO-bv>H%Ru)(>$GB5w"
    b"RQ*%(RUrhjcFBQ?{-Tlw)&lzJOd@<aHZ6|#;bAjZ4&9>5a{W#?^J4PTxb8h|_DX6(x5h?+Sx(EU4V~;E#Q+I~wTx&EImnodAez&F"
    b"FQiU^AghR_D85ykUwzBb<LP6ScPR7+?XL_^+2s*j0dLB|Oyfo@hsjHw30`{P6&V0&#Zg%b7K~))cG2_~r0~;8eu4vhWm9K6M(HjR"
    b"yY^b#$#X*K&%bdZ6SK>(x;$#i#A@X}<gLV*IS#yo8<%?e=FC;4RSJf%SPU)^D~ww0P>004l_G650|6hOS(1GM<gEAYOB#i!M8Y4N"
    b"q!E%KUV!$@46b?1GphQn?_hb7hxkVKi1@}AWp6+{WT|xH0Q!~6$Ki2!!Fm(SDS$3|LPKYNwNo&dw`3Yk-K&l%SOL?UDz+_?_*{-5"
    b"s;cT8eaCK6(#nZCiJ)Ty^0!z2)hDrc56MbbeJUTw<GZfSSot5vzrJQ-%&|)>EEz-n%2_}bIh#40+d$yID?+POfY!B&F1P3LH_}9J"
    b"=*JXvccIBR@ZFe%OesJ?tPEC_Yqw5Kc5!B6&BDl|(DM^lNJp5r(J&_03#SMBc$R#jMa3Ytu&o#R`^LVEP0$>-lgurwkzH$QxxNE3"
    b"z>d*m@;PuPBmyP*gyg2&6A3Mgv@cXrjKQ(L!HY=p79l4rWxvDB*3x<a<((a;1iu-3=*bLMMEdfd)?BQ3__gw=m%g6f;MZzsp)Mae"
    b"UG&DHwHXOkI(!zs{D}MRbga{h+SFbWo(9@K^%%KkBTqEXO+$U1?-nnlM>vWi>l-j%p1N7zhfIa?WOcG+pn{ncvL9WT%1hBR{3c%S"
    b"*QZXd8W8=18V^T>%2}Od(4p<3W9g*`f~bsxWgb8`7V_+_pISq0)T3C;_2TrkhcU3JL0C#sDCqB2&d!@3+7WlU9No<WKF#av#nF8`"
    b"tZ``GW)JiFCa<{xlk_(>h0IM<By%E5lFF->SiO**iLg|@eV8FeZFnO^bMG71jB*9;*Ps+UOt3h%d8T2zGBMqzdXX$mJU#CXab~~b"
    b"I|`(j80;yzV^_Or?35{+(N6B|;IoW_5r3_Oq|8Q4yt<`+%scDS)9rXarqe;1!ny~aW-R}zx0H+LpsO*A9i#II=*xwL1lor|ViN5^"
    b"44~IgTHo~fFFLzVyJy2016CJV2KHNA^t3f9r+_(@65ctxK!i&9AY;M~*P$<1f(^=v(EpQdizm&cluB4RB<GNxHZkqXu@a_lS2k66"
    b"HVrGfPa%{!73AkutP>dw7kZ6LlH=yI7P&2HFdBj2#>n)6^yRUtyffV^!p*z_TPmsSUx-nhOxLn76&l=Hv3#&Dj4^XUKb+da*Glg+"
    b"Zo;`$W+ksjc}PPA5EO5MSM2~U<y8?I1eSHvKtM^IPo^$J8j6Brd@nKBQyrCq39ty#_m}7$5zMAF-W{NBeg<Ty)3;WRNzI=G74cJV"
    b"J2zKHavys#7`CZ|1p%J%ZWI5N2514{G-x>OV-b*t*HD%f*Q)useR@I1O9q48vj~b8y7g_;lNVjnc)4F6H%rRd71I56rJk<;ED`N9"
    b"eT?F)hsFLu>$bAb`t5|~3|_NvKo-njCm~VN(*hduoMzOd+WN=L?M!83ORnMuUZSDy3~CEHV4z!{%)LfkpZG<9Jt-t-M3P))-VvE="
    b"q5`Z6#Bs9ipqVFUh(EPfEF25J?2|>6L-Y%BRxd0gUnp3ossC?CHa_n*hkWWM#%B~bCdu)#Yddk&mD-ol#Q>tfsE-Rl?E7oJ%_ULT"
    b")|xo-3=Lz6Eq$<W-}t51Rs*Cv7U#|qh^)lkyWLkyLF)iaduiotA4e+$#SD<3%8}o`!aSrRV@bfJy%Lz$(hHP@73xmT_#gJ8xHMmW"
    b"wnlMXRG&wH44Wig4)CiI8TJJI7fmcRu`dA-Lgi9XMQ7@OvV2pp`nVb0&FFcT;iZX^n;_{Ty@_^+lO7{wQL($rh-a$qFtJ>fy02o#"
    b"%Npc(wsGytC&t)J?Z~Y%Xhr?hN9LH4vT3p{Witn>zO)?laR9yI@3b3wBgnYpN0y$szOS4e`{`+_VZS=czfu81X20S-98_GLWy+^{"
    b"c1nLTWQVsxz!kFdDI5Rr%TKMa8a?5}vKK!{!U%IU&H9U^065h^j-;~2a=)oUIUZ=)@$DBX*=UFo?)3oJwaRD(!7*+~0{I|A7jMCd"
    b"Qo4;2VRGT-mzN)-csKqg2;dgn>N{Yi626$K)M&nBRRo@u(yFO;bmIpBfNfDd;=^cTBV<`<izxOtNLoF_R5MBtO?=#IYKJdI2lt*?"
    b"qdu%BG4sho@crrt%ZWY=do9U1@!CK6&trPs)1IEG(|xMJ>kYyI1l$!kvM0jOPb-%uquK~G2drp$9yPJSIvSTxGVP6Wv(0-ft^nV?"
    b"0z#IToM9IwPufd(dC7OJxbg7kma46;KxG7VRN&ISAG<&4;?08?RBtC+4=EO&S{@4oBDAtao^k_UO^3E<LItJbq<Q5Jfk3%+f-wJH"
    b"jnG#~GWZVPqwY9QdMLzi!D?!Y*OWt|?SW$Zy9{#~{@_t++K>XGc{f#-1uVU^(V2S#49ya&d?&eED+N3T=n!aY;$3W($`AB^avwzn"
    b"Wnq{4Y}W`fA4aa9G2Ee64IEKj#BsbdpC|Xuva~rq$bz~a;>Tg`#!R+YivjWk!(ooi|HECt<FhRqBGXUuDcsH70JG79ZE9j$V2-fn"
    b">hO*0BMu~O($fs1#}VKhJ2Dsn{>tvfp8Xeeo7T?hvhlJG{_9(gcbT3clL=~#(ukWLXO)J{@oW^sZ!t)oz}$tGE+0@?F|~v7;Pto-"
    b"8GdG$jqyMK<4{0U+Y2py{LTRO;6kctVCBMy-vNexS!^VUQ9qbE0f&rHB+1<&sQe;rw4wIs!y&**$kBmtz%eT&&sUeY#6sr$8Z!Sf"
    b"cwdd8*^_w%Jq6N55~J-{ylExguIU2O`Ne7KHo#H(47whC<j;M>!OZkpX1)$6vo8XN{x5pSK=}w-CRz!LJJ9XmVkE1~(2S@)KV;!$"
    b"?4FM_?m<p-36)6eh3O?JFrtKa!gp*PH^+9i1Fa<19Pq8rjW55CvSovsR;poD1?8My<-)DRrzNUd5X{8N{!f|hx7EXO8YFW83U4T|"
    b"HH(GaDV@r=Db=S$5{`nR#eUa;DRhJ^sdQ3)lq2a{f|m3dGl@bLtiDC=t}sqZ?yfC#Ah}?g%LXcjdbB8co6v{_rRega=f=UHkvBFY"
    b"Gp8vqk8V5Zl$&357D_~ORkb`GE$RBmmn1FW$qvp|zZy~}U!-OuNdPT^?$f9#lof3jZ6sIpqNed0Bx%A5c5hEd6m<}~{GD>uqZ`Wm"
    b"u5yA^wrMjH%t}H2?3@rFT&(3$>N)K935-+NYX16X{_O`n?o*DgOi>_1cE{kvINB#ZE@eu7eO65L5T$0o(C>u(DXIv{2JUE>?RpP+"
    b"mL9Ype<I|PgvJ5zBuZd4^y;GAhr6@ng|nTmf^*}lceL4t=$2>2y!7|EhLv}lyC$Ve5n)*0=<})7t&xtZvz=0yeIj+ro4}XHkfbKP"
    b"D3D>-f$KzFu^bMB$_Yw4ajNU(zz|;P6-kT9-8BJ-$?jzYXN={Ao;NT>xydW^V{?O^zvnD{ynT~iOxock+xue#ghlfg0+*gP(BZk9"
    b"C)Kd03$3@6stkdxDr{;XmtPwNdZ}z3o3>SRS(tv{i#|WG;>0Xkjje+*nHqt76uO@T1olj)jGC|8urzDCK>yIq<oZ3|ZO}=6UO9@F"
    b"P-d1^7iOv(su6AI0HHL{(PQ1;!czw4C#78hZBAQVG=_g|&)Q<FfRLHylo)mj=&?jTj(Ev+A80kc&ox)FWJsBD?eqt_=*&z^z_rd}"
    b"T(ap!)sA2^jr}E&YR3xhm-OLJBhSR=rC4**=JA$;2NYakhXq(3ebig!+UPdhU$ilFuA|C=JX}a1DQMe7<H!D872vWcfA20assYn_"
    b"gy3oLBR+TZmO4^~Y|RrJS~Z@4o}+;@h{7oco;~RQ*3zq;L5-}+V|u0BukHilh+#nN1hb%q{bBk{8SYZAUW^;*UixX?9wfJ<r9k|X"
    b"t1W5ap7Y-4rK7R}m&ZgIV-Uuw9wnuY0k;clM11=VZ+pPB<(POh3hfVK$bI52a%Z!fhy@+Y4s~)$wd5nE{wJfMPXFT)prOU9tF75>"
    b"`?!Af_~CJS_XmFvgk`eM(MZb0nE?}<#d&)!sFn}_ZePAvoAt3(^Z{tID5`u4k*^h!K1vW$I<BwzyqR$emw+J+tiwiPCKVq!NVs?C"
    b"0m+vw2He0QMk-(h&;vQfgvZp<p%udl@Ayjrc~Hpo{--}gEH6k67MGD33OLn=R0s0}CppVb<FZ25EL2nOqOS3K^?=2e5E!Z9tO4Go"
    b"Ba-1e?_<q95l~kJxraVnmYCB!Caran;P<#93x!M@$V|J7=l|#qAOtEM0uFjqgF?iBSl4)9L7WEUp%lJ@pP@<bIXyqq$b>6DO!|n)"
    b"ndrv)dJr!s1xI46s0c$J&%AB|zV#TMt5?k>QV0$OVDFj@9>o5D=bqvuvqiK+e2daL9LqfBR&WwtMX1Nv=D~an1Kxp--OhDiMe)Kn"
    b"QlBQV_1QVQE%!ZS+R6`T3?svbN&;0OQsv7|Ap=Pt_+|#~{6~IV3p-|n_#BG}lrWF*U(r{FP@HxMK$8v>C3OUraSxW+0RwyH-a=OO"
    b"8c^eDx`wl_UJzK?pDMZ06}{*#PspTw767m$kFG~Miql0Je>w)GgE?^v+ViZ08(i|?j<EuGTqm)nnm7uQy^u3MV$~A8Cw_}Y_Uw%!"
    b")v{|gfS&9((?#jazTJLJ(2yN<AGrUBQ_${;qpVV3QN)4Ql)Li0)EMg~Cr}agV)Z<`Yw`SZp~)1;<iH81UKkw`6|jCV0M(uVH4Bp9"
    b"+tg5KS2?)3Y-^<aBB-TQcv2trrfG6zqKmO|S3oZ_Z<q*-xeFX%b?$w_Ke2@v)lBT^S>P>O?L#Lp)r)-7LE|2?k?5na5+-#k0stnJ"
    b"Kq7P0UeGr<n9Y#47%`9`F`xs!WqHf+_Jct;{*Gj6WGkv;$e!y=D!AxIx*-3x-&pj1@^133)s?msARN4zDUC9jnaD*)A<JY{_SYm7"
    b"@V?k?1Z_e;1A*;4g#+OAr*NY(B7-b2+Yk;JesEFqAE_ssZ?Y8&sN~AryQP8(j2Wg`<3fMKckePTPF;6TA2hkY({t12`7FfPGHyHw"
    b"86-u3k?><dMn|jB4KsWjp+T9Y9dqX+H)njWD$w~w*HJs#G^5diR>@myr*}A42;+90gEWwQTLWlaUsn}E$B#^@6%p<L|C8y+`SmES"
    b"3S6T%^qYeN{bQ1fL65SN(wrWc(uGXVrYte|P-{k)dzmFcR(pn(+K<$|P)>d$O-A;UZ|293fhlX&D0!Eb3CTHH-sS~G$2%Cp`o9<l"
    b")bQA5rV2WF@?##c*a(vcM(gz8qi68gn@s8I^78+djhvAWR?*R2H>BH9?<X@Xrv=6cOlGw8Q;i9mR|{iwajkQkm-v3fMwu@A;?iA2"
    b"^Ndi}hQ2jrJYPp4!)7L-dne7iC_VSnhwel03@+4UaxUpNmmzM1?aEv!UR3JQvwCFN<ht{X7?KcyZ(uYPSe?{uTxbK@*1vwl*@Xp!"
    b"aDmj~OrR8%C-!6P#Xj<RGu~)e+R-QXW(Xpk;NMAqrXQ1xUb#SiLF{<*(~&)ODb_I>Nm+gzo0LrU0V>@C$I)nJS+J?~qwl3^-7i$&"
    b"eyj1PI$};(?62xErPuDd{?}Mk!+0oN!+kEb7wEs$@z`06jy=$-o{L*>z|n=A^;8Ja#Vi_1@JQ7=Z51!mW22vJtQt!XqAJM?Xmi+G"
    b"!@FoqEmu@tkPZ=wk~-icrY`};S%4)!Db~Pv1oZ?<P-3Hc&MXE05I|EJb0an~_{5<=nV4(_-2WryJPB)5!f12D>nm46p1PZ^o4Dul"
    b"CTg%JC-?%<tj|<u@!MMHnM8I~l#sFCY);lINo{39J-PpN0Zj@`p7?z5k3=$Npnpy9v6&5iPyuWXCop@?<CZE&fay#v;f27onYSON"
    b"{_PTdyne<WM~*J}t%Nz01u8eKl(;r3DU`=NfGLl5oNJQ&g>n8cm3m#%{i#DC(6^<jN<QuXSosw&8ja|~L<>IXWx!gqu15lfc6$es"
    b"7Iuh_IkQi<Lwse#rCr*N7v&QUW&O8+2%`Z;Of~9m^>M=NAtg(_H~{wCf|uP3=-|9=L<Tx~weuWdQg<2qH;%1IJ{%)&GAqZ&C3zKq"
    b"RuQKJkAYRM#r^}BLxC1HQo8^-hqM3;CFVZ|ZCgie8Pg$_IBn}J|FR$d1(lkf+XhDs@BeyQjMX2^1<r$vf^wVMZMN8<eXXlC0T%#8"
    b"m!UECP{F2WRtfAf>_N;1&lTT><I#{fA(=0!;S2gTctIvF1#Y7R#s}K0Cn=pU2<a4#)l7%!DaeGO^9*%(Kv^0=h3ho|cRsy%7#JE`"
    b"oglSt>+&4mka8p0I$!;+euW_7IqGJt-R`tBbTSVoYr=gxaFeIQWzd5JKIB2)y7XI27l7}H;)0}XTt6nAe>((9)iKgasUPV)C}?zN"
    b"hbc=HeH7&B{HBnm0HpQcpV=F#x8m|la{3SI5dwHMZapphjK~l<bid~}%_#--BM0N4y2Db_O>gcfH*4b-Cq{%Hm<_^zS74R;{)7<k"
    b"T2ka++5Wf?wI}n+*AsIM+-uDJPF12ae+CosP7n{1YH$Hq7OL9-$>;^dWas?N*O5p*5qH^vLGqxissFGzzk0~it-ub!HcR)R=DLY`"
    b"bIznnC`cAg*aS$I0m8g9VGZPlF9esSR{XCb2Eql-tOFfye?(Bw|59P8eOb3w{>ZI`ee)J}fIL+y`5QCFB5LKnj3f5%|1Dk32>b|O"
    b"&hWcb1@hjmf%qdB`D1FijSJ`*YT>XcWx9Z|cqJ3gWo>5qty6k+&Qdl*j{aP`{LZ(#!mxC5pt81%WHi&65Rf^NiAs>{M5u<omMi*5"
    b"A@)f`>6wEE7VLpQ<Dw#!Cy2I0{CA9|l!3`o$FcY$yQd6neVdh@wP91VQwJVT&AY;q=@*na#3=446C1AcW2>?>(9y`Or;o-%I=|}V"
    b"jNVD<J78JcR7ivkAo3*&_xChCjYwC0Vvb*Y=F=MwWEMl?Aa(9CAG0YqT6?8ue&ukVmtP|IBkw9u59O8IcPc1kfpP=hD%BsDc=oPc"
    b"5s*facS2BRw-p}ew?b{yDim_K+2_c85>(PO<51*IOU`XSA--yHwqX8j<V+K93EOL;^G$~fk8Z?v67Sip93=99&NvfN>~hfy(GLUC"
    b";|y4Ec9?aa>RL!%(4tT`w)HcmHAU}~Cg*x_I^qm;jkt6p?*z0+Y}Z*KJuA1b-VzFQ&1doJ83uwobOA3Y&{oKlnWkZ8LhJYxIvA-d"
    b"aX+gTmxgKnNS7VVVS*)5J@ft<uEI~I4WBqqQS2nt(B|tJWu*zS+TKQg>;X$vvqiT7<4m|{okzuWUcW$AydkOJ=*>0vu}r6V%5bWp"
    b"q80g07z!hr$qvusYt3LxrcL0>YxvhA9R9&APou$0@N__%NxFSam#l|=OM{&pgmJV~4U=z!M31DionMINy^8@9=$Q{|gJCEe)?tA>"
    b"i`=B_OgSEk(AH$iiom>Ld3e0+f29@yQxJ0{>$C><R6Kh}?udMvzqWk0R1zqUjE|=GM6=mD^e9!FL5EHfYKU<PJEL95UwV|{^(3gB"
    b"ICnL4LySj~Ie8BrhL2bnq{5sg@%6?kaI^3vEdX4Nx>2C^T>k2<hV>kp1vWnHUWc}^dR<A&bkQ#mZ|Pj1sN<kT;+`DBQAg4*hM-#z"
    b"Z~j#juX6NE2sCT=2@&DN{owY)TwkE4Xf65<;sY$m-w}36A?#`Pz^=DkuHKU2^4H3P_ODI}>tUAwv(CICWp%4+X|~C(5iLZkZ|ZZ;"
    b"aMcy{ls?<ZI(;Hx0Q~?}+kT=v5)i}dR?ap4kWne%7Tglu8=lXTivpIIe^=kz^S$O432xREatwY@<{!G}Z6>4F8k*Ap-5tnT43Ag7"
    b"D~1Un6T;M0uyiU_XE5*vO;ssURhhC@K%r$-A8%;7KW69(&cp#b<tiuEMLT=@S6>R`pVE4AVO}A=f?;^lkMmWb0Z`uEwmwydbGaQB"
    b"s22=d*>Qu!d|v>8I!3}?gG9<WHATCK-0KCQJlq~UxGp?`TD<h^ae_HuZ$#iSpJ!3UDXk+?h)_)Uj>c^#l#+*m&-8jv^@eT)eW6U|"
    b"6KJWF)unr!b54{!uqjayCE9|O{iV+_QvOe^%hi)+`p%)UB!}UMXFED8fk(UpaksL(%^+<^{DMxfS@I-i0N{iiZ?}{9P1DL*vOwS8"
    b"Of9pQtSbvp=dHWIQacCU0IabYTkgn<UKIiY(Uew4b!r(0*(9o5V9P)~LF;7Z4`HLB7-2L)nFyH$Al~FEkIe9m3A!OYSnnIo3c7FY"
    b"qt-iZh>=wG#!V~*GSTT_CAoQhJ>$lMHAcoLQ7BfZhow*V2efXQq_}JOk&@YV`iTh8D|BMcOO#@FsrLXYc-WmoC*hX?MMLoEjUN#5"
    b"#@V)c!6Rzp`c&E%Qw-^{&1fcsCO<n5*irAm8#d+2Br-J(_}ThrhTXh*zyR0^YS8~%pEA3j=Kb0oTeFdYkKuZ<H!GC<HX4mTNI46W"
    b"Age75??)@cTT|g-jbc*Jd8EY{jiS6zt~}LO9UmmJZ!-#|>E|MQ!6sfy*<$mev)-y25}Jc?y_r>uahL?a+j06YWS7SYTGZSSa<($;"
    b"bPo}-jMs~Azcor$54wz4&^p?ORA)XsDEa}U&XcC085ekq4EuANrZ{7$%4gA2wI7leXwtpBWiwihbn4u-Aw_tjj~h+8H=ybKa~J|O"
    b"Stla3a$dU{4X%5lEoZ`^C=zZ4v*O)29OLVY!x8;vFSV`p%E`CT;@$lJ{i%J0J^vB(cdyy3Fr<O_M=UsE-Yzg&y}(3`QDjUz0%$er"
    b"!TKcYc3qrSRav&@rEHE}mmfo(LmJYXa{!gvju2#UYHxEgt&+6A;8+$HmFYtmROhx{)5ofYm#rHLD2fZdh!`$Vh=Dq$IM6@+`zOl3"
    b"e)E7tZN;&Emug!I>h`oZyZon(8&<BjWzSMibB!ClvoLr53u>Vc0Yh_g&lV$#YhyuiHAj?`gSX=MI^oYq)>-;ittstV2gG4}JP1)a"
    b"Vu`TjV~iU}Eq-A9m#;v`H7)uqP#hx+n@COw^nFZ6_R7KRw~P|^E-bVumh5mesYEgOy|h=}ai=&KM5wDRUTRi>-k)HotUn}bso4(V"
    b"08p*X6)mSl@npJK{rpC9so_b^LGEz*fiQB_=s&bYY`7B?FAvQmmuBzva(>9cU(a&P1wr)dJL@E?gbW&P;F3^s+CYEy0q=-!@0_{8"
    b"dzz1O4XXKJDA@h9wgM{6SHTJ7Y4TqchCM4;1SH=m@Dzf^eblF{8gnza7U$6?D3_605X!pB=#5m*NiJgf15g7s70Y=>NZ;D3_HKe<"
    b"x|-XJ1D~T=Op?<`-9@tst_1GymJ{-X9HQkiPraO*PxSG`TN!t|NjPUo<X*tWdXET;IAw(NVw3lP*X}?e?s&7DGzUAY?n>hekmv*d"
    b"xPMw7@&kni8pYRi<bC-^cEo+YKlCACg7c#5H1whvnmfM9k}u@$rX;l#c17JV_j7TjzJqUCYPg$`>P!yD<Z4dQw0U+%asAk(iDzc@"
    b"j$0M1{&pEczrzGMQloxsGA{Uf;XX&7KXUZ@4KM&-!Cz=fCfimW3S~Lq4P}~kFS<_<Y-WwAG=m|06Y)amKGnHgEnxxEp^H-Hx~I2z"
    b"ZSsIe{Xw&IB)@`C`SY~c?Vu7u_TuqJ8YfCYG~spJ3M>*VhFY$5#$wZT6NK9Y5+X)70waE-iyF`TbLef~*E$(<)Eo0>{Dob%&nEq4"
    b"W$z<y-efZDGl*r?Z?Ld*FN=1XHfs}C8Oihl?1W%>2#%&w%!(A}U->hmUb8m&pSaq7L<dsd^!%%j^;A~a(;Xk~h81cYb|+;WuL@;&"
    b"WpBrxOgall>F-aO2E7R222>>!G)UMqOVSjS`N8X}z7|$wFtnCil)ke8FJw#TrE2g2(XH!ScWh?g09%W}42s_BP&eoUaQTjO0&C9l"
    b">Ai-Yz?Bil{{O?Sk0?S0_v1T79-U8YUQ1&*b<F$`FCSUiz2U}EeS@U=%if^7hLC5~IPPuVa}nTq1fCYC;)Q&6kp0-913xaN0&>9W"
    b"9_)#tcH-7yI10cYS_(iLLMnP{(^vk)Xd>^=Du-p`>5aU6rReVT6ae^^|C172!{O$*M}yIZ_f{8xm=9YH=iM9OT{KT^f0bfBL+x3x"
    b"ba}mJ<pO=kaM>y9K0GT?FCsln{Wl2+2I#G}VqJhAHX0^wR7pm(dBf7*Y;ZkadX|Z(wbldiyQEVvg-OLd3^0#bR+P}x-$AhCci7oe"
    b"=o2lhyr*T2*{-gwUa37YNaipn95i9Nt$17z#zuHgcr-L|te8qA$2bCnb8Il5Wf=0}5Ic=4zmYW76(;HHO&DZ9c-^ySOy42kynbGC"
    b"(^rYOs_kqemX|bSQ5&5PabRAL+3phDirB3Le&m8BV+%*XopCW{emx#JkW!bmX`cVpQEs)86yo4aQdFjMD3n(mwp_n!lV#z!){?PC"
    b"RQG$*s0|g+Pps3tbP#c#-p|3>nAI-im2ZaGDlXBdxt80MJP%nt6y>AD`#9jC(wFt9)T!M1yb@+F3qW746?`5FZb(#}qgYaVh5{hh"
    b"!GnVbAATWfJzsp8seKaYxsE6|82;=}{e0*UmvPJ44*k*cS~Ef5W;$76qA)xruEiTh*Ag<UZ3>y7)x^7;8Pi0q0xQGDe9N9^slua$"
    b"#lkfE(uiw31T;F&Flf(O@@_$P+Arie#R1J>D)1qncqT?vKTDDkNc|9eJi4fVD4oa=0#`gPuf_z`)4*Fw0_EyTu;BA8%2>+@xl+$x"
    b"jwiK?)|n%tYN5Vx)LF_yZ|R8Z44{;w%;I;54;a7n8D@}@gFwe2{D=DXp`>r(;)OUkpX)-$pF}7gDO7!&=8|v|DSG&GufIHKbin;`"
    b"gq^{$iCotrxL;ODf_UvAD3$29GDgj&^7jEP!8q;ied6{DVb#1LnuCav1ngvqc1861#7Nm3B$F>}!rpTgKM}-|%hC;G>dpIxK4kY^"
    b"@C=oquB0VWdu52+ad<n)kB8`I-uo#}=N$JL5rb8@2rK~vGUnpC%k{t0HVSm&N;UIa%D-wR-!$|wYoc~MEzz$@(=OC)<ga~@0rg!>"
    b"WN;FjI}@}kayRhK9hP!e4)qUnzH80K42fmv7Yll`z3)z%xbr&YO(my#Lrkk%zGTXsn`{XP5EL1E*BKvh!E6&RqOgW_)9$^2>WI&6"
    b"=2T{4<gjWVJiBY*pY?SNY{pjmJ>0?mAEA**9?Eq|(s7z$;(0<j1Q02V!KPc<Xw`0Q{FIdvzi4dp+d2KiPZmKCsRf+%iqEtb4IYcc"
    b"y(@((83jr?xjpC=;;o<)5Moq3HEl5B2oTTvclCHMlL^0F5e)gy<<vPNX6*(pk9(~3ysIY;q1gd2d*IQJteJ^P2lz5gM-fa@<@EP="
    b"5-roxXn)<~A=`Z;KdFf0Z^rIINH<GEWBP~3OPh(w`QQn@Gabvsq3miyiGn%>aVb`piNip=M``XHz}_I8(cr)NcWCB+4~1Z#yt{aw"
    b"+}IY!cV$$I!^{-joL45rzuL3og{}IDJgzF;{~zA%WJWWw3eS;tt=_yJOy_ImlyTSOY+6T|?BtvPcITtqs0EL8D5To^3k{_r#bR(p"
    b"?eT(dQ9BvgPafPOnZi_*?5V4<Vv0K$E6^3!PX$z+5y4nsx>N}3=>~Y<;8~g81&o|f-Txwdq1j99xF!U)$pfW|Lu|ywYa;=CExTiq"
    b"!=@A}L!XyZ%3!{VcKg6@Cg1MRqO!@kLX9=65<9^DyYFQ*vn`lumG(N~)@nmQ?z>=H?LXgmD5FOJl4Ej!@7izy#7TJ@7Po)a_U`!4"
    b"${&+_@aM|Soi@c<@{7pRpS#*vV=(~pdJL5(d+X7{K(xBa@V_J)&g8!s4k;V!Jh}`Gr-tzTpJ~(;-7}4a`iMjvRIV6O#r|jwB!Cvl"
    b"RuX}fHXoSIkS2#Mod;Kc==1)*ajf2z_`$LVW8|MO-`r4t{X7Ev$cjcNm>l|(KRVd5EJ{06z#HHq#fCRL^HLMxR~Y=fL;aoRhI>s6"
    b"h4_?O=xC=K2<{PcDp<gxu{P<-L{*fgKClc4t5G2obd}zWc@$ac0<*&tbjoto1@gegFrCT&gL%=UXw3vr?mLCmi0g>k+{F6{w1`N$"
    b"T!YBxRgkC!U)qMY{TeYhn&`D=6;~Ou{QWdvgyJ~$dm4Kg3MRG<bD{{c`SvP7D!jtb+n2MilwhUB-a(UK18cSC<m>4f+`?~y`&Mvs"
    b"yxQCI-XLaG);LNv{WGX<p6xeZ{^zyKV$2d~di)Rjz9L(J`Zs~d48~;yDv_%D<Hjwr?LcVg4f*UN{<?|Hv|uB}CDW<Ol01w-DIl_G"
    b"{yoE1)z`lmW@)b36QAI-+%_H&Y&wL?<?>Jh@+${}owfx|ey8RARiouu3Z&LfDM7j75_uE7X^j+=-KJsHElBx!m6GUFDJbXlLZBtF"
    b"UI+dy)@I1<^68Yh>P;6cX%G^cx<sR4E4Y`RmZDv2WmZ5=TliI|#>MZz8)jQSLxE+pa{ojFLJX^#&iLPjX=2+gpEBprIpCxArSieV"
    b"q}|!aGwjvB-CrsYK|$wgIMksPahC`OG^m0^lh>6PaEj4}xR-1{p?9F^Jw8CotY>4nTcDAuRAgefc-C$b5Nn|N0+&Gbk`_*M`VM%A"
    b"j(&z82Yr=~mwZt9{c6oE2}*SW9y(69L{<$J>5!BAdM9Mz@IInIjmKGf|Ao2f9YpY4h5!oAFFCXm(~9URnc4{Q86%?|zYSpf5m%_8"
    b"Vau!`54<e;qO$bRiz0R82={1}aF5b(Y+r54`g+bU%*cC(^jtcr^8^t_?vy=^mcX*8Z1_ICt<3n95@oILH-`1#i6j<WMomISPQ@l-"
    b"#dea7c!B6Gif+w=1Fk_q?AV19*;+6_@}eE51{oRV_ne<QtY?p@9xsDrsYNzTya%o<K80l}Hj}y)bN_f-Ihu#Wp9tI{{lq5pn&9(J"
    b"4(W0-#G5<ujtlniS!h1z{F}@S^#`?&YgE4HBSp;;$g#1r;y?p}2VnM4$0%8$!i(vFS(l$0J+?;`QojzsD_J!!)Cyx-S;5eiOUx%<"
    b"$eT=sx7=TwC-MZ3m+;8P41KqXicXKg@@QZ<(rx_e)<kCrBWjg!>*P!kWjJbShbsR-<>H`XM#xMmLJ+Lt4Q6agW$ChX|5M20t|Ih?"
    b"MWQ%MYb-L;RKV`vFdL~y4KVz>5Mkg6h7_z<rEi@!CB<vZrNK=<q4<zc4Ifzq(&_W52xFH8E`ryP0&tB5&wWC1-Us3hB*=RXTkCjH"
    b"H;$rx?>9Z0eT<`=v$f8Er8xNDq1>p11m01hb|arMBu38gmfNa1VPWi6D_cOeEf3*GD~^uIc1IkuX!&=RevM%2O(x)xhiaii=g4%|"
    b"Nn&By#P)BPy{3TBUjT#rkeS?u<na|PA`>-prus8k#O^k-?Xoictz{822>5@Q@f2|Lrwntver<K-Y}u=%&C*}={c2{3{t&{-G&3Az"
    b"8VNI=z}(An&Th>{K7UlmBsKR~2}EwB6~cx>wu@)KitT*qqqKrkZTTymK(R$<MaN1iv*cXyCFmF)f!5t0^nIgC|73X(C$an?iu2I-"
    b"#}w|DX1B~1+upOJS!g5a^1Yy#+rozyD+RS5>3$Ot_ig0_Y{6r0Ad)x;f3&N{P_a8M7<O}%!*O`{;2snpg-X<tj_2sMX=qiAw_$79"
    b"^xj)lUM4a%vDcPEMTT%JD!_^st58QRE?}WrSO)G&`;2nB6}O|~^-VkE1=}MZ3>ZKJ^bWwY_ipi2^z&X#R>b}lm2O~qT=Ch9oqE3z"
    b"s60qwhtVST%*{ET`Mp@#P4>Otv(J;fCCnw&b$vq!e;#51ar~(<|L&tC%j{(z@;+vP2hjd{$%CKO8%QrMkXn=k4IA|fjZupej$Tjj"
    b"U)<8YA}95wSxM#^nD{#~BPg$uj|;j|!MBRDqF~%%PLW3-qiri^i0yJzT_)HQunhZXcE6A@lXB8kOo#}TR*_e*Z`T0Q3J71u+0jH#"
    b"eBw!<#Yx<s!W>o*$d?ktHhY+FCkVvz&j7omCDs4Jva+F%ly^q$Q*wO(WQtD)g9vvGNwS-(jf*keOwBQcyhhr16D?@l^Kt7gHmUd|"
    b"249>~(wYHEn|WLI5wVC6pBOKU#^5`=0Z?!gzq{zV%B)JUICMLyI8gXTsVuls37#80|C)uHmEepS#oA2v$mJl;#}&T8iii82?ef9*"
    b"Y#W_%B1=cF!<|0U;Mbu&F^A4d@iGEPU;91r23-@^$^sdsjH$iT{f9CJuD@7Lm`?E^`h1?<B4ff}6x(#uf{I>bnS_=;6}4UUR;4Tn"
    b")?fn}+Y~pA5aXAa<OVXC0oj@^WX4e9k%f%BF=Mv00`frWs7DM{J+IewZO|2JJ@Ok}odEhqz74sry{tkj>ezf)L(wJHjSZ9<)}uci"
    b"#>7QT0m5yg4>CiO6RN0Fu9~?k?wvr*hTnjb<>v5jr!H^5XaL%fa1cRT3SSUI=9;j9Lksun8SF)xzE=rj32JXa0{QK~{#Xrk{UTa}"
    b"U7x<<RUft%Wwai)U!G3^;fP!_!-(*qmFm3r@qs#zVgCG~^e=;}bZxK|0~$0^3yTU<8q$G(fj#Z}>i3(M?_OHQeCAZ|E_EQQBFZRS"
    b"fd@M=!Ms^-Y?tTzu7p9+Lx+=vug;1WWe|g*UuIujMLG&Z$3ow(;{SCHLgj~BCw-V9c(Sxf4x5Zh=T$`IiQ;|14^oBAm~za?pFIa;"
    b"chgD@25wN{?3#QKOp9rGXUS`xAvH#!yR{SEfPU+qEtVqQSE~wP14vhv^+&1{bcU_Traa@HDzHQZhzzxPv|H^OKxG(+u5h1r%diQX"
    b"w~o0oN(i_2=PAW0TcmETbIQb0L2e<7@RCD9Hxna||Ck5R-$T}LEdgFA)x4nB?^BQ)YaxA@$t~p8X(gR*OOXKhwfR6)@<fnJu&Nbb"
    b"lI^bd^CTw$0lLRKk<C%Q+BU-<QJhT^^%844mJRhXo_*%3S3z%9j%%%7JWMnTiGpAno#95`wyrSHEmc{W(DLqTAj;PS3Lm#UlQP*X"
    b"CUmmEXO^=$UYF?g#WBDb)oOMH%?f)EY(kU+(HZL&w<OK)=!0Fsh+%BEeS-(^izk1ZX|d|1Rm!U~5G3dGEP>43wE6D7RdiV&KMg-m"
    b"n3T}YBm!;C3p?T`Xe95e-=n;4b|gixk~L@I^3Rv$dmn(*sIr!+4A#Y~VgJXRkB5De!H&nQ&%E`{MD!@n5azLmkX%+9g|^ec@>mOr"
    b"=~7N2kbs$Bx$f+7^2*FTL@aR+klf(E)dE*mo?HwvBX(otVNCu`bhc3rM2E!?W2=>~25kPvPu7QT*~LGDX+WS_ZVN-;ZJ`!cL1m+u"
    b"8xllJfkN>)y<W(X*dAOp_M=-IVeYjY{j1~R!MXY)|5w&D+f7Y@g#Z__&kIBrNP0nAt(#BI)L<eKwOSxQdZQZDv-Rn4lC%58XbGX+"
    b"4V2E;TLuEH86jW1_{f<`2Ph`$9Z>{flOuv|paM&JyQ84@HVy7ec$gm?dOMkqEPL4*pvj_}Le`Dm2bLMB30>33<MI3B(QThk>wNGL"
    b"fFx^4PJS4TL=duZzh~^K4plM<WCVIS$dTfN;6l;5x|yP!g6u`^bEw*HGWqyCwag7{5o-2Lc_N_~SPUwbW%u{LS*itQYV|=g=1F@e"
    b"YA}0+43y%OW|igbMMw^L(s{fk(z-m+T|_$=Vvd}p8=eX#QzG6@U&LWcOR0DQX$TUA6LGwuwh&2STxmsnC5H`4k9m)-Mtq%njoC@n"
    b"7XdyUh$(M%!V>!`USmjt0EP!J*UIOw5TC)rJX%rK=(pVXWb{29E#Vr8yK(md9Pm8q5PH70vTZBS?7K{ipbS&;&gl*B(%5pV3hrkK"
    b")Pke{RAjAHdme#Sp+4tyCUz<Tyx5m*5wIRmZ3c;6rGDFzhAlI)8Zsgr8+)S@s<BxFkeDxbHJF1bg@-pcjdjt3Ex7;J_3gWuPx>Xd"
    b"!MfRV#HN-C%1Z5rYhtqYMvVKo>PE4<FISXUT-kZW+rb6wTPi#fj_ymWqs$BU2HMje;gXrUqP6(u?e|=o`iMkk&ll6vh*~UDk`P;v"
    b"PDnD+)rONojNwx>RFBPo+7x7mrfzf-t-gKZAgQiPtMj#lo!J7Tz|1;b>nh7vEI`UgdBOmhZlkF~Mg<izgShAFy7?UPLRKKBnU8O-"
    b"hN;+#2MD;uLrY@tq#@E1;5y#!8~!5+L2vFL2}(viuJTX9La55z-R}?i25&ubs^;UA(+%?J4LSFAf(N!fJFnI!RjY$&KGGJM<}By@"
    b"gR|EKY=q;oZR+fVD+%nqpDtq!s1Z5)d&6R(opBfs)-{!Rr|Wqhkk^6RAiafI39bn`qEL0zg1yWp2|{3nWp&K>?n1ckZVlpqbBL7R"
    b"B-&v%RV(<2W^x#nA+WuqXg8_XNr$;!yO^r8k*Cw*ElkxY(Uvv9K@Kfx<_BmeFEj9Vd4taFg}rUl$Rrej5<v4lVw9yRxaz-1M5_#7"
    b"m8O4S+-!`)H_EnmAk4ErXpV$Uli#3D3DsH_&4yaj-3oe58+`_eYj^1qCL)8@mpOC8R0adxisYt1{>w)?L|MuT-2#9Jqs3*R>dOvA"
    b"ZvMIBtxQNaHa4eTh;yqbI*+j2buI@*9!g6|qC+et6YO%qzN~XeY56IV@cYX8v3&%fq|Bv-?Mh&)fK#~A`Rn>ad`ad`lUyX(fCTM^"
    b"h7jy4kEC<+HZd5w3p8ifp{W<*hpP-Dv0~{K)DLyB&-B?sc*$?jKF`Hv@Da#AR5XQazN!x4RUZp3Mq+l|y;{sk8D~NEp<Vz2E~zDC"
    b"W3so!Muy{FHjWfDl2YaA8ZhcLVp#Td=dPp*tU8h*ao+HsNwZ@9-Chex%;@Z(;f?&UUyz+*RRo^TFE$!WB7kSE7<g3B`{#p-)F9p*"
    b"IP<#aXPmaQew~uuUuoj!sLS@=jKe8<FT$zTEe_YwWAkmP!f?=UD&YxYhoyycH;}p--h=s0aa;{D!72!I_F_4$V=M+$#d+DxmiGpz"
    b"SydrX6ZnZNNkh9dw^zY0%|`dy9`IH@>B=a@UD(noVaLKuyoK}HL7vgF<yoJc?-m`^@q+|G(lOhyyf}uzN6XZR2YQjsp?HH1>dZkQ"
    b"Sie(pM!hu|TPkVtD$gBlO%q9Fr>ne|7F;1T+k4P1j1gnU%a;JAjDnb{)OwWfo_4}$wT<k=$%J+Xni$4L1^B>lTQ#LkiwsQg4|c)g"
    b"`)rdV%!Zn1@X}Wu$KL7w9Nw(=)l?*rXQzRL7=7sJ^IB|vXosp=5@B=9So^$b3*vy&CuvU`C<kWGg-CcyUs?yf3kZz)Clt&4m@hxF"
    b"!+!$eW-&kEl2BFkfqZFl6*T{z-`23CuvF@%0UTghP9%LLVmE3jbb67Puj}7|WIND68U-9>gieCgg;m3%2mySyPcC2yUjmPUq$&Dh"
    b"hHtJBZ;R(PptsmP`2~%&0=L5jW9G&TGj`EGmag}lC^!Exw$3zl2>d>)l@#3;@2nO_9`5JWfX~Arot+-WEGP)jLjqll1T+c)V@SK1"
    b"aa4U+pfEd=ZgjEGRRvwA!5WG;-?{Km6B(LahDvOm(2&I@Ey+Qs39+E898&ad<$iwpg`R(VX%(tJsFLXX>_pgn-jbRZCy1gp+B^2C"
    b"^n%H@ClNfv%O&BOyd@y@wX<{Pn?#smm0i9u0YpT~y-v5K)p|>`>jTQULMb7xd&#|5*aKuz;T>c1qRNVxork`VdeA5l|B)&CIO`o~"
    b"{`@^RHI236^DlDRYl?8RWOjsZjYO1c4rlbNTOh=<!5~_O=9qt|Cr2ep=m7oHv3%AO(Y!~4jHi^_Zx6g2OPO=dUzD!)z5R8lEbix&"
    b"r5|4IS)?TI(&h>1Z2!Gt2uP~V07|m%E8SevV84hV?(qOySm_itx8-4AK%&CXXhCAxa6lcx`wTY#cM-dnb5NqFo(MmF>B4a+MX8UR"
    b"x>tC^^GFh&1^xCcaogq#Gg&rXn0kpDViJ~XPp3!q9++E3ep6xE9BI2Cz;fKG{T_MpA(;tv1XiehIWya0N)U(^@vw&_a@h1Ua@sZ*"
    b"nm`nJ<o!zAc0f>`QE_v!({j|eDQdQAp<{+K7;8Z4JF~Wng9ilED;C;pAc0Bnf>)Xo@^rYlHBgY$B$`rSbs8qh8Hy}Mm_@S#q3<Gx"
    b"4%iY6YZca)4nlQ>=s{p-yu+MNeG*^hC%?fZRl3nJ8!^2;4%-s{_%I$fYpVgxm5R~|m&mqYiAKd7FmE@t!156uH|8$y$OazStQV!3"
    b"hC}#6)zIlmcChE&`{fppq<JSHik?MpU|;ZE0oJbqi9bwA+2uH`?v>P5(c9~v#f8Ha(ex<*$)1H3es^|(xz*m~@UPsA6~|r#%T;Z_"
    b"nj4x*G{hurfUG=W<FTGdjBeizoT;lJj^u=5X=5B(`3}=)Tchv-VL8h)oYfsmw;gkwnTk{faslwlIvsolF|DzbZ&%JZwP*k=J2g|E"
    b"YaOOKp|{&f!Uk8F%zhIm?}%Yv$#y@(Q;(W{|3x}~U$6jzk|yu|0J$k5M65d1+Tc&D_g}E4Tb7_&2e%=H$0MT1^u$392;{QlA8>hP"
    b"oopY$l8RfuXX`;4BPuLEjpz22^908KwY%LG$M}k`d_$`Ji=6~4_hNdjV&BD)!1a5hN@g9G;gPaRH@bU_ABw_yY7E$-bCmn57p?Jk"
    b"(=w_oeEze7maFm~Fw~+SNJ@jGQtT<)uPt`J4i%A9YM7X>?vNVpqAAl<)}{`t?#q^E!zW(kjU%dXJ}_Cc0UVEqCAu0lRuWnz91$Ur"
    b"(e3pki$gnrC)w%MPX&)XgW~ZIwnrti*o8s!5gQL8wpP@N=FqR~(wZWy(SZJ=C+qOu;TiE@mKfUROeb5!+p3y~?~%gLBTQAeUP2Lm"
    b"c0E4|zA~*xUJ12LzJ?p}2F#cUX7~#Y10aLmG7%5Degy}S%KZk1xJ+3{?t7M=h?Y$$un_+HE({Gn2pwqcx!++eN{zj-D=VW43>y~K"
    b"#cD5n$=Y8kxvHix2&ba*ya?!-H##KcZliI7&J&$t!T0QMsoc|2pE!Xx@u*u~PtY*^-a993j`@R$Q|YyabGs=A?}(4FqAzs@U9QC_"
    b"u0GjWF)z@LBMnd85AJOFn3>PDmPPT^b<!`KQVVffQQHlo9)f-dU4tj+o3M*C-ZCT4;=t6-tHsOpGJ_yLyT|cN!~>$Ej|{_pMlea$"
    b"26L*k9}wsN9b^=rN5O&Yov~&s1z`4cGFq;JSoA8A%`xgV0#!7D16tc5qwwh7F0CHiR{?$10M&`oKf7HgN``dxJ>lwC2Z*m`WfQF*"
    b"%)z!x0>W*KZ$(Gb*5tW*+90(Mnk+`Rm_bcSTv?WGbr@T1FGhC<D^IVC<*LG!4~a@L@i}FQZ}{_YLAz@;Q;a1=fXkHmz_iaz3uKqn"
    b"q7~*gynCvODaOtLt>=i1;#ym-2z~4wAup|qR&q6=r;ByS_(=gD`)j`jm)iI@>Jqs$XNv5exd+v#h=8CUm)H6!#a{aq>H&X4ShT=x"
    b"$FGRp)*e4WBC&0Xf`3i4MoNH4)iJk&;&aMf7J&(5_bazVtq>3p25sc5DqAZ9%5sps#fCyeA3Pi(Y4e{Pd`zhdD0#seQ@2a}<Pw_3"
    b">D=8m5nX8$Qb78dnmdfNrZ5?1k+;uHtTj|a7&308_#)}|gabYN-N!y9SHNeL-PfLj|Nqtt2)VH6OR1^**0u3;BT~sdA@V_f!czn-"
    b"^fg=4`ppv#$RX@?mL-5gqqA}dSnfO8=|spM5&}Ng{`zlIK93DCP)WS4=@;~X%iZiBNcvDYg`$d-`i-7tE3R7+rj?f3dY4A7M!lK)"
    b"{c+?%@C<snWBI>dJc-r>Jq0kNla2T9qHw~N!{Z#mnh6!IJkm}v-<sw-E)W(c0xdti3Zth}kFaAUX=$x;h|fek3^C>ZjCoa?!&4cQ"
    b"fWmK%kFaOPyd@Qs4X_?c!-hK_U2iTlr-EQ<{5RxKZu*q%uZam{&VDoA2Xqx{h}96x*4$!UXzuz_dCGijn|?{pZX?lQz-!Ns!sFOJ"
    b"--dlg!tg)AluB3U#Z$0SVJ-wbjZ$m(Wh1>2D8mh;xqiC07f}%4zq5d5?dkDA!dk?Wed%5PZR4FcUMO)p*v{zrU!TF|o;@QY-4jrw"
    b"!)%3}6MFW)HroNO<*NKlS3x-q-NTbvt%8JEs@}mkh!vH!8k9*e##QY<tUd3geI(8qE9oaoBrD<+iy%rrPj4|XPMfH0WAGL~QraJL"
    b"&ud+q@=WHjHQsbe`?p#{j)%5)S!FndCQ}5`;)z6F`KKUAH>7T1;K}E*o|Ei=QnB1zmj$NSg=wpeH2k9Om$@iROKc(dw#Jk^nQ(8y"
    b"cn>Szr0kkWGFB8Bn70n!#bUE~_A#0P9UrwK11TvfQ4;Jsr^j~B&*M8C!RZ739P3!~3Kl}nQ6(qxXl;LYF5`8&T%YF81_<OdRopU)"
    b"H_j_9#gE;0&x20EeoB*m{4ay)Mo;IVD<5hUbMT#Ycp?n#`qa%o{+j)B6Z?TSsv^~WdVpG4yM)SQ`tct~buw*tB{=UU?LtEl8w-uS"
    b"8!Gdw7qdk2&e1*suTQu=wk!&~y!>;Q-eig90|X1jf@Eb*^jPpr>}qZ0$d|Q+XKy>ujHI4c)Z-LU66WS+&{<hl^$!c{9|K!ZN$b3n"
    b"{4;u`Ee8cgTP}yj`no0*`_w-v*DOUm4rDMC(}_)n8SzerD<21WACY@`0e3Du<*2h?SnyhNeOFm1V-rhgbo#$!`fgQ_l!P7c3e^?@"
    b"+-SzeAI<@Qh>H~%W!ltj>q4bsele7cr@MGea@8ZVPf>3ha4&iETx-v0kZT2KA%v8T=%JHX;X5DIOS0Ko<Zrh8+R=p-d_Yy2a%r$s"
    b"oJ^8sTovl~2<27kqvK?O<D#E=R^pW$2IjdbJzqFi<CMgI-r-t;#vqn_M!0FrA<Xw{z4pu54eE;&ns`rm4ipKZ2<_z<Qf-6JdTRaQ"
    b"CV4wXMtV(e!z~<JsDW>*X+RTEBt<1q=2Isi*u@`hxPww3_|BN$i-YDOZ9bP?TW7FBmHyDJP|q{n8}F*fT~59C*0-9cTDfftgq)=#"
    b"osC5vYVp5@cpELm&K4YsYN&ncLl>_X;wI#o^F~d0)d!aZ&Ifcy$KS$2K&n!^EadYj9(ckR3KSU|%;dMC<YTj102|A@vOWv4lJ$xk"
    b"iZRGA4T6dY{J{trnpQLc#=>cE(m|i>jGIK(KfNvJ64yMsrqA~K$p{KvEZW7K{AA`JX{Skg1muFmQ@}Gw(^6z*8qNow!a}#PB#&-q"
    b"Y5>_rbJ0Yr(>BMM@5kk|=tW30el^uufCf8#)1O?}qEMbB92lxk5L}3bIQ0h+Qy#e@itOvJ@BTmtuRt6B`1(v|bu0$o|Bs-%S$1ym"
    b"So2c={>~ZPfo$;r;iARhM<RAg(|@x0_5KH(xq)Pln7IVZKX~%_5$gW%wU{koD)@$#Q&SkkTfKHMMbo9c6QO~+aKyl5n(XS{F;(;!"
    b"O|Jhh*GWm#5SvNU*0kd~Mc^Zh`0iZZFC$`jtF+A5{ZeiMXyclcEq1m193gHs_^$G_xwhOjfN7Gf^LGf^8*RrWyM9K#|7tv`^Ol@H"
    b"QLDff$Wuir-o?aUTO6m<fHQt+R2F%kC|s^2%3cjXw)Y$yu0RxE7mt(|+p0Nd-kVB^^D^jsnGzQ|bzIo`?jotlXLR;1fV0mY+n)a>"
    b"A_zn}8v2bye(1Q^Fzq}ef5+kFWQx6Q!IRStln{-0&i`S!V6m2TWV7-5;tsP#fk6e|$?W6?WqWcT;9|k<(xYBtZ$?qpOM|phcsH~?"
    b"t13s{+zW<paNXDZ#j<;slFHcO3sd2AW0zF%HmZ?ft?>2hG3uwF#%dE8##9prH=5pvp^d8zKM~KhSTI_1%qxH@qMZ$=bgzm$n&H^M"
    b"Yd!U<SC4|}xZM}KZ5GeGDiK}iw~}=B0Kev-Pv#%QY6jRV+n~)U8WO-Vu}y!`LbqHl$<U1{<48Rv0l+@j7KBct`Bp$iqI(L1n;kh-"
    b"yVrDco^VxAwrb5hsm@Mam-rkFuu0!moW;Y2aTaB4IwoWf!E?=`J0`0%jXWGRv^0>)F~!*4JHHit=<zigz2_MYW6axfvalJ_dfw`e"
    b"_)Qen9_qsyqCYB6)&*)T_kdtCJ<}+aEY$~QN1!w$Tp~=q9G4V&iEF2UE5iw0;h|s1+Xti`-r(9k;G}8o`FvI;QrLsOSb<7~I%haF"
    b"dAUCP)yT>Ou(snG@e&cVImRXKKhZY)P2g_vIb=?xZxWFGqccd9NEXHV4CLFrke~iT4<RV@8`C;{6xdXM60zP;5O%Jq-uG0$gWLZJ"
    b"xz%s9geHp1Q-N+44^5|Sig(w0=>Khd&=lMFzYh#pN?k29?-@PaOoiC)*^EWZNX?2x`uGLUwO~5rcmj+)(n-~CUwt8Ij`+gf7aC?I"
    b"IzA2fA6CO-E`OOAJ*I!wOz_U;o0f8Nt>Tt9HyAGB|3${8dl|aE7$NUk6zSpwX#6tBKNLlFwvvSsNIY^X%`x<*lP;|OHW{%$7gLm8"
    b"m?HBYrgX~qPO*Pxnfzb%pxJ6Jwyqjsvdw$J`anh7nzG{Hd=x6$NOJgwCf*@tMDYTW)U&O`q^9x=!VQF@y}BL)Y)S$wa|{72<m|8I"
    b";{#YQJo8I0cQ;U;A!P-B_ko{nto;GzRu~+)`X24+bm#WAfuI{@-DyvtCDPUh-{ekiV`@{QxQ0jkNpp%th+^G;U2_@T;^Wy4hjmnM"
    b"sJ#W3;aS&ov!9~>9-hF7kxfMV)s&69E+q~epCcNGoVrteMXP~-q3g;oIw(FUmL<*OLU}g(65?<Jck3?fS11G4&!{3U(90JbW(W8!"
    b"D?J7Nu5p(Aq26v+DY<n?5er5(FeWaFhv@IW%5I*^o)^T0{eb4q-zfNW-exeF7@%2>37%Ld*z_Z3H>sR9HqA_BNiSIOhQqOGj&R?>"
    b"3Bs5?d{yKpXy`@$5o>$Xy1e22Lh~W=ez1<745uZD>%_H-r(jrG?9`|W@b#2jm*5g)1nVFj8pTG0JJYkx$s!@_3R2U20ixj$XCb3_"
    b"p+atz45Xk?-GQ5D7LE=>X3}<1E}I5Z$9|kL!6JeHOzCt3@T|*0O-B{Qu|h|buzI9bBx>p~I-CT<7zh~{j~MR!zSzMBT$xPEx{#^S"
    b"&OQBR709mekH_2oISheYM7EFO)mU(KQ~ot>+)}5M?p%K)37}&rQb;2BTvG-wg|PvKZ3V9f@DXQF&T&LRF^Jr}^5kqr55;hfvz@k>"
    b"NbvY1_JItTAw+$i5M&3x->luN#^*Tx{7CqnAc;=`<=^dVYs%iFD+Lduv~MqTG3UTfF067ReJL5C+H}xy0qlpZn!nD^*jh_7Sw))="
    b"^*?5L@`GJM8Km2w290PAb&Inq-!fgE7+(OJP8smT&#`$m<TeC>Q4HGB1E6wl389{=QYXu%%TLgsC>XWlh=qbzv=@48v3@-=%BvaF"
    b"01W{+yf9YapyCu@BZz!;EMb#*y{0@7t(w9#jZ_KcJA%EuM+d_g@J~lq#)lpq5f>9^{WkZ)PaD-ps$oYSjG)&Lt_)1vWQehH4=N=@"
    b"%2L+NC9k`JTR7t8jjrmJ;P4}nOG!}0++T=OMZj0L&O%#z+DtK@z}SV()T)@d2OR+O<}xvCJf=^BkyH89o6Is4WEM>ZbJl2*!;a@^"
    b"yZ_l(K<gL&C@vo)l~So$?ifSv5;>l_2}bsPfDL_d&DM%hG1A6xWgT1t7uWd6JVAJSETz^H3wKvMl=?GI<<#uUCg^NklnGnKUVNNM"
    b"if+j@47hy2-`x@ch(5*>8mn&6lF||!n4BJCfU9!dWjKoOhkhDf3P50rOP=&Bkk7W$D6VK;tK_BfJ#T66jsdBrJ6iX{rqXs8cgtu2"
    b"`|`2voHa-;K2PuJe{{yn=&2k42{l59K&IWVDK0s^iT{6v<tflC8WpGa<dKk?SDR2n0bN)8_nu;n*e<b}2>EvVRosnQC_vmmJsYw="
    b"BXQ__wlLOi=@JJ_onLoZzM*i!J*aok483d#8IaFVkHB^x9_LE#+RiKKBcvv}3^Pzw&JQSFdhUTaSUll;_q$qN8>Ds2v|?ld{+qEN"
    b"7L=MiNBVW}oA%Nka(EDl4NxMs9v*$-Air(HK7b!LPN9C`=9A1}OPqkpN;}xJtYX92p-(K(F7AZJIFe1Zj;oN_iW~7Mi@NgNH)=A|"
    b"FB>nbk^>`+JEE<JjQt^!nt_~D#UlEVhB}Gs8h)L{s8RZ;N)xg)gpl*gPOz6=%tvo7<#5{DA>JcrVzjYGGu)mlaqiMRf&0r|6MadU"
    b"it*|E1~)h%?de^BB}smWVd~EQR)<sXjt@L|ewXnIbDk1<?=~M9;jLuuFFUpt3S8RdD;w2LaM{U-4)d)5Lbi=$ha^1DbO@7%hX^HN"
    b"f2LjC%cK5gcggoQ+LcWc^H@{W5fZP?OAz0ejXO4BmfhrCiCvYF%IxubZH#^eXABi~a}k)fiaYXKq`$>#fp}4P%MGTt1bWz;K)iX;"
    b"sREZVv%RRA>WwmU=J#QPcS^M(&Vt|OHauaJjcD{|o;t)|mdH2q-O3z)Wb%y69Ls_mwWs9`27_n39<Dn)(J8fvzN^BT6?W<FYgoQl"
    b"r*xL+tmG?)$sEkY;2Xc7j*T!@X+vi@($@ixIz3Tx4}5j2eS;ddI65aT_&f@<!z3S%EeT=D%OPhbdIX(WE%h1v#DzczFp$BVX7GAy"
    b"e_zEE8YL!N)D`5-0Hj$7eQKNa>ed~%DB=|AN=im@k7&Pq7F4WFugI=Zt0ML?!4gJpIJCD5ps&6A0UO@BsmuW891YSi)f1Mdt>K;@"
    b"cdR7Jvpig2+YOB#Ba8rM8ybB2Y=pvilB+=kdj~rkr|&qTm{A6ScgO3^*U>Ne5AI{L^m7NP<fv{83kE&dvHb+0*<r~<_2F89TzH;g"
    b"Jj@BPOe>@3n~JZx?i$Hs2lDQzN*<WKB0x)NGw5B@FJ?9EwAJOJp@IDfuvXf>nHOp_UgPST_Z^)X!V5MjCDA0DOk9jDjkC+c#4DQr"
    b"N!6!>JFC7a%Di`wK6JvQbK+l?V&vp*plspPt2z#w_U+d68pGtaPLonQL;CbsJ%<WDo3{qGips$bjAqL}W6f^Zb4Id%(?<AJk!+(l"
    b"3`96O1|<m~;^P>Mux(9u|G50a*^)<SMBo++uZ35dzt)1ucnB6e@2SFYbKwY1E<8Rw>U_bMElPEWlxS5@xN*l&$x^)%EJaBUSugCW"
    b"w2n*olLg#o2>J8x#=^yNVP0-Vr@IdORz{Oe<nKBPWXq573Morfy0y9aGq*d*Tj1(XB1nXX{=#v5kCdaOfqA3Ih?K*Bg1Yg!J2@FO"
    b"8cd5XtQR!t{;>03z`?fYygq*+;lTCsgn75u^Yq7~;cP0IrBo<aSM-EyZ6Xt&Y377oo}8r;jLlM2^>Fzm&sMdLUl!H@AcW^^Wp8f9"
    b"@G&!Ai)1qsP=Pah5CRm-%Z)-KH&8V>Yp|a+{WV`0bCn;!+T1fQw7_|LzBoY<A)utDJBDdzaMc+9s4K83FYIvdu}1n(-M>-GWBkS_"
    b"T!ylC<7I+0mq6R=55cBp+WqAbKqSMYS%8Dd%E!;Ij}3M(1}Pz@3yN!6BK!uMF`_R^X&6$(uJ8q=T&*$_KbOyh5?*C!9(KEdO5(N8"
    b"!=~67y!31Fyyx!}K3fM5|A-y&0Milm)ne+bSUWYnC{4F8z`9E4Ya+2!SrtU0C>M=+QiJ-ayA8?mr`T2=@K!^G66&F)tUpE+;a2k&"
    b"<E;h4K*&G1=-+GT;=OIf4&ILmS#jsg{*DWOOrIkr;FpHYS8~L5U^N$Ba9hiEON7gn%>0G2X!W2sE5aH!R+|`jdmaifo!>keAYP&3"
    b"m0iy^qMlv4w1jM`Mj<oq?Ipqk^y1FMq}4w|uf!IN@@zIp%l#@i3v<OYQ7cSb+REbK7~Xwge%i8w87a|qPtRgMv^D$_c7jw3*^Oc2"
    b"(+NFoIqM6w4schMzmDM<<apVQkrR^tv;T#(9?W(c_;=?idvI-tBe*z-`4d6KHy7dIow2xRIIe2C?Nu@qgJ&#phO>R{`qtRx1!?fj"
    b"hmeeIQ$z#72P>g6CX9@0ZxKn<$*Q%0T9}b%dLGi_f)pd9`$S>9_9o1$8@EUs#RKZ<!T8LMONnvn6BEF|2_K36shxI>FiNr!w*2BP"
    b";#Qj9&wb^4<pdzt3#UrQ2{Yh_gPYN>e^E1p%!+ll-U_LmL1>G-w%TbZRnJ9!u^WA7<x-3i6lu6`6pdQx2AMe+cH|t1vK){?Xd&Ri"
    b"VdZcrm=jmgfW{xaOW8AejLz){2sNrPX{x@HHE}+X$tt|*L5MqX9ObeV;6TpFQSe(uam<JJ)bIv%XJ_Z*V}9|6><g2jt9A5V&C@1>"
    b"q%8S4?mJBGvsAOW`h$SpeLKXJiKXrSegPmLCz4l*V~!=>LU28nl&_rppgFFK!*(*@IOTi~iiSCB2to|*T_$Q=3^Aw|UP=};)__#k"
    b"y?@eQTTrELhM1DJF=N11`>)EI_V4RyGyl>-ZT>%w1#%dfGTL(*b&{Qa>96%Ki^(G;52+1)#3~n;d%Wp=TY4zsh;JWu?dH~(|N0&B"
    b"PGN{jiKLO|(r?d`3<80X7&^xDYkAtgP93F^VQ&BxrK&SOtCwC(r4!Mh(~HOjf=#L>I*)9$SMpj3$euyRPFc&PD@W3&|9}mO4DAlH"
    b"1B>S=pb{YgZq%zOX&)O0fdsVYfq>!wK0LgRlzL&Iz25<|)8k|38!+s$n6(mgd{y0D9gfg$`1Lg42Jn^f_N=6Fqfg~ex*zfa)qv--"
    b"P`LUA`*PrpLSQ`(E*h{IQLz<>>4mFftRZ7nKIImW@*i^e<K?=8pQ}Z=x2$vb=Xyj=Ce8uiA(Z8J31qRFQk)REtftC6W)!2#9HE@_"
    b"Heq^NW=d|f`84!^8jSz#l`mpK<})1x!T$-yq!A$_LgeN10;Oe&_IW7V-v&V5!hKo*?Pd(7i7X--%L$4pKEt`rQ@f3H$YP%(`=;+="
    b"`i}*!QoDS;Ju^lGO}><Z)d*kpfo~*yzd6EiWiTXMBTzELsRNLaaXbfnUGLSB6-4g~SxK$2OF*NQMA}e+06SdIePKZ#M&|W7qtH5W"
    b"ja6Z{x0U2Cqj%8VdDg5ZLvHNvROEnCKc3bO2vSe0KUSl#v2iMQ9SR%{2tMwTN4V=CR>i~JO7tA@@Z9XM>&}(oh<9&T6mJ@Z3Vb-d"
    b";D<q55Cm%CAH*OqokK=l!sTa0I;NWqA>mevs^i8g!KCdIe<)y()YWneeWa*DV3}kT3Y$d~xmUezAJQSuiJn18S^8fALR49HDQ>Mx"
    b"QANxn^#x&XDzg^hOM_bcl4RDI9z0kIe-+Z0H9T9QIEM?k2?8#ovDJz-eG$_}Z?7ex!#jcdfxK)0P&3vJk`97gduEL~;u1u51A&kx"
    b"4V|5|>^Z%&lVR1`On|ba3;jScLP>XU;C#Z6u0L332)`pjxt@Oe)p|H$x~ew&3kXhTwa`?O)^A|p@R|JRm-68UK>=HrZ5E}aFU|x<"
    b"PmBE9o%N3H01**vzHJe#H$MHgWjD+<hZilPdG(sv8L+<#*?g2I)Ncg+`juX3Q9%S^N+oR`hfLu>9qDZMS@z<p0)>(XNwf6MBG9h<"
    b"eYSjw(;CCG_$^2zFXSRh+LY;H7=DAJh}&T7(P*pWV%UL{NW@wh@LqWO>qc_NMB&n@7;ggL9omZEfHuDDFS0wNmT2W<STypyK1?=Z"
    b"@;*1JeD!I{C0(-UXBx+ecXxC3wv;<HaAAob&9`${@v_Q{xt21|xya^_15X19t`5`=%P|?#OHncE@`Unw^Ux_ZGwI+QE9(U#lI6eA"
    b"^Y_M->Zz;yuGWDa0ONP~aTNi9i1%h_1=TuM>a=8QhnPd1s_#<2*1P3rWm`naR3D(a8!lZhd*>$hE)rXwvXoHKw>wOT?~l;<#@$c`"
    b"P*@rPj(v-{x<$Z*ji1$t&KH*L_KJdTq)#|`e<;MAQaBK(bGteA(ur0Sa{=5JYBDd}R0PDqcpvO_N>RLPttJFnY5LW%+9pS=P=xSG"
    b"(Su)^Dq~<g^2_x=SW-#04%dd-WJd6EUM+U`^1q5rqoJg8T<?pxd=;WsSVKPk973Hwfv~&Fv3=#-u9iY}AI=P((`)J=6r_>v{;G}="
    b"UrKL78lKnrUm%LUruMg9#_O<Xv^vtKELFxA1^K@7DwMAA23)Th3JK=DSlmjNWxJQA`0I+A?*yz*Rw*rkdH@0Vk7&$VpH(&s@s~$#"
    b"n1sJb=80c12pe(YTHI4ia+#ogFbJSXiZvY;SOVqpXD3%r7KdDFpVdd@U~Axn2M?HOk%{a=WT*7vF^u4_H)yjeD$WFq1i`)O5iK&F"
    b"e+I+<Ys6dsJ<1nb-|$p6gafzYXR>YT^a@0@4IS?tLDv(R-=P-DJC*|G$|h+HLE`>U5l^Yg?cgi>xy^8e<N$B~=vu<LBjV=VQN}s="
    b"fl&9rKy1(kb^z!(?>PZo^}{d!Hll`sG!#%PY9?i@=1!gkJ&KW6XCq}(?lf!cbrn}J`xqsOt$^2apjQd8q8}d6jr0Rc;MNW1YktSV"
    b"YQ%y9cXB1OXy($<bDOVV(&yKE==cq5D`rZ{K!N`!OIzzsB}S9Ep`S&=2G_$-pi9QmGE9c?XQ5NyLZ))ae5xQbQ5;RiFe9(bdXJo@"
    b"+3gwZ+^L+fd4-BZk4km3gvo}(p4E?hRM9Qoy+@h~Wk?_GDgxOKlz2y^yAM*U0&^QlMU%!JVZHK?c-sgoY4wJ0@5a(!k5zep^qKHn"
    b"DFiv4=Ie&`X6r2)nJRNPXwv3xNR-dn24QfjOZ6@k1j(^PIx01vmZ-xTqWk-n0PoTcwgVZLCRpw}^E+>$-d_Lej@G`G-hfx-mXsdi"
    b"%byB5`{;OlP=XlQL&-LT%8j`e*4Yz)2JypDb3&KX*Dpf5QI*=EM$oC8<5{9z2_EI~ACG_nBkV77;4{gKA^nCn4HPG^b57D;D;B0S"
    b"5ItLy`$GNGPdJ*q^knDqb%K<O4(U4^dG>NYf(ZtfnH3oE%npRUD`Zg-b`lu3&}}2{<dRKf7%R?-b?k`F{a!+R292FN+OmCEdUs7g"
    b"M6dyNxgw5SASt88I7Wxf&fuCwrt0M7tpD`w9QB>_MBFF}PKj7b<<wBZ#!#01BpJ+zKS9AeD~(Dnn6*Xllrgk>dnoRx_4G)e6woAb"
    b"u6}Z+H_s7FE%3aL=TWEB_bvY9Jt@yfzW3aVe5Hku=RPduea9k*hx_6gxBEU~*kxAM%za+X<?5|rhU9nWpl@-)z%M(m$Zq0W+F4T>"
    b"YcFI?h65_+qPqZP_vLkyeqv@)GU0r5d-k@2xK3xnYqFPk_+=wL*bo4mqk*rpZ33|!SPDH_p7C_|!B>+m2z@l(&}$Knby%gb;$sux"
    b"k|?GiOZ4#=cmNt?c7*S@olbF}@uKy`OlHHn1-2WwIl><zE;@6~TT581E{s?8YRKxeQDiwDsQoZ}5V*6x+-=!Z!gy~?WBOvTEbFF&"
    b"IdRq;PL)s>Mf7<A5I+xk8l&jA2x5C^nLVMi57c;sBJ18%d!SpN+hg^zpO2@-nD1q4n5`iGDMTod-7Sp1C9Br<6z#>4W!#%3P?<54"
    b"ywodUws_{IWE{?H8wexmWJmBOP@x*P8E&NhM*3zTOdXnd+P%qCHa)S4Xyt{lgHl=f(**+WK*60WV7yA3!$~3SoRHRR>-Crk5m$^_"
    b"ftUJwM{#avUxJ+pQDxg|nf;Oqa3>D$aP>1oGjmhtT-b73kHJDuIeS5n<B~&ZuGb;rE7XFnqy3FjzyL)Vdv^sBm;4RHOeKoLVJmm*"
    b"vFThpsr8Z62ePsx-%-`w@I|bT%M8X~J>b`Oir+Kyu)y!)X054VkDcb0;xxcd-r|h_N0o%v`TCtU-PMtxXfX1aP|x^)3ti4arVyJR"
    b"oZ3|n*X5iUG1Q--_=&Flm@u#g9PQl(jTwFCB|9CEFx--&Tp=+f0#%iiOn@o9pA|bfR6UJ56*jk0!S4&9iUgX(HsnLR0C?O@JX}3a"
    b"?t?9;61SURg}>F^-0jEYCpUKRAhBPLGQ}l`5AFo)j{<#BdN-m}@wow>kPCe9G`B2mJbgb^VY+Sl+4oV_TuE;RAA0L)xF5LyXRLY-"
    b"hhe!}j~X(^s%zT`U7c8u^gA3|xVhaB^g)}f;Y8`p-J~dN3G9<!#!lN{UP{PcOaEoS#)~|@hd$2yPOgs%Ee^9Ky@~yhI!u*<MlnZ_"
    b"FA(V{Er#bKo~qBqe<2UbYPV%$XB_C%CSPdhpZ0^Cx|@fx5?=aK&M#%i@aS&YUns|BuK6IR0@v^<W)us?{$#^Y<EjePZ6Oa#M_POx"
    b"Qo&kP^aL{N!g~F?Z)m0Kg<4G&fKHImB7uMfI3WwyP_r290H!<^<dsv&^g#l_M<|u&Ho0&bVc!4w=26o<UHPafhvIi|DvlMLLx@{0"
    b"{3l->03N;aMxCS2a`3$Y;8!mvCK9YN%`>8VNZN$8AYN#%{UB9zOxW7NE8S*<x^sowp4`>oRCJ7%!9t-!X|%xV7yE}lqBVBblEzHy"
    b"+xa6B{oA%qdnP9B%G?t<TzlM=Fku&?3gMNCpz5s6rtoVwo;?<{t=6&;^!c{eEF<%62|!9750}X!2uVAZ6N9pNTGx*9ch<=Marw3q"
    b"_V^}61F^X+JcR#x+WScnR`Q#k@{O9+AVbL)_plF=&db0D;9ltlh-H*6uCP`%^sflFB8F)Ppj`#&4ktV@9gyFHvef2S)XL;b+}w7n"
    b"%ZIj)iXvpyYp>jPMb5XJy!eGz!)@%O3LIVbeI#&7vmuiLJF&}Cvu_S;Z|Eiyf-Z$sbW#^HGY~^cm6NE;@n?CN-%P<08;TzPL|IVH"
    b"Sc)REs@~rvNbrLv3;W84`NhTeD|YL3XeulKdIwY6h!|8i!Y<3CZ`+JN8_NhSpR9S*AOS&<r08+2c`u9(Zng%>QvL>px1-ClOmxoF"
    b"KY7qHt@AvLVyrGGmy)APb1}Bq8)(o2BoLh_W5z%TfSX&R4D5}i%*1|Q3|(~*;Y{{8{B~6>3F87Dgp#FJSUHG($NXOyH4K`B{!EPR"
    b"Lmlu~TgBD2qNr_EHNVeFN_36Bx1kB$q3ycEH&!yh;6u*E3*iFy3Z6=MR<ivhS|BuIejrRP73kyS`CwkcZ`Y?#b~kP*Y&?Mag!4^a"
    b"3$vVdyCY2=FA^j)9s+I?W$(Oe5q&JAxN$2!i#MHF6S~$NZ_zR0pla4WO91$&2eC2-PJ{%%K9xuRl)j5>^%j1&>Tf&*dJfD3T;qDd"
    b"GHZlm7b7xh2U5U29$f(qmh`Cl`uhZ`<OOXo8L`%kHv`c!?__!Dr@j?ohqBzr%6~kZl_K!U(p=FeG?`wQOxhhOoMru!Cd=-t8s?GE"
    b"hkQatgZm#*l%+oJp9IyjcPg%opW0ek41wq9uTe4|cf9$Wg>p|aGS!OnK&Unaafw#u{_S_Ax9ny_W#{uWDo)?Qx19<2G4<vL?6*Ui"
    b"sEDBix0_DyI^C>GaQ=*Mg1S3+llxM#L*wB4WyhFQtVyRd7Bcb$oLJ@<w`X{AZF`>iCe`IXp*U$H)c8Eo6x6BTUn)DEDQi~m#0@c$"
    b">-zmM$X?KPd&{vJHhm(+ln^sA`6WSjO7QaTb?Y{T%n!j!NkYY+QMc9OIN1K*#5)osQP=W-D^Rsv!2o=GlmkpYgkfU_4G*&lgVxBw"
    b"y(Q)Q8PTPR>K0~;s7ZTZt3j`VI`f)%#Xs2Ni1(trEsj{yKU2dGDigA=)#P&J#0(E(`?nVX`*kVvK|o7`vE17c9g@P~dzlO$DAg#Y"
    b"$*n0J41mok%a*CaO>ZS{*0A10d?#Tqeqqbyk|;SIpVj9o9Qij8;hocK=vk0R#?ims94RuD&1{!u%oncL5(+t)eiLRqO;VrQODg2z"
    b"f=d<EwC-fHD`D{1_vWxVyrPv^$U{$6ckMoT09-H6y}5k7ld#?;4;c93>2~$xKd4qtyHnjnTBdg)#Dc8EEC#9kDRw#d<ql<`WOdBV"
    b"_>=k>^v>RWk%?>8R4lj2-k))}7{CoOAViicY_faPJ7n~(OZ;lbbIug2JL+gk>)3Ml-=~K>VvDUb1f=9s0sTN)40tu(rn|Jq+x00W"
    b"N~NycW)lSXK#{u3hRaj(lOPg6BrL(7DdbKZ{kmEtEeGHUJ~1w&=K7`nsZm*kU=+0NZvDs@dvx!N?X^zLn!Cr<wlFK{%Jw{Set}{#"
    b"(3h|K2?BXZevg|~{8rsTe9IF@%4Fqr2PqR7A%?Pg3Lc^~cH#n0<FT?6HbzMyq1IoEZX{0l9=ggt^OK1C`~6<Oo<Bz5=YDYi-bzAY"
    b"Wd~1Y@e6h5V8oh{Y6!et_)gXYA;Q#qSV$RelBDu9by$3iT((L&mn_A4)FyBKl=0&m2UeF$%m63btabjLe(J70H9kN&5{9>;r6F}c"
    b"y`u=Hm3;kRV@yO*Vi`c}VoKtkQ~6!%4dkt}&&ldT4i&5pl@6L5>C&p-K=;MiZ^G7V_TPK@lkN_z+CP7lz#9tBIW~6|8Feb&G*r1<"
    b"Qu?hlSc@dze;t2M3#bvgeOUH$G}SD|ai;5@aGCeQ@aNxw;fqW)1I)O03L%RKU9#EJxuJJ#&1ifmw?ibXKdH7=Ra^K`^FvyrM^HOO"
    b"Oc>vf&Ekq53M}Y9qd4u7v@F2zA%<LH<$DL4zi@`#L^6X$?>=k7dQm3#+$E|hi^L~i(doqgl)kuK@CC|zwkskSIP!Y4c^0AP+s<xN"
    b"7T=nXN^^#1ud^`3G2>{CfC*S;e>*_afFddD8X$_`-!1~CI&H+vF-B&ldSBde_&ly7$2je0Zs+FZyNpYR3EoZURh9gLO3aN7KQG%_"
    b"KZBI!Q11KbtfmLP^IbyhZ*kRf*)Ep(*M_v{SUX`9`PCyaI5{n}mwBdCWj%iGLM8rsotak}C8Wl-NLE+2A}z&-D^Hx!oG*<axi+jM"
    b"*I8ueJ=NkzSK^6UbOJ2x{F|LX+jBn+{$BeeWyH%S<RE>{r?K)$E6yn2C|TxhpH{B^{~QUP2_CMb_r(Yg@#Cpi;o#|!t<<%s;JJ0m"
    b"GEug~IMcd5Q6arzl0!)0X;QOvd^D4LqSUJJqHDO5@V=Vp6we<k$A=0+?Y_d<>Nl{}(;2mxSJOvYJQxA6^(9RjXBzZh3XBeZBuRaj"
    b"Z4AEN)M^?2Cex7sDpO#Ypp_-N=pk}`N`W&JuKFRX{LWRwL8|UoXHM@CU2xo`v+fh=b8TCGXlt9OzoOjN<7tv1$~`@=TH#jX7V1!R"
    b"ND;63(^xLN7`HWBpH9_5l4NBGr=QG02@9*~{^?FY<4nJ6--w}+gf+x7wKR_53jRxpQQhW<J}~t-6cv%`?YOuFfQ9Wryl;qQo#PNd"
    b"MO}BPgJE}~3xZe&E4%HS#@z`Uq>DUq&4#FZNbE*Irt*&i8`3#DaC;-xUHor)udnE^hU5Xrx{py!V1j||%`!6|oTLy6naNrlaGaBs"
    b"Q-2*`kb<yK;bH|Gwsl{T44gI+=^#GgB0yMZjb3|4+7|q2J91TQm9Bi-ZEEmvPkKd%!9QrMGpz@+WjSs_prmJ#BC873U+Si3s)L%o"
    b"3W!>3Dc##sXLm<sILu1nCrCK=Pl9&?$0P!yfwQ`~NN{Eu8F$7*y$c<*9?-PH2AwO_Q{GwE$UI<+SW4_-zna@QirfMmi1W+cOp@zg"
    b"lC69qAno2W{%bgt50JE4aV!BlSqn*^x_zhvEE6|F*+;j`00-|qn(#bi{EcJSUad#3%^+CkcEQtE<oGr0;117Fh&SFq*&*5Wyp^Db"
    b"4qaU-9%IU!H9BJ846+C0w)GAP`P*c1=L|AkuG`dB$QA6MU3F3m{AjB9>qsalg$b;5PvuPYsrkL2EW6P#<WcmV4SzW8HxPv9NVCe3"
    b"9~Z44W9^6{$qJ?-atdLtf_{Oq1eyNiGs4{>+=QPr>ML%s2jTAUIJ>-G?2l!&J}xIbKZ6O29zzj!`r|cH6qOD~&102Ux~U27k4C`k"
    b"@fe{qFq?WI*BrYx6#I|cp8b5RTz+lGeyVBEr;yW#X9x8!H?YTti6saGLR5QZOuj*44p7_MnkR-n!@Q5VSXOvPI}t}h@=9YaLFdX*"
    b"Ar$NAmey}f^mb4U=d2>Fr0ofQI8VAh2_s!umWeIkq+H;#?D=&67dGb>H!-LOeF0l>7XVrV#L=6?%PaHl{O_ua-ankP%Sp@&iPh9#"
    b"JVB?aHyqOAVByy(RF%Jf`P$XDK#DgM+-QTioxWqbeeZ&BglB$|U6pzU0l8%BM0FJ!{1ztBXMdojw?9T(WP^ocu`Crl)19;w87XL6"
    b"Iq6ZH<=!hUxq1?AEeCtu+K3Kgv1jA=47@L8<4Rgteb5>ycU1K)g4~7s(oO8}4V=w3FFTurGFM!O5<*{P;z~k$;|_9Lipg&8@A!Vl"
    b"&d1JicF{*>0HHVjEkN0CThuP!-bnzm@bT7QaJmfGP`hUsnzQ=h&-X2VJySP0ivnxcW6Wf+YDivB>~leH^8sP0IU+USp>~h1b4v4c"
    b">fprK@Ai%5HfR9#oXaS^3?h)=W{Rb0N8JJ5OcL4=yd|}sc}U13wh84sqyHnh1D-*G#%WW7<pnC}(7(ZF;o@1NpVY*DBtSyHcC*A~"
    b"f}|hMrMR&WQCQzzqyoQokD)iJn(&0I^qUedF2KR5)6Qskgfp7{J@WK|kVz9G1&QKG7m%IUB@R?85;}a8_yM=@`18~X$$O2PX;_&B"
    b"?9cN%bZ?}6@*a+TT?Nxr9%<7mqf)49{Jz;4KyDw>mqRIwDbY;S0+d%Wp5@=c;~wY}Khq7DUIs2Bgt%K1kF`WIGzAMMFV;W!I~ZmX"
    b"qcfeIT<bw(=7r|k+S3~zO_0cx&R}z54Us#s)hbl>h?6|tR7wq*W7{yaxbvfHb~`7NLXC)Va09d8S|*=7vusZM4@xGhi#b|xrmE6<"
    b"t6A>sz@TYyzFU%OO2cFcabJ{B*;H<xqB7!*IS|gZgJ2JLMFV;f${-~ra6S70mmA<(Z2!nSb`R+@frfR}xMxu|n!KwSw==nR^8A?e"
    b"Vg(m)Q%?cz0#F+aDShYwAbvZkumEnAFf(LK3lZ>!3=MCA=o>ZOB<PE)?FowDS@$qD1@%d(46d1!nEtlopY+ws-$r+rvJ=Q2uEB8P"
    b"8N%qk>_hj2$XdOPVdC+Fs`vOYA9hZ;&jr*8A`|OWo3kU2|7IOHCU|k9gwF_O-<pAJz2F_4lIhq!s>?poBuz-R-A-iQd&laFhjLO-"
    b"_TYUE?(ceePyd1?iaZoE-Y*I}f4T>fiFlpOTW{>9H$o=(Oqmfu*6m+TQ%i;oAG#$ZSfAyDP`mtk7lP)&!u<?!VzvXGRZI0H02#e-"
    b"+jRVFmhYMO9>^|a-}q%armn3*?0IFP0fMTVuMEp=2Ch!+%<J$mpvssNiemi3TZ2B|A<B~zEht8<TC->ajgMNpWAn~m{OR=1Y=~r|"
    b"EOtQez^*HLL%A>7|6K1}(fse_=+zsWUwJ!zl%(4js%6e5rVb_(W-$1$S17@ZK&kLrjw>n%I{1H!QAJj||9W!9vrAFv_c+44ofD?V"
    b"8fX$>DaH=S5C(2}c}%`pgOmToNyH+(#JTh@J4#ZE!YbnGccFR?Ub9S%&uxRsJib!jT2W*lD>QC+@bude<0Gr94N+lDz|wpbw1Jsn"
    b"s!X!*q}w2H8Y|_}TVhO=(yU(?Zq0S|GV%w{j$;)Q>>(@}%Vh2(zYEg~V{qmoqUo6PI}l+?yYZe-X~Pe-kk1?It%(aMB6yNfDL~Cb"
    b"7P9*QCl0s_ic2JcPA#_lPBSSjd$9J|DT+OD)=zYwi0@e@71|Yw73>CPr1j<m_1ml;)gX9tc3(FT>lsLa+F9?<(A;a$&vfo60}A*>"
    b"<Y(AIP|%Q)_)})<sKG)v>QHNv9uLMm%5syNXhAEn``Sw;5*_Ts(G^D}P6K?f-$dC-wE3@|j*cxToYD^!6?MQouq;z$!Q^)oKI$=e"
    b"Axn+t)NG3LWXndfGeQhOT&-3gxj|8pFD{~F!;IigHDESP=Ac)KNWJ1~dUSg#?w$H@-5xhX5GFl!`LYRoV#s7-wMrGXw=sEX?G%!x"
    b"T+tA)_-Drm0s>*HFZQ*$VXZY7s%n~jcnz8gA8Z0O9iaIHsHsJ))|@|mL%MHY6gtT~Ns*ajPW;5&fc*HyWx#93|3a>G*iFwz@xlk)"
    b"Wejq_h$tmV`W<UcFOYlya2C@XN%}UG4fE`v^%5P~O&eYn27&aysUjM^6VB_JxN>dS$=}I{)zY!vj9O3=PcgJF%w4}i!Uv2p7UwWu"
    b"IK;}O_Y<&~(>x|xfr;(4pb?k2mEkO!cFQ*8?vf0ap2rne<Ml|zYy}|0)z&=QQKDH9o}oJa!UImm<*^jm)9+)2z$K-4fjUb-3@$Lo"
    b"ZXOuWXm-_Esz!6OGQfW2TiN<AtMa&y9fWVYm~_ALk3S%?sS6!`wzMXgmCCxVGtRI(mPsY1PP3TJY^X%TeX2Wduey!tLcV0<_s|be"
    b"zaHD>p@4A7@;9qk<7F%c7E;O$b0+U7NwkL&*>)x#;w`jk^8KWAorL)p&^3f#v{Q6$2@Lj)0aIAJ1Q+bsAMFlJ<bsq@piZpUT9X-m"
    b"kvHe5k%)tJ(L=vvQ9Eo*2ZC*@a(<HGO@K{chS!ehUd+zKw*adZLDpp{of20`n>g4W_=7!26Psg+6x)<PS6+`zWrX(c637XrQDSCS"
    b"!K%&j(Z*Z`N7@E`hy~f2`G4XW36n+srU`4(cf`%`i)cL(_e6Sc@NFPv)hUAozDjSD>OwraIdLwRpNTPJ<W}D0NEqRmNfeV_@tZpf"
    b"N0y(UrJoW%dH-CgkFC;GY_!qWFCUwV61FNBArpWy7I5HF9-q8D8SKba9K$(vVJF2pv<P5!ASKsBfQyzHOyBwzL*Ohcp`{EGk`5_="
    b"c<Wl=tVPC*%ec&U#i;)yuH3A(0PS2#KRcyDu?pw)EgC68=YX9(=BTk|$uRVClFH^;7i~yrEgN($Ne5ke_^<pim_9sl;_Y!Ab$71)"
    b"AbKlEq?6-#*cTQ&fm6vwdYaiIC#D=%BNb>4a^6QW_UA~PXcmh;2tVZ8b^KIoqd6O6Oy9+U;%@@7BRhtfdIneDcuMjAF;f9xYK?&5"
    b"o4Rngg9p?~c_7%TJ4@)fzJ4dJ(3<A$Eo&p7(zOrtpc57NcW=>_9t(|i@vT{NhKBkDXd))@*2d(I%=^2a2XQ|>FOR3|!c&3+qsKre"
    b"ulH@SIg?|$S8UFcf^+LA)NeXov}}*PVXAa4Y4Y}6%q_e<jW^N4Ed6e~&l^xJ2~tZm=!}4ImCyZ;IP{vuhJ?|)uMr@gQRDYFVLYCw"
    b"++Sy0v$&j~d1vy3LNjAgKSWyxJQ!o5r|o9)W2SZ<#DlQIqB>$gg<IF6wP+>_Rdwi@yc4AI=Jhm8`u1gO8V6?RdBBVaBjK*`6~!qL"
    b"EZGEeB=(FlhQ`6u@SEAY*m1wjX*q!%oudAe(AxM7EHpq7K`Tk*y<%gVf{1DvmHUj&EpTo}Ob3q`Knld)B6c4CM#gv9kO=IE(95JL"
    b"&I=wbvvah8rnoQr_-(Y7UZzo}jlJn0DE+I;5j|<9Bp_so4XJo8wy)4%BC_TQ>1tTz<li~+PreGe9?dep7aR4|9yOqmBvB+OeF>N|"
    b"T=Z(hI#zo&Rn?uV#-&HWrp|Y9<4=ERUofxO&##QuXTqifs(V)8iX5Y{iHSUX?k46O6<OHCyrj^9_9V{^*(|eWwXBuguqmK-rce+G"
    b"sP;Wc=_KH1==@8?Nue0eU2h!#XiYB`_J)aFj4^c@K(eVpzWZ=rrLL<8a+5*}U($oUGhD|cnDl0MkkYLjPHoD`^%a@Q>W{v!kWHgd"
    b"C9WggN_g5|ou^xO!oUHG^xW(-%s&By#~W6JO58zn(BpMb<PO<jP<pX5OGK$v^W}oYbkNEXn`V2{7Yr#)Um23P&F^84m+VXG`J9s!"
    b"h~D$IFdF$O-_ytz1kg913R4N6<Cg5#-i{WdI4Br2eKLJN{=A?p(dyK>jS%0=NUk;_z@#gsg~=Bejb22U2<yCFsU6N&@p_sw>l=`0"
    b"_UN2oEL!N+2O2DGe#p)s(G<N_@(K~@LS3%CD`l+g{gOq^%~Zdj5GY1Z1_GQuYZlAOK><8N&}2n+EZGN>qldwWi$?`z9nYHwLWZ>H"
    b"Iy}eR?XWW?)1Giog|S#}2-O<>tc%^;mWhORirznt6{eb<da5kFg=v!lhs*Sv{^n8cEl9s<Cg&1o8jnM>H^*yeErTzqu-7*Gl-J=~"
    b"H|I+uJE~_w$+KP}OX$G!lpEK?N%k#)G~@tf2yN1L#565#IZMmXwH!f-yi3G2l(>qk`6PSn?{bc)Zt*}Tt&FswZXX-I%RRn_;enUi"
    b"@OZFe?6y;x(=y{<j1c&hB%o2|aHu7mF<tsWOV_8Pw52*U9A3vPy#o<@B0MBwOC%u?OaR<E<(%-zg41KySK~$JU>SnW2i|7i2-SJ^"
    b"+Ju|5cu>{IlWJ>eC!nhXm^{TBML&L=?jUUSA4Ch(T;tI}L>-Dc->?CM^0C&i0<O8y+Y*IJXa#7)yXskDBL@a@^oG5e;^}0`y}gEL"
    b"=dAXZu(9>o_Y4L~gHiFhBnNQGV32+uwjpeiwFg_=dgg+3wnHF()chIx3rPjwQWBh;OnembX<8agmNyy(*#8i}D9dZMY2fAPeH;*M"
    b"<tTwXVMCK282hdwn_3SL32b3aS>BuN(_7Y*EIcWJE3R3R@nH0Bzq^(h<bpu%^;jD*awRkArix_dq*-ADeQYSt0zEemURRvT=P(9y"
    b"fPg;(jg@Upzy<whifT9!xXfIi;q<YmU9VkgH6-2%o5c3Ia~U_oFg(W-nb^E!XD+dAj7@JqN$xm$A>8i6BOFguZ(Uz!v~c2C=G!nd"
    b"N6{IXh)81q>VrG}5m|4^X+~d>NndSzf|aGW5SPnt9Tp`aHaZ%@CO#XXb0SGcp1%nMUsbx)ly@q^3NT|U9rTy;RDW9Z%c1=2;O8mY"
    b"+DqkjbI2>qDP%>I84H*e{q8pWA^06|T!PdJ@J^?$5Me+XmW19;k+Po6FH_YPEFzaTy|xMm2g-%D6!Hkb%Vqb(Y;l~@#WDNrfB7}W"
    b"MB@+f6<^bsYE*rbm4@dX_19aiiVLxr_N$b@@k)aHK1b;O^)^%+U|s}VYgeDde3fA3VEPH%AMsuZuYs-8)fVr|6rb&FFx`qod3H?V"
    b"`FdwPJv(c4^H9BUX1IG#Md>8a3V6$=1$rDX*xJ=(bPEE|it&1eAvpJ(ot2}SI*!&TVMx=7DZu?-J#!DGH8r!rSl2*Ol8neU!BhBB"
    b"?8R2whNVLGmGQM{&gIaBNXL?V)5PPx<x|yP#FtjdLFN0DFhWc%<a~~TEj<yi$c~3aKo9;iBIp>f7bh!8^w`kJd3Y;;aU^E8@o}DV"
    b"C1-I9m7g_1+}htBZ`U`}Mls$#dyWAv?W#vx0$}jU`GiCHOGp|*u|=Q?&Q^6yrk~(v#AFQgTs#$DFA@y>{0}#15{AI$g^%B=iFdAW"
    b"gR%AaTXr{+5jSga{HQUSUUJ3s$P~P>5weD66;q_Yn+dGn&U=$q&OMchOlBfFEtfR%uHMf`nT8vtN)sy}^+~nY92Ux^YWGHqAa(g|"
    b"c}hB(ws#AciwPeli+Y4ycZ#q&E*;xeFSx^$2_G)JQY|V&egs%IDLY5H?BEz&)1aq#4P7>2zn(a?xFv26_!E@ls1X=H_W2b;XYmMX"
    b"<@0=I{t#lHzp>U2E0%d!_kqdK+G}NJ<R52?b<j7Ml0<!d=4YaDdm^$@^mf*Eb;{3MevWqTx2N})1Z1^0^=JYZuHt!1w!Bvr$zOe4"
    b")7r=P@X<%!5N;tLNOcc1VIs-AKnL{b99Q>(jE5;%%YLfW0vV%y`76hC?fGVjpCRr^6YbyvCoAQxliz({-8X1~b)he+??x)&kf-d2"
    b";0)r^|1lyeW#KBG%UnuOy>BwcH7&UtZ(&<~ru3t)|Go0Q)0TYNhaI~yu&if$HpuJzX91W};)POc-?$`PWVNe>sxmNsMh%7Y=kV0+"
    b"8r7SV$$qSjR^N=B>QBU{Lygn;hM?%#K+saJ_k@9hW(6k&vbp(I)u}o4|CJGGUA!G$Dp;KI4fT=+W$)a_>inZ*YMd~FHD!N24P@AG"
    b"p-{bUCe_R#*Lj-=I@fgOkZLS%UhTr#<CU%}x|D%aaoT%qOn?nrDOZV!^kbGItvbI^cY@HCGE{Q%KVK%}CrAF5fmV1~jQ=;CrUd^<"
    b"CDMh=F5T4kcH=djRHWdp0GISVm?z%_cy46o!+2py(7tq|C?=yLZ*j|c(FuH%3K7wl5KD>UQcIEk5WryVq<FS3NWdFmn>e0Aff-_b"
    b"t@%)1fXsAyCp9k5nQ{Iv&<>+lxi=zy<i6*zb78_ce;JS%bQv5%4A_dYmm&`U2;CqZnkD>f)w_SE%R@m^<_7%;$5jJNuS?cq^SC^H"
    b"A9SuBanlD_n4er2><5?JeY_3grRv1c%+_@$?3p%|t96KGp%``3so?&5TxPbyHonP}hk+vg$52Tvm_L4s?B7t`au<#Lq8Js<S!}nu"
    b"=`W*@RzhoIODNn5HiTn(O#y<f7>_pbVsGkGB{ikXLbGRr(};`p_vUBV^)`@4rKfO*>R$BrCZ06*QRK?zRzeFU0`--0hQ_;4_>=*8"
    b"o!9|#D!aS45^I+gQe8kLKvqZ3;gTf%v2=?zIAv}NeKf|*s$M>D!rv$u1QopXcDGGkV5rEUVnB7-k4Sq1G^^QqF;OuH-wBi#{Cuox"
    b"8iFJ)EAWj<ngoM0zOQbGQcc~M*hOCoa@>0US+nX^=|La0jeMO~qo?{(Q?x#p>)QPn;|?W|OlcoEQHk5?!+Iv9c~!|F%jE}TZs|an"
    b"6FLIWEm{P0dJ~B$Lt0e3n(#jR9Ps+j_J-5}%7E$1r|d$9S(3zF+I!uxt1q_D8iGP#eaH*)z&Fpc9OGpSVat;q=m^C`+Flg_X!}t`"
    b"On7vzSMf_UnA{MRCMQ)>YYy_`fc#r5fyziNWMz*dP4$~r6nhO&=Je;#E@q(qQZy#vXR8I#*qy>UhYeQL)i46Jpoi#rMcUaWZ^$L{"
    b"=Ae4!-GX|7>IM2O@}r=7D_8++bU7OEwdT24d-MeNI?Tt9Lt|<|Uw89P<)p5@ly#p!18o=b;Wj`Pf|aylU=&(IEhGDMfD!yO;7vM|"
    b"FCJvnpC29c0JDmMcWwNHNtWyJeu43k$qONYOUaKuZOIf#QCahc<*V5SdAw~I->hGJ-VgDI<)#hbkL)BL#UY~62mgyb!e3Un3*D_)"
    b"sI$=#>r%*o&kWHAeH>1&F-e0Mg;6tPJnQUoa(cwHaTn9El^{-B5#<>rvqN!Q<&RbHoPS_&y$(d{01d4ukZ_>KiI<?7j5>P#-Le=q"
    b"ZpozcS(#aeR_D=t89)eZHC(8`pZDF9zZY5KfoO)H%Sy0wx<WE;iV-kSBGDs(8{F`6yO_MJj#w+VoEbwffXQL+17@Y)xYzQc<7K(g"
    b"wjKOtM;CHgGR(zMu!y6lc8EV+mW{dSoIe#X@_F-@GiD$8Y1JFvJOYr+HqQ{1v33y-Ua79Od%cs40X+f`hoBBR*(ip26l;8sI?j>;"
    b"n*#FpCPo|#LE4wh-gR^M*Np-|LLBWqsvtoYRk?tuFqx5K2hIOxlPW?Hv#+;Ch<lCG9&E;jDL-u5XAuq<KX%Fjq{jMj`b-d(XBotw"
    b"VBFksNTNv-Oem+HZJ9+8(|^sOEhTosPD};2_nr~Vu23SBynRFYpmyfcYKd1}k(7UEvOSC7-zON?&X1_E0hVMREloYKc#Tg8O%QIw"
    b"|1|CPN@1&hQNL6M0Xl(GS!DcPsC~Q}70TX{65gKyXk&{jG!qvf!N!NX07SHImla!ivP{-#aFMJhhHzc<&xcSIJ5?k^uF~VpZH<hX"
    b"4%iZ_kN|=s6)D7f0<Fh7qA+f?tck2JgO*6#O1mfne*1&vOnvmOjWTp^xBU$$tK}r|@Bjq91e|VXK)3p!+K4{&>Z}Xamp@E~Cqduv"
    b"mZ?e%w+0EmatX<-`FZ)U-G=J{JxVH+K$i{|jCa>htqg__rtGv7l?9X&>@n6Fy4jGRleI?78qt*@-A-+ZZZMWhY^f5qUqS0nI2L*&"
    b"F66>hJN};t!uTX7QVGXSahvTHe>&l@mXtR6d@KPAiv<;;(VtKkGv6m<_GTS(MTteAo<Y>Vn-QvF_KKXEc)fgvU@9Y268Qpif?*s("
    b"*po#)N174OQDMxj%w?7JgOcW*q=1=xCgoIH>yUs_TidCGt{tXpcKM)x4}DDg-2Ec_ynbzP##^wqW^ehZVu0AD`HoIic6)mw$X&I|"
    b"n9tYwU4<Q@HVpqLRBhr)C8c%SS2+K1&<bE*IV5}^!`*z%j(f}POar&`Oog{PzD2l3gu6zCN#LD+r~4WOLpH0Q2pr`*8JZGErn_Cn"
    b"{ds6XLb|=Kr(xhUiNP9?Qi|=?<0IdYTLD(ZGZaq;I-%_kPhKwf2OwnJ*k>t;L7=-KZHEJK=Gxz;Zgt7KsHnnB+A6yt*5(g5U?<XM"
    b"ZnJ)fyH5kX9yBHM^a7a(;GlEP>+86zVFy^$6(ZAvMELuO8F<7@GRVSVD)<2WmvzofTjt}+Y@{jh?l6zy0gCA9FRZ}=v`-t=MuY7W"
    b"3#)6{T#R0x%NLAII=Agpv?vh1AVEJCps>P|x7nR=nYjp2G{)0B<hewp@I5(gSS^HEa2PtAGoW2;<v3;-YUYk!IgJJDJ_d|DVd>@0"
    b"<g-Rs2e*CMstc$XOIi4%I?XL*r+j$b%zt={I^EvMRoLoi;c^tb<k`~ct@ofHYEwa3%{w{X>B5bph4Lu_N)bvMhuyYE!nn<HNm<*;"
    b"y25zePd_7fQtfBCj!t<q=s;sifi{Eh(AFCBi4h<xg+nnp^YUZW-Rb7gI3oS_K<wb%5+7{;0hg1<u`vmt%G_jGscZ)=sg}U0p<;k5"
    b"{_;dFnolZ+o;7LFhPSxS%r-h#77yDWWsJqW+IeQ;D=r;)*9%m}wc=pQ0`z-4ns~+0c-dn`EKn*L{Uko`u)3!OyzPN*gV8UT`A<^1"
    b"%C^&u+)9Yqon#u3R=3W-2r1q_98aDn$4g40y`DMBm2{R^^YaDD#KU73487q^#hIT=IN%JOy<nlvZ&u@^Yu{|EqrHBJpBMp(!3M+h"
    b"y<X@Ef>HP?d9V}R!ph#`xn&`IBM}6e0vSb6lp3(lf6T`z%$Bd3^ND~fBX9{y*U}UAY2l;z%}>;Cls`YytlYb-aP%<_l{gQ}6Aj-("
    b"&QcIWeDwt8jwF{eRWdmGRiz<p9zS<17}SC41q-y;0>4pOXx>w$z}}4a%50P}1h!<5JIWQfTa;5oc)v%H3+eKe#al@2(x}d4bEXA7"
    b"teHHHWg_~}{jJlv6(qd|tAwgMQczjZbd6g4h6R^o$aD|=;_ZN~$gWG(I4RiW)>iG1fc*{Y!*s}d#3YpUE1)yvOhz`(6EQ&N#i&k_"
    b"o4DaoDmii)18BhE3J3FCmpv5}IvdIFqUlJ0lmA8gr)W;21Zyzy@D)-PZ~XD7a~HNX`~v)A`xy5@tD8&j*x!l(a3%L@8S&pYbg~Mm"
    b"<W`y)EMtz$l!eFupebK@=a^q3)T4lDmL}j+HW;}F*wB?9N3VnL_3zt$O{^JMXDtIknt1X!W6L4go-2Z#lb{sHV<QKzLH_@Xv$M&0"
    b"5T!VM{I#j~@W3tKh?oe`B_ZP;9Nf1g?>IMecZZMl5_QQ`ZO~)(B4sA~z$Chh$$h_Nag?-1sVvv!|C6vXsI}Lt%5jgSBNxIc&H;W5"
    b"P@$rP?kKw>pM*s&9@I-N?X<@x9HkpK7XvvL`Uh379Q0_gn!-i4=`*gRJGDCgo$X{9BxOaws7oFMs5GF2ot#z1?_Wd0<aXF^i0ivD"
    b"U+W*+z2bogL~7vHS|w3k%F9-<y&Xy?2MJ=BoSoaf3>_lQ33a%Bw#fpJ!en60l&j;iOCuCJrmIXwBLn=qSW4+IJzy3=5r03X0WRo;"
    b";QnP*JG0gXY7)=MOhUPq#9qEbEl}lid>?Ck_Gt}1lRBO9t3$R_Ydn{`!4(GN8FOjr(%jD?fWdX3K}7sIl(^i1f6sDPU@EdZh1fOK"
    b"<_<;TG!>SuW`pM2Nr%H?RxQ3q?Et=dQnrT3;~Q0bIP?Y2=v$c6_8h)6dYVhn(h5x@sjOg+e3`ew4~fIYcVs5y#53{Cht<Hht9NBP"
    b"iWRM*n3gf&<BKHt6YL+1uPIGJwSQ-XCI4cHH%sIOh7W(INzC}j6s8Mj0%n=liIgv@<&1#y9yyH6pps#BHADxT#Y8J8q8Q4y0nG?_"
    b"#x=&^p){!bSsro~74rJ;ozttx3Ydmy6WHfOr2N)%bv1E)(ew}!uO;CjF=HjtLkOAO7ko>XP<HOzPi9|!RJKHoAE?F@%hfPrzv~K="
    b"0zGPe36iX(UQ2g~5l&|SX*3~ErhO5U=jy)UZL<7qr)t4IQz-<}<H<I|W3Seq$}7XKsL(V5T+Qf7kYQwr%CZimonkpsLPL(T2UZox"
    b"L-Xnsd+S_`87+tf;89~nO-BFEsw5e^JxzU3PaZ(j46Ja6LkZrAOOgDNOjiu`$NRidP{S^Bc4=9Lo{(lW!pTc~z?vS_BlV~Z^v4_*"
    b"6pk0a6!r6nQo**rcYSz?^L@RSm&tnKnSGAi5pcN7LF5~bp&3=4pP|2RF#f`=EmNk3HVZlaCxR=p+9Xi}gEW`C>ojh_t-xR6Z!h<N"
    b"<wW@^?0BX4094cEZv@gu-xUL)oYcx!Met%=VDtJEf55?z0UPu#oF?`WwqKF(*aA{x2r2!S`T<ORZ`kI;Mdv}cG0Y+-6DGlPcFMVn"
    b"nWmf|8?HU$k&u#)(EfP2ht9xkBa7uYIAm@W{hHi|Us|@a%3fdvpEY)KMFJO$HVdl$Ann5`<2Rj;m1=%AtMX57K>ugW;iV6xK0Vcu"
    b"idxP^y~9DNaMiidJ}Y)mAdr;?ZB+i-J9m2JY*hZ~AmQ=Q1h{d#i+X-rUJX3<U3OBE7iVY9!#8uP%_Te!EPSI-s|P6N{-n<C2x4XI"
    b"&<0n6DbQa^YF$bIeT4Cb4*{UTaw&!GXYBtQ<~tkW5(rfU{=SE;eKFAmHXetiA^;&&s|tDLfcF!pyQ-$bIqMF40H!T@CuPr3n*pJ8"
    b"m5k@_eqitD`q*4?sUnp;AC`9T1WzCx!KnU#?|X7ua0jTd{wZmhDDj%hUh3GxhYQd|md6g*PN>M;(!8?_1h(JS-3@f}V?qb9d%<b-"
    b"J)Wf1ZJN<}@3E7N&4QOr3AGgqYb=8ziHwZ|PAIDBItN(!U)x@!??tq@_EU_4$Jy^>mcljWXghPxq2B6Ra5l~!(g{=EInu@<n7Q86"
    b"3aEzPuatEEx&LIrKIseSCtd<ti6kp%bnQYOX!U+5GQfeBci&|J_G1daMW~Bid>5+<#tqLCXi&ulltnCLSS6y~*yepZFq2aQZbXVj"
    b"e+wujpJ!j~IU4cRQ`Mu1@4slzI4&NLl(wKwWP_IC<@H+txzW(tAiobQ74@k1)LY8CdY3#^g&CH~W|pHB*zV}7ZAd%$BZeyv>AoF#"
    b"08hf}Xs4>cbD%wq_ONoNX!qO#6FkcYuttkA2EeLWri}AXNt1s?QYnQ+5UjPXYYnTOkg@i|4wp2J+q)lelxjUJQVq-=L?x=#USh6h"
    b"`t-u!e-f4H1f6Vm#~WTPR4w7DKZGf!$|XG0H}e2w>gkJWCvNNBqRA_(4Q9gsmM6N&6(^eM$%>G~tCa5N5FGjl?f<6PKW+92+=~SK"
    b"gusBrV$#`srJcjpV(lLpcbz(O7*y+YMV5{{3*jI6ZlemYFY-X`sSKiKr@s#l;H?W=`lqk#4f$l32(c3K7xxA(ZL3e)K2N7y^EV=1"
    b"HHG=z@`vNkVm}$%S}gUGh=chNiMHS)h<q^>(@2zvx~4iX$*!l}6UTQo$+<YfwukmsDzoQUt934QfB(PQLM_Teb$JMnId*nqi+7ld"
    b"fl;YI!+1s^JG<>mh3CWw+Zv&d*t1TBoK@Z{V~pnb>nz>BYRDnav_n`(DW4$lArCZ{q3_>a7dkq+vnr$e$Wv*rAhkuk;PpP%Qzr)V"
    b"0fL~ifa<c?oGr<m{tk<K#psK{86k7P(LojiJn510${ZUe4BhyRgxICWHXp0E<(TS_{3PX21}8e*Ay+U}S2<7T5CIq82(3i~8&_{&"
    b"`&QL5dEft$fNCjSjw2w_Rjc3~MCA_3uiy0fm7iGRJ}Q`t>_AU7A@v_dBcwAYembd)1y#zut!A6Y$fG<vNunV@9LVZx=KqHhQ>EZL"
    b"`48v#p{h~^*Je}P8;OC~@o`x=-@lxUd=G{vUBm&~IF`6duRd;}-0;q9u(quM^#zQfi%KMTra|SFPde8c@W>nPIJA%B4utl#C+?q3"
    b"v1JIY*DL7k_JQ^#J=-%Wo>hq+SB73OpDLf7dd(1*dP*DH6Z)D*?O?I`1>$$<|4F#iWZsq$mbGl^kcpY^d{Q`KID)rxc*r0dxr>d("
    b"L*T%VtGlT6l7#J}O{;T;RlcMJ20)nMqt%Fc-D){y@DeeTjG!7Yy9wjb7SQ36l<D^dQrwntoxkD!nq&on^0h?GLp*%4(YR<LVdGYz"
    b"Mv=2}TX+uD%(>jgJH6@-R1e|~3+5G1VKSD0M1%T?Do0ekaVo@Y@WS{!5EC=?uK*Sm_>4_w=(}gKeuN<`lI<o-YVQb#3y6$~ypAx;"
    b"()n|D?3v(E?0f3jIsem0UI*W{FLTJ{ktOrcpNG8D%-aagvZt@cBzTciG7J0(qQQF7&!=GXXC_aWS*aGqRwmf!kp267Ofh0Rx|TS|"
    b"1=>tQOl{+=T%0R`kpw98%PP~BXH$xBiQz>rzK|urQyJaT$r`GA#w?T;zYh{+)`hYP?Tkorpu9ZYV79%T6q5LyazBYA8jkNfE8adX"
    b"Jpy<r-PfAM1qz1n@H91_G^p6mPdZagEeg-Lm1dAapf<eZkH<P7f4mO{ggTD=HuhK`#&~I6fTuFZ2y%Z?m1L5#4F5uUwWXa@<$LB1"
    b"z(-5^BGxl|G`mK7NijY%d-vF6FAh#zAOxhwOqZ7#-}knTQSfxLHHz&@W&%fwnYlsaR<ttW_~_ME<kmDkePV**`F+N^Ck9Z)gS}b_"
    b"Ymi$n9oinK#uA9NW|+gHG+@>J)%kfrdi{Z$apf$Ic>7+1#!kLvgM&9>m#(THG=0UotK@2>PEjY{)e{K(3>EZgUI1wuB|TDOt2j7!"
    b"Ua!y7(4*c4rxQiA*$<G$Q3Lc^RXDIhynOKCWsK0OxH!Q^1l1`6@?IM2bi(hwRSbC-8A8fa20d|hb~WZ9qX6z};F6dGBYe^<$?R_z"
    b"B-EoBd7Af!0$qg)7w#mcdRD>?hBZjRu4g-Acr2~HKFoQ6W+!M`y3w<QTim^pfQsMht?jZNg;~$4a+Mf4vKQcM>nvHjIBaL!Ke97z"
    b"+7ANPiIo!|1%)0oh!aYqujDwewoV}enaR=7YUxF?*gLK|qP<2|Kb}6qYbc6YFg3QN!*|~E@WLVn#Bs`iCp~j=GAy7y@7ixdZh$}("
    b"A>7gccx($q5}eOhs1)DJcCX2Lz;_M_Ln6w4#21Hv$7}9y4{b{l-c|(&cK3~xp+N?RBlbb2>YV#e;gIY2!XryC6?Fw}C&Y5Tw)s8k"
    b"&+@-0_FCOXHb<KuZlIS@D$81(BF!PmaNUzeZzD`l*}kpahBbuRi&U#=Yy_vKq8_r$AhPtQ9Xed14D$DpOZ-fa*mmG#b|?hxlcPex"
    b"ZzJd4!LEXv8&xy$*bFCbr|PLt{)RTV_C7mzvB!c07jc;L8zGFz{MJXbcjx!Ce6}=N^)>pXC=2vJIaw51SFswP37aAl3%?GctzJb2"
    b"jb`(+$B<yLf7)VGL7FG;YdHj<b9=hyyn@&kR~66+d=1Yk<?l%t>(X<9M-kNZ$hJ0Rn4?aoT%;LR=WxHiz9j5l4@K(yGfwD7LDM7s"
    b"fnMmMY+swFPD9z4ChZN!$SHw1S+v|MAy5R<f{aQtZQARvKM%W$T>%P&cFvq>JnN!al$4N9vqjw7x~7)L;SZC-wWX42O1Ry-R;a>;"
    b"w0%~o8R}?pZlgOE==(&pQHCcAdRBgF0V<a#?CXJbuNAl6tx_ad0zkrCSa6bFTf}-UpYuSCm|8y@qG744!Z{gD${zWW7WPG-c*qW;"
    b"pgDpDQ*ir`jlvBw4!@1OS3cqT1#4krh!3gp5x#<4QmR^`6MbPG&rH7O!Pnn*P~&P38cu;URMR+(bO~P>7{7b$)B4$Nrxc04THrMp"
    b"s#y$JMHG{9ZLfW{*E48fZ5TPs0p_;t&|BZ{s^%r+s<7qcXi=M+IAaD=jNfsGWx0V6e$OUhLgY91DkadqE3g3FJhE<;4~oIaV7hp5"
    b"H-_x9F1<ik*0RGuKjH4j_ud4Ze!|{>=P(c=@a%92(eyYFJ0FEiQ27GdnwpvuSUP5HgXCRT4_r94k813<sqc#&`9gU!)6Fl+Grr%H"
    b"3AomMl!&R7$QqOOvBzDOzD%+M_RzB+{6|KxaUiNop3!t7RLgICiDe8;>5CdO7;bKy(U(vE9`CZfj2xhEyfOFdF#QcF)n^Lz>D)7~"
    b"VA<&GHwcHDOzxx`{QTcfw9~g;<WrNAp0`RU)2S`ns_{aS`$i_BuSqOov+lYcU#dylRs5Qdg%gB9dC1Z9LUV0Xf|5Cy%=r8Y0GDqd"
    b"RU^kP;v{$3aWIBUR!RUWGo2~2fb3t4I@;Q{(C}l<#7M)G&*iK(i~<~XU>HrkHhm<nqqOivHjf`gqpY+2MG35*q}oTkE=)`e9h1+z"
    b"eYVgyKGk2fJykGlzNf&iZK|PbER+|1j*6%K0*5-G^I$0^Y`#lDMus&34HF7v&!H9?lxS@9kTKCScJ={5atgv?;tu1XE{~c*2zuCV"
    b"*}Vq5v-Z(%ar>}==6PnUyhTD-IYPecLWeie7#EoNY)fpx(}b)IHKV;#T)lY~`*dzb(zu)b&l0R5%#`gNqSBmSfu0Nt%8Pb>pJ-is"
    b"Xz?o*J`{C1?4EQ-)A=ttt#HZ7ERg$k{YGR-&|+g$7})M^j%gSMZUx%W7;8eMHv`&^7VfRVtHj3^h(>Z@o+t$XV35^nB`aqB-*mDi"
    b"6t30FP-%<++bFec__23}>b1W)TB!`7JQM|9VUF@!+FN{tTLOZB5y0Z8(38H@u{@e8>v<e`bjCL@x-L6nRGiXgK85Y}!DJ-R{<@S)"
    b"y*W;c(407*ToOprI~2^#F_!>1ACoi{!-+v5I)`E@ij+ZFb1swfFiq3z$$}{+wAwHNr;x3C{v9JK4iyGCB^iiO|9xU|eWBOv0wPbS"
    b"9U3E%coCR1k5E0v@lOKr^0<vt&ah0OIAv@3yD85Xwywm_l)M3(Ol8oN^*zXz;04sLd;(na9+}H^duQ>81s?3B2iQtwdC*{Ycw;z&"
    b"pVk0uz;O(Koa(=w8oCweX^t(YVmOdMc6ssP2|OGEyv(ZQD((MhyxRA}dmBeP4dXmRa7Z^s)c95-UoWl#?vU^9eIH5%?naQcsCQ5#"
    b"c(fyy3^PHk!qbZMY#f;=w$Lc01bMH}vcrTL*?`csEeesnHv=)uw3o3ouyySbw7N!+QR%|=mE-m}%-}(*(?U%`HqV04A#S-%R$2nY"
    b")?p+OzV4cp<QTGB_{qTVT10#{43X6PD{+=rrGs6LQJL?Ba(E#ou?4+Ms@PtH0WfWEs%3S32p5-qOe^m01n)Pfy*Ymwc?0Jj1{uf#"
    b"l5$WU!v%ooA5r;@y9>s-YG266Ia+L}kjfXir<ctPV0A!ezl=S#V252sM$Mb`AIjvAZ*TA?d(vJj=G!%0*ioLWcK-hx4TFrb=*+cv"
    b"@0;~ms^Oqx0N7}w#n|otJIW>`b@kb^j5SpFa5|tl;R)lPsh|^vNb|(|)mnd5FL~Yvl>3N@hf2L^%fOc0naE|qjG-OOYq*;(b$(WI"
    b"3(`dzCaYWW<WByub;0|b7UvllOpc!JvGrSN34m|5frIpOvB}kdf!>lNb;+4B?N&FdJ3aSPv=cHpiaS(34Y1r_tz1fj2J~tVvx)kA"
    b"AfJrvcdhW?D+NAk9<37yX1w<vk=S!}9!LBuN_tC|v7bMfoJ6us9Lo1(I|g9iO4qV3E>uaIHam#Bp{3}E0h-ACiET#~kBgN;*5bBO"
    b"fhCjSk3@S2&?>s~$J!q}O!!(R!q$=Y)<sCZ2#T%0Rs$t#d^mjDiIQq!lRv@-k*H&tXTjnva<Wmudc-0HXVNExBA_Qt>5NnYO{s-Y"
    b"feRc$Xh78=hfR4kc1U1&p@+Jo+*#z;2U7k`bM)RSP(INjJ;<MMgmQf()v@WvP!SBvIrft@d*k2kQ~b7IKVXX#wz&YX^ye{U<x(~@"
    b"pmtX`@NhSCg<YF5@$5I{RF%mN2|8Ja9tQuedVR7q_<y!QN~Q{;rXLY_auE}mD%*NS2`BOJc_lqX7N*~6{W@!zZvd^-1>tG^hXj$A"
    b"4_l$pbms!kS=nr@LFE&(6xslDIG*)zxyG_gHPoLyG&ZRDG8EXO2~Ux9T=z5m1IVHuuwli<J*7vzI-Hz6@u#NR81>87E+j64;KXE2"
    b"5AfLrbJB5(f2KvdR5ZezqSGNPo}lz$?me9Fu;@QWd~bK~^ls6xTt`Z=ppt=N(usWtwIML~=N;6G6+kRBqPNRgruwx@!*|uqFI!UE"
    b"pMup-!NlDn*UphP$H`ll%~RKTv7>E5@6Db^F@QlDB`8uriz)daH84le_POtZ@zt&s1so;2Dr+K^OHS@ck|A53ef@1~X1dW(m8YW-"
    b")!p#+XYIbXh{<5_cDRmvkaRe=o^&TBKnSO12>x=1QaU+YCB27)C@ZO1NZ|SdC)Dk>E<}zegCqy}$siJ3*Yvs@ZW46LqP8nUjR`Yo"
    b"$Q)92v{2&{9kQBBHI5vWW<gTs-0V_lEVCqu4-#DI$VbabkP$0*1k9BZc~SbU?rhEI<cXfMYaS0csbxrShKigu#v>u}*iOpn%67X8"
    b"9ZO2Y)R;&#56Wm6F`v9*qnJ_EofiMpfex&97;I0ZTrWz^;zbL|_)7O$?3Xi8XA7>=S(lPt3g7l@X}8{dzWKZD;9L3tAQdtFxCFkg"
    b"UM$8oxNV5Hd_Bw#yv`P$n787;Llj^A-pz!36#Fkigc{t=UyUMV=dZYli^y>pJNusx)x_ovx*BRhvU-sm(QT7hf!7fME-p=B84Y}b"
    b"ZwPDv_SP<edT#chv#lJ%?e}8U^N<LO5(jb7OOeO4e;(Jmm?xdqG(6Acj<P}c4gYiU@I!lz7Q}p3YvxXcup1R=efV*)qmM_ClP@Q@"
    b"^5wyaQIYunP-CN$)lN5TDZ|8xntB=YbtclC)v}fx^bfEmZs@b#aw&U&syCk`L0iwi>^VJxP_I2O&?@1t17$^R=6M{_6()H6gvV#7"
    b"DyB?&c!u~!D<r3L&t}^R1L$Vk_8OL>shfR#OGeYT0S{t(NYG`wXppK%y=yDg9$`b~xq~7q;pbPrsxRz2kmQc=F@@eWa6=2-2XxGN"
    b"aCEJf47?Vcb>4X7O2c?$Q-TK>YZH%V%%t?iCM6CmNbY>C%pvy31ivNtZdRKbYwMSu)r*WR(^T~+u^VDIFxFB*gO@$~9D*Hb@piQ&"
    b"u2oEzZF!M~*pME~1wWNSR7k$e5cr7kDb6G89HBQa<}$vDgbB*eBVi7p1B2`dkvqr!br9)uOR?H~nI?c9GF2LkSYTL^`2Dn!^79u<"
    b"L>d;%>~iZAF9`t!5QUXNn-Jj|h4gNra%H3W5X&Q%i=Um_3;!3B@L1FiEHUOSNBRjIcmsc+enFR{J}PsnRooWJkFKqi0ba4f1)*N}"
    b"*JLCs`~-8gWH1!vqzw`&0d!w=mmr#{D25X4GuK`<DayW@sK<HLrrKT=Ri0+>qzLF`*O9cENt02!7F1L^T<U5ZctvI)3OW1ZasYmd"
    b"j37>))Y=OqQ-DEy^W)V)H7H_G0}$6Z$?M<Ed6oj5uON=RC7*OB?Y8c_=Q}>(sk+S?Mwc8&%8>#m&k>bSg&V-#!59yP+(+vfEL2+^"
    b"q}<{G4Hpkusl4Xy`(`B;U*{iR<;%ceC-fDCJfOhXrn=7rIm@y8BRh+$z+fq}CpEOoc4QbpKv}<S9}V|^fnAENVWAy#zXVZBiOe5m"
    b"Kf3TL-fLKJ1KBt_Xf>Ph(Ez`9ECSOQx+$j4?K_~82YR*QC%XfIE?y9)uvJynrlBP%%kCnU?&S~-@0yUBNXhW=892MBLkNQ59@!!V"
    b"rh%hPM>ISl7O~DHa9yz-!)q~&4`$uOr{oQXuOV>3CdJ53ybo`|6^Feo2~q{ErbD;7a0r-+i$ewyZ3<%F$gR4qpPF{)qmm`k`Gy0H"
    b"W8F-(3Gunv88fr&ZOV3o)OzxPoIuCi%*5>HQr6$t#DLYQLJ<79Y(s=XtETI6c(Xqt10pne$Az)n?j~RlhxdM7D&hmr;UqFHbwg-c"
    b"l^mv8QNPrv*D>lnm0^2n{|?HrU*`VojW%Es``0B@mD+Qt*C(*LuVaFehPws|2pwyxueJ-9x~if=?dT>NmCxfXet|0r!F)&}y#s!R"
    b"Fc)nPeZeLwhuQM;IqCgX&QPb3jVX2HtIn)@?WY%>nA=iZmSgypXOP{1wxn^p<%M}Ar?_8v`OP_Mu>@E2YpAa==rLN@Xx?pJ0+{Sx"
    b"T{%*G(jO_v|1aUa0zN8!K#w<WIw-vWE0u>SE1{}!I7Vq`@sl#ip|>Cz0;gX$lIiO@Gb?9T?~fJ{Rmi7i(D$r~N8ZHu(5gTJU~%Cr"
    b"jLg6fxs-r<fEd5NcQa)L3aVZurfCy4vhTuk{7FMBeRK%l*#k9&i4pDC1qsEwgm48v;y>2Qfns%@iQ6qJiSSI-DP7uv<W1H3!SXp`"
    b"oII+)wmoD-JbK71V>Ne?770au4hNZ5VG(VhYE}=g$^smyRc;f!xNt<8r<WxJ!!?_QfgzQ?yuIZ<%A8E5qyeyxAx??Pd7qwE_t_+8"
    b"HJ7TStwhkVLX`4boJwQ`pU_70@`dIx5b_X-pFyGL=G@YWAb}LJ;R_KKYDc^IPab2Hjo%qZFA}8;j^oI)i5*VFO%*c4@qmAy$y(l?"
    b"dq7s(GE7;kKnL$yH_>N8$MtS=5Pkgg<80Re*)bK9%hyOKv|FX4gc&{+Sy;j$_tH-Dd4(jf(?Vu%5>2BK05LlCPLxCrK9ts&XFCyK"
    b"{hKA<-UE@q5f5Xc0^vGS#He<;<k<#`nzK<=f;vlINE{q+9%gI7Fx?X~%20G~sNqZE;+CN66JI^Hlq!p%cXQe+KeA!qFG@z(4s-#E"
    b"gd()Owc&=diTkFbKBW}`%iDCrQsm*eJuXPV?FFmPN*?xrw86inwLe@En5H<X@7h`fQ;Rgxbr#2XwNjIxmTdporyMh{Tti}$$|R$T"
    b"_Lb3apHdm_jb0Wq`Fww;(WPoS)VhPh+R(43WjBh*Oti}CEKKGkl+e*YB0g$WLx0N$=<$;EGa!f>=@nR7>osrX%d-3qh0G3OXHdIO"
    b"e$!)#DZ7nK>c6h+tcb;RCf0XBat=|hm84vK{tFkhxyuE4mPyUbR{S#Y<hljKoX%J^v(DC=e_Hs4umkk%FLe&<4^66<z44>)KGZJ{"
    b"3d}l9u-N+nfwy1|iNkgYOgqWrj=}Y|>FL+)gYuB6{+j<mF-!Aw@g5SS)xctZPVtGo4@0&p@c*nl1$zO(G09juo8+Ea6=>nb6>*vy"
    b"!iOuzR57^Di518OuG!++Fy=@t5m5(XiZlRW1;8)D4<O4=V;IFWvuMNBo%eRe5npBv>WtwS?`P3u+pe*ofLJL1O6j5r{e|S{osQfC"
    b"W@i&#8c~O;7)rqw=0uxB2K$`TmOpZkAf%JENML%ZWQq5AP;F&HxtZ%Z?1DexbRtWqr~;{c+>e&MQnVq9(_1VSfMnR)G*m4}A{Qm^"
    b"lNf~%4{wj08~gH!CqyJ-t_R?lI?$KhcC4oV=6E^ZQ;EThu3<KexH7GWbibCpsh=9%jiqJM2?u-9KVi1Qyub|x5^zsHfOLOsVe0QI"
    b"dis?mDiwd7k<^WS!*?{dn+WOuMD0&BPPo<S+U<m&pTg<NsMTTNfCRQR4!cJlE3CQ>gqITEF;}z52sk=$G`PBKOha{<o`)d?VAqR;"
    b"o@<b*-bpk~L>=2}PFn0(d(Q~$FubuCzA0mH{w=e|#q@9YS#Lp9H*Z;aM4_^$I?=Zzo?K4?z#%FeQYhGjmJ$RHq1~WZP|M@aVB=!L"
    b"RST?S^0qi55iML}YLx=2<j(fNNlV6)itie6d|c8+_A7-p(1Za#l?f#35u*Hsowx4vWZSFdBAaU`OsH7ZufDVwnl-;~PsMLKxF^vl"
    b"ZoF8}cLbma9y=W7yN>w999(sfaxaDD-Crj45TieQ7b(>~-&XAX6{t1LA>FXzeWeH+FhM;*mp#?WaUZo7-)tiCGU7N-Zw^rpl<7sv"
    b"3rbXD*WQJ9=}_!CF^buuIa*P6!JQAh?9%eb0<AtAH7azdwb8z;_Z$DuSALyU2WIG`84xoDF66lb$rp0nh_Sb74~mgQZc{c4c|Q8q"
    b"agrW_x?pFlf+%s~SdpJAM)G)dBP%0^P%Y!q3tsLSI+tqH@PUd9R$fhy)Kr}miQ}C>3<wH6+DWmPatHkl^umI?5^m!%a!GI?taPB-"
    b"BJFSxIJYR;=tg^WeNcoy@4`db4RleGQzUmN_u5lT^5I0okPge0V!K!K(liaRi}L6}$^*fsZ4~(q{-!fy65A}4HsYm67&N!mI9>&g"
    b"r7|L<emC%;X4GgVFCoUIwzyKrnm|FRO;?`*(^A2W#{P?aA3xTxy^J|Ntx}`CkBsVlAL~{j7SU<)Iid$gWx$l3^z(tR=0#Wm*zH%#"
    b"B9ZnfkoLi7gg!Uv*|EM^6}T|Z(P)rrxE5awH!B{5#9shlN}fNqpq@!4E1tW$Ub>w-Ofm+FMjOJ|2f%dGKE&taF<G~<IU3<S)Nn+3"
    b"<mBlKRz^sdx7$nK8Mmvpay|9rG$o{FivEb18uG}HBP`shX-{eQaUg`o;E6#FyNoB?m|h52nZw7(>_~67?D@!dxL68S(i(%CN$X^<"
    b"-2)Qkuceb7lVrW5*{<_>4K%RfuVO-(M-^=3NFZ~XzAUmkX_>*2&Ab2`J;vy+f}(=atU<fO$(HY)siyFD<Vjp?jh29OB!Sq^ixZ`S"
    b"zpXZ=c1Elf!5Diia>_Pj!bI+=fVx&9+#3B&&6=0XR9HOsoy`Vb7K2mJ#lEF!kQn1jcHnH#c({KNKl}Wcrc_?Oe;6X|#YI35vAxxI"
    b"w43B=SyxQKpt?w3_z4>{yfSZXl$ZK*Q{ngvQ;NqhPRKPqt!}Y3l+z#EupR{GoY@5%(4PN+kA1HiJ=c_C8nigUn_6B4*h9MbV{0KA"
    b"%T1Vob5mg?cJB}jFiMFnlTKMVZUW!85P{=}4e|GeI2#j^*zFaUq|V+(9qRQ(5qkykd+Pw&rCbMfulcT{c3P``&-ZwZGR`$|?3e=("
    b"fuV&JpuTy$-!s5+5u<X81egAYFR?84xeQMVS|d{6Ft}ty0-w3sGG_`R>(R7*k7I-(8&aFS)!EwW-lT_ubXiM`|52TPbC{tKv<RqQ"
    b"%l7s0oek1Z>0AQ$E+j;cQaOEoVJSA(%8;a*Rv^RYq~FTY<=xo81R2F{S*QMPV=RB=B%r3<LDYsUAHa4Atq4jtK$%GRv<g;iBd~LI"
    b">U_KMfs$FR0L%b(IT`NeWg@4!P>q4Zu`U{buP}z?P?2W)X`P1-z6#|DdKNX&#{J?IsAYBmaMiB&5_K=qcWCw_Ppt&d(@$=3NG9i*"
    b"omJ~{4@63pdx-n$4?ft?X5zDf`~AK$1d<Lz4}xRi%eGqMo$z-m>dOYo&b}Yj<-(uMF@T;`J(T2-XS6T!7#?<^`gj4@Gw}V9Qd*2%"
    b"?$*Q}rYJpEl8fk4bSsL*+sZxgjcA<|TDu1<c?*$9Jv7ij?-r{WWkJODKuCT_5D&3lBFd<6I3>)DA*h^<q<G_}0;Pla`Vf8W3eZV+"
    b"VDEbT9BE1frGh8dqSI`w-Ew==0YFUp+3rKqpC@x^G*I~)X>ee1?%BD>%5y1Os^9QJvV*GsFs<1)>t`Ac$|RhSd^V&$AOfjL7-{y#"
    b"9}I2PDK?#(n_x0QXleA-j2N0%I3C6~>_E!na{Rthc*V}TqDOvw5)G+y)O1Frxpsst@X{Pz0*PP|P74*y&4d5cNKb0st0E(@T$-IS"
    b"u`-l+GrcBLJ-0zM+VpTYSDC!u?o$vu0KO$$(XAVv>xL7C-c>@atwL~J6f1TCZdZbZpms{Pl-w8%%ZXPt`^u<O8$&C7YQN6iO^J(<"
    b"Uwb1#w6n4^cjX<HH@~5QIW0&g_TzcF+Vp3(m_cr=)A2%>WGmwYhV8>dfvYT^bD@KU2Sz^#7x={jXP#r0Vp;|mH64Nzu$DHfVaN@1"
    b"l43mNoZZoSfz$B73Ur1))V8F9Hb5b44n_&b-*N1^$8ws23O&aS9&8AgzG;+_y7|c8B&*MnaStFj^VSSptfDF0a`iP|14!WoZng$t"
    b"{*S_3@+TtQ$}o7Y`Hx~1Ktt|!4nU_Ub^B{`vG9Zy1NK;c0<^_0TC1`WBNw<$0FVw%?^X{jO^+wee4Y#^q4JhFI)Sl^P=6O+7*0*6"
    b"sfV}F0=?S*aYj6Y&O|!yG2~^xIO<B1YPm}F1~&NYzB|(^omFhi=13J8R|@KA%%^MWa5yb_s2#`E-)j`UfbRIN4us(Og^iw3)iB2$"
    b"hfU7~iRvQ0hir}-sBnlb_L@z7xenud0t67Q_)fkME-IqSEv6uDzc%kXoKqFehm0VFkPExJJ9`Nho-aUic=lAgwJg|0rN$VN`-1GH"
    b"d)F<5=}tnw+#WqpWWj1eqeqBnBIcGJ{w*E~s80C~Re^!+V>{UJeqS=iaID~s12q+;^M^Qc-QI?SMQeRSNp??Tc+Ztz8T~hHf4zov"
    b"I6UW-k=4D@GosBrrwLafJqG$7>Zu~jA>y((@BF3Pd}<+ep2AwekpK5|78>im-#ZE`EILVgoqC^^5emn=3`-;)4iGqby&@{Rq_KFB"
    b"0K)r0VgOT8JbSC}E0-s}I%kG^>Sa_tz7VXCOYtJ;iw+)v+yE+7^=APgmUjuMTCW9&rG!F4)p=i;+8Mgers=0GD-8WrCpSKVkdO-?"
    b"tNRcb?Cjd~15&LQ@MwGs<YQ<4DK#E7;o=w{rNAX1Zt3mW!Z{rry^74?E<1+p6|EE9?YdnlWVRkWDb$+lG;RE<H>yA5i<p5Tnv}B3"
    b"f)$U0vw;{n#&lySQOv6UM`=j)Z~DYz?kz|?N)QBCx&^9;^pSdB7Q@rX`_(KLzPvZd$zeLd06#$6>On}GNJmN}^NwzICsg(G$=WJ@"
    b"WCm|SrcNh81}QQN{y;4I9@*<kTq0<Rp20HH2Ed4pKG$L?iQ(yySoJ!Puqdzf7p503CbErq`ds2Vb^pBCXE${xHOa1^8i_&1B;3V!"
    b"J&aLls+h`?ssC02A^lwt3ghT8mCRaA<4u;1&9OifE{<P5oN(H3t}KmP{!SDIG+g?!+L#AcaZLj3#W!He_-OP_7w9QnH@hi#niGf<"
    b"PjO#w*;u)0(4#|R<~MsyQM^nx-WkW3$jE`i_9NCOQaax8pxlEXFhnn|%Ea&OW2`nxO{-?Obqpoh?NT9aXk@xj5A~*hlg37;%Io7X"
    b"Jx~%?!DNZ!&B+p&59&EA)I4h3p|(&gqW~>rUAU{F(5(ZgU!g~f!G737<WFUG-^2*q_i%ln)=E-V2@u+3)1-NSt#$&6YvrjLDF#M|"
    b">;M{wp7g~1H9N*FMFe;Up=@S9H+b;i!mon_LNS(mf+f@C{H8~VbzL*}d7_g9yrdP|f#kqPnQ3zGsA>WENdX6V-RyuY(yC|jk<F$K"
    b"b&{sVIsG@H>rV>TxONo9&=x^Wmi1a+udfF5uXpDq7{9_2N*&BWy3E<ZGdK>pur8GhmPC2Lb%TRzQDr(dOZyYdI(0K@3m9{NnWuZ?"
    b"7|Vj7WHJ!|YWB4-={XEa_toQ=1XCmhw!1NXNUfwD8eNFgs!?0o9(#8%(kV&ESSvRG-7{>X&r#&!+XnE)WO{e<xm~*U@ZapM#vm^y"
    b"qkQ&0Yda?*-o#kuJ~5U$_UbUwX=CfpW1>zo_PD71q|q2{Vrin2Q2LWB3i<n|l1I7YC<8GnjdRHH%}-*BrHRxP%@~74$!%SjtPJFE"
    b"NXJaRy4G)gu}{wE;LBm8KPHi0wW$LdJd6_yb>_Y)@!SkLVEb$+e}mvQ&_HGuac^)CB7ll``m;fAOr@_maAd`$N&{#daR~P0yR7+S"
    b"7yVNhE!z25G04DG<UPCj5pDYCE+rt@h&x514Q;({F`Z!pw*B*3)-O>Zr#1vZ<!EyTyEHkbv5vzzcfua8y`;mcPg0+FGuQX#&-oK5"
    b"#FMlnGVGHZ^z^S0_SB8Myz4$y-`#+3yGixhcOmRj#rnptMfThO66cGQ8K2py;Zn-7k(dsFW)IFSpgPH31WEInFV=R}`7q>UvwKjx"
    b"I&>I?x$+ryeOWYkI9zv3*kD;;tZqMl2Y`M8w1>TSPC**<VFBu?enki>n|EM(J8hBx8&#>8YDLDF`-gSJ*C~B?KA5trJDW8u2ee3~"
    b">Y<3uQWmrKV|ydyj@gA)L!qW-0oSn1D>AB{=y}&IOm<-}Y^7{ced+?mfk(l1;@<y-i)^29oSGGm&zK9)x{f&oe?u_b%6d_S9X(uk"
    b"yoUc?j0!uqF;AUMHQSy%5@wN&RN}CbX%lQaheSzvKAeq<xg}G)1@ta=zPvOuk4$ieKAw+}29s5r=7{$TW(UM2S{INvYA`jPzoz60"
    b"mKSLQjAe7_10lE_@NUeH+RFEnNoHKGVen>P`~Zqk+<m^547(4rtG5iNe?5TiOr-=Zl4K|Yty)c#VmNAOp@K5q<%mAk{nC?m5s_f9"
    b"I$8V%w!hxG?M8dmw}a+*dV@juhsF*r!R8ku2=CV9KRKNj2P}5iD22kz;^kZBI5!`uzEIb(XLkm|(8CgdN3>)8h_W*R3B@Kj8Q-GO"
    b"2==~m2-MV7P+VhPll#@1Iqyx@N`hvxFipqKHq+4!(Y(9l1%;QfD9VduJN{6}WqR6pJZ(If+2BPKK$SP8)uKYm%MUBIh)ZNH@ExI#"
    b"6ttwHtB*GxvEwIF(7kzd_F^E6sH-)_Px3PX#9XAiT3%pI-HU4nu1_j2nOkz=kNea?4&tHpr8^YeqE=o1ck_?V_L(-luivw499OZC"
    b"?TRhaABHB5X2#xB0BA+7Pk~FMthfYETi`az$|cprD;}7$#D0rf$*euiBR10pJK!=R6`j)xO(Pcr&lZI9K1ba7J_QYsuQEr?fe$n$"
    b"VO_?ul^=N5_iWJt3(zHgNbpTcms_nab=t8A>iH7U7vLhz^GA<oKmR|3SPbfuHNN-#U!J7|lYDfIgM$R4mx;Mf2;?rKzQTiR|KNNQ"
    b"9}4rhu^pb@VrHs@A4{W>=aP$=vimyO<2$PNRm}R#Fanv7*0eUF{D+YQ?|E#F0d-$`J}88EAv#d=;p03W>pi4Zk+@74_T?m5ZXB)W"
    b"-1kINGzeZkxLD?(7+-ZIGtQy$vWUVXQBr7WZ!0?IxMSN{TECV)O6(XRPQeiac*Sk=aWQf_81R>z(VNUqfX)q%NmR5_WuzK#{#xQ%"
    b"3KaPuD+A(M6i@rSVp3`+i@(YSJq^2HV~O#@<?cF|EF#9ev69joC*+lQp->X&vLH1+`cXo0aWs!=lD<%br17&{Jn>j=quS?p?z|@v"
    b"U*$V8OjZ&i?A{l>#@y$yJ?-CHV2e6Jb2H6>bhX7fKdi#M#IQS~-8Wj??@LZ`%uri-<rVi0VI%&Hg|o*goLi|yIX(5Qd6^Sl+=?_("
    b"SC2hOfmzUqG&RNpwEUg#{rPpld^Wj(MbV)Ve#V?s0COz?9+yFgXRS(kB(D2__U@{FIxG}~EQU}=@QwK%=!iS_JVsS2mbnd!#4qkE"
    b"RM4zE4jXR*@ys2Xst4mF@ydhMGW6nzEj>J@K@AVCQnU6e&NZZcSn>+#n1htJTcqbxAgTI6^g3`Fal`!kqyMMNF>Plx)O+{XOkyn~"
    b"9k?@Lk_a-UyBT~7#X(W|QCD!>OxxXDMHlHAxgv{pMDq`}z%@BY06s=%?>XX3N|z|jsWpxY2p0BD2)e&2e)ROVo(7a(<jT0T!wC|j"
    b"1XyB*3%&|qrZKGY4PH&CMwpSzaCN8xnIOhFif9$Q5z`BUD}ANbQw8mA@p#hHO<oZhms{L*lO2<Pde_zgS-Qwt(Ix^}6VvOC-3kTb"
    b"XvOzC3dSJ^u3o(xLZX{kFMMH!grBx08ZDEH`-mg2bsE24h%{36#k$;X+QTJ{;G%=aos?4!8W0=WC5-{t_kmrxCIK0_isvJUT)3H%"
    b"sloLoUuI}ko(aA3VJK1+$e;T4lB{p(rjm_iR=e^L-GHtaSfDiq4Od-fW$EWcYmVlU1&(TfT8BY_?9_v<WOwlJ0B<5_%32GI_S(W_"
    b"t<PNMY}saNEw`vHs3yns`Ku3M3IFOi)qK|2c})!npC`7Fi|JZiL6~%z&>(rj7Xo>irh6hgtER_O#-yi9T*W;sF1^y%Poimizkj;="
    b"VbMeEJa5)&C!)sRY*RS?HA}#VB1$i)q~k{NTXz;kewk<={Jka(F_w@rmd0D~R`y0I!K`*RJMm<bUbChF6a(o$A|X{o8a=~!Cb4UY"
    b"L3VOuUF_qCDyvyE#{@L+myjZiWfyE?rtJJA;aq;(B}85Maka^|);(pbYv)NY@9Qk=H#XPo6mq~j;42<y<_Z`D`X_N<YJ8Hwy6;q`"
    b"M)<du=Nk6G(WI37e>6=xW#x!jI!`$G1Tz;X)&!0(#cMH+)AfeqZZn6<j+LQCD>TUjTl8o~K?UH<pK`YfJ1SRkPIUp}<mU|AdiD%l"
    b"b-%?9`%0HIX|XNNZufUxxrV-tUJAn}Tj$(~B}4Bitu+x~U(!Mr#{IO?^lH3g7lmc?5at{u-;sB>!%;3gtFI?BYf~o3n3EV9^r-Eo"
    b"zE8G+>uEvh(SHu<KYBdSb)ALLJ-UpYT%+S?IgiG-b%QX4Lltl<D7$AF<#(@HFig1o_cLKAlDBchYqCd3JADK7;ud_{L&E4k=-wG!"
    b"WyEToS7}|^#lBWG_P7|6-&;qq^f{NPWsVWs!2I7=%dTZu5E0MJgsVoGQglniIfgSQGJJn_WQy5aL1Sv^Z^qvFkcA-3Juf1%N1TEq"
    b"#f}EYri+AxT#eS0W~jA6@ujABynpY6!BP^f#9(f%wlEKRQoER?tfA;TM};zmzm3)JlXBdVTwfti_QR1nYUU^9#HsdBR_G}q1#gZu"
    b"iVC=9!I%@NLOofRyJx*zg1WvWDDW&}%h=o*>-w~PZ9|SU_r(4j(945forBDdkMqrklCXYh|IxmJIDqi6gq5zoemCZ^MXYSg<6p=%"
    b"P56U-dKPxkH?cpb?3UF~CbtZ9v?-x+Jdq5ajyt@h6rlxH{6a<tEnE%6gSkcHZ(KNkn`)siofIvcM_0yIe9Y2M3nigFij-OHsH4mG"
    b"aA=mTD)&J<a5#$U?B;p;1H-`VYC*t_*aS{;i7AS=9|SG)vOgWn@NX<dZb`r4>*a~p<fb4dI~y)maY9yj%c-L9`OS|-?!$Zp70%mY"
    b"ocfbkGTCG)Tt&XX4Ujp(v*>9Uc3=&AhcunLN;%pXGxDt7wWsR|{qHP<`7SA$Fn$a+Sv%re55U`uGT4Rcaat&i4PGJDI1+ijJQjwD"
    b"AhLo-4yn#tJU@VSO(1CU>x*3k%3LeBtZPc-^hfDWxXutK*q0%FavIU5ypnC^y-t+hDLgq0IYLC57YvP)gJ6YS5x1S<GHKLR<+dw#"
    b";vx51`n^yKr!Ynj52Ur{1S>k$XIDbfK5R-aRiqRGD6oxyx{?qvl=%WUGuwFKIzpdWSQX&X(lPxEk$m4xhBtbWH5bPX?7i}FU3f<B"
    b"tUhmX9po6<n~L`R9dc83wUMU6I-SgEUqV6Oy#~6yv;E6*5^U{DpFH>B2WrLM=JO81(iUz@<t1as_G@d``UeN%ZtDh3@Tsf??j!x5"
    b"_zF<I|9W_lvnV^8lC~rChyfM_QN(TzH?#V2I4r8o3cvRH(egp|O(~(0s&uw7BY8j^)yc3LU4GRdP?%B`D!ND2Rg!Z^$(ZCtDALsx"
    b"C3N|QiZ;S21Z%#p{<Qo5db9*n?-|7hWO^7{`yjT4_Jo_Ce5Q<f>MuMV&T;b`ZXeRGxl>V!nkf1sdDWxtT%Qu=lY%LGz-#Lk@67Ul"
    b"zT}M3M_?bx8%CC4G0q!T7k0qM357n&ru1PIOnz@;$I42{MMHcMQJ}PRQQc$(#9<KO^&la`s%v!a$Hr5;2KHxjrAhe^%qT?hu(RA+"
    b"zw7nbpW&HB+aBo8RL3VUnS-`Z6y&R>To#4|e=gpoEPj=ZLf<NJnneudWNJUI?j4G%?7&S9SXUz)v{}iJ?hbgzwSpZ81GJefnW|5Z"
    b"oB@Gz0c2G-DK)F>7F5c0OdTJ3cF(vJlG?t>+)sbJJ|Imkk^RMpHlCHLJTPl7fY)$hS&iS9K73a-L)WZXApIuKMo`wsN<N>x=B5}<"
    b"zr5j6tbZ}*erFjn@zgM48!nM!@eq{7%liQfLXB_78k)q#!(7E+=TIo4x<omSSKqz?OvW@MI%E?CFlL?07+~@U$<bQd27v1mR<a}9"
    b"dQVea75(JCK2G;5#{>@ZQgkT+34k)_gJd#k6n90{d0Tf~6|4<PMhHo^T4dnD2{zE>_=6s#a~^ZJZ@hh9>uP94iA=`uA>aL*zOznF"
    b"mJkh?d=@1l81HnVceFA*1=Lx5jL`bB@EW~nq!OU^SWNU?MV`iI4JJ~_Y#mA)8M4V(VZj$wP;3#*l*NS$5Zy_7p{c@(LIH%j$7x1M"
    b"6HUpr=+|g^=ML-vXXY|**1D`=3a~o5xWA8ZYt?J9MpltG<?eXN3l}wk`CnYHSJMM~u=`)9#>(ZgGmI?piGhoO9cYO2WQx4qy?zh>"
    b"(vX<Fu;Z&oM1T4u@M{e&#46ec^Ek-t%NBKZ)B`JgvbLo?|8e>{mC9~EtO{>}g7^$7raY$|6Iek%an8;Rh~X?T!&#Ci+(6?xHO<@U"
    b"#EaqgP?;9VPGv<eOun@OHfGfN<C}?z>vyWwydZWQ?&wfht!|*Xo*s_3C<HfuV4zh+^JMpmt6ix&T_jjL<0O7s7k)~I5+szl$9(eJ"
    b"1P0$8v~7pjj!S>GM>k?UQut6019u>0Wn3F#n<4QyQi7%G1ewi?n)YZNi(w{`XqJgD{MJ}8v(NT8s!M&ZHwRzS-t7UIEid#h1f7_e"
    b"RP__V9r|^1dlK8s6n`iLu{Vp<D6eZ5+{Fq{BNG<D-PNWpPX+f#UZUFS;Gh(<!z!crCxx_xCD%Y;5jnHaJ7i=u^YV|yLpbpfLSL;i"
    b"Ykw1PIJmXea^)5Bna)Q?u(0v4PBGpF83Aj+n#wx%ZMFR8l9H=T)3{oOGcAS{od=*;3u$f%S=*=~P2bKjn$u(c7Q0JD_faaB)MA0_"
    b"G%;SMpOk!r8<q`Khw*>NlY-X?6Fbz7@eO9<JUNs~I$K2hBhOsi!VIBc;sqf(@JCV71^aiMYm@+;ntpWS-|*gkS>|n65u=d4|3)+l"
    b"`I<{IsCTt$WDdR|Am+UuW3$2RSop(yIlGyP03%E&2{m$czsI{2+$7Zb0Vh{>PSciqw+(W4y>~|$12DNh?j{0ULW?ls6+3^z8O)}Q"
    b"6$f(PVo*f1#3V2M@{dq%@ZOdtfhOB@WTtc_gqw<vC2y3Gob%(n^rOKj(qlyMe~6zQ?nR*Qxn}`zF`}Fv0`SgcDDsJhSQm^pyt6gr"
    b"6u5V*q-HHUePTVf?Emkzj6c!zJgBs!jrhG;ofCb|OiusD`FhAnPA9Vu@bNMQ|Ao&L6(VOIg7Oxp#*!Yx<B;o;KoPHt<1sCJW8ImG"
    b"@Z(qlsEnm!(?wq6wLV|AD!+XYD3>ywZ9;x@L_{9TJ@#CT=PuJrnxKkx+i}6rr7Y(OUb&(8j>M3;a`Ht7JT2q;P%A*GrsAg&K-14q"
    b"_E6^6#!syRS)>bDQ=<Ky=DC!&(s7Xw2)OuqlAcvxDrMk^(>-xwa!?E)()<T$b$~t+F|@2jZEba@-9<*|IjcVlWZ$`^#`Lle^d4fM"
    b";Tl-tjvx03oOM$<T*d+6+oy_0jELXfGwMakIbGkUrEJnLC6+L5Zj(d&L;$fVNnZTmT}@=WlL^9z#+5)&Q{Uu1sG|{Xf~P{yO`R!p"
    b"r+X2%1C8>+EIXm_v^!X&9vXkrs4~O4-iqKQiq2!38pMe{_*_6S5@S^O_|TFQ0E6K|FwsKO{~-r~QvhbR5Q;hI8f7Cr)*q49lRniJ"
    b"Jt#%4wzIiZ4$13r1_@)xunCl+<-<{!wTu>i1_UodPGS?3xJz{HN{SLdwSX_2UcNW?1=?(C5J=q%AUUxTl%SpyFC3NRSc3C1b5gfV"
    b"18PhDcq79x-0<#Ho@b9WaS|9_!3dbBv+KDo$HG<7!?VjNN6SBrCHk0vqy{D}{Gs3SSW>Yy3dLMFQU-o`Jkd<<rCZ;RuX<U)t?Agv"
    b"6RLbEKFPQJ>p>6v_K@@pa4i*9z+S%_^<tqiqhwxm9kQ{ym#tj`+jePF6Jm;2|5O}AyuuDHk<G}G=<NLGRKOFv1hdM-Z!Y2xWnM#k"
    b");JB-b@sI_73W-30U31=N%b+_gM#llaul=nzq$_&wzWrPa0=g77flD`M%Ir(kbKLEj5T@4JT-jq3E_Nzn+E`Yv=V)38AM%mdz-KK"
    b"KK7W=QD&zPu871)ZJJICYW@R!^(QXtm<GpJo(TsU0#A+J2JwCS>-3vf*_2RZWE(V-UyN<S59|AIz(l_Yy`$YI5e$|sPaA-aj%)uO"
    b"Q5vDn{!64u#vgICjqH(Lk2v>|@H5L0*P9W#B6x4augOv{P1isIBg>-rC1<Zc8{M5xhsp1ga3nj}Q_et%)w{FAW9?r}xrEgO-4_tb"
    b"S6(QS_aRb**p+c*<+tc$x+RceYQT3(wiP)Gdo&O8{?fphrH2)|;Tj^orH_PgY2h)JZ{UA_`JGb<6ut9YUoefMAPr@D2eI`9n4>EJ"
    b"^)by8T_cHCl3~0sud(DKE_JIGXFOJ=gKh7<29-RoiZUn3vz4gi41*p?7*HglQ51i&Dp@wOh&>`hX-vZO1XgEqHW}-ogspi%>6UP5"
    b"-_rEiibV+s{`}a;a8I8;^nU?lXupmhEF%SrJ&;t={+f$%M4GGrXV!la@8UAmF7Pxp&n7ctXD@-Vred_2Vuc|GsA8!a&Lh-+S1}3x"
    b"EPco5Uqe|-uX1_D0S*yflN*40T|f_80X~y1AB5^~dS;H$RvDlJuw-|Izl`Da<k1!A>*g+o4$;jU5o6Fdv&6&AwViBnOzN0}G#@xF"
    b"^hFd9r28Kk-^mytMB~Ieug2^qec|!;;HXLJhMCm@t9~Y%A0%t)%hX5v-hG;BTI>8%6HH;*bGKJ6THjoNC)4(+(GWJT!%nV+cghlw"
    b"U%C~X1`=&thrKy)R$;zJ2THcvlz-K8-S}2i&N#grIQuO*StDiHF<C4?>x@KU9UIEb%9QS&SRGQZ$W1-@Jn_u!{PI>}!-Br=2E`t}"
    b"oPzKw)}%%@9mMa#hplq5-MCTMXzVkm-+UvFw>>igA9Vq@GjN;e#?_X=@I7anskJXl)EX~1nX0(4zh&{hrWxjG<<{0~-S@@AngA0<"
    b"1Frfy7x?s~VQZk8RjN(toUa*58I{IEzWgv>_q!Dde6qeFdWPW)fVpg*C0s8%@I!jrFA2^GTY7m~Du-p%#DOK>l+0w?v{nNXe;nLq"
    b"5=B-uS9gfZiWrRsoDu&NCbgg{@c<ZHh>DzixnivbLMOH;>^UIJ;gMouqL(OB&^j?$|CNPD>)%o$j_w2I{Lb^hVp;?>97+Rnsi?~0"
    b"!YZySjSQy5ir-!q3ZY5BNDSnK5wTo;f690ZH2kSr<<m2g)Q<d5*@(qrqz~v)ypta4YRDO!K^aNr6K~kVDK`ur)gvpJ!2d7+EK}xW"
    b"4qEYz|Cn~R(ji;zyPYYc(XvkkyF2DK+I^IBLz&oCo+QcvFak~Z2!6`4pSib*ofb#x?8X*|RX6l`D_myH$ZP2lxpL7P^93u&w*lPo"
    b"HDuTZx()#;;=};J<S*Pa$D5wSFIvBMf|m1`TCex`TWJ?fKBikvrFPuAdoI4v|3NY@0lXhyEd8I@KKYQ&Y=zHW_QkE5Ls`Ha_g0ew"
    b"h2B&hiKlQL6H;@Tt3CVac{T76#H6{WN{4Ll91{?tX=AD}<Sg>~<zK#R&EFEsM5_w0*PFBO9V+%Gmp9ZY&FAjQX@K=8x(Uc?O`)}V"
    b"=U?A_Mzm>jh(+tQIPWJh&D%#|uYRqZ)ZmupU;h)Szg}#3eV^$;46SKh-Irb$8);X?wH(~_dKH>!5ZTNbgV;0{54Mr_C7!G*{sfCw"
    b"oMv4FT98eu?IR}%LNqU!-l24QK_I09hlP3H#u2r>w^oj__&_E!8Pvg_u)@k$c^otTG!Gr7xh(uuO_WjHb~Psj*0BW&!emgdvG1Dp"
    b"`i;E?yKI26%(D!NetBR#^Q=O<1znd`SL*cp^<5sYoQ)`x<|+`@m?M9bRpv-j`N{$A)3))FbQ&^7a3D6(Pf87&nxMnIK~U0bg<Gu7"
    b"oeT_vGD)4Lf-7(a(8%ox5Z#*_Qe-U3I4jp(DRge$%vqN9=~DTx7&O$ti06g+$)*IDzIjDnW?3M=6@vX6>qP&pz>GN{Fy#R1_a!g{"
    b"?^=QyM5cf0zn0%ljOkxGHfQ(XzORmp%G^Y3l-kK0xrxNN#GMoEV6~Y^Nb=-i_{O>$Kr+_c5d9W}5aHxdn-ln(EXCxNeZ7iA{1!et"
    b"W4~ESUnzP;knTUJS!;L=<O(%5?S3Qtg(e4951P8H@$$;SYm<pK`VrGCm`u?HIeN5u6mS2R$WX<qZKhb!y_J?w>D<B0aP!)!c`L8f"
    b"WVyM3+{tbGI~5_E3m~XL@=!;|GvQZIde#dUX1<|2R>V91+ND4Yp0s{EZo)Oo#l>C#R4&;ex=i0sIHIRdDv9d)0x%$)v}PXqAFh>?"
    b"aN=5$`ms$e&In#LibQi7Hvli}!aFJZ-}F8jm$E4(Ic&Gm=sknqA}_H19nWk*ayFl1Yy)BD4G}-6R1enL?Y|`B{}}c+5Xn?{;vDdh"
    b"6itMewoxeartV(JBbUkvSj;$m^YIOh*8#nk_M#N&;yvx-V!5O0JpAL-*|_ED-S1f9DWHom<k7Ed2VrweLgyCXs{8#uJ%fpj@St)W"
    b"IPNuR<-a;Q>!;b$F1&`CdB496-Weqp=six~ud0?!V2L0{T|-?Bx2Dl>03910_Y^`_0)c9r##XKbr2s&BM4~(<fg0xnoPRQ0okk)Q"
    b"!_sr4o8he{jQfg?ugfW{rsCN#LMf9&Z*g5Ruuo(eKwk}qW0j1N^;sia)YQN61d|ZBbW!h_DjicM4u#U*jAQl+p&^!<_BF45la8E-"
    b"X8`*BPffsMdbDr3Dp+;aW-Ao%TyG;AzaT^%M|5M;l!zP`G)~f?0=TI!j#s)jJa%P3486}G3f=~3Pba^NgDD5@UO)=bs+E_^7GxS|"
    b"`SeYC3(d~H^WjxMg3vQ;voTrKm>8liR_YDMOs;{$AwD9B@yuXgWfvFzj;1=@P=OR26<#o$O+Md`Wc~-vMvKa>W2~sO(IW_L5lI<w"
    b"-q|I~U#{zXYGmgv-r8@fM~W;sVBb~_S)4i{So6$o)w3gbGZngJpP%kIA*vjcm+NWi_2)WidlRm(pl~FcF_L2BBbf$hB+~5$Q^i-%"
    b"Fk|?r_oAu*J8(Y}l@&HsCQ#u#bQOg-?Sd6BEYFX9CfGBTDVHM-XDEUdBpIl+XliaBSsKbC)6DGf*#O)u1peN)FH)%O45}wAdwj%C"
    b"h=tI5996Bn+C)%dA~Nqm_v9fD+a>GRvsQ8D!&SX9TcHx(z#>WNANbXHU$9o5ej$0y93q$CmkUzXm|C_s0Go?vb_eVf(uqpuprGUL"
    b"CkjLt6|*nZ#H66UHFA1dpfYFgDIG{S?V~8>+_~5+WnpFTHyepW=-sF~n>AF1gN-we#nc$B7)w;1Q+Z0xK+~`ThGwI4ptp3@JAe7K"
    b"NDxGum`9{XdRku&%x%wL#aGtnWd>g!o7nKItFGmS?j#_Y?`r!)>NZMoz?s9>`_@i+I8<ZvL(%~epka4|h|g$!b3^(N=>)G<a^a)e"
    b"Au>h1VK8Ic7_sSn;ruc+yCN6625?SuH`&ijdzks5DN?OLMqO4Aftni2%*d8&7|9`VEby)zkHA~n!Z8P^b|Ckr)N-mgJTu^gS;gfo"
    b"2F;m_T3UG>&5YvoorfM;1-@itpgpPWnSwa%y1a+Y+kfObIDFQ^KQE?{@}pklERW!aO1uv)`%HDCGpf4SSqLe2WR_%ilZuY6z=hry"
    b"rBK*{a}iCa!>%cOhC=+*NbgV6;3%UE^vs=GKA_TDnM%u>6udSDGMrdcF>WINj@-i8q=<QwJh>JZR&D9m2~!GiHDg^L>3RIWjLL{H"
    b"rPe3`?dDK!Y5!|NuVspPHenWVK)a9{f9Hz&%ZH7J?x!P~4KX4TuKB6$WnBu*mmTwoj@pZn(fC%F16T|p=!eZtqihHXs9or4$fI`X"
    b"G|;Q0j(!F)VF0Wp$+7U8+7K00^x%FLlxe4N3P3GYGoz*v(0X4v$ti5(2D=Foj&DRl%&s5Z!up<fn}9OZOVq*D|B}gyna(_cr)r>?"
    b"?P=J-$accN^O*?^lq|7o8C=Q5;gt>UbD8c_>|hJ2MlJPFahGu4LX>y*FPdC*Axd-mi#<SfdQw9)lkfO&$1%uQfB-%X8?hUJxPjs0"
    b"@0EfYtyQ<b2X|zOj2B#2*vL-HZ}=}=A&|srC=i2NPZ1&x3@Ko~Rum_-hZ{*fAe1hd0nS})gUjE$NStel^y8?+ZJy*ommSO0JUNxM"
    b"iU^ZO14w=dK6Qw$rL{f{G*5Yj2%jGA57$qGg0^T}E$Af9eD4dGee+oz2TZ1@3u+1s^k`bRLB?t~;#L>DNE-AHr-J>bwG(Ba{7g~E"
    b"`Yl423Xm%{S(D1`Zjw`sAP1WTfa>3S%BR<ivp7qXJ(cu`kv|-NEAr75U&ll(@2>OBEt?OHZi%vq=ngP$E6Rlxsq5Wq=?t?A1Rz8d"
    b"Yzr(;rPtH&AHuoB-`g;S2nSxtzt5E%(4KMu@{Tc2{4ur=PTMPbC(rqDR$DLHE3JX~B<lp{4(w_*5>^@qPS0l#Sv}CSz-1Tu2yQ28"
    b"Y!cq6@5!{C$i+AIWQ@Z=;KOqIPUk5Rb`<qx5`l-qkCcv~6IR?5qYG}4xc1-aJ2E%5B95{)4;P9w09V5hBPb%cGZ7yn=PcnaC`=gi"
    b"(i{@`OY09s|2w~tbeq$K^BYQ|0#|c~PS7+<=*6NCZQc6a)Dq5>OX~6>y-w9CHR4A=uwJLm_8#r{<go&J@cqRk*_p~8We!g}^FLF5"
    b"9I65}(94NdmGJ9<@&1>7`vO#reKyUFYfz~jI(5ID1kauYV!Ilt0f=Y0iCjFL6@<tKMqwxJj!DGMVgILnK`%@nOrK9ObO`W49omYF"
    b"W+HyXYHN<RM&)1~B8=?@=X*0Q_n*9NQ=CISX-NMJ5maGdMhpF{G%dWZKX5%cIYu{l{)-VuFA%O(;RcA;tC6GS%It^tevaDx(90o-"
    b"f%J-|i4Jwg6}&i-@v?avCZ32A>GhVbKAo6w=lHbO0aAtRgfN0C{*tK6>hi4Qe<%1E_=#oW>ZL?r-VfmSA`lUE<&o`@+O{P}yP$)N"
    b"JA<lNsA9?o7!tMM#t&3O!pVF}Gnp2co@Cz`)<xby&?rsBLM@FRQCS*6@>=0azxph*%Zfiv`7Bg45sg7MQcwG`hx!VW_d4C@Lgg_I"
    b"ZNHWZ$mhhZf*0w<?7?x?VloM4^e-8*Ylt;@r#>Gfnsk*DgdFHl_kgojTTkz8w5$|Z+$|aeh9cxe8uMJ}5rRu<Y{1tIgTS!F`=B?k"
    b"q?3z}yUka{D|}L~{*q})9rRiTG7Ag}v7Ac+Gvo>QC%u(B{$a~gtELRbGXM-#u$Bkc{+-EvRwM3@p$l#KKe+E^0$T*DL$(3j!HK&o"
    b"m24hOeeS%S$fbMW+A2A=tQFqlN&t}=pw2>cXY+U4Cn5-%fV~EEf|RzkHLO8<DED(HEB5{bzDCM+BRwp)&Va<uR$mOy$brUYc|b}#"
    b"E9heXSgxYhYwGkVDPesKawx^)tRkA+E+5s>Bpu%;f!+^IoWI%eD?r1z;=wBK)3rpWaDcd8@qWeVWg94S-TPuAzC}IftOpa<5=hDv"
    b"p$@r6!l)_kx2lSGb=6xucn+M+inUI0@8h47ez%xAmZ$=|gVd(hWl0OXY(&LR=XjwWP-jjFqTIdLD`rmhMXQwjj6|}zZ;;sbCfUuY"
    b"*VEKFcPUI3Gq$rlOAOlz5Dx)3{-toce#Q~Uhv~em8)}Zo&=mLO{xI94TmP(Bn`uzsvg%CEnz<n2t}*@A07XPs@1>W>_^lr$jMt8)"
    b"o4pDV=#N0m0)u3NIZ<B?u--}NKl?)cddn=n1fVnFdEj9~Uxv|FOZ-E@ubjYGA|he|Ee7$74{g7!X}Az?#%ue=*fP=zxQ+&n6qvpf"
    b"L7<-WZTsFo7ld1+C(uU;vvS>s1xkf4$$%h>wGYDBHKB0S+`Y?|1A<zNI*#sS&germO2!?2XN%(<L4M~75_d)V5sWA{jr7|7O-nV%"
    b"yC`hibxZ|CfKgtzi}?lQ`yuRzkS6AZpB`}2W(E#Bl6iYaNFe6S)>;AmNnGji1G)sl7vP;!Zn7!bxBTu9*h5z&Vu8m!cGP06AW>y8"
    b")-8Z5IK(<aPY@LS0Oj(Ovc^|$z*GsX7)>^Lv3vaAuwAe+%(}JAni~I`#wdBv_Epi))x49S7#W<W?HYnX!!Ug1GUu|_B|(a>t$h($"
    b"J}<B$tn78-;M2n@+J@iZoGOcn`$GaZZQEk)NM}F9lkFz$50KN5Wo@I49*G-_6n9y585W$`ew2h9Q0`uhOzhs0SqLH@!M4~_j!Px_"
    b"{H6{uQ6?-$CR$Bs5Nb}9NhN;Vo>P}Pv2*Iy<8_nBSUj=>^X<|M+O)7i8v%?=3dU{*gUDUYxM^OUafF~V5!t8IP?tmtfYq?8^#_z7"
    b"E`0k6Ux1f-DylPi!hX+Xo4=V%OKt)7Uu?}1W{O3V_5=tb9^Pn((h_}U{d^D=U?a}IH|~;hK;AFS0fQPQq}vsqL#}4qG8lkhgW$WA"
    b"5)7TmPV7G*>F;O0cmlmDdH|jBw>-@|vJ702-WlM5V`swFsF8L1IefJM=1=KAB>>*;-hQFhxFL|DQ-ttIh0uHc%ug+UO`X0}tg;)g"
    b"WvFIrHQCZfA%;gg7omb8QA_%dIhg5!9WX&x+6_&7u}C5ZVI+`0`E}gOq3=BJX&Z!<Sl<Y<&aRLJYi{jec%x!sJs|ouN1Pl5%srf?"
    b"8NsG#@rdt~t#@w@KGQiKfu>qn5d7+~GA8sHUuFzxy?U^!zMH?Tlw;Wg2HwMA-TelpRT{nr>A^m!ip;Cs7y$t7-UzmeO>7<!VYbtB"
    b";y>PYktU51Za$P+ZZrpBDwj{eM)&*ewv=M)Ee@+uMgOJ(Nh%P5ZXw2hv=_9!GdzrH3?ke%(1BwE+TU`X8hb|ssa|B&;0dQ)tYxO;"
    b")sY8CXKJZ%P+N%)L}N?>SsaUYYm4(HjhpE1Z8*R)07*0%1u{m}$i(C*`^FVb<`rt#xWvFYJ7*l80?ts{wr5JUHbhY%;CEJZcS3^K"
    b"1J+W?gP0)<ukF|tV%6M}G)C<~;p%aPF!=nrL`N3jY`L5AOZisys?(muMkxf$H+tJWoJa~Yq@cD(+o1ULxPpDVzFz?6lCidm9Q>Ta"
    b"_|^tfS-WkGRmLNsCbQ($g$|WNQ}P^KF<O(nQ;K;-@EQ3A<4Oy6!syhb*uV#I+)f)QjUrZ2L7n@GR3Hi-x>_uGQYW()G&@lT%ZN*X"
    b"jjD7aWJi0eOTQY0dD2`?>S=w_&kFN=7MfBys{=PBEdf!%bYSU!Z0(Ro_*_=EMhLWH>$F%uEg4;nr@M<j9-rJl$l367BL1MQ0bz_P"
    b"1TYec=Kl`e^KR4G;XN)jX$SDdWB7GGXHakt`PG`-H2g!LPfR^9@<fIDawSklCwqA&C2<iRs-EG)6jpwHGrqe;@TWohs}ilRK2Xi+"
    b"H8=TaZ1CRr@vAIVj0u_3Rz)iJ61|QEV7>ph+r_hf_!sW(jzjtal{0*`R0!ChGkl5nkGPpHRYo0Qr}}N#duxjlsD>r?1_nt9@d3U#"
    b"aU{JsKBUO$?PfTHLBJQM11<@%1ZgE^#zcD7)}de~nRFv4+>qh8Bv^X?WXa<WNS(DlyZWX68t|huXeRhc(!)n>#09H5(L0|7FAp3!"
    b"YR55_>GsuZ7a+L@{f!ElC#+YAB@#p}&&#pQM2ZR8l_FSOkg#`oOmS;}pQ=xB{&2vVR#&$Kud4*(&BPqoTE9Gma9QZ#sCwW^5Zl<)"
    b"7ZaB5;!a#YWl`B&D|1}wJd-p``F<~aEl|<p275E5mgKAYH5H7RQRHGMwq^u2#^Qm<Wt+(^i~&akNo=0?)oyqBC;t$zL8viCuyALT"
    b"T1hQx-z-}eO`@LHQBo74k3E}WV6H}YBr=ncB~g1yHP=)1k#0Ger**>%_Hk1jILWu^j_3-&9qleGn&pKL?1NbfSBgL|#OP_-eKbV*"
    b"f8R~s?AT)pHXXxR`m6hZn)3Os+$YWmJm5#d_WHneLdj2{q<om?SGjqRp9X(pE0i42%!2l<Zc6=^<EDqIzXTHs7fCvQCQZr=e?uZD"
    b"HciP<MrhrnlgWmR`o+@3doF$y3u<_UKUDaZ8QJN0|CYdY*kw%R8LlHcO(qG9Sy&-?0Q}`ZBIETr(v(FVgCIJ-^Vg5il2q_?XTt`b"
    b"x=o3{T>k4@IL9@7sfgBs=I7_6aR`Z*HKBPobBPd~P!nX>PKneaHN0;<&j5jReR4fseY!u#_eUfn0iJ1*l#Y)boE#X@vdmBZ-KLxN"
    b"hAcSBfVz9VaKFD&9f6E#U@bLudoAGP1S7o`y4XJ5gbFG$iI)9+ZFE5QH%5pYlzDR|+XjhJWfM`40LHtuFcIw1GphqB1Iep<YC3_;"
    b">S^p&)n1KZ`IF)n9|6@~@&ug4;4hv8|8gDqi5xw(VuY%c1>+kH_IuoyL;-*Y49n!(%1k?d%(l`VgKC%IJ9#9E;hX>#ZH<Parf`rn"
    b"(hDHw@HGv`C2LK~%;^Hvq9(;ky**~e)x_!QVA?nI0&nIj2^2`prpiZk#~ht@i(hMO02vHI3?)cpN)P)4(vs9heq9f_=;<5R474=A"
    b"-zgxy86CLI-SW^yR06O}^v#|ALmu*hVFL0JtvX$_Wk{@lC8LRelox|_>WBc{MJRT4JuyL}Zdj;l{SdV6cNjbyOAnz6-^z~!tcDl<"
    b"NtHM0?Bk%of)VWO`Wp!C$;*1?SCI`vP2K2?j9eBUW)c&8uF|_7b{>~z&ofaW%?-hFBhFRD1{uS>v{OGX%+DLkx`kso+89nu6b6rV"
    b"qxuK{{)1HEziDWk>2L{yjIPQ7(%p0XRJWwmAJ;Y^Z7GR-1#|f?;jA?x<TT4S_AfI|nJ+<5ARAKiWf+)r-t5vF?iKj`^Y|-42SdXo"
    b"_gT*vrZ)Erl{CI#5p<H;V)&Kh|Jd!AjEpfo*UtdVX+eb=v-lL4KVoXCq$a$dyUN6Q`)@-A?R0k$SGsPAuAch{dgc+*R>A|UsJ*1|"
    b"IBd;mYP_4(+c<HG^qiDayO^}OBPmu&RvUKlmRfgpbX=ZF36cVrNQW7;zdpJbYhH%Bqe?(y5FLdHpQRIWJ`wXcCuIr};ohI@FgX{@"
    b"&_8`AkT!n}xF5^IEr5?qLS*~!$35(k6Q617j2-rVl^=~4G7P@$Tf9k)(=@FZDA%_Un^w7)fq%TY|G2oE9@Re4g+z{Zr!@0DBO?lw"
    b"-#!T0mNOCVt%v_0Je}L#H;RVN;EEtrhVFxS-`re-sI-{|wy!qLFV+z6eYmXmDuN(0=en9lK@`MdL80DfPgcC1+RWZ5BM9rPg2$yC"
    b"SmuCcjm<u^4zuWxyZCxSKO(iDLQ0bK8*6Sz{=|L>FARM*>z$+{U6YCgwq~XfPjE-hOwx>ocLYB~3})D3BK8D4T?{VM^Fq2;+(%+l"
    b"rLSuAhHpv|NjyehGffH6_1%y@LMd?p^-PS^o$(D(HyH%DVAau9UW<_g+3sS+g%c+84BLS)-Gg<^VUm4VZ_l)=t>5CCbdNzPbc@TT"
    b"CBs+p)5pijF@$|gGbVNXWhbJG)hGeY2?}u(h1mpK$EX|vQh_DX4k1KiYj_pu<J(S|Yl@`oA-gJHcYV>#K$4|(okxPtwxXc64ZrHS"
    b";ZqU2$3<uxkc<Hm&#Y#-G|_B4XxJ(Omi7<^L%#M33I)TY7^qGo%SEUed@cuZ^Y$}lHny5H^i(AO9Y<QPWSXyx<Kwz;HL?#B^``dz"
    b"WI80LAmf^DzXU-(?X;3GieESR!P#=}u%n{5q9Mf>$+7jzj(baJ7{q1BgPZ=|w1q!Xbfy??n-^RVJ<@%Y6TgSZ^=W%0!pTf4%hxFq"
    b"E0Cg~zsTWLiMK^!zV7=JottOZh>;`oyyxwisQZvj)L^JTZRhvyX>iY0#MBXHSIwqs8%Z8*Vm9*{HMy3AQmv{YX@b>!o#>+NOV*Mf"
    b"qn0V%t-=Q7pM8nf5;pMj{YO*N=oAr9TstG7z9^Nyiq|O1DK<s18BKf6jmgB(>1Nhs)?;QhPmAK+cEcRXD!+s*;MH$OqE@lk>CE1q"
    b"A4kgURSHYXNL>Kal*#RJYywqQ5i%Ym<MStv@SB)8i`FlXYrsh`c@}~BXU}v{7S<T^=a;#gAaBwLFVx}7I#fXy(yI^Ca`b?$2K@X_"
    b"RH93w4}AmaC*pD{KN?*6%v2~e!}BuOu-Dv96l?XP&YcN_xkGg9ZE_Z(jR2&yw39WzRuDA@_~<LaUq6LwwWCfIV+SE=UdUL0<Yrg`"
    b"SW<E<4OmSno!P``2#0==6@YbgIy&4~*e8owiKG{ie{+%@O%E`Q+jQhlEIJ-H;E;(BhO&8?ex9rJrx<;;hS6PQPafq#9>=VxHm4U|"
    b"9Vah1{jW@9oo=>zicw+n8>Zfk$c$xg`cb9vETk(gpqMAqA!owYkz>Uaj{=UiQEs=vL(q>LN{XZ2*T8)l)fPL{HxFY^VP4-`nYSs*"
    b"&=EW=26;t?E1gNOtd~O=40U9$C?8dX?)LrFLasbNXGz6PGkbnv8)aUU;h?8;)<<MPu{eOLM*$WNZJ)baEQWncFovdc%lU_WEs=9L"
    b"@5Lrp_fYs?AU`;&o5FU<qEBBJ9pzRC1qoWOJe=bT`s8hWcWgwRZkrGf(&ul)y=<hUptu^fCvZ@b)YJcuyEiIs@wx1vnixEgY$Px}"
    b"coZI&BLE-LS5lt2;|L4Mr=<NyNHJ?lS}7~v(WtAj$h~@5Y%p`A45*u@oJQuHV)l7Asjm;;{t%vp9+Mpy-?*T1*Ju&HO^BK-02NBI"
    b"A>)e+&69<mni<oIH>6m=%w_d!F+7fxFrg~YoSzJ&#6ZCTKGZj5I2wk<YlK2u?E&=VQ%cfS;FtDg?klJo?Be&{m$xbkNwf;R4&OA~"
    b"Uqq&)1DmHOaknJC-}`v(yr#B-Fg*^{BsOH9b4<#iBRH<>)V-yZwM#2^1np%a9~tTc!4aOds3ipSge2*J{bvaMfqxI}<@Ga$!Brdu"
    b"TrzpaUWd~Uz}Wb?IlGkk-90&BC3s_EbU&yaTRMYk^HhuXfpM57NU9q8>lH1kk6-4wP5uIAT++KLnUM4TbBaQXwHE5_*2D54+SoiF"
    b"2$UNu7iCGaQ&%HAJF7tIV9hg0m$yI;diQS_=o1_sP!XU*otYAs0iN5{%X|}1;|L$F%<IOBpA|p*L-t_H2s#tVaddv9esWVV*^!YS"
    b"?E)hQm<77Z-cf<8^4jYA@w?J7Ry(nL-TU-;*(r!0_F$ZE&h`!6cK}my;``#s#sId9-V);S!T)aV(|U1aq;DRj0Y~15B&cIDmF$AU"
    b"Rl>KFKC7?1R=?48=Su%p6RO=c-pVNTVE#7#N@b-{9Rk3$b5w{q*$*pZB=K)~0yBjR{L$#1FdumMLY<Kg`QRF$u3%aIILl{`;OVm;"
    b"HIgg%k(s%x;ch+SwHCVi4W-L<deAMe>g@`MR1KU!`pxBp)@ASg#fA2WyfO%R@`&6yXn*d!l9gI0cT62>&bt<~0g-L;r=S@q0sh|6"
    b"k63>6Ay~6$YfZK!V5L0&gA=(0ph^<r><0@#G1D>?9C>0#zV1fz@6U$8G7qB>tOuh6x8Zmc8M==CP(CQe6=)UWqLb-ifTkjaua0R2"
    b"yY>=GBMmW}Uby})&kNg9xKigeY*CmJWxR7TUJExwB}}b%*vC6|3D;oxM}{R$Vx-jJplei-S`s~+sq55%@rBM9Ay|UhUMga!zh`pl"
    b"O?TSq?R1lwH!MEmLG~3xf5Dr@d=b{?dH>L`#R$c|m){mTe$<Z8V>3+}jQ#SB3x*jJu*$(O*^lqpUZijnqLI9kz?=GxSzjj)Y@^&$"
    b"N|iF=nLBkiSL)E0#6FFDydoG40g}zMI%P4kiTL9*N(#8jz2ekF7p=Gjxp>uii;zRPAw&ZZKmZX4@M@68Jby5N87@(eu<BQkloKrT"
    b")Vgn4AEn`3Hp$uq!O!&*X0xDB$E`5Cuy^~|2Ks_R_8_0U_cSHBwTdrasZOxk_B+%cjTdDk?ukLsGd?Sce<}SI33k1KYP<E;G7bo6"
    b"6=Xpm-j-T2xf?zELH^E?4k1C3)0+JAU{=EygX$9%J1*j{;<FK*35`7z0X^8A#ETG3g8*i0fH0-Umjg1;dVTrs@mmIo1|zJguf`h!"
    b"0Z1;@{-5WGDP0%vd?0QW9`uswvcRA^qqj?kG5h;9w7j74&Q|Is;J-t<x-_BW<N%(|>dNv+a%W=$eNboczZ{ZNL^y!Wg`2bW8ClWc"
    b"8t;L(7;!sPAMGjr(OQ6)QNtGd9mQrd2qYMuFJgnKI85$?wOGmGnv2{2zi+H^zxksjPL_r=X~5LLH2>XHkYx0g=*WO+@$8XDz0cV@"
    b"&KDvcsK)tiV^quJ3bmo|@vl;sGV1Rzl_q^F@0@v}C_*DT8i5`mrAm6Va7^JS#4EsUQCcAfGTKs<dSNw&Zn2i*jJjb`Ol8BTpF`(l"
    b"XLmgeFg9-QulH-o!UDUl!gzF&8gwXj4v+CYyV1Eb6T2P0W}eV<R4yK1>Fg|X`;KuSdne2hBxd^r-tMb(jlJgm=5MB1+_T)bP=K~&"
    b"NDt$eYUtqb1+3q6Q8ec9U%)T4t@xm&E}sd{rxgu)<>M(6K1OPSF(x_g;VSsHDb9@qQ1IrW`&6eYRG(f>%2CM0SoW2qU^_!lQ3yXM"
    b"%1d!aja)#?HP^=WgHRES3|ibzpJk;}w})KzIrwEKM6cyrmN(RXiq*Z4<I(G-$19?g%tQD|z>v=GY`)u0-xC@=LGDhJZFZWnJ^q>N"
    b"A}H9%jc>#$d%~f<b^Q6@$ka(h#%2vA!2s4T(6V#G8XP5PxmF$p;M(5OdstiBdCw>U(7@Bns+yB<Q3D4kO<|oMMnwP*C!zu!JmGo~"
    b"79?Xzqu+IZ+nNt77{3C-0Q?~1GbjcoSaTvkOKtR&=<hImKelgo{g3z#V-+;(<;#?TC|ie|1NNEO4pkz(5np}lo-y#uZQ>tPuCKQS"
    b"=qy<8Oqj!IW()ncF-;me_MDpK0~VGjZ~78FsWvm^?{3coO$OY?!QFK-mw!6b$`L$hY*U{MIl?Zxb|on5F%lAO_l~KG!MP*Nr&(MO"
    b"|M#Fg*Ai0Av?aqD#nH+(CG~2WT6IrzAJsW`*$M|{DJ4(&9+4EPtbcF}Bs)MaP~T$z{H#MJ7RTcQRG?N+0c9y7p}zBfwE$s)+nh`?"
    b"%3o3gVp&CBh#{AecC7XhCxP0Ya>FNS{8X$2VRy6~z4c<q$!YnMZ;IF>3+Qn1ktOETgz1=w!DV=_6!a4?9(NLr-n*8066Ia9DHuB+"
    b"7TU`R&@2MFcbPln2J161eJHHo=uXR2`SOz)twq{`FBIM#>TSTRJL#>qSI|^VM?x^pay>AeQ5qO>+<#ilo)MK5dd=``SITb32^7#3"
    b"mxuPZqgIXo)|78{&FSCFaSL6;M18m4;JuHToQ|^q$HEY7imo%ht@5s^dL>?=oc&3f<Cek3N~<Jt4)%)PSE8b`JR;g@;E{nEzVL1#"
    b"6V5cMAl75f1tA$y8<2!s?u;Nqvss9aB@prL{AJ_dWyOe#a#0LkEgzysuE@4W^$O=g#-#rZ52j$A8{#CSlliGM5B430rX|s8?2qz1"
    b"<cZDRRezfTebqCoZBkj{5WHhlvcH(aZlBzJIRU5$Ych9lUn1&EG#F~5uNh3eHy&wcG<#MjYY}Bpw@C@#4f>07bQS@u+>CEW*9Q^i"
    b"1QWo4gaqpzToJs$3`|u&zuzd{#LM46D20E`l|kJ@m8;YY0_oTg<$*VtZqJu$GijmpB~XkPq0sO8jTmp_-d{+@sxXO)c~S3!1fQQ|"
    b"P?+^^gLg%-@Ec<N<OYA_YEX7V_>D&JkLYQZrt)mV_!kXv%^;s-wND&J<YLB&9dJY<c`)c7UDa&+A5N}l!l=UWD4iTakuEDEYw#QW"
    b")>);dOiq2Ms`6nNUaj}7h9{=M<Q4M^F7l;tVX<iD<2xi916|@9bP`ohk~-3d-;lUZWnVgwRqF87V63|${DgPMJ(XKjix6%}E0p6h"
    b"gZs8Iet>4oh!xQVtAorL=9wcy?!2-FRkU`@9=S+1bu{P74av@yhm1#iSSm+ii&=^Sp?cnyW-9~762f`vyM1EL-)WNKi#=+UN_J^*"
    b"M=6X^=C)VIXhtZOAo;Jy^zFQ^?(`#-zrgBXL;xLWHHu%RDFTG$sWe+W4lP~);?f}?Ciu-!c`DvRHz&pg;+TC~QnPtHvdA}ch0sNt"
    b"=zn@Q6Z{VHg90C|ym9``KSo$qUc>s-1^uHiTm&-lGS&Z}`W5B^Q<?a_E0So%qX<8JB-vg(-OU~48{_ZoKM+N`rdD(Ni}6_qX)6YF"
    b"3}c_zR<-S8VwHUZ&eeYKSY|y!+d1HW)j4Ifr=iXR=r8Mv(<1I;^7xd_R$0e)kUgq?>M+MtoZX7c3T6$%SW!E$J`e5|NB2IV?eM|~"
    b"6x)|?afJO{ryNGf)a<lG{p@+W!&*(j+<Q7ShHHv!8D2EYdn82De?H*}r5X910Up<gL`_&F9|j<{-;lGH<Dexwzr>3PMO;Yl7n)4c"
    b"xeUG`ntUxz3hb5d{_HyTDv{^WZKvI?dy~Hk6MvsrNLZ2SUn!K@1A_c24@0QylPU0HGa*kWZe`F&K<d{wwdeG4Xu{Pb%oRH?e%liE"
    b"?rSU0xpa9Djgc6G+Q;1dGq_8Ar-IUbS60{|@v^BD)QV!`UXs6n-p`@h2B;lJ8L~QhsekHCjyg-*KxO?xsT$X@UM9_YXYS!DZFM@5"
    b"U@pHe%|vHE5t)pF%(<003||O+J2I?B{xN%=(B0P9frI9XWZ#TT4K)VaHCsOR+$WbZ`MXV3^h+Eld#$De)Qe4@zmSQ|)g3;qJE%wS"
    b"$kdWYcaV7vhU*q<yn9r!cJqc<o#NkMO&4lS8mcYvyWNmJh;1DQ$6v7wTb(=!W(X|C&DXo(MLuhG&mq?3Mr(PBTY#kPj^X-Av1<t{"
    b"8rAx67@6f<$6pPR<q+;?F~TEs9kq9cq7V+kxmtl4e7{<$Kg>#H)MrH`$<fP%_C0Fan?E7zD0PokyLeEl1Hi&DbemC8$4LoT!#H|)"
    b"1|O;rfr=^eXTa8%p4E?G5L3IiWG>@02Uy`_Qp#iK`&l3gDF)+ZInB<cazKx;z%iF~=r`G);r9#CpmICF0-HM%;JAkGi=}p$4?YUy"
    b"m5{vqS^D^7J29ze0{eEcqVG%1Y9$j3(?(|c>3eem_Cj*8in<?cO8sUYbH^CqBTS!DeBAm*B_03Ajv3IZUI*Vdt&>Am5N*li^Ljpi"
    b"VL9?u3G^b{zK9cCxW@<bP&d`zJikZg12M0nobtmw6Gmr{Y~BVC$-?X6N18?Sv(~)RWR&#P80Wffy-(+V&KzW`d42TO%L4`Y6VQpt"
    b"+&PGjzJ<B#Nj&U|^O`ZwDCH0J2bsv2nx3=q)@bYcieNb#aWW@`zP{@}2!uQM(}_xY6M*%eLULSa4kaYOR|jYpUD;lOz@*j8i4}6<"
    b";y!|}^)SS|kNHQ@R#XIv`kO}i$rvwGHDQgzRFs78CA5imx(Kx2i7b=)D%(xMw+ORo$2v`pbknuwIN}@Q9T*7rpt->6JtCYAi9#aZ"
    b"s7j>sAUKsRz3*OEQ}NHNe<jLYWYeK-rB%&lenqkPU&X9&(hxOxH9gAzq80eNOfH9lS`Y>rAzNlAsi5ly4)4az;KyRJrVJC)wNq|o"
    b"VtK*w!~9evIJAxsZp$R*UTmFc?)tt%Wd+C9Cng+L?>Q_pZOBvMQjMR{l*BBYVpc}fWzC3s9EM%e)H!I+OFU}Zn3Ot^DL+Qc>6Trp"
    b"Eq7E^>ITnYZgSpz=mwX$fWXke4olEp)=v&$vwpWYLhz5Epg};`Zr8y6=bzAedSWFD1QGMBZc$c=?x*g8nGPB)htR?Ro#{=4Hj=<{"
    b"Sx0^;n|@X@-yR;11!T%7ZM!WqW_IXjBUTHI|M)m`B+a<2=!h{VA@}Y3-~5^WjtMw+p<IE)9Fc(4Zr&X@`hGRoCfvEGOJDoMX~Zl!"
    b"u~-?{pwA2$A%bwy-~M0Ov@D~mgoS?qpI3j2{`ogab{5QVlGc&>Ox;%h{HzpkNw{^M*yI0q`OPDX1D_LGUef%z4#gJwz@&CKMjrak"
    b"lq}UsdEet-Cc+Sic>%)GHwTVLtbvxX&{pUyuuwv%K^R<2OM4Y;q+d&0xv3=W0I~dzS()X4;nu6;QuYtz;3%-2jTRwu;dQP@om3{o"
    b"t@gx|&e>!K5nP{At;syY`hhgsU~n*+1m_O1xrIda2VB20%w*rQ$Jz7|gMjBY@<L)D*ccMefU0sItOvppdw8g4QrF3~2;<+KJ%__%"
    b"GC!#^0<n@tSY6C2ok^#$B2RzOLt0~6rJAfv$TZEK=fJNscA#$sfrv#M=6Bh^Yd%dxVKw>5y!cd=xAI7N!oKSX%)E3?Gom2m>Ex?q"
    b"%U>Eog~Kk<l4OxP$9M1Jc9WYJ#`Ned?R}4-4s;RT1XEyq6LQO@G!NQx50-W?-QND4+>{u9g1t({;uQwL^ry~foBS=^JvNQwRq?Zy"
    b"2_z*Yk>yyk7}vOT+Sm>czNE%d({p5!4@`GH6)O&g;wG-OY^;r8VF)KBoM30>JpAT9@Upmih)0(xoGvyx{tO9elG8sbynap(-W=T5"
    b"I%$Jl7J@Sj$z4uO0*?rtusNi!lZ=VC%Xz^yMG}USi_qHb{31wG>Rn<cmcZ*KMm@BO{+Y{K!zMrUiu}l~Y@E`9Nw)W%*OH_ap<STE"
    b"o8@GDI|H^hial@JF~7>pu{So~A*JDdg<YacbK<N8S}NHD<$H3*MVU{JECkK4)}zk7cVdU3=WL#O17b$K4-Fg+C&Q25Ec=#X@2pfl"
    b"6bS#1#5+SDgTJ>)wi{yblDWIcdX$}x#CHQ9f|=Q(aJ_APgduEuiAz(eC%I8UY$k~llZ4+w0z|uF^@BEG^Q_#$>M_AHkNPg!G&@QV"
    b"^I=@f_tk~pt|SYKR(%~IRyifwQK^Y^;q2@tkW~p`vLXnoqG%o*d`R-LL6>`8_D0^UUfXQ#SL+8jKzc-GS`smg2kenvU(ftp37nv#"
    b"+48$e0Omk>_1fZzQ)S={uNFvIVG!jq%7&Cf@L7JwKG*$LA%TSI0D(yGD1AECR$BUEAK96K7(_Oi?G#RtPSg4`JA3GTOp@fPW|<@X"
    b"`ukNJ1(IxcFw0nRz4QJ%^2U%9=PCdqFNpSZgUk`r7=NN1R|5Yh%Qj95=(C>|c1UVU_{s+S#EE9o9~ZvB%}O3Hvn(*#dyqjoYD!ra"
    b"AvWvu)f=|}h^@{rGLSf^T+o3b>icqz)v1-~kT98rYp2c-q{pfyI_QvQ4u=SeQ^O}MW9WQ|J7|#uUc@T+l>;XQ2%O9RM2#&djn#nz"
    b"r<B_k;n5qAP;-3pLk}FfY}Cz@g_eWI#6o*STE>OhiWd8UF>;oo(6S3XwoW@_7z2^XB!B;NuC-P=bVYVraL;tVS=5Qi;R74`Q{+O>"
    b"yHU=r6uv4z<0ba&(rB@YocV(B0L6-_y?~c?I`LHcC?d<z8;tGn=fl4b@n>kLRR5h5F}}$MWNerRMtsH~x^q4c7Ge)sVF+X3ZhYIM"
    b"nyr9INqYVxSZ;W5ABjwZJEmw#a<o`GI-uj)hU+#*+|$ac<ju*K?G6k$4P=v?DZ+R8N7#?ich2PoCbW_|g1eeJ2CHbgz<s^o_}<Ev"
    b"451z#B0dI{gWncVEx7WU@D13hp+e04eK2>IFt?UkJLDMYp)=du)b3LQ-C+ap2aL45pnVFHox-|xpl-nSo{yKLk&+k=z)$ddK-sX}"
    b"iyj~1<t7XmwP@64n$rWM<<O4M3Y((RYB(s0&ZH%`b4Gg^9swmo88BH)VN_e|xOeL;Y09vJXi&Wq*$tl(t@l}V@0lNXhlL6Y_}hgh"
    b"Qax*IZ+_^HdDM55^gRif5O~%{&XoTR{(<R6t*}Es1dDg&YPeO%?Jz{LfV&5l&fYO4MQ@)tw_8!ZPCEN>Mz*TQ)Bgujd<1QRXu5o_"
    b"p!D0v8u?zpd%faDCf3xiNcO%w2Hd6LV3ieTH0RzXI~vj>2OenG!Rp=gKctRv7y=-Z_Y=@hr{_1noPr)HYGGNBl-oBn3Z;~}BDBF$"
    b"u)ao4wulTm7mYPfG7-dK8a@eB2~?=iTYjp!tPwWRA;tcoKk1L*87^#m_3i(9Tx=f7Btvwse9!6*LTZiIS|6b6mJ9O^;{EB}ercJt"
    b"gSVZ<p{sKe@sMR$G`aT2Ck!qN-cjTJv3Lemz;6rLr>;xJ{=bGgb~^-BVNAG4(Ny<;lC)aq{NsV}ru6<182STDJvT#Yl+2hIdlt${"
    b"FXO)g>TxijwQ4+S>?Y3ZlR7d??^L{AaEYZojk_X&O;{POYzQ@!DETY)bzM5y(#I5JqT_#!MIOJCM9WhU4+(!YnV`zlJhIMw(R$GV"
    b"X81&h=R^(Ejma1_rf<4l0YPaF9+~go-tO$NbOzbys}{&tUjBoO9CZE@yNJ&UMFOEJu!PvMArZbH7jhup7Pv98ve`3Z)yuvF@TRqW"
    b"EWDjp6H4)EaUr&63I%K9y*-#HtAd%iwd?9lGJ%3xd}ih#{V4lJzteN$!HN5|&>X6nMb6*nz{=mS4T3|>pcUiRDEcyP9RXR(lpO@6"
    b"L-TX2x)%LbSQ-N6(ugJ#%KC){<tbu#AmHE?1Y@e!iw#V$&vX|ZaJF!zniD@}{<@AW_M!}W?s_M9`M~=@Nv+av9*XGng=7vLA2P3n"
    b"+6fJKX`c{<A6=Sv!YD{ODLdo8Sk45YlM*PrRYZPz9|shm(RI0u-+E19ey#-5#y<zRDx5)lHU@Z+wR=m@_TrlTR-|L$<z<tKCvmH{"
    b"6?cb~@5>sEDgEYMi6w=!#NDaBoi?20RPi}hnTk#rb#uFWQ|3?EW<}hVJN=t6aR7<$eo!X^V&se>+2gYUE@9nx!VE=97wtye78B>S"
    b"%(lS3z~N$QsWfK?VHrHH9mLm-;YP6)M>09+XEUV$b66-bGhoSqWnux2$v$c-K9|RaxC&!}@V0emrNIRMhTa1PDmptGO?sCGIWkh&"
    b"SRRYbB2!6QCn^{3FR2hrB$gra&8{e2Yw5q{s9+Fk0(OEUivE-uxNF*e*11$u>9nx|IW4LYOj7pIcFN14{UBGm{2g_>ENr#FkYx~|"
    b"JRIwJt*A#2oxS>O1A+fmmC}UEd&GdUp9&c>E7_@^AD_?kt@|^3Q*x%zA<#XLj(<qCURRY*YDh*cd9-Y(1o7hmFCwfB?D+n0Rw~jD"
    b"#7cz5Cu`6r03~i_(0%1$o;5u6r<Tw1kB0S#C$1M#wOH8kwwRk<(M5>w&t+{*2qq|!ybC?^5n4KFZIJwOx|M~f@p0_r$PV~c7{n2%"
    b"-e-(0<+&^BP+xj+K61Cz;y7Td#)WfwDm@Ef2`e25RAB2xsxtV|6F;TD?hRB6^EIJ1ILUvUsXNkZ<i<e)@UjYsfYFDdCXDAD5lmL9"
    b"u`F6ru%`i@P?>bJdsZ91oJn82^Qg_5&_H7N`jl~df}Iz17;RgDSB>yIijs#A&@47RP#j~++EP>h&}`YleL85A-jaxckxh~vLxPC6"
    b"q*rZ6c8?Yrv;_zmuzPV9Trlb2$Egu0Y<FZ@;evn_5HOm}D~`}{IGiIc?@2k^UEsRJD&2`k?zYNv?GQ(MoJQa06@@@Mfa+!T&fhdy"
    b"O&VATq?^Xz8SDa;7s|rVp+w8<QLk53d?D_X>9O^{UMK$ujC-i2z3@p|w%nP+%Bm}|6+P@d#83UJ4eB2%0eb!5eBePbU{B0(MQjJN"
    b"Rx%JHH?)Vh%TllMCvibN%<y6)Qfslu*N6^zBL0{0v=_+Q=8dT2nv&P*1=0sr>FI2fT+Z?<)p3z;J5%cTZmUTd_oJu3eN04fL^Hsk"
    b"wDaU#`mcF~gFM8S)e9{TD&jOrt7lCd@0K`DTd4{PnwXvEPWQ1Tdzsj~aUx<;L^FoZ1|4UjGBxO}Tspeec~ve`8+fv1^*J40?-%i5"
    b"S@A8lg9M1?7V+x)gxi7H$I3C<7c6`cuTsR{{*84nehU7T9oF&kFfN3>P7*%ZHrdD!@!2y%X$iQqRq3*^J0G92sn$D^HPaEr{@%3R"
    b"JP5^J0!a8UOw8S|K@VMO^!Is|#gYV%CS`OtyW<o><+TT%f@aU!puMo|o@FLz%qB_4E~y<8^ghj)F(V%x)0_Ia=>!_p_MwAU>|_yM"
    b"aFA1;kV^vutDf6cMrvFMzFadbCQla-v7eAz=Cq7y8a&lX-=G}DyJRMUN<uLgo9$x4YB8qa!1qSD{pI-9W2Pt=@G=1x3cp9VkBZ_T"
    b"!0>><xzl|e+jS&|$?mQBzG}z)^B;5=r=g4*KMeiGt5ai4T|8O$B021yH|!u8TErsld4YOz9C~`B^sddppw8GlcukE)#*o^2u*hPS"
    b"F9Yf!uf}QT4#&?nNkegrLN(B<P3Pwx9Di4;DuPo%Rwob`69V>LMaebbp6?VI_j;)+x!!pUCfC%ZYV(9a1HDnX^Cf{^Fnas`(H*K6"
    b"T@wK;Xe;QT7wVF1qfJ=EIv29k_|OV^OObMYNt@^QVj}E^)AfifB3xkjH9dC@nGCUzmM%SCEzi2>n?C~S^SmIh9c*>`hWE|oZ_974"
    b"Zh=XFDb&9Jyw=_rdO@c2{$g&Gg4cX$(aUj7b9jnbqWk|?;x(M!gqU!?t8#+`@ribr3p+@X3hb8z7fY^M-X|xVii2(@!?=0AT!OS3"
    b"rtiM1g*TTmK$I1OjIcgL-`MP$v>zkPfYrHgOM7{XwTY1#&Ohz?lT*S8<j?0R)JG&*H~J!sKvE|l0z>1q8kHku(9RR0t2^*d$}dy5"
    b"PAI4(6l-?aU6b}I04{=>P2A-V=Kn~~>5~r?Wp-YfJcd@pCXO(6p(p%Q#zcIjopfz%cTKXXnv`dQ(O(5m|1{We8S5kt#Pf3>nyue*"
    b")fEDk`h9Qc*Q^+8Gg+*T+|h#{&48SZ%-8&I@8?@)u1F(q%XXM-nu(H}?wG6)68%1(+@m^sfHFgve7Pb^{8J?bd4(y|+>oH+=a2@X"
    b"JP$%6hl)oEl<OZWDuDKnQp!$k<R(iKWE9>+V1OUwZu(`7`BC#=jtws&EGZo8@;BR{mr-Jht?AQ1)$dHZzo;cgVFc{RrbH=s!%P-M"
    b"I;if4GXxmHBSh?Qz2bhT)=vyRjTE8bt(E+aW@9X^Z&(%^-EL4$t1wx|ubch=Kp%>TE5V5@iF=O=K#n}K{M`t&-$Smc_)go81!V1M"
    b"&GQOKFdN><Z4dJ|+d_#y4@L&sgL`X7CdE;=JWE(c8%^Xbkgo8k=t6+1SB=V%FC8i&<Sw8Kb?iSpaa(1qR9XqhKJQbJUYyr|+zPlZ"
    b"d(NYpIJ^5wV!GE{)fqDQhJ><%v0(7zj7Q2W&wE;GQ7_v)?bF}axiKtSvfN|s$L6K4acF#+Z%@HpFuEs5d#(d(G>6AotSpW8Hb5PQ"
    b"PEa!;IbCNZD-O2W9z!S=;nX6v68tKN4!nu{#>mEOZo+>8S_i*j#o`~Q{El8X=JgcsfX*a!?@;8&4;VwqEs#mQ%T@rW(gIVd?)`8g"
    b"Q_-0AdM_qBl9nLd;_fh7X?Sd#LXo5*wbw@6*5PA&^QN^9AE8rmRLPQ?WoL-bVxNT6`~LWml!zaO>DyBZyRhdv53QQ>pXWn#A|&BD"
    b"_B9t8Y%h{f`rh)XBi(oBi?|nydJRCJn$bzG0$x9WA@}8?x#)c5<qThT#={0YWKSmE-p3C4r8=kr^^~d&0reVRSceHk%cMpj18Z@~"
    b"%vaNPBhhMW(DP22-JTL!73FoMVno}jPXmmqr@t|~;$Vj-6sN<&B)Ca#(Fh53g1Dui^EJ{{oXQOYtt{e72%q9)QsQb_E|#chLtD*t"
    b"K{07cQx~Ttl7z1cjZCu(lSHU7%|nHOq2(Zd-dpSGu{<L+FKiI)Ub#u_nB4J-L@>)xiE@&f2@)*6XH?$&QESHS)YwRg0;bJY=k$Te"
    b"m>*Ye(HZ=Lf?-`%KkBSF47*wo0Wh^d`mHY}G1GO|JY{WhHl?NhckdTbkz$ZJ<WxFs@1FXT)mcsQYxNbp6@-}5VKqZmMXii2_W(`0"
    b"O>vw)jY7c5h)C4Io~!1c^uoRR>B<vdq49jC#LhboGw20nudKboTqU2L@Z{Pv+d=o&OFXH<>kdafcp0aj-+Zx2C-%E;vk>XxKy<nY"
    b"-*Ah#92ADhig$AUnYDyMbFdKvaOOL#j{B=s7O|V_3`sS7_S&y<T<|TDgEC#z4nANaZ6ZF=i~FdF`}$_b32_o_{S548E-EdetjNOO"
    b"MR_h)EPlh>-TK-$DO|C*hs{hMM-6%S_%3XWqgbyP2r;-R*pP+*>JaGu7k|_wn^uXLs-L}MA^s=%$E$W0uUGKM@L{bu#bZB5VylSk"
    b"yX#&~L1siMRiC|ZZAX@dX(cv59S^Jkfh%X4w0(ol{%x#=tB|nvqhf`#W}`Rn`S>i}!Fu1bw+_|s2p^8QMK%ka1LM_U6BJANG%z;@"
    b"Yjkyl@C7XS(pz$Dyo*z}%jngA=>J*t{I98MWD?)_@3x1x)YbN(8NA&B%wO`mRqc}*eh*8^i9d7w-3wy1jZoOdrFk?EKICu3kwUda"
    b"`D9V7xs|#WN#1@DRfmu_w9MIos{Ff<w+8w8gT4N$S)frR)WJ=IMMym)tTQ6<u5bHPO@G^tY(APebSW6gK=}`6r#R?RQ(>;hBY(*n"
    b"+01gStdfx7Cd%zrAPL3DZfES2*o|;NXHaI?y&Jp{s1#m&0usF|_qY-v-o38eO{@EoF}rX+u*G8E)~?e)>uljqB2us9v6&C<x8V}4"
    b"Bc|MKRHN=9f(Ww2$b7_yp4cNVrcWJhWOzcBNkc=%SaA$dpZG0y%~-8_5W^?=7S1Zdn_Fhaw&4m){*as?4JEe+>%QP=GN$0z_~Da7"
    b"DY1^SSDpu4xcWe!{sJz=LRdyQ6w#^Qsu>NkXl0Mp*$lTjq<$PgICM;>Ofs653e!bIea|PN12%rW-oa_0mmD<&Kf(pkbTa47?Vp@^"
    b")Jx2U=J<GrKvv%{w7v)hBE-v)EuZ^VF$q6|*Q6T=vB45fW@I*Y`tEnDNm1a=X_oj){)kkmIGoj+MbTplDuR`}f<DxJxen<%%(c#_"
    b"Wbxda<x$E_WF=q*?|`v<T<+h}Y+j}tE7>B_IWVMCgwfZn1N^HP=Nk%ICb3{@`A%um0dbVs*Rj~Xuj@sdWa?9{QHq6Au6_{TF8U`A"
    b"#SEduaY)ga9sPP}YobScO9qDjed=f2I1<!ezNkM5*gpTX-Y_{HxiTNzts{{1Z4kxn|3npQ6j8ngZt+z)7`c@r#|B^i?+Nq;uj}RX"
    b"+PZzgsITI2O41%8NhwYgc6uMWg2EZ}!mi+k$vd(Bx={C6(PDb>(OM9lgO|536vvabg(L%GIAe^98c(kA9_SdGGp9vPmzcK%Ld34>"
    b"^N4lDP!!n6uXw4xN1@pTbkweDHhqW6z$E1iL0QinU=kpG!UBA_`NM^?j6~Xn3R>QZ8f+Y`>yXUVBX+(F=?(;4u5=QfP`3vQa9cP9"
    b"9Z9#8Pk%WeRwDv5&r0P?0ds6g7oWs<^vps9?4&7)qSs-)>$p;Q1P*mlH%R*5-x|UJAt!9`Bf;yB+<zMRX+b`e&SfG|?*0w74QxGP"
    b"M7f^8M@qWxtWGU7_|2-0TZ2Vn*#Q@o0)NPX1;t@5@*>sa)3R7QxR8c5aB0Q`Tx$9%fgUf%*c(nBrEF;_%wk>p)d8fhoA;htf}{zu"
    b"J&U`^wf?<YwBIg188wKHf_(6+nlW?Ld%iIbHWU9l;oyt;=92vv+VsXQArN47bgBjMNGhvICMfJSu2JnvHt2ftHB#jNu7W@HBKZCx"
    b"<E$CEUW_2Q5>z<@XGD^WEIX)?!MM`$homy!Q-4P&MEpmIW;gm8iL@_V^8E~VvKp=MKR=8(xUw&g661E0iD9V@xNSJP0*P(2lvXj_"
    b"%X$63JLgeIvus6!zy$gNHYJxBTr}<aK6q1U0+r&A$6-JQOVgSpdl#cVln3g?u|LZq`)4YnLLwK3?)=;{OF2LDW5{$U{Nb)x@V@h!"
    b"13LicAY+CIB9wG=+sVFJu#8o$v$esx_~Qm)WTNbc;q4ehfKDasT(%6KaBv#>;OEeCze?o(T|*>!-7CFuk1dc=c7byjgm}%<n(ZJT"
    b"4&C4UA8`9RjZNz*uJ)vIvDwyu>^K1u6Z#Xe)V>H0Gq|(0XKo{ed&AFUP{rKQ6aaQRO)Ql>7@778t}qDlK<@81446JY5n4*_rEBeM"
    b"<>ASXsp8iA-K|T;F&|vivm`Wjt7BYV_rHd-D9GJIPq!A@z3P`MjWB@O6F@ShBS|2nsLuZsS4y?jsCdyk1RpNftxoN*8_pujUbb>?"
    b"%|!LJ=agWx(vLxa2*!*VC&p0vT`%e_e4kfh0s(wo?OZS_G$uGq9p+u;Hli9#n($=uc`2jr6{yepTVjm+98&|l0v}tBU03`lPhJ}B"
    b"QpW{3+<W>46?tFP=bcpkz?|a4_p-LDSwzxCbT>Phx&mBQdQ7p>+b`;%rz0x^!sk=1B=4UtKY1>blpHKqE1Zi;qT8g$58VxkSNfmM"
    b"vgiSTQ9QRR4qU=Agbx4OrU#76c^DU<vU>VzPdt!VSE;sVJx-zmf&Ml<C)8Rn?9*ZIl#B`@nmOV!>CZQ7XYjZctz%r*8Ajs%x!ubK"
    b"jW3;Qgg>{Q{swb0R;EXI1aZEz`ilouYhn~JbG7?iU+FYZ!(3%X40i#j@aJLgT3yyp?zzG&Ppn(~RGi`o_g3#-?-!B!Nv9gP+gy?<"
    b"kLXL<6=eBeE}Kpjcv4h#!v1dfz0FR(Wm=;2E-TAfJL!`7v(R3I3_2|nlC#20kkG0P>(lM`nAu5-totD3NMsS6KMBeqVMhCn+_$l|"
    b"h&@}K@J8|sH7w)vAEAUl#p2x~WFo+V1es;p*z%sHOhIT~IWJXTtyv~4L4ZMDQi`-)J?85n;Yny&Z<Rd(vI;FfulZmF7mtDW8UvOK"
    b"=Qr2?qVvgwEJY!#pC*4)zFY-NJ0F3-WtIOTtnBlnhQAj-i0AtdRPG@z5S|cUloLR)W>g>k;7YYOd94^ynq{XpT30`?<BD>GZ|GB~"
    b"Ul2#>_APyjK|&mw?i9)MO0ZU5f8~PK9~W?;Tiv`a>?GG7m3YZo7rkpy^NBRLoNmKaQ9s}t9iW{O^J1bgv)nTir%Fo0IG`k!3RF3C"
    b"j?b?NpD-DkEIA5Wn~>qnEJnga9fejCyZ{B~%2D%hTT$57Y+@vh5~<sk{FtPZxVl(?1h-f4g#N7gFIj0dkE`?Ye%DhKEsVT*X-ua8"
    b">T1lm;Sd;}2*?bz8h`?HEo=H~>HDqo?lk-fAdO?H+)U(sq+77vW^C=H_m2Gbq+7`~M+w{s)0CJt&DIN?$PVQq18~~9IC?bN<v#TG"
    b"OGVMHAKeSJBC>g=pg42riM(E9b%mdeY}M<>-vSqrZo)x8hi^-zUh&X)Kwj96t#`x)p@L%fW>-O1Bt&>sF+i!`#OG%E;T|it=kv$)"
    b"7X~)E>$gPIoAz16aY^uV=!M)p3I+~bpm?WHX20)0ESK&N@pV1ZD;?*<9q8sjMfN9>&5LEiUST!)p%3ZclS$Cn_XEU)pIvtgnHHI@"
    b"Q!u)y38H9D-gLyxr?j-)aI;cTmgWpp|JfNtw?!EAY;sDQXla93B+7l&LUm;VnMq`XcQZyzz<!}{7ujy>b-fkglTGsi@wl=&kJ=a>"
    b"TO-EZDx}Y=<#Dj94}`Wo&o%k!8RsjPCR_=TN}P^mV>^t2Y^ZGy<-Q4pTH+>phv(AB{1e-r4wXrD$Z&iah5QfJ_-$@2wXQjb%XRn7"
    b"*c4H`9KA+X>cRo>pur*<{A5lt=DW@&?(<{jm?!%I@=9w@c}L9Inke+y_gR*jHjgU6Cm;yEXr6w}s+h9xz?cebpI9zURT=f2{wiw)"
    b"va!j4dr)11VPmC!{G5!+n==E8q#ezPxX{m~J?iIrgpl4Zq4VqADWT4t<3}0iPW0Th*JQ1zqJQG<0Z5IE9(zNo*cUlPlLW0gj74cC"
    b"v=PPfPepCxghb$lA~oY;Lgn~bnz+W8zDwx0-a3hkSHOJdqI*HbT;wSIlxV2>dj%{A3BLLgrf(*HZZoi*-^YEv_CjW~5Cjo<Z9@NK"
    b"y+-e@YPjE!zv{D4`(}xB<il;jnHIqh`xrx&03-SJ{T3e=dBnJtUdE|joL?7k*(eX*zYc|Ij$t>&ITbMuFUk$dSOyBR@Q;xy|6yTz"
    b"U_y@o16XGf#?Yi4vt?Zg*QbR*+@YH(15M_i4cRda3o~u*SHd(EXk%@t6K`NB;+OOPz<YHcV!DDRn<#xqUAEBwSFQz$1V`NcaYn$#"
    b"eO6G_Jwh{<=VVEeKI$~W%jes^yfn$O%x%Dui6`KEItHdjnNyGe{(I6S=62$O)8Y40$(43xbEkQXm~*%!8*bYA|6IRUKYsxGu|pX<"
    b"<gslyDrHU%gf|FbCy)I7HGoJBjoH3DhcjiU7aFbMn0uzYteE7cvx4~KX7k~|M=F34O^<s*z#LrEyn6@E*x>|4LM&x@q%dh24Yumd"
    b"MVo}WK;DsBsW2um*vw%k5)8ThRiItU@lqh^z)+=bSJmPDDAur0GBr?^#`xMRmOy4h2e?N1_P1_o;ejyMUg|+8LWf<d&=Sz1J~(Z6"
    b"sTUqjBojCbOa5()b~f(bw4SI9LXC`Lc<<lQ&u>Y6Ug@TNxha}3RtF#}-*LQqxnTaM?|;&ERwqhzd{z%Gnvx9zK7nz}6btK?`cG*>"
    b"%g88TSc9@aO4547$NWfcK%K>E9Q2ly4$|@3EObRy%L{MGGd|_iKS9E(4qPYh+vS)Pr1lLANA6=|cWQea*9fwf0UxMwm)2`KBy3w`"
    b"K%b0GbA)ujZ<Xt&a4W`b16eO`1pPsv%bKf=CozeD49Z%$Y_ejw3gxClwE3hr2Wo5if63Pfr`h)AvE8dFgZ}+h=eu+WYN$Td=2^+#"
    b"*UG-1lfAJ9De#pVw2C>J6Any(EaUKPiC>Ap8_1DO*I%7M@K+~15`wn`)X1n&zz4x))!+<AvR_(EI-A|)>oWpws^3!6F%iM1)OqsB"
    b"LlV(cRH;t{>&Rnv9{G2lu$rfI{`-Tj@QS@4Z%Fv{Ng$L#Httrj%(_B*wHJ*&p>`EYo2>29a86aAbmY{*!<gM4?^L^Edpr$Xm2R$C"
    b"#X{41$u^te0Z|Ko45Ez>lY3kbX)a(gaz0X_;qnIdl0>!T1N4|?vD3j`FUIKAX@^d(F1e5tB7fn@v?atsFVvH6=BBk~LqI=NT(UFK"
    b"$wEsL9=I=#0HeN%20ZP~V%7<M$*tKQJ>pzM96s9Rso^fjSO$P+4=wcl8+NT44jPKIA?kxyXJV3fUtc_*;cdd9hiPgH^bQ9v53QIA"
    b"b6&2EZUVt~2Y`5Asez>IA#vygd{(!oazk8&sl(8d5H{8m1nIHe2|Ai^cyr=;7elLt_x(zVt@_LlK~h`kgmB!dOQa}6)s!CpOBev2"
    b"71pj$cq_G)FeG$uwB#5m<4|nRWG`JCu^;YPCL^@9Yr)?07wyVRaVN8PT>bG?;~Byr&~J#?tlAcWY}W1jgViAA!PV6Fn(<g~rz#iS"
    b"Ae4?euxhNGT*79m%g%`xRpQ>Mzf}1GFXVLvBd5KwuMH|iPO^qam`&uU(|4LY{Fwi3m@RKG9T&21Cy1#GKR&eqL`OStCLDw0<`Zx+"
    b"=gd&)@q8rmHMEaIE8O4SGVb=94(e}8Ze%|pFZ7MB>S6}C+>5a-g<@?1TWDoA^rTFmU!~A}@*E;3M?)_kPOn1O84sp9^Rp*Ms{U6m"
    b"0tTD%Fu(R|eJ<sUrLREY=g=3V7$41U<4npi%Rn41jWJfLH}=WD>_eB#Fbu%{;T>lBpF7I7e2~?*9M_>6;`y~5zxQUtw`QZ>+g=ku"
    b"cXeFfb-A_AIb@BjKmnvGYl_S>eL3Tk#~u{WCPdX<x13+&ne%m9#nh9#crnZ<pZh0%i_yl8R*Xzh8f7(oT;6z%39+WxH!eVD$3hIR"
    b"yVy1uI|65OxPdb%E`HhFsTj7H?J>x0AA4;-H{K!U^$Gpy+mm43<J2mQj~lY?-bE;GcBtBIRfYO0UMV#j@l;j`>IIzn5LIn9cb!n5"
    b"mNwUKz#xlb2LAaH@5xpV(JQYXc-!dB-a};8`U22QlF$AwR}Tv;u4P0BdxBwjh!V-CPB@BG2{9REysU`~)0WDUV$ubDk(bI1kZK2w"
    b"1=Mj=>ABcQ0BqfNFS(8vC&iDW4DR=7EO9^6=m>q_&(0Zbclz6z2_$LnkU_B+zFXfad}w#bLK;>BTo~329gvippuoM`vizeRRCHtC"
    b"!he~ltXKdA7`_gEdpco*k6W79w!wnNcy6g57vF>8J$qX0Bho2S72T1ky`az+Au`q~Y7tXZ5>hDEjD;c^F~VI=bxJwCOJYMLDUY16"
    b"_Et5Tr#}cDsA9I^-aQ=URkY_}n<hvKJMI$X2ow2DM64s9pJ!|klNqH+CN5szbG{axck71!XlM7%6>?pfCC~a-en-Q%zZ~fCyRh!X"
    b"(6Pf{qly@Vj(+M4I4~QxHXu7T5kSBw6Vnqubhdra-@%v+zR%71hQEgRR-~0-QY3H4P^PULo9-3OZ#4oJRlXg!<>fJ%Ky&UiZpo6y"
    b"Q8A|SAAK^0c3}ov)p9`?X?n&w0KIV$9GG@bhUfJ#)FMGfY$Zruh6pmgRCX-6j5RPPK|a6s+pWL07bL_tGqS|rn;1N-bCn8n>$X3R"
    b"0Iy98a#<nXd3<bq4oD^O^a<ze4V!j*^s-=eF7k(wkE$Ji1~C9T{xktW;*d^XBK?}A8?IW{56DC2Z(7*VHC`^NleuxxS;*Hq4Y>{<"
    b"+~WGVTYlw^JAm}271~NJVXP4N!v%k?lvDOmE*{qgh8s(9xO{fyj(tFqf*b(LcG#0h*;ZiQ7Ub+4#FkPWT8F$gGm_*S+`eSL*OhUn"
    b"(0WS)-lN-vl3)7qF5mIs_k@gbUKUv1J^wCaAjtQaA&a_2mIRJxz2er~^3CgG-f>;J4p;`<I`Er~ttG_@n8uPL7%>It-P1GfkM?~)"
    b"u<86XG?lvdM;iAOvfZV$$dTISkgO0REWz<!aBJvL5qBQDH?W;q_6tM)E)0_o8ps7+RzGoj@}3LmQ6>%3L$zb_%RKqTlaSuy+3pMI"
    b"6%1<(nBei(ur45)W>+_W{7vkXod|Og6L#uXZlxKdDbzjMkK*!^!$>oU1+j7N(>#b@xYV$5L?u~0EF}AIl;TVg2}ggZpCju~_R&Nt"
    b"PjSvn>EDgqb0j!D$S}lL(JQz8dTdMr=OyRL`W%p(0e>D&lnV5nu(9H4M?qIy?(<kAobh^RAlki5{!PhE=?aY}1gBQGKdYgp7CndG"
    b"-KzDauh~fj&fRs%RINKML9VTVTZyTOJR!IAZ)S;_a3E+iwVUZ!;cpM02yZ~|hMkP$ud&2g3hhewVAV!2U$EXvr3z@CRuAbf>T-@6"
    b"bhs{#)6Q>y!LuG7hM$J42G5U(1tkUFNph?3MRv+EcFx$<edWj^Pc8YOD;kueT-)6EKO&jdJSM9_<;z9(GJjoQb|UBxwqqI7aSw2@"
    b"@}kh8TbBY%lJK7_czj=j`er>Wk3RzTufz0DNeZ2IL`t{<o#$$Kg@VS#EXB68OiobbfY%zZcvJtVNNG-<N43EOli)XugQ>j@s>OrZ"
    b"N1vO%1~#{kdLV^~j~M{~WyHoD@_QnSH<f;<0A;ThkUM9gNrpURU<heIqlh)PtydBd%aSBnd^hXw9$K0KHOQ)MCuf8()?bKtuhZX7"
    b"uL4X34)(*TXJKHn;qUI}weh2+4zoR)rddKB6xvH$-I4L!(#*4{(0@-y<RMQ#Z~Rl2m6$<SDwE`5>^{SJ`kiuQGwd`iM#cPj^f{Rg"
    b"QC`&$o1$z+1}@5UXV)Lz_1)iU^_?MA<CitcOA&OaLW%Ur@&D|c_8gz;tWf69_FoK{`|x)mHI~$A%r)u3xtpIUD?vq&bW$4`bCR1!"
    b"HWz<)E%}pJ`A-PmqFR!thIl+yrM*2w!*PdD<n{Q|I8e5uq>l(BU7QPy!V%MkvdU*=Hsg-Kqm9uo$m?TRyZ00FIT`I%-J#W`6-zUe"
    b"Ai-;cJLsd&o}1SQ3p8EGYS&Ij8j=&Cw6sVo2CXG4>sT`0P;J7RQf9#|e%kVz-yGrGh9esB1+PQ3nK=2HJYsMcn&a-Ei3s$c<J4_1"
    b"A7eK*OxiMvEuDV3NvK}Hai?>2<*crDBZ~5G9buA`BnYgv6yer7aAz%lqI|<8Q={5h)u4?jxiH{8pWsZ#&U@0ZPGpslQ4<)N{%Zr;"
    b"t-U4Q;;l;h{c6JE^8yPj3g;9Ht3sbM`L46lHsgYs86qbmA*3`bJnl4=MlPuN;G!I&DIHQz#L*iZ$e?;TM*=#OOm@b=?x7fP4>W9m"
    b"tE>LZ5K7ZWV;{il3@W1|@niEM`Np0Zvk^P`wYQn`MWu8~<IqWGOqsn+(=1wJ2|;PP^7{hWEVyVQofq-)QIUf}5g^B(bL6nxeMCM-"
    b")MbfQGflN|>&hXG>4g4nhfSdAAo1OF)h_eRk9^ZSSE`KTw55HrBXP(b_$c#LioXaJd-EL|fmb(k^uiCMe+GVIyv*W}z&pVW({VM)"
    b"UrBF03l<TnCxqt@hJkDnO3&gP8N0ghcl@ZbOQLb3r9K%E0%gxrKB<;L>Ut(&4#1o~&<*<G5vyu-%tm}U2i;>xb(Ddus$mkj0|LwE"
    b"xvY6FfTD2u-aUf1HP9;*T>8P?Cq-FNZzP$qZRsu1SA2!Rp8q+tI5bn=?^$%8009z$&2bHD%Z~Rah_=EXYvWBd!28WCX{XPgcdhMU"
    b"qnL5!_Zpy9QS_j&wW50fH}dzpQS5cBDkl{F0(XNS+N$(7CMDGtfMVhVa0G|-J~={VvD~MZub~Lcsy>7;<i}Pvc`teJYU%E?*`ENy"
    b"k8_0uGq{yyeCNnuqc;GdA^Lbl=0x&977aMgz%PRQ@r{Gs{J<rcbXIQml;M?Q?$o5QQdxBMH058v!nCJ2^w2On`cNnxc2G-vCqJ>4"
    b";8Fr(Y$5}9zvicoy1;<$*6bl-^@ak|?m;SBLNl;%TfgzwEsMQ4ZnMCsC1d45R%-~(@b0XN6_mY=Dx(V@_-sy52}F<fz}#mw-c#)T"
    b"+;OP9GO8e=q=5K{2p82!g*YEP1OzdnfY%`x8rE{PX2mnYuE9P7v;GeE+?_QW0$M&CNngn!A-}oP%|uaO1}Z8f@9inGP8T24OaO%v"
    b"vn-rI+M9!R(kTVYifitB(ZYU$=E0!IBdcgBkorC0Yv_t9f64M-1BZ6Rzn)D_Yv`_;iHwvJXPz&LBmSSpCxUM?P_qQ<naeGz^U)50"
    b"^O`EI`VkZZW<K!pB}0PO$$AEDTI)>?OO#6?_^=>*{_5NKU4t{4e8NieDrq???h$-GZi4$SjBmN%`vx~YwMw1iBG2RBU6E9cjLlu6"
    b"2q)OUyZ&-ayi(kJY_t3s*VDB8f(2}pY#VoQ`=40!B<HUt`#QGt9pg?w_T{k#hr)rE?_C;kz>42_P;3F!qtBRZG-5#~jy~iumGFTD"
    b"^Hab0vlHYBZaO%2h}k1AW~~ilP|GoVTwmpl+Du#ND5kwbGRkS#bB5r0$Ix{HV+b!52o_8yeBM<b-cl?z1<T(n0+LR1PNu61WKwYJ"
    b"eP_8ot+5BGjX;qPAZX%0Tr;V{*Ouu%);mAZwCm8ImCOlb5Cv9*L~+0~PASW<!Dhj|J$rcGpMyxcCB#Uobx2j^wR4DWqvwV$!270T"
    b"0T5#D(9wDLMN(k~sJ_u*qtGV;Tb#%t2h_HWj*5dgdb?dQ(W+8(%@R(EMJf)4$Wr%9{ca9vw$w{}Gkv%u<j|NM(?k#<0u~~)c9-cJ"
    b"77!?-gbVCs@yEx;=BhhTDKkj0HiKAr6=ack@gJ7~V01snh!#uMA+^r*0bfEb*16ATsfQ`@(;%8sdj=IpVh6TDmkhHIOB>b%0ZA4)"
    b"TT8QggaeOlkvpGQ-`h0DC|)5wx?VW{yp>pqdfE_yhdi`S3nN-Sl^OLcu-_Sh(L&E4P=RcaxvMiQcm$&fU=>r)hC_(|8WZmVA>G`R"
    b"|In?b&oXUTIR6FU{5Z*Vq)*|;>Qwf|1C}|5dO-a{jU4$oWUPw=cU?=FRKr4gS_X(RhnH%)ulKgu&e9N_2VDB$>V@0R?QRo=o>^38"
    b"&I~Jb2uy%{kW%mkN>pvz0!3;yESG~Tx)EgJH8!$O_1%uwaXP*rIC_fufAr)bCGGSg!Atu_6^_V$SCfC!!t7q)ka5P&quaZ)zNI&-"
    b"TQ4tt8c)@KDOlM!D496u#-zY3c|Kk?`3+-VEFWc9*HJB$b~l*&o--Cdh<0Cbh_u0pQi(L;q^Wh4kW`AOmrbZpV$;R2#s~PVW`KR%"
    b"qmpQiGM>P{#L)bxv7>-eb9_tBz8!P;cFu^N4FLcGRB`PJci5!_hgk{$Az@4=${oc2tKJCBOAbmlW1g1y+Nj7=0lj<~lg$~GAmrPd"
    b"@^}C4EOrklC#70VY%G_w0?`Y&t`sxQFNu}!Hfsd?zZ(r~*m+IzzL`G)CLMkvJcV;Em3V1SU@5P)!UjjnsId<FfxtTwURlRJyWTm|"
    b"V-tmoR!@Citi;p6Pr6qMiZW?&$!oY=IurkNYdW}FWTYEoqB>hrx~CKrAmxarMo4jU2rt8(#=A`EGo)(0y}~?WRet3Or>UGrf(I)}"
    b"^uHCJdXXU6{uk2fu3Gy6dMW;NwB$sc;4csFWT;K?MuSVIOe=&z#E=L6PxAGyhfknMn{{EOi$6CB8hWLk3Ne^<(m2doj{5@8_5YU<"
    b"ntq=zI#JlU&z`C~(EG<7W!~6KW;3qv`MU)xod;h${sl8LAWUjIc!@~KzpBjoQ!O=ZZ|N-Ok<9Qlc4Hmnk!`(uL;;p09kl&^9L-<G"
    b"By7FNr~V?K*K_qxOfZot!>}e~6>dq05T?h%n>DBLUJZ}TJ~NrH0Dl3wQSHg~$<zhPL&CQXuew}_MgPonYaW7tv1NN2VBfc`;hQQM"
    b"STe(bM`2qiZTbFxvFl3cb4|pPA|E$C!C*dSMz&Ea3|i~Z1ECtUBad1h*23xklL~R-#LI<$3}i4SFp*~mSqsp3x-&e<-fydij!Lw{"
    b"5MZmQPT1L^I@%A&zVv#-(ktTlC+lVWJ75FB(s1t_f{p<Avx>{{4~*;kAG!7;2=Vb8g=PuDhs}9&bpMaDEsj3Er_C*Bp#s5zd}#$s"
    b"&pMAXlz<yW;*zMDwMCKq8t|DVk(?)2C5rK6Z?bdmMZ8rKi@>MRXUj4N9i)i1F7)`KZ^1s$xHI@pkaJ3@;dc{Uo4d@(K-gaOOcm{%"
    b"^YRG3{{o7*PIvFT+J@&`zhRIAa?`;d`pER~<9w?mlcY$BfE|xR(sbWLNOwHLiZ!ecfKro&n0lz<EU12-ZtDvty=T1%2H%PcDM`?Z"
    b"HQQ1}X4aPw+l48~@6d(?nOU(_79sqyMfq<2k|e7Yy=r!+>E>O?nEXGk_tEcgkM%pvNByos#{xbl<7j)nufLG|`*CYYY}TBQc;qLS"
    b"|1vn=0}SMHUrU+G%&sI^&~eO|0?>lAhaP9~NnC3!#dy9}VTLl~4-etMFu0tFsq&PGA!ra}evKkLza&t)MuH|?NmqlAMYprt*WBhL"
    b"8Q<0=RPtRIf7o)ES1b;N8`^ZaP+jRnm`VIZxo9aaEL@T_2_eV816wC!{w!k|`gMN_KP5~;%}(^sSUnAc+CV*AYRzi+uFsj}LM4kP"
    b"-gr;&in4^pZos2#<@G>rBRbFJ3LeJ`M3`AggvIE!YL(tk+df=6OY%hi_7Y<;Yge<Is|-LQOjnk~ujQ<Lw5X@shfoiH=K%geVW``0"
    b"EK)pmR>tq%i9gI@WI%1?7<=cFY1TX`o2~pqpePPqg;*Cf6ugRo;^a?>0Gr4k8oJWPu48>@sm4e11Gxy7&<=cFQt@?Eagq0bRI@uY"
    b"Y+Orx^O>rW>De@Kk)m8x!@03sU@0)yM(eC#FYELtvv4)Hni|0pPr0>H)UMCK)9ERpow-BRSb0JkKvL@?M_u+j4W&Z)-?P1crhvr&"
    b"tuo`05Tv0o;NpjK1N?Sg|5XJ4<9k2D`o~F+TEN1#J)7<WEHaDGm>o6%L9B?i@L~A_g|c?q@*ZbT;>hOD<%y?GGfS6+qA6^99^S3E"
    b"Qa8Lu;U3k-+LT;{c_Or2-p4?pM8l_NGSq3GS1|+va6%Ws53WHE9@gKZ7gM^(B77P-stR2up=%Ah;T;Y4AHq`I7M@sZx*5Q3&M`ie"
    b"+Ao0OG9b^sxt6OW=(kVcd11h-Cn%d%r@@HQEWzimH0GMZeAWIN?Py>iY24nQ{Hj#H*~7UuETb|8YzkyDIs&+#lmhVrhV59L*iRzp"
    b"^ek^-TvqQ|Aco+UP{UmPesfTbavd_zWwJ|Wo?mfuD`aQ^>bi7I%VVq_678BI^KFHlaArKLU7v3rT?3md4E<Ex)GR@390CGy1mu&;"
    b"EZjr@fKvY2LNh&u*yB0QtQh0w223Wn_$^M8o}fqthH=w<l5EY4SUwBx`nKPGDzLQrQShT)dkUVSrsewpZ&v9WOsB{!lVTd}zJ#bZ"
    b"Vu1&b`Ac#oWR(MMrlcJD8b=&hKEK*Al$8y=D)6cAw4}f($r*dsdG1x?%GTFx(mVR%gFcCeBe->TEU`K9773HfNe6Jy=zZUM)iKGH"
    b"hyd>mb=VRJYYj4PUTIo9vF-M$+Z_@jvmA9w_Pj5Y8Nd~4!Fm0}QAPL_QLp$HF95&7;ZDXZ#~a1iz{M68S6y3o*x#<j)#(UYb*93r"
    b"ZU?N@g7C>&L<&#UXzh_H3l-Q&Ep9a{84i><i|=bn5ERq53vkN2|HUg8S<TB!j>k4-rTlBOcAS~02-YEE^2}F}_ufPVvHe8zWXF0("
    b"?u<q0h;nF#*sTw164`&Rh+{@zp?VkwW&92dtnE=PVXM&P52#+-rs6WIiH4A8;4eb8uJ!;XQ|9bF<~kX{jrBU=VEx$SPK8NSX1O(>"
    b"9E$cBaUKROc&4aNqb!A_{}a})C1kCr(xoP%%9sIg1|(m8?T1?ZIu1b~CQr@s;vjO#^LkKjTgjI)MjiLF+8{nt#m4^4WC>bNPdTnM"
    b"nX?d2jQfs4^?;bBBq~FAGh;}YCslXLaP4+nuidO7ESs;a?|=O6085SHQfkt#n<z}HQTZ-X_<<_;dY%1~Kfk-jb1T5g0pyl?8zUg>"
    b"GI?o}s8hG+6hnM_N1Cv+5>C9>4Fq0oqctpR{KQP(y6a!$r=|C?XOLAp;xmm1P$K*ScU9v>1>r3CZ3mm+dq|jRgu$I`Kt1*b&%uqe"
    b")%RcD1e2$V6{KsPUOnf65rlx`8;kcyz=DL4X*<Hu1ks>4I=36^+Vs3@o;S#iho5h3PZ;VtxW>KBC;<i?y{7w_W>iPQvS7^F6i7=s"
    b"TzQy{vH3O2W)|j16RU{q1kzfeJNVPto0OX4T(+~BcjcO$JkrJ}rA_e7t$rwAZJ|aCA-Zv+ztdV?R6xz>{}7^tIgw=yAc;9eiz+!U"
    b"1q>rcf{W94-=Bj^3R119@ShtgOG30zwDR6;57%|ur^=?6yDN}O=`ybwv^@5mnEbr^z;!wKwoVYrLV!9IUTw-$$SRt!>9cUu`{#4$"
    b"y#5=SJ#b1lF<X@Ual}wc*n{B^Z_(RG8H_VkBrIFfw5ptT?}#rF-pWa!?f!5cd7WaP)}wgI9Z-C!9_Gx4U~B5boMmV0JLvbn-X-0p"
    b"NAm*9ek{q9q9ETsxlZchVbYrr=pcp|`+ZzOk>=(&lw_2Z7zIctUcubW_7no2BVu|`#+pQQW$|s{sFXjJ$tLq?E87j}R{n2)^4-3J"
    b"(OvDkGMx@PI(iBAUoaXF#{Ld8m{qwQY`CKd@F8mF(rDi@kUa-JJRpTX7`W?34$v2IsK&O{Fkr2eaR&t$zbkTdSQ<1DJOWL`*Ad67"
    b"#2Hei&KyZZ$?tc>DScc{cwNXu$ghMOj)!0%OgILoap56AhGCIg*p98M*|p-s(KSkPNvEP`M|d}6FMDl}k`KxO<C7T?W44n@x^Z}o"
    b"JA(>P*oW6dGR&u|4orREyViYvf2=EnOIpjHa#$-^281=jRU+E9?&ry4`}sg<CW2Vt{-MSeM3};79FIf6@;5}Rg0>jiK&aXIlhs>?"
    b"{W>gC315HvLipH56F<zqBc|;oT(6ULVoOR+>NL_E08TmZ9tc6;FR#LZ`+F96Bd)t}7<1nh{%0reG0UZM%!yXvB76B;DzIgg!|~d$"
    b"7;oG1=^$%{kJ&nUL=Q2CrHrS#@d;L=%zm;W8iK%<uvI*G3|k02TipI3#{^6ma2(~xm_g4Fcbb>w!b@0Dw#hMTFYnQPR=O_KBwFBn"
    b"<alSNSt=nuaEtj<Y9>x8j?zYXKAdbw-D|k}oo^bF#3y%%s}rO<@}4dtix2AF-j<y+gE#Ig65mFyX1Z*T$?Wz<HsAAwgj;&${jGtg"
    b"X$b{}2BR&C6ZAdC1Ncrs4TcM*S;+^KpZ3cTm{zoA6Zyy3KON!cE)|*%xU@d1^@KDKL24JEv^JbT_eTPyru0XqFG0r(J=BTjQ%d9Y"
    b">27nXAo4HK)Npo;(eqwOW}#1c-FDfi2IiY!YO4rF@15A%%&T=sX6ZOgjf&5&(mgKCQxi#$G~SsZhdDka6AKg-x4e%9sFbg%WztQa"
    b"3c*xn%OM8g-Y$w|gZBd!sWIoFv+Q95Z6d4H;hi0?Uk%5>x}D46MvhUM?Yv^Jn2N4eP4)iS*;7UX-DB?2q5#J;=rkQOoUL$1aJF=h"
    b"nkI)>%lV#RGf=mEaO9<>os)F*vrmTRoKaPBk{nyaxyA|KD3vr#6_737(M~5Z=RacH_1eY(1UIo8?-SJ~dcb6@mag4w8@6*>B|<^>"
    b"N>VF%aA&=<H=L}2vxS&@s(XA4^9&-_^7X0MkMdXOP}-#@+6P!O7qkKu=L()*&-#}8Yf}jCv3pqS_wjpF@CA_Q+x0s)GD7$^uIo*d"
    b"pq#0dvYv{iy=4OAIN_Mr6|qYF32eW_#YyL(XF<XZW63p#bJu=5f!@?Xx?T0^D{!D}b_p@h2;$^fl1uvaJ{UVMek1UGb!z2TSd?1t"
    b"$a@R5qM1%0=)F#j`t(6cHh#^Iz})V?1!a0$XzoP`sBuQu^rkj&R0IAc)k;3Exfihs$xTp0a@en2p$v-s$a>ubMfBu7M}$Z42VWT("
    b"Aea{S{dRWC94^_yD35a}J_q#eDAUeH_o$?zMV<EqXuRhnRFAR}{q=X+#kbw{mI$BK{!Pcg-ON8wC3+ODIP9%-&U=qzx|mmAGT%yk"
    b"1cV}syHkil_RKkowVTBJ+AIPJ%EK5uH!3ai2f}sV#_M;-``u8Vo05Wqo7jNiRO_ulTJsaoBsiIrC`|xi4dO3anSDym2r&J}&U~V+"
    b"`!zaKWC^#0Ki5SnNlb1KHBUS@+LB=QR#BJ1X5eQC&TX4iD+c%5r*6IaW@pHWh8}J5AB_^?z_H4)>Al$E&o9fSp6*jkgx#1igz(gV"
    b"vI)MY_m=i${>V@4+`cUFjb#2c#ptWqC!E=gXnt6e@Vyz=gGM5oGl#0>vJHqsFQcsg2)=I{FxQSXT+>=u>EJ)*s6l>F4Q{-LO)?a#"
    b";L^ltK|--m3gQFpftzgdbW|7P<ZTnm30HP6)vUTbH)U;+d7to-RxTunbXf)r{K(DaN@PAW5=MlcPIERBY*k*rg%MG?I$>0EAh{sk"
    b"OFe!zHrL`E?qdcax$m-QmVDF?;tA7r&zfGA*C7#53v3&u8ae<Ehyum_4PtR@?$qyyNSv5g>_ta_Cs{CXj#u_{xUdeY0}e#P@)%b+"
    b"(Oh~F-bYtPts(3RptaQzV1A>Y^hAW-<B}C!mhu-kZFwfa8^CF@&5%vVZ0gyzEp~I39_I#yc?gSmb*-jpqW;E(7CEtVCh~UgA$fOx"
    b"{ZSEqW?~*S4hNk(*?;9z40@aKGDUjgZuxh=0OP8J4ZWY|?)2O+WEv~JwRa2CXzr^)Ef@*;S<aPm#XX!y5UUmcaBz{(4BAmo4oZR2"
    b"!II9?B??1SRH*ars7ZW-v8&gU)X;n23kSMeH63@1TxlkU`SVIVH(01KWJ)B)P>5}6mAn%dIbL(2k)X&6ua2LUy;+n#tNa};LNi`z"
    b"n)y<`fS;0?r?wAB+1FJ%6K$W!Cw}7@1%GM^wh{xAenl>b*E&22#X^cqfhzto71p4?mm^x;!wJ)+Jo><AL}iUcteYEz4o^b_4-k$p"
    b"W|R?!PYrhPd0tp0i!P@~YO@%l;K_M@`2Xf7PS)9CD5;*jH?+hFPK{wqkb$PlXO!<#JP6d^s@~CiMp2G*8cR8;<NLg088<UTSWpTn"
    b"$e4yxS<6Tl(VKB7JUPSdfoH2!SqLTYe9e$8Ae#nLByeykYLmnr2HiU~d@7(Pkon&p)Lq{$T@$bt&AKoNW7JsVHamnC1j=vun6o8;"
    b"L>}xeg;Hm4Pzrk}_kaTNQj!)e_~>Ml$7t0o&ncRU8)ZvFc{Veu;`Fz4lY#XJ5$W*RP0+bS&QoU9@S&5XbBjAejP#_Hd<c7nIUWC?"
    b"$DJj#Bf%=1IoEI+!V;YlPj)*@A?OCS6O7}~K`TwpP^2)z-z9MO-MEQS0H;}m0h7G??V{lmU-z&P@yX;JhMYAE0dAV9xe~mmiKDw5"
    b")IX}t=4?ot`*6bsx*V@76mcOUuTEUM3$nk_>QxWdf2rHoo@}I-Neod#?N#akT=R3Hl%QgvFPR(NPgb7gAr*hZ3Gu(+MSw#iqqrq>"
    b"YQ!F$c68O<9}Jizy3&SNLM5rvkm0ASp6?OsT0kwz)A?A~8L?YHMzB#kxP__b9n)BVLa*n+If1|UbA#8}B%Ex76Q5!BvpRK2fJ$Z+"
    b"r&up^9~gbh7DvzB(E#nhPN%e28ShglQE>32IUqY^qW()qkQ};MB9=4bb7v>G*u>>kG*{ijd>8;yd}Qe+<`mdq$0gp;?)GC!lPDVu"
    b"Wv@>On{%tg5Q86}m3d~QL|2MEaahuL5}nd2NW&<8Y;o5p76*1jk@%xN;>z~uaNrc;!)*h{yuOL-oM7)38j2W^P)Dn~bSniqgd*3g"
    b"TK(SYEy`{RV`#RVkVl;D+<$ghp5Y2Rb$W%|!XM!hTT0Ok>!@K3n{3#te4ior3;)NS6N~Mudg#4BY<!#E<IHk@+gd(h?hDHfbR6b$"
    b"IAw;ixDLU<(Z|*=z<LN??;||?B(4fOUF01W?pjT$89z<$PL=P%L=tYDw-SgT1U*7vBM)e&onXoeY`gOK1miC-5LwD$O~V$okDK;+"
    b"H#TcGp+s)mHR0MMD$zN?L1`sg-8etrg)cL)xDp`7Dn8*CJ-jSVJQz)zoBNX`E;xYOw7*98(-VwLN$xWfBInJ@5{V7dx!5!PC^o^!"
    b"N%0xtdr_}8*T+ZQA^Qp#){n+F3H=UQSB&Drc<wS3TyFja6Wn8MVJ^#;Z-2<pt@SbavS=q?a>gg%aDm|C)eOR)NGgqh>8AG7yA0f$"
    b"y8O6gf6$TXz$kEOMT>{ltAE5ownky8d^u5TF?Se?ao`2g(qn0Z6#L`6-3)6+xbyuB3x$|5At`9wi>-J$()c!NoX5t=86Rs@pMOB|"
    b"zdFg_u``O%Mvv$Bf|YRd(uN^$-fS;Kt~bhbQMjJ4W+XBNvsc8K@-(V#nHNnjB#LnqTSC)YW?~i>n!1NDaSojOo$wD&2$Ne$81kG6"
    b"ws6zd2>1H6iS||U4Vwk%$(fN%_Y$pqm1CPEs2f*WT#gY2j~1^*8zS4RV(DwFJGm6i%TU+<ckB|wR?UnGMSNJ`O6$xJ1q}Jo-NJvM"
    b"Rw5~yS7r4Z6B(LTu~|&3w>T$6b5+ynA?Uaf#qg+NzYzd!ESW+E^suDO0;>5A0R^(253$NM_=>8V(jEuO$!KSffIpPDyYxL)yg)t}"
    b"s+i4u)cD*$vDF(6-D!^a`bUAQ0jF1$tcaWiw??LPNq9Mcl_++VVaaJ+<_dDpT^h&rEB+R%(L&}#nz|1p<EiRDuU$w)d<OT@co5ct"
    b"%@^ev1OW(Y>vN<r>rsMkFow~H%S~1)wChCQw}kySe>(88L<UFcv=e*a3gpxeNTB#uW0*oX(+P5m)26TgN5g9zI*tifp#8rJStq`}"
    b"{Bn!2wwFR*aO?a#UpVRbB5=IiCOH?~E^jsc?MsSRiwi*3Hqb$~bp)vtW7rcDdTjzvfciUbJ(+0+FWux9(24Z+c`611)x<s?_3-c="
    b"3Ke?!kD`n@*?Se0kaVy-i^L?Z7rPiJ?Yj%*jME0K&Ie_<Z718u`$lC8hbvHH2hkS}D~y4#EL?sJ>fSBs?%FxFjD*w_;mDZsBy0+R"
    b"g9=QR>?m!09A`1_w7(Vas#V5AsuKOV!fk}r)=3{9M{t9D&6{%-EnlB)gf88O{$#QLZduiEp*sY9p!-TGU2QS)rOLmJt6g>K#H>^="
    b">3UTX&|qA?@H@9R+!f+PnD5t{waP&!CpWnK`8jGE&%CnA(aLeUYBPcZ3Oo%kkMllIw0C$D5<QHF-r~Qsm2c~qF|sTeqp-b?`qG*B"
    b"q!IiX4Uud03(Pn(T9*C{R|3PqaFy!F84++6^W@+MC7ErBq!8gFRuaY|1vnfLJ!Ab~v$_8txiO8R0X4g?Ezh4uM98Z1Q~r%y8=Ex>"
    b"xiI490?E!Xt{`9I$b3!LcxWI&D}e*m48(+26%WkS>Ni<zaVuT(c~|RJgiI;q-2db2rWn6{1qwwAFFOz^g`bXm@)n8Rb!<~tRb}>2"
    b"mrrY*Wt?)9&a1k&aB;C2mFW_vP$((KPF>~%d2dooYFCFOga#w1MlLIk*Qw^$@gz-h%INAMW6Nh!xRu4}j5F+y!Id`PLzms&EXH^@"
    b"@^lU07;q!q%+b8A3xeB~ZQ!!^*!jUdk88yg9w~IhZcL6pqUbuk5ji~UN~=LCdF$YPRX64uEx$_Vc7qqZJGi`f*+nCL;cg)^p*;LE"
    b"DKZ|jo_t<_jf&2v>q_iHo0c%~dQ-NsQx^L=!;$fzoY3M*%D)=*OLDPnh4s3}JsoFDfiMn1Tp;&Z^Dj@KnHGaWB2V_6C_4DcmB05$"
    b"b;uQ)aUnDKcK9?jEMo2@kGpBQ>x|TT@s?tT3#_!(4)jvVZ^@2o$BNSNxZ3O#6f~YE^5k#=Ym|ORJ^tUQ!47B6L=d~x(8`r&mAthC"
    b"&P6!N`_RY)R&`G-r6a_PZy{O`UwoE{`uK-sR}oj-%SYeZ_JkzupR``O?m&`F(u@~An!h~z?$ni8EfbF2$I2si^jo*Spq3-rb^}D>"
    b"D|1ehDYkaPlRUY%)G@HGBq`r(`1kNKw2U?(af)hTQ}vcXDHCMUG%Wx@)0(UXVb!jag|Ix_K_U5uGew+0fuqlKmqPo5XX4Rj-xm`X"
    b"q()z@-6d{nyjg@W6huZC2Z9b*Y?1sefO(9?R|%pkw!R78jw2`VMUJc|T@BgBPDGQ58do$1Bp8FrtPN(xK;63JH%6Fm-o!?-d-GUd"
    b"zH!K0|0rH@zncI2n7F6~vqef+uUE;abT$RkQQP4{O+Xnl=9^0Au8s>O7r7R2k+r<=H1@F?%?ozssDxB=H{gMP=SDjT!O|H*W)hbs"
    b"!=!ejp2CnP@OgB*xXLg=0JY^unl%kXdO9+xvpp4CIpBCHsI<9WH?VVS-nXGD&Pg?9XX%a4A-cvwrWDW<0>DF^2JbaKl-ZWu)s%{k"
    b"A3rr$h1%#AwU~}WHlpw}DEf(K>+87n5ZP=*+H;>(z>@}>A7VX)l0nPe0I&5A<!}8ABIdq$r#vk7_Iod%8d%GpVQdR(&c|`a!!_as"
    b"9AB$Mj>%J?**3to>(oU0-H^25=;WL!d3ao#10dWzo@wU~MwoSifu7otZ8tVK46V|XoEV|!0P%p#SI<&eP52bD@_{4pz$1S<H&C=W"
    b"DjtP=Ix3JMcrx)JqZcy&XC{1L;J2~)2Zp^DT!KSsyA}hTkC@~6E)N0-n%ry7b#i*B)#A1&f7!V#=6nje1tN)B%gNOavX+X%ldfD4"
    b"2G7QRdfh&P|C0NmLG(|;)IO%@j=qOXy7*%j1blP4?lfbtwG0e)0Gk8CS6*7nd(0#kXhc+xlVgT3Y^4y^Ohhz3nRN0E{(~hW5Z-$%"
    b"Z7zg%jPwGevQ~Cb2KfP&IynGqonzPmQt{dl>pw=IgM8`n`+e^V_A28trP@~y-Xhn>wfr_$K>&G<LNhBCiWs)SFdf6oeq|<|iE|)%"
    b"4W%`4*<HOn`B&ODT}cl>YwX>~p@ixvYw;hbatbZ}YK@q^q|{di<8)s)pH}9*(CvO#oTdrtV(DnGAq?FPCJk-y?Wtz~5$usq03s7{"
    b"U#zQO@mG?o=Z4t)%sDwrNQV&^lqY?bp%>jHRMjy}ig|N{pSA#x(ktj~fe*CGVF6}YB_Jl@q2xUO8Q~Zb317{w>E@b|+59vuw^?vU"
    b"#!n<x-UQGm9%t^+K%TXo397h6zvy}gm_$Nm?|Er>lOPqEFKIpS>r95HQ+#a5bcs6rizl91;;m6K-ZcUPg-knm4gNShTW8S-(pNT_"
    b"MfY3hkXAyCj>M4sI#4zZ9>ii0fZwyOijqq&cSAA!yZFLBSO;E0_djV7JSH%VR}t1#5S1D5ub@5bUJP!N<k2N`Qw?;(|H!ExF}|vC"
    b"iD|#3GrSYGh6%3Nk@-}Z#`$AE6+2viBlG&iO8D?VRpr5R6rjkDJzTSf4lz?8ZIne)Tt%tdi10Fa-WRsxwFdLA$B&ls!SMU{OYvBT"
    b"rzd+?P-NzArVUuzy_LB^_fzCASX8U}8v=$^ASQiq)^p8UOT};aYIZ)`u|e+%vN-;-auen9;sN_Ez$jK=5WtR85D9VhY8Zr94iHBY"
    b"gcVRvX)M*{d(2G7UzorESUzt>2*i;LI}12Ev2S&Si3t4sL86$5CtpVq305;i76?Nrq@{~LNeIK`?MGWg^dBdJ4hH~irypdupr(fd"
    b"o7a<Gcw?djVM1OVW94r>Qcc0u?+iXXD#Ei#zc#wOy*(^*&slAccEgR6`C}yl?>wf|fVW;(5qsfkjGIa-E>-;0QLc<@+l%|nopk7&"
    b"p$Z10HG=Wx^!)uK45E#0^sAIMl{*6@KW<m^0=M?o3&C@d`%B){c<Xlnp;OTAT)7A5l@wGx@Wrz-L``WrqZYV#zATWhl+a<}E53H_"
    b"9--4B`!t1NrYn0ay_b4H-M*raz<mGmIi2AWz_{w>*jX~-{e!|xUU2k2&PcF@^;+q4J`@l!IYO4B`~JeM2CeWR*0)Dgl$p{^+ORqB"
    b"L6W%&LTe)Hgt08{S{%9lf}BBj+N7P#A|l_K#2rtI84GgOkuh;$*&Wmv?L&|@1VdL3w9~1;uvl>Py0Fug2^uUBcH<s_C(+7?)vw*J"
    b"jl08AkQes%K-^9kovr*RaCnLrVD9z?8Bp>Px#Rc%6)8<HBnD^TJ-JyRPhnf&Xbuz)qWW^m(rt+(g3Eos46vU#L|u0_pd~mVwVdM)"
    b"lRw7e0Cuu;Vvun8E2GmrQ$z4yjdi*<WDmX_L=n4+u!_8SE0+L;3Ncr?f;wzrsV$GG8Ug-_Z-xw^S)!5~%Wd#3xwJ1a01@#(@i$Pe"
    b"ykMtLuxG{ylcYm8mW!pB?Mfv~FvdWA+=F-j3uW?x13fHY=Hi!C1_eN`qdSFek~J~;Z+b^)iGoZ``z%Uh%*zvaDr=x7OEFybk7qf^"
    b"DP)Z4x32wl{JT3U!h57RMZtk0{VS1JR%SUyGI=3PWKnzIARU$B8U<PkoXQ$^Q#B~S*&ge<s#AQOA4)AD4p?^3Zv9hMdNd%wBss5B"
    b"!8kJUsJ`vPc(Y)z1Fvcd{zzyTUNwb2qlyOc6V7nxsoeRZy3=KRLJdEeF(C@|4evWf*fv@TCFz*_y?~MFnTuP#ht~|Y*KdSoIa!S<"
    b"YKO04)pp!`qa5Qb4Xj9`D$H@FK;(2Q*oYqCE!_usC7lT7e2Br3AbG49V@f90ZdSecF31=rPDkqD!De<5^@XLUgsF*&FyXD7cLzRn"
    b"hfpDj6B3S&zf=+_;S{<`#}Wl$q*SCvoS^d=Yhh{A6f%+H#OFswTk$<n$N>%YPookU9ccrZxb1(&f{{?wtOrbeqSvH_ULe|bCx0bx"
    b"bFrE3M_il3NQrb4i?nl%6B7=`75#f;wGA+rzTQW-g`b37`&RN+9Ign9OlLb$&OcN#UyyXP1=;Ni@Id_MFaZke+FE#RiI0O<>QB&-"
    b"B*7-a#7|^6&QZiB^Q&25#elH4MY|Ky8NymBV7Me^d<RFkmQ>_n8Mc{u*FE@voD^h<bUqx>CB<Zgk_-~YolYm`HHXICAAyN;TAeQY"
    b"JT<c$r_MZYttYLx$zK!mtt-NqXNmxJdo{ii01w*-9^;0*G74eB(7sW-r&C9YlwNwl$C)Fe-n?c7k42U3HwkFK$4rWzWa2#$Ti~&f"
    b"c=A0xb6+%Lx&eyW??<z5at5vOkq%6Okvg|76-+R!@@2xtQ~kD@_$CYzJ%<g=YDBrH1qFhZwq=$y3Svq&iD=)F*+(>-NHv0|&R39F"
    b"OrQkiB@(E|2wPOY*-sM<NPNV?s&S_x#sPETK4DKXf*peLF7o*tDK2j7ndv;jl`*5wOR`#oL`~ZK?xhm_<IeOWaLqy|8dsZ-<t6j6"
    b"Q{{i^LQXg8DDOBjR|!t|m_eXZtg3o2JB)z4Kcp3@edbDYiRd+Mf3BOL_>B9m8KZxX1Z{-#D0UrgKXTnTx7?{34?1FdIiDXdC=^mz"
    b";5J!(o6028Ov48i(h#_^e72ylLa)6`*4%NJZ=(pl_r==<-cfgnc<lFb;_CWzE3S9LVwzjnd}pjd9{WUx#6L3Uq*~942<?y>ue4y>"
    b"L+i+$F?NV9uEEv4v{XIebIVYTew3dMuZLhSmgB0uh}&6cA~e0<$3A8$@1rKs??kqq6V4r_FV|5VqlyP|sY<EbK3-q?6Tn9xoz!R#"
    b"#NG0-u&?Q}_t+0Y=VAOEtGdveEfWD~wMY%)=j`^~`s;EYb;Q?WwlC@E0~*D5mi7Mt0D7}xjBlWe$YIi^FKlmRG+JUi=AL%HveOiO"
    b"t&0rVIFR@yznEhMg}e%oJT#kWdIxbDtX~Y##!0wx1hRX2jpJY{p@#@<l+at1zTP)m6R}f$fAKuvhVt9Dtcp(=W77?WaWlv#->H$X"
    b">V+|Z5wD`ygU8J;Unst(eLINj)DA~g;JatiSFPP3p3}k&DOlf);8H&80K3LTb&vP4SG^-%TykC?=nD61#H2aQFgwf3NG5fRfo9Tg"
    b"-OdQSYjEKHICc$8ZOpDx!f!|IL9|JK2Pcp#bA^89fyhAuGlkDpbwg|F&M!(RXV5>$KW}7(qeP$9a@9Yf6C7FWWLg)OQ!G|(zWyT+"
    b"Xhf>f6K~d}IO^KH1w3N=@<1e)e?$*X?QDVYVhQnF=(fOeVe5(tM$jx=uSpGXlpIvDTGKjiNE6{5q$PjH;uQJUgb|tu02vNsO33R6"
    b"PO`C$Af@cFK*-3AH&^j&DwfZD`;&TB+AAf3Kd3hap6eP9xlmj)pqGlgcyb|8oT1!I)odnx$y6mV+<NPreeVkc0{Kg^x(2WQwsy7o"
    b"@QU@M`tqwvvOe_2&&W-G%3~=~AEdclTAHOZhV}iEZEH!J#VR^;@EIcP_B)mjj)aXhX0Voe9R(-1i753ac|ILOan$Vb>UM_KLlFcc"
    b";H<Nz*?^mP4LpLs?R+3pcP_Vu<28i;4338bE#o(K7&e;C%bgfOz?}o@YV=kh)W3egWvp-*j2COdULYE7x`3J#0-u%8gqJNzmDTGm"
    b"dcYx`X8SkgC^^>2-bBxn4))6Wv_EyLChef0GXqsF!(@|(%V)o|o+bH{r43#@p+h%OVYl%q6spF;u5Ee8O|+pEzr(tcRiI5Dlt{NA"
    b")yt4cwxb)ulzhQy8R|Z$54v_emO-aP9Drz@i9#*?cFCzrCrF8BMa{KDMX4SX9^w5M(!v3p4yzDX-V~aTJzw`upz^TxAzrdxYHj&+"
    b"mMnXhou#E>1+hK%6%WN=DAlsgPcol|k&{mHIUCaS?eOd<8HAl?M}W0=(YZE#jiF@Z^b3W?mAM_GHpE#wMe!8d?ZgmvcO+m=TiAan"
    b"AOXM4KgyI&<Rf!`BFg-?2x!_SinjgOF3P;~g!+>gjZmc*)Lm1o@#Z}C&-3zEdnxdX%mtmQrO=uHmi?EJ9idv^tOjW+w5cmXF2lK5"
    b"2K-jNaxI!A=hk?mq%yQpk}1a@7j9v?<~H+*b*LKDHM#9jUSO|UL@+uMI)U6&j#lE_WQl6zs1~QPX0a6Lyhd4vv){GWIv$<@(|b#_"
    b"%33&Zy~WYTv29IxK95jbx<mn^+>e#;)2xG5o8J6X%6mBm@q2g$SkmqxNhc@gU@M{LWu#GrfNW?$;fcdCr`YDbex43#zfznjkA^5{"
    b"rELKb5NwWwI>-bt(8x<oS-~&c{RQv9Cc&O(Y=&Mox@9V!$T=<JfpJ;EwisjN3tFd$K^CdYE(5BDrG~5o88>cTy=lkfeTb${T2yF7"
    b"TRd>)*;26;C=Q~kAu=U=W<KFoAf|QUflc!e&_=$FpsCH0NDvPzocehG5JW2g;RJih-|{$nMtrd|*@@D&)@D?+u8rPMS=P?as;Uvr"
    b"aE63$P#EK(3YJ*OY^vh%3oBdaDzE-Z3pzlCwrW!~+1T8Y$7?k>8pC>;(XUSGe?+PC3m>V%-THo?$Rvb{<y~fuX8^9NlWlK+LzdCb"
    b"fUQX#DBIFl5zQK9kVk8$_SP3pK6X*vH}o4HbrO#f*%AfoF}~ZCecL}A9Ju)5>0VH%{^jmMtO25Fp0uk>hi>omgm0U-Mbj789kjDf"
    b"Rj^SE$#{Gy&Ekq47#@ZyVur?CF^tx-W@&wa`kgWG-P(dP^0na4aJ=M-*LslN&XeD57w(IOl54_4TPIFuyMNbp;3ghKYSmQla#a-p"
    b"PF*n-+~GI%-9IAzdS8g5Y3~Nd{~sUDl#B|K;tIT5KR&_nX?)sH6L(kXq$XrLtg+Y3bk0KjmTovKZ(nvPNmaGR2JYVkME-=ef0>bC"
    b"?jyXS9lH8~S4RyF&7TdCU?f0@|5lP0XCOX^%TPxkvHBT|H6hITtq=S;B#KAka2h<BTM!KlHDA7YQP-UfpeeS~6Fo{mPXMZ>H)q7H"
    b"EgWwq8$FGJPMWi<)d25pmuZ<PWsXV4#Y5L*FJpt}t(psCtK~sif44l>(;TLp&g9ReTS&dLH=|YsBh~pgXC%2qJB)X}-nqtQjR}e}"
    b";bJNKx7X=B>9^4bKD&U_aVTg_J#3KWMBvH>XxHUhBoI-ss^8WQj7^8U#vwJpx4#8H?0AEin;^B*7ty3MMcp6$hb3~?8g6c<wc074"
    b"7KbY}85(NwrsVIEz0Q-6xO}&Dp%x!NF2#lo{FnPHqGFkG#h{z2hGuBK5nWE%QG=dUS<h}cRx>M?DYLD{do6*CCRj4habt&Owrlq!"
    b"3hT+7qJT_%xc1_A`+4nmhpBRlB`EV=Q`hm@k6G{Dw~orKLKzExz>Ml`hpXN-p4N+fX~Tb#-MYOqpVk?un5F>yDeJh+n4lTmo#(+W"
    b"EqGq72K{UaAM1Kf3R`CztZO~7n@^^#X=rN3-_#ilrQcY04woMenJnMyBTp9|l>VaZ+Ma<k%x;>0HK|;S_3lVH%q3@eI>9i><w}fX"
    b"f?Kl|JX9)ecBzJJX8I@*5AM=M)xs@|3p|;_*ug}GnIzH`Jc8V)&6ND1N8CXXz_69ibCK}_y1M$xY#OtWUFW9LDW4-OvB9rQ@qVex"
    b"vPaO6-teO7QsmZ-P}WWa?PkIgrl14o*M3JUKBgkqTYTooF;qinY6$0DKdO$yN@KE~3h9b<)(k}7qDpor11!AY4Pu%oAcK!u*Cr2|"
    b"2RBlOMi~r4PNLY6tA<FRTUW;Od70>=*KT!h9v)^G0J5duK@G&ij8lj5LUTl6cP&``J&O<hT7i9D-+Rb$YhC$MCeB^yCRP4Z3MjWQ"
    b"?9sd3m08ejv+Y<?C0EH86!PAgsTPxTfulfN%i7mG^p0fz;UWi4falqsIm=_0WaH)R<NTU<6${<&*KCrazPrh!)62eBp7b(|W}||H"
    b"r_1GJcq)8{0>(U2h6E)FCmX0As!0D1DQ$9KszT_PDRSlHb>>b{vA98JK4{x4%^WAkHs-Fh?i@ar5%vT8Z|+7t)4()Flau$O_4VXr"
    b"K%>Q>zyd3j#UQ7O6sQtL*g;MXDhVet(g}edtjXpu-Qkld@^(f%A{Z_I0?d03!IYRHh=;iGbvdH-p@iN-{;{o=L{wNxN46E*-5c`L"
    b"NcM|Z3=VOMXrf>c%BtOOdcZU;<yVIg4J#HTn2=o%>M+o!tNXJ`fyMBbG%p@2Q*oNqThZF?FVXv#vg`TFcn=MT@k$lYCyTSkYJ_>x"
    b"gmc9EaZRF-rqG?w9)VF#YN?w*RAN872x9wuLc%*zVFXe*s!P~ctse|UKLCAIZ#>drj5#JgZKb)oEA<$}OsRTfI$`10IBvJ=D$8Ex"
    b"nJRImY8HHGn!WHuf<s+d%!RwFWaUP#ya$~)82EDOwEt+)&(poqK^S^OV=vcd=zcWzbGZ4rS=juanx$?cU-#mzoa2_15AI3sr#V`~"
    b"eZ8owQ$%lW8!DD8sa$T$+0fKN{U3!}^a^G7?wF!7M(896kLtz;nmZaLX#rW=u8YWbo`ui55XGa%$f2X|Z#$f7^}iv-R8LN#jJve4"
    b"<gar%zB7oIXTjtEt%xjx-X2iZrpPILpuWzN9k6)%|BR(l*bewzxBb{8-0^R+covf}G3ktY;V{4yNh3^c`;>^%lpuLf`<+5xL>TzY"
    b"ScyKGyYr=a^M`vUV%F!dHFT+In#i>x=86?yTwq&fED^|60Y1m17GWOWA0M^KvO;Uh<X-f2bqMHt$FMJ!xOQNrbOV7pr;<_O{UTv;"
    b"%sPFkV3+ppg91&+o8npVEb+sD{sdBB80h!LMpNGe!U_@0fsGEonshN9bAw(7)5@P1+59abPe4mrHCrH9J3DE~u%-yv-|%O837NZg"
    b"E4(t*0F)i_@K|lftt?1(;;*$E;h|T61PyZu8g4e1$f-alZ((i1G7az`K<d&(hCpnP?0oKoui;pksB3c|)G7|$SKqLbEI<m44knMc"
    b"ijaJoV9vc}VgtVl#2L~VJ)``@#M?ffD$g1IWsM335)T_@3BhjXN4<iX&QP?p;;_A<GRSW<TvXH(PHnEAjeEDFXxwB5%qIg96<|+>"
    b"UtT)SD^U=WzU3x57;Z?}OW(E&>33yw#`k9luqMz}fRh-e%%}S?^L}KU4Z^E0`)AY06erJ(1R%b?;Cqz{|BuKolqHx7UmV)Gn8IX>"
    b"k-=4R$sLso2r3nq#q{jsy|%--Qd={#V}`%8wh6l+^e0_KLD>S;TO<hctP$ZK413vl&k^Gk9>&fW#GH4jq}Oa5r0I?9z%o_1`$O2&"
    b"lC3j~VddC3#{CUFz$}PE%8n3asksRsD%aUj@fL79TJ}W2*LJ}(nC=U{8$Fr7F*36?n$Z<Y3Bcp-@3th7M28vHJ6S2anKFzkcB*xW"
    b"f?vmYvwjGKKibpA@iutB=F6Y%krhp90C#<|Oo194Bq@1?%I;|Up6jQ%X6p^%VziFOLcrakSq(>u{b~P}CwE0mO;7_naS1e@y;14V"
    b"(uY0%?!?(j<!@hNrGX}sz7}+c(!l4ml~BQX+|f~8vt1KZp%2=m_;p32UH*Znxc$dmJTyN{!mmCE$WcYzXs^4Pr9=R#WT~~qv0#ML"
    b"{*Egqa*3$C1`-M$w3)4DJRXn`o^}4jrO>hTKSgtmh$SEG{|iYe?f(IqrN^U?8;|-a`f}ty@sv3xG6lD1oHvA8c})?gRA&z86#GM("
    b"23?+J0ztc%kqz1_o=WJ{nrxUJ)6PwJi*PP$L{|I21lIaC?CW9yz>7RbCDh0xA@!TYs|T9}C<PpNXk52-=^2de@B0ObXirBVX2Gc4"
    b";B~uT55)+AAYYm~!Qrpg4zC3`PG*3BVDKfDYCzhehFBXq<SM4mvyR3JQ;^820p`AA+c{e7iS(6_4CBuYH8p28yDQIntpYmk%LT%G"
    b"40tZT+^8{gYp&o@N9QQIzaX$4&=V&xFEhD)ut^LmK@I00L)WRHeC`1agQWXo2gu&&@sX{=w!<gzIV20gy~e4l=8na545T-nKJs)<"
    b"&9s_ci-Pfa5vsS)@Ex)(QqIN}?*hLd-I_+k-k!1DUY;2`KV`OjwP!d7cDYy9>%AvvSf6L{gr4M`9)UHxJP(sVme8zeEruC0Bs0T4"
    b"6O3*yP&dDtMx%rhukc2rK-u(^p>iCBE(qFh=EiGzuDz{1W$&L{!Qh{UN6{46$L1y{n3ShsXkv3wd$Lptd;5vB<KoDV!XR(;t3{y9"
    b">p=)DVxlKh%)<7)>0TI4qG4dWS(j>1BqE#;(M_*0B@xMWX~`~#&!~3@Qd!C>)2Jn8=ZZX6iK1vz@nK}@Y>oj(JRe)Y;b9$h@Rh~="
    b"k0B)*oQXQWvbEyuap6Q4##K!P{3dq?cVdc>4V|PQ3n94O$z}{PF!sW-N230a|4>jV$Tz}mB{zNyJao8pU2u^Z*Ga1KU%!ZYNpOb1"
    b"W|msp-rPGrOw#Gy_*SopSfJAO5z2fw=YKkYs-!)ijXEjF1!e;1f}+e2{P4{zFLxR8$=)>;Feb09)56At2q6rPam-4#nWiLu8Bexh"
    b"tO-#pR!KZWI7-f7)AieMu9XU9{4R-Aiurz?e#P7&2k};UH2m8dydSq{Ii<w{m!a4$AQW%9P&}^<nPFw{+OzNlGy(XsazH9rNmU(r"
    b"IlB(I%g>YJP&cz_P@Z_>FXwKpJf)oYX|8~!L{)|0T5!!T;gOarS5JzxhD(v#dQlj>>5XX3ohtIx;S}<Sf^)(k<VfHD)8f0bq?2iL"
    b"0+Dbuu%!qIAmHjGkDf~$R9*#eDcQyf1%NHY+1xzj7{NN&2hK=vz@X2FV6ttKS@S_r6jeTfq6Kk+P2XuqKgL<6imX<Ez2mo297sfm"
    b"fnM9MLJNvP<-SFV*K>Do@sp+aBwPO2LZSSM#DC{b2{OJO{j`M0<RRgx-(I*z8&O`L;xf_>@n!}C5`Tr92vZ;H1a*j!#ahh$;NpWY"
    b";V+qTg6Nf2klUjpb|w%izfH;Zw|$<k6pYX(S(7+ps<ba_ByqP$+>QuMmv}+$Y)6dp*H%Jjt~#~FZg_{hk&OMGRmWgC6?w8tg@GJ1"
    b"FkzM!9C<xB!d;5x$Kh+qW4dmA_rr;3nds({BaMzoAp}fEHJ`DmnwBN<;%=+7#G9A0sx0Y5!!uwn59fR9&YYp;DJfjW&(+R8o|5h("
    b"gT%QT6~Z*T;58S2v`_*x{CBEC^<i>-IpI72Mj_DW2=7sYfQ!&_q2n$ovFMVZfB}bhLx8O?!40$b%8D=HIS>wpn_%`ZIx=qPShuQ6"
    b"F^)0nLlO`sH>ei%y|wxlS?!Hyy1rW{o$+W@zkvQf1tPhrYCTe6u#b>7q&)z~ni=YMmoegDU!YwG9)C^t$8LM>Uqeo@QO-L2um)`E"
    b"GUWZTPHaSWZ&s!}N%XOC*mWQ6aEXZRVT}SOxa-8zcWNMQ*Jd?Qkd<5XNuR)2=*sYzcQ3O;SZ>~w#bv`uoaJKvUR%uc8p|)gIvjK6"
    b"(yLciw=;*hRm!#3I#DyHkxI274*2LOwGOq6Hj8>pQ9FYS*e^&~IUv7>DYO@I2Ybab#G@o1-9FDzz)BX&YQxG(=F2g!LJ@R)No=6s"
    b"JnOC`Rh%Fpx*z8(>jL=Pt&YyfRD(;kKnE{CV(rPxlUsoksn=nt4$Hb|ztfXH!RrCB8VVif`&y!q+K&s7h0+JkT^@maXkr#>8w9!d"
    b"N5E<n12fC9Tq?JjleEZ<#19!f-?XL9sDlyf{5qAsm%fFduJj8_C~y!lG(zTP3+}Y=m7)(VMmC-sZT_^IIPy}*s9BAc3no{Yl)Sb%"
    b"yTqK6FfP=`NwHr5sPW-^u@q77%O<K3Q$$#{!U5)5Je)4d<EJ;QMj9L2)}A;Qe_D$-#$OQ6d7|6oyIzIFUc4I5=xv(CIzzC}mKQ8O"
    b"$c&rgCZs%5=f}a6+K0w6d-6F2Ca<9RNy0xOgXXv8VObdGxhnW<406(h6oitMy%FQWOI_zrF8_OH-B$qZNOu#NNLBhla}K>hkt{?X"
    b"(O#&$>+qeKrev~!#l+=)8AEV?HL+j4vPW8|CmVb<CQKrCxf#irtDDs`50zd;q|%r>scj0L^0=KIyt{ltE%yAa0zUA6Jr<rA^Q7;b"
    b"HzPbN>H$I=f+(l<UTP@hltA6T^vhyG$BgQ)OKFD{!|8q`dZ}6Vs8>X>?>xdZS*$M>4L1~<{B?)!y05OX6NZ#J$FQ1*E=UT-!LbUt"
    b"!N5VT^@jWE=-Ke2DY9V0BGj<pCn}xs;2oq!Y=UkkHN%?6!)Zchm*H{dzxtnU+I$}(SERgs?7wzbY-hB&A~qE8f1S<Kn7@oxPY)1Y"
    b"<ozaAER?H~?m-p{Qs^_uwG+cSID8h+<T}=DLbP8qbL+kcrNb{NeCHeRgKqd*`>4K#n^oT`x>ON6yu`^m!GA1!`9Gm#h;Hy@D>j<c"
    b"DTO#a*$w0zAk{e&wBpySwDqV|YOO_1IqR9Rjpe~hln0TzaA#boRXH*3NN{>J4vv_wp^%Va-YM~M>L6;slW;hXy2?-kWYzB^LAy5A"
    b"wqfNjDZ(wfI4L~(>i({J<Vc8C+iAlc?eU)U#}@nteVN1Vht*?N32%aBb=w@MZoPD5B1J%P37AHMyC!QL>8Qj3>$z8+3cnVM?^3o8"
    b"@`>o$zKzd8&$7UZ8F*>O;bH!RB<RL=lR0zA%Du%4K4X_<fB`jL>}0l5E!mfdbPXv_uM}TE(DP5sgkI$~>|ZW!`<xX-CQs-rvs(q5"
    b"OwrtAjcdMzM<+AQ0x5ee4g4HeepMB!Cv%To+%eSmm0$CZ<OZoFWt`kuEK#$Sg2XoYr82rkuhF6~r-3<x&tWnAp-Dd2rl%iZe%`t;"
    b"VA{GY2$8?(Gn**BN09ZWG+YX}0A0Gv)##jXIxQ+wX0LZw9VE2N=7G-U;qXUfzZ36csBpwYz3igemz*LVGS2i|{q7oLc*LUmZK(Bu"
    b"S&e1ytcDkoY~Kha^(`<y;*q?Y3kCT}0&>CcQ@~VUmt5Dxs+4=Y*apQ~eM$kO1*PjIPBjnDyfql8fscU{)Ag*A@CfQvOSIz(x*!Un"
    b"Y-lZz1NFQ@1uV(+4|UdNjQeov%`v(*{N$}>*F~bj%sgVW#O3I3?>Oih0alXHU!o9R%=2%!9ryO1NN2>Gsc?htzcuv4&_8ftlHeS-"
    b"91}sL)4V-<fbz8rsq?(NFZ-tWo#JDnmLO>92DT0dwoeW*ZCA+Q_1+v6Y$G<OW!N!U?+8S^AGI6njZDbM0J&2Ra_nAt^w>_{%lrEd"
    b"*im`Z_xQnX5s_U<P0we;jlfD7u`w!?{E@hpTyMz6GB9shr3@+^YSyY<VdU4`5`&ogQ`mLV@L)pciO^!@K{m1Me*HyhUAH8uGogDK"
    b"t<S+Ap8=<HjEPdsR8(fWz=(~C=Q?>wO*ez?svT5aAt{J$;Opk5r=qTex6{zOLwUHZ>&XG@as5q`qS+k$wi+E3Y%UGMYGArH+gEWw"
    b"5Nc@W6MBI8HXQMT3|PqJ+fX7@O>aKX%HvcqrySbqEWex^yJYBb^HYd`#R5`tOGUf`R90lt-+0b6nhl$i-U#>_Y96~9mzC<)pNnvJ"
    b"A&E_~p#4~xW~1o_;vU?Uk(aWI?RzrjaW+x0SAzgH$tU>-^4s3lpoYi<tcqeUcCscF6&(RISWgV}b9`8_vpbwaQvZ7!7z$CyHerjS"
    b"pk{$}ABb$>Guqm3)2-I?ocQpup<hu8`L3&X+G8A^N-sOcxSan~22(eDwcHeP#<yv;3nJkH4h&JUT1`RR8D~hu2b_9<hQu)k$pv?%"
    b"64)TjM}T85jp^6w{AZ=7cQCmCioXVu*4ugt<%(viLZG5`72gu!*m(7moE{dn`3wADeKg}+nU4P!8s?GDQe6pYjx?@Of<vaF8j!;I"
    b"b4tD=;}Et!#5E+qDd@lPDRoB@?+I&LMvOhHO1{Dx4a#FzDYT!)QUZmT!p!YmxaLSsAPl52lZIf<To<y&6wLtM?-DQU^oUU87H^(D"
    b"moVg&o9oig06w~aJ8b>@x}CMjy7NGVVvf8Z;+Zg1X>3Ho+0c;)bRTW23@Qt#XGs>kQX`a*=8*d55NKFHHY>{&timfn2=BCoTY?tv"
    b"8|@$@!1Jrkx0NiWj@wiQp9Ga+Ac>aE+|Du4m1tq7F=1G1x9zE$@yGrzdz`ay-Lga5ZdH?yljefNTi&2yY?N}Q9IN8|0x<vr{3gRw"
    b"Ysu26<(2|p;J^T|PM<twb(mCB&O-c+FYNouO9>!BIaZLGYYQ-8p=d%}SC*%40-8!4y~O4-T``;R%Q9{UWnyU`K^+!nu(FSe>6Ypt"
    b"K~l7`_T_JTbsjb8sk0%EnJ-|8t9zVcJ2&<#e#g3}mqoz0>AwUv@*Q7A=p6^4A&=RKpHi^TQ7!Rwp8ARwI+Bz~3H66u_6%701yfPA"
    b"LI)#1V#IGf@8FHQ`Pg(Ne7I6Pl_(`a5-9JlNgCDAE0EBG;<BDcrcD5{57a#_RS7p43ZNFZ9j`a_kzm&RRm6k@U*5)aGi1E%QFGZH"
    b"e+%`PjH1K!cJlROSqdXPlYxVUuHqESBuB_|h2_f_JZc{sZTw~uym{8<r>0PRZSl=6@bf4yCj1N-?XGpJQmw}I7$5H4n1YcD%8afG"
    b"${!T>|J`>#Dn3s@j3v6fw7$$F4`n9~+G1wX9pUt1g1<gt*5$>!1;5yVRSI;!W^v-0G#@u%^5cNiH_<}==eiiMU=n+&D7!BaI8ThM"
    b"RL;RGgL54e;~CE=_aw5NFIgaJer!~2vGz=84Q|XMf9m2|T8pk<-s{XVDb12elLY3!j?u55`b?u8yX*A(6tMSYhL^C|d!;e^S;Y`3"
    b"%)c{C3Y$<YLS<;sOGWs8#TDI5>W2yrk(Bd>lBJJju!7B>W`pLW5B?29`-wM(F7O{?3EecG{r|`Jt_J%`MTB5RE|dgk6JnpS!XcS="
    b"HK>*Dbi|Z~;Bm;-lbejbotQqNa4rR<4B4V6i}t^MH@?GH$+aa@X;g~4V3NI|8GtYtj1rc^V>q2Ei?T!~x)iT+a;dxV5h<gWUQT;>"
    b";EL`S%nwY55)qFj%`idItPKs;;qGk={&Q=hU`Pz!wk0HF<uw}>n`F~bhJlk}#?2A*;8|*<e0Th!Jm1%t)SxGnQrLZOFhrB)yH%Q9"
    b"7H2%m&{sXwOpTnR?06uPgo|rh)Uy%#*!!@qCFMi>!uv~c(Of`15wpkbPRkpmhM7-rQqaYzM91#P)lyRR8@X4)|7k`2V!5nBbNa%j"
    b"et)D6Q#GlVfYqnU1U>qF3l9BWDwOHz#0I`w1dC&Fc!t$iW7$9~p%_Or+na@7Ih&OMtXw6L2RmZ~`FSi)G|ar^<1S0CA^a@_3hOaW"
    b"8eGT0&55hs$>~<8A~CbHp0TqRQlQ4z)Y%t0&WD*imU38evAp-f6yxsE1OSQC-4g^YjLm!0BJne=MMk!Ow9qWSnqdqt4g@!m7;)Et"
    b"RJ+v})I@xzrJptQbs~H<%Vh!=CDbu{8UhOv*~iQ%TG>))*=)XeGLG<aGBgPEHl=)Ck<_4+-}2mMySYXe^>>C6f$<fA&U{}I;Yi)H"
    b"B#u&5$o5!R+s+=iX-a?yBM>~^PY2xmuh$c(x7e22t!uQ#wnF)9s$=ImXa|(kZsJL%ym+l;$+m@g^)-^|l)&#>eQHXtY+8epJb(Ne"
    b"FBx22kF9m0nbBV;I4b1i$EXZkNQmKpY>euXu4+I%paSr9DZ*h0!xeeLcQ%mf)8i@D{3bT5rxuY?&hR_1+)JSkby2<3GE40E+O;Rx"
    b"+s_py`G3iqB1?qYvBYM1Bv&pK#ZQ}hJoL$JFQh>G2%0XWXeSaW!;}+7ZLE6QQT$IgWro<~BwIy@Is4!BUU#G2z;xDd&{wSq8#m~S"
    b"PHylDh3@PHn!5f)mcivD%U5KLIsuNfPa+n)Jmk{*fHLLA<J^fk#m<$<Oigs$)wJ$4*6zi<uvfTePasw6u5L<3iPm>NQ>{$g?<kq9"
    b"nI1t9ga<!#!I~%IiVJc!I>N!4lwreXAP-)^haP#E$i&clhEi{?t{M5afe<I5#{i|xpsbf<ni<O9AY4?Wxovwa%agTyb^lCz>0REZ"
    b"cHHG}eDSS->WmsPnxSOoZbSEK)bMOWFZYy11qy4lz}33vrX|cbj0>Pd@XO`T$L3lHNa;vZo4Oz;g4JK>^|cu_7bGw&=P1{HQB+kw"
    b"!q(AVg@OqSfBAW&DYz?O04kwEF4V0o^V!c;I!Z4nVV8eAH*KMXFPXRE?%nzyt<|C~6kE|5Yc1p`emxMgP=BM{19{(smk2<QyJZS?"
    b"QQ32GeBCJe0{@F%XRPa`jF1mEkR~sXqyFK?(vftxNhCC1=p`5LIRtVzO|twhL64&t<JQgog-KbAHn)$cCgV%nRdRi&u02)@W)Eth"
    b"cUmm>?MU*<HQwzxo`1<r#ZBH{%x@VpDvp|g*vzL-b^X2mELo#nTo{MYf)~=Z4tmIilzUugEC<n}3nGIg4gKieoRFMt;g4hg`AL;o"
    b"8T4rdzf%zZzj&Zy!`#qY#zCSo1T1=;jlo!4Y+*UGx?*la5uFD|x9CD)SV_#Udm25<?852{72s;9$cds`<w3TtXH8wjQj}QPY2|SX"
    b"+-Ce2QQ-PxFQN)@a+{5;XJd*!amBTQEzvB{I4zJ?AR0$^SjpHIQ@BQOW?~jf&h>XLHKTv^Q8MO(>7C6$B4yq!e@rV0HQjPvUvUEd"
    b"FWwgwJW^2VR1mk4AvxhVNdDh@db9=9RgR37;yZ?tFT`k@^dq1MsG%$XC+)BAKelp2pDlT#848<J(Xm*!C-G0WIw(YTJ#?;Nc)5%i"
    b"e<r;W44>Y>oGefl{X6DpAe_raXpYt<2N$;nR{<FUv><-?z9CUQpIHiYN0ZhYEP1nqkx&W}@+F~6iAHl1CEl~V8t9^xhSTQ@QL)C~"
    b"CQPFR`@n%PB{T5J#g~aSL9`a1yB`fiPYmLZ#>>MV(X%hz``dDi>@a`ffz7!NSW1$qqYbFclCc~*8cxQ^RK=dLr+bcJK-Qo?F*8&o"
    b"<kw#Dx}S(T>``Boj$kXE#yGv;9B1#?yNGrl?vYkf1b{=UVKGhCB)SKhd3e^y+2^hQC|Zj<zXJ$If#2!jLr`)CL?vJbbGc-tw|r41"
    b"Q=7==@`qfcVlu}Bs1*^MZ~nv2E~NsZ8@c@g5L~rFM8L^B)d_K-)SG~}6hd#_54l^QIvoOGS-KAsa*uK<FsBjMTnxbb@OQ9;r_}$T"
    b"&dLJDlLhX|ICSse8WY@CS>$Q;4-Hj?KUl!Xvq3?kCg><w6k%}(0`bBa`Q={@s}ir_bqTS(KPOKHrIA~12qc|M<LS`W=7=U9Gis%-"
    b"N?(U-WOBX3qPbi8(@5qOmR?J&6>VKCgD2!r5CVvWq>X3wD@9MVXqSxKbuHgh1-mafDNcx^ZqfSkaq_1)6i*}@y1fEoB~tPP#?iE2"
    b"2XaB~>%RJ<ufSfm=*0SGv)r`*-k5*ti(1Zl!Cn;3hOH&R&`SwAl+y+Z`h~53U=aL%j-91%%F!apilAfc)}^YiZ$2BDz+-jjz}Z8>"
    b"<P))6*5?<RuB0UX64rV%1Cf|f>v+(q;?~_X)F!;Kuf$vKC6;MlfFup!BG37Hv0KWS%xTPlTqhu$BJkqq4EJF|_{K;--93)7GVwHG"
    b"rgGn?>?nhp48RH$b{HQG-E?&GR8z(ntvoPh)j7oh^+CQn3&V)M2Cp3?dq;EE2;@G78{XaET3>Gv><n|+DuTX58L@JvxZ@#vdta-J"
    b"<ow(`I)>t>0~$hzE`Tt-`g?+SpWjYDXsjI4Eqo$Dlerp<aBcn3Z0LYN#t@$V^+*xr!m#{K&=pS*HRj-<03h%88$fTkL_kKO(NX5="
    b")wmHTwe1J^gO9rv9poGtwGK*lm3)!;*Q1$8qzE5#AJ6LKR<H3}$<h=rV!%b72sfv=S^0x3$TnBR%6wCZpuFoE{|2VHh5T%Jyl}ir"
    b"U$C#SDkbyVcQif)J{*zUZ<eJ|DY1k}+#rQFtsR7on_8>gAVBD2Fx=eMY8Tx=3>+-hL8g>v8W~^@fn0;7o@Jzfwq#zg(bRbe*Vd)p"
    b"a74KX#)&xUSiX{N#OB?BV=Go1Un^b!BO&(r{cgvcmX-^mt+eWo?cl@<c4G=v#IllHm7AMCG|t{v74HOWyS;Ztf*ljU#t6@{bL_j_"
    b"1<#!r_b|<uGfYAV1TIaIUTqlIbvQpYDG+9#Ekzdc#BTd9A1o0TchC>07fvT{{V!Frf8uE5*9PNQ8dvD=DL0`EZmj$#fkS9?Ey~7("
    b"oeTCd^`+fU@?HNXgHz}*S6_ZHFXHBlr2^z?#ZU7i6=-cyTdc+U;8YH`s8WIkA;pf_?X>N>qb|%~u|g0VDg?>|8B}4Va3!;!Ao%l3"
    b"92=0(5C|X~^H0MlM7pY1J=~k0w<BNsf+K_bGMpPP7Bc3mNby{FvN%jEX8VKKdOxp4tGCBSIhHM6F^$mH4fnfi494Jt4P1xZ&Vww*"
    b"DJ!JnU-Vccis`sdV`Gp_)ACw()jNe+I*bKpg6nZ@_<=ayaIt_URg`8`Nct7c{&Ma-Szj6Co*oW=V9SL=gnR$jd%?)xH#@xUZx5}Q"
    b"ej+B7$6fcRU5Jq>C8B^cI&wMF;k#M_BV@^43vtGH)$4&rF=K?}q#c(MM4#xB=6Pa69&**it31MtMn-*7-T_vDJ63z|tu+Px7Z<L&"
    b"6H4mo5L(PW-{mZAdGSA9F$@;+2E!BAW<nI#yh^ttdQx-JoGMS0Up$XzST<OX(Ic{5rWWEo%oLT+fK5FLDfg!}meqNor{V5ao?$J@"
    b"xG%=16gvANH{HSrFt(T-^ABiegZE_*(QDC9$@(iu7n-Pkegu;=7i}m5rk9UOqZ?@zDZw_mI9we6X58x@FfPf+6HjX9MU?%8scn6o"
    b"^`P`|qq&4+{u@IKP4D=`U-qJ^!u8`rel<LkQQj|61l${Eche=&HD-N_wM+jBVAtWK>5;C^VCC6o1P{;=AV@Z*FSWf*(%>dMUJEQF"
    b"jv|M2@yyJ)G|p)xL+E@KPc>8H-kszaCb1fXsY0<tXqafPvUx!*@u?}7?)fh)i>*rx$rT8a8-d?*AYUH?^2vp?I2;qU#|3t7<q41I"
    b"Yo1Nhd}$mSZ~_f_C>?7nNdf#0PD_6AJ9C~lzAZ{V4S-SVsB8$3xAV!-$#B7;++Fhq^b8x?;?519_3M5$%W^XFHh})&QK?jblw(R*"
    b"LFNCIue=cfQ7jJlwU%82S5^42Q45QtA@$JJ!9~1btjePW56q)TKg`R~)kcrsnJ`a<-$S#fXhIx*?+reXkRTnFfb??i4L&mMu5Y&n"
    b"aBy+|3I-Dk%x<G9^C93-(jqU}cMAvO0037s)P=<kpx5zj^<Y{7V<Zzd0PMNlZA(vjq=hy{W?95Sq3)xkdxqqYKc+4yr5K#2<S~1E"
    b"ByRa%eA@y)X6cU*-IXe9hWXKP1GW7Ok7wGg%x9c#buTUz$FV4RU|h;3;mx8gPa3wK+SUz1hgCg$GUtFNp<i&pHF~GciW08sp;&ti"
    b"Gkw}%1fl&3gTg@?Wx$oo6{=`Erlc9&@DW==wF`NYa@A9Ah*i$QqT>WeQ4!WVhLR@IU=c-_kiry$4Rn-Tdl7GYMVo#`Q{{)@4!_&q"
    b"-EZRj8h#}|&&f&sr!~;U$g`6gZSj1NetY<MKG#v?huDM(GJ@lch%jbH*(EJHf(7nz&Z7iFcwZDyt!J<La~|1a$35vJuVJrdpq4xM"
    b"`~)daif8UsBk5yB)W<G%ad6n%v43|fo{A9dP`JQG4^mf$QX$EEzEgf+fw4mcDJKKhe8ShX&SL1-{hWK6QTxS;SsmAzJ|d8Fkx&9s"
    b"Efb`4g+9DwTJ}|tqp0%~j=k<&({_Zy6pt<1!MVZy-&l);mth6-Xm?>>csVY0+1JgD_I`-#!^eInq*l6@?BUWYx?|VUve}zYAuvWX"
    b"Bu9uqWElJ!fGWX)9taR5QrA81Jh@>CzpQ})9KjO^9@bw557n2EWeoat5vZxfJN}FHFuYE8?|Yf?`nS9Da1gc;)2Lo#W7BIe_7nbS"
    b"NeLibf@5Dqm`w+3XIb6lDT3Hq%3;>EmBdUtmK`X(wR^~*7scUk$S&`tpo|QVcyO`r2Hv@a{`FT8g__pl|6;UV_dz+i4n_hh-^1os"
    b"W8KX2nr&H?1~^v{PYrn`VHAvz`bfsqYw_}pT=E8kaC{FlMSBNH|BewTZmoWy8LNDJzv;mMSRn>}0(pR{GLA>4+HSJ_*nVa;f-BLe"
    b"yklbJK-n>`vHx?6T1c;d%J}mo)st&9(6Jb+96H#4shZBNYlaufqfCZ(D`gdY_qcAX$sI--x?WF;;fq|5hcOf{E8o_eO_aPHg;l~W"
    b"YrDZp6o3E#Ju#RY^ddf~00FbV42<w3^K#lpvBYQl0ssI200dcD"
)


if __name__ == "__main__":
    main()
