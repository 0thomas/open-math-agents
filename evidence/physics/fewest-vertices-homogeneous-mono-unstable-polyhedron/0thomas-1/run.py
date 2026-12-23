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
    return diameter <= 8 or height <= 5 or (height == 6 and diameter == 9)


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


def radial_test(box=None, fallback=None, depth_cut=False, cut=362):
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
            h[0] = min(h[0], N * (cut * R // 1000))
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
    a, _b, _c, e = B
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
    if k == 9:
        return (
            100 * c * R <= 132 * z
            and 100 * e * R <= 42 * z
            and (200 * c + 100 * e) * R <= 270 * z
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
    if k == 9:
        return np.maximum.reduce(
            [endpoint8(3, R, 0)] + [endpoint8(5, x, y) for x in (a, c) for y in (b, e)]
        )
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
    require(test8(box, H, t, M) > 0, "directional comparison")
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
    base = steps8(4, -40 * R, norm)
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


@lru_cache(500)
def slope5(c, sign, n, f, side):
    J = (
        np.arange(-180, 181, dtype=np.int64)
        if f < 0
        else np.arange(-60 if sign else 0, 61, dtype=np.int64)
    )
    i = np.arange(96, dtype=np.int64)
    D = 3 if f < 0 else (400 + f * f if f else 1)
    # In a cut sector we may raise the y coefficient to zero.
    if f > 0:
        # Rounded-up coefficient of the physical cut coordinate.
        clip = np.maximum(0, n * D - side * J * (400 - f * f))
    else:
        clip = 0 * J
    den = 2560 * D + clip * c + (0 if f else c) * J
    slopes = J if f < 0 else D * J
    t = den[:, None] + np.outer(slopes, i)
    inv = 1.0 / np.maximum(1.0, 2.0 * t + slopes[:, None])
    ok = (t > 0) & (t + slopes[:, None] > 0)
    if side == 0:
        ok &= (i + c < 0)[None, :] | (J[:, None] >= 0)
    ok[:, -1] &= J >= 0
    return J, i, np.where(ok, inv, np.inf), den, slopes, D


def loss55(H, F, c, sgn, n=0, f=0, side=0):
    # side 0 uses the original half-domain bound, +/-1 a two-sided test
    J, i, inv, den, slopes, D = slope5(c, sgn, n, f, side)
    mult = 2560 * D
    v = (H.mean(axis=0) + R) * mult
    if side == 1:
        # A negative direction here must leave the integral bound
        # nonpositive. This is enforced with integers again below.
        v = np.maximum(v, np.where(J < 0, 4.0 * R * den / 3, 0.0))
    j = (v[:, None] * inv).argmin(axis=0)
    l = slopes[j]
    h = den[j]
    t = h + l * i
    require(np.all((t > 0) & (t + l > 0)) and l[-1] >= 0, "support denominators")
    num = (R + H[:, j]) * mult
    if side == 1:
        num = np.maximum(num, np.where(l < 0, ceil_div(4 * R * h, 3), 0))
    if side == 0:
        require(np.all((l >= 0) | (i + c < 0)), "terminal direction")
    T = ceil_div(num, t)
    S = ceil_div(num, t + l)
    require(np.all((T > 0) & (T <= 2 * R) & (S > 0) & (S <= 2 * R)), "slope domain")
    w = F[:, None]
    A = np.maximum(0, loss(T) + w - R)
    B = np.maximum(0, loss(S) + w - R)
    if c < 0 and side == 0:
        A[:, :-c] = np.maximum(A[:, :-c], w)
        B[:, :-c] = np.maximum(B[:, :-c], w)
    require(np.all(B[:, -1] == 0), "loss tail")
    k = int(np.max(np.where((A + B).max(axis=0) > 0, i + 1, 0)))
    return (A + B).sum(axis=1), ((3 * i + 1) * A + (3 * i + 2) * B).sum(axis=1), k


@lru_cache(1024)
def precise_dirs(n, m):
    J = np.arange(-180, 181, dtype=np.int64)
    U = J - n
    q = 1600 * 9 + U * U + m * m
    require(np.max(q) <= 80000, "precision norm")
    d = np.array([sqrt_up(int(k) * DIR**2) // 3 + 1 for k in q], np.int64)
    base = steps8(4, -40 * R, ceil_div(d * R, DIR))
    return U, d, base


def h_precise(pts, n, m):
    x, y, z, s = pts
    U, d, base = precise_dirs(n, m)
    h = -40 * x + ceil_div(U * y + np.maximum(0, U) - m * z, 3)
    norm = ceil_div(d * vnorm(s), DIR)
    return np.maximum(base, steps8(4, np.minimum(h, norm), norm))


@lru_cache(512)
def oblique_directions(n, m, f):
    J = np.arange(-60, 61, dtype=np.int64)
    b = 400 - f * f
    d = 40 * f
    g = 400 + f * f
    Y = np.maximum(0, J * b - n * g)
    Z = J * d - m * g
    norm2 = 1600 * g * g + Y * Y + Z * Z
    require(np.all(norm2 <= 7800 * g * g), "oblique norm")
    ynorm = np.array([sqrt_up(q * DIR**2) // g + 1 for q in norm2.tolist()], np.int64)
    base = steps8(4, -40 * R, ceil_div(ynorm * R, DIR))
    return Y, Z, g, ynorm, base


def h_oblique(pts, n, m, f):
    x, y, z, s = pts
    U, V, g, ynorm, base = oblique_directions(n, m, f)
    h = -40 * x + ceil_div(U * (y + 1) + V * z + np.maximum(0, V), g)
    norm = ceil_div(ynorm * vnorm(s), DIR)
    return np.maximum(base, steps8(4, np.minimum(h, norm), norm))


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


def cap4(H, M, L):
    # H bounds -x + j (e dot Y)/40. On each nonnegative axial slab
    # find a ceiling on -e dot Y. Use both signed loss functions.
    J = np.arange(81, dtype=np.int64)
    U = J[:, None] * np.arange(M * 3 // 2, dtype=np.int64)
    D = 40 * M + U

    def down(h):
        T = ceil_div((h + R)[:, None] * (40 * M), D).min(axis=0)
        require(0 < T[-1] < R and T[0] < 2 * R, "slope bound")
        return (R - loss(T)).tolist()

    f = down(H[80::-1])
    g = down(H[80:])
    require(f == sorted(f) and f[-1] == R and g[-1] == R, "ordered losses")
    # On the opposite side, use negative normals at the right endpoints as well.
    E = 40 * M - U - J[:, None]
    T = ceil_div((H[80::-1] + R)[:, None] * (40 * M), np.maximum(1, E)).min(axis=0)
    g = np.maximum(g, R - loss(np.minimum(2 * R, T))).tolist()
    Kn = sum(min(v, 0) for v in g)
    Ln = sum((2 * i + 1) * min(v, 0) for i, v in enumerate(g))
    F = [0]
    G = [0]
    for i, w in enumerate(f):
        F.append(F[-1] + w)
        G.append(G[-1] + w * (2 * i + 1))
    q = (3 * L) ** 3
    ans = []
    for j in range(L):
        p = (3 * L + j) ** 3
        z = ceil_div(p * (L - j) * R, q * L)
        k = bisect_left(f, z)
        A = z * k - F[k] - Kn
        B = z * k * k - G[k] + Ln
        aa = p * M * M * L
        bb = q * A * M * L
        cc = q * (L - j - int(B >= 0)) * B * R
        y = max(
            ceil_div((L - j) * k * R, L * M),
            ceil_div(bb + sqrt_up(max(0, bb * bb - aa * cc)), aa),
        )
        require(
            aa * y >= bb
            and aa * y * y - 2 * bb * y + cc >= 0
            and y * L * M >= (L - j) * k * R,
            "projected bound",
        )
        ans.append(min(y, R))
    return np.array(ans, np.int64)


def cosupport(T, j, n, b):
    # A and B have coordinates x and positive transverse radius.
    x, y, _, s = T
    C, D = b.numerator, b.denominator
    w = np.where(j >= 0, D * j, C * j)
    v = -40 * x + ceil_div(w * y + np.maximum(0, w), D)
    z = vnorm(s * n)
    return steps8(4, np.minimum(v, z), z).max(axis=0)


@lru_cache(1800)
def caps4(l, h, d, k, level=0, mode=False):
    M, L = [(800, 500), (1000, 1000)][level]
    F = Fraction
    u = (F(0), F(1))
    A = corners5((F(l, 128), F(1)), u, ((-1, 0),), True)
    B = corners5((F(k, 64), F(h, 256)), u, ((-1, 0),), True)
    j = np.arange(-80, 81, dtype=np.int64)
    n = 1600 + j * j
    base = steps8(4, -40 * R, vnorm(n * R**2))
    # e has nonnegative components. Its first component is >= t.
    t = F(4, 5) if mode else F(1)
    c, e = dir5(F(d, 32))
    b = 2 * e * e - 1
    H = np.maximum.reduce(
        [cosupport(A, j, n, t), cosupport(B, j, n, min(b, t * b)), base]
    )
    require(R % L == 0, "axial mesh")
    x = np.arange(L, dtype=np.int64) * (R // L)
    r = x + R // L
    mid = np.maximum(x, np.minimum(r, R // 2))
    T = vnorm(mid * (R - mid))
    y = T
    for _ in range(1 if not level else 3):
        c = cap4(H, M, L)
        y = np.minimum(y, c)
        if _ + 1 < (1 if not level else 3):
            z = vnorm(np.outer(r * R, n[:80]))
            v = -40 * x[:, None] + np.outer(y, -j[:80])
            up = steps8(3, np.minimum(v, z), z).max(axis=0)
            H[:80] = np.maximum.reduce(
                [
                    cosupport(A, j[:80], n[:80], t),
                    cosupport(B, j[:80], n[:80], min(b, t * b)),
                    np.minimum(base[:80], up),
                ]
            )
    return x, r, y


@lru_cache(3500)
def cut4(l, h, d, k, m, level=0, fine=False):
    # For normals in this cone, the first point after r has a
    # controlled projection. Bound the remaining three steps.
    x, r, y = caps4(l, h, d, k, level, m != 0)
    K = 3 if fine else 1
    j = np.arange(-80 * K, 81 * K, dtype=np.int64)
    n = 1600 * K * K + j * j + m * m
    base = steps8(4, -40 * R, vnorm(n * ceil_div(R**2, K * K)))
    s = vnorm((j * j + m * m) * ceil_div(R**2, K * K))
    v = -40 * x[:, None] + ceil_div(np.outer(y, s), R)
    z = vnorm(np.outer(ceil_div(r * R, K * K), n))
    H1 = steps8(3, np.minimum(v, z), z).max(axis=0)
    return np.where((j < 0) & (-3 * j >= 4 * m), np.minimum(base, H1), base)


def cutmark(P, Q, g, n, m=0, level=0, fine=False):
    # Round outwards to share the projection bound between leaves.
    l = int(P[0][0] * 128)
    h = ceil(Q[0][1] * 256)
    d = int(g[0] * 32)
    k = int(Q[0][0] * 64)
    _U, V = axes5(g, 1)
    if fine:
        W, _, _ = precise_dirs(n, m)
        B = hpre(corners5(*Q, V, True), n, m).max(axis=0)
    else:
        _, W, D, _ = directions5(n, m, True)
        B = h55(corners5(*Q, V, True), W, D, m).max(axis=0)
    return np.maximum(B, cut4(l, h, d, k, m, level, fine)[W + (240 if fine else 80)])


def hpre(pts, n, m):
    x, y, z, s = pts
    U, d, _base = precise_dirs(n, m)
    h = -40 * x + ceil_div(U * y + np.maximum(0, U) - m * z, 3)
    norm = ceil_div(d * vnorm(s), DIR)
    return steps8(4, np.minimum(h, norm), norm)


def side55(P, Q, g, p, n, m, c, full, f=0, projection=None):
    # Check a single sector, or the whole slope domain for a solo test.
    U, V = axes5(g, p)
    sign = full or c < 0
    _J, W, D, _ = directions5(n, m, sign)
    pts = corners5(*P, U, False)
    if projection is not None:
        H = np.maximum(
            hpre(pts, n, m) if f < 0 else h55(pts, W, D, m),
            cutmark(P, Q, g, n, m, projection, f < 0),
        )
    elif f < 0:
        H = np.maximum(
            h_precise(pts, n, m), h_precise(corners5(*Q, V, True), n, m).max(axis=0)
        )
    elif f:
        other = corners5(*Q, V, True)
        H = np.maximum(h_oblique(pts, n, m, f), h_oblique(other, n, m, f).max(axis=0))
    else:
        H = np.maximum(h55(pts, W, D, m), background5(*Q, V, n, m, sign))
    return integral_at_corners(pts, H, n, m, c, f, sign, full)


def integral_at_corners(pts, H, n, m=0, c=0, f=0, sign=True, full=True):
    x, y, z, _ = pts[:, :, 0]
    # build linear interval coefficients of scaled marked point, scaled by a common factor
    N = 120 if f < 0 else 40
    t = N * x + n * y + m * z
    l = (t + min(0, n)) // N
    h = ceil_div(t + N + max(0, n) + m, N)
    d = max(R - 100, int(max(h)))
    A = l * (R - 100) // d
    E = ceil_div(h * (R - 100), d)
    B = y * (R - 100) // d
    Y = B - ceil_div(c * (R - (A if c >= 0 else E)), 64)
    Yu = ceil_div((y + 1) * (R - 100), d) - c * (R - (E if c >= 0 else A)) // 64
    if f > 0:
        # Check membership in the physical sector, then switch to
        # the oblique scalar coordinate for the two-sided test.
        require(np.all(Y > 0), "sector mark")
        u = (400 - f * f) * y + 40 * f * z
        den = 400 + f * f
        Y = (u // den) * (R - 100) // d
        Yu = ceil_div(ceil_div(u + (400 - f * f) + 40 * f, den) * (R - 100), d)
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
    h0, k0, L = loss55(H, F, c, sign, n, f, int(full))
    require(np.all(64 * Y > (R - A) * L), "terminal slopes")
    if full:
        h1, k1, _ = loss55(H[:, ::-1], F * 0, c, True, n, f, -1)
        h0 = h0 + h1
        k0 = k0 - k1
    # The choice of an upper or lower endpoint in the polynomial
    # accounts for the signs of both integrated terms.
    require(np.all((Yu >= Y) & (E >= A)), "mark intervals")
    return poly55(A, E, Y, Yu, Z, h0, k0)


@cache
def radius4(B, strong=0):
    """Three initial points. Keep their support bounds separate until step four."""
    N, L, M, limit = [(21, 250, 720, 12), (32, 800, 1400, 24)][strong]
    steps = 4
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
    starts = [h0]
    marks = []
    for t, p in (B[:2], B[2:4]):
        # Step image of a polygon is bounded by the maximum over its vertices.
        # Request the high arc without the gain's lower edge.
        # The two minus signs give a positive transverse radius.
        C = corners5(t, p, ((-1, 0),), True)[:, :, 0]
        u, v, _, d = C
        radius = vnorm(d)
        dot = np.outer(a, u) + np.outer(b, v) + np.maximum(0, a[:, None]) + b[:, None]
        step = ceil_div(np.outer(norm, radius) + DIR * dot, 2 * DIR)
        starts.append(step.max(axis=1))
        x0, y0 = dir5(t[0])
        x1, y1 = dir5(t[1])
        marks.append(
            (
                int(x1 * x1 * p[0] * L),
                int(x0 * x0 * p[1] * L) + 1,
                int(min(x0 * y0, x1 * y1) * p[0] * R),
            )
        )

    def advance(h):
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
        return h

    for iteration in range(limit):
        h = np.maximum.reduce([advance(g) for g in starts])
        if 3 * h[0] < N * R:
            return iteration + 1
        new = section_bounds(h, a, b, L, M, False)
        if any(w > max(new[l:r] or [0]) for l, r, w in marks):
            return iteration + 1
        if np.all(y[-L:] <= new):
            break
        y[-L:] = np.minimum(y[-L:], new)
    return 0


def test55(B, P, boxes):
    # A terminal box of the five-dimensional subdivision.
    k, n, m, c = P
    t, g, u, h, w = B
    if 418 <= k <= 421:
        require(0 <= n <= 18 and 0 <= m <= 6 and c in (0, 1), "projected test")
        a, b = ((t, g), (u, h)) if k % 2 == 0 else ((u, h), (t, g))
        return side55(a, b, w, 1, n, m, 0, True, -int(k >= 420), c)
    if k in (416, 417):
        require(-24 <= n <= 42 and 0 <= m <= 24 and c == 0, "fine shear")
        a, b = ((t, g), (u, h)) if k == 416 else ((u, h), (t, g))
        return side55(a, b, w, 1, n, m, 0, True, -1)
    if k == -1:
        pts = corners5(t, g, ((1, 0),), True)
        require(
            int(h55(pts, np.array([0]), np.array([1600]), 0).max()) <= 362 * R // 1000,
            "short first branch",
        )
        return True
    if k == -2:
        require(0 <= n < len(boxes) and m == 0 and c == 0, "radial index")
        box, level = boxes[n]
        require(
            all(a <= l <= h <= b for (l, h), (a, b) in zip(B[:4], box)),
            "radial containment",
        )
        return radius4(box, level) > 0
    require(k in (0, 1, 2) or 6 <= k <= 415, "direction type")
    require(-14 <= n <= 14 and 0 <= m <= 12 and -24 <= c <= 24, "shear")
    a = (t, g)
    b = (u, h)
    if k >= 16:
        i, j = divmod(k - 16, 20)
        require(1 <= i <= 19 and 1 <= j <= 19, "oblique direction")
        return side55(a, b, w, 0, n, m, c, True, i) and side55(
            b, a, w, 0, -n, m, -c, True, j
        )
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


def check_two_marks(keys, table):
    require(radial_test(depth_cut=True) == 21, "negative extent")
    # Test the endpoints of the admissible turn range by (4).
    for s in (Fraction(1, 32), Fraction(1, 2)):
        u, _v = dir5(s)
        x = u * u * R // 1
        # Use an upper norm bound independently of the rounded projection.
        z = np.array([40 * ceil(u * R)], np.int64)
        require(steps8(4, -40 * x, z)[0] <= 362 * R // 1000, "range of first turn")
    require(27 * 27 * 1000 < 362 * 32 * 64, "range of first length")

    boxes = []
    for z, level in table:
        require(len(z) == 4 and level in (0, 1), "radial table")
        box = tuple((Fraction(l, 2**23), Fraction(h, 2**23)) for l, h in z)
        require(all(0 <= l < h <= 1 for l, h in box), "radial range")
        boxes.append((box, level))
    cnt = defaultdict(int)
    for B, P in stream55(keys):
        require(test55(B, P, boxes), "two-mark comparison")
        k = P[0]
        if k >= 416:
            k = 2 * (k // 2)
        elif k >= 16:
            k = 16
        elif k >= 6:
            k = 6
        elif k == 2:
            k = 1
        cnt[k] += 1
    require(
        cnt
        == {
            -2: 1150,
            -1: 2507,
            0: 2810,
            1: 22715,
            6: 2275,
            16: 5724,
            416: 11021,
            418: 6802,
            420: 270,
        },
        "two-mark inventory",
    )
    print("two-mark boxes", sum(cnt.values()), "radial table", len(boxes))


# Three successive positions with remaining path lengths 3, 4 and 4.
def root9():
    return (
        (R, 132 * R // 100),
        (0, 48 * R // 100),
        (Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(1)),
        (-64, 64),
    )


def split9(B, j):
    a, b = B[j]
    m = (a + b) / 2 if j in (2, 3) else (a + b) // 2
    require(a < m < b, "split")
    return [B[:j] + ((x, y),) + B[j + 1 :] for x, y in [(a, m), (m, b)]]


def clip9(B):
    (a, c), (b, e) = B[:2]
    c = min(c, 135 * R // 100 - b // 2)
    e = min(e, 42 * R // 100, 270 * R // 100 - 2 * a)
    if a > c or b > e:
        return None
    return ((a, c), (b, e)) + B[2:]


def frame9(B):
    (a, c), (b, e) = B[:2]
    low = c * R * R // (c * c + e * e)
    down = b * R * R // (c * c + b * b)
    high = ceil_div(a * R * R, a * a + b * b)
    up = ceil_div(e * R * R, a * a + e * e)
    return low, down, high, up


@lru_cache(1024)
def orb9(t, g):
    K = arc5(t, g, True)
    X = np.array([v[0] * R // 1 for v in K], np.int64)[:, None]
    Y = np.array([v[1] * R // 1 for v in K], np.int64)[:, None]
    S = (X + 1) ** 2 + (Y + 1) ** 2
    require(np.all(S <= 2 * R * R), "sphere")
    D = vnorm((1600 + I8 * I8) * S)
    H = steps8(4, np.minimum(-40 * X + I8 * Y + np.maximum(0, I8), D), D).max(axis=0)
    E = arc5(t, g, False)
    Q = (
        min(v[0] * R // 1 for v in E),
        min(v[1] * R // 1 for v in E),
        1 + max(v[0] * R // 1 for v in E),
        1 + max(v[1] * R // 1 for v in E),
    )
    return Q, H, X, Y, S


@lru_cache(4096)
def above9(f, C):
    (a, c), (b, e) = f
    require(
        R <= a <= c <= 132 * R // 100 and 0 <= b <= e <= 42 * R // 100,
        "previous position",
    )
    J = I8 * np.where(I8 < 0, C[0], C[1])
    H = endpoint8(4, R, 0)
    for x in (a, c):
        for y in (b, e):
            D = vnorm((1600 + I8 * I8) * (x * x + y * y))
            H = np.maximum(H, steps8(3, -40 * x + ceil_div(J * y, 64), D))
    return H


@lru_cache(1024)
def direct9(t, g):
    K = corners5(t, g, ((1, 0),), False)
    return K, h55(K, I8, 1600 + I8 * I8, 0)


def middle_support9(B):
    # Use the second vertex as the reference and the third as the mark.
    k, h = direct9(*B[2:4])
    return k, np.maximum(h, above9(B[:2], B[4]))


def reference_support9(B):
    # Use the first vertex as the reference and the second as the mark.
    # The third is known in the coordinates of the second, so convert
    # its projections and length to the first coordinate system.
    a, b, c, e = frame9(B)
    _, _, X, Y, S = orb9(*B[2:4])
    f = np.array(
        [[x, y, 0, x * x + y * y] for x in (a, c) for y in (b, e)], np.int64
    ).T[:, :, None]
    x, y, _, d = f
    H = np.maximum(endpoint8(3, R, 0), h55(f, I8, 1600 + I8 * I8, 0))
    J = -40 * x + I8 * y
    K = -40 * y - I8 * x
    K = ceil_div(K * np.where(K < 0, B[4][0], B[4][1]), 64)
    v = ceil_div(
        J[:, None, :] * X
        + K[:, None, :] * Y
        + (np.maximum(J, 0) + np.maximum(K, 0))[:, None, :],
        R,
    )
    u = ceil_div(vnorm(d)[:, None, :] * vnorm(S), R)
    require(np.all(u < 16 * R // 10), "successive length product")
    D = vnorm((1600 + I8 * I8) * u * u)
    return f, np.maximum(H, steps8(4, np.minimum(D, v), D).max(axis=1))


def tryB9(k, H, n):
    if np.all(H[:, 140 - n] * 3 < R):
        return True
    return integral_at_corners(k, H[:, 80 - n : 201 - n], n)


def aux9():
    return [(1080, 105), (1040, 150), (1000, 180), (1120, 50)]


@cache
def prior9():
    return np.maximum.reduce(
        [radial8(3, x * R // 1000, y * R // 1000) for x, y in aux9()]
    )


def fallback_table9():
    # Interpolate the exterior supports from -x+j*y/40 to -m*x+40*y.
    H = prior9()
    tail = []
    for m in range(39, 0, -1):
        k = 1600 // m
        if k > 99:
            tail.append(160 * R)
        else:
            r = 1600 - k * m
            tail.append((m - r) * int(H[140 + k]) + r * int(H[141 + k]))
    return np.r_[H[140:181] * 40, np.array(tail, dtype=np.int64)]


def certified9(B, D, small, counters):
    if type(D) == list:
        j, l, r = D
        require(
            type(j) == int and (2 <= j <= 3 if small else 0 <= j <= 4), "triple split"
        )
        u, v = split9(B, j)
        certified9(u, l, small, counters)
        certified9(v, r, small, counters)
        return
    require(type(D) == int, "triple code")
    A = clip9(B)
    require(A is not None, "triple box")
    (_, x), (_, y), t, g, _ = A
    if small:
        counters[0] += 1
        Q, h, *_ = orb9(t, g)
        if D == -5:
            require(1000 * int(h[140]) <= 359 * R, "depth bound")
            return
        if D == -4:
            require(
                Q[0] >= 84 * R // 100 and Q[3] <= 100001 * R // 1000000, "near step"
            )
            return
        require(0 <= D <= 20, "triple shear")
        pts, H = direct9(t, g)
        H = np.maximum(H, np.maximum(endpoint8(4, R, 0), prior9()))
        require(tryB9(pts, H, D), "small triple integral")
        return
    if D < 0:
        require(
            D in (-3, -4)
            and any(
                1000 * x <= a * R and 1000 * y <= b * R
                for a, b in aux9() + [(1090, 60)]
            ),
            "small region",
        )
        counters[1] += 1
        return
    mode, n = divmod(D, 50)
    require(mode in (0, 1) and 0 <= n <= 40, "triple method")
    pts, H = reference_support9(A) if mode else middle_support9(A)
    require(tryB9(pts, H, n), "triple integral")
    counters[2 + mode] += 1


def check_triple(data):
    first, small, main = data
    count = visit8(9, (0, 0, R, R // 2), first)
    require(count == 106, "triple first stage")
    h = fallback_table9()
    require(radial_test(None, h, True, 359) == 14, "small triple extent")
    require(
        radial_test((84 * R // 100, 0, R, 100001 * R // 1000000), h) == 6,
        "small triple near",
    )
    c = [0, 0, 0, 0]
    certified9(root9(), small, True, c)
    certified9(root9(), main, False, c)
    print("successive marks", count, c)
    require(c == [53, 153, 2341, 2941], "successive mark inventory")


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
    require(easy == 1811 and count == 31 and tests == 203164, "test inventory")
    return 12


def main():
    data = json.loads(lzma.decompress(base64.b85decode(CERTIFICATE)))
    check_heights(data[2])
    check_diameter8(data[3])
    check_two_marks(data[4], data[5])
    check_triple(data[6])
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
    b"{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;#wl`09^nr=mdrXHQ?v}CEX9(!zgOd68C`7biR`x44|G=OG(Ja0oc{nJZ{?VT_a_a_m|jy"
    b"NlUR{XlY>w52_rWkPKv_M;e+H)$V_`zy-z*d_66&&3i^r<E?sYmBn%6m>iqodMXTWowmc<v$zZ;+3?sjpLPYfF{^j4Q60LIOW*&|"
    b"%5$So<IJ|T{f)T#`S(Ho;m8%nn0B!wXRHasx7tGgGGqau7wEHAtr?hEvQEF59K#ibQgz>C%~osJS4Y6Qtx*)7b#}i;dvgk0w4e1_"
    b"5lF<v;RcgENw_a4QCc15XQ_n?Ggq;-&B`!82*AM{g=a9zH{^>4J6}(3p=$Rpg9?<1v)v(_nA#nrPNdKVN;@{{x})5yMy+(sEufrM"
    b"nPrq!nE9k<kP)9~cl{6rx3~CNq6+?WItMGUmIr=sT^P2Q)aD)kk)9Y3$-Z3vftBFq=IrNtlzm2g#9)*g<(x@Mb1!ma^YwRrOwL-w"
    b"U0`zpx~l(?L9i%BZbjrWV`2BloXbde9&r&<vxw3{at<fOBYXl)s)l0-(focHhj)<F>!EgRy{&YHpkU)3A&ey3$&=r&mq?1*I1o`%"
    b"$ruZwsh_~SB(5>9#-E5IcmZv82hOZ3Y=Nfs?7te0Y^gp^ss5oaZ@)~borI2@!h}DW*Ggp9t93RfvVXqm$!Q9BnUQC=Ox7veBF~L}"
    b"N89i``royqS3O6B5V|U<8~eB*X5=*cC6cy>2R>2n^~;lzN8+9&<n}&z8H0HzFg<55p8rASqVeSp6{p4Is3DGKE{Ss^YB^je1g+JK"
    b"wXuqA*?{0MYBhGQ6`e5qlIbg4SeIEbdMs|Vhi66h6ix^B_u?f`I+LW-RS2Xsb*#SU$-~Cyxv3N@xVoaE2gBj8<}PjooIQSyL(L5q"
    b"^{PAc{FJnZSYK<V-PR*eDE7DRNq*8F3B_7buDn+e)=4N2e7t3$-MtY{?yJn&dEqM15+jytc!3EIccryaE{+OQW#cEC{gI463uhYG"
    b"gV7wynNz9b>{^^yP{Ey7_}V6w+*lul+dHkU%Mj(#mvRAIv$#NL-a<i~>P8qMtn6XhMHDryDyt5qUtqPGa7P#9vr>E+c3;(D=%cr1"
    b"e>L`eSa9n;j|zOt4(s!I60A<lO#xa_-zkpfZ6+$V8;90JLR=r%C$<i#7DnPbh)&_k$~S~2*{l1eKz=QfpIZdMbFo9Dt7|3+0A$g_"
    b"+jIToh?UOBma(HlcPAZ-(arV3wy66=_y0UQIDLvXuGb<yM6TS`z!~H2^Xy5*8C&4JB2|~UHS@(QfmgW@WJqg)QHMzAuM(@^MH-sq"
    b"XY13%Z$6n+q7P=X$>Y_)9b{gho$x7Pe7}ZICf4-JdD<L23%q8931M}t=+ito7*+~*jS0RrjGeM4ip(>EN?S_3J8R;na{2~3Z%Kng"
    b"|3}E;rX^N?xnopJjW|{e8DjJYV~PqHX@oB@^G)@-gJj%<Yi6KR{#O!<Q%Mj*27CsSub?4%0YI*;h9lFuS#K)OU5NP`H;JiZ%AG$}"
    b")_8l?S$e9YNsug1YjLh^k2=Q5yH;j|7js$oo5B=<ZVXz6Yvf8;a``iuhnSu5s?KUBN|{969%W)19#^I5(hdTFbqV=Ipfse}Ku^jh"
    b"AR!46obpJE;+CzWg|uwB_4eT5?agCx94azke`JxRMw@x>BxnzSLsTk>{V6e{r05@*n+8&~)86!6p&eBvsNqN?B)G9nraT$0g~;uk"
    b"7P!=3>0<^Y5h~b(C5j6)oc7DKWnNvY^(x%_S+5il=GI=+sAFqY4$apm2kv5r+1~UK$Cn3D)Rq3YMwUY2ML73%m+rA*S7-5X0yAHy"
    b"pGqHA9${iuqM%dxc5u~+2xC*K*Ap2LIKwhmK5xHAe(fca_G#O8Ul6GmsD}^c3coUC*vTZWA-!bc{#V@`Zwk($|LRqmv7A>AZ*&Q*"
    b"Ge2dgE_{l`AC*`H=p?)Sm#9Y~NmA*3o_i2zjXML7V#B$hGlAhjK?ry;ggQWZw-rO!w=9xp|3u&26L{9_@L^Ond}%nWL$I$)8s>VQ"
    b"y+#|3=PHvBsc&wJ$$MoDt0Q*ypOm@2k;2F8;-5QV%?y{sjEmT6v!*Q%nsA|kc{?G?DNVozl}<>!+xNIF%!W6jqZxz>KeM&haH?>v"
    b"wxwNg9$flz?mqI|h5@_SZ6YX0I0j<(mnS++-vvK$l@Sz9_iri?)r=S&u9UN5ly``pthWo0$ah@f-d&;H#H>EE-*_q0?~)>XM1t+("
    b"mHFLrDQ3S0`k1Yrl(akS0FUQ%pzdNRhPQm*$ji-gAuKZpxWR*>jH_lXGw}EJKI2$>=&ybk%7>J*7u~zbIKw5w)P_(Mv`**fsiKP;"
    b"D!dq;s#Lwff4_i{Zp4>mr1ltCrLv0mZ%@lbHtg`#<GE54J162)cXiIO<kIKq8ucROevGtT@w-j7siI3!4W+h{+4GK85%n0u<<bpd"
    b"tiq0GV|->I&JdzLkbkSgsd{CrT0MqCsc+H^07|_8#8zEiM)Rn^Hhb8Dv>cMRoBFNQ3R5D!*WBsOVIqU+!7mFExN6zh6`Mgu8R5dl"
    b"-ZX+bg1XBZvdINKXD%LwCb=nzI?VDO-MQ3~M*f;whcl>&kar^x0zgFD6OK<*R1Q>uAz>EYrW!Dq<wn2{zNzS<)x!7kF*<C4FnCtN"
    b"@#QyYv_nQh!GB_^0gISYkgL!W4~XjAMB~LhS(H0APElL3P&l)UYW55oXc;V2vDzAG_(1h-%9NXx^bMx3_K|e?8bPAxnJw&U3-USZ"
    b"aD_Ygh*@X?HJU6sim?gh7}qiIohTfX3u|0J7rd}9G3vsSL&LRG`D+?bFvcbt@o*MFR-e}PafX~W)syP>?>4EuPiI1)m?|AsEpgg1"
    b"B^4r=;bzTNmXq*DiQNM%96whGqi7y_V0BfuyO&C}gXQWTfBrkk(};!szY7Ucmr?alp0atK^vo5}JS<Jpo3sWGaN*fBQ;tm^vwl7m"
    b"w`^8|dw=VQOz=DN*L?crKsv%}6UnkAxLx@ZpR1ewFStA}mCnCYYGBRLEXW2iLOB<Ivbv&Z^|!PMw3Kj{p*SuIyxgk5;Z_pLXOE`K"
    b"Z>5>sO80G55WdW*x?=^#K{zdepdx2eo+xPtBj{tuluZXaIgx`<`uPMu^pxvbN-`mQhInT1+^$2ybZo1R0sQ_X8o0M#tnG}z8<9hq"
    b"Z9^81$ByES>lE+v)aIyUv#gnsGjUz#f3l@~z@`wklZobWvZ=si?rahulvLYo=h6T~4xf`UATF@ywcYc#Eq$ZPuZXCL7<|jHhKUEX"
    b"Ba!)=%}nIF|7}b5Su!ZGtt>Vlq;07b_BzRQe(IbMlXrbs5U7~1c75)8jcn-@ouRn^&3n*m{8(Sr*I}1cXFX(i_e~+~jkrgR?_YP#"
    b"UngHI@XgYepw|N-?b@?!cy!U#ZG=7<5Gj_%%g`BZ*7~f-^&B=i*HNtm*HP8Zl)i=gJblopvB!o>Oditp$bUW+&my(#u}goSRQ*c@"
    b"(^C`a8)Tv-eQhOtu|6u1DCQiA1;;wiVMU%`lSqffB3Kb*550NW+&R|)OYvQkHuycJHW#ev_Au8a4g~h)7cmdd9r*1+y?b!oq&PF>"
    b"&E57Xu=IAwyJ94Vsj#)DIr0F%;55v)@R3%g%*qg?(=dJBniNL=bGT49<zYol0<U!}w9l<ty4?R~SUm^O%iR_Q?jInLS4O*3Dr^#z"
    b"ce|y_$Rq?8l4izo?P$1W2MaJn>^jL~hYM*Gx_icd<1_xeN`MI`ffw9~qGu)ONj^Exhii{%H5O8Pgi=O;-TXDMbpwvq#w738NG{qR"
    b"Dh1Cck-~g>?D)o_7&Ai@^rI!s+m>*TMWBmO1vov?&yXSC2e~l{(jqx}4A@U~1A|C6`OELCgYVC7bKU!AN9lT{&}7~Bta8JA->@6y"
    b";|X5$M3hWgMq7a#ueHD4@^N5mk^fHzC)6>UeP8s;kd-Zp3qJl{i)UO|E-*!)h9Ypj05S_*)bd{W(cc($Ji=pTZqdw13tBgeN$CRC"
    b">0OJ;`Yx#y2JTtVUm`4`ZiK*J9Jv{jJaW1*jwONzZbh;y`zhPQ2EtFS;a$fKu0g*3n{}sWCYw(<LF?wQ1(=ViL>6^TdUV59Z%gH6"
    b"H_Q=}WpydI4-n}2k*(IhbjbTK_Z{xG1&W}uS}&^g3zSd*Ne2jru7(X>y%f&T7oK+CZ=2ZaYwT%OT6>6@X3)aeZGDT>>{|v7`HGY}"
    b"iPt;@nEHwN$_o9cD(}$N$UEcW|Ed4cCnN8?O)e-9#R$*KQlFW0v^`*QiZqjbdbX^CjuLVpf5_ihl>`nfeXNFS*5|_;#5|>Qh#YX)"
    b"c?$r;{qUVFIyg8h_>d;<D!f=?v6Plqk+27{97ulC=dcv<9gn@Os13(>220=IyDm*wLv0+&Mm53hWCC*KWMS;KJ$%7;SSkSdVvrE1"
    b"bE~iPA1$;%deRDTZyCBe@~h`6CXcPPJm`T^90f%6qXy910X9NQ1rYGXda=U7MCHa!Msh*<GAeFj74d`T6IeHTWU2F>9j#L|wT@i;"
    b"@b;AZ8<BQ5XgPATI~8)t%OI1En~yqSo1Ie482MrfipIT7xlv}xm&%x$flXNvrS^3o#%q<jy6;d<VgiFq6rdMcl@oE|&Dv_7B<y5-"
    b"B*9`0n{mn^BLeN?EmK-n4~`{Xqn_<A6}R52X(V7*fTAayCq`(9wix1|;v><2tb92-5TbXBX%gRK`G?zy+j*aV{oayrV$jN76IbDU"
    b"s}x!JFg43YzVe(qrtGy=W-?jYTubd@hJZY0Md7NrRIf-pRu;K=@xgGuXePy20>TXCF-YWUR{Tm)D6|NHQRq_82jo@G1Q8ZtLMbQa"
    b"eUqbJOTpu178_TE7@O;sUk@tP`NdbSpjr%00ZptBWjql*?0eUV>p3|)QhJka&k4oF+KBOlKzEdSDY(dH+;nM|Axk`lEj~!2B<ih+"
    b"D3t%3KYa=d)F9QY1At{f?-GWW70etCa`e@t#%kw)*&d;IjAifD)qMNmO2o}7sGLChq2^uVdyh&4HxRV&UI2w{^?x|__w&|E#h4yW"
    b"xD#T2MpTL$D#(|Ojq#qMc-Lar{TBuEJkePDy>zcdo3o#q-CJe)p}9okxyj@zoz-{V7#%ERRIFZyl&-Y)UmOSQg#1{3sr_X`#fWOK"
    b"3_5?$M9Id+S#6<KJx$4yyx&_1A!fQ{lV&TYz=Vjs7sU@gf#%s;_c$uDdzD&diyP^2=Umb3ekS`^?z`P1U4Ay9b6m(cHTH4vzUd8I"
    b"-_Z$cs!%<q5LFBSdntYw-icM8v)U*OgGZ@dE{w7>)w<M|d#$8b6^dY4Z4UZVqCf<d(^ffdsU%I)X?@)0-n_1A1p1*)epYVJW}LM5"
    b";t((#pda}(A8HcW6P3ZwuW@2cf#Q?n6jcRcg%Q;nSv?vbpb!o>>3~sl-Om>Av3W{MA#C(@PNp6Kqaegyg(!NDna|KPHTJE520jo="
    b"g1dj?W6ICm_p>SDf?YtkjD{A~o9oirY!b^O^2v93+D)&!Lnp_MdT>4TSX2tw=Ro%6`?QqdNjRGJfGb=4UTM?jj{eY3o9903a`p9h"
    b"0&$sq+8ZBH=YfW&51Xy6w107(;3;A}fM4ms!zp(~DRt|!`}NT*y)b88;=qVDuM4w&g`zRwPnw=V+hVvVPl-;3R{-32sd;>HSdh{i"
    b"W?thPu^%EP|JH)nvwJ3Dcn>=qqV%xzWs}z(r1Sci_4$Y^pM}LNpGONt8!cUN{49$Nv&Y?fJ-^pCY9UL%kUrCmOZL}0{V6C2ebCz|"
    b"39f{U>a)=?2Fz(4JF9cQYmAJ4QG~41#D(Z}#xnoTZOo?l)td3@JT9aEB?q1MI<oluSxLiAL$GU0yYZ%=hhX%x|H*p6YxYEjNuNoy"
    b">P-Z~&w3ZhI+erUpkj|yRSMD6aixTCAql#c-$pRcDZYt3(G*DaMFloP{~JD!v|kc-sOZh5l<B2>JqBioi*nvl;EP$ba5=M=PAr*b"
    b"FbD34<Yr=Q<GW1Zvvf{f`&3!UfocsC_5=uZ-|?voRD%50^~#twSRgd<mO+EM+myqJn4r{S&$LsTkpDL>*+)x5#g0uAu=D7otgROe"
    b"#y}VOo~%l<()HZuHz?S7HKR~8#^RlAh`E@*L<ww|hE>ha1r=vN11v77@)%P3M(dIopxlQk-w2&uH_5vz;+*t#%4K(F|LU}RG2!fJ"
    b"4mxdYVHr4^I<2;|1kff%<~~BMdw0vYF<K>+Xa{GG=Zte+_7zN{Hi2Mf+B)6F!VsbAh{G~`NtF6hOKPAGD4NQBW-UxBxGL+5*V^SA"
    b"A;XBhz^zEc0R#0eq(6|o9=wSce*ecLPo;5ejAH$UeNL**ww60MnGjWi|C-ZBM3h(odFQyt3|<01b(OoawBN(Ey)J|IaU5=UTO8e;"
    b"uu>e7*G)m?CLcN&>J;C`?TBk;#{k=|%DK6+n{VB6NY4-y(VjSt!n{KTPx7KDUEzNR?%7~ZOs>A@F3(ta<fqd!Rj0Yppt^q}`J_DE"
    b"i~(oRGLoY18x(FUWy37eJ5euwJEG92q`dIif}N`06esO-&*lESJEV!i!JcE#5p<TaTqIOWAThk9i`=^hb-|K_DU~Eg_<ty^|8&`q"
    b"Uvx<5O$GB&?F+jJ(W@>G2I1uW*b(HrVwDZ$Z}2q~H;wfB6{jpri~Ob%uc027D%qI{3-I~R?UNrsq*GVF`>^%;X=<Q(^lzAO_nY{<"
    b"5jb*>C11h0{Y=(h*-SJ<v}>WW>;NE9k#Z|#44(W!RY(pGX&NIyvqW`xFGQQj@Q>}sj_OF7KBfPeU^noz=q*xubr>hgFh7bNmjJ|&"
    b"%t4MSS9O}?po5@!S2@95>j!2L!s=wA)r2DopfWEh#Y^oeu>1pQ2~4epakVpq@hDa^LBL-GQNWeaW-VrxGYnMPNSxX8-6*~DHrF&f"
    b"Sd&GHjwNMVmbV~QAoF<hOnSzNA1D~7em_ieZcToPv>b@LcfnIYJ|OJ;NtQKR)n@`uTcd&<Ly1m?$z9!wh~O(qsY_0ETNyjWUD!d;"
    b"AAD7r$>!fhu}k*fOcse-Y0j|R5LU%`O#2(aTjDMqq@)k#v^B*bCSHly;W3<;&)$bsCBx$kHRo9E7wKNRnZ!IlKehgaX>(u}QHDbn"
    b"#ZHo>v$xycp%1O=Gmp(evLWHudNZeE$;?v1a7PWfAz%?0K)d^}^ASu93|my+CF3`?%dc8M6pGsVE-)?$dF6X`?49)Y;LbN!WC_8b"
    b"RS=K8x6N!J;;|=3A}GYF9P{y%032FHR9CtR6SYA6zgfPptkEldxF?C#JzJN<LqhaHZH8R6jF;QJV>2a+_2=egPRe=4+CB<HY3}=u"
    b"?@ek<M@8ZebGa+!Lpoc=odg?vK)-WLnaPE4-@~9UeXnts+8woto6mG5-MeKy$<wr0#r%!s&IK5sm;3GYfThg%sZb}z6h)i!Q4(4W"
    b"fZ#sxBW$?XzleO1X9z><OkJ~?m2m@E2Zwsrn0^cZYr)eiWOIEqT>U7WktT8SDh8}_1Gix|M4hvw)Q`4i`Q{{o45(a`<vY~odtC{+"
    b"@NrleJB-NIp@Ws*`CKMQ-d9>vr3#V@qhf*7pu3gf$=vw&1)B?>-6&WY*RSsm`&}XGdSm>tTUw3CpZ)njLdVbcc3}W!XB?)C{`l%p"
    b"B##PJETE-@TkL}Cal&vmS>RQ{;tP1GUmiPi(7~;*P*1&o=Pg@~R;Lo7N$5+Sm0+gtXnqJq2F7ICvla349JWNjoAx#Wz$?%lR3}1B"
    b"yOOP7=!*m07!gTH;`{t6>TZ&QsrzRoMu4UH8xXrYt(k6Hl^~f7eHE6PDsq%kZ@m(n6j*fPgQ3ENW21{mUTffj?KY<x{?_a>%flY("
    b"EAM9a-0Oed+vTnCy%hvK3R?4A1kDJtEcA=Vi3u=EGx{NRf%QL3Zfk|BQMe~agQ_-fB#87M_07#x!SR0@I^&U~=Dk$iuyIyVoaBrI"
    b"cH@a7vykdv4U}^0SVM+*-N`KjpEKjw7&sCow_FpAjyV!LOfl@&-t5n|<#Vg)_c%%<r(1GjWA+I-W{fP@8e|Bn%L30`L+YHmGkN+o"
    b"w$nW~f=vYD(r@hL426Q-X;ZIhxEik%y4mzBkpgmQowuR5akEd<{`@L@5FAtna`jD?$@{e7`#AidrHQJX;$B#k1||VNCzr`RuMZ}l"
    b"CersukZSs4^iJcK+S&r!P5`?;#>KX#W;_n#o-70kzS@x9Y%{wc<T!=^1b8N^(8Z35Y&)x*RuIyQtInr+ryeu0;6Ieqznp<XotDAR"
    b"1xLNOSVaM!NOh0xKkzoC>w9=6+(9bZoie;d2Am<V;Ij~h8v~`!(rG|34ctpJ76_{pLEkb!9GPmCC0+dE)Yrp>5+;30r{x;*03{1;"
    b"ypy@`Dt)Bz<88b^u?BS}FmRRY8ogzRYLr7gZQv0}9sAunORABEeml~2P?yjbFtn0NQg;vuR6H1U4coGdO5DlJ!fq}?5}tvw)w;K1"
    b"T9v-sb1{cHN>gGsXCfW^3gU$3cz0NB%TsR~itkgL3F|Z}zhTj@ceBthl2Cm{RdKxaN?mTZEy}Sr{^gS%@A>@P!zWl`)fw#MPYenp"
    b"8xpBfKo6e5jNHJWIyAvEWp1vQV|K<QDJQDVR#G6woki!~{tn^Rk6gMgi9N@NEyD(fmxbr{0@;awoCKm&L;P~~8VG@`(Qbh=t!Yv7"
    b"`i~%J*HP#Yv|9t{(=%$`zoV~B>vLjc`pH@vy!|-xNHpd;U$RxGDxU`^4r2-=gVZg+*WHZQ|D8v%1<OC*j{kc_=%RQVpgmin2McsB"
    b"Ntc@}BU6EY`JbAa=k~2JJ7sW?d~X)uplkNceTids-oxJV_pPz^<Mx)e_=yZ5`~A3lKf6`K;A;OhCngGutIO};PPs|<x#CMO&E}6_"
    b"iU6d^;B2|AOl8YQr6{Bp=yS+_E&l@FYmk6X?5#3^f?$$h1e>Ml0Sp-dgyS?WV0_w74|oxEr@S^-QS@V%RM;2vpgC#xiV<~?C>j{e"
    b"f~aBJoz~m{*z!m01?Jw^)mf%~B$&~D2BHe<#@t6wCtlv2mpcNmcPvWf(Y|j;5jM>ktgk&eZbmCpX!$}O0E?!X1*<OFaiK32Rf);%"
    b"54j1##ljDEI*{3OAKjWvrOZafBK^oc#5}iIsW2q~XWU}Y=R44WXwDRR*wDYED^Bc~L>&Q_xRo;p&Kd4L$amY-Yv<uzh>mvucP<-G"
    b"dZJLBwVV`dE{i!SF7^fODH;}NJh_bXh^2D*q(&X%-Y?Xtx!X`gzHRdid9D&Qy@_B{m}T2<COL<vIo=iJ=C2Y)y&GyqG=`~BMi4Wq"
    b"O4HmTU}w#N{hPDkP0`jwC93=g0oAvARB7b-)2>d|*hN*$J>(<eOgvVU+AS-EhU%zcu+UW2B^TOV&Qg`<W%vYeEL{BcnDumPibCN`"
    b"<A`m;+EOq!*g3FZxSQ%LXfH97{wqdV_Rrg{j<gksm-~QQ-1(F?;B*Ae+8Rso2Yt`ujXa=<R};}`lbBK<1GAd3hfV{i-3{+Rm>_^P"
    b"xG`#4+GKcXsKOWB9;On1&X_G~-{;w4*&2N?NEj)FLck}qzmox*fUBrQyhaC`*z_X{PlZu)!l%s?0tw31y1BWD+$3?0zRkr+Vvyyu"
    b"$SeceQj@2_d#`w!R8r**&##sCBfq3wstLSuAk6FT?t$93>VNb<EpFl1VZYF-1ltyj*@E`^m`8oDL&%vraf@RJ{@HZLEyL<RV3<@A"
    b"qZtWAT#Yh2+-AjUKl$l~Job|JWWtZ_ZB^>Vqo$xuJJ{YDayRTunOQnm_rm7wfhCQfPePMIQ6r2~(Mf25dd1@kQBQ%l`_kE<#J73P"
    b"N|+xgGL)35DO`pD)*P-6>BcJ4ba??IMmi?Kxw@S?L#{`_*HRWhwoB+gY-2He%mB7p9|~Lw(()(Xcht&=S_put?Vp+Y$Mm2v6^j2m"
    b"`+sQc<Lt7h@Cit)RM9hAj9U-~fy_Cx9uUyqW46kEZ|(mvHoM*84S$)(Q=u&3rzPaZU{1FMS)$3A9du!-M4iANhg~I9*A5ACN4-ed"
    b"cZH))0%Q+vsC|=VsaCi5hW+6_vmS{Pqtr-aOqtR`o#Q&Kww28P@AuP=BEh2ba|UwGh!#!mfYEm7>dhB)7((gKP{ho50iFU?X9BD_"
    b"?Z_|s%5md#7*gd}ait2c&(<VSHJ!NIu)E!jdpz9HG0P(ydi_1=f54s+gbd!z4|<;LYj5G_cu)jHZpS1Dj*o7gH>fc+Ek#&<=23Jy"
    b"#nIm#2ubi82W9E{DN{bkhd5PIgjhQR5e*MJILS2<b#dg^l^(~%Jl}rsf7M+S2u~y7gHq3R$h6erSK1X-8<Edl8?>*g{g>f{P0tve"
    b"$@p<1n-6yKE0(TP-fTT{V-_kE`{!aydFZyuB>gg}zKHlXFz2!f*oyT{Cb}Q~;5I#zipTgj{CN<kJkj|Q7iFLcOI}GD9;9I9aVK~X"
    b"lX@}W!P|@I3M^17>uS{6<`P~!jXGl}sRLhs^cKeiwBpTR5xMcrB4n;=%$U@MuWC0gm`ISD#M88XQtdFI2;9P!rG!Ak?%~vqg9!Rw"
    b"0ZlK`b9*GHc{yE!gB_SPRt^1g7f2-uqNDBMEs`AbH4a%qcfN8V1KrgaV$#_~AhVd=z2O+%0}GeIq1_wwyAi##fj<3QHBn(-43nm*"
    b"M`X}PztCwz89gU>R9e7aie-#}Eo<r|KJE^<ldB+EV6~39=2KX;d<D319c*i$3+%OkWyrt~JgD>k9~%-K0($LccK%ZNLoH<S!foM1"
    b"L7(`AK2hSQHEOZB=8bOv>EQM6PRx$v64}CP^*P*+?>?l~LT=*u@vOioa3P<E@NO}JDu_<`FJyl^JO(L581bkJn@^^JJ0D?3u&v+z"
    b"jaF4$D(IWiT$8~=3{pOizD+X;C^T|2pnxwu&fp`17bqVJ*=iXD8#QQHkljt@+6d;^6U-z+$iL+-K`?w3V@h%DZXk6AeAqHDK!?o)"
    b"OQhtM`HV^p#%a|hzGjA=KXP}0+AgL^g&j^urK?V=7j`|tl|luix?&0V;>s8p(wz2rf33$@d352xVx;uQpwg@9IEKGVaUhg+<$UTT"
    b"O*eYhr(^8c^5(WaP4JORQA%#J{Nz9a@I9s9`iR{o9*h%^(fVDS^(?#5J(mU`e!SSWHLrAk(EJu?`M=}g$2i^kNR}F^eg_nSmAOXb"
    b"IMqsjw`~Bv-5wpXwh@0(`ky3*`!4Zg!Zq%ptm0cY#eNkibHHaA)9Cw2W>96@1Nxmr|Gu)i36LhD$c|UP7Y*}17cA>eaGyk4dcoLl"
    b"3aZ$8%9?}r7T~J9(XA1R)RQZ*c9{1`)wFcGg|=u8h!r*RT%G1tH`7x5RQV9xk?q8A9QGhMK;RHhUT-qlBO4JDHN;8RzSZivw=$P9"
    b"%=UL8C7(&N{@N)K$tZ;PhHoq#;|{XEQeKu~(zylAas}7*D-5oO(K|w1sSC4j*)TZ_*=VfTzQVeprWUUwMRu`QO|8M8FbH&zkMWi+"
    b"D{I3Diid+ra`Lh8;u<&aVWJ&V118DwRR=izgI=+?5RlEPjkRr{NyM{6Oz^B?3BLjXmfTlK^LbO_4v9br)j>QeGB^dr3#84vN4Sg<"
    b"ZpI5q?J;=?V~!^1=-55xkIad^QJTSm3Vs}|W|gQrH5R|$E@jwx+rXO4`WC&eTvKd1^aS;_&H`!H4Wx(88L&9i?}I?Oj(V}^Z0hNV"
    b"_Xu2?gkd``R@XwdJGjm)xj_LPJVjgbjElu<%{46N??q&?wgWN7_n@_UEV$!bW)fxf(B)gw)Me9Q1t3sKTO;e(_W&Ki*Dq$W5<k=;"
    b">5NLYi811;OJ=COGpTQF#g6=&(a5vG{j6w9D{u{hBadVvd5AaT&W_=sfORv?Qt<V}55%j$x9vi5F`R9OHqomU5E_jov)#g=y?pEi"
    b"Hk?>OgX=}*S-S5<M95~yvV`0M$Cl;O@WbZjxLJ?oOli6NWsltEMyGY6E-VlX;LEN{)Pr_`eKokvO00tF7d^9K-z=$=Uu+PP_)(?v"
    b"!n)Y6$dbUd80;3k(QS2Z0Z%$q_7<Gw9&Wn0yTq^b!b<Cn5RGlUu2BmrC+t!q@`!C1`LN!bZ85;qPST)qBQh~#yr>0S#N4+sPms=t"
    b"N)4*_J_fnbu_;>ZY8lq4c30hLH_O~+>~O%ZP7X}76GaVydT7-R{lvW$NK!8J<uq5(RQogRN%7yPTbY$lX;w<l)+H<K7|~4ZDt>VT"
    b"%f`Tz5#NLnvAIr9&NkNj^0bBqttY6kzC$OZl=7`szskgbRs}U9?2(GDHL>4Pa7}xPN%I)T<LLb2$9<x)Nc=7(Ri~kY<1J)2d`86^"
    b"Cp&Gh-1&AA^M4E0H4l_>q!niGwMx`oL+clio4NP<NRbJ|(SFs{#Li%`5Bq2gQ_j|;@*Qc?+9}GM6Fih@bMLUCTt=$EX;mbe$X^1$"
    b"lQ1=yS<2u8`$MN_efa&E3-&|Ll$IZkb0!pd7k}ARy%{P{6yK3Of%=Rtp?GDqs4TdN$zJk)6t{QPWc@cFC>LsQ#8I<DBLuix(A=gj"
    b"38u%5Ds$W1FHe;&)=}Mpuwf|g{|XhMXnc#<59JlwwFL++;HX?2mlfiT1>B_A4h*h<%CcH?IarVFm9Dg@A<3QRvUqMO3Ic|=F4;bU"
    b"+=%f>zGOT{^9q6*`UpCH;sUF`?U`)Tpv`^zo6s}mquPoeRdQwu?6|oRi_Xeta&d9BPv6|m6|oiBiTO>z-6;{j*So=FSUM*H!s<d#"
    b"ToP@hsv8^`+w|3XI*&<H(OBv&)%*mFE6D1fTfpCQ@m_VO3Ai>e)&W&65$n2$3d2TkNTu7=+&a5j^ETN&HJZrfnUe%~t~5OF;SD<o"
    b"oZi($^=?w1{jVe|>F$72S|q?u|1#d>Qic<^K*r%Y{OeXA^?-AGH3^ifjUl6REXmur;%t$tXw#JSEx<??pHtF@Un{<gs3>a+5s{WB"
    b"APU}Ud+D1t%;*n?)8$qUmgP|vCSD(eyG2PJB50=Vu$<3H;m<{jEfBnqmWdk*$*$G?pDgu*`fYL^2wEC3+EiZC3p>-rkb<J6KxCkA"
    b"KQgP00WXG|N01fzqPV}#r=lONQ9vRKMfF%yENzmCuQfml*2z_O5(A!vO&0bC&2J@7eo9hNus2S1vsPUC9$VpDUj7WrUjC-&l1X6h"
    b"n(98YH(*WDfC|Iwgf@ApM67d{el}`DjfyKBEf2u+w8!b0$4VP8r+&W{WrbsY62)9v&kDWquZKGMQ%m+7Iue%glr-_1mx;;mgVv2P"
    b"%q0)-NAxLPN5_b9p?Ib9Umislv@s}|zzYHj!X>i}iLX&lO~fccjyYv^A{m;DUZ6uHr-k7`rVg$+U;xi-%+C`d)3VPXKIQn@$Z51J"
    b"iw-6f@KPnKd3!fO;=+Ier#a1OjFbzWSzhwbs~|p%)3E`7BgK1l6zug^V@jjiHu(#SLrcQfM8&QgjwF-^ay6Ra(-)4Tqna#p*yvkh"
    b"dk4B<uySFDn~Qv-By;M@dC-7q6iwl48~{6Pz3UWH0vnkt#+$~RH#(Zid$Yh~+3N2<@}|P1zZBTrGf+29raw&o8hHX;7@GJ@+Uvq|"
    b"*ucE8NHWO!a@qA0>D1eCZ__8lkZC(j5u{Pj!h*EDFXh7LPTx=#s0})cCe|KF0odcBO%JAwSmfA0;eP48Ttb*&)g$)gsYo%%^uhD7"
    b"-V{C&<}X!ZrU?)4#sF!IO8|KlDE0x-4cMO&4rJ+8pkQN_#m{w;;S%Gpf<tzXf$Z29l|c^F>^Kd3oz2IPmfnM2-2UXWWUlFW8(|5I"
    b"i`i~hYA>n05y2=wi3q{eTY@ul4IVr~9WS9@`Un*MUM*fzF_S#K$N~H-=1BW@59w^9-=?B79+!13+`N!Hq5MQQahKRASOd^X#d#py"
    b"=l48m>xq1R34=zTl#&Dy>eo^^OE5+TedOOeP_Zq<B4=kthY5uELD69A{P4%IV*T=Jn0t!pxVhew<**dH%^4LUuS8&a`M|a6Q!cT0"
    b"V-{`B5yoVIKUyOjR)(P^lWpTfiLG+t{*>;YWXMPYybF?FG^Lkr=~|XoP|KI|KQdNj2<qT15N?kWm0XgS%cl;Ot-WdfryA!I1@>6$"
    b"nWy#rS{oR)I?`*rIXQoXJ!|i}B_qq5vrbaThRX8^31?SZ)$Vkjgn0?uRK=UtoY%rmTPeJ!)tXw!_0P&g!Yt8a8whuXNZCCMzZ}9}"
    b"+Q;l94l{0SaM{TSes3d+0Ni1M_#c>;1~o2hcB1l3kt1Sv5<9tIA8X9e%H2&o!SJl)Mey2y4fbHbQdyL$o_K$H`b^CZo!d}Ir%DWW"
    b"e{W%A3GmTz4H?Hg<x5`6SsHM}&JBljy`1iyVYY6*lW;)rmsnHUZ;R3dS+B|yWRHYovk(@19$&p#1wS@QT@URuwp@n?HH7wapEM8x"
    b"aRDjZ>&~uWE4Hnjk9*(RvlNo9#H5%~K~S?Php8b90#+y3n&fNpg`h=|*eaYcd{TfCYRh%6<3rjFxghG5lsO%;0bPWo%&Khm8>~WE"
    b"v)tb4l3sA@k7vdHS(y$A7SHlX?8coma^Gi$TE+Ulgtmp1%`VQZhh*L8JmOg>xvx@+Yuy60w#aI-bHa46^yKs?a}=V?MJd;>@%v+>"
    b"kJ&N~Z1}mpS()4V2UWIL$T6g;tSTy4BFY}Nd_LpWmcQ2{2|BS_X|M@HT>AE9s<V-mkW_6(r-U0TtPi~I0>pjiLKFSqT4d9G6!LMc"
    b"UW}%nARB2jK>P5~P%=A7^7Rk>wxur9q8#>C(9!&t4ktGI%-X}RgGOwYKmbMG5lE76>o+WTMLhz+5@?9L3r3xt9~G9Oc7~<{;Uht&"
    b"@<PXtYvI|mtMQ44A0|g-u<ht-B(@+rMa?-L5Q{njeyhUknHLMBrzthdDi3L!JKdHCt00W)%w&s=!j)i>t3gd&>7NCBoq&6?Gv5Z;"
    b"sY`uQw}t8*6w(}7tN;4ub!6;HLmgc)Cj_Znk%&sxOS~jMcou%JN<`PrfJ2*>|01t~;JtyO8<Q^TodD$V#oEPt*{x~NjBBNye?wlx"
    b"ItoCl47NOeJ#o2PXgV12l?-^}WzAu<9tdp{HwSk^=?&EL7SP=r)=;{TTR89SdciDNh~Z9rmx~@Pj`DRdX9xPyThF0Wcm#Z-{%8}>"
    b"$!_-SaRs*&8#6l<9ARy0W+NjVQa6X+WPSr+s&e)(c)vs&A%?_7gw}$WywsZSR<{oZCGB`MR`KT<0KT|;>!ORz^qHu@GF6*-A!ffi"
    b"Hr7S7qTwZ7X0yE2>%QLE>g;re#jPVX{G3q+CJebkFU8!fAS=GrW&`<+#H<}^7OX(bVXjNOM7BtTVso!1JRki-n4!oRW_Z=5e<GQu"
    b"Y9Gm(lA0EiJ`)?i)CBu(I&P|dbvZCzQ50Q;G^o*_u6L*nuWuB#yAk2IZdKoc!}Vj27Qs%FALZBpJw!@9cS5~q*v~QcGsmcg_@I;$"
    b"92=B4Z6ixvaR@T(7IeHNtaR93-jbkBgGKE?d<RK0h_ENF^ybplq(#tqQ>^t#v_2Du5;XA<DCZVuOO@a*oszl3&CzNqO{+A$lkilq"
    b"jTl_@(?s)YoVQJ8Ed?#hlNgwE*3D!t7j^lEqR!e99BPxF%Ah?4XDFqL7a12ims}98_^KhdI087-F3v;8#`f5T6l#$bd&Hd}BHNIo"
    b"diue*;}TS_HcK6ev9x1fsE88DyQ=)GthajBy<#9bea(up6q?sD?mer<m>PpPH$w4-d@O2wn!B=06#1HB-;0TcN>|r14CN9oWEIRK"
    b"D6qu6V`F5w>F47K=3OS=6oYo|X`eq9fN0yL?YXhw@K<vQCwSuD9%ZI%%od#9_b#%>vP|pzU1YNu?B<nWc2`#*o>>ts4Ai<il2Q6L"
    b"3#w2XQABeub=!AbMrb%av4R)CcOV&d8QR|2F*)Y0;0b@bF1KU;$!YFu>{4`n;}NPVyxnz|xv#4^(@y50vCS;?>_J%d`F^6qC!u_="
    b"GycDm7tkwgAM6DwhI4RTforaHm4cLt-Mxc7^)Q}3Hp$^u2CnLai7dhMAd(_WhU?qPIaFTtZ{m-+(C=yUBmIPpsJZVf<)d^q1Cdi~"
    b"TFw9F#O`KW;#W6d4B9TQ;P0m_X=gBzGj1S~r&G(PMMyv1O?*2h8~LR=%~9S)uiyjg3?f}sFnq&0{lQi_3fJ}-CadH6)ViSCo-??m"
    b"z>5kIsu>Q{M&EF4N7=Jv2zU_#C)Y|Fs9cLI+7W06Q_i-C|7QB5{zt<*;l7^#-p=pT#An&0ig4HW|2k)7?NHnmNSmr^u0T$@eiRMW"
    b"^mcomr{d1Q+h1js*(SbYU#cq57V0}pq7oO|_(Kk|^gfwlbfkqk5tJ(VqrZHxyFBIcddkT_uirdzc&NajscK!~dSTmfgIe5E>i+Qd"
    b"0!T)Du(kh2kC809N2fS^0QJ?$=7AR<DNOYQ{o}FG_h0s}R&&uUAqb2J1na4o>9XA=pE$PxZKu$5(jVm~97}Ls)JMZ_i;9axXGKl4"
    b"Dz%%is=J$yl*(sVx{@H1$3Ukx;mw!<VW_~U3%;tK25U^3LeJ@cV(kgOd!g1;<Bc4kPgnsS#p#iZn4h%}Wh}=yqWVj~=BM!^j5KFd"
    b"g(3vNl&_L}le#OC!l}Gx<)O!Sc}6}ZirVdO4#DoWkQW!xPTJbHA9(VnM_u9Mq3tv{ER|9D!5+1eBE-Ic-&Pt>BG_}xS>6&6k9~!a"
    b"%LUmME8|$`kB#_p0ib!VOZi9*s5_yLXO-F)PGHV0PU>?QhU(|;PlH~mf9c+BF&?1C-hc*7TiAdSdrW{;=?Yr6_2dZ0?qN=Yjt@SU"
    b"H^uTPBu;q653l3SBw+C@FhqnSXcj~^;Ej+>_p-l2r2{0vXdsHtcDx}A3vnH~0Lbu>8(N+CflyS=;<z6vH_j>B|Ia}U^X~Q)W~=5#"
    b"!ra0MA^CFoCu<CkjkM)c!z07aReJ7dEV#roz6$;>z%nLjqZ0O(7_uh*;6O+8l{7ZDaxbIPWToVj)iL7Oc?I+gtCoh%(MWxm_1M>9"
    b"Ea|9I^8J#^5LE(bR_ETSnTQs}&M)oQJSgd<Y3ZUaJM<0Oq(P)`-d>|-++@93_lR?(lgg^-u>&kM_@7(III)npCha>}l&}S#K_9(s"
    b"W`?_~W*A%w2@@inpH<bQtOENyp$J-hT-uhM7a~bWN3(*-zM~-(UOH5k4gT4nMOOQIG6cN*IJU>zMcJ#-X?DT<ODf#2!E^VWDF#6-"
    b"HW6ht42lu{pDIP`ic3w7Tajm9bUlJGdu<qlG~~uLCJ*z$Z)94_uY!Je@sa>S#fa0(_`WzY4;Esxkrrn%^(CSgFzcvoojGh{*fhZ&"
    b"QCj*F3rH4xmY5<(Hy;^<Oez^fPSt3U;H4nv0IfV+LKOb6gJdtr68bvg!Y@|kc>t!#4w)=#r8ULfzC0J<NW`QbnSc`^k*htaioOPJ"
    b"vyXPU!l#^TI6yL-2L9W)ceUV1C7MxCv1Eh!O~7S`O9jw9r*!z94B5I*^o&jcHjij^)kZkWYDSk%z^$MsG{2ZgILPF|1pMuXd3D{Q"
    b"X;@<Tikn`RtRS3J%qwqx=_t|Fcmf0o>Hg2~k4hSHm>{ct4<9W+(lpL${KpJVHNxF!Q;0IWy^6hJVKAbbkni4xBp-ZWi1>AId#6f%"
    b"|MI*y6<Ig0&k9*QSD$ikqV;tbTjy^%+b=-Hg_&A8owP}UKbtMYMqaU({+Qn2HmIw|B+4ZIsZCg}t1n1?_-6g0!s`?Yi-zUgHxJw7"
    b"t(JmGZ0y;M!Fbe(Lx9BOl(JssS`RXQMgP&9qo(q2<6Xt+GL{UiqOd<+Wq(Rk0%e+~*hzzj&}I`;M(S{%n%i`DI4cyq^Hsf9uQv4q"
    b"WZ<Pz>H*a`Clf@;qt;~cL)%oR9&WHyQ{G&?ayL;p73#qBPhq-|1fx5Lk-VzQQQP~3f(tPbSM$HCdh(O}UJ?=zGm^GX0&lK=8632E"
    b"1xKaCS+leGG@$E&1`3-2pkxXjSs%z(2|Km%GG4lRSOdiOa&dKiSU>a9YDrKAO$c-%RJHNP6Va-k1IzJj<VeOp)B1y61eyuK*1N+-"
    b"v!o!96)BEVy9D(+hl6({-=&2_QGgC}&wE4UwYQ`Jw1VbRWBzSL#`NzBDgVNfxHTV3TJOFhCg70fY%P8cWfq_V13RXB7bSvYPa^-0"
    b"Dwn`pb&G80|7>7c3sb|G&#276`I}%lsHKdoX+esuNsy$^QyY|!*uFCR*n=94PCHj7U00$td+oH#0c4@D^*?tMkjzvPY|F>QBIFmK"
    b"uW$dAE~xDU!Lo5os&EtV=C7*#u1_V1*tCKcPo9!qrn;ef>o>2NKEnH)<IW(kwenqa782x0;y~T!EerbP6!b`}U<9>3*UuPuclvXW"
    b"233Z5W8Xdz-lxzR+koY)`jS@S3W8>&bqA$he2jMF-PWWWX6wgdLXg7n3|G7+u=+R}LPA(*xl~(n+G{zecjCP8iEaLJ3#o)Wcb8RY"
    b"hgiYbihq{9HCJ!<f>_zN>{PIe$GWQ;k-%N;+do^2g68puf9GF@ztOkH_Mpw_Y3lr6?22q|)z%@9Bskc@Twx8IHN^KXX8kJ9Ah5_$"
    b"<&DE47ajne!({kPD(r&lRi4XxXf(K56&2>;h*2P&P!VZ{&`wKFRB5Gn(HB@K+HV&}gF|k;PB`zU`t16tH9-!QLfr5ciSikuy+x{p"
    b"F)s6g^L?usMz~!7WL8Ibf2~G+Y@d1hMod7=jf7$)CsBoZAz4DosE1!neE6^EU!=+$7mxXpPp-Wg<zo86FRp!y_wPE=gts@Fb|TNN"
    b"aRU5sEfbV_Ca|Kj4HR-zA;;Il+=N)XLakFmIvVKJYZb`Y(Dh-X=-0L2#sU#tWs8;48va&bR@>ttLfcJ&vdrSNBKo59+M30K1rzqb"
    b"8!#cy3(iB+$~50_fIbHFNiFXZUKe_n?)U4-X%5xs6llVO8-HHu$X9_G4mDRtcqBgsg$H)WNAGMyz6X9C87CB-&8hvOtn$9MuC=#i"
    b"{M&_*pvX+KiWc=%z!{fEWcgq+^B|j7zDXYDBIS*HCbHp%A0Ni!KC(>sGqB+pqi-8-2WO}tZX8xQYL9#c0WT1p#YwsGvORbfRE38P"
    b"=7`TWSQ1ZJ`?^694H#5aT&=M;d1!vhVhOfar`AdOw41mH^5^*9Cn@Mj416dBzRttEx)c)W1g7*?sGJ!Vs935o=3l!G9{!0kSH7@_"
    b"^ff+DfZROH0fBp<USw(iJwCy(T&~<;{gG&DstaI|=F8+&RNY9T;~MTdI<q+8N@t%7CIt0o?2tR55eh|yE8=%%Zgw}YyAAH!&9>cG"
    b"KCnf2y2j4)&CuMNF5b5@o<Z<J%)%2{*jE4!7yHZAx$z~6k*W}mq#-1Ch;ve3(iguO);v5qe-u$4-`|(R!nms44ZdhFLP{%-=@1p*"
    b"$U+Ibi65vhtt&r|4@=vnB53_KXFy@<lrJqrGr$POS%fR#-Rt=B{OXQ~`a@4fAPXVG!MwzQNaOb6YRu6yUuNdq%4{&Cb7%3PwBPuO"
    b"XCx^DIsj0rkONGV=DTvrW2F|rlg&V5bB4VSc-)6B%W|d1`<?PK1EE|=rH^_xI2Ig_L9~)R(<e^(6C?a{N$^EUdZ{YS4*DreoMBq&"
    b"qO0@}SPY!03DXxd=lL&PV133EHp>bB#3Wvb17UL0MO)I>od&>Eh$%HQpHLOqbc5{wkT}XN1wScK^7CLP@UsD)#j_{k0e&b?_JCk="
    b"b$S3$yp+C*v#g?9Grf%yM<PWfL$lJvhlzXT3)WvGB~<+QbvUgKg&Dm}C&8(TC7#T#YuEp6{XtOe>f_E^MaJ{L_$di`XY(Al_6vr`"
    b"SIgWQ*V=1WTEF)mDFOh$(~C(l{eSngrE2BLrRv@6Z!X6|Yh+_#u`lZ?Lv*{omCpRrI<=The0u=90fhP=Jsq!kmL~~CVUg8siX`-b"
    b"$ch`A5J{I{gisS{gR^~JlCE2;gHVLS8JkQUvZ@yoRp63y_!}1&>1-VT3^j=Cf`h8-b$<a(vkO*!<VE@EyLdq86_@iaVc_bzMXf1y"
    b"WSR%R>}+pHZ(7yBeHte2ZDIzOV`47?EnUg_0b0Q=$Qy~H!1}+b2|X`E+%SiRmS5<qG39BY*}We8oP-sqvpKYfum>rCi>Y4xSg<fk"
    b"5U79s0w_MA>QyBWIqC)6Y@?=ne08W31qRvanHp&C4djU#qPITposK_JAV~k0PEXn>B1vu?ilH(h)1}M@TkGnx1a{u2at_d`WruE`"
    b"aT{I772m(pxMe1|9xRNL1<d^X=vEj=49bB#nPly2FB_T8A<Cd_bI=6gEN%u8!R5!#Iqr~#gyO7zl%??)0#jp1eXoV@U94VFG@3z4"
    b"lc#eQ*WsNsCJmMh*ph*ZZgy<PQKEZ7!Qfy!)>{t5`Q;w6tAD-jTZ9)RxkzO0a%z!F?EB_0`OQ5=_D2HdG+-kzdPqEmPMZvIMH5tx"
    b"3f%fM670kZA{cTN#(>*e^8OnDls!mFlRREFI-E$KTbvZlb!6Ihw&U+!5GvE1xJKV}43WE3hJsc7pP<Dag9rw9_AsxUok5wV%4@I7"
    b"kN7zyoj0I8bNso13{6BCm@g4#G1RaY!W3==WweEnY8gfmJva6BXi}9UWX~2U6_L5I()bSy5C+1RDx|?dsXd8rMZ8|&--Yo|Ova1*"
    b"tgexR=j)a)VWFuq*>%A^xY+Am&}+mI`6s|8U{{8INObGmB@tcm05SL#uVkR#GlWlhV%`&$91MMuTkHaNng&g1zvEar{q_HMQw^_2"
    b"IkYpJ6k7$xoJl_8+?rig&OjDyfN3PUGkbT3u^avxT9wnF&2cFS=I;emHjKF)e_-JgV-%$P<H=jfo$%bC8I7P|Cn|Fvt-z^AlFQKl"
    b"GffX2*H^@}Y9s9kE_+Ded4Jm_+y7|#!Q}6C13g2!EpWuzLG^xsgZ$}9%7?3m-uWo9;syIqf_maVkjE^}4cPkgueDr#bh3kgYWNAT"
    b"eKIdanX)_2%f4XUtUT7K>y~VvtLT4Gda`gMymKRE?qaJbE+eU5y~P+oQ>WQhcyuV5^2||vX}IAVG7j?bYGelaG*s0ih1@Ltd27*5"
    b"t3nUVcXx!qy4np;E|<LOCGZX3#&;%x%KnjT=D|ixRU*x!i1q2uvNtB0vEYuTRi!LqVik012oaigLT&bOk>z{%#cv}>*lE#62qy@z"
    b"CamozjjyNG4UyDG+mZuwA>Nwtd%TdmimMwCL)9SGXbDclS_|&<4+fvK-)l_1k0ydQ1w?bA+$2-!D9~wZSB@r`T=kV1XZ{AY?eIQf"
    b"zE<|0#N50mG@dJ3DaPDr$NJrPtONI9&<h-*?$5==;k+iKK=Vs|6a6f)%>|r7M9S=n=-E(F?NJTlmlVk?+N4<kGTE%=i{7gHu2M~D"
    b"vFGGDiRkdLLj_gg6iALU{yB0z_RL5>rnzusYJIdse+`Zbsed%JnF(M2w97ZW#^wk~mQQLmBJ#OPBQpv9(QJINA!=mjn_c5mXU8(7"
    b"Dm*W-m2cv;fP1ieZ~sO`s$4UWJXLF6cGX0vYKE0PO_^}g9?uCLCuJxLioZ*?u%@ge8!RNU)Vx}7IFq57IwNJWi{(fy1ys%jAbP-("
    b"uq|cjsP#wF5wGkinxIp8BotUMk3(d#x{8PtupfMo03s+f8N$$t!A}1WkYRxMhY`CA|N4Y17OTfa+;soy)3zC1qABlJ&ER=93v`Vp"
    b"V(GIs2oSw;d;z9ypOE6w7||M1(t$`-!vUW8z=G)+5XTl0Ftqe60je|pc(+cbx^H+5x$xqe5_jAZy-A`}9xZ~UQ*Ee(^RkPQZrK6&"
    b"iQzhN@UHlXy#oyLYQ8o+urb$7d1Jz8Zhk-QYo=M{^scb6=e(PQU~t&S^CqCrSt@0Zi|8E`<L?m1+N>slK8ZU30j{qPIM2bDC45Ml"
    b"%(exrX>@-L(eT@hHUV!?*ryd{IPGqifUbsQHR3ReoPYDfr3Uoo_|WJVB!e;vf|>Hwn`%(VSZ)kmq=Q_L<q@jH-kPk94k8A&RbhLV"
    b"j^l>H*p{J4TVn6!eSJjfNTD~%ovE{Xb3Y=qXS76tM~3lJ+3nbVYM!}ld)2PkrI=Qsa{>6SlL4!g<Z2qPN57Sz5}@PBe=$K<2uSgm"
    b"xRxRJu_glSxoTl-FH<<OF8vOW5`rU@*7B(g`y6}Dx{u*ND&Mt{1<0Ld)ClR%1QLxIjk9B{lNG>#nwROVMc2DL!2$9ma;?+9z%Z$K"
    b"FoucQXWywG=vW=T>o#4vp;uDVF<R&IJb1{OXTl6u-*n6rEo#XwY-P5&%*tAft67^l(-$uCd0-p*jGr=Ucw(iv$>J_9!S75Dvqq<~"
    b"C?%#OIUWQf+ZkG7^Z~m(d(>C5@9Nga9O~F}&B~{;!@V4`zoJYxhCQ8Eg$bLLk>|49)kc?SIDj?=pv!cGBY4OlFB#sVXn4X|oVU@R"
    b"L0>2kAx3`u%&NmNAG*E>v1#AQLZWG-j!NNB#k49p@=oX9LI0m3qX#1_bhiw?epeQPRJg0Y7Hq&1TeoF_<Yg-kMknV*#J)2`sfcn`"
    b"kPhGPkK|aT__lwS*;aHlTlinmwjj5C^+Krp1ib1f7CYe&%!oEXYj+#j<VT+*azSPSKS+S?6R*cs|5G{Mfo82%vmdS~{u{{gEegIP"
    b"Cno!BzJ-~y8EAB_oLCX$g<3TxdWi5tL`5G08Yvy}G=^oiV=-g{&H8uJsnGt7{0xS`DQC&nN{;A3A)S}FXOim|QnygY&9MUuXg|WV"
    b"yqD!doeOQzJKmi|rrUgD`X>N&kn^|Jl?WMUvp5BzBDRo22%NIM0R1S7vA9H*pg`Cl0c@+)wgJo9f^twD51xqm<#$uETO--tlL8E8"
    b"C#ESazsx@@f-KMZuT|9%d0;}K(0cEWstY8_7;dggWP6CF9W|2cxwrRm{uY1x9S49>S|$86VU$4XSLPlj{%B!N@IG6v#rR^CY_X)e"
    b"DtTmLl$L&?b0?xnRJYI>S$qa9?r{2f^GNDKBk4Q}jl(%R0y4B9w_XDNv#awZ&^V)u@jSWZzxqke;fIAWSS_W@@g;$h#;WiIwSn8D"
    b"6bMZ7A>v2k$A+xhbvR*9o}n-&i{I1x%*X(`;TpZexhF&S?&Een(p&?&Ld~6UB6c`<ic<v7uo)2keO@&A7@M|K%R%Y)9wR$Shp|h5"
    b"mV)Woij|uD<WX92=;<;r+xr2PuO`lgVW4XyN&FqLl`&?Aq+Q@IiSvmw?@A0n%=L96rijuSXZIsSB;N~m#L=ccb%8;q#RAiDZ|^|V"
    b"Vf)hHif@*|9ho6T>DOwAaPd!nVY-2jy)d%MWV#K;NHLDEaB8dlTAuH=!vYnYwHC_j{ZZydHT110BO*nam5@jqy|f-SwSh;p2gu3@"
    b"Hq;=szhcZPk0eFGtVt^g%Rjo4$~!UNkyt7nr3m4OY@1>&^aCLDX2GQVg}rsG<14<K!L?w-XHE;xnyLs!U;0;^*+4OA+H)_PF+V)Q"
    b"<8*yX-|ecA3Cg=6WGy;BdT%dY>~c|MM){dgG4lnW4^u%t;ZCp8ABNGZz>&A3$7>r(`s#}hO3xNcg}zPcDkep4Og`daV&2P>zRR08"
    b"YjA*t_o)43wLZ39;x#%L%dnp5q#;NY3=(Cr-QCsZ3J%+AtsA_vdnWC(93V`0(2yzqF$$sQsfTkAgOLh3!lR}x_SeXSZ7td>v%WX#"
    b"W#WtdVbkE<y82ftci(*e{c@3Jc#X>^enG|DZyrf}^U3|LdVKf)!*)Ek`kM@lr{gO^Xhx&T=?#@fn7YGG%)l%{Ifh~jm#~>ui2Y>T"
    b"Q*5YxI4h0zVNe~C)WB9b7=rYE?uLM)0{frSf*gffYmH`P8ztwbdo)47CmV%H>kd{V@;_S&juD(~BQ$KQzV6_~fAk{S;RC6mX2~_B"
    b"My%U5b}YEasZrbmEQ-#fN#;Tk5*O}JL4*pqsJ0VXy6H8sB~e=|Rj#IyI`QRmtlP;gR`PNHf*X++57uy1Ik7DfR34~hAQZ^c0~kc_"
    b"rppvz%$eGYu;20DL5?ZD8Nf?Hm8qEF8*~Dc7L*f;<2&pWDT+P$aY)6Ca2jp1z%>K92C7)G^e6ibUYi*VU&?ZBrN-tMk=-RTdS58)"
    b"dZU-f$&f9a1EeY{C0~-yedbX2m>;fv8buP$p9KmZWaq^jmTRTbx)5&*s`_17x=J|D^K@~Z7BPAfria<$ac=ihEb--+_q45=ez;?n"
    b"myAAQgBEs)1vTQe7FSH%e08HXZ$;Ha@A$IV*1CeUZFXYdjYU(#DwA2r1l@VNg@4VN_pSp&u>nM`MB`rh;6vAM^1ZZxd_CdBS@xiU"
    b"qk0r&!}%tQl+08aph~78FIA*t&AMFsXiJv~s_?>p=>z`~xOL3&7K<1kKf9UkovO9k8CErV|D=ZU85~88$wXr{iMHEE<Q{`8(zNVU"
    b"<yb+VRM76t0>ogG)Hy3-jqEC;bNoU?X5wr3T1i(Q3w)g_4X)?X_EK{zw|mJ5Ru@QkL5CsZ<C~Df;0G8ORb`mO7=k?KUd2fE{^s3c"
    b"@;q?4k&6T4#-7atj$*QeMxlnvLR|O68t6omxWHm(WqBu(H~WoWX_+yRzWQ7u61(2>2W9vI!-B8)%T>M8Q;p*lR=th4fn$-f0jGos"
    b"c*2tx9>YS$-P{JG!V-qDQZK^-tl(<}<NJ^{YSUwL%y2ULAt4t(rr<gR#C@0Pk1_70B8{4AO*rtEDq1C=obXh-#=<C?)1NQ;iV)d@"
    b"=F;D}sH_4u8clVR*IeGESq}_<eQa~d$>?FIcD0OgsJ!C7%T@nccrl4&NyoulN_kqQQ^15;E92IHIpbKuGeDhv86Hy}XRKgfW6}GV"
    b"!Q0&|8F4UT-wibyfB%NL3%@8z_B`*Ffl}ss)Y%{_vP&tmnA4AhR!@)O-Y+7DZ`g}tNo3c?&IiP`P_jM#ur668RIWo4E3+yUMk8aE"
    b"Yf+Oug1>_-&3-qf1g#2w^N1oT78Cj?1y!Ok_<v7-0FRwTjW8DJ)+^XV={!7nwC#6J#gwHKiM3&R#aYh_>#TJ1|A$~?`mL>MMWq@R"
    b"t+t!3ad9rM>JjiqI?f(RlIsqQIdqOGf)7^Cl^K`!;j(u}gKNE%%VDfA(OVB!ZObU=S(=;-qmuWnq$kp0Tsqu~T$8NVLO6xc1M|5m"
    b"Hi;al18m(9vka<3NBb|Bj$Vs)NMC{@_M3$2o`kch-E^wJT`YWQGF%ygdO*)1{<_E5bxf<f`nrh!WK4}JipIMls>M#e6(z#C_o<!{"
    b"!oX0mR#fe;v+_P<qQ-RNs|>@z_ogHX4JehYK^WbfKwy_|2LT$_yzB~~d`p#b4GR6Il7<_$7rFavS4_p`=^=$+O*NQxS!A|JvEl*G"
    b"cCB@qq&bL*b^;9Ski-%&3(6O8+SS)GI-sF#32|ybPwoVS_A=&DeAY3pvJdjXwo5Nm5U~QYp{19(s0O6Dcw(WD&8bV*FbIK0d0Q`m"
    b"m^v-RW!8KPZVn+qx}rcyAeQ;S((#YoL%XnBlCO`Dutoh%U4rz<7V{(3S7jzr8?-&W!C(4zvXvH>e>SE(BTX=sHR5z81s{lAaz6t<"
    b"h&Y)nlMgObKQV#KjJXammpCYnu!DceUG;DiAipRlK+i1iZr0OO+73&Rq4#&7S2>E-fMa`@Gi@blNbV{Nn7q)T-`N_jnuj=xh!e!a"
    b"fpn`JIe?k^occoI>@<UDBwO}`F+m!8C}A*Sk}&&TE$hO%3bDM%#1FfA;R{y<$lRuEOST#1@oPPQaG{R)>n1e%`&<!BDG3w$uO$fD"
    b"<%-vp6;+K`u%eUrKgGX!0~?lGJ5__jV%WK#Gl`PxBI9<*DGF&4`5DoGT=dF(;V1m4(J$C;wD*aW$jW;C*QHTJp|H&@r}!=icc{O@"
    b"B<bZgq#I|QJ5Xp5-IWD{enpopkSTUpK?AkBTOL}H>Q+aSR3PgsTc|l3Dnwd>tXiTOs$vyhJsd;ZUGAQs6rzLPf^Hp8%8;wcNkKL3"
    b"1Pf0_Jd|z4VdQYriJ%r#Md4)Leo6e)|F-s)ZX;B{Tnm=4`~dHuz^8i48BQmq;Olak1Cuj7qZh*1hTg!v8pa<)4crNm;=9em15WmW"
    b"2MzV7RXXs7wyl9K4qBA&A86!U%p>L&mD(g_-p}rAsOv-l&;{z0{qF;&gO+hy)`UXx`wzmV_eQu;(fZ;)4}2Zv^OwGMsg52N@JA@t"
    b"Q-Fa7O^G?bJOEdYj3t4wDhF9-(_M5@U5vzzR$)2L%v&GAN*`BTp+MoZSQ7W_aP}5#<T0}lR93CoU5El8h~!D!OdW3G?`>GkhLz(I"
    b"=q}M;KGXI|p(Jw4&1if^P`qvV6lSh7DrU66d?b<oUYADnsJ)ZSph!j0s=N$#JdlFa+d{J=6{M#-e&g4UFi5vKbpVZD4S011o_WEk"
    b"AfzWOZdAcX`5)Z8gt0Jyp1hz22kJ$$O(P@-xT;gC`kF)fg^(|Z=e<w8e6*yP5l80wlm3sI49ZR_i9lC(0(n~zYL-2x@#b3Ah>E&P"
    b"*G0eceE`L}A2|D5%28JkWn*0{ZGTUQp?=H6O@5=S%k<?Pa<+hK7+zYlp*<OFuzx36-F#G9^cdqHubO{pB#&jrC_%+0M^L@@zPwkY"
    b"l-di`Vv)9UyDBGYnAEWA;B(50p?Y%uOC7n^$M}){lT=axM#9E9SLIn5fZmRolj*u88vo~K@QJHT&l@J(zkjpFy@{&YSt$qgG!N_W"
    b"BWF5$`xFGr@$HWO9!A|+qEmhQS*=}F#T_nc_)_!P!8){>*yPdl*(tKqq?!K4m;`Bh-(W@!__pTpTCVv9LpfI`(mGSw;yHtc99WIe"
    b"Rf01p!W~m&XKWWha#cw;tyrhu8Xn5Nd038)26Z6wQb-vOL-qoxM`Zhc&j?T>rCQLM<KP@OWo^Ya3VB=en(ZAh0Lq*8H`LqwxzZ%{"
    b"7*QG!7a=>;Gp&&z^y~(`HC+f-v6&mescK~CTLSs6O+nn_s_QH2Ob^H_`^w*LV3Roe1D*0*`liA+6?w9b)Rk@l3c~;q%tjHf75<FH"
    b"36<1&lVHx6Jl2#ug)MY?GR`h{5rF$AvWll<9fn;l%0;F_iAz7#Kt9M6P^{Q70b7(3b)L5AE|qV-N<7wbGVvDZXkmc4?3k$zvraZF"
    b")TVs0(mGRC_(I+W-B$jD$6N6&6(X3r9gL<gL;ReW8b6yi9Ib*=CRQz1L5%*Af!HRsM2<jp^w5(BY_ab0XPjL0s}9vRl+7kvFZ5?P"
    b"oY%FN(1J!J^d$|^VaUSN%Bm&{y6af@X7YGN3ODM62y^P-`}-<1Nqc-etAjpt{mMxECuDyXH-`GGPx@I`ZsT$Rm&7IYQiWL*BEf7e"
    b"G=Kt`kIWTM3_Gez#HwWGDJsJ2Y4t|7K*cY7y6%aRj@7aAS+swTisk3q9Z)WMe+PSu4CyvRTs~zUSRGe_(w*);SZNeRJCLA}lza<S"
    b"bK*$fXTU<wy0W_cMXaBQj#430CXT`tfmR2}Q8=GYW%3}Z!$88D#nj3j1vE#(#%K<YEGsen2NQ$<b;|_k7t`Mc1|OK{Y$<?lw9HfG"
    b"*Zkp@ol5WNXH*gzHDd&3IYjb5I7KUgnxpaEkbPd*O~0U6`nn_|?2sO;9itrFw3E)GpGrQA+N^+HnW8Bp*CJ!nV|$#0)Bkt$nfkF6"
    b"@PMu3P7tL3P#Oisy?wul@i&e-NX0wu86qRLMJ8EG)5=qx%nK@yf_md$rZ^3|PobE!vd#e%Ldzn;Ct1gP>{bJ+n2U%aYgme$K>urx"
    b"ZU5DhbG1J+n2*TPVkG&WHzI^}-CI`zp)4_r#Y=aTnC?>T8W~uo`c0));Tae)B6Zc!xE`pgINF2#S}B3p{DL)^*OvP}ZRHC4NVq$S"
    b"bg1h4sf3XoCu3Iw?0;sXjK}<iZ<YtqLZFa5$-VsDqtx-_g$CyQ!VhnU>?>tpspF>LB-YSaLcerc9t(ixxr<5trLH`ZUY;W3c-dGA"
    b"ScWFH_^UQcX6`9o1!83z(0R9)593@<Sb;+o_BgiZgE+K2h!BXz$lzl>idIQbAUI9Lx#kJq^^KE!b%Pnc3@&67L%FP(<a{=(t3a8V"
    b"nz0K=4S3)i+Qh#!IY=JOvboRk#DXet>^7^pRStOBHYj>r1?@C?u~tLoGAN`5j_W!IDB<9E#51OpT(R2gMPk8F1jyvi9W;%f%NGN="
    b"fHu{5RbW=C$YhC<?<|3|@Ag{7sNziuu2Skqmp!_%l1Km7@Q|2BbL>(gEN72AtX4~B-g6A|I{>{W{=&!`6M4M0nNfvk)PIe_S0b$2"
    b"#Bn=}+TP}flm<`Pwf46>1>qoHwb0IC2GWvhbaru49EO`@(=tpuQ>^8>VY>?Ore&|fxp2P%hSjWJiSvV@$tu;R)uR;@zrk^lA;M9L"
    b"lw~}}koaVUrxu$8mbl8a%;~(w8T#Ua3)o<$FG{HK>!3eZ3WWR<1hG-G-zMT@Y-pUuj=-ADkO4n#pqMlZ#(VxRPkmoF)E#gwBWHWO"
    b"*3kJ?dq?HjkRax^{%gS0V^XG;a(OO?38W_L9&^}vAUaATim>lV$b}uj@<zpe;ebREbgsp?N|kkcK`1$5yZ>X~>zmoJC<cU+<+T2o"
    b"*Vy||osW=QHx?t77a>#)fnEH?6`Q0|>&+bUo>HU(BN!O(Ugr`I4}&#R+G52R1Y5mV4Ow@8^i$ananyaB9Js)iQ-fNe&?ccfrTthD"
    b"<(i1Jg!`3E<f+>G;5MED#X{yNBD1odLS)p>E?Zl&XNKDEa}*U^38RE8vUpkEI!C;{uM=T?^zGJ0I@&ngu}-t4i$b9JCx(y0!VqD0"
    b"b(-`l5*I5T7iBaPy&N`ufWe}7{f3O!Cb0yk?j)`Tb@!HXE@^HUKA5<Yd5OI6C^t*#U{jK5la%*4oqRkFr||awMd9)Jz@h}<?3-zh"
    b"KOSq?^PVz>A{8cDpO0mVQ<=mmVT&S%J_`2o-Fm;)TnZv0_DTmYs4NpQHnMC!G4#~0dHW5#=}0I^Hvt*^)?wt4D@`rDAymU8kpYw2"
    b"-njsV`wJn!MRlTp!>LSkJ`a>)nFDw^c4f0TIh`2mad+{$?D+ttm713`aUJ|Fh}?0O;+4O3svS68RS6#Gts(MN1)>!4y?m3ga>S!u"
    b"r!7t7A{XEQ>)PhLPcn4Qyrz&dzcm#KRh*7h#-F<xK4-KCx{`IGBK|x;d6X%C285gL&SDmk8jWYWUk~Jhz(odFh`r|Rky{7+Xng2S"
    b"d;FUSH;J%jmY$OfI#05;g%+WGJ@x*WNxS$s9}D?3eSp?j9TiJ5>>}x|oQp+;D}S#&8h#s+BhjMNR+6|p+&2Uyw2DINArze32x{s?"
    b"*Th~O6P34+Z-js<R~S|7*+S-Znh)_@Jx2pHYA<RmHbY=04w;FI!1crR;^ktd6R9F7HAy}xbCTmlrw5s++?NG`zSyGil#*=(6mqg@"
    b"YaQ~!@#^IdR=TkQRJyq2yfX^AJAawnA{CPC1A}l@ug4D`(P1Pf#(`u{fM}UAKv^SF(V$uCnRSsME~yYK)~R#o4tXEXypaiYpuwCd"
    b")IuhnE@sI5ZDrR?EsWE(uFYdBYuN7%wa&@Vfpx-wviPuk)n}gtJTvu;zm+9N%$sXrNT%%_z)Dh>=A%|Hh&?#+QWVeL|EWW*(L?b^"
    b"DC?LD%dY#N%e-ujGUE|gq!5Q9IB1Yi8gV}{e0u`J2NznD<9NQ3Cj$$K<XOS;S@TWYJ9CUdZM@O%m95_=9Chf^wu1h00uy#p-cV!Y"
    b"RPog!q@OeAhq;i1(Xyw?dsPi}S9IEV`M<ueL3kjzFgDrPUm$Ub`Wbb*gGn8t9*x=?k{4Ou)FVMs+T`FB8Z7)R%;5K$3!_Rx<_!Bx"
    b"$_U1rAho~K9)!MM)s#Ga-XF%^d|L`WDIyBCwxo3R@1kZ~3C8mFGeXB|u8wPt=_&Ru<Q$xcBQ<A#^5A2|J>=cWe?u^DI#J*kq;4*F"
    b"xScPm%uzZzO=R_~mOb5{>c%Fyf&K>bE9xF;O{_jgRE)I_@S6ty;6LhYe9%g7+Z<E2!aX{Nfjh*@fVnb|1nuvC5CajUczXbTH=7Zw"
    b"gHkGj#k0Z<Z9f*Is=XCp>~a_yDpyDAiQkO|{pXFVLC+Ngdh)ZHldw2UY3kDo+Ml2+{NMrcB3J_a=kD(DbntKOdqxK3p4i=SaXzEy"
    b"Z4U;lZWH>fPIj{oOHuavTU)zC^C$k4FtVxULP-6cE70QAOZq7|?aa`|@8coMkl+oI?7-M{xkjbj*mntI1NN$7LRP5h=&n4>wAsAt"
    b"s2a=EnB)q71Ba^+guV^J%&>7D7LgFjpWTPSSh4Nm;Tuqpnk0d#dsGy3UH2)kE3zugeW*|W+wKjjZ-<FGtH^(!#gjVkiKJoKdIoL-"
    b"oY~X?jWJ8+WZteDU~??uPUcu$?3@`^&+zd;3qHEj4f|o6DWwj8wy{ug-HHP>&b1Z>f2Esy`i;Sa)9X$?j%ID9UfsGgkLw}|m6T;s"
    b"?R@<wBoyvm?#72uis@C!@*wH}J(*uWB*9kjZO%Ihaqwawoctq0EhO<Oxwh>)hRsc<J>%|`FrY%$_5&z7nVw_~K|obl`|){c;)D@="
    b"5aB*ZJ{Ty6%0Lu`Zh{YbBv=59NhW9+*Tdl}3VDTPU-o*;Ttx}cEGX%*gf|v5g+dkleA~8mP?KAEcgiD({-`qD8`>WjC<FAAURT-*"
    b"i`CVzF+=NPPabVZl!_ofr;-q(b`^@$c+5msl0e4-2yBXR?zdFKxF}q3l0i)~#Z7?FHdmhs$`h>E=AAKGSLbl!CjL|c`)xzLtLqR)"
    b"OZAbd6PMG1PZMFtZ}X-0%i=>Y%{>QL{UpG=?q4~LFsB{Cc#U4YGTN`$U}9Ya0o5Y|jM&7CP_ZXSEATZ5Xl_#@{dPe0>K)*$kJuCD"
    b"kZcHn5`~-a%p+gbJTfX?h0$+B&XB0+kpW)hBevjU%QEF-#Bcren4U>sj`H{`x+X?P|M``c!*B*OwZFTmZ=LMH&dF}*_wS&!*o4nF"
    b"`KEe~Z`erSE~xc^f5s>Za<p7&BwDIf_|aKX(36y1_${nAAgA(dG~~)1@v7OZwv@i1X@&wWDS?i8AI?p8zoR}ae!aLnPiO@4Jl5>_"
    b"h~z1vA8zF-m8icO06^TrucpJr6&3U2%<$~e@Ema6aJiD`aEL+CuCUF;S-!UnEH-irSZfYM>*;mb_8Nwb;Gkv32hyIs?wugEvq}t$"
    b"n5By2th%(g%Nfo4Cl{Acq6_P1cuWiWEBa;WRcs`<){8|_$H?YG9<=HLe933X>`T*%0!&nU7rw@a&9{lT$-!onhW-?LvH_;A{Bol0"
    b"g#HS4$Lfzl2MAJ2A(lnUgz5!pEyjrlG}!A6oL+rB$@6X@JcBPjT(X1g3^aE_EgwHx&(tm#^ig%S($ICCf^_kz{_5Wu|3Sh+XV)=!"
    b"5A&1rzF=#y99@AaiW=ZRwUn{iSiu$M=?MBLOdHDgR@qja@%#2D_OQAf1<y8P^d{@nqKO#Qr~mpE`y3xSt2<~9OkapQw*>V|=y0?|"
    b"9dDeEFnkR?c=OWAG7Z9F+pY;CDEIt>pkrAkma~zCYvJ#k&lL)#JlC?5+YqwI)GA!$kUiYidHH1mY4*b{de?CSHWbpb|H_R`LWXG`"
    b"RKx9Ui9X-r^ijLp?~UH7(~+WC#Prt(o@6F<dZe9;35}8&*&&DQG1t(;9b!wfguS65)Y#o4GLH7t(NR&ja@U>mi5#POLDWL*+zw1O"
    b"yRDyEMmh-24E<dmH|xsN(IA@kVU366Ac3B5Fr!yDFO@gsxOyHuYp`z2idIhA+xrQ<qgO?*v?R7NE8#FC(G50jM!KWmV${@C+xgLZ"
    b"&?jZWdagenEYm-a5ZP@-_G@y{5OPN2g>~x}!`XU^O_NJ4^y36vML9Ew<Kw_Zsab-E?|nG7E5b{ED`eJveD7VaBwVP~39;Z85MJ_J"
    b"R3$<h#Dcid9erE!4*{>MhgLT@5WRAv>}t<2m|~jruvb%<VuRYE5e-Ng%dzamG)%aSkjn(XS=1#?*R1o6sc;M#*Q|zx=yvr<$J=J7"
    b"8o8I6zW0r1AeUwSR}R@PLtau<Q-QCIaCa-IX1u$l+X*p7udZ|?ETDb+$|T6*esL78;)=vTvu_EHBf;f8FPI9Y016hF6fq7e2py!#"
    b"3v_F1xb4T+G5a;mu2@Dln_C@TJV#NyhmrR_do$*+!5$?}jEuk^RLEK_gPBrvMi4y@Xkz#4dGij17n4^9jwL#%eJ(;1YG@hSwRd(X"
    b"JT3WJ3`{<O^SV}6^)>2;WNNE=xz$TRr*JMzmk7!-L1d~bF;g}DspaM)QfHBvqsO#<g$^E_Oq|?zn=s5iXN>3@g|P1Bm#~ra#%zgG"
    b"yHngqjI7GZ1OV5Uup5)9Wbqej<`UMf)+cR^Titw4|BO7MVJy^&6-8ibErLy!Cl5M894Bl#DPRW3aF{d+%9U-X7eX8K-B^rM4#+H{"
    b"j=D;=qsNfim1<VoXf5Lj!#M)F6+|=X#D)GV(VB%laYiFYW3{}HTaTY7rmHyIDF!+`564a&)xOIx26y!;ID&Hwo8^zT4g{eXXeaK1"
    b"AjiNN>99NOH11?L0nUc;ykQ>$>F&QU|2rJJ4$qvNymg{91e=FMZ8P`^r;V5a+3&MOmyM$SG745}CBpu%NPQuOVj+C4%nIt-$CxjT"
    b"f0ZPQt3?&~YW<zr_S-I|<hQ~t6tJ}?+fluJ8RP^{U~RziVMhPdvXwQt{lyuVa5mdpjn46~{H(2kWA(So7VrOjFup3!B#GC+5|NSQ"
    b"T&#8y2*mFvNfX;_S?w@m1rwRmBl4&?d(_<fKNKWy(z>Ki7bOMY1RVGdzEqO<C$W`3aOMr8z%Pwy4AOO~x!O8~7h!-RM1JPyytMsI"
    b"mR?F+I0`q$pH^5<`4;kv(0QSo{FV~V%8Dat-8%=#Q?;LYJCXAoD_#ss0608u6q6RN6yH#yx`Cefs&6RrS@+#auZSfsjrU^G@Iw$0"
    b"z%aaI5jA<Pp^zZs#4wbE6Hxww;4rU2m~d58QH+(^o$TJ#5ccfzl*!x?w<W+^&7o7@TESw(nXJ_>un~ZBM9KPtz#WRJRP*v~@ypfs"
    b"B9D?mZ%KYkqaI@ab~LIg>ct>h;e|9+xJUlqpDH~wz+vzMFBo}%D$wdM%bpDzwl|!~b~@2f@kz$^oz)qowE(0uCh;!)-ZBHmxoDhZ"
    b"7^|Ztmls2L@vM4&35^n9;H|@aVCsb&nnZyjl=tNefsm{ZFvKMa`tkt#vj<t(-Jxn;)+9fmyA08-@@|k(bM&$!ls1lht&Yk(eJd<d"
    b"M}PT1XkBAUf3tIp98Jl%R~gE64qk)?B0z8DRB)VfiLTL&zS2k|0_4l*X5VCthVx`=0Sjh!^=1nm#&eVGp=zjd9ht*N*i)#l_4!1s"
    b"vYZ~YlzOVmojt2Yi2@yBnab7AB89PG`#OlsdSX3Xd=Qj)pu8U~qR)wO`Voq6ba1ooLPz&l52?EI37MXp$i!=LLS;T<TCB#)&qiiK"
    b"sipjjxwzA918&afI-IH*rn1(S+AJkIq7Xx$&Z#ebGRsBwp5Tle-9a$z-_J0Cj>VhYLIo0Gnda-a#+84aT9kHArJSK}n-JF#hY?q&"
    b"W*_W<jWGRgFXfbAc6eFM-dYY&0kgao)>==+3XHwT%+m>@^J35GZJq^QC;00B*pS!S*fER8KPxf1caS$`5u>v^uj^K$PzIX`k5S$G"
    b")Y!HY^~RDm5z04^l84KK+Tqwyr+Tbb2@jWw^}&jKi_=`9EUYyTe8NS^4yJ%X1F>)L)pATt4T3M07trtAn^lVy;+CT(Ho8D{3bh>p"
    b"msIE?+H&7-Ym?q4bqHXUDF9oXlSKjAj+uFr?9+~xNE{gilwX%rU#96cY!!e7Heb5lypi^dQ$$!S9Fuepf~nP7QBAQimzEkG2E{N7"
    b"nrcRaE%<>hnO~w9N7)$eF5PJ;c^rz?HwxfW;MQPrlr8>7|9P;gm-YbM=ZE_W^G(&ZdFb8CpHi-zs>8RAY?f12^sYfVpd+eVX=ZcU"
    b"=eD$ZRhH`Whi?fq6N1MH3;#Q^O1mB*=<-FFF+>rD=F#6W4|zdhzb*&LFNc;CaWzRRsq!yl>01RKAvSse4etsVB&#1zG}&VbCr#Rt"
    b"U*Yo%Fpk9<;Y<o-r#=JAV~-HdP#Uxy0GG4HjP2<xnkKh7^MwyR<#{C*nOVg21^utCP~~oYxekkr94>H&Ip<KEWyzn9@(Vz3qwCdI"
    b"=w_Q@Ca|Q2NBes<7{l~My37mv0W|Z_gYr~*LU1fFMcuQJDMnAyvjiDBC;S}ah6rq_vr8u_epwOFN0H5i7MhXL<DSa<5v8-;ou7}&"
    b"_MR~9>i!l)U=dpe%*NWTzx7^>-~hRk{^9mjz8B^&K~E{iV$J9wi)%CxMcb*%99BI4f7RC#@Lj`)eMSVvW*J8U`fcpfubEHiHk8SY"
    b"^YRm5(+|61Kr4vjELYnU>koRB*@I_Y5{3fCd1&=#im|%g>xZH<wz{t4!)YiTo6qebg4?gMJUdCIp#)}S$h7+977!-UXQS{@^)2Og"
    b"S}79;C(N<~)WPr4M1#~=<~olN^-v*UF$uK!O=F9mwq~zf)y5F2y}1Jt&tKOo;I?3oPPktJj{y3>x_W>w?^8J;6Cc3<%MmA-7BjT^"
    b"lPtkG=F^gyH~*v(5g^6@&(X=LO54y_B~DWH;FTlr>J<KwnFRT+>kj4>n~0TW+VGwqmCS)+Nq6`I01z!-GeruLQ{+48O<Y~3)?zBB"
    b"z|RePb}M(zPcXtkQXh*9@b!<B2jtsWOWTJ_+Q0W#*Y!A{pqD~C5#GPGogmzEA>Q;ROZEE)f{Awypdv25Rv;WhTG(ThCR7E@1$rGk"
    b"DwJ#v`|a`*-(!daEHg><e>|fC)|M}+f-l;<-2UXO&Ons!pvCNTp+ZLq^v(}M+(nU7pw?A*&3SkXc5x#SGCY5jQl*p)GObchaZ1^l"
    b"GK#F2ft=rP(KCQ&_p1_yrvCO6tK%-j{0YaZCn|rlR&vJ;k~bZ|$&WyXGoJZoQ$a`{&StEVY7-u{vcQ{Y64YUk8>LQ}fbw@UkZCnV"
    b"fkq87_X1dythdFrIp5vkT~SAeApjP&p7ewSK<|{+YJR{Jj<3VZAW>7WKnnCg46>KE2&S2zOn4PlnVQS+5_nv5we%1ukuKo@7Z_{e"
    b"haegn?j-iWpd3O##*p>_5nn<2?*AEC(7;iQ38iEo35V=3Hi7~T+RhH~5HXfzkHQJpDEj_)BiYrh4?{<6s05O;{oiA6<xj+mp}4@x"
    b"bnbZtrOtUQXDcL(j%Cxx5>0$~RXCL<TMW(oU1wU&J(?q;rGTrj9NUvd0=i6r`3_a5E7mqkss3d>sgAS{afCJW@m%+xkJ}uI6@g<o"
    b"kN}Q8V>Wae?Z#2GgEEa#&++CN0oUBN8e58c5)Lbr${K*{b&Hp=!+~?$HK&73CMMU*;ETMLxMD+0M5)kp>t`<mv12ld$Ah$Qaw9D|"
    b"IUkUBzI?2=G{UBtKoWp$K5$SY>Mx;{0r}P24p658x?R*m=s}jTNVzIC7rlrrW>%vjIZOb1<e}l$*1WxcWi+d7K_#3?^4l*UYW<Ci"
    b"|N2F%E8LYU#K2%%2%ACou8x(78WFlSgDcy<YDJhmws1N#c({q)Zy}COGTtph*rx5z1zGhs@iJ_`huz_px?q}qEpCwdw$oLc=JaS#"
    b"^Za+CY5$rG9Fa-v#&|_N7SWQRpttrprU>=n4k|Xjeo$rhriJzglm{z;Mnf1ysn!m-?{r6ih%J&VUH!{D$hmP=gxDo#|2kiBk!Hdb"
    b"P>#&_R+~0R4|#lF7nLan2qHNJ?W|6eBsFyKCum%><Kv*s<DPvS|3krR^vgxbK&jr7ZCjM%g@<tcw3zE>NugVlkuSux9wdX#_m(@N"
    b"@R70FggL4v>8XJ$4eMeE8n0fe4}RXuAA<WERTro%D$2PD8#%|Z4x>f6-WR2}v4UP>vf(L@owfe)p4m9JSt^!1Vp)JX9%gy#5RmPM"
    b"QOxl=r*;ly-cfw`Y|-R)yL9Kq1zPrN@7bC-O4t)?Kx4^#MIN&`jSG!wR8@)E9MuSF(rKxqnG6X`G)K+#fmTpM5QTXp-u>8)QJg0z"
    b"Q@Z3vfZxzKe~t^|D`8HWHLrH{tpJhlj>{D#e5DlNQvnfdxL_gFFAg|bp_fKR)CF!^7|hUoGmlV2r@#{{Q&Do%f9N~V1wNmkW)3mg"
    b"mopdbmHm^_%zRsrvs;@O`W@~LDvoGX5@yjzaz;7a+H8t1SU>Sc_@RI}Q7Jy2&n%EqaskjrFC1>Pwz|SJ3xYuptATh)DJAHA?KYhN"
    b"k@7Qy4s=0ax16d#{B3{T&kGItfBIfe^)!7$te%uD!$2;o&<Y4yvF}}7cC<Jxv7vD8dsJs8<LU+5EKZ9q%YZ1Qn_8jA0g9B5pgzft"
    b"q^WG|VsmU`2aUc<fIh$SX~cXIHGxd|We?Tr0YG!L*dvd6Wyijt-4(=kR{OPM=mZWk&&#GWWNb5LsA4=jzrclaqVVtc5BKIk>|7Xn"
    b"Ovl-wtP6cmNx;bQ&W8*j4WwQ*9j1Tv(zV}9<|6qw_z_k4OuQs^3a*Q@{1DCZtRvJhSc-ZJ%lq^axGjDP(tgJ0{V>6`{cnT!T!qPy"
    b"tLw9=d$%Q_w=af8EEPLh6kE}2Rj3flUzV0@=MbBnCx_ig{Ar*Wz0jS_uVC!IK93Wi1;=K~WsX-@=+5QfpI*!F9}3r1-5cXovZbA1"
    b"D6Yf&UC5Llo_hLi9WMWzu(>YUiUxIZ>Adqb6j=9I-?IjmB{TS|%<<Fvm;p)VA*QC%Y&ctb*8QTtWpr3K8vgEuq=k~!?yBDdM5FI#"
    b")N{wtX{@R6dEZ>bTMvQz=a75^1w@-xCTGuEuN6;tz#L^4%^FrC;lCwKNwhq6DEp2hZUwO`vK?bNwG<RVH`wIuw;;zSORu@vp2F6)"
    b"F(+YxpescCh~Y-6%g$!I3cGEcAuNRB=tQleWg<_JS{%orsdnT#uCCb>p^@DiL>{X>!QYX3AHOyOLZ?gLXV0&>x`jka7-Zc(`bzaO"
    b"cd__nT1(;(Ezu}0Sbz+Pl^`GSKhO|j$<m0U&McO=ish~J(!e^Xtv~i-ia_pFjA|o=Eg|4wcW|UNvn}XLN|o*I@LS(!xL34mgl(A|"
    b"(Uu2Vv3iDlEQlTiCMUc^r<^c(Xnyq0K5@XEUiEtO6oQ=dsn>ox*QdV8>7_=a^21=}KLvTp3=!9co06%Qc?Fdi+A6ASp#*rS0Z8on"
    b"l@cn17UuzH{8|a*whBCtqlzABSMozP=xtW07U+Iq1UMKi2+@igJz2NsC=d%D*J;zfDauicTwasvV(as&yGayJQ61r&2X;zgyF%Li"
    b"VGlRom9+fA6=AGXfa4ZSzF}F-HC{*B4(q|0$-|BJjb@2`R#Qw<Om^pJ;H2T=Z-c1{dHfsv*iOR-zGdXm&l}t#apqCj90vVea;a0="
    b"5n-2KY62+7n0R+e|FiI2W|X(wi7T;)eGX;=6E8*r(*|zY)#!`>UW-zZDpnlKHm<*D7Y(IFJCXptP?GXHXwiH|Lu~g6vuBZ7-y7D("
    b"6R*U4p(kEw{CAw83@3Z|JTyi#RiH1_5r(R64G1W2M0Ci;o8<-I4rgj~Sw2kBBe&vSE#YETs+YsL?9v7aoL6n13!OJ!``x(e;TOg$"
    b"uAgvw{P~F%&P4H$NnE&tzqsx>_c&f=x8_s8Mk)2;-dZ73I0~C6+$LhUHfPpP@6(~hc?D1e_?o63@!``u<Ym}5lKe*~L=Z^e<r`*J"
    b"EW6D&XJ_*v$qWzK=21XYQ*4!<o{R|t_m$!x5$u?*f`ae!L+2S1lQ#>8XASKXPhyv3c3+biN|Cg3_D|+X(3z@_C=KX{Sugri7)jhx"
    b"smwcJ(FDBsA=$oAKdQuRXG^XQZkSd|rAM{dxZ>Jn)ZZp&KkF7H9ynLG8R19P%8Zn$9^~yK((^Rxw;Jw?Cxh{=H^H7JSrYahUwLdr"
    b"bCL@X1SFvw6%eFHdQ)VdttN1^)|cQiOM=<0q^&ijcvuFm`FCk5*Y<rkRZ{%hB)YR%e55In6OyL58a9g5!={jJ-CcU*C^gVh5<!wI"
    b"?#p4^k(V>7Ny;NHHW=fKGi$#R*|F`l)aPhE-PZN~RmE+ZYPr)$xoR(DXdXqZ2(`+XYgCnMVVJg%P8*b;o8XYRE9uU4DNisdgk~N8"
    b"%xV&Eb>`7c-MrOi4Mz>30R}#Ef)#YOo4i&UppiB{iY}%-l-#~Ci0a!7i8W?InhHmE$8^?C6d67z9K82z+(jA1Pibi-GK@GAK5!Ry"
    b"YidsXqOfz*u9x-OKlV#A@$5y|ryn;IFFtqLuwJOq(|D^EY!$K0TMG>T6a(>+W6KV-N!2KWJsN#G!AnqI+K89u8>5c}5Hkdt{|92`"
    b"I8_fUr6aSzFsHFW8};{>Yi>n&Kmq>XwK+Lod5KhG(-`|y#e^zO7g6gvLDIw)cP*)i3Z7o()u%gK4g!elDs=|tzCkKK+H)4xTjs~m"
    b"sd|mAd_S8>3dKxysItJj)E=j->sXlRITZ+{>q96V(QO>_@FI^{5fp=uG@njynCAp<Mg`PfHJ<v>TCi2TLZh7lxf)O(_$?NzZttz?"
    b"?&(6ei}e|gH+^P(g~~!ZZH<dt<sQQ6`>R}i03F0pQ<I^^_0~F&lf%&lpdRzkDiXiQwS8gx0=J(0y~ZiS|DodqR?90=?f62MOll+A"
    b"+KlbGbU*@nk~CXy=yjgxL#=eqhRzh0S5+g1<7}6R*;7)LL9)gghoV6P+Xc`=(_)hI(eKW7EkFPE*ClTp@BX;C1X5S1BebeK-Bn(k"
    b"qQ&#A0rq|?Z(fi0&rIE6>+InjO@x=Bt+`)e+6GsAnt)X26tjITL@l%2@L3ZAR?G7HM;^G@oxRNo&SIBVXVuOk?#1~g<}NmsuX)Fb"
    b"cYD_#oY)8LCIC3Q4#TY@O;3i9ChYmkn;^o`k5F1sf6x}RYFZDj>(y^d2AF1fKjdgx4`k*1)e0p_4b|ss-cv0yWadrJPE*OBr(;MG"
    b"whVC2Vs1qO443dP9=_fKoI8Gd@@qhsddytOodEHmixQ@pKGBe^x6yKDd_7sk6h^y%0^7twL_LnrZ^`Rs@u1o2ZpS6x9290YTUrAs"
    b"+!94uVj&1~InC_e(B$q*brM1+vwsqnFZ;tl5}<B@Vs$kED`OBp)4wCT6DJ}VIY4Pt$C9O~^v0(ppUdQ?LkYpV?F)|cU3ezdqYIW;"
    b"+qSA0+06=i-QeH!iCIj1G6lSIC3ZDc69UuJ)ybbdBuC3fPjYm4OHOiiv=o!glOw>afG?;q6^>%aR$U6oo+u;$tSyeN<>9xXw#Y84"
    b"-yg=;xfZGE_&Hy~7*HP8J>a>AT0{#!yoH1Hk)P&?Nk@fu!#EwNv^?$Au@*R5N|ZoKv!(iqeXoWlOGdX3oj`R?!6jw=L~9Tp`9`~s"
    b"Z$9MQdJRDw6U4A>=?`$88;d_3UV3#hysL#tL_-?zCKW=b52}>Rg5zgjRkOG1hbMX@VoMM!jo82tL5a_eH}nSiXNp32&rzbG#iP@N"
    b"Y|)Xl<%4dO!k@MwzGYxh=zq+2w-H#XN8%okB2&Y8upAYWS^Rvx?4Fg<$R5PZ`w$wNOcw7a@}d5*Oa{;E1M6uNlwtYWAyNJOkhzz!"
    b"u>5=v${LFl4A4b)0bUpp+<}0Q@l6Z!6DfR)F`j23wVN+au>Q#e8BCG8Jjn(ZcZ3HSz}5eKwgra1;l{dYOjz3o`SDQ^^8Vz4qGq?*"
    b"S>Kj?R0{^yf*EO|BKQfc)z>sZ;!U3%z*NxaQAV#gvX-7tnvt{p)}`a1Je)$K#lM8(-Olyr5Sz$2X{Svoi3E21qeM{!^o1<zHlx1;"
    b"-gN-0pQBy4x@h@_B>iiG@6O2Rnj}3y)F%-2ni!l8AJgkUD55!T>8vYG!(~mW_4Bh>gt79CDjYic32#@tFb6#F(#Qko-T{o5fxPXk"
    b"9Jx#J7{M9YMBmYcANY@*fLdy~3Lj7LnZ0UMeMaV2=qFzuV9pFz%n5r@CKJO3sS%5?))#@!=WourZ=GHVg2?Q~mW&s6UVez`GKGFU"
    b"P_ZaD3U9xRM4nJigxxBW#MKN@&>!4&o<5g)WuTu1|G!R$d4VS;GWSwKy5~)BJh!Z4R#L!tR!l-{26b45nLZ+dyitc$7L9@CvpX>b"
    b"*cD?ag!j4#RoG0uL{U2IXs-aQW6~MBt`y`NK`KV&w>x}9WAuhS??so?IL=tDqQyy^n`w%xRRk}v{do=IOW;u5GCj(i4T#XL#f*pu"
    b"eo%he0FnQ|CLGbJ`w*<9?Gl&QBql6|E;|P`%02yB^{`N_Eb-*ESVa#B^#Ht0x(^6NBgohMd3+31CiSFPsi=74ejtvPnXC}(AR%JW"
    b"4&-&hH<kzT8p+<J*#JWN;O%8`wmko-a!(cpguzHu&RRx5Hc?@V%{%%}{>D%Wii{y;D5V;+gE8Gh3jx5iJ*#oZULqm7G|!^p_@`~u"
    b"nuqT-*<Nl7AZ_lq5{4hG^3z#W>f)1v<*MIfpWv+}_{77q8V`D~ywY(Fs!cO*kB58xL_1JoO1Z1dK?CrJp%q*CCd6t$u(ib1__u91"
    b"TF0|2-wG|T+dy>#W{VwJ#*t$5aSgK1NvVot8avaHHaaB)w6_WJ^_vISd-J$M>OR@@3-HLOAtj!wH?hzg$Q}Mii2fW?>~W>k6h=$b"
    b"X4WJ9-;y$wWo_y-H)={nSrSsMR+~37&_k;K7eCw{jA>xANH}i!i-XxZEZdclDBELmTxx=?Emh@U9raQ})rJ%f#F&pof~2^ye=NlD"
    b"wGyAJUOA@oMPTzR;rxY-B5oMv6#@A>`tUyyJg|;pBKC$6jwQ(El?SbZ$^@GA-JsLR8u}n7lMk*c67J@Ke)>Yym__1iq&ImfbmR^;"
    b"bSaemRb%_OF8wuS*~q#NA1vtdIG$J(AEc!EFXAE{S)E>Npd#$}*d>3mJiS`<&=Q%_ao$}C2bMOjX@0%PH>#1sZ1I?HIeBtM0YZTV"
    b"&sqk24HX`Jf3zifKaF5(VVDY<{Bi8*=rlvDJpEE%qw1JG$8x~JtIU5*@eax5wO6rit~OqJBtl9?U!(8liiH+t>e|F8K@V2wv;SwB"
    b"p)GO?03hOnI}E8D6k0X9U>tHO=fIt@gjl@4otPti8id@k-{@VJA2#@n+2G9+m8^`5SRgrc0gK3Y?>0BSY~V?V(7SPNt5bvFL&^r="
    b"GN~^~Pc7j2rs7;NMI-6iLuj*5mMepC!{#Yiq!?{$Bl0@QoR-B%kzEkgxl!n??Txj+eZqpl?ZlsKJqy=j*6=xM8MTq7=wkf2-J?^W"
    b"TP|1;aZAaq8+E4Ak$Mo-0d)2?PNIb##haFYNLT6>wst4I-fGKKIgTPNwpPwXh5z?7s>#GeE+gsTQZ}FGGd5yutG&ADj#MahlrMRz"
    b"w{KZ`w~6G)3erJtC^dgT{^UX%XchF9Q+y&J$;6Z#=AEp4(#IkdEXpMW<|(4lTgFW`I=cE&x)x)tFABb+IWU1;7*IlFkr+_Y2`jFf"
    b"++T3>rK`WHa?7#)3Z_`+^IaS31Ee6?h&}FP@fRt4+r>mMzg?_7Be^gq;obf9Nt^O1_42p?lGsJh>;~PGF5k;Fl&L=Q4L-@8tjSzo"
    b"DZ6e?$fS9iVM5IQy*Qzk;Jh>TFvbR`Ety_qx?7$34{d0ze7>jZvF7CBdP0VTAZ#m`;ekLBB69jWjU9XTvmdD<<b@@R`RKpy#7VI4"
    b"vmYFn|Ba}F9Dp3exngp!aA`=maf6{1JT1&}os$4NKg7LSOdA$iuI&bIXmNGPYTb=JegnbrdnG7IG?cSr`x073P#SLUt8sXFg`A~m"
    b"Zido4T63;gsnjUQ$eN&23A0Wjyot^A*17{oRb7gpAP)4>5TUG6f&`S~#&cxM^2am4veJFvRV;}pPkF>}FebT&-TJz}v-}Ze8PdBl"
    b"HBj~YE`u0y@12ZgltNf(>WyVI5sz|?FRfGLUy(huKrER6$bs-8ofx1a9^<2}rl>$2q*LPm!eJ@l$?mABy+d;krM%$+k3Iqk!arUe"
    b"$G>v#rk@nnyK%5}S4_iMMv;y)GBO9f^+n3Uod20rDaPL^rgv<=JnA#Uq=6<LJz3I9^#s@uQAvI)n>>UFW)!N0+HMpWoLy+UNHXL#"
    b"#TTQg@*T0xWieqQlVXE$>O*HH0$(2j8dN4m>_SpC-&uCFyf^3Z!3402R++l2{U!d`2vJjxLDV+m`e|XhYqYEqd!T;L#fg%2$@GW4"
    b"S7xRn7Z2)w=RgY84ZCIB?Yh}`dBKCSOPT4&|HuVefJk`0-7My@bd6M^YMiGbe~PL5L&i$+GzpYJjHc7CiF`$1oKI!)fz>iCB6|z)"
    b"NGx0yMr9gv)bs4ZBJ+d0{VNl@^*evZa@zYZLqJ6XekSOPKY6uHL9?{Uj0=vxxE*;rB9Pc^Uo>l(369p6@BvVjizWQw1womOhi8us"
    b"Mfy?KKq|fltGELKU1BH~2E-5k3Ph&5K$=>!>F^_d80O@~C&p8I@mvSd)3T;x?c*1@WtsaN+%*LR%B(e*Se*4l1*F~`bU@axbN~CT"
    b"jk1#raFog)tb`kh8htOpFcfY9*KOCdrv=*}yxYE#zCoHPwW85wj)Zv89y<B;M~d!^If+y;#eYnuVr1{MG-!G|snvG4ou<bJXGGl-"
    b"U%yf?-O$FS4AaIcbW;)U(=FOUJ;9ZmYQsyc-jzcYcjp_!5Yw;s`%I?=34DJnl^8|k7aSu33Kp<_wp8mtZkNZyGMuMsU3mGB)^*fR"
    b"pw!g@kwNDgg?JqSU49O#RQtY_c&i~UiysJR|1PV}rVDpLfssT}ALYS>5+@&2kQ(EKpNGE~p>|R?KUy;iBp;?O3>N)Z$|E&`FbLS$"
    b"Mui~!X5~H${Y_^Ll`gTRuAUVrkzif1c5WM2+{s*YhDIe#*WM!i=IP#1J;j7!i4GUFwVO(vdB|8#@{G5K^M)~4&|k?{c2C;XtJF%V"
    b"P4O#>(N@mt2{1&xvOJ3&8m)00GAG7?y|oBw-$~1-LVva{%1x!zylj8%cIkg1c!#=ZUw450d{hM=gRq_rZWUhYe$uwA8*|*_)8f>j"
    b"Xd;nd2kcp{vPaSWHzH@-3?*_Zmjn`$zB??d9KIgqS%(n3#vT_Ht@{N4h6^x2d}^;QZIqmp<D0ErB6rDzA72u!u_e4!`PDAOQVty|"
    b"x<?>30|P<}sEYE(b=a-O4Vq`@<6v+U12(d;p?m>4`TcOR_O#eD$|OrsI+SR0_=Ju6af@iAeD^05RJ4csvdJG}0dc-2yvqjr0XSyO"
    b"YKnrL4-3W=u&RWRiPwoXr5O=__}kvR3<ea99F`Hx7J**=xO$#E!%pbmRThG_+%8aRDMzW~$9XJ;*6UbTwjVKfp&wsM+54dxMsDRz"
    b"2x4O*!~;fuNl>+}R?#+pcl9q%J?Anp1d6w(u>v-O%6uxAU#h%eUu#3p|0i#8-J#bglIsL44ak{eO)op;di_k<14o$q?aVPweRX@9"
    b"-0|*HpTMYrD<6BGT719BWpu<(lEpMXkWit<AHSFI#{B@%<EuR@%USKegR~J;`LE(Ql=<d<rv~)K6jUQiu<cx3{Kj_)ZZ5;IGC1gi"
    b"d6$?(tw#W_A#cLL(`A;l{HS;QU0&PCf7gA_eR$h8LG(vVA0g=FbAA!$PIJ^=ekX!b#F^T@N_zaKxk&nhaOOE1^|9pvf!*XCk=Q#f"
    b"wnO6vC<5G|Z<HNi1oEQS)dZ<P-{AyRxQ_)%Y!s8kfzA-5dCAv)<z$V)_<mJm&+%UA#qfRG(Wol_m#*m$ALQV*2uu`Et)@1X5GNc>"
    b"Xx)Hxo^xjzi69f>MKAYLVj6K%?)Mt|FfVMYX*cRuf*=J6eJKa}#Cg7{jHQds)eV~#Q#72flP-sxLy7W08i@1m*<+wgmc}k$JKmkr"
    b"^iK(>;3Sh<ti}rC7u7R49h(IFkd)7-aeS%{^>|~KzOox~fKIG;kXpGr&%%1(VMPZ>>FQ`cnVAl#H|s2316Fg`^Q^EJBBDHG(F>)q"
    b"z++OVQiIu_6MC6$OI}wV3Dg6-OCbH2(I@ojK@OKCakWFau%q8)-nOkitoKod1f3A@Kzs&scN_j!5(?+f^OGUA5Np-?p0R<0Dl**$"
    b"6(6myBjx&(qA9xE0hn2CWaGI5De1>~W2>j}i5x`ETYF20IVLopor_X9#)}r|vrV}=nu{YqkE2Xol=e7yAK-45LC3|X1Yt)4ArUpk"
    b"X*ayg8G}aU9e1G5H*mv1G7towChLp>ER!cV&`f+I)mY!?p8&C4RV0|m(c_X&HVFek)GA$7SP6@TELIzZk(K`m?IeZ?sVbM`eka&y"
    b"@O*3^p!qZvIccSFx*1ao#fL`_aqC42HKcncys^dz0cHN^h|k&s5D2&DBvX~`F|f(KNONCXmXCB%#ei!Kyld=%bQOopLf2NLR?O(L"
    b"o?F7^jRsoJ0BIGtjyHXbp^z6V6q3umjMlM^+rUn>&t@*jm+JW3N>{mpfz7&_%-p;6<%qh81;G~xG-ml})KNWi#GT?#ZlHVc;Kz%|"
    b"Vdi7(k1M41oyPmna-vd?O`(*!hrZG{InyojSfXJ}Izz!Ey4qAc`Z(YXQ0N-F(~FM3vO7G4Pj0mk9a;O0*}Vet39_Dm5!O`f{Vj}H"
    b"Of|pe^1|*i<h`XR?;keFB_A2Fo_)m>jLJ|+(kY}ut#&1E2S-;7=3uJ|=)>gUb+3dY`<@&SG;J--z{`MwB4tdHcIq)Wre+*ZXh$@n"
    b"(d1lvU1v)y(sX458eVcRSN24V!DFnTcu*d#CheDp09+Z=4|X{5{+F^T&b0tLI{#E1*eT663n1VH>Bt@b<4yhNw|d7Om;cLgipGq6"
    b"ZB~Ij;j*QTC^xtU4_chT$l)-KH1+VXbQYgWV)6KnMgg&g1DNR=QtwEJ7D*gFzkZoEgSpO~3DQ2UDjYOMJfxsA-s4F|kRSg1!ht$9"
    b"Rzz;`QlfPz{JfI&Fg`rO!Mnj;rv<<hwNSl+JVjeEV1z;1#$J_~GrmSIDK-rMK*(RG0^pRV5$h&$e^2)s3c(~JICg?93`e$cSdsYC"
    b"V%`sqzt_X$7EVMraFm-N3t@6OAXK{sA~TeiyetXb&>onVckzkD@PmW1zYJz)Bx13`1e>#tD?KUH-+(!_%b}RvNWB&yDL_xSO&(hI"
    b"m{<h+r3K;(BVzTR6&(p~=S|X_D?%4ZXeh9Id^|{B+zY&mscbT>)C@X<UCKg9uv^g^9$P+eFDvr4%!F~#*L=0P3GXfLU)(fncPV^N"
    b"KZ6clc>#>$K!?J|<=D<!A34o9IPT^=9mcky4$`wt-?iwzi68Y<6vTH|>w3=5ZwB3zZt$y99FQQWu29VEuc4Yj6Z-I|t`XVAvtTXA"
    b"3^JfbeSH0=(MG0ltF75!Z%MV6IeA04U<U?uh-cXIXsW%Zab!$D2}3>nnr*FytpSv+TvuXHHC*0Xju%Jug#jxxJd1@f)3i;73Pp9T"
    b"&Fud^Iq>_XWqDkj%yo|aX`~^a@)_#ZocDGkeAlUr&29c+nzdhGfLv$g_F-X?Uh#DKlWA=Y@lq`Z!OkdQe@MV&IjG$ScaBG>qVtHO"
    b"lu{`?!;ePI*(bAm_E6O%NIj;H)vV;xegfyD?W{Hdwcf<3<Zwk0!BBVRVA~Kc10SA`TVJ53i%w<TFELyQ60Se_3B@TV&H4FQh*Bb7"
    b"%HAhZZX;|~PVfwDH`3|?E0^02GF&eUU|wjG?aVk=9jkcnS2iYYa~_MSW?U_)L~BkEl5Xs|Uqgl(o81nMfDxvRfn4XPU#kno$_OEt"
    b"1`{Ija4y#t0)!Yq8y;zt2+@CY0r)Hn34_n#RBL7pX_wL@p&%52%`tP#Bb$Oa@?ke(8!u#IgMV-<htw~wHSYU=7Y9CUcxoFmn&t!D"
    b"u9-PbQZ}2Str(BswlXX(DfI1a55r^0nk~Q?i*Rbw;TwZVzo8@&{l1S+HoDAwK8)1m8i}k!)3=io-K*XcZJoeZW@WKP?nLeEyS^*g"
    b"P=*hgNnF?^8+)l4EOKgS_EZiVq3Y9=I!P;JRl?2c3J%26&2IQf)2XN#ctZtNvFBq~jQp#xcbS5dIu%*e^L4?SNoH?K>8%x{r+u_D"
    b"RSakCZtO=>o9uSWDN383tr#34i!9IkXae}SSNDE{Y{@Joj`CYQ&4jpseBmoMM5`iuJ<34r48=Gk@x4X@)II@VP2T<a*X{#2S_TuV"
    b"FO8GJ!B1gRxh-s~kj#*Sp95iuM!YcL)F+4wc+|GJ?f!a@I%ZNA{<}ZF+LUe)2ZT4Ms_^q1bm?tvi4E{#*|OtL&`rx860JooL(6fa"
    b"o`K|CDKH%Mc38U<6KQ5u{v+CN=RRt|c?kfdDH4%`9chf4K)4T&GmhIl7<!JpLgTigfv1i7iqw^Jia<qbUe#|ImpO`K($>LA1<JiU"
    b"mrc5EKBix!NZs>r*q?)bH2sF>`4%6$JZa^~CrTkVBKPc%o(5+aj>L+OD4s4*D8jjGA3p0)p!c$|3<d7AvwTPEqP~tA`pr2``5(H^"
    b"ex172lm2>D=#S)TxR680@DB0IePyW$#bi8-!2jk0{6q58#mAl{2B7VoC(Igv^b3SD#!Ei~A_;`N%<>z7zA#J(Dp5`t9Ie!HkQl`t"
    b"mg$9<S0XINS8Yhh8~z4Dg6^9~U_1f;8}3AmUwczAs;bY3$t1%(PPupwd6A$65(%3dU6r}(w{tMc%);Da7x44{EK24oN&SW}5f4vr"
    b"+D)n3>VWt&F6ypdFPCqnqxixaoY$S(2E)U{*ZIaJ<TC@tiSo>wmOGANJE8>*GH31;)>ZQ|hy)QUfEYe+BF6%E&Z_9Si2^g9!E80k"
    b"Z&QpM=H{{yq2ZWQQ-))+Qvk7a{>!cZwiqDjCiNs%M%v~|kP#)UFuI9_=i9W-6{`kNiRZAC3@XqtuKSdzw&5PeRe6C#T+uj&e_)2T"
    b"j|OoLW?qmURubIPUON{xTW7(&X>UozgiHBIL41!Mz%ME!An?5U<GYp)$|Ikdv*L{JT*W)5$7*mlhzwL|uM#h=)L=DGK{%K}$1c}e"
    b"9$NFmL5afxQ2D$pd}zu8VHAA*PJEh)o-mm64PdbdVv6jR>e!x&0C08ZTuGKD=X3&_xir~CHqzc{z`{7^l`%EE9`}Gx>hElISGE{1"
    b"VO)&YT@E)kDOA>NdA%__quA-~<2>yX>jGUa=x|!(58~&bU{!Y!Ns2Hd0Rg`LYGZa+G#jOVUfVHl_VnzJA_L4HIlRwUa03VO=+x1R"
    b"MCZBmkKdprt-X_V+c^kDyq%fC#WE9fZoy=3<$hP)FmoL)K-^j-ngfeXd$5^P(Jzv{u8W;20?_QuZuNbFi}6tu;l^tVlws~Su(Z{M"
    b"vq~Pm)7O8$_Q5_ng#<r7XXtQZECoXQ)3x8Oj{MZ->D!gR6TAphN@HhnMX4S#c$UT*F?~?hD#%=Ok6!b{6|GeIgcUn7DDRvCd*YDB"
    b"I{`4Dk6E7IWmE(U5A{DB2B&Egl;`8D57SG)SX`-%(F6I8)io~U$$`Xd#G~pe1}9R{kU>v*Lpf?T*t(t*I!o@*-`19wXJqlg>@e>_"
    b"Ox|g88`xHYNv&GFK1i2DH*=Rk+aDl0oE_yrlram4ReCNMV00BBI2K&u<8AMrGaOU4T#lieR`lsu!Pm$Dem?>cp|pw|6YOs5ONuh@"
    b"AMCeH{gv;m;PSHXA^;8NKN1&_GPt&(?_~lXmn;THYugG3Jo+RjAe=3W+Ck-boxEf@W*D%A{oR2I_(c@V{3CF>S`@4JZesfL#)H&^"
    b"y0%N94CcNl>DQ{5{CBi=oA1=nL_xGpVn7o#${`g-m*m1VHM*EQFOG2yanWJmEEz6Qf>UC4sCvRO@h%RZr_;sKuQWN`k@{Qid<)(Z"
    b"(=A#W^c6FZ23nlBTa)?H1>nDilGMHjaBrhuotO{OHIVkYdiG_DDi!oAc*hc5cGp^akRW;Xod)ns&L~fZmL7*;gdi7!*WAk6R=6{6"
    b"65i2Yv|=Vd3~`o8_+WpTfGz{I(!LLI3b1=Iu^hh@4@~`Aool=EiMpz?YwGciV!v@b%-o(wGrAbYNXZ>7?r}dw!stdYUT^+k-$*^8"
    b"m>s!94Qbepgc`ZCWV-_wot|>U11b<RX*9_8L9Ox*k=bqfBillU`8o?P=tMr^_n;@r%?OmcKOWZsQl+Wi&b$_^i(E3kq(sA_n^vsD"
    b"I@lrMbrMcWgQN<A!++ZzJ<eSs#Fy4>p)L|b8tA(JiG;|_AT797(1Sw_UM)0q>zYxTGj-I%dzmvM+ZH1}MiOkF2t+IH$CuItOkKTJ"
    b"5l!cf{`cRP=_QMt786OQ>One!q!M5LEsIYY4}J*Y*68xNZiPWYd30OFC<EKCd4F2Py-D;%9?158=sb1{0$AxdEA{2j@pq8bB1_TR"
    b"aa<rARjMKIPy$G2WJ9VfeYMB^U|X7}o>T>p#P6|trWR_O$K5CU6&C;{FA!mrpclMJdbR}cCIt^O92m6=jtEf~wWfQ^Ak@d=Q>{m{"
    b"qMG1{cStPEY6`w7a>hA)Hgs41R`<XXtt<aPIYEmx;x5C%vPD;}p>YvS2li!1?!m_5s<sy#g>BJP{pDW+>PBp~BK`RlZ!^!NjSw!+"
    b"7nz5Km(@sa0g>cWkj?TDrCHih(;ptVsx%I{-i$NrU3U8ZmQ94S<tX4yvC!u02sGWsIe}d`v!8O(q{&unJ-<?#Uh~_18aRR|Xm3Vk"
    b"7-;-wEDK^b#l)JDDb~49Z!jX4t{?5I8~i7&<vAReJ-<TUslFk*d!FWrGfq$?04uV!*dIB~4IHSVj7iyf$FP`Chxy#rh3qXZjc+z8"
    b"QRAEO*gP}{@A1JtD(9u@QhnhX7KD@e5`!j1Q0EiV=vdN(YYivm>lC-KUFD2rvNY^<HOPRIpUg`()GrF$oXQ(FV!$B?inLqG+nIu4"
    b"N&T|+j4tpyTI4k93vTe}aRcId&Dd4P&@V-qeoqZfYK;wms>ra=)D;=3T9k4awkJMwDiI&MIyqL*Hkr=2$^e18qf_#*v$-E}AfW48"
    b"kUxp9*E^}8g(eTLISIEC^LOH1WsC370=^SUdf^`=P}p3F4>qr@Huo{-{MugP+0Jt0a04GpQR;bpA6Qn4>^hSf{>poHMqK%$Y5gRZ"
    b"bY4Wo48C>x@wu0T+IuZnN~Z0riAR19=L5oVX`h)zD4sw5$T0S%J%QkfhDs3FbZ5yOd&e={_B&u&Pqo~X4oN_oU}rjkMz@^*bniH#"
    b"k-VT6`jWA}&$zIh*Rz<AbDuXei!s2ad@T?fWE0T1cW?`Y)RdKp*6oV^#gsp`i2iq_konTM8GuYNVPEBSqMI5jn*E)w>S!X%ChJ}p"
    b"Q#Uv=5gNTCdv_-(i%crlo2hN8MA^Yd3RpJ~^$D-&Zagstbu~6+E3?*HD^^}!-*+@UPkC!wzLMq_dN!$l<NkJ^|IeicLTNT2^BDe4"
    b"igC!=YoM;Yl)GF1Z55oHB@SmwV89}y`Va|7>w``K7#ZR9PdGGIcR^~MBRBj>G(0BF_x5@C`tNfD8NZ)FWddvq+iz29FI3_{AKJ(m"
    b"yl!Q)-p9Jr9|$RG3VK>Wx5fQL$-Z+9WdlCfr>kHpI|zU>jFeDr=YT3w44V!`8_FQywGt_C#J6qNcm6o2X|Ea31)bXh`PExv4q19b"
    b"`D?RqEC7Yej2ImKnp{$rxP-KZq~1EYN-hz_&$7s@Jp9A|8Zic#)N~f!2ly5r;)TRl4e{eOV%^knVvq*lRYc9z<ozW@o0s8>h*aCk"
    b"N_={Q`Jzos2CZ-p|6ic-+?Vv_>pv+DRuwldp^3})WeJL>)FMod1xK}+V3g*_+4e3g0(;M$H!`5g?Urmw*e>X$C)MCb!T%Iqdrv2-"
    b"8mPa11aWl0Xcz4Ri8A5-ZUrJ>E&Fl(hT{!9;W@N}i<$ahZqL~|vLZJ-3xUERcECg(Dr5v2edy#hxJi!aT~?DS=N3@u{{N?-f6%ho"
    b"VOHE^!6(%N#QQdik<FePed;zD-SC|zY_`rrx|++jp=2YaL1AN?W>z-UsGx-puHHc$^oZzn=Lnm8l(QZ<%9FUro|?^6Pz`>c{%uv%"
    b"t_Q|=MMv%|4ZKmge#$z)h<yFF9gEpdRDvz!Bpq>DoM<IUlxmv_sLXz7O}?vF*S6u#g-Up6NR2L!Oz#X6piua}qUcisx7XV9m=nAA"
    b"lEkGM25KgEmgAxj)b<OLUDYgm#+JGjgq>F1DlOgH2h*|yHfq>ItpDd+#UpnI!6S$%>|5`UJCi)vd^G0_{`Tl7E=umOVpbTNA&(%q"
    b"t-!C{d4W18Nc~rmtv3_;M{ri#wiJ2(*$EX*L=l)Dk?kqFZ_Azz<vwsG;KOL<UW^5@<>@$E%S8hQ20xgp)8w6O<TzK#M6DbIE4fqi"
    b"@h}O-5=O!C_8{$aT>A?W%jk@4)~BQRe}H*EBwDcUn$eC_JxZbNd|K;jos4uJBfMffLhYmveWPt!AWz@2SCP~|BfQqj9j@Dl)z8q<"
    b"K*8uETE?yxYv558Bx>d5rshhhMjy<>DCxZ%E77c`8XYm8$|_8ua+;BeiBKF6yB~NaAUz544M!tt9wIs1krBf9pq?+Q_Zwa-PQxf3"
    b"{z`Mphu#kgSv6I`T0Wns8kh!OiTjJa_XFQ$JsF{e!=?r{&+q|5Fchy2AC~_?Y+#+PF|*sjXHy~J#6=?u^iOhRo7^k-Oy|~XhRl+<"
    b"vciDaiEkv}3&<*j?J6T&s&Cv=z2$LSLr+3BeMO{;Z!0E?e{sYw%E8=+s?jnLMFpBYpEw!`;q@=HwJGr$t$y>|+cfJxaws(mg-Y6E"
    b"#>jt2vHmqIGBvyoY_R6BTpH0XEUa-QqluHc@R3}mGWTzKL>UNALf=Eg8-qxEf-6kW8q3GqDzf5?j0<=deiwv1TNyFe#$25H79vsA"
    b"oU(F1c8S%h*K%B&!)88`I;PhnS#<7URQO3`8HjG|Am3K{LJ5zd(i5^Oam7M43UEQjVz97IGZNnCSpQ{LGj#bTJKmx&HGKw=YC3?1"
    b"23rTQw&7@uzLSB*bl=@fw|^GC2Js%Aep`trWto?eWfvD$daYU5VJw|EH{#q4Yu0a=ey0=Of}sIp>yS15mkOrR8!7&aElpCwX2tAb"
    b"NshbCL$zz}b0c{90U<QEq0y_VKgEC-HJnlmV}iQ7<BDhC!oiBiMYBvoa|6;&^An@aj<spck?62&Jxwf$8=u=wm&y|;YNIaXE+`Fg"
    b"Sv{-Q%?h)1^hI6MQ{yDxoglNyUkSD+S>VC9<Pe#eMl(Ww{HjV*U+)j{;h+T=Rp4miE>aY5fA!my(xtYz;_Q_cUXUL7UW}j=Iiv?>"
    b"D7jl{QtP8PsSQWGP`T-C@Z8%0&vATd(NI^VyPag`45i;>labUq?<m--oh<mB=QPzre)T~!wmIZTI>6&00c}nisP%4$mnpuje^&!I"
    b"1k(YQ*$%~_!FCFXyX=e8#=kd@Kp2$ac<}C>vr{?WXq*A#O#*jh|0{nbxHwS1juf(*Rrw$KS_uSHB42Zi2)pqA_aj1@QK$H81FhiO"
    b"f==N`iS)>Bx^K7fS)iEI{>W4IpAlcHiVto|I(vZKFkc|>raa#C`^J&E-!Jx`8x;R%8Nzj>Ps{)*E+>?P#HJ8{cBp-e_7i=VpQ;c$"
    b"rSQ37s``m&5l4M!OhF!yvfHGZ56t(*GoYu}?|g!~HIh0zr1V<2KZ1qxU76d|pcri;A=f@5JS*8^QgIcr6G8AA<RQK^w%k637}Zdf"
    b"V2)tbEi!NoxagZnxorZZA8fIR`H#V%?jF-n7{YK?ZDkS_eHYkifU1&X=Z;m%ytu5JL6kXKk}DtHt=Xaws0?!5cs>roNf*d_|L`D0"
    b"Zm?@nYeSIDJStKbjSo|x36bO5y6yg7I9R=0=v?Z0m;C*OtP^Zn`>H%mGnpb7ianWxh}_C-5M|!II<B+mt3PVMr~LWrmf;P5slO+F"
    b"Io>oTt;_%V8fGCRX+cs$4rD>pS<~v6iIwXMRB~`@w$fcKI`j9<RTD}X4}bF~q=Zhl8pE=cQz@1LJIHa9jI};z>Hd-^tu{ricnfoA"
    b"_xCt^r837YBO^5yRX<2RcL;UI+-q7>FqDd(za%$kLAeV~qW$TBSG#D<g>RUcSC7Hh6$$SR<Opar`*b4gBAE5#%Sx{L*audg2pVS2"
    b"vBnutS@UW&UkN#e6pt5yBd&Dpb=p?)+-0OMca#qUavEXed+~48>CrsJjY7k&m7A*Iq|6+EaRS24x&&uiid&7W!P1&_51CdL6EJT4"
    b"Uh`hV={I7H{)it0o#0V5R^Q1!7xy~JfGw{6KA%-)bJkB}l6sDpsg`0$OsL3jh6w)VWlPmy(8^RvR{x^J5Rne}AdwwksIUl=K&GMZ"
    b"?5GDRBFW74*;5t$;AB&~Z|ZSa_-b_HAqoGR7vhtz*jBuZHmuQT|FDjyo)g*wm}MUFbL&b$I7$m{sjsEr!d@EU!UHR7B@YCN5flQt"
    b"2+|nDwA2jhBb`+ryI=C-%n!B>3ga29NJ{mtbH=#AJ`&inH6@-}33EH9_@e!$U<z<1j0c|WgLAyGkZ?b!nV0|a`Fe-X2~Bd#ghD0u"
    b"{g-Xo+6&__dG}A)UI17>2gsK}Pu2Cyigcp)CZC0IQx{aYCjp$hs_ZN@5t(=dAw3g9COnSRL5alO=3^X*%Rscss31plznA9`?wecS"
    b"l<)H}Exq4Z+auXBcVe?)$ynMSLLc=!+3K9uTgKpLRa$Wygqp}ZxIT_edJ5SntU&2mnMi|Tj_HAV5{CujDlmdBLX%dV>@eqaeM+Y&"
    b">Wp{R`;)9EHM1=X2$0kg9=nY~C9_rd`|MJzyA`u2RyW7)_jP*IRATkygZ3cHl0JhIhUPbu#)pVBs-T{8h>1JaGhc%V-va`OTy9c>"
    b"@g<UITC@GYt9M<Wzfy#{)L#Vf*kXq{S&ftbd6>wDY}~0<vYhprXiWe$w!pA0S%CHT824abP8s2gp|h+{ZR+fTa+8Futb!h~$~Ij="
    b"^@9q<*y8KN?-jKzyfvbXjDv#60XD{g;ou<hupX8q^J9UP23luw(gRZE{Lj%pe_Nx<`~X2cUL&QI9=>y7ZQ&M+^TLg-4L;afPrYx&"
    b"v90CZ+?%U?&9b#mX#guW<~z(dD`#18!sj&#oI58c%{aN2?msP-Sz<AXlK%0r>7E)EXjsU09H$r&v#o3)hTaa<+@M!9-Y{ELD8of?"
    b"YX~gnU-vMvnmCy7+of|GO`j9*-rZKb?%AU>APxf~*My;_IKB%C&7_SRC{NMY@K^ENRUk7|HFm0vMN7e=y(IWm@W7>Sb{g8E(~-w1"
    b"2)_LrMnZAc$u40`VUQ>idv~22tJmHWAPL)0q0bC2B|(!fz|h0X!4vn<HCIZ>RT3BnS3a6r<S~n#xZY)k5EKBY7ejxmOia41n&}!m"
    b"%F^S#;0fTwaP;8Zz;ayGu4xI8aU!}C_8GVDil3RGcdrvCKER#Y)u{8kFd~KpHBrge4z~xr&3RfQk3|_LqqX4ExNfQN@AKI@G*3KJ"
    b"ab?UfD@#z{TV}Ww8wt5pVz7$-pn208Z>c4`d_VHw-&NJ*MSuRKN@P`kBGOM>txwwBqv+g6CJ*=gwzu)}XdyP<Igru*XnXXB_)!c("
    b"njgIOPfduM!*BPggn62;(GuV8L<l1OgIUNnIQhB5Es+!QA&#p1Iugl7!l$==9u{S+ktYYI{Sg|!exosP_KWMWR*6_fY1A-Q2C(_9"
    b"fx?yUwzX2HpVEYd{5S9EEiS%ofzaL0SY$!-8X1?;JJIZ*SNIYMODFn$5N+wFK!=<9GMCRRiAe}A%|PF#ZJ)QOpFxs0NC#Sg^hxF)"
    b"W+)+YkkP+Gl(`#A$`X#x?JEDBw1l`$OyF<ep3y9->&8Qe3>DhmO<PaZ*@|euvQn+e`oyL$c9sLy%pR|Xqbhaw5_Gxo3D&?wN3sH9"
    b"Jza!wE%~Oi;Vr~gNt<<qI}Cv)n}U4+7e%-bBc&PxLiRSaeWgX%tt}7n-#v#U7F5+OG1xX-_BvbacT`kU4%gY)C;0pyCg%7_c?8fE"
    b"-9PZrQ6+EBm%3#s8wLFELlS%;lh}x)UYZ0KfUhN5u8o+fpMSU;BL_M+pFNz_JxKT0P36&V#C2&0F?{hX7xLEGh8>z3S8URcjq+R2"
    b"6YZn$GV`%~ikf!88nsR6#%aa~8#X=87`&(b8}!xHzyZ$Hy_bpkVIW$uNzy27*B_4-H6<($>*hOW(Y6m`BkWlLG*v~(9QqfC<q^0a"
    b"KP`hIHf2Iw-Jfm9mR|WJ$bVoH6X|n}!q_6Z`D(LoK9}ug2l$V(^0AtPBV#2Il3L}+!qT|I(K3n3GxQN_{RM$p{*5hz1+HDn&xAB-"
    b"!VAe!1IV6?Xv%8<2a`EPx*~|9-gO#jtYG1NO$<dY!jAYNggc=myA_(jS^9BQSI@m<KJAWR<ZDoVunCBYIh6opBMI&0Eau+7#|G)3"
    b"w+QB0`29Y3dn}yey`OW8(e8~@lLSFi{lYJHCT-*R_JeDIuAhXbd5<==b}bUt5~s2<#Y>m0kp-%F5`rcWp#v}}`nGU{Y}Yfxo>z2P"
    b"4tkR4GHW(pX~@5c02+EHa!Z5w4k8(fA`D-anKVT`K~2@+hOc;9?GT=5G`=AlA5QFE@sIM6N7_qva9hS=bw#cNFXs7(XXru?eR^!D"
    b"5|)`M_1S4yO-BSEew)-&iGdxgk`mQiqaIURw>N572}K1lvaiC1Y@NZo*?2FCLXke_dGfH!6BJ}|9wqFg=gDE8TwiCJao4t*k~Nkl"
    b"a(%-cVOh>JKr(wFf&y8kZeT#iOEs*a=Lx0IiVFdrnIE98G#<$N2|(VjG6=6w1JDo{H9z@c^5`Vn8sQwj%TeQh=r@jx2dP8=c3ari"
    b"7AMASXrIn}p%<df5rWrT>hk_&se(W2Xn}y=Lo_-?nM)!neb>#VyxvBqnr6NTfk7TzM%>W^w5w1Bu%z}wc`y!s?DDw84Ph5x+q&gF"
    b"i-7;9Y8%bmQ&FuA{z^@g_0!^nH$@Jwfh&)t<kBNxAUK|~=XhA1P_R^o%2tP*`JA>@N-P#!`&0XxFfi^RoCU(6>z=@=N8Yb^AxxFe"
    b"eWVUmzWOY22RZiF07k5+7A_9+SfPLkY0HdQR7c&xI8Di<prPewti^Xn+gav+n3!==WwL`hi==A-w@0H#1XfTsP%vaiPiO0MjJy^U"
    b"xvkID;Z4mT+ddnAcj-Rdf*Ep5=1X4I!WB@`XD(-Yeq2Zq&9U&c|CY}Uy6X1F%?{KvAZp{`NglPSf({|?n>j@0YGXSMeQC7NiRSaY"
    b"&KgvQ@L1Mzek50Oi>1aE#CsrgI-FW6vumrSpPnjw8(ruvoCp!_kWb)|c?V~e27u{As9pyvG|by7CmQb<=Hb_w6q5vdLU%4fI3?;_"
    b"x<>+oy1Vb(hqM;s=thew%A=)Y%UlY!OF>daVHjY4sT*qYr)&h2N2`mW3U<D2%OA(RDYeG5sxu1rZ28M)l%zMu%$G!<YS1#8^Io7;"
    b"d#s_A&zloyy@Z`Y+hmvU>YQ^0rC=ViI-5kUhM+JA!gN+PB;&g2^+BnM(q<Y-UVoL=x^h|=H7VayEBj%aV?Mp~sQa>CWq~tiT(?}o"
    b"N<@4&PWu$<JOX{k9sxErB{wfb4y|#!W?O`R?+$sshTCx$ZU)~eqXTBJLh&QwRz`XvuE&EL#hw8W;yT`{>iEo6D3J%JF3@903Mw(t"
    b"cyMpzH5TY5#Jwv|lXwjKSHAdY981s%j>i-=5ne^VF~sng4IEx1;oTnvAV0k`Mb}LNppcy};+ZPP8#(f-8}}IfBR<fFkN1Ld91)^b"
    b"GPtIN2R25*k9ds?_15m;JE%t+9gG8^foB;N_TnY%tcvT^FOxRqu^`B#J(vXar%t8xB-ahoLJ9&H@2~^@kg@FrC;c*+ASle;`kX2G"
    b"q5e$cC^I(z3VYSlm5$pJtI-2N|10gKW!%Y{y!LunX1(BGRk5>LQTU^)T`(X2*nf%g5-7<;LuFTP0^1%kfe)L?5r!QI>*TIyd#dL@"
    b"a*9@;qE+32ey1qdVh74SaOgW^O5TW5Nt->zk#<Y~E<E>*5QHy>jnu`(Ugb>j<!0it6D4t)n;8P$=Obt<>x`OrrWhU5atIA3GS_IS"
    b"+haP1set5(5v}W*FS`K@Dsas1A&as{#X!6iVC8bS1~G^(B%mlb+%k2>N8WYe*3VXZQZHF!#f)AgWi5^5^02E*2p%CY`c12a9TL2<"
    b"Jbh=|c??d%NQ0EVHkQeC`C3x_duHoti;ShsW`MpFqSzvFvggK=)*AW@6;{>72<z^t&U4qUdMF!aRYE*hel{G5P<wf9&Nxrt#6rjl"
    b">M8-^7NxSgUSc}_yRhpZ<&R&k5z{(3zV!YB4vNV}`PTI)s`jZudyXzvNIa9rli9WzhxErXImuyeNf;3l+_kT~R@mh9%?(&*rPlKV"
    b"I$PRrv;qw=Mb#I$loA3aGT4UH8}9GfZt>~4X!%@CA{o_JE@C1BN^$9}9Xi*!TX;4>^KB;rF=wvM3Z2pJeVxf<tMshs27uGf9xR!T"
    b"96o(Rs#eUVev<KU4$XbJBfU_x6kzjw*z#M^TfchE@gbbd-sG&&H8#?O^G8xTQ71QcWlX=W7i8f0?9myysFnv=Q(?zhc-E_C!Ki8y"
    b"5l_atAA$t)5-tKqhbmI?1DrBvg2<qc-h+szNR-md*EZN#2{_^w+?h=}%@WMl6`J)C=p-%2E3H&Zxyh%uVjRbBT`~7;iyz^JZ@o<H"
    b"9_^nir3c!n%%>IpwS~(MU1pmL?G?{c7<N1>X{I!Zn9#()m*b+{wg33jQWKK%LxFkrQjCTyz^%l{Jn6w@nl}lpoX5^JTI!1ty~AT^"
    b"p(`CXGXmX_P?@ZOPA5bB(u_5s)T#?Iz{$p5X%IIK^2*ZN(uL{Hc2-82{L+KT8!GX9LbBIqb=tQJ46#~IS$A}<+bo+OPT#*B$N=b#"
    b"`Dpk1u_1pSs<>quNv8*+(}gk(T`Pwb4aE=Ne=k=1Ds!33(XHB?&($hb`FH6d`LGBd%aPwFZ+q_PUky%ZKxYN+@*`tknTD)t!SBoI"
    b"NoQ#I8ToS?G&fnL8+Cdxdeju<N|tOGbQ`^$yE6-O^1%$Mi&=RvtL-*H#rT`#rghw`1USo|Nn@!gS=HOOkpL++!D1)$sn~V#la%lJ"
    b"xd_XJmdc4MJh7A>lQCuJdfHQk7)T;2-kYP4a-|K-p-TQ(FLJJISJ}qe?gO3d^Oe?n^`*l)aTKTOIg|OQqZ*V|ax&h%WS?@H*V4q1"
    b"9y>i&e{`tCRzV{HVgt|dg1wa4ye2U~*z4nh8g>q0p}SHDj;!?QR3x+)#P+)40QTB1s-2YTz|gz*`!}*2ca%&i6omp!>#|)c^FL7R"
    b"rOIiDUCaWLR?a7s`(-EKoU08x>A`w5i?B%JKC8Uf1TG)&o@t}HOYelJz@H5(zV2L%ynw8iSP%4p-5?-mPKFk1FeKcoT0O6yCAr}*"
    b"K<=?KLYc8x(g7BiDtu)(^W(MY9b0Z3_`}(3_j@)Alo;}|!xD5KB;lVb<~Y&u>R`=}^8Ok<RfN3oAwF25E|6f!Y?rShmh7h;e(Eoy"
    b"N{{dB5AEh}?V@1Cbx1|rX!0;)##6yn;3$GJdO08;Wk%I#DpdA5z^35*vfz6BZGZ8=i=Q$7zs&WT@$dO*!4GZ~65YEz@Li0k{Cp=T"
    b"^eUPJ5@T6d_52*7A+5RI$?U}|adqrcJyG0grMxH=!5k=Ui8X}RhFy*?R>|_7y(bs{pmgKVvR8Vly}*4;tqrJmJwpQMidJ>Lh1|i-"
    b"$u`bD{^uv77r7|I@?q%JszpX2{wqec6&?QhDk`QJ@|nJ<FY>ww6T)BM202m3jiWdb=-gNI+Jo7+BueDPM!63iquWD2^0Zcm*dQX;"
    b"O(LpYxNT>~Q?x-UVj&?R^4dekUmE3SO2O<tb#U^V#$gb93-Fvuk_#DdY}$U&l<Lx!>l8)#un#_BhD?MJSjBq2u5rJeYasaIZPthG"
    b"?$G{KlZ6J2Q(vgNPO9`jcHk0tYx(%_B18ccNEjF5d5Ce63(bW~u(Z}ML>a-T1RuF>U*r7tf^Rl$#KM}FK-(}6o}2KvaqM5oLtwxe"
    b"&QWL5tc?jikU=X8`T>M26sV2YCL8H)Kh{|a4COu&1A#hxz;I^_lLf>1Anmr1Y*>^3)tzH%yDZc?q=_D$p>vAS&Nw;rqO8w848iga"
    b"i@2xN1Eo}I;!!Rf=mc*}at2huBp-Hh4^{A)KOQby!{&8Fus~Z3lZjIwBOW$-$i;AIROjlse?ErDB*mu<;)BavT1-D6e?t^IvXtW="
    b"zY|K7Qisy-o3I8r+8takXR6>9icflLAWapTTkJ@4_GW$0L<h@t_<~!qeGS-uy}ByZG9X&k-uI091oPjash5m@{0^dhAGy2}?Lg?D"
    b"6={GHcatyVYZ73h(}9!7af6L$oCKEgPa@?2GrePxB-0`9%W#+R#xM~he_$)hRR}N;cZuENnkZNrYlC|afKuF9;)OKs#1NIf2oSf;"
    b"RCV*Cyb(7{$hjI((LQI;;YY!_EP*dj-~K89m-r^kG>Ol_ROBz9mVlD>__81my4t*ZQZc6RODu-L6F358=>}K5*E9fS>ez$zm30pL"
    b"s`9LmExwdM2pKd%dw<Lr<xLCbi&%3unvFDQ%jdU;Zlp9iBS_ey6XrFy`u34aJoqO%#5Z}kVo+gLL$ty;dK7;@Y&7o0uqGWQSq;ey"
    b"F3KCBsf_hNdr`2#qfwsfw`xO>M$)NQhQ2AKNz%p59u6XdT1{-?BDCjSG2Ub!zWA7k(IxJWxP*{_z*WnmllS)oY6Nu^bVhLZM1~>y"
    b"yNpcTC3&hCzTq_dm-bN)-Y}|l15(L&VBrwP)o-!XmUy;BIk2^5xD)^R+CY@h1YC&O{U6<`BG<S{IB@t`xyw8GILT2}&J#p6F*^7m"
    b"nt8MqSbWTA&8UHGvgY%43R?lb#wsEKlaa&0sK(w^iG2oa_wY%o&EUertmVA9i$Z@Ez!_-CHe<pbNb|QP?}6a&gFr0b;2JM2z76@c"
    b";K)6{oET>-Cg_wH3=CP)S0PeD7>1xUHYj*XFx*~~SYQX?dC|qsRr??=$?!b{=pWAnihBGs5(^`jN77kw(mUFKY_gOb?*tNW<>@X`"
    b"3C7zUHx?tB3zgN>+jzA&hMaN%SXU!h3;~qqVD23xP})xPmy){S$#YvzciKBL;B=Rh^tnEav>7>BlP=_p!ge-9$o+zu_*D9hLsnn9"
    b"|GROMlVJw&6PFGDN_`VaFKgUl)x|07Puu;W!qdCBKQ)p730{UeK#8b*O3M1o=?lllefbf3@D5zVUo^}63tspkX56Qy_r;?GuE9?8"
    b"@br8=^1P1=Ayo`koESrsM)#emzu%ib?VJQ;@y|Ka=SjDxJv1u0fzFf^Y4UBOD)Y03<t@ESGm^BZN5+B@Lmz4M5Wwx1({c2Cn|Y8t"
    b"GKOZx#Q7Pt4JOh25gpC8C7$GgiECL$sV^d8@^4VNbQ!za7xSVD6<S2)#_P5%T3=C4PdWuMCHs;i_Bs#yo|g%xB`$YSb>+`|E306~"
    b"pjt{Gq@)L%$PXETDGY!^X)uQx+#K(FASzDAeuxD*+hX1ZK=ogbdWDnlZrDi5{~USi!$Z%!H>f$mujMTcO^Ru~a-NqSqb~<RZ?Bg`"
    b"Megp}j8?t=A@?V439gcQGCDkbKS&hlF&w~Q3p&EJ#w){o6+5ETBr&=m?~m_fpJ5|>A*!LxUQ)7$+DM<QoS+a0mKPXmd^NoW^Ih<x"
    b"2iWYXCs8PIL1osaJ*&z3DGV7G=oBJRWIquG=pj}FenR05-H)P}@`ATp12Xun0)TReK{F{`e<lr_+<+)_=GC1!BjQ#5?r$QTvlwU9"
    b"_6onDjPIaVNCwT;pu-n*@%>a90%sZK{2|_&OcJ;vq7jKkL(8p4FF)wJn9}z)9tihjRAS@B45-cERYppc<GNBcmjj#%k0YvW$|6)e"
    b"qFR~N&czuCC%x?&xH(OCV5=^ea0Qi2dV9<Twh%4IC9;?pc3)mbcN<0UvApp0XA4E*Jb%4KAO?{0gGL>%knvralFJ-w;0uve=<GxN"
    b"g^2RG-eW;IW^e;dO@=)*5_!L(cK3n)oC%y3=CIk)?(qZ0TO<RgLh@BC?Q4~Dd<%2NeVe(79ze)um3*^w{C7KoqZ(%1$OGka|NEqw"
    b"1{1l00s{<w80bSMy>{5^iVss3z}4Uwrm)a!W8qftpG&UB*4XA0iz8j`UIVXN+!?TOeLdc4JOIrq{jdJ~Y4oBb(w%Vuq)7x^i)aVr"
    b"V~gX3zZVVexpkrpVYa4bVAy%+fO<=*x^o!MyWPLgOpEw{qj_U}1s~9a*4=PbiaJ)wzfoI&*732Rs)~Z7VB#BOOoJE`u0ClupyJkv"
    b"{xJe48W)fzib#|A6uCq(RTD{wj%2Z*!VK=%cF^A^&1LP6ZCH2}l#IiAMqJNh6zl?sPrF!{GgutJ*<*Sv-XwXFqgCn2L}u!BMw{%P"
    b"t&!`n4sGq5xNnsCIs;iJ=*3dai<}Jf!)KT~+-ePLukijsBE2#|xlI`wU9a8Hj6`HEO5M!>s?to>^7(?V_QnPMclvzAL0vM|5Di)l"
    b"csAs`FEyV5UsP5{0XFR>$!Nh}oP+~&rHb1^Di+9Fk1|crG?)u6-`8J8<A#AInni2G)~J@;cp8`$pOCNaw6;fIy}A`WA*4iW#gre%"
    b";=yj>DJBsH5>&0E+};srZp6)J8VGyr{cpW=n62{})66o+&Rg^S4rbRP8+Dun;Xa;6sEzR}d2jHoW+51oK#GLAGeGUr`h&#s45CQg"
    b"f@y3=>9+iZ#kv_RpkV9w5-n7t4<*9c#D*u<H*(vlczQBi_`GL{I(N3j&`owx|21TyN1VQqq3BpDc5+Fb{yB3!JLwF^o$d~!S|c4^"
    b"cpf)5VY@B(BCm$i{`1=GXoi=P?w=0=w)TV8?;%klQ2;Mj7BQ>U)j9Zo-CzO<{|ejpJ>@~O0gr|R-vO(bp-uB(O+lKGn?$v9F}%Kh"
    b"nkNug5ep;3#WluNEiR5g!bHuECJaH>>a*RU+q|C%hHQ>Ove1rr;om3MS%+Y4!VBOV%fB9cg@|!nyh=(nFaOtvUd4NvzsZ;Qz!GD;"
    b"F?12D{qzip59AG65!c3zQE>uk?49&)g}=r`d@otYrmNPNSymv*v3fADhJzpc7Mh*yLOt8>$mG%3y5#p*@9a+T`l_Wq1Mo-ng`8z5"
    b"U0mNqp;N<5z8DaPh0|pF*AsdQ^K*wk`!5Npr*{RWX$n{|o0xP3X`Sms^Abh^-ino<T`pY2bylm6m3|;&{b{S2`8t%!5K<?ico+G;"
    b"V=^5qsuLb8t7jMKuVq1&b1Z8EpY_DN=p0AzbOz=|f{^h{9i;g$xBaW6Z|H9uZmQq|rA6(w9LXMae}A9JHDI0ofa%dYckG96<|kJ4"
    b"bn>NK5%e6USZD;PNI_^Ss`ODcWL07ff)hTWH9_dbHs!Gd=fqSfv*t)yUMTSov?Qn3W$7O8?1W_UVZi|5#>4i2eRjM5iS;9;sZ)4c"
    b"Bw^#aKlCo8VgV=HUVBHam#QuifVTUPtU8Tt?&+o<ZY~J<GXps|oi>Quxga&IZ@J=myO9Pdc)MPg#-*9Si-dF2Q+Ki@aq{0M>nPR("
    b"#lcwJ6yLVTfqG9EZTP2np4}K??h+t4r;~?mx_Qx_atX!$iC{8s>a%d+T3seQrQx7;s2V(I+f4{$^LiI|UWPn2r1>g|1shk2ry@xq"
    b"CEqTr!^#>xs{!>TIX&P(pj3Nl9M>o@c;~zEiXOKJLfH*{O1PKIQ3vo%US&$oc~BOk=h+bB-F(w2-rs!pc+#Pks6^?PXKOhW)=ueh"
    b"A)-MK&~^(6Q?!P#gds=NxkPQVw^tX|XH<k(fn}Y3KzXI*+8Il{<Rn&Q>t}D;6<hmx{U{;P?3=@0HkKNLoplh3PVBOenNKu6hpOMz"
    b"&4n(VE}BMDp0lRoBQ2Im`HGYo*OQ3wF##^dIaMGhRp*r>FMb_DH?mGH+Ug^#4i0k5TNt)(^!$uLDs;gqXeWr|^T`b0idHpZqVw_l"
    b"#6P@%1z1+>ac4Q~BV&vg;Q5@jeD!8hu>GEr0~?cwe5#*AWBZ73%XtT)>5DLPU?t<}(INGl&O${}WUH0BE+4AD=ovBm1kHBv&(Mvb"
    b"VD!Wb5OOqnbhBbS>~J}oC)D8zC&vHq#y*%&VAmIsL!9bu+bG=JuGK{3t^13{Cse@C!){IZ8G|p#K?97_ej{c`%R{akA_5Pk7-0gJ"
    b"fLg6-%+VCNDhXyr0TR{!?_E;OkE)`%D<!4qz&WAu4iz@OcU0S;QDUIXtnQq&urD7J{0FBr_5fBMH_ldUAHDTI(i?{1j;s11K8a>2"
    b"09(|1a!f|@ObbB=mga{$CPQhGHlWvS-4H<~GL+o632fx4p5p;6O~2Oq&(gc>P=1*OP233v<uJ6YUwM@(cg*<-$Q67OUCw9yR<6AC"
    b"HE#?60GkXMiUbeu>d7PG_{1~Qu{8Kg_QliTiJ?RFReTf)9;k?&PzzvD#G3YsYFs77Q4!cct=SEhls**LqZk0)&Iig44w_-nOM6<Z"
    b"r+7iQv91A1FlK+AXpB2yHS9`PGSMwYU4G<&Z33R))bnt{?JtN6mgm}G$9I<HMiAhmB&<|T=zsCSbYP0lG_^AtblW38G9|MG=#+q3"
    b"FLgFL5c4HJ4pqUa;N%H<!JOZ5f(F8*qs8cmmhP2Tt?7mOkDTFHMRH_czATd}!oay=)&+mNjvobOTo9`kS!~?MOFrW*n1%u3qCKZk"
    b"{<Q~D{R5!{X6Ts^&a0zFrcP2S*2A6D<>L1dS-olwvdbYHKmHPB6R2`T#WUjzes#~+c7)6_vBt85QIaKJsBK7D_Q{uEWtzmf(jb<}"
    b"azY~p*{{-c$^E{`=>iP=FN=TPPmF`^1uH2_ZhIdvM-p??={{w!Fhe_h|1#4GL0e|}_sTIw<_nEiQzTD-&6_B!sKE+YvTw50=c0z5"
    b"xIFN101EPNB7W@POn5xK%Hy#2JyRIySnmOW-l+YCw`Fz#O|6Kb!YG@ooDI}5RE2%m>bSrzHr{=W!8Q(kokbgPmP`YsMA_}Y5*ZY="
    b"N2C#I{H8boz7+?1t93APFWJZo`xjhCvo5R9^k!LUo=kbPmHrn5t5Xb&61b?G^8PWFPU*=!?r;kPGfFsD?FEf^_u((*EaUB>F9A=J"
    b";T}Q?H*`l4YVr2@H(iu<v=UV-#wnE8uVSYXqjbxc%hoK&+9&ufev91O_0`Gg{A@uV>JFFVf9N~9mk<l2u%253bT@62lJVmjcxq(-"
    b"dtROx5Ju%F<e5+!T1LC>$#;g3voWkUG>E*HZDizL^hVY?K=-S-+*wwVhAzWki4e3mtqbmZDkfKn2XNdJawN9IBxQDyE+o5Cq9@^@"
    b"oP&NV`FiN$ZM!_*9^!F#+#dE=&3$*e-1)&$0bxeq;z5URZ<5*0?Qd@}gN8-)B0^R?c_T>HGDqe`JS{W<!4gup>u~**tKqT*lsL&f"
    b"`RxX^;}9-UVTRcS)aw-VX4vVQSjCd6v)W{{)gQ7FtGu_}N1_DW#v)HS^*p1&-k;$P<W20q;s_;jUD!f$`FbY?@ZG9a367~E(z`qz"
    b"%lv-<DC53I>aTqY>-9HAWJ9LG9Dz0UVOd+0<mjwlG~5z*1Fj;=0|<^iICE(*y}f<L6_38sA#5`<C)_>PkUbVliM9yN|H+U<0na8P"
    b"ArvX>0LucNQQI<|xex5yTQdieUIJTx+Eui<y+k87g;N*uLrLxO>0&6%A^0kS#%J)NySgdmj7RoMmsH0l@n80S69B4de5f^6RdS)&"
    b"RNN4P)66o6X!=yVJ>SP|+|oY&Nt=!be)B)sIPg#*jL;r)Y^r<*t^&z2Tbq57&0MFaON^mM&nVJXt)6jh`pc#(uJ|u;u%*s==uQ$M"
    b"F(N6KNAW=={wG<mtup1P(61OPqc#h*!11h!y9mU<Am85LY*Q2GoiXj|x4sGVyY|7RcA8W+3PKM{KbC>*s{gFE>XPvUR^q$qyM}h|"
    b"+0{#3SFboIGyYos4Auwp0CGsh80n)Z`tO;OM^_$st+{!H=RJz+%e*KhkCNjZ<F=!xT%KeLUU2SG?&pqBhk>eg)@x?`JVJ!0X0BH*"
    b"nlOw<-1WqBpd!k!U-B$r!(}l~$A__@0Kgn&U>{s$@%>5-MXV%_3<lX@67sdem&OiX=|+TKk%Eq)cP)Wx)P7z3buDQ><RCFx_<V~`"
    b")VWvkQ!ImYQX!s0Lw*)J7}b!3o>DQc%8-(|<Q#dN3>0$Wzi1uP$vZhkW8j*)(8Q%1zm3l<hTskD$to`8_iUIA<Afz6OW`7ibf5*w"
    b"vm#huMyf>0Q0lm45Qk~s;v19^iW^!Obw^iuDun#}8{!VV21xHZh%T2sF-LKtG+I77crGjbY|}!q1m)67GpTYhg=uoAqUCvQXIu?k"
    b"dW2n(T3Cm7dIqqR(JyMz;+K*fi|C!sa9TKy?jstup&o_+?+Z!)pcrG2)Is*NO4L1clgv^fM5Ffk+UlBFkl8Q0FUf%=W;!JB|KHe+"
    b"4j4zRTdb6?A_qCap~~5VW{6ewZ0%A#8DvnT;sTf5>{d4Xxu=C%7z=yAy8RgbbhETK<pH|>8Jh!rK{5~tX+FhPYF_M8Z8le_%O+4B"
    b"5N3DB*_n|F<`8qJ%LZ#LaOpjzvcW{c&6GT$G?{k_=p$z~=;q_p7}<>&lJ#A;#1JbrWhNkwd+8@bB%yCfYlp2flZc-RM`F?T(*@(`"
    b"YO!=CbH7SQMDIlc9-KaW#3`KDk6bbO{Pc=J#N<#dZwZhBmm6dc4xaw?OWH&t0ed(~A;bxXTjx6siACPbJs3JBdK8w36W$6g-QVeA"
    b"gX04aN)$t9Jm#1}Giv#8C*p@A>YLYUW}VK;=rxnK*Ghu<Ra2hC7(D|NULk#4)cv8hQ0%F;@Lkt9&QH2#Nro-KpzxhblTdx-&lo30"
    b"PYg?(q)>_(Ooo(sZb6Xo+<NsVT^%1;G+e_IDvTHPSF{R7Bd1CDfvyIHGKP7m6ocP>{&7Ms2D8|AMDUx79<*FOh(S+l5YXF-Crw(4"
    b"@mEem3iRRD+ZDvrrqbHHJaKi=)|g8+K7(nnq$|j#^b+lwZSZC~NDpUXmofox3h_O)_2%%*ZeS>eNXGy+WO;ahI;etnM0Cg`vrX4B"
    b"((l?aNe#~85M}vc9*m!CEyYiIno<9&6~9dp*%Gg5<UZ(jY0qPv7092%yKCO7=^_n8?=ry;Uq935wOHcA37s;}_1cpU_~sD&D?ZSX"
    b"fkGf^9)Cr2Myc|oSq0R>0b!wQ|J!TFHY5Ir$Kjtq+KHMDn=W$3F@5b>^Q;WV@TE5MgMGHf;0U65osoohw;=3XKE7Q!fuQZ-3+pvo"
    b"j-rfYHdh>-vDKxpyF@N_ADJmS*FdL(B9g)r!Hzh3aGx>R2ozZ#?P&Bj84DzDh|rvxrV+LHrn(ymYe|8J6qViO9=?YOz|sOZoSr4C"
    b"WP^6jBSl2!y}plZoglyg#*G_xaFpO#WT<Yp>r*9x8@oH=4b2>7^#6@Dmx@-lLYZ{E>EXqdTAs1W$||V&YrZU_k^Skvu?9plXgDiy"
    b"cg3+}^H#-B|8vm^t?l`rbxh8KgIf~VpL}`72HUg}{czY@h-jD|vfl}~N@pBGUiKoS3)~Tk1@f%y<1Nm-oPI|@NK*x%DE=OTxguGt"
    b"0l+ixX*3CY@qjt52oX~o9C)WR_o8%KyBC$qUt#hBR$q<hyYo&;Tr4Suq6;ps(=?Gpr)LUguxg3SobU)M&Dh+=X`wx(04U3`qT@lW"
    b"Krap{vSl1#*NTa`O#Vzho^D_`bg7id+jjk<@))7ieASCXf<!lvJmU~(^?lH2VWsB1Th-E5y?JHj<~IZp&yM@u@8Hlr&8xxRvL#Y#"
    b"W{wXyMC%BwI{3`uEhmEm*0Jo}`lF8Sn>wQ-R6DH%5xLP&k+JxzVHET?&!czvn4Gwn9HF6YBuk+mAd~ELiO*vQqv;;N-oI*XqMJ{U"
    b"+#N-;fcC{VI}8*5dYY(JUnKfyFUu|V8kHNrOI5z54Qt@X+cInDz>re1|9|;$cEcFo5YeJ}5qVliNwxA+%k{7`=6rwu3N}uw$QBI^"
    b"DTk<Fpvxpw@}fi}6I9lM$|%koQ;kJC-hnmH8u1#E4uDN)q2cxu1uG`b!RBTPBY$tY?gWp&I6Q%e_qC!VM(Lipx5#0IF^mh<v>gve"
    b"U|(Jnx}HSK5vf*^j>lOzgQ-XbzLG&6%ox}ihh%|I4SO5Nk_O2d0jSvu*p9h*nyxLd)@6s7PFv`c4-8x!9F>&u)Rk!L3UcNoPLCXY"
    b"5m?D;2Aw*>$JNfKWsBwtgaG2P!)Sxl1?xQ?e>pIjeZf_<aff!(J+C5|Y%`~}y38YdBA9@=5o^LiOc6VTc3<)La)Ztw{uEKDC~f(#"
    b"l2Xbf2Lt^)+fnuT3QxOfg`r;Da`qYsRrBrG410V}vWI?MYI}2dN4KD%VlrY{d^TC#GM3ae(MiQ5$9$IRj%GH8A7(C%>aVAp>EEa`"
    b"_gN5-!eXRcBK5s*VoUxhi5H0#@3I!^!U+Se)Nb3NiC%roI=@IhNQ5$L_JTB|?A97!CwAa7=b4&`T|-CT-Tdpex3_KPjiw5EfXH&>"
    b"%b+MI+X`1m@tb9Rz$>}}MnuhO4%rwg<H_TmSQ4N+D_t&oz@MOO-BTUjKBSrSyDpJ;Lwjd!F|m2f7PNNMm<q(VYQE;bxOO*Z#9X+P"
    b"M}QDo-uzR?c*%L0!b3<QhW=6DkGuq*^Y_$}bGgp-#nOmskbb<fR3`czQ$%{@>U4%rzNB@lSGH%?c1thFJgWOunhM8HT`3$eD1vp)"
    b"J~6|wC(Xk3*IZ>LXYduUe{fE_2z+ZVgms9`XBfF3oBn9jZUGWGsYB2^;=k&Q1nM(>-vI}G#c@|(0tIWrs7H~@EJ<`?B1CD*1NHDd"
    b"C;XiJ2Ba*BxbW;NYeuYMysZ(8CW6guoovy}mddaJ$2ei(j8BV#1%?DUpzlEWcW^H3Ol{C!GoDFb`%k+JYEg%hv!uL4@_=P5R=a2n"
    b"x0=U}bFOBW!ARU=T_L<HN%Y_#YhXSWEiLl$*T(!T1&Rgo8YKHq@hEe9+YhZKK99kb9bBzA`r6Jtn1`VzW-(iDGBKw1%A=~+F)TWX"
    b"7io*q$x393wfC}|jF%%ayikiZ!fFFrYeRJ>8ZjfeuSo=jV*0cn+5$SA{tAjoMzA-aSRRPlR{^ELA_G*665pmWXXWPm^{t(SMW1t9"
    b"1h%o;ucv*SgSSQTLbz*&CEi|tQi<*v#DZFzYVZ_8|L*i!^a+V1VgYWwIAs3krEdKr#ce~02!IeW-HqX!jS=3ncxv!ytYXLO_vVad"
    b"xazsUda#u{4<E$2Y@HSV7;2j(Au4K%Mz>R1*21A>b(sg=Yr3l94gy9+k2*wNKQuH1To%$w&-JeOe3VFvE{|f1k5Gc?2c9t$K+=O>"
    b"&0TaFG_6^pP%#E3o$kN??0*os53OANbfS{8<lJ9kry%B}sHyRA!_^BcY~H5Ia6TPtj6>xWvzwPlJ$epCs)V$DM&JAQZDvR)NrfUn"
    b"mqMdcnOTz$#c>{MWRQs&^YH&=e3rQK_A9*%=dhq?T>A}ski!KK)p}9uS}p&pv3t!u{fF@b^P?vp+~4v+hEH!8AkhT}%W1oQ{w{5Y"
    b"S$O{FLehI8qv0uXn!&QdoQVjVx6L)+8X&rPscg%2Vpex<bX-H;qOdIg-0>cTv%Zr+GXE_Ci;(yEe|Q=H3SKSLv=e~LfO8?xDcg`2"
    b"HcR(g{*;sQID%j@c^7TonP-bqA1|a>E$Gu}40bi=7kS}MayM*jTVwW2E~qfO2X}`#ssYO-@Zp+m7?_8vtyyxue#PZ~iD&bZzvclO"
    b"Re!M!)%-rx@k#K+3+*&EXavHTr*4`KS1xpJO`~xuBZg4^4482#9-Y<Xe-E%M4`DYFz=alvGAP#n5>7ms<?1f2cH(3j(yIh$I50xO"
    b"e=(uaqtXYK$|<O573LjfD_(lLq`HQX<~w+ANmCi2dsSO^i7T3l58H`bdYWa5-;vRTYt&+Zk96NmRSZf)9L<yet&+TD=04}*65RZX"
    b"{T7O{RaqpX2}5{7Z%xo_m2Eh&m?(voN!!QNaW=me<N_mx=kxFcztlA|!q6;+7@Q*M6!cqnuBm2p34M0?Hw#ntGqK6I7cEh7nUx2k"
    b"x2wvNAG{85Hq@4I5@K()ix`FQMPd!y?vyXUe{x`05kE+3#h+n}Wl)pf@LLR#dVSd2J!T3r^YVEGkr1~p%$#*H!+Bm}1!W2I)ZvKD"
    b"i`U#gG6GZYY0B<CrK{MDU}gP6m8BWzsX7txF$T9dCT12HcI|-P$G@RC=XRx1y5)*x23KE}{W$8sX;_@*CgUdDdY0E&k6$l&pbO4v"
    b"p;@uCz#C4cQx<Xx`^4?9Q0mGF;m|wos$cf!1iQS9I`I8mlUOP{p-!q~=~zd1TAk4d-7r=RX3RY_+-4j()))ENS(TT6DyP2`0Gi|<"
    b"zb@u{qYs;!<qyJ)Sw>degH56jqNjBQ!ask49GJN)C4|!iCf>M6o=;h>%pS8cq~I4SSy}Jz*wgIV0kefIO0yw6u~_-W$5f_J6oxwW"
    b"L(;<upAijkiu-)(1kof)Vh06pjEH5lc*we;eoevI(j%jWGPthsH}5b_E=l;pfgf%UWGnpoYwH>Us0~HF$4T}Ez-`%p4l{x!InyR<"
    b"rXukHdC+OV!dBQDp2qLzrW|=>l;E(>cm0nn8nqjcGyT8~#K!ieR9Z^yIJ|{i2RLN&9eK1yvE963D6u=!R;0KjumbZG?re|<ZV>`~"
    b"ho0;$x`dHzQSZ+JT?&*ca-&W8ORN~&F*&;d9DIr}gxC$LyNmMJU?mliNnt;v{ri;1?v3CVCv=0AYjG`4=lN$icPnaV_3ec^P8r#i"
    b"g-D0)ds)2Pfmuk7&U(C1HQJI->730O-&>bgF`5HKH_ii~yl-qD>`Gi^y{3+ju2wyu(Yn;Et!MJkSlU5F9#ZZn^+%~o_Sb6$%HxIj"
    b"*s+bfyZ!Zseq@vwlnmHgLns6SwgvH`@GCV8TH*V%s32!FyRyHEhgcXZTga$AJG-Qan+Q-^)y12;FKdhEqX3vOH-_(|Btkb%S12lJ"
    b"EhfDTy{Kio`B=y`{_l3}?ynwhD8@vQc<;Pdz1$phG3bc%&oz7*Nva^pzNrovv}To2?1n#A62_uOS^B0QBrR8|cagz<27~GY*nX~C"
    b"X5eS74LBVdx>WUdZ?GL*XeQ6K()US*<zT(usog@uY<BRdYa^YCXuGw`$-(VNQ!~G8E00lI$Bfni0v5l_ac@U5QIBB_pM-gvqBg;="
    b"4XLEF1+=(m?&>pl#5Jx&xnwE~W3|<XG(VW`$9WZJ7^z0!h$6RTM0(T{ui)!S>II2ryLB;6{mo&r&jrTC|8%!2Y1EC<ClGxo6rYWv"
    b"?DCTH#X(b-qQLyVo!m3?A{=T2O8zWCU0(#t?^-#6+c}B1QNNf?(KPHBF>xi&B+px#SB816V{XG?k8;$HqHkVppogJNR_xJAy^(U!"
    b"ud*2V6Ze!(rW~agDd^Z;bZ>-?Hi3)xXh}9iJ(0<bl4DHd?y51zn&;+@Tt|j7_XNUFhtQ6QhwS#Od8PA9Y{ZF@`lxV%`*N11A>~%2"
    b"?RIaA9vE*R!Oh%4=>vhhy;*+&ef97WHFQ`xs!(`|Mh^U40Oa*2m}WhSo91y>*;PB0h_=B~C)G@beCmX6e!<KHyN!jK1Je`U49u1a"
    b"jKpOY*4<ilP2bPAM>7oz7$SvCIjIyaIe+Ttypa)Um)1N${Y}=`$*g%fi|-<S#uBATy|lbm9J25hCrQng>;X}fcOjpfUW=%D@{_W~"
    b"DY-0#o7px_rj}fd!x?NWN15qYk5FXwM4J(IgMjVl?CsCpCT;x*vUJh1^U6R{s)SmDQ`fVHiI-TI%LDev&a66qf(UshQ}*Q>&~_kE"
    b"Q=;tSqbqcq5SsH^JZwSIs)bSYcqN6=?Bnc`->E5)@ryOFERMOTBfBVWxaTmhawScK3dOzE)yR@v20x_}Zf2FB+*4ItbJ>BDHR^+Y"
    b"bmI;wJT8rHG*Mw$gcbx;6o02k_()*(+T<sFCm{Gqr=#?bV>OD>;MBsq_^a(rA}XXlJ+_?BntR04G-v7M?PJEWr9zOAK6BF#ss@(o"
    b"k{Nq-q#`0%xIed_mDvx5=OTuh<!HOx&(Np?^@3M50)B6z!D@kur;Y9%h)0x_L5B|w8#o0LeNVNr!S9q9sui#4nz*gM0L+dYqtEF8"
    b"JK203>o;z@+g`$B!3ST!R(sqInu*Hd;7FU$BWiRN8Lv)`6rWQ%^cx=3%{<~1SUIqc2j5IQas;#;s{^oM{-%&HhDR9UrQW9B?Pu#z"
    b"gV3cux=C`&%3R#b04M>*#JTYR`w0h#1vN6FzY#P#rrb&G*L${oHd-AiQf*pN$C^A)Rg+XC^e^q`^0C|~^lnk3tPwFjbT!ZGN2^j9"
    b"yv=Z_M68!kc0@o_gVoQg@K;-MAKsprjy^#lF1QOtG!(5Ll;bWHB3*tfkHwHWp>B8YRB?mk{ta+Cs{n$F^b6+%Zukcdb7twuaL{Zj"
    b"ImCKT(t4a;N15ijTcPeuJdCZ*kndJz5Jsy=j6dfq(!iPTS<WyqNZ<Nq^Y+FPUzg0+)B|^(6z79{h2v0qcU(m9*qeFy8Y{p`WS*K~"
    b"o2f6|0cBgHpZcrAkUiNzme9HrT6UAT@u!Bp{NPi9Rn~I?EMA8{O$C&E>I8oJM6SsTrilMJwE64q&QpQ=Mg-yW?ARddmytEra|e_V"
    b"ht$W*f88%{ANjR#jllyEwtDo&fXh~6Nbr%ClMrP3O<9Nk`Q)3R8n_z1ci=a#kj7VqI}x(FT<<LK;dJg>>AVC?I(&$g8tZQKNdyqC"
    b"{%H7VoIHIMNOVWnuS7COqQY;59~jMLgjS>GQBkuXBB|FVmF~>skyg+6##=roi)@KPrVD*#q3>P)Zz7YNao*I$9vzFk{Ad5g*bYrX"
    b"`3njuol&G`lPB}(&bm9mZg{doo?u-<duK`f0-q0#b6@IcE)LO_fr4*|E8VC@sF6V>;rx9AMKqQt1GKJxhOQA3-O2p*FB6Oi8Rh?8"
    b"CC+&SXcl~=J+FuT>N-BN@RxZ#SdjfwNV`VU2c}z5Li3UU27zOi>M@#--_M#!|1>6*QYU^+z*$va8Zi|CXX8N8?-yv%Uee+0vZ5r;"
    b"lIN;dnM}f%Xz}DwvJjjGSt0Pl8$S=1A}sa1V*Xn`!!D_fEZ|I#rMq2aQQDD&Ry+}_`u-b@<^PC6_MJtQ)@D}r`_41KPf3Z@H%2xt"
    b"vd1YJe?rpEIi4Y@C)=m87pD;CQ?b$%X!}0Y=>`(dzpDs^SbBz@aH0av?S}g5%oN*djp2e%YM7CW2vZms<B9^O_{Xv(BX=!R5bPNj"
    b"<k`NpE##m}#3Cgo*o&F)a3g&u+-v^LYeQ9T2G~DS9N3NUz$DmL@1c&1q3PrxU(8cbTa^{m-w5?Tc~x2?fzr|WpA@yr*W3)aprYvg"
    b"5lF6yDZ4GtTM8(Y{$yby|H>0OD@g@}PX<$E<ykcxK>v=d*fjr1b!8m6Vac<AU4J}S3XPtLe9k(Kc4hB14F|pNyrUb<{JOs&1~8^K"
    b"5e}Di-hgo8;9bw(-uROKeM3T?{w;bb-#|p)i}_*@Y`?)<CmO_N6k*RO+hsa&__<@gvocgde0}GwJd6AY#sv-T46~vilX+sg`qOKx"
    b"gqgEuwvGg5m#)UKCU9wLCrO=#F{Yn?ckv=b`<-)X9h9GffBvHA)6KT<?Cjr8XCJ9y@99mhNVHl>QR(L2Hjg19B&~|_+6|3`616cy"
    b"0mh#>Fmfx`ImbkXuq@%uRVVT^e^v%+q-zKpX#uz#wM2qx-cXv=)*I5u^d%21yPkBYLvA;*fCYXAa`h~$iO6+_+wf-L3W*XFb}?T8"
    b"JOXvh5won1dgsdrf?WgKS6YjbMoK(%T)wy13jNr&+c6i{WCll^v&L6>e0|{M9UN=t3RdWtCKS9#z?iiX2F*BjzPESXZ1UsrdgFJ4"
    b"uU-C6!70Kl6nB!gT+sYHb$#fVxIGjVN`5Q#wOl!u3#TFXK`Cz&M^NI8tMVy_vbFbmKuLxQqNM|Gcv?e)DBIu}OycEqZnB2sxQ^%d"
    b"C9w<g<Z;ic1^lS_>^Gl#?Td_~OO^!iM@n?)@wu$@?9`)hY@)2;+c$6_#3mWUXyTvv#c>`hQ6|&4FCf-Ta5P;)`d2mov4Q1hoKwJE"
    b"(vq#pnrA>hqXe*mz3EAZNgqqeyeISOz4N_vM(8(AEuXiaX@^9F+YyF+Xvo^QM-XoYlfB@hnBjpb-*<1$0md<#kvO%EuLXc<c<)@v"
    b"h5HwIah0-2jqOMZ6}Ru8HQkb%df8{_Ve}p(F0m{oCgkQZ_y0kpJU=HurWQi+6#j9zASFO#Rq$qsd#bYbi#00uSi;!x_cm2;dVmIe"
    b"PGU#u6DEwYOt`WnM-IC4^0Y`~v-Eg4Rl7_`Gj#<-y#B*QL5nfdc4&3)3d-?6`95pM<gTG3=qsa_hA+pnvXl!$=S&y=!`9N6i<$D?"
    b"P&qi?p@si2RODQ)rdr{}6qh9&cQ~az_1W-oz@E@jyftrK{kh~BCKHhQ5mWw)wc;9ovueYCuJ}S~iSCxYl4@qgHV(tgpqPTb1_>Zm"
    b"PaBz-)8`$^8_CvrUd&FOlrj@n{>oLHCicd#M4jo>G4Y4}+nPPfH6jbOKV1_N9+y<EJpb5+zYE&vk3(gv!_U>J1&$;GxENu{9NZHe"
    b"k#_DaZH3@>ghvkGWR4E7siLBb!FB3)kUr_#C`^_MMXCw&B`3^(qh&vfzPDwoV_`8_a=0O+ISt=xM1k11J_HOviXwGhH-DwGzf>DT"
    b"oYv0yu1q63$!bq_u-a!c;tob-@BFY(kNkyW8<&4ED9FUZ>+tfp0w~$)zpoJbq?Wk+;(IygkL=R5{iza04|UF=Yri-s4@P^Pzi%Qn"
    b"Co!ieMFEMP+)-d`sJA$4=DsU$Pn&6EOqD+q`2s)WkiQf>e_H;h-<!Rto%Md!i^LNZWv$!O0{E^3(1d%dSPWcDu8x-*+$KxM7fTc@"
    b"XJ(qCsjG|6Sxt0=%>?6;US<~EhN)L8nGc#@!>($1{cH_{uekg*WUNxdx28}|LLGEiE|9-}rZ5^7b52=`gX05G$%zXzT`*|$^McH7"
    b"ow`ZCeUKgtCa?pf<8oOSDlRgPU=O$lh*J8j@ommSD5dzLrh9eQXEDGNg%-47huF8XgLkLFGIXqG`Sz5&n}$b~TCR-Mc9#QIOKgL#"
    b"?YP8@kh49&9U{0~)~Az_vll{KlGMjJkp|>N?xaWoTrdl*dMkvV9!`5yLZG~Ki(h+)a+c9Z==NZ&0RXGjROe1-><_nO-W@lq2W)1L"
    b"P|w~$NbOt&*K!5gwZH!7h6!l|@)r2+K;4$c!4X)!L7BHEQ%4+;S%lwX8oSm_`}_(I26Sx3(DMaF*s-8(0k1jkCBwBTFV&u`hz$^g"
    b"FOZgBroen6WhCPbN(F`ZGCCl#-`KN|`qW*dA}Lz5934naktJ4$?j0%4?5S_ga~vbOZe#<(UjqyKP*Sp_`u9M9iZO{SKD{BC*G$_I"
    b"njWi^L+4Co|K%N%w2v5gxw1}?e_+&RL9+IIY_rzfsD*j`4R(BNM|GA>yK;pAA}vh@kfYKCiM@}|S<waJ(R`FI<-IGf)banZAA1*X"
    b"#O!I{Y+z_;P=-GAH`+)ZZx=*T%YEo{d`#Z+u9`~EBH`yN4F}lz;L&IBHhCzEiK7Eu$JvJRG5&fBoH^FL{x$vVymswW-$eGLtUe9R"
    b"^eo->vzB@o6L&KRu*4(5Ec}yU1&3J(Ihl!Czw|pfL(3GcKo>9QM=)+L?&By6VD)h-ey_c1cm=63{N^#)*O!+FEK$uYqY<dMOLB5{"
    b"Doe`CT6YA-ayW_RQ{;_I+@_qnrlqg@(;^ff%}6yBS%YvZD<R42cMYUv2VYo%i=NqU=~V@2peb&toB?KF2^7vTFS|KZ<V9vtNJlZ-"
    b"t+x!FZz)hnf1wHjT|NX#3i1Y%Jaf#BmMwsz&_}?zaLO+3kA>^}0$tFhs(cR`n$ErqtPXYe2R=TY4ojRfNTW*zO&i0~>;SPxr?)ML"
    b"xm?E<@Y+LM&qX-;Ak)*oL>iDAPXH`3cqGy#Z-#@t0v8<}EhXvZKA=p*iR@N_3Fh6;;;+DipB(D8Xg6eYtk_C8nDh;6^|No}$^SW^"
    b"E}1^cXWk~<Xb`PGQa0KPQLycmBkkCs|HpDV6sr&6l9;fP2|HYwS14cH4pzo~cxst6Pz^W_DTczTe|PZr0xX3UB3LC^Ti4XA+$e5^"
    b"0ayaG`(9j<j81Xj*63O*lvzMYQ}9~>eMxdt+)yJ67M^S4NtEz%9B~lzc;uzs@`0j9JiEw#c*pK0ihZs6a{l!0G}84!ZcY}2?Wt;6"
    b"qh016uSI=6pxzkn5w|_)2m%a#?$oaNg^}rKCSyETXNG!yXXWA6s)-%>n66LCvbrN}cWuZ$FFy+-52Swoa$kFWP8R{CK2dyi>XJpk"
    b"mN$*d1wpXESMgYj=Lf(Xn*e-1O1W(adUr1H(TYnbJBoHZo0=lmKkrhJFI+Y@0PFBO5Ex@p*(%Ah(yx=@z6m&_lT9O)I%6>4&b>`S"
    b"j`goW2;ZzlgpvY2X*6)0<f{<n5gxBG6xWhZF4=7)mok;hbA`cgc3Dp2dbe=7ECLz}i2mp3S_<LVLBfEqwko8M*ot;nicJhI+LB_b"
    b"fmz3NzQX2$ZhXtS`X?^Yc|OAHg{UGC>h?q9Y>mWYu|6q{2h&02PRn8jwg1^67v}oq6pJT0iw|mGUhL*KyD@XLfcO4l3AP(#hh(5D"
    b"Xl3VwB>Y#(@#&{1v|V2BVJjHhL>c8Bi>*9Fj6wG4ii10`=Vz0T9oX>+aW~}O&<mnTo_TBHf@w6@UYwA|l$C63WKu)z&1ua%Sd4ZP"
    b"dpxS0OJ%V*!91`3C%~}bpj-t5OSajnUO*UfKB4SV>n|`-1R86xhVizx4l3#ru(1yqDPgcLY0>yNl%{6iAj26<{9HXqbul-39KRZx"
    b"q!f9>yUnzdRZBtP)g&V5^VZ-L`A5OS5;_M4ul<*~JH&=vff?=WR1>@f8Q0bU@kDK^?YD&?AGY*tMopG|k>z-zB0zO&H1Jd16~?*-"
    b"AlX090!(&a)EDOoQOPW~taco3=jctgi?IZaF1n!qRCt~#)*0`CZg6|<JTK}Za~Mj#uCe(Iwro_}L;&;<OgIsGHlbU=OR{G{K%*fC"
    b"!8NJs2?1u;fupjznSP5N3yfc#t$A!P;j{|}F%<Og@S>+GFZ=*(ryuh#Y3smzJj5b1dA~P~8_^1=59-X6*Pu8(do=1egRT&)XTl30"
    b"f@W2I%aBL5`M+jgFo;;f)0`N2Q|~DNPn9d1@KK-1i0|bM^e9vvDotDM{2Bh#o4kfD($ZPx9TVuroPVHTy+;fmX2^7_uh6c}xmmby"
    b"f@rnoI#t}l2pf_)WR9w#!nbL{Tz_sfwUsj}L=7i?$sf?$<Dy(smS(yDpQ0uSiTbG6=6tO}?#UhT6)5d+KHD1NtcH_Wm203)A+aaV"
    b"8XKomSs)xjQ$CBz4?bRveq{=<pvu1?aOL`a%3NO?JRE2Cu@LALWjnNPdhlL5#sd37L{=1ZyoO6hUgi0VKQaY7Bc3Ei@d!UtDJ6Ge"
    b"v!mI{RF(McyD}N&608V?LW@SzM`H&glCV%ek@>$&7elnv@e%EAkN&!d!T9Rlol+dJ7V~EOcIiiz41G3wcfdY9!<d*bLaw#tSa5>}"
    b"1btS%p4<~z-~pb1?HSM;Bi(|@-0*_s4_2`y&ZZ(_C0DrA9p#1RQBychCyZiovrXruam-!@Nji^;$MUOsbK^=2A*Y4P%uJTsrm>~l"
    b"*3=8*-gmUtr{<|~2q9M{o#}}X^jA0}%BEr~E`JmRRDwY^4@+%dRT6GvtU>4P$V#K;4|>VPnDOSdhc&*-xG|o`_Id`dhbd{n9VS&Y"
    b"H6R2pV5uJe{9)B36v4NQ^<W@IL!QS2s2&l%5{#e*b!Qs|Vb5%aa+SF2zqQ^^lqYK?8YQ`ZPfKDl#pbBonw;iAN5qhTM=asMZA{{&"
    b"x!&kT`Auz4BKgWOy+LB~PSMJ^6z~P?{!<sU(lBH>0np-{S0G8C#VbEhDz0a+EamCP9`L@5)M*kAE21SWuI`Ws%vCorpPmCZOUa|K"
    b"8oKO%z*l16)Rv_LPEF|V>(`Ljb0Qr-!!Ef3*?DHcF)6U^-+2OL6c-O^5ioVqpUS@nWUyF)*HBia1Ewdk&_P5mmDuUIj0(+@0S&UE"
    b"%gMJVLV#+#Er8#f?!;(n57DxsW}~;tlMaAX8T-Ilys@#%zcUC^@B}d@4WQ~YPR{GiP<*-h;s;nJ<W2l_N@}(O6%F?@p6SmgrTmdT"
    b"djXYQ$xp5f4<I+QgbH|^7<a&5WzsJKwNC?{%+{<*n(8FAyVy`GLR1}Lw%_F`S-SLX;sbaya71ozT4&c6W4CCe?;(Q8vWmBGHarLf"
    b"{E9a$c(69~^5Rm_c->CpgXmLDAtzV`tjG2vDk5YNxSL+=5uPhaJQbe}aRP>sXJI;>BV7}bU;{nE;gX*nEh1L_`6Vp4B?>Q#vC7-k"
    b"6Ux&#;H0I=54{nHF!!K*(8E$6^o(jI^$KN|!l16%_f*-y3MnHke5T*iL4Q%Dle0+)x7Ea5TFb19<GN&^`EL!+6FE<dWQ^w}?s3`H"
    b"pYcrG(i!h`ozi4ioZWZDr!kb538Gj#2=NVcK2w#_DsI952QBOTY%S86Li?&yx7tgt+Q$20!<oRQ61z+nGz5qrSbG+u8O}>Yq(4KB"
    b"!nAd(wG!uJ0b)W|U7Yz~_;E>ng6XaWZmXPk1ZjUS-0#m(4&HmjW5y9K+f`L$@hX@C&`_w7!?Owiic6nPDb%ux35ARdhF}_l0((BC"
    b"$44#XNRA;#==m~Uk*lCLg=oj|N7&{6y`%WR(~1kb{2QGJgkO6!sU=|-$*lse@8-8#3pbxVcdsZgshkKfasow|?BsHcR_xj%_rq;h"
    b"I|fLe+oI6P6T5ugB-HsPs?6)<vz-6Epn)%tq=ssFJ`)nbrDd&!wcBHen&!a2R|LrNlT^|xwkB31dPY9jnJX*6!E;N>2Qx)K|549j"
    b"kW@6XrKo1UHehV;l~+HhX);5G{o7%gI%GD3;$;vV^`pN_fxAUcn(wSv&yySBiV3|HO?7~tw_;w!KmaQLObw)*`U(YPq5IX92<O)?"
    b"aWHXt@F+`$v~l4ZFf~$Pmwav5zji~dPAly_mNWKOe_j_8RG_)%iD4H!*w_}j{|ESXu}v~gwvx-3T84U@a!iWLiEz6d2(6)}I%Hti"
    b"#McJxp=>eIRA6-*yfGS%DF_V>MbUJlJS9W72{zOH?Y`(3QfYiOv*S1BWfiI-$#?a0ucX+>g;pxtJszJTJh2WV1xFn}PYDpvm=DB+"
    b"&Nm;F4##c=QH<*ww81SSA#rzC#{WyRYhWxL_^5s}7plE?b7miW1sFWD%1pM1CINW!^ukZMi<52R`}k>!?RmXc=}CCHFf$l0)1Wud"
    b"I&>Yyq64<dCU&@3PbVh{2^@6K-l0hN5axn1NQgOm|59hKDN`SnzQLD#B%O{df<8;dw*`6wt-f2Kx(@{kSehM;Kn#~2*++vx`%z`;"
    b"1cUlY$O@CrgykYnO&M_!-+$But9WK_Jk24-e4l6G=V)J|w|FkDLfCT@b^5(s-cefeNCMwVLufqLG0Dj<U9YgUx2|<D4M%MtvX^3G"
    b"<~&rcVYWp8Rft;$5s4Pt&yYYcH??fS##*a_djF5eT54Did7p<<VnB&S+az^oz4PG73Zp_Gjp%2q>yp{qIDp9pxEbA-6wHR?1fqi8"
    b"4M!67PJQS;6>!?>{S4H~kzZO~{%Z1o>NO(_se*QuZPGn&K=%B=aDtEl*5$gsyRoF>I%+B(?I8<4lTN#}0@TD9J~5dZY)~xX!k6XS"
    b"uhkjizT!fRuL<|mC``#q_g3>nx!Ndk#0sN9mYMowUkh>6<Gb#GwHD#gY)0-7X~WS%ZF+oPavROFHo>k@5>-Rb!CEOz`N6H5z@bD4"
    b"qtn4Ire3z|bT8z<iGFd=>!@xTwgL2-(&h%vEPpx1r0(oH<NA7wN!-Fq+q->aQ6y*$TkTz_gSKmuEgAA)Ti+^><rwEciOn)-p2TuI"
    b"4)l$0r@F$0Q19$%h}w+4l|LS@d1M@p6*U;9j*x`23Z7PbK=${*?gSOu)M~Ho_mwzkX#>}^F3rko(91HOWgCIf<GWw5W4eb!mc0#$"
    b"ajRpLqX+#`i#=<5lmgY*4z9;D_6WjFGfRmr;q<kE-y*ARiSMzCqU)c#H;Cq1Q-6WEbZcvqVKOcNp1i)UyIk<p;qJ{@=@~GY#6XGm"
    b";wf&?VJ#jIIm*5_k+Y_hFlevp<k~6RX+cH&TENh~RSSI8P2gL1&i0Xw!&i@RtIkI;TLW_V!?Km?sCp|{m>NLbUlRo*b6(+f1ZJ@4"
    b"aswNxXsbDEzdCy>BNC|JvyFX@To`fy@)I;^B3Tb&Cz*z%ARyrpi$Y(N(FhKnYubkbHl6BWm1&*LU-dHLe|w61T`@aI^7!!KmqvlM"
    b"(bPb-T{fl+2qB`2_(W}l#HbM8Ca?>O+C>ka%PQh8LS4rdlOA)asMk`QFxy#E%t{Qi;}i%3BH0huD$B{7d~yE9)_27JnyrUMJzufl"
    b"cI{th>{MP6$s!_!fOieR)JEBO^u&l_rISkGAaIQ57G^ha&efq?pim;3%-UoC-oL;Q&J&t%V4yI!uSCW~3`XRelm`loJMV|+!Z-_x"
    b"pMmuJ;HqhGbv)D^d1N|7SG5NH_pr+-((Jo3A;6`KOq_v<1x<M$fyepbnh#ZE&@_p5#eVSdfHNO|9JVDWcJF2#@wam(rf>dc-e`^Y"
    b"jQ$+~e{dmDe%dX>l3965hN=?8*dG@9(t^}p4&ExLw!U*EuNpgh@C*Y<X_`Z(1K<y=ca(ul!YQN+-Fwv>5@<7emD*2*S27IP_XQf5"
    b"5>`5KlLy+VBrhHf^9RAJ2)vT5Xn4jVGoQay4e;Q5=VxKy`8T{*ke++#aHIiAbgt+#9{xZz^Oo6GV&N<I%&*;IJ{zouLH=$@8Ji3k"
    b"DKA>YvD67>yMLv@mIOj>qnXWS7LH%%kGU@~B*pkxEzRNdFW$c^>vC0JV&Uhi92#mftI4QN*%PM+ORqV4>FY-;1*yk*LV=5*3c=?~"
    b"YM1$=jPMctE`)(6y5atI^o+uRk0onh-g%>UD_yP~zNC}Ic<D8mTU6boOE4q^ZR%Y*zB3TMCC?w7!QlVX+~S3Z{n;)Ub#xX~0h>=9"
    b")noi66&mmOv6v>{Rn+@mEgZRHU1z3&p(}+%%j_<ep@4GUvq^gV;MSQF;eOCFx*?olor*RKMw}-fU2i}gKbMzXk{QdAY;?nrDo3uR"
    b"MB~PB>KSRcEU!;M#Ex`~7$1((7Uu6VoW6+K%);OP;rfZ=r`q--4XDehpeWeMOB<=&ycVVE^CraP@;Apxh60%~i5Tr|DxTHjz4n7h"
    b"+)=<7dY1dP<R_@7vt8-FJMzDXY6SKxn&h&bT3-bqF!-(U0Rx{C=P=f_Hu;~i8W+zfQ=mD=G|BE5o9Lx2qW7Psl6HdIH3^k~br0PG"
    b"0is|eHT3HB)@@`kaf!aXco(rP+G54XfZpR``UN<#8cGlPNr62rmzxD~E9Yk}MIN}B6}<iK0q*J{>djwATbtstB#S=xCEWA<YG*eh"
    b"$q?agP*hIXObDw$31w|L>~;HHGU4<znWiv92!G4AR;Kq&C%>|C`!86C_3%pdxnuDX+X6ve#Q!3p+hi|EI&iqew!}-MDI}d3X$rbd"
    b"Ig6l@e}A~SK{z0_2_Gar@duv5pV6OA4WE*r4K$je(N}PHQ0FwUCeJ8u#t?=Bv4yuZ@ZA>HW?%?-0rjkxsS|_n?5Q6~F%y1;g`?7j"
    b"-=L>QoEb6u0y$`v^WqKFAg_E^Wzgr|qwlIPS5nS`aDngu09W3dN5+4SvAW|}VT=X9X%snbe)7`B*QTa;x)J85{(xMD)_EpJbl2y)"
    b"`z3ji*AHgTGNJC%Bu>p<r&31+w#kry)QHhxJsU>$Bs-}~X-9f1Th>S$kY;e#cGp%IqdJ%;jPPEDpatoV6Oy)1a2aKiqRj&fVNR|7"
    b"fFv=`Nwb$QXM=Zx>n{c8#X-BoB?gg2f>_d?M%I9*{=^1o-F31jmGL5rqYB{W9`l&5S9V;pgoHc+j@F>uxHtxFQts-;WHO9H5Us@G"
    b"`A3*iY!<rPR&THnNS%@W{ogF{14oM#rB)p1r`Xn?pMqjtibt$7=u~n=*`w6I>Qv;kYmYqQ=HM(jTXPU=anx|wi|f&T(%}L4ZwDZ{"
    b"z&u4kG@-?-Zg<^=RPEEh6Z5J)poci{2mK+(xm!#BcV^AhhLtw2gfD0nu<p5g8t&E{r>GPuf_lps)STp}qPd5mMuFn-!Ds7iUGqw*"
    b"#<vgj+_n5c3WgJD;$~T?`0eTCrz_Gd&<;ExX{ac{IC0P&SK(X!2GA$Lthx>L<2N9M(pN+c1liop#HdIGO1`TLNXLx?4P|~hZ1MRH"
    b"yCcS29Ca->0gsyP0d~AWKs9LB5s0O~#4CshY%6H5u4rvmkKdah>DP?Z36|(N6O8xFDQN*{BW`HrhTFFoUdr>d6VBhZtK{GIJ8faJ"
    b"A<+e0*Xs|O_MPn7FknEEvX7L9o|Ja+InQ2JimM*EXpbeT*oc{uR)J#w4bX6N$Si+72GvTvQB*$Y(l77qXOe*AA@fIEX4Pl|hV;0j"
    b"s0|7Q3t{Za-AV7Ya0Q!4>p(3`kT6vBq|t7r=KIBN2&($`=Jk><9_QeqAD{N2#5!4FB9{l8Z;0_!>1uEgq9Zue4-wcA!DSh-5bkwb"
    b"gEr~dAUucsQ8{l#p~UK}@WU9VHH8kyy9B@L1H0CP+C0W5PW4>jii?JdB@!~BDUu49$Ly`o;jvz{HyOeT>^{NMu(f4hmNFhQD}fgi"
    b"9&1~)${0VUAqFpTgZ8tj_*baLaWCOfh1Mk@rTj1qli?WEo4i(@lTj7ViZ?75!+<WcU52u5D<6a*@m30i>*TgQL^oA#={Y_t&F+~<"
    b"(YP9N!k7pSEM>^!Hv-FE74u?YL`VO(VkUG_qM>(RJ+mtGTNBE8nS%F3$`8Smq!sk<jj|(!=dh*kaOX%tGuVc_8xkKUMLDFSX1(nw"
    b"?3DJP;waxDQqi8Ugm6>><V?AmlQbQjBOwe~NcDQL*ul`;@~9`koq$0A?L$D|XIIz%rDIfKN<wlV#k__j>WQKq3x^)~1h18#P)sxu"
    b"msWiB>7F)h88+a^V|0_D#71Z2M#L@Yk;@Xbwyrx-!6q8(PAS1EY2im(KK1^SxsshcuORbQKKcNbCF>&lQU-r6yu2oLFD>r@nKhc|"
    b"ssuA3oC%?eDM!i2e&&}_$;L<}7D~23vC=twy#)@J2Ye#N(Fn3Yb5oT0!YW~5{!VWvizv=w9KOx9w(rxiLkwv|EX-F6^Y^c^6>+fF"
    b"u1`Vc?>kCGBFbG&PvU?<l+W$#`7pNr&8)q&_X9${RkAp`iQ+13Q>mo0*thgUf<NSwXZIKDN8{5bF4_nR??EWDH|zkbu>1)@x&krK"
    b"0hKDI+pfAs+iU+P1iAe%Hr*6sk^A{kAU8U+{6yFz7FU?o^24gF1O*RTdF)4f@;j4sM>JG(c_%%e{F)bYc=G6Y1Lr(0kav~6XxeSU"
    b"5xQ;)`=L|wsO*+cxL2~sGyQT!D?4oeh8XI??p6>7DVk<HU&CRPcEEpe)3$+X43Kw9ZfsD`5eQ!)67G+;^A3cG{`*tev%~RT9$bxO"
    b")d_?#(6INKG(fbRKSVIw#j>4V+JDhIR0Id+JPzDRjM=GZh4D@*3FOWBw=^Ij60G9<F*Zq{ugAb3NXgI~T1<JvwLeY}xa~u!1lI5d"
    b"<x*h=5B>p7ks3Aqp@;EM&-S%k_J}3GgIKzTlvIewd-L#g8IwL^YoF^&0_RwXCn}-T$`iNO;GAa14#~o!xH9ZH_cTkPwE-^ea1}|9"
    b"C1~^Frk<fxgJqjuc1XGUEka6Sf`CGqCcfmpMCM<B$iWr+T7Ju(pp_Z<(O`ha>9EN$GUS2-F~UkNaR9m()e+Vmfw|5S5a{Y2vK=0u"
    b"aA5%vTwJF}1q!a=5|D6f1#a*n__}`bv^RA^-q!9Lk0e|JzsOV#x(3@)IjKtWMPK>FU6((PJB<v)x88_B<sI;9j^ofM2Z0=mnDct{"
    b"pAq+Di9M?s|LaSUpW;bO5hDbW6``t8pIV)31&O%;5Yt<!hAYmOx5{ja<(oBdf97*|Y&<{fvtPt~kyaw@I9U1uh3q7QXkx1NsFgd-"
    b"nHW6Dubj)E334CW24$r!vbV)^pzkQ33MA}}@TAQE7q(p%&Dm%SwAS<PJHiNU2~X&wj7K8Gj!;r_owyD$*S%}NEqkrd7FsSCl4Q^B"
    b"k6y{w;VLer@`Q4S3Q43MM?wo#hEir9n=l&a(rU>22XThpHDr9bIezBA7bvTp+~2R6JpC%RSh<sEitnZ1{*ytAxA<2ZXuC)G{syMw"
    b"45iPQ%7`z@ep+g=glC^)VH>EOf6WvN_)VQR;L-LTSQvQ!#+@2H5>VSF6+KGg`1*k0KAR07uu4IvAUlh}V7%{GCa$3lvRc$LU?AKV"
    b"W;J1UIK2w$@%&nhFYjp6$q@d=3cZy^@0q0og{5-fM`Bx7$&Ig;>dm*<rLAD|W+$b!8v#QmUOX*kM?LLchqw0@=?{0a;*a++*3>i!"
    b"YeLfG{{s1&oJ7r$LmaJ(6MaZBmf++QHH{o3V(4h%;o`0HK&u_<wGo!YHJAAN7AFT3xLb`f>d!0)>YMnBOqsRQ2Cz)@DLuqr#VPRv"
    b"Jh6{}mkZRRmRnIf?f(L3l<g}4+oS(4J^X+#qnL5m(o2-Lq;2Pt4~&ROzMAOXc*4zu5-e&6u^)ZVw%CvonM33WdD67j<Wa>$>F>aH"
    b"a8(+wQnS(N?v>)dM$4$$09%r4hBGi$(M1TQfGI~9Py5GBQ|~ZnzJz6zP;h47<SK1X>epOE=tvh*^{}L#Td81ouwxlXkioVgVbSEB"
    b"V*8TsX;IwP`57m4OCbpaoM`Io(-XGhSLaMWona=m9l1XDSHO4|N@vy{;$QA!BbGzpi17l?qPo>}W!z{Z|98V7(IMq<Rdi#MHsqgf"
    b"9H0WHRIsQ^7++y!7@R?m3$0HUX_>j|&Y74goam7bfB~A4g)>}Xgw6BWWNd}Jjl*HswL;Mr>!fKw5HRglON6<OJw{ogT=J1R!~3is"
    b"M|mK=YMig5<PSS>miMJjRD{k;r0jR^{AxFdnopGMS31s3T<{!6aQ|@<!XTF*+55Ju!xX@~)vZ}J3W$gI(e#2+XE-2TgqfcX9)3hA"
    b"-4S|=qoc{wvN%q~LqB&XI@-o-m~)J>pR3^<+rfmWg<MpF?J@*bH%P;QhO~&~Wo2bMhd8TMTLzgY795g<bAk`|@wB>uv@HWo01cbN"
    b"KvR?76os0|(ISn|<N)vBGwY~3$$!bV$~Pj8tAuHG(r;O_h5Iuro-3M2ip6m0gQ~?F%Dr&!Eb{Sth1reOI)vu2BVWt|2}0v3?RwC$"
    b"B8=*d>YzUGB1%9Wk_R#gr{-<mrN|P7Bp<2&jY{1v%n5)tEoy-gaM6C^M#^(bn)L)Yxz+J6=5$)%C*J84EJ_9CB%6q5;^M8BFC-e*"
    b"l0Q14?eppZN_-zn1<}htf~=5^y%YX%RRn&yH0#qn42uv{_qiiO?)6F;z8PgHMzZ~T{{uBj#_f2iF$B|idn&{qJ#t6zSQPtYP6O3T"
    b"v7zJOta1&^RsNF8;u}QQHptFfc7OK0I0HR!p>Dp>jZgJ|)`Z%G;-QoG%s5VpnIRE(c@E%$U#d6~+Q}p~;-;5nRu+FxP`)%6y*yx*"
    b"@j$+1++2UhHFs5b%<nM*Udb@pW!uv(r6t(c<H{S0)~vEOFuyG6?_DUEIqkL@?LQ>EU)|q!<e{U3xgQ_p1TqUPk8FzO66mrk2uDhE"
    b"P>Z28$~7!58oRLf|1#<;=XU%bOU8Y|Y?-b&4wT0~ncK{CfKRRd!BvL`W(d!ZIa7BvRk9mQmyONrQ8cJy;tK}jc9Bxcu2PaYX#)%v"
    b"TPpJ(JTFZZ!Quv6ybEPe)p0}GZ`)Vq59h>AW>JXSy|GqNXzU6-LC32rc$$_{63Py7yJD&zq(s4})d&g^{?K$Y_RBrywmr8yEnq1u"
    b"iN<VP*<)!1d7WxLkmQOWN0NmP8l~SemFwB4GM1tX8lK^^`(-l0pNjJlGu2p%;`9CV_P!qq5o0|Imv}UYp1)u-J7$f~Pq#S*bGAL}"
    b">gwy^+Pn>2MW<WG;ok$a+ZMOsHi~G&lu)RYIUGfy10r|$2QSAFpt_o>MCX9t$TIo_E>|yGn1t+}zi7g|cTA4vrmyiJJ({x;3{({W"
    b"P^52x)46O>f9=q&oy(pg#of7ct<MF*ALcZy!#Bp)9m*>JT^43tTF9UyvsD**#fRf4a(zh~z2rLUBap{2<L+nU9ula$LiwyQ6%Qc9"
    b"AP3&z*7DUS{dEH)iV2j<5K_0#vO1iN*@VilOe~do6}WfASq*1CnwU<5^<Q;>PhuaMv8(vJ9eG|=n8%rKjAmUAUt(9uG6{bJ6#@}8"
    b"q1*knxA66F9+Rw}Otz+z^Vf1P3)An3gO9#)`wGiM<L@!$_4Tl#-u;meF~UX8frDqo*pTwmD}PxB2ozT}K%=Nss;f)Tup)vJoNX4-"
    b"mP=%qDRK5bJ8lEW9;;a)2-S{mx%B|AzWPVThoNz48z<S2Whhh!+UT|AD^*-``HS)j@LvUWEwDhEDMkA}2@h^PJGARMvpq@nxFr`*"
    b"O087z`RxX7inr(+r6<xmar-<AYs5=wX3qbyx$o8?G3AC9ed$|gRoB-%k3q)|(a3p^@K{IRwkA8YRz2eBpR#+-EE{N@NG54oGz^}H"
    b"qv}O|0L-vWSHruPgPRbyEcGPf{^_=mu;Ww3x}YE-7cu<2uDu~gk1OW$ykwW~b<)eU-~oCvLA3+XHj6oJc;INjVh!e{U!w#35uj&G"
    b"YgtlT;@ae_n*0`SeWCReu<&bJj|wi4K0sr}=Ud%_vPg7U31h>22g?m&WeXr>V?-q9#-jz}g*!RxBDL3lvl{dv_k-T^g!&z57D(QU"
    b"WGC!>&#aKFP?SIS%M8oVGAT=&6{~Tew73Uc;X&R<=M);7Bz~8Z&qq~(T`jvz0gv{1O4D<qsVzo*geVqc1D6lNF}bPL%1G5V?S4ka"
    b"k|Q27O;}&bF+ju@#jo8GBQp!`mIumA_bZfhF1WC93$WRWzuFrDzrYS7(=xsaVRrtU164#!hW0HdvNlf}`2Vk{O=0uc3x>bN{S~w_"
    b"hr+`Xw`S%ricKhrOD*{__)B)Fy@q&mgg~XmnR{P*Yv(JZXHLcF-~j{Cr9vjYpXn+SvU6{8Jv2TxCPX=^wLuc>5yiMF?QLGAYR?&t"
    b";S)B87K*R-S8j?C$GhVZOIP2TX5BGE(`CsYlc;8u(b0ZsB3leZgn<AXJXX^`B)59Mn%s)VAyBkD`ueC4i*2-@;-G#FJgq?cudGeh"
    b"VZq`Ubk@KUn`X)!DBpCn9`2<%nQYVJE6knW86`09(jOqiphha(O2s>xIotwgXjc5*8MO`Da`wV%7wD-1UZa(b%=1U#d7^E9Mdsd5"
    b"@xFwd{T?qrk2Gh5*2!^2>9>y{wCxdjIBq*;4es2wQj%kTB;97!Sn+(XRB6?!72ki|@eAuRqA{w5Rzmwn)kCJ;VTrEe+(ETyFgXXQ"
    b"4MFFYqw~Qp%a#+#ikhiiT2&YX?gp6M?y$XO=u-Rv3yY9K$ibAJeqxGBLLFpgI9fAtR%3ZxsPaC=MNLUua_uHOwx`1rld9U+sA!La"
    b"_wv)$ZN1*mbXQ}prqC_(w3~y6MdAfIabM7d9eNaKpT1^|^>2}EGGaoCCW8s#Lq+GUru5t_1~*DhLg1*K-K@0<gs;_mI3c4Y&I399"
    b"6zovFTB$PF$t7>DW7Q4MA&57xlk@GwrgV|qQe%IHY~)6&N{`Mt6`@o~qOJ%La@#kttPd<K?bxL=96vr(G4cv~$EEt^w$H!&xQ1=9"
    b"SzG}T-IR1Q=w|-ZWz&)cd0ULyBAbjq2Uo`R^yZx2N3_g{zcLq98z-K@^{-NFkyLK+8jXyUNSLJ+7XyZW<0~Q#W4EmNFwlqsvQgOt"
    b"*G1xckiNveTnr}$Z{vN~|6eY6mc~>o_VsM+x5adk*J%!HYL*a=3Is1X(>8x<Z<<x-+n`gmK=2e>nnj}2knxE|-ok}=&E>6kOL9&9"
    b"ztUq;X5W(dtkZMhwQMK&dpQMK#|><2Q4612W(7{)#xzD8uZuu&bYuovCJC$$eGmBbiyr2L-$J_TQlmw>eJ8gW1z+#FRlnb)0GQ)*"
    b"1C?Gi(~t)|^(j~?<UU8?z!xS4e<WpVKP0TR%rX5b60lg+jo+wi1KuzG73}*^U5a)DlRpwmjrcr>o#$PCzAj3c|E4${Xo%nxPpXwK"
    b"TNav$SiJd_rRE3rFH32EpDh=#e}t2kQ*ObOtl_myC+xXTiKUa)7zZA8^=Sal?&wGln<KzL>8*sAB((dlXgaOTZW;g?M*&VJ#{g<;"
    b"30z~dn_bKL4W1T=!_@Mt%v^+}!ZR-*mDr3ggTQc~ovT`roB=f*>bMf1Ant@AReb~S;+Q#BPXO*42EIo*bfY|#AlvO;pidIBr>&tz"
    b"7q*{>{^Gpem`ce1`$9unvT7XP6ymBCQ|(lX{Bnm8GwV<`5)X3bDklj#`~3_68O1G&oO0-?Llvx5P|)x$U+V)4ZUfomoK}3NFJ$_+"
    b"`daf4jpuO$im-XyfEP@gz$sN=fll=FKeJqC7L_OAZ(Ru{7g5cat{I15<K{Mkhai?p!UQQ`*Hbg9$=Xs2hv=Ke(lu#IJP$NMO@BN7"
    b"**pV6I6H5vqQo3OiV@&HopCDcf|YcW9U2Q+=KXaOPS`9&oZ(T`hyV*Bjg+-$cB?Bas1(I?c=`dPNa)&&9Bg@#GZM$o=Uwr{q)}#o"
    b"wGmWkC)MS0MOjAA$-&9mv4F4bgM?0VR(iHb#UnLxjeyk;&4+Uo_IQSC%-1P9s^Yv8C#zUj++M}y&0wFVA)Kd<6$Qm~UPNK3WdW`}"
    b"-f|uxw6C3x3x`67`ck6EFa|btOiAonG?S(Jy4N_L|Gl5g6?y}apIAPmhKtUmRgSD;4RS!C#8FA;j*CujdZcJ=K;pB9_m4=Lwc;hL"
    b")f|99=d4@og;F8N2SI20k7=1RNdx@<uUbbljk+UHguMYHF8!ZBH`eXUM}t65jXU{;(<<-Gh2GxmmYxJ{OrX6(`amP(w<vz+>u$%~"
    b"8b=nrAq6#lp}?7=XpvJJwr#zf<%e{hw{4b0vr@RlbKlcwdlJ&%pjT}fU^tz8Z*)Lu`n>?H7$vxXyd1z_I3wpYFZ?DA$NN=K(#F$8"
    b"igAb;_$MM1)rky~cwiK_l>ME$sM8=!8#m6jql<H0!$*zBgF;(YlAYT9eEiw`4mB$jClB<!H+*`#NrRj}HpdDt;*jtq1NLD4XKWdT"
    b"YvjAPPIE|X)_g>EzLC$%iu8Gko#ixw#0R{x!S3erOgL@})i7ukq~uM`+TbWy{wMQ#!{#&wRc>yagD9tr8+(L`*Fq;x_?Pg#zBYc{"
    b"b2VTo9F$ZI=(-)va{vw|6e9P~E>&J%^Y7fV%N@D<Tj)9}kcQh#HgPHrv23byaE0_h!6E`(1KVhtW8hwguFFG{^xFO&A^=cxJ^QsQ"
    b"HS_|QTmP}5NnD}MaqG<JeHO*JU*`btMPL#Eh&PE5^Fl|KBLEXf&Cd8ZqY_Ez>`YZ0w^w|PK0pk1I!BW!huB5PsA*RW2*a0TM}zs@"
    b"a4uUXtw++hh^6Te4LnpPv6mhsF76lUzQBiHx^|-zcSsDuiAgAv35>)JWA!AIysc5t!&V9Pe-hpmd8|O91QCfE_8{!$5fo*ZGsRDQ"
    b"G1Gr9EbrhDhZp5^g^_iZCaf)EgB5X}Om2?VTCWC49#PPH%q{?2(^dBy8qG2P@WTeq<+u+9NJhjY%bbTK^Xb>$vpvTljf*U98OOiN"
    b"VCLx#ag-;5rBA1xb|-W$z<%9_e?rFB)i@)?M|~`Jg1E+jEq~(e52hZ)oM^>;+O8cJ;^RW$-?6%e_(mE5gtpSi?~6(tyyF_;P15be"
    b"<}SG>WN?*qe(An)*ceaB#=!$V7M+9XsWNKIFGMVkl<ypB0dl;pR{YS$f+(qx=5Dt`ZcBD{fXw12bdP5luFCk&kC<*>(T2#dUi<F$"
    b"<1w*)I^oyR6rn;^R#7;h@6mFXXbsUsPB(99rfD;A{31?iTI!1Zx=MIJ8o0ej6ErTpT53SSABtz-mxnyV0sd(FKU6YXVjZrXf!2+J"
    b"bia#XH-C}gVThK?WL%fxj_HgjA5ZI5F4QFF=buh0M3(HeFglh5KPU)tK#z>xC_!qA4;0h*Wq?T2xXd}q<Ng0A)e(WL<IWXm33u9f"
    b")>@H?{^|^5!sbaa+CNm1Y+pwB@kL%{!ic%ey?5Y}h|bS0$+Rj+%yj!o9eps3Ph(v~gXbXgsbb4MIZS4z{DePb{Qa&j`-Gc@7?hGw"
    b"bVSB|r**Y;d5`TIly8%z2lJcOmZm3@y4A^uVHEYfs;59)xha6x$c^|&P*kMSr=}%hXB@LS`Tg<hNHQR+2ha?U%K<46_Dd_?664hm"
    b"XQgCgXCO5~wiO8(W3GHXxc$+<LK%7|{71SZWAZ8RHrco8;PN;xz8%@Azo|^4yE$C@8Lf<u`UmcbOKqu|3Kuph;3{*QO#2PlS!t4z"
    b"a?T7fsP&Dv=guFI&e~hEAivh<6+FPy;_C3t+F@4NnXoTLBynRoNg9%&uO_hVVeQ}xkKC<=VSmW#GRdjSLAaUEBk|(X+U$ke>~WSt"
    b"Q$y>-MfL?spjRXdjYUgZ^lV7P<ISp{XdSI`#~&ApDjV_5Qkun2lK-+hq6S_*mgd^G^DL?&E-WEp-smbH^H|zNgx<#c8XTory<`%T"
    b"`8FM;$%>%sXuM&0m{7<!vyaqLvPL{dYB)fUqlPfsuaph??Dke!9y5foP9sfeID5em;SNCfxCZrmV1t9MO@4#d{AP&VnY(zs@kFJY"
    b"fxdu-6t6Zy)9)e~J~O&P>%csIb~^WXcaQbPtNmYm`!DtSz)zCJ7JT~FL<8GUkgt-cs7F>36ALHGcr}gf8SB`~owaaJVigAR#wWG<"
    b"wVRqnc?i4r4&M2k4LQ_M>tOUC7`!^sI3^CLvYk-51KLaT80hmKo9FC(qMVdx?PkoQmwD%^9{6p^AM2u`_KSZSVmdO%kf%;Qj7!{x"
    b"F)Yi=T_Pg22)h0lm?^&DRYSrl52>%G4UzSVTyVYG)gK;q;m21}T8<<iL}h7@hC5+;j|#g0%kEa7(Rrl4(&xEL?S|RtRu$(pZ@c}K"
    b"0Q|%udjzHh;3437rQBH*_-6`@af)f>a>gSmX<>mTvUjt@B+B^kS7@An_*)NRJ1Y6V!8m!wfF)LG@ml2i_9I7DFC9~t7+eQaP||E1"
    b"r1A~9=PGyLy;daj53YXgGUKM+IJvcj0(yS8OIThZ^Kc<ped26x1}F>h%q8(eo@`|*0G0P!?N;vpHiby!y{)peC?s^Z#j@fFd}Zov"
    b"9rn{)w6U+1)MFpJOBw7h=T-J|k)A=pCH-Y6rgNX^^ewJNNC5V;pgzir>hEw@BQnl(RbY7=Y1kFMO@qM5kBbb?R17Dw0$olFU5Jr2"
    b"o}_jvUohVcEWcXC>Rpm=X+RB?AL04qdiwT@BFgW)b6?R^P}fRpBA2b%D$s~v#{g{H!NHNzjxrPMEjtZWFQn-ym2HQKc4tta%$o@{"
    b"lyvVFX=y81IZrRtWhM=0$9K`4+7}6k3Hc@E*2*H$iXUSb=@AzCuH~P181<G1e6WXh8#>M}xdXcRx%p&P8C93HPajp9Mb`fy;V_iw"
    b"2%kvhtKv<njSHQ3HsvQY`9;BPFP++vauBFoN`H4bpX1Qx1<H}s)a3Uwc}b1F22^1>3eYbZQ!r}GTH%FomMEov(bNohMx3}doqka6"
    b"kz%>D&oZYEmfyAlCU2YYgxc&!ai1*{&7?ECfrpJFuGI%tpn>M(l2`V;NH~xZHDj<8943uMJibCW;+toYI?J0ZgOxd&PH;@kIa#kf"
    b"uj>(z$wnzV2vQswYf#^V(+f0Bg=Cl^Zn)UY5&TZpJ<0t{eeh!H*|w#2*Y>9e8sXJeko%%Z$Ry1hPrQVHzuq2VvBKDbI%ZEa9I+|1"
    b"icMK$Yh|KyY8u0@a(*3pT@%94nRCi!+k1_fOjBqYnZl^wk|ECbD~~@nPXMFK9L&$j@}xAS8~%lvYo9;GpG5>GkuT?|!iJWSqIK5K"
    b"pfAv0w)n01b-+Q3$Yu*1vZXP5qkVr`<hR<E4=8p9U52fNT@O@KEkb;!s8Qk;T4HyXC2{7bZn>UenZhyVxtGJaRn_g19z%dzl8UP9"
    b"*z>!(A$UdN?MfE%!ro|;U6)dyZVn_5Jr1Jgh{&)lS96|RGol4(fy?9aPF5$&XR`wLcq@E(Ik1j7I&;`x9U|#X@Hnv=CLX!wpKYwf"
    b"FrNr1+Bjf--U_0@+L<4Ittt&EjyJ%lVCPFv9%E+vDx_3vQAKjun&6~;mM$Y^`Ph@us0dO`{N4Y3somC@5h-TVP6MzAmXiIwwHqq5"
    b"B)|;zmI_wmGywb6(@R;22F>hTA19)rgImjZ#6Evl4DHCXg?^@awkjq8Qgg~a(;cUFN%q|JR%gha9=q&3{2Pce8q^i&6-@0?hIaFg"
    b"I`qDgjOdQg2Z#$(7YC0YdL@X05Gzy(OPQlFo|)w>ME#QNgoM|i8H~MB!AlECTsljGI?ZpcESYYb&~qF~Y9~(wbsb=w88Qv~hHYHD"
    b"Tvy7hI{3JmV($2!to`*Eq(>uB#R2G8E^3uHsuHf0h1i9pZ`tmT3Axrte2Zb9v^v_M@L1{+*Viw1b%V~#kyJ9a)X~0OS$JZa%#Kcj"
    b"Y!|}9gNh&%`Y4B*m)w`V*Ni+OMG*4dy&b$pKl`<GvCMv-X&!Zb+h&`q;63=D^5@zHThwkjUoc6D|F8Z4Jx!B3_!Wj!l4Qh2ze8o1"
    b"H?E%Ou~uaIu5)Z3@qOeKHYd+Yd4dKreaIpws70zpZ|c@4RA(&|d|I+R9nrFD6L)d$)UWVFYanw-r2=LkQMJbexI4~)@Qfd-N~aBJ"
    b"TDj0@<32u~=^kgc>-kVC_2Az;L%?w&)%|*Rz@O)XSGPL7;U<qgJAXyD^=KAyGi=ZO5Q+S3M<(_~0CmeZ7LUW~jpVw!A83j)0%F&X"
    b"F3J%Jih6=vf6NIbfc=d&-W%;}_j;8^)@<@D7eI#e246W($W|OzN8~By;)7r$lS28OLhHB5<fLODNCEP-Yr*T;_fiqa&I61n5v;D+"
    b"(#uN^<R!6_so}SyfJXhh1St14@PqDn6BZFOPKvxWTa)Fm5jDW$)<dijIn-&2MOMG~ZBt;Z0U<XM@eW#EhjjT9a(R-II4wXU49=&h"
    b"pO=y6763OBrhdQ~$LKnCB1XW%S(!us+FndWoM)*&_{qoxcMUIN1u<q+`-q}<ZI@rj<J6C^$sfy|<A>_K&L?*Ek=%6YVuNR0kW39t"
    b"H4c1f3>ppIC*s1o_5vdttF|VGxb?M*Fig*WE~kOy!oO8_qJ87x6-bgppWjMk69iS#(VPlE`yM4lTQZq2<s`cqwFT=yZX%0}pxEMz"
    b"SL&I<4MnI$VjL317e2j!A=rx2y+Znfxxi9X=_2_FWRds35zkyMV#L)cNYDDam0=}{uf8)l`leY0dCd6QFQ_6-1Kl^qyq02zlCmG="
    b"7qrIo0r>UCZNr^R$X#5Dp2;ZS?!`M<3Nu0ixleq|PA&RD&}>i|c{Q<XAEmgJEImJlv&G=@WTa1AS<*MmX}ij!Z?w2~42#8epZr&4"
    b"i{u8euEPe%GO~5c>3%XRg<;Lz*)wRxk}E0dO%Oi{y({X_O?t9V!FJnG8~&#?Pn4)XM!_h)Q8&iOUFrW2yttgLo2f`u3tvrU^9HXA"
    b"<y{{{8wi{VhygO%s)&AMW6+@YB05Z&P{Ota2uLl$j0<T}O~?I_8=yTG+%}R@BOx+7jHbkdqJV>hJRGAFvg#A%ZeovmTA%WkbIq^N"
    b"Ey+HIMkq)*rR04v0v&FRbGR88NFq=A<lI9q_M?hmPa4{)JtiD?wv7-!>}}h@-N~htGj-$E^@2x$z*Ch)X-Z7_jcJ_VSh=~v-LVKw"
    b"F`8gWahi|zU36BLN@s@3BeCFFm0Rr#ZPK_o!?;t&<88r*$dAEcd+>x}(~4@4_B@DXM~b77KZ<BF`d*sQymkOIg~W8Z;k`M8r13CC"
    b"*c5L2=Xdn1Y#q$8a;bKzm-@^l6_e%|gOp7^Y~cEE&R?W~=h=$!Nst05xzbGv1RtWb;u@F$e5}!Lt3Yc`S&GX1l<%I@wl-sr{TEk4"
    b"R7*eI8@b)1P{;_jb}rZD*vmIM(C$ZcJyzfA57PN`I;6(ma^~6AB-lBLYG+!S@I@GS5L$mTWng%S1#qWjUb}X48yo=@*rO+;%HT40"
    b"M6o(36gu50m`SB9SQ#$k5KXaTp{OwtoUn*g<eN<Z3mca5iokzldT)jXT~67kVv$*$pXKXVe_m%Nk20yM!bj)m(AI5NAH1LsOHXp~"
    b"%hoGq&W-%P3r6L^9pZNB-WTlz!{@U2O>R{N`Yk~;T`gdFkpH+g+_)4dEI62$y7^(ttw@EQ!zI)V{ueCB+0!q+;x8woIUkIiS1#=@"
    b"@vZ?qdYWL{rlo84wd(MiuGupyz;L$*g^g<BPcEqh??igam)T)8Y_H<nXREKcbb{Saa@v~qo(PhXWVf)3_8*%<nu~TCO9Di<)J_*r"
    b"JCntdQRAA<Dk8F1ne1v>mEIP&FV!(%#@`PwL;WnKKVm_kPB5Nn<U1qaLCu~bx;y2Sro^0bZ_S$PUNLc`9TQ9{wjF5MNzJyfM1>!V"
    b"C!iz`=+%)y<S~M&p`wJt2+U#;0b4xu-am1z+4bRn_ps`Ua$*q)ENMmrhJvZvkobBV2F%)=Zq-{?Dg!xoU-I!Y7)rlC;a7Jrg5?l3"
    b"Km^$j-5!eV(<W6f5OINJzW21n2U96pN!KjJ>OPLo=g8FiGxvKNR_#3gVm|)JK#^6L>tF@<s?Nz%gc7@jj}}---OK~y#i|PPb(N)&"
    b"BW;v0e(JEQ@xykb$BJh93Hv+aZ7@{;)$SR|mcDILHaf#qEWA5Df#pXNFC`0M;Nf><4E-}};WBEU98$XIx7Zc!B7L=CAvaP(<T%+9"
    b"E$83PEi$#$`QRei52A|@g@(P{JvRZX47u7+H)m!9(>u{iHOAXM0NYm_B)qpuj6)wK=^OmK0k#6bSQH(|x-X<aZ=j@}l0Td7wHDX;"
    b"%L*{T$)|>;1UbZqRGB2Hxh!E=G}NFo>(WZ576dTM)oZu?FB;xWB_|NvEZDaA;VC~qmk%$LHWk3>9O@TcQnA8nCZL7)@ub|BI<o9*"
    b"pgUeIH)nPDN@rRytm&G&C~<x~YsazMVF90(<wn@P-C9wln<um(l|JjQYno#Z;>p-JTbdr18m+lhV)vD?@TJ~JV6{wct&>7)hJ7nk"
    b"k&rf6RJcy(hJo2o|E2BXvQjacazy{b@H|mAL%3Bc1~0E)9{2HI5ks-W7jHNMTf&82-|=K$dI)KH3r10qO^$|9L#|jvJ&&cZ+GYZ%"
    b"dSA6KMSfT>q|if>77>2ZY)poQ@Ls&Rwr)G+Gsnld%m=_4y;5sFD3tPuQi!0j3E8S6p-y=EyP)8cRs_9vRVl;T(rqf|D9kDaZqnp="
    b"+L*Sep}@ou88=l|epF#F4*O@orMn!vbj}z66Bl`FHVSD&E)mhyo|Zy_Y7o_PksTG|MCu5to;LilB+PGxxF4lj_647%F~hQfO2dHL"
    b"RxLx67@o~}JUGM>-+bh6_pa0!gmVp8CrQwHL>}GUIJTTlo)ln<+B~|4oRh2uNMex*D}Viz>PYT_8+dR4p7#qjC*__#xQ9cQl(V~`"
    b"ylsCCvsH6>#9+@B87e0WxjnN21z&)+xG!$G(-X5+oDSN4TH%_U2pHiiuhAqp=+)xV%^pwNd2G~0BdWm6b~!>>bj~-wKGqvZ|3Id)"
    b"KI8Cz+!l*iMc|BS6n)~$5bI8v*ts6hB0v15fR0|~8++Aefb;lerd1M|wRvz`c{4+m&=5Q3zvugz0cQmGbxArb1m5_y7d*@vb+J%x"
    b"Qct9LI^r$`^`%ImW8thY8^n)=ZsTiXx9r%E`z$=~D#~PQKc;j_|6}zp7{tV0Cv_OH)~C*UK0$nVe=FPe1`bGZa*%=!S9oeckaR2f"
    b"YZMDuL*qUGXuV1Hq8wd$B3{rt$+&a4HLtjjaT;(yCUAU#tsAUb-&PsFsJtM=f*}U;k6|(I&<W3O9T>m@(GQ(s%vp-z!>O6Y#(hgy"
    b"<KuroT#;C=6$$iu5M3Hg>T28DQkJVf^c0o_$b|`cvSb<2TJLb)^)55;v3mQ<kAPP?rV{i+ssnG>8hE~)82o+u@rpg%*Joa1r(o>9"
    b"4z*Xx6Jl8?bV^AacDH$o?ARUTclTZ)P|r_=5Y8T25pkXuTRl4Gs#4lyHuhUq0oM{+Kgrl+ml++Xcje=@^arH1Y*>;?N({$e7pXe`"
    b"UcN1VGA6mkV10-e+@7me)M%Uw70`+yd3($LV-yklxT$XO{HYH_+v5s!JL;!ypDs=w32X?>lW07DXg^ZlM^2hD%6rH=^bzKOIT9IV"
    b"DDWV3IXJ0)9xa1Y9@9$W8vf3Gwl}CTyZ@m^)C&ON1BgZXT1zx+t>#e!g1~9294)4Yzop#rxk*2KTSGr-l`iMz70}iQYvuailWj+2"
    b"w+TI5R5yBR03jSvS=zXmGrT})zo5;EaU0(^7~!N@L>f^hV@;=DNbqUhGqOq01rM&lD-oce5_CzzW<BM0_EOe@YmpXHM(Hy;xjj^Y"
    b"J-B0XuTV*!{nZB<Milkg;fAs*l?y8i=QmXSfDwU=W=)9%Ey018W(_T=^xaD*wJbXZ7`V<`1(rF5-;|-#)oaUd$JMcCP>NUjo}!gU"
    b"kYVBCNC~)YGG@0+cV{8w&6KujFr3BkYCDWWS=axAkC1Y`wj8qa{1bb&iY;)5^nKEtlNh2CgiUP4!bz)_l24AWzs7qhp0oSB%B@$q"
    b"$DRMsCuqTFnRVe9SY<^*(kM_K8Y6W08Sudj9`=S2^JAek2O8e=<zx@#3ZLVw$}9>wryGJgV=3~}S|!3A2NA3(1E=9gV7Oq3hRzHG"
    b"K2#zeL90o45|y@cJ<<_}e5JgyNmE#<cs&=O;aAd%2@B;2x(he8EnTBTtx}u-Ez0A#w%TxQr*bMm@2HvN#fSAaU$qRoGQTGhGX@o&"
    b"q-IR5rLH&n-o@nhKP})@@}vS()>>mloZ2dRiPDNDUv^JlxWd8o-hoU@QY>%qkimdW7Iv2)v1;*uJ-E=A)*E_PEZOBALM^NLSpjyH"
    b"%N+8c$7G<ZCCylgT>!bfv=&I#XtuvAMN@&Thc2iX+D1F&Wc!3NgQ{xyd;tTDGhW{&wU8*DxVoph!oVaj6T5*po_q*K`SEbKV{>yT"
    b";BY<sGE>%)i{gXiR@qFm9qXFQG;u5^X9Ng1n>Rv7XwG+#)_H%J+ru16zqwKYwKxEqfk7o9fg`tMB`^8z^D%eO*6^<RvSPqMb0a%+"
    b"%N@FrLTVK~PKjj|iM+7Xm}JiAmvn@wLz4DyO#+g87YRR`j)#?<{6^-fX-(6@Ta6ST@%5Dmj0#?Bg(lux(2)koh4L|0*2m+b_we^<"
    b"Ux*?nAPaGPMao)p|JT`sae5b;5>izgXS`#*j0;_z(AHszU&?_>lIO7cdAVbF`m{N!)iSlLYV2l<FFoU)E@K20a`n&v{D)0l)mm$a"
    b"`KWTMfl*78cIHaALObd|E-gRDl_RN=Md;7NB3;=`&l{%hlE@zQB*kNF0C25O^98WmOF7Yn{Sx(%jNU6XYDeUr7tSzq?)a>F71xdv"
    b"&#FCLhSM<gL)9Z4wvo;G1og)S%rw=t3;Dyp5=G^Fb@yIhO88~Yu45tG!3c;S-=eom8jSV2I7YX2t?S=VAA@Uhn}XO8hB%oq@+||W"
    b"T2#E3EUL`d<yBG4-mkx#!`V=RxkZ4fZlyRFp~Kb}ykZLPtL?|P2Vy;Sq1gA~G^U9i(Cd`N$jY#Bq90nJTC_Pvq`GMDEa<(Bu=u-d"
    b"2}{zLF+yVNYGi&lrJRGZPV5p*<H@j2`pJxtVN@YTUW7A<0XX$hmHtJDMm(R~&;T!dZVNr@`XrUAOqW+rgov&c^qXB#>W6qnS(t)I"
    b"_AgFrDzq`182D3Scowvk`3C7SH;~EOSsS{FPGAE(eSY)n68IVaQ-x;+$!jzyC$s-M3u5R0E`E<O^y89V$tB%%5#YXB-3{_FYR_C5"
    b"H4WkAg>w6iZr*6=y{n1TV$yPr{7%SVG+>Z+ZnB25F3mT7T+`;KbH~-MOc694K=w8)U&)M_5G)-x^rz^2<5&4_P!)Z=jm5DxNE`X|"
    b"Gp51YoV7g`r6piI*32fi@*`JZ_~FXF_D=sWiNm1dmU8e}f8RaNPG)bIaKlMiALNi=7tZ?L<R@lfo9evJ2H?e1%-+Q|!E0*gw4BZe"
    b"1{UAC5G)^A)0k&Pojn?<<o_s$n*v`Co6AHHpHR!DR-UExle(}VPbig`e=qIlmsm$=Bxu=n!KAcU9ko)^bf(bpi+>S!$MtsDONCEY"
    b"KJj>aM_YW-CDUw4P2{;M)~-DRvV(p=p-u-0j6^K;3&_U-Mj7kl$p^~1vem+$dz@fF+D%99St|H-`_6Az6Ry^>PYZ(hgcK?_#uuB5"
    b"T1{64A)l4RI4s&!(M_L)ur^aeauyqu>ar9jZ5{L%{j0oR7AsjW-aZ)<clBj5{bpJ(D~tP71d#k@)*7|klO0yB;k6QBUfkhJp7onW"
    b"rQ(>49}pL<W-@ah9=yWAwR<?o=Gt~o@5*|%j9^ZWAHRj8Q;WW+jV&li^^kw%6)}h5%OB?OI9DZd^&Sdf!X9^=nRM5B$FG7@RMKOe"
    b"#Rn;67z91UG~zp!sbA|1mgM}8w~4|-$Anuu1xi2(LT1&+B0_2}Bc`+Ub#H7oQ&K*=r!gR`iR~Po(Fqesx;2bvwYD#5drYFo9%Mza"
    b"Oag+=3vSaX);Nf^&<?kQV9w8=rj+^H#uj(t$Y5%+C1q1KIXZ<pDA12Z852g@xt~&OWHmnuJ-V6|&9k&<T!4D;0<sXJSOY^(s}AwY"
    b"vKRC7^ur9(F%7q|0{>{`Z^!TcB${nLtBLoww`#G9(tiAn#s`pOS>#%AnV{PRli~)qK=Q^5T;rm?uhZTQb}d--4#a5Ylxa6+ASE-u"
    b"iBD0mO<_YgyDdYn9vg33u=*QCkf}C8X~@_8-FvEdyqw|rhgl)Hn!ah3$E<0SQ>Gau5UW&d#8e<R2M)4Sem~CyECNBI4zw50wJqcp"
    b"#Aad0sTB`P*x+Cv8nl?i*mj%{QI;KFy>F;n3^t**e<4fu<x_yNnei(NRBiITro9PN=U0=xB373>cWKOrTwO+ZK10C7#Is5`RYU2R"
    b"6Aw-4NT8h6(0eMXEFU|Pf>`8<IXwaF*7|bcV}wP5q!cuO|F+PSoT08W_gVH@zixe941tOtSY$-^|8tI|PCzJAceb@-0M>Vieotgz"
    b"q7E$;FarnX8T5RW;WxY#LfUD^WPsWVa}nvPTC=JAtd}4gd)@z_t0)Yd?+Y1V@Mc8RStW*~Vi5CwSTyn~P~3I)OxuQ-Z8sF2o)w@n"
    b">qi?azU1I&&1Rb?ObpRSVq0;f8!)Pl-UU#)Nb6V30+R)dIDGsQ`oitjS9@$-4{ZoX%D=0)^kH1#udr?h%MCB7EfhX^&xHv&bz<wA"
    b"NIJgkDW9QY<X&y9XEW#K`9~bQ=hywgMUOGK0N2Pple*U<LEJv!c+1ythUa66)YBx=BvBE-pJIi9ea&|8+NLZBU9@kD@uMAQofJ-i"
    b"C4vOvkl@hP)_|aj6@ny^KjKIvDnZsAOO*hD-gHOPXnVTg&d|U31d{C3j}dXzAaCYw<#d0mHt)bk1@Kwvh+MZ<+{6Xfn)hbP%>~~h"
    b"jU*=Bj2BUIFr+Q5!c~-v>{oNXY}GyiTDrqTkqgT{pXPVH2$~fBOXYZYUOTU0FdVb3-{#pWVT8PSP%enxn3XDQZ=dTQ@`Rg{xPi_}"
    b"Aaq-U$JUT^-Gb&93XPx75E?8Q&>@P{t0faGRmadudOi8@bDsB34^ko_CmyjYfysscyg+86y~igrYMq8BVhV~FPx7DD)S{+FC{4)7"
    b"fYk-AP=xLE-2aUo&dY3?#?25vL7VY9*S?K_@!ccR)_$VZO_`iqZpE9jS}>#bZW)g)eZn2UJIfm4XA&p~AeD2MRG)=7PKg)+HA(l`"
    b"QRWs4;YGt54un-nnLl|u1JQhYPtUqb>maRX`pK6&G?{R=2IhIbvE>F7!GOH7pvn+eQKpMp!(|DJswW8<kJ}pw%ja&CN_Q}7^et!w"
    b"%}3SEIN?hKLpis!$qWh%W&U}D^kY{m$kUnzKc|D$KX`j9-b6##i?D#}E>{B3S6-eDE<^>vfboj8uzV$d)3gZ+kgOA^1bl+<7{3sQ"
    b"U_hvM&>O{pVHjpfG|ABeg9WyUl5nn2f5wa)AU|H1et7q#;j1OB)VUDp+sLu5W-26y+cZ`&4D3NfrU#q)5s8pBV?q@3_=G=Mf{)uJ"
    b"Q&WwqCR`~0BCS(N_&?X&mV*k;d+RDb50^%Gu$6Wp8-b^<AQaV`TU7<jw7JS(0awnL(6@`Fuvk)NYAtb-WAV&S`&Yq48lTI?3X0i~"
    b"*7~s&ZOx_)UcG0IQf%CAHU1~7x&nwD-1g<l2WPvITUqT7a0dNuoHKNH^4Vbs#<Q1L8Xrf`iXJ#3E}V1i(-e@Sq#bu-ErCkZx0tv!"
    b"A|T1!N<HDL>Cu$J<W~M942Ox~r)tm7$Js>A_W2FqkF1@I5(KYESTkDGOZ{{5Bl++?2=lUyE(1P@wfH(P7u6NmGJ}dV0222Zpa(rF"
    b"o$z~q5ai28ouHbt760YLKnJ^QtG1@STX%{2ER_VG)o<}WhhD7{jJk1<f!y8f%DBW5rxX5c&*}`kX709#=3f;+DlwvZS72P*Shx!i"
    b"?Q_GW+j5xzaX<3X1lT+ermkxCc98)pEG=(%q-U`mV1frG%gnD%=P<8J<-+fGnv7qa50brlUfG!&;ef%D?=YFQapI@hmPJ3CzjalS"
    b"=Qn?!2hm>36t(uQV9CA+60WbI{?HaordU};lQ{>c7s5xT4w#&99UVteWuHV5OEV*e*AG;iS2pYsqS*F*H*#SA_ii;=i*@@alIeGP"
    b"Rhde3XGG_bfcb<ru07f7aIxKX#>n}Z-p*nR*MVF9zZAe~_gS5tT`oN9oa_2rSN+$+jenr(ovBt{t|J8576p%8+r>z%2KxL1`J|8H"
    b"S~wgpH@<_aDy`HEu`37LY)vTcafTNMa%{C$b~$(vv62Sl#daF`|JK<t_S&O2E@TOudhSCpzF3hTLfxdi;swtd_}dH2VeKziekOX_"
    b"ca`PWg}y1WupjkLG1cJ=!cJYs7MXHM@~eP}c+)ZVhmv;;1dD+}B5;A9^aax1v$-zUpELxfWcE06Mq9DXCbly5n`7Q$4RSBn;CvQQ"
    b"+yOlNTi{lbvyCnHR~b2J7nBk{6jbkoLXAz}d`UsE8i~{5_0_c;xf@{}M32u!CGbu7Q+6+6_QQ9f-4j#CDBWMU5I~)iI@<FY6Q;2h"
    b"AJ7;uzwh!O&+eS}b(-0J<mVk?SqpZlnn}kh%WQ*n92>3_-&}g0k0R-72#OUeiQd+D6E4JIBVHo!@KLPGH)XRRYE(Av8hOiu;f|Rt"
    b"ZBe9jeRyaB0JzOOU=9`1X`Su#)r<_Kkt!4cY7~3>B1AkD4+qNfl5TZp4=XFUf>6$5GC(%y_l4xc*Ia2AbByoka<cLQ9T7X<WHH{e"
    b"18aqXDZ9^q1i~FVu{UYg=S7GiFe#h{GaOfru6ZRn17C7V$b<?^CqI2hR9m@G-Nj+6>VcXq=CWv6o#+?1a8gQ)DDof4_V`W1l_XuI"
    b"Mdm~PqV1fGqLmBSm=9B)6)r7c%1N5cnW8de5F2R@qpOY%vPFM;tS7wMl;RsN(Qa%3#Bw=E_uImH-t4I<&qB2yMM~x7T$L<<sX}5$"
    b"9|+=lhrc{X<bYRm=OotlZA;xaQ$0Ahfnthax=Ysa-nBnMY~JoK0$Obh?QUWUo#Pz}0FH#Cv54GutFnG+u-@uEBL)k*Cz$^^3Rn>u"
    b"GQ)E2ld!hmHDMRs6^U2uZxUIv3OB1cb@%e!uX#kGD8Gmo>)j5!Nm`6{=_YksK2j-Yol7+uDId`NH}td+y4>N4)uoeoYP7|0VCeKe"
    b"EE1g{{#3}c?5Ss<ok8N!=0SNGgF^Wh|F0in%cJthAQfPhx^Zi5PO{c_Z(T#GX>L)=$$rlzdgbXswA@id!KsqUG!6o_HIhxVx79KW"
    b"W|ov_oR3>YDLJ_uPDoS9MbjG82WUGb<-U`&8N>r^1T;)Q*{L^NVcK3lWlCM@FlovcsAy_rRoRZjcUP@8^A1yr!}Of!V3EZCejsy="
    b"gBcv|G)a0`_$vR%ZFu#kO@@L=Slv0=-@3OVxIv7n+k+#8Z$~H_>o%f93%DSMz6t$SZSLPPK>&$i2k2tjL-ogrLlbbY;Gx1R9)Rxw"
    b"9H=bgdZQ}3eqe86Jka2|3q}^jHy0t(s%XGYhU2z=(iZJ!HCu$f4O?OJ7s@U#3TW1bp@|7;=eh?rWtN<~`XAMTDz|cB#I%EF=;U&r"
    b"@33`6?a^h^F%sNsq`tytMW6cK@%H{yz@F4DS#}mgtuJ=6=qpIu#0C;+JW`IXK;RafAz)sw*{X!q%tW?}jD?=n`h#k=Jo>f;DPQD8"
    b"zY&8da4_YOmnLkz|GvbcIbKE774`E=w0Y!;3FASBI~38Cm~N~>`A`UC6(G2F&Y?U(W~IjJmrq1|XJwLMULR(m2~NK?HDK#i*o3uz"
    b"rW)Z#Om3T18n$(r!2Rt*L;HM1q4P38?<cYh*fg%)=@UH<kZt{L+duyRuQ+U5aL2L>z$>J5ZeT)8Gfq?7DK6D);ea*2DIfIWJ|!-f"
    b"z=LtuqkWWC7GPbA7j>0y4um#B0X&<tv#z7Bm+a7$otpn_@a@n~hx!vUDDy+9Jv~YMwGpH+hP~X&(+&aw_>KgHZZ(%ZF0c4^(gyp="
    b"4v|)#KnPxeaoat+@`<=$8x=ekT4HgceH;-SO1itk<4cQPHoz9DSS}b<Sg^j^WChO!e5v&uZ)81N+wP^D=fO2z+O8+}ST4P+^~Y?y"
    b"2{FAv=tv0}pp!UTrCf7n>^IZd6~<HeWP$B$>RA5u)oI703&sXSV+Vy_ynfj+#=Bwxh>{~|BCH)K8Q$)V1CYzA2Gz^C3JZ+YBWk?8"
    b"AFKhg$a^2<Cyi|Hu;55QN&BhZExDfe9oF^0J(+|0E1O<*0|-77q^YsR+vuT|eL9T&7d0=R>gcILsfN&-p7)r88URl=4gA_=)0}B}"
    b"s<^+}MovJjA*<X0HFnMI<t*5+J#W0qaV*A)bGzKptCY4r`=y7Ix6D)l@rushV2&x)6axQTyCV%S-ANYh17&(QlmKO&A3i`gqfyxS"
    b"pN0}BEYrSy`PkGEk5mU$ekZCJX4u-UqpIEeMc)F2!8*=0vKTjtV34ui$c^j*?k}DRo~klXzjlE(!4-?+0L;TFKT~OhVZ7D`v!Tz$"
    b"o}$ZUX2^k>d+s5&d6W2hkBd(T@yiaf^>5OTxL@$w))++8E!8jcJ4d&0$xGW;QW>BzJU1%3n45Kn?4yp1r&Kd~diT9wA?IBOinL2f"
    b"+<l*Vv?!)B?}8jyUn^t-UJ~M`tMIikd4HNR5P|_kETQ8LGJb+(o0eh7JGd+#3`j7DV{ts;o^ushQ$}8NvW7Ciq}t11Al8{Htv;ON"
    b"`GYMM$^Azga|if7_T+bPL>bOAYv_hR@fr@+JvK6<0}CX_qndch_u-cj*K%_+rF5)tP>*)vEhFs@yQQ-!4(0ncUYlT}ursalR2GeY"
    b"N?W4^3$G!ZhX#vC`WBv_W)u*r?m9^xmrTkgik2E?GmPhYTP{_ArI2A{>wx>iaLG0GgNKrSNXKBWPbOjkw{>F?XAb}&y34!uTq?WE"
    b"8YVDhS^FjKLe>M#UD&7RnC3ebvR6%*Z`RMl*nFthv+T>F6rNhmsDI4nL=!hsKlgqajKNne`wD){3?fc+wiY58+=vXKCc3Wu>6io("
    b"{9$a=u!N-~q1xMP3P}|#zUk&7oAV^+vjKqJpzJImNqQ8}D~(Q9kGkE<_UayF;2oX70XP=ilB?-I5K%`4zn|XkJ$h5dqc79&Zc#N4"
    b"2u!6k6IXBkWQm#TyL`Tdhl|Zx-12c}Ot8-?p~qxg{eJ?%JbRiGP2G-vmA1n%36jaM8}{ack;N-np;`j(m3*H*0jLdz<C+LPAOHu1"
    b"x3Cv1drci2x6%|$UeG~583Den&1i(Ev}MCjfp+O#UUaNeMC+Rn%wLTD<yDh;&E;k_%rzvzc4RG*Z1+e^GJ6AJ`PC9~0Xddu&M>?0"
    b"%Yi_tMQmZ7in~~iN<haN8=5QpB-lgAi>Pj|=!IQk(RwP7(*7&Kjqv8&5VjHKO1C!9@8b?tdaIKCsZlG>b*4KGMMz4nYA$L3x*1OU"
    b"?(b{36=HhIOh^e^I$h2JascK!T*A`^R$&pH)^h=cXLQQ;%8GlXPjo0|LZQ=h43GqX4{)|Jool4>Co_gz4~?C?k&*oUo&Daw!X{2%"
    b"q}dKvHN<qrs)|e;hqt?r6Ur+Prx1MYsFP(!H!y_kAKk4pXBFJjzSt!#FYVG?JYzIwZ7F0f*E0x%E8`c)tgX8!;Df!A|3C<W&A3HC"
    b"T+upTkX59~tPz&oA}IhBQq^kUY<`3!5>Dg!<vwAG8$yk3bT}}WP1Ukif}Xs90oRdRWJtC!wG7n`Q>xI{$?i{K0%F~l%wt1`oUll*"
    b"Ib&4zzw}ZjNAe2@DBrJ`@ww>|1<$S~^e%L{cJO@>f+*O5?E$XJlf4nSSD(h<(wPf}bc-I+>LCV1wH-(#&fCRv;538#OJ27tq?0sx"
    b";;eC4F24cnxGAQh(5|Jp)MkgEi}qZzl57BRH|Xm!Z__R+*$+nXeEIjOybVh#2P*&u)0fPNJV5DnTmL#0)$1f=k6dmPjIkiIc#W>l"
    b"vW~k{r;R{98I*6;pQCnH?k6C4yXRG{S%6vG-NBA`SR!>Gb>5sBn}a|o%Qt<_9}8cNk9Iwkz9xcV)cOIm%D*7VnJL-W#j?9p>!5BY"
    b"tCp!U^hwhnMRPW^5Q7MZ-fgjNv`HJkQm*%dP*32*cBO?4(MO6?0vGZP4fsq^BJaR^nPylkD1~{b_O#;^v&{@CEWHbv*B?L=SBK3v"
    b"L9q|0l6r<Kgl?A$@I_?9w{r+Lm8Ru0og8Se$@(7nItfVC?Thf%Eo*DPc7FUYH_+{IE-7RQz17|u`9<Q&{k|Ez^9G2_%0;fgu`%HJ"
    b"bN2v7!OotSt5;5o;Tb?>p}56_x7#J`TDn1oqc9D;6XYXW<VK)C)#%d{Mf)W3U4oUKANnGzh0sHgQmz<6)`$c87qkGDT{3pq*+DSM"
    b"Aw0t0{`U-O+w!NM2B3#VmPR+iz0wswujgRo&B=v9uimiezfQCrcU+R8&_~8to-T?^bmi9d;kfeZI*)Vp(aq~FV<naSocE41m3?*$"
    b"&m^pMl;kmlL1zG_=Fn!FHrms7PLE=UQFI3rKlK^@Jl!AQVUEF6>oXD+P-qRbekECbmY-q4s!L|CUZAVosu%V*U|epQafy?{BY1vr"
    b"VK)BTdA<SET|td!oW(REj<f|wD3!Ary!Vz8b(mrCV&{D5+iEK^zhP%n!g6_22=IIe@fvl(jjWd&I|?TI)dvgO7_h#Piu(g_Ugi1*"
    b"jqQ<eN!6;D9#(||qRduVoH|&s>>r_AI6QHPQgqR%bPlU%NA7Wos>>Yn+MT0kUT%c4ijdh>;g~GXvfNUB+$hkeKjyT^4N~xwGMF~-"
    b"y)&nO&O=m?;u11^vn;H*?6j#^9nqXlrK7>7sJuF8d>EjBpgwNxa>bhVKtg?0HAq*MK{6E&=_!xwyj9jR-=BLLs@o0(F1I|D65@T>"
    b"g|-ePOiIqW35+5;+A~i1<*>K~wW-*v6mg5M+F6aWvbf3{9Ybi|ArId8MFgxpEA=-)JT21ne}<e`gT;*us4^|URfAI(J4M;0NIs@d"
    b"iYO>%pSi9UCg=*gZIms>A>7BS!|hH?9wE<~ORr}PO<{Qf3GOrY1{(l=3ZmvjOrl^;$`8lU5ZRovfHSvsQACGuxm&hCd2A&A4m5)`"
    b"NvS<7TZWI;|IPWubGP*&KF4_;hcSG;xe6w)Mx8{s1}elZW#Uqzv6x4L=RJ}iyU9i&;FN8)K2HB0DXOe~V@&keY?1qS;dM>Y`ygz*"
    b"Ebm%a%Er&`TZMmGdZp*8%)N-@U=kC*D3Rm3)i?Mqi;)~p`z}%vKhYQLN`_dEciVDeqPp&qkJ!M&oOB=-?D`a&#}c5Z+NT%;+E_L`"
    b"8F~)Kg6rw))KNo*xu1G4<r%`xDMX1dif;oc!grnwrMibXgVH6CzrH&ZHL>c%uu?HhKQIlQM^W-L`j2KfduRC>cbQ(#AhIc)?qB=3"
    b"2-78&o5t5WgO5xWBnBGcrF=p?b$}`YeBbAc&Yu<k{5q6nT^m&ms_kPWX{=IUp5=f^7^Q-vj0=z<C=cS!>e<3WO(M<uh{0*aF`1FN"
    b"=9}0w5I8$L52@c+bf4oyt}H1#vi9UIIwUrq4_#LPnvgH{lxtI!U7P;K)-4F4sX#QA&D9Z-LPxY~6U_2kL)+)OiS<BvSA1jd6<jzW"
    b"3I-l%kP{1vY0O5gSVxhcV|UkFebe(H$$~(Jrov4fgNkrjdV0?<^3mnfT*+vTHo%W`hguE3_Q*U>6OgRPxgMf=;GMC?z$HJt4=rqN"
    b"pM0xu$AY^^ee1V@bL0$%){Rk6na{fV!MYi$T^6>|7tRgp63Z+!GkL!&;HxElzFMW!OG52qidvYB`$UqZ<m&e9_|?LdS7VHOJ7|;}"
    b"NZ|QJo}@7wfk@Git5}5BgXWm5SJH>Kbsx%(uo_%T>XMnnk<IqZVKmGa)&XF+T-|w$k#c*v14Q}x3kFdFz~u0%^ATPBd{fWWZZQyh"
    b"Yh@RU^-7@=o?2K&^FkTk4e_S4UkBcxPVJ>iwyt#1LQeKoq=P6@&pIFgGF(&^G<~N(-qf<O4a|(-iBkakTS<k;i_>{!H?ZW{!Euz?"
    b"cu;?-^?x|~JLa7ALO$%w=LMHx8+YB5QP+;ICd%J39JS8M9mppXoMA7PQVbUc=_a}2)bDRi80jSyGFVzmv#E?lLt#~9<~T6RFOyGh"
    b"aBt0jOWhtBY!W3(@ew+^13b8pU1}sbbniW9-zsx>Qb+l!eX~Jc7vu2vo=z3CMZm}Yi%gT^YxhQKUo<u|Vg;?C{#z$hHxn0G@hpLm"
    b"P-9H*Y(5(j46(%o;jgzB{VLa7nkD+U?|u=SDtvt*+P1Q5l}!5cZ-wYvoqpRElkj5(=o*TnDH<QkyM)+7|GyC?^lRzG(;?5pZlU0b"
    b"g*nuoYEK7@dS~ID4Ij?xP^{pM@{=Hzg>KAH(;g%Oda`#bmTeJ<S88iTS)>AK(-dED69{o3`s@e6FEotmB<B8&Aqg|Y@_5TH^GIA1"
    b")wSI8?`@%fW4y$bqeihJGOpI2z0IyroBKLv(9+3w2__38v4a!#%=~mT4Qa20r7We2%ihGNwWP`hF>${WTld9qzu?P`Olp6!GV*U7"
    b"(dU-p6V9Vg!lP+uE^+;T+^50wNvSTI(YXC9P79<&4hGRe*G~{Q4N-2;c(w;2z?U?T88|vPvekJI7sQP-`p=MvhUl$UpF@|CyS`MQ"
    b"@IX`#9yW&<*uO`d^j|Pa!R`p0G8tcp^x(Oi{nko{=)OSb$WJvrAI~MXnCzw%I<s^XD7Fxs{znc_@#Oz8xqJOQdSS)BV;D&3SRP0G"
    b"pD^7Yz5B{_##YZw*02hE40axPf>jO&qrJ@d=!xHB04Dcb`IvP@8lfXWWe%tW>|$X1PdBCy0{}}Hy|*r4rMyzto4i!qXsI%9)rnhH"
    b"QD8L#k)S-G7)Ms%+NTzP&KZUJ1TnY=C<lX8`7qyWpt?B|8PZ7CmsBq}Xvjl;6q?FJbG+q{Zml>O2=HC169>Z4UGD3unu>Mer{j@t"
    b"9xK9DRIN;wad@M#U*IJe`w-ezpIkO`4xAUJgYz(#Lj?;v@)r&sXeyzdfDBg2wpjh|Fv`8HN+QT&VOuiV=3>kSIJuiHBomO;*6~Vl"
    b"cJ3L{sQMRrML_-ZFq2RfB_=T5^4jC&#0PDCbT6_gt7=;iWs@zJALL2(z!5DxNWDFIE7u0Td*B<w;AeZ?yn^C}>5o0>)5)z+TxV(1"
    b"Is_wNelui9Kix%8V&aay?i443d#{KBM=zd`_eOlT{F9LZ(yq4IZ&s8|Es<z_Zrq+aJaitm(0{2LH!>?#$Ca%s+p&YC^OB&%xM9W5"
    b"+Ws&%nw~F&>wz%w{L(Q+X$O$G<K2x+ni7)z*}i$l&lfKP<DtoE5$MVYGEB&nz%3*Z-Euce@$k!oM?uYf)&8_f1BeZw-8lOjL>Qn8"
    b"{&Ux}4@b}7%<a2)VU);SXZi?z6Q6fyp6)(vea=m#D%>B;!nE2qU4lU5a&vZN?wlExz${Z4E2vHoS4^nSLKwiaUJzjAxSlt?Y<7C3"
    b"3eaFX1(IEbm{LkpKWQYC*iX^*;Sjt`wU!8Qq#A!HpL{$0)P`}twZjpQt1lAPtL!D^zLcQlotqU4EY>uP8Fhz6;h{kV5lHR2GO>ee"
    b"ZBRg>Xl`d2);~yVZpq%KFq=A#1u#YKpRTyY56w3e-tnD90Ju?^LGy=YQ`+ZAJ(5e*9^hbbQr-J}?+;+$D^Z3s-I_<tDEp%!?qB!)"
    b"m=^7o@XgS}Xa&iYsyZVS1Y+yFrO;-?jOD@>=#vS~w{Q1<zzj%O0LMA+FLZD4G!E!iMad13kI@;f&(pv~>}Nuj6e7Qgt&9D3Thf)1"
    b"l?Z~i4X_gjpgpMG+Ox8idA0OC>@HBYuH1YhG6DN-zi96D#io}v`)wVKo>vV+H`933)<KPr><f`S%D;vwcPC&iZ`>VqT$LKB9}a~w"
    b"R_Iyl#Q#~7e}QWjGHcb4sm3NRRcsm3%H3vz&HE};4Y}b84La>dB{}7Rk8wljxH;^H6n~%pwy*1sx%u#g1Cbptz3knV&<WE80=9uQ"
    b"CzDNxS`Yz9KU&BxK>C96j?V<`+4_*48o89Bz_0aGfntJnGmKZqBAEQph-OlgdO^_X6t*G*pHuIs9)SmJnwHD<AS@iLd}>UEKnyB^"
    b"j{sUsj;RV$s!h)4!(ay@wn&y*UJ3;}!JC?54k+b4@rtRl?ZCgxYR2f3MTmO%LPO7T8pr`$(bel#qC#gRS`jdn%Bs@RfqabrhRlzB"
    b"XT>Z%ZN*Q^b|-3*HHoSv{NO<xjj#o%b@<XnnRn+Vype;epgtjc&dc+Yg-|CXG|t-3(U|J(=NEoK6K!H=It3AxQ>QVkEOYQF2bdML"
    b"Qf^Nd9_fZe9}>`fgpWNLYwJ;?PTw1BWh5xhlBl^do1FjQO?iS+MYXSGmAUW4RIa4vC^yG99$MHw2U=cJLEZ(tJj-Ns5hDVd-&0HZ"
    b"*qavb>-En0BSeF?X3}8cOU;BZhKY%}$?Bk>H)p*+?S~<R=batD%0f}H(=HI7$8LX6wrmL@CCHX=Qm28#peE6TByxkOiDYc42vm8&"
    b"3z+g5oG8QnzH_w8Vf*yD!H%kengC+|B}qeDIhDsw7@*eXYLb~JxdbBJ<p!~sUq#H~cemr2+^c|Lx(qN)fyKs})9~?U1Y8QQf^dVK"
    b"u^$~}(Es)BILj-4=4Sk*ZJ)>;ASiZu0x{@wxOlH;_Nuu+r%1mtdna+i7kaWp7lFFDd#-PN3@GZDRNL&_#D~a$NY`eBI06ER?ew@p"
    b"UfT>vXg;&o(0p}>Z(dACpwd2%Yk`Q2nz-r;R4R~Bh9!&{^l{2wYc2yW-y;}o369zu-;e3p@!;lnC1v$*Dt*uilE4z`EJ*=7TvxmT"
    b"1Se4SUhlz~*b${!VC?0;QTm%_P;(HkUemEJk5($tpR@3DAtD<~QS-v5FlKG6^S&l39dC!PadCnnQMN=4&?smLvs}YtT>$jer5b%m"
    b"HlSksaH=4B<b+fJ0};mg#<?-`X^tK{bBSstPG18h8SxaKIO_oMMI4=vudg4Z0bQ{WmGyd3wPW`G!#Z!00xIs}HH!LtnKL$|DhxS5"
    b"E+RaDqs6E$7h`Bvo|lVIF;b5-&r>dQF|9~6dCr;5XwWOI)5lo8rIcs@?YzAYUyaw5eewX&%gZBv&ts*D0fh?spks2o>&+4><O&Kk"
    b")w2p86O2!P<cv_^%p=9YTP%NpfWElmfIkZ09!%f>keHdOPO9K`3*t>=J4eU$HHbt5-AOi(P0S-|Avg%JRs`N{yGQ#tFLVQav1`C;"
    b"SnRQEE4yT)UjJvUaPN2>jDNAbx<GeN^KEJ$gPrXBS4X1#y_XoJb}99TsJgaaz%D{f(3DpicxqmpKuOLv#bkBOFOJRpw_a6RPqv{m"
    b"gm=GS09Ehci0g-BFm4rBazzS=k>hkVImW8-o@+uqmyB^1TBe2fOF~%&_calFaP}e;O;rGG0=Ju(L3b<k=9e-?;Z6|-e=TQ(%rLc{"
    b"qe>(=4+I&g4&;npi#bEKOjS<nG=32(1=<t3yNWz=dW%L%B2X3MW743H4_ZKxJ3ivqb@Q9GUmZ6lgm)opqABF;GiYu5siEMO+BGJZ"
    b"R=MA@K2BehzHcCen$4@yZ`lr@wU-YGMC?xA0$9yjglbj4nZm9guvSGQ;6-$?`X_%$+7T<1h3O41#2k{+m0SMp?Mmu1g*aadNGk-E"
    b"Y%`00uY@4IKACZn-jK01ppR9Sls4j0rW(H~$q!z=TTuzDSDbYsJznY`OY2^NG|=Z+L<c?_DOl5s1wDe!%6gr)CCjF5b-1np=K1g}"
    b"WvM*D!p}L(BfX#B`f8U?4=x09VN*n-2cx}%RH85B56KD|?6|Zna(}NRIpOi=E=g`pTi_tUu)_+4#`fD7)QX*<+Sk5TWs9f^O)|hg"
    b"ioHgdZLWF8NH>lhVSdYQ-@`UA8tIbwv7<tgMhSm-xRJMp-%5!vd#34y8KzGldyfZTjOQ@l#Iu$yqOOziOw6x5Pv%XSNFi(WS`U?9"
    b"+Yj9|2?c0iK7?9b#IT5<l+aG?l`rO}6X`{dLP4qh^a!YlQmTCi8EQ3-^uAAGKu3nJD!hcUZ96y~>@|_D6<j!9C5_y>2lKatUy=t3"
    b"p*~^;<j!_Bk*DrpWqE%ba?$m%o3zKO8sLr0BDDs_k`i|V<UIrm$AVZvCG8^4M=~evo^&dOkd((225Ua#=-?UrF7vglD=X4-$}z8V"
    b"HDFur!*O%xm$)4(tJ09T*v*Vd{%||#0eQo4y7%*_>(a?jMKHK$zOy^^(eq+Qhcsg~Mrl3_TDNvMBZ`jaqz+D`6GwLBfF(+Yqg)?c"
    b"ugz>7nR|Wsi9x2=7K^dC9Dq}{Py?aT*WJ6te|9nP1?fTe9$Dhj5l&6MuaU_-{)LzOzrgB735C-3Ok^%YelMmTzvKrK0J}}sqfO@>"
    b"%$wDHTuR4gnzM?1#+BP*&z-$%e@=yfE*?4ID`6<!`u0M-4^G7>6O0(d&h@nOGAZ!->0`QNn!^S9MuGj+Pg!&z8Po)**IYm7z)p+<"
    b"B@Pc}X5V*ZRNqWWGRKEuskqOmzQ51X`WvG6Z0l&vX{vSu3~={y<VGju+*z(4YFG4(1*i9r__q%s>$OzH&-#Xr9}BoY6#2)p`z6@U"
    b"uAnZD;L<(=>v(u_Yj`o6e{wY-pl-k>&7p=WI4h~Eb%qALR7&*m{rVcJ=dR=+`&+@!38$3dJxrb&SCsFk#~;xpN64`mlMY;t;t%^o"
    b"Pm>yPBAD?JitYDpO~m8rw2Woh>6*J_Jm;4`0}I|oTJ<}d10~)Vb#{!^Y*O9qu>GB>5rtCBkc7bhE)=Ux1~F7?f7gZE$qmW=EabS?"
    b"a1w$N#L`UPEFBe@bP2S43`ZtltvD2!^^o~j+m$$j|D3e~{%{DjBTD8#e@ZrvWqnoxsCEFH3Q%QSOYs7N;N2O76SsbJf?hrUJ}O*c"
    b"l<TEa3T2G=5yzgR6W^zY#|^}u{HTy8)~k7LRmh}TbAPt^<1pp9U621V-i3F4r%(FVE!3NIkTG<d^J`ytDpYUg|Kv--cI}>&2Hod6"
    b"Tt9s}m({;LFvQ8@43$(u*~a!UeA1ota>mlpjgC?;AvkVqy6?E#FCFhR7dvF6qB#eJxl==Gy-^zbi>S*#l0%KA3fj6mYnx4h>FLvU"
    b"WH)Cl$^ZM!Ux52}Dt+F#`P{iU`?;;|+&-bnbU?V3MjX}Tg{8b*)9i=)Mdzbv*hbwXV==!L5g_KO6%H&Kw@{3kzj3fUBzvanBTEzB"
    b"C&@;XVuM~c$?*(RlYhS(9z=5hd2&T|a6eCdJNE1Smx4S7)$ORn0}te!A&WzUJ9riAV9HxNDl0@4?}EbaiOEw{?fH!pq~=~<2oV^;"
    b"%tTbB`g4)$Cs?r-rGF^iQnPR6+fGP7CH(cJ+wJt7sL49B80|)A0no%9aR*?qLCkPQf4BmnW-nXV7mc@!A>*oUc|rDp_bGwTM?&)N"
    b"s1~U83bts)5*vTb%;K(9OfK>oab}k6qaXdA3)AVQXdan;5n4ZnqB@ob-9XWT7UI4u(KV*v>`RXdK==pF_u)0mHN;Z4`!i4~nLwrp"
    b"CX*)_IDPEmcO|s)UX&oJ0BOo`NN1|Lksb4R!=bs`j23T;L?xLoJP4`VdgoZ4^L;v9Yt){zSex~cu@MkrTuh5Twk!t~HyToIA0KF%"
    b"%hv3uSB<E>IFnxjJ!e#P?C)_>kh7DBeetJBSde{<))AG&GFen?q{xS53RKbivAuA5UxqBU#TDxzTQvDD1<gdX^6raAv$En@@lX9o"
    b"WQ=J_sg&%#JV#n_qDAAOFmD2`IpQT!af0zd-?DvXUZ=X;zS8gTTFq<`t$g^T>W9gQ>aA^l_dMXqfpp<U7*%rkpx&T_821WGIPx<S"
    b"lLZ8Q(69vgdB%uBFB%$}lF~p(WZU%UY{63^IBVJKy+dGZM-SJOU)wg`A;ut;Y8u~VQ{S;(=+qmzk83NvPDmI9e*(pZnUo^wrl_O>"
    b"vjFFrBlVP9E!wbT(=p+p;1}r|hCvp|l}8$0Fda07_GF<CWivx(Z2s#@hd-n?3w|!+)d%wxV7$E(9DK7}FFRyK=@{B%LBoW8H&0J{"
    b"ev;KDiz4qlYYy1H9<;YYDHr}M;iEtE0PQ_Y82_v%y@@4D&OsIZRKn_Mn0au|s@n!I0k1DDSjl$d))b-q<}>~OKKCH(F`+W()_WKG"
    b"TzlOy9Y`JyISZL!Wz6=s{6-)C?dV>d6yc)za4KfG`qpq56q&bY;T;3sL?`9`HR6p_hQDogPmGsL)(5gA-1uT67s=UEfrR$#$6Bdw"
    b"2GOEBYWU$mbAey(^>O|j<|ll6hX&Nu<qOyR;>8Pb5v#6ZzQ~>~Req{Bb<74Mo6Mra3UvQz0n3F9xOQ=8kv2KYkOAm&Ft&Nh0z9zT"
    b"awLLKGJHO6LzfwR=q~Ef(&b@^_uc1AG`mY2npXSk*MP8Zum+cX<d)$y&xW)|19P8eS5(bJLo{Zz1*6}Pi7hCA49lgYQ2)$)lUoIK"
    b"7yP$Hej)O-W<o(w3o!|(5T9I?n@K7D=EryJVF#;+{>IoO+R;x>6|8Z9muMc;<{<*la~Unah9{GlL?-5Xr2`9j&sOM|aM(|{JeQ6<"
    b"E^gv^WUEnZ(kh3p7TzCt@AET?W85U-tf*J>X|I=MIGkxd#KHQN>>nZagL+SLn0WzF#;j7s(xAdb4%D~1qgC^}21qWz?UH<r({*Ve"
    b"`<uZab9EhOtK?yE$0QX-nS0@ZMOS5sz!0%u_Kg=U)(G|;KHRM;$BO`HO!EdnOO-Ud0b>QEJ4`Av(i>xL{&@~66Kf&Aoxs*QcELE)"
    b"mWvsX-KjU=EwiqoCL$h@WM&sZp~)nV*V=6Jpbo|7D@o*$W<?GIRJIgapy}dBV@#BBC>a$#FB2mv36#3y(;f7G#iY3C7@H^(BwS#{"
    b"#OSxIN?TailnH*rI%g_;G<k-T%d-Rw@M#iGN5jINsfjrD-UtB((!di#*OkWkkQYVaJabb-&OYIR;!^MywO8*{(C(5STEx=b7(m}r"
    b"@*^B>>|MY77}m^`-cwkbOgkeSijGxGde$I=CDG^}Lt;x_V`#0h8(}Ox$QMz&73*m0<wYKUP<WMZ_sGLIb2d(lf(?cPI~Wg_o@Xlm"
    b"R9!xzF+$+x;ZU1Wmg?XR@f@|DGNv&1AVCp$PxNxCc-Vt|Jn}Q(hhiY%uf=sAS-M~vU9}5rIiPVF-psC+n)`M)`%DgAtEObu$~0Sg"
    b"c0!HJz^g427LgEY6vRcY_D|L>h$%MwXme`|X4GTj_!`ESe4RUVVfwJI^QwI(JH(RlW?X*{51uq|b<#v|<0K7%W2P5~##5E=2z`Vo"
    b"cpKZS7H!qhcl12rr#cZ(oD1EgXw2DRBR2y$3V8ImMi)hfTSBxf)jwZiHj{nsrTrSa;1Nk5R|>UVYc8{GC%1vF&fxs_R?<=Kr<-dA"
    b"toDKHB({tlkwkj=tHI6gW*1-SWgl)E1!d-~ax96vD!Nv;rygJvFV{$5_H&@gz}VZIo7_lc?=jRn4@Mch$ufXIu>WJApJ$XwD>2Z!"
    b"D{)foI<$<<NFh)I^gM<t`iRp_lfK8EQo9g0XHrvkbAuYw`X;gwpkq^9ew!gB-2r>g4KU7qf82wrLS!DBY6HT1)<a#Hs_8>FB?F`p"
    b"GDpKMRvW*PzzKZ3-b3w#aM-M1RnFkG*rR6D$%}qLIT>9)hy$HkU(VgmX-=U=Z?v|o7gE{!gB22S-G>Yta_rC6Ae%Vyq>B2-o~zE>"
    b"ZIfSccW<-0mEO|83qVI`1yXbZeT+Uug*18z_CG&cM!=2neA(e(0E?KA4JsKkX2A=HVmvEY%|%XWTozdj2TP9tu@qg)9JTfTC1v3I"
    b"skOIJfD2dl97{nTm7rJj@&WOW^dshQsf%473@0&8gz5Htb4#^}cP)gmYQb<AIfE0y=9IN{pzv1*nI_4S;IwJRN0W*(P9+9gpKE61"
    b"VQh90TK4zKZj?yu^Q~seg-Hz%t`KLSH_2XN`03WBw8yZ{P*SO-t9zNWil~zUQc`KFQ71vo#NG2W<hIwA@gvkGO!g*RHQcRO{==y?"
    b"(=;cr=d*a95u$B#6aGC#UVxZrwN8&!0<6g!U}&(mC_U10uZIe)EWMKQ)stRN-q7#!r~kmhAw)X(J0M4Fh}^M+BqRQ<O$Av9=}n7)"
    b"FY)yFeGDMZ(z4&O@x0|qx~z^6!qMpVOlhnmYB{z92=b<vfVZ2$XZOL(#Q@N+o9d+Ca8s^HOuijEWgY?MC0c$l;bu5&$lPD&wD5nH"
    b"?x(U`qM*!)={5ek_|~6UW#2{=tidX!7SE}9Z^m^CTD8DAsou?G|8*}6vs_;C{w95FnN4Ou5TXM>Q>MW+eC&l(vxi~D1K~TPG{s)m"
    b"o^v65UtB@Q?V$_MK%C5_*%)7QJIGs)Tjm>jRHrTgEIg}ueZJufyWwRo4|1)hx>=YDw0qt+EP;3vy1JN(KNDe$nU@lVVFlcq`JYJY"
    b"$I~)J$S5=fesg_1c{vL4vfyC{QW&N{szY9eWS=^7#EPXC8Sb_e6+v0P(W8DB>l@M%>htwqkwXnY1*KYY?c+Hz36#$9!%BF3U@PlJ"
    b"8zR~U0OKfe)5vog@0lI(cmi)Jz}dhF7?*62dOYSN9%BSLZwe~&(=s}r_8HAyeJ2Oi)8%-a^kL=Mu$^ddi<$=N`Ww*T`WPiN^j~e{"
    b"1kaa~zlBCHK8d&~nlPDZZ_6}B3OutmjeL?Uh*zh6aX}a7+<Mlam~FW&IiJA?R}L`$j}pe;7ve6cj436G$@GXN+IOb;1!Ls8jf)nw"
    b"ai8g%?t|2GEG~pfbqp<r>BF9m%EA)EQ&h)g=~R_rXHBsuJaC#2?@9Ox+u?#goP8^7B$n+3SbT<e(rP?8dygqP?5rOW_pusA-?5s?"
    b"-89`yq|V44L$z_iv91ykdtiTO=8}ViE4+4^;8AXnX`n1~X^v>XE%%N88p;whZTPRP^Ehw2h;eqhXI5U<AmC^ibAZ@`{sG0hyW6Fw"
    b"VGkUHSi{z7K4h>#IxmfOMIO0Xu38{TDx3_&qe9gAtJJ0zi`=F#1trB7;K@Utyl`8MMB-Y$=`y7sw#(pGtNT&o&ftkOkpp?beJy>K"
    b"5p9jpkd3GA+G6-$K`v#i-4q`hW}{USrD@lc9Us!x7ZN=D&fTq{JA)(W6AD!nV1iM-j9-c#VJf=m*-oxP)$JIZBfpOK_z=e-gOOm#"
    b"o>eoW*8D4<TkVZH7Js2{(OfA8<ma+uFbE+7S>WU_3z6bjmf+eUfe$&+(NVBfWM3FQyai<tl^H|3n7E+p)ZUPe2+<J10b|TAxnQFp"
    b"4|hh=RtkrqBz-@@4K%>c=%)tMDp03(-KOEs03)Z8#e<O^8e3Tn1zL|WNUr?zIDKovPNWa*_Wc5ibPebl*1U>%;iUPSU-btN{A8#Y"
    b"TWib7qsxQ%4S$Yp$UyH}<04ldvk^^}>0_?wg1W9$k_?4}bp*cU@0h<Q{F=H>|KP0L_AHMz8=u=aCj##vZu)}$tq`(0$i-Fha5sF4"
    b"7WUCWQ?0ktK14XY#PZY;y`K)psOO@&*dUq3%z@Z+LTp}gD;U>6I&u`*+?9kvEGwOc1sCbL5X7yLp~<X&NEeJPlX&pdG#q<BUy`y6"
    b"+~(5iA6^@qvWl)*@KEJp2*<k*#j3^sQvN5};*-C+*MG-8eC{$;_dz8_WZhZ^)OfDY%z)NiS`K@lXZNmY(ug@f?bUW>AP7ZeWFmDP"
    b"6mc>~Cg`1=wdP?gNVc6;sGsVEAl=734@myD{>gB{CIN#jX9~>AQm|>~>`!j*SZOUU3p@EfcOI6vPdN&bv!g=1Wd_f%{k7>cM+tM)"
    b"j*tE2<FYr83rKaw@xU2Dr)-q(q0$U!Etx!1y^tN--&bgZAhN50XROf}Cl{R-a>O%4E>XTCa%DY}OKMIokCt3HF3eF_RAV+QN%!hK"
    b"2K++y{J)_a-?umGL*R=0-V1p%@~hbgrFEzC#z}CHrr(svQu>aIvjpTpL1-PS2b=hIZJCGi*qSY8;Urx@mn6yNqdR|ko!pB;D79CN"
    b"QKkDh{}pQ0ND^9+7t<rlFY{F~MNDSFJ(!r{sC&P(cLkCy-MQ;J^6&%7$<5$2j7rYwz^BTw^jgZK*eyc_dPmNXc2Hx+?-n_gnoTcJ"
    b"<<^0TfNKUBozlD@`VjmTv(R~3-y*TTHVu@jDqHs!=J`m}F+)|02OR!MdH8sQ4f(mgM^z+THXC3-<R#rv?i{HMU3J!8>Rj(p3tl2A"
    b"4IQrVb}ula5E!pLhX7O#!L#DMq>+Z`7=+PW6SZ6;bzE2(E3O1?Nbm%zDUvPwc7i&K<u5m>NZbXICwM~|gvM;+A6n;Uz>V1QWi0ZA"
    b"Et+Tp4v+0KZEc`W99so1HJd<nKEljfj#hom(ikPU07MDk)y`x^>*rlF8BsRipc(XkNdO}Ro%=O^dKL$`ehKnkpV_u;xE0lxwMH**"
    b"<0I5NhA`lLcd@zn$l<}bWDX;ieV1ekmr0E=6{RRfPK&_d3f)ecuZ`rpi$#os?-l=fa62cN5h=kwjP{u>$JWQFO_A=)36&kx4xL5p"
    b"?%fh8&Rg$?s`|vSnLg>kYX=A~rs}b<9B?npQUF<=!lqMLzc$<Q0l=vLs2r@1J2~hSK|$sknKb+8co6oAD?a1`c3kyvX!d$tjQYBG"
    b"e}Mg$M_mrHI1yvx_eiHMU}|_1Y~g_52h~H*=$DrTRXF*^N4OhD`4jtR$vR`L#y*gsY{6eR$Nn0;ufbnu+K|Y~uC!sLc$Qdbba(SF"
    b"HCrqQid^^6Di*oT0)iZ0V7GBXg8LuGt>~w30cd?DC^AEYT9zSdpfk@o{_g_l262%myp`{Q3855)vastwoOwQ5Qn0a*Oi73Yj&FZi"
    b"ILH_$*Q{fIoeon53ERHRE0<X%`^GhUPNd^h?{H7$5lS#P(Vg9UCjZBAzNr-7-VI+QdDf6er@mT{wtJM9Fd&TwdgjM7=L6*ISt6|C"
    b"4h=U63<O0tE*JvcU@KRXwIe-w<-f~aT0|>*T?}-bh=L?Dd7w&XOsqr70L)lLy1^Qgg|slPO!>59n(N<w^`~KbnwKe|qA}HkZu4#`"
    b"bPE20W(YO-%sZV0>>y-WcPF|dM>$4^)S_pWwoELD=xAoKx9|nKS#A>6m_(W2P)343(F_dfVtA==s$0eu4$Bmp^Mn|3s=pyD`}(d@"
    b"c<BYzkI%;LC1UPpu)(#y=qA~J>;g)JRHAgNlyK`~+AfJbFLQANz>_;_37z!vL3MG0UWe(V+%-JLWsXXW+@niWKYuwUm}O+=zo6$_"
    b";xNBGOC34#BTTOa_r8k|u=Qd~s4`<O5D0m;u+*4Ma0H^X`)NNmjvbYu4=A6%^^sFX(Xq?xWHF&#iukPZ&w!*UeZ7U^v19BKHYD@w"
    b"`R!mL^#+5kgezRxL0h{!cL}_%ol4y}z#K6P{VPLdX1lRcE5VrKE!=>XI5=&FC3Tgq-J7_<B<is+SZWu44FI!zbIi(TWMjHSSBJ#k"
    b"6@`e@MaeO%PZu`CynzDOvF*^KgRd;Y<A07;atx2R+SBI?`)1B6s#Iqy05-ua#!=|K`>`Y<@@;y-U&<ljgS44<l(>y^0iWxFIC_(a"
    b"VNO7yt|ikAYyU`@jAn}Bc&<&Afy($pJU!kC!gQRi14dpHfkz72Vc%q9w@$Y}Ys1x3l~xi1&&3c9C8H(reA$K1CA7r3h`A|o5}=@H"
    b"Xsa+CQevVs(MU;f78dWRzI}GT3bQvlO7y5KyB>#d*6Z(xPoqT|O36ia_vX}-DL5J!yQuokwuF9P@>paL1hFdIsyw~8?U;C&bSaST"
    b"RsON~QNJqMmPC$ayZ|-A5!;F>8y;mttBEc0mDvF`#$`=cUuz6+8hy7{EgNaj<+WE|PtxLULZ5^}wK^;Y?%V3Mn>-q5&z_^8ST}?="
    b"th?N_y<rm9UdC&gTtei=F&<mUbzeg`eJiB>0@k|gb*-cLCl7i?_R-1O)X3JSv~J}_wWyk`i+%et>6{L=Er%_=N<ehrnU#N(9kH#s"
    b"X<F5fp-R`d>;){=a;pR^v~<LaV$3w`36u&AqdY_}StNQ&Cq~p@MPn4xEsen6E*A)TX^$rht+%vC)v)%V4i%YQZ3h$n?g%scg7?t|"
    b"0Qz4H8bwClbx5fj*Xf99%e6ZK#~qSJBP_(fc=7o9>K@lpRiDtwgF-L&DPlJWl}YGN(?OWViZW#cyKftJtKm*ospsAK5^CQW{zJ2T"
    b"@>^XpxVyN>i_#6Y*&@e7iV!@%VV}c4DM_8oy8u|3ft;laUPAm3H$Fg~SUD<`!FmPRR8pdqs;wnq6^H|!tkJC=(Yw*wLseg_WhB+="
    b"#fwttyros5Stg_AK6a)sLbRm7q6_Z6fF>7x&QG%*ygncm!^q``0<#E(D3tjHvCI~78kE_TV4JC!JsC@s-7<X)r|#gkb(omHLNFil"
    b"ynlC6bzqG4IDd=^NmQ3J{%yfy>D1j~dFQZJhQy&4QP6+gDlIm>6+V8!rso&XSzQY_9Aclm<4oNufh|b1j{e<0Ra`b-T0celv?^9e"
    b"jJPOM{r<+HgbCxkCjW@!yRhn7KsPIjR6BC@Oo#D#4Ix9>CYASCf}0|~6B}m-t9RlDtg@o0Nesx9X8s>wmQ+8!6!^5F!A9-kIu0Hz"
    b"RnA~*Azho%s3fw}D{4^!#_$>XtiwU|lLRnj-rsuPb(<MevTlTZUW(ix4}N><P`1rc!p$qBykov>A+@Jn8DidQr@J_11VYBGGMFV^"
    b"Db_JYSchz$`0xg&>b*t&7BEGpNB%g0tP^t$@<@8R5#WgH`?#tq<Pnem_mh5smD)H`Rf;m}PBo?7B>2Y4sIkdTPpm=}`dss+gh+cj"
    b"8!aD18OOR!9ErsbRwS4-mW3X!g-s@omtUM?(**Q%ly#wfo@p@K()oa<{^u1kMd7mBjY@}=RX99dO@SN@RVHwF#~lTD`*cnVEU@{}"
    b"dze%4Q`Pb4;8npeJ@bpbLa~ZxqKhd3AZc*9PfZYTxJ?+UZ|{kDH61Qz!a&6iv$G~%JGcpMqX{TSnZ^i1#eO_@q-NEgN^IPlj>kbo"
    b"$()j%<V(3D{9cAj#=jM=A(|~0l0s1<ZsneOLx&K3`5Dc7?^W2N<(L>nfY1&2gee6f$sEf9U3~Zk`XGW=CCH238m`c&Pu1!@279@)"
    b"?&2{IROI6_f4GY7_bpbi@WKgZM*lKk%&*P5FobgNj+W}m)+}xGR@P8nAzogOUans~icaAMn-*JCF*=c+bMF`VrAPfIT{H^iZXmuR"
    b"uh6Cdu#cv6dr1jiT})i_Yi2BG!_w}Jy8bGJQI#;pk=b%_FaraXrc8!bQmJs)fPq_o1NpBkQ#^q|hG_^>&W3}LCj$Tna)C+4gxHnl"
    b"bt=vsRM<ESKyOuEkl1qP){+(`P}O@7b)XhGjJ~5mA%a?wmn$}<iW~~B4D18Lni#d-ql+*2yT>uNabYJ1qXkZJWY9z`^SJiW`Z0`m"
    b"`QlVh6z?c{Nz6FBs!&B!L&0_tx*d{XbY5E@iRJ)*&|$xO45>>bpVr+t5g-6+2x~aDOhlO^2kr2EP-zVXb84vMSWEaKj{Qma7@pFg"
    b"s@6mZ>D+c?6e((8Z>5)k@t%Mhrv}olpkA+bX{sf~d4qEiuNti*?9YdL0)c|Ivu*q{ApLY=i5nnFP!Y%{+<5DE(oQ`4Fjx$@8jLoM"
    b"@Y|#DNaQ;CITKN^fND*Xbb!pLLPv_sRXE8#zz`6@z}uC$=DOLghIYYakJb{>;I2_`WE<n1XL+xn)p!n@L%SdcvD!*sYPeR3jt0uh"
    b"1*HN%7Vl+K_T3+Ci=E*=UTNyyW+Ru@b-H(XQa?+yH20k$TXkTw$~M*xJsM>})0)7Z(<I$%tG}TIpI3`d1i54~)Qy!0s+zTmqm-_Z"
    b"^}yR(0+EA2`@I~L=%+D`#aZj0|M8G|zyH=%e(%t~+No9fXQ?gNy8*O9)BL7KEUg{sloG`Fg4&AnuzR&YnEe{pi;`w5nrx2{3#+bL"
    b"XTtEY7u}9dL`A+{_0S$^?KQzN05mGtO{9|2WjMv1k6+U4=l%)A!q#a|P_{q(sDT@@B41NULA;c8;FWS(#FgV@LJt{|xh%YJ%U9+J"
    b"6elEUo|k<zlP*~nf62N7CMIR(q1V#t+bQxX#Cwu*Q7)N4EXJSyjw!&!ai+9u?@CAot`-y)%|BDmRJ;BPe5?&w`u&ZbwCDqVn={%2"
    b"VOsM23)(_Zvm6&SaFW~PD@CD7G4Lq#nuK%EkEYW5SH|~}oaFOX0@qQjL91)0t*Wj|(RluG9;|~0Ym~^zP~|U&UUlZOa7~>k|7dW1"
    b"603asDegDPMroWzzJ^b-JQ?6<)zV%3`C~<FF&C2^0nFE>6UtJ$fJ2g)`*ru_slYWx4$u<2#V~8ciB|B^#1|);QYRV)Jb;!Y>kZ_E"
    b"n9=Yav&Hmls7T}Q4qxTMu*IUwg3}e$_nkxWR{LQMwpz5LxhRgan3K~A%|8MGA}O?C7tmu|;BVSCs5CZMdX%Gf;Qgg%fs~ez+IJ4H"
    b"T7OYLkR?tdIS_|m?((7e|Eze!Q8~%Vk}wR``O#;LYL=ghphiY7v@V~8XQ2II(FQfl%v7*ZU_Hag6mfB>AN2|Dp=U9wYmUhiSD#GS"
    b"0w@<NBr&1?qg_0H@~EfGG=``y{-4HEe%OCz_m;q{ptSpUJLBUy`QHsd>(f61b-n~3V$m5Mjo6_#*$P{a)Y(KgKCIgv4V8;BlBt8="
    b"@tzv_0ZP}Cd+{7<gP@Ua=JPWTJavCF<jWXP$YiEU#&FaamT|iTw0QcTM~#YbQjWj#0;L{;<I^&<dm!CSP9v9JodE(=QyWsQ<V^C_"
    b"N$9470HPcjb@yBWV~%?M-bUORcm6630Hw;j84s=qTFx+ikX^5(4Tn-E>9In*gNEa_IJ-y<tA@&PL^(}}4r5TT=YBsP5S)w;iB|eu"
    b"naof6=%!Ct7ME)(;RzNM=G`VYOZg{4B{0~u^dXn2DzcqJ{K}{0r!8C^d&cbHA!tHf;PdtsmAf-si;S+yoM1`FB(x1*g-Q<jb1Z}*"
    b"^Uw1{J4R-T_@g(s`Py%ye1z%ta}VD02oo2kF@lm&6az$=m{QZzUwH%`K>!l8@^+2Nd0<^<T>w%XLv!qZ)6L#R%<I1jY%d0Yl1n0t"
    b"k}=qi7do3SFP`Zh`Nfewqm1wSiL2KU9_DtK<dCIZom;}>6+8Y%esKH6)S4kQOADcbThGyk+ClErv%E!iGHDm}F06y<_}J9P8(spT"
    b"59Pk275hx)^<52;4;<gYScbF8_JfII)r9jXhBB}N)fg@xdk+AT4e;p+*U@^Yhyjz)NLfqnCQs`oLmsd8mE;?Q3DCapsV6LW8R0q+"
    b"LcgpW5y*DoU;gY;fN#nMHTMTq-hiWcw=@YXhechaw80guR5M6BoGY^9PEP?4vo*9Y7xH;Zo`{;pl>HPzVZGg#l>rcaNUz{?%{%Y`"
    b"Xoz;ku*{5_lkeY*)9sEwU#3h5r)F0?KL%+qBY_y0*4Cn6iorA>Em6Sj9n#~}ttA~oPC1OM_?xA-z-igxJPR4$_Sma<UKg`6xcf5?"
    b"3m)$7tt6x;--TV4DJ$w5(-q3&Z*mNv9~Guv{~>=l^&|_pbuF^XA4h+RltsQ{Y&y`|0bo|`{NXxm<MK9?yS-`BWQ|8~>ucMXn$#MM"
    b";`BA$U(mIFZ}8+g>2P7puC^X)Q91hDt~;f9!-WMu-bSOy&o5Rmjy!=*GJuf7R<E{r#gY1m?GFV6ph=HR&Y&9>2pFb|Mt(w_F=~!S"
    b"URuImz#iY==Nl2*bz`mht};<f06&!$$JPa8hbUk8al)~@%81rcI;eI2oB17C<E+E?`{;vMU{9VvB$v^2aSN6cjB*t#JDLyLF^~9A"
    b")cWWFMB)cFzJ;^rJW9en0Xuz6hJ5`v=06F!Vr=QE9{9gvX=@zJs<>sb;U<1Vym)S&qwJ+<d$%Y2kxnTJWc7)di*l6WE7t)ZsX{_("
    b"gCAGTaB;}a>bYM1Z(p&izkK;13ev%3X5M&A^!d8+Q(N(!V68|IA9_jDI_E)zWB}oOQX)(D6M{xqE}cXOWRd9HfXjvIKA;uTFa+h?"
    b"8Aj{MmRG=1AQCq&-_^dwTWSNZ1x31;CSSp@NbW`yi4u;-TE;)3oV=pXAgTuJtC1ts7hjssp4f+K_gO_z50|*flkq(83J<#bz~<L2"
    b"Y>w_V9xUI?HNC}I>c$_Q!b%ng13uqQxZ*d!d?*8Lh!YrfVVo;(KcC*}^|c7`;E+b&?U<GMbD`>_AV#iX-vw{|WjV{SYGB_|H^urg"
    b"Al~O(wH*{%)XFW1j0n_8q>mG24ka>WPF`FsHSR*#jcv1!7MQ>lxfALbY;SV)byiGb=kQS<?e<eqhDgjit?!x6KO|hhf+$|`+85r)"
    b"<p-On#7hg#zs!(~Oma*8*`pMTIu^a(nV&JCS6t6)hWhU~V&JA?GP_JeVji?1-+BYz=KvXh23V+eJDct;M!>wQAVC!td!$S%IUl-a"
    b"YvqFUraPg^fTA;F)Bz;}zpixJdX+>j=_s=B6IP-#^|)k`z=XZXcR%u)sylipbZH?j_IMK^Y)b^S@S|%mPWX+&u=U@t^hhEtak8UV"
    b"5~5#{teSQ`99@M!6!61v<KuskZrX~b7#}srWzJJ^`A;PHN6KD(>UO3ScEqilID`pins~+171oqZ$5#<SO~WEUdIK3ENY~mHcPJgF"
    b"x{~9I_1BAlTxy*QJk@O%|8&{6D&Fb}mA_>b<Ic-rXE<1G0bMKoXdZN#J&6EFE`+BX&bsi}766X^n`-_ZMb@;o_~7Hq;0L*82q)=!"
    b"xPWAIX$;F23@Ra+sY{+d+CB~c@7l~mkTP7H1b}!MSpE3`T4mldD+Xn&#zQ=2kxMyrKY}XiCNymf;FcPQL|Ay9ogLgj<V|ft_9kLS"
    b"_q;TiyxyKoG{E7^`K8~qQTdmGr`OFE$McRp)I4#UkeP4tS~Om^gBUS@DGs{(<gS$#L^K@lUNo@nDPZ}ygYz|{_I7fZ?Y@&|?qK=z"
    b"oU~gjD(xB`*{wjC{2cbr4J$1(_=lk%AFj3jz0AP;YrIa1Xdq{Mbx~>iUTD<gTv87*@Sj5t9lE~vke<I~u@gGaF;9Qxl1_8%LG#pK"
    b"*20(V6B4YUa+ao?SwEzHKv7}^uSb%$@UQ9C^h2Tc4tY9!6axiQ`-b2z|KTvx<l+>=Xk_l7$|IC|d;`;AT2wG4)r3re#{eqqjT7-F"
    b"P&Blt<+Q*z$;6$O?Cz9VQISbO1GdL6F~X~hdn&@FK=*h;lU%s&EnT|jVR^g%cSIEJ_;Xa|g_`SOWpHhrR|l`aIqD%x)p8*(^o$~="
    b"0JqPsxB$Nbz>I<7ntz1;HI5A7bGY->?r^J-v4yE*yi2iqnulMXZ;jVaODs!5>Kq|q(27k5I~dTwD3c`5y0|jYg(%aB_rC*cDgs*i"
    b"7+ZKNw(v#h`l`XlOkJ#cDvJG+BgIqAkRPg^g+Zv#r!qOB)vwAHVh?V8qP_%`G2iLlbNPxM8^$YMj<`}?Xb!S(!;9`^tKR^if8*R%"
    b"xwkYc*_~{uXivkZEV?DB;x#ye6`8FEjm5#UhU^mE!Uu&%7R9`5q^Gf8bXBSmZE6wnAudP?s=cf)g7Z2e(j3(UM6ON@-XDq!WRgsi"
    b"TdX+(a+pHN8xzm5X#hwdFdu?BB4-+}*tjM6;3YdjJwNaDRaVv4Hm|6*a{ufa%ID632}i{I_Jkx8*u~H1Cl`22?uES#EhuQmUl3^G"
    b"ZwYIUr$St?u~fyH+CDAm090o8Ke}6A#Q-x+fhr$e5SPMO<><RFpSMiKcia;fl|9T}-xEPME6ZrB!SWr|e95ke5~m9ax0?BddCi?("
    b"KG)&}vHtg3qoV~QBe%`YPNnV`JtgH2Lz4~TubR`}rSgFRJIuKMXVp8<p|9W|_DzpNz1#oApnP(kb~|T}K<Rom*fq7{+I-4%CI%mC"
    b"=e=IeJrR7{Zw9&Z=zN47=B~5M6tKGSz}VqvX#e1xci3`ixejdJO&*N$ZyUzC%G!M=!PxVNYn1})O4ezcV`k`LL+@tN#s5f%kPgM#"
    b"b~jMR!AEQvY%_Y<NQ69IB|MzsBC86%;h`+UD`;5G-_tC|XOzAk=fwoQyRUjQhpIze9wC;9-Y;0>Wy)OIVm1F6@-518MRJuS2i4C*"
    b"Gy+C>$Tx252!e5<(PGvxvq!$pl(5iQG(gNTKLvxpPZn>G7QmcqX<M;54*WOG@R9-5JsYrS&5ZGZz|OMKSL9|0Rbs)sopl#q3Mafu"
    b"SEZ@et74hOIW^aSAiV*kzJ@L1Ks(e=!bfA3xp4y!{0`{)_Hrg0CHxfvD)~)is;K$jXk&|ulpzJ4F+E8~NFT>fDEwL8Dd+a~>uo3Z"
    b">nm?SVFpc}+8g#;e=S&3(G6GMh;V9Y(F1lBuv`mkO`7#GCbI*eYRqU^-y^Gm*mz&Dvd13vp&u%wbqYYc3(#_xs6a%Dv2VYZ&o)6v"
    b"pg|c|`>)wi)6?E!PmjryY=Pn8b}*&K!N-0`-Gs`$_DeqZ8O<(5`KO^*Hqun$RAl4m>_UN*nn;Li_srcyd8Dr2g!TK(@Q5L)PQnn;"
    b"_9G7SwJ)$6&D>XD4}&(c^OV>|=y_nNu7)@-Tex>e!i;kQeq@wQijoOM;CZzo&#W{M7rY)Nd}uCQXbopcRt>hWq(R^_4go)PikXSh"
    b"aPz{pXWi^9k~6{cOA>950N85KSAwcTw*~J_sRUi>m6~l*V9eBKa=79O-~yRIdGoK;e}i@$Py9^v?)+8v?wod|w)MtmyX>BQ*`Zp9"
    b"*pX*o<pVcqk4Acz=_Y@ld==Wph(RzUy)i)~$&;;`BUIeJN(Mmzlanyy7kQN>du@pkhN2V2Z(5fN_qnnm1V*-1JBzLDGte$BiY%~j"
    b"xIx7)q$hCQn2Ch%+U}SW!N{w?uIw>3;;Ve(O#d+_{NpaV8d&_^r_x_&=-Fl(?a9?T4J6(#c29AW?dT~4AWZ-jC8EA=Q$$)khSw;N"
    b"ic6Zh2VEh!S!b0@7(VVyC`*!c{0<WWtuhsI?mL1p26ryv9m=ZHIDrP3q$(&S5zkIYMtME{l}LDtZ*$~ga;cLNpDpP#JgAl(0iXG;"
    b"mdm(!Yfizmux}ZER!h|>Xd-<3AZnXM2!8p<V*uxX!Sg~IfEdfGnLo4GYmNbNZZW)JG<D%NJ*ZFJk?FBLLXVrX7_KzXL50z}QQ924"
    b")lr5w>9G2*G3=FmrUH~r8PwquLJGo=^>QRB?jdB>7T}u+&xpMPWE~-DuI?JdB>lZnV=+L>wS_pqMG-m{K?K@(2y#{Q^c(1QRVM3*"
    b"3k`+M#P$p687OYt^iZxyRA5+Ea1o9TX*(PiTbdQGp}*sQC6u6vQO27-f4~RhfaWRao5o09{2TKKWWbxKm4kbXDtu}IiQy2|d)%jL"
    b"=-)m^&RbJ(^6!rYq`FN8rlEx>kO$SI3PF4`w)gH!Y%BI38DOV`Lu@V4^KG*Pw5j|&BiW^GFDjFmQq7j?N(H<vb#Z*<+!y_S%YVsY"
    b"9}_+~eb27Ii0P8S-3-|vD7f-H3XY3XruJ(j;dHQD+n%3cq|RAI0G!)IRizq=^Q2;u!bf5UK6FYtMW7f9^L^(Hg7fu!*s=Idb?@xr"
    b"%U`sdF*@Bh;Hb_J$+bP*Uaf1c0~Aed<$yuze&62~sp8l`-Hp4}=2|hn7@t7K!Zj5GOitSgB%auYn=QoZ`8fioR9pRuD`#CzSuU!d"
    b"s$6e+)jJlhCZ*o7HmtQj{=AvCE*Y&g_247*q~?s<2qd4;{AmA;)ltpgI-}0}QWVjanl#j7tY$kn^opIa!tZ0#vCvlq^fiZ|6P!eF"
    b"!K$cN)OysVLFgV+jPva9H>Y_#GdqW4KNIVv{)#`spJ#xmf_q=NLkFzsNxe_qP2krfK-gn_JR0b6Uu_eOg&}Ho$`;F>`EOgHx%X3_"
    b"TnyFrxZ=QcB2KsOXP9O;sk4XpkAO#h#84ao8QZ;CV;;|ZLs3cIfThKL@)Z@yop;zFwL_Fi|Aa@G7t`h3$NzW>gUm(Cslj0ugXktY"
    b"7q1?R?B)g?8gx*8sB`Gh3-lnUwo|ZD-0+nE)N(4)d{S8tg}0(sK{w(o9qmhHy$AixF<Z=Mbts@ww2))rsc(+ls0s+|^7Cr+hK(E~"
    b"H}H%NIztB;w>f6uhr#%x?s3nA>0(p8_vc9MBO4VpGLx=)l#TDb@62!&*G1=Xo9Ci#ci5vf);IV>W;dN&I}lf+tzYGuR_qNSFZ0Lk"
    b"qXv{?BVb6qg#<86De>C`#1WE)U$CrNw@+!5r**<o+mXLiXX_l9CA7N^%LFhoWrs(D{vVFsz%Lnsh%<h<X{Wq0isDY`UtteQ%!kV#"
    b"%44z_DlQSu4ej67N07Og@G5HdMp0^f5FTotP}#i9@;Ew`51Z=-)w2#l<;h38myMe<ZTmf4Z0}G9NJAWHNB&vzaO~=O@MS)&oD)t_"
    b"mS@0*xVdARQKA1Nvvd>kxT%BjJY#Jwp+;_nm!U5G-p{=6ajf@RIal(5gjxzahfeteS9~AkDoQMYVp)#5?a9R_m`m7rUA%NeK|>Su"
    b"J$1I@5Bl4uA$AEpp0IA`ZTSyXVtP?(nAHT|{q^r@TiyU>-rgqe6)kWV$}DVSG)(j$-~Dut;#C)MxUKl7<!(sXx$jEgE_-8(6ly*b"
    b"JWYgkq>>X+>{vRGbAIa2JnDjOmAgx<8hg1rbY-JizSo&W81`dVdR$H4QCfqtxWwdM;3IgtOZk!|<8FLXINbno{p`N!iq3SzSTNub"
    b"BYor^3<cz*E-(&lER+`_;_yShT57$Q0HPZxRdy{~p+D&3_z^&zR7&@I@gs9tH81<jwTE(HPmCkCL=$+&c&yacm+-uv?k1xZrBOlo"
    b"lem@Uv(dgv$ZuBKFI&hmdRdxe`Lt~%L-0g8)l)#8Zfy~gD;Fx<9B}?h@y6<6quV+`SrrM*c6LJ_s91vj@Iu5it({yW^8rH01y6Nk"
    b"IO0U4sNUrSPz|64u1SM1xO65u1B*F-hPZLTlwcfy#%0z>AaLf$)zx>W{{l5zny4Ac%}q=gXD@Zc&w|X$PKDW-5Im|SWu&c^@Vlm<"
    b"7U8f7#4aoFQ+Rwf>Cq%rBe_hL1UI`-s>kUy2cAMtLc#dk!p!?47~CA&Z%xGz?}I8I2FIX++*igPObwpo@CLO?-it|u3HO%De1ZRl"
    b"%!2rNEz%?Kj_yHlCF11|urr|slNzOyG4>>W@p_!VZEoMs7qikbe$XhDI#F8eYp4Ch_BRW~oEY)|W<;1n6$Ol|Q`7+x5c9rt9aoc?"
    b"G#Hc^)~s~_{(vMmGs-j*Gp8ppG2dOBN4Y*~SB=Uc@EX|1roRr=`HDt@`jv&k-uS*E$X&S*l~rJg@$L$@08fDt++|626qoyqsj@T}"
    b"yO6^vgSPHln>*aDJe)Fa)$M|&4TnIg|Eq(akJ~*93+|&8u|qR8Xs@G&9vt62k?a~F<V_g`Hkt!7Yt(`iMs#Z?RYcvk8>2=M?O)1D"
    b"CZ6Z0mtU_tXp;m<aNdw51L&=9P)V4uC8u<i@aBv5Do!u~I=x?#SJ134K};*oPrW}e|Kv;}_<mNvj~olyDQ^hU^E(OxVKv7bf8l*F"
    b"j$qoP$bA(g5wKJF#j&~Tb{kKhRxm8uStPJ9Fq=VZOF`P2fB2p{MP+o3aymz-E{I0|#aQP$^~cdIYq*y>V~Lx`DTyf&lq#*Z2)-#8"
    b"8}O%P+Znf53db?KtOb3-g{1jAD*spypj9$%ILLU1ikDm_#lk^T9Y&s-#k?LOh2g1imzAsgpA82p8<1X2V#A*oQTM~reGiyqE#SWx"
    b"fd)eI(Kogt!XXc~i&z5h7G1ScXf;cxL8u7B31sDP%9MpBTxp5=ZH?J~wO$|7zpnXxF&mJ-W`61MHBGhx?y_JZ2NDD%tIVpZE<(-n"
    b"gTD$)#s<eyBQWfV%AO9u;*x7@96%=;arj_^;JasU`p6u&xbNOeZfZ4y-<1lSdZeUkyNrQQKiqM6II9>?47}ss>}h$<5ne<@HIG|!"
    b"_S>uC_WnudUGk5Q=q1}MAuv=-j{J)QbB+{dDJ6i{XW!@=)^ImfuVm(Y)j>cs-ER@aZ7O5<sZNpAv~X}gL4h-KjEgjcz^l~t-P5@9"
    b"TXE;$O0R}d9*O06Dnd#xv7u4Jub$GdV+^(bCf-gr+XhB)*uj$Y7|(JzAG$wb{ne(>1L&$ABJfyn!XML7SD4uhZq+lEq^zrDCWXX)"
    b"wMl{$%W6GbgrYj=C;L_+7F3;Nv0yW_M~^fa#qUu<zC_mwbtD$ph$av(wTCMmR$PbmdUY89&&fzbL7?^(N&#$%Bhz{x0lq7x|9(C+"
    b"?Y~*mPwB;K;$@?91JJvLEp7l{-bWrXQU;m{Ry3iU1&wm>C#>jVPI!b;l(Qt~KiI2l5O{Sjv75pdqM$ou&Y^*zYux<k1D+mlSmrg;"
    b"NBY-70P*Dz?>qA$nqhf9NeTy1wT_CX#}HAfh!t6xD~&{5Dgi8Wwx~{8yw&urBQ#$czg~oc8c7D`O20;NX*in4K_xzUb_RV=`6>b*"
    b"PJ9%IwY;#ABAh<7ti{h-ED9{XL|+3)aRqh{4IDwNe#I%uWBY59s43NXq2mgz?;XHbAsg8R4)?`2qUwBM0mdoXWbDBnbnL_rQOxn#"
    b"VAhl=Hz6TCosVe*eN){jF1y1X2#ft=S-tCSe&DJ!07a&8^x^X>%`Ll@oZ9nz?`-$Cl_e~nCnK@_Cha@OHz#s&J5A%$d=s>mQ_lRS"
    b"ge(VTiQ6p2q4wCIEN?uOTSwojZhsHRulW??z8D(lwTkXc(z3F|Am^iO?4<iY54kJ|Whc5w<K|y>Ab8H>#$Xm5Fmm0=TaH$>#N(47"
    b"ZVg(HA3_7K4f*tX>V&;sDOcbs<(E<vm=Z$)_S+IN7ti{H&2Yut;m%4D6+$noW!jFy!AA6jVv(2~!ZvGr(~8Q-|BQqA0IgZzrG?>P"
    b"g%0OVqnfW%Q7mmKPv%vn>CyJ?og}+*juTy;o)~)D{zY|(^2@Ga^FW@B05DbeDmYn~F>1&*?|*rr%E3BUV5?Z$=e%kpA!lq07je;e"
    b"vL|p>8sL$34I8dQsTDhq!j|>5r7a!soutI5bxkjI-To)azreukh8PCD2#%@p_0+;}ZR9Auv@uO4@vkLVY5t#rVlK|Dbz;J)s_c)|"
    b"<`dW1x{Dg-l0QLRen3Y?tGwqUIf{I$E)X=JSA8am<LbLQk*7C0vQ<4Pp&To4_^dgwFH95IzA-Q!oBYiOC}5RV&b06%bb{2h@W}K6"
    b"x!bh<V1~dBcVR>O^3wzfCj^13qxOyWoMBOxm(cx0tA{=J8V(PkXh$}+u!PsDM70Gm5LKNqDyCMOM9Oz3=}McZ<LY7W#@*K%Q~tb)"
    b"_tM4jT*o>Oooks5C*p2#1H+-&AJ<o(yRMj!6zr%=wz=)!e`~PG;Z)Gu;>}iLydJwLwA_YBm*sW>F(viIjHVgMw}|>K0nFQCGOZ(F"
    b"m~<nNT9|7lXt2utc0E?bs@;RW^&j)JHzSf?JUDhto&j&|#;3vgVf$IDsQC=B%e}39>=P!SRp4OUa5P){Q3x>H`xk%GL0^#w+~-vD"
    b"Fij7nK1b8LLexCFxksc~ee~=Fb#094JEY0|FXfpae04?;)v)4V<$De1erEkpX9&{+{pN~VF(&APFMNBELnC0EK<(8L9)9_KqjONr"
    b"aK0;@jGws-sH$a-)RNzDdmY*z2G@h(*?ay$gOFmt?%l;WJ%#v(z;$6T9~SR^Ept|TeKjXFOe&LwWdta2v+bZ~fQ789>DPmL<u(Jj"
    b"N7XBb@v`Fio|C#JqptvmT^}zqnP&G;4^(Z87M#XwXYyK`vGy)h<6e6V{}rX_$FDk`q}y{5LK>o}QEUN>O2V~OmSQo_heq#^Uf_k;"
    b"F~{Vmo*)z8SDL9w;iN2)X2`r75D3&Ph+S0j)`Jb=^p<A+!Ry6T8=_`7;R#v^x#LVlIA)3A7J|v)I^Aen)+Z=9w08nUiV#r4*(qD1"
    b"U<*5U5TOiUaROEVD{HFf`#1lRCiYJ%D)#H@Zhhh$<?WCmF;cP=#F7n%ad4<30Jc}+u0epU$CpRiy)9PuQ6!BzQREYkAn>F_XN96t"
    b"Gw%bEb;-T{tD6|&yBB9AW;pHM6YE#zIl5-!`NY<6azF<UNWc_vpSBp83nJ|0sf4I+J^hz6ZuT+T$csTC`mS;m-t7JodyOUE5*{|="
    b"Xhgl$SjHdA@#DF7F{M)6zBEANRm?vL$LvWqZ7FpH7lMrx#sy@Kll`Ro-ql<oqq;HB&`uB2ShFi?5mqCgZHt}5E1ZLZ6jjKRD#ie4"
    b"p1{=*Lr+HLcYfIQ(Ix@9J)cDyn%EpxOZ0x<F>fB>q1f_mG{W&yXz{IN(8{7q!yGz8*T9#ViTV$dSQt`i0|v!mV;)yyNm0xA&-ePk"
    b"h`MW&higl1pXmE7)Re+(xj`wH<h1~n2dbRp|6pCt?!{&}u2tsh_(JWLWpn|7NRtYiAsK@(DNV*y93IEIW3tERPXvv&;>_8ztIsfa"
    b"s(!fcn&m%H5#H4)KU`MY!C+}yM~<4_rmsWE940fvV_A)|gK#P3Dt~4l?-iI4&i7M<Ys)y4jFk5_0#baYhsceAB7++HrGak*P^F6*"
    b"<lzdr%T((63V;gpEgB85A*yQyO!cZbhkpZ{jSVLpyGtL~tB|t{x*6QH_GQ1kq_ur{W07%+WoXNH)jhJ{qph>5hIs2h*$Vl*`508x"
    b"{s}^ME~E{2B-5Ia;}8m~6rgl6vt~?Z6|HbCPgQCWH26Xb)4@4@ueP^aPjhhl^XUL(Qo)}43M5n*i4^ZgczN7Ni%#Rdh%LhIN!Uif"
    b"XQ#%CE)h7_MuMwr$L)~uqYK5<)>h?9U%t6l>!4sYEPFXr5@--O2VI}Qa0F6}SL4pYd;kZ8?--)6AQXmhanvzyU-lw}@RMmg;eAUR"
    b"pe$aKG>9uimm!Rz)x*UP!FXnyOKKw4GIAsZApyWORONSEK_*1Bd=Ao@N(O4o7ApS{06<JrO|R!FbQFTGq!)WVJ&8fYB-wKQnY**<"
    b"eGz5VVFOVoF$HjsBoG=VOqghIz#)CXVk*~fMV-+8{VErWWp2Be#84*qz|p=r+x=~X4C`=bw{o=@f#XPHUC<nKP_<rX)(q0Lp<UOG"
    b"jwghHO~YW;BlzxKC(76Z1^65L!xG^o`J`IPmTR4{1tiQzW3pD-vnv^eLp?AIvRJgE@EUoq6eLHodib)`t?A3hSji1abKpxwn#vpp"
    b"M&%r1?WoNXSLhOJc~Zghbpb!c0K8eI*sbesiQTV42(^|L{{X@W%A7e45)g@bevtEsQb(&<QbIVK<`Jz-U|lDo#Gsy0jl=wr0YCiD"
    b"3yz*C@hcF&+D!r9!i+WLWu^u*@o7$({|4q+#c&yC7@d=cC@ff^Qyu$b4^AjoJyM+ZV)?XbkpJNlgzC_jB4bSwypCF|nn~R1MX>u?"
    b"wUBd0D<QP%&L<;xt@Sskm-l%@8cQ<0ongDI_yS071@-=IBK<@z25BtRcZ-mubJC^{#$@#U!iaU##zefRu-<zHWPD4(Cu@-b8|_&5"
    b"!o&Mr#6rvyk`lVso}i&#83*5BAur4y&CbHF-dr&P&}%)dyNR<82Pm4vhyV=<S-=-LDU$RWENmPeWzr~!2oC5OM=9{K9)ZTAMcA<W"
    b"By6A%iaU}1fEsd<`X?LklWZ=r0%qC*085?(<OFQ$^3PJpi&c)Nfnp<!UY$}&$O19SH{7KHoNX#%`+_X#NQg;e*smXDv0WF5`bBI4"
    b"b+XOR74ah9QHp;sRfU<Vi&(`l!uKdBMagnCeC$dhy?J28JM=u#8OPg!@_Ve;?9r+SXL+<DiWTr7ha424NP^)2G4^Pt`x`&iB!%BF"
    b"p}nA!N!)nb(7?_(rlgaqBlXrVOa9?q66@bTm%&xNicBo8UqxeCK!MA7O1x$xDws=dG0^YTX3tWbFCpV`ddbzV>&{?{#`vD(YVESi"
    b"M!wYs*8;leF+ecyFYAQL;49ukYpA6N>DW~sV@ZHzHPss#f>H7^M0SV2^ER(5Vi+PMCpYcR7#_N2IS(%ps?9)sXV+lRTx$0g$Uw2("
    b"iy2tV|0-P}18Sx1#u8q(SK+p7Xl6VV+*KmycXXbrMU!xi)~1Zt3jO*NzsJ=+a!}Y@aJgXGbOT>MMVO}|l~TNrrF@R1Zu<uEw$>vf"
    b">`MK%vH=<wHGi6Adl#QpjQI4ZzFk1Ef#+00dn|N$++dx|0I*Fw*QZyr_C+pt`VtByah(ugUwudXS6PXU&R&l_e%IxTs2S2US+Lvc"
    b"_OCo{gLuxVLy^A=KovOUe4MUg3an93Z*kBi3MC!SiOAEX;LR>i%KHp7fKe6&ynVnNYc{02b;m0%c?y(z>m!^^YgWJRkHzgY5)zTW"
    b"S6>jR=p`cXyW!5h2bi}EyRHFGkkZ!G@bU%){x&|rikz0uql+<YMK1Z8P?(D+$vn@<MC-NF;8K8#kp$@%2b!NPvSYWN&?ZpVW%@^o"
    b"M3!#F`nxZ4sdb4wD}>CCziovl+j2erGmkTpJR;81j^?QXEf&byJS5kktG-~BiAekjvw+A_S0ImK`0v4Bf_0y!QhKt`3G3U(-*{SG"
    b"j5zKT5!QiMe-XepmPrHM_&I2-WVb3jYw`WQ5eWz#Vu_~toA)TQm{tMR%7B(zCQ`lMM2tv<Z-wh}jL1yKq#Y30bOD8~6;m3pUDPVf"
    b"&>-Vk%q~l*DMCKD1ynhG7Bq)EE<_No!HjzORHXE)rhD-g1ZKB}>6by&3L05Au}>!^1Y!5n$doqIaQ${x4`%!LN_Q*1#}|8)(c#gL"
    b"u9-A#CL-1Md?|fe?z;@6l*X20AWFQLc^KkUiC*xQe9S9JkhhTOR+jhPWHXS6m;}I<L^B)GaI=eGCXP%G{}GWd%FpX%71fRmav3IG"
    b"GMKJso>tOPV>~;z=aHb12MbN?I_ed>|M2+BbLJq)TJz>}w;oAY(%-n;qh}M#AbjW=-!%4E!g!+u_FPz}b|>ZHmI^e<w0mXLr*OKA"
    b"ED}Ql7$q`~HbL(ITQo~}I@mJbgE6aIoL%8*EC}LvW3a94x<6QoiQW%#2UozD-uns@mtWlpkph#BSAjPVR*KI1np5PF^y}I35|tt>"
    b"n;Szk5}9-~A<>*NX#D+OD{{C{0&Qf$v96ZL*88~D7;>vLu&!W{&mASk0S?nOdzeyfd};ic&VL*k<B$svDzQ_!AtDl^?T=vq7ag#z"
    b"ZU#<AcmqYXj4<mS?mlYpotmd5Z82;&0d~uy+Ia9W<~c4$<wHvnDCZjyUP=Uf%Q5|q+tr;(;Gd;?&TfeQRy0`uC70dkz&8oe#YQmJ"
    b"55j*wTpMJ=_J*s3Bz>)%?~I>vRGi{P2H3*}6lJNHL{GNyCqmu+@IKw?wX(4!L6<@Hc1m#|0`)ssR^KHCN_#w3rF<I|hQ&OAw>&~6"
    b"_q%9&F}W%4Vu##ywD{F-EJnP|R}UDHGXeFkmttb}j$b|@1;g*By?lCq1v*uyPGGV*dnmieng0~Bx}nX$uB^rXD<OYav2?S>tMnB^"
    b"YhW%S$gKH`v2Lvpk}}Oh+s>MuB2!2_N0tefeh1D9js)qKKS=EG7vtXIdn9<+BG51((NA=VrsuLV8d?w4Bov3VJ-oVuF6S%;Imh>L"
    b"JSuWLM*~SAw7-NsX}_E=g<`)mExy$U;dw(d7<$8XVScrngmfTj8g?+F<<8V=`Vd-!$x$Fw-0}lhmf1$Z`I#7?hP}EpkZ;vSp6P@F"
    b"(pC)pn-}X135OA^fdY|%5OZc^_<47a9!#@QSFqm6*6n;Sr#fNNh2{&L`ds#)CO;n`I#JDtvhBS3a6>(4`G$*``oZAbn(5T=8ta?E"
    b"R{Pd-_%R&m+nmL76S@^KuOu22V1=*n$!`GUQ<-iIotZ>C?0ZQ^s<>I7c36{-k+ilsE^FlIU}v7AorrsaXtD_|4T?1CgGdjGgKQaD"
    b"zH7Ofy}H*-2%D#z&49}+Jhp`hF2v56<vB+{0Lu`eZ(JL|z7zUzT8G9o-9;%Kr~3I)I$;bGvr1(!L_pfu8P}H)TjGu9J_QVG{+SrM"
    b">(K*sM&P+G%ED`>`#rstvouP6v2Y>Wm*J}uzu3OZV~@Ml_Np})xOwPIMZD9$9IXvyv8Xw%A^dvK@6wD4T)NN^o%7|p8?6i)#03K*"
    b"DK>P^?$+54Le|k@A1QC3N|-l@sErP`agLTeI@y$)1m_>E0COHy%cM8lx$oy6z|g`w;9bav=z{o{BJX^@A$Fb`zDur9xSPJ|P7|xC"
    b"O!HbvpGpA7bFj$qgYG_*c(e632lur}TurUt(ETWe)VJJ#@U5_llJdP#9G4xUmzz~}F+X;S;K;jSnW=3o?N9tl2szVBed~pqYF4@J"
    b"d+#)p%(mNVopxS%v3WWeNUFHY11L;JVB1xuW@Dd`s+FF^svMvSVg607`TK+{wB%{IzHSXswo1+)Q&x4qA2Le~sll06jqJX`fK~hR"
    b"m<q^-5H2GXjF9SfyVOy?3qz#@V2kfbT{E^xC86B)lfIdma85;3_UwkvcxNx+H(blTaI3ojn0VIKGGl>#49;@$Ox<oCM1W9andQ&E"
    b"DmWVMa45L(nJp^uQnV*wZzP4iS$p+QgPX%pj(@}vjKCN1S@OM$^cfh@fl~oTpWLYfThsc*L=5B%g<YMg1{9mz9H{O#Wdjt?Kd>41"
    b"#P=INETJBy&~&kW3Z{|VF5|^tQF2YwUf4u`PR;i|{(P763+R0NmVvAM_w@IRbTrnni%v0<@n)@m$EOj|;ud(07SaA=Vun45jLK3;"
    b"W)c90REK@dS{?7tGwc~@Um=DP<-n1~KI^a>TO*keZ^OUeMfMui*y{?~S8f((h*!=CG3QLNG~lHUu9a?Y@>DBa#Q(JRW)ZacB2lX*"
    b"B1@1Dq503=NR0{bR-<MRhyfk9Kd!2LZF^(DcRo5*8TbXgfNIHvP_L|_L+cSO`CU>D@K-Xq=Z)!K9ueXHwVV(CUI?H&4kj5+@}_;i"
    b"cDTCoC8)M>q#_J!G-8VU^<o4mZ%DU?ZTg5~td1TH117fzE!p6f^cm?u1?UGF6Jwi~HS?SWNc7P1O%J$K{v@r0I)EGdxhana^EJy`"
    b"|J3D-yo+@3a<dTggC$pDXh1!<N@bHHp|k*zXQD_~5(ys4cjkXtR<F4Oy`g9=+7meZW-(kg-Gf88SeWB;Z&2!J%&hf-+Fbf~-k$cf"
    b"^QleE3N?9gYdjDg?<_Up7Ht^~&{D6>*qMm-CIoxPrAsCP_Eak>xJrjwnd#Wt%3Ek86+C*XP|3xud7n5(5Dkj7ifS<5jKN(~`^rzT"
    b"Xqo4n{j3K3%X_m79921H0A{?cJ7l&s^gT12bSjE`oQO5+`3kg@J6eS7W5~vb<=2Y-B3?P#%%uR!tp*JfupBYUhW@Gxm174h8q?1D"
    b"n3z`)vre^=mkvapNBW5|Ysg}5MDXMXd2fsk)Gj=FsPP6^I{L<Kb3bv28ze-IuhMdC^4%%8Y?!lWUWK5V#8Y*NRkE}eW;h?XrHA+B"
    b"!RTOJuW1-wnX1QvV)(-aTNAZ#E{lAgVQ+bW>iVJN)5-4-{m=_=`d?WrWP~c0dK(k!aDte|@vfBfR#p=Dtbs;DNBIF9`Wlae?bqke"
    b"e|LG5{b0|7z=$bAm_JZBM?P*)aRu@XqpuF7ms%BqTah$_w7=7lJ%D@j?M+BaOxaZC$ep1|Ll~s{lJVeu=OvF29)uyf-bHrX`d{UI"
    b"smDi6r9~`N!>p?1!j(mg3Q(63%t?kuJqXLgH1Q$wx909En0yE5P->Dlz+JRMzEe~Gc-&n$Ndnna`@KPdn>NtmP?k<;w9=tp93Ney"
    b"SU~gwP2)AV#(Q71+s3i%x&HI$4dK!y-vgdqg7F(&d1%CXKVYoOQS#}M|B$#eXSL*cFiuz_MuuI@jrPr0+YK_NZpr2De8gC&Mv)2%"
    b"$13GYkt#tE_u(>*l`u$_?XR-))B*pO`&f1^DfJKc>l*;1u?Bku$ypa<qr9=nF4;rE{8uDpB-D$hM2lMunxyQ`vPI_MfMWx`o;u(y"
    b"DxS6q2G}9q6V*@+d&uO+vgJQM<X{|C(=+K!_6R#Qm7hQBzeDwL1Z0a%NPS>35JDCm5+5${eB<OxdhMjUOJN?LvU>M(4{(0hxKCSE"
    b"iw}Iqf(;l7=Hufsb4=eK81S<=705Yy)*-haWUy6m;DdTN{m}-c2cDiiBTNjFfyn0r^ItXX2s%4db@*nSVE?bpYjc~=0@ipqb2C*W"
    b"(uG?6kh17H%KkRaLAUe-DaI+Fo2I}8xHh=Mi+x8y5mj&(3PGsJoNm#%))5{7HdO_&#!+5|@6tP)OK)Uaetf+FDDnfb#B!Va4gea4"
    b"8mpL6g<9xz9B9Tb^kXg)YhCr=TFg)eD5ZgdD!ZwBx+9?5Wl<0pA>+lgg(1)zqJ}f--&i~K26Wzer7Hj2UG0*EUNk{@Pl2ydQ$!vG"
    b"$6|kAY)BgS9;x1zX=OeF-fXf$hBN+f=y3ZCeEsD-R=#|d^7f-kgjvcxXRbAhh<k(KgTG*!iyo>HH~>VWtso(d%Rh)U&9WnUATtYa"
    b"_S?5<i3F$iby{(cT?N&B#4Ja;mA?v{*vKeI^l+Q6zM<@h6?;Xry)JnQV$@X9CLw?=^Ax6ko#LeEx+UmbFumy@5XDSw#XlR;f#dUz"
    b";Rgg<7)_8bdjURY)f1!%`Nax1!Y{c(MN>n!J5iSp09Jh5=XpN7h)817yHbRJz_Opd_Y%$}*&lDJE`fg9&B|sN7)`wJjRP>{7nuQc"
    b"DsXr~Do6Xop56T7y(CG#5w%{t#?$1a#i4o`>i!=|VE=$!;%-RD{xKSB{*H&ESwf7sdS9uu|2SEGIT`4IM&x^6!2F|m%VgV=TB5F>"
    b"-@_CSHJBJ$y6fdtPDlsp@Uv>r8>}w^7*t=xgKXNn5kDT4s_bxh$N_@6@Q{5Kqc%)pv#a?wv7hON>%kePDzq45t9D_ng`MOgZq)U~"
    b"?SC}ZY?^mW-TK?viLtsZ!+Y#2AU@0*+Mv2c$rR8pDI=`4h5Oj=0uE9`a@I=@1Bmd9C4@FaBtC1teB%v?=64bM!XpVO0<iOV9#Nkq"
    b"VFd$|g+spHMljj2-3oin9Zhnnz5GnR@2?%&!zi`>E^OELkqr5$q8@tqJ#^NF8>r(x#0x%q^%4I!Q<<@yT|qM(8e`6s?b8(_o$~$Q"
    b"%s&0z(AtG-DoC6@Nqcj{*OIPl*0Fpg@tOX;!_MA|dxKYVgHrASy!eMbNkvXG8NcERM=egRD(6FKLoBxpV^iJZ0&vnK=}Fu5$R2!_"
    b"2`4;i(?uyFZ4f_9Cxz3==t^FaoXGzFBpy?rzI^21>U<xMS+5AW*#u@)bH=+0&Y`l^ZfkEAfL7QK^BVAZ!ITG;M$^0MGGlMR9`nBZ"
    b"Rj3`^uj)N|+};#Ru7RoN=(V{_LVl-|6%UN4qLbC=s8S{(-X^Rb6JXWg)tTl|kA|}eTqy}K-sgXGw40DXiNan!lOK0TsihzY#+L#^"
    b"Kt*_|5&b*JQR;pum$f?c+CB#Q#XuhP#@h6jcSaay`2A(@?SDd`9KH|$^ql4s^ASl^YtZ1yD9qKwv<AzsZWXLnCyL!q3?Pue1NAm&"
    b"6jm2$(hPf|eoN=BHX)#PrQ3EPoj?jHEDV19>I*=>rv!Zwsb(UrPmNPEon}_z?(SYs($gdH7Ugx985efYP1tyEv_)@mc1Ao<qNvvN"
    b"*Vby*1b%0>K_NTljm7dG_Q7Lx9uWS!|0^lPCSBK39YJ@52G3(eX>i&CrRZ@_R^i6_#cQJI)1LdZp+|Bktsn`Qg1ZfHSeIUjIZgq*"
    b"7rR94#1xddG%FbOV)+3#L0f}}Z37ZJiZ&TatG49HU+AgiIs!XBe?~Kq;kr$=#>Lu$t<>61C{u?R=8Ryry+WOV8OCiyEr-8xk$;&1"
    b"W<);<e^M-ivIWf`Bc4=NT;uva@cInnouS?@ren9{eFlmkH^k}vk?|GApgaw_{44!3HgjE#m%((Himak-63%pHO_d3)j<^$l9LZ8@"
    b"<EoS*u%e0!z+@+$zOY36q&H}UB-89l#PR@z*IyvHepu$Y*|GI92eO8dC4j`wp3uEn;kfVItt4t`AR`l&aChr5W>??=QBjb7q%G#`"
    b"d#tYA|G5NzmO-m@(q#S#Ms{mgf~yFQup{Nmp&-vRWV}U6*?eaGD}PEfs+XQh?zx+xrB&g`@%_$aVNu&9J!9kzE7g1HNoSyb3G)G~"
    b"{*j#{0hc{CtK0}1;$x7;SF~<?=ZL0z*|n&BINfLvI(!Y6Q@vXdQG&QSDZ(Wz-|h2`TkdIC*@Tc(>RdYL`v@gmsgM?;m1wt=0tGnT"
    b"AJ+Yv?1ONCOgNs)nu)3f%3C;_lk|nF^N1TZLfJaw5P0LX)ud>*aw^YhA5T5GhU7mXxIcpJ@<yV~GF)s2r1iAg+CffOnEfQP9;BQ$"
    b"&6;=*Q$#5Vl=Xt)dS@H2bPBSEyNcF?*6)N5iVK;UKn-?aoSg}b{IL!9ZMlO+qJ6=Iu}ee)Dt|zC*&@Y5=XKcPm)9(X5?5&x2ClB3"
    b"H?)*A45jCmh_&qW$;sJrY%H@lR-b-2=>aC?u5=_*zNO!?W3}7>mvm$YNerGD>Xui(;Z1Y1t_^x+JrF;gjpC!5k|e4Nu=!+iTgV-l"
    b"0>b2Mm>W@UkAnf=h4#LTJ$Gl;ZU(M$_4N5+Us{Gl@{F5UH`fnL=d^5vh_}H1>m4_%K7EUt2T$tD*aTx&o7Ge4f-UaZmd`wIAEBfk"
    b"uTLG|77{591A3KkOj!^+n8TL8H_S5kyCjTS_UHttJ)lM1z|7SO=w1I-Sch=CH)ZKp^ChY{mgRzc)&QUS8;X*G4^80ZZ~h&=HI%oe"
    b"US(_JZ-FRYqTvRUh&ds7P@n~dilbdw*-6&GPe!7FEFCFdq`8a<&ClRB-}fPvNN=<|aI^Tq%%bsZ=Btd_Zs{JvxdjfvWPC@usU!Pq"
    b"KZ~bXmZlzC72yyOSN2Un?Cd8lM7x*h9k;69;;fF$Ryy#j7#5<X-Fhyps-fo4opOF2?V=lM5oO0p6_9J8_)dYmm0Q|UovAvwSvua7"
    b"+@IBx!LnB}8~3u9t1Th(95sgQ6zY0+g%yYBdi`GF@o^N;FhXOoX#Uql4=Op-73*RPc5NhE@2(YQ5aF7XZUBAh!{`zYJDeK9>^Od9"
    b"8fJMbuOgQ^!<Qom)WgUh);p`kT<-|HmdMMF__CS%J{jj`t#!K<TI05>Ccmv~3k-Sf>ohpymN@D|UUr$v6aq}wm#~@kW++mP^2H1W"
    b"Zk5z{2xg6!8#f}BWPg!UaF`)#2-f9}cj%lV$`*)fks9324|nVkRiJ_rrbBztMP6?G!sQgQ|4uN$`qx+BI0q!A%}sKek5?bLY(mMF"
    b"h+p<V>qoBYCjI%WWJn%0HArg}iDv?G79~=!Z+SADa#iBo>L{;BvedJ|Sb~hT%J1fu-gvoyy%3g7z8?4{dWaLI)0VmWOqoDiQTa!L"
    b"R~|B#^<s)mI6jUwg+B4Lbb#g<W{3SDSD@*!ru%ByEfz<95*q}v@;Tw-3@IfkWva?$1Sqq{F@?A6jL*S;JvPrKAF3GSnk<rcS1Fje"
    b"-QMrNtypR{70%9BrlU=n@3G>3qxSF7x(|@M!b3$)!qW|cT^J$gk%faak*G|&Rf_SeI*UkXHr50Sts~0@Y5re!EC~N7X+sLx$b!JP"
    b"<C-uHHV$ZJWw-BdRa;P>wA9ih8#A>EWm+}gG`PL_RM(QSD;Wx(^vudF<!@=}gJT(d0@zY7;<*<pxIu%e%+PN3hNyQ7r8Qe0W$--$"
    b";(i?kia4H`&~UwZ+f?Tf#hNiX;*B1~H5}LBjmG8SW{z+-vAKT%sYIbu_8;xvm-lp<Q0ZL}>cEJVjrN=xgtIo7fskAy_cJZBNhP5I"
    b"2YI*{h-o8_UARS~D6v_viT46*C(qJWe4H)bhVCK6X!65ubyLSym!s_of@LwX%~TXK6$R8xMtmoyG-)svq!5{$AZTTP>iy>UWxpm5"
    b"XPYo2chC7ZI3L)_2rA@S7er{VpiKS6P1huXlR)d9)X{X`QP<80QAEL9SG2R{rs}2AB<SB!qeezFtEuh^`CZ32aLk`OD2{edSHTDN"
    b"&1f#)CgFrYvlw^~ATBqL?H3HS+$mdNs#IXuso1$ELuCv)N*Zh5rxaD+u_=^C+2e{XdqV$xmT9v{hAyI5#o?bKbL-bY*69<>X)^4i"
    b"veK?X?6?5QT{+I%lt2)n@dGNEK1th{l?(fh(e>p>kIMY3>^7x)+wlIdDv?ZYBo2<*Ia4IA*+pLN$6em2X#02FXQ9Y=?mldbs^rW<"
    b"m7s-zq4Pdhf{9eVnIoS|rUkik37`)Yt01&re$EU4I7-<fwLVN`qw-RIhM9?vU<J!8PJ3pJ3%&JU)8YpG95C}Hx%Ms{>&EQE$OW*L"
    b"H4>R}S&R3vMqGHy2P0)pZV*xL{bOlu%9IA_TEl^M3jd-5LELN7gu3a4S?($<aK9pp0*KEN95O9!TQ?-!Gang5Io`)%ce~mY^%4B|"
    b"+)<Ls=$QbQ@DeO?rjrdG@V)O-^s-t}j}ycS;iSJdsN~RVpFwQ9{I$C%;J1Ml@NY7{l1{yh&B@;<+C2b1rU9gqAvBULu`L~mO)|QD"
    b"#xq`8!${q4G1J>W#RfFxKNXK5A2P-#0*Pk5swzN>PqKc6LoPG}lI){sMld{A8qxzSwe;;kRp#&Mw!0ZOM@|vDcTNANN}bfYtB;!G"
    b"xvu7LufkVW`ACtlOjfQ>6I3|to>r<xaN?UZe!6~D*JF$+FioHbXpB|RmZKSGl~5CLq*e$n;y)N^u3Q>L-xrAU7hC~ol>jZu&sIT3"
    b"wsdb|P=AD6Pr2mzzqpjwCW!kv6_)9cze}QnB}T!)+LeM^8@Cx7vFOelC@VVn1iHWy^!5kgp(@K5jJ%ugN8w1SI(y%$l74jWZ=hKq"
    b"frip2U4<*V-eVc<Zu!pl@6PZRr;-e*68AY&XGWGa8*=9?Ab-@(=iOo9X^Gi>mus`}MdwqyV&CTvq?D0d8$-y~LF5Ve77yMiN|lO3"
    b"pT6c*d7~Dj32ux3Xv_5nn^q|c_-f6vOWd%a?CM3OfYePqA&5MGfQ4i=jtrDh9%P3%SZgLiZ7R|dEz&aHy3e`HIJF6aeOIEjOMf2h"
    b"H-HkKweu!Tmhf9cWz1zjm|~eti#fwW>wx6qH_k^g@$xpS6TWt}!dp+|zHX}^8yrAEY1}2Wl#{;96|-wPQpzW9WMrJ>C!D(qDxTbC"
    b"P9pxdgNf0z4q7Un2f^#sg(vhu0&rVjkv2T_sb0O?CF{bq<Y*FDK5p(7BppQEv#NEdi#?j~DAhSjY=rp;KboKIFB~i4WP!+e@jMLK"
    b"qB;RqQgdETNG_&(L)ohZ%8Q&W=e@TF;oYE76lmHG!`D0ND_Xc-h_4kggP`mfd52T9h2e=BznN0H=WRuj!^rD2%nWl;_cl)v=3oU("
    b"T78j$I<q>y@b5sWhS$pUk9yr{OCSEF!wHoo#b7Bq#FfgX3nWkEI=R&ycg#bDfLelETj*mZ46}I!q-AJO^-j_@jdNFdGY{j<i^;R8"
    b"!Kp%LnA+i+TbH%66<jw0scB&d_U-2mW2BB-$%CrL8fam?sM;;yV7rPDZqs2?de(yWJd}2dmlI$k;?Zp+c#adyUJ1q#z-<0!G2im9"
    b"9Ei#0TqBIq$EnTm2cndl%&Lu}>p4-nrFe7rTiNJ0EPs$3pPg&vmy@!DLw0G%bTD{MFq!n1uyWbbbLYF3g|E<E@N`d&kMdb<0}{T0"
    b"f+<Bj<n9E4a2c+}ZktxG&!<ZMqZ-p;RgDQ3F1@gV>N)<sh{*UR9ZE9|Yt&-QdzoFQ(4qv3E!0|CvOTnqr;`;;iM%{rZaDGaBI_Q|"
    b"U}&;}c7Fg?WFt)SJln2`@Cd@E3qY#5H#0dD?uVRTTAISNnrxVV^BbMUFL1NI(Pxwp$Ik=Yg3Y~5isuXN;9&3Ev9W*pwTL=?sN~%5"
    b"^_?6PA>;lnyIWcoh@;7>pxMu)54?YDyW>Zf+=X{atBTR#m2uW-IjTtZ4~jt^_uhNGOlv{Du0u7G-8rct=bU76XfI?L^~F}vN)^4i"
    b"fxX%_R|l6WEvY)f_2yOeo#q`1!&%M6Ww(vfB>!qDeN6Zn^y|jj+pbBy-caJBx|nLiFv~u#_n)VzAj$;nZqHZ%a^mlznuF;lvg~e<"
    b"2<06hrD~|eX*eN-ha|>&hu^7J^G${E{`rj!9?)a)%yOphYKd@CU=>cW+@#faSrgubo(cYssZhp!y>L|JLeNUWVO+9Viw>Kg55F(I"
    b"kBmrtiXXNOniZ3>-l>>bXzGzyby**6Me{r#R=LmwE9esC0hjy6qxZ1Q^<U5lZwP%h?R=h3K!*&q??B=(3V*%5FO|NlU(FnXlo|Jq"
    b"8l@bQmvbmhjh6QIXen|+(+dJV6az;=)Lt9!_%>B^n7sVFplWde9&Xe&$v<-m+S^aZMsD}F`PNzF(s^$Dk;4TFM!6||Ul=Y4J^4?R"
    b"2}iHyqp{3mXf&mREWoF|e-$Y>JiHLw-Dlr3M*_D8>vSAHXM8&8*{+!H;)vijKea8KQ&Ksaa*9<CeW6!;KLF)=>>;h7(Ghx1d3m8n"
    b"Kpt35AvUYy(C9)Vpg5$#<^dw=VP&seT;>g65E89df~r2A4y2@LM5<dV`RamD(Ui3GN@6zVw(#Df@E+m52z|G7X{Nnui5rO7%|!-9"
    b"B|s<wL;}Z$1CTvUL6n=;*mZa642LEauRhL|ZP3FJ2PDlehk6CZ^VPy>P5VwKTre#j7y8D>E*w<Ye%+K(9`xAm*gTtWixQK<C`pG_"
    b"{i1qI4fXC{NYPvNtk#As9!1<Ig`0p+vzkn9XVwgRpo>)MFGKFH_r@=!&d&o73x4s^rLh8?-n?AV&M{wWjpZc_%G-o^?$~L5#mQ!;"
    b"&G^F6eHBc_>eDlp{-&16+b!;M55~X!`S{<fOI=mW;&qZrkXDahB-usw_wS{7=I(!qvD9yMy$G*JM8;#+X~cq0Qg`Ax7>`&Blb?1L"
    b"pRRM^R$(l)2JIN||9n%etHtoBa-#k>-3KN_bhxhgdqS}<`C?(AAH3WJ@Cmh!_a+)gTokSj_Ot0%=6p!k6emg+fSWx*EA`JS20I4y"
    b"KcNr`9*@DRLQk$HEPtsyAS-RzLR=&-p$cW<)ZU7cBWGc`45#~GpEpUOq5CX&47bh;0H(AOa?Tq!q5;&@A-Ehp>V&2Qh0UOeG6LsE"
    b"xN%w+N#Ykn9F@f7v6m3dj%FiqFF{?4L7pi)aE_AOV{SCQ@zd#knDWoNHu-LqBRFYbZvnCJuapGLzzQC)pI<S#^DO9&myMB5H<Jc("
    b"5ugn<&Lv!~penoV!&<#U2})8qOsq*hk+IHJaH?p=X6~F9BCJ&2;U3tSKU^3!6K<`3rTZg~)om)iYr^@t1MU7!PqUW~1d#j2X5&pE"
    b"h1>PQYK1Swe7~(|_Zp};=>;@t#Z=D*+G+J(>vYOd%nW0u9if6Eshz-N8alH^M<Ce_g<iod?!{P(<liKO&zm>~`^Sv(HA=AOadG9n"
    b"3RMbDQ;07b5R=5A7T)Ppy?ST5CG|_6z0fc$%SC9hBmL1HZ=&NNj*5U9Cw3U^B;TaesQEHF<qpwj7u-YAyua^34c+3W%8tvwjbg-A"
    b"iNmFfh=DaWw(YxomgevpZjMqFnm&Rloe-Zw-b~O_6d-NNI5s(bB$G?nG1o%6hJYIdHJ1R7H2$BOQ7zd=Z5TpklY`;;*WaNc7u&Je"
    b"CmP6!Rvk)s{ky>Cj^P;f;g-5#ix3`0bd1BDXqT0TJc$Q`$I=TnwY|5SmV(~3wIp`QMo@gge=lZX(>p+aa3G_S`u#n@dH>I66aWc~"
    b"_SaIIS|#4gz7#v=e8zXiqKoU}yFoVbL=2#Vi+TZx%~Ix`kS?LI-nG=xdK5I5ZOA%Qz+=4(<tJ(BCdy4EBBjkbrLah^A^+fbvEP~("
    b"D8HiYq7fdu=rb=keX0FJGQHoTfetf&xA#i>RzqAM6*2a?&s<;%42b>2-StZcckfq`+Qo++Tioq$GE^Vzg8aP!EL~rkUZmsq1<?v}"
    b"Rr&4yOC|y?B|X+<UDel1LmEJWaWz7?=v%1vtqm1cn1iiMv7W`WdY3$wNeHjSs(^5~;dZ$pbHrHaW@)=mDYkh?!J<85QVWr~WBXLn"
    b"QY;J~vdY7N84ifM=M5b)c5m8lDDnYEO+TOayal){>~)x@tBeV`13wE&E#BWy?5?~2H6xPg>;w~)?PfN<=G2g<`+xHlDrNW5H+KSR"
    b"j_-S1UrA2%E1Di9M+9hx#e>kKEv7`Sz`)+$rJ&zUFyo#ml+-w!G7{?<fjJfKiTH+HZwVmoWDUb4=!eSoJ{^k<5kN^=vP+-|U)TcF"
    b"HGdNL7{3ZZ?NC3U3!*xbFE?n({aYFg%`C8GfcZx6h2nRtKzT?C5lzG+b&2OStznYn17<m}0WhZO;Wgh5p*OZwIlW(mAf|c;Hm`28"
    b"qhR@84(rzt*d?%irF`sV5QbMUuJz*x6nPCcLe*5;B`?>O_O%Q|J*wRYxR?#sF8-OOQ31@)56i7=yWpVSdp4m8IYyw-auI^yPkkCT"
    b"cU=}kUd4Hvj@Sj1ME3bc5qOjTr6>c<)?aKg2lH*~OR`COE-#_nxhvG8pupUsBC^M-D&?L#RfK6)%v)colk{(<m{ZC=RY-dO3LpK1"
    b"z)n9;BwSQH4s+P2WGTdi$r-!@-L4LcL!h1E^5Fa#w(qQFw3F9!sl?!A7H&|UxJMr%0fL!icsr1peYXGq&A@%J-GqeA-X3O?-6}tw"
    b"KB$XAUrD>dQb%YUC<aHINQ)W0ziXrhensK5rDB9ngzoeo@NSmWhMUj_|6ZfWS=Vvuf>$N%!opgDe=fGV(H?e$@)_M6ySh`!d8u*%"
    b"tg|EtO_JKh|NSqp2;C7TtQGd7b`2sxH*a=Wluiocq_}1tOLzZXwn~-keX8bv!+57^qx10F^BQ%uSqwKBdNHWYuV1Piq4nnZ%*gp6"
    b"Wbq06SNJYzt-pIJ&R><PEN)|jU4F%{S|hAt0^RDy*?pkJ4sXNn_tbm+Ha(a3MF3an6033=MYHK52&GKGo@tSBgvMN*h=gmNiy<Z)"
    b"1e{|xJ7b4qGO%I=#kAJuB|J+h!HUx*3EB$fD6k4hWB^oa+;LP}`x$eb!y{8iYu=*@d|c?y8j~qitx&b+yq@7|S!nrKG*aJa>%rrC"
    b"uKVy#smaM5yt!ry!yJKBTqy~6!6kQ-JfI+Fg*=rN6s8yWO#%5Zmh+Tr3c#1CcfG-DcKBKs#Q{#!NtPn3`#&)|U}ox|Fw2SVDQ%-U"
    b"`xQzR5GEfKLO8V(misHOVy%Jv0N<ZCJtzfF^c<}lHv+We;MWrxMOW@o8bI4UMnP5<(G_oJdcvDs<s&`+>MdezL-^s4wd}x>jPE4K"
    b";B!z859+l+<<n2e#bWrbBz?5BZQFWs4l89U6lw~?RZ9T`ZCFIlQM@$zy+_1>dD1SGGo*LNq6H8(DfQOW0nGC6^(@<4-yx@6I_udY"
    b"y?ey4Y!g+-Uau3y;!@cqjT#<9Q7vbsMhX$newWPK`d2|C#QiZ<&c0-oyKl5!v#ITljby9fh9yb{-iIkdE7qR_faW(7S+OyO_!lP*"
    b"iCMWkZd$vX+GkzG6HSb5D`l}U>pJ31*avq`G4Y^DlJw?hw$%__=U<p2y+K%#$-U;sS}i7rqIqUl(h{zXwS))PDYlzhn>WC>ElUPp"
    b"OQueN^&+sX(q-U?HzrG&ssV`y#KkrHBD;KtBSG&ef6|RL(WxeDttcWSLYakzg#yVIH%A+TXlRt{7$~;#Kl8RcqcA3su%rPSlGK<d"
    b"36O=PZ^M`v`Pep>BePGYMny6IC#di{qO%{i7#ld2FNHY<?9(XfXd!9L*^6y6#Z3O5-dJsx{GEO3lxD<T35#%+QFqU<M(98lM<`eL"
    b"1BSRxM>Z!6`z-DLtfRs1R6C8Hu^P^(dKIxMB!Gdly18uXXR;J|0aTy-MvYhXvGHXkB}hP>8i<(+XJgq|(aTIQCnvOrYmPMAlKI`2"
    b"+Ep(@s2_%^<)t2r=vYSYJN^>hSP$4Voc4ID%01+(bgiP~BFTNC0$#WDT}(fF1pXe?`Pel@wuw*Q^rGaG^uc4jGR+07P$XWs!Vb=R"
    b"J_F7dqMT7S@gXZ5_Sr}|(O-6c=J+%(ewGj^^kqV+G<P$4Ft!3OMZY88RPkqP)8Kj|H>wA!D!aZR3r&%0TU-^!I3?9&^xKkioqt_-"
    b"C9evO_7+IfS~4IsWna8+bR)5j7O52n6yM^^Ag->{*Dj#yd5qyQtW_LkkhaauOlAmB>FH}8y4zA3VCiI{hQb2k5^wwgXEhleTptf!"
    b"(KWnt<2c}<;h9RiJP=U{m5Cn|-bW1QUT=ZHz{T7e-1o665^_JSel8syRnSc&1oClIOhN_<)u5RWVB8;rKzs4Nun(Wkm>%5J0haQ%"
    b"v4SJ9G1f#kS>G*)FdW|kg?>m?v@m4rgGM9-==POFt<(}f34C$d!e8xz8RsGGy^Wo74}{@erF>(vRo<FPpSZCzI1u=@4*tjO4RL=I"
    b"9VN9^se^@)DMKgZrL!lYe1Y9pshZL@6WU&J;M!V0D%&`nRpu9&Dz&c<)J?Bafd4m2g{$l3sBU2K**1oVtT>O%H*MiTQ?nsrgL9!c"
    b"dR5=<?uAkysuFx0K%_7D8%*b!MfJ?nKy<R+cUKl4gD%OOBflj-z8rsG)njuj`J^txj!hln7^T&~&j3G*yD>leSAs2Gx!0Hk1?5T^"
    b"xsV$6CqHqv&Ge)D{vrsE7hcqdFj(2rqBtXm+MWq-2@C-wh}K>&mraCcDRyOF>$zMcBkpdC5u)ZS(Fr2+WdckKxI#9)HBP3rI8goI"
    b"oH-kn^Rd+9BB4^4edlneraPZrvD^TKIk*jzs18hO*W4@|saG`4BA*&%!d%od!b$R=nR-(~;a2EypuMW=MGi8PedJ{W4V%sm^Ih<d"
    b"z+B&!ii+X9KK{%7<Ncjf9QzTy2Oz_Ae*;THdEgQeX93cvao~9jNKDNnb#BfI`m`(RrJu1U?x6Y34{H25Bgfg$v);2Btpza?Nf(~W"
    b"Q^L#*wb?hw4UB)_M7V>W4sTFo+SY@a`F^jI9HJC!6ZKZ-z?6|%_g|WX=k}PN6NT{hm5PjUQNxWw5=?@4T|=br!npcP`S!8lYbEmo"
    b"WO}h_d;*kBSTPzYr5xM_ZC4!E;9^Rq_1R^#Ew`WwK=al4+;tQMj9-&8|2_d#Sy%NhT`DIzEbfx^D&_Uuxf-FW!Klt*sKz?Eiwd7?"
    b"@Hf6V4*Pi}5X1?YBK6EH)~qq!P?*Sj3Xfb=RlIp5d4cc0v!vE-1|>n0X=*c}idvjO^%j(AO}vNFQ2^#edYr@>T_dnm9O2!g{41q>"
    b"-*%0L3Dnw$be6q?2i*c25KEv?$+i(rILZf%WrYn4Rx8b8lJ9v&zCc)TXrg)HMHk(%!q*yIuQ;YuONYo7K}<=HU$WkUq{_5SzN~KC"
    b"LObHb@<Y`WESR}g5MeEv%C}XZ{G`S!Nd59F`uoP*uLBen0YnwnC#!2Q!wfY%6@FPsM)DVJ%F_qof6C7*FgG%z;9!L5x>qd?HlP-C"
    b"a)xF*k|-P>LNdYI2+rL&o{=VndFCOC+*1l)-!N}mtd~oYP7wV&0GSX|*Zb5XcT?yV4oaj&W1lUPp6+p*?&$1?{s-34Jzi7^1!8&p"
    b"ZdvyT(YJ%Gd3ZVD?)sFeWk$;mMnoJt?(#ycwMyL=iiU1ipRF@Dv;0G$_*8vKy4)X-EIUEX^=^c6I`EG?B&P{tbELfo6&$BrN2;E0"
    b"j<#q9S-Xc~B9nfIE5UJKEP432(-1&EdKzGNbIrf*(`yXs86)>Ncg&oR`BF5Fee1Gx=rWJ~a`RvF$h0yxO4=s^blOOH(|h8)&DFG!"
    b"AxNe>rmnFnNMPtO94ph;v<3Yvu~L(P@K!$4S`UR=<H1TL9q!ntONM#}>@+f*uN~^4C;%$y=)Yf(z|@~c?<2Rwv4*o;Pkq-G8*N1J"
    b"Q3b)wVR^~N&_bZpKgInoIwpfA>w;rV^It6`Z#Nnx)HU#D#oF?pXRNq2mxaeMihF&AfA?2JldZaqc=eRj_vC1wB#GcZ0nxVoM#=_$"
    b"e5#(I62|%KUzOMc0a4U%W*HLmt3(HRsrV(LBv@90sX91A#WRt_ib4<-rujO}COyzLtk(T2TM3liqx3J#p5viJk)0bIeD@ruVSxCk"
    b"gr!)B32SEYiZ;rN$vI$R0%qqdzv^$!hVJM;EWcof%(HY|P6}sI@XfCiK?XxIl|sSDX&q}N&scZtpJBA?Lc{4Jw^(7_V`Sf^hZ4#9"
    b"mUe$oBfgr69OaT<!dnIJNl#!<ZTLDo?P1V`-KVqJ5<$_dSy?eI%?ZhKM_$jr-;kNKc39HV{*74f+t>TIEE$3eV4{m0euHJmeGMkn"
    b"os<`U2Hw_VeoagN@bZpBDNxo^>Z=;^ggT%sD%v{)B><iW8Sp6w{fH@ic{Eut#c24SWa5Mde4Km49h8O$O|Vuvo=P5J=h?{UUtCMo"
    b"_4iEoYLb2b3jxbURnYPI7kte5F0UbM==Y3mFEMW}*iiPckLKY}Wk0V_!0$R<0{_r5fP4Zsc(3v{n%tg7-J-)*7)SzzNv(A^@v5=1"
    b"fv@z`Vu#J0_X253boWx)l^{kaVRbhJw=p@(qlJ@yRK1#AQ;e|IcSVZR;;Og$PAXY1o6g%;cW)DI!){NgbDkxR)PMr4oYx&T5_niI"
    b"T#t$cOm~#c8FY}2TSlN#P}9mes^<LA3ch3U3yt*T#_G};_yYB|;bEoh7@nt$<gre>N)$vnw1B2@byKu+&?*izdxOReCBDPC;gjB?"
    b"6{;TZ@!&mH5A~XUM&9_IJZ?@5b)IC%QL`fbat-l=Ms3lfJEJyOe)lwHQ&M}Nm$vYw@D>B?+Ujw3Ot5^fKi$3HnhCHhmcCAa=uq^o"
    b"01u-9ITz3@zfY47PT(A6hhF?jNVcLOXn`}c%9YG?WdZmvNj6|SG=Q&K*U{d|+TNGa`8}OLk)O1CI}~Y2ue&Nrb(7L^**lH7Ewa}F"
    b"!*HJidss3ZQLBlCI;U3UNp;$INguN|2F5a^Jqm|>jYwsqXwSzk_u(Dtn%?*b0xeiZL_h1~zfq*BoqLE_LCKB7Xrt&o&cD1~-7xT$"
    b"Ob1M$aT}Twk?=p!KSvXjX;DiRaeutla&1Oxtmx7YS;Af>3J=R#W=-A`8e^D{XMBhi%fOay^XY2^!5lt&{X3_D`B1POv+-Wd<_2kx"
    b"UdSM5KZ7W?M`kpPG~y+E6YGrX;*4B28uF~HFd6&XPL~oA*w{?FQG>W%wUKa%dyR%P$~a0}66YXV*^ipMLS_8q-(SCVn_?r-t#rmz"
    b"^Eyc^UStIaw=r6)_@&c84evQdk@7pBgqUgM6uxi`@xlImFY&ald$_aQAD0rUiMdyWTUVzw6)IXoBzpn!hOHK@+ofdNB#Mi@?=xo&"
    b"#51CLDH1T%@t*ny`HsV9PWi0ulvLJ<$eUt<kxs;V7jR`vxg(oM;R@0R8>8<p{{XX7{VH8p;u3lFM0faA(RSc$cwewBZEh@Wv77&+"
    b"=KD{LQ}CKM!nI(`rWw9&8R}HM6$2wq5<bN`jw0&-wFj;x9MB-^1J&K=6=!<oqfh0m9e4w=X2z}$OdI`Hfe>mZsF0Vpqgttv-@<o="
    b"#=BVOL;VSrYENH5rjU05-8X@o`;w}Jid2{Qw#DXXOKmzqsV+1Mu*BA+Dv@Z_UMp&(CZy_F)S@y*R`;D~VZmn(XZ&2afGO^53Q|OU"
    b"(?;Pn3QV3p-3#d4_(|-RwgBS2-1jYcx<K+)AZ==Oe>cbih99wMA~g{X6WX2_!OXjkPhZRb`aP@<XV&dUp)t(6QhdwzsYi12xj9@n"
    b")!@&?aWP`j$p@S%Z=g&~e{kbe`?_e^E(j|O2E?22RxoO%ey5>P=VjI0<&@a46OxNs=%~zCi2Xac+;K;C5bacu#|FSsB7`W@V8nV`"
    b"9XaKHOTi1j5H@nB$k&~jMDsAqm<-+UFTJNO=XN=JoD7S-VH+;S3NBKYx^}RaO$5Ap#7Uga5y`PyrBk&u5~%j7`Hvk<`nF!m3-t~x"
    b"XNbx|76jj(U||H(>4-tBMupuyC!bswv@YDOl;8$7WsDoE(C@z;I`ETPVXMQo0DscA)!{_Xh}s=R(FuQggtgbTOr42p)e#xmswXRn"
    b"*#p^tt7}j_&Dt7!sAt%+eUtT5EBUue{1Y@%^UJw=ghQNjo-|sQgK0Rqs>Zu9UkJ(p;a2ivg!oHMrd;!z;SlhWIToSSb7cIl`D|Dw"
    b"MsBnWd|u7@ci<YDyZT;Vz;OYTzdn$xyZes7nCcDB2$-@K;<}vmUpjR$v??CHgwhT(k;^GuXB!1Y1L9VHSW8mH8^K=<mPPSI`>>gx"
    b"{o;6xthX%Ky%I);SMh-92m#4CLl0M>O09=5Tz&05Iru=-G$$~mj^ARjU(>?GF*Ns;;Xma&28kUO;u@?iT-WG0nENW_uM2-vL-cs8"
    b"<1A-BC{5F7ypz4j25%_o2^WbGEyd?w`q>4xwpX)@Cm*;`XtK%!sn5*J@I81d+dfDEsC$q|hXJNiK&BX$I1TAf=={_x|8GyCWVQ+p"
    b"^qC>JASCj*LkIT;!q2BqK?2z|$EzH2hzU#{TZKxM<YK>R6ucO^5sD>L7m?5mDV=shr{4bF)t*?x?RL9&OyvgVv^BQER7SJOOD6z{"
    b"3<g_qIorua8RQK3xKf8EQReVHKX7sC*Te3FhX!n1V+qChBuqT$<>!hkvoO9xlK|@_p|Q_XV%%4T|B;~_A0TF9<wmVtF*=uL?#@H2"
    b"WzZ&`F4lkykw5Cze3M8IjUc;x<DcYdGkrHfq4Z((*S?xy%KV$v^~}HpBRRP%l1q@-nM#7W39Ab{$Ta0<B(m#Wn0RnOj0!R0r((^J"
    b";7pFTcaLl4=aVKsoW&U;R8@l(9$LvfWXI-hQ_cm5WW7sjF}O!;x}0b*i~{_IO8n!M(sJ*zrapD*k|Www*bT1XNh8cVOo5CnR3_GC"
    b"@Bw*l97fE~rxUaVMu)}sNLuhy#oPry*4>=Q)>bXtH6=<1YR^P%U3;n;#a@_&0N!biVS6b@`}{!WFaM4Z16RGa4wHQ1SbOu7yPOPq"
    b"2k3A@6?pxRnLAqM4|BQ&2r$(3lI1BH6PY&r8f%X4WE=(>=5nAx+pup(F<jcgpo8zazjZuIrTn#+Ygi*DgKgc+u{8vf%x_1A{9Df4"
    b"8Wz>bYYw|b97k$iz?k#6Z+0?{*5$L1U1xrZhJPU>#tD9cou8g15decfpl~<J`Rb(9e@ilX?pqzSkVa9+ow_B??R|LPeqOe1gh$f|"
    b"Uk)`>aCM3a7~F@-AaRn2Ur#L^&*h^8gq+5Ve^FV%z2WMyU;tF0w=M4^TQ^ncb@Pj&kfJ$bPOFO(kKSIcHo`G)^dH1xP+e&kx*V%>"
    b"dLTa+FEYp&rg$-3{T{T0@<WKR>J*H<pxpqHZd2<C^doIMbJZSJxxy<A$IaX3b(?1<4Xclt=nQT|ew=Ubx<FoKx0K(m2SU%)#rkP("
    b"Vl^e!-TrPY@X2!(el$6;Pn11tuXHNh*1d~BavUF4kh}Q+dxZO5<i5*}tP}mlzVTuSbiw*wU&24ALs6{YJL9HTCb0}`VCKM;48Hio"
    b"AoZK7n0Jf5P+ClXwd*!qV@;)eiilOr3;KbM^?prx1FeC2BbMRQn2{^m9BLms)RI;0(`p3imk1|R%MdIhljrQeCE~CLLx(_~5+hAA"
    b"uDX?QYd4DS4@sWn0?IqJ!2qp-Y5qAr6Q8B6Jy8pZD0GO^9PlSIRIvDa8{da(ErwW4yAxXCiRQ^2!kW!!t82m$B!#hj0*yqHm)wq$"
    b"(9?>5e+SKEy**-vy|I1z{)URg@Fs;cmb-Wmjw-lydEMW{jXLnL=#%=kX;~hIM)5le3k4Fnf*aRAFwBo#<pI`drR|<&9%_t#^gH0`"
    b"J8NW-uPHvHQm~>@V5zp*F>6UfCCa&s!)isq=;r9Rp?nOVi&N=GfNsSm6(D7iCB-8jFIGJ|a;pTYIqe?1lUpXrw*tD5y1Qo|ubQD_"
    b"bxm+)%HjIy3$9@x&)(t|Z;LT^zS?5&QRQu{e&QWsHTQmh2H<Lx*0EQslF6bo!r)T?Q=ypTiQ#Nqd4$tP+pP^9zfGTvvX_GYTxk1y"
    b"<eR7oqAT{9=0Fj}sp@2%=bd5m`BHRyq39!#_qviq78AC1eUKl0=R2*<G#IOXc~<p+sH>957(WEBqV9xz>X1{tR)IfOt+i*?8wu$W"
    b"7YLW*ShUGk;uxi;&<;$ndOCy){*o{TNAI}e!y_XT+K55>E%_+3_V%ASHkFc>+lsE1<YP62r32hD1DH^%*>fZpU+qx>p}qf~Ax`I("
    b"7W7+&mGmN4Askyi?9lsYap-Q|Y#$yHuFSX@$h%QK+O;J99<EPAJz7v#Ji12nbqYFWHuyfp6_=>S&(Zt}YH{>{*@;;-ldX9wYwK3z"
    b"05*6LjFOfiJb{@claR@-eTL#J{&ajI&ryP?)fJjo`2YX67!`_iCVg*YIca_v5=%fVeH9(jR7Hnz<|nG{%HaTSD$=h(!k6E3WDM5|"
    b"!q9gQpgA+Yr71SbuTE0Li9!pLxHD<DiL5$L;c5IqJ_AT{ULHO41L}U!cDtDwJJTNoM&$0}z7*#|&(jt?MNp5mt%9A+r;=X?Zzv5K"
    b"v@l0%3`4h1qc`8ZIgUmcxmaugFJL|+4V<M~i`L2Dhl=@qzCpoyChF%2Vu`vZ+{z02eh;!<GiHoxUI3IO9_`8%;q5U!+#<Xm!o{4="
    b"S_P;*f6#1p8px}gO^Cz_@A7KXyv!nR)pa1PA^TXA44yB<Qxk%)|MYPgGKK4o4+o_a9Se8(jA<TrAG=LE5G)|CR9c$axM;)Ut=zJa"
    b"q)g9u(&aY}BPFZqSIKDidJl$$oCwz#b2All;RHnxpVWJ;A@Y#RdN&(ENkbguTO`Mh7z11IG58Fly5GTR$Cr_$g>DvV(YuFN!c6QM"
    b"P3X6F5bNQt(LtDuzl$20VcjD3bkh)8woJ^jSSA|mo*__)jm8Qw|Gup}U%?d@eR`Oeh|9Bg-}y~N){cr@{8dD<fh5k$OT-|Eq@`5V"
    b"hL<)lP|^4~kCxDQ87~EDX(l_2)TN<!>)VEzr1cP9vb%*6bpLhocpql3xu=Z9y;J^&m>>)Hrs0>W#65z*cyi?r96v_@C1!g6dXsBF"
    b"{{F5h;F>YFe(DaP12QYJfvQS*K61LKso^f1!eOLveEeJfA%<m5GRh}T=-bPr_C|u*+LN+OFHkO!Jx$7ir4FZe=vFu8v6s+ab@ln*"
    b"5R0|GM3;(SMgv4UmlV~5q#nk*OB@dv>omlf8YLWg4PKHg2$;+rW@lTNRGjgLRh3h97;3=&8EOORYUkjT_y%=XxW?>{hpS(!I;xIh"
    b"*3A_Tf>+N2E>8Da`Bdrzk{ZX@7r(=2Kelp3&nCJp>?cX=@8ocQu^~qTj?ks7@-cGLkujgpcI>XmKQSxoY;<M(2L*A$Mw<I=s~@Xz"
    b"90RAD6Kv6|&-S`JtmG6P4~8~Gs9<-^XvbiLH_SXS2LLi@ca~%~_Y8N-&S$mzv||g$iRaeLTNU~8hLcITWXGW}UThv9V=2?2eH|Ol"
    b"9zWzcf=x$BMBy<`f&yP~>0$o>E1uF%i-xG^_S!d6LoFg@$7Wqv6qjUwAkRj??Y`vm!_-A=yr0oAOU{kzn-VvtAQM&vRn;PGo36j0"
    b"!{gv$XDz@&T;sF}qSK*$1Unc7zp1IGA!1D1NpuSM)bZUg;m*|03Iyz9J8>GY*X|36qX{}kL|_UU6MXk&U%%56Yb69vQf5JDk17rX"
    b"K?`1fZa_wHOli6}7I$_@)q-Um8;S>zxO!@HJ}{{tJKNRK(|iuLyTZ<8_~b;Hpz83o3PjyRq1c_B+h8YS2X})UydQD;y>0Skhf|%t"
    b"OyqDRuvN6EFhL(M8nlt0ShV8xNq`YSap$QlpbIDPioZzCsUH<heDz}(bFikZSp^LuOl5q~Kn9u}njDoqYM66f2y;6L3BA6JEi}1z"
    b"s=<CG0Q(+%A1LeiiF>tvt0rIzW+6#>*fN3J$IXwcAWJlNrLqaM-qi6MSHMVkY+qnlH7Hfdjl@-mDj;3c{(D%=e&Z@Et$h@(+=G=r"
    b"JLqowP9)p9U9!wvZ}m*QiDBDgeeemZ=DFFWq|N!ghDmz}bN(DMOBvOyY}`3FX^E1Vpg@V^E?v+qA@0<MmDqX5duey`nVNyU)b+nD"
    b"o0l}|C#VYOZHd!ya}}8g%Q6ikQEX%NHH3Px(eV?}nPCsrpGUjSv$C8?(ewpH(ht#U3^Xa+D6VjsImY!Qs2tLOxw0a|^BT7UVB|9+"
    b"%)sJ7Z<1?fHJQ^+<8!kksC%1BZ$N-wq0sFs2J5tXjsl@u^5|4yUuRGU7<wAtZvDCbs9J7m;R<`oAct!2e^!_aW_^7`;0&BKEIkm^"
    b"upud(!pX!OT8zU$NJFA^l=R0Y*U&9A27J-_GuFz}?bIRgyiBoGUw%ws``gC3S))G;)dq*0^h)HH17gD>DQ92+>8kF~ozhMR-Y<ET"
    b"*bsJhj<r`4mNx;;gGXQW7`7&fV;n8FJg?4#m+Lg^IdDDk?rzSe=c_HzrU5P;)D`dy>bUMZAlUwlSkL_b5@oT#Z3y4wM(uTwM*@+~"
    b">6i}jqoe*MhMmr{+hfBgEF;`=;j9wC;XHJBY4N<%e#MX}+B>Bs(GD-L>t)|?HT4aic>PqCem(D~Gaq4i$$P7{+?r8A6g*yOZYS7N"
    b"9#D&r^pReWpA-HtxtL_qD-mI%CZJ2@?EknTN{DET;Nh#}w%;$k+(2{Og_reo8VpNH;&akw#D()eULB$qIg8gp4i=FNsT;f}=n4t%"
    b"k;}MhyVWb|_f2%5QrQW0JHa>l|G$FZG?xhD)jEMSgKsGL==vYM-)eI$l^Z8ydd2lm5h>z{^Rcln;^ye*Vf!*32WljKiwau%GTXYU"
    b"%TexENcK$da2H{6?|Zj3I%QW~d&Lcki^&jXr$zM~2Gdww<maGDmxs607oQWBssQvOuAJ1q33>ecOE#@&1@C%N%UdQY>JyDGKIVq>"
    b"^(s1TH|I7}lorj%lpu)$y+O`hm)ZfYl!zPrPuMz2>YpJ}7leOyk&G)gtnJG|?3|(25NAIvSRKtmdRjE9cK_2<Bj|8F0dAoP<ShH2"
    b"dKZz9by!*;_mztRD>jQcTgYoG^)bR|a~TKUlSdtvN|jESJWiQz9jf<P_#0zY6kQD`;DQuHn}+q?CT%=OJ>{0*7xqX%C<v6XhDrH}"
    b"PR_Co2_?{{)SGHes*!5)TuBbj!7qA}I%&=@F5Glq7?`;`!5xO3il}asNNLEgUSS$!6yRw@N2neK0Bm_17+xu=48NJ?>c8*<uKimK"
    b"rKvN~9Fb!tZP@;rRhBt)$-hV_D@`yWoe+I`b<z~XDh#9_(%5IVZ%ln~Yen>m1A$kw$4^xzC>#8++ie~?u9Rq^1lz>9|Ep1lU@e>@"
    b"F6WEQm44~~n=hH`<Aa$s!KZK{dPi?|^F?*bj_q3Z%*yQUxc1<HNSNjeD#BQ{lBrE}EI!%4q1h`N6ok4T!c{T{*K*GV4HaRw3Mp3V"
    b"Uo3GH`Qfq+b7h#!?l7<T=vp)oP>Vo{)g1M3tsTr?u4{^%5h=~hc*oagXOK;q1n8-`g?A8~^X5)4wi}kTs!k~b=onr#{K==?%YFB^"
    b"UQZtrix+ydnZw!4><^(4YNNy5K(y3UcQZYJ)A@CFbX>u@a>FC>i+Pq9;Vz~|%3#pTi~5ffr`_=`E4mmy^430VIA~<EUci;hrR(q_"
    b"UQyHgyhD9KFkDlzq#gy4BpV!D0)wR>4L-;^m_-&t^BD8G?t}vD{(QCe%Lu(QP^n-UPf7oFsMx(E2L*d%%?iR%ACmr=j=4F|d=wGk"
    b"$j-t%`A0xqq@ozc8+5^nMWmiy7M)#u`CP?dl_P(7@f~-W4(Bd*3W&bGyp;~LCO~RF1ZC^ksklq*=9<Mi&-1K~_Ubkjp8uB_K;6^v"
    b"@o8Loro?of6uyCK0o)GP?7y1Jyry+3#=nT1w!bw3mQIeX0(9&=mxa7AjvmD&3LVzR2nlv5sSY(BFzntbn-~Fz{%{Jdhdwz$OR{<*"
    b"I&~?Dw1Cu77Lm?@-#V|`#V5Oft~$Tr-m1|-mXPyvs37(T>H6gO(fZCZ8Fq0AebWNiKKK8v`W7rgN!!d$cj67@y82nXy3zG|t9fS3"
    b"<oQ5aWz1I%VfI&;xh-ls2jeRp#4&f-2CuSi{BU4QkiBgv1Z=-gK^5N-nNl>BFpN^Yb1OYRS6+40#yQdQIj1{mOOh_bxC@5$s?C&3"
    b"QkKDbB2Xn6N<ZErjYC57DNLC8rbeE7?rW_<S&jYxTKzNiqTUP1SH~xjX*2f0`nH2wmVD)K?Gu@!RDorBwm~`q%Y_Jv$cZ8`czoX^"
    b"|An=54F(ID$PMz6o4fiTP`*^;Mx56_eEv3tD_c0ANk7U#?qpyjv%;gO!C-58Y+&;2=84gqymI-jFZ5$e(Mk7?vGIBQqC4IVYP5)X"
    b"Se1Nk%8oifO(9^S7`Nrxf$<=(>3oDvOo()A?HxGBV219M>xr6{{N&m=3#rE4z{7_H`wIY3EIKMkgyJCa;ZS=KP=^}Nb0NvQ<-NI6"
    b"*r?CXDd<6r7*7aDL_BMq0xQDzao}fYa~zI9`$dS+6E1Br>Zhvw$~=$})nx2koh6kt#Eqi&6d23^uIj?@#jAO`^_&XR<}a{3gEpvb"
    b"J5PqshEbLZ^`F;2Ui$<>^bHgc(FtcOup7Aieb<qLDxA5vOyjyNYI>kGbNx{JMUO{(WvM4$&96I2sERe$3btU^;-#nX!C`cI&w;N?"
    b"Ki+{{f#n<Az~xzXh<SAZcym1~@L`#2B9&`RC>Zjm$$nzZ4ey6D1nU4;2eQJ0K(M-KPyk?r^y};T?KeFnxLMP!WM$i$Awk5m8_}~Y"
    b"Yr13j5qd1VVQG)1b)G->W0<rd;Qqi!ZKEwO4RjS5jG8PCPrw5DfDBq1t9n@LW~A0;IqSah=D9S{TWfU--RgaEPK;Ib)bVsNHZJj2"
    b"+}7nSYBqygME@3YWsMiLz@|2CxCGhfJ6^OUVz-?P;4G8OzuqC0%b)&pudBr+(AZjatm8!2Bg9)mAF%p=Tj6&>vp_taL~fmDB7QAH"
    b"0xrTK2c=BMb09XV)zb=<#)TgRU0L;a){n)T)<@R)SgG8v1;Gsasj~tYL@H&BVDP@0<mDS!?Huo&LKd7f;#sE2`*<%0bAH?{diPly"
    b"SFX4pE;<DTYxf8nMOgnaG_SbYiHKBr<0s{tRy?@<0*2i&6bKx(`6|6gc580B#H@n3@ppn0CRV~Rhp9N8Q|NBe6fuzMYfF@BGWi}U"
    b"qlw9jCK)Z>Ry@?KJ==Sl_PJJ<W}}#bO<MtDhF1mPxy|v=@^NNCwjp?zdu5;fI$vM)t4xxp{>7|AigILf+HDR?AXsQsT5wyO+g4rf"
    b"ON4|5GjIkiHH>hDxLzAvHU^tAbqoaE_7PlD?5;UBx;a#*m8cB1!eiNKKdP7r_nk;A3BgYV@L{q;I5%XQz7n!HqhGCvK_=c_dr!(@"
    b"FS6=aiQuL(2VsNe=mcY@kfm!j6b`VFUjyhh=*#N(0c#o6NzHT~jPK3;lEEH<xWa;LWVq5a?=xY{DMZ{&cD8jM87;i3wefh{=V6%7"
    b"b;{Qz$qIM*X3mVQ1Id78IWXfQZg=qM(e^i#Ckw@v1}C$A?e3Q-?4)r!6_pU*0@gG+?lrr%bVa(Y!!THUQA1?l!EN1xdU%efjO93d"
    b"(ptI<BxtT+4&-&a8%B3!d9Ql)^NqZI+~M(_`3SaS2lY$yJtS38Djk5v%LSjD-@OYo|9Ezb7X-z^;{8{aLm?g@E?XCPdwSD`{*Za_"
    b"mKWXrDfQ**L7~66xMSsL!!F_jDTUR#jOV|P{NwY0j#J}76xNOJcO*Utk>KkVi>NRH*uY3MsvQ1!3WpY$ZBEacf7>YOW341TC-Qg-"
    b"jjpQ9pp#yg&9@vXfqQ5*au4{h>4Bb2shHzeCif1%oKQQNcd+q!3TdPW17{xu1W?e9oAF(Dbb$*Tl5j1is5Ii(fU2BVooiLzpa6yb"
    b"9J(%epvDlakABW*TZtaClV8;$2kjU$IU^{t&zg&mRdD>;M4_3<6->m))T1N>!!k;t#~dFymV@h$BR{eC&+#s(E!Ia{G-wzRZ)a6_"
    b"oJiJzHHfI^x&i@L;d(b^V0xO9EbN9=x+}-`vVI%8k6?vD>z0<ioU7vA!g~1#0jUIXvzPKgmLp7t^;kq$ytg3r9OegB*EYCYZ0z)q"
    b"-icr{2R&C09D26QB<EFnY_&ackX77@J2e?Qek@iseB37FulQO=B>>LEV^8J1*n&3mCb9pdO`Pr1ajiX&U!usC^cEAyOcIFpDo2%P"
    b"Qh_GLG&pmo%?`hZb2LBC*G@0TqCN+?sH~WT(tftHE#-|K9NWie#S)U)zv{@Z5IZu`RQ?4gG9CupHf!#~aUzbcpI!J3pCEWo6>wFR"
    b"@?U;Nto74bKbB!S{3;I*VYKB!(N63au1q6*d<#);^yP<H6`!cN_c^+}>cWbH$2+$R&hp(0H!vMI&U1?k22p=(4#V=^UrvYoJ&~&E"
    b"AU;^`Ayjf{-sf;mKTCKaKz3-1fo?smOg~y%*Tid71fi*mYX*zw4%PeQFV1~$3UtH$(?}W9``VUsXqXY#ps?A19|2=pXYo{7(DDPX"
    b"eF10E=4eY`R=wcQ!s3BleCB^oKx4%;#kfh$WEi1I3ae$^#U$5&qQ+;2Z2oV@;ONm{qFt1~Tp3e-dOQlfyTb(e7b8<ocDO^sv*hpT"
    b"reB~pBy*|A@-`kS^Z{n<iz%s)0{akHwR^Kh!7&%j)dab1S+l5-Ul6QjN=MLrEk$6M{I-fXj3$S=nL5Tv4WvN@VCg6<{_7$}Z}O2>"
    b"u`#90$o$MWA}njayyj14Wo^?kRfC~5W^AMg!CZviWfD!}s`Z@gZ|I7Z40MyX5f5P?v(mz9q5qUgPg`4S%XKILsu~224>H)@vV@d^"
    b"Q{4xmMBvwv_K#hGMo?lA*sIJ6IG1N$4y)r0LS3RFMIXN6wkb^+&&u&2KR2O}`+6iI47=vgO0H;&M?E}U-HP%gPttf&j(FezDC3JY"
    b"9;nM(F;E(jUk9Ixe7jL-0|TEmwayh*Jmy$+{j~goJe4V@rnRL=@+E0&`*K&?@CjMuac>2r8{N>e6?5fcAyii|`R-7vldJ(`&qW(~"
    b"L4yM{)W0(Wo4iiWn4eBFS{4nFh10SbNVV1)`TU}CB+`MMSIf7=dzDKPB|f~I4#VjUZDgP2_&*)UFUj1>PFW!O%Dinq2sMyo(;vjA"
    b"^ocvA`Tauw0sfrLWu?tdAU;B8Ax&{+Sshw!UYRqna#~ARwmx3RG%G*1?gI<Y5k!t(CBEv+)J6w3M8f%cd@tsHXx?G2`>JK{n#<VR"
    b"o7gt<>DbcUNo>q@Zl_1?!s%A<JE+795j9->&xKQ48U3O@ULb)NmJN*ym|&ZuK{sTcb$~`fNCOSdlKx^Ah?yYJ6DEvk!$i>&GV`;K"
    b"3ub(P9TI)<JP12T(*^qnRrFmeE~k8m=kMbo|DR-8{7uv-qdveCe5t=L^7vOy9a{&%Cy*FlsSF%|^npuMyP*Dh*_cN-28T%ozH}*O"
    b"CQp!@qL2lj2S2=}=H356%BGqgzCt+<=WSnI@Xm_g1IsE42Ax2cYF)A{)7|NbuC8-me5V%y)7w+>sQJ2ueL)|7IC9@`5z@(?B(az-"
    b"p;8nZrtCphhGuw8!8<&gy*$+-);46F-C`R*fM~{0@hE>xYV!Y`9E4Z+)NRNg;dzz>MgGkf9(z}k4J+b~-q@r=xE=a816BXsn3+?^"
    b"J#{&a&12k=$%D3xnutwKR-m0Oe@4L4IRl5SAusdH)VG!+Y}Uh^OIXFUK^VTz3a#+iAi&su{FKwA3j#oxqq5`I{?3j8h$Wo;>Fg5y"
    b"Q~XthpK{;;YO!q+UHyHr-}leFmX+yg3dFW#_?+n-cKYN4Vl0KLyjFjBdkF)F?phkulo*P3DSVXXCH;TB;1Ra%GLcx@))xJt_5wxV"
    b"hZGTOMW?_CTW$qM77)a!vh^0amMeiMTseR@i)^-*a;XnIc4x^@mz|UWJyRRp0d8nMwINDt3;i?rNnpNlG4d8-)t&VtPk6E#;`M!X"
    b"Odiz<Z8Zpv8yiVT1V(!XlSkyQi16{8EqD}oXKPlLf<$5<i4cx*e6Uxi=H#B6pyh8%AiPz!umLy3Ef(ZW>gRo_XFtk50?Qsc`g1kq"
    b"r`)Yx^2Rt_y1SFK$Clk>1$}kbBpy}gahp<7_Hy0-&E6#<)*)w7ztex2C5kg@0Q^$hYM4b+i7e8hUFq%}7{FVm#0bfEjnTbqU;lTv"
    b"Wi<ktw*f`RQ2&2X>Q4)`uIWPi1Rfi+uQY?o#7?J{x0s4b$E0maivE?`yf<<wjs$|9bTT=gdA=wR2N;vh0|~vPv(~39beKA$hgATC"
    b"bup3vK((e&YCTsG@K<g@e{;S-u@R0k@E1O4y+yTtf>R8K_iXAm2b*@djnvu16^tnjX49EfKkAc<N4NT7Y97BP@<Ql{w5H{_g>UPn"
    b"!PleXkv`+?C5n8uOE%KSQh>kS{MTfX2nUU`45|+b{s`ItNZ=}&a1r#tWL2|g&!I}pS)K605GO*hYcXe;zKeeA@(rN>jo4z++tT?="
    b"6|mMC&Zi)I0phL@6Ml3Z#?h%c)>r5EthqI<7C|DDc^SwzID*e|@Bjd%SroX&XMg<u(z^JZQnf_*x<DF@es8000y=bz=h5krfrR*G"
    b"@pCIsr5Y7mP2I}e5P);d9CxwWue%vT5<XPxMka3309TGq?$y%7e4rBNCNHU)_{pMeQCZ+TD6YqIHn;lg4qlCH7}l4VZZlnp$09uz"
    b"brCE<!h!q03^D>Z<&0xzZ@NAwNj>pZg+5j~ZPUumGV7r1d2<`_sxZ0CbcoM#KMQQgyR&|1O*|5Tp4|Z56fT5Y{8Hl`@|f}chh&nx"
    b"pdY@#I`cc$WbIhZN6r`Ie%pq{2<h|JuIc*Y_!5!vH9(~cR%Irz`GwLHn$1PA|Ip@6afG0by61>w3`{G*d|3YaL16mSdQB85@S+KE"
    b"VE{XNIhaaJT8T`aO(aj0#AD_9I8|$!;jykCCR=E@whGa)wz@|gDh8IANgQEBHp#PGBSl&(y0cn+p-dFEwPOvb%z3VOiGWDe8aua+"
    b"*NzI{CdN5%GS{K93xkBX?{_h@l8xjOV2k?v@R^~j51iL*PlQ#`Yd$<r9m>#jSZGKoZQNEtBPspAcb#M(&Rci~Ap_vELGoGg*}9m8"
    b"xOxKdX^C@4L1tCx5_E9tr-hopD?#!!^_^9TU>?h06YW$16)W>i26<3Ir!?X#m#}~!QDlyVGxdaCBF^FX&|K^lSPEHAn)1I<pTE5G"
    b"6~&ACQ1Uw`11mB<doMP^;$-W?0A~X#%TErm)(zx7J*@&A@{2Qb*$zNb4H0@rr|&G*67^_)pW8zf)ifZU?_M-=c=E|_pG_-bXGqN7"
    b"j9v=`tEawn#nDFVw6>`bBR6t`#lgq_usVfd0H}Cbngd!iR_MD{k9DW;R#+pPZcQ#}SXHv|-3c^*idvJ7htLjCMEz(alN3+$w9c}&"
    b"N5mlJ5;c-yY@gS5`eun{%jW>|RRFK!+0ZN+M>nIa!~7I4a;Mj)*(lA;8V5C>$p24*T_V=-<D>YRj|qRW`cS`Evmeq{_`!6>vn5^H"
    b"kjE58WCu01_d6QsZ18%#mk7RgnFxv@Avwh|ggl7B;BZve--%^+x<6rMzXGm0lt&h6eTzpFBku)2QFgNiVr^l9rDF|cD1zcnImUN3"
    b"&gzy_N>SW~Qtku*Px&;|c4liLv&v3sLvLdDn}b84$c9Jg3$)^?iorst<V}d+`KApnPaqQX8+KX_n9UHPnasmkk$A7h&uV56-b0j}"
    b"_Tg(Pp4V%fEc<nE2Ny@^wF%Ug%=xnvz(V+AxO^pui|^b|utP)AglUWUy<;PWrZxbVktrw&&uYdz#-FJ>>TH+JhQkp?HV+DJ76BFL"
    b"?}{58o@1Sgw1+3nOaI5s_DR#}$_0OL!#^Y%>WX`=glre!ug$5CZ9kghvn&y-TMHk9<2o#_>>{-vxVkjokr=^fUyXTL2ai*iEurzS"
    b"iG@b1r?};Qr1?VCklF(l&DHn|%~8;gPNpp}v%THJPRgUP#KO~E2it`=e2=32J-@Y)<|eqUS#e&7S^33+%`@MsGWq{`FfT9T;5@IS"
    b"W@E})A|0*4UiC(}uya~hRG*_f@3Lno8l|91*06s$<z;B?;j+!BC!kVWy!e#ZHG(Uml`9Y7r%!!&1YS<pn%uOb(02?LHc!$Ha`I$&"
    b"uW*AHTnX@C19!+;WmovBC7AYO8B^RYmm=?5o}cm2!QuKI{8Y<@6g62Spj)51TM}w?uiPW2P~+WTfL*us2s=qtF`X`Yg+`EDw`~KU"
    b"1-at+%tuFN%4u^NI<##fZ>#!1FQku;-{dQ-C-5yvD!>hX-@<593zl-DZwoejs~0}qtGdZs`p7-&K^++g07->mHb7py&c~8cS=ADf"
    b";Pj5vzEv<5YC=D&J3@x&U)9}+hRt=@aI1dc)O4H)7po7D%kr8hgg2*np}V;S1i=RwI_r-OiG>Ri@z~|JxAOGHH~eXJtQwaviSow;"
    b"|8L7WFpZMy8x8CSS-<&fR^ig^`KzWLMxIaxyXYQ#@t#-mFk_2wRCo@>nfgh3Gr-0Ee7aD!Ps-?(uSCh|+#)Dok;}r1mXiOyvZ7H&"
    b"&^%zrIjX}ePlUe<k?r1rM@w32Vm|H>WHfXek^Q`trd)5mSohaI5XYwD`uhdI6YU&`pQpgsBENZ6RG(v)x{0l(xNrtPW!o#~g0y4F"
    b"Z2XY0C0Z%|XItAay_?;lQCt*NHi|!CAdRW0Mb|hW7w6+)`?HcjzUVMN{C^~NXj!cJgU59s=->bI@JCzFGzGDwe(Uj2;Cm<Zb5|#d"
    b"pN9t{V`1eXe&M#RP0X3H<FXY$1pA=HQTlg7W5`$Q-uBo2<A-zvxa^qqm$TXigPEX%4cDV0Fz(Xl(tU0ImW&uDz>hlzuh794En<(}"
    b"`)!*YGE9{A=D{l>xMA}2&Mxr0E_TdH8gaxCX)WztZSduPCQbAJAd&HvRaoxYAV@MZnA{HYF6$(Q*M-GEz+@k0eyI-K*Jr^}VhYRv"
    b"N4+)m=N->U_K(ua7HbV{psw9-QpNo@5Jj(o9z_<j6&Q$eV<9tB^FM3mUUqOmZ^5=!Jf@80W`J#+Ps!-7*)EmL4~z(b1N~NR<O}cO"
    b"vnQbNU8w3)=R`(@+t4(UaIDCSySf}2Hp)y*SLk<k3Y#GNAaqyWV{6Ob5wa$N<{9nHr%X?Ij>CdY#<Ybu6;(HWp{y5Qoj;u~!JY(A"
    b"P;`N!c{!`F{2#8WYhoUZW_0^@2M!4y#|(l2@@OfO?6KCf`IC;Q<((OH0m-94=qL^Aq%P<4)EeW)0OiGJWd@|Z_?%adl+jeXUV&bX"
    b"c{VLu`823tqKbx)H=5uyGfUFBc+Nytp!kmuBe*RH(#II&$FsVEf!EKIcbux;m`<DWq!t2(?X^rUXo9HY+$`TggA+tzY&YMTMhRZ3"
    b"@(lQs&_6|)wTk5esUJdZh@XTKGJs<c&nZQx;{Z?dJV!|8Qz+~j;-+TA`QIgo>38y8_JAWGXhs;p0>y?!H!2LgQO_+T>5r4}&>7{V"
    b")SU}&OtM6+AFzH)k9g)5yw_**IH}y68<iEotD7HmNwpn03OB(w6svK)zq08_-2lMo;e};PRW0d==<nv1A&}Wa;?hA2%Ma%e$x7wx"
    b"qA|$J#~a&hJn`|&q)Q*z(Bh<_ma{jMgD!5szq$xc7bk-PvNiNIfqy!EW#88~jwLA3s~}Pfxg^(#>~&o89l5eLGa|g6$uBh%Wo1^)"
    b"*eiB^%Z~Hw(ogU=BTMD#f*F>uMUAt0vn>3JPk783$2+?5517MX5OJmHomJgSoPvJ`_~cXoKfV9LI`}l%>uJNAY;x&pYn#$Y9txp>"
    b"IjYb?2y!>cU8JlM>hp7dP>_paPG5sc?YJy4UMAt}VH;*fPswLPr8B+`)*45=Lva<LQ$4}0@re9c-S^PbMSG=46~yI+_hu=izcAW|"
    b"Cj;o&qnv)M#2}b{thhu-<LKTiee<ImjL=7jR~=f-BR;p6vgTUyW5s*qdw=(!OZGx*noPY??U!A1O)iHXWn~?*jr)sszBk-C)|ijc"
    b"7^u*EBOvHRdCk_y3gm*F)fCUDb1`(<zkMV;)*3C>Y0)cTd$}%Tq;?Nd=;Y8b?gKq}*G2}*pg=;N2HV_>4qin1-5VyTJIeK<Fq?y_"
    b"#@(mI=GPrjiP89qA3*m5hfNHo@6!tEjH$EbWSUS1aS6!G|BP={9(2DOfvQE_?n3F7$X%sl=w>UVn*rfneWPHP*z?pu_BsY!F?cGZ"
    b"z7aG6S9dwenlPB7Q$$k%@@}=^9zwi4ihZl`V*<=bQ506gDELZfD{F{$5$JXq?>P!O9dK@mlDVf-Llt(8cqV#D{mj8pLFH%{!DLna"
    b"NIhw>Y^Z#gtkJ=Ur;M|bS1aR0V&Z}DD5iUh=}&pY%?2rX<F9zDOdqGemhm3h3Fe;n%Cj*iKst9s`NU?oO>QdkQ#EHTExzj0lScF="
    b"T_ZVqJHBO`o#3*c*{@~RC(^ymM&5x2V7Y8Du)6nk!r590W08(_eCB{9jxI&LfkJv+Y}Swb#N)_3+mfBItFy{>nWJ1-pVJPBLwCUg"
    b"(QH0X;6{=Ts_5hkeo`4u^J9CBQJ-Om6|=@@qL~h5LA#R;6}`c*j1Ll(Msp_4p$OTv$6QeB`BZCqBuEtH)+HZ3<wOT%U^`fR{H-ed"
    b"E}nn!kPIaDmk~`Z&*#6UyhR-++%DERtdr*+UksqJ$mF=YQ_Zvz_cQnO1$D1_U^Ho+;rVqhupBOJ2a@K)Z#F#Z-Oewr0lQ3|>Vr3#"
    b"qbWG_Khzm+9Y}R^L~d_Vmh2^axT5n>u47tcBn}(ODZ*M-4Mk-Apo31J8~~$wm@=xP=a+)@{Vcy_Zc^L1`<O0nT-zQZ$iDo;LheX)"
    b"%|<!Jon*qD|3c2Po=^aN^|v6G5r?w@d*5ygc%B2jOJ{~zLrc*=GIsHTCMu5aJ2>k^FJv}_wWQ7rKarK}wLXYAnuxSbzM}uaetq9f"
    b"fWu{Zj=_2%HMZJwPlwW>854^j<sxUKaGvq>f1uL@Lt#SU$-kIpcNg7%dY$7+p&KHcFhPyj(Qbqfg{pQW;<_LQ5=HYuwNIFN&Y%`("
    b"0^FH>`)w!sPisw*61Q_fg;f3%hg1(+|NoZ?r~>57{kvf{KAE8sU+V6w`8>r0&PB%B>KjFF<dJ7jww=s7^&aiS-ddM;KaRxc4yg16"
    b"2l(X$T4C3Y7sqoWV@hJ)lwwp`3$s;0Wg&l1bubq753eWd;?58Vl+r1)hy+3dB%`zwX>C8=LmtPceZSuPPQW!!U&(c1al&|_w6cs`"
    b"(1&7K<(=&00fSYS<(xG%53(ZM6ZgJxcYcs3aV5N6z%8Y+X=oaWTj0|z{1l}<$=9qrH;@b?tQH5}8d@}TlFd+v7}yuaDl$e;yM?pD"
    b"m3NrJCNpR(S(R(SGFn{Z^b8SZBB=`qZ3vvSNAFRJuT7pXL}wYD@+~K$gJQz7Vj|@Y|Aijj^8g@2S8KQ!G<351R9)WhQH-RuWqJzs"
    b"AB-*$3T_b0A<uDGX@hX`L%F2ie>^?g<0{P;!D7QCFzoD#>;jUfPfuY*%*Nrduicx7x0sLGC{YF(%>zPZJV(Uyuqm|kSQG1MP%^68"
    b"<TVEk@%tdQnFk0{1bl3%Q^fLLo3c7V<kDl>%|bSA;m=zTSyRFQTthwH`So$w%@)XwDBR3r{Wawk?|yX$7jiSNTo?<JF4n!YQnGg~"
    b"nu9K$AzZ%o^{D?>tuuPz*>o)eaTD>ngW#Hbgw89WY;+O^r=<Ow4^{adEmVe9UA7mJ+>w!6mK}>VwZ(uAzpHW`iNt;R=Wthp0!R3J"
    b"y}|gML(OnxEo>Wkn5LU6qVLz;uctYTiYMzyZ-y?`uqC&B&nX*L8uRo?d-(d(YoQf=ln<n6pwIgiM?$RS$JHel0>W+$cSwNbjO3O#"
    b"1iLn5RZn+xcD(##-8bq8Qb@|Y5tyy%tpjvjc3r{Rju%zjTp?FnDg~vZTJ<vIF)4M#4gkqwXelI6gxooC=p<xd2)#Pb;JSrcs<&SH"
    b"`AYU-zJ+y%<2i{bTQ%x?zrh61Ot8wLfh(isYzr%RiggMZePa8RpgoiqSMFp}{@CF3?7T=l;b9I%vl3}}Ew|OU2j;bLAzCO4<u-1u"
    b"#ONi{KXr@*P88OZ-D2c!pwYKQR=5%*T^K3UB0wu$)7*Pt(1VhE<D*hE-0?XO-MUcG-{#=wvlrni`6r1fip$d%gIe&wU}gF2<7xGX"
    b"{)Yrp*n5R{!AE@fxxom1<0Em!qvZuZ%d|!%84LPtrXPN7MT!#-OLVtcCDvq5f-ki=%LA8FQXJ-u0rd|Sg)KWM@2nVB(iLA8dm7Tb"
    b"{)-s%W%s-C@<M+Vv;6bbu8^9sKWr>;`=G0!ubaVDfL`t?;r8L>y3Z!TnDeX{(NCmo|03ra^1iW%CyaD1>lSA6yXtqY^mT=m2Ivg)"
    b"vF|ewPcyxBIZCGI($+)alaRf#%Vy5DWOp?)HjYUW=aw19desT|Rbw17-_jF>>g(I#Msp{-mhp9d?X*GXgs{gB;q^P<lpkvV^lM=_"
    b"DIo-Yo_?Jmu2wukDA;E0Njp}@&}y+bV_Hdg{R448KU;Zf8?tLVI-|eA`n;g1-Rp}vp)ky~L5d5Wc=#nzp)eHv2aoIPv%yS!in*$>"
    b"_TqY6SP|*gL7}S0s=um0NYlc&B$FmUg^0kXu@AU(*uv7whQr@BlNp^?Tt}=j7e@!)e1OfjY8C}?GfHTq%eV_s&=JJ+4go==4R<O`"
    b"Sls|ktBBB@D1IwOK;53=rXTzW)RG{LapmSC?Z3S<5r+K4`<a(#^-Ru4_+)|vvsEK1c7$dMn6Kc&-e2Y!zE(6orl>zh<TW#2=uG{7"
    b"JA%-kjf7-<B%nlV%LriGk+GdgR~BY9f>R(Mz^ii!X3+-1a}wl*nu8gHCxRxC6t>-F@Nc0SO!LjE9;@5XueP<>a$E17$4^lb|3E$`"
    b"M8+HOQWRBQ!DvrAL{|%*4YO{pn7cx6BG3xFslYMBju$Y=cX4$73RfAn%(f>lCMflhVK}QW%+Q?)#y6|%pTM#XEO*2^Fn3KdGz;wE"
    b"S`BL4<%`Rf7+^8Ii;U;%=OXpu_>#sQ8DB_Q;aTgHym9nKOe;Rl-2m32e`jB3UG-Lc>o@Jv0V3w;I~F^GmMDL0IL=Th=pM)jUviwP"
    b"W0<=qE^D5Z*gkrWJteU#$c<a1#DYUL0v#cS?xVfLTcNjQ!Oxo_y0}LC{G7_tP|mTRIMXKkUL1J;|9yaWNZYW1+|1;I=xq__6cQA6"
    b"=~D+><F3;X5I{YnX^Vkb@M;h%5)`HLIys4QNEx%=6)^IE9TM+4_`UBYPoqDQs?3>4#<X2l&dl3G;N9`<>w6g&!Zsy&S0iU5fty@("
    b"%oa423>e27b_XTs>}H7@n00JpV82K+0$tdDMG?0UKInNk*u(Py+B6!EZj)2w#%lU&$LCtp=F`0UqqsUetJ1H_iE@f-^|A?J+_wpi"
    b"a`0Z$u!Rw1q8w!ToRKp`JMEQd*}Nd;;1}q`Eo^_6hUpWQtego*+u31`-R#R<Ea@K1xht@RpzaO!6^KS5#1iLRMB@es>o}SQvGji%"
    b"t#V=k@+>1g(m|}3>FM7o6<|nC>6V_<0Au8v+(b!QS50+89tJI01hwk8?+T|jBLVdTzQ?`hsl&EUfw7A3@w}Ev7IU3J<guT2yc*Ea"
    b"voomUf5IN&<yed+V`LG0KDunCV3fa~@VIY}d27<Ay@O^MUJ<$V{<iyzo{P%bC%0~YyLH+tNy&CdmR#x4?A51=q<KBrc7YJs1HrA%"
    b"9Nxl3!|D=>Q`Z7ZP}vz~`u3K^IDO;rS4M1_^d5;@M?E|g6otx8j@AL<*p0>EE^siJf>ueE>0@jNM(^jcAAOR`F`;o;k5MG1lB%!`"
    b"%R=KApa=re;&%=v_@Bc~?Lz~yi2i0rBqGYMavw7i8qFVb18NA1-_nQoM;TYj|3?(NvL`YWu5B+cnW1{dB3bR-Mc8=~3|BC0977(w"
    b"nYvX%UONB`n!l&RL`E~Ck-+Km)DsxBREkztn>FVT@v3%9-&<#cdQ);ccs&(jh+17d$Qb7Gb-BaidZ_TiAOwsiCk>^T%WFM0ysp>j"
    b"mYE53i%##$Ne?cSx#k_0*`qKgw$4=sn~#%xmD!GCyUUzoQ%Kb=lm#M?8`;W+r93^`b|^OGKFki$#YVA$@w>N+*R@$MN~+}2bp(E3"
    b"t-amgRy7u@%93qzA`p#40m^N4^GLqFreH;F1^{ybmZ8o@o?)0erI$<inms!uu6(yG4w1xN)?T4yH^TIY)7EsRs4HAep0)W}`+=T8"
    b"EqF6_Wkb!T&o0LPMf&Ykd8DAZ7*!EUg?i*_SN5KQO=g9mjN3_AUnxb=^`gQ0h~@$oKqOkZ&ql!xj|ekoT-#qY9n!&@gc_16^&Ku$"
    b"@X=h!{TWcd91>T)9QKl?Ow#y8=1kGMyTqhH@g;MNMj?QThlZ!ig}R1cGk?O1E@UTX=PaIu7_6Syr6VI8I8L9W2}*$yIjwIB=Y_fJ"
    b"tdd25gBugr=0l&FlFiNH-0_)vo<Ut#Kk&zqFE+>&Sj=?~2NtZLjs6nQ?Io+##nQ9^$H~^k@}=_q>i2fU)+r6VER$aNDV_@^ke<0Y"
    b"p2mYF2{-12tN40`sd+LN!+D)g+1b{8aRSYn9YBo#TX30=eLWcVBIID}2}rux{dJ^k_;9@FRb@~X{3<0p2c;-YY$R8am2UQFDR|TE"
    b"|B@rNbT<-iO3E7L%yLsq5ot-XR%aK_?0_N?jHROJMq}VM^RfSK+?Q*I$Nsl`v`*v>kS+Ms*Dd(J$cy0a)uk>6=m|Gm6(!Ju{GG%`"
    b"DHT`>)=B0UMnwJm@uIICOlE}pl`S&^Vt^_A1|B$QA#yJ$ii?Eqiqp`izBES5z={uKObt+zql@n%iLF@jzwkj!j`#hJMx>l3=dZHe"
    b"-V^&JK8n85+;(;s5&~YFwbF|83!zFeA2JB&)+V!yqL{9HG(P>~?5Oa*=9#xUg5bT`>PKXMo&u)+gZ*xcGLxdPZNDrBay+(sd-3Ks"
    b"7BRlFBht<;O8)a?wPtC@S=918dHgZ9*P$=;rE!$Hg<iu_BF7F3EeJyHka>vcw;hf=P0R|?tk%5n7%zdbfmT&v2m?ARD0VlL-xGgC"
    b"^~6Sjr1T$RKF7vuoJBO;s!Nh)Gn6>~nIRwD42Q*rtKPJgf@=W(Cv|N9y6Igm^&*Xz-e%U&GvGXY4}T4202Q3ah(#0+4Y||J7>Xga"
    b"KUhSb!J9pR#!xB`&1z8Bt$ceMioB)>Ss@r=V`3j|23(qh+--b(hEejc`M>G{0pngq!d7RK2la*nXE5NBu0e+y#e!z6sOlwGF3MAE"
    b"7UI7%SPvIymmvm?I-(}M!7hbvdP_k%EvuQeiS>}cLQ}r?-bvi4&nk>hzv#w$QdL<-U5SJXI&rOriP~~tm5HbY4%9OjCcv~2rTQR4"
    b"7cZWbFqNr>XvdRaf2dhmwMBkN?Rx$f1f-Iw7frqRJ1eVM*XD=$Z*k6{Rl)e?*gz=jy=B7mr?!-tQ&7dgqIip;4=MsL|4T&Q3Tjyw"
    b"dvHo_c_l=D57fG1dFp3Grc|aqVQsRyKd0roqn|(_+7klI8nQGRU(mc{li_<~)qEqvIQ7{&+6*|+q9HJ>+PgWSeVvm<<xGRvvP);I"
    b"Qbc38r^K}uI;pcwrmv*+|G(g1+~6}T^G~V+OviaGBj3#mV#MGWN|dK~1JSaO>4%^6UUsZ587M;C8L+|437_V#^Dy3~#1cG<i@-p`"
    b"z#vWw&XWl)C#krB7&q!e0binH;9-Rj-D!749wgOj>vn>mGR8%F7Y?VDmk{iDa74{|N9~8O0h)CCCLdEftwE25Sfi`z_u~@g*=17h"
    b"i1x3(>zH%WyE(a>Q{OgK_lpjb@b@Qvk98dOKtz=J=nrThzJAqkos=Ldw$-@%Egkycu`x#e&Hxs{LQ`jM31Ut41QcW2VYwTC3>k3&"
    b"P+AbQ^4v+izbXXF1K1zzUjjo5lB3lJUPI*DpbYbC?pIvycH3ABTPr+Ro^1L(#%}E5*XufVZ^PZ)kxyes7|t5F=ReuRK~JpYl*gLX"
    b"iQE}ezc2Dch80~FIITOrF^j7iy5`%XRCs~0k_BkwX%paBjFG{q)qAxFsZh5H)z`QtBXE1{(&9l#L+x`fuF=Dx7I`>vH+WG&tb=&7"
    b"s&Xp~5E%l$vZLo8ckZRE8`E*#^z+f$vhV=d%9Fr5*InH!Q|3R9Bru0jg`9+Dk%%h)CE*g^gFGSk!N}M`-(IybnlyS9`@<`yFV^9K"
    b"-7Et=@58V)9&{~pU7qGWc6AzJ6gOOc=AH4qG540ykHm#q`}mg|7X7UK%d)cWBW(QE0kJe6RdTo@>dn#kR*7DD9wlfUfU-x#53-f2"
    b"WJP04m3`7n#o6RN{BUX2xR})+mbHn39{KBg&DVxkVriUIQ6ihemNBAn`8OjZ<oN>cqui9NcHmo7i?OGtgQ|;cs!He&N2Z^fXPYz}"
    b"z1OyGrsX_cHlbyz!?>927jxWiAk7s&Y=)l5{>_p{Yv-2n-h)Sd4oI18ay}W+7|pArmtOeUihfTHjta%lH6#FzG{vHnD-`45;3AJ0"
    b"dVrd76>i|1TQB?ub@jG3w9H@Q3f6yRINNo1DDG=t?@1CrQ=1JRN3}mw?14SJZELQn(%EN2SzZ&xEQM|Fx%2FNDmqm|TX>I}Jgss+"
    b"je?jO^$D--#obdJ1VO-ZrzQo)opBbs#I~F?6gQ8~!uiIE2aD6^F<8&ce=L~_%9$R*C=fVdNG#>_>=W$a^A<ayyM-qgz5)L(P<aZ%"
    b"4pj&jX4W8vt>QDv0{g1=h%TUvFa}KX=ba4{Siwe5Sx%5D-6r}>=@9y>&MP=78DXmlC>k8yQ`&1GytTmO84RTPlM0YqpEcpRAQBak"
    b"MxL21LSD421&Mo#ibl=5*&HiA{yU8dwB2otTflM<ZfMAQw=i+Y>&(XxQAd<4@4v#nd$kA279{s6>XXBh(#M)HB=ZxjgfBS+&rYVc"
    b"mB|@8|L_Ny+kM99!)*Q|yD319lSH*2bb~lbP~y^h69RKChuN=2VfeTQV_WHv!zsZN^K1Z54#c#@6O&`}z5#$UTma|P2t3C`XCpfB"
    b"q`(qB!8#RQxmY5h*6&i%YlG1`a8XD_k%p<X`>)Yw_NqRfsvu?%c^_NtA6@KFHTLj%rymTjL>)onPxg_sfZgi60NoT)I#Y08w=aT?"
    b"<+HhNbT|jc%p6tq*okc}CoWZXhD_0JOB9`&bm%%tm|qt=guNe&KFm62=F*1(bE|)#lNv~efcdmdCZcpz2CvV0oH5hPwLYm>4nkM1"
    b"4$mDKdat>D2A6&<?U9j9W%$-gRR`bOsuE42dh8T}ZBZOnbk%!F7Dsp07CEQ~E|Z!CQ4w=eCh0ZnnIlPT6YW!Ak*sCKWT&1@#luSk"
    b"5=R_EB(wP<Bm~t!M8bUILe*(S<`^h7H)qx*U%BZybL<ndrl)CZ4(q3}XjNe**qHrD4%;OrdMuSScSF|$GprLrE0*EXP8#h~jxjS0"
    b"L>-GR?3R@LNc$xHy!yO|v)8YRpIAb;7To}B<o1K%LdL<(I>B92#=<uHk$bF|wPpshQe~+GCFGBo{rQfwCyJzH=jP;iA49Pol_A0H"
    b"<zOg`|9C~+_AoGnxmS8ak(6K(OI+^`5o^$=e{4$?-fwBCKK1QS7qHX*)cnG{^$HIx+<^ei^*Szr2fskj6=vruC(H-Hdl=ca&H@EF"
    b"@0m{2^aHaOxo^2!Zz|TA#7x+bhr{X%ASQ3#%OG$2Ypt2L4j(z4D28}C#io6NW6iUXXYAY<dq4s&C|VpDla_?Z6t0iQP)YsiRzS^P"
    b"iAf|zxi#Rshp1Iv@a`cDhmo7;+upC&z`T&Q8Z4bfO)Cef*(w1kZ)m`Jc44{=F~#sHoK0T4sIehWPVEbT$ZBr^-L+XY-aIN_7xs*|"
    b"D@`Wm$Jdrut`cFO9o*eeE06^Tq={&=5`S~L>Il{JM<9>o#inYCk{*V40<ZyC0^A#6h2em!k+N=22%V7|&L1B%GCSE6!54U`J4U|V"
    b"wln&i^qq=xM!*~<92#tEIm_W>4)P+|PD}?Z<2SElsnD`&=GA=$D5SJBMkCtBNP(85v-SLKLy%Be!ArJkKE&VF4r&X1+6qY%3Ms#H"
    b"z1sCX!?Px1b4yrSHlUOKtcDP6hkwa~yR9BQFMJj>+;cw7d$T+_P>-3S9626g2N!6fGq4hqE*@*U0Y9|t)ENAa5aX9BteZkJbyXY$"
    b"R<PqHNE#{f>Daym0SG!4jx00z_R3jqvP}eb-Udu+RAz&OoT@4vX#PBf6HH*Q>Qc7n@;Bfz4buHI{Fb#PtsG7E7*l)(%a!Rs;j)?T"
    b"G<yR6TCxmzBqn#|r>1hi0Z<siajWFqgsS($$SiTxiKkm4$nSS_ALUu(S<}=|U^f>n=;b9Az~ZZw7%5-mhb`q6$48wf(j*XB{<wM)"
    b"g}u;;v6~8P#RedzJ@VqPCsy4PNJ?)ag8nOeYaXfB5@4|c%&Tm$o-hq;1spA&r5a^ViW@?|(?H_Vg>(zqgV+Ujji{(pk*tnsiAB-!"
    b"9f_?cbKXs0qV5U^!y`{<qlsN8ubM}8Nglf84psHzC^rJx*MghVd-ScK!A7(g2b3zt(&f-|c3h{#NUt{wVA9r!l}ES3zLhO07E1|V"
    b"D@9~g?7TsOvu<wsC4q$vEQb6ns@nGO3yrXaj;XSdOwbD&T&5g_lScmkl~$>MVvBR;NQri8Ced(u>Ta49NES_hM#iuu;~N(sQumcK"
    b"pCwNF5#z+hKyv_tbOS{Bk3k$^8jCJ6qFV%^B~tl!*_rKP0#ffyB`@A|6>kijzdq0u!yQ=t$Uji;;<uN(YDqT}O^WlQt+2>O%s*&k"
    b"40Px)wg86R`PB$U*&HRk+VHg)5IjSUtXhLZKbW+yV!$Kzx}h5s67d1e_k6ljLlg4|?f=wYid6GpFMk$725rj`hHGC=c$v7jX*B@h"
    b"#a@A5KHJ=R#e%Lgbu0fiH$L1Q75aYs7SQj?J}q`s$Xw4|W6~Lmvp;~M7;Zs++zqaN=yw*a!&1&nc2kfnip}ngHGSYZ67tH>j^LTq"
    b"A%@nX+Rc!Y#~Jx8SX`DfJSeOr^xX%iphf^LAPRJ2BlNC$pD-JHGX@m%WF`hOHr^q&vi6Hs_#Sy|iM@~TBNmjpaiobz!u^>mVz?-K"
    b"k4y;YY`^+rh}lmxR_*;BZpMB*vMJ?Kr1>T@6Dx~S*oYZueOBVfQ9bXyT(|{-Vlu+QaBW+3UAZ^APeq!2`|*l5DJ9rVJ*bjA{WutW"
    b"72sq(J31!*v63q;It1&d;T^mne2i8v8CD^ZUS&WzbhO9wn^MuN3&COSYmL;KZgnUbO(zUgb9C;N{7u~Ze3v6=ctTC&1%j_Ik97f)"
    b"j^cTb`3t}hG_=eb;`+8=8-1u02K{~to?W#JEOEf?L@+UnN>EyzBNi21!qmR>tpP4UCDK++N)|qs=mW7w4Df_GGw0;X2HOJ6)cyk5"
    b"XIw$z!1TeQ=PH)q042Poct?LWouF@kh*Tu`yf0%bH@~ZZt5FUzxEw+A_%r4lJl@(=g=^b`*5=2G{csa|rk6jWuLpbBC!!)4;>L*L"
    b"cdP5gWjM|DT0Qf-ugH`(ARm!$jfvPIrFc6_iQ1O1e;R9Ot}<e`mUznm0E%aRWtr@dFtYK;PSx;@BX~xX?uG8Ay=*#YSNYc&18q&z"
    b"Sk`e`N+O|gdE8`+ywT(?KA0YuI;eT}eBk=?l9d$6mdfd)jhMJB#T5nCOhs*Bk#1Z`y~H0$m#cegAea&sh5djaFHYvAu#!+-ig=8U"
    b"L%R)Sbrc=&x^c6$G7&H$mWAvXko$91CDj&c8ms@vcKZp;LGN#_L56&kPZ3+l0Ps*;Y&_PF+c*g~-5y0c!91aHYg>cDtVAg}2motq"
    b"xo_d!&X>k<m#0^j;ps5NYg+6vd%EuXD?3cTl>s@L1Ql%FUkGFqiz=+H`v3GYO8hpGSI%8}qtT_q2Mwi1K=0v%>%#R8&>k0ZZXk4p"
    b"N{l&exhRaz4mqDd2AfW**D*VRu{cS2K-Y3XrG=(JD!u%T!HE&d{D2zn)wHm{+<&g{H^9S@zJYozul<0C#dpUYBB{|3`pRb_<RbwJ"
    b"gID4>Tf&fMykveezicnL9Xs)8;-l#RbgVJsCb(hX^Xb{P<R7U`5#sDPdK0(z&wYz=Xx0j*!~rBGTbFLuZepi$`i8^-Md%aple3>j"
    b"6pS5uXZ^$NiFV;(gCqSS3?zA9MN%M)j_JsZ)b58+>PJOcLW9(2n26z8YzC=kyr!PLd1`x4<AT6j0G$<ZFP_3Fr26*&4z-2*S!iuF"
    b"Kx@5-Xv<<1N<)g;B@|7m$wW}aCLbs{sRUh;Fx`l`d?by2c7Ll^AdCMd9b5kDiV&_m0b0!qn$<$VQ@+9?_}&D>2_%o|u_$E*!S0vC"
    b"$)K<AgyiOPXvjBg0iVLcuz(wu5^gl7ha6DL)fyk3*ug;W&VqqE(73;<8(QMVHHwow8Rv<AMR!g9_(0{C`$|zE0@KxaN!5JBcMexv"
    b"V6Xf%;x9U$860%C>yP0lCP`1-N!VOzg)4NKO{Y3py>%1a+myY4q{_6Z<`+m0_hx6VOQE#YvbWl8ePYA`E=x!6%W5jrR38MR+;Wml"
    b"@B3GJuXwa?-<0Y$so9q&f>fOKJEQ^&=xCghZ3B&wZ<ZQiB|#Zq+LfaEdZExJjko@qRw%%-a>`E;i5;7^j~T5vY|bPCbJWaZ=Bv}@"
    b"ZW3Z;JMYj3q{kzPL^%5KI5&g{rb!SCdPcs2N)uhDp@wL#E`4F?g*ju&Xd1!Ip=mYRvL4LCN$I2@kdO!w81o8Vtt?Xc@5(bE0!8i*"
    b"OM<w&{5Rb=_mw-+@0Ea|OuN*Y+{tE$(<cU*ZFbHHu5v#>4Y^zOJ0^ja%p(dGvziJ<#j{EQv{X0uvqVA#Xv4fz*J3jHrrggF@(<06"
    b"WrJS_J&Rg$KlZKq0)TBdr%pD;eEHFA`IlQ)Q`6|<H0Tz+gAUfrhoa@Vz_NdD`?xyvQWCxwoc)p2sZjL0&-#6`tu6*Svh=??G9A@h"
    b";J8r`xJvea-dIYuAqFQX1YJEFNaJV*_J$F<sR5j6E;;}&-Mk7jh*#F<_BvuMl%+*S<HCI_5z3_IAps^$?S5Cs=o1YsPgaB{<eG+x"
    b"%_{Qar**9BCJg*2snCGRvYIi|t)G`6&MI})VR|xZEjwUnW!E!ZZGW5TbqArRn6}zp)x&EK&&R$mfSeJ6x+|ujGk#UR%jam0fAx4o"
    b"L#p*NOQo;^aE$;2pL(+M=}gPR%22UmUxQIMuX3klucwT$A3Fqqscf*RAGhf8nAw-SBc&H*)4o25CnzS-<2g)Kaww$1aDq<(&+Fpz"
    b"=flx0Q^htDfLQ;>rM5pGlTyWmG9KdYt=E<AQsr31I6PDAG>p_b+t7YeCcithI!dw?r|kECDYbw>r{rFBNDrGR+0RmnLxNz57v28U"
    b"MPlHwISFfIW1UGF{&cZHwU=IK>mW-P+h*R3HAZ%mNmxH{JUsNw^j-x$CPE6Lkzsz=CWg;|fzG2#5kziX=#Rl};DQuGS5=sfs)4ZF"
    b"ZD-R0U5fuY<)B4ed(B1zts#`}Jkqv2Ddk$$r{S&6n5F^2{{!$Zv_hCjOT6})h)|>#&|V7@0P}}^=5oPAj+vnYDP3wK6Dhb8cZ3`P"
    b"L_{W|DQ2+(;-*omueIYWAwS03KnTMXz-}i67n9?8ZnMExrWylPamp|FytYS}g?jIGm&H{@k>?F6OuGO2w;KEIGSQc3->a1qEsO+L"
    b"uOjQgXE?AGZZ$NC+EQ;0Dk)yQ&>_t#N23Gb^cIL78^INj;TQ@#Dy1>$)O|GU3vPgKkvfu*O)hDou&Oo$Uavklel#<}N)}<13DF2V"
    b"JS9+FRcZt_>D@K~JUGf{Hw6JtH<54uE=&9u<F|VuL-_wdFter_(RwhmehZkl+pt$eYS7cBqIn#KWX>gT%*W2013uZeXvua5NO*Bh"
    b"M^j`iz_*BuR)((;Z-_np?eDWUy@)V0j!BAvAB$OoiO-oeNi^8E0DCQfT6k~kv)Q#p>vFhBdULm=YkvbYJ2=hNQWEHqOFh+xjtr=`"
    b"?&pu#rX&8*4Y9odTK7ZX&Px!&v<M=uFB`j5&1Ft0(OaiW_CshMzs-dYs-7|y&(G)`eRKP0v?RfpkqLZFmFwaKxGZkFiNhMbF}Hs$"
    b"`$tKituK|!YOOs$y@aIy=sS#uANJt7Pd^;ZMW2@$kgQEGxt?~65B~3NYwor4YhLZ}03ITQ=jfaG$M9{_xF}<hd~*Y((@?aHZ?0$6"
    b"KU(`l(H?K9gFv~C->FW*HFLA?CRZb#v%>!Xf+}ZjHOHR`8v%IJeUyd-rfkD3@rNSVq3O$?BAoj))AEN}H$qRo<klDB2F+%tV?onW"
    b"4u=NN0}W-^Q&|%<<gw+2TkgM(GVq`iI+v+ZB=TF5C8jD*ZdqBOOZ@<?mKQj|6!>ZC)^z_42%ifn0o}E!A*j&_XRT(he;@38LstR3"
    b"D9W3CiZ%OA<u!mKQ9?STBkEgIWam40eLc2jf9D5Ko6J?FiAb)eSfI|wxs8hriw4aGxaF1GR)pU&BqL=mvC7-iK)S;VuvqDB*^xEE"
    b"$Ue_j4r2KbXK_NNmhm$-Qv2N%H_yin(IfQF(9|0=BshMXCA-&b_aAn8QH3-4jgLn7KB4*#l7~#Z2?#xUJY;6ddA<UgxX+><889)l"
    b"1{IlU`>byE+Ht$zK5=$yIXLgUs28nPJmdSga3<WwKfI|5#&=thCl-dq<&7JH6LJn|x>8kr8SZHCJ^jO5vR(K@_3pf_jc_RJu)quw"
    b"V9aSU7wzD+&IEZB!8tw_UiqFfsFJ%n2rpk@j1zttgjWSth19B?$sj=8#_p<da5owF+uWzpF;5<yuaw|M@JAA@?)T~_NCLDFYzWF!"
    b"pxWbICWtzTyTituS0M0!!E>czKo}^@isX=L!F!F@(c1t-MZ0+yXiQf2CrG<W<+?b&y4|}EgKCp>^uR%`M$ceB5h2q+QWqWnk!4fS"
    b"DM>bBfd-5z93>VW_wu;1x4ekt`Eee1sk#hO9>xCaj#Z`%cThYT1vWGavTP~FO0}zERXd1n_9INnVT3A`*1BDqz29HPTzmUAf=`6K"
    b"y_Gac&4lUnJeCuf-OTpqnpEOKh^I*&>hvjXNKl>K{Wo+*^KX{fHqfWTXOhtn6tYB~3I?%EPM7=<@TMHH<x^}p5Li(Eh{IL~1Vb->"
    b"g^|`sfm(^47T1!52@*qc6*vxlAe4)An!LMNUIK@^M&Qyir5H+Epmp12&$K;IT%6w;>52(B$@2moG*S{x)Lkr<?+{YD9`4X|)Zc+3"
    b"TI;7%p$${rgBS@2GFR;eL8nsUD9k~Hnl7(S)w6#-*f5ZT`S8|Zcy0ueE#Vkrd01ZfwP}`;3F||+SfLC$Qjs&Q#+qbY<Mke&w-V>7"
    b"ZG3iDMIBhgA>Q)+D~9$SG^^FCZ@Y~SR>BY$6B0%xx$VQKouz>2-E0HgOEcN*dk9pgg5Ks~LQm>byZ4OM%;Pg-$AcBAqxU&<EY(+s"
    b"^%BJqAXYZ4K}({=qZvRW`0K(e2LETz-6GP0Pr$(Xf!R$;<a~`dr?EK)t?NudQi&+7yY}}ju;EN<qU<Mt9~~AUAm-KBOFDtgItd2G"
    b"7(B`3l3#VQoM(b)l!I;^47}3^h3AtR=ZIZ&^FQ8UOzh9Mxw*h4VV1$vdbn}uv~&^td>_|!EMqcxQ$XZ=to4(gOj(9X(!{l){E4HD"
    b"=%Zd=S&!ydvhLv}T;&cHVm4@tMr}x$w?h&e#8>b_snuZqqF5<yv0|vK3LYh!&vZlNxHT3CrFN)Af=a>?us+?34|mFB+%IPf;aPW`"
    b"BErbrQ+Bkfqupka{@3YnJ41nyiwQlF?yIjkA#KM!?AZo<9kQ`AIZ6o8Rd6m>4t#Si8fQ_UX&vao?r1sX^gW6LU1+osoVlxvina+S"
    b"3M1lGA{<2zcE8Q9>F9`=v70m5Ui`54co|)Yu6O#cE5<`pn`8@AbAnRgC+9IlwIyYziZVWAt5b<n)y$3eDV$?5sQOLWN7i9P+Cz2R"
    b"Qjgo-{jN*)PZz1Y{5ZcnWzj$2{uI%S9>&O@6<h>Rr$3^@5g+dTPq1&+X%Ry`I;81}o%Q|?jNO!VFAC4<LWb3jLj@&a!=lGLP8~>0"
    b"NI%IRanGZoVSBdPuMa+H1646z(aA=^iPt+v=HCh7+^Eb@QsG}-*KN_C^7Ljp^zH#g9;KqM@qdxqB#{7VUrwuM{VWfEZOcJCW98M;"
    b"V=8HB$u6uskeYjPH7SxkjElzJE{y@??sff}CwDm6Z2=Im^rktl!QZDiT=*WH_9f<C<%ln&uPKm?z8F-&aW0Vf<f{!1n_-YOaC(fx"
    b"D3wot9q^BpT~x{)8LS2fe~MH^_BQ}>IsaIC3zzm$37^Qgof;OE)E<gE<%Ye2uuvy534^P%*cH>{Wvy+UzIL76(v%}e0E(z9V~C(G"
    b"Ck)!l9~DGktl1?d=9yGW2^+8_^hv|{ccx>_+$J4?aT_Wg+L~H3;)F0~lL`QcZpK7O36zwVuo$t+GL|+?29u0&#4##1sVJn&*0?aU"
    b"3No|D@ytFQ>7x1e9OA(1OF06Xo=GOrw$lhZ1f95HF>JUZ&A>|V)UdKSo7g;;Z3}8<LVq^Llnu!A)fjz9&N7!Y)v|W>`aWis5x^;F"
    b"^()q>{5LQ{hIGD*+S<x+5@#`HYpwwJQD?l+=^1@+U2!_pXw-fCnLCt3<5c3&G8I!&jTG2dm-wZ%^sK!Rk?hC(z6M;}{41jDZIt%N"
    b"O3IKhzherVy~7w=2gq$)l`0s$Y;E;GB%A+X7wdh5LPH^{{lUG)2hidReh|m-6y$TyMw9{`%oQWR#npesEEx<jiAya|VR446jLI_4"
    b"WSr&NL>QJ26L8I?j`o<bT|@ye`Iy-){im53RcAm0L3?Ddj%Gdx+16Gnhm|d>mhIM{J^q4wC>YXfzSQC@7cS#Q^<w_dW+K9!m@4F;"
    b"4$(9DTM`*kTIFN`ZDAdG9eUZ~TuQJB9HTRQp9xIa6Q=K?QXBYR?niv9Ej%56F3NES2nb^C-)Jl30<?GXrT9hm-cLqxU90RX1EU+A"
    b"&icvXDUWY9Y%XQ~6PUW67^k&xS7<0;E(O;?*MO(|&%R|(5+k-}!k)OWA~oFf6dPD;J!C0LLmW<+bi~BM-@BX~tZ?|vaFbj5xKCq9"
    b"tt{bWD?jZy{hMHu7EhVIst5Eyqrlyk{sJp;(!8j3Q+iL;(4j*1*1fS&X3ipo*{4P`<*&Ye&?7_Z84F?(s{J$0H`#(}!?m&@`E-4}"
    b"R0gW+odi+KDw<U!0+5+$P-bXl`F?H%+$Kjp({T6}3K8BOt$UxR6G{Zx(oQ;>zA=C#qae2^HrX;JnGm)9O{gPRj*}Dants0V1x9wu"
    b"-uGieyxa^)D|ESOQ&qsi;Q5c$;CfaX<h8jDb?7aJb~f)fR>m4$MUrtKqyKZ$0i(w8RjRV&@#kjxcl4-T-UMd(nNprOAF0Sc6PcCm"
    b"dUasP(0m(d6Uv&#YMJ-E9t`+8!-wTnpIwi9aq|&6IBOzxURXafOAWNyGgNF_WnOjT$SsoX_ixXDq^N&p1z4)J#_pCJq+pk9XoSv>"
    b"fUr15s{B4$CF9DxICP52Rzpv<<oe>CX7<47c0x4VwqbHCijS0sZ-_mZ)t0kq&VB=!w~;j+(>7G`f<YtjQtun|k?)3fDQVhWpOaMu"
    b"x}u7sYklPyWwk?L(cjuwkGQpJC;4`uzu30F`y%ppNHrpt`ysWU{3w6^IjoFc*THLz#JD{EWRy6b#ea(<5vm;Yk@JVFp+3$jpxPB6"
    b"N1m~Lb~UNFGAk@7P#y-Y!{?e`CE})SUca+W3p$UOv4PyICF~8Ys3zb}1$NO>75C{c5&Cg$LbI)$;4E;{U=2+tug8>-bi;EiHH)mI"
    b"Ylh!#(Et!9_!fExjpkiVbSWEZcc&tc0yz9;yxpi2@QoauK_1;}b1Sy{nI7rqmJtau<#e_<k2|Qg87##s`%FdLf6m^enBw~zg!w(m"
    b"hKHNHDoV8|4GH>b1w)eRD`Q>Ki4u{6*|*=fk`GJh(($O2y)2<_dsZcPdJ2A)csT?X#0G0H(hO8QC2QB~@$Nc>?@w*3@QlzI<vDE9"
    b"Be&ZHQaqpiEUK=pS!>e<Mhp!9s_!+G(y_)iN#wO;`8pS~BWFlsF2$1t;_mzXCl=3+wM6iX3+^)9wCdyDuhaDD_YI%9)9A%X#*Lgj"
    b"z`PKPIcjiZN{XCS1Z8FYq^GNY%54`5azNUtgAOk6#&?{8^3vC|A|mT3L-jNSv4(SPTJ^TyN;<~&_DU-fqP85e%9Y=xo24PId0g0<"
    b"Do(ec$yd_D&z@dVdXnyBCA1l01iy>ynOFI3O87y=OWr7HA$dBHMGX=XN2<iBg2`d#6&562po3QItd<;CN&-9-nzyzaNJ*|P=PE}!"
    b"TAI|YLGc=+V*@Hywxwoh9P<;Jp-*KF#UVn1OiAr3u%g(Qk%^Lg8XDhQ;;OvFZ;Lcu(C|%fLCKqKLW5DDzohVR<C5c=S1o@kYBbtJ"
    b")E18pIw$dfT-UJb7|}7FcMu|8k~EQxln<XH-l`&yVk{yXHifpNU`Pb#x!)RXW0*|(r3=|$+t-t|FqCVOp)@y?H)z1JuAm}mSv>kR"
    b"t?Z^Ig@tcHCo20rG{Oyi&}uyT`ARLke74NZ5uh=d4)psF`q(%VSC`-ZJu}Tdu{lL6iR_PZY+Znz$8N6UfTM9i2G28JC}5F~r^`Mr"
    b"Sr?Dt7sfRebxUm%!}nL`u=I0(uKw8~^owlrX)!pquE60@_Z&}!oqgQQzEPZ|f1T8U-Mh&bXtaECa6U6+Qe8VKIP;+#xBP%MeAF?S"
    b"(e*1$3T2gY?>|CEnAov$a^Q>_(lAc2Y2$qId8eD_`7uI#?&e|=MTU~dWf0+K;N$%lXRHmAuz9lViOLM0<Cj}0I14TByJN7(_LG_<"
    b">mevcg62jNbQUk^0ku7wLNH1jY}vpbmY_1<(Sg~ab<9zX2_YuTXI)~4W@6AJ^YXCYTDI^y;hqu~od4Ov!H&;%jk~!CkJd?Gf86f0"
    b"XVk~RM2|XnV=r8y`L{9O+I^k2cMLE{mn_WDu1?)Aud8q;e!<euY8Ufr1OIKCznNLtI$X6PFV8~=<1!Ken=k~w#PN%E>K9ZUBjK~#"
    b"EbUP3^p~K^p=1oAR%jh5umHGOO*km#GX<&!>bMWN@bN_Y6Ru?MWYjxlOl;tAWk(C&w=ldd>I&BGAED{8lySkqg^bUANK*>7;YMXu"
    b"2?cYX4lR=%25sU`Wyw$d0}FDM6S~L~se4A5lUvGMlh!P%KbnT$q|usdB$J1O=xneHgl;aj_>=+tqK1l^2yKJcx(Gz`xis^DACYde"
    b"LB$v~9#72;I>thFwinK3S9SnQ+;ON1oRhLP&`$G(3q96ASBT`MOg;>9$~D|!G557ot_V;lJ73jF?!o0tVWp)3yiLFdY39G2Wc8E&"
    b"z$yW+yuVWC%gD&~(x9RAXmn$HRE!%S5{9$LzB?G&-tWDxOm&O)S2B0B#<+FH9v;m<zD<2LuB72iXIT9`II7ny<l8|R;narX3VtHY"
    b"|0r{8rpZPUy0J{EG?>}OnYtpJV2v8Q72it7pb1tu94%%cqY$w~F|T|$3JSt}svfBb>IOG9Df@y*Qw#^)8)-~v#;;9sb%{zyqzh7C"
    b"X~h4GN$!-D>7uS*d&1?9NyeZL54tqb%kmren_lil`~D};h|gXRe#lH2=vu0X%LQtnp&j1h`fzCl6^a~O8uKZl+Hu*byVeBGEw8O`"
    b"sE<~&B5<eO2}Fj*RV`!mJHO&SsSPAcM#`XbH>f12R>twXoNQO}@C<Y_?p%fKK%*q-GJHE}1ZG)i*E;RfD9&j-3B|01#X{Se`DDvO"
    b")pypqUv|w>WaKOI*kv8JeX{|FebtIBd`s9|SmTFhFo26v8UxeR=sYVO9Nqcp;1bH~eooLX(Gg46XDzGh*#OD|12tvWe3Y=N+LC;b"
    b"V3Y9Wc#qhz((w>+uJn?lz7JbO4%HiBqJsE23D24(B(79Sc%OATi29Kfqt$_jef6;==4o|tRVn5+JCI{@vc7aM{T0*`M4@WZrp!Mj"
    b"zV$Xbb5)(9N_85S$^ND?Lm!I4tS!hDd@$xqPJ`q+&UvWziJzj+0KDo#M;a}^7=7pU_|dXBT#Dcq9#E~$yRBq+rIJM#ZKYtgfFzyN"
    b"trVOM5-A{3BDiQocsXu*v4k(36}8MCg`-xweDDHrb{2}BKb*N^`o`0DvpI0F--ufRs(pvp=FoRpF1hA{z)ClQbvnXL(wE~ibb!E$"
    b"O!~Rl<Jf106N0WzZ=ffaQ8l2q2m17^G<C<?`Dz}F&Tw~3`tKFAI2dq+acio@if2|Fw!-||J{c?8pl$0kF=NoAp4d_*Ust!xJOP(4"
    b"8f`o895z))z%_STW|ySgr>^_H-a#{{ul$JCry0dESCmTVYIL=^Qo+}^eR`#_ccH=2QFIf1K*m>T)G>KvB}pd@H&Fag6lG}~X7m>7"
    b"9KV;3``W?LEHkn#Tdj~zkbBv_D>IxP0a_MFuFriUFOvV5M2EE~M+w}I*=k~be?zoH0{ge!A|jh*=p&CVcUsiWd0cR9;8@#p4~}5="
    b"5R@MuWo0UV;+WoeV^57ik{}~2EqD-=W0g-9b&(zlBHUVFQfn62t{~p36XQ<q5*b-#W2%B<Qw&J^uAtI7<XaiU>=4aSGSFP(X0(?6"
    b"@kjc@Uia&_*`&UY{XimAcxPp3DAn+t2+w#TpnH}m%nKTw3`bC&Qw`Ep_z0stk?S$Q$OkoeXwGk@zLCO8*w}Zln^)WG2VJVq2^k2%"
    b"Jeip>CcIDC`GITjy|QH3d37|tP3!hZg9>ZH^paclbgdo9t%T3Et`L)n!2rbd<2F_>^U<rfUv7!Ys0Y>53mAE>H~6-N9Jb2EOHPHp"
    b"-KSY}baZX|lcdT5q|k5L0Ubw$IcR5NGT&Zun^54h<sAr=GFcq~6$E?<PS8h{X8iO_uRbYl((hmYsE!gwBDc;t*ry8Ybc<JHh0Eq_"
    b"3`#=u#yk>nJdSq+paw55Y=grt5hTqeB*3bjHy^gUaN39T-yg<yQM+^3JB`3q+1fh8JEUk&|GgxKEgf4hKx&WQOpdzdj$K1BU)wH-"
    b"%gsS~Eo0YS!u;|o1Ern$*AnNp0^e+xvVLc&S4of-s;=YUjlkEc(^*;dI9gamM3?I`4fHF&u|Lw|$}Kku(I4W`E{u<@UDTX0EX_+5"
    b"aXn1qMLl>dKF5Wj+3)EWDjR~}GEo{Ft%YyCCS#qMVyA0`AuKs->*ZUL#HM`ZQ$copn5&o$Xtm{fK@U+7%t$DhqpBt?(VL6-b|Rs!"
    b"PC959GAxTxF}{)}^A2(|FEyo-_;^8<2r~~1O1gsz(68hl41K2uMnV@~LSJ!f!E3#;CGx%GJC>@*GgcYQ8YHuBNgdTX*!*GZ3Bti+"
    b"17%V4_XYV$$a%EYG~6)7CczhCj-i8N5PYvb@<@51!}_b@1mo8lKo=WHji6uII5yE?mSGTrD?)RSp7~C*9dFYB>UJ>S0y3Jqh3WIg"
    b"WYU=p&<P~<zY<DEZMJyL<XZ>mu%Qrle&c82#~6^m3W&|bm*_5pO@0)7=y8Il3e36<<h%Vw<EBL`zO}3wbP{}AlH8`0(qll$O>@Y>"
    b"J=@iv$VlU<;Qu)N@5_r!9p@)u@g<7MY2EmS3hzm1gtPv?0{9kBb$!hVt{o_}w)=blrx|!{dA0Af1L9V|A7%2qV#vBM4}^x9u)J?R"
    b"Zc5uyac~5WF+d1aC>iWW2Gj}$<Kxh{5r>MP{p(dhMW_)LJoeg|;^BrnV#M<IroCGJO#BMgwpp@`c-Xad-xI&V8Qfv#$z{(cB)uq~"
    b"m>}|lfHw6k!{;TEh*K5IleX2X09#?p8yOK!&ojb?^HFX#U+>S96nH#(&*y%G3@9&e(pQ$fG7=URC;zD1M-g5ZDXF9=9J+<n97$AQ"
    b"E9!4GjcI|sMKcz?n`qihe=R!@i@HZhxViopH1BWuy09C0iW|^RlLli4meHnM$xH60FeE^(6^Ec#&rs?^ToFsFH0^#DoTIu5Dvw3M"
    b"WpzFBAapR{$$Fzvek^FZAi{ws>-r<bKU|mtjn7OCw3{v?p#4?xs+}O+9y4n!LtP^7`uwu1itBS_@^|p^<jy*+4@Ph>35gKByp{n9"
    b"`jO@L`x~*(#V8lV*>ldpp4BF`<w*~yzPQ5T3be#8k$Q}<t<?4*mk;Xu9!H1(kNaWlf%4MbtL<p3IW*+<t!<K>wmL)@|Jl7XoEm-9"
    b"u%Q5F!DXOdV(D+5Oz#Vbl_$>+a|uvOuo7s?Q5ZronZMpl-<VEY3tZ6(99w~qS-|NRE7sRHO(QlaKLEP@u9mi`TpE`Ov|I4N;$(Wa"
    b"Dn3^uk~*Hr`a_fq{4bkQo#x$|7WP=-ce5+H!M$C77?2}@K5;mU*uuY#+fD!AKN5|v%4$IcyCk8-79uT$gnMufP(-l3FlMCIC8oUv"
    b"0AFLRk2zAWG-iM&yC{DQe!j7`TC;RjbtaF5-(DZb*Fehaw@|>*X?Z)jN!owpzqZOP2#&RhP$DN>Hw&P<&!t%$ppc2bQjNvFAey40"
    b"KvELwO(H22vqHBMDp3XrH|BR3yjsb)Yg(8gUslT{7u@|7EWsB_S^yMw-v?uBfSMb-#aNEVW!UA-0^O1@61}2pgFGk^>0%jN%o)RX"
    b"+48h5-RheIdJgAQn7@v29~+CAA|kmsBF}Vey)Tx5$KBeDAyasc(wRSE>7yB~rSW1`x>hU8F>W`dA?sDUosrgZU%GfvKz!dNjyQ%*"
    b"D*vdzz%~nSdAi8BI5v!{nD%ovyE&Y2jsPwVSmY0DqIy+>`e%pmU`TVtlqVdLn}?{~cSF5@Cwb&yZ;wxs=?(wmavk#?<*cBI9UIYV"
    b"jINgw!TVZ~fxKW?eV58HYBq1qeLzT_>2xlC3*p{Htbu5QrEp@`PVMjHbu3^~RLaZwkxgbE;MeFta6|N0{l(v8EdC-5g$4Pa+$h#Q"
    b"%}Y_3S`{xbx+sGpBEV)2r&3*qR06uar9u6?$G(s~E}$gP46{Svs4%9VkAy4&!bsmN6R)dg`2u7$c-ifoFt_c2=?>8TA>)zWVN7B-"
    b"q(UN5Pu+TTh%GUyoml5eG1G7<;*p?z;xdP#!^-RGtdt6;HLr{}+L(RYx1|Dcc{2o_IXADR3+1?pfZkHd(~B8TCE~iQ=hicZvzBbp"
    b"kr7V)rpQEC*U5nQ-<8wdNSj&oSp{A(1!SXp$y9VKlB}Z9-jr4Lz*0iX=)61a$VMYNWR(<Fn+0|89+`{~fMC&R*Q*um0V-%s<)7Ch"
    b"^(jhY!Vk6{&>ApDV;O-GD>E(-ugKRj*fk2YONCK%3?C4l7eLo6Nr{Iqd%&mYvBV@1P+1r^AEu^USpU&aCMi4){I67HvurHsrr7zU"
    b"VqGza$*#z?qD4IeGuK?^0~W^1jd`OV&(p{VZ9TQTGa96$iEB|XF;t~$<JnU;pQEoo7i;(nbQrM=MiqFAQ*spzmLQL8JhjS(vYf2c"
    b"bu?t5Q8@M0wINar0ZVtZyqXj0c?TDoKHW(-7NF)-FLSef0n5Y$$pOz(1V}eX6<|5{L%ax%JYBt)(1Sm@!!`Crt{N>^5xF)9cj91<"
    b"Z(GNd(a6<CN_jdsH_5fGCimTKN(|H0PwB~i6&0%VB#HIvR#pWO5u-od6W9o%wZ&b-Fr?v2eHk_=&yY<@;c4l2*Px$;utEhbPsJa)"
    b"zQ$D#5)P$jh`JU*(OaQ=qUisfw%bwGwNs6Q-~kl7!V*NjBrrKEc<n?+R^tf1H-?Ro6pOsiKVskxupH^jP|JeYw~d!_ks|vnpp*4B"
    b"PfgD#026R8789f#xin*7wI9^**!)&C+AOc5UkYw^+j%3*Yyyh1CQW9gO({}W)js067j93_u%QZygs*`gAlJjCvj3esRvWv~pq7~5"
    b"S!v1W7A_yQezB;#_L?YKgMq|9U<N6i+87Taq~1(Iy+Ud9yU3IKN>vs%D-+l%T(~&?Mi1AS-ftLF)z!&u2&6b0Q|y~L+G$Nr>pJ`L"
    b"6P-n||5zhqjTvPYTb?MtlD$6&TnKM+E{PMXriQgkt6rp=)S_}3`sBImjvFx2O$KIO%*sDi3QG!FWz!qgx>0<#$HH}nv`pu9uw9OM"
    b"gZLgUBe`rA@MWKUHt!6(>*pZ)(rJu=7=c=rSdTgNboCgijRn80HZ#RmVb5;n$_~VPi$Lgzfg+Ag@Ct!dh0ZA$in>h80t>>Z@?()u"
    b"vph;+pIkOS7(#(L5*=?$XOQ8~Kb*ORnm}i8Z0EiFk*qh}OF!&Cs0S#BO_9yOOMtdzB`+K>dhoLkx&^1{h)SAbfE8%@NsTi|OeyZm"
    b"N{lm6s%o^3?V<DT3rj3Fw&FspDfp#O))2aO)J3q<(%1?&;!x-0YG*$ydWYo`4}EL&V=xGhy4m1r4z<De<-WKB299pC1k{loNQr;v"
    b"iiOfDEqrUyT-+4Cp5iCmOHXGj1`<j2Bgc<$^ICFP932~WfXKvW-+Za1?8o+&j;{fO@5Y;>w~pU3Ljg@ZJu*oHj7OA}+h_8EI#gCb"
    b"o8_K(-sW_ALZhTsSi0hR!0-)fW&lrum`BBfMfP&ESlw*&ixjf<EZKR8vO)nqB6$^$6ZIYQ=os+8uFFl6<>dv4ile_a0WSWghcKF9"
    b"StsP_S1$mr?mi}SX(9s<O|YcE(y(@9BW(-(I)ZetWBrt4qRS)+&AL@J@I;WIy|KIPJ(ima0HZWF0I2vo8=E$ahY^BL{5V*>TJ-7g"
    b"0*atodGSSQx^d4amC$73t7KMr0(%>qE*?ylddNz`W8hxh3esBTBOWBt260jbWvc~7OaCW`YG8wg0%(r1)~r_fQo16GD@$@JV$-5y"
    b"ilie9lOTz(4<s9UpGue&$-wk!{qI6KEO33c-ogty0sM-gl!e?i%-abXi(<_qRY+En^a93&Y3c*LVo4o}S#M5lENO^4c4~wu^OzS&"
    b"^rUsr$c#rvM8u;x4`#re6U|~qpNSGjuq;fpW^Og>jIh36MoCKQOOI_556JBVgPYG&H-2{FBu_5X<O!wq#~vQgqxC~D4H~R&I)wup"
    b"*yY};3wVdbxOPRPxxy`n-GYek|K<Ef7$C|<h;u!Vlb(pM{layfDrQ87o9Snt2vNMrSiBvK!J)!~>fRCZMxiVld|M*q#;s0&!u8BX"
    b"woZ0vEJA+=KXmkH8QIOB&xkACJS$I`N5A-R)xrAoKYTH9uKreah49uJ1XkCAu_o-#tc9H{hW~mY^(TCOcUr91CoErP!TV4b)P)3O"
    b"kBn!X93?o<UXP4g!{ua}l>j>c@wjy=lZtyLyyH=aqK6aR+QzrERbFSINX4NM2u-tJ&QC%W^JZkgu%{R<#21D&Vb&O3RKGJCVgt8s"
    b"Ihr_My7*h({!2IIl!80h`t++n)3sHyFFdgxHL364h83SqyzTGVym5;pwnoq56V`_N02t6?2u?n5YE+_blFYo&DN#p-YYU9I88%E%"
    b"=8?`ql6PxqPI9Ux!U71KTz4%>|3j2@*;*9oJ<1ykX@`(MS2(xqd_HJR))b=5dVudIQho{S&_=YPi>Cx;Fwd4urTxFr%L($oDRZxM"
    b"mwy$gm+#`sY4^e)v}@%Mh{qf|>qOaU_tn(qfXLk~yyu4fHg2AClOu>HXiB<Uq>%>e!6g-Yi?d7LOr3mZJcLZX8sk0OX_bme!<07a"
    b"WAw=HQbDu0m@t174eqbeRJeKh@W93cG5$XX)d^l#{Q(lG9GDqKx#%uPo{+j#l<y1l#*NF4BRxXzA-&L0RCt}NR^ZU-FLoB1dxeZ8"
    b"A%2`b_CKtC?DEhD3-A*Q3t(r%AGVM=j|%}FfkU@q%pFdwat8#^)89eXSN2rt3(OnfG@Et-G)=viAz~s55k)zTvk~4o&7+O0dTZ&r"
    b"@$@+dbgj};E#D(x@k464MnxNXQpceymIX$Ql{eR3Jt@(9oOK|zGUZg@{t%i>z&%C3hI}<RC_j_KdYLgQNj9amos*EE+B`5swGxFU"
    b"!5zpYL{E^!O-qt49dd5A*;+MVXO><65FL7(2b>QB9Dj5RNKT|>$gM||!(?-@v~H|-xtYErh{rvN>)sXMoWVhG?{@A+aep($*Lte<"
    b"Zwme=0<k1Bq^^F5fYXNrIt6Y7RQ;UdKjF6tVRshblGahE^%B4iPt(quG&Tw=n1bh^W(QET?CXQ&D%W2JxOm8@@(W8BwL?_<g)h{F"
    b"{HY_m<P}rf`v!-MwH73q1Md<0xY+H6W=Ju@lqfwdr7pvgdJ5VULdP&&9dKGIa@MD>5ukTrB41wsJz<QQT6fA}0{~gl%9++~0hIq@"
    b"u<FjktWOKAzrqz4^PE^1#H~ZDZk!~O5cDzVFB^Z4Xrk>8TYvK8^GecWe<R8g>OVx{D4JAP{o#5aN6}gy>z3*_T#FKRRfW2$n9Mxv"
    b"Z+jOsFu|O)_#Y1b3ACd7_z5PmG&$5JdYL<4m4;YL?3_la1vX$>CMeb7teh{B#+e&qGXz6hhgVyOH+NLyHtm_ItSYhHixvRxDZw4D"
    b"|CgQ8A%1dF$KL!}k_cG2fGjG3t+!uSuMS<sEl$GhaOY+;o!0#qFrdUstSlQZ9G=N8IJJ0!3qcoM_C{Agm}llPk`$4Ve?nI2obAX="
    b"z9_)2eCKlcf?3#JOKw_z)nRydfDW$UWa9`jFO({QAYX_c*<ZMHLV58)-qM>`c~BKnS<5Nm3SlR%P5mP{I)(5KpAO+}Ch)w)yzk8}"
    b"69xgxrG%&z2oAwLk-d=)kv&Gj=Y3cwRM|roj&{A!9vOeP6>`E(otoktoDS;(;bwq(o%G%<M9rHOo3YZx>E?{rpQV~`0BpsN4NZBK"
    b"E&M1x6H`ir^E~mGPEMr{wT<|V1^F+TI{-?c`@ci%iK|%9h5zIr5XMeVCS)+eBx0RC6r8vY+<6Z9+(suZ4iLC)L$rJq%lN(&Vm^t-"
    b"3j{xWUAG3{!~ta20S)Q%dydRMVd<M#U80ZI6+5#U0wzG(Kpx4^5As1UOK*8{`ztq5B@*FUrC{9Mn`czc^jLqtk3p(oo+Fn+L{|~f"
    b"1Xc8#Ijh)h{;hTW_+hkmxu@67LlK^|)wfqr8YKoU2q_mw7ML>9X_}MIJfsijgs1UP9gUHqOn+J+6WWM53k5PGQOEPETa4uYkT4kQ"
    b"Nf>Sev$ZOq`3sBwN-vsH6V#4A<b7AY_`vrk7&Vz{8whGaMvLgxR;k<VKzGfEI)~sIM9BVhAuw$CdHG2CPD!>cqv>t+vgu0sjDub%"
    b"o_Wy>XW@SeE6tuux*(CTFrun;{Oq+6N`@xzw5<q(Fyd0YT7kTV`jd=)u?5NNAEcw&(@R&O!VgJs9a>K8FpLLQMF_!IGYP{ho7C!b"
    b"#@|{*_!83&(Pi8RuM2@3eO$>Woer~eUm(~!1i*XNn*iWH2!zaBg0<%>0Y76NkaRs2%+KB(Kf|Gj6Q)EZ^1E$jJM=>60rv`^tG^%8"
    b"Bu5sot$uMomFpB;WP!K)QS2f*`l2RC1DHZG2Kh0Qyv6K^bTprZ6M5cX`oV_fT@XHYcOjoY0fPW{b300A^FNM_ip+ub{i*0d2y4bi"
    b"isDN&9-F4nk9s#OPb&GA<x|1?%*C2l94giYH>Z&5HeNLiAL<5;-v?@RQPdzBoTXcm)LsZ6M2Z?rKss#r8!?)C8AbR4u96Xu|M#X^"
    b"L@T)7v9mRUUC3+7VFk!6^_`6sh6{)Qdp{kC$`G0!E|M&4Wn6|RKmAI6L*$wUo6T8j%^T(^(~mLRxsoW>c=$WeEeAsylVB(#8~GN}"
    b"76NG~LJjR@aH~eU!04yd@9W<0uj}^Z7nyC<h`}yL(U>jpEG!U4upi<e(<w6{ZZ*~QpVp&A_3xXZzsPj^gyX9X-;sBM8w3rF@4iz6"
    b")k>P21iKiL#+bhMPAlhm>x5Z<W7_300$XBQc^Wv{-(oc?Mw3M1eZI%1WMV7K{W7hzOloFefn(KVJX~H!UevQ;V-8?!<NCS``Vj+y"
    b"N1SDDr5_z~QtL8ey$~yHDGh<^DyxzFW^aJ6`efbt$|HKn>0ch#?yJ=HappjTET_&WxJ^2!u`TC9)(t?b<i~mUUg8JFKE7V7I`Ecb"
    b"0pUI7Fu4vr<N3IKO(yRGL@e@tyBii;+9Bve+d>pHgQlMchP@5+(Ssla>r8@uS58b_^N^31Czv-w`0fYI#~=%F&=ZfOmo1?nN#K-_"
    b"avt3u0SrcWBaHZ)BZj}WTG%bOfd?EG*y94O*!!J&E52IAyNWyFBRVWq20nNCz$yrH*E|al)V*?7?Kh2!Ww$FRi1jNgg8u^$*&#lZ"
    b"wtD$galL;{5t-hfTZysgciESTdy3DV&u!H3Rhm)jzSayLCNN&nHFX{>3(a5vVuO}x--}7@wtr#6E+}G<h$qz|SWt4O|L{pLl0XA7"
    b"*2k+eIzQt3`|f`@2+#~)^vY1GDuo+<1J5+R+G4TM|7bwpi-wbH+@_LH-|pl?pc&KmfVS$UpISA4mhJ3+z^-&cqTx&|HUO&`NERN6"
    b"n=dG9g52+=IZ~N_(WT1>Nf`R-0u@a1S>Hvu9hBm1QebR8?L99Tr05n#a$VdA)#Y08X`3jxGP3ANtajX*KMg}j3x{G6S%Jf4dam~X"
    b"4JCHr0W*&Ijszed8cZq())#JFVWn-))DGE0kku9-6e>UdKTt528%4iPYY;gdYuM~f_tDK$`|JBpSPWGaV{wcM9wGkw|El<_HcpuB"
    b"ewb%bj|9%b`dn$*p&5}b`mG1zfrB%(XZifAjGhcNCFH6tx~swjfQvU}^lXNIXu>=Cu7T=M=6%907Ssk6lIQxFArt5!tZ%L3Oibfy"
    b"$Bn>mza+NcNW2I(!Oq9T2z6YA?PIffqymr*d!hGj6*3q!&Mnt%-4y{uwTlPuWWsEh$B>3f!G$1D1Y6R^lJ2jCP5Hp<am!Au!29rV"
    b"iKvX=Ms|lbdO&QcH32fT_>-i?5+)lSh~D1)ZKDtzV*`mO^Z0R<aM&G~eWE%%LZdkuv5>~Js%k9J946vl0RAD+6O&vgnRIZD84m^F"
    b"LfxZmA#L)-*C(`Y1SRa*7gkE8O*(-?RVX0|-B2!|!N9EK>^h_~`vqy|M)$t!^I6d9P>;aI@RN|B#e(dqb^2gh(bTcOb?%aBT-0-3"
    b"H8zxhU}+j%?jL1o$RFEe!Vq))--c8#b__K6*t|UvRVlYr$&m_3_DTm^+eFfa%=VnH=+P+jUqp^yI#Z3y5pG?em>|B=?29yawaMBN"
    b"ft>ZB0n=G@HD@i>$V)$`e6`8UcgV&PYI!?pEl9-)h(sZuSBwsQxfIjUBlD=FfWxrVxy-=e9;K%fZ7yPa*zyn_vp<f|w0ST~$r$i&"
    b"?sv%bGUHv(#`rVw>F(>trFEEza6iLjx9u;yj`4GmAl&BN9C0Y|c6<!$5^M$j17+BLfb8-lWXQA9*byjXR{lux#;%gN1lTZb@7)RH"
    b"uDq@BqaSHmIbqYd#`nLoG0+QX16o&y9_3jGZ(Ql0=^L!ewwut9r%Zn!&ARR8%+byr>eG@DY+jcol86_mDvhcMpevx2vY<i$GBuTH"
    b"Jpy=F^3p&?Eg|FIC6j7orjroL4fL2d-n=B-K8qeN=!aUukDjEV=fG4Ts63!SS;F<fhF!eG1vjOrkv0`TgPoB0$FhXV*jud(1t%Os"
    b"BTZxRolN_43m@bQQ9s7FuctE;f1n63t9lXk=AW&p)}0|&Y7%Sk4wMt6VR!$qp0qf5PYqJ5Fp_gvTVqQBbtobW&IwS8iN1XihQNi4"
    b">zx3+WNs$w`1FHRq!9QAOFm<+a_mEibG>YqGH?s4uB41=v2kbmp1PDOvWBq)lBIBWd(!pYpTJgoiQ<H3FnlkdrwZ5}je*K%b-x)+"
    b"Sh}Gp3i+ewHF-o5Syc<o{=&JR&kk$N#F02<5(MfYidzOW<4lB$0k=)<Hh>m?2Dv8Glc0z||IW+)%z~tcmI%Bv6Cs-o*&fSUk#Yyr"
    b"N}-LXd@|a@o?qe&I6u(q;zmS@MR&Gr-_N>i1{BoYXAjM-PUJ_RGeNYUy`3m%ClAQG^YT!=XPo-S{P_!2XJ!cjQ(yfKJRz_Gn!a8N"
    b"1t5V7xup=q1+x@GqRk5Ab5!`%#azyD{^JYfZK$5C%4g`uIeJl6;{v9BYg&c~jTBo?L&>=3myloJ0MG8DPu|-v_puKRI&gc|_mY{N"
    b"LD94=wi#FeYSb<25@$vH;SRq)?>3i&m&i6$&jLSe?r_X)ywMndiscAF3{@Zv<VUwkomsybr(Hn&t_8jAUoQS-i3}Z3_SoK5>9Eqr"
    b"w92VDC0cF$$<WLX@oTbDl9g1`oy6igBIHU4s-({2@1pxeH#n%PY$$7Jtz5{OePTm|&CBbR#G3+Eqip+LAyr@mN)JkkZLMYYu7l>e"
    b"T4&lp8R`<?lOsbFP@4ha^gdri@G`-{RIs)=MksQjtczRr<E3Ei5wu(~ZDO}Rk-#5&ie8Ye?LT6KC^$L6aXhj2v%V(B!l@ljWaRXh"
    b"j&b18g7MZa$jtm560m4vZ50Ibx_+6-o_yQt*VL1v-|p+s;82I7B}$^=2RYZQaKFb_k7}UBcrI%tFb4|kE`;pCmPtc_33f>EgR!VR"
    b"h0+K0njmv*IwpJ?0+MCuRVu~^v>xeI1th6?ZWt5I_h;nNCBn}2Ldo=c{-^`Zsh@w|GiViXlzLLl6j*0<d6_Zjd6&O?kTQhV^Y~VM"
    b"6yA_==F7_7N*qgDAh~K1q8ToEgf1~lEZ<kg9<raW93LShwTk3x>9^~;Q`DDVJ;HMz{&6{<zXzjCqq~%|axYY#BqgNBKDO=;Nv7U>"
    b"W<>eR8RwTbIPwt4EI)E}A<BhP7<>jT9dr_74m*gPdb*MYUG2$s>uG4H<6F$92?8GJZ+UiDs-)0*sz$d72snQsJ`+W^%x0wIN7;Ct"
    b"X7m7aVuhPMPX03t4M5A7i+h&mJ3Lu)l%66t3eAW2zfE|6U_*$pPOzvrgQhA*W}@BwBeczXhx_Bq%l-Bqo5xw40B8z>xV%w!0hUT^"
    b"S8(^pV_m%iHShb@$?&ss7a-wE>smbozQfNLtEOH_-|llqq87_sB`joX?nG$k^|W_?IKW~ACJtA&;Weo|T&fylQRQOZyI<u4!FA-R"
    b"5MYHpT$1NHju{RDk0)Gb)+xW^P@1w`>g@c6Y~O#ubn-I<$_T{D8#@m1KvxWeO~yJkfWj1`3xPrJL_PjYkCaCWjMnsJ0i`J;GJ*)G"
    b"&Y)HY&uRZ?tBEL1PSo(oq+wAmm@+k=aL<<u^ZRR?60jc|bn5A3P4K)-RrW>ZJ#t`3BKt6~DsSi`{o0%O2@F7Zav)w@h|^4FYUUwc"
    b"d7{yd2O?#|jh$XpOalLoULr$*GO*REBV>nh<}gzIomzPELo&D54FQ=sz9taV6&3i0GCDsd&8y=CN|j%AP%m688}^w}0zUZ|R@n0@"
    b"2%G-F=v#$Tix_7}IHnx_Mej8rjdHQ$&$Mt<ARfB6pn+O=98b`940nd*C&ghF0KAbSlQcM`NX<O99NB2oNOFJz{CMDC$;mmL9N=t{"
    b"VW3jJ*`HC9K3Iz{Nia{W9F&?;yngoEag?+1$HghE-gtjkYJNp50ajR?jHKWA4k+YEB~|;~%-!k&+;jW2F1PFs>5}B69=PFCJ!iCE"
    b"P-VFb4&w`5lMT~H{))rkmw?v(p(fEOASR@fd6$Jfj(mAdei*L#q`A@w9ZJ)Ck+`}c+*w197Nx;hrTUETWJVYVf<=Q^14PXc8~pjR"
    b"lNgSzW_g93-AialsSbvt;E$~RgHy`0`Y1tm>1{_RKH8ad&FrhaMz}nr*TP1v4FK%zFPPYcgdgMYzMrt_7l7bKI$X+e0IOw<7ySZy"
    b"nzV2)cQ3cxPuF-apa;NH=$DnBGvJ%X2R^S!NAa<uO=EhcH-Rc`y&Q+*{W-JWgKr_OwHWp+HaY|hPCr)pC!SxEA_7_y+C>BZ;Dk)J"
    b"{|4U5mc3w{O7Jp!2`J3{0<K-+%gU>wk>6kuA3g=s4^tH_A60+-76y5DSh73V0Ti-L_njbOX<A$Y(pJ9s!ib6$>)T*`Cb1xF{&4FA"
    b"DA2koUd3k0Q|IZ2pyQLUA%LUn4{C?m54?QKz7L93fAZ%qWfikTS`!G!_9iz>Nj{|D<HYVpUSM~$jfE36po!wIOvuvvhD2N;Xl{hb"
    b"o>UC^{a16?`GY&HHV1f&jq>6fo!)0lVMEZ^MbI~g@5ltpzfOAO2Aj8JP%`w$b=RXF6nF1iH)wTIjULCeN>%!6A}TQ()jQvINnIhv"
    b"XdFk+QSV8xHofffFoCPi)5y?vK2sgaM9fo+Ync^@@zx`i1iu}54n8;;KMWM~AG!TUJqUS3_srCJ=v2@T%#;mekoHVer;d8UHAqz#"
    b"Gb|hi=7xt_PSPWFvE<ZEI#H>~<t+ET+pO{a68pggW4Dna1ZAy>GJAM$(~+Cc22Of0vY8!#^?g~%M2Ddbr~-L-I$Bo$b4qcGRozDs"
    b">8D~}P|?t5#zkF8TF|$3j~IPNjGH?27NFW~jVO?c3$yZs^SneZbEj{MMUmUxiGW@Gr9OJAljR7^4}-n{n#0_|Rz>vMgYSFn=g`Mu"
    b"e#>dux{MIXlM{?-fGk5797W_;2Qo^gbd}x31A5S<Cjqv7&)+_WinqQMgd^@5qB8YyS;Uw#9zT#~^&=a-b3{;1OQXtk`WQ{fH+*Qo"
    b"fK_CO-HB?P)XU%~^AT+{?_*ugLEpd--CV)DPd@tl*|qj)a3NjllnaiIr<n`H!TM6Af{ubQIyl0n_!(WlTrY)_%kzEbTLf+qgWD0_"
    b"m4jxkBSTR!k~|gt@;$N?!bo2XW%u7sST4Jl_IQKvh~F;5O{!Oae34}|<ZW#4V+rr&L*f<TpC<#uZ^{rE3oNGmdp}dpTQo-FpVW3}"
    b"t7tuEICg=)K{FvYc!O4WlTF6V&Cku7L0da}-Zq1igx$#yE{baMoW!8J@JRpMsEdOGBD&0ySA0L)x=itLMx0OvW3S`eHxN6oFOXAa"
    b"tp=-o_qParoQ89_?~h*9VM6bL*d^v)_gBw;rgeNKd1Z$#)nsfX<PUmuB;o)H_h6+nvbS}K<v*~kKZMFZb$1HH^gLexeZf@?yHVei"
    b"E~79V6-tn&GE6mj>GEYgT7ue?vgggRH*k1khH-}aUIc#2@bAGQbK2I!!FaVI&;zOlFWYj(&;CigpN#aLZ8Zfi4N;dce|VS9^dW)D"
    b"@%}qDzyDo!Z^YvM{rcS*WKAV`It1-QUV!GB-{IfmrkiVN&CnowG|If<2D#>&r+T3o+`oTBNqLo)R8PgUb^R=jXrg>ONW2bTx{Yxb"
    b"yem&3z$tSATsOSt180-aoOAB+vE0czQeP(C|JLjw*Y7z4b{+2MiW*>q$b*ox&=-)|wnF{nDxS+GDB=A{a1ZH+^V&sNz@hkSk#v@Q"
    b"g;S@+jU=Cmx_9m8yNlAq7XnNVN7&>$l1$&RC+?QdS-x9-GTVQ2aou*`*owxpz7s*ttOF1{j>Mf|0hZ>nhGiz$mYi$7%2YGCPMzQ{"
    b"&u~UuQpR3EIKq|y#Z>L#CtJq2Pimx4a~5w^D2zXG`BpI^00ap}jZ2gNx#Od!;EjfX&wD7iW48B%1C~DSsByaWMmT8Ag?E5LVLd8Y"
    b"LT_SD659|8&4n9mG~>W>ScD+cQC5O|_0?{;*^OwKx-+k{#><^5PLAX#TNMreZR3nj@eot;Xx5>r{U9`14XXDDz6Vpw$bND#r(_B}"
    b"m1y4IE4@;#g7(1p<5DZG*j$GezG=2Lo8ENe_BsFG?SxVFFi-Rej$7V096VU0R7>$+3IsCl)Of4R-YH^CG7P@YZ=vns#I5u$EzmBY"
    b"dO`m*4H20l%&82nSAc9{eTiAFpORF$@KyGIE~6;o^Hxc|%$)diC#Hs;$|WC$OU0$(*ES+Hi%=1E&9zxvUL*+X)EAi6l9fH+2MCeo"
    b"&rxVc<VP`QBTQ0v0l?til9FdKOL0jLROfG`*mnJxroH+tB=A}yjl(HP+C<gcS@2Ic%YzG0`dF%@?XmY0*_uyb+B(@)b90&6M1ZDI"
    b")4^giI?gwHBFVC=xkZCx!Jbf}1J0QYA}9JaQ8?#(U9S?lb>K=a&GG=KGJaGe<Z&gLa*2m$1Li&MJ77%0Ufnw^@6D&2)3xAkKEck{"
    b"Y^1o$TMEq{Qo^V-!|${{H%zc{s-gMhGf89efz}yqbFQSie_~HkuP=Dp7)ppngbW4VCoVqoLtQ$;Zf!H1nd;MA)neHEkE()`(ara<"
    b"ygsuA@JZ(~C9}%}?J9q~pcRRm-E-D`#h}Zyj)jizhi6ZdD`V6QA5@;Z!#oUg%rVuxo1fti!*z4}e-MQSD9>GhtX)iiMje0VV1w`h"
    b"gN7LdMSdxGrT$yYme`Fp1EHo4T+Oq4L65*>QG5Ks!4Ub?WT)HA0%cX~!ZS!=y1yQAki=>%=dgYv)b^D6W6%2o_TjwW(@x+2#8t$&"
    b"w@Fz?7X)8#^$bX0(=<)b{T@_(`$FnU!0=1kCFNOM*oe8#)#sRfDo>IW#5|TKW7tdAmw~=!)Iz=;hC6!UvD#Uegvo8XP^r=vybmLj"
    b"_{YH#M4FCG@-NG*MPMbKf)MM44+3}xR!x^a_zxJ>TFPg84&cT-wV9~LiKHO{jYOyh)IugaIjq=}$FRJb@pQzW<`D8s$r&0$e_cYl"
    b"{4;Q-!((<|$&o4nfk?f?;2T37l|E@S1GOLx{Ekf6&{FPdxo{HfSmnz5C}R#s{<5=viPV5StHw!}h1U?Tt3As!+lV)@n%n)Xz4sf5"
    b")aArS$iBDeRrZXp^7wNKXx%Lnqezn%6iZ>HZ8f<a0>6J;RdVnU=J||O&qfi6N7w)eF_(|C>{q?@89RK-g!3|L%&(%`kAk28Ku}qG"
    b"mlJNH4;4TdH;X<U2yk~l<~%nex;BWdg5_39Va1tg=``@Q8Dd?iz%%5LXAz!yjk=13;QECF?WKupqhY-M`LnZLQr~TOT?XMGKDa^G"
    b"E5?cjYdvJh79QFV+?o1!kW7woxo2L<9gfaHqpamL5H7@w97H!m3niL2E}w5Pq91ppzb@+SRjHV}UL_v>GmR<HM^N#d&z9W{w6phr"
    b"#OicFTI0HGMvPF+RoWy&qqBHg;<icB0#;cj86frN4+!B)x>X8_?9($1_Qb)C8TFXT;_joyu75L~Y(!7<Z!fffB{=I#IF_PU)|HWD"
    b"LvlMCQW{vFl$|5m%=h^@459`*!R)ZQ62=C4Vh)ftwN9~dNn)Q()_`zduv$Dfpu+<eL;Wkhup0T_F^>mP&B~>~)i=Zc?=&r`ErTo<"
    b"hwJb21mem8Zc#kMChYNx(5w^5u4pJ%J{2I|3~Kv%u2q8owtBC51kpEPu0ljyNK3j>DBmGiaS{ewj#rvR1dc<_E2G=B7Eu;v<|dk!"
    b"STMV0UbZ9#K-1yE(>0(JrCyK1f({QEQqVgu4x5N-)ME3sTH8QRtr4-5ox2rDCV`xKBWbS3<B;6Smhh2Tdk*R-){vI;7IF*?MW>;Q"
    b"(sF+>r}^Ql9Xlv6kOxC?laK3*zh|(XtM-8<{@Om;+OTmSfcwdb0^$*2n(_Y(1Ok?kop*l_A$gL{^|(~z#-q#U`LpvXPK=PMRb`gb"
    b"&-8>Vfl^Gn@eX}`bqbfp7x~uAplW`j^yzoQ8W)kJpgB|&C8SswlRJ!?2QUYBTyk48)0syFP-2%H?Q}Nm>$5^2OswZ6e83+0)GMOR"
    b"n$noz4f()X&~(cmf)k^y82hb(PX5O=f%+?WcZpKyC4lq27mKk7%~p_(uXzrI8mDF156}HgSxp`573jhXwoCtdj?Z>g+H;4R=7tC+"
    b"$JNc8W6pQb&NI1j7k%Vl(NjJFK>-zo4Y`0#&w96WF?J5%l4b#ZQNRU&LeV-I4kVO+RKMnSg_Rj-f7~&A61Y>01qWqD+;R#7RwL}h"
    b"W}*xUP5G_3ucHd}P|SfXAGy%+vcQf&07FY(s#8^Ap>yivndD?)@z5HO$}S4$;N&QT#^kx^4@&9gj=*%h;U}b@yyHeIG@&5`g)F}="
    b"pdy)$i9X;k5Wes)z-8YvO4}<Nq^2~%xJ$^-7O&1zyJd~w;p!NQ<XYNS6k~snqavDBE(m|$bmBbp6ASf1y!u;WopcHBd(THAR`qbX"
    b"GwZDk&+1-)S_g&Brt=M#_%@fbaK2F#HKKN#C5_2y;t3^mn+qEvDP+hjM(_;0^q56A=26Ux4U;YwfP1~SW3_uUp1JjRUt+FZ)QNnX"
    b"2119!-B+N=TG!;%nGUAal-xgVT8+ExF|;HYMcp3qs*kMm8UiT>cv^I~AlBQ#GR7EWpTwG&O(ifaJ4Kn?Oy89nep)8?wKzND>wn77"
    b"_OH_8_#|vAgNkh10vx<4G7$mgZkH>A&9=P+gs-hJz_tR_1MPU_;w#@cz@`)!JL9O7+?$w5Iw?Y4fJiNuRqdCH@j&)x?h9Bj_EHui"
    b"%@@meo`-!c4R;zQ7P?88AhnZx#lLhNVlqboaFEy8i1iYHk@e~8ZjXs55UamdLW|u|kF0S*5pbee(=;OcZ%B2qX>!e+AW|(YZuXFc"
    b"u<X5=F6kx3YRBog40Y^pZ!SOEa~(Q;1+!wsT4=Io(KC&|kH%LAR104emFT$fv~q>9-ICANmAIa~_}=k@43IS_YwyijM%l)4ox+EY"
    b"A*5SZP*AIICX;xEA#8d}tENdkC?K`uV@iD8>wDohRtp*)p44N%BZQ<D$quT}M_c;cbX3QdodJldet_-csJ;s7r%7NKbwy*%a9mTN"
    b"7#QO?6p(U<hnhfg9`otW`ZQV@M4ZAPW)*A1uH=Z4qT6E1p34@QF`5etCaZS(S$jWu7y}_peXsk<<hok;X4~dtek+SyAotC^-R-03"
    b"U$z*JV3$2Cpxz5HQT2D7u+}|$Grk(Qt)c9Mj?<JWUwf547@Ke~*^CAMp&NIo_w32E!Tl-?&CRUG+GRQ+wO#tp31}aAeU<=w^(yNh"
    b"xq^9zdO{3Kpi)Hl98jH&)*g7wk=X_qPJOZOgjp(2ufnZ+G1Z4N*JL*Da`yl+-|<UKRr=^ec3S`|0)+e>b%FxZ7vhnuQbYnb>nhx1"
    b"WkpE%J2x~v#u!*54e)_ds)FB<YQ0P!)nnJGRgG;;f&qo0AeV~UU`l|YYmj@=viMMSNUGM}b1dL<tWy=6A{NY4lF4}~1Ke^>xDngS"
    b"{}o~Doe<wd+f-($e^{DMb1`5n(a0Y1@H-X<VAITHV03&(=Tpsi*}B(%?r=aH^`wqKb=HKwNyD(4-)Wce<2+j}o1N8!$0V$KV(6gR"
    b"H&=e|W3c`J9VU0zz04Uy{?QyOoDRcoN$UY~R-!~sc!Us+=}qK{INMj^A$64;P|%baAymPm^g|G#)KvI_b<D`bMUu^c|AAa{vwy<A"
    b"I*BDD(z!=-Y?oYY>_tG_<qUUtJlYu9IaFSU*iz6Jt{s70PLngJHkkUnSns|iVZUvIQ#xc@lFOQXnM_PK=5>LH^>oqpnm%%fr-cI^"
    b"tGn#+7aWfYrvG0hJMyh^fT~Ix&okV=^@xE6G?)6x+P!dyg2Ag#8?>=Q`Dv>YAkqeHB*Cq%f;(sSj?iW-p8wNjpB$;<Qg0^502x`}"
    b"wwff&HE^d$A{CjVeN{9gH+j4bP%}~-&GnX6Mc_QstlSm~@8kaGK#4{!`4^kgVb{&P?IWcxTNNY%GuwVkH|$5-snh6X1xK1<;%47h"
    b"K4%cQnM84b&avRv%oC;GYk)wdFl;2-(snk*std7!7{(BG5EEc?4{XClGyShxbX;D9Q$oA^@e_!zdKtov<ZdQ2Unu}ij^u`>lG1<j"
    b"TcIbnf26l6&8wbVFoBM?yTG!DP?kPPP{MJg)y3(7p)$7Nzsov!7T5718Y4|dBn%<z{Xrvk^&**iR}r1tpTr%M7Y=jjXknQa_v$4H"
    b"X}r$~qjx_9s%EuV)E<t>2^n{9kv}gp6)#KuXNwmsj&Dt*?t!#@0Vdi}kZSiDH(@o2k_ewkp`qJ7#F#n*Q)HZp#4CfVzb%?*2KIPb"
    b"#u7dp?q9Rvu(cFsR0qNLiZ5s|0G!@K4U=9QyJijsj#W6$wiG|qt;C9F_5{cgjm)wi4y_Iys57&{Dg6qAWh#Olid<)kC6W2Hih8nl"
    b"xX22gruGcDW`jyW8eyNz(Lr4+FV)D#6pA3ec%1VqFy3&ywV;1RKA$$4eH&vzj04Aeg`MJbr2pjB^lKwHM?ayR_i7D7-dv-TM+|hn"
    b"$6BCuYp4i4%sy!4N#k!221($EuqIKF?0-h5WWC2tY5X)4Ih_ftaBQ5#m?-JzQcI_`Y9cUSw`v4#^)IU#6?Gm<p{hggzOY+$GO0>5"
    b"W)DjW14FD|h&6)Pfi&DcwA!}RzwL^z!3k6MUoZzNt&0FHL%!_G<Fs+RlwkD?oY4{Ujto!rRT!;zrZT~L9IuGt*urr+B+o4;u^jgC"
    b"a+7eI-)@Dke-}IFJU%q!Q_;&ypP{EAYJA|UWhwk?2fiB}8mq)lXBs)6FvyIT{_d#SyV|%bb{!Ukih2KjoCjyJK|Jx{sw%zigpDzV"
    b"H=DiXlXQ;wbkYef*AOcY`++dTHiN7Z75;^nXq!AJ8XfskD6D!iIkmGDasi?n@QkzyWGWGy;{;yv(^E8UX?-VV{+xn>|4hG2#0_R|"
    b"BWDHAeDOJ&LqG2ucS8}3=vRyiVoXE3$#*w>*5$zcq%2Yl`1WUZi>KRdz2*e;X}%F_X1a`-4Azzp3U`68DCOs~R=SUSpfA~Y9ZGty"
    b"OA~0MOi1zL>D2CATm3QF`B9cBz=x$Ih-y?#d~SRC?V;kvrF9xJDJL#)Mg}EYe;FJ9c_V|xFDJelr%5O1aTgzEkmnzxP1YBG=3o9Y"
    b"m?6`wqn#&Y(wqcoG6GhE0|HJQ6~#nb?4!~+Z_sN>*N~7qQ*?pl5^<&ybOJOR`(9;~l29*0GdA`(#>CZ5CK;4NFx*U-GpDDnH+toA"
    b"VU!os#9s(6c20e+&SvdN38t8(fp;}KC~5mcLzQON9V+%!h0b^tI_-(7dDHwOOo)mup|ndgc@0u<@-|5yp9IGGxn%=y*Y>}Ba4mt@"
    b"_obvH6j`{r-OTA1n|ZqF5df-TFsRu%YzREM+pL@}oiJN}>(u?|7P+IBVoG%J?|-t)ta2zR_Wr*F9>T?kOa$>>=0VzMQ<lE_TH#m%"
    b"7wO|>lDd&`Ks*8Nw(xvtsEr?pl}!YW{6zPgsoA+BK0bkmIqbBf=yQu*ecoh1`OKL>KI_JTNUDgd3HcvOBZlzQ@JF332Vbgg&w)!d"
    b"-j{Z&`X{-V)}UWzt+1O#ID)1-av)7g%BV6R7o`0QHDk%06Zta5NygZHH_b7v+QEcTSv{5ov{mpBIOA=?w|%JiehN>OD+`8BE>&hG"
    b"8=Te*nE|*)mecqu<1dp-tCM>YpSVTVacHISu4IE;ED#?7YX)Y8u;rJ~IGTqEe9md^Z>3TC%(4Xd$5EJE+JMdxGlzX_<TZ4z70X7H"
    b"SZ#0=eOAaq%3&k4PIfG84(jyrimq$+?{9A=oKhAa+hlPMaZXu6X|Kh@gJ4Rp=3KGw>!1$bWq<XKLa*Yb&a7?49WcXR&0XCeN3$xl"
    b"$c~;*sP%3-B=fE1-nNa{lMNgsxGtv2R>_rC+t^f1N*pNOa+AcWQ~bEYcW>8MxJ#>jb_K<SJ#nM`kmp%fP3bq;BnO*=@}HqRI9XQ<"
    b")Ly|KvA{zUAy$yXFFN+@Vqi@DmEUoJCotO_($OXPwaU%cU6C1RUNT{OMfo&NVsBq0w>40mO{Z*DiwL1Ncua389)uBh!q}}07zYgz"
    b"iTY8Q8})_$Xm<MNmP_6>TdB%M0D5i^A_$OsHOJHG^XbTmtFV5q(%EfCt)a}n&t3r#vuIrmxlkGiF%x&O1M6QLB_2If`tQiecauJh"
    b"i1aRS((&1wI+PUs$;q`=w=$-ugT3i-7Up-p;G$bPCY>c9ez@EL_(~OroEQRTCg#h$s?Ce^EpAq#i-J(e|K|Z3%r0Ym#DqAJ_*IO@"
    b"f3h=LgwqObL-#E~J|MN!cu!FtdBNt61eKjceI0R^9MJI_y7)5_R}SDUr`TE3_&t}};W!C`t+4$!J6@q(W8+d;rm`LXpP1HX8;pW^"
    b"wkbL~V~&2$ZY`$z(9s*07kNq6dH>O4fG8@*ILxVg)nXzBIueXXP!hrovuu{eBd>~I7pEC{*$Ue)Uf&SNkJw?VjbUQ4-ALPy@^4KM"
    b"XHiO`dU{b45ob&o*PoXvUm;-_1<0-#&!mvH&O%uOyxCcX8ZwAA`wMSogYrMt5F&*;|GEbu7w+SU59tW!N6f(R2a~-ql!qWfEHIZg"
    b"n5D}GGq%ub{EmpvsAA+$P>s>k37&kY_M)Sofjb^Rr6k)$y6EwenK@PS?n3ib3lujs<H)egZYp0a>KGluW)eB>jMCDk1-X7ryY3bK"
    b"2`k8G7r4(>Y;n+#nS>D{r-1^&@+&RN0%iIVtH)mQy8=5y^-G=;&-^m~`DWisVF%2sJi!4A%&!5sAX(~vCYc9x*~3#_p)-`}UAr-y"
    b"FCi`^qWBQJe#Y7r&>a)$MP@DnOXE;_5c@1Qh&JO(P=1FbkP5B0p~GohF^kv~RS+eaBnH8DG$7s}#9y=rVP|5`4+u4%Aj~~c6I+wi"
    b"OV{K_sOqXHA!_MBYIXYv!*-MeotL!nBN4N;c<oGiS^l?aWq=q*C$U`M48JNBqc#$ghUJQ~#E7@R;V2toZSUv2m<PiLcAN3dhr?bs"
    b"6vz^zSAtX9BuW9q)>PB?%QZ`%W@{k12S!`^x@kFXHj>T8rB_1$zScTOoD|3OS~_b?WH4qyrFqq-MRjtbA1!+aN*#Z>;+aa)qPpkD"
    b"K|}ea(|W|AttliR3-dneEeZrv?En}=ekz9EBU=~Wr2YK?04fy^8Ly*9N#3hP@j$W3d44O|a>DJv%DC1CMYL_!x&-48&FbjQ17*H{"
    b"?yGA+WiJq-yt&fBUT&%ccd-;CkluL8A5x1rNGa^2=?Q6P8^24?jNKR^$v5j=cSwkoi?zfZc75zvexGR8{OB*-Kx?QDpzVw0Y2SSh"
    b"UzA1r-h}>93M%LJEvI1a`$E6yQ)>W7@7m_E#dZs=g{rS#oCBr>vxN9aZWUbQ{WtvP#HI1NXN-vvuisi+@F|JiE!|3@6!N2Ugd+!^"
    b"IUTx@j?kL`{A|rlA}9n5TvkFNWMeDeOhFHi|3KWYS4^)qETCKKz0RR7V&TCtx>~r^y&U)<n)ibwVDUAuO19Wjot_)L?Clf_TqX{0"
    b"@9je}Y%I6v@bWa=!2meLnBYP2^K;Z~QX~gcOaC#+HARQ6l^jdT#4JAkWL1VIS~Coh+4Wen>*05^yR7!;0c=FYo(EPsU*#l!YyNl+"
    b"J@{wg$WTd|n~|u0vNz-mkxuXD?N<<LpNN)7KWt>*n0cUnO-%d&s}-CCh~ejMWnm7*W8XY|^ZJ*QQZ=Dza<CZBgbqxr%~7lD20UmW"
    b"^@fJHO893L?0Y3i8SRhj<Y+f@gW+OhmP{9|Jv_8-liXLq@6m%phS(r{7#_6AWXzyA5o9q7`4^xJDJ<W2(D;T}y~PSfZ5laR7&&(V"
    b"U%5?B=!aI*2{NURFW>iyyu!Tr8C*Y@ldfT7vTsF6Bhv@8n#E)=!r$m(OlxhF6JKx`*ok6^ly)B=2rj1wuQT$Wy?!EM@vObQf0xJb"
    b"f38Z6FhP8K1=I0|FpUK>4ZAf>^AzH`jGz3Wkj`E~pGTqAc4ZkA3o21-SWjYZjDFl~O3aWQlA`x&&TNop4vQi@d`@MYUgde>c^pF<"
    b"`9ui95f-v@%5Gn9FTN1B+?ub@SI8^cLsP+d{XRvYUc^2dDgs9`i7r=0VkN+P_NAiy`%ak<;d|EhT{{^Z6YjPJbb>&x`VMp-7aM*<"
    b"vqzBno@~Md)5Wb==&SkEVX<u-|9bX=SjeEuCr-0GQ3`8=tLKj`d)L=3{^ffziLpH7cZ#(B0_TS&QeF`SKcKK?oUEVee9u$$O&{N&"
    b"5EQZcl+`P(rJ)b9gu_S23J!a*3V~Wc8=Ib>Q$wzZ^Q|r1E;;P<=&PrtY||HB1l6H1G)~ds<Ye7?FT@Q;ALc#0eG)ehdwV)8xgYj+"
    b"!P<}#+U0;@EQa4ZjA4U`L&i;gmeD<fG8m{j(05VHS-ca~31mE;5CARpV7-R7o9j8*5hE?*;QiBG(5+9CCdgb_nD@n3>~xRhIjHs>"
    b"zr{~AJ>#P8{J}FeAlyGr95QaS=OVh)t-}+0@yQTSxhc_ZXWfd=|7N9FT>(}lzW%F*pPmErVOdYoI~3#R;fmr<m_xhrS@ccI8seq3"
    b"*%uVU5OlmB&Iz<3(?2Ik+W=?|F*O)}0s>*niPB2b(x0AR-^ppC%)xEtb)<4mn6jG*FA2!J6`EwPp$DIVb6?eHMMmvK3PI2rKUtaX"
    b"t-I$vsA-_2j741u&f7@wSX{2T1ck;MvuqX%W4AJZjbU=^EV&l{j%IXXLZUZRLueR6l`<2yfhd@I`YH65Ua-hi+SkJyGHau!stG)o"
    b"h3sz_LR%D*@vNW|bKMJ2J+(`3GpJgVOPUH2@zZU2ULH!|B<oaxX*l4b$c19dcS9@{z>bmV<<YliBX~Nj|M0u%?I``vBv(%XH*!o)"
    b"!<ek@56g%Qj?lMRLeYF-qQS)Y<H%hyqT;4bJTcDoVv_D^cC;HB62lcJX{dJ~0Ex#PmB|QA4EoEQkvLeA9S`^&EZ4T1NKyTDJY<NE"
    b"NaSkXVSF33M*+y-h`25WleE~dAs7KKbD;a4jveOf0e5%^>Ckuf$`f?1+hPgjp0N0`$O>7vFRaqbR~Mu9cgkoPv?>cC9rk(dZD0ac"
    b"$sdp}Ux+k(AJ5=n9mH$rz<Mf7R~$1(R9RK3%v+=(GdJ4CpY+;wYPeHLHC57p*t6WHWM&JW1&xAu0b|PJzdD2!|B4iA#92`^GLIm@"
    b"n^-e5LZhKqtf@r;8&tHwdFyW}^q7Un+$<F}-KS4n^OIFVtI7y4BY5Y-`%`QEKh`DKOxs{JOiH{!KOvxZ{GiaGYZdr_dX&B5i??yb"
    b"PX(eZ-(RL`0^ov~wbpRsm>hoA8a!JOTrbh``mS1apcPTIV`dmTq7J|B{G0McS6Zz7w@kYq46E^b*H-)WM3$^6k-(=ck&o(yt`cg1"
    b"kF2_zqFc%EPTmUcW9FH4RAjq&awV-QvKFVO(5F=A9k7=kbW{Ov|APUzhDlAMc-%oc&|pao{IoC~si%iOkkeZ=^sfK+#+Lk`coT-~"
    b"x;eOlEpW&%uv=LD+h;C+G?vK--mqX$um~#XfkA|szUZAeqUzi@iTl59R`3;m(%`ZgVn%fCuo3g({*Mfb!J7~sqI5nAWWr)xPp`pm"
    b"+*)`VTbVG*xja1fPh}l7FgcjAji#alJ+yHVlbPR$BPVnYT=)w9X`dM2bI(Fa7K*)!ngxnMTa7E<E9>SSd)8QU&?tH3ts;H}5w;v3"
    b"@SSR3KU3;eP-k<^{_X3C0edu@VN9g14?x~<DD(YmVI`9%AvDIziEworS0ldSd}#)AA3a0|wDBn0^j7HvP{}&lbwRd8KivHOOh{Wn"
    b"1uFp;c=0k(vBk2340!GP#*|aHM1SpNM#u^{yv&u3ba~OR-=WvrMW-G7pXMnpE_)gUD%Br5f*$;E9B=NliPxB7<$n?CG<_lOh8Cxc"
    b"@E97Mfvj-~u`yM>p98LZ*mBM0Z6zufMxoLw%wOO5lodcMmgA;@c;ezTkdVdgQ9XK&mJcK!@~suOqc)l7oV!?R@3_cS99svX;}nO5"
    b"7Hqf>`B_Vj7ZIZp^C-y|wC`as5mlW*)@jYEo(3@2YFcJSktmE#Vx|y0PZ!Jt4f|S%gd<&4?lzG&u0Q0uF19q!THaB^0darxoOZcV"
    b"FnN81{JzT`8>D2S?1sVBsYdm(_ZySKt`a81OgUPJ-PJ91I#!1BC0%6*my1s^%&fN3w-oC=?s=DoL$A~{baBg8aUuP8+HE&*I;_G2"
    b"hfqnp9k`#+?p2wx<?LQ-njcg<;UK0*^S4|d>&9!nG&P%_vdN^02;fQa!K>8q8qC~Lmq*yo1->GzM>fk(zq4Ae_ivM1P!<Nyk=vh9"
    b"a>7h2l~x+(XA^m3kQxf2<HaMzqzf(7yK+HHG&-qxTkX_UhDXdR6h}zTN&u4?^q-N)dvvVWL{m`~+C#^5;6T*uFE@dWvgABsz&soE"
    b"wUjX5Cv7u~Y7Gd6@QQb<px_S7wg$z-!4$*l`B}~bWL0C9Y#mNdt_oAmL6TrUlR1X-(${X)Fsqm+xjCNSX#S-f>NpY(r~uJZ3SJ?&"
    b"eYpAVZjZyW(4V(HCyBNvqj3^oZq%VFyEN~e6oA<$d>U0c%O>wI`8eCZCz>IoW1q`&kN3Xf$HY1VCv=<l1QPa~_HA8F$zc4>?sAE8"
    b"e>ThHnk-k-;ag3=&YStVwB3kcV4=2K;d2SCh0{0K25|dC@nxu;ME2%W@@!Nkn)c985}FkOj`Xz`7|wsSyLS&CNr}=&#dhu_VgPud"
    b"#lM%H&PWGaLDGt{8pKw_3*4Iu8gK<XaJi#efGX%~@&$9L#5|g|TPY?BA?&YDL29ohp9l3Qk2MSMa7DmS4vYV-yQU*GA_Z}vrbfXA"
    b"-F{Zx_<6HeJtmz$OGKO-wD2#%1`ethEND_R)6(SOp{>}>?-EEz4@hT@Gt$K;BeN;Wa&8?~_lmfq@Tu}{$KR4v8@8Vaw0%!!Dnc+)"
    b"aV6R0a2v^l`da$c?|)NolYr8WtNCTBmNN<n$1T;{io4&vuftAZdHTU19RMbI=A%EZ**Gf847^52bi#wqE9dC*FevIH8L$MSUsRpH"
    b"ywI>?7w+lU0CBT@wGw~C*WtjWYJ$`C`l1H0ubp8wP+SDpHQsHvO2m`e@y&)L6~gHlDt)0(-KN%Crj;XM1uq~ErR88_9>bUJIn>_!"
    b"D)*pjDbRIdPolmw<v6XlauD7jth|t?Vr)~Zh_)>sgqa?e-s_YTfkMDR%A-hg{#?qsRkl!)lMx_0XJXWT_XMQ}@~^4sq&S@u=CL2M"
    b"$J+1Drj(;@DDlz%DcygwXB}nrXVnA6u{*i5Znd<=)o7FnI7i13O{OnQ#6Ig&nF(*iT?7oT&2pR%dreaYMF(RQW`uc3KDJ(GdWXY?"
    b"ht?`h;XS(c>SoK|BXBm{RLmL=f`*ex63-nkt5skZS4z011(OI1UOGflgNtByCL2u_5arFG@w+mg_k;P}-S{2!)3j(jo4_8&ZLAbN"
    b"y)oTz?%c}t#-q{oeJ{iyhgGZ|d3g=~R<2E|ho(5UV5`*g#IQATPW4nMEl2bY8~QhnPuq>v#`#8IfGfbk=l$tGb^Zktwtf;n_d4s>"
    b"^Lj=Dd?*oL`q{_Rv|m=Ge#34i?;9sFF8G|XeTle;_FKw@rA$8JURuqQkhv?_&*`NE(ZRc1SeRz0rAhKAi_Cxcsh{Mci!UhC+wkVg"
    b"nhc^{EX@o3-ayvow(<u7brypJGIVCBH<r3@&X!v3Z!D&$;kH7c|Dui`P@t7&3}$vd*^}Tzf6@q1i!e>R2%xnOiREP~x(@K2xnX@+"
    b"*?KF>I6l~Q!is7;?qs-kqaUW@$QoqhD5zp3hon9*#%Y{rRg5&o>8e4iEkv5|36<h|>NYQkf>Eaul@!orXHk41-Thh7zTUxBQ=mf|"
    b"uZsI%L5t5hAjQ1f;W4}f%ASDzQAYwuXQ5qPP#q(&_L^RIsA*6f?Acl<W~CTTZD_^u7CKO@|9MiA`1ioyUfZ>I(l4$%KgBecjI*Vf"
    b"8-{9q?<c}t3eF5l^HyFt%pzw<MDE7+8Utza7r`seym09YRH$EZP5<!UhnhP0p1t{Ro#^f*28YU8yaLdh2tt>G9(y^Z`tCE1MYO*4"
    b"51T-li+|T5_zNE69ENzVN^wU2V1Z(`D7*ETa|McT8nQA3`|-QA0xTHLSiO6j&Gs4WRX<l<Fd%I~>XmyY5JG#DU;kc)+~+-_M^cdZ"
    b"H8BM-NG?TydTQJs$qq))!5D~UPP%hO0yWgO+CvTEloWT2J>)9lKE4fgh%0vpwWmu`Q2?5_VXF}ERC--KBK(_-Ya>V{mK*s~m06Yf"
    b"7|cm#PRCCY*5y#Uwg{T@GUi;lP!sMIewvuW+$Hs_*F2e-W$evo$;5~*#l;R5$fl&I8-x4!xBWnJ6R=U~-%38HeVbwvGRPyXd-Wrs"
    b"PGBb7%IXA3!vsJ{-hi^SDp9~(4c^}+WqGBqoE`a)>dtn)a{L(OPMgHsOGH+3_)>0gONe>6L0hTlOX%(6#!!foF(5Y@S^LJ@bW5v8"
    b"8C!!0l#077eivH`RDf}9Dv*fNRn2_5?%64VZqt|HZeqzM4rUfH{7mwVcVYmzDC1fWAcd~g=cSkgt;8)IfU7(r3YM#2me5owocw7?"
    b"Q9P7S%Vv4KIvj^J@evaG6wT2i#Dg}$;@fex!D_LNmCb6>oJ?|px$-PMNlPu44D{MhSYr&JFxVznDpJPGb%QGbo;k-%cpnhpa~sNN"
    b"nGnoiCof+tSSm@kIoovhuKndHg7TchFkoZ`L?Z(TgOFsEOQYSiw2j*J4Sxe2F>Ls05Wd^U`*&A_&R%~;dYcJ@;lD(PZ;MHomiTK4"
    b"11hGdTyF&Ghl#;NGxdNB#2q#YOlNsKQmFHd5be8<ep1n^)M)`hL2g*inGP#3rDVtmxt!y^a^IL6bH-lA7LaGOanI}nHeeo|{<_2h"
    b"p0xh7>mp>J&;olZpzz`zN!8c8S&3=s?!9>*GeIrTV_2Zf=GV}s%aKyen6kKmd4&1zx>Lpe*?S06|I9ReJEqp!j<4Z1<?^1?iao2z"
    b"%rxgxoP(&OQqxeQj#=k(ia)-FV9a2DC*OZDoQr=t<Oz8#B%kHjRG>}L=oj7=<5JNHfZPr1QXyMLvs-3c@XH&x7PEx|qP?1{tQ{z="
    b"7opq+MyEEk3ILems%0D)nz$*D4x5+Ttgjkf)$WIQ1G1PK2mY^&aXOvQ&AeD3mxHi@HUed`%<E*tFzaq?B5uKrdcC<6BwnBPRFknN"
    b"{er}MbLMcsBH)ttI{tziGmm6mjNOWVqZX6@g;lf8Mv>4Bsie4?UnWn^^U@!Nb{(X+k}zx;s%3f%Y?NrJ=m^*eyvV--T~|p?2wFh="
    b"pT&J{%c!f4`*>&Lz^K5`qNN1Gslw2oT~2z&L4%vEu(^y8-%Kh;f-0XAY!8dxOG<Oe{#f%0j_}Mc{0i@p01^&2Ge3F_08DY=1QO>I"
    b"tm-d{z8ebxwGCk62xVvhE0P{TrEW0v^X`&G@~*{f`PM%c&VT;T9#b(^I4B0oqd((*oTjP8l*@o^S-CsO;5V&IvWSj%9MoT0aW3h8"
    b"SN**4BB+j#=ZPp#i9_}^^qN*9-8%nqBl#&JSk$HL7r~8iRL`#|iY_{D!)j`hdP&>>8~69H^t*myJ8-g8ThEIJ8Tne8$wLa}^2w7j"
    b"cXvG-KUKy!khKmI+U;i&xj-{68~$qzt<k-57Sbmteo3{k>uHCdEYNq5D;OjP#sY8+L{G*fCGQqzmMU)SM^?r|%ToXe2LG`H%ykt="
    b"EJ;`PJLNHe15lqo8ZbzGe@b#dXMvhwm%6&;sbWAJ@KdrEgn!H)z{s^wLYi)q;$weT2gv|A<lSPF-A%m*(+%DW>1_Cy0XZcop`!<$"
    b"Jc5UL9|;$BbLY2#!CGEdd8f7Gw*=JPJi4{_Pa)*DdT;k`#Rt1^qmO%!3(49ozKN{$(&VmS84)Hw;so2x81C}Pb?y?n@;BOG)TlA|"
    b"56wlqh+9-f|HJ1QVU{y^D7rFz@10dReDm6EqR53ComrBEXl0c^m;x$>DIM~&nXD1eVdRh0G$#g4?uT;AbVWipsk_M!9_i<2-)8Tk"
    b"mN&=T*SV!fo+;KZKNCSqXbFnC(jCr79M6^cRht{|5j}~lj{b9C#J-*3KgGd0qZnHW(rfG;PYGNbjUfMk7WeEVR-+VJ{nM0v5Zml`"
    b"9X&0*n{D|%uZ&k=&=(aFE7$a$s^|*fz@CGgTiuj-A^1ueo3+qD525goioc@~Ch;POZP^o&EY2T3OUKGBfjWS(_O9kS#|~bi1q*sa"
    b"+D8-?aY78D0okJSmId{TJy7*Ta*wkd8ZGO(!0)ip*iC>XkkC>L&*$`SC$j&U`Or+)kaV<#Tk^h^sbh6&L_`Q_;JK0+!uiW=wxUtp"
    b"8ut5P0cJ16vKnzSWgiC4JJQmQyyuj6<#F#H7xq&1x0=LehqdWJ7fYyA@zD$Ceyr2xfFwGG(x|svO;ylZ%vA>$I7RUpE$un#Ac(|a"
    b"2*G*%f&Dik-7#Fru5F6Hsxbcu@JS{?-*td5ZN<|Pgoe`Ei!XXAFQDQlrq?j0nT^<bx@}^tiJNz2L+!F1RsSH9-1-1|Ac*Y%sQ|X("
    b"->9-WBhn$VKmr(Tyc=O@P8T#F?k_ZL+Rr4}n}i8WI(z`F6}Xqchm0ZttL<VTEid==da_3<lbemDhf-tlNB+BZth?KJGr9Er$<?+c"
    b"^?$;u6InZJtuIo3<OA>oP^>7KW+s|RvoreX_}A!cjsECc<0E)Wuz)60K)4>uKg77s8;8hpYWhm)3m>hn9L5RjBp$}Onc-Q6p-vMD"
    b"<AIQgg8QsJ=%<42<l_pb8)yKt+jq~}vmMM6+>-DbJje4Xxu0^MpwJ?>{0y!`T>601R-mMFj=C=Rql}CH@HqeePoAs18ze=VAQETA"
    b"PfJoaJaF<y$Lscm7E8$!D)%l?;8;<02-zH-U+0;<s`;K-Y;9kg2KSdC*4rCn$9A|?NWu*hbhNHm_M(IxR~Eutzy2S*AMHMbF~p7L"
    b"vf3Q7`8$@pVh^t3MeL*=DqA__^-lp&2FnJ&8QAOxlY72JpJ24N0}*7-M5M;-9uO1t*NX)&5Cu~%rVQ7+s;d6JZv@1MHZ>BeZPL>j"
    b"tTU@j3oz;6ym%edY%sY2acX`&>X@q9%*ulX46hE0^XctSDGpt$RoYo@`-k|l$78@i*PQ(=yUN#vjy_yvCEndV)J{SL{~>mXNv_(1"
    b"OZy8mgivf{0k8F3gsXzz_jmpg9|oCP@n&amiU<)lxen<gFBg3imLN24u9EFFJ98Z6G&2Px!OGKmZFdwi5XG9rfet%jY^xb_!+;+u"
    b"hnSo^J)xSro$FhdE1~lu-1{?qfm~<yA(DcHm%Wzo^-t$A@!kWp+9e()@)8E-p;X7&hxKh1q#;SQ$Qn_W&vaSt^1wV<w+Fy-)ao+k"
    b"88@vH-*_YfBdB8CJ|BL5h!gS?y~^A;7+GzjP{{{nOD(3`$n@3$jMZ$VbiI-~H5v*m`1qJx2-d%fEX9@Z*x3z1uw=Pj2ME5_M=mBY"
    b";{BHY$=4U`XOV<X5{fsR%qH>MI2a-<v8!ZVE+k{9`2!h`wErl(%X`p^oii2|Z;bRCkf|EOuVQm`8q94XRLWBW8es6r1|{tuO8=r_"
    b"-se$Qr}eb|5y9t=hiir3=tmq4Cl*+1fq4FVgU-3w=?GFCiER(Q<OHg46E;WlZNpfH69EAl*@B2diT)%1$mFTJ_P6<<4$(aDlHB)F"
    b"0nX}4rM-AaefGsC0iiWGTyry1oE<ECJvkw~uhIn$!UhBGm8t^780vk)_Z9uYM`0wR)6iw8Td1;$cx=UZiO{hb-PKeaemfL;rM1#y"
    b"$ncoCsLBqNZ9jSLFGs3Z*10!iu#(rE-SDKX*8W?$&jq(Yq#rujwPeqR5h68QZZEUY8;)7Cc!r?KTL_OsM48*%+-$#!YS!$ntm=y3"
    b"Ot<O5c%op^5jzGfj4Yle@Dv4uLb6>GhZv(+WIF3*g3J3F)7R+eHB6jK+P=bW^L}(?Nbvu@7mrxWz+pwTGS)iFP3L_<AKHL&4CG2P"
    b"M0?228F&X7Kq2;NoA=Eh`UH-Ut1waI{JZ&t&kIG5pE_{78bQt`#U!LG%EV6izrX*A;h6PiV-!@|(;RwfhBFkTj|Ok}cg!8oxS`6s"
    b"iP<_ArH6P<Cks+dQg!lsH>mP81-1y6(*;d9mW8hT4`iuC;o2=o-vjp|h5$Iq!fB-aS$lp(72=b-r!AqBuoPJ@BArJYYAfHk5cr7p"
    b"mQz>iu(W{-0)vsoBu}gQheU4PJg?f9KiLObSRgr&-BK_gX*UcQkz0kY#Rxhr?zEt^$9!2)10%7B)xzH8SS#SQ*7E$pF~e?~RPNfA"
    b"tXKw{av*x%2ful|szOiKS!=JFUy8Z#o=ze!!EmgrO(_-?*Y7-BS&J}OIz|9%FpQnX06*A6CoFncS%KmYU``_5oAIpV^#aORY^fe`"
    b"3ev|vwJYELIN))lsHQe8JG)H7Z@+|qCT7AWt~JhY^~kv0NW`&qgqO2aFFwmiE(nt^eNR*=;%Tyo(?H()qgS*YZ8rsAY)=HBcD0uK"
    b"r7YTR$D%gU?`1#zI*~@)adkpix|DJWjKvZ<_Jxq)cw*E;&$^g?E)|pGV|n0p_r{2!4axKtSKHp^?LP;BZ`Z7&I|4_k(x^;({+T3M"
    b"Lri?^j@fbn<Q5V8g9$I%_#V$y)J<*C$^9Gs|LS70Jr_tQd=yk?p_shVZNN_8*||kzci&9yakhlDHGuj=Jb#~E-mX)y%Mi7{%H~pT"
    b"qzh&2oY^41yuoWk5>!nO0{UQjUSa3qP|?#uuqqsaBMhL``2V~Vg+-Y?M~vNIL&{DVtYm;CJfmBS%EX{=!v9dYmvh1=TYF_jRZuZ4"
    b"_2<Z5);t;t=P#>jCeKSXwQ;@4I>YW3u}!kbl3p~^6dK`=0xaBWL1Mf9;hDc~m^UGR9+xg@s~>{Irc8nAzn?S$ZNx*044+>i^N#7r"
    b"SSF;M-YjE@tV9`*_*Bdi+xe*=Vw=mT#TDTu>6|sO#%cj>>bwAe+P?QdT%yBfy~0Ec266{-oHA92R9NxygD@vReUsXvX^lbk%8<Bc"
    b"JScPg7mbzj^N#x3se!|^ed`n_6qd)Il}<c~TtV(Hjo>rCRFr1yD0+Y1%U#3k?HU!>9e-3LSTB~`?1^?fk=@(#e-Fl1S2zS73o*JP"
    b"Uk16BLUloo#ekMJbER+dp*r>p8Xn+L_Hj089?g>6seVuUGUtX2&A9Cescgh#Ogx0ki%_XL^@K4jGG7v&7kCtWW<hjfHuKDV=!@sd"
    b"1QwZbfo!0mI^2!>&IiGSRuZ@Dh4-*>wio8>b*T%7LO>dmnIm>#Tsl#C?^;JgZJv@7BJKzFUqc93-Z7sVAEgMYas^0Zr|3d4;=i1T"
    b"E!{&d2Ww6_Ykdt;{Rcwz{^zI##9aH;Q@r;H1LDT2RTS07y^S`B8*z(Z=DJGJo*Hr|SCxQ9G>4sp^VX|^XKmM-xD5LEcad;WM`yhJ"
    b"tM@520ZYN~4;tjpkL@HV71KAxK*b_J{(<VccSZf!E;$D0&6{<EK4)fHo!A_dfY`Y~le;16XHaYa`^oh}I>b)y&zDgK>YWu68$T<="
    b"n->u*z#mIa9Wy=9BQm*D=K1uktY#_P1)jwKF8RW7YdY-{O>Tz<Ay|D`i3!3bzx|5+CN(v*4R+YrjIVCop9E7YX^HXphOG(|@rocI"
    b";YlR4Dv$d9?j23BpBe}<!=Ce8Qb^=`trNX`%I0(;_DA_dB=@U8T>?j&l9qR%c~XkOaApZrG&;an6;9qNiK;U)5sF_#(@|4>?L#*8"
    b"EX;Lcn*WO)(_f|N9ypNMIam*3ZdzG|PH^aqcXun+ortM)JOC9<28vA=ddxm4{*)kIhL}!O{?iHB=^dQDk6MABB>j_78Ff6{(U@46"
    b"m4K!!^P^n*)@OSY1RMOMbTDgp*WjkVw$FvvR{5z(W*UHy^4FCE0ZQWwJKW!tMnp_ZLdsd6;nnY~6_eGE)O<+FL<d&x*EP0TKGgf&"
    b"O*t|ypNDpi{mzTsLkC|hck!@LQO?TN1P?9JHsS8GEiS-|7umUQsC|NA8M>FM;6^0Ko<hro4osazG@^lX-hqDB{3Q8RzYzS?(H?3_"
    b"$lYhXQ*>O?Aq=o`Z;j6l$&2=6`oXro5%*fu<J33NKYGReEcm?qu5*RYe|#=50$~vZc&X}7TR9UCwjfyRYA2n(;W}cQaS{E+5K)N%"
    b"tYwQoQ1o&r8^Z_XgVSwW+tzP+>wmwOl#2Vh?t*4wKibwKEJLl~{EMytfFh%|efTpqqN2v?MdatpBgTFHfgXv!92k+h5D%@>9);8f"
    b"o%Sc3OO5X=%j?HYrokWD*@5*3|G|KiY7wy1KB(j>hcb?B>`owXqcL{B6GoKmQw>THq$KP#J$$QevsoT+?SjM~abl(=!-=~J58*3K"
    b"`>jaN!wfy}M0mGMyk<_1+u+mgV0(!ylyC9(a8Z^Vt5cINf{kV7UA17GGg<&uh8p45(kJ21%mABwCovjt@hu_AOk4DlIZ$8_V1I_="
    b"+?wsPW@VzdZK+u(SgX|Wcrd3@EM+_g9a=P5emR5T<x+APNZZrgQ@yEJcKAV0=*pC|@(JW)wPfBZp}BLAG>2I96Y!h!!%3*t=T|*w"
    b"6(@1eNXRY1NbC{<)Zk|~4m~q=^fGjA6u_iVta%dpdrs8sg=YsFNPmSHG>}T)&QVBi!nc|Z>2WUEP*_5aHTpz`0iKLJ;G}sNz)u3k"
    b"vqWdJOTwd>F^>LQu0BYv&gHrryBYWs0DP$nF7se|Zp_ndq3qM$dXF=|A30Nh(97$Qz)uIn2nO+9MkK>9XyPN%>>UM(8ve5b&b%U~"
    b"-_)e^r$&N3n508X&p}MvtGi&*_)s%;I1bk{Gy?vZ0d}J{9PpN3b=?F$E|VtvX2zZfYuTr*AIlC=to--IhLPhl$kn9A7G#g37rQ6c"
    b"t$7R6M2GzM`R#&M<XkHQlJ@}Zct4FBJ`$TIZ;zSP1t|3$#J-`pnwEQJD)$R|ov5jM^$fBF5=Md1s&2t2&TQC0Yw_(6g5x+dd}2;&"
    b"v-uMfKY#-<xc?_*q33~^;d9sa-S}{QKh%K5BJ7x)$eW@85%a@|mg4?vPy|A>%nt+&GDx23If!VO4c`x0cU%U7HsZ~dWi(>66>W${"
    b"{;nb(JWBA3&ls=y-IbD@E!gQC+mtZ#v*KFh{GPZ7{`)aKtU+8VG`$(V>{kho`*X>}A~7%Pxiwb~c@XiJU0u(#ffStWGFaYW#w99F"
    b"yC1bA4bX+objJ*(>k9xH+UrC!1Aliz+#qaUxFuxX6CIaT%>dAfof&xWlmp0=hFAOe1KLF|78)+}j>2Fv=4tXl8faloc3!P&Gz-F7"
    b"I-84HGLPkHNnKRpHmm{k-%-bfcm25lcTBk{==us6-cXL-x>ey|QJ|EI#3}o}jf;_f<37}KEq0?o8;SuzDp;M<HS8$e+83_`H>)c_"
    b"n70_%GJCcFB1U%P-En=?go!33I02~Nm$TxiU5j)e5fVcAn@H%9^US&>g0+XH$KY%B2-TiZt@0s3i|H~U&1k{<3Wer@I!$=5O_>u}"
    b"(pO(r_ssDzZq}BU3D_yr4f@Na*7HaV#LjV_w$J_j)r|)oU@dMQ5kM=C<!HmRd0Z<X`q4hAqFc((dx8AP&22`01BMt~8py-v>h=TW"
    b"QxWCJ&+#7SXYZK2LCYMAcxC@=10c`2{C&B7W$b9o>#!^51B(<Z2g_|B-TKykZpJNLzJGceV_hI6nWa;PN7!B#w~kTt2bd03_?#0-"
    b"?M0<!`I!uD+EY4%NHLll?(r@rGM4jg`qti>D;w7Bl{0&jR;?56iL<3l#=-z4q_1QCV`1RKQ`Jy)?F^F!7%dp<I-A(>davyjvz034"
    b"?S@~Z52nfCQe<5DT0Ou7x_$4d5Q*}1FKbKFLK&iDQ9g~*t;yFq&*RUJW-lvtkmZv>eD)xZ`kisTWjsc?>ve0jtoxJZq4D{DlzIx%"
    b"lROzc0xbx!fBAi`@X7}-{yzDwP?`uVcdVlgO&vHa(dqKh{o$K#R=<A0i4lzzNkuoh!A*6V>e@bAlp+#+rcC|3P9$S|hw~EZP-b{3"
    b"A5CZBv&9PFc7EYrv#!jiHSUtzk7r{nCF6W-SjKaJ+TZX_%AnLwZ0G6F=4n$vqoi-S;#U{39a@yzKynkCdE8-U$i*eMifeIco9BM9"
    b"RGD7*Zu%?+XR*DsR>=9sHvd#(Dw33v(%}wp4Cf<2X07(o!(}BR=Hp+KJj?TX&zsogD#bqnqA!~?nl<fz&~1WTF$ppeYn*U6j`}H5"
    b"1+PjnbPS0Z9S0&^{%=ll^|1Kw2dy{5;n5jTBGlb*Z9=Xw*7FKRe)M>tON9>3uXoJ@L+=XscDVhwx5T(Bd$-AU=p`J)H+br<x`);|"
    b"pK6dA`%R|>*eEN_#Q#O9LpEhQ)jFn>wj=seV!gur4z^zq?(@ZqY4X0A&eIJl@`SK6(g(*>qsr+-p{Mx$U<-!f4u-EAJA#w2>+_X1"
    b"z~p2xaydU0?3$iN7WnJ_ixZ5Akk6HuP}u^3^(<XP%O7F31S}02057W;o{{mfzoo6r^civgn?N|o#HO&YtMXY5%5%GS+$csarjp~?"
    b"ADQpR^E<xa^Q@!Un*<Z|3#1|nBm{`N`0t&Eii|IaXgO)uaRv`Y7*hW6P4al+br`Cp+ksWl<3x-1w0bzweqiBlYqVz$aXu{ATOGA8"
    b")LyLk?PN`rea0|ks$q1%j0`9b72wO#!A(|9F1&iftutO)B8%pTJC<RFSQ0%sC%RfXd)dW3)m`@FxP0WE8Q_>*fZ(_C@n0$~`}Z?T"
    b"DfD_A3THQ6UV@_d5rd_r9+ze9v=N%|yU~Harp<p|<oF~*2WN=d%Gl}+Ocv!JUsV%d)mVXu!|jS(ys}2)1*DRkVcx2V#yrh=6T#V^"
    b"wvc)i<Sg^SS?*wB=(6uAIirtg+)QYe)@c@A9d=kF0$~FgYa&PFA&@hVAB|cqNo)V=yFLfi;#XnjBzWfqcoom{B&!O7Q5I61F|`f2"
    b"t)11PQ7WW+qC_7I6yqf;p&Zln8duLgZwROifq!54H?F;rTi1TbY&8M;jap%B5w4iWPHY3Hh!0OxnF|DI+@-xCK*i5yFxphg4*PJB"
    b"vkfou3jmJPZ>|Xe>uzq{1&MLwb#U~^`OuO;kARFQq24f0uA@R_HVps+WQ4%LZ|KJ`*mye4OS8@_CKX6uLf2_Gle-hi1#&+HtW~C@"
    b"2+uKxEX%+w(aP-t8#N#Ei8CMxt^qrGDqsa<2PuoQ;8Kvi4jQ@n$l@m4{8>Z%+kqYR!-=p<!J7uSYRkUybAMl=b4;WLIU)|q_PDKk"
    b"v<TUAsm^dZfhzu(9rkV(Ng?vAH-2(g{o}0HehaKC>5cvgR%(;1Q3<>_ix~!=JK<-$cF`||3`jzcwGiKYuNkg_WVj84rO%01&8@a="
    b"N9&W5gq5@h@0jO2dGeT*IWj;Qp}3}0NzpUV{tY?a1r8A{`z%E7h+rUT)kUg-Iv!vKA;1OQ6=Q9XDHSR@_&2%xcVaPpAqq!A^=FgN"
    b"=Gf(;HD1dN!ANo*Zn-8@cgljyM^Pn+7yilTL*wXz9;!KA5`!yWx}F!&b<c?srq#Iy<TpB~doRp(RA1SU0AYG6z$qafNp$W}%vf2e"
    b"WNNQe4Yyat^x%3&pV2>Yt^>0cdY1XxRFvzk?W3sgsy7x7|7tGxrzH3)z$V4kw^MvF!dNn|-cbbT2~*G&UV;1Ta~TO8K+yUkh<f_Q"
    b"xz%}kVLDc@EsADm?RMV8C0TSqh9an_N(@spJ1x4JwBte~yEBawu_;~?EEsZ@BIfVx-*)%rN3dDZwm5jQ1V-B$@=s9%%<WhqL7Hmt"
    b"6GlZT>WVfBCqO$$7~?*Sz^3$!4izw*SC6-d!w=Bn;TA-2Mgi_hy)HM10G!avg`3L@B#Lqsd5lkq2gu|e6=p$VI?AowShTZ~6F2Q<"
    b"WN$HXb`CST>$7w(S~(mWQZ;IIws2!~PzeNkkP#4bdvMAd?BJ`{fRLlZcoy*fKln2N<|$v`p-CU<v$AY`7<2#9+%L~%*JkGhKvIsP"
    b"F92#XWSRk1$!NZ^QvAm*#=*2$@@ySS#J{(y`OLI^*u02*D>J{tUy25!k1XbLdQEf0@(DK8ylFjm9HkRoF`30_)j#jUQ`aweU7#b0"
    b"YyS{x_~^f7_+&bZsWDAH?@AmoWgDnZ8PuLP!Uc|uBRmzeW>%cQg{5!pFOUi|4ncQ|f;CEZgw^7=v0NVu>d=_>r@v_KW?-kzKZ+ib"
    b"dC<?X9t;Q8S^Y6oi@um{3A>S}GW_}2t0muyaZz_OpOUgxA-)GMMfy-<Azh6v^cC=!g|3#FDTT+gxYk=K(JJ~aA4ZH`_%(qoIBt|5"
    b"C9H01G1AGQYB-S0JMMfPMgC-$VCe~VwPnQC!+H;?WAj_ZgW;|bH`X{PxX9v}_^L*WYive?Z##OCuoM8(&j)dAwg76tx0Q0Z?$3$)"
    b">CT#?^5Mt=cQ)7ylUkAY<3*J!Vx$eGhqfac#%$?!ee9bkP&+OHLT=bzE+88o+TetZ*t^62URAGsHXm=l^*5^V6$?-Ji3iE`oT84&"
    b"HnG#z3FAr+(BWn{V}L+M3@!p47f=wu>C+DHOQC@=VA&O#SV@6ebu+EyC*N%X<^s;MkNj#9Dv@6|IpTPm6-k>#^EjP0;$YS95fvIB"
    b"oY8-eR)*+0Z)uk*By!=^0x}DCm85UVZGJYfbusGg$@jB?2b-jGByIn{nYZk|=qtF72P@5$KBkw$HI=UjCo9RB4<t*AFkLGvz1D!*"
    b"zW#1J>RSr0*AJLC#)Y`a2+?~vm%$CI_P9Q4o~H^4i!|=;v~vC@x80~j`VK#PG-e|a?^M1)aP58Rzxx$2S%1l$VE_FUDR9K#dTQNp"
    b"s_P2F%^v_1`Y&ch+NAlho17JV+%Ze5&?2#fW@0`5zs<Th$)h&z*T?GOcZp}^A3+Tt*!QEi?bTf>@uFwZ(D@iERKDAzj&VxHyOCbl"
    b"Pyv$&xm?_vKbt~^>wC4Jm1>@qp+9V=`6akm#r@>ZNPNRt6^JgDHa%%YB}l4Q<JMu7>^GZilBwsF3F5}^i}#Ne!)wR-s9J`;rU?f!"
    b"$XB6{<(3LHX{YcJI|U(GglUXX&y%u5=m955Y>5rxfEkH=HRE+58m{fP28tvD#6CAKjMac-0A_ZVL;=fitl1IWh>rykJ@LFUp5w<Q"
    b"KV-H!Z7U5OD>$I>RT=f6`55ut+dfPamH_!gB|X4<QiApU3N%5#Us{`QC7Ewy!_r$uN)7)MY`**1eQ{J<b>#)nJ{BO*XD0wD5e{-b"
    b";CLbOzj=cWrrM97Z;;>8$JxML{E~Ui96!*G>F~g=d^_vZFZdFMLBbvrp-&2R?T|CcmtPZ>kBH<7clGSSmJg_f=xd4w_+kKT(O4Td"
    b")CMKe&_lX0gU<yI|E2!5cnYH;muR_NMl~H3j^17p+*=~7AO=uhIS(^IXz!dGpH*m%S=q&qk*C`~m}p6|#~PWraxQ%CHn9n^fUFU5"
    b"GG8kT0+rMvBg+7cp<h%u{wMy`+jmbL<g!-vdn&xL8{H!4csPP|mC;F2>y0=C<F@c)F>Fb^aJTXw+FqZo@}8n_QaxhMl;ZCr`~Jfw"
    b"&K`1wbr$gsb-x@PNu`7?$ihaT+xVi);YGr=+gY)2i!$cZ?(#iszJ{n0dHNNuHo8x|-5H7==R>9`F`<8WFShuUH_qLM`#1aT>x$3~"
    b"7)JXq)zR(cQCHJ~6ef)G3**HYJY@AEcRkxQ^{Zxm`Jw|en$&J5_J|v9g2;I7_x<5JxX@iL`MV=Sn2-ca!{+Xd3z?NvbCAIj8OPZC"
    b"zM|eD1?$aU!E2I|yWcmZtHcu);BSK=Z_U5Lp$)DWF=TEvUc*MtmHeK=Uy$=Hg(nYX3!oCg0_9!WiiqksbQBeCv4NZEr(;LKDd+pE"
    b"lX0GctJ$|x5W*mhoL)B@2QD}{!qa8CMZr*OGMr;%5+baTbJ4r@92ci|Y#33NO`{E!lRTK&j=_P=vSObO3o#IZ#qHw(IiC|d0zE2V"
    b"Pk<%Eh@0i(+LLarr0}S^9V~`ttdkocgnA4P2xCKu-*zW#@G$-7x~3)f)hk=kabuuue7%hCX;QxbzqePd=`=awDZnAk<iJ-I;R})<"
    b"%_qA^!{<~FV<<pyHVf8kn&hJygTBy^-k#Etwk8{Hiq;N}3bT2|kC9^osm{cO68t86fEf=dYsG&oT{mnQu6)xTz1|y+AAj2O<m(!%"
    b"9@`t&et4FQ&WB+j2->?E$9mXVFAK<N|6m-<NLKAnk>99EOQz3?=(bhr?WM6W-1d%4f-1`cRXlYZtqnzXz9ZB#`(sJNSzT|2nJ#U!"
    b"um^qN`JgOVw~+Ys(YmQAM8PTETa#S=?E}{vzRzxGVOEc{f-D-V>GRkz;IH|c>mQUe)LgpVgIl~HL>((HC~cI>1>w3_bXq>Z)Lvq1"
    b"m!scOw~1pO0dm7Dr*2fui0kl}?tAA(w|jkA=9o%(Qs9M^<Q-*m=7TZJF!nsL!)N7iuQQk52}Zb77Hu@8+p*0s)|rso_4i0X3kr8U"
    b"Q6%7r&!@Sl_sz@+_KJYH^XfQ1+!1-;qHlcb@XfN$d*??4Muna11CYTB+Msw=^8$*~odoLQ<@J?F;lsci=C}fX<TNP?DrsLg$ubrj"
    b"7YU9K5+Kcs@LzasPpJysZX%(A9q&YNWq>jtxO(5Y&WD}rYP#U9ImSXcXW}JIjBz>6?v!?8JxHqx7!aKwxN(z|+jq}O?8mlyHO9zm"
    b"%3fqM&Wg_sS^+T$(YTg3%eqIY?G2($8bkG2hw@9zum~T2BISSSn2?j2fVQ44T0-_`Mfj4bCi$QiG62flkMO)86}rVby+OV+ik7n+"
    b"O;uPSn5l*d+l1`y0`kN;*WsoE9_HDyLnu2fGUi8t*<4x(%!W8M)LEm{wr87TPYe*i_TgW62REN}ue(BVHc#wj8G2$hCktnSIVpeT"
    b"=NECA!8Ec<urorEetS?FN^JGujQSW=p6<jMQpMqD-Ix8oN*={R9Kwrg_o)vJ55n5jW|NVrR(aUekenbplSN*@w+Ir6f{cA*(f9N)"
    b"oAB-Sl4B3sy~ugj$_IxwG8hkH=5kS<aK;LsBs1QsyK+++G8hD8581?azBx(Bm9tAi2v;#lwrd*x1;wg9*aMqmn+gF8S-=?^)|1a%"
    b"+k;YFosFGDoe!=HBg^D7i)48Ss+r*TqRbpzIV1d5!N2~=0>;DydxO8>P)eR4@Im6nRSS62#Q@)pseQ8MKU&q(aZHyicWJ{l=5|ZF"
    b"jdJsniZ0kZ$SCg9Jo|_z38>58y2gq$bVt^m>1>(`F|{~+Zf5knSG>^9$Q&mFV8~DXXo&824IeOodc;V)y64|0@C=FC2gftK(+YW$"
    b"a(_leaWVc8LK^h`XoAO%q5_;}Hw;1_=i+Vh@{8UU5b#FLv;^jKI*BX=ByCo)nwfyWbd)t(QMPJogXG$yBKdw$#A~tU4U4z;EWk9h"
    b"aI;g<T>2uO=PNUnUNqcxm68(t`(_?3VdXb4Ji_i0e|(8UjN5EJ#Qy->_lkn2Eg0y=luWgE+V=^r_YNBj&Kj&Wt-{G{p+Uzqf5MF^"
    b"pJu^eZzm+ZotQ(oO|A|`NbFJ6IIdGhS}GU}lQlmqiOs`PE4xvZ<p}D~lCVzlW8^fv^MaL^ZOivZT=|uRt6t8QrU2#ZqByD_&}GE@"
    b"sARtZpHK!-0KA#x$}6rVwo%8&D;GE~2}JpFZ10RPw)}!ivIySYE->k^gcO!t`0zM?6kKrLv1!gpH^NS3f08&$i<cN6oUst~q)0ll"
    b"5U=6qd#d&qTr0~0WlH8oOyujl?MO*Oe@YV&Cava2Ud}Z8+*ZPd<h6dQ;)QJ3F<{hV-QO6OkvD4;H$SsrC&U9^0=U%RW5A0?mcpMY"
    b"%<wX;g!gph=U5KXRiOTc9G_R5Q|PV&#{u^Quq!OXZtIywj7;l64qud#*knwBfiSctgcxd&kaABDur13W9eHg<Tlp7`n-$&jZl|-r"
    b"ymVZU!=PB*Ahf6fKmwE)W#yFNF|}-5I<Cag_K>mU1FKHI#-Fkve`NXlaUNh3iro|W<|K{y4@r2g)20MX9QCg&?{n$4o)A;&wXR(*"
    b"n->F<u+@?BooRAScq{H}4_%F@&lc5^O;WtpCAUbg;~Zi;PBovtKq}Aal^QpX=Z}3QvGH95d!Y6juL;<9@W)lrPODrhsvXcEo;i9~"
    b"S8fOBRqI?hYogd*=G&w*SWuvV%F5G;W+AR`s+&+PSXXFbs0|xvp9;eAf{jLI+poZsswK6n+6;*9i`jSRgaG_;Xs&0L_BK`s!VGN="
    b"6BpJ*-(RbnR1Jazp;7L-7~xy0fU|}{s2Ra$#<u3p%nk+32kD-_sh%iC*SG?V3Dp$CBqm?*F~*RMUY|7o%Y`uYD5;o6Vtzs~iAiQQ"
    b"GyESc6pmgpAIp#hYwB4Ro-8|9O^)XQY1?sG>BA;VXR0_6Oe?ZXP$jje1@+PA<zxCSkhaM=ggVN16r&69vPSrn8{Pv+6qkL{)hT{q"
    b"4eGbBMNt#Jj(iffc~TzPhfy0W_5(CI5^Ms2)omAay($Sf6*)0P>Q2A}kwgYZ@fV_R#h9U<MEGSg&gqQKCbddQWG8bWeR-fmi=n38"
    b"qrzLKZwZ>@qG$i$UGC*hN4ZQTUqB00AbFfGfQ@>D^2y)7J3k3#(mGGlhCkoYdoRxKW;C^>p@`@}rw~XLK&bESfY2MTe>(EDF|5kY"
    b"OS<FhobjDR^nC}E7iI1#jtt7Q)0))ToE#AbyWX2!_qm2;%1%7|7@bIYAe4i_yP8gylLI`Ml}`+5F11&b=`(VxTxhs1;MOWv(H)Yn"
    b"bai${=-IB>Nsc@)vowj`f%f_<cD8`k+*`O9!7m21<=I+YNE!akT3fNOunRJCTrOJ;nD2~bZkpNX6f9Y!O5wgRb6<xGmZB#$p=qxe"
    b"Mj&An#F)R3^&?thgHYvx6Gs#FHf2csKp<fFd@P^lrfFw6Q_nw6HT;u@ODs4CmQB-hTLXZ*HvHUz+>q=;KW;83DUp2n3<*@Zk{a`D"
    b"nF0&ktH;R+auswbirI1yyyx|j&ez|6$bah2gL;K1pq0%HiT37rB8X)n@Gy={Y{N453Cl`P>Bq>U=#%COia;8SiIaY8uMMPkX<pqv"
    b"BWjud-+>pUe>Osf03GjEqAp)Q_~){~rfQ%9%&%p;txCmhaR}1dZi5KA33MhanH8;v>#uCoDX!A2;ELJ#FxtC8d{osXap+l|B5TmR"
    b"gm9{p-o=zM9`YGzq8(i*fve2?vDgxp=~l8r`6v7RR{yaa5pyh3CujN%W94o(@JBwj*!8Y%-Wj`_{S7)o9_@A;k~o;OyMd(@<$)-+"
    b"Of~Jc>8`eGx>m0^Obza#Z$cfNRKW*ul{r3ER>+CQia|E5vzC52fyX*|r|kVzP_R|cJp&}JpfzC~uB@*uHAR2KXrQ2pfI%39F}$ct"
    b"EP#zE+#s>;q;-sga&&wlZdhzL6G^yEmmW?$aTLFer6ToMJS*FUOygrY7%zfH0{!#?Q9%*AcFs-9T^FFZMzVaOAo4+mX1U2Uz?1`6"
    b"sBa#@icZ&N88rmxzPd+s&kv;~t3S_|M^EoyJ;bq@4rKSm{J=b+fU5|>AHL}Qid@N0Zl3|T-MwLeQ%jw0An57%Ry!DdpZMG1U}8T>"
    b";J*Iox4)RPiF|*{u6Q6*S&p~OaE^}#pBoA{0;7Sta-a|QLgVw!9s)(+#=p7xYsJ|@>kFkNnHjD!j*y?;=tOUZewg4dV=~k4@M#)C"
    b"tp_Gsn5)HzMqPfqy6D}f(&aQC^by8<!_7;=>8=k}TUM75+)Qa=FULq_64P*P-pkcJFP9^<A4~S4IQ1-J$vgtlMq&{b4b3LK<+!>@"
    b"EhIt^ASu#<gjvTVF%;XA?*E%Q3%C7Hm?9Z|ARJTAD1DL0Hr?B(ar-b|%~0ayNvL-8G&t+~(B(Q<dK;CaDch{nkj|~P*|O`xdi^;h"
    b"<dx20u_Y)n`wkZ6YV&7vTqMMN*L5mX{WVMVqrAJw$4~o!>zzDyZw0EfgFj9_U(7>W2b0(U+3PKdge+sK#_gp95r&^wy3cptp-1AM"
    b"2t1`q%PW6Qo9)#8;pp!p*x$a6)m*@4o+QKty0RIR;N?BR#S|W@GQu07_`sK!V6=(=9!Hay^gS~;wy5?FVam+aDve0W%Y@g|!*Vr+"
    b"dBJi7XGx5n-%z^nq3idM1Fsiwg=Q&$4hxA8s1d({?B~Ju(5ng-`;Z6x7vNS;|3Sojy&&Kom|hOu@JHdE4VmO^Kom(PHk^W7P)#mt"
    b"nBjtw3^s*^Nao+_NV`}lm{XGk45)vMWg)}AoXZQ0szLd=I#aDKsth8?7cO?(Ed8>3?Amt!<~9tlPqax1Qlq_9FCc3bt&6#MCveI="
    b"T@^TxmOz`64gpPU{>0g!$mRQPD1T^~`6D9sM1X!vN*(jR74V-xX4m<L1!*=1;I698);t00%h3iEv*qlMc^ZSg&1L&`v$bw13^b2b"
    b"xdSaCs!E%9y=<3`iYxXQ63ad&&HWm)kkFvx(F+!%0Xg!1QlNy$6NY!4JxbMJ{hr9P;>w31`ekTYH$Gk+O46&gm-P!f$GSl)1w^s2"
    b"K`%tV2K}XM+Ob0p#ZWE@{&6<t)F3BQI~$&BJG|d#i&E%fn?<~dT-?|UrV{|!7-ft7C=j`Gx4CEi!OAc{ia^WX>GYT#Ce1g&#W@t9"
    b"VVGnJC<O^ZD&B_#w+>o?+J)LHfThK+r?zl_Qf7T~@7>2#bDtDI1FUd)-1pJJkTcZJ?WnH%<ea76W_A~{<qrR^;j`S9g9#%{k?}UT"
    b"A81(!w}b_kc+bG-9*|l_GZ4$P8%rki?;U*&>Q5!us&1!vqdF=U(oZLrxgi55<JXv%3IX2tk-S9+cBD@R0CHzN;%=n>2u$d^qFX;n"
    b"D(jyqT&IrOI>1)-Y(+L63zToR9<7`Mg;G<iIy|y+P%gOsm`@tXsxzP0$3wCc$OOG<uV0LP{TL@F0i>j6NbZ$pckbXzo90PC!O1Dn"
    b"SnzrXaK0FqdjW+Yh!kX?EMoH5B{aR<LR_k}#?yepckY?aPBu-qnZlisNPxQkN1i$Rc}DfW)9^!A)?DjS1iyIAgC^k99f;mffLJd9"
    b"-T~(6TT?}kMabDPf!1VT@ny~nIrmQ)6Esbg9xlus=0Mv@8jdb=fbwFPFBg~c*X@jbv4&^_Z$!Bj?sj_aXkbD#WD<j>oerJxww}mK"
    b">KRy5n2ZMk7P?kV(^yt!)h&^b)|c1-R8n4SU&XVajtFiQMEtS>IN@XlK|X3{IKu6d9x)PJ7hM-52*8e1;!k#}wr;<SfGbcR)UtKX"
    b"S17w}k$Xzf-IX|U=#L|}RE2@qr5NjxzR8*}QN8ve-dEuedAL{T%CZ9ctI@?(dEZCx54YO1K8-JjNDxw9*z7ru<u3mTx(oy**kEKq"
    b"%zoS=Sy{yBJE<4N0=|_8>()}%M^U*JiixUd+ELQT9Oq2jt~rh}F*EK<h#S0fWSVT0zLz-Ll7c#F2a|>RrF+`vdv1NEIn{UYM$0|m"
    b"y%KFQ1!YK=zS#cvYqeo3$81sm8`3Ige4Gwsd}%EPCbh>u1L^#!VxkTSgIJvHNR4TnbuOcGosG3gZrEpIalx~weyuXciK_L%B$1zx"
    b"@Ik^4m|>Hoz~v5=Ee+m5IbMu<=x_SKxstH`j~YtiYd>gyNgg$E;gF6B!gH&!!kl4JbYu8NPP!G`jEz3%4;6M!2FgI<R6+&YBBkSM"
    b"3DxNv{10<2(KrxaooG&<P7Ot%t!@)ET+;gqo$(qEtBeSI5%$N)$8gfEe1L3xpj-DtLo?6;WA6fv3U+AVyJAuitUw3`jyV|7oy06|"
    b"gs3t>31jup^7GNyqB`W|IE##`x1yf7ERoJ)$Eh3We~A$)QG}ZHrpZS?;)Kq*u*fT}G~P22mz4>rGkn81QDMa|5*h|4n=ndmLBz&6"
    b"Teqtt)?5dfJNkTbxQtEfj!DVl3X+DOp4>-h*%PEoiRoc|n0-{IZkrSgX<XE(ip($DiU}f!?9Sfy7nZw`GjeW%_ECMcx};$So<;<="
    b"vpV%|S3nZFWO6Z0ANx~5e#z)|<LhY!agr|I+t7HRVV#&AIzL$1lU8_7MuT)-I1&~hX~Azoo1pliHU;$C@Ia%Hqry`9T-N4%lA^1C"
    b"dT(4aI*;Q@*BpSkFtEFph2U=_up-d%<fE|+>2TUPvsJ!?t7&_%assBaoy|j5UN!_=Lx>>+S}6Tf_4I07+VXz`*xuy&kH)K12oBw2"
    b"5xp>bSM@5DRL~pd!!LDkh1o0a+5QK^Ku>sI{4*x^mifmSXSLwewXA?TB$73kHi8-S#3BQi?rdX3Tu4~)kuhEXoMKF@`-jtz{5(@U"
    b"T}lrw=_u*8S$khCB&Ler{HM1s0EnC4Rda-e8q62_o5Qyd3oK9IE8qV(dz3>XkfhLu*s|oBmhvbJ8NioIKFP3K!;w*}@&*Eo#^>}h"
    b"X^ixk4t2~Eb^^SGF%4GMQSYG!i!6td2}e!ILP(!L^0nSE8@;+2^qF*h^{ZYdbxXM8@>m9u`o;E~_b?xhV<Jq0Y&F%P6cVVLEcw#("
    b"n)coNUW7sv76`ylTg|QUCjY7_pM^>~M1=CZn|%Nx7xt^i!X=dZ>k^b1WL1Spa0&1UVCFJ0d#LG{eQ1sF^5-dDM0M*HI?m^Fo^B@3"
    b"#QYqzCIxn`euVzc^?~Nd9w@`^D~cC^Nc%H~B?Y^rn40gXYb>Lo*K{d^4Rusd0dm!zX5+SKQ{H9z0fk!dGAC9*=Ii7F6-a=>15g!C"
    b"0sPtJQ_)x=h7uTPR_r;$l+7d`;-PIQkqy9*P$QSq#FAYYnk&wlXS4dPAA3yDa3!tHfHk_`O%Y@*u?Clrf21J1Xx@Fr{y8hhkSMyN"
    b"efcRNkI(pfi$Acv{>o96(I_;)T$S~qU;z7zu*d|``i$wQ_dCBWM4_+x7!%K+L&-=atlNd~Lo}qU#?)38sJ)#k5j`8#$@$0<u5J*0"
    b"35?v9xizMJ#SB2R-w7DWPHFc{$s|Z6K`9hq;DFIBlhWGdQm$dhEXyg-@M}cwFN#*pSYW3=+RAWJ!3x6_-zV$@h|CL+yMB#tLPE>|"
    b"hVPki22<)bn?uyUri>sA1T&xBp6vW2V+7UZxAdaYQ~-k6(?z_apzU<01-W@7L`r82N(coqw5#W|)rb(8+#PV<y=>FpjBhZ8FQy@`"
    b"|9Z8o+5nH^|M<DZcj|fTQsB`7GGmb)Y*0rR{Nh5rI3Ds2X-Tjhg7b!w5q*9{%vLakhGYKBZo3q>l{bqbZVOE_@cHoGfXX_4EAb>&"
    b"idH^-ra1*7syAP*uJ`H9H!AnDns3vRMP}{odU!OkKAAGB$bpdXzsCUF>4E_!5kG-#h~s@&QSfa`P)<ce%O#kRY%3HR7ws-Uy%-8c"
    b"|GvR@fk~N>sEa6Ukw?*IT)tb8-;dpJkwtU?T&pN^wwcB9g+$hY#ie;ax?7K4g8EBfb7oQGhpZ}oXjDsg<m$}aDUc)V5$oiGF;R<)"
    b"H?eH{#AkYoo76AYZHN#?+RA!{IqfyI?jYsArifjt*3&F63j33dhViXK`drd}RkaA@CP}(UmgpLau<H_O#5XqRI~z8X{C1Tz|N0ij"
    b"SecbD*;`+YTse{?pKn-s3f$<*x~i1XNP;DK{p)yym22SWiW7hZ0@nAJP>4+@s%#6YTD;Z?u%4Z{Gmr{2T_soV<dq$<+d-cF1q`mn"
    b"!kZ#Q1ER%j>@M9S1sQ91_-BWP-p1GlF$!Uq8{(&TQ_Z}fD}o{8ypn#am#S0Qu)4&%KxPDmk8+-%1+lEBQ&|@ECBvC^3-3gDAea$w"
    b")4t}k$!6azWc&i`MV8=i5BS#{E+=O#OUeq0C1t57%d<(N>HfeJ$BdeXux>CHP`z|8o&`?xym`hVAi}3P;4rwvVOFp#VE^n8P`y*#"
    b"+?E_zDN%-=X6l-p_Z6{*Wl-}X@fxjvy8>3MV>iF`&y<sY5Xax&kkL1>On1uzwIb&nvNEWlX0ns@DH|pAb?|UK5yOrG82fYL3g{p0"
    b"@e}mHBczIJkyszyMc%eVtRmq8)iucu?fxj1_gRiQKzr_6SkhO=I2fxKI)CUGcc<+~#CMp1rcbNm<#gX|9h@M0Ac4v<3f?r2sllAY"
    b")riuB9J)DkHS(J$8r#p*#tWW&4ye@r@M%zXkyW>+qty0m1$Z1Xkb3`lXCTZZh&KCWozMEk;b|=E9Xb(g{V3-sJ)bQ_x*%5%c@6W="
    b"4g{r*a8ZPuTv8c0QwX>PKwj=eKgEKq<v;OwF2cF*g#O6rYBpr)Q3J&l@<uGSEoh#7z;*J{S;x)Oc2n)UJY)Txyz009WE~P?(4wnO"
    b"qg+&MkF??<N?q~GuApZ;?U}sPWmkUcvINwK*Q#->5GU&-O8k)LqPl(j<Hy!13N>)hJ21aYAzi1!e(s9@+vD<S)vdwe_h7Wly<Q{T"
    b">YhY4&)Nk4M6{e7lO!mOrpfRkKh3?LQQ4W*<IkE9SXg@m<%#QQdpNF=oK6mryg8s^^u6HGF5uWoL<NYx>m6j=%9ef%Pf|d6?e#eL"
    b"lTI%=EFWi3i$0t2Z<DJQ4>D42ZIO_yh*#qulFR<V{Xf?8UAxd%rYXF`_9mX%#K$@1k8ISwk2aFLEusw0XSd!j*w%S%c##pYPxQGr"
    b"NGkk839^*+M08%<d5oFuv>VC~ol&hJ!I7lk91yW#J0OXFOgcTT;#>YJ2Io7cS?Au1&8}*+13$D9c){GBY6c|K6rWXjSS>m|*0}mq"
    b"4j1*m9{yoKVCs4SXn)xBhS7o2y--nKODYE!&6aNRx(I_uCj_}d`C6-i8|yBP4CFrSmhfG0rF+Egk_551jNrYv)9$A3q0>$<9Na@}"
    b"2WOZ#hrU!ySGn~c!B(!&i}Di(Hs|hGfV;jOI0%iD;0W6AC&5GM&y`rI7XRng85%4i=hJ)kN==0o@l_qCfljD5vnRrvPmMTKWB-Y`"
    b"7+&>uBUC{Dg4M!m65KGf*bRb6Oq<6J4zr9jUpvssXcOX2EcaqvHd1KzEcijN1#L)l=d)L=VDCYlt8c0+E6Ug6d^9jkC$!Fw>cxR&"
    b"yH5{1HvrNo^OVEU&0Ub6PY&y%VuzGr=(Skhz4p}K3Z^In=~>p!EMv>;K$`fox+XRd=WL?b6v>KvvOQ`9Gk3QHrd}WeVx-WqvyvpJ"
    b"<#87l)_3+jX-JT^$d74xYbE(AzRVFopihb69!d|1$)E8pMsYK}EvlfM$Uu57X{l!6T;{<FTBFfF#z;|KXU*9MIDd>h0&^u!6p%B4"
    b"B>isp7@Ctjs5Q&x<h+)0e9r-BW`KYXgy2B&O9!I#L#S<fd=ADPFM`&trBae98lw{$rfd1Sly`Svlfb3<kzsK{@Q*AqqWC7rguTzc"
    b")f3H$)O^Z4o<;ckSHuo*LaP&TH`&MIn4CVn^RG`<Zwy@t=Py14Wej-By0I7Dr9B+=a;;k$JA}^FGU@7V^dW93FbGmV#_dS3C}@_L"
    b"KFUWbd4%9%AtWbF0Zy)!=hZ>vLMTa#-9dB3cX$T?+PW#qU_k-kpBh_gZjn;OXee3rPWE=<uSDYbtT!$_jC-@Mx*>SdQ6e=1%7pxx"
    b"D}Hj=v_=JmT64K^AB68mc((rYk4~B^8C(i!mqxzO>W<l5tC4R^d$@yw6`UGE23O*@Tl~bRyK^TNmoEjyvv;X<j79xlv@pMK|LI(L"
    b"M^#3+?<q6?H^Z@_+w0tkAaZZy@U~_sw74B#SczI&?(Q-tXj38SN5;Nx*y0~==inAF@lKFdqHdn+295J1fFOW$2b>7~y~SrE<7&&I"
    b"JxNJ-r)iU#uZMZwMy{^W^5<=Qbw8dBBH94kTt!kLR8j>GKz;iav(%`pJrr@XRMn;#;8(+*+34u@(d0Oab2RaTR>d6tgTJvKPw{{4"
    b"JsS9DUtrvyxkX9D#Cu0{Kw-Ao+HO6SWvX8i8K=48gl6h9&6QYU^L7tzv;Yofdc0)$1mXg$pf4;<3vsAvl`t$EKhHL`g;(#jDoasE"
    b"-SH`fPjYX}2OjZgBVQq)JM!0nSD}Voz>ti7Ke{LLM(@;D<*jy3-bly~W(P>0wAIN0vD~NQjcy@%zzDNCv9lYF;6m3%#a$hkO>Gt`"
    b"YOVkYR~NS)fev%Yn4*H)->^<S5n|(V_8PA0jnf17Axt9pIM_J3H@GKID)C}i_1#4UIrfsBw53byo0vsB8^8mKZwEYxi2Aea)`ph@"
    b";}P}ptqX|(n6DL^j8i!@M*1fX8*E|}M*>^DLFeg;W@tx#-|qf|fE^9JbxhwB^}e*D{U`}AWp>TD`eVjSn9sFbld`h`G?0lr7uv1t"
    b"jp8xd1S)g&?B`1w-4r0518Z<LP6lu8Syv(gs^~)vtL4z=SOyc^<Nb6a%fwVn@$(C5@#eypQ3vu?f^_xtBXgjB;&>IS)q)XojZxEN"
    b"TKRMHJwFu;PXS+2DhMzQyt)?)4Y<b!B;Zl3t^=ZI7ZN<F8GIVkoMR3pyLQI3RApa1>;Mtg2g1i^=4G}90!qJc!I2#;9n~ti``Mn1"
    b"WgUNriI^tzhMraD@3xiAs^tEJH@_rhB0EaM+cM606pPgq@BO<07>{*LYXAa<B)9es=h(r3Z9o?MC<^6mwRYcvmDeJ4b+I+EIfapZ"
    b");m1qIr=j-8_CHe+@tnkF~$Z*xBT73B#)UWHd9k{VJlf~^tPlCB&*0HX#KwsY?L+{{Y?~7qu?Q4+H+3HEo$Z<gGEPHt}WU{`1edQ"
    b"MGhCi4miV^JT~agjv2mggF6c7yK)DqHqy>e^&vV@Sbu~j^^$=zM-t&ePU;<1(qKY&rYO7SVSk7bu2*N0^~(t#vQCbUa=B5qSwSQN"
    b"rl%d+W9;J|VmgM?X!qdWD}WRFh8v41tP5k@s(pB<?wfHqd>40B65>Q)m=#M;{IS$&QBU^@QD-t10D0xub(TV@=V~*<sq*wHE{1oj"
    b"3r-)G>B=$U$cL8iVP7kH6#avqpTR6gAL=Z;DI`<Ef&S%qAK`*hHWTBA-(K4=gr1aH_y`;pUr<#VY2-{*H`xu%90}tFac*_UN7~}r"
    b"v|HM(->}M0_0jT2#7VFab+7|+4EI5af;B5qGKHd3(!y*L{gQA0`=-FgUHXc>Nm$mx{MybanJxOdG`JY=;C(zFBp{?jJksoun2FK|"
    b"b4&E#w1OcwolU5<4hDRPxXM3(=>>HTU3@w`Hwk444+@vg_tW>U9jK4^3%j0l%UoEu4~bNqCA|10#ktk8n6g^amG%nPpW_CIbO{YN"
    b"Yx|x?0$i)KJQ)~gdZWYULeLajR+P2aYc0V97wS@g9N3wd>7qw>S^a*R^rdC*_M=cxUBJx{#%D#MGMme&^<xIRp|F|#F^CtL00{A0"
    b"ihFdzL0|`J%GAtV=HEM%_3M0^ee5<7<3%__VNI5R&p*xtml@s4t2M%tz=kuQ&1wi8PQQ;wy+dEHY}Evy(pwU0_{X)fXdW!1XK^lI"
    b"-|23?Bz9uSE@D$aRv15Vxdw`Z&LUjYlJT!Q#!pZZRi>ecAeI-Wt(UC?NFkErRw4k<|DK=vHA>8dbGK=53#h=QbD(gZ4lZ)Gacj}F"
    b"nX#4mB75ux#p}8e|Er9vA2GRgkqlt}Ed}Kz=+-`4tqAi<fsRbbP<WX{r9rSE%0p38qxVKVp?a!XDXRQC4ZbxxYECiwm^`b0R_6o7"
    b"NHX%&ruFb<1Pq!8>8qP`Ws*@{lAne<z4t+uY?0+kXP`3xrQe>D%IGoXaQ5^-+(K3*;D4f`Y~9pUN8`IRWTqd4sNQIF<F7;qhW!|W"
    b"M_urDMC5|76JG9bTqr&4{zH{!1M!Jt8u?`EpUdRla;y<Dr|NgW>wR`@I;BhQ@EaAH*((_<HD<&07hw`H?14@>Hr4S5$8q1C9J-FF"
    b"ic}VT(8{pKq!ctPuL1HQ@^T}FtA}``K&~*-0_<uS6@S^Qd-CIJjDqegl9-I?p1dOWa548ULwu+cKBD1bV~1kgruwNY+F6qvUff*{"
    b"Yr;hxE=~prqD!?3^yTg<NoYnlZc0=sfzM_M=tSI18a)XrK~i+M)!SX5qkc;0(TLR0)d=HDXj3nsQZ4U)*3I6(6zB~Bs{CymQmIJX"
    b"gK!3jnE5O6-93HM6qui|ris!Vo~u%5K~+nsqEnGY&qyx8mG|-?9*YErbg-Rk;krxmb`fS;9Zul%R7rn#erVdIOyo+E#;Z~b>HFX@"
    b"STKi6a}@`njWMTi!LY!?FTYiiQrw-o&sVtFDK%LDO}&130RC!$aUL<QZgFeBrV7_aFC`O9k+^h}n@w-wRaSk@kH|wmYK%dwR;v_?"
    b"=-5nz6q#aPj0CgnM7iM*n&>rS!NA#^erDv0S0>DcoBUa=XvxQXofo>*_j<Q9$!Km-{puAw+T{kV*ZiqF@P0Q({N$brX>2)le@j`p"
    b"Z~Bg4))pi%)p*+3MX!s5(lzul-5zMV(bib{;2s#e$54Lf+~oI^yf4N?{({!K38}btU8OR&r&B`%S_*LMdmg=eGSaMBK%k35`qAl<"
    b"Pt4H!w=3XmRwl>S2VfMcG`$9*AQ$G&QU<o2j(b%;yNDL$9&&%iNH)YB{;%q@Orw<`n*}7jG=UsK(v9XSbMQan$VK->VqadxTBn4l"
    b"2Ppt|fd7<DrkW^9?OG|RTK(+f=>v-(b1wkohR=Zws6_zU{B`5VCz*QZcn*Z|F&|-4K;mui+|jfB!o>z9n1P%|+Uj)j#CVA)d#t?z"
    b"2hNsddBau8L!Cd13>dC-q+R51PE+AGBt_+c=S#|{n7_zi5X(G9^HhoryJ&+A^7q`WnWI+8>yPH*7u^n<dyJ*YP<GnaeVAepY?L%9"
    b"meKW;nUfiWIh#3X9CY}wX0AfDhnCdG1>+8h8#6E4EI>1o!!^D236bsNXJzw6y(a||waP78v7f;PCX$BhK+FGC?sW+LdP3d`^t4f="
    b"WXQ!kPd9`=og$H8Tnw2eNHx17i%)p@5E2)R3ZGdEg_7n@Z#R}9zI{qGe-@q(-?<ouxPQrCsen>_Ej|y4<%&)3qP|9+p<&mmXMsmP"
    b"?j)y5hvtysAh~RN4p;z1;8}ms#p`#^M+kE7M^Tgh_?qc-aM>5~iCpgl0zivC5n>xX#N~RD1VG_7O!$#&9RP(+^cOKsy%HipIy5BE"
    b"L2txD2@%XhW9@X}Q0u;M<D|NBH2=do&N)i0R^;gEN)LQMRETv>l+pAIsd1C(%YKqv(0p4Qw1}WSt)8T3jRs%o?<#97%6cqxa2jjF"
    b"XcvI+>exryW>+t`!Bwn&dfc5Q%Cm}7svuZ3;c+U}QcTEgWERH_>ro#MY}97(T3cril9=#bg5Q+{;glvKJxXsOANa=me!A0!Xc_&V"
    b"tM9ml3lqJW@yhhzU+IBQv-zN%S(R)C6<VUk&T4;I)Kh)+MG-I2<DdMfXq-HCe*!7CRLRDq*-Mdfn204I9*hkrrp<3d#Idq@G3Ob<"
    b"+LasTQ;-e$dXYoW2r$19%X?E)ytX}u`kzLx{eIlD0OQW4<~U)4TwUA3Vgz86-)%>ZPL4-DPJcTg?RL^qN?eP{`U6PnVFVwzmu=be"
    b"<hwoGYgatJm8g{tSsku#nO?JFmi78l)1=>f?$z1s9dPKKsc0Xe8q=e|hoJqXB3=NoPAff8yXq};qSFm<qy2SO*7REi;~n>kWcjX^"
    b"5`xt-d%(UrZsR3GGL~>zGOm!EULcf`Gthq;-*RxD%=~>wmn}=PXd}&36^qx&EZ3C`&s2jFi7RFmzq~P}Y5Xu8A5^>fl%C1NrdBhD"
    b"Z1+Xdl<Xu%TI(Kp+a<{06F`aE8HPp4C<V`G9Z0MmGM7JGqOyihMzktaN>HbV9LsRb4oA$n*KcNjk?un)t{7fLTQ8Et5QF1`yadvm"
    b"i_xo#8twHmpW89_jFR~S0NmDi0(^9E)P@T$R?;b5cx9VG-%<jRO4wt3q>6h)L{bE93ezH>H#l$P9!YFNn)>hyt#)2;b5~2EVERqQ"
    b"vqo=%G9FpeuHt=pX&Q??KM)5IUtwxu@4UvgiUA=Y<9U?{Tb{Em-iNS#Gn7Cb$@IigmXmeqX}IZ<C_P*L^9Q`w<^mn5mc=;P9>Gi("
    b"u0~MHzF5=s9oQPe&XJi8nA|vZ``UMc(!LNSgv?YFYeNjvrcU;0u5MkQEaM@QS;F_WYH&gCO#~qknkAy8B}Tmk$RYvw!q%!{z?20&"
    b"MVrOGlB<pJxW@V+0eYr;m`^8yo)-gyNf*b;2D4K1!XU#1yY!mfNSqW}(Ft=Y!3O?u!`|IG$^egA`eTG1CHtGnQn@Nb4<7Jmi4_;P"
    b"{OTS^Y-&WG{*LLU+=^^$)dE@UAB7~+*9@r5>-K$hbldWzRGS^Eit5{n4x0g(Wa09a{Q9zy33?psjk#{;dqdrBuOmaQ=l+JqP2MY_"
    b"IBAL{=yt}JT9|9ju&Pm+MTChAZQr>ucQt_oKlCmlILkPKLvf0cHQ*)s+nRF8<L+@wWtQKna#5_wgbgCXfSxw7`CC)iK}oLw(sYJb"
    b"RSSki7Wy}GT`Z&WKt>U#bCCPR9L}jhqt3TG)>_VtWdlD{FJm>c!MZ5oBl3|@_hA}^%3~KFW*J3%aaPof3Rw1YS4I&EKy29Knz@5F"
    b"*f?~TMDn{A2<x%6vi;U32aE+*XVP#(#6Rpld*sr~Khv1(vbTNXfx;QWp+4LHL}S_F`P&NRK;?0#Yc;!gGtfBua}2U&uW!MeUL0Af"
    b"0jBxd<y<Dm1xkMaNRO>M*;4pK0k^<(F}fu2DJ)I9Tg;Yn@l`MT+)yYrm8?}+bmb8cq(m)Q${KO&tTPhwe$M}ZOO&TyF}xgVK&06l"
    b"AXWAMCBQ2@vKqNsfWMMe@GPrtVNZsdD-d@G!Br`{uRJI~2%_BNk5KH{P+7tR>ngUcxX#z*jZY{CGEhbVKA78V%`&dCTEtY^YY)E_"
    b"GM5c2o^YiYw!qCsj}Z{#FN9d=ik(s0`&&6msvg9egxJ<V^wN4(Lw$NUDw-6uf8I2R{4?cvV;zpz8K~7)BG`%YI8jdyH&GzA)Px`V"
    b"BV0v<+SOtw{s98_LoxGxjmTj_H%jG&(fkB~hI=mmmKM_A*!4tu;Fw0ZE7;r7<_G4bSH0UPgcRx>Bp;RT>CQ^Y%jXPYHB{$#dVs(?"
    b"Ve>2N0@T>SH(V*di+@Z28P07!nTZFe;2HVSbc&mXQZ>Gp+b-+Rb$(8OvXLy*JDPEd?{s^=QIN~;d0RWuv3kECRdz_T;&$}U&8OWK"
    b"oXn=2B9qi~XkhR~MZaJ`wPVc?o_OKcJxl&3nNoqTDFooCp&Rp&-Wv{Ww)RyejNnmWdM?PezY7JuLo9K1;K~E#PUA8t0pc|jxDcj("
    b"e+;ZkSn&TNKs^Yw3}4e$iXzfO?Sd*$tVTIZnQ^3DKsHWi-i;d8OSUwj-H=%Sq_dKBge{w*v>IQOxy`UXpO;7Lk~Ru-cAMGa-AIzR"
    b"*|j=(1v=X)v|QFs<(~PQ3i*qJb8%fq$B8z*g#Jg8n!#A2$d4hbW{LzPZy;}_AJalUP%AT@31>Ii%~Na$5q9geha8x;nwktPuC#S&"
    b"Ij6AytaG0vsAdkHz3cMz_@wH4%$;*!`3}TKL;E`u0OW;|ewTa1&$Om(I@O@NIbd@!0{z*tBE5yv%&7Rf+$Wgl@ODbowY%mCZ82yQ"
    b"Y$#x*kt)vXN1_qGDRy#a$B2dKu#T=%hDow1{4I%m&j<9UJ1MFdwGg@&FvkpK{wMGygk(Y7tMYFWtf4@89o9FX9j(8c2%;I4ZtT?G"
    b"e?omDU|PjJD`S<N+G8kiMd%o57RM)p%d5dgc(pn&LhZz@Hqq|ax9LKmy6SayCFN|X^n`L4$MXaRHg=yy)w{-I99yPb)PlcT%sm4T"
    b"#ok!$DD0VI9H5%r4RFR4G~&0)AI)xzPb@-Bbtb4$?caIhc7Tg;b)xv0z)gfID@1FTpu;8SLX~HYs}2NS%*4to5ext~HSlNwEm5Wz"
    b"XCUy1GU2>84NGrczE6$_5TN2uT?c(s;lQbjbEhZaJ<uE>C)0EMq2!#2QoU|rNlV>r|Cn#aJq#3i^z}kDBg&N%tsQpD)OT=)^&zF4"
    b"&j+n!kYeuB$<yK(918p-o4vXTe7WMqr|1oSZqH$^0DOf%K7k^3!h>&q%6$EN{iR#a>*po3zKHN)v3!aFkA12jNMe+4sM4zk1^Il0"
    b"K&-T(5IZ80@8(i`gJW{fJ@iAJd}~j_$XK25fiMlX1@+&3Z%;xxaD28muQ4b#$1!y}Ip7W_b(rJYyz}?>6q!5V(F3^=4uytjXpVly"
    b";M(I8S$WZwjp{wEf?jc$k~<nrp5j>l0eiMQmD`)URQHReh-GJpr;E6-k{)9u=Xu19C@};o>q+8{DuB+->BIYPeh@#P16T(<VRYl{"
    b"&!8;r7~vMR5Cn68LyL*|fQ#Mwbeys0s|o<{L9jxFb;+2gtJeG}ClNZt^abHx148p^9cvlfT6oL8prp|U#-5c~QBg&vaCw_RN3K`+"
    b"vQZcQ(hu*PK-rhCM6n&NQB)?go&Mb!cdnoGkz^!8OO^7Cbv&GI3X^+vaOSHapHsLZ^-Rm07-!xIR*PNwT@Nh!XrNrW0g&GY@t(lq"
    b"tqu|dvTyREGDa-3`n0rbvHuH(+=3Y-2CQHi3H@P6Ob65f6?g{RfvbRM0o7!x07OFz$=m5&S7&E3oj5NqyXu)?>OOgc!H7vgmzVMZ"
    b"%F90T93fMrspgV+{dT$amrFxU6cKM=XV!Z%GP;JZv@ucy{A8SE#p&$V(qMm!eeg81RL?9>n-^9V$m+fSzrt?w5hd9LjNrNv4&-#x"
    b"jv${<IT6a($g)eVz5zT!7U4nZ)RH;_6Q4Rgf7BXTAq0?lo)v(}jJ9tMm!QB_L#AcU1;@_Gr6E?)aBIT}1pgEUD<TLbnn<aN6KUI^"
    b"_~y>}qbY2C9mP>#Yn%Q`kCoZ306)_|&Kgo<2R=+4r6n+PU<bZS1#Ji-D7ePlab8ffB$x>FElPP#(4J&twXGaMtp#x;Kr@?h9`j=W"
    b"YT?FEJ*3D;60|e*uQc<$Mhq4{$4158QKwu-lei|1O#G9Es-T8Q8k<)Ry4ttr<#24#hw62K`9(rwczp$XXoQM}(tY0w{iCchb+pxm"
    b"(PnBtCuD;bK!1$l-;FMv!RDmf+!>k+PhZd2;DQH5;%ofXb3Lm3Q{G*ICHL{u*h>!uzDby2PlXuf{6Y$nHpe}s)Pu1|a~3$n&ilWi"
    b"BjlNe_R-BJGZ2b^zv%)NNrbaa6lEKGcPb}|6dwwVT^rH5q3I0wi;SzGRsST`;VH5%nvM88>yDPoiT7RMq+5ljjr&w_hxfuV{*Ye?"
    b"y1P;EY8*`ZsS^ViXf&8LZ&G-evke#9A4db-I7^6JZ+d=HXBY-VvFUIViP!6ZZ#59+QNt@gZ==MbtHMRm&$CQGzj|sW(EBI-r(j!%"
    b"4G{$0A#;fOY4$NEjc2<LzDQWdJ~(-SN8A$nIH^AoKY>qJ{M=FD_V4u~D%NktPR$t-7tOvxz{_UR0=W5&8yk%qCPP{zRja*%YgIDr"
    b"2Wktk`&ek@NxPHNV4ObSd$~J=G<UWKU@M~yE>{F47w0{*KZpt9Bo48x6YuP6YDN+aEx0u^(on;~JLej*XLAZ|niK!))fG9sHXhY%"
    b"z`vqkN<tHe=-Ct>XD<9Yy-W%}{GG<^l)c1t2mVJsI@oHa3{SO|B;+wfJVl2r8UaHbN#wK!2?d4~H;W&kl!=8wXR2qW9ZeWM^lYBS"
    b"0Wp)%ANxL3|0eGA)XOO62EpAlSJK}>pC9SfKqP|`j^k=#r@6wEkyvlzy&k3~CIK`8{LMi(!7it$Wpf(KI#K`D$01csjQ`2IBi$FE"
    b"$`GNFxTXB$`?>OfAnYlaX>>{L^7{6fKt*i%R+4Sk9rFKuWjJg5y{Kf{47T4fs2H}2Y9YOu{kj%3EvAYjTeeU+g__7$_`5io4p?P5"
    b"jh3_$A&&6AS2Zeax#2z83lN8N?C?#+XD7UqOn`0Lh<bE=RxwM$vu<62?kc@Z7U-6LtlM~x(wRG9L9n*ca`n+qFBGNh=eYIjXf}Jm"
    b"RL_d?5U{Dzi7|>1b4sff$C>#<#2SucH+!<^oe8Qm#2%_p=A<cLUE(G}Mv@I^suVz$<nJv_B(qa1vi>bRx(NtgMnaN#wXbUck0lk)"
    b"xMFMjwXWDdS34<j;y?~m36TIV&13dD<Zhv?It26&l1;M2tRVxNo6*^)(4)g`3QMuKoUjH~KUH25d}z$57q5ueCgD^nM_j+P1<e)R"
    b"x<goXNzd^~0J@T;K`g!NWiHQhY*XYR1lf0D7cSa;{W+u*5R(!m?Ta#mzKPrXE!o|vMidc2dX&)~yj*JgxOaYteI~Ln;nn&l{7U|A"
    b"?^PP&F|LPNRo9f9rJ2AcvL9k5f%F%@&{&LD%pP5+5zD893mgRVMo44nV)nx+@V`cDm*8IAL%^Dki_$4%l1E8a6Mrl=Tmd_`SB3j~"
    b"Ur@O#ox^ChsggmR1aFE1Y_9>zI6=!h?($3gLkH4DVAS8obE>|9^SW2Nz!7Ug*%~XmLuN<1vH@GE$1W&%LZ(+v7>57~S-MQw6Sn&_"
    b"$B({$94Kt6bjCC&_#>x1tbvz>2?|=hm))3j6JA#%1u$Io#2r?$ZLA{9%OKq2^`Za|rO@-K-%Yx>uGGsQ<!8}KbS7`zn`F!hC5!q@"
    b"29cP}LdUk@C>@o4@}jI&SnmHoo<~Z9C&b6P7kLjj#e^rX$1HbLA25d^CdRlSh0fWvdrvKUBM^pgX+y=Ss!g5k^o%sq0vF$6CL~)n"
    b"2m@%(^haJH8ch4tR&R|k-OXPHaL~*rW;H=iPCttZS9F(>VzCdoI?|GI1I^m()!Y>~#*~PgK!D3uFwB1>1u85cbe9Q#ufO0^`Rc(R"
    b")Ylm?&mLBt5s6wb<dRCJvldy4wa_8IO-xfx0hAsH(M3p`fYi&hPFJ2&H>LLnfmO9*Fs#0l6_EY$NjS8zp!TiOSVey{fkDC~gQx1s"
    b"_9gd8=9k)V%nX~D*a7V3u=ybiqbDHaDhdnmcrEm&W^G)(INw*;Rn1M424zwr<54X8*pmZZbpaqF0H%_x-@cL6lebKac9JJ((0)NL"
    b"JR0y0?AkEtL5uMxlWddS<t3~|WmCkAkPYH6#>?UU-P~8eeJJw%VjAnR87dn2jBULZAKcR-@U9*=xhZd#plHK*pbTAx4qjBo<Q&X#"
    b"wp%tygJGT4$G`mH!ZAVGD_~zn>vRuaPPd|D$Dv=pmoBM>Vjdm~Q^d_KYlvc2qE$1JYBDkV>f+c5cxsJ-hB_%=UxmVQLz3!kdkW34"
    b"lcoS@srG`)2aTiKwn<QFC<p_lV?Ci#ay9BWBWwS6&_Tl(^HV(tH?7J6J|bSTpsT1_RFiwcd~C?2D7j*jS;aRaH54W*j_MfF9IK`?"
    b"Kp94YUGIo5c%XsvO*@19hH#-@(-=e(zeZ{_E1@Zq3)f$1n=XD!e2zyJdsQ7z-oW920bBk%93?Z+jHwuS^_k%)SNp#muSgJ)a9VH#"
    b"*z1n*@GeWFv|be`0Fy08_aZ2qEJN!%S1JZaY6{Pujiac+Pi7jda*SzPsY85f<Rp9bM7~-FqBaQL;DR~dNJiHRU}IFf*QpW~E3}@z"
    b"`;z4Dec?=~80lL9>>ZQ7mK9!O;iaj0aGj%)iqbeCmg@qWy*G_goIiF9>Yj#75Ck&FZ?U#n`{&$}Dfp9kSV5#0thMN8Ll-tnAlVWp"
    b"61{10AfaI6VX|-N-g)2Lx&xlh{j`2Z>8kuUSd^>Fn&doz6{lw|?20uQR=u{E#{nB$diG46V`IbI#TVb2w}pt;0eL>T=nBu$f=<+e"
    b"f#yjpP21s{tsGlAW(9TU+i4TLyZJNVI}|I#5k~_<1k2@kV;iC}6*eyNX&bsV&OQ+oFQ9sK$GwysD>zW{-)I6Uq|HKt0tK9{q3iD0"
    b"%R=G|{UFhZijgkgwR7Y5a=qTQUiwA}t~`%=GR;5m#RTsa%?Tf7(@p&?B_jr-as&Og(Mk+{?4(-+3V@rKV(gOWb!P~=>BSj?YIJRd"
    b"JrcgIWSzpsU%4xpP7*E17%rS;Zt*r$)+V(n#$cMOfMTL-kv--SfCH9hNh`$hL=gMOT15}km@c&T>h=|SGD*9qwP-F`q%?d<W%vqr"
    b"@o8CU5W92`ro8nsOXZo2Yv4ja^fgCnY1#%^Y6Wb=DR8mO;Z_h~$f3K)3D#f7F!pD;juW#EJz6Xah#!%+Nsc;Sf@_J&?<qeH_0b*|"
    b"?4F5gs>&5vnqnZm$Y2Z?dB<yIUcSNEtM9kN!DfSlhe#<J%9)xL=6_-&sAUiqlm$Gj^y!lLh3Z*Ao-wJ@&2Gwe{FJH~ancTHw>+nT"
    b"8YC-m76I5}1KRUF<{P1oy`ylZdWqDqUx4q<>trAs#SD;?)$6Q;KFNc$$K$9Mki~~3%74wO(3#1EIfzJQ#86LFWJuFlyl5hASX-?l"
    b"4@3Q7sjt&GWz62u1qBT+uf~SKk??F=oGNkeW&=5_W7-o^|4OGZB@lU}XE}_J#&RQ`R6lUFbPvd>%B(Z&E#`UuA>%SGi{2zY;hiWT"
    b"RKAi}5H7ET*;#zv3eh??gJs2!%xqC7<&=K>dKGtxJ~SL}%l~2D?TzSfX1c=KYTXk)Qgif7HS*kFW24RHl}ftwD1FYuwl%+1gNj#I"
    b"6BH~&h2o{nz4E?}b*DXVIYT&70|FkVd~pCGmB=Hf&XTQbBDzOhTTADPVVCdz03B+Ocy=&u<NMLS&o6LK`FOdG9Q^l$tddH|DwFIF"
    b"EwJx@VJWN=+rzb+9UXOao|Ivf-X>KdOLWKyYbMYo0zxSf%VZcdWEn<4F<Zn^3exLM@A=;?4JP|CPp|+s)KfTL*KhkqV=1Y&GdPzS"
    b"hnqs6V^&^VzY+6w^`F9;N+&AQRKUH$iF|84vu)w+M$y!i>6*+Gn<|Mn**D|~;JC$5(e0qvP1ER2#2EdkK+`~iLbjF66bVjjJ)KBy"
    b"PlU;1L{4#U-?Y;f+fk$SQsRDHC%dgKF@IsRdc>;EhMJ2kS1(`O)8#;)#ft%o?;${|FxM{P>PP`Iw1i~0Zf)2sxKwRCB^8Y={*OtR"
    b"ZN;1c#)&InHCz?Xnzrjhe$J~=0xyBYc=;^z-P$EM6x`p70Dzef^#0FyM;H1eR*`x06#0{!ZRm^fg9@CqW9T0oFWypbTC7f#vLqZq"
    b"ZH%`59ZJAs1b|kxlF7SM_4#ASwSdt(3bg{pPozH)0~09$OS4f!0wt*{s$HHKivhmEZnX4T-&O8#;|MH&QsoHK_GxJZT{$-DrYv9)"
    b"8Db^-?R=qTw~L_l6N?3Q*h~Ae1nku8Q5r=YhL5?ejAj*0XJHH{@NykvaC$WBPtT?wYB31P`%hBWiHs@D3cpwRD6Kv>5shZyCm!|Q"
    b"gVb&>L>W!h{j)=9l6XxPDrAakp8Hs-$0?@YmWL!Wd<48aM!!=}=qsp>;W9#L#ow!j>$J-G8<RN=y~cfcRfC%#kPh$yJQcOujdxoD"
    b"C?i7;ma&BPrb9@}FYSYhU$}XI3<R`qWL-ezffcbE|G5-16|)sighY1>j(VxaZv$4v+y#J5s7$Fzh6IRpNF3h@)^FDZua%^#u}xtB"
    b"YalQ{3~;qY!eZeHuWc^S(L$uj6O=M^YKBfmx_FIj;)(#d+P_!<c%?vXdrjxdyH7-8EGd`|l9(;~R084ur)NM+B+Pip1r{;OBLK2C"
    b"cyhpR*icU;xHf{Dwi91_M=W3p$UB`$mPyFasT#(Nhiu^SSe+?v9o?uH>6D~i)@f17=zNhY$TKVUnl>AP_aK7S*F9#kOJt<=Z^=m9"
    b"3S)Z1+mo!=nh=Ki<1N-%<Iz<IY~%w#fMJf%M%)>ksa-XRjGlxcPrmVQ7W7zK{5<Mym}=<vnEzMFok5vpfUuN!$q@-Y);M`Qh`<!D"
    b"bMk)5e+`+^a?)%kaP6AhM!K1}KJsRe=qY*tOD>-dR0;n&8P!H9QBS`iPuQrSt42kBTZu87DFV+&)5n}O&YCy)i$7yhKf;nnv6mrH"
    b"z?rH9?~_GNkQ!usb^Cmrc%Y3}ZTNLk=H^zYsePc^$=Y<4bIdE8O70_2=h@L#isOk|;a^;%5_}yIiUaCuh;Ad}G2xo9xoQ8&W}=j}"
    b"<0%a2X4u-h&^(*_1qOnCpxdrTM=>INDO|?wXLadG-`J$#bR3R&dgC+GC4d=bh7b`4qSD=j`WZxleR)^YFa({Cj3bPF`ntzbBct2?"
    b"9tcSlz}iFUMfRmvdAQT=?o$XJ|K?EgIxu#p=`znj*MbcgN~{4vmt{5*6Dw0~@44e;_XtR!?oss#6amt0=lc?^cz|l)ry;3=n!<r#"
    b"ZP~H;*o)BC{h<7FLI`Lv;|(@}Ct7^fm>It<OjkVHgpJP$A|;%U+i3~zDA8P6$+Vf(JItfMcr&tr=~#afo)A)`1@LMWPB5NdBIIFF"
    b"_GsF{B;6J8LR@PLNG5)~NyGY*>8>J$?;BWsJ^T(r=luMFYc>h{*<*{O@eg~LM_nwh{sea?t!8;zv}?gsp;zUG!n1WiBv<CFL36Rz"
    b"D0Gk33T;}JzD^3$GiS6rF%TJFq{RYt?X(4if4^ox(HVQ=4lL<2E0U4|=C4R(knHxSmvQ?cQqx2FwAau-6sbT-h5Xf%a=%A}_U)?i"
    b"2(hcVd6N!lgt5O%z%u&WjkVDnu`+z=rjxNw!~~*P<(+@Q*YPMlnn_Nn;!(*TJyQ^*z-ULBXlzsMAV><^jC1|N<#TGDC~Rf4ws6#m"
    b"*aJnUx^qe)Foh?V>(mfRvO;D-d=<{d-y*1x{@x2RsDCT=jY2$x2j``sQ3Z3VkK!-hkfq0USecAh@7x)gSZZ15+Qb$Go9G!RTvGlJ"
    b"QzE}Hg9{T)LJ=XtA&65nREtDNE3P%34S_mP5c$;rOQ?D+uWyFY!+C<wo?;tMA5RCX^3mF2@)X3{TW(1_xkE-5Ei7)KzLXiw@#5Y$"
    b"3|Ids<>sN|pxU7Q4Xysk!?0aqFX?2SPan8AtbPK8*bwSv277WrzEBgS>RCY=d}#%KM+J~UB=xMw1ED!EOcAE9-|N3|>G_iQY?U*o"
    b";kjkoQ8_+FR#q9tp+i;6w+z$}`YjIme=3?s$n-n^LKhys00S$?2I=+uqZN&N3+c9it5OstZ>BQ~VMVChc!|VhPuo4REb$4SP0Hr8"
    b"@g}EDfm1ocpr`ctuN^jbzB9@#TXQc;7^Mn@wCq#rUe;ogE`Eek^AdDts&ToCB#)E~8(=(9ItY%3+*=vXeTTDJa&I)pSJXgtdw8=B"
    b"90+U|5XHGW5ftd<MttFJT5v&4#sRrrkJ!qNgBB+}Pa5}TEUVKnnfjG|#bUHaaZzKV*Llht^{e~SDMkH|0g1+W7~j`DeoU#6@-d9P"
    b"@&QJpFqS${dAzloR1o;P5AdZN>gc2-Aubbsw)eP5Ne+e*#AQ~^zsj-jXK@=;=hmC0tvuoBhDHNy+@=3%_oXv)PkULJSD!SD`<3<%"
    b"%jxYg8<~pBG1`O6H0s@|a+M&GX|ai^GUdkkocWJjb{mgy;dz=Ti$fV~DjIKK=_a~aYo0KRv`O}mdiUBA&vkf{g2KJozv9y*$Xh3X"
    b"P)cX?Dq7Q?nljXFf9NDWN*u&Ygy5X}Btxl}RIeZ+lds53z{MYFaLX-eT~{V$Vg~FF`e%E+MAyowK21W`3Kb=(#~R5-Ey3~jlz|ro"
    b"`gLak$GZezrcL2P$<nsk=Ok7-SRfI^7#juj4G_8Xg`^-QK=FeWcrTIm3za=qq?^G7>0(?C#@K&2?6#@HKL+i^bZy-;QkmzbuFE|{"
    b"X_n5mD7r@Y*xs`t@~FkGa{9^2u@62N2glI;VgfNKZ%aRTsQ-(}nRgUUu|>;xN12pGVC7F1u2-pzS;VKC#TQ}uhUxH5_FTCMZ$(q|"
    b"(V{bs=Y@!G#^5hEM3QI}n>9+uAgf!oAYUn`GUc|&w_`;53ybUaQ`Ys&nh&}aF+gl!jG^gQA=NMW8IE?GI<hLYR@o8I@l5>Cc5uA|"
    b"KznHz6kh41A6?xPAtYirXctiYkr+eFcKXcpvgtul#~XRoy0BnpM(tpw4-|6*&t)sP2aOi?d<(;<(Ahn^eVxU%5^5nM_Pl_13>u_p"
    b"K0Q_Pn)>nHe~Q>(eF!!p0{r$B*aac$?O>iKq1J;~{?*?h<n%^9bW^*q-f;^l&#|dH$LzG|fs2S!*Sy{J-+mDO%FU}zpvnUm$V_Gf"
    b"hp#7tIM=u+bsGxd4ib;3&1pyBWhI9ogeMyQ#YABM?ds^<mJ?{CMYn5eQSp<1^~Rp2xy6{vUeSu`3GgPu1f}n-U$af32lQf+x(d+|"
    b"g0HMQzcWwXEhvjNc!(i!5NA$#NP|esr>?gdu@QfCKAh2<%;Fh1pIpiNL_j8X^N4<EZz2Y%pS@Y9GoI+i-tZvA+c?7@#lrNfE4?S5"
    b"Vk5q?*kh?-8qLD~qfB;Vts+Wl1gyv%`=e`!%hs=4zlP^M$N*RdR>MVIz(3J_ph~Ed1M)|XXnGgA6)5FqwzhKNV#-(oD&@o!nG*^#"
    b"tlnu3WDpF+u_I#{;lXuOwIkJskIt6+0^G-&q5;cOV<{D({PJOuxd?;S8Ahx)%h{<>Ah2mHG`m^R#$5%B^-*ZPUArfRBa+~fA`Qis"
    b"8>=}RR2uz+W$A^<(ARZ~IMfZkH;XFGE8Sgb)4K1V{byfibDRq?>or0w6Cb`b_lcn?Mw^29T86>tKXlY$sPFg?RC`U~;k{nD{z3(f"
    b"q@K>e^YM3l!(;?{w`#}!(oO>TcFG+-zDbK^pbKB++0{XH13_wK)bdy|OkxmP)0#UpC2F+zpaSqhA!v%4%Gd7nO9}@oltze<HG?(#"
    b"x$$Z*&wgQI=6O8CxwJTEn14xrGu{vZS)e~xAT>|%wbO&@0Hi&V<8CjqTmQ)c>#^v2X#yAh@i}LcJv=SiRZWZVUQFbhNwIn%SJ_Xi"
    b"LEL@%MoRba3YDA1e~nKa&aHfB2j0Kf86E`@-wbmgg(-YCovz4!xKWoKsveE(xG9tUghU*Gn|&fV>ZjfA<TX1ka4&k;6UAH~q#3v>"
    b"43n@X?P3<!@lC@fKF<cWajxzEd5yH3S~?WLj4n)G>6r-C2&quDZb0<Q7wD{KkUTo7s%KRu2?olo@pb+-!v#Db{oudMc^m4Rt|Ptj"
    b"y@nK6W1KDhHMA=JskIZ<o`1X)20Or;VnT@th~yQd)rksG6=;BT$|N#986`E=@+R?=#BN<<{Qr}Zq*Yw?g);s!M%Q~PLEvuFLdh>s"
    b"CXU6|mnh2r#WPRlD0w!nsQ@kl(wXt9vS4Eg_xnIQjuK8JoXT|8rydI_j#NQpSeYi6@OnJnb&t_BD@2}*WCyRp9B9%FR!m`HJa!;o"
    b"iB?BB6DvKxAeUuW7raQOG{Bhn#y3v(F)`m?>>ZwticV|Jf4~x(&b{A6FJJ055KAErH=WL1yEO&zK*)6@C@4?X<6{w4u@c-~;NLF|"
    b"YQgzHV#4!x=a1iG@b{7EXiCK~2bdZJ4K9NO1AZr;?YFTmxDH8596di?Etp4==_%~P`Kg@&Vkfiu(o?3a%j(nYxtVLXB94EqLsIkc"
    b"W~)mM&T;zah{1<2x&e}zAfEn0sPQ9G2=h~kD6{aCtbPH3FiAy*5%*@ijXWZwwQVp#NDb{mdVz7g(8p86eE!_EFKj>I3}cT|gbY$V"
    b"K4q*eY=qK-Nz8D^D0X-yZj{>Cn0Sb;N{S4`4J=1nRn*>5A}^^=_9c%qgy}1reOj^Y4MPPBXDs&lk-;9wh1;e;_ra)SA;7F|_j?k4"
    b"L$#AG($|B%KX70Rzcl?28vC;n6{YGRl{kt2=mr0-o=r|>OV2)v=0QIE)2DG{gk1fU9Kzk#9Xu@axFe(>by5lyJEO0(zu?Gt9O!iq"
    b"qgl&j82)B`4voyI(F%9`-`e4Zjyd(Ya4j#8pG&+dJOS(xTN9M{e*s;H7F`Zj`z#N5sVU;Uy{@<^-l#+v2N(u0&B&mX3Jgo89cv4B"
    b"pmRB|R(JGK7!_d-?bq>vvABu&PvUZK6uUd{Gyyx!D2$|8H6Sq4NnbaFp&=FSU}a=jUM@{ThuCbI`7GN^(^b#}DT3F!s`0LDq3&%%"
    b"s-w`+lwVO|H>c$lMK$Q`13jgkA|Gk^2nw*g_MH{*#QD%6c(E^{ICOnAl&h8v^XK|FS~|dSN8^V+1dAQdsI%6R{C*`L5a8p%r!TSA"
    b"x$QO@M1->$dZaQyg$GKRVe6fFou<r6^`Fd9fPo#(!~*yIPo}4IBB3yjTg@$829bk##)Iy8kg=gcI(r6Owe+8r&LrHI3f9E_b_9Bg"
    b"mG_h4WTtC4-lz}t+L*;eaZ5l!roV*Ll#&K@U-RGWcc)tR$#9I>u4`d36TF%^a0f*L6;PvCQy83AzslT>H#|s5l6LFS|7g6PAfTpZ"
    b"u@?{=(<w5HO(dhqqw5dcll_!w&Bo8*!~&uV?3$!9qRS|=I=h}bqYL&P2CYXlUEg|AguD4e8H(#DyqXcpCAFzaN})M_{&QI~1sDZ$"
    b"t0e>_pZoq7riJ$odIE%WbhbwE)%Qa{#dFe96!`>{!kq_mmhc9)RBG>}$?%@v+aXIjaS(mquWBpY|CP{*o|Xp<J8KFn5D-W4G_DO8"
    b"8C;=*h5UMa<lmwV>@Oe2Slo#EYvU5;D5ZFeDp05(z15#rV*F~Lntfl1BAszkqkuH!!Mb)5M<ttb_INN3RjY(r?LE&<5BBcMR<r0%"
    b"erH}uzU;1Mj9$wVTGF~T6@oP34CF+#jUgrOP?NQXc?3!pK#`vv;U0=1t6@+0YE>{$wPvXCuhn#`PitT^_Q$LhJ)4v6bNm4TjAz}7"
    b"gr1uJ6g5<En2ov6bCj0(U8e;~D}d`-{6~-{(J?liGTwo^$+wWkk`R8gf>6ny`o?4LHP)kF`{K*%8S(9{mZav5)duBR2k52ZCLhV$"
    b"U<Fp$!xz0~psnAy?kg#_sm1y#>Q@|_dP5mR_!okzV1+Fo7qW=lUl>Zn)yqx7zZMat&y~Ig-#DU}#93rS70s?NVs}uVAS01~a45^Q"
    b"g^;_G*}{-7aTt3YX|}AC3kbw^NgiDx9~<#)9Gb%5jh>gF9P)Z92ScD252@vZmb6i%G?T>~uC1}C)Ok{EKkWpQ0?oX3j`7k)lmN$I"
    b"$#R=ITmu^wV4*BjK6eFLs$R)V<BJ6}=aMf8T=QeqMBWLO)DfJG?&?y1egv66f_l+wA`7>X9Q!XP2KE1?L_?Hs>S1TAw{if}iFOs5"
    b"M{&g3_8NKc%nj9DQ>Zr}?sWE-T=!QEKBI{c2HX`zmZKTHa2k__Lqt}!)b@q&xLmT%bHrbhiG*u6Y~`l=O-B%|bI5F;FlftX2CK?1"
    b"X9FaEF8KsRtXj|?BshDB)5Q{^Ld#sN=Q-wTSJr2wEJ$?;B%5}9YiT|$zo4vrS7JIl#Fv@9p}4Qmo-t4&tu>%`S_1~m`<bnElC;Y~"
    b"C6(Z8xIRk!n6V#VI=OrE2p7>tj(#I0A$>l@zDtAFsWe_dYZyCl#5wtJtCe;_4?axw*^vWZ8}UB~>{{(pl)dIoEZuL-aa1mgwC-hy"
    b"Tij$WM05CkdPoOk-10cBgvQZAQ96Wg_~V;x07*i4xB>3B{3)*&DNEG#q7kHT_q&+~>A>kvEskgQSoxr06k7&AJ(?AC7ZTW4Q@ZaG"
    b"e!NDLxdID&V<IlJ*DE`~yebnht=UdxWN~Pjs=8;@dz-+3g2H~?>UpsSjwQive0$|WQm9~z)OC3w3u8C)cqXhJGXvNoZ|e~kNee@s"
    b"g)G~r-J(4(&_&^@y74{p#^PX-MjV}mIkBCYBu~|GjPMcRqU@h0_~0b}qUd@cWSwms)RBBYZy!9XSqb;2|LJb=y<o@M;Mr={^QQ#U"
    b"8v!rPG?19+ikPR%l@VtgfjSPXom(5HVTH!PP?PdN8+JRil-pGfuWNt>XzBBj@lT6Y-JyDu17p-?*18Y^H$g!a!C~CvNG!LCRdu{O"
    b"7j%PckQ57Lqhr$1H!`5W-un80D?Lnu)OSiq8QZo?a#f9g5lw2|*83jOZ=tbkY(F~j@uRcWTO)voAXUR!r|wrQpDuYe@Vz&n%3^{R"
    b"e|kemsyM^{C=t<92q|dU1{b-+h;VmM421t)oWo9Z!f_YI2rARMOTyQ05h;zHUSqY*wm(txzR?waIja>Am=eZGLg=ww(gNpTQ`*>;"
    b"$ko?u)MJtBG!JHfwEK$@{V=3TIjX>#c`6z<cXlr^(C^vn?_j8*md+w`eS!TPbluAEV!kOxlJMdtlSB}OIkgadX2_AmG-dz>6`pCr"
    b"1oq{6WUIX`$!GZlZ?4v8e7jvS%=46WE)E&3_$=J7b*L%`7oMUomrYP|w*ETM8_3y##8RaUwF+l1L=N5k>m4VOvrG`8P1BY3#c6i0"
    b"uL6(mkKFZ^ZGNTaaxVfXfBw?9)r5tx8@%FPjdGY_w<K}{aQ$fep6X6IZkRPG|NB6nr^rv53}U~lV0#%9BYYM_{MEjy(LE>^*u63`"
    b"#aq~=OVtz}P8KYo><lqocv)`!Pn>Ik><yw`C3M(w|Bi>_2o8ugiLVj$|6}Uu7o=f~J|1U;Z8H2mAo(Dfi0>%j6N`HyjT80M5}o@I"
    b"-6bPWGhj@D=GBL=l<pbSG^4PEv{X!VD4lf<ZR>vHxk*3OD_h$iCPPjqG6pLxJ}{KOM|{u$OrnFTl@437I{y`2N)Q9nkv#ks_p7ub"
    b"0h3v5*ypU_5c!hDKM^p+3!g2`zm8Ba>43~SBG#R?KQYI68gMB3#+X7&HK9jEu$JOJUVy>&(N7gpbc?t91wZPV*%T5-qLnx61C8t0"
    b"j;I!JAQeTnk8ix8bq4)2KW<%)xdR@3;D%4S^%E_hxv(u$m(LH_Nr4__c(<7N^4)=<O4iBiG5E&LaH8<K^7eR@lcHkWk4La~9`xP7"
    b"o~cLg`*c-e`-P_+>Xj0J3@Fc~r^&v&vzg@}Fjj%2Mkt2&fehkjk2L-oOwo|sqxQ2@YsDJ+tE^6O?Q^;d?-_q?;Tq!){8DoQHR)E+"
    b"!QDCJ5dqB2eK_QFq6;9*=0pXvVXo&D#-i&)pg70=lm~CQ-M1T#s5O!G+o1`=`s5B^b>u)HzxqdB4j7*+Naj@Nn%0nkqdeu|GB>|F"
    b"*|!GdtB6Gcl9p^JnIke<*ag)E^h$TJk`DfnG9Y8O<M$~{o{4x+HnJ4^(O|PvBsVd^Tq=Po9yUsF#U^jYo{M9W;9vG9_^JcL2`%t{"
    b"6PWy3jZl-;cblLnw4>gesvIRE9^~L(&5j|SXHg+J^l<~nSvb;DzJ+2yZoAy#Y!u%G!7Gf<$0)w-#;zwQBmFBUPs~2Ps8g9F!<kIK"
    b"O@7m=O(C9k!Q<M<Q#jnoQbezsHaC-vwNX2;GX>&J#H8WttdGv|bE)j%l<dTM>R?)e60X%tsvpiTnL%s7`Y)PJz$nmtC0PNT3Z|EO"
    b"Q3en{MpCnZl8>f!m0$n!ZEX=LH_}Y$HkO(<Q_Js$0VN{fsEp(D>We)eu~S_$+K0nd1X@Q1FAYW*r1P|9XEKx0Zd)O79}tiV>hfxc"
    b"gKqk4e0l2`icBj~o4Fb8!B3Hm=L=s=UmF5BY!&gjm<JFk6s=_|UQ%&eLa*m$S)@rcySL`DoxAv(UtgZHm!XgBZiOI;FlS0SP>qD&"
    b"zU#~A9ll7rEzpt|bXo&aS;3m5W~&h-6P2@bmE@vQVDLL|A6C+homv&loWz~RsE{0R=HI|6r9sr0PIH$P^c03=vI+J02cKa=y5sl0"
    b"dA?dwboo2jd@vGenld@586VtK7|$um8Z6L`DWQ$EZ0R~RoibhL`_a%1LzN`azHj27s`7>(WRSzFY*gUJHwx?Yezdv6BB#AQ22eJ@"
    b"uRhznnOvpYm*GZO?TC6JAWMWcSE_pp#%XtQd?&0cC3g%aFa|FI*4~zYXOpn3I-Jrk+@Sa~o;{kjUrOFiQ49_r%tv%mirEDfMsl+Q"
    b"-LdlbChbsHg-I0MJIl-AqG{k;M|$YG?VdZoV&SChPC#>F{}isHs;DKMFIMp?_}q6f%%2&744W&{DsNvh8TgYxzjZCf>K=E(H6`CC"
    b"_Z5VBeOWe2@3m*nhS$qiG6PLMPD~ON;0hwHDV&W%xl7aGLPHEAy<aCM(!W895II&=&4jg}#x*(2DI&w*+hKyV_>Ooba2V}Mmb5*~"
    b"yN00UOuv(if5I4VWdGT6GvwihsBJlm&K~!j(JQ^5_a@ksgB=rxfgz1X7@tkjHoGfK<#WBvIX1mn8l6I1?nj<1<4)DD)g~=cC;2tG"
    b"X6ya{$6)MwE;RWy(W5ImZ;!1iNv|b$CTgZ>O8ec>RKu1{CNl>4tZ?FHY^xF{*!Mkb7CoOFiE?<oo7ao;gF;eRl&J7In)q4Mtk0XZ"
    b"NR4p8DB317p(8mNobr)a?VR#{iQ{iCXdVq^O~PjS?fz8-PI(B_C<W=rUAia#UEP1ST;4n##xWf|b<xx-I%`a=2(06CdD8yFzbND9"
    b"_o7qZU3z08$9m<VIPrf`L1P%(6RVqqK#adN^Ao=A>U{CQOGq65+u)TjKUux^9tjxwcNmw$zX7x1nVoH^ttFC+rv8^eF<XpPu7e$8"
    b"nAWhb$5-#P@!UQcey=ZAkbFoCFZtm$M6jFmaTbT>@;*jmer{6r6}V`7b;%5>?7T)tB}d*ml2CX|GV<z`GuWulESc!!g!J1#h(+Tf"
    b"e%gVEW5dx*UIC0;WNj4qnMLOab?ua1&1&-`ev=8-Caqh#A_WntLpEq&ULrT@^!;x1GFJ>>y96P@^ofLwlkv*OuwjETWt3Mw(Q`Q{"
    b"4nk~S;Oft|#`7WXx%3ir79%%3Fkx3EM|0CEBczU|NDgf@r0`(GvG2Kh_el@O{;t(_R=&I;#-$a*519mTDST{Z_Z##il^AWy;Tt6W"
    b"!8Zh*s`8X?U?2cEKb7Ax8zv;(+uwP~a^Q6+jm^8~d8^a><};me*LMhsl$i3a=@B=1pqlNu(=knf!*4zV-IGb&*nq9Qwj|@$15NJy"
    b"Vr^n|KieIzxI1pw&V)FiK0Pox{k*-bXJ?W^Qn5m>?G4l1;}QBDx@(`@cG<@}j)-=2BcEjQNXuex<MIsW|CfBla)S0m51)m(NnE$n"
    b"eesK-G59Vf{)Y~A$#mXp)>Wtb%A0X&9Pm9}T!zA~1wRH+-@$SX%gNdw=*35R9T??dwx(?7KOZ($H$2n*TKwL7<i=g(^)}O@XVofp"
    b"mPXZpRWAzJxIQr++93JpxWLE=xZOl^Y7I*DomEW+|JrW?{T%f;E6K)UfgoUhvJ)u_=(PuD@APXTeWy6|$!URUwn*fbX!4cI8&BMu"
    b"<0`rNxSpH+1d(M2B9m78d^=7pd)mKs09S>5IrGk;#haF}hoXR~(*kwm%e<X4s7rfhmnQr$xCf!Bi&ynUJgaZ_O6DwqTmg7wM(BAx"
    b"ubkOv0)T^El~F(7#~~sRJlK(>%Dk;wXN<7BoS{(DT+J<^9CRUotO!q2nu3#cU~t#exGUYY{jmb<1ONOC*(+(kEAF#$=yVJWsy$t$"
    b"Qyt=T=Q@J{x)P?j6WAr!%h{w8?Z-`%#FI?b2uv||U}>C7{h*_^cph}eCVDTk^3dsJVDn-Q#IW4?7daqwY~UQ29Iv0Th$NyiNc;on"
    b"v052>7|BkD@j}R#87iY;JU}qg)wL#(=@2n1Jn+2#=|?|816orl;N~zYQMn&PT4LTlbV@nJe@vuceU;szQa=x2cOH7pWQQ>x-K);4"
    b"6?N9M`0<e@qZ5&*;kchqqHE>sqEw=0)SR&qmD{|GtM-?)nj=e~Bw4=&qpeYb&MD?2&AM`1t9TL2qIpw$`97GDU^5~}lh7C}?&!Ro"
    b"bt*DcCC;;hsC_xl4h<HJiFdl88vpq5$djXeVlkSu*97kx^(WTp=hjPEAT8~ESjrQ$AnxKwd8WUUf+q(31fLu%A6B-R+AqjXx(xd="
    b"{u(giqs4-_we42*uDv<Hi6j2V#gzw2S+|4ZfxZqow6$c26-KDV)8ah$1WUN>dqGLK(x4J5$&GDPcl$w=8n}-bdy*`HXzli~GfL>+"
    b"U$#K<Y}HYfdBRTD<PL^!77-+%tmpjuOCVBM?z{fsa*4IYD3D_>fpYOT5^|{9_e?HW>dpKMz&y2Fylw0x0+}DerrX}&*#x(m<jDwK"
    b"$m34FVx$*r<Kq5XB~YsaN+e4NDm!pUOxHQqNwffxKZg<a|H`(!kymh?y%+PKgC(Ye#2vP}W5Sgl#R$C)`Y!smfv#@6?fH}k@rjo5"
    b"yG_W>H6D~(!5B^A3K;UB#p1P<;T2^pRtda7FR|eOPm!3<v;NZ=gFy{WGMWyuIOSz~d#g7+u^;GmAgqpQ3(*LlZiJ!pvLHgsl1BtZ"
    b"MAZ7>(_M;LBE~;;+r|<hSZmJvZ4B+~J~3r^)u;P+*$r7@R9l8AD=qSGDmD>xVhkoVJ~LoRhU}f<3ASaGp89SZH3{@um-8WGXK$%2"
    b"#u)qzTPbamq*V-BNQgmSWOmkAU*8i7OcT3#P=@e>2fGqjNAigQmPyWxE4J8MfPB0-?nKJ5R0DL9ycEmcui`Q(?E+3PsFB=Cbtq#v"
    b"gSo8{c{$H<%b{wxsMXLUjC14PSnfAHf-?dIusYqfVhu;T3LREd@&f99<%I1{=g>&irms<J#neYYmERC1qsC<+c!L{yQ*e;Feadsi"
    b"2)yo?ac2<)7VESNI^@TwU2daqcGJo*^l=HX|KAx*=RSkFD&EBrcE*Qqz8ER<Cu=qeB^ta)H?6{WB>7sHt$;S|LZcMhXr%Mq6%@|;"
    b"-aBgTo|QUi_er|w6ZZ4CCa{IhxPxn8#56aez=ofrLi?j>_b`7}kT7(hyX7p<U-0s4(|$$-{{hh)s>roU<$oU;b<mC=GU6%75{gcJ"
    b"g;arkpiT7+A1s;@b__L$IfZhp3Bo{Zg~rlU@X)ptT0C!gd8>cT2|&Gj1q|@_NNn59s+S}0M3AQ?gWJBCd<QNGD*Tf9C6rf>U@n4<"
    b"&A1~+K}4JItQLI-v4Di^o$(w5mh@Z5bO8&YL16xjFT70ig#wkDMGW3mJE1Cvgf}^6W0*~7otbna*aJmU%J?F_usXD6W~{NLYjRe$"
    b"oKl=wf`^LQeqb!s>9C=mALI*Ing3A42X<5nJt&@|dGY8X-(>1hSU>{{l{lpao`h_5i}vS@P|&0N2nCa1r88UHA*VQ_tN5?5Z*$0!"
    b"160tvbp#sksMM82R$`qC=d(z>@NGEmN7?RUfI~0fxji5}f{z))#dh3lHTHU<=I6ux)XQteQnmaI<OWwlFiP9H_Sv_&_#LQvBxQyz"
    b"Q^nk*gyx;%SQ$`Uv+|j3an=wjX7k+2Sj^c>BD*QlO{yb{o}+%OR$lJMa7z|uU#CI-)kTtLneQniqWheqKA&}}a96-z73U>`BVj<$"
    b"JIqgNBQ%!FN)vRrxY$P`oRq9$zELf88Q*)}t8QbF%uaJR6AFSi)>>C!*zy$y-7L7v-RK;SEj@4&ozt{gQ&SSc4;O`ZVv|Kt2b_rw"
    b"x*ktG7<M#wfEB~4GZ|G!C&CY|L&h%ya$vcPSf^XvRF>!MA*Kqk9R#j_peQ&7lxrx<XyLz`u4y~~p?ed=or09l=MWBj&kn#N4>6+F"
    b"4Dk8{9$LVz`=&03Wd;@s5Q644h$@5vkLsA30VmRo2-c4jI$|K`E(UE+E(0@3Qq(2^fNe4>ksaq`1(I+Y4GZ@H*Z6)(q0kk7uxQ>c"
    b"n1gj45Kzyz8U}(F0$~c&kc9-e@dyTH@%ij*#VY$^cvtmj$i@(+E=3h=)yTF%#v2W9AQ1uTB9miSq%|$!v+x?pZ4fcVgCD#o?dAG8"
    b"drv_{$_>lefCw0Se5$c#?%54deWB5^Z;3HUM?#js+glU!zq?OD`~uPK!@5M%xULJ9%R<O9sHDs=172g~gfJvj2iY3i1_C5wytVdt"
    b"z#6d82ykt<aha8+%_KTBOx6$d5zr>|XZVb)>d;bs?c9V;VS|@8Z+iHJ^~!Egarp8GjvjN4ET!jD%Iu+@P$o(JSZn%%JX~N7nw*sT"
    b"n(P_Tq^UHc)@`7j#5g<l<APsROz)sVHGS}sO$l}p+2d;A9lhOiQH^QzNKAQaoWc(*!W;%a+5~Xdvv;u92xd`c4;a;_1P_-L0g0fs"
    b"Pl39<j`jjjgiZzEwTP#`F!u?{n)+am6;az2E%s)6>cNn4_SaZJSsH0>g0KVf(HOzq0=?`Wvb<5ZQK+Lgh?}XDB2XB1V0|-g90B9@"
    b"QOg?739~t&Pd>1wo+bCOB0u<<wsj8;mjLllIJP}fqyo5Or!$dX;n*AC>gW+WSoeFo(6-}kV3tSsdE!tl$}-}A2pid_m}yBkqkQg%"
    b"EiL(^_Qm1W@h^gKO|UR6N*#Q)vf+i~8kp(r<T82L0~6Kcj$}n#Y@2}{h@^NdEraXqx^yP~)Rf)0LFZv~ERA05_;_6&__0y!3XGO#"
    b"AF8T<|Ik0DOShYB6y6u>g$ZP`v4@6q^A2)D^0I2eYTRowsbte(1kra@Yu`)fGtV*6@rU)Mb=VD}B>_GDz#znEtwOmA8aTE6*(4^)"
    b"Q@DYW!_;)FwU`ptxH4zV?*0Ilq$MYe@$tzrkP3tkG}aN_PH4s*{1WfR4UAQ(@Y8;{#h1#>Dd@7rgNY>47ZG0kB3Pju90p>vyDTc&"
    b"?O6{`WL2m4Nu%zH-5__Z!J~>^z8qE9uOmr706bH8?D&PF3DO|bOoShMVsE2hDIqV7O{<EkWAM&vgfl3uJP!&HI3az%FkB4r>E5T="
    b"b9V<Bt?L2^p7x!{s_E<21t$Ibi9a2a*5lYaur@|M<GK;50s2K=D}ARE+p$}RBQyoFBrJ3)s-0R7B)xHt2Ml2feuyyt#BYwkA!b_u"
    b"4P@b3Si(l`f_yjaO7T%rkO@CERwqy39V-7Xm<teG-CSb2ybovMql8S%EiUZuvp)rWgK3sc@!!GrJ}!HimTwt#(Z`sI6Vxg$RlRz?"
    b"$?`lcBd7SMh`u62ON_u9N$PgnJL!^OH{8lIo<c7eRZLqmv}tK+OXJIMYm)HJ0ec(U1Vvx+$+nK^pCm~mMbCV+P~dC$NVd$ZlMpzt"
    b"HA}OtE5a&FJsjBTMsU~h_gqb_bI{y7bG3A)bM{^W;8kA#fN}M_&|2*?h2qUOg0_d*#v#OmPqm(hS_Qtiz5;ekb@Rg^y7El^UK<c)"
    b"8=Ny>P##Y<*DFS$XqIVqUK|+8D+SX|xS55ny~OJ`X+fUjt8iDkDfzbbPQo<BP%_&tRPcC3(3#F_LpyTBVDxCN+LI35WAzuf8W7ZY"
    b"6D7OG+<&c;@0_O~rKmD_9g|UT!AIleAgWWkJ_pBE)tmABQf=JU^(W8%kMJY0Y68uCUh*b|Lqg^0uW;!zO6&jGm@j5Y2cMl82QfRE"
    b"X^X1bV+gDYY0uGGPuf+WzmQpSap-y$lFly+(Lcs+J2wxq1+-q+k!S{Uww&n_BJrPry@!-A-Mt?kksBV2M6TsX9>SYX8V%OJbhm!r"
    b"??;^D8E^oI!0lv(qz;bw<k<n{G_pNx@_`YxNY9xirMf7Q#GLMBTp84})(y#xdKVso5I5ory~poG&f=8^f}xI-x-AXis~t{~gfG{="
    b"HUz0%KFKhnkxk#y%T@Bv1zTM~N){>V?BKGlI)%h^2f?~B)U2>gx2iX;%+qFW;4Ry-b%JzhJy;of<0U)BPIA{Y_Q!>PH1<y<lbj@j"
    b"A*G(bX{Vj@Gd6t=iQ`%7x%M=56e3;8yh`wPcs@cco9*|U>#`VpUwIm9iEzRx;}M$X+Q~G$!G{SvK!yQPe}x>LURU%{{cOD~1hYKQ"
    b"yYv21Gdw*fLH>UBxdSh9{2Y296uL=H#M>2)@-dCWMH6TOY|7oqclRSE*pEr`8|7pONo#E+n<?2O(4?U#JHq}NB4qRz`>6rD7ue-U"
    b"<RvqZy-{A`*=+AHhWlfn+wh?6WvH{!4S2)iyWr<j5oj1n0P{--5PMqeRNH4_r?5FYpO!Iw1`MgezO$lRvBZ9Ci@i@A0+XQ<(ISbU"
    b"ZBnj>DV}wj?7#?G&`f<QdXo4Jk^kD?h4UtdEkJ8+p^O2QHhtIfNyrbR0XdVlG&REzKdchp3~X3gZa5Tr^!P1B%yii^5IaUh*!Xv{"
    b"Jj4vkjTK$drLHCjMb$s`JWpKmZBpa`^Q_kSK_?%qrzxG*F|uj@bFogXAbQIZ;B=kEi|5_K3l;nHf@+8Y4P2%rs-o{wj*eHa<-=Mg"
    b"LG_{;dlC%=OieNfyJ#i#_h7!J@eX=htWeY>*%*G}epyj|dz2mv3Y1Q4%hBsAT5+$8Hn+MEZJa#|G@~JO24NWPHSKLBf;*T&5(TB8"
    b"pOY000i<nPR-t7I)KuX8uqwx3^4=NdY3v+O@o?X+U-+QRVnU*)il~hR{V;uFeqky$VE<RQ*wmk3wf+G~yuWcj+iMQiBWt$7c?2dC"
    b"R*Xqykg40O69W5T%N<MJ=6=`A1mGmYV{0DC1y0DPz&&29zJ-oP^JQdy4BDhZIvN>kuO;76+c6HdR$TZ{_Lsh@Cdq7Kxb9ZPsgxl|"
    b"Gk`j5K=J!yIjt>TB!jdvAV$`QBLQE$@p|9#k6bgOS4_V#m~~)av}-Wv?J@;cwqS>92hGr^AJJ8W9*1Wi>_v3uA8D^`5On(@K5)-!"
    b"ep?F}_>~R%+_y42)u;nyxha!{ioP>Kg*Hu~??wg8L*wjQ5o2KavA#Ebo5<>ORkm_0=L+kA-&P}}*bBGplf7TCG@eG~5JiuJ=<grA"
    b"sD`h#b!C1CAk7&4gD5_!Qq1Rm%R8jbAAi%9!3Qp>4kyuTy2Y?Wb_Qr``LbLN0-W*&Wc(fLnO2ajZ*CRe6K8afGE^8Z>gJu@to@On"
    b"5gDl*g8Hna`i@g|hb(ZauP%k-E}kK?#i1%Y)`)kw7wgWf{uR=Om66bgZYgEHC5ktUtDL+>BFkePJ2_7+0Y}<s>?qa{<1qG#uvuca"
    b"9lmtHq3osTQ$Kl#m$fScR=*mXaa~F{UHx(uR&K8U1J+=fO6BEl07#_?#8Wjg)|;yHu5-|QfX{=@V3YB>YU`$8De6;WE)URg)aS?`"
    b"ME{w~dSjFSbc9@WuX+}UUycCw%an~*pz{MnTwdHMj&#^qjwJd|)4j76sw2As2v?{xPbRLj04^ETSEDlY42l9}c!*<fv7Hv;R5bT{"
    b"+r-q3uh-)!+x|2FdW(FneF)}AI*2H;^jsi)jC$;>s-!6HVZVrk1|i6w#1_NeRE+*e|NB)#2DT2^=ajtz+S9|Psh*l<=JX4j=iCeG"
    b"&x@%w?I7G{OY79oyE{4a#7KeJH`1?q>x$&YE#<>g+*~BXX!FmT;)$A}6{s52RSy}f?2E;TjXIy<TH@|ukTx(GuZzI)D*5}#<o=+h"
    b"m7@Mc#5_`ZPENggnj7Z2yCzQwmP;&c17janT-kTIZ_LQ+T(rqk%XP3`P$})~IqrDb%g0h>CE5NG@lL*rxA0Xg7w1{bzCC9Cs&tN~"
    b"?h6D)JKsWE&D^(ab+?La5r1=$QFJ}ya;;q%BXM?XT+$=I%R;<`MoD!1SeRmE83BT+`~*tWY1mbJ80wj~g^@f_BK9XxHwWwXqwkZ#"
    b"SOm3Qi5g<DOc|T^nvmpMZ|PXC{fRdZG}IT@Q=7f*r5Zn67u|+P)ag$Du|EKi?1N#dOCj&k(E=RGy%C*D!}UvsqWDGl+)FQjHehNq"
    b";97$Q`P--0VG?$&8TAKWF?^yO64mLdzBhZV5)4(zR0^4IPzD=#6f3tNPy>dt<)f8#)JX|U_XbXbVmcI@^VjMu6cK*T)FIeTK$mqN"
    b"2o8WLU#nv==b=tqD<o15h<y?7mSZKA>!B~OaL9f1R%9X{>{dMc3t&Bq*#E>#4=TOaGN?=bS$Bebpjsxe9Eoova8|LR4}QwzM;rJ2"
    b"|MVUE4pL}F##1PZ+>j{b@a6cq>5bWyD{KlE`C4elOR(Et8vctlBFiMw*%de3nsLYV2tqzGuhHk{NY>0`&hWB^{ZrnjV+F~&73#{1"
    b"5W3_mMzIsq-6TDv8!uS9tnF}?`;}8Y>!*r5hDk4$Q6k+a{Dr}8Vod3YNmu(zjolfb>iu!{mjXhM*}Sm1CwZrqvFXv3$A}Popqv}{"
    b"cMVcU<@1g#ACWEXg=H+eJMtrC+#o6CF1wv5Jp){7A$HI&**AY@URfYlLapOT77u@ymGV;UEl+!`%D3Fsd^Ig`lagJaqa-37j&YQ!"
    b"YJ4$=zyO)-pC#QuUbJ>3`QXHsGLOEYsoLt&t@KbXs=eblpm~TV!pK#(a-_ZA;K+>bpqw7O5O2s?OIWpW{LfpCnKYOc!E{J<G<Lh!"
    b"_duy=YtiiyV@IO9PU(GfA%0_m?{1xm0*Qm}m@1_Cmecj0d1c?iK{C)XM-tyAlupJX7O+h@l1`XPYR=|2xs8{%!p)9Pv^9)PU39g5"
    b"IgjZYvyz7B;cAKd`4lJy!x(%b3s|3htDJCXY`5(rq<s0OYo>=ShCZ2Ee2N20=vN3_OZd`x1oNAH?*q>mEO~xLF;5Ln-xg>CT&R~B"
    b"u{#+k7#buWI+DDAC=(SLs*d%b)yfts{n`;pEQ8=kSb?)&W!#srf-5>K`a>Plwj8vnt_N|{vAW9B5)Y?X&t1-M0bKc=Ce-aBJ`4xW"
    b"*d|A9(3+#e!5u;}w(QMO9ECLAQk5(S@b)5t7q-n*3B`_rzK?tbKgow+xo%mCqaCLCyg*jLZW-m~U~+~o)0Q?_jT!1;r!77E)$vvb"
    b"WO4pw3!Mo1A@0+(%E4H-LI|yQJ7<FwI@TuL=)pJBEw`xflFVP%K~AJXG4{WpZW^2I5yHo{uc!H#L^nQ=oj(f7N2|$??iomB{&!-f"
    b"s)>LsPV29`u-ANygo#o*A}U+@Ti6sOH=-?Z6Rv^PJlJY2Tjad)8^f_N=s+vN&3JM$JE@o`!@n%F)41bI3rZYNTg>d~oybFK@(nJE"
    b"qNvHz4s0(BG8zxXh;2YKwte2)&!t@2l;M*1ewKv83YSZg!npHZ&&y*<M@qVbap^#)@@$u2axmEec|&?)sSGv#C&e36SP7^THe$7y"
    b"=7ks-O&Ch{IsQG{Q1cg_#jnbSLaJhTWdrHpy#8=af>0yKoGMT2ICN>)l{5Qz>m05KZ{U5&C#dt5lcYjML%altv;SJm<88NgG}|ST"
    b"MOZ4`ek;Nnph!Q?1M95bLT#4+WS#rf7gcUk1&DL+7@`FD7mHw*PAQo3J3;CAXSIdtv_U+r@*h=>_bri4gVR1MqmUH>Nc_SWVl(SB"
    b"BMP*s)3vf~D@HwIup9WhT<L!0r0S!09Zhf*u<3jGMBbHh`+KP|I7!D!LZ>pzo4YeiMCH5VC*zVH=X>DNfmpqXUW#7t2^Aj6o%?SU"
    b"o{{KV!yb(B%p;m(M4&<~mraWg{vMn1Xl}sWsaRdgiIuK8S4ky)<1diWE=~r(xikxSHQgSmF9o#(KQnFjYC3V}U;aqP;L~;=ln9tP"
    b"oqrvBZnFE!=(q5MLbEhV^Uw#DNqA}8;tu%o{h<LtH~^vPnt%U(QhCrrLq3F(3t)E&L*j)^7h7_}5s3Kqi5HzKW<;)iTT=#78f<Db"
    b"+U7(6Y9s>Ha83tM7a}qmT%gd;p&^;?a#cwM=5WW5C_Ms+QAPkZKz)>CB0&|+_DypiW;K4w9Z#2WZ84k#$v9jKX6Zpf#^U<Jn}<TR"
    b"ZM0fu5&5pTxyR_&C>a&A#AVi{nQ{J7;7htxtMTOV=bf(I(?h^E`5gQ${#|sR=BKxA3^vbvj)XLSiU_~&-W6ub{l^f39qkJ!vaM09"
    b"M?<vbxo}l;+6h3TQ8=03Ew%LmO0W}KaB{n6`cPFlZ{`PPmZ&z6G%mv!17=&bMR7-B6+|F=c8dIk{g8ZSj>xa#VpAL*U&K7cxJ~y8"
    b"Ao<Yayg=fn3dohHF`HQ6x4V_Z|E%+c^-la_Is^iNx2_;){6P=Pzz-mIE!H)}Hk={(sR~FT#7yj}jd}xd4Wh8D)N36pd4b6!B{t1F"
    b"D>pQ;1V0bTJt-**w?0!oeH@h5>jZ$Tt?vR2vS;1Wt7)R6;&Rg<U9Y!8B3~Djw`0ZF+hkvEE;r6?-l^9_MoHw4Z*`Gr;VL56(=F^P"
    b"yg&l9g*OQegHbJPoZUXW$w3ttn{jj;lhsT-@eYp(@mTNy;h=;PRwiTgBxrOj;RYA|t}?PB^E>|LsR~(c+vK<aYI;j8LZnzL2JCow"
    b"MgGFzb1fggn;WXH%n#6cM{dwh!aYAYWT_^MISsZ%e=q1;w*#<dTsRyI!NQ@70y2Y1N-&axo-ww0vUp~NvB&@B^FELo+w0Fx4>=Ox"
    b"p?jt^3;6LHR&Eu=`rtodSB=!JtrsZ!@xtYAln4!35A=$wx&D+nHFY3TM(as|O5r7ZAsrP5t#}72>p7?mV^isvn83A;hgU3N*2m3~"
    b"-5$wG(qbAMJ<aFA5E<mL$Z}jAA|<yy?F+_qH>%^owtIM*Cju>UJ26ls#JVWoF2Am0mMckqqbGa)*E425IeOxSc9mge&14UkIL)Rq"
    b"uNj_T+;JkOG@`jiojB6}nikKtS!dzc5UsNe`AVp_!K8bMNxTa$T%x`%&^dvvI@n4{KKLi+i_A`JH=tn$H;j(wQZ_H>13Gs$Gxn}m"
    b"C3{d>+4ViS05o4+7-HDb=hpuS;bcgGn}|w%dnKf~$nCm+R#yQzH*w4TtlCxLMuNh?n-RJm1frj){Tv=%;Z#wG@7(0XA^UUiL6}?Q"
    b"ApiSWswJ}D^(s>3cC+cLSHgQ#e0l|R^(m*p+c_XR-1@{W3f?17v+)A=GO7BqO}?%><%U4qUf?K`X@HqVV@bvK-Wafh)n-uT;9Fy*"
    b"D2A`&1xR22WDCqWiB1;#AFPtELEu(G{7d9iP7F7Ih83X~aR9fGZ;`7W;Bi3{>lJ+Atr0`^RRO8j^25wIL|4OR4;Szm@=knin5V&u"
    b"?A9Cv?5yGITpP$_3NwPGcr<Q4SCwQ~#%9e{eHrrjekywgu_*K4_?SfZOBh@jk7bXWaiZ(<m*qKdng@B>{x<XH%q59?dbm1ni*6xV"
    b"mV}OyBz%$i1S*1OxdYaNGS^-=m+uEz-IgfKgdf_^aB>$k`VV!3xcWMOlI{Ce$yaCZ4yEP0_FWQ>Dx}R{N~HgB`nkQ8Wf=C%y>buV"
    b"qNQ7h?i6SY|J0o<>E$U(M)>;0=}<~^oPf?h&CkA<kSC(5V^0KrG+Yi@K+7|j3Pg$_#7&*<7qOfgvzHEvj;e7D;d&t9SGJy6&8mHk"
    b"r!%<Oluj+tZj1i|U*xsgHNP=MwTb$UL=>E^W-;i?lUT<>rRON?0nX&q0OTsdax`By(Vdw)0kU~8aa2stqlo@@)bjV(MuEY#YKYHc"
    b"zFv^rKXG@F4xERX8cSe~<6a!Er6^92_+|+U50Rn+Px-D0yw(hf=GpQoX7qO7A#l<(s$=x_0bie>V02ZH!_1HHE5r*oFdD0vwr>Jo"
    b"W5R>{FIl=ByH+jhCjU=2t&!RY1^g8!(-h`1FGOi4yHnj9bxzs+2YyU(THpLnMN1i;7->MDl+dxKDV7S?|HVF;y>jc>*FABa>J=~r"
    b"eBGn4*?5^q{*rLi2oOq^(#kIOYffRdh{;UA__sL-Xdf1*5(=rzv<uFkiK;}sG*SjG$qlwZ$zMqCL;c^t$R8Hnqta4JgXd}@arCGg"
    b"MrP<UWu#-*5lk)t6P3Cu-z@Gpzk5I(x%dl1=N>m&$9|))I1-*lmionkkAbvFlfuDiPaJ$+R)?}SoS|_o)I!XV7(rg--nE156q3If"
    b"wqZx6A>L-0wjcW+=B2T(AG#h@?^WHBRbq4gO@NT*DlFzUrG!Jvs?EZA2Dr?z{L{E9mN{oaDcdqij>*o=cK?^)efH&V5(X<&YT?fZ"
    b"%l@;3VQWf>wW7L}Un5^w>jRvD_(!!It*f-I$ny{dl4-_K7VGD&AmFc3iyvkSuIf8M;|dQ*9b*qTV#m>#Jb)lG*2f9K$X`vJK<DP7"
    b";|j#1ZI}pd;Dv^A!H?4t{qVyCiB_W@4{%6tH#XSB+yB8$9oLV9W-$IiBdj;X@a_1GsB2t)@?<FAky(MR&8%aToc9<fN1J*J9OLOA"
    b"!sEHJ)2gOk&~|Kb*x^Yx;SQ!0Lc<hTQTh0)yC(~d648L23^RSGek<=s9SyAt5%Hpj)e}n_PH#2r%KlEg1MBc63v<XH1zqSS$AfI^"
    b"TE2-K4OtB<FjO2NK87PdESZH}`L$u6Er1y}dO&!YcvL@Bq4Z9#Y!r?}4yX;i+MbLCO8+lSt3iGe!aYd?oO0Vvly;vu=Oj$rGbu7w"
    b"gIRETpy7g^BJ#}G4Os*0fd2i$%GDzABYibk7BOQj3E7;MbjnN-VHZY=Htlkn*qW0pPW&??PxWsOWfeeSeqjDiBfHe=5v(xjq9?5s"
    b"3rM)Jggu?OlN|;u>BJ@2m5&_uZ+`iGH31{}5M@$AKG|u@(!hAiuuoFPK&x4=-d;KCe^Dxlyi^>aBicpObG2HYcMmAgB%-ZR-r(5O"
    b"wRuone|ah~fPIPh250;mp(A6%3LG)nUaDsaCh$OF&1lm!e@2}oVar3Ve9X$qB5WX+H+@q&AIe8*WXfwh<}fuKir?|_@3_;#JDbA{"
    b"?GEXm;o$$EL^+K?;6JW7cKy9ykmSty>R%pAVxqrx-OO~+>aOIMy7+z>Rv08W+-`GD1c_eM=*+g?!=6UqIP2Fj?th=Wpx$XGs<UKA"
    b"kY>$a-je<<5W?jjzLX({Rk?AS!I=tXB<K~cZ?*CDs-KngO8G)J?jFCE-TvP`!c4g9RezP9lp)xCz6dI7?}(>eHlnQC?ynLM-bFV("
    b"c;Sz|k94#Z_N%{wfyfkzd_+)bmrbdMPe80+ksA~@hM+nWFn>YOjq^K^9_o5lJ16SQC|d;w*@t#mFhhOHZsURY$^bp>F8OS>LC+_5"
    b"o65SveJMdq?;geh5(0D+iC$U#oH7z_uG^)0BJen=Y|5!tl2Ny3l-qr#o$auFk>C_uqn4!;7Zn73(e(zCSBk=)2iIN0i{NsYaRZXC"
    b"0vL_`rE}7%?eS4lKj2blj>u8KVUCClQ}7#r-QBG6%a9c=PnPb-bW+|iF&IMJoE$B-1h>k~+)>7v=-*)c80`in4zA`hg9~_{L;e`-"
    b"2Xmi<T8y{8J#)Y0@Ew&ECT;dk-yY_y<mq{5QN;SpA_&0A7L~a2?8%wErxeByP<UZQIHig`#MYgc<ZtJF`E-4cW4`vv5qr;PYADk_"
    b"vzQ%-cOp%T&OT>bz{kI%F%gdqTYWwJQQEVYZYBx?<l&DascXPW)S>Q$=VNv>q8<s~jHm&Zovk&XsDyX{f!&R`S@o_XY?yUe{ee_A"
    b"wTF?%*B8uC$C~N59x;@cxLJT}#;!kg3NqI&ABdNOWpI3Y&?d(_*i8i>l2{>yL#@M{rrw95q@Q^kjiEi3?fzV(@RKJ?m-&$oH2i@p"
    b">qi{|`bSJ{FrK)9-ZQB{8yctlNXirUk4xMR#t#z^;T_Fv-yJnDDCd6}C=j1l@fa2YdPuNl_<b7)uUkIfM0rd^oZ;scT17gR&tp=="
    b"8g2vGj|LfGBs27QIQ5LO4CJIaVwhw~aBf-_+KBP|L21T|p+Z1jhmQpi18=7M-Se~Or-#OE`zj4@3`5=~r(YA|aTanUs)m7|EzZ_U"
    b"pU8tMq@4O{yqpwW${b}A((mG!7qBBgOm?!3piK@>?&uzpvP&?Vbg+W+v|a&Niyq|VXn+jTL1@d-&(YF*V14Sy^S6nOuTSx*;sUFy"
    b"A(A9Y%3zWhvIueZ!8pwwiXNib_F9a0k`lVsf8N?`(Ayw=%GrA%0qrH6l+g-Q0;1eRZk3LcuB~AjojmA)+#M%J-`(q1u(DE@%3Fj{"
    b"vMUOPte>ziD6^b<sPA=iy^e@2godFq#*W7u*H)VbFfu{vHE`tlas5+H+sPW|9DxbZ-kUr&Ch!%c9}^PX3j*`hYeasoFZ$jU1(#W7"
    b"$Gu>Nza7mH#16#-#utu0t1AN3yFz+*tj>^p7RAP&UUJp?M8Y_G87Svz^_LG4{|qz*juNIAc&KZ=jfdw57_z?md^;9dKg?Z~O6(!C"
    b"=-Qhk6X0D*<Fc0%4L2nNxkb%EZbUC_Sx&QX7F}vJR0M>tTaFa1H7zZ;JEbUo0b;))x(MSBt$7suFVQBt2Oy-G@s-Ep;hdyL<T+nV"
    b"UXI*VkE+wwxkmF#z6UI_JwkHO1HH$sly%xzbCdC3e0^Tf^aIFY4R|$u@@?AcihtfoEhhGu^c1%{$>A3#5Mo&wVHDi=dW4g-{AIGG"
    b"D$0;%C%#yFM8|#F3G;+qjv2n0YiAQWZ$a>1?}OF0>9CTaOuuIeDN|}ullTC;D2;G`MU2!q(k7JI-T&`XHG;H77IkZloCMdVpFSQc"
    b"JbVD$1P0JsF90>eaUBUO(2Y?WBr`6o)7M%&8;a7iqJ72u`Lk7)|6+n%l>DEIg4LepJbAKr8m~Fru-`ZosIX@F@vCj#T{bp$!uK;y"
    b"mI=&YBoNdByG9gH7f;OS4^Le2cVPU%mB22!{QE6b-*-m`WHdGA@_@_@=2q`Z?rC<7$@ISKs=5mW8YdzSMBlZi`p!x;2J1Y>om6nQ"
    b"=pPZio)t;+@r`q}bpJ?!&z&PZfk%^AOg23lJisS6Hm>ro+nteaG&ewoF2=W^qXVrr_Ut03LDfs|>O=z@DQv6TEeTsbGv#d;>6-`M"
    b"w}m2KSz=DZ$`-+=Y$;-0N<enD_WY2=pLqPc_C<ngkB9s-D7g&Vy;6YyO_6anWD_yNo>caVqunaWN$UZ}xrx$Z3E&8>=X0Qzv)F8O"
    b"NlabdC7@RwjIvHWJYV--zcN|6H|sFn3hK1=<;I`Arq-WK1sr>D4Dtpe9Yf|WNltlT2jZfPH3co=Ln9=HRfpGj-g2+FQcQMA+#ql~"
    b"3$&WUPjfok$qH>whwUV9o%!XKv^tdD9)M*1mF`UTgX5s@_+W!}{>3^bQWF~`UMN)0e+E8P{P9eJGUKtD8=>C#C?FAbQ(C3JM1Yep"
    b"hse~X(b_(f(2?$n&(zqsdN6Z_#pBjdhr7w6T^D0E5swVdalJUbUQ4TaHIdRXFx{O)=1yLsKJp^UU}`gw2$5!`XfQXM{}T{80kUK?"
    b"9{?E=RGyDr(o<%MvfqOzaCD)LdN;tphZSpDX2v!Cq$j<obiAkg;59s~7LjN<_HN<0S>>IiY)LXXXN+^Pq`GVh&aBJ1-V8)%y#}^1"
    b"${=nx5Q9=Dh{}!-ocuNBF^u;h1clZXPr_!^6ek8irk*W@yeNXjnxY%Qdq0Uq;kH=@&cOB^`NK+pwk@aypR~x)oF~SFffn@?TX@i|"
    b"o{lTm-5OGE1kLx8e;At)5;-wn#*KyR5n?~gJZ@kB{Ks9}zqi!++$}=Uv|jPy`Qf1_2Eeexsk;rr6Uj*VER3YIyY%=s-!uPH)c}}^"
    b"FK<M-$}m#UV2w6qOKb)syi>9+nit{8pN~I1ly1^2yOpjo5$Bl#!6n>lJf0b3bR?(A=XV|vn4ql?y1tTp@g{rhTf8sk_k97<E<!a@"
    b"k8$dg6~yXk(SR02&2uZ3;-8#NIQXs|rALL0c&a`xZ|3hmSA&xGf`^bP)3_9r0L|r@EPR{1SFm9y7?5K=p47PwMkNtlPK(h+O|rj4"
    b"n5J`riBakP{MOYEpt2gaj@S^t7pG!c-E7eJ)EUOYJ=;8MnIhPv^$^rWx14NGjE%o+8Or1MTP#(<>XEA;UIpsB1(jwRI3R)cJmZ47"
    b"m;vVs)HSQ;xKbjj7o8+ox4w_fo1oHQHX5zhYQ*P7=vWwPv_IrjB!aOIT()--(w(&We=BDCs^SX}U7SG~-vEiPO>4KEaw@>z<OBA%"
    b"(8rpFf3VEmSlym^f^gEZ=KW10rzV+`d3J1{RGdI>W@?x#F(apMC9X%5Q-;B}Y~T>7V34_-@SLP)U=PN@;3NFS_edtlq&}E85lekK"
    b"ks4O{UMbxEoYhz(D&B=*`@Zb}R|~fGUCQXMa}gmmd|CuP4Sc#>rrHRdt6`xBRinZaDfoztRl?R(+yC9JWVDb5E~}yo?lp&KQos%&"
    b"2FbrWH#`s?0QS^FZGI;7T1<ICGSvUJrok3=j>p)?tm^gkv+9u8y9m~YrLqfCCS52Pe*^F+%N)nMN6wKX=_X;RBv_(P)aW_{3Y?9s"
    b"Dgr6Lm+dn5U%P%*gkis-#eJzwYCC$$q7@Bch0<zzqM5&gS92%C3U*5-djBOSrlDJNbtE3wY9or$9Mv=Rc`W5ZS*WHls#cO@3GSoT"
    b"4BIX0)y%xQYas!>>6l!T_h1N9a_l$*VB=k=*l<u9gvCMx0CO0|3PlutIZ4Nc+}|#)hi)Al;^~u)xzmyqF}UKEjZQBy{4*y&)3Fwg"
    b"*@?x|pxZc-#W6VY8IWix(Y;=qLF8Kz5O#{e27`^=Rd8?uu5l}Jya%#gdmGU>5FaCdV~;JcCp;1+H)H4KQ=4057x=$)PL9%YmZ7W9"
    b"d*_H7xCPAgH1d{3ez6MfabdMBeawd-3q!!b7$P1J8ZqthUO99nQx14NOBkI9Td`YBEy7<m`4v(V>#3ZfJ}3N9Iew`k?Tzirf?C5o"
    b"L#8@zY)qaYqN1C6yUG%gh9~Hlc1#qrnN_UL;1QaE46vqq<IjPq#l8lM{*fNQn_T!V67raD{u{Y7x#5J8OQng-Q{N7(M=Rd~r#oE8"
    b"NK&GB-6U>iI_;p~lfZfZ&2lq(5IJrgMjSyiJg(RR5zOeH(#(E7b{~2rk_iZd7{q$uyRYzEu_dhh`bKSJ1a{3s78x{IZrS1=X|-;8"
    b"$h#9@Y3=U4WEK?%HX=|a>yVsU3u(s}(3u&J>^?vgq{x0Fq9F|i?i*xb6OXI@ZIS7*vBW9jTmaG;k}3Td*~+<fUNn2kfFQQKFo+}h"
    b"P-Ra9S7-TD_I+g%rlJd(H%VSEqfpV{A0ZV(>F<?j+^ICxzzU@%{0P;U8NXZUZK7S;)sF+Li&f(el{enn2`niXB^J8?{-=E+yNf(F"
    b"JRyWJ)#(R4z*8%H_~E->3As(s?P$NnQ2l7)A>fa`IR*38P@G246?J=>_d9laz_Jg?i_s`)4^YuoSczLSAEXoiL+T~^z=Hre<?5To"
    b"XJq)<!Bj(9-uso3{Km=|1zYaBB%?AD&R8~)_8rPuU2`Co)RkBq2P70;@I+KRgm*yV>;eqy)FqSSsXkr;4vYAcM(~Qj>3Yj3lFg(>"
    b"#TSffA8Pa;$Qxp6b1sX^=IwE@gUMf)Cd>@hs=iBDHXG&<?!?GS#Xp2qtgue^rh%<YHUf=~t8bXq^e>l(nsCi1gK<B|>zjl!Bz!Na"
    b"n{=m}XEe79juo`GNRdh?vKm3~RoCHT8_W;~v4p9PZnq=fwTmuLf>WnV(U@M!88DqTKc?M{hZ3nFoH^FKkMjn54<}0b_V!(xnF*7a"
    b"-{`HgSwiyV{RnVXeKEiUrt%|3h8bWS3fb8j#6y{TESBCaqw3|&0@F5`3zBhzQQ{j3Gpxb>_I9niXR<hjS#lvg8|4IjHl;Za8xB0e"
    b"WWx-!g>muANb0PA3BkTQcs&>SL4>(c=-191aBpQ4(jAQ3Q1g32s0NLO*mg-rT@FK|C|~~wlS^7g0p8*+CwU3_8ok8I7=;pg3HZ@|"
    b"B_G_qhWGRjv{DQ&#X$rxw{g&b{Pq{@3yUl$bCc$BDRujI%Lh<#f)<Njy*}3kSVq!@Yzp`0L~WBX(a3lFHI3d15-WZ2uB>@OOPc3f"
    b"|9YY`pIFxXvkijen6F@n@Gnc^*hNF=0|8m_*w>mw)2|A0xi`2J6;R3T>}OaSR!WCH?z{6!>E3s5GKEjOmu7A<v!QX%gf%Q#6uz3_"
    b"3eZ;8oSm@(dU8<{`he_~aq$TTDEL&A*#+>TNi)p`@q-)=FMSXC$2&aY=LvD4v^(0wYzLpTAdow$P9o$eXKK>hQ~8a8)qTX_W^OoA"
    b"%sj$`!xfKRo*8H*;}hU!5Jml%_0QUaLFi5V3@oH$?{g6+j((<60dfc)AS5+8<#4AR8L)f{st}#aH-d^FQUz6@QPUqArH;qx5>s%}"
    b"8j7sFw%NVP8f80GXbZ6y-}mMr*jybBxaF~uDN33=K^A>r=zvVy9+i9s#pN5(=Nf6V;AkuB0BL!)aP2@9O6qnInM7)<#3snH`Z0`f"
    b"XowCC?JV%52M-Y5fd_&J*)A7D4@d3WGwf7zZA{6W>K&DgDEq>oQalEaHr$wTLe0GK!e*1nLLB1ht&QGOyzBDCFOgx(7^n!zeZyS!"
    b"baytjue<Ym*F_VK|J4izU$}K|x(&TPsUOYIw%>YMq^roy;pz&(envxrOr4{QM;>^iitrm{`@yNr?%57h=Rzp<-zlVZTpnfkF->M4"
    b"Mr8U1ajtoTR7(Ne0TyU56k?U{_tsAH?&t*xWS2cJ*}$-`ex3g?+dK9$77|~PerbzR>A}x8Vp4k9C8MQI?-<(EQYy$x)~mK+Y2N-#"
    b"c#jP9R<Zh^B*mu;Ie$AyyQL(3jB<fg%TJh&C-DJ5%^mG<zvn+OnaFVAp5aMt@1$@tTlZQ-h8iaJYD$mMkkPh`NEi(S`G~Po4u<L#"
    b"(8gVs$o5Xqyux(#;%IvgizkG5ZiP_uga}vl9c*eVc!Y;{B}XnR1>O~|-&u61bV*gnnqsIIz162*L{o2EUhMf5G^s^#gR^DdjExVf"
    b"uP`Ld`yM2INf;R4tfn`)oIj#;FhTm)(bW9KzWS{+AW*XT_Z=#Iken@SxiAet8&BdjdjGd}WY)+QGyjjz1G7w33PE44&&V!+a@U>A"
    b"K}u;6L4%NMm1RRw`7z^kk2v+Uhgvc44u%-N&4|og0Dqu%SO@EfnV;?>1b6o!=6BIuSlxbTgW4uH<<O(o2#=THko;Oi?X__FB4p<q"
    b"zRw_&hSrZ)=4$AbEM;j60nWTWpUFSI0b(|S&s%058!9QrFl}K{v$n!n1!SK=0?|LX^6k-b)RxkL!Z3aMM)AcBTnL&1PQNMtV7D3{"
    b"m{iExw7-ECMI=BApV;DCu=$)LWWI@0*+WDXy1V@=4V<x~Nm=MFQ(%C~rk8%?plPw~fsY#li>kCQYk2*1h1pzy0nr4PK4wYg8PT^e"
    b"{$a=&#^lM6((S`FrS*&hCP_w<LTl5m34)G5*--PMdj&cG>w2iX*z*OYY@P8G`)aw5x<zT4vGZ4^X7}l+&&&IcGyBM=d`TWuHN8|L"
    b"kir%o+Maie3MB%jUy3e`zyINHo~pPxQ^Cx{-#%<8<XjVCc7Ne_I}=3Xk0b~Z7+z;MS=&IL)g1hmzBm4GN^M*A_hFPRr^7mrV8fc5"
    b"z<WAN)To=RtQYmWF`9gXXq5K^n?@=4C8I=BudBmLi3>mW<zIvDaomV*IqWgyvs#cc?yo076mnSv%8WR#jx&7R!QdCurP5Oi7@8WD"
    b"Ybm@mey&ww>plrP>BpQmJ0Q-_@eo0@zc5@1#z|VO{I2|6>Kk9A&Mh`D%qY>C_}LFa0GHH*KU;Y}Vp7ac4rh6!;e6?OwjL<0l)R`$"
    b"18vyUA-D<!Sn*c#>hG(MGROpjP-5VBjmz~|RUig49>Rgv*9R|+z7aB9A%Z&C+0MZt@sjBOOk-;dE#W!%reM@{H)p02#02=99nw)!"
    b"jY0%r_-WLZEqJ{#_mwzfR-bE|rcwNXC`bA$6*54k3EGh_UBw$t&2_ghz3Typ^jD!HFtAOB^BAFZ!IH2A5~vN_%!$jY^k>cGwT`nu"
    b"zh1i(flS@`8{luvfljHDPf|OH@{4Q$Or)C0{2*jO1_Dx2ciK#bJ#L$oPy6>8h-76M$n&-r^N_ur)PIRIi+i2;$Q+bOzdFWakWZ6J"
    b"%JpMk+;Z)sDpA)C;G5hZmLLJHfSE2E{XZKlQGSgv|2-^CJ4c%GDY<y%^}O_Yj#3k6<hQS8F|-z;41fe+OZ70Z?x7~;n9_z^K&fh1"
    b"lzs4MfA&$lR$n@E#LWM0KUmej+hsscXO%dnXsPAxnPA|fff(dAEPm>VB{7l?2^o`7WNz?g0fYG?cu($O<L0Ga^6$_axz><1DImSQ"
    b"grK7H7)Y9#h5brPM_cm-K4m1Mcu3^i(2IexHq{cBe%4twSZ#J0>(UlL{VILydHymol4EF1`u;G&_p<8pVdj?Nc*E9gmwas>sd$Ge"
    b"YG*BeX_AxIS;gG49JvN}fydVJ*{_C@S#1qO6sF0FapV*=z^W0Gxa2KSDbw+R>I^_yjlho75e4n7dl!39R~iJ)FSV@W!!Ke_Q_^b;"
    b"oX5tX6DlJq*tD*b@aYR+%Ss^LOWsRFY)#LH<T__=7i!vWRqnvZlLVuF;S<+6sjT3Ro;WcGlVu<_HdAl*V*r8dRU;F_p?mnQXUaLV"
    b">$jzm71zNs)6?1AV8^SsVYC7~<?i5?py&MB+U-mIUQ&(mpecCS$vxW3R>>;;t)XahN;7S=5=t;}(IfMpYB{cb*w9$tEz=sOGC+bz"
    b"O3$B!dHG!Fuf+E4yUN4?F05P1dS7ztkdc0*ONF!FvP7jYT|?#K!)=|S=U!${>#E&Y=o&X{s2B0FVrdTV2%1IT04GNhys(H#;B%3M"
    b"m2R&au4CAuO(O8Gvl=$5*-h1_Z&Vh!ldA*-*w58^8ok4&brlcRYn~qX0lvMyxmMzrJCFhuz*_4b11Kd5UMobRgTAnbmL)IG^o4hs"
    b"tUUN0EdQ&rz+hEw&lb*{-yX+7)nc^wWx;bx%0xdtUtwfcVz!R<>)(_r{Abg218BVj4sOVtELJ~?rJ2RaVvH=pPY;41Cw&tiv~st7"
    b"0*KikmS0IFG2ki?eFjEfA;^Tx#g0{RPhy78P>brjDBeozYbP5QtHSChKdaF1SCl${)=Oes%`zmOSW@I7)2~lTXRCtw{oNYrMHO3V"
    b"w2<w1VY<liD5UYH^A@rNzfi*U{twk8U)f5vcM|?54caRcGL!xDXKo(er4~x*J62|dXj^jU5qZYkqPE<+b>VslUCyOm0+_UsUDQnE"
    b"i6*xCLWB0_WubnEEOq28nKkQqu5KQ8urs$N9Z<|3DLd67-$+1pgPY(J?4wGA@#0-9YA-26pEt77(0AgC3a2OJol2ZpoY-q66e^d#"
    b"%>tX#k+zK=rMzC7@uCZJOh;lP<dCUamW7|V!dX?eVDCdMVu^m?)cuxzcURQMxS|hHy+{u4%T9bzTb=OgV4!0Nq3>p0`h`)1d<l&~"
    b"+cwA;=qp|D%UA%~qAx2a^D@gitk=-V6phKFPQ^O|$`A`D=keY64sWkTXK2Z_25Z_LkL!s%^_6(=;U-Lh1<CLHF6Q5F(zkPM;Y?dr"
    b"k5IgRIg%OJC&a=@*@b<~fn3F^;aL7JUJrH185ecPT{~4mexqXQfvD_nH>tfgN-F=TmRH9hCM-J&b1A#)ChWLL*i~UVn<Vx&e71Lo"
    b"sf2pLYcu0qSG)hS@CFFXf~eotQo7V_*RKm1sIgEQ1%YcoG`Hh3C-w+C>dCG*-Kt!J%|~1UEOQV~u0>{CgkKG!lD8DJC+V#IE)bI6"
    b"P5eo6*(g|gRfDPn9i2q$1(ITpBXriUD-fo-rJ_5(HYMr!Qj=z*i;iu^T3U``9+21UMjoe*ds}`-0c}xxi?-~CjCA02HcI7hWbSrK"
    b"jakWSFD_3GS|9M8E7)h7g4P81v^O?^rw;0g6I$TK+w`1NBzK7aa%`&pU<a;08b7}-VO^IDIy$M3=T#qE<g%GCez8%WfpVcmW<Wd1"
    b"QMowPi>Y`khG{aU7|q;HsZaf~;9oOQ?klR|H^RnqfCb(GjZ-z?ALizdP8^4X^dWLm$nr^*(wVZ~o2P|(XUL-R@`KQhd_PlXq4(!N"
    b"%LN%%hk$Sg$e-P`4pP5`l*2;|;t7z;BQe1c2H^-V7B<jkL-PAcY}Q$||HfxGBWx2QBsku+pC2mp0Z=zrugYnzgp(ba<K*vMCJ#BB"
    b">limmb)xEGK}iT6w|e<?wOrUM2mOoXZ6YqZd2^IWh?Kv8DKH=ZND5<KU{Z~TRRZa@%Z?)+jKw1K{%PE_RI&*Q5R3f-+VSfH@c;Hf"
    b"##LDcf#WQO9%z1mR?`#@^bUjUkvW$f11n{LKPsd01uOCKDec<IuzmL#mzHln#Nq%er;;zdkcA7gmPTtCU62%whCzM>-pE#BAuJjL"
    b"A6e*RS77&o(lm|gU<#&ZqItTUX8~;h@J|tR&Gv=R(b(V!JL|>0nHKkN8CKk`#V;Q{++Tj%S8`(qV)H*@nOI!&Xk<cz8}ES?e&z6)"
    b"yk=Gi`j}j3X@P~I&OhZAOnbje6K~HQpBUBus1UB;&UpreC4<~aq=uamECPFBM!8N)q3=-gNgL@{-04C!xG>ro0DcrGBIn`^pZ5?+"
    b"HmQn8>@LJ`$hu%&cwT)zMAFu$?sf_~@EwX_g_Yw#!a;I3qNZ<<Cf!xif3<l_`}z)f<V#ND0}LuHEr8dK0|<q2#cJBF;Iy{oGdra2"
    b"V>oL+vY_A9O^K&iC0^To6J5~64A`>Q0y#_hvJ~xfaJEXhJGFM?zYFjsIOqawZK9APj1iU7yRNCjKB78k%8(^mHo}~G&F65h%!5q#"
    b"L`G<@J!Jc@#$NTDWH&_l+;Psmuk||Rof_Yy9Wb(zpN8H#!z@^kL?&Yuap~M4aQ=a^(P1@=y7MUFB7ehJo4)RvP!@_@)+qVool3%N"
    b"OG1HZ1!D5+JTb9yqcjiV-(1BT#nNqAHf+>MSil-0??z5Y7xuwyzh*bD@iWO7H7K!?Mp09cgYqu+kG!;6B%w-Un!I!2(+>)vwXQjG"
    b"DZU#6pifM^(NPR~tmY%G1Sv6OP|>F4$RcT<_l<e!ZF@1z^eSD`yNWA8Yo7&^iCv!TR06vLu*WVnIdxZJlJSV=%IPBeYuc6-k<I3S"
    b"L)4*81NYkCTq@7Y&(#<KrG5f6Cb|8pEjX=X^6jtlMm#qkIfalzR1E$boxBK&!(k1tx7i>Eql_#+ql6r%bU)`br6p%aHuh?}h7+f<"
    b"oI$U~-$F;s#9uC%>4h8`OUS-2d%Lz-2v^KI<2nM*z;cC$8Pirs4{Qb}$%iglVzT*R?mv<DTp&wYdtxE`icvdQ7QmmD^m%l=dq&je"
    b"dt(242Q=bHMU6X74{PN$sngfe1D1bnNALu-`X3jeOp!>3ZEvV_m@yHLGw|35eA?NU%1{Mme#nabW7##q-s6=mTqHpas4@1^)r|2S"
    b"VslM}?xkdvMevUvI)A)Pui{o7f?<~M@#)J`LD%fOTX`e$grq-#RKE0;VZI`_NxBjzYR|ZI7I(I(zH%-k_@2*`kzS;N;-O2@XvY0g"
    b";7Z5Ec<(m>BYPz>*++z$P0ZOwq@Wz$VLqE%EGO@T!db{h%rG?lOsxMhXR}DK?bQJ<kiqV#wPqIJpU>+-ubF-UguMwsjd%0Hz!CWP"
    b"EPm(&OR-O1qHdt5#4cahb*(>vMS|;>%?IIi#&7_-8*5@T%Qh+IMkJE0Vh2S2QL>C-Pz$c?;>G79s*FfbMCc!BL|L>*$Um1M()z^y"
    b"<qa#pcp>dpFfMI;&~+WBnx7`(_=cw0ejtRsfzx?sxmxVh<$h+oE#lL>#n!tie}hx__TzDykwxs--|(FdUKL?ksrn@Fq8uV|wXuaM"
    b"-C4x)%Z`~P4b;#%dXnOqQ+2V1>a`@cW;R=Hg~k{wg{3WOuwdVFCVc|L;+eVK*qOp2Qoqc@ASnBD5iQrxtsj*)Kg$*s#+(82K6L_M"
    b"9sk|a#6>7!xT|6^=B4wPCzRxkJJ9^}>Qhmxl#jQ&HgDVeGuz-cY<2}25V?H$Lm}Oov*RA3Ky*CpOAE&n3fnws!xjY9Xg+9$Ah9bo"
    b"0D(D|x-fY>@%#D4zr1VjwJk-(8E!3wym>F)(Xrf`5LxqaUK3%t4w}1-dFde!QE=QA!Ws?#2iUQz9?WVGaNR~vI(Do5%Ur5xc4@!e"
    b"7;(h^d1#&#jV~orn&dE^F6c6H3{3m(tDou?oZ*KR1)f9wVOc596`js{Tw<yWdIWQwd#+i_QjtWyoX3RhVT`YKFl)6CV)i3|33w>("
    b"2z&@TVNL8#mse2jgbQ7@>XLaDu_h1}3){!fo^n^_?1bsVXBJeGjx}ox$RCqLP^zb2zUskF`Kq)fo&AldGT7=TVG};6do;r?Z3)y<"
    b"Eh2HH82yzI)r%|*FVF{SAudab)o<OL-12|vy^H_Ju<Iq2-G+u%Basi=q0kyaInzhli0cNrQ;JAL=}uaomP-<gblm}R_Zd=mMc^y>"
    b"_)5KQ3>tOkwOZJC49VJPWp|Woi1Yv3!2Fd7q`|2d&cYnA1Wkg8bBl&d;vd=%sBwgm78r$ClO}m`DCYW%6i5ByY^ALTLUc@`-Q+>&"
    b"WiNaW8*{o|al0jL8$|d<wPy2#PH~#SWZ<Rem?cwMwtQYOS5$BTi+bApW#-)(c!N{=e;}U@U3fr6;nI7roK$-xWXfn2Vnc>84h$ha"
    b"cd#h~zebl}d7S*C(ItiTh-w3B0g4zU*-%b3p`v)>L4}T&CW5GTOC2OiP&7b#0YPM9&fgQ-fyuc!34@K#AD<e{hZbo2Arbp^qQ)cL"
    b"SnlW$6ACDI?jlA1i{YTBGp4l|Trx4S@7xUY@h)AQ=$(Kl(z)WCvkigKh;zcTB=o>hh&2;$W^l6juNWs=&`ZC(L6WKcOA20V7%u83"
    b"vq7VqXk_+%)JMl(_A^GbIe)Kz<#zQ-H-trVa1A<JJYC-5Uw)O+cDj34nLO-XF;#6o{08tlD=^V~(42C*Fr=1qGm@q4?MJn$8kAuz"
    b"^xqh@@fgxXzo=-tH4M~nxW4+We?Sl<DTtW>F8>76TvXYmF}~7sbXa;IUMyat>6JgLHEcYRz`zL+As`1rf@qa|>_5e*ErtTD;-2WI"
    b"Nu!qE#@~Tog!Gc%_Q0u|I7`X7eqKU;KVHUfe!X4d^@3Bv7uOs$I-{k$*yN>ii1bS$=R6RcMX23Qk?2Z!f>VRr6h$f2c&_}KX*(4j"
    b"s$-rHDCAR$$41H7v7V&z%joJg;B<~>h_kr6$17%vxnDP46kX)`+cJYpfz9%ub!)ic6TT8sAG4l(3NgCIaYtVp(Y^A4a&^eJC~JZy"
    b"iYRv@UtwaTsf>kXj@hZparn-I^-!~iY$gnTrJ}Dv(XN3bw*g9phX|jY%-*oLRM=t&3G?q-vq9jW^=c!gbG9={yOmPAmCaCZu_-LA"
    b")v%6M?Dz}7vx9lYyKF>qYGqg{2qx@`F(0%GZ|-6mvTKl8-Eqb<;6Mn{+a4v!VLY+c4e#5}i(jUZVdGT{5H<N!cD>|l!e4Fmw#3Vf"
    b"OQNVT+=?ezQMltcS50y0(AExbBNTyn4h34|V=A!^hC)t*tZB=i@f*ipClrU)&GnrIbRTQFysL`!4CGX|4uszmp^=$}(pn%^AQhX<"
    b"sf?yUB5Jjn-Rn<?-BJDWlOl$p99@V%!1aMIm;0TsuHDAqeiqE|r>&1#6rkuCe2lBfQ1CzEQ7maAeS^VSRYqT>Ns=^dWyWHUYQVjc"
    b"4F@zP2cT+Um|~{|jCtY7PuAq~h>Cc@q;Kh%j0B*ACN;9*DI)5=BkEQo3E=lx0(^w$$v5Y9JY#-N;4_I68DAgwRzuun$lVI^e2W%G"
    b"3CyLPU;t7V^cgWajbra#J@aIQ<26#2xuiNcon#rIK>7f+Rhc(JlNI`5kSds|sB9UPVG0<pfjI8kw#NI0j{OZOko(*ai)crm@>q|T"
    b"i%e?2Vujj4>cdSX<@vw3Pv+EL;Vm^WB`@J2a#~%vXa&hgRnmcQ`j=ZTI&S9jvf9p9D}6&!&Lcs|ZD4QEooaV&!K%y&NnUmsiH%@6"
    b"F_)svY_(wQZZ)Jy6!c4^rL*8663@%Z-R9c><{H)z0SjAK75#}}3>oamG>wRcMrqg{LFnsq%j{qCW5c8Kad!2aM72k>HBy2Hqc7zS"
    b"a;YPY3?`I=?F6+8=q6hQe6gg2GlssLK@fdPqS;m&b%EL53+E@yrO|~p%6WE_e(EP{ANS3JGZWtxbJJJp?JJ(fqCe(mb9>ps+k?*o"
    b"Zb{RvMr`F~uB~8wQ8$vFqII?NR9%QF(m7IQk_~`p^kkyMF0Z3q2>?XuPD%VA)0jp*xS)PLz)VIxOJAONWLd1m823STlb-7C?dPS~"
    b"mk#LJNksdWvqdbaK0U3A`%2GoNAK|ze%rNzs%hW#rp%e!ulPt9XoYfU@UoTs$@W6QGN=!H?{uSw{*#&R%MSH;wQlI`m)DE^*$-Vj"
    b"ta>mP+<1#;8}45+O?!BvHhXviY-0em9nvs5WzP}Z>6~ijSL@zj19qkqEc`cWx3l9tZkua`6ro%}ARLDlNy;s57#K2mF-B#1*vdr{"
    b"p1>VZ);>gqZ2Pb<tJJd#!Zk;xM7{{}?!4hpvj4P0)Y=Z8EqV#QzRj2&_nP7rYB^#Jf&Oug|7a8Ec+`*L_oMLdLTG5fadSzRdL|>A"
    b"P~sZy?!zyzgGNl#M}6=P?UaXU{R!0Dx&-r~T4H9(*0dP}MMf9R`ZBi#`LYMFpq`M`pgSM=2A+_exjr}(Ic$2rj+sv&mIUw?4TV~c"
    b"T33Nsw(oH1PpAmY{r5D%)N9$t+-Wrjnc6$bZE*{bSj`@1uPEOuevn82e2#TplRM$#W`Pv9uO6e;%Ow9YcCJVw{kM$*Kwo}oJWOG`"
    b"{QtB7j%%G~6@~d*VhNJ`!P4G!5FAT8yM-A#V^vX*#UWM-Wqi)y;(Q+E5ZjjUXL$d4eHaMub!$_eRUcGkOBDimbjx6YSK(e=MCGOS"
    b"2@0OJt^ZXn?gT-^_eVw-%{Zs`jhO3Pekqyu3{B`?bD5CPuwcF8g=4l2Y0hAmKtEUZ)i9_@j3+}~??eVAmW;mk{L0yqVpjwrCvxhv"
    b")VXSWCI*cT5$DF$+F+?}-&}2a5y!nC^;kaH2q&|Y1vBs3J#$l#iere6i)?4}M4KHS0JByC6}JAOJQ$6@H?uV%YBP8{3rue9PfCAf"
    b"BTx=b!>0FjbSd^R7dhafzNVc!HrDT9%MMuWE8<S~Vx4gJ5`APnIj@bW7Jd;k<NP2-BY>}GUZK@wD|6x&DrCs&r7Akmy)0i^jqgfU"
    b"&@{-WCu2n+fJaPlNb`=lCEkQFzLv=QB$5s@5jQGRL>9UqkuGdlVa@;)b=4y$<9EmM<k8Us74#eSuJAcp!;S}}0#&Uv=_D&wl-3fO"
    b"bKAx*M6GnBIdYH1nB-q3WhjtQT>w?ii;dvKrq&BfUY$s`Uxgs$=t)2<Yb!CmNq%{s&~ou5ALezeBX<u?M@Lc!^5QFz2Dwe7B%PpO"
    b"W<F=9<&=;MJ`WV%4lYY)5_A$Jhu?tPqk2irI;BIYClQ_u{qyC8f$#t+MzanR@ViIB^S`-}ntzkq`9|c{#uj7p^UW*$U|5YNj$-Id"
    b"BB4G7AX7geFW!?r<5pX@aut!dR9WfG6uwSyr3W#*dHt;SM!g?oC12f`EY}h?(B9|QURYa|5|Tx-#@)Icfi+N3red)l2gE25Fi-uz"
    b"W}q5vqq49n3=MtLbhs@EMimBS$}8@vr8STVx9kAVIcZGqMgL678J~Iy+*6%Ir}6(`ogj*Qlo`tm&h~+e_gW@7tZR5BnRCPtLfya*"
    b"%Vd*pW~zN0$cTVI>#pq%)wp4V`}_QOan1&U|9{xLW)9}X^k#!sc1JK2lq@hNCRS=xE8!HQ&XHk0piA`?@N0HbAM*<Sj(Sb_Oi_PL"
    b"qEYcqjs&K`t1ALMFG1|?!A7?c!l1>3kpf&bC3=Hd3t>Qv1)B6rj@wK)jYLnrXXmeymAtKqM88`+1+pu0sl;YXyPf=N>1>$(7l}i8"
    b"=SJV1lBs8xduKDx+^{@!&6Rb)`D>=#06t?xziqjo_OroiyS7>BBh1GyY!bK3lhZ(8&URC!x>QwA;!Jd)ZRd{*=Au9icKx-{J)Sg9"
    b"4rT6^{UkMq^LFj`yMQIV9WeIPLK6`-Yd)%idkn{5g-eyEdSS@|lG0~<)nlt|=;OS|W}#;Y{ix^!O0wkvN{{{vVIX_$P`7i?87Pvi"
    b"TlI&%+)WSELp@B(pn0aLxQEp2NP^qE0kqp0<E$#Sbg9{zFX<Xh|9sYlb)|>@Pr3;P+61vVv$!B$RTt`>DthnZ5Cf${z4u1CPWIAn"
    b"YS`*NSFM4a{li-0v!Yp>og+KWUm4@;=)KSypT-?6M+-iGwcIXP{#0*3%edEX^PCaY-w1*W4+x>g1|K3lmFSCnmTg(3tZ4f+5TJ{p"
    b"swg+t0crwMwf>GovfwL!X8Vct+_sse)(swnpQM8&Vd4{mS@fjA^8T<C{mv?HsZTrKIolU=QfZWe)efu9`L_oHQeiAI9jiT=o3x({"
    b"H(d|t;-<cb6!9xMn(;dV-9-#%fDW`xaHPM~Qd%2`({Ui6&xp4WtS2xa{RfMNV;o}hDQm;e21>j5WbuEL!x4vGT0gvV4%j8<WGJ4R"
    b"#%0^?*#i#V!MN~|u7DG(<i<YE_p3$6w5^w+dOxSfItw1~^`y`^`}tX6JOE%Ift1mg*`NzG{2tU8so}xG>gyDyaK47cIOydcCu{<k"
    b"FJd9+-bX(`>CBO=*Mo;#OHY@d&}2)(^Gdl8{knC2o|?*5Pg8UDFR)9h<nFy(=dYm#gbN4vZ%8N7vD9VH>rOoEYcHnaiL~1Luw@|0"
    b"wTV2<F;H#AextZlvEvNby@JOCvfMgy;x}YE-ijSE=$3mah(K?g&BnN{9aFipqO-J7;T!xlxFN0R%u1?WEiwv&wY^2HKZB2jcmtO0"
    b"2b>gX8KL8Xj>$nR5&-z9=?gf7e+ZJ}Q|_^~gD6LF0PrI0mjKcB5j?>7gd#INjZeC#f)ROhKE`I#)_M$iZcv^AP@)UTMBO%72cN@5"
    b"JX$5*W+`gtTH{j!|H%!2d4w`rjCE8ug6dmbK9j}&B0={XOVNp_V1C6%CB-ehEf0_QX;4mOxyAKsSNLcQ3L~O-Q-I0)_j3~HOT50L"
    b"3aRNgWfqID6Wmbp#0m{%ivDp4&1W^RhZqoscL*AwV*-Sc%Z)6|Hcj}ZB&vi`DekE(Eq)Q*B(~1cX{#D$=fc28G@FWR5094}%nQED"
    b"ZSMdbG~r-m*=YPmC^xoQ^yY)^ft}|RsR-1lBy>lc%rAoW4vK+uN<CD;z=t8^olAb_rprqCAJ2NG$e|U+3*8l5(mT9yetShve2xZ}"
    b"-xSH9N;A~047p0T6|ZHUDg-_~Ya1X@7{4nUqNJSyc34`0@IOWn8Ll4r+;qoEAfQlMCaE;{=9{I>;Ac|U|KC^a9#`-<T*$#-J6P)n"
    b"wcl)@#@P2W^HjO@lxMdSw<0-@C;?h|DWrxQLa%0eXH{EZfZm8})!BB_2FPpsfC?VGE<H4&67|#vQmZ&9U2%6chn3}ojb%lwxqRl5"
    b"0WQn)MfYXGn&jSR#uRaBC>@?M^j7!)264Mf+;Ww60jWA?v%oRAVG<^}5;-%nH{$elMduje?WSfVLF}Fw>*_9v$~r6HP&`|{Bb`$B"
    b"JnrbOnbM|R@*OM>7H<cVHdqhSUOXOxK1YEWyM|$MzZpE%q@&F#y&MLVw=-pWSZu%D`Nif?jNv}D6Sl29;~8?-H*3YzL)!OoZ1Xj8"
    b"oE~sZ$N}Okkusg`b8{F(VX2w~$B8n+gwY71h=h5CPQu~kU@MV2*nXX_-XXx`N}wdFjPT6V-ceCxU<{{q!t}`yRm<yTbUcsWyE*`I"
    b"+qC7f^T2OEwI)xJVPN@}NJ2<hjU@yK#wnJgAm<W?iPw?r5&z)JS&@&);G97?!$UiNW0%NzUuB*EB~P`F$86ZqMvlsxmeK&T0#WZh"
    b"Y;%>3<B&&(!RSaKobY)15e6yyqg$dBeKMsp{F;pp{D<R^Q2GXqQ8k4WKd#Ze)4eB-7>iQ$8k0;Qpjv5pQ=RJ3*(6h*uyHl}Y-|qE"
    b"BIsdO{Uyl$50F$di7kMJe_&~8ft5)UJ!#;G*n+XZ$9Wb<o`P=TDsaBKrg=fEl>^ovkUs|obo?QDK_U@><|N>C)LdO(Na(@+4rpdg"
    b"Nzd~Xx=*;KJ%(vA%iP6wy}(*t)jDosEOT-4ng0_c9MYz$oKH^*MURz~%}^z#+uXkCdBK~1@qu~(ljQk;*v5W_!HbNG5Di|p+yc3H"
    b"xDQ}K6PB*}+wZWG#T63Q_R@XGrPN5;Fe<z;or~b?QgyN|2cVECqxhaiNRnd14OBw9oMD6i&oukm0DKf*+_x`Q+u1AyM<q_+%MFXZ"
    b"Be2(?H3Y*9C5Gv_p~Qsy5vQy1Z+Rcg5WcyDCvPuIN}|=M?#;v~dr#TT<pj><eM&Ya{WQixsUHi8Y30BXRCKV{TKS2aS;wCU$jwND"
    b"&VDH7J81aP_u?b2=nn_cjEOC0`~GB$yeN3WUqUr|B4eofI-szS4TE-yUOkU)$T;XA>Y!_Pvo?1_?_0i<SslGb>N)B-+?B}CSKe+>"
    b"Qk?PzKBBq(h)WpK>U*~~M$f>%b~Ta*4k{I@+jPF9Rcl-vFc|7iyjj%+VpVkFl<$1Pj3=_9b?!}ca|l4A*<l#@WE!AS!BV?;RGM=f"
    b"`ZBTh;U3&6`Rd-sCQQS&`Vg-PrA#`4%z<md8yZZz*Q3FIu|-gYI(L@!M*wjfaWRO-`7kn76uvD_s58UY0Iy_44*@vt@3%NHmq<D;"
    b"4ut+^<MY`Dz$N>6juApo_JBz{lYxwBL>m*wC><1HtqwkTpk&g9J;0{%?$dZi1cu>Vv7He_xLbV=LqG<xM&#D}rz7nvrmv0%Nt4l^"
    b"2xI`apG$OnB-9R)KSzZ~Cdpy_IqoK_1R~`H8bx^dd<**8Q@VAE={fo<<g!LSL<gXY#U%zKv-49dVWd31epB$+%fJ6aC|F9$O_+pA"
    b"7hPoSYX0j@xgi{CQd-=ph{fYkHVN*YSOe~43FT!_oRc*^m0FBQeM4x+@r=w}ys{VjO{9aMk5^hj7Eb6N+Bq066-<!q(tl#3Ydh4k"
    b"8{1}qwwr$ls=LC#FTs6nRg;!1cCz^2l(^&J0m@5dj`+@u3DHd*3tN#Y?c1V$hRw(GMf>4GSI;E)?+wFPNrkhWITsUHwn6Q4NrrWB"
    b"CueA`6XQ>g29IMP6SQGKS=)&Nr0~gK@BBxMOn^$Bn*$cl`n^3`9NhQw2aS3pfZ1@)HynOaiDUxy*F=Bw6W;jFTqGC0Y6CM1^ZmA0"
    b"zHo(cmZi6%O}s~d5)(FJmr`$6yh7!5{C$1--%5H+rb>IT0g`31TGF(uWP3)Xd$#M)54W-M_X7nl{5f_P>Kz>98g_c4`*fP1r-L`|"
    b"H--2WA1Qc62oT<~M372()+deG>TRdgnR1UWs~)@8Ck8d0g5v&J)}@=V_9FIXHSTC=7+{2!ci@TDv23@Kl|oJU>$=`i>=}G)!Koda"
    b"*hfu9z}*eL!gsRD>U}6H3h!Zs@2I`qA<xKeB!KVjdzBlrA`L0Eb*)01?|{Av&HQ@Sn*jsNE4}wd6dZ04Q9QGX<5bX72uadv8zMXF"
    b"qwN<DFWa)___C4WBk^F|<56g<Z*Bz)?;$!m;%W`A>1_U+oB=p#A#BbM+}+hKP*HFsa?5}oSCCA+H>}OQMJrJM-De#2q&T_|t=9oJ"
    b"9=fYgUjEA*2|rjyGJxvJ3^&h*3+UvGl#+Hyq!6U;VI(Tw-45|RG{bRks9-n%y_4`w5Vs7H*fa{Z8U$nCOOS+Lpv<jDmaO*k`4@bt"
    b"{X#%iF(*>msPIpf&dwCNjgJGTo92`k#7J^ez$qcC%)D>)VB`zMO}i`YumvKC<0^wZT1y2(s(zKgfq&f774>Tw7F^fvfu{4fYyO~0"
    b"$1Z_`Z-;!;Mb?YY^%dKNGv|YO-_SmrPdl}X^{i6M27(G3-tY52d{4M>p))^ME;GPhLRy}CWR_|kko4-W(XnoEykC8LA-6tj0g#j@"
    b"^%RzGCXY;>8^jM}O^9jbG6>v)R$<YEFOn~ZRi=^%fayxTqe3QkaB*+Ngf&u&IP?9D-<1#Rd6N#SWk-|Hi}Ccx@a<S{P{Xqj{<$Vp"
    b"FMuBQ$GOoVm}CyhM#c)+gas7c#94`W?5sPme%Or}SD2}F7hI&s04LD&)>QS_=Rf6YprSG)IB9>50ZVD<jE@bKvb|(~!-ho^$|6Yr"
    b"<@x;jt4jz5!Fl63IXReE4YP}^we&7nPRMEEx+j&_&KtwyLlau)KbRpHR!xmho#3{Jz`0oI7b&ReJxWUeR?Zh==@}8kb(sL}SBdwp"
    b"9K6H<W3VH!8_-UPxGn`PS3l-qEM`+8Ne}IV0^xzZzTln`F4+!4Tu6H2W77{zEC4F(FrzgqiF5KzIHePqcYIieyTCe{;@zaYh`7tM"
    b"fue6;+U7x~lqL6|wD2&jZLk~Ax?~S{OHSIEZL6Lo#2%TuFSu#q+IYR=7wmb^r;OAzlx1f>?CDH9#9~uk<$iFJ)k9QTOWE`O^>k?D"
    b"d?crX@*$1#C5fVjbh)=m-1t#jU0bk<1LeYXI5PJ9`ciy&j00;5R+b}m$`LwdY;Rt4FLbmfE}@DJj}37~Vj43q(7G8Eb}yn$u=WEM"
    b"lk>`uz6058BgCnm(GvOc{?z001_UQ86OqG<@}FQy{T()8oca6<4;@{At`?G_HWkOMC6kNc7Ivs{Aidn62kj|=h;5}DlJ)uKqr#Uk"
    b"j0>fGge~M!`Fekf?j76Yq@&`Gu?ac5?LC$q6FgKe{1ak>38OWvR<A~omIOCHV5Ye)-;sV0B`_#o%LgDTwm0kC`1oIJuh%%4O<ODi"
    b"0_8v<6t7g6cb1JmN6lD8@BX2X`-$Vre{n$H2t~2W<vPkdRE8>8GOZ>9Zaj8PxJ#Dk8SWt{j2Cuveu8~=Qh(qMHv$8JG%SZ(oH}qT"
    b"Nw`F5y<d_<JNHgxD}D-r&@QZBs~(pb?P{bhWo2_zw2z0ryj!?2$OnzwX7cx<>X78;%O|2-Kbh1HG$H&c_5@ISl4gf6#fXX50Cl4s"
    b"5|bKI{HEL^FG0G(fpBJd^#K8w2<`)6%h*t16d)jqth*U9J>4LkBM4$j%!cbo9;%tGH>M&j(;%)hic_9^bw-3tsWuqN{*(D(yFis~"
    b";}v#xp>g`u02LugM-WE%AeCLhM2wUN!UC12sIwxgYx2SFhS4p#>6L-79uw_;@GTYsY2bs~QT--`{Fn(2L+NhxPE9Um9NsNFW-|>;"
    b"OHsb#dPLg<`uHHBI@9Lua$-di*>-Vtg!X7l&qoPa1%sq2BxWdvMkRAzB4wotQW~6jYwEH1kIi$x*Zi0FhoZ>2#qrcyL{psh<+o)d"
    b"hcpP>9iw_<MH8e;{dVb<DSpe1SLn`Znk2nB5AkR1Q#L0STN!Ju{==VsC+I>c0L>42$`H8@+ay9Ug)&&P76D;a-jD12f$U$P1&EQQ"
    b"mwB=(Yq1a{b#b(MFowvo5^3F#chT=a2iJJEzs5MgJ#$p5m+Aq|xKA%ShZrTDT2<*Hbfhcjsa$HL*tK65!KZiwXr^kwp@k8%04syQ"
    b"bzv&LG@X7r{<r6C9Uh=E|7_qylgKWF1!a874Z2=0{f600F=mSEeY!!*v8Xz;JNPF6|B4jql%@+)-vuc`A#6TQy{knZfofbWfcvGD"
    b"&OSCvn#MWB7zBSFw63YJ&y5w=#?Ev1nIO@VIRZukNG5^tId5RSB>tW#MAI~E{6*gRQec2XT4w`lDHB=|Jl03<_cB(7V=F3bUK2-|"
    b"0#?~(__|H}^Egs@A=NTnQ1K3s#HiESN{rK)KFBm@s+eT;50aZ95vnbXQiU`st{YsfL6AR~o7Lk(FxDEnV;AjqXX!k>hB@R3s&7CV"
    b"<4J~@%X5^pIfwu0JG6F}0->wdLv#`dIN@T%@nb-!EL1U3Rf-Z1p+V!<l)LrbXy;OsvxvMJi$g5tkS`qO77K5$9orpk^&~?YnL3IZ"
    b"Jiv+8JU=kVoo^x#HU{6zXH?K<2C{gbuHAcGwUhimz_>M0#N2|Ok?mz>Q?ZSY{ynoe8D892#jGoIS8Z`PrRAGi?ya=Vwvh-bduH?*"
    b"X$E8)_6~7nTYtaFE=m~4bKA~h-R53~NuFlP`pE#TjyQ!Oja_E+!H%r|)-P6dX7W(zkXGia*AF>K|F@{Cy>xX5C9Lk);^@t&ZSB;M"
    b"(J$pr!N3*W_V{(`L@1vM?d(1p@z}CLPl<!!p-~%~ik$=eM@rrFgFL7dN+Vsga6tv83A=Yt+4ZKs|NgUV9x74@KAh=T(O%3p_dmn0"
    b"5<A#spMlh_r6tWAkFr{wZL)2ZDgZx~$6S*ZUG(R44Wi55%dCE}gItsYhp%>7sgJ?_ckJGt_PH%Xe^Xm24qWRXD~9RA+;zYp*~W9M"
    b"5Tr&QD3&TDSJPF2c#FZ4ml{#)c%On2%B$m!aqd*wfCiQ|Exr#?KHE1`Kf`FH*9lg%Q`eoR5*U#-9KTPmTIbl@x#Bu^9pOScY=9K3"
    b"kc#bPZAQBg8ee1z7ahuIGntza^wL%GHd*E`5FeG2$|Rup6F+8a7zi;y>h(zX&^l=mP!1G3>;F}xu#l5nQypby7VF0L6HS<mtT||y"
    b"YM@_CiHPEXC{&t@p5WF8(T!ZFnlrlNX9h?5L&U3-)TRGR1~c+zX|~qj2Z?&O)zNYb8sTj-s}H;ERU}n1Id&BlaD48lS-e<58~)7&"
    b"Ta}D)0u`2N9Q@Li3_HRk)ZBU?XrIo6j{WPV{Q|^Wi}=Z7K|(hc92E~QP?4jhbV4)JPd}S#M3Ei4Y@)BmiD_`or7wzXl|<t(g9G*L"
    b"=Q86<Zu?VoQpy^nKFD~8uk2bi2_Nrx8wo+bXP5R2B<H{nOs0x;*OyLyI^OJ#7xh{I)9tWPsu{U>jXtR`Y<nBLrK~?hZc+T*rQq_y"
    b"rY9Yn+DO-O<;}sP(4ub)?t3o#bmA_`>`mZ)cwvmk8|SXW@+(!$RO9M2tMt!TkUBxaAfVBt_y*2jsg6TO=g>hrT76*(kFPszuQ6;?"
    b"w{q&6p>$Y=+h7e9o9N|!92|ah>qSlB=sy$NM-UXuCULT9(ofF!VDJ<77ly6KdD-cxtu&$HX#b<}xsF94_qK-F=ES$UCf^GO!$qo7"
    b">K#yN22^aZ{LM(Cu7XvOvh-yEx0dG^?G;A1bhc89G|-}A>1dp%DX~gpOICN46m+G`NaJ-?obq4oLQeP)iC8z4`t0QK5-f1l${NH_"
    b"r6>%P1av%Rw=~r8Ct{lSQYp#-xb|lDQg{uUikI9&5Ie58Al67b!q<BT&+-gY{bZ^Dvxa|##<k}Y)W2}zhoT{~AXT3CVkZB(Vx<PT"
    b"(U=mYTfXK+8GQux)VLq?5LrfVGbTd(h%M+ZwU?w-P3^m}h<jv^gms8meRT=iZ<!#4yKdwG+o7m#NwJW(`t%d&I=$40#JT440rOxy"
    b"D`hidSkd2Fi*VqYCn)rm+nYus{>;%T+=f|J?UxU5CT7nV&qAAw=v^;WtAC)JG5iANcpgGAmjhRrPj9^>bPTR@Y98*Wk9h&>PgSVs"
    b"9$u}M_No(0aETs2Lz)jc#L46xtC{RHGU#MJd6ayX4uX{e>{LISwK$R!ABNrU&M&DtS!X>xlEMQvxEWuV^kKt@uh#BttI)Ae9(*O>"
    b"x1+RfDzdOk?z7d5gA!hK4j}QR(t;%DWw%xv5Bq2TE%vLnR1wWt!L4?GYBPJ{MT7ot7$Tn|cHO@L*FcF}Mq#8L*AjHBS;^#&A%};r"
    b">Emo0Pu{f)JSo?3$;{Dji%`QR&965H{XcOijOQ=l*0OEG<*xa1YomRUwi+YYViT-+#|R3ILnhreS^Q%Ln;NI={Y#?1k6ClP5}PJ3"
    b"j)+oc5+DgbQ4=)}Tmzi$Jm9n>3h1i#uDpt-naa#QdNXVKL%oE$R<CUWa8qyC*Ea%YMwJZ~eTg@VlrFJ&4H|d8Cc|^r#ufcd;o4SC"
    b"^hyquZ(bjWb@xm@!=qY}B<P8EJ!cw>tdJP7_UJ{^SnRd8BxtoDlm8!tq6$+COC?vF%k=@27|ja^u!#6;PxJ}_OO8ZF;8jQlMnVXN"
    b"g8pbpahP5W`vhtYDgG-F)-}5^Uid`vtQkho#L1r9MJq<BJngsC`1ind&G}q@9IzjmdXf@j>wfL-TFb@Yc4}q*M&iJdq4zY+B#G90"
    b"W*m!{JZBtJP}C5FBDNDDi=2&c9XVVl0??HkYAv^r{*jkmbc=uH0uM+jdTmS3FRoXMc0}w8wx_0oh!B)ml!*@C1+rwTxz!=$V&yYB"
    b"CA@k~{wAjG7$_Fx94Y5z_*M91!<#ezGH10EGs-RJc%$NxpNH0Wp2@oWSB1H@O^K;Oyxl+~y9#olap>Ey%}B)x*Ud<PaucxMmV=ZQ"
    b"q=k1H_Xt6T8l;z*C0Q)@`=oA*U~hBn<kS@NxAR2A=o9qjY)j7`?{at$1oN8MQp{E%#fD^P4o8BJ@F4ljyf?-z=s7G=?ev-G*yVpz"
    b"{wnEbg~UOLzLx!onrXu9nWb&sV=r;B)Bozj>61Y^Gnm&roS+%PgRk-|Z=J3g36mK$v8f=R+1zALxz0NNFe=uaQmqIx*_b9Lxmme!"
    b"D0TEO`BKEi72xJ@0A(rr9gu5|>fc-;doqOjNsTk@MXV6Cy|Y!!?a*cSjJjt>#iT^^*CifoT0Px4np7bjRt9u_xS%MMXUP%G1cXhG"
    b"b9oD|2DUXH?oG)oGx%I=hm{{RcvcU4=$VYw)o%^BX@@MwKA2Q7ey2$-vH3~4<3<%!+aJQdpLyjLiyeK5iusudtUK8+`oX?A&38Q$"
    b"^pltoNS%Ir4fKu`uMgWeQ$tH%LGcuDoIi6Y!V@y@)91iX`h<X0*iCAjFxq`k$f8ste#?d@+kmmM^h!WiE<<-!jJkXaqLdclxNYKP"
    b";=Bp5ZVe~a-+J=e2$$|c232O2&h#rJJO1iqJuOHrmk7IKoguA)0<SRu{rXd&Z{O9`)p>lg9YBY)HT?wFgE#C+8Lqe*^gxI_WCx0x"
    b"YYxI{9abAh8587HISwoRsM)^rAA>1r+MctACa;KijWDi&&bykUM>Dj?e6^*Q5R|9*|8-fb1wK@<K1RFS{9}5}dA+bIiAHZx&e`%n"
    b"XQLW`)?13OE%9Yur<T%NqphSS+3j9x5~;8nUw7uh;=j?Ti@(P}PuTQ1d-#HdXr|M`{I#>$fwW;0<Lcd?r3|HyA>Hc<|GLr+O#exu"
    b"galY)$ihf&K^=r+kMqT0*U>JEJ-8DVLA!;-LqkyaY`7owxu<NqT%^ll5anD1ka%WFk-9qHlWAIfW`Cq~%vj8xWNa9K<1R^Cu1Ev8"
    b"S=biR?W!q=P2n{KToSAUlPDX2OO_FRR~gHR1uu@E#51bMZ{G8|?(8@%l#TP1OP5yVy*hkFM>$|hC8pQm?u4k%=Ocq+#p09<pk+!k"
    b"Vpl`5|2wr7f*{xH4<W^&|IAx{(L)XtiTU}FjC2X_3mB>$cp7x5NlBy_G9<WE<#kRI<KS|u6(3~u7*l;cDgLPq!PWc(?~ue2+(O5Z"
    b"Uu0pxU_b}QiTN%x9b#Suy^mB(9ZB{MF8n{<QpWA^DHN%4Q)h~B!+}Pdl(vBS`X7g)?hj0DV~@IR{kUww=(xez&Q%f^AGH>v{NmNF"
    b"2Vi$|RnJs@&pC71Y9sbG$Y8J3Op-?}+^$j^GK2A%iIj~Y5oVG=2I&s4{qG{<k^yu`wKn47Sx@|{8G{|KMB?2VA~{{Q5~Y?(3T|+O"
    b"r$}C0AVDNpJSpQ4B4P@(!ED!|8gEz1MckC{y5DY+2zpA}xX_5_$=KB2->8q56t)S-CH`Uhp$y0WR7Z^x!azp6rH!k6ZpaLSkDbpa"
    b"wed)5%=4<lp4_ZEg@Iy`(vj^`^>@ArwG5s&9wt(c(C=|KX{s7l)<)X#ZwaoY(I>8RKYfTcgNnQ`7)T%%FoMV}rVqRFf$(FI4qJ1i"
    b"O*nh?*B(`|B_Blq53mv+Y6SkvWWbtCs`2b*HNeanbCvy3eB-2F*$ekxpNs~)i9U7>J3x1l{pPxSz-ih)DQGKNX2Z7>Fr?4Qpzs`~"
    b"8Z?v5Hi&5)sDE;ii86{g@e9HMUC3;pp7W~%j!eUVtoPJ2CspqjK~#^^QLKlgf|LJu00{(S|JV*D`fE%E-w=YlBRjT#&<tTA_3e){"
    b"c9M4iAe*Pqm0)rDZYJi1_1gM5EfPf|PNnc)S3e!hARt-bM+U$!NP0_pA@fEngOtt#YRzXJYC=$k%Et?>t__25LpN7bG}GTqD=+H@"
    b"q+9AG(*x2CNSg_ws-e*Qa93SyZTwzeNM9fmkRWP>`PyWk?S26oZ!UyXZ%Z=c5t3nm-1yJFN6fucCW4VAy$Zrf#uTu&64dB32@0Mc"
    b"3o|MCc;y+%$(G&HZ1?BYZgOLE{(;W+XUOtYSs)mSjd;(h8wFmyF2pW;DxF7cmIn2%h#iUvR3g7sV6@`GHKxoVOxD+1iR~hzFCrkv"
    b"2|R@#JtO?S?{ra|oc$3-Biu9C5--O~@Ps@|-@*&xdO&jUUr61SQJ_&nhC_bOu;d=RaAeOzsxcpV4)m<u6L9+CimhhzQvmds*^%9f"
    b"^R?&S377%m==c!MWG+Lkx<0@c9*VN#Np%e9$yuE)kBsBss=|t7(|AxQd->qKwT)9wkzv%S<9<SWwYbIj%DY}I^{IyB{}`_IGddbZ"
    b"t76j>c>kr|N!Tz{<e{et-SkVV6L{MXgI=r4%x%Axf&0|^sUA`I3m+1}OI1|}RDj4_-v1g8)h(4EDEG^uTwvlNO`THA+h&0SL-0u+"
    b"4KF=9bzzs*<J)t|7=mx@v%cqRdFi(r?A|Wr>N}cObIeV!ga}*xhC%j_c(avAkrN<yo=H1MN-{kU(I4V4cW<1SEo?zrKY>tS{5FN;"
    b"KxZ_+3E^(;rS5Fz)=v`^?9+IOz`mKtxdiB(vB#uwU;x9pybnK_X{N^uWWojFK!j*Lu}>-jq^}BePyyV-LDnt6;7&8towKwoalF`T"
    b"2hNnoc%iI^yiqk8WN^e>r3kypIeNOOiuZyVuHl4Xo+Ws__Er?M(rua5V)=gUJKq4E1XYkfK%4qn2rWIMAm)ix<Z-!C2Pk|T0{Xz`"
    b"rX=?Cn7~h~C`G1I0M7FKs{YbD2-%8n&GCDfnfe#TuawlIQM)Ry>4>10wh&`)8D7)wj(Bq0Y^p+egz=)c^dwry7!L#kJGGAP@y-pj"
    b"%3xnvLa=<t5-yD7LK#3PoT{|jF_V73l83S&huSfi)c9fyT{$`jh@PUPv2exWX9cb0H--csiPR04YVTmRu1@D)?^lsdWA|7w<Y1q+"
    b"e9(!d$>hnirVpf?w+|});XvfVg!tX7ib&3?L0vzph`QRHv`S7`II7g+Ey%b0q=0GG?z^eJ&6U`|%K&d|y5>79Ju<A?eiabw_HphS"
    b"F#9^bi3-)d8qgH4xk3kF-;cRI5pbJj5|5&LKI(GZ?rL_0QSoh(N1dda^5SMo{Iz=v$#Dv)GDf7O-ksqD-5X<J1Rv1(79w>n-e?h5"
    b"sM;(5D|22OITCGz6YSCQ_ij?5W-L(oL!)g<JaYuWhLO48L{BOOVyD8nE*nBPw(ScQU<!L6<>4LqKmFwMlHfgkXaCgk0oH=Zaghdp"
    b"`{=^f>i*&}B!~XUYhWUGlVP+lZ_dEHsrkEHesTsr(;z$ia-mvhk{#+iblvrC3<xbCU3P39#36_3G>&t^T-8e&-Z#-25C7CN#));`"
    b")5iZ7rm6+fPihU4&oLRcKDV#@5QkF>urCfX#G?hZ<CXES2i_51=~R9<mjZs2J=J8txef`#b+9CYeKtaBd`1fgv)3;DXUVwbC?v$*"
    b"fIiGuFsv?CQxvFO3@asbC$A6_$F0m9u8YCbW6DkEItVstn3d4vjLZe@gW>x9E+fIiP@R@_vYhe$rpOw|T7O{6nKhrr)v;wf6lfkF"
    b"8Kn47l<bS}Egw5&9nI^9y;}Izir{L>_W3~8<#1mu?{}byu2rC7ym6e2h>(hsiV=?3S^Ghf17SfKW(8z9+3fz|IP}h}H-cF9tDk}b"
    b"Fm_q)^zI*<Iet)IW9?6N6H&%&%o-u|=h!@OzDLhWAZj#@hInHG8Ys`%&rPA^{I8DDliYlDRwGQpcb=2dXQsxlE#?cb-5wrs6Bg{c"
    b"5zO=JwID;`5Dl!D5rs>T942xRCdlJ+Gg!-Z4}xAPh3!Oi*E~yJA!u*z$+NJm3N%D9C3uAst>N36E(m-+EvTn)2f00~{Op%E3dAG9"
    b"SL$(g_X?Mg^tAbdRtY>uqSX0H-F&-0K`?s6pQIAyU4{)NJOsx?I2<xr+#4(g{7<kL=*NwHpsTW>M*$I`PuF|@4?kCj7~>@KYE8BF"
    b"8W)}yUdqxu<xD%o^c|Z^;*fL4N94|poUk0>R6~|Zh6)PvI&K4io@^<#63ads92HR@xG4;RPs-A2Wl&`Poo~iRC#l|Twm05Q=G%LJ"
    b")3h``Ml-5>V{$|*-%Thw<g^o17{war=<`8vtPCjCQ-=NJP}m=9x$Gm06H~CwD%-=On`Kxt$U*nw2{W_74t`Q}2?_WN|2)v<qz}QD"
    b"f|N4HJ&QE32FiO}@BEnZ2Xz68vh(WI8u;a)2q{@kh=~?$W#3q~_Z99{4lw*I<fsN2QX3Ra(eA%nzy?it3t>PCK*QuK#YCnoqO!|Y"
    b"@60dEypChfgfJbM&>iwMk}^Pg+wq}}yF6SN!tJiDh}2BEIvxB0c!S%64dd^SngiFmt_5W{eI$~N+j`yrTOr86#o_NF0upX;gfzd$"
    b"Imyf>hLO~kSUf^A92x=Kv)EuA`2#5S4Z$bWh_7mlk(xeD9A1+>b@K8dq9NZ{A@1?G9*pi!1fir67{}!Cj9>p3d?8ITy^5RI`VoVf"
    b"pFc1YA+K&-Z!3O;GWD<{1HAq#wr)0~LQKXM6r`2xV{%g3OYskSjLxrs-S8bFB~CHtyM*&~J?%!k$U}vn!4?WeqrZe9e&**0!ZA$q"
    b"7Ai=Sk8L`+pG3bDt|~eN_R72!D7Zu7LtC|0(Yg|>+6U{A82;S4>_zILK|}bsYK1<@p@JGpd0dDlD<Ym%)Gx(T@4{P~3&RYARgc=o"
    b"HPF-N)=?;SSG9&uRURF20OF$Cu;(hL>M9&zT*A~?72=+{3rg2@3s;PzATm5OECJn$U2$QTy{r7)*s)@F0=AeshfY`U`l&x*a3G{D"
    b"<={qmvIYKk!Wg91#h8%CG5$q#@0e#hqBHn1xf^w!v(M~5i2A#n{(J<@i#t=wJWw?qjWd=>3eVs%NN`HkNhG`Qt2*;9;EX(Tk%W1%"
    b"U=VdEi?I|L$=&8hRkOIiob%iaA3LV31Av(-ScnIBH`bIV?4;t#w5;oXAe^l<`ZEzEF8q)v9{~f2i}e<kTp~*fg`ZJ50+hG<d_vXa"
    b"Q{n+XAvUi#FyC#(n?Hi7r3w<c!jYD4Ls7TPNWM}A)`1q_zur92*k|NLu|O#?&SLL94q9aV6T<+@cykHf5{q&{LZHHHr!yd6uS!;t"
    b"LtA8XVSyU0yb04@iRWJ8#~PFzv|1`Q`X}$Pmi$Ox!wrmaeMe_kg03Y!5uh~?O0BJlLR?Br&1MR|u-~4i9n8Q4%}(UbeOa<mO-dmP"
    b"6(rarRIjE60i@tOo=y11%Y_=}_gk{^Iq<<(4kdNZX&@;+`NJq_N@1xZ#v9^6U&XCI`sPWX?G#__bvW&ia9y!JzTv9it5p>ep$|W<"
    b"uZu;XDheOo{WYD~8$o9;*!C2}TY;toBo7v#Z!^PWdGZFkna>t$M|0K%pNjn^7yJm^;YW#H5Mk!OFQ~11#@OZY{=47(-SzWxrT#N-"
    b"&K_YELs{-bedu0;9!GYsRs-Pds>1wH`jq;AJUBoWKl|m?qs$d7_pVObf8^8i(z;X{!<9)U9@kOs8dN;$yk;B|wNvZjv$hAl(vRG+"
    b"m|Cv+@BsmjDf8sU;VeSjv)%M^DOh;#?NKc34}uL)u;H^aE|y#UJOQS}QRW2?IQ}BR|DJQA$fWD?yEnsVe6yn9Zv*8WnNbP3JARO%"
    b"eKWC8sLD^;n|pXzp{8K_-eMSSA^>%$WzL4nR5YDYvy@YOsrpvCitxw#qVivY$N;~~bRUI$Vl`<kX6tLmM=U1p+vRsXebYs3lGvG@"
    b"O7N>84A0a*Zo;^j`7fl=*F9jNGL?{k#-CWfUWE4z3lvMO5wM|qS3lMYjK#|VvVdatJLsRlPpsIAkB3F%srO(~K4nLSlM3oxgJOx*"
    b"14$GluWr3oTvQ>$Rsq^<)`AZzHP0>jh$omxWNHBb!I+HJOLL;*_}ygYPIV8aDSM60_m*m<Lh`1`0-S3jI<Mw6ARMRMt<X~FaNW|="
    b"rpn+Oc_wk99~c%aZBJhDkx#tJ!|ZpRA;t^H%2^JASck`zNb6e{k?9-j=>a?Tz4{k;Yj<U&=t1g|w^cg)-GdjIrE3PVqLMiB)d;(e"
    b"(>j#P>)_voTcF(DK?Yf>$dmE-HoTr?oingc7BMt#uE$pJ&!Is#aUk+?=%5V$=h{c=!!mPSm}_FCy~4uHAw9bmk3cmU)gx&=&thUP"
    b"t%<K{)SR4p;vk;{Y+{Ygk{E>`98i$4aD;!gYc)bkZ#tLsw7R;`jykaG*_o$6fGSvRoIs?E-BnxKs+uvF#F%4z#YrI6Heox;TGf;C"
    b"^_j6Qp5H`aka1mruV~xhG&9R6_ppp|Ha+G)1C`q7vQ9rkxm-OHS1|PT_q$9e16`>*9F1V<_JK+?W=w~j0*uhNKd(0NZ(eWIYZT;Z"
    b"QxxWSS|X+4eUFuo!fS`d_%ud7`mO4hT>p&Mp(V8m%RM>&LJ$W0Eh<x~TKXI-0Jop<)kr5g7-=&B0_OuQ>(gnU>?^pW2<3gr@}5}8"
    b"_>MdrnWNNyPC%{+nY-5X_PaRHUU+bS4H5(Vvz@nwd(F1E0ssKrphN#`jl7K(>N6MFcJOz7S$Ej1R`J2kU1K6AedWW>_dTWQFS8+1"
    b"JQru|x_Vt*51D$uawMp|D5{{dV?v%m^mpt`@wV>B!l-x>#XQM}h-y&r4u9td4}+fu1iF{T7>myPhEmNo5)R6lFIgssz+<oZQq|*0"
    b")Xw29dab)H51;OaBmL%A%@0-FEzM8h0oas4T53>dRdhseEIvs50k_%%T9JEPaQ=kQEp)K}?-SNoQMeBkmVZ+9K?-nwO5D}3at3Hp"
    b"Wd9~(IT!Qv5Gw1tQtQUtZtzeMTyA-($VpS#t~&UcP*s+4s7P?KA@=SbZ^;-cvDd;mW_MP}fC_uMIgk_QDoxdxFoYB6Avp)k_!62F"
    b"LA8K}ZvkYJozZPSxTq@x&oR6b&r^6O0x)ZBl$}x}m()kv>5n~%fXyg^*t$8gcjCoqI%=ASbCYKsMvur4zy}XcvlubhjZ{3mk~}Vl"
    b"Cc;`%ocA1<_gUGdmmqV5vblE$|M#_pxHp!iT}2+M)N%t<k!d~##s16TC306nW$9D_$&?o`*y(q|{k2mN_o2t&|M_s(!UM8ZFlzXt"
    b"t!%6E=wV2f|1sesgokQ<EH*AuQ^gc5lp+gjK?Eb>+wr&vR!#u0(R)LicY$90xlFE5Y<qrtg#fV_N6uC7M*6ppd&F;v_**8oqDQF0"
    b"53Mz&(1v3Jzg<F3kC8&)jGXCDnDOodV^8SU`uR?l`~jDvjI=}zwO^Iw=->m0Ob4{prgb+SzI;oYS@}jeNQXcZ0^#xn8|A_LV7Z}D"
    b"HDjSz-WC;r1?5qGJ)`;e=6-T7LMMYQ7O)~*5bSQO3+1g}h@M15eKk9*e>e{!m;M^sR{!rWx{T=lC_40qo6ZMj$E?_=S&|2&s)X`0"
    b"R<E!`TKF?VbHtPOr0<F%@DbX+l)4a?sfR$Ld`6la{qWn+fLy<!0}$QKqr=vH|4LVuvwt}`N(=IzJ6!Z!{{b(W_WeP1udVDoF8QDw"
    b"R|G;?n?R5i%uEaZFm>aa=2{8Wj>tC?JQRS$zF7>?Ky;<r7$E`Th)=-%<h1o&i8&3<Ery`}X}Aq`V&Jndam*d!XYr8;?I29IM16$O"
    b"J)|8He)Bsgp6j={1pc9N8VDJCqMZ*$k?|gP>UN+v584&=De%>M6mO~i4FT;1f^v!OMQnSk_^;o-|NDtHuo`)NuY_0`Yb(EUYhgUi"
    b"A$85eNbedXKv}0iNU!v!=<>4X`N^YxNg8#M!tGc5y_l8c;#?PT4zdr7m)?kH6#xldEb4|WIylBCK}Y5t53Ym65Do3k&Q(Y4P|X0@"
    b")c|T1UI!)9ofj}{WbLL0HKYULN&Q3GQQjM#%yHXcd@I(Kv@iS<%YnkR&+e;E4V|W5Lg@5oBj2YRKe;G}t~`1exsbVi0U+W{adMMN"
    b"g~ids$N$34Nd>?sb@0WQwv0_{P!)jC;XD;VKr1+@lbIyq=ODN``opb;b92FNJJ<YpZSp1RuBpBBiXo5Mm@hbNyGBOHOew}6LII=%"
    b"MF(qSG<)?!4Sq0{rM<%woxBl~=_y1f-ojw1C(r3oxdkbS@An4wRi7+qmF6;0d&F`gmRw7_%G2Fpiib0%=P%M76xOhBB$(cYWwUxN"
    b"4YPE)LRRwdn>A&1XCBdEk`LEvjO30Z1GPdXch%B`=tqbbjqk^)5PcxmNFcR*L_AiTP$?K`ab53{%ECH3cl<I9;5+#=?X$pA6Tw|p"
    b"Yhsql_mhXb<;U$DYTNK(P~cz<4gKZO78%?QQMN3_s76ro+XXd*As8$!m?O4{zub54+uCkF!CsStEkf#SES5e&li*}(C!RM)Ox!xW"
    b"4xEJNnt9+Rj?ynWhq*I#(A&>`9za~?M|*|>P5jOg(Zt>qrzV;~5guM5kD(qD-{0vL1VDXnGHv7dYLIYE{F5>E{h`eX$c;Qen3jXk"
    b")mEZu+BKkFd|UJN%Th_ybbp^Zq(fSGk0Xf-JPO8(Jt0r3HDwdQ)ZoWfCniTVA_Mp#)qqSdl=zzj)L^tN|NNoX0&+N-dt@+7qWz~R"
    b"pJCm@N-VL?*F?xOR#(Bk*b9gvF-sCzJA%_Ke|L%x{o(}qqWoswRD)J{vYq$9-89^eScY&<RE-n}H)2>aQqBSL+Gd{YUy`I<b;@pU"
    b"!#`SEmwkY?njR;@rCxLFgkd!P;$wxZH>j@6I5kkA3G+bLUjXte1h0pAm>Pb;DhTN5k4ObcQk-^l!edB^CL!qO$EGXm0;~%OM#J#F"
    b"GxSB0?9_-ar)~e?Kvo~bI-CyR>>P1?*WnA4Ef-y$!br-GFRYP{*m`LILDCtP6uGdUs{D~btM7mRkBhjPEH7{nDn5c#=>}3xM<TY&"
    b"UdU!Y09`xZgiBcQTVOM&_7vChT@-JVN#wAmvCu{*Snw#bFBdr(>3BkGGRv%URwi=n5|Sm{6DH||2k@+0c6lT{uBMa@x{Z>_zl>-S"
    b"biEjmj@s4(Ag<8R`viSXoAiUxbLy}&b}q%Fl<JNi*lDSi-(L#n4`<emqrj8!^A$DCQ<e23lL7CC#pNLP!rPXGl%ao?u!HJ2<%Fjn"
    b"WhJ?9P5YFeeG3OLRJ}oQ1EBnZHL$@}aRWB{syZ5L9Bl52W-zf|b}E^*(*~9+13R$BeNf}IOiJ3yA-Rm8oSzW@rzduaSLSU?0x)GA"
    b"@RyF#;^}ImOc1`CCO&r&G8{Z*_P@?*SXzXQg`ds?_IwZ7u_ltW8=!Lc7Bq`1F7AEgqRSUTdFrLFQN!Ky2vmAXgLw6}qNc1Xn@iLV"
    b"ZerG)32*;fsjDYRQKwWDEx18hujIJ*)yH%7T7gbd`mu`ZGkqPf%|oySvJfuu^{-eQgj!V%g!S=TTMY!P0d*U*o=*<mp)d=|S#-0$"
    b"d$H82T=NNG7D!@N-|Y~>u`~1BoF~D=uc&;Ikmh~haNpUgVO^^AJzcg=2t{-p6GGeFjSXz21-J~`ST*8dt+Lyn(a;o`TmM2%IjIV+"
    b"v>>7;e>3S)?5KNpWIJ6j-_`<+WHZf5{+(oIyJG&2`20W)u-dr^5~TIC&kl^eDivK<WS=V95X+2$#6P9a1%(EyoIV06)D}K)FjXd("
    b"*`?finD*$0i<oPYiE0a`NkgmC+DlomRS)TpZhLUSjqz&mt9b99r-)U;WQlsxD8XFu;p32V1MNKYjK3{XSa<Isa#Xh_T-UsU;tjwM"
    b"-L$lq+6AGlFD#DMlf+o(ptFA`^AM+a85-xwC-X%jF%Ohf^e)@Xv>&)#7}I^p+qdqXf~3m`<z3rxRgVmz*QD?@D=7|Jwa2iAY?*D{"
    b"8dU#1xwjrt_(Pm}(br|PkrqC;WW8{=cKbd{|9@nA2GnfA>XsU_#o>^u-HZCElBmtQeDU7_xj^R&XvVt=bMDQ;fcA8b>?sre@Zn8F"
    b"2294uSr+a<GIW=w@Vhq(Zd2^G*&?n*JQYh)0B^&r*{H|Rgi{RqKA23PNV^yrTI@WplA9~kw1n$!>mg%3dxj&mHv=Ov`&wwriAREq"
    b"vlEj%n@0oK2h?-pBg(9f<CsU>#z^>@QlLkl2{`-l)gbCKGT(?Lht&P+<Dv2pXhFNxVQly8Q?Uw#qV9@Fz!8F4%^3AX&m%EOJ5^AW"
    b"i}B*?4;-_Nd=EP%q)Q{+Fw_&c<`c5$Pc+#)O<5MYRL%>TP7og;S7rEvEf+D5+odw8)slvgQvJAMeGzkemoO*T_`=WkT5eANF{wcu"
    b"2$BZr2p%zNfyb4iIpTA2>X}82HJ|`_O8!=->dAwlgWFKTsy~khyqnRh<=QgcEds)~_-Ic`2<cUqqL<r`Kcl{AOXx%}c)CDtc1?3N"
    b"^J?Q4Aa+ygotT%48?x2%?<&gzCkXREZ3OId;7xiJwMP1S*`-5#X=IrJh3mF;r3G{Z5goFIcsmaIlA@LpbvA6aHGn*WF6ni7){L$n"
    b"B=U{;o;EOcx-1x@QmW&+Kw|ela*0^0Qi4tXndF<><`$!JZO^=(36B|me6k@=>zKzi@no|;8sG#&XJ8j$@1FNiFTT7bR193%{UQ#`"
    b"y3E@*H|D(7DS8ykdte@_B*%`Qk_pEyK=<1vbU3=WOt&_i;<fu`ix!yuauYE5SLe9JKGUuD7x&`#L6X%O>1zfLc|i?FXj}mldQ5!6"
    b"_8Z8m@^&d|#j9N;e$g;9>_@Cfi006}wrTwU9b(l}d42%9lrekG6$yr_mvqQ1>|Yp%m@CSd^dNPlFgP+oqYCdf8^QR)yJ#N-(Kq!w"
    b"zGsE@(#ZvPYS9MDmRQYp?6c!IaK%U?M6ZweMD9R@1nQOLS9J<KVJ`-JDz5MWUr8e}Kfa-UNL!sxWc&+>1SUwN7$<ySJdaoi^PV&w"
    b"Wk9#mVXq*EALL3WeBqSFShaWU7<6=vn$3Ab)S-gi(9=Gtc3$}iHZGvk%6=n>f+$|CvnHJl8SlB!9M;&3TWh`l+KF{cX|2Q;L-n~="
    b"k$b^LzPj43cMgr=bfg%(5Ulde&K7|K9CtIxu-1_+cJcFgbBK{!COZ(0KIiqIJRI$r??DMEz1mBxb!U{KKoqr;3uyRRY46^JrC9K4"
    b"^pDG|cuYrG&oDoO(^23<&VdwHCc7R`Vr&Y#h0Z`v?v%-6TIu3}F7;>W4KDvf+O7+Db%EVF=h0v*%lUD6JvXz9ffnfjg!-eP1nHy("
    b"4q@Ozs%S;zq|YFHcsI4BwL={)5@6pGWH>b})O316I+X{nf>pC4%g?&ci`@?EiZfEzaiaf+6|Z0ki~!m*6+_hRuAYJGD#UFIII`(W"
    b"dPpci5%GKIr-j4{i)$*_n1n@cae`jP1KsXQ`MMPU>i(R*9|T&llo}xCy&n0LIrwW=Z>0>9@5_i~;PkYHzHo%@qs+^(<;-JkX_t!u"
    b"gd@OJLFQtnuE<wh6g5#<szAF6bWh|xve{<*(L_E0uw=>BiAkh*Sktfpq19@l?e{D4{?I^Uf$cEz*S$@q_^5dEJ&Q_!`7`#bEqiUP"
    b"-zKoW@xU&MB!+f~_mn6$!^NbyYmV*;!SzC9R{aa0eC{O|+hSzsFs7qhm#4jkx|-5CTc`l0C2b#^ri|q&pH~_0Tl$22_VmI{HKA1="
    b"&Zm=&)J9N6;y8y;`xt$aLB$9w!!jJi<Sc&KH~aYrZ$*am-FVOQfYKQUJ}gs~m4iGSw70ykst6*1aZVn-isqUC!30Su@rkq<Ibs@5"
    b"+la5{!2|9&wPl(-A+OwEF;*~t7M(-YDI-w~8-1QhP9$7|9RH7~Y$c`#5^`3-f~yyu<_9h-#T8I_x&sn+^4gK(_k`zsSAK~*Vv&7W"
    b"UpTCvCaSTGj6VqIdaGIf+2-N6+YnDkohEF)`Hwr96NA~HiAilcfM4A@Qf)ZmTLNhPjhd2q<^fj)x<A|~@|Z8jU9wDK3TE5-vl;E{"
    b"wT@)n3vx1-!=H|0r~b2zx?cCnN3#l!2=Mk13WnXCFhW8(Wi>cVVCft*;xpj=a2o1zj(+YTFOZk&yEclb&!{Y9*<1gx2bheWdb%|A"
    b"N68<Ku1&zTnw9}^OsBTn9sR+Q7(v54Nr@lo%>4n;R!4S{=XA&moCck)epKXqHCqko+0cVk#lw70+5z?0DY?NFthW7rE$`QskrEvt"
    b"4M~svo4s@cA%YgpOBDE9j=Y#&zC!?OiC;bwWrU)7ZOLXi?i8!O?2RpE?*fWiSF!-?NoZ}hVQ6FM1y<G6WrQ{>!**%fB)TB~y|0(}"
    b"4oayNK0f-i?^$m*RO$n=GA+}+A<#qpv({UhB&^0n4_MW%|A>_wAnapx)P<gC&sEGEdnbe{c}%LCX!OBNt~KIBbM98;Lg4_S&6o9`"
    b"ogW>?Y1lQkNHvv0<0s;@ef4v}WTU=prx`Dw19Y>1PX)LL^F7^QtiZ>%okA+&?fF1I`{dWo=~$5h9~VL=Xx7-Jn=O5NK?$u!Qn)!>"
    b"1=yia9J;+u-8EJ$ipwlD0wD*u%*M%LgR8J#b8%qT16w-TVgyB$Ld)<FnM_b?h`gKvD<gw4RL%wWcNw7R^v)hXV5KCBN$!zrbP&EJ"
    b")(CF>0&#)Ef)ia4qH+9j4;ScU{`n6<Sz@>3biVTx*r>e8`++#;xXQ?@k)&_K#C$>rvKLPS_rYhz|M62h7mMrz%(Xxg)oz39n16lg"
    b"`8!L#-*f(f-|$DYZrK*3nIdmr^cuANSEH>X0|3K#VvY!&xjGK4pN7^{lW^gnrur4fN7q+00L*a@djg1dA#xUxHhS$j5bYh}C}F-I"
    b"7HHd{VFi-CgLn5NTFrl}im;9eZwDcfU<t0hg(b-~WQ!m}zI>mX2}C)TT-3Y?7%nHL7^H~|dHhy3Szhg1f6tF6der-5fC@mmUSSw^"
    b"^6a56KIAbQmNE<Ov7R0|H4!>yn-`SxXx*U@63+-V6o>gU9(ss+Anr8LZ5Vs45412hk}FBDT*;huo3Nqx;*69gF^Rpy7Rbfobtlt6"
    b"7MUEoxu1cm@c&M2thY6LH3C`Ez96aF@5m9dLLgENua1-D(XG1@lAwrhun8GEZ7A+*e7O2H<0arvdd{2qY$=Rmf`S(<xeRgQk1YPb"
    b"h$$qI1X7mR(#&@Bky4{SOs|+0cH#FUhhYMy5@7c$+YP`f{+F_vt2N9?;y6`rL}<@CrHEeoGYDelp~|DSm=~<S@*N#3%Vjti+#{uz"
    b"@e0wDR#wMI<GE({uaGIH{<8j<l;o;CpvFr$!Q|$YOfdAv#9z-(4cEvrNb-$Gt!C*?!wR@KNh0p&daFvqR{)T1s=K27gVetX!9B}6"
    b"OJ>U49LTLKPd7}Wy#y(=3kzCUI@%)S8(KOU3_XHkLLi%QL`?w_`Y6uf-ShOFExWkHL_tjM^&)Q60qg9Qs!&cB2?O#s7d0kYGjn@7"
    b"`IP$ZBe~8XfL1xM5$J9qtXazI$k67(F+7Tn^W%wDt^JjkXJEEOE62f}Q<%ucn@x<<e)x_bTy#ch6m?*=wJ>dTpxDrxqq76W@Pdpg"
    b"Bnx93)|mmKLvam{1b1>f;D|WOJ{0NIWm65e2=)zjfOhkDf|EMUJbAoqqztM*U{(u=er{{wr{CBv-*6<r3Y&vvrJLK%9j*~vGhpKS"
    b"HSi$dm@}Rmt`^BSB`VLg45PH6Cwy8&_&AdIf30+m5i4WQ8Y3dMq~?ep@u9M26vUvjus+QIvMWtCJK}1#0NtXiYY9M2S7l={$Q_Fh"
    b"fPxW84P`IN<zdc={3w`g*t7{kB~q8l#U`4&GJn=^lA12(t3>(QB}B-Kn!VQ!g$>M7@_QBhbkBA-Ii^#!nU9Y-$GjlZ(0k;c=N3n$"
    b"k`4}cH%w*gmEeUlr)~pupxzR;v^DUu6!}m2ehNAVFURM(GBF$w%!wsv#3VtB0rU|b?cW(|q<g>tR-|vU!Sly#Z9b)*4pr>-u+*A|"
    b"KMn5cJH|+!>1&EO&jOmo-HD98+Pgp9?N-s_R$snHL8XvZ#vBB_@b^r6%aO8)4=k&}LT0qc%{|9&)BmrEG!9@6A`g%sWOzkW*DU4$"
    b"`s{m!&VEdM1r&|G#RDb;-hM%S^~Z5~(+AuDoGw7Um7qD>Dn1i4_mAdobY&^zPCb&JYW3*YV$!M;(Oi<TPN}>(U(I0jaXPuEVr9D*"
    b"gQ&sIHRQOS0HY<t=%#8IuhNr@Iwo18V(F0bBwNVuZQ?Wc%0<S{u|`dY<bGN2n`JpXQ*OKQ8%HF|A@hfki@N3q@Dj1t@DN`5<ADQu"
    b"`TXW(<>Q73@JHxXVDed~0fG2aL~(gRk1~)TVhlM0EJg)tNI{mg<RF488#4W%M2>drzyeM=Vb~hcXHX}6z{`LGf*(N=>k)vM5~KnP"
    b"SWZ_6wUDCcC(SsDL#)_keJU<4vC9!}F*aZTdE|MbM4lq@G;AY(N))3Tpd@nxpip2<M}5_?GO)S!O+(lr)zt1tDS-tf$(jxM9xJ3v"
    b"8R__mEg~Za7|OojKtT0Rm#Ptam<L$G6t$h>AXG8$-A)6_om4&8P&<w}h#5i}EFmEgZ#Z_jgSoqlV-%R1SPfLQpWb~(3#@})KlL^l"
    b"76r&mwSW?!wbXdwgS-uW0D0Pspj)rG45wVoHk_cU=_x#SLQ(+{!ku_5o|P1%GRyInw}cgCj2U}LNH(DURt^6~OG7N0N>=uHou+)6"
    b"`(;A&?X_tN<^xi#7DLq_q=^8%)o^4c{8ssk8ySP0>6(kZo0;KeG-N}8#$ko=+;tFE7`fN-sYaC}I-@6>9sGquYtlI^oamZj^d=Nl"
    b"9WN;WMIHV;&{QtoZB$aHlplyBC{tNC=|IYZ7l=3R<Y(X}?jixAr8N#zx=N4Iav&fxPxJM`*`)H-$R%v-Nxwm;K!PJnRavJWL#zNW"
    b"Dx4C_Oo$&;X$)hjW0$ZPeDY@#Hh(vudT*@+kE<)LxS@l3+cd(?d{(-88W#hac*_p{=NR1-YHQ{cV~#fLp{aP0O~m&Abs@p%g<LjJ"
    b"Xp*wCyFS0NQ9+{I!-GL;7*&QhN6)b#M2u_nqtqf_jarDJ5%MLEbo`;rQvwRE5k62l`b|pAC|@*D-NTJ|$0nqz*nyS_EMf~Rb{nX7"
    b"npO{cnDn;?vgk?l4v%K`xH5;0r`-;1r(B>SLFw=ATobSaNK<M1?!inB<7~myt=BLr3D{xl-Bjt5(DuXC&zT|^8tM+E-QCQoeuP<z"
    b"uP7oyM^i)!DO|m>FI$`bnW5lhRbS?pRZszGBP<G1FHJ!1_D0lfcuR(HIX5)W$zl8kmM!|7sgazw)~^Ft>Hgw5#=0b6KPDi3A!+D4"
    b"h&QXSRVVIhVYhw|*7K+>(Zjz=EypQ+IeoYg`h;k~u;rP|!g=fI*SIy94MDO;{hNarmq8UNme0(g+j5fgJl)-_HroEEi~;)x;!pI="
    b"_gI)mzl{Jh=X<~Y<Zf&pI;(cyZytkc^{8FJYJ`HS{RsatjPM#TKx{p_6`D1)Oz;Pi`I!;2o)1u|$ya}hPk<3i*0s_X7GA<;H*JF`"
    b"b|3e^yZ6lk=G<va00%JnZ5+WRfnvB`A8$-tg9r{PB{mJF1Iw)yPOmUTRXqMJ)&n4U%@jx)TQXo+h3-(E+HY?8SM|I(4<mKJ@3i6*"
    b"J%w5NxIupimmej;_>IebW^M&J;EOS?)7_9&viWbM8_WdfZ1A$PS`t$s?4~q)b|Zn9|9*qTnHvB?5AYiTOZQA4<kA)jo%6y)0gu-I"
    b"0%=EVWg4?sjB~aO>cJ2v$}+0}Qc{7fVw+pb#K3c;2~bH3N0cNGt0^#spvfc;0aOiV;HWpNbhk9|p%7BV>Dw~;%%CO=8y_~P$*-{D"
    b"v^mtgBi0$L!}f&>fLnezeFY6Yf8TzX-FmUOu@Dv0s>alBgcYIKaDb(+NC_x{210{+4B2CIIH_F9CLlgH66zA#?{sK-YWk%pL}?UB"
    b"Lh;4`-6{p5BcCan+2cB}`310nCEd;ABWGt}rJY}i=#_&Bh%gt6jVTSR+0ZFX-Y#rVJ2k+tEne6sA7nvGyy()AJk$W+pS%yhP#6bf"
    b"D(;P3$FR(lyKD!)&NB&W6Ndqondh8WMH`HfEItE7(K`zZG%_PwFGi;~6<K<NXJexehaE~D0VGc4#+ds;*<N>dhZ)T;IlA@ef=vKt"
    b"F7;u-3Y*9{egG|14MJY3G^dTt@YnSFsUT;g$5nH0MZ~QJx+JWjH)~b}oX{F*?(yhni!hsS{V@|p{kfgJ1g)k|smn%C|Mf}dTXU5u"
    b"x#+gmBLpEoD>i+{$T8wr8yAOx_@4)<O!Bitx9q70XxyuMHkt(l)hek+3|&l>NZyLc)1y3?Vu75gt-y67m-SmRhmNnVqEvl$IlFP;"
    b"C#5D&E8g^XBnrO5#Ehc51D#DM5=lFzae-!>{6c6{&lYOum8NA0Tm&JzFfb<O54wT~V+nnzGz1^ju*1P}6kfg*5I@;lMCTuJ*dYy7"
    b"Hai!FlSyy@x}*z#B1tN5!kW2y-yc&bp*n~63gVFcMDM|;Zf*CjrO*l}jPagJ!_!kS9hYN)@gPHnZMO>}PuixBh6?*R)Lrn%+UtFH"
    b"I$txw?6pzjI2OC&)QjiuCqmv*XL;jQF&V=d%L$!WJ_11Krc)d4B7U)|c@ma~m5G~WQyNy1lX<ItZ1M^i^^dzd=^$5%6oi)JDeHbI"
    b";>EsS$6XGan}UPk%ZiQ5B<LxX;MYn6W~|r0Rn~RP#l}aquHPjT*|i0SCPq71y)#K_u01RzW+Hn_0wm%><4R~6s}+KZo$4g<FY~YO"
    b"8ds)l*NL&M54(#BlLBZD;@7Xv>1i#%15sF`r?`61!rPc^jOZqp*0m!szA6K*N?_vF6Ak0;$iL89pPjW#WiRG2S-G8h*<hdCUnrF{"
    b"Tq&O*O51A92#k$aB%rpFMy?ToU|vNmgbaD<W2H3$Dt(AakoJU<%?7n@h*75W5%%wo>`9-<)8xCye(O;p4$KyuAquwFYePYe9G&Fy"
    b"Xy=1~%c9neh{7CqHX{iUswy6_m4Xcy1PO!<Lzo^dWU`&T+lvL}L1r(3UbEIe#?D=1s>MW@1Aaje#ami%4GKV#0xtERu^;#l6)v0D"
    b"1q(^e^%uJtgb)hRAx2<NfVo%(sM^}C3uGYRK<>JwBT4idniP{H0{Qa&n(HL?CGAAs&bsE~wyntd5qN*obdq*=4VdX>m$PQ7jV4KL"
    b";C6uD2R(Lj;tN*jT{hDIdt}K+#gyqzkW7kfl?I2fXQlv@t$Ho#-#Btu?s3CYz_{CIUd*Il4y=xMp`d4tl+PocI%iZU2Er!uJ&9W="
    b"^-1Y>Lwc!Z>Heyf@RC6pv82yw>PvVV1+x=Dkx*kXamX&EIvV&ri?+L(C=yb;-xkP;|8WZ;&W-lH!1<=$>6OAnQhy5`V??)KN_n$^"
    b"_%$ECo95)f&wR*1sey;tmVEwkaLJp^HzsDSl?B+AB-kAK;=mjJQmZ(u5H=)nsWmy{NNl8dQW>>I=^ZgE$Q}hfns8<LNH=wWTCY$k"
    b"7s%%AQ4l0ERa9y;LYvEU$CBbO=QkU6G)5rcV(qi}mB}ScFF*f$k1EPVhmG54sj=FnlyVtY1^H`UAxu<WbN>WTbn|BXR(Pi+tU26O"
    b")>pqvzulX5ZT!ukN$)@z-`;*4pVFF&;SQ1M=HV(Gn7Cpb!UYW6s3t-B7((zx99ZxjT1{`NNgUz=`&x?mV~dWVSXF~*9;Xt%UjDnV"
    b"T&BK-Q&T4Tz`NrTto$@9?q(?Au!ca=dDaqh_vZ~h!fcsbD#6+6UJ;dxGDVTLdnVXV`BdYsAA1qPH7neA5GfvjjqK9+{U05gWXbZi"
    b"Ke+h7jl2%$fsLysZd|jgRH;+Mm?`0<1r7}QPeR>4Cs?pKXSO6D?#*_)L5pz!ryP7=A)SD&LAk7D{%hN%DL_R5>$%MP$3TQyg7}jM"
    b"Tdd$~U4t1RRek;In(<dGH%BcQ=KK-EUaL}>yn3hFa9~nk((z8UksL->pwc~tEv}7@1Q;MBb4G|-O6Qd#gmHD29jJk=V$XKFR#e}h"
    b"fexko@58x1+u+|pEDVhd<R_TN=JLrvdTK*R48H0NstCI4MJS4!(T_DQimMu*Yj^fQN%L}(|Gl~DDk?r!6L&N>R3Bx9l7uHR_+iA}"
    b"T55tK4Q{iNM2n2!!F-mLlWk|eh*&)@lugENFBf{PC{pUL?BdWFYYl3&p9QFonV6(R+<h#-ISZ{}uSxPij-6Y5z6lycE+H*XyBqQ`"
    b"!pr)}G<Srau>zraS7?+AZgg7p>P0ErKTDG9Jck?lI8P}*#T9$Yy+bE2QuXUsJorYz_0iGnvBj!D`@?Bkb1ucRHI&|Za|O}Gi=`lr"
    b"kN_VKR7-#~BR-OfEaRZkbeh~ECTbGkh{bT}2bvMl%5D3JNbS?HZ5cfufzNW9TNI<hb#%Gjl&vV~D(;;VAW2C$rW@El_K?rDOGG?z"
    b"$vArV=-B6Qivn3nuZ%6RUBCj#%_+&4M6|ifKxZ@zoa(!&+PI0c={P~iV*uvx)WJct3d2Z+);0tMY46O{DDw)$pd$4%Be3S3Vw$md"
    b"+nf{R#<U3c-~nqS09!g_IceblwVmrx{G#OMw`A{>!O{gg`eNvlWgE(5bTZ+IomOK{Rx9`FM1zG^7Z6SwS2otp&FC$zMI{=&%>)H7"
    b"jou~q^JBrQe7?d`-I^-q=4HSv4=&hF&(^rT0fdxNiDK5K{c`%^dd5Jm-OJ8uE3seg5`gb2Y@sm+CVwLXqR$hIHX*F8X|p5$YjP*%"
    b"yEpNW?N2DnM-|DKdGxGbp7#F^8tH%~hKgZK7)R}3RI1>bU7*fldSK33X!+xn;yS`E0DHbAJYOo6P1(OAA0rGEN4w&+*ap;6u*uqW"
    b"2~j$oBw>wEusA}d=i4L2ea~q!pBWCNTTmZgUz#k~1UH=6uiYL*a%_y>q}g32<|E5ORFIXh?27^X%a_R%#>{`fRRkl~RtgO1=frXx"
    b"CD?~^c>a17`Lm!k%`&1bE4XMoWJZ`|77=u0zfS)#3qRx2LcSpXz-0Om2J+WLeTF@V=XK3m9H28KwE$^6-S8&l?ObZ--5-TcombLV"
    b"5G^y%$6q$Mb<ZCzj$R9;gH+UW7nb)T*YTDZ;G@thfu-(A_~yRLlBkKUy)npnL!)mWNz#*IJIkXe<{zsA6OUS?ob#sqJ}Kn|X|DbV"
    b"v71)r1&xzA)x~~iW!2D8lPzpJBnoeL<dwi>@1OswiHSj+{Ii&uCHT}@hRW=5wri3r?O_UJX9)p(@sH^?1M4syn+n}x9GTjagcp!b"
    b"^+7_za@9fe)Oq)=E1k9#1(h>DDXNnkLF}%g3wffv-P=dr)1g#xxbXm7G|g$%Iv6Y>_6uBwUaO3>w2ESi2fzifKA7=qLTEKBNZ+Uy"
    b"SQ6K7TT)CTtxxjSWTp~(m!oP^7~$8`5ZTN-%XUCk5wa?Ko-=zCHd!U&&7L43hf?V=$7|#X_4)#SvUm!H%Se8|hrgrI;fZv5Ld<#s"
    b"&SenCVqr@`BsRMI@5ocsKrEkOAKMW1pHr`gl|LUjSB6_~qx}@juJF@rTW9i{ftSM&2PsTF#uLoB6uY`M3@66>hLi|4=zZ`2?Ti4D"
    b"7wh@-FNywt726=jM+FK?X;dWX3ywLOpppP>hYtuI4~}&y3Y<DhwrhKJM`9$Z3JS`6EVQ<@3J8S3wwJ7pwJ@4meA3g_&!>c~>lRjf"
    b"Rn!?>c!jy2U<pyd(5S7joiE&9>~D)e5AD;k!l6;w1rK!*vnPDA0RPx{Rwg83{6Lo!2bT>g;AZI<w6O8AFqeOYU0qOCwbxrPFVK~5"
    b"ksz$N&58j=&*_9zrJveYDoaFM<P!X-Z<G0J;Z6BTfA~eN;3mom8ExgA97IJ7>M}X`Vw##QY0b}aY_Oh5NePRL*fU0Xz;yM(3xa@B"
    b"vu|?qfqt88j(rEv5Cqv}T)2nb!8bbshOFhm<ySGoVgY@2@R675Mb(PKdoVnW3u&p1B!~iL-)fS)7gFjn+C{T0QBfy**iKYRF%!r5"
    b"969V1b-ps{jKt^!HIY5%klnt1F!+V&_7PNuner^3T*l=|lUWM2r(aQ0QZ=&#X%frM8&rAOq!7nPWDqp%D`o@~-ghemyD=9QorlW|"
    b"<zsSbftQf+VI$ede4|{T9|VyIK=l0VS6ETTn1SqU8!s-3<{jkez@`bwvaGk#NuQ>JsiDqrj*opN-24}?f%Xldk8IzZY4whT*hHZu"
    b"I^Fn(AW!mpAuT9LBnsIJ#&?D{iF3^CGcPXa#SgCSAv@M74Lv4{jUeXRZd!gQ(aTZWWt6DpXM`j#1rz|#?6gWB8Z|5d=vJ*LeyhQP"
    b"Mtt+8B@)eCKUyV+>H&hC^25Fwho_pC%=VVW{E!5iHu1_}ca*7hbio|UjI*z=T6Bl_*DV0InyN$Ncsi_w5#8^Z&~;ljebsc}%ZZN@"
    b"g6(_U0bASrzakhxxTe1K{a8UeW;7Ss`}>IU=IdAO?i7@imN(0P-oz=@?2U)M;3CG{{6#av{%3mILF$hlT+CGU;hyH7wEGAQLI>7+"
    b"uC0ZtR;W0WaMrGs(Cdhy^oDLVArZHKdzQiD=)*wc{I93U3+sm~E+iI&+`!W5M+{jgu)gf)m=peysF5lhVd;tHM~tS_$-7*vAXens"
    b"N<*TJh(aa>!f$w6pE!fv#r@i4`Xr8zG8=b5vDADy(H&;%y@{GnZ$04h%kpn0xZ7s4IQBjG@3KtKi!lU9+Am$lmGt6ZEmikQ{E2y|"
    b"2{1P>&a(INyhMDmqa^h5%@iOa2TCpi^>E`Wrd_{V8lSdk!SkzD&da`$A}SMq*vpJ~|G`9>@d+(AJ=chrutG=}0y|(AIuO5F*t7D^"
    b"U`w%xbE?LrtQ8zTba(!2WWZ&+kz##~2^ITcjH{|X0*rbZumt`j_|VMZpVZO=!~q{3=}H4T03@ry3C^b=xOQyng%VEfV6lRrm|-G9"
    b"iVcs`$!jX2!Efxd?k!MQ6Mt@2Xh9P0$+p~P`S#IZ49?`pFq4b#twNp$IcpDsZ?(}r;LSWE(n=p?`>$;Ny{AEKh<PffjDd`7g!6|p"
    b"`oMU436^8J1QC*~pyIDBYX-hy&u=(_qxWsI%Dr{Jf9)L$<%j4SLWg48pNyrdY_m@c|I>+&pG7gLX+svk({wv)oYm2Y-=@UbBO$~!"
    b"NxxFaLO_$!VmSuAO&xc>VxKLmr?VjWM8*by5<Hnh`{8Nal$&ywvD(e7&_Ay|zLq+pGI^C$oS9pS(BL^m%_89tcVE4PTuzMNDDlU#"
    b"+ua7FZ!S_FEn*oro<`1%lj~H1CiGkLV=e$nH#+Qnb(`O~e&L6dbSkrV152wmUfqVog@yZK6QizV*;`U8-wzAQr9}|+B1-!D0F__s"
    b"<#SFR;Ao?gBbWYY({e85_De3=FhN#jZI|L-t($8mwh|NJblJPiBBcmXNr+|)s90i5hz?3hLjp|5*pQZ}!va4tticmYj)eQMFXT#}"
    b"i#t*{W9%j_2|bG&IVN)0hq1}Sn9nY~oIpCKl0}uXfJEJuRmF*JAkY5MM35q>#C|U@owE<xtPKATr@YNNMO1rquBmt_rie<!o}CsE"
    b"VmG~WE<9{G9L_;eCijIAip6IO`89WNi&asYNeww*>;xWge&sQj6=lN~<@p{%;=b+jSu0srPAjCBi$H2{e*D4aybMx425=Lg;WAdY"
    b"vJh9VM}qxNBQ=E6A6V@2EV5;`v7DN5yOYBl)C@-Lxm32)3b^=WQ)tT9z70+^$6m5Fr1@S{mHMx0Ww4SC8yoXn9RIOA#76qGA}#V{"
    b"$0E1)9sG$Yc!-iCB(n5nETX+Cj#?F7Ri9cnxP3U|h>XF;qp`)*bQ718Z_1zLQnJp`6aJiLZEg+&`ZDUOGDQ`%DI-V*<Xg$Xc+Zux"
    b"q8}!L{{<K~{9)(*7A>Gvv3<ZgA(Z>}mXNEmN7cP<cgR0aZD008a`4!eZ7L+^E`aC<Ug=b1;h8fSh^a#)z<kAV6aJlWQ+A%?cCc`&"
    b"xozN1y{G9Ktei7DdNZq<g7Kl+LbbfWFK^Nl`S({=KPKR$XYm~!uYRv)wp68IRv}SzpIC*GRvJ|}p;o!p|IMW_9yU=MnGtHg_YqRn"
    b"UK)%Ifw8F^=l|!kn90XQn^YBz{?0jM|Dg&mc$#QXo8*Q>;kFBbdhM;C+RY|zhe<3ylJJF+1z9?Ex^@!_kE=6L;Y+F_H|y%lWWEzu"
    b"^HQIlCZ$~4Mk~qB(95H~Xd)kdREea33#UGwZ%e$AV0!K5|Aj4drElW&6uXp432%q7y=#H5s+XVSqOnB0w4NWlCYwc2anZBtkRoL@"
    b"e=M+D7HmaAqNV*Xn0YL6TuU0Mox9(5vJtmV$oj|WWt1q{WjS>O(~B>E`y~-3{$CiCW?7MA1l%0Cn3|<9+tLgIx%2`?Jz_4N<;pl1"
    b"(%q7U672ZHpy4GKx632V%TVUB{K5Rw+AU1@id6@zR8VplU*fE`@Q1jK?xqEk*>jGn!OS9&LQH8KU?5w0{LEN1&-l!fLH&spJfQ+^"
    b"Z-?!>wB#DsM6TH9m5O7dtZNLiYHQs^>o_(QXSfNi#jCZQy4C)K`44*%z(Ui~;X=9D$##r%ARt7QVsfkjpPJ9=^r;5AR{6h~wBul}"
    b"A*fyN8Kqm7!zMwAn}Yu^O3}9fQ-c&04D{HDr+U)p6-?)l;+WRU<kopy#th7=DVq+TI*JzI-mUf25Sb7hKF&IMS<a6iVbYZOyJfW<"
    b"sP#t+-dXR0aN32nQ}<-f%90*Xuh^>2*YLSxjqx<~l)Oyd5IzkA^TG9Y#Fr+JcOEhKD6ka`iKuladi*E~y%V{IL?zaRP0}+cgdbDR"
    b";c%?Ea(zG2Ocg*n8Mg?1b2a@DDxVUK*XQ6*TR<i9_JOKq@7L+)(fVQW+Qn(5^$$3S0|MtsjYNPBUrduSx_&wufWRT=h#;01_Y*W>"
    b"&R?g5xq!&By3;szSqSkULbS!LCYV?gm~7Z~lyRufcP2R03c;>Oo^BokXtQ9=00A&|L5?u-AY}`$!gFcbv&t`{l`C9hGiau=wE5+3"
    b"J)9z0w3W@yAYjf7Kvd)t?*PO*y{Z0mYP4eaNT<#+f71k}Xp?=fZbotMA@OdEk^UJp-f^<1vP&1oEn&64<-qR3u(^Atf66$eF_km2"
    b"@dyg6ls2prOb~|IeW1brBaD>!<}-kk=wq<K_TVB;G9!`S{re@q*Sgx1Q{KCY_(k{i!S3fd48QLc^SuQ-CJXtYWQtHCO5$m#{M*-G"
    b"jr`n82Cbz`mGV2BpbAq!j}&8FZ$5@cm>{Q<h4-`wg*t5@#JkQ1x3$^ePnJkboeu%HyETD9bc7hM0A9$Cr{U+6{+`w6fP!o<bBChO"
    b">v7j;1vvZSWYMp}vS5(_fRQB`R<$Vu>$`_Dnub0S;pJm2sj40%yMCWcz_V_vm7Hw~VjwaE2(4o1ps;cc?0XJ|({QB$IaR4D_a=M}"
    b"{PF|Z!{(CCEh7o9G&^V{d@BU?cNB~<dBIm~$esHoH<y9OFnRFWmo`v{cu3RvaiKTo_Oar*Lc2hk(g~FYkfG}&`d5!VM;EM@7Q<YL"
    b"QkZN~=St70a2Zg4fnCbb1iytcZi@PIh0IVKAJJ`al`MmmW)M@Qt>JtKsy3w&y`^+=32P`ctrur3hwbEz@76}W835>jZ&GU==Z$jw"
    b"7Iyyjy1;o;!5fllrW3rl%7V@6!qS(?t}gF^NvQp*t*Wuan@>1U6yPoZCBGy3pcN@1Vsd-k#-7kic3B`k@E~BKXEi(>wdrAHo&q3~"
    b"Xv%hX-NuAn-=lErm<|(`ey;`%D^GXjW)Gb@-i^FA=;&)Vw-6_lJ*335?P7@1z!d)dGxsMIl_CzySKeH*fdxgN_`mPcvTKST35gnS"
    b"JJ{~rJA>Vw078n@-Q-wss6yDq#0!R0c}OI4QIkNgc0hwUy00Oyc`h103P-4^(2DuV1Y?7;bW##aoi{UurnD0}?-arFWHE6!gk!pW"
    b"&zUk+<LH#!tQ~>3Z}Iq)-N90I%S4BIFd|$Nd!!=s@noEU{N{-Y`w==vmKBYKZNCrzzGQmFr(_ncTV^D5+Q-a!T%%ofrTZABUL#~)"
    b"3Dp)-fvS2I;{I+b^Aa)-;YQtoS>ng){L%L)*;|(G^B8fYU=v4AwJ%0y-c;c`d^w08o@;BVI9O5@x{Ui`_6C~r+GKDB=pKIT-S=9W"
    b"=h4c{m8ue`0bSu$jXt}LgHvd7I67jSt_lMN2m2mortE{Qs?g;Rj*Cv2QBvlgpSAte)twnwFEK`QV9uHg4&4E78dmIXww{Z0Tt%(*"
    b"&&AdeRN8LX=>?&x8frUMOFR_%rar5UOXB0}-augrqT0y~SZCDJ086%mlW_mFi}#ybQ(rL!@i=6z6q|$k8F)#YvGWB8{i^3&X4MJl"
    b"(E#D@P<Rk0;=A$Q%h{iI`=R=A)JTfzBQ~94V#f12YHmgbJIVDvv2cgI_h5F0Nn92BTR>duI5i8IL1g^36G=Eq4we?5?YCSeWpKaJ"
    b"{%7Q0E|x7J={yO8<C6<{F#QDc6t~P=&`;tHo+yO<lMSPX5~30T{&Y%9Pb9(4{q5b93uyl8nA;E!+v{ICvWmpUUh_9=T+AJWmsKY}"
    b"7G|KhfnssU*d4<%-p5bPT&r{dtRfkKzEvnyLbW6@GkrL8YB?7T1MP6)kq0@V+Z=<SA1u(zX2YOU#lL&8t2}<wQV~Y99Se@|qGzQO"
    b"6)a1R4R=&boPm8B&#Nkp842E?Kqy94omTt`oXB8^<ZQ!7U9DqQj<_%Z0Yz)M0{#@uIY(ZSm=mS?Y`iD#=W`SUg@@2jRc7=`50YD|"
    b"V}mc$;;f9r{r=QIF%VbNP-Hs9W`LNt6vo?UGZUeM#+a4UZjObxPN+(4QRnAa7lay^;b#XkMsCpyMN?wuF&90}z~bOWAlF!cq_03l"
    b"DBx}8BIpzNFmaV7T>(ye+cL`k^WRtEigli|6E=H_Xk>OVZa<v@;+vO2;RVjGmXH?R3?Vw<KQF5dv!FH888F8?)M?-706<+lxl=(L"
    b"pR)0pV%_r+GUC|LRY)k-Rq?zm_*gPpe)2x_G%p=td%z8uAIr9xf`7!u7!D`Zt(IvPHS^;wH54no`h-MYTK&DuiCCakIwo+zd!*KM"
    b"RLaA~c{u`rm4LU3?$d>lvxzL6QZTmaw?)_r^<Vw}a5p;__JWsL=02}vr7?ICyssa{JdZ%X2`a7pg{JN}ME|nS=0%#9J^m-N^fq63"
    b"P_-KQ#-))_*c7N_E}J|51=FuYM|WDCi{QlURd!=-v5ykIHa>Ko(C=>}0O3a;%kQ<fa)+~ZQ%5h(Jp(JGHY{4?dnaGZo@N!IxvIX3"
    b"z1rKWPmbn+e2^g&lro@v0V(ipxp6wuYE9|nw+gIaMl%)Sv)vb94rG)F`e}{R-&gA3?KLC|lDMlCkBuXT)}ajs)6K5)A=mh#Y*q%2"
    b"Ks{A4*EaEd`E|*qV0JrMHebP~_eityyUchqf4oo_xNDxgIIwbtSuZhZps<t+C2}jjRMh?@@3@wtKMgK)ANt3P^_{G|$hEVxmRgLj"
    b"k0XN0Oj68Nen`c3Kn@3HAQUM|-&s@LH2O`Xq$y}8cp#D?w^yxrMj|6a2jZgUcRaFOxz|<0H0W{E9`q`Dfm!b4{N`FQ!xUum5kN$<"
    b"z3*dM5s=AiFM5z6=OxB@jMzKf<gfmvmt7c1QTYyeorvV8PAAj8ytaf05Ia7$7z0Yct*p+B9x&|9VP*5bIH9UWW_lZ(J<4p7jCJxl"
    b"+f@ZhXoB{=x5V1!F}YKrjS_`du&_q}hO5GUR0-y)k0qC+DpsXj?@?XsG&*wgD*d`Z?T`<^T~+fz&bi+O!Jk1oEzC_VpX%ne*HIUr"
    b"qP4_Pd;?B?Z5;(Ma)dnGwyUr6j6a%Tz*OL^GBqi2^)4g0CXkf+o21xw<aXuRSEKl>Hj*}HXxN1A(esL$luLpSUrf#|+Y+_jD;TF9"
    b"J)R13gPvWd*-P@u0x+?V*#KCb%mnooz#iVu<aw!t6V;hmPZAa$fH?X?ch{JrvZ`qbfY$poyPa)LrgWTnr$DQnfzK~+Dnh!QQ4eED"
    b"?zZCP=&@UQdjFXHO5K2%z?_?GPI6}qx7f$ftxNK+*E~u#B2;7hU@fB$O$1gNk{~^aB*zt(Ep!PD{ay@ebVHyyEb9$<Ha6yp(a3uw"
    b"!Ut_iC+T5&it+Qj<8|a5h=sQ-Qk!7t!6jIdS~T7<A~+fQAexL!`;+Rxrdm3$)Ofcit}ZGXwchMQI7t3i<|>mgHbYcB+g|yVb>`Qf"
    b"KcK(RHNa#7P&k>25>@TNpCBCVc#^3=<#3hRRx~Z<+&isRHAyn3_6t{($t#0}J+_ZE{%%2otwBBI>hk^qiVlk!bVgPi+e{bY&$-RL"
    b"NF9Zl92&eFF@RcF&JhiiqSS7+0^_A_v2@BaVS!=+v_hPI<=U}B2|pJqAG5hapvre=-cvV|H6e~<!#RhQG<93=LuM4paV+^|K{W}_"
    b"gL99~!w*Ofzv*okW<!dArf<4ls)<!cN#O#R{GDhkpl^5<fZ(A^&ck3;Ej5~VQ1bJqUn9S<<$^qt9iVT#`wlUeZG<O}EYxIgdk{46"
    b")14ie449>?)mTUN?2^f^;gipIzK);2AstCcINw$u2sVRGf<A`VH!%WicAaeBOdMN-AIC)kC_2GKQzCCzV8rj38UNauV2fe_AEDgg"
    b"F}|c4Uc^s>U70%28HdPmm`rWy`>U#!)^N&45a#eOJCa#uS4yRs@pEedS>FY9%h?2*4_)dWkfG_*w!NRN=n}S*JmhbJsvQ0eTJ2&9"
    b"HQE4MkRwbHUc@;l`KtgZpn%r5keEr>+0#3O0rV7%pt+yD<9-=1qQ}ZXn3gXmJA+f41WNbBI&wi>8fl}zc<cpifk!}Ceb(#PQW&}i"
    b"q?6&ZskJjFL!6sO@~kdvxy05Rvo<1HNbbRcBv_f8%0RI{dvP_5W_>=UaH%>SkH-DG7&9Ab{xUx_6JR8pm_+FU22CP1&8R4vvtPSM"
    b"nJ(+oKmnvSK$Y27p9H7G@_as1DB!~S?6<Lc69bn(eB!^pBySJRVJMjusc$=NC&Di;i6SRyxsGDg(ni%QO4|?twM+NJ+qliooFm=P"
    b"4V|}xXmtr<`vZ;}m3i?nHJ2$J{9t!V(2K5ruURsqO&~C!KgV9%cECfm;^1FI3CMs|=iDL08EBmj<xqDVrUR5E)%O%{LH;Xfm8dn&"
    b"=yprQK}jlT>-HK=AU1WFX`5Xb4l2?_32Z+k*fU18({_psTFSn(>MDH%@>Ijoo&m$Xc4-E~@lKUqPSyXW0(TCiwB=2enT+DT+q_;l"
    b"V6P`c0PiFrTh?S%FTV4YR;nr{3N9&PFc}G+4rzecof{YE?>l(Ln7nM+grcFF)|z^;)Y3Xjkadas`g?~yyNj(Z#vm??oP9baGdf>m"
    b"FpEvo;EPsZLuL<fyAV-kI&N1ggDyfh%gBq<r!nW%04YCN4e0-e{M+632SS;hMqcOAGz8P2>+xR9X;NBo#TDBD*)a(B<B&F0>|(Z6"
    b";Xnio1vTr3X@pCrWgY{2A5FB|78EU#d64xiUFYTT=N+F`!Vwa^oO^(kX}kUs1klO~_RE4Az#z~7VeWoPme4Rvdm^MF-q?dE2q&6K"
    b")SIiU(Zrum$6BYg62y3!G?RierZy`!xKAHcY#dCjp~4}UnLQv!elt(Fu#@GWy%dKu>ojHrSGmW$qsL&g{#PQ77GS7+vyU#!P3FV|"
    b"6UhA+cq4RY7EeLoY8=tctl;@VK826*eH)ewmFy~}w!oh+pf#cIBQ_;6Z47*DVk^4Gq-)s85}sNI#_VMFv88O7>s4JPJjOZM?H8E?"
    b"Uua}g$#$mFai{6}Pa<gMz;49rJn(j^=NC-7064#8t1qxmcTVuT4yJsGDb(E5LvzjAai+3_BKY8-mxGPvCY&Hx=s#O%==KUstWmlK"
    b"WYP+y>L6kKja)_|2CkWc5>_k=ZhY=$C7NWaiknk9JC#21Os&5~JymW1nBVO+5iSeWU!A|lEyCqM-jTP@Q(EO+@+LkBb=5ly`e@Ud"
    b"^H+VDqzuA_Db~axtpoNloSY0-ln3b~VD|lrkSn)9^uIe~9Sx0avtmR8tnf~epN7{ic{pWu3YvkUUw)bdVRL({nQy*b_qG+-UBWx3"
    b"5oXw3f&q^8jkbH+xUp0j>`YSf@wa8)n!R6~Y!nkvA44&gymY=Wc@NGZvpz{(x?4U6v`wW7*b7$5qV>7`R7Mp<GOGRJIAut7S%IRb"
    b"n7zH)fPjzE#cmG$9#0AdWK_s_I}V)Ur&nmz&z0`tTS>;^m&0r9riFjQFCl8NQprhj&}+i`U8b1`jmGcMTawm1UV}oMes+rg^i4$B"
    b"So#YBO?U|Vybye!jcjN4AVYj@<ERT6QqejCAA623%38NCQh3sE?J5xD9%rV(*6Mlk0|kg@MXMJB)GO;P{J>oj3kcP9GL7HMHOnf&"
    b"y}{~mA#;}cfgQ6`e@prBpR3;Nl!sk~6ycOto|uxlux9DUK?mTTd@v@31-3dmh7X7lxAJ&YC|lX06wj%)r+Tz8s<2`$>!I@!S7#@*"
    b"9_ZJ&+?1wsZy%K}@kJon125N*1+yP;6pHDy>1H~(2c%l5B#R7G8(H=_>XKkPqa#9^RQ0ott*0sR;{IWVZLy~_t?V~LUZf=c6HFyN"
    b"R585^&l6u^wy5L{RKe+!>*c8DvCq`Quji9Zyv@Xm!EZ;)krZn%Q|Zd9@s<PMXvZhmIw0av;&`4Pk*N~VN!b=()o~kOo$E*XG6<<T"
    b"aN=wa_dR|OmvyD_py#R>>}#J2coDv%MH0QfqsgY!o|k%%%D_2;+@!y`Chi0hk@@HY;9mStn8yp;nYgGOk1ZM-IIk-(T7;d|SN)vt"
    b"T5XwWGnA}F=JuYuHn?zG%;#%j$>aHXFdX7FTH${H^QslyY%*R-1wq}aOH%R8VkCNV9w%L`<GRWaDuk3?W_($g;BIzhmrY$SZWWK~"
    b"q|qSQG$){}C-RF@qU-x<MDQ!3CHdd;XsStmr=V(K((YjyDC>EkUAz>+#8dFU;^^agIN{3uhwbK5IOV*%-&nH}1Nxqd_9SKDEfy;*"
    b"-Byf;K36<(-G!A<Z23GgD_UbT`0&J|&e6^a`$-&U!x^bk3dbZ5s<8&JLoZAHE8EL~@k2?5U<*nh_vQQBFF?U%A*foAO-K}#w6o4K"
    b"O>RV6ADO*BH1UOqb*qW^s~um0t=Y`2F<|3oPq=!A4s}J9?5v%TzM%hC2Aa|G&e&*F4HBNr{;kR>Iw(u$WUzp!3NF3{g%PZC6XQFA"
    b"M<zNOaJ$#SV3+xi?f68%)48`kH*Ny4)qJq$#X$@Br0Lc-37s)tx${c(5>?YlS(*ex*Z&uKGejvrl{AFW2rW5B|09d*q~cB?uUxjw"
    b"y0%^^yvG`TEW&x`TYV#eWz*l!ihTY4)&eS?dqAY>n%NazWI<<Pr4ex87?p^$sId&5%q-{V=)J*yK|NjtY^H~otTkA=^1Ksf9D;Vl"
    b"N4lDkZsRDnk|g0e(^>t6<Xl}54jS_x^wT=d+Hi^MUd8bgV0_EVY5CtB?(#L?ZB=IAEQKLz0CRr%zZ45{e-SFNbpWPb@>CFIqwIRQ"
    b"TUZDmNW&wPP4t8n);5=;beyACO<-y9^#g9G!N@=qMc<^THLJtI2v@0sr(RL*MtLsz!1jZkU*pBhqvs94LA>QM>o?jLBjfSpna+xl"
    b"d_fa8cuj5Z22D1Y?m!?4-_m2v+aoBiH?nnSHd-ny&EjkyrUgC@RP-S5qQJ@?bld^8VW$nD#bY-dg4owqN2u_$O<sAoC`S4S?kJ}x"
    b"0-djS=W9z>14!jJB-R=1D@42CMnH63Kq>^_vIU4)E^dVPYSK|`XN$F0LWwXGgv)b1sbDwwwuSn9VebYW_fb<J4y9ZhTUPJ0nCK{B"
    b"(x7xd`ruKGGZhnVhInwF45=G!4#i84N|Agx#Dw>4Yq>@eve38wVjKDy17=05$Jx}5KC!6FBRg~cAp0{BU%~lW$SEl6$<39k+Rx5f"
    b"A@-F5J3F%X=IFohuJzG<8sIuRxRt#BDb;VAy$VqE)2g`g|6Y|Cz$DMhf!u;;MFHeO3x(+N4p!L<hDN?|JvH3u<z?CiijAG1p^pK9"
    b"t031xyKFU44`IK`g7>?>E^-j5G(7V+&mHaVJy#h153mzKOUHz16#{pEI6^$j#`|YAlj!#&Z9d=88_J;Z!OB(%Ek@vK-UXP7{LpQ{"
    b"m}WK!8b4-{T_@bR9=nn1Fmy~C*ZxVlOUfXhng-$tHkxd})_;Epjy!iUK3fNET;0>d2y;|u;k6ytDlK)zI6Dl|Cwkr|X|VNe(mHk_"
    b"(5qw{*z=2hG4h`@`^U%*mpSb?jwvwp68?Kbkg~&aJ2_%%$S>SCEylW2YFrN6z+adl1*7AMS3|tN1)qlziQZa0%4$vYak6G{yn`l@"
    b"CY*60|87qwI+X_*MJwCgGxCTEXPv!h3S&4<lh>M=AWUv#Cs1A#yQ15XT7K4wuNR)%1ARRL>BJiq_M-VH_$QyqtJJ)8ux*sGCyi4p"
    b"5HNdxG4*$?w~tj3=$jdkAKh=DVtJBvwG3#`u|AC4r(TvuE4kEf(go4DdG0Kw%K*USSs9*^ua#o*ATOX8f4x>b#&PuQX$ItW80`k@"
    b"Izh-3&%SPGDv`D#72-oycg45u<RarTB+Ue{k)jq%V|3Jt0LAo)RHsVR)J^*c103F|+W`K;sS})4ZtZd#O83j((L)60ixZ>JWmR>N"
    b"cE`#A^)wMNGRbfI3g$;)umd1Rz^=}f^QUicfzfd0NM<i~`yLqQu6{V^ezh8+Fl;L4MW8-BL;3}!9mavek8sy@(sxnVz${c*EVp5K"
    b"J<F3Rz4DLt|J0leo~zBn9Z#EhmlR#NKf91Vg>T)3N{2doRf(KOKV|-ZdDWnxi)Hqfi77q+vV+t+%my|==Q0wMo5VfHZrWM%y2P8l"
    b"3pG%8LZ7@%&)A>4N>UO~rkZA0F)Z1$7MDQMs2$(p?(Ezv0s<(5R*-&Ho4uT{{ee6&#NUq3Yp{o#v7*bD8RaOG8&I6H$$~2e9SPCC"
    b"-qmpx&BWB?9~={ne=A5~>Xu?Y82mS`PSq8G9&+E9AVv$jzR$md-W@?#A10x(0~H1xdCeZeYr`E%fDx>6*LYBX`{3=Pk6q)ulq5dX"
    b";(ZXT>HIf!KnY8Gm&+=|_0xR^1Zw}X(@6Y?6AXW%Rae2ryKY0Ode{V_V~Fij)7>IA)jPFQIR@d;9ZWbyR$DMv+S7Hgu@N>5zSC5|"
    b"E*x+ge=RT5of-uyo;a3cnvglc+qG<UHJ<-@zU693Cy`GB9l=u?JIOXk#OMnWu~&Nf-X`JNctLiniSUV&Ar#R$5iVHcPP~WLU1YZ;"
    b"9GR11?QM^jgO_;3e$VzK?Dq+e#kYLj=#aesNGiyNle<P=5SX>`DY4SK!FDUmX}Jw-v-FzGzHXUz8EtZBnOHNP75Kcs!~mAf=(vv5"
    b"1g5hFbxsn-x<GR0ihNn{z9eA%D#OzS`b>1gy1Gp3gJ`*uYom<p?=>E}&H~jIQVKP@;e+_SHVv=abdv$C#}5qMV@jud)|B>@^?6G;"
    b"{B!<Hua<9HTRsp52C1qiz4iUcAoXTQc1syWyj3t<QoiTE$Ch|DEBJECBhWV|feZm8X(XWXND4t!@hK2A@KJgI_~x-Y_%L{e^&L|I"
    b"R*!m4?C4qwp&`=@<K}vUSR1BnIArvgq9G2wyjQme*N#EK$g;v|UjSGkI8y&!tDfHu`i)U06;V%lvmt#i0TK1f59Ad0^g>d+Tk9X@"
    b"ax|oSUW1_eOKrur98hT~qvJ?~qS#Cm(?X{vvs7Wl<k;gUq|qkZ$d?NZ1tYF!*l@wi)NOLH!V7u8(?_EfTHn&BggC`doD>gqk&q05"
    b"Z<c_Ei`eqax{;>N`m|ybDG=vt$#MH0ivC*RY8ZH?FPZBQm5HU$_jQaRg@zbn$^IgbvQTG#y92P6!Y1WGPM^kf6<q3IBt13&Je=wp"
    b"$o$1Gyv!`Pd1mmLJef%SFg$y+wj%Gt5lF1yN$PLpUC&QaapkJDJv;}^KE9c1BfXMlgbvpk&&#uOAOQ%7qG1kda^@&Fz>?@W(Y8YO"
    b"f$#ti{b8E2|6nQE`{XnO!W{PGd|Wv9cD{Bv1w@cXAJ81Ha4LLd)-|V8aCs3W^V=>aH<`~C4PPV>g6Hw}OcgR{ZtIQWmGwf0Cz&dI"
    b"3(+2%19lc*akkEd|9)S-MbgHm$RpN>sZa+*e<infcBZyAqcMN_Hx{P!zub%!e_<U@YT#7kct{}?T%~K>z!E|WL>dF-G8#y(Nij6p"
    b"2MG}~bQhWb4I)i9#a<8_(lXH3Z~G@FV|JX_4(b$_<I(xH0Y~Tmuu{y@$SfOMOaUNMT13o0n9qqK$}%UX#$hWQWdu?EG<@NN(&nHS"
    b"`xk)Yf}^>ck1PfEZeenSc@m5LkhWKc`9)hc$xMAtrrVZI3a1k-DCxOy+b>!@cj#}_Wu_(hmB|dUJr~Vp&FM(0f4!rwGXA>px0iU*"
    b"PYieUEvyS@RdJALFo-l46>id;wV~efl6v|**Sy>NIt2XY^2)Mw;5mHNrRO4T|3qKYsy^?~q@Q9KCvbO$)ko=mq(L6ovpheIy)Bxu"
    b"rp3}FhAkedgatqWUx2ewg{``g(;3_@KBfBYqt4bUDpP%z%jnj!*pv<kxdg6-$fgj|%sIw96DN3>FY;B3jde`dZCFyUPql9l0+T9A"
    b"@<2~nFm&g(W$%xVtMhdaED0hl%R51H#j8s~=*c_eeHm?)*lQ2h_Q8vm4&!1?s;IWdf&lF(k(Vf)99J3hbOgWamQBBo(D$$_yL<Tp"
    b"r{5y!8FGQDm#uf90*k!Qr_?s^JQ*(T)FK$ayf-2{5Vbeq3)hH}<ju@OU`La#-GujxN#>PAkiw@_2K^+2iVsZL17)Xh9%a&wYa&cd"
    b"S}E`6?ilB<YRKiS*}Bl2sL->@^&D6YTY~`6vy?@(8zNwLrt~ubw=gujlE&~-EWZ6>X(BkvCpU5Sl9!|$14PseAB>Z+qYOZ|#2}h="
    b"##_@%701Dtzzrj3${S>WpT2)*#@>@RGMn|-=s7EwtxXo?K1v#m^-cqgt3c8u&11nFA{pa>rZ>>l7=_s)xJw*k{NAFH8X8iXGKCt*"
    b"Bxc4(etU1ko!mNYfgO>~nvWJ)WAu<v(~Rt;vQJ#B-qO9)6IS{*S6FlXB!C;`;Po4tBG}{FncL>3t;xnI+AKddb34fIV~9er+ix)}"
    b"W}%h-Lxrllp8yjWrh$P`c+OrXiC*iH=Nh;#3fF#;pNpESwFwi-uVn_M+25i%w<Ok1fE>Hk0+oTKvPe3*t38mS{=rg&*-`(i!&7N}"
    b"60H~kz`olJV9Wy>6R66mO{VrH$fT*PPs0mkJf<kNBsev8X54NC)AaARP3-jQCZ?Ma#(4-uwOdwb%t#}hqlfjfx}W-W@pat<2D*Ij"
    b"r}^78NtD!>wNH$CHZm#C>|{hk@*A!YeIb_1I~W}aIAP9aZ*qm(0kQk*Zra^i06)*&M0h6zfR|AhsmoDexXrGmpMt!Vp`qG*Ukj$i"
    b"ENXnI9=83+WafmY5^$$jMcx(+_@Bql1jCT%S%}ne^cgH`=>Jt8_!5ViJ;$yu7ArC_MGn;tKWx2)mfe{ieGp}*3*$)a;V#diNj0PU"
    b"$Y6<l83;v=G)^h^v=4-}GBV45lLE@SJe`!>)F8XPk*Yb0%iTJ7QmRLCr0~)sAqXKLB(Z@C0pR!$+4pNm67_AM8i7VhZH!GG$>91}"
    b"go>cJsrIqbtxdjqv0vst;WjT@<q;*mGb?e1cwQ$qY?02Uw#}p$uSQ&`cJ{Xt8~wbGJqT{c%=TcLz8xIS0Z^T|rQ;ZTxlJ$-^iNjM"
    b">8d%z0lmN}UxpA)w6o6p96=q%P2YVd=_qoRGvD?_?h@Ufg#qOqL0$L>Jr8?-`Z}&-d}xusq251>%-(kfWb^qL*fN(2*U2K31#BAM"
    b"O3tp1Q%xt7lhTe~r64%)lGnDfvaN8~KrIj{yr;BVTt`#-Fs1&XP|UJ%xQN8luk*H(qx8~F-!6gFFX|#<g&L6WooPdrL~3qnBVKOE"
    b"xb8!{Cr{hKL}cMz4nVNN$S{*@QV{WB<aN>%)-^d^(uKM@!UWo5o<y2Y>`A%c9{?cvEhh}&!E-Wey0)>~D>xLbK5(kB6V*=ws!s<K"
    b"{3(}`%^f(OtGWfbX+dl`S)+^oJoFD{GhzRWZ{I;|YY?UsLqN?V>xyccww;Ygw)q4`tsw4m6X@?)B)0xZf28!3?==pTPG4LNu6hgB"
    b"ttNF$TGrrUw-K!%aTS=+=(Yb@=bO=PWm`s<@>r#6REsijWpNN&#PY6F0HKBUj6fPyywKJ-eGfn29am!bJ=F&VQn6>|ba&Bq19fz+"
    b"uOwjLoUwy+5du6R@o@YMADeg#<KE8U%?;b{#;cHw16F9knpZ(YWJulwiH$%g@PZ5In%<Xz?RcA)^3<NVR*X8Ro-Iv7dk@9fpi4h*"
    b"(>JCHwGw}!tu<Z9k45309YL_<ZZ>)tq8QT`7!2-uy@-!BBOUt;`jck3>jID$$%BfZkv-3JMWq2p`u0F~7wd$T(6q3?2R=NnIB`|Q"
    b"zf3G1)XFU5!i6i}E6vc`HNF`w(T({P?{;9jT_ZH`ucgxr#6WtOcD_6|$Eq0;oC{G(@18)#+TT?VG-zxQ9UM9gSLVs!RDO7+8iP33"
    b"GF9vflPZv*JudU*0oje6Lr~W3@3_M~kB`nBe!pi=bDz8C&GE>bdI-Yd(QZP3k2(?-03t0xfWp4&*@&D>RwOzi^QOXY5|Gj(q)q2W"
    b"Kn219V8#alSZkC9?7eRPNq7?e|Fsal08u70(abPWD#>&edq^>UPuo)dy6;M3qSxG8{}P~}=#-~eo|@Hk%q@K9GcE=Cx;Kaqk^{R9"
    b"Ik{l4l;m!<LW}9rhn7SxkJ(MyAJH8S-o9kYqAn3@NJ6_JZ3ul#6705?_cA50xT?5O^8mY<!~}ses`$WB|2BUIuTxs6NPZvMkvZ2y"
    b"9K0S|SulBn;`bksH9C3M4q?aKIs)rAXw2XtY}#gLWpOBK!53G*(HJgjd|JU4Pl;`-Mkr%3NVLH=)sK`5fC0QtS5g87b(zM4(on=2"
    b")|B>kzi}A9cRq026YLp#)N~tEh#o>gsFj!}#gmtJHuECGqgKEmglmSEJeZqrF<7{fX@FcMNjageb))@$YzXn@7k3!vix|x-Q6tsY"
    b"eVB3Gu;*B|HsWHa_Qe60C?Q3I|MgZE7cwm-8I)OdN|^%tj5>!M4%QSukIUCj3be`c%BgvrmGoT5!5ddTvrxgqae+7~y5Un$K&pqO"
    b"x4kZyt%WA$)~nXMD0foSanHYpz#PG@7iEj|lAFop@^<-~blMlm4WH5}wiB-WV=ga?8T$8EEUiyw5sJVL@iVaNRUraQ6-m5hwxyRl"
    b"q1p(tF6I1{GL<%=6k?_mCPvNTkY7`C3!Q21$SuDw_g`caT-WPYVdk3?w?~DN(`+vcOqQQO^$`BxYw1ZR^}wb@Z86%66h@`oPo$qJ"
    b"rNH~-$E|zTSyXEmCj&L3=}9@7boYEsO!LQS&Qgrq=^T_^sfZ*%baPl8E>Is0Pye4lDp?KlGVOV#Lz35X?xs{VV<kI|2LiBBgRs%M"
    b"X;t^QnQQdStT>Cjyzp4p?%>(M?DG_Yb7W-4=6ghEZjioTnbh^#Q7ql~t1kIh?=vVgt!Lb`e(}E3*+g6MhUeDz$R(Pj>9C#4Y@!$L"
    b"`c~-Ie>TdFp!}SZXb(^YFp{dMgP!NFQ10uv1#Zpxl%)K*dnaqbwaoQ|mrGTfw?8bkqaujp^7RpjXJsUGuq|1urkk%*8&qJk42$h$"
    b"0~Gc#Ql*=}>;0@nGoeuI4V!)ecY~z04&QnHC(I|>&nFlI-VSk&XP5L=FN)9HPK{;H5{+MEBaPLmW6<KLNCzm34|;#b;e5z>gUGZ@"
    b"TWm{>WT+SJQOred?thC13k0eDbL5B%-mE+Ac?^t}=tCtEz?$lvZTw}S&Rx7W{b)5ra@);IACRtWdu}X@#lN{i)Ilk(aNYQKAlPll"
    b"(mPGh+JNCz2DQkYjmow^5mNNf&Yj;$J?W)gq9^vk7nQDI7Y9ujoqrAAEQNPjg^f_7<~lt+#_oA5#)EWJI8c1KIh4@pC^bw^y;0v-"
    b"2_4rz+WnE(ECTuM7{ZNra68gNdB_qELm9=}QY}ntNTYcRDkl@X)MopqjvqXbw7=CyHft*B(!#VWjE^Q5i?n$6a0fu_#bKj;%2&vj"
    b"f5VF0@ImG^twuQrX0t4isD**x$I-;~^ndWN2GQX9X0!Uu9u+}Q+bwS%6x?vzr9DGE`|3qA6`_xFUzQ%43u~scmYZ)ho%Lwy$ia(="
    b"*f9#CTFguz*aV2z+e2I+t-6Z|mxEM-sqBvq;A-Qm)9~ednBqvfzB#i{&qgRYS9Sr$iywY$YvP?yoUIH*jquaE2FMr(A7Z#ov?|Mx"
    b"N;!VKc6(M0QHV%Q9!bF|4gJ77qt?XrMUFgB|HQiEFziLM1HOAcqJP+l#_Vhkb7i~&ymrUV(_#Jy8cTBqOLU#<6|plGa|Enlb<ABp"
    b"z(mC9XLw{EYU-JHXVFsdch%S;3_+;p{nEm_t)IY?Za#*XH)4^dmz-VaI{wlm8z7A)z8JGRx=L|97@TjviA!c=W!j*=(H+Ukba$-9"
    b"fGP+NBGi%;d4vfQD05U_ob)J8zV$y11;Y2yAMoC$$+w#Be@{l$jJf{Yfx@*U0`(xzT!Mf1Acg%}V|5&}uZuF6HiE6vE!vHji@CMI"
    b"%N#nccddn3S?)3LAD=aJ{e6dGb+kK@P22r<{uBS5fDSzh8<9|Aa?Bg2Gdrld7n}ImHCq2PRwPqiTXSnYQv{Z%g$DgGErK^aVt05X"
    b"|4IAe;WoMA*Z(2Z6jb_Cyk<xxJ``3oo_)~7&eOJ~egHYL+g_pl&<S(ic0GqEK!%$%i%3gY0tsj&h81b{mU^EReD9GRZ@SL7hHj7R"
    b"57hyS#`2z{+%5Q<aD4dj{*?h=Rg4$Hg3Fg9hZ!$1{#TEG*lSTpHs8OaR_D~Kh<E)opIL*}^Hzt#!oq7|$*h}}orc_ITvm)l3iq0}"
    b"e$(|MyW>$veoNP%7YH6-L!y-IxPyawfu!UZ*bbK_LG@x%lEAH?5OjTb{$A0DvV&G8zx>tyIxZ#%UNK`p+iBjPswQFP8exadGwZwO"
    b"UbGy}ru%4)kfTAD<SkeRZ7GmHf|9`SIsH_o5xOS4oi8c#6gq>u^M;EmC_&l&Q+&73Px^K!6Z<{XW4O3Wk-F9?Ae~&dCE3mgqv?VO"
    b"hw;USmhiqJV#;6>bv=ZeX_sj<+!-rD*?2DTFt<QMg6iUdSCmFBmK_pNz8F#{@^nLzqczS$utshV4mTqQ5z;H|6W?+i#ACr>j==V?"
    b"gp%`VX&5G3a?|(wUd#a~gz#|`d8j)ED;-7_){8z74Ix~&8Rw8A-~LG=!ix3x$Tg2hQ*g=EK}D}s$VjOVbM|Mkgf{#57&D=ZF{Q(z"
    b"wa24fFx}9|Qjf``*SA2{!iK&B>f%k%pSSNu)|<rDQM<+ncv^07HX)6J^mG>opu4p+&n@@`PEqEgSKb{J5R=FhRsf{walN<B+eEwz"
    b"lNy5=mH^Ig(amM=ij%gp0|(a8QziVV&Kocj?*~uw%A=7A$_puXCMY#DRy?SLNI}=OxGhd9-q{oma&iDeYVtHdb}G7qN`12aH;i@P"
    b"zb|!9@gNvMfBza0Y!sH&!tifHbQF!e{9bCikG{JP+Gjp1BjiPb771d@Lhgib%TJ0b0h$$t2mjCKUttzIlAt^6i~;!^Fup_x?q4Yr"
    b"pynb48u@>>RFc0{pl&NX@ix!bb0`1kckDhCk>h$DePpsPcGKbAs1|$N4CE*wSG%aXUfRN(m|1Q*0dlVq8=!giH@?B`?^ezACY!Rw"
    b"#M}ExK|H^Kkb_~-=kYYl`8?w1Q%5~&AVP~Y?TJ9R6v0jr?!wkim97l&L~qfs9U^!Bee=RLRNZ+6@UWrX+rLEM&rXYxUxxAetk~^?"
    b"3%Go#L=8g~`sq(}+jp+=lS=q`AoS}p`1Rye6vC9jJnlogK#(r3FoA1@?3pB(3uAe#HVMNDXhR-_7aY@ohw=3juCCvE<FUf(Z{;{D"
    b"bPclpUfTR9lAF>!dE~jyOxMI#*1V@vOada>c*PNpI{&zS;3e3o>-0O>g}8~Enkenm^_X+Zyvp~I&H!gX*JJ<6+{8C)N4nCs|3F1q"
    b"bKM_CtMTeAEH8<zmYG(P;v0!)TIxHKH>$=wUc32AN9e2I6E~p#^j&DOX+8W4%XYpv`;K_6GPY8#DP)k-V6>Fw&-Zo6E<iQJ6X&3h"
    b"{Oj30P3@8Q2cybIwflR^^(ew?W%98Njw10Q6Jr(+box7XtGvkpJ}w3cdmM#{p+b^IQYI%hLOK$)=eDLDZ~suA;j3i$1ZfMW>F!s@"
    b"h(AI3!>;Qd3Vl%wDmrIdQCQ+VcKosIrJo9){m1Gg<Z3R88T6a<bg*|l+(xNb^zZc5@{AmD`ySe{;jE7w`h<M>B9d1`%OZeVv(kR0"
    b"mfaes8RojSWVU0n(VqHc6>LXD!|1Al0oC<&ApIp;?A@A&wOepq<K0Q?5ypCWD-^S($PUcjzxMyI8T>-bPh8o-A`&;Z*a{+xWLeiX"
    b"V2|t@C_J}$STujS5KQY`i<i}}-fd^{g8ma^=87lSn)Cd+S@ytmTxO!P5PX2wvviEzVjmgdlH-oEcFYTTduzI921(1wuRlza^`G;%"
    b"8D{KP2ra)r^Vq}(IBy1vpxF?)BXr6cd<^Fx4$a!MautxEpv4fDQ-za2iL>x0*k!jd{)MS;X>=~nkfsgk|7hRg`+14~=s$2=n{6(d"
    b"l@XnH*Y)$Jg8IsY>{CI@+&wzTZm|h2)s&u!C~XH}zrD|;Z^zqsG+t>n&5qZN=dzuZ0MJV}%gUWW*4SIG#D8-gW;8MFkbf=284oJK"
    b"+QO#_Z>qNmX2rD?fg?F{HWusSMX~(1*~=vmtY3A<R4$>K<k)bFa|<1$AW{>q>fX=^IkahiuSU@)t6&n=egd;m>J9R7kZe<mZeQ{E"
    b"BR|FDRed_{wLEZr&HOiTm1%X_`DrI*=M?9<fC1099xYCmn!pR6eGXAO%z6Ni!l2xkp~EEdBPfwwKA-hMY~%d)ylwG&gcuw>Cq}`m"
    b";E<lShs|R@3iwglAL?7IwfN&D3O0hwGBBVOxdrb599)g3*R&)tqsuzflJgrJM^Le#3WW>&PH?I3?dkXPxW}ygNSH^6>W3nabv+t}"
    b"?0h+gGdMF~fol`Qr4pz7I9^mPLg3_Z3_R7@z=@KNTzlhYLga3D-UnRV+=yrO^>hZI>?pWRA39w8N^#*kau|x>J{PU>X#IuIFC2xo"
    b"W;oh$)&zJjx?r{I$5EJ7bM$6Si$2GMMOOopUZ1&VoQ50Ck0^kN!ymk~OVzTDejH4v7XzuuLgyPW$E;?HCG)I`Q#_xq9sUv?(bcQW"
    b"tjhsoR%S>ZV`uIB*b%E)=2S(C*(fGuJ;S#DFs2WUB!xuXbtWn#Gf}-qg)U~n+-eczg4OY=)C2(2P_}<$9si4@DBcB{&qN@;+qb52"
    b"*CO~Bs6EJLivC90`#(2Cu9}wnea{Rkj-C?(p$`x)&zEq|!p7EKP!(2mL8S^vJ5>|Pv4@K#u;>2B6J6{}sLEQ~GDkJinV!TL$oM=K"
    b"z_y#TNN578N8?9+_nhMq;&08!9ai4mP<EWZ-^(OrQxmpU9Q+Rl%Kjupm~{+L21g2VZ~qclZWaQg0wzoeNc`bDXXVYf2$AA|#<0DH"
    b"K=)8Uq^3y<3;?4cU2bpL-FFHb#s7ryR%SFbKRXhz0AFP$-{Nb8-ow<)#mzrUyU`nx)5jKX68*wNw2L&vgdygG<0=yK;5@YJEhSN-"
    b"{az=4nA%H~UK-k@5x3`0)&{bUm73h)mvR6it)SwtWkt=t_9~5rdwgKlN1(9^!`^euTE@CHK`a~K16TsXq$v9`HSX`21wEt2@(IRx"
    b"Sp@L$_}4Dlkb2CA7r5_3_^msyZ>OPpm6c4^eGJ;Emm>>@9r024CF=4%>F-h)uYJeV;G@5DqV@Xdr|qSDui#hDP0|#HRGQMtw)oJv"
    b"v2-$dWFBW}(6!ZumdZQZWnt(O17yJ8Xf9QQ0#F?`O|7pzrUx?aMnORvD{ZQH#=C%DW=?dURqxpKOC?T58_yO*b1KGA)~U5|6DRe3"
    b"s_sUXy#Nl9P*?XtB8G=95qWvAL?M?B;NU^8FX|;RQklz>XmpuelV>FkeyjYYl_C5`)w;kBS*)aJ5;Geu$rNj`<8CB=*I>hW2UgXR"
    b"dg`P6XS~Sbt%~eh0HuAFh!w|?*?TVAWaZHLSaTqcPK>5dX9s4Y|MK_R;2Y){`IvZt#g?ho{Qm%s$wgu7b{d`R?*k7t#+!09u6bqQ"
    b"4irm-vwLcwpwcf33)93s(>VshK!-K41(2ed-rO9oN1-TqzC)4tik~FY?{YskIyjza66u^b=fBBrX}JzD12@$;>KRf%8_pa6Qu$&1"
    b"*d@Y<G68BD97RxRIeaH5pa&Qs(SPcKgty14a;A@#1$N$T>eRJp8=xJX0mbO`D#%NOf;O;_F#IObP2lr%pIVf5>R0}Q_sP<66pThg"
    b"50G#I`X0RMv$oJRoA36Ex#&Vga@DLQrV1+BU-SAndci5%#PClJ$S-%H|F4GM(N7T@$|dtco3_P*p<Qh0T|5{-8KIgw)=xG@xs`WY"
    b"j3YXTP$%-No|YM<l$mPsuxT`<ut4fK!P!B=6@T7M>mU-So(IZ?z0q|5DYy>(M8BR=00GFP59^gml!&6-vBYQl0ssI200dcD"
)


if __name__ == "__main__":
    main()
