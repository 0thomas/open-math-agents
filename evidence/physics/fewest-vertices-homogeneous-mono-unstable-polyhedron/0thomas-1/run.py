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
    return diameter <= 8 or height <= 5 or (height <= 8 and diameter == 9)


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


def radial_test(box=None, fallback=None, depth_cut=False, cut=362, earlier=False):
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
    if earlier:
        # Keep the first step from w in wider slabs. Beyond x=1 use
        # convexity on the segment from the centroid to that step.
        exlo = np.r_[lo, np.arange(L // 2) * (R // L) + R]
        exhi = exlo + (R // L)
        extma = np.minimum(np.outer(a[1:-1], exlo), np.outer(a[1:-1], exhi))
        cap = np.maximum(fallback, fallback_table9(np.maximum(prior9(), middle10())))
        U = []
        for X, Y in profile10():
            length = sqrt_up(X * X + Y * Y)
            U.append(ceil_div(norm * length + DIR * (a * X + b * Y), 2 * DIR))
        raw = np.maximum.reduce(U)
        e0 = ceil_div(raw[1:-1, None] - extma, b[1:-1, None]).min(axis=0)
        good = (e0 >= 0) & (exlo * N <= raw[-1]) & (-exhi * N <= raw[0])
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
        if earlier:
            top = np.minimum(
                e0,
                np.r_[
                    np.full(L // 2, 2 * R), y[-L:], ceil_div(exhi[-L // 2 :] * y[-1], R)
                ],
            )
            xx = np.r_[exlo[good], exhi[good]]
            zz = np.r_[top[good], top[good]]
            radius = bounded_norm(xx, zz)
            stop = 2 * N
            twice = np.outer(norm[:stop], radius) + DIR * (
                np.outer(a[:stop], xx) + np.outer(b[:stop], zz)
            )
            extra = ceil_div(twice.max(axis=1), 2 * DIR)
            h[:stop] = np.maximum(
                h[:stop], np.minimum(cap, np.maximum(fallback, extra))
            )
        elif fallback is not None:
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
    if k == 11:
        return (
            10000 * R**2 <= 165 * 165 * z
            and safe10(0, 100, 105, B)
            and safe10(100, 100, 210, B)
        )
    if k == 10:
        return inside10(B)
    if k == 9:
        return (
            100 * c * R <= 132 * z
            and 100 * e * R <= 42 * z
            and (200 * c + 100 * e) * R <= 270 * z
        )
    return near8(B)


def clean8(k, B):
    a, b, c, e = B
    if k in (2, 10):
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


def second8(B, L, steps=2):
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
    return steps8(steps, np.minimum(v, norm), norm).max(axis=1)


def envelope8(k, B, L=0):
    a, b, c, e = B
    if k == 11:
        return np.maximum.reduce(
            [endpoint8(7, x, y) for x in (a, c) for y in (b, e)] + [endpoint8(1, R, 0)]
        )
    if k == 10:
        base = endpoint8(4, R, 0)
        if L:
            base = np.minimum(base, np.maximum(endpoint8(2, R, 0), second8(B, L, 3)))
        return np.maximum(base, bound10(B))
    if k == 9:
        return np.maximum.reduce(
            [endpoint8(3, R, 0), reference10(B), boundarm11(B)]
            + [endpoint8(5, x, y) for x in (a, c) for y in (b, e)]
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


def test8(B, H, t, M, sector=False):
    # Return a positive integer only for a strict contradiction.
    # The first exit is the elementary one-direction cone comparison.
    j = W8 + V8 - t
    if not sector and H[j] * 3 < R:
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
    D = (0, 0, 0) if sector else deficits8(H[j - W8 : j + 1][::-1], 0, M)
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
    if k == 9 and node == -7:
        require(
            max(x * box[2] + y * box[3] for x, y in profile10()) < R * R, "step from w"
        )
        return 0
    if node == -2:
        require(inside8(k, box), "required position")
        return 0
    if k == 10 and node == -6:
        require(1000 * int(bound10(box)[140]) <= 333 * R, "five step extent")
        return 0
    if k == 10 and type(node) == int and -13 <= node <= -10:
        require(beneath10(box, bands10()[-node - 10]), "inside band")
        return 0
    if k == 10:
        L, M, D = node
        require(L in (24, 150, 450) and M in (30, 62, 122), "two-mark grid")
        joint11(initA(), box, (-64, 64), D, False, L, M)
        return 1
    t, L, M = node
    require(all(type(s) is int for s in (t, L, M)), "test type")
    require(0 <= t <= 40 and M in (30, 62, 122), "angular grid")
    require(
        L == 0 or (L == 24 and k == 2),
        "middle step",
    )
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


def fallback_table9(H):
    # Interpolate the exterior supports from -x+j*y/40 to -m*x+40*y.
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
        H = np.maximum(
            H,
            np.maximum.reduce([endpoint8(4, R, 0), prior9(), middle10(), boundarm11()]),
        )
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
    H = np.maximum(H, reference10(frame9(A)) if mode else middle10())
    H = np.maximum(H, boundarm11(frame9(A)) if mode else boundarm11())
    require(tryB9(pts, H, n), "triple integral")
    counters[2 + mode] += 1


# The earliest of four positions has a two-step budget. The three
# vertices of its upper envelope are expressed in the frame of p.
def profile10():
    return [(x * R // 100, y * R // 100) for x, y in [(92, 48), (130, 40), (135, 32)]]


@cache
def middle10():
    return np.maximum.reduce([radial8(2, x, y) for x, y in profile10()])


@lru_cache(1400)
def reference10(f):
    a, b, c, e = f
    require(0 <= a <= c <= R and 0 <= b <= e <= R // 2, "change of frame")
    H = I8 * 0
    for l, w in profile10():
        for x in (a, c):
            for y in (b, e):
                J = -40 * x + I8 * y
                K = -40 * y - I8 * x
                v = ceil_div(J * l + abs(K) * w, R)
                u = ceil_div(sqrt_up(x * x + y * y) * sqrt_up(l * l + w * w), R)
                require(u < 16 * R // 10, "early length product")
                D = vnorm((1600 + I8 * I8) * u * u)
                H = np.maximum(H, steps8(2, np.minimum(v, D), D))
    return H


def safe10(X, Y, C, B):
    # Minimum of 4*C*(C*(x*x+y*y)-R*(X*x+Y*y)) on a box.
    a, b, c, e = B

    def minv(l, r, w):
        if 2 * C * l <= w * R <= 2 * C * r:
            return -((w * R) ** 2)
        return min(4 * C * t * (C * t - w * R) for t in (l, r))

    return minv(a, c, X) + minv(b, e, Y) >= 0


def inside10(B):
    a, _, c, e = B
    return all(100 * x * R >= 92 * (x * x + e * e) for x in (a, c)) and all(
        safe10(*p, B)
        for p in [(100, 0, 135), (0, 100, 48), (40, 190, 128), (40, 25, 62)]
    )


def bound10(B):
    a, b, c, e = B
    return np.maximum.reduce([endpoint8(5, x, y) for x in (a, c) for y in (b, e)])


def bands10():
    return [
        (400, 370, 580, 275),
        (520, 330, 680, 215),
        (650, 253, 770, 123),
        (750, 143, 820, 43),
    ]


def beneath10(B, band):
    a, _, c, e = B
    A, E, C, F = band
    return (
        A * 10000 <= a
        and c <= C * 10000
        and e * (C - A) <= E * 10000 * (C - A) + (F - E) * (c - A * 10000)
    )


def radial_band10(box):
    """Separate four-step and five-step supports with common slab caps."""
    N, L, M, limit = (21, 250, 720, 17)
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

    h1 = np.maximum.reduce(
        [
            ceil_div(norm * sqrt_up(x * x + y * y) + DIR * (a * x + b * y), 2 * DIR)
            for x, y in box
        ]
    )

    def advance(h, steps):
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
        h = np.maximum(advance(h0, 4), advance(h1, 5))
        h[: 2 * N] = np.maximum(
            h[: 2 * N], radial_external11(a[: 2 * N], b[: 2 * N], norm[: 2 * N])
        )
        if 3 * h[0] < R * N:
            return iteration + 1
        new = section_bounds(h, a, b, L, M, False)
        y[-L:] = np.minimum(y[-L:], new)
    raise ValueError("radial test did not close")


# Radius in hundredths of the length of the first position.
DIST = 50
FAR = 30


# Five successive positions with remaining path lengths 1, 2, 3, 4, 4.
def initA():
    return (R, 0, 165 * R // 100, 105 * R // 100)


def rect11(B):
    a, b, c, e = B
    return [(x, y) for x in (a, c) for y in (b, e)]


def inv11(B):
    # interval in reciprocal coordinates, in units of R
    a, b, c, e = B

    def lo(x, y):
        return x * R * R // (x * x + y * y) if x else 0

    def hi(x, y):
        return ceil_div(x * R * R, x * x + y * y) if x else 0

    return (
        min(lo(a, e), lo(c, e)),
        min(lo(b, c), lo(e, c)),
        hi(min(c, max(a, b)), b),
        hi(min(e, max(b, a)), a),
    )


def clip11(A):
    x, y, z, t = A
    z = min(z, 210 * R // 100 - y)
    t = min(t, 210 * R // 100 - x)
    return (x, y, z, t) if x <= z and y <= t else None


def chop11(A, m):
    a, b, c, e = A
    e = min(e, ceil_div(m * c, 100), ceil_div(210 * R * m, 100 * (100 + m)))
    a = max(a, 100 * b // m)
    return clip11((a, b, c, e))


@lru_cache(2048)
def arm11(A, C):
    H = I8 * 0
    for x, y in rect11(A):
        J = I8 * np.where(I8 < 0, C[0], C[1])
        dot = ceil_div(J * y, 64) - 40 * x
        D = vnorm((1600 + I8 * I8) * (x * x + y * y))
        H = np.maximum(
            H,
            np.maximum(
                ceil_div(D + dot, 80),
                ceil_div(np.maximum(dot * 100 + D * DIST, dot * 172 + D * FAR), 4000),
            ),
        )
    return H


@lru_cache(1200)
def arm11x(A, C, m):
    a, b, c, e = A
    j = I8 * np.where(I8 < 0, C[0], C[1])
    H = I8 * 0
    z = vnorm((1600 + I8 * I8) * R * R)
    w = max(a, min(c, 210 * R // 100 - e))
    for x in {
        a,
        c,
        w,
        min(c, max(a, ceil_div(210 * R, 100 + m))),
        max(a, min(c, 100 * e // m)),
    }:
        y = min(e, 210 * R // 100 - x, ceil_div(m * x, 100)) + 2
        for v in [b, max(y, b)]:
            P = ceil_div(z * sqrt_up(x * x + v * v), R)
            dot = -40 * x + ceil_div(j * v, 64)
            H = np.maximum(
                H,
                np.maximum(
                    ceil_div(P + dot, 80),
                    ceil_div(
                        np.maximum(dot * 100 + P * DIST, dot * 172 + P * FAR), 4000
                    ),
                ),
            )
    return H


@lru_cache(1024)
def inf11(B):
    # bound y(U) from a section through x=0.999
    V = np.maximum.reduce(
        [endpoint8(4, R, 0), arm11(initA(), (-64, 64))]
        + [radial8(5, x, y) for x, y in rect11(B)]
    )
    m = next(
        (
            m
            for m in (12, 25, 40, 60, 80)
            if test8((R, m * R // 100, R, m * R // 100), V, 0, 62) > 0
        ),
        105,
    )
    return m


@lru_cache(1024)
def focus11(B):
    # two-step arc maximum in transverse radius at x=3/8.
    a, b, c, e = B
    require(a >= 0, "positive side of two-step arc")
    d = 3 * R // 8

    def invalid(x):
        w = x * x + b * b
        t = 2 * w - x * R
        return t > 0 and t * t > w * R * R

    if invalid(d):
        return None
    if invalid(a):
        if c <= d and invalid(c):
            return None
        l, r = a, d
        while l + 1 < r:
            m = (l + r) // 2
            if invalid(m):
                l = m
            else:
                r = m
        a = l
    if invalid(c):
        if a >= d and invalid(a):
            return None
        l, r = d, c
        while l + 1 < r:
            m = (l + r) // 2
            if invalid(m):
                r = m
            else:
                l = m
        c = r
    p = min(c, max(a, d))
    radius = ceil_div(R + sqrt_up(R * R + 8 * p * R), 4)
    e = min(e, sqrt_up(radius * radius - p * p))
    return (a, b, c, e) if a <= c and b <= e else None


def rb11(F):
    a, b, c, e = F
    c = min(c, (128 * R // 10 - 19 * b) // 4, (124 * R // 10 - 5 * b) // 8)
    e = min(e, (128 * R // 10 - 4 * a) // 19, (124 * R // 10 - 8 * a) // 5)
    if a > c or b > e:
        return None
    if 2 * R > c and (2 * R - c) ** 2 > c * c + e * e:
        return None
    return a, b, c, e


def clipF11(F):
    a, b, c, e = F
    a = max(a, R - ceil_div(e * e, 4 * R))
    if a > c:
        return None
    b = max(b, isqrt(max(0, 4 * R * (R - c))))
    if b > e:
        return None
    return rb11((a, b, c, e))


def split11(J, j):
    A, B, C = J
    d, f = C
    if j == 4:
        m = (d + f) // 2
        return [(A, B, (d, m)), (A, B, (m, f))]
    G = A if j < 2 else B
    k = j % 2
    m = (G[k] + G[k + 2]) // 2
    P = list(G)
    Q = list(G)
    P[k + 2] = m
    Q[k] = m
    if j < 2:
        return [(tuple(P), B, C), (tuple(Q), B, C)]
    return [(A, tuple(P), C), (A, tuple(Q), C)]


def support11(A, B, C):
    f = inv11(A)
    u, v = np.array(rect11(B), np.int64).T[:, None, :, None]
    pts = np.array([[x, y, 0, x * x + y * y] for x, y in rect11(f)], np.int64).T[
        :, :, None
    ]
    x, y, _, d = pts
    require(np.all(d < 2 * R**2), "first change of frame")
    H = np.maximum(endpoint8(1, R, 0), h55(pts, I8, 1600 + I8 * I8, 0))
    J = -40 * x + I8 * y
    T = -40 * y - I8 * x
    K = ceil_div(T * np.where(T < 0, C[0], C[1]), 64)
    dot = ceil_div(J[:, None, :] * u + K[:, None, :] * v, R)
    w = ceil_div(vnorm(d)[:, None, :] * vnorm(u * u + v * v), R)
    require(np.all(w < 17 * R // 10), "frame")
    D = vnorm((1600 + I8 * I8) * w * w)
    return pts, np.maximum(H, steps8(5, np.minimum(dot, D), D).max(axis=1))


def shapeP11(A, B, C):
    # w=(x,y) in U coordinates; p=(a,b) in w coordinates.
    f = inv11(A)
    u = []
    v = []
    s = []
    t = []
    for x, y in rect11(f):
        for a, b in rect11(B):
            for j in C:
                z = 64 * x * a + j * y * b
                w = 64 * y * a - j * x * b
                d = (x * x + y * y) * b * b * (64 * 64 - j * j)
                u.append(z)
                v.append(w)
                s.append(w * w + d)
                t.append(d)
    # y lower by the least abs(w) and independent out-of-plane lower estimate
    require(min(u) >= 0, "positive axial component")
    dl = max(0, min(v), -max(v))
    cross = min(t)
    vy = isqrt(dl**2 + cross) // (64 * R)
    uy = sqrt_up(max(s))
    if C[0] < 0 < C[1]:
        uy = max(
            uy,
            sqrt_up(max(map(abs, v)) ** 2 + (f[2] ** 2 + f[3] ** 2) * B[3] ** 2 * 4096),
        )
    upper = ceil_div(uy, 64 * R)
    Q = (min(u) // (64 * R), vy, ceil_div(max(u), 64 * R), upper)
    if not vy:
        return None, None
    c0 = max(-R, min(v) // (upper * 64 if min(v) >= 0 else vy * 64))
    c1 = min(R, ceil_div(max(v), vy * 64 if max(v) >= 0 else upper * 64))
    H = endpoint8(1, R, 0)
    for x, y in rect11(f):
        h = vnorm((1600 + I8 * I8) * (x * x + y * y))
        j = I8 * np.where(I8 < 0, c0, c1)
        H = np.maximum(H, steps8(4, np.minimum(h, -40 * x + ceil_div(y * j, R)), h))
    return Q, H


@lru_cache(1024)
def park11(B, L):
    return envelope8(10, B, L)


def proved11(A, F, C):
    H = shape11()
    for x, y in rect11(F):
        for u, v in rect11(A):
            X = x * u + C[0] * y * v // 64
            if (
                100 * X < H[0][0] * R * R
                or 100 * (x * u + ceil_div(C[1] * y * v, 64)) > H[-1][0] * R * R
            ):
                return False
            V = (x * x + y * y) * (u * u + v * v) - X * X
            for (a, b), (c, d) in pairwise(H):
                k = (b - d) * 100
                w = (c - a) * 100
                T = (c * b - a * d) * R * R - k * X
                if T < 0 or w * w * V > T * T:
                    return False
    return True


@lru_cache(1024)
def boundarm11(F=(R, 0, R, 0)):
    H = I8 * 0
    z = vnorm((1600 + I8 * I8) * R * R)
    for x, y in rect11(F):
        J = -40 * x + I8 * y
        K = abs(-40 * y - I8 * x)
        for u, v in shape11():
            a = R * u // 100
            b = R * v // 100
            D = ceil_div(sqrt_up(x * x + y * y) * sqrt_up(a * a + b * b), R)
            length = ceil_div(z * D, R)
            dot = ceil_div(J * a + K * b, R)
            H = np.maximum(
                H,
                np.maximum(
                    ceil_div(length + dot, 80),
                    ceil_div(
                        np.maximum(dot * 100 + length * DIST, dot * 172 + length * FAR),
                        4000,
                    ),
                ),
            )
    return H


def shape11():
    return [(60, 86), (145, 75), (190, 50)]


def radial_external11(a, b, norm):
    H = a * 0
    for q in (100, 165):
        x = q * R // 100
        y = 12 * q * R // 10000
        length = norm * sqrt_up(x * x + y * y)
        dot = a * x + b * y
        H = np.maximum(
            H,
            np.maximum(
                ceil_div(length + DIR * dot, 2 * DIR),
                np.maximum(
                    ceil_div(length * DIST, 100 * DIR) + dot,
                    ceil_div(length * FAR + 172 * DIR * dot, 100 * DIR),
                ),
            ),
        )
    return H


def H11(t):
    H = I8 * 0
    for q in (100, 165):
        x = q * R // 100
        y = t * q * R // 10000
        length = vnorm((1600 + I8 * I8) * (x * x + y * y))
        dot = -40 * x + abs(I8) * y
        H = np.maximum(
            H,
            np.maximum(
                ceil_div(length + dot, 80),
                ceil_div(
                    np.maximum(dot * 100 + length * DIST, dot * 172 + length * FAR),
                    4000,
                ),
            ),
        )
    return H


def radial_slope11(H):
    V = np.maximum.reduce([H, endpoint8(4, R, 0), arm11(initA(), (-64, 64))])
    b = 12 * R // 100
    require(test8((R, b, R, b), V, 0, 62) > 0, "initial slope")


def local11():
    # In the middle frame the earlier position can be restricted further
    # for the two radial tests, by applying the integral to it as a mark.
    for h in [
        ceil_div(endpoint8(4, R, 0) * 3590, 3465),
        np.maximum.reduce(
            [radial8(4, x, 100001 * R // 1000000) for x in [84 * R // 100, R]]
        ),
    ]:
        H = np.maximum.reduce(
            [h, endpoint8(4, R, 0), middle10(), prior9(), boundarm11()]
        )
        b = 6 * R // 10
        require(
            test8((b, b, R, b), H, 0, 62) > 0
            and test8((R, R // 5, R, R // 5), H, 0, 62) > 0,
            "near middle arm",
        )
    h = prior9()
    z = vnorm((1600 + I8 * I8) * R * R)
    for u, v in [(60, 60), (100, 60), (190, 38)]:
        a = u * R // 100
        b = v * R // 100
        length = ceil_div(z * sqrt_up(a * a + b * b), R)
        dot = abs(I8) * b - 40 * a
        h = np.maximum(
            h,
            np.maximum(
                ceil_div(length + dot, 80),
                ceil_div(
                    np.maximum(dot * 100 + length * DIST, dot * 172 + length * FAR),
                    4000,
                ),
            ),
        )
    return fallback_table9(h)


def sector11(A, B, C, h, k, M):
    # Use the same shear for the two half-domains and opposite
    # scalar transverse directions. Project the first vertex onto
    # the second direction before applying the one-sided bound.
    a, b, c, e = A
    require(C[1] < 0 and b > 0, "opposite projections")
    w = -C[1] * b // 64
    v = ceil_div(-C[0] * e, 64)
    require(test8(B, h, k, M, True) > 0, "positive sector")
    l = a - ceil_div(v * k, 40)
    r = c - w * k // 40
    h2 = np.r_[np.zeros(140, np.int64), h[40 - k : 141 - k][::-1]]
    require(test8((l, w, r, v), h2, 0, M, True) > 0, "negative sector")


def joint11(A, F, C, D, inner, L, M, tight=False):
    # A is the first position in the frame of w. For the outer
    # subdivision F is p in the frame of w. For the inner one F
    # is w in the frame of p, and B encloses its inverse.
    if inner:
        F = clipF11(F) if tight else rb11(F)
        B = inv11(F) if F else None
    else:
        if tight:
            F = focus11(F)
        B = F
    if not B or not clean8(2, B):
        require(D == -1, "unreachable pair")
        return
    m = inf11(B)
    A = chop11(A, m)
    if not A:
        require(D == -1, "empty first position")
        return
    if type(D) == list:
        j = D[0]
        if j in (-5, -6):
            require(len(D) == 2 and not tight and inner == (j == -6), "tightening")
            joint11(A, F, C, D[1], inner, L, M, True)
            return
        require(type(j) == int and 0 <= j <= 4 and len(D) == 3, "joint split")
        left, right = split11((A, F, C), j)
        joint11(*left, D[1], inner, L, M, tight)
        joint11(*right, D[2], inner, L, M, tight)
        return
    if D == -2:
        require(inner and proved11(A, F, C), "composed positions")
        return
    require(type(D) == int and D >= 0, "joint certificate")
    method, n = divmod(D, 50)
    require(method in (0, 1, 2, 3, 5) and n <= 40, "joint method")
    if method == 1:
        pts, H = support11(A, B, C)
        require(tryB9(pts, H, n), "second position as mark")
        return
    if method in (2, 3):
        Q, H = shapeP11(A, B, C)
        require(Q is not None, "projection away from axis")
        require(
            max(x * x + y * y for x, y in rect11(Q)) <= 3 * R * R, "later mark corners"
        )
        if method == 2:
            require(
                3 * int(np.maximum(bound10(Q), H)[140 - n]) < R, "later position cone"
            )
        else:
            pts = np.array(
                [[x, y, 0, x * x + y * y] for x, y in rect11(Q)], np.int64
            ).T[:, :, None]
            x, y, _, s = pts
            norm = vnorm((1600 + I8 * I8) * s)
            h = np.maximum(steps8(5, np.minimum(norm, -40 * x + I8 * y), norm), H)
            require(tryB9(pts, h, n), "later position as mark")
        return
    h = np.maximum(arm11x(A, C, m), park11(B, L))
    if method == 0:
        require(test8(B, h, n, M) > 0, "fourth position test")
    else:
        sector11(A, B, C, h, n, M)


def check_five(data):
    require(DIST == 50 and FAR == 30, "extra radius")
    start, early, inner, first, small, main = data
    n = visit8(11, (0, 0, R, R // 2), start)
    require(n == 75, "first position test")
    cap = ceil_div(endpoint8(5, R, 0) * (64 * 333), 27 * 1000)
    radial_slope11(cap)
    require(
        radial_test((0, 0, 0, 0), fallback_table9(np.maximum(cap, H11(12)))) == 2,
        "five-step cap",
    )
    trials = []
    for A, E, C, F in bands10():
        band = [(A * 10000, E * 10000), (C * 10000, F * 10000)]
        radial_slope11(np.maximum.reduce([radial8(5, x, y) for x, y in band]))
        trials.append(radial_band10(band))
    require(trials == [5, 6, 13, 5], "radial bands")
    count0 = visit8(10, (-R // 8, 0, R, 2 * R // 3), early)
    require(count0 == 2320, "outer comparisons")
    joint11(
        initA(),
        (92 * R // 100, 0, 135 * R // 100, 48 * R // 100),
        (-64, 64),
        inner,
        True,
        24,
        30,
    )
    count = visit8(9, (0, 0, R, R // 2), first)
    require(count == 85, "previous comparisons")
    h = local11()
    require(radial_test(None, h, True, 359, True) == 14, "small extent")
    require(
        radial_test((84 * R // 100, 0, R, 100001 * R // 1000000), h, earlier=True) == 7,
        "near step",
    )
    c = [0, 0, 0, 0]
    certified9(root9(), small, True, c)
    certified9(root9(), main, False, c)
    print("successive marks", n, trials, count0, count, c)
    require(c == [69, 153, 2708, 3058], "successive mark inventory")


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
    require(easy == 1829 and count == 13 and tests == 141616, "test inventory")
    return 12


def remaining_trees(n):
    """Parent lists passing the general geometric tests, before individual checks."""
    for tree in trees(n):
        p = parent_list(tree)
        if not geometric_exclusion(p):
            yield p


def check_remaining():
    # These are necessary conditions only. The interval does not depend on
    # the feasibility of any of the trees in this inventory.
    for n, total, counts, small in (
        (12, 4766, [42, 49, 6], 89),
        (13, 12486, [177, 298, 64, 7], 427),
    ):
        require(len(trees(n)) == total, "rooted tree count")
        observed = [0] * (n - 9)
        subcubic = 0
        for p in remaining_trees(n):
            diameter = max(map(max, distances(p)))
            require(9 <= diameter < n, "remaining diameter")
            observed[diameter - 9] += 1
            degree = max(p.count(j) + int(j > 0) for j in range(n))
            subcubic += int(degree <= 3)
        require(observed == counts and subcubic == small, "remaining trees")
        print("vertices", n, "remaining by diameter", observed, "degree <= 3", subcubic)


def main():
    data = json.loads(lzma.decompress(base64.b85decode(CERTIFICATE)))
    check_heights(data[2])
    check_diameter8(data[3])
    check_two_marks(data[4], data[5])
    check_five(data[6])
    lo = check_lower(*data[:2])
    check_remaining()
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
    b"{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;!zmy|6Kqr=mdrsG8*GrNvfyj|E7aYp)=rzE9^YejFS)ADIStTr8O4g>}>Jqhsho?<-Iy3"
    b"swtv}V~@Lb+E=D-!Z0M?C#YY7E3O87)9D(#vtclbzkUb`p2%%*Or!lgUcfoylZct$X@4KJM~Ju*tNjr5CkqbkY4pq>;VJ}^<+IQf"
    b"whi-N^qn2H;uXBhBR9R%PuNB2Ya`T9m*F>1U9#!LeA{U=r*pw|RFsEw9X}C?UBfNX%r<FzoXQ?iMe`W#I;XPnXg&j$gQPFVRcDzB"
    b"cPCj?c2=BnN1#wpr1*qiCT7S_qUOtJdE%11A%31dCDgDnrRS}H+s!OG>-5Tw1&tf4Tg5cWXo`>)IP6pw_Yv6;u2g^M#gwy);O>V&"
    b"pA0*PaLAA@qigG%jFY75?0Gz`gWs^^)<!dGKJrcglOWKM+PL#UfXW(jp7b_^8T01nMu$jTUt5f6q}Bro)iv5kZGs+^ayYAcQI9`j"
    b"dXs3Vfy!uI#qWJ<`rmsVa9(<n<#n{fWmCM8_!7hFa8_R-0GM+((o`3HINzE93hRQ!Zq^4v+vF5{w5j|qYPRSp>CeZ6gNq@f_%Myx"
    b"W8AVm;kvoK=J8rB;1l5@bzxS-%|MB>q<ICs(}MM(RbI~pee;(}g8M^8XY=Ee=@q--tcIVljCtf7_S@n=6l@K1d5YbT=Uee?i4L$O"
    b"i9yWaVq9XnJPd-(uABMJKs1~yn^bAGDznEck8BfhNBfe_dtvYA)%gieg>Fu9q?MS%UF@)yMXdurk?Tg0B0}Hj55T<7N@^bZ1KQZ("
    b"8wjH_NOUG(6}m^-_$$+EO5O#U_91Fj(0}q5QrZwen}OoPkIo)EFCJqe&OxmvXWF9|QDd4e4*1$=VQDEk%ALbCH@rn1(&$CzGG0Ls"
    b"ikmXF`)FQz3IE#(`gl^c5-uf5s*8_NSuzTxXfddD=R<;>7TZOcE$5bz6&bkM4n+@7ldB^vtd1eI?C@{8Guq+6ymKP@$W9dS*~&MH"
    b"FakE(dC2R2yuj8wVJ~Lj9n~(Ihb#q6Fi3%I+H~7&J9`X^|1_4ju3NcO(#6qE$smaQD@!w4g&S>l__fbb62tVQQ;*1;K#P|m!#FmA"
    b"awPsns~p_bR-zuB?Y**SSD-WJ%TjnzhE*H6`X?C{3KubKt)JRzhGp2gmZ*RNEe}vBs#Uf~2T(E&{YABo@?0Uc^Qc!_j>=h|XARca"
    b"p}=(QYJu2d0(POs;s9&jRx00TBxsHPI4S=VG$Q-*yWuwbgqhfMrv9FO&jceo4t10COUP2*=#YBBr=Mx!c#Nx)84kbu&tNKxLPT;$"
    b"djohu{&A#Pd+-D1vIHwXnB`I1y45VBZI4NxK2&zl)#xjw39}`f^m#!OqaS7yKqxrEuf%T&TLEkn#Np;nZ68#P%_wIC>0UrMxablC"
    b"R`C7s;o*gRKk_8}a!-@pF7+qfKSxqOk&;*YiV@9-^OLFk1Xly{^ed7W-OKkES*-r&^z_IxznT3@7xJ-Y`^}vPi#W0e=Ftg51XDw}"
    b"c$&4*xMev9z5k~g>W3b33}x=h{pLq_pjHmSz?gS?RmP!kNYgStxlD#>xuPvaOGs0TD|}ZHDma>~N(*$h|2i@H@pLv_>f%19DkI3k"
    b"WUf3PkdmCp7*EtWLDuoNLen|Mw8VPU6?W6`voK(v<GTW_f-lx2cx94Zu?I&@IxG6SxXLVXKi^zRVS@3}&x6@DQq<F1b!Lep4AM7_"
    b"*5Q}drnMNPKVy!U6+eBjy4C_o8D+@f`j&el?$u1-eU~LG%DxdW+K`yS#@8n9@p<~RG|78VE&tCf6KM9jwqIQq>`Qv<@0<(D@|Dri"
    b"-I#Je^oalKVVIsm3&57r9chP_IG>o&>N@|f=<07P-4hF%X7tHlDX&1n8NtN&U;iqD@@%a2l=P1vA7}+bJF7;}REWOE^ModsW|wKg"
    b"rtBu&ik;7*A59EYicj^wD}$6rWI#!^I<A?XlTq6S2$Bs#U`EmgpE|&Hl2-sV0xJVHHT<4pr%cSUvTp0R=8B}$Zwoj2C9gg739j{L"
    b"+VFda#xz}d{?bk}23BaBv>NpU>x}84$STo^u1W01s22)k9BR*eJ+mZ-^x|pu6ehq~I`<h(TXP?(7{M&dk6YCm^VR9L1s>cwdUXl?"
    b"u-~k}VnP1FB!_|+HkV8ttJe9e?P7ImnDsntJfwU5PPYu)&-ni;{+;UY)^YJcgM33|@1;E4SG*1NwEHi8I*TRg7Os_`@In@}&t^8I"
    b"lO728mjt}{Ya>MtH!^LR`7vPRfVq{Cid;{&zo4K>Hg~_nv1XQ&_g)}lYZG@}cAvJW1qRLr6v_<eO{w?j?XAsPN~|kBm=apjW~0Ng"
    b"4~<67?yfybdy=*&oihP$xld=6*>qH|e*F5oUi2aIkDGKuT}ihx<lz-SU4*(tZS$f_KH1{J*bK#36`H~5EC1M9F}hhlm3YYHjQ<l("
    b"FVd^nKBV+hUWr1n|FG4JvEeY}-|yw&www=PhBsrh9Zv*u{yYs%NOik%P3`88T)7Y?)s81(;xC<(cq`MYgKQyA{CaVs7rTJV^C^1%"
    b"OzZD2{)JYldN~ZA5NDSiRuC_$P^5d84;taowY>&w(rh;3D!N#-8v)a;FZQ0Rx&v!laY4iCsm_nLE)Ola-kuFkE#o4^F8RY!gL~qU"
    b"OWXjP6^v4}+&pOcRPA?qSECcr#CU1BVKm_ynI%=72&%H&e8G0TMdCCpv2P`u{ZryKM)TP5MhY32(IPuMV}@Q!R2}`ff6h9f0yQTV"
    b"J_--du&bQT*UX|o1=YDxl|B*bR~5=eqijf92$AdGTL;=Q20a^BKZ|%w6Ig4RpWg|n9VO6GYZ{R23Nq{pzwZu?0fB`_q5EYAF~wzB"
    b"ueTGT+PVeGHSJ2nh3gcwE}fNTnwKrcY1DreE|Jg0Dn}cU>St_k4ia(*V0dxyhE<uXFqxAA|2FgxCo`5pGARDM+}s>_)jK4b1|NKY"
    b"vm*(+CS@?|dBc+<E;TyeN9`d?&qi8rA!hVx8}yu)R*~QX{R5$hSn1hW*iC0JVEiPJc_$m?%6*PuoQZ%%gcPX{zr3eDfWg4sB<)Tu"
    b"C0>GB#FrNU*urHSh$|?9ASSAB!+32)E`;<Ioa6G^u)eMZwvA4O`RP2#*9?$6y?4?TpuT<{bn6<6)<{*NOY%^3pJ}o#h1m!xu%Y#Q"
    b"NEl`t=PMjIhPqPn@Fpq>es>kX;6ISKzBHeECEOmi-VkW7ZqOGKFGG(e35!tFy=E?{7(kl2Ozoij$Neq2e)dNju<H&$iH%oI5=v@4"
    b"-ln)mhKOrnn9Vh=Z2WtRt|%q<#xZ@;LHwG%u|Q=X)b6z1y<^!HnHdfZHHUSXWqO~Z7>gST@T_@3n1=GB>&_H7JB@_4S79*1|DWs%"
    b";~u|q#6=!nJ5k87pc-ywBkr}sc*vIb#gl~23s4a`%AP&)<w@qtF(J%cvID6qcZoMrPF!+eA=?K`Z!&jM@vv6jK4_$7bXHxpWB~w2"
    b"`Oh_#WM!0Eoij2B^6P8aKTg370y@<P{&wH$V^JHK*FR=#NM0#6Zxs~^j)7~BgGiZ45nKkTyrHs~A(~-PS?-vXB+Q(yWIV0PbnEoA"
    b"AG5+?QeKDt>SIF(kOp~F^J+NkbzEVmV9OscYK%l3`h-a-Gl=D#kIw|VA0&0|bKesf(C@`>d!Qo?3w@LxL7}&tJO`YNWfS1h;j+$n"
    b"J=p1vhTS0G4o4z=vsFTxNLR0N*27!Er$~ET??EvNx{lr$WK<sK&kGo5OaDK@H!WWfGQ$ph?FoqU8ksA!0iQ-jIdOyY3FhKvu%fZK"
    b"L8I*Wp3b)YJ(`W+=4S`xtcbeMv%<nvZ_k42KhjD1GIbNucoH{2pF-DReW5}5{K0uR+%<q<Kw3T9!Md_+W8rPkzigY8D5-G0tvB42"
    b"!0-7$#+CWsCn^>`unJ9B%lbU^*GhntckfR<_*CF?!A?jz>LRZ7cSqv8;J7Dng7=Sv#y|g3=l**!{0ybsh_XyB!65v&bY;Vp`U4`Q"
    b"(Ad87C2LY(%&_=B|H&^EGivFD{iwt4b5-$TDws^xu%>oIT-=BF?<fB`rz=@@=)1xBA}epg#9HTEYVL@(z4-V}*N$&v=L5VGYFbWz"
    b"1)f2ub?D`ZsDo_sz|3QEcLZ#y<E1bE{)Ds1KEMt88pU&u-ok<Dpc#E?N;qGR5r-`{n^Yzi7-9zu7)Fxje(RVgk0@Ib7S3_EZ>h|y"
    b"4~;WN2XC87Hmcufq_Hn=H84O_kB|)(`?sxk!!ju?^Ie=fSD#)9Ufo`y_(YD=tTH&wZx0CSKz7REd7Uh_kZLR>l=le8oM52rGKvaI"
    b"nVZnJLG@*yZYs{;OVbjZ@tymo<$}tV%RH0bqH1U@*OKD+fT2CcE@(y`!N1s1aSnQFMU<*Ah!r12Jbm!fN@q1~b=N3~O!a9@2{T9E"
    b"V9_-~{cN<s|AL9)v0-t=$LiWxGy1^GIF-5`fbGBDOB5%D1ss!F#B1bg6tc=wz<KS|M}SF(&5-JLFNISKG3z7*TS{uD#k9PPEfu>q"
    b"mc3Qn{XHPcAs3ks)#925m2{kjLj9*cqc`7_@sucOg){*~$L_O^GnOu25037+j6dVwiyHQtC|n`W0W$RI3CoP8u_2w2CNxvW$dAz6"
    b"pj^93PI$J2DVzCM`(w7a{b1stDNj}y$t&OV?tV?Lj2eg|RwV=AS#g|lAp&{#X34^e`eyegU!3aUO`bgyky=q!<Wf(>!zB$Az&=#L"
    b"O}elc3VGS_5EDObE>*o;6fy|>gymN9f=U#AjNlHdq6=@fy`IbB?@R;Otc}|m*=m?3oE>dRSfyK(k2VMOWZoaohY0txaXLB-q|Pab"
    b"|2oTbyjFIHF-3C#tE*s=y^8(H%`zN(c=t}NCF;}0X-UNt)roJ`+`KbHYVZd24<(ZIbia!Y!9a$+jx|QzRnWxQ(hYi{+v8&22Vl*e"
    b"PEmH$cPFYuZ$VeJzaIUtQ)~2bep2|d-bDMFT*-^n>K`jrSu4VRZc)?8lwQWbt%3C5PK7diHCp@$(6L%+yyyuW5rx{Yn-{H68%{4e"
    b"CoaCL_tsb}1aCjxj(xo%(8`CGL*!*43#(5AA334#mAzlj1586dY;NuC`JZjgiJWXDD)=yNk((8^#jXA6y$oN(BK=%t#7PYOSi+)b"
    b"XYkg8miOI0CtTrpPIZq(C$!nvzG$b=l}f8oqd0I2p-+o#b>D;UX9h~m>(^wPug=xV`KEhxzU@E&{da5_Jg>TjU6zh72vC~X9ZS)h"
    b"`He#1T(^{xf*@|*rjUNh_s0z6kO;dD)uML*zlNCA%t%~A-yUR@8WdUm5)D&h<~*E7CM_R?H-dosMLrupC~Vu2qb3l2_*w34!0jb9"
    b"r=EEwbZ}Y#gvTY>O=Q_J{n6aX<8i9N93=0APt1sr(O31E_*l*qCzC(sH=E5SOHQR?_Vu5^u650<BGC_#PD&}peGrm3dt9_~b>^<y"
    b"Cj6rszyqAi|J~m4Ovf}sCu2o?z~{N&2%hZ(tMfrHC>QT4O0;8(Ab2B|w&LssN8q*nu=Tuk#<o520|~S^M{Jc$2d?P7)(YjaHpupN"
    b"JTCKC8-FI*m@ZN0OB>Z<#bCnP(ak0MWGJVeMe>G@fr7)m!fBCqIqS-rhP~{`fl5OJk&Xdd1aPiS);lp@YPh6)#44kS%WVZ>CP`ab"
    b"-YeVLo5w-ba9MKyT&aTUL$GU*Cgz2P#Q?EDHnnA@M!|OUs}JEv)^{Do?PSQ<zwoOj)Vef^?$0wlG}RILDANN!{LeW>sYcRH(dWR("
    b"E~ExS<9UvV`Pout_CUOoSht}Dr^Ozc9jf0B>)CkkUsKdbIGou7fFMO(hyF53r_(AP1At<2@If0%#R1-8Uh>>~u}e+HYbTp8v<7kt"
    b"&ATlTL6a_Q8iveq4Sz$8@r~XcR_voHU15LYqpnOf(o#I5ejSX_uX#9?A0D%TM~!IkK`6K@XO{wblNaX|DSXF(9w;{HIh&ojtiVa}"
    b"1S^^b6%#Jlz!$dvv^n2L$baQFK-n%T1rTCr1YN<acQH7roRPv<<8x#(240%tH1OX?Gqe7zP7=iFpXC7~y))1R*s$)!T=9t4?;JBE"
    b"8WdwJgw5{$e1x!D&}AB*pJ{=Lk7J+ML&TRrN=hIrs8x=M-)L0Ok(L)=6^U;nS-~jEsXPU-ohOhAR4P5+qOHWd?v;D{>_CvX|Eb4%"
    b"mCX;3_W~h-)~o0KaLhjxpSj5a&p27C^}z2~k}Ml@mP#ekK|*|@fKBJeC(jPsM8~0n)UoP}A`3q}Ze@&vc6;sElcPx5Y_&*iX!7J6"
    b"gBn#qSy>NHrVVKMNC<lF#uklAg><PNYSiXU18T8~{Z?@2#!|N=T_NnW<(8}f&*=JahO>A70@rQcErtIb`BOw(Q-qkFl}ZpkM%|r>"
    b"6+yrLE80%xS<tOJ;af?x^E*XfBzXK-xqL7OHn>Is;7jzc%=aGrgz)@ukrPh1L4{V<OMRXny*qRf4Vn@V&9^+k6$-m_20S(PfjT<O"
    b"@TbYlS%C?wso#R~n)cVlN(NAS5EL|65@==;K1~ANSt9tH&fTi*t}6ZKrinDV4}OnMgF!IziJH=)5a)eZcB<8SvUhkSz#;3tWDVjr"
    b"^sW=M`3+0B`d@YRD&Pr7JHkAzoGh!7gpt^(055(K)|B>zp1QV!vH&;TdDVhyez%4Uy%Rq)Ktyu9X2N5|2q)#UyHC=19BtUNf4RM-"
    b"Y1?OU*s<0ja(-T*lXqvPQ1><5ITiby@V6lcunKId2;BHH6+dymZemY8YHYwz0gy%dTpnz|wj)0_!NbxlJ#gkE)Zp-C$u1Y==M&f8"
    b"->>llsSmuPUn6QWjlulLU1^W8D9xkNk~M68ZAB$y9fbttRq`W<P#=>IQl544ME$_9)qdZKvAce42mEZquDSsX5*d|7wmAFF4#E#>"
    b"UkK1gU3~BQrmHD{6Ut5pN^u|>EyJZUhD&lON+f}P?x%LwHmHmvlP%WsOx4<R0vshkX_{5X;Cz5a(Ge;OPVdW}QH3BUX{-`?wpo{k"
    b"C9hAoiFsKe*a!VpN`Kra@abVD;*QEB!MU%)2l87rwzxO@Ok0XM7|+s&sw`e$_ZXlg5I;+K5$IzcIaBSA)w(I+MptH1q=kX8e8JAs"
    b"C5y_IW7c2(n)vRK&)LNnfEfFGW95ktmm#ozLeZu<KXy(GK#B#%6saw(n1Irfg$F}_aj-h*Aqn+d#&}FNjsbLD-@PQmJAZtAB_Q*S"
    b"M6BwA05et5SEXX)6Ilh?SRKph^vFR9QmZ_wgq`Z*KG<rsxT97KPph<8C-Z^#Wg4Ib1l9GySoc*Y+ALb=`c&=lFy!9C^ntG*?(oY3"
    b"mhilYJpotGK0{pRa!!$ly#s}3(1xSs>ef-4gt7=mW{r~hwvI#HhWc(p6r=t?Oh80abyEH&@B=377(m!31qV^ikkaI98Wn~dwZ%B0"
    b"g~D3k%lsEUBN_N&<1BtU;UC0AxLZ>e<-eQj0`)Q$HgR%Z;IhwSNBAI<A;be!lP1y13*NKN(6@ULt_CnVeY8fs+jzg9UNtU{_;Lv("
    b"=JY#)4T{C~rJEy>#nwcjl=g0<?TjBZfv>_34&K~*%c7j|s{F@uQy~tkC5%KYR`y6ZE{tam(R_m{sl?GIUfG$1j^rbY#u%RkRhrt0"
    b"XE2T`&r#scUghKB_z%>x*)YGbD3eYlSrAWGq`yRP`D0Wmg3Z<QBilFShxAz?vK#SxM3sifoQLw|JLr?SAOO6*+ecj;Bwf73hxTvs"
    b")zl3O<+Jz+dbx!EWDUus6-gk8YSKSNrK))24F8=52_z)a)HYG)ABBRH&sk~|GtEyOTQ7D2P8^hDVEZVG%IaJVI#Y;61;{>4*T5h9"
    b"y3^}H>#GNoSMrE9*v!~@a{rOaJ%Wq&XvhZxgz7a3v2j|F^6XlpeB{ci&d`1sSO~DPSzSKuA?I@o{0j0EQ|IJ^tRnRqM}iKX-db;e"
    b"0vS9~*Q=uc%KL!ULzvmxpL%(88Us{JAXcaR*c(;=-?YkuW)w-8!`LFNPJFn&##_V3()o-TrOzC_((YI3G_BeuC!=CcJq*G4-MKJ#"
    b"Jf0>@ZK>tlUV0<!#>Ag?7)skEiMg!}rU7?3??xu8^2{>7NT1;2K#_<M>hr3eZtpW~c#wfxAP2fGiuc8$d7%kGJnI)pkg9jBBK3N)"
    b"l|64Rxe_xkohY$^i9WBZt2FTuAw`U29vhxD<qZLANVh*Z{U~~K0JM*oz3N9CKxq4Q3N6Tsi>Wmr0L%u?Kl?o>70+W}7E=>lZz(3-"
    b"*mJRai2u)E7EBW=-<8>!4Xy;hLUp4Tz$8Y4jCl_%Qz{@t(vSsA-_jrG59pm=j+ZE>%aV3g88JaufPIg9-vJ{An#rR(p&g?kH-Vrq"
    b"@Wya||K7jA`o3mtb3`L)ungoMhzBtdZ33ueb&Sn1hhq+c-{P$>(5K(CbG`Jg?%^F*ly#QXWfCE{5;B7rC{j_l*|;oNZb8qCXx@is"
    b"rv5CJFw&>!oOYJFGMwp;_y-REY|{z!KPq}o)0jP@zXMvc_Ll}R*^kk7>ZM=UpaM10JiYhtJ6jKm5;V>!T#g$P&+}~X!`X&`@dzG8"
    b"0JX!zisHsDz0yaOSuyO*Y2CP=y|IR59{$3s*TOOZ)vx>hx@yb1>ozuk2b`l^7_H+q<~=dFA7Iv};x|)N?G93K$FOQ&DOSHp?S{YE"
    b"H_3$$<CmIvs5!|{Dee|E=%D=1IvB{1s&(yUkx*`!j5Ik-xF4Vvl3*2vEY5)4`WcU)YIR`Luzi>t!^*^ahG_VZbKfpnXt<<q67RK*"
    b"?QGC`lN7*F$^3^*0KuYe1=imVypeIm=K1H0^#ueU=we~?UjD0JA}2HTc9~v!84$Udf;-Na&ivt)iO>H)(K;Ly64eS}bq--}iuXvm"
    b"%#P$b6<ryllQ-TsR1B^#CIFb)Fk^NRLYF!-g4Ax&m*y;8sv#_A{Fg+Z2ihM)8{cDUwZQIy<Ro@2{#wmiV5jOH@ivyG*$uMC78DSd"
    b";2LY~Jryn|aoqW&`r9kdP=mCY9@RQ38<BZY$VBK3>mzr{j1OZ<#3i+QBU@H<P$5<@1u6h&zWI`a5DW!Twm(rLOvhYH&Kf8%d7B$("
    b"R#lrA(4sYlc<j7prFY@_sNnbAi4m9;*2JNNpB69I=x}312d?JKN31IVErfDC>_iX{KvV6v%CH1{06xQ5M3x85HV|;LlBRU}_%;Fn"
    b"YWR_cxM89D0OHH#%1}3&^Kjn4!Zx${X<>lVG}9QlazSsk+;%?T<5FYa?=HE)WP&cAuzB0iyLUQ~_6?VVoYTnJG)DaU^Hax~lt@F5"
    b"WHd{ko!In#+qUu=qGBHx>5)~Hhk>;V4*ibVpWD7&7b>pi-qm2`{h<tq2c(TjP2Y-#zAKR=vS}r6hi7_>>TeaNaXo;@0^xs^uomCF"
    b"y>`Wt{YqbjSj~U<bSr$9?~_64D=V9uJmUAn;^CNHT->tBlX0YCXaHanKSbr2T16I84Au8|pj+r-%eD~<()FjM4+w&RCiV&n6p@*K"
    b"1b}O?mN4!@DM76W`a-lVW|OJA>s&co6`OObYUFt(gb>rC1!-^Raw$qT?-~JQ4Whs_hnJH@BF5)MvG!^fdYD67U`6tZD1vI+by1mu"
    b"LDY*m(46biw-kLb5#RdY;OcSEJj*BKl}n}Y2o>pU{;JyiO=1QRqTU($J`A;)cJM~NSCn`@1$x&8hJQ6CG-VUyl(A4HCyW%~8yTGc"
    b"vbyeOWK+<P-@k}Qy#PDxu6+&5)0PF&+nG)>sKxSGNdQMCAVbhZP1g7_l=z~<?hkmGH4xxjv<=z1-x#@VW~CN%VKo-jV(lTo7j6w`"
    b"d-=lI+V01nnNUSK)m2>3CHv4yiOV_4ab_bzV>dU^&pA+ayDTAyGi$Wc1BdO4L$R6LXOy*EP4?0Po^SAo2-MLYvXAV{w4ach7EgL7"
    b"p1XS}kkLOd;`%eV6>j$m?|$#Uyk8K-dPH7hCm32=tkKMN3psw<_s~O$%Vg{NJmVu0lCjw#FR6l8CG>1q_WReJG-6f|R!O4G2zy%6"
    b"YaUn4<w`8PxTcWaOlp+lHyw8j9PstRZrD>!5j3l{dwGs}sboPAy*rhe?1bbq4RuWqU>5+$9(r$J3Dt32{}}(Mv?+8_`!SA<8t6-+"
    b"vp_`mL!xC+-{nAYWQC!AfFOXuja7SP4(^~Ncd5j2q=J-gtL%D2Jz{e5x6!84^3~rqx)f2^DlqqI<LEVF{olsHta%F36bI7I0He$("
    b"gy7kSFQ#|+0;W;Z8iR|L_n0b;TLc=Baac3z427N=!aHeLbH+T;4EiN5iXtbGpwEQ_90(fUKh3*HWogy&we=?)`m+l!7g!-n@ICka"
    b"+7)CA0@aEAYBc!RAGtV7SypfP1Ac{*&zxmzZAnPtch^(_Sql1&;!FVWXmzv~y%8^C_}!Ewzg?|s!uG3J<JSzbwXWC2+MZqpL#qTK"
    b"Ze{H(i`N-_LMEPu<OwtA13|mFd<L6=B#p{63=MPdyR?<!Ym6OzsnTNEo00`=v2t(aD?^pduwD|k-Z$Jf+4*`+d4d7pP!8pB(S5H4"
    b"yMKMiH31S4C-&l`?nz>Le}020L&NLKPERsmvGBQ-@Vgc?Q^WS807DC=JgAA++*{moaZ5XuT-sNKZnce=NJBa!?zbTAGdUi}sJ$`{"
    b"gdJ^B=xf+iet$=Pk_`eytXj0g<QS4fji-K-OqF*!O$KW1WrEM%1%jCrb39zPBv4iC5i?~dm%Wi?`(D3g=RFEnT=ugncHDMtAFr=6"
    b"JPQBluiInA-W>a7?*}8u-wFQ@IyKTSlNr?*uc!pgVp_j<%f1|PT-{tu$wxu0p97E2bmstOr76Fg^AJ&TozKi7??)b4XT|HUhGnFt"
    b"$hYAEIgQk)n0rRcZj*ge-ba`+XV#Iga%-T}{0n=N*{6%#f8~2TT=$lbQ3n00%<hzXDR)0>oSq%|bS$8ETWgKs;qSv0{|{Z;^eV;L"
    b"t6D#~F>&;CoVZ%eqI^+oCWrvCx1bOUkD!H$Om!0aN(2&HxL#$T->U|vU0nc6(>#T#l9E=&EQoD^m<CIsU*nizny)I(pI7+CPeMz*"
    b"8)Gx_%M)uZ{>soSlneS*LqZMxV#}pJ<kD|CX%jJ1zyA{~XO{unX<y5AbNDuoP?&eB>7>3k#WK{8TO!g_Gu&to>5|R%!YHDPkEYZ$"
    b"bdD}E8^$)j5?CK?S1S|mRp8B};cY2uwB6u0Z`tDV=FdiBLtsZa|EZcU$^&+hVh^fYRN>pAKH}H`IQ-rNm-rK!TnFZQnhp79zJ2dn"
    b"Lb$@HXQIbqU{cIMi4{hQ3kCLC2$N1EX%2Vq1x#N+d=}fDO&&<-0a{@56Oy_bA;2mmy0;|&{?h{yKT-0>DuY#0#)R$d`RhO#6C5NX"
    b"!PQVTO9KXZ<IB*Epe=gtS)GhkwJQ42B_keyug)l2r_90qSI@wH0M%z4{%y!I(!(T=%1*bZMO~S3OE!60%0rUUJwP=xs+XRf8^=Mg"
    b"M*d&t2h6;s%6wYcfy$X$K5MsoJm9>B1;d(e?sL(UVl_CVoK7Y<qN8sGdr&@ln_imR?NXSiu-c(BWBXfRKx^uX^mRnM!U3{t=zz8T"
    b"d=j|nR>=OM12x%X1XT{GVo^l92UrYRKcpH<`x@0Xqt%w$F=@F*RU!bb-T>rkLPN_QplL6IeoNw{$GApij^UotdKM<Kg4AIKjn$<4"
    b"bK>pt=eq5eW`_p_rIPq%zDI*{E?qxm7jw&X@cm~KCU=c^))%XvibDZK`yfyRit!c|%XXwb)I>1IY@`aMgY>N_?rb_cH)%6hM^tM)"
    b"nKIL8FHWlG06j06aFjOJ{{A1o>D~2g5sy9~kiD__Z<hPPr|a$b*(G05N6!~cic2Vw_1Q~lmmC~9#vRX4S}m{=kxhIG6Mr{%wYXf;"
    b"em4%u4>3y611*J$uIXkRKely?b5yZC@b!p#!xm`5-dz}FR_(E#R6V=cqi9fUag0RH!OoKgoz`;l$>(9C%X@|b8!UcCG#qO8U4fC-"
    b"NlZg=jqt|7PuxJ!H*;yj_gI-2kk(`cTw=X)5**J%;kvek7%Nhd<8gXk+grJNrZA<s{sb^%u$V9Bw+Z&GlXBrxqE8E|Y;{aH0-nZU"
    b"_n8r{h@F^l7qB?&m16$R(Dakz1YUccHu7~iwr5_7;t-ybvmCXh7*V{21&(yz2k|N<5DQC&=4%+p&qhwlQcK0W2nYZBPuKm+0~=P2"
    b"H2&)Z*a}E{BJL1hU^3?TMqHIVM9Z|U!kO786%69D<rb3~4y8{KZU07i72;v9$Joi{VT}FSfotdm|6YXODtC?Iy)9%ZL@xZ)Eo3E|"
    b"fo`cP`dfGBf*vH-8JDeoDo<Z6wh7#IDT@0H+M1_QwbF1ZZuMOg{4R_*U$9(p^uXc&A_oKHo@97$k;9Q1Q{)iA_lnYknTM65zHlfl"
    b"mtv7*A&(9<;YM^>FKAQmfUHlj1*WNE`IK6ZZ;BqJx)$&3k!{*>^ZWlfO)zXpV_nYPm4KiXD;Sqd2S5?8T9S&*aa56=)zyjDQu;rG"
    b"zyJSmZ_FiUR2xKBx7LyQS?{tXy5U*_SngZ`PK`=w!}3J0i<J|4K#r{(Le1Jaf_@uMWSR=YwqBXa-{^G&!}gMm8%*8Pb)S<{8ne_C"
    b"Z67=tv4y+s_yMtnA{5{}ue!60tkZi-73CQOEc90@`<9G#uE>bcB+=a!Z&ttWwU;WUzhX#tfsx9!Vu8<P80jrAieh2*<jL#1EC=?k"
    b"REJL$C*7Dx#m@FBX2yh-n?uV*eKr#76m+0^9)6`<odg|0+X-iwS`X<4G3aecH{6`pk^O5CP~QDq?52}dKzYeb|A6$0zr)(YJV{0k"
    b"x_+xoi|dKh<$;t%qKojnSzmohx6X?bF|&(}a4T~_SH?vMIaGL?IBhsF`$=i9$X5&76D!>$$jP}zo38!HL81|QsSXr(%SMlJW%r+s"
    b"75gCzXBGDCc!5j+M-8n<T2FA{U5*0Av!L$A-#BIGo>MTYFtqh<aHEv|f(r=3H2wr{3FTQanIu|zU^IrSR~&VPY@hQ=8OAPH&Ib6T"
    b"A-WDRyesiYiUhnIc;yk{)(i0IO4+Q7)4TrV92G&h|E&0Wf9Yq*QafymzX2F_Q<fVg0^*e9OTwY$Ey$k5*0cbyVFL-bkaANwXizfC"
    b"_(zm(Fq~X%K|e(jV+l0Sf?5tWYA?s>aD2tpqLpyQwvbLcS}TT+k)Okzttt5<m%>${*NrMi!7k&g4G@-#&#1!Q4^vVuP4lHd87*Zc"
    b")sX7tfNG>cw@!0UASGFt@_9uA|M7jW&{>6_&V49H-p)XrA!3E|nZvdzxIHrhbYWc&(Q+z>P9&>Z3F2`qkW(UIzW#l|ik{}&MB39f"
    b"qGe80s;Am*x@(M#y@EX1S=9VB_e>V%M(k!$Nj!{TnUaAw>D7mtKA!axow&;{OM`F_OR7Lx53><*QlzXI0EQc0ZvA!~#7lh@_D<tg"
    b"Q)*=c!1BJUuH%#5fR%ci`d*VRq|}{0)T1CDm4RgQiX8MkH(}^JM$UZ{D6<6rGx<`cU#dh_vsk=g5!%7y9VtSr>Mdo52IO2yP<7m~"
    b"4qv+B$1Ag14hHA&VQ`NXK*^i(y*^|c*DgfVv7V9YbB&eb92V;@8X!=i)@TVe`A<JWI0-1(5NrH3p&SImJ}#O=l>}-7+Ak%Q-?<)g"
    b"qGPS_ZB4n*&W2-f@AJ+Hw|t?`%@I9cSn~9K(<es$5B|Dg(`IwrBYomZaknv-x1cw1R1e9YD6$gqSNhdcIH0MIO36yWi+X0q;U;70"
    b"?e5O}8+JnKoe<u4IyCSVtXF-liM^fuFFp=QN>Lo6;wX=oOa(DNZ&|9az?Um!8O`kOo(Bnwo7L-xPe8#+0)Qy@El+zkz{P#%LK+ka"
    b"^vE?HXnB}!Fx15?zu|{-aq5L$6&!_8ldR?xEH6fEKiJDewcE$2&bBX>qQi3)Z*B(pNcluV!Tz@!L9ye;=mZNLOr}g{YVzNF24gV-"
    b"@OrQ$GWxX00Pp{-K$CLv-7UJ@4;9&K8c}G@-5_fx`K*{UB7%Ub%CCBK%H!Vj8~t&^G=t=m0F9^>tz?jcjO&KQeX4}X3o$BXRuzg_"
    b"=ijKN?K^YjlRLNSifS_K2t$x{Cse`A6g?_0I=POHw6MpWvc~5RMBj3B8b*%)G**7u1uinQXTgkAAs}Nk8B-$07VF=+4J}xZNT3Gy"
    b"uX+A6ntU_BB@gGGz*20{w0&V#lT~{WHKC*kgUT|GXu^q@6AO7)@f4C>A{wL*>r5pERhkR=oPeJUSPsM?%zLlkDLO2T9xvj_A5kw!"
    b"cx~!J{oqH0+&A~1iCCtGd)jJ&aNfYoZLs-q4F1wDo1)=<rCqM%)AgPJ@zRroc3;!TTcowIg@8xFmAoAJx`b8L-WSYxQW`}4A?6cz"
    b"h6hG-1cnFUx{%>aAe!=G)XL1PLbe6gdl7G5A{I;Sy<kUMCab0u$4cdW2um8;OKqJ(L%CJLNb0r=GBi7VvDn$w9OpEjdxu@}&<{?e"
    b"396_RpFA1w&V3eG-Jcd(uBqBA!Y^}zgO*XNp#WJG@1QeKy!n3tWcC)@w(t;bMdVaiH@Yn7kq!goEZn5IxTogqAXlVKqK<fnD}k))"
    b"k;glyIf-@f64Kl)qbnR0hH!QQqKOLtV>|TfA)9nf>tr~v+lF+P3aM4n$<ZZ&HQF$H>tA9F(Qg)up@JnWNAMvx%sy#Jgu=Isz;zhR"
    b"A_Vg#W|a4iKOPZOZ9&D$Su5yd>hiAopVGtTBt&d<3nJC6U8mQNSWQN>z#&U#b-af=uYv?hnu&5DYwOPm)}IU*Ju)vNsN}<ZSPrb-"
    b"*aBJcr$a#EDIdMnnhmC({+Q)7evWQ&l^icNkgy7RjsCIIxu3ImL*Nng#w66esJUB?BR@gZ_|ReXO`}7$XWml;&zlk=aOmcDMu}4-"
    b"JueVxx3oJSxv@#fccEOk;Kvf+Bs$_!O*|RKC^h^b5LKJ<!i`MPELK7n{u}m4Vc~p7#=sqk)QWn(JFHfsa9IGVz~p3v@@xAJ2{LC|"
    b"IX(^8^1f`_1OGP=E@HKBg&M6Ie@KchCgJjfV9)n{RdUv&zXjBb52m*`yJOEKZue+5S`yFOd6)PrSPfO%=tO*3uN?jA<1i6(k{@qA"
    b"lDqdnl_1KvObJ393Q;lVUJH%q1Odf4=-Pvm0K;JpXnu3mLuRaR4W#O7y%BCr1~aNsMHO|Z??Y_zOYy_k#*R-(446OGR<J*zj-!Jv"
    b"I%^d#y^z?iZI4T!jjaoNr83#q^Yf)N^}=(RewCS=A|KwHe(eP)GwJ^+h6wpRrKkn1Zsk1%#O-)yKO-wPf{6km(NsHQ!s^eHE69q9"
    b"y(}DI?B9sUATXE?KE{8AL-!hwte$<l5b^#VlrHC6F3jSpTw)KMv&W<LEA09)II{mqXwKKSzLtzcg?$1^=s8v8EgkXmM<qjW6C5QU"
    b"KyEVlUS3zbv}vI_%PmB=fpH99qdSf9qo`d#TDsUaJKAZ`5{;4!Nw-rtkC5`vA7Mx8F|7yX-&ov1jmU6tu2Uky9YdKmvf`zyvWeRb"
    b"IJADweU|?%_-#fA{8H;sXM0@vX3|5d<9LMtd67l!RpH>xwg~2%3enkrg`yoVb3=#EhGX~OEKE_6rkV|~6J7Joij~pJZ>DQ^+w5DU"
    b"wtxplke?`0fpXq^O+r)T|9Jy32@HM)d0d<tqi6a~SWq8bCdP+{m@u{qR```q7a0##e|~jfERj~!sEMkcE%(H5BY8T;-k`Enjmy-x"
    b"pf5F;gz7qZ>6mt?Cy*^@1yA=1E{5WqrPWuykNW!3(cOkYm)lNwOq}g@T~X671hh$}q@2I)pBilT0iT@L0cA_}Sz0Z|^ARQulf>&_"
    b"C-4}^;+n~-IXvOCpDwH-MT&X;wxWFL+QNHaMbA}FxJI|R+5#~c!HwA=mimzebhD1bt&S1FHgo+w3Tx*&KFnZ$mE}w2H*BDf0bpDy"
    b"#J}g|vHQUIa+;}{e<G3K4;iP1tH#bcmGylk_LPTA!yiELV$=mT$9q0qli}x$Q)f|}D2NZ%7~@L~O}a@XtYJ;Uc0hsp>Z%djhPsI7"
    b")PJ&89id*0(@6BQ*96yr1vm80Zl}W6SbxNMHT>aT>1*1HtX*x@gPSfTbEIhj?UOBNQ@mZMb3swyFIQV?wi6ePI~Ed8EG}?W2u}c}"
    b"d-cI`lAe3qS*hs<YbMMj<_SL}C%JvU7|q9AH5YfDl&4ZTB?hIFbAh~&gSJY@gRME1J`iCxRAZ@KC_MY|j@1JHCWy*B#=sy8YHzJO"
    b";;hY+Tejdg;Kdn$GaCzyT?yFXbJ)n7HlA0?)v_DZRDxAmK%`STjR*!0@#uk)6uM_<e)@qT^HYEx-uG(YiXF0_KvB~e$7Nm<q7`T^"
    b"S{cw=voD3TP89OrJIGArX4032dmoW6aNA%QWQgoOD#m2kxQ6a}nAv_$A~3S-E(QH#Zdmox4@DE+9$r7m0XeeStEe3MdqIdB4qr92"
    b"InEI#e{ecU`l0n;$ba78)f>YTb0w!K0Gi6WBFKHWnmL|z;QXqs4B2jAL+_~Akm~4IFWOaFoiCoE=vL)`MPx+T{c=!nZ)WHyUiZgk"
    b"VTS_Fp5K?+<5%*kFe%^9T3Hr%#IUtWnyS`ESP@gRen5y<5dKW#*sy8#C=%-%mvwyP1=Ua!;PYL@_jt)kMZ$OK)Q<NDlDZpGoe7V|"
    b"fOK0<$#m!I%}ddfxRTmm)jmfPg_DMuw$hmAn6dED!%Uk3S-~S%9tiUSd9iY`Gs(jr?|6L!?h>0e%go}SE_q_h#g}tqY1B90A`Qo&"
    b"x0w6!zS1a+7pc=v;e*(Drd%3P@41&9xzyL76&2S*pvRz5OL^cGIo3R}h6x)rcvK-)i?w@(^I>@_U!CuqcW(1vgnMu_hBS;Ycu-Ni"
    b"1&Nt=#StLBD%0<ekBI=TULLkM7PL9I{VA9Xb)9yHx(-CqvysuoVL<iUn47%-A9KE?wxNtxg|T}Ndr|F)o6kFrBl&rP{B=A0T>%OS"
    b"yfT_WK=p*YUVT_$l*)<3n$Q~#=mFNhtT(ESZ>Aq5ku7N;>1ZB8p9+2IKFWnxpQ0I8ArXj$>Q2zUxO6Y@D(>0M+tOr81pL67^>9-A"
    b";Yvni9<`NTU{yL1UH5VimZ6<AiqvIkhuhoLjl>=oZA+#$L9p!|S#~*cnqh^q=w9K_{t~({{LMe+Dk);@k*OO?4y?lk_DxRui>t^{"
    b"BUS+S;?bm5$FJ}a>Ls!W8<zy$AX8&SFJBo|ZPc==16RHm*{4~($)GwLP4y3dpi|*#JZ^kpB2hW2SN&NKb;C~DP(@|XOD<$`yoE<|"
    b"q=MGS)xIdk#GOictvZ>AydtTGuo~l894J77q5@rmQ+*iiJ-Vi=xpqEe%*_TUVH&*jH}DUozC!!lvf2!b_0e1*541Po&n(#Yim!|6"
    b"@3wqlpD0UHWCaSOeDA6`7S5)$5<uLZ6YLC|w+j6;Y#wg5((?`yA$==X*Q)fW0$5Y#bMF9oMhQv~JM)F>;W4s1mD?ays?%!M6aIA_"
    b"$lVe?j~}3XJG$dr1&44Xf&cEKOJ%ZM1uZ2@z%B;Mcwl?PhcKuAs5bK_0e3Q60O1_+;y3=6n89t2m&K*uQtRUU&06<`?D}3MLm(LY"
    b"Puntp(p;+Fl&Nv)jv<I!Myqiut-o=sQt_bJbH9R-;bmu{x9xT=i_{$xp*Tl^dOkJPU!Bzuf$eT8$j)W_&3nqQ`3uL1Jl&{(T^mNX"
    b"kCm;WgrKsXf=i=8e=!vg7wv$am_%+GsV{xPCo3hwq)qn(1fX|5`7lC1dT#zTqKRDV1*=*eowIXddp9o`GDEbNu6ovb1|-#iAqrFd"
    b"ce9Lk-2%GDr4abJ+TYAk&!F@;`C6?7sEttw%D2Z-cLR{Ng%HX|M|${g$<lclJ{j(4eZmfV<0#fbdG>##z^-<DYrfh(n3wH|j+d#N"
    b"Edj9D7XcE@y0X`pTCIGW!d~;*8TOqBWu5=WYSf}+$+TdT`3si$dcOm6yV$lDPi2iE-BZ~$S)~|2-m&NMXK&s#fuBKy?2!pDyi3<_"
    b"%T?B{uN3SsDpTyLD=K7RmSMA3z)a^fm1Hd=;`FpesEhcYQMc<Gf#_^a+r^J^4lCAB8a=$3bi8(xRTq~n&@Q|Lf26_~)&IXVhcaSU"
    b"bWp~XIMvlKRaocS6c8qF3Dnmfaq)xOo*0cpw(s4X>)WarPrQAp7!l@{8TgF1S;J`1!n7B6Za~gCDlxxBDRr_wr!v7jENrBBeyD3E"
    b"wtAQ8$CxKU<N$TMWTYkz71qpQ=a19^Q9i?%bK_~xkSHCiqqnDG*GJ6e4FUh)wh=N{Nj~vShGSf+uT*cxh2-$HL)L7@1Y6jtPYw*}"
    b"AcWu3vUScIFKfP&q=8qPIGcskM$@slKq7E>oxDSTL&8J+2QMgh6tD*^$K{5wAJHRf`4fnua!Oncnd8um`i>_2bnPGnuA>k~+8sRL"
    b"M%3BTw4rmO*a#fBROv^54QP?@crI~J?80b&Cc75d@vk!I*v|0R;e00x)5b-;5VXd&K`mGiV3xTePym5&O5o5$=pbS!OgY|0;?zxQ"
    b"*lbO^)g<+CrD{EjK*iVba6T6{ANsYL?w`F)#L|zb>;|S#==QvEIG;&PDPFSNQ;qx%>e-D^@m$p2Yi5HkWilfP0xJ>GM_RM~DrBPf"
    b"2Aa*10k5S}Xw@DO^R^)!=-byF;P^Z5Y`f7#UliLZ3(t^$<53VxOQGgS+lU$RL=284Ksu;v9&=9v_qo}xLaVlL%9O%ALs5%c3f$th"
    b"kis`}my)|U^_6QE@(}iOJTcbG(UI83whM-s(69lXfRY7AZYZp<{nc`4`a5p{L%`7c_M~w>hp<XgHQw4rdqlB0KUd}e6$f=Zdu=7-"
    b"nN723$Cw=e*N{n=zssG1q1?(~^zVF=xW*NOcX1<{P5w)P+RB<lvW_B@S|S}5?0(-PZy|hp%RV;&$t}AP=R`0Ifg)hWGRD$GMO;+5"
    b"IB;oMaH(-W^##9$dwCf(m6WO;7rx2&<OfKKrlBQ?b^(}z-|yn5;A73VR2A<bO>sPR#2)AdK}K~+bvx=5e@_z%!8cE&U7|4}ST|3@"
    b"1CO@fC+mAwbJ&>c1C=94P5ks$NUBU_wpoM4exl$E3JW-}y>VsN`1dyuq!Lpx_-4#cp6i-ha0dZCUk&4gS02D>44T2%$pdgY>BXI1"
    b"u=$BOUqJ5!el8UALVZE`uZ8f){vi=&`YRa=x3~*vQ_1_%V=Ky(x;h6n_$i<@Yoc}*a;%|vEPe={#Dqc_YtI8q(97BW$}qkre3_FG"
    b"n33L`&JT%nH?RYKNgYY#Lf#kP|0CbE&!aOe-wZ8UyLA>L3{$k95hi*2rfU#3$=v9U6%HFvF&KeMi(~1vvrBbN+x+M!29m<Vsjn@l"
    b"YTJ*V0qdgj9J>A;wO(UcmDW}?m3QsdI84ohJKhFj5_!GFso9!(go?;(xy^f{plPcdG8ctE`FD!cZ6APvoalzJwfnx4mH-n^ErtHm"
    b"s>6E~Y5J{w12A_4px!Qz?aeQo*1EDA4w41#pn<d52V`HH07rD*E|DSN_~|)0??IxdfuNGk+gPssnKzAwS@4dhla|vveC~qGTsbjy"
    b"+hTTvh^9kU9`=6*<Im#z7+2d7$fokozvPpXsn2s?`~9WN3d~~9_s)&P@e3TgBY{Ip&+K*W-Z?3b&I0hq#rm`}thCLUNF*OIs3{vP"
    b"ae9iRgjDzN{&{YR;F2$k;EcQ~w&{(i=9+fXQH6SyITtFCM#T)%Wwh_=HWXi^VT9-$U7!SxchoTm#Cp}8WmHjwJOH-fNeuZ$DESXS"
    b"3Pgm%L*Al@RV`ZnLky@!hmL>E)z>g*ub<s|ZjRhMX8tnMsb=zfvwO!7nb_<~$Fb=}sbLOb6;H_H`WwlMi73$f<G6S5Udf-KCQL4O"
    b"rGL%fG<<gEXM?W1k>O%ViQjhi*g%$s4F*nUlAILAFPhcJV%-E{zANp)Q!MMmbr2?x6ea`*;SA3Mbk-P|$&GLO|5VUWK+^iJ!U;G2"
    b";@S>QFS~DS7epvS`ev3F)3U+gILf|jQnJUG7a2pc&WwZHQBARx>$CDf0~ZryypmYnYCKf~)eP@|;ZT)*6`((3Y0<-{uOM=&kb<fJ"
    b"fbx21ipL0Xa8FcXKz&0Z=+2w@l(w1$;75qs15T#JAyDWG(lfDc+pbl5w#(^^OIs?cdKsDY=Y@}rv98c0qMBMNB$mb#w9Hq%We6Er"
    b"p0viJpvWVJ83VX=1UX7Q|EO<@3l!eq$U*cVObg$`wH3UG%a--uzv2443tnyH*X$>Q--dFkdOrjoI%_a>=k-Ww>&M;(qXkFLyU>WT"
    b"j7q3o;w%nwD7D&WLEc$WcX+V@%<(vZJq`LEO%CXx!_yUNJ!ME#OS4UMG$iIe=NGF@h=EfXk3POxU+=7JHWEVglHYea+Eq~PRgl*~"
    b"We2>l>NE-?eNQKdO)$b)J={gaC(2Qm_+O<PpRlF5Qwbdk->TmwR6W^?r&}D&%}bWmv9Y@SuSu1#Hu@p7GPn%m?A9f~w_bM@lUH`U"
    b"NIm`ld9{Rg3P!^n@E6w`3Jxn_AWgWOC(n)}Aw>#K#Ka3<7h#ZDD;TfgX%A}G$|{iSr(`Vq@ljt#X|A(td$s8-1d|XEn#t8sYMe4("
    b"=g1aA2@!$47z?AH#TE}bDmM&@9<dA*VqpcPd<%9RG<xb2SpRsF3<Qu&TEc&P$Cf>kNY#|&68*vtQmDV2tW&+jH{qt@`jVa*ywp*m"
    b"B;J`i@J>lJJYce=8<A+RoAVFjZMB|Hx&kt_f|DQjnLorrMf=xwwoQ6s<5*O~=lh7r-DH4yz6D5exwp*?-W0sLS-#gXFDH2HKwEjM"
    b"lVv*2YO>9nPljp_oN8FAmgZQ9<$@#qA#I3{=AYNk4A28eJsK1cg05nEX%vgclESv{N=UPF8Cnq>7)1iVhPc~{wLWiWFDx#GHYLsI"
    b"?Yp5IMvNm?27H4TsC+%Z_;(Kkv-HM)X8>4uzbe;ls8mo{0&$6XwiI?|UB98jR6v>L#Y?HR4@oMA4O1)?8)DPs&{=6Q3kV2-_iFzX"
    b"AlyWjswHk9rdsLD!r2={@;l4WR*Z;%WXwLgx>q>+va0txR}?$9M}ddA_)C11dASAG#6=z+tU8jPS*)NC+UMIprD$zyOoeTOUsYc4"
    b"bSPW#(HfSU54(KDhBkz0+c4}gw&EE&sVP0+-e%ba$s9ZU(SiqR48CJPDA`CLVf9F3Z8M^{i)I!PhayZjkeRlRGn|L`qGkiHKe~3r"
    b"hq`PT=tV9_U@&e5w#!+r%dLSTivRe68Meo~#%tc}|JvASXeGZdz1v)!3VBUjI&x>Q`cbcA4l8j`euqILbFWLNZ1n-{wN2i-k(a?C"
    b"<6-?w0q4o>CNiNUVm_=C&7%%89OF(WZ?2K8^<P{}yP+SqY~msq7)kIA*}E;gO`>ev1+G4`FI$X;a*d`e!ZZts-9`8-s|3)$2R~#N"
    b"_jG!;>2pp38iaM6SLgtFb)=%uB-6_Mm0Zyg2R-MGJ?<wgLwqxRdc13+W|so+DG3I2fC#j3huPJ-6?jRJnc(AoYd_<|es7(r6z2~F"
    b"K*kz=LuZuEn(!`9koV0f1g&DcY4#F$o~QnhBfF^aWLKUAZ4%Dq!^(V(X(<qj!pLsZKq^03@4v#gH?8*l9-K1$MILie#w#4Hsm=7j"
    b"lU)Nc?2Q+ELw7it3S)}u^WBmni=?=Tk(@&Sl34qPJ~xy&Xi-XR)<fe+cDCUe;~>Y-#lQ-@Tc=Np!KLnJ{1(J^p#}2M1eR!?P5Sv}"
    b"*cA^~yTv1_3Gr|0Ge5Lk*=aG;X^t#z2#03oNIM6OPegsL3WlOc$7%)>+hU#&CKU>`cLQJW+%`p7U*@@rN7o~Zve9leg0}T88<Dvx"
    b"RQS9qNprbd()JzDtGKXj@_~g<irkaQ1kr!iD>8M5Vz#Ecs{IgptF4N?!H)i#P6Oc{CSrTec&mH+`Z{uC|4<&w>#4*6Mx>5RF+Jw$"
    b"P3Q~fUIV6Wuda%(fliM<Do07+djZMyVAb?pu@LY5jcI;5gs@o-1U|-IM~n%C1DuqR%Ief!=3ZE*NFfPPf~%OzNh+ByeXt417|+K_"
    b"Zoz7XTPIz;c>WTUjUz0pW<x?E<TKqgU-As0K8an;(9d&samfR&BnYp3Z?*Y3vgzLYZ5-3rBBDPAwiJlqlaU~6TH;4?Fp-1emh}R6"
    b"sMf2(3Ts)CZe`U*eBefa6CC|v!iE2;OQ$KHSN<w{xn$0{5$ZUe1pTxX!t%qi?a?7?%r1sTNriS6lOfuYDvKw^B-*ji6${!(Ed&4N"
    b"^Sj3CgdPbmJXPm8q-j9GwCY=@;#%qrgT&+Yfo!|t9tUJ=dNjnlF9zt?7DffBwn>xQf4u-*Vh2vEV}5CH(--p+9d)<Imh|>OpK3HJ"
    b"wk+kSwuywZmNDpCexH}f5@*mX&2?4482C9oRiTW!?~%NQB#1NYyG<9vEqgyHZecp^9KtRrjFUA#Rf}fKEzfqMfMFhDknJkkPIN?c"
    b"S!}gC(3`XDCOW#!=5Z1AouiuCd*-Yg9#<ImH!?h7ZTgz2JLHr(&cC>9w}!|#_H&^m2%C~As^VR>P6{DF-MqW9n2n9EqJu~K*U$ti"
    b"_ZgLJHQCiDhynA!KniF*E@J?BJdAdSmuq_)Ls@>38-zvjE5yiF1^w|Q^tgRHO3-AqU&#e>)zT)dmb{i}g@u^uw-ob5To_quifL*>"
    b"a1rf@z+oGBX~l~ezHd~G_cLn4Dp<Z!`2DF|5&1FtSuZa;-8#6fGL@OCv_SLf`!c3pZ&fWGftSv@P30x(=@F`MgST1bUpeMG|I-fm"
    b"tSQzBJ(yKr4U4~;`9euK!`wtFkV_9TnJu&v(OFKt=hgJxoc(V1Aj*00pdc5Wj9SOLsM7fW;m#78FsC>`qNqY*iy%WhWeO(<Q7v1y"
    b"iJD+zH~G_LFAM4z$0^mCSK0^Q&832W4AKCl<yG8gFkOUZZ+k;+@5)karDhJRF7RP#^1c_R1LDD&5qgE?cv+iZ1icHpDP7|58Y-bG"
    b"s{h@)-~UPq`DtaQw0g@%qI%#k#r}0eQvXP)wXIwNyerKBp{2H9*#QF-W=<Q+bYAc>P9nMV1&h*Z35|6yrvms%2G9`DTd52?5O{f!"
    b"ZUQuy>#Omz%w6*3W1NA*-u_EwE#$wVtP}Hs@{<tlY?<UG9AWn}@!6)fs$@06cU{%{FC_<fuD5@MT#3D@idonrg@a6_CH$w1GdJLu"
    b"q;gG!v*{8!WNEqTqdev6(iZ(UcR_ATS9G1kL0aJVTG4<zxw_L48!c>$o&<X_%bcO!c)kKiT3q9oFv$RI-_DL7DUNXCfy<g`F78CH"
    b"Jm3U0rbZnZaXv*6Rl5J|u14tXk6kvlub9yk2f<}(5I>7S+95Z&;C7n7IHxVXfO=+RLH8QUOrkBk6#|ohbI&l?-aBO+Q%h=NiNg+d"
    b"FxC}=2P87UxL$qiHntnB0@6bjxk3JJKT(r<_`?K&X``vM36wHjGL5fO&7XfD`)LR>H>|W4vo5j|Fry#V@vB{vU=;Ye=#F!;_u>U2"
    b"4ub6tq!fp1)Fmaju@(G>>MkcR8^;X@x<snR{6Q!(4E2MnC?D--(RW7=kfO?QJ|uIr><$~7-`>8=54zYunP4FWTm;zfCiL8J^eLo1"
    b"Y$x}FU}d&9ZUp0;?4xfYMUt7ldXuZ&fCHrp<CUFEfMk(58cQF^pg`AFwp*NZMz!cjwPJ>77tII<upeg>^~HvtFoC9#u^N7R-fdX`"
    b"5E0PTBOVK!XY?IVF!GR~T<lFdnXa|a37~LF{d}qIthw{#)i_hTMg*S2n}`M-(+$xefHX_`b)Vc4gQZ_%rShoYg&rXiAiG%JS>~AE"
    b"0ogd~{N8YhFn4!q<F<pf7&S?Cay(Uzp{7w!JX>EwG$n(d2pjgJUL`slMPUom1$7;!4I-D}9$Ke!_ab)~gpnDN*mwZqFd@bqAubN1"
    b"^|y2#p5=YLC9-?@uBFgTGcxvRL?Hy(<BuQ}l&R<#3$wXiVR5_@BY=B>SvS}2=F?<Fp@iKU)}r(^(&i}-!$kGA26_l3mPf7Em53@}"
    b"07{^bh1Q#V-8%n}N<oM2=p#|rJ$y0(N5!*dLOTd}QNslB6+tQ-AE$gnYJqJM6-GtaNhJkS9?dfa4lkC-^msF-d$3iIQnGXMhhCyJ"
    b"ES+c<!|RVAu+{UMHK*o3?{U-v-Cf3vwq@bZBj}ZLP0L+FT%IShVlm{yi^Zz{Bs{I!yB`~7*hrGgs8-64%dg9BD#d0=C~+Kmz=5@r"
    b"#!=x}9`IwM9H?mm#K(z@ha*EJQht_&4L4KnOQp9K@im$?NL>LR<h~`>H<4(s*xB59R=gyH@&a#f%hsU~l`KN=GNY}ICN3WwEN)vs"
    b"p|#(_*vG!S*aNlrmN(CUxcP022&fGf4#6L%$3XJ5#SUM{(fcBKnL+cKvD8c8Su&->xE{6jhFtouRXXH-!iQl{St5@KD8GJ{`rIqa"
    b"u49IHD0QOl-f^owT<V>}5h@Ua#gVOBw7itXy&V>Df)PBImI`1e&Hf%BT~YpY)@V;oGcAA?0@4vc(%K`*p5W7xBKLW(+ikprjQB;X"
    b"u``Wi8y1$a$MSm?_QN}jwo|DNPkxCUyun(YD{nYCU(Zji_!fkkJ|U4<YXnJ6S5SNQaX=JYZ_SMf3Ks4*YsEPCgA`e|$~V}Wq3c7m"
    b"Kpu+1h1ju4noy4g)w)&U1`-5=s5?a4aJ)aSR2ax4>H7bA2WNqhfnF`;Bg?9bX1`noHJrUlbZ5ETIpj+OW2;2U;dF<Po_~il&@}K>"
    b"H=Qy6on})}+HzMCXYKe=KP=?;h>Ua_&O7|k{O{MI$CNI6;8r2`Im{Z$xO>*iYP<0QqWSEUaT`4=G5EPcO<FNg#_kEGDc6yiD}5<k"
    b"L+TWS_iv-6<XJ-{!5sa@VcJ5+STh9Kqa=uejDab)ZE*h<rDBUQ6`I7<qvT@IqC5MRxKRWy!gl(=#Tz_ueBQGw8sahKRVdVh!Iyb2"
    b"YbG!Q?R@?K<1s|<JQOB56?W+JKXRi40lcGFnX1k-cpoaOj?o5N8M^BLAod|o0LwaVg)==Qm<1QjjtB{S=bsFSnmYLZHRSgMZ`#%;"
    b"N)!6Q#9e1Ro4RiziUcUAHBxF_&>t;WO{s+)Gv>ZjrTsLt`28}M%rLx!$RmWmkMDlie||RhF?Emw+pZH6KaRNj;|;RL;U%(>e=f9K"
    b"qyuu?$KzFX8lhf4X6|TuTQ~%u*EXpNz=S+=s)GH}(@e6>Q2Xy`(tKANFKmZ6`j#weM<RYS$4lEBR}u9GV>3cTf~Nc`;q0WL&hsR&"
    b"!xMs>T2gyXfP$~;Jy8QslBe2DuK4k$HMT8)b>_pp;T7s45VqU=3Srh669BPcy<<#5S-JFL(K2Q!f*)2Oh?PZhz~VX0@!tREQQmE)"
    b"(!7vfN}p8zZ}Dgd43gCcpqc~@Z8ViN6+~*#0L^#fI^;KGS)=D0Ud&`>+kNGw@P%-CJ_Ab-{%gSnPHR_SqGRGvQtr@%M$1-KfJ%$j"
    b"M{;X=?SAppKac+k4Y-aMrpaNcZb|<YEq2DqqQiC?+y31hSjZFtXsdl=$Y}x{q~8;6z7s|mi=^8CfSoE4)j-TlWL&(KH5%GeS%u%l"
    b"xj^6}uw+w|?U_<~vFSkEvQL09PJ|SIGG_Y>xhaO+EGRL9m=8x~cGK}JUKkAKVhQ*_i6F?4>)w9;iy{k!!bb*Obp`OKzOzk2%;?V_"
    b";s1yy;ahbW9J3~AKaYc3OD|E~QL{FLhBq0){d<Jc4d|End*4=|siCf5lY#y%YC0%4(tOYqL}<d6Gg=i*y(=Jnjr3=u6Q1oLrn~CA"
    b"G>8Hxm)Ce;?@r<Kll@My<jJst1`<QaH-Xb7%Wfen7A(aF>$BsNtX?n}Mkb^*YK5s0x78f4dP+uPaTvXuS783>cX5;$3**N{TT-S<"
    b"s)bM;@Jcq>dn>#xZ$RHZWIfyC!$${2Zz#6s6%iv_Qp#u<Bizmm=e&|N5<&70vUSV<dVEQmtt+Rb9OsW3zNRzp@k^*pg^>*mz^2Nb"
    b"_m*e#-blv6?ttm}KK?D0pji$bg@^1g7<8qiZ(a8eo`!1|4dR$;M|*0#?R%+EHlcYJ-aj58W3&0jb=S7DZWu_g-yC(0sWco=`g}z~"
    b"$D?@#DatOUFY95^kD66&y>Ylf*}SM>uN~|&xeP<VLruoaS;W3<AoPsh8WTQ|F{I_Y1IaX3FR5TPK!K^ukimvB!PGrrQ=y~oEc&LG"
    b"^Vc<n*6zPibyP*%lC?J<E_vH!a#;SU3aN`!4f@6ryZli!pR1LfZe3JS4+c*Lz{;cAzonQ_)8ja(2FsePxQxtJGc)B2h-6a-DcY68"
    b"3L08^&sl_z@xGKt*rc;biy~b~0oGF<00;F5fSO2nw?Nfvr&A_GVd^no=o<F`)JL-xP7kih2<H6`e?3<rYk5(A20N~~2J!54K*03r"
    b"#NpzFP~nKdxEL{G-<ye2SSJXY)%Brd973z@NVukwS&vj+#TkFH-I2@eEeVcvGH?h5zFRq|<!ON5b~K9<7cnto|FVR$l`2-H@*=qY"
    b"8DqEsLp<x&%g;kwmf{PQ4}8YBiLrPO6oik8`6rlET|+$gMlhG$*RQ|B;)P*+z0a6r7fT2f*P3?HE3yq+)&FCqN-e)@r{TV$7q-KG"
    b"3k#?zy^f=BBk|<f;}5%>aY$5Gaf)@$?WzI46HyAOOU5~rxt<%L*P4V+g#A1>{)7gBAuN;^O6LINVUQqk2x|%diNOGTOaeU2QVuan"
    b"ivv>MDFvqAWefb)5AQzelagkp>MS}i0vEkk{#P&C5W(0gQO`{ME!EdfLiJpYCnNU@6DcVfYCh59&2H=BtoXHRJf`JvW=J}r5!M0q"
    b"Fr62V1I*{t+)<SXWxT%WJKeNk^DN)Z0;;|cH#TJ@l!PI^U(1*LgFB7~;DN30Hkc@QF^EXYRef1h!RX>cxaWHCgkeRk>;ybp2>+;N"
    b"s(Eo&sGD~Bdzeq6-&*`uTKftC!DBY)btQ+^#oh_oiVGSpcktdXIxkY>Y6>bEk3!oOZ2(1#md@&jz;w@<JP~rIvQFC?*1>=UvR;K5"
    b"w%Gp-km*ZE5(*r0=~Yq;d6yv1k>>}+7L_RgvQ)w1(i!-U^5DkcG0IVwXMR!|SUu~ZrJQDQsc<khGpK0qoLO+=NTI{^Va-AoN4M9S"
    b"C9&(@gZug@OUnYKOD;-UU!IEnJmF3@T!U*c=Ynt?UTMBaeCRrj2mk-TO3dt2X6-9_B-%r#)7o+Msq!`dTkEUn#n!7PNfRRYdRB=G"
    b"4rU^4>s~~St{vSEV7o*ksC@h^<1^hV8np@B=)N}CU?Duaz1{na(?srY!`a;St!u3sAU(Qc<$?Bu=tm$lQ`?0Gr%M0@Fug5I<EQLG"
    b"s*yNbAeqHCS|3M4c~%UDg{;j_0Rh`WN2uBV0T&I#Ldekuu(GebN|W%XPhFzh2FCIl&(Cn`(uVJbgECuQFZ>h)eUmwu5mt8P3C_V$"
    b"kTAb=tC;*?zGf7unvz^$(!>4H)!el+mu?Lk4N%kdkALPVSO-uPMHh3z8UI8P#Yx@kd1dB&RFFsL3BLKI(L5vmi-{rxxO5Z1b1XQh"
    b"ucce<XP|)kmb%dD7g+GFgj$!_ngzcXkgz}>83S$dJ*=Yl<UBDBQ3g!r+71TyclI}AB?L<|BKf)h=*G0BW#NU6m<j#<BC#ODlo@<%"
    b"dZTgkyLtvhxJ7iI$PZ&Fu31V>M~GCx5!cVtb&j-dF0|CyJOLQVl2J_Z0W!G@CWj{Xj4D@P$s$UpiN5+w{tF(ySt|}IUCz6y8j`C`"
    b"NG2f8gn+pIPKOC$;!(T_*|*u4$GZb(s@zn+Rrt>fGsz;nM>4DC*n-be#RaQcI{|DOoyE4d+TV6uo_}-EEwi?>|NGq&>2tvF?c2!*"
    b"$yT6$A9LOdvTwv^5RRI8F1Z@akv4^WsHC<Lp_=IZIJ1AQWj}PaaJp&<72&^2|EAkd5m<`E0A=+b03LS;X_=BXN!$YrSU-&W0A1a-"
    b"ldoMpL5Z~~s4_(PE;5tPJx$(#o!fW!k8^wr`K8^uIJ4F%kVnSbI&Q@jPpT^lE{!|xw@?1K3k*Y#R4VB?Q`|$6_9zRMof93o4oU<O"
    b"N2|GO@ksb1fU@RiB7>gw0FGW+3CoIek5~4vf}g2P&gCBm0N?Pezmg2N12FK!8qk&+B^UNslLU&yVy1&0{@Y0>|JlWaURTVt9L9u6"
    b"og%x0X+4urX;wEo^wndI{^nq!IDaXM`;#+T`+TuIhZ}`h58}Sn!Iz#b=sdjm_n<9UPepau4}VUT1{8daDeSjqOsZ|rp+Tb(m~6i4"
    b"Pu6&#@KUz>Vg<6NH91`R>Hv7mTuC*EVDhq=Bh^0+Q<O#05Sr6X)C?_*4Ej9`nA+&dNaT~cZ!+rztUX_xI9=F=M*0Lpr@}4|7AKfM"
    b"m@H?MbOxm>-9u+LC6K8e!&!Kincj_9gBY2xRIBXqIRL+0>6-d~Xhjp`gA<(<!^`7D-PBtcyu6!8OPZ(6_HhB1u@m$I4L4``0v%+Y"
    b"W3ZIh5FL|=nC&!ke87AIA#X=H(pc4=Dy}}tmj=Y3`QVRvk5AkDWF2S+P8byN(-t_AB7;P?;9s-R2`TR)*&iNc+8zr=X#tJYu^BRK"
    b"E{ZZA%PZGu(|{Xfw$KuQMrn~h1MQ*+CC~~_o2oQGA0VJP1ST@~k|pTj*D%Zq|7j^4I_3_qB|qF4F6QF)*dK|kXIhCqbPry*@zyk{"
    b"dAO`Wv-EN9<9RoZ5iw;a=38kXfC1_&wXT`+h9R|OKVrSSWPZ>D{E4ORhzetOJt+Fvy7GGRmS0TDv=J!Y*8YDWyJ}3v*&=O3N-L=4"
    b"%kc%#2vAl#J5VCe+JO6wGmaaw86D{$3S4%WDM#kgp!J@94wy=&ildC{HbKk3nGV&GO2vbX{hC>C`!?}#eo^+HU^75NzJnCs2d}J0"
    b"*9VWomRAR+1?j^A1_G2#*y7b@>x7})HPv<pCHkK@ifAAy9u?Tr28?CUnm+?i&O!c_t>;C&7(>IB;h1Uz+*OUrHQ6xIV;mdH;7h^Q"
    b"p6`B~HvY^VCf31I;S@dy)9M_8pKjJoA$hbD!QgN7`DDuX2qDZkM4(E*F?{j&=4}-p;Y(KrrxS{E)*SYD{|w?pAggV(Di57xRSOs+"
    b"Q~Y*!lLpLPAU0d&iN)--W7Ju2XW-@sB_^W4<}^1agnEd^*dx|gcWOU5{I(nt>Fjxoljus*=jK*LRg=%{&97a+2LZdWgU4XA%UqaQ"
    b"h1Vvz#W3|y!KP*q?Dl?nt@Fhw9-?y{fP#CEY&$QnJKUi4f9&sBu@lSHZAduOS(tpMv}Y~tY(_IM(l#g<Tu#)8MhoQ~MU@7^-k!WV"
    b"YJztyQwK<oMNh#T5z)va836r6vcUDf98g}+KOQ!@em+ELgbfo<Qzn}>yl+^K`yzd9JZ>Jp>ckxV45HSvfKfEeoEj&(Xmq$C@3l3G"
    b"v1)bM_m{jBAE4xBYnQoF*rB(2)syW@;o%w+VOoOSM5y1zncxVE@FKA5UEQ83h*gN-L!+67n#1ney*9$mUMH`(#ZolNq;1mEG9}@q"
    b"^s~cnA3Ft>xR~z#VG`X5*dlM)ltd7Da^XJ;?Jc~WgCwD%$qezC7}%#68hgAm$~%EB@Y`(XsoOH#5DtOP9zS6J!Egz9=$vv<y&K|^"
    b"Y)CT360Sh7uOhvIkE_2fHnL)MP4t_*Uy;nK3%a$bNEwH!Gjl_OQW0=Sj4;#k;6DQ+@ecFKFYWjgm`JK+mWKaY$eYZpvF=fWtgQB1"
    b"hp#Wf)nXG5tpQv9)MnjKWs1!L+9)D3v8wQC<WkzGX(B@a1B%)_RN)(=9YG0>d(2|tzi?ai4rjFhT>)Q&Pg<uBSg<6r)akBX$Myan"
    b"zG;A0i_Hm&A%ju5V8`i-uShl)#P7`-LFZ%lMpi^5E6cCrI3v*^*!gSr4Ob_{k;FSD;JfE!Q7Y!b_Pu?lwC^k8mK5JE=gLy+5n#QO"
    b"H1!v90%hbY1r1P-PsoOKQfBYRoj>PNnPhN3v3@Ia1@?sP)*;vlE1WO*k29lZ!o<ym_#1n!j~Zkix`cJYa+q`g(6#0@eH<S6`{H(<"
    b"4Brtj0qGZy|4f29k$>t$#|oove-o6bX|S@r^`jmm$ZE)eWyb>wb&g}2weaT=6gYD+hzuv`mDS?$WTMoJ0k-h3C7dmKMLvq|&yCtr"
    b"=Bi{b>4S_SjTEv)lnoAf;dw7gK^GcHm$dEuzsJ7rkq^N;rm4j@ZI5#NlyaEEE9J$fEUmSKC+Th_wr<;JJ;88qP@(?C(h)D+Lm!w="
    b"1L7679SkevmDz2l9Z`Kv6h{)6f@Ut~V*1m=P$t@VZxPd5W>6WMV;jAUXIC1Nx{&MVe%o)kuy-$H4~;V|d=c&96M}`cw=5n8e$&W9"
    b"Qo|$-;SC7G<ARke>VBL+I}$vU<+}ls>w%hi4^6t;2GrLXH5xe)uL^BWW^j{}E_{KAK=enxrd{%=ic29t^o-iyoztFwMeLEFP@TG`"
    b"Ju>Zuh9b$Jjn@~@3YsK_Xi6*vM#dS`Nc*n|1&;t0Sl37ncFfQ!iUPOZPVr9gVUl7^Vrd@wze0O<OU%M}Pa>9-OU2!Q;IDx<OPq1Q"
    b"SlFMmS--A>%HXsQ4{5qvJlnlwnTq4mmR0G9YpHSa;|zu}X!Z$$HYHcc6EOO&x7L=hPo=U+G$?KzI`6A(`vp~#<+PiQ#yl-!31&l?"
    b"YZiY+rjpl~@SJ!5+!OZkE8n>Ob9&MXWM%cKq(E<||5VqB(u*^Qtn?eH;G)B|h;{q{`Q~=l00tT^k%rU<P3h%@aBm^vJSCZ<b}w$p"
    b"HY@OQejZUHdO@$eiXCSFS8=`pmSIqO!uwBeKl5qY{euhq{RA}$=~8WW^gVJ6VuiP6{Izl(3r8$KUgXicT(V8<IN8c+-WEF_;|m9v"
    b"=H^3l18rD1nm{Jl8x*&Rva1;BfxDC{+&8o!jijCAX_#+x1@Hc%ENix55ab0S8qz-%r!|c_0-MT9aqCaCibbY0zKd=nLE$<ji`lr*"
    b"&KAJxx;+x^Kifb$`HnNBaaVF7Gp|?Tq}x<^#4*_fePY9nIR_u;Dv3RBIT;7}4t>OkG~FQ^qz5=QI%X}u4@g_i+K&6;mAI0l42=qO"
    b"(I{L7k{*wn=*sL5yjHnrq#*#kJPs}_Zxidf>#Z-US#pCc_=3OMt~KF?87s4!cF}-6n=Gu%!E;SD>RFp|%LUN<M$u|-s*tDbD{CYf"
    b"R=ko)^X&|xyI<%;ERKgBmpCa=&&Hd<3a{<W^wtD*5Ce#p6X&pRNMR7etHklM=XrJpQc6cLS=jYbfYz6=4&5&eKrwKM;J3o-IzVd?"
    b"l8zo~)2;{XeI9@JF(&K=^{~g?(0jFLqQo*rBapp$Y?#$*@@Bb=Ev5_YtSAnY>y6s{T3bEKCd5)zd~{t*GPrY)NyO5`yoyBlx#NJz"
    b"b9QZ2gd2nO_178jlvKmyFpicSW+ohK|7slgjf@{|%K6kGhhv8^GE%YKoYH_U92JozY%uAQiy9OZ?}@o8M5fbEMayw+!J34lTs2in"
    b";{wjpf%eDROpTAxt1Z!~iiL0biZBw8#0t@z!5^DJ7^CROy5rVbuncvqXiqF?Bkjxd^=B#YeK@MWSm{YV97qR`zd!jd!n|UO9R2#P"
    b"N4f>RnRp||IEoUJEH0Wz6$skw<7^&K;+z)MWKcdw%tISO*~qv|&Z=H;b%ZG>W}bFKf_K?WH`+);5-0ERo83gz<>+Z`2rb~S{axUI"
    b"J5J@E9**}{KiJ7?s)1;MNp;!6{#LEjF3BX}pp_0n@Kenexf}>(1V<4J|H<5&q|h~%dx|tPH?*N^n+<Sv44s5sNck~goEXTs&=~cX"
    b"l8AOd`D-L^86EH}#(i8UTYa${FN;}_n`iN{&(rZ#5dyQ9Obol7F<?;+Spw2pC~o}^+~f{Rk@qN3lAYHXc;zp%Zcf<dg1hCpNtTig"
    b"4iD;iSn)xhgA9Ldy#TRY3**6SX^|RrP)Ir!fu!&ML5q%JTPcA|EZt)dc%Bv;X5+Pdq}WYB&8Nh_NvzZ6DMlg^>+faTIgljn!FtV>"
    b">Zu_r=65RhdhF*^Aou~`F^V7}XJc&ecg}<(kn_^){R^+C08Ny9^#H}If~_|mSahvWP6rY?A@dUr#G&+RcOc}LZ}=xC4~_~XeM39f"
    b"l<jvx0iTtM%>v|4rB=>8IIbTv+NCt%$i&4Qy!VehCad3-<UoBtyzE5T`2{3S<N`?aH{0rQ-7g9{^B=Cu#xfuGji5@HnA=Xt6wsCf"
    b"hW}eQ&61_~m>P>Dd0Hx<*g%tP;1WDt^U)nk<NVz*c6%~OQj|8o?wqVj-gAFeFcTB4zlCF$I$hb@cA!h*sbZ*ojIc1@7{Byt89UAA"
    b"dM2KbI5@Tq@YzfN^JSoC7ksk^z1gr71MlVk+8^*akV;gz_dlbr29*0!d9wNKbGI0}3?^?uwfAXRP40D>Z9Rqo*p1<7q;m)O|KWfO"
    b"u^wy?x+=)yvJ5V2`^;+%Y9yJ+iK3_Y?bvzUI=v~3rA9Rj&J$W#2yy=r&m%<#+B~+mmsl!J?`tvT{4u{Io}2PQxnA#mmY%b;PU~LZ"
    b"w?0751T18fi<Z6M>^|25x*KaL`vUQZ(}g_DT)NXP26hPv-m&gg1*%nA|4vQ2XF<-LUdcGfS6+=^==r?hdPE0O7BUjKxP%JShy-AP"
    b"@YH}{7YbE&U>{>%?iEZDO&yb7@HR%^5bhjb|2T^QVqoW?EBWiM#7TiLG(JZ}RZ!2}RSlGKRkC48u3tYoOMzY5@;26lZlsM=AKF4d"
    b"gm<D+;@doAun8|CZV}`3b9@cj2;cM%4fHw%#Luf=Kbr&RJ<^4`>$8UZ2R!(rU;6q=9a}{Go09cz^r_6gM8_#FW8|!@UH@DTOj{)_"
    b"jNKZoB_MQ+d89By7Mlx|kO-lW3!<vSE+ldZrC1)9*OuLBIvM=>oMmnwU>}{u)e|IK<rh(#7P5rDDRLB{Jx!uo)D*bQtbabQc{HT%"
    b"Omd4CwsVsn)m_8xTskdE&c<4f79gzSrS*XhzRRu;T*xKBSQL~y-8AXqU3S^mrYa3<G3MAk&CTxibTG@zB5fY02=v(nfTC4kw%YXZ"
    b"MuB#6LkP8YQOvsmt2Ah3=2`r%KxJqY+fWPxhE{}jqpK7`&V-{<Cw7sEiz@V~MW99p*e%~n=7fC=Qybjk3NJ8)l<6t!$e3D8IsRl^"
    b"gKsz;Ui?;{y7i@y=>{M*+3nmKYTC9eVEx6z#t^mxt0@~c@gTiJqc^DtJzC+1x#a;(>SEvdG?MEz$b)(xVK6zn)cR!^smF0KDF`<r"
    b"AT<3}QA!B-mJZwJU|YxI(ykk>)OJrX{}8KR{s5Z{Qtx&-;Su^U5H8<H2PVR@{jK6c00pE!9{vF5lI*9az5F%S`&8&jE#m4%36xrn"
    b"3BK<lcL)WzHT(@AWc2yB$^s7F0pir&tXCOEg%yXZ{$6Jt?|&QGI*c;Pa`dS&W@v%yytv}unho*56AEa0P)pj3!3nKF7!3EQG^Yfm"
    b"g=<slXiBwk+osCsHSoeE5|t6`XOk&h`mk<kk#hHI<0gZ?oou5{PuC6Rv+gn^sx86Ur>gdsxV`*)Sve&!Z*w5$Zt2653_AYjux$is"
    b"Dw)Ba;bFjkhD(;ijg~!y;z+7ik;!h_l9em1O&({y@r0eQS5PS>pK!6dgG8pgX6f6oNVdrSZFWE-hbLNTlH15<{=q-Pj6v->$XUMR"
    b"cv<o~n#Zeu@xtRH_y;x5tdmSMrbPzf`9(oR)TOxO?wfMc{b@meDg404if5oyf|t*pDMHpAYpiL~#bD7y0#Gj!%ZhW_oPeu+-v;mr"
    b"TGW#3F~h+o@e&4!nSPO;Ym(j(d{Uic?)aR&TmKS?WW#+ddlJ>&Q^UpeF{v$f^>^q^dR9Y^`_!_$U9?heiXdoaNhE{rw87i76|h`*"
    b"-G6-7YPZegI%aO@CkL9OuqfAI+JtT4jI29de0z?e?u5pwH_}?h^^5<o;xEXr0bi#y@z!&UuxW{0(klM)&b|f~iJ+9MnoY&mSIQQj"
    b"<e~WV69OAgZF9FLc6AqI7i2iyJ>Ei%P=L%_UC{EU?R>V?)Jmv7<n`Y#dgj@o#gUEIZ65%i3nt|lao|Tu4YkV8n?e&BKZEQhi>vHd"
    b"BrD%(422yH!(!&x_Ox;HC|I~9j08d4CGH4{`R=OKl$g_MOxc>QbHNqD>qY5nJaaBYCj+_LrJoA(V@Q}0x`2wYy<_`5bz8(#Fl>=T"
    b"xKcM$E!;2_S48`{!$;75X|o<eEl-~Okvv9^uk<YylMfX;dH}s<-P2UXAng+;J4Q#G9k>jBoV1V8v+C(K7FNuO`%;T`<Cm(|uW?Vs"
    b"r~i-*-lb&329E7;4K?xX#r0d$SWYSzb-eT+d)GoHi_K#;r05Ez`b1@4jF9)0u*K7gNJ&wd4yVuN1hXS%+eg+@f4n16B5uF*FkEl@"
    b"!==I%LeI-Gq|VnVC104M&&@vqg^=Ht6TmOm1c#1K*+G)7IL&<_^`X9)U=LRWy<CqmMfvA5Apd=MP;_(e&jU>QxM(l@L3?+Flt}Q8"
    b"$bqMqHW{gi=^j^I+DLPxelEA|{9Q&qRr-xCj&zcS%Z_6#3HVit;VF&{*pM8fbI(Rt-5iJH8SQXy!J-tE@U+S4E-X;SIaRO-cy6pk"
    b"+#SBVF2_A3laa2xt)~)I#0s9GOHTy}`z%iD>MH8QO`!qeezMZ5$9f_Ae-!HLvg~66PuI(0Gc}<3&Mh^G*fY{}h%JZYt=OlF`4(c<"
    b"`(3MiGEFh4@nG6<S$$7V{<dH?cp9HYo^WgZPmbG1gM^Br#^t>vI?QHNJa`T9f0frQYCt4qfsD>jUxR)qdCOOsoXl;cu6#}2uGBs="
    b"3TlAxxYTRQr5#WIY0df>?UUP0;_q-TAMgM4=NoAbomJO<=e`@{Ze*Y=3>t;s>PW~Lqk(VJi}sGNK&2cEiIaHPqr3$$qyW9kIx&S`"
    b"Yvw`TZqXX^a4aT-eNzO`NyjEO!hKLL(3J8#@$&@uwGf&6oDZ8jzp{cFwGi;>_z0;2H-({7r~A*<%Y-ETMqo3H9IC+#LR8LSg&FL1"
    b"9)Zy##C>Xfj7>xNRN-UZ*eCv?GH)COU{v{^fsc%I-|XTrE<*SGxGhiU5d+L7Gdw=c9{R(1-ZTBD&3)c|p>Uu-Nj^)0=@IFkfDD13"
    b"rT08eO6;sK0R^ENwz+HY4Ma6=$VR_@M)tHS@5J~+K0%s*`8jQl4ZDh@{*K;KT*>1ust&@Lj{S?C29&$hWGoYfOx|7|j8~{zzjsqe"
    b"w!+l>7XiSZ3<rwF)ie7Kv4EIYq71f9k;`PuUqPj-55W?!f%P}7oV*<v1YWp>(CosqXD~nRwJs#+0ou?H!*;9sl~>&>b&7kH9c2x3"
    b"$b>2szp2K)-0Ju{<nkV4=nYwKwTME=B*fAKwFqfO3)rvkq<hM|zGY>ZVi;LZyFqred;ny1Dzw6>MjxZDfHgp$?X&v$h&mN%wqSjI"
    b"W^8nk0RS;au^)sR&x-7J*tRf?Q~58ZH|Ea~OWQint$%f6g75hxhT$}0_jPmw1QzN1+x7IEZQQZ~CnSfLteBF&EGD1k{~*=Nj_gb5"
    b"hdQ}Nx042r+>w)ZFZU&2$b*{{!@CHi&-ujKn>Udi!;LjuIO|AvipTZZ^>F*=7!_RoS0A!ZkiTShgUuJUYDb$Fg%PGYRi-?{$KPu9"
    b"y4IWebr5h3;!GxmmiQrj*e!TZ#j&ftRudNn-=>#;Ywlh!6)XM-h-l~jQmyUN%BIRrf1;YFCkAs%F*$$lt0zR8=R%1b-V5D<ZCgsb"
    b"mWz4+p9OGEPry`;3bo3uj$)LCoq1GzB)i2{a;M>ArYk&xnSUr?)F!7Zng<6PiTx})x6kCrTgnw;f@1XQs2XZNF5LhE9<TX9Onn+?"
    b"M4k7NVksa;DvzAad;R{BG(HTWcg<?Tv#mtdR<g;STA~K5)d==aY)NApoMC6R3B4?GbT*kaK3ab~lkb!Y2ELmJX2tA&@p>yV$pyRC"
    b"IOfV)-&6NTAH(*jD4}qZCD!U3)5T}(ek5mQcQQHv=$LdO*`$Cy(oc!dXxaS#3UN#qway^)`R9oBTc2(hrZd75N27KC>#Q3g_?C>-"
    b"(p_31Ecr{qZ#$$-M#>KXEh9&g^_~T$Mf(kA$R11XRGwUon$Zo4iKui^WuT}yi1Ji&p9Bz{;2N=EN#Im5<;f3`TNvJX2GFn6!#TII"
    b"s&wpjlV4hT-toK<qVl%Nx|1$bGvHzm^T^qg5cd9Dh2{FenLK}%HWPP2MOaYz;E}g*4<rj|CVmaTIgMqpk=3~qeRd<Yr8Xn^UCefL"
    b";w+x(6zRS;z?+XQO%a^Xzv_+`!nL1C)HKvapSXw{TC{BOxt~s7nD9yi<s0G(92yJ8(!1L)hseF9@m{sn0Wea#$L((1-qHB3(>Bn0"
    b"Bk3jdQR8_1^h|SKx&h-gh?49VwNo`6a^#Li0Ozc6fMjc;x;xAO(x&kDz)wqGbZ%!~#PO4VR0#~I^i36x<nbhq?a);uzYcL$bQklj"
    b"amRaHf#K0{3p&t~N~$8|nba41P}d+XE5T{_{G13=pPu_(Pd|r8!8J;mO@n*FVwcI>EG_14V{zXNPA=XhdwX<PU<r9+{zaVXEkv+k"
    b"OW=?9BhXnaSB0@yT!}fV*5(aI6J;+0Se41;Ga31Q@49aEcPF4&K6EnLCF2NetfXWFv$*M~>)LUsdXy*@;ESR_%t_FiH1?<(3mjLO"
    b"Uv_>{q~j+)M`!<(@;MR}5)cQ}pG#i<Zjvxi%`^cZ&8}g3tc!N&9{-aiFu|8YNnhhE>}0<2)~{kmzlP_W$@h1Tq`%;IOmNUJg6U{y"
    b"a~ypqQ?u;OUB*3;J%Y+VX<2aWN5Ry$YFKrTx!QK<xLPo5;_gEN=VHWM;m4A_I;a2?2(aU$8e&)Xb#hu+%`Lf;0eWc`#}@Z;5IgOd"
    b"j5RY%2AU47W&}mzz4F{7I6sbL9f~Jma<<R!lo`}I;obA?uX#%ii;;`Rv>{uYSf6J0YEV@^WK+AJohb&Mm}uWr@Ee%6gLkGKlyhQv"
    b"dg6Lof~ZDqmSJzKyHN*DJo3tqdj0T%;{$j?hev67Ns2DKHEVRKzr38sBCh<n{%^(@u6_{<SRQV?Yc;~G*mt8QkgRQ=0X#p4$Gd#$"
    b"ZiTGj&bqRR(f*0>**)f?M$#j>0-DpdS3|r|7l&1>unm7Qfkmqe!Otc`T$jLQK`6Qs-I_U1CAckIH;LcIMb9tZVk|s^iw2~Eh{+4L"
    b"lh`Za%ijbj30p5E6u%;Fzhg*{{sQ?X>3j*r3Rci#b5c93MaT(+v5%7awau(}VDfH=!Y4k_hZen5M)(mp#uTUo0!}dbA^AxXgt2`)"
    b"B`lWDH)|+86!}xkL5xK?4~j9yaqX9Y3_=nO*O&%fN`1VYlmws5n#KqKY`x#}?a3RP{>_DwKAM}01nxAd$tDR#8#dg^AT6?(3^O^#"
    b"yOI>AHMmzk1eSVSifCz986WrKpjLfdcZN7TPDv26x;eo)DyEf-RPoy~A+e|Zzhpp2WwZo<=L7z?p+j+e;9arZzPEUL428HqNZOVi"
    b"A-&qMnAU7A(B>MDJJb8&6J&8tzeLY@s|jpR2W-x2@Si!gNKi9^)}vFfW;6%|^E|9mx<0!v^h^cnFB%TH`-)AIb_et?P#Xz#zT|Z@"
    b"UBSK`A(*$-k#4b4%rRyErG6TH0;t*RB9Z3ak>=xyL*(b3C;-gppQg`-A*=b%ev{AbB44@$GQ$EQcy2J`BhuVXPZq8uaulfDc2-)t"
    b";%VP9)GnmWWGlLM@X1B~_Z*%4DSMG!=D;BF-t=w^WIWrs0_^ne=56ovO-!4~+$SW0uOQ<7*vynKBHk%?iL)o}2}wG0^UoeWCxQbc"
    b"ZX;@k$cSJnh&N_QPjmuF{OjgQho|Q>B`R%0-G(U{?0Q0e1xPPLfG{*a=*yqAY3sJL-Cdib78Z&&u<JFOKc%6-6*X!{+2x(YafroW"
    b"a3<Ep4mV&sR;ZLmwaic#iN4ZylV#CV9$cErq;pfxXH+1)<KGI_Gp#6fx%4JOO!q9e&D+(b#-5DhMG<IZ_{bJ!H7hPjqzub=Bk5G~"
    b"O6wc65sbXi9~@u}<xK;ds>qgEhu*_cy3V4sV~wSHtQ&T6tef>bSHtPr77ICovB}E#4thDO4;H;g)%<}Iih>!UmUGv!4tF&+JnPqh"
    b"fz(|?TZ{KORiEV9jz-ejKGwG6`|ezuO}Z=*3Mq^A`4O6=Q*L9T8`9cld#3{huq+g&sAi`bnP;|@NS(jKwa#&A@=&L)IC)vI-i@Wy"
    b"i4QwMH!_uNKxO)7W)SjLdy{fYsG1yAdd${rMx*nE+sKGiMdK5G&z-Xjpk#x-G5f<8>H;#8LSXt;Qv1kmW9GO$-Ki{J+j*UwviVX3"
    b"K&IBYvZ4K(u1cTdZrx}vY_@#RR|cgPNZ!5_6B+OMfrGh!E01UT+SDV^CY&n94dd&ohgnf$AE<}UM!Ktpyi#p7OM^}Es2H;5+W(~q"
    b"&RS%RUEG~;JMi+~A9>a{Fw1A}fX*j1hKeB-XM@eK68ec%?idZMVGY`@^j&(YDw(C^a06Li+vAMKxrOrEWkaTnJcY_AHNjGbGb9?m"
    b"1QEudfAIZwd<8@W&dkPNuLCS1@yBS-P+Nn<GnSdhip6%p_}n(jQoA?jxjia|oD~nmooXj1`;{wH*#;hcpQYrBb~M@mPB>mIpI3`0"
    b"s4X&~T~e!w(_Z)oY*ko+q9ajS<6MEoAy$ZNExvIJFfnx%cfjC3HnZb*L=9;5YhFi7&89Z*AKAnFIvwM17FRAft5MEht05$ZgjPbR"
    b"3-Wx(Xgos?VcXuIsp~%+VOnOON|JowJ^pQrFZX)O-^H(G>;IE3nRmL`5ijq12+BEVGbv4AidzPNr2*4=M?38;XJyvI?OzA3G<ztY"
    b"KcbaL-Du=7{}43YZyd8WJC`nasmtKME^d(qM()w?nD?{Z^?e)SLkZgBsJ+!!W5(2op{dGXJ7~<At{Z*}RtkZz$-V+)LKK%K;V1In"
    b"w>ClTJvQ^f`|=`5ha8#~9A|M~$r5=JO}w|@w#PIA(Pm_$*g@k8`<gwuYRL2E&sZ{1BtHHI7jEi?n}m?k#11nxe7oD2ZI$eL4P4%r"
    b"i=#8$jaiXCxfSqka+0akuja)#Wom^#+Bo341cV^C0?Z?2w9IH&V=<K<nGv4F9k%gD`ysEtOCn<GthT0Jc#KVBb+ep`U|~7Sdpi@t"
    b"&EfQl7v{Z{x&vtQR#V6pO@j?v74+cKup%=tlzw+>QW?)OI{F<akM~;V!7-6Iqz)r5VNNl+7#FOP8Ga57yT$^>A;Ut3Fn?*N9aF8T"
    b"#mxtJAOg>}kq+QK`oMaguIB{V81(T+(U1&ct;3`QaZ;;7YF}U{ZbxjMp<VGUnO{uOLJfub<n$|zUIE4PZE_q#sSpTI(b=g2JyXFA"
    b"0>%!sB;o{PSHnJ8;z}sF*ZpSD79;Y}ze!DboVGw6hLS9#WUdm@OSghu(U<8_yDO*;3}wf0*lYTi{DNZ92V&4>5zUCC`RU9qW7NO|"
    b"vo5sDWmBnc1)y>tK6i$w?Hg7<HPleKi#4Qc2!Yad)e=4QKflSnoTLylc&UqW^mCf9DO2TW>+joVa4x#QAGs>va($g8>0i(jtbeJ;"
    b"xsm-{anB#DstpenZ^1z(?6`7amKIz(Lj7f~-b}YdFLP$@(9nV}X<<dSGFgd(YzLajL#2*>myjvZmkBBt!2_+|JkPjv)|R#(2{Ao2"
    b"X^;_9EHqv%fcdPf=KirRNjd_EVY}8kI#9`WPu9y=cMfJV>CqPJd;u##pMnc#Vi}diR_Sr4b1^K!8ENZqwG3z!7h1c9m#Yn*yME!i"
    b"kzXDuYc34k<e`?GgZMq_fU0NSr(y%{@tGvLX-8IKRdNtw80yA#0HRE^MoKK7sw@u~ejhZmd{)ZO_)Pz_G?;oMX~`fWUHmo@CnF~K"
    b"t<*Twwv?yAtNWXFRZ<XS$j3B2_Nt53A<H?12`F;U7fsVE?0GY@U7XTg7nEep6&sLbtXe*|Op1M}$Y#OjzdS^KJDwXboz!QsVC)gK"
    b"&BpCYm;bHC;hpD9Nn^lq@O2@#gdZ>%jl<6)_z36qg7(t68x@4lmzn=%mYkp@;Qxgmd55Pj#>UzM1smZe`^NNc?!+z5DujozC|Lsl"
    b"QzXN|DC%GEFn|iAvx@BG2u_!2yKy5T-Tv{r{bJ2+19nO}bgZZ$k!>vVU+LjW3U4k`Y(}A}?hK<wsK`a4JHx>_jQi~_+8HvzOgf~u"
    b"g?rUKg{C|$!Im7&i{cm<RcGw47}+EeJO^~)pr1qZt3HyDwVvaZVliS2O?j}d5n6@2{P^z^mB1zdFiT4`O+MJapNqG8wiL{?w#Xy)"
    b"RAZMo?5=PlB6M;lvC&<7ih%5Q0ZfX(O&kr$a7pkCu_5>Y2ztk@g2op>6CGW9C%H&my3<954=}-^4mB(pBiZvemT_8!Ha&WN)Nim$"
    b"jM!5VIWZ<;&wECYlO%+GH#WGmnk}Q8_jjPTnD(=CkSYY6UPuD#`Ot%f#7P;n!2|@~&#kVbW`%+S7K{hKtw==&KrB(_vpxPq<4)Dr"
    b"wH3$z#;&+19z|dX6iGBBF}`<OGjx}d9}63rS8p-dybitNI%u9r=TF!x-r_@J&biS$x=_PT`AK+OVi}^zn3Y2Qd)3n;0DvzSV<6V2"
    b"=}5@RWynZO*wf52{0+V9Qzn-D4BeTKjSkch`dd}Y5~*gg_IraM%En&TBR0<rY2iWHIaApmsGs2ytoYwfsMY!WMU})tZJ<N0aaDgF"
    b"f!7{OOw^lSH)Ep~p<w*tykG`5^i=i+YlO8^bwp>}ZaSzgllPKn?G6D4xuQ&2s1}|xiG@(du9jqr>*6E1MTL20c|`$CA!N4xcViNk"
    b"n1=wn`?cq(l8*729|t=wjy65Sh7s<$nn>e37&J8gX29wFx!j!;q8&)LP3s)Q1T~y6Jx=!uvVYCO59MW@H2-Pyy&4Gg>F&?Hy`(K{"
    b"FP(yzE^)EG$(z^jaX2F8_7hJ&M)0laG$NAZY8Iyo5~!{%CB%|(9gR3m9>uGXR4IA0h63v;ukAyXp-fXc6a$}tSY9U_*ino#Z4^%H"
    b"ut`R0iM*NsV1eqZ<x$Q=1UA09$~7V3?d7q-VF45Iaz?#M-F;Cl?sYExpopkvIBZ(Y`3m9wKStP!d}pm)^h+vm4gCbhJlsQAZjTp("
    b"<0R=o$eihT08Fd~<B9{kM7pa@I=fQ^gy$@*ingF*Q;9uD$wzra5jbL1bMPdQ2_lJsz4Z3=;)YG<iB<5%S&xyOzKszF2}{V|R^@2V"
    b"<qK^1TMMsPrsQKjzuMN7)B=sSaMT0(1NZs6OC?gJ#`^UEIxVldLyDDm@GjbFn#thP@pBcxH8jP!c<l6d8r|&5-UTfA5^!cZ6%i1`"
    b"Si~wM4*%>j2!Pg!JgrpqF?Zt7-BclG9R;#}*KFH+Ywd5^^y^Pl+0l*W$-wpXzodl56NDMTQMy9mVR37zA<Z4Uk{`^RWsZemQ>yjL"
    b"*hf!CCYqjmDjZun5*Wb&UAG=#VX%Jyo<61N0wAK`nK1EDe~*T-(xZ4qm<yD{{trbGP@wcYNwwDQJmFcedg_ju0S*QZuXAi;L$^|8"
    b"qY#u?Gm{ZzRn^sia*qG3Mp|dHZPkLc?9~O4R=Rh=Lvqjt{9m*rm&E4HLEhA$Nu&BC4b&7_=n)4O&kP0L+U%8;v%3yoa%)5Qp1R?e"
    b"u;xlBAWG?kG+)YF&|C4C1<X_lX&jrjQTkZgQ^6z~-oLCEC&5fYu>ni$EcMfoNr0voVcU2=G}6BuFsTIc)fIiT`V)+s56|djCsi{2"
    b"(DpdKt$e_Ym*t;`?iV=v@d0*F$(MY(A{`VEk0&6hq%IcPm)}OYG4_JT+aMn=3e_t~G%+$Om9p~i`{ZCuW1f;&E`IICO?6EAI%cys"
    b"%T#uP_Yo`?eOsvY0+Bp`<Lct3!;Wn35Xm4$c{gYt?Du{?dJ)Z4v@Shc2~cjor%C>pG`v{BOr7`xw-q6A-=LJk$V^n`Aqnj<8-fIv"
    b"y;uZ|8@}CF?m5C#tVUIBs5pMv7{9QFI$M0@tKeVdy5HP`%qwc!R#6Gc2POt2Z=5N;$7Wg{7mT0HV;e~*n7k{xE)e23An0JvLjqWO"
    b"#80#Pz5{cbaI`D+RsFA7F_#;hFZF9cjjx*f=EOT{#c+5^$7~LbwdE%pg@u2XhPaWwwh5<$Sa}`_3j|8a;o}`}T=-}4yOSl2)TG#$"
    b"z@ONprn!+{Qh9UPEeB$fh{j4C*v!owyMMm}sf!lL+B%E_JYg8}kax0>S1n2@I99M+$iR}?@QYmKskcs}00d85`S<Z(tJ43rT?aA1"
    b"Og3C^0O#>3Qw-|Fge>up=w6kSVpzV24U>}-24nB**?kcUptkcNnHZakb5pu=F7#!egxg^5HL;s{#W!|!PypXJMIV;)QMi+KGOobv"
    b";h=Tv?kP}hiz3%58J)FUBCJ;QJNsQoKz*~yHEfLgN**sZb<n(Oe#uaq$iAyoFiNJ)yjwZfisS3b!pMqBUF9N?fGWaA`XM5`)jx6}"
    b"Iwq${p_;>pquElCFcH&$uchf~9G^bp1obxjKvE2JZb_`6U?s+{+F{wUHw9wgR`b&%VRq!D?F|ajj~ChsM5GS98nd#&fobj~M0|98"
    b")}BhNwk1dU9p(imuKQ>5#HEXY9ET-G6#8(7z|(c35C(0(v4z$;SL<M=2)w?0m9$8Q9#`AQsmU9sagp*wRM|-ISazm?SH%I|1%YM)"
    b"Lk69srHiudQRt#*o9dn0<<wwm`MSfQz$Q=nwn1%1gqia2)33lm<9oJ5^DqeS0RS_p8rGkUPZw~LvQ)&Gpzx%*cM`PjETw4CcE-SM"
    b"bf{H_I%~+6<cKSU6h)WZpKiVJ20Qa61i|b!k1Fl_xgqNF2YWWLjqvzn?AMu9p>bYL=ZY(~uUww`96hDN%^)i=kfA_r0-ZmVQ5gG+"
    b"hdXtUkTk-^KN`{SbK2L8U&?4}+uw+$T{8k~J4tM2nIJ%UTXl&U9gYfIfA_<SE-R%*wubJ+(+C+1d))c{WVy}Q2fm=*QVKP+Mh|0M"
    b"li+VYX)}d+y_W3MU^Xts*q_asj{C^Svls_>)38(DtX|UrsYkA;E1|gnIR#;iuw24X@ISv-oYg&HXA<SntC{Iy(N$8S@Y2J~XnMxy"
    b"O4#Mov=xh`PdN>Qus6}x^}!URM&^Pj@Yp^Fx|Z_s+jm__KgZjuIGfgSpuT>3C2YvQ`E61D@b99K=RZ2*$3Y7yA~Kc$YOP7Ij74w;"
    b"K6o)>;WXqXJDJAGhgg&zq_4=Z7b4luD}z7TBS7LL;3X0#_HVat$+;u{Fqa38=5;1b7vE4Cmg25No+F~tIuD9yUJ6JbwTU}BpF5<F"
    b"wy1t^7v!{$MahU_1yX!$l84WUsy!3t=%WtRYc^NdY+LuW{n-K5M2qDcoN=qMlFRNBKp96OdnQHtgXI|u3t}S5%r>2~UF3hcB8z(o"
    b"_#9iaA}=@4NDZ4`>mJVVSQRSd?|gF%J$a8NY}x0Bf8AiJqB+{Z1(c(ZXx@v~E?FhG975g79{_bsIo7AAik#I<>m!qC?CT}JDC#8W"
    b"7|$7&<2s_CKAdt7lyxaTMp`AKOaY~cW)gQg@n9-}gk-x6CHWe^3NODY_+I0G3jV?NmR&qQDiec8>p^~qKki*0S|g#wfY{JR<FhGO"
    b"<Xk_V`wD1`!ag|BMMdeMw80M0-NPRT%C;0;A-DH&GT}HMBXQO?ya%7cz;RVHXmrbl{^HQi>b<E5u5P$5JPn6F2KHD(n|s|9NqT~E"
    b"B(Kp;fHV-Gg9r)^Hy5=4LgHc~9mq6AYIL?5_R>mq4&^{+{C}Ic2S`31otjmfuO3<UOAtQV@Kka5j-$*N=yUneO{RC4Lt8z`{>7}y"
    b"wZY3&kqBQUeI<j1n}A29=+hHOBEETXs9(FiJDXjh#v@?w=hM{yDa>w8RuzM3gUYb<KM=M6Pe`0=^U$FjDzI@93MP}rY{Ul^bmbdS"
    b"svUJDYlS$73z*S90isk4XfpAzIP|QP(Kcp7?lkJ~3^j4|(A>L>0&V3hh1q~0*F9j3p`0#FkrTG^)4ox<1hj83>*?DpSKx?fow9rZ"
    b"HN1>2?ip*BMJ-5eBD=8(VGkT#9!E0OVe$O?+G?C?rPNYEyVCIT3hs#7X{BBfBtdac&%C{{`#muuz3b+J#$<AL8c`Ub`?d>AoXH13"
    b"96ZvgR--}X=Ae8f8yaWPvN87FliHZ+AG$igLl)0bsu}X1I6ec!KyvF0{8h{gdj*Ag`)tvH<@-i8OO+8nS%Qo<J?wS%>|an<UD8ZU"
    b"dy>PT3)o~MP}qver2o{y_Heu?Tyky*BD;&HJ9l|W0uSLHwu}K=&C}22Ge!URWjR_JcFb*Gz%HvEzcnQoUW8ZO8YhgsRMt=>13}ka"
    b"$TFUJgnq<hkcybd^nG1I!klnhHKn#*-!y}b_zoI;_+$TJbkJLlXpZT}H{!aw)W8rwlZ27LXfIvBNO<PbBpQ-9P?2m)?xs|r0sSCI"
    b"0d>=}0C36C8$Kk6aX1eV=HI0Mv~l3bC>!sGv&Yq&#qMTmX*|`3NHqiR*P&;Zn$MlTVc`$|R^M_=;8m|W_xuJLd%R3wW<~gH5xglR"
    b"_#|w<;zRcY=A+wzpoXY-<YaiL@EUl|i50=Y_J>vQQLr(T#tk$P4)pDJ*vh%527aG8z#nQ<p5-D6OWry~=XZKq+jw(te1=V}WtkI("
    b"tGr^O*E`aQLQjBHP1Ya+4l@aAByHGgW^ng|CR({}brVP`c(+9Kz=-Y)#)d2d^SsiIvLx^`pCgB}83^FiyoeSaGEsFFVP@1k0-pjk"
    b"={7S43ZOa)l~%y)zJ>liiIeI*|Khcc8wJKDu~mrU@bIzwP*@M;=0(-0U&EoQdNHmCrQ6qZY31akZ|Q0cdHU{Y&)4ctCk71#ls6_B"
    b";*O^-tso+g1gq^ECglK!CIMvDEC>fc3d`n!g+|-u_zCP=FNPuMcZSQ;nKFQ=BVCk)VADw%vs1DxFPOb@3f)iGct@7pFNU?yI#gcL"
    b"qw#UX13+;bL~u8JB*%?kW4iMChlXGQ7Ru3|SCBV9vZQI)#$#j%Na&Q;qUa{vzk@ygWW}`;M}-`gM;+~c;nT0vs2MYa*wc`O>rpxM"
    b"4l+67(!OGZP<Icu>6j=@mi9h0*^9)&<niE4-#$*JojZGCO4Gn>dl;SWclb~9^bWwLU`IR~(ctK%z}u*3Tt<!=NL1R{=?mAb^RbU@"
    b"CKkfhN~*KXQ=jDgWL_O{Dn5#P)^Ddw3G3A|%zUHJ*@9c3^Gb7x+AX^{%t8(oD%=`%uarS{6<NUjeK~zjPFyyYhjCLq!Y2PuD{g7l"
    b"%QlYVw_K0j!n$}nkAykaKUQu%)$kby=5;s7=ZLf0uYZ1_*MTx(r{U|o*LL&617Jfz&>Y~S-fD}z@vU1rVD2?I8k-z1bbz?nVPqJ`"
    b"xJ)sh`rKE9o<1<6h6}4eT3kpP#K!L_7xR~!d#!$XKwcPBr~E>sX<jCxP-iH<1~{vnJ$WIH;+pY?Doegi-;p$WVE;#<EOf}Fm9c(F"
    b"-ncL%s*|YkJFPd9jRA-N0w%%C*22h1&DX{5O%NGK72HagkXqY+y|55&x{f-3Q-Qx}Wb4|WxqCI;4OSqR(^P<O8PBhk4+9vVcY4fZ"
    b"GGDH6wf#3`6}k1CGmsUj(imdEf|sU5lmgTHdQDZ2<zr9^dhol{6pt`zfIQ2#g2!K4>rB&6)yyM{Z~MwFy6)J<9I79F9`tYQvGVNh"
    b"O$Q8#%rwRI+ita@jD~UUR$T+)PRQ&H{HXgLEP3IzO10#w5Z-a(VG?PzOq?WR$sUTQ5Wg(;?pcRIDY0`x$`CLyxz%;|Pp1Dp=CZWB"
    b"7J5MewU|34`YjRHetRVk{aCkfK0Ed#BgM9kTRER9h4rd0;K-Xv5{%|HTCAgPs06=zsga)Y62)X620g^SJIS&wra3WXrZ~aq!NHC}"
    b";<qvNl7K$3iMK@FE_>l8>2<ujKmxg7Tzuv&BEj3q7m;#f6)nJ*&5u9b^IWM<j|}#%Wa4%$UOj_IKHXF(v9(ms3fQo28IUotkAX!;"
    b"C-v3l>Z#NbI{j&7K9Q(1R$##`92=g$Fy)@bch8Xh5T{G>AY-=i-*c0c5V^k0?y)-x1ADe%Xa2Q++Rxrzi?*d)K)xe^_+dEbDA~0x"
    b"j7hWnnhIr#Z6Jng9w|T)yhe!u$Fm4a3#dMhsS|w*1Ke8PVFny#4T5ooI~BV3EIQrXXT&{LegU0^PU$=-p~SKs5NoMl<H?z{lNGO2"
    b"=8~5k?|d&l(pwr{2>UyFy*+fwi2X*1{3Z#&!R4gbJ*klZe?_-589#L}&>=M)IaydC$-SON;h6FS-Y4?@tfN6(@;OQ4w4s#i0i@)K"
    b"M#H#p&TR^#R9Z&mR=6&PWA!rkIe-t~yk0TO^mfTY{8L4&e#<FMAXNWY>ewGA&uetdZ;{%&A92EL1JV%U-=(ie^tFPhO>pAT6YkoL"
    b";nZ?81r|Jn1aYF+ns-6<W+@csjwK*sf+w&J?L@f%ID22Egn9Gf*2$U+76$r8eIkDnIy#(rgy%%}@qkT!kZtg{QcTp2->v#@v&L)M"
    b"0b#M^P=wb_TPDuh=$88%K#1Iin<}|~GD<${F{_d}8q)|nCXiRUP=CQrx%aEWN3l`+FmVf41Ap|dhy^OkRmt?@ZI5|s7lHO|R6{JM"
    b"Z)M1<?Q9*eYP?yBcBE{(<nP|OH+e_Ezorn34R)PD@rXajaPv@ZQNpsQ%p*5uqJQTv(mkDIu8CJ6z$x`{9%i3(FHD{{87&rJZA{5`"
    b"M`c<Ql@*`aId^Yb-15QoGL2^i<)5F_GR6m|*t0y*4P;81kpELDPSuXK`ugXuPFL57ttitLz&Hx^CYTaY!xUi_$h2nH<p<bEJ34t5"
    b"Urzq_!huL?6pcO<_z4MhDrymGOl66w4h6`xuGZT}INm@~K+(6U=JT0z@Lh-XKl}@LIgxC3{_xa>jV??hfxLVWlsL+r%tWX{Ub&s>"
    b"u-he5E`V0oJb`QD32dU+;dm(S`k$W8I0xl~PMe+3KT+ekxbMNUuMH-ihYQ)p3VmEBp}_gab|x(aC+cdti_p1O*LVt7uANjiM(=xL"
    b"J|*qT#zv+90F)mxyn>~j=PfuNBUwKg%9P5~yHKQVDe9B<pNugA%}@%1WNPr341$wy?(J=Om3ZQUUGu5oNFn%P=TxG^O>j;3;Q&-B"
    b"!tQ5+0M=?omKmy=4N`;ngO=^L7I=A|+~YP1#)At^m3i_IGRpeg0E){6-69$VyJA3y5f&Lf=#dbeq?%elknZWF2@wdg#?$%BU6t)("
    b"UL@|g?`b<zS|r~lQNY0?6+{br4*p;nPuuQUQ1l#pb4U=Da>e^xqLHQTR)Kp*X8KK<djl@Z8|JJ|9wT9`>HDA&wtsb{TvbKnp_hQF"
    b"dSVcw6WKRj&<V^nrrrDuOVvoYE|(Me@*@EVz=X8)dG+I+l_0JcYp2RkP*hf@-u2vb&*hc`HDBn$!txhdFsDh=GCe(AKHZ_Mvf_<w"
    b"SE`S?DRe-m6VoNiW|SMrS+ZN+t-G6hXJO;Aic@kpfD>|C0_1)2YD!&dj3PVR8<hK7D{YGS_MaYifQZ4Tro+fC>YdsCm$}F?9u$1~"
    b"f`BiShaqtHntqa<DhguHPX;`Bm?+;3jznAef=%0!O>Bt$w}|3)K(ZIN<b@tDpQ1nQ@9SvypV?xFC8PY-k|^m_I^9Ieu4BCW??HkU"
    b"-r%4!!!d_f61?pK61sc7$z05S0AVy)gCF<#PH@bkt7E${6Us(3au0Yi3JM+1Z3#Q^LBF8j$5k?@^}0ApcCJ*v4HA%|iG!u1ETYIe"
    b"I<>^F10oaJD|?T5u-T^b92R?CYT1#K+48KF?k%-i#ovn|vfBjYxMgF{d+<u{;z=L;%Gj_#=;VO3zML>luF$qW$0Oi(hf$w;ONK@5"
    b"zV{wBM5honoN|#P=m|teGk9;E*#0dpQ~HaqX#iM)z47(z^gdat-_=m)*I8p$^w)d`+_`@@0KAdsJJJ$WHxlw3-g-hdpf-W`oM(uf"
    b"*x|8jx7%A+*vnDEuit3G7G%BKuxU&^@0&#I_pt=HD@VCrTQ_Kl;=N0`X^8R4QW9xZvQY**ejaDk4kDRRwCOxVKGiM#vR=j1tl?+a"
    b"X1GxQ{Dlad7$v>jdA*`dUWv)3;9`tx$r<bxheC`SA9=te{8o3U5@+V;!DYw!RHNMcZW(xmo6MAUXT2VfrE8IVG#Sjro#tC7T3Z(J"
    b"h8Lh3sMnD+^`6Owzkz-Rf#UIa`i2}8#!o_lwfv&f^p7awa<}Ti)olcO0|*|PU+KSdh)eK3I@mtHL?QPYZ2ld!NO*8Pc(F=K47}J^"
    b"`M#qdX2{po`v4<%dcn%Cc?T+Y=ZFQy(%cH>YA`vQBI~sXgFw(A+$rLb$TT$MnaU2=6Z16C?n$vPESVrzHV}EdyiVV>iEDs;rNc9|"
    b"ofQnSHsZ!mCX03kY>@TbvODeFxs1U1EZUOGXm6<CN(}c#DqovSb8KN;?JahJ;HhQP)yK9=)Qr|5!c@Ly!k*@@2bL=oTnJ5-yirsL"
    b"EWIU&EW{<ywsd~h-e+XZYFMd##^=nzdXvW7Pa7f8e;?bofCzxjvf1g@71i&a><7Wi_~5X}wKY2j{cA`phO3NQDY|Zu;JrD;z%QX6"
    b"zJ%>UIfM%328(<JzyV|1ERm)`1b4s7O6ZM2Yrm0ndI4p#U8}j85&6TkYZ(txPT?#t(rX>76$@NG=KsIZZE{gl!*5}LTZdo@D9;84"
    b"emkyn<hG0*ncI(3r+}SOCr^M5u4MAu33B#*-H<=ms9uTOIk{ywPi43P<n-f4CyNX=T2C#0p@*`0^O@A!M5Y1g{{XYtqh}MQBlQUO"
    b"DKr@uZ=YD6Ju#Gvkbq)OSkj=y7V$@tj_rZL&u?++0u#co{`bAAW2@>rq+$~g=XFS4?vXz*$!%pIivwxJm(p#4$Z&ryqwV;pP6vEK"
    b"VAF&e1O#}jg47B|fbxnm5<^HYdK=^&w0L#Owp8Wh>W+yF=K|<gZFw9KN0vj3-}O*aLGpB%exeK}mEskooJn8#F9*dAOpdSl!sJUr"
    b"3K~<0a8HB~tIM0wqYf_rZ1_MLBB4zQ+bNL;WcgT4RIB`}hX?zgqD+MGdY;dzGP45o_o7f}8Ivf9yN_c3EfaiKU6C&ggBEK{0(0V6"
    b"FalQnB`d)06%vvY5755_9}+Q%Y5jyFF+J0&NFrP0;^~4(JJq*^gJ99`pv`frtY-=SKct_?a|x?|n4bEaJNLF5;O$w8kYAyDu@1YN"
    b")LKksvMfGw>F8I><!=%_bGU;FW9#kL%sea7t7)Aop9aD=ra3rtF%l?^&028+4ldzIY9a|5tfwMJI$KuDrin9H@n8o<{hx=vns|dh"
    b"R}Zb>MeFq~u5-CQeO<o2+_P5wy8YQg7F|eR=gYZB^)k{Aw<Ni7AEygWRfVaqe($T{c<9!XBrWJn<R_m^WG<y84rCGdlBGTrDz|@q"
    b"Ae9LtjmJk&5EaTqaXwZiIA*854GYj~aMK!_Iy$azCB5*)Asg)V=_Niom1&FpT)g0sWq||;*T;_B;9)%w8}XIiMYw+>@tw&>zdx`_"
    b"ZExtYS-j38-s~`ymqUS!ZjJjie_Exxo&MI<JYN{8<=4zRT^xp&bEt%bGFmmP$J@A&rZx1am6T1ll$<Sy7zYMQE<dWxynm6M(swd-"
    b"8LaoHSgY##{^UgRTRTu3+Be1lX)q2A1_09wI%;|+W=Ga73<8|ApK_!L3jyUv-<2Q=8(H((U94O<MGS%9AIW1nV+@|$?nxW<f4Xqq"
    b"?=D8al6FDgysf`5*E@#6b?1Nx_T~~fn(CB~yUIqSMJgjwmGlqWL_M>i7peU!gVaJA#<ZP~g4BvqPx-G`=1}ZAV0)TDB=$j9!?Xeh"
    b"%Ys}EuL4Qh!Nk`Vs2`Mb7uLQD3hl;7v@S;<MwvAPv+h|PrzQX9(pR@)wA;thsCb$3SO!B7W?w|FrTV4ho^*lz2Wr4A&yqAGSoD1T"
    b"A|trzVGuy^W?{*N)Fk3vGurg0e*IRy(RaSKgssnWVLav-C~>BE8Pkf+e?d2Ay7(f+15?8Ss8<qUcy<k0Ab<7{?GR@o6PEhwWkB&Q"
    b"pbn}0=*Pa?qu>7;L}%)tnb9k-)l*8vyIJA&MoHHsM&e16yJqqo2$aD%+3`PN;57D*XXKBOd%QyH6kFv-))@k!e4#;0K)N0aGcY`W"
    b"B$@dcAfqW7_%NoJo;q<f!w?dGwaR-9*09`GNup&9)>WXQHEGsyV~3Zs*Pvw7(tv<!RvTgHp5*tXHnh0{OO?lbV6s+;-Qp9Bcvx&v"
    b"&(7Lk`lvT&Rh5&y$_%4G#kUq6$)&ib6a(wzC{-)rNIRYJ<V%7Nnk`NcyDO39e)IXgY7<^J^g4m@c|ngiZuJ7k46H{LMvBX!szzQz"
    b"mL4w!yEko#$5QLzX^wTFB4RvMYJnAXW-G|BK$IjjHF;v<j<n&WNU6T^g}nKPxOu;}UeI@@Li?*mxcYMg#kL9@7x?V)%&<gTBUAQU"
    b"4tu#7yX!dm1C{1qv*NF#!e#FPMqLsTun@F7tiV~om)$h>i}dgpx?)zU*DOuAofG47Wqs4(=|HihrHjL+2%~kp#FoGeZ^-wu>T<QC"
    b"VZHeeAl}@^Fk@GAePBAgw!{q<r?6Un)}OiE;;`DcC+>=VZk~C}qZ&FCLkc~z+L}TR{=23pgZPN<bE*&jLKe0ssz^mRkW14V_@37V"
    b"!F1(H%U!0Zfuo;mJxyYaD$l`~9Jq?|vW9Jo<Yl@R4y65MoA{|2IOY5)ZZsFH)ri(`Nv3X`3LGgeA;|@k7c?ZEByEx^cm{G_P9~+N"
    b"ZT?9_2*im__}e|b?6r}gZA~#2iRn*#V$;$)FyG*-EvyM&u+o21QRrQFs;=>uVSPdwQzBmpD9AjV!uI0kK!VxQuh||W7*pH{?=$!3"
    b"$TlJ6Mg<bG$G4$Gj&<RW+JdxAZf4`foONP2ulD{rnpx}Q=Bf#h(zVO)v@?dgoT-cOlMc2&?;CHE;WmB6W@A_ESh}f=48(>gWoo;v"
    b"_3cfFDu^TdmlQ2Z#Xk_k%GrPwkui(^V0o;Ehl}|Mp`IEQP1`+ozd7d@gX~q<<Yj$U9<A2SmE!67?O!`|O#!@&8nknijeX$ei;;3F"
    b"s4x4_cpBnVlJUOA`+hA#bn`|lJ4s_8MEQ+8K7JCmp1J;`J+Tvz7b_g{!Nx>D#>fz8D<P1j{Hk^kuO>b&nlK={^Z@i#2#MQPE#rlN"
    b"CZ-r>Y+cE^$*Zo$n_^fC73XT}^zPi9iMAVQfkONp`X;Ji%v4cn&8iOL`Mwdd-Bq*nz#M6=TX#Tf+>CeD3u6++ud>&Lr@2)}eWjK>"
    b"oHh89tZy-EvSRy0Mm{^oek91^5)rRX;>g%1$WOs<SkCs~G7=7jJYdFs<_uMCMrYfPJt>y<R(3rDuMWDGoL<x3|8SDB3*oXwD?N`?"
    b"SV&}AH80EroogEOh`~G!yU84Ad2l>k!X&24l1%;9IZ3%4Vhly{m4y}<a~1w<jb&X~%Czt${*BYgglXW3H*gu*efa7%mYF^@>vmt$"
    b"X+uIeQWbu1ywdQ6BqoAslK$K?l|BP55X#dCJR+C`v8^Rix~aJB8LL7V-(<F(NnzPBV<HDBS1jQLkF`PNlAE7&5x<l#+K&5BBSLm7"
    b"c=gAc3)~as6X{X0Mcaoht~VXjT!?loSsABT6ako}1@fXe+L^kbiMj{D-Uf4<>xHB00wugs*UQ-sdudAT7j@KEdxc_~HX>JeIpw`d"
    b"mc{!xnj-iL|0$Em&GL?rs<w{7vI9$seRB=8Ewqu`I)&m0X~{~d&BP9OY0C%xZblp3iubnaRC|Fa03MJCUSvsw!>HXr?1#4tfllY3"
    b"TpN!}VE)PiB}H?*nH2t82njv5YvQ+(+lPg-;oV<VGWE1w|LfU}q559lm|9z0V}o6KNtzUGN(9NQ5PZlEIBk|gv^!31HU>hvF$VxC"
    b"LKz&kg<)_K6a$|7hPR_EBb^TE{KzWe)$?eF6BR>6aB717xL)gJ!Xcr<?;i$FAkgZ^${4?;zom506q+nbsqXOt43zGiG~dSy%V3<J"
    b"E<acW+XefKk!Y8Fe|=9(%F!Y7h*M4{MI1jaOa_e+DtAqn{(cx%FEZ^JPvwYl#`1!-epn4nhzuD!{a0xH9Y}_2O)*atDp{6645wP!"
    b"BbWf-|C;y9a{u5X4d4a#Fzm4W1}h*wQZS7*NrxVUu~|KMkOq1M-K#5o5yw$+WClA)8HuFE?Utp0T97bpJyXg|!Z0K9tCA!jZ*DT$"
    b"G1*qtKBMjh%kPzg$8?*3Z-#_M{KK9C(JO=EQPkNfxvj0zR#Zttt%*U0E*a~t+x`>LP@Bv{zdvGPU#(iX+~lFySjZb`4bmY5P-ojE"
    b"2;_WMtZwnrMUkYYI;x>1e%AF-Aw)~(H_&{qg48v3U^Dw%3}I#q{(gCC%;|2A*u74@ysLlED5D*p?zB3f|MNoc-5m4@k6!10*j^P^"
    b"=K?GubFNYiey3&urBi9$%DSW)J|H`IIrGWdN-UmUfquHQ5ngbL(Ik+4a`dq5&7xIXt^iZt8Gzer-tEwE_|^Eh9e=gU7N(2(wzVwX"
    b"hFso>4%^+A`90GCX-#g+9ZQ#6(L|!Pyiv*6Gk#3%xm#sUMULwOBZZQwQ7sWbn(6P+0oh%Pv*moEiTeIP!l8%$`GJg8GbH-i9Xj7x"
    b"*RRXg!qG|u&x;NbmZmE${u!^R_r<ZRIToFIIr~gsVqK8TQrpwUN6iKjn@igB(C`N&t4R8q#NRPGlIjXt9bLR0lDC8Jb$VwBdY$`+"
    b"=7Ha$1&(4oyVkC}8#R7;(q-<+`pYrWVJ0|GxPv=H^H-mUylJ8s60R<@LSz%;Y&9yl4VrFFaXC|l&Qwm~38Zcv@g<btrKvP^yMcz&"
    b"cZkqBcZufuwUhT5Sa6K#rvPdkXAgJm8l1{7O(i|nMhUEI26Y2pH2Yq&3h%E>+bNsuF<dthhZvq6B-%ier3<2@8k*htuqy<Lzu)Pd"
    b"ui<hqPQa4Q9FZ-t$n%O6H}heqneyWg>L$5lR5h~Y&_8TD9TW+`c8EqxRu2<nMkkbHDLc<=SwmR~o0UqgYYh?6Vf;>j7E~8C`9&65"
    b"BXPZ^rvLY%PZ-2JHYgZKVK)9frhtGpdrP4Fq`-=g(xpZC8jvQF{GgX~%qwVD5DF!;Eb?7m4wTSPY0`k|G$C}8=bVTZBZUHN)jJHw"
    b"6)bTLgEpkWm0s$MO8g1C@XCjJ3WvTi1eqp7lJK(xPq{=+6SrIe09<?LSx$0T7NK{zZM><%@1R~X#zZU`^<NEa)9MG0zRI&a!`Xcp"
    b"&J3Nue!BBj>|CE<shx!Y@toEZX+w)CBPCgxGe(HOZgT|&$B`3H0qZzrSQ!^17D@VM5Yec01deUCiCEym(@5*Dv%C@J6de2fc`+DW"
    b"_+IDvL{5h<YR97|pAM<}vFdsJS~L&6I7o^Hxn$?x+t2VFBgq%^kz3ra1`B4cp(g;Y40K1iatY;Od|f7*JVFoXEzk9IhFlg5ho5eQ"
    b"i6Ob_GGp#~%F0U|%~Zv(Qdi*Ze{feTFYyaglibx=`fr&30I7N2H5;4Hh8epxQ2UjQj_LX-?>H-IJc0%8RtR19jR<^$RMDk_9?k_&"
    b"*Hq=5Gw{IjSif@6Dc+X=@3nz*O^b-}0hee5{THS*G7MfZ+AVX@Q$9avu!V#;rSk7R=9d|3uQl$+uO1|yKbgSaZoxMwgQ4#R0@wPJ"
    b"{~>iCw{1HK8b)dJ=Sve2<f+{p&6K3)ijSyt$E!2U>w9q=2o;WG>99#UEesA31)Iovf%LB<`)n49vuOo;4?&)h#w*-Ls1b`{OtnZf"
    b"=$roJHT^-Vv3$qG(6l{w%QKj(j$kk12_+8|BU};>k2ZUPh%QQi44EeT!veJ=fLrJmy&*$?=wGCBJV0j6yf?+uY*AXILw@=bXD;xe"
    b"oW@%rt@uqp&UjQuqx_QXcuSTkzv}sPYa-z)4`Z&dY`yGDh1K=V<A{Xrw3WkNMTctoS*8tu@~?SlE#VeNPBC!rrvGZyESk>L6EKp8"
    b"TMmqZU^59NcV%Lti<nuZQBg;$)Ln$DXP-%rQWzW~1HOPl_EAR5OgleU5zPk@H*rZz%WD8{oAvs0NcT~9?y|=%-U)1xQDq75Yd!Qo"
    b"kJHwT`u+H^zTEDs)CsL{FEr0NL>qY67=iqhw60VL)OvY#e<K(@&%1>p=o;QqIw7{O#SyXzrm&EL^It8ywcKB~@AJE2Dygx?FtML9"
    b"ej%7_mp{0+j<z)HX$WNjd9?ip>=KErF?Tu;!PlOgkQp^v>p3Vu2KQ6JR2vF|7MKAE=mE+hm5aiw3WS4f5cUn+5CP+DL3B*7h#?yM"
    b"Bm%Ty;>g(esU6P__ZL77oK)NCooJ_SEpGwYF108>*@&!`>tQ8ucw~ucW8LYssL|FnsiVBDp=0q#Qu=!mqnX&m_zpGlMV}(#^86pE"
    b"+^86RRwk6tMh`tfYt&g8Gb@=P63jqiiBmkx%x9*5%{&z2CSBh}YviH|D(XMqn#Z&97<n<sTG$eC26R#S^WNZ!1LT&&6$$vSw<8%7"
    b"FK)9+O1_+-ZQiiwj-^JmQZ5m+BS&!SZFVvtp{qrNKt!emg-#-0@1i~sIM1^=*-nFtI^8dqOm1QTu<yvu+ql*snRi~+@6P0#Q<USy"
    b"!h@;`Tjt~Wxmf87PK>$~_S~%f2zc`B-+`dSJw$_*|MQyPDT1K?o<vuVDr$InW$Iwdx8D0X)Ys|JHT!F^+AQ*99KZ29zH#CyU}A5+"
    b"dF3p><EDVa7MB6Sue%6(S+AJzdZJ?7-3iXnz?GL3H@5D87->QSV?GF$gKNh6d9%IMrv~6a;TgTzv=|~7<Y}69eq_3$zR8%}JBcww"
    b"PszM;)OH2xx_t5rNN--wkEMgqK)f2W1z2zx<uoz}qmW21jA<&Ye~`gdoJ0$;(m?vGG&Ja%$+^$85>OSn2T(B~-WMW0<sb5&DkyPl"
    b"W@nF$$H?O}j~2PAwcj9hek|om)C)r2<pzr*RmB?%Z*|xc9?2S#4~z4_x7K#Vl@W~#cf9X1C%4emlQ6)~9{*D82J1W<#dnKgQ^bgW"
    b"<%K?%JNC}(wkGgcqdEXhnkWsAjq@4l<z<<av#hHKpeVGN3Zt&R{&uW#pbvb4FWNjd{-rdl7-fKC;5|QEmyLmkE<P(aVk2f7_<(M<"
    b"Nmu@vE6r`4sc6sC`w2A5=>WPzg#T#!WnO;yJLGKGi_O#CN?nzf_<__hKtC*bg^#ZzKt?<qQtz^2Dou}FP2SSvyZh?{(yObeL;T`a"
    b"v37E`nB$D^>rH2aq|0s*Z)5UN>g<z(N(7!($Bdcw(3a91pcbUqnQ8)kQa4Hwpc@O*Pz5xx25q}wk5XsT$f==^J0fhB=W_rDo%q-m"
    b"2q}j3ilLh5LE3D4HxpaS+nN2tiUMm;hzel$bMM0M^&;G6Nl*p<E>}d#pC>V@ExEz|VQMd8yTV%qY7}L?2PYIgg<D=8Z-XuZP}fo$"
    b"vgK*YR$&$mmlk_uN{SwlodVsM#Xgh<DW%t}tl4?3q~5}Z;#r@2I{w7ov#P!;4V;x7W5#(ocFPnw-J=g2-68h>KR5hz?7rM|`fJ6d"
    b"lt<})LISF)WWle+w@#g`7bSeay>fsNaSOTJa->mpC=~?Xd`XnN1Dy+dN1T*|<w=nn_2r%Xo$DB;%Yi39WnZ+||DQukN+E8U(yWkM"
    b"XW&3KYL6x9H~@zp>AdTu+WDXL2wCHQ)gBa(vTPUg!^JYaIJCj_>6Qp`xpdpVCt$w(g$%rRp^pVG!Adr&#4Joieq+{3<e`<}G&2};"
    b"EWm;^hWV}jG}=Uaw9B(M`Y%4WNSe_!nnpOPL)Q<!IDrqF$Zrt|uq8@-$)$!s*&MWrQe^W-JflA`f`<u%AFmUr9te=lO^0I_@t*N;"
    b"y*kkmi=5FQ)(l!!os<f#3-#ybnkhuTR$1YH5JHiXPv@pp*&B@X8>Og+akOSf7*oO|yfBt~PYN%DH89iyE6Z^*zJG;hO+Y9InM~4u"
    b"{D~+Q0`kagBZdU_nJRqDEFTO<O5O1JF6wm3xsCBB=k;vtVHwVRaq~>7ZgOfJm-l@DT}7i)#o4iw;PhgdDl5LDegV8P<qCv7!@nk^"
    b"+{ob#*U2)AfDho|TWAy&4aFkMV)BmiJS*@-zMEi23Lv3=Gn&n|{pgO%)(2^I{TyRES0W+?oa!QVIjV+x3mTg`1<I<1VVC{q2G3f%"
    b"VoyPcOlf~?;)ePnqyxb&0K`;`FB#!}xn(_KI;_9qodzN;*{$6}XbWjhJH~19xC`|JM8ixq$smmFjV%qd_^FP3O2YO-vV$KdX7sh5"
    b"dfznGe})!T-1SRqucx6`fhZ;w0T8+kshvp(2IrN+TQcac?!v};{Z#@pXy}yZ0T=7#7$nZDiUs3>KnZDH+)Wc}CQ%#(13)gt#TB_Z"
    b"jX-EPV(Qw^C{({IKwfnpeA{@Vu)UmUeo89P53ctCelq1RybA{u_;DSJxqi>)D;+pr48&Lb3MQx<M9q8wFztic_Ls#+RG^dbGMeBr"
    b"C@QW9qp*4L`c<QJPM^k1Dqa_v<+I?id*m1J@w_q)P?bv<v>Uw1A!28~YWVmwr5O*!w=AA^QGXLRHf{Vz!X?4|H0%<>i#^e$0p9us"
    b"HkkNra`1z6{OK`LBL9unVBlu1?D$EHmp}(?lj0_;(5TX<cudE;3KuDz)R=yPiKWYU>bU|Oo6S}AT>!RlqNTYK%eH<0s0`A+)5ipL"
    b"<wUL?B|{io6WgDo6rc41F2wFj_d=xr;!uw=kIDGOn7Z}k%%MIH83eLUU13uP=Td5CD;S96JAhC@dMl%L3{7O~t>hFiiFAE3KBCBZ"
    b"n_=9KEZkeykAb^&wKE;0fql~z5uGyQI^l19JPt-knCn_(n!ywdGaS|fF5?b9p3lz=Nm70}SmV)Dm@E*lmorF@<H@@sfYey}+5KnU"
    b"+g7N^%=iVkxf~9CEbc~z8(SAQPvhOIM^$FKREgncniV`<w~V~ZTC7`m-L$(C_9)d-Pc>(;B;FRihi%n5^zJE=C}=jc$?G^4m`ztg"
    b"%6QYNluEcyQXa)cC*3@EJYGz9;dUzdy(WHOyT1YG{a;(aeUd4-3yRbvqeL49g*x~T{Y+Kp9;y(R7yG3e+VBHuS~xTrV2T#qFx)6D"
    b"qbtry=c8$(Ke4Y?tVz2Og0<MJ0tb1Ab><XrwBv{v-j!J-FdL&7kqiK$VZZKDSo~-Erz^LakUg~yca9@Pt{<>-xU&0k3#FTh;*g4C"
    b"MZ?n@GK6liFaEiTR}9n?mZA*(YJJh8hjrrwHvXq$cX|^jiEsQEg2e#Uo?Cr{%<6R5n|B_4w;$b{04#jQF>sBG3`7F4<hFSDOx2iN"
    b"kop;4kwcZ@w;k-o!H<+xhIa0jZQYhG9IOH{p~I>+(zuJUNI6|soQ%-RY+t7*MO`!|$#CX~l14_1LyD~JTxCRsr64jn-n&_P3oY}Z"
    b"R#9gwbR_uR*8C=|HQ;7Ut>ZuZaP7(%zY6*zK*K)`2v=X@e}dWI=}k#8#iP0YJZwz(1;_Roe{(@4s_+d^iJpfY^*qpwn!0cn)tpNr"
    b"qTx`7J~kxDnd%Ckw&@DsFbtJ;km`Jk8R}+dpl%H#4{D_7@1uVJscL&ogV6#<A^7th1PXRjFrb{gs1ic*86i<>m^Od*C9gSUI7;*W"
    b"6fxk=i$WM-;7$m!*_Iilou~c#*?!yAu|gR?i0i{G3URUC6(3shu^+LMJ%bcdk#^!rrDOid-paRTqL!sDf^mHQ68G=#$3A{yKU4!)"
    b"H#k&%nKtYs`ufv<b}8At{6{R*%*Hq*Qc33%IRSoK_T&S0dSXs<PqK==AXNtjnBPuEXQ+oqUNOYCE;mVRc=7Iklka$N39kIqypD<c"
    b"+xE5&VX((@Vi#j^z(y*|!NzU4?OmE)h>M{(0g(26+4J}FGVAv$T?Z?yrr@BAOhLBbXUFsCey3luCbR1)x$+2N!Q06=OU6hj<X#g1"
    b"(m{-H^j)g~IIsXSsNr9{KZLrHc~7>(e!XRyfM0mZe@smqbUuft{@GzBEp@rRGeEmd94z?%CzR5xw{Myv3K=dF$r?t)3y|AgluUet"
    b"$jx6xfg=!roS1*9#61e#$RylWh&Bqh34J#$N^{@#nk(A-x0IWr3`XVxB=k#Z_3?R=iBH<NL1Xz{fHQA6UjI_nedDlc%k%R$AW3*Z"
    b"{eteMzix00{gZb-#Oc@7p{+Czzkd32M+tnjCYRt|`1HB*tanXcaN=YkGQqi_S$^T6nn;^E-lc8Tx>2=5hg<sWB&z{Ap7OxN|C91I"
    b"aGyT9_^Sj|&JtAVW@cxi>(~cVZE3UxBLImw_~S|xN^qO(6L&2Bc7EZch?Vkg8ZKRgPQL`i7vRo{lEbu&!J+v;SB1>BCZ|Ol8BN2N"
    b"#cnI?SpF6BDM!)_xqtdx+jpIR$>|UxQP9Y?rtT<fk>L~r%gttRVqGg{P}tFM`5(iHw_4n#LUY924ZHh+3xZ-rX%2#sJ5KmA^~kfH"
    b"F~ibTNaKE||2moIwB>p8PdHtRCL>@deIXOiuYe?zURW>#dH=^uIIg1tOFdb9d|6Hug%@m`<7CFUdOC=s8<Qs@Eb1RQ&*rgCccZ5H"
    b"OdxHNg_`(>N-_Bje^wWfS_Nvq@lwgTb;b}lVP%cCNz%HT0+;RI*!sBMU2+UnG1{DVnGCHYYAUQ4emCfjm`)sP$X{@ValnX;oRp@C"
    b"U`s_>*(vahw5*hgu->~UmXCDo6u{}Zl$#2{CcvzTk%A<AZD?w1U0W!N7kgRN852#T@j!OBA{$R88~55umS7aYDbO;Z6eoy<nzZP("
    b"@b+R&N1=HDuZ&qLw*nSbeDsFLzkc6RoKctoesc4Jn(a#Zt@cQ*XqCoY!6WD;E3FG~)?9UtaS8mBzp9{3tztx&e?bV4H7C(T!IM-W"
    b"k%g(a2yYV$6`WI(4|B1|_bnaOlE{T(tYRle0fv+G%;ou!ap>GiXw_>a+ZNo<dyh5gzfX(BU@Zs5r8r8KtDdaAXnfS?>=;u6YQt5Q"
    b"7vY7BEh9OUdx`Y;MlvM!dsz0p-bs+ri$RpRAISsTHr|f^nH^1-%ZUIDId@h-{OsC_Ix=>pKyrbUx3N`DVeh127OufOpDVtJI(z}R"
    b"9aYhRO8_r%48VwPjEl+g;{#Xz(qx30_Bcv1Mim#az_Vh=qv@>T+xM$_drEHNfZ~r#9W;f9_7%3j*jhWFW!zK^t$*!PPKzCiVF&fS"
    b"qqqE^5{{)?GKq85?2D8r*+3Nwj`p4XF)axR%c_H_04$TK^D#a2(C=L@k#YCOm2Y^@eJK^)WLZ11IkV{H@No>N;fSRE95EdCUGjfC"
    b"3JkUtx&j`X%4L_bKMOUY*Fmta7z|c3)CFTqrFiGBquc4_uv*?qK)_3qTWWxiojk75rEr2X9u*zmosJ{C1aScfH5|F3?&vkx`8wU7"
    b"&HdFycp9WL<sRLlZV*_91_C~l>^yuN;gm1D+A;s<h?KS1WTnUX&WkD-ay6Qm4#E4~TQBlQQrWMPptg<Sd~CHb^8n$+MJsIQs0QIP"
    b"yZKJwnd6#s+e-$Y`M*hUwdEM18foGL)c>oPu5gkD>IELz$h{dil1kDc?)_}j4@ISoqwFi;8<8%8YXy?SW2mIA6zXLaKrW!>_D!`Q"
    b"VR5C2Wc_WlrawWv2g*$?+*8b4#4^+TSHo|*ou`d}IR$d=e6Z&7@K%bm5H=+U{kc}zAKp(6(8~myfA)o0326;-5cA+j0xdAB72*FY"
    b"xaC$lQ(P1N_SJuoN$)~xd|eD?zW=Blu-D7Sz@tGNLG?AFZ|~xSdh9s(1p`O)l)V6ZgJmevr9d6nZ70OXU6G}Uipyjl5oyg5)#ryw"
    b"e&8=G*p6~@8|QCr`keKZ+wzYz{Yo@yD^0Mm(#=eNz5v%&KcWISb{+NTS77+l?)Vfa`Bl@hw7J@_-Lvg@we0sFjPKVyPO~d)K6C^d"
    b"r%;&kx|6PNu_(ojiOVAc$}$}uckem48C<pE^U+pYG^jkJ?IXz8_zD^&?(Zeaa+||xcsYM|?A|m!qgLqdNsPc9z!0y|86%l<^^1h&"
    b"53b&K#;jmBTK`OEAUCQW`04()v3{CZTG3}FgP`}M6JshzQE%vkEs|e>c<-sxqUVNUXgenp1=cqy#DseoSq$iqYNho}gFU{|kqsVC"
    b"9wS6WXY<JAt#H0)>fKPsyzM0C(XpO{*gL-*5a@)ida`#yKa!4moAG7I+IH^w9&1>R*@F;}sn31eK)5+RPyJ3Aki@fqW{Fzuw&hSG"
    b"nr0Y|aaQZ8rR}vXyA@jfv5KDkQwRESRF0CPlsiV32X~YTywNBu?ye|_8>*FwDXtb)%6;a3RL5S)k*_hyJy6Y0f*)WXt+Qyzw!*zC"
    b"4JA59_7(W%k1rgZQpe-T`(l7Nz!U8EN6t^UV%LJdTvR9X{R@ADM1X7Q0oNb-#+@d)I$KNFzk)603D>n|zFB8a>zk=qFl`c)$suSb"
    b"mYbo1!9egO1{OMz{MCLn{Lz1==Q5-J{iF+Dey*~A!Ju&3HK@{`s$wT$tF&}_oT8EId@T|P8_3|Ob9|@3VfD7YLa3p4N3@;{RizD-"
    b"Q1k~eQc1YR&N*%9!t~g=di-PNLLcD|^uOo|c!*vtC+r~_(QtBa$3|suOYZumATI?P{>5N@^qr||h~-vf+B>vgYpZYp?uP`?w$lx3"
    b"QPi`)t9At}fepuvc@m0w+zw&lJ)WI!-|XD$`e^uSmjvqQ?lom5YOHRI7y>O81h}}|=1Q<9XbRBz-q;FUC&JE|SY@v}nf)eF`%i{7"
    b"Z_3p|eBT;~U@asHd`3pv`Dgi&4HuJ>fBrb$^NTsO0eqvb)L>+ja8nj*sWnAI=1^zEO)9A@!kb*xxIrC{tF+;^H847}do?`VJzTfY"
    b"@BbW1zu;D>lO|+4W~}$DW(XrFkE-^yqHm^C$+$qnI(c`QF_RCUkHd4%1d%ss;2EyxWK4ZH+Dj*Wxvxj4{l(2uFu7fZxM7qJKck{&"
    b"PE8_L==b4L+DNp+NaSxCm*T%WBhi1bWnTPg`b2s!ML|3sij^V1AlI^;8d1maXxD*DUX4E}F(M){lgToxguxsSg2Dqj!<n@z3<ThF"
    b"ujv6#q7;)?89-4XfvNYc+YByAs)&+S6+%}K0kG1`KWjFWdq(5C%5yhSTbwVD%wrW?A$}!*pWoc9RNC6xG=eLVOy7%r;(f|ydlmG9"
    b"->9MxiTc%5@*1&h2)kN$ZqpUEYWFi*-SE`s=hk&i5)|ljJb=HFN-$DL41OJEvW!9CvR33a5->(axf9^f*but!>BAB2t&hs|)^VmZ"
    b"mt%6>?aSfCESF-nd7jzulr`Ks5e>>n6~fPi2rV+CfTnBvLq>lPqfP-sKRN1~+i{qD)+TG5R3uKK?-SVgDss6JP3=v|*#A)0@<Ihj"
    b"&1xFUV^x(!I--_(?^(nRoN#NwOJ*F43n==5RF+bWo9a+ONI5(+ck|?ig*HR~bTV7eyuOUW6kL{v8FKzkfHH7z062~MOQ&^r&+I%&"
    b"jCd(p4wnNKgu!a-i?8rwSCRrts{NW1?r4vkH1VJS<VH5?==#)xR1INz;2?dhIvab;7-}P35zNIqeDU!so*w%6OexNa4C=9c$W%H-"
    b"_cGvacWY#*xCGrd6eohXhj_E@9HpmY(YFIpOWY<pI)#ot!@E2KQ9NxNI0hx!r+S+$0R9t8M}m9foZP#mFGX?Jr>b&^Tv-}%fZ}he"
    b"`~N$p?&4z;vS2U(AbFezN<mQ@x+0+8vES?(ljS^|j4V6{M<Xz@;T+>o!OkDLE36pX>#M{>(tf5d)cXQ}SyzL9M`8Q?J*2BS%-+(J"
    b"#eq|&G|^w9irsIvNUos^e+4v%B-{$xHisT6p&{H}4kxn(;j`TL5*-Nqq~`~<?UR>wZ@W@JN7Mgr^h79ed_o8XEapF5vHMMlOOlHD"
    b"VU)s(RP4+62r;vy^}uF+?%~z_-9I=NY+qvrhK&_BiFP{&Po!Q5<)9IxjU3s}2Pe2G0c{bcyt9dIS2yW55*LQ&E5&9}q4b|r_CqBP"
    b"1-K}_r-)c0(5CCM+bE*j_5dlsZ;)o33uzepj<{i5vDcAQ)sWN-@0Eswd#2)KxTo3sN`+%ynsoISCM@XlFgLZ7i~*<jdlh3OgZ)^P"
    b"SRnC~!eE+ZjWwtup$%T-?#qVA_Eq-1+0Nd3x&8^d^`eMTIU|twS{Q`S($q)XY7W?1m!9c<cY>R7%RiV<?NYmP(LY#!Kh2f%3%Lgh"
    b"KTT>1PR_GmkI!)2moKTl(G^*|OlL4{LFxwB^Coa+Lvk6th{v7qSwu)=KU*^gCrja^d{3X2XD?js*bY-hFw2!FI|*Sr^yai~_w*_Q"
    b"w~3lWH;+%cCYaJS2>oB*jy1x(VF7nt18}L0!Az^N1Ql#j%&Bx{-UBbY@kj*rEsqoQX_{%o;=mbm3CmpAaUX^G5vTFf-Pp*PT(uqJ"
    b"7LzELzV>z$ZS*imBa^f7h=x3<VR1%j)v94TcyhK)3oR2vK<MLxCvv7`CyES)eQv#V@xjr()%hKSOX;2&B}d*rFZ&wJkE80c`U*2W"
    b"%m4qW(^g?cQp)%l0icSfA^3v+G8`^Ac#qOjzh{!YOyRRD&lg!r<KCsa>pBnDv97}{xL@RWD~Oq7R}|D@i41F80yv>EsRE-yM8Kcw"
    b"p?E*WOVGq<l6;YrYMSVp9}u%G1M*MM4Ee-?GXbj=%UmcFN9#UF$rnDW{c6OqQSTyGNKZ5I;*^DrzUYstjp#pvhkKq?ufN41F3)fV"
    b"!mWr5G)=X62|a3vnW`=X8F-(KJ{z0+4yG|ts2oK$owK2Q-^$x~Ab55P+y6cfLc1{w{Q4kmEO`#AP^CyLx#IDMsE#0v9X1T^M=qhy"
    b"0Dr#8Xc&e06@hTO_-EMS>KnCtnAdpnrQKmrmYzy=kMX%m_T-$U3rDcLz3d;Co!JGd^v!6j`&Fv9mzyahk{2%`pv2Ar>a^Z*;3%AZ"
    b"p>jy0gcWx?InOcbnBjiTO0VC++!I>?+zlFSm}2J`MI=z#&b)|p8<@>q!$kO7O*?10qUn|TiUxS{aJc7dv&-T*e?yQCaH%OxMiE5E"
    b"GyLq3hQ!uVz?+IM5_QlR5~r5O=b@dWP%v-SfX?K#8EXAX97kEtZ(>CUMDI~5lYQJn?0=qeunPW}(8y0a@L;;2N$yrs&~h2ZqP;j4"
    b"nh95F*)d97z18HJ9{M)h74CKW)TC~`VdV@JeN>;kOMr?lJ~Zo`$G{RlOrFV(oRl2wQ8>7T{}3XOYDd^o4N*#Uq=zWrz&@$ym14a7"
    b"!b_LTx^#`+NwA=WM1!yn{K9k}&yobyqrcj_)M_Jq3g(F88lX*m?q248>!s;6BmvU6lqpe(#1|!a45>&lSXpP>CQe{UR5rwuEMT$F"
    b"9?<x_&<b8yQfw&#g(bT^ctw&h4!(Tt7MP9@#MI}qyeCam3Keu?kv^zLllh!38Zs3O)DltGvD+Kn6vT^YqER&T3tW4#(*RgPqH}bR"
    b"or)hXO>5YKIAfS%Q9_|QUvor#{(-VEC?Uz<^txli&!zu<013fiM#3e@QKleDHI0QAn9lCwa-K{#+7`tmVANA>zS8!Mcd<4*J#z^6"
    b"3n*~!)hSCX8ZzyjMKLwCry@|2nci`|=c$-Jm@OB<ysynmGqt5>Abl^bnuyYANjkBcnX$Vz{kU8h^L7@&6OK|l?Y6G&^qKJ@qSo*5"
    b"@?fQ2G2a!KEpD1+_H0aLYrX(dB*OCJqkF(Fg9jsxYk>Khul!zb<eQ=#PMO17CL{7j31*yYFl4$fugXkuC#E@oxq#_NFHY&}A<x)V"
    b"!We?d*8MBbA9k<JIf1{yP+}I_`}e>B;*$mW3c3C<=zdTFj8^9CuVGVuLQLe4ukJOw-9V{c?^|uC7M5KkALsa7RXn<{5xS;I@mVy{"
    b"UYqHn>t--v;o_O2^VFLs5Ic)s>PE$x-<dZJ*F8GnhaWLGpb?dVIP_T_G(#lI&R}x3Mn$Q4^vR0gAIl2#5(>?>^9QAK3y9;ttp<5f"
    b"r%>d}B7MYw_ihP#GB<D!KeC#%%L57(dP=$pmhPJO-~E+m)_m~BWPE0?>8+#wnQgJsy=EHTUum}%%p!Fn&E&A;1^bBZIDA2K^~xzv"
    b"9YV7k8p_EKb#rJ^u|`O~3pS8dm8ZhhdW0{WzazY7FTsJL|1^ps!aEo`(6oxJCr6Ym@zL<Hy}e{P#qgareS2v1mov&{Jm$D)ZY`A2"
    b"uxF3HjZ50J)t^-Sx(DR9vANS^cy3Li5`DxFtgrQms!-12Iy+InIn+=#f>Tr$qz&3J$`9FG7y>WwQsZO!z0jxHB0l+>;q|lmA(~~6"
    b"(@>MD*_J_Ko!58#%e)*v#0=7u1wJBm+=ZzG+-<Kd&X&Wc>-n?32Cj9>toO5`zE!wgQ(M#96Sn^u7W-+vrZ1V{EEujQ4dii<220>l"
    b"aoUu!^gLB&32*ePCUM!KbdgkTCZpTtipbW&XyAnbj4-yZSj!J8HK$WBc@$sB5diuS3vP-dZ?{H4qV!nrW<gY6;K+qe4h?xc^<8?A"
    b"o}v_&Uv+v|<t=lF_O3U~(={pYL|?tTd^ohU>OHC_BQ|7^4)_uq47&ZClLAy83<PhDq70ACoJyUPohcc$s{~ZBRA^C`${HG)$}6mK"
    b"J_OPZRqYqUbUv&Z9qjl+5}>${L?S0Y>0d1t3_GP?Bn)4_XIo;K0sye=RRr9321AO7Uy?(qh}oS~w_b1Hqaw92_M|`!EoFMRfsUK|"
    b"1r_)4o}rw;mo#c5l#JS#@kL8s$&9TF@Pcd=&Jyg@kb5GtwFoquY;ILxDulBn(!i^LnwLW7#?)ZB7n5L*#zyN~+~=zrkZLHx&;z0!"
    b"mP;k~lJM*;IiHqabe}Yq22&1KoYn;<{?w;567Wi9e!$u!1AK%}1xnqLn;Qb-A2T522%2Hm3+r1(io?eC+@UR8KC*39VCnY!#`_Pt"
    b"6c+TI6)3B;uz5Y{#0TC4UA${Z#dP!ybFxIQRgJKFPvbu?;QA8U!?Z<I0S0cEI#khfHl@EbwBbdMPw?+~^@-)Nn=ua7oVa4;`!^aF"
    b"qV+-^xjd@1iAB07l0E#hb2i&_`0Fg#-IsDRN*p`(WRS*Nmg3P8*aR$_7!shUDcz;kmC_Dgf#F#>0;}o??$Nh!!F@ErHfYsnwUQJ5"
    b"OJh?C%~7F1?fzJGNucd$-x})AfjlbZxjEKsJxZ;y+ivu=6TYxli87Mv|L-x}b;BU^2^t<L8CV$)*{JwFM2=*PYsmMEY-s(a!y`wI"
    b"E4+=-c$+qItJ;QPweQOtv`!;?KI{Oy4eiTO7+lpcpu4f3*=+cFc=v;OCGgPo>!C2UMz~eAqVjpt$?o@FO8mgb_C)??lrW|ZY%m#d"
    b"3+EX8Q^`4B`Sz%GK=yq)L@u+#Kc3l7u37cauejZnrrHl>nnvEXVvy|rsl_C6S+}LMW7(6;!wiPy!(5@ITs6);TK7)U#GbLP@Zk%|"
    b"M{0kIX>KB-j3wk1WSw1{&En}p|0@e=i%@EY#ISl(-lY?JGCsRg1AOIoc-H^72h){5+UgyEtGPDWB_*|RW@E;ek@XigXwlf^^ybwM"
    b"{tbBEXPVxk$@b5H^vjK%Kh(35^JKZNj%8$<i8kZt_Fq<268xNfp#L==A7hE>-0YN6oQ9>fEGL-3?kGGz6JdyF-XRZwvjgV!%Sy}G"
    b")X%Z5`HKiyRL|_v+Kt0X%$>p~P#U}&g0PNAE;|mypXg5_^{%#O9^E_1Qnf(V-}o69?e@xDO|(eVGhtH9!@K;*a`1TOo)&@8Kv=eg"
    b"KXq=3&9HOCEg*?Ynka(8@M5<q`5toy+Nny3NOW#Jd1LoVZimp<sULy%38s6_Ek9DavykI|S71uOd@x#t&2XmpG@VGmr^oG*cNNj{"
    b"gH^nmZa@%M(f7iw@`##Uz14sAYUuf!3vDeYMt3}8PGH-IfXJgp2P**8TZ(mB$F0_BB)h@OXU?HWP`g%9<ASX|t1GFzE70AN9_yvZ"
    b"c5=UeR`z+1so;Us5*>*cZeH-nidHSQ2a%V%$C;L~U!!gZp1^;OO&mgz=Ll5b7JJ0N)?;edr;9*P;>X~ya=g#?!x@OzM|!&2xyx%Z"
    b"+rLBC(^oK_5pL(sw3^A3tlW_A_|bRM^Z6j%W;NuY+yb^sW#hv4F$$8<jt>R2aHN2c4O2YXjKcPqEMB5N)T5S@@Ep{{fwBv`S}asD"
    b"GUAA>5~rRl^T`Zh(?nethRa~D+Nl0Na_xd&CnOYHQ>(_vMs?^O|F31Fgq0AVMc^~P;a!N}@xmVnmQ?Lp{SdmniCm=E^vW{_TeKpb"
    b"sN_(&yFL~^HgXT~mp?z@&f?5hS2zKW?$0_~t=JU$fS3nao*A>WsxWPPR1F*b;!!pX-!x9Uo-J?;yW3dfz4H9slf05H4UK=dto~L>"
    b"Ho0VPx_<M#mGMnsv%V};ZDXRksBQ+f2YWR$(wyNSx+=?}$VLECv|kQYnLC?aLNTALj;U=YbF`t#H~KTnLA`J~>->rlvOKrbyB@vx"
    b"J&{M(emXsKQrxOdFMv8~RnFnRUU;UE@1{HmD^zQpg;=){xsF@?&0n_dasMm*-U!$p3d}`2I;oc~cZuaDQO#6pcQL1|7zkQ&QEcpY"
    b"POJmv2XgOE@vDtYVY9=Nk))9VUCrw9ZG&r{TYh+B!Gkd5-`C2+$qWZs`6J&e(i%U#RdoAM%vo<<Fpa!p(>{)s0a1RG%#vNky%^`C"
    b"(F0^Bw{roS#E@0Z&$a?jYw*7T(OMqse;FN$K*ie4<V!|7r?Kp>w0E=`t1|>f*xgR7UW4FQ1DblT^c@<A9_C(A*G$swo9;7Jp8sU&"
    b"iqmw;C8$Njf1^(&Q=<jTSr=UrhpfQI0<*XKKrCFJc$<V`jw%<b)f3_3pn|vx&7w}mMTRu6buFFdND*7QVgBg>HB82x3Ldb}7EihU"
    b"()^L4BuG_vo&{upwL$WBb&)Sn?cT(c4rul9pi>8_oHYeNi#zNf@N_5WcJ?e82X6z+yb3h@jn;2WJsDq&MVLu#-UA8FBJD|Sn`9af"
    b"di~R`yaw5hEA*YcNO}f>>4LefNTmTbwMG1szfvi49US5C6K<4X#S3Q|l#te#i*>6NyZX9uNF~lD#`-8g3rRW7H&1uj<LPBj;mu4x"
    b"+6rW@*X=C%2DjbOjONN5kR=UfT3iIm&7PMzA~Z6vRf0kg8ro;cR*m`V2raBf{Lgkxy-3a-9kZ@1EMED-c7`Elko`k9RL{-4=~S}q"
    b"*xao;q6;eco%6my33_;SIhpSNhGPFm7UK!S_w`AIucy(1hC{Wj`PmRj1%t^pBduGqS{W1_1llX`X}9mjtC>&>{&*1n+<ijOm|m51"
    b"hm}vb4)^>V8Zm$_dmAh&U25#C307TL!5z)5x(=yGX61FadpRoMTLx77E|Tqiwo^eFmf-xaa$&3YZoS19;+_jB5x?-4Y;0MRC{)$t"
    b"w<Ne1o;uz)dS<Ek43z79yQi@`dA<oV;YGj&9FlJ<?L=yeJSwf(JLqiGTf~)Hq$1l1I2f3}mQ^F&aUQm&ub=V)QKcQ=>Ko&zQGJtO"
    b"Jpt0gt5{chX$H}u)~*1>#@%*ZY8<lsOnvi5<ed8B5tL!X?BffI@Y?+xj*e#`re;?|13w1(yo9V8$tU8)TX6PWT)@MW`Zs2a$n@Cd"
    b"*ff{}z8?OX&sYBI+6%+haMxZ#ixBn}cIZ0pj^pnnBcbYvB0o-J4q_!YK*gQmlcmWiZc@0hNgXZ7s0rUtCkefLa}W@Llx|IJ2suY*"
    b"#7M>+@JrqppNLS1;@}MgR=!Q-FA<Z4t@*}3m?nplLzSfQ+#`Y>^xTbq`6}82`n1Q3>Shw1!#0!%QU~s1T)BVpX(Wm6LyRqzP&-*U"
    b"hrb$Mnf6OLm^z<vDGUu3t*&#-YwL_!AHco!@xcoS99L75uf%JOva9T$&-EGV_Y5fE6mk;>zy;xdW{td1JZO>(qA&ZD203jdiyGrM"
    b"Oj!lsTvgY|$-Cy)<Z?|ZOH>RG=Yi%m5DjPaqLG0im4goB?RZQdA5z1$`m#%WjmtRV<a7Zb(*1a9aw(#YLy@eFVJ|2QidC&yL3Avb"
    b"oEMIMNf~Pt@_=G0w0O^J#*ub6^9t!YIcv8F5<5kBfHy8GT1DB$;L*0*!{FZ1gR!OD+)fq~d}Fj_2G&iDU?j_L2L-}f4G=rd=HzvP"
    b"Zhs|TP}cg-!JZ;b%PdBRx2Qr{U_APthJ_<Y&drGlLTJ9TCWg*$ExmyauJ1$^DhZz{WPm}<*t}|I`T<Ih*a^e;6Y<T{QDw1TMDxZC"
    b"ParV9Npd#rfh7grCX^X%F(gD2^TMG-C$<WQe3@EcO%Hy^x@k53OOdv<tnqOA+F-0?Oy~<H63moC(xoW(EqNrsvU40N^V`|&Vhk1-"
    b"7d&nDpnLdV8I;DDXla;<=d(vyZbhRoTvz~eyzJ0Je^x#jXUPOlk6@q7mY>CwBF-U3D1<0albVZ@O2+F3HGgS$CaxlbM$tFpVGCaN"
    b"e!=7aE(*E-adWVD5EA9gyQ7p(lf1&Uj+A`G1z>_4gc=&mihBfm?lnV@wh_is(fii*ROV=+3n0jP2F~FhZd&F9!vb{#YxG>-pdW*a"
    b"!NFvp>zVfZQ-29Z@-KJ5NV{2=%3zWKYtWmCHU{kd*y-#3a=>dj08IZx9AQ}U>mw4~g#NH36KMR)_+^S?pG<C_k<g^hbZaJGrJCi_"
    b"Gf7m*i#h5gCUvRNt=c_T&UI`rRAV+id*nxp7Qfp}N`|7-0UGyHMr?2EeVaetb2u7V+gMPNh+eK1-JbY^qL-p!fHE@#uJ-4B6p0EI"
    b"g~PK1s;+s9=?=dY-}uR?1*4*&DnZ?#HmT@uHPD4yMgqn>5Cd?GR>t#r`*KB^MO|ip6B=%%&%5vU<y-rC2k(ZLK|`tG`dY8HK;3I%"
    b"=S|dYtB^R!ee{HHxTc+OP=MX|D2kI&i|)?)ji=2}_XtITbs?$7pCJbjYT~_b?{ygpTUmdf3(-~LD)1Dxw;(pxInz$0EwNM_6Y8bM"
    b"%WaJ=`mJsgBtezbhngLDum?kIRiC?MkuZC44+Rw%|68MuD9XPK-!MHt%BB7<nBGgYeEb`i`R-Rk*^fDTcWuV`;-8e?RWzsg1=VmI"
    b"<pU~ey-^3Tp#mTr5-Y&;9|j02FR)HuW`c=j3JMa(@hA%Z^lnO#7~W34a5`diA*TnOsJkX&*`p&5P^fxMCNxY!e*OL6hfvGX<Vv#o"
    b"frpN~jVb!6bn|mJnJ~CHp5lBUc)>0JA0ghuzjm&k#@Ch|34u;<ZbRrym)Ldg6sSO_!x~gMrc+o!y6OW%pG5@J<>S>U>Q;_Hb=TB;"
    b"qM?Tq18rSR-n7|y++1pLjLL%w`P^Bk8#v0$w!N_(s*d7YnY{nD+(Hff$HF-yS<;J#aVkZ86;&8E)4|*Qo=UHeRPT-*n@!V@6)$K6"
    b"z<bq#vjYPUOQJPwToaK6!^k4zl0DYG&Pj1@cNgvT$2IV)@O`Qu+h)brHnpDhWAizG3DC4LYmOJmwEc!Aj0z`hIjWUoKXF1oH#yqP"
    b"mV8YfX(m&tvp3Gp`+9K&$fwUDq^0QYaFJi>#F1)=_#nn)z<SU!lvOe5{VHP9Jh`kS3H6&F$k0d`fmld)6KP<mvaXPhpQSR`YpGtW"
    b"KlSMLg+%@2O<^fvbSAkhlThFEuD0UBM^?SiDp7OQ^o_$bG;W$}Zfc$Ta_hO8v+~q#HX~weI4qgv_--Nw@;w9m%<WQ$GhhUp7<dMJ"
    b"VDP`xCdL(uxe=59(&>wi=))vv45oIru@~?KRWUAy30cmiW@Lkn90FMIA!jrAWUqolkTsg)qhr7zmop#-iM)huRtxJ!-g-<s)o9xg"
    b"RPy;5pB;}EPlxy7DKQ_6BLGcdy?8NGdEMH=tqJwcBSYkrcZjW1L57lhX0JkNgRk`32PNOWZW%wgiifxZebo-AY1Nx6)E#wIXSMvM"
    b"6@UZ)x&r2e9@^$DgG*f5gQyp^mG2g6W}~6F4-hlLId~E)47s+}$yc5cS-8K#2_pC%*?5xk=gB^LK**;%HT_ZKqw|E2^4DjVN6bo}"
    b"nUma!DS~Bc5i~D_JMt%(KU;(0_umcl>fAn6+9(%ci{knLzB7=+yx>#9%9n3HVmv+*VzDV<o7N&On7Os08j){`ss{?}%{4=<<a!1_"
    b"j#)Rme9A~ACe{rF`wi>vHn?ye+DHw5Nh=n;VKH<O!&i)^gmrJ@d-x)M8yOmxn%|=@;P2XYrP#__!>wn(7a6Vdv{_;Om6h4QaJDdO"
    b"@DhAcpS|ReC1j|X5L_Kaa^<+{@v)+$h)~y6_Xi+p#ZY%EO4k>WTH*i_#Jm3S>Cs_CJ`2cygB#G4{$h7_A}(dH?BTfS`rz_^3afyl"
    b"diOC%{`ErMK$*m-aa9F}PQv}4jOA<X{C*O*2cU?j%YZ*+_|@<NydSl6qiQLefIHfH10g@JL=)ddUxfb+K6}D!iafhC{?Ww2$8|t*"
    b"&PdA(y1-O(Rc%L%BcJ!a-7F|N&w-j<6hd~}a?C+P&+^4-dMhvtrExxK#hx~CB0fr~67wr252pnrRq)~BF+21sOh$+o0O4*7EQa9Z"
    b"vX0va7$VJZCd^u;@QDIp%PU5--QL(M*J+7S{ldO9pT)3P9kq}#ARC!Br+1Hov!}vE!Rh=m?#~l%_vxBYavj#D0ND+O!^G=c@0yY+"
    b"E+6ZoqT%A&M<?c@?SPEKEoJyY%i*4kD4>|8rvYu}(?9@7U`=#(Gh%*O$j#PFf)2~HrMm?GD2JtD>icYgVS`BP&htJgx{j0Lw(qN5"
    b"{<Ko49bWvATf9QHaUposhw#&;CZ?`qhU9|i@d5C_ilY=`pHI{6H29RR>A$vlTFO(}VQ+q@OUv%d5a=?xgZd~c9Sjfb-&bK=>(t8t"
    b"bDwO)CxWUzzhJ75vH6o1hS#fD(-(CnHKvh`<NS=R$s{L?+J3JlN&zLC=Ms(4q_W+&1|UxmU2!Mt2xI0tw=LWVR%d6=Z{n?Fs~XLr"
    b"{Ho*W&4h(Iau&BQImOxIoZGwc&+lnF{LFPY2fq>QS&h!)OKi0wj!cP&b;IlotIu{&d}t`fe?ax+YA0YjBA)%|;^vnN)|Ia)MeA$I"
    b"eE)AZbEjI^AXUksSpDOCf2nU?Aun-cpXTX)Yb>Ob>gnS)=Fv4u{7@{;`C5O;@qq!=bCu1<h~0km+JYmjinYvcQ27&?mGu?JokU1="
    b"JvOPfxe;(>A31m&UZsXUSf@ov#ebm)Xw=NB$v|G?xD#1>vArt<9lzK^6zm^(F(lFUNkFBW=iZ2r+;oBdTqN~Wg2V2mwi6)qiOO2N"
    b"a2{PlU+2^IjUpp272QZl`&(>F<{YPd{5b5_xR(O-=!6W+O$0n+fRZ)(eg&QUVhu)z)2GS-D6Xs=>g`-43ndG~G&WM4ap=;3zJnG="
    b"=<jA0Gju&5tT+&*0S2Sbb2v2*ARzY_JJSaBR>8^8?xq&jXq*hco`>Ug)s;~c`Jg?wM1qCP@^w&LJQWNpqkOSo+wq^3uRiFs2bbI9"
    b"<>k|`r*psF3^YFV1jOkk4&DZIOqJkkzxWi(?NPx)h{hJBXAoJ7&@YUXWc0gL+_C`)mYk;tw;Mr8#$!mOuqjdxG!&)9=aj<tEzgRp"
    b"Sum)2{OZaYSK;G)4N&}ZDvy%Cyb%83u%0WP^|L?hYe}~fc#bIu*fV^AoW={elcSmhdPQ77$$%o;eFEi2xX{#~>x+^FB9+sYY9uVA"
    b"k6S^MYF*|#0`5-MXj0O^5A@y^NN^?)Y(q9Cc$SbybIW(gFPxV$J5Zl$wuNy;(N}#-KE7nF1@9wqH5xNwXLHPuA~70vEJU@7Hp<JH"
    b"Ei#yg1cVc>xJOM0taE;S!~XAXNcc3L^%i*>;m(8$vDbR6!=2Q|<U7?o)`=M#`o*!L<m(}jcs449;+247rIffM#+EFcDCSu$3orAL"
    b"WQ!V|RijCYfwCqwJpm|L0lb3lpV`n0Dzy(f>GX~hi0x9#zdXBx;YE*lRWSXg$z{ZbC93pAeYjlZEY*^)c448;-*V}jt_NaSsK14y"
    b"uoIMVfQBx^wyNv9RuvBc+L&B<E07M`wKGo|W1f5r69$G$Cu%8*x2ZQPbu$EgU@IT6H}*jYfTOdr+Sh5{04M$H7?h3f5QmpD^GQ3a"
    b"PAh#`jqGmD4y(b)xq-pD5Hj>8G=Cud*1HS&1whp1!UB3L#k8m;;V+MBbfAt3@~^qwvJC5aD=Xp+y_xXs2G*%H7UOoB1>o$OnO1br"
    b"%lyb|C`meMNATc=^I#OCNCl)nojt)z-%9}Fx%yBbX%MmuZ)!FY;lV!wRm!Uw)99~>jdmF&qijtUGJMw<P$-^qXIlM9502(AsKhJ}"
    b"!cT&A<O)_zke5b{z){92CfjDA<GHlw@QT?GT5Sjh(`nYc4Qp6+Yk{UV=usI2Po|>0k4_BrE`9QIQ&zQAl_5<Wm1J>gk-KKjz+rTI"
    b"-Iml1L40|9_jRv;BT>b%f>nd%ubQp6!k{_+!C?Ewh03;@g{@9iLmo5xdU5uE>|kVp*!n0|N^ipKAEt1j2mEK8dlx9%mS3BypC_qE"
    b"wh8D(cqilwS2ve=_^<lcA%0iU=H~ylE*zm?;fIj{@#igkey}>SQ`+#hfw^jfu}#NjbXIzx34Y^tUk4b49uF{!Q`xBK0W4b)s)8@O"
    b"sUM@u)~ou#ieXUV5yf;MZg-Ijlca08=O;)Yrxz=19+Of~WbPoPQJa|ms!x4>4rAqgn=3o8t`2JNWHPB`<>sp6u4&D5OvLV5Qj{*u"
    b">u6_p8(z$Z?dzK|O4b)UfG51>vBA%wJrvlh?lY1{Srr$+!T80H$KLg+#TD4sz!T_mt>%F^C;!phKl#7xv+&#ng3LopVeU~HWJBMG"
    b"1OI%s%BpP`;SpF<3ns#>6X!)_i8{p6y7H#cN8$NCA#_XEjwCyQoA3tWQ;BCFPB|-+1H}~H^Rm_%@KRj$Qom$W)@U^hIfnC~>lxV^"
    b"+T{btCGVlh8*7()VBJijaAH+B(F+n={BB6hTDTw)!*)EPx%p>0=^{l~FE&K4X72|(NGgk+ox)zR>Q=#u*ez>HDW|>8igTuX{n<hX"
    b"DOao4CvSabV$W-$N+I`Iya!RG@88#_J~&cGyJDFNmd_nm-KkPhBeoJ4&C(aTJ(pKf0XRC{V8fh_e2LjNy1buf)4D^S?<YQVaq1zG"
    b">BEt?>g{`$g`rxU@#O{z(laDUCt3cYme9x9Gph?5+jZR#wd^0kYG!uNv^8SR6t2sPU(ka$X)0N~kIGSZUE71>dI2AyN4IpuCxi#n"
    b"!pFI$NHrmUDeJM&C=`70l=N-$BUNngLo$4BB7#n<2qf4}PB<Wiu$P=vj$ES1;gTJeP^fQ0C1Xj!>xue$D;O&QK;6O4S>&s40lH&T"
    b"zAuT!P0KO$chd71iYTzo(lfOPc2IAXt+GOA&ri0~P+XBkgR6{W%t{UVf7l(zQ6^n%wJY}LKy^-R;0sXs{i~)eHoyAj>-kBo5yI#w"
    b"=)=BNI{DbCTfBG#v-uSv4g8<*OwTB01oyxqnpwQp*3iM!#%Zp@ZIf<bMeacBxR^mnlKB;r(pDyNQ3>3fI0~>_BeSTXlRlIx7Xa?V"
    b")r{+Cxy)A#El(jcFkab>0+%prp#1VcK|g?fWPH?YT&Gi%m`b3?s2b3Z`R0_z#_r4V+lk1^0`I(8(p7u$>EiCgZV%=o6bjYXGf@5d"
    b"7Esn6Ofi3++Y0{*(0jVWegD-hDM~ntUm8M?rIw*=%K8Vx<&;1KLm!Nyz$e}is&FINp`r|eACelf!>p9#&@2%0fhBZ@^SH-|X$TeA"
    b"NoNBq99WNP%n#6R^Gb3E!h;fd<g6)?{g<ekc4!_BXW8}}SK{s%`@$uOx0H+J@OoTVK{ej@`9??Zp9k6geDSBHVC>WM@59-Lv%IQ^"
    b"fmDPCSi$~ztbZMy4I7%!w^Wx0EN=H}?CHw*ucXPpm><2*y@<vV5kxe!Kq7do$x~ZBoL|scLRHXiRw~~)FI2aOX!v6rN+Ufb4am4K"
    b"t_Y-k|La345Dx4)X5uDVN_@2Cjm<=t)7g9;#+-T#MPew{=>;)BVZvp8_9XrExKGH8%$Tgp_HPq+VTm)$XX}7;jang2F0AntwSk<+"
    b"4#4_-cMY#{<A<Gnt674XIBVp*yWy}$ACLdnl`jHDWk5+Y6&_8O(plW<@&mZ-@$|&+&z_xF;>V<^`|=3l(|#S3Y&4!_yr#;A99s=J"
    b"p`FHE-5s?6t5ubzwE=G7F2A^|Vv@S}i58#d-8Z+nFCS}Ad`(BtLWa0rZk~$-v3ogI)v4ynvE0hUrG5|3D+ncm07GM1clbYVaRShY"
    b"ewuhluYD4G(8h5PJ2M<!muR5|>w7Y+<Rde#B|_KBm(W@%gowYvlsyHejKr3>Rbqp%Dy3C!^d(^K;)m@9@rLqp*-zD`#v{pgK+nS6"
    b")h%61il5y*d^j9AA-!;$o1=Z(+x_ibDl(D{6rx7-Z(cQS6+K(8Dg9-XA<jL0ZoQcni%JKny@cqO<kDb14ed}Nl6F-h86xORS)N5*"
    b"S}0-nOStsHmgue*koYG*0xsD2L$fiU-F)K%7$dZlLOXXUQkzf0qsAhiCFAikl~!2oYnl;@Li+hiA`}2RS%zJo1>f%)-<frt!`~Xb"
    b"OR=`)3dF}QFsFa*O*O&YF@P$RYf&qxK@n@zyBXqU7QZF)wAU*6(v-L_AiQEHLg278@yA>t7y)6h;n1|}Pb{qEmb&8AUr(Bw%GKW~"
    b"w32ay5ZP;bhdQJ=%@;-cvF*7(Y-GR);!!|nY@u*s_?~T=dRtw2c7#jn8TpPsWT56M-AvbGd%|+kN06N7?4*rip+QnN<N!}r`4gXy"
    b"%i*zG*A|ErI81W!@kG|dN)f-1aJ`?5T4vJAd=i-L<LoJj7XbrG)$9M4ttVCxs;w2XoPa!asLcR1BAjd5J@6r=#+rgusB?2vf~Qsw"
    b"d1<yhvW!l?e-b?9=S&?^Pd7d+Jo!`Ngob7fw9$F7jBGGLw%*>W#>s-|gv)k9xY4_KSBa~X{Wyg=C~R>%UUM&#t=UOW5k3xz_f-t0"
    b"7y*HcEb>rtqVe7+NLwKF=%(T+8ie<sT#grv8$85SUM2yqe~{ugv`GE=$!6wx>Y(UJQA69`kwHEJ%kt-SDsdhwAK%A!!%{ix^XGu$"
    b"$HQ;|{D6ZHd_8$%hNp1!&9zGAnZs^4xm4y;cx+*t8NZloxg5fvY&K0=A>ikGHXr(Vs2$hsgW&SzEYOs%`kMQk|CoQ3=tnQ2C4YXB"
    b"lQpeBE|5g`8W-8E3n_Zwk$)(6p8OK77}T9iHAw>RL$UUZOn-j+7@&n*Hx57P$l@J`mkavNL;~Ii{Ex9XviznDmHG~prYs5f^m=sf"
    b"uMMJcz9`V-@y~y0j$^5iPHn%p4~}k4A1d`t;P?fvEitlx3yMeyY8-wXNro-tV`oAtQ9CnuF%~9Ys7o6%)b9t~IZ#*(0r=lk%nwS}"
    b"qnW!V)Nn?m@?LEh#4%Pz60mCbAy38hDg~J{B?ZWjW+*#ie=|AvOr3I1r!)1DVP#+Tdf@CGUCE3b=5AMvyO)1u>rsug_Ykqo73vlW"
    b"5){XsrmEr+zgbrHP>5WOKF*IJuvf*AM(Q^54}328-SA-wOr~ZpF<#CFiLJrB`h+|l%MhPP+~}ZhC1Ph!6BpA$%N0hp00p??z^2ed"
    b"SJqE@RP!7EQ=%7QMUJ<>R^CTAjpMN(Fk8j=oDH^nyN91-dO(pT4rW17^Pn!}$Ubo_82&SF(&lFRnu@DTk{$gVqJ5NVgst{_l=qAZ"
    b"Q{Ceij{}`65$)>yHN3~J_swi86moBju*3KLxlXL}@^JxHK7~kcpq(jz4EJSR$$L}~_{P*i?hHo&v1ZbINte{rf5mB(G^#vRlg=`p"
    b"F(;QKLK>OEm1X-n*0h8x^}WwB#+>cn>-p1KvELio?&mf&io>J~9rSxuKoLyn9AG!qhJ?{~mOZS)egG_sjkwk|dzDhWI1Tqw*32>8"
    b"cX`k*k+B_xz<0he1%=0$9cWVk?HNY|=tHHZ0MwHX=)58^T|~H8ND*V-WlsRn!BTRH$S(daR6c~TD;;v<{8Ez9Y4{37u5@xzXmt7}"
    b"IT}%RFkBt1bntg5S#?FUt+^7<OgV&B5(EbsG7kRRTO3iFC|zh1XMNgmFcfdYXa9RCz%vM+!ys$k!jyH!{WmNE#y|A0#1Nz%A4m9l"
    b"lz02TuSKXs5hVh<Pw=?BVS&G$vqE}c<KVq=2a<ge7`T-6Efq<v^!KOJmx!ISZc9KQg*G!fp_-pPnNUtw<_Hv>6sy#7k-$^%iYpef"
    b"a<}t2%zqjHx1`EZQP5#y3x2Y6x2H%!ortOrGc~1*0@J+A@SG6*kw)e)d^bRcUIQD6?N?8uL6{B4c=rX8xHQjTy%5@{(JT9OFQBx&"
    b"(vi0iT@4rr*n*=rydI@_5&OdeAOghjx&D>q?)XJkRY|o+KI!{@u>f^jS)z*dq0ypzi`+v+_^;*Hr6BRx5ep^v-G4syWPF3}`RzRC"
    b"R-vg+j_K~q05<1j@kw_xWK>+d$~#8ITY_az!j3o7|BeUsNu3~wK7q>ht!e*A-In^y?kI28U-23C#OH~g_brQI9=Bx7sbIdog7rFf"
    b"O-PaN)Z+c|^UR2I();*^hbpPFfkdcCc6Y6*1L$!upB9d%=gG1!1s)6mjSP#Efmsbks%t#TwP<*EuGZ$@>DeNa%yGwuY&zCL29psi"
    b"G!{)LnQzp_Zqwg}%rn-}#yVaw(vT89_+L#IJYP_*G~A7gFP_qBXK9Hb7+SxDuDi_qD&u>qkjDgHmvVg0kjwJd2bu9b$ZSSUGXI*s"
    b"ks{jx;F1ha7*-N)ynl>GEk^~S$^EbS%U}Zf5v-;RVI5VpIRDj>lTp}<Z4{yaYUmlO@Ms4@|GunX<9`U4@`bq5VL$_6*{+Unlscn<"
    b"1|6yiMa``yOBn@@m=}>d$3Y_w?-o-+PK<2yH8%SyJgD^v$k@RtbJP?r42;|l54`SFomXWcE636CP%Tf%7}ml+(V}RS+Lz(q)41G9"
    b"RrH5CTAn%s%8bwg0Gr0?6?cS+Hp`FA+HWrr74alZn(^M?@&L9A83E?}uFJ$-uPPND7Aw5vdVZD-x{drETaXzzInchJ(RlKjey5!p"
    b"&IK-2v5e?1ZPmoQ-K7=lW6AkvYgoCGJ1px5CEV}+u^s-tYvOqyBXgCDn&HDaJK|kO*#(Q#b=X{taN7&^m$|~=ibIuos8v4WyJ6P{"
    b"t(LsE=tw|U$|jaQ<&6vZ_zl<*s45GBl9Gz|VOeBqe0ex_1-==*Ph##4=Gr(RS2>IV2GQLoG@mxytGuR-%5gBfc3ZBDSKd5`@t61f"
    b"DgkTMCZB3CGtE=#uc-45fht;?HCTxffq3&HfjPdZTXHjUuYR<zMVzTx5EqdtZ^`M3JXCR(a9@I-6%>tRKs^btorj49$8mkJTrV}-"
    b"boY4J3?cL2^{G=zsHOI`Nq{$Ptr=hsm?7Br+G(ixfiWKC3T46irv8!s)Q-k;+-d+3NMX|=`$bFwSZ6ZFXv2mz-4w5?VD<uL*YE~@"
    b"w|Xc}HKls`ASG%Kgm7y>Zu=m})i5pPs7GRr@qomO))9GBRaGg1cjS`u*-PsL*EizN7Q(OR0|<Cl4TSpZ@2^qECw2jf6OHu$KxQ2^"
    b"$((6q&UdI&Dr>)}pEOwk^D2T#W1E$GED16kvdb@LrJlbY`Gn?lae6n~h;bAW_szV?9P(T}%}MooVE3+b%mMnXzuIkt(!bvj>FV=1"
    b"8=d%DYf+;WF|_!)0B<r!j=VTWQ=55+4p3H*Ei;nVeM#xhw`J1*V}zW4Xw*~QVYb~7-_pVj17}6bfB?$%+0vti+3N*kYS|a`S5{dj"
    b"ohWy=P+WwJ7_oJmKmcR^D7;QVXrx?7+@ri98M2x-jht;9>9x|3-b%9jyp~^R{_ldLw!m7}m5i#je6UpZ#cvRzSU4=+mV;e`Nr#)f"
    b"QeVXVfRkYl2ufc7r6j39MwG7PLDdV3WGO4!mpk>4I1pA5(O(cP5r_o6CG3MdDIh_MNe!Jh+<bJ^No7Yh_&k9IV6~t-o_}&rr6hD&"
    b"N{9`2_l1aDivx|wjuw1LP=%AT#W@)WCYNjz5ezblFQqK-XcVP*c#%wiy*?1m@Q^)Il957IIrg?3HE`S-f8IC;LscVtk8V~3lLG**"
    b"cZ1}DS8;3bCZiXcqYE7!P*Z!oQ+HP_6f;`iGOW$OZYG2W_kqU|Z4jprLUBZ#N{|op3suFNnWLY!tOQ)bsNybzQ?GwVTEzw7R@HOw"
    b"2@hbY)XH?>O;^j%(f;EDCHeqe#P{ZV?Da)<63$QDTQ19j+{zwW!_pZ`gk(m7O<vvL+p`<<!jN)kN+nG9kuS&jH>*woqN`ZqJL{iz"
    b"BpYn*{h3|erTg`!R0mGn4nzeu)~Ec@{ropyX#twmoJy70+-@Ba+K=Ayh%#lU7?O0UmR{@J*yMSsJfD_Q$#jLGNM?$zxsHw^{-z?z"
    b"gN(em7X-xNe%jpluK7AAz4MWz7G0%Yb;HTg=R*Q)o#Y-}8}axx%GNwG5jj2nfJ^=77iB(V<Rhr#nc;iMrd}X+zo<|fc2`yBqegC*"
    b"_mNhKYCsc)O}XJ|0Vq>vPn7<IZLYXw;j2AW-$ywXGG{i3LN5Q%6AZ&o@`Le_m=D;>m^72^V_#Wj78#qT{e}oVS;8Fc;y1BE3^;Y`"
    b"_bW1YRw00Nh-A-~ObQUU_6(X1WViG5c__s|yFcm{c+7#n?;|4uG(w|o*bk0zjx6>xo0-qqjb<C<32ix}<Asa#h`GbrX;6FmKZ&J$"
    b"QwDSgNrN`s5QW+Mxfq6ro-mHtO$ThY+5p{ebE{I#|EtZCYnUixtO5GX;STs?ts?xT8<PZgt}^F3R{)Mf1pCM(if`16*mI9lP))xc"
    b"c78m8`9^1skPK$}U|C!EL#P>2wu+=`U?UE3<$!UElfnyA9Y0(1-)nCIKq-0SN$1b7c-xm<h2cfWFCRI8`-0FK4tpyjCK>NEB!G@Y"
    b"vDZ4w>J_H~cB&>D(A;0cvp;hG1<Cghp1PW%=(%`5o4rjpFZ_#LYh_t>qUe}4he0Ul40;#f<(u2(aJTO6JpyHd#uC1=U%UeZ`AbFD"
    b"a$;)<O?CJXg?o~%ryj1&^T8(ji6g>pOe(}r1JfYQW%+$ygNvae)hDfXT_#m{-JNU}5vhAF0Yg(i7WEfgNg6<gErel*9YKO*p^~R7"
    b"M0GGiHxSto*aE;MTT>9pGVSN^tkqQ!ZCHbvqr1&?kl@+`(|Qo=NlK=|#}EAy#tzl!dU`sa2tPjYC-(G6KdfbN+5OPS=AOjcM99{|"
    b"_8m^10021DFj6{flfLa%NNEQsSoQPSWwrtGQ<wLJA`X9R(4s-hNqjcX1mA0B6=`>GyBkWkY+S+ser)9!X$nqg!4$2!PX7s|de1RH"
    b"MrkkqG?#~A%|&gi`474XJp#}wTYK#KYQWFP5ja4lEV;%sc0L}iL0>*@fD0>j9kfp;z@AHlW1taut+pf_cwchL(H*MFC<b*W=M$GJ"
    b"5~R%AMjIKsdc$Vq>TX9!RbclRv4A&a32Z|=O<p3F)+(P5#HU#qhWTh1Rja+<jMAzIk*NpJxwj8g_&#3CKBx;LQhejC43Njir0I^i"
    b"xtD*s4AxZ27MKM!0Xi&lXttJhk1S`m<%$kHc7p#4_mT_7PeTvY(PuH4JfpMeckg3|!5)k>Gsi$HYvk0|1!~-BdDrGmB>s=^4Mz1o"
    b"_F%#TZ0<^{Hd%7Z##m80B4^Mmb-P*Vt2Hr<?iYfGe((MOz6WT1=(>Rx`JME=G67bw_Vfe-w=T-Pj>Qn<!|Jl@I9v4@J$zE~9z-30"
    b"G220=mQAKdgpR++mMJmQvBT4)V`QCEbbU-AbP0Jyzyx9%(cAP!WoN!>777<)VQIy^uLYqX;A)jLX;D(|=ERUP(Jjh@j26nlc08Uq"
    b"fu0KT#r^hySh6zuDMe*Li)cKHK1{_D4ukb+ix1Cs+M<!&cPOXbu0Fs^UHmvMUiUQbYTj(SPLiT+@!D;-6TeEIYP#VqPk9zvyW6VL"
    b"UO*Sg%+QmH4=DG(-#)5|A2aDSnA>eQY3fP{RIJ<zu^##V9M5%APHvQ+1ndO(Rt-6Aj+1|yV&XCU9=Q60>q}#47!3#>vte}^T7B@e"
    b"AN;DN@y3r2w!`Kcs?d^aM%0LRQdPQzE8O2PZo`-RP5OQC2hS!CouT9feA4Q-l`an%p3ai|uzsB+t-QonxGVt15-D!%WebsG&!(s5"
    b"B31?1l-8I2kB#G1(o$2J<wXP?!!#8+eI*1;Tp%Ts?dWF)IIcD+6>e-#fwEBEPeL=(Jvv3a^Ga)!aX#7JEzI*lGOqiD=sQ9|9h#>!"
    b"9}HtvShEfBCPnQ|Y+_DPWS$s|HE5Au@SwK}*cCUTxg@N2riRbSfb_<*Ffwb(W`)1ds76LJ{^OfztI>msQ?nO8n;q39@ZzJSM=9ca"
    b"B4m6nVNro+YebLR&Z$_tN45soXAeB;W-ivxsWn({Iacb6q=S@1QGl`%1dV_o)BKjeCq|srMZHf^ai7nS4lp%>V?i;>@Xnh?*ul?f"
    b"cL^23mtDCWhd97e-ylhVUhh#~$B_<FuhP)m`<G*duVv=2HKDf*uaJ4Z3w;|__Xi|_$uIdPe%R*L6yJZ%1Q6kP%vxV`MrU|hR#tR#"
    b"5Sj}x;5}QTK<CccTTXXC&H;_03Mt$+M3%+ZW97yT(WtcO>=iCgZdmJnyaztO0xX5j*`%;obnWkThi7D&kf&CG%fmpHuVxnB&Jt~x"
    b";nmXw*>{gu`i3dqaT^RETr@&el8KdkUZ>N?HhxwD%4(|KY0-*syDHrh?!oMh4+a@*EX7g$#7PD<b8bf><Od)nwlry#Wn^ghp*Qed"
    b"kEQH4?jo*Mz`VU|$xR|wkXwdh`ho!#=K|p7u+*c1+=YSm!S(fxk-zxYkoc#p)janF0Q`{P?hnksPTRQX1ryY%@GZJiRy)5TtumHN"
    b"?sEs&XvBiHLr`Vpm|gvJpDF!n;03f~Gg_Tm0!3R7xXzxi3cRN-i-SWnrlEx@RZ{#&`EINW%Nc|U{VvIFORNI3hioIkoz7tU+@^IR"
    b"-+E-hhC9JH?)|G28Y0}`PI17bgJKD;MQ3d+y$yJnd{i#!*kZB)QdVy4gIB2(mG(IxjZY~?&!f~K-J{$rH3>pm=^q~$%)euQX3B~?"
    b"$8YxQlj}5>km^A9WF)otAu7FU6_#hP<MFrnaE4fF3jqiZ@@!xfeSn1!T>iIWZi%ZG?cylj46OL#s|8gTrcXO7D^xn4a&<Vl`=Db)"
    b"1-4>E1}Hu+y)bfIBaN7-wljaF;@|YNVl9p0p#W8P!QSTj&?rsqZ;Gu*g4d^=3Bhb%H^d4!DZq;pP<cdjxK-^)m5o*xp9_DsK3Q^*"
    b"7rwCKOJbC(ito#XaJk-N*&ZrEeeI_Yod%m{xx=1dy?`9Es4p2`Kc6LS=jZ5g%KuY684q9eSbaTOBj>x6kCsx3cjA<DVE7saE9U9}"
    b"Y56ydBK3xxBvyImxm>)nowc~Ce8|q07e>t;IlXDVMqPRD1UonUw}VO|L(cuF?K?7#O*DRH3u@C4z+vU&_Xw-ZwPNF}M}t^rPE2X9"
    b"{af+*Fua7?)YC3A{(%f*DRh0_z?&Xnp7e!-)XYw0>lc9IYdkD9<DO~e(M=%HTt0G`JvzoIgvM#a;ih4fm$c&osq#eaA(Uy@OH^%j"
    b"8`{LOcGM8kNRao7Qg1MVI$}=|X$aPgTnXo(;X8(WA?*)eqw<}z8k<RWYDWaD&FdOf^|$U=n!x+X{&TEI?JIU|V6A+ro+?@#`WT?B"
    b"#uN1~eTX7I;k`iGQ|6&>b=#PEel9UKP>|g(WExmtq{PquS&hB4<Wl$f3%Wgt)&HJ&BCz-;`G2dJ0hYb1<pDTWVSBR@MaL`04+ce#"
    b"(3%>c+hk4Q2ShOt)54n-akSKFyb$gbE?gfP`@X2sZFrD97C~kPrrTQna!eE#RgFxSfpY#arMsDDt<J-ga<!;QgOa_b<FIMiUR#T$"
    b"uewh}Z&4Vb?^8fxw0DgaYH4t}G`@M)@-JXqQJ31joKG9feesD7Jsu+Js?ZNUN}AhRaS9Y?0!Ljzg})4(9h>8qAvW}46a-+pe(=0<"
    b"^jshIrV;igg&-Ac<Usp)f7{3#)n43eod(4Ic{i$2Vq&qYB(%ES@#{wHQ+5`*6c~^BhjW>=uOtQ0c`v_q!V6s4DA!_bt%$YJpv({Z"
    b"eWQ!h{L=jn{Hp>nGoyT|bvQViTO#IKBeC*>wDRXK1UNbJs_WTFznx25TCrAIz8RVUBkpw{#iPl^V9natlmc*Yq#&4G>C9ei&iJR4"
    b"F_4hNIl-nc+ol}D$}N`%Y_p2k2{+@>Q`*{n!MD+uR~nIw0Z1nN0E^nR8d-DN(^#9CJO)?pv3Ihmlu%gOQo^CtNip}1z~zE{yUvq{"
    b"J+)SfrcT$D9dGsh$bh!|9n>-eGa;VKbG_Kcgtu#^WE9Okug=bA4l9$ZC#_DfS=(QvS#<d-KT!iWHDZ!E+$-(V-sa59gtwt4=d7kS"
    b"i08AC4MZ~sx`|UWQ(sem;}2L5jT@&|J#*H=(pmvJ7&^47T3Z*JV@Rg4Q4wo&<PXuU+5Pon!>$<ZJpCYb!HeO0m-(W2mE8VNU!)L+"
    b"8T5w_z#D)5$v?NE_AqN2&OjQB=Xc|uH62=6GRm2Slye9>&g7i4m`5H`$+<kTfnun=bz@Ni&8pl_KSL$BX^WByLo%s-FeTBHUWfo)"
    b"-?dfk{t|bxaEjA_kzcE#0XsV60|y{dGSZ!D(rwT<3Cr%P6u0|r>Hsv}fD$nqW#Vr-NaBdE7<PA`?;Y`H6j9+3;OjZiucC}G1JG%a"
    b"bL@tF0QK{mfW4z)umLCe3XpI_Df(P&oU=J8MYi4NTHjF_ox~~f2bbe4)%qI2XzXBR-AZri;saK~>=$&*h%PS6zt~+fA(TULD~YI<"
    b"n!-43qLbp=icwSoRt@MYhCObrj`Q+SkdL!p=FNTX8V|-X`V?k>A;*5?chZXQ0Q=B<p|2)%Zp{!}vYsRR$_k8JW}E&;%sUJ_LF7`z"
    b"c6`sFPDWsoU^JpsChO7m=1&*vKdH$8Tyb3BdNYf?FR{`JC+*t8Q+s78xMrO#zv39HdF}+8jQ0cMON1XQ$T-0qB$_ej9i0ak9fA!o"
    b"2o30F8LeDXxLrh8@a!2_wfiC|qMRFg0>rNp!xSF)ZEG5{Zju}Ie86?*Nww<E&DmvWSxo5}wBqny%bY&mGykXAMoWM6>8rdEnAD9L"
    b"W7r*j)qp;#6u>kE;gNp5tB^1$t-kIml3&0u0nt6qI`2c{+H<~>c$kV0nT0yD0uQl$Q`I`-g0XI0DQ?@)g%br80RSVKV=)3#Q<$51"
    b"GXxRrh;U6yRw&N<6tCAZPP)xPEWI}u-9v;n3F49u_BgZRUciW{u!T1PKazbdKz4L87H!ztIxDvp4W?7wF`vr*t+VhEFH$sm&OJ7z"
    b"p%Aezkf=J9)5pd5xji4|vdOTrdTs%52BG*RFDU`W!rUX9su}nVhsRNqw*7>t9mGQa@6~^-QhT3X+$R1SI#OTu`^FIo*T#>`Gn-qJ"
    b"*|d%#ca(}+<PtX3%q=@K^1Ql&5DUS{zfNQlAUSExaf0VYZtuvViXtk=$xnjNL&S}!c9Qc&!8HeIIeoP0C_#?sz%F<&XX%>Sj#CF6"
    b"OkmO9*?Cyd2=N#P1dpY?SlqCRD+xtN!wW?PNk}dI@$js>3vH?zMQ|1{T!s**Nth55DkfduAMR}Te7m+0w^1Dj(DplTSLoVTIiSxO"
    b"cPd3b{4Tb$ckFXBO`2DmAafLh0?w>qaTUGE;+^TV4q9dXnw=FWU1wz-UKTLvm8s-qV^SXsL?h{|kWZey{4D~^O{DlRfr36qz3@)f"
    b"#VzH-RUHV0i6_obaZn6tV5~nq4}8RK<|*tOmOnRF!pi?(<|OcG|8_?7?8l7;$q$#$fKT2QS`>JDysyW-u8q_T5dWxA*ra^G@y*9r"
    b"&KF7l=5Vh%n=(n<gyFgEvm~!xi}hZYqvn@u(F9w%ufUueHxH-s&B~z3UU$nY390bkLo^hJ*9hej&NDwjy<kGavytcCt2a4V0y1Lr"
    b"btjJpT_TY*r-l3ba_4I>Bw(SSs!OBky0@Q2<=kqtre@5F9$kU}acNqZ!|PmfR#TjnDJ#c#;3rS_$if-I308LD`=~Z_#I;?eEe#lF"
    b"zt$J=yi>jpXzQ9qMzJJM#MWH`kpkcDpgX~LM3+!vFoj$<K!DPE`<7z-cntTEU(g<K9rcgj$%|iP$L2E<w(QgzRiixFsDR;~QwKRj"
    b"S(2w^L6^|jz|1oxeR_Jpq~BcYpOnzq##ntoDsg1p7{Zt&Om_o%{xVfIj`KDl5#?^2A1@XO=Y7Ny>rxXhQBHAeox6W!>rRt#q68rd"
    b"3p(AX#Uh0fbR*G)1?2de3nOF5Ku+JE!V9a2*MM~=i;%g)ks|>`__pi~aF1VNTpfKanyG5%D*vZP-SI<xYZ!A2KmM=Dpfi2O|D`;M"
    b"1SmA7Y|q;LV~CS`O`xB4z^DoOPKZw)2)LP3XLT4@U|fr9b(`B%0-b3<stxn~F(O9N^jRZeOA4A7L-WV{f32Nw{w}8%^&`0dik(yx"
    b"IlsLQXL|DM(yo1tK4}&34F!?|qb#GsIfU0*Dw2O|w(cD(tB?8;ehIB1(?r(7X~;P4SclMkg>O!Jwa%R>eHX3o3!|emZF-%Z(D<Is"
    b"<&g3*g@d|=lUopGIm=EK(75;`mYC&+8=Y)8!UH{gF6RidsDte(CAS7e9F!Mr?j#uhvZ6%-Jg)WDxPOZ()RvsJ3QjM1n+qN(1ZsvE"
    b"(UyLR;wb}Ko7dz8%e&&m?Ws_p;ffp%IyK5{%%i2*Hntp-l~yw<P^ae;HwRp*F>x)j?6~3Jq>fn;c;Hijfsherq5d5CQH0ZrP;CVg"
    b"mwH)b0!u&)F6bFjGRFmQ@N0K{qvpJZ<$W+G1<-GagMhrrvMsxt*T7lz(Yk*9i|xZSRb_b`s!;9rzFU?d^mujrmS%{%?gMPdwN?D*"
    b"jLvR1FPtbWgC&Z6T;~Laxq9?!LkNGqn-eJ=fP!_EEJ(4mN7RMQuKbEy!T(XS-HHdc!97am8K`UXwZBC1+;`2l<`iN^!qB{x3OBY;"
    b"C?{B!eIr5`Ke#gjp8fgtUF)*die_GH?yVLDW~N2n``jM5Nj+*iVuJM^+o`x;cfkd3Gj2I@o~{1+;*0gYIt$}`?rrkk6L4*_=#G1~"
    b">;>MFdoBU;+45L{E#aZa;?ZHc<lE!^bLT0F&I$PL21r}hY4dA6l=IbrJc<SJZai5My%+{`a7~yp-oEzwX3uo_lm&7k_cy6ava<pX"
    b"E9(_c7MG+!7QOzg$MG9bi$oD7)#k@9mklzX*Aq&P_8-6Q^$sH~5fTdM0gC3_x^YZI0mr@IN0qemqD;)TqGo^c+3Wr?u~FhEXa(^X"
    b"lt7GGW0!KBaU;|(^>bx^zp}t@!ogS_Or1lAuKOz}A0KvA8N4U+2+IJ7egN<8G0fZ!=Pa^o`vp?p!a?>F9lwhC?{v2}yT}@;2CA6n"
    b"Yj9pM1d_jP1&fFrmIJ<R8j7c70UO~MB>98w0LJ9#Z8G{;rLD3ppcqYzbX1t|n@=^2L|qaBQlc#qv;oJiamxZ|N{14%WZs`G6dI`l"
    b"?-43I8X0>kDH`e>Ip2+0=9u(e@mo+fXW~}G*LW_k=f{v(7T5KdD9poioPd!MAJly@(H)3dp~p{kszu|?r<Hf81H4(i2&Zm54S5Kx"
    b"$zx@ks)uWlj7YQ1F3WfQ57j05Wy6PJJd5C2BEW)foJY@nO`n>BgV$UEQj%D3qqk44pO?IASYlx0b-5L}_^=TshkmQsK$qpI`}1*("
    b"+zMZs;@!1`S|>!bVhy@eTRh-Ng+SF_Oga~;+gCzI0V!s^w*nQbqb7IbR|NU=UCyI97=Gq2Oc{Z(oOs@Cu7kTV>burmvzQ-=me6GI"
    b"#ms>8v_@^deZ`z{^*9B{31Jrthvd-2L!a(rMYUIcqmvgh0c~G5b>f`G7@O=hq#b3HL!x%6UvookLaQ?MZhv5Tw-CtCvA^Lp0Bgkc"
    b"94VZ!A`<%6Lxm(he}5Zsdfr!?{eV5I;`g?zWDN~hXbj3uKR~gu=RjM#0)Q2<$7)U4aZnORF4gFiIh)TsMGD&ck89j$HCc=g@!$z8"
    b"dQ^dP5XBF{z$bXj;3Mz>PKp+tF9q&>R`~V?va`WcbAv1^Kn8+I>K7t?khc8jHdLnz!qpSB$5u6rXjWa^<7Ppj;a@QWmqX$2I)4T+"
    b"GkAEsKvE3|m5Ga}EaS~&K+)9QG>VJ8oeEzmde$&m1eUma)UWpylNPm@(_}d&=W;iuE-<v7Lmwo!Pq;KJllAAT2ab1rm|IJ^l~Rt6"
    b">h3xvGdhFyA3M%>B?HmU(5g-MJ3bDj;LDu!)q+9$3`fMz3~gw_@m`cIhrz%7+#l9?I^Abj0Vj?B&fWYcKm1y*G|FYe?@Z%ud9FAc"
    b"bB%BfthtQY8a!<Oy1+zd4<iA{@OCCUudXof+)YXD$(C>4Z}A6IQ<R%Rc9>y+#RonY@X1aKsAj)Md95uTAVLA}1P6AGx4a|0_Pdq~"
    b"oVQ$#2g`l4g?wL(*(AwMTsX!E<5|?VcALGwc6Ev=!Iu3Ip2u0@F7;J}Kr}U29Q~6P$#+-E2%QaQ?=LwfQqsC)=c{kvKBm@yeVZ)<"
    b"KAmDlyQDxk)|8X41j`qqr#2GzK%Q-dsI$F)MpfSEB>j>Xe{TGV1|vYH;<GPw{0~6<#vY+g4$%*+{LIyVnH!kc6`7Feu-5B=@FoWo"
    b"UKO3!z~@ZpKY>}GBiv#l|2tM%CdPm=hKclXFjVO-*>D2%$`cQ3ge_53gpex*C^v%yEzHB{1C2Gi6W3Nq;VQCaXa`OX0dJ^@jnLVb"
    b"o}FePDHH7<GlAm+iO`6_%mM4bLfQ(ME9^}q7v4nhw4#O-Ok5}`3BBqmX&oGQOnd_nBU_jYUq_7815F?M@lp~y5bYhAJuODt2r}1x"
    b"->EN|-QtKx`=hE883Xe1mLh`4VSxGbdy0{18s@cXSvgInDrF+)=7dqCFFoCJwoGukHhuROph){!Lf4cQ4uY!6Sn=)ML+_C{sV;4q"
    b"ZUCZbGPY2aP&ht6<&5{+K>k<~T*|8XOWmDmA%~h@6PS-Vos#Pw9|mPFe*0>i7k_3pVm$m$$5j?Ckg!YV<Kp)HHa9pj{rg90Lw+ZP"
    b"UXf{nok1&GrP0|qzlg9Og%oIMYSMR-A|EO<@2xF`J}QI8wN65fksREMse#I2E1?Srd`J^biZ|`Ib&6B>d_cx4a~sf|gE}RN!^g#f"
    b"ID?E*(+bp%h+Pe-<;WC}fqUz)r_c^KqIxwh+_Vkn=uW&G@!fC8eeK$Vdqj>M!_8Ndam$Yry%+lanV>cR{F0-^frZ+~CF)+pFvi3+"
    b"Nfvs$XRWBHx=pB2vH-^$OHF5W3dJb6N`?Z2{uvUb6ygn&j^`41=9MTRc1bzGrkSFIVXMrfZSlvV0Ab^5a$gS|)g6#}43;MgZ~}^K"
    b"CzzPBkmW0oyL07Y=Od6^^C#^BXIfle?&{7*EHG><Ek?l?rRSUvE(wIUL0k*~2UbL@g{wLnb6n=bxOOm2DlXMF;T*z}KqS}rIH#(4"
    b"tYO$jfyim_x>h3SZ-H^0XQYxukxNcCyr9IDb1}(ihyb6<kK{e08P8Bl=mhS1mgU&Mvk=!ps+3C0u_V}haF0Un+fO>L52UkoQr9-*"
    b")i=`W#etvJ>2ADMfUFSaKMV99DUGW!sC1Nq>;z7YTTZ`$b2ox|Me)ydY?J;aqJO<E57Z_k4Xn&RU8tJr&R!6!IFgjsg797u$0PM>"
    b"-1#(@c(aXdoBVd?Jzy^y9#^bu=L4m`n?-B@m8Jq(S0upMDt4GJ-ZXDNWcUZ>jFNN1ZNzHduG3<>ZA@7|EwaXs?)45Ivm7h!8v=&x"
    b"8QE?7emv#>_$p3?h7af&o{2Bg;0`!`p)FH!4ZcHNGZ*p=o><~fwZ+BYv+;f(V_XhXe3Qs7;r@K{$HoMr#5$81{4*<YshO%$lmNuA"
    b"V1Eaxk=vIJQ?R|jlK{ju<WGTuc?kI;0I|tauAu&nAezL~5)t)#%{J2F_rjD7dX$6twOGU7&VVM0crO9CXO{Vn+qgXm^kFIG6*~oh"
    b">7DORN}v8J`1U|!KDy>e!EryLHa*XT-p-2B{oy37Xd)ybp{+b^77YoV9oBEsrCQ}O@jF1>A}V@93L^7=1K(?(s19hC@o!o)ak{}r"
    b"A+uN{82JQRfHyNw?W+e?lQYlx-7lz}TzX2R^ITVaf%F?xJJE;d5jhptY-A}_N{#D`^YIiynTe?xMvg>nJ1AJkw2V)m7_#t3o(`<a"
    b"XdE={17^yTA{VeH%Mj=<6w|q?1K4;+Y+x!Q?$5Ap9^e3-g$76D5nkY7${laymY;RkaADSLS!)ESA0)ZXMmA_c2&&e;kRh9xvzSl5"
    b"l^vpgC4g?n`Wbhzs`p*ZTuZ#B@qK%P4cL@vS=m)%=P*Q=)m2*<zJjQ|<SZCAw0vh$ki_?of6tnjo3l?<_RgiiZi)B=>m-l6|3!m#"
    b"_D7f}<4wB$W70ev_aM!N3i@0cyCVst0Z~d+vIXaAS*VO^VYtpcvPtm&b;oBMvLS8>NDUwA3l>A{?qPejX^L>X(8tbGzg@`swb&L&"
    b"qjG4`iz(dq-oO=ciD&WH<^F~<9cmy+kRDv!-uM|f4mU1(aDv&ql~Ox}bYEpoOj?b53!r2hvKR{7+Ka!{4nYu-!r#4^8o5jZ4ptkK"
    b")AeBd`M~#&&%G;X=^Z!4(0Xj?<^|a*Ac4Q4S?zOlt(+7?e~<8**W|%05itw@e6!~SXyVAh+bW7YkYBS>@7*YQUu;Lh>W}Tjga=+$"
    b"uOZpPhfNfOT&qb^Lw+vUU0#1)SwG;G$u`*c`0`2zTJCRDL`es2NF?pA5KX7@Z^_G)-oPN6hrA_>;LEG@bo6vR29Fa|j%{y1)A$U#"
    b"X??hdxW(V7UIy(N$12^rD;Bgw&Lyq*ra<dd?@8AH(Y0eQl}YBdnVMG>j=~DaoA;8;H4ryeCImK>uRi1rldj=k$yq*1RNIdw_7d0x"
    b"d?u~vuk+ibLRWq*fyY09T~=5@CHBhSR_JE&>fQVr$>s%g-ce{u$OgMc`}=oF=^Wt!UU+yoXD;%NwuPd>c@rpE-d=JreAE-q%#SY%"
    b"Jb+4ka=E^WqNU#g*K|v+a!E>7zB*mjD@sV823p_3){JUkzee<e8DYZ{be|u(blZVoTIAZ>ZZbQ`q5GyTEdj=I)!O&R=R7W{vs4JI"
    b"X+3Td9?G%E6k~^~2OH%x;I1%l(t2^r^l#oFeCTm^IA+|&8c3})4&Izjc}D(l;C?`9u09kh^Yj$$&IDEVbDM6Z_9tym-Q$TVs6vX8"
    b"eS;e>Fio=9jmOam)Y9K{Q8nvz8CpB43}pL2;jA(qBS$xnDctD(-58KtxY%<t+<QZlXHLwOfui>Wqs3li7jWt16~OK0{VDMr>rY2@"
    b"d8GA?r#X;Ps#lA&UVPr@4y-D8_I^g_qD(O$cMmq=$aFO-(Z99gLo&^bXCudOpCRqcI(brQizHUI&il&aI(oYFv#1G<oezKtXl;8q"
    b"5q8P%u=_~jYWsGCUou@)-Q1il#qSWeO>36Uz-x-<U}EjS%}AQh25HJd(Q|)5>M6AV7EE<TTDhwJ$!8v-r7re9l>?P)s;ku7k{Hk!"
    b"5xs>}G)ruP1RPj5=)d9HU{QIpUaNX67^IRG&gSmT(g`>ss}})dgM)|%HLH7Lh3pCj{RY0eRF|ODh_E@2HfcWy9~T(p>PIDj(f8*d"
    b"*v+vKzUJX!L&VwIc`od!Y7IVRy<5#|hB~B*)pJqZ7K<IfmjAFQu?YHX$00KSO{{Xz98n?8Tk|i}<63OJJutb0D?9kC*KI!o-Ht1e"
    b"=B$s2_U2h$BO7y|J-|+gcwyGQdknEp%O0yvEZEEnG4hulAiv$1VrC(s4NXFotS>a7b6&HDT{_xQl%;0huQozk4zd=<v*@(+?(MsM"
    b"&98e=i2&(%H*y?cxOXBTAniX?=-h#<YOG`HjB>s%r^!)cT^s1K?&CZH7DyIapqX3@4aT<(1NbHy7<%>K7L}MlO$S2G@=>hX<v{{z"
    b"X~dRbGmTiNQKp-*Xq_}U`d`h{<}nT84)%EKHM`A8a7tm*s;Ndwh4>doYovxiho8hss-I$J9A7lC2+iNay^x%|oG8K3lj;xYlBk5-"
    b"D<9E(CmYNtW;TAhk8bBX2gf)o|9+;n_vZB<o2Nn<?&c@&*dT-+R_b_{(=P+~wgy;qfK%Limv>JGgrqc;O*iMHy<P~J1wW^%ZVC#z"
    b"b01Stc)J}r3%(Qzy{31W%8%(qB2Eh|SH7q_42iX+l&Y>6n^C(8&B`g_&=5&1y(IFiO?w;WBtVY7LBK~0%=pM3!r=>BheQlk1kK@2"
    b"HSR2dB+Ao8iU&>Rms4}2f@M~->FTE@`=v}z?46yoa@MQpqe^QOLFoBR>{<?@)<m%WZTs84Vg<bzkfWEVd|^FhBn}z@PKbWlW-`k|"
    b"^g@r_Nr4^jJu{Otog|g`tK1!KhKnHfr(!y~JXK1=dvD2V1Lr~X@Vl%rYS8?P>>|-MJqVb`e|ikS54m%U<a5d8oRnuy72z&)R2wGD"
    b"Q5yJAY-ZO%5HZ9-)tNP$q+iK2>SG;s^D-_zKVca>vr%~aL@3*bcp}ijd8y3c<r$@BWjnLsxZuc=&IEEjoz@kTTT`O{KU+q)4`n)D"
    b"epb0@O+v-UjH@t3PU*<IeYLe4d)Yt)9S&*OZO2!K8tqrRC;`24V?IAFQ~Ug3mFuFAgUa!)$wegru1*}sgi_o+(>BC)n3nYGEONz@"
    b"yZ|2EGjLGDu18sbQr#S2*1eRXBTnA#e5)b5GI1;nHNR(eq)9RF;_->i&`K^ZLl*;O`GzPVkXzGRVF-`pS$B`*`+v}jwFnWD@U%MS"
    b"CGT>w(>T3!MUX<+mlR2v3x2T4kb_N1X!#jqd#O`ikD*}@OEOdqApbLEPBeH4e-7N`e%I^eYuQ}M=BK3+mt~wq4E&ey#TJgcVZ)ND"
    b"`gMoa5=&c=WVcz8E#F^3<HX3ob1jpJ3Z)^pRQl_v0}!kYs-#j&Su=#$lJ#olzlxY;Fnv!-u9I+IiIv#!!ID|F$KT~7%pps0lQS{^"
    b"Qo3&^4L`+2>H-D~2)TA@8-Dk;pWYb@aRs42Q^VymTwfdQa54Sf1*6?Y9G7^W#yS&tYbK%9kKqLTTgxti6!MWm>gpyVtMk_m_1GTC"
    b"kM#0zzqJ<0;nWAbFZqvXh^32Kr>W)L=B&Iz|BjQcNi#Vfgj8142Wy9^wQ!?-yW^&N@qGbT4?rvIK4k^c{vDIsR@7Oh&YGTw1SMN>"
    b"DwvQllx(c*NqI#sIc>B*<gf-;C?Hbk2j=<q$P9{Ix^inZ48q>a{iI3nc8W5ws)#gf4wHwrWHLIqMg0EAG_+ZBRMgmSFsQw0&!IuP"
    b"Faw$NTKG(0!rlasKLL{;K6AO1TiPhTTmC1hclrk^Z8k4;xp`_z6+@#epbeo~AnJ6x;<upq7G2^%=%mXd3D`e9L7E*EZr9m%vL6kX"
    b"5)>;x(_j?AKt=_4$dO|Dh{qtT`^<O3QNC=xwN&+x70RpXp<3_X?nZW^3!R5Tk*A6-IVhFoh_`u6cxYNOY6EO7<~Bvlwn`sAw=WuV"
    b"b2I9y%=<Q<IQa94!MfM!E;hl?f3zW#J|{(t`q9Ox2ii4OL#mcbMvZbKI{ruXU>aD6lc~sGMONB!1x*ZDhcEjHyRrqrcQs<H(EKTi"
    b"pir&p+9t-MXp%j>g&+k(<!^hqxxIEmF!n4Qq^&~CIXv7MhQ8N=zsD12_ck53qXh{~jTjUi_kY?(j(F)yL^8lLr>!r{8!LZ?**t6}"
    b"_I}unmVTh_K1y{248Td_+I>1*EdL<ea&{p+tN>RZLm(v#J*ueq+|B-1Se-M1x;D8Sk@bLz1tO!4n&%m70`QD`;4%zx3y9f*IL=K-"
    b"Z+V#oGs5WBMwxk22bpvE;JVv2VqDFXz<TnSRxZ&fYl5!POz6)|UZQv-KN@XF_n1+Rm+`K=j>DfsLETg!3hRv91X-^@Wro^2Hyt$3"
    b"<=I)kdRC#8nUEli`RIV2ub?^uqAq@1s{C0WGbNKyB&Lf18AhGcx4AxDTktPLfaDo7qeVlf1rRaOQVw)@@~n`@vs3OXEyPJ}Og07w"
    b"aiQ^SlPXv5!^ZG(a&-DN`!&sU)dy<K<^vJfb4t-N*eTTUcgTsK!4WfL8O6GG_Y$44ml~sbiXc#qPyCf*;Otuphx0%~aUf-dMJ`%J"
    b"$F(>WwC}KAd(e_4cg}J00CR6f6l#)*{&Wu>_Vr0eNz(d5{ao7aLonoIEoG@|%CE<D8??>{en2Fe%}sqfKMCXcdX&F<x4$TeeRf9c"
    b"Fif{QX@a_-B$<#x{FAM&wTeh}s<}_2eg58LpZ-Gh%%qjjz9#eUN7``6V8Y-|d9UG~vF`HO^7Kqwi-H@nL*IqvQ!O8GocjQ=2Fx{("
    b"$N|$EEToCtTf!ItpV-VBpAFp^QzT_}l9`g8^4|y6qnzK#95MdVVOH@Z^t-lIP|U(IzR^o{B4y9LHBSH^gUoyFEhQJ0<*|=Yd!&U#"
    b"EeKjcl0_t&KlWjIr6bfwib=opJ4IBrg<SSqiG82cr79q?CRlI)rQKEI{u0xW+x|G|NfcV~g_?xR@J;aqX5?`n0#)_8gE2^N-7y+H"
    b"VC2bTaYY%Ceylk$9G47qgq1R5^3Zdpx4XN2>U7(Y8!OF!)nO9IF;?!(FBfzc3>A2rLmQK6T6yV_VdHtCSt7d4NQ~3VkJqRXeAjIn"
    b"pF~x$wbY`&B(4oQCa%2%WqVd8)*rFV=R&DL#+oXIp4qN_?t$E)PaOH15&x|Aym3jF6qjDtp_kbpNT9eS=#}Vw&KE2NM<^$&YsjWl"
    b"vJW#xDnKa=vQ;ok&!LuTa$(2En#%T{sk6mB&~wtGe!wfGSFLr~k&(#>ZhhX#m2ZjW?rt9MhYK=gF8vg&&Qg6Lx&BO?Y?0^r*>{&L"
    b"1@Rg29zc~pZ3!uN`QS0pw#AUB&n|EvvF0b&8V|R;RD;o~)@Hsw?M$aG(?0|thc2KGsH>`ZQ1Ek&JQl`Lbj|_(7$4JI>)?GG>pH!k"
    b"pQ>Jkkq#u|4rhX()+;!m9McjH*oRU*e`viYNwR{kmwi?6AoK;AcOy}V$O@@Q@mo{OGj1B{I^cyfHnan_yJGupKwLmKPFH(b=L}lO"
    b";Mt^r_sz^6TqJ;p_;Slul)A92(;;>EUt;26$Flso>3x)I)#$mL1B-dV#?ajR_SnK{u`t}l0pl86uNNNyPB9v9if2&H;td~oF>|`g"
    b"^BeU(e&xX|2+5Ix_*+KHNGHkz&hruFlSYC)EA{oZMA5dBSJ*k}d}h?@>;1GC$qY7k7b;l01mP|5nGlBGa0*P55!IHZzGY`;84owF"
    b"bENLhRmC5QNaYwayq98o0=4w(UlE#9SG2{8htJk|4ZB<pfPNC+*nU%7taXHq9;`51ifWN+OdUUHkf=xPO*ChQ`dHBh`#^k70VHPZ"
    b"`Z7`D?GZzsF+=63uRg}-S=H{GktH91OJ763F#KqSmyRgQ+2(TrpIQbI4}I-ew~Ix*PAJST<~Lk4MjUz0o>f`>u`Y<@^(VOp$rHbk"
    b"b?il1-c$MK(K7~@aXPM@rKAa5YsrlV9|Q6}R6nD<BuD+E)W4MMv8ZyBhpqajV`nq=xk+lDPU@}&<A24x8q7Uu9FGJUy-MDsg>N{u"
    b"Z(1i)+7CE~B-Rh?%lZ%y+$Xyiv<UfPJe}&<=mr53eqUP-6LP~PF2msszT;CP7oEKC%?hbF-aaE!!m=gV{GYo*;+c_y)_|t)7_Ir("
    b"oVzhHHG;t{L@%8SnS7^el0u<z8BM%Y`}8}Zrr$!CmT(9{9N@`R>!K^$TWo>lr(+*8lwWU?Bd_kkujY7RrE}*2pUm189JN{!>P&i;"
    b"A+Pr8R0+nXz{^uYiJ(KF9b8=xYsz9Q5*131{AxWzs~A)WnAsI^cF5>RYfVR^B8K-1g$MLOXV{cWr}P!_?J*QA%mEb_T;9TTE<2W8"
    b")b3zNk~{LuwlWy(uT^BsZPjYG*O<|c7IL--FQA;X`qP^sAH3nuX+WX>z+qbp>@s5Lq1*SOGqEk(U}du(0-O@gt|!{T2%SVVDOufA"
    b"O*81r(2wx}Zql-4ZS>yyx9x$2%XrCgtaw%~A@}c;!d2@bx71fzfc;*%NwE-6g*pwK*HUd<`9P?m7AYc&&H4u1Vw?e`W!D8UwnLv="
    b"X<Q9UlAs?y#@0x&j>6dlw^6mZ^F&BCw}<zE?yyk3?oEp$UJM{!^w&|0+q2{KW^Il_F55E^_*Es8n14&h+kPd+X;2j4dXI7IG2RW1"
    b"fw}x56|oh%nkC)}WMPlJU>(5NvFP89OoNYL_fGtZ`N-@!U;Fvk+hQh5A^85q;^gq;9)2Jn<hKc_0I4S?f$@c$rGgdCh*|E3?^`qo"
    b"FtxF#j!6hT-krTeN>p49{ozXqZshM$iLu3h3Xfm*P0ZT3B8(sD`<v3b5()#(uXT}3-|&4s%G#~WM8XfQ%U+p$OJ&t_Z^RPpTP$Uu"
    b"s{K-OKYPBphOH%o1y&n~T16)wII5D6MA7tP&*y`&u^^PH+od6p4B36Ss;XJ+=)BE+sVHRp4xd8OH`lfd4!lh_)}2dT*-LAb`A^!$"
    b"mmx_1lqa3h*~z7PllucrJG@BvxF*jz*%mURlV&AG;O4ZX?t~<ma;}17-*<EIh|j`Ngv{pOX3_$NZR+32K%Ddde8a?qcVml}AM2&s"
    b"Ba_?>g#8j^G{h&XiXPKfvZ?K?U4X@U)~$wyx_|M@`$gQVwlGWaL|a`|RB$caTZmD=yV6UgV_E7k$u|6@{--cFOU@dJ3dxhBqm9^k"
    b"Y2)^stOWndCmJXG4cruh*UoJS(`0`LhY|zQuJ;RT$3D`OI>X;d%~dEvvnBOs`vArX0Q<?K84@il|9`jQ!Vz0EQ?mb!fW+YgZ|URP"
    b"wgPIn22xF40TT)=w6%imh^}v%$6wm|nq<0?gt3$)kLvjMK1%f8c)!2jePr*Q@^315$sc9u-*Uoe=;ZCGKGj<vS5U+F?{j7c9Ya02"
    b"<&>0Iow)Mil1`ME7HbAn2Uie+Scjj94p|Ln5HJ&dy;@bNa;k&zO~z>#HjGjxqer<=UljohJ+@vBQWUi!P!^LmK!jY9l}}GsH#C?k"
    b"*xy5RUC_VJxf^%dlYp}Y>IKHzWHnhkM&n*&;=KDPH`YUq8%3xxJ|2J_^`D?qJ;@zl5u=&o+ueLUB$=se04~7%2$?9ow$Nb(qV#}F"
    b"SX_(aw+rwkG^tvmGLT3D)5|c}H3Dj54pmVZ1d-Rax{c;q(_j3FXk7g9rB(xM+I|y<nM;VaOA<gSP-XNAY#tBZ@|F=&Tt-QbG06r-"
    b"3`IF+Rj&u_Up`OrJQa=ohBo8CJ+h@Qp;lEk;Fv~W%_#h%k4OR?p%(MBt|a7u#5u3JGF8pjW&@orlzxXrdTfiQQEhOH_!ZP)E+O*f"
    b"udheJ>^t6`y4PHwAaWUpSc8Y*XbtSC&pEQNTSjd-4dCCSX2Zf5YXJtw1bOy}0fDwqk>x&*NIg0uHpL0&H*7X*|6_~|OX8;(WclQz"
    b"z;1N4X7sNgSsIoPOq#kx>XzmjxXQX)Pbfg6YS&n@AhT7BOC6WgCP1JeKFw8el!u1#oCw%gbHmXIx#?D}-|P4P;_SFOciB4BAC?%g"
    b"m}GFDMGjJkyf4%a!Hl4*@+>xx?YPcVHBmc}u78g84nNXD540EvjCSks{|YuFGmSDw%pPo53v9~yrQ|Y!6lU#T(%&=CuSfo57<*xQ"
    b"vB@bSPY#GWw7T;s>lX*6C02eQ5Wx(5ylv*9Hz?#mEjIMF?W9S6$1phu1P6WYi7n1#g*`z9UXKO;Mb4hQY-_QSh&U5zO@&!gv)cw_"
    b";()i}SO&t8M$(=gm?=vog#so#;$-;t=nPqwg6V4-G*~`BappqvmRyT-JUE*pa3E{7$Ljv6hq?C_Z)m?*!T~8S=oH}Z8|_SC)WBdj"
    b"V<DDYsYLaO@3iBBd)y47E=v#4V((27W6^D;?rOUY(YxaP&;%)kckT<{Q5**OJf*-N*jHrTsV8?u>yvOmQ}~0P&<_U@;*2ky)tu|T"
    b"_JHu}FGD%}$9M<*5Hf}$f4Z<&!Xvlt|JQ=G8_0y0)JR2};d+GG_$EjWE|ATE@HbbURQ}j3Ed#i6f4>&gUpAd<lr^%+9?`v7@>}bq"
    b"(3x@2&U{^Y@jp|=@_vFr`U2GD@!e;uMo`3ZSj?_zMEy6t{M7vJyr&y;aS>qHgmdEIW-}GgK`mGa2hqt-9V^3*b4K|`Lbc>#0?b}H"
    b"t@N~S2sP{a?>f-Ia(X0`zO-YBZ91~$j7rR$bah)YN)Jvdm8r2^FpQhn2A6Tjv1<mf4$yC-#@RAG+Wp-Y>=zLlDsRHd#0a<KQQGQ~"
    b"vUdEqPTp$D<i0~vRiMIVc`f?hQ8wK?X!|C=KjXL}%xr;T%h^*&e_~weQaRp(y$@{7I?C>R<wPpB%I~Y#sB&?rs6AESv{3$PsB}k!"
    b"cmO#B&s9QMn^sECVVVFCAfQKlv8S$<T|Ga>XMYmQ^OiX>JHvHWrG*lZ(m$(M2{j^YBvbPd+Nu$Y?X_r&Ux-1;525&_T@i7ttx$4z"
    b"hKY$%VXopRI?Dn@$)VfKRQ05hi<-A|S-w^bc-#3EI(~KT{~Hjqh4Y$7nHW#X0(*&<SfCRv4Ak3@fy}d05hauVZoZKwEPvUrsuzO}"
    b"x`S5TXg6Km-lE}zZ_fM*BXaWwd-j473N)!bz0;V-qJz5v>4T6In*Hoj$k_U`2&R>mn<g*&`d;V3^sYrgpSybXbHFkhXG6sMC9}}Z"
    b"Js*3&CjcElwNY~jz_nfCz!F$4%VW(heUY;x+#Q)9pE*}U=y2z3YF`L5+F2^fGDoe?rOm%ZdV=884J&WtuIUX%CdrxJz&i$Flw5Y+"
    b"Yu9^Qpt^GIvv`zRH?rz|pZiUuAricP>BcAD@^=gl3n#ig1m8T75LxFYgMfwdjEkR;g&9pu_XIS6xEfRu8-g(uM?$MB>Z;Kl5<))O"
    b"jlJj=-vFZLXxgLEk#$D_h9agYu)B$_!kopRzpsjdHn5&%O*AG8Q$4=AD-}uZE(@)ZeGgRg8GJpEeik}Q96Cts3OZH0Ro^CvNu1*B"
    b"qN>gU@ta%pTZ4_896JcTlm!~*ELo-Y@8pvve@RPK!8RL<r^U%-qCOwG8$dB^#-ylCY%>C+OfMvu;Wt3o^7f1Ll!$6h+KPu&@ej56"
    b"qU=hzG2#Q!5S7IiVmDh~wNyLc)%mif=b}b5V%?>6;M&(a-_x{~vV>=cCnE=uoCtLVw=~<`Tw$<9R^H0t7-^K}q_*`wDDuH&#kN80"
    b"DakUAK86T@vdJ6m-AqfWA(k^4Qn&Y@QpngKc2kg&L@cDKh8X;a=3Ew69B@&2W*SG|#9<Zl6$5?U;sWD>EQ<<P-%+hT1LlJZ%bFF-"
    b"+qCp|QO|p7Sg7@<Z2MA|ZCJUr<SYl3hprk?@bxX~d|l+W`ytmIes}Tj&!7IEAF{${IOVem-=<ueWffhf)?-`+TQXC*R3=SIPSd!6"
    b"<u=##4ueV=rlhBQh1lpc(b?JZ?7kPzh1klJsywvF&!JC{J&%blE3aHs2aZE8<a7ma$Kzt}q6{e|EP~Z<U4z(^b|W%|!mU;T1lp5J"
    b"x$L?CNYV_k!C6pVXB(41_mx!DvPK_|_VH&7<t}eU>dLzi4;>3-$A=Vm4(DvBm;F~z6UIa)82zQLKc$j`RoOXm+3cc37TbLFLD2y?"
    b"UXDmz0P0dT6xBhgCV&6IL26|QcPHHypTWy;Xm!fpUS&=TAO`6(6_D;2(?ctoV09{#&2PgbEl8nt(WIrlukt!GjQ|;duqn>AOC>xx"
    b"FjgLNZa@k6ta1i*6=kcUKULjByN70mN`VZ^0f6VQreo{_<Z2K=tiPww!}_?bv$6aat{qV3vK<HSfRQ%e+^RAJ1RF_DV=>U4q*}fm"
    b"$bQMRvkxxk#`xsrj~*J5M-V251Er4ctl&1}#F1QLj;z08H70LxxXytru2OQfToQF27jx^>(ftid)*~iN?6t7dxD&hKZlT1TlJL;i"
    b"{*GK7FV)V*N>ws-p768b_pmx!f)?5JI*QTD{Ud9REPv9qbEtN0WIdaS>-)PZe_q0%V)Up~j_K7@V|$O#?NeLS;Zm1j=`zoz0~ZVI"
    b"V1o-lgnz^*yzls2=csD4$odg64UG|{AW02t@R5m$V)%9{<Bj-&x6|gZwo%fYwtul&lEO3>Gz6DXd2>iZ^kDc_<6f;5PvrZsb)=7@"
    b"H)DO}ex2Sl^=}RUa-^yb)AKfhwVTP}#|s9lrgzQVycjmWv;6G{SBCA^?1PFq#~5w6n|Du~WrLrBxeo6VG%t~zC|2#(MTKYw?u>0;"
    b"LT<lbLQ~S!SYG5olLX3zD>Ppm4SNN%Xq@Qb$5c`^qW`?w-sDjuV0kY&XK~eR{b0BEU?TfC&<qUt0QI@a_q;L!{di}n+{z=D&UlUz"
    b"Xps^Z;qu3W7jjq)6!6vRhWw_<ZO#0Hi`>d9F!5=-7FDqU-#c$%WN<}02_5E+oD@}h${957h&u?dPUPje{5@34z1-Nb(M9q1Sx#m2"
    b"6~27PBPds02%cdYoZVJyP%Tzn>gp{$D)xyoU0d>ku%Msz&RkMQg_fo?sy8Xo!W0ax*zxM*`+megCZ1cynEdW0T&4&Dmo_xBcKn^-"
    b"+Ok7@U3UV|G{&E;A=Lz+&boXZFw@<rl4Xgw`dRzQgWxJG->o4;4Ne9_n5YvrHLU6@l6OgJmW%yn$R5ln08TWKSYnYJBlNg<p`=G#"
    b"E3cXqg}^5uqzD5jPTq#XO-BuR1j*S3Zxx~tRzsA#O;x^sg`;EB^fy8m{v8k~dN|-q;(P`=31M3*w?XT@Q~dSxhtXi(!*L|qjyApT"
    b"l7n6<&;t?po>8p`Qfqum)zsc;jXeyOgA=v-aE2N(&UMy&k7yizTI2N(4L+nS-F#2GOQvF~QA0PmYJ?RI77qMY>*Ldv7A~rrC`Ylk"
    b"m<^}C228%EFQ?5hF4$S#J^V3!*E=GMo(=s2t%a+2UtJ|d>EWN=jAD2%VOPB}x+JCA9@Iy-zl2Y>TY)&{64cK}>gc3+Siw+H?cHr0"
    b"h7H}0oaka3(Ml#zW`QgB<ZjjEEt(toiaL5djeGlkR=7^N2Ez2ngmYoH^&5VZI`rZ{Nd7*w??8+et=()4edwXdK9{gqs~{Q75u6JW"
    b"J%kj0H9R_7L#uar=KrlwEl271z=C4Exi9`?P8O8^J$5QP^}BHTqEmCuN=-6XxVtaP-FnWIk;1h?aF5#HyMf~{ww_3wI35FQL8t#$"
    b"x5V@&RpUzwThS{l!g6%z_GO|)P%QQYHJJh20;eTZ;l8^*3DA(#e7X;HVjN1Ywd?cYH-ZcWt^kU|0!xt{if2mjhEPbx-T#nU`HHcF"
    b"9NHL19(l~X+E@)8_hSgUEPM(M)a-$QP7nhi;daJWL+NpDWK3k#DMI%BfF04ywJf=;7zeA)9+;KOd9)`hl^2_Wv^4X%5rXlUUa%qR"
    b"7k%li2salu@C9=LK0KhAuSg-|8>D`esoilv%Eq&jA3HSSl_gRsz-(|6!NC>Iw(Afv^)KXd0_KDE%?zx|-Qjxd%dJC;pk?M?9v?=P"
    b"MzobS>w#jxlbF9J9xla7`p6hT9Z43C{wEQ=Q*>ZkFoZdop6be9U-0z_)z0fDRQTqJnU89WCU#dp34~qL5gfc{!?Z4fvm4><^o-Ew"
    b"<p--jrMQ@uHEh3tsRj~pu7?{;cZY-OA~ZGl@vDeQBSvCVXvsz>tn3;9aUQFK3n;OUTZdkfHJKCOQM~_rcDPinW3I@0uiwC@L`{6u"
    b">m_L?-=mb|6o-;uw<8xK(N=A*IP`L0<1V)^6b!MCrmTDnL?IFmmmQP+f+x=PT*AQdK|Qkf56|N?7&vrh&2$H~jE3M(7f!#Do7qb|"
    b"CyLNBl8gGf<|8C5$g&CFaM&KG^g5~6v-#Q7tp?NZOk8A)HdN5@tlcj9A@U4G^5~Oon`pLFFI{OX<B3|e8omp`dE<`dpAJx5y%|G@"
    b"8$5v%F1ziy-?twg;_6Q}rH;71m@eZ}dWye5!S)#1r2C+Ye^nG7T1@lZIMW<=gv{aMCc7Eb7>r_iCo_FT4=vu$l6T5g8#x|Zfa#{E"
    b"JWq0QIP2!mf~tx!5%X|8lB>ecUJvP9R!2ch*`aF<Rp=?qp(PvGl^$HTB;B{eOGd}g<&hG3e6^cP4Qagl=GCsuM{j-4H@E$xPK%yb"
    b"RX|}D{t9Afe?Z*92F_I1r0Kx@WUhU$m@4mjLglUq-=>NT6X3+S1VZB99eGTZ`a?2P5YKWqQW?`YUaQ?p!*{q(B(`5f+MRm*WD)DI"
    b"T=F3HKlbl^F?<5VXe_WmTMFA2$^tJts~~yG_743oRHC?TIy?x0fIu9M%B<yU??HSQ80Q?DoZi9(`Q(p3{Nmq1ouZEsF+zfmPaPS$"
    b"f09Gn>bdH^IrKC9hh%Ms+P&_ALMn0#gYnUL9C4yJl4X=*G*RnDNFIB-{ff~ST4{c<!Zh^0Wo|z^jz|yDptM;gmK7)4t4n-Wi@P8k"
    b"FXIO3+43g2!mekDM5Q;Ou3f=UyUKbZ<|>G)_>o2AxT$N5lEr*77***jGrFbahjblI7@;~t4};3^I=X=V?LOf3qQN+Wj*KYIJxjjy"
    b"W{@6(xk6vAKYYVd(YpkYUHiP|WG3`76h!ib8Y&9EWT^uZl3(AbXWh1cO3v?saTb~2UbXE(fgFC)Km%XIBNG9p{RIxS5GCkUSRy*>"
    b"nYkC!*`$~n1ik-qvo){s7vScsu?ZhaXPP(3|J*J?i!&o0D<^_njOfMX|LUY{w#Bi9%z{#WBX;O{;{UtT2?Lw<hH3Lk5BsuMn0#jx"
    b"RZ1<8wl37gv8Ah21fde?H?TUOw_1F;6qt+AK0Y))dW0El>aypqgHS}B!YU#gaYFqFhle*%I6j&#p*HBdgvgy7BJF4;MO^&&)X)L~"
    b"HrK|Qf;W*l2+cKc-)m}71X2Mb#L@nVV71Hiu1=3O!121rIqDrv%LXvxvdD9BNZ)r?2?TR!VCQ75F{IWe03umI1@8z8*iyu01t$XQ"
    b"<;kgRI2v@tyB$;F)B9HE12$+{P80gYAl#u(C~92Ih<l5dzeQqs@zj`-Y4t^g$^Q-Ggz5y^YoTg6Q!>MjH|=oQnjM6H+&^KyQSWi_"
    b"sJsvW$^?D$TRL*wSCq{sS%^<92XXr@Hq!Xl0+^=>4+Q~#O8Wno5gU!ZCYWpYn3G?OZ2p!Xu92ld9~@hKW>~<Agoj60NJk*hWO8qv"
    b"-C4(c>mWZCt|ubUwG!zf1evi1*k}yE_uFIWSL&_BR^grsI_a%b@!dEzxlj|d*rA&^z3*QR*R^Rj(SL4HOKIgFK-j+DN^4pjDN_>f"
    b"l|(q}@xsz3+FuJFEZ4Xp-q(KqhY)ZKCYo@kI&02yT}k)ck;etPB${<|+sp7D5k`1gY)>CFJM`(`9Ec1MBSofY;bhWS&*@6+ZvT2*"
    b"z_Di0ni8uhMekX}qZ#AA_zMz4$@_E|Ta?u<-6>V}Dn8WJv%HpBq&j^})3zt*cK5a1BuF*E#6`zJbEAQ==9rl+UBOFixqv=;YlavD"
    b"eFg{W5!O~h`c7B9BzM<YbGiNrpTUm(O`~34X&eKg68vnm5G4+xrw`(?6Z=<yl4mb%%uTm^cE)ErpeA>tZ8K-I{PJ4eXS-J*%}7hf"
    b"d|bM!z~(7BT`Oi^P)bqAMeth1(Ee4RN}&z-iYMabep#^Eu)2Z}G73qdx<%lHT7o@go6Vi~U(8W;+4~~zDml@vMAf(XL`pI#4}Nq*"
    b"D*ydd5zvCy3U-P!M(~m15VkUSN0_?;E!NLgslFj;5x0qEQ&ZJo+{C_L(KoHeON;NQ)$|UpPiqR&4mbbtC_Ph@8S7g0_7;uNbT;qQ"
    b"b<DopZ7H-yn>5VR@)fMy#SJ-BoT(FqfG1+O6m4`<nzX&Bl_AJ_Jm0kys%acbH!bgBnV;;tW28`Ol;|bsVI95OtbZVH3O0#l8x|m-"
    b"PZ7rJ-a&;NPe*eo_=QEBO0@|eJ8M#R{w2TXzNHe}aI#eFso|^Me_X^z$r2T3u!7LcyK21>3yRVdg4AJz3(It!3IZ~-f8$B=Lpz+k"
    b"B>X*N3*=j#pX9=JjvG6B^t~#PmB(9RCm;IU6ZAc1e1z`@Nni(Bj?vyYkf;7v!RoiZo>3TTb)R3|B}Paqcu-fI*r>4jJSVFF+IAA*"
    b"xqeyO>lbJ;exLpYE5wL6d^LV^a@cR&c9IK$v~6ldt2lQ8h^)Q2?k0glHc`l&m;QNT{_(Rr>{4#&_vQsDQ=Vc#o$NG?vK(PeKV_Xl"
    b"5LpB`87=!Oc|_k?!QB~5ee6f9q-FTrb~_1wqO)_<fvh5N={3|-MF9WGwF$@KtraAKX4$8qHPhZ-shD{(t{k@-AJiELS^<aVaYt&;"
    b"yon?*RXH<#{0U)WG@iz#-wALuEl11CuM(lX?sFI4t89rtkflzIhUiRwoR+D~sh;?S&ZJ&-{aJaof6ElMP_16e$2`ji+*+}zM=pG("
    b"fM_t(4~;hy@1jh~K2Jd~rk8M)3BfX1qyTx$yDk6Cu#8b{-{L>55J5xd&2oG{McJPcazBbfTxTPoG`NA6o1Q4yK`Uq!*K4Dd_j#PB"
    b"v-m)#L$1T*3DNjOsGZBAIJ-}j$)a8dZ~BqhY@tY<#m;)7s>dUJiwc~s=zxVly?I_Ez7G63aw6Fnx9b~B4LTJM{29?~a;nR><4zb4"
    b"ej{vZqm;~*1p%h%%q7ou_lCdHCCj~=Obbg#3e@{@p7iB|KCQ&_BC2T!N%!*<DN5WqC(&j6!|2xfXnyp!F&yW1;e^o{%$wU@Gl*#T"
    b"wYUg<*~t?*#-<H(4na?w;p7p3LOb$DfbF!BW&sGYEmoVUp8<!?@Y#kSGJsEYGnGIh5yDK*d-IVF<4Si>Z=Lc?)aNV>UJWwW84#VN"
    b"6e8O=6v=S2tJDidr01U7l^tTOLWsMtDU(7t%RI$>vqKc;B(MwP+<nq{{*|ocJ6Le`vK|(ZWBwJNSO>NXZ@$9db$kWoX=-SOV!+vE"
    b"Q;!h()||Y`zGq(P=0+L)#YW0_9E!p`Q1;3mD*~_hZ*W~=emNu-rn{0&CG?~QDWnnKrnl=}z<3kj+|6#%FZH@07s(|h=EesrF>0jS"
    b"H@_Oa_~H)$Yrbk#3CGhE6RxlowCiSrHWwNgQI%s!&Q)C!gGUpH#gu8>x|m!a{tTAw1;%n{&*SPTDIW=*zZpgqx2++tH3&~!Fri;?"
    b"2#n@MfwFH26}vV=<4jnxf~BLwAQF9H2rli3n#~iIiIX}d@p$jOZZyLf$k;fY<$856RnrLq9{&yM4=jB$H_a-ugvPE-BS{PuPYcB{"
    b"@OErCpF_Vie{Rn;y}8d;GT%?)+35???&7E~^O+%8Bci;WEX`7@bGM2dDf0|CKQ<BHxjMZ^Yrii=K9T@H&{o`~IXi@*pD9mwYj&7;"
    b"IxOeA)j9g~Qc1a~y20NSpe;xLQ+W_5b%kjOP!(YYe>Rr@h7;bLlYdvYcbn1n!WN>hBjlxDli2ijZ1*P?Dl854{)c&|21C^UxMJ$#"
    b"96dee1WWmRggn$$``IyQF_hSk-Zw#o&mIk+LC<6JiKKypI_C<kfS3y|h|<7zZn%?>oyQhrpuU{Kx!LAs+c*v~Ji&44nbRSfi`#?}"
    b"<7IQYz*cq0-mHPfZn9Xij;13a)2!6mxU@Bo2LadQ*{jG54Gp=y++3Gy;XXlDL3g0g2f1TRU$qTvUC?hGY73uIgqiwC#Q9Jbf1t~R"
    b"DmRj%s9{S}1<h2Jz?Zz@f}9{Yg&4^WnITrPkA_EE;%!1D!yP7>Dvs94Pf5|DC?9Rimvc8Q66WfPVgp4eJnZ5qjakOwjJad;P1iOL"
    b"5I@D1qTYpAG96y_nFL7ePwp*hb>Bh|*gW+EM0FLNj<=fSRYnjGe6ntZkWqixjZNd#ffSiy>+#OtbDmQlMnW(*S<p$4rE<g3i#oJ9"
    b"WVudc_lNb@V|`q!<rc`n-!D`}iQ%xYL;n~0Yg@Jk(^&<w`CZv0MDz@o@XtTnOybcmcc^l?HeTRS0WCD^64v5*I&7!JDd1g888>X4"
    b"RN0qLz?XZQx0*1?)t%0xr;>m(zNK~VJ_CzVk8#{xP_Vsd?r4m$?Bd-oP#A*&H<ltB##B2brZWmK<i*@kG@LZkc{u&KDMSPqwTvNM"
    b"(R?-XI<UChcmcz;sFlc}aM98vn-nGr*erBKjPG~$6YND@aE3S44^%yey@fydcRZR!g4V!FCE#(lXKx-nU^0gj;Kt_kYzCv6;DmN="
    b"s6H))&3sMe#w$~9M~xIRQp|PEsw-+mk+l~4Ab)p&B}KPLWO-)XA_v4CiN3$b2_BA!`_U(TLzzE#0I4+>Yf)*O<XK6~I|<^TrXsC}"
    b"(l*sJ5AnRx_zCZd(D=->>nk65pFNk10+mT|Xf?DyxRnk$Z(!3qoc5PPi$`;Lo?1IXWW`SgeEY?2+v8@)`?W|~QuFflT^eb*l%vF3"
    b"{MQ<n{7&a?f6l{WdU`xUXy)~_a9Bv_M2qRpUf(1Y8w6EUr~f`5NLWbr67}?b*E=g6UW~bJI2?XSUTGh77L7AO%;cFPdK8Wa7Sx=N"
    b"t)FM+Yb7s&x9`aX#b<NxP9EE(o9nRjECY(Ml_zbxc-CUD2Sd5HFbOK??39R~0Q;81QpM;W2cjkIsn36CSMpET@oJ4B4g)1d+|X(Z"
    b"iIZyOSuV@TCrSmiM~{SR$G!cxIEzx|F6Qg74sS)0b0W>7t#QK-55EULu7=Y1&ygv~Ip6d0$O}r^cS!ln_bhsK?ZV=`@__5Ed_9?v"
    b"OS&mG#(!dqgCex=O^LY#o>rh}Zm=S{@Y!<nO$nIml+jQ{-sEK-%Xv-O(AQ~Ojbr6^ED$qx(irq7jtA#e2&~>+irDz2U{0xyfI1=C"
    b"UFCAO5?HgU3BJwDzg=R$#|LQL<J3O62CRmlacM69k+_Y08XOCbgIUB-K6^LRkhc=e)I#@0KMG-o^h?-Fc_?}tZ|XWetOq_4QicB{"
    b"6l2onx;w@YCxiZ3(&yDAIiN&>qfmj|59ZsV^4P(KeM+!0I?y&hQ>q=jI=^z2RA8j!-P#!&a`bB4-fzOzr0*v4>Rkje8k?<k=qKOS"
    b"?h>z5bAX0U0&W+KY>?T1dOP5E4*scD#yho^s=|OO-;VXHnVG~b|9=<m?12Sl-y_VvWd0Y%Rs_YtN=pUX<}aHM-BRKEC%l7dGd>mH"
    b"#nbu{1ZDl^*(KDc@q%YqVk%|+<tfn{i$A4qU;c5jKjmNZR}(t_CPNk7ODc&3HnWn-P=mHiJ2I)8tJBl)V~V4B-kUo!@{nQ3P}3wY"
    b"`iG+D-C>D`>17UMFsV6XaJU;k!W4LQ?fUeHisoaSm3|{FaI{yY{}fDIFT!J);H6s!GEsHCeJvju(~Bvb1y^ykhVN8-iyh}PMl~5M"
    b"r)Kj}#-hj*9a9OQx0^Uy4}EOsXZYU_U5K9v;7~jUW~OtfV4%u$k8k@*x>YZVBdbL4HUjiHli4;dX3=#^Blx~ZMRJUI@+c-I|HtAO"
    b"VLNP}Cvc%~C-^&zCsW#drMT2UBR+=Oh;kfBmd1e&ls&Uqm}bZ}=?_vL)wYZ<#jKVo@pWnik<K7h)Q=9dwN4*<O23F2aTamK-||FE"
    b"t!LPw@TZjZR1%?fP@0sU8r~M_@-T|BVlMF+7WoDp0ERC=1Vt9kj2Hkj?6O1WkGd3pRz_F@$h~CO(kt<YNLn_FrzWqj_^pL0*adgc"
    b"4ZA20HuJuJywy02nwxz5Kk*dq{zoCRqKbfi;&z&k%N2@QuE%7!=qmB74P;?d9=UME!(t|z@whS-$}lJjnRIcGa&!EJknamtk(#lF"
    b"XczEAglx3@aw23(wO7#>>wg{dvKoDM1lxx$4s7fsg26w&lKD7Esb^E~1{c+3`nu7CR=A<>Wd{~jjg7SvGe1&?DkW*44tuq)f_|eE"
    b"sklD8Nt~p0_=~eJ<jSIY)t3LAW;S(+=?r5V{dTK7?PkDS&`ItP&;;JQOVHl4-M#s+UG98Yvf|@cn$fRHtj$&?mD@`^vtQ`9bUmj("
    b"tnDiT3~p}{M5LGTZ`dlm!V2mdvnP#JD^eNb3eA_^Z?WF%AVcn?QY+gmyIW#$dn$Ll=SdKhr$Sz1h>BzElLT?T=Po5$m@~kS$x96{"
    b"Y#P7w$!geTGmh!B{GDf0^dRYwH-7A%er=zI8n|=tj^_V-G~6tQSjLLj!42z=q&s|2(vO|w<Ugy8aL2<mk~x5c!br;rUsHvV>Sk{K"
    b"a*0GG=bfSM+<D8;A$8kJB6@bx!eK8L#T|8cGm_&@vB+m;cz&=0d-KUBN;os56t5iRNb<cJW&TBB1DPOJ&f21s&I2qwY$ItK7(aRb"
    b"uf5SuUZpv<hWo$(40UBq=2~hjXDN6eePfMi9qA;LteTz^k;=5fr1v_6btDcDPWwmu9D6KI=vC&MY96eO_{F{g-tk}S^hg;U4^~zV"
    b"frbBb81)k1^lPU?_Ec17A}aomVE>U{LElu^2G$y$MSQPBTG$_{%0!c2i2(SY_Lv*qLE<EGHyD24t8BghI2tck70y;~F|h>wRDaV#"
    b"z6%|6<WyrgkCFP}N#3Q&ybZE2mZgE!9*cOF*|N=PNMkCtgZmh{6=l*tG#$s0n+!=rhg*s;d4I1ZM#ZQwL2Xp-%M|dS>pXJeb@&An"
    b"J|w$~xv{E_i(KX6L~p7`k*zu%NDJgYoAJWv*R``C-#Adk2eZOwLx|3(D@rrJg?6-;s|D~+L0JIRTRH$100v-2UJ#SkR{M0ziZb}n"
    b"7ZTxm^8cfAS(2ej=I3TiN_~r1>4yCWN^mN%l=IrmIpE9m!vt~`4lmx^Orn~q!N@DmF{UM`2<Q!<bnz?HA$eMS88xDDoPM$y|2l-$"
    b"hQH4*u#RD~pHk@>^q7a9=nOIJb<KE^!fP5)(cR3)=_Prx7ok-dHKwqR*4i!yR1IhtAq>t&xPrdubRYoPBBNNC`bm|U_!?(tL;*sX"
    b"I&jKo=5*l|D^KZN{6MgeT%fbc!Is6#vk@b$RV&SDL@io-*TbQ<#R9;U<~Xe11PMO`z<~g9YjvXjnyGS>5=-=cvoGFd^eR9}daJ=T"
    b"nU$72#*%$R`A>-{S|M7kg^Qv^q99%he-@HwYZ&Lrrvt@qWbg>N(bpjsh~6!rnA#W<XQGdfavceV$cF4&EIvF$qet6XKvPS92`)i2"
    b"F4&IU1kN5G={3f>z)d;TIXh_|D;rl9@7pn@4zaY|<sUW7qcp3RS$l3d@Vf5<SxY#nN)IQ4q%GX{)%AOo{2&owQ%NB(%<(L(JQVK|"
    b"t^9ykygfd;Nf%1sdxnv3d#2E_2ynEZs-?Vwp#H`wL4*dniU4}B13-b_iY>ku5?7M#FdVj->Evl6Og1eV;c_>x`_)UJ5T`gG=aa7A"
    b"tHT1uEENOpVtW6Y`K|b>|539}Cj;xC;S0#0h~oY7quZ_>cfHmm2-D^)ECWY#xfZ_aLNFbN!!H={d@yEV5Wi*7!Atp?I0Nx)=U%>>"
    b"$EZ%}xzcHDJS&-c;@q*ipOkM4#<;twQwg^9eGFubqiF1lal}~~dHDxgi<0*>^BN9|ILeov)#)WcQb-OuA<Vv)7NJ7F(%xQw-#b(q"
    b"5%2;)iC_hW-f4%98N|2KbG3>-P*V2Q^A%!eU2%AY*xU7T2C>x{#_|;gQi~M&DPwx*oGw)Mw1sc-C0&uSa7F_^maP$J;sjBjnv;A5"
    b"?4dl5e=^~MIl_>-_mFTmmN0_vwse<g!U+R+iq}>tl;XOp4}NF`?;_iYaqlMOuI-)hqena%tOCmPms)IcI<&nnGID{Oq`Szy`g>MI"
    b"#0I5FFNdwNWdq_$%re!>4xM=bEU8y8>WZ}im_8hNAHhf3oli(YtHA6JSK4#~`sA$*v(fyKo1QLsLH@L`n-QG)617XpSyOS5g7SJ7"
    b"5$lE;ry@I7ZKtq;WT0m8mP}G{*xlqPLY`nYB-}?jbvOR!_MX6-)Qtrbbn<O6yQ@Tz?gzd>s5;s-Nz_koj^z)If~(}m`mQyn4v7Rg"
    b"jn=Xn8(1k4Lm1R$nk;0c%&nLuRlKRnBAft#UQYGMkvHJutUz&1e$+QfSR`N{tx)6=&}moBrJzUI(7uk&#JFEMB6330lPBRhm)TtK"
    b"|FyHJ5$X1jl5E|OBx(vhwngMacVDRAGYy?Dbq(L4td}Nkh|DMtzFOFE{Z{dfLPG!m(vH5!N>=A7?#)ZM&Q{R+B;q6NZ#qGYW8coi"
    b"(zTi2p?|f*RSVq~ggG!%F~+7;VR3lDL>h7H;FMAp43{X`bk63T3Itq%cHgt_G6U-aN6w{*ZB;Tn#;R#D2G8}lq{%M++VzAE3FrSY"
    b"E=uP2&vu_{<o<0gO$NPyz<sVZymaEO_Dz?7o_vwq;|^BluINve1f(cHs9O*4j$YOXJW3FzZaC|9ht%lg7MsI{E3*}V)M7`Lj<LLp"
    b"ApA4?p3#<OS`lNXfdaY9EMQeirTZW;he2Abdx!(=lG?R7tSz`DL8z`Hh~qVEDBmr0U1S$bd-RU_GcYL9SFd<C$5F}?2)7EISKaEj"
    b"D2iWeiSBpC$}GUPXllRw>|`&AA$`hVo$6zoS!VXlL_AbJX;7yJ40~qwb8k}<yw*Y_JP&9yu5)+wa!1PT1j5Xg#$A4{oPxXRfLQ$4"
    b"L-Ty3xvc+68mzsk89=~oUK9KWpKnf-Ey-pNH9b#mV6%WPZ*=dMER6yOkRsqh|AB;MFaN=`Xo>lxD)9>-ZHeAvAG#O;zaYA0`Vip|"
    b"oKC;5M~7%F$NyKUN-E*HvzxTj@NXPxw`+!mW_0`SyTO@m`AI9(AVnbuZO7j{V5^h@OJq%qJ{_!%1TL86d{uo~0CcEaq}VBJ7?3Cz"
    b"IvOX^J62O1n_g|dPWRc?TgkK8p)ztu$VY=~oATP$@opOuCl!BMG>3*2HQx)jmqTmkJ(yH~j&RWM;~Am!NN5Llm{zhxX=cK5XuaxT"
    b";AWmgmCkn<TSZ<PwY>K$xo-{Tw!BhMU6$~>5U@>`wb3VBLrL+0l`!QNi)R950o)wQNRX!RGwmtRlvaBn4bkn!dy*fLWY|)_m;N~v"
    b"nT^#Inq8cS?8R80=fpOcqXe;)@|wzXk`@EAzgl?*W!8D5HUJH=)*#rZkic+<a0`{h%S%+)?`EBkc8<oarKznMG~ikD7w8ZQOyzS{"
    b"Wc}QL%OazfM2;WY^O~|0#t=h=(fCQDQu6||{0x+%>{+q}cBcYJC=e;Ro5A@veTfA1z*2U5GXM!Uh_y4D<KSxc31iZZoY0|I7Q#`="
    b"*vup%OL|Zd%R=Ga>6^<>Lb&Jyqi%{2`PgX(vYimE!5uL~v&#F&8sqll+p1ApO6r?_SIGcJqGC{f`*-{Zyk-$HPU~{hKM5z&@$Ew#"
    b"=hTZmaV;c4eyWEh7b=ly_geMCEm&wT4#9Zrn5U&-rIJhtu91GO&U8Q3c1j47@M7_yu_Z8Bs!>3sAAlnf;863hr4I<UvDgCgC|13I"
    b"?{GbiM^?1(nI`#0E^tOb%`RzJrFNmm+tC0UNH#ffXKs&91-o1^^+;L>6gMNVDyG`iAYO_FqrKyP3=C=&uSUIb@vOuJPopf-R3>?9"
    b"6Q<P9@qoSecJt@`!rw!u6h}w(0G7$M%uWo1{=~tntal)mH-2Apx6QL(xBgcKC1#<8XkYa#(B}JCT<{O2o;Sb4;UUN1@|A``_tXL_"
    b"0}xJxnVJ4!XVop!g_GO!$iI3j)OgjVMPlmR;Es}(%}N&a^Yhpid`**2JuOW_g>yUNS}K8gdi;{(?V8iF@;>|HBSM-0ZpyR*rZ?Es"
    b"aLgJD*Y@56m_%^+8mDO*M$9LAP}ANS#o3Djwp|rwaskSgY#kYcyng|=5NxW8WU0uiVKB~b*U0`a2<>46h`IQn{RBBVu(!G`+~yE+"
    b"hvac<D8v7NG_7d)IUABxY#jc;9iu<~nKhIQHxE!58)Y8P7y_01z8+dZ4sA;05*B=-@-l;g_U;<A4w^LmXpiu{*zpQNEtI}+BI~LK"
    b"6Pez0f@mN?L@zLBI-!*oez#VQQDW3-jrsLl4OWFM<=Cu59ps6KJ9BAjPwjPGfjh+Pj1oiAspWYpUVK_}!03nkQt1f@{^kO)1v*j*"
    b"8(LD~WPi(2pU84;-~p>GPJ1ZKb{Q1;dzNuA1!QZ?zWgu2zdKV>J@<w-mk{bkT2^78kT&<K1`}A6D5b2-4l{cJh4O{MFOR_-{RmL4"
    b"jj%6t=kEn`Hs$^6Vu3kNwwYL(yi!U%%4#F_(V-l(`59C~Rt4rz`WxhgjmZs%Yc5dxQ}u?E+&w(wrUYx$ap;G@o~<xbj=~a+zE}Kj"
    b"rsg$0w845enj;GVAAn5x8w!DB!W+=>C7rl<cb8_^R2Q()HsQg@LoMmAQ(+rpN8H&rJ_jYiEjTN*l$)VLVz??a&@r_TR)uC0Us}5A"
    b"^+Jw$u_8&=c?a+RVSzRqlJIODuRpW~>7yK_Kg@#RjfCx3#fs`gv0Jyxe#>KbF<cq}@dJ9WRQi1EvdQKt#WYwnkD~Zu=JS|u7BZ$O"
    b"_reo3wJY$*vNz+$C(En?tZwxx^_#KF(kT^2^~AOSnLVdb*T~06OIBkxy;Fn88+LOmZF$A9kjyM!ZuD$#sd|h|HzDBaxkqM#^tZqu"
    b"o;7aw3hP9MDeB}rkgvT9vbjB)%(EuDY&#@3X%Q^Hal+qOEdZA+U@1IpN|xkE7tN@+nY!OrRelnwa1%A9hU=0O3sE(X+Mf|V{(4#c"
    b"2V70>`1Z(Tp8Dr+GWL30W-%UMqiN-Kbegc*bXlocEPTkqAj_%sz4H!v;jDN`67#K!QQb*T*{KYgc30;$tS}C0#)ziIY)!l^l5htZ"
    b"e)lQJSQzHRy>etT5PS`?$wcHLk7r<TXYpP7aa;PyHjwW4b+swvgt6$f#)LlGO9~l^+P&58mRR(#vn}?flmu^A7;a>R4O?2n?_*Cz"
    b"u|{}ToMBz(ve4ms<50%cZF#n>sn--;DI|++CWwm!N%jw5H%dG3#k-8x^v;^l@^m7&mJ<#&d^@3T4fr}lE1bn0&Bc-l*){MCmQ=?&"
    b"N5B2~N{gH72HxqQUN-bIs7NYT*AVK`yz?Xsg4bI<tR7=!5nZ`;?j@a2@u{(cug*%v>a6aP2zqEZB@h62AKt$+D&@OHB>7*sZ~24U"
    b"HkEb><t{=r`NS&#k|a8M>nBVMbz+-IlTJdK-K2Fzh5h!k51NV#%F0)H@%xraiuItj%HN>e-xQk+SZ078UQ~tIN30ekX+^W{-mv}+"
    b"zz&;l-ZjYm=>|s@^A$=G*Fm0xj34)UO#^q3-z&>0ef+OXJp(=B+bb5~3ISlw3H-Mv^A+Pgjq<A<LF7KH;I?ET7gif6e0R&wT}a}i"
    b"PZ}o66nIj`?`!{gj%ecAo~`!c?La|xj(CY~FNW@z@)wmM*E2K#58+uUi>tcX>My8+&!Ko=PzTX_V{sgp>Nz>Q6YbEma`1f)v)+L9"
    b"Y8Gl>{`p97j*;8pF4bTw*D6B*B6D_v1C)q8Vjag%fjdDXjUmNe?Es6s9Nl^z!EffVic>DIB!w<)AXkXPw?hrsQ4o4xgnyz3@W7`6"
    b"Er~H$u-~T5d72nW8i4qA<3V3+B<%H~aa=JUAyw{=98rygNoU7d153Y?t^4lTkAs#Fk$OiV)Ie|5G;A*EFohZqmVh53p!%^J`aBAx"
    b")K7Ee8BA97wfO~UiNx%5drBFXgmh*caQA0jMNF&ZH=U_}&2V80`TrQqv3$#6Jy)w;!?<qWvDOYI1cxHj+G&dM?s#`tf$4mLx(sfS"
    b"2xawb3KRiGh~xC%iw$IAZF6jBNa4sK3j_6vSZnL<AIVaM8d>$`o58N{RWVvjibG`o*w8jXiJ9@grF&C$eyr>@B+tc%826%P$=&?`"
    b"ZY^Cv4%4-tI$}LDUErWAeIHSzJu{4<mz_%)<vUEEjM>?<IOD6zT82^_2c&7x7%6-FLf^i>X{M_Nl{8Q&qlr+;u<x>y(fboYxv7Jn"
    b"{^;6TqV(f_&t#}M1Z=T!9FfWuf6=yR0%ny|Eb8RX7&J!+6a;3P%6?asx46cl{LFKg#Hm86+2V;C8}Emsl(;JCSD@`=I*sXvD=#R#"
    b"o`H*aE8#BKVNvDPcDiy<wT(y|_Z21a<)o%O<Wj8nQ?$R?$%_xaMHtn`h{j61qbei&og|!Gm2VoFy?QT(B8rIO@;E8f5!-f{g4q<F"
    b"Bar>~sW$fnw1OoR8)^(Z-%?Vnh#%=6lQ#Ory`sJn2t(o5v~HUa6>0^tZP{F}2$WGc;DCt^U5bvjx*qQ>=;m@2^9h4_t0=wL9p5ap"
    b">)PHd9ixQ1pVgo4rWxm>K$o|98TmiSQe3qF+;JxVlP&yA5;lmQ)>(uuvL)WkjykL3vmW%cYkwH6Q<D?Pg1*g@GfCT_V}h_etMmq`"
    b"69@`bl+jm`M;jbibV%8yAXBnjNVcGg;T+nf+tM@SOWUigwa314=)G8VafTQIdcUf1VrDA;41ZM7_1^hw^rO68pFl1~X3KuFHEit*"
    b"P4|l&S_n6?(5_t*c4yYA4(A2}lF0v`SSqMmcfRR%J?|Q_R0=oFg4rTH!LhzCV&t9I^FmOpn%WRMOuuBX95QTD5d^t*&Ax6ySYbxx"
    b"ZksVFFc!}q)9}ed!VvWb3?4&stjfq=f{_GT@EZ{&5Tz?q6&dSCn~e*T)VUAA)<AOO<vSO;_$V`MvSv@m%$KtTAEo9{N|#=y`Cn!O"
    b"CW?aa*1?@BX1*I}H<@tQy=CqCP!p-lcE<fD&g^K=h@rAaU1ntQvXtZNIM|cs->znYl9Do)j#%P+q7{xxbeu2}3-Yy>gBU%8rg1JS"
    b"rH@Kc#1b0#oXvs9zK9>vfO%(IxhpmX%>!~0t#`Q<4U)oeFwtj^1~1{vg@4Xnhn&qSraNp_)m4y6`;d6W+(8@r51AQ8<n=0=2cfQ<"
    b"p|nG~P@ZMBX?eW<J#JiwEjm{+%Xa*QN>|>`(Wy|()q!RXUU%hrtZJif*xVh5Gy)fM2tmOYNj^ExmHS>@_DE+pElVR^LGZ43?Pb|K"
    b"Yj5y6MtO48Ly7aJg=PF0<LAIV?|g_HcvRuGbfy)okK3j*(RLm3Hkhls*3)7ijx#7g;641q(0}{RE6B{#3UE>RUE!?!M6QZvzE)pJ"
    b"DQC*$g^@DXj4Ow*hGk>Km?j`sUq8RomDtOx8#$HKV$URB9ft+_@|dpj>-p6{?QBWL=kQ@nuyD=H-*kIRt)h*X-AwNO!(({A*=YwZ"
    b"szKl~n+)>48z|n6l{L;l4b~!vpoRxtoI|bWC}p#Ga~+XLTB%;#z2u*r-V-{A48Z#y&}uUH2i=mdsQ!t*rNs6#nC}TRfCvjtZ-gS}"
    b"eV3H~r!xFOb<g<zj_`Y(XRN>YEz1~1wr^SSjge`zAWNXgum3V`_v5v=;j$E-rF=}bN{1xI&gMy51pNHqqs|^=2RN!5b^am87m@YC"
    b"6P)CExZ)F-VA^tpH(c)w_ZOvA#DHjfba2MsbODdWmXbdqK$B?ACs#q78>9}!w4R>U?e8SAK>8R^ptQjTO)!!5fK|Qv0{3i5MhgzZ"
    b"Sf=hwSo{*4$tq((WVaP@%P6MAZ^dIzjc?hOTjlJ@FilNL?z&^s0#qSPt4r6u%mioY&bpTcrfZUmHw9_XNr7u<TmJI>Arzss^aq!#"
    b"PFlMKRI%b?bzxA-?6v(VOuZ8x9zsP~Fhdc7IZ#np7?Za;@cPgCbvlUK5DAL1o-#RX4Ky*_hfT|x#R4R!r@^{mD@?J5ul;R_Z>lBw"
    b"kUW->L;{+pNdYEzec@a>+ha5w1}zH=9M#C&y^5mB&Hya2gwKSezuT4>$GbuLtJuu&<Nu$h>l!3Z3U$=V_Lwc_ptO3&Si)#RFF+|r"
    b"L`!4bp}E$JCwl|*lVbF?n5aM6K7J+nr85;6srqd)>Ce?FK{BMmDWq7BC>|x8J?8Pup=K2P=z^c}>C0#B=J1KcamS*QsparkBu>6;"
    b"HSL!T{#0orr?u%bhbamNu?%CO(lj*g&kFegJDAVL+fDJWSGWg0WB-Wr=?ux=3B9ut(zEIYcvVs@{Sd;GL2@qjyq(TT2~z1F#k}F$"
    b"9b5G#Us&D@4E>zPqTEiga6AjEuHPV1T1yCK*I3C}5@Mm1>Cuhi_?^&Vo1PaxKjJg(ijw=B96fiT^0g5=j~Nor6vB_<tXaH-wuiT{"
    b"vEE^-N<&!FUAu~liHC7;`nnH`E-#ZtZRmjTuewxkPnB#`TqQqXXL>!&_Z$2sI7r<qG@hj(eg?B{k}-0Ui_umrdi}6LBu-!t{6$Xa"
    b"xAW)hRwp-04P?m2_lZUhP0GkAqxw0-90h)|SuL^g?M07;-%u<Iv4K8<kTc0YX`?-FfPGUjUvaKO!1nA95Ttm5{C3EVpYn?8SQ?Lg"
    b"Y!%Y@OCq75w!y-{;XNvcIA3kw(QJm=nIEEVbQpnf@>fy+VqEUXw-RCPCZr{`)?l8hax}LT=mu;e!Wq@4ovG(J41bC7qu*n1Fz!=*"
    b"^vO?MXI42>?GY;AD=wFKqo{1jE+T_!KHP!WR*M;O`2mwzn?iI<2=Shbu}Ssy?Cz!Pmz4d%x8xE*wbyW!9eD%_q6AF&o%diFwk1->"
    b"7p+g2a$j<CQ!U99<$UmZhbyEQshl_tge=XwH+{o7-XS}lS^Y8|)BklEYK#j_ia=Lmwo4K#e!Pe)9=`Z-N!5U48qV*6q`RlqjE2w4"
    b"eBA53J=z4xB~J~Dj|W0A2a%#yy1d7#NUKQwhE64o@EdUy{olsJ;9$A=Rkb}I`b%d=dLuI&E`BM%hN&q9#?bb2ugPSVw$>x$4p)U_"
    b"c4g(ADVH9b_veL_$;~r|vHw`vUHZ)nsypr!k~Fcm0!pJAeo4Zv8*)QH6ax5h4MczcU9@0B+Nkiqo8wg2YXgLg?`(ODH+0pF!RB3U"
    b"OIU<Ih>_S=mQ8>CFwaCACADj*AJI#&JeIQ~NXck(`o1EScaX}C5TCymnEOUeN_j@j#+0n-6>(F`eAg&x_V|`;dVs)(4O7Xh>TUg}"
    b"MI)v#fZBM`@L0&WIZ#FJuDvzAsl$K#ppN4~Vs6N#7Opp!*I`HsKxTquTc+wQA^Tw?=-4p4LKuH43@M9aSB`$tj&iM1(mVrlN}*!V"
    b"2OdSZ&fd5uv8wA5TtH}`L1dM2jh3L2_<3#`{2F-k3vPC>Bd3kgU`@)@{|`*%^Tt1YX~iuP{-voMAnj72xW!c*)rTqq$qt<3!U`3y"
    b"h=h3DNnSS$7e!$vJIvNm%cD0*3C_pxMrsyZ;-y+q<k}YB-5%11-*2V8iGnWTJYfH9FRRR`<RG87FIt*@CmHzYvMH~VJ+XAQFPvTJ"
    b"?*wWe44W+~@65eJ;-FZL4_{NEbu1MKHS1fLfwV!lqoUR;mG^O5QUKq`e#$du{S31@LUz`7+o&cn1#^$YI>w=w_i>7-ecp!*AJ<x)"
    b"l!R0#T8qJq)6`T<YfVaEaw#jk(k;6y*FQ^bRjhty>+^|DeEwl!awW7x1Y144$x}+%JRT2c{Hg>R+mw`U9I9Jd!JF;mlhtjhn@$h4"
    b"s53kYcZ;pk=fi${-7(i5bMcXt`#x4OM?-056cPi_l6ctbE7#-*U)$#Iiq45!nt|4=W_MdzV2PY{Lt4+5DJPHrL|}Ar=H1k|a0#_Y"
    b"sPo$m!#SKyJ8di7#e|wDK1zkcblEwlgKYhr9|SDzw%ggs0d}cP&pE=Wvnq|T?&w(_n)w_GS*y;qI=~=W9%^U2#+#x5iK_MtCGrvL"
    b"OCDj5&vCOHtdO!%^X0mv0m4Ou+~~<<O+xMifbpoTf7S-K*lFYp82l)Mn8f<16H(@<GG|YJQU{Cm<^mBW^l-?ObS3)RoHMRWci~|;"
    b"mT?f;#wGb<ASswzN)#pAioJC~4-NSQ<jm@GRAh{zfdQr%3CObHlu)Z;f|%Rg%mu@&HBetM;h6P@(sI99$;r^CGHyI<AJ-s3xRQmt"
    b"X89cXOfg(uw_1}sBLY+pxtq0$n6H1hV!__BJb_tBd}MFG>R2##Q*C={5vLv)y4xUWT@6@>agG3Y>e%V71g09q611K-Q{Gf_n3xAU"
    b"@NB!QifJQG7!HqDGH?CzPGpogjn9V>G1u<883PXfXBScb%d48Z-J%J|TLE#$L^|@8<A>9M5a++wV4>2=Rcb8x7h=rqDN{p^7lAWe"
    b"*PqT{D|V*QOl6w{52{4jrMCbrZJIo`_j`iiUgx8r^By1XghuH3`)t?P*fUo!^V7&#PN6c%Mtr5(c(ks*K-G(a(#p^;Q%$<frRW%d"
    b"ED2%yZFfUCI-=}S%KV%A3h5*~hqbEc`1?E5{mH=~qO{28xG2Njr8K5CpI{aRJp2~k7rPd)3j(y!l<bU$NlH=c;LwA+IS%l>6g3ar"
    b"A_HYkCTFrVzQGsKnVVcm*C(ge>}C%>3ahRDV*~#VZ8rMb!lU&@eE!zWyCU4fWO8<*>NQpcs&S7q>3yh*)TFa#u;5(J;H1gqDS0E("
    b"jb-rQSbb!>ovwkqW+N{ew}EdfKhMd~(Gsbyqv1lT(G(-fJEB{M!^t_ri_JCkEw$*U6==TFm!=tP6$$q)E|3;zDz&@l?3q6yYyo5X"
    b">vOH2C&78rge&W=G=)~la1!3&Cl?}{P>vD^(E+uiYtbJF)}CBGF`T?fj^8y!WISzr$Yd+iMz2(El!*&POKeC?03$I3jAU+Cd#a37"
    b"muDhb$;gMCL`|%N`#!m#+vDGXz|Gm*@kPPj8Cv;{Xo%jB1J`Z*6qajazAXlg0+8xa&dt}h{nzsic~?Pz2}g`*K62RAiN^_J11l~0"
    b"|I{P#kMU;gjhX8!M2HNf%YnC8v4grhX9qbaoP!)UR?txv1Vgk3v{NnkuQZP?4;kbal&t{`3iA9KiV`VmF;cf*W`CCC`eIhkej<&d"
    b"6R^RMJHKn?fFj)>@Gzs1`T45jwBH}8Y<otySM%r3>bfsq+$aI$Rl*Z@O<cXpd^}ONkxe9=^<PN4)?xmeQ|O9G*}6b0CMc2c))Gyj"
    b"YFnoLks|Ea%Bu|#;5ZZgV!SB=QcA^~eeW+TNE|khLK3xIN>1}_$8D9=%@nQ!w8?^mqqZfre4qo@E|BXh`$Az+gfN!{#OQ{en<49)"
    b"4xhOG2!}gsC-{GuR$XS0FxRO4FjFb{R%_)&D0e74ec*dA`sk>5zZP;^7iz4xSCwNw39O&qgLh_y%JHQ4F^n#}7WA1kFTiCz)v=5j"
    b"*ZXttqeRB-V7#9=pl81}33cDHZ=?l;<ZH@Ur0&GvywHn<BlEv0zjr-Sc<_s-xAPp*^2*U8XVnYAmt9Wy&OfizH{6#-V3v1i1-IFL"
    b"ivoqWn(?JXFQU#_03y?%0oP=BKZRB&6%dxgXfg1plTw9Ny=A)#God0bnbK5u4-9dIuwq;<yE#8Q1|YH}L9dcYg6UrEB>gpUk|Xm+"
    b"x<50NW8l;s@6Nx;FvfL{eUY%81>Mt}DJ}Fa(o^s9oDc@vyKUqk=RT|H83MlzWPP$SFDgghF7qWkRlTn3fMp$^b{35ZI4V!9(BwL-"
    b"<S&6yF3LBL{F~``j*WAr$CiptH~eJ}H&JOdnd^4;)n5XeqhFQdN}ZiMc9V+*ZN%opSOW1GF`=J782tTiOPdxk%meoX=LRci5|b&s"
    b"3gzu<1xFQ$fTI}>9R{(lXcUda*x-(MnglS~iB3E(zgmZ6H&;Z~?1s0q{ss*Umb(>Vh{F-Tnhe;92fbGY=U~}HQ@$wiKSPzpz6$~U"
    b"kHe!Fc)3ouT}G@Vl@l~sx8@pn2Od#bAY+IfRaAC(i@2s+i>}$5QmvK>N%4uyWqYF+b@j&9*rn(LuK_6Do1GiM?Bqm0J4bcpI6(4W"
    b"8Z5$5q6F!yJ3>u0u|M^|*HEUTA(`Du{k9j>O{1HeDU=3Z7OE*&tJZ0WrYKGIkpu_?g>5zKxjFD)H+~v6E%?LDjt&XrI>mi5q1?FH"
    b"I2tqmZpSS_Rz(KIz9qV}ll+1wo?q5I!Q8c{J_skjWVkpQMlKE1A^+Tvdmjik%J8Vr9@W|xJ^WsjBXXW85y_8<fkV)VQ$%JvxDoNp"
    b"DxPh)z_etjo+3UOL>$_cX$sc}22suPjnxrcHr<B!sJ6F&1~tni{W(*wi<*`}N$g{Ng#r#g!S!W~Cog5zhIB`0iaGaXt{z47b|PJH"
    b"<)611375mQ9se0Et4g*|9VPI9(jlCDeQVOkMc2cwkL-8%$P)nG01pryE7(45Tr4i4uIMZX8*6S$43{XmtUK-T5plNn`D&MwK_?_+"
    b")%PRxLaw$tkdr~z!JZYtgD%*{Dfz^J)qz=qdE3jPvw0%;){ZeY#@v+<C>%U-Y!EM7%j8rb*KRcB>w+I}<dR}}SsbOx`a8i<*`(RU"
    b"(K?b))hl(B`x8Kff$)8lVOq0W%UWzJZ%4^VqjzFQW#C+LAqW+|b?-FQMWaZpzj{F6gZ#Ru`bgFAmO56!n>txB0N502=b|rHri3wE"
    b"y>p}N?0$iM_uorsVUj6-#6bxdvGbPJyrhbxvgN8?2jc<)zV>$(JqXD769r4ZPH`zrPey_CJ7dVBmny>YeIVT*ISnkp8Kbw$g5h)A"
    b"A2v?AKH=1p;`E}v8;wHMVJ`tQNvZ%Q%xsIi(QP;L#b%Ez(wPm{(e>T1K);8n7;Sx3bR$Wlp&;vQY?TM%11ppiLJE5M)T}pnyl1_l"
    b"T4Ug0wMjq+CU@~USgvU`ex%zLNnZ*jY$w3WmNM%*R9qDLxUuk2Jz!S)!)OT1z&yNt?vkG!E??P4o7{PI4bZgjd92dUjZ1cX!73Oz"
    b"W)#=T1^!&ZS7vOK#Q){%;X<Rhf*njJ2h*j}XA1t2byD5QnHPxrg+YOAaSKc{mC5y3jrm+?3P?oE_7!5NDq9L3*?>tJ%;auLJT_;`"
    b"6_m$!%WWI5$t5^gdZI^|a5ajyI4@ch*DW6QEE&~iukT|My1QW|N34imS4sV-Xx&0_w5-=41#3MZmGa)8%H5Iz@XBt4EW2r0nNGrV"
    b"@71g?*gf9M@Tyq^25(Fi&V~c_(tq~JSb}k9mz_<)SKDS-<7Y^4VCzgs1TS%0OT>&`&*x$uk${JaC9KYuZz&A?D3`TURZ_g_8P<E2"
    b"qo7)ksNEy1z<AN7$xN)-?*9*5;ZyL2HsmEUw&1o8;u??z%00I!=p4h%cCZKAN3`)7LLUr5fOg{B!CKZ_Zg&2jEz3PDC(2&kbZnt$"
    b"@3f+#K$?4FAGI_AG(zCUQ@O*rHA*@Y)?2Sk@~~pmlF$yISK~HCz(TJLFKbL|$qFc3wupGC^QlcbcG6A?6>ZWEUUQsbak^wiHC4DW"
    b"`}$nGMuGr*_r}&RjW;@G7=>__eo+a$-}DzR8goum_;H*$He(G!+z@Q3U#IZh_fvsHNp(%Eqh(F)I!xz|Hn!Subofv?k=u?>NTg(E"
    b"sUE(o?+H^H3=raq2IWjt9U4DD=KIK?NvLl=$_%=T_8-i`)rb_NsZ{sg_+O2c@3NjyP@gu%rEdRRjD(Brj?@?w&JM(oZrDhPPnM??"
    b";IPwdr4X13>?b-D(Z^rX;oS!`7r}*;q>H%T_KMFK-ZnrP8qZ30{Oml${{Q6PZV17rfKnM`J@R8^npEBk==u8#skU87Y^o)o+&v^Z"
    b"+nL0=1VCn^q(DkKHXh=!w>C0|wF3V>z}P_Gf`hf^OjRD#E!+g9koc=E?KIA+ox^rp)V@IZdYYd?#nW3rFt=HWrm_4vb5?9IbZY9z"
    b"Q>1IrXnIK}VJQ{)ra46a+(8GLsBDo{b&ml0h5CT6gU`5@YqTHn?K#`L_ntDe+<=jRt<H7Q^!`^lOT%+ap_3OBIc8@70#*l3S{GBz"
    b"GS!k!a@SPBH?QwDU8WsoUlM8D+j^EH^BqK9rX}o?J|uB}g{|y?H+?!hTIg~KiaJ=NDAAxF4@|i`G$$$m!pgoW2QaXM-;$C`qvvrS"
    b"3*og*ABgy3;g79-ZUugvp-TQbLOhLS77ja!`30}xrF}%&e&1OJD|N}e2$QAT1yAZA5oR5ykc?1SOq=`g0qB#7z3+5_KG5#U2;+`_"
    b"LZPA`H_xIQr**Otr-~@z$zEiCiv?8Eeyk;oUZ7QNrbWkhFZIqCd}EX1QfpCE@xM#l0C8U#i}k|<1=b0f#`dl$8B8f-Ai3>seTdzW"
    b"Y6rG#K%wFAN>~l4z2h8QUkdNlt~|;T_QKgAs@x+cdPt<@Uy3r62ZgbHQ8}@Zj(MFarqmi@IIViHY2@CgpNJ3(S<2r=eUNb`g8#Fn"
    b"B^|24$WxzoU%>^Y+yGzoLKbJ-P9E}NhW-s6FLzk6FLgZ~rb9TMz#jg-wf-MMauXxBq{`GAid_Sl!uCy{bZVTJr@GCno?Tasq|J{9"
    b"9;FjtwNG*e#hMh=ayIt&)U$_X_)z8N_sTpLZ$w6c67~J2#0e5SJWK2Xnq433Yh1hUm(Q{y8pT4<gG)(^1@_B?{@+V!V3q2c|D=K!"
    b"ug$0o%bs?59pHe~h9qPPDTN%2jSTEsCNSk)>+<keXC0lNXUxf&$&j@X{~`q{x$NNjbwVCrF-k3@(x$v&!mdJLoy1~7`Wt|L#pXu@"
    b"zVR~BnRRe$o&aqp3%-x$GNo*rL+r%g%skn<%v>sMj=2`g>x{_oFCMX%Hpcm_*WPmv>SufHfXnG@>8fEVzYS95(oYLWmOdIu(9m}Z"
    b"jmN{vMit{j$(B!H=-1g~&5P&KlD@|Lsp%3XVslf5@0}jOtl|={b?oNt!(Pzui}vbqyhoQ3+y_mO{p4BsjJm!v0Kay|9{$BBt4;El"
    b"8$-;k5YuLBq?=t~G3a8(@?+3hO7OC050q}#y!pF0p%s)gGqt;Tf~r_rl?(+gMM216SY)QA&uI*#j;vBZsl#LNZMy9aq>ZU9%%O~!"
    b"$@80!0hhDh?*sWx?egZ9N~>r`q#*jWY7?x6=`3V1C#Xwj8Nwr>4KO{0Jth^BjE`-iJ`{|t)t=iN(i&FU!f~8{5ySP{ny1{@OZg;%"
    b";L01rk6hPUyra1wgx^_QMpZ`-JJcA?5DUOyV4N=)qsfW7Rv99fn#posSi*|L=C~g^oKGn`3zw3xrT;aedQ})qDHa7u?K=8?h3na%"
    b"pGi#PHlOF|{^@sVZ^eVmpT0Q0OH^dVeT3*IvDm(zd#-Xt)YzT*fc&?h0+z&Ax?;p_I1+$B$|%-LJ<hqNq%zWu0PFO0eYXC#1>T|y"
    b"CYtU!dI~(oa#_=md{W##5}+0+qnZ5mwa8A99oC^juh|}hMTPs0px+tJj#nlJXQ%5rLpN7>lkx&A%Hg9ugxW?rrrIE0=c9{@e^nxv"
    b"Mpi*ej&%uG#rB~wR7lEwZaXDW5ix&w2o$R`)%lWNw`uG&FY~~32khT(&MG%fkh_~R>#e&uX{Hx7x2sAa#<PB2;p1y1%eK+?1}TrK"
    b"7W4IWnH3xa+i;tNcf+jJ!+Y5g(A}PC7dBM|;1QPVieqEmXV#OXg3#Fk5b%_S3gbFN>(~D<;Ys;qPT`eB6I<oINkLXAv)CtTkR{Ro"
    b";<Qf(T|+U%C5<BpZFp(s@~zH%r#nL2p!=S_p64?e1htBti}>w@dLV7l!M~Bx07~v<&frDF2Ua5qAP&_1(YvQ88OsHVmR>O!3rX5O"
    b"ew$9)IZ0+_jm#0D+fss$8;qm_dvUINlQjXu+7$%;JSX__kV>j2;=<a#EVlU))-BD!8oZPcEB!&%X-nAHM38Bvtx4K4J%STZvXLuI"
    b"(bd>z4@_7$w#zVf1gj@X_?v||GJR5A^lNn}2mg4eb7})OE*<}Q0FVAbm;K2R;o3UE<^7oQK@{?F)!c}qefqAkv)+&q8V*R-V>niR"
    b"P)Uy3fIDyWgjrb@w;+f9lsr#r(6u5)LU>i%75RPNKY(ybZ&yJ}*xZ*sU;a^wC$wb24ev1h(U+*N(l_-VKaMzCXjx_~^QM*59AX<1"
    b"2pJwKb1@ntHWIXyQt5OsyDwFgQ0)*$h%eW|4E;^garVS@RC|kO*|nE0qkB!>D}reUS)sN<9e7YY?KJitic$gVm~6eL!~oA7BTczV"
    b"aWUfwIGnzYJ}kn$g0csxek4~HalTh|)V&q#y+AEYBwG1ip*~2mpfaxqj&~r%E2!|W!u0FP7B24$^aT|l!T<~I?61Fnig2>d7Hnc="
    b"8>~%R?h@VUb@uP0CYK-cu<TdC5vW#g?8$ZvYEIYT8d5V(L8e&mACZj&VP|U!>r2x&P5#)7U{kOETlb;zbDg8}@7}#}P7w9H!j5f`"
    b"uLva0wd#?arSh_9sW4Nerrx++>Sv4Ig^P}9Ln$)W+g2?-kOs6Cu#aZhH48-b-=K8B+7i03ZRZ5E6IS&NV-hlM@4~a^1Ww{d(6d0|"
    b"Tq@)c!-s}7FJ<qOfg%hWIO3DK;Adq+tNTw1d#^_Es$f(RqOa_f(gbxeXUuC-|Nj<fHa2v;0&%CmFgNg@vepZNy(WdB4y%vdgSR7%"
    b"j(R|`B=}0lAo9oC4al1%6%X<6ph?LE`eGjijFY-pX4`U9a%Ijns{q2Y&1r$;$XuC~@5enX@F2{pH82vx__-DqObJ7B?g$T;eSO4V"
    b"l9$uE!>LGjMWjAT1QIn(Hv4lfatg=YRQ9-#S95CFFHBH6%Rj-dE7Thkq31~YKpMTD!6iO(JDQ^mFU6|9jKgH^gV+8Yl~h+yvZQ0X"
    b"vJX_^A=yYlb}+l_%5-mCe_z_7T=;aHn$vtV7DFD{?}^d|h#mW=w%L5O{ilk_oDWT2L?zqun|(Sr=1#o}SxO2z@qqpuu^IpS4hLI+"
    b"(<rqz5w|o$jnP#KF@pWB`ad-?+YU0dY}!v7pF{6r)~RXoIYd7V`@LksHP|;@{c5G^n=QEyRO4<s<FcuVv5r|{BRFwx*aSk@S;~%G"
    b"Dc*vFb1J{E;StkhA!6xs?+f>Kqc@F>N7hHTi1hJPUXyljT@xq<U;*l0PKlHc!XFgcSXQG7ra|K(Pi5i7aAg@N`-p(hfiZ#Y7}|vC"
    b"^O}-+TgFX?vGivr`y2N&%8(4c8r&6oS7S}dW!QnG1l8(8y^LSX0V7TX6{GUV-K+TI96BKOZ*!!$g0ivZ2fLP6aN;2FzXs3?m2u$O"
    b"B9dy`L1R9xI)`UxC@o1TDKGg8>4+UVwTiv;&uCZJZ(xM5*I0j>1xTr;>iL{Ku%WaHgcvfH!IfBeA$fjs6u7P>y>PUxqBbWBk~IOZ"
    b"nyYN^GZF$mPiDw5Zk$Q6lSYoU=b*HCStIrmFxq*F^-d=Cw;~qeX$^y7=#6xv{e-pWZv$CAt{V#y)l)3bHj425TYOqdWKZ{WXvU~8"
    b"w%f;%3&0$#0!s&u&jvCYyl_8sN(8TnK=Qq7WNiN@Cf>b$V=m3x1IR1?p>ebYYBtzhCL<}&crM%5fowG{8*NkY|FeCS#aL_f(Bl|%"
    b"4j5@(2}pIW9F$8-gI{L^83YeCiJ`wyUu8*C-sCN(+%xTs80hy_o4x(Frft*Nm@pExA1HR-5SGRoniJ8NAtrQQiRf|KEj7>x&1tki"
    b"=$NT5V|7A|b#Ntl6u}n#85K^oW0tB624v^OvN^X^UW-uzq2_1GvD+OLR%?O{t!rm$7z0(hL%TBICD)+X1z|B~qN6Q~^=-3MKOTQa"
    b"<yQ2f8GH+;zkTo?+?RUIha^6HSsf;0W7aUU{bAVjp*+pUSWwYE{H|oTJ1`mhiO=E3KqK*kR4C0;D{9FLZF;W(Y)>JeyYXfgSH{%+"
    b"61u36#LAh<=<`mM{z2-+>rxZAGt+p9xrxb&Q|bO~<#SM>I@^wsKr&5v9-sHJ3#9c2iR`;04EbFpI9a#CHbK)XT}~?s-n&G%c-Py7"
    b"=C-6o{oJnOxS|2IhNut(0|du<n#Hky%JwAF@5Ei`R3&s7CCp;=vkRPXxbrMJc+V~`xMqKg)h5uQbBzn)p&}}x`1c|aDF0DvY8U}5"
    b"rrcbwgJ+#vg$#_DTgD%#Z<0D1IZAw}zWiT$hAA!?nv9zMb%|C1&(YWwZ$w|>HuVXnMpvQX9<GD#n3-~Wr)7m&zM4Ke+L=z-7`*Gk"
    b"=^m4i?W;MGl&vORjV!%7S8p7_(M*AV8fTyUe#*=_s6(o|;Kz@L&mjnLJN}eds#5PuN9ALw`eM<QDBi6kn{wEKD0V82ex^M(W>sd!"
    b"%zHbY5!7D>>HU7*x5>DUmhk-BQL|IJ2ne0q#*F<R+BH(K1o`r;RW^|}VM#bb$9g!-YY_R0eoiB`K0S0i6<K2Y^s58^6qacVzo{jW"
    b"!Taq!c9AvxLeSd@k+OFajrevB(!duL7Yuw3OfS=TTE%L6a3swhiTd=0`hOrH2z9#Nh2fNyz&rY`c;-^$pnazdQ_P0HjROI@sXhzQ"
    b"yPJPlQaNqVUT87f8u_t{5$QA7xL-jT6<(@S<e0DVjpp+o%&1o(yz?4e6Z*ohUE3vaf}}uHI4n<ioA}SU9i=)#QiV~a>-<iuh}DuW"
    b"Ft$-O1|iI3BFa>9-R7?X3q9(?MhHUk_)S24Zrv{{^O}L@S4+5Lh^@2Q2dBk`nxnuBuoMAZwRFun0RA(u-2N46W;Ln;e(`~rrc&J^"
    b"jSQ`K&p}UX=Yrhy=q^!T#_24uP(jHbuG?6BjiCZZPL<yw8c={$7Nbc553;tRgqS(QT~bPQrrt-v;c-z!em9slvL3(p-cfsbvRqlD"
    b"GGv0wn&CroECJYu-b#+d1M$Ay!IM<k%Tl}~RN|!~G+eKZ+uuI|qeVk*WN{Jf8x90lP&}d?Q$*3K3wiG<bi9$^@Rl`4Q2W`}<3uPo"
    b"u&!gBB=k=}n~7@7WoGCmPRr?VEWAvV+Ni$ULmRs%efMxJ5tCz`RH3K=D>=Hxwg>eh+CPu1H8dPGmjset)`D>}Ird@y9unR=9>nqt"
    b"4*n+c?DJ6rV4+Ug*A<TIg`k~sfoNmjl8oM(A!t-W$Unp16ofUS$RPj7)t`$-C6ka(jnB2wRMF*9eU);$`sl~JdgbDuyI;3(nJ{Kt"
    b"QtG|!1b8qEXuIML?b|cI)-E{TU3qWU<MulEXu}&IqZ?5AZzUzc+<>bW(%5$Qzh$S;zhXDqiU50wiP3K%Ur?H$-p?MHK04A&Ljx0+"
    b">Hj4UhiM|{I?1Z*0Vq0kSE^xoQ*UM@R|JWbUm-cX#_o@9_{VSUat9&+?Sj<Ea0<-1x{;A~CB+)TM+seo&~0s+4IH)7Hnc4_CLOeK"
    b"-cVQBKIhw%n0_E?mO5o70|_x%XgX_T?(zMJ(Ke@-;*j?Jp>CMB8DfH_$>uMa1^#`s!{R5h6hED{u>aZn)GAXjY0VQ$7ji4_6o%`B"
    b"Y5DQ#wNFI!2o&Mj1o|JYb@t5j9*BTEhqkbOQ%GZQ)vm}<1SDu}uuS8Q0+G|kvXr~4<h+Iw<Buy8|3h?CLQVc4I+L}LPy3vr#x0?n"
    b"f}wAGL^n0#Si##m*a?UMexpf8Y-HV8*l1FDlmbEC@)4~OgT04p6Q(x+8rI2kv083CqDC`<KPlf<R)4=38z6D4|Dl{?w~EfC>IZF7"
    b"KYzra(8i**otMzN1EZrPx>nnyuO&pK+EX3qk<U7Mw*6=^-XXWOht(pg&P5@iWhM=L2>BUp6URER3oa|(qG4Dfd|l7Y)k?+-^b<6n"
    b"t=;5MCmb+XI{MAjQ(P(8dC9oib^6#;p*{|uzk45K)<vCbD|eHE3ugpsXWN%&3e>?hgTYGChIrdXsktQW<`NJdN$$Y^d2WwLnm8~o"
    b"3C84WLpDm`jd<TzEJhVz65ySLtm>S?#e7JCA7!MeLq~o)`M|Z!%f>(*j;vg#sCYCcyX=9#*d9Mh;+Zg|4_bKB8=dMd#E#gr*gS?>"
    b"!g`ARL-@@?;e%t3u#eKu*g3Ltn%aXw03v|h-1e%Ih9FeW#R9?L&ON95$jkO#dY8u14gR&3ie3tx51lMF_{4aKaBwE4Hd@|Iyuhrl"
    b"?$7p2>_w|Slv!~)ZoymcOR9W*xKWeQp(rbC-by3i5l8ilm^;~|#xX`CZ|u;IbqCFxD<$3cNiW3ez%YU+r81eYttn0d(W@&VmAKv2"
    b"rk+iEsxJxMZi;ZVpg_>Z`<bcpRKg{{=vp1<ZxP(zA&3@as1P~IMHSq#HEGVxQ(O`fMVK{&DdrR3%9|U|U}=AV1wf8X?iTJaU2}>M"
    b"((6qxF|C{Vy?X+~-e2@IQ2M4kX>fBTSC8~eUUAtVOU^NE`W-663GEY%7Q)2jBu%lMEWf_3ODY|6I)XIseCVU&&g~v$7Z#;7Af%*%"
    b"TB5r01o=ZSM%URQh8zaWC1bW>SPp}338kLqBC3aq8UW2{L*GTu%0saJud@F|T!R})Sg3!|vQnM|pJgnMp>avGff4<be@5@C^Bc=P"
    b"Ly7bVOl@sCam<tKS9ZcA#aOi&+ex{AAhTC#8|`fwsuQ3lmQXL$P2ObWLNbqn|2(zSs$aH-NJXU~&q*F9m6GMnjEI4p>Vme;>J0Wn"
    b"GZWHV*DAGAnz4rO4dRoFc7Sx6`p>5H4uEocQ9z22@^$)MW}DN?h*B1WGR(otIU^u{^F^q|g;OZ%f6!kPGSEUk^Y$d@h^=<ili?yI"
    b"{dKvK-DS$0$dgA1Iw-$`$0vK-Ec33ye%g&v7@wJC|A8^8&ueQKOsB>BUW)jU&JuEo4i5nK7CuZ1&OQa~f@bvHDOUSAG?~hHf)CfL"
    b"!$e%+T^k<VL0TOS!0rrU@O<B@_|kSe+&1~^`@_kWwK%qD(ZyibtllyeJKtQ+sXiX6icAf=I^>J9vt0@~?rjm6vDH{n!o30x`fxJe"
    b"`S)dE<yw)Ped3Jj;?Ea2fuRdI#z6LI+nl481zm!Vqd$Gef-1r!$P#Fy#x4F>*!rct8>IPF0=N__H#Fx*37pve__$FQG~;55gQBk>"
    b"yO_<B{KaNGF34DprdgLaf~%8@y&{V6537D>jvJA`Q_xk-^2N}8Lzo!M&ZY*u>6JmF&$ODLVO0OJ4m%3uy~I%5Z{IoCu>^d~GEH39"
    b"-rQ!{yNV%YcF;?bFsdLURheYjv=2G$8UaC%seeL6HP!<SOR+FVzNY(xh8AWYbnKWcJoUzf)>ly(ZpPa;A_LeEs{X^B?V-hCN;(s3"
    b"9REQLgD!%WNjSolc1Ml$%>{aGBw<p4SwZaG0ApC?K^=zwfoB)jdy4u~ilgQlje7*0ZK2?q&3nBepO>3o9CuVk9<>7%EIq@WD<=_-"
    b"egr~-yF}yq1@d3__EVz$IO8nOmG9T_$b!*0@WBUZ<xKC|iJ}62=~9WDiy02umCzkNdlk#!L3iS<`Hqo2F=kJ*+`G7A6B(8@Iw?g="
    b"?DA0h^`yIIf&*LK35pGyc{+2>Oxu_H-rv;boJls?{OSpcb{^yF<whzSMZJx8W|y~vwe>(iQEbASxDw3m=rMxDKI9T!zzeaY9OdA_"
    b"j<K<BrFH1@h<K`Kq0J?-I3cFh#(pX%aXO-&A5yQS&B)7j>+Ot1zwR5=xwwy|*u$Qr%R%EG<UAD}q`lTc<qS$E@YY4Jk5Mz=cKsXZ"
    b"cGJiZ7=4Y+BmPiR4+mT#TaABgWbku&>+%?34XPl0%@fZ>d?8y;XF^NYO*57Vn?Zy;m0XJ)54Fp()5`E#z?@7*pc3j<+Uj9@z<T8r"
    b"v6WAM>H<#Ylwb1MjR+-SOWyK=RNk9Fs6Lnz)u-n+z_h19DCfx=KbWIrySFN!o*^Zfm2Y9ti@#D94B0{#U6=y@ixidjd<1x(jl42P"
    b"m0F}`81{($EK-bd*f3)8hOZ;k0^6t9n@TN7gO#=U+lv9{4B$YSDn<W$DACTVk2-!VXyh*nP1_EzeMD_Gs_IC_^;SxaZ&DO_uMB3#"
    b"X!lG<z4WrGNO$3rwhS4H*Cb6ZB(fJ9omFTKnS7?EDOwl@$0phU`zW)+8-@wPtx1)d7$CB?3rG^wH3CwJ;)Bmo99Y<OKdL}Y6Vi^G"
    b"1DvEr<y_d?a?ZyV_mQ!|*jd2U-@R$(lKEY+7RuflW=JkbE6!jAYvZ%gmKN}vz6?8A34Gu?j@Qtn$XXPPov(c<{!@aw?_xjjrl>74"
    b"ZsyZ%5{Rxs<T1>w785DU;I@iEpuFwtW(#>@{+{OpsUs{zE(>>2W8dSKgSoocLKUH4Gf#+umbrXAdLdbijIRiWdB;yy=>KDrr|i-S"
    b"9}vI$m4QcJx8|JiXyw9Q>@}&*xgjm;@CNXXGp>tj4J7%%-&{DGerpz#E$+-><wf@D8LHCq@h}dXEuEFjz)H<)r_V*vutqYvUjxGi"
    b"53i^3&AFJlo2<FOzi%uCE@l%Ld<x}GUK%NGIDbfmS2XGV(#Xf6R}YF~t|m^%R353vW|HpbR~d@f4#h4&hpI}7Qa<zlVQa9U^;s!-"
    b"H2u4bj9}0E@N}`89=OxCMgVM2W>G^=Gk>|?fZ-WgD{i9Asq)ZPyzcf_lA2xc+l{aueJNy&*sqgUpKd10NJl5g5im8)X~KowbuUKa"
    b"h~2o5y-Nx_Y#>`s;xD!cKz$JK-w%D7I2f5B<$Yxq==-X03Yfs5YIaEQ0McJaY^GB(bne!R=sK6gP)rUimXFh3%gR;avUQEg%<)gZ"
    b"GL5A~2%Zf@<xgA7!=suA>)sU_inIuPmWct{0+idtGXd3*9~)ASmeMN`f*yHk(aZ2|+bH?7vn@<uwk-V8);Vrp9n>~?*G7w?NRd=e"
    b"78T!nH=|pNEIWwR!2`&=KU@ASqXtYQe8J1LWc1LkM~4{4T#x#|D=~c3a;&uDX2E@=!Dswyw}ikMRMDr&sZNVSAMRtQuC;}h8!-;("
    b"q#X;}rBrOtW-B2EDy~trItU3MH*>LbSJmomF~sPqy8bMqSDy-hNuVdHLZ;UnWJ0Je0Hum*#%rfW^Q8C=ZHO6nw;>VaiMYa?gm1KB"
    b"6&eue2k^wIdtQ_9k3AbP$|13Wl>u>+^QBNom`cV;cVHyJiYUlK@7DW>Wx|b2fFyhDszj&*g6d8?fEKf0?w!UQx)Gu96w;@u`N?vM"
    b"aXK&W`&t4H&i=mZ!cn6`_?e;>S@=39lkCMOY-dJ^NoPaL#0%zci}PbJn{M3rg%)mU&Zm6fT|-Sg_n&(`{xz{vQPDqutmx5rI#J;y"
    b"D5)(DX~;drJ-%OySeb}lt-~NjI9bJZ3fYSUCmf(C+8gq&!MFleRT02<<5H8uX!4v1ARbgVG<?bG_Xizf2;i_)tccMu-A=9q`Y=iW"
    b"L&k(K9-*+afO2wH=TS=!p+Q}Iy=su{$uPZ}Y>I;Y&?=^C4A9QuwX^mW)?|OSwmq0V6D!4u2qy9w`Bk1cUGU~a0TAZ?xTnX79SHl-"
    b"v49G8WSZZLhl;hYl^{sL@(Bh+P7RA8ug@6YB|IC?7qt>UWT)GHkrH1o8)7R|BgLum_O@@BSmmgVrgtk1q=b`y7@-e{Ni=GM-OXO="
    b"&;?M=7V&sHqo@#7h)UY4v})p0(+G#BDR}UnD8@5y03x+VPfam<B#tNmk&ONX#JoQ;X(JS_Y=BNcRV)z2<Hm)Ts4Kp0;!47WWBv#!"
    b"onNqhT!2*oVvYv?_AQ)R+5Zu$tX5#EX7dz_n#O%?&TA2Vs1<=v=RaX-<{t`(joD&X>wsR%;W6xI@gtg_yw-=07_1$}$1P1Th%9iq"
    b"mgjV*1E#x@HPT6)L)r-)W@39t&!c)jmMR;;mp%*(M+~AmQ_W%#!JIVWGQ5f;eWwHx=iV*Hxc9N<dL;HA_{f14J5!J%DlAE>x&vLf"
    b"qh#uM!Hjd<-C)fp^2c#dOBnt-r+La<gXvNG@N`V$*&y(=AF_t92~7@s*Xf>a*)CJ~(z&5h>^QIEWO_U8MziRwVK1&Fdxe<IZ^gj$"
    b")E>pLXKe|dHY>mreW@C=^}gQX_@k5p#D_pUG+Vuh8_wEHgbu>bqw(_1D~8}%3RSHTq7yym67=^mQ1re_`M}xe9#EG5RrHXIgzQKU"
    b"00{+$6$MU35D@q|5NiA4sOV?kpVVIkD5biKDwJ(%v#WDA(cTJdAN)r)^(`GQMC6@+zJTa)Y3$)vbYw150SKsm77I&=IqrcosI(&_"
    b"6a7BF!D9OKQF|w=DTW*{g#BM$MaW@zYqm5`jPQ2}?~T5zbQ|HQ+J(0LpEBk1iieZgH(vv_c%3;oTAm=@S1H)w{eHe0oxtJxoev=K"
    b"<evDKrQxs+Z@)NCAbza(mT6JkrqvFb@ynrfZrqky5K0M>*H=IB>T*>uWzmGTQBVe87*-zsPUny4T@diWuAYL=cCwzUaa)OEXeyXO"
    b">+8nc(-~+(RLQZ;Wq*T30xqFfL$McTj`(>eO48IJrm1*FkjD4L><thq6qlx&Bwii9SZ>rgQQaDio8KgwmF?~U*(UgVsM$~Dt|XVF"
    b"f}I-YPX5e(DXOub5v?D0yw0A?J$Iq*S&r5cG=7h*crK8bV=<si_@;@YGSsA<uy8X$<%>Bd9E9h=rUvr<`?U0f$7dX6;gYheI#Q3t"
    b"yx*CAlFk+6WhKH&XWb&sJKgSi**Q!JZ<o|Wx-_6`0sy@jqPmOroaAl#J(Ro~vJ0p>#s+Ed{LA4JoTHLU0tlE2Zsee3YkW?-uY@hv"
    b"9_iRjeXNHt+?NHEG)+o)aQEO9U0lmeN4$t|0&&@&9w!~+aU}WYS~MK@uf8I1>CyZe4dT!Fl|U!Mv@eG7qJ4Bue%mG;U2E@7y1!W;"
    b"WrZcrncz96CZ_X;=RS!U=lwfZT0rO=&+<moyBIsJE~$QUl-WKtb^uOx=10+S*^Rd3+}I!e?mAkXYv%N;YYherMGreUbr0+yQrOG;"
    b"VK&0TevMq9XR?leiC%yH(|W3YDfzhTVhnV;#q(ARZkF#@ldJ-m=8MOK8E*%13oR4}QzN&hoLv4{-l{McgSrXe$Ll=Y>q;n#q@mBm"
    b"m?=$OJpo<cCBnBAyZ^Q;n~2sFtIr#Ta?+CFB<KYO*jYM00dqIi1GR-j;n<@heOmx{#D&B8>!TLQirn*m^!Hd?5;fQ->Aw%9Ceji`"
    b"Q}=Zlb!M;lmkt{Ub|~OUjd(LgqB-R*R`kBZ<xt`s#wcGkk3=^n!lJ3*b9-_@LT)LiAiqbUTxX-ZkDu5czfXv+%%E=zUmq~B1|d#^"
    b"weD2kz+;=eb(U0Yg{TFiwCP?oMWX6k5q6Ttt!w1aCW8MPuNp*KSJ|m&8x0MbGCS-z-Y;J8t6%eXj<-YYnK$r^dL3qoSWqrEC@yQG"
    b"IbNxE8wT=o6=)VCFMHDdN(F~%!}=J(yp<%Q!tI@cSpxC6-(-q`wGwqvR2$mXxF}oIwl7_RPBG2%MD(4Yb@W1xx3KsOMF3N7?j2r!"
    b"X!S;r3!Km`MUx^bbSPg;9FAm)#BZe6Kbd4okA&KFF`2J0<=H~U!E~r$hU46BX)yBOE?K#cK1VLXQ2^gGCaWNEIW3*J2wc}PgG+Po"
    b"6n*<SXYo_?9SsZEX<{Q0<?&!YuKgDIxp4q>pHD`W#1zecy^4~qHJFKY|6XXC&O8?Fko<rp5pACYF^{?G$;pRqAO4F(;p{Uu5-SOH"
    b"SK!tc1*jpz?X2ta#i*4J&?I6637N|0H0ffH*T(Tm7D9eVFk}7dvlPb6;uqlL^}hRSf2Lmb**{2(+exBJq*s3!9pRZN{?ijBD<kq?"
    b"mJW#_ED{hkWcmHS>?j2a{d=L)xl$0yhl8o49xhM3etSe3d_Hw3l4)y+)qZ@~9wj@)xIW5gJVw3bkcas+(BTc#C}7e*%x=Pp60gl)"
    b"4Gkw!&+6<oy$%R;NEdS)aHdh=QkerN*}SQWFP-l!fLYC4+O>R#qgm$vN4u4Xulg=&yZ>W;vx}S0$Tq+a=u{s!Vrn6TnQRrHiIw{{"
    b"C2&bl6B{T!QI=8BgKwH4nvA|c7=LI=bsiyrI$4@=8*mGF4;QylD49dxcM9fS=kZam0Wg)_bt}o>K!YVQ&A<#Ot}3c6g6q$4wr$>F"
    b"IBr|`OS{1|$G3m)>+qtf_-*+crPqHL-NlyyBJ00*Ly+cW4t^41V*&$CdjLXYKiBt~#DDOBYi8s?wx-iBc+;(qI%xZf_C&gGjlaQG"
    b"q(*TQe7QQOf}Z8vwcx<cC+NiRv~|YP{X5YBQtwK#k*%(puVKEHHRKj(6s}$Vl$6zq-62E`R2}}It5>#3TiBQgR>^uwQEF4X)YC!W"
    b"OwI#~uSSLSoD{KT09I3n$K>Rfg`t23Ql!F|$#b$~k0kbD(T2=TW-ciPWk?QWzJWOH_#9PAxxK&{kH;yX|Br1IJy!nE)a&K*kI9Ah"
    b"X_uF^s99tBJ2<8B`AsYeFwv@)teYj_341K=$T*MW#!Jf1!Ep_rTiwrEAmS{5YSIOCGD%k$)udQiZxGC@iWvWv_jIY*boFY~57a!t"
    b"5e{sj?zG5ZYAqKzYwurK$*ylbhaS^}fHZx0|IRnUi@*5{3vpM*Ur=JT1`kQyq_3-`(3Xtk4=TdDs^_#175t~v#%n@yk2^_5u&kk}"
    b"l}ZmwyI3^y1(++&g_x-NG8m6|#?#}QT9D)EmMjpRw4$+t{CV;ERukybCgr#cg(weM;g$phUy8`a_tf}?42>Fb^?DPCit5gnw<+8h"
    b"c6fQ(WOn^-jifNCla`R}R8?ka*UUrEy4GX03P_Z|xk&>nv{*Ny$i@tje>O(U?yF>tf$lP0-hbs^2Z!upMRF#E3*^@uVFo}JMU_B9"
    b"2u$c!tHj(7e1>#-@e1?+S+AB{JnT%?njyTVV)io*{_(s!t`#cnxIX*1-^m&TJ7dm4UZCi=ogA-72Ih>X74bbk-!(0sH|is2irFF?"
    b"UjDhZ;R|+6k$vVDZ31V)CNT%fjZWOPsnU`)bOqWmta3LxI|N&#)|Q`y{?*43dM3c9@Zxnf4Dcm;b559jQ!%f6mtlYm1-4spapzq1"
    b"1f^k|9#7Q8*56Cf6mzwWfy?c;ankz=)_~E2lVn~+o4~3RJq^T(0g5l5m^j$DYuXVH=q%va(utL>yX0+<O-1O|V#g(F=eL%;?rjWX"
    b"Lg!BYoiJL`5AW%%AQC6XOtU5aw)5S(jV2I#Nozb%{r6}wF9;0mzydw9hGVL3c)39)UMew(;YDjM23c#+<KW?<b)ANFcW!7=DP4*y"
    b"-Aov#eabQ25V4O`M?A~iyq(9$AtWY7DTy$cv0?Ck*~WIW1j_@Kvl6aDF>Rqf&Yc)5f<OT{XF+O|ud+?@uR%w>kQ4AJWeP(9vTaF%"
    b"OR5#TEwa0}@M+<*zivx?{!Wld1=+hL`Ca^OA=SfMlx#7Ei=(CJs7|pjK_|5{vOX?A<>PP@Jk~UrI`8{Cp@HS@GRZaa!!qLyn6Alz"
    b"WhQ1Wy!%)Jn>PClBW7)ruK+n3<BafLU?x)raOm$gQAq+1SW+H<&VU6XFlVi^4O(Q$Bfw;``+gB)7ZyVF7Ss5jr##HoK*9<)SZi2e"
    b"Xn<&C%^(7u(c&4@+JwaMEYQBP0oTm~Qiv%^U2OkHNiY1GZiHCopJtyCjl1ukZ9E2$>ClisQtuK4kn=Bfv%ClRE{*YTa?n};oo#=1"
    b"Z!ez5^6tbBNHK2vqPuUpKn)EqJ#ytn1x`;GEq#ZwEqDy{eSc}6*pE)z4%*h+Z3>>hzBALXW$x5fNk#Y^Oy>PtE?Owp>l4Q6W)K<I"
    b"AEPu-bB)ZF>~Hk)f4~oMx$K@SOV*m6=>=q;m%aM8ywYLqth@*<dC+eJEvAv93D3mrP#TN%-bHIK%QTL>rMaLXxj{4@`nHOml}{pw"
    b"Jd7K~^2Y6sUdlu#0swL{$RWWMH}UX7f3f;2M<14{eoT-oJDMJvM0@M}O5L+sE)TR$;fnS39yw-vVObDl(1oI~(%X_;9he%EHELM@"
    b"u=Lo_^JatLPFCEAyuR6~SlA7Isa{{s>-#?sf~l+%=6vk68?Wp&Ku^y-h8Ty1WqwExF1WG54FWzheQVXR@7-o=3=SkG%Gqh&;Ft>n"
    b"=*;+^>k3^R;l?q%4A3<%GT<RR0?i}PTcd6QyEkFLwarkK2#d;j&x^<3_3>SwpDR2*lx5NLEAr{?jJT$aD{FMN$Y;H(5BJQb6EQ#o"
    b"Z0|UHLxuwipSy?qT{(bA;IZCra3~mr-uwjVcGPijtlSkap)qqP!z5LArd3ueh?s15mONM86ynaN*^`3h$nLH+$B*YNm%3Pn_03oQ"
    b"ZlcPFyAq2+;Q%|6W8H^Z@d06r%i~%^_T`ijB?cSX^$iNY)S@sX-!?!yElUb^7_^(Pqu#{=`jsgk3mVqBd=47^g63YH4}nSL->p_C"
    b"HMrnpT)6h<ts^nS)Im{h;wc6O9E7s&yjmEXNR(zJ)o1q|W$FkWbZu!u70Jw@?VNz#GuMpZNAU?Qw^hY!<S2ITUdB4ANY!Nt4uQV>"
    b"G*~S_y-~&{`wTT?=1vBzy|Wc4{_+&94N@dE3ov)db!#ciX2Sc=+pg^9sW#2$KnPJ4H5&Yo!yYur!iH*?18i?e#J+vs`IMh$vujJH"
    b"yE-uwtC|0FP1^K*9ZNpYT*Yjh8+$Au(^RwFT#Y@dmd1CFKU#<c<g!f0>d5ZiACWt$u}5zl-W#>5Rzmf*g!iz#uQanxu&=UrlPCtt"
    b";#<O69od4`6aMdx2{^xaDkI$jA4sBAm1fs|e7bgO#S7LOxlySd?HUKsJhf;1;mlAQ8ydB^0va7x&V3Y8vJ3k)h;rq}i&Nb3GQDhD"
    b"D4!SJ=cJL~{p?_=jsHF&Bd>?KyI!nT?c{%o^s1EaqPgBvN?dtpu&b_@K}3+Rr1=<B6Xq$6dxu7Sw({+x5Vny>J3iFLVudvqGHH$8"
    b"<YPm@<M-`-8H#%N;0lJlRSi$eY<-ZbKQg1T4hJB`Cqx_A;RkN<;JrK^`+V<qxOqNUWk&CHO@RFvNf)n*IqwBwl$NHciI|s%VA?t8"
    b"XNfxiG+V=O3kX=&8@Tq}q}CrE5@RqwrA<XbZ8=cxr?#6!)CHHx*|W9;j2O>R76uPJwFOqC*4&hw>?MXX)KR(#gj}xb-P)VbDY~-p"
    b"{LFqTjr4!gvHX-m)<Y5&$pxPPxnqUo<5iE57tj)^mdrY^2X{h{hHj%!MuP({ga-b=jy(&Z2b?D-hZecY3QY0J7`Lv0b;-ej({i56"
    b"@G=dJ(Sp<)P&kMB?qmm{7BDIC_LW;}fE4O_Jm6=y<h(L1>4zlPL(chaS4I8bO7zw}9?ykV3DTZmi<5U~+3J4vrY2C>=V-JH8}X8)"
    b"2j9@x06|deMTzg)4R=T!Pi`AI1xW}fJI-f`@5%J)7DZYKv`$}KB};c<{S>Yr)vMX-HZ5390U>EB97nA7U5*KN&Eq1WZ-gs`L7A!3"
    b"6vxKUYRw~<#d}v(*4LJiinz+^fx?PTrc{gjsA;7Ul3^do3rkCMGHCe>q-prolu18?dcI%2SbMm%=h7N4((^II`@gZaEfEy&sUNMt"
    b"a@687X|~_%BQi9Aw901q-@wAG@D55+BNGOP=z;Z3Zwugj(!UI9r~_ei=|xQSK)GCySxefEBLuKk(vF&erme_3iTi%P_wGiyh0hN^"
    b";Y<(ZoHN`<7*8kxK;q$DSU~#S;~J2;4k9KwxE!hb?z_eFqyAYxkW?nYK)W3-VEhkx@Kn7wPGbC^eYjB!8B-%$oq0?`rKbEA7v$08"
    b"rD6K7SRX)0H&b0?0v6$U5zetfx=a0YCB?mPcrfAKxMZ7q4vD?6kJ=v2(_2ir8)?OmiAY|(2=9Y#*>UVIXpXAf#ki{*#GYBf?l%y@"
    b"CiJ$1vTw3)o!>9OiQk~^?rOP?KU8FB7(G$s=YY5@PF`sqUPbT^vKaR;Z)R4DQFLjDm0Exy`mv~;Bt+^{_-Skh&q5oQOw`*yiX!k_"
    b"`zn&&#&oP5xA$Q?*2TH^WZKwe9iP>V^OB>>V%&<<Cd6+L-t%&09=RRlf&fJ?pc(Oc)#koA4zO1sEiZq9e3Gn@wc<hA4!Y<LJ#!~^"
    b"ST%y{1Alj;8Z-wNgQ`~Wr;2ATS|%B*7al1-f$P+BQDvSVAGYBMsr5Z&Oz+x13P=%06(xV&8*lmxd^FUA_#t-eevWO@Hb**n{+W0+"
    b"MxqjeMwwfGosY>$?^l))Dgn~tq<jAzlF!0w6skYwkt@9AB+~upTbhHFuJ1LV&DS^O7TcpH2dC~ic~hc4Q_geZ9*jT7C!U*GF%)h_"
    b"jt{T9#p5O<j)+1)xG$KYQJl0vIrtk}F9OH3rWUaaajVV~s;BHIBQnd!HBPHB2qHc8K3h!HK~*-xe02|9(_Yv{ESnF|bQH1Js>qCO"
    b"_0{lOqb6g~yTaD5O0QYUf#H`b^ww+DFV-H-1$?s1+Z^p>5(9$=swtRi?0r0>>W3$$@PI&mjp{j;y$aXb_f8r!zdio}r4{2iOQH5)"
    b"@d~0^M?C3mlOCA>FKmhbxq#`E(`L5OVHv&>I!=!?QIe+o<j=2niU8(73^qKYjj@2w1L$4{%b@R~4io9{gGwn|IZ6X;8i>X_?U;co"
    b"A5Bk3dA83qeT5Aj@BK}QR`Q`16+o%ioyOkeH+J2B(ryGJbi6a;u~0PzcQ;@3SCQGz7Gf2DG=oKqm`v=lou5?Y2I26zScBkT4u&|5"
    b"OO6U351BG<n2$A8FrtwE2ZNd@t|Eu77=PCKE=Q1?wX8<Nw>INKF8H3-eI6vy)mdBE#lI&kd#vB_+kSq}=IW2`jCbyf+{KNbMmAxs"
    b"+Ae<e7Fg%Iz87A^CLb#s5(-G1STuPCylWATj+a!p^YShwdL#_JBnaSqCG*#Vt;Zz2audJv64d1!SQ$kxYd~dvChYCB{-qml@IZIp"
    b"G8weI(T*L7MQzv>pTcb+WstX<1t4Gc`Zb~N%CmNjx@{5qWO|L2KSFa!pS!Z(%C?qUt=z^tB;OsjbkyOc??|}2o~s&wqYYzlLWWa2"
    b"dBRhh38}|kXCgv&k*QeE6O8l=M#aWJsqi-J_WCR0=MLQCBp;3Z(vE|{#qkt?=lizoqP0PWP{L8`6+}jk$@|)WD-2??a*evL@xNI^"
    b"zV(>OTkc;j^{CCWI1Az!GPV64L;LYQu|S9%1PVZ9rTF}LyU<WZSkUT<b=~VwaLw&3yf4+`{VnA3{)O36bVJw)Dp*iH(Uoj5dCr|m"
    b"n4MvXSh;{0N5F#t=w)5S3tKLlc_4|h-QlM(80ETE9aiT&B@*6pfflQt1k0e!!T)WUOML60vs&e94X^fO;*ugseCdOa1efTFKL*tX"
    b"s^v_kT4&azf}ZKOag4%DSA|g03Nz?U>nmP$tTPgA*3tG12S>KgZxt$$GNpPu!SC5KA9pOw)y~onm^ci86b`c$LQ5som*Xr4@d<4|"
    b"bwm`NBDqMZi+z6(_Dw6ritjd3B?foHb99uB=p3a=QMdqfop!01do|ydsYsNGcIdZ8Ht9H#Ib>|FD-tTQn+&k@y=Uyra}KW$^jrgC"
    b"KnYFH{|n2Z@$zN)3Mj83Vk&UH{YM4couDj0x$tZ{dOj*2lYCrRp)Ern4nQoR{ZX!<rRo>3t7yce^&Xm6pULqz))Ac2?YRl(f@DY3"
    b"y~n<n)^UZ_u{<tI+B;ClLO$bm_Zl1z(cF8roAtgJxgg&?0RlcLuRDVBpUxpKEoJWB1pnG01w?F5OYX|s4Do9CzN#%KLmd*JgKj3I"
    b")r$<7Gt;w#{pPNhr6CVUXC;xMDhsnOD#c0y9^lT|ucJM&qM%5od6VX*3reb-?3AFX%ywxOXm{mUFyWoPDVKZetLlwsjQ%*dJuz50"
    b"3a98fZew?%gb-QWb<D!t9BEj!O^frIi3}IeYF>go5?|^SU-(SKBW0l~(SUVw!lbLcD3gE9vCsOiTkA3ZhbNOYHi!r^ri1~*_IU8V"
    b"p!IdlJamG>-8LJt!h3Oc!%uI;ei`E_sr}_2C6dH?Mq9?mee*9+x6~F~)l>=RLv&iU_<FP87`ex7^fgZw(lw*XwSKnJE0TO-%oehU"
    b"q8@A;6|Yjsu8ofiJ0Q7@18`DEH}>s#ztWSzKdV^#N<Sw-j)A<3hi$j-)R<bv%PZheQi1cCK${$_!P4?^_?;6Y{m*`0+3P^1DSyQ$"
    b";*{1$D<^@VUTd_CifCsdD%s}oHx&weX0ZSPiWMb^yzw8ZaP<CrWD=d;8d2RTs)n5AHid9WEF3px5Q&D_a^@2>qSJX$Q%c@=qZz#C"
    b"k>F)2o%;HA^uL%byUI;(kdmHNS(1#*!qIJ4d$slQE=P56t`UKKec;P-RQd^3x*=J%IQ)=`{m=IWKGTK;=`;qKBX*h;_Li{2N7Se#"
    b"Kw94KKyWz-!^isso4Le>csg(?wUSw-g#M3uPl7bBG-X1a2xb&MN;iu;*&!o#dRyMNJ86@Mm^F6~vS`>K%f}btgenmQ`AL%d`<A?K"
    b"ONoh1y%1?3b}B{!mI!2P&>r^Bo-&2BgXhGV_RjdDCuTw7d((klZ#^7FnVg|aIp69fYXD#2T8V()zhuMRiN(S>^o6Cq5HeB@*c_z?"
    b"$!DSRiWkDTMe=FuWPTCYnoj@+Sxo56VO{~BvkO_zW;3rD)(zxMEzqoG89<4KSKilY<2ZyL1&;xhmajRtc^Y25aiT*IV_Ww;^Tmg)"
    b"x2=x0b>|LQsh3Li?`>AMT9r+WU(Dq%OGQQkPqFU$>1MkoaVSL-i`*WlUe9CuX>P+k>LG9}SB7zV)1Q7o{oHf@1zTzt4gU)jgnhhG"
    b"Dkr=v7F)Ez6y&I0E%V#Yh`n1UyD>4Oh4V(%JaGNfpKhOPMjHlSL<SI&qf>a}=XMl4sHXmT*~riL3GlJ9*78Eb0S*xiapaQh@=Ix@"
    b"G#-jYTYr#R|H-sa4#-5Mj1gAB2;QhP&p8W8bWkEF?92M?8Dl$kf9@Q|Ep8-Ze<R@|i2(;_B8^u2dFPR+uRD%THf{`q@8=l_)+Mn("
    b"`M{B1bs8V^$4YESt=)ETErEL2Hw$qAH4x!~?Anh4L2)u$5P{MAfMc_P%gTl%<&W~GtuqU%5N4AB)vnP4PH^XYyV%G`M%i}I4_TYJ"
    b"Ju;pN;#Ct%*dbYZ01xB52bg1wWj2>Z#QSD=%3Bp#qMdwvI8L_bme<>9`6@GkkT0NxctB8va$i)yrfAJlmjWt|L#ROaXn^VC%k68@"
    b"N9(BW!i_Y}8^T#U6W}_|-LI{rSP6hkp_Qrt6iJtbJ)PZL;`0uC2>&XjkjdY^O4Kow^qgA1A_IQ-5siv)9n>DytR2EcjR==eQ<h_{"
    b"UUcO6LRFECP}Wyqrlv7G1SstsEex1x3mFKtHd->4PrO&Tw<+M6dMn=U>I*C>dO9xofmH#+#WVu>FvQ5^QR;wcb{$@ZAq4`b#89>`"
    b"*napJYtfgXL!YS#&o6i<T+)JqV!nPnB&xC)wfm@H**N~g*lT;C4H*w-=$e7g30y@+F+YA9w))v}?na%iob9wM{~oPgej||;?6nQ#"
    b"W7@m+D$RT%v!K<bfMB{oocbqtVGy##S=0od$DaqAZK_+iiVygP=g-ej*4svSR(vS3f6}aOrPUkK)@p-NBU0cKz}(MRTe|XWlon3I"
    b"_ad}pL@(_7swlJLiYFvC;Z;3##IUP|Bit=~f^+TEGrk3NI>pSmgEQ&nqW#i3jS!w%p+vE~s9ax~iG6Q7A}1S4{(b$ZvZq9&u2p>y"
    b"$_7X}{7`r&Rwcd@_oc%DAQf!GJS0@MMKs5cFaMCyyX*BY!M?*eO^(ihIvOz0Q*cmL!Bw~&a59k9AeZEesFY@qj7c>je77e9>da0C"
    b"?@p9wN_^NNM@s3$p2&U|ylhG2#jVF&glFleg$c@>Q(OpknM7C(!Op<#4)K;SjytM9rKq5Am(17lf_JjW>gXpG_7<P_J_Ha%pA6vd"
    b"OyCfWM70W6HiI^gkW5GC%tL~X%fX1%u~Zf0$(S$()f2+)@>xoC$59`_eVB+wl>1B=6BE<A{GBwW#<64XJfZ;uR;%-BwOdp$F>J2c"
    b"50{{aMeN4p9eA5$w0f;R7cgXQce6lbMgCFKM~#;zvUm~f7T6SX(oF%Z07A2I$4w3q*)B{zmc`LJhwPZ5RjJBil(_1{FeDNubZeZ)"
    b"&_1+2j-4YDUxY!@{I?vI>MCwa?t(v-CSK1J5?|leBPe7#i<_b&gM-jINXDb@1DZ2v0IF4qqM>)2vxf1md^oOPrcX={!QenMpLROC"
    b"rgmEX#x3#MRZNuzL&hV_AtA7signR0?PYTK_NRli;MGCh^H>`wW~MO<ZoajEXK&FIjFIyzH2k-|WkUVD1U#ZkG@4vZr3;}Dbj{fg"
    b"rUU4ly_;V&abJ61l=TKRg1X;8q27Car_CQWM7YetkbF4m1;kcH$TLIZE(Qw3@Y5sdV@`HAIlYu}NV@yRHTYsQU{<Ex{$;vT8`|1v"
    b"NYwYS3gv|Mc-hk1FPoP91lxBd80TeK{?nNNm*G^vAuZsU+{<*?e+jU;YAbX)g5OLM`9v>Jo_XJ7->a^3l??&JC3{lzaVN~`wmI)d"
    b"Fic{frak_U5}a=4qV54~I7%iN-u`+O^Di^%ACT)W^_-L?RTRj%t59w@v|sT1Z($h8T~A{0?{i8?2b;pBdCo^INvpatq-I_~>9Fcr"
    b"@wmeox|`H|q_J9h5VWyOn3%Yzamk%QgqA~hDsMi{x4y>T$kYJ?H~1m>7lMmf3?0$mkN@!J7V0v-hv3lK%0K4$e9T+DjuFF^sBMem"
    b"n<hCe<qN0xUE8|2-m!_dlr7i{^{$m2sZT%2#9Z-wmXXyER3=w~^F|+ffJ!wjyPvneyG3zlGy2W%+xobh442~bH<ZSJ4CZ@vA!f0s"
    b"oYqLXdV_(LXWuG|Ymba8SZl_+SLY*+bf0pW{fuoBhmKQLRs{6@fROK5g|!`ZuSou<)V|wq{kdRUUt}>lxuAhAhQ~bIrC{3=-~;Ey"
    b"sjJ2O)|hte#>Y@I*u5RI5h{#?{>oM-`UwaUcSE|O-jhTJ=#ZW%ozja8b~!%%MM3R}rfAl_8Jm}rLpI2LoLpvZ06fNR?Jfvbq#&TV"
    b"@0M+2Z&2{a4az&?FUn_KXBc83hkNoNxczVIs|(_DD;gzi<E?5s=F1SOi`Zi6Zz4DaM&yoKQUh=c9)jL+dJD^Nko0-KCGlJ116=?$"
    b"yf;9<NpNR2q%#RIf^3;oLYAE=kGUE?^6U?3&Nrn;v?W7Up{xn|ae!lXAgG3XNE|h*$F7g4ve>+~?G>GK+Xi<VXGB~_V>*T@fmok|"
    b"{^e1CuuBFxo?W&8Rjd9y_Xr0lpZO9afPqsg71EnNi=F~csh_2lxVJm+zr!u~*24sYRbfj!*o>B!GjhXWVvEt&j;Ki*d4MSJV_0bC"
    b"L@fyejZAGG_bu~t>%}gp#ce+_%#kaQ@0<fS?@;Bmb=x|{wPr_jO%h+9CrVt>8e>o@fUZwFG1t-e%HTczP_|g@i#$n6BeQ}UKA>xu"
    b"Yr<Mi^<7BZy`KD;=+K+1oU~6B0R8Y_QGuiAvvSgIC`@I*MYgz<?cFk$mnG%B3mI#h6Km{e@(gG)2yg|TIG9#}>ozfc4JjXH_^8wh"
    b"EeXW_XO>wBqTU?M_i<_(y$R*q#=MSWPnZ_uH_|h!`<5^6^WGO6?5!hii03?7^2rrO!Dm4D*&pbe^;44bgXzzLQk8DEEoszIEG168"
    b"(FI#E+aH-p;@yS-yeyu2NKE+L&~ehSU310OEq{li7Sj;N6OJnr`;*iuUa0%*@BD^|$rqsYPg_U6e+eD@-iZ)$O!=@3rS3gB9B~m>"
    b"ea@^B14-%(sJi4dL6L*pU3d61rrc{{utET@t8bqa+_+zErfTjItz_}hC9!=K4Vz2E(8LD2`4R)%!LCj12~SJiPJOdqtHSmY*D_kK"
    b"2V=gERVn-=JN55zp0_W52j*)P4|9^??7fRW<g^%W8@-|$J9d*`@w?wrA{cnA(d9aoMyJn=`f15tW|P12=*<|TJw)OZdm9sUk4+MV"
    b"TnB!Ov<o+F?HTeK$9M+Q{GmxQ*Zi7pct%J;VwLe^;pI#oG95v@qMQ<0{hZKDI81#-<O8GlybQCf^ws`vE-x4EV~~=ulb`%VxyvrK"
    b"K@b*hk-w4K^b0O;<6*nA4#?_sP?uHx$KNO^(ZhD({TBHurUGB|`oq5(L1%=K@?TmxM;5s>=Z{r`j~NG&zj1NuI>(oyByg0~HxxmP"
    b"`eTcAeqD~XtzZ7FSYL{bZ&d7Ds@X{!KOlO^z1<C*DLP)LnzUND8l@N-iP}H|iEk8Iu7ms#wOhf;-@TJW2@VevtA*ZT+ttvDs~iW)"
    b"^lv*SL)}8~A#fPutW`n|V+T0S{eP)N;$>dxRx(7AdUJtvhW?gtMXGufprId2#1q`(CotYFYn!&HqEp^o*7D0htrU0pFZjH>fsB4V"
    b"Q+3oo3=XtZ%b%!1{Am12?si@<iT}O9mKs0H(nxP*hM?sc^;U@3m?))&)txpflvzy!{0d=PHr*w@1dSZHmA<N7W>&BDVqivlKtZE{"
    b"(o@NM*x@~G(lZ{8`O^v^M`Ws&uswa-^Z@z$ri?>mTA6#CfPEmX42pF17*|*nJEznR#-Sy`2wCQO+unP><gW^^J!g(FG7JP_6h2lF"
    b"R*WMdNJcN@elFbc0ur!6;lc%@d9yejyS+`;$k5N5@s3)_4#9K2sZX*l(_&J#YlcYpH)tx)Wax{8P$6qE44MHZv2{YEA#7rg;?Zmm"
    b"eq^Z<3O{&lTs}KgT~u&KMbTv(Gt&nCkVD5CcNus`bZJ7mV6)iDZ6F1TBa$77e73mEC%>k7y1qt-49l_iz&)yMR?U*|#fcWM`h8Dm"
    b"!V=>tL{EqN9s^vcjYZ;~yL~d7x?NnP%YEi4GUxMxvshjMg<ib`V_vny)T7S22zR2ncyqWWlN4_vIKiHX|6^5Vx9<!A_CULg4VNe)"
    b"Z^ga3ou<{78D8JYzqjm?)Dhp`XDF&qWTHuA#W8~PN$7i3p&tLqNZphW<H)1sHN9=tWkzlhn82zSQSVMWX4fKwJt9vxc0lbto7>*q"
    b"+=g5tWrq&AH(ONM_7iAY0l%;X-LSqxZ91@$n(VUFi~K8I)*4H0EXpg{Lo@;aZ=QR2_k^h8%P;dw$G-J|rT58sTmu2nqJmBE7VbzX"
    b"cdF+>n$FL#>y-vbwd<s#y@4OV%7QD;Nc;-)bfUpa$25RF5%NmVl9Vq>CXZ=Y&%Xv%b3$m9Iijcu-oLwEFL|v$w*Jcs>28#L&SiM$"
    b"MjWK7*v1Pjj#W*V@J*S42NQF58!8rIwZ-DaP~I>LlicKPRr!_Eo)%(8PCt0<iR)#%n45|j35KoVpL`di93gzq+S;EiXsW`(y*5XU"
    b"5-=0Et~2gIq(!^#IoI6ACk4pw0Nk9UTyx?j#z?Lb!DBRQ?Bqub7kYOIiYtdr$&&bhqAPO^;Hr92mhYXuNnD_zA9D;*g}=U~|HUP+"
    b"&;EKO6?_nowDHzsI->)@Qz8+*H_SmL=bAb>A5X7uEdx1Pe}O@|P(2#cDtwZl`#23UzPh3Lz6o6ZqLBIwMkOkGttbjlR^*UQWHpc~"
    b"eyT0~E#a$v<+pbL;-IIN%CCr$BP5UAA_>788B2EEJv!?rYHq*@!;ykQJ_<?N{AO{*u1+q1Wl6%4?d(YU$VgGCRt~6NG5>vwh}Vz?"
    b"I6`jISg~fmUlG)kTu(&OJBuB0lIIp2V-nM`mE~U3oH`~ez%<;b>;->UI_ndO@HzPn0El^w6`9a5O`CE$c}*G*b=mbXq#R|cKkYaM"
    b"w{ZI4Kh>g|R-IFn!)AQVvHZho{5XaBwboiz1cvpmzVk4#%rZ9;qE>~Lg)?RpvB(ShEMbz&Q2|I`KEjlR{QIUdR$fd}GVge~i3K+P"
    b"&UD3CU~CJLv|caC1@v@SsT~p=K3v<|g6)ysVm?Be)}wb7QU8`iNTB~_U59UvE@fjMFfwYrALxl=$Vs?5f7RJ$jBLCIBfDXt!poG@"
    b"XvF1~^9Bwuek5R0od#*hf(+**zHIsrpEg$s!X^wrP62qOI$8JX&G2%bW$&TyF4>Tkml*FG&4acq4Jyc^_LT6<mZ?GsEfoBZ@?+(w"
    b"2)u2=b2|-M&sqMge}I-rwltAwESQUmoZA0tK6t&yMCn-f7~&mBfscSlGJ~3D9$Dr5&IbDqF)&S^V%ec~656;DdWGvHHoZEm5Eo>%"
    b"c+J(+8Y*@c+lo+Fn!xO^FW6?N*#l+8`6j??LqBaAR4;M=3UZ12z)bbpuC&D)_@`k$WP%bgSEPhyhxs%eo0UhlgxGAC(!BB&=@-yG"
    b"dl1lzIhd%de?iTKo#lgkA~KXsG>SQx&A1DV%1sw3HRKuHJ;j1AF@(itTt_N|7Fh8#(eh!`H~PGR4@w%ItvW9vXVO-`lq7!Z6^6vB"
    b"mi%{Gh?4CCD{=v&j~aAD^<<S?VKQy~q5Qp@wrua*uTzcPz#yM^D2AD{oHEO8;K&kMU%103iP*DwYsWr^4cdGRF)ql%VeF)r8HqQ3"
    b"(q5sHnX@w3Wm@X7oYJhUZ{EzB@q2%qU`DKLV6ie1JS0ehFI{%b9|+0UbI>WJYz60-yR6|bAs<IG(C0F{Ok{gl9SI>vr+5LI)iO$@"
    b"694yT(e9Vgzw*S|(XN{_+P;7k=RvK6V!|1OiV);j`<#TR4(9xT-R6T)m^I84<d?vcJ=pu%X6R$-RwRfQ$yNm@J{??V@mT3;bu(x`"
    b"r~21~9uK|$1vmZ{iq7bkr)Jx1sN*ip0t$zgoB?{)zvn2IXEJ2|Bp~sppmgtO$;5DX2w!Lo!pGWt>c_u0`au1&Z!-Hft&lC-y#gu1"
    b"JNZbI4KA#spUj<shx{ZT9Z5K|ECREV|9t+k)}eQYaE@WC{M*Tsv;C@*xTI3^rFPfw<Jpd~jWf|BryO8WS~T8M5N&Zj8`O5NM!Fc>"
    b"<^s))d@UMm)gm3`(kYp96(QQQ4^gB}uHMh%+~D~CVM?SsvE-3~+eJF?Gy=j8mqE}eT6m)4D|W4(wlX-kF|U|qG`=Ztr<|1^>=c9+"
    b"{Iy&|67TBsW*g4f+6(S;XP>3;DcR;@mNo^L^fZjY#G>q<otdc{GTgo`Hd8a3mB42NYs)M*Uakj|J1CVIiqo6zz*e~y;fXY{Vg@>I"
    b"6J<vAe<`5sums#Z`wGC_QpFuqg*tA7WPpw1>}c}%@0M2K*}rS$r0n%GG5P=#R@?NlC7s8?Q~@8c+PVhxy+i>)+}URmlFt*-bBV|B"
    b"kLO?PmaGEC>e6*Yqo9xzv4t6=IOhGI@2Axpou+9EF$XXhBK8W5wr4ACi^xVeT-m^5k9@m^2MTAz$?i+_<<+K1qBve7Z0EG@qE7C$"
    b"#(tw7B{?@SS%-DF(?<O}AHn#8B5enMKcMI_V-Zb9^ZYX*jg=J;6bJ64=QV`**_M9h{uzzJ<0#|f5klMnKH;JL3gZOuQBXx&I77lU"
    b"5Gc9D{xuE}H!3F^QhF)U8X=F>G<litIp5i;X_XEJuGNl2ucoM=DES*k9&0?}#LF2H15XmOX5khX_b;lJCPuaWqqE<*9&G6<E&@Jf"
    b"m;SKo{T2@rJkb>y0?4gojWG}<6LAPUKFVq=f=%q0H`AxeRubhb!x|2g#aGk65Ghs8_u^n=nP=2xemsVU(f~lk_s?J;JPpB!q7P3h"
    b"ZGTIkBch{2vm1H@pvN0i+j*dmt-8(XTD<y;JCbMCH@_vnYCh<Y<b(6F&YA`w{03>?rnV~deHBm5l;QugUYaUh+POEN@`<4dY|G!f"
    b"F!o#0JF1KifB54d4WSe;{-!bYjwcxe+%18Jez$&@8qeWR@s72YJQ*TwJ+A>|L+|3?hs>I2#}JQqy)RYrnEr$(7tS?<UQI&l&{^=s"
    b"b;j-28>*9H(fs2AI>Zi1Z%mWT7IZ=b>j)9+9@ZLb0Cd3J2WY$7m4MgwVR2GW-s&K<6Adt2;Se$mj89Nf2osZf&oJd98<I_CR_SKl"
    b"Vew?{^z3B!;s140rqb;T>e(|g^sn$0w5V_bA%S-6c8r0Mnyv8FPyT5F2f`ogx%Y0JR|>}R=a()?Ncs7n#rUV$fH$6Gq<j!3c-MNm"
    b"&W%p!I0Im1MKtKr$Vz>b0~W*)7WG>8V5cUcxhfxBl&RJaIjoV3J~gShs^Y4kh)GA?(eGnJMmpCHrC;FDU@7`O=<DA6!&Vza-(z%E"
    b"M5xFEby<(C-FZ_}s8EW`Z!}i&%-%*fWFg9y2(r*aVq0)9P{}K5{bmw`G-0LlGy#c|3|vA1Q;4H>h*<cw{N~f*!yVfz7A8{VyY+Fw"
    b"??02~0Si+^jms@$fYf(IL9JYgis=7qa8878hE|ZVl)6rK*#85g?+vqUh=<x)wkT|pc+K=?GL#N?yAkr4n3ZUd&C0lh6vNc-EHWA9"
    b"1vd*Yuf|i^p@$g4(bkecM`8}fo#Mx)8-4Sq7f?Qn7KtDN3dW^<5GLcWRJh>AuPnA>w{8i~K7OtT0^4p|Acnx1K_l-~ep7aG(YIJU"
    b"=Qb#7qo$4fN<h%G{pe!k?mupw27Psfjm5KL5!FMX0unvP!X260V?2w81FMceO)8x68?CAy_B-T7<)d<V^7Yc{J)NnRFj2G&`8oQk"
    b"vDz6(G(${M;G7@ud*bY=f%t`Uyh%hJ{b0t)Lz+UbwzyPZr0hCoY*G)XP9wTtJahq#UHd6=6Hixr#mOLYUE&<;U>;z-C4d~X^Ph4f"
    b"`k6txrtDbhVVVY^B2{t<u)lj<PnILiNDtPOfGdX!3nO7_J0cw-#_0~Bvca6w<Lo^qJP9E*as}taWpW$hHScMmx6uoS3M=TYk1!<K"
    b"(7kye=p+TPIML{=kh07d?@ee?8mDZ#*n6c)lXt1z5<2T{7)YmSXrglIfIDZd=e!7$m|&^LsFKBfH7qoOvkTz;ZB4EhwU3EOZp<x1"
    b"ioGV_llaFJ9TeLzE*xvGZilyjG1l9RnK7>P6WL`9Y}olfc1JglX~h9>2cIfqY*Ep3X(gN;*|k-OBgn-#ka!5{EoA9h($Z0&|55@~"
    b"q|4ndEy1W`bCRCM$p@=Y?IZ~miuQMkqWI0rYfZV9Dftads#anF9P|CU-3RxgLE2)TWsU5@qOpE(x*-+<a172ETf5e+n1jpJjGMLz"
    b"N#>6UDh2|Jh}v@+kkFJ+cjrcvSdv2UqG&=<tHTKF>|cgy+zispa?<f-Aw79+A6eW!bGTS{6^mXkvAd2jE^HH<O97@MS-0OkH9S%?"
    b"lx<5uk3$*7uC<fHjJW0_F@EWC302oXCz6DIUB_y-JXqL|#}Mv#9ojUK8_E4JEPZ>qsLv=pG)i)3DOr&ugt%}r7U&08?5%aDUX%1E"
    b"hb{8gi{1d+!fEf{#%2t()F5N~vqflK1?7iT$qNiv3WO#mldfmpxFrky)6fWA83q!?n#ZXK9+ML!J!6*YO;69rDh@}iZ;A_Ym?~-Q"
    b"Gveu}d_LQ%bC<uxS$+ugz8TK{L+HTrHCrV+csfgg&=#P1qhgg1_%;|%0J!*9G=vTAIhyge6_~tQamH5?kYH+qlV<_pYy@CiiXiok"
    b"PpfY(NE=0_{u6#%%ltjxBdS~NG6#x4qLV3NZ5iQap*ZXWbz(Nr%U4U|XKe4>P9@=2ku;3cNLzA-LwD+0z_d+_cyRHlhzIX%63Bl_"
    b"18_*zQ9$aY|Ldr_`-$h!33(a*h^Cej(p@i(1FMv`RilrjKGqFCC%dIe19PlPN`>X3b9jc5^L*j6CR1>6C>Ksc0+dS^qdw<wZ51WW"
    b"CY;7#x%`&_YW=sx?q|fPMboP6E%cF|HdI5fM)z2;3XWS(g?R6^S`n{{jglsuk*Afky>G(h-be74E+NSQc**iE#PEliBBx$+N1rUO"
    b"-p57Wpug+kL7aBA^(0T{GVj%Fq)$f3vMNnwi66{pIDe_bPWc^hA32zg9I(XM>1>nxkvoUz*Q5<Y$Yj-zU24IN;<*YZ=GFhoGn}$t"
    b"{dZB^ab@KHcZM*eKR`Lf*?v00$x;wR329nJQm_BWt`Li{A6$R2lbIc~XfR|>Xe=9dt>6BR;VPG`f;VvnaEM9E;P|ros;(=9s!RdX"
    b"G8x(I4hIAvTCQ7Iwt#j#UsBoZne??d93qY{u6(f`?R$f`btp<j5O$oGbQ6YtWgoM(oTHL+s`FB#WuQeG@XGm5H0MzExmvZF;v`-w"
    b";^y+YN*T`@re<JkO<$VIQlTc`2r{PB4xBj^hBULjL`anTrJVT}<53VKiYGqG&w#~lT?=nbP$9w|3R1w%ISVM+ilO#;0nQagclWNV"
    b"%+6&S2=2ietcg+h7+)|U=L%;y{X+k@oWCwDe1gTWw>TZ-fe`sVDHkYZMDH`hGRQB5Sx;DE_4(m}Wg4^t<IUk98m<+RY-+zYXZyj("
    b"#YN2dwpO$fO>#o6p3Q7S+&^E2smZpfIXUtu?+d+X+I|<c#mxzFP+ADi=!@M~M2TBtC(M*Ip$?fS-&|69grf>u<<ye7quBNQ4hkVb"
    b"ArQ#+l|-2meF#Irjo-pqd+bl+r0v#BiliJqFQF)5N>GQ&Vv|ZuF~)Z22aGcZ3z@8NmE=KjzDnx$oFCACZ8KZxE=-4}w{h8(5@v5m"
    b";4BDvaFsqcI2EB}Hb%fcLCicq6Io`?Wmh;r7TiLoIBi$@3+Ut-X$!-PjzxlZB6NCZQ8tN<5Rr9*UW{{;yJB6RD<Tsku(WZH*Z4ya"
    b"{wt-IS6(b3O{X8uh`xW#J$GgK@ic=!RM#Y+FO1$(SrKEGLNLbTZl9#JaVb7ZXdP?)m$Z&^Du{8L-ApsCABbOY9v$npk2HB&;&brs"
    b"(N2nb_|gHAXE6T<;^nscoTqs%BbS>Fwn9xe_)G0REV@zP?w`_T=g^OV*C&BP6}t~&ZkGyfKS&M(^d@WjV6F(gZodODaflLu3Xi3L"
    b"CxeKdQam2=9&Qs~;8&z5GUa0Fsx0p<SlhV+#T%Ommlj{W=2+*RS%-4%u>*D&_Wrn??5sBbPF+AfmvT%I6@M*L$@9jB59x<)11~kg"
    b"muG}FS%pTafZcx7?!uEUD2~f1xa{I1Z%9Uu3m#IBRrBl<CTL$*E7Bxn)fe)YuIHPzdwWF3Nm<*$j+&AP^+jZuuWo{e_i9U21&<O1"
    b"(c2L5jkOdu5c8p=s^G^mSp{8$z2lVqTRj}Y#s1p)U0drGidfM;<>ZP^I}PDL3N$25TdCdq@q5)X70g*2NiD3L{E&okv-*FHIZ#We"
    b"0ghg0O!E4WNthC>|F%ONXD2cSEvSs)1T)iuaip<!D3*U?2t)UQo3Wqzo$vY*v3}j>jm*Hv<Q&Vcfs{UnhTlyJ=xt@4gYOn|2_82h"
    b"kU$9^9_I9W(Y|}lg3pF-#Id3u!2EUrHbFDiYA91>y+juDiU?r7h+hlUsrcLy3aPs{>v{&x_%O{_e7dWA!^&yhjlamUYiWc|dAm)j"
    b"n?t2d{Z$4jmnV4@RQi>*5qTE)!qTs%=q<K4_T~5&h9P^sd7_BBNFSHqwui!6Qqoq_1jS8$l^Dj+K(eu+y(nyIXE!gHOti>B|BpTe"
    b"VV(aOHVXHL7b_M@b@<*@aW4mUv#x25H$YptyruTfD8zLZAT9eQU)%OVE%@R~$3{xvUO^<~V5(r5m#u{xis7Y7B{YuLYgPfln_{tq"
    b"OZry{zd#JuQSVVluYzgDTI@)cSOBWfE8w$q?x}qo?4Nw5U1suTFZvWeNX)(1Qo%hGP1iR9-aS;T(p9)%RU-a-01d)p;g)OV!cs`O"
    b"4};;ncq51*)nYsGt_D*KUfaObpAyMTH;7#F$((I8WvgCO^P_`C%ei3xfm&!a!7)sr@e<U4QKAux<m**OGLLs|e=hdBq@UE)dz>RM"
    b"ID)w|G2E2Qcxd&zbS8&s`Crdy`3P!(&zOO{41hgcVQ}+7S|b2qRXJe(Q_cN^3>oa?nYL|bxqTX>?PL=tXg0Ig;}s!C<WcdUwvm^V"
    b"B}Vmy{cK9}PqMLiYoWbu_8+}ut3@?I40M0v6+^Z3u!SNY?`7yPtZQ_VG(KybSls8CYQ&eRK3;|Qosov|54Uqg(dT-_gpLHx&W9?r"
    b">epUs5Cb|l=5v$conYbnK(IODVgVPv@l75?$xtvdO(F0cr8V+-Nm`PYiJ}EZnQAmoB=VZ?8$#i;h1imK`!4pGeCHs3iY~hi(x1!I"
    b"Hy@Y21p-~~j4H~mQ{Cxjr{#vTyKcY|$05G_h3}WZ8}kV5m7Xsr>Hn_JZ=VEHG)8N#^x6_aW6~Ch6zy?Xf@e-yDvL9zJL|aE2^_Z`"
    b"#Lsjgu(tqxOSIHqVK7rL-Lz>-KK@1``?@BcYx_&LJMx=u=ytMVIe5D7sq@9)^Exnz2_6e??o}I;K%gNudo%>Zmegua!ByWg^ls%{"
    b"A&rA-5yc#uK>`aEw(;(DN!If%J^x6XYw#n>!rrXC7C?exd2SO45rVz;`ToswQ-&;HEhsXlpq{2z_Tdry>mpc)5h-!o<w1jqFM6}v"
    b"^N*MhO$Pxg9l(hhd{$Quj&3Fbgku%;S3<t)q2%JHi17MlbUhvre!Z-M@FOL3slh+tt=wJX|Dsk05bpz_Y26v>HZlY%S-<iG3S%>+"
    b"sx|jS=pTZ?x%qnr=HJUuq~6Wu?tDubDvn;djpDVepWGHKp-^vjle+xl<N!E-dQ$a@;#wGtgT~JT6+1<T8c(<R+P_m_D@NhdwsNd5"
    b"00fBOcy_jQ77|?#bCo>k67Zdv87bEKNFsN97N<=631p|ta!$Iij^kVT<Dv^xc&5TxT{cyjI#6~T%@A2!&sQgbaI)F#%E<LuxiW@?"
    b")*_Iita<E>zK8^{MK2pSgoO|C-Pis-x`=Y2{!J-JEp=rXfNc0A;lH}m;8qvfM&Cc9a8!!TA|zi;WQL}=Ap%+T=)0CA2NkTpvooiy"
    b"H*n_%{`@}oF&F;!vzxAIRTf{x0a?h@s;%<##IrdlO2LhVQIKwmYk&IZFMZ6kq(q8=0&+lPT&A>H%GQ}1fvN9O=N)wXd8Qm!amE&~"
    b"zvNyLe!5Il#XefVu>7Q?Bl==nGzsbH;6dI}y*Zg+zTa$-Knko$1xZsDYwcym6YEvoi2xXgRQ@pkq;&5h^HY&JKUa>hr)!@!9mmI0"
    b"!W&MF-<>Z|M#5+nTUCC=D7ZKKH|T0lqu7EMDIT9^D^<RE<3Ga<$fE{wqk^4TR}+ICNhK^(%7-{pnabO0grKG7<e$^Fb!dzI;E+Uq"
    b"GX{ehLq26{)UH}3m?J4yj9C)cX3>v%y?ov@4)yeNr-^>X&G5mWSKqxjL{`O-Q~qinauT4V_tU}-2>44WG$*-KPQ41bKZTx}O*{qp"
    b">irj`DyJYq0aVKS@+KAg`#--i1||bQCgF3XdGjc<i_F(4kA(RsYtJ*u3uZQ2L%>}Y{`^lJT4p{<zZZ|G5|P=TwG=%&CI;f7cJkTG"
    b"Bb&vaQ3H*ZL#3p;h<gyCGXg|-3l<i?fdY6HqErPa$~8P39N8cC&ev)jFA|Qd%J<5|bjKXYkGfg394}c8<_j)1VIweq#-_;D+-GxH"
    b"Du&9rhEo4w&C6+IGQIt{FG83iBWne~ItA|$C^l@C#C?332GXh<%9K6CMDPn~weXQgIOdA5RdBp$V?7#Z%?qW*`#if7659?GijX;T"
    b"6xh4N-sjZ#TsHqw$&W1+THg7>Go-`u-C1z#Zoyk%<$kx#lq~`WBlltpibG0q&{Pj%epwPqE60|(vgVf81jj~*X3$~Ya<C&gA%;*Q"
    b"7M1(YSg0SWMs!(^S>8vH?Rx&?ORx{MMqfCrv$>+JM^Ef{d8DC&36bAHV$|OW$&;^9We8mrx2l5zAJ;!Z^xzH%s+-M`qI-sIGQ#mN"
    b"(^bA-alFa^G>0$6hGDJjAa$ov?Jk*ItuWNIaA3oUltRMvZ{Zq8yR|t_@X*bHNmo6K0P1@NrC#TXzWrk7aXb8OLHx}}NkXswHcV{}"
    b"M^g;C3e#6c$qR*ESkP{-$7@R*s7U7xWj`=WeWOWO=v5(8mmxx<8&8Iry_4+Jsg0z`S}-!3vxjC;A}&va(w-661f2U2^D8N6BMupg"
    b"@RCQk2e+C<v~|UhO=WbF&k}?cL*5bTQ-DlujaC%lWckZp%0o5R<$tQ{G%e%pUMR@wHPW)>yC7dcEhu3M)`>lrMVtiFgsd9gWghEp"
    b"NMdf~bj{}rg<Au^Av7=ib<(r=FPcyycTf+RE^<qq<i|)2eY%G27%v+~#32}X5_b$+&VCs8Jo4MEU!svJy?7Q*-1dmn7BDE4!n0sV"
    b"OWFfZMl0fB`}PLcZ9ki9*SesekbO1dFwZ{LjXtQlONY-fzcj&B3WAd!!_Vqi1ZijD7Gt^8D{cXnw5x!AT?Vtd81`j3dC(+Iq3KS~"
    b"iVP(Y?l+~&0H#8Vx*<rG+E8a}EgQX<nkR%8!;fW&&n}z3+eEpX6Y2#wz7}`0iZoiI7L<RMM+Rj4kPP7?<rr|^o%^&T;?1u^UEYGC"
    b"9)x3?=GeqyAfdXlEhzDeBoN41h^JU?&(zGKh^O<Vq8q#}UAu~hK7~}J6LCa*8umz(_fWW0S$5FzO7sWx)Ows}o<EO~u`FAkwut?+"
    b"X7|+%2)ikM&4@BoZk)No_SktrOvsjjO_?p3?BDpmSWEqNu2b?nUYeK$$)~^<lLucqwY54{YjK>#46;?w<t`?m;yR$!d1`PV)+qek"
    b"rvi;Pk<XD6(%Hrw+_fe=FsJTgn|sDSa@Mp>i4iAURP~!F)-=h$dGt~rJ6XPo^O|rn%Q2YS^TIIp!aE7yC>}mixwD)C<`~sP3;OBL"
    b"f=BuH2OM%lf!X^Xd#J-?wl|U+3yhZ3oQauVJFf+FkfhE|iO`a6Y!&xGr(u9Zo9p&NLVhXL`s_McHdMr#KLZ^nX(5mCHJgNQ+^149"
    b"#gn)N$hEzUar+^mBbkTJX!(rF&15M<fK_E))?9+w?AI#`?FB5c0S2>KY%SQF-@2f6)ieO6j@kg#f6ydz>i|!A;TlWLXSOFu+4XHS"
    b"JO+^`5Wb_3wz2N2d1g02UqgO0yOZ&UBMw^Q1h9w7r=^d+Qsb`-A8B0|;AF@w<5Wq`UG&oBT%m#AKJkOXnL_ehi4-k;&IDAK-P}Z^"
    b"vGORZNuR|bO#X87OS!?)zIs%D&qRM%9PaVf&Se0;DX`LK14-En2Wd3oI}}Es<5e^bS}L_(JL_Ixe|JX+=Ch*pVRIIWpHz{m>|n4x"
    b"HUe}e@FmZ*qR`NXBoYTHEg4srd5uG|eAd9p)FO`eCyiP!v&?gs4l6J&tYNML_w3RceO-yi%Z~SZcodHQ?fy7aCO7yhlz#G5@p6bR"
    b"OGk%E_(A(z@7$~Uiv|>?z5<6pN3U!o4L5Zi@4y#>24Ro^mL$|ort>QS!ij<k>dLsrtVPsE^$mr3;c$&rS}MHKF)M9@f7cS;RNjBV"
    b"<`lB@M3*?09`D}}T=<V2m3~Di(0rc!O=$y(bo!u(5`4=5W<6hHa|{dn0FAq4lIn2iLfJ(rqW*5$i|u8|-*Qs1s8&*RFQGPf6F*Zl"
    b"52wJ~rV&3sg(*A;3T#CJ$Xt&GPmQun-8%yt2J{*n>noxqWXmVuPS{n<H+Nwx>jcxyP@z|x<t&!mK1qX<4x^ff`rl97ghTaD+)D6y"
    b"1)>gu)<tuAIs=TDNWC|96h1f|g)Fjdq&|gWaW!BbSOp%;lTqccT<mag7Th&_p>oJ`(bG3^tkd%`d(Ezmur*{KVlNWM`ir+lli)li"
    b"xvi_WjAXfHI#;nyE+a832ISu<)U}aDH`VM9><mn+=+=cCQ<iz#Q7P57&Mx!~)lYg27oREn4Yb$qb&7-$q7pmd{p)nh-@8#!ItX)g"
    b"Q3<bOhBlWlpL;cABedaMOVU?2sP0Y4aEeeJAEL1=jiQ~@^|8j$r#t*M_56NPb|7U$)y~blGJ?AXfm}*h;fbN!;jN}_)*jF&v5-9a"
    b";IpZ@&9%8eVDeK~MH_oh{nYHq+$CkUQn{eUMY*IW>UEUR3h0Cq+5}Y1b3H&Qqbq8{BT1`Y0Nf#{A~bjL3MA1fl+5xOJ5Gjf<miM%"
    b"z1V!69-pLzW&?e5ItztpTL9!qB*-xh#ns$8ZyCjCFFynK2Yt--BH{QX?BLU@c-91u9^Q)q)o3_;t_BDT95k(?ZY*a}05?rgr#fPP"
    b"&uO+;-DD^uJcB*rmw}QjrBs4UvDDPU>+MFaT$wuGcR^{S09P^CfxK04B8bRZQqHFg#EJC|Pyl?%CTmT7@FP~$``>N<=f?v#C$q9U"
    b"5|i<hw})e3{gwWt=Bw79r?+bXD}BH1Y%n72%sZ!G)sJFFFMP6|b6+BVFe!}b0|G!N&u1TjC6-X69P<00&V|w1PGCpd^mWg0tLO)t"
    b"nqub<Iuj0wKuySI8Hy*UasSfN!>hC$QCWcG-1tX*z+}S4^DnY0co8b6(8!hel_M(AG|*zDAh56Qg8ok-&#z^`!=TEoy}>5`l2zR`"
    b"i`--9co3OsD+h?6y}}uJCe~`<Ph9zY%CG#|xFLC8MKw%fg{|bs9aA~%N*0u2ZjF;NmgIy(v-u7A##ir#GO6ujNH~N}Z<WFy#E0|9"
    b"X!c?4XI%MOJu3NPUhaN^^ZF6lSelLo0<3)WCd=N!j{ee@kBU3bzu!ocZ#!ec_3|5Qoet3gve#rt2INZwC1DrEc`?JVelL}K{_ESf"
    b"U%NQd!N<3@zeuQYOHIp$n}ee2%T7O&(0xn&HIUcJ4=3gnQX0s&VOHl5H*$(Pc-orji(H8^IRbvd=(n%zL!e^{4%Zd%&^KHT>n9x5"
    b"iLD?u2+g_qgi??W4giKi=MZ9o8vtgbWuajGEjsla0_AG=Y_Td`zGwQlGZ;n$0V}v#o+S#Xh4`YacfB}A42sY0{syvE%{*&PxQ{4q"
    b"d+LO#r>q2)22a&t@%$u)vSn4Edj)d@4JayM^5AP$tj{A+uy0A~<|EX9JfRA~N?(Sa(2CJElU|B#Q3OJP=(PjUS9Z#E)TxIu)($dg"
    b"USmdN9x2^4Yv4(^%lkCvs!y5w#<KoNE!i)Br>3M<<U1}5L)z_ShEu>do>p_x27#@iJZGK!x0GtLJv(E=0y@Cy7WYu)D|z3_oV3)<"
    b"8+vLfs5yvc&8!_$8ig_25Ug+#k7B}isz1+Q%sl4s$v@phPfsaPr&pswI4o*XeR)*Gm!RMAy2v<0+ojLf0>U7C{YHKnuV<UKgmmQd"
    b"u)tbEt!PVX-r1;^`h{I5g42Rsq-$mM;VQioNiUC_$p411d3wFlrtq;j=6#mfN+f@heZ;@-#X$lRw^H^Z6qnIY4p}B~a{$MSO67M("
    b"qh|6H&1-;UF$lTmGmhxKMI)H}D*S$rltB!n@RP0fpd7eQPpnsOJbkzWDP)Jb!IM)O0{&l{n9U-QG;x*hIt%IE)UA}dP0guRV&Xm="
    b"Dc%M;hdgrh89sp|Aq7^jtZm$abZffoX|@YP%`@>m<hm#{0IN1G8I9<<RZ1<sF(EEAyQ^#OO7TOn&=VHiyH+Tx+$hEc2HB5vNv-GO"
    b"<4u9W-~Vi>*FT}{)dUeE3<$l=w5!i{wxI=7j$<(&6e#Ku25CM$q6ih2XWhFl%#*6g|GPQ|5b#q%x6?IJCdy(qGr?>~0kZbbxMHDl"
    b"dKgnt4Fo6t`OsK2f8;iIuMEF5x3hl4K~p3M2SRl2?JaXvht%`Kfu@<Ox*eWC1@wx=hw)VQjv45$e&fyIs>QgTKl7RLtRV1AbQ!V8"
    b"r_B>;em#zh`P8l5_-b_(#$$))w3fVD>W%#h8nGY~xN^R^m*hlVu(Dkq%*50(4AJCA$G?+|zbgCqNH^%-q<l(L9YzlHm+m|)6+mvK"
    b"<tH2gPoqM>KMW1Z6{KUvV{c`4sq6IMKS|^oMslZunB?y{53q`9xY{V62L!wiGwT{dy%31-jf(8LJ4N?>D*<jLIzSB~=!XocF@|&r"
    b"fQozfD#S;up1R5Ml;0ObWy-faNehRCTj8~g|IAfN9Qhn&t53Y_n5M6qyx+<OBj_4RjH2}+c$Lo-2^u{o8Sj>w@1;xIdu%!D+G+ZX"
    b"OzDtKwUH`8*5z;meWStx!>%j-AkS?zpmlzzy>LV^OcW<RhFijOjPh9p$kNf_09|RQ2N0t_y@k6<G<F{sEN=geX%v_tt{a(Vh4H!D"
    b"A){K-{buMUIlI&5IQ<5$sV|L;^6^V7ZcEkuoVK4SI0hf{R?y>?vQY&wNel|N?2~jE+*t&*YMS-oI2(-R=|X%`GyDnU#Ahxc*>Wwm"
    b"V}aB<k8MqMJ*-T_<-ZE!<R=u<pX3acRsZJm9&&)eHtwwnw@6rnT9=$X<A6%S5|`<+XXz^?9x4AIR)fR%TU5mQm9rHnEhM0t>T{nr"
    b"w>GMF^PP?yq7*PX3Q?T-1t~d9_1jE7$r)Fp=z1sIGTyd807ofOnTw{)xVJe5LBD!sv={Rzdc)+J>3Lm3E46<lSUPi*rYc4O{o!Fu"
    b")DS7rrpc}h=!K>jY-*N%8eG{qDy%D`eA^j1aH|#aOrX)*iWneBRK4q&icMk84rWB2B_tq=C9w-;hAGF}1l%n<5=AZK+jl4$pP&)y"
    b"S5)UCcOTC{^4MCYik&|j^c(q#o67oLFQ6b!YV4pBrF-Eh4KZt<byU#rxVnS!4@f9X4+DcAfO)o}!#N5wZiG@p=^av=-V4J<Ba<^1"
    b"8}o*PZ%=-9Mk=^XehLjafY>AD$~rGDUTDo8aV1XTkWy^`6ko{x&VF~q40g5p-F8awsWrqY&P@XsP3qsOY_fC+{(<M}i}PD{Ja|{X"
    b"v5KhGhGTzA8820${$3NvTiSTAut^XM+7_QPMjk47hAFuRVBN4(QS=a{C)H0oPvt^g8GQwdDH;%x^%2z<0nS2Nhm1^Kz!J{_f*Lv#"
    b"1y1h#b|W6eog%B@3^G{NO?ES*JyjeTY-@Y4t{@pvmzue{`Jre^2WQ0E+<AXLzb0ozz6-7jQOg87Gg^_y$)S|W!)%EYN|do~B>r0$"
    b"<6d=8vGP6OF#Idq{B%U?_Q7Dmlca<C+|N4@(1WQT)Q98w5e2NCorNHG&&%Tlgkj|qS%1#7sN5JM=nWoVn)RkAA*FgARO)#wWLkd7"
    b"b$=8mAr7wYKTY<3(q4U=ubqw_Btw}>c(N{Sbo)joqQ-3y@T*871h?@!1H5j+^YU+SBGb~m!<LM2j@|3lmNl{W|4hQiPje+t9sq1%"
    b"xMS6r%=SJ_;v_Z-U*>ubM^VM~&O$nWnL1*rJPK^#3D!ZNj5RpkZpBvaE{AQ73*+8<%^j8_#bgV+$O7gcHB=|krpKV4BjoJJ(`*z!"
    b"$droH2CeVuru3__CVGB9)Yxr@BG;*6OScaKFFvPRL+1QZ)F>TN@utE^Ts)V@(aiU^6kEuWQx@-gfT0i7mR7@&OKZ=zUiz6VE}dUB"
    b"wwRiply$4CPIbyby^Sh$uaX6Ou$t?0LTyadjZ}DWGx=tK-GagjXO%ksGIc4O7G!6Ng&gKtmbgf_yU4vAt@NB){|)0mwwo_t-Ua7Y"
    b"_}4(m9~2xIg+s<9xnF9eOEz7BXZ)K#)*S5v%xWA68sLl22?V}YR!Ud_2=LP2gR5>+K@T9=FZJm79roprH<?!H(_}K=^sjVQ2XeCF"
    b"u|jr*ZinYDF0Ko)^)&o;ByG>5<U$!DA2zMS#Ya^af(XBSG!ra`!GK@v2>y@@OOLZKP^4RXw6KlQ<m!ts2;y0dK^=Z}Q+cXJr3k!4"
    b"s^WT3>x9Ad@gpTuN{LKy3q}x^6&C~uH7!kU3c_Bs&&$#7NS1p~gCM>LRdS;yt@S!|k&~Bf&C!;cBToE;&PIiy|Ki&SHe`CwwQQa0"
    b"vD3uH7ckyBZ>}u#h&8nP0VR86HOErAY>6|&ogeYpNgmT=orr40j(jt^M$aWEP_FI+2N9bUs3Jh#Od>jOVo42AuU$kSBuchzOFE%|"
    b"dR5%hlMkw712`n7ujic^4(jZTWAGcofJmlx)!WfYl6bQn(M@FV1J%d$4A72Yh`&nH$@F(>9KFyPyQCizZ7*+ih0Qm8?#vrN#cR61"
    b"r`Lyez)ip9mw#>msnsgXT?$6D2V-6qiKM9)oGX5(ZQ*WrT3dFNNM9x5<erdPkq%$RVn27CZON?iE~V|#aX8x*9qtDNkUopI70`KJ"
    b"`ED@VLSVN6v!<Op-GKC0x*qG=6;&wrAjrM5;6|i4ZTcx0*uoUOjW+5GID%fojWjq>8i|BBOc+wTLGk;)G`Uhdyk(ZFenibkiv1>G"
    b")~&ui!S+-UkiNv($?Uy$K=Va`^^d+;<@V&6+26=z%)zT$=ruRY;L4NFuBNA#xbwWzgZt*R)OyBYW8(7)A2skk;Ic!P#(6RmeU2Ye"
    b"z|rQ{7__PNKTIU2#uBna%Zw|KAN2zO-~mdMj@&(D-C5b|Eq$B1l{>MGwrBo1#Vd=$?WloF<(=aNs>;kN+rmIMDKm?Jr`iaKB0FMC"
    b"(f%PpS!^IN7FzJ@O}8&Bq&etr%p;w|K(K@rMqy&c6;p(WyJZa%J)R!dlOm@h|IVWRF7}@V==BKE+AYDQa=w`%{s)sPRmT6|z(ql}"
    b"KfQ1PP!VUliV2J*^~cuJ4`p7oKl@D(e;7P3M)m8fuf1~_yxSsiic}au7%sp&sNmg)i%MYSEKX2SYe+T6R}KI+5_&ms2CDEWPDc;?"
    b"8JpdgSM>{IzO@rrd6m@eVYC@H%W>W8Mfp-1XvxgA^>(5!VxLh53gzjifw+f%xaw8sJil!{GYqKYPTPxCKM9#^|Hj2JLD?!!7ozKH"
    b"!12BPF91N_jOl12v-;t84d1w4e#rt}aIQ+FW)5SOIh;}LRR(UBVYIhgMr?wG++IWbn3uEOW|%C32|iCEZ4fZHxA()^-rmaZy`s2}"
    b"Vv+&3KiQyNAk}cB=c7ye`}O2@3Yh#;ljo)yYT7Ub3*}SedKYtV(F_NeSZ@kh@YjB?YM)uOv%nw3HTr^rt$=!u37Sm!E&TUSTtF)7"
    b"l4E6jLgf8usu!Hsc7%4G%Y&TF*32Hwir(YfwGb<>$k^+tG8zD;3h6{`4EChA!mso{en1RZZ%`rv1)zYc!w9HWH0Zf8S0$tDVFkNY"
    b"vT+4m{oG$zA9>$1vBM`435WI|o-Z02b2P`k2i&@?DHIVp+2^*iNMI_<$3z&&fRD`e9)6xB5kg(l4=UWZ%d|1|KmY`-OF&o8Mlj?~"
    b"3^O9{aP?YimTdvY!8G)g9|TF61-nG3_ol!gAasc<&;QnS&VDBV+mR=57;PATMPJ{hs3Ny7mE!-=X^c-t4oqO@MhD(1t7ohuy?q1e"
    b"VH^hM*H*YVJ<4$wIUCHq-VYI=8^oo3L9^Qam6%H&QodX-8@u}u7G#eEPY8#Zj!u5pjbFsUwtWQzR%mgva_v?ttNUXGE?kFnkl6Iv"
    b">L2ov-7|<}fj{NRg?W}81g8sfj;{b3Yy$jTQ^QJw!U4?C_Y6}^13K>nLIi~EN-YmKR(3v+=l#iC=Rf(MButg{-tbpO8@C~zGE>9o"
    b"R*EZ{xw?%G*|mtWGZTWh>3lf_aOa661x)TGJx;M+d}OrWK*BM*Cu#D+vyy-Z)6*XX?g@}}=1dwS6148X7z~tlIW-5Zr~h+`_`jmw"
    b"d25kb;A0o+gjo!;gPM>iKqH3%9&VCt{lbbj<AX1K<E&J)h6r2Ud&<p}xFS3x__pq0KAYoIiYRQAE8aC$Z=Z`<l6#%Xsi+YM2zr|w"
    b"-e8&c^*2BIn50@wB(<=+qcDsE>Wc?ZE1l|#qEXW}irgU|?r9zv1+FTdJv4byil;ea`v)Q->vpiYf{dPJ%cLj|kA9<;to@JH<^cAr"
    b"B5-=lgDY|=3-W>lS~fLq*q~q%+_A#$)BaW$YB=EJCCh+!lID=ChBR&t)K3M_2<kvBd+a3wZQ<~@6=9H-qge4{FogD^X3==ep8_wq"
    b"*YkL{9gc09CDHPRYyt4izjjq;oBD5#&}@}_nZ-zL(>zRdVQGx!k>(-)EeDgW7y)RC<|$c{pBrZct0jk~7PKRT$%78h=PoKNnO%(l"
    b"XCCNzI^esJ%g7?=h9ojxNm<br8L#f2v}6VL7o&R;C(DKSPw)Q#C{Krgz^?xJT98J%&+VFK`pAq!r6exWR1Zzu?eN3jIlxXO7#Fjw"
    b"<vYg{UsH<jW1Ub1VEh<($w4Vl(@Z7fwVZGCq<KzvFqWcbZHFRfQ{AcL^3!$!?+GO>=VO{`i?r=CEY0k2@^TH;998fMRtjEUf4~3{"
    b"KkOONt<0AJdk)NKG#FMm<3l+kZbLZBk!T7LZJ}li-2}s<^u<?wFom~_52cMyC6Ka+L>bklH{$1lzV^CD{n~>gs<V1S4CryQwIow^"
    b"aaUiRzL*lm{K6nDrSph#Dmt?@THLUbaY0vt?sn|YtKf;O6S+0&hkGn>F<yJs=j;iAY7+3jzH7)X#QXn8-D-B#T@xIoXrFp07cB@a"
    b"sqwMqT5Y9ppTi+hYtS5Lda^f=BI?NwN@@$Px1CoAsDA8*tSEQx>^%;8$3sCro&l3xgxhu1764E#nLJ#1S?ot5S;a70%yJlN;dSkr"
    b"fJ=_s>`8R*j*vCb&PsaZS|%lG^JeDuSD{XU&^u%0ww7tp7@Cbz*@L&uCnnhShV-coB6fAXc`C70HT6Q71?`HUq!wi5G`tWe*3RI|"
    b"jBvU_AvQC+uu^)Kf9^Mhc;yg?Uq<p${#8A+#s)yynW5XbNuKY!t{-qSbnt{cY{kWtl6>~pT#@S~nVLGL3#haPV|P95JK>AKdkWN4"
    b"K&im8-o0CLUaD~X6%cUNIyye&%JD~B;7d9wHXgUr>PNm^-*p+Dvcp9T2D6-KM`*|>b(%BuAkT`%N!CV^*D8jXj{tLl$t*b5iGgq?"
    b"ym|(a=@-OYiD+P~0V#Q_L|DBRQDh9e@&CY{#VQp1qtkX_nX}<-Y(HV0=iAaH$FR5bYmLRV%sO6Mv~8P6ED_ae?0W>bayGocca1u|"
    b"57QbY*J$DR4EB$xm_mxoV2gg<q0*P=h7mJ6%|jNX(H=(klWpK6Jvm8GTW=#0CJc%=#)N9Xo3?I&HviSFW`iTEN9Q!-KSmv4Gmj&G"
    b"iNMH+t==Nbqw=eVPs;Z1T>>`&aMU}>0j1iQS<_*qr%<u)nabfL2DFOIGJJ{;G>h-1GUgRjd+H*HMe8<k55vw8uy_5gW%&A!c>5aj"
    b"^G8tCLL&P?DdrkEhGYu6)d>GAf5U0NhIkUla|mcj$qs%2ZGn(yRx?5<{mef#FV~og`P3UENJ9!H1Q@Tvw0%L^2mcgbU_6g1-#1j9"
    b"h`3m(iK%Du1U`}X{u1OKk=|HUu|MPWx@O@i%~8B#bFo1~H0pXwR6)8CYpenP8)6jAKK>Bq%B|i6j*I8EN$|;xR^EM2v%o;FBcBp5"
    b"kP=P-mIge`l)lGr9q^@LgC<)F6jadLp-)6!Opg`=7j^xdw`ETd84uNlUfhEt00mGF6OL~;`J`gx&-Wq}-<6(;-=cX|(Qp4;^9*u8"
    b"2UACL^CBn7s339uLZzR&XyM!QEL}k!Ar8`1#2zfX+*|f)DCoBc|4J&UguTLP>Hw5$#8pISS6~)kap5CkT0SeDneR9IpRa#leX-Mh"
    b"Vw_16Y4P@J{by^HH<3@rEB|GO%IK6JVtD`=fVTf*1&hOGXp4Oy+uBZh2eG%VR?<T776)*?b2?;M2x|b!5Bg+e`tG_!+$ZCwqEnSj"
    b"9-t1wYQEvA#)))62P$_Sr>yR67}plxyF36B$Elg{d)5AXrmN{PYIz*h;($`c65XUr5S^02VC^(>h^m-!1Id}}?*q19C$r$^h1wfV"
    b"&NI=u$xVs<(Uh0c^jFBdmSsL!&87Uscko?n%H0z1GUBeh=sH7H21x11pU{PL)dL<`boe3TmZ~XNZ!#+5l!uH>!ks->%(O5#UV4-h"
    b"5TDJI6$kDH<sV1`&=s5<*Yec+f3HUZ{*_}N$52q2rLRfa7D1%kwN|dDSwLOGsF=CVMYMpV`nYRc{eekqy&1Q@o`Lv-y3992;k7`r"
    b"ttL*&-Wu~JHfHWqpfp)m9VU(cAK*8hG2op9t-m4}JRY0n61n4R5Tz<%euL9C!8*JoWDxADwhC8L){gOnws9Q;8scNL8myn|BWzcA"
    b"JGqS`4%EZ$vE#}6kyji49DdLcBUGB0;e<aZl<g&BRgl);Gbz}Q&$$mN*qnXy-*GIIl49J@`7!s@XYXMSanVGg(4P^yL{TNs;~J+N"
    b"hx!`NWKpSbf!z_#7CIX2ZW>04*Gk9i9L9moQ_BjSh9e;LDCIVB)R%kJ0YZo`#V+daLf%@KYo8wPoK!NpnDP36_b1Nz_n@wI(aiZb"
    b"AmW~X^-fso+jluAX^dX5L~ndRS~Yh?9cnHhNTd<b8$`ESwok}(re_@9r}-C0T43!DO8u31!sROBuoX4=Mwp|OVYTuaOX~jh29-jS"
    b"i&$JYe!r=2p-FK5&I(e2*nBs)nFic*m9Inq3X2p!i+5t+%`8`+zMD0Z-Bl!9vdn0PCtHyx9q*PfEXB@PC0l>xHE4k;T|Uisq$qD*"
    b"HCc|7MO23A&1nH{&!`=SWRSPedkBk}f!=R8p*J55#t+J@Al<gr0U8gG{&HYcQ4}e|^+s&+ChwTrxla^=LD}1l^xu>KZdnjmoHsFt"
    b"6WM)W{wvrYYSwV15wi6%^`>x(!3L|Ms@U<Y8%{x*DrZoc*qGyp{IJ)K<_B`hXGu0xWV<r{jqmAszJiof>r`%|@iDQH>p&ip-UGK1"
    b"vu(7cqeOjJ&XH2@%h3ba;7tp_BxzxTH*gh2FW38-#wEj!+rq-jWzwvX&T7IYuaPgnT!S}nDUI6QtT&gTD~jn{PaK6VjKXLp0TcBD"
    b"WupV49|I8x$fA$~CG_@+HMH0c%SSl;>swRKz+>?4iT)NTLZ@c^2Kr^%@uH#Kfe$2S$t{@pEap)tXjPyr>SLIU|NN%8R%Tn62Aj*$"
    b"pr+$Ku<U3ScY_Fv0_!@)n#8=Z>4#0v)O$15%QP=ueDSr>hv!`aI!&3~*&#)N1sB_XPRsR9pS%kN;|`%Ft0QY#vTlYIU#_VZB+(d|"
    b"hx-tos4xC)ACqCC`stY<96DiSuRLv569^=5H3+Tayh=I<y^r?n@efvM9;uazd(f>{4O+Rr7fd3(vW7|)At}ntgSS;Y;ifN1TMd^S"
    b"l?9}<|2XR7yj+|3J|YK!PK-lN7!9ML&u*fwejX){yoMcl*a(!tc4y78PaP~vPTG?aAze`mC7R{o+@duY=s2N5=%hx3IuUDn=R+;x"
    b"t<R)Oh1<~nBM|HwCGYZU9yhU;ErhRCCe{zTH~(ykItLSh>Q5WQN^N*K!r<|L`@T*w=A0pmD~D5yGEN#hiIN5r`Ohs+!JQn1)TQ^w"
    b"dHisO#)!AS<4vhiL|zknm!raCDDmM4+BJ@?&#PDF?o2Hi&<<nu|3R2(W>@2LR;E*z5tehY4S!p&W$3us0TEm$E?%8u<qv-OMQ^Pr"
    b";R&|O3fV7Wg$Wt~gCH2YBs3u5VX1DXLW{25JNv)Vc^^Pr8lzX;jeqg7VWj{(&=iJ3=v!(8yhdAavFH$%u#u~mg&5hGI^K@P#S!k1"
    b"6hM_CVnA%9A0pV?yaW`K`yLhzGFFe2ks_n2E(LQ4Z^>bJ&%=LJe0QDk=x=FUP=*Mq3WkVehd35Z)pb*E1P%XWw5QJs5px|}fa*g7"
    b"8}QkVumfwgTYeu&JsqYF$a!kSG&_&Rx+DS`_FMNqQ-8_npw9kT*piwN(NGSym=)sty{ZhZR0f_JGGZA4O)XJf!zvf8&$vGAh4xYS"
    b"{7&X^O<u6-pOV9e6_UB|&37!k4~f3)J$1zMO_DC_x=|0j{-gmz0l+UbNxt7=ebxH;C1)BMgrwrr-=EsH%rf?C05-jpeOZ%8x%6(@"
    b"<I>|Y$TD&#D-R4sJN(oa0%uFjJI1jAa=g0`EhiSZtuN@(kLs{M`(zekGh&i^cohAZw(gl8`Q69MZ{TODidkTWo?#GetS1)Cm}>9s"
    b"#J`*R&>Us4)@JA9CW)i}*SJ(sYPHcW;Ggm76|xn^DA);Hbb#O32X$&n9}GIaMEjyBx<8tA)|}m=fml%G;$f5&6E|30*lLhP^8pJ!"
    b"IiZ<j_uL07zLTZc0y>KB5OYBefDout6S)xc)ikfj?|V*J`Jr%)S)udEx=hg7qy`>jBE#p?i|qy+Jj0DXd$^MxSRG*mwVLqj)4f8J"
    b"jzNKpBrC2<Edb6d!|>NZpGEXzRuME76^>OpxzOtM@BNt9^lHZ3gv(FnChCAOD}Oo$4Z?i2xbGrb)e2s_1o637J3@61AGt0R@WNry"
    b"_r27d#c&kndx>L2m2OxE+p7qnr5qLWaR&5>t()_b(!)0_$~jDsEzfG#sgW?=w;~vJ&>J|$1;^RoV1#7uaHZR4;1?*%IUq@<-1jRk"
    b"2u-jb;)CNpkMNg9FVwotoLVpT^p7>W010r|sSX9<gVS)W?wLI_e&k}u77-$_>{8z3cGHf4Erix%uZ*F5Y3McUs;-@AZTN~Mnt=0T"
    b"kVFhmT6g;l8uVUd!a%}wm>P$pwb#lQl}2ny?|52KCP-|=Vjp|pw8^!*V-JEPg7y@56RL<2#l1J6m?{nzD}m!J?}-|@rl&RzDNgC}"
    b"S)o{TlVf#91cX!IW4+u^!TjNn4yYPin*!etRFAAS;^4-{{>%4q)l-B$R^jTI)XJrlK9Xg-?yN5@!@pAzG2|sS0nsfzb|+<4yJRhm"
    b"Aww-FtKDVXKz2ns{T-=g8$xRi7EB*^p8w9kCl7MO5^uK3a^06Yi!X9Osz?mufQ_w6bA5qD4s%;H8fd1m{b3Km?MJy+c&@5c?0igR"
    b"2ZQp0h7!Z6DA2Sj{zFR<Ro3Sf-$qy?X%p=QBnVw(dp<r6qXGZdCNW4p%2*gJzbM?PEOW~kw;+u6sxeO8f}u(ZBx;nYI9J~p0RpvP"
    b"_Q<ew#qSG;7b~NF?`fr^Src$i8H4S!))ecp6o(^yTp~EzOVUMd9MGeb#BFNE!Muai+?T)DX0&db=+nr7Zg7`DgeuwXxl``}ta!!H"
    b"j}4(y<*vbeaACXWa~kwO_3Ht-BeJgwcsL$eI6P#Lt*G+I^>O`l=*Qb~Z|QonfFiuatO{*ql4~E7NrG%$F+${L5UYf>CnGpX2pI{d"
    b"fZ`W#U=p1_*^=Ar4Re+syte?-;u--L-$el`-*6?0_c(3ujV|KSf<50?hOK#*l(4(BXX@B~EaouAJWjstOM^6p@Q9H*Fx5B(UB~6M"
    b"mu5Ap+qZ_^E~k2nKzZ9F10`mM7IcPr!(8E%^rnQxNBq@ES$G=oAwkqP!$|rLg1&)3C4chP0q2?U@A?k}YDh?x$9GlsSC$D%WHwuL"
    b"1!8aJ*Roa6x{$_U81B;xokZctW}&9lK?Ts4#?9>Dd~&4ij&fLNp)%;u6n;Ut@O86t`v654@C-?Zo%sXUEq*=Gl0^{rqE3$|X4j#?"
    b"p5+BSwfn$2RQoTf!`uA|PS4uD)Y+4S3WJUU0haT)vc+}09`L)&^^#z(d`YMH>-mORv?|NX*DF|L=CGIRTUM@yEIKDjJX!%x=7<hs"
    b"^gi+3hN0QG>8Zy`h(L-bnF&Ci>_ANjZwiQ!UuA^*U8$2@-vE#V9x4DNF2R3Eo%5Wd670d3y}?rR+cD~0^mDFo3wq7^%^&b~eWW{9"
    b"Jq%cBDj>blC{mX3>H4Am%E60(-Ew3DdYo!HzjSX*Bamw-d=rd-ZD^yeY-+GGY2e6iWqQ{Oj3gzRpeKybm=)Yh4ezBL-T1KEq;6gR"
    b"dmp8w5+MAsr21VZI7J?K8HZXKTZlI4aD^r{nBlZh;BV$=GW<4rR1xzJ`;g)ks=gsqt@!Rt8ExGZbk7?(xE+f{gD1AQm#<e56Bb+5"
    b"w=bJ463n^z3k4xXCJ}ilvqP{@oN8>3L2mH|Pmw%0k2-9fQEgwrvR5bj{CR1RAjq-5gLX^g+_03;NwMHiB(`+vW;poK^(|aGg3pE}"
    b"M!-`K7@gX2R@cZGEW!tO-60AWMJ3s|fTio+600o9W(~C_A1E*c`xyr$Jpm*Pg^$;`rAv^W>ZjZ0d@vI5GJh5jH5WsnCctrZ`ib7W"
    b"jFs~y9oRQyVCjWzK{pU^qw|$piX=GeDus&Gisbs4V3dN7m^(SeJ1X3<1}A!L$92tt>86Hxu1u?Z-HReK3uI2a$Wm;$ofW6GMi5TN"
    b"4+PZyiA-RuKjzI<q38J4nZ;D|mwzblw?Udj+0|NB)0Wia>hx;v_GTVW{ORZ?C{)e`ppsuuG%3nW3nkY0#iDfb#9}Va@)ZuMzypRe"
    b"kg5gxOhB9yX|TPwVVRqT8g9YbwdLyTHj45XVQI`_686*3pn=br(~F#(iHkg<9&}mvyB&$mZ&X0Yr%8|*{bn<P4tmp3WS#;)JSaWG"
    b"d|5TB+E7CYRI0K75smo3{(twCi~G;y-%e+Ug_1RM13pbZJS`|t?ZiG$3cuEJhOh2qQ$zEM_mv|CTm9bYO^wM`fNmEwU9tcB0g)Gc"
    b"S`d@0yuv7C=Ip?^r*xf~h7YbXn%4#B(V$(Ui<CA3FIhSarVECo;GVAs?)9rDYKcN;EE!IF{V@RoL{x6FJvqyqkYR_LKDmy;-{#C4"
    b"LEMx<u+vm*DJv9-fLy#-^$eN!aoW<0GurXbdpoL$GFmMORd=S7>UnteX%Wh-!yvLh!cLfTgA+JA3H>;(#qlYf`Q8G6lREKOS<sW`"
    b"xOnNZIrj&;-`o0+Z8M%@6A&d%JNhWaU~6}tHm&@7p@0Xmy~ly(2j1o0L9awg<NTI!7m9B$IslLkDt8s*b6i^c!_;YE#EoQ1V~5MT"
    b"Vdt8i72tQmT7B7#{tVTDcK)DzP=Q)J;>`ni{1PTzv{{Xmi~sLB819SI@@xZV*~<0&<&F0QE)R1VgE6Wh<VhJT9f*kEw1mo^1Z?@s"
    b"p2gPk#g@Bf38sGKPflGrZU|647x^Ol;l%%4(bQio1RAp8<<^q+2Cxki*HWVu;5=jhA#JRi)wfeVNNPn&%8b1Zo#BPA{@n==oKrp>"
    b"B2wIE8Sd^D^ZVo|U_qw$ed4e9401n|R31qCKX8bgY~E7!5pW&7EoSg^M|f2hoMg*an3PeY$&j#A6x<-YZb<<^<!Do}JtNWI4`xAG"
    b"{&{k190Ky@tm+eWptF&-DT^$2Y$-S<N462GrEZX{pxM@5pas4Nl&JWWS>&V@Zhk9e!4ANTLi%}H5U*|=3ALDH?si3=6C)l$6?#FK"
    b"l(3<~`dm*n&T}lcZh%zCI~8tah}Ur1^_HJjFfWH%Z5{<f#z-{-D}ei|Iwd1PHzzgsWwhGD2?QL(ER+zpr-^p)kMpX2>&gFhv;cdY"
    b"L<~d7W2hx2N)pStSsE_Rn^8keq|PHm-M&+~2X6ssLDy{S_OH^6Od#Er13-2{`eWd0jwm_I+bPX=>iE=Uk;C^9rSR_a)s{H6th%Ss"
    b"Q#ZI4yOrT3bW@1n-R@NVFw&B^gcw}n2`gfLC0|7NWTBm>$ue*`W!s6O5H<x{>yX><9+xBN<Iz4PUWCEvQ6fY8(9$t-TavM6=Dw>{"
    b">zLC)kf;P2A?_tmZw3L<WC}<|!Fl3ESh?4x$HOu)htxmyn6w`=ZCM=;!o%{v_k=s_DL>G|>LwHGtkhhr05F_!Ng{^DgaS~^kXt>q"
    b"JA&IXCpq?Hs1<&s^3j|mQu|hJlg<rspQO<vr~<h>7hiEgl+>Ce-#&%%``m1#2eH^jq`<BgnRUR0+|h*gOF8LO@Q)A<%_mG8o3h>s"
    b"kP?RZi9ai{k>f&(7w?j>I%`4T(y@8onK?)xFCDsW{4cAE&_xB_+J|P%*BJdHUSyZ=k%%R^Rwj}Y*A~@%hTjW6|JuQ35-@gMV~g59"
    b"B2Uk?)~^0Ig}u3<f9~b6`$DxT*=g0Q{kG8!Otj#Ra`9t1z;SOcDO=&l@C@xb=8Sp@tn9#aCgf>(emXEJ!pz$c-%d-xt*H|~q<{}I"
    b"8Z`6>7?ZqMG;234alUK_5*gJU;GC(aKOY-qK)XWJAy5P}*b(tNM~N8&*GLoZ{uypMbV15;sPx#gBnCA=2w(#s(IF|%JI>SA8Rm`Q"
    b"SM#^HW5oD}j0wO%p(84TVf8h_IfIf0xf3sh5$3^C5C}jMG=Tup5KW7stN<H9ceWp24@5wDMHZK0^K=;yPrj9|6O((uG0K5W(x24p"
    b"qWo-Ot?UR9Q0GNWBHBtACx?g)9PjT@fdE^{w)vMK_8zjhgB}wJ(6?bY_eNJw1r@<gdo}MiqTN1O%dV`7vchl!E59$a3yzRZjs(ac"
    b"e#aV_$Y`G~O%`l&lYidTMm<;L#Z+H$-0e&v8W)75`p1~xFcEOh9QMgr!Eeoe?=7?q=F@8vEXvPb-wb51(<}UaFc3tz5YiV?-RsFF"
    b"j7q^g`EdDiHv(Haj*NvV?52aGva@Z_+VlYIMF;(7bHy^d$|>rtaRyFb`6OauWTaxU5Ol7Zk(i+PEzS(o$IjEVxCj-YZ@2V`pGn@z"
    b"H4^Ilt>Q-&YuaV>5#ki7^V|MXf*FOKSk6uoztiL=`?R8@quJ9yfLcM|)fISYQe$~V^xoi)Sw)f|<#sHyRNi#+f5dy9pI~Fdey}Ob"
    b"YC*}Hn17{(iYD|{gYD8$r>&=yX}o5~8>fj84uPJ0QumwI1KNDqO;?tXpIP$m+j1=R99gpxa`%&Z>T77k#nr8c6jRL~?xQJPgDgqD"
    b"u<lEz%3mz<HTf4Sn}6v)_V0`a*&H+I*8zK+kAaaK=vX#KRM1agB`{Xk?u@E<zl{l_2vN$*CyAWAZTMVz#rc|#IIqw7sfzo`(kL~g"
    b"yk+WZHM)k>9xc=26JF`VASbEu=|coAxgvVywGc(yiiQX=hJsmpu$45TBqGo<MsZXg`&c~qE`?gEGhHgO`On>#UDBJ9Pg06kBB4Q-"
    b"B~1zc;a#uv>QEM`H9JFo9b>#`NGKkCafuKO*jYTcNF+BVrd(CV6-6n3phM?c`m|beM0KStYhX3aButZl&M=y3Cwp}p9fvBoyqeF*"
    b"iEQ#s)h(?bt0n|Xa_SPh8IW-@E@Qh+yR*ohgz2x^5J>u0!-yQ>5nKt`<Y}4O&jX#9Q8)DI3}?dK<7xj_nrt=3=t=#6!H19<u0MxM"
    b"*S(cB!hgvg`ps{Cs?!W-`16U=J|K;~7~4urwA=`Z#&e63vThxYoyBW|N7m8e;62`rqT?P~_Ngf}d$*=q*dFuy?r4u9Idl%wdO)bc"
    b"UjkbpCPlP?QY9}s!Z9pT4ym*GfZFU3c@qhJbjUR%J!aGR`TO6o?mFEXR3!hR(s(|M+O(#qS5m6`AbNBNrN5&IV^UOI1EKV%y}Wwl"
    b"clMSbS%=9CPE#4YN`x^l0ys-L!;IIkDzzH*f70zzta&}dfY+=3sKPp(-(&d~No?*Vjf0ouDT;MNf632W<VCepMY!@5<93YATP;h%"
    b"E$Z5O+^4b!(Z-%BBU+Iz4=X=f+n+h~y;)~vX3KO;OhZLj+sRoyQ0i+fbDE6pXDFqV!)PXj#=&wH(aYmhQs&SfMr$u3(ZbTwH5Shs"
    b"80U>Lfri+Kd7kUVb-f?p#bvr-;S0P+xYxV@Pq{WNPgAhMkw<xo1qBz<_evO!r)hUdI1dyF_fdc;!ml%8Qt^f)c^(|{$m%kVR*|&c"
    b"<Qm@3rHfA7pamE-=4kUCw<fF9#y)7TMNLNQxLXl4x*Xy!V`IT&Mz_=9v8m`&lObH#<N9)R`;RwC&#Gdxz`k;9D<aVs-cK=YfmS{q"
    b"+7gb0h-N)TDp#u_8f!WAnIw^_z8=O4q6S#MJ?Ma#ufsIzCj6yyy0d65=aGv4lIuZ?^V?J!(iFH<6=J3yM_cSiz!cqWhB{0C>r$oL"
    b"Os`D|6sk-V<!c+a{Xq~)$*<JO1q$kg<H*Xbz!<WmcyC%tWCs$|myYPprcmLM=T0T_xR#G?a1z~dyt~86VnadVcLh2^fN1?`pjER="
    b"rj+Ffo-4m!DJ(;{tsc8Pca+MW7tD_yzzN_|mvuv<l_Oq$yz;1oq2qf;=5L5=f&J__2{MSyCa28RB&bC>Go@btiMne?m_p)Y;KD2%"
    b"6}i(d%f<{^8F-+=wPuebtswnBu$VC{hRIt0XJb=R57?1*!@lh!eA*Q#MO1r%6GKBNC^UIij&z-=@~U`NXh||;ZcfN6QtKj8?*T?F"
    b"otmKUV^Ss?=Q+L{Q-eGJj^a${Q<-&rU6ECZ;|N0HnVpeX7#N|&Hc(|N=b~^|dvaaU7J9|xPy1t;^LA~&>T+I`N&WsE=H~hz0d(3K"
    b"i<kaemcWnt6iO(<Ak>B;!k8wS(1BP7o+#ZEs)N2s#=v_$f3_hXUy_S^DHFN_ndixg&mx()*U@|B?H{AJthOKbgzwN;sF5Gs68GNi"
    b"%Sn~A)>+-QNXabO=97YN)GII0i)kets+{0u4Z#d%nB8y}$quNF0*$@@Wr*6MF){`RFB1UL5yQcjI;$-M+>m|TisL6`j}rHN2jkRH"
    b"Zy`u!ACctQmnhj5hU7hmCg=RtOt+Nquwr7J9Mf#x8b9z{9Qfxj9ybiaZ1iBCvg=Y>>=NhL(z}p_8Zte_MMXA*Zj=`c^IY6}OR+6#"
    b"P(e0aXr7#}$Gi9=<CaoQ>dKts2Q7`)a)JWaA@OrijS^W8qv*2D)ubex!{~1=y3OYiHyL-IyIpX(Oz}#c2j`t|tD+W)mZuTT=OLtT"
    b"n59HcIPNR{r*Go?l~Y{Nip|bBYa@PMGGQ^b*SFgj;!)?)r^0psSlUW)_U_RRSO~qKsE9uaNj}e<y$UdIW{a>!eqsSRD}{_hPx3(n"
    b"seNpuZ!)?7%|Z~Hfka{)E10D~k&FOvVd_?zxe<@iT?9uOut$EsmT#t+0M1M~;bwdN_lZQo&E85*`{^aoakQQ9jDi{4=PcRX-fVkK"
    b"S`tsrZ9s6|NtGbi*ztM)0-@SwXL||gIu^9qTF0D%vM2VWQu4K;F_8$kRj5At>Yjrs5#$mf&at~f9fIbG&Q1+AlT{fA0rGxHl)ORp"
    b"VLRb?>3C!)PQ>|x8C)<W>>-)Hyo@To5#$PGz#E|9)RE;tg03rS44R&R9RjOz13^lC1pMsB=knRQQXK&Qov!Wm=dJWS3tnbiUp@s2"
    b"Z~f!LtPDpa3v`&O`t-VEn6QdwzRM7yHu4q$z>Aya)ODL{uQm#Aach)^(-8|$AlkIHh`_th&T}l6UE*3I_$dkTkk%D|x3DhA<vt&x"
    b"2ReOS4O@{WpP!eZ|Fu}$@acFUCii(CU$W$6Nzx<v?jJld>^<%Cx^Y9yTJOz@$8W5e9-tF{DXz|h-MzdaM`aRMV@?-7cX13=#q3dC"
    b"ofNV%x5T(T>DCQj_s*$yvRi%m5Q@DiD$G-k_zRs((2^tnyhv+@lLOH`pD!-<D{h@jM%YXE?kjWR3uf5Of51)_@gG_#p6g?#&@<>#"
    b"T|=)A^VTUo-BfX+zd(Eox3mJgLrwS7&h#Om7%z*=IK|v@wyPtDy0}B~cSOeZBHjoUk2nVW;>fnvNcznkpev~nvlP7pm1#M|$PF?<"
    b"rgB)M{27Vpyh{eT46OzQ`r@bxgOlUA4^*(-v(=v3aOrlCR{pV;x8Jg<Qs77$KVdub+4nf6K%_Ux#;f$NmZ9LmN|WC@N$V-PM@r;2"
    b"E;!ijK#K1kA9;KVspn~0iKLv1_ww?jO_MMQK=Cp6Du^8ha7LnChWpDSBD>O|Saf{1#rvSB^7PI|i%)U&Ll_Gd2T<I1|5W-}XhdYy"
    b"4f;M4v_j=LnCSVi02rexp7|%dQzC)O4Cyn7YJ`0Ag2`ouIjtWhbhw`x3}I!^vCrjYdj1W1pIutH0ukmyAL50r7{zK1u1RK3ZU>c1"
    b"_Rb~ps-sQ8PS$GO^;`T~;}@|g@Fp+)GnIqq1$_1K!6h|veWP4T527e>)=k@b+gGB9QFG*A-_pl8Pz_{cs#v$j-iQ15kTa6M1_8<}"
    b"_FoqFJ;Ms;KTrG7$h0BeDGFl6;kFEf&oT!~(f5f8WE@0fPF_ioj@6P9Z+AW=YBxl^>nYEsTzXBRvtcS6mxddwU}#|}bz4z;+JdWf"
    b"6PS!#`Uwvm^Z2pY?@QB=5n-#n4z$W&<un?ik31lTv`j6<LNX<CpOKXZfKL<eYnitXTVKC)-CEWMg0@gP!ep8>a+iL|qEW5J0pr}m"
    b"RUVh^tlzI_O8$g*om<1Zu|N&g!VV$9hyLZAGtAG5fK$8J%lT}zGGI4Fy}ng>(^i3qR!Y2h0FCJAo1vLkUe1XC&_}91^E=V(=ibz*"
    b"9P*!@+?bJ4cb6(oT4r}wuh<ZladHCO!t(qb6<PljUwIir8)94_4V?NKUWDTrphlVw0os`xOe@{AE0q^!!%ejZ!{j}Q#pxSW#VEu*"
    b"ZDAp$MdTDF2hN-t3ram)SU^rQfZi`h-PZrJ&eT5N1*Qm@Rva^&F?1|=rR73I@K=6s0hewQ3WL=0g0Yqvv$r}07{&-nH3~tpox%}V"
    b"rDpb8M_SvjI6|aD+-_1AS%8g@fb5oIdQ%;z7p<i}$WyY}cSTrBq=4%$&X-YcWcBUqA~Z@`WkT_LL4-$f$RBPH3&Y$=AJMAUBR_t>"
    b"Jnb}F?V%2x*rst2_3{eV<51XV5rAo;KV}<5HlP!veWj0U*qOgCKbtF8bi0FmadNGsn#umuFX{dK*}Oa$7xW-tH}0J8ld&nKoMi{&"
    b"y4ZtRF=qTqWRoT6pn8Cywd_xL6L$p-(dC7qKoY{Zm`d8VGxJE#^6CDO%t@E+Jfc$A&iYl!RzT@u^FkEDo#Wj6vK6t6<$doNx@6gj"
    b")=!%LA$7Ju3NYdzo@`^fy9T`S83KVBT7gn!9d4y{&?VWQVIP%{w4;XtP~r#IRxM=7F!?Hk-H1J~|Hrys90~2%8nG(l3&@|;;T1HK"
    b"@Y?##k*2zvcXxP^&7WZgq3{>OHsm~j<j>(Okvn}%?2EYv+1rww3I08=P!fY|<ws}HNZ>DqWaspuSPJ7yL6fzTb^SQj5fmbV?NwkE"
    b";!$ex!oC#%eJ82Fw+F#NDSO^#{95ukh6g|oN&8eOtA@PO!n_&2r0Je3Z6BkVy@TXV%n?p7?hBGim1|2uJ=?`GiKX0}zvg2CL8!S%"
    b";Oa%d8)hHu=8qvaj?1#6=iIf&1ku=y)JjJDUxIwMrmt(&U5FE2(<_R76bOcy>bWmMDW#Gs8!|PZa{|HOS8gjyIymcA{HVDrjJ~`e"
    b"oE)ZRmo#}Y$a~v0k8l9zYY%9_n|!rLjn4nVdi8Asfnpl!>v5N4lrWGuyL<1L#g23gb!rfoH)XfmGjSD-JOdvb{u30m<D>)rfLk=Z"
    b"nXbwSHR4jaTrbrM_a;ue$?^P>``uC}Vc<)bl6}e2f*>-J9nY>$Z~G9gbJ?+Vr^I2OvcbbYi0}RWZ*dKlT%VM#egDRYij!scsC%Sr"
    b"Kp=1r3pL+W?V&RB)m*~^CLjLzbaOjiU@m;gy|IsFYo@G3Q!xeHMg_h+(4?LW&=*T3{nxdT!y<4yP~kJl<w%Y+Zw^Vx<b=y72Ydd}"
    b"QkwC<hIcXt_-&ed=V2@Z?tZ1vn&EXu=i`~u*8_^efaeDH%|=6!^Dq!q1;1B3m&^UvW9S^W`Cf-?lMVp+!bol9;8TUVhZg`sfu#}P"
    b"q{14wD3*=wR5R<vop<lgd^4K^nn4X%nocn^2d||!k&BQki1Eemxpe!nHtM_ol=b0yDqNE)+$gg4h7E9bALzY*A=TvKiO0!-<>1<H"
    b"XQL=uHq()fQkKm|Pr`cG%TcpR4>)^In$Swdo<9HllF(l6OkJ$B-x>&J0x<>B7^L~|>b1(lF6ld74|WV@89wk_d)M)u{<a_4x&l?="
    b"tW$OH<Ip$3K;CyT#lLPCAqj;EB~jS%Me#U6FfBgW>Fd;?yMeC}mBC6FCX|K$+*o8`4$+JTkc1k|D}dc@pzaR)A{6<)iZ7uNwB3Al"
    b"3p>i0CTLAWjVKAeQcxH_0qR-%aW5>E_C%}2ynJ&cmNYLwN2cGbaPCP7GYL$p3g5EnHD>~`cyAFwTpGp><HEjDnB9M2II_A8^me7#"
    b"|28Y-_Yk2*2~tnZ4{0MAxHkdslbqDIe|$$ldX2KZ_7uy0I;zqWcf&k_TdH*<a$@uR$h&;L2ol)g=|}OT`v)FSA5CojgCHd=Wpx-H"
    b"1?&=a*pBLu-l-+Nj*P^nIl3g6`ICK3Ful|AQA~yyYvcTGax*}PD1O}^t0&!i0A4xCVsKVHK*~3O$wvM13(UqJ=XlS*h+Ie;?tIf}"
    b"s%?x2J9I&eeCVzyIXI5|5Ui!K`?RTnwmJQ7V*t$pu-pKMP-m=t$xMg-(x$lGf$IK2vI!DLtgXoF%*IhbaGYN{9H2-e1MdoZUF9tz"
    b"CgIaVB?yJI3PwwGMQn1ZDxfCen8=mSfcq|TBGr2wa*qUU(FPFJlxZvxUfB0xz=m<gM_UbAXsKY}Hq3C0j^Y-m$ApKoj*3ut$4_@L"
    b"<`!v?VktxdT3mdI3o#5ExH=a4ak~SwGM3{ffVE^pl*}p>Lv4JnO~!xJzvnNHlvfk8M#L`dyb;sRX+z{UC3VWH-k4}8)>rqpyjrm8"
    b"Gx+_<AtQxP3Z*1MOoX255j2Rl7WnC2YEW|vFnT%tqas{_B35l$nf=Rv^ndK4*pqEd2>9*_!m=!WBa&xy-x2m6d|&Mntg~0e%FNy`"
    b"FZbVFPo{BC&TIF%;$-&!j7Iie35-@bRY(uR7TZHxt(x2IYha5Zk4?OS?p=Nk11ovK)OR`SoUpW@9=1X@xB*xWo;r$64?*shi1OF6"
    b"a%@vYz0I^T$m_Zk=C#x-79=Q<^Ziz2CCuu{c6t4$$_2w+W2D=yRX-)*e`268n^>kAGTVGqM~JkfAYD+;?j3<%EJ=4;mo2(9agol5"
    b"MxYn%MCFP<(UppEqu-uA9gCauDsM={Ft53>wMS1F0cwhm@OPQqaIpVuT3dl33e~L(=aU-4YQ2$mo+e8@7Q$S=Qi%A*ZD460L66{Q"
    b"k|?8|Iw)X0W%Oa$dv~Lzx0{&NYGVc9E)l39)~Sv-9t7;*xeWgdyB?ck+iju{#r0k%H(3yH8UhR3s}m3QVChe}sZp=7GP_DZnE*%9"
    b"7X(xT)4)fY{57iaR5CpF2nZ{|W0L&-ISWxiz2`XO@VbX6(<WhGh0r7z023!6$~Odoa~Jv#ye_b3&=^L6=Q*&{h9Q)#BqEbRl3xb@"
    b"9!kr$$?PKe*M~j@rffkIiwfVaCXNS5!1{9R6jpVny(WOV`a}42PmJ1TwQK=mF53#b5Vs&-F7(Qg=BqSIL-vifd|eFV>(Cab)_#C!"
    b"=Ck{aJrH{f0l_hD(>PjGZ;S!!qH-@SU|^!1aJl1JIG9-xANw10XiwzPLc-y+Q3Rf#<ST+{rk?E7*XmxXQ(E_+TD-61QQK8G`ih;I"
    b"yaJ>eE*u>~B>^<QWJx1U6inv3zws2;#^q2$$Z`4E8U)p3g-pR75)cD52JZfvYJ#E5t(+2Ll(RrphQ+(sOr{w1@_4`1sxD?jO*?KD"
    b"D!g19R`+qrjG>Qzh2!4aBW|4AbEwAUGytzB(C<}5YgaW-6aL0p9styXl<%+M?*!t8gYX6$`;$8&RxKyaU_#km^Pl+P87%myH=Apr"
    b"c0!f2(fRE@P?!v=$IGwC+;uW^1yHn^lw9$S9dMN-vf$^Ydifj~3FJf05^%(P?S^c;Jg37y^PW1v<Qodp<*~*ROkTOh=_#f%=nqdF"
    b"amYkScXFVx)JB?@ICn=>zC$SOZ$nOJ_7HUL+MP*KamcJTnL9nD<4|a#lXY@2(cL<_3Y7Ci<I_r<q>f3sppyXvN{?gg_apHE#mB9("
    b"5vedm<P_4T^%bTWZMWFu@*41VjN03T<NKFEy}mk%9ZM!%3rI=YpdM3D*l#RR_Yc=^1!W#ydjJ)$Z%6-~QZa@&fiW%^!f5^e`<gWp"
    b"KtJv1*2S<K>2H%hd|=yI6=4AK)ySD1dVC>d9xg!{yB{r4>w58)<XoyEvC6|lDV0baBC3WgQ};HZ3au}#Dl%B!)=bE)Op+t3Efsre"
    b"b)rKL09;1P$cr-7^nowiZ|K4Q$0iDb${->QFqZ&QEV$T<xLCTA67}g1=zD4l?QqWbMwozR9_W+EOnYUp`Fro|=EC)PS1mFY4z~I1"
    b"Tmbf)^Chl5jMJK%3W7bbw;wD<O<Ya<hO7QDN17iwf(5aNS5cN<38K^fqz7!a9@zcVKB3kO3f$<Hj?H*|FSCEMhP5pT>8qC<ho0?3"
    b"3Ts@ynAeE(lNhDdAt)`?i~R0|)eJ^8;@Db?!D6{MA4LLcLfxozjKIGCvkbos<Jt5)s+;elYfWerd|(O50u#bR)Kp{9K{u$rY(Ahq"
    b"3v`vD6rDxT1}#rtal>SbFz@R?TY^(Iq7wLzKa=wihUXCYL}#CJGj^KJ$*5$HR*@l4s%R72H?k-vCo@Q|^UGky*e}ti$~P<G1}SIS"
    b">inKpU%8*!mPdRWyk9yKWO%xo0)%ZTMJ8yGFlh?wR_FS`5A1Al7oBsqyol_KaqH^2IZp(-KR^6^@03}U9l=m@H5hP(;m*Emri||w"
    b"Ieg5L`6rH)r;&KZq)on-RrY0+y3AP%u_~BN;A3nl&}fZ(-KhLYSkXr>7w(l|r>`G&YXdcSMwdoZtgv@>{>$!QoR03?ZA|^ctpH9n"
    b"q;Ycw{VT|Rj+sbl%=7?M1eLARC{)66NUP#bf;8eaYI4<)*+?0@la9|A!dc<g4H%gKoRG?tVW9&|xo|&Vk_WQhCJ-o9w(!oiJJY5k"
    b"Ps6k5!N5kT8M;UeR$)gA*4CWd)Hz(K)dp-1ogJ8NG;Byh^oZ|xSNOHq7oKR*d`PGQ!Ej8bIeLm3MM06Ye2qMvx4%!H5yu0Z3;1#)"
    b"1vo0A*X94n;nJ?w&Tx^0Zg1P*l+^q?LK5IJcOyux8nc`cR2-#e$i?2=3R=qfv-q8v)iCL@#>~_k=dm-or8|d)6JaxEfl*E`)8-`g"
    b"=U3$2G|`_uY(tVEDwJYruW>A1tA*n5s2wCo=ocO_IxT}DG6)f@t@u+z0^i@PU2EF;9uon2%Fds*$FS3^qihLGnXDrw_2#jq?=8Wz"
    b"JXg)8rdy9^;|Rrg=OZ@whbL`1SCOLyr_?xn?UQzqq*i*Px+vJE&bx%~9o0`k(sbNk8@sCm1s)Qp0*|GA)>$E`=0XM#S6jW*_}}AQ"
    b"s$*-Ucnsxc8<pB3I^Izf3pE49FBl%<iYvGfyVo@Nzibx=ET}EMr#@vd3|n$XP>*mO_LOnGJeRh`Kvocm|G?d<r{OX;O$ia?Q44f!"
    b"RXRJf^>?{*eXO!3m~EmZ*NQw0OqE%!`<QA73nO7_;F1ya_g~eBPYhozOFtvvn>=GBGvbs3D8WBg?h|R7W{U6&97l?|%gAmkIy1Gu"
    b"-cQYbEZ2sEgyl}kil7eW{?M|AZ9b}RlQ3X$Zec?gyIrf2cD!wzf&zJHd^fc{&HkR5%)xVWpB>XMrMPNPVx7_X!CF%mUd58g(G$^A"
    b"z=5W+fw=@6j=Ff@0cQ<D`e#)cY;=+f&FfK+B#4KJ*h9)3CKN=VIF4?MV!yWNLK^vY+r{6c+q>OaZJr&g@HnlUZjoQ^f)}hMj#3xc"
    b"h~TEt*suxj<`^cJmoulaV8@W^l%tqVKC7a$2GCKQn;iL23(29=Wxl<_;FW+f3_7&*s7wipMX<pdBxzG6sM#;Rxh}{s>L5(xlN54("
    b"aRZDRijAVoteniemalOW^bGR0Rwr~-nW=;8AOpGW%Zv5P+%HWfFhSgWs7=3FNAhKdm+h#?Nc_NN?|LWep>qOx#VSR$8t)TGq-C6X"
    b"MF$?e0K+#;+^APr-d0*Y##hxzvBVR!4%OVp@1hwdWZ9fbT{31dIXk>rck`QV`*qPiOa5Nd7+<x^+k(ZN4S|*Ly2^_2=mZ2CK3?Fn"
    b"tS!V(h4-jj4!L_nqGGrQWlhk!D^9#`k@CTe*k^Q(*H4-CJs0KW5i#7`2(>p*pu0t%lQZh5)1`!66kp)q6j^Zfw*BN6;x$wgZLP5Z"
    b"FG#ZWzBX8AM<&MrhBk7l^?ff02LdN;CfOkLjxQ0v6`_{Q3Lc(km<mmAm<Z5L%UKQ8RNwLq)m0CQipk*6<yB(RqGTvb#capA@TEKq"
    b"rb`-)&!m=U!v!&(@&W*$_yzrC+owsNWok|gir*oH%Iwas&h~16{$RiIvZU}7E<iwzcr&A6Q+ZOVPs*Yw1BTn6?f+0AUv`5d)uFSR"
    b"9?KN@$B|ykaBY_ORSz>ckG;<hG?OXRxQM-!Twv_{m%t{r`v47$F*1RjiGfgsh6-H5kkKX}2g8q1vXb|In-C<yUEWkZTQ(b!833af"
    b"1_wojpLZ5D5X$pc%(Oh^GE~fTN2B}rzf7&Hqab1{QOm=Zv@U(#>5!=XC5Sq|gQA%;VW;37blR0|Fs4rLjcX*`wl0FgbejHh)^ca;"
    b"c%(eOI3g)9tI723<DG}nOm>*OIC97=l?nG+8|;z7Q$JP1Jic3!V#HQJC7PK$VuD}$)$llV;8$YY=Hi&4##I9~uyBd(OY!)Ols<4_"
    b"sl~5${;1T()(`tupfIrk^@-3*K%OMI17_%qWB~Gfs0gT&CJxj)MF^mHZbru3qGOFb)EKt<$iAg2)@D+Z6s$1(QkPRRV|$dbyRrfl"
    b"j_D6b+XZ(k%Ej{j*`8f@Y>&2a9L83HU9@?oLHdEb8Ru}n*)_)A0OL}66}1&h+u?$l?=~b_^$kWurdO;_W;kX?RxM*@ZH|uE*yzX1"
    b"F^~VrcV(M!c0B^1&R)mj2%?CAKdpP(^MA9bY{=9;p_EHFKO0smg2bU8KOHl#gA^glvQE?dp6s4p*E5j7J<m1#T8*~j9f<^#l8c;n"
    b"S;=ZIfl6W5-M*ZiJ;_|2l?7q5#AH1NNvkpH;s|i4sN3~`j>@P|Ji`e8_MM;lVnI#v(g6}N-;Qo3OKpil@nqnD%t4L~5&*PtS049A"
    b"_Ts*%TA@dYl@}7siP$-oXphH8R{R0LYOzz*aKW80{)AfP4=hKkv<E30KCXM^h3%BmL|6SJ2gwq5p)i$ur|FqiMemRmw=~{@<)A|d"
    b"@vi77{hBUwMsR_oOu*<2k@%0tBrGht5r1(!A7NgUo@U%DrO(%+Iqu~_Fu8Zy`<|SXp*4AJ*Cjg-C5t=;ZkDU7Pr}Z!5B=S03bk7y"
    b")2<yu-`e#qH{vNyMEJ{e^Ay@jAuT9ytOD>BC!;$e)md`yi2T)pB~=E3Rik#_=th#?Vp`u0<YjS;sE=v?L^y3!WESp8zVI1V<X*pc"
    b"&!ybCv(oCGAPyrmPjD1wEXJJu9RQaiDzifYi)p|#8v)*B1+3@iA^Q!z4YL~#<Ea!!P=NExe3#s~U@fTQX6zMdIXa_u)nOKQ*rCjd"
    b"N$=93=`4yykvFfzi**(XDX5#@@6Eno?xI{!=ZI@z&%?cyA~kGV*F`DpYd5)vi^7QuVsKTv4^fZ}`E)qNsYQs~AtO4rTWuN<sI1PI"
    b"?e$p%YASKrEVW-`@Hex{^2>TjbT@S)I>}veElf<pDS*f2RxxWlZauTc!jl1K<>aQSV}PSUP`yN=i_?YGXh!5kS-!{?Pt|YV#pR9f"
    b"&-U=u%LEp|I-&b;E`p!T)YhX2Wp_c57cfb1gcXj0Z}E4fnHKRXsc0RAPXdtccUaAVc@usWeH$G?iU2L4tbEK|`b^}$XC!e@`nt{Y"
    b"$}E;Re3o7Gn)6FS5qhJ-fQfy{n4K#=$ei?B3d}7`9`ttTw%8F$9MpUq`b5y}2bmF)rh}Jbc<>k{)k$M`y9wMaB6QJp)D!0j@RI3;"
    b"o2|V5%MZ2+z<|K)?^u<kRTtMS%9FhfDHeQP>)~<`YE>;1S8vhV6ovrA(hQXOkwvW?&J<HQ<Cb{yv#H~Z09`=)s)8~SBFg;f7>x{Q"
    b"cTTh%YRO0z8T;ea#)&c5%-jCo{V9^z*kIvd?;<;Q-MIR0dv=s!rWd^ttg7tveJM!OWr=X6MgzE)_pmA(u9`&m8UdIGMwQR!naj_?"
    b"t5DJy(i7#XA!fV#0Aa$#1x&sx^GEkluYQO97FEktf{3)npMaRsYxm?!UyU+8<muhJ>CK@rlNv1CmGtYptuNIh=zmnzG5+}YUY`3N"
    b"Cr(;fQa~NE=EVjc?b1_u2m}|~4_NENZ_F0w<L{UUj^Ps1l}gUimFTLy=sP$W<$R<p$~vRm*O44@&I-V8t#p%z^0LF%md)QP!jCky"
    b"JN2`~Q>S@|oaeg|C7D35Ya2&?pd%yuB6B4LVlD&a{r$C+=3j+I%UFy&Q>`_2>IEH1UD)HBA0n!M`QfQNZ+l|0)H{I2eB%udD)LjD"
    b"q9=h1k9_t`Xl>S@a|CsMA9^N9@A46$+UXLt;t=lNWzZ&|;)1?zu~3%oH_l|M;=*eJPOYCu#2lXvg1Iu_zf)f!45xmhlU4C7ykiir"
    b"u<$iiJ2y=i;f$G2&b~Ghwbn;bNGmoWdWb_9t%7FxHwbe+cK^S_8;c2mE4r8?-7(lh&9U+nk3=}wT^kNJK1Mx1-K^L-cdFer{R^Cq"
    b"lE7Rh5HyxAR}{wByfvBGs$?K>EudsTOenD!s<feY4SPt;KG07GKyV|77}Yj1^DGo`{ND$lvs00GJy2rDst#5#bOg<Hr_6GV{=$UF"
    b"mLm&f1UC6B)Y9n(Zm=k=pR4L2E482TU?$1#?}MGL{G{m@7+VA&afm9d&s%lXX%>mYYPZ!jf~9AL-s9<i?+m#&;8bkS#VQrFt=FqS"
    b"e3lcpz`Q6GR{nHu(J{RaREWFrk_Hn}&P9IoP-zQ0InqY2>le|0=E072%2Oz)Db-g{mqFLUiAdLBS+_~0m6e4;K$HByLHIb?4jVm*"
    b"pKdvjGMeOie$^wD&z_yO8<hdE2D2d=YBDDca({9ewb#Qpjac|T`?rswV+Vy6aeX{E2K+UFLY+}GCvzV86|MjbfDx-$(&x^Sh5O#f"
    b"dA;@M%?zG2Hkp4v6VQbdsN1a`&ZJb1Bhn{RX)4#5zO;%-Nkrh5t2o%N_p7+!Cz@=LTlK%Kc`08@uA=T!!(r_MRx+*P>YG(Nyi4#F"
    b"21?+|9m2gn{FUl9ev_JR3w=$Q>`IjSL3IW23dkwQC14ZE$YOm|aq97O#ry*OYSQbPqay~#?*VE?=jrtg>THWT@8?ExlX33LR?A1&"
    b"-G|m`eZ+a<&Cz)v38fNUi+oN>gAxF18J&VH&5e=pC0$d0nUyK0Lm^e<T|UVmRg=hERInh+KWCI8Eu!af>r(#e1&_Rd3|e;2U5WJ="
    b"*MJ;?cleAaJpv^{MbnS@a;))bj`fJ6tbOD?1)p)xJIM(_MKbVgk54QuLBc-!U6ONSsN9hRWQ=&KnG)|>LtRMXG~-pCFsHAf*FnW%"
    b"HIG49HB9!@sJ$}C)RBKao%uop>INawuTSYh|M1~BXnyh!^#J=d0U6(t?5{uv0&smo_fMzFa~C>l{rIxC$v-p!&vH$U`kmg<<r{+E"
    b"Zv#?7(Cc-zKBDCNpF)9g7C^f9D0h`KY(&{b*hs1~Y~t^*c}Ud;&}HpMim?HG*@C5;3%qx|q4r~JmGs0{Gh3zuN&t*9nWN$l2Aaz$"
    b"rc8>Ccc}~*_8sNM2|z7{0UPmcnX3KfHNyqoy*Z2=orN0e^vvN9FqsFi+fObyD(9UOM9ER%9V@~xaI%KbG<R_kFLzyZPQkAM)Us$n"
    b"ln-33S;ZcGITH=g-K(cZ+1Bp+s(atiBy^wOBpYnB#2pZ!K|Z420dX>B--tKfm9A6P>}vR!Hk9a>9B8klYuQDS#^|#x!A<~%&@f9K"
    b"A4@}vh;(<prB^GQmYklS=ya`hCd4IBdf8gDp6C}b--9fHIe6ClYN}9JL-1bIjL@`7<e2SuSa`E~-g3t*Nv3kEZp-+l@UDUpQ}g{E"
    b"#x@~jA5hw*u|H^FFPK$9*wR=4hDL*0bfl1+9)alG(L-XHqGWOgY;qto4W{Q6LA!%y$aG4#*EDrO<4O?O$}42hL-lg}84Y98VdqNF"
    b"{fC5OS@&2>kfMOxBL@<wP@V~eP?Fu4({<)E_G_s&0ztFH@ex}ILY+EO;weGvDOT8PH~L1HFwX(=VO?8_4D1xAdtt5$OuR!EWevU|"
    b"(98_p)^|+_*#FNSzFrgLDS=`Ob-(B5Vwm#6;RZ&)-cK*-NZ;l7c0Ad*ykJMyaSCJyDFKY={(=gU{pb0~8{&=X-y!v`Fd-XPr6<{`"
    b"Nyi6{W+6|K)Fm%I%}^B|+su5KE|fdUB7@=U5G&bwWl$}W%HN`wB$G$IJ3a0IV|esRRAjnqhUD4?#xC^#GJzO>FB!<0v37HEgLJOO"
    b"y#3I;0RaJEZCeY$L!Ky|__pdroq4FG;YOFVK4wc!&Dkq_G|8st6PzFRYLx0&@BPkx)AqDnch+(Bf#2^>pBGrId@b0$I+L#CF9E;K"
    b"wo!zVs;0zLvPI}u3_q_e6C(!6LrE^vE?1qnsup{9K$~)#q>AE(N1AH<|6r3Rl4G=)42v~>b?XOPN@lgq>JbT%AnuudrO^Kl&=wHm"
    b"Yi7{tDQDLY7`l#4r8Lp1AB&pwv{-8oJercfAZ{gADtBED<;2oE%qxIkZKz70u`FP<W;Bt^aiL&0!nAIMM^}G;>-NA*#J!Dky6Zl^"
    b"%oEM1%A;TzJwA&qgjHUj=UUT1_wyI!(`Kl8Aa!2ZqsH%Q_vIQ1C@Nixm(PNlz2(r+)yqmR3?x0Tf(wAkgN2k-C2E8=<5FcM=47yx"
    b"KAxNgDO>*gP%i^cj(J|D$?Y!S=3-bFoH^z0*cN}{v5f&x>UUje?Y<a59#ko}SzR|ECZL}vuPR|p=;Ymd>Tiyak^!N&&H70esnh;h"
    b"@7Z}t66WF!b@cSh2bqIUf>^0kTPUDlLKcQmdd;5FjK*r%bu_ZimHq7br2_YLA;7b&8;=c`F6Nm`x@t?4Ayj)zfQ3dS?8x93w>ZDs"
    b"qgh;fHDj!)BEOMMYXpZgkr1mT_4(qX05CjuPd>lPWoR`%8!yih0z^_q>k+M>`=!)0a}-3LLgV(isP?k7!hVB8`$xGuN2s95#5^se"
    b"yj;~>2w9ka<IO}F{9GmCobzA2NOp|~0k;C@11$yuKGkC(pp5v^02Nk3bz+reNsQR-#^P*PwYbzoem0gV#H{kvA>>WacB9=MlfIT^"
    b"*DSpZ1v!pZe9gm6ZM0}UOLsL!tj@f41)BoLd#Nv&Kt`Aw3&jftIEsH3Uf}J9JG~&v@UV1s@{+liViWAmQsB!qRT6^y!i0)p;o|8@"
    b"^|kr9^>Y5VN?D)cmNYXCb?Dd6w+dmx?Ax0))hVPJnRT)#i+x_t>7Jv~qYPY%c{9s;8n39zI@_Ci3klduD*red*EC1&zmWsGRWdt)"
    b"R4e&RvRbqf={<BJVbD^*8OojN^x>u<As@)l-~Gzv94<lTZzix|3zh{}pC=R8>-4|M4549Z28G>ShyTEessvMoxS;Nb0kDPAu3<!!"
    b"jF(5#ed~9$9KkUPGrx)IT%=47gkDYdxQJS}XkzGGM7B^(41}h**bAg|1x^ts10)dnbyu*n&PEb)J0W~|MEmQg!XsQ|Tp+~a`D-i@"
    b"$z0TVNe)klos5Hit}Jk#qttM#CMN0xarNSKb3MkS)<RU;>i#}FBqM2(7U1IJex?2Uxk2Z`qO0${7Rl$GKhl+xiFJLh$>{*aE-+s3"
    b"YL-53XXBSwJRi%F4EQ}qzFRT3S@<y8^$0GR<>IDFJ<#{$&eMH^H|JYv*@C+H5t{IGFY$NTSks!wdUkj}*}bOh^~r#{r;K@yTu}0A"
    b"PL(N?ox$MLoC+ubr-evz)`~n@YBpez=huyHhIHYxJEAvfxCgCRvbBIXTH%ghr26p-OxXuf2HF;wg6Glv*B0Y^s`Ti#K@TUq7s{vl"
    b"2_<|pwZQqg;}<GP%5DF4NxoTk#7B+{8p>2JbU^E+3*$Ho^hIuTR6yC<mlj;uQ0=LVpZxN)HM(iIog;ii_Wn;Dve95Jw#IISLqgH<"
    b"#6L-g5~7yXiM@t5eTyf}WS=hdWKm3S5xMyr(!4M}z2{E_nS~v|gRb>%k%bA$mewcB8l1zKRQ8eiluHmi+Xw+dkbcDn$PDwvm=(2J"
    b"7EgFq|5CUcnDOm`jKA3!AybT?CCxQCz)8}ctE&RR9IOEHajpS9nKNA)*qMdBg2Iyh`Fq6ZB+}CE7Ro){WPq?MJj!NC)TuY;s?bGc"
    b"#4lbzvQyc;%4c3!u3sc*+`K4A1rYzSNZx1yiCSG56Hs;o=eg3>a~@bGx{^GD=Pl$Uj`?No@Y|$!rn<}o_+_l2)yP%1!uO?KqP%KU"
    b"hk<>J^Rs|R_gasZRmmuv=)y=Z(iq6=Q0TBhP2ml-gYpUsP*~}J*ZG$~MLL?SGC+w^vN%e*;khm$8d1cROx8E{<S;|!5X(F<NKU)j"
    b"!$$(_hBwt~eZN@-f7Xw{$$o<IdK_VtD4Pp+BB$dCeQJ}wFqQngA-0I=;*=DJ@CkW8yUzV*I@-Jiofce>2rD4&s~ulCK$%YerE7+^"
    b"Wf55TA?lMA(!@6)$|?kOl=QlbTOY3Wf{NNp%2Acm>d+;uD=ROFXQLNzpXZl?c0<yT3F_wTA6^6@$~@DZsU#f1E+wBAJ1Ay-0j-0X"
    b"p(Kezo@um7@~1^2vp*CWxLWT-vkF~var@;28RxPrK!wgDWP>q7{zrmi*l|rTS&|x-$JT7e)Dsoc%^%FxfpPyMJ>DE`IWNay&^(;$"
    b"?2{i|+hqrFn!BA+kMv>xF+;MQ!-=t{;^A_<3-$IdIEo?up(o2*8ot=}-hdhr4;<02eiK|@K8YYsgle<?m?xh{vXSnV#^JI}+VZn?"
    b"d{f-p-~Kn96IOp$jBJl)@7Hgdd-xqGt52RXK0CYW?S$CEL=xP8$f-2S$adU2jY{35{y5LDa~6hK6x?nEdR;>q)bz2!kJ_edrwg;r"
    b"U?5607aA!>6JrefCRNzyq<edWxS*nY;zPWoY2R=uC>fhOO))L+k9d|s4-rhOm1)o=#$SAYz(14lh?=n#3_F1D5vf54pjd+BAGo@d"
    b"m(1quttIDOrGE?UDb(RC5e{Um?RD{(qLq#rp4tK1{wHy~scce7ETM#R_kqBp=@mB7QRo#|VyQl3ik2(@*~14$q4b~r1kY_*rYK|}"
    b"L~jz)CFx!;thU2@FSgH-w1U25$pPT2>4<khg%AmI{K0yEcUw5W&pP8zsdxxb;PgqD?6LyzUZ@Q`Mv>f{?18dXd(45l^2l&~NME*r"
    b"#72@qFiM(a`xjj51G!3M@Y~wJjRNXQ?VaZr<Zmp|fGqv-;fp1@v9qli!FTL6`ggK0FM1AQti+&=DPlOP%?zNs3>4OSBB0dGla)MJ"
    b"H&O_p;0{~}$phnUXC}q5y+gk)(f*CN`nT?2NU6;bk5aZZyPCY^&@l^N-eCXX&uy$#aM&9k;cakpZAYS|X&akPTTVX0brbaho11Yd"
    b"<G*ZZ%RQ)fU-zC&%G$_$J(7M=Coc>hg7>Qc*;-pVr2b>jLhkG(QI2^2CO?dc&Wp!&eIEt;_qIx)9-h>GMbeIgj<nO@O#fk}U^)O}"
    b"m~!LoN+3d_SMf{aQLZ*(*i*@hrSl|eLTqf-GFy(a8O3fy%?H_Exm-MBjOtXkx%xk7mA4r;^AaD0m^<zyry~uc5>uJc9|v$faR$l_"
    b"w6#s3!+$M^;zFpG4?5>t4P8L-HLHaf?2wW&)%9Uoq9}RF3S5twl~wLw9yX_F4sI$8*P3Edajn+wsJ@tUdhL>M+52-j(4kJi++>w6"
    b"55KrRi2^;_*N#%qiT-<uT3d73E~9knKcuh98P>IZLy^0J7j@X!hJtVq_J7!zZ5ZK=d3XCN8WSm<Jp;{HK3Qd`gLJ7#D)wTxz^`{0"
    b"PXbuPur$E0iA?M<;?8v0&BACFieqg&FY3=E9zU=ft=&*uStlsiL35?6A}b+gI>rETh!@fyS&t<ZhvKO3KZW)f{SBdzb(z9cn?~E@"
    b"2$|D<z6Xvn1ntW!_#U0J!xc@48HUk0RoeXy(`Ye@VXwd7#fvRCf_AvpeN6lbf#}f`r+9i&!>W5Ui`gG^5*RbRw)C`sV0qYIAs&MO"
    b"a0;QzCOvmmv}QK;q6c{^y`Q4yWM(}_OI}pXaUjtd`!>Jl0t?4FEydXNT!Gmt0jv%ps~tF{li3><>DbYdOTWHL1uG3<B7}WW^~kM8"
    b"hLi8J?KO1yfeCu4BvL4G>pqIDm{?zhh)mh?h|Q?lxA_D#{OhV2^QhM7+ga|a&U~wHt3$c{q}b<f<NVk$*rPeshR+5tdk+J1RX_`8"
    b"U<)jW48WDZO_Pa8(nT@Y?PMt|w6Cfx0cK#4S_sF<9I6Yq*}^O4CM`iSv3A1hu6eXPM&Kt|RIL_}5Oy34w*JXL;VS)Qi9$9v<&0id"
    b"Ts)gZe9@X^Vy{c(!agQ75GsuB=P?E)^uyT6$EewRI@s>y3-GMG)Hy(~ZB71Vc${624Q2G&kPB3lB~DMDFUvSN=L+k@MKkh^^*WKI"
    b"=&aMm3=@_g#pSA^ZXtppPeD8XHT2fBAAXAKR_$S)>@!g(b8Hq=`Q%j9ofMyK<#mDV(e7YfI>gveFa|}@5H%hO$Td>4r)iv4$CvZ="
    b"agM`y%?!F_WLN(kecCXAn42qA-AJ!VH&nei%iP~L+!0eY4a{;2WmuX}twIkRRD!s7V^woG#LAeXA*{+v<7l^3m~@c(6qPI_KNaPV"
    b"K6>ee&Hq|yE(*!Ar&T415gZJMM?X*{`S)<l&Td6U@33hnGh@SGk@JVwjQs*~t2RX`LE=P-fSs;&74NV@$lWv(iRmk`WS$V+lk8vN"
    b"u#*Ywdv=r;j~oo8w6(D5#{$)4bkr1;c;U1K`Y-%T7tbcZi^vR>t-9zYoRr=CuJ{(JHJeWiZ=$W|9+VWmoEqlae|ttV6XUAa?uMn%"
    b"@A+LkycV^s5iRYdOZNt;uMW`3KRANGTxEPHo?T>GVr&gpK^zFitJxAg3Tca|xE~nv-IdE7m5@95O3)ta<2y?t=85s{PsWFtw&me}"
    b"uh{->6ERl-9?{x@`wPrNwMz%=fq`4H7&h31*@#nh*tfKU`5W8v+lrWN{E&z+5l`Tj2344XCDYb{JF*ttU${Zojzz%MQx4L?L0QC!"
    b"lMmhPgaF{&$!{Y1@4;feu^^Ty=-9nf(t)6s$AkpjJKm&HO1Hy$#^P|E`({2L__pv5!uxq*^jS&MF@$P|*~<cBK34=sisI(V9k^Pn"
    b"9`$H88d7y@DooLR-K`JtaK8kVv8n7c9H+02!u*{(3$w$|!qf^N^ts89xR5T9*EVFppt!uCfzr211~(T42g;>bwmno(Bo)ECNkL~~"
    b"NGb~jIBdQd(rF2VKV06<{?JeziFijyAbNIiFQ)q~vkVmmn|uhQoy`a?8n7Kl#k?oRi%e+UdnJ4@B!roo_p$#p$FNS$QTwh%Ok>|g"
    b"LzEXl_r(L;7&}_r&)P4;j)U96Vn}2B;xN))FtY#4(ZcSdJ9?LUCC?LhaC0C}&8w~+VKrh8Gj!>eF15uhiVyNKY~#l6We<_$l9C4w"
    b"Mex4W6mb#?&2VOxezJ_clN*oM#@ChP|C!5Jx{XF3q_|LK2ba@r1J5dYddH}KRM#;rWP941{!Vz5Zw{te8k^X*Ga2m!x^3R3wHy?9"
    b"rCRbf*B`XdGve*M!<GpMuo~8!CPyiJ!~%3aMy?dP$L|gE+!PI0CM=(Qc`j8SENx1Gq{IO41{bdJFm*KbIlIPnNCO;N_R7!K$#~0R"
    b"8+3L?J2B?M7~`u+UoKsKqkP*c7qE-at-`yd*G~<NZaAvQ3QBhqU$?a<^oop20q;(!>TQH}n8Rs9sKnr25JpsF1IF9l9?Ylu5nxLb"
    b"^{iJ1<h}p{CU%nK6rlvK3?j>cR(KCiN7$j9r&xIzt1!M=>8x#aF2$H&*nb}nqwdNWmAqIxKVe<Tf##g~s089=Y|_1D`|h_ysq=XZ"
    b"rl7bw46S^Yzy0mK7!@s2nd1>tvx3$7`gTnn?N}Zg`mkwQl81&))SlgSosihRWfY7x4#k1jn~qB#qLT^Nh&$BG_zpO?i~(fU(U{0C"
    b"h9|kHo<c7A<c>|T03DSCm+L0nkh5iQSHQCAIJqx>JMcOh?k-z!$}^VRchYm?^;Z<zi%hdyKoeTY#{MCEyxpa%n3m<|kh5r)x}#u#"
    b"In=Yw13Oz$CFh?MjmYEEMCk-3WOwgpG({ylLz|J0r4lb{dNy6Der`o|2UpD~&OoNT8qn=WlD+V{@6^KzJUu<`E?%&`&SB?yGd-v|"
    b"iMca2<R>2;df9UY@sJ0Jr7JGWF@DkzOoYfX2kAH=XjoH!87AYYE1%Zm)~Mq$v#g8%p}um}K)}eCMauouW)#gp+`mZcT>k27u!<_1"
    b"FJ^DlMrZRcYcnijLelT+@WPffyn?$)>L-cwUqxFvD<S!n5U#?tgJyW5LNUunA_E9&e4!2t352QhL6R%C&ri^M41RT2?eOokMae(H"
    b"L<4Q$9$#ctd>6IRdnztq1mug?UrOagX{37Y0aLtvO+2XwGo8Z=*wt4z<WM){h_cG^*q|Xr3Tav(*MoH{I*BW^YLRnDowmz0!iQGL"
    b"uSMmV%<;e_@V00WdiwK<F@ZW9IG@3$pl^&76H^j=4keZ*J2;KBx=B>ZX?YP8xpEmf{2k^e^w`&yip)0W4QSwMrFgE#2@PJcjao%M"
    b"v3|<Te(9#dO6U}pEARn0Nw_RWwk8e8KpR-fc(9GUeW26Njlkzd`_MP_hmi<c@mHd@_ihr^m>vrAHmXuT=MbrEH#CFjE{72=-)&Bw"
    b"&ZgZY4Tr6#<${yl<SuCHPC4$d5vHl)#f=3426$@AXJx64VWwv{^kLI!ialG%D?!iNw%<jkCQKuueWlz5qX~c1|E%|I$rTt*NJ1+p"
    b">ow-t#(3$$%!32K>^l0M*6{5BA_0(I-iHzsC~y0oB|*hAXT_r1u8biO&LfTnyVc3SKC%aJsSg;@5tBOyOZ8E{n=C)bYx{VXqk@Xb"
    b"%q(!Gxrp52yl@ZRXzbJ}dJ<uQHH&SE7gOa6kg-W+nC>=_TJu1DRMSg%5*<tJkjXga$buzS@oU0Q!6~PaQ*18S_AJ^B@7ya0fKQ<n"
    b"LpTkXLF$m{a1J30;+Q#!`)aOU9F90+jS@grFl)>aXN6gR4gWHeB$5@b<IwAE5v)nyF!oVVg{H1hr!jlGG%$W$31$)ZRZ_DY+LJVr"
    b"1Bm1!Fd!5fv~L8!WMhRU@6fVO={yZEP26Upu)JihecP~Y6L#b?@FfM`FQ%B|t8qq<SLn|oJa9-QP~xKdLamEt6aoHHn0!-&9WiUY"
    b">2OAmZdD42<iQkKa1z;8bxNT<=%zhgXMbS&MNXBxFIDJaHt8t-&vS%m?J!|u8dSnkMnAP05)73eg-W=ZQ;gYb?@)fT?Pz0o*yVA?"
    b"l1fbH5}H|eLz2yS%hVKbl4>ReY6Ii0@nPZM!|on+0ro@IiU2^4u{cq_*)@xMM}Kb31zpgw51@Cu__@tpIg1w<>iT5!(`{agB2MZz"
    b"C;(zvYA56fjT#wf*9VGZ_q}-<kWbMXK^EOQ@K}eaE&AA%7n+Wn3y9vcoKN}(2|vy@N<m|kel`60SdAo2k;pv)F*&JOa7WB!2X`R~"
    b"U~oB8X{3L@29DRGdmX3G3wW1?(DBOcss_dU<Nu5}OCbN6BrPp=OO;k2q35Ohv<u<@%a*v{1$khe0ye2O0h4_9oN}BO5^9Ig(I1Jz"
    b"Ke$Pk0LijKwhQtm4z8D6a1}?zH77&scfn0U9<7>Wnw+nET{pJbo|__F?jyqzERVzG^`rO;HZD_pM1FZnVHYD94;E6cD^vc>(~sga"
    b"-wN(v-nPxy$-9SwGKBr0*%Yk4Lp|7ND@*B~AkRcLG$qo!;ad|JX-SOR*y|NKe%MIEEk4888}FGG5qQT&GMr$+V33wY@OD=elj<7Y"
    b"JQ1Fov&FtaL^ckH3}F<E-9LK!Qs1}m#YG4q#>&We>9nO92ziTEHAR8)O6gn7c*D-kS+91Aa<#%(;i<I3q`~5$UpK(qZU-IrIpIp9"
    b"COO#nuv1n&lZIUPSpy}n>(XAADR=HIAwo76zsYh$RjFZP_!Mff>F1E5w>`^u=@}%@Yv3o0<gE+(VA8Tf<99OklARvk3y}J*9y6}5"
    b"O?)cs5fP-^v!30zp#N8;3Rd5L!+0k#r3>S>gyFUtYU=!5!Ts_mrWCoJYRGKmZks1PWajP%x(_p4!JHa8IT0VOOVE%W5(r`ZY%czp"
    b"XV8QhWFZFqa-zvqvRy-v2U(HgqxE7^)(I)!NliH?4Pm+FQo17OhFqDrH{i@o04|N@10yw^dm4-Hq@E|hG+06k6l@#GkvIQ7Hb=31"
    b"kKmfAes-&b!ozneL0c-L>6jNq$?3L9&IWp~-o`}T_pZS<ty_ch^b@Pzu&%Eab*fxK@vX3*??L)=``yC3$in9e+h-JbL4wGyKyu4>"
    b"DLYFc+F(-W;r!nu(oQgi^Yap4p1yA;Osn!<8fOt@*bUI%hV7)Cqo2%n_l555LmS1%kLmH@H%j|u5`{VOQt~DcP+iIU&Az&z-Pr-1"
    b"oY75KI1x@8aX253Oecjz+g5O2oCar3(qpB?fbOWFJA)xXIkL-|kPr(SCGF~bp!JD-9qSI)FuLgf)1%N?ZO&*T+AXAVI##U_+KhAk"
    b"xcj5L6Kb~A$s5)O#s0lH9hwzXAMFTCZw!3NqNSg^>JUWn))>c+D|Bq0aNS(-;#Q_#0F*h}O}deg2mp~nb4-E<2y^9$f_puh6olbM"
    b"!ZJHy*2rhSz%0Z`m%c}2u!5KEw@fI3H0*pmXSN8+8_~2$0dbwzCohj0*vi-aKQt3<8C$Ght$&N0pm2Y0hS&_7q1EqxpQgJxPTDO4"
    b"4WQYfT+70`7pO$?{zVqN@k9;*Zg|P-=#LE~zbi^#7EcgcP^ra35-*k=zuJ`EpwQ)n^Rw~+My$pxiqfOB|0lBrhm4D_f}65qTapp7"
    b"J<c>KTqT!hhm$<CxeCl?=;*hmg8Z@r?*;U7UvO{7nsb#e_wMY#b%jBjafRb!OUrBBHe~TMjM9&04^q7t+H0=IGv1FNf<Cn^Kn05F"
    b"PiYEY-&~wrta#+potk6gDDoysJ$XCyHhv4Tq2pUGYs1<FS=q!}p!z~KWa_1{V<N8yzOBxOIL*+c9;4kVhz)g-+h>7xN{{h?1+`@?"
    b"!7P0*n42dcT>e})i@B*(@p(iD<U~LT`&Qe^$DQJhpj{k|B-wH8RP%?yl+(DwFJ#0<w}jdau4NU`9&3a29X=NaI-X+ypz{>|ajEQg"
    b"T%^jKw?>CnlYA9AzSmKU0jg?7w{Q{LIk(WW(kj%}zL5tWAd&9;tC-uCcEi&VIjv&m3rl1BNgDykKaIxq+!aGDw`J;BEbNq)de#Qd"
    b"L42XhiM7*TE}+XOO2_U6wOhp>u1PzJ-M!+^t~9A9=v?1S7>T!@tq<6;TU!lYNr4&=E&MFjm`u$I>91TSCX~sh5Kmy%B7U#<og&z{"
    b"@ZI9&*jY3+1?ekvp<`B%u^Up}xHs;160|A@D1Mzg!#N{Xhp;b%K8@1-aDv0Pu_t6VpGA#!O%yd)(}Y$!6kL*Ry?5TR|7iDXBp1fv"
    b"l3CE-nb98=OLcW%SK9=tNj$9Y#g9e{QcKDM_e0{4;x@qQ&)kU!MSZIw<r*}M6nw804X`2$93A@pVuXn+cy6!-Nc(4Q<<%I2qXtgh"
    b"o}^wsdqt<|dD|1H-BivOP<D6?mAatQyD1nXz^tC^iUcZ7qm^FiwH(fWO@K(8;}07U^6_~D?G`o@os`RxaXI}E&=hbVNdgpkE!m4-"
    b"LplZyDuX$-0no%E?-K>CLtuYoj%Tb^X9V~JIu$RE=iJP`wi+&P$6;_u$uz>EvJfWT%n?(xHj~n1!GzBy85B?T{$KfaB8zx<^c`(a"
    b"uY5a1H4!6KQ%#3~b^I9-jWJKvyxWy8wuar}fG(zChw8R@lY3vS?hS4zEGPc#wYO)46n{P6wMI(Wm~0?~96!imNGxG9Y@S(7_bu3g"
    b"cz;?uWt668glRA)-eB(eqUxNG${ZcyTGd3a+-8iFf8<~I-T$;k1$}n#8E~USy}(>rR%Rx18ORyTNPriDyEfu|;`{O*jgs!vbNx<h"
    b"yO@Bzf&ri=cU!!uJueRB_NzL|@j66fz4S_|_77Bu*5=!=n+CD%h(!bWvZ*8Nr|d-lV;lr^kpd52mTyTN*Q}H?r6v`YwL2zv7Ul5+"
    b"V9fR;!Qfgphxmv{%nE>fraU<07W8jJh;$6As6+H=(ELI+cWISb{eX9>4$A^oeg)uLG$136pTWByBrSOCvxJ8^byb8SD$}KJJ2eQi"
    b"=a1rT7sPg1&WW9F<26-q*#M}a(hS-wI=XR3M&m{nH8Y`IkL|2-n@|%6eT=Vba_%KKXIx*5AcL-_ZEd(*LxJVXiu8o<d=Wx0*_+_g"
    b"O90M=^0n3@+Tuh$VEYn)$WiXW$e@s3g{RhF*-~#KKc#{}1}Y8zi@(LuNs$NKJML4_ID7$*B3v?*7t_wEiE6kQq5;q;nRzmvk73|5"
    b"dDc)K5~W1Mg@xyrN-~q>p4g&H`PNeVB}#Xu&P$S-NGW^AxG@fC0#EL34<rpSU-PC%O*)41#w-2%nkZTi7I-L|ZHXYDPG1!JWt@j8"
    b"wG#ug<Y?cH{6^r`ne4i1g35{!1CuG}3K68UN8#GiVW+g<C-0LE{9Cx@0dlk%7C?n2Y|FNw!hCt19@RKZ3R9_L^z5;75!>y1=C=Hl"
    b"WlEP;JUGn0!KpyUZQA?RFA8+XhsyJSX(0Sx<5ekZ2d+Ov6~09N?r4Vwp087KtG>x?-R@DR)p)S7F-o3yh5qrE;plz}Pp;pbvy<>`"
    b"lb4Boc%2DGE8WeR=1f>sJ0JgR!zFN^4tvzN;A?nVY<2XC79B@7BShZbQ*}=Q(sUIfLIi>;qUwE#EAGfYqCDRIU2wwEud`aBP0+$Y"
    b"r($J<kR|3~xOVY(_V=%~33tWmxl&6oKV)5)%`Sql=q&1Ityq{l&731lXfdsD?3#@|4>-eh`Vb_Oa6@?W19NvqE%0qW*<s@U+TX-("
    b"L%fd+he&~@TzQefu8dK&bEn0&o786ZoRqjT#(#q&z$OF(_D*pI@a7<x!cLG?g^#v&*Y&0SQ(H~VU0=-zxU5P!s_!UyJHBpOiVIz!"
    b"KL12-4p!TH+w|tX(FadkyS>o%?v)Vx#-JhhSexq*5ry93$1Q|s^B8vd!qXk^rff{DjtI-}tp;*4;uPViC@_<Y-L%4C<%g}6KP}>z"
    b"^p~{$BWv_~*OQWTj$)RV0=p&)V1M;EI<+dEA&ikJgroGPR}+YBT{p?%zR$&1$JT5bH#^@!!?uE&lnGZS!@DFj%5T(9&le)S<I3zn"
    b"cFgOgBAXf^a4)~3bvI!emZR`YKL8!88t@>~`^L_DxSz|sW`i0Go{*hqXObhJIBn}nByNC_2}5BQxP#0%Lbpb--H!&4l+9tutv&Ag"
    b"!}ucNyC%gEb3m>6V|1g$pUAiZ9K~X=En!30pFogC(G=7F#+miEh(}Mhr}=QeJ-&GVbfi%kDH1Ctg(r|3AD=?X>Fy0WPJ0MRyj7N>"
    b"-kr+R)Ok0U9Qm4kR}P7O+aSrOuBx21mPxvVZt#o!Y;@3keYYN}LKOS5{EYGGwt?4bxxLBVEJV1vLp5%(b*maSM&*rf&O=~&9ghzR"
    b"cB25%C)`&I)79Ji#?~IFji9io>`Fioy_vLor)ZPmz#py@n$>HcKfG5aS%E|atK0xL(kW*f{aD!e_ps4gxWn{@=m#C(f8XW&h}*=>"
    b"_n#8)G_p9QLkI!HW|qBpcYaE;^x~c6=)k2x?i|jGh$OEGIASUf(<o1OBRKw>eb6N6+egt+sY<5ru;}#ErVbOi{bS)eqhh*{;+nn`"
    b"E1-3^;Wn$!{kCe`d(&Rq2n#*SM(dzf%m=Xwn|7Pu@4DQwchTBN0FpAN{&GhJirl<4TKqxI&5UwOd6X|FlQtJVu>RJW*bN^0Y5)m$"
    b"aSrCj0@UA}{tzsJtYP1pRDWzqgz4QUwNbG;1zCK>(`g_F0o!iI@BSx`K#h;&`{fmc27nH}rdRB^Dz4r3qb;kTQ^c1Y4v^%ca68=Y"
    b"bfa<s?7Bm3$+H*t4$?s_Wd8`rV&R%r-)d)bV!wj?dB_FTs*X)o5RY`Rc7~)KS1-4;If<J}u6i1iK-lTRB+eU+jU+K7=v)L)wR!P~"
    b"t_H50w%idpv%Vw!KLK#!4))*1MM5SwMM-0Ajyl=w#6tXWWwpxI<|>Fn0=XHN$swTvl;G2~sC$niSU}q_(u{^}Y)bu^77Q+LG=93j"
    b"J>d*u-<TVDAdiX*XE+5p2W}Zt)0><)WTHc}!pFj>w)4Wg3(Cfv+alrm<&1Qc+k_sEDQzo95|UZ<S-G#8$4-!N!L>j|D1-;oFg|As"
    b"b=&Wr0r=n?cKjU8J5vDx3yQsVGOG+`tw2Rrer(zUsp9@3&B9{UlzzGL{^*u(Ip;|-W@w}dg?EoCjy?3-DJusuAQOk()j~`^m9+R{"
    b"-o(f}HWjdYm?C4*LcVpseWBWLbx{r}jdwQ$-;(qU1k*oI;cf3Kia+bYMT+Z>pt&7r%r8PjyqkQ3_vVT7Fq6Ce<3(yj?P))!X@le%"
    b"QApYAc=HY`CR#WwCdQUQS04?dnaz7x?#HO=Q<}YhvY2*~aJPWAyD~e>YuB1yS4<o@hs(Ru=TX!mpe#lwKhY222t>9lW~k7to9ej^"
    b"SF0Qob>8vEc*|5^LpBxs&q4_BYGl}%L?$OSSs2@7Rvtlq#OHwd+R3e^U2;i^%{!Lo9zG?835FQbK9EAi&Qn-=Utv6(V-Q?Wi^c;4"
    b"o0tpG1)<h$LL9V<mdTLhM9utDQODJx={M1@nX_=yhL3FUf~bC(-0cMJX#5GhT`S2^gC>Y&s|*9!^f`5nL*VBH>+qgAjdey1^}z7g"
    b"vkE{ZX@+Q9fU5{wC+JJA-hGVbR5r+)>vb(Ibj15Wy+#{sLTwE-JNUO~Y~J#^4$_Wyi+zwsXnl#X%w3xEH1LyXq)Hh{!A1+<%M+fA"
    b"aofFIkJllayR1j2O2vm&bWRUf3char8Te}1anOac!YWY`ZcdBV{``GITh^nl>=wPM^rpt~hr0$0r->Xq_+4{EkHvnGSb172bx9#M"
    b";;(@wzJ*_ff(VOh1SXWLd`k1uomf*dTTS{ghQ**?=;F8kp*0~HhmaS3))yF|3M*7aZ79rvbviB&p6WNc%aaWYD5dyFc}H<gY@rUF"
    b"5u@Q`)n7Fb!t>;Rl`&T$Z8j5ngR=G9CkPB`U*p(v!aLuNWZx08L&oh){5@MZr=BWejpw>9E4pWP^=C57Kwpp^R_#1lR9Ct@;vP%Y"
    b"bg}IOXhcV41q79>D-njWlHsa7+NmMsJx-woBnj+xWKytAgZQeNUHtzhL!|g7SEZLXi^{J@iP;#bGG*E^=K)FpW|`f>yz?@)J^Qy9"
    b"c<G(gq<=EnbCg^Lw%@00l5h>|e^x`fHZf93&lSmkyB4mVXQ?ZL&53i)VxlSzf)d^j?mG&379xi%0-OL`yTFr$$Gn;@xAO*r%d%9h"
    b"oZ&bsmN}16EV9|edwORH2qk?L8{73UVslw+bAijjKDwUOZ*zh@l$w&DL^?o!3h~OFLd8k}7y_{-qUV7rUt62BC^j1Su5g3UEyiH&"
    b"@`5%sjc>LVctjWxEoR=&ouBxrb+@@{HEkIU*921}=Zu@5Kb+gdrnWo)(r;i^O6nNdfp<bHI);#u9otuR^STI*EAsL)-4)zi%5<Ya"
    b"tpZXnZ0QjI?f80A%HwOrJ@)B~IW}92Jw;Ys`>HD``^~*_Q419Pj9HBy?;(ZDbsjN|rE2+}I*qXI>z<`eu7u&7eCC?XvEw~Qq>u`S"
    b"%D-l6RrGG1ruqaSo@>_N?9&kMGIJLad8XvIoz!}ajCAs2j6+sxf&0r;GkWAMxR=`lqCUKHH>G~i?kOm6LwguCFJ?QSdbQ<uS6+S)"
    b"!rKEK)r9I#n<*@q{Vq(^HPVMAwcp|nCzY(iH9p;X8BK-j(1d|gx(!@WX(pF+c{)1!L@C|(V`YPQBc(T9F>!+Zmm7IphL16b5tv|-"
    b"7u#KcmJo{sI#R3>STK7bAiSJ4c)d3XYG9{=%4+W8wvfmUGgjd&kI2Drekc((TrqM;PXQSVQXrsn&!{{f;kO`5uuX!2e~DvSnS@NP"
    b"CYtf5b{oVxJa-y=6RaGduE!tBIgq#-P9aGRK?sG|t%~DwKy<s?@L1D@QDr=paU>>h1ZLVdi^BpLl;*!;=jP5thA6r`ua5}}p&stE"
    b"w|(V)NSLHit-e+7A5PRCYr+NM!vqd6>{+VJ3$cS~E(}=9Jn*Ma=+u6Z2;lgCyli|%rb%6~IhI)&|3q6*>*{<#eq!lm)aEz>2pjDM"
    b"{LSy}t9<C{`KZrRr))<gyNy$X=Lo3F-u=r|dI2$+kS3?gx91rkChEl04Y!caxK#K1UtzE!r&dxFXQp$yQ<T42^U$VW_Uz2Z^{A_="
    b"@<)ojik-4;D3ha`|GPjoGSh(FJlyG-b@c&>zeN=l;laxbm61=n3b}-48x64LCx{EE#>{ku`RTI7D9@AqN@YM{q{vSGWvCp??${;p"
    b"m;f}|=Q#CBdXO^ztF$W)__kNJQvV-#Sb>n&u(}^QDWIqs$ekLnb2VUa4^n)SnxZYKf{n!#@X3>_56Op5YAC@pCIJ7K4%&^#EW2Iu"
    b"wKu|to}o5U)KmfieoC8?PF$zDWit8}G)1oRj)x4oc(@yWy`z$>{T}tXNcVwM;jJrr+I0MDSjWa+6sA{Z7Ss+6%7ez^Dph`{Jd7bU"
    b"V=a2kBihRYjm&<adg(2%`B<10lQVNuPD40-3Yg}%nC7B%Nwd=>;It5Nq6##qakdR12J$NiG>s@R%Sg9sYE!Q!j4^yaDvkdh(eB1M"
    b"-R>H=0*-;bjey0&C2D5$vgx-%THKfVflRAX-a%LjH<<rCNU&VM?d(GX)X<ZXu?$Z%)J!M4D6Rl46=_)}HC-dAK`%1`U74FG4>ii%"
    b")%E;~iUwGOEiZykrMx1j`qP)spdgn+tuaqa<#J~7kJNz+SULL*ee#s^dF;=pdt|}VKxN^}{nnqoeG#VM#HxFBTOG53x&I%06er7w"
    b"en3f6V1QGOHC(bYLhjq@p)?0ywK1$x!DKpxI?CXo!PHPxP<N4%uXO0>vFS=<kR3VIIbz^`)zzZZ$~4l?h56+Ii|zY0(_rAYj^_&`"
    b"gb0K|0JnY=tj0$?l;+`_!#l!R^&@Z8{?8LT;2@g(y$;nBb9P7nh&4bwGb_(dJqx7OFTPSbyNntHhUQmzk6Epv<Fn$|HS5$(Y<`Yr"
    b"Mhf^oH`O%F3QG%ESltr~kly+6rc16Q69=d;Y<X4JM+5O!zS+=Pq1&8XtMk<03^11enaZ`Mo(@*thXAJl$?mbkby)ebDU1oW$cr)a"
    b"9B*5k7aL5fejx#mruW%7JD(v$GFqH;Hf-*LE>CvAI(}Ute+oe*Y4+LFgmnt7r;TKJhYJ^0KbSqMnanzXgWALC?cxHPvf@qrO&}D`"
    b"*fU1WZKqF^N@R0EMFXmJpr1AUd8&StPX-BXjBw|aoVZp#MznV@?83Qt1{&@Gr75r9-0q#&Gqeayq2EV@B0J(4T+J<=5Icf1Nq1F@"
    b"5&O5_f|_RMQ~&&05;2?^{0xv`2fica+*6~Gwgbm!`bM^Bqg~(^^uS}`3aL5Cyc)hdAIfA}Mm_I~_=bW-`r49P$;^#5mQR!cSI+{G"
    b">QNMMv(HoDP?PC-XEqle7MCfS;fwQf1H|Y{UJR7M`&J|ipIf5H5wd$Z=S2nhK9>UD)*oCg1hwp>hoAl}`5gv`t{{Hi^aF8P8q9~z"
    b"tD+diAS(}IS{w-LuI9n*c7zv-JK-e706&{F1^NLBI~r4zC7MTMzw+$x`p66mr3(c-P_eFB4DqJ%hRbr##yOOxM-Q{+i#2~iV^vto"
    b"G`kPMU<#95MHjv}uJ!fwzmLhtxWImTVoubLVl(LKR6{OJtV5H@J6*%v4o8k%iNX4=WpAS~g=(}^uM@%@l4Y;+-xxG?uc&}2-2F)j"
    b"z!f4-D6%A5QkoO$?t&n=hNU{f1rihj*x`S?o4!5~iRAS@inl@G6{)plA}ON#BFAJFxH-23Kw~n?O?cK|ld=p~j4EAku!c_O2%O3$"
    b"!G)GW@u-HS-b%vETsF$dktyhlw#jdfmr33GBKMiZ-?FuA?-cUzD?hhSfHsBwDlb0gvaU;Y{{h<N^=v;JDSxOXou^E!9@>R<Y<nLL"
    b"R5SNu0T-Wsi_|J*mYDq<^rMx@wg%H?{7(_EfD7zW_V3Pe($X2<Q?mWrzTL$8(L51M`-KD0-ugTi%ZBN>T^Kq8r?2e~_rh_b!b2mm"
    b"js~LOp~VaQM7bvmJu|LSgQ3DQrTe^e7Y<L$h(K-#T_<ALIZojI)Uv6&s`Rb?jSs(`?SI((kCm}j-bYYXV^adjXaXp3yZyqgbaz0C"
    b"(K5W3Gq`TCYG(32@hWKX-v4yf9nRz;1GxGRTqcpso(GCnHD6L#eX48yACNNZy&-KJ?S1oV6#P#Ym_-gxbo5avTXm)RLICP^DIS2W"
    b"cHM*SbE4np&h~XzV9)e~7A2Yg*sRvLkmq@iVk5=2uwy<YZY`U7Nc-g+We4pHW1awB_ve_prlkH3L445=l$<;@aNPe=h(%j_CYF+e"
    b"g7|Dtsd5`Q2pG^!Rd3XTCwb^=rQV9^kU#AkK9a}e2*zu<!MhwbXK3#YN44Kbl`K+XDbJF{k2WLL$|E331yJ#YWQsODfw(}^*mYAa"
    b"w&!Yx9y<~~&(HSR!|oY?vO-JPtY0UeD1`gf88CE1+%K$Ace)1kHGOk(Se&so<kdBnt#gn7QIC&0B<|+NvnSw22vE=g(b`h<L!y4)"
    b"E>|6|#9BT<`Q&+aR;C&e<P^fjv@09KRDJVLJbFWf^FqZR5H0PL09JK>2~a!fP&(SyZ82%+`LojTV4J;BZ4!J`?>Y((Ye}(Yu5bj*"
    b"D2ZCu*LV}~BTm#qkO#PUM1j+m@?!PR?o;EaJS)dWx<rSUeYI`BgUJMEb3G(^ek0^$R~yU6IwwVOOPQj7&ri)oph@AJn;hjoZb;%<"
    b"wgGSiA8!%zB<yW1fHE3__#vj0X7$F|hW^$NrnP`8i@n{xnACUyL+l_r$AJ(%cF~vnoMM28F7$NLG2GTC$Dq<^ZF2kRVHLcR=C|(r"
    b"&r!bk0Z5+O(bA6XN|L8I<!tab8<IToUkWjsujHrPDs>%aef?|R#8Rbyqf9En|KfV-n293pb$q*o$AE50ZNEp0Do(AnuHIbKi2`7`"
    b"NRAeS+@%7iWymilH@zde@{-goQNrpg13}vSaW<t*pXUg;%qOgSrhy)0BNgztP@qlS4ueAzeng{s_c*}59VdMqA89dGAsi#2FZ%$e"
    b"EWYXWdT)7RdM`V(q8dvOOX*T(l(28p8nGDo%{YADzq{11m%PYO1zBphcGMWk@gAe~e#}?oQrrFzV6cJq3%G(dZLR@Icv`mL;ILzD"
    b"5#sJaw#Al0vJ9yGqfINjr9L|U8(m;<wpArGg|4j+3k?rzX|4>|6QQ_A5;NZm4KSUcBDcL{Ke?3!BNb(yUxE!pr)1hCwT3eTNsaK?"
    b"x*a5cZ52b);$;piNF3g9RjHndn$QxnOL|qFfhGtIk4$f>=&vg~r?NtJwadlb<LR=k*G#tEe?4tq#ZLkHEk??_8|Mc*QT<4T<|%YB"
    b"HqKd;xiVqN$uM$8Sohy2r@ec;zSSEO3l@TcjH|XH5W~dogu9^sgVTg7m_)vqpb4h2&<PjZ?-63AWd2=@7m+*@OdD>crCF=;k~Szy"
    b"7U%N!YiXLhE;)`>7X;!L%WrU`OE4oc(LlJL;LkSy`)1iS?VNsfz@*a2xl{tH5n)yq7wn1uI3u}t^yN)9gu)WQ_3Eq|Z;&E1-D&IR"
    b"RMjB4j`d085@h+j1?O}Iovr|`Xx&v$+0=HzgVdY#L7sWr*X5wW^XaKcYG$Gw+o&F#lDb5rblLuy?H*-2pD3JG`MxHuM_>fi))KMM"
    b"JdSg2wqK5rHYNIW{pG+<Y(VU)U=iM(YgDKB^HfXtP)X)QKs3TK&oO^j7F91VVPoti<U#AyGhg-$%Uot_&tE6(Xdgx>u@w<@A*vGF"
    b"RzKhYMz#L|V<0qyyw9F>wSLo>z6H(;qv{H>;a~<N8nxfMdtbwJeB_tvSmIfUL6u#AvHIhaA-g9@G%^e^@P#BD%aZP{4i=HRFS^Hm"
    b"7gD-Td<>$<La{n4xUf-%QAs~_&MYf*<Vsm;J%SjB4zZDSVkQgrdrEonVw5bOy^RzFQLRjcdp4T|SGE09nx(WvnX`V)W&XQv-g1k9"
    b"q22ufd3dhkc?bCw_W#hIw455#SgD}>1AVgQ^)g)pZBCAd!8?Sr05y%zis40{sktIS(gjZs=Vg{G#(<u5e~}w2jNV9T$wYqp60lsd"
    b"A6M{?aDLc#+pLdjR!jxA=-!!t%Ck@{aG^O|rBm_WDxbpgH}$q{eOpxDsM^^{>@zDzPf&`3c?61vkuv{JjM<Fvx%mAFn}ej!LgYjJ"
    b"v*+706OP{{4;0rCSvAQKUNkO~HG?YDjD+#=aXaVn8!MkkdpBV~C#C|9cm%#}-0V*di$bQmZBgEzhbWGiL)|8`gr1{OoccLTN+-RS"
    b"xm?*PHr;3&a59E|z`Rcl^onZ;C$yxbLz@}1tpls*Nu2uDj<Vg6m9RgLb!PEwVD>iC6hQ5W0N27_Lit}XCdtJVIgaAT%zxYuF2bdI"
    b"pGV9_RLNzzeD6rQhXFnwo5B#R55fp-=1|lAkT#|>ia4TGbY=y1vD=4;*|5RW=;pT%6XPXE(S!%$r@_3|BcW2`_+HNJOkev3^gi^g"
    b"eu=$0DkckhIBM3S&m!e!y_X2AcJ)GHTv#@?AY}3Pr~GuAiZ^$+!1em-j(Jd?M2aA|B9T{lu;dGyabWN<irhq+(gME#bKcbNiX0}t"
    b"+()Pc5>72duuEyAP-J%m#tR0g-O(ivJ|3Sdw&q4Yy~<mMe|vqjR08$IPbpSJsbs4}yO95R4x8aCmq7Cm>~^{Ee^?Kwb%+7Y#Zl~o"
    b"Zc^TJ@Ot^AsO=pXIR=L~E!x8A5$gK6U0A!u3qidmfO>ylzlmoS{^K#YH-*W2@5(Cd4pT&gPpt<#yRt3X?G3nrba~@=Dx+iXT7R{!"
    b"(i5L*EExiV75cj{ecI=~FEvS@@l^ggOx4zXT~?~yI)0T)*nirv3^VGezzCNAIFXp@t5Un66%W*4$UMW8q497SdD&!Vk1&zXvi1O`"
    b"Vj{$!2?k|8+4x1s<OMR2d<=&FCXSIs*kdi1OWA2&YEn)%MOMJ1;n{ITavAd}BQPZ(^w4~@;BCbO+3wfU1``E!zocA!v$&nm<B2f!"
    b"Zk@gKBqt*;znP&HXOz$!AQLjLwsz)Y)(?~5iSrb;8MC43$+`nbN|u<4biC)Qeay;8L4!cQ);_Um>-q;&TIJjZlAT%ZifE4U4=&;5"
    b")qe{)o5c!NBOAu7fn!9s5iUhAVf-;ZhSg(zcd3rk?FEW*8Z<rD6>FnS5iLbzY$Oz@vmq5z8h?;2I{x<yCOm!s{)quA1Pza{(NL|R"
    b"VBH|B796;#`b?_IfE<e|Y#c2u@($%8qDxHwS`5ha*|$K^j;3$+e+P^Lm$5LmEL;nIp;!kcBJqy>Ut(D2RlBMB!9UuBHP=D0BG~8K"
    b"3%_@tP)|X44jzCWJ>{<C6J#TH1GdA8j@_AQlKG2PQ7=t~lX}L7;WhNHd2;!)L5%QbcyVa1otDC`NngymZX`q)AEgItwEB^y+waY5"
    b"yv~?ff-9gAe?l5P5P6@V=HTq7<~s=j$Zan{S5~`T-~7T)h-EWK?`6j$<WlhsIh3z6a2K3}Ij>{il6W<6zxPI&;s1hbEZKN>ie~qh"
    b"=Gi+FKX9p5OSqk#V10p()OdK+QJ?IMc=Df@mP#tGz#6#`n6{uiP2b7Q`!RqY`K>iHBmtsVTwaJKO_Fj)HqM0ARQM4KNqDpZblX7|"
    b"n$S<9U%NuQ_9fwx6MLvX02lJl)hKr!f0NyTs1TK&*2WvwR$bVH66E&6?z0n*Tr<6}3vZ2|vYO1zWkY&AQ{r=(*!)|!Cx0c3jps-G"
    b"tax(_H`I`IMFWUoI@DZs{MA|$EOx!w^h2oA3S{@;vP>fnmRJ$`OA~&e<Qs~+`%`Q)iTp7?F#zOz_SLI(gsgc!|C-ka7leJyaaI8>"
    b"#l6F{?^{XgYz>}UyWrm-fGO-BKbZTc1%?D)rf@T-T=R=cBWdfE(h%?7cCNfsepE!;>-}%KL-&i*U{<UNISLo|3fym`yIzh;%<=WC"
    b"8-*rIT2fR(Nq%m&k1I?n{SCHmhYFEEJzrXqSzsy?bm@H}0hh=_AO$K0GI*P^pp9po42q+G6{3LHm%U)tkgZV>gxFT9Od2|e5SqT4"
    b"{Je_tv`a>^&F{qJT;rilCLB4NZ|$8LT4n;=M5%c0Th>MfG}fel$ELa&ggy^`am(0Ah#@LBj7lcg;zX;8PsaM9l`Nm@*7())Ox0*%"
    b"wl_>5%B1OX4T<Mhf<jNkZ?;&T{M=$w)x2{#`H)i|{HQ-HP4<Ka*={r2f}FJkiMKS9AGH>CcyAZUhi3D-pBU@{0av(}#QXb$E=iHQ"
    b"-HH#oF{eDcB?Zb2z?IOV0}+fqfKsTn=6c&KjBKe}&P<XX9uwDoJV+_&>^?KDFbNP1Vg|>qr&9@xDtDK1j>xaR6kh!u=oXZn<!sW>"
    b"9<<ERlg+=f--(a5D34voS#3wzQ$lyt=zx2Bdsa~+3<X4*J~k`_Ec`)7ppOlo3@yRd_s9!)$>NYf?U<K$;-hd^6HO{5nQ`Pe^ah0Q"
    b"xF|h%g1M63iMg-6^>quY=9~L!kzB<V4-CS-n=Kk-n!>w+-KBynn9s!4QGFx<F8QKtPNDQrHu59&MvEdD;?gklwo4A+l_bx!ZXqO3"
    b"kIk!`Ayq>uZJ)uDCPnJ|ka;D2V{y|5P!*?K1X;v192fp(xcNxngq^K?0Cs9YQ_Z4ddve^JS#O!4ii6C>&gT#>@mdgtD5E<SkPlph"
    b"r>TOW=DGQvb~Dv~RjI5H`D6zwdZ;MZ0v><4s(gG_pG7PhueInfNMbn9a;J&8f>RB#_BTq$M{|gQN{4il{TTRVEx&YSTneLIUgZqK"
    b"<aFwA`tK<=zc6S9X%8E;qp|yZUz{NxAqx!IdDm5P*;7Xcr^TLbJXZb@tIOwEtW*A^T7rJ0U+pz(gZ*P91keGXTZfWzNc8&sl!|+D"
    b"GS7>#;ke-Cd^8rEMKVnLOwk%K`(P;2a~Bt$r|Y~z{=z~YebOcfEq0y31f)C&=XR!1P8evY($3$|9w1PwrGJf<1=VgMRej<FXK@&@"
    b"aE0`p_fgP7uk<|m>qyTp9-#uL#G&2g<9^9h8ze;|$lzvr$|uxLDxCCG5l+^-+C`i#saW2xvi|~Q)^)eLA44{TZEbxjHE*8y%*>nK"
    b"M8!Nk@CI{cIOW`K2~d+F2fY+m5R?kOU9|DqYTps4nJe-e+uj<x`9Fuo=B!$3K}co5$o?&?MEvDd)087EKhqj-i?6fB$N@;uX-FT$"
    b"dmd@iqShkC(&BoEU<&9&vt59VlGx8RbRsOac&pAkYHQdojq%qn%3(-a|1@5R2-Mf_dM#oNB+w|T^GhRow&%;|EKP#?c|_m4zt?wK"
    b"P4dN2`9x0we!T9dOU?{QPQbPq-j2%Z^*ZWyE$X~ygn7#!8R8jPw|rG6kht+q>x~JcaNy@~>M}V9Z{f0B9l8ghZ4>4s;}X|Xf0);{"
    b"V4;vgLKUb84MqGTRNI=;I8U&(Q_vwCD)`~RE^AS*sqB|<p(kCQ+bA@`ze)Tck}2ZaFctEyfDYB4dtc`;4BKg83Jp%{d*+37Gc$W3"
    b"tl9e=u~&#cJC3KOdAludrOh@gX5J+A#766wZ`-VV$ITydF(n6xd>T7~mfZW(*WIPqYPApds{$mSqREeg>+~t(a_jA(3C0z7m^av&"
    b"oXlh?T5FJs%M|lDqlO%7;Zz}0oO09F@+B3re3?U(O=Qsoatrij{M@mMK1m@XC{?#9oEwkp<YJ0T@YvI)f;A&G?(m`Gft@he!L|pd"
    b"Sd-!#vXmgn`QHLisya%aP*G-#>q#xmTgB!>BpLZ?CjkT8DBYzXEpo<|QsjrRbr&JWIjpyBiSGhCC*T(Hcxd;99tg5aDy}0Zm>Rq`"
    b"!;$x}hhi;+=*;$%s%A|}9Y7E<MDCWbg^wbYpLd&1dLbSbLccnq4CQ`wPyE$wh^~-SnW({&ge|A7JC*#QpxH7tXRyP%4)nUi-a0RI"
    b"ym}!^8cOTBi@9eJRMezT7qVDRp<kS+1G{BGBglL}a4?NL)}R$Kg#VrEKqq;N3!zg*;WCzaDP#6TOzs>$3Lc;d@ZepMAA?C1-f*cW"
    b"r?YC7<9L0WScr^{n1}0ZL8A?DzM<P`cd4X+qtg)arw>fx3i>#tFW@J&LnyDGq1HT+_V54Esg3VWn{Po7KU&|5b2~Efow<ZUegp2Q"
    b"bmHvsENa&gCCw_AdAk!L3<{-rY|dpZ)A}?eq{qua+R>F$O%ty7>BPOj*TtWq?{xSnAH&YtmBk*^G1Jx9{IWKv$Psy?EBr7+*6Adu"
    b"_zQ;O>oD&^i#n30uFsHL*~w+^d_?Z;lEp_gKYRVJI?$jqms|yi%-{H;&qkQt=|$`ypF_?m*qD0L?fMqST9XO6s^=<}VB88{8&EUr"
    b"9r|hFAFy^~l1y&XFZ<!zN26((9#}F4LoPA>O^cYMPE8)DVYNcx+4)N(WG_+O`@I9-B%=(M<rNgZQ0ggFKBBxGYp5_PhEE8MVYL0b"
    b"6^~07^G6IPVhTTVhqK9^wt*-boI2Cg`3lTOLY5i7IHopWjYKRS+?2}5Botz6vW2(DQvnqVmqZ#Q@wSr~|6(E$?b871_WNK>(ZYl5"
    b"5{SA6f)1A{(ZOo9(SCaVh0vi&y@7wKpD9`MwK4kHA!GxX$Wnf0o<ybR;k0?7Gt~r$=1A?wOk(EeIsN;@yik|PhN>2-EnTvKv8hl>"
    b"U>=hG$x;Pmon+&4UNJ1;3CYdIqJ|FAIRp7p*3#Cpr2UK+ZP(ikA5GjI(v;6ntzd&`tO#~Xk|8R7`Hma2s>vVOy&;tXcic4P7-zi&"
    b"8c16!CQlqTbI^_*z0(%M-7k<vd;zapeiB^=YIeD;w7DZsZ#K|0f1ZRLf|Ij!2dY&;nWXck!26!RcJB-yOY`R?CqM-74EAz;&l9S~"
    b"w;z~^!EndYL8uC*!_aC?bHn=MSi#}GeR1iJ@tfJdAhKhdtB=3W>2}F&5W!+Vcd_Y7W>pkUh^4xYT(?@!--HbU=WIiUB8cczE2-9j"
    b"LJhteOSCMBEcp(k6}+UY;$+ekAg|-XtY@77J01DW(?Ibnj94-jln)N)A+AfuD7TO&W8amPaj1N)<=OtlGPafOl_2K^IW9qL|2Hk@"
    b"TF;7vO~Gma;({<0htkR1qKZ8v$b0j3E^uu)X0DWj-aQ9I&eL^72nVDxjXlGnVP-do&~|Z9<WB-ki)BvH7C0umpB1FSZp>i(LM5*("
    b"RJ`u(XnGrc{7aKknCjZ6>xLyH(Yn-*WS^?1%<K*SGePx&*hrl-J=Ht~hv4Q-X$vZ|v$!wMPY9UgdQ%qNzsV!2ugnuq(fC+mbdn9)"
    b"tEXo9#1ar}Fk>@(WKN$EHoXD<I#Nx?edUDYiZP$cdm8pk=dD|6B_#fxl=$%MFEf?mq?=(-d4ZN)?J`|Q<lKhMz2=qUoMA*s0%~*R"
    b"ER@4GJxMi$WkiL3sC%7iny6CYI44MeuI++Y>Y1xuBWGeK)`7M~@+PyLgPoVS&8?5gkJN!XeXq7jVaL5e&*tdZu&p<H-dclzVB(-t"
    b"t=oZ$3EL-bv1Dq8c@PpTzkOxw`h`5(@4`15HAq|o`BmdS7@)(IFaUwu(i%J0YfvrCBmHHJZ|iVf0Wmr~0B0upWVgtl%ESKoRFXe0"
    b"h&;KS1W*FS92;TyrVv=77AITV-CX}oKELHHG&a{rCup@{;Q<z$W=%tr=V(43;2`-}v<0}s7STkYJc<{vHRY6tHOI6o`7oSqfYt)R"
    b"k;BVS%9#P?eyHicJ0Tv+Dh^QEZR%Ac4CwrWw?DnlXOr-#f6NXN8y-`I^2L}*ChBoNI+^y7oQnFhaK*bx3sVnPW>RAByr5X;TI`w*"
    b">e@v~^_oVq(aAsSQ<U}*Sy;hx|KLNmP@J(@nd6VSlEWYz7S*(?iu>NVZf0{b1QieLR8iL7_pYS_1gbI6{gEU7u-HuC)EWUUBewO~"
    b"!`*a){5g@)K=6AsOEopHUf6q@+Ww=~2-M&9`Ci=I81BCK@xQvovaaf8wBVkw{7vpi(CTHmIkYo(xeA`j#r1CHRe9%y5IrAG@hg-i"
    b"iy9}-SSyk}c3^75cf7{h={W;2;JV!Sbl6If2XKTWzbT}Osmz-8;fx}NSbu+gEB-+MP$j5lZ4T&l9*xX}b2a^T6*?buc581K4Q)%x"
    b"XN5<*5G%e*Gec{Xi0X=&BQ;xN=c8C+>-NIwAWhe#YIT-+jM{S3nLXH!>0kBo>Xm_`U+-t}Sr{ymGmV22k;1(xN*~^W?fhHyVxi9z"
    b"Dfl-e6~ncobE<y<QVV4}KcA_wa%Mzo`&d_&3F2&8b4Fj{qCWZ(`lXWKc(V(;+!Lx(1)I<X#yPwxQ|8Y$m-$XSpA8gVv~~P2Br4os"
    b"0^37kLPHPd@=+iX)I)N$)!+v(82v-ZPzkV>3^4U^Jj*(clGgfXP&S``LXge<JP~?5$`LS7$jj1P#t<8{WRLy(U4cQ3X||?)j$t?9"
    b"eX+idqjh(68Lqx(Np!5PeDiIorO^_(rs<ymd^E=HTQ2*q2Az={eWtySw*tO4e>dG<(h<xxA%te00jH2LxZaTU(3zy07BdmsauMlJ"
    b"D`PNK+;9%<`6zVv&fea|IvPEuVQ7A-VBWu5Is|9zx(3EMg#YO)(K({*P+tl6viZ^j4$=G!L^+X`OW#GYXMyqluIMGvYgV%df}HZX"
    b"R#|#5*bEZnXG!W#i0TpiWm2H%I&_Or$mNGw=6&Sp!FBi6E*cT5t&4+RKk==dK6<i-{n4T)+dPTm9q21RDYLM{bpyULCj|n^scN*%"
    b"i@<Nk7AE_7Uc0`k0RG2+f2RolmaxDVAI06z4wazEyB5gsi?0@{oCf;31EfCP+Y`O+14{W$?|KMzFK&hUUx#R6`(niPxTjtY3uS;R"
    b"I5>ppDHZ@27*yv0)#n2Nsf3=)CX&x4$Cmho>fPL+(;IwqHcH|M?$CMg(@&lwp%v7iJpTec+`P%@b?G>m<NXh5J`FX<mZSmc5EJ|`"
    b"t}(pa4g>H-t#_*q=f?KwOC_{j__Ue3p^g=U`8r^<nGp^DlM!O5wjurK;)8I(C7EA_PB2Mv95B0HWX97eFMNv*S)_NhJDiCkXtVh*"
    b"8lH{am&6YM`0^w_L4F1b7}WJPG?j9xcD0~(pfjsQ^gbtx%G<TPOv+=!j34-cg?f)kN^!D01TZyAV_m&w^}YqfPe6)CpPX+PgX-J_"
    b"=dxbj__Z8y+R;{r?n_0see&IEV|k}Y_l>`Jl@wXfBlUHq|MOU8Q)B<4FBWUm59<=(V?7^aVM99?4(nC)*T@IO&8U>bqKQoRB(i%k"
    b"Dd<vibwNL{NWag;j<U$c6S%Q%63@DlV;D}NRmm{}Uznr$go+xk?k(3OYMF~8?yiFpPm5sf{Q`nVr8Y<Qw4$gb$)MC_opZB|SlCp-"
    b">EWyN`~6MH7|!QY8$_Wz>TgDrc~UVT|Hz$eZ5MOEf#hd~bH1rL<xqpjAm1=y;F}|q7UceP|Cw@a@t?=T`@84iko1O^>4=6{Q1y%H"
    b"p{#uPHWy-m=v9wz7%5J!2c)!Amp-Ml`S1{uf7VGaAV-b&T2ULmA|%{uom~-NsQ#z3r+7~SP0mM8L>@WpTTTaH1k5qiozLvsUZ0Wj"
    b"8Jn<>kIt(h6o;Dj3R9Z#V)OaalS-V)P`_ZJ0;@}b07lfcnsB!kB$6iz1I+^;(i0efq>Ox-Zqz56b!_Pp1bWpqg9GF^Q~<B^DE<4-"
    b"=QC_<{~d6{UnXH8@b1LAfxiPgPot@@!K4-`0c*1zC$39{I!sNK>1)milQPy$l~#RD5>igSu!CTIxrmDeWx|ZTFwmtX%6bW1_Yy5J"
    b"RoiHS#}+523kgk^=lm0sgrm>`QDkF}q;~bCrt-;J*rLW&YxrF<4T*uF(yZ|s8e>;!V+ggU$T5%f36e9xEDo`Nl|&bkJX{(PFIsXZ"
    b"0CF!Sz1s@EHpI#4Y$u_KPNTa^LkQU!IqLVTWbaFO^p+>S!Lr*n7EcC0wegJs$w>qd!|WTlvHY%#V3KvZ`{F$IadPmy57CJu;Y7zU"
    b"LHoFul^u#OlKEy7XmTb<JI!S{V6W)=@Yh637b9WO-eIQEZY@VQpOZm*NR%hb^>octRF&_M+r-WRe%%0HziL1JTZy-KFg(WQTp<D3"
    b"tIvOoK1k2RV=-?;1u_?YiYFJEE2Vr7%REf;nv_Q6`+wmo5uf||AI|7c&cov5s!)U@$Lc+!E_B5Tku?;jKAboXt3Cnpr7r8QO4H;)"
    b"L0IOOaqzJti@;8=)xL>~_xo<|<Tm%XS8G~tI&DZr29GIR_t#CZNyNWZzx}H?4ZXL~!whaH0Y*ES1^-B`QkZn3Oq88Z!8%W`kX}}B"
    b"kL+%VPk$pEhrYTrzF~D@#3ud*Tv;CH^rVwZ?fmWg@e2wuhmu=$-8Gtnt-V)h%(A>iB#WGu6u0Q6Xb|xqZETx^{_v$fhELhNKd3LA"
    b"sxP+V9j)rQ1m{l0sMOG%xx^bJN(MCrIG;Ev(IzK1!7gmv^AYW_u^%k342`)Fv>#dFVaAJzFoDL#y7m6aWhRW2V_I|s##6u%L7NX9"
    b"z-=;ey0Ex*f0*w@%47j<!|Q93Una9=O1*!0$&UCCqr+#nSR8t-w9R>?2<&DuY4;D$tvQn;AzdH{1fdjIuvgPZT*VV20@AONb^;Nm"
    b"raIXt4J@ifDyb42U++S-sqw|R@&+>!G?SB|V*DZ0dFVi0`^ky1*4PKRh6?oPT<|8a1cR*mV{in_J=L3==FA{*+rAkfOT300H{(bL"
    b"!XpsVi?E@cWZeTm!-j4e#Ai}fdg>b!)gpOB7lkX81)Q!X?xYnnQHu0tz+Py<^TESU4|H+)9>$awwEh#eN!S_9cpY*j-KSZ5j2VX$"
    b"N#=5)2ci?#FHttUP%@!%^}_agPmCM9tY6nzgo~-e<Mh}so=^B1?Rx(5ElcP7{~i6=OI<%CYPJ%qIlNac<K}tB<8)#z_feROZgMQ{"
    b"BJ2y*bMpWEuE&>;LuOVgX(%g~1&H+1In-h$+;FOHjC%E*AaWn_H&chhTGQ!k?2v|=T(}u||4Iw!qVK$P4ay;%Ko(0y>$h=^&Ik?I"
    b"92j5DUEItW<2xh05k~aCJ<Z@Ua|7VeQ-@}~UpQ_tWp!t8y1_zJ2{Id>RXd_wk<=P!h6q}o=8vb?^OA&v)@6{s^{16X7{AYcdD{>a"
    b"h-CG5^RH&=&*vyZb6T&^o#$+E^iiR!OqE}T0!lReL#J33v^bPmpW&EkPtbXw7q_cQS&Fre^?||^r@Mgq2Z9;M)VTX#`qYCBfjwo)"
    b"6CLo%i&XW}%bz%J`0k!j2gQl%N!?D(lz9L3__nQf6`V?StLcF>sP+BTU%ba)>Jbh&KjPa1U?xg10Dg6iw6DM@5x5-t`ZN$?JGs*l"
    b"lIW%T(xDiO<Ys=^{y}$z^1U<v^>>AHq}~J8aX-RvSMUBKobEFj<OwKOGa~94C2aV@YE-)APCW9y+nYOJgOdIS99A`xTmFFF%X$M2"
    b"Z?xM?q;XNXa*ZUaz)8C`?dcY%?bTVTtKHqOOuIR~R5MB_TGo?b7SUO5ivt2rv{t)uPmaJ00ATA|JN+>vK-XV!UGAjwTpH$V@e7~#"
    b";J-*Csl|?dCAc#E8*C@FBblh$jNpc40#NUvA-Y`=D^h!IfFy_922>iRsX41l#_af<zCxXMe}j%P|D(O1BeiMAEo8#;e>0r*a}N2)"
    b"b>=p5pZGWnq*i>(rB#yupF5we)eAV!tR9ra=S#=8f~MR!xo(+li1COf`=tU0rMMXZ>$srK!5fAmw_f$TAy*&fY*WnW^e()uNUAkP"
    b"?G=eA_8If&GG-8srNLkYrq@u`AIt=1;!m5lWOqEF>GUh(STM)QV;0^Hc@d$4YD6KR2<dpQN3j>Dk6E*f7YsfQxz^w4S{VH41^I*M"
    b"GLRj=C|%>2)2D2kxI`R}r(X9oPtqj@m#@sHn${3W+rf~Am|hXjr=~lQUWa-Q^?hS~)MGjA2M;u?M_N{)cK_5SJejGJE-&O=O)*%p"
    b"lLyEu{3midexH#>h|%H9=wx+oa>w*!86rM5uCN4HCHU)@?7V|Bn6jFByTM}WW?#SDXj`#6G?{v~5!)(^yV&55{SLXJmbjuSmki?("
    b"bJW!<A}@Xuuo`GhC=*n5oWUez|3R@W2@3aVt1?Q$t6_tAkgKDAadmQ<5+l6LYGO$@Nw!(|nclOF+IkBJ?2|oGtnZMU`U%S@mdBYr"
    b"DsZCb0$8<0U}D$q<J;Q0uyGZ8^Pe#6|Nhy^_GsYrw^9UTvu4#eJLa_Qa^ILp1W;p&Csux8J4UE>>}25s!#jH8EMeyP$@b{<nJ$ry"
    b"x#;<hv83hk=w8bI;u&e=tw1`%hb@L_Z_2Y{RS1Xha_-7D|7`3`RC@27JK@9(tUHdrR{D4aXmufZ|HI3Uq!Aie{PV+ZrD;Vo#XX2x"
    b";i2w;d@?)ASILvs=8ORw1gE73$eChYx-x&A*@Cq~JDplS?<&OpZ_zcPK8!g=(M-A%^y|S}iGt23kCkVj%R9f5k&TCy=4)HznrF3F"
    b"9i<NT(I`MJ3_O=x8eV~wUW*qQ@GEH`f3|}~4dHEMwP6t7`rFlU_Tk?)++h_V@#!=22eO24o<gjU#-<xP8nyK&C_Oc_&Xs^W`MDZ6"
    b"N>=&XeTB#=-v2Ki#cBWS8P60xKCYpWty*Av?FjAA+GCxoa>vXon1NRftuCJO53|H-?$x51Vy7l2Jha&V2A!hPN0jTS*-LV{2oKSb"
    b"`R|J$Zwa6^S!gN+zRW}PlNqrv3+XgxJy-lXE9`|Vsn@sC-_M)v7Sd#mUOyu1*;&_=2{K+-LXG;=hlm+ME~g%?@piB$Vdz+=`?@37"
    b"J}b55d+L#87li9ZZa8Hq8<7N-EO~w$qmBY$>NngS$GU}B+X%9pLNdXc<9WViIHw|+XrJ%*yVl~e>+hBAqv@ax0IsaiznS<z=_R~&"
    b"-~<P+HE`m%oR>$GD>}CDJ~aQ{!U|TK#vrVISY`H&>TN&cw=aWxfIQI15U)~!vw~k}(G5VmA$uByo}iY#h{ZN!3El9>?Yw9Huy$uJ"
    b"b?FX~htg;h7X>UHbo?zwxvY=WDTDMW{f4<c+0?nqT0#iMq<r`Kce}pYG=V#Fq*Ifsxaj@>XZT5+(oUK|1!>DKRZqg99ba?hkzv~E"
    b"d<NUg8=i`4v%k^^d51YpJaiC+IG}mP;yMC+>;rvV(MKhRB3hJzV2UU0(Ua5NoYGGNWy<MGc4JM2y@%LH4w2oUCwDWvkAa*dw@t^v"
    b"+z;f*aIvJ0f=Tj>LYs9_a#8_kYHc=BNQH5fQvI?T@UVU$_SPL#vqumC*qSNOuEfsp>rzv6=Ft<TmRnf)6lidN=^l)c!P2d!ECMO7"
    b"1eyXS*L)$TVKovPVM5ucrn5qR0QSxyspkz23I#&!sfbxc6ds2CrsI2TXo*7dXSr57G%8=Q&T+NqI-FzHr`DpGBDG|k)F|Z3hg{<p"
    b"8<mfn-6tSq=nO(9PEM9&#H{_$2<c@vc-Mlw0eJu!0#Veb%#OFpdT>UbTSOHlE4&vWR`=^dpfNAeuw01fVo+qSTdHyo+;{F|8{jB~"
    b"3yuy_7H8IR&~~Zw^j}WztA=xP>om7oC1e(EkJJC5@iQxn^Ca&-bpzq2^o$MBEOu8#DXM~3XVens>Gxv_(r+qdjBp~$hpq0pVBOOV"
    b"a`Gz3Ean#mUJI@Jpzixt$byXTfHNwfwyboI(7pY4<x)?zY$NB8n3^!Kv5fPM$46l5AEm6ML1JbS(Hd5)uoHklD{Ry6&<dh|V7~G*"
    b"XEAZ$zw2n{gR@&4<Xsx$?20QX@+mp*&W^mySh+$rzCpphhiBgiI`e41<n;PB;D3W9?)Ez18iz3Luc2`BOZ1fF!N`^r%&$ZvvX4pZ"
    b"x$lZolDn|GYPLZh@V_{luGJ2=*?9c>ySzq=7l}qYvxim1e=%wrGlQdE*i>n~EtWNV_>fh!fqzXc>)d?SeX{7gO8MWe<2-#Ii-%SW"
    b"OhyI*@=!$cvls6WDhG%bujBz=WS4*syHt4LJL>s9`~;l>KS_-87Gj=IfMIoqr1O<LnAowsngKc3!@Kn1>vQ1wWYEgKeJE(Pa*AXe"
    b"B0O}4xFHQ#%}cNdBOuV9`Pzh5G*8Q%fy1gpr3?PAIBTkxm9hL~l7CQ~?X3fRD2q^Jqak-%8Wp#kkH(w3cI?D(-qnc2LpF#lqc=Yl"
    b"w5fk-j;*CMHM>QzWf8ZzEphFlA^0$&w08kLAr2O38sV^v^UF4Ut7!qzu!>{Y^9iWW%eCt6%TLBB9=U8X6MhbE{Im?V690VW%kozQ"
    b"GE_p_nkk|9oHLvVf`Ph}U1~9W8=kTMp&dpD2<BFQZy-WS@}@y#5Hs5<uHTxL2lV-DK#lP4kFnylAn33!r$*D0hkYKJTN{)qGX<`?"
    b"EF87BTG<UwlS)1bIIC%3CxAIwW~{+uTtnk(Lpj7l>&1DC>G9G08U%Ip+&4LhzA3ulb3p`lv&REiKMyt==a$D^XPL~SKS%xlX3_|F"
    b"(0k(dT6#A&?$+tZF)xBsfXtNLz%@|I|HQWuH6N`Wk9v;*;eCFE#M)W;2>n3R{Q?6|d6`RL+Wr}OQ46T|@5zm48gOifxF42D1MCr="
    b"A}-)jM6!dHi>JiOwT04?TX^Yl7D~*h>IgSx^U0<Op<=%;NZ$q^hIf5ry`keYd|vA(qKfGiNpSzq(d+n%g4Y|sPqzgZHcnu*O?^t|"
    b"Zm-XnK%>LINmJyq5pe1P%fXP1?6+mtMOG~Aa>o-~`z!I)BEI!b53(%Vpy;EQO~T^~1GiAa5y*@wUR9J&E}Lj8l(#juN$Q_mpF*nC"
    b"iHOz*z>&RLLLwg-;uLV{@1FL|*rux6`T7<JmwD}pCh<qhvw{l(5=YQ*2wq%k3*d7aX8rRlt=g-?6(pViZ=8?snZaS3Myh_NMni`4"
    b"+j0&X<ZBb!$h%EiCbgCv#JPfwP@5ukk7e)X|7!pmwGePnAtm8Qe{*o*LM38Hf}Pg+{Fam1=yNfymr%(BJo+|En7Abh9`&eU=~!H<"
    b"W>1GC4H=o8Y|EFtwg2(5-=?;r_hH2c^wr}YO8AOj*r$ajon545ULpFqvEDARp_C0!lPwY!8@LV<5@$0bc)kX6&04E8C{E7QW=Nwc"
    b"VpNS|D9LEPSVj&!{CLyG!aBbemNNg>HT<CDr`MEa9Vt`q#7!iWj~;tK2cVDLL<X*Bvw41-2C$?nxw9z&yXKJXtfTLr9{n;j5PQl6"
    b"SMW^BzdXY5U;owJ6bguzb4}aM1wF(^w*5bS4HZNGqjES~IV;<W{vBomCW8L*$e^3X=_g0!Qu<=qiY+^LGJb7UvZ_Hh+-GTY%~!p+"
    b"^iF*6RUkabAJ3f{z9waDdRz}}HMTo+ybnL;ccVm|Lcq#9(z~1{q9WO;BbhFew|HG}jWFqtI+#_~vk2DQo@b2*L-)5eW|GDzy%K?^"
    b"2yRmd_cb7ar@0Nyu=SB?0KG(6t`4-A5-mDn&fC{40mJjs20l_t^|iSDAq2}cre`QXL)77}ItI{Z6j}I$M2*5<EjeSbDYB^ZxX(^$"
    b"0I%kD5nflplDZHi9sx&VXWb7@=&G4DqUatmEaKpH2%48E9o}MvtC8$L9;<zko$HZ1Y+|{Z-LX>O#QrpEB$t0p7)o6K@l~|H_$gl6"
    b"^F8<orYn(w8@z!TN?rF^seS(@?NN>Pq2R~_0H7Li<hYQ#y!k5}_4#F?1S&Q0y!#!aa8A8FZu`WtiQTp-lJz&{R|YpR%7NUw2=@ic"
    b";Y^)o4G@YPoLy+%x8`zk|3-HLDVnFm2PT#)?mU{m@!Z1k%bC4IbK@8>Ff?>O`$@0w^&@<CPv3PAh%inB09PS<9vgp~#B!EHj-(~R"
    b"bXKx8{d5F5glrh;25_AfT+$Uk!j4r^SyPW?jSD^hMjky>*z?6jgd>gAvNqJ6{e8gVLfiOg;l5OWPJcU#7Wm!MQSFoLz9R`Yu?0IS"
    b"38|v$2cJfJl`UtVhrJ@v@x4R`conPsQt}*J$0*040Xc8=O0rN(k3y=C@W#Tgdd(G!QftRE6PH=`2Hb5NfPuWJf!|4fSJX-Jk~B!#"
    b"XaBUoLHu;THe}jclSP*F*b5fYASkQP5OjfBo~VuuAeP^UOkaEO68yVq5Y2aSEXu4M+vw#L6S5|BBBwp+A5=BB#0=Vls{N2x{hB(f"
    b"PNnfINeF@2Otg{Ix6$QhT#tIeDW#fR&NP%*W`NRrS|k~XF8fTz?~z2-`CpM0P2ongkm^*~<zxYE%74~KKjD7ns0$Eiy?fFj9_=^@"
    b"=~yms#j!a-IFmnQa_JQx6SrR8MZd4Mu$N}?b4vc^NKN@B*I}I&rhgWJ_qK-r3gAR&AdZvCa874_=im#3O4VB@nD6SC5zD}w{EuvA"
    b"FNhX8Zog6LrT?#}2g4#hhL0eMCnSE|qiQQ72|A%24a5_pik<{r6GA&wZ8(^Y#PHcanEG=_;SVgrpc`F9R**ev-^au%FHHSw4dMzm"
    b"h^?wXFk`OUXh*3;YQQp5J^6$HpoOh24>kbZDsoQ~882-CZF9>#blaPqLM80~D<3xEK;wV5BD;w74ykZsCCmCbzt-|x-cb=!0N|56"
    b"uZ9K5Uf`GSqh46UrzZ;19qxgszs5JB;>T`Aq`t27cU^Q^&+8bvuC?FEvgm*5&}53lqlD}Bv{TX?W2}8^_F_s4ewlMf1o^+Al3FbC"
    b"<nu-PS1Rvv6SYwOQt_RYg}Ww^vkLv?^%h|)!zigpt#XJ+i@>I~8|73r$RX%UFyGRJ0RVRGEP!9puZ3dG69OL;%CHI~k#}Cy%&~3T"
    b"UMg*H>AK+ocf?zaAUg5Y!gh%)xWXEP|BQpH+u}ojj?Kd|d9oK4ff%M}&1l_p#^Cz9TF`^NPYu&#>o?ZHjnS-;{`jZP%hG%ljN`>^"
    b"UFdV1G{~*M9k;u|4nEZLpyw=vBAYe5KI=NVXAfVMq;C6fPniZ02K>oQ&s&d~-7mfg_gXT#7sVplJ`Z94K|O#eWb0$MDAqh;&6wpG"
    b"kg*G{x?4nukh!;!ASb~_)VU-uI)NCRym#<Q7~F$aPgkbTE;ZaWyYYUNt@~^{k2%$(@BhY4!rC^6@z<#Wmpq#Rw+mE&?_+iB=uK%|"
    b"D$=F~q70<qU$#u_k{U+SXtX@!!K^M}i?wa_P)%;`xOOuCcNDI{P^0;^%U*9L4N>ZPmQ!L|hq)!TCml9iu0qWPVIz!UU6izaTT~QM"
    b"o-ycYe7K+07IE4oHa<h71?e)9dPx+a$8lfH2*PvomqD^5pkTG`LpDSQNhfLD;5K<shuwpiU8=;kA1iw#Z5&w1rmdcR1bUq#@h#hU"
    b"gmWwF{oSmr_+I>dl2^FcW^QiJfS9!Fmm$>j8Z%-l7uVG-@$V%}o4s!J#qZ4)5osKB8|@tX?EcjQ(79?O{Yy;tEA2YoTh<%9#RG`K"
    b"<TPXU)pk_gr1q7`7i?v)-5kj9=bz(W{bF`|efqv)w}Rc)5ZkoXfOrqjvgTP+g~zC4z0^SSc9<Eto_J(^ac9m^p-ahi3a*jOnUQ#S"
    b">-hX3R;05$c)EP9y=*57B5_vE9h%P?u1RfOL+M)hT-s_)%n<Omvpw_*Vx(h3?7z-R@OpLF>tbc`X--q*&<F9F&^AWb36c0Z)7}^z"
    b"M*U^(igET|2@bpGEG_rpjp#tL%uP>CN?)G0s(;t%nLWC`i8&}8?tuGxS<oHIv+TYY^9}@^@@0wLRy?!eZU^MG3>b|aaB$6FI$~CE"
    b"i0<KPc-oDAO&ZWpqH{hAkE+oS4iB=BVe27}pNrhF)KpX@;hyrh!9V8h$a6NWLn;lA8)#3wc@(+9B^&na<81(+2%d+}<}TDKSJ(ad"
    b"<nW$|SS8i9^8DDQ|Cc6;9nF=O6u71?JE3@P$9{sl;<B?GL+ZTgJY{BwIq?t!EjLWrWpG#%_Wwyho^U@Rw@dVX<|+-<|DQR)$Km`L"
    b"=^HN8Yq{A*q1A-)SkG=XfsEdtxpD0Ae@(?qO0S5P6^kcj;=wRbzg@wndwNY|m~Mbm4zc9F!?C^0hiNeu1_e~jf<BD%{<WI?Ksj(K"
    b"6je?ZF~2(3$mmkIF1vJif8k1UG0Rv|*EC|yWXSYY{U}iNGMA7)vXcBppXUg*d-AE@J}rZz#e|{c=GT!_zVN&)J;5$rZObd5!ExcN"
    b"iii(`cH_IuoiPa<S`UIt)Z8VNiKoK6PiGPDjs#<K<&EsoNcXk`ODV)KzF2+0n}`87BIP+kJ<q9(=7b(Q$1=K_sw_oi$lPVUE4eE>"
    b"tMxWTnRGBOhyvo2ElQrSrG>ISEeY@xPo|?HDF)z6eOU!~BAw|2*RD;#)NEnEmD%MlDMX2f%M}g^tBTUW(XQnW!EJAog-V7mN75?$"
    b"QRugvZmPs&g_FnD3=J1T2M3kU*Blq2sVoHiWv4RJDDqxB64{Wz4wTZHlME!q8!yYs;{H^pB9dO%Mxd-iR39{{Pgaq%UqPK<g0q@p"
    b"fq%yptU?Kp<FBs(YM{9$WrE+ut_s;{G@RihG~>+aBYECne0m<+W9Nb$$+9l8okaY@G@F|~r5&hCBQ^S?X<2DxShF8)H=PKNvwr<r"
    b"P)M7Qx1PL?T%dCpM=tJe#cLBf{{cU`%Q6(s(kEOesaH^ZyCF}fL*}Yk`SZ4YlqR286%4RDVDa$>t6)nLPQUOe#+G9(y+~P~)%^>F"
    b"-L|2;&_Ip9`mq+&ipgw^79k0*7-$B;YjAR_UiD$0Y8VbqMnDBQ#4gnhK9(#l_02dx%+7-O9)KBbKNKFsq%*&g6(hCOiojD!h{BKI"
    b"V8uIkrRP{IL;p&AA!Xu-;rwa)(I>8GC#NV6=w`=OdN7T+y?}bqk6e7!75yP@8B8kP4l1%rO5l%)pkD5!z;~P|GpC3;Z}`k_s%aI&"
    b"iu;Ll$0MUh@^T_vfFDGsJy*M*4sem4PCHFNV3Wv|<rGD5x{6;o@#FMD6eNA21gg+lWV*7%HE@?70`G5AoM@!<N!pms<n=rZ-0nSb"
    b"O`8j9_vooYekDaGV7h#ITsuJlh#CRTZfqX;P2tgRD2qQyr(-;;J$qzoWBmhR0G%O$MF|INyt~cCY%{J*rm_B1oYl6{Yty)OrTmO+"
    b"xTG@s>Bc4fW4LRr$&>E(>tdPQCyB8d4ju7Wgj%*QF@{>WBOdl;``P>FR*gTHhI~VN6=^y7M`J=j#N_AHhf!3-4wdd5I#=eQ404u*"
    b"j~JYSIJubKJw1v~`Q%ksXYfFZ6eEB-IxNF`9+WX*1~N+X%?``DLdguEMQt<MbaEh%1}C8SPM%}|=_O20xoo^vv-ea?<UeMqhe!b="
    b"MBfS-x7bK5eKgyaO*v6B^U0u~NHe}Lw+FOOP){I<f6$3e<zRS5^Ic~Mp5npHNLfs=-0TVo5Du!|2@HS2+b5(^-Uci>mOSR#5hvxy"
    b"lzC20?%=V)lg4_P5GVB~5lCYGw&hW9-B|fZr0;kyPQ2)8SffMX+2+ce%_3AYxhF`<5#0g;vKe1=Ud0|W7$iUUFmlcJxPPDZ7$M>u"
    b"t2)BklzSY;^jmF*+k-Wm6wLVCyNQ7+me)=eKCBU;!BIh0>p=yr-?fYvb1RU+hW!2eP{Ntwj`SyqHOW><?dS|LLkbn9ybV%d`FgA^"
    b"M)fZm#o$QeSVX_$zoI&9I1?Vb81jR)c<NREd26y#Q3D)_k(cn5)<YxF3p+yu01Y=Cug>+6sYlelmb7qfcn9046Uj~gKV8i)TWzD<"
    b"^osn_{yx^_BB?cqRwv6&?Z!2{#>=|9=$SmYC1SlRK$=y{Pi9Dm65zon%ai#!m=!HFKKhjyt}O?j%I-FIL*q8-oO+|qr^ENMH})8%"
    b"G&E>yHg^-QN);GWI#1s%^^RK3n5i{+?v!8I6Z;$wlX0hEQ?b*We;ju_o%}d38yqIQZXnbM8s$$WN_LVwVD)Xf`Ehhd;`sksSc6n$"
    b"tnrMSvi4~*a2tc@Qz_^zfHS76VR!^U^6l1PBr|Zj)|9Gu(KXcidxypV{v`uS>t@?`1BS^g)JXCUCP^T+rpj%|xVDI=_Ft|x0O?q-"
    b"5u$S-KTBeMRWY^p`TmSK?;aX*^Wwc{7;D_gv16;4Fp<WgF{U=YA4hg*`xCS*ZZ1xn-fx%L?7Lse<st$6mlS(+XOme&j~hN_S)0^d"
    b"qZx0KqQwF0->wzZ&1J?%(Ane{FgM2Vcnf%;ljP%7dsiY4Uo9r{JAz6*$louOb012Ys|cad6e4V}*bjcvpEHGrL#-~BM(1>mH??lP"
    b"Ugu>3bqbRZad<37%Z<y0b{+G|uRMkX83|39+o6X~&4s#DD_0+LInn$lL#W?u^C@k|HqZX|yP!u~8YIjFlsQKQ_b9Nlgg<z}R7JPL"
    b"I<xL@IKMkGB<@y8)0tTVU8(40^+>m%zYA&`s58t~&%VVidaSZW`W)GD)(_h2ruUQFSH>?{-h2n0PrfD#1K6czcE+ziA~p<!;Q!UU"
    b"bxq9V_tI|#jtmy@9h?9kJNxHH@d!Lsw%EYbDZw7vU<l`QTg`b51ML`)W2;>T$!jfx-jD+qLuw*Tt-8JV1I#6}^$Ps{mW$zIO}L5E"
    b"-eAjoBuBKVmfZfLREn?-ol)H`e@N%+TVP@VT6_u|H)oUk|BUOL%d(^n&AVlu*U9&kbJ7mw#5NdhgDm9d!@=_ezDeZg*0#y!vO2#="
    b"QG~%7W0^%v=tGu1q1CA#RDd&s`o<0^6W5v|ET_PU$&KHo(Ds+oT;o3y;f@gy;ScqoJ4i3PA67fzI#DZ_2*VOB4zK!87wnpR=c2@$"
    b"J5f?k!ZrXUHdKKrpMzTiC^=+GP!vOEx+b19rdyu8=7_H?E7=>Q3oX$zDR5OZ$|`%2kle!n8AT>*Rwxfh-KU{f=q(v3Hs1a~CGbQd"
    b"Gq#iP(?u(XbQc33MnRy{LScl)jk6HHxJTZvw|;G57rE%7)J(l*Ay0!G@qbdKo9kATdy^6XIbHD}VyoPMRY-=0GbaFb1v9)wKZt`}"
    b"ZI?_i8MDDM0%qUpjLKvaKdc2<^f7Z41ld_V(u_k(XBlV(2nng1_CbD1kZLOo?BK4#7h}gUMy5ZcvyB*F0()cPAn+LLLYCt$1$9uM"
    b"1J1m4Y`KpXhc$ulqjerej~R9GDRe$Att0+k5P4)EvZRSj(}6^=+9ZGnpHSF>_~GDZOB+H(gl}?@E3nLR^xHnjSO1caht)tetW~!2"
    b"?XR4Pj^*@Ux8ver-k)q1p2b#cednvs0Lne#V3ol(d%58;6auyz$E06j-w-^|Ey8o&z(v$<OE73!;UYG_VV-^brKbPmUh==&WgH+e"
    b"nH;i+qc|_DyHSEr1&|)&pRL){METtBv6~jHQ=xU#z0y&uL4d&{FR#)^%YeSb3sa;ib0nrZAixYGQvB#|g8N1-$z$F+Iu8unHm+0H"
    b"LXT)}uoUO^$wuL98h(=DCPq6P{7MVf9aAvq?Eb`|`5SVmO_AWxko<|nb)rYVp%%_-HW-@QPOIzoEB+)sZWNg4Erp5&7su1iNU@5_"
    b"Eo7{ritqi2lshNWmLCHS82Y{nwUs3ps5UDtRjSV@ox3R!&5uRZ^70kOArUF}d*yd27y}}FmX;kCx%1y7zsCdPap;~+p<y76w2sy)"
    b"*Ej0Y%<wQOMuwtU1kx;LZFyfKR)!wU0F|sKE@raQnX;x<SK!^mtm)ro%d$%)wn5N8zW0(M=bJ(25RpbX(kf=TWA|!S=v~t0!ecTV"
    b"TCgl%SogD19NzJSFu0C=8zJ7tP|YBpS~ApR&7}{4qGG-?j29upVxx<zFTnxX`dk()!1KMO1hWg9cqHk>I{}qnPM~+FJQpiLV_mY("
    b"D4B*Rd&pd=^i;en=D?<31@3J;5wWm*UD5#WWji+)#Mvb4;_mG%OW#TaB2gWGF++w{sCvq>m!l8%Rd*|X?fOYKAb^G){N|>U{aTW+"
    b"sDPV6x*Vm<2qc+iv5?C~TQ_W)^R=zl@*!rJ$LlDvLxSJu&j29Bb*A<TQ;BcX3d8@75QY$koh7_$L7`yqSsf)HF7U%%!N9pv@X6T@"
    b"g_u5GrP5x!TWBWz=c#r>>~PUV$x25cN9oS4DI=9^C8lE1-?wM1m3v8vY$mx~Oq5;E{3W`}6pi1Yuld>JI`TuZ3x5*EEJUihrp+RK"
    b"<F&tRQ7jcA;(%66hG*BsbAEeY0S&7UrRKI?uuDhEeLKRemzL?{cFMU5lxi}G!-yi4;bMD4_!ekuEHtn4U_Vjne4?oA;wZ_55g(cQ"
    b"^}WYn*OWlsTaC*!Tg|P~n-}ZfXZ8G9y==sQvz#UWxQefviHVJS0m&huLeFa=Y<hGG7@c~^R>79SL|79lHsDbHuV<vi(wbLACl27d"
    b"smCIE&kp4IkDrLm`6Pvqxmnx!LGF^2dtcdUjrgQeCRb%qCsC}w`bvW*Y-AvV*dTbB6W$<IY}pdb?WCkV55P3nAqIAs7AAzYlEc#c"
    b"hHA3AM_V}uASBgRVhgjT6j|VzAL#yAF{OUs;{_}V4G$Fb2t$#m;DJbwDu+6>O4|F+WlbEV;DyI(>xvv;%Rn|_Gl1AdD$F7kDq*ES"
    b"TPFqX2@Z+OgAan#Mf0$sV?ntE!sCTU>vA&sPF6Mj>y*92;!$00<I{21JHE6+g@0H6f-l~tQlD@hjaBSOb%wI%4;-mo?^U9gs9NN|"
    b"HW2ug^E#}f@3Ua=hVWN*+z83>fy2y&ovjm$E~_Oec84c|nDlmHZ4OoQK>d6ecB85)6T1j0<9ifl%oifx7L1U`lG}AK7Z=C!W0bP("
    b"E0!!JT7l2Ne!VSK9;D$#1_}=Fm$#(T7PnWuyt1es{kI;@he=JC@Gn|hmdKi@r=3I22~H?b$PRBDOtH*PJ6^-A)9snNhclJ97nZTR"
    b"Q02I8iDBK~;eO~Jp$qS9GoW4T6x6FM>|%_h!wN5|q%k`5H@?$YkzQRuN70~u-G<Tr#@Tuwt)o0>k308Zs;YYW{;z4}BWhJF3*lRk"
    b"{qj>keZxgm5F>VIQF?uxUFCc!U4<bWp6mv4m+f<a+WqY796$djpz53wVH~UV(6>b#6!vKTtZqwZ7W!fIBQto|ZaUICa~+Pcx_B=Y"
    b"4g$Y#5ZeP6=ee+y`kQ*=wbR88%W@K3`lhJ<=n3GUE20HdEdGOU!pVFXnw;?TI+S?G9PXCFv~<~-2rW4*_PcBg6c2H3<CDn$^wvUe"
    b"eeRN<X*t7H+4~%x3}%_AM{YKv*pz?f8zoQRjf=x-6&1*o)6PNcDY=is=hG#H8^`7(x%p>pI@J#7LnY@#q`7dM=C#Zd&wQu>N`9RU"
    b"p%uzScGz$&qNVnH_9B|YzGUc*o)f<q6)x!30p=*B&&KY^aCM?ol0*2chIp|hR?p&~Of!eDsnljj$MWaG@6%kD3)n2}zX<O!ut^F("
    b"X<b8)v>D9L|1~dJe5A?8#n-ARp!%FpVUe&b^|l?_uHTKE=qA`e=ZDMQ30PaVlSU}DdYb3tVmliXuEr>M`fYK^zdFW!w@>+lF3@$h"
    b"Ft6c{?G7Ib39g=nLV?t5l8S<cEluY*i(=4?$^P=Z7cqZCTAatjAWX&d`IExPH!1^~Vo@ibs8~0O^r%uv?XR0_bBFjjLqh}B60<wR"
    b"^Z$3Z!_ea-?M{C6bx|z}G{lSfx3SOb2#Ln2&LEKZ%H<S<W-CX@tNlb@!WxeST{lOk2I#UG*1Q%tu6mvi;6K~OmI;64TPjc4%Wfme"
    b"!QH@6zaJGD#Araz<N5~hs$=W-2?o9f9=+wsiP1eOX{0tZaLs(l6s&sg+VGvTZRdtKYa3dqFm;aR-mw;b-=ahb9psuWsAeDZ<tgUg"
    b"$UPRjt{%sGL)rrzs6<%Ae1NE>dEU;Jav0#eiW8G|J>z8?FkN(b_16|lWEjfw#5+io#wqejTw+Etz*?*EPb+-)Ej)swC2cWaLiNb}"
    b"XZp%^kS2XSI9etHFx+FbJ*>B59pI8ziX0SM0<iyJ;gd%`fDo{>12CadW^SQkXW^)d55Ca5?2T}!ZD&dkvB|-1u9+5l;RF~loZaZy"
    b"(bjbjiCEAH^d-ojadD>4h{f`lB4YGKLe?#Zcb(=_C+$li(!~5}sXy!N4>M8~JkV8HNCDqTG3a5*M6QguqM_+hpp@+{7(vD!O{(_W"
    b"FJ=o6)}KRBV?hZv3n}ux3&pS=u&*TwAy(AL7do0mZSGmOKD9bSqTqPAm1%c>ysnpIyF=FaG*`>$_3;R<$Pr9m1+z(A1A>*_F3^$q"
    b"`U;ePS;%lZwE`}l#?mGZ*dC=ZVc!M_dPh%ZKEp<X;M-FnxI@%lG9velVjMV!M^U@bgcZ#f%6<zs0FIH%@5+W$&SObMQQW3Cdn*vF"
    b"j8shasJ2(x=zZYp_ddqnJf`aL#}deKVyO6>7oS3_MY@aYZ-YyxSbYrW5%`2<?pRUcxWEB3Y4^8{p8xeAwKZa<O*a-TrJL{=mQ!Yq"
    b"rQlR~AONeSOA03xE%Rq9TLsI4H%J-YshKk+JkTg3XEa-roA_V#73h_$1@`(e+cpCFZc5S;h!J*+bw81RwQ?$|@{69Uxy&e$!WyJ7"
    b"Hk(XeCqk)M(99TAsQdGq6k0XzrC+@|rXq#c0cc@W%V3~D21ft7$5tj2u7ACjCaQ6|7xHp<NHJ>=6A|7qn&-uFZb_miq!eD+q<MWI"
    b"q}AoM2Sw{DW=S7mPGhPlQCJ455kSUwjer+oh@W9j=l<zY1{Xr`M3u2rmm8g)=WM}RgAUI4QCjWgSt0{AUI%XC1!=PK4;F_Wir8{J"
    b"b_}Urbc*O#SpeD!j<>AXpC=Q(t3gqbT8dIdvUYU#qZJJxF^u31zQT1aJ)p1Ba>;i(_%$0qT4%N&YRgw5Cc;{4r@d^K#K4fnTVG<4"
    b"2y0g+CB*RcrXV|xffR`-Nc4|t%{EN*Ak3n`TI*RSkKW<)W^kAF^!oW~&HE$809XT>ZjWpq**NO*%^?=nFMoAq>)_R6L1o=8Ct_#D"
    b"dig9WH7@OXffq63*oc((06$2X7|=Vjke>K?425`-(Cne(36$fmZCX{($(}Qa80_dbtk1HNp<5Oyulm1Tvf`xO|JFUP$zra`j~>cd"
    b"&aUA<MR`L7U!|nqq`XoqhUt3RKCz(ze1z=@BrT|w4G<vpn+WjPZ<kY=>Zzmm@V@@`>Y<swXZuiMruTN5Mwqgib8RyEe^;X$<-sKr"
    b"SGOgFSV;_3R>w*wE{N5~w0TO1w+329VoB|!?i(M1&^g}~qWD*WgFAdeLiZAZVWtfq=e%{I<5ClV8&^}4b_sU-H&Oo5ZZ8E9ycQw0"
    b"LkG9pd-zNj5GC@rd({Uu%PUoKm4dv}Vw3_%<wf0Q9>g#u7cGi|;!&a^scy8#Vjyb6C#3?wzp-6?_utL*fN$4AO;M1sTM%$dM_1aq"
    b"L&hF5*a0mZPpXLgEw$2WnjFSPy&04=r0BN{O9GHaeaSv<l8N#_X6w>rr_pIt2dK_fXxg2QJdoaXKK`E!A~90mCY<uik=LYFu)#6R"
    b"ZS>l^4OZ#E`&-CSdnJ-F;4NBhX+RdxB43Y(rYa_VK?+pH!aZhKwUy>M7K7<AwEEM>R0%qz;CqmHYi2;uzDLDg^RGNc>WB(XL?V{k"
    b"W#B^TkAaK7d5PkXNr*O7d0EGF9(+ah%D$2=op>oA**!Ej#HpMh!blVcc8&TU-nrl77i&aysBm;uWWiSHSj)HZ;DW|R0E$yIGs6|*"
    b"H_N}aC(buoK4CzBwt37Ws^5IRRbk68nx=7dj3V6Xh<Gi^&1o^Muxkc=etoa2Pz}A28X%7u7V<s?La|M$xn1o#&>-D#r<vHK-G(oG"
    b"+<j#a=~yF|_>~D}z5p&k(%z2Qq+?Z_0Wc=(VVqpiC}pC9nzuA@PKp7H123f;r8IcPZG`Q&eM{B-;aq-6qnp$st%n`Mf^n0>pO;PT"
    b"Qf9ud%U`PLHh3tu&`dUczfPzXe^t<dNs){XZ41$f=4m4NDb6pYibFpZ??5Xed|JjI-zBbJ%=WW_Epx6Q%qMigfZVf-x_4IH13s?u"
    b"uz{8n0|WyL2g>KQeVt6$qH<IRNOQD5iUeaP_~Qa(cP<OP3(eRxXg~JfpHPV7&b)2zTPPwdjB6B9v-9tXN1BjCAk<4-8M4y~_QyW2"
    b"H;yAr=u32vki~JhSAeSN!}Ia34~1w6A~Ut@9OoEv{|&Ktt%`Whaxf4AV9oeCG?Xe!FA;f%BfRj;mHlEBVq_O%P;u7#CU_UyW~uyN"
    b"fp`U%bjg>$J3L!p5ETvUNngmESVcD%E>&nxN&LZ=q-{&$HS!qt?;Lcw(#4x>z*<a=b2$}JI?MQ2wXlQcGr3C9b=L(?`P9$)l=Qdn"
    b"+$5Q^c`ui`-BF*{_L~Gq643Xap)h&{FJ<pqQ>zmShqvB&G|&H9vfrfxDli}tH{gV;B8)CJ35YG!h$c&Tw*I6>2VZm$Qe=rIhm~lg"
    b"2wEJ=LNR8b({#dFQ#?%SNo@*ra*AFtS?ejvdlBC-y`ss!??F|Wmov`qd+bFRl2C7nh^NProVE%%)E8|JwosFbaO%lmxHrF2A@M*i"
    b"-ltEnE5cdk+2Uf3FwXKP>OE?v0I&TEVM~F-ww-LfyH^eV6(#__3AwTS7ju`|bjb(vKsdHH=YjEuCtsEPxkcF<oE|AJ0MBSDsZ{mF"
    b"BLQ7YaoVo57*+K^QIEw{zvdBK&0cE&g8wjHdn31Tb%K;R^ZDu1W>kI6ORi^N_fz=oSL!eKz6)-RV1q9LYcFz&+=Z`{ZwbLw-ZCnH"
    b"f-y-C5A0-tL3-GR6jLh*Pc%R^MYn9(sIN057)!qDK(#yJ+zFg?sF26KY{=vvNSw&u)Mm?h0Q@V3NM+lC13L-F)VmH)57}9Fb8MUn"
    b"*){Xxv>aYm7$g1l@lU-K0<|JRvfv~0+|e2GCqpRtzJ^_Pdq`-?L67^Eq5U&eZ^1xw5=0L>kftg`DtyNx`*?J0HKe2|ppsd>$Umd{"
    b"X+6^?!4PIk>b8PVPYgW@w$b?k7HJwKx$!g7RFjpR>qC~LB{qh_k$DLJ#I=v4m5j|Q6u!d7rl^L*r|8<I>4*1|Ss)ybcz7$8w-wOZ"
    b"uWj{jNbH`^+;6d<ARRqocLoFw%^niisW#8+<~zpIgX|bHLg;>oobXI-2@qC>>64*RDsFwfZo=?o<Rfv?dTDsDoj{^8xY|{8F=zeN"
    b"M79J4?iI2P9z{R0Cv??FYuV>Ye+_0zqGOz!H6JYZh3pDU^4)y@k-wyNq#9my0n&~nt4MUfsDd{W=mqw5-pH~rt)sQgf|jH@H(qfr"
    b"sy+1Q^8BAsRu&YO8L15TvBOtf9v=5Mz-kj0=xg09U`q$Hl#5)pmav}R_VROu0z7|eAA3(oi}ROK$^xIIv=A(pUi{1WvF_2fqb1>r"
    b"?hJF>PB!?l$-?X^*jEzvvDn(N`PLE1H>;8*o-2@)5!#3|F2j*}T3IIRSL~&)x+dwH^A)HT%{AnPV(_2MfshW@v```7=Fg5%o)*cf"
    b"EKrkb<QQ73hQY1^uh0v_<JV<H4ek2LZ+a|}XhZ1OScV{qP3t!PvhA)hH@Sb<>iDfS5~3<27-1o*SgX7i;vr=db=j@c<mXpCJUvAY"
    b"O4+{rU@&bTQ<8@0dJrPI;eX3cDK6>$T${vn3}aLwxIlBO>Ko?$*UtJ3<3f&(juA)qqfHyOG=hTjE+|=;yGYXknuh09JoPPA@*NgA"
    b"l%UvzmF+U}4uhg<!6jKJjAf|Jl_a)MjX-P!Aj+uMQK3|jIP&?x1xoNR?D$Xwi_etlwRup&u-+PP7+<)6OMGVo{1jiK)eaCOj{CXG"
    b"S&A*SP0;T6U}C22`MUq%R+YyK21Zf;I%;p=E<SOq=jd!MjQUgQm-u&>lhdM~)kzUPoBr>{$rnUfLKvO5Nx=~l%@7H1)(L3ZA_6sd"
    b"pQ=N@^zZ*-aSuJj;$z1rzo<ge!jnP$w$osJj8K-}hQOb+MYkFA|KOGmlqs-zZ3WcVk9=Ctia=#^J5e3evF0tx^GY-brPe_70Y`O<"
    b"VJDj~`&}oEhl+XVbM*m`j4GzQ{?s}|E^QMQ{DZ+_b!3pY$wwR}3w(rS=fT4+|F!e|P86u+T(Vr${K!RUd<A%j&%xP$9mC6<_%BXI"
    b"rVS~Kq+9b1aOxMuU${E3T4KQzGa^5h1B`Y+@9p_wMjABFHJmK0+5WjLkp4Lj-;OCxU~z!VOD`d4hHCBCZVF_Y;v(YIn);viYmKd5"
    b"=cF)o^6>xw@YyD-Cs&OobamUUKz5aK)7$LK)iN_fB4(5#YHI6WfjvVr1v_3cJBLVmAb($pWw)nGn&K1<>%=7NH((0=VnJYGXfQ=Q"
    b"_-1>*JR@NfcBG#L^XK0$OG-v#{k;Wryl<#c0oLS=&Ll%H?;zN_0{R>oTV0Dk#3Ig+1f=iZk4k#D`D?fLkVhjkrn?%}^?aam$TZ;m"
    b"@!-0l$e-s+Y0bkAKkraEJ6DN{wjOPIgJxEWl0`2W_yyZS^e(j9QbC#*4DydPH9_jFQc^oubA5uC6^7^eYP`)b7y!QKb~g=}P26+H"
    b"LotWQc<ld1Y!PZ$)_p*KALv5=m_tQ1NC2zssSm3c=R2Vuq@L)Q8A8=+i1Ji3cf$g9YPRnCV5F^rc(r~x0Y5kT(1-*(zup?zrUsvJ"
    b"PzZuKkarNm;{9}!>@op3b?t+!pZAd_p}V_Uei2EhDvf=Wlflb?m#v4sA=^WDlPr^MEP$G`UDnZB#_^xR{{u$!S3<f}hk~8~idQ=N"
    b"7YUwfXi@{Sw2K^#(X&{2#r1(yABsS5+&N@Q@sNs;&7)wZsmPC!l16<VE@^hjTRXVy|GYEVn}r?001Privx|Te03EybK6$#RJa~7@"
    b"ELi>4P)RpKo?uM7;tE1_M~0klsR`m>bgREvRUH^fsuu!1=*C!j-;~EMC#L3?AJJs+?wZoXMU_Y8;LCUm({pfN3nB1BJhJvJrY)wp"
    b"r@yAxZqppN43I6TbBWU8Y+OGm*duMeDm-ee@iHo^{wBQ&v{a9x^CVjJBv}GEFgy~DB|R$!5#HIq>4ebXfSwV-DDbCybJkDrMVD5-"
    b"2&bwZ4DqqDJ;CH0L>^rewq1QM+KVIm{P+?O-8Na-hX5L;@C8{b!jfTQU>_CeFv38Tq~<?zd#4IFy!k)W{0zR0Nrq=g6qSvbk@RaZ"
    b"-h8#I;*aF3<=-bif3L%I+7hA<@HCe31DHoS{>e}C3pPXo9C~1laOFfkR04S^i;{GkjHf`U`*lNM97CSi--=1|i1R};07)wHnRi;^"
    b"UaRvCe75no-j46-dYG{HX0t4c=o09#@?-*(Og)DnQfr?1N5?H^G9<^`_3pc#H3CcZ{@6T+nHrOY^@1EIQ#>^lt{VK!ma0D#H^$fn"
    b"X#_kJu_<!Hj$3+NX^uD9#E&=UC)m4X7ek6pS(!rRYixsc;5Y;G__9i`rp8ahVU`$@$#WMCC6kk^M^QbV1oit`9ghHu+^V`mGyzI>"
    b"EsRr!+XqRP0du}d4pYk<TVEYki%O%DT=y;>re=lA2jHG>avJyq$paKt;z`v32CIK~xx^{QZqrdJzCkNxZMiaKQ88>(6SETR)wzOJ"
    b"vnQxLD+!H&o*Q!-xz#*XQqUSjOWkW9GH;p1nca>S9zL`d)XPIzV)1{NUj4xyt5r_<!{%v*+oW)JsNrz-8=!SA>$O0d>1)}<%*17w"
    b"i95#17lYY_Ak`4=w<=7KJk6DoH+*|7j$c2z<b!#rrpBdH#8Z<N`1O~A^2u-@6-IF?P-$R}Z_Q5cokHvqEp-&bN3vw<6|duveOV{V"
    b"eX*vh(WaI{C9<z?o|`nMiG``G`K+-{_qz<S{EWDv@-+#CY~qa05m1Ge?)seK#|2yCyX0Z?<N4X3g4aqxGN3Db-Rgjr`PGS`2ef)O"
    b"D=c~;ZANyF3S5*&il4>bj$ZE<5lCGnlVOH{_l*Z>^r==K`p(!z_d9~!zo}aQ@)ap0WT|rEP}?vuGsKmE)li172>oStP2=1aH{)_}"
    b"(Jw_lEsnU0BF?D3^_n3asCUUO@GAdkT6r#*AfOEB-(O%Jk19gn39a7qGc}}w?y`-JNSd;`rir-t=ZQ)&#;virx^4;ggV;KtLzilE"
    b"&=v!=F-PU7d<6+Hi^avCH^Cctsw*sgo!SRxoRvN5uCmjOe1Pt_RwjMl%rSvX+cZn;xGa}ylgmd$94c1Ht;MyABd6qygq1-4p>RL?"
    b"u7!;5VLLQ9pyw$iM4&S)lQE)4w>P+B1=x&1&8`ZvS9AafhYvlnTN3OJ+S&z*QG%-IMvk9%$+Zkt3fs`LO{7y#7)M(zfF!iR*buYn"
    b"ThL1GDg?^|iBqlaa;JXwh|TlBtFGkXi-2p@qFR*~?H)(=_910=`eko6l&QS_f;6$p4AS}USTfhAI`~q(zVA@4XrvPbqW82#J#vaj"
    b"IOhS?v1jURYPf(chs0r=duwI1?~4O>W^u#*0dsr5%q^pX6yy6gApK~Kw1hzcA=T9~8nfRHu+#dOfl%qVhYgFjo_i}Jn-5Ko<%!2h"
    b"pTfG#<?2TOtQ)0YliRfE|JboK3~3k#2+Xxr>;gDoVJs3x<m_u}#oU<w>aHoV4U3irN`2VYdk`UXnN;B3j8L3DU<Vj32gX4(#8g(f"
    b"P=Pwsq~H|0OG4EEHt!XTDfsughPNwj9xOhB|9dzx{R(tg%ZnQ0G@^tWt@>u(0F#%M#*CD+%3>8_FV8k-%sYPhFV2D$mFD`%qy(Kv"
    b"S^wI&2s_GvZJJ&-qF#tQksQ25^VTaXw?Ha{c{u!r$a}d=VOPADioBdAADY)uA~f=ZgeiV`s_eqUk0x_T*zb+O1h1>Z8e40*LpiLe"
    b"VSS{v0yj4d<l%m&=m+||FS+O3u^EYC4#*=NTwUS(CJZvW&y9^bze_H{DFjQ~$%E>v&-E`*L26S~z;`Ceg{v97p>+pf=jYYu8aXU*"
    b"@O8VADa>r!U<WV~-Ga-%^3o;CP@g=Fw8G=bsO+Ho?fq>!btw5lt;xbuyd`Bc{`}HB#8F61cFu$-W<=1oS)ai^YmEg3{y!&PatGKi"
    b"_*(8+Uf!dc2ex=>H!z)s>vg|n_@XGmUFse?T3sxWzRj#HhGY)c_9&5n5-jc9)i1S=ub$oerOtu#Q(pu%wgc>3Rd!*SGw=hY`9%Hk"
    b"nOD-&Y=4bxcv&6$0BNPzgknGYh^DZgWEBVRDmVivDY1ArvqG@<Q(}QWh?o4nS@2S|AD#x;6zH(hkWaAm8*{tRoK(}ka0!Us%}?=o"
    b"{LOH)Vo>nyom08vwN<KqnxwxPQGs1Upw@QCcXlhuzdLWT7_HVjqA7_dar%HYPc`82q<G}-&N!rSQLzm)vn7t5hEAsRL*DFNU}&KQ"
    b"?wiAAwIi(cH1p!`diXOQxNOFcS|$%`?k>6iBXv<_xt|*8y+8ATzXBuA1`sRy7Mh6kUSp#CaV7Jp;CmD=K6kI(`o^i@Le5?E3CJP5"
    b"8j2#7E4TV(s>Hn$7;p1hDtc?pW+h~X-YYcP#))cJy<dePxFH#J4<@fvxhl1FX}o_u&{yJo!q5M{u@6+ARW*(}`dDROCDg{r(Pt9S"
    b"=hF;OxVFl&xAO5eQHv{l@H(F_a_DABV*1o^g;4T-{a(oGSob<ELoNPJ)ai?W&cT-674ztbRbvll&^~jU`76CE&{lM0H)O2<zV>7("
    b")ZTNs_B_lkbfdG^o*OPfyyL|XPw9Vh1-cG39XU-Ju0}_%Y+^}1qEZsy2f^!jj7R$Sbee)TD$2z;PYD<rf9xg$Aye2e@YaodFZ|Wd"
    b"=%>v05O`+jop%B&LaP$T%JwRh#7s>zP(~3NOZcjmZVtAezi$lGNA-vd%hC)9%e4o!zAGXCpXZp&<6bna`pFHeB{9cKBc!PZG0r`%"
    b"8>hu0{f<~)*jd{Crtkv8Gy{9S&PQ7fP0J$g;8sV-9}K<`i+~m@`@EVyr8yxU0z4nHphtRRE*oB-d7nZ;!u@UItxZ0#+c(&lw~PPi"
    b"Z#&qh$o2eDg-`PX$OFAfWsk+K;gO2810oCtj|{;47w$)<F0<;xY0?*9SYhkX20mJ2-@ho<^nh}uJJw5o(agQt7`4ixya6SWwPduz"
    b"ZS6r`9GfAaiGVjRLD&azGx!c5CM1g3t2+D7{JTAKyU0m^-e5Xrq$CA^YWr!4QqYnHsdmNyS0Kzz$&C61U7pl&vGy%-+C;;hrnG)N"
    b")LzT!iVc_%{oqrPwQToKBmb%ZK(e=-NS^#ew@CVIf%d3kl$=(`VF@u-Q`Mk{M@Y-&6_>f(h}XjWBhgO!-*!B)0c;XuP7WldAss*c"
    b"p5`4n4;u!hzRyIWxA?Ym`CFY_d<Mek(_1t5oOi<=Q5ulUSU7(PIqTcZFCIk{Ji}D&CI)}jGP;a6F5}G!%}m^>Lbh&p(>nF5K*(AI"
    b"dgju7q$2Dqq;X0)BJuUbLq`=adf2tvM_MCR*}cyP;$2cN8v0<TuaVLu{fx%Q&n6KJG9LPZ<Vn8y;9piyYf!6Xa6phVi^W8(6Jh*-"
    b"818f4GFmvg0kF@7)dMfzLobLGesi>yhg`UsLtL7a5O+{b_ebUA12hFD^W5V@euwQDHLN0PaQ^C&;9&f>#B{#F`Wtp&oUf3O%GT*O"
    b"S}0)%;kYr6KczlX7V<OjS01tv`lMuMr{KkLj%9<C>Ffm5a1v%mt2_ww<CdJnZ!({uQt2ZE+)z&8zgysHc3QWOBfNw0h&RMW!VVwY"
    b"CVxEH5HqSSqJyM>!Rnj<UTT6V0mTr2IdbHfF@I2nTa?^(?{xhB*Qk6xT$Dy0WG(7BvZ@Q<%H~etO3|xnpH7zbBrK@Nb*)A6(N!zf"
    b"v~!PLC!(l@UQs48^X`<acM+EL&561nzeNUqxWH|rtf2GIHNVjAx%Ru`nk7bsI^EKw`zYnTj|<p8H1pI-7QmsRF{cc^(b4`HE85Hj"
    b"qf7N+fggApUCVkU@xsBG5xPMl;n$N>o^aj;sNl<c%+JCW5XiF6f-b2biC|hfSC-K_{4z2uNtUW7WrB-`;4lq$)*EmFCB;7dPL?f1"
    b"4TGL9J{r;v1<KEWdwr6Ix|fIqOu`gg3p2BMozl)0jVGMZ;ET9Bma1D52D&}M423afo`>@Jzi)N9p@Bf=pi6%K%g_l>M@dI#!5FYD"
    b"1v*9Ve+49>R<7rzz{ds5^-wE(Bi7;g#U04NP$aHOZl6l^k%FKBuu+69vVbR~c*>|oTaHRJP)(bL6|BG68-IkMTm*1)WK6y8xig~c"
    b"(TlaD14RUnQJJ>kw=xr0+LXTq->wSAk(`v0tMc<8n;?1@9Ckv)sb5yHxi3f3(L~2mfC$zT%Jq)$H?@mvyzTV4Y1-+_=4J9Ii3vmV"
    b"G-OV;i9S4IRX=E8u$^yG93;F{fM2MZd{XMdZX1I_(v$HY^AyE~AVewEC^Fzm+Lhd8qx>dthoyDZmGXe#;-h+@(Sud{HUKG6|4#lc"
    b"_g1q`E|P9F>cfp=rVH{^z;l@%qQIE$v$Y%pgu*U1E@fAz6tm1m?vue!uS&&?0K&_Y`KQbVT7CFQ=l#xcFE2;XU8tq-3Uze&D_%+j"
    b"AgC6$R`G7Dn<a>9JEeD=h@^hK@HXZ|{D*hbN4T3%4A54D)S`T!u!)k~EvkoZ;QG@zi}TeWHfse-2jt_=o$#Pl^VD!r8ml+t<BJHX"
    b"WUc-R^LY(UoyF^me&uqG{`uEf!NY`HL(^%q=P}@w)td9pvhl;u`4c6MJe^&e9Z366b^+L!gR#m8`VOrqiQ1;~i2ipx6g<#H<TeSJ"
    b"68H4+JzYG&?XF*x&kha!n8%_~aU>p>3(%wtFl?>M?Tu<OlPWkZ!{bm|BIel6|I$`@VZtuwadP#2V6E&VJNgL5_;gTvcDA|Y_crkX"
    b"7Wr5`K9#VmWD3;Hk-Vo=EGGnJ%~G_!avD;f;BzJ)X(z~Z$Drts_r2-qqL%~zR@f@D7SgsHE~!7BEARI3{rfJuTS4o`+ccJR=ad*t"
    b"3XltIN$?#wPaYui>n^4Q6b=M*+GK!UBMH%xg09Fet$SIHwP0KW`}GDF4}I%NJ<P7fqrP(<7_X50cudGxv>S*JI}V&;UC=h8b9ltz"
    b"eXc8|FF@x8Iaeuc<At&1+|?V$+^v}8qP*M5=8m7jyUkfM{xfaD>?Z8Lx&+8?8dZgcHlahM&$q_9pF**r;<Mnhw8?_};@LAWi1Zrx"
    b"jgwQfgBZ&}9LYiun{bh38bi1Y1hV9~r^S)6IT7yaZV@tZEQ1_??psU+)q2*P!MI1@Z<8JcY3NAZJoE)Uw>v6x2mpP>)#cEBt&i|-"
    b"?@O2N{D16!9eYc=T}T@a@DxL-vl>Z;)FKPWa+fTTFM3Ns1Fp9X5V0pB4>103G_p_mxwNq&sCo%L$7H2fi$$fTV)XD+g#CUo3^cXp"
    b"gN#P|#-^<4-SE5P;96gddlu&?g`_e2(e0N#yVMPgb|`Dsl=e~?Iwrf!LqpsJph}&?C=O%&wLat^hsQb{c-KUrXE-1-lrC`!)&;p-"
    b"lo%J+KFzyDX_{e#kC<e+HXU(5meK00S#oOmKDVIAX05U=k0{0FvC2%Ngn6(XkdldP2m;H)zr@|SbYIhCZPFvOE&c%d*N&b)|BNzn"
    b")Bxbp>DB@3>p7pw!$m>9_R~~Nr8XUsnPQVB@q&DDWdgU5LwaJm6GZtlj_C&<>{Gvzh8u*Hem7!eBL}MJtz@Ck>DTdbd>QIrFRM{w"
    b"q|&or?lTW4`U`P&75_kWSI%y913A_}yxCS($GXc%<o)V~LO2zxvTkKy7+Xat%xyI9FFd^n=v9tZs9^R(pk)T$X*&8@U$!z4iAPO-"
    b"zUhEiz_Ge~U9CniAeB{!AAWz()k}_wpsaXq&K*S{Tjr2o1OO5(AN1z(^ILicq(SOofbrsP1t!L3IbSMpmz)Z9U<aZ&zT6|YiE8ee"
    b"vY5=ib3pZ_O6pA*8=p@#&?0iNvzDm6l$>Fj$N7GE0BqP}j}~j9TbtX4*tld~-Yio2uO=;0TB%qApai&up7igY^?Pv*s4pZ*<Tu$Y"
    b"-B#n5E?7_{VaCgg^)&n+5>?m7XNpqs#XRK~6zG4=*a0cG{G69R3X?>X?WL^2iJ(VRttX-vex6}Dk-e$%)<6q2%*RAM2M`tA;~#MD"
    b"zLj9`awIUt+wKEU)yc}2o%rH{6;=YMXxV1dCKJCdsQ)u@4kS>&nF0qDrCJqif-C4Ki@km0dO7iE3RQdY$czp)))t|qd%+F6@yh}}"
    b"CX6}ey{j<qBf&Z^yC03dy9}AqMrQ0&&ol+@QFJ;`IjBg>vTA}-oz6fImqW0CB!(Q(JWi7!^vv)!h!;i1tM+k$^~dD%lRDc8_&t56"
    b"5q|P7O$4&+wEszJi{dV0E1HgL3fGI3i}Dwl%eM;H&S>yENOQd4FoUtb-$UdvOeru{`fJ5@W8eNsMO!V_XSTsV^N@+Ta7}ly1+Oyp"
    b"z-<y;)t3lkLZ@xj+gnkqf5^~nL{vjz``v`C{0sF&O;>VXqC&X)XEHJY1EN6+_mWLJ#vDu1sC!+y`W@|s<wx*3WeG6xXsgNZ?Mw2J"
    b"<Uaj$woclv-pGVH4C$cb3wfR=!#zFNL|ATEmYM5-@D}<Wg!gg`g8SK~MN~`rG8Y-8e0d(9bGnkFi+bmL0U>GBt|wy#OBX;<`q&^M"
    b"2=#bQv@5uS%;}<g&Gfz*V36M_kmV{exDP~i)FFMzKWRl6n*_bT(djezOi>2UA|j=BxSQj=%IX6BV*^0K71ZCz<HN@`B>AmaQU7{H"
    b"M|wCh6hGyDMDX(N!zBxkIR+&~&z88f+HSerq-J3qvF0QEkDp07f&QJV&YhRlFcZ3xK2M!Cmr9pP(?~TgmHW;lY+%hT4(T-WQVC6j"
    b"b;PkYF253H&%#vs&2E`mA@n`bT;6yNuP`^B37ZTN-Ms28V_>}RAZ}PsV9#SUoXM<LlIz<@@t+wsUsMcSb7dPw+O~F>v0-OQ-gGT^"
    b"vANgm+2zodn|;FQc7kTxKCTDmv>NfGLKsG|WoMr1FeLZU2QC~PhnKB`k30VC*aRwns!h}hxy6dudAgM~7*7WF87RD_6DYif1yGwY"
    b"NmX`da&(O?mHnmKA+UHi<qM$O)%7Zr{P-JGaHA%j61-~K22E?t32Vnht?~2AnCV($#U4IVNpswDsKnY$MgMG=rO9AV&B|Ld5lVjZ"
    b"xKuUD-Oct=mHb$O4xx^fgceGn(SBTj_Gf|l80b0(2^*pQ3bUX6oov=uXgFK%Dy+BSs-SANpEon&jF!Q*Ya6S-tb))$XyaiKu|v}p"
    b"noPs@8Ui=(#fy9iY(Aw)g9*QB>4rn1u~AsS%hL*a(?*5QQOzUGHJ+Y$e9!RI>vOJUpX*e!ppDKfTvt-|E_mP%aWnU|g7Fss#Sc+H"
    b"AXw^9W+2iEunC+0C<|#CQ;0~_`OJs0x^Llv6eMki+bc;J>06cBsP*laEnk?<03-rsGkX9(`o5Tz9nD65Ybz0~q__|@Ij%)QkRFCv"
    b"x^avk>;hnnEqZ%o*(PV;CNK+pW1Y_^;qP*%*LYv|KZ*Ec9KK*l)X$dUfCa9Rh?*nw`M_`&<x}q=LimL+jiFI!S0Vp@57s$P!U7df"
    b"qLZzbaiwe(?&9^1VCZ3U6FSR}$rBts9TXaOh$I&EeIs}`doL<4z>ZwZ#mO&ZU!yJ!*(L$6z)U1gyds__e|s0jt+J0s(V{-z5M&|R"
    b"3eNi@kzp)X98<EIrfE1&57-XR(Pi<G#9X*YXCV5pxz%~gx_c@)w@-jP(dp^)?s(8MX=v*PDHwVIS1CdfTlJV?mMbid;P-jp82f+5"
    b"q2~U!g1~$pM9AuYM39a$iZBvNCE4>g4OyA-!Z63lS(sTY-ikEO(=to=i}jeftevk1Zay*PB5QOu{~^j`8n%Fk>XK)LvBys5El(#0"
    b"CVDjZ)700dBrFJ4O8xq`(;0`wP|H1LO37CW;ZG}al6Wz}$&i(+(f%DKm@GgD(8=EaP`cF>wLW<BTQ(%5>8BlkI2L`GtHS&;_xY&I"
    b"rp0P+wQ(qdiS?<e3Uaia1@BnL{t0}AVeBRZC>OQfvapUge7_QscEb?2hc46cGSIeQ43CzSf?|#_=TryWuH|bOR>Yn+@wFLo@+wT("
    b"4*zTpEl$KreGiK&>sXo}1VeZfBs4`=YpuY>PjGULuC(kNN)!*L3`2jS$?}5;ksbjZufhNNPQhKD0_p}sZWuV)q`pjNON!k%4E!dY"
    b"k@Smm15u(%kO|fu;A54E>M_fj;xMKKvNqYv#RZbp&pDq998@p;aRO%eLR|wvSel;SsVd+4o2gWK`OywngypX3ObK$!p6tF3;)r0r"
    b"j_e^gJAMC}hQ6*VjZ48oL8%x+lwF{&tN7#8$K0qzfR1j1)m!bv!>JG?`wF5SrexLfU&g0HoEO+sCvS(&{mosykLB@lz=(9+`Y+lx"
    b"U*x0c!g}JjI~ZL~v>r*LT<TNlGc1S6SzBE28ZKx}?(~?Uyg9CE03qgS@Vi$$)Am$}QmOP-d+rJ%cp;2k;k|Dl(1GfkUB$k?+~(S-"
    b"a~$|W`IKBI%_07_Cd0O)p0$ISjw%1?m$vbQF(mmxwoI$n$rJJ3dHa5sp#bO)JZUVitWmH2<=|cHR87EVDq()JUDa&MnFvSp$iA;x"
    b"_1w#0W8C-Z+kjW~*QK_)F>6`Yy}WKHB`V#w3EU#nz$;ftc-tE04f}5fBRL-)@GqmwD)X2_Km^8drsf(lJCEXTk#$Z5@o)gSbTM5H"
    b">o^i1)zudcwVgRi{u`(wfua;c2>^fkD*h_g@>1058)BY7Ad*WFNP$?+KML0k8l=7=^1cy#1}u$V1a5LiGSEH75>f$x4-TSqB_-6T"
    b"Wp134cl8cLK5JDj<=sf{8+!`qf18RD#%be;f7IP!jOmNh;1#jZtJUVj{-CQ!6T?_QbTk6p)jfF@Yn1t70P5cAJ+Xr6epUOa1oTpp"
    b"Tg4bwnX74Kpow*lJB_TPgzz}!vph-*aIJNdqMLe@Yvw=a!KUI5^V;8@@Cz~${limq5RbY+BHdnJSYW}`j?3dGHwR!`$w{yb4?on4"
    b"w$PVC?y{AR#`UFB>P=ek@nNkU!R8iDR6P#PL5CvC<&D;K`l+If7B^cAJI1xcnHHqI<<ALBYSa`YiE3YP^+OkS7)eWXJn0#V+VVbQ"
    b"GdjwG-U@=vZB`(<{*q-2@}ayz35h(e>P7R{t`rU#P*+j9X$ul0&xV^j=9ID!F*mRn6IgL<hf9Zn{_tSOS>VZhdB+%5X>A*cC|)0%"
    b"pF^N<J&l8C3lTq<U`9<AV-OG9dI7JA{R~;*sTh4&A%fo?!L=1_ev>=2e8Q1Go^fKsc*O<>ByR<fhDF{}141W)6cOaW(`8|%9jA6o"
    b"aktHLlggLH?H3<_kPfYr#t9=He1emlG@jP#5lkolu+}CHdZ`{CK>#z<o6V_E+Lv@f)IJ8K90}t=0^vzu<v|iyrQ?>c65^y$`P_r7"
    b"ihkR>Qoosi04PkW5mEN4-#GCm4Wmv}MXU0H8vA<@OTkx-Un1cH6QwGGH(f?*`%u4N2?>E>jY4_r#rXxXu3wG;&MeP(N<0*F+GXwB"
    b"Y3kdK?9^5$@a#NG&DTh6Q-Ru@W<ty?T&o9@8n)Z7MCgRef*p-uu8u~Tt5jOx8TEWAu$F=&mesM%uqU%aMO8D~gTw<?)EMuagH@+y"
    b"uxb>YH81M_(5Q|eY4xP2-JSV;rV(M5dh~FTnQJw}xfR(KzOt=|=3oqvhaS-b`$p`)d;+Jh1@Dq`Ot@6J<Z9TP9ccom?_sieNAkVP"
    b"DR+1`FfP9oX(?`tCqzM3i6v^H&=@%S;bbhx6);T6z<#Y<@db>n(G+IvHvd7l8-z{(?Oh=epSRtO_&s7hlu~=CU?+uEVTS+7ZiKy$"
    b"T_ci?%zm}!1hZdu4humEhK<ALni8WGa*QG3zoEGkGTn6vW4y4tI4to|fgf9KE&<FuOQ^LIg;GHO2A#{59vXnUm_^;7+0ogH7$nn-"
    b"Is;-R{v*A;ET7E>bOeH1XoGJ#H8+vdJ{Z8^Ds+cX4#M;LNDW+YQ>$Yc@bQn~8tn#^i5piOB%TXZ;G1%-vG^$&u94#Ft^9NJiEvAx"
    b"rKI9m6SOA)9YVi*zzN{MLb=1)XNsM}@Q8z8iI)+L1A#Xu<Af$T5}ceK#vyub8vK}v#ah|^vW{UuXbZS=_Bjb7LUqIC!-V|828lKt"
    b"^2C1@ByVb`_hYv=+z}Qi(0URb+-o#wxq&!NdjpGJgIOGhw^E35{g69C1lio5>%VEYnFEa+we5+2=-3wnjenDk%cshoC_}ca10!)*"
    b"4ry&FSyJ7`<+WTb_Ilm&S9rq}Yl6zf_6IpKW5tk5<ys98;O>zakh;f8D}998z3S_6hKuUnGySK5S`vHuUSlX?_eeXsL^DW3etnOA"
    b"LNgFdwNyQh52l$5Cl-Tdkrp`A))Z8)uEX-Pro1Vc19t)fleR67S#ovZl8bS>k+UXWCU;?p*L?$;V!4u)Zo2voyw3<4p=EK<*mV4C"
    b"5;ufI2GMy~x&PHrkImlEzfTsgi{QS%T9Tx`l<o3hcgE)0bo!{E5glz=4-Z&1D;)i3uTAmH1hGA=bQ?qpdksFubaf;6e2BV#%#xtD"
    b"H+aP#RZF%?51hw8C||`Nt>cR4ROob}YpMH~bf&g2L{fJ$`0hGX)IxzYqR$gpc^AkOr7B~KxlCITeKF2-S8o%atitc=q_iiM-X(5q"
    b"V^TlHW^4DC$BH}225*L_NJk*pIasnoi8rAk`ycE7X2&$#R8i>n_+{@>q*o*h%bA=?IFX_!2K7UB;DZI8UwM@>Mo_rpl%Xm3<zIKv"
    b"zEYDktPm&G4~%9{>DOpozE(MrI>|@F?aXwQpk^^Tyd3Ylr`uVukcPT+bzU1bm+Y7?nJZbNr#`=td`Fev>+HJs8RdGA+Q|rxZ$s@A"
    b"K(OpcPX_Psh*7;ln`$G)gYx(qzAi?vHUrExPtIQWnl&hsLmv?ZiBiGedbf0zflPG-^Ze9G0RWuwgW5JP@xORNvZLt4X2qyFDA3)^"
    b"N)SUGBc%(LIT1yqHYhf14Z`8o)<?<$0R@jmc2;_H`UAT1;=xuQo0e4}e??jv1Ayb@v|CGH0QI;fD#p@+GV(5bRB-%?TW`f*khkGk"
    b"@JSfHRNgqe6)S%*(8IH;K3s9$VX^kbcv0XsQKf_gUIlAshY)%>!iBY2f>O7C7T}HJnQvCC{^w`Ov{aj*uf?`e<(fjzbCPp;wY&>v"
    b"QqC@pdvnVQzCt+I>BU#|Y|gq4G^2MadU`!I_G$FcET;u9tK7me#H27^5$^cu)MUb*B9hA*rwFhywrW_Ri)N-j-zkP?-$`zIvzX4`"
    b"$NUVlvl<pUSTl-3i%jbMb;2?=vXZs$Q<GD8T+)yKnP>F<uLLP&MQg&UoHP7wg(|{KH=8;<m0~4@|I|e$Hg3Xb(u+*kFx9t^h;;!d"
    b"RBOKgSp;>wn7jwD7P7DP3=v-)ySJU9QurDC0;sRPS|-aRPopI}xRX!X_)a>K-<Hz7r+sG3?K|O<ZK-r-%1x-lV89gL$<=vxsZMG5"
    b"x$=$V%trdnVbOw_el=@qul_r<NAG7e?GAbHDbLm_*uB%f-PXWr0NTbMU7kj??XG>k8ZvBUsrzRps7OM*LdT&DmqXbPz-P6RZL$V5"
    b"DGwTx5#=&vW>n^dB}{?d<r~j{v~qxD;BO3WS$JV_nmlCc=ubN4vU{GQGCSy`E{-q{sXv@+Omd|ge;RD#W~zGLqtS}RJMk5$W_rwa"
    b"nLA_?Vrx5`mI0u$4w;Y%@sVx=i|7r<rvStLw+(ZnmS|oy^Q}QrfVr)~%W$AGhZdlnHhMl`7~S2m&O+$$yd>;BC-`pqn?V~|iU$qI"
    b"-*qo$i=(_MVtm+qj#JlcP9OexHUA){i)$Gbht-!s?N|C9jb_Ur!NlO^od4bv;{p;nk1(rt4K1uD{FT$waNg@}xJ@M>DFmgpICvZD"
    b"Kt}5}q$XGCIEsgW<Y>}PutCO*{`GDPyOK&4U4?~)NW2Sny3>E}W)ijn$LSHp*L<(|dK{jh#aw}eeMeqvtert0q|CO*CUzMtV)pFC"
    b"9r&up4(SFt7YL3}?*Duiao77(U%mC6zu9EftA+dfqLYCnfEnsYby{Q?{7@+AXuKU<Gw=!FNb*Ne+AF2b<NQTNG+`pf!PLi?v2bEO"
    b"rO7(P2wdyl460WtZ7&i`K>ZgIyj!TCp;G$}7Wd8xu0i@;$zd3FURxMYGIR3@#(x_oUNbfa@3B_QqqEvN)UsAH5iCR#XWgWRG8Ua&"
    b"GQO#06Wo+F|4)ps?H)V%xFiF<*%6iyxRJ^QtNw#|q?efI3{Ur)0~hWI@e4J}OKiw8*?#0+G}U)-Wu(hyHTBV9NN>h+xtdZ4yH9r#"
    b"8i~=`_X%aqnwYKN%Ux*v55F#&C6Z~Y?9|5H=En=sJ%Nj6Qr3`{d)vy^s<$a8)2@@~3ZRBT%)<4{kcoM!VS}8H<AO0TkJmvGA09e3"
    b"JFHCLO|R6JrWp}LsBNgD(^kiUN;wm+5z(+MA3rY0(Ogj!LY+2rYFM&U9V6}M$|$Gc|H@D>4oQvR1bX#Y{eZ*jbu1s4SBR0SOyUi7"
    b"dGhj2LaWYGK%94&h;~mK*hV$VkDdjn?N;c&cjg&7@+rRx!gyOY(X5rIhGVSd%4A71j#0u;keu1=r{#`6xL1<&gTq<7Y~g!y_#N|e"
    b"Ae5DB2mcm9WOnp{p)Cifwvq0UsTDWODQ8-U9EK8u?R)ap&VM)S_1$P~{eYk{1OPKfRVr)AnF_$yo0jOU1X8y|iNZhaaI1?($-L{?"
    b"A`G|+xK0P7Uo?;`;;W}k%bdN#$<mC>^sjJQK2RzCDD7^yHyx9R3>uMJJ>4Wy^$!|7TYpDqTT|vlEUE^qDw6ZKF<V*OLth0pbGhLL"
    b"zy&IE`Z%NgUw7Bbr2a~0DAI1H$Ag;<NoVYTlbfjIiFl}chduy`8XDxc07|dN_918zNBxJQh~rO-t0L3ap@L2|5BqZ6Tne_d#`Dv)"
    b"ql4&i9cCE6qDJV(+QhNi2ViD0*F6NEfFZFekuV-$<yzfBhHtG^TG_nXw-2Gy^k{)g_=3#uv7`-OYz!UzN`1zExoV_y9wJ<#KmZE{"
    b"Fxc?Z>g-O{VpNd-nbrafv@lz=A0Kg>l?>t;o?p|V=D@xH$s7Jhd_ksrB$$C+_rS9;EXw-#USj~-w5A4n^~H*aaik8QJ?%IVeoF)&"
    b"jhmO&iu)yL4Dq}6!fDd&rY*7MXvi+Oalx9HgpxVN(8G4SG?~qarYv}`9-&xz8O(-zW?K>P;W@%O)9FA^1m5|HyQJM7qC{2Ffr;mn"
    b"YbJHj$YJ%%HX43;%WTvZ;kv~_t1_TOJk3ZoXpfuU9M9DvCE)JeRoE<i#dSx6i6h!gr}b^A_Nxu48jlbL7%l+hNbzPE+HqxkCpy!}"
    b"<G%Qk0t7yvsme%NdU7vZy^XC7HyW^Y=boYrxa56U!3|d=G0-|z&{=fxam%r&1-#6j*weAd3W&s?PDY3L$Q3Q9ir|>}Y?gkr7)(j5"
    b"gsCoY#PXb%vR}eE=m!r_@b6nBu4d1ppJPUa$F}S4(tB<y76ui$LCF&R_06TvB<Cy{hWO)<@UHY@Q?_Aqx6|mOH<1L*6iXy@o-IS("
    b"Q^+D{7ldjCIgBEndd<q(294N<CoRdNPM{G4e*b@@v-B}|(eHiSdW9X7E~0=%gym-TRd|O2j?Gf2Zdlm`&$6K;LxaHQgdVA~yJt&z"
    b">RNjXb`{1KRpmrx>31K=v+jIwIbvCA{N{BEc*Q5}tyHuJiYtGOwDkJrcYM;le>=A`g`yUsRP@F4@B^lB(ehiLc=_7?XZYZ~pOpTI"
    b"j`sl`xi7G=34uOpG@m$bH4kH+criQpF|$r<nx^9yB`bPEZ=eUvg!CX4`DLto$6bi~fd|uL8=d05o)Jk2eZ|ho!}c;7FsFJ0z`E9n"
    b"f#Hxc>P#MxA%mXVVn=+VYlc~Z91RpcMmO=}!Rq6H#<h2mhDv)D6n$ML{xEPz2A1jq1}&#4MBXb%Xbl?1UTWf)w`{&|8iKplB%!YW"
    b"^?>;g4&52R0!<<;1SYdI&8O_WLnYPj9F~O#bl|9f^Q(sA)qA3{F9>z&f{XA`is>4zNc*}~c>f(X4be>dOiO5#zt`?FL2kHeUYAf-"
    b"5A~qt$Jdd^9Da9%rY@>lt(ZnS&0VZTTj*^=P6B4`!tW3RwZYzjSiH>ioR5sq>sZQ$;x$n_nSX<km8JX2jM*UkDufHdcDrS>T&Jz@"
    b"c9hGhY{8eoq;H&!zqosXX=aY7%3+~oCS&|eMZJ!#f>tMa1?v-h>f^O(TEqFvj=Qx%^$2obiO*OhSGm1_vz2cbC8vTTxi3o2D6Bwg"
    b"q;_Edm$O40pW7iJxlzDj&O;I{o|CYVlgTXR=IRI356JzySrbBNr-brMZkdXTHYQ^FipT8Wbt-eW`De(N)rp+!=tg&X(Vt@%>seg7"
    b">;_!AQuC(i@ov56uuc(;d_o&IV0Y&~gJVL~l7~y($ULAfRpo5t^6V%77J@O9gEEf;n%_Hck%mMxvqz1DHiBr|?iACBnGU7Gjy*q4"
    b"&+sGnP4WkXG0z=hI5;0AQ5ukEkZ?@*&D>zE90Rd3L6`ivM*p9{y{(4$xQ_-`k%irfsL*3Ek@M<#R3qPz2ZGpRUq-4(SrjP@Jm!4%"
    b"H8};?(|KV6(N(O_BG)6m5ojjA->{FPL?NS^=l&30Guk%lAtTs>2U*CcA`wL(<|96#?!Sc(vVJ-`P12d-5nJ+Y@{&Eot29l6|C^wn"
    b"v&QLk{lE4#1FHk(R-lexTFKR*%GulLF)U|Kzr~4|m7h1sAZG&pJ9<M1Z=vOg;|K^-yp{h^=LiE`+^uI5;s=t6K;BN#Lnr<>zp8$J"
    b"2*9BQ9j$5D>DrObksUqWG4h&r_Jy$AQM6i467=HK_ZQADh1QwvIRH2*l5RV)P^<i`L@R~_AbuiZY;&Mrd4E{RE2itiGqnhoO8)Dn"
    b"HDWc6EfW=5=?GU_CrE3(&QJnhd+rvjnt81(zCFwo^-@RzmHtYX>=4Q7hRI^0uZ!O)EhF;UQSYP#(6&$-&7h9a(o>^rmvSHQEtnYW"
    b"Y077Ke(CTfQ^fmqk5}{yM}C#XqYCA$KSaKe=SD$RC?_&faOo)>NEO;I6XB8#IVA9n!N$lB5b6g-FIk!l!{czJFbm*IAq%(mScrAI"
    b"U#?kRF|UKu=%w`P&fb1x;)~Bi97(6sHX8wsAnZh9x{}0r9H{ggXtFdSJ!2ac^C7<AfDcP<;fHdB^o)-kT$V+l@^e7QJSwR5ZsW;|"
    b"z_mil=B{C#T7*nHg#ozH*3-B%1b}RW;=X{8l*r3A%*m1Q+X{aBkN;hKy|aZ1_q9*WfvYYhe+fzkJA;YPym?S`rK61L|M=MaQH!L1"
    b"a(@aBQ)Z4yi81#prS0mRuvQG8(ByC!RH!ufu}7Q?IYU-y(Jm82-djBOZujSB6UEUgNxpR7Gd4Q{;!xSEhFEE{FX9@AK-*3>VoNFf"
    b"k%GJBOYTnJCmA9OSHl>=Zotl7&Ib>F3^2ZQU)zX-9}Gq7W|7}@3q=e{{qE6Ub|cdteQTntHgh!BmAYG2mJ9d3i6do)NRm;P|6RuF"
    b"vYI30dT&u4oqwAg6~(2dhZZN~Yf<&z8?@ignB#s;S=w3%5eh}9(`FDst5-LzQV9Nry!+!S=}=4_^INtMJs)x&)=iY^LxOXr#rV+i"
    b"tVPqcc7fngagj#o<fy(zv|AR}d1O8Y^_DOLCdU%C7L52i-Ie>hqK_aM^S1oG;!VJb<v9*`9u;O(jf5q<@+L>`S!V2I5eubRjiNj9"
    b"#W$_z7Jk@Dyokk^BdzF4Tq_}lN+rOB;<7HRyI|D&s&TU!;wT%$G-G&ACBp?Q_lDQz9WvSUy^}V7;(h8=Y$r>HKBIp+^~!@EZh4@`"
    b"V4TT!MG~U90DhG$cP8C1EAXgLE*cFHV6KkZ_;5+0#zzZQ^XcY=h(1rKv?Y>IkI;BFt|AG6`)DGkNgru2KO+X+v2x{ZyqB}e)&Sne"
    b"FX9-Hhh!|L;kw7s5wlQnWukQA_xSYBmf;>hkG`ff|6TeG13;o~>H-}^^nB%{0wim_J8}2J34-@Z>`SEu4dEcb!rjs~hY@14MM2AP"
    b"A$etOJ@{_!rUY6uSmGU2hZTO0F9B#9P+KF@LZ1<O?6ftdk{9ZtT^rd@^0cG|y}{r*89gR@-OL-xTg;v+*oC`49qFA`p*PTbBz=>G"
    b"F?Y<zG|7!G83Nb(m|UY45xz(`w=F&)!(ae5Zo9h-<`zc2C-io5_gEx3+-<j%p1!h!$r<gpf)=MPz*~HMs`ahS06Gs89A_yzVXUt="
    b"IptkQ7X{AhL0{N}lPqqr5yLX~E;D8hj06BXmt;FXR3BQ2`NKCbijk!l$Jbk~BFZyylY*IPF57a8&clZahEuJ|02LWhDY}0x%V{|b"
    b"M`%wX^D~e+PL{hc`>^3kmi$Ga&GSB9BdX*}9RcvwC_bZllKQ7WUgx~Naq#>hanCnAq;rkPY>uxmgIx&flUGY0itRfZ!+l7`Awez6"
    b"O<mbI&-4jd1GvdN%u6`34p)4j-!t~yL(QKIlfy1rpXo*7_8(z}U<iYEo#4l6$1&?rn<<bRc7>&%&Vxhn*eivm`l%Z&DvpvE({Y#~"
    b"Gcd6|(a2QS=mwnN-DBU6#dfunp)~H~u2xR-Bo#jEfCXL47y)S3l&+X1Ix3F7n@_?tG`8?h%MKP*UECP6KOT&=xpWt;<|gI;<!C0V"
    b"#S2HfKGLC}Mj7irtN0-SxDX3ohh%tK`YA>kLoQ*{)Fud+uNzQn^nFWR0l4%c8LC)#G$&GSNs2b&{KE9kuf{H!1B0-uL6iRrdT(ZQ"
    b"p;NBl^XNgmF9ijXMm$+6PXnDb6|HV<^~$tCTk3jc(vmG<K}w=-LmwuaR~x_B9-<}{$jlbh_lQ#Svuo)ZE}B8%P;zgQ=bFS(XEH&B"
    b"t-SFWkz-ne1HIzk5GoM^`os7H0P*zxuR>aO;BiS+r)PCxGU62w04}m7E>|1erGi#)i*EK#SkhX2u2!J(tDW$V?1v0Gcu!tPdU@xO"
    b"Ms|OeZhV7=Wx@O?82(5+DigrT^3Ek)`1c~Ih8A3X#B9pVin`BVueSmg3MFoSDn0t{^3@z{dLuVR4jz;mNf+o>;KL81*$i^X@WNn%"
    b"WV-BYy$~KO8qs$ROXRD1&X+XQ1e6@KJm(%0<C?r3<}Kzcm%HCIF327&z9niHP}q-!6A38!erv7@&u0@%Tr-Sby5<xBCacdV_1@m~"
    b"?n2`ty+j-`dSJ*{p`oa1ccYFMMM-|JE-z9Vwng%3C52*T$P9H64dlu&FaE*IKN%SYo4BtY{Fe<>iNG(cFMOVS!s|n~%fKKEwLN#T"
    b"YPX%N%A|}vmtL?t`HU4GPcd!V&2iR1@ITxL4V3j7-Q%e~V$L}1A!Q)<#z!|uJf)kflKkE>rnnoSx{8PK%|cK-r8vW%;17ZC0n<Vx"
    b"(Qb&LM)=VbVTtl4J(oTzX%$f7G34r;%=69jF8ajIbpAZQ40M6b9?oaNcT~DI88O;vSE)Zys2-mQmoTjl5+C#2pX^VV`EtsQJJr=&"
    b"KKIzoju}HzI-!U*j2sl6xse9Q<PiNPs<j25DSaI-(VMdt!Fpal_2sewR)TwS8vKrjH3$8x26LbH18`&}XPSt(3Fo3Uh?sk>?Fy@5"
    b"VQQ);*QL#eAp79wNc~=*Z=#^VUCe<u`Bum*m0|}Y?T$nAJV6sTEf+Qw!uzrT=W7tV0`I`0Bn???Eg)BTWO^{np}LBMKhTY(rTUcr"
    b"gzDb9Z+IbB8DSb#8u*EUQ`Y>unLb)1*kCey)weGXAc6}inoTqpZd0g!eiMycM+;=z3qyyyY_*u5Z-?1?yMhTHR4*qSN8Z^MLGY1@"
    b"%CeE(7w=4NO_H2Cma{BE7w28)P?r-Z%Ef_8^+QXAUa1Noz*j(=Br0W)(yER$BIH;E!2gSjvXDF}(<ejm2Z`{edj0lorj3tJFy%0~"
    b"no_zvMW`luZ?O^Yc$<Eu!Xy|-R7clP!AY#srW0N2`PLOZz}ZD!FuMC=E~8@{1VKI(QT&wW*Y%(+cYCl9DP#m|$4Xx>#du@+4lT)M"
    b"f#XukNh4I`vGJL-`j@hakJ^}Xes@sccPjJ%dyNKZJ?9fI&{LF+ORBi8VtAf-e?%e;g_I>{Xw}{szT(y)k$gLU^sCnQlckA7T1_vi"
    b"2+~E9yqJUWA>-!GaFD*aODT;1L6=2@plA#Y&L~f``}FKb1$O+8u3aYkeCZP}Gx-J`u&UQj;Vc9Zm@gOGty|GURK{P}mB!O6_6NDZ"
    b"-p!T9i$Gz{R$+3dW$F|hGZ0KgncqG4cJL^vFYp#rjZZ&ddqB4eSSs%DtOQ8(0Pgg{4kNd)u44fCu6}z<%Or&(jqc{9j|NK-#Z?Kv"
    b"p1LkCim%83Nlr$A$1b4GqWu+iAwo&g5@Ez<2IPg72Z2iRIS%A|)H@vjnyfVYLD^%C<(nAK-@GL#sPE3Q++Y7+&vBe->R9-syvU{?"
    b"E>osv;@#=aJ^|XSiNN@K2Q#Pkb)vzbnz<soRQ{XHeq?CLexktN)7#S&R#DGX93!2(s0F48^v=33O=zF)Z^*hZ_ut&#4N**4L`k;7"
    b"k(Lw%xjU)dFcxH-4jKQ;$JXrRjDo+n8kD21j>>8>hfEE%R<~@}CDD>hQOp&4bnbjl+CD8(PUHWQJa3OD-0o2tP)r($1Q8TzJCC0r"
    b"Bf2(g-(t@LeLfb*Lp#R!Oici~E6KqrXOZQolJ9nn^e!44U*V1FOQhKU!ef*YU+fr}<2{gEM`Bb!y7YRl=nT<a%h0Z;%D#$adiNv-"
    b"c~xH2IoZt5b}(JuOvG1!QqVR^f5JHk=!QJ@<oSbov4R4SmK981i6@GmV$vGns5TO_85=6A!1!w}--?d5=8m{h1pXQLPR`6`@JKq("
    b"cCmBD>RE^19_}KP-&$9%)NUYet=fV8b~j-04kWzBQFx-2WY#dMxaV1a6q*bfpH?-p2U_{<9-7Ar;+?-qVvar)#>+BB@tz`9=1YX5"
    b"sYj9FTB3L(bTTe7+X^qNjJ-*Ote>pu=Kk{jurEr~n3Hw*-@qa~-Fmf%&3U0dI84XoEE@0O0+Ur*y@i>a8AoFKg9*|{hbl0I+vxlQ"
    b"kNJV_c&QM=^!lKhtE=G|vU4owQG{h>Xi8O5m2{#U3^Chvhd0L}*9c$NNDPQ7&}+0rH%5-1PKq{{T_27hvu#eYWq{*nceV_Rz+tX7"
    b"t*)P%a5X5>x+ZwSk;r@QIfTphoHO*r+h-$zttX0$ob9}`0c%J20v?UzL@qGpBQxS1==E0s5t92U<{8N`)@NQ=9{6Q?(GYmW`{{#1"
    b"_L@!u&y|{xxVbU;`=eC(JBqkrH#!>7on~-+>xD!~GYMHtZ@f~4;$GsO(W4GnoSA!6)(&)?lT|UekXr8_U+;fyfmf{PQ>@~&xLSto"
    b"gf8F~ph6xmSzs%_Kj76cShdL2y5yLC#EH%3Ue<96@CfWa8f%rSgihyPvf!OA+t>X6QWRlkrV1MNI|{Z|(@PJ=D`O1^Jow0K@Gee%"
    b"_ZIDg-W-(HVwUHhkTYt(jV<xMNcdoSy{=ahYQ;a0Q7|fwhrxa$n<Gk_P#eQp(L@bT55&-qeNt<mEo4pX^qg%F-x@KC^?sMhGf<VI"
    b"MQ^wJG5|{Kne@}*qqQ34e}-Boy72@#(QcSE@C{gmQos0`^ku18=2Ofo`<>&tFYS!8PPX(GpFx(6Y*;JLXAXFM5sW8!G3Kuqy0loN"
    b"FhP)oG~QG+w)S~WZLlb`!GCAkN)Jj<lNUd{b)zr5`A}Ou?x@(IOGhxqF;ut+gx~3<m}C1AfT#x2l~fE@NeFks#5E!A@{VTJh|S4c"
    b")y+VHP~g&qP@PLTh6{~cTyr4RmB?<&RJXQ=OYV>LfGpK|Qc)_b&1KFgZ|&9tB*2@zvy)M38?XB4Ny;O>(++?PGVAlU*6Nj`IxPu)"
    b"<ULQ}eigv&!$o3CL3sIWS7>LOX~&PnbmH<G1lW>^=0p-iDPxi(wZ^`X<b_!wRSH}mJY$9H2PDV;H;=Z)S;0`LIZa*`xS`j0{{dR7"
    b"1}9WgdcAw>@+V~c1BJZ_em26Rsiwt&d^j$UplUdD;c<`k&Sl%p`U?%Mb=T2b`>qvKn5G0rvM3e!)_YNYJ)PB+3uFrbGF@_zOT8~u"
    b"+H_38{giOjsr!o3j+3-^Te;wO-Vnu>m&qZ3D2_5|$B!Eov1%{a&sbU=Gvzdg@j&zoG{o82ctBt3I|B0z0rJuY&W9w*83N1kpa|Ih"
    b"?)y<MYc0HWv<;p?2_i+2%i*~&)eHTADur)}6aT+#m$Sj>-2>$9WP;}pOA!4FcouK3CVP+2KLA57j-#ra$=1>2<r;}p9u^tYP-JPr"
    b"UMN&r3n=NoBH1?XI1os%B`$ONl=8={E{sSj1vKz=^(JZ!blc#RaQCv2Tig!v|Lq~6bgfgw#7&#NzIBdq?P$QW2%?>Z)Rr3%hN?<x"
    b"t~}i^mic<|5y4uOg*6qH9ePWuI#gRH2;2nP#aP7EXlm&{EQw<Ga;PD0_QI9ENOiGguYm&|FN^#>tD>a7YY5yYuVcdF%!XJz>n8!c"
    b"fdqT8O!$yQ9L&Ltp1sP7%z{xt{d#Ae#YJDDo*InMyrfDk3bp$Xp%il9y>b7KNnNNwjBgs0?y?E+5be6WQk4F930ycNU)jC@^Nr(("
    b"YXlA=;Jmy`9%j8H21O7H#cA5E3^`9k+Z!q$q`rH6MTMm(1R@K0)Opi9Wp>nwKa>Kv%2+$jRm9AXx<OKeSZ{V(XT!|+FLBVLoCl_a"
    b"QQ(k&ULW#a?|CXLYPOE95`6u7=oqYJMG+JTN!`tLI{;~g&k%uz-1m6Tg_=k=C~!*yJ%Bk)3@HGg&2!{}S-nGfybw^f-2PJ9wZZJ2"
    b"Zu1EaR^-OtaW_bNya4*rD0sPS-EM72vTT&7BfgsIO!A7(&^Jv*J{-8z>Cl}?=$qh5ZaX(}e+)i~@m=QyB#*bY!aLyJZVXhtC3bfk"
    b"?PnUh0#&d-r=w^&#k{HyfJ7MH%O{e_be_ve3l0$@&h7h~nvS?=b)frD`KqM(Y1;1Z#16;3$w6C76t<AH=gA$MN}mW$UUimTP_zHr"
    b"lsT87v%6hxT3R$r-y&LZiLpu(Sa6CIkF2YpBlCBNz==F5tDQ*<pOnNF!fteYzlHbGeIjJ*cU4Wm0H<*kS0_x?g<rr;kPnJwh>@!8"
    b"6T}|fm|PhiihrCdGoa>)wV7AUlrLG0p9(&bUk-_PP`9<6!{N$U_L90wGJZl#2Y9joyPaEYop95*SEd#ah}5>om*_OUi$S_~08xf%"
    b"%kR!EKyDf08W4uD-p~=G{e&}>A(Bx)>wBjZVlp|pxG8a%&D;p#TK-zKMFwy8aTq^!hEi9TiCp^)7raq65t`Tv1~_>u>i*;_h$}6U"
    b"gm{#u?D$%)Qc(5q>|vjp97dDtgebBwHc5cI<8AU|PwMN-d)qY|O%;)uieR<?B$w**g@AMwWeB7-P<12a=*y^JMbMA8c*$^k8p!en"
    b"0$HL`ywy2HlHVG17&w{=?S?)G1OuDJ>eivSB!a?{a&lX+I90O&3795V#(jeW!W)+S(`q^&BbcNibVwC9LG8RQz?TEb-k)mI3_zb2"
    b"LQ_1WKM%YzabI0n#YjO^6vy2@(~M&z0!unv{K=S!3)Wh})46U)WviqstAX$DN2yVt9nELLlX%_XE!~X%`s5q&vBX%8xLYvHr%ge{"
    b"*pddhxbYkZ&<NBTR;ma@8h>=*s9khV@|9>Srgs^MUddzWue8c#ZJ9Ss9-x9V6g`1;#&1aF?I}4@rMe2&@}J*nX?M6_{YO<(ucaAD"
    b"K4#t8ttH~O_=ePxpyWUkZJR2+dAm_<8Ya9^G{dr(_Y21ZW|`DD!UIjC42MGhg=xgYy7PYMxznFq8oNlq){lNkRCHH$kqL$wHa=V6"
    b"!Os_i<^|(c=NO`6I*FeX!qIcSjO;kCvgt=-<vdR8#-bqIsaE>pHx5a}F!Qo@$73S9vDyy=l}Z8uU~L?(L%bY!sB{5pGn_9ICC{G9"
    b"*`u-G)&|p@KA#|obYqGPC!?z&?*o-vGGxHd(qqLDcu6Do?NC)%d+>gJh<)2ia_o2pnAc^xnB~BIQ06pIh4mn0SN@{koDt<-`eT8?"
    b"o%9<pElp9SR;-)wFkacu4F5219=NeTE+lcFX29N4m%U6;UYouthcrYq@Z<ih4k$UBU+`cuAqr#a&pCktxv9Wo-8#NefdLe*Xz}qX"
    b"McA(GlB#pOhtg-j;e+2!?=e{*!qX%anVDG>`E>9V{Si}z=#3M+Q#Q&jgKun8SfO)KV<LZE=R#%*mbL67W;hw8zZtpqPRJ5Ep1%;$"
    b"HL8CzGc87cOj9He#XQguOj14;NM-lG5KHSmP|V0OYS5wVzv3rD!({j_uTh^j-z2ei=Z~vYP(p&?OLAUR4p+b6znb)Dp_fMV5kBvR"
    b"cv@0CFyX7N)so#tuX3FH7y+e)HI-C8LlnhH)SK?_f(o_>C7?=pqMI>VHMjkuSF6@2BUf5soXWaEFRq=UOXI<zz@r<Ye<^IR+);P6"
    b"wX@yT`l2$cjXw8=+AYVB%!m@28M_@p=BYX?GBJRa!h^hloSeN>KL>M-yF1>XNjVh&pabQ+<<$SxlL#D|10XL?Yke3a16kzoCVU#b"
    b"{>HJ37$fkqB9-%{&lSJ-kbA;S$*TBb_Z#nvK$^&TWB-=4>WORriz3k2HOqL3MaQj?z>Wl$<YV=Pdnb#+d)G6ik&xbQJwYW9L2j3q"
    b"^uhBYFtLzXtaXuO*zLsxMjp{X`d@n#5W2h1ev28mu&fpyo((Cnu7@J{W7?55+`bz?Kl5(S+3V+!8`Iwvz_zTz{#B<x3gBjlc0mgH"
    b"VfkC`Cnqjal0Ca)3&!ZXzBpe^(9{Mp8h?|u3Oh5@zIYkDZwB<!sAf_rY(cv(%+@Z9s7HNxVY9x7+IF8=X-NqdycN2&?P`5;p<sSi"
    b"tW1j_bm$}MIlPYKU3F{1l78z4J}+Rele1hVjJnU-Z`Xv`x1tSox0^PLJR!~?3|p<O4#HsLr86KREeG8sd;OK6KhGEVEDH2vpkK73"
    b"r77IbXGwXj1Zq%ck8olo{C0FdoBMy~m;>KiM3h}l%$;fWL*8(H_s#bAqb=R{Hr#I8d4<kz8(=`+-6YENho$_pjL)>)xEjqzsBbJL"
    b"Y(h3OW)#P$otI|)u%DgB^I9C2@;A`-TVqjVC~h^5nbcnzx~ZbisGg`p&T6H49;@S>SWqDFJdt(Sh8IgIa4Lq?Mo>{oliG4FZkn}}"
    b"|08~`xzX8%<F<%O41P{;X!q4Uw{S<&&2ncp5ASc6S=|v#rr0fK?-+13_!-C=dbJgN{WGaA>d~X$TG5jnP2XiC=ETc@bkrtB|A@?f"
    b"RZd4kU(S2Sk7x6qk)Jv{$?*!N1cTMe1QnV3;8G||un-ZL0c%d#=YPXzmvkNTSK~ZETb32xK+P_)HHqr{DlLk<?-cBYP7J@8u0C2y"
    b"$d}vjt3hsx*AR<DDMfTHQDab){f=<5SWO@M`t72tLReMXiA^;t9-r8X#xId*+7SPzeAC(p1xg48giR+xt(6bq^wdH`d`>QJE3Oyx"
    b"8isAHw~C8rQS`Ef@|>4MLH~Jb@q?T`(K^N+;qe4VL?jE_foO<Igw*y%-G<?SBsf+uqI3QC_EZ5eIzkYLdTMsb@Bg*F)m7<}-JjA#"
    b"c(B)7`Q2B#5kDK@?Kbb6{0dEug9$*^0DjeJj@mCdwPDALJDuR#vpTBF5-YM&fO;WqM+qI(CX<-nBt}0GXjg*kna;CKQB_Z5(dAw7"
    b"`wP4d@NUic$yv%zg${b8{TH2C2n4ACG)Il5#>K6~m=6w-i39GximSM!D%>*so!)0NNYb;M7}E}RC<BPx4-_`iBBPta5d=sLbhnBn"
    b"=aPHI8&+Pv`IE5@@Z<dP=^n|V00FS)nSq9)!M}3ATi6l~wlNx-xXaEWnME>0Q^hUigvN(A8YY>@94NS*H%mIg3VH5aV#oQeOqJYM"
    b"Fgy~^z}aBc=bPdNT|6j9YYZvXw-XWG(sxY+$f&Y){Xdh!;km{vv+kK^$OfAyAI6%L0O)O<H(wefA->v=>oHR#-f1G#DL+9>fuw3("
    b"0l)FFHTLVzoazk=vrCzP^f1!r>gnjmBCc<Z3<ofab)f=%?;-#>uvOM<dvUl2S?xlQw2BKw;A8Cj|Mp#D^Ax-&qwLk91%lDOQJ!82"
    b"7oim>9bNZ0Zrd-(lwQxtj!$~A52l~uNa?TVmB^uKQnGS!J=$Z?QcayxI#8FGpWg;PSGfg>kj<U#vR$m72J+FOe8iXW`A!Xkvp*=-"
    b"B4)o@j`^0YN{5|_UHUV?yVtR?h5y-wLPG6xUa}Ist*jzNtFKz$^<QK_ms%HeXPAzV(i%YMl?l>mL12ud>=0(Ld3Z7kdVb-D&jU-f"
    b"?yVZ=cj^j7+8?XL)#ib3+Ij9~v*KOPvL>L)-iR}~J*|7wY7Gj7QF6h`r;!e@1GRjB#I&ol+WND}Z4Bz<OW;(6r1@ZQC`}(V&>FN4"
    b"=J@$Ds#~o)k${i*AsV*rA;~x#H!4c+J*ly+u{A?gL5s?gRAskCvU@Tt5KiY;_}VR+^2u$X1u`KGSGI9+a3Jg5t*g49#)bdIK>SVZ"
    b"f?VIEZ$uz^mP^Iz>6nifn(AY$8d9gRD#2lF`u$|PMvogDJz@QFwtVvs8UB6^#s3Fhm7-baNdZkVAj8)`97RT_c%Y&CQJU-Xd?Kf!"
    b"31Rr(%$+DkG_dgQxV8dy@1P%$i6K5D?s{=<lpl|ocHoYbtTu0Q#n)o%Q>&e{FeiyKDP)t0m(l*8ijizwR6qaFa@oc)s?jI=<Sv%}"
    b"Kk^dbMN&@8=>BoTxyzviOIvyjd7<K5Ckl-5>!VpW!(oF_dbSO;5#o1PZch(iWerGDJ-zH{6-2SgO>F?qvDx%+h!No4J&Olw`*j+y"
    b"3T13TfQz{*Uk1u&h(C!Da^4e)w-jhmg&+I0-Zo|F)5(B_O~FBPfV%=HqQEJ*n#o*OoyE9)`_tpdwN{=2zV(Pxq^*9yx))tC4d@69"
    b"%RJm()WN5+X^i1~Lx(t=5Tezc=vzOEC$XjufyjvzuIGB9J?ajk(oN8s0DNVp=>j;!cg+P@ZER7YduKjAv2JjYw)0)bA6hEPv*>wz"
    b"o?Gsk^+$Ny4a%ET_b*GGipV+m7n)+dI0%LQNDYmvD$FU)TzeszwSYmMlS0Q!n2(@);NkJpw_iBV#lu5zSD7*FU9WoVIFJ{A!?XGf"
    b"E*&YCBgD6kloK-Dqe#`-LO!7DrLlM_7YVy8fp(i#56I8$#O8qr8~vWtz-R9%T%JQ}z+UJ60U&L`mCP1a-4-0Pt|K_s(0Wat6xq1X"
    b"Nf5nRC{WRFbHYr*ll3HO69c2Y61*0Pu>n@g$vml@fbK*8cgxLf5LL_C`n$*bmD$9FyaX*2AlK5S_jn+uND4FF8ZbG5WRB~~j6(YK"
    b"&py<dZ?IdfP`fIc27R)WThC{$`{S7QyJ+_vtgJ=SZM6If=n?$xDy}51VjM-7MG_mRX!TQ92e@?_Pf?a`FH95byod!m`i|&d-oc8f"
    b"D40u|35zzTkTW4geG<hyFk<%VgU-v@oCARa4JFZuB9<-zb)sFooU8Dx4Z_!$N>=o>(x#SQI~cEY5h=C-zM(QVL7K<4g&jOu4t1)V"
    b"T7v#){5{fs?%IOuW@5D)+z)4;e;`y7U#Ku8t0gE{B?An5tYHER6yX3A_g5IhC(}yA1dM*?)faEMD0e>VFPVVQBLDCC`)vMy49Q}Y"
    b"8$pF!Yp8-_Q<e)iqqa^%$(2@C5Ed`B)=TMVEYJ*%0M<ev`9B9k5t?LA$T&Q^(qWao`KZ+uU=Rk#>o-O|JL*!w6}{eJqohG-ZZ9cQ"
    b"vh==p3Dwrt3_qqj5ePGswNJw=+8s{;Yf!y_%k&HbT6Y|qjd9j!zWHc?81mG7&(#b}h9hNip)sDo?^*xfl4bRl5FxYuARh0Tss&33"
    b"?18#)TQ+=U<1$=xj&xgKk`Z-K#p%P4HW1>b$`T+AHHN~@Ax)zC2s=#kx)g0PU=$KdyKfL+qaHi`1wB$^NEo8+O~zT*#=BqWbEZno"
    b"vr)LR?Mcj1Mg<^?VMmQbAdU5F%QN`6EkpvTrt;w|C4q{=<W3@TEL4jVErXp$Yo<3-N^j?$g=iL9AG1&rT*xFZ8|x75mdfEH&#K&G"
    b"RcW^yA_B_7Vy-Ff(&`rccSf$-h#K+t3@TkR6y;p?_W#PBnw^0&smnV76pUiv)JsAZe$7sT_6?Di*EF7Yc)ZrXfzhg(Oli$$D>iUR"
    b"KO*8C_+(yLVGq+Rhy}4eq<!6J{`n-*xNUecoz8AzrccJNi7PRMTuPWQvLO&V?TD4AubyzT$$))p0WvxTFfh>d5g4(xhof4?H-ri5"
    b"Rz3i_&%cqb9mEbu&?)`f41d^xT-)fHM3Ub_w!n2Aru;!TBvqrqEMd6J(xGjraMMD5Zg+Q`dyh5GXNoJi-H?6?Z_9$%C!kNgnAA(}"
    b"@V{~;39nro9cbbg8tp}HW|`%Z%CS{MQ4Hyi^`QPb*SD?5%bi0Opp5ya+dYHxB$z*D7n*SRm`6OkJaLtWpXgb$Q;O-6kU-poR<ah{"
    b"Gp-$}AJP;~m$E8Ywplz{B3u>~2qY7Q|MXVWN`wc_>GUWwS{&A{HNgcA(X=G*9<bXW3w&w=d&YL(Ix&@`Eyi9@gm}+a?wzHX1E{hV"
    b"@I_sK-NbMeAD)BorMbKc-4M9yM;N0<Y4rll6u}6)&EfwCETI{O*rX*{$gbkh1C7HV`yA_?FCpo3Ua?#CU<-sLJ7$KQv`ePV)&)(v"
    b"^>a7d5!uUpmVQjz%^5GqLyKNjTWXOV&kC(adbPUFVlIr}48!ZlYr(!<lPc_i*d9->7L2PBECS|{xdONiF&lBS$30;{29DKjh6&;9"
    b"=M)s)t2=m>*kwylQN*E0j2$rA|A)r4qUc}kFBglyvoJE7xckm(m1`wWV(K+(;ay24VyVk-asWo{wO?TsXC3$RPVaFj%3l)zx<5L-"
    b"p{5Gi9&s|py_>ykD8ocBw$4>&0bn?*3?AvLjp>E*y<}8Bfn>u)&M2^%D-C~=_ku3`It|r!G~6CpGNrmMxksXSLi(NR$HYu6)f+k3"
    b"u>gT>KJn`$qyLb#qLBv<<U;Ga8jm5}`_}&9AFdN67bxN|VFt!g{Ogo4Y$@Umt$qcoDH#yG!ZFRrrLwIxDL9e~(mW$57)-p{TNFtr"
    b"61Gk$l7DtC`2wrH{*{+o7XwV1Qt>m`a~6C0=+&<R9y9=<A{F>t`X&WzUQr+xie1hys>+&W9@PwA$yviIl{MfOVsbGXBA!)HZQHaP"
    b"O&ktsdq_2Lm~2X<#tsot73Z@==j}E`F`;VWcutJcE=|iXKX)9xKpKF*v1+&XV?>q$gec)LO0X)r1n839ocJY$Yg;NXJ3wum9!kAS"
    b"2lb3CTOog5zQIZZTUXHvCe^Gf(|$e3w=@G#K0|)r#U(h3;E)Fb>JlEfR(<S<c(KZl(Slj}W!`w2LbXU8=18qr{2AGjC4{VK?Fhpm"
    b"5lR?x<f?q;K_5*Uh30A7A)Y$FU@^H><IA_*8_AN_M@~?XF&ngs(hctjiSIgyn7${XN3XqQan0{@O{%Y4(%s8`M;n%+5ntLyw5s>P"
    b"?;i>t5Ms{=3&k|~?dsF0K6rmgI%Kpz1)PMyR40?r5c}h!>{H_>mP8?^lX(P)%KDgfb4G5|S8GchG+kFWMvOypBMd|92b=isw);mG"
    b"Od?mYgBW3#&2I-Xw819m1wv%?0!^G*BuDSuJVp=Vw!U5RMOuCtLG9`7QM)PZ?Pm_^84=AA01Uq&YAz9cv?0Ah2OPL>VXP&Gr||eL"
    b"RV|n`xmdE+;&+LIRam8NX!-%A%lqvEhjh7kJMf#`13Ur=n7s&C(_aZ?Wcw}LO*CnH{fE^udA8x^H7;(Rt^{41MW1dUvG-=6H@yW8"
    b"=TriJz5V_vid}|)r7Ua(F5Hw4k66QJ;pJA&pxZsI$X0N?*bB_dc4x;W^nPXKR%_EE!P`qAndmR5e9mP8^jiL;V-_fjmQge^<yDj="
    b"E!!b${|>Zho3w-M`4(>U5%S*x1(fI6z5U5*BrRWw4BVAd6>5lWp@Pnm6|`5mPr5?8D(?!w6|swAG#*CpS_?1{<&KE<6`5$oEmRN!"
    b"=!d5WmY;u2_f8+kOXA~v`&Tg)Uw)n7ToXBFar%{L4*)k7*b-G5?e1)Fr+5;JNbC~}<#|CD&nTBNisR_;lM|KJ`JXD&R1N-FElMFQ"
    b"78TpbHb5CG4Sx?NpnxC6TI~QBn*RA%nKhjw;DMnWO(z{|+rjLdg_M!07kurAdLXNXkuV`xNr{**AMtv*jJ3Z$*Kl_JDk%Q2ov~dg"
    b"WuBfJEv20|W#1cSGlfMXA^u)qJA=s%2d0OYGK0&o@-2nUft5Td^@h1jQ%mmhc3lH+us9aj*c6x<*7Qez;1ncWt0VmQYe<=@i-h4E"
    b"gAyoWD3+q6$ePwLe(#&3uQ&#|TCRN~y6f$vIRFXD&3FDC4#%(<VxL3c&Apkd3x{WUY<$*KBts<76A3`_NUbqY0o|RMcuth%LdE^N"
    b"CUwK>jp1XR<imwbp~Jw9&dF7s@<&7+RIz%`az6@y5H%P+!NGz~w8<$>0m>?Y2*%r~jYuD{deW^-U_gVy>M><_%V(R@<5n{gIh;T>"
    b"HJd1O79jQP3S#Nt`J`lW=6rzsyPl_)Dj=cUR^EepEK-_G*yH1VbM)jM!!flS*oBvz%`}XDI;hPFH1unNDM*&i48m6i&kgl3X!WAI"
    b"&%}f`id{`3d)MP}PLK<qptW;#viwl>Vjs)FDg*(sg~K};>$rjo4D?&Fq9Bs0a8-F;W%#o94@J2XgptisvmZ5vsJ}ql%I%U4rPh^s"
    b";bYxmSG|X8ePU<6voG?Ckx}F>ww=A3FD<t!O2h+z19=v>KWjhO>A~Wg9TBS#Q0yVce99-$@)=le0_8ssQWf%Sy5yZ)<N_|Rr!MF8"
    b"(o1@2Z?`Kk9U7Xa(!23UC<FkwcKX$Oa`{E;ut&)dL8QxPs_pwN7*qSXuw!8bZ$mS|qRpmvE9_v^H;{qCBb-3YbY3UP^fip@_f(>K"
    b"y={w9fp|^{&gWv{4KP4s69IA|psRhaR{7uG;kho{dom4FEEoSx#?a1I9mm3zGd7{UHjBFIKfP=uqxT47mh-JARzE134w^5uP0sWN"
    b"ZEyOisLLM%Yz~k_=4mmb%4GAb>w#{-IY&T6Y3AyWJk@Z9Mj2?*&_rVUoftC&zXL8&Gtw1ITo64ol`zsU8ucCOUK0>3tymp}jiwa("
    b"KX7)54C?K|{^KINTC0-o_~(O)9Ag@Y-u+ImSHIxlgF!`msv>Ba4$8rzpdG&K#rL@6Fn)0qSp&En8eOWQS5DVAM|}q&=u)Ab6;93X"
    b"S~x+=;IW8gZAHDxS#~LM$4G;p^<mS1*aRM7#?CINq;nQLa{Jg9%P9g`&3^b#s7&KM&A2*Fm9&#ItYFL<zw8}WGH7^*TO+$DJjG02"
    b"{6#Zn#J>?JY;+HemW3=O`~P}i8Q~epu}`g!h*#vDf>T7j)KXH@kIZ3T%u`$()U7xYV!|R*1?6Qtwi&TjC~WQMAlwI@f$twK#qEI$"
    b"pj3f5YCX1EULB@x9iqB)5!yO=hTGdJq87w{z4FTvb=zW-;C47iJoXudjyTQOS$$spGmiyHLG8uF2B^-VCr{&t+ZZ0kSZ=I{SZb?6"
    b"SfcLPdD|hx@)Q0z?n7bGncL-V2*OK>nI6;fbOK5ySn+tW(rO|1p!NAZ0ZgTG*N|B`oWP8|hvA&$bZbOXsoKw0exg`PsU=u2_cKxp"
    b")`F{{^N_f#1NA4W_q#P(sb(t++S4ZtLY_hNF5dTKu9nRvN&Cw?htempv-nb8?4hjs)Ji(U*=(rEli)?unx2GSf@!Q2n6V>#q2Tq-"
    b"$26qcfQM8UMy8t>%ifF&Vth-vx?_^v!$Df65917U7f1zBIwMW<GvmK4&lHh}^66z6IZr*^K&<P^lw3~(It&yRc}gUEwFUj%3Kan`"
    b"R!M;h`CIzVjtU7rwTRvK^SeimwNNto6Fy3sPu_T(=jYESgwWmo-C*j|&YQ?k#Pe59+L&OLq?<C)*MdH0s`Y!hHChR)c!y1Gdr_pY"
    b"i3y_k7fl>WDr=yp%3E%odJNE0^GLX>Ef_7)STLf1ERf#O_GuzkS{|eq2Qw(JU5Zxp&yh^5FU`}98guB7=%vYPxl56wd*%VJ9Nt|s"
    b"Tn*R|X-`Bt&!Hj087P&<9%&@XS$)TAUkf8hyj+HBV^orboJ}LHJRgEw=FXp3OW>Haf3lh)M=`$J;+_ZGZ-$WAGco-g^I$xNvG<w7"
    b"sYb{u;EkZ%lg|*LCqX`^v}+E9rGp0s1KiVwSZC3BB8<!yt-mbVL;JvF=XL0`&xFr!G+CJ|A6v~sb{k6d=TGOHVS4j?k>Sya>_EPk"
    b"B6MKYf~2zZkE3?55;^?z8H8|#N*JWqvCg4opmU7j0EWj*PeRD+GoIFzio9bwo57J|t=msa>SH1_lTN~4kl=A;iaa8HaeGxL(6Yun"
    b"+28~#7>085Ay${aukVUClTj?uPz(ck)D{`C08x?w@c{+Ow?2Q>LBS5!FF)>3<7eyj7WUGBegbeP6^!E^JupYO9P5A*UsFPy_exI8"
    b"zS<zGROtm!@Q98%BCs=Bq^J5N6Ua_r?yT-ddYfetGs>gioks324OC{&w8JC`51akZQxT@`AcPTR&4`j;G~N3rz5h-wSJd&$wm4p>"
    b"+c>0>L-U)MUReQ~r+DuT-j9Y4e1@g1jgD8UW5uT+9B=O;tL-<PUFd(4_?Nw&9PQ;E{TNsu=ogV97qxV?xMJQTk3w`qdx)*Xy+j}Y"
    b"oW{a$DKc-2$x5W_<uDL8%LqYH5(a=a1;R{C;Qy;T<Jul}_RKDbf856K=+5m%mom}uu`B*p^z!3E!zQ)@NX=PR1)X_rJ5`AqH(FjB"
    b"7Bt@?+D&UvPD31*f0F#8$_XLHJqoS`&keyahKYEJiE#<%C)e}c>@d?0&;>#S_GYwMMU*p+?TZ!BAJ_y@!dP~EJhxbqopnvYtv-Rv"
    b">FY+!WJj7`o$=Dgb@wQl%d&+$Cu*Q{st+lxiGs=?UV1w+C)FrY!kmd~5PuXvwl9cW5k?d}W*7dqfRQdDY&Pw%!|$VJ$qCQv)&YiB"
    b"EW2<ctKcr{p?URQ(t*Bblw%{YttcSr2Qh$saFlA#YEX3ze3%q1b`5A@x&Io(9bPi0l4nb%pGSkY9zCOkNeL}k6T$AHkbiYO!C61="
    b"|7)?r<dUqVw%Mg`|5lZlLBf_yJkZOd<HqAY+OT8)#7r<_C4stVn{J`Q+o?Nf?yKbj-6Y4fD9&DE<S~716Wf>l8<Ee-^+i?@SYF+N"
    b"s?VsLVwX7uOr_!!2+F*+{Dw@HW6fn_q}oFTT;h(KyYRhK1%7;4;O__Cjh4%jWV*Mgdr*T$g)esJ;`7eIr(nFA(5-!m;}PtFMK}9N"
    b"0L_Z3CCjuE_T#d+ua~1|!hWoQXT;XpPQRZQE<(37`B}Erb?ArkKnV53OaBRIIQsc*2$4{=&h+f~Hl?h3fy-^ERSwGn%nkce|8|$A"
    b"p;VMnloprxx7r8~GB_LR-ksd94WTX5z!t?u#c_|CYGw>q!NiHK+Vm!C43qyiw>rGJs8{+a!BEYFj!z-{6p3iUwYff$dHB0C<?PtG"
    b"G2WbtDifO}axkcOa(Pw}pu==IhX$KMTmrXg7m+hDEH>Gjf)0$v40F|%!yLtq##m4USU*=nRWKkH{Jw!eo?YD#iJ;Z_Ya47MZ5d2H"
    b"rY52Yfj3tezgkd)+!yZH7d1;|fE$rsQC8h_uT5!-9ocwCh{2Icy+ylSw`8pPqCW$~ZUv~jGzJcnY#+BrNoVJhYEO>60z@%v;W&8>"
    b"ZUWKAwfj8T!tQ<uKcGNK@7!Tif(0lw3d|G15RST>#RHWtF%CTtTK&mqXu6W;&SS|Hb40fPAH({*Bk!XKVx&(Je|3C*6~e)2%U;45"
    b"zgW_Rw4O-kSxY=zz){@?EeW~g2{|j$DkBr~pWbj%CeBdwAkwmoOPLerx~NeHn?j$hrVt+Q@n@v1x;iG@FhMHyTDqP!-Xz91vLS@n"
    b"cMwJ$RU>CZZ6r5GICcFkyrqU6>Ps&HyO1<&B%v_@uH*>9pHr9FIFO@EypT`Sgg&$G7fw<4DZWyKb$YRUn6(6p{XWRMJ3)p4<LTrz"
    b"jL1i&m~zUVxl!F4991Prsu$-T{8s6qeCcHfr|=(jJqH=!!CWVqqX2DFGOhK@B(?$|W8AXn);VP;KUr~35s>U!nS8PV<N{@va7s@k"
    b"$Yhclo=DInQF~E;l?mZki#kW}igCDWOJAD`3m+*gbDF?Dto7l?dC<XmV;rCDX(%rT{(#4R2_nxQHHyC4VyD+&mxvw&R+MvMu3C-R"
    b"ECC$(_v96{uQcK(-O3z<?npg{GAWARvU@)K^_@S@Q9;N(`e2qZaqZ!9O^U30UQS=^oJX3OinJ&P^hC_il#C$pth<L$cZiJcBYx4#"
    b"e6At$Z)&%BApY+9oqgA3zG2<gF(|7_Ot0pz^;dLeJAEm>^XL)Z(s|b{`thO5zpky{W&~2D?Iw#oxgf^*M_!TTPla`PAlS&MZ}(Np"
    b"_;HD6Ws<ZUdWzE>61@DR7_*aBXof-X?kPYd>MmU7ERY_&SMWP^?zn5{AHLC_t0~qdjoJqmlDjXUf%&8z;G5-%kw=GMX9jml)-u*e"
    b"7w?;PF+K`%X=v^uT>N6LNP20moD$fCa>d}xQ~4Lx#z)ebAx}PY-!6mAi~p=iiURJN8C5NcUVfIWAM`mayhFatc9%C=)8T!0LV;bl"
    b"A^zsvec_Hq`%>S*Pd7l@mkrobsyp03c<_8STxYg-7B(04oSbkRoEkiW{68C9#D2TJJ178Zq_<~^I=`TIiNe4WiswGASe91~=<(tf"
    b"E^F$fGdp&82v|?bJ;ZONvxo0G`$0M&+t>-gdITIm%1#KZu`X_nPYO!~fYxfCcr(EuqV85V$Tl;R@<KXpk<qDtj&mc>UZ_r}kS{x{"
    b"YocY&1LpgZW2b&uoh*2#%OHhOI~=Y^cIgCxaU9YdGcs|N@RXp4;Ld$LUYzG-=Oqd5b?dWQLe7eu7n^n0Y>K2rBOe1#>QIfEg338%"
    b"4p6_<t|hrx?naXW=L3u6e`~s6VM0AGQn6K2SQEMgYHDGJHtq{3@5}CSptTm+Tgy;ogclVFa>zpT+bafC_X_5wOk+3YvW3U1;&anb"
    b"nm|uR;$c8{9&zhVl%rPpWaVv_RK1*GV-|}e>decs51DN>HcHN}G2~BY6X;&FRTBbrBfI1dzI{3ByyrfhziuL#wBo4i&h#$wa2hv`"
    b"1Fr2~X|YGvUiB+qG$`%XwO6c3G6|bb6wV9(qs|~MEK7N(`Y>NzG8P>LKhUaI<Bu=|n{_<HGXH0z<K5zSZGIrEM95PyB@<m`g{Z>r"
    b"S>`%@_c08ynLBZsDgC@7qZO5!4(^JB!Tk!MC*}KhSK<9Nnk9P?2$Vi%0owfM@a7Q~@Vf4*Jt4+mp<F+^R*EM(W%ej6ZJo9JrZ={p"
    b"8^>*lB|<-HPiK%AJuSpz{{4YR5I{6=M6o=IxknEKXcx0N<4$JGw6Igbz6s?aN`?ngJ|6i4_p5j2PS_dGb?gR};kIkY>(?{U2%a6e"
    b"TPlXn$8VHiHGiF7v0#dfm2#-MafGanv{3;y)OS4TPoFO-bh;0N$B1UA#VRW$s1;Y#`vEn+strq%ILU9nu@3MVzFsC+dIE~7&tQkK"
    b"HU0Sjz|Lo*y66o!#ck<*lK`3OEr$i+7{N8&(f~#&<(&HPA+kfDLIB<U#lM1W+^cCEz-ZZbpZ@lTuz>~EP%{0Pc;~!LG3-kS54UsW"
    b"Y;E*JXcG(0h(n4pPCY<k&(PAU98|_M-wB?MQG1&UE0B=dt5?UiE&E2M6XUm!4bdrm@5CIW`LJGhF4V?h5HS8-CV~uK|4dG|%9R(^"
    b"wX&n(XS7%Rk&xp8yX9Oae1A1eS-k|bwrfsq?h*W^_O>0m#NK>Bai9J^beL|ns>LZKFDg;rTKFs8p1|(PQyer<Raw33eX-m|cJRE{"
    b"cm(hA>_L{x*;H1koN@#;+(~>>7lNKkom3gy!}?}}XxM8i-g@<%bKwv%N@056T35x%Fu;J2Oo2(d+JfMHC}Y!U04uNL<dW0z-Y!hB"
    b"zHp1;dA1&5yqDL18_Ff0Hy}Bm>ku;=+`;x@X<75{IakbT$T}cTjr4M(Etssigtb5k&-s%lCbT;Saj{0GmOr)d;Yi9fC`S<W>ZlI@"
    b";MD6*1FpNOoAjHsyLc%DK$nW=<wSmP-oh!#Lp1nV7A&&s=|UH^M%uO=u0T=A*m;Ydf{+kS@sYdGs#q<hq%a68QY56NM0p3ib*K`B"
    b"fM_zI@ipkH%>2-A2DO`;abheQ0XlnUmWL!JKru%nC@l~+v2y^i{mY^zj?ZEh>w;AP*H@8)eMCHuJeP29)N0})pU8qr7JNa#n@jF?"
    b"4)|7GDTh#SzeuHtD@?`qU@*douTL|{P&GVReP2LXQ;D%qi6sY3V{HuQNO8h+K-*E^q9C=`cc|^n<HYd>hqTK8qnaob=0`}!cvT!%"
    b"eP$N{JRt}AjAFx!9>MuPaSQ}Ot!wIo0&B<oJHH1|mtU!`pED}PRyFT-bGCnsU*fjR&`3^%m5?Z3EJC#@>Ghf}Ek}!9CKFyLc&zrx"
    b"`1W0l_Jg&N4PBiJw3b&<`RDJhmI2%*)3&A-#ifY$B01mp_k^VU9X^R=H=}rHW;M}c=NRcop($!$m$QxX=DbY6vsd>TkvrSw+GH!}"
    b"J4>u)1LAl)k?^UKqro=Fsn46!{;tw#KZO3aVHC%YL6&}oZ<L%yz_G#Fvt?%fL)7}KA*!wSM>i76etiuk5%!r3lgNN((Xvo7HSOLH"
    b"tw?H5u^m%Sno;+;75vwx$-Gz&UbdNZ!#Pc++(C`ZGnBHyJ7!6Lti2gX{{AE5NO_wYz87`njCpqtY5&5XZW_SCq4L<)B*E<9jXcYa"
    b"ewqP#J~zR&PLw?+kT!rEFPb4`)k)tx8AEu)fGFQH_91t|k<S;3ui9CJ{Xv__B(xUNp8u}RDfvwH%H$rr^#+Xae!+x}c3w`uS3QO7"
    b"(z6^Mm(3}#4UT@;^X<?gpoIcou<lD-J4SAtdg^Q@ce@U)V1+{LIA;GO;|r9(Q+V_Id80r4GAFCHjejk{jfv7!4thl1pT}21X0t^B"
    b"5``i#A2D$Ty{faqDd_m7_HDSG`bR!Was5XQobZ2d<OQeOH*~X6v~9KI8evMc74Il!_S>m=zWcq#G&b&W=6rb-@su<eHD~PY*lf>Q"
    b"wI&v~l4x#s^eJii!f|SfFblsRfvnL34DH<`nTD{7N9Dz$h<|1rmF%;c)wYqvh&2@HeaX4LOcPhXJw?t}w1%K6TBn|>mWG!%gle5Z"
    b"_?%IT7YydJptb@cRn|XkyqQesH?SFd^>Ah^`1M!Lx33XM>8@$J)JvF4W0Z(jV%g~uTb*-Ni_xNv>oYkV=hK%`AKyInLe(d}MAGOQ"
    b"`XZSs!9uP|`Y?Ma5{w&xi-La#NY{9yq2{3~4tuNC@VDSu7Btn8jRl$JZ6y>%sJs@Srk16;A<-2M$;%V~PW>g)=2nPJ6eGvF`P8;W"
    b"fK))i{**W&-;c!Ek4!_Fjo};u7&QdD%C9=6F$RDx>uq_)Nj=b^rhVm3#WF#Rp_IYR+#4L$_fS$rg7YvRa)%(z(?9V{&ShO2)Wnzw"
    b"t4nl!ED*&Qm#3*`3r+$o2w<^X$1A+AI~5ENWny3;8<LW$+FR0-o81<i|Ls!Z7|FVN>w;i`%gt`vxFFur1E~4L+O29H_glV7@^^EQ"
    b"f6)h3+sUr)rm+8Pq!Q*no*#_SwYCEldW;cn?`QYtVsJaxdMd4iU@QinoB0=g<=a=F=3Y*}hA5A$Lgm)jkFw*!0;5(Ylm}Wj1r!vP"
    b"zE@&~)5<Jz-M^K0Wo<eaP<o=}$^%SzOp0vewr4$^%gkQiVMu#3GhW}p_X{b*oOmDY48&Y?A<8M>IeeLFuMgwA86?EkF3v#3Q?e<Q"
    b"Jr%(j>GRswXu$uhA<m5A5Nprq9lY_5S#0ZoO+)WLi1+aee$g%=5!*8YZBJolX{))BZ(NI~z4r^A#iY6b+}XJ_Ary}0B@Hgj0lgiT"
    b";TcG%$iM6=`GsY$Qp$&+xn4_2<VXq%Y5DcVMyr+={s}6^9M6u8E+`=|cC`HlvaC=F$)PW@)7@I}MxRgq!7`K+aSMUe;zt1PaFsYv"
    b"BkBeZza8GJzE9!X9PHZFykWd6%Qya!j7`$lS1fH5g$>`yrg<w9_IXBY|Bdp$M_*Gw#jSjgcff3ND-~)IPm*qVd002^>y=-ovfjIE"
    b"u!%ONAP{z(sfbHn$R{Y^-qwQoIBeN_l}=<$0wr?5>+f$Un}M?C^<bq^Ihv1v6rs7OnSI+JgOB9*LSHry9s3fwPBit1D#0Gzs7V#-"
    b"bXMd@Z@;{%X08#|xX8R*tM8&rzdIC|ga$l`rPmH1Fn|$53d9!crRm_5!}U}24KRq_iqH$%B+KjAbV~W^+<qRt@l?Iz;?d3>zmjb8"
    b"TYy}m$6R$`LR}S@uH|FgzRf6Y`!zXq8?c5|4g|?cY)Sf0A3$pNA>=NDBq%^7xR<w~gPo^cW*T#C6|W-lq5*XrVhyv;8;=ID3gWh0"
    b"elZ&~vK-t%$!hhiPp0E)j4;w>1-Q`VzuQ-{!(}*fFX>Na29qWK4Y)3lG=Xn9rSy1@2^B5z6NRJm%uhFk9*l3lg#nJlVVWpEg&h~K"
    b"(#aH|6Eb{AS6EQkCB3<IsuKb>vo)reCwo4G;pax1m|)|EL_+%Zh;=3qVvSPKi2fr4m%ct&usgPT`8evCK5do$s*mBRw$H*@wHa~P"
    b"YpOzK!Rb{>hCwl+Uu_;W^++JxfKK7BwW4?;6jblz6*HPg=W+Pa%=wepn1WS5^GsdMz$@VZ_M)4^f>&uD;*E#}jaVAKqm!Xj%m18T"
    b"_SFm7saW6IIx*eveVowPwVm{Wv%qQ8fEqX>_?wGXL28xM?T>LKd)-qbeK~j0ubnqH=_nLa=^6GMUB8-=1FlyGF8QJw1*qJ*zpg@9"
    b"DmTz!CfQ!b-#tT`Gzjuz5|Mp`cwVvf?diqLrBjBxlxR7zsX5`-#)DSxC2X7Mo#j=o3Bm9CVTi!+6~aLGEZ8Q!AIZFad4lke%RNmN"
    b"{0YoRt(BQySY>Zm3NO#k1WCkg)2cRewr0C?#b?R`Jj<XaDA#~)MYtoX5Mlg|c<PpWF4g|?*em3Rdc^J-%?>Pz1H#i287uN!&%qeU"
    b"F#I{CHSoo{N?d4n`2RL{E9X0Vo^yFysym?m9osvs@6kOv(kZ|N@zPt$KLVN4vluHT2jy2xx;S((e_CS>uB11$JL(e<dk44Lq5#uI"
    b"VDz<3fK9btZP6t)bqpfF4e}gR_)qrhEae_bza=9*Ksf_~1>o6X6mYa|g*jy~kuS1+6j5ZrwMZXiQ%j6Km3^>wWT3~pd3AI)5`DmL"
    b"z|CT(ua`L>5&t+g;Ldc4iQ=kY*OK~U3Q-6?N|0t2LLxYeiXc1zB$%LeeZwSDj4iQ+H;#_`wXtQ>DC?D9;Xdk>8i^eb430C5EsqWC"
    b"%Yiidv&XmeFHshzw5cU1DX7~uV^eOQljQP@LQT<}AKX$C5&Ccq=<>(yg+UZU$DU2s>3>sl5B@Eox7gA2Qa{Gl-6B`P-VN`%X<97@"
    b"NNdZY^8bqTQWsPS^K0XE3DsL$KvK?SF<rx`Nx+sh(7TweFYDi;`uA>jkCt@GZ`ZgWtVO%?HNw5$75j++_M7&lsb0iL?DjCOVp;*O"
    b"&?ZTFyb8c*^K>Jzf~pW2;D|i_2$FoXM>gmYAgw+sFMprxDA>+1(gjlvx)~@1#^1>@W>UC^)4{^>$=y=4pO7%rk8))%NJYz4#Za3!"
    b"Xe@ugQ2aV<W5C+fG+N`X2Vka-0z|H6_&wNSG@bE`0(=71O*LMxpQ#7JE7H7F8^Dl=t~DwZPXLZ>LTilU8UdxG3c&a3{#(JCpXF&I"
    b"7i)4i=?_xXS%8TiDFeF`3blfe5H_7W)Iw%wLvm$LzgxyJ7n+Jk*VN&+;D-PGf5#GzZae2|L6{#rP&RxQv(b}4R&Sg3BCXQwAppk~"
    b"a~2Ii3j(UrKAhi;E?n-^m#KV%^&}?ow|aJfVE&x7=4qA41WH~(tcl{hv#&L~K%4{4;JJo%2e4_lQy6pB^+eONZ_|NANYVcRAEE3r"
    b"L5!Fw7KHpS(q4?Eg0y?J><#AR7!)7YPY~;0OL?M7#^wEq<^JcXe-01z?&4i25%Kd{pJ2m_zXp@PkjJ`sv}f{?{UNyHOvrI3h!E73"
    b"ND-p%yg6GgFkPIJYtgP%XV20%Cs94+JaII_Q1=44&L;JzI$j_~@-a{~DPDJDk^N&;*@(EBwc5Ov0d~Gg;(T7)1bTC*;i_KvWd)(i"
    b"%@LM-{SoP4r<i6oVC|!6_*%;6e=V2=#EVYvd-(*2N1z_m>-P#B+#Xx{9+^KtO`_>VBceex)3LGE;{zwyPIbtSUqC5viDv9uwr8d-"
    b"^t1R>d~N=Yu?ijUUH{qX_G(^YTbp>wE~hNF+MZ@Kv^JvC9yGKW;}Q`BcLfB~mm8ZMx<tbIHSicHUDTmx{-pPucDs|24pm591Q?0#"
    b"gU0UGydT_l3TnR0>JEx4lhKBJlSf&YPBiX?45ktau{k!?;)qDKa)Leo=v%G%HY9z)4V${_13veg?kc8~y7o``dI18bB|{oaDSoNl"
    b"!2m((qGP`>hKq_bZ|=d{^A@_j3l1_gP_jqA|9t@I&p>gohED#V%a(RkEFnY=;z@T!bIp|*+m<R&kYGqNjo0#!e!1O~I(c)>PbaI6"
    b"g&?4Y)F=<7+c#bgNG3YRwo-`@8kBX@O|xOp?dzr!$6=wjj3;$}=Zu1HHW!h%i4ZSuO{~Oclt*MiB!?`iwvyPRo=D9LcMSfW(0HuI"
    b"q00+`!XLH|3pc6mk;M0STpUsCdkcKQ*9vFs9<yf_Mw+ErKlBb{aYq-W`vH~f1)71dbdLD^ThSAH@R^ZJ9F6<QCCmIEX?V+OO?_W%"
    b"4_)~cGm@@$OG4KLZ{~6$>+WTuZ`xFdLG0{RC$Z24r84?dsFw};c5ukWMKMQr?GClLm)l&sX(RLOc+opkD*Pb>dBe4$u{nT&6<gcZ"
    b"`$`MD-%aBFLwoNA=s?yi;uLCd-KlsZ%-+RBXUC+UP2|rCn+2!~4XKSZyB<>3E!A_q^Z0Sl%wc$*7x4JEGQ6-0(mBwJxE6*Yo&zbl"
    b"zkx@pRPf53%vYd!!bpY$T)5&tBvi74IhoYbg!CIy31v#B>^<u>VhtNM>w(jxs1-I9VLQuxoUL#R6FFO%{NZmhZVXSdSwb^XiPfV_"
    b"Lr4B`rC*i-AJ#gnO)=RO*)VirMtLykZ<ZU@=Zg-X8;imCv1bi=OFv(+b@FFhkI1(#F?w+^P}I6q29Y%8R5tg(V~S;KOs-^jBcy6q"
    b"zdluKCnwmcM0A{?(s1C3mJdrh0*o^rhBh!OPm-^p;Z-?qU{els)i~{!VFb4>U-czY=ca@M$WqUo!2KA=e-y6d!QCl^0-Y7e=(?`D"
    b"SWpR5*JiUuAtpYp1^913bLJG&;!75-qc_`)g*E{hJE77Bv(9c>mzLV}y5s7e^C87@ff`tGuWB$pFK(IL44wLQg<NNE=e>9Z2n|&$"
    b"%#cFr@If0xs&V5Lstdzpv)PLlO5Q2o17F1kg5A}0OeENL2m{`xa5XNZF=B$L%@*vgk$X4tZ_NZ<a?tvimav3v<9B{D-L!(O0wRsy"
    b"eZA@}r(KknO{)a&#b(KC28yG+!6#A<8bgT!20K4ksM;N8-jMC8lCF|&Q9u6jq4WKLlB`R*!p+$Xnxk8dcQ}8FxxD$-5a(w<pySjQ"
    b"*A2`Z+-bU&C+$@%wOuyCwtdLt0CsIOO2PPS#5TAbB?wbd4Z~a=esF1~v`&c>-sG{8e%)Ej#@gMX5!gV5Q}+isx%?hNJ=mLKQ>=f+"
    b"H2#%>g*S61TMU17+QZ(A-<l)#K~Az@5u+bq@;cZNpbZFw67c+h$vcB+k19rXnB28d(HEL6<gr!`Ma$XS9zB+wK}}efAFgHTlwuA+"
    b"G$3Pml>{=^77AiHp|t20l?3q2P8vf~jhTJG`Q{2@9eQiy@o`zzzvh%_4jFEjLPvfa4t9hXvY$U5O}Hy{`Zm&e?{dSraMG%jd#A01"
    b"8SkJ}?eGHcPDvxstpKK8!?t;@MXu3B7qpNHrmgG$#0U0Fr-}-|)sPqh!ajQhy<|^*6~n2eyQ@c!=ze0BU;IrAq88*j>Tc~A8<+P3"
    b"J$p=|9FX<QKi8NK#@>wcENkrIto4OUFJ&O6-5Eugnv2n!A)CVK`<YE1?lBzoiCT!(y&Namz(dvgsND{jj`wj1Z!3L2a0?XUb*gJT"
    b"=4o$*ismAle~?29#ZO1Anp0B_I;Vth;jq@rs);G)m4@~rqC`f+(3ySlZ#E7H0I<O1R0XeBG~8v<$oAnI1I2(V8ue+jvr4d5;($s="
    b"Y!WUnw?~d)SHj=Q?I?L^)s4=3U>9_L2gkp6eW^1%VMI3+Gq(rWdBB+bLjf7{y6~LRHV5T6E#asiA(hgG*q__^iAa$5jSTl1mtXGM"
    b"P(+P@LY{z7hIBD1gDH%}-lnl*WLK{pwjz#axvz^vS}?KIK}WcLm)l9=@#NpK^~B|~I&(06Ko*3O?OUIA+o{V}1eIDOY@Htai-9*|"
    b"BrDngU=}tfRWw<JepH$mAXSEWn;n1NSF9q>5H8(1x;eg}x_@KG?o`0S5o-V>s`H;k6+d!LP1&IH%n|nb;Jsb+G7RIcfU^=b^X(lf"
    b"7HmH!*SkQr+he{63TUIyI_tihW43K$WA$h1!?DhvG=YvpV}A7%ZUw|fd_zIx*3oyVK)#J4F_P(HXjRH&?V(OYRKN+<qGD+mf5!+w"
    b";$e4Q7g49MjW)xYdn>pPi?_IoWU)#hNYcDaUX6b6qfeobx@|*!>RQ9|K_mHOt*b_@D3yWb9Y?6lVm9{P(V=MH#y4J|rLT4d?Kai>"
    b"fcQ9`{(3f7iTpp;-l$oQV!@uH>ck&<>rc^pY?0M%hI`Nw-Do6D6vl<uE+WDIr8jw8z=y4B_^W_aUR?OiqBo0C<NXh<lVGy4J)r-;"
    b"Gmgz2Ko#c+g%Ff``UYz?S2NVUKNwzIl>K&86z(y4)6ceUs#3ZllIDx0YrOTs-R(aj78UPfmhOVHqisZ!qB_s2x`Fr^{P^?a$uH4h"
    b"rjoA~ki@p61@jvx7$*<+4YEXO$Bv*ZT~9vR(vG=tVXfdYMdMr?3Gk=+<}L>HdWf^zgSp1bmT*Iv;vK2U2uH)eSz|jV!p*LGWRyT%"
    b"!t1eS?1o&g^vM!0FZ+zIS_jW{|FG+jt6VDoJnwEUerJb9?aA9_$+MlPS#LLv?%u6ca8@(xWTW#JN@pFy%KD`p0sYw9J9s81QY6q1"
    b"PvQde=|;XWuDi~C(MG@xW|HZ!&x4L-V(_h`3c=ydcghmk==>j$^1Upd+8LkeAFjv}A2i<aDy$*<2zs1zx6-z9MJ|RbMD2{e_tF2H"
    b"c4c}&g@_b2p7V~u`}<SvFQZ%3_6WY?qG%|4&^ualYorbgMz;(uJD1*&RxI>->l4l&HM-BkW8;s($5`E9=>(?nEMv*w$p+8Y=E-1)"
    b"oz4bs#l%fM3|I|yR&d)Uz+aENj!`qM(+vJMyv!|`w(cPn1cCc|D}G5taB|Rfzkv21;0w&sG`A1v{RxTLh_epw>Q18_BBC`9Q=ebd"
    b"4;)PXc^I8-qp)^2pZd~PUxBN-ijrp`+Rop)N$^<&`=i@fikcx&=fQd(ORc2i8ZLd!H}@<!R34-}rwJPCL!L~2Ypq55zNZoznXao("
    b"Fjph3WkcQhaBbsBP5sSfHgke*1220YPPr<?*-=;W2QYBKh`<@3I<le}15}BrdjiIS(Y(oM;Taa>w`E}q0J_W|ZLqb_Pw5$oQ&?#S"
    b"=kndLtvGVqr8%;EY4jCKi2ENM<D<cpomoOhpaw(-Zcsl;c^=<cU;#;nO!dJ0UXo-hc1q0T#m>ka0j7j|AO=`=uIZQ(Zeq<N#kUoC"
    b"twpF8i#e^oEg!DkWA<kR4kWOLNedV~G`|NfypQaKYCxN$yw8P_DXbJ$P`K7Qn{qlYXUC3nmR3}L$GTO%adI5PRO!8aO^Eb4o!Xgq"
    b"OXgKml1^yl9FoU_Q;SyPA3gklZX=H;l94V!Hz7Laa)~<7fCs{E>$-+#O$|Ew`eUinlhN9yeWC?<KQgzy*g*pU+-I8wHg`aDa02kW"
    b"qYhKT$tv}U<D7w_mQLNTTP`gB2s`XK9(cqX5rI_1T!^U<@R<f--!u}aC?pzP$8kft9yOb{gm;f8v*JZ~eM4Jt4Bc2QdeT8?m(X)n"
    b"_E#z+FbogH1^vA{Eg9`4F)>pS)7fkwkFC)QhOE`axYidsKPnc78Mjg>On_9;PG8y3HQ}*uM*v#?xy)V(`LPd*9Y&hTGzFGu3S~BK"
    b"jTJK7V`hN+M-ddYJ__5LOZBm1Q^J@b$FR>|wz{EqDDG6AIm^SHz1->SSJgV0d@B&48ERz2ZkpiW;gLu6Vf(QJk3lHy-DB-2P6vzH"
    b"xM%xqjO`uUGzNL#aFX;Mf03biQ!NYB9bQ+@BM}{1d<X-fjx-P;xk_7YQZO0_IhkidjuA->P|<ESelhsY`>Fo64yu~_;_1|+SsK}j"
    b"52%KQOPq)v=E@LXp5sG+LBR)xrppN@{O?Kl(byq&T8OaLPMw^gEGHD7;mc(QcwCy%e>sxyA5~0?@;SVQD!Lh^mz%#cpwKyT&tRjE"
    b"%8-89saovRB}y-k`(aJA-1|DkRvagA1D<lF(ty#kQVjO+t)X-%9<&~J1nVvDZmaGV^vh4kOsPulKpPsolC7<g*(#g0zYQ9FZ)OpI"
    b"T<FVL`vE%6zKGWkVXs39wnUBXKB*_o$3cg*AT1H*1%5_X83&P%6BeP8b!x(Hvn)V}N$9~ox^EDGv~~NAHigji@*OmPz65=InzITU"
    b"IYJQ2BkA;2BJg)j1r%PqJ8p)wKal!xh+%3sCUG&bQ#&Ddv@vuj(@NF@;=70cSS=Czz7j~^^Da2J85gur_mo3TTQN*FYp3-m<;kFG"
    b"+v}B!b-n`)V4%+b@iM^fsmDT-;bFKuV20*UR}X&Wpcv8ogO=buH6@-s9Mf?1L35^$)NTT1C@mN^+{E(>(quKnZC8wGHnH&DbDG$b"
    b"WTCD)Y99~Z(@3<+hc@ArbjoIMVD?XD=TMJ~p1K-H2n;Md$>V+Qk3~fH0ctWW!$MorTF~k!``O7N7Yt${A#Y|+!J!ua$`|E5uy8VX"
    b"vF#bc8bQ?1kCI{2oN@0vRYHgu6jbccXjWI9WD%ztt_2C2X{fR=mYTp(=Y^7p*AH*X(D>d>cQy5K6#J9;9@jb9A2RqMw#rs%AAImq"
    b"{yEr%BRFX?-IQ+Ys61<O!y~<U>^jYpt0rv`lu@j3^1_B_>Sv|))2cLAolD{*1M!(RTVo?Gn=_H9GtwTKC%@lfWw@kg{iNMqPJlYE"
    b"U)MdRlc{f%bls&#)7Z-6{)8>8O1ulu7XEmx*1Vt0paedP9`BIy!6ZL5><`}0S2~W5tW%dYsnjeoe1qGtfjPoAdj_W<F|_WhUh4uR"
    b"Ng09Wkh0jGc{hvpdj3pvp-;Qg3;z{~liLZWsXxtui^{+B%5X!VDc?8VfQ0{8b85X!8i7Fs@1ts&%C*u@(y11Ioh^zMM>Gec&Vd-n"
    b"%=%MnX31DAS}2$4zdF*dBC;UAqG<mrQ-n_|7toPEC9xiD4iCmZ1<jX7*A=P+V?P&Fx2gbJWQ|VwZq)ce;md+D!Oh&Z@e%K3^37t#"
    b"F{YkR0=>^Nypi~v;-C!9TL*$t=@t9r0QXY^v{@1ph;v$g?Y%R;x+2L?yAvY{+ZkJxs}or)^39Tq9Q<=66`*OIL8$xFpPUC2O9{j0"
    b"HplI7-QC{i<*^)8dhOAA03p6kWTqCnJ`ovL?+j$A6<r4B#xDiX6q<B&Pz^qnD^KB3KZ8`I*WH+c!AX<oY}Q75lyY5G*uFO-D|%6P"
    b"@diCQt-MuMy7wmPJ*=w?RQhN$WWio11$8aeDOhhWOXbNBXM-96<%-W6DHW|R;0RZ!G4t3}qGqoKxF_7yyQyrK)fblBssQ%Q>e-f6"
    b"2k>(MI%NiU0~%=qP#jhTU9TRmZ#Rv)`WAU{YU+(pmM`$=rL9kN8gk68-JfRf_?!<}!u%gk(zmS&pN4}g3VYB2;4d7M-v!5ji!Qk3"
    b"^6KVtw+bunJr{5<B`ab>3^6LS!miZs(VX6k2o-B$_RoVKJq@MM;v71K0jmVR*K;&*+FGvbd^4-o#^HCNn4RMH9ZwmyDp{ynuRC>*"
    b"Xx%+>FM&y~(nE$V{02e4`w!)524s_wW7{r!Df7CrO`*-jCy;{$t1<Tw_~042>v~qb7mDR4Jdc_u3N!VhzZnqt0rYYG>Ch@-WPCa9"
    b"x0U#%FJoBG-~Qprv<I2W1S%2Bn-gV>s!l=YVzqfst_X3oGdEEq{#M__ceg>M{k_A-+#8I)xP5^s4@Tt<qG%zBoQDG9uFOmWK>zr$"
    b"<t$Ewgt7KV%6d6r1r{Uje7#P-b23<KhmMpo<?_?&x<nx%l6=+k)mIr{i!)!%N?ie94MLx~x?0sAAWN)-n15h!2|S&BxOv{e39buG"
    b"${v}?dE0OAIK-4jV7pbVi0tpufjuF;lKjjP)*K0W)7jGT34uJ=rdycmOIt_A`y`*;wUjb<hRwCTAK)#mC*Tu=ey?KRJ3|cx5hblg"
    b"S;DQ*)FRh9u*pWy)D3Ndt{^T)ztXn)-S_Dd6ovuQxGuu$qmAaG_@`I4%i=;^>j~A3B$*as-g5vaNo@Y;j2W1VmI0UxES%yjHFQw{"
    b"gH1o2086o}YSyem&F+d;x|{hnqLMA}j^5AwEtt24=QUAJ`I*eRzginwd{1W3aaNu`+k3H)v_h8RA(Sy9qG8z$_@j@F(;->{yIjTs"
    b"W;_>GWX$kNTHl?+TS>HOQek6S>sIUK!TXc4j~D`k{G)FzDhICL$?v}y#Z4pLkMPppwok{2=V*j~;TK(KB@&xB=dMPr+C9O1%PbR1"
    b"P~{*<jRW5pT>Tbr$?|!M<Z3fm7}}EnO=?tKts9^p3RM07J$<g=G#N^+ydd)%;0IQGjM4=rFm<}o`3(?#6%UOh`M#Hhs9c0i>?U^K"
    b"A<<LB_qHVZNd`?;i21C2#BkpFD!&zfxj7a1iulTHTA8-k$1|BeQ<Kw0QORN0_@26OhKm<T65@_4VgW`@o4hYK5p#{1WIdouuTngG"
    b"!cotj+tOcQ;A26z{@ak^;|!28g$u<v%-P*j`;i|~!X?n{v!!isC8b0!uL6l;4+k@+eLQ6F^CQ>Sh&;Hea`Qe$C)HN%=3-gY^I}U%"
    b"SM3!W@Fo)De(q45L{_SG$fMV)vGZLBXN1o_>}&!4J&^32-vx-Ggca@X9yNrmypV^4JqTJ25d0NY{N;<IGL5q*N`-mlHBphq*3nR^"
    b"GAbHY9amI6n{pnZJSuMWlPJF^+MlOowUQ!q-@2pt$w%KcLBakonU$D9vF^3}(V+!symNOO?n!Y<MHu1iGPTJI2_njs$XmP6L3{1+"
    b"X@<R%+Vy`52sN({E$hecqC^hO^<)h0*b>X<xK5%rtWW#otpieLJlUmt-RgHsR=llYtYMThFaGr*yIXS^Vl7rG%7NLSKouu0fd&~h"
    b"G4GG;n@%%cR<QHHYx>d^XWkz(n<*iOGh{PDfNqceogXG=&Xa_Cdkg_UI%a^E2-M?vylcXD^-x3iF7-aQ^;FKdArzfZD&?=i;$glt"
    b"3lO=|!11pWbLK5-{%JRy3yR9y+5lc@U^cdV6#ykpPU#FLXzNx^;v(YkF{H!mokQcO2e$uVzvrRtUuZ{`4>98vRLjHjd(iBUuFQT8"
    b"FNo}t>p~;LFTBKle1r*#icS^x2H#YOOd@EjF3Yoga5)@PR}EICsV+~!UzQCwD_boL9`3X2JA-;BE!}iL%amF5B<pm;1Hzw8?@9oi"
    b"1I#xQjTHKDo&D)4K%HO4#-%jsNcq&htbOM^v{1kMT<3HGroEH3k-z{r)7)y*YvQ_OAHN9no@8ZmP7sufQBDUHwumTv(I<Q9>TXJw"
    b"s2#8kJP4adNT7`nJ;{9VbV_U6<s+fa0BU@v>u{7sEh%1lx3QCoBhZO?RqLZ%#6e~8N-CAx2i!Hl<)L8YGQpjVtIe}N(!c%lTP34`"
    b"zwQd(7#gXD#AfRIr&a-^g?V0}zqM<&9Ea+!H{lH;tU%azr%zd1CXNaDYdX;mAneGpF~hC4SEMs9KPLQcu)+d)kf;N7Cw9@UEt)j+"
    b"Ts{uS)eEM;^WIp|%`5S!uWtx%UTT_*M7#Da%el?Ij$?6tI|?gtN{nn-a}}Gd5x*qW{b)G7GkH~{ENO@oyn<JEviS>iCM=C;ZL6GY"
    b"O?oEzO2y6jGSZw-<@fKj2J61V&PemeRI*@VpsU#`XLw1#GN+EIH|{SM5}+uv@#RUzmw{vjrO-Co=cK2ji0yaRpwedm6-3VSX^R%l"
    b"67dU_!Dn${MeMv*>D1Ozm)9g<Y8F5H2%u;tcB!Tei<deO7vI1I;Avkmn?yU06HX<#*iDn&+qB|V$OP44)Xc{Xd9J6G2FFc{Ph0DU"
    b"Cw6}E6DJ=@vpQbV;ZZ^sq?m}UkDW16B-kTNzABhL&8JZCg{(r*R}v5tOS>%ibrX<3bKk(aFy?+%gYnrO&KTke|5Di+LP|OPI5gZn"
    b"Z?u%R_faVv-y#u9%XliRKM(r_IUpm3Wj-@b+q9Tf4-Sb(FHiZLcjpkgHkk;^$`spV=iU!V$`ps(%I)ErttA(qARU~t07L)kf#+d+"
    b"1R@@5`dHIygyoBL8owxda%9A|UIHicvV>klDouU!`%W0RH9JzRcQpvl%D0y$w>z;6D2tiBgGtA1c*qr82cnEOiDBLU#`9`zd5C7Z"
    b"#S{0`7?R-2Ufj%r?r1}EH)&N?-ENF8dCr>@_`kL0yQ!2`_DjtnLDhsX3pN!GN6S6svbCjqW|luT9`5wR@F~+;ozXFls@YN6fSuao"
    b"x_9Fp>ZsCml)jN<T5e}bmh-!Qyw3Rwpaxtn7E-}a!!pdni?68Kt3?6sUmF9=E{vRg=_E-b8b2qzV&Z|YNEOl*Bx{YhU7IggaCDX>"
    b"o;WAeOYI|?xw^s-Rd!=>E#Z0RsHpZAD2SA!TyIsgc!VATk8DBqy2XPt^uPvzHm4*KAd#kg>@s`ouW}veAHPeCe%n5%+dnGbw#l8b"
    b"CCZGTbM)W-{8Z;}SamvUb~Yl=%XP4R!1wGP;%brsn)XWm)KkY9*OOP6_fG!^$J=vMq>SVO&M<UnKZAs6WZ4-q>Nm6h?6PO$hRXL|"
    b"d6!nB*B@}Q#?32C1K{h{tKs8IJE5?SkB;??70^cq`6qDBNaHwpw+2bZ9JEmLx&r!MX^sDO2_^L$k>ii>L_zhLE(bkKy524rK6Y%P"
    b"MFMD=HnreK+uZDio8)`9VDw9^o;m~-wS1db&{WKZo){Q2QEtpCh8ooSYp?sNOJ(s}4PHj3nwPyz^^x#jPG7dgj!1g8c*zXa4mZ=n"
    b"R_%sl292DJ{z8B;G*-I1R>$SPjig=(_N^RWa^R+0)ni5tvC4u>RCtdS5=p~Zmyyg=`0#~X203$l|I~dYzXcZ{p%nEWPVfX{xjf<{"
    b"8c?;UDcLW>YCPbol0-<AItllqiT?0<uMUFx#Rg2`H8F}eMkwO%(xN|B{v0^mAs4)kbvIj7X%390G_2MX=?$6{4qk9O-QJcY8=#31"
    b"?{q68fUKZCFd^BJ-bJY8KuSm-bb5sTTqFvWNujB*pcy<ZaOczbnQ%MM;dzb|j>s1xX$6b(ku!S6@w%<MAq0}T`Lj|?WRQa+&0)m^"
    b"v)NK)D_9F5S|?$Vimed(nd`Jt8IcXkxdDhLHaY|J#iRD{aleVNJkiX6O)CK4o4N{``Ch;@Y4ym}f!}Objcqoy<N@dzBrE)qbc-bW"
    b"V?0w;h6_IV(S+4lG;V#hJ%}rpq&GGz!F$e{G{5@s44@Alt3KR5h^K}IvQ=8%u;L}aop$UGH#=OYjxt{nV?HBEm;BLznv6HE+d@QG"
    b"gT8E_BUL@tKz%lU6{l}dl^>}<U$4Jx^K&CUCN8Z7rcn(P5A7i=ab}#=X3@~>CG|<}4Ly79$TU&k+iIq}gKBa_2QjXVTJ~<05%cRo"
    b"6>@4&YXr#c`yuw<b2~5?rLC}FB*a>}a#V#lWvG)tSWyY*@ndUU!EeHTd8QF~PR-KS)N_q4I<gAM-2u+pTQq8=F!5jM50!>Cf_#n8"
    b"gV%EAllx3dQGVov8WwT5d&sif*POrtr`c56G89dqxlqHo1eAx+!M5A!R@(rEQDA_<iu=S>9%<*I*Vo!<*D6O`0V(&$Z{t*`D#{i!"
    b"ng2!^@+AoON8Xy@&laN;lq_(&QKV5`T&%C>_(<-qraj?aml6yUixe93+=-bP8LcMzGRtyQ33Z-bV{n$4q79ItDP3G)ZzSxoiG|3i"
    b"b@-AZ^p!`M@?;7*3?g{<frC$PqepHUX5!O+YbgR$2g3O{1)a@rE?<t~RO)79kc5dy;e?BY*=0zjoJQ&EwC5h6!V0s4Zu*y*cLMCa"
    b"l=MHK<|)u+BI14}Xw2d%!V!SE4ij@l>+4TbbKEv=F2wKTK4>=Pln`^rTnqn#f_Zf7YDyhP2-1O7b*i8m2kdMkH2c5J(=~#9f}W#n"
    b"qsp1EbQ&l^^nOt9StaCVW3z=c?FwypA<33so`V+cr&<~PoX~1%qqo-1g;q3#nW9X|;pr7@kw>1wQ0-hDRl0zVd>QZhB{P9pruJ3T"
    b"+-HP&(%WuHZ}m?=OgaGq-N9Z2;PadeutE}-+Of$x6hPp37IopgO*ELO#uMdvsOxpfYbV@y3Nvez`+Ycz9}5}}Gqg4O<T|~A_6nME"
    b"qk~wzW@VxrH26IZHZ;q%X$$Q#(;hdn?}WqR6_q}D;c^y;pMGoFdjy%1fXG<5*je79AQJh+P(CtSW;Vd3+WEoRA2(3U?U^{ZyOp)%"
    b"6)>k@!N!YU7zwUpDSy={3;G1G>LP*FVLjVA6Z0<(r!|Qe&n#zCpQz#uv#W9tC!0j01_BK=50f(?^LE!rGq@@w#>4}Buf^tk3xC4?"
    b"s1)nv%L(aWdTH~!8DV)oAb|B{l%BFg0yfuwHrwz@A1KbBeWQh_If{=~A$8+`*-6I^ZjT0@U<QU{?UF*bqW|Vq%O{Dimh8KqS9v>f"
    b"t!0C!-f1EiWmaSztf$TTWlu9#)q{->=UN*{puL%w9H;$@b6n6%Iht*QHF;@<v+bxdh{hjVpWVj{EiXjZ4?YF_?F(EWjVYhW6a@VY"
    b"#0$_aT<UAJYZItQ^{R`ir04K~E-h76M`YeJC!Mnh*|Nykj?2kkFcMyX(n@j~rY=nPnY!lv$D<iBpd6P2F7Ox$YDWgG`2I71>WnSz"
    b"v6hC^PVW<IGU6Q7_`#Gx6DwOnAZ$4vBoGC2AoIzLQP(&IeyvUgOMpsh>^<DH`@H+Cu=4zPslTj><cN<TT|@W!x6T4M=~Q%Ccb8K5"
    b"W|y9X;t{RT$80ALAxT^7Kcp7R-M?dD*K~05EG_OF$?FkKK2>;$#FUt1d$`Qr6mjG}cDm{x@wen-vCP2Qtq6eLqkdO)ST}hHh2QW1"
    b"`5BGK`4n_1<;*v)38|43OJH-P1}lEPpYQW$gBqO=n*WQ(W~C`9UZUF}DV;vdocu`@+T3)k<#I7rGxRlXUsdLnF^Y1@b3Wi3!M&Lk"
    b"54DGM=jqe_bwp3h^8z>QCN%fmQ!5FpT51qFizNnz+Y)#-Com`6sX7)8OJwsdoWtI6N^`zcme2CnfT{Q`hLZ@w=?Hr$9_}hQ8=UJs"
    b"k6+U*a!x1!9Y2MUiaixLIy?@IK>lUE3GMzQyoR|f9tK8)(2Uyg-4sPXX98s2=c?#IW@*6E0D1D~!xF;-bi9$juWyqYB1Q4^?=wh2"
    b"6g(gKDCKb3w4)fHQx;*?RzOV}e1<hgITPe~CPd^gjS*$(=pWE?lA(>LW~?~_(?Zb?73y{E_;Z1X0>)NZ_**$ufLFKUjg=3P$XoMa"
    b"%YnT^>C`O!ZsY$<cyjCY;mATCm;D?fY>w%#p86DdWU}JaP`1r*BT1p2T7{DQY@^HhzZ)7Uc@ZzTq4onGcB3HLK<8RISl>ZyWECq{"
    b"i^p^MDeD+d7(HLE7X|(;8Q|I#G_gF12zBKM&IJhbQH)tFVQ!3B#FB>=24VwyK@NGKI0G7Qjs6*XaylH_dKv6{@)`?1zBBf7t(QA$"
    b"BMAD{D($aSN#%v6fIM|a6O5?u^Q#DYhe*l3j6tKgIze*Ih;N*k^<e88RAJ1H&ZfytwthqdhZ=I6GA+KO$BX*@hHU?<^35exfZ&#s"
    b"fHig(S~X@jU)ATy?Kxj*5cGTN|0M`e4r7}KTnCc0*FZ3TyN<zk!(y=G#vNO&4tLT4C5*!e=~wI=qtKhlngC=}L&1zlry>THiB2eI"
    b"8sEEJLRD>Zo0UoTSU*_3FA^cE>k6-k5$J+JJRp7ROJ=}Bsngp#c^#Ai^N$(Jt{OMUTIoF}@`Ci3hwIj3QdQ;V&RH{u1;zvhOEtyf"
    b"Hf?<Bpzkf08o~#S-y?zl3Dw{o_p6?}+9aB$nDNNC>o2rG?qViR>c9X#og9VS@G3O>x#O>W`l;#M)IP`ICBoe<mHXm4n`H=m8Vg{j"
    b"oqC6H=q)Mt`K^Agd=7j_?^7qaZQ{jZyXSLL((07W83Va8D6?^c^P%t4647Mfu>a!=K^eFu>{7%Wi{XmMzx`P+g|LNvtJ@*5suhR="
    b"*lCqR0S95*(z>iN8yCh8tf7e!I4OF@e4>h^H!bNeE^0gpkq|uu(s~2703i&xOS^B{ZRo{w+UMUlU=qNjB~y}{j;|Jw;nJ{tdj~B9"
    b"am!%p?pD8jIh85lu-WPP9DME7Td|9E-_1sg`twQi?msB8^Z3p4tESnIB*sm~><~At^2kFL44=E^xio1j9<}l%HTFN!1WY#ZLMe14"
    b"QFQb%o}nE<6MbDrd`sX7nKS%Xu(UZ_^g7t8$p##fA75Orz7v+Aa!uNJU8ECSCLt|meR~R=Qkl_(K#^&(CK4Mlu36_2=w2S&?_d}%"
    b"Yiv0ig;e%Qf4Ss(wuVSR3rJnL=4dE`t0oJCmwlg-m>^h|7+I(FXIl_@O&982h=+Fw0eGFu;w2_KT7iYGl~Bu$_6B~pD_aligT+0Q"
    b"9$di8PJcl~I@YloHp-;!c*jG^UtVyE)JK&af&;UxUJz|wv$|mY5^11P?V>Wi|KJPf+4gySD|6M1+DIlh?TiO}5X`3$m)Cc4Q0&oN"
    b"qx-#J;!7fMLit?V{PhDmgU2AV)(#<rza04In|3(Q1CBpESCe4v#XcT$a+sG|bIdK(3yH8p+k!LA88%t75N*Q?&`bK^joz~4H4uGi"
    b"ut9e8G!Z!wFe1F@TVy&_<(;K)p9h=Teg1vP{314_Kh|}E0IXzgLYEk*n*rC~W$`BGm^!jq$$>1F*(p2RW%VuK)mwJxPlPD*-w!|V"
    b"BH>f=(*uZyuO&w|s?nT?952XrN<Cp}yC<V=x@3UGmSahzz%hOENCNBH;g&gO0{W4ZawwPYsQ9{cf52#X41xB4u>$fYfF)*ouORP>"
    b"4j>LL_V;lRcgz2?8S^M=G_AK>ZZ`4u2)a+b#h?fiHoAz)<NqSbP$vR6k238=P;t-hsz%NjJ+(`&y6-e(s95oJs`dr612CyQu~)#)"
    b"Nowj#OVFoEuZA*Pj%J0fAe{4o78o@srr@s;@~`vImkNB-Ap6pvo<TQgX2mKzWQj-}t5-_AUK1Aa?8EmNc1joGQjCkI2Jw)$O+Y(S"
    b"#cO?-vrPXz9Caz3t;G0Kyv_s^85Zh}bQC9h9d6ag28cY-mkJ!BFZDjav5sK?efGZ+3jNOoXhqBmaa9J#Hd~EZNm?Bf7$1HD_%+vJ"
    b"=7agMyvRo8L94mw7Iog7+3sr#YJ85oL07^C-B2Dc$F^&y{$Os+nM$~l=7~W{nJ=Mjm;{ghoCuO2BfKJ|iTX95IiOZVtx^!k1clUS"
    b"DhTQTJL&=q<(Nr4yF~K=WC5A{Erof%A4uc$^4(zC1+OYdP)NL@DF2y09K2I()>@T8E>N=F=U;J+q>2hQO(SG2{k6xmJAo`2a_1^F"
    b"98A(Rd|JP?No%$ABi=a2KS;6SHn$gDfXIOEkHEWPl4l*0VUn7p(}q2msCHb23oqQy+nfs#*muvEtOVg({F_$IKscVggSd2j7!e%H"
    b"=l$l&iO_tjdD$7U;W->f*pgtP?u`_h*531RsCq`li<_CPYi-qy5|ES!MAuJc405Df(g#m6>4SbUttiCHy@jIz;5GG9tbrrFehXnh"
    b"*3f+v#$vN8;dN2#QTvk5d2GAMyZjjbn0_1Quq5*aTL%_HYH9L7T1VXpRWA9Oj<HL@a^zLI(Snmj{h&~!R3vGGeAq|))zfWGsAtei"
    b"@)8_f3)k9}tbcOweyp|Y5VGe5q~!7&iu`I`{lD311h12jJW|J;GoM0PDt*8S$hMYPyh5^*Fz_(|j3wC2(PD?zHes6Gm#EQ7_8qNN"
    b"6|g(++L|VR02LU)$mBiWo0$G&HyMpq)E4sO4nm5b9>mW(9pA19pAxX5LKEwD66D(b4kM`*%2UUey)0T6sGIqNBY}U{I1siI1RUZ~"
    b"uNEUs)SLPg9na&DtybAM(~x#dj7||x5-`2*c23ysIfTXuT;VM`J0bK(yzLV(m&NPH<0PHX1Dog|7OvBnZBE)#%+WUwoc1y8jKh<D"
    b"o1*9$v8IT-d9p}My-RBD$ZKBZn*|!po-U0Q&1^Z0=LW@Bf9EL{KDP0BGd=VlS6VlAbdeaN;{5t1PzjerXZV_3CLJQPQ@Sf6X|hv%"
    b"Nd0oB&vsLg2;c}gN(V-Br=(LRNwZeuhN`UDX^2dHSy0F4%N~B21By{QQddFvxE`XNgjAwEEmEa-47ZbV&2SJ-=|hA5D8MuB`X1VW"
    b"$fZO3f)xInpZ}rhJVU;q!SsDFKr-SKZ@f<E|3axgRI27~^?sQXDfP<S0yy_J_Khip)p^z?B-BL3O#DknOh0#@Q%s);JriCU6(Cpf"
    b"HU2R%I-WU$z0YUQmGLgbo?ZquU_x4ptsx=&$um7n4m}8rw8NC(&)`4*vZ{#J|8Q%}PF@7tFb-*?C~APvHBsUDsrTnO70<bKluP{o"
    b"Mop_UiXrLN^&Fa@{h}3BFzItTpL6OJ3L@Yc2hYE8_1mUWoekyPJ70;9=;~+}ES}9w0aC#nH|IMcnx+2rvr#?bub4{J(0Y>RT;#xE"
    b"_{?lFoh=u#U*ZcU@#`kdXP+-NQ?>Y}kS4B7wDeEG(`If6vGrj-+?2JNGQz+iTS4yM37|^?C&3yf4n)u49Tot<^FRI~gOq3hpx=4I"
    b"I5~~SC<2E3Q*zLo3aj7}RnqXxbNidJkL}I82@7p`q#xmwaiE%|=_g%|6yBQQyub{V=TS?LSs3Nj%iHI<%g<M<!}KKst_iGZk{x61"
    b"DJ3@$HG?M&k;K2?Veip+QJAjZ2x7(+2--1)H@#R`Sk<OLpo5f?@RRzotvnh)k4>zSCp&Jgx^JZn*d>_0`#aNXB?b(25pe8g!OHeE"
    b"YKpgU_$oXooC==bh$-k;)yc5@_MC`W8=;irXYM3$M7EY(2u_zKx~mEr6c_(V6(ymY_Nor?e0yO%%ocw%a2Of$+cTui4G=Lh?#q$t"
    b"&`|tIiTwN86r18v*`IgG$Uw@76{#5P!l>k@a2Llj6G1)?4BNU=NXw`Nk{#?lt_dui{OVUITZ3qGq{nIkCppLRYeCxZZ9DzKX;O`%"
    b"G&qq5@mz5uxnpB^^Rk)&qa)Clm1m05o~wggF}N495*;_BQ$`%~giKN(Z{^GA{{^lGrdIIXt}Sx1?o{z_J9m&Ic+L<Zo3mF>gNNG#"
    b"-$F8~rDB6>fV?URS+&DR0auoc9uCn3EsYfVov%mM4pW2`aU{RV&Gi0HNLYnl^0m=&N|bY+McS!HnCLk)8-OhtB8vpDIkQ<_iJScJ"
    b"y#*~z0O<_$519dmS8s}1ha!AR^XPSDf<dyt&)h0#-9YR1DczERRo>LacHG{EZZylVFGhTadr0&bD35fISmKtsdz`!n2ugJJ4P~NC"
    b"o*F>DGz2rnCEHDC{L$x&q#NRx(5Q+b4zkF@5XJa!P5%Np6J-+|BRPwYwvMMh8J_v#zos;3wg4_Mjy7JY9WfykzDi|KN0nqfpjHu{"
    b"(6eAZO9+3u;oqDC@5{F>vu`$lJX=p3n&b4c;}@sw6`c;03SDSOMtw&E>g_eQon#_=1Gz4#B(R2ooJhUobid{CF>%a(3}vACA-!aM"
    b"CP92dBg0%Z(e%E%gK4{W)*e?i_(|V2W%EvOa(78~fWuor);7O?D(Xd;|EsvpCD{8~Hu+MVLh<9e<f-f-32hKEHJ0?3NF$DDcw*)D"
    b"$B=Oaxg@G*-a`-ibKEdx$0s=Uys~n(byH#4T3k^MDJ3<(c4p_3?>Rp^Rr<3(zXdo`>1mHLyuzHBVG*X_&pd*sFlo7<j;b;IL|Fn9"
    b"=pTyY$+sM0s%_?=BJ@xV^xWSvO`7k`$fZQC_0*ZvREbH>Ud7PSg-575k-{pB=k-Ejsww-3SCIc0e#5mQtMGK9l|HgLr)~_~yy^s2"
    b"M&HwVeEIQWaP<4hdE?qLz(=IW-HQZDzHJ6>?LIKRFm=9#7%Z$Af=G`de_O{6LA7hFrnN_~2rD<%^UI%s1jVK>v+ECPKg(7lk&_V%"
    b"j_d+n1d0v-mVX_p<b3|X?^H`5wb&Z_5_e(Z$ACj{zXOQMb2!`v{@!VF7WtT%YK8p@1+gyc9BzHRz4~-W)Ao`3xJ@+OmM{FXK&v`V"
    b"$aPX=6x1Wax#q(MJl7|GYq*tgNLmAK7|Rwfe0mY(2K5^>R_=e=pzX-<nroUhXgPXsqJ0`&lteE$u#cSWr}LOf^T>{7yCu}HEa6;w"
    b"3{lF!&Ua62H>M30KpALZE0%~-qpaVHkgjfW;pf=bzE|i~dOPX>6W+cFeEqWFy0Y=p{T@E(E6@e***l&?tL6Hw!M$f!02Z6BAoHE6"
    b"+;h)gWsB+0)8@C1*?{pF45dPdO4w%NiSnt>+;qqEiPf&Xnnd|!t<&(K$J<iPp(36X<ha_FP6)|WEZSTcVi#EY?c<F{E^L2~4V01l"
    b"$JSGv)}6M^)5P>w8~4P5Pf*JX9l3=>sb0LsD`^4G&?k8~C8ucXJd;B4@K}G8|CY#>m?1bA(@VZU0X&(X$LQPcd!LXCw%CRAYc=}e"
    b"iUBFIdF@7FjQ-Jf!`<8vksKQ3eKle9Dy+A`p`lK<suL`&(&IBN^?+G;2t<)>!8*fZz~dSs&p87h-b7~M4~z?WVTyHzgl`Y_9~3xT"
    b"1&Wm$A6Iz5_=OcY%7DCulqJ((I?Y!!{aW($@Zm8>otyb=0|t&mS$yRTgb}}XA}Xu+zA2$s>zL*<-sr=KV`$r7c0c?Ma;$BQH4onY"
    b"ELZ#NVd5*p77O?&RLG8i<k})Gvs2sw0%)UQz23dvE4dmO{{_0Eugm-uP_~?LOj`187j%TGCI}~JJ1i0Q0k<PKndEbfliF7RLv_}q"
    b"GN_&}7;&lFl;QwSA1Lb{pp{88I~}$WVRarh!Q2669UTV{waZ>gM#|Go-+1t?UvZ(i)sVP|%ad5?Y&+ji6@LgG0Hk%Dm6+NxMC;Yi"
    b"m)tE6aJe!#bFaeLz_nDAVXR~ui(bfIa3@FOxd_^iP>_BWRdbY?it8^VoGE;`>@gsVTZ%`@@cd%BcCBvtf_K1Ke9LOK0WYgjPhvGH"
    b"Dg6}B0#dg&=vArYXE4FY>5Q7jdVxe&bSILQ<OOLPIZLnNp&?%es%TCAllOKBu_vK&(*gc;Hm!@IK-6(ChVr-aio3|XgM&g_P77a)"
    b"Fp2b8iQb!tvQ8gvtIm4Vk52U$rSbj;qpbTx<l+cY7W7li66$)_P45^s*LW&qV&vU>SATD{Ildmp#mQ&qDvrW+(q8Ca3sOl%Vw-p?"
    b"Q3dO*6u5x1FbQs8gPY<`yMbriJ)CX&5GceMpSa=bK?9xq)1p}Ts!g>-D+LP~`5<_!P>tlbq#oK?I-jv{C@PBS>I1p4xLNR!x=}H9"
    b"CNvgijj(#`n^E1un0wbB&W!DgA`^sO-^1$v=ns$fT;exQz>G(mi+@JIgZeX1SeS14xOhG3L!4ZJV*V`DOO)>FyljI)G^H{mACfR4"
    b"2q{xy8v1Je^XVU{rui;XZC#gI;7Cno$`Y7GfSa{FaO+C9<D<)OFymT{kRE4JMI4od%O(=0ls!cQ+v%C`C}q|^3;m~H_=3Xh&}T&%"
    b"k|!lC0^pRME9N$#+mP~zM(<b1P!UPW8z*Vk@Yi{AljJ=$*<$!gI)8kVkMB*dLK=hOe1RvOWo%Z#YiJUzOTV1LO`F3TXPDa`Em8)e"
    b"4AoT@EN;D#V?3RN8T^DkYt_RPRL7x4po<(yX8y%st<{-r(rREFnyy7vLQwxY!qW@>bOLwB3V>=~y<Qr!dRHW?foUWY3@g<k6rX3T"
    b"j$TT0*Z3HuDX3^mZBj-GlS#!a&)V1OrCP03EBE>(gTvQHjMO&aAcvHnb9+&lzV3tzwK-MB4megYkK(n9%aPfb`PR3#>!UYHzq;L%"
    b"9ax7mr?j)+p>@hQawzfCPv>S{V}IMz*66K#BC_n0&-$gNR5%pZ4S2!b>Sv!F7V+decgjyIzZG-jsS>{Qmvhv+qyxnbG;)O4ym8=v"
    b"3<vHU6a_=jse7-!N!PiV5yM%fA5;Lt7DPB@F@1_|_;I*um=8h0aD<;sUb+_3<gj4@p>hQ$+;H-$9<qMB#39n$C2bJ>L8j!aSG;rm"
    b"m>vC)U}H|+oWE^wP{GPnw7UG_=Q>Qz7wG^1T-wZc!{M+lP_b~>&fyta-#HMT#qduhEddAp+gvI{YqR$6n3+O$<w6p|e$pxvXwnI^"
    b">F2o9@XEC#76K+kM?S%(_w-cp`Vmx&2m0wKICwft#h32WiHs*c9qmN>6DgFX&B0@vwY%<e-rhermn&NwB{8S{g8=ui`E=>aPHTZa"
    b"Bra)q@$72mA*trQ9=&om+wL<)=FBXNed<VsM7nd|;Yd(^Y^n55gK5apZqu!v(6Z*HOf~!9?zsI@NzL(3NDWGbcPemLlgA!gRQri#"
    b"nO11;6q!}o^+o@Cs^a60q}Ax3Dw-GWs18T)r$T>^FvZ#idU<R_oWNI(qqg%D+L8JFTR%x|TtuPN1kIN1M<EpEl?t5Y?zmMcUW4Qo"
    b"URj3<Pm)T{mu($7b8xA;7-0pvLhfcUd<rnQYfJ~3ohj68NMC%g9pv8a2I4Vff!;OUMH*nsK@$N=g7Q<Nf6_sE0JNtkcP@bulVW~("
    b";RwHAWSY}fSjWMlaf`jJwG#YLJ2JsMoeJS~LCy)&Ak2X<#vpHXjQm?&@`NMa5R!QZ(2<E;f<2TVO|CC>m(L^W_mJ3XZaq#Xq+tlG"
    b"+9O_4(amT=G!bU~wzn>m0m^hEk8bK(+W(z-qI%9tg-8;kk3@mTbD=>S&r1x)W`BU{Bc!0n?OFwBl4H7Te+|LJfz;TyK_XgLJ{Fq3"
    b"l}-k=l40GR*#cWt$K6FTX~wmR)Ku9J9pThKIwf5{@PsI^JyDsS<}&;s;9?l!UaJ|Oio}4XKz+UMxb;d3L9>Qav3s!J!+8|CNx0=a"
    b"yPb%4IV&El%wvHrOYsJ&Ua|;V!+Z~*p&HBVoLzR@oQq=suT_NGD_X`!m@EFCp?cp*v-OFresQBazHAvUYVj6Jyt=wB9F=&2##N;>"
    b"h=Q?6^}d8ik3fLXnkddYA8&1ybxfVz(<w5PCnv}*(0{R^;dI6W^c;8^{+AUMwus!B$A<`B^{ApkK3)Il>mA6WVSyD-c%Jygw`mtx"
    b"REn_$E$=r6H18~!113v8X>>I5x)Z~#Y}hDwzHy1RXxFNfnbHiS2I)#RfbqL-0q>-f;aN3J?i`dweeWYICcf~zYtiDY3NMirVDzor"
    b"?Jby*@bHyZf8cyEcj(0BAE^j1U&t;ZI@>4lzYgP>N@Bq`wu1wz)yQ3179Rg#y1)1b7U({6+ky2A(viQThZXBjEB*tZs@44|A_hq>"
    b"j=Xi`5Bi6jpf7o%GXL1g9y5i&I8<UFLG)OKV+_~L%EomvH%z@PWtmcJ(0e)^1DUzUi5Wp<NH9u-6Pv+dLK$iKNsn-%D-^AJ+L0U`"
    b"M}#T5M(3V}>3*X>n5*EN5U<bV?hT%uWXRzyS)dJ`^1cgQVNXd9ik2B6((M@L9BlrvMIY2$8%#|`LYpZK6%yn54BM&QhJQQ~ZSUJQ"
    b"sB|otKT|xgXJ2;e`PD)txmRntdH+*UyEsg;UR0J2R~0ekdAHhCgV}p_DE87wS3SBccx7ZH={3docx~!?pCHihq0lO~3Uoc##=LO<"
    b"4xYA_Z&wtQz_I#c88wM+Vjlk|FvImE9PyvXc&Z32BXS8YK|X<<e2;x*`z?Jn5%2ekb<P30m7_w5G1^`8AgBT4!&FEpJ{g~~j-HGu"
    b"6*eH%!#bfCt!>f!s(Yf;&Ezw7NaYomLLw<A^}G)#w$8>Y6K9C*{!k*-z_d;IsWs=e^tvHG?&nw1Sc>x)5}!yob&zVf=)@Jtak*&U"
    b"4KI2i)K(K$bRNDb7T<M&tNO|2;5RcZ2TLA>Hj9e*WNf0Cfw(Y;@t+6lfQ^}~N^(<I2(Od)eZ<(&tmF@|qDYf&kywJ@=jbR(7SQKV"
    b"siJIsNYitVxcJ8E?E9cTMZp?VesC=42lPHthRM?Q$^o6hV4e5=Val9~cM|#gbk&Bd@;`UWuxf_rJnqi$EhIm#@E&!M-}QoPE|9PK"
    b"z$jSMXYzSR0&L3blwr(ifw!!IIO`3}p6dq6xSzG9$xTnNm2whR<Bc&*atcRETxoIOnvN-JS`#+)g;H+P$1yeXn2yFO<H>JKjonWI"
    b"SCISJVI9E&j8X|<5=o4u0TY8|z#Sz%i&9fSj2S`|4Z}70tn|Z~&#&9E$y~_B+McqJRsT9{KQ+GY0)Y3=R7L+FO2u*D>B!G@kUL)D"
    b"z66o?sM7_V$(h4;l>yUE{bG84Myh#&F0GD4BXa_YLmKkg61WV*Jx*fyrLS>A$h-c5#0UttIb(69h!=j5ilOdxI8_=9AG^I^XBq>9"
    b"9K@02Y;}3?`9@0Kf`+v?L0kb7keGl9dLAT87?lLC1xusDJ`9-G1~Ol6+c<AM41TPaxiy(1G~ff`8`zfPz(|Bri9mub6FNYY*VQM0"
    b"LuAJ#{gFvWj$fIQqiKC$5Qm<Z)*OlrAdp(?>#iWUlP}xfUy#yz%Qe;Gs)B{Dg768z^m(hl`>fFc2U}Gy!7tTt)I|)~KH23H=l>bW"
    b"7r!;yAxzJ)R3tzJpyf8ex_C?+W<v|S^;3l%xNfy@yJ5p23Gg|t>}idt=CUXX#F@1d43QX$Cz{8?pKhz!Ug0yc*QCs~G2UDv2=x~S"
    b"?BSb&<b&Ox1A?x<S6PEryt$6&j#JPa+a{1_u$(1f4SNh6Kg;vv=JvzN+faT20MI-6c5?>MIRZJg0zRn~Qd!NABo-<Xi9;Zc8a9<6"
    b"nV8g7;|-x--k@*lkBn5JM!@lW4)_AEtT`BBlOf-FghyHB(^`@x3>^q4eDAqIsWN}P++wKm|0YZvZyb%1sBgFMijGUTJTtJZcVUcC"
    b"gAh2-S&^pq`HPJoDcf}BZe%LlV!@|5w2mulkZ%vZH{mKjYDGEiO1(p+hu{vd52z&oQnC3z5_2Kxf;_Y{_pYoCI>vM`=tGyRD0=I6"
    b"eg_4iA9ENU;&I-L?gWn9Y?|8(`5Apj{Uma&U(YEIK37(GsR#4nqmU>Ob2FoeR&{v7;4f&DPEIo&i1ApGMdxEIsR^S6Iy-R4sO_cA"
    b"57SO}TMYV#@^M?Vw9Aa%>@CTltQaxERsq+X;R(PO4j}Ymq1MAjKJ*1^QVX-j;bK52BJomnSt9ywB2sXDFIZsnkgylnd$vy-E?Gtj"
    b"I^D~wkV$qIvS1JBnOio(X=NqhVZgl&HC5FxsGFZ#+?Va=9Yo3szg4l7qpVCE>0jW|c``XEhAHu8NY(+38=d-n!S+Cb7aAvFmd4=A"
    b"=H0ymPTLbWUolrhY|!ecj}cV_Q-g%CC<e*E;$Vk_zQjnaO9?mE#P~olw}lSx&ug#)9QyJj$I)49CgJ}m(pn^2aIgm?PLe^**{nP<"
    b"2Y_kq#%7gp_rw{)46X}|#O2?A)cF9!$ezB>=zagtKW=CPYCW>o14rv=fw`Z5hbPM>WOVf<Jtx#GYI}CTB#vesvrV?lb`i|nlA(sQ"
    b"ttNl$#iN-Ep@zG=E?2x9eRnxEr+&_cr{jrTo04mif+#sM@8E$LX7Wum6Pk!=*jR4Bz*kgIK}|QnWUzFz@&Dg)d<73KU|gWKhH;Sd"
    b"Mug!0E3g)6Q<^hRoQp)8^CoI4iCY2BC#s?cW)ryZBo=f7u~47>YpWbj%S+vbr(L9+T3a7&iWoWXMN0wP0wSI=0;;3C8oaJed934o"
    b"fR-KO3e%~Cd7>V13BCpsf5R&|gPq*PsG9$yP!^Iy$Hx;vO9|?hS}B@<KOT02Vs+@g5H{qOA>*1NpH=b8kRx$zkM9yRCjlK`Ak?AW"
    b"OU1b>Hu|6phC?>)20L7T!HG{*0?0{qQzjQ_U2~&k$1`wN$*{s8B%=OvP-Q`HR8(@e#;@1=M6<htgOorF-i-s7)s4h1&dM;=tN7@S"
    b"0@D0hdT1?)wM@4!mABJQ=9>6Lt75^+;n-^>18uyBCUrZZl#75~^PzKof`z0@NXx`QDBzDv?s=(&N1|ZB=BrMBX`wHHhNm~4xN;@>"
    b"$%D&8@t%_G`?dhUF=Q7o$(Ca|;BoKD1MRXM-|M4B8xc0Fo0?5CTRW`VYuS#sM~5C)VYI?AkXIn(eRmn1_i?fb%j&Ngo=)~a-^MC_"
    b"{*WM?P)9|e{$Nm>vgp1^HjtN)>Wax_ul=&t?JruY9=Eh4hz-Y}<cDzhO7-u}y9Q~f?>W!Vh&`012|H7_JtwyXPah8W|HsQ<MhC8k"
    b"AB{KM)gVX?v=qA72pJtifM&F#Zw!iavaPo>Xj<UgJH`h#{y&<KW3t4Y?o``|>H}WJU+>#1IDQ35{!rHx0A$vR3!;kgY_zN#y;K?^"
    b"tuS;5W%qX6%`t^e*R+#xFYWPGR|rn`&|=GZ4IMGFJm)tv%8_kEYi0T&fgB?8fl2<WFG$>Tc`KV#<=$lF=Z{-x{D*~6^g!SNxqV)f"
    b"GGR-Mot6Sntu1<1=UD^zmDSBFP9NU}^OTL^ki?V2vt!pftVogME90`9qY@lHjBOBTMrKXG8qt?Usi_up$W)H$HLk~5&sc>@;B2!w"
    b"=3Gs{QdY6yK3d`ao8NZe0n=2Me_Dw{@575LD~Pz*M``RiYi}AVLUugu42WgfA|JKFEr$Qg#c$`m;hQ=#*`&U8pi(XI8!wW;pXaRw"
    b"m!!H~J42^_rD=Hv5$#S|_>=MD#dNbkCz{EL0czyjMG+7Y)|2>DZ=LjDlsO4zHU*=FfldO4@HSbG9I9jW>$MX9hm|T>@SD><yc^69"
    b"TZs(eMiL_!SoWksj1rFJX@)Npx!gnVFbWTC#1GRS??If4Lavdl{nW`^8umIRYwS55zbM^l$xW>wGMKC-6zT636M_RI5bbrC0Eh5f"
    b"$y$K<iWYh_HZq9jXGWwAoUGu#z-IuoKA)8t5`%-BHu`uB0U|5^Gtm7zeN0+OX~1Hq^j%JyIFV4a+*WGB)BG+jppFQ+6vxV2NSztG"
    b"xdDX&A6g~wV(mb-9g$vB$nMqBnXCtg(IuD9Wr;z*Aw*G8Eix*0Kow9dV!mO86Gp}R6nx)b0Vt|NxgNdYz{@DH6B%hdkF-6$AbWqv"
    b"VSZt!IrBrIFUjjrl^$<U+8wu<3tR_Xvoz}fQe$J5#M4y1yr6LYSjU}bclXcSR^s_NM6Q7}E-|L&GY)b7DhLEeyl`(1u4~#XI**DE"
    b"JZ$DkbnNGgkIMmn9O56=+V;4&NzO}^{!f4jT$q<4>`bU8lv|_iG0SLR8iNG327+S5R>yDrtZ*F_h4C3tNFEEc-TzIu@#z=wG*OCS"
    b"<!2(sw<wmuZW^xbr`*gfK2Qv*i)W@On=-}^Yv;!|Xo2vj%8MKx74B?OsSYQ<>J)N;%l%e#P@=B(LAn6=s>9m<gDTgud9PHfMALgw"
    b"1IeAVVYU&GeY6=P4@Ej-tFB8$)3k15U@_gfb)pTg5s@`(o8fQq?Y68@jnlnQ3F$2tS<|CI%@Td4pK6#H;Q-Y&ac9aS3(HBGY=Vcy"
    b"p~3ysCpqOy+GZOLu$Hu^lLJ~I4=K+oD@NVAZUjZEysViuYiHDzzLNrPlOKe;6h3KIY1s&m2^)brz|&v^Es*d&aM7J@B5=6$h_<_1"
    b"RWG5yKg$LHrQ_HXb@t=tYCPctx37!ex6N=y0&~>W>Y~LP#E}Ppp<Tn7F5j>O07>GgaTIMVGKW*QKeZ8(HgL%H|5WS9n?_e-+pS&~"
    b";BLI0!NHqS`oo<J7{6&EjF-or*s+)F-L}^-Ln;SiVnXWEIXn+wpmp$?LgePcPKRA(8A8hd2&cgY`$w*|rrQxL)pl|fxYE=uRA=SK"
    b"isW`jw-D|%pvrCIX4K!SchJI{4)%N;1Y-Y#eVapp_OMiOaC;qJG7*|*j4x2;<oL0Y0W@Sj4yBrSRcx%J@2NnmtV1i;yF8Ks5t^T;"
    b"-n@<zxfbCEk^F+2_=JO=cA8hcIFR<Oh;t6bi%MB*>Am7YW<RA-AlenjUZOUIu?jZNVRt1k{VoAmdI36lV}<5LF6wg1w0`8DDQ^$t"
    b"y_<aJ{8Y<%{^YLTy}QP*w}~ET*rf5~(VZ*6$c#$cYu!>9Cw>x#$THoO%Qu*IAnq271<n1rf=D+Vc<u1$kiO6m9f|UHs_Y`#cq^SW"
    b"sw+rFjA18^QQ>3*<Y-Q?svfslMYQouEE$(Yebnb;^ds56L39C^EMi07(Th*j3t|v?^z%croQ;q58vd&$eSgHtg$x@c;J(!Yfn1(j"
    b"Qhj_`J>D8vaXyXHsIRq1R98NRn3;CW&@;|W0g3RW0MbZiXRJ0tu!cY+sIRkkt{T<J0%p9)pabEg4y>^xB;Ku(%@^ORBg@E5gDlXb"
    b"*l+N*qUrAwZZ}MPpQHP&&&es1{1ob4oI=pJ3saqb;E@#b_7yC4H^%8J7j@D#ioLWGr?bq*jwjexSu_<3qlM%r8?;FyCzF~dUO>hN"
    b"1_uYFy9h?K2*xVzXj_(Ra;yAwlU3&xF(V;kbdnn9=O&LfZ3n=#yrdEGzmL5SY9us0##nZnTpNortK9f`y2d7WqBX5s>w@~Q-3x0R"
    b"fy^@;#CuRb-hcgTAHp7Iz`Ofk`4ZT)+MEhu7Xoz-Rf4&oP7b#^RqDSNCG^XsK@a2)b%mGs>HCoSP;J;mVN6f8|AZb=51jwyo~OjN"
    b"BAHQrr^Xnc;{=$#M8HKkGw>uNXGF+$&&AYOcZB0$J*6bjzIaLxz=|^@#+o9%R+B!^+xQ>>N=!fk@)H0fqO%NuB&uQNRgIOWi?0lZ"
    b"`xtl<jd|J-bz~ZT6~SBE#7{`y_DaEdbKw2we~|H=(m|9aH*~}NK0_xj%1Ud%nd5v(lmH$<MZ&+D8wD>0m#wKTcCtj8n6qo3`)Cpf"
    b"CfY~Gsxtm9oWewrp)&nYxpvl^K!tkRgnE5U!&>EuTaSM~lvQ9hoT1o>)@mQUeq*VH$w+R!j{$XOtt&6e04Jf6g_o_0_GZ~2!!&ic"
    b"9gnREKBH6HJFg2KvLB*`i|Ygg-Z?BVJtx;&I#KJZA=1lpgf~3J>}hceEqCXckj&Q>5_KI2eC2q$X~ZV7XB2YLb~!4XjPJPa+Oa$b"
    b"&8<mmEzVY+3&jWkuXE~3n*zY}6l|zGbvabK_aU|C#skAL**wi7U}H{g>6CmshkV7H(q<gBh;chPJ;(!=%*m>O0H%I$t+m1hlRU2T"
    b"^=OklOi5vrHt)$C2?@da0Yw^8U+4wHwV?OH#m5HFWpcgo2#A5u&_alw;7l2QP!vdUar|k}yIk$f7Q1;z&g90!AI(#9lu6RL0k4I<"
    b"U0$vt*IPB`NXV{KcJ@4{-eO7*#HcW`X7?vH=+{GSIHzDEW|vK2j?O{0S2=_g<vUc7N!G?<+3(H*)1gY8@B#PdKQncC+;RA#4SbJJ"
    b"fu+fXgGSQgpWCQwQJ<NEVoQjKApi#fxyT4Gb0mKTI=Twf2iIhAuin(nR5-<6&1-=O+b=xm9g62qh2=s}mP(Pk+r!g*=bd+bl_@+P"
    b"7ScH&4&r!h`7UVWTn2fu72~;Hq1K+&9rWDdujUxaDzyxqRD1$*cv)$*=bIl<mh97UmgyC^b{@1Zwm>1YM^z{V^uwHXVt%oZ-f5$e"
    b"BWoa)DZSqtXouRfp(9__R2*AfHtgjZGRe_D40504f=2%^q;yhptyxGxVDtI%y;|VvH<vk|6V7z5Y)+l&zV?rs(i4BjDVBP+bagr{"
    b"V}S4g%j;-Ii0wX-)3SYc6r>P$WG*sC2eV0kGhfMg+0h$ZYjJb<uV$RlnV@j{X2hh(o&PkCg{C^kUb#~Gp2SQN0*>*r237qoX7ipE"
    b"37Tr+jIe?Dop!xY5CZQ*Zj~9x85LxLb;UO;GrnT_z?&am_+Ue*Qxy&&DjIa3?0-eXPjouTb%I)n8-=0C2-J*ZS^DDKGiKs1C>|hZ"
    b"@L2ck-Sl3}=Bm{tNg1fH%md*#@|?ZW!KZ3F<&p?~iw5UuRL?Y~%_E|My%rL-C$8S8Kqz8BJYJ`v?@H{{7C}>S3f)Sj`7C*>c&_P>"
    b"oh=J&Dm`G{;{6DE-n~Ff>fol~2nM8lvY(9jPvwuPo!&I2fue5T-69y=w_DZ9GhCkV1`;6z9>_tFGG&gGlD|{UT_Au8@6oSSo-~fh"
    b"D3OcDjCA&%-RF>U_2PKqE<t(pn=s^RHk+RS;ZFt<)NpNFm;_Q&LnGP5>fo5{RL<C{Ts4#LwpHpz9D^hD&ZfvrLBqHTHsFL+kmeQq"
    b"K)t{P7)Z)ny|DweiFwVstwW%<*yhSd2lF%}LiHDe%xN|C0ccsULfCq>yf=1#(toD%YGf8YB&z+bRATmbIg~kQN3!a~QFwoj0HX4C"
    b"_eOfa;3Wsbw6frUJy4$JYr#CN%c(RmA2BOj2Bx-dfhkJ6w#52aJ#jITk{mdTLZDl#Q4)Fg`tp?vC6UxtKbQ0TkE~5iAV|536c7V("
    b"2mXBZT=LCF1RK&Ro@_dy^I2Y~pe8(a&}&(EN&+4a3A^}gH+d_SA}Y*Txs{Z-|5+6c@s;aQYO1IOTS@eP$1PS*uF!eL4MD+YG9F!n"
    b"VdgfMw-qm>S#)g#<%h%Aa(m3v(ie$cc_HBifNJn?F2)LTVd%dYJ8<Gs-(fk~ZM#)fhnLutuYtjpj!e`-AwBV)j~yyOqOCG+rCZc3"
    b"F4+LWzVyD@K@xQ31(80uB#K?72|teUR1v?UzbKznH51ij_;F;|8Q>f!Jcj|uS(f$-Z2#B0)m1Lus4J~!3ER|rC{SwUBVV>Q(YxC="
    b"2Gy;%@urkZ58Xr5yXGg;D_&s5oVT`U&9Ff?PueT*OsfL@58mh9BB!5;<@Jo--0%j9cOln~b+Vuw4f>fTHgQg<@lhE7e9?p_0vQ=P"
    b"sP@hSi?}EK%}H*h%)xAc+k2z;GQF7JNk}$M({GdW@e-Z`P&p`qH>_{t+hE~(KCu|c;=L&C)K3Aw+!-+y5`v2J`wgTCCA_+juDP2o"
    b"K^rt{c6}T$8;&#XvS3!><ltLB@Nzb$-Z2`*-!C>8B6Js)-{!`91DP5mN<b``x@73Gp)*ebZJ#RMs63kd@m#lr&1fs`Z!j00<6F6?"
    b"Dx&`uwG8)8Te?IB;Sh&5B2%2c@ms*K6o3~&gpB<x48J&OsUjjA+r|=f$e8c@(v^xAD-@{{JpaF(J@ek&r&CJ<T^EpXSAjlEdfZIU"
    b"9QCMW=^Yy_Jk1i%Oc;WJCvR6q9MC`Q(EilcR!K?izm6@P+Bp|au?fkrTp4bNggks6tYJU-Zpiuds%V?Fll>slkxWd$_(Y`8Z*f<q"
    b"cBLn(kq=M(V9v0qPEYzXilC#`=^_DSjMEBhjj{Tnan0eZ(5)@KmdyQ|!FTBv3F&|vB@wlWf-A&0nIM9xs>#X2$>Tm;pp;Pqr`h+b"
    b"8)3wBq0hUegJvJ*H||Wkw^ge81jFMdyA?rl;8zs}??0z?xpocJMAH8LmD1OpPFB6M*C&Cth=o?{>kAMDwNUint}kU`Jp&{a;rZbj"
    b"O*dAME?%#q1uUHjcjVDsrIEq<`+EjkwGj{lFd8&9q)M|5ydi4Kv%`ANdI7N&qNiUL-BVFac(L!{pjV!fQ>b;(&&OT~&!^P;h~yei"
    b"s`pGEtrU?#JwpKjpUdz{u(WD|-^H2Mt8RuR4930<R-hIUALx*g{91o6J-wnSRLE*Zu6p}U8|;l7380m4v{gNe3mLc1d6&l(1~k2I"
    b"qMmI74j)W+(4g@eg$GdRXW8m%@L5u>6k-~eK`ejZ)eJN2$vs(a1r+wKt?Ry)OfDOg$Q67$S5#(wegkHi8_;#d(!9RcRLL?<50QA;"
    b"h7;iu>w0j=QvaIMn23>SdLj`lA&|e*Guipt7NED=pVmz?xLL|f&7oB2@sD*Fu9}|;{$F^jva1S}Af49tzus7!!kn|_m^5s>Te_E^"
    b"YgtF}oTfJ*(_61WaeLS$xLLA(RuNKRZx}bOwef!Q<5K)#Dv-IEnJta(f>3xJ%1><Cs?f+7Zk~-9OqXOl@6MB}vP9cbImJ;(g5VlH"
    b"lvQbxf8H!P?I5*94MCiq6PGYPSN`locDKUo=%E>>Xoa^qG6&1u@m}6s?~fC~3i-<zACVD~ZPhf=2Ly9Rhitqa52z&WGS0oyV%?V^"
    b"6Mdg{MUoipg;wwR11_4;fJ{AQuo&loySO4qNEd0{4PqnKSskipk*HTamA&;u;{3x)2+#jiO-1raKU`(+z*+PDl+t6Y0GX4FMZ-kM"
    b"qRwWh{#bvPA}gj4>EJ^LO}fA8Xmj79cuonnJD&W9+`*%Ae_NHv1O5!swFjB963N07xJQ0QrdRrGjYJ*!I<uYnSidovk#%)XEWkzy"
    b"sPFzjAhT8_1n@8zT4I}27Qygl72=)$=w-_g5?m^tlg+2QH{vPn=RSIpP=v0u&KlPf{%J2RM>x5?1C}`P@1!*;Mq*k03(O_te0>#3"
    b"!TJ%8Bqjs+>5g1nK5nVym2qX;<K=nE*&^f1;BL(QQsF|>|EDO15L4Vi-8Os6EV2sC-PE->$#FZz$Q-Smxbqu(z~+Xku~0{fQSqBN"
    b"UQ#ywE@UrAGeBYwIlvy*u5RCs2C%g)F|+-(EFA;xd`qxLzK!2ylprvA|L3x!jFcS~bz%R}Va?I(#?A6FSc2fy-lojT5X}<9%CId-"
    b"3sTgCN%>RzS+F^3&*pI91!ivNg_x->ye$g{LIO;Dm>`3<=x?j9bS<C5VD5uA4JU7B?u*aj#MNUQ<$Pu)`OTKTBFpw3a0u6<i!6dv"
    b"QWgR(xAHdEK*Pz)8&uh@DMY2Wl1smMg##|qg3<6Xf$!&qpUo;UnKY)UjywSh0**&!+4zJ3S38l&byP=n=&U&hU6y?pROXCs<gN+_"
    b"WX|Ff--!C~DioTcv<m0#sBcTIFE4Y2js%&7V+M^SDR30iQEbLh&|#NKf{Hf$eAJC!-SKMX2$R|_9~WcYtUVZ83TSH)v<~Kx09}_a"
    b"qslW=exTdaoiM8MjNu=u#F2w6g5mnsCx-2eyf1vB;wM+#_apN^tH*B|qbK!m$AU&<niJi_Q2b+7Re_)z=^rI@&Cu)O1vK4$0Tzs0"
    b"w(YRN=1tsVd^?gFr9`|}v^AaiZ&lmoer)s=*!r6o%@%KwHo@4=@=mOMX`2|Kyg}QEsUutlP9A;SHLwP8F9+32zcgb%Q1&BJ$^CoG"
    b"m7&aTD_YvyqLn4yKu}vcprRqV9V*r|yd1EZP8eiuh<UKH24ed6E{Rrw6$qDE-nDcdwq7yf;&z#fBSZvcLg<div5$w>qdF=>UNPT{"
    b"ufhcm>(ubI{3ZkFvgDtyP!KF2>QGAG6STWi+=^K(?jFx1HBST!!M&M{TVenfk8|6SFcD4@Bo&O(6VMQp6Z)X?-=nF2jQSCA(O~wH"
    b"$hBXu6A#ab-0o(Ger+9>sug9(T56FH*`6#Tt@zB^R7{^7O!hO!W|t027|`564jwU(ZP!Jbu-vDbM9dg555+)Y%Lbc#w+>crV9@OX"
    b"53x0Z<*hRkR_ITN?fRoH8a^d=J$CW+D|r;?T95(X;-%>2l?V4cB@*HMbnAvPhT+YM+2}3J-1k}BtF!1Tmx7<7SelRd!AXT}^0B0N"
    b"4XWYtlf$!NdmY}IzcwhGo|!;Y34@anbrVwnu-&#SQPpHq?cs&p_9DNua3r?K)3HXDUag_{+*>;rID?6uv6m>t(9JD39;qyv`{a>1"
    b"=K>cAlm8+f&<OUMB;#c*<IFTD^*6>#$ulQCi|^#aEv+bvh$w#irOnuFxkXFvML~{(9)Ur9OC1Ixgo-0&J}s7w!e>X9C|z>NGs(6w"
    b"cRF)7w=r@jISjkK;Tf&nvI3Us<!Cg{=hCcBPI>O7JTN524$R3@z^bxS52ubd84z+gZLoznaXbTnMo;QogwLsYgvijo=Cy2JTn69~"
    b"B)O^sYSF^Q@wAtUtNfBnAfOlV{6!EX0|4pw!mAmP;8B%?P!pNkmxjp`qQ(%>UETwQI>$qLVWc7YPMiQ(Web<Eu||7;1(VwF42S6U"
    b"Ya$H--CV<?RUYzJ`J_IfThE%G8Foft6Q5n7?@$wy?L9%Tr2-f72unA>BYd)lqv;TVc5&1o)C#d&nr(K?!nvGmxiC`rhkWvmyiAX}"
    b"w(-_~473jZZzMOLuvg>BHUK>d6mHqf=c%*Ed0b}x2aM=y{iy{cZel!vA#F)=SnKgXvMo;5!b&5q`VMQvX9oAe4Mr4s?u5gH<-yQT"
    b"qBk|8Pxbxoyun&_uajrIOran$obj}no$DeOm{;sV&S#Ra2f9hg*w`+z%fP?>o^*qoQ)1kGgne$;f<6dJzZ*r>rbOqC0;h%2%tD3O"
    b"A%>XQ39kG^Rm7LF!)<44gx&+MdDzMAE}0+hzpYCx+TMH5fGSy8yQx6G;=aqOQyrh}MBk#^LO1nqai%^hj5xB%HCn*sJ*__OY1Rs#"
    b"=GkNTwDYyEnta~UBuaLihEY?<9ag<gzSLc^AO-ULWKT|rH(8(b7=Pk_ycsk9|AVf%7-O0qjuZ?Nub&PVRZU>>(}roH+-YmExdo<l"
    b"v9ajDR5|YDdbpw66hJc&h?WlYOinNwyp}P4!@9-p$0@s#C%2QBe&Nq<q8K8;|9CpnhyWw3Bo)b|OAgkJz;&h9;!cEqr02i?P+Q$("
    b"uvuac)@p`lI39ka`ytSmCwfmAJbXCl6oy_E0`W&<MYoF@a62l9bYBP0<!BAz=D443Kj7_x;^4ha&iFjF0k2*b?t+;-um0<`@p|i{"
    b"$hK@u>csnTqOa9Yv5e1I22`j>Yh-yU3`XoLID>}HhWeWJ+fJi~QY|C`yq$19t@$Ukbxq?A_m=JV0;PXt@fEw>C?}@ILRY?6oSLJ^"
    b"tJF{Et1Tb(+sNJ3G3`y%oRo+X{znmhIWg2K_KamIqmGZ7RcieVeYKbAjO^6*SfntHsF?}2oIsZ81H{eGs8v%*jOQhQOyDISzjl{6"
    b"-imTKU)HwtR>#xhna!CAWI1}cgcH)m&J#xwLJaNNQ5dgFtFv?Mh8lh>eS<hQ)0&V9i31Owb=qH5`IsKK@CrVU2xvVSO~JU<{$nG#"
    b"&FY+E3I<YLZFZ-xM#J6KVWIHN(4J%5k9F4J30!}sVq;))h)*>-OAts<x8shB|7B76EN}83MYEo|jUJGrCa5~0l;5)YchkdrSkK3Q"
    b"{cSfThk&94t2yl~75nP6`nzSWKyj^H1vij&F{-EB>S-9)qJ6xQwoI=7X;N*vHBlO%3ulmTX|k;CB`4kH8R{q_!r>d@t8x+l7W)#O"
    b"yGki~o>(fZHigCy-Y)_n&}FxjR>moz8PyMSU7gC1=K=uH-$R4LG$5RK*`|I38K$|?4b93me7}-<7<FY9&u-M;OASp8ou-ITxYw>_"
    b"+0BcpGtxLp`-`6QIg{Zg0k*ah^u@H<CX0<6I@}c?MQFvcFzWR^Dd1<FT_1eqdXThvU**X<hbDxuw4`U+J^4BdoZkj~y!}cvKN3F}"
    b"xQf%QS@Rxk^h;z=*C=2b`BJw`XC_0*`mY0M+FhvE0KHlxCrQ_X0MUoD4}<~R&Xx(38HqEn2`e$?te@WcBWxJ{wwOQw(lA;5+f4Nq"
    b"U%DmtT{?$$_V->vraf2zxhy(2Th5Y2I+Q3KJcX-Gpfb<Y@bUZv&nC8`T$oWB=t%vXOp2pymUt&z_skc32M!I1ceQbeCCOs1z&y6U"
    b"`Q%%-%P%w19ia-{4>LItc6H9SQ?J}7;QWKfz8piFtA;ZC$;=kBiYB2nb0VTN+*O1Qh%%FGG=(>Z*dn@DPjY%XWhPsNiu?d88}pp>"
    b"eazC%>*|m(K@qv#@SzJgNZKTS!eEC|eNR=SR8>4N{@iBVT@f(Pn5EGovDm0gE<upYvOj(oRzSJfU|?N%olOaJxmM1^!&a&sa{O;C"
    b"aErnlwhZM5YMiX<EY_WNzV#uv5h6u+Hop1TFJnmI-^P_LA?i3U0-al0`>p^P&fwa&pEM3e0o+H7JWsuKPcLXB(V_LB_bmn|#P@O*"
    b"9VxsneQ8s^6r;Iq0~KyVN6Fs2k#NrxMliv8W$>tW0}<~6dEwtT46K!jnkxD#AWlHJag9aLEkz_=Y1=Ykf$DV6%nQuwDl8FkmN=MT"
    b"fqkc8i1wUqv2)o(FzkLO$V!=;Ps9O^T`nBDCHE=$cE>>(qKllx9^dh)4Xrupl2I{Z?9x6#UMOlN=Hn8>1@6xA<OHE)tx`z&aIazj"
    b"U{k-{iOI)br`lXtuZC+1I0*#%X$?a@Ylla94?52NvWz$TXDxPv)L0{h3ZI)&7;3zg54qHKxTu@6jH83>p^&_2NQ7*CC`Y3aDhNp>"
    b"oIYnjccw3cIL+xVQ$`uSsHgAmGE|WpWw6Z|T1XI+d#z(AQD3Pkf#wRwJ`wtAz~~aXg4!m|s`I^a1NuY12;_GGfB%bWb>Ny2w=Wmd"
    b"QF^0y?M9!X#yX%qCm42zde!TAfON85n($z>SA?iQxx=&sTJ8$(Jhp~C9Z(o^8+9OG%xrd)4(pfnC6*_UgG5=2V?<MoF3Q!%ZC*{z"
    b"@%kN|B53<NrteZ_zh>LDPE{M42jI=9za@_6Jsl%LY$jZBR0s#D&?cY}xFH}xcas#?a5=AZ*RVp;M(~Jm#!Ll8uR~dQ*6K*vR%Do<"
    b"8a)DvGp_^O=EfZ@1&lO}SHSY-q};g;Hq1xVnJW8&<lpc!Kwfg89PXIO_him&ATUxFqe?1V#?+122N&S4gq(wYdS}Luh-d9L*&D1x"
    b"jKX6-zN}Ill|YlGFyldM8*70SoGNb$|I@XY1EQGTlcmBI07pw+;i~t&6}!Y^7Y*w_`8Fu$oPmQN2wI>8Sr@pKs6fQAF3_G!<(CW7"
    b"jY$b@ojiX5LAeI*lPJuzmnE2MmrOM&$p=X#kn>EMMjhZ0ZEJS5M8ce~MYWAJyoWi8$$JA4Q!7{Y+p%#ewA`9=##b9X5kN|soSA~h"
    b"EuGXnOVXfC=KmUloxh!3)>WAy<Z9lX*NYK-bkb<iEi)XY-xDM3890AyIhYrL%Gu!F)K@4etBt;dns?@oFM!*D_JL2T-A!*fu}>oq"
    b"PZiZ(sX(&_r2|&<%JKc1MpmSE18%E=XO%4RalbECr~)SfpMz(BwDkiA7JhipvFQB47H~`7@{U~!ucPPJRRNLYGM6o6#auc;+&CQu"
    b"aC2S*=97Nq+HUZQjB1?g2-{rzUE{WSGDc_iS)(0Sbf{%tN-tiV5}0Y$sEHst#Ilu>HT;$yT=Q*OoEB$}5$Jk61dQX&85$w}Fz3Ta"
    b"6b08u<-_Y+muy*nD(wnznJ(4Bn`Ak5o>TB0bsL*03rRsC_9%5m0YcjpD1$+q7Z58`)s>p;#JEgd)rqKNit}a10dc)cnDtzUG0_~9"
    b"Zw<6M+OlZEQ1lFiM>ggTx<LZdwEQu;!@A(|1Y?jo2AG#M{WM9KdBHLD-qbVKR#E61tQl$HEsKP8uM>uc7-{x;Z1iv|PH31nh4{}Z"
    b"R*QZM2P*ae3CuQHhftKm)Nwa0@%~{;-&7&hJ}>3MP0N<+a6pikp=7blxnDp-`uIy1*z{IaR-4Kdz+hU-7!AlU!uHikNfia_Meux%"
    b"+cTeDV}d5~_jywDjUW#Y_zJg%;zYv+zArO)2E~c6_guw(mXx&&=!;(K>0BVjtcf2Ek)|poXrWJLGRxj=99)GL&ua%3_zb=we&;&C"
    b"=r~sQZ_YPGy19(q`Hl1#?)$em8;NDdyUOuFwv(><8ORoYWgfNX$CCE3Y=`)}L1z7?4s?1*&n*~{ns|~0J17u&y_N3h)i2#k?GnaO"
    b"36WY7vB~$qiwkLJNCFk_)(J3P{P}*U9C(Pyo4kn>5*Mabs<dMtZU<~xLtOjI+H!<*9NmGqL>^0n$%QQpS9TMh#??GYUxat0i51T?"
    b"<uDl@1R}T+_kp@V^e?Qk_xs~S8}GJ!X{wh!xT!4K7_b9l`<rtUTZFe4V7dC;#`>x~>6<2WlMo8>c1Z0-NdtNG${NMGidvTLUL*gE"
    b"mWJudv3-(b?L)9~td%GkfTTO@1{Cq<j{<h~VULPakozjNun0CU%QAhCjcvET*KS7Iu~<jE+?|ryD8Y*vHhTN>)AoPwKjzsVC&)~8"
    b"t3l-NyPft4C*HD!QNF%_!et;<;aUI`UcClH^D)A6jgov9SH-!<Jv@e8cNRF78mn1DHV;68O(8FH@tbmszqC`I#rb=dfX^(%G~`ce"
    b"8b@pq&>bXl)Qy)NRC=TKIEHV{G{+nUDkS?iHhtWldE!cx7q2aQC?Vm1a|6fu@jAm4cc?gkL@io#2=;Ars=)X1HED{EB#=gA+Wb2E"
    b"n*0?J&iuiXo-|CCHg1=LejO(U0G(zmk{XTp5HH4gXZd1()!EJLBRkF}ye$59dvtDPXz-hk`eNMQGeqw5r51gW=;&ORfBuyOm8$(6"
    b"c8cpsy(H)<R`iIPO<KNnpcocThiEe{Tt-T>90iQMavr}i9I^z|kn~<Ql<ItW0=nHjvVEYsW{5m#hF89g)fl3Xem88{#nj>m4i1<n"
    b"q=NVzHT=?gQVU`OV1q~>aXT1&)uuZ6%mP4OF7-hrRPbREsg90-JTIlK+um>l6urG40s#Dul(*5OferZY3R%D_o`=BW&zyxbum1$u"
    b"XM!kTqKOeU(#Q?g{1^G&f%+fGlMtsA@S*n95}mJKH}XsMB+6>uG)Co4y`<3{TE=M<aK_XK)GSjF4;wbgNC9w0C-csU-jIVq?atJ8"
    b"`!HfW3*LOs1oCK7pKYj9zxnmUSK>OPgty1vRB={5GmRn=ysD_2f_O|Tg%khLC2XV}aFPzHg|&CjxRmH^)xC8i#;+k-*hyuizPgK^"
    b"rK$<P5V5`g?)dj?gt`<OFz#6)#eR;toex2I^*AQK(ymG~qV<&lHor8!ov{a;_37llUEy9x;_f<n=vM736)(qWLQfhVWtYzEwls98"
    b"fU=?xyDC06ZquwQ)p@|@t(ZWhA$F7#4=rvy5Ipp|fYDhAkwA++h{4iY<~G@uMX@9UW0TV_NxKxxn}MVv_K+npW3i1`c+!BAYBhRT"
    b";5<v(GWr`<(k|(|OD7fq2jU@71f-6d(vVs&h{2AKbd8>rE=|4@rQUYv(2T(u6Qiz@;ZZ4lZblWzXH(xjfCv27ot`lt;e=B^RVsfG"
    b"atVMB6OIlaSTc8O>;WNIz#pBwUE~x7#>)^4cueB?Grq_4K$Hd6?FXnk5E1h7({s`;if~t$fLISAFQyPwV+pUtXx!9~ngcNeD`Bf2"
    b"08;cG;H`a`2$~KA4L0C!%Qre>vQp%cu!S=oS*0I5rw=!1NwphtoM*ceuxw@P9!3KTlF_$yqU~iz@1s)-LyR^8=;@V|KG?TZmp7x="
    b"HX9HIP2+{Wcc<IS4fA~v*_8}ZOSYj2p|<7YbIWY|=*pIr(dczn%qHREgT@rr{HRuaUb8`P$`D7V5xn#?-bwE+S{CKCly$K|h-bH2"
    b"{V1Khhfph+z$=e^`9nm%#78IVr&~MBsJ~-QU4|zF=|80LzErBBi1z(PvZHIGBmbYy?r$;zL#7+I35zton6KSdlG1Y*E?84y%|(Vg"
    b"5!s&QkKBJ#!Le3!LqBplzOy}N0&_eYzZYPGj9EpPdAb_z(eJ9%+clN80kTxR5Fmu2!Qax_35_*@^CL^%a!^hNzC176Ahy`4p^#y$"
    b"?&XgW(}G|T;Sv1p+kfXnI2e#n+-xYIGOv~lL{`1vOwy|<^4~^NVszmQz0r$t$_$JdP(mt!jF0@KdfLv&3JGSb2PRDU`0iC+<blEC"
    b">5Y{vK~}yMF-85Y${<idwPLurXylw=ABQzGFtURd9R;qyfHzDkNyAbmsvt8A;KNelb$&y0LWbDRJL>O|Ppk}1v;Ov(Cj>C{RA6+0"
    b"91T)^|G^oho@Y|dIwV&iK+irJR{vyr)pg-V7$#_2*Y!-N{m7lL8{OV{aP`P<xW_|L!$OnuCrje%2o!n7wYVTjD{xP44<Dv<LpIc;"
    b"i{=dc7YHz*s}!Xu!^odWVCxbY`+?U+39Byn_=X86ehzdiRzV`%i#UW+^SN!X4FO;3@fe(J=%#GKm*>ISZf1CUWo}w(!Fq22hIWu#"
    b"2Q7|uFo!Y22r{@a5Ob}-+saldXpnFY#y*6kHbY8_y0hWog0<?M_f9eW@G9gwGf#`b9<l(@-f0KtctJ@S|GUleMj?WyKt~k3^gMY*"
    b"N7)g4N|0Y%q+eVYC->}s9l8S%^@@uGZ0KSHeVZnJCZv5=?%g{YX~9Uzk+e>f%l>?&zrU7)zk2E?MD=&G0!rQ;xoS-H((9*g?%3jW"
    b"-hcXN%tk-YyzkZi73I*?`&_{@CS3vw-q1{}aRqmf8=$`2I`JRvaRtjv+XsQjx8MM<yAOhjw{?hrNSZAyHu|ym9up%N!srO=9htn^"
    b"s8~=bgEg`=7?qxQbx#}5qFI7(zT7uliXE`s7wii#rs~TR_NaBPh93bgK+<8+Ie2@LKJ`MFms!;xhZ9cTp~YLvI6M3=7uAkvH<YEc"
    b"0;Idgb12My8HvU^LIkyqcGSgjKfpVlEB?d&3lM{Rz&uc14fEZ}vcxIG9<hGGw9J~GEKswYWSK#mUDLlyT~|>UQ*%^|2$}4;^|d1S"
    b"T_0I@<*<-*0>2sKkE4WCh?~Md_R>ELd158;QE@T1Qf!k2yQ3NdoVVL`8N7tXt2cnt#)+#7w5Zg^<TrF{AQB}`t=0wa(4Xw|YTCPa"
    b"w22UP7L9EFo;+CXjl7_+(%enfQTLu_c-mne^pZXrTG}4h@tbZz7W*aiK~ep-<h`lp2W;>Vb!2d9M?UWDK^x2dh$@i`>~chjs0vZh"
    b"YoUj_P&dpfPFeqm%a3g|5=kW%q>?54cA?qZtF%Kupc`n0f4Z_|-6gC<@fxHiCG>&0&2{e=TzTsx3Zc}k=hSJ$5n_7nYhZs|a`YG%"
    b"q?#CxN4w-}=HFh11h&ZzPOep|t2vk+$DqS%AmeoGSayE#*M*@idT0*kIuOKfi{O&ygo-)LJV(N^$PPCc*~ucf$H?|M-}F647tt2C"
    b"uv+8vzW<e3@7x?nxY%+2H6~68R(5%g0?1VUp0!1hKUuMYB5fIbckPOll~RB}%gx`#zoXlIOLZOoYhRkj57~AbqB<#|itt=uetC{R"
    b"^hrh;JWrM9^le3T!K~wxwJ9(j?zv{ebpx;~KiZ9zm$QwS;&1h7yKl|KC5!_nTNo)3jx7G-oV{e82jZbSS2g{S1Ihz@uc!A!v=2N?"
    b"+-V|lQ2U>D>6^x1BwI#i&y$2sullk!G~w2s!O^)6_*-b~84lRfil{M!nrn%?P}u}{erw=tQ+RGsG0#G?ANLqOI83kedjtp=ASCD5"
    b"w9?5!T21P>Tgq8)I?(mP+hcazpMEl7vIhIqBRTFdM~zVJ)StV1oY`_2d8y^#K3KpCC=<*R3fKdW8T5<q{^^*QfZfZ<DQ4M5ZJ-6)"
    b"y_>Hc069v`j^PYlNgg;K>9e^WA21E^fO{(grQ-->8`{A&u+7n>=i;mn9FUpy%`Pwz5#h*8rC>3<mx-lt%W~$o2<rT4NeV#Gbl<Ef"
    b"uy?^$3#Z@iA{xKD!vihVwvrv_^|Ik!&GyG)t79j4@A(^y?@*8fA}7o&Ol3cesKA;;N6D30kdcJB*n4y}PV!q>h(>%2U6>JJ7JCbL"
    b"s74YC5cF2EC*WK2!0IcHmO*Hbd1afGnVY+U#efv1MNmFpm4WbZ_!Gw`{&79`6G2MJalrhIHyLBh!4wu2#H~a>LvEV_d$7QvHCPi+"
    b"USqP6AY@@0Sg`xj?dDo^o}+$!4V&=g8)C|8{BFEQtyz%!5AibR6lftG9gk3qMdJQCv+o@uQ;!k*tvTHG#V0TsFSEO5%V+sz+J*YR"
    b"@el82Z)-0nd&pL9<T~btC+Dsc`rbK{cs1mZze73nwRB<OZ9;?=f%MEOGP+_r>h)FDA1IAp2;yX|YBWV?5Edx0Mg!`bg70WlVQE_A"
    b"r1vbU{R=^gEH;gm$ck{4d|{R#5_~)i)*7c?aN#`Y3S@LhV1@R@yDOjes6nX8+;meSBh&aJmJ>d#wXuZ}l9&`d$YR;7j++?QsKgoI"
    b"h80`Gm=r*jR#t0$5$uu%ldG=<)AS8LhFIxt_B;Dr5Yi39GP0&nEFoOX4yGnsW?~})AH|+)(e#%T_GWB|g5u$|?4zeZSw5BCXoX8e"
    b"<FrpCzkfQ>2OuIlZHo`Q$hCl?9#O<1PyG0CKF=J6u7PM9YO$jhCQGRK&iH#L9*Q7K@cLrbbv$tMl4Ioon<sK3yjq^^A3GAdQWhP9"
    b"PY$e2aEI>rSRAQMY)@L2V@%~rr*008eHB21^@=qH*Sr>m8CTqILbQlEcS9%E`{KD77y~}hz9tN6ea_8n^)8QD(Y0knH;^>4e+8c$"
    b";v$S=;6uS#bx+DkFqOa9&&d&!=ud=Tl%wk%G?g~(yqa8&9Haiu3gN_aF!$!YAgLx9g^oM5*^1j90|J%m<Wc?O^U-x!30!ts{)Zib"
    b"Ryz+GS%7{;>;ob2cj?P-z&CC&=K%}qq=21zB1?FsF~B{sTdqa6v!wrl>nsYqBV?r(xKzdtI|`ZYJ{|#YFn9fQw)-FilH^S}@ejl1"
    b"pN_Xtq~BF8OP;1sxHVSyMuE6;x>nlWM0|;=e!}=LS=^${r(M4B&K~l^Dp#*W)Of7^9b|Zam-P;gy$VnC3cY@R;;`K)Q5d6#o4uN`"
    b"`pV7J({~2A{RadXi}~wT6=$nB+DaqKkTn%TT%MfVO3|4j+xA{8#-NIK`F4tn4l2Z2U7xRlxTPb&@~)by{><{Oim*8u#>og0aP8qw"
    b"{&l6tES&xSN)Ft%_NLG7SA_Aw1~xTqFw=#o$u9beY*An#Wxg(pd$&uOi==g*lxt!^v&6XBw2^!gb!QkD%ieC$ey=xmpbmE-Wjb}`"
    b"#q+*r?reIWqvkZqRZRBb7yOFBA|(b}S{02}he#utPimgNH!v=gINGJvtT%mG5iyR!tp~+cueMauniTY;>^C4y%o?iJ(S0N`k;#C&"
    b"r|fS88gI>{p<5)~<a_q6h|eZUE6UjK{X-A|uOeM<t~|?!i<Evgqx*!4akOY=FN;igny}&%IFZFZG;#pTgfPqV`YTeXEz?GaK7bLD"
    b"AO#heFDT~JJ^HG0#jm8l^;ew3F=KZMZ)Z%q^Aw+2pY0#RJu-vrIb0Md^Nfb`s#bMffP5YFj$(Qsq662lbpb@2TIp|P#YzYJ4M<2@"
    b"+DrmjE#<EJ3Ncq0RC^w^c80iAZY4#03Any1_BbO^Gamhvop;#=x!UD=GFiIedJve$#I-8$-D(2DbHeI%ff>)Hs6<_q*}=5LBb>br"
    b"@rm*l>>U9;R(6i<jAY<*)=}kYWa{q71kA5pk-(U`G{~PFP$r$rhpi8FDE=oo>mX3T#t^ZGZALlY7e#7?8|D=Yp{Yu48nM%&S<l6y"
    b"N44l2%r%h}i1YW@r%OHHv9k+3`xYy-Te4AmVTttLTaCOskj|GeW_LMqQzu@+OE>?!{M)yuu5PM%pRa$`#qr5n7+0y#XP5jUWN`y2"
    b"XAPx9Rs3^F;T(IQn|~S<8^vZV2nEDc_gO(9k!FD=!J>s3sInk1Q`>86Dd_;aW$!mZuHb{|IED^N>Ogi0S(sBSTXlz0O-RXGvO_}I"
    b"LrDvhggk_zcu1+vznn%wLv7ZdVT_x&=s4;>wJN||x3Y9`UD^k8E@*IE-Q$#bnKqaOuz1Y(dcp<y6FrI^cM~~?Bg{h#%!T@zGNh>0"
    b"<M=lQ0D0t|N*7@OD$Q3R4*Ks|v@PX`WWO#-;j7Y3uA1`p+E`h4Ds?g|5fad{uzzz~$r8tgu5`0#Te8)fkhL`1gYEq$DG44LLpn&}"
    b"v5-OSn!eJa?H%}+(U=fd_CHw^4)(1{!FEkIKW#L=T5KM;`uQfO)j$RcSW*tzF7^b1pogAgKb$(vmIi5)d}98$o!+6f00<m%MQr#T"
    b"nRU<H<{)q54CYhaHVn!>)0o0}MV$2aEPaJpvV*RO4~qt-^Qiw`aR641<O?Q5V=;R1uG_kYSK0j+Vy(N#=|10}T{s@!0@S_%%>5`v"
    b"@$D$~5WB@V^7rKyVpK>~q(3O7&6PS*&zZ=t$zh}Qdk1{#!W%rbGf(XF^};y{r-W3~Fga_N0-wfWwYs6Q21-4oq<t7}Y(*E7FVfMP"
    b"(zEF5`G;Xd+3qkrG?uT9E3M;z+2PcdbzZo9R-MqU9a%635sTb`B^}_(4sAXWqYL}t{NtDDyPXyO(gnY6A4#sjBPudRZ)QcU+v+>`"
    b"{nWB7^b5p~R2eeNw$r*JPPW(ox!lPlyH++}Q8Vp7)w8$re21S*CE90+A~d+|1@lA?6*R(GHgu}wl3*C3n|yY{W1r0apL8~hug^9I"
    b"VQ72L?)}a|fASYVRbjl=TjNuO1^F)95-24PqnGco+FhmjU^_IP;9f^a(Ce7wH2>V?S4>;Do#W21!3xBlY(>}ol9KG)_~b-#)wBF^"
    b"2C-7o$wZk1k}ucG6GorP4Epq@wp9x2w^Uq#R$i-asr{B^L+CWcwCbM(znNzL%SJo<|Em_hks!&!=|Rk(2@cs5rMq))jy@1;49gXV"
    b"_m!2_kfsA~VuOegFW={7pc)sFo}eENQh?@Itkt8SQu9nYJj{csm3y`}NOkOgyI$Kmz8cVgz0-Qez%<y=ef1PG*jE~A0hDT7;er1k"
    b"DSoIf7RT@)(Hk3{?6Eu0P>W1>7Qi_(+{%7d$^v;wwWbLpk1OzZ*(LdQF4t<%SD@LVG5mjQ^d#~{q89of&am(_c^&nWY>+%rJa@bL"
    b"h*a|}(bNznqBO+xVS5r?RjP_daGwDo^Pr}FfkgBtR83T0i~sZ8z4p*$R5?~%_Yo9Vl4`=hefoBaJ{KxM*5aIZ{p%d;;Vw**pg}>U"
    b"g)$oDoC82Oki5bhC8GZ5WE|kJ7nlmLckv;9Z>k*KQh7nB>VE6OG=0>DJD>6l0G`q2ON(5E=RO%!rYLy4)m35nnU4^30wAiX4C}b}"
    b"W8k>aT}Z$_`NiEx!C6()Y08fGn*3e8zhxoff5FMtGP#Qdg)t2OupTc)%SaE}Dpu&04Ha){-0QG)C<lWn_{Joyc%-xTQR*6O6rF1y"
    b"R7en{`3R*j*|_2(5*&`k)y@DH#lamp3-zkeZsWm2$Lp;9@I*5$XlVGI)s+oPiEy{=P3iV-z2AjR^Qo1kGZr7$)@yBl?fxk>6zjN7"
    b"e6=67HV5ISxX5)Fk*-M8=OC`;Na*R69B818%vtzORk+);9mx9hjfu=@oWp=)v*!=AFE%3B4rW2v1>?EJs;~l=5&nDa5~L$nMw58O"
    b"3r#OCY0=)y;bYWwOusFN_h`q=m92xYz&lOro%ykhKBN()!nl|tWd3K3i(2^vSMlF8OjQL$++#QMj-AbX)HUchK}(Bp<=2kJR&X2W"
    b"xKS1d=KVw4#ip`p$x>w%f_#Wvanx=PxY+sx3Z1BJ@FV%Iyn8omD^HsbJ5b@Q8RF^VOoU<t;^7OEz&1i>#Y8)Nw0V8!LnLyyu`#+Z"
    b"?ootd$?qE3xt+UHve4nJrVOi$9K)7m8T&_m^R-t`U&;1AFqdxywv-|;lWh4!aMW}_0yH9OL=`Z3(QGmmkHqkKRn4$MCy*)PUpOW@"
    b"Fb(FM57BZ{d&+~I-7pK2(rK^W_dxyp#U$5Eylx08;}<m-%+{#$J|{72o;Vkp;{Y*pJWHrD`;yMo#kDYW5^XpOS6+pk(KtrsqQIfH"
    b"eoh!o4g+jw=K>w6VUuOfD6gL@2Iuc%yc0=asyjjURV1pfGq5-n{Bp8AuKpu*2JRbN^PAkqcAdZtV?dVb!l0c(D;kK6#c?(7YOk&&"
    b"zDgCJDd|JJ9`~}epYMZ2o5+9DbxIIf-?ryb(JE=InM(-y`?Wa8&O}DF5W)~PO?UF|13Gx~@NER~bRFeO*y(V`=^Jc76GqmRGc@m^"
    b"H*D?UVX#RLLH42!21Ux@R`!PaC_sMbHq}md4YQ(E6sB{Pdti+m9=0zTt;)9<?5FQT=Q{MTex=&yaz8rqtxuwF=inG<*#$^ujE~jB"
    b"@-~G>0j$64(=hb~e}UWA@t=?-0?4M#-=qw*H}E^>2iFc}s%dZ43XYR6FQCsQTx+XGV6?VeZi)6bgOEh(eDN@jmjOByg~*9~1{MN$"
    b"#_VcyrE*00Bw3&6G}?k%!NB0Awt)!=HF?%>z@5Cnr3RXWSR|72^#7$Zv-m&f@FOc}OzYpc7I<BEj25n=qr1fAHu6%3p+-|X)n`mG"
    b"su?Lw&kq6`%Mf0Z-BQmk>w3`YLeZGLMmBwwx#^(@6F>jx)Cf({s7qyJSzB~&7;`Hf1X=ZbPEB$E-83p%$}%0jW<T;m$_Wh#h2)bW"
    b"6&-8S5!I^ODjayNlZMgsOf!MDW6OCtf*EF#VC-+00W~Gh;S<OUZfdxO$>v@DmaQQE*lYUy>ux1A09azfC8{YA@OeWRdEnExq+&W;"
    b"V_qz4v23j=<D2-9LW+Z*>`4|>4VdsS&;Pf{3{p~P-sK7i+tm;yaZ7Z*A3u+X1?t4G&T-<*<4cE=9`7Pg>3f837|hKy9;EO6FsWrj"
    b"jjI`!X9fWNE2x{XMoP9fFlU(9^m8M<KVA?msU`_TOzn+ET3&aK@KSiwGJO`@mkCZeEZ@-~-%`vt(!PtD=KF8|40~4D^gnoaU(Jm>"
    b"|EMeH<MsPeJR~2h!P#t4l|^^KtbN>~n&}K~8HNW&sLLx3nT*XCK9$@r;CHQ3KWn8q|H)0_j`;x`h0<V=PcSE=N#1f=DC>5d+&1yE"
    b"7QrCCxY;QG^#}^%Yw@#SZ%_)22Ij3rUsm4Vb}ClSa)z=4zwLHg(<B|5`1(n_Q2kXo0~dxHmhF}69@ySqSSM2sXgrknPWElGl}gS&"
    b"qFgtYEkMO^F9zBH$whnPXLLukmr&mrjC@H?FW8Fa1-2JQa1(hF$uT<m`Z^$WRYnb{U0h;tb_v?@l9jTp=@yeFFyWc{q=tlMYAqsH"
    b"ZI_!-A-%D=mA}H%Ui8b)M*4PFs_5CPjyW!Eq_b<~k==(<v#v#6Z`xjHGCybVas>wfPICGp8{hMya3N&z0oMV~!kg#As!P~Dc{~0+"
    b"(7HN``gqXIT%P2=3thtLu2F00#SdiAg@W;iM^8d41B~ZBkQMD*OBinxF*aEvlwpjH^+z~XQ6{sR$8}gw?afuhUhU5_;cQucDq-E?"
    b"R71fn=)r2&zq$~(bZ_zbo0QeM@pwIS`bPbiZ{p`=o+;aXD0If|BCDhwgjKZ4bWwhAgdsw8F<}Y~{#V6|i5Wg{5Sqa?pBK1hUB^NK"
    b"l44J*ve#SnaII<oyHayeNBnRGXX8y_T9JB6WqW~;3V@rL%>KY>9m_|;G2^T-=`Dm)kciveAasf5PsaYR>Vr?X7<~zaRW{lLlQHx4"
    b"38=gi=LEs~Do8Vy_4PGI3!EV+p6-&YCT^)mh0N$$iFhMdx>l2qvVo6~@-h$oyq)0v#MfjgNc5-b^|!Is^LH;Ki*}s3<$hll_1sD6"
    b"YoOj=JWRbV*{(!}f)Y+-NiK#V!L<Xj{XHsCPB(X^Q)!)E`?QD46MkC+!+(?WvT7QC2{Tn3T*0%(EMHmiJ$nvk$7myfr-g~pHb~6r"
    b"52caE3VzM4KZfCS-Py=i((g?TO2hTBv6}l)I*MH33QfwkRaAs)!HG%Lbdm!?B_?}NA{vF+_%|G{7(^+R2T#PCS-dFGCCB3Lkq^Tw"
    b"gzm(9Gr2E>NPGJo9Hkkq%euy@Y;}6)O{HM5_oJ2+FGGo}`uU6|D1tc*^(-QjP&q0WguGq58JXkL>InQ)iM=K5eyt=qmVB8{;&rL?"
    b"p<Z=k15WGm4H407sGE-1dgF5?!P$i}fsy-=iR8YAl(k@F4^jUggwm&wfoY}QQKyqDX$6`<jH(A1aNpnGu8v2e2$8dGxscO494=gB"
    b"F5KBfxWLdL1Tcq+k57IT#B+pQJ!t3&;e^Ja@P=M^%}9iGm=Ob_YAjf{;CHyv+nR8p6}KhLV5Z})oD-@p%Wcz5;#{FuBKY8(8t5(f"
    b"5<Y^KW=AYPA#Y5%Mgbeg2dI6;cZKBHTguj>Y@HO3*SS(GwmMDGu41IsyWjH2&he;lnHoh-(HQHDaLr4v)HnC(8y6JqEGpe<M9Vk$"
    b"s~zc#vk-L$8uS~YR52vsv#0Uhn&4Lw9>j?&FB!OKwz8<@>AH7oxax#@-s@e*0zz!^V$wFcrzFRxqWq~{SyY$XOU|NF@pRWj>_%Q&"
    b"lQ4s$odvHWF?IbmSMv$v(Y}O>5Nv+RIi<#KU?{0+W(uM{q>_rnWy6UWUf+qyB!NZU6ev^hpqkkjePX_f;%1*x-b(XSec*gJSCeIv"
    b"HXov^k%Mynh3)>`Fp>=f6hKI)jYXC~?)?7@im9q~P&H#p$Adb5*9Y!L0KWt-A~}GyxYFo;68Br#Lv-gH<H$`XB7->)vwNa&PBaF+"
    b"BI53~0?$LLwTK)ZV=)yj$|L6A&4_U*l+47KE-kCb6a9%sSDyL~DIUlRmN6$%^}u-|ZTKrX@WK^*Lpq2{=N`0|o!w4n6Plj%)OUGj"
    b"y7j!n1%oi}*hUhm$ZFXF3W}R)LU-uU0lel<8_35>sd*`FV%U{z-0|s0`#?=jlo))s-*7ADU^@$rp7FzoO=K8pBXU7@8A}n>_WLOf"
    b"ZTcD^<<KM}iHuOfk97!Gg&62Ui(!TW(J+}u(ZVfJ4R5S}VH|Ou=24NX`%4$mw4#r!qTaJWfcy*_prs(zP8G~J{r_~an_9K(M?^L8"
    b"?g6oSm!wr4rrZ|dK>Aa&Z#&~|Wo^hR@guMRaz|Y`Ln^z=+t2JeGb%SLFgMw3Tm>r|R7PN;*-rZnhVT9RF-<eyIf<C<rq5o@6UG?@"
    b"V<4Vx=V0)8m0akFgCWzFVzhtRF?Y=iR_U+?>D1?ZvqG)a)+g;fdfJ~|tef|AAm8Ms2|d6IWK7DZ0?O0bArBLymH_aMm$EGifo12c"
    b"4+G;4Ca>%JRNW(A)@J;2OuxZ)eBF8nmjm7uRf5a3Pznq_I`l)NpU-B2_lL@d;qk+hX&7CqhCmVDTsEjN1BN{I>a6N(l-LUxaIu!#"
    b"y;{4__WDLqbQ%w=vw3$|&c(hU<tbSt-^v&%l*5Lqx&cT4Mj&6D3ppDpge6tOMrH9vO9LV1mzNwUBa_ZJFq0-65c1jw52jsFj&-;0"
    b"TtiTNXzsE`W#tlRPv@4V+uZ`0s4U2(7>l9+rx=dX{Q0blh+=L1&JOx|OF2J@U6tW~xYZ4|pceA_eiWDtHjZVW?{mXy5pgi<$pz13"
    b"3x2e9#W2=ddle$bfSJVKY^>$qM;2M)rw%!|&r{XKy$m2XB%#S!@1r!d{v1g20cQ{UJ6DUsh8Ll)Z4?h2C9ip;x+>du8QWr|-f>*W"
    b"5L|`?v_QIVgbxbDWRESevG2m!W3$e9U68LKGM4xRqR2N{!0Z3i_IM3Ai%luxaclW8JLSxqmix4+0Oim(|LJSyiSSL~cR2m>uVx=#"
    b"m^}Q6EC6DA3xs<UoR_3$?PNi)B~NcukH+iQP`v3Rc?(~>N4gGmlI6q3M)DQ;l^in{BPg<=LKLb4X?^YoNd{GmpCqB({3M5C`e&z$"
    b"rtoDGXcnvr6O`MLEQ6W$p%-1-tYafN5@Jpcz%<J8W$0?nCCEAq{0BZc=BQ#cYkkbEQkH56cP_kFgy1@t+l%~tp;9p|(Aj_rcn>V^"
    b"4}-!9v)xy$nf!}06GNetsL7A@2)MDkC9~Pp#N)0#)83})OXJKk?<ik;$Ji}OD%^L2H3Dp2<T1*-7t{uMo`R6EfB~*kJk=RzCBh~}"
    b"%%Woi_CTR0zSwlCc92-t`qeX5(;*XrV_8Cn36|P>$s|6pn@~O>^k&EGeSsOJ)u5{h{ngr$RH_~oFbc@BfUsKtdmqE0a;E!71F6sg"
    b"x9QdM^r-YfY5Iwag1DKV&UI!5F%r7+naQ?DyzJPlz2nw%07#<{K#3j0j)`|hx&XYL--B9K4PEjkW9xorzi}uf35@SoNwskCD&=Q~"
    b"McgR`mYEMM0R(ABr(Eiyxt)Yt;cD2mpmw}p6+B&;??VO?kMz~}?w246@HC@#UY#lBHhKl^G3u$Ht{ExOW+M+e+^no0(ogQXY#Vox"
    b"nK_XkQR7z0{TLjsrBN4TuT?zyW5`=r&@c#kv-m+PDd2f%rH*=95>qHlr-XL$78O9Qsub}rs+alX`gi)Cg&O)^7TS{2JEu6}J#Bwy"
    b"(cN31>B2nMDG?pN&zK3y?A{^)B5O?h=UlNp(NladRAuYJHE22X<PYp#7JAodvaYPYE5)d<LdzXo1W)P{nynrJQLPm%Q-s0V%sx)D"
    b"b>Ug&f$Pcivwiw1Q8)y{cf@^+_ZVh}iM%tvsqkxaD=>N7@yR}b+W}Bfd=0g_ICXV4Yb1+&&Fd?SDPYx(=hZd)ZY?(?Xg?%hn7@pa"
    b"-MU*yG<P?vr_I%^V?8-B$!K>@&y=uJI?bEOv+HeqjG?a0P!@#4;6cP69B}NibJuyclP*0qH}J0RaB#Z_ykai>rjKPqB4o4#KH>t6"
    b"Drp$m@1B$|fC}X2ZF}uSV%-4mDhKg9hFh_{f)QS|A~*Zdv|V|HcblJHeqO-4-Hn<qDm4%CEhc0z9d@=!^g6-AXRCfGFudnoT&KA4"
    b"$EX;@S^~LG^4<DV;kvBFlEF07t;LxKd?<rh*YVF#>kr%N2-WAz!2(G^@m_}3MNCBKccqI+I~^xpw<xa8oqd_PLOH5{pnyu}V9J@P"
    b"d&+Kd8tRf)MgrgFSd@MLO{c*!Fe=q(((~dM?bm|Vi<}2ts=6NcucGW1e=cL@pRf>1XbL$KdE;W|Orm^uX!3Kp->fby(BQD1anc-X"
    b"P@?Ayo|*%v7QayPVy5bDOpMsWZ>q(KFECsTa81SlrdjZ=kP5^p!rvK&S6(*^u)ULMCB^h62?}m-$zv4coHK-$WzennLl~pgb6(g@"
    b";RwhWv~Zjs;Q~M*7T6psgKePJ1NVJ(UJbxQIK&kzDJfs+JNj;0U$Sj<!SJN|weF~;*so^`Z5s*#Q$X;)IjbfV<ku@|7;JG_ZmorB"
    b"{{3mR>jtk;r0Vw14TUp`6!z`WjJcycdR}t!8A1XNl{h+jLau#2k!l$2w>ZqQ!Q;7%GsCv8Ogu?%qn??8M?0q{8b~V3G1--?qxZqj"
    b"ZFB0F%Rc8}3zW=#Di+cWcZI>j8uw82;OONo9ujuyBX;ivFK)S7Ea&6R7T;ezKtkl8q<7d<Q*}7N$3}<}&`fe$@8R>OK@g61I22rX"
    b"jlvRB)#}sEYt)5K%R{O&&Lj4_?*$4&)mF(+nP#L}?+n~}2Wvjj^GF5-^Xl!m*#&m1&eic!*BY8EvQsO&L7sXjvk)9f7cVd*)Pyy#"
    b"A7<u7pvqS*d0N%wTWV($DNL=?XH_oCfHw^r*(OBpbARiD0^+jS^FLFmkXDv$Zyd@s>dJ29-(;U8yw${F$0@5&A4BC~G8K{KefoH)"
    b"w*UVxhE<(e_zcQC>FeBuF?s5y!XXsJs|<xfHt!ISf{P<7%Ia3{{HEHU6NjV__@8MN`MsnpfpMo?>T@;&ZEOuKTWSd2hdRN%?<mFv"
    b"1QLZ=Ue^_1-^w(~9g6I5bdhuM!*23f6F<^q1Pp0%rWZy!vBz=%4m6&-iBdB1HvHWYkYa3A*sqNcOB-ueu!9yJ)w*!`u1%%DKXbjR"
    b"0&QN)#&NZMe?oD&20YDYKOazs;e;$%TIg1?7uCcKaR4JXB##MLgiHsg>tH0{hj7XjA#uaTM2~A{2{GaRUrAJzf2gi%*N?a5c#CGq"
    b"85Nd~>GpID(NO&(C0)mR=6rt|2f{!zs`6LQ-9a&O$nCXJN4?Ks%=Sv<p@EOEaWYZlq~C8}?_eXpdmC6(z*jKo;LpxM?DJY6Tqfz6"
    b"S!Wsx2#i1h)|zrHc<TAQJkE$`Lkq61UYvHCO+5#%Awzi3Guwva?4mBn8&G0k&kG&@Q`j$l;R`<M-=PKnOTBZKGkhD_XUD7BZ3HO{"
    b"1Ur*lX^|z`81NIh)s)XLIogPekVs!)eeX>jm+Wrf6D7KKOU{U||4YOkX~S#%OH^8R_i)mBLq4Lw=zl((>$yj_onY!sc27jlT^ba%"
    b"a|zf!yuy{^hqRvk9fI~z9@WZA9gM8g-vCATBFz7rX_N`JMX`b22K)_Jgr+^WItvJ&DRv;?%9I8_URP{MpZWOTil&pfoKq&uYeQva"
    b"76I`;wFLj%4tu`FdzT$UVT{>Qy{Bxl%J%-KHN@&HOd_(yW$-N`l2w_cMM^Rq%y2Q`C~D5XMBi{k@(NwRDsi}r_GR}Y{n60}Bz#@L"
    b"4{sAJ%uZyHJk0aYRo;E8wr=mF1kC2xNC+mHAT&3&9y^h7hHr21D8qjCPey4TpgDQ11o1yYj3e8JOY0u7g#jCk8%fF~ce&<<&yZ0g"
    b"&OTK`*nc)y%&%X5@C^wNjouivzNFwNC#wy$BXBn9>F#lEnOG}m^5e{Gw6FtM)pu43RK7WgL8tF5!ve>n-vwzDr09#|(#=m)N~iP9"
    b"NRCDgNpj1569FhoM2PJ5K-IN`PKq3?dcBwtYS9aAT!y=Q_|^OP-|bu8*RE#0yMucg_|iy#MTg4^Yhr8SRu6OE_P2-@laB3kv9;bl"
    b"8jg88*}wq9eB(Vqy79c(gcb!Vf!g_1mdU1JzBrQLqD8UM0;<-FC^tJRvb)~(_N`f!%0AJW60}{Bm%k5GYQX^T&wU9&$c0f4=RZ}C"
    b"fulWrk#<35oX<uE<T=TNA587d*)cCT;5F9urA+4v&0~RL^s;|KfjLW!o3>x$9k{)Ned5|Tq$#C$&}07#{br6T);h^ysZ(RlpZ(xq"
    b"qcC}b_?^)v0EbMyEFS-xTW4|yHE59iUjxW<uFx%x<+{zN^`PSA$dn+6htSyS^00FUgdJ5mYz^=(03;52=xkLTOv_1N&2k)Pq`~|2"
    b"dvM-dKi)#0Ze7@H_2dgDrJLm>wOQ%D%u*BqZf{MuxLwUMMm(XT)X|qWXn8!{sf7pRLlSQq@HO|GUl|rX`si-w+@R=%PRG2C91fg)"
    b"X3#K4e{1W}NYp`sWmzf+FiCfq_TE5Da-W)h*K@q4K`_#?ci(dsSqb_Y^L!T0EbF&eBJ<`PspQQdfmKtmWa)q%>j`Spok^!Atnf(A"
    b"{4Zc4Vkjd#!{A!Pldi>mON>MYUBr9d-pj3%cO5T6xV21VeP~n$yh6l#1%nIL`D|PubesdR#<#qDG=6Kp^dzUhY>)OexDD|TjNe<R"
    b"YxPw0<@Bc*+2|K{RCKlRVc8!pMJ7XMn^o0O9rpI9->Lhq4{;vx1R_sK-<j8t4SQm-xgG)2W2h$?Kf2T~97C0;8cqq3*xy-f0x88}"
    b"Dw@A0DhD}sT!ACx*PzYxYLwd8#N7>wyrjuaxq)wdGE2v|2$0TQ_ArOROwpw-(7npTQx%sJLTjD3U~k&P&1{JOnG&KV;;|b{98umr"
    b"c&W?t$4h+uGs{}mM>`VYL>7?dpexaBS+@qU5-Cc9x>6RpoP`U$NR`&Oz{IQ3CU;#HZ&#G@;}x^oqzJ*$*zLrSw4MQij4BHcwRVlx"
    b"xx&sAMoh>-G>oiHREgQ7w)f}Xt{;mX3@?0q=_e~P2UiGIJch~~$DM!Ym%oFXh8#s2R6<LRyTx{b+ZCS)l2wo0O53u17*h}xnaJjR"
    b"n!eSCU$(|0B}7_mtrBX@AlJGh<Bm^8Rr-*mERo#R>e{bg%0ifAadTLlTOyuO3dC7JDxBM5eoK|~6CAXY*fG~2%XrtbAqAzP7yj*h"
    b"37(KnF9BaUWrfTJ3nhu3tTI~tpOiI5@k?mJ%DA(Sv2LBrPzD*&YyBaP=7Gm#*)}DtCYw^ksIzgAA#_u-V8*HFt>hVHBxg1LG~yE4"
    b"ehyb6>uTGmd=9BYp~OBZ8tgJM*9`8!LV@8-u^pltWxNBnG-M2%6_`h`(=zvB#9%h=kUPkUPiqGyQ|oU=sezqkW^PY&N>lVOG~pO&"
    b"@@MI=RW|yXxMK6)4Kq}}8i^k@GLql|Vmga#n&|eMnDK_H`XF;)(t}rs1xs~XCUQv&=wehy4=_f?%+;;Xg|p`ak0JmV3Y`1OG9!Qu"
    b"-0gvVhd;NqHR`wu^Ijlaaw04Gc~g!d%rFXLJy00ibueMsp@A)vJIbyP>rI3=Cp7raA#l#KFTz}w+p_R@au=_%aO|WrU)=41139~j"
    b"Vy_)XOV2gPM8JHnDMdZE%y!d(LC-_NxraX#X7lEc7O9A7*6f+$d%&$o&~w|%-lqBdB4oN$VBRrX52y4Vs$-B=J0kBz9`Lr*p;9rt"
    b"m3AU&hPt%cVIHUPLx9m~3D=}Uy!`p6uj(^MCPgPB_?~j?UKWD#y(a*~6fO)|^o0uW#S}v_Oia+rLM)$*{xxq-D7(X>u>5xr+hntW"
    b"fL@JgJi;of5|rWRPMS~4lW!iFZTXx`Q=g;Cu)*t*>}6H}000008HZAPuXw_d00H6Y4ujTHX$d7AvBYQl0ssI200dcD"
)


if __name__ == "__main__":
    main()
