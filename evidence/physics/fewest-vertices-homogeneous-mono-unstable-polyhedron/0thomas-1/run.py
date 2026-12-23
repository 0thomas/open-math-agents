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
    return diameter <= 8 or height <= 5 or (height <= 7 and diameter == 9)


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
        cap = fallback_table9(np.maximum(prior9(), middle10()))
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
    if k == 10:
        base = endpoint8(4, R, 0)
        if L:
            base = np.minimum(base, np.maximum(endpoint8(2, R, 0), second8(B, L, 3)))
        return np.maximum(base, bound10(B))
    if k == 9:
        return np.maximum.reduce(
            [endpoint8(3, R, 0), reference10(B)]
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
    if k == 10 and node == -6:
        require(1000 * int(bound10(box)[140]) <= 333 * R, "five step extent")
        return 0
    if k == 10 and type(node) == int and -13 <= node <= -10:
        require(beneath10(box, bands10()[-node - 10]), "inside band")
        return 0
    t, L, M = node
    require(all(type(s) is int for s in (t, L, M)), "test type")
    require(0 <= t <= 40 and M in (30, 62, 122), "angular grid")
    require(
        L == 0 or (L == 24 and k == 2) or (k == 10 and L in (24, 150, 450)),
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
        H = np.maximum(H, np.maximum.reduce([endpoint8(4, R, 0), prior9(), middle10()]))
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
        if 3 * h[0] < R * N:
            return iteration + 1
        new = section_bounds(h, a, b, L, M, False)
        y[-L:] = np.minimum(y[-L:], new)
    raise ValueError("radial test did not close")


def check_four(data):
    early, first, small, main = data
    cap = ceil_div(endpoint8(5, R, 0) * (64 * 333), 27 * 1000)
    require(radial_test((0, 0, 0, 0), fallback_table9(cap)) == 2, "five-step cap")
    trials = [
        radial_band10([(A * 10000, E * 10000), (C * 10000, F * 10000)])
        for A, E, C, F in bands10()
    ]
    require(trials == [4, 6, 13, 5], "radial bands")
    count0 = visit8(10, (-R // 8, 0, R, 2 * R // 3), early)
    require(count0 == 2320, "earliest comparisons")
    count = visit8(9, (0, 0, R, R // 2), first)
    require(count == 119, "previous comparisons")
    h = fallback_table9(prior9())
    require(radial_test(None, h, True, 359, True) == 14, "small extent")
    require(
        radial_test((84 * R // 100, 0, R, 100001 * R // 1000000), h, earlier=True) == 7,
        "near step",
    )
    c = [0, 0, 0, 0]
    certified9(root9(), small, True, c)
    certified9(root9(), main, False, c)
    print("successive marks", trials, count0, count, c)
    require(c == [69, 153, 2707, 3058], "successive mark inventory")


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
    require(easy == 1820 and count == 22 and tests == 175768, "test inventory")
    return 12


def main():
    data = json.loads(lzma.decompress(base64.b85decode(CERTIFICATE)))
    check_heights(data[2])
    check_diameter8(data[3])
    check_two_marks(data[4], data[5])
    check_four(data[6])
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
    b"{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;#BqT|6Kqr=mdrsGQqbs_4}j!KX38`H4C;tyU(SkW|-30B8}j6zw3rIX<J`?QI?4xRU1!V"
    b";k?&?PUY{M>HH8s{YEkR_~QWhRaM<sV=My!WIfIBV~B(tRfd}2cxzr~_J#Op@j@W$9B+Y4>X$goVgKON)i1kQZ%S3*5ihGrp1#+5"
    b"*DSwh4luLHisBLa8F_O}8C5r)F0KrUUFx$qTj?z|EludmMX9q(#mbZmNW^@I3}i&&4S_t1p)$sYd;J~oCI6NV`RcX^*mNG`E^Owa"
    b"Tfe7%1;l&JR(=@!SmhUPbjDIMUdDP6p8iPDMoJkNHg)PrqJ4AeprCB}jC#Z?NQY=Zg#LcY;;G-;CquurKiw{F)CFKXX~q$#GNflZ"
    b"_1t06xJkHl-IS9RP6+$RkLYiq1F53|UNe3W>H7|oj%z*OQu?zdXBOss<x(7q88r9GnNEZ%OFzC-rcjHiBAD;B|J_@<lqQ=hdh>lL"
    b"ta~?x)AWV!y|Bk|V+r(PzlHlq{21~#T>Z=R+P=&Q-mL;x)~*5Ek$oCA38XYu)^=eH@z&i5D-5RetdQu>JyYblf}n~OXvOC_V)yOK"
    b"SWaFVPJhZN;i?pQ?x~oswOysAF9yIdomUs-r+v6BqJm`O-rVrJb*fM2i9VtsGI^o9{nk&og|J++sBfvqL!BbePT9@_7YjBn)1rZU"
    b";c3KQI7rcokc-iO^Iux5x#Jc%r08h3r-I172Vx`&btvjNz`K*U9lVeMyvKrtaMh_k&g;-IfZVeYDc<$V_%wyDRyr5p$Qr&3KU6Q?"
    b"ZQ`!d7TS_0-GL<c3m6hI&63c&_I(2)<U+Q79z1#xJ9cMGK1bWjAM6X?{?g)U!jjc3k;=EjaWOI5V*toFV5t5-$7(0az??2nXWpdq"
    b"@X51wQzpjiEOJs=p9H8$&#Pb~U9SVcKH1Iswzv6}Y_INJSy!&*%R{Kvv9KGUJI|hp@Z+e{G?JH!;Hxf1z;_HMi8yNVgPzih9dGUk"
    b"NkY^v%5fn7HEzk`%v2Br!d7-Qrj{UIqTcs;_BGbANZ5xVPW@DZ4HOmHS-UqC(nW-pf_cAeM>v5TZ?38ytTSx#TcT?_0R=nfb}~n="
    b"vcrFyJO2i4Qyk~DnKV5V$WkOgrU^JA#V-Q^BCyF(ewQ|hLMN<7!(7$946o&&9{|>gMTiP{<kPQ0uHaBcw}n=~2`f|CVaGAD<Mg4A"
    b"^+G__sJyoG+}&Ws8#<_4^YX<|Pj2u%fW~J#^<E^v@9pH{efvyOTI|D-?nsA}Ltr+>XpWpDF?1C|*BO-JViwSg?xu6_@^a-a&jp-Z"
    b"6~K1FVqs`ERE{;Tl;rVZn-#oHz(y?%6ZVst*A7^Bgk4~QbHe_UU%%{F|91g^n|7_v7#^}bkW;Ee#I>)%o2hI=D+fn)9MNyma`!Oj"
    b">jc;}t}g<r+Iqb0D|F&?%U=vbx!=^U$_Ro-De-{>s4I|0*K5On6|+#JT?V3oT7ahh>al+B+CNEeNJoGeM)%Xx_Xt`Et1t7Fnyy;%"
    b"Xftgz3nf7#WOhwcIFPT}M=A=xD1gkm<78H^%+6jPq^b!-1X13U0AG+6)#`NI+L#o;z;6mkGGJvdxNsgrO#kfpxWtNU)oodSJ~+Vv"
    b"L33)G%7k$Pw}z~`2_0;kJNBXH6>dlMfw;}w_?yPZf;gWAVNfEIZK>o6PhJ8ak6@&{*Xz<r?MRys5d=fXIf1q|GpwyKR)vo)78D=y"
    b"fiNfd(E+4eox|y{?vcox8*yf?J@;`JJZ;msH@2eB{ln$0jV4A$X8tK_;{m+*N;>L*Az~;5S9rpMPMpz(v_#)0vdY)a{ML43Z2ea="
    b"BZ0_seNTLFDe>B&?77*bGNeuVeeR7_%wc`M!19z^=Kh1DzCtNpeEWEkU<wCE+Czr2bG^TSqSM5HE9^`ybrxdUS&E&7@Zm5~Hp99x"
    b"tIL!p^bJE;ifi~t%f~(ym2Mu>Gb(0RH~rK*pZpON{l*i4W*p>fVwgh=wWP*89ut%Y!(7zo<$Y+PXl9bqu5{IhZI`t#c^)im({JJ5"
    b"K<(borr}|4i>+W<Z^+EaBK~52T_wSm?8mMHblZ8btq!bkKH^u41sjcRUnJ>%^Qo6z(KvbHj4XNcRi4faeuB!;?RdJy6|-t~R45#&"
    b"BEFe<Mg@6N(e6Z}G2#ay=4Cw6C9M`kco1mlRt+=1<t@Zlrm#9i&qe}VF^7ujbX=7Z3|<3+>AnON%;yM&FTyjXH3|B5^N1bxHXZWO"
    b"<_G~bBz1FAGvyDl{q7l|dgwtM(5|R}XNia4WHM@fMO>+9pF@5zBUpJ4jox_=QOa$2Z+0;4gVZVf6G4s7p~)~0YRn8qixdr+Wv``5"
    b"B+|s>=MDO50tgQ6kz1#yK>c172nHCg?>6+ujjr8qLF0POOhZa&D3mpRILGCVj-2+r9Tef1h)!S_xVF$Wu`qt|Oe3->0-hvpU#H2="
    b"(9t#XdywJ|RDRB2WG+r~doc$48syp3bkoo#aFI~b&&-ioPaz=ITfbn?iOaP_T6|dA`TVKez*Oemzn1s?Hsj0m>%G_Uh7kM1b^fv2"
    b"C2!;kFf+IC*cyzcZQN7<dJtg&mK%eN;oigW=^v|kEubcNavY2@TfEvBk4KhFZU~xpR~SsQjl%o{-9uY}z~>aingkB1`4&&p>(nAL"
    b"?#`MzZ0r)H0FXY!SWgCX%Sz7f?77%IG|XwTj|3V*X-n$XZ}rNk-&;%0^@q$nSLP%qqr%C{`hL*JUxhn2+S~iAy*Vai1)ny)gwG%}"
    b"hE_Uo-$Kdfcc2%*u&u&`9y<Eb%g`jU(^`m;b+@A~;0@>&KiGMEe`~I@#;f`*j8hhaCvUJg7XY{=fG(eQq@(piT;hglMJRMrzXKD9"
    b"y-L44x$3Kk#b!yl&mPn`z?19claq?h#hY>yc3RqcXVQ2eA+Mh)V+$-7N;?LAAbfoa;|6f1eQa4uip()VfEmBP+<jB7;DcOMQxlFB"
    b"E}+7^_C+#O=7^uf07=_y7osgCKZ0madv}^rU=i886WZc6F$_72PK>W$F>ad6?KrBqWQ2tZo3B^KDG_1U78uCKnQkUG6R28giFU;="
    b"3rWvM^1)JeXe+PQrZLfycY2o$OUli<Hxho}N>g<>l+R?-4Uy&zL<co2W6&S}1l5#-2#qfJ;uISo?l&L&jw+XABq}_&NeNM5=v;x<"
    b"9ZsF05-nS0#s_WfPvk^tIOW4bx(gSU=eH^26w87MjXZmcIv`JHZ9#YF%)wzspmfR`f%jkNPmz~KzwIKLkw*Hw-~@D@N(;V#UQ6YU"
    b"S<S%CH8}84G4MBtLQs;Y$cxr5Yl$uq#Pm*zj+Re48vl&ny#vhkaQMzQ@>8uq-{{liYhE9ODtZ|fcl|l}T+rD8)Gu#Wk3y5a=T}`a"
    b"gc|H-haGZL!O8lbVE|#M8Xvohe=|rIDt8(Y8<dUT_i{c3@7-$KDNJ~NV@=zIGp5R(i!RzVd%~CR-NhE2A}wurPc}v}K<1?D_E`n<"
    b"ECvS+mUOZ3loFseX=tf0*nBb?gR_JMsGRD;>RRoCxd4nzo%|aW!))O*`I*z4`QfelH34>EjU?fMNr~vzk@iL=9}UVXwYtzXYiM&%"
    b"D$PyCGcO_h4%L7<c0cZ|M$XiixtY`c-T3~-vLAO=TAO!9&LXkagZ=wOmN+YssEc@YK*{5D7A(5g3K&*`n~-p!c<>IKgzYQiF*UT6"
    b"u>q>WS@{R`WJ=^Q+a@}hN3!8iMlZVTz>UeCjZJ;P*T0!#hByR~iw4&`ux@lf0;k=T1vBUtpiy~MIK_I2^S`PoU&^9CBzQWx&Y&fO"
    b"0N@#{n{U*sBIecwQS`(tGJ@8MnX5)F$<7QH5=9j5gMQOlj;($6!-{Myr_aOsbWlQ$qQ`zsqAKi(tg;BdwJmN-l4+<M?HC3NY%s7U"
    b"rAnG0d_CTjhWJ9obv?HT$Ty3R>Zr!&>Akti1<kEN6Iyw<)i#bz9$8RQD$8RNMD_PxR?Pr_5-&VH)#Zsp)d~36SyJ@qYPQy}I8qmh"
    b"ijx!|hx_^Glj6J?D5!O3KEU@2!$u|~eOX)WJQR0u+R@Nm%67=HJ2Z7=_RIYqTKjCMh-+Q1vyhZefbr<qt!AUXQ2&IWj+}FL6v*+l"
    b"4ueG5K4c24XUqqfy|H;Yu3<#?KKw+V;aM`ArQEbA{eIWqw`Oh&;E9mITCheWmHA$^Z@oT<z1e?Fu4b?G9my*^e_qY!l1dn|Wr({^"
    b"NyU|{pYh_x`eRytDAW<p-ti7hQHL^Y8mR6L(S0z*tEh3>umb+bpIr%C$S5Y}C>rg4oCw){S0#*Xy8wg`z4hYgWMXvdI|KZ#8&H|-"
    b"@Z(#%rrq?HXUtFk2lwq6slXJqC{}kz#@+i0%$3n^Nn-O~kLYo=k$~}1ym^(UAxY3o>M*I$dF+S8R@;p4iS-vfx@-l>uDG$pNnMis"
    b"dN=*~S{8x!D8vvgiZ$ci2-cNmp1^eiTtg`np{dh|H4CUoER7jD(Ip~N1#`9IrTHbdIAAmTycH2Fy-@oJd7Y6Q*F5jnM0cU-Ax?#j"
    b"S<J3_JS`TtbZ(F9Jn3PqOFcuZdwx-W;$&4jlb&dL0ld<nVabfgq3uJ%%JS<!FniPrCg=xy#7<gL(1`$EC@{)cv>U8H5juSGBL-%;"
    b"|03vAF(gw6c1HmlGU&X(YLC7-mj<RD&q1*xN2A=KK@*>U;R#6!-}{WA>)oZfE;FyjaUheO$YikpG7=aDlj<$>k^~Yxdf)n<1T$?!"
    b"3g{%CwLa{BYKA3W5#J#;@VW24)506rI7XpcXWAhW);ir5@VX#hGAmevNq9JaBO>m>a<LL>y6IT5IRsPbAK~9wt9{6nPZ1C02&hfm"
    b"1+Kwqes8$f(54_gk!iO3hMPp5ke-GX-+65Rzrt=yQm_^C2S}mi+3`TD)4L(gSXu>i4tg1yJ+c+pC7=n`M<uBwDOVi9yRzRtDU33P"
    b"XtD2Y3?;sk37i?-3RtSe+7<_|s}DX-`w`rTx5TKqDxnHdbRImUtI6#X^;s=zr9Vkl`I<*60r0Tig?R>TthHkk88#Clwm@#uP3?Si"
    b"6Dvtj9OZ);F(;ocqh8e=(0E>TmBiRusaHRy=i;q0U@{4~gf8-I)h2El4`}Of`o9O1wy=f90dBBs(T?Opqkii9G_T&rg-z*;5HEi%"
    b"#A#g#Uakayd)v3~Cf_(;C~=~*wpi3F1;U;@#F_9@v)ecVfI!Rx3kFukD+Sryu=yCqhyW^#NJp@#)^l6XkjxO)v^XD=WWsW&%1o86"
    b"Zul|QUe!539XgcpX5JY!X@P~7#4q4+50|VP2pIr`k0)5p9pCslk&0J>Afq!|J3~1uB%kwb+g(w@Dp8L9>S$Hy^dimmjs}XY8Ugr<"
    b"S&Uuq8Nzb^;&jVFnpI!d=7kjPM!s8##%2GEPQ`va)A>wmZ|L;NYGjeYZoxV<SSPDZon;vD3pTp@kkFaia^&JV%JbON>CV^<!3}xB"
    b"X9MW&`%N}Mh;o^s$Y~!iZ!<7a6TEr*o`fq2Sh!x97ny`npBPiJHB36h=q$`CeWg}N-I8yhD~7lsG(`wLQQl!mGJQj4;0e8#-ji$A"
    b"So$Z<yX$6R6M5X6QLYc-80-$#ZR1~R>lQm*AtpO)S)SRU8fx@PIT4{XxPQoCk-n+--<B|0=PB0rDT>;I>VJ2iO6w5BwHSHhU~%?c"
    b"SNK{(+nTA5Ad1m0CFb(zV4G_L|7NqfYBb@2n$S!dx)@j{^Eb~RRX8vNAS_fR@{4ez7ke^lY7j;u{3WLWJ{&zy0c!Bi3n*9BBit7U"
    b"to3fZR4yG`em|{D0Bngrlz@{<eY+`&sk_ZY6aBs0aQHNKo^W!<(=2MMKiyKWtw-;w@wc@B;$Ur%aN|!KKYbqk63JVIX?1M*Ww0j_"
    b"$a!Mr;Tu?8mY#*Dt<jZk0x#6zY*r?aMkw(H8(KWSX@bsiYtX5iF)TRE74^fH%HD!>O4C_L7zoDF=ax=be25(_t##;7s!0{_C=Q1!"
    b"&(n2B`lXd@l>7^C`={}@Sj!ABxAv+PyR}pN@#aAJ9bAS9|J+FA$h;|<NIs`Mb$%3t$@IAiTPjo4GEv}*j#3pfS_@`scVIhbqh`2Y"
    b"t6~3HGIE>X4hXRjD%c4*7PVw%EF)I#bm++<kBd^nb=^W+WFv3qng8BP_?5)}?|)2p?Z}Qs7{`6UbBqa;s0?c?0txmaM$j`&oERP@"
    b"6mxOM;nwn4eIoB+uFliZv{0TE!0>CIx-H;(>?lh%2hrP@Fdpz$Rx}_^ph6xM%}6XOXb8anHGO>{j@ZG(s}mmz%g}!LE}vBl5L)qk"
    b"9hnSCN=&N%|5P|7(pq94<=@sm-R<LUhSY?~i%ScG2P2h?#9ongU;L8COKpM6gS2*DC+Z0|Z%w->t(>oufUcSU5$X=dG5}ZR?NiW<"
    b"nnDX3?OvcJhx&5lTDnpn(bm&)5i)!S49RiB-lgAsDX{Dll2B}TOrO>y-RUf{70f9a!Geh=ONm#@d1$$xWQLB22kT*+VFRcmy=iT>"
    b"(wkhqpg=n19Y_ZnFn#v5mUOtI$H+DNu69nqnqz(<_h0vCZ-wW9hLXXDXJTxThXK%;QN+1SME4XiyjZxffo=&;-WqKa^ne{195D)V"
    b"_?t({rpjN}t?SKkfino46SK+vmI%$hlMv|fclf%CVwo^o+KLgkkJj$b<{%BS>P_ct^<i_x5)ajXQv%h~IuFZkzvXc!@N*k|j7*e0"
    b"Rw8#)c(25HEO<~`3;wQG`8=%Lr!6AWi@jUtXnB5UHE39|SuiqU@^~s4c78nTY*ATX4m~SfDg?x2XZK9G$`+cy>MKV(C6bKSX)YTa"
    b"Pvbx&c0{0NrtdxF@Cv3|1-tR!lxd1QBKXp32Z4m8m)XGb`hTNyROGR)FKYeYEw@Li%@(eGbmmbi<OS#pAzY4OUj%0Ru7Uh_dU%fB"
    b"-)8PI$w-h?7Q8nt<?S4i0bPcbY!ENS69O}y9qwR^+MX_(NqT)MMto~JW-$D3l8G69V&)VWjtv-)^)=a(aBX*$(FcVRWjnzJoNA#K"
    b"BRZHG?mR|H*m>7IGJ@8gr$98QXa{PjxZrNcLA7Xi45{6#k>wD@1kvQ<%toTl0fEoo4lNEFR`!8t%6ykdHkVwG;|A_!CdH}_)jyAB"
    b"rm+8upbmdf<_u1cc@t!@?0Uy@3<v8m962YdrvhQg3ft^y#GPCC1?p@o9HUtCg@LnQ5jLQ#;C%K^ZfJy?Si-pVxRLDGaJR#B<bGZ$"
    b"Yc9nm*xp;)jqLto_`}y@wqyrsqSMM33MAw#EQEq@U<^lnpko##KK0kA<zjWnfDi~m9bvL!L9=J_>Xg+DWaf}w*sh+*&>f6Qh*p5r"
    b"S<Zun-3HrR{)=qUF>!13YVwUO!U_4Tg{-S~6BYhyJh<(bGodH$@?Pka+4kLC-epu8M*CZVJmvsqZ*Q+JB=2={5w&SxIFtXEp#loo"
    b"WpU0p*JIr<kw=-z@)-55^hE#GchXn1nG+!H6vlarxV3Khec@ZoD%vTkXOF}DEC6m?vY$hnxDeI4lgeO?BXuaBf~V%D2kHH9B@`W#"
    b"72O4X5l=}OE0BhL)#Xos!UI1I?fB*gCy-$brkw-(I`~<oK*@j#dgr;(V5cb)K2eVc96*TcR@YUzNXh{9y2wy<9tc1Iwn!6N%uxv)"
    b"UWi>tmmTGxzHTa7f4tZO$pgsF0~Q4jQ<)-b?s(o^>+p(F+gF5iWT}ffT(OTbDN+ztk(cwUcnPSZ%n@|;ylNTc(T@K2U4qo3lbr$H"
    b"$%^0)tqzQ5nJ?@|yzWRq6$r-D=E$WD3TsB}SVNh5aS~1@Lb3src;CZPy*{Y`6NY^JmnEF&q-Zo1SjyJo{hv;YJFtfqqb>I8=rN#Q"
    b"_?-JGAH@}?aAoXFIag8*nP40?mn{F&aJT&Gx(!H;M$yDnm(|0I#<psqLJ1f7(>KjvAtbtLDed7^z+FgFI{qLhV&iKetprG-sMV@4"
    b"RmO^M5I;dNhC5nBEi>Y$1Z_|WZ2A(gv;nM!4AMCY{scUvG9hEo34FY-Yj%zYUb${{v*P1tChSBW*!j`#ISEqV-kBs|;j|!NlPsN5"
    b"0jZD9`Q50wYH%fBq)t)L&ROK*NuZs(SU4bv@-bVk_JJv>5BlJk)i{@c$=V->mCI3o<2%yKx^$~TMSU$Qkr!KU-jC6AM&b}$_@Z)F"
    b"#!D0g2WvQcE|Q(mzWso30KIWVX$tqq%SI&_`yINzkoY^wQsCKA2$6LFvqs2v>X*H`j^-rBmS@0;&H6Vg4s2eIbgtI`P*f^Z`n@zM"
    b"YjlY&XYCS!;_-QHDF^<tF+7i(J-UMzLr^815>v1HQjd;2RHTS{MA-zh`{H3n;{zes)VM<PF2EL-wiF>XXA;s8x!tY7RW=d?`BS%H"
    b"5r#^Zat1jT$N|pEQa&UR6OiEBr@?j-fyU$~6WhG3i@d$IaCvdmGz``TASXxUz%$HzD^^%Y>fp<k7(*wg@QTEF=2EAnS@q}*h!qv1"
    b"a@qbq(yynpWbRP}#YN99l<Hjm?}<D=+pN;>M?qL4{1&Xtf4pf@Y~PNdSa(K{G{D`Ir+p4?sw~UU!Hg}XL6%|c;oG50HqI=rgr1F0"
    b"`Ch)^`AUwDZ?Jg_nEikyu!~lFx5)bP!J#@Td$|1){kSAT9MB{{8d%sVmUIp8OFph*<~9`^`+Up+y~p06k9Uttb&wKNEBNog&Qg?)"
    b"UvHzu@?em+lxIA(h)n}u@lZe;kfQF*-y0i2Ct7rEDWE5P@`tkFL8s~i2>!CSz#yuj{y^8r&MJs_Or)v+`w8NG|GeJ%WBF<N*?p<|"
    b"WI`}BB(dourz>0N8QoibN)YZ)S0J(5WjNK7xrf}Vh_1sB${4ZA%vmE-*_kS`eFx-ZZ<mA{Sa3{5*2}aHv;bz-WuT&XYPTQTSMtQq"
    b"iKZ7_y4DU})Uk`Oy3s7)tKCN1e`#4+nkftGQ}xCP<65xRr$RoI{&DRWw5vsVaCVf8gTlp25f~;ok3E!|DOere*G6yerDXwm?c~q2"
    b"8!-tSnI4fM2w0B7(J+ByoRNyPRq%&ET|sKZpg`N9n^)HP^gGk&mlDtVBHlcW8$yna+b|nKipnN&SJZdtcd<@A&IjL}N1+r9zPJan"
    b"5?Eib4LrpLma5$ov-DjROn~QgY_f~coHKZi-sqC+`+F|kprWWG>LJ@W{mJh3)!=!CF(>|<C+0snzIoR3+aB$cDB=Q#VJdW!YB_8W"
    b"JmbI<The5umG>yHQKUp3XIvJOF?)tEq4vO;+X3eKT^JzJf^B$;{g?|5?bnY8w(va`uzFk*PnNA<t2<ThXaGZnDq${%ugkthu(C#7"
    b"x&J&8=<4;D-Pbe>w2j>6DGb;#=X5dd01yVi=Pu(Nf9-Hw#9(v2JY?^kA)7McBG{FST^f&e3x5E%{5pe2LE!(!ANlNi(6bPadaW@k"
    b"AvfBWt(Znga`JKo=gbGm99z&rou_87x@@)k)mc=`7#ROFNJ~YF>|qT8(xx3OXLPg+l>X@Hg|@t$n+x8G|9)!~-ArO<qT*aa!MMf6"
    b"Xv91FY7EI6rB4pur;}tU05&2oaNg@ipWQF};>0Gi&kF<p5R<9z{x(3Lg+YdHR5yC&h72T6M${_+l@HKUzCg2vbr1O3GYH&{ZBIf-"
    b"K-Y=-xhHVQY4fB+G2v%4ZV}>53pCu!MFfIf;gCiFfTmD0FO3t6*kCDUmyE8-$5Imeub#C67RPDx6HVRca2PJXd^p(T!o`YCpywJu"
    b"-c#A*h))tt@xV`AUsWM@G90H_ys*{Am4d<aGQ@|xh9Q|wR(_Y^H7bC3#A+?*l7GGA;~uW<GoVLJsbjIQ%2^T!np>5iz%ewCC4-f}"
    b"V-<>S=Mk=xL%EXbW9_vM91LAnfCK>T@)7<yLBvZ&J)(_^CHr6pU=iv`XwvvZCCob<-X_xfBaHmfTT|J^jQqx>tQ35zLJIX;Cyd?s"
    b"=`N8QpBdF^`avS*i}7!Q>lGVwCz%gE{)62fp((GzOY@m$oD*kA6<abL9iI7tvF>Ih>#{`Ea6#9`ka=T25;a7(X@Awxp0?esV^ig9"
    b"!UREnW|2k@0HyLgY;lP`IE$Y!#v)aAwCAu4o&(oDV8JC^DL@a3mowjjr#RZ+e$ZvebXPsH{0O*fyQcxgfw!xnV-YD<dBuIS>#wHi"
    b"ST-VM4jmAo&#$E*nxCUB<J=fIT%zHO+L4&|%O9K_cA2E-Egwz7UtQJurwjvNrykz)6U2WDR>9M=;Bk=cMa2n}4kd^i*!o@KpbD!S"
    b"t##E@qY)sOGw?p9312W?c4?)kd(&odwL)y(Pmitny}YHVoK`BmRHaO%mIOkLkU~|Hp9qnV`SGz<ZTvj!*Tr*0kG}^ARm=6upo`({"
    b"IzQba<h%&I;^r$%G>Pt-cq0|71wbKGN}lBJn&Fi3cjYD_zFf50^|oWv3$M;$gzYU{R6m)m6x*^TPa3-6#EL`5#lgI0HDn8>aj&!~"
    b"nQ8A1cy{0MvA(g%(_iECm#*3UGK1yP(#aus<<7?)=*3?RU|PdTHJr$nQ){ct$}X7o^&}${c9!!oEd^Xznk_mnkRE@&zfR`-WSfSO"
    b"<5*HotqAp!NN`xxe7g~CB|#1$iVsZ_0kKEOAgNuL4^=cnK|9G?Wfx}dc>27F9WRD@!z|)C5XBp*tzBJe&pZTmE126Afy1YwuCh(k"
    b"h81nGxd?b|{5MF#Itf8!MO06(X)QXX9BZwrdVTn!gD062Xfoq5=w5rW>Ix<Ib3Vu@kw1{SDbVwMCB`3E+B`~R-CVbZuKcc9aquE3"
    b"nVDef4F4=qmL2S5XXxX;byEKn0~3efh)2&BG3Zd3)tBo~0|qYM(NHV*s`4Buj;1}nE3{6A{Wrn~N`fQgs#OSiRq0fu#c~~6Juc4S"
    b"^>dB_?tTXFD>d?gj~_IlD{5}gLx_}6a2*7ivd`-*xlVfq$Gppo^5Oscu=m~rAO$(PB|1)GW<*DNLo5v>X?<b`jaJLf7V}Oq^X$qj"
    b"BRi!Ij@79k#Z{fO3c!rH-&$xvHXo2JyC#h|2b%L)9GBe-EVh0KX?xUid;~yMADR-u{)Q047{n&dQGZ9SE}S*(O)YS1vK5hEzwnQP"
    b"(ynud3SOGP-=^@YPv=Dk5nFi5I!gq|Ibl2?Lbx6>+H+9s`tct=A$za)QE7jn6T@|jB<F4^Tc@qyYgvqII4F|Hx<wqXwIMeL*sh(Y"
    b"ot-x>jGs9~x45wzur{H1FDA?RQ?LiLsvc)dA(=faUm*=IrzYhE5D&VOya;#-c!3tlbAloGSKg57r2Vx&Y4L%tHJmn4{=syF&fSyZ"
    b"cZSEPXA|KYAcYuTpPZZc>cki{kdNn@C(4X`J<=P<Nk>FsgLOr@@%BL2oLgkchF;yd#S)^FN2Tsxh96yfedh2LXo&>*I&$(7j&ZW#"
    b"-SCGFj}KC3f22|sh_d}#thGhYxj4nujaOv(#JFa$s7x2o!;7cfuZ)hWcM!>4Z*DzqPoz@k3IdY>+fR4%sUG07kdI@V9~A&66vZpo"
    b"*6~ah`+k>mI#U}WD3(R53^&ecL}%Dv1;|DSR5=c*|CwoSIddmC;`$8J!Pj+Y&2+Na#vogulvs`I7@2bs3a#1X`krD?I+#EM#9kS_"
    b"!S?tSWv)Gv`OM^<@jG@QH%pVw=+Kh_!S!gePK#FvdN8K>`OF&7(;|dRU~=!rckkKFr8&mXZ%_jI20aaW!{LP6&NrXi&GXov`d$hL"
    b"`qdqm_0G~fM{aNK3?O)zRzNuiw4V>*acC?hK!%mo%ETj<X>~?QN+wFpE$eh)vpYM)v;X~-L?x~G|3ht#GYqb{WJ(7czr2px6-$>0"
    b"M5J>T8v%JjvTc&d{K~YwYT$i9@eE9I3Dr>7@B?e4z3<6?Bc0NRJ{#hN{(-X{Z2`kAX1Mi)zSO~~D}T*yWv<yblhoNTX%#Mq*RWsv"
    b"=g(2=Rb6>Z@s7!8z;1eUKH(*4pnDC;e>8lBZM`)a(Q58qTat%Phb$5evL2iH)g#B2AJ|k|BJ$KuJO0^Jg%)y2B@1V2ncpT9nno!c"
    b"L>${U^oER?3NRy3(T7=`C0Z)4Chu8OIlfYLw;%^-gk!R@diuR$yTh{`M$ZU&G+L(3V-ir{C)WtXe#Gx8Nf|U|8x$6K-5;u!fKk;4"
    b"@>*dlDcz*lSZ^mq<WMFIqu<oWgz8|xw@;k3i^x;M(KuiUrAjn>ncPC`$ZKe~mzIwCm5nW9nIui1yJRM)eEwR+;h{5~EG+xqY-=V0"
    b"0i~`OzZXO^qLM_xasQ}e1bUi$|5dx(<VIX&!4)cQiDcGd-Z{pDSMjnwfEmpmKW$AzBJd{m>AAVQ?5J5x`fi6vYVoNV@>(KS#iXME"
    b"xj2ZQs?84qwje^7Q=3Ur##6@h^8iHM(7=yS*u23j>FyB*xm4n7wpTPJFl6=wcpN@4+lS)fpb0l6y|u(arVz=av5F{cdze>!KHQ-*"
    b")#M3h&ei}RL3y7#$~^WB#U|-RRo1j(mY9Gqx#gDFWW%cTBWHCVRw1nBi={roe?=yK&-|9r;MhAK->q7N+@Yy5GYXgPDXWO&!g&%s"
    b"%p)BzvOf?J$)(kGCE2`}I`36ZPtOobWciCinCyQhIX5yLvu`0>ZH(^xTz;-M7B>PM4F{s>?aY(7x1w01ATBG1#y^t9RxVfDjm9h|"
    b"HrB4v4QX91imT#P2&$$V#yHu)3(FS3$2$lM@3Nb_x=#&T+S<5N`u~#+NB|@Xx7}g6W>HMI&irIZv}qvsQqbGU4J%nkkT-UJ*aN+F"
    b"<-`IMV{{(nTn?{}Z4RXx@T!0v36B3=8XRVo{3tHxD1%1E3e{3G2%-aC<F9?UFy|;1L2}NAdzZ_+g3_NH2I$DAzp3DNjF+=pXDkua"
    b"qYtlxk#)#rH=w>8l-l}7ZNPrL%;lS?#jXC}eeihUecb3t-lHt3n$g0m&6Ti@$>MK5gni}{?V%6yYv30e8wltmnBWt4;tNFJ?U0fA"
    b"8?X}ckG&u)0Z7P$y>=3Hwl^+7`|Qw@Jcb_o7*J#ts9I?YwanWJ12|aOX{H%P<7800VCYet_7x*zJ;ZcKT@0L;!aCVoHW0dr-su1g"
    b"Vqblx)@D@sXw33mF<}@hATEVC5`9va1^!cEzP1_eGUw_+*~5*B6vyfVcBFUrGjLz9<&VbOQnTI**;Tjn8Z{U(=7OTJ(F=6!<~o`l"
    b"A@5*}T{lyR4MvS(2oe(~pOuYahd3T(+3w!7zZEd>I7W^>o^UlisnH`UG26dL8`z;nN=Yc}0ykZfAdL01xR%1oP9EGy??=E>5DPBy"
    b"EzrycMERtTB}a9nAi{1Gcojf^oO08G@}3-XU8PNFiQnU)d62sS2L9mnk5GS4s3y*(`9xc;V^>W!Go>pWD`U0gX~4VKmfKbJseYUl"
    b"SZgN=%c`IVIQ`<P6WprmnL;00?l?pwW<d7Wk|YMIb&<tBT<y8cJ^19r(5yu+Vg(LhW!Ga7wm3!cF$mz@Z{+ZDxP%AsvDia6#X=<>"
    b"HW&I}hlQ0JPnjV#hEaOn3Piu6=Rf!u=_Q+=Fa0XZ!MTjlU$yHt`?Y$cB+`0UR<QXPz4<lxusdT43`O0w<I<t-H=XFZ2OSBdVBOWn"
    b"_bCW-&Rz<aRMz|ezjx1HisGjvA-<>Z)Cf9FKur=27ZS<dpC;WZ<~#&Wb)((EhV{}YTDY146(sdFdSBcq+PZJ`VqC}vVYU|IETY`{"
    b"Q*9;TIlH>VDOoH;yx<PH7yRuPn^n(>G%Px5MvT4#FETq+faHW46wwr1Q^UZsq(Z!CUjq6UDsGi^|H>VpA+5p_352tbMap^;XZf{Y"
    b"AQP#mH3{R3XfOeD$rp%wp*Z^y>{gn61s^{Nj{I|)u8`9=!+ALlqjL%@g0kjX+sL>pfbLBio*Mn%gYE~GUod@wYK89RcgY@pSsmGK"
    b"#Eo(`z91uzzh}44xwOX>Gq(oCLlwf#xEIeTS9mimZD=S>>^s^63*aBc`gr|WO&&NrWgI!lMdDk~TpJ4nufa^Ce1pyl1_Hx$gmc5b"
    b"h@xr9TaPnA)DQ;l)gJ8x_wByc&FOOt4u~ej@pRnfV-U-tA!g5ZQ+xn7lcG+qS~b<R$Eo@~awk8utaV7<4r53qota&X0@xFCn^xWi"
    b"eDQ*@_bLd)s?M}jD8|puk#*)E8Fvi>_Y*ht%x<goYswklq<lF^2H8{6g@yJ8f0&oZgQMHABYxQcgN&guv$9QV56-!U{SJDWWtOEO"
    b"ND_II_v<CIa6z}S&<|iQp*hytgyJg>Zj@7~xp!o!{#=NVj7hRH&5A+_hwp9s?1?Z`TrFVq4z|ANNM98{{uTjsEzj?FbFo?ZeVG78"
    b"T|}-iR~yH>pfuIIxgEdtsH^Sakw5<PpiXdM7rD|~H2%V2*nGi-X!Lg?o%Rtp`M3)ZX-k@6j;tEu5+GB6*m@wr;+{k*nzt&wKPc!1"
    b"aQQ3y4<xv;OD~@tg!M34Ej`Q)Jh^xeu9&Uo`G+zG!X0&j>rHnY(F#+HJ>+mP2n?Ei6Mney>SMgs?m=nX>lShW*Xzz4b83(dzae(+"
    b"!=w0^H5Dd&Ah|g$gN$QtZezu5I!W?kEkn5i9$o!s7h<m#{Y+}66(S71?SM)1)LWj_Q=7ybe4=zhPM0$5>-U?y4sJ;Lb&v~?9Cg~Y"
    b"E^o<jN~-mz6hPRi8t7kU`a}Cbw066A2#K4ojhnD63zP4<{QVZfVRRGP%#dLBBVN!$DSo<;^iayZT=pDHv9(`7Tg`zOj&9v>bPCwY"
    b"7dsX}VeUV$*c(1~S1#Ycx{+IP^-uncp$+RCl7A2kQrrKU&;m96xCjrU1S<jDJs1U}PL!c4p*^ZF(dTC{64zRlmiD?Qx2N1DnC#h{"
    b"4ttA+KYn^M6vA~GcdyFV9BZ;3L}`3%f)RSUszf<`o&iM7v`T7NL+7_ik?Q&RL-x|65aaKr6&J5@m)o>p_>5Qn)p??JK~7wYoB#J-"
    b"sO8SdT(0Y4P;5VgT;sZU#*yynuaI=Y^i;~w9mA_V!l3N$c8#V%P@1=Ah{2e<%JafLz@=UljZR_DXChw0u?Gck4tc0^k0C0F8{kIl"
    b"vH7T{LG0{J`*yB+^sn79zI7d4w4(3g(y6&T0#j3YhhWv9u1yyNxAp4HvU|)xGl(Fn=1GwVekpE%6cR57WCI$ij}hdx0P;v-)HhY("
    b"h7MRp8_fh+>2#eDG#={gv7XG-7SH`<`J#M+Arx;#H&hlLo5r)ksP~&xjR@+c4te0WAf=A1NCEW_#UkyGH1^;qmB6~qOtj<@35$lf"
    b"UArb?O{iF0^3UG|Juzu3US}k)o^Os<2Efv2*W&jyTD&u?eq<+k80S*NK~`|kOmLDi*Lq$KNR3-XtBBKV9BTD7q3RqIpsnyRF?jl>"
    b"a@TDHK#|hsI-EfJiMY0kEP0)Ng?4|OX_g(Tc=bF54y*~^DmCCm<S3BT@W=<p-vCH*ik4i#+>4nE%y>i{m;N(VTh|M)kot0W<}evp"
    b"M3nJ^c?<vP<k#c`hjw(02$}Te_3%BIvSvdxXI1IGtYn><%X)H=+;EL=8#4b>{%M0U=CIhT#&sbT)+3>w(PKQa2Af)k_+l4?m}qnc"
    b"?EDZEX8krw!$E1z=;2o^CAR|fRY_8Z5mE1`-ZT*09#3muLES0^zJ1XFG*4~5@(r$)ga7Dz&6W?Riyjq~dq&jJQX-_8*Lmh5M*P>e"
    b"DOv$MeWRnZ-YnPv4!=&QO=;OzZSWzMO(U7rw%3JH>Q~{F{ki)Ly0W6l2j6D&Rcmc|lool+G&ErC#G99tAtIc90<v6dQIw?8<8ly&"
    b"gw08x%IQv?&p2>7PXzf(1nP;@Nhd0bH!xX{V&56zflx*nHzkbZaY5jzN@h3Mk4qe$Sr;cc-DO7e^lKpb0>5zbB+^&-AL4-yqpO_&"
    b"BM0v}i`oc%^kl?)LXkzYkQp6*exyWU)Qsu9X4Por{11l?Z;Nv<QBR4_aNR|0eWDQ#aLLJFVLsWhO%qe%<87QHB9l6TT&(ChZo8Tm"
    b"(Fj0tF*xJfJN;@M12OHs=*0KY*SqpvMCZyjY7L;$sMv2ih%rprwj}f1qtvt$AO_d81~!3vbvxW+$(<{NNt(=()E*%n*fxUb>^1j<"
    b"vpP3sNpt6hCxM?i5XoF*qCCLT!kJVB;SKIsX_!b)-JjigH0Ya9MS@-;b}oSclizqrfKzHoY`b(aVi+64BR9{O6A~zT3H4FWRUrEk"
    b"Ri%qHslelkmi<J@qbt6_Wuocdo;du!U)`S4=-zAQ3Xq@e%bBy=pI?)<np)37HVwq<ruAC0G3yUpU=SUSs;|^8z<|-7!+0~e2^<3`"
    b"jRtm6*WpiJx(JkQyoE*8m>>@To9vxgd&qwTjrkH%p$rdU{Z^xQacLMIE-LT|dJ$f>t$PBK`q~(lnjf&gIs?Y|@W7r)iMEepY@#Yj"
    b"ca&}`4^Py;UwFd+L^RE0=^jjWT4ISjHB~J9*$F@mBerF{ehO;tfMVs{h71R(3!qi%OMXF;KjLJ7k$Od(YymbJ_IIH|<NAA|nNyHL"
    b"CMfXx8wGWGZ!-_=`zm!~S8MYS!)KF{OtXj^EfB6Qpu$<$dg7$*r&W3X@)t4#VA|<}GEvG#4PaWHJwi16WN@}#aJ<{L<DAR6>6i7$"
    b"h91mb9QIWhXWD4%?V~O6V!c8SrfE*LTPa?So3xxtdQXo`a3o<(w42e54)BrBmr)*vyiA&|>4hq0y(T7zxIHnK0X}m_4|gQty6I32"
    b"yrORJ$QpPlU;ZVW&jO^<n51#<(-Lgrry-gba&8mXDP$;cJTQYg$`VB_NPQ9fC#In8;S+8p&$UkRx<v5w_5}f`j&c2fI*pAT$=FC*"
    b"F|c>`J{a8RUs#DC7k1d<-y^PL>!*Yfve#|CU}Q$jlAgq7s24ni7Xxt1cf;9Q^ACAFOsf;McivE#kkB>R*p2lUFcR4MAp2DYYS;S|"
    b">)TX+Jl%~H(ld{0!o1BF#RiO?W82xFjQ-L@WZ^+oRy~A%0WBYh0@VT7{cJyMnnR<H!ClDee%v4DfjYcLPYGH-llVkmQap-<9S3#0"
    b"CavEyS&t_fz31Sh>G_VDCDNL#+(i9Wym2y>%J#Ii<3jEbKi+WT>Q(It?5uwwasN;!AY3LKZ>BQS6sD>w^0I5eLh_zJKE2L**_NrY"
    b"LLIOi*<rimo=UtW!Xm3@nnjAVquY;1>e2>s!8P|zZ0>rgXax~kJy}0Q-iajMtIua$bs`^woQ~oY-4$IyzI_HJ9YFvynG<IT2HT~2"
    b"6fjuQXyVdVmW;<AM^&aAcYg9M0dLXJgGlOJ*dJc-O~dw!@?wloRfoj&7d)Xr&Jl1_hjWxZ7M%+c*kz{Yha4W8rnB#)kV~|7P3V6<"
    b"fa;7Flm{6GbAV;LpJ~%_Hv$}u<3&H{QX4Z2Ggbz%lbm?2GwJq{Hc>ZCFR@>$e_!pyV&ejbZr8)zs4+`!5*{&1gp9h3E^L&VGpWe-"
    b">}?meUUuAe7L#7`r2vCJUj1Q%Td&!&0K%#{zCW)%-+T`Faj5s=!6kHRcKd3!1JXiU(q3x*i~_#s2t(H+ew|oSL8riHA3cypM+a?Y"
    b"6I2Y27n&hm;<ninYm#ihNSSp?Zk=r}X3*$kwm~L3AwJg{^QKiehE+h+BT`N#-6A#dY{1bVaLWgb3=nQdb7>?ZA;o3Al~b|zca#>3"
    b"*iu^l#JH(eQ&)V_IaGP@1Q`UuO&cEQgj}z?X|hxGpGBOaz>DJ#7B4K`WH#jdY%yi+ZTKl27RwyLI==j}CMp{X6L|xIn4I|%-zns!"
    b"A|1hjk7wip1Av{^{}V!2c}=;*n=+NTU%xzY-v^|;LzV+#ME`NHfi+L}BG~!0c2&z3@UJ#GZ-@_H&ricU;f$KTOX=z1er=C%7Y&)T"
    b"1S=)4vdCt;U|zI<nDxNHKV!8XTx$#bD1w?%H8UxlI0)M@!c-@a$nvF5hhr&8KPiYYk#N7UL3SY}@4TxQ>NC`m5*dQNc?APov}dRV"
    b"U~b=?Z=DJ^7Z$QsnxayCWnH(kw5(C<D-S|3xB^#j+%&Es2O1EHuKlE$rNJvZuT0CYOm+l~ge`$8*MLnMTJcZ6XYRnn@aazP+^l(7"
    b"`^d1SEX8gpwITj)n$CBuuyeJ0wiN;t@Zq1~YR^U!#VTZ7Y+mqhP(-|*-Qo+%t`&T*`B||CEW~X3=!Y_mSy7#*U`bmi{@L-Xm`}Ia"
    b"(2BD)p2<eBoMz`gM&v$oDnsBbE#zr9@Cs8f9Q~&=CMZc5G)?1b(8d&gC)6vL`#vt7Ve_l0L_-9&dZQ{t*J7?n(&twTh=HuP2X(-&"
    b"XW_R~vVd@@Eq<duC~b;-u85Vz#2y}mB2+rXTy|7R5Lyo6ibGYPlkH=2UR`}PPXy$Y^;+h?e0a?h$g*lrD}3K|Q)GhwznnbUco4Ts"
    b"QAUwXg6-XWAjF7Ckm{ea?myLbEkG9cr9Jmh93joG?!WhSv<4o8ftFs4Xu;uDa+A1aPMnM*HK7Q<!iq~LwJB`>aXM4Vque~&?dlBX"
    b"ZGG|qRh?!4iJ@1QUtKoK$hQ<XqFmqTKoA{ugCng1Opvik=aci6@SQ+B193CcCG5JVyj;err+1sQTohQ|j!>{$81{yIG>c}bcYBJ8"
    b"0VXAg!z?L?xWZ4)<(#@#N?|FZHvhf+t$UxEx4=FsdMiGGgnI6*Fs14&VGp4LsEe7=c`4rHs<|d@uP8inIIFUo+fl+7%8=EgjwB1x"
    b"@-a00|Ao+_^}*8(@gC~{R5Ac^3n0>7m!ZH4dxAJj&$VNo=|*Cwcg!n#{T1FxY9d0OC!R+tUfJ#ky}$yjEw(ENDrwjso9iu`^U3xX"
    b"lvoJiCvXkcH+MdDLuJ8?|JdZq>K>7(;*=7mk93ttVe!3XX(Sh2<JksQ%3UF`F{a^TmF`jZ^F(AVjF*!N`EPHDq|dXYQ;^|bO>CKI"
    b"#)pUSarcp7s2g{PAXjqk)rEh}$9%xieJdcdn5sNFuGzm!s3Jh_q6Rrn#YMOCqWOAS_;jiJEPy^8bMfbd(mz8WX_L=8I&RjEhzd8E"
    b"f1C0S6p;ACZHFYL();crT0X6|E%eNMPHafwz5wA%9}I|@dcC*)W^G}2@-(b~41muCAI*PFz)-S%FJK0cu{dd0As`@`K5Lz!hsv3y"
    b"2P)u|=zsTHiSS>w;B<4kRVub|Q69-t#WN##`#3o>>*R}iES^{5Vn#v32_;L9QqHFQK96{7_A|BAwx(49gM3!Hy0w{&s}Qg#yF@dX"
    b"l{Nx+gYz@ORU2h8He)==3wXpaQO+UXD2cBeB^y_cd9aP4Oi=p^yMu1R5v-&Y9_W(^+gRlvMG`^6?)wpl7;q06l!9UjCGQF`>+Nz5"
    b"khwWO&=X|LtV6jJy^RF#F6?m2i0aE%whbIzo1Bb63K_oOVf|G`pO50nzsIqe4+i2oN_?cH4%hZj!Awk#g1AIaykwi4VG+>I)jQVx"
    b"G~hn4>{!9Z+X~Ui^|uyqO&AKI?rk;6mg9RRIK$Uz>&eS`ID5x~uX2NRDK7o=p@4QAWzc#DCbJ=0-CHHl%)^N3?o69`w91Q>=0u#|"
    b"VK|&2XJvgi%ALJyk8ir?M+=M~CZ78EHfo^=sIUFdqkWC|>29{@cIvFu4#z|ACX_(awd%=@c)+!+W_rK7@TKsnHBNC2@Phbk!NBRT"
    b"8D@((J~Hg1Td=dCA?Qd6wewhlkq~r!6FFWD#bld59oQbI`@qNEvMDJC0$4(SvCr<Z+U>`Q=^Y%MD+<zOIe1QwJeORS+zPt^6tG!v"
    b"76;~Vo?gI{QBCdYPY63T$Iy$72GU8(rH%PBn4JKMDs?;vHLN-tN?64RwCu-}@9GOI9)FuJ;%^AQfj5bMVON21B0<F0OLzK?G71YM"
    b"PsQnPK}|ih%25ZnKC@XT##<FHo=#YewwJ$ACrg91-}tElNclB5(lc1lz2HH1u3wm<UW!|Bd2L9GW1w^<uSU7K<+++-XgQnHz@C88"
    b"Oy8s!eNdU%y@sJk_u<u32d~F=c&_}$fj1rJk0U@)>;TvUk65>B2^f=_f-PZ;+$)6^S7lvk1$KXXxFs>zF-Y=^6)5rYsSqxS97uv<"
    b"!!37BfWp_X7q~^NRjec3<E1z(ICJDckA#o}qimKg_wo$DoBb09KP?3AQro*OgADulRQDMA!ye}utd0b*e(R*f$6W6ta0GI+xp+E>"
    b"0?R{wex~$$z0G=<F!wE`c_Vdnb_jmEuE^;Yy$8vKO})EMThm*Y?{!ov;}Xgg<o`F6vP8i#*l^z+?I7WYz}{N3p4ISH7<?<7r9f=E"
    b"D~M~Fh;;<9JqfSB<FbL7=+zKiUHs()zAWj^7N`cabMm)SRfi?6y|slar1h7$Ko+e!wC#3HHFf{9h7~0r#zfWYAtoTnOfSB^JlQ_U"
    b"+eV!7V=Fn9nEaAz!nu@I%K;9ntjS9w4RoKt6R=gvC`l3zg`{%;JR!1KI}oIjh8sqeW>H{i`A<);>5ac9LjjZ|?S$>(CkLBVclcL("
    b"ViVA7OIZhP<kAdXj>ZlzNZHOMYzMWE6go$93+a0nt*S8qMP}#_6HoP*s&}|NUYZ9|C!_Ox4<n!GFMu`R=<bR-p>x}Ho7KHqZ4b~V"
    b"WYG&r6?F2b&?qiq(^dy@r!3a4h+0e4u<9DR$s)K7#pD@T@JwERUelb74Uv_m+ib9KxHb8WDSBaYC*j0liZUL0IueOgTT9E=G-JYY"
    b"8g}TTEYU$vK8mjR8<7orOPF=MagGkr5M~f<Excbuwt;E!*~|Sz1(XIXcjzUP0&C=x+UG{cyk+7P)b8ApTj$h{&uS)6U(%OJwnj23"
    b";`^t>OwilpDdjt22mB>*z1q6D0Y|W{10|a!63pHUtV|y8Ff^mqi(i+=ze>f@Dh>0hlNUx&KkniPlug!>zjd78HrEeicOE8mtMQ#0"
    b"K)Q;a05)buF?Ey+{}l~}nY}<1g?)(R7d~qxu(FG!?NR&xZ3^la9wOf>md#9$^;><j&scBvY5hqJqy?}UXe5yHWD}g$c4Ge<-dRna"
    b"XZ?&X5RI=w83u#G)eck}pPpV?Kk{&zx6&3gbE#*&x9&RF0a-?>{pU7UnXD_kc%*&6dKn8MJT>JE+noi1l5usHj%V^;5<ExAt;VIP"
    b"M?{rP8L8iBEV8@Zgm+gIdJmd)3qWO4H29<J3WlW!H&c}TJ|yt^2uU|oMhG}(It9oR)KU#Q3c-8pGjf;Kn}Q*NI3iBTBlg7hHzfRn"
    b"4Z19?*3Ygo+QfF912qmfqv25^8mcF<zQhso+@&@#X&&Mk^JM4ckI>4bek=IEb&gGvRs*OjnFCS+tS$Hwn_)<;PTbbr)Kg5E@f6?s"
    b"RCK|jke#eDk6Rzi8x4V%dKkm;B>t-63p(`)ntiNH<c_B>Tc8&y4Y4@DQ>CC0Gab0sKVR9b0OfnhP+{i*#2w9&`InNEomh;)rGtkj"
    b"(&~;y4RwI^{r$6+Ai#Y*ro^9zklH<!AvW38kx_rK-Btw96w@^Dh}z*)vi!%V0aVgm^V{P$wM7%_t3jXTu%+wmk-D^y1~0@BsWbb#"
    b"!ZgsR<kU}+tdHYy@f$g5AGpae9U;9z2I+H`GV;vsd$83vH=8f<t!di{`cb@a4x-&`Z<Bx4AE6{iYQS5f*_4lHdITDc|7B)$Z`p0$"
    b"9!dl(VzvGg2A$7?WP46k{0+807bcMCNnID+O)p#y1D*>`7F!WCo!pxAmx4o1ubyY<Od);4BVO}whSey?ax#w?Z*sWg2YrHk-8#-u"
    b"rnc|9I|E&_4S$aEk0O4de;{~pdeFfB-)WgDHJ6uth2*ZWj<tY2Y#9Oyw;<=&2C>B2BvBj7^<usPAZa^_$X3t`l08blX$~7g<HXGB"
    b"CY@QMMYjUtns0JprGd9feS!K;mQBQQ!WBi{a(TPReF;w1T!H-PhvkZ4qHUZ?wF%!{&1LBe?lbS{BI^N9+&HMXL`qj<8pz{y7Fn~~"
    b"W8^KXIYT-rZT&mZM#*_x!fr(#eSmA;0yH#r2`lCU_EITXn2xEGX#fKYs*p6mqRJJC^`AcfjPL~4Ue4wuUYW8*+XJ1bxC;u67*cGe"
    b"PkUB&I>$S(dN2_g{D`*GPgvTCIxr?__yaL--95i0TJhlrh`WWTmSp1c`geTXSg=Ee6aQyDfXc+T28q9*alXvV#n=??IQA1MZvf`Q"
    b"XfzVKaDq(X@4nHCSSO!*)NDF78L955FS30=)MN(EqNsXM{Lcn&$aXWUZ7Hjc2R0Fe=Q-)<r0;nr4LK6YsI9%|@W*Q{t<&YmxGf=i"
    b"S~ON$FzAu|O3YLcQuL3~zd|2p^0<ED2fn3jVlWQRP|YdepqXts`U@+74(vGL^%4-XW3vxmApZna3a{6RT>^bdRWkx~m}m}NV}ulf"
    b"dH#?+&=CSVUsoj%vH&nqPp-2_S14=eR&hHKYg%7_#D;7NVtx%Qo<*AD!f09O1QG%b3uQ~MvICSTkU2{5-j=bKH-5_~+Jn0N?hs;@"
    b"OV4-$EuC(J`E}^=g>$^*`(2~xb>hG-j&z8;k<`RkeO*75A3iwU?^|yXKSM2#m|bDU{&rs|tmB335;Hn7n6Up2G)j0_3=Kp%3wN|M"
    b"+*jcYLOe0NlRR9UTrbXzbs(v;e?lc_Fy&0efQ*UQO53jn$B1Rdd7T@kZWfHNIwLi4I4iqDiJojK{@oJJ<qR)sN=0&hZzTxqO^?I@"
    b"!Xo*i&3#*loFbC1GVzj3JNfNW@VsaOk*AJeS!=K?#bsR(&#&gXm+U9rav%Z8{v4~M(o%^W^}rBrJ=l)d7M}YM95@70@bqtL`Et6k"
    b"!dqvKhq>+o365;tT_pU@ig5>c0WwNsO_#t?b-b3icYP~%a-34?kv{-*aPvFAmy|!TG$(F{rLM*MfV~4c`2~yF-`W{P;eYS%oZlD}"
    b"yGn3rPr$)2-+Vzr?89PEwtpjvSNUNO9@w~ae<j6+s*gheJYh_6q5hhM0p^U8&`|$C(y2V3_<$mJ5)-kXg?Rn49=eWlYdU+bX$uyx"
    b"3p{M}B@q!2(Ne=IP2Mk6YjV8qK#xh(&+u1^f@KhCt*ts$gcl715K@{24Cit@o2T4r>31=<M9=FuGvQIeZfeoi&hy%EHYrk`H1SDX"
    b"@%9eEmSL1`mQ}?7aAD0C{K^)2$QQFI*g%*`X~Yc#zsJW~1REQ~e#vkX{uaOr0qR8fxK-^&rZyiO@?~68_kZ&^^Aln5FUA?NU@Cw9"
    b"Wjc4CmKI_RIrCjiNe?ptSjYOjM?97Q<E=Ix&wQlf4Hdd?YC6u1(WPV7&B0=wz)-s;Kmd#P2}qCKuR~^s&EkAAiv5IdT3}8QqA}cP"
    b"SzJi5>U>{PdjRw0s3E-tPSuT!fu;i@e8MshPj`UhGL{ydl7&Au8;N>ygVF9NtH7~d^dbKr0{r4*-b^p6bpzYz8I8$#z>_bklsV79"
    b"{eVs>j8r2c;)d-Qqyfh0ZvwkLU>K=%)nIuw^VJdH2#`B!lPKt6>+&YZqH~bE4H|ZQBH84yizgU$zs&~I(B-qrxFPqV7S-{-N7J{2"
    b"Qw(wd_W{;+LSz^_tM7XECj7bOYLp=4UDcgca)T;VeE3Ov7UWbZG_=@B>smI}JoRZRQE<`3a3>g9lbH(7_=cyXE9s_d@HTtqg5A;@"
    b"QI|Qtq<yM-OP$tT1gr{vBO2bYS|p+>n*HGc+q2{nHMN>i#xF!1T)$&SLiAChtc&+-ouF=X2S(p;((|#I=^Xa(eK%X+onL`5Uu#bS"
    b"r$--Ff76g+O3DRAm*h7QpL^m0%A?NUnjX+s8f}8He0e5bv#hmAog6P{4HGp%VHhOfjCSU%<r$m$#ymw*=a6nyZxnJV#y>jC<YyV8"
    b"7_!eND4!V=826C8t%X(~P4O!K%Uk^&AVmJN67ja+T3!M$a4!pe#$hpPEku=d=A{KUR2Shf3V>IZfw=j#?<4Oo#A{$b6E?Y5(zev9"
    b"HGbCez?GV1?=T520GXkbn58=L;uJI#P5O_KhdIX^T>}yuUUjswkz2MnY>Fes-$hD>4^r2bg;}a4?G<X;O*kA*a2)Uj+uNEtLFX5x"
    b"wMu;dUa{a*Uk#w+9-p7WMXp=fHRSpxaaU|g=CPwv?Y6gk$9gA1;c7-4Ib*`eIV=FzXu)8Q{EwyH-718pF=?3wBbUYyl24YrG|}`U"
    b"#gSUyy*pwEK7(P70u<p=*+=lGh<XS8Ez0Q$39X|=Q4Na$R3{goT<`J{#%Y;P+_wDdnqx?P1*L)zc0Xc@?MtcBqtt{RItu*5pk1Ol"
    b"u91~dR9DmvQ?6pO-ZWi2wnQS`%FAJ38rBlSnEVWQH!=~AdGx>H9v!=-<X2f|&ZQhV{^_^qHvOapl6t7H6-{c=Cr(;b&h)&_@ACW("
    b"Ck5`*U6!^@%rvboPzt5uXFAuvmsiV`gL>L0k&akg^{ew!wNz;Df=X$vP+A1xsAy#yA(2Fl5kRKQ68S7amnpxk!U(tmH_`iwj+@>+"
    b"oXxcfFKasu(hTw)n+qww+4x%e3xY>5ZZ%`$@k@2@5ynX9payu87KAsN3z;iwpw3bjPvXeK0f-sU!)BNGZ!3UIJ?|5?$RESxFQD$I"
    b"_kqbeHh7lxcRnkhloM>mN5>bKsbN)WJrJC-ssp`Lx~dqgK5Kyu`OeE&j)g5)WG6eL5P%y!*MGpwq-1$iLZePt-efhBf{r>(0t!!4"
    b"==3}SQ6R;v0~S8$2EoGuVrwO|P?uJKWn8*#LO;~POVu22GxqV=q|Xalfl=<h$9`{TmGkudl27$1Ec!{#q<l41-Yk1*_`RBck$E;R"
    b"p|<$3n5}w@WLJ#~#W*N~+C}=#TA^f~*X8!@sB*Qr8dEa5Y0vo;W<cs<8f0yb9Ar8VQSc+-pAW;#50zwbq}7di#7IhVF@2<0qkvO#"
    b"j<rlG5?dfqUGJs9z~~uO4Dw{%YoRIR3KGfdSESAF5Ar+&GB}krJsdkCTh>3tf0rqFm>^s%3{t`tm!5>&eQ<;q#ElOMeK>T%ZpU%f"
    b"RxiTh1x{9kgM<#l^J;$xk`Lo?q@_;NwE4h(Nn_JTrmuczfQ{l?)u2OB{h3}D4D58R#0t*!p8HkOKHpb$(56UTQ`%xag_Gv`$Kh;9"
    b"r|@w;Uwk2b7ORpaa}fZ@JM5O&LG_Y?j{PAaIc%h@{oSOL#Ft?tIQN9`P)uuRV$XK~r;91NM766eH>S3+o#UMvx}iNQRS|6@+o%>-"
    b"d~`4&Or3d`0lnW>Mto0IBQ_$dL}G0gHp$yjUt*+(43|DPiqU4A9anBnWSGvOYcCQDx5Ln^JazH$7=ro{IGY9-HH-Zr(WbQ=4hfiw"
    b"<bt2*<~iu=a!eey5AAN3fuuS0*>QlB-9u;%lZdkTXOL1|wv*q6E!&)1nBtLTA-En{WEhrvzpE|~{sH$$md{iY)hpV-%tK|Q)Bo}N"
    b"INBkUc|LjFE%O*RBZiB3zvWaTWy&H3T8<9g29KcOr@HMl+&W&lWCAI-P^KHp8YC_OA)9(&a#6`Tv%B;A@8E5NJ3b0(d9j*r7ZGO8"
    b"k_82Hi@6X}KY3H(Nn&sd(N>&Z)4pO60I?7vL3zPuH;KEas-*^k&J|FM@;RYBYF{3R>2qqL^57+y76$bu>QA?#M}kq6k-#TV`Fa0R"
    b">OY!=<tA(sRHVDmyW>BX;{jp1PT0yX?c!w|tbQPQrBLIDxxpyEz30ezX)+qJ>LCZ%o9}yE#Bt9qxW0fHE4DP9IH|4isvLMRftQPC"
    b"jqyd3Sm&0`M*w_cP3h)n$iHsAvg?;k<G?CaH=xX>kQ$146E&#x0PhRrr#y7vL<sb1<czhx6$Z>?S1wBOv2xsOOM=ReY_aeIVsyW7"
    b"Dp|UY+f&W3MT7;IxM7yKh;OsDy(MMb0%ogcI98UQdmB$Cu${VJ84MCw*B<jN?hu9n5-J*XUiceQvw?(3YRM!;&!N_JVHvg`STr#3"
    b"D8bOfI7rB$!_z(bbx*Q3p?M`E7KXeCY_X{!g`y`2vsJ}mv_F%N5-g&?Dw>Wxy7V+}#D|@+#3mN2VP8=ezsmo&WTIz#m@+_#L|_dW"
    b"B5k<pQ<JyHESlQu0_4m|wowIG)e#6qP!gEvy_0vQChA$$3D`*4zhUES4EzfkI_9tlHsmqu0`70NtfG>SfS71F9T@oLeN}ch6)L+("
    b"){c9uYyM!)sw&L!Ok5r0$fjR1MWbNw2Ez20(%0N|kNgyy>Nut#KnrjBFY<#yNv5<E?{&xc3)tgWZ;K4b==p3J(@E_z80wx7$kqCR"
    b"+0T(mIZX?G9b~_Wfa0bOZ$PWEU^-Vhbd?5R6i2A%Bb;NEBpVF%&=4o+zLSLCOto&W&OAMT<@fxnE#Tc9d~pXoLdCJfBb|c}Z}@kw"
    b"bn)LGGOS6bVOcj#nHS6-O!wUAbJ*wP*zeMG4bL!cTo0F3>UOTac~rCvm5v!h%T>D()Dt6rZn8Tnqb^F~&^r^#%Pb`3e8n6TiOOcM"
    b"(NlJbPG8d<0s7G5Gedk6Sfp={NLRDqJsVdaUHq`!nuU(ZR(;hEUYUeSnD^9(>h!!JVYDaw0_86&ra5{44<kJ(^5Tby#8YW>f@Oa;"
    b"epjdkle?AFYNr>B3zbydA9zvPe!JS=!Wy4ybK}A`;VD_K9H9Qig!a`v^?MY4bO}ZEW_j8qk2}=V>}(G~x`pWWk#s>MZu7Tc;oH7U"
    b"roD$AldRlhpc_n9Zh7{1f7BmmJ2*vmGC>n;c<uIi9|&M;^X&@NOGu_$?_<<D)9Gz&N_3_T8PPvkg?ZX3&XT4bZ@ZkJcl>N<whA-G"
    b"pA;j;6b29+={_ud-4)5TXihyF;K>GM;O`$zg3<fH77pc(g!ejDmS9zEw<j#J`)wCIlVtokC@Sw93c=T~vnb;he}?9`Ofq}>4ssb)"
    b"3n-BRXZ|_odKbz>y`)7f$4k&m3)k(u*4qIhb)4H6CRaAp2{Ee+Q-ni>Eg|H7yEI0VO8hr)IKC#07k!9`JgUG+o5|P`eDc&7JMlf!"
    b"5bMy-(9L&E4Mr_V1fN4>DM6TQ1=D1_DhV^GBi%U)N2mH?oq&@6KKnx4n>))ZK}a1?>SgwI4(M1iyIvobT0B=^94gv>7;GW%12S4l"
    b"qh{K7?DGZcb@vTpnlVjdzmIr47w?5#B=IR5TN60`e|gpOu=&oe6=qd&tvJM8n$47h#jn{lZjvf#KfV-v0nv4Lm_HqSVa5Z2hGQ*K"
    b"tX%XmQ_A!_zOc1Fh<nEawLet|f|bnE>IxejvlBail^^~BDhc%cCGYh?ji*Qe-oG=xT>p}2p}4uD1eHUnM@6Ed8#kse4(3}wJlDUD"
    b"mXm}Njk1q)W$?WkpMJOARv-v_o(0PjxmclbJ6;u>6#GuVZ8^1H?BxbAe?Zh*5&E~G9jIV(MNc@CwX)tCgg#u8i$Z>_alYF#%97eO"
    b"NXaoa;SMP9Ye30i*>5ZlyPoiD1d8VVwIgR4_3VvkR*e-bxGCh2{W$dbgp5K%GST)225R7k*NQ&zyJtF*hrkAIvR}(j4^*;jo|^EG"
    b"g&W#;vFDlOh)wRu7a^F1h?A)oTj~o9A08Jl?h(FB29rV;^*!}aA73uC0wFJgLZ#8Dth1oP8dvq*rSLp5HMxmdC2s4K6MVhByKM~h"
    b"bRMxA!FUNBojolNf7k-cft<b+PHY!QSeQ<I*Pw!kg6tkF;=AlXDXj5N3kAd{pUbuJ=W0LFq`8F0TqrdW{V(QsDGZ2ngmIz(b3AKP"
    b"lTpzj{t!RdGn~*9V>ZJvg8ivkG>~j<z{F43N(opjq)yCT(oT1c2j111%raUP%61{<qkr68)#Gy%j}{4IYzz=75V`m+y8S`dg*}OW"
    b"N5v}MS%Q<((F{>Wqq}S-D+B`Djh>s+bvIF-z$aBhu7q10*C+T^(0AqnGexs<!mR!h#cc;%BLo8Ad42jb*gRi56{20rP*js`Z8%}6"
    b"%N~fgEq3c$a&lVX!C+n&3ci*yARQ^{nOqRH)4HeO6Bs!wn{uyQix}67S$xLX%AslvLLkMH(^`b|shFU5+6LuNFWNa}r6<Vt$d*N2"
    b"QNf|2n~&RDUC@85bTA!B_ki<0I9gp5M8~@4;9F`eW8bU>k`9JEoC*<*BT?YDjLM%OfQ5h@z+g{U`_ZC8HW-tF#~m6r6Q`<nK$_4-"
    b"4x1|K^iQ%Hwh`TlXXTY$5z*I~**<k`eG(C22qt$HxtLC}<P%t}Bq+GSAeB5a7qGua)LBPyoP1!ZdqcDV0;Ta4bBfD$H3@Nj6Q*(8"
    b"PnbZ~AP0Il9QHuWV^JO1aCQunxM#Innq+b`(_3juSuWgsG+H$-BC)+F-jusf6gDZ+0%~l9(&b47A~e3o&vpeo@0o%C^BY*pTzmlB"
    b"h1?T*ZQ5f9Ybl@)aOqo)Gel#ImEM^5?wUS0)3NLnwJT*)wGs!0uo@l=YE1Ac5!J5x9@L1&E{AfJuGkD*YkSd61-~#=vY~0ZWN8OI"
    b"S2kjrB0Ee#AL2h1B9;_60K<xw1N6$~&0;66V{uNCy<dU+&*&sKK>w<ZZX}BwyfkN*h7R85Y+zH?d${*9^-SiE*40P&xU^!!G733l"
    b"`0`>IS&Kw|0%)%*e_g{CLwd&ugGFoY{cn!U8R_JbxDY!;TDQliBr>j-#6E7uS*O6a1FIFSw*r$`9O1rFIJu-EubnUgA*4z`0aiBO"
    b"!dYD+U0c!*d2$}hpil`TbDBQ`R)b3>$Q=F-^KB*c^;&)@Jq=80C+@$in1`nZ7sh*7A>!3k-m_A}JqJiX0hvc{uWF>EXr+AUXF~S1"
    b"+wG$#jv}Az;nQXA58$}8h{Cb4Hc?tMKlP;*T7t)rgf&sLW3adIw8caRhR>!AN&R)X;h4_1!||pgIk+&PKLKn`E2uHxT)!NA_pq}N"
    b"Q*Q=x2%!4^=-PYhX6dah>SQTVWbh{3o*raKyC5C0&W`4iQa{k4O(#k+`8_|T-+49_olYj)m(4R#UFOrQ^{WMu{S)0ZW^A?Lzub-}"
    b"VsXJ}A3{JfkK06{8f6~v4Q`puV?aKH(AC^j$lva!(UN*YV@$i+Y@8qa=?b;SlqP&>Iohf~`5j$N*YBI8Nzj@W&Gv7rJ4tAx*TAyf"
    b"K7pCrJCBH4A4Q;q0zR|az_rJTu6Qi~M^(fNafWaSvrjh~^20@nYJfODvLU3Zf^Ex^hekH(#9=;?aAM_K9%%gTm3<)2oIdR%4JWGN"
    b"{fJOLN+I0?%n-1_Ozc%zaOkt4nwaw!Hwb#2Kcoep3WrQ&@)Aac@g<XpXHPkAU-KyptjCoe=<#zuIgYGPdb6b|*9H><dfHqLN=u-m"
    b"&sy%raTgdT-U)+&!0txG91P2n&5S%DVBgW0qci%^*p}iW>zf1_gN-UOE%|mf&NNu&xT>gB(VJ-PVaXIJyTg$_(oZir*dIX7hkn$G"
    b"l&ji>>0%eOy1jk`77XQp=~+jQ@JQ#;^RD<d&33X__~+*F>B$&^07xZ`wW!*Sk}x&FP5c<HZ)a7{4+b&hPTbM9Aa0RD_|Hw2Qf*^t"
    b"{Or@7Dmxu}=b4R*h+s8MlxHeN8Cm-}CX~4yB8X&Ur(}g2p`8^Z-*c|k$)gecwtRbDk4CVL3r~OLP@EWoJL56M1ExSpi5?fYZB&#{"
    b"qo49e<pqJt7#VrdJ8R#j63dnqv3`T|EF-B~e3J9cKTm>6)h8W<NjzdgM%nOv9kwfMMQ+8Qia*2lzZ}S_rge17gzK!QXFT+nKGjCF"
    b"k#&RU^NvD>(1oX{!~$plY>%HmlaAX#FClmWP{OqXvlIJcv7XqG0V-%+buM4xh)77bk#?Eu({04-{5SjY4)|pkmyLG{!x9C)%bE{="
    b"#d*b?>^31s`0VWF5Sm>fCX}H-(HXV}CX6HIKDsyly-!O{TQ3PF=WHBhCxpM-Ch?d!`TR(}7zR67c{~M*0c_MUD)_~!_HqksOYp75"
    b"Bq*hmj>hXlqEpP{&9x>=UOx>N>*1_%v&j}xa5hYG5ht>Fg`Q11!C{os+dufaL?|5Ke{Q8qj&I+rznGDsrjtx7xLSth1ANQiFoGHd"
    b"8L(^i%NN82z9R?akxdCmx8X9Y_hyZWinyu~L<jT|sq(eLksa70++0n&3Q&4h^7PI_KxZ4x)Q;EO>hR3;<qGDtR#|BO=b2<eqx7(_"
    b"XK4e3XZmcLjnIk#b?j7_pZPB3v;;AR5K=K@3l^JiMO$mC*K7qdk`XC8cm+pRb?)xp$Cjv`XizzH@(W6=@E)Rud^MYj8k|@Vdhe(K"
    b"7=lxA2S8n!&;^}az>*`J4FAR`V2Sxk7E07oZfQ9_73hXXwjI=`>3=tY((|g#6c6?U22gvB5Pa|nxv%_5ZgN8XIv{jsM^|!h-0~z?"
    b"{4X|O(?k6gyC7S3Tiwy3H?W!>xrxp#r|umllj|Pzv%dix@ddfhvVO!Ks4bbck9{>Y*-Hcr39xuc%MAGGBtUKaLLlew%>kvdsgR1^"
    b"O6fu=fup+|$hYLb^Zx_#>$w&JH$u4|kNNlvp~S!DF@E-ETQCSMw!NH;hxIiDxIZFE1$=xwYnR+6Rwz~t2yc20v%O>4wjbQ%Xb`e$"
    b"4B*nJnS2_iEH%U?f%9{3Y>iNP1KtKBZ55uF2SHCz-uN$39C!`p+ik8&JqT*`&JuH1y6k3m(7F%S)zVz06FLLp;wi7!*z$Tm8-wa3"
    b"oF3jbSDl~?g*<Yeje|3eed8#@Z66e#xz$(pqsojA=#uAdG{Fq?4*z5}Gg1Ik^M_5fC<h;o$1@Kg7zhe4V2g*%$zB|j17NMlqNk~U"
    b"sw%mFX(s7_Z+wlNZ<*~;SnZj4jMCeSCZ~!wjZBH#l88Q8YI8x@Atah%;(nCs>J}@-G{IsNp%-(B5xMwLkacdY_;c&<0sRC8Bgq-K"
    b"O+=ntyOU=VQ~F+ZNHM#!^ekRGUm09>#flrP2Tmt4QIVZbao@W-eh8oN;`NW+oAoLq4dOeOkd3#?WPF=o#E542J}_Bj2wFJa5r6K{"
    b"FItll=v7dmuqw~k7Yp`I?aVn21HwFrzYv~eO7)J7S^bS}I4xu9*fQ@<;{L&z+<G^=jyp~>_!peTm7~h*{L#6>UTBq5?CJTJ!@~-t"
    b"PY8pG1Yn+-5lk_nc=uTmVRFBV%^{~VCdYishN?S*i%cQX1B?c8uKTc!g+{OM6V=J#n5YNky%Yaf=~ptCm`f`jY>LH%2TMoHHmpID"
    b"yn(!MTF>;5ONC@;I<$tvvIAhKGPiru%bb^zCJjU@vGh;-wZ}ViYV|$iUg(QFa2TCRZ?SJk7~RF+a4E9&r%kLpmJsatpD08P;MOK;"
    b"l+JdBh;i;%!vZK$SStOnndPN$C_i-SbsflzA1BCv6@8?ZL4bzL+|Ksj1ycL~a9#VQti?B+TXRu{S(Tl<o|@~Kf*|PgL1npzgzEqa"
    b"LJSZ}=FAS2<B&k>9f8gh;2@w~RN3G@ZA?}18r9a#|F!fOsGiNnbr|N1?wxdww)Rj>{*|Y%5H)$I>ZVoPtFkI)&)RuX=`0N<T*VrG"
    b"5uceZ4dO!~<a&Z@n{Z)sVSY&IL;pDxDn+g|cq=tkUpV`Pnhq2Ga8_fHn9b5D<w0jWpW|M7rrgpqd}83QQbc4Nq=jCX$6C9c$5;UV"
    b"ZXI6oGCU9yB3fVdExr>Gk)r?WOyi>8N0q*&@S2|cS)wQ+$Da*NdH}cr1f~;Uz-s!`9Tj_XUQv@e+p4UZ8*+aW$c%iQmfYD&nQ3+C"
    b"%;L7b66nfT@6>KKoo}bvy~kTI+F)3b7VwWndst~$wI$92djABEs$~dcc(kVUz`k+`{$8F?Bq$Y2?6E*QnAM`U#iL&9*9n~VO=y-e"
    b"PRD9B5$sXzYM9V-)E3ehVFLU9np3}bw%@LbVXG`puP=Z>xH_9^s7O1-E?WO>882+=lF5Ehk9toK;FQay=4sHIS7^T27CQxSBy;4K"
    b"?9wPbLpj7!PqNf40+g1h!(F*s`~HTWZrj;i>68pF9WVU|V#%@OSl9FPy=32Tl1k{$GCxnKN((`Rr%`>fniQ1|Xp3LfGkX0KU+T;#"
    b"P@qfhDP;8@>F4n^B;aO4fHiDo80(&NUXlU{jaw%flKI|GHULn1-|}{y@dt|jqw7@Bi7A}j&`R7kuw>(T=kt!iuASi~=rc{mn3REJ"
    b"&Y}ePT7*_HUHecZef*K5V0aTl0V>*B!iTh&`IKrqh;OVcl_1-a%hq=#DofSthd2N0If|SY8bw%*3QJO&bmOpFmM9t}(05bpEnB(Y"
    b"<h{(Vjn&T>^n!rPaU&q|HK}FZE@AHZkO5NEjPH)ZoGaXMK?~2?<RSj%W4Y$Y?E#}B$HX{OL#FvG7XyTEADLrjP(s8+OSz)Jq(Dj="
    b"hBtEoyu1yUq=iRSv$QLKE9IF2^zQv?O9m*!906)-Q;Ul1zB>ULFZ>OZ-N=tI!~KHvc$hjz5`iAni7n5zLc>^of0yMQ*>gaBXPL08"
    b"ywM)4{I>h*(8kDTxkc4i`)(@Xy=cJ-_TTPlq2z&42zpyyI7Z}+VYaQW;Rd&@g51Tjq|21V(rcko9H-;cuP`6p(%!NB>L3sBYx<#X"
    b"x)z_n^Sejh*dMV+d?H^CLqE@?`^v{DSA7mIg+Jx^xnS$OUoKk?z?>~UTW4H|BIh*?hSYeVV0A929JHciGHElv4*y(jk1g>BOH472"
    b"q8DEL9Z?>CvG}4;A1r@W5x(eh3P8o!+Pn`g+^=W;`}IzQ%^nnG)b8w;wjG`W;I8b0={^e6)549OompO5qQ=_IpTcEkUZ|zh2?IcZ"
    b"+$UZ|)AKBMLq&3=jMccpnq@%h$aX`-fbu(*p(GCL%ii}cl(^ULTnjZ=ETg#-?NzEaw^B}iCxmmtM3g-JGwh&CX~{t+hx$|IMwD{8"
    b"&7z02CjztluWmUsy=|S}K)9}>YZCmVrNvhHv(4XHbj+q016I@DzW_a=<R|`K(K<Pzb%&c+zkP$SXZ#ctg_9>nEaInu!n>UCsbrfU"
    b"5nyVeRE(1cd5*tL&o2st;>)q|gvn!yi#Zk43?(}b8fhAQGwRofl9Q`Iv1^(t=wtNwtPg70h6-+!Vz_P{Un5_pqwLk#(>LE4#B^RJ"
    b"rn91J*5Dlfy5Ot$UVPI0%3dH#C)o__E6H;`9){<}E39H0uVt%Y8XF|37-!)}@0^PXMI|6AP6VsvA!AiO9J>U1D9jpy5FAds%?VV#"
    b"gK-`H_G1&6;(`pXTBwU%d9Q$-RNI<rtbS-npw5d|tab}6?j-m^4_KQqr<@|f?CzPFL(B+6sAXOx+?t6AM3C0iQg~k!C5u~AB+_b5"
    b"d68NP?)MGIy@(!dVyTS6UR82eNf417kl06Dk>21trXqRDc>%DcJy+Lv5DG8N0ccOBSubDua+NJ!W<~GULke<GdH_B%PvTahqjczi"
    b"|HSRZ8ZyU3yN94ca?rNtvOhA@jK&%jaH6B48kHyWKgIc9X}1uioKP>Q;E$LzNFtuW39vHt2h+2mTL@S;$EWDX*A5okn|_YX6n2W|"
    b"90%5FqW!)&J+m8~;uh~brN^9edq!eREvRx;eewM`UXq{l)JRnW_n1s_z!ToyG30Du^>P&@uUX*N{?1S1$znf<LOC9LtUh|@*i4~W"
    b"e#PNj^PX7I31>753YW~oCM<dxEB^g0zOfl5iX!Q(w$1XBgXJ{nMwCJxauX8}aEnxs-~kVVI^FtKgGrF{sjwrL6Ng#W!VRW*vUZfz"
    b"xq1fE)#Q~4ctwFVrNT{^q495DY~Sz!bf^c!;V_`=g!kIt0(k&cKvek2Q)vt<AWXLLChHVG2D3K1;hjOY{|ARE8`?_>7_6tjuWW96"
    b"unWk@Kk{oME(?3=fGTG`Ob#;w$I4Eo_v<!5hY0T{4kLpg%EmqKo3yddAD$XnX{}9npMy>+^|j0)K9@!Vl2^AU^R0%`vnYlr7Q!s^"
    b"_hGxWyazv5+h2?%J>`stjPz(G9ei{DVANS0s~N)O&M8(@tks^bRfuo<*$^|Rs%tmwst7lzY;oh>8EL~i*(M7jlUSUku=y<~oGeh%"
    b"R&GOdyFFHR^&p42>~??z|AzH6^{-3Q0}n{$g2|@xbNZ4VuPtBAWnbT2PaQXX9+5Id^SUAGLPQyzeINZ8$}-Ef{_fF#lLA2>+~MG+"
    b"A8VbmxcBQ4;VyEy`mw8`tRI>ALP3leTRQey7z$I&cdz`K;Faa2CVL09*fm$;kwA6Y<gTjcS@#F23|zq;O26qav&@*TQoM13g(Ts2"
    b"aBM)FiKn_rGZVrRbch|I?UI-l7I;-c*Gb+w^Oj^Kx>n{dtuQRVBkWai8mLaj9dI&j6#S^xgb2ZACNauv%uRvmSw4L^##UfUhH2A4"
    b"RpJlZq|>K-7OBFQjq*q%q$Dt)am8^*NytJGx=s63=~enur8f@|&)kJGCCaZlOGgh?<-(@e?OxRW(*}OLLdId{V6|6rBg=I@$~vY3"
    b"D{5o%l0`jP{9Q-ESW$Y8;oBnZ8iQz}>Sb)6*AD>`HkuGHw?^g=ZN2?}HQ)u$*<NB)0bq^}G#88WcNrUw2XhdOiyQK1#(WD`!X9P2"
    b"^l4(+Ix8<nf8dq8?e_LDcO8d8B@hLK@->LXki%%OxutZ|W1N8T(-(90=daVTw-}Us_+efD(mY^R16rr}FU>}@e>xdZ?cx%M%!@q9"
    b"A`7HKj#YXIc!rTGk|Vx`D_H&b>5h8LcBR!1f#`e;OrRH!BI8|Qc3OS3A(=KHg3(e9TuL8GF81g;(rW6y&q>0rNnA{mPe^<WtrtdN"
    b"46bk$H*q1Y@=DcFwU*#I?Ua#7wN7q`AuHI=b-;lOo|0LrEY>fHg=&ACV;P~Wdzt#(n-f8SMz&k4UeVdZl^*D?DUqO6*jLBQ=NGvL"
    b"|KyG$R@e*-jv|F?G4O0i^7<x~IEG!_cp{eLXoJ6GfOkGL#nIKqkcOsZAS5h-27<O(!uK!)0Uo8aV>R+pk2*f#P4ws?m5`9zcTSii"
    b"y&2>}B?n&GKMkWzCs_}-2msy<Y0M(9=kjX)Mf@s)m;MGMoFHinV%7cbII5*~^cZTF{MTc(`9zX_%3XgHkI4x3PyYv$)G-x0ff?Tg"
    b"68CnvZu6yQ1JZ5C#3M_WoVZi`>S%)Jp@Na{`Qm>=Zy5e-+g8aIQ#2uIdwN)CX0YU~M5{ztA3VOSHwxkO>LL02Eu4m<vn7v{mw)iV"
    b"8MfZ4f#su~^!tTwHGsA=ppTB?c6F%DngwuU{o@$n?4bt6C<Y!GJEgBer0+BdKjk=gg~Valz#g2|i$TQzq2ee$1I4VU{*E;F^!Fk4"
    b"w_!%K0ZP!Vo$K!qUB-mmpwpIiW=mKOboG#HI}&GX0js@BfV0%YlKAkX#j@l9+x>e8D4VEI@W=qH#QB??F7a2n@6T@}kkDSC57>W|"
    b"aEx)&g<?tgwDgUa500qBb(%L8KLpi2dvC;+CnXWTEr6Lon+Re2J18mu%T$OOPFkUlu6Bl%$1`X*gMbk9$U9+pYG5Ez39kL&$M}h!"
    b"@-**DJ^O_9gkB|d->;-!tS^^Z=Z;TPj6^0#&wuYg6CJ>y3T+@y(!r#6l&+jzc@?ba^sH|&GpRsQdfuKj%;t$}iX@5r8%)^7Wn?>O"
    b"gl_~_04Ol>FsqFdHYR=>VmGtjANh>D8Xz9gQa62}w>#jO;jV;UAs=5Criqs7E5Ok-LtiHn0n+n=@N;1gcQV8a!W^`hN_>iS;zVO9"
    b"SnwJRYjvDSPn-5RWr5);Clk+e5&#)$v(uU^^4*!~Jt+$Pbj1NBm@&|dq&%GD2U+ghDo86*<Iu>}B)tfock!p)iChH&pEFBls<T|$"
    b"Ujv742^ft{T9AXm1+w28nm#HNDwW4`m<yNJa$K*Qz0JK7!8P6N`gT9biCo}tHCF2c+X2QLEacGZUt+#j6;C4`tG98)!0eg$+-;V?"
    b"4T*s)p3dzjX@%R7L5w=4n#nG)MsdG!UTNq7|7aAhQ25vBxxnt|b(I;uaE2k@CB9WQ0S#fK?rOHGiLZlI7jXYn{F1x^4brT<PA@B#"
    b"Yr&q)YC-1(()y>{s34f<2LV%1UHU&5mv_)gdJ-dH>R!HLX`@0MV1(bu6Q&?iR)g%&I}Cz%g0XPStdF%cv((oFLGvXHi6(d{9waa*"
    b"LLCG^*qB<E$%No&B}3#f!KzC;2aioleUMNCmrre^GX@vDWmIY&Et2g7#WhCWTG65Igu(tgTjc?NGanapy{Xc5eq-jmxVd=|F}oyZ"
    b"1NO_ATLIycPO_lXTju*~i0(idr4Xyr87jqWpx7dYZ*kqIujt87*qOy?F$A0hIj(kRcANq!;M&kH0p+ex!`H|zECZ|Vy77&dSy7$c"
    b"rPIJY$yEKWfC0K6Mg7t~k?4u4p-_Zk0jeI<WEbaE_SZO!zMO+PMDwvn64UJ(5bjenMsbkHC$J6#U0t3RfNFZioD`ep#0h+vASe_x"
    b"F}NZ&{trw-8Bd?P2Xz=`fZ{CrG!1xq^F$mlHS{f2sgl13I;y|5qvW*>X7KUuKHk^=qd8*)67&K&)PaL2&o8_tW57slp5lZk;H1a}"
    b"43jfQ9(~X0Fk+i8lo@%KXNokh6s-TZ*N^+)!etg+SS66sVis9P(rfC!(+BRip*^);Ehn-uhHz#*-bZRYzdla)Ukv<TxMr8ipxYLj"
    b"kcsQb?o<r!T@WFl#r)1I+dHrePy=W!+#u<hdC-eB3ATacG<Atr6uy-XW2J3N6HhZVesVMk>#$G{l?TjqD^K{rkd<(Pv`l!JdgvLd"
    b"l}gS^(R05(rGX*XQgYAqVb18RvR0Hj9vGzrX^HfUMk$$#dbqQi`oZzLD0H|*$sKaPPrNNhTzy7Q*8z(HlC<wr&DZ~)*CX0cCb^>t"
    b"DNgB}9rcO`hQsO$jKtn;Ou>3~LJQYgF9BQvKlS?D5AHh7I2rnrfjq#+S+JD8!k1bE{Ws&39Y5Zea9{5OBZfu3_q9h^XnF^4I@inP"
    b"Xu(s3VCl5DvZVst6$25HCKz#@fqH$^`luc#c*vghx~-i&d~9y$t|sHm&dqrVoUf2tJZ&x{87j6FZ8FnQN+W|C1&W5Uytra3DqLcC"
    b"aMH_<(Z^Lw`|hHH=rB+o4#nZ2Sta<kOllS7qq0BvXqY;d&3XmUggo!B$d-j)+HzH+jC(&IyKu%;2@2#J^D#0XC<~a}+e(#OaG>2`"
    b"WNtIZCmF>LORf&Jk{lkl^?Pp9yBq1d(y-%iwf293V1S4mi<0I`#*5SmI8@w*i7Xf`no@_wHHL4$PXClz4XI1-@iTu7hnTqD0|iQl"
    b"P_SP_8F8lEuA<i7RJ(eyTB3!?!!FYrCS!@iJtcK-g8e{du#2NceC0)9pcmiOP|c~lYQiLsj>!d_yEI|#4es)O4>uu3pvI+(Ne?oC"
    b"qD{eC9ugoVZ~Y5k@-be`G4q?3JPmb?Eq&tHESEiHDS@};sUA*YH?I)2rIdLnV`VAistU|y?L2uosoWpcMaDtt$%6T~Hk)>yWz*nG"
    b"$oburE?;HrAAs|d_T7ux;BdSE-<E8XS0>>0-sr+78hv1!R-y&%uFx3aV(HBN?Byv0ualG@nm5+I(^;X=llf7y=C7Pcygwc_I%@k#"
    b"gdoG8pB1(b8fK{2!F*q+tT@B58~RefNXgvrD#gmw_Zgzq+wT7CC=T@B9YY!kvM#=C*Dmw)hQwIJVHy!H8yfFL(YV?vH-nh9SGy0-"
    b"4%=fmfn5&u9~1k;<J26N#Hw_Fss%M(@Qf3pt&e8(&{bD>k#cBs{E2kQU}h)|6;D{aaS3oJygbsRVaA_A;N0t8nRKFXAD4q^{vRTF"
    b"Vw=q={2H13Ww@Zy=6WRl)24heljLkIz2wv@zHcSZnHbyd$m4nc2&l)8`!ECH2P8YV=gl2k0KS*qrQknWp9n7mEf<tEbpe(A_^Y@w"
    b"3n;75axEf%kx3o{Jw|w9FfXwZG%qa;8&?A(nKFDmv+58vTLxu2rEha?I1w+;fi59l-fF88;7UbK!ydcpN9HtyUERb0{9MBkpYtJJ"
    b"`FlCww2O|b;a(O2@GyxP@dhgKP*us1K6UrFcz7%2luL_&_CD9wC@%}R-eV#h4l6wwniK^9d9=!7FU`Y(_ZfFaKCkm5JO6GPF(P<r"
    b"%J$8PV)|<KuqLE7)`#?UqLXzYuInSzN8k5fNo)_RWLJA;Ysl1-GH6kcb^g(JZsDT@)8I{ETa`uqEC875xkM`b#Fg!!9-1ydV-C5r"
    b"FPfj?NukcV)6jMyO(-Fn*d4%mv7Ir2v(tHnc%rAuqtZ+FN)XMqG5UqdfMFC^g~gvg?_JB%SeX8pr}(7(lcmE)aWbMbZWYlmR%vL`"
    b"G|#p~kzuZx2q4xZ$`^FO0EbfEdO_HL4^P6Ob<oV5et^Eyn7@+Gs5F3S&N`b{a2$MI+eG3jfWPjmrYZTcg(Wi{>=TCiCoy&NnKre+"
    b"jv}vL80ZCtZzownq=kc`u;m46R5wJ%hTv4A?e{??K_4}b<Q+rPkSdz4pxd-q=PyQ*&2KOvKkYQpRBj_qvYSGNQ}w>MjYu_n#^MpG"
    b"U9g@O=T_6GZMS?B^MDH$1qCwq_#Q3FU%QQ5z}<^-OIXLYmAk`m%Ow_pbv2RxGxDxmlAuiSl+vfo(VMy&?7Yu~TMxZVT`az>5*C}u"
    b"!M0${y?Cly+$?hJpS5%AhT0BoZ)Z1aI$B`X!h5y?qrjpv`6<TsQhwooy#5Ki%_`WO8mB>xlc+duJ3_!+3~5w83^m1bE7QOizjMig"
    b"6dEtkdpcap($yD=9eIwkARviaQ_yJ#CE-7~FXYy9z+#Al2$)nzdng_W=7W6KLlb)-swUu(kwdz+DTPg}5aPA|+Ci)Y8`j!JeT9jJ"
    b"=hFVJy*L*dxRGK~ft6{X#4@)h^}e>+BmfNjST@v?pAys)x)QU0HcTrKOy1n1_-_5!DlBxUmAz8C7aKRXv*&3EkXp18BEw}&_+lV{"
    b"f;kAz9jPH{plS!5&!_YyDF7*D5I`K2=N$Iv)y>ZXwU7)3_aRFB2n!}}`FK`cVP=^rj36W#OehN9tXxS|f&loz$@y6&Gg4$3Pj34l"
    b"^|7N@{MD`@^qR{B9D}|hr`O}HYhX-d^^@exaE|EHu&<eUog7g1j_J!8qNTZbHC(YeY=;Ex>;2fe2otGFcRLaK%O19AN<C#OFfnsT"
    b"PT}1Jf@rg>H8aU#YQD)M5tBT079)rd9$ES#Za=21>8L3Hyeq`S6S~1O`_thLYvHW)5~#`aY&eN--rpfDnLzp!c+4s{4L*Bq;~xqP"
    b"6y@xD8c4UgQ?hMuJkFY#U#ho~vVqIIdX3bj7q<YHYeDjYzK9VjN2X+mhr#skDlG`=(k^qs@Z%8Y<yor>&F-wlKyWd>`HwYp@tIK0"
    b"qx|JfZpf4r<5Fv*t9tF%z_7sY&e!tEE1U_gqjey$34n1be^Uw-6L~~6t3f;u4fo5AV?*VAd%%H;?zEPF6}=^7)JHks@$FrXZop`N"
    b"3kTI%Fcbfs(ziT>EJPHW$LlF?|BK+U<Foj4K)s2C>}5kBW8fgX3Q;j6j_M6&6U^C^0Iri<P98{GiKvyG1gT%yxPc=hhR$7mYUXnW"
    b"D#LZMH9?MTZzzpsu91p}DC!6BcKq5tJ>><Uiy%}=r+Br(xr=UNl&ajkL<ZgC$33heON}NAMiZfs)!eIpHbW517|hN`99o8EaOz8k"
    b"a0+qG5Nc5QXv;CzRcTAuQnt=rXA%z7)T7?hZJhNKPiPQ9j$>?nD4o?fEMn3&{G6<2k!Waiz77Kj6%Q(#KQI>{46=|Nj;S-TL#aAY"
    b";#ro68<K^}(De!yi7})h>ij{j17<4#wtg`#gFwy2)hrue3fCGKd8Y|a4AS4P1BMa(h|~)6h^CR5h#cm_H+nf?0zeSu1VX*E4U|a0"
    b"M2iRuOvks`v(5bXEBz~r4X;)A7+ZemZ@D|MNPh^}G_kulYBQyPKEPg%mR9bN4@i^{BP=NU;}u@Jm@3U^=#LpjmNFAk+P%uK>WOO9"
    b"g{&xEA^=~Du6T!|h8Ej4U2cL!r)Lej&Lb-kiTNw50DNCg$92;P$<AjJ@`Vv8%j*4;q_zRLN0qm_J(eHUfh1i~%}B+hM5KN6j&aJg"
    b"B|QJPR#kEDjAP7lDyds3iChqn0C=D~+geysK!=sNUSwYo;$}bLvpLu|-)c=obju{Bz(uN##NWkZuZ0Y&q8G^!Dg*I(o6ken7WRas"
    b"9n8h}RTinvL-xJfEX%~g2K@k6P$S>K&hI#H)SD=lW)PI!MbaAKsUWr<MB4J!tmR*D11H$HH5ddinr2NJh#jSc=?b`pR5-mcC+u&E"
    b"%i4OP>sxU~JHwlZr=_@d1l%B|^3x#Uz#I6}tLv>>TwEd>2Yfi1-LE-5riD@5{03(+{;t%r>8ESCxd1_JW@N1l8^;j0;Ct@2cn>z<"
    b"aZhtC=7VvTh-PyIlNXC`1YAN0+~EK$CBg&QR`Sd@E@W?Kt`CK2erOuk(iXce_5qexN8BpvO-1l~jznH8gRFM3M|9wiHM-I5_YN65"
    b"+g@yzCm2tXx_;*VUToOvY)zS(iy8%O@~KF#rMlp0zY3QKi*640l?lW^x-D;~vk*mFh(H2SYb^Jym?-wL@_M#4V(n<i!b%Ma^;uvB"
    b"w~Nka1t1Y9e(v<DrgJ2uZ^l}NH0Gt>b=a4d-$A~|UKvaE4>4P#CotQ<%bv&v1dvv?TkFq*J<SEB8Qz;sBNT2D_3ff$5TOYcE{39k"
    b"s4Mq(ScQHG2h~D-%aS2f0UZm${E~8__X`X>&ojlJtBBt1?%jQi8Hv)5IUtYYi4AOsIbT6dNzunJ;4^#eZj{O$8#qY1c7?2A-Tbs`"
    b"BcU5H%MsxCokqs)e+i4hUk3uDb|SoKf+F4fbwvPVE!_65o&dr4ML7B;Hf6Wfrymzn_ejLRF!POQJ+Dth>J>S;F`NsHFU)z@k0*i5"
    b"aT!Y1(FgR4phFS{7;|dFCw$6B1lha%?46fNL9vsnNw0y++ZCRZGTMiEBje^sfarj!lxe9^SOlKTZ6wPT!!&Prq{W5c4*-S#`b89S"
    b"pvHf<k#STsZ0)5CqyKlxRB^4@!P3tG_72~9Y3DyXM(VCiHU9bf;AAbqbD{z7<9EyjLXykPdzja2j;P4i$Cuw5tjNiTatEExpUQ=C"
    b"cUb}tY^p=qcTDv%aI4H%EbUuaA{=<=)v^@uc17S3C@C{49~{5<^WQb{#O!U?0jCqe{Mf4*u+1IQIyZWM{-}+ni(owZ7pPF;xBsa!"
    b"UD4>g3}tIpnz)*0h(=o-e6tb}&lWZU)9@@lKYOW4Kbs!l4(IAf_{>WKOqs5!KeT&)NQh>E>R5)ai&{xPnHY_(Cm>xGoW-n@iVza)"
    b"pHgZ<^XYuVs3(%hoA~604>VXU$38Z_8P)_-p$kF0@x+Z&w`Mz->8XZ_A)h*|M>Dx}^fl(a(@RrNt-pyLrJBa<D=hDd1T2p0N*2(m"
    b"sd`zZT@G-AI=XvLwXO@;zD1n}%xh6S+w>Hrc7=d9Z3<bAkhwL3yoP90SKD|3T=n;z(;s47vIviN*~o&L9&_};T4mFBO;eUK?VZ5`"
    b"{tJ(0bGAAxPzw{V4aiMl<73Zlqk2#eqD0`@!9al3(_oq9tDMg$tLC4Z5xotEZSG2arCGLUM_uG=dtmOD{nCRuy8R6%2CPUx7(#>T"
    b"qardpsQv%=y0&v!mek=l1Hs{;kjug6Yjk*Y3qkI(=8C%`*pJ3(xyU&Ej*#jYowQ69RUjE0v5yQm#B6~Jv+>MFayE|xE$NH{bZ#|^"
    b"nfirG8~wT|N`{l|%`AABVj?#dEogyo1z;>=;92QLfRR4r<lga=Q|;kM5|ENlcJ?*)2`o}GtjI6n$!jLzE@s4#F{Nz_V9Qbp1_$Cl"
    b"3$lwQRh7WMsJ&B(%lt2N`&Nu}-I$Q;gCMHjas#R8-FGf3YtATTAV-`bXs`$-q|WoE;3ZfP^j883EexWPJrB{jU^c?<M*kEMln2GJ"
    b"R2z%%tsZG>6Ayz%_lNqcYbHs)AV?uzbP(nwev9IUXO&aicB5G(49aJot^R~R;@h}sSJ4>_v0|?$R;j9{w0y*u)XB54h404n9(3#C"
    b"G8vaR0@W$q`eG~Wi6sN#n>2+k{3*UAqL1MDdhNUC@s~%tZ)AeqU+Ix>%DbKqjIg@ek}~0|eWH7PY~5%Ch4XotzB7fQzf#bvICk~%"
    b"A3C&{SI}Em(IZFH+XTt+Un8gPbyi~ZLg87D+6{+UScv5dHxph1S;dqRRXP55rDT7IhUSn$OlEZ*DvrOf@Ed~4EloX_<u_Qtl7(y>"
    b"fH*B0W}m7=A{2+O!#babiEGY1sf+H<qS)d6`g~tRygz*`!dBqI*!tssc+puNx+teho;h*j(f3EZE)$h=2Ek91b|G!_xV+w)D`YsT"
    b"-g{ulhL#d2_XnXi$o-~C=Iwn)S;8R&Hhn%$EP2hT1;kW^yg?`qpq2s@zP=X7i;0zNjoqX$^Io1-ubrrKOi-nJa%aW=ws#|^6f!Jl"
    b"rtB5V+-l5j(bAmku36T#7h{{!FjXUEXHsqY7jtp-e+rFgp5?=3TXBDT6_<1n!0$mEB0gLDiU$)IQeHKN%OMWNpcMgZ6N0>(k+O_t"
    b"q6fAt?){r{?6N5?HpbJc&3!=C8k5oavu;YvwFbWEZ0M8DV%EFFB}b()0Rvy8%opQe3&qZ(IJ6NF0`E@4iKQ<hs-j|}^8K&)o2O@_"
    b"AVTf?Y>sO4Y<drw_*JHd4IY1%*pSLQTc`Uh>hi^U31do)7u9<ZD2ZTx(|RzUg&O4Tcf6l*$PmZLdi8lEv7==qC=ni?ZUO#8qWtA;"
    b"i5b3Z^4RG-CI{|MAfdIrT+Bg*mxIGpaPuvZEMB}^X^l9Vai^jy3q(zmBye^a|Nr>yKvf6-S#7iF;xo*9!Z}e;nG}C!KE`TwkG6!X"
    b"3G5Ut64LiNNq&SEPI3&Ggh%I~yGWSOQv5S|bPM{p!e+yv(+*u49T;VI#0mk9Kkw|1JQRYgQ9ya}=v#-O)N8B#%&@Y{OL7q|YJFqk"
    b"pQjQtUq+qv^-=uByD|8|w;G8ipK4QFvs*CqkBxBj6FVCT^uQfVbKFLC&&b>NAU{2`E}0&w<4V{dqNjtdoG1lK;Cixzn4t#zZYQ34"
    b"9pDN=YV|^}W~fePCHvKUQ>U7CqY!c`<P(R4^Hv#|eqS<d{wOPqV(~`E8shIPDc&)RP8|Pqy;MTcZnu)@dYEKNbdMX{ZHKM#ruldW"
    b"W4_q&Ea3Ml4LH_ms!$Uc3++Jt8x*^x*hN2+uMs%3scsD816xUqAkqe-x!hH|)IGaM0Ya671|X)@1~csY4^<qspa4*g<<MU~Eg>X3"
    b"MHX?l9+=RHDZ^YZw%Zk6BOl+&p0-f|dqqd_1pwtfP*66CQk?uT$gr;?&;#oQVLmi#V1!2(jM7~&0d8qy8BhI0{eHR)oe)^RcI#fK"
    b"mKT*Cc2Zj}FzcoSOlrbRpYr8mLih~J8S?_0Ge+-`Q}n&sN$JDTdunk&x$z<$3Lgm8*Z00*_(|<ov5Qxj&z*mH-F^DiTfNxa`3D_="
    b"xRdN%a1N-ehPBN-Umv~!qsbyU?lq(2J$m5D-h2YeWmN?nO#r&guQ$0-5P?&Y3jZnOTkRM@@JDlQXEMLvBO*|~{1^Y0TRG62iE<XN"
    b"I`3q^QC3VyrAbao9mI1^ECbU>a9E;>21MCr#6L*JDV0%6W)@Q4(lsIa6Yn><ocpehkx=$(T5J;T3d-1ROdOVO!xNCmpgtT8xIZZk"
    b"(rb$}6ZoK~We6TiA#pkT>+ao3%KRvL(YqK+MGVTYz3kPt_*;DDCA&pG8`*X@Q*_D2a$db;*(5u}4vzkN`5d#e<r4u}7^<&3V)72^"
    b"u^n|8^Vdmr$4W-y*Q$KR9{q$&v#wflRV`sKA&~=hx@tjYdV4|=?)VH?I@7sK9eITpc<ycxxuH6_rxJNW9(L+6R^da5lq}bGDo6KK"
    b"cwHagtQyv|Nfa!J%jVg!C_^XMR)hA*ihU5_iWPRoS18&&m>#*8su8O}7rjBT-rtypasWGNTb~I#+_85zPaGeL&lIws+QIg7Ae%GV"
    b"qKH&zY8&%r2ILvvNexn_)m+e(fE*O^MQ7uFqUXgi3}zEGQPgAv?bH%*aNYq6!lm&E>}M!TLXn5Ysf;VbZ=M`+tCIfF-Ygw{Jq$z}"
    b"W6I))ndr!n$iiCLW;cc!42aC9LgA`SLi&@Hz(D=-FdgaJN7*q&6d76!lKOdAe`x#uG)en2%6kbQ>GC#G>qL5~!pXIUk~O_iz%XGy"
    b"<6QC!&J$dKM}ZKs+tbMy7HIGDeTR4R&&@h1N893yf#RQ4eDQ-(^)>a%H9LDEoL}@)V@gyg`G`ENTXHJq6tuLZ<?tr0?Jw?TJx`&E"
    b"y@~_>s*<6luCXNBGwR)E3Qd~_vU=h0MX^XTP&TLCgD-^OKcgqXPh0t`uW1YmtOs6|ZAHWKtCGy5x%2X~_6AQVDShiNupI!dmNX(p"
    b"7XIMuj=~(1Du~lX7539FM77IMI<Uo#&-@wapuD7^*^#W{CnK;+dL;5;HSuDaKt(v&?zr51E0Jzd#E?+PwMeoe&15a#ex}sbR_n>Z"
    b"RQR-cxRA7+sMqFon!CUtF+~1Th1t#J#j$_}MP4v_6OZ>x#t=K&b~$U`=($w}yf5hz8@_@Wb-iQx&@&O>%x&>Aw;0@`+LU0{U|3uA"
    b"J}})Zd4Kiw;NlsGUzx>g<pnPhi^jyl=7j+$T8-6vt~+7}0<_~Yo!I$Es_0=ugJvekk@WWSnwS4%S~NUr+u7vby9--EmiRrow?*TL"
    b"rxOj#Zur<_HZdU5g2uQ`H-Shyi%rSXx0O$_2Rr@q!yeD*JcOAV@pN5E^+HNk<NAtG#2zRF0ho}hSzT?cinY?4t;ElQ57&8XQ+FtC"
    b"OcIgzqqJGlKe~=*^&D{YSAZO8f-i-ykd}Uub~Ugdd{&+BKSlIh$pW{p{59@ilbPyjWh}AokzEOUMv>tx`@K&(*<xkv)99I{A1b0q"
    b"6VaNbA!_9|tGN^XI0rV(F$M8!Cm=t%ax=^`Sg<a-l>;(H#8r8vOpn~WqSi}S0O+<70GyI$9V}Vwpbxf{w>Z~wG!W?4D}rhp`lXb|"
    b"&i0J4tzm}Svj49}+zBt7#7e}r8l@uFa7MF8PwTBu{WnA%4}(_WJT$u$JT{@+SAR;len2^l#7Z#)mZwrPnan5RCs9@7ar;>slw}iW"
    b"v{)pcpr_4bVT6~lbp~vr(KTZq6t-1Ya2(=S2~?lF0DI8@cU;mA@%XA*;P@hVY(Q~Ov#@e)_rZ~^m5nTsOo&6R=(A|Dd>1yULw%Y{"
    b"+39?T0pc(~Am*+CNOnI?udVZIxxN_7gqD6Y{YuwO^==kFq!xmvIs!{UK5|vuV~^<oNMiX1KSIs-40VtSN>Yf0#ctEdEFo1egAc)="
    b"vk0ll(g=OLaq&2iZbSYx(4<~YnHb#0{T>GI_+<nfQ#_7G;-PzD68CpfRk9e79gXQbkU4xv_lPmqE^@>Zz_zJ;gj`>)$Nl1I{I|&9"
    b"!+BFPcx?Nr?hm1okl3IYKF*v%b^QmITiWJLTfA=I6uj|0AgE&c#W>iHZ3-_5nijVdcs6}@@U4TVb@EFtTy1;)<L%l;9gE^9s**is"
    b"$Tl5NglHUCth&=TVrT6!0!2}RU#GJ*Nyvg0&5ZAS`0B8%!qUmr_=5kHwzk~w!L*p<*L=EnPNumf6X*r>QSJ<L)4Uk(t`3i^{#6_M"
    b"G*b~lrWLAH&qz(HqG@TLArd;=es$f$`vdTh+swGucd8iOHK**|rAPytbN9AS?bJ#bHyW>$8Ao$@HCUk=@DajhHIV7MMnWlMDZXA`"
    b"tq`{jo(%l>`vIZSF$z?2y>HSoXsf{zg%-|SatKF@Y_27$r^kGzZNfDe5)s@8O~>g~5lG*yM+3y{F3_4;*K+sn8b?I4NwVQY3)cP|"
    b"ecqJ$Ihfr_-Fw0~sW5f-(D_nMNN1%X!yNn$hboDa)zUKR_r2Ohf?0si+@<(|G{Bh@2>aFxrAx5)L|X&9tMKb*Wjs0@N_oe>BmZ7I"
    b"2j}Qk&`zS;wA>PQPwTT6SjYB4Tw-Q=9)&BAiZd?QjBMSZMdfetFw0r_U7i^%0qHQ0#`WAbSj2*#c*lD9W&cWuDs!ngUS;L=#Ha|3"
    b"R3W9*N&an$r}mM}=21rvRzb^W^kB$Kap|a~wRg_FlClKdKitjvT96%fh2?@bn$MOdvvM5@=yi^mz@V`_U=3D0nIpdTzNB;uUBZcD"
    b"F6rbP4)%N$m(PG~U$KIl3USb#jEW*z9@78Z83@S*S9E(Vbvh4`qwmmmm9Dp$v?3w9zm8ozA2<}{?e3ln$|RP&;!_xGi+nnB6}M&w"
    b">nmds1dD2jls_o}uJAy4|MW1mSB)|Q4B{4^JSrzON4e>l+W*FJ%7LGPIzwZ1=CFI5%NvI(dEf^S`ucrsNX|$pT<@+^aC!e5#&u$y"
    b"QVFh9MuX!+1CHi<8mR6n3PkH>>IJ$@xgpvD2+`XEtkdO(%I`o(czgEp@YMofolxhm!f%v4kcE1>4>n;m8KT5JPHKB{@^M@@W6`^?"
    b"b^=q4=)3b&yXRkp>~FZQ69XE|ay`r8s>H6H6xMQI@zoHR3OY<KTtx1o!oTk;N>!$@0k$2V)ECCWrTCfx=ME~>3{fID(--l3B!|J6"
    b"i7s&jzBDfzhgAjW2uSg8`2LCB!&nJ8yDb1o`}r2(<6V1JowW4AGVu^Li;h2g>NR(W{O+@yM3g17aBW3RO)}_&r_Yv58LdcDubs0B"
    b"^oob>q0G`i|NW8g&)@9#A!igV>p@5wo&mfm5vf73BQ@bBHxG)uXaKm-4Xg3mGMs2hT=bxZ-XBkI^JH~2Il`$shYzgX$Fc!cyA2ag"
    b"0?@M`+c5VODv*=+Fei@z36<<lpQp5^J!e#7yA1%T3^N3t747~*XP`B)>jQr~YbT^oOP^pqPB3SKP2u|HaFoFiM0x7F_7#1c$F-dR"
    b"G;HH+3K*9Cq)-QSS>Y&X8)N?W1upPgk+T4jR0|BJ9Zy8T<oL457k)s+2Qo!5Bu5h`O^3$9u;FXUdqdA32L@g6%h($Rd`uE@T*#CU"
    b"TQIDfgIEO3j?Vn1bL%dD>CpslTJ#$OU3fD=B@=&;j@(uqLwFhP`~(aiR^D-QuiYD0NH;O*_l<{F<fLpTMqeye%GFh7p=kb*HRfNV"
    b"MQ+t<m;7TwSX-q1me+*Rvs5h2>BiBO+m`-(hLuG0vEWngzua5k6!STD4`L2_ExigVwh-&d9p#QVYs4Dwf$S9V=kKb&QNx<)kl1+}"
    b"(^nl~u;}wwN1U)_(f;VwU>PNaBIs2WU(Gp5KKXAuHjXQH<PLiWXpgA#{mM%NOh>W`Oe;1%yh|)~whCBh6nC4$#)1puB*&`FbUu;B"
    b"H6Sl>3bPjtG`VB4wa{O^SE#`wFKLPl18TByX+N!#ji{g|TnSO6MPu)Ro)AOCSHlm2Zj!9e9=4M_rIHcj%(_IWt6Ml*93n$5NOpRy"
    b"UZDQJ(~RQ`9+EET#*uce$ZJ2queklj#2#KZ2Y^Nb`H5yN#rg#Sxu01c{Ty2@Ff~H6D!2Bc{rO_gN4SvYe=~Kam~ovB^;Vy6L?hU5"
    b"i%&aLBXU>*Zb6KGtZ=!TbVdMJ&+`041x(-(wnT53e0#`|sdv5pBW<`9-<%nH6~Z24g<SK10oMfipbl@u`F^W|o1%rF59!pX=^NdZ"
    b"HF5^<4(8Ii>lgQy!^=x1Q1>ZN9P1VJ3$QGs;5tI*DpUa}wY)pmSK_GTK!N%#S^+QdaTcbG9t;KQtXCv2^22KPJ-`?0g3C#CCuX@#"
    b"bX-A+GthtgHP18j%K!Qh)|AU#s&OeMRt-TqKlUY(NmLOd=Ig3LE{tAB_#h@tRq2l=I>&&jY$EaX4X>GlL=$qZJg9%o-s3Ut#-I!@"
    b"5fu))-ZGh(IlLkWD@jX>qcYZiLhU!5m93Z;v}~B7P6<%%`@MBROY<i~1vvScgC#D8GEu%gJ9acsS^$!^CSJA#d#d%Xu20HeP;H+;"
    b">aC7hXoH;E$>5@AsIC&puMKo<xEdWBRD&yM@)mHf30_(vPY0z{a-;i*SJK>Fk%P@iMuH6xs6lcULqb}m34WdINB@G`v^C%)UE5V1"
    b"#d8J75Y~IrouEXt9xw$Vg(NSUI%LmkQ+QWLg{^J~W*L7zfWen}afHRS?juT@M7P|EJrdKDPYv?%g7Gp$u|S0DLp&~yDt;CwxEH_c"
    b"zehk_2id_xB6YW#fN*dzZ;02>*=y>$_99sbxDr-TR%KLnW2Lg^Ym*NfWs<!6Ow?mwr}$>^KM9>Ct8OAv8!XcY677S;Dpw;BTb=3`"
    b">-nKc{Z-pnV%LjVPtE|97H?sL02zF2j#23FOA$f4l0HT<7k4y0jcbn=aw6d@-J?rQKS=25z_uSmvnERa)7bg=XIG4QAn-YYx^Ct0"
    b"m))H8oL46O2BKw0kQj?VAeu5W^@pcC*y57|&U;3=2K9*3N$%xGfAW{E_Q><{TDeZC!XnZA&n75cDsuw9r{)4@a#cd73H+bvbTawD"
    b"N0D+Fh3~(d!Y@oy(CZtUHJ+aZOT3-Nc`-7WpIv{xS~n2kNIKm_u*mJeW0J!JYa0?Z(0NF@Y!zDh#(eT?vWyi12_p`L2fzOHhTEV("
    b"#NN^jS?4I7KtEs$KM5(@zjqCH(eW~YhOSmgO(<QU*I)Um;I<+p0nPCy4E8`&NIq%BkKLD>+j};mSl_+ggv(_QtEQ904ndGYIltn!"
    b"55x)?UprE6UZ&ej15G5JJJJXElB%<*63YCXGHxj{0jgLQ99QGfSYA@X%Hd6uSS?_)(5ir*Cc)<;I*7JT?F8_dXrU3_gka6jE4#ba"
    b"_{&9jU2MAEo4C8JfVdjogk|vHQP|(GLYgqvxtnES!lE}x**k=i!KD+(W&zuM56X0D4D*js1XzHtjAGdWYVS1=isR%}GI3B$+kZ?I"
    b"jNn;7$d7j9tgP2`*FKxV48Yzwpt69Dc$I^Q6^Vglt}WIs3m=n(=32O+omZ^yhQFmjy>D?c_gtx8iRg?db3A$cWOi)Ks5V#MKK}~L"
    b"E+Mv@7x?m&!w3L<y)R?w$Hpv_oMYX8Dfud}jwH!=a+y5`hO_XTZl9L~)!s@RBG#wctnc#tMYV}>#u3)2k=Da%ymbb8u|>T;C!csG"
    b"0&B+By~y!?<q7t1<sQ^i^<X@RAHewLJ16&rapEh+>gUV7qXG&c%4n)nE)=9%YS+-ckj1UB^-a8anG`5o5Hl{Bw&}Pmm((e-vHs**"
    b"_1KqJY+z#O>?f%xz!i&PDqDvleRzh|fxUuR*br7_y7Z}yLhrz&vQ}qFV*F(GD!+r6cx`hiZf3sFPZ0D<;pYB5xG$b}Jotpt{U%z}"
    b"6^3gOs>NUeXAH}iRwIA>CdY-dMQUwxRU9)o5{S6V{-|JnH(j<KGY<Tm=Y}D#b~ZI;amyZ`GMKt%Dt3X|ht({wM@Tlfl>}P{o_s0x"
    b"2I38!gTSVpyO7gzSI7nXMzL|HU3SB$%B1$a3oCz-xe6gTe01eE=Cu)s+~QU;p7~G+TI-4>7sKRjx_{j$uH25?$1)lShcDP>BM#lj"
    b"noJ!U^=Z{YMAQb>+sfSdRR@A-E!SJjA5igYE)mbk1r;u*o3f{Ge!0@xc}-pbF<zPLzgFb{G_oXd@@k64<bs9Pc5q)%(!R5u`77A}"
    b"ZIIuh__G_F^bN$0qFz=7WKcu{%HK{2V37l0-4DE8t5@ZLkg2Y={0M0Vx3F;fLIaCD2<hd@T^ea)jKzKXSH8jCguN#@ci2zk|DulR"
    b"j3ood*zvnhvydrCfo2Gp5$8`TT3v4#u?=0L!hq7;9{N@-A!;cxEb@~J9=-e9{QuPGx3rQjyGIiQel^%u92rQ$L#@kYNXj=H2mbf)"
    b"<MU>_!2UBu1-iuvl68y8Uw*(WyGqK2FjbCwZ^zvq^+0$^KS?ur6MFa#8H=o`gM{;d2X-++>MVWy)uSu1oAB5l`6$-;%@S$KTXz1U"
    b"=&sCRy`c2Sy7-lOM;bE@`?784I?0^5l=78z(S1Gd;fOk4exL|i1RL@toDIa$0SL1C{E|S7&cf5|u5G$j`tLkZ7XCnD;^L0sd6@EA"
    b"Q=)7O3Y}&cyA-L50j9hG&X1$!DP(t$1e7Q!pb#%aeq%@oM0A-L8|3M;)7(j2mnZW^(P%<Sb!TT#k(2ZzkJ-cCQ94&tZh_zN0C^vi"
    b"R(Y(85@9MgViII#K<TAw=?rgxRNY;wwNL*qeOa61@A#Z-i#yVI40toCM=AUfzE3n2Pgk|9Ip3DKi;%kU9FL;gJrJ^op%ectLy#|~"
    b"08?-ymo97DYtX86gqb?89xblVfh>OXjxx?Eh}5eP4nyB|dAwW2WXCjTW^m@&MeaGRWLmRY$4J#k1nE2GS!yCN-3z3W5v53|d}4Xp"
    b"bYLm+3mtC!l-QP)UiffS{(OhcNo-vvWd&rCUfP=%KcMq_p|WQbBX??ex*fQ<ot$th>?isiHD3+qv+89tEm6njErQOqV6zhQmnr$0"
    b"kZ|4-mem<Hmb{50I52Wzds6q~@JHSnL>Hx&%@-KXoQ76x`kEApg`Qtk%Q{OS)JUjs!yUc5&P<l3s8+P^1gH4vW&8#a@HPH0krCt+"
    b"%GSUS>ORGh6Z3YF?)rK7{(C#S;@Sg+C%-Q8FHh6g%=ru`58GO;pHUcp6>O*LZ_9WT3DV6t1r9&v1|=~IgGY9spmJ_pZykr|N-wci"
    b"Ua#yf6GfgUFyPzmWUP#MpAa^ww5bD^)2*a%ox}hy1#)wAz|a=7h>>KH!<DE}i`sVO2|^F&)WsG+TK&+^q5|xUXy!bdV-#^oc9GeD"
    b"{`SIr6pz~v3Bhb`3k}oISwF^^sek54QIVfmvOjIw<o8+`|722t9(8><s#peq$Ju?e1gn;Ni;b-9w^a@}D?Ui;%X9Pb>?R3bFkn__"
    b"I}A&MOKv;p3-_-5B!G2z4?@Gn=sqJpb<#|PExy9tboorT0zGuQlHrJ2!^~RlBy${sfNL1VD}+W9&=0OYFHlV}Ity8iY$TLM;O4k1"
    b"Hxw`Cw}JFMrTQn^OX%3LwWL2ZfMkQx<6m|V8HSes0t&l0OJtx8ZbiPCR`D1>EieGtp&dtjR-UjeZMhPXW}>PhukoW!Y5F}JsP(v("
    b"yYxntA1_)~_-X9wJ_!!#Fp5yqv&PN@bgtk+E^s5CPSPZ&bXF!}$Y0HLD)#@}IrN{A5WsR)r*nzdfqUR6V-3?dt!8y(ql?2-PEr?S"
    b"W^3s>CoVs|ztv%4XA)G!@K{BL7Ld-j=TT7qt3=j7Ebz=IFYD`qe2Vj=1n7tf5CL%(oQtP%VFFW;<AxW_Llyej4t|413wmdL2gO*c"
    b"w>w~o53)Do=EE)n)DH%0tX(ykP3$%#)q?az2?7q)xv#0LHCLzw8rT@$n(QS5e>0<b1)1rNA?^^U2MxQLb@@y!wUA9Cb*8wv<cTTp"
    b"-3t10Hi^-QS{^eyz-s_VXp2rh`#qB}l!_(M&jP-*5l*+bkJ%%(u=g8yy8upXW7LL?VfmlfzPqs~VvAr!r)n$_k^^!FWo!U3SW29l"
    b"&!kmQ|2*;fx)jh3w^aW@Th}k+>W0OISx#j~wSg_BhQ}K;dV#T0t&~ooZSQm>QbDu+p#rl{Nspikb{N^w=+9y}14zOo$Tg0zX9M8w"
    b"Zo!ZKrzB)Yo_8N^%qu?hO;BJG#@l)jSC75c6n|vHHZZW$X$w#2If<Cc>UzfTl<Y*%Wb9&<{mo>3Xc?)K7>Ge2zO#4`?Gl+@C4CMP"
    b"BhbZwJQc$RO0@q@8{tO;4QgZ2q*h}2V>tOV@^mwR9ytFB<41u6MsgnbBQpmi6h`8sDyqWPW{TQChQGx<baK8)vg7oMm?yN77Wt@y"
    b";UOeO1y#uGy^ez%o~324)UnO7ne~1le9+j&$lI4y2D3yr;mE+m$24|XK*{x$3w0ahe~Q46t1n&AQ<Lo&&p)Ee3cDrq+mpMtKE`re"
    b"yyMm1rSiD(p=$U;7^CZkY?X<(mmo&!oAmY|ca;v)vsSqItcs2UaB>7<c*f;?%}wlY3avsBLuKEM-FHd2pN@oUewb{62>_u_?L_HS"
    b"bV&AI7fHE4Kis}x@1ciQnsrzu3KsHXL%P)H1FrDCRi;;zxqU&p#;xs<MEdmnxyA)-?O!0=GSOqrJE<GCwBfR9KdJm25qwdqRZuZj"
    b"w0zUOI*<{~gA_7LHHQ$})PEPoK+ePI7uAd!MHbK=Z!s4vxJJ=%cFtl@5ej;|?#`jQyp1evSTa``Z3HveKX!Z0trdB*WWiHRWRFMh"
    b")L(Y^Cm;P#9A-VPK`FO$jQ;>HpN8^0qMuo0=l*}C7jV|Ec*Q^&`A{m~y1i#h?(@j5(rcZr;s}3&fl$!e>UCO8d7mz5(5$ckY#G;3"
    b"<Yu|*xmNQCK-@RW(-Jtk2<N&!CV-tWVKTVCmTvhTk4=ZNwi9V1`O@?PTH{VI>o1shp@K^wY-8z9^n;05SGMz5k-2C^erFMxvL#G&"
    b"EQtQ=A{P<oJx&B~J|*|$h;c_`S(NBu-2w9ZWC=FPu@A3{;b_o?^X2|MC}>9^pN}w8V`2AFkcq_29ab`fbt#T*<m7xMAn2MSALbzI"
    b"D#svQ-5nKNObBY*e3xYj>5g@rUcc^w`8`XNt?{bw2AkpQe<QuT6~A6_@XD8NKHNRhn}U&CK5;DL!7%Wx7k)Xn@Hr>$NiET%ti+rT"
    b"6ifdjK6u=TAjo%sz&8IZQ;Ez7OkST!vJ7zb0_pQz#DHS*x6cB`@X;9y5$H2`K$34uG(X=d;4hP{Bm7q`5|d`f1l!8?+7HPcMuct9"
    b"U6H#@NTSRFM4ipF@MEV(u`J-q*ujc1h#Q#F^nOv$dylrV+X$X6$~mg`w;4S#!V>dA59cyqCdqw}uATkusTGg54aA8vk~GjJ;+%Bo"
    b"_an^K&}UHQ{X`4}DTC1oS@?%xl+*gr_%@m^CA&;>_mw>IfX=sG4gTYqt>X(e82F<abYh;H+=jv=l5rCya4~6R<_x=8H*+2}DI5EX"
    b"R(QU3J=%t_26<r|GrR9Q;<gQ}WpF_;LMTPO3zt?B()4l`9EXr{5ShmrdWbQ;B!JTBtEF29c|(NXnr}+s?^U(MNg#5Rc`J$uNLM*i"
    b"_g!*y1c_p1S^7t$z8#ELpvS3Q1%Lt5;s*f(Q9uwOkwBYFnD|ITxTzHAiT{Wi)$v=iyo*c}=EHplY=hrplfv5(9Ec;|<cJUUGYNRH"
    b"Yea&~_X!8Rw2-fM%I{|&re7jCZB+7wAtCkkdb4+|`YEc9M|1$X`P9Eyb+#&_Jb=nJmaEm*dXuz9jo-}6ER}QI4o=$9{XYV_Tr!|z"
    b"DM7^To0=>5H7BkYw(7Xm#8)xx&}PmQn1s^fYA;k1y7`mZN^K=o`BFMcP>Fj@NL9}r5`A?hjeKsp^h@_$RV^E^tv-vNPofXB&<<I6"
    b"Y`#y?MSgia{m#Y6;)@`Q93IwO!M-8YrhjUNI~!?;9w*drpe8A3fm$kJy{DrUmL%iJ<`_)Q9te59KNqYq>l3jO%lqILjeyGj7Ow>5"
    b"6z!OZ4p4fDx+Z8Owb?h>GJuy*W00sox+G>?gx6{|AT}2Q>p{csLa=sT<vK8H<DZYY3wqf()t2$kVr<a~%Tu7TI)+;Fp1?lBfz^h7"
    b"#*Vb~4OirDTzR*HB5Mr&QKLhSD}C~IvseTNk9Ze4c0a$$sYBkrl)QikxGh-_>bwFdj|_&j{mHJ4NP&)$pUe+C!Isjfj46$7;qP3D"
    b"gQ+Z`4g73{v^>pl{74@Ft(5(nF>JzM<vX^iZ!qqYUC6$*U#{O56byJJ3AeVUAVO#xgu8p$j%YXE;pBN_zw1=H6~F&MWa9!DWX(Fk"
    b"8r+Z}ih`dF@t+CKNc;6LLfVJrAZn2|v}a?oIFTf+-LK8ASn%6=1(C;FIld+jKHMp1okuMok^B$8Q$*F&JByV5ag#nECIsF`v*dJD"
    b"|A*$~yupe5FS_TcwQ#dX3#&qlVrrMc8zOlmhAnLVAisz8C=RA*9e+k5T5lc^EqqI@LtH)MRvGqH;2%&d?1oUF1-NB|aIt<=ytwRR"
    b"aY>_(YnF3qhf9+5kxGezJFJdURfia#Hk;KO<*7kV!0$FIpt429_YY&mwQ|@^Y>)|ke0j0ldE_%4UEq==|MRFdZ2C0(FzXB(^tJ+m"
    b"4^*nH5)>caX0jf*NqgCmlvZ4+3r~l-b^czAi+y+w|H&~$-=1Qi%h=))I(W}gxXs%@&pG`>!}B=2ta^a6?%1?b-y6V$-O-T4R~X)$"
    b"W*F0<a`5Pe`1CbABpGMdR57WG!|>CQhw;|@Y6Uz&jxN%>@xcS9|APS3hBz_DdRhl&fU`%(;;hg9<CF0<MiKA94UHMaXMXsXU;*M%"
    b"+47mAvm-g;vgX4HC<J%jP(h*z9w~uMBJRUEP5k#RJ~h&s%0}`2(P#+X^)6+z;o?Q<bd!_njV+zWCZ*EPDwcE4zLIdN3o-Zt!0BRc"
    b"W;fvnl3@feYyH^}agI9hUTJpzZrKZ)Yuv<d+Zmr4GBY_^W4YG|E}Ow%5P;NtF&GMoNoz2|OOxK3fz7v)ONW?r+IOl^*2J@@`7P3_"
    b"S+rc=(xO0R2gyt#x!4|1j%m#Y?Z$cD(?48`ETmUhJ`(~)z}8c7n}|pyC<#))YRR&+l>z9yr8MzspwjP**s6zm?ima`V)B;lmr-B>"
    b"AAn!b;Ue8q)n}hVM?J-*Ov3+^44$Z4NE)uRjE=7Z*n9a%t0SOP)4#3cBXd*bVsba0lC_BGk9pMJ(8P-sGOj8!z^b0FA{=oYCD+o8"
    b"QS8ZbSCaBtT^KltqH>Mw6Tr$3C5JMpgy=s1SvG@XE+L*E1Q&g~p+G@m+o@>=*?(>|B7KaJG}Q1nLtViFP?atO{y1T`y2BCVCRgQ;"
    b"nwba4_?ZPbOQg^RAhzO?mkqpMelppL-Ks;w(Aa5)?B!vCAk@!e<D^$hL@rZCBYHWO)IsPq+f;`QMKY@~{e$#=F@EH7Kg0=HsI9ny"
    b"+MH@3Pd0(S8hs0$Fc{#!rb!hE$ID2)X8NdQ&vw_VJ}1|%#z{ew!!$NrtYfjy%K#rH^!^;Mg*hZFkwoq}e(lO^^tv+GLyKa!3z?Mq"
    b"_sbu84FZjLP8rFBAkwhp@eJ#}zU;k-4LV@FIrn3`TGACDzr@``eDT1&+fm0^qs!M$UaFL{H<Wo@=1jZd+w=HriSJ7E{9ntnk<YO4"
    b"y?a+APBMu<j!Y;?sQ<EaYrHE{QZ0$xc3vkI*gpB-EfofxO4ix&|M}3Sjyb9WK!TcyNJIT9URwz<ZLZXOP6$?lPobjHAQwBl_$jxg"
    b"yO4qV{8O2jdbHR`Xwu#w*nL`!(Dm(KvLclT^7q%&4;e5&X3^gFG`s>ELQ)2L`C0@&JG9NR)E{sGOIKa~i-F|?fp!Ug_#yGX2cTM0"
    b"i=ORNK0TPd(flnwNU-+vb{m1o5=hvQHK0}=s{#G6^f{0w#Lpetb~EP<FNooQWcymJ`an-gnXuODj=cS7-2C+K$#Hrnijg0JS%*QP"
    b"I<D^B;2Ghp$n<W%(6H5wf&=Ny+2F&A#chtwXKwp98>*xf!$>GS!u%SzFX4ooHC%SkckQXl)R>Y0^Jm6cm(SzBIWcn%xl<Z3Q?RK_"
    b"aCP|fOF1B;X3LRN&MwMvjKr`2%x4&%9g5VuyfK%jL%25?eoqKxgHOy;UNP?3vHBk@D!4p?lk+L>yq!46N(e%Rem4C)4b$D*Po9ae"
    b"V3TN>3Wg}XFKD!T#$ez#c#XMEG2h2@I32$P#G$cg2~7jEXaiGOT{?h`pGM51e@B@Pr$E`AmB<=2-wWlyg`j_eqTl~Ygf6<NeZr*o"
    b"7KGg2FztRPnrnUY7&tSHtlv42@U%tY9ZVnt5l!LIr0pxi8rE(6C{E0WZF_y4Ub1HzV<%?&ZHJCxfaU2{q+*haNmBu%kQMx39#V`V"
    b"Hmz;Sj;}q5VS=g+vsA=Ec#Rhw;bt4ve76c{=<E-wmQS2llmcCDxsER?ho2<OY^(wdeu4x&qMKCuF>YsFw|t-+!@MjBFbr2-O}6*d"
    b"D??BbeYqrj{qToJPt07J?@={iq3Vzg!z!5LQVL}UqP1>&f)J=DCmM;UorRusdFDv{gO?(|qm#YU>YAWM63{*+&M9?(lY4T^E9hn9"
    b"zzMAd(z^mcA8PqDW$KBPR3>DJBQQSjANV4)rC-<v)%p-dbP}HxygI<_rxKl2BNMnEU3c7KMQW|{mr~l-;MIu5HvF=FQmjqeatEc^"
    b"YZs8h>SO~}s1cJ)t4e>tU27?NMn?VtGCRj_z6gy3NvhlZtQq7x;KEe_S@#j!Dwhm<p5~Yy-nSj5nu><&N~BX*_U2Ai$o}v9+pLo|"
    b"Q{@*NGtR3$Rj7LV`1dd5!_+R%w3lCal7&@Kg{d|*|3#CDvi;ITdt*#C_`cYaipqJKn2zT`TB3^F)wz!#VedEus=DA}dY56<eoYJe"
    b"0R6@4pfM`*mxrsQ9BO}Zr#68|*ol+=Q5<rw>|e<4xQiurRxj)#PKtid87~bEL7NW(_xB`qK$`xsxcJ4Pp=f~7!7Fw$vsR5O_IX5B"
    b"WuFlAs_-z53C2~IMjVqjvBx?O;A;)Oct5ago~JBxP8|I`4(>f)q3?X_Qz?+WZ8`8xw=F|6=O=6eAc<Y30IwguTtN=>xhuOch!>)@"
    b"1m4db4#Uz=gENuzSQUA{abmCbg~=!ppk7bY8hEGA4y<&SA|q@r9HDo+x6nCSWczOm$5uV7cUF1$pC~hJtBPnAfkY@PAkf4I<xE9s"
    b"d?7BGVMtSl81?b!pbYbLF#1%9jqk+txE1c-?V}ATP_1gf!CMMfpSZFK9_V*g)b633i%d+uX7IuaK&_Z}nz)R>uFtaYVG9|d6nTt^"
    b"y=u}hov>_smUfDZ$WDV|>wF=f<yGT!m-~D@=4@P|cLtT6$lEdrwYotqFPA%Mmi+qI5D7G5QZ~#I@CriP8SY*47u|d^9#~IvW-+lJ"
    b"mi%B^p>|c-rbqx=xdul)Rp?i?ji*fD@XLN3f7lGeYnJrxsoN6jk^i~QC`*nP_jROPAI2O14B?~G_eNbh;&0r41(AOh)fRF-@F;Cz"
    b"9(UHjfZ3S-0!HzV^rBos<@XPV)6O)crxRmI5CLc%#;_U2&4y3v$_`=C5NWh|v^!5#=udjz!FrO)GO9<tKG|-7EdGc-z_3e2WAbjA"
    b"pvF$mioMLDZb5~pzgRzPQLl$TU8*>h7DRP)2HEf+l$NQ{%Cj-z;NhLfx}s~NIfx%_F;^Vu1L%1(=u{g%+kl;z2**&{Cd#N6=Opc?"
    b"38HsUZsN9hq4X>N8p3}<T|xwYV>zt3f0!wG6iS*@h7p-wLK$?CWe?j8#f6Sd*<ct-0Y=Ox_ngrRaGhh-px@|>$L(5O8S{^P@cSmL"
    b"r_v6<5X!9*{oYl201Wd9bRqA1CY+~}-7RR3^Ejj;&7r!;z(g{GIfW#D1}6`8#Vzu!?43huOhN#$jwDVU`j3g2phEgywhU#CvW!TD"
    b"y>YW=tVUL{xb4M<Xd+PNexD9x^r`T4fkY5%!dv`y_@Q2M!hDS?AaL?p?V>YZm$=(O(7g4cvB%ekzTZ*x(vgPR`nwd;XzlVwuKn-|"
    b"r!xd@dLyH4G@0}j!I?R;#=IP=RE%hkUPVo#T($v&(StAPZ@If)jW>(v-VrfmTGG%<JCuxGWNgxgH75-P?PRfmIEl~)we|9gkK;gc"
    b"jL-=Rn6AE|FV)u{gBb$`K7l5|9HXIn8tskq=zVv#KU1V;fg5Q2Si<C=7f0S-Uc1S_^10PqBxM15)}Jx6bEouT2Sw_74ihz_4tJCK"
    b"UUkJysaaREZR-N5M>8m3d$O88OT>LEI3rrQXIF|Qvg~VIcAm>zcM|IJkav0}LZ}&52H?@<E}nziEs)h1ZCZ+Z4J#G9MbU@FQ$?p5"
    b"4TVJq1m}rhdMB&2w?f$st|@z?rrXw`0NW%6-!E}b@$%Xm?a@gN^G=gV32!~Q_H}N<Vr4c8x?+tlCn?l?u@c22Z!Y!RDr9PCLt!H~"
    b"_D{^p%O}&&WDpwqW&ZGBTyfDXHUeyStfc}CjLpFMbyyU%K^J!xr@m}K)_lVE^+oAEokj4s#%%og9Ms(O;$OBB4_Uk_&^}clM@D^9"
    b"hE&(Qe2O)en@2(j8iOBsJK?jf(+AJsZ+s!Ap+yJUC(431&+&-&wkLCdbH1gkC3hS>tT@es8VHM}4HJZTTc3f|%7I+|rOUKu+qrd;"
    b"#oarat&VR}tMaj;dP$9e2^O+i$z0%9#kc=j>bwF?rehf<7?Hvk#YGH+vGPoo4ZrCxY^m=C*mMy&(tl7(WteqV2*8pHfWOAs(?zy;"
    b"fL``PtvjUAq4R)}zz@w`1amz)ke~e;E3p%fUEtCqt_lhn3*mkIXf21d$1N1kvY=Z2_wCeMrx-l5`jU~ZZ>7#E$?$FqEf2$LQp=dJ"
    b"f2>-t5FH+8VyO;mYHH!)tx?@%Xf^}AI0B*jziO7)SEUGefnl_e@637oY!7vnpu*WR8;#S3!-2_RS0ontRr0T7-PshvpmktX((0~U"
    b"y-<EAp<<dAvTuSU7)}yFGOKFnLG~Yc?HtpxHOgc&aMudsf7CetL9jPjPqc+z(D`}_?zp1YT~{$Uq4Eq7hm!#?x=rbLs<O9h(B!S0"
    b"H1G+?I1uhUV=*dle!&ClEoj<t1Bt<Yb>z~_S?|&Vt?#NjcsvYr)lL6Ad3%1&-nlsTSvC2M>>zhvvTZgu(E21<xV+Z{iPR$(Nay5R"
    b"oMr@;F!&^p3&BpiqI4t6(}VXw!{c(+`I(HN_7v1)TsdbIO0CRt1lhR`(cSxD^SJy&$F}ukA7I1GLaYH%u*?d8qZi*xfuoJ&b(cN_"
    b"v){O~LXKC}jnHCY2y$B~`jB1v=0erEM}31g393q87!K#3xWV=2b|ds3V)L?LrIn3zY<!VJvtk`PKMDDhHPLKhOxSQyMo)bw?Aa+1"
    b"hu}kvpdX}w9X7=~5Lc!yBv$-oqDcb#Y1UoAIH%1s@k-1Z@7yw~5s2u~keAHUBStGB=3JKxj&{lO9Ct3SMm5Kekk(huy=D7=vO)9j"
    b"LkWC>5~eZaUm&K$v6lJE=B&jEU(*j6zO2JkGw#d5gb51_#UjYpl-+y9IdDtiB<eMfG&i+&Us`ZFnC%A?P&$mTco@Qpr7630nTLeC"
    b"4L^2$zW40o%B&B2fg#yEP?t@mi@l^0z@dE>4RKK(q`d&wa$mkQ{OS)lCTAs_M!6TseSL(Ai(Rg}NJ`_4Eil~5p|zJrNLS7|s2fXE"
    b"^8$)FJNwHjS}8ivOXTy^eo@vMk8F4V;V6>_BoKb)XcTb!WZ|mVgBOLgAO+;QRQZ$8d%V&U#xBT<KMq^1GM=DvkLh5+nxP8zbP&R0"
    b"uFRk!>_`+-@*e{2jIo~V*P~phP)%DXUU++~q3mO6Ze>z8e4!gQ>fBv&RBs+y3k*Mp^Z1St$ybSG2vxar3LY&%HjI}NR3kghKt;v`"
    b"%Y&kec-_SU85-6Z=R*>a1*G98JhS82a@`Zax{nq*pMXqnwD6}gu(xH@r76CZZ>$9THDtzfsj}2F9iL#GXwHGQPePaXyhc>F5J=V;"
    b"`;v_ttuCo}%JEH|-6$wj%1{EzxB8PVQwpeqk@5&f<A+k~>PT4@=MwxzFp_iEA-2B4i+Sh^qJ;~NWN)-t*z9X(@WY|1d`|cJ8&WMe"
    b"m1TNjJtHAySiUl?TueX%3tVUjaI2^|59OoWTS967hlz+z8CGX246xJ8CXImTvpzX~Ws!*5;49wEM7B>EW0qBrP1CN^Ysj<)O`{E9"
    b"zk%^6*PhSPxJ;#H^}?6BQs#Au=0k^3oEhVxf;+CaT3hAlC;3oIOkSLx3W~93R?#rp10o4uls~D#a<$NbL;h_-L8SC%5a_}T?vg{R"
    b"ym(P=O137p7w@(^EH5xYnT?=rEJIWknY12Xb?8wfaimWZFu-H^-yyQHm{3{eIt&7JLbMQP&U{GB>z+)K-^$k`_3{_XT~o2Dj+Adm"
    b"fbz?V6pKwr73@qj=}+~Bbs>=)8j0#8p*58qnh%{Bl(2;3=HcnF_oK#zd*Ni!?+=7p-CgkG6?3g2iyGr;n)Qy`es=oJ!Bhl5&?@z`"
    b"OjxJ*1>|uA)A-MPuX_qZ?&$Nd3Re6nVTNXiqNf#kyVKpNC{h6e;~PJtP;3M>z<6OAI|S7mBqLjz;lwLwqi@?h7{3)&@%vhwiT;Q>"
    b"O`h&DSpL>D=h{!G_-(IKC>7rxS`=-s+XI2t0b6WzTX>Ng?>IXQC+_rN91u=&=Uq4&3{(}}xE;$wA?jl~w7WT46&dL#+E)X^tY~qb"
    b"=9T2QUSB54me(bj;AGc@hv53C;xap$87r<$Uv~nDAAvgbFL(S=2iVCDk*feL1Pl42^>1Uj>#K0iOHF;Q<y#6;B|~ZYNm<T||6tbJ"
    b"LwZ9Do^I26F*j=_OVTbxZgqPu->&eWfc#JuzM}xvhRu%NgI1EUT1esd3^qaS61%Kl4So}w7*nSGpdRS)vVVho>b(?Bw1;+mW*NX0"
    b"_P{sefvCZ&AXLO8KBnJrRRhL*HgK3&OyS+R&|en(<&(_5$!&il6~f%VyxCy&RKUTmmn~}l*MQeVvI_RF$nCEPHOZetd4RI83zw<}"
    b"rEQ{Uux6M$k1-_B(<Y$^>xocJ=Y~<k*FDM!rJONL33+XlVng7DwpET%Nq{1B6oRLK0_}Xs3_Cg*CoZygS#p%s?9uj}?lJ+Y343}w"
    b"<@>V)VI0r-9DmDwZCi#*YNUNsh(yd4Es5`{%<_B2sEZHOhHQ(_u<ge8j!e%8R<{qJu-)Mr^iCwc@1|tRfT{!_gKOPZe2I|d2WrTA"
    b"Gslb)keZa6%lq1Aaz3qKmY~drEWn|mOP*pzy(VOV^8in59A_wK$veu82Bhb$5c-vps3{&Q=zh}gwK-(_|KtW$WlGnQ_4!jsR>2D{"
    b"YXrp)e-51WWxym(UKKD<Dj+vAaan|ZGm{19@=@{T^Tc5H>JC5~KEwF1<+%ISkY~sditlzI*bDbOgLnPKy0-V*c7(e!H^Twep;7(`"
    b"s&;`NW6M?aCwR|G?5<XV1siV@oj-}1Vcu8pYY+N##i^yOK$o)}-?zugmvNiiE!=6J75Ojb1p6wUj~OdK2WrU^7TvbqOl^Ot709FQ"
    b"u&f26!$p6=+Zz6D8GO=1a}2Xax)%z&TVh?~x*OL0We0^L+NZqtzqmS=G@ZC0uy#U^@y<-<E_3DlMEQ&$o8oJ?u$^#51H0?G?~fm4"
    b"M6)w7YVEThJE5ACH(7+Comk$;fAR$;*ZVs^AB&wgj!<Jq<VdmyYJbNRxOGRjjq+1Zr<qsao*nb8m*1s;W!bvOL=YosNO*At{@&{K"
    b"E`!cPX}oj$0&^2M1m%2e96WSrs{c1&xNQO1Mi!}HZdEgp0~ews*I6;~@q&s;^_Lng;T*1>EZ)KGa-*M41^f7JT1bn#Kz+Ea=O4av"
    b"AY7lwg@CZcCp}=vEd@Y7*uu#L6Sr|{TnRA7rei)v(;Y&syaLn!Sf(f67a<hl>2<G2NR6s(JfnXFsx5+!;|Jnh*64@%`!!bExSB-#"
    b"*-RAx=uyi%9%{^pepB<MdFt)TY8M#x&~e~3TR5=Hy5f|P-G!KFokLg?@s)SlJft%u_9q&=YESCD7R$}zA*pWg^>8V!sX-}kGyrV!"
    b"P7hvC(g3gxe#<n?yVj}y%4{ktFxt|C^Y(y_EoV#fB)6Mv{AXPSCT5a&#f)UX=W3uv@0wv#p~vJX+StL`>Ytt!R>CwqQq4i^^_+0`"
    b"m^2hos8=A7Io4F#GM2i8lTj9h8vSf<7yiMnmfVr4)A5A&AzlNyoc%~z??<+K+MauUqyO6H#$VxLmkk_?7xz<I`3A{|Tp=5|+Vf$s"
    b")rh`Mdn`5%Sa@@XE&R}%IziJlcPeJ}mW0_N@Uip3mGs^Ta)fQq>V)29`zv4xE^j=Jf)!uB#p9%K27OJ%ll5>dV?7118DqAjI0}r6"
    b"oFuhD^m%Q#uIBNUtAFbK{1(44cR((HFodN|_PY{@enld`XAD^tQ_MP=eev47*K>?((V!_u={4qFOd-!Q!NbLjlz*=&(rQKoZ_XQJ"
    b"fc4NRCf0TspGg=@qro)zpth%-nwuJ=QHe06@urEarTd(E2^Ljwn@NUlE8pWHp_xCl_p!NNlfRj?%LP3unS^%-e|{>`g?SsYaW$e0"
    b"w6N%EVaNGH{`sZciQREx#;iK=(-8s25@5T*m0xCzkld7#94PZY0xZE5DUJ2e4k6trsO!?{+^G-*-NB8bT{iI>KUKPJy${0N$+Vk="
    b">OnIp0N(=sCrD>PI(S3D!YAf*aqFc5Q%{=Qk*keTP2VhV)1RDE&`1;^@EzJw?C)t~r-SbPA})m~)TlnRY?*z~xbj>d@r4zXBVtD^"
    b"1HLkpOhnp5iyF@(pX~a|U&C;ECAP*KPf&TDB1anx+3@iV#bR>KYn+~~Q2ITcl}7wFJ~1qnrj65&u58(f#3*P#{28fT)uC9{$cRl&"
    b"fWettaaRs!$>E|3a<FK-d@0|_Y3);=P9WtL5y$;+FZ<feGSnp&ZH)&<n;ocss51Qs4vDly)YQQsu8P1sKn49IVUDDi>zJxpd#M`U"
    b";(Kf(-{+zx<j#d$m{J&#lNXHz=2Z52azSBvDZc_&LCxu@N(h$6Se-U`#YCxIb2y|ycVC4u|4EN-wPys`H`$ndC`lNqJKl85k1@V?"
    b"3*<C;c)GPp5^@L`zA!W=k=7Q^RhpRC;rP4lIlPJL;Z{QUZcN5E@~a~5yOqRGIjgiOyk`Y`xPgOCmr}f0eO+5%sheBu8vBqlfP^ib"
    b"Ak>7t)lthK@5CvQw6vExBK$Q9)9r6J96M_0=>N$<w@`N}wZ>@nvNq$pQrrump=pdxnc*M6Y*6PZrmog=HseGOfCL76%k2YQv_6aQ"
    b"$^LWpBr;D-7R2iD^WXr120FsI$KU0v2abywC$M+f@K*3tmyr+4%lV?2<))5U=`Mf!*eF+kHUrQyDRyqO_zH-3NNA-sPh73oaeo^9"
    b"L1I(BJPn)P)xyIe@XeH6X#nbHW}>o@$-2u0({&1(@%{!U+L%q&)pc-1)t|^BMhZ`cTD|>s82T|!KrhG+Y|r?>OzO2y6=s4t7UGxb"
    b"f<^u&6mLvx$qRl9D86Eb26W>o;?nb)A!9hH>X3*z&|}<O^R8D*F%1ua>MV(4l$O}@+a11-Y48c{5UN*{hnO?ck;LT%m8CG%6*kGQ"
    b"Ig`;n1I^=#1QooFaA|ZvGHDv9RS-~^9M@fs?INB#x5{YyWWKYH0PfG@8oMg*%i;LLLYiWbT4gA<7~M68-$?W-(l(?u^JKW3KN22^"
    b")6Yr~=hFG?rCCPN9Unm~u_7F(99sypwFj8qcevGJVP$g?`UA$?{4{|egyoy9yneeL0!}@Pvr*RVM+s#+anYkeS_NsI#iBv#3bw-}"
    b"dB~V5#itL3b}Hlx@u1fjK9vJL%(-b6*z;%*V4zDlaL7es$!Z{5!6o8+clJND-Qg2@`JTW~8|~`0wcQQJa#MI1OJ3bj+8!a>T{Oy$"
    b"#bs7;ZCP3slwQ%8JIa$a`;*Zkd*GA}k>qJ;DqynuO46q&mD?eeiH~E+l4khE4%8s|A>zSLa7y>k&j5EF59(NP?nA`c%*``>DdJW{"
    b";#}2S`T3L`qS3;GBb#ARI`B@)YWo<oQG-<IX~-NH<ewrxN)}wqK?MQg0!@Y|yx5(=M>gk^r*Kx`feOx3PA%(8;uQuoAKF<$sNEby"
    b"Y#i3zMT%;nRmR@PncN;>vxYZ@95d=d2>$dT4L$c>=Ve=q6IKRm4SK?F`gALG`m}8LiV@`%X`<jz#$jiUB8aN!S`=QI%`BkQDh9s`"
    b"04^XXoNr=rp5aZ5lHln3w~hvbv7r#9@JgtDi>1}3>riGJ@6sK8W%&rzR9%H_Ydk|2ZR);?<w#1Bw}<f`fC$LAcJ}_i$WT)KRkb=G"
    b"%HP!%=OULuFUY1&NVLrRMKN;oa9YKniSXj0BqC<SFwQmKwaMYC0Y2uhG|Cs%Y&VAbO`nh~@&ikdE<l2lu1AkY=}!T!#QDF{@BfQI"
    b"BzNob4{f=U)GxJnf{B1C6oTB#3^^*-HzJ1xvTYEO!X{t&EBDUq*4g_=hwokeE_}Q%vZA+HGQW?`Bukdc`Mf(Y?5Qb?nAmUJZMiQR"
    b"*fU{|@;QuriG%k<h)L)ebI9~*$pwDM_Fu3bOdz3I^Zt6N5N&C(LqF?|@qUB}H1(`JxN{FxEU`5AmTiCbv!&D)S}P?7t6y61L@__x"
    b"%LZ{pQ5%olQ9v-5t~E4iAvbOajK0JJ#1Q!JemKHzWjKu4$pqxj?oO~{YdfZAG~%KDQaO~DU*3G*TvX~RY+g0l=rczY<?s+R^ogC_"
    b"u5J~8*Xp$d%&~p$$s6~!P2+729bWuzk05C9C_oKV{;IUH50<o_REoio5IRsCNUu`_6ofm{5l$)5)CR$3@o66Z_Ej&r8cF%S4?Qf*"
    b"Q7c_!+_>lVABP7Tik<)`gmf8V>B`JSo<QLp<xj{ddRX?d?LC-lqtPB}`LF}DAd<Ki1$b-CvqP6&@)+A{l?d%u)ZPgwwJafE@Gp{q"
    b"z~NqVlQX3ZVuow7KPA=8o3ZO?tpqdHk8>tV+aP_zP<V5Z0KV{A8V+k6u<hSEh4}8n7july)uIop;gpcbULzgN`H30vRZ7rYzO2K&"
    b"z2j-|<PA-WQ2gD&+jjhe&OxywS=UwpLMGNfl1eSA^PF#Ngt4XR4B;3XLi6u&V(}U95t=f-<A7Czia}G72t>81f9G`5qfJ<SI&b#R"
    b"(kvM+)qug}Df_~%qg-c~N*qS@x{LT}n&ayqL{}35Tu@c_nFIWI>cO4?iI>AD0TD%I+FhL7Y@$dS*3J(4L_wn6ZuxLA+O&x}gg6^a"
    b"Q85S3Sw0XHSJJ*>8GNYC_$!XhSJO38j0x&KU!I))tO#&lITzA@Ww5hGY8V^2-L+KtZHUM*Tr1c2g`d2c4e%$Z?pz;Bx#+Qs-**#H"
    b">4fId^#Dp3p}BFZL1=e3r%YpAU~+8<%k-@{bkX_yA+|UkYjx6B-sp%TKiMyu{CEl)TG)t>Fhx1E3{7u?A8F3m(|hU8G7rGiV=~#2"
    b"j3u<M9asZ)t)&K@m;_mI9ugdNexxg_ocT72evB!mEZ?cK8CfT5pV(Gyg~>RI5;@Jov0cm>P4_(VoH7PQ@q1e1k$DFz-${d^kkJO#"
    b"M|ESi{_WVj#*eyzcUvn3Q5ngujT+rtEaJ~g93~SCm>50)KBH558)CtnUa8To?o*qoWFB9j;RG(1(T!q4ots2xtf&6RW)p*(NBBJU"
    b"rKui=lWm$I;#CH7)qrZ>&pRqHa8#V;@jGxKrc@}_3={SrFkZnl2bPdJ^C!1b35H3#L&$*3n`|7O!Bi`~l#w8Hudo^=pyBY(`1o5?"
    b"u^5ucHJBl9F+aMAGov>3ZO?v>a9!MTCjMkLC%sGl%5aeC)0XIe9{-j`Yia^Iu1LepR#8_BTY?AH(Yg!-01<s?z8*-dNv27)!9|x2"
    b"u{M&{YTDw%xg#!B?eXcezU_B%w7x)DrU7Q^Zv=N`Z8HWeTCLu7cn8U=c_r|8P3`g&*UMJz(Pxy>S}^a-=QMug7uk573gkN+&4JLv"
    b"ibG@FTq-Z<fxJpb_7Lx{@l?-^4*j8)NYP_5;nR95b&N{T;6PI5B*1<sTK9Sj0$~9Q{qS<F9W;2|4|Uyu>3oo8bS@zS1w`0jvz(v8"
    b"H_v78Vju3E&Sjl)5*taZN3dhjfVd4Hs0T1m2+g`5dmKr15hKGM`QqjCXS@|H&<xldoT(f{-4{W2;z)`3w(jg?t#<;Kcq|`RV%!X!"
    b"s_bX0MKwK%cYDCMSxX+A#yuM>JDNRC`x%0Xn3F+ifb!^Ohqm=%&3<h{TN61>o^<s1i9^z&Uj>gJ@LV3n7ix72r!y*x2#crW=m6$8"
    b"ZH>#6H9U9Z$aMZvdH}}?l=(JE+`A)q8=B#DAcMt2PUI%r-8P>zvl&w){CA}bU?e-qH*|=RkKs-SSAQL`R<&O7six?!n&bFjTHv%K"
    b"h2iTdNMuU2QJo1fZ!xEgjtt!@{PIEh_FN%WBAYZNI5%E(%_8J!D%|lF>s+h76!;vX$mW%}#voAfdd1W0SF#0QJ{z{E%irfU#j4h0"
    b"d)-#h4f7B0+Da;O?LMZh1&}_zTg5#c17#_(T`>;MiiSyjwrufAvFAIx1Swu6kWFx!Y%SCduM+6=6PkN;5(qj#yrI9{*y@H@jz5Qn"
    b"9Pca}R{nzvwNV{xYUSd44jG?hzIuyaE1W4y<^2e+Q%;b|Okrj3Y()i)f;gT-+eMvr$bfTk50uwVPT$)zhXc0RG=91Yx&%@m8Bj#9"
    b"BNhM$de*K*%AN~~2%-!&O6!)Y{vR~llnXGFs^jR;ju2qkW1|w7R!+2w=K)Q4{e8NXs~n>a9Jpas*YfT9jEzWPvGePDz<I{P9Pw2B"
    b"i@h6h%H}1imqz5pt>M_F&UI-V7e7cr3ZP@!#GMNt>pk^)QXi@JKT3oO?Yr<~@4ftne@AizJNBJcvotM0inS(xJS?G`B1&6>;Mo+)"
    b"GejmO0s~Z>?)kGI)$4us&64gSsN|Sf0Qv3at<R0DaQ=({Qg`kAJ8O<?;tqzaR!6T%;N@f;7jeq?GrF#?J0^b2SXlXql<z$wYt<Ad"
    b"PZ$}*?bUqoAIA^_A?Iz-O<>e%wfWuREiae51(!<9fv7hXicy{R0KV3|uLz0*`8h-dPqbM?C}f9fj2wgngp3;>7EGj$<8-D#P>YLl"
    b"g&SP!x8R)bSx!u0X}ookvhu}?@ISsc{?|S9N%|amkc>9oSz>Lx!tnL1b9`|th&PGONHOpUe&Ztqm8X3{GBxvk5z80LQ=O{I`js0*"
    b"O{~_y0_sQEpBBmRA9?HDeYCIl>+48{I8%2MbCOJmwY@3moL#kOUCwQYoa$?ccpZU(63*A9+u#!4cc8;W3NOI<2<g&YPqC>$&|XMp"
    b"pgOe^saHn*QI8pylI27v0hP9NJAzrl@#9nPILZ`+fN`LW>tj3s<;-+)r!egUx^{7t;LQjL#zPAV&#iZtKmwj>YQDN}_%ChakjTa*"
    b"<%gu5IdgGKGYYrKDcnHSR2tdqCu^77FWxD@&%+u(X*?qB^5j&m-hv-kHcpUAV!-R(I3taI=R(<Cj;?jC&``Ni0;ero=Sq?zR4|>g"
    b">w@D<7$?HgHSK|EDa4QPbA$sQ>h5<6^V6b3KOR}Cavz_nGS#0z26|6v77aHMUaFA7#l+Y-ZV4C_0UjenA7;i3HI4yaDAU3Ab#8F+"
    b"C&6a4V8##c-n3*${pItbYhh)$jfMPR-Ox&6Uu81erID2V3#qm?k!I`NVb((Q?l-7g(SZQ%IqB6%);$4+)!5wT;)K7~)?-Z2+=UO6"
    b"?INBaF9`u1ZlIDuZVQdJd>L05j&@m^-W;L-JEKVC&Vki)#dS|DoAZpOK`Za(`>avT=Uj;dONDenw(%Yz8ZRPVRRGr{?4`n^zSern"
    b"I0%<bi8`n<Y9(l2;(#(;7X(GB_tXAU(ooTKhVpUqezjY=`5%IM(&y|w$cjY*^Q)o|f+Kjk-JMir7A@ZDX+Xlw*06IqW2Pvj?D1S|"
    b"taTJYdwn<_Qk8}DsegzPn>&1IgzrFS6UU^}h_J|J?MQgpTj(1*fq1wBA4&B7_RZ}vfk75nh@Su_DTZ1$5eEYUT_&O$|5(vXtp3K<"
    b"_|-Wy$Inj*NlvXK_OGk@S$$}KC1cf(gu?zXMFwz4YoAD!BSW6n=e&mr%!kTWK2>@CHxwpa>}{(L!;hvmI5b)vKBH`AeX-}qc|1H7"
    b"H^7|<kS=sQFcb0Vekp<M<Al<ASi9HjM1L2JQ~8)D7gY6*FDk1&MJ{1m<h4Xh3z;6do_{=PioB(jCY+mh-y5Pb0`K|a5O;TORzcja"
    b"Dx6NNJ-8OG|GSL4mH6IdabqwtVKj_x5;H2iOBpmqalS2VZUKvR#4eOLU|dpAZZyiuHxj&M_&6W)PjWKrM{7YHmh!Ly%ba(bbIJ$#"
    b"F@o83#xf3Z=cE2s-H{u{d~mw8_5kJ?s-g&zVIY^o9AQ|!@{63owdX8k^`bT9vc=z2<ER|2tw+6O(K_0z)RX%y#r;E^H`A-jhM0|S"
    b"E<AP@j&M55h-6CZB;SJzIi~qO_6il%h!8<l#*pOx=BqvzGR$W}0x~!*#37k4Pr7JHDJBrBJLHG#1k+8x+i9g}Byn>>ZU({W7wj;h"
    b"DRR-m>$-=wYOPjtBuFDB+Iusw`ZDIfISQm-Yz%9yqc2u|LJf7ju%s1U0(-71Bqg>Di|CJou$TlVD(T~1`Iy8ws0bZi74Qn!9xHT_"
    b"X)lQOx>v{xsfT~`9X!mw6!`Fhw)Xo~jat~Yen3dbm<C5=db?Cqwg661v~pEa$<e4+MIyO#o>VQ4ra;${pZAGUF=a2_S}UEgZ$XHn"
    b"6*7$uyIQ&Ys1SPQ&B-zq$Ty)z*Lc4flZfR%K#0oaNeE&?6}Wvm>-IBvCw^qc4w&J&2t!5$MXD`5PGma%)AtrfGy~=W$l34PlHqT&"
    b"dh(S<R+qXD_X1aUU@h#@<V#l1FZM|62CX$bt6u~}hq#!4@cTz(okbr}bSKQHP3+zvvX0sdu*;X>wO{O5?Mv-kMRrRv)gI@+gHL&k"
    b"zhUlNW30Mz8`#6=J<N@dOZ!Z<C#&oCkuNRq<<~g_EJZVgG*$`Ya<rSq#kUH)X>!#z_Cb7GHD9^g2pZ9eiOJ=f*fpak;TugZJ+??x"
    b"V?bC9_IK-DfGtFFpBaFl7^<S=zD(5#h3MKP!ln(}IYA(yWaTZGB*T6`Q((l@c@al60<I#sndyc13pL;1>nOcEVW}bNO6i?hV?f#f"
    b"YkYq8!-DN4EI}o19+g@9IKuqpKFbt9A|fEJ0Qoyt5~QkL%4`We#=u`}$d{XRh7kg>1rB!0&tAwCrU8v)T!N(*q@g~Yob(Cz!)@tT"
    b"PBr=iD&O+Q2j!p1>6T~La2|medY!C>>kS=M(s}Y+Fhz>D7$vLq9!&)yhgmHDLQuXP<iVTH-@s>2`ttOlfla$5_Z7d`#kMj!CXFoK"
    b"SVC&ii$vWt=MFFWj%YKXj?ss|O|tTKS%=BOduPN-eeDMEh+3&`<btAaVULxLwDX@VTrcY+4zBXkva@t`gIVI(Hy5zfsZ<YYTMD{D"
    b"PjG~G^*-1Qoj0b@X8L3RwRf6zO^V7v0PZYIZeYldS5@k2GR!;*UegbVm`gC%eC5jZ1Zl@=Rt&Qe@L~)7E~9#coZ7-iaL+vfy;7TY"
    b"!7rvNdcxo;hb3_)3~cB)x{S(@_Wi<0M7G%;Xv}^qL*}B*Bb>Uu8%025YfL?fLl8puCKhG-p#MzLlSKf-34mTpuEBLLs(NQ*FSe}K"
    b"Wt`0D+n-QNp3<hSwa4u<RXM9Ptz>}kTf^6dJy%8hosXxrgArrgb~B9dHbr+qV@|bAlyNREhUcwaJ^04?vZ45r=5Pqiha|=zmM!um"
    b"D<_N2nHS879DuE9P9$vKA~T%sc(YGvgmn$LpKakPfBKxZv_X7o9b=jtvXW&L3YZ}flL$>D2&yR9w-YITD~qH3e*fB@OrD^&vJ9FW"
    b"e2T%v;h{XsbNiHGtgQkkZmF%=Q(tm+J-s@?-75~kKTRYMx^WUr=m%1b9fVtKbO%Y_x|twpM&d#FyGuKDUYBe7z^`%14h;64atgAG"
    b"(zLpOB1qElUK}`iaR}>!EhBuH#Vz~w&eZtbdx+1Y$Mi|fX3lqgwn79PQG(sDPProiRG0Sz!9u(JzDUlnrx}jk<y&S)pF`eudmnH!"
    b"YT$s0pfu11sYn|73A0yy-*PkD!nCgzabH0Ce@daeTnd{nEr5Ifyt346tk_k_C|FV(s71J*THI?gI5^c^u0N0%xpw_@F%zq7WZ}d?"
    b"NKbQ^?EUU}QZwLJ%!tD2eFumpaGG?dk)|Gx6{N&BabGNLz4RVMn0R6}@mvH^l#AR0Jvh+92FPW#2=`~MPq`K3;x)PTGh_{JbAEGb"
    b"G9k}LWuLOSAuG8Gagm{vv%W&h;KB9o!dbKBB>Z0VfJPMln=EX66VK31q`?(mpobg(Rr^m}9D>bB-TR#C6hV4&u}LEHjeLr=fsxN*"
    b"56y=~-T+iYIvkY8m>pkMN8U*IZ(z2ghAc)I*J{>!XhuonEI;p4qj6WtAO74NewY6<wjrlD1-^&wu{*fr*yFPE5Xnkd?!}4bnKb8)"
    b"UeXlcFdYOzSZ-W;-AD>yc@XP(f35x@IWCoWbk47mTTAWvr6hX!FIfotp6u@JC2n?7J^{7hs>B`V5{w4X^^vM-%7bJHDr9fuPO;(f"
    b"O^Iib;EPR4cegC}i7Ui{^nqD*KH8h$5Oz?b#E><a1*r$FOok~lE^MY0W_2C!L=gOo{LN9S$|y7CMXS(Y2tfzO%0@IG@(qZ&NFS&{"
    b"=gJ?G({CZXvx%AR=u-wfaz<?qzZ%iG$Ei;?6RXYPE<X|6cJri^<+c|?SM3#RQc_JMfJ(?qP}UL!&V+<jT}Qzy<CG>oH_v;#00Gxc"
    b"2YgsQdmh`mxBXil0!kU8@M^&U74PwYbWgINA}nFE46mO)?5M(fulW!-WzMtLL#3v4qCVRtkTRUHo^>d%#Id_~s%-P1@bt&vj6da{"
    b"Yu)|A=1kCA`PXQq4s)q4yNaz$jqN1jLz-BU9P+(CoQRPrV2sdY1Dek#?~8P9vtJ?$$A2OY{)BTC;g*96kGu${du<6DEOTd*u-J*g"
    b"hF5g#8%Db`f&>@V8d_k!wYq}sU5AA1Jp))jc%X#~s-+j}bwPi~LsBG=x=R8p`*x<@AzNUI{I`*yk6OZRYgx_i8vv54or=ARFzn_2"
    b"TmeOdYAnEO%Nvm=KqPtQqHP{uvblO02)KhxG^%UZj3cclewuErRrc0CJYrHkVW>E}m7DQ?$-`=@s`X;zNEg*o*lEC3r2QF_7k#<M"
    b"Dz1ALX9N!r6J%Qy1Wn^gW^dO+SJ0vpc!*g%mUhC+BFPXy{YjEC_6X-qxu?exakB+eA5+>0*+kY}HwS4^xIAZMNyz?TF6r}EBF?-t"
    b"kVzG^JRzq%kH4PIy`E75aq1F1Vu5|8?oRyNQ1<#jOC68uA&gg#zY?w6Y}C48jc)_t3R5(Q7;r?AvNP)*+>`4H;PIcTK-e8M-%gaE"
    b"mRc#M;2jngIiZUTDpt`I4x;k}F@VMlS-1*Up$v*l=ho<ct709f(t9Pnk3;N|+Em3I2sx%5{cv)xzN(gM&H3GI+{e5DFQ(=?9DaoX"
    b"PIQSt5hZ|2D8IsfsDMT(elWQ0AP~eK`tzt0kNY3G=~|s(u$TmNHAne9Uw^_ucr;Ldbt;jF=_vCLlfg4(-|jqN$KEv-CyLt1*Zk|#"
    b"I(EgUp@WRE`%^TZ$xyy#aH?DS#inG*NC^fD0GR*V3hcaa-I9AIOvEoJwXgy~kq(cfwy&Y)Ucf2dx<+z@^D@lcP@sv=V5R#jDBvGX"
    b"ZYeJ5-N7!-&t_9N%Xp5Bt)D~A1LWG;m~}6j0I8NIt80o*EgOVbNCHeUp^R&Do*^4)4ySfq{E?^$oXgW)zPpQMhN*p2YBZQ8eua;H"
    b"ou4oK+YWpFh1sLK^XTihbqJ<Qv$ucN?&ZURAS8dQn31$7!D4_Mk5sKifDHrhK4!O1Wq=YV<I0|Vb{M*NsU2_KC7~I~V+08rq%2x?"
    b"Q`kQVGqhQTgi-Y!_|_dNmSBW_Beu0X4d1iZJjc_C;H#{ah8yR9msfrE8P#b6_G&)9?AcQE$>(mwoZFApBWe_nqy!YmS<p&~4!gkB"
    b"4`*QZTUBdck^gjfAMm%DCT==w8eoA;;(5h2{y{d;CFnVgrR@m6GdU2J6h%WD7#qnZkc9z;MxW+_#}ZKQmUL$0bRbh4;L2(|Exdp6"
    b"(bldX8Fd-4U^x~~Kt4Uv$GKn7UlSpKE*=aCUTaAX-B+v*$T|ZQEm~0t`L5X*0it!*K(EcXa@?Gpx(p!3HZ`a);~G`zdJflwPtWj8"
    b"ia;s^zr~Y{EB4qQ=-hxq7+kic;y;dy@qwm35vm-M;gm^O+CQ)v@QaM8OxU}5sf`Uj5S~f+%W;hJPgt34%(6mn7ztsDl?{mF;wF}~"
    b"ip0uGw%w*a-73=OI^GY6;yjb#JbF{WxX+#1wKu#uob%2+C~}LFGPD&G28x4E(@ee~JSde<M%cdOfF;R(Y9W|dB5D?xp~Y@4#wDH>"
    b"Bk>LiVz@J&XLKyuR%u3nJJ>bio#OSR<|2%GA9~mlN2+KfuXk;S-qeA2mLqGLlN9%ERcI5mR2{sBK8+n(PqK}0A1-U}<;LmU_wma|"
    b"sMz2Hw(ofdQR}=4qU7$)q_$2s7E+fo^lIpPgEalQ+A_o8zLIonN#6e%_2}xpNsjD+)<c{sMeTu>2z8+<-$(n-AH9jAQ7Z${B7gEq"
    b"*Ae8G-b?j{?MkuoSUzbDn}^1kzI`OIKqdL6<&H7#R~KH?0l&&8MkLhnVX#;c3dP#4r>2LLMM=m2(&hC1I?`oR6<XXKL(sL`7ah1&"
    b"rMh%Xu>4Bu&zjUO`-s*x?>0s&`lp2DK0NyD2Z8yuo5-m%;e`zfKMw%AgvYqYPv7v)qLK@?68F7u-13Xk5kLYDoe&fe=|J5<D7!cc"
    b"lqDYAyU9<G+XFXsdnEL`RsnpO3=Uh1oXl93527b4tPyU<POPl{xgh5e>O9pM{V&#GR6dS|v}P;Zw4O9-%|2LdhV_TE{LxFw+@ZDh"
    b"5|B-ww938$R}Z%O5>P#ih5HH(Wuc352!-5U`{awV`u3I7B{!Fg5Q&nD3Q4cwz{n^Y+dqbywiu-7M1*Fp+iJO2Vf0UjsB}Pos&ubt"
    b"ff5DGuIf@=P$Tqdl9`4x6=3{X4duJYS4C8f-G=wf&|g49-<-1}KcD|V)#*8Sr|}f1QG*obf(h)5ps88GCprLJvBOuUQ*RT2Glo6H"
    b"$MijFB{nmCg4WG^8RnkuqX#z|^=ZbE%QLDqj6eZFqZ<*~ddNYfDT_6vs+<HR2T4dt(mS=Vh-H8$ldc5Id3+r=(FV|c4ca^!J%l1*"
    b"-sP0E*wsFePSjKxeLG^@DapRg#bqB}CLbP|L4gihiDxBZBCL}zCA2r*VGaaiexm`ME(68j*7`+#7F?4LvO8J}bM^iPlD5jdix8j`"
    b"Z|q2bx-^Pl7T{`E!=+1y-A-Lx3aV1ZnU9Fxe^T*riah1zCuq<Y-9yZ?_Y%F(q4uM+-XuW_%Tl5*O%B2?eB#<4{h-UuB%W8h&l1rb"
    b";7?jtkIP4V5F0>kKNey$IJfq*uq7n3XE}RhjRu?Y0_TGMXRnp;Vmtvk`p|&lA3UC(k)M-tU0-Oh@MMB&brmA~i~!s<TSgB;<3HGh"
    b"rKMd&`ZyvY7*XJV0R}VJZ<IWgliqqKa4#e-7w`9t+=-Eeg~RB@gsVanuC~HwflVxbioRE>-Qa_xyzZwnp_K!sdBDM2(mUY}6p=0n"
    b"AkN&gEJw9_b8p2(*#9}*7s^%DuIf15nKYn3Et;;#&X1?|B^aI+<JEg#8t#>*?c&`<HM$~|vd69IM3$lCa-P9({hzHEYG^j<jA3HH"
    b"Ia>Ywz3{A8WPe8XlV4(xmO$Ii{l;|$A~%}3y)=&fN`-LJnZYhn({Dj;?v=xEo5;D+m-+Yfu?|=(FN!yu(^{L>#zN~)y|<7I90Q;`"
    b"{XW_N>8@axEP<|bA-~&aY}^Yze;v%zt1Pv8o<goo+|67J;Ppo1zpG|Kl%$(!l6NE%BfWYV)xTe<|2mP8FaWF`ibY_(92k@}9dC%l"
    b";T}n0&<`Nw9sj6wwy`(<<Tm<xf58NGgCs|n+{^vEdJ%$cS49{at+9vXI{6j>Y%Y!kl&NVaBdR-T)r=k;YA3IGCj9`VH^@a}w!R`4"
    b"cJg=}n%d4_<quNv!E(bS6(+S2PD;zW{6^1J9O(LpU+e-CaPMq;mT^18*_XSzP_>H5cc!?92GePEp-4X{y}UAnxBj`+>MbsS3K)92"
    b"0D0)La=#zy++<GnZHqmH7|owTiM8)hsGds+_!)NLvq-8RREAG0R&0)A&`|K~t2#|8&dXGP&m1=Voq@e8<}CM#bmg;LSUQSghmGP*"
    b"9IZpD%?}|wIY3Mq?o}<0{$CUY$3FoglzXLiD*0lozSAshq_w-vb>z|c+^pH*MuP_Pm^3HMZO%AE4uLNQu-9XuYBLsv9@+tO3zVIH"
    b"1|VQ{yuFw2o<7747~mOd^1OPghkn1E?m?J+pFCu6X`qFk@zQUnV4bte6D6bTs6XvUfkD#6MIGEXz;5<giiA|)%@d7~F!2v1P%bYX"
    b"Jw2{b50Kp5>+(bR(azPP8j3M2Oi?67`ft;9feGr}rZAbW@_dl*_^hTgJeAQ{JA_I;Cwd)M?qUEsF2$gaWe3(wzr3*pM~=oBBM(BO"
    b"F9`psF9_q;#Nhkp23FaCyk_hcT3^w@>%og&mRD6P9phto1@v{@X*oE_8Xnu6y`N|sQf0$uBq-nIh>%(xN&Pn1;hYBmF(Z1oeg274"
    b"+C~4KP7&TTM)Ys^?tqXWFy1dr#JmwQXH|MWIPwKTP-h$f`LMeIQ~s;W9@gGNPo?KONjP)*DEXo=Dw>E5qKZ>sP3lIJ&b>B1c<&w5"
    b"0n>u{ojMQ@Wix}^OKFU3u0{95UywTH78XjTCD>A32}BuhuZMs}ew1Q*W6b~yY;b&-<dCvB#vt%0&NFPFHAFagV0zO9qF{&{yxE9)"
    b"rsZ}z<;5K1Gxye;uaa9>bsK(R(NFza;=bpP5oj{3=(#WG5Vc~5;vhtAY$-xq3Pd7nhgNp{UlxTRphbR5{UB9z_W#JkT+Y(&6T-I)"
    b"Jt7nZ%3+LY<^|oOvVxrx7W_tdP8Ps%^vLI9r;&Df&gWX6$#1lg_iCbCrQDmbH7`pBApbIagbMslhx;+E<0rMG#r2GrsXvuDll$7%"
    b"dzKycbZ2;FiNDWO+A(<4HyzJ;7e)0ckY1ql3aII3DB&8$I?~J)o`!?Tb;-p!Bz;rF&Zn{<$7cXY_or#bQCBD)3L%5*05o7TIW(hP"
    b"3$>P>Vqy(w;rN3c502;7GJK6bQu)bTjiMY(0E=od9?KdCuQx<St!n~i^D6gZWf7h|PrLt=*m(d6@Pt%*opU9cDD(!cKB<4=Fu9n9"
    b"P%WruzqQWg@c-z*_TE4jn$ebPAEo023GmNhECDtvyb<t1d8~&Vw7(!)JS5qqu4a~4X$U8&fBLsn^~2G)7#v|#=@y@#uQZv-kz0C-"
    b"a&El5^tt2xV_ZI0_Oqzqv4zsA81&ert(g0`gOt?7oF{S6{aS$z{P^=&*%wBNh5D2c7-DndhvHt3t#wJbI~7JwQC0+?WKQ~b5@;V?"
    b"RZydkxjeZFsPi68FBOVzIq3keqlaWW1*I|I1|GevD&J(4Le%-uC@yutwjk9;(YnPF7QK{Y9n~^R6oqo})i{N@I57`oa^u}`IoK{;"
    b"k}Nu+n5TZ2-pHJBVjE{v^Z_#CA`hn0pQd%S8=}8;0U6PCXtt1XPz|;Vpk>xENcw^6Trj1@-Mid|4oJ8Tc$YG1O34@1zu95>9IE9x"
    b"?C5AMeQNS@lQ&V}^yFd0tm3t$%!6T76=k}51wWtg!Ijn5kS<WEp!A3&DO8lfUj?22)0<Dix-Jqef{-HnO3aXA-3&H8GBZd`q>A=$"
    b"OQV>O!16jaq&mmM^=MF=XaGTtZHPqQv-8cOU4wK#O(AQA9a;mYL_eT!>(}gL`|C^CH+P*VHU{x_>a>y!B_3sw>AM@g3S}e=<qT8%"
    b"EsjtW|GBJPJEg>vppUuCw(eE}2O0UV@feg?tv!rd?=HFD`Y5*(Y8lHmUz?y0K}zbn{nwFd4^A;b2JP8m3v8tzG7;LshG5w{65Eu#"
    b"*vkD@!6=MSE-3trLjF{DmJ?}LObaRd(}6WRb`LZj73XlmcNz4Jws_&?U%W#^74Z0wW5U+)#l7NiRL3!PS)b+Of9TFgNB0ScRE%(N"
    b"_6)f#DE^WU;svtRTXQK%2BPFl8X?P3mk@Ra$(&r8V4{-jMYRfkK4^*<_%^JFD_nN=z#G@i-<N~+5FVjlcaxvX6^MI4H8_a#wgkK~"
    b"M*<?*SA19R8_|##6_+!pYmr_kU9!roM{nf~>+@sbuuSn;=fGJRLiL|%Oj3@v8V^BCS~cu7s5Dm%=4rEszlAx$lol>F;F;koTVAs^"
    b"!)@`SCtVe*NG%ecqN59M0HjZ;d6Dcca4X2`333&g(^KU-yU1qkd%(dQJB2<Ct+Ihe9hA%c>ZfilsFcZ2isMYO0kT@Ln1ZohyY*Cs"
    b"jGVBC$5U;C#xq&?w0y@)-{XJ8LXQUBi2`8DD2C_MF4%oB91+-97d|LcLY-z24J|p!#XIhCio-?MFNucOyzvqmTogAx+dlcf{q-l{"
    b"s}9*fC&^r-&I_*sU-{MZh)I-qP}*j?&d%)vm0uudtUD>EmR4cm01<a^1hCtd++MK6;+|E}vyiVDt0h#(w=a0t2RFvoyE!vlpmoXZ"
    b"-nr6tn8ZpZN%kRlbv0iDFU+ZY$K0~Y5-b=DEk?7(E+AAs+7i%8Buq%7b<1?Pk?Z-8+_p9K#B}-cmzcc?3xPMQZ?`KrM-a+W>LC(~"
    b"Vs`RqwUEyiSDJ2){r0~^&D9OcgaVz8i6B9-ME?gTK|KYd613^UaY?gLp9L>C1!VqV{V_Uh99A^56*hIJkjw^Yix@rM68&6nW1=Bn"
    b"#4y4+n(8BIPc<gTTw~BaI*wD<W<Ewc&Q)h>wt+VxX!oLH*UZs-s#JtuwrOb;$!d|RDFZ18DIIV2xbpPX+*`z0HfFnfUzNzgOmR1c"
    b"OF2L5^RI<%naDN19cXt_G`$L1_%(1J`A%tUD4A|y%6NVrAbPzirNk!Uh|OKfHhhh?F-8VuihbV&6q*otB}`qImEN@aBr~UHX;o-i"
    b"D6p9CMjjqMwknFxahG>GemjJGtl(Zi;lv519t#p5v4N}^ff+5Mwz*fbj2GbFqq+Zs=cLxWl!G$&LG*76F7XTvzS!WzrJG%Pthc|@"
    b"1SX4*;6{MM-e6G$Cf&GQEcDbTC<(6{`;m&qy_smeW+-tY(TACYs^5X)9_|{Bf;9guq+57)6Co4Ku$>6A^2XW9da+o_sE)(wIetT?"
    b"jwn7-J_ylvf8a0=oX(wnUO7sO5aFc=V5*0Ko=#7I?hs4nJAt2BGxEEX=tK$PEV++=4R2nNU*1fz7II74FucCiCfr%X;<Zq6qnE^@"
    b"@e%uYz?KxLbW?N-JXj`*H|d7^m`7Z)L!#D8JeK4eF}!L;loC?vHpoWZ7w{HspaRiJrK0Z<36PNUh$Dk-$_fci?59rWsWQE{6@pk4"
    b"L*Zn#)y9NMW@Jn+rcu`WE@6vk3`EZ+)`2MYNQmjauQtc453R!si8?iE2MjtvO_TEqjVPCon*yZ8<XG7_zZ{{JBK&KUCJ|=Ks3K!`"
    b"?a{Wv-UkU-P#mw~4N`7c{lS(^pR)&CXMMC|OvvjqMz!1BXlSr&`7F1<hQZhG(S9B6)+{@BM6OM1m+2^m1qYTl#NnSTyFq71B6I|k"
    b"+Jjk&Gl8vnXVoqJe9G*=v@am^R}$1tddzaW^&Ms*J`R}NSGjB;=2S5d&h!aBVhBfDsbSj}Jw4T6(;#kS30%jLTBOFjZmZE`C@DsU"
    b"y%SRMSjMY%sy&hi*9N!ZXyUw^rQG_;T*(zoml_S(mT>;=!PRZUW~*MB>^|V~XbAzVNQd+eqh7zOEK#Ins7XzK<bz+=XI~AdFdf-)"
    b"xeY$ShzbMLELqOnkJG0bf$^)N3X~|N*bm5qOx1e<wz}&_1XS2B#d99AKgvc!x)<)ZmoC)}a)ENOgWY^R%tuc_6<btmpcd@huAm+x"
    b"Ka;A8r`Hurj~>c>SS~7-O0IaO`?hj=m=E~3i%Usj9Xi(K*jyCKYU#=MZ&}93t6b)-aU0l|&*K<bvu9pS8*XxD2hoifaQHZNWJ}qj"
    b"ckGL754?JFV0B{HEI7&|WZfG!OELyONC5b~Q;h;7kD#(dJ?>x-Xo6ZTZUzZDg1PnzSN?Ocvu_)fMz1aEff94$zMm<<?z6iOD&C?Z"
    b"7cpJ%8Gd&>6BGV`x2__L%+WY*&<<O=;|~Q&-I#COuS%|MtThpc^|!R<KrYtC?u&DN7HZ4M0)fpNcWf^7R(t)xOkd_4AM4JVBT8-v"
    b"ylri#C1V@nFl<j6R)L^!)SS|#3!8AgyLZrlP|qxw9QQyyqSqgN1Fz~yI2IpeSSV##44lW1vi%roXywSip7mLN@_GWgFa(9L0)|cJ"
    b"FG#x;IW)<HFRBA&h`9bh&A@HYqjQ-1ZQEzJ5ffEVq{?M+(H_kuwG1x69&TeIUgI_g7|T8QigAU4?o@Z=ZFJQ8p*;(Hk3re*RLyb+"
    b"f32SEx0ca5AbBv_^v>THSwpGk_2ksc|5@r<Sb##u9S&pM&00J>Qh4NHdGWdSvv=6SA4CD0M>FpU9LozKOj<~l-^?k;V5?;KC5J=F"
    b"F(<sSMUdavPY&>hpNe=c-*jAYG=LoVueITvf%yZ2o-#s?ci{~esbFe@bVJh)kLU-3A&NzrXH)A>n}&z>0_ieaFVe7)vJqSvq4Sn|"
    b"^q9T*HGB%uhqHSvm*s3kCCe`{3mSY-4%c4FU6=e8f@C`?rTCf}d0iKrSlW8IECo!)>UINZQq&WH*BuJql;&nT$7n+c`OesO<}Oxn"
    b"E!sia`@2KB&6JZH5N{=r^m+GqA;Vhq<`Nr){`F4IIQ+A?AYaDiWQ<YH4COkTIxX!uWr+!~tnEvK1k4btBWhtZzwSy$@NEII9Q$xw"
    b"tVGs(NJB%E%MgVwbo(5L1IcJ^5w}X?#?>;2T6Xue{VsP88t)jT59kiIOwW%Uc^9&KKGX&#3HseJ7Xq!(%mrGUgK#^RZyncrIkLxb"
    b"t$r`eu7r~0;gYL!n9_itVUPb-;Y+q2nv)h(S^;{qCSWrhFyQ3Jvcuid#&4IVXtB$Ygx;KBfp(~BwIGz?{ZM6>eq+<2(DV>-xrY=e"
    b"2Bka<3P5M`W6Dv?v=;(D?fUemTy`rZBY5tn+CR#L?X@ppeCIf@A+hticHcgc9g?F2XmnUc#Yu;&R8l{x+p^X$zS`7p>xbxtf5W(-"
    b"u@2)bX7ik9GaSSR{bNpxzW*3?B#L4G-o{(JmjonyzMju2_9f;_^?zlS=aj+)aNQsd9uyj<aghSm#+_0s^AyN&73x=4Ce1BWf0*H)"
    b"rRo-DE`9K|F_6GdU^P52%OCJ`ra3St?;5g`)PmfvdM?1pdv1?j^JcKCYtAIIic28PxB>CP=G(meh}NZOPgK=&nVHC)xItcS=KWCw"
    b"M^CAg#lfs#?>GszPs{4C`jwlYL0~_PTeAg(zW<s-6i0%sP%%C14;)g-qT5kISa)vr6JU}Jpr=Z)1I*bbuG{Xi9lE$X2Qxyawtw}L"
    b"ZpjO`-CrvG`Hh^1Dmb?)2*U)*6G+{-lXq=VDC%W+$2~mmqs42oa!aEj!m3$$mK$!s*XBWFn_mB2Q>BJb$b(*Z%fcrmnOM!B2$}c0"
    b"Ae5-j3j&>Qf{V3YO96=SFwsMqN8umq5KY=IhAI_UCl&&~vPU&X=hl1r5S>kZN`mYn{{LEQji2h!&siFx<?V391TN}!`l3IW>a{=*"
    b"ptr4pe{XsXv7!lUtJX1w_M*t<2nTvH2(k~MI&ekoNWAS@851*gntk#Ix<miNwwcrIcNG#e06jXvS_)L#a2G$3-NpF4OYAU&t*lkQ"
    b"q`Pj!@^Pk>fRw|I{^7Vp=&rAj+s}tK(ii$)(LuxGo)SBA;7&GnNu<krk1zghei4iGjSnThte9UdV(=JR%CAG#o7y!do7bla@SVLR"
    b"8aOrE8!}#gPTDHuX%oR`)YD<CQ669s{qow2!hb%pPWqx2YB&2#h~XKwucA1pCEb!&&6?$j^7k|kt4v6rf!e4xfm6Zv1@as=QdD6r"
    b")q(%Xo{at&jRj?2HN4$|%dZR<Gum%pu;oxgcyUv5!U#|aE@^0J!pXRvcS@=M9dV2tr%C;u0SVtA8p-{{yios+nO_GdWeJ+K00KEJ"
    b"#i&lGaf#f)_;BITYR0F5s`_rBOn@742AWMIjf#4yHJ*dWI04|iSzGvAhYsIV-l1W9M9HShRbv8LK68{AA{j_xthtGOA20rM8JI?$"
    b"TIByWi1HdCC&zj@*(Q${MD-5hXlN8Rf>*0PfB=Gg^6&our57zofoBuZ=_)qASj@&*Qo3!4b7M+CaA|zA2S^1(FE0y64Wp6%D<YoB"
    b"a@A?>6|>1u<m4WD+^MP#bR-nn!Pk}37%-lvW3iy7yM}>*fhk(b!>CAG3)>h%rKvt8X{9%AFJHd@Ocnhf17^QZZLqJTvc@;E-~gtd"
    b"XLXYmULg$&ek9mkwlX=EN8U>1i<D5ICa~L93Sr@n?9)>syHJ4<g)1LZUKQRIzL32@FW2MZl?7}qk;4LWUnk599YY!UBzaW^NDdj`"
    b"SyX#YQNU<JUxnHrQfECQ^7XtHhAuz4hBR>^vr0+l;+z9@#b@5oD_{1fx@E{T0u=vbAaF@sj^=5=JjT$|<H(WZ$0XW4q$|b>Qo(Yd"
    b"L74lE?DotfoD7(Vw|-3&yJjUc^cX3hn6)6bp$S3ym1#&3K5zw7Z~OeuyVjLC|Cva{z@|Fyj3{`)6*m`v-3-}(a$sbwS+fS(moK9n"
    b"Kc%g{31AhX{xN0KbGKI)9|Jf$1wC3>f!Fzx*j;33gic+VJQ>gs@p%%E$`NfCwC6<ztb-6)vxh=`wJ(ndcj$N^J-}O#{C<Fl(+^#v"
    b"{7VjMVH3lG1S~+`uX9MO!=}P+@<#hR^=+>izkf_uih&)$(7bNpF<9CpA@d9}!avU0>o5E;MKq5!WZw;_e@A-eXL&RX%mcPQ9g=s-"
    b"&%bj^RO<iR`s-_nPpY{?_nJyuhS`=><hzAGRUi2J-`9Sxz6WSPxV~7Y4o*R0m?g8fzn-yUY+PPM1J2xI{i(NKSn*A1MIZIS+!ZMg"
    b"UhTV5e?IKyh$ixg&|RTMDT|=D@e>vMZf7adUSm?13<#43-)wkGfhS6og*K%o`gOpqEqna_3&!vZL)V9F0;Z1DWnJn9YgMSfMc@De"
    b"5Xbr<>D}UM+Ta!|4mnY|i6R@7uWCEQE^;m+l@)i^hdZ1;A-22KkTmEYF-UWTUmgWm=hUoGm(pq_7O7Tr+iL>4UYp+H`^Gl4ppphk"
    b"5?(G0qxz8rA*j;1M<Sm2Mna3x>fo<LkBq9@#luc?Mt=4}up3IN+4?ZLZ0`c!`K;f9I%cZV-3L*P|A<h}il{?9LRxleClRd&4%lk6"
    b"aZ`Nm>)w2mZ&|Nqn5EJ8)fA`jg9zdl+ui1A=9RgG!p2N&c3cA*jg}%Xk#G>hXem#BI<FT=C{H>ZFog^ezp9A~Dbfo1uSFfDImo8y"
    b"yTfOk)lnIjC(QUl<3(QoR=avx(m&_18Z=tuBV_h@Q%L?5XPDq1aK<_aZ+UbHHN1Q{6TgqaTYkWrSTwuIJR%@GQZln>Te0V`QxSIG"
    b"miC?vRg-B;KkKIxor`i7m2_67B<aeW9X55tP9uokoM1^j!Y^jgb~1jK&kcXp+a?|<&~yoVZsQ5PHROsum=eNxulgm=9t2kr?4XM2"
    b"S654GsNS8J{kCMr6UtG1ZP=1PIC2>6nwb_P^?}s9wNmz3R#?6-C2EjSSR)Ek&WXJ`>grQaSSbsu-Ya%zT`A8Y{xV}IZD1)p0QA@r"
    b"AlaKO3gq7b;@a;;S91~WL4zHUge)q}7v2fdb_SCEe`?zqHE>Bk_~W$|+QCaRrv##JmhAT)Tg*qFiXA`^!VYuk*vNE2UI-~M^?MT1"
    b"$)=1#I_MO<w3ZJ(sMPW@cb?3h;4vb0O#am=tmx>8fewum;h|YD%Y9ZWh%7s~%p`UfNF#kw&IYEvoI|Mhq9y_8n3y1|c`z;l(L9SS"
    b"@c!1`s|?a>ur?P^SLW6gf5TMLeO;^Q?$13%132$MpY)L}YkHWD-S^zDu2nJ`y%L~=ABiyt%c2V0e(fRuoqICfXaZ@++NQU9?VI09"
    b"MVz=(A9q3s1XMgTk`lz4dwLg*zM<p9!0A03lXH2>kLEr<p6IsiBD``vjde^QlnXo?cP<i)LvmuN8o$y=ZDkv|&h>wX2@gpUUX2b<"
    b"!^>AHBwb@-aGPu2a>HQlsj3ok%kddK0XShFT^@Iz=NVdkXW=UpmRD4AJZ-?=hx5&JQFN6W=^fZq@=Gp)UE>k)^a*z-F!m5)%d<o`"
    b"VVL6LXg1cyp~je3IOO~a!)~^yKe^wUIB!ZPPanv~;JI!v6LM+2jo9(Fik;lo;N?6)b#){SR`7~v*!I3GPYbK~21WUE2}+P$IX_lO"
    b"^nA7TEVj5~M93!`)g~N|YRmTT5?Gur5D-aYQSUw*htJK41Cgzh(-PK?7BGD_@4-OV5EV1H06Dn<b}+QNbhj?Epe#`Idl6Atx)1qt"
    b"uVPAGWvUDoao%x6Yo$_1EFLIPq&n`~v~?bOr!B%ZzmlpE^hgnGJdl@%dbE!^<J61C{^M&g!~GEfOgeV-4CH?7ZkQ}dGv-9B0z~X*"
    b"0AqDgnj0wN*{v@WedI7nEFhiV%}!R+a-@WCZ@{sS@PDD+>{J%*Ix!;<+`4<^25wE5^xx85p2HWUxyGepnYFV*@i@@nXnX;g3$!O&"
    b"6!I=eCJ)379m)Ru;DkVzjN9jEpcQlNwW&6;Z-oam9l<1NUfN2Du&J@gaF@HH(LRmL>0TTwwpcYa-!l@?wEGZ?-_UL?g~h^Pl`n-q"
    b"ywCwSex5C!Kcf=hE8|}Io~7S;z&#b%&s%lS$y);{_ht4NB-`<ZFi*QkeQg{+XbnRIfrq)yP!47IGR91)WN@QKN<V$a0yDk?MXQr("
    b"Zej<AC7*~`LKUL%>h-wYfY{4($VoJW$x+sp$}4S>?*4<$93se+t-t<XSa|pD=tNPYix$259JbVMITq>!QrWl%hP7Rc6G4Qp3(0u!"
    b"ZsfB*uM-QfQHy3}e1A|y$Pu{-s+{Vta7>SNA>z<)$9_BM23fdT;Rpf$KfQO-F~9;KaJ$oJRJX9ei(O%?9(*Vj80y%ixAtpII^Z9&"
    b"Qk=GNKZ+7j7mbM=;?3{snJ^%;0f$$T20oH(rQ3{8+%h)KS|$u0EHLh)y{tziLN6Ck-nwpaE)E1@7`D&JFlqU^nDU!=h_=-EgLXqu"
    b"XXC9Ljq`-ax;+EJ9nqM>>h7dBTo5B1!KhQu_)Yahc9h{dLq{JPILk9SG!|p6ylV?dkNGL7!b>&{A>OxeokExd-y#;wF9j>%?0cmg"
    b"KcRLM`VN4`puU2hz|A<X;>7!B=$+`X-OdU<xR7*eI@dp8A@%}s0}l!<iXrc2ZY<0<BQVqXV?u5y>w`6?>{V#Muydm=eF!&{Z4$!F"
    b"d{B9fK?T(1uz}+pO0m235#GnoiXwQGTMJz?=19nfy!NYLy4^i^eV!sD)_H2os5Y+Rm#FkFU_S^qKaVpZWA=~i6N!GmjhYDnH~5$E"
    b"w2zT|k^|soZzA5}{K)|}vuK8c4g=$|aE3&C&oEgBydAmK7Q@p0Xdn~mGmT!<z37mX)mtLVaRKd>Rmn_+Fd25sig7DfHDj#C-Bqd_"
    b"1ur-~@0di&4JJ>Ls~!5|wWiIq3Acd=R}ECvZrKLjtrC)cBE{SW#JM$olKjNIhWe^zM76$%@QgpfgL$EpD7DbBQ9^F?HIa($z*O?Q"
    b"+x(b{J%_U@Xs1T9Y*1tZlJ2g+kxzhf%)VzF<3`_0i@+Smr{AMujgSf3-&kr!px*v*kq~6cv+hfgE7Y1oXX4gHB3C@ja|YmZ;VvqH"
    b"I;--f2IxR1Pez>ig~xRkE8gpQB*5#nJU~ZSN-zljm^Bh`-MVIbo7AN~S4T}MSwjsuF6Fkt(&Iiz{`zK0aau)asnXUeu5aL14>KbL"
    b"EwLE3!zSq(bvnXWr<~_xKY*X8*vpDB;VgTyDaU~6vToF_1zdTigU}hYPI6%`FrydKLjL^`emOM+Q@6`-a)vd#r7#!9(dSkug$8OP"
    b"m?#f=%x<&p$0Hmo2R|b>z4fe_REmJjpDz2uj#KfGHPWP(RZk?B7c9R<{nnR9x3>mkfRagv-6b$t;UC}IfLqz2PEX_tSvRc>w`Sh;"
    b"v$b|nrOiW{q(@<=yq*W(c1Y_;qUFXUnuzbjJLv88&Iu0UaA_inq*!X%bW6uJf3Au!&Mw0_m)J6TEM-5#$`mCi=IP;+AF>eb61jrQ"
    b"wk)QGj`&3YU`nM7FDtO2LxE4^OMf)$dFWFHl<e_1zIz_zf6mCgRpPi#IHmX=W9cLB-@o~U0oHeIpYp%Ho^vQi5r?d<C!N{%ZN>0G"
    b"^rLe|$pq&5L)IM#4Yl;8LwN%rMUEKb1Zx*Sl0UP<&+Um4N_x~15aiTRC}^*`Y1_^h&P5j<VcweY(MKx)=;X)+m<^{0tzun~wilPZ"
    b"BX*|d{lTEdvnFo}KSmj?NtZo3g-*dh@rcwwYJIk&n^;|04!aEr+2Pbt#e7XqsLUfQhDLUFZ3HHrl00t_N~-J=?~`}&nV^kKL4)t0"
    b"arUX?06HisLA*L8F^89<O(%29A|LxY!SSVnZlm~b6VOq^XOKdVL|Vl|glU-5Gd9EIw@dl#+A}0m$T}ExIivjrj0*?>S`k&UBjnMC"
    b"Sw!Q1E>wraBF|;;ajAY#WyN|@;-=bdFLLiMvXTh?lx$9318|Q)jNrIX<eZK~C{xknQy_)e!T`a5LV6&ZA!UC5X<CO`f7hL}HkD!Q"
    b"lyckBVq^ktJvuUg*=sQRPfWiO=M5OZMINhg1)9w!o|9sC?$ey+6R{e9m^vioMjqRuXy0y~&j13X{m-rP+3gydXw`77j+wF)f~22q"
    b"HlN@ho<#X|$@fhp2)*p@Nid?gW%t(#Gt`=8dkNt&0T~?fJX@~P_j)Yh!kpTQhmd&MAvm+cy>&qV#5}sBykn<ymAwq~S)2`sR2Y$_"
    b"2x~TpSI_`W>OUx`))&~@AR58p!VW{D#sE^#0GAqxcU)`x81-VkeyzqsLH9+0?<ugmHI{@ZxG-GUK0ISS=aOVq>_C5F_gHO%oNm>;"
    b"Y_T8FFO-kSd-2F83)(z!FvWuUEYFFThaM1&EN4I00q;`U7I?PZnmulaQHS0BNO1HQXd~F^KE=ru8gU{RAR!L_$ljo`X!UkEC83|5"
    b"sq}LJsBIJxR?PNjz(N6HVM#3OrIqhgZH*v2$Bnp8RWHXm&z>E$U%4XQ#4Az?3yDYo*yNgTC;DSp4X@Uj=KAP>QPL&@X%5@lTEgC5"
    b"hDU9VlkVhgX0L>=sSx#-OH(Xz%l^EK=-{r;#y7O>`4)gXVcV2K_?hmKMakGIR@hYMwy{v$`Fome5e=1$v-$TJ$wV=r^^qxN^=)p_"
    b"IOI~-BJ7=;tNFQ#1111&7;qUjY9<YAB34y4#+Ub`(%01r#m_U<dqZ{VlCJ{lW*TV<I~kCYtM|cQN*)R|j{+{DWaO>Hwi26F;G(4Z"
    b"OG80)U67C3+=1r`l(pHMN8zzNRe}|axgPclptZ@b`6QFc?|MR=^g|cb!f#xvp@VH{WxBJ$gR~U&7g1T@Eot|rIYw)+bGf&t<FEbN"
    b"pqhCvLKtQJKn<R$dMX1f&KK+7Muum@i9E5@qq$xD4Rh!NuP$HC0*<?vdJQk<zE|816D}G=v<g{9Ct>T&zzAj~4ArygL$qI$NFR?@"
    b"+Bq5@3+Fe89|oVS`1+X~0QIS11N@NTje+a5{!+Pb$+ezS6q+I{>EyeH{_iZ$qT(XweVU6;t7vPNv~6j9ehCyVQdV{VZl)$&Un#{R"
    b"QL>UcvHuq_=;_D6N1?FG-qc3!?6q{5-ilZZhd_=beDkkpwpX8H`Wm>nJHe7ia6;Kn4->()2IC@D5RCObJDbw&5}6@tA;Vg}7A6Af"
    b"Ji-8eyvXoNSuz3fcXI_j7bYFQ*^5{Yhw2O?@45{BqeB5ZQb0b<wRfX@O-)8EDkZ$lX15pL>4^j(FEXoB0x8t7x_OeFR+UpS(H|>b"
    b"1d=>3CisAJ;*P3XApa_>e$*_Y{<!QvTRmd46y0L^<A6X0*OP%!?g4>KZ`MydC&e}8&eCZ2-f6_-YYye44G9Dj)OxiE6$@NziIMyn"
    b"^G6}E<&b?PK-tTheU4U8#Sco(F`q?FkD;w5>yTk-Hvc?EtLu@A8DIN|=m9wzu}RsXU7i61?r$}lN5kTHWe4@a@ytgd`Xjz%1ub5}"
    b"|C=H*3jYd&G!aE=3Lf%R>a>1nkF16y*RLW-D1fX!0GG!L_re?7p-v9U#}g8t-DSxfW4hM#*I*?>4f$eStjU)-8|sH#c>;IEcsfYA"
    b"1p=qU>piweI<;{uQox&@`K>_O^?6K*?Lc3ZJ!#pN3VY3aB&X<KpXik3*F+s*6kU#aQI*^8_t&ti?k!G8H$|xXFr)gTA2Jgx5wkb}"
    b"VAUeJ3alinhuY{bUlO_93q;O07CX{@!n|D?ym2=GKpZFyMjl`pzMffGJ_ZRBwX6@2R1evK>AOJ#3z?aup#J7JL+aFzGWER}m%C=o"
    b"gXA_j*wB{l&*U9=Dc|xRMLmljm8|+7`XQ{>@QjGd7n%97>eo&*Y#%T-tsfN#MMKvFsx^b(11RF_2Z-8>W|#ksi!srX@J1GHLJy$p"
    b"T8Gb!N%D@cMU-Dh?GH;xyfz@d8qdrbG|^!a-m8x;1$8AgBRqn-l(zj65;9)47FLE|9Edm^N+&7+ENX7rOBM~Gp)}Y$r?+n>niiyn"
    b"B9a8&<7t~MKGj2E`IGemi5Pd?#p`-u91AQ^Fjhg*ZtE1S9h*r6G|D)V+p-*WcrK`xcjCk}&YfJAm%pjU>BWHZY4|#vqm3HIdtxOO"
    b"|J~NJIi|dZ6nhv;iW03UPiyA$Wp$J}&V;s$e~)IcNp+C!ZswREe9^9^<Cx7YX<-z~VXcLjB|QQFor3*H@wzWgbP49TKw=?*<ZVMB"
    b"M8G6nP`{N2j`9Iw+}RD?_1C32tSm2LJ`RB0Ctba0X-TPQ;!i(nq2RFJY9O%WAZkv4V2R+RD;8*&jp;f2(3d7jRA91042h)+%=r70"
    b"S<bi$Fl*npx!3^X7;r?{NXshEs#N3#AA_U~VKo#@S^kAb8`xKv<c=wvc(k|Npm?BFQyT-+jUL*rrVpym2#j+6EBuI(#{HpiET78+"
    b"5~a_>0@v$61fB`}1+x!0u#|=~SQ_au(M`|{+kaN-s4;E=v3DwN`AK?=xvB+jZieuKm1JfG7Mz;N!0)qSE_(y{us2qC{Xs9U)w2-H"
    b"BO0u=xJp?TO`vYUd99bmYdR0WS1e$FoLjW7y!~}ucaTdhe?g1tZ>IU^9$5Q)yQ_DTH{p->Of%n{6pUoRn81g&4RpUfn6910e;4f("
    b"dma*VrYwro!LJ)=+kb-tviaP=6}pgJlD^XB&b_qwV9r>ms8tb2g@|-mw}Vy8(55MJzYDtE5vYpmH<nZ%EU)>YwXHtmwGzDRXb7=$"
    b"emr!`0D5kBan5N)syT}W4t)FyGuFx9=v*TZC6B$C=8#;)Miyip@h^$dsaJq_%Gnf+v&%tJB1EWBAESp3N-CsPVrP(e_mQ#zy0X7q"
    b"d$Q49&<W;#Pnw~H@XhPUH=Mf=*v(K8iSbs|2)d}CdU@OhYZvE3@iQM}f<3}({P=NkD#|F;=cl3>YY<uV?`Pgy&}h#kNY(JD)+FnF"
    b"KBQoRVKs6MPi`C%{a&S=eH%J_FC=GW-3-tZBNNISqLce@KQznbCg1CujtFLcr=PM^aGXQPIAdWK$C})f4aol*A}kcJ9|+KBjJ&*u"
    b"?6q^V7Ydgn#!z$RtzVgaf9V2rMyv!Y@pE)Synw94H$rMhObCojsble1YCX;a%U&|V85ejvPU6Zz$;AYyrjxl&f7GBbXt4kO;5a0X"
    b"X!s|CzrpC@KR%Y;CqcWFw|8+RBf33V(a2)Bg}w->PFAPvRyQF6^io~23wudEL_$B=9MTZD){K>jp)`j?GHqeN)DxEj4-gNG&f*%("
    b"i*B>O+RD(kgkznk1<1C&i9pYV7*<SFogrYxP!EqK_Q(<(e`;r}HgssM63wac;EeO$2_2fl{KbA&zNnOyNE0VC1{onHl1-jC$n1%L"
    b"n$?0r8c$b6$HCV6%UzGMyk;zGMpjd!KBB=2N;Yz(b)HDm!+D#P(cJ5<VpFD9{d!Y#I-k(GO>xTs5H>W?h&sz8>;m?r!>4l5O8D-L"
    b"{RFh|Rz7v7el6_lSzrjEAz_s_tt})wR|IgK2kLHHp+;U;_!hqNJ{241O!~^w`oRj)YVr}zX?sZdkIehWm~~2+scuX>v11jJk2dBo"
    b"@n?)C^F*lu6TI~v=ZUl-MlyJA;1+=Y#-gWE9daw!aZu_H8>OF;%%quzzt=M2f<Fj24)LU(&%n6Ht{RVAL`9It9hD1+`?jz<-3oQL"
    b"l?&$96zmnvlQH(MbuY)OU}N$GG7=z!b<(NIxJDy)M@UquQR|oJ4eg*fAjX}4hKWO(nq!k05kDH62z-*#--@=k<vQbrBR(aR6b9iH"
    b"JqxYS7XV<qH{f;4{RzR5$*U)(siW(D>ESppqsw>Xiw-u7(4}BP(>}B~htT*ef<mLHeJSCvDgnuXa6LPJOo|bhz2PFm6qI!eAa+#4"
    b"{wvh}QfWG6I3U7@C(9MP?KKsSIr@Q-g$nLWWAW?*nkN@l#^mg0n5|dT*c`j4?gz3;$>~Lh^h`l-JdBz}s2Phy68kngl&H$S{lC)h"
    b"&~0&oJ3q?nyGgLmVLb;dy=K%^zEZ;o<w-ykSywqV@f0ZA&n<VJn~Qv8<+2I-@Q9dkM0g%;2M0@p%ho+WuxI%NLHJqpvQVIH0eq#+"
    b"iO`}P-QT~LS6j@|s?ZwRN<cP?mmhc(){}KlDt=b~t&`&y5t-)k!CNp3-w^^Kq!a%@N|trOK{Ne?F7N!v55>h;1tb;}k6qyM+bB9{"
    b"N*vf&xTC_VvZq*fHdwaA(L~xllEK^Y(b&GrJ#tS0z^>YJ4O4B(5@7O189Gb3>j~i~F1u~B>YxkT&L_r_B}1!nd&q`YTGBaB+}hbQ"
    b"3po43gOvnJZQvBftF9EKhcB)}#jgWXI*N40Cb1Ywf%X&&%vF?|OX*0M8;`r$>;PH4nKB?5<fL%=gkxp$1zUTeF0vliC)h^dvkG%@"
    b"HTm*0Z3M_YeWg0E^JPJ5rBq>WjK$ZD@S0y<HBEJ7`<NL}Z9JHu5yqA$lY|C@dJ9&(|Ht-GC?xNv4(Q+hfe@Wn(42PP>@G;%#AJvJ"
    b"pyOwy_o|2GGymaAIjN#{pgG66O7YmE^>BL$+1p)!_4%PQn`2y*z+gr@?0xsqh2_yc{%@Bk%JzHEghTtN^+&?J80vXGtb`D0>Vpg~"
    b"vBLcx&%&4mc8q8?AnOr1_fP`8FGVKse!RE>SC{cW9dr&N*PG1~{n1JHIh{c6flVK)2Iwy({pElEva6bUM&zrFicFfR@@uR2gdt-{"
    b"%2STCdB-ipV@=J*oKOI$d-v4qdPvz5BcEY6`dvhQtAHZ{psx!Sbm`)>is+i<9C^&3m}dlCxBFF{jl%=Lilu^~#Or2_3G9uV0G7jz"
    b"cm+Z4T@39U{=6dGOp)SQe@$}_vx_^n`?=f3;3O3xz*0&0MMPAlOy(Sk8YynF`cBFdM$I>v+ent!1gxBvV(B9)`=aU+GS#htVg1zi"
    b"vD(Fw*X^-usv)l)jJ8Dp{Zs;O*eL#29F84&5n1y!E=T5n;q-`fg@d@bqLaMkl4=@t&vTs{`bva#T4y)o@aos{rLx4V!-Z`AilTf;"
    b"<Aw65&p6E-d(R^pMOU93yHES&nfW^)&YD%1j~wiW0m~t77cf&C-t&ZBLA~iehcy!|D>LV{^EIgfmzol<Re#70M{EtA3a@R{VCg_@"
    b"avH;#u*0wk!~(h=t2w`>FsjfyryNDK(cTd9Muf40Q}SJ^w@O{+cf{j4yltb?{yFL&Vua@Vo+M_3DbIgjYP6nkrG49HTG=s2n-nP)"
    b"<4f~7F9^twNo~4J`Q@(-DRPGtO=<Q0g3F$CY3%0p|KxTd%_x^}`g<t4X6nNOG}@P^;S$maM%eyEO$u#}7QDiB;qqUZ9h}MhF#uiK"
    b"Y|REzVZg@n;%&Y7Q!p36e8@c42<NPk7BcgDt;V;ae6*nQ+cOMB_g@rGrf!+2T5q`uNO2x#8+}^ekqlPcJYsE`110)rARKG#s2a$A"
    b"$Vl;Nf2r?FWSw{|02e4B2V#$Y94my4t?LG5FZIIKvZ8r8tCpf)R<x87!&fuYQ!+BzgZH(=3R$;PiVP>nJtn|B^<fREgR#?BRZ37T"
    b"P8hg$fzKQvg%a>9(p$Wtk}K8+*CxeSNaeM9RasGl5!jeptFk`C*tN2NDT%zq<k;m?M++mUdq<$elbv<6!=G#fyQ!nz7Ml$x`}rDX"
    b"qhUY@H2A%JDl*sJQql=O@Z_w5rq9R2cDciCbX{f<d))sqUzRF2QH`SG0<%GmNd$1l`gmx!`y|H;NKvzF*=!D7i*w;*hvd=bl@T?s"
    b"5IK+>k#syuC2+e7bsnDY*(EDH`}%IRM)9H<mfnCi{lF#QZ$o|M5?lp^MKRy>A>$Q(@XF96j6m&Pm1u<**11$i;NtBhU_OpO%*E~_"
    b"P9&yeXP@fegv7R#0<AXt>I{+-LG}Brk{HF}V#Vl@iO7+9BQ&wQbp>8md0&g`QEkifUGB{%!$mk)T(w2<$MA1KwKsW_VbLl#W%m&H"
    b"ItF_iQB&JYGqeF>2o~Yt@1PkhUL~EXbKuM%z`UFr!=FGSE;3zVTJ+3uNqPdi=QTc>WoE=LECq*Rac%rK8aGF@4yfOf=Y5cuT?s;6"
    b"WZDL5@NBa6b4#pQ`DE<zleBYoHr}ay8Gx(ut>T&eOsa<Q=a(3VR*LSKrqSVMf{;YSPwY0L6*qPK!Q1oC)Q*PmiRp-KCX6if=B>)|"
    b"389WTEWk>y50BA$?Z4ZgC8tyow=!#v0Zb`PWB@h@<lbBA(Wt2)#=2VgtRZ_U$mY?W?{WRU2NhZxxO~mq6Tc}&PI>RfqzkJ<RIQ`?"
    b"<U)ZxU@4o$3s%_@S3moxZg^Fv3yIqh`0%}Q3cgQS_SsZhiL4mh+0BUxVXp(+sBED%bwLFb%(Zqfrunw~?Y4CPyLI!)Jv1?6;H}56"
    b"X7BRb-l4J2r;aXzmI)I1Oee?;1h?5b_(D_>`Pq3th6n{!Z5L^-KN`4YoTvny0ASjn)ug)OQQ3_je>>amlUZ5|%Z^Q){-@Sylgmz3"
    b"Fg7}l$m}tf2I3xmBN&#L57b0!o_msXcBRU|WceP}oEeS>j}hNPj9LHR^S@ykgJh6@BZO1k2MWi-1XbowqY!vPiSg+il&j=H`n=P3"
    b"5ESJc;DhXYA5KN)ZAgqGh48qawaBD>Rp;Khdz8LjHwo^LXuJFNbQ>SG{8IAYTID|_kq-~~Ga}c27A|CQGtSSn6T4SDq+83(*ERL-"
    b"buSsfATyyX{JkT_V_;iCl%dtllc2B$OOoJinCf$F$%12pd=tkwe?KsQHbxD(6X-T>)-K&j_!{?tEJz)sxaLE4c0j72zxn^e&G&(d"
    b"EC)`8{Qad>d3$7*lIe-Ovp)TBN>j%u=gumXWY$)v0=|kMXA?3R{zfU;ZIkCU(9q06)=r@j!QiG7n*lyBm|n_Bbo^8D>^qoX02I37"
    b"yMFq5DDDi?0a;*!@18;5RlxI*j4x6KOYaVq!Q!Eer3>+)-p^UK-VWbSmn&c<TzQ@MJaShZ{|~FpnA^$Ge~l;i_&dF~;7Fq*GCW!&"
    b"Mguc0=7qj9ut)<>mxlsNbNutwh}m~^@dDGVpSMQ3Y3c{}egRpG{+=lfQFU19A4iazMTy<gj6+6L@woT3DE^xJxym2={GecpIY0wg"
    b"O2H_KiY_6b{;4OmgVqdp-b_T;&siE8v<U^Nq$64u`c-73)*V@Aq#Q4t=SkWbea#s<dN*}qLm~;wpT#}3(44X*iQePZpcn-C8|%rw"
    b"`Jj8{Gf2A&S$hJ<Ku1Q~`>pX<wV$w@>dDvt6*Sd{H#=oIW5j%tBcF^s+H>pRB3>1^(NS|=-e=_g-YnKDBGZ2_`wD1<Eo1O9dU4qG"
    b"H{b5Df>qC(`#<C+NapZv3hv_c<5E647>GzBr+c=w-lWL<xOT_}au}K?hEia?^er&U+rYwN%aO&6qM|CBB@<3(l*m5_FVo}`pqb%~"
    b"w{k_hbSBVSpzx_V7}nvYq>9Uy&CWTy-;iXDpB#}zc2TvErIWQ$tv5;+L8PpTA;U_B`cV|+S;M+HhuBC?fx=Qti(Kla2^!>Aeilcb"
    b"7o(EcRSz>s#nIml;M8Ic?v*}F!x-Ruhm|9Q6CoZ16BKpY6_#SMJT&Vgdd>8xEfu6hk}=I7?nhJd1_G{UAZoyBqo^^?nKK*Oik51`"
    b"!Y`RyjHCb`72CT+yGS@E=O-)=O_47^E2GFf-zIE?2LGi~K#4NH^i@E|^Qw8?l0DW8MQ=wMAZksZRxpwYeOT5(9l+g-?n;Hhu&*G*"
    b"Ie}f)>-}b%BtPoSa2Axg>p(-X{o+#*3E5`~YP%gPAtoh&yVtIpO(wX(ofWH@gRhPHI0Yvb;^|<#rV5X^m^3fNRY;|XJza5<YW!VZ"
    b"*Q`Vnal?;i60)Sx?c?6%r#XEAaPjC<1r0V-7%32o^l{VqR|xsV7f#s*o>dL1&azanuJo@a10SJW0mn)QI?JjH=cJ2?ZDkvoEcGya"
    b"kNF<8;%=a&0Et1LA!0+FNyg;HnLMlegV@<-wDt+GNWm5BylYjCyY8<E;}~EBR8`(}8I?JoU08vDQ;YTqq1XVdDGJLeaZK9)7=!ia"
    b"SU0-XX{*VzkLM?&i8umbpT?~>HV?EMvCae4TDc@<JJThOtf#dN1hpHDf%FJIjE^pNFftTtskKB`36n~ED2SXIm|Zsl!bgMR2x<;9"
    b"HVMiC8lJ}anZ!X}9&13{E}tjuQfJq`!OakbjTTYOFz-n}ZT-}Z6^xl61Q0K$vvegwApaOZ62m(roS8x$I^xnUSN4YEyowxKKL5qH"
    b"Fc%hVlD2ogD^sQPDsl5PK{i0zrbunQQ`)o-E}*HWQ4OHlIH1+izvWPv3{s2AErcdJEP2;+ab+IE=}7V@i>Kp~(FT!Nq`_`k!cj9z"
    b"SE@&L;a&=`iEBP;F->;Z4Kb;l{EMgC8O;;dO{m#5o=#IRLadBk$(<s{-O|sPklSI%B@@Gstx6fbr9gFVm%p<P&4xo}Lq<oiBhGDF"
    b"f+d<y_|-(>z5na3^T+z=v(kz&XpV$HvsbXDg_ChP_PIVkacYz^^6+Iv8#|D*E9O7`m8&`x4UD(U$PN=Wq>$YF!aS|m8Ynn$8nav9"
    b"#I#ohirjxF6L+O>wOPaG^ACa}0<6p#5QAJMU-tkx$~~CNLkB_RmJW<lmakC9r*@0bt`)~g^PQH+k+$dFvVi-nwfwQ@4hfM-rK77Q"
    b"NpPMxXFL+?=~xYn#+2EUt_B}U3-k11BETINVY1(*1}+U*{1WoMU1DbZYPm*W0#6)-Fr_-Z{NE6G6g_8VcL!l20%sE1Uur<QK8gml"
    b"w_Vk9>kf6X){a69FFW}KcXmlNi$g2CSnvGPI6=$}!S@GFcnT~lp93SDt$S9Eo*8G~5hxNDi-gn1amizx4M~(clvS0_$V<GuT7j|Q"
    b"kj_>%)5mkzc*!6V3pNgzI!n~qckQ>7x7Msr_eFFeauDL&mj`kgC;3<u<Q9ewUJV+qP0wK)9Rz>^d5t(W6>qjO-`u}C+_)NTXZ?0H"
    b";>5+&r2_d-%>k*4#0vqwRTUeFm}rg7<_(`a3~bLf3<USq=R})ea`ery)77p{icm_kC>Q7kkDBys+!zK<v?Q07T%0%dp&I^n(4y@i"
    b"sV>&G-O;LX1rE#H^3lKJw!B6GL8B2~`p>3$2RQHzK_-{u<{zmSr`c<%75SC~&7}-onN`s}UEj0n{n0h6z!-}g@1fz|43{29gqTs2"
    b"!h3t~(Ax7n5okq<0~Mu<o1GTJ5R&PX8eUYiECS||SQh9^33evxwQVio0K92GZz18?nFDknYe8LVt?Psp3%GPSMwc}cXmhQ%)^wr{"
    b"o6&<hKO%jARw3abbG)9krBlhynIh)Is(`hQ755BtquL4p*k9<<Q^BErli{X=BUjc3Vp<8$0^&oYI!W0VfyPJ4CF;hKg2vrX3OwB+"
    b"c*Sa%@bfZhsdUKrq-yy+8%Vi&x{BZ*>s(QlRln%5sCIO}N}RSQHaLhNLo|fSrD|}Nutw4b8E5P6%n>j%T$q+``HM`=f5vcsVv12z"
    b"qUQ2yuMA{Uc={tbWX(`cb&$c-0hoRF{U+z{wsqP2vjA)K2f<duB7qIK{fTDCh;a?<(xmXd)jmoTN3^5`)zoZTq5SW5_85^y%YLd0"
    b"Stu9~1Pj!d?cv}ri)OT|D8&+IKc~7?YP0=U&?!u+`HU!7yjql((nfvHas#0#JSs=L>xwv9hR_m(#Nr=<Co$7PT&@I~B8x0bu7n)^"
    b"B3ce}^pyx+-wd*WP{us62(Cd<b;Z_MU3t8a8`rVmGjIJT9=vhNqOzd$Uj+5CYijQDheppk&UuBvq2F}VsTk_Z{K;U&fKIlL$;6u{"
    b"jRh7-FXx*M5>J>p;>3lib6_A4qWmoIe9TW7OPn>iy`>Yke^EqEg$_iWGp(ZKtX+Z8V6+mrhoWZ7I1}t5LF+D>D!7HA^0SU}BQMjF"
    b"CX=J~rbVFrEB6`W)J!w{FTmR|BM7TF-d$nkWbYi{UFn^q$xo50=i~;)9XO4IGL7TtOMQP4nKDDVb`2^WG^7>QM)%tS3f2mefwpgQ"
    b"suh4#FX`K2P4FEjMb%HF?~|silafbpUSzafVpz#edsu(^?f-%ag^2q~4i$KQKW*Jh#LMOVF=6{(4r+712#HJjW&e9GJ8iX0$P!Vn"
    b"d_bo|a#xU9|J@4|)xbN7dZEgIOEiz^lNdn2RTjlz32_?B;h}*hI&|h>6=8_yO&!RP(~s9PSr3D?>X=uen!0R+n%X`jM2NaJn*B+D"
    b"XU!bc+#h+=<zUOEfwHN0o7!>Orn*4UvxK#vw1qZpH(FO~fu%RzjDw&AA)3iOF<g||KbKYPQe)B`Lv3oK?W%MhJO(Ml3T7GYA3t0V"
    b"6AnTjPy=d)_2+559b4I?CDU+H8~u7haWZk{Tag$s&_IdRc)8jP#g2CAr-TqaqmPod%<efe(y}z}%x)A4;H*e_N`Dht?9aIQB}nSe"
    b"Q>JNAz{C9c(hKYuQTyCOG2Kcbz8Q_R#K7TUj)3Y@)EQ$F356wkxbAfM;(X>Wc>_dET+yDuE)uR)jFn03(~vuBSgn5zIpZXd92jyh"
    b"W**6*REv*p>c)G<r@|>1G^i;~W^fQfmJ;eU6zlOJ{zcuSh%ghmqsv2`MGx1O4gb@N?o`4u?B#?n8SZ&W4TW7&Syg{a#guGWG~Oy`"
    b"e(1WHo1-Y5L9-+@gd{beG(!YU)hZ|R=1gI_Q?7A#<fRG2-ld?}uVM0EQray#TukDBP_^^f%V0dGTVeiVK)3u8!@Zayp-p)Vk=^kK"
    b"I?)_PIdRx8<$?8%wK0lboHTI}%4l{LMAkf*QI8^0zMG^-Yx%+LQ{xjbCrTHLU%JFTpHr>mY3oXjS^z>=7yp|WZ64uelh>B41cdYp"
    b"GKHn0Bm(v8JN;P!M1@Y{eu*wR7>7c}JYloe`9<)&ka59hGC9aptJWf_!2#ma%fnHuo20fI{W+@=>beoE?vr1b`05U>?`-Y>nFFG7"
    b"5ClQBguP>vvC8x3#c&J&VE<{Zce)}Dm=v8dYWTN{jDaj7#g=Ov(xhhCWJh7aiG>)MkFw+=y%*F_JP88o!9x>vM;)rkq*=&94#~CW"
    b"darA2ixj<<?Bagzdv>RDa(V5x48T<1*Ui|i#TKt^Dl9=KJ9}VewzF`hguREY#L)bla5|!kjyRc(1FM(ZDPU<i6N^;7k8~<i;R5E5"
    b"O(~wJKHZVRq9NJf3qn`P`oqw~uT~qTey+4sG&g;?=sM=Ww_w7eh;?R>u7~;LxWIyVze8=!`cM`mJ1fz%i<vl!)3?*aQm2P+nKhG$"
    b"4Z<djl;wVRLNtA*NA?g4?^MIv)#mM22V1sgb@>9)QT2XhvLP#A+*@Y3+#Y|W%4dU}HXhe2V-NvVt?zQiGsnK%8y#PVg5UaXnCZYl"
    b"K-fdKfszk(6Pf7=iynI~CIS$yFPkb}aO$qZk>$QyS}FB%#Aj@x3?Rwdv+A*R5&IDAFt?dtziQ~HXy$;*;CtOply@)C2oV)?t<i6l"
    b"W`XTw&)K&InFRV9!W*NpuW%P8s-LF0tWwcCS2LaqJfykBVGpFm)@#)bmlQNjYOnVPUR0+8G%O^>b}gbE`~WR3B3I(Wi8YPrZUIBv"
    b"c{`*672Pf4Go2-&E+$QZk;;9o>zdPHdxR?Vx26y>OOoHwMR>m`KLFCZCRoawq$hB24F*^-A$GOqzzZcF<;%1bC{5K)FA2zI2CtWh"
    b"Gfe@J5{QL_Ox=Do#t87H9Ko(9?&gYL1#9#baH-cjw}g=ddg3$gM4(o&ri=^8_EeZA5nz~o#r!}Ct>z;_u?787P7%|sicH33RScT6"
    b"^Zlv=E!D=q_1{kFg5_HMKpsxe*f!&RCwKwRMpF7sDB9p;s8=L0#(Y+KpXpvhT#+b{srzGkG>%WaS|IOcNNPS-n0palsY#zQ?$Zzk"
    b"_-@gyw0DU)XKIB;upE)6FC6ETmi2#Mf$InX7a@?(d4uuYAA4@nfFjdc_;rMmD@cPic5by4PWEq_Q#4q7z$JiI&SL}6?7xX^^T>-J"
    b"+356EDDLcH=mUk)&8LfQzM>uUsrkYBa+R`E=;mz<GA_ZWv=k>St&4AI3JfJv(tR8V<^MZttUUmy#Mwo>HDG+K%2TP#<JG{g`1^oC"
    b"^0>^a>iWu6=Z+>$+t+L%_1$yvWX$E0t>beH^0sT~O4P(FHUK}%*rq{+qm}|t;rXym6enR%Q{0u|E>y11ExL$0fK`OSzls6+mx?8o"
    b"cOeb*mC>-|1<$PPR6|Fkt<w02x6}U1(6DJv1g<sAz$ZBF`b&*sl~M|yEoTX%1;&?BAS9yF$|`I`Dtcnt0j2_Va#<H|M>NW7*R3=T"
    b"QydA50SyMbbEdiRs9A5aa!QoE*_80D4ysFSlR`kH1DSQ{DU92U5GeR7Bvt8KoWi6l>@|DYje(8KfiAoGsNWusHr?v#HyP(K!hSnJ"
    b"C*ZFpwCM&gV<u|tkL~lczSc*b#h?i?zR&GixBLHnglD>Z5>JUj0x=0o#;a=(^0V>yixN20HhswN@;|-uPA1NOG7@0VU3feyl;F?*"
    b"YTtbXnBv#$!&1WYh9W(cchS*{u1>(XVo9Hhn>JQvOuJLFa^@y7?w3}jo4+A0Ru96R2GlRs9av#uK_I|Q*ynR55L;WAD*EZoc41s)"
    b"T;(@K9d4R=kXPuJM^>OsqQkSfqBVxZqZN>3E=B(?w4mMooc5X&efup+H>}3t_}Ac(uZxuiDzPRA6M|XyE^?1g%@_ltw;Q<bs2dAN"
    b"$Z9f9<i6}m!gIUmSuu~UhbuU+!6FbY3s?npO81)S)&kR`nxGWGkT*&0BPTD^*9_~@*Q~%xHBk;K<eX8rGSvfD700=wrJ?un`BS@H"
    b"4(n+UDVN^iSJ@~~Q!KvI8iZi1>#AQZb`Plg_v5PXJ;W_Pme7b5sL{x#28?n+_}s1V7m9gyrj{yc;O}W&zXJxo`tvL~_?sakA^8Lh"
    b"z(e;c3=J>#nyB$OU){_HZu*sGEj1|1cs$u&FP5Nl!6-$p9ta?_+C;4x%OH&>U_j;+65ap)BuOlgm=zJ>EYMTd*@9L|x&Lb>|BE<)"
    b"rVi#~U1sVt1lw~@dy)-MAFlv(AzC_--+~|Kz0WQD5E=M$)SY&|MIk2gEj+JbMdd_zUX!OVs*nrH>nGI?CQOJ8&h`d1`2o)m-z2em"
    b"uO{DYyrQ~fjQveIvo(R~%}4vvN%&}ha2X7%O~Y7-V0WJ+5`XSY)H0OsxVHI^7;aWQU+kqVhf*aGlAhgJ-ud0ADr4tAt&cKu1^T+w"
    b"IZ_x2?pP%fFUknoXBv66(gmEk`ZdG);kp?1ncq)2>*{`kyx@=sX0$49ng>L0MVv$bo(r%ZG}&<LO?h*;#dh!c$PvVBh0Y?728gCw"
    b"Eu#{Et=MSF)7^Aaw0kut8OuF+h*4sC3cxEfAv&Nn5*wo%;|yEoex?2)g57%zS;(DG`mz*kw~BVWN*`-@>CDKhB3M+Wh8inrNH5&7"
    b"tdLqyygKdN;*6N3_U7SBkX$9=U}#@ERVvWNmBuNZg>`M2$ODpmgPj_JjAF&Eh!yF<bg+%nTK4Z7l8Fm7-B_y(l^Hu@Qc(BiKV8MZ"
    b"_!uJcKLV2z`KT#nD@()q&@LM3>L7Awmmz&QN*4DJH7)=AJyiz@P4eqMfXu!3!;`{dKo;y`ToNXgws@;_#T~X|ND|!9G9;ndU-fmY"
    b"d$F^w_82-#HfXXZ!>mF`+cJ0sk+tca#RzARB#ONYQ*gWrYqUL&hkd5G<yF5;L4W}#hGt|nl$7KQf&k|UuZj<>x5QVsjdaUmCH+iv"
    b"v1uRa`;{kuC|ifUps|tsI=wM5E`fO&wX!Oo1UoENTsSeF<ZHNTzu2;y5gY8rZ1(~tHJ>icaYj5X)m&|gi`z$ru7G_#f3$~L1#r7r"
    b"T!n-OD#o(LWDX0zQ0g!h#bFB~Bhn7%ohX@r>>mH2F*S;(OaS#qS$!L7v~UON=46{A2F50DC5;)Hk4+kbkKr>fT_zHODKK{ULqw<{"
    b"A}Yur7bRNhe=)1R*pTI3Bj680s`{|jTj%Z`PS*yoB`2UrZRKx!@^QCr5eP9{RyNEEE(M%@#^Mt~hedux^XWC$MNS#3U`6q)21Wie"
    b"2BSScySU$c7C+J5=u~x;dWz9AFq44B7niwz6D2d_9Ra~LBc&R8?(sUf>1fu}@Q~R8RF%+K6S<QFTQGd%m3man0147W_=4%w5=byN"
    b"u?j-uqbu<IH(yGVaF^3Lm(;MqKU`w>%?$I|d^)_K4B&KWP=zE|Mcau4OOXx83&6BH+@3UP`5R2E>OX5>`-f5#xnPQ`LOi+Lf~yaU"
    b"tF8C#CdcPOEl=Z77M4OYdmNavZa0CJJ>}?nVguK4sV@}A#^<Xt-a{)Rb!5u8cP$iAtSEBg<M&$pbu~5+$maaNdl;{c<(VV@z+M8P"
    b"G8Pp|pQ>FzYga7=YYhi$dMvT~J9=l*sS08Il;hymco){3>bprIO&Q7Z2oxO9!~N<d;&G{c2`EYvd@O_#R*{h=HZ{Xrf;uu*UgLGZ"
    b"fK)w7p+ntgT%n4vLuBkMif~$J`ZG2g!c();$JSy{IL(1)7Q~jR&vxzKZZMNC!x2U#Ha{3c=7p?Qd1NIo!hK7`FN1#1ChB-pgn1Lm"
    b"e$k^JS*2zk*^Pulje4~Pj%cC!^UwG7Iy_cF696NG>Wt%GLnCX?bCyA-(2UB&a$w+Actji16&3JCkke}x9d@(+x*AwoeH<5(<cPq`"
    b"*d39}IIj=EvjQtO4NZg#whx<C7t2*R3VvCZk!{XK4A$V$n9*h7mNMmtyb1=#zd}_kW9LKN>zn!F4{hgdFz7Un)$;j$08}7VXBfjq"
    b"C!=~Z+wC&uSMqR(qFRv`y&dF0Y87gDcmG!mdczj~JP|L#fbM4K5*>Rw=K^`Fd-W#n^Vv)`iB$26%-fO|apO6HC>dz0{o6Ca$>(7#"
    b"iUX_!W8WKug~W7Z6gIBn$Trf36~1VK67tk?8%5t^ZLD^d1kqcmCQs*IBNpT|$26lZMtBO`(R4~|5E;*^IueL`$W1&Hr^244VPgsm"
    b"n|OhET9l+Z8(chh6%!|iqRh&kBnW!rRg-#->3+fJr3IaKd^I!JBpX9VzLP{(&BSf6-(g}A9L}Wv2-^9C&NsG>3p7n~P$C+)tlqdP"
    b"h``V_w4<hxq{SJSy$@}}_CjGLy6H@vxZcDUa?{b^KvHg>Y&i9CZ{S->ew{QhAbrp3&_HZ&hF2V_vchAt^nt{Y^nH;wDH@y)o+1S<"
    b"!>FCyA2slt2RWsIIDZl+dcx3@zV_*(!;o1rOGX>-E6b=|dklufMD9Cv0Pe6STkHUB>5FiKv?&<vAXzNM`E7O`leJ018lKX*GVM=)"
    b"Y#pS8p(Mc@r5^@QG<z<H#6#@6@W><35`qeHo!1v@jT?MmIS2y7<lwt5AU$q9I_yRRL_p?TiDCJC$+?4&#OrP;Chx0~H1Fr9OBmJs"
    b"+~~%Jgws3JH>lb5S~+#n8Upb;zX=5i)31&vWyI7MprZc8{+DWq+Q~H2Hi9Og;s&BaQYO7Dlk*8ZhH?_=-68Dc-L@0~ukhvrQ}Dn4"
    b"y<`3(Yd{P_Y33r_JEzElFI<Za^Jpr+1_sk0mV_+=O+=@^2;#c1v3n*Zw=y6J-$Jm)g+eWc4b_QRZzrkTMY|kB>A^7tpwdOEK2l7p"
    b"OJ@w&FjiX8--;+V_a0t^k{l_{81Ez}kH7l~4K~-XEa84PpgNNWWt=SF;houkCKRZR@>Fc!XgCugQJ+{6=9qL<gZSqHZV6~$VINiS"
    b"MdZ*|HQ18pV2TcGK|tj3#K2o8d2`{frXQ9MW4S_jR**}$;-J-C8`!l|ObnuSg9|^@nvm}#zcKQ)p;@1XX)_Vd2r1N!U>ylBS=T4z"
    b">3|_@nc_p64Cb(?g|eOolrt|u{cunen~;b~+HW2K*Mimg)fs00cmNq35^R?;Y^=pR^yEH~rWLgBtF5EXnZYa5*&bkwqk96$-4-a?"
    b"7WmudTCxt6F-sQ^6iP@C^p24WD+vG_`Av3VLK(=!84&$P570u)<QjCJpC3My>B4c?W!#P34oSHlFao&XJ$u5@;r!;KRA2TY=rt=6"
    b"zEw=uhGaora#(dg@W!=O72j%+=XYBWGcTEE+uGA-nD((D(y0vIXj{Oj0Z`jrB^$Tr99Gov2igJ3G+?t0ghr<>?sgi*9!jDAtsY>H"
    b"KUB2?J0bBpWHs$&qaYhoxTo10)KKzuGN1F+hzqL92L(h?@uLH$C{Cp!Pa~<QgmW(rO^C=YW0C`Nf0!}$>i#L%!#{Ur*o*YRu-sa%"
    b"Th>cEpiko<9WjcKQsdhNJiLGb^iU%>VxQ>+>4@y#g3~K<LmyBjN@2$#W(H7??rn9xb`w$0|J8Qu>HP%a&V`@o!H6B8?0njW#_jFo"
    b"xo=fT?B}FyWMHt+?N!Oe+}ELbY&CwBT&7V<q_f;W#;lJIZz7Wh4rst+;blYxqVEpUnTH$t%zWs&gA&~uFxl>Wbl4Me(w6#D|K2EV"
    b"`7saFw%r3JILCa28`^Y++%U77>WdnHuQ4VfvigejOQ?TUS{`d336y*bY9ri|hHp9h(Ngzm5-7=$!sz3x+lAc_yvoj=>*2N}!DHAy"
    b"G0k0pnErLrvs=NJDMi^j-5tEJmKlW$pduqn8APiuvW>x_JaNn%{$>!$uA)wYj>uJ+B9f~SXx@E!Gq=Vwtr}sT4p{4RUeKWyS+D4g"
    b"Q!Y^q96j@-w~K~v*xSvn6~QR!HN%eS@m}og8B43ZCGbj@M%T~OeEep-aWTVB)IIq+Q0h)#kAT}a1rF{+M6l3O>H}j3*1{wC^Fth~"
    b"RjcvLwfJx^01L^*fU3j;hQEX@3c*~xSYYcq`!Z?=op_QuG+HswA_>CM;uC5^LvHCa;CgEN`K5Y5g2$DZO%w?R7N`e#ynt}0-N#bL"
    b"JP^B6MvM$~oF^u@RO0VyunR{5Q{4qV&rB;h{biy{B5H|sd(~|6KollzH8$du`c51#Y1L$InHwV8`vD=dMoXaA(8uK#VJt_EOsi4N"
    b"S>}Pj(7l;iUD_O1%qWRBQvae;{jwd?_!iI9;q!{%KyM)l(!sMwKlF5UDQcP{$sSjo--PQ(>Jep_#A?EJpVhyiT@tQB5k;nM19k5H"
    b"kUES~d6Y~!ZkDwNG?%xCez4$u&X}tX;hWYL!yaDC2HSujBQp&o1m2Gh)A7d-RDDFaE3BMd5#)ZXda|SPi>U5id_8+?eA-lEYLD<!"
    b"RUzs%wNDi80)XqpiB~@#IkcCV->5=*SOfa*vsMytn-A3Qoi@2%R0TRCP|jMA?e{GA((J|p!sQgGB4Bufl{|f_F4*ItaY(fU{{iFA"
    b"seuZhMeay^;%Dgt_JrGN+Fki`?YdS50!-*_zYKtfc=`oiDBT8`a+m!KLBdH;eW25D{agP`jaXs6#84U)$ocJrg>Es`x_2q;#(VO%"
    b"1>y2|X(>#m^s!n(JLtmD{qLCOUTFtr?3hf0%|K{qq2vHX9!p=6t>VDbu?goME%pQD>}*C@lHaQ8^US$U^L{Dt*E^{RxQZu$${K)L"
    b"P$A;!HF?$!#hh}+tqZmWOqMAp0pq7Oqdd%Ik-sE_OEbGVt~rJl!}83AeQh7TB{jH-Jm<ii<3Qn0$WLw0a>IfH$@UWibWJpIcDp9="
    b"4ypWW?$;-B_*BywAbbi%ne4G}qY-6CBUXcpI4%cvfSRG0et)|Kf7jy~i2>r#Ud>h(g>KkP4Q2gUm48RTOVw1c<D&V?&%;DFIl%nA"
    b"DWbu9x4eyO`Oz^uyPT3Yyn$TPMD1V2@rvd{2i#HdI>eW6Uu^}44|wn~<JOXIDooM0X5x1c^*xU=eK=lo)Y{9;?8Tdr68Lu@r~xK@"
    b"sL7;v;^3cb)opL!c<MI7d53bZ)a*+7X?y<+qu^apWaa0PmBmsCmh1BGm7<?nHkv9PX-YbE3`6GQN4%a9RI89i6Ng6W2G_j<-p^N8"
    b"C7m9AuKL<G4tj!frA#zFDFu{OASo~!bNKwNVnhB<r&5bJM=;qn7@&_<kA1q`a-dGQ^l3n=>b*doEZE1VBp8N;QrrfIflStae#oym"
    b"V?3v$vnGr;xV7(7p$3{OQR@Iphqn2&*~N(hqDeWWDwFgN<AFVeqPYC8QW=j}Q4*!(Or0>AZ0g>XxO&hm-UQa|=g}Dm@<LD=;d{Ss"
    b"jYjzC|I>!fgjm(H^rE1(uSS8A)E5r5a-?|#oDOJgr*Dgg&dFtsLQ#~s67iC0oHCXJEMTSEiAbSVM{8HXEYLws*3D5AlCmcgh)2ra"
    b"vP~gY;w4M^atUk&)Ud$0)M7K_c&RK_S<70=YL7y+yGYx(Yo?AWb%-P516I8Tk<hg43UpQUs@+DGmlKSc65AGzWEqg-QVW{j9?F$F"
    b"-vyceJtjR200EYQuo2M66LY<bF>7=b*(MytD&WxsRj-hG_(h1`RLj?C#h$llzTQAaXiKZeDy<%^g^7)|1yQ#Hc<1$+7#@i4_kMWz"
    b"w$geZ<)H_b1dW8ZEfP)lFggofT^xWZUOiKom$<M$|7CkMNQ$4eGCJqI{j{)$jMts+%Z&49BA>2aQv|Ptd%mM6>3$Uh&PP8#s)FPM"
    b"PcZ5>++QAGm!;68P=Hx9n{J;{53}LxMN(U)2aCsYM7&&BW~bn<Lj+BEg-vEvx;~2N;5Iu(-IC5wVbuA7Zi($S3Xy7~xLDnH%;c}^"
    b"6^`hLDpEE3Ohx+@xGPW~Ageq@W&*Mjv~Vrv!+%mARFY!e1vWT93KEed{2tD=%-IXPcspWsw-b+;gzhA#5VFngG>;}#2Kt8~_wBC^"
    b"&^XXf-<_l$sx8aD{ktNdpIGKoBMLXTXGopXAxHBk?c$kWS9dC6fWO{X@Zh@9Mzq@+<~do%b)Wv&ZIK#6wxFZUJ;5Kb2dkA7AzhHq"
    b"VnB+Q?t<b!MuU2BDs4|Tv3%IP2XhMSuJtNj#{L6IU^#E@7o6d1zCD#ZY(6$yFY+!w@veow(h}vimDB33aCevDTGJ}Kz@+MRe|i0t"
    b"3SP3AaOq5{(4&I6-u)+_Z;}6o40i|uLP6s(s6ZhxvVM=fK13~@UDQ!*ekqPu7_{D(4(yUtT56T0C7zB~?&r(llXXo_t#4rK20_zO"
    b"5IaXM5jFEoEXXXdZnd&79lOFds!Xuy+Wy10$I=KUFuurZBxbzvX;=ML;RIwz@~C-23U4<z^}GQ%q~i!tQ8$x%H=Fo{l&V@;sn!0q"
    b"BFDBUj{ZGnYj{{eA>uiM3uX^LXdJa$|C{OJ>J-<Prq^qLqzyTvM*%{RH#WxEGNFj(@orT~B};_NFtau-{8k<?s7*%(w!az=zh7_j"
    b"l~Oh!Ve&9{hg|5q*Z-swWV2oQw$XVrASSs6CuE0>KGXvT9svo2YeNGWSz}Z&YVIl2en%yP5aV7AwR^~ER6ylvPtC#|gcm~|1NMD;"
    b"(R$Z8+aGqnt<zAHno>AZIdG8!o9;_ny%;%f2KrdS(0PJ3xB!(mdqc@@;SW!=SJfc-nD+jQlB5x%WM&s<BXtaXmc;1gI~zJ^NNW#U"
    b"erJ%amwI3cW-lK6=ugWEh;-o&g?U}8)h6DStw`d1)N;@tQj$hOARB{+h~GdA<i7~XLqHY#oXlBbKrom_COWFakq?L+c973t|3alp"
    b"F^8=PFLmtB9o!DC6XEy5Z%E|4yrxRQg5w0Pl6XK8&y*!tXWn?5;sT##F<Flsej5DxTUd5s^a73J`@aCZq9Di}a@RrU{XVj&+EwPj"
    b"Qh#zYZ_wI<gwS~_DS)liq5d#IAw-Dd9o0-#9K58|8ID#=MToK+lQXW?^{lg|h6o9(U=8N}h{jB-VPH-p3v(cxoDcP|tUjxYh;L$C"
    b"2$U-h;~L><U%ExclE)}$)UD8ewyA|~=B*Y=-|1nn4z%~Y`%((I8dtVq=0iAZa`dtu8W-jJ%?_N$eWlCp2e>|pkFhP>Lvtm+3W@+<"
    b"QuKbSgRVlYd7q|;Hjcg9Ia{ObEtO0Khofu|mYwyX97<xo>+36MF4n3ou}kbzEZuEw7%{048MApidohUd@{r`yMgKDtJTkq>FF%qw"
    b"-Mrr*a9y-+B;>J@*|j~&GVj($bHNrpC;>FydlU+WAd^oq>9Zjexg1nzfHa(OnrVir%CwD;N+ve9dJjfQ-8$bQ_mpiZ7rq-k$(fsI"
    b"JWstl>&a(A%iH6NKghHeSQyIbvtq5wXMpvtL7&;9vG!ddNL<&<N*ljOGAM`feSnp0^qY;A{Sc$9%9`XqTg~m0>_GGWZ)ZJ491qX-"
    b"Jc<ijPDfL=la_E)KYbE-a|q^D^${A^N{DPcr2a@<2xE2<@TPe4FgY|qA^xtucu204jo5n_z;iS|Q3$rK*Y9(mx9OGwjttQH6Q#(m"
    b"cG^CF&CnXzR4NR5%iiElm=u=X;ouGDLB2JM;&_%I^0l_7h4@itAs3J|T~^tQfKYbm_h#ehheaK2am%C!E|uVRPopZcX6yk!&-Cee"
    b"i(mcI=!yJrc_z{jU3-3_Ci)-AgajxJz}pxGs|d?$AqWoV7$OYcpLQxdWm5^cyg$ZcYwRAg8#x|#w<|D02k**Zi!QKf?oBEY$faHz"
    b"H7O0pDfz4nTN~F|t%1tJh{zJ}Zv@UfDF<Rd4Q8maQT`4s3V0rRzYFwW=PRCov=Lfv^vRnyy@H&hB!6Q*+Fc!*F%)DHoLVcutUHs4"
    b"=*ZCF({R}p#4emfu)shxgeVXooc6V_NBEqdS9+5FKfdp-=K~+~2nbMTuQdtY&>kbXl{Aewrmi0#2wcdf0?`YpgXKreTe(wgo}f|)"
    b"7hQ>Jg2I5;dgVYs^D(_XvF?iOzYx^m&kpC*p~de8wEA39^m|Z1Dl=WdoG}NKvs63TnL`7hBLF7P_JUHy--6zoOWb!cr{;Dm*KoZj"
    b"hVn1rM$^_+GAu8}#pt2aJ6kqiExQJ5KTK{POh>!fjuX%D@%Agc*ahsG6%cY?V{G9`r&l(AB<F}FGUdtWWZ4$82gy5M^N+zma4y-b"
    b"ZjMd_eMn9Omab1`5Jh=4zNLq|my=@22_RGX?T=Z?7v(d?up2hK6^GrB?qWM=zSrWJM7rEMCtWxxRc;16Edt6_A~g=4D)hGwAM-YR"
    b"+JAk|wG}}Hd_pElx~)JccevF{_If|g8~U<l(a)6(5-SwBmsO(4*GbEzgkvs+$>4bOhPc7zujOG+1~(~|c&r#N&gH4)d#N`{t)V-d"
    b"j^N*@C{6Q3sA5P}EXr5`4p37HmsQo#$zo&%PQ+|2cGIRuzs5{;QD9dPe<TECdyyg^!+LaV1HH^?3minwTBj~WM3-Mfn*VT9aORL+"
    b"i9khDzWqb9v{kd~01fW;5g-U&<bYUg7EG@b21lpoTG2i+ba|kf4AS~foc6EqNT=mdPCkGRQCLAO+BcQY!2m(uUGh1Zba=s`{yLk@"
    b"5!@KjofA2?Wl|;qAJp0wc<-J$wHG1TWQwDUz_4WgiLCRI2sSD1f<=DS0KP%;^C})ou|u~P*}Yv<M;HW!#Vle5TEpu-uZz?UrUSB~"
    b"213)cj>#<QX|VKB0JSRTf*trd)TQ;`j{}WdVy-<B$0>NaZkeq4P*F&(6H?kRU_?K-jGEfeM7XX#7PBoP@4(khh7>Y0Z@EI}3a)D)"
    b"h}F-md~3C90lQg~r^2;LjDb{MTDxT{Ev5?;(4cAg#6H11dR|oj1vdYS`l(<p;O1c`jFMrcs!yhKf0md7lZ8R%{d^Hg)-Nt&_T(1h"
    b"uX!C~co1JvXyw@qB)IXhre3QF>R$97)KV7dBdDW%3kPhXT;U|_#7}YC48}BED9r2rMrzAm2j0kONHypy?37(JPjn;+6w*gRzqVDW"
    b"?vRgY_*Fua*2ws1_N*1J&<8|V3i~Rom03kNk<w?<rsd2c-aTmGCng7Nj?qZw{y-V?KxhDM$?8lGM-AeGFgl|wi`CI@pJ(Bl3k2%P"
    b"cWq2_ObdBIsW{n5N%fzAYri8imO5ZXX5}EH6_y(Htw^R=;r)a3T2JihuMM+qd@(hZXGvpT**kX-+L?8kOf5?5-Sh{%(o#pyZ4Z8p"
    b"S&tjEf==;6t?3NG_#*S;{h}4>H*Sc9o26BboQeD-IXf}d%D=5KD$QPGY8&IH&i%yVRcgrj+ESbR@nMo(-qE%u`RU7W(SUPuSFgx-"
    b"z@zY5h_-#~123$(<T3;TycWpGrRM_)Yknj^0tl+W;i6Px`DVst_2RMcx>GW0eh1eD{KiRsg^#c`Q{lsKEYq6dduSoVn}T%s6TdH$"
    b"Ftv{JrP|R6l<e7Bv@IV1rcWKa;E|eLV2F;%8fc09Bj=dyMY4R0DoLI)XT92P_YZd$h6wX(U1fgQ>zD1fejtok-+cA`20pYKa5m9g"
    b"F+@bmaj6td87+|3?LQo`7ZROKP+<<H4ZJJZ&ht9!@EO^Gt0WVcp4<c`LlT3Q7Bq_%>I_@WAOYKZVG+`H<mFNx93IA4X=&G6j+h9+"
    b"jNcrDYPdi5I(DMRjXg~p_L@B0yFU}H9Tdm_#}0uZ05CHvRYF*}@S(>$4&}@QAhGTu3V-$L-f|q(_{9){dm&NhZ@>f;{9?|&$~sPL"
    b"?jZFO;exW*u9mzB!1TrhVCP5Di1tErdu27WEsT5Z4v6>N*6s18h3@h0#{q;C8Te**K55urKz)R++rLxh-r95^Bpc}j)kKVsLwhqz"
    b"cY({2ivE`8HYv(RHQdoW%>ab@*`Dzg(uZX9Hb>SuoCojjtP*n9Us*=8h$S?rN<Y<OI0%EvQ*Hp!SghVYv-xC9iqbDX5FKp1COAhk"
    b"0x{XE2Q}W1oyO&OfxmOr$-_a4TN;FYM9e1buj%To6BY!5(4+`iPm&?MxA4n<1&SJvhX=@J#%ZTPn%)oLNXyHRH2@bB!MB-bkGvr2"
    b"DVhA*&2M7@^tfiFohhAo@Fc_T4IxXp%T)e`BZ_0nymbWy+y)qZwE`IS)uAky0`gWDdl@R9u-8$ONg86k%J2U`qnB5G(L15=eVvp+"
    b"4Rj4-zQ>)(R@%7MaGdWpH9%pz_29&!A4;`a9v$NW?lZ$L1_f!~sM73f4Kh`7DON#Tzso|ZtthiN{ARU=YeG=W>!#;@dn%c(Fu@MF"
    b"%}eMbm6S{rpcUDlq87Q|@13})ea6@<R<LF>kAbR#Fk8ws<HB;h682FimV|i`2b_+-CfH$!{M$C*^68f%G9GS*nozF>%5S+pp_HDh"
    b"wkJ<O$?b)i{?BRJakt>$!vHud_~3|@S@+&2`1AiltByd2s)ZJ1bQ*BC8~%ztYU|l)`0&_Z7-(e(t!dwXO<7i!t)@H%C9*BJtSkEO"
    b"F3H`c5RwD8ZEA}NA|5^}xVQ?6KLTu2jZkVxQzfi)I$1Wa_J8bTegrq7&dkUv7&uZoV3XL@LlIlGc#Vx8U>slyy&z5n6A!|XDV&W|"
    b")N2Fdc&;sp{T|jUaePNvJgaT=H|lsp7Xwk!*NaYi@sKQAyM`G3I_j1g!Xey!4)wKy&$rJ_%#B}e>%&Hk%!RJUY>k>~s4o*Acyupf"
    b"1@Px8OCiR_QZB}4Z~({nHfroh@n~g&0;_6R>sll#)r*8r+)zRSrnHAn;&ncudjx1|RLwxy2U4XRs;+jnM9=WlKdV7I8t~X51mH<|"
    b"*K0xlS*a>R%h>dP#<&*Pomr~nOc))w7G}v7c57%UP2zgm*}7FjB>17DUE$d>rY2HPh5&{v#-tsS<2E(87JF(JvjN4M_U=}12fjxS"
    b"R8`=2pTvR6QJ41a+*?^nqZ5x9vxBczF{I^VK;9D!qmi<zqXqyI<r@&$K81m{7Va&B-PM~M=Yi_DPPL7=4NA(BFemWc!%~X&P@|EO"
    b"&oPWi+FvtRvLM%FoLfWwL=oeW7rmyxab{ytL@y;wsV~nTJMCadawbC<Bm@maN@vdLrT3fa^AA3;iQ#K1U7D=mJ$z)Xa(o^FvtOlx"
    b"c8K+}pf??c!$SL`Wi1?>wL~o|=u}X*gz?fRtA!I&f0Wz7g{RWPvnil;od$m#z`XqbaKAcVPF_49&XYo1d#$Fe>iPWd0Qjb>U4(b9"
    b"yF$g2>Bb(}=&(+>^y{qZ@eQL{v8br~)**sWgl(SvMX+WBfkP5H94kXDNBvOjxq5IDfejwtm~x5%_4#R4^M<TA@rN?zCgr2yq{yJD"
    b"L~e*|Z`d`Bg7fZ?_g}HvJ%1{t$=E!>{em&ff#CpZX^Y^Drbu|Ail(&nq@yI6YP8_xlF`8@UGfDdih30|t76ra{cMY~UdU^T(P-LO"
    b"7hc;RgvP-<5~ngWN$c7*&)O0H2X$7?!IfhMoOk^o%k1m~ga!(^a5#tldc-Tg7OaDmQ~>VNSaQ|wf@q~ngn6I)K-SgdJDQM8MZr?L"
    b"eRHL^ew-3sJC$8lAss_arf<u>GCmdXgkfe#k$T|O+otlcC5{Wm@P8y!EM<=1Jdo*Ny9*gRB!zq;@$Sh`H@qkE|8lB%DwovsZGo{c"
    b"%P>jI4w2!M>YDEMBCbWv=li*ZlPMr4zbQB0G5)zDJmxl~CPHSAXOZzH1Q~$$c?(;m;kh~EZ~c@U@`{ejMqm2g?$*Zwz9prPz3^0N"
    b"rCHI)vIR;R6=c;U)JNN9WF=!DV-q!n#TcQ@78J*_=}-NcC&vc4E03RO>P3abx*`TUX?uGB1BEjyl!dz%jNAa4`_+y@u2Q_+5?jyJ"
    b"HAN@=woX_YlAIbmj0%aQW7TBMrUd6S3TwWrum>$fGh@tc&9{%C-lPS1lYsCA9tBHV_3;}Utl%UR{I5emT%VlAcbuy8-j^^JNe#96"
    b"AvTvH{rxDERl+yyrGqj7?jB6IW!E}DFdtRN<_zIUPp{$G$z)v0GZLX>f;UjUN}RYp2zR>66u_e+NP|g(3Vak~;&u~Tq9_gb4-}t&"
    b"{&TAMn^DAn`pfv!VIbOu%fIvPe!-2J3k?jxM0gvU_DJf4-{b;ng)J)<t#5!LpUm&r!hyuss`1=g<<M=8vlKRv4MLm&v23Bt9fTtu"
    b"E19FhG~M3nXXSc{4E|--61+13D5WG&g8UEr3ZUjl4`oUl4j)#KyBps$5F@~o4S~EoH6G3yq;+2yq*=kuER${N7*OizP*(XkEc9{)"
    b"$oRRAE*qs=@%!xw1HIt--&cbdkruyD?+id`u3hBJ%T2&p$s@qm#+Eu6(Gc~QlHyWeO{3n6>^VPhA_6^rAHoVs?7W=i5~P7yD`EQM"
    b"sRBC1g-Ie)^aTcsbJmiw=Uf>U?h8tmlo&T<i*gh(UWPrvmotnMY^>MfB*gJ~C_9k0Q+*}#_cQq?xUOnMfGV%td&arHrW=LP@-Fjr"
    b"tQ&VA>X&nykb#++`z_?>sPZ1gzPi7!eh#W6QkkrmpQCmylu6nBc8T`o^<*v~8a-z1o6AVy7?-MN4}kf3BN5{*wjekSrZw&ij|y`4"
    b"`?uHwsAqrgiHmO5wpE=GwiC(NF3TRSpDod4enk!KI+&DiKK8A6m8g)@1|&%uQg7KbWc|Ll6_EV@ME$4gXjdmbTdqWtHtuwM(MK{a"
    b"g>34{BmXUCnzH#I8+S4(eM#~|t*%9=1r67wS|r<E=wwrFoigW#EQvj!budo7gh|noVsp{ftdVASz+;S(j(@5Ea7mYUIfx-;MfKJx"
    b"FK7#7{mrkAYh5#5wtK!3oytc|?vPFc14$#x@mGGXs5mwPh)jJ*$Fv0B0?#wHE{!e=?AH1#o08ov1wtSl6iA5qY~WRoIp2cT_F|&x"
    b"bYZ(n7}yI%F%T_rO*uNGl^IGY+Y8B1B!ymfUH``loVq%!lc?@+LkTC{I$_8PL#SV07d|R@c-|A)04hx*Gw1{tG$FvU{=|JQu#{kg"
    b"{-QCRA4|!r!m9-@g4yuJa!$8An-$MhRo9pv9|rEf(*_o9BVni;%%KOiMA6mENmmPo-Gn)_nM7+<cylx7Sd(^hv`W)kG=sH;K7c^T"
    b"sU@LeWYHus{I%MiL-PulfTd$Yi*aJpbSQ53!|x{3-a`S0-?}W3Z2=UulC{4&!VqF>+9*}UX{k|+!4G_V%)wDfIs+^){o3j7c_ae^"
    b"qh@zBQp|mitQ@;S2fxJCGO}$$DiO)V`YY^J1BE;1iGrHeq8(aXt4%HQfS2siQ$XpNB#6!Jk=6OxL>5e35Ftf{SaA|Q-gDq5DzunS"
    b"n*{7T)n{}<@@`>AXJhr#yb?r1=2%wp-5iF0STzUBnuj_#d<I@dZ1qZ}g$%=%((!&j{mXv1jO!FVtrXCp4GW*;?;6*WILX|n1iF&@"
    b"`(<{CETqSuW@6XRIfWUM)hy9Q7<NRQeY&`xvo%|Oh-fW3!?ya<;$V6GLfi2VMhKQEuQ~;$zD<z&bN=Kh!^G_fz|%!GQ+r#CyW1;I"
    b"n-ZRsg>Kr+y+;&bcaPQ*+ibtkHI(MyDg}G|2u2O)UyE+^(rr<yfla9jFX6$D_LRh2N7zuT0G5N~ku9pZQ?x$WDZ<k+B3~FZ8&6+u"
    b"&YgEg3GsM0TR83f><a@ad>#~{i1nm!(@EluphDI1krkm5UNl0K*7Z}N%NNLGp4329wH9D8XO2V1E}HaBNNx?vmYV^Yp|o^W!?U&B"
    b"YWVe6>r`mF;)QKQ@-1@A?*`vg2tZ)fH>6Nbt7Ejz49fC!F2wkVwKM&a8-i%?6)Q(f+COv)dIy#88sD7L18627XeH4h`ug~d5%4h="
    b"(DKqO+FmZOQiBvTbucd?f5upVDWD6)SUEx`=$lkvlhuAks}|k!)y?@|p4`nvb<*H~9?s%N2*hQ`ltqi$d8)%8>u1V5$OGlhdH5#H"
    b"Ox3AHJde@oHjgvS;i~hU4eJHz%l*eZ%U#;H@hk&8a+Co6TxoNCbZiVl$n_J)begBz1<lL;V)ymPR`$W?tb%GgN>Q-R8(2$U0y#im"
    b"e_WsU^iR3k)-Ke%sUt-Wv}-x)@?+$o=-2U_Q!OAamN(chdzuQ3VWo)Wz)enDL8vuouTu}(3u*|7I9p;*IfJ%U-U#vQ;McEbOMlkW"
    b"P}_~Wc9FYQ>+MA`4wXALKZ?}0VgVKUJyP#~sP9&^=rjZ>2VV=ltcXW8dOx|&U#sbgYkEls#MU4=3aEw>8`G?Ewm!3SYOcx<`x0VB"
    b"x}B<{K4d(J7)d2&Cm3OB5O&q7xe4ji6S@9}pJFJoIBA2(r;M!<h^emNX;n9Zv<&%5=O$d-k=c?Go43mD<UUjVY7z`n+<CgmapqE2"
    b"pv@iV(&QW-Vx#PRKqN#tmdItG-TlaE>e&Uglc?A11lM8dOx|9th|0gQQ<!uoUvW_CB?Z0#)wCP?&$8xV(?W65>4iudK^MDw3u5-s"
    b"L6m{ee{2tysP2OI?EZ&lwqOZuc8$Btt^F5ugQ(N_gGb+3;a4Ti#S5Q%EAsfGzP<LV`>w6p7`vA06RHJK6$QAJmMvqC<rL8STqCuO"
    b"6hY6NMkl%grJ2m}1&4rWD4mo8$MNlyo0*kqOK})XSG!eJygf9iSijZ7W{|bSy<GlTSZq|A=EhiOB85YIp!~#giHa+aid@AJ3|#SK"
    b")>?}yz$dZQEwm4&NjWi!`;DrH3rbG~<%aM>#d(UA$qQ{fw3B8)SlAX<&D1<}e0bOtI;FxuZGfdjbRjf*xg#A9A5Q$7<VixMqCZNa"
    b"i*fLu&|WhyQ}=(om0>(&S%&+k9tz1~QGTI)O>`Av{q|>;X%{>|r)QX7uTzOqc6?6pH<`b$>{{EZjLk4J;79Sp5E6=4Jn!+pXt(e{"
    b"aw}*%b+&UB4>>lH6%K8RM?bV0NU_|BD!h1V7X!L$WY#LsHtO<Mxo2>sBv*Epi#3#Ban2j2O>%(G)!8b@9!1-Gt2tPf!-*M3Q0%w_"
    b"@H)GH)Nj?kZ5&(b-T|Tw{>6eHKkL=d2;=mcRv!d8D5xQz^0`db07k%J^?t5yG6sbkryL;c17a?eO6)x!j-Io7PY343<@JA^0azy!"
    b"WqbeecbfPqRQa#s53IEC4nu`!3x=RI%c&#ElYabWHP~u$*|d5^C|3PH6WHk{N}pt)0pUZ(<~swD{-E8WT?f{=BrkPp<XK7DtX6?~"
    b"fpK%tHF^l!jH-&QEnsR<M=HciCUU<*!W@2aRoLAr`D}0wA(%dHHNY1Pzfvn(M<ZKEEIJo?nLP~!_FZT|+Lsq;l%1cJ-<<CxxL^*5"
    b"<*I@tdd^Ptgky5HdW^3V=U$^KR~q#;hHe@lBV5u5QpE8NFd_}40>q?pTb|<}dH3w+xplfJ{(*EXhigL)%;9KRzPR+))DLH>fDjh_"
    b"e`@{af3KXfSKugWyl<aCkA+XhJyQ^c=oHTx4z+>Xx@R=Gw9b_acWluC|8n~^IFaO=Z#L)j!N)1Q_H+f^f+zQWJj5&7^r;OlS=IqR"
    b"m{BC8!7Lf}PdA*@V!`mYUcNzxRUK;jK}i5#!z(){GMdHuK3m2MUsyW~E(NTFl+_6N9#|{7k<~i+AN+{HvMlwHoH#{>e|>`U(eeYI"
    b"87GP&9gSUYFc!Fu>x?@l=ZVEwy&3s!$Z{pDQ}yZdb+4S(cdv$Vh$Tx?(*BgYik$s{U0vSq^Yqg|7ZD#wL2|UU*Oj`~Gjx8DH)fZ0"
    b"g9w2DS`+ZijUERHB;x3$!N2|c{#jQjqJfrzRJJ#C8EN1S)OI5u$sE<Tfv7*Z%&*$GKugyA`Sian*=uyU0tmTvkPdaxl;-$VaO&>w"
    b"H@35stSuoVG^27T%VhfBjf#Xw_pRaEPBZJI?io`svBES*zQ2y%rG#`&1{+-#-96PE0y}``rXriAAjtkq<H6J<TPOHLsSP-$2#GFT"
    b"%^q?=8n%O&LyBI2{%LonY)Pg+YGhWP<o+C4?v+SgFo;jm^D+E+X{y5;qQ&jK2wRMBbcEXl|1U;_qe>b>#1#Z}`^@Ze&7z_n5hcnF"
    b"TMR;r7yOps0Yi2JUR3CmBZ|VN`DuUQM8pfJ0lDhG)n(QJPoVK8XAV$?{g8cmj_xzz!Xhr#{gXfSdiS&m)3`o>!3E{YJsP1hs^hx}"
    b"8gTt$r268e`44o#l+sOoa79Eo`eilP%Ogv-m}za4n)x|c_Tj41avPi4FNwx6Uv_&tLBl?iptS?UeQ!eaSn6g~pphM?(+Sf4%n2h="
    b"th{0dO)M>6pci;N*Aq(F3nrZ%eNfn6Ht%f4V6_c|1CzP4TaQ-wRb}LUnz3nhSA{k~GU0lH6Q>*<-+0A_9b+iCecQQzUxJGRqvwEr"
    b"i1>|X_L5wO5ae|E7af}yayERVWu=e5naGF&%YLJq%o&nrt9p7lold1pwOuWAlfOw;g&>rQj4EkWWr$6_(e&HBYZq)HZEtJqq)iV0"
    b"fQ@bAdmBp$PcW7gTLkGNFoS-vAMi?0r9uc8XR!X7B!T<BLGlE4^ZN{8?vw$V`2*p{3htwOvt#Lpq8C>hBy*yKnDbuX=t&M&9T6`A"
    b"y$*Qji9gqtsWl(Cd0yF3CG%0%)94e3EzD$JpfdED>HtRIc-o<O2F6VE6Qan-Nq&(SBN7*ub%Z#H@Tu^zYQ4f!WNLSDuy^RG>+l;G"
    b"3u~^pctZi(DZY*ysZYCZLp{=!O2oRI*1}#E;(Be4ATR0|45Bz{jsF*#Y;UYr+ck&n-cOXqymn<TRW%xf(UlLo*((cNYm5KYugh+L"
    b"B7t;eL$3mOq;KfL{#PX>J}s=0dKE1JOVPs>`Xn?y&JGqFHoZIGs)u@fa-t?!#RAu5R_XeVj6e?w8Jmb9+iwitN6{I7f(D54Wb#Af"
    b"E*l3iX6&@fT<e5Lp?$>D7bC_PBTf5|!+nF7Kj43`FC6N|M|zxuffE10fR^8y4nFSkY?j;aXt5Yp*aHf;-;LJqXzQ1cg!`0a^UInQ"
    b"hwRmP<=^+L?D-IJ`-CG||5oVSFB@G7I%0kueg4N+HV3X@8oQ)AGol)*4oR^zIjqR&2y(bLd3}MhU46uAzx5&Omb|Q-*X~gV@8#uw"
    b"hR=H^Qp+T#Cr6X?87IXmI#3^T$E8(X6UEH%&mPKHvFV)yDSi^Bwy@xr*#*ya_)m%|W1rl?7N2vmrM&nJ(brT@e&7ETP(ACx>Ck?g"
    b"I>^%d$5V;cj%(p+I<bm8pl$(z3INJg&=-G6wHme!w-9lIA%lI=-5Ss80jfGMzjXy_szaqIYtrV*5+YMLogdjNOd9(^1)x@i_;t&}"
    b"JIG~rmCk6;IVT}(9^#+D<ZZe$%@2UQ3KcT<G1`u>N)PwS)l@z1QDW|&0`E>4)umK6#q%*~mWT{CkbV(q)l61ipap9RcSq3S{hq}|"
    b"Fmv}md|=x0pN^rvX`iDy2MG5W{3d_4h-C_L9_L=pBMGZDm5yvh@qjmGR6OvxUKV;)g3gG35n%RnQ1a$L>ba)svBD->#HgLvTpp-z"
    b"UiG}T<G{tPw>Bl_xk_+>3ihl__Au70B+}4?huC%?R(hvt{Dd7NPaYZg-)n6;75!WGYE&)MrvBT7&n8fcoQQavQlTh2T`<CPOv-fJ"
    b"l3&n@%2jlav?MI(Hk!r1HI<}q2SH0T!JC1cR$1!R6SoSWb;pbds?qgLaTU0k8(O0$pUJKfWqa9~Tl&wGyC_D&=}p)2=<~sa1Q)+V"
    b"EIsVmHt&3PcppLiykjc3A1`{UdaR|polK(=VvT!l_&MNhxk~ZCD8eOOjr9`2iS5=)6uV=M{Z?OJ(&h0H`U|idB_#iVthw_JA%w`p"
    b"3gGKK44pAg&RO@NTmel;=hno+JsuJc^bRtm7oEtypy=!D!*@#fi4}GOCV$?m=x&xcfiHWOM1i0m$Dz;4)x7rXZ10rXE4OPBD&ww1"
    b"&m<gyTz}zHDNMldP&~1PYkwSs1GrwBP#3DE@I}gJR<0OV1fp?d&;4XD|39ahYE*Y(m%nzn4yKXv`1d%olj;g2);C9`1<n~&>!k!L"
    b"*|VDZ!IiNrenekt!{?XNz0Y}u<A}G2A}7aLwIdva8R&tBKrk7gR70+57?sOHy6x7=z%gh<E?Odl>}w&tX0m@6Cu}QgIXPy_Oh*7n"
    b"d<Yun4)V+59VZzbZEYx6HEP$dgOX%hRj#&Kho717ah$!R1*~8&Qu5E#-_M|>6VWlCUYg1m2vkTZj6sI>0Ji@ep%hxEcn%7ojDy+?"
    b"lY46iNWDiG2o*sPHG6)u6XAKUM<}~_`~qS?Ig%torRRo|8EeEr_yVMpnHd()@?(k&>j^Z}@G}JdG2<@zLm9EyM>NitsUplDnu$=Q"
    b"o253o)Y{Ht5sHq|L8!e%V$pb6(`##u;l2DHpPz=$A61Ez#PC&<t6!fLTVs@~ovFlVh*phf1$W2j(AA19MAB3@cX@Sv0KXP1c-ijF"
    b"08C`#ZVL@^%fGTamM&y;<hr*g{`xXvg%xo(X-Gy!Tmu`H>uc8*`|Sk?kwjv)yYBV>a)3}Q1s^Xr9;)ph^k*d~*7q((wb|piq_xXD"
    b"NZam-Wd@Cb5m2C45D@-9!RVxtkvU)W6WB?vPa{QC1mQ_c{;eF)Ww1*Ds6a!8;Kc1t>TT=i+ONDX@<uDaz{ol&T90p%S8O@Pe8^8y"
    b"n#9fOCZ615sl-B55DvP`zZoXu+WSz-;`ul|?HWj?J3z`|iTopv2=kzqBUr+by&plXeza&z{TUeh_R%P;&9;{NEi8Eey4!M$k_0Gz"
    b"_eJg$IZB+WXz2ka7>iD+Wt8ao$mjE)3xx$!V_%el0dpwMsq!Rw|6nNtTj!&Pipq%$x^pI13*D!lqGAclexGB{h;g*%M3<|VXWnuV"
    b"uRyURNWwWVmP+8k=#!Szeib8LmM%TnQVhV!-<U*r&evR^84W1K-(FnYoRfgopwCmmM6;JoLV-&OZ&D3Wjx$bWBT9-gGR~wsatdA9"
    b"6RG|+Kfv9th*g<k^ZxO6U`&(lbdJ9{62Ol;I9q*bqmnhWbTxuLn+hhZjC`;4#7L9lY7+~a4GhbqOWg%8#55M*w<1#%<GGl`58*ly"
    b"QgH6Dm&c4*i;{)a08JDGS6wzlopG8^VtsUU+(C4~WK$fog7S^KtlIBs@ob{_1EWl)xTUzBM_Su4IgzA{o{%Kc3@5P8nCIEnkHY@{"
    b"3Wl<1Wat=d=+P4pYlqSM%>5W1Vgfe_`}<67m8TK0$dqu&$Iwc9Q=p-J<<b!MV%1m!yF3*$*!$sIc7{gJ`8EGtd*DVz{Na}KreqU3"
    b"1XkZDwLUx7$v|9!J}I=F!Y$NlbG1&nU=Xo}H7rTAFMin`xUUAuX!rC1!dPuYxoJf%0zu#CP=fl({ZcI8+aUg}@qujF3e|x9{Gy;P"
    b"kCW$87kqG*p#8Y@{V!D@v0(5sz;d;nV^`-W*8&$F95gTQ2|1#`XHxO-heLltL%lK6tGugtzG<E!hBNW;L&s&<_S(&vAKp@M=?J&n"
    b"#E-0?6`sQ1M6SIjC_zAtrd&p6wCaW9I8F66E5t#(2rT7cZL*!552aZVXJ=*9Ws7SaMG#&VOX*s?O>SJzfzZker`uya|HCEaT2x3h"
    b"kw@{`{JQ@(n^^q<t}j;DFtCa99Eyh(G~QxzwV@BTHco<^^8F)w%tvZxsXulcOHNZ>4b#`#2TA^c;O~xb67chLfgef@Y%zqj5(@QA"
    b"5mIz1<7J}+z_DM=rR@fTl<}H$>XEvEU?`A6Q-V-Yu;s0iyJ8jdvNo9^_}}8{p^6k*YKAyK%DFSeD0^;%q=Y0M?~q+{he$9C>q@j7"
    b"Sw}_H*3`b!VnH?D4t1h#E2qmzI_rFb13vrcelWjdH4LISd;$Lq<*-V!pa)c(vI77szN<7^B`vs&U(eD-EV|RBQs9G34cB~zUG_x#"
    b"CS?Xv;%G>@-ogL6X`s26fz1K~5SGkxfD~mr8m|kow!S$^g{VV4F+?uL-@#<=NZ*yaKQLl!+YpWZaGJx;#~)<Q16A&}Q0>2570#(d"
    b"JN&{2KZV8#Y(k-(0ugPmq#;V386dd83T|+mSP8BYuc$v~yKte*)t_G{m91c0wriE}o{Q7l0`&dlW}&0${U}WURTV(acg<O6y|ikI"
    b"-#x3>H+j^BTM0%s{g^MRd?du%B7FEhweh2?xsdW=NT^d8+-*x=iO$ebhun(KL?e##12h>9XNCZLY3Qk#)9e`67~El~WZB?TUsWfZ"
    b"H{EL5cqW&M(kJbn`{#i?=&scBn0$p!Ld?Va6UrICSOw!&8D(Aiu;Sg-lrlPoVomSjoKZO-M7!0c7%;;6WD9`{5yQ%-*wN-}MRK0H"
    b";IL&t_a|pwP!t>~eP(G1>N`D`oT#Q;Sy*HAFfG!U8`_c@b4wE~yrtacQYBtDmVXb$D*L=FKGdY%lw<Y1JHVCxdy)Pqbz;|!`<q9^"
    b">WtIVBuM|y1Ct8T&0x>p#O1{7Pdw3`0!`R;<%a!n5~q8I8D=r9WYga}p+-GNE8KA<;&7c53Z?Qx>qhMyYxf>4yl!lgWQjD`IbG|n"
    b"H!LtwQLHNOUmQcyMNuZE^JXEsu%!iHGtZTMnSO>Wx>et}3gKkQSW?x1!d(!@ep1eP6wX>&Mq$&?vmp#@y0t)Ap+<1#9Gr==`Sltv"
    b"-WnxiXag|2f)EeZo|2RIeNgt_sLWq!ll$jb$mp5x3ar-&mN;8lA=<NSY}GK_2s#pO?O79O_k8=zEvwVhM2ysjB%CDD697DIrb*B$"
    b"F+D}9Du%CPE)0%1anJqj313vIFBQHbi*c-`+hE2N&Kj+eQ5W_F1pJjzRu%oQye6-5Dt(}7O<LS{5gN?oX?fA3WgffOs8Y#a3xiP%"
    b"BVuXKlFgVvZ3V+tTBrm4qHeY31!iiQ#|~YYbs}5q!v3XrSpi;-DIN#0^sEBMS9rzCfmrjNc)t8LCJN|BLL-NOS3sMbAXWR&=ognc"
    b"o>QT_4Sm3;xwocA9CD{LQe92;33o(<JFR<xh8M)5U@s)1;kL}1HLECO{JO1R_U@39L$efX;ae=kgQxoiuW&l|#Q;dFP-q_`M|?0t"
    b"ai>57hYbAGg%?PstaOtFGbCDQAS>IUW#_lobmh@J1kJ=#`v-8m;EbR9a@b$&a1fMne0}Qk&zV4YFs2w<^iQp3pY|#W-XsCKpNLOf"
    b"UyLE%&WeQ^D=FE16^ET$wmp$k%xIGdrGVu}P<3by75j>Ugq$ScGUov4hxp2@3bBfvEJ7OEB&csA%<);|N#Z19>j?cEz9stHA%q9R"
    b"Q#cHH9Pn~pDA&X*NHXwz3G~d|>%5ugZQBMiqZ2*?c&#?Q-RCRPMKOB@%+yd<^*MLx_>6Z`gZw=D6#J2FWF=I6QNdIu?*@)`XPT}="
    b"E+>{``|tx<kV+(8U<h`ZRLp+lLc(l0B>gEx4GU@=H2F@to0_BUy_3aV7bT6da>L4-yI7!dU^-Bn{@`0&ht0+#+@Ssg*1Wk9<Rx^k"
    b"`uALpu8M7jYjwNfHUM|DPqISuv6j;C9}tpLye~Cd<BQpl=4><1&#wmcMiy=QZ|73#>B+)F=9nh{oYu2=uv{ltjX(;Dd{LK21$O)W"
    b"BDa=E0X>sRk0dC5I3hYBe;QA6{L%E;3$t!Pu<E&BcXV55%=I`C8KbN9Qsws0X{@bL#6>F?SJ!VZNu9$`lvIo+fwpXD?t826y}zu1"
    b"@O&=>gS+xWV58!29<1$61N!FK_!IhF>8wOM@HHc+c;~E8Rob6Bue;%~P?q?v=hhBLvAlEU%U8vfwn%0yVRX_F#+PpNgS{IO7IrW@"
    b"7P;zP=)pj5JjwL77|p*tCf3B7njkmsLlqG_)S02Fdt~#$aaQx-8CT5btspOF^idF-_GFOq`7~K}1M_EW4a>T72Sy6a2MHe9rZ!~K"
    b"Elt#>2yu-2E2OOM_wncD>|bfh_7{6pE+m)E>ul5-wzM&2V)KHi&lstuT&{DLO;p8W`UJGGo3Jl$_umS@#{u}$ZINdPLhGg0S$op<"
    b"qSSKw4ZuT5JV@YHk()}2Z7(cML+$7Pey8>(Y`G~oUPhKK5$<}1EO1T6Og&lmI_H~PaDys{Ae1a+7(Ak5%YvX2wZg3PnrbKX6Xxm~"
    b"x#qw!Z!Y!Xuz6crJ3Aq#QWntn*O1<h>2}N3thrT21wTpoE$#LZ%cDp=q<ObEkTQ5D8LB@3PxDOcyrazx9kfL1)qs2$36kwgVy=MC"
    b"uWNvRJ#YLm^EllF39k+{e!ht0KtbOVP&@X-96#tJ0^y&60cdBB*N~FhofPDEL?N*S*?DXYRqTNskg-I7E))V$N#>Mt0GvrxCfI6-"
    b"&w#U8q_`HQ)&k9tkW95HbNAvUO+}X_44Oe9F1D3cdvX`Eh|OdvB<=aabJ65>1@jLIq|bF(C670;TQ$RH>oc=-;udksO|H;&W7d<V"
    b"6u9T~m_$_GnKxn0j&U&0e`9jyjY|uEJ@X69)C?0gB?(~4lH{ZTw0jPob76JdAX8Cx^Yo6em6#~keEH=q*2LRRQBk+P>pjeF@>xFX"
    b"hty5PCb0GdmsL2l;Re<qLi>Ts+V^lu0#*xktOh`vIMH-x2@jpy(o7HHefxV|KaQ0?`nqIh&2tsesoWR%nVe8HdM_Tzw|siKMlI%@"
    b"Cf%I!iGv@V3bBB~AyKaWWiRxRTPj!s-l0@MExfkIq}$y_>XqQD9_`_p_lRr<PI27e_p-XM0AKf0-pc(|4V&^jN;`$m3_#d_WkvO@"
    b">j3Mk@EGn~U18I@wW6e1LZjc=Kv#k+RF2uuoL1lxaln2cV%w)`8U6S4HJw4>$evcs^w&k;_3G|Ut_nr5IJm4BfYSEq&;uNnLk)TI"
    b"S#~2rrqY(82MKk<1VLnD%67z$E?6>|4fj-S`jOTbI5C%k4wOA|E+|#EBaGcxL2t~qh7TLwtO1K}z{z3XkgoAFcWK;09ujkvRQ=C$"
    b"FrP^C%Cg!Z(YeTyfC#3?w^cm)cWLSlw6B{)2fJN50br-gCC9U@daM%y(8>qDWj##ENqQTq(ALX)?Qo>McGQ}+1DYC?Yn(4ssSTOH"
    b"^<PzizuCks5PFVjqq*$Uf7QM=>NCdclE1y|BZJ1Eu@a-%!;3giUIQZJVK7*EOfF>)1<i&rYTf+4H*9&~jN8XRt$^3|NF+jcs13F%"
    b"9c3G627*FWk>?b~au-r{5CnR?8^qsCIU`GSi^Kvslj?z#;u1(FjXo?qvxG(@$gU4}@%05J90KsbwXIsGy|#1!f8Qm1f4H5V)JG>e"
    b"CGx>w9Up^AnAU3C@`4i2zQgz9k%t|?Z)=<TThxb21W5@_&HgKbL-?KUu=siXQav3O`B$oL1Hv1nR)j`hRIdgwvZwKZc@Ye3)`q7K"
    b"?*~o^x|t$9o1YBrNIaKy2pC;+*2<hp*1Vnu;!Hjht0*;oY4a4B22}jd`*9y5d#MpGn8(ipz%8qy&!E6h2gl1aX(_>uxbhNtzLv>v"
    b"z6a4n=lLeZ17)n)<<5m}OuN?hs*6$ELb1&sc@GU@Od@-rZNME<3>-WRq~yb0%kr=g`&*-6ZKgig40KSwy`llSXd)};5CJo^Gx{3X"
    b"oe#W7^T8F%!_f(0gvwY~%Gzjq*isuWbfTXUxT9R{&v<79a)8pN6R7USYqHE{ZXV@8?d7Ej;z<J0fg7E(h8esWf19(%$D5UyEYZA7"
    b"__I2?$|xI<1reQ~aNm-x&2Gx4o=CvOb00JOaT|aP?!a;HNHG?H=m063vZ5%#kqp~ZrTn$lIkm4P1$rnBGQkTsIWzM$?V62|OR$NP"
    b"RV<PfjIrmi>M>VnoX+M`$^k!(Vv>+mHNQ$_Zoy<!j<GE6zFKMBc>P1jn5*$jE|O0}EID!dMqry9W*ne7GLlW(G_~|jE-5CsKV9BO"
    b"gk`I>izlj3D%qpyT(hNb`06CK;?(~hW=1L+xtTuQD>-+$$;L#`t=AuIsls6DQ{*t|wI99ZA!j|H1yopP3`4hCwQc^956ngVb8u;#"
    b"5+Us5kM`0R`r#9P?6IEK$Ed6ZfwG^LYTV80WDuHtBCrcAT}*-V(wnpeW1=sF>k%5PQ#;5LK+mzrbY#*30)fjhkl~bX-4PQ6&McUG"
    b"#f#y`s2Ttd*u0kr$vB2+mK?nuV#uSAntTsx)IXS*_K%6^d*l)9p3(0@kXaMdEs*If=Zb@86df>2>LchRX!jzc+p9LC8w(ik{s>6M"
    b"I$N<js{W3maoWYt?eU)LFu!T})2E)FL`k7I+ur}N7BD2R4L&5pwHm&G77q4t45EpEiB{qts7@Y3*N*I)Ng#MLKcII~n_OH1Rb3Gq"
    b"INqT=pk1Cs_J|N~Vh=_bSbm{Ll8}UbjI(G1k&k&@%-u)qPB$Yp%}lm~lJefxLo;`he>WDyj~h5!U);l7n%+ecT{%-HX>BEYYL*>d"
    b"bq9=i6_I#GMd@K*jgdCN{C0Wi183lZdG?h&1ag63I%mp=FKL}@z#y#6@sZh%s6JUcL2WHA)X}e1M-b6v1qg4C@AsW;5m_01T$fll"
    b">4zQACwY<ub^QBRnF|U2)mZQmun>^hp5Zz)p_ae>*Gr;&;4yNG@YMR>?P8$XU?QiDdD5p{1Kvs~f3pf+v(1+II66ReME5(14_=la"
    b"bRH<?l~L=AN#v{)Gg#g2WwgGthddXQns}xv_MH*?gi8MF3n<`aKE0ly05heMVhLH1l0;9>b6OQL1;tn2eFUDOkz>RvUzZkE@8+CT"
    b"km8O2Byp9PJL0OS8V$=?Jyy+>|8!4?Z09K?%merJZx>svtDCKB`;sydu`uNW+6UxPqNv*0xTj-h^M4sTKiVx|n!6(19BtF;uiCM*"
    b"%jY{OR{Z}sD&JX+uu~Q)>kBeMPRRw&a5(n(D-|?w`f-a(AMY0b!Gut?I5FN26(*+$TM*$bSzkUbdxTrE{nws{ak1Ll0=DIoOfx%w"
    b")}u|doxF8(1r;bkRVwcP?>x)#KHVY3m;y8s6_erpVN**Ew}pg96NV2c4q4g=*u>T*_niDS$($9FYMcfN72Y}JT!#L`jUs9;T_&^X"
    b"Y^%;)Z5&0@ZO-;!2Ch>=WB;c7rzLl3ZXCdv*(4W*$>1!eOPqm?zi?;$?v55$4P)kRNRt)joSWlX%?7Wk)(;nyIqQ3GMvZEZo+w*S"
    b"SeQOuoGL8W?PIh5i{VN*1GL~1vnQPn0XvI6QIR?D+T%n=ba+2dkCMj|(Oxry!N>Awu?JAT7-GRJYxrgSa|oB2HMn@clz{~^y=W0z"
    b"2<e~v1)TxtNP%n`8kB6VX|``rMvHatYmPG97^xK0Ox(m?4P$pWHhh4;tM$laz#;_Ly=sPzW%s?$4>V5dve6Qf{F3E8DG>-Dh+_R<"
    b"hE^7tu272*kGPT}KOn)Z(lNC9lc9;1jW<~R?e$Stse7iWB<naymawysWAw8%m_eWbH&CcL*3z@nRch3~$vMKOykr#`u#01(-fkXb"
    b"QByAf3)UP=Gr%3&Ax|U0$=r*)BU0T1Kg6khv%^wHGuN6<X;R@btJJpBA23W+bk-$7&|c;36h=u~n6DIJcD^v4lb~uDcgC1B&V4VU"
    b"CnEh>YdiSaa>gKyVa!E1O@_TevPgLWjLz)Gl&$}V{enT29ArGvP-KmqZd@)#Z*GJmpB1Uju1-;J4D*czm3R{&BTKwlU&)?L+ndox"
    b"R6E&4@K}|4i_-G1#HeUw!QALSz4z$`Cpk1z_fuJ2r9M9YQwH{CQ}rEVb@lF+CxcCXEPIE+dfd2wj9m)Zc~je$>yNudw0gd5Hhw-#"
    b"nRil^)MY|5dC}euX42tS%$x_^ecU+R)wJ^o4>Hvc*ro$a@_iwy&9EDpqNeZe#fOSxpNUfa@F;65L0u$oXi#|xyb~un0Dsc>R;S_o"
    b"k$e>C8f~gEXwD@K@LOFfWyH^_r_k3IIe^T}I3J<P{b`XA?lq*jMnCL~*-Q?FQ0GTa)*mnI0=2|#x^!<WtOJe&0KccJjooSI?)0lh"
    b"8stkRsW9na24IM!Cf{5`0_f&xMk)k&F0!b={<$&b0cVDw)dy}$8gopAw&D+siebbLe@F7g*?OXgaASPXT!ZU^CPUFvw?wK?b?44&"
    b"5YO;s(TWwb^>6wC%*c@i{ZQ)W&}vi#x-IDENmXwx4gALHy%d~q^X)vaw>508gAwzUYy()j_mS~Vnk{E!9oLbHK6v9#O>NghtxL7S"
    b"3FIS|-2rMpWvngzWA44E>7NzWYwlFb`I5j<h8&(7Ua%za;{^BO&5l+ocX_z4slBIHDB-cWcAit;ph@@^V(2f9r9GLlv-cSzGM>dr"
    b"3z3DgsBb}&<%lsp*U%<y`D`S<jz4Uhty;+p8A#!OY0kQ@pndKQl+{U-iQtq9YnEn>aVP_t4;(P>)XvcZFCN>$#aoM^n1rChdM|{d"
    b"f=j@4=?65(1Mo@Rt5}v^>dKJQUhk88{QH_?AyGAEk+BWv=yWiV7Vu4>QJw#n@4_A$)%qWkITOe(j&71?R$4NJgWwiYvH1e`pL2{4"
    b"BGi|E9En4YK)||g$-rVM;q~3+LgwPjrD?8UfG;F3ta5r^*pLLH3dCi+gEzC(lgi#ktKB+))ct@f#oT1#H~=V{=E0|5ibZr5W}7IF"
    b"yHc%<G8=+pmpe{ui09$-gDFHM*~0#3tPWX?)_s49h^u{gszTxe)7wOxhfa}Q8(4rioKd=NTIbU!`(u$^T(`HEwZ5^OkY8Lh;Y(pO"
    b"T-{tWGVv%urI%ae&0e;Ew2Ju$D{j$1K(|i~SykMw{s1c4wF$*oE$ijB_N1+RBWRPeU4X&tu>8WmM{ig~7g|0au3sJQFZ_&!5{m@+"
    b"35B%z#%>O~00MVRnUo%)7rX;#%#nn9pz2ozy^SWLGP<ISZoa4c7xVbv#bPMZGT~MLddoQXj&U;sP(5<=Msk3SLsp=z2^ffMOJ&tz"
    b"kVUq7k#gS2lr>n&8qY1^9EUjM!YLF(p)j^3j1$8)>|a+D`HwUPM&QL$=*EBhqA^L1?446;^b2JjN+cx9$)0%onu*@L!}S}_f+7!s"
    b"UjB`dkXrt75roM>acen&1}5o&XEQtSD@z+t({!dgbvGRH*ET;L8|gl0de6o`gXNPXJd0}t;k}njowBDlxmU2CaH4)R@3ua^2g3PG"
    b"S&S$#Z@IfA!9;;5&wm*JuMc&yWpJu33_sidRbvTr7Z2Kcd{vQ$M)=_xccf$s>@K|t0{Y3FSp;S5WH<}ak9&Gxl)TbCEj}_ekfV2)"
    b"2V__!((1@D$);xGY1T_bbqAVMCxrDR*AEV)$pCnzkPKn}=gTY7`tqs@)erWWQ}Gew;-K&&-*H=#KY6JckMv6L<j~N-(_9>9meeLO"
    b"k|B=*8d{(EN9zGnX|wH5tw42j7?h~fuO;~zr%c&XPPx$~hPwds&qCB;l*Mq2Z2`=~F?F%r0kR#j(b~Ig?Wk;r|5QYwP}x}v_GmU("
    b"W!rywE?iq#0k^r9!U2h3;oo;hC~(A<zS%{O9W~uWjd+}z19CdQR9++^5Y)I2o}Z-04+_i6V0M(Ij$lK;tR^a63i6RhUPFHFr<|d|"
    b"tfvS9dOg=Altz>6r#DoU6QNwxxSf~9;r|XjXoKeuGZ9nnbY;<?4J$!CJ<1=fR&7;U2<+LNYRQjU=+c;Dkgrmle^3BMe7>EzKD$37"
    b"Uw78?Ket<EdGEVSx{yhew&D_c4k|C<y{bUPt;A?pe}=9LWe1Kas@le^=a%yG^@noqCN%E!(vUd_SqNEPR5ZMLB@)=|M42tyI@=l!"
    b"*(-T@p=a*RE;T0s$|;-Y??1U{74H!H_=t&%E>b^(U(fqSWx$)_^VFhOx;1*&NO{a>Fxz_|jr3mp5cn~dd^0A-#YPV%#huS7w}>s#"
    b"P$*rL{_r72^o3WA;xd4jw3j*RD60~iq85oq*VT$mI$d%RZ)Bov<a(V+WOv2<`&i{pR03r3%3f30TB7709j`gzR?lr-UNS?viCFm%"
    b"rfEGkn3nbBfBV!kPcE^^SX+2y7<p&Al!j>fF^FL2sVW|J%b#ulaRx%uPA#>UQA#;CIhvOhEfXg9@2!*Oq`fi0cT6CDo_uzU2iqRF"
    b"S69&UgezC*L5AuYL8vd*86Hh}g{;MB5A=#)vZH_@HP6fX{s*Xd5bM!YB%20w8a_v`g`5Ch^t7Fz4w0}qg2Y-mgZ&_`1f#}EQ0=Kk"
    b"vH)0(0=-;eLfS=REYj17Ug{TSI7YYNL_FlF5xHTw23Gp>!fo}TMqlb}?-2CHTwMpf=9pPy_vWH!w1>i>o>m>cVpOuVAXwcDob(%_"
    b"E^iL8cN{AyNR7uGn=!r-ewmA|q&Ut=UcQE^FE@4xX%Wa%0}&?*0{dXn3@T*>oqvOd0ZQe_c(vhTZG=Yh=Bm@qOR%1aGH&fr24=ZS"
    b"MtL;IbC~HGrTjD?2ZG%Wuaq3h$>w_N3H5@}so|(?%^5XXjB2|@XKlMM{ylG=JrUF+(HZO*RHvd#j9m1?))Xm*-fP70jjGg=_E05X"
    b"-t0fU&;96^$!7fXt_waQ<dM{9QA84f#9c?$VJ55(0DS)CW?XEne)M{t>yAj|l9U*I8iaHB>}~RkEsIyJS~8sDQKx6(dq6A00(sw6"
    b"Ju8=>NZ;mf{3@xGfC)b`L8dl^h<<8r=M7JQfbCS<&aObsc2@H<FRF5n$KF6}-aJOJxPs*VFBldx)ZBtqYjXGeU3PIGNQ_K4NGGwh"
    b"HwHMs6h6^47twCtKWME?n}D}?(keDRrsFTQ>JXseAJ4{+fL^BEq*&DvDDcf*Ph&2MlT5>DFuOQ(Li^7bCDg8!tqRMUl9n4tGK5Q9"
    b"1pK@J!hc4E-i&#s#FG&8nX>_L%`+RtRBaV|=Phq!xM$+<jDs_3Sd9TE$uYEa>YfWsUbnLjG@IBNU4lmgs#sz+a%CD&*v)K2P0vok"
    b"PZ6s$J?r02YCv)%C}tn;rR7sM%zo+1rg5TQJ6>4I2vSyzA>inwlCbW&c7v(dmalndYNPH$<%Rb@<>PvJCbx<m1keRAmgYltWm<>7"
    b"FWfMOv{U+RnN6W2J-J=4jE}~_wiz}r&|M$awDOj}jn0gf?HJE?u^|W6wAag>DQ(7G`8iDs0OSL<@Y)QVO*41YB&&0Kt&#lhMiT#h"
    b"rY(bucgV2CuJaCXZxBMiUnJ-YBf#=CKk~Cp4ztG*r7bKzYEjn?gs;h?dn9U(-KUk;4vB{($X*Q=2Ar%gIgO94?9(~L{Od^omcIX;"
    b">+>_6ewJ^EmK*r{E#Swj1;{V(Q{WrrzMXv5cctZL{^S>tiA!n8lE8}=Om$oPYZ|)<P(q4IJn)3xhGGb1mJUuupuVgzfZhw2Nye;z"
    b"T;eJbcu)W$qvLU)E^^e3%@j_H0Oz}j1kPrPxf;Me8LA4OtR07_xM8pe5h5Wi#?Ue`QJ+A8G0#5n*aD!0$KGq;UFtMKg5S|DshHrw"
    b"(a@8z6X%rf5u4tX4_;W^4fG=kbQt(BJC5q9P==yR;)M4gP2{@a|322^E&|@h2vxaHQMbwJwkJHe6h(%lb)>XwOnT=k5WsnGYY!^;"
    b"`|K%{1tgW$lRGZ`b_1v}X~F@2lunC^<T8vaw?V~cI(^GaY_%<I%HhDonWXS0=ZayQBbdy>$!?N*sM;KJ|I#9T$eF2+yz?5^LI;=Q"
    b"?d$YqQ;LeiorqAiR8YFO>e76uOiGqzHf$y9Y<fK+&1o@4<)(i5O`#=nixYJRe`JG-nI1@<e<f1&V<}Bp4MWc&OWO}hr|=BFnO|)b"
    b"LBaMT(6N{q)5ZKdQJ@0QVH3%|Pok8(ie4Tx`_Nlub1JYXEkmpMh}^P-ScIC2D*oqi!O<trY2gNTwWf1SgXL}~+Ujzg@Rw&x92Kst"
    b"u!TTwIaCZ0;-lwsQTA+L&?=-XIDYKg?8(lrwlBKFVQiVF%CsQEtcPzW?w6mzd1``>YpT7?{2_wZ2)eh!VAwZM1@I4Hd5y-^Gu2pv"
    b"aj@4#7PvO^zjUhe5@bA)CiJhWo!PPHu3{=;b~BG(k5Tc-zb{cw$`;y}rURhB5XNugGI|6N=39_|Krc#Io9*qf^ilHC=`;B`qFu7i"
    b"HP>}vvu}f+DHnh?j!8qyFhK#xJ(!EM`2ApT;6?Ufn*o6dAog7N`#*;pNSJJBTeyaq0x5J<6wn(;&&5`h1ea2^NU?dZ6vSI%6R%d("
    b"n%jJ6Xci-eIM7jJJNDf&M%uy?F5SullJgKy_AsBSJj&c@Vr&sDtV(-xy2^@C<oR_E`3>Mtt0EWaSflfmEDgnhHc~y?1p$yyCVSn$"
    b"AJumZIb6GA0$N#iod1|r<(;j?2Ja{qRlEG=1`&D{7k9@#Vv+5KElm``XksLps$bHY`J`DUj09yq+95b0w8Kv4xtpPF_{K4;;YpTb"
    b"3bYfFZHW%ZL`>N|U!=z2obU!v??WdN^MM$ZL7<{0&8NoP_l}6q4S`I85EJ_kdS`$doF9$6JnF^B{v8+F;~+DUwk&0GE5&uPb}~%V"
    b"gK4hU=CE;eEEU0CPLflJ$2)NRZY|cwaen2TjSKDm@AI0jSck`qxl>yT6JsYrxs)Ut#}#ow^Jre4<GJB-uZm3?R|u4XRNEs31%Z%}"
    b"QBjSSenKDXqkm|P&K>6}Kn!dX+WV(D88VthkQVOZC|AyTJaYOex$`{M{*N~L?^*k1@SJ@vWof!wkSv<cZ<P$6{p>uls6*eQJnFaC"
    b"ffqyV3VW|w>&olhNW<p$ROJNMPjoAABlhnGWhg<&DS~ZOA$q!>I^$%ODMeA0=DF%oo;u*cx<xDmg6OPaF7fhYJp9lXX=^t^_Dh-U"
    b"%G;E*n@u3`WsEXSJ-rHG_CZODe<(+Wq<|0&Q>)n{nw_gr)xQv1J^SmQ+W(8$g;3)+>FQKJP}r~uxpd>UHVA1ZrkOf5HeIu$1J2w3"
    b"L0$)c4D^o3Df>0XJ+94pwfEeIU$cxi0lYZ61+yWex1kpzB%K{z!S$O+P5Goa^Vv+Wn2iP!R3qzil(iu+L60tHrO+^_GXED$K10gs"
    b"z09b&RR9^xg{`7;`CC)cUfn@)ZqUU{Bp<`2yw=kUUNXe%ektW==@4P{>3l;K7m&8W2_uo=L;C|tt}_yrqw-J9s3zPsUGuP-zS*P8"
    b"Ka~z`)KlzzF|aEDT<sn}Ij2D3ST5ThlNZ$wQvIR8>~I9xh(>mpK*udYZ$a7sDsrWm&-FWiUsQ&oa4Q;KEhiVsk2!!RjQ&r9Tn)o1"
    b"*~Qb?7JD$^%K<jvSbZ|u`s7wwwFD<4#%2N_2z-Knw}?n2JKo5XEPNfF!hl1|(ITcI^x^3-Y5nsXA{bhtuaWyp?QgsI`cL-T+?9Nr"
    b"7;+aUZ7Zh2DCitmZ9g#942DMntJ_OrhSWil3)%Z+ci!#=(bFT>!#@B*EzOU+VM!TkqLL>KH=?z!2?<e<Sq`@*gm)w_vtnrVxwvPB"
    b"aPAHo83TVpLRI}eWe$BFRLGxJ4mw}~VZ1x(Ms^avS#DHXV;^=JDef%BTX!4tk`m7jLpT64*%3!xAKdg$dR%}8S!WQ}e_;_8Vui>|"
    b"5AL^)|2^dOf6;ggTk}AtWQc6OO@E6CN*cl10!GP8HWJrpD4_UPiz_{k?*O-58D*F`MYHxG&rwr@AWuLzs<xxxqCAjShgS2E_nT<}"
    b"dE8kltYp%iLD?%4wY$$mV@&UhrDTE4GO32FWnP)f0pV1v{LXDIkyZ-<K2}YZB^=dagDnfGq@k@-58AKmAShaq(U4KPy-iHw!1G~+"
    b"GiW9DeMiNO5}b8CL?&Z!#QGbpgi?iyXLd3>`F|p=h$01&m$z<d)&b#q>LyQwz-0+v6j@;AKpGAP)7vR8WhWK6FEnJO&)h1+)O=f3"
    b"jtbJGLt`;5FJF@mPRSY8RM)s%72|9#fKr*5EckUHOWY{ORJx-Ym#vgb{{UG50cgEfb+4pog+TRr$FGqZ6Fhj-gseA@PDSRmIsbg)"
    b"=MXA;Td`m}5hNxQ@yDfZ2Ly5UwSS-;DJAPd^n?bY<~nyz-wCg;h^a2#1lwR^V+@mj|49C;Tr2kPWfCPq6cp3=#xQ7Rpe)B#+OMfC"
    b"?TtR${YjU=*>UYkhPlQ?b;U(|HfY~86VOY-x<b_av;@rcBa2f4RTz(!m?OCpI3qxu(bZ>I{a$iqZ;4e*5%%inBhj<y@p71kL1@lb"
    b"%GPTK!Lj>c4%Fm$#U#w)U<+V^_5eU?sz_m0bH~wOb|6aTPcu}n)TdJc!Heb0!8Vg-UFnFT<^by42J0l6c9ulKH!0=fZfOq#;uK+>"
    b"81l;Zc%yQikISknIO(=n$U(L&MKB|r)}ak0@60w(u|KX7I2T+n@`yM%)@Hi{D_s6G?6t()RDupg0SSV-o+2~*jxft$V+rQpy2Cc2"
    b"BAiex&_~G`C}8C?U2DN@F}lznAyW8v04ZLH^C@v-9|$%5jDu*1Jq_gk>&y6BSo!v`QXfvT_z7vkyyQJI(OJ{Y03fNNROa4kaX9h~"
    b"XhAv3VD99@WNnjGtEDf~cMB#h%*wHmj*XZ>+q3shxU(81<j7uB3iMkaH=xjw9pFg)Xy!iZ|7nNY8)v%x4&VcpPZP%)j@hmUiB_aL"
    b"%uKc%(?n$P9F%@sZ8H|{Pk9i1`9y#5vQln1U`SGcu67^VUuur^EI=*%Bs=%WfU7N&c|sMQw#}FCUk5zJxEja#Sdv(^HOreiuet#u"
    b"*VQTOn|ZCcuq8Y&y32EA({1|;c?zhotZ}re*FzyD1~_iS;ic-%Puh6UtR>l0sq#i^n6&r2=V&tbd|6SsmWv(oubfFpXHAA!$ZgHM"
    b"(0w9&xGMjC#3WE^jIt<f$}fi8sg9|ez;CP$7{Rdz*(ScfKsGhB`az8>)3n9-#}z{TkqUP6-0}>L8wizz_it>P`wku#tF0f=r7tL5"
    b"haN;YCwp$sybkSWtRW?!9DzV6wb0|C$X6z4Bd%mb_$q>Q=kjP0HM$B4IF35$s%b1jB?(+ex3oHMOAYLZTt#+D>i1A`_F+WKX?!$|"
    b"*Y7`eQ`rTVGc4~CUFEE!cqD<zAo$@!Dqu{{H3Z2PPb9ea4|GHSS==bJIv&Yx>B9ZH`7Z4k%&y~NBrO|5$FXDd$$mRHN%6-aB_=|F"
    b"g&Zc4Z$$hz=g3H%elu*j9KxPpt&G{AfsMI^gQu4I`~L=mjN>@BF&?5tJs@NznEvMxM?P9~+c7Qmws@u^X~F~}U8<%~@WL|JNOd%@"
    b"ok3XJaiwX;ZH3vxzVuE(7KnKI`x}1DI5OhirQ6=_ta-pAUdjNZH+Rz924Jz2({EXHt9++Z%W12EKvAzyT8GH1E_x}DXl|w=zj#Ui"
    b"7q4D}FDWc<h_((~wDy(QhjWmoG;ogkOVQ4u%xO@AA9fTyW-T{$0F(9&q}8NFHjz)2dGHZ5h5){8xzZw9(31_N;2V=lz{4i&5RX%P"
    b"TO#k4=CPC1F%z}WD?-V==8F8?8Yy_Bbn4`Y{Qu!&m_mcwj)})g0IYz-KWAAJNwHc?bE-BSp0*-XCdSp8OtWh`?SRs<V(FS!07u7v"
    b"_-wSc7VF<_8%K2M`z6ZvJ!J@6u)5hL-P8|c*R}OWzBH8!P)WV#XqvNICd+nw<Ec*B3R;EIr_Y;i9)qaFfBN~wa9Ro=8Z-h{_S$>c"
    b"b@mZ9?lP!M{&b>^1IVmfiFt>tZHSA1W)jdjjB*xTWxzTdblTKiJzc+4zlcwrP_xB2ow02rI#Qu0Qd+{lG;HFS*Rza6FH^&?O7<g@"
    b"9OzH;C!BndYPC}nOYxy&S2>`DwRM2-q!ZiAY4Gp3{^m=a2_^1>J?TO&5P%LnpHlsleM;PXhMV$_3XE_pDL3SI2!N@cD;p8IC^Z7n"
    b"J2xQNjE%^nO&vcxj@<?36Z$p78sd}%gzag$R(8eQ66*#15(UsPa{vu#ks;!qZ$2_GL}*OZMRSa}?h!-fC-5K>hmo*)bH)oqL>i$a"
    b"H@Cq{`rb|xR6ef_W60-~GFrxtX`IN>S>Cod?X69^O}tLlM)RK_Dg$gqa1jRx?3`tp!(3cSj!Wf6o<@bfy5adoE>qcw;(m>3CgrTV"
    b"Wor=_NG;C_zx7%!rlXllt*%6^FbyxVL^OkS`6d3>;7WS=`tmUdKXikMoBI+GUu$sa0XO{>%q8c*+{nL-WlbcOTY8{tr#JT<xb*ml"
    b"ZLApL(e}wH9gwtE?#ixW`}1wykWxbI9(*2>1=Ef?P+I%xT~kV5nUbHDjh5%ym?ghjx-Ld)wn`r90NTQ3fQd7`&IW{tU6SaBYqJyt"
    b"Aku5%EX2Cyfn@%h4+N(~gis{T*=Mlxc|L#*$^GYQ^d`>s(=k>P26D2ffIUQ43Z2z(ln8MXq~GkX@SV3KlL40R46#F}vn~5g*xL~}"
    b"71oedeN;AWAtwD@FdLeghZbF`go@ejAn7k`hIz1f8Gp24barC=2gImg&T9+E0Y+?u#^F1Oi%%=yS&)KoI-{6&OnXHxIv3=8&Jh=j"
    b"9jW;v*XzrDD5DBK?{?ye5G!;f{z$@jLA-#H9m0pzDOe@eth-LbTG(npOWUE79_rL^Tpy&;fINV;xKiUyoS?7@x>y{v@f7vR0OA3`"
    b"M-H*xT0aX<%iZz{I1r27e58>>k`8?Z8T?^7S=Bdc)?%^N8k@P7Hw~r_0RU0QoQBV`irAsxR`dHzfG8S3rU%`PIfD^r({^A1pKv6*"
    b"xo_SD{%q5=`!f>XXz2`mFM%?Rt0=MqhNW4-Qk40fFk*dK{_(;{kt4s8JMHlw=p|Tu8s%4e{iv9Iy|CwD=tR;+fCbu+M(I)K{{x#@"
    b";DWU)fKr)lH_SdfA~f2zU-5{d#wul3bc#xJab%49i73Y_AG)nT-1QVT4K9dK)A8ODKWBlK+5K1?;5TE5TtY|%B;v5b;24laKysfy"
    b"pHUcX<e#SL1^m;t=fNn(YrsmU4z)pTBr)b~TuuNHX(S(=nFfA_=d47ezki2ddq9(8e%jo7Lw)=|@SHuEo>ku%Ioy6TVwnb^8&DdI"
    b"lHqUN@i0{^*@ZnJ0Z0331`Lk4i*3%a&Ow+r)VdMSh<;QzQSem8s0l@Kx-<?N%dH+@W^5AftA3Xs@*@t`RcI5|ULJiG707n4?zcf&"
    b"VHPO;TV@smL--z1I%ot7#;j$8=b+QEc=Mm;VIwG5Kj`cTl|Z^vo_iLQzRHESV*3@0;kJS^GJZEtigtf?n;wLvd--N*U^j1h<-$|S"
    b"6lV$pLjXoH;#qijkdbInDRmqn0l#SF(uQNTEz19JJlqY{WLd5Fsr!Y}z$Q!9k7mj637Go@3EG$lPz>qQ51LZjz_~axK^9ciazSfx"
    b"iMB2S-&0ddCIF^pCXhrc@~uS-3d`s5c2Zh061cpT9ikcV&IFKN3JA{K5g`)UOfXLe0grjdrm}A^2`2O<6mYQUD)#8l+#4jrUj{IW"
    b"huqZ5*EdB2hhMr(heRLL(fkn-fZRge@qNF}Fawx<@FlQDRe}Wb*QeIhSAsnnnQzlh?q3%$B3KMT1JCS80FKe0cePU3r>b%Ua@w+e"
    b"1<KQ1+#&Qq=K_iQsf8gAhYq=|8*iruFplfQ1<)*pE8PayLgK5iYu5uWx@=xuG$G2N@0##TeE&81m<!#^5#~-Mu@2{$`G(k0%$dn6"
    b"44L$+Z<bK>abaZ4oMSKprz6lcjAew#JiX;7SRJ%ZWODBnVG4?!3uRaTe~9Ktv7rj?&a;4+p&RJ#a|fB4&xflt?lKCx%(x!a!PuxX"
    b"zPPK4>ohF6aY4S-gI7h%&stHp$Dr`g_GszE*wv)n+Wm^I6$J^i<+RxF>2hlO610`MHi@uJ#8aL3<_U-YC}{|*+TvyP6=Mu3fEW<!"
    b"06aQ?XoPULZr3$GtBOp+FHbO70oT}eJeJDAMyH~!qjajuoSM&QIA_iu01z#DHG+|?ac$x1FB&%0m46WH>ypxzgOqJ?SIxfZ5#@9;"
    b"M51loLy%pHJ!BvXFy-ZO7o!MaN0ek%A{h#>AcQ=&YzL1%HCF;w|K<Ir?|+}i=0zEHK}LWcSe(4=;$J702HO$lOmou68InYNzA0jg"
    b"6l;?r3j~Se(Xw_vz7F1!ieTAX=lf4l5*y&Fr5?fT`_qI!L05$^2lR)^DLY1Q+tnyxmE#nf{dtA~$@Hu+Es0LXH=#0D&r{~(zj{F5"
    b"el4#t%lYdO4(XL5TNMWHA?r!j{$Q1sUhM7>@o9kuZz!6^D=7#joFB8UR4sTh9qj?NU9Tu(Chfh=rZeu7Yl|q4>>!9T6q1YK)Zxb8"
    b"*;(K)CC9RA!wtg^G<IpPg@+xwjZoKe@E!8fD3U|C-&m-DO!X4XuB2V2vq%<oz;)zq2gxs!l+FD|qZaY;>8E-F!F<4?yC~K_2c{pP"
    b"AzoB%3#0P4CFG}uU7_ZOSr!THkHNg$6)`e3)*tjkXrlP*y=g~_rES|Kfq3<v{0~xKGp_mwp$S=`F~Q{qV_FDQM4?>Fdvd{P*hlHe"
    b"9UT<I#2FcbMndOf^_5mg&Oe*-TM_U8UrAOSDxW!qP4kMNB<1ph5|)a@0`~i#JLKV%da{Ep<^{Ec$Q3!V8El}ICZyATi9zyEd9t}8"
    b"DYwGJ@QZ9^t19^X#OP=;S}efM95cF(4v1A)SDaMDYwkV>KZ>0#-O2^(P5xtHT(Ug%@xaaaiZ-n~{?O~cb%D}NNc*Jc^$83Jqk>Yl"
    b"^Tl3O-qV?p@9Wspt^E=R`X0@m8fvG%PUl{NrQsi?pNwkA9fG1>DleDm3OJl((QTbma-Bz7;SU|SDQ28G(Rv{c_GmYo<baa9Mfz~2"
    b"aOP}*KoV3w5`H5g2mj;j$NJKP<XC%jn}FJ);HVR0h=eLktm}^jfcc#z>%*{?%E+v;ZbJSCWh_)A_3C@W25FgM=M%P7tU2-))^^{#"
    b"qG%F}+73&kkwf;8FEjrC0;JOPAb^N|#|+ZlqFdj!{pUnkIMdDVdw6dyB|`K<pCPqw!!{SUc{g018lE#t^EFqTWD-+0YhOTTM~uZS"
    b"(=RqTMl>mI__r_Sf|Z!0!3RLu(vh3M!&iT@5v-?Tu{VLfJSjkQtscwSkyHWQUyaw9*_`IMM4l$;2fpY!oiPtIZVjY%9UKc!*vJ#+"
    b"ppU>A-hOI2I4BHYd{;)@^Q!2Qe7--@`|nH&pJqGrmCSE|su4~G|J-g!ZbARM)@C8JZhotwaZOchtQpUHu&fBZ#Nemg{9AaKm1-jj"
    b"qu9|qkkLtBh9;0OLWL)TXhnKfK;lKEKQcEf?p&t~#3i-ncj?AXPsWC^5^W=i=Y#HqVg6J~t7%a(GrlMcCojCoO8gnIF%@CA^dNb("
    b"T1K@8!BL0;^A~SLUB3Uj6IwU;5_$th+!f*eh>A$s<6yOz)b8s+;Vq@bkC%}<!(i{Tdyu-ciA0eHUu21(F6Nu3o!bmhU5c`DNlAwL"
    b"Mf|?GJM}`ijM-@U`>W?xcRJlI)RVLa**)3z*CrYjt{L}k-oCV2#dN*o-c-HB5-xh<wA{8!Lc(Xs4&Z7ZgQJ^Pb<<D4K5Z(1o9@OT"
    b"!N2YDZXu{JH82y5DtsKy+;Nh{{q5Q}npPgpG}+U++>N_2=rzAxEs(i^yS6K~XsodDH4FGdi`uklqnBMOl{B^{^6?r`s-1gCheRe>"
    b"30>-~7QJO@_y882FILIDOox0fbj2QAm5SwWAuQB5H4ca$P$%0ox!towf%-b+Uep)=lA}?x!*T`T7@JP)mI+Wt@vGT3&^P>hB&;%2"
    b"zog})Ugjx9j1i^%0usVfsD6~Ta8$kQ;sm&AsC=&Nht09;fDWuX&vQ_WEWVMkv+UphyFVSP#tEoiGDUE4%&f<<uTEOyUu8?RcxxM5"
    b"KK#Yo=|Hqevpe}v619L(mfuM4=xqUypoBg!fiUwAUA7QI^PL!8WcGfVO%&jc{^jA9Xy#MNLrXi+A0EvHcLLXXw!AI}BDu>@u5n{f"
    b"A7-vtY|07VUs=qIINx_sfIz-AvkpQJi&fB~Rrurul{P-=z)kQHns!$#@f_XBPRqdiV(EU0V55yn>k|MFVRjL(AV69|oceX)bbaoj"
    b"Mfryh16>8}!i@rlL054~gMA3Hp!1r!>7%9LWKope6Yg}|cn8<85@nq!9<wUED4KBI^yMMhWZ@Mpbb(@TY;WdbCMa31p)KVD-Ap<q"
    b"9VshWCWRXZR5nNNWTVl$;oJCgJ;WnZcq92jj3E6zTi4CH2L}>KH+<KE5W>5Q<~NXcW|OP<iPK+~>@k|2DuK+wG4)8$?zsDTAUA6{"
    b"j{jhV;@xxl?H?iYp&&jkpn&gY_hhD@+p<E0PYVxlbU~!dJOhTOc;XKTY_3EIgw@n&wz1q7sXN^YzEm1Bzu8`91o@iqmTQUJ%QvF?"
    b"=Hi`+Vmw;A06J3}vw`(kCgmsSrmp{Smkzt4NJZ;O%o$+9%{H0%XOzJ)9F*=?9Um6xL=Gs`8WgLPFxLq*(S?D_Svo~mIGFg0yP;E{"
    b"O=ppJ&>Hdw%J^?uJ=0pS_6;UzI-#@|J!nphXCFR^%vWtx%jHuoB)eW;w1>SF(pXaa2J8wSjIb#gY7_ZwNw2w#(x}x2y42#VWjC#N"
    b"xf8=x%g3dyR)UYI&iI2tLg*#pjjnv-n}yRExr@Rqp@!LI_aGp#=3T?RQpAwT{NFYkKOq$^Dp_sh*4@;iDmbO}f9Xw-#`;~bcTxz$"
    b"?+QeKwcSCGV2v_$CX!E`tqZJ_G7Y*|(=G<6lqcE!a-}b3{n5*_W?U*aM9P48CTu?KRC~b82?0j=cd$fmAAcR0<Y$ukN;vBfCWbbr"
    b"s~|k$6kWnA7$8y#+S`Fn9>k>Tg9%5=ts}$rRFzK<njn-Iz<qhClav)Q!1=4FD5Fb2nTT#PmR7KJ))#268zx76{jYwRenAeR+Jrtp"
    b"h=+-sR=`Aclr0Qm-UUb6(Yl3A)D?EJ7c-7EJ$@cwt}qa?`VX)Ar{t}_GL4@Y8&o&*=eu<pIv<Z$K??7I7ct+zuPtPXeR5LC1Yb;~"
    b"&n>w(btc>k_IPYJ2-fRZ<-pSCAA;bQf_T8y4Y?l#7og@^HJxQ!9OSQT(l?C_N{e1SNRB%?L~S6z=6?2r@+$FP^v9zh^FQbDK^A9l"
    b"&D>-xC?c4D`7X@Lx(Z?K+%m+gyrBj-Qa*>Ks19AFe)AN$pM9%UEi|Jch4Q(FR2M`BrW{2wWo8+!hUdD5^v#GNyhBDa>2F+i8&p+Q"
    b"b_xa_!8dT3C)@hfxgvvrAGfIrpnoZ3V-50G_NoN<6(0(O$f(Y)tb%O8S@JpWRec@(NBva%9C}0{Cy}fzCb%_SfbmsG2n-NsI0n!L"
    b"x>Qs#j*N|H`%V5SZ|N}J0U4r4jxzLkqK`WZ3^GS!@NycxhX<ZNAYHs4A5;ilO8<jq!XbJ{KSA=|*KXZDtgNnMu_+iy_pK)*8=->d"
    b"DyY!41aNFsn#|gLkt>`D=#qVxKR~!>>!1e7CYHtWC&aL4yoeFt(LgH=vVaayMP{kG@EW%8WhbjZmhL%dX*b>A4;Jpb_s=F|xXkRR"
    b"HOwoK@Yn3vGAmOHFjmX}9YL0Wq0C^5A})j#y50VMctB&;1y;GB$*8(uy>QZ#ay~ocvL#TKiprIay-Ow2$$kbIu=oAX%=NV{S1qQW"
    b"Oxpdy`N@+ak?8)gu5Jg(o@OY#?nM7TO%^5&;xCk*nVkIgtk1z9q>Dgad!k3VKy*>!Ag5>jY=qy1pFegvkJZ7+%g8Qoa~~-5ei6!B"
    b"z0%?o_x!rAvXc*Jo7RPcg;DpVC&9Rtxu>UMUspBv#37r+IQFKqfZWyK_@(G+BHr390v*8d2=9dGtz(W<3QbrYDjL*N=2i2CO=wzL"
    b"R1gXYQp9VA!D)<vGrIx@P0ZVyl*rA<{Je&Ik^)uh0qv*J2UpO*mv)<FCbLb6hXcFM8+F0xgyu2&ra`=T(|ELup=if}AxIS)`O$7t"
    b"<3^8?{b^Lf<HEt{vQQ92rWD&LTFOE5A30&#d9$;5WjQNo%8CmQo2rX)Fa0A$M5JA*3XC9PPJ2u><5Tc9M{`T>7h%f#JZe3^c%0Ki"
    b"D!+bQ*6w8m=lo=dSL)2q-IfE$OULkX3gwF0ftE)bqG%ZY-tjCc-O2~`N|cE1cKjkIO*1AS4431V$}jl~UafG3X)YkqO_XmAawHtO"
    b"ozy3Y)$UQ$|M4}XuXZ;#+-O_TG70bjg57rFe}-4*FTWq>tFvtp4<#+DK&a5V@-F6$Y-oJqgf?XfH0Dc-Up@b>$iqw?DZY7X+!r=5"
    b"+B2i2V+4>=lL3z7lj6pR(N6}+qhN5ft*~c1t-p8OhWJl)G^Z1I2;btAsk5mFV^QB7V_|NoDqwFO^+ARf!KavEyMR`)rdz{h4Hw=Y"
    b"0}Y0;@4k%}efllGRxALd+b_*$xu1}LvrJ<5b}O$Zuw4{e`7-mO`SqO&VwEz)gBS_NobqDp$`kWuKY(~SUy`lX6Jb=KL=fAo$WN@T"
    b"3Lic*s`@9&Tw)RafA;m#xqsH)#X+&niYd&P>TVwu=N>yY`6+)tSy3dTn?{o`#6oSq!b*$v^BSu}vj1JEJ0_i_#mIEXVTEbWMbK#y"
    b"^siWp3&T6pJ_Ge(D~HwFCpLsRPLNL>;S|htG0`2qiIaJL13;Dw{7+%B2SNKodt(O>+vfL42mE=6dJSWry{AN-{^tfgty(&s^&Xb6"
    b"TU$x~8ge_QbeI8gFc6Iri8hUIJ0mo2&LsV(bd+h$!KC_0Cy)a~k%)RnnYwHTPPbXs6A-hUG3Op0=zY`!X77P>j>cj!#SnuQD!DyV"
    b"ez4$qr2D~Z*PDZzRyxqJymTiT#5{h+3BbYDH8g$$8LSt*-N^HKh4q!!ZC*)~o1Suz;r_C%M$W-(yS^?1qh;CDYC1anAzSPxqFOH#"
    b"sW(B3D@S?Z3}>9~KAy?cfi!<28@K3_iA{zIT#t)@GsQe`kYk1&7=s3tH&YKx4iwWG*CgVd#n3VVL`zM*$=@H&KA=v;pGK)&qvJ-t"
    b"h|ax!NCI~c=O9^(p@r1xR-+ArVSPDyDiZpW*s8}C>kIAdO64yd>jdQQD@25r-TyhlxshB)MPcu<HtAfmnz<1iydDkkQvDu{5bM1U"
    b"c#I*_QNhilK`C6)Rb%Y<2QOhlC=j7(G*IaF?m6l$pOc}kGG-7778XN+kBkM~juyg0%F`B#2@CkCi^qxAxDN<xKo^dOpcXXceu`09"
    b"H+@&Q!<%lwEhS#D{pFnshx2TIqFh!Vs!!wSq{)rVPhEjExfu3>#lZk$CPPYykRs6gZK%T_O#6KEA!bMZsK&M}9<l;djNg8Iv2@F-"
    b"S>dehfy(a09GcN%M4#Y?P&C$YqbZC7fUXXNRY;|CRr5!s>IL#|w^5jwgL_hEqYtON8ww!KfA_JYgxrv-uDQ*nug$&Xm#MGYbQ^(O"
    b"g64*|bBhIglKuoUezMW~Vz%)%LKajY5a>?v=Im=5I{?#iO@K~Z;y=lC&23AC*WYBFW!*A$W&x`hUs2zAWM=e`Y10pay&T*Uo#arG"
    b"7IfW3FxJq-aFI{T-bJ@Ejj7nW)JWT_N!2M=%vnWq%l0eGP|HQ@>+D=2!QMUisz<%nEDf*@%4A^<RwoM!G`CK_UMz(795ScEbi5z`"
    b")gW7NVuRg2a@MACNr^E=bUIWIMY5u*Fb|IKF0F9JcU>FK>_?3?;?jvSuwfgG`;AU>5!$F})%is>vlFEaw*NKhkmjnkikzrvwf92n"
    b"(4F#hZseIVS9~5rU;`2phF=|g*+O6DHOKv@^XWDDrIeKV&J)%}P&Wz}aIr!pp5$3vzUiI-6WV#ZK`l=S=N2Kbsj_8j);Nz-$~a&o"
    b"2Nuy~hBESXY?kVOyPN~*QsDdNaeuf<zO-PQd$808yRlH>Yw+MX9ZXb1iol>4N)Z(oM2GFg%wb9-^+X4wFr~uCBcG4D#5YLUh|W$F"
    b"^TBpN0-p>bkW=ZyS9MXS88a>c2^BZh8T*~8Vd4R`vDslWb(d2|{}=XEE8AjRk`T*-t?mjrFpAC<wIN~@A|2yYi>Do?Lx}ERjIx+T"
    b"?)kS59I&8>RqL|Nf~FH8WI;eT+P2F&_rxr|yCr8v&yqGwnJ7dF+cosneyETtw8l8hWHR>O)DuqqRyohp9U~P_f?npr&CpI%np?bn"
    b"kh+B3!&G`zI7v038)hjzvv{8TqJ$u#v>O@=e2BS62EvuhTo?J8vi+j1sR`5@eG$yvcqCA~><vrt0PSa3NUDF;Na9yaxxLcU4YgKa"
    b"-5r#Q^d(s!t8U$+4f5G3a+3j|oO<-MS`v5TXT^7hlCh{g?MuiX4c{;tj8V`|d<OY9CmxrM%O1$LUy!)FGms9w9;L^h>b|S>U?sBJ"
    b"@grgn;1=cR3H+t%yYY;cdxG^-*@b=#rU8|ZDY4ki8`%Ct@-1f8R)+Qr>L5zXd^yL*GoxWVy1=mn0MhCjD6>o=$*_1gLSOcNKsPej"
    b"*mxV<L)>pG6u)+dUGs*yrCW|$xL?_W+XcW*enp5V57BQr{B(g-{YH!<QgHLzlPj>Ktbe*I_9w6=j2_9Ix^ZEhq&b^=jMe#xI;Ta("
    b"^OP8ug;pxIOOaV_R9UJX<BZ~6l5kx`Ak`>i5)a}<<q$B&yiturN(#k1v0z~G^@>UDW}SJr>gWZ9TP&Qa$lG+6QL-Lx+#^##JpPYv"
    b"s_9H31L0NQ!zuBYN&LIQ;ZL&=T1XlW<h!~KNs3Q|_0w3qP`gp1jVzv{gK<JocnL2YU*^R0u8(}HKfOPj1!urP;r9{~*JZE75jUwc"
    b"^_-OQJ)YAoaK!p?hq8mBFl;%lC4&z&*|<MfnrNX!%%*QcObPkhpv)YuVjEKzi<rF+asCNWIcd1d{Rr|Op#sZpRrj1#O-nKS0G;JT"
    b"RRUnsc*@|$Ik6FUDB8^zKSq~Q{eEq8Z{S=@uyc12#~fU?{9+lmRMyxziK!G*0eMUT9A8627to~~WP7cN^GW#;ikaP?>{Ky2fbj8x"
    b"%k#2Y2*poIfxaGIQzk=o=-OSzfz&@`4b&8|!4W#;ocuX6{O#*J>lK<2@?Oa2&S{5L`9vOcjN+_LkCa@NY}A?yj0Y|ha~N7sGsEgs"
    b"9LkuA(Ok!IY-VJwz?p*?6qM?~R2JVr)A0r|UIcsO_kdlIwep`d6#S2?LfBTXJc|d1>9HGA)`7Da%iLU~@xd5kK>n{lnIl{(r_0W1"
    b"WpCIr`9}CmH%Ur_z9JM7>UW}6&5ZvAk4_AmK!$6y0Le151-sAX3l5rZ`M_PUNp5FGdn=X*{dLtbJ?6d3YjUU@LX>Px>7r}5`$2tz"
    b"C?t?`*=abS2rI;jh@wBA3F%E;-DEDj)dik=Q%!`K4H9BZUL1j=H#_Yu2fgl@=hdeBS`A@?y^xrGYNP9~ml>l^>t`W9(^4zTzb>jQ"
    b"b1bY1`tZziu1@Hp3eKW~MAw;UaxDbYE1^@3Rd{Pul~yRBzuH)$xu90H0RPrlIML<^OL)iq|1klqZ>;`@G#9>#IxWzRj;&*$6WOi6"
    b"ILgILH>Sp0^KJvNA!VhM5?*~zAGtt>Lo90~HNovG8op`Uf}B-w?}B;~g#-rx)(gJ|=zVYA@h$cqam6_SJ(BVM47I8XcWO+Ma(UpK"
    b"{D7AtUX2EsUiV)>JdW;I)ym`1+@Y3zbSfw*`s0d)oA*H>B7d%+)HiM}_r&VaZNt%~l$}VdshCA90Vow|KZ}K$r+t{kJk4p`vMi}S"
    b"w;Yl;5rO{<>9r3)F)Ia1mac@B+U^vhjZpF+JbXFFW@w1Y;L4J>c_fGn4NSW(0Ufiz;4Hm#114sayRPzc@R`Xi|GIXM$JKsAXO0XC"
    b"mFsG$3PYNVnqOg-h~_IPr9oBe*Ig1D6E@)IB4>yghQ<VdG72P+IKOhVnk7hM`->fOSzk?Wc5!*1zwjpwOl0=0!>yE6lqsz~RY>l$"
    b"83po#<0Fg7H4jvM=#Yo<RTM&JhR!Ky<mqxuTu$SQ;%Al?S$q2@qDR?7X~5q!xs5t7hj5;>`S@XU;5}K7F)dk$q>Et<9=>|_^^4Dq"
    b"NaS{?Z_4{3fAtbpFhamrl#qe%5`-3mD{v!(0wg~6H!mT<Js2CLj1HL=VrS+56iHo$bK9o&1?((!yr$lGds&<^LQJXJCsh=QU-Tu;"
    b"PRd$i3s=$oxUf@Ad>~Gu2`oBy@wjDknNQM-XLvs*N}y*Jm{0Q7_LT^35{lfoNzBCJFy~|8%IfTa$e4Sj%}~>PD{`Ydih%+DMXROu"
    b")E4{~DBId!`PQ4-vp8imA}Es}-+=Y4gvo3z8%;m2nUQfa^-67=E1>LMt!g(-VN92D^K^WWvW&J|sFRXXQKTb&t8;~wNOu!w^YXTV"
    b"1+m5$^cPW>Up^QVVGaV?H0VRVpG<M;`?!kkA7CUkSLfR36T*(h?ABGz<V(-usR(>*-=LhaR?FV(#;ja`969y%fhsgQkWM{!emPn="
    b"R7oxk2jZFwf+Z(b{>n{Os1O|g0|xSLj9c?~I2rC-J!k&lPRX`?y|iI6LnzFJCt(XrLT0HR*|)TH{P>dXjd3?ZQgVmj2)h=wejAi6"
    b"U&zeZPx2CXJHx0O)N4^u<j!rkCAu(nyaL?`-|ZWp03%+)MazLM2{ngU;t3t%;J=JQHs7E)pClpD7u296MPlOSV?SFNXMGf7{F|-~"
    b"U{s*BtnI)sykU=PJ`VAw1{_(COhDA(lvwGAv<bkVAU=BDNvjJ}$eQJ(#a1%)^Nx?8@rN(P^Qf6iPPXIdK8IjuI(bvW<XbQcOYA~L"
    b"6lyyi(*vVk5@lc}qy`fTGe|e>eW6d#Ag}HDIzHe|{UrDPl6y%I8&*;^8*-9G@R7-utZ>G^gEF&NY{C*;UziTS2>|Lb3pobWIodQ!"
    b"US-ZDUEO^=B2!`IJ#oa2FpA_n-o6Lsr1D%&AB}uOX~m39Zq$Pbj+7qda<TjHn@pV(VXPT(8n_9YT}dt8cdkk}8R;)JcMvk1x^M0J"
    b"FRG~QL|aDyH5k#NOSuuSDDFn{8nIN<BV~ucYRw0pICuK$tBit)`R9cM8lKWDi>c^so$db4`plmMW8MbyFUDkkpDe!xhIkpk;$<E8"
    b"{lWQIdk0H48zHiY=wQno9_4A}OK;7zIse_`M1ehq=R~#`MtBe9ECS&6Ggq5;4ld#E%l;Z$h0bd!q*OK<PCshiC`{xxu@@RhC=+*_"
    b"*g7H5{0u`+x6l#c-RTpuEkjNbTI@9*zy0A1Qc`)B+&21(vvQiD{j9x{x{Uk3R6PZO;eLR53+*dLsprvnjAdB#JUs#;M#3kjQ0$EV"
    b"+mJmvAd^~NL|Y?!EmP-?%!4MvX;)QvM==xM#}1Thpcn-<VylYKO96wE<_>VsMXmySix&%z*PH64kd~ipzBb^4l`_M-)-Fgif1Fyq"
    b"&`bCo2-R1!W5)ETf}?kJ&QRZofVd)IX-T+O2%yeav7$4p(0|EB;Rg`dWWVj5X~6dbtjtAIBf4U5g3(nQ#`{Fya<}o)nG{Y5#zaT}"
    b"o*B6FP`kUhte&_&W}Y{+m_x^2+oF3B*#r-^PNaaJKdtP3sP|A-5f{!wolcf$Ph88KV6$DnV)_?d^K0*uP19i(Z2Sz_?J4Lb<Edd}"
    b"*TTp?xpCq(f2Y1~wWrGbYCSoNY2E5Sy7Xna_B<&#rP^Xc)?8tkr~3sb&2|^vUkMS<yp7|))KY|VRb6t-#cUCiR>`w5G77E~D|>3k"
    b"WTXyfD)C^G%}uS9vny1p!dPaVE%+4}s%+++K76D?-osq6u!xk8Os<GhCBfplGsy~_5e|v{l4ws61ft_H49xP8wW`UgW&$?Gsgj<-"
    b"8)D#2BpJ%)lBJjvR4diT{ycPXdEbVbdr@-nI~v~0w7Vyg*lW%SBTR4cH$m^4s;ciUpmZF;DLm)cDf;Es1_G#QR-FavHbzo680jGe"
    b"FJp#uiA}}7Z~cMv6JdoL-Z+r2Fgj7!HeX2cphPNq-8kdS?_#RN;&&SmvAU|cE;#)7Z!9FJ$b&79U%v1+?%o9HN<F(P-13mmc3v|o"
    b"W`RhG*@eb0`Ycbr*6WXfR#Y##VU^xnD4Yv}l_}vbfyg4~-~vzPO9u}$Ar&3WQVv4c#yf0^$qbQl1mf)CyKA@pbu9qYf13~b&I$3d"
    b"yb&}~o8oaS&Ir+n$Yy8g^(-jEXldW{$4DfdabSKHA1#RC1Ew=5ZjE&l^Fl33Ft&1+q<Maa)>Kf{evAHzP#!e6$u4{%decS29bEip"
    b"vpba5+x~v3QS!GS^Uz9zGMb^(an7Yv-d1Xtc97z}7B^N}d^Piq1oHBeN*y1qhXdy6WF=QO^)#u2s+YEoQHDM>y`0;{eeoShuS)1?"
    b"%%y=k<5}j$Kj6LRObl4zFxTCHB}!V`)R<Uv@pI|s^C(;4wWQ<NXWNEq^0QX8HZvTn3Z7Uqi<@4@;O%?+$a5S@qqCx&Xh`b24dVU|"
    b"9ksuQB^Ppppeq;2lLd&~q59+!=ZibcBD^s-Jii$=A8i~(X)@SD;r-jBgAgsxEZSPoZ8HQVcG=>`$Bt@r0sy+Qz!rUSLiS&6E_=E2"
    b"QHV9VuYA#$>yi)N^&GdTP`!MW&!1@)g%Jg87MUQJqUF~ruaJ+1HJldmf*~~SAJOldT+zgSM52=bQQ{$VB0zOADALAkKr}OaS@Cjm"
    b"z5SAi%oq2C)bT8k6M(?;CGeFMU&=&q3!V9Hd9qBCpidu<A8BYuIMe=U*<WPMj`2EgzVbbS9fl)|<|W$WB<~Dia6zB^V*~SP+2M_Q"
    b"iVm)%XxpW1t?!apKXxc(X0R~hjdat_0<xmd9StXys@8W!)O_W%F!Hr#s24S~uqe@}ifN)@2=(yAzfo4Y=kv0Or>l{dMhEaa8Q*HB"
    b"pwod<!A{2Y-v50R{ZTvv_b01J{T-3fXo3z+NQm|Sx7k3$H8?ph+Nc-~KRRvygi6BYT7zf+sMZT+*3dp277LzVnC?!#?tq5jpTCbP"
    b"yj1{5LqA6zxdCSnoHs|#ir;48-}@6B-1oFObpQ=yDZRp5D7IDM2~znPAoSJsx#-&K^JP+S68xi;*QQ-^^m`RdSLgUqO$<+!4}K27"
    b"0YJWEKcBoomEdlWX2v8XxI0lnz+yvXu|%<uQSs;=Jp{+B?$*OtXL0blN&Pw5Uc&SvIJyZ!_|d>53If+-IKP8&`a4{?4g;%t_$wZ`"
    b"SwmD}9@fB_bI>S0p`7<_5^PENXk(V_hi<X(F%Hd>b_dvBW3i(C;O}w8s5QOys1%(sZ+rk7Bq&_o0UGU)wH{D$YBA?DH9DDMF-B(C"
    b"_j@k)-IHEB68o;)k}P%$U2YYpH7QEBp-?~%Vc!+OzKAP1Uq5GD@Hv#VaYrAU>v2RQn0zLRbmuc=b5lyvSL#lQ`l0K!bZXuJi7JQ>"
    b"Hu4s=fhO~?%XWu70UB{tz;L?7;w~P(*#;%rI71yZ-3}FF9!bmfSP%`9XEBHMjml`R9kBI93ZB4ckC8DUfBxt)DKesC2R1MroFTx="
    b"d*}2ZAcay0R;Z`_*4~Pr5+25Mf?#PDaCu*GHJ2Hd-!eL_96aZ=gl$Y9KDD$+EjO;Ve{h?7EYGNF*9L4<vsuf8AE#2mmJH7-tP#)P"
    b"g*E|rR9TH3-ydd<9XhEGZ^RCrk(#p-=u-J~Sy-?lT7nzX1Ga+fiZ9?$t{gh%<vHIj>lXwLff^=;_iEnjN8cXcKi9ccA=`63LL7;l"
    b"Gw4H>AY1aEV*RG_U^R|Hvxn|A#;wibp>dE~^Ed6sGE+NX-t2csPMvvhVowFdv^W4NeMk)ygnU-XT?`^=-x*ej89E|5!?@mTO|TaN"
    b"D@^j;U*%$zo8MdNV)`&VbR<$9>Jh-+x|2%sI1Z>fl*}|1Raxm?_5Ki-_VV6>V*t24n~mZy`)iCpVW?i+<pY@Ktbp2cg&4{u*w;kb"
    b"<h{3Dl$nlq+UJ|}-%WV(0^&a|lvX_EW$Z5ez3fM<0l0-QW`^Z~<hn(HOtnKI9IAzh^&mIc)f}rInmUl;{rKxvHc0a_BRdSGGX$2y"
    b"W<8f`1v5wIZT(0A8jy10X~epJh}TjfzCJ8$fQ$yYI|CblFr76ZC_tUIK)+odoB3?#G$xMK0|-lK9d734&@ydM(d6ssnyYl-ktJSe"
    b"`LarApQ=KD-UBO40N~w<jfx7Xn-JZ<*+z(7^abYN+`gY%8xU8mTP6LBaV;x`Nxc%qm8)lhcr+ENhp!nR_EntD^xiv)JUDw)J%nqb"
    b"6+<$6EXFm$IHEQ0?lEtkKj*Ylgn~R_YBseGCzhq3PYiCIEtaFi+LBvz0`|C?v5XJ9ID|F=WH(L2%Obz}KJ*DQg}OLa7u=+Hu}^;s"
    b"u(P$QwQS4NJn->_BWqFvwj|l`L-X|~r6_(Y>c$H5MVS}nfYV0mj_Xa875{Pacc^H*MF5Knudj?cG($P4G<j>~E#vjkp&a>5@~(u+"
    b"-1Lm3cy)fS-hpzLqp8HGfKlJuC+)jCIMRo54ss1Vz<}NoGX>($F5wzdW_r2-dp-8Mq>7L(%DiqV&&S}#F<U9Vl){6t2^Dpe9)JbS"
    b"f=3K}W`lP>$twpj<19y3Mp7KQ-(b6k83%><X^7KTjlcid&#ZtZBF`U~B1|VXJ3QZLIAJ@6fV9@m?ni}gi#fq{kBxY_PL*-Vt8-lT"
    b"f-y*=iFhhPqMEo3jMk;xDITd{lLa(G9*HX^VqLrx-9|Lm`YwtqPgWYy&V@pF0s>l9E5o=Av?hq4Ex}d4l33RT@}{B0qIAs;cV%-S"
    b"tjI|}``c8g6>&hxzfoEaSY0>{2g#Rp$B9I`S%>Ofsj?ltc~+20kRnKG74hR6eC)fr|Cl?E@I~ogrlY<rx&NiEm>o-Os;w`cj~PA-"
    b"Ek%TnjckImDZC|(h?z7Jb<;`g-)n)Ve5+C9DaPj(>f9aXMC+jePj^@QyG!@&K=TwdA|0;v7I5}u@Dxbj?TnRF65N4>=tLY0MNKCe"
    b"rUK;hw9aD2tsdwCW<&I_Wv2X*Fd;69yMlHK3}Oktem*MH{rMu9!-Q}{i3TIJ<AOf9)7bm_p7~QyxGJpw(Bt*C7g8FFJ}xUDVa@aN"
    b"b|CV$AlNR|5cfsbkd#vF+Ah4RIPI<9Z|soP*~9$WBg~@&n*Sh7pxhaSeb&1nCCHGyVL9!6AJ?ue>#x*NxU9iNEFMWbxwGm4*BaW!"
    b"vXx^7RkKg7>R+?RwES_0yjzEkASkhp#}+8SvjO9hLnW4%_LDmgu!+dEJQkS0X~uaovG#ujt~65lBB}_JAZy--XJr-3+Bhv%yc%4v"
    b"8D0g3;j;vQz)cWD9X7z5^HXkpB?3ZyJ+2NYw7?zPg2f}v7Me#;$&X*f!bNy+JBWbLZ24VRuoF4h&Tskhr7d~BxZG7h-YJ_TwM8~g"
    b"!`0OhzZUD-Y5~om&)7s*>WJ4t0rX^GycjJnb|BU#w}K}NARiUZiDh)OR(b>oq!f#`{pq~GU}22O(&61mkXRDHe**Rpv0Gem98-d("
    b"nMr&~2q^9s$P?Wty9K0Nf9y8K?#sOX0>7<wen^pw80=dj)MSI-v=EVbIOYF`=&YH6W0-Q@<KjP)FEEX6O5$=d!?U^IZ>16QWiJ#J"
    b"1Gp866Fxy<n47yLI{8U(EXUbf$kZ?|gEEyQA7Cqyspg_GG}WwcsJIE^TjIa<1r0bPzJul*ain<C<mod%)Mfg$$SVgqN;HKTe1P7Q"
    b"X442v_SL|J1|1!4wf9Jjy{E~`AX35drd&(Bk88CVVLI5_cP!cSf%DqBByUW5Kn~ac7n>2^MyBi*W5Nw_9vnrq?R%wmQfE$4IBZ;n"
    b"sw>Rn6az!G{GV%bFQy}afYr?cI;o~y4jt;MAZkk0#xNfneWBLvtT}a%{X+jvy|=IyDxV)wx;at<fs>=zK)1lFyAdz%zj~!F{L~sw"
    b"i4=4M3|dX-xZ296!OxwgNb(GJ_7@!(rF@$jm`33*%`Zjn_-ovu@SZc5by%F}ZwILdFEB)Q0ky{N(<D?x!7eO?X<l6lKme4kKsyzb"
    b"d8Il6dha2UzQ(%`P=SJPB(Os4RD2#@y?byeOW2B_>f2QFe2w{b>{WUj1>rr^vgg=nTwLt~5QFNTQ9XZCxW9)T)<zG|?Gd3DGp$AM"
    b"!`Vy#$(dTCL4>>Mj~jcRfG{O>Yz~}#^M=vdO46bt7Utr+ssY{4tX^`pcH3?7rb;O+uM5La&0me)Aq<U=!$L{k2Vxz_5qzLMcz=c&"
    b"0dCLZ8TteQkcgV6=_qu_@}ac$G~T>$uwWFVAZw8NI*e3f3LN1lZHeb#^OmZ)+LS~?V$?l#%xjfZNW%1Tn+s6B+d$7t`frJ2F$`ep"
    b"$Y1(C)wOZg1s-onN%d=T6!?@^dQ6qqN}>khetq|*aXz85LAQ{|hnwbP93&)5C((B<l-lt2%9szU!_V{$poLcP<)ovc0oo{+)dtlU"
    b"#Q8W7W_M*IjHKXHNybr(cdmd-Zwy($KKZ?OCRoA{g-*S?lzwAL*?6E6B#QD?+Z8D2X%*cKA8$@DHA5h+XOJ7*AY(cl-}zF2MyO^8"
    b"s!mphGTHh6J+gQb3G6L2c8U2=Ir-<EtF3^jn&;R~dbJ~9tXRdDL(TCwCl>NT>PlcEScU=*t+XKudsU{Qu~4x6N_AmhT*Wqs`%E`Q"
    b"=xQ6byboO5W*1d`?|jfIF41p@X+$%;$ITikQmMQVW?fM{>~*j(K!Pf;3C6EcK-!SGV0JWa_ZXYr1?P8%YPpwXEJgfheUp_JbbWWM"
    b"CTc(kK%Hug-H)<7-HB3yM{1Wdm(0L{siFu5VnhHjdmB^(hiAHN8+tY&MlICeOESB*tqNot4(%TkRFkN8Lq}Ra_}we`caywM*Fx8P"
    b"RUoAU$Z#oEp|7tA;NCw4&0mAbp6H9!`veCG8&LG}7uPSQUF`=o3c5zr(XnXkpg>w2mNOlpUsrFmX0)NxRvM&uo5PfErLerN-704i"
    b"N$J$MJR`|5w^Hw=`F>}7c&LDFPBP|XjW|>aDT*yl&M(#J>g1)+d;5#3u$1dHDbucrhB*lP_}^rtv6}vwUtu#SW<gb6hnmSjoc~=2"
    b"Ftz;Lg8TXn;_pY6e^SUXUv|7ede;NZn)ao5bM^!<4(CBgx7{>@cE+Tq0%U9~eKjoxFQx0H$y%G5r6vqzQg-;q8&y)kF;`i@7ti}s"
    b"C5nQ#Lbv7GgYuFFL2&-{_ro^a3Xe+}Tvhn_5M|V*MJK^A5|D;DSA%x$E${Up@fL6QD)1|{X<!J8DAwNMV=VM(LD!Dy`1uM9(@gpK"
    b"0-ygKl}nE~w#FATl*_)lQ>B{7Gl|>*9Ue8&K(bzSb#Ce}7<{+-;5L)NMEvLBHCm%faFQ=Bw4>CJEz<8bhQ-z3`gp77Zl}noB4u;n"
    b"8Ob5i+rxJ?%5`lS0B!KoR-y2<bL8her6jf~5lsq^ov;t4&z=d;0FSa#D5NEw)k6QB&7muizQ*f_$;!NKJL^_unDs~5Yl_c`90TER"
    b"hvT*_IzGqFi<i%T2Pof+qABH855k|9L9POhe*m@SAqr08K};dyfLvU-Ql)i*kQ}#{j$RdoLNG5fBx7xp5<9{V`>XuJa+yZOz1HP#"
    b"=|skEInr288*WlD0QX3Jq5XIu)(YfOqN&_JyO(VAWI>ZOtBV5s*0nuzZnWbO-*&ZmkMf7A{g=M5r#b(pY6g@cb{W{rB?ppR=z?zr"
    b"vTCQiT;E}8<N-zX;Cf2e>s~R*$C-QSHnu3A+!*=qRoyTI8iJK67uQ+3n1wrkJ|&V^C=_^341;<nGO{&pIKp3gZ;4s|5&h9FZ`nP)"
    b"t4E<{wGariKkfl0Xu<m8cYlesL2R3y;iBXjSjPyFTxIv^vwsJMKEeV&7eUh@3^%Fd04DGpLFCPNYS@&`K~9tko!yVwTK{w&8aodU"
    b"7Wy9+NCukIUTFzTfyWoZ6}tN%;YC&Z>2C1Gfcds;W1D{p^dGl%SVA2FYwYyixI%}`sz9QsIo2*i$)~T-(o?BIL_xJ`-X2?DEB)%y"
    b"$HQ^6*91W2`->U$f-$FlTiKR|v#jq!8N7;kZaTFtW#mUP+Cr*kOf@uwAK27+G@KK&=DmMB59E!sXK~=8l(Kr8sylQ`dG}*=9nHI{"
    b"Se)jjM@hH!%Q@trV4wR8n2FZJhLQ+yr~8&El&9HkGyd49z)Jvk6Q%QO51~P%{pd-I?Cniz_hsnDPnDlzGg1_i=DsA*McmRAw15Ki"
    b"!eE7|)sTq7qgSyw$Me7tS+c>`f<$S$@#!Vsv-1=hAa`IUp8o~X`;^n%LxyZVA-Sd4RDD#OzaCyGS&t!%Ej#=GcyhB0j-3YVss7fX"
    b"4lT!;cf2oC^9{IC7qU{HQpHe5jvP1fCffP-GN6YCSgXO|i~r$0G06`LKpuDeXI$#yN?Z~m=kLXo*&ze~m?xhDJiV)_yhrg7uqCbV"
    b"bkRu6f%wHxhFRuLQD>J7v;v|%nZ;u-cJCu~xI8x`>b$8X&<{M33G>l-h)n42eLA!tQ?CV6B@X6x5geu;A)E9J%CD*Xk*_aHfE=c1"
    b"huz^Q$JS)Z)8*U~s(boszP%rpX-PEO0t-l<;y0+9?d~h6j!JZ!gm$5}f?}ZXQz@LQz*mJ1cQ+xFb2Q#vKmHr8efEEg%+MaH^~<CH"
    b"aF@bZ3e|(8<n%*#s5k`dGZE*k8`k@bis5eNJ!yJ6i5qQXh_u$9!pO^X1zEv`fg)Wmj~zrm!;fY<FNZ~=4@!nq9b*pH4mr4;o^he*"
    b"e`s4!!Or|V5t9ARF2)aRv8Ftf0J@$oU}MlSxs4yNr_7rY;tPMba=pA`V0e}~{j*#nzCJAfTe!HXWFYiE-7`~i*4HMD(Z37%i+ddR"
    b"Hd=>P``4ku<s5H^LsIO!EaPm^+58lC5D=vg3Fs?LS~xKOtUin4QgyiEX$KSfqGU&?+$~N(Q4B14u%Jpl$ud<!H1(vV6!0^r{E$p~"
    b"SB*ZbtE13iCVoLnn3d{edc4Q<*vg(?VK>idap70STj^YrDzu6vcyv9hhley7fdMMf7{POG^N<P>-<Z0gaitTl3nL*FYg0)f$$tfa"
    b"CT}RTc-)}2*Ldb!I&X=6Lw&Uw4pBm|d@v*;3`6a3tZA175?c_ogo`gH7R@=a51BFy6YxXhPVsep3O$uV|8#4XMiJ4p<}{Fk1Pyx)"
    b"%n5VMUyRt}$zct4`s|FWr^;S+A7&E&E@s4>ycgICR~Ze2L?>2|g59OenWnWFZ%bjeQl$RNh&BJC3UZiK8?KOjThL})8_iU`Zm-!&"
    b"bKCesRHQfmo_Tf8@xb+KTDj9k!hK~dxBBZ#^YgG3eSU&{RxE(4i2|&W0#S(N^*41W6JwI`PjTiwLSLm;+#Q~rvdNHF|D>lm*l*Y<"
    b"HUM;u7u}4N0LW=0eCrcgd^kY2ZU@a>&{G#KU#ti5QFr-3*#av1?wE!1klBsIIP(JIiKBRF+u$4493898lmBem&HP<Xu39=36J`TQ"
    b"k)uqUYdMM4-l2Ew$Sks_Mqy0RT4p(lxUeZ3ysoM#oTdsBb~UR>@fF4bUAr49O^DY?FattfO*4_|p7fL;E&kRX6yBy@q1S6_8q?!?"
    b"rgt1zJmFnT#22+^Vc$euxFlbIwfWSq;&~l^o&_#0;+Pz}FMh~K<xIlGw}Sw2rrB}u+Tj^E;BpatI3142^B@Bfw5H%uCrvrR_+?XW"
    b"`4q^}-4XZB7?}C(TNR1M$1hAP7^iTRs!lByJFlIz<sM6X(uwm*wk~|9z*X^PteNi79(7h~=u^P4l8}O}3h8xS<Ia>QS2~Wg3(pjh"
    b"d&;U(j^mi<5~qy+J&7r`&XJPIWi;Kc$2Hs+UJ`w!f}F_l>+IVZc#&#uxLG26ZE_Ig?Aprkj$0}WSx}iXY+WJ$Yce&L6e?pVg93E0"
    b"|3XMC>#d(`#-H7(_zRAoSov-VsgXXF^Vr{M+Bh~_)Z)QQbrL+%cL7pMeo)5A-mog+#)7+rY)`)e=>oh>P#M%WPn{$pnd|IxUjo-_"
    b"MFc*wAXT}oQ?<IKsgE*y<PaR9bZF`~mR>EVom!`(v)U$_+9oXKmQ;iBbey+6U=Y1hApAOLVmqw6^lS$juw_I?7W70v(O>NN(4G^D"
    b"lX<$dCo)$!iVoSE&ir5Y|48MMK=)p1N)lb|#Qnh<;>r@EMgn)ATCC$i$rG$FVNI*|?v@NFQI15*c(*n{*?a1CwR7}d7h-{Ig^z*9"
    b"gZkD@2VuFymP1~H`B>=2Gv~HtJx&oh!86Cr9t_D>tN1-Z$hHCAe;&{4H7W3Da*@UheuT{v8!siJ{jkofbyo!VZ8r?XcF5c@*Be-j"
    b"x6Vv3IPN}xPW8|_&8X5kKXNIY{}$?YhKfU8o|oo3=aoHhltj>{1y+XvFa*&US<O{GoIPR#<2&*T#Ud25_ExMJnL{N>=laT_C4Zl{"
    b"^|zX_NodLn(vm*y!Zzrb`82q|>9!n+3^D+t$lkrw?v-`>Ls$5}xD^DI4&|8|xan1#xhNSx2M%0modQd^P)hZ6G4N>Ftg4L<*7>rQ"
    b"tMOvH(`wqA->r*)IvzJ|O&{i>sD%tB=}jP$ig)+gO?!vIQ=q!a!F-Vyyy9IP>_d(ocYrDbd+f502RhS?StE8Ge%7;ZyKQqlIy>@1"
    b"GVrCXAE`w$F0%br%B_Ii)O|Rw`oc&xu9<rvN6@K$@!0=g8e>QyJs-`)ZKwt^jXYF#uy43Un}Z?hO4@Kkigt@Ks;5&wFWm>)u91BM"
    b"l$y@FiN6-ZnsU)Joc8{*O}xV#Zx|GpO*uG5@E{&~B39;5e^oPasHx`bI&#4veLr2g>_U8=<c_b>waA6%`bGJ@*{=<dmpnU5;lADf"
    b"nEP*2lL?un-X{Tuz^vtlj<70s4K-+L=(twtXc)410P9}!l6`*)+vn7inVBmQ7;=c2S1K#C;eZ|u(jJG{2x4<~Ey}pLg*nDy<<hjy"
    b"b>qS9RNmHUQm<d8F?stYa*YWC>~FxPFDOoQ>?LB!M<lvq<?-jOwhcCgMv)7Pqt=IoLj^P+7Xa1Go?~BJL%0xwB{PVje>t^8d5c!z"
    b"P+Qd|E<D1s^I#6s22zR{@|?nNf4WCvzIQ>wn+kon*>H!8g7uCJPLC|3sm`g{vq}f(gY)snObS@Aw7R9T2#_<%Q+pJmrOCpydp%S1"
    b"%j3lFynorPn+BKwR>=rPF5(54BCQylPhAn}iet@)wt)uiYQu-EzX9z3XF?!@8503H-;WD2ED(0Podch1Fd4iii?2e;3kf5(3LLAi"
    b"@A4v$d~$Ma=DFSTQyKmcW~8=jI!uy|-q4Uv1;Bf_6-kcByBdxd!}s_)8>+P=iF>T~4>NA?hWh$$`Y9kCU_8DD-Db}ILmocODoF;M"
    b"LL&?lH@ByxjI5^^8Ft9$fnd)iu*Sb{6*mLro%!F?=TSUBN7Rrwa<xlI-dc``u?RgC<923GiWajqZUwL`<)W%)&fL>dR^;G`k{Ewb"
    b"aVE3n13-+#K?M+SO#jc!T0I>^**|>pIE8qNV-_=rc>e@IuDsR~nP~4&NxgL~E$7OdzzJs$Ha^{&m4!>Lq&5sUS7&N$9@RGudDtu*"
    b"9qjALn;^Ad>l6=!Jq-Ubi%&b<^#6rP@a+;Ab%vD5OLPi88mMP?_JF(Qqqi7*0nOaE^?pQ(_L0o@>U(pTxtKecUvSrK@Qo_MQA<T)"
    b"sct;ES<v~+Plf)0G!3niJRyq&^VeVpunkV*wLbdoCPo*EJ$y?BKF4~K4q2_?EFUYuR>Vcjo>v<avk8Td1kkDIK6(ovP%xiLOdL{1"
    b"V}CVi5GSy%r&n8MXZF}TJzRCs<@@Ult7bSN{&UGB)u|ze#j_FJQDv6LQYw!gYOsl`ag&0<ln4-y*!ipLu8ZDofL%d7@`wrsq84BA"
    b"!TPgW{M~F}t|cODoyE?}@nZmO9@YyJ=`O9K8$tn#dcFF^J_kM%1d}XPf=*lNMUOt67UKw8H~Ym=3T&X{Opt#D%=CT~j)cAVsyV>("
    b"OR#jjsBCZ})4#}r?=FMsRGiyPr+wiOI_71-0=<8udV;x2m`S#eKueN>0JI3x2PLkQK69JlYn(Tc#rCtxj{V9#b753lLZApEL}vu0"
    b"NuBgdPX{fqSPyde4FlbE!ESR*G4G#NYKaxcRAYZ2_AC{ERJ;lPN0&DnBl4^tGG2n|I%mi~&TvP+3CP>p@IzAOnYq1A^P|?UO#T$L"
    b"Famofb;?z?-!yJQ<3z!)VpA6x+*Qq(XyI~%X4lh_yV=jXSkf3$H!(V*f1Dq@{8ByRM(8aqEhfIcpO@2CE(xRV&Yv>(4?H2hKG4>0"
    b"(8-r;^XN-mn&$pvt8R%1%3WE#SzY<Zq|{hAw|0+R4E<kMwwGVJo0iZBPns_{n9@B_4U*Ivocy38EbL-RthgnS;pzj3;DQurX8==S"
    b"2i(Wky|-)<>;-2~CUZPo13Rc8nh8{e+mf8?d>xrmI-GI+oXP0Ps6nQ&fQLB4JBT$`l#ZTP&P6OEMtXT=33{Bo*lenZXZx;HgWOL&"
    b"{fNpvhtUy!ve3k%(zz@arUfKuuB0KNKF0}6Gu>19q7&eoH!XKgZwW(-kEA94721Dbqvr2k6i~dJyiBwr$SMwH*Y8E7z~5_ec=cQt"
    b"zj=@R8C~P9YkWa?Y+O|((~y87ZO3CoZ_R|BGf~HFS<6!&hw#!(puKgbvRbAFUEx2hQ^2<-ba(h76^l19GXS%5Zpnv32)w&p?NqCx"
    b"0B`5WabI-bS>m$>fPU*~B8EFa+mARsW=-nD(0Mf&y|1jXazaiqA4j$&2hxehxug5G`s?|{fg-&oSJhey+LXs{v_6};SOZO`R6e%3"
    b"R8|3+2YF-1%&#?-@HK7sh)ri;`>XsZOH@Q5jT7`5v<#g5s8Egj!W++_2v_rg2Hm))5fExa7`37254XG!c{JK3Jr3R_EWB5a5JwCm"
    b"bogW~B>PHXium!n#_zID0#92&9??$8TO}DIoA<*QfZweX`>W55{J&L<pej^vC9GHEZF3B1zR|Ax3}}hTvynA>Xe=lrbcW&uSB(2o"
    b"ixHj-lIbvY1klB&j=$TBGnk|F#RP_O3z#&C@7CYV?xhai3QkNOKu%Vf2v**&Mhl<hO@z<=kMdT#@EuhMdB44c&S@id+lKXFu>OO#"
    b"M0JX=><-(o9P@Iwme=dpJAArlqWhhKf^&T_uk1;@w(aR*2bPQop?445X6^O`q%b*@U+HPH1VS4vf@u6pq@bIBI0O7BNn|Th`7)u~"
    b"r!wpvWHHfN^oV_Y6$*wu$hT7hvl_`^<sFBq)>W?r_DdMeE~sjUZlo5KKVY^roVonS6P#ShIgR3^^MyH@VH_(Rbm7yfc5tNRp%I`p"
    b"K0tJO0zo|n9*3ybf-^)S;_TA_u~pQd7Uuk(#q@&!iZJ%RLC^T0;+J0`b7lmG6tErT!InW)9!L7;-7IN5=wC0eh`23XT}Ed?ydqxD"
    b"#{_kIdWOUaY{+lZv8iXp(o~`DEF_pc6Bsl7^;r#MO;mLmdL{8b7{wx=oR2h-Jd|*1AHhLGu&HR2U?6L+#Opjoq5%XI(#(QK{mh7_"
    b"Oxn#Za(du1#=c=8EUb=(``mKZz27xawz&?nOO7m$U4j`%UQoJ`4y-K#*&?T;r<|4l=8gD~@Ni$psc_IG#$ZFQ!vE3adXl@*0sYpU"
    b"mUHJv$&+<pn6~;wK*6M>l7oja3r_iYdqw_eIDB)g`j}oJpqEpM?@S^a=l*5xFe`T*sCWEcKhYLAHJQUC8k}4}<=&t8;vTdyH~{fB"
    b"o9>nO<$qUX)wy>_E}I|Eq-)oESiBjzZ$SzD6-E2hc<o*N8`a&d2_EH8Vj2<(^{Ln{vk3ut-jg+(DnexzaNK729>TkR&cHz^`I1zO"
    b"2@2I~6<&O$JUoT+Ho}STwpfW?U}5|pb;j{8zc^%XlKp+o!0B7mqD~*Ke({1lBpFm$_R+3ca9+(1A8?Emv{C8m-5?mql#hH~7*`r#"
    b"94j4f++BT%k_!%gUzA2vT!-h&4_IQ5G7rk+h7a}uDp(Clj$DDeVQj;)p+Sp38%uI@*`%@rIqcXuYnA|w2B=7O%M%3vrlm!!&#>7r"
    b">v@l}^Q!}lC7RI)5b10|k8#TeUlM^-B1zy{H5Ap)lKiE>o=ZBb#N;B50})<!jQaV*`mv9KC0|gOa&8+II%#}`ZOvR|NjS(`CmT|m"
    b"PU@df-rbXgEsrnnRyQcL#ns$ST|a7QC9*_rqw`kFPYgdhlgvFB*C~~-HpT(`SuG6A*m={9N}T-DW|dOqostS}QFr+jrQ$zxhwLl7"
    b"z<~Tv+OeM4ZEJoUgEr+Le)L2;ezKCQfV!{WJoS_mi$-fD=fC(qpP1(gRp)*Yq+K5111un*D|hadPy67V(jTK;i(;WR@w{SAVSfN}"
    b"ay8Ad0>E5-Hs@D@lGuSy;NFSMx?)|n$t?g_+nTEko`0I3!22#xCM;jPWeb>wnx{((iKI*f*B@&)5QCzU6(nKNDOKGBbr-D5Xq2Y;"
    b"54V-z8F*s2_5hJjF&fuZtqkRWReg=TKbY)m7d7*mgU%!f8t_zOz%1R(u%t}?zQY*yoOE1mP>?JIvqI9)sSYJ(6VbX~IdWrF_Ztfv"
    b"Ulk7MD`xS=KY>k?zbA8J{-Q$9WKVxo#3Cx3?C*VgL$q)LC6vxdpD!vjfbt!z8JqGr_0=@6#ERy+Lt;R&R^+CS1tkex>AO(?TvTWk"
    b"-Fa?CZp5a&w)#jH?|MaoSWoU4)9D8RvSA3y9-*(fCcddzZj%l1@;h;eUvj|8=$3!cFddliw?4#@6O@xY)oj+rlHVyr3^sof0d!sl"
    b"y|6noG2uVpx}u|}o?BF<>U&8^N4w<VJMZ&Wc4ZdlS<Oj@DXm!IhnqBBu*9Wz`G<&Ok)&O{LC>ugx4JJ*V0n!y@iS;xN{46tRc9eR"
    b"W8B#=$bhF>a6i|g2+crFrX@BGWvC)g*}&7IoBt%s14*{L4JhRuGO>nBe-te%VlspWM8jjo^$Pw(*86~#?|kzSpEffXF1j?ZfrdJS"
    b"xW$zw(YH1*%^aMaM-_(SJPm|L_z{P4!S$)cE-Fu?^00d{F>CNA1?O;(_*F}Z823>ICgrrmE_OPYp#cZV$=*Xu+RyGdZeeRCJ8v#&"
    b"kaZ-PFs7qDIL6zl;a<66EWg#PljG1jotjcj-J$DG927t}rjTkQqcU2>pjz5{%TJ{Nyq8>3H9i9;RnSgqHVody^=NltFQ#Dvi6kF|"
    b"X2!N-?)CHRXE%wytPV8N=dAzu!>q*VN>&I`BJZ<R6|?_v=d@qTC4N5#a;8qWOz5OCKs%7%fhwc^7(>S~w0EV=L{)S@mS&O`w*bVW"
    b"oN7TiD^w)TP>{yXnK6rFqPKni4Bhd3qxoM*8k@7sCv{u7mN6A8rj}FVF;E@m>#x7{4oH2YpDw}qW{?U5ft%<;3GgiYtJqnpk#=X1"
    b"MzfC-+N9XJ3cdGD5D|ZaXD6HB&~yE4t&)2U_8emNs@d+3JG~YkMR8?UY|-j+TL&yBA!4sVOzr{-olJ+vE8um{Ia+pH27?<1|DBi8"
    b"TiB84;BqGL*Z=3avU=|$6BKU*gVKNlp%y3YoP5zc<2PS+wSSR1nOA3hMFfIDb-&_&*RzXEJZlizAae8h@b?>wi>Q0&&Pb;&rwR^f"
    b"BHnfA`23hC6h8losUr>|ljc|3*Qjn&G@pi3o)aMAk>={`wnj)hQW79`=UIi-LiYHfHN*zYD7324yMjRyQxf+<68j+@I)Yudv>x~+"
    b"Dg716pSu~iZHP<!8nVy#+UGpIAKZZ}rW%#lk1)B@Wi0UMC@%X2PiKOC=dSySrP;56<IxRgvTstupKud}V+0mP&VvDID@?4<s^`ec"
    b"EjG(NGZ6@>S-AR&H;?SZR(OGv+s3sw%D|YBfwgBEw9lbzg?uznV#WAIUvK{&r;#iSAT*GhiwX1^>LXT`b&ZVv2_WBI-@5qgbvQ(L"
    b"lK$6Q(W(jEpmWfy@S57+I)<q^w+Ngvuu`q7P0=M?oLAj1TCx!+kpx+BoC>1NRJZ}?&8>Cx0yu4jW?pwxcmT7_-GmAa<~Ziwc^Pg^"
    b"PxoPdM41$u-VwJp5~BaMN@tNj-LzC9qwg!ye4dy=P5h6Zt&9acwcmB!<fJ2WgnaaH$pNxk)S`|#u>|<_){H;iDGm@!2)7Td)FAg1"
    b"*YirdzCUz>{04grm0hk}<c_=p#ibOr%V?O=u@SWP7gWfwx&jl!A>Qdz7ZX_h1E-fU$!*B>4nb3ejiZM7R9Bt5tV0Z9`PVZHACKS="
    b"dWwMV5+ug}e|n-yBRV)k@SiycGIn(MDD5D;J^m;zO!VaE>G8g3`s(YWD$*VD;Jqd$gq;n)9kC^8^a(hfFmq8%Uj?{=m&53*Q5_N!"
    b"v4elvx}s^!av>7t6o~F+DZGMiUfQ~6z!U}L%|RO*8(<`Q$zgucdYWYW%+Fz%-esM|6NvQ`X_j3!QBLSgOP@F1CA9vMt(d>5dw!<y"
    b"iDA$M)g`*r$oAtdqQP7<d7;CcSU(bVLuXq}YSR0AQ#6?rF5#?Hfn{$!#M+G6k!Z$KfrW!}2&RH-##S{4T)jk}l}Zw{rstENfDey4"
    b"u+#mA!Mj0+jwA4QJ7ow$XEchaOzi~ewdKJyGXoa`Z1S5tjPw!rq*9;UCAqxI(RUx7A8VAs8IX}AijN-AF({I_WY+P9l0?~qSUsI~"
    b"P_Ze?i^|9a1n??FW-NKO8E;0M8tldcnZ;9#yO>#J!k>xmjLO}TP2TB`lipF)iD&7<awZ&&27IlnHN6K6ZBot>T!6eWw<Ape$aWo7"
    b";zULoP>elMa}f^n2xNtdXmH38mW4-omHO`_&=Nqn$pExTX94pt8}>qiP+L^$w)OAXjWv5u?(O$S&E8{RzCHls`Kf`F0RI4%X_zz{"
    b"<{5KT2)!8w0`oL>lD9bQ$s`yM&(3R<T2l5Meu|A{$NceGl~jVTt??oKbA|`!O+4$~VrlR}<msp~d6qs}wX-kp^Jn5$uS?l_bRDHB"
    b"q+An}h-0jWt}MOMNCAGX`k-Exjh=vKtREsc;^&n$d7vwHd$K0k45T?yK+6Er*myvpy?VT%w+Jc<EMKJtF$N;h)UAP9XvX3{a2#Wl"
    b"-seXM6_J7VU**Zsu(rB<d?EX!Lr@afkO%vDzKmU79`2M=Dg)W%r|a;SP?<9J0<xHrf#nlbn335+CZI$y7D7!!MP3*9Y-iYFja(l("
    b"u6#c>H^_A}g;)mG3T*l$?M(H0#rODKF)o!R8*5j~&*7r8q)p2y>K@k~)aQ{Yx%qMjwU4Jf3AlI=l%!B(Wo5LnaPkOtOJ-|GJ7-!2"
    b"MfUj&_EJmZ%PB<a*6X>ERjIDD1x5%K^YDn_My$lq(@y<kYWDWv@vqc{^Unt9LPvAS+L0K4vVIE8W;+q2O21DAurMcy)rlA|iL>BJ"
    b"CN`5!jPz(_i}f-WiBJ0J6X_|VhmM*hTG5<`D$F-yYJX*oh)2|2zf0`Zk9WkKNjs+s#ULOD;CbG1TAGzpsQQ1y*7rkiN*E+Hmt~n4"
    b"x|L-Yc(kB1dvYfop;CVvV7Rsz;aru@selJI<)Lr^V46n5Mbz^vXk50)A4dRVX1L-5u=l#RI#p_7b{g$ql{tX*p41K`gI>HkEbiA!"
    b"Auh`zKp>|Zluob07*f8y<%nL}T(_HIHf_JYZ4Ee$f?JF0Hem<G8O)fp7(-)kL-|jN=~$fJmQvD<P3XLzrn3A${ZZnl!5Z0?3rG*m"
    b"^R3M{j-MvWU9F-1l9~_DPU|A&@Ag+W4N-CDuBJ{4>^@{B3ouIrQ+ODyH%1fF!ej{DK^u&MHb<fW$A~x6=)^DN+1>PiPyo8!Ilfkt"
    b"xb_{RCUe@PNuoolH!3-~99FfOMN`l2eON8wdbdC><zh|apVP5%uNA43>8R(GqaBoXeb|*c1N2ri2?g=C8KIx!DxPM`oT&tJ)K!q="
    b"Y_%e%U=eq4oQ0c$7!`{JX0}KU5ZSYWjN==Qu&?12n=)hbQvLk@dyC}+6nu27RKZuetLdizV9SP~L0YU$$ucHN@u?c(Z+-j-BfTT}"
    b"jhg&E8h{n;VB^p>K<@;`@E&whVN^qFx#w%h`LVKisI$-?9A6Og02E#tl{#TYiIrsxr5|72SS8C#tT+eU`{$=H{PC&@M_2*;G{GE{"
    b"7fM-yXNH>8uxh#;Y(OG0z7$J0=`akRB>|u0^Q2I>@Oly@j3R6|)$IPev0kR;?UBq^#!Cq90*xtJ-fpJ|Er6;*c%Y9VU2|*yHd-OI"
    b"{?;dl?&pTMQU8k$o0<(Zzz?yJh|0@jUB81_Q>>h*#%VKELU*&z`DU2B=q(7A<bF}DDig3a-T`9kiZ|W1#?(wcS^aE0b(eYt+tAgk"
    b"5nFIYbS{r>-wA(@?=BbFLl~PLdxA=6(8F<@yDCqdfobHro3`p6Z8Ov0JA5L+$;Sormi|EK(T)Vox1#M+5pf`H1<TqOxYUq{@JrZ;"
    b";<KzHxzAeyt!YWf*9hkN&*5CwNdQ#I<wnrUcFNCuoNEs{s1iB<J5xCl4|vqmDRuEM4d*z9D*E0G7pWV7I&-pI5tGDsBl(ClrFzy1"
    b"i(U3^8;H{tNh?Yos6OQL#n(srw7l$xb}D|ecH4KkJZ0RK3NnxiS1be!6b9cYA@Fi7_E9k8*NDnf`FWJEFKiokh@MDed{TPpgeshd"
    b"EpFKFd@pYJB#_f9i>gx_i$*lU_vL3L?Ek?C=-;JGS<r?G=REZ<RO!qMe)7pE=(mP7&5b*r#*ese3{~T4K)FkR7~+#OrOKrWb5h&Y"
    b"mN6}iRu+L)=3{{QZT81UDzB2i)l#+Cq48AghK%)>{!G%t1^vPi(f<Xc%7vw|57M28!@ic;QIU+OeOZoxNiuN|uAA$6GHygwqLYw_"
    b"1fwCP+f_o-nlQdj;!GZNlB!-Z_au>n^Oi0WGf|22T?Lce(7=#~rmj2dcTJrmRaL7Yku_)Ga9uPEDRgEbQA#^DB(>5=A8nht<<)et"
    b"O_e<~D~#qDW97thsd~PdB}fslVglBpQL4k%R8Q-?e5G`RLl5u&0Od+g*oyNJ7$W-uMvgI2oZb}=&cj5xzlI8TA0peMrj_WZ-0d(k"
    b"t`?U>O#X>u<e0*hhb|q=+SJe|ml{NDWMtd_sY_u#k8x>;gvr;@7K_>A+bBeEs$oj7gyI7NI^9_)J{8&*rr3E7_2(mhTpJ1GLfel`"
    b"w09qwfdSA_TJ7gI#3TU|FVQ14N1SG3uFee4)Z8EvR;K#%Wjbb-DwS@dTP-eP-zmBg7r<S@({`{ty5)!kDA-Be`>&%4LfG<^4DxtV"
    b"xSQk4P%-%_7~C#VY|Lz~Gqyseb}xt=93euLG!m`lpg~W1cvw`V<J?aD88!L!N9!$T+|2rvdzSVJF+JL)f?taH)n3U*j*6(BrX?nq"
    b"JiPxChqe`q*zWbuw=$x*jg+0fTBOZ^f{i#8-#2?Ar*M`%r?f+Okrf8Z!B{^M)H4`DXL<6kBrUwNEuAdbtM{5@c?Kw02up{59f(3%"
    b"+am<XGLH!E1IatXBXE=$?z>SL4dSeKa%H|$i{XVayv6~ncnZ5xS0Ai?1qV%W(kHnhs;&7xkv#H-k{q$lO;uD_0R~mbg_vZH9Mx$j"
    b"&tOK)%eJxyJ7cYeb9Tq}s@uBx1#tX_&R;9$7P^V3`yw6TkfO*ie<V2KUAVFB_IvRNGUP%%9vS|H`t#c`ABK-S=@`RJpR|)U@^`Ym"
    b"AoO2`guM8Pg*4xhm*SqwUeF`bH4Iin21)U#^{csEkuT9zGTYOfD=9x%F2gN5u5h5S2mW$tpk4#<{P!fMG|z)v#J!-+e9Iya2-S$%"
    b"_yv%zf;3l>>1GD_N|b?{kw5Y6=D5U09;&o1OW*FA$^NJhJW4d^3yvoEa|)NdCMxQqZ!z3|p-Gp6RWD1kYMe*P`y}@ZdB=iJ&t9?7"
    b"4CEwW4^u^X|J}tl`VBSWP+oH5N!aj}gV}XsaPUptt%}rPh=$v3B%NegL>9hsENfxBp(B`IVXs&#D^TGy{>LHcq~v5N7IqL5VIa=S"
    b"Ct@`UjwIPQA3{7}nl}OTHNv{9@0{DtaC$$r)vWa{E=k4nVC_IfOz-U7P2KAJfbgdI(PLT5;LY2_DnUsiaswsIWs4D%<2+M2Io4(1"
    b"e$4@s<aN8MC>GQGg2c5v5|aAb<An1HS59h|-Z}raZ9J<9va024^n;_V-$JgD6$S?2iy0oJKu4GBMo_F``eI5*FdkP#m)Qj|BZdXC"
    b"6}z~$5HbO^>*zxEhMTZH@*T=DB3N=5c-gjd^%a$Fo<nv6>W=|nae1Ul>}71~4}(Z)7?*u|Y5GZw`B91R(sMTR5Lqw8x-*ner#^wr"
    b";4+Fsly*$A6Q85nGUW2-p1Sf^kxk%nzFGtr<Jv3<BJxzIiyMzHai|W20J^aAt~}>h8&#J|ienLH4B&RfzRtQ~CL;oSWvqm1xDCUK"
    b"NZ7^G7f529uM`9$+IjPW-AdRZs?rP;@P7JjJN@>Sttpr=9|+~O73>D9^YAk%2VpF7pQ3L@I7zUzn_yE0PRQ01yWz*eafWf*y<FYK"
    b";W6-&MSJL1_%Q(+qTR$Me00PEHL?!^7g-s8*9pcs>SOeA5;p39XYC-Km}|=LH*Af3xujGr6TCH@ppo8OAC?2l49o-@%}L?i>LlO$"
    b"*rztdCxx7OxZyZq`*r>7&FC+q*b_t`rT=fLHRbz!JObq<`vnFU{G=Z6-O^toEmXc9mjO}otV%udR>j+Zs2lS`K8rol&b}e8IuRgB"
    b";7wZcfZrz2qh7Ns`NRhZJZ28o?R@HgQ~|zE5Z%gkguE%nv21e}=rps(7qUTJ4WySo-4TQtAAJL&wyUKLgu^>^lL{nYpV+-;p3>CM"
    b"Ms-Nf6NQ<|)|;d@vLFeD)JDb<wrolpPbG{}Nv9WAWC}-4);jC;;{<aCg=yh_Oj6$*`E)Jot%u$EG6);yI&@~hg{9c|e#k&um`uQO"
    b"K(K^^wYH*$VB&txciv28rUdhDQ;5ptxCj4TUU=`{*`d9=DC@KvfE%=afqk3jRe18169vlnJeo>G++h`VOaT;{QzC+oO<meo!C!%_"
    b"w}$(o+*-TPp*g3yD{-Z60~O-)27Rb6r~qsgR9Hg)?R^G6e!+KN4&;jf@^zT;t9Y3a3)BWf=%E>W(=RR4G`xXo)oU2=)cWc)KSH(s"
    b"14%YaO&~y%Wk%W|EgM3Rir@*#mp@vy(ub1`@6s|*$0xkRQ0=FM)ESf|8#!N}Hcqr=dlDLYOi8k9Mw?8futKsjS_0F>s*7sHC&3>i"
    b"lEgEa{Hx~UEFf!+Z<@jdod_v@d)V2WU8DxKyO6>DI|?9;gHcPhq{0}(=sh6KVkyc!>CIWhA&s)!&Wukw4A%vJo3@y}v?pxP6~(d6"
    b"Fwo+Q8Abk>#Q6rp@Tcyr$Y>UBdw?D$>=Sa<3U%bV+_Bu^G1mKG0YdH63bNcsyC%@y`p9JLD5{)J5?llR5(NPdx}G?PXp=zJ%UO)|"
    b"$}D>ar&tlw8!6j<%mbJ<AK+4ji)R*ldRaDWE_9hlrRMrh+tNj6H_WO@35n3m^{-SuxZ@R)L|>2dW41v@+-#^tpc>6JJNCD>ZcU&?"
    b"zj442{YaajI?1`GZs)r<!3E||uSgcauFkNA!bC_pnf}gX6n8nybYctpwh8r)ghu&i%zAnGZ%Ux15^GK31w01V-NjciQ#R`g=o&ol"
    b"@2TdD=XU?*UUXmW7LTPcW&90^y0F<<TJfLvXajMkvV;Otg)<U7!j+C!Yd9_=@av72nHpZ2EkvI1JvgMj)#w|n#FEDg9Oi~pG_x<P"
    b"Ih<BpgX0EOFwwWJC~OU*KLgAvT~AaMolV+WPXexp8-Ak>l(xlhJKOfOpIbwX&-Fs?^i?AW#br1!!iFXRerSn^P<=pPvI43nusAR|"
    b"_j)ToKlPKAP7bcxRM{;-;L6$hF^<qMv7W9EIc8|D7y`{isA=`Fm`?5$tb#hWB5J1NTA?n1`J-WuNH5DLCBg(x=Tm&G6!nj1R+VC)"
    b"h5&TjkxFdC;(OTcg*6M6%B398!dFlj`C#=@y8r=Y=S3O;kAk}uNQfh)N~3L1#c8)NNRaT$bp+Vy=T7>Bo_*3I0EnuwlY?AURd($f"
    b"E4Mut(8=F#I5SqcwbZ>^3E*EQaO@;ZKdULMl^B9)!&E6$&noS=tWs=ipONYXoGJ$%OlPi5q`dWf@|-o=_GXZViQR<Z5hofPw5&$F"
    b"`71k2TE*1sK!&QF9c){={J15Wr(iu?%c6O6Hy4>V1{7y2bM``o*u|!xooY*AG~SA^nu!>KQB8>$a9A5o)VWD{xVDhKhHu6UQE5w4"
    b"*FglS!cn8<_oWazte_c&QU0T1wh1&)fRwpGPysT87r2oqU%I4cIvY<$J3$|<qGs-{V<r<WxYLnp&p<=ALZqf#HArUb6{Gt~b{XSs"
    b"I6g?euztm1kUmLF93~&x>&v#xI%(+;^5+jXq5Ueff_-83e3di7v_6ErSiFbc#rdsm>-_v}LPbRC$EhJ;(d_o6DQ<>o@7UfH*9*Ls"
    b"&%j>zF*QXICpUHuub%)>!~N$_0e@vLv<$NhRSuQO`{j<VCfPD?MJ1|aC^Xq<GsBL3-nqp72K}A1l{;@Gdy+kKH96(2+3FHZzF^KQ"
    b"Y>Hkp8cWc)DNEc)bM)JE)}nIt;&!Gu2}tA7t|>+U;)dLWb?Hd3^;NBF<(<Uv2XbHsqeArF`+fk8Y<qwf6*$%+Tuv-8w4|V%QXUrj"
    b"74VHiEI#{a2p8*#l{wVa%QhP5C9_AaUDb$dqVL~V-Vl|{oz-+U-AZaoe|{bh>C{HS9f&g@1<}x<QY<|()9xLj`!pOnC+Fe8AXH12"
    b"i@}5IC`4x_b|z-_Vsiae8W)BB#tkz_@DYg|6Hy%??MPk*J9WoPQx>6c3422Fn+6NeuOssu_PfuIPo(DKfd+yTvaQO$Irc?qAW+mu"
    b"K($#Q_Qm#))dj3!=QR?P3Hwm$JA6?X+)gnxN|fdCi@|4_e_Dtcb_I;3DVvYvb!sKPKu3}x3dx+I(GY_P?Jm}S;|DINet{*zWX%`|"
    b"C$nxUx>o%H-&vGO%@7^HY#B}OqHi~~%369>L{vd%f5B)k+B}-*R4L!}hiFyoYrE_tFA9}TioWZi*t?{UYx`ZWTY(_T)&J8WkT23w"
    b"cq=w|v!KxnTZ3H2^U+-+;t9s#UF@)yFKvZ;nu%c~J2U}t&~n@KX>wCGBAq80KfeaqOXtyE@1q5!wqCnx+^+2myQ3tJiEFCS<A0|n"
    b"2Q)3S(uoFUn|{>o7(82}KO#%mG~*cZg3#i;#y&i+(di1(yHXw)3|?xDcX>rL5`cIf`M;z!r#+?E(g-9mTSihcj^2j_oINw>o0NTN"
    b"WiD9+Y}rXCX2HhZ5RX<LDW0P5p@Gx+$hZVp4SCiq=Z-j@vzBIiTBI@I`2pr}O%kOig*DymI!-Y!Kvp(%c;w5v_0Jq5I_2Cr5oU;W"
    b"yy`Nxa2&*0J)tXIBITZ$idztKUB!idH&6%T5h8m@U4@TzvR8{+HjnQ=AZrX3UGp3&rRWjHnZ%49%jQ%zO%DkKL9R9R1buwoh~zeZ"
    b"*N=H!`QMDMOsK~`VAvm{ysLcl5|~-O^;yidF1Xc?p>+Z59fuZ;%R_gaX%Mh8KFg9<&nqX2B{>!WxFDW1K6wLPsl>gy)3bThGrrcR"
    b"G>m2V1hRoPr^Q8{<~yU1Y<kW@hV=5Sgl08efr5cKjX9D8sm5J~ZQqSWCR~q9BZsNW8mT&+;!eECvztBGkIeWf-u=q%4&@VF!4TeZ"
    b"+>udCf>V>#Fk6_DIg3V<UMmVH(p?fgW#d4rU`2GxnY#|Z%~66x@s~Z0Os~Wib9DHzog*Z^h{GI0#y|(Q0EC>rdow7B7>AP&67zW6"
    b"9u)WGgbxCk=O;-p7%GvvX&=Eu3Xpn&#*J^cOe$+9wj)l1w}Qg<`9YRIeXu>5`oDX^F&&Fhd-QDhp_%AXt8Tc3>=O&v7b1uf@H$hQ"
    b"SpvALAQ2{xTf)7VOR}i6Rm^XPf1KFH(m@%TybV;_T*>+_q}adWI8<_$0x$$@3{JqmC@Jx9&gj;x?MO=SI)eXOPS6D$hv-aR97HME"
    b"6_C*X+b}7#GD9ViOF&`al7zn0^)v;(L=ApsR_`Y`OKmbGk6ZHkU0^0WSEM}_;e=?i7$>CGO00c5JC28QlxiAIZ7oTNmp#d;m%c7P"
    b"`#y59d<?IHbd~jY(HNt@b|d<J2c=xu2!Yb7If6c!ImEnXzNr%gf<gm9BvXRa9F^UwHm|WNdZr!&DT%1RVK}cRnKLlQA8S#al2Kd+"
    b"WT7aU{Q|%?NjdPby{&xO0!-|9gT3rl6IPMW3o9j$E05ga#jFS|MAhu&i~ME{6*2imb+or^Ti1IOMw*QOx-D}lS6tRG!dYDv{JVg#"
    b"oYx7c`QuO-ESRc9Eb_;<NkiM$ir~tW-$%>adVss=^*;AuvR6O{w;S^<hQ1@`fW%I7tc^@~@>a2E!S-+|vb#1ZsKaa`4|t-rIcR5w"
    b"KCLlWPE1P#jRY@GTlEEwr<1RE6*XO!Sy5$ZN>nxpbNJbF=cDu2Z;BPrzOh;X25KR&QGAdUYdkw6sPZ(P`%{P9MAmlyYuuQOz`-fK"
    b"{u{JEltf0|_L7HolvqX!Iorqi+Uaj7f7bRAX-#3^r~T+1DQDEiesKPU@wr?PD}W5z&HFw@>sv$1^Ja%RmJDTC{4^kknMzbx12E+@"
    b"4|Eg7u{k=$;eKV?=O|*>fq`+bNj=2bF(P~VYSD<HJa3Wn;-&!lA!m!R3uON<d@&4?f4%Mn%{^wY<)LDMn)QSgK=4P}f$9hhJ}${g"
    b"T0!Z<eI!AuU5CtdIw;(f>MQgiARGhY;;DxZeAJ)xsS;4$v4&Wt?W4yW2flaw^>7@CJ}+#!OJ9PLUqPN4D;sVCC_PYFV>=5~l)sg="
    b"sw=dnyO1BD0wh*bKBh@$R_}X5RMt->1pNxsq9MR-FDO2nAZ;67Bv4Nm#eTLEc_x(EsCEJ%7cWJE4ba)p_?{f26+_M{hf~^_$8=w9"
    b"?9NJAIrBhsXd(Y9@8Sp2hzA#dv?o$;nEW<G+7tfGZ2w*U8oa%$%9eCi+%)N{A__^>elvWk3=n}S{*toT!U|yOSh6c@W%Rm&9NMZi"
    b"8wapni5z9$(Y+9B07mK3HdIFr$BV$3hDhGg@TfcgGOO!WjYYixL(GPXyFjRZk%JlL7b9rgvE(c%_G6&T1&if&pmtolKMVSD`6$!A"
    b"b`X2ykONC@AX){gA8$Vf&5z0Qmwok;nf?IfWdq4v>}X|PMisuuZ!~6Td30^jw?69-&j^a;*g<u^lTQ$$w!zJazyeZ5?EPn~WDuqT"
    b"9jeWDS9?@UURDBC5O?LLp3biCu7x6b>+=Rzzrnpm&F5bD^|R)jx(~S!V9ZM&=$N-qgtAbSCa>X)xqC?8;@H;B$<2vXa=#ahWG!mu"
    b"JC~`=QWq0&VTH$d4<13-My2Wl?#<9Sj;on{8d&i1SJ+Y3c**=EwVC|{#R!Y>)2iq_RH%%_@T<j4qVs$d^F}NiP>8P4D%s;No+a$o"
    b"<X0ofGfWCA6n}WZ<)Zf1Q*qd5xpecKTccU0L5T$&bJ15xCZHe|SN&mwVdRjSO60t+|AUHbD-o6esDYNL`nPn>pH_XHRJ@)EmsZyq"
    b"^+o*nPm=lu2@e;claT7*OCshY6Eo62?CPX~$rML2cc^QteoD$KOh$SrD9_ejf4|mCq%ejbv+s()_#VR3{%Z7g65lzq>lYf!Z-HAb"
    b";K7rXd``-)X#cjaolS*Xuj?;S*y*)V-f8zhX@b#xQo;=6_zAr6`@$ia=Va>U`OzOOvJ|{gLrkcnMU`vMcv(m;3lD;rjf_<TS=C?H"
    b"Gz3g?-toFbi+uK4Vyf%@ipDT^)TU77YoK{aQ5@J3TjuG_YDwjTOmmq5uk3sA<$L%ArL0BqLUrWIZoBo2UcZ@CkZvn{!qJ_l8fv!3"
    b"GRka44vh*C2P@qa5I^Aj+vEMg^a^8<9??PC<Sb83jw5w0aLOII>7Y2G4UN2YBG2k5%mf@jUK;+I(spiWQU#9^#$EA5rGp_~EZt4k"
    b"c*7o85kWho05c$9zsCUGKlN5XE0j$hhm_&(a}8ssJBj$QDs*qtj70Ms56%L738QDIq9Mg75Ie2~4+(Mv_;-kGMu;TnUY%i}M&lP4"
    b"<o=~BYzf+2Jts2rk3{i=4aa``U-YPz4)B%pC8wZv!{TbsZ6$GOZ(Px^co2f?m&2L7@Q${O;-q3ZG&1dhDw^+gE>toVjb6D!{Z<K^"
    b"76dmM95QBvad<6fBEd`O6^nG5-tQj9WGBx!yzOPB>%l2)@oZ7+9x@?{dmwAddRQUUfQC%+IbZ@87z7HROItm_ovpt-4-q;mC7UeB"
    b"k#R=@>;W<wp9x?9Zct_|ul#0@Tg9%l!!!MT$@h)n7w7D=;lt_wMYxLpCwo6|;#hQHFok^4{X0%Kyl!XtW1KZ6DGavgykq{3C2BzU"
    b"Vze!jl|Q#D&TEnuiD=NqqX<rvkVGNHqgg$q0S{=wDj<EIsnVUq@7|><gLT<uLVSYWEZ1HCrxefh+=Xes1bEWEp%%L(I8KWVh=uwh"
    b"XUlAsHL2%;FvP=g^l%3yV6x?mEKTS+y5J$eq<?S{nk_lg%co@|jXJSQ*&T<^zM>mEg<Cjg>7e9JgPc5Fski{x5I7;d0^9c!2+{7b"
    b"3i4o`A<=>&xPGpU@^6mqDYKn;C22T3y1{B8F$_d8Zk>Ob4~7x=)+%^meWic91qD5D=Lpg7Ec$kz#=|NW#sT0_iW#ou=?r1?hRbGd"
    b"NZ?u{JDx1%h*cD_lx=IvF*YqcyZBOl)9t>y{1<cZnwxfzdV<Idc1GhsL)9aLSM&rh98oHWfsr~a0kmvdxX)!*5#wvez7wikYSvS~"
    b"i6;TM#z!XwYB_8Wyq?G=h+j6%{Lt0tMl`l8tYrq#>VL_ChQ6Sf7J64URbvggg74F~E@8%dz8JVgEg*CyNGhE0P<RjH1>5={zA5Y#"
    b"+r{R~_Z#$UT&FS>&>)09%cC}hq-uZg_%EWaNuoDB<0%04Z|!`(%ZgAqOgxy-PKRPWZkY1y?ZN6hi2+j)nSgu6BuS~O)sm0!Wj6Xa"
    b"n`NcV^xi}*78sAuBW)l&uZ#=`LI~Efx6_JW15|mPV6WR9jdq*Nf}@h~rPmMBaA2KeO*>E}##J69S9tC!c|4w+o)c(^ur1!i+z}d!"
    b"h^Y3}K1;e_H?Hs-NNt<mwfH7AIpYd0k9Hxj(9Enn>^SMH%&idQM?i-Gj!VGJ>ZN)zB5N=Wgo)kuv-cib(T(}*BfWW(1$-4+(ZNTe"
    b"v^u`q4JOdfJ>}=i+wN>WXi1LKu_k>n!hGn|uBv|1{rG4k+-CkKp!)k(0eu;nvt}Vi?NU%c(<FwanoOMOw78GgDG*m9i?vBF><T*c"
    b"uD=854ohh9`jCc-q|(V0VRxoWXCJZqB6}?5BY-sivuSm5tXJ*O(sK?V{)?5x{{z&yQ$p3^QYpyV-e1FYV?W}6o@;{ZGidoGQWCM&"
    b"MoAkfj$tlD94nH@8+zAhjSCnf>Oi}cVjGW^l-Bo}iEY7^;&4yT(jZlpZiLa{5Z}6Yuy^W<E&}=>nRmc>Xk)>USqj*y#^fk*F@`gS"
    b"l$-g_Av*T&99m9U0@KI>jud|y(l3*ro2iC{ikBG&2f~oA5wvd1IF0D{#)h3XvO~*AmqlTj^wdp#mvMa+o<v&q1}sqY_N`aUjx=)s"
    b"NcW&ZiaTC2XzhIm)x}-`4_Y@AsyDJuCFX3{i$8=h26w}jJ!7xsd-(D8-d>mWNDX<>CKBfj{Kj1ulYNZOfcQUSH*)T77gMC<hVcG*"
    b"JE=zfm?lA%aAizYv{_}->%DW1=Id{c;$v22a=%{DU=rkawaE8Dk5Q)g;q9Xo?%>1{41|!YgiP_KM7X&hn$O0ooVJ~BWu9YA;VDrE"
    b"U|XM0plZ#w{gnS`Jt+(ScA`EF%v<HyL-;VyhBa$$o=?e8_eqlp+w~3GMA)Y86Kh5QL~@b9cau7J)}nV%WkEe_psnCSoZ7&ri5s@`"
    b"ND7UHr%AMes#<SoR^vfd)~*-=)=KW=N1g0rRJ_j|D{-pY;hc;ZF+*^nryaD2T#u)ea^pzERnMnB<@Lyz2rWLrE>khAB5{s}`Q{<("
    b"S;OeykzY)PE+i;9sz9v{mV<2#O8=J9?QzEIqr4-_`F6GXx3IQrN-`3QKQ<OYliYhHe(r}^k-V$o*OUt_==3~4%gIx=mrDQP#EV{D"
    b"E##piFE@BN?b-|;z!W!?4+?=A6NIFIlQ$*^Rogk^`zvy(=otMT`mREYZLWU-+axNxlNn3z(mC+Q@N6rCpZ#nFMbS>mvAI$!8{CeK"
    b"J=O81m~1OZH;mP|FsZCo-Fw+n)8<5u8bTFbnXam3-0A)k?&MfgHF-883U4lwK?M(ehbdpRBX~n4ojO2Wtx@{1Hhn!O;NC%w{Z2Ax"
    b"VVJAcOWTNjQ<pG9*p2;j<3&l$D6S^1o{Hm;T<BgAoT0iQ1dcWRc~Ahr3i-tq5`zI@6L(23jnuz>kRw+da6a@lph4Aoy2)GZg)Ru3"
    b"M>ASw)@P+9NJ$!x#aRhu2E<ACqjbPe9HRDi1GK`KKva6<iVW3&U+1~g+70VK_E!xzx8sIIJZk>Nff6wsVd-+ok_%r2Q`_{{;uHBj"
    b"Y(a$S2+gOyf^(N#eUEQ1dh`VJt@Z{Rcz%QL+G<X>S)WL*2j5k=-btKWrqf_;HCsJkpf=}%H}=Bl`(KOM!C5|1ju*fd43Ki9-i5UZ"
    b"Ev86HR`59F50;(*yGyZg7~Z?`#C&76oVa!YUT?vvoA>ym&t`6guc`m?lxd`qD&snSR{Xx_lG98<58bm?`Z;Jd`tCet*|=!@i%tVt"
    b"+$LXN^n+~-qS{#jfl%C>)@%D=-)pU(O;+6-$UFo5M{rQEoajM$E&3;p{nc18`ZPV<y;{P8lGi`q@ZPVi?F1V2n9_8X%u)Ws?vQHw"
    b"kv6AmnI=lpx?Dgn5dY?-KH$bv9f}ZCws#yW*lV54X~bZL`clD|sqkFJl9(2qVeHJ|0`&<@&ko2$oSP=o@hC7I8xTdj;T0888Pl?Q"
    b"VciTTAtA^Ww@oJkCLaRY5966lfbd(6sY-0FA8S5q4D*CB7>b#Uh`Wlf$a<J!`GJ&IQ>A2Q4v;G_(B#j`x>UfW2S*9%nI(&`-;w$`"
    b"9^w=jroq;ejs=Joi8(-JNT>Gckqy&zNr}fT%99Jam{9KWPa;AWnVwW;#fOv8!IDEz7U)S;!TgInn{=?9i;>+X8)X`;;HAiCD$FKH"
    b"w@_3Xs4-A6qo<O<1iK%Xw$pkVMn_q{A3-YmC+Uj{mvzPT*utI#Rrp(y91Gwj<uiRNa3Wqr#HLu1DX*xZX6!5R*eescRA-9ZX$#dJ"
    b"h4XNS&-`vC{g9zFEj@ycs{S!)N>LF)^%*Hmy;>0dLo;Qo3Mr@N#WhZttwc=}!@yrZA_$Z)5K2QS6H`;9Xwl8iw2_MX#jNO;YTBGX"
    b"2fae)Ycgvd4xPa|l*?;nyxorie)qgP6Yvms%|2bz_vRJICUP}0PDW63_AN|WkDwqQ-&n@;E16AWerQfwB5LGx8GN?eHi{cAs~I2L"
    b"*;|<|rA4Fr4l@x%LsmD<HpM~YNZ7fPkwv0njsv?PC`GYR@S!cO6cQhqgj&zfRvMPCjxX0GOqCAiszLB^sR@RREiWs>^@~~G3>Qj="
    b"^!{TLw+|3BkSm7w*jA`^cj4}@!Un`GS4=%&khia)i_T5=kTTCFOsQ^-PqJ+gYQlg>jGjE;@i&Ho|5~Og0q^f6RIR0jm&U!2ypzfO"
    b"cftXM3Q@D1*LsEUm#8U<xbO0e=$G}MAtRQ&?mBIy)H_{vHd_5MsdHDRMTOgqdLF20Ku2y(jg*9y)2%wee`vk0GXx#zUbAL<4ZVO_"
    b"d;*Wx<J~p=sV$Qx=fDG0-!F{RlJ{3NrDNgxn*T%7E9$#bI#)G1_<e<bysB(_nxO>15;$Rlo1T#&6%*V4ZY@=J=YPvvAj0^pL?_v8"
    b"nF_4v_QxiYI6kNYJSC526q;2eDFCNH1%LNl=%S<}$khs<mP~129NLfk$BNp31#mFum<uJ<we(eo^|=0E${&VoigqL3kJ=h@lQPry"
    b">45nc`R@k1uYnI9R~byxOd%PV3o~aXRrJ})()xj2X%Un6tr06MQmwOQjjUE_KO-}8WPN?W34lRiLahP=pQR54y0H+8F-^w)#|Jz0"
    b"rKhP>`Dp;skQf!4p(3iCCcgvguWK^<ig3nLfJEqtOFh?pQ-jCl!yj-nXNnKxJ?w06iTe5=cm1E?;kOI-a=Uaa-CgGoI|cdqUcTc?"
    b"?|w1!#;hKS)G6-BuYl?)aTCYn;pGlK3(!NzpolnQUB?$Coc1nmtv(5QxyK2cZSTw15JlhWaH4T3eI-bsFV#MeOITi5dd99Ica>uM"
    b"%kVQ1!43j#HVR8B)!7B?YK#m!q@pjUYVNfx1a)9!)(WlOf8R-<v(z5@A!k-|BTw#+Wyjv{t7%K3x;dr&yj3Wgo{&P3v^^(vh%v^V"
    b"F5~qxt~indGaFz|S|FR{zyuzM6p}jOO*<g9MC|5cj>1d>yu9J{GTGsWvwQkjiCt_+IpemQLWs=dSNGx7285x1a1LCVOc_9Zg(Ayb"
    b"EOSFj`Sz}=0kL}e;a6Bs3bI!{m*}z=nMSNxbu!ENjQq~?CcfJ6M!;Co60hIJLZQAC06|lJ3;}d|EAjPs5Ta-s2g<D9j!}a>Qb&JE"
    b"3w$ixsj%Tv`}nk32S>qhT|pbyN#g8KQM<^1SO->H#1<nSd+Um+`plgIrCyqj-AxHd8k=jOdiA+bVfd1oi}s^KgqfmG#?`%yD7G(@"
    b"aK@WZJrGVQtnn$9m0kkd0Q&olM3ax9f|D}32D8Z`E5aBtGMYTXCjz(jNzV;A^;E6Cvz|_c@+in{hw65*ebA_kq-A%1s7$h1+S!c1"
    b"2jeF0z)NPVT-;Wsvo`jarY%4JCoF>J@*EUDsL*((*PDaRNIt9LClbGKr!X+FGUG($C2z9;$&kdDEVb3fV7aBIFfk32M{wQ6wpDIz"
    b"Bq?tM$@bd5SUvP8ttS)zEry*bK@Xi^x<-wu)T<!V4IEJ@q!tgVR%7p_<5NCN%lOzuXuKO6mA1s?Kw0&j3*Fite7E_}v-LNYw2Hm("
    b"HgchJhX(?EUP(}Ao$skyueyxI0WSE@WqBm%<kWJ@At?$MX?eu*W614oQmK3xJ<Zflh+F*<b!8j+nMi!n)(Q=H*yw_o*Y)H$>1>?u"
    b"Q`PtOFJ9z0Hqn2W?u8MRZP$u)vtqS@ST!IoKqcLj$Lz*i*CN>b-&gvq))^)Mepv!?<ybYc;Mv-T8oL$H2MWE!u5E@0Zt7TdHvR^5"
    b"`EGFW$vdA-u)zjXjW7~+`6-JON1FE3Dh@Rw{sQ)tHIj`mj0~w&Y*zsPpPQ0|V#Y~NpX|8wSjUHfg{t1Afi829!PuRdkWorZO>7ue"
    b"PZ290`poEs?7Gt`Tcpn7C_BRKI{ugNoHVgV$iVdoqmt1q;kZL5O0<pRYm&Bx3TPMgC1xVVby5p;7RftkXw?7v9q~@XZ7Qj4huG=@"
    b"DIEklUMufwPp=2j$E=gq3wax4`?Ar7dPBsm%MQ}ITe(vFiezczNrz>!1g1XrRb>GTfgIf@=D8Pl$T$xz<>=oH9V<9F!D(c5${VW6"
    b"OE9_}QEgbNE}q-kV;EpgeaJT=bmu*VejMd+qFi_{1jNAF%Gs#Kt`sZ5*=^E)Jl)|9h&gqEa^xH(>#uAIbi?mZiO|0}v+-3H%Z8>b"
    b"=#QcW1T6I*!4O9s8h3e!@}iFYeWK8s6jhi^n3az5otBnaL$`9J-Jt?IsgNJ^CfhK$!ftNMhkG~5niAs|{hZ-P$o#(!$Lgt~O5T!k"
    b"#>sl1*}<k$xvkr}toT&9n*A|T!%m+JU4iCxOh*+T7v%Ot2d>AO1-e_)<T0y6c?an+xETUmO-+t)><r*VWAci_x$k2}j}VCv8m>*J"
    b"(=Yjtg?6muD(lqry+%eup4g+hRLW@%0~N7p5dbyPCT7pGRrL!h6brqrcg~#&v!<^O3%92nj$~g9v@%1!Cd@Q5om7|D7Csco5qgEh"
    b"W2ZR?PhNy3f1?G~oyy^Ap6%GF701q&gr(Bs*gW7*T0V)Lnp>Z5OMu^6MEDfi%_FFqH%G-&1}8q7iM`LMc}S;2t=5yZuSY52J7W29"
    b"K;{@Mou(=sr0NZzbp|D05}KTUW}R^VB(c8Y=rud`%B6V2+(YUcaNjRkajFb=RgpqWk^!QS%aInL6DS+Cj5fqlGwwH4l9Nfqe>Tg0"
    b"MmmFs5WOg+j!vy!{kp_voQ*Ksdu=)k1R7>iUc!HNQ~L9^?fl_XaK&W`>7UYz`g}J3*RT8hC)(gy34<QNmN!rW93b6M2aueDf=9<?"
    b"(Kq@pY*minz_{J_5{s$G>a&h{Ha|YGE{aSWeVBVTtnO>3c{|R(?(ucg<jHsaJ028()+LlAw->%b@~^#@|6p5BvXtF&c6Mq{kII4G"
    b"!ct-5$TwQm6NsWQVzNtZgz3ecNX1VYY252d+b;rgg(<2&=xIX{LRhjlAqC^|pwjK^9?Rp7HsB-4*SgmVxCzidrZ7t)pwl@S&D2fg"
    b"GPVP*%ODb%Upbk`%yVv3J#GUuFDsWah(37}ejqX`LjG2s`UJN_H6~WS@?mVu;%&#ZMDc`{_o!i_Vks_%iKntdQ8nVB%E*?2J}G$("
    b"qveOs^!mk%==ioi_#-;u+j*VOb$S%Rd=E%7%0bp1#VNcI9rMz^x^aypy)7jXNHtF;nu?{s<S54(06ZWAISQ!qKqLq$9^@qXAuw?W"
    b"BvdyK*dYW)BvyT1ku_X-2U;U)=Xot&cjQE*CY&uf+N`QngoSeMG6oSnrdV-zK5=Ail&c7JQnl7)F@H7q3$?w%&{D)>Yd<8#>%^Uz"
    b"NuK)o@Dr^I7UB<C=#dkjBH^>61B#azus;!N%X-TOcYs-E`x4ulL1lvD>H6qi+5$Q;t*4U(u<ncOC(_yqJ`)Fsg=rg|lDA&N%^h=`"
    b"@yD_h<6`1nN{1qnx*^|7$EF;72Pe{}ptkHh?9V{)FS?cI8Vpn$t{y(scq>R3K2!;YZf_I_Z;1}}U)nF-@QM_raUg!F0yiyTnZo{`"
    b"t|pMFad`)Y7gno)x>NURJtp_WBZbh*aq8P6awx=*xe7<(vB2_;QAy_!H>AkNOaXDrL&kPpZ#KmswRhtQ4!jl+!1!g}EiJqZ<_?bV"
    b"%lWYQ3sXf@d*Mzs>2}862D`q{l#F^vtwAs(V(Fc7r^}7Lrjd7slp#0MRdumal9<>AXfm@)>GkQc;csr3Gj2YdyMU9*@pd@GGw_D^"
    b"PJ>DebTfxtNWF0A*?x;v6e(S*2X){}9NsUmFd7?773cNLS(W5{R^_aQ;^W$EBCx2ts#5VcbZDz8jIiDcJ!x_^eN5G16|0-pwxqV$"
    b"2a2CKu3BdzvqH_Btn!}gj5*(XDy=Un?NHo6t9H^j@H=umPE$a2x6f=RcdSMA-^GHrR%w!UD<Yh;#rj0q3Q8U<DJVA`fOGaJD~eEC"
    b";A)dxLyAE81@o)FQc2izTFw7UsEm!2ExfTi@+=&6WXYA#RTbYS$<1b8k{Y2~)q}(_mL4eL;NRbz5`dEh^aE-lSq?yb8_QYAH@NBk"
    b"_^!Tc7F8oUxp78={&Ac;<)QX5WwysgXTv6DhuYhvt0ZjG&}W(~4HBF#gzvEwd-2*wC6X|KFzxI-R!Ke&Cy6Q9+h@(YZDJ-vp#vi3"
    b"PWT)EL9mq@d%Ff#dUPb5waK`X7B<peDrQCWdK^C#+TkKT`h=r%<Is(BcmiFsm=tkGU|}-3)yc(MLVnaiIV^1ND@i%>M#ZNW;ACH9"
    b"nYNn@Zyry+LV5Tv1cUHHn}hwPaJnx=>hz2yV`W}dF6O#SeqY@82Si-c<O|NZogrO_0=JrvNwuHoAVxHJ6+j6P`onXyqdIp#umQz1"
    b"p_cJ{@zt@1@LnFiiQ(-}rHn-$$hib!W)#<R_u3-w>S(sCAa4Ovx&nlK3gpo(Ik?p@bAygbjFNU00;dYcC>>m&*@s^iEP?_cx=umT"
    b"t-?n{d(76UDxK&~BOs%?sLYKDHcF!0Ek8$Y2&MZPTJ;$;6+18}9&)!oMU5O2aSS)2$gQ$Mf@y3R<Kquk4gu|w)_WpCNfQz7Kbw!q"
    b"{|=eR)0r7_&jFngai+G2>{aqQj!q`e^-dR+e8rFlGT1CI;U=)q#?sgUHSN&Kx6HOPVGS*S!TMZjfdLfj7RY>;KizS%qQ&w3xOD?("
    b"-7{kn<sb<WWd&Iq`~wec^siQSqpnu9u0MKm-icJJ{|m4pQJ#jcDCJ^i)kvL*QEWo;P162s7n4t3acV-BvW%wL)lZ?zuQh<vno5&F"
    b"`02Dzj6_<L+a%I8gzgr$nS)8ZY143Sc<TBt)?A__R?IkZ0q8k>TR|Cr_u>nMtdbOOA}qQpH*89!7Jfse0Tp#kT&Fz7HBp;ut$9Oq"
    b"Xfm~Hpu{lgJjMo0Y+HP+PWpt1ym<eMV{c0feId>_Pu*u+n8;hc+_wnhV|uMEte6^%j4d}KQ#5l4)fvwvwtSfnfG7JbSD<)3@$e8%"
    b"VAGXG64>y7?OodQZ*dgY^L2c#1;~w`7hWCoscJLDsi>7ekOp@EE*4c6d?LzkIn+3t<NyV?X+aZ+%?IeW?%IOHL?>@~pONY>Fsx~0"
    b"-&}8+lK#s0oJq+-dCw{l#)(A=q#F37NYHklq)d1)ZrOj!fg;Lke4G>(93q1RCZDu_Vsm>o;SsHw$_u?#T4{A?Orrl?Bja6o$ueP9"
    b"u9GYp**@-gvRjFr?Cz{+W@Ja7p*aOi)*w_w^V`d?I?2ndYVa;OS5~rNCl06|FtkCX9*@X)8;Jp<=^^jAKBNPi)#o^Cct-z1B56J)"
    b"MqZh0bnXOWAJbL<rWlA(SC48*{GB$4#<P+(V`S!-Ao$O|>|Z7WlVL6rv6a!thr2>HI}#%o|AIhb-7a-BtgdUQ;G^^Vg$kj)PRSaL"
    b"H@r2&PL?c*QkArwFtGOhJjuCFBc5xfwJxUBJpb@1mD+l_5KAg?J;Pi-I0>|yICHb3mD5~KQE0v#dc|@(HJSN}uAQZ4xhlo(PdfNP"
    b"@77+@aFpVueEV=jOZ|%OK<jwANK0Y=15;XZd`%|^#uM9O3f+zRts{W|e=DER??_B3n+$IuT%OaO2EebHoQ}tus9!$3X{@-Q5cJ3g"
    b"k**UEPBgiAfS3D1p}GtRv8eyZ*qNbx-W#A)ac)M@Il~BH7{>I38_ESXrXeH+QU1p`<f$ls;Gnzfk{-Xaf?L;UmC1OYzgnw$Sa%K("
    b"sR^{K`>X881AS;+yAK)nGFwMK)u~#+geo1QO$#96!|#g26E_G3=nhWS2F+Ur5b6j*NIrOPwwTJ9C&_2Fss~4(9RrzN88UI&mWh$F"
    b"`MX{1Vy_9}?P`SQ=9NME^??R^zW5r9DQ6o%08;@NBwqlIuwHnqDfXk<MWdQvl}Q%;B`h>qRyyT15p`E!a>#cVVnalH*}?VI5OA81"
    b"bdX{F39;s|6BPk-0~QKT`(Dn0wMs|hVYX@?UnoIMZ#T69^gaQ`QW6y1nnaaSxDC*!Rqd`E^<DHE&rm=8Z%LBXc!4c^8W$!X_pM`)"
    b"Kcnx>3JHp%lQDF2(#_PM&R2sKlFZNkprt5}F_c;1O7sD`9}w9?=cNXzJD-<IeikRP-=VXiJdL%nJEa1NBJ%{@Tu*#`0Q<hKwXr(7"
    b"?K=2E5G0Q&1G@Sp;OJd0`X7{1pyrIlf*1Oh%<XCeZVA-$;^OTBL2BYvqlt1hmBHrA<9Pd!IW@v=!7s7ciY2>xT=tstZa<A}a1{K3"
    b"m}!>RJnl6N4VLykKv6aNb1e~~h{t%9<PE6gIKZt(tYg~z_^=}?K%=qJj(fcT8OfKiy8I+ylI7T9g+lPwDE%J(()F{ZACa6`b~5)8"
    b"`*Mi^rOQxUu_OdNWq_Dhjl^G}xzSs)c(0J>trJtr5p2|2(v^!L96yPIt!*Xn&2G*}jSw|dIB&Es1Mf}M2Z4SN$%1JQ602+g7^j{q"
    b"+njdislL}PV%XmB@l4aSg<t}%^g<r-fw>c5xP7<X1umXjyVkjigP99-#l<X;gYMpl_u=DOXe`6bsi}Giabv}A>Hd<w|BjZ|>x8xF"
    b"i1jh-pjP8su{j*iL`7TtC4FUp7xO>AN5_xZXko0qt6K6X^HjF0n3Y%B$5y>L(zFc%@jE_1A<*sO8evnEZ#m~siErLwQ_CUskryO%"
    b";`lR1#4f4ob6Td#7K#viRmhu65XIf$i1Tm#&UW$~zRpvySDB;S$1<$UDc6VXnr9I@1`HK%JDi<EzQwP8r)OS-F!RuOHLAlY0DEl{"
    b"93i@S^Arse4&=3t6i3JJ*Ba$b%rsYJ$Pi*6<<wD*HIm%t|8w?H$pl^My!Mz2@_O*pkoIPcE3WAD%7hz@Is*d-NaU1t#zH%rSp`&Q"
    b"+pThX33U!f4YUUSgr{cRa;Hww@L`{>pMvZe2U(KR(n=j4`gX4VOl%A&N-P@6*lS+N53`-~zqY6sw_#$vKOHYQe0iCKpWAq_jk;W)"
    b"Z!=wrS;=T+?w!W+Y;1rS1z1ls4}Z&;n%XQt8ZkpKt6*-Gg*^a((MdADM$lp^Bu5@D@%df=L$aX|4Q|fh;bmzx>ErWvgKCEyB4Mmy"
    b"`-spcNj_@ITDwdl;(Fhc+KLvve8a`lJsoes{YPXJab#Ex!*PCxUACz$J(ZMudzYe+gsrgNbs)fP=i|hc@msUi<<)}ScSk;7ij42Z"
    b"5K}0M-$dU5eH+3F0mhjBa{ly~lm{R`Lt&I=izk0HNV9=X!AW|E1QM0}CkOouYNtmwk!=EHW&|9h!sjM;O_bCaZwz2$hC?+FnA!jM"
    b"%r?4D1Fa&98KaxVs*Z@}=k+Y(H~fFGF_a&lqs{b-RJl1OrSWPzWL}MpZR7hcS=6?DHa4+0!dRJXGjB1Oo~}(wNFihACZWlWWzzST"
    b"Tr&bZ9z5+gl<tjJz49AEllTNEiDVfI@zY4utE)Ca($Ad1YTagzKQ_X(C_|I`%sF`C_lONGzZBcexf=yq!AMMvi(CSSr>07alzwpM"
    b"p17=UxbGw`E*QO38&+yjTF7lz_V5}7Zpf4erLV-BZi79|5ybmjz~9fHQ;@R(WdIK8BWx)dU<37>RMh*{@)%<zJlN4@fNCHeKq595"
    b"i|`UsjTWMi3$?2J6?G8-!$*d7kQ%|-M)f66Gwbe5z!yo*cS8fKx$-|+VCy(2$XTbm*=9~{+kvOW8XJ+XQ(3yJwjmZX>d6627DUvB"
    b"jL%3jykVxzyK)S5)+1U6+#t|-2~hX=T!Eny2`@69*&*sk8LBGd2CT6fSIh+f7^T@Wl{7hnStxRap}Jxi4WJknzK@j>Zt+z4l%=qg"
    b"mk_qAVPs=Dgzh-n!FPiiY$MR37=3u3AkU`17!`MJQ>UH3r1>#|#;C0FWyfaTeyY8V_GVvakpD{d98->zG6LWGOxNNGlRqFvW<Mq-"
    b"d`5*yu}){DoUg}>^sKCknfQg&sJUF`xXGaew>@xgL7813?lh%@g|o{zD|u~xwB}Kn^B5h_HtG0G^Js6c2PVXjJxIBt7eSnh8~&y2"
    b"(*zR(omcs#fLmx`WW@n@qMv`&KhzIE)QoK}XP1jW?)C2lYLP@I>tBK!nlL-t12nMb9mQb<<$QBj)4;n;i=vzjXUT*+7X72?AJ@9;"
    b"k#Qt@EU0wOGBh&$so|rKBdsb|c)JGMf<|}_OZK@a!}y0vuln#T3vvbPQnD$sEtx48#xBXO*0QWY&c-8<bXi7jO!M3tXibr1%0F+a"
    b"*Cws_&}zxDF5Q1guPekUEq8E@st^k`BJG(+xo+>RX{-5vksQVxie%w;wYB-ZOqwU4yLt#z*f+92QujHhX#X}8G!5SaZ>l5)g$X1R"
    b">Nwat|ID8l@24ph7bwJjd>edgR5HP2l#Q?5*t!wdTvVq30-YB<K`l2Sl~i{=w3gbl^OCk><*Aa2{;DPm_n0Cb<uKM*vic23EZ^#y"
    b"?Cw8*UA4kuhdw;Zja0nG@oIM+GpI!h&j5XKsUZ>Xc(Ev*4@kjW4&U{<;B4XbV7!bgL%kSJrND{Glw8mKv^TSfa(*WYLa0T7sbZj|"
    b"7@CVwX>8)96NC@SzMK0BrZg)fszu{wZJBc=)qz>9^`C*DK!fDTaW>PY^Q}`{4PhavZ{oZO<4S%4{56Ub>41qRVf{-7`eojI_Q8sx"
    b"jSm8ta?!<3aaM{Tw8qN@ZTq`Iy}HGy0M?ZZlaisf(HJAVEW7-hEZK4yOUx2l;<5E6ag{q4kYFB}7GGX)cvU6L=>iw#wU{LF97oTx"
    b"w`d**!9Lh^TJ^r*_tSXvlYZ}okGik_^=ro(r_OX$w}ZL}*6ma~g42jp-fVLI05NjF2=7`ANG`8#XgOecRkoCrR!tk9;XmKF_(D#>"
    b"CZNUw+ZXm))R@Peb`U<&rY_jnDnA!@J^n7AL%A$V4)|{+B1-b%-Eiyzunrz6B(923pPGkw9A+(v(<vND;9xSc-017Q%Sq-*>Ll6g"
    b"AUc0f5gozzi4{0rT^YQ3J_Kc#k$-s}bNA%Jt7LRu-zD>37{#DfioAtCL0hMm=)4yhn3foH(sC3Ul9tCNFmsdk$R35?6^*QXw)F>F"
    b"ekRat$Yo)O5TvX{fu?50oj@J#n|R!4d9Q>i=KH1oEYCy4wG~2ILzQ4lV0b4m7)Ta21*D+V(MVep`&kJ(yHoV{y{Z}mEY)#1q~o{P"
    b"*qFza2rSt%w=xwx!}`d0)e8tz0lg&Zf~dEL<bls<Yh6u&!^d_ddUX-*8^8OQaz4uzd?QEFwy;;<HqSyf1`FO9k4nBqSG)Y?bmZb="
    b"*l67I(rKtL+=qF6CB|l#n=4J(rL-ftxEhI%M+}2%$vox9R#6|rhla<C_?MZB<sgv6q0kKqu3k!cl{~!RJ&dexJHi@08gRQDf3~E;"
    b"E9r&*dsW=fDPaP(q7zAbOuX(5q%wZi!=;AD$m$%5Eybeun703dr`pW?5hSIJb8@jaI(o~2EqgP0y?G5wmssL5f84k8gElPt9*E*l"
    b"A&ffrNRKt~chHXy!|Em|9L%Wa^6ELEfw;}A_IwCno9w+c&MpO5jL7-S^@7XOh<qakCF2?I8E#3~*TOCs85ArRC=Es_8-KsZo7%JI"
    b"%WqwhovcK~;>TIm#fIl9R@4c!%u{z?(ZA15k=af>PaDwuD$U{6XNfMQ{J$`QBni*dg!|6}35QFu$?uyG>1C%ESlj^ICpb4(AlwN}"
    b"bVn=>vl-k<HFZfLLh)d9?SYkrPvmcBR*Gd)NX<LN?D(A~0E=up?S;EvK<N-=?JdEzIBe0uXytM~{M8Xw6fb+hns<f69D!OVUC+<R"
    b"F~#J@xWTbW-_PL;@2(sK_s>)2`pZIFbaA5DQ*vJ(_fYrMwc=pLUwx8$Nfu$0ZGZgA{zy_vK{)EFaScSo)0tJYrG7dvprO7Yq`5sP"
    b"_nHLPvq_x)p)RjhcCKcZQQP_`%+Ee(t@c-5_yNRTg})mnC8%vUsvc`#B7ESOdIN6^quO~rt{+whsYc4O*6uKg#1+OST!7Z)Ui{C&"
    b">Y8ej9YEjkMJQq6MiSdQD;?0ogQ?f8Ri6>1D^{Y8XW7@>$tW<GC--oY+_iJzF<6>tz+<7wv>@|sy4teT(pUSII_hNK{%ng-r(26t"
    b"3SrFyOz=S&v&MaJoA^}j__8He<VplYtH5sc-{{e+>fB+xVJm%z!xvZ-3iFh7^*_bIa&YnrR?F)dLd`wT(Se4lvA?H=vG_*lKOOMP"
    b"n+4cQBBQ<@BrgjDLkj<QFmiSNk*KC_MKWy~mx_sb;y?MMD~k|Q5T(O4g{&7l*K?~A;G~Q>9Q%W6Lm``6A$MH1lp5cFo-?(}%B#&Y"
    b"VApR0VD(#vT>iGt%<A{pLdxaM5kaDF#406Es^|`$PCf)If7R#RnU#Q;#0Dt~QGoAJ|JUZm4B2yCS~Y4;Yi_@osj`RCt>@yOyboy-"
    b"1=-~qe@MGv8r(9!2goYbbV@bOX!s4ve@l5%O543UCiv9s-CCfZ7Nwh0=VMvKy`#i61jVUTysECYJdpOSi09gwz^s~|4uV~rb*a-7"
    b"b6&G?^!+sOp?C?~X>gj00JMFu5Zpn26kBM+UjVmU5xDH-&T6bAi3wD<o!wSzIei)a2j5@fHb>JK;TO0|75#y?$oYo>o(p<iTj04<"
    b"DOC4Mkw`u^#;ptDF(=A3z!H$kUogP2l+e60VZYlwbZCI;)9p%Omf?(9T;SJ)`~^TfFqNt1F*0>KU6)Y+N=3-Z{A(%Xq^Gr@bGZ?-"
    b"_TkprB5{?9$$+m+fl+K*5bfnFUBKQd`Z4Ea=!&IGRqlJ$neqD}EpKi@^UqM#_^>P#(8g8L4$KSf1Nu@&nTZx-?VX#CU5A+A>fBJJ"
    b"PBE@{Ku=u<K2izRQZfMZT5R$r*!E!hRul}c%Ke|R5$GmWcZyGeZm|zzbuTLX#?5{?<*K1huep-yzE<UlJz{#f0ZGOYBbLA<D8{xS"
    b"Las^o6=gfg#^g^IU)=chnw=Ry78jrl4jv9x&6$VOQsk@5P1SdV*M!oeA+T-i>W5LRho4g=Q5%4^L1GyxhBq0r%AQ0UBqFV09pY<Z"
    b"-rZuHP3kI8$r5$xlbBPg_z*xQE$dZillxu(Ig>!%Oatv>^JbsC@2s)Qa=>V)_DG)WBDaN@IJYC#x{-Qy%LN$;NFYP$e$&KXTb;qt"
    b"pibUgLZZT^p!}e%8IIv(E{QVz29wA%b>J*NH-EgU*#m{31t{K`9YH8FJZF?=TR%KY8Z!P|hmIIX5fMBQ*t!O!*x!H3fwfDG*0SU@"
    b"@1lp}zZ3%9Y#^6F1>N5`%~PB;Sj;wB1ITym5P~UzAjuJDKJyW4@#OZ~Yl^+lG+_KC+&W(j`s~{K)Sf{k=#<8&i=!Z+vV&iQ)1O91"
    b"m1k&N<m7mjS*Y@v46n^i7-I^L@r&0=ex=_(qhh3Kns7vzqXD~BBRKk8oi9*IO9w92v!l$|fRQaY=RGe^3&#(?^*w>5XTUn>iF=kP"
    b"jFbmsBMupPPlhBhrmTq17=fWy^Q=5NzZ$ryjqwG6-oyIbnHU6ykgHf<YJe1gNgLVn1VTupl(>=qP3xcM`)1as^x|_h<s1+@$6r>l"
    b"1G!=#a&^3-D3<QcwvOx@Fgb8gf#$X+EzuBl*}Q5K{&o`ui%_MEb$dJ&D>Q~{ZF2h`U6{Mjw+{>2dWosC<$2%nUl~lfvm3hwchtBx"
    b"g0M4D$ckx;rl2vWW&%J_%-QcIU>8opYkMoUE-+rP&GOCZWr&jcF(Z=htVB<@(=%McOsC=uMhqqEbDGP`BN)mI=H+jKXl;o7$`@g^"
    b"rM?_xb;0pR(OcKtHX}s~<k8#$rQdQ*W5Ryzudh^@>V~uTl=^P`md0s|RKV%R{%2XA^1d`G4&U~!)c^NP0yJ8a_xO5N<*c|pHa>Wd"
    b"NzICGMh16{|1$eeoAjQKL6<;L<FOJ{v@PC%P89jOV0{>>vB|krUv?+eG4w|S3B024+^)iCXueWuN*2UG55k+yXq^iDhNzf#+=A}{"
    b"yaAfzLwTtVE#4-3HXtjbjj0`jb`dfXDva5b61X*b%aBJPwB4yTSwyQeozmxnF|)|8_!HS!!aGl^YGV6xI$JZN?cU__*A>N<y^vM`"
    b"md497jQ6XRDsQ3J4H*co1Ux;l?*gL=U%i$_!kfrYLjG4L8OP7qR?;$o$}9e-_D9Q8ZT{hT62>7OQdnqdGBh-y-xPvC%Ky;=ZY`P&"
    b"Z5ZJ@?ocp?y}9jWG}34UTe}mXVm0#~y8&^?Us3F;Wb{t2oeu;)`9gA)Q_?!arxa$jvhba9;2L1IN#o!^PE3r-(ul%OJtyj<@ff0V"
    b"w>>4c_%`bgf&);Nyi4Ci=Vc2C1upb-X-htTn%}masFN((-AB7tX*t#(>}6}ujPy*nD^8YM?56ZW$Lh5K)y$p(_vw^NS{0hWvW{rM"
    b"!f{e0r$!WV9Oyx771a>av?Ua-!F^w9#qd~(<2aTE;La_|Fd+lcQX%Wn_XTzcY7~(!6V4XJB*vw^cO#!Tx_9K0zr(R>99+{)RrH&I"
    b"_*H>7-dYlLnP`^YJ0BRgGH#ndPLwhqH+MKKE)HBcDickY#cdjCPqK=Gzqm+lCWSiR@<NU`+h8A`<jlp;U~YLo%;iCMblw*XGyMg9"
    b"f0W})s1GX4n~i;gn#Syaqx<}&6Wz0eUE44gYv#`ky+B4y;@<<IX@YA|v}sO-mrKx{O!|$xHz7yfat5VFz`yNpD8#s9S39gM`QkSZ"
    b"rJZk$#EnTqv?ngQ*@Xj-LvvC~Pz61_9~e=OX*D?=(9Y=#f*XsmPvB*Ibg$+(Z8aBM7J3wc(-fU?3YK|+H2*IT%|j&&;o~F3x5|y8"
    b"CNOT~?a3%Pt(*O9&UW~!BZrbhB_a*w3ezW5a%2woIrf0ba8a=)(o8}pTDOOi@?xqg8jR8Xy(<23ro}i+y>eh?diAo5q`G{a{5%BQ"
    b"_Erf#w+i%*zzE3~N{TAUEmMZ+z!H(wa`53`u(4e&{?;li4bmtUFzBp~%sKvHPLHbE0sdwrH`eAtMPE>8u&_J2KrcS4P*!rh8q^g*"
    b"3QBKzjgbtzX<e$-Pyqi%pQM?4d4#|N4AKwUzx6SK1Eem2+%@jmuut57an!!nqh{4oii>)w($6E!?-iP<*|enP92=@$h)dG_;J8g|"
    b"z{D5e*8)X*5l6q3y49n4wp5h1i}X)NDv;4}D!pAyta`#`WL+9;gZAPzr5wjI8i{A9jthz)DzT4;^9pe?opw4uUOA&z_-Sakp(~sV"
    b"+@X3xp;G%gc94pcw&OX4HIiA@bFkJAO+3Mv0i}${8P~@`;WREP-!S&ip-qOJGHuIVZI$iVBIpU#R-p)~z}fJo9TuSVH=$48-8n<x"
    b"WXq=O<pr@k@IeAmM34uz(y-csts57-3QV}-$qmP)tTWuns5n6Vk-l+-yf7^31H`B8d5;tM8IdKBKRhxYP}=K^^}cjl@Qg$hCRVZ7"
    b"f_T&?VUQ>6U~L`33AgrvE2mQKZ{*(Ck)kOOu78?D0T-+Tct_vS@Xg5W3?trKYsq$Ly`A-LD7Q8IKRTiTJDb08cn57-RN;XboO6qk"
    b"gw7@uS?r0`Gh4+dY<;szqX|A`6c_Mt7{#&4;v%m-ToDC|K@F$o8lMDUkYw^|49l^VrU=0?tNUrrJt+6_#UXtEOTkHnQct8CWo>p;"
    b"1VL3e^`FORm+#BFK^)S7kvu<jgRF0;;4*UJX1p4c^`YiCc(Xf3LEI;9N3yqAQQVCyy5o4ioZbk@>s}#EcSimoHe_i60we?hyRCL*"
    b"VGT|O%PeVQaeP=pQMm$-pl^&<u(nURYUU=iH~4!b?1^Wh>|q#T|4C>AV2bFAUq}OTuR;R@Fm)3jKFQ6qV=s^xou}{MVzS11=mmYL"
    b"R#iBjN2U@va}L*SC5+?Rv*=mT{0JEV19&Z?O>}5Nr$K~==n2{l^yuD$Qg4@M87{&!i<>)_tAPF)0+gx1YcKtJ3I)oT#Irm}AC$`i"
    b"fdA0h^oT|)k~X2B{~P-$4^jdURb0#{JKP!Nq(X_b0%)m~4heenoT3jMn2Y&TzAwSYU87^E?+bS<iv`q5R<&h*C^XuGauLtaq1b!b"
    b"pbvSZIaoXvJVpD)mMEjQPiUl~0&BO+0I;bxEcO@~wNHqnKX%og2GcC(Vw){54<|`daR5XX9})>>c);8rJt2p3f>bf+GvDjOBrSUz"
    b"gQk6;>Ca92#-`j4%%I?|2kix3PmsP@nQ?O-E#ywL*#iIyni~wvA#*WTbo6g-qUC-j>86-yHF!wFmZeQOl$oXDUL)BC1G6Gk7Q1<R"
    b"NUsxXd6=EVljaohuh6L3b=q)M5o1#!2?e1pt}X(a+GHHEJ1R*L!(qn<0U}PcB<G5iMOfOHR``b6ER;T|uv>k07#Ej(uemtwQ)ad_"
    b"UQ<GZvHAGDjsPfmawJEA<FXxNP7YoJB1kTEB-OB83BshlDCeNjWj;*u;!yvcO#9YeN+?vZ*OKgIX9jSaU)G>((`%Q0A!DB~dS;Oq"
    b"sLQEeDC&pFcRxMuJZJDSebf)Zvi5nmMqh)6YzC^jmTLYIVuRbY_QY=<p;;*NV4-0K#Gm>+)RZmE@taJYHBCGl(1wL**ZV*nfX;Sa"
    b"qK`tj)TEvwN)}sqV`}i@lkPU9ep$GM2ZQ71ZHw3tR-b~%@aLeIg2%Bs7q<rl28|S{R*HS|1D>7{^#7aK!#TW#7piMzv?$)aB9~cM"
    b"V{eK~ZjXXQz&#_viw_xf8@JvTHYR9YkPZmI!9K5+J#I!7eibEL$!#b{BctLX0)@<6Fag`P00#QRBNd6Um#-B_C6m%v%hw>Qb|6}X"
    b"eBPTe(C{j5$A+VBY?-$ubWjn?V_p&;8?kEfLneS4r4Fl!up@yF7Vxc4uul9UfR>aZqx(f5aiTIX9+x0mq;Z<OZ0o3&vFQskyVn)~"
    b"pOsG<tK0R{gE7hfFdyB|Tp<Vfo-iF{rq!OltuVL9hLBujKNz=ofdrv$K_6UIQt2;jZp}WNnM(Z1%$z1p{ZkHRyTE@fsmtR=CO>$L"
    b"!GJBs+L)>G#>|qsCi|T*z!Jl{yuAz0XD&$k?&J;_vQ^svUY;SVroIA^aM{e-OK%5Ayxwh6+cF9+zZtzZ`y}xCI)n*pJs|48!3;UI"
    b"ju@a6UJfwZ|J(PfpNGvfo`EcUFKc}nBUB47ByM%lv6PPZYZ!?Z_>s{ARIeyg;&Xq`v?zl+TCLgWzZs;X^b7;T#~oAUJLvWL_bz<m"
    b"sQ)4mrV5a0*{Qz4KMDiT(58uFjS;SGI6=X7E<Nnz%o*r=9D09L0dBRbIuE*SS9q#AG=|cO(vOE%6VccFf(9uT*O2NITnGU@m|{0b"
    b"@j$s;4vzQ~+4t#s*CXZ!-B0@fzS4!|B*xCAV5#X;$~sMZd?ozi$a~JnKDkM$_!;Fgkc|f2eM2=;%Y^$0oGdMn`nNok=pUR!qaxal"
    b"mV?WO9BA&x(@@A+MuUOJA3G*RGT18AcYy(8NLWVLT;g1|Eh0hKC8|1Q_6o$^hAPivIhH_@eQ?9q-h+~ZI0SYCeO11LZS>DeslKo0"
    b"A5<dfWGqRqKcC>zb_CW)JlyKo_81-Lb_xYFYUik>&T#he@>1P@Rl=Yxkx6VYbxS?GA@7hX4jrtvH~z(DMYgcMi^(FEvgB?ks^Pnp"
    b"@W5{+P$6JFJ6PL2qXSFZft}dH{Tz7qYa{mn+^wYn&p7VV$Lla#=}H&0crIHqrEZRDgPskDg<qG6Rrnw>EeTHm9=`v4uDiicdF2Ev"
    b"a8oLO{F=ChPM<vbaP&k9<6z50@rD{Yp7JX$CL_g|ux1BOs?l!L*9ZTFS8PT_ibQqu#ej82+hD3{8B#ie30Vt1m_2u}3i59}fUe*w"
    b"sP99dwg|gcXc=ls?M@S4!NwL9u1rFU6cs6YJVfP`Qt&cO3#Di)VQ!rn(4&z=x2H(5y4G0+UNZx1Q1z6cx>6g2lR9O3hK+QC_NQ@F"
    b"+aQXbMgb2sEJ?R?ZhOQCi{MY3b4#0k3|=(;cA5h%22w#8;k;vow%bR2CY1l&Au|+besjKfbfE=)71z(X^mDewna*L0zySP^yJP4K"
    b"pRU6+s7+5<99>|#Y&XUy_&d*M&;EjbUOidKmd!L`UU}=wY>c%3wnS3F?Ju4PYB8Tf;q1{RC>IL{Xl^+T`TV4Da0)v-YY!RVY+=!`"
    b"<7{d|i_@we>%fLf5w1QxJH)%aup|YKI>`^TkOjE13ocuH<Yas77Y*6r^he~H6L0*CLEZ_ljqW{&MKSIsIv0T8_Y$U^6okMskG_4~"
    b"53@gjK)W52m**zTJ;)fV%T%qTrgm)Ah2uNS^dWA`ngq|T<04v-f5QuIbHZz<t`k~meOMHb2-+dzzDrTb=&(xtA9qITY{h!`_s#`i"
    b"yI-atJ_flr8#fF)w?@3UX5{pVP2DX2$&iW@RkY)&z{qfzbAXd%eoyn3qvmp2$Xf%DJ*LU(P}=s>_{ZSe!8t})0+nb~hX)|pNO++W"
    b"zKy{Q%H*SWi}g7(m}Si2vcj-QHYEZuJSu4i)a|nV<i~q**ZBlyq8{vjGauIZ`U7XRXX3ujX#Tqj{hw^<W}T__H~J{DF~c;L{kjH8"
    b"z7bvOki|KSrVRHWwCX>(|1*@YvS2xl*naewlQ9f8=c+ytD-PlEFG@JIhZmq|ggxn)K_Nh^980_*-V&+jIhVR6q7mjUyoaXEnl-u~"
    b"4VW#Q)sx9B4%FN|$4^izGJ;b{{>Cc*a;skgx6llU9Z9T9#4=Np+!=FCwXw3JRKe$T@k2YR)>DIrwLOug6rnaC%b?4;bFCTt4Pv84"
    b"eX?38j^lW9&)oGE$Fc|jdNt>x1*8*%k9*2r&Ssk(nZ&BWzMfVr&fmn_8W>|Eh*4j#kW^qw8_D$*FishTs+2<H-qW}rjX<)<kcT00"
    b"3F(T@J+5JoCJ#k{30hj4$Me27Kyy!cWGhte97`Nb22%#Z``^Rk_zw7~ZcDuN!H3@hxV*|$1}X4zG)!i_%gBfyBDbPD$XU5s!yi&0"
    b"2#?GW-jSgEX(PRNL$1i%9Ic^@-1q8HZqCXQJu=dTF`NnALKP^GDKjfV2{Y#suYP7ShtGg)1k^pfx-@UKUA7y;qxQzj3phZJ+Al@U"
    b"<~Q|*Xb`=W<brzNo&1fEHonXZ8?m<E)ENRhE}JYgs0{+qwZXJeOC%C#$v=(bjvi>Em)12x+yVIR0yt2KQ$*kl$*sN4(zq?wrQL3p"
    b"k;h@$IEg~I;gSzB)WUW~N=^uBo{p7SPH0Qkr0ITNhL=Fb4j|UmLz{|~3F|=pI2JM}X?(^3k0`1zF!=Vv`~FTfiXWEj7dS4V6y$o|"
    b"a7@X#!=b4x4ENRHsq2z_dcxNf&H+0T$1*L#?(Y`tcoamre=FC*cnDI9M#RCb=B|JdRGI0fJ&b&;NrfP;+L-U`L+Tk)j*`V(d|yj#"
    b"Iu*6R3n)|mOxs4yfw2YkZ||Vk9prI#E_nOJJ9fD{XE~eR*K>qJKFG+($ygBr8QR~|V=V+$D%EW`RMCqYR7MDI?jU%CT9bArPJb~e"
    b"_&V<sM`4MZ>6rzR-X1AB@0So-#y~_}GAM=kgz~}g@V&Yt0dvZ?c0(9{;T06#G^+=HGS6&L&Q*g_*81%s<El;e&0ziaj2P;IB%T2^"
    b"9r@$C{3XBh#ywkaPQnO2-1qhmn3|ajZc1tI-Hcee`s<`m{{yx61ZXBn1Cve)FQ=B7RdBkXD7<2w|Kz_<*fH90*6s<02Z!c?0hfw)"
    b"Iio@4i;&DPGu$GGCM8nY8Dz@-x3Ck=m1s4kjk{dqEx1x=zXd(3YoGF*L)OfpZvhWM9xyWe1Hkbpwekd4O&68MpYfJwlC>gBhL@7T"
    b"!K~Pf;HT51)M7=SSdkQCl-own5Qc1z7b<tX50;dQa3|~U@cHvNfIQJU`1idv8M~N3u^zoyKc7en@$GE?*Js{uhf0vEM5qeO3UQ*N"
    b"rahTA#qRHi=5f(W)&~k1e8U!OH6<(0=$O%=AbI?#+DmIPQr_2{URdXu!!Oi?m<{W?`2a8Ox@=D;p|+I2xZHsn0Fpd%leCV~@~WgF"
    b"vkH!X^v4Zlcr71fayGtHn9EEnj+$k%Xqo-*+j^=6|7&Z;Zn6^Z2i}y7@fYml>?Pmjj+p$$>m6ilW7HPq-s+2mN;kopTDaL3qln%W"
    b"Rktvo5B>!%X;MllGC_R2>(tMK=c!mO&4~Aq6DB-v39+7$dWtcd)pi;%8VNx)&&?46*5N{r&H!kKKC<>*$#1fc{sHkC^7aLUm_xZc"
    b"Y?TwN#+)ZDpOJZ1S>^$E5j&Bj<c(S+T|5+2^7~_%?jHoUUm(B?v9-wlzNmZK+D#~UFB0l=S`%QN{yPN!hv<J;Rq0yV)9@i`t>hsJ"
    b"#|e5&Eu@6CR^N~<YRz}xvJSZj>SkRrL(xgo2cLy{8}HyJfwjb2eB6?+C8+J}I>m!oDKK%kAF|+v4$6jA==>No6d5a_aa!nA-+e&n"
    b"2C(MNAc+n88s$Nai3>GJ_@12Ia3XV6$0p`KAb|b<06fM(T|fz#Wi3-<0di4V+=)x>$rc3jPlY}$8PVx)=#9OlyW8X?oX+6J5O)mK"
    b"Z04nfaY5Vi#Mld_2hjsxJYkLb2jHwbh(hN<v9lUO#0$%QLHaD&JOSRH;ES-H<h_wQwHa!7V&KLQu9%6X_C=>WGJkGXZT@W<EjDpT"
    b"tXkzC-N>**e62t97zLF@(j2|P(-G7fra#?5RLysg?mb+$0T1Zmz}Y$&JAF`S0AgMH=v$9^@YK@&V$iL7eMbDc+U(*aKXQ9%7B&_U"
    b"l6murX4I+`)ofyIJs1s+$;-chBC|WZCChsT(^_J{g~?p&u>I?s@WTclm(4Fg&Vub1oTO?I&&LPBZqzHG###Iv_J-BD$Jc#ewEIRk"
    b"N!J|2kAPazeVIK2%JRpkA(G*OxH50@hX;hFH~%n`H_&M)c!dl9tA9q9w8JxkTzc~dHoFAelIqCB9R(?70MoMm+;PD<1r{0uy$RmF"
    b"?MD5Mmguyt_p7s2K#+GedN{BCaV&!|X0~UWhbA0O@SmezKJ0Ld?!k($6a>(bY@;<2sGA*+I3oZ*DQ>BKTrF~rE+lPCt`A{{v~pCp"
    b"hkTXk#jm2ki{`IM#y%$XaN74dk1Ok38-K=|3P+giW{rAmVtF|+vqOa<)u$v8WJcGnY)pp&M2Y00jwENSK=k0>NT#JifM>R5MHcSX"
    b"8)K_+EN8V&S0%FfGRXHs2U3WywwS*Amp&&WY$-)nlSUP9c{T`&ZQiiwKc#E7H5gced%3;h?!Rm){eUV>=s%eHh-u26BZG<tyo*h3"
    b"iV^+|x&?-3hna8nwM+e#SU($gVG8D-l6ZGJCULydMfU_!>{Y8)6DR%Nq8UODX|mqk4!zD5uW49#DvM^O|1O0v1m__G&~KC>N-?<A"
    b"QOazEVbbX|u<^Y<%JKN?N6$c4<z=o$v~t};;xN^-%?XW^N1=k|7K38(6s}?*M80ifv`busX58WjSe%{uoy(|?6EdDra&Q)d#%llZ"
    b"ICCPOOBi4U^R<FYM2ZeST~!T6O_S$;Xy=|V(*Jw_kWqoUR`d5EW%pn_0N{pn(#iJT2R!4%1$US*eed;NhM%#1WKC1XUMT0p5lql9"
    b"Wws~QBF>xu4yy|P@Sew4xlC#Ri`^d?J_R0Hq>psj-I+a@uiCy3)`S#Xtmqx5-e6k~{N&-10CHul-5H<AlYb=@{5u~|ePsrIUMnCv"
    b"NY_+WSxiZaUMgap@8|2bMp#P>q(zJ+tp-EV!O+q8cR0i5aIXMa;CQf%P)QE>BBOK<=oUB<!(qsbm~90}X@YYp8DDI@d*fK_HBY>@"
    b"uvzSZC>cJQUUcIQCY6COQ3-qOj)=v`9)+9GQLE<<xA{gTjFpcuftzqyep_mHCq3G-LBWtmo$F+Ig!4*v>JF1$O{Ian_&a}^=`X#0"
    b"Fs4>zLiO%5@)x}VMz<xZUsNri@X2Gvri8SK=^tMD?ti2*wMD}+B}Ei;l?WjSC+9t*U!<^(=oknb;dOTY3jKKI2S0rPEF8qHBps?}"
    b"tlJB5O~u}px3r$d2MDq76rF&-@gb8N9H^GGt<(Hj2wT_B^kSH+F#d;Hz9R?Rb0j;(Xvq0Vq713Lj1eGfM`{>t|LAC77Oj5ICx*5@"
    b"m6_8}3t$DLF!Qk+xGMjEd7hTqA;_~g+k86rN+Npy%bN{(<U{k|5d@AU7%ar7i@Wc)#!#Odxw}6`j!?#Ja9P$<#1KyhpdRt9*3Q^x"
    b"evDNzqxaO6t%w&|qMiWbcGSe+i+wPs;E+o=jCwr_yi_G|QEpR%BAk1J=oL)KQA9y9a_}F%BjSMl?J6XcTa+8c{(WN^#ZQ~=0JnDg"
    b"VXhMa2kC55yn%GOX|goznr>r?`fKAgdl<wKmd*)XhUe>(wuLdVhK7Tm?}lQ6pOF*t3wGLZFw)=*Iu~0f*=5@WKA7yo{<1H#;};#G"
    b"1p?vW_+U1=bws&o!t(k8+~~ZT;DMtFA{(mc2<YRP8YG6?@p!)sZyh^D()ejZm^7@<{PKJ{U3kswB>dg4NBRoAg!rlB&c27ohacbg"
    b"U4K4nTTm!a9=1xZd=|8?!1VIOo0@xfb3$<>;WmqEZl@-PyQ*e~3uqG%ikzi9Ag+iVExe{{Y}Y<i43YudoAn1jPvJ|Gq-9^PzJX&N"
    b"UPvU?3i-+k&(-6WIYhpLsYKDoa&1L)S^Xf+PsA-J3>5><7FCryC^_Ex{AbZmm!I_(@l~ml_F0t1^$}~(Wpa~1PmkTb@4goRFCilP"
    b"hcGeqFI`{IJ`5kn$;ad%Qx+ENF@K%r2D5?m_P-cIDZK1!n6VRi6fN+yEFY87%@6`&IMHqfoGP{_5@JFjO`)cb-Kf+|fg112B{#7N"
    b"wEpGSMgr#IM!`tQJ<NDX9)3r({%*QFkE|?$v(4I(iREdFJ<%v>M2Ynrafb5p)@K)8tb<aTd0>Y!3`f`NlD-#J^{orwq{(P=nWfn&"
    b"xl330hP2#Woxqz%;M(qfvvT!py<A3EcwV?eTaw`@Bf~OZ)V%RP*1%C|0#AG_rAaCl(E~b7R{gY8i;RtzXV6IBVcYM|@%H)!tkL&V"
    b"XSZ{(KC1I%T`7B8Y<8s41hVn8W*Y@kpmJh}<RJyi$DjSnH2p>`&V?Ohtg)isrsfu<S;Q{Hur`hg2x`UM5?74q+>K%zj}>+0!ZjoQ"
    b"K|b>UNY}jg7LrWrUZ*uM<tfF2HYzt65NuPAM`<j(fF#`?R*6TaudyEndoWAjHSGaUk6d*E1L8g<u`7{XxS6^#t8hbus@wTp$-$`C"
    b"6*2!wn7Ary7ZF!RtXA&#9$sCv#Ul7Dky)|++j<6<Dgy9`xWm_oz}r(Bl|iejY<8azYB|-_<Gt`lgn62Iwo(`+BOa?|Rfw|j+5@{!"
    b"lx!{X_K3l%i}OWaEX_a{=#umwiHD?gl~Cy{q@GJ24f2v}eeHS6?q0nU_uPpmmxr65l+qjyl2_i)tY!jIHP2&gIF<C-!ae;1bp_h-"
    b"AK<f)mWW#vcRg1i;CqWMYW|b`OYlk>0re|SRf<Tec?DO2y**%Xj-v5E<HE~GrX%O!5^OsB^h!p*2Qu206-nl@Pm!6e?T|EX%^k6N"
    b"SU<BP1_Pc{9w=;+LX+)3x926Jz`>Cu`2Re}a(7`Uj3*|y4A5I*+Iw^iH~tiEh>Cqjj{Nnj?wVM3Y|hN}Z}=^_n{S181Vf;g`w%2y"
    b"yo0arRGvE=FE}6b4T6x;LK8v9Z9Ey4d<xz12nT4it>M1e0=73{<X!ZIKW?Ux&E=uoE@tWII67(DCU{4+PeO!b6R!T<S>D7mqg=%V"
    b"O|uyAw*)ICpp!H1tfDpK3_q5RFr}8J?h?#sn|Oyt2)__+J&YCw78z3%BaU=qf@^CGmB@}~RL44r@ls9vD28m=x;Ab^fNplFjYf$N"
    b"i2x>H%%&>I+9tP$9nJ}1z`B3QO5e(j`fOc91rW1lAyT*2)OJM&Z0b;7vzJdGO%y}b!Z{XvMCUoLG;KF;BB_}?8@kDCF^0#=5dj(o"
    b"0*WJKCTm1P!ID=G_}_sftOr~rsi1KRs=+MPAtY5K%Kc)nhM-0^5qeY5Xrv0po=*8Io{#t)=z2q7<3M=%g#-(PYutc$<*W-ZVpt?C"
    b"%oO@o-}vF%31i8AYZ!&h06@$A2?1{YO1L>sTP;k?`PDi3;Y0NsTBhC9GmU3Zzs@5Dsu<z7k*B!u&;PRKqGxnLK25Y=*flfCSsQ?M"
    b"$EvQ65A9><^5=ms!mGL<(=50wg#B=AC$gH5Uvm&8;3T=%ct?o(qf;v>`4aK(02S)jbyaVeaZrw(9CM82@^!N*j4c4lE}TWfM4?nX"
    b"5)70F-YU_yAxz@nKB$re+7BE(w5VA8YV_NPDM40~!_jruDM6`yLmu34S#O-^V-0olq%LUIF@Oajh{_#iLSQdt-6-iB4PfIQx#QNG"
    b"r(pFPb9?tS7=WvZueTm_chGKf5nP3E<&AZy81<c#d#v=r>PkvF&#swU)Muk$Hv8vRD|1NLlwYgUAZBoImh8WOfNR&b-aqejxCoE6"
    b"MS?b{Zi*!+X9L}&K?o$+(o>c{>>DI?_tnnCrr*a!{&9Rr;UmNR%dOdA|D^5kx&;WMgQ(?Yq6d0BXluIS;ST88Jk|!Grhn%+YfW{)"
    b"HjmeTN2CDcg8iX5JaMVg9PlEuo2OIJhavp4KkUmnyIL}LD+#?<r(kK&tI0lI?3pX~Zjm7pLVAzp%u>7E^GEH%l2OcT{S8vL@k}0="
    b"@)%dw8hZ;)bw+B`D4d`I2GCXEUnfIOfmW~Pi`!VAa)7D#E7i2TWtq0Z?g!%@BkqLnx!@4`%b{$Kw?x9!R1&mO3{mI}@W+&6p0`sU"
    b";i8pS)O|4h2urMCjM_B5#{<ftAcoVhPe6RTVdNE%DR?_Pf(8@%$vvofAW8%6vatY~*6H_HRb>jyCmvNiJwwI#>+BNY%f)rohG|kJ"
    b"&b@<IA|>l#MgrJW)2UW-%Bn4szKeR=sECzF{sxK9uF$QpmM<nXHe*TV%~9Xu&*e&+zGleBQ2(P=nP!jy(0k*q^jE{<E^wes=G)tc"
    b"7X45MtuiORti($5V_nxC-Wf=c_O9Tyc%Hz&$UD<vck+OBmDx`^FaTCaWLSPs6#eCB<k8fOy?qXWdb4yhaF9B9wvs@Ln?-t6&>oyy"
    b"VDdp-FQ0$$fob7}G;|u2s6Eai0<gAJ^oz2Q81|muAO9lwl&Ahcf`2Hjw#97@h`#b5)Td1oG5;Nm5tk@W=@cweKWcOVF9e{5NxR`p"
    b"uDJ56!zJ00PNdhl((JqB5==iKf4h%Ok&_#4(SDT2?L$0fs{vnHe;jH)8u8L7@c9Cl)-QLSQPxhZKgHs4x!mQo;3%@7vI$#(IiFcn"
    b"3ECtpJh9ft=xYD-*H#E<|3R-3FdykLK5*1XJUZK-K%@wfTzf|(9UBxS84S`@n!EUg?%*>yNF)#GO&h+v?kP`C0PB%IgT28rfR9S#"
    b"6WVrZw7SS}!r8SrnG-{;h|DlfIztRhWa?)Vs<4Rf;rblL?npiLaoILr%Ba`d1y3~2Pck(X3_@aArLaO=70$%5WF)+3+fTql<*tL8"
    b"@pADDRImJJh4Q7Sb-BaLCohghZ}mNgnyjTZxW}q{iHk{?wjNJ6PuzPvviF-u27ig268!Xod#l^F3L;7`sy7wP^6w15frtB>A2*h="
    b"3j0d=Ll7UYS$Qp3YU||d&yi?C*@cd|!WN$TMxS~Bws^6WadmFPMP+P;)UrW1V}Tn_)C2<iTETrKZ%H45{7s7~gfPVn<@e5!i~~8j"
    b"l6`qvme85b!32FI96VNn9XxnfXotl-5HWX>SA~bR^#GFKdper9Q06=`-Nx5`67){v==r*e$-7?U^B~)@fY@!VsgDv?$%&(c?qb7~"
    b"bBZd;a93Tnu%Few*{?q27gSGGN)!hEkH>Su-w2aCX4v-Mf6MpjlV`Br^-r@_k9OM)35Oe`;F@)sk&VR%EZWN0B&%Zi+IOBg=3}<>"
    b"W0I$WmjT6Y_c#tv`|4*FLkoSUi<XL9KtCZMZ13IbJm9@oD>PQLHuFkXm727-f9R%ZpyPFLT>;=?7%3c>|MgFN@7m5bpRO?>Tw4c3"
    b"iJXdzn|9XUvuVL?i&rCW#O+ZmDH>hfVWo>{HTwn~E+@m(tKVhrTH^%JUiZ&E)7}LPoYz(11Dj05$kdk=c4GF6;@d|$K&upDwNjO}"
    b"#o82rBsLCy9lE0^>hA|(1sKb7<!sJ~DjDk4CWW`aW3b+*M4Npn`EHYVB}9t`hEh^(kA>5uH+yh>u{Nw<>83gibPz(tx3s)}A$`=g"
    b"dnx+?e?%CIf~L)dRymq)g5SljlI_vNuAgk}uYWnSc?SG9#(GEn1k-MC@VGpa72O(jIjuKKFm8A)wWAtgAA4DDJERt%B>!#K?v&4-"
    b"yiCNyh-fHeV5XTi8o=0q$czKBLiR_|7MA4P)uWS>{pDC>(rS60tSPp99=}K>jrazL*z8E5(LMBzirEOjG)vhTKZ28$O|1SMiyW%d"
    b"VKVt@KYF1KPAMqWf8rAKGd2NYrX8wIGZ@LLanfcXu|xKGk-q))YC(fbW19m;F)Fitw7AHzW$A4`|8cgAecjhCqY9MAIbyx-W%+bZ"
    b">zNLerZ_^g;dE|>uI`pzsfpuPgcGmeIYcywqBxr~1j{TrvNYTn%y_sgXb3l*qijd+eV}ynd<$}8d)Qd3G-=gDaAOUe;LYqM<*Jg8"
    b"?WQ-GX^`yD4M-NK3S54=k>l<eO3ocDbOwjLJKMn-KFcQNJIngPs6Rd49(~DoqXsh39Mgxfbd}UHJ`onZ5CTerJhdN+;6h}bfpgw6"
    b"?#uXAeM>>vKFx941=!!zrR`Y+#CvXhXv%e^ipfxb%C;{_+nAqr7tNw_1pSNzLfn9{6A$POtfvZqL2YrkRo#677#SZzmO(>*Z>w?I"
    b"={KWPXQ%hr*(;%X3rZGHCK;V)YDE!$YCr63_y5M)tl+E7f+_xlbBN_9Xn>C+LY#v=_(2ZuNgrKNJgi7#p($%xEO+vYc$`E|w{?xQ"
    b"J`l-8F{~`8%_0i%@6uu`u8Ez}u70f^jFWHgN8i+`MHyb$I1qoyuH6;Y<WOhRO0aHf^!r7H5`!C=SB$Nc?;bpv<B=C{UWw~3Ob`lS"
    b"Wt&%GM1JsEb#++nDpZ?RM}luMJS&y8+gd;!c+o}}t?IX(keH1JSkK)!pD{U_h3CQ9h{}BQ-}X>|A3j6kn}3;Kk?bBe>Z_Oo*0*`)"
    b"7|P%Ib<mf`AyWgT(Q98KDI6m@G2_m>L>%C>m)RisvSWMw>+q@(<sebKYMd~QBeh_6b8=efnVjaeFYGSNuup}jiXPL$wAeWG4GY#G"
    b"LZ=zsd7vjN%G#XJUQ@k@M(Ix4RR}_i*39M7xJTUZ^IrD*Td!WTsfJLOh5KKe7MkurTr&I${dqBlkr4(Vzb}lr%D2)Vs4TM06t)Tv"
    b"&n>z<ITlHDwNP;{fh0iowTA+XMV`u*wN(SWSSc?H2>$ps$CobAUWpHyWajL~h`#%iX3;>Rae6w|Axq*003#Xi2ER^CykpVy(WYWq"
    b"cwj<#@Y7!zQM;(Fu2y_x73Nu_ME)WWvxE-u<rdLzdROInqN*-XvOCe&TpCXCad`Eo;qMbpB3_885N9%vhv41>W@-Z7kX&ClO=0g@"
    b"-)LkjNY91Y1G~KHR@U`WKgwz!h{#3Eq*|v7cBIURBlv<WD4B|&{2&EZB#SW^nXU>j$r?H9<_#Yk`#vE05S;krGD%M9O$1bBa3R-y"
    b"y$V9hrrasS6Q{R&{|S++H|Sm2yO(qrjA|X&&rbHeQnD(5ivhXZxe)noYt<vGWA}d`C*LO`AvDw+JZE88j7O_^C(o7$$`)_<3-$ec"
    b"G*e3V#O?M}z<j>}Z$<3oW^^TDo_Wm}`}rd3Z{Yz$km!r6B0KA6Z1v4uq{sg1&74C2t})bv`R65le$NGVR5<y~o>5IhN7HVJ$PA5>"
    b"KE?n1n7V7RgC%Izx1f7uF^H%s>?>?rph}W8>FphNt>6n!^!xI&uqr>z844C>@t|GF>w>und!yt#1@+}k#4evfohNNJ*u-LoTf7>K"
    b"l(H|5wD|MWK`IA=eTDg_#AXz7hcjio(;kwa_a;h7Y-8~8ioRZ$Yz2iamMj~o<JR$_t4^;l(Z7k&M|lDPuW$?VpBS6*q>V33oy1B2"
    b"H;Y`Iv`DkFo*_QyF^N6}NL7kB&g&Y+PhfKgy$y!36y69{4|EWBfL32};&+y7bQ&<dFI7Bv6{a9c9z-T!d-wU6SGre8$oYJ@MO}qR"
    b">!xmzLb=J#kUI8EN0d~Uue-VcBSMdn&c1<(H2_fXX8#ump({y(LV$?w46>@K8IV^r$C2%y!5qc3IhP3_Ll;O8Qit}RxQfoxiLJk<"
    b"2%7KI%opGPwY+BmUhG7>ED55FYiLp5pgrO0Kki7TcLHtP01!=j_PNs#mZoNOPD`u|PLpyBFgfpNnw57?^5<}UiM(t)RFmvR2sc=O"
    b"PD94aA|kn*2>LvAVW=AkKV?qq+btlhsbBD8%XeHZ=+O;V56~H(InD@-1>J(G^uYLE!=EvR)Gp8nj;h<!HS}4A(@@*42uoXQGm?_Q"
    b"*^H;WQM^G?UD9K~P5TQyfm@F`pkzt0)|vS0vRp+%=p>b*j~roR>$+h!$@(&CH-G|uBB^`^?%4f?snJfANAFewV!pZita|?N+wjSe"
    b"?R!j~9K0;kWg=Y48iX6?6of^99S2J7$DN~sGQn>-6u>4m;6r;AvY3NQNcx-_m5^{(k~Q9Y9^z>J3^{xR>VfX)hjEf<_v%Yi43P78"
    b"7+#_tARK}tj#`=_l&Ut>Kzq#>p7_E|nfzU=#YSd<WiWM$)sVqb68P#Y3=WyTtIawaD&Z{of+*;@S^+edV*oPa<CmVhUt!w*z-qyK"
    b"wJ42N>fKns)yunS^B#6z*JX5qDzx<BoI9YDhp1(j)VV6^vdm!uENITNai9sM^l*h~`=cw!Jdh+=XSQx3l~MVtLSEM+K9VIf4sD~1"
    b"P31*=k~460F#8v?oJ{0H!pMV}aq&2s11ED7)~CIZU7(-8F&kYmAZKrH!!rQmVf_)M%l)C5xf=++VO|%Vt{zc^Ezy^x<SQ3uu?Rx7"
    b"S0(7l&nvXslsfKEfO?bFXhM@zB2EC1wxPeA&T;VDuRcKEyj`yRk7s>a`R<TASg_C3rh!L(jR_8h+5KKnt;o#ng;c@xo!MS^*Aq$^"
    b"lioB9b>7TBc^b5rsq)l6O*Qw*OI9)$VvZyEGc3v4Xocs_#*%9go8We7|KtV@!Diq;<}B(du}y48Z{r1(IUH)24gdp*%%eW`WVIVY"
    b"Vk?UfH!c73_eW37jA~hSDKfEN?v;pb)0!)9W6cBYlA2YjgK95Ols`@*(MCZ!><rK+zpShRD1WOT^zbJ4X->I`OyqCN2o1qfe!dP`"
    b"=W~x$LrMEjf2+ACe41k(F+u0&kiTvTy+Qc&(O8Vp3(?OqW@pYaJW(F%>^RM>cbYhlk?)H<<gOh?FFly?h?eT4kbkQiY~`Jbg!X#M"
    b"Q2tS$cSbU)j)s><5(>-gY^PKSicsj+bjV=azS2qf5BD4v&I)^GNh|wlIdC97xW2a#^vRHu<#>2~$#T!E2#;u>jWRz;-i*3x{Rt*{"
    b"-p+T=>+L%*6ufDXNGY>-eqEQ_;2>rGsr$HG_byW$5Py(4vo@D^Sq9BheXu6k#Rj6=MUYiVyoI4b;{?KsPnWE;Z@IBD>*h_`u1!8a"
    b"vTD!T$}XYK%kLL>7Aa-K*J^hZQaP3ZXIU;N>6I|KvLPy4UCF@ParKe`<_~bYIhs*`1XzHDiILvvXlXhlr;L<(q;ASHc*4i(R=XfW"
    b"on`XR@zQD*y9LNRHXRFx6i65=12-&4Q4yFcyr#@(-NvO5S0O+Mh&pdjDu5UqJ-Y6i5R=jyY?bl(DB;|z^_4=0;jDH0r}i=SZ{Nr<"
    b"hBqsHyG|?cFI$^R=2W@|<(IWt6KIYRpDqt&KFdT&aou;8rp}R_MxpbE1LLU?rDM8c&Tr3(z-rB@p5b*{c_TmLmlk_n(8fJv!Fnx?"
    b"x6_0Vtah_*mZAN^@&o)ZAlb%Y?M65zSM3zAbMg!9q()dJp9CEj2C!&xC&PGdbFqlo-!QfcqrSR*<<e3+V;L0^8RO#QB#hWe$fMZ^"
    b"(7vt-ey7MM4rD|MB_&x`1QBbG_8jVgbkAHtN8#Uu)EC;aEkNl38?oeKltCqCoV)N|1Lo=s9R0jt-fT<6)u<0c?)xYZmSopwen9Q|"
    b"={<M4s2JfnW=iAc@te<$5t8RPHH!d!mxst5`KjB$2f4{DaTS&?@l4uV*5Cn$ht62*f~$rkS?cJ9IIk)#mtWdK*`UDu;T`!#dgzgI"
    b"8L_2E5ie)iH^RSR1iz0YaVuwkX87+{_$qL~))Dl=uxg~WFfRdi^C{*8hnU?YU5}N}RCCfL&x+q!lC9GZB@m7<O(dd!S#*O654=@F"
    b"B*O<u9+1n>X+k%pDh@FR3hq$0K4y0xpc+yV#dk#wL|WK4>zkUSsH3eY7BwFB)Q%L~P}H1_cpT$LhKlI!*G@fBH)vPpQ004p6bkZg"
    b"xR`{8c*wGP#}lQ>o%Px;*Sb>kMArles7}Nx7d+@oQ};bDxu#8bxf~Xj){Ap(1VGqiX&wMc*L9QWKX#(qZ&Y<5)MJ#Hi%kWSI9P6E"
    b"Q4Fn{k~q?ER?y4?T0V!zbWGK1LN1&K!Yp+S%MYF)2&;^Z0hlZD#fXq{qy@pG$A72xv~*m^0r*dOD;BF;w$Nl5`RDesl(HY^OI=l~"
    b"anuDhjUiEPYLtVc9-<X$-XT!ac7McvhOrg+l+^_te_iojv9$x_;-PuZ-b3oEKusJ@43VK_=<Hr^5C1E%8lLd4Beygp%#~t+Jc6Kx"
    b"%m@Y@xYuttD&iy@3?Gu$Apa(P!B?{UNzrFyX2EtM+-eyY;Px8R$X=PIfEsgr&sIY*Uxzd`+aws2Y$tyrcv}2~aODmw(Xs+bj_nP-"
    b"D_IJ6VM`FpHLP;gk&d_>QQzg)KSJq!Fg$1zlLcRG6!P>d+13>Zy(ED;3y5gQtaix%pBuv#Eijq0R}aVYL<Yh(yVCjCfK|%%&G$<f"
    b"awAuh9?@cSCKB7sc*Q&m3o%oYhjYFQr}L^6zGsw!n%S5VgnCNM>ii*U(Tsmwzxz0@UkmxYN=x#LcZSuvL(P2!x(pW%N^o6U$)Rt~"
    b"o~5RnvVUfKgMKl?rq5vyNazK6mT^kXh`Q>b`AC~KQF2Xwy%JOmgPk1cAMdYAtDNck!T4U+PsC)ggE{md+=1n|o(5x*tbr|w!+;D0"
    b"RbNYFq5I5rvVZRVhU`nlW~R$w1Fq$Z$`C-c8J?oquS`(7GfQ^gTE#~077!a>sb3X~5TLTz!q!&x=f}yL0uvQvy1-PP-);X<|9g%%"
    b"v0gRO6w_L4#^Xw#`x<4V=I1+1p&seP2y<L2ad>h)x^zcFTC~n*I=zJGz077kAeV3`0XHP!IKWrJGjKI3?*<>~($Eb-12DBHXCVE)"
    b"L=hkeq5p80TyAS7f|SlvQ%l9l%(f|CEXa(xsc&n@>){lHbM?|+5F?pMd41X|BbUg-sDX<3yK~Ezn<uwP4B+RAdi-<MG9dxOl^1CG"
    b"ZU%ZZ-i0-4vhe8O)3WGSS$n$s|5;PjxccKt6HM}C49r5jL$gNh@S6v-TjmEz8)D$aQrMB-gLN%6duzs<LYT{`x0t6%xi2q@+_7d@"
    b"RS-7akr`4fWp`|T9li*wExMUhE_%v%iQ*}5mN2HyYHpF}Q|^oa13<9n^$wQgI7<ywX(ua7Q(nC66ScE-vT7!?DB|rA+Nh-`ys}`j"
    b"(#yWu!n!<tr@n#;QY?Hkpr%zEqb!L+CDufxT2gf)7N@D~#zNvI4(ZXj{$Uy=rcgw$Rps0nzpE-$^}=7gztiO(WxA{+opWDiMcH|K"
    b"WfX{^dg=t2Sqnyz;~P8)-bH4F&iIp_KOlG1d?R^pFVk;uq$xEvDzc6`_MiOi0td}RRgk}DNHz8mc#VVhh^($*HTtqGhv+xzxbAe8"
    b"#vd`D93IR77UAxk<Ay7@zG{YvTOmDBykE&0#s77sBs^DKYlA`MD<g5-Zx<ScdcVI=`5x#<9#~-6M3pCu?AtTd+-~sxIPl$o%CO6W"
    b"142-iHhj-GyiqC0TFge=u#cabHw1sLMWd!?2su7ej-|sf!+DRSHZ4lQPKIjB!Z*ZHmT;CxQlx-c&-D{=TUzIR0XxwwN9s4LH&azZ"
    b"J}D1WH!p<5tppiu)@E`lZo-s>`!dJvr}ILi#t$ft)FJI@@SkM^C8UmED^m46J9Rr^hi@K;HH_o#3f)<G{ca<;U)v%eZR6w9PHTBE"
    b"D(-|}am|s!Iwz3ovn18+H%DI7dE}crqHpEg9p-ILyD#C#Pp2;Sq~J}#4GLj#<qOer-O8j9O%RI(Cl+^lo2og)_hA=iDqlt+Z_Y@~"
    b"Ko4va8B4s1WR1Im|1zz-7&|SuV7w`J;ZWVUo{WG^u$x2&JT*zU9vC@8pk=qjR?jTu>*jh}3#WRn>vPIlxI!k)gevbf1dd=z3H!{z"
    b"2Y8cZ*Je(!&>tYYJ4+m~V)n7(d8inF-3J`wGmd(_1g1J+k(pNLRh{tsvt<|3A6p++;5xC+@XUN0R=W3ac=m^mE}1$P)dBcM=D@NK"
    b"Y|!vkD<>&yOf=Zs+hEvCrtmEibdsrp`&hJmTkM?ij<gy|4dA6^!j!4q4WB?qaNo;no+NVK7tTpTl&?teIsQ1e7I%RTBwv|odw1?p"
    b"9opV-&^^(3_^e+&2t-(7^bSzf<p0G22x2?4py%{sWJ2zpbK~3N&}Le7RVua!%!i!jXnnk#TlPb5$aOygybUr`#=5M9Kv?y|8VF=-"
    b"|6dUvf`TKV;?czwa_pHb9&Eqpi}B$g2stekqw=<;S(VN%q)<-Fqc&{(LKE2AGl`;lD6oL<y#ksw6GpluZL|;lmK1R@>I)WeJ_53T"
    b"+)A|=Ir~cPl2MxC-8Y2Oo~TtPS<v5eeA9q1a=p7-4T&SG&MvHyb`Mf(sec#Y=Qe6oFxeb*oDdPw2}G|iaEC}RR(kHe-B(y!soJ4}"
    b"wGALG4)RfOe2LC$sNq3Z&wh=$7P504Hkr9~XxVpMY`P;LNBGpK2F80uED$mw?nwI`WyiP&{9DzK(9Il#C8|e+O!2{Wq+XxBMET<*"
    b"x;U;rN(?~EnMg<zGz82}p><$C$C_~sC*I;POT$w-EAZstsvT4hJR^c&6_#Y7hY?H0lXZiV^}umsm8|*DrqgGT;H^T^s&8brdb;aI"
    b"{SRpe4I^B%JMzLxV5K!Zvwfv87$IQi@P}NDG(Pbr#kBH-ns1{80tZJD`Fv8G_<7VD#Lo@Y$qj@Sr&l5AiXKWn5w}*_J_#N4c6A8H"
    b"lE_>S4)O(=zBEp(qwelia7cY9INNmA;RABPy_s$^Ckhw#*SYNx3j$6V90CxK!`rYYwQ;_n+qOw_AJxP(vfdN#LRv;#_tmRb{O&%x"
    b"`col(PCuIAj8J?5&}h;ZF%1$hzkBJ5My7ktuJTWDZzL>8U{In^9#o@%;6#P`-uU5?`$$eUtS_x+cGttpDUIB+X?<f32i&n&3skid"
    b"sHyT2vE}d{{fo4wI?IhR^%k!@4oh=F4-CApFZm_f8%4J)$TDEKlg!QJOh}eaO#iekhO>OaFHDdyz)`AXuvGXUdK1VVznX#uLm!5S"
    b"6<p*QA@*#7pz~oJiAs3VAK*tU%#O)NXi2EFda$l6EjerD$VQSL1E<g+y@>8iys<}fANSJ{`}y#a?Yq*2p8MbeH1J`}nu@iD{oOX3"
    b"8#)n#<FE*J*t86V%co=HlV2?nvFx-m?oCn+Q}t@cQX$mqR&nERKXN(TAb`B!I#6Cilf(1>TR2Uggrs3Ao<$#z2`&cKocTS`XbU!w"
    b"-YlcaVd`LX!B(nkhpW{!Ls^Gt{LYb>JE@G00u=Lo8W&*XPXK1FwTnoQV>y*I=WvySEt6cL6~x4HwnS^HzElbfSR4X?cp3Cc6%xsG"
    b"o`o1xsW38d1^nZ1OfNbOs+{ru74Dz*Gg(JC9`D6EoVUc<C>8RsHtm|q_Rxtg>5t5C&gvS7RSAjse8FzRNl-xNsN#mym5O?)?ow+b"
    b"D;ln2LU*akNrXo%zT%&Mq7j9jdBaRkhac0hf?udx)uK*Be6?C!Hwt4|8uqZMH5e&VY?}PshnHQP<Pbi|$VF542{pedsOB1uaI`^u"
    b"z0H<{ov_uJ>R4<Itgv#CP7FWzN*~T)zhVA(L0c>SCy+lKd<XOV(VFBjbmi&WraPs4I==zff(+Vlhg8?cJbs@nTxL7QUf{!Mzz7zm"
    b"t=jGO(iu%M!3imX2f?D4mbQY1I^O@%vfnNwsBD-Y`&xPsQ{k_^%zNkzD8v7d>t+u&e!OP-a78@}wFnu?5aL&V&qASwDs=wP$16%q"
    b"ub&Ca%#rC%bz!Rk6u9~u&<YZ<RjjA~c#5S8V<_AjQ<L+Lv2Cni%*T$)<ijuq;hbbwG^sn$p;riD!zSS@nIQnTFr<%;lE8?#YBM}s"
    b"R&!bq9I)6rr|Ljy7sO=52pGNcvtV(JGE~bV8tasW=vsP@G&KwHNenZ1aQlDAi7p&vg{0Q0fQ=+-_S>GTbO8}NJ8|j~E3L&16A^|N"
    b"f<-?ByP<;xU<x+M6DY--pt2vCunR*i<Ka5MBCPubQR|2wAn|WKpQ^KR$cdAmGfMI7$1RWUJ=ySX8^-8nVbh%=SY^L-z+lrC!xY6%"
    b"Dv=gRH>@rcj)ZbEg1Ke4D_m(a!tMEW(y}}b-s=vu{<i&=bTvbhWiMYEeo+5PBka!w&R?^OB;2hR3-#-TK6iAwi!cMtn{5GCCeW#@"
    b"R_r&UvVi9^-u!WH;=zZoPF($cQkzd>5Gh3+*AFAkl|~r$#nzg#?8Uj?lfML$a?0fvclzpp$6mgOdPCban`qpETut}UdXpK;j+lhT"
    b"W+VROW?o3%z^WP!y`4c@j+os$5{P@Yl|S*dHwZ(H<l9S|Z6LAu?qXv4?wN};k&cO<<E4nOsA1)C!@fP39awcvQ0e+neU!>9vx}Lf"
    b"B8|`GrOrp}ODot-1D{*Rt$Lquy6PH+t^;GPKh%%3jwsaZh4-qhiq`<=2<x5K8VwFOfzKutt#;~j{Y0AlEd2f-1)Iy@Rw4z4?mNBq"
    b"1b(kseqM3YY2cwSYFqU_n#XBQHABz=H_UO-_U3RksTd(sKOu|IE{rv>A3*U<*HF0mZEDgIx3lThYssu?WyQGf6jMkF$Ke3$?WRDV"
    b"!?#$GF1-1^)4)i|G8sQo!{G7mw|~;KuR}lb47XcxE}u>t^RMUG&jH@0L%+6PaW)_vqjF`_ph*k`jbh%rR7f%gXzZOUZcBW>WL%A0"
    b"QnZrMEZ&H|*;@vN@-mnK*(DGbbOrrt7m&cweF=JE!ggB{aJ7o9@IRyN6_2DYTVIx(AW<8Vt5$ihER?~^wEM7eTa#O>i_jUuX`2Gh"
    b"*EIQS7_&o_EejqL<Pazmthhof5xZK!rH{>Cpj2oJchjhQ;v1{&;UJUpJq!M<uh5o>rC_!lM_RuhGr9yvh|x_KTe9Z<lnNmBL`1tw"
    b"&T%!H%0uCQ1>*~X)@q7Ai0j6XpJN&tPqxm2%2153u-%y3$$MJQ(`9(+6J}0L;y)YouQFRBil6AZ{;qAb5>`V8*MX4OeO~=&MJ$|F"
    b"6;d~ekv<bzwSUs&e08YXK~z2YNgIy4_uzH40UbCEg5HLGjKUq5;{r^L)uc6;NwR892PzM`1(ffZ2GBPX*$_!8^$HxEb*2?N!spNk"
    b"FhJ6a3idgOy=g_noylf}GuxA4yU-%%x{-R3-(cb%B9GS%GZYPb1^%QL=%95$;bO!`&+#>=2%7HLa1<!+5>@Kvk|2T1zRjAU9Ags_"
    b"Ac)$TNxc`3=vx~oTv{B3G%b8mRVyP|3I?m#UlJ?-BVo{u@;I~?mQ?>yzZBg@vi7C0yk*F3qseA~5$msyamsAlETWCY9XD@2(2Ua9"
    b"%(5tfzam#fmg+y=$)c;B@ViDay)L#e2>LEn$ma{d0;m|eqcj8!)gZj4vslooSwrC6F6d@vnH$ct0BLl64K1kb*kWTe;H^emk+@~_"
    b"s&YQl@Mi~?Iwc=EryxXdY<uWw_zcxV@v*D(94MHxt&M#3W_(x#0G&Iu=NU<EO0pYK7&XR{v9uhvl?U^(=@AZ3`T1N@LZ53dRw*Nb"
    b"hyh{nDj?Y?D58%TM?vAXNLe%h+9Qo!hOFah$aTAcR`zwp=2IBJOrk=)W>`b@wxUpzer`2z_p%4H>cz90?*?Zw64x~_N~Q+M=GaEm"
    b"viaUZ3ah6Hbj1UI{a2}ReG%il^7WNFyH@Edm?4ChyvHD<#1`VmmOftGQ1U2p&sL1F;2&m4%U=o=;ME1m{vk%k(Ap-7WmsN$G4`dR"
    b"02n~jM#JW~0fY_gj>^wd66Lt|MEq+bCMaDTly>vP8AHUryr}RphdGEaDs<76kUvr$JC`U)D!A?ENzAVL_K@RGU(zCBUSR#woH-Xd"
    b"Lgt+pR}J$Y^@yJq0((u``%FcBd&bE0ph4(!-JUD`=Joi)Bz4#0UNi3mmG5YW2@qKy(^He#A-{#L=Gjh60sr*^)+~XVMcvFL?^PSp"
    b"j`eGg*Rj@BEAd@-cqk7?-XKs;P^Tq9S3GIt$6lOy4nnaqA178U5O-Sib$AeUYtMaXb_g*5G9GAP#%uuD+k+y^vU8M4zuwt{&J4;z"
    b"%TkDIp7?g?osr>Ljo~}TuL5`57Qlv}^%nQ@8bf)u^Z>b+>%54<SoljhLG+dZ^9cDP`gndrKMD{=xAJVj2iGj%RK7E8{bcp)8T1*L"
    b"(_l7?vnN(6fQYfF56}E$SgjeA-u)^`GEV``MV>I4%5=)#p^3teXvW@8*x0xbvj(WD_kO?R1h0VhFbv+nlbB~rj4!|N?fbaEj#Z#?"
    b"R*RO?&^?R`T5N(c)>OQKu2}1$<eA1^;v@N2J!tJtS`^Wd-D+RgeYt{!WEN8-*Qb@tu}7`4r#+Ez0fx=?^0axqVnous^_w;9Fwg9Q"
    b"Y(YOrpVv-6v#xRy6Wp#RNf7|oKu;k6XHYiirh2kRi^={()xITI$`gi!A=A;)6M`QTitMYWH<(JvvQQA}4d_z19sT6%+kN|CWD4JU"
    b"o+t$s6{+CS8^b^Agu_`c8g$<*&?zHc;ak=E(7fdcGRF!Wee*(_KoAhQt*df)MH>x8;Zs89M9#~PxmTyWsUjeKu`Lopl5zk^rB_Pk"
    b"PXA@<XZdw;p(P57dLHD64PPXpkJ+CY<~LZFX*CCapR>lNS0`?B9{BRw_92#o<)iF35Znn%;p2qU#wZ9<iipBkrEx{!F~EDM3Dy=k"
    b"-Yc3Wu%U_k!UQQ;R4b;jrP2p2Cjv)?=;+Edmpbz@8G>E%5YXX=$$3JdPdh6D85s<8<OqxCuMCHci1lO}8x)3z3e&Wo20?c?%W4PN"
    b"GEYR?>;Z}!Ry~Ui%4Rb1jHGK?qAhVlq{}yt9Eifq*x6_|X<yD-PhAF@9RzKu-@=bJPvtIDgr}!k@Irsnl~6C98tC;LfzxnJE=fJ$"
    b"jx-lhv5AWkZu}Ef7tBKr8`*;LrplBWDdh^}HoK!eseDvbYmLUzusC1ga@<o*XIgj?ewy_Zv-XYQv796d*7r8++bKJ{cmy<&Ptbbo"
    b"_c&I>t_!lR#Sl9Ub9f~l!Ps|lUU6<Uua#yr<8=y;CzEhw+TArQfYwCjs+!onq?5B|(P@R`V*>-DAN8F2?>Jt07uBU`Ygqts?yC5i"
    b"sk(BIV>PWqv+g`)<)R(8x6S}1w+mafGPFsqu$FDF{v3Z%JU!AE7jQ)hoOW&-j(O)tV-jI{sAT6c7BR(#LVy4iM^<SW3(^;8%S6^3"
    b"B}#=p+;F;U{8v+WfW3=_Atq{C;#G-=h~hFISCuJ|q@55QX@q|f9!`O2&1Qr3T*<m43AAn4-G9s;NsSP&s-&4%n=24%yP3{((R!VD"
    b"RjldPns7Xa*c^7T3+ZHseHZK0&3VdlSwS(0Eg#%=&dIV5gY&E|2+<($UB?S}I$RpFfm4MB)m=b#o`XFJi&+=G?nGgndYj7n+27EO"
    b"qQT%*H1k3&G<wx8iXKrM_W6HE;vh&=Se-PC0U-?wBu@T^AXtfMmA@(g#N{;7ybvO7dVs3bC#nC$OV2efKk5EOPFzBdBU<t<q*P>>"
    b"Oit<jwc%{@zvrbk5DdrXIS`1wq#2r+08${0l;)0iz3CAX92Wd<(p<;bf6wGffOpUBf`gJFw}JW~BYSB?#SOB^;)(QmbOBFxh)dv@"
    b";#!SKtdqq`1ys<{!1hz=*ttHbIOQ{-3wJa7r@0eigsWzy5${Va)$WHF=;cT8?I-%1w7nM0uItn1Q35s9n@XL{AO<IO7S_t#Y2gJg"
    b"35JxORLOMy)Zm{;&y8_=j);c6cXG9GqY_9dO+g?}2Xi|;A;Qt9VP|G$xqhm1z#y;<jkSIVKR88#tIpOWgRT=+FGfY*V6sCDl(*2a"
    b"M@%%8uMwiM(mD@Tj_N|jQ7!1O!59ca>Rymo&VlFrbo7s+#EM9lSI9{$gS=X~21=J$WX`C~V^;o46Q~WO!9d=^A<B@aXu8A_1azGl"
    b"`uQ^#n^UIMdsxpeCg>ls7(bOde%`ZHD1%y2dU`P|p>i)RXA##AZzb0NcIM6(z&o{kW@nl(c@ggA>(raN$4HMOxM+y%TER{gey|}Q"
    b"Ym5F(WQZ0dzRQsk3PuXfe<pl^YbfSpO=SuBg!Elq!I6Q%0F>nGFWd}sU(M+p|DjY*jKs4R>#?MoEw{T+^PkMFFW(CWP%?&{aFBg4"
    b"25ZVxyHW}#{FY7yAPP~-^V{Go)9T58{vMtF?!-_IQ969I<L)Un=a%Te;syf`UAJviPp#Pnn1ZTPFw_RK1QWSTip<c@va}bzbH`4;"
    b"eOd)Sni4UDUo@t^J?zq5X;5kF$Z-Ej&|-Az|8HbMCocEVKm@{W2T?f@Fw#s?JabVdqwmf)y5im2$>&XEm2|TL90~zxqkNkK2vUYG"
    b";te05>)YP&h(9h{&Mw9nfpIG_UiSF*PYjw}l$oAQi0F3-?hKy5x<JvI0}ES1*XjdD(Zw^Y8x$Rfn-30vfET5W6|P$R1_C%&VUY@L"
    b"DV9Ob&OXJ6_aDf&h^`W=<SsdBj^h5hp~h`?)ON6uGYI`l7PP1Zjl3dI#6t2xg}l<_vEe}KN~WjoR=?wGm{fZ7ywCl9LD4^Eqm!T6"
    b"IEWS=3yyUt-d|)YxV~#B`jd-2C*0*K%SFa92$aZ`GU)bsq3c_(Cd%)PKJimbTc!^lx{1ZD@}XnZ)&mh4qO^%*@0mL?F(_?0$)&T$"
    b"qjKIhz|p`O<q%ha5|{-?2#^&l_>&uE>be5{;LtXX^MtqL=-~|nQ63mhEY4irfR=XmEJLJOxLg1NYm7Ye^P$!x;)$?;EF(p@6^XJy"
    b"7Q_5DR9TlClaq_#J`2~MgHEOkql0!iNmkgLa8|7tAR_fcb<4s<>q`<`=I;nY`2e~Vp#hZ#t-bSrPxJN=W?$Qk+I}grdVQtz17wh5"
    b"tCzK|{!61n0Oh|=Ne^vUkeRlJX1o2h;yJp-D}!wM^THx4t4IhE6dw`!zGR5d#fY<ZqV0=4Q`nbryr?i0-`S-g`!36ClMRpH;?LB;"
    b"yi@Q2<g$E&5o_y0wYOk{#`!hzn|_d??Mfdnn{!(<B|J`-5KZ{jz^>59@D`qxceY*a0<e~KtWR9$gO<~&ZGVJ^<2)QR#T-~T!ql0F"
    b"83xlkzbx9Eo@BBdwV#Px0>N7$cunL8gnRU3KBPmE{uN73UFHMqR;LZL*H0VFQ_y#k1MFbKpawhP)|5%o|0)v0ET+4IQ8;s`>MqD>"
    b"l?!kajxkaOOeEH>qXPm(i9*}^YJFk%(vR)%A`nEeZw_Q5D#4|Zt=ikV@g-=}rZN8D?A0;YZOxe|vb&`}xBqja=8qLAdJrpq$|n`{"
    b">d{GpSFFY$k}V$He%+gu8k8zYVa{r`;c<G)!4@TS_3F3wzkt6biAGHuO$+R1zn!KgFCxc>{zoJ@M{Ctm+IXC{Ba(+O1~5<c(%oBO"
    b"i{(whdx7o6EypMC1CbxQGDwC=>K?sGWey%4IlR0cOeN^~W#I3XakdRi=fACNBqf;V(qBuJncz?Rg`&Llz@$6j5RUB|ni$pj@^M3S"
    b"D?z3|nAw}|y%Rj&K}Y+h9amHjGnn)ugn=_S&&G3&EI2=`UeLH7egS%qIh?7exd)Y2Pa!sfi#T)s`A)$(s8!foh@mHn+QZgujr_~H"
    b"?r%edsmOU}J0n82kcX(<vj{XoZWPSm1|(he!gTSjhO1XF{Y(`*j<g;3T7F-Q!(<T|u`^0oU_5%c=1S~-S>QCgC@R+$X9j>jovKn}"
    b"`V*o$2cQJ%f}2YhtnhYuMMg2(-MM?0n>l3vwqyF0z0T}}DNbFmll2V=LoyuSKshbM-;4OR0-=C&w{3P<L^se_0FiKA<jIQX+}zBq"
    b"l<R|K71NsT!3pZGB-^~51S;jG1+`b}so&>72c!QSIDKH5#3Q81xa2lQM(xZB_14P?Rh%r35y!scR%-1TV~8a4`*W}emL^_MPB)0O"
    b"x?n&Y|1n-EW9pp+ub%id()WrW>!~>gBLKQ9cn8v+)>pX*BFJh_HEV-M#L4s#g^LscrrwJ_(oFe@P-H8Iv3RixY1oZUL~#ZOTDc$!"
    b"?4HrtDDSW{8k(;2i{|f%_DU?-3DET2VbiKsaMi%Ulh=p|>Fys%)R<K)9aK3s;s7Su`uBb`Wnd)MBg{x{uH9)b;Y73-1cTj<nCuI%"
    b"_MHm9R4&Hf6tmQ;+?l_GR5&GcX?s`V>C6=|s^z8Mtg4b#VY#UIEAQ^xJG+6uq5MeiyoK=b(F9Zt%&k)-ofKsQADPzm+-uGscjWqg"
    b"KS0~mA#}h~L#sO`YeOT&`}YVyn1Z_l^BOMpI%xT$9N57EGy8}CG9>+IjWKR-h{rS*;e!ZOyfa<VI=WXm#-OSe)TJ~wJHMV<5aW3("
    b"fo|3f1tH-cf<IcV&QN`z|0(8xB_FxireKr7sElx+i{yp^Ak(#}lMNXwXys|a1P^<`r^MsxP#<v-i1ed{g2sXw3~XtaNl|`AWxY$c"
    b"$6T+nq0<n5t*koBm`)=6ERQr_=d0N<1!-^hp}98px+}^6c+XlF;_gl8a18Nh1Io!fSq^=)lA$^E@OqYATO^$vzl1lcWw1H%&Wu9b"
    b"8sdDJ5zh^7OxaKdC$(P~T*Y)1L&}pE-k>08q2{EGL~1YkVbRq*@Ujgf-D$1It*}t88c@<VmPrYK2WG4Ip*ppd*!d0Iq7q(w@9&gQ"
    b"^}gOz9twXQ49gikaE=vpxovT}@dzg{OzNViW8<o{C1km=5aIKUoBXY>;ZbWZ>Cf!y5JRb|ih-GMe3D>Ut_+KuV#VBASUb}rW4c-w"
    b"zE#?jj4SsNb{&D!2UpZ*6-3SlPcN54q5SN{tTGh#Hpb1}HcD;aL>BK{57jM)$)PaF;s;)+RK8?`n5ZF6*tYPpnStB58Bj4s=cMB6"
    b"?$4AXzIt5}hJ3S7V=q57stny-SdYL>0xP+2VQPVZL7n&BT+37Tof<JGc6Q!b<AwTD&#q{XcT8O3M9QiWlI8rT%)zMy^?{n~;o3_("
    b"x;*6EBhp0Ti?8|3w(;I*4latvL_*|-UHM6cIUg+~>rLE8@ZjPF-${x(4`s8tWAwq0q?zJb(6@ENig<Spux*KL(>F#Fid4IA19yUC"
    b"vq%L<;b%l`CB)*_k51dzeRdD{M)bCA?q|-7f<Et%eMkn<M%#Fo8jA&eYdTT20Jnp;XI#)rcG=<XRFEZIxSv2DuaQMIWdc2c!ZMiO"
    b"HJZ?CTVnEIs-D(}o|l^(!?MgJIAeoKU6~?+Xk6|(Zengo?%eV&?F^-j4f<@LqO&vo?CJ#3FddJnb(N*b0i13im!*d7VmAnfliitW"
    b"jx+hg*$<+~F|E(x=V_`6yj`-8_-3VYy<D*65<#!T>JpLK84)3~%Fq7{n!Lz@#LMIEf5C{$8p?JvF<^B7{vRr}WOR}SQrq8XOv)va"
    b"l1oHS3Tv9?!8UrNGhqhTxP2aRgOnoAzXnbXt!xzf?aGyJFp#J#p;Ia@y&^Y$ak*CN2M-HG)1;sTB5bVM)opd-X*&gy;;y#?u&lHd"
    b"ol3Vfw!L~wDp!GNEOcwp>bQ~@H(=sXOV^R9>`R~DH5B9#NFy@hJQy@STfVZc&-9lBv`g~0&vs;#!uSgF{98yTSN2boi5L)L7vnJ>"
    b"{wj6*;}mCt@b)6Lg+?xBhS@Oa3f!mOnC*FsGBihn!M#FyfNCIx4QU15yTNm$#vX)T8cgk;TA5V!$p-cwQ8A1y3i<#E$6zQu)F&Ej"
    b"@I|2IoDEmNI(9EQHGwl0jxReNRvx`=bz97OAqLb<n|W^+5Vrc8=<i_VVe7R~b?B$9Kd_KAz;?G{o26Syf8IGB@;hoHb|Ggg`%)x#"
    b"1o(w~jiXg*o-{j~?2c=^&eR1{c3N@IdxtHg7>5rV9Pp2_Y>m&KCNBb*%f~V5pyQzcc_9Y4TMETo3<Z5)`{mVgPi*?Ng^AL$vms@|"
    b"@p{E@?mrgJ7JD7wKf?j~?X-W7lu#MO@I#~A7m=FK<nv5-R30Gb!V{+ea^3nLT_cNg`{cir?t>8DfNVJ1X-^;NwKLG+WrpIGH3oOH"
    b"=71tM5mr*R49{on@B+yjehEaW8F)Tu1)-OcQ3K(=9Jd%V+Sc;>gp8F*2+}@%Ob%Prh?LunjmE?E^jHHV^i&|oSF6hG)ES|i?YN9+"
    b"e8kZDgmOvj?ybr3TD}8(Gd~T$TB#``*ccOWu1vLw2|iinJZISp@n!xEk!93=`ShaCizB|P%2jr}cd3zc9M2q9TIQhU?O5zEdQtZg"
    b"UBsA6Qs(ekWnT1cm{b!}B*!V)@}0$RXf2gTTDC(ezQDTeRz}gecg*?kw#k8((NBP)5$Vrru;xr%uSdcN9kd4%Oh4cEmSZ<AbkE+S"
    b"vT2mQ50JXm^f6SJ`>byytTRa@x@h|*ARn+q9X?)Ya25RcWp%HvN*6oc&(1n5904usWFG5Z9n2qG1q#gfqZ$U(NV|WJTaqK0;m>&>"
    b"M)M0mX{Kc2Zv~OlY+QANTJ9W)RE8z;U#ZmOlS5(nQDh}ZG^4Qu5xTgVHj*~7NnnSLYbC;h|AK{u7eA(%GZ~MHpgIzQUO>-Asb5_Z"
    b"2nc|*ilwv~QqW#LsnACIcd)i%L8ddI*dx7td5w6AZ7g=`$RTMmXmq^pk1iw8LzqToQntzRmZWBEqP##-omloI-#|LoG(#%BdFX=n"
    b"5sP)5_hCAv%?WE_zPwXAidb30zdK%cG$+TV-cLY?W*q(tzUMaPl}?^IRs8nt2ck2;&W<iJ8Zpqh=gj-iP9XF>tvLHGZrPR~pmx-m"
    b"*!lx&JqPVzCxv;C<u-wr%MEfw_p^>NtA(5J&t4fhQl$x{)8Uw=UsL*XhX0|(om-pAaIrE<XkdXbxTR-Mn}j5jOP3C@Lwh(t)I)^4"
    b";n~^netv(-OohH=KLg%G2}P;;l^-gX@LKnPJDp31?8fi7(@R9z=?8S;ctmQ;u0V<lf^Jeb&y@wurkcQyx6p1W(aj-ku%)biK+MeO"
    b"UX-}LUK=KH`lp_eoQZ0@czl5!!$VtA0iH-=>xhnS6<R@%e{r8E^(twK-l*-GoVYgM@)WuF_||$>B(JLehNKaU$)USk`w0CQhIram"
    b"WZ>zO0@hJDthFWm&6=dGdmT-kPR&gh^G1TzHxA>;^*+CgqISK^J;Aj_J}L`az6_v7H*b$aDyGS2wc7y4%aI2v9&jug*T5uaAnGZo"
    b"N4bz9oQ4SRkMk+U9$!6aNendr#EkSP$ID!45F)qtGeas1yzw=k2hNt5I(rx+z~f7wFwtaLbV>ZwY^Hu>mlzP?O!sPb{oz4KZc+|M"
    b"^RVxr`i)q!JcJ`b3vRvys9_SSnzx}5Q^?z55j&oGghJF$Xg?WH*_Pe_vVZSycl`(EMgfKvNxzQ-0pAU}zi&v>Ke|DB!4V!iblt#n"
    b"Cemu6zBvMmCkW&fSm7MuRR|5Fm{5DY=j<zI-L#4cM!M2kzJeMS_ORwBGVzK|$t~N0z%zw-ER`9VNuJe>f*A5J-og^6DA-(one<ue"
    b"c)ig{3dsCQ&m+g?X3@t5{{FuG>(0}9!-A6{rgTh}Z4#f#(WBACI(F^H?$W0ve;#7*M~TM7V8;@26pW{FnNM$4=;#L$Q6*ykXLQ;<"
    b"IX#HjH_Tq$4qW*J-11XCNR-PzE(W!{nNSE3tCC)?3xQER{I$;+sMhT6C~~Kc4%q5gi|CI_*gNpcfhvHCxR(;c3!=(R`ax|ftct=4"
    b"db#(HMTiuJgISz_FU?D?dq9>Z`mZQ{3A%xaTWixN4~W(%{&#fS5+PenX1I~{Oe3;3d>Iu2+I_~iq%wO2LZwgO872ZvE#h;=&{lqK"
    b"EI57aMya;W)gJ|IoL+KOhFb3SYtfZgk{_z(?=$$r&KzPn(-PMHCA3r20GmkW|NXKN9{LRR+q_2z7t9<wo&*W#V@qx*)KFJt7Pf6X"
    b"bRvnTzsz^ATtBukvF3c247pA?;;R5)KGLMwm85#+oD`?vjocF2Ro(=t_3Y9OTEud^;A&iJ4}N~O^4B?Lm<;e6Eutx(^7{;-e8gyr"
    b"mIBou_P;s{@vHDM?yMO;_m+A(rsqxW(brj+hQ~7oHL~WBRROl9JKjuoz9=^b;$*zSi5HJs0{pYf<-^Uy&>jg_=s2B+$R<fp+DGae"
    b"8|BNhsjx{xeT1mpphEW6k+w4<{_T?p#B!cxF%Q3~=!SktMo`*wZ!0k4wPEh~oUTa<kJN7Tot8@Jukpy)E4}T@R1=Q6I1&R$<g=sr"
    b";CIU1bKSGt<<Vys&;<_`Su43A@zJ<anXe*FDi6?DbnNa*cM<8jvlOz6?s*@6UYv*BjW^Aaw9L+xk#GVL`>KntU{~k~3}>=eKoq6)"
    b"<O7L{7@`JK>+Z|KbK6-*TfIiY2QuYl-Qjiq;~pN~0!<&cOVzzcw#S70vYI%<o;I0hc_pTI0e9@)UzL6uKP~euGPIZK+V3VjnW+5V"
    b"s`q|Kfpsh;fxLGhU^#@LGHF-Dte;9x<c-`^M+Q>3Le4$B7&s+q0*J*2e@(f2ZvT5xZBtzk75LGx!8lZPFa0Tn#e&XJsBVIZK;8Sk"
    b"0rGb_L3H}s1ax<tLNfUD?w145yDSR6I`Z#z?hQ;}cKc8&36KMRxNeXe*h9WJ4H<#AT#jHb3&~;6Z`XT5zq?!O50+T|ins$$yB4x="
    b"LiXH+0kYvqDiFPBGG^Is1*-(vKXm;&c4!Mqqm(BGC7rc&p0U`GS4VZNgC+LUJMLC*4eu|u&GN>u`@QXGw4^7c&4AY9ckaeaED;5-"
    b"cG&^rkS`T0t>C*EY_Pi9GjtIycW&F8+*LBtz0L(4W~ZD|gdrsQkk@6?dlA;RuJp}%`)F`Qj~Qi+gxJ%!y~&$y7q0_h{*TGXiZf_B"
    b"DG-Fuz_x?67^-EbP(aqw&rFbIMbKMo=CueB5&V`XvP2|HPU0XIZ^X8>ORlV@{2j<Em)%M}<%w(mztj0^5vJjvn&wx?lNTP<Gqu1!"
    b"ee>xYLO(<`TCJiJwTs=HPsLsI`b=(|!ndgseEOS80U5T8;UvDtd1$SzX6HmReglvr##i_{lrMi0sYZ5&U)LZ9Va#ck=4mo+FP-Vx"
    b"nwL%;V!X+)Gren-r0Y(WX(VcAh2_HxiVaF9Yf{sARVw?Be<7AzHHu%ZUdwRD5izuc3}v-D8i$`m#f=JObj|yhtyhlg35_y9zcd3k"
    b"M?J})z;zUa_DSMapH^jtO`zLaMlo)?eMy`SF5LNO#06B_^^VDsR4r7oYeu=u$de`}WzopdYFFY0^vYYpuFMXQtMw+o*b6IpHF+wA"
    b"=`8tCE@5Eqht!&Mf?k06RGG^@C|yr>%nLTt&83R6#W6rT-8?>hQXpY&4>ia!OFn`pbf4IXz3FYYFjoUYFlwENob(9pNQ3UwOAJ65"
    b"*?ETDf8VhhAIv=E1@5Oy#<m91*OfPjnNz`mkg#m^!UzI8d<|^JgvkG2i3o$JcYij^D_lur)2gAEg^l5_jji@ozy`fNcM~9=M*o3M"
    b"3rT>Udt#REZ$D2auOIqxGfrZDb$2XP-I4~^B=CbLTcZ(elgGA7mz`bkB-NSq$FVETUf=z<1`Wl{&ojRZxdy(P(6mm}KQw>zfNl4n"
    b"_&wQ^GNu>W`QT$-heQ}m^~G2@qGmV0^G-$;Rz@O@>8Ux{pXz>@f1trXZ_M7uY2sIKmynpn#dDnVoh7Z-1npveX|0`jA;vWpODlBb"
    b"BYtoj#Xf#($om{+)eaSmrx+sG9wHeBq9y2^lr8H<Ek85vL<Xi{I@(?Z{iw@CXqKn5ekzoSTqw{~;`Ud;T~?uIqvshQ-tCm_zE_P{"
    b"&B0(r9&)`cot#kH@;_b3;Jh!76W`)o)hhY*s%+)c3!}hMm|iCub*UljqnJL4L(Hl6d%pxpHPD7EF`5jqH3rzvQtv-Jdh;o;e7}Fl"
    b"0N{HQv5s1dFc{-_d<GOUi~h>yX`K(!Ube(OC``R!*JzxvT@Trf5_}dN9&!QAL|+CAN*LE`Vn2j)<7X7eAprZS?eXZeQTuN_e@VO0"
    b"?>>QoDH?&lGVq8afADnI7NG0)@G!%nqjKiWyoZWjt2!>PoP$wP^K!`8LO1gp#oJ}7>Wcj8jnxUx4WEXenTYV+GlWPgJt|pNBu#Ir"
    b"?%FTRGef8%ym2&}4(NOy3>d*9D!3pZH9}@{$Q4X_o=7*(k?$jH=Dn@yn(^z>e@{kGI7~}Dsu^a-rbX0ffoR16E$GD#!<ZW?*3Ej^"
    b"RSe=C1K#p?U_BSlPPx*(u7rW)C%x3XnU8x45*D_bcv2HO8T6U;_M;oIO-S5p=pQ_0B(lBg0X2d-6G=wYE_kvIVlYLzD%r?~8mL@a"
    b"R|WfrDP(|3AMkNjvSRJcSj@bZRh#AIevYKfS;Ujed7=am?oS!J+cOYAgi{aN7Jcke7Af4+P%3bfX#hqJq8C&*w=sC3dkarA)0fPO"
    b"FHTz<pVSMb@fdUgm4~n0JH=zFO@9!RYc#Vfm`cPC<w|>cqMN!#yW<yA^o}taG$OPouE=FHlsILH#G+a$`xDuOzXZ|!51*&yQ&#^b"
    b"{LL?+Cm!}HX<byFRTQ!!@Q&T`U+!S$gW;ufcSTkqq&jIJ$%B_DKxKWIp2hqsF7M0hyan6_PJO!BHYTGk9OTBZgcbBqVt~FL)L43B"
    b"Pmx?g$3$NcnP?Uu%LV?pdqW2)!qDR9&MdEadbi<O_}acXB+v;UV(ktc`LVDM?vAq5n0Y^)isw=Syz{`k0`XDy<k?fP<9vfNHC3}O"
    b"_69=Q2{b(y%EPJr6Py6kd*UUB^K-k~7V9p~Y;Ia-$rsc?Q3c<$M506BA?oE3Wv={uL=r~!JwBkBGcP{tiE2C8(Kvl4^mn659by)w"
    b"bPKrdnxnXQEg-V%%{3=WO|60o*o~Bj^^?$K71is!AlIOCAdtLHDnA$BBI-sk2ak=#h%XogYz|}XH8T5NqAc?_(=@tLP!z~7rGD_U"
    b"6C{QgZRVP%O{#IC<s~O$>QU{IZ6^HI_$MT9*l@n{ZN4Z>#HeL`#&=f|BSu{1lYx;Ootm}rpk0ZTM>H2Zu0Nl66W?*14O35qt&&*x"
    b"Y)>8zS^YYMDsryB4X?ZlHl3ZHDY^Jia^T_-7_5Z*lMX=8H?`PHP{(@6BLmb#z~%BE>zD{g2#JdWPPFkMd&aRB{M#rNIz{jj*&9LF"
    b"**(3G_G_v5MV%{@);W|g!)w)BDu`CtL}<T6J5ecYdFza~rpXPwuCx6Vds5osfmuHtTQ7M}tV*eE<*pf+1Bhp?Z?fk2Z#iU*mvdZ&"
    b";1hf&3`Hi*;$E8!CoMBlgG!fFuI;W^sXxlf<62`F(o*$u92~4^H6gT2YB8=|;4tNBZ{n6uSZ#`ww^Ya-v9|HWrtP}}{f~(10VAMg"
    b"SVJ-K?!Hf(6{6of8Zy<$d(6i$Vg)2xE9vIuSj*{3=O+Lnv5gs1b-`FI$P$s6066{uYrtWcniE?415-7Cz7$5MaTVI5AmoZpJ5?^("
    b"FP)3^HZ+T^JH)&JKy-^Lu%jp3BT!$eo;VicP>kIC7^`<Y7&}J;Fya(wBB37kai&Llq<wpFH+u2U?JWm_@*{+AZ^@S%1E|4+aoz7&"
    b"sY10OliwPBz=Y*BkR8hKbUR4%PxaY$rr%>SLmZnnApG}l9I;{dX0ih;g5w52rq8GGlJwg|GX%ZJqK74J)oI#i`Lr0w#`TAh2don<"
    b"_^^<>kKw6$1lazVSo_>#1&na}zRVDHRKdvTjEo&zzc`e4i}Lj3tWgi_GP7}<0|qB`vP_iAZ-hdt-aQGEiTZ*AwiUtM?uuOSp8kx}"
    b"kEa-GsRcvbj5?@!32hc^WPteJ{`jU_P<K$8Eh+^t&E37q2Q0{%Wu0u(UdYpUb{v14=*3cDQx4vMAgbp;Xnk+K^I7Aq+^cD+c)nHI"
    b"4eN<zzm3A~f2m(yWj4}VRg;N@J%lO8pa4+Z;u9b<M5P=B@LuW-DyY+DHM3na;2+z-$E&y7LUNrdUgPDJ2%x94Ujrutf;y~z@|xo<"
    b"vr>mDUB2^yGQ~~OoC*QcbK-ciyI;lmsO^XjeqT!z^9~!E{HHB(4-HLH5SfwaH1*3k^NtRhdXr?I&%&f>juTGRGnC?>2C9P>uuT9x"
    b"jWFNH8C#`i_GhXG7AR1X6AZ-|a<UJ)jG*OZRUL;_A#V|06DJDWbr^WaF@~ipsFtgET$9j%I6AI=FEV=d+Pn?zek;4nuM9ZCSU@4s"
    b"@O65aIaxZH=|Y_GR)z;{b9g93S(B3MiM6H&!*l=f^nsLOXgQ7OInhk7M-jGylf8RTnsoI8tKM_po@UK}Cb*~-M`{5jK72tSl~^xv"
    b"j=DECe;cAoaIVAd6b4AX(y{=rKINZeruf3-Mbj_L$*35rJFj4)MPSqW-TMTp6l7;oyDva}Q<|zNGs0LADCC}^&NVFqL;9b84kNu4"
    b"DsHI{reZOMwuOSN1t^621KJt0{FK28?geN!IpF}EehFZtxhh&&gnH<+>94M`+=J5Z-O<eGsda<H{9cB5k0ZbyBkoX2>Gz1;8UH3z"
    b"f7b|Zj9Ouo+C*JMF@YK77NT)5hz~u4wfFP385MFKvP2$54_DA_>1FOe0}w`#?TM~rra?^53no4XO!XoV5LsQ1)Am9JKnN47*!66N"
    b"Yi%#wmwi$5^X82rR_Oh#+0&i=A}kvRKc@6s!eA;{*Yq~GjQ4fodlVu%N|qpVY@53a?J&dq`UUB;1ax@p`uN9YCM%?+Vg2|mPnK}V"
    b"RvEkVsdCZcubyrcc98%caoJ7#oDuRC675av=~>HjC@gZ@+4<=1`O>YNfF9yElw|{U@6k+#>eM__Zn{!sOLXait1lOdC^I3C8-DTD"
    b"#rfSE49NIB2e&&817>#sOxoJNorR9xp_m|t8+h}_vH`qzrt%~(%!e0CIIErIF4Nhtdy=i;W=@BomU5tHfTJ!mgD@z=R)Wk+;M9KK"
    b"U$qJr?5Nw6(Y7wrt0DW8N~QVFAN?oCdq!XazN|>Xm}02Na)pLl!MdYrioV>(fPs-5I<MPJk0cH@M}Y{K%cy|!106cjPEZDLtOIBn"
    b"a>}~u+5T7C&Lf8)r)lkT{uHl74{8EHbj|Ue?+>xbyJOqx+imZtjY;>x4+g+0J={lUMOZ{iu@p#0iD>E7Q&4f-em27}q&wWqcLjE;"
    b"AKJOypo6|}MFTZf5&00KAqQux>-%rBR3?I*A{$080shHs!>g5}*sS#z?BZdCuj44wiHBNdyEi@p#uJz~g%)1>e-APDd8O6Rl;7~r"
    b"xhyqBy>_S=t{K`A5Yp1@sG8G~8v3K<AgN%ZE}ad&0DHK!u$DE~p5^iU&_?zuwqt`V_7Iwf75Z<Ep&HFF<%bB^fenJ#m@2$Rw6=gZ"
    b"mNyP_`N<fsy8C!908tvkQTg2QqxNYexN^XsRJyZxJx2KqxlnrX5->#OUEmYb=6Km0=LG%)AM%EmB3T<vO2H@VKWejcqbFUyyq-~~"
    b"J)w;*W5w)O`gxFYD1=xo)r0b#QxKqas=S1h<b&wS0NG27MlY|kVA7RR^x_6S_g+eA$~10~(AQ<2RI6#2B0lW2Z`(y7W2vWgjY`7T"
    b"zShuzLVMdP47Pf%@c)Ulns~K2i{X?uz9phc;kJ_FjAwHX2>2mfOC6yxhy~i5pb_O}ju#<ruNLy(v;Vaklppr@x<{Fdw$PVL?0umc"
    b"?Vmj;H6!los88sA(YE2ab)+FM@It&k>$S?WgfFrVj?jarYvF$N^0YCnrhuvB&jqg3=Gz*nqnQ`mTwH%?OmnE)u$vY5^8A|7H^%G~"
    b"LovpGB%ymP-lUcWr?`>ybj7dT*4D(0$VKy}UK76s7WH_qG0AgUdLYspL=1$oI%(z+o)s-^Zsv!{h>Sv`U5Nw;!ULbh!NG@qewe^="
    b"!o|32;(x=FssKf0ibC9BT1M?T-Pl3Bu4D(BZwSzxfrfpZODp{3GAz0YuL(#&GUdyhGvmW!iR%D(s)PW)B7LyEdQkSsmhFxK(S2vo"
    b"5$t_?vqlra@24L#w?9l`<oK=Xym?y>AbY3TS*ruS^TZTuOi%z3XDkU!az<kGj+bUp{P=@*i`U?Ntx!VHE3MK#c7ExoL(SM=YVGD#"
    b"ufC0Vz4JW*l<b!;KhFSgFtFMoo+oL%g3RVWm#|`@MZe1zh}Py>FcMug`7bi2g4Uia(QY?&@G&p<^JIQ^o@WR<z*n#FPFPvJFl^#t"
    b"7;M1@%<3n0-o;RV)}s%9?cRcWqjq?!7pJ;$`k&Fk&b?O%8y?!NNMJdXwXp|3f%}+LZ2Dw1CN;6oTJaZ3=+D?xVjkY2sw|>rz*{)Q"
    b"FIf|u_#2|In_#}|Y1RGTjN))nBr1$L>z}&H$P=#jl>k!suc^@-@=QuX-G2Ig`fMLyruO7)rz;zi6o1&rv;uUV^@HGNuT-0wSyU$5"
    b"SWCRy!;ZJfAs?<XH#2ormKv7R7Jb!fyDU^Kx;E{CvH!I*w?7p_Ye64}hy(A?=m1^hh|=gVGX~*krn`m44Pay3-|=`#w!YfW$mtmi"
    b"Rm?K64GEJDZNn=OQ~^XaQarCuhjXnR9Y_KD$@hZ*^?LmQH$#~XhsLzv?^?c@i$BE(0o3}G#$TOXh6I#Yzl=_)0TzxPxP&`xx4FX("
    b"pS)Xi(5?=p5%(t!L=raMS9mY}-3hvF)p46h5%J3A6vaj6wY2tFqMpR!KS>aN?M;l%p`tWXCUK|8lsSR?8R%`s1<L&OYta}_;@DD<"
    b"PeWA(Y-2&9I+|+<`8X>tt=Ct=u3<3xQu|ZA!W*fGXiA1dufDY%#__bI9MWr;3aA+7brGMfl?&?TEJ8Z@uMH*8@`d+KjYCuLR)FT("
    b"*U{~k`MNrM4fWJL=XL2!zMCtS*3T0x0`r5{mbYJ46~Tx)ukYsE)g(PMm2OK#a&t5xuOq9$w*w@>+SOy!(+wi|7-DvQ&_b2Pp)eRX"
    b"dQ<4Q$NyDiQ}W)Ci?|@f*HkqL!DMctKrIjAN>>!cAsZH-@jI+yJ4>vx8$zZ1{zCAE+MDMYJcA{*v90(yp8*i5R&=oZg@z59q4|A~"
    b"<X9aE!DIw@YsbLBx@}-rZ27?axvV95Wgtzbr3HFd<`h1W7Ln-(d0hgu%w6qrU|7X~AV37$S2Nvju$#3@u83m0)_xTo8D}<f8#)3t"
    b"R}d>S*10*J#2tHNz=KnGJCx8CxmzTJU;wNl?!tfMK#zwoMrG%u<2Qz-2pF7|#J7cfF5B*mj2=e36((B8W2)enDw8gZioQKiu|a!3"
    b"Cn>}rlWgBbOI&-rXkz5mn}qFeIw*V$*!H$zZn(Njwuao_McSfJ(We3`_HA!l-^Klo1GG*m347LG#&r7UIr(i~|Nn8$Hbpq=+f<`b"
    b"JT1N}X|GJydbgP_+0{CU8JdAaF=T9~$iUm~h+3;<^y>|}=lbq1@g3pF{q&=nG{qpzz|sxAkb5I<8sBS1Rqyk7ZKDg)X2ZzV*kfiZ"
    b"kK}*-WI=`l7C|3h$ID8vA28mzvGoXbK%Arl+5o=2ko{5gAddJt4CB3R2+PJc2A^#Sz3#G(=Wwn}i367zc5lPQaNeQ|a7wOh;!5px"
    b"Id2}RR$2`;xXzN{<0*KI+WtFVij|4Ya37cQ?(`pwij@Rash_<NUEC%7PL{Jj?2tvgP(Lva?oI0G?=0He7V`(_bNH3f(?}G$*jfr?"
    b"3`!nBU30O87ekpLz`@M9MW$!GoAApGgp7KC3^EbdZp(`wbANmXF@I$;uEQd|)rO;f>`goPyJ3TNH}(4~-_MF{yiaXf^Qa4d>?)i2"
    b"!|T&#$OBo~58oePM-TwLdsxQYg#bhdjlGnHW20bqm&DbFn-Ae#Zr*n-jO(kbbO~(J7r(s_wY*$fq5I$SlF%56a2aC;BxM?p+Kce}"
    b"f!8|s(noVTyk3bpO^7o0t&`}4v>?5@Zpp-tpIwxyaN%}d(Sgb|r_G&kF`t>sP9spsPP3>28_PL04E$^ija6dd1MO-*qENZ650h*S"
    b"cJ_NWqV*8Qr!duxf1{sJXU}DzwGo%~pLxkXwBGC^e=fgq;f0Dg!!Kc?QU?bg_vfl(3Zv|Aoy09_QYzLn>-imu-(H@(Zx=>cI{}|%"
    b"T@qejDJjzQQgjnZmy`Xs^#j9or>OQh*N~{I(cj$g76;W#`gm9_DB*+_D6QTcfzQsv$OfHFwV!|OXs^UuPNF4_vGWDCFG`7TOT-+|"
    b"yb0f7Y0gr7kFspyJ3ChOnDbwK6_`Y|Nc3Wx6DWtYy7bL@9U6ckEurAjq$zzXNSYGP)v+lbM89teg^?A<4KIOQs=wl{uNR9xohG+t"
    b"@obpiYE&3%QUDvlgT0c2Lwwi_?xVe1A0~xop_OyyP;;6}p}B?*_+E;@#aQi=+iy0#K!dHqM8E)e80EA^nsJQr7lW49rWG0x7|;ho"
    b"FR`N_q{A5-3D>3<6`7^aUQ;dYOj<|r^fUiptn~Ypr82x6(IvnqTx$iA&!cTe_E|OksmHm->=?!Hf;9W5GzfX$A|v|w%h>W^(R4m^"
    b"YSso&{mP^ToAl0l%?H_I-{5T``F0GVnTr)ive(UF*vw&m2!t%K$N#6`TnoGvrw_xeV&P)}ET>G~mN}HIFJVlM`(n^1VHHbVmkZ_b"
    b"jF%9eVrt<tMp9ws{(<E*r!$D`bRy0F_gl#Q9cf22+d)(E4~&hqq6ozI=qB`?qGlt$+ldI}L;_Y<(m@)r@c1XShkr-0L8F#qZ5SHJ"
    b"LWyuK?QKQ&vk2>(62aMg*8KPBj{YA7=O?5VV*)1Pho89GJ(mm~*aEU)5H?+Bt2_PcRKk_}0NvnhVkJj&CTww|vY2mCm3?$C1`Nx9"
    b"C$hUZi1c(=D&m^-_H=%fasFDtS)LKtmJGr7Y{X^pq$tBob(sT1^hEO*T3?{OuTya@o+juo0aj1n^`idr{(?*3NU7pwx$u1iP-rMz"
    b"ok=g{w)?Wbil`Gc-f-|DkP<0OyTO#@0Gp>tu`grAzE<vH5>TWMMbYa6w&j4;2V$?^q<DyzHlv;|yLwGYL9<PVKwJu7^)42Wd-&qR"
    b"TG){Du$mDHBr5|19<=OYlNzj)zuPYjC(f{=P39s5j4Yj$<#ZDWQ$0_=YQ&FaM;`ZLa4q1PLJeMx&bN=J(9c`7HjT42KoC=ANu-%{"
    b"RMYTRy21LDykq0@TTpoKs>pK{y|?K4kOY1;1+v?gtbkuh-Z~q$Qqie&M=>KiGx!mm`{_!eK3eLZxvcb7Or3z-ZTV>BsKp0Cs$Te{"
    b"S0{+`cAFU?v}C(va}~$f-wFSYC+PsJPbjW;!buo?3l1%SiypE9&IK60K5nsCoRB_0+y)oPU?WIbyV~Gr)lDeCXc@?y%TB5DA^+0b"
    b"XU->TJ0*<^SC1W54GETY^5QElA=Bc0^iW;$%2p1rM4vdMz)rUh$54~i{`Y)<v&=q7CN!@8zc9ro$PFII;(Rk^@xtyq2r&yOX(nKF"
    b"CQ7P5@utHq{;N$f5&{OJYDhzckFe6K2&HJy?r<q+FEq`=_GeOMmdNRJccrUkF)A&u-~$^tU`Z_kI1*u|mk~*|N}9ql-=uNN6I7Rp"
    b"`LPBU{<INF+b1r#dhqCREnNC3$>E{cRm#c72&*&DUl4WexGdl=q(q}4L1b+=TOy!+%1g$U0W*?6NMC2FR92sTznIF;!*EC<?LpdU"
    b"arb}ZaWk35ArtC%n%;zPO$c-#5a|Pe^e)Dqrk_3icADznx5!p5I{hwow1;Vt!OSOpavcKVFYOh)(F=kFD~56~zZJC?^oGiW-OZr+"
    b"pqm)Gj*vQCXQ0ip&K-?AV{Jx>;X=RwowTL-+CrZv&tc{mSB>&~Ec-_5TBE`hiA@7J3`PX)yb0#1huNDAc<l6GUAb(4&Z5#>I;8g#"
    b"jxEb*?lM0u=$3Gxt$@|rL&@I4ck^O*6efxDIfu9BfEg>nno~PXHl7|=za+I~c)I*SOhclGQaYBRD7iWgW|Unx9-sjIeIt3G|B-&`"
    b"8?n5KXQC!)94aU!FUpV4f+6JRistmLwy82#Bb^YrvNO8|D#RcPWGl6WF|XwDAu1SgII;WI@j6TL<Zj-KPlZM%92{Lt592$?S&FM1"
    b"kUxF~t6FlpjFk$i<xNH;AQ{Ww9*TpZa&|;bE>*_Wdzf8k?etoTl6MS3^Gvu7ECwQBNra3blXJx1cOXH)iJG671+5IggARLw0ox%S"
    b"HRYBpURFAk8K0DF38?uw2HH@K=DMH<kez+ua9z|FHUw~rUUR-;e(T)>PUJTA^V<gP4zJ@N*UOj|!EvftDPdZpfg^xCWFzS=qfBbY"
    b"tP+#UqS>1P_W!GQuiAj_=KY<~g%Z62kLYe?6l%2Nv8F6+CT|Vba?Ez9YVJ(ZwMb=NIZp0Kqv^SAhYC(Ap|y*kjL9|7a6aTHG3t%U"
    b"<?D<bpg49{ioK-~!xPy(fO=QvVPS~#7tlHj&BrG*Zd{|!PTjHI6d!kFL;fn7FJU(6pPASB7?^=r5^UGb$>YYOEV$6<{ez(4R<a-v"
    b"(N=oQ$`ORkzzXAzb93hO(Y8wR6rj&}D>F(_MmUT35C3o_m;TOg1&XQGp$A_^X9Y!L6TF<X8lg-v<DS*HKG!XcP^O{p$SYKDJ1Ukb"
    b"?ZYA%_?m9P$aW;nEqCWJi$ut-PYQ$r+NT9W^4H#3Ms~2J)?HH$u@Tpit}jSGDwan(CN&M9oQ4ML0jhvo>_qx_CEYNhC1K6NQz*r3"
    b"NmM}L?LECWV>}WBR``5vv05>?TqP}*gqO@2M&kJhluh~2p!gM61sH7yA9hCWZX7ay6xt5t=*B954c#S*W{&Uj`Wqj?DIHI*VVF>q"
    b"R+VB8e4yVuU!KbgZ~xTLO#<Pm%%oqIlFjj=l9N}u!WQOD9FFk`P$*DQ`lP(0E{;7nfG*U^g+1wc1(rTmm&w}RLx|;;I|cmniJidV"
    b"(_N!ABCjlyExp{x%xDEfK$-4f^}&sg__vg-UDiF1MAqno2kt@6x*ojtx%f!h((0q7{p9?xoFO<s%;KIr!jG{hY?)1}?f7jH4*Y>+"
    b"e4+haX&<3s3Y#l9##6(iWfTC%ut6$m(WPuuWyBU>sg8@};8JbQNSAK75JBUr$ZkFJEuTElxphfP<<4M-r`>_R_TpcRrWIhjX=G*9"
    b"t^)W;hPtRwRa|&s>XXDw|D1qebpyT3qCl~W)N}J0EZj9Ye@QQK$V}7RxS=ZW!cqTAxq3tc7gP1k%?~&~Khny`3{wGiw6q1ak#h=C"
    b"y2QQ1Qr<<aswg*K{qq+w(JGs!T%+)4Wyo>E{Moib>g!Pi)PgvA(M{5&n<V@lTV(d@jqV&%%W19YNQd28!x?Ro9Jh3Lv+POb?FN3{"
    b"I0%C<mZOUcHoIrIhV-Psv_mmBbx2d=iU0VW-qwu2`*87uP5RB|+OBR(8N+x*6a+}irKq}R5hWAI_eOL>qW5!+x2t=+42Jh<$>n-T"
    b"K=DISK3A47E8zXZr<^w6g|501BZn({L|@%Amtq}5f_&U5QU<TS@i4zRQ!=lryjrCushi#qZieYC+p+qL?jXL)gl@U|v|8i4KK%f3"
    b"f++p)>7MuaA2OND_S25$=&+wWOO+{eZKXIfo`Kj6awT1lK7;g0bvr4>2M)_7^3t<0Q<C?Zv#!{wc<w^?<pWyT04dIXaG%7ui{Tfe"
    b"dIYasMLPCun*rqN;FLSDW04T*t`$=DCXV%W`b>U@;CLHPgB`Crg)<jMaV!!(5yYF0`$y0MoqbfaTN3c==Vu;|AnKOafr7k&h4?(*"
    b"0oP2IKM%m#iQcQi(t5}JaRB}wl{*0td4H8w3xTf5uoay8O^t7Mg@8oDVw%k7`?Hv?NihYo0vgs&Ww});jbpIb*@?L}NDEF$G#CvA"
    b"A9xX_aZ~pX;(Xsh-dghYdZ<y~kZ(T~g*_VYw+B>z^1mOu@D@6*GJdKZGdbn^SdcEvOLf0-PlGxzx(T3<q=`!d34L7R2LiEq9jq)s"
    b"Km_Iy?dcsCP7=r!B*XxYVPvA4I~N&D8dk~1-5eZZTdBUCLX)_fZzX*BBG_60itiOLK~d9oXjVLc5OaKGM9|HFN(}cWwHdw$xsbZb"
    b"z6}puYYk^DLr1rhe-*0I1jt!x04+tDC;psQkU0)e1Csjt35hwiB39}cl=$tWc#OBG=`XB*X_IY^%#G&WPJkN}eIE1Zy#6i$eLxtZ"
    b"CScW|57F)Atz)>HYdr?4i~5FN+i~QTZ^5r_<^;8~55aFScRr)9S=dVpzM{5XB~?$ra!T4c;>AtuCd|E0KW|kXK{x=R<3mhq_Ge&{"
    b"9fa!wRagK{F5U{Y#+d*zyPHKzSbi#u$b04orwPFMKP+<<b5g|wefs1YHRmWVC7IHHNq7l%2}Gvg)6uFPc(%$Vsxa*YB%#@XIn$w?"
    b"Z%;sni%Q%zW17(eHUmTP`|FT3L0yKob}#ta83<uAu=<L7N>hZ3q7OC=LTNkLzD5&G6LX1nOk2RHDp1K$rc;7=cv8)|7IgogN`X?D"
    b"&DOk!%gu%ZceTqwEVF1M=(wpTJ{MK~R(mjK(-e|FF;<2+wEVMH?xXFsy|tCpq5K{F6j6ol5w%1P1{8=Fj!BptX!?Yb6r%0YWm6-<"
    b"^m>1>P$j<A@hsoP2QE7A7gi>gkV2bh#`Zk9qsxJwYP3l52>CxVyn9F29adJg@&iDtGbEPJ13Se^@zH-uPkao%+NF!OTbpFfI2Zth"
    b"jaO~jsm%}d!$BM^^iX9H8O&(iyB7LKesG8*I~ht~M8+cU<f;7*u#1`2sXkqU7;L(znix3F;7A*Nr*CyD4#AO?8%5iKhRxmaK=c~h"
    b"(TdneVPplw9AtC2|8riNs#)8E8N87x>P}0tuvRnykW$_I^FW$7VvBeLjKY=u>S5{F`J6k4#WH63{c8QtdL%<kW6gEqBlRef`2W1+"
    b"XNjRnUyu8N0u<02h<G7G3_A4eqKK2>Q2R8x6dQT}Mi_qIq+|?WaZDdNhC!h#rkeclQq}4{L{RsK4OZ`<iz5qjAmqggK?nD^>sKcV"
    b"wT}>GdpYRU)_;Q{qBs*4g00jS&A=w29~E8VR^&n@_C#xp_VJk`mrhy%c6~bMQ?fa9;P}gs5((9$D>jYW(X>eih_sTaLRSr|<*4uq"
    b"iAu9V=!O-c^@#bVu{Bdxjd@4U%EfhjY5NKJrjC9~&1SJDlfv5ysmPq(4VbC0|A91;k*Hw!XlcGJ%I>cDOly+ScV$g~kdeW7^;}kw"
    b"J}NNo+)92h!NobHtu!2oqqRF2JdP13{Md8#Ua()qypfX&54;S&^_@+WWtZ>$UbM@R^~xTFAKVGa53+&#IGfyU>6W7k2AI~M-ZOhL"
    b"tOCZZ6gK2yiABKvrwYCTK*0;tNx~Xy*{764v&c4bv5~NBe4CfU@?3LQz>ETi0cGA8&rcqCii$v6G*BEmlihx3{Mfb}{XM9IB;+u4"
    b"*ZrQ12(27x`=;?JWTE`*bPw3%@aRmIj(4zoWe^;qtOqcnqo9gqZuSb}b{F5?cE0(o-I<pGCIe{GCA}*>w!N#gh~sLXLYL!MP9HEt"
    b"b{`lTRCYNQOy*9zP)malV(TM*i~>M~P(SDd|C2Y`P=6f9c;#5z2a{5&EFLIw!eiLDDj)*G;<&3^Wtq;I=^lgmc|-FF{ka?}UR%_Z"
    b"`dXfMe_mC-#N;dW{OXiw!w;*!%aDX@m~<TJRkyXPu#Blp7!oC>&KOpVB!D(-3P3*F8?CCKF9XxP9F4#7%>XO_mmbY*Xs0mU=GJ9i"
    b"05X0QE=~vFaZmC~POeFdlk9tOG1BaQc6N@!J#-2`?Vl8{e0a9~fAVe-yO^vK*e&hv?gk^KNNQl^F{K<Z$%73pH|@A+(qKC+7@NrD"
    b"WlID)RzS*pRPa1}0km{yVQp^Rja$7m4NGd||C5rxaP^rx!d5_34`PNBEdfh)D1aYVr(yqQA9$YMWBvm^my@2UdXma`lCg}AyY#+h"
    b"RayxT@+3KQ$F=_dfA9B6!fz{+g?Zm4A_mF8k~KtaqxE(Lm~dR=d#bVSG?>9nmD8oFV+09&n|;wYd2bvNEa1!1D>N2O2D9Nv_{f!D"
    b"^R<u1NX2edyCDxo1v$&IU=pQ5ze!Kj9Nq2VC1GG00hBo4(AK>>4tGTh!wNk5Ooc%EY00j|PXM4b&Yhz=$12T!xCD(-u!m2I=;j9d"
    b"a=eZAz-oISdpZftFFtoZrX>Fce{&9g=$Z*KS6Wl*!|cU!p$Wdc_@Cf@WGCf0I3C88HwF#Em~}z-d9pbdP-4kU#!T}N=5t!Jg3EzL"
    b"$zoI^>R5D3%f|LL91;CtigU)qjs#9rS_p}sQ)wTKXAOd4na#KkzRoQL?Q3A-m_z;(Tb8S<?3j0mfeTo*&89ucva|J)I@@AQb7SW&"
    b"t#5`r_((O3{FiX}0H@HE@7zQ)O8jr}ap*LT5Q_O=kXUqHcqBxZk5Ei~S0EL3{s*KqKPNWB#riw~JEqb9XXAv^2gV!6=v2Z?1#qRn"
    b"JEi{#xs&NS8ln~8Ni5H-X*+-l4PH<V2Um<y9RkeM6*~weD2s=|+gbgVXrC8hT=zX(F;Xjt*`=DV@7>mpK_#!BffiPb=$hxFlr7&Q"
    b"T#~u5F^ewJk`;gRq4h&G2%LD#NLxS-YV%iK|D_ltQK4@;^Qc%A@SkhR58u6F+9|0ps%DiMzI~G%3=qOh3NN>$a-bsMgH0RiNot=m"
    b"G5~T)%!S3AI3r}F3QwM2uC%TtQv#bojEZJpMV<@nC8<<S??#QC<!?=8K02HlV$rcjX!_&7tTff9qMzPW=Xy3N;ENd2)P?A3xwWLO"
    b"&?yNQ9|a1r*&Z(rh<tVGB#W)tZMaK5y~uvS?k^fr+&M0>nRIuNzvRy<8;gD64n*X>GEPU)7j;l)1dK5WlLc><YGDa5!5AIo7^v5="
    b"+L+!XU>@ZgF?OI(uk~V1`;Rm6noH|E@jJ4%%cnKA?rM_HbSb={RB27Hwv~k}f$#)~V!-v2cFxiRIY?$eo|^p711m#Z+E2c;$NU5n"
    b"CYTz!dSZqSC^v`OCC>jWZb8$kLaP((4@DzMaIPWF{x^ew&U6L88j?`h1|H@c%hqQ-{ss_rpouY#?AYQ`)eFog3=Dey85y+f!@6wz"
    b"#E_>-wrkAW<6A9lpIHJbw_130aqa=qt_R88)0ZAp{Gsg7aMnhA%^<`hUSg+7nNfQ(T{@2$k>l{&`t|X*Av>AaTS&ir&_OFW?vu!o"
    b"TmnAY^!rU}da!-2Yq~SQ%ehkrA^c)Ut6o%Bq)Q^}F-~5sdue?=)!VNi5SsWD@FQXdq+s|vHPo*cz=1R17_-B71mPaX<5MBh3EZ6s"
    b"NFgw8unTv|fQJ)Ar*COz<y%5Th~J4PDSsLrik=VC$45B=250EEz^)9Z8`ISLpw`Z43$47)*WF!N{;47isnjNSt5%u4dh_v&yF|o{"
    b"vG~9LV44ti^lUjx52X&bu&hwN#RyJI^-%2skhtmftz;J#MKw}JM)h*%m~owbuLU-jroun3Zmo|?<$hs_@+sRU9X_>HZ6e{s-46aj"
    b"4htj8SJ$!%NU_jr$0zpIhm{c_Z#{*A5Fdq_T_FG%*J6XGXuS+zK%1;OGp7k1bVf0_#J#AHr+^oy`pPBz=qOh&nN|(9{aS=1hvS}B"
    b"%>B%85}U~$XTVLJ<~4a=MayR_cbsW@iNTrT-yG>)JaH_cJ-(Xy2dTJ)NKeDP)rw){e)8@xPwa%g?x=51`|Ob&?e_hQ!auCA5fH`*"
    b"&xEO!L?w@tuQNs>p2j02DYD`ZzL1yIG%-DyNEptb+wUvjZEq-a!d^pg^|6hx&o$mXs}(Pi`U9QIq+Iy_Scy{t6uv&}yLtCOscrbI"
    b"ks8T)ytj9N9Z;PM7Cb+fCMpRMDjMDp;KGoH3NhUJ5(iS-{VH<@8SNA9mqjECu)je`9_gAC@e?y00)>(2|3HSqdBS&XCjxwMd+W9G"
    b"illhg2{UzWa2vt@X&Lekh|?a&#+;@OGN7BojTIZYk`&4eASe$KK#eB1IH3=}HNQ61e@AobTfSp=X+9woG&@<=9SXK9z+Yba%v;uI"
    b"q3>J0eAX;jbWP?OHl4O+*V1=QVdX;q^>|5<{K>WNVcv{=kz_8|GGJb$N&ueTW?$Kx2joKjtH!G}uC>#4<iy)RcES*y@xab!_ZP1T"
    b");0J3ez7O*pOhLOGo1%MQw+9%nBWgieVx>rEO`zQ-5>L>Pab#u0Bka8{@FwVz4%CyvJfp5PG7g)-xU44ZT6pgTl;u_<@c>cJ#dV|"
    b"v*{e6lR`04KD59@ABZ(+>`_?+?J<#Z;#4^5{opwFjfxtW?@xqMYq&W7z=@|h52z>D39sWMvBYM&!sBL1&hMmh60FB8?NM$5M`(MB"
    b"a!VCr0Ab`F_WjVZ&5W4D?RG;HLBCQYdnMN{aVHEU02SL6kS8S}`!s!MdDv@o6IE+bVCDbM4t+TB*p>~j9w&fyO8kXnIu-|LPOgnF"
    b"IHa$6L+6Du{7CHA2AY=(8Qe>3NQG&$RGIB)2Lk=-aOthMI@aSX(~>AdDKL^`5^==Ml%ORtpMB^ZRQ76DDZ8IAD;##!<}#;B<2maG"
    b"oGy}!QNt<#nc{_U-shwGjdhiw(J;zwFLr0$cMCr34z-_GXHjq2u!<yxM?4GyTRn9nebQ|z!I+rbFkz{sj{7Dh(b_HhPID)gFV2EF"
    b"{$E$uHmx*by8%3enp8tJc<lyS(b9!Z1taRSP8ib$`Y$DND@NRJk@D&t65Q{kVM3s#jufvgccJnYI6l>7%;&z#Sl7EuQItw%`vJou"
    b"(#RIqAx~VpNy{6hYaAh9xKOjPqv5_Wdo=2CyYTy#*isAA7yX7KikLCkUsnAbE~Wtml|_#h7Jrx|`73s@+MRr|$Xt2kyf=CLs!-|^"
    b"0-pN*z8h7s6)|mdgg$YMSA5bY4$Lt_;Gf)i-)p-070A}!K!7C0S81ifigTfZ#7JcT1FSO)e7JF<4aTRZnX5aX(TLl~e?c3~1cI?j"
    b"mS1~jJN6wvb#R+QOX^iNvym1&Xnro>UDB%zYp(gj-%&A5gIRcGkm1RGH+RD*Op6D&bN4b*Vg8h|VNTG4LJ$QBe3ZN0pB-;!WpcSH"
    b"Fi%I<9^tV|1-t~S-gE`wvLS~Bp6*$m?ZoHOcif;Q7m^H700arI0vP5#4ZJFNosPDx><?(umfCBZ+^t9D3*O>hNv%HdC@^I^xpQq("
    b"P(T92YLA%Muk$m{X?d`UUaM0G#a}w_vt9xtrjR?d-456u?8OpkL=TNC^haRx0@9H{zs#<IJFP(_lR-dO4H}quMQeLMD8lF8idyyd"
    b"(Og)Zmwkrid#MvPoFVJ>FP;PF86duX=-Yp)Z)cKr*Dsi7U7o*Ht~Y!ER%uJCDkL^_Wo=eXW3ga_Jx;85`aL}hMe65q983oVXO|r>"
    b"fIcm4H2$+Q1C><uhCT!*cHIT}rz;svOjn;@RJuxc$dfLS)6pKpmq=ZGbtxG2(3s+&O$*(^t(LHby%onvjQ--*jW~NAge}y`)H1+M"
    b"VrXj-Lc$+Cp&iB`A5m|I_+j8~+`qSNyGnV39kg8^ip4BS7FM0;vfO$>kuI057MQB9%ONhj2@tooNRDA(b_?}4(BbY^=k?jK4R3MV"
    b"e|*iDi6t{42g(oC602=Es76=$5yz^k{M;*x?Vc&>=o^I!5vwT28qm{62sSpnNYVe~TZ2_m<N;~cTbipF?WZIZH+rDqV-J_*s~FR1"
    b"7iFDS=zSa8F`BUQdQl#kYc62KCE8|$4#&G2h&r;sQDn)K-!@G*`ObW+78a{*Gjl>eCG?1r-$3MGTV>@v2*>@LE%DT20qvY}%Rq1J"
    b"jc_h{YFSfWywNwdtu4j1mgJgt8DqSG*XlV@Asz@ok7>kWh;?KVPB%)oUIpM5m%oaF^7X2P9ye3gVDj-d3jT2t|BojQU9nT9!O1&h"
    b"qsGS+B=YYrHFtq?Li@AA!Eltgw!KVQN2uRRfzD)(_C!jTqKn|o=M}mhtXyDW0{CF@_%5Y{Zgv(5n9wUq(ff`-X7U2!MVr_^ru)>!"
    b"9euH3$4sQZvHM*<9vpfU!~NY{heBHPWh#R&9L5i5Gq*BUugIy&8^lx(T4?G7<r$r!Hr;|Pk>F(WO!cV)6BV9@J2xeH3~CuK(fY}~"
    b"so#ZLI&6LwR;I@n^UgV=gN0iXN&-;jj8GN(m*OwN(C|Hwrl?oCWG2xD%hT_AY?{MDkv?#B6h;1w<CMsKU=58}YB4ZB!Li^)CY0Hd"
    b"U?4-BCQ2q_m)C|_HD<-J&s7#)((w?)Q`&^97#gs4nvS>kxRiRKj(I+G*yLn$7|%S$wm>HrFftSflUXf?ivTEd-ln`%iv@(I`jER8"
    b"Ut86Hnhl?P&^M+S9vaVQ$jSG3V%wU*kt?Tw;ryrax3zA*vOgnf7m{=`#A#(>INJbaE2wexm!I%V@nWn1)u%*VOWNmQ4<^G>STelu"
    b"IfAzQ(B&MX6OCK#l6~jR6Z7^$85I*<L+sbw{CV*wz+P}=Uv??!)oM51_0F5EZ%OAq$(j_A!zjeEf&RkEe5J6k4_Vcr{yr8UzD0rR"
    b">Bg;UKXZv@N}8*=9Jl4w*)P9)@+4D=wd9n|><k|VIHX8HZ`}fR&HbHV?kU3aU#M!)XyZ)vmH{wRob)^!u#g*HSv`oajs3G7e}CT#"
    b"Fr9>?%9zw>QM>LZA~j<pK&xCE_{>*mm`(t5IX}7<IJ?IFf5wZZO@DUB%aSK6zb@Knq-+XoB<8am{OwaK;fRSoq$-27bF$aBJ3x`%"
    b"mDOWmgumRo)C8+ONFZ2lgT=}CeXV9R{po@7t2M;8reuSqLmgSJhB~3<h(1>~j!2Y|TW>swIy@aFKg4ofO7Mj-)kC@-{fniU#i3t^"
    b"h^<SvQH{e>u0S^K^GketBVlS*77OkEFYp4e;j5<)OK@CrrUlNGOKM6q7Vo(3^={*`vP_PT3B0tl9nkLrAWrLW^SzHBIq7@foIS$C"
    b"jS=j4(EVj~XGG?9;Pq)&$yres($vqf8OQF{_UZCJW(j`Qfyn-vuZM=IQ_)y8VQxhEx}eD^GKY;AngfYg_dU`*DyVrFfC1kTlr`gC"
    b"q$<Iss>@~Yb`KdOe6^XBB|WGS2w^Q-j29LL$05;$G05M@5Mf8JF`rwbi~}c%o{TFR%Rel*HR0>JWnB_OW+rl=7@=!%g`z+>@ZBcf"
    b"y($mESG}PjdS#M?ZAI7kiD5`5?6BpHtW5AUwfOMw^o-oZ3l4yI*H5S|m}ASi&~6Tl(D8T;2LOtz+Y9#EQV#b14iFRDxp<9Mwo<e1"
    b"Fkpllydg^OQ;j2JMWa18qT#?a$Nr<(KZ8Ek1R!5QczwYwF1xYWV?ce?NU&v99wqaQ`g&cdxj#*rfC1Q8SD*bh*o&&DVtHt~pU2hh"
    b"#M9~ZiuLqH*7dGD<`}wgoXr}aIB-VeYz;YcHg{RS^c-UNmJ(tU&~%PmhcpDE(JLTEM$gj1pD#qAWrre;2D9|^3YCdOXBfFwduMmh"
    b"xYb^MW=hdKZyiK*mPxecyWA0&^z3;#zNetZ1K1k{O&WpL|6?%uq{4<|RJ#ZnBT@Z)ae1G=7L?&`^cTn{bSbVpFGm@<U!81S1S7x>"
    b"N-+Q*d$u$X6QS{;l3YN$>JW_P)pn$VP}b~TwD9ST&~6N#x7US=1}M~r_eS)2zwFJRU@Z!7(IcNi)d$d}ESrf`Rlau9+qY&Er9b;7"
    b"h%(Qri}Z56D7Z5lJ;vL$LEOfrS_v|R6}e|H8P4(Yi|<4YU(2`tSEP}(!UPef-h!s5ieW3It^yyIVIW+cmkLrXpcg!+0vRj4;Y|=W"
    b"|J3@;@TY@MPOR@gg&u^=zH>F~G1CtK%*kqWpk?0^UDsbt^;52DvRH5e)DQcd)mrBOiurPSrmh7kGE~f}gpxWSR6qaQk_|aW*UUh("
    b"7dIoHvd-#%b_u9@<<m)~ha_UW0)qDqJWg$Qr~}du>#(JnLZxI$tyV04wlqp3nFsW<lH4FF2qO;R3g<(65@i1ZGUf25ESM>LDmDBG"
    b"Jrxvkd@&H#&^w3DO;8%S(B45NoYrtql_wbB%azkRlAO$sy~qB!f5lFG^WP^3g7{sIU2{U#k<PuHqdMR%pcWNd^d*LO4ALW-0>9Wx"
    b"y`?o-*wqOrg{zZXz72*Tms^j<qFG#uqP*`<O#~9Zh=lTv?QS4aX(t(<IsE&~Y36fiY=6tEfZh(Ed;(O=|LJ~M3#2_1FGUTtIyb7!"
    b"{)yk~mIzO$%RZkImm=vl@x3UL<+NyKT^+?rmvic4xctr=GR0I9l$A6BcSt!S&JQym26C?^BP+D9C7D=)u(fOTEjtDUzGnTvgtO@u"
    b"Lt0Wpd&lo$RAvopI<m?MZlSPN(Eg6+Z#t%<ptdU)+(aK!->mn`ju>B}Ga>7kFxVnc`Rd@Yj7>EomGLZf7Op5bBAFPRfXi@9a6%$a"
    b"6ZRG2$Q%<477MSQtNW8S_<p|FDjxgPn-M7m`5SA!(X@XLMMtpPlvsaF0SJ&T$!>Qh^W%A;m<m=qhZVD&fi>{zyt{D4mwFD2Oy+q&"
    b"n5Nchx8_6Ix|K#o5;KWESM8cmnG{|Wa$MRIk+{jCbq5UZdDQz)og3zG_*J9_?Pr_OxEsD>h5Y`;)5WtkBy`ZVUBSaKw<jCRs2(+1"
    b"SI-gZo`+l0hQ-&W0e(I_DXTtmSt|q**M_!gT-THf0Z-wHLGZ-wXawS<==`?RotA}`JTIb<gxz}N^z({2X;NS`rpqCs@NWqh&C1Fs"
    b"L@L#eM45xD1G6z{?{#Ot6kC#h({&{UmrkT=^p&nj5O6mXAWP%;mv#ai*?N8f0&~)=`bQYJDC_Rf$+n?*RbzodOYmBAlZE&IP`|^F"
    b"DfXO|D2r*-u(q2VDOCcN+^EN)&>x-i4k%!e{z7AfZ#$tW4-2axLzA^2C*hf=jU=Rlg;B-3i!y)Y&YTVC6@siaaWqbAQy4aIRElnM"
    b"IG^oCzH)dA*!<u>Yx*RO%=gjrqi4xWS*`ngmQCxyA;%eOe6$;BcbLRrP5zh;V%%<{^L})qu8h*BB3F@9GcsBSZSYJfK2Gfisw?}J"
    b"UN%n48x5HB#z7Pq7aZsJ&1D``=(l$^Ru3dUP?1nVOnsfLWVg-wwn4*<`h6~*)fpl9g&dKlKp5p0Icd8-*A6yzQ?f!k!e^MJ@8+wH"
    b"bGdB8%=#H(nogP3u}pFeemAL(Gxv-Ly+ERb{*VFVIvy_aR63t`(NfsODm~Wf`lMMlkgMiK@;2KmDB2WgwD9+y8Zgyn3NU9oHs94;"
    b"%u{?Q2VJi_pQH{!R}QA}bc+$XiT!ow!=xQJ+mRu82-ddgeSssL;Fm|ue_tp~t=Pt&w-;EKzoOh$4uWPhW^^Bm(^m@*r)<+Zc&-gW"
    b"o{>+kZ8Du8u&KzMFK|VM0ZV~7vLfJVU}s@<^n;FQlufp@21Abe>(_}Rq<}Gd5F_GVK#`)<gM2M+bg$M$>@nAlDZ}}1qhFrMJSr@8"
    b"D^E&7C1LQ5JAEC&fJd@xfa93WIqTZE9%CHJ0>lBiJD4$B3ZQ-!5iT66u@i8_$AQ+`hkx$UKZf~Mux``|vI7bSVnZw^Rl-qtB|#J`"
    b"Z$F)f$*0lbn4Xi|;R>Pd`7ra>anQZ~^obk*oO7h0PEG5*{#nL<m<E`m^tSkuK5d=KwT9Hc(P!N-(L*wY!J`zM(}V2Jd1xH}78ljo"
    b"m;%+?$SQ|h1+6$B!OZ}PjzQvmZQ<2gOhVhDRVv;?m^Qstu0dro?lC?&OAZWwpm7|Eyu@Hl8_a=>I(v5{R>8yYK_`g&ex8@qf-HfJ"
    b"_)O%$8t7~%PaMm2iZrVmmtBtR-22<@Cjr~0Z;3N<!rlQ2YIN~$n|p;iI%ah=P>Uh7%f{426#(5naAmSwxQrR~Nrju5_mkGi^J(gg"
    b"ogi{tw|7c8kX%+4I0yHT7C0pq!RK{ETi?KPOP2892x9Yp%eHy~3=LZ7Cd8EUrreQeB?h|eQ=F&rLhOopl=^CM%RzO=nKn6v7+1m4"
    b"Kk2JI9^szR>o~de@5n07!JC4)CYW;iBpXG22gq0Qv~F;wDrz$0&=rWJRR;e8%nUU$H<jhJ!&?{@ZFyKb{l!`0-P%A*7^-*Hd5_QU"
    b"glp8T?L!xRm!aduUFLnr0|5L=`}7SlaGMkQA>73v5|=Mn1oF7S*h*%#7pn-pKkPbQ?;r*Iav!EC3Ttf;>8doR1P3oW1vE}dJf@X3"
    b"8)bN3D;{Ivk{}cgV%p3ptq^04s9dg&KCoYhj|Dx6^Se5IgCZxnkwSxkRL2`6z0K<o73T&!HbtJfBYxsr;l>45WJds1pt5gGU@3Cm"
    b"X>vwu0q@^r0nMf#`V_q-1)*GcrN>up$}aL{LlN=~ys_HApdn=TKZL0C|F9?|;*OO_D*Nk4q-<35>=3c-*w{NWJ$Bqm!oYG%ezqr%"
    b"{{>_lAo&4rGt}POMytn)_ZkP|KxoH;1$m_oaiDZoB$v>;Z9Y&d1*7o}o?|e_F(luDf<^QH_$1F}IUlKWi98XzfOsi)@?C*0Dr&nm"
    b"*vJN5Vz)*&8Lq0f^(Z8&1jZY39mQY@roH|PIc-AXXjgAV*bh%055J$EXkGZTO~F_oEd5H}TD(vEyi)^lnN>le(K$&j_UbDy6$uu3"
    b"DutL~jKAk}4tb{!dZjA5tFB5lsiar{uk#f0U&xG51ixuAhATsQ7cRS$%V`X?LMN6B1Rive4G~t#-FUgi(;p%3j<P$AE&_nUOQ!rm"
    b"l6#o$^Pe;`c@!lgzg(O1WB0%cxnQq8ZIzo(jQwRo`#R825(!N7#T3Fg?W{XB+MZmBbAN6!cOM0x|7FZC60DucxY0;ev4&0_;l#hH"
    b"4z|*g*maIntulOLMqNK$TmpW6-B}O~NIj-#M}At$H@nfRX{tjAYkbY3_YTY{%R!-jH1(W6KH{&o^_OoTjI1aqB$TrpL%|ZmZyLt$"
    b"ay^mDMr9Y-f0+?Gjc<8~C2p)HcUd{HH~uMneqJ2jV_=@09r8$zZ75S~W1V@GfSZxzqbB<C*^HbIEngrMdYtzu>}5EIRd@Lbd#gtM"
    b"t41sUs!0Bg8c8hkV-dCNi%E)2ji%N-6-CTU{`5uMQ;<TWnf+I}h4l<nYz1em46Xh3F)oL+zB;A#WMZ${ncDN$r%}O0`d0Na%HM1D"
    b"QNiMB4wbYRz}e<_RQK;+VF#r~vKZ}Ay0MJc=$0>c5<H5b`StJn(XghK0h-s9b<Y+;&c&6Qhq})p9~d{lm?vqHv42;>Xbp44c%i|Q"
    b"P~nB3+1uuUtb!ouV4$RsBPC+=NUH^6#5MY4t;$Vf|01j}z=Yf*^w*I1)$>gCr;YAymd!?R#2hOe-tavWDp&*I82T|{uV}h6TiB1+"
    b"0m3yX8oE|`xs_OB{2qbko&GNhY{?sQX@p#<Zjc=JuYP;4z|Ko^ftr1`%!i`lEW9htxakS<`v8REfIJ|7;B<tOg4cMxD7bEoqETJ("
    b"1<EOXW=PK9uso%Ww!AG(6+?voBXa<Y2jian39~i<EHGjRzWxFk95<3xF(@bd-4(tif3c~Cy1*PRaOxpP07#z1IR53*qr~0y)J8$;"
    b"skzs??5x+L3sG9Fb<ZAM8Khmdzyx&tRk+z;?B4xrhCi=qG|@kmAzyD9ZX0?ojXEx?sqcO58R~+ukQ+|MLK!TbMQ_f$fWu#%Dq`PL"
    b"8qIeqp?y(MneDSPPw2gVX2}x~6N?3Fm!};;Gdf3T2Im0Jy!J#gcBxgy0$Dvk5m6jt1MCIeqLO0shQ?8Z)de+shYB*PD~WIsrdTd7"
    b"VNQ693@B|`UDfHMY09(lz5MSR!=-XJ)Mk&720$@ZY?B8WFD)nynJUHyV!%C*x)nkNab4!dZ{J)&{-IT1l#)Ka77~RJbi|Q{?eTe%"
    b"_jrt#USoZYBbl1Z_7@b0uiqViBy>BUhXC;W2;92|p%P$2Xcl-&EVibGpbqw^_qohd>eJYU;FuIh0<<7fG;rx<#6DH*_7SW82{)`W"
    b"K!5_mcjr8!05B6+u@39LG&+9K$IYH#7&Gnq4yq15KP~}}8#W!6;gugeoHlgMXu8Vx=o|_l(S(S8&~$dy5G$XHC}8xbcxdGg42{i%"
    b"M4id?T6BK!E^c0#9bZrteoG2AUut^*BEr?|W;p|4p(}ufz1`a!|3)JrtrU38Qq<DD_Wi+F-E42JNjPmDGN!M0FEy_Mvi^b3V5JU1"
    b"v#*zaLw<Vs9W%V;R??)>Px~aGJjpveP2>xrry)v?xYfwfLf1R2{92zseecU9d)t=!5)c}=&gKG9Lzn_l;W{<7TeI)ggMToLVBMBs"
    b"*{kizK*L;iVBXK-TCe~BoS(NmCq&y_apHTB;yVO05{=a4j=SHzp<M}g__!jFJJW)wIM%<U_TM&7JikzF>O71EakG4gE&&u}zGQ@d"
    b");r2(Hp-10|DWqCz}?sLVvcH4(hl^lo3HDsKCH!-t6C|m`bZJg-5Po)i(0P$J}c$V)AvuEx?N|@)j+=JI$+P(x&6%o=eFmO&q1?0"
    b"Zzu7_ZKx?NhP6^#aE^f09^Mj<W3seC8X#00HPR5NuChdZ3ZKozM~!;EIUg&reX60KReU0918X4i2N%c^^A)i6mijnYde8L=8WgEb"
    b"_P+c9pUdzVy@aB;$yxXb+~^djMi`GeBy=ti>O{h8KzWxtLV`jWvnP4*AJUUEtKo1smLsRH2@8(w8UC}L&`!vbP$w25WDm5^NHA>u"
    b"Q5>rQoYTGyqFFn>rQ!hi%Mfo5sE@XpFa^nd^BfV+DkCBh9#Km_W?1;VFUbkqO>QHZ9Mm!No*ISNcW+oqPDhzrn!OS-#@jIw#Fgy$"
    b"Rz_?4OH_6*EmHreih?+12Fy0Ycw|*7e|>o@m}V4jx6y{4n37C@gCfOHT{Zp<j{ZB$5p^(&LubF@1=2+J;%HTGnr@mCHb4&rA5Id!"
    b"U^bBvKnowwI&$Cy(<=_43?fpu5Sr+kCX4<K+8jk1V8hAgkK)M1Bry-#5;a!nWMEa>)&hU3NaRn~#x9#XXa~Y0)Z3^zdB;5&a8m(X"
    b"pzZ<C@giI8tI^N7h$zPg+r&K1W|JwVNCC_eg_Yz2C$#+G=!9-Yx!luf*YeawW_0+MxWKT<8CctDjDVhcXH~J(?P7`qLa}i+M9yl!"
    b"A$?J8@{x_=(8_Rj2=}Nl8Nu-wK0heMYkRQotB4l~0alGFWS3DlJ5fjgcHkSqwL0M}z0y1ZFDliw--kXeaMjI35jtovD5a;On=w;8"
    b"(VNvirPT%Vr=*8AJV+13`DPov{kV*l+|35}Tz_^F2{4_b!LT$#+E*T061)nkbnfvm%phPFJlSMf3H?dw&>9JhS0DEJq0;7y!6)|g"
    b">Svu3agKhL)RvaRo1BkFhRRABUr$$)kZj5ew0=$cwHRbz(0!|jFf7eTDUsi)r9qd>@Ove&TYJf+i}uZu-VMG#fNGy{50pG{=ki{A"
    b"LVo@e0P(S`FnBkl;>4qXdC@RpC`<BA2^36t#$8fHi3k1=DYYVXgAv1PeM0n9jZS@ifl1ZRoKk3)gNntFFl=(xgv-nlM3DCxKNuT}"
    b"(PrP-BlEh^O-Bt$iAHF{;v(2<b=%g=^5g4v=X6A=a0bk-OP3F(kIqW}?0DJ(r934_3h3zAubF^@F?*XCj~3mI!Q1*~aq7f-8_C_M"
    b"9FmSg#g^?9Aq@jm9M#s{Af_2Z@vi}S(S+U}C26F@K?;R0whei*I>?^=FZvB(AxVeAZA2p!9>4bDXv_R&z-iZdD?6&S>R85+mYbPf"
    b"4a550z-n4y57^h=RloA3@HWEAK*{`YOT6<n10RXj6orFNzoeMiPSgR8ZrSngg0ZkbO!tNY-u_ni#4Rhey1-TXE)#n1dKXJR=0=+z"
    b"#C`#ekl*cUN9Y%UT$MY(+1iW)lQV>~Yg>Y1bFSZTS4mdFSWmB@XTZyq+v($`Oq*hI#*I<}d02$(Bf~>!oPsNxqOHd=nsn9b`Pp)R"
    b"5eM^Ir{Psi;bX~MpGF`3d~j$xFF?25td%s(j?&{W3~WO;<<MSM^DTI)I8rVpQ3grwb(Q<UC)(kqh^tQ@@(FEl6{<0dSibC2&XMnq"
    b"q6oDmat+a>seOm2fh-LhS+!_1NlD8G*Cb20ojHJd6rxv%Q`_;d4W8Xum|ks*h6yMLKgZs2#k7CVH~_Jk77QSEnby$v;t$ytE>(2M"
    b"Ga<hFbY5A6YX}JNBpf{NgYEb1i_8T00d@T9xUK4cqgtnX)LyuVx{KOWI>+Wy>NFIPq;nMPO!V1}FN_u5iWTduvW=VK;4j%IN6iBK"
    b"FDA$5zf_xjkeqinXVjgSfO3od(OS`3*ZX12f9=yk*`DT?MIARPI1?0>ewl7{?}$~ZdqFdS`Rg0=twhX>kNAQ!K7_q$KOs8D?^c)@"
    b"HYCFxR|x`_I0L4QT9TIgzmouCJ~4iLg~o?XDClXMH7psW_aSo?V<cw<MKCjzOiHK78}CDHZ=ZKgbQP%6W)QhS>9$t{gPTQNtHK!`"
    b"M)Mt*MJK%kdc}!{W2l9IQtNZ4!D{wN@DjS9>`-?ibpv926`uS{qW32n#HC`n^syf~HlxAQ&EvFw(<p+^ZBGD*;>Ml349|$ew~RVG"
    b"$}I<}V4E+6rv0ElL225esFw!Z*6Z={6#rDrbV!|;m)vX`sY1M4?9nj|uI4Be{0PpoI*Pe7Y0(&n8{MrpiLEBUn@-LEngtW5Bz~n}"
    b"3n6U7Gv3r7fIZxf;j2%)$;K3=67kUZ=eczNDFl=w;IapBRKiKKRZBjoXmLh(lw-i{w&C;)Hu2BqN?U&RB&|jcOSmjq3?^_TL-ZEf"
    b"IR_j9n3O~t?aGrm^D`bbXrWD@rlHxa4C_??C0`IHC@hIj-t@u{j=w9<@~(o!(cZ%EeIF_1o`vnoC`M(W744w%*?}Fg;Pd2r@7Y?;"
    b"4m@M72g+yB;f4i&T5Y|$T{_Ubj%f@va}ZCYW*4DpLJ^ET>4)s_iR<R%&;SgrluC;#i!qcy%_nz(3|^{IHl{a0pS$>+s32HGI=cC6"
    b"s14^?>(&*s<4Yqb;QtN8UAN?huogDOiVI=d^f1^wR6lO$v(O;fG8JTFm^cOzI(0I8m}2en70Caiz0)E^9P4<I<?0GttOC&nzc|S_"
    b"u4Nwlink(x=<U_&9mSrX5potDhy=rme);mT-|hRO0h4&#`HJm@ct8mVpDccB=tPo)8kT50oUBt}KE`%cy|ZH}R!+wJe%)rmbI+@`"
    b"$;%!sIDQe_thetuw^-g4{{O7I-kj33x0P<*mhrO>>g8Ipay6}DW6HjgdGS;uS-{3rsFedCYlj1o!yBrY*-Wtef^Tigr7krn%ug0J"
    b"#Lp0@&I%h==`1cOGn(Y(mL?`Gw4YpIPD<jW8GQs!St_u&IYqNe-)d-B_^#^G;_CP;Y|*aQ*_}jWEk_Oki3Xb}`G;zWG-N->#O8=>"
    b"q6<WyooU|s0uNiuLDX{;9jl;YE2$V9%X^AV99GBQN?NF2o5DHJ&VZTaBh?4-u@Q_3f<m6ncx3bHb=A7jBZ3-tcW^kj&!7Lp?;F~<"
    b"GJ3!SI}|oWv#%=9gQ6Yq7L~Y|9DDU~65O8ctrBd^pQLT*TIe51>gdHAHe@f`&BaeL+t9o1FcaVoN9d#j5x_4M+{5by8D>b@D@*bC"
    b"?+;;1eq4s#{R@6-qV_eZ%GWM}-V*q2E2A~NZSJc<SV2_p{hV9AkFIL(gSI37T6c<`FV0z*_K8_Lk{`yQMIri1CIm-XwZeEv=GmBM"
    b"EWHTmkE8b)g4OR$qGamtg>2z3x}5!&H>oJj0q#n%wYV|uTF(Mu5O)>rwhH@fC4mKX-Nsa(LURzPSNLM0wJF@#l!HlU$aOgr+>gJd"
    b"4>TX1WH!FLWa1P&IT(NmjvCRe-thpv(Y3mDT8#v&ny>eSOQz{6s%2m6qj%oaJs~K42d+y6mGg@%h4HxR|FiEtXilJ?pH%!NshehZ"
    b"FcdqASE<LnsaN&1T1Zum8y#iIV1B3mu06e05EL;HJkgIO-<QJ=0DvAc@8VY_H>ZzH17NmedRTp<k*zs##)5GQOL<Y$$e8A;l==23"
    b";{r!_2V}A+tp6!ZOQ3&K=IY%4z}#+DVmZZey{i<ORUbKU4#nG;H0LCEPiLw&QniSWGP<ObA8dtmFW+OXNrHUJ#3VIv?`wl|9!q1I"
    b"t-tFckeV@Jj+vY@#F|!?H;+dfBd~_-Kqc{;)vzz8W40%(JDi-iU_M9eE75f|LB}ii?+>o~21NK#gG5cO?n9($w)Fnmp{&uCsTd4R"
    b"$r#TA2x#U^A_=y6=jK`ufN<U<ld;Ouag?AIxY=ho)7Gvl_-qNch^5FF=>JZKCn$d68q?WB!6X`yn9nO?!$5S9%tDNf+(JizP0A3I"
    b"nP9$Bk(JGUZ6nJBk=E^EiRop^f$5YVFbl2RiZunJ=J)sc+d}@}g6~r`(QT?pf=eU#3@!hjjMk!wZ3+9M#au^pEwoGVMEIsA2H=PZ"
    b"%TM@J&$UsF?)&(J&rLp+>@<X@FQ>_7d!Y>!no>u+rNc)F9XzDaI*v#wC1R!_`q2_(CX8%ixtkyp>5#to#Z~*GgW~~Lh#_6)ymfb^"
    b"tT+qT=ok8(Rcq-i=H*H;2Sr|^r1{m#DE;t;HlX_6z%a9*<IEVgvAw}m^O0x{an&OP8kE5N$zR2d=pX)r5$dqKx@@N#S1Ps@6<`L9"
    b"voBN=>gA+>KxZk6P&1y2(bLx1fnMOddp3qnCMx#0n#l8rBG3Jm325$y#dN2dTYA>xY%-fjQJ+(_QHB}PJaRbs^wT9>RE;yN-o?-f"
    b"3>RwXB%b%tKgS6t^XW)=d*dxoe#;H|XAh9Ka}7@XcwB{&KEPK1WUgOKD3fH$U?3x2-5Cz+(dA_#NQsIZmBZ|6L<PJ2Np6v4#aukx"
    b"i~&Wl{IWkfZIi)ZO!7Gybnqp)SC@!z#Y@5#1$uqCPkbw4w<tc7>JYnbl!!Ju;TxCpCW<6(cHLdhqipS2!x~;8Z3aA#sq14wDkIUp"
    b"v($W`WH^0=yefg2i@=2wfV6%m%_mL-ViCl-D0u;AVd1~5g+(cVOFwU%3BM6SYlZNTjwj}ZUh*?5j^xEe-H%5y+RVdtMiArtrJZ#y"
    b"gTF1HyQb9+4xN#T+wjVn3M2C11)VCE+0v!N`fxA*hr@>n!Vr&4tp{!E4tne4FejcYVvCnpmv%Rm?T}L-zJD6euAe0%`0FJ2Q+{6="
    b"vlWU$7p=WJuHYE-YrZV~!$$Yah}g#Z7XVg1E1usF6{{07R0k<NZdxq^poG*C0^F*0VSKX1%yq#!wsOIij~<rU2f4U~0JPNUoyLFJ"
    b"Vzq9Ovr!MW2?`7vG9WE6gJ=JJJ7_Q^cOJZoI1;?z(*$2i1ZDAR8%(IHo{~SueO^22@J+;`*?bYJV=I^xc-u?;31_FqRpSAZMhlj8"
    b"Xou9nZWO*nK(SKm#6P~H-T&1GznS1+aXHNrN!da5KeuCaz@^*!v0gA!P%zJ6OC;1;%F<o_BRLHEb##?%I^=ZDlPd~nhSW+H?-wYk"
    b"{HS3@peZwo(*}>+yN}blNB<?y3Uo$Yy#JpNz@FPQmxySA)x1RlrxJRUx|q<QOO7a_iz$}VrPa<?i!ZhdCUjfa55z9w)HyFefeDsH"
    b"5$&yro{LYn6>_>fc=He1UI8u*XGoE$>>6?fv51s<KyMlDlKW_5R$zZNOP0sV9;wqtrt|&Er(b{!jhgnvSE@O7eswx(<n(MjWGW2D"
    b"&iO61vF4lSe?MCWEnzC=1>$Tbj(|90$n^(-$KROP+B_B{f^7QX!ZXJ|S>AgGKDX5piE>@uRB<yZhQD)u)+!9ISHUf1YG4!^ntqZ^"
    b"lMbLkycoC;?~os5_tU2E(JdN3YMd;u(UlvTJf}ElzG*>mn!q{+J_+4c1cv!4Us_acH89416Zl&rDOWB1u?+?6maBsR=+wrM0B3;C"
    b"0u-FuMx_eBkgK!ZonQEr{nRp8ojS;a`W_X0)mj(?(Qjg85AM_RGJpbed>@?6B3CdeApdKpFW*nK8H~hfiO`fh{GKY3&I2o#WyO|f"
    b"3{?TdXMXcA=Yo#I?N(y0Q~VDuG7Pa->BWH-7d09r2={mJaj49dW_sD$0*!@C8A=u(0c2|4T5Y%kkLpp6@d|~u>p(fFHkzWVQ^oir"
    b"h}khG2}350aCmBXNU4=1E7W*bMlRj~iJM}j9gS>ZqZW&M2~fKHqZuYI$LqqnQ<f*2*&MC=&VEsj?o}7-PSB##spj5$)~x&B6(@jb"
    b"|5uCASZzoqu<p-~zGTxN4^L3`-MjLs?X9r$(knESy)9x@@j+G;5gUi{^Maqc!fh`#>uGCOl(f(yWQ@r1zp8d9^rT9`y#X|=u*TBK"
    b"YRc$%_JYAKduLE+9y=^g3t0hmfZlwyE(gRf)K>VRfxa!Vd!oam6uzV_CH0y?u>ba`4P3ezL8lYJ<qWBSF({Q8^Up$EoN!ktGnIx)"
    b"csFVPyrWR)slr!ye;|TDfoB~O1)J%1xElnY%_b*!-S|!7Rfyc}b4q|FZ11B+=6uQdq%jt>BCzwhWGT<W#^BN!d&u(K;h;(^qVFd9"
    b"=bklLS#{0nLm|PY55(ciS~s>L4(y_uRfUzZm5yEZ@476Dpkb?M1{sM_PA!Z3Iz`$D^jD@$Z_LJ!G%z5lmrc{r8zZ|{;MCKfAm#vS"
    b"5_vGG?~c*;l+E=;DlZW*B?yHDRQsn1L)Nvz2nrd8W_{7r@{Gf0Xh7jQp@NeeF)k!c+-_4&Rx99{po3hFHd;iMJ7X|i+<AM9o?vp~"
    b"`_Ow*cyUWqYB?)+6#{+xb~ej85b_t_4+#2lqX#ZlDVqle%{$TW%h1PZ0_ZCov5hyNy$#h1Lfg=M2g&2@WTMMhE*dtH&lukAg*JU("
    b"rs*DQL`_L%0^o^2{r<q`0X@tRN=L}W#W+>r)or6$2R(+62~6#}=6_(HIco{2Z3?E<9``w3`90bM>0AU56?c`<8f|AN*t;c{eE-ZP"
    b"y;mPxy4tNmrRS`mJv$*<@DP?t?%|tjwG#C~;Z%9I@B=SobzY)a58Zgb)d@T_n0ihgy9&=WbOmslOHqS~PvL3pdIr0D?&C#S!|!K`"
    b"UCM%fW44huF}r%7-+iuZVfCaM0#j3j0`w9O{bG~tuDd8(iuhTOD#UJnMoJmdY;y*>CA;&jk7ok^MNBt91l``fKT+n~$N{y}WuT=t"
    b"$VgSTP3#NQt4rO6TAdG<)a|y9uinVJu|!O7(+s@F;ia${&-Y5SObvbPjH5j0abalb^4Pnza<V#wR!%*?!HNcg!LR;(4C$Iu{5Vp@"
    b"CEN<uV88(e>8vP?lF@SLx9@?Z^_k%x)BcU}*BDNJW>iP-muhQ^vkx0TjjBIyLK8788`uAu^0SR246NA(O0Z+T?fmuLv=Zlm+?*ck"
    b"dP4U0S7Hl{XS)kEIw;~$PX|N~IEJJyxP_H>>O*j|Xdq~mi*tyu?A&elL&VG2&Y!J3g*|^IO#5*EvA`SK1gvXmJ(RA9cgrES31^P#"
    b"{ZlK1LefHW?>E}n_*B=J%C?oqAD}zA(odag@foa#)Uj$U`!FIvDi0LHO@17@&%S+XG`pNT>fvSrmfKj<$Ml>A=P$=;LWJbzOS&LZ"
    b")M+JZ?kK4#mI|ykS;|-}cYn%J%?|U4qbO9m#R{k{+&*_YlHrbY@+JNE$r2iP=Jz=EY1wOkUN?KFX&`QqLXwNtNujz(19N={#&GAR"
    b"an46Ea+jNGOJzjnn)FZaf@iBJT8l-CB!A#_89$%4tB3xD=jA?YP&bb%D-5%G1)V(y9kZWI?bT;WBd`9>LoF~uf7|Y33+tH$%6c)W"
    b"H`G>7iFUcUY;4dxS%`Pq&;wC#L+b1JtOjTIL4t#Xkdl3>15ix?4P(Xx(LguMgO5sE+1<5=4i5Ks1p0!X@=3pZ8w7;ywyx#Y?EkzE"
    b"r}PG)=#`zseaa}bIH9vY=so`L@=(~>4wsZ+#dm+0#n-<Y9qG6^hi7(Y+RHUc)|egbfrX~F`{6z^GaD9qvHbO-?gBB@=C%yM!&@Lj"
    b"_$X0Sr7#8H?1ZV|Pr_QBf?`={Bx5E*IJ^v_F+C|{E+k^B<u^#cFnskGAo3*t%|IRfqcD95xz2P7;Ih!~@9eZ!M%3tB7&k#3%v*k+"
    b"A^D&tybHL8vY;C!Y&wtVm2kyr_sZZX;w1$s!cdqbbMj;lxfu=p&yYE^$oaaEuF0<$?#3`UQBrS&<~AOdw#L6%C-QDW_g8$ow$@0P"
    b"yP^Y~R_42pCW~L=xvd?+Dvg&lrM)1$$xk9V^xUlXSa8x_AvF1_T1;>zf`0Q3XmxnhzZvQInsMvLjir>ln;pAuO1FRtgWEw&;!3)C"
    b"I}TiP7j%AQw3GW+qg_VN`iJOuhQj(g1l<YcWIO7<7e+4I!0ifXiIJ&aA=S0spdANrq0>Ru?3E)lHZAU4xY)WjkSI*itbbOVC*J*G"
    b"a5oPs(+g#Satm)TIvB#fBFv=FWCaH3Fc1}-UT?oO&2CR!cy8O7aEg*L&WxV*Sqm%%HYLlX80yv$l@^X60Z++R@$9s4;WJxk#8;+@"
    b"OK*&o>-j4BWf_%rXDQy%qBKi15qyLs!@fuk{D5wb(eFhDJ}8u2l=hRT%XgxhKrBK7h(PGt1pZ8=F2$FemgoQK7yOC?6z`a+`|?X|"
    b"{bg2ZWwLin6IDfKa#Hlrx6hWKWO{2=Ob!N9XS;%07V<Jc{Uz}1oqTb5<Fu`!FRj-xzn`?BRRkl!is5hV%5EX4bDUvY{c;}K*K5v="
    b"R5Y11eC@j+j|r10Gl<W5T#ChFHa%JyHIs|VkrMYe!>l&?Nwpqe&8ZFP`HCgO3w}BZ?gCS%;1LxeUA#+8^(Pf(Qlaphc*s<*dSP2)"
    b"cV-1hFw96wGYW0C^hAND<&=wjB2;fg5B~7a{%KFIpnzKr%1Wa8yzM<saX>6$Ql9f*p(Rw>wSM=+d%3y`i46=oOV9(`Q~kYG0xFy)"
    b"ZU&7-68%tWfp)I5v{%NR;Z0LG+h6b1n3*7$o=G$XeY@@HS4>KYLKz_ER|F;!bEzjRe6{efx*@`P*ll8OA{<)lj~+E=?-i~&K*+_x"
    b"E+Ql)br54Hc_N|Z%Us#$j%$`BGxyZXwgB3ZnpklWee#*978eJRmG}WS5Mq1MhocO=v>`xPWSs2URFH2NZuBv=+y|+UCkk+=)IL9k"
    b"F%(DT&qaF@-h=27{bk~!1YyV{dVIoF=A%%%+YceMC27SC+GtA(3LZ#vR)!a~a@nOS<h?$rZd{Pj{q%0v=-DAY3?s2~Z$@6G?^Ix%"
    b"T}aGKCe%3Qc<(H)3jgSWutNoieb;kg7cx2x!*Wzu`a-CHq#O#P8Sa#{+XhRFa^e$seS6-=cvL1gZx^M9-WVMs*9x)%MgFdI;FaO#"
    b"ToT=llLX^;mttf&r<7g<cs5t6c}@Xt@qkr26mOwSf_?Vz>ImszhnY<Wbt-P*7vV!`=|TVBDQ0}z=1gmIIJo_ek|$JPJkm})c3oX9"
    b"nx6Zuj7EN;7?LMMsC~$V#`%+~ab9olVj;)K#K{(3f-U#{eK`1hp@h{*asG`3G$ki}qKXE(H1Ho4zPaM~W;h&=*edbr^9=`!-+kSx"
    b"dpF!@%rYGwT2u6Rhmi+7J|(*v+G71XQ;|z~;ozmAg;zRjgj-f&S|cV74OIoJ{c9i!Na#1O!^kA^mzS|IjX+<#KOtlh@w~OiadZ>L"
    b"jY!4exU3)KwZijX2kgElxgZ$WZTf~xYXazJnc*}(+40xda<9!D8zu6L{xp;Q$CgBRE0qQb9-C<{)@7txt+9Bdh1B@$J9Ud{8g+?$"
    b"b6*IIll!4SZr2Q~hrOhk@uH*0k43S6Ev#^D*({hV&y0Q!W-=?uP4RSLL0=s)(XbwHrPb0~Y=^Bf$Hk_#RP(cIi;`Rf)xW9Z$srFV"
    b"nA^P?TG=#4Tp-qHfTVrTusx+jY4bF%E#5X$f`&u^8R*XE-mxx=$XDUS$Rmk90_E--h#ve$(Grq7E8&Gl$>dg5-6^9c1@i-|TR7#3"
    b"m)WSH4G+V8H1Rr4N~Al_#pVPM&yHV;l`VVYMfLMJ_^L-H-ql-x#+#%KFuUE&8q4egtjPq~4O(eG!^b7!dEXQOrJG69+<0;bQW#^Y"
    b"odDn>L^h=|H+*SDEs3X&|Icvjkpo1l#A8}Q_mM%A@7gKSxXkd@Mbrb~X4N-On9d73gB8`DjfqETQBXLu1AFuW8{>SCtuIHRVlr|("
    b"n=jiR<9D_=ARYCVTYynzc7g6r@qOTL?WYK?xc&5UwLl%27DZmx4gsNHxaYD0Ekq!()q#j3ikT`vDD(1$TmS-D%Af1P);Y0B-}0)N"
    b"s`nD+inw4xa-^n~=a(YS-e&Cvx&vu%`S>N|^}@~O$(Ar!r{o$QLN5VCnZi5dgcXf*?*Y5Dk6}fsHJ`l@c_Sgzu#-;L)XBY>ueC%{"
    b"vxa}GMuTKukOa15svMGuc`JaUJ#r6PG^C3yUdyM5Pg*{sk9m8y^<#lG3~gw`Gl7Z|Y(8lQX-@}s;B;aE0IBSq43E%*8*1>jVfRE?"
    b"is)HC%M3}%LeSl}iPezExW1kgBf{$E@U6gX-siKrV>4H`qpA2@H=i$=JKEYH!TM`aI1L<Ipk^n?n)2Mjx5bVV|CSo$W=0r-#~u}C"
    b"N^>i^#2cwI27!+X$Dyuku*)*|;>MM&9VT?meE`3B4gKbamv;q&w#jZ4!Jt97zVB7V--y75guc?_jN$-78dnB7i)A4XG*|K|cu4~r"
    b"97Hrhdlp_4=W(MOuxaz^l}_UWdJ_5OSd@O1jhiF|eE|DMH=pkdqZV*0lB*%~za2|Qc>4l|5b7UDRyr$pw^0fNe}0V`$p6C9!-X?k"
    b"zQAr$Q{t8t<T6B}mjBGL27mrQiSv;43fuA7L-D5TGOj{mmKcRT|5Rz}@l4SSS^>~6$SA;695*GW!p!y7J~qUAnj(nh8-y(qsB{lD"
    b"USv->$IC`y#{FVNMGjuKCye-XXqRr|pT3KALYf8)H8Gp6>=c6&eyOoCXiFGpFj_{_{bxckJJFHM3e{tF8x>JE%dfiIS;R_8-9D37"
    b"_XHvOdcYU>vO}w3k?U8&nDh4~s;6aJ>aKCF6i~HVgY0$AX4yD!A!vRgWl$9PGj3(!MJP8RBKWdkdY`hbr3oPF|H^y*fR9;f*>d|1"
    b"7M*Kd+eEK6N3oBey8kAP+1#u8F(nK1GsH$AH6G<cri=-*t5TfSDqQb9!4>SM@&i>o4x=4J`SC6c-hl2`myoj8PDHDLQr@y}l<456"
    b"vC-gio<L{;K`ShJ-Azc0Tp}?1j)7<^tffy0!AQdnhqrb1|8Uic=iG0hoMMvDJ$f=Yc!?O{iRUahfT9Ldi!Gm925kX~=f-ao@D&=y"
    b"3A9g5<7>l)-fe?iw#B&6d^1ytn_9Pue*iumOux9{^9b~^cm~9&i69qG6eM^4O*(j-YSMltRG;2@*q&r}79-egCtu5t{<3purzL>3"
    b"AOzu%`1?31KL@X(Q~91rd%st_&)erEZZB}m&5Pqp#H+{ch~WfYC}6c*ymBkua1s<SABPnft)|{-RRQUht+vL3U8{==O5%w3PA68`"
    b"VYr(<(+3)Qa2HvgN<)?Cro;AEaH?go@AgbcMXRO$isC-Kc$cypfVI<FI|k%X8z-1)GH;!E*-u?N?g2B?b322<5SJ5c)%J5MC0#22"
    b"7quBmN;626NJi*-a9b@W-QhKQDS-1de!7-l_Gx(^x^+@k3$$NP4qAYB_E%_Gt|LlU6wGcx)R`<FcrlA!uz0mA$7RaqC&53>7eZ`a"
    b";oBjINJ18Y6Ku0}I*O`qgr}&FghJjF*!L*^IB!Nb{-`gDcGitee*Y{YMdr$Q&1mo(-JA&ho%X;p#MWBjeFkL0@{F&f7&MFpoVOm6"
    b"ES}S^Stak_BAgyEwZGCl1Fs#9V_UqYb4WqY0Nqk{cWQp0$_cy=6%K4a!wp&P%=h|5qY^v~H{`g9dSh1au6=DQ!djRv5xmyAf3;>I"
    b"FL#MNqts8Ky=cq>4!PE&IBo$0zL_>Z>^Xc4s68^h_jYgS*X7R4kf)ch4JpfAM1-o+K^n`{6ip<vHR-XftpGyy0QGlB=Ks}IyhJmN"
    b"x0L|@O+8d*%#u6DX6UL!%Srrc3r2jN^}j1aQ6e8#>qTN$HC@gqEqkv%YJNCWF9$z1IRBuTK{N_EPR8DUStEx&v8A&yh>D1Wyh7M*"
    b"YJns*DaU5HS9vp+0kH1aW&g5xTLOX2|Gb1}<T|meq_B0E3mXX^Lmld`Y|O&$HsGswVYyp>jHj~7vX8j158b-U?iZPEzzPnZaw2OB"
    b"1p;6$e1r0nCj>)HE<=Dd7c}v)bf1r`=Q!amSJm#ftA*XR?f}1GoN1<hjAh%=Tw^;5|L_C?;_&<2P}|D!x0fuj<TMWT4H!B_j<Et3"
    b"HVJYkT8nsC=u2f<y{F#WbNa}&L=~z62y*H3LRRE&y-mVgcxY6Pn_nspjGJK_!2;q)H3yhQdbpwO;88VZ^RL*BU#c=(_P@t3hEWRz"
    b"TFXP`s}BO#gOP)8G{oxM5!V}1)rTp99^a7%Co_UWa;RmCJra=|ALFyGfFU`~M7V=dW`bl%HDrH4?3cMEC!P{`&@z*36xKk#@Iuuh"
    b"_Od*5eN<-;THJzKq?0K3DFSP<e_L-0KBpR&PCX9h!OxNG8CE_9OO`8AM>$fZUG)&>aI&&ocXQ@%uDTGTuz%3QxXcZ<nsxxPd&N(M"
    b"n%0xg5D}Tc)7REzfyNn_E;rE}RPF=hJlY$KEXpb~+42{t*BCjD(ZVD^BPwURc0IJnbV7w(!`$~v^HMOstVYRw9=^WjH)+qyzb0-D"
    b"veCSY0dcJ7!&N&<+Ghjj!N${;vC<6yYD`$m`OT5ZW!H;@QXaxeWM+UQgUwLv2rxTeF0$`jZCm7QA#UB*GTwetWr#S(Y|8UDx|>fr"
    b"KfY0S6G$OyuRsyTecUjG!ykc+7-o1Hbd(>?vmGT|1wD+c?KC2EUsSNH@O4;6>&OJYT3pia;7v|xuRKNtq$FS+r}-q>pC+88iaJ&g"
    b"p4_f=vO;zrjoJh$EeXKphWE~0A^Vse^0@ohaS*fG7*f`=`5HhXbDNmy4nRFu6M{{ouZ*sB#qugnI)?hEgS&_VP>CSFpP^8VP8^-e"
    b"x3wU~n=pyd2CYiQoVRGgb@iX)SJCdBImHhsE7oFC#4)~f7~%LXJa-w#HE*29Hv6f7+n~7$bjSawqNE{?1=r^8VzMZn+GO$~(>NFU"
    b"5_Lup%~e7|wACL%KNIPMR5i?7N+dA9?l2K#73}Bxy-)1C=EWlgnxJrGwFFURM=REuo3Z^LHo00TJs&_DTGU-c(O*&j*Oi88MslHa"
    b"Z+Rnx$2ggJ)**7(Qt3_Q@<PRFF5B0>Gmzf>RKB!!g6h#K^`KNH^Rn`+usIp1PfS&op4rE+92$7;>(<-81C&XoF`G&@rGlC_w8lIt"
    b"eE>i)&k|mdmv)Zu)JWF9J+jQq$TB3SE=2?+61)3+JEe};bs=4@le0sTaXX}YFNUmdwJ7TZJLv6$H~CF|SU2h=yqxa~Y0##b*B*js"
    b"^Q-ZYYJ>1Yv%G(mvD7BVHp=PI8LJTjR_&q<eS3Ya%Ij#r6KcD@nxSDq_8h3gW#x0`&K}|ln4X@ahhcAE`oS4Uu;hxe1*#`1{tv2T"
    b"H$<UlwS+@0R%eyVAY~M=qj}@>&M}g|-{YPDLypUL=?|mfCbO$wlsM@WaB8kqFqDkRo}UY!3Lx9d9KZ!?Yf%8b<HsdSuF-QF+YMCY"
    b"w9HHbRpWlZJNma}=#4Z)aOw<%vM7Wz`Bb#4tH3+#-1KJ<tKPQrj7KE_b^S3~n~tNurEl8@j~*K8iP#6g<%Z-g|FsYp+*-MyRc2i2"
    b"8R(sA0v|_3xwt%qS7OvfEu4Ua0w}DMsN-x?1NayfA(c4EPfx8V5%37xC`*gy6vsoWj;#tT-qh`)zYO{Xuh<*(DvbVh*+UEoSHu6="
    b"J2`cgq%~s*k=s^Y$((2RE3Za=GepTQWUtIL^Yna$dco~_7wM2vXB04gV123YUmbK&0yNo5^4eC)<7CG?(WVu>-&zn`_y_ibV-JFG"
    b"^SBGpTILgE`$6qjG>zd<wDHsKa%><$1`UH5Ejs_y9ReJEvDv%G+%>`2X1|L&VWbrF&mhS|AVDGjC=l9ML)Itu59LgEuCWWG%YSNS"
    b"a!kfjZW-aL*fC8vD92y(adWux4F&sw8p;MdXbw<4%#kTO?nQ?h(+T#pz?4-ICBx7tx8ZWVaIc7!&@GX!k1Cj<F?D-Ns_(-?VQ)OS"
    b"h|6AxD(@qrr_tHMEK@c(zQ?Jo*_dy_Cgpb$KXz7!kzH?~@FP=H80E@83LhJfgfPEnWIk+Xk?S5(_8?*qSr8NzGN!WtuENVS<rCQ*"
    b"B}@T>z`Rbh#yL=R?Jk>-eUqqp8~j?kk!3b1hNHemo++!IdM1^il#k-YlS_8)D>aGg92+sl6rKp#@nVrQgU<fWOq^Xrc^-eB_ln!W"
    b"zr4k76NagFjD@b!$PPLxX#+%!3A@^4vt&yzn966IVCLg576-fzqeNct8+(^+y`av&uzEy}H*YN9HEvqQucVUfg924*_PYzb91O)t"
    b"46fc<@jhL@nfk>#-rK{Lb`RP#K=t`AM~|evUehLx7^N?9(V_bpRB{edR*QkdXgYeEcpR^U3s{X~;?XGhnZ?Jvk=xzdn7z3kR92+%"
    b"v{XKAX|$qevrG{KH92Iq;_xXE)c4ABhA0h0HgbGWbR?(&d61f+ePTLQ;)V5c@$je>uo5Hp5Ng;8eSZL>-zf;5QJ%)ojJby>r!4-4"
    b"Ij<6zs@JK4dlTg)aD+_F&nU;u%<ZV(84i}1ON*CzTp}=_-`Pd~=z1{chJ*1X>=&WNR2nGJqPT&M(<lDu51!KVkbPuB_M}Y5Ys>(H"
    b"y*^m3DN~SuXhkc;Oo06PaZjs!mdQGgGga{&+pNtNzDGSJ+|^9n&*UMgy^V#yQ4Kf>s+tso`=ieEuLnFs(lHnNgo2V?!7YA0Q10go"
    b"oKIA$w3@eH=MM7>@LZU*Ih>NOz8?i-L`~l)I~ytq4TEx7wQF25eATd%NF`8Kb%AQ^A%w32n(Bi7=aDq8ORbyxw%eg?JMmj-q>4z^"
    b"zNGudk=LMo9&g`0^4olv{&}3Q;}lZ(10AL{`}l4+?_qy;7DKB)6T(Z^$#AX2z&GKmkU-=v$>^5U;s}wN+jNQ%SqUwnUj=BB-K>Q&"
    b"fLUCX=|E~q?^7G50je;v)I#&bTTjo0XP()1JBakYo@%m+hdKZUPI@aRHSUNj@<GLuE>9L>+OAuw=}yiEZLkZSP7X03$-@N@@aC*h"
    b"y2t`XrQN-E2(so}m0DUdR)<6BIHanPC=_Qzk1#^@hPTyl8C)3d3#?ieff8tfMd1nxFQT$9jQRbe4zmhJa>o$le{~vNzp_-Ed^hsA"
    b"(yC5rxGYdrVsYw3!9#(M6n~~<?6MOuqDZB7e2Nic^(J!wKOqK7k;sf`iew1eb=5mM-dYrusCE=2JfyE@fnO*zJA^RD9X;M(evsLy"
    b"PldKZtbN;B;X@lOP4!JtZcWteOS0&bNHAU90YlM865xUzYUMfmda!FUlIW4`OpHDFPSgHJ-|s(0b?*=ztDSOY*9%+RR?rY=z#f$C"
    b"bQ4D_m}C++r$rzn9S-E6+6kDPa%%8`u*Z>pm~Y`cMGL;2X&P<_DS-c^n{;{Clg8>bkaI58B9dh-E#%-eAwJPZCGiJCc~h%MV1^sC"
    b"o~tA*_7Jp@%udaxQTMuKNr+vI_sl61xh7a?UZ3YvSSU+77wF8$^_?_<T?he!80HB09K{-&C^gLOv&5dY2?Oi}Ptw{;C4IWr-V?#g"
    b"Tt5{RE#L)W=M)v)?w)uo!IFwn!q@c&uA6oRUz&t_+O54cEXinVX0R0MHfW>R+6(w8Q}0fj-L#;KIF;PAh!*(D)Kma2*H;&=I-!42"
    b"F#dxXjOLwsu+x&C_P3wR_<)vVAv+x}Nd`oN<5Wn#0A683DFiu)dotnCH6%Bo9Qq1@Ws%frey>j^<HY#3_(76n<G-JQNLW}~X^LhQ"
    b"$`19C(h6hk=cfAdq;jI2HF@5r(JZ6fj2kTEOZNct+~2_lM_wB6H!_1Uz%oT($XJ};Si<o28k8#m<?b5<`n7bm%QA(Eo0QiXRBE8n"
    b"|3iGc-AFUfkjW`x0*;`H)<l>39Oun~9FTsT$zUyr=~&%LK_ai&?tgqiVRP_Y6=R6=a=c9=bp1N{VY7pm*RtO%HtH5rXjjE?YAHxX"
    b"H$%O>$HPn|43zdBa_w{^$zy~71yn&~`VeUKhv-+$Ib2R!L#HPSiI-yxGC+ABpE7p_H}8^zPh7Fk1-sHUQ-GocA4ec*OZ&0Hvq66J"
    b"9;`GkwhMj1_5L43vCfYyyan*z1!NqG^%o_gVNE)WIR{Sjw!Jj6$LhtMJZvmx^ubSA7*2}3q<SUc+Le>NDsX2T?V`69p-?nUDkoq^"
    b"-xJHJUsU{J<If~{*0ld262gYAkHl5L(^o^<{Slg`!Ml~drg=P$O(T2O+P~DSl`iX2li?XI%QF2?E8DU&L@gDDCC}&?qR-Gid_SR`"
    b"{i!Q@tx9zLkDOW{kPEDgOV_o+m?F8%(lA-K9!v#8I`-dr+JvVrU|3J{XjYJIOp|aY3lEtYkQT9^3|)w<mc>7FV)c%e89OUeyV3jQ"
    b"1D|8*f=i{~GSHcWjqJhgl(0;&H>ghK0C;+#X>0QJk`n>CG;YkpvHb}ICJnm%VPiROuGO*<z!C!u`wMszV?w)L%8%;Er8j9w_VQZL"
    b"XK+(h4mGP5Jfj!&dX5FzP>#PW1?P@sz)=8^R^U%$cSk1X7*MD<$Wgjgbo8N4hh!}mzLR<^d&~GWo*`YgkW%8G58VU&!e>$3W1=}G"
    b"S*7^@#P$M^S6J%U%tQ;g(m7CVrwp#g_<bpwUiA4N>}1j>f3Y8BK7hta^MVE(tjUXnSs%CKAi;iT9!4(Lrd|9!np!q&6BuD69>6K%"
    b"IQW?C)P!&LEpdj!z^dH|3SndBHrSa&FTs{XUPR{jgBR~xG`hj{AV&_|Zby|j!`#6!nr^eM&w*%Gnp*WuDc>G^9#9{oC}36bz1`Th"
    b"TglW4jKl2rsq?+9cmtg=BV#znb=CJJGN<DlNx{H4XrJGej(BEhebXSYzK(XKJP5_`s`i%cNFkixm>%b5TnQ^E1;A2(W0Y?_mJ9wn"
    b"@ZOi7wm$vg_Mj;kK@kmg#&5wAn>TzOPYDa!?<-H1Q}lomMY9!<b&~7Xx1Q%r3Wo7}a$x~Kp;@1js`}E@_E-hwNPUM1CqJH{5|_$c"
    b"pnDa}xp_jsc<xukI=oyBTT=RuwAUCvS2U4By#0sv?DTXAt5OuIT}^8RWlWe5ke53FB6-;rsW-TY_;wsUQEgriLu0HZkzI`4A5&Mq"
    b"{~*jaj*N)<*%~p0mg(#)SKrq((LEfsGzbgfl}|}K_pYGjF5gaK&m2z0C!V?+((BUIm+ruLsyVR$*3%?^j8HRhBXxnsu84kJ+f@tT"
    b"A%<UWfK_~NO~{tnbx{n1#DXULiddp>*bg8U{%+YvmFe3BOe23g=MFol;vmJxcc3SlCi8{InhwGfbkzV%-rZmWKM^<3B;c=!6Izx*"
    b"`De~K1(N{vtY2i*L5FgNcWZ2^`@1$29+OWJbk-5~Ga76Hw@BmvoP8<T^#+v5O7~b&FwXH?%;Sv3)3h{edZx=P$wbO+G$CHqa+(A>"
    b"6Sq#z@xgaq;D^xs!uiPi^sJgMxm^mS93J$&IN78}Ix~t;>@5kjGeIGwn|~R@{y<NhGUi?2dcGLIRT}JU{#hrX%_sFDbda!2+vIx+"
    b"g{vm&YV6C%=>&jh-SijZyeJfqmZ#lUJ?C*bPf{1))1ZwJi+~j?nZ3|4J8`KBq@GM<{j<X2y;6R$l8B)yQ;4nUrpEyMW#e0UD%ATX"
    b"VJU3iuH?*CUAc)pwD5*Wx$CabMQm30PWP(1`*}}c6&n6q@?sSu77CdZSDQQFQ7c6C*K|%|Q~pl-0v@Gc;#HLc0wXs&&lFuGdwD~C"
    b"Iv8uQTRz^=Ez7Z)=Kfjjt!kQ-dT*Xai!}~WK&k=re&ki@NPAHALrk_oqakrmTS160gN$)furxhT^eil3=79UM`3{KomN+ijw8=%a"
    b"^8)lUfFp2)o65vrjR>dZzEmzI2tr#?YnpSyyVR@EBY`q<nQOO!VV}}Ur?SFTCR0NSoJ~=_&3amPBD@<NQ0*0BwS}8up8hjp&<68`"
    b"QA+$56sI)&*NS^#%88wr7=`xU;nM~?s)u1-ib?oP*qlWvsWo0*>;9QVETVirkThq}aEQT?_sxu_Q`S!NkmFh)!ffUaUu(X)C@#N8"
    b"p@>#=6y%`poh<#Y<auYwywFoo@41@YUocWrdkF(vgcIzWjh)51X1L(Dl7K9U)@o0etTTkWl<q-Q*Cw;zVSbL+lq{_E96C8hjHY8G"
    b">m&_-^=aC2QPY5vzvgvxKGoHY@vSf<-ag|bvmoREQpW3{>oZ_&-L_#ITsS_89Sr(GYPMLM$Y@B$hnJbB-k9~Hr1XM~#F;VuYi6xJ"
    b"Z+2xP6#1nqn2g&<B2hXn4GjP(3K!XY?{F^+N1Wk|m6B(nhm;vm);O=P3usu97$=T=XvNK2!@{Kkj=>_dCA82`;?6Ggz{_N>*|{Wl"
    b"<_frc4gMn^l$k|jbh0E~p)CUTRnsMYw2$i4ua623L;{Uw+s_EQK-G*7{;Zzz%>$$}ZpUV>NyzVYs&jmX%LCk1p)~{&<I;Is#j!UM"
    b"_yxm?8NjDX5%qnHm=Jd=cF3FKXC<#RgU|yI40JXuU)zx8zlPOK-zh<@4PCpdmOv@gruapvWC6w$wRY?kN3Xa4*rHCAt2Ux*_kxtZ"
    b"6%E*A`z|=Ky~c47Q#G5fA=-Ub?~kf)qM3n(!}p0*ZsEhxO`EbbZm(ue9?+pYK?gv<vxf2;uttknRWpY%e$H|vhC@pagzcP@K<gGg"
    b";uy}A<!y$7PcLWqO4a`d9su+m{+MTqHc^u$SMVZsb3YMsxQO#>B57SmsRA0P*B>!T><y4S&KCZyaw8HED=1Q&q6VjsWsSC3yTUDe"
    b"aPr_@1}_T=9L6u-mu{M>Z;bH+qq<vc>{KK4{JL2!0Oh%ip7LFb!LkC%iU})L%^>^o4IzREnsh)%8Q`->_%g+Qf_H&cqSit|YJo)_"
    b"x#!#*OpPTf>o5;N=SW{mHI?0i)`YQ)?{g?-$_CWr^g|QJp}<ejDwGZS)a@{PvNR2XPc3$Ds8u?b&!&M_{J9ps^1Wax@e=q*?B#P="
    b"pc8kz5Zpz_TiCkODs>JEk5l&1M&xq=ob145djh_#4Fi%;3c$R;!t%}SyCRpDAH$G*AGyaZC7+obxO(;2p=7``!g&C<I6b&J_66h`"
    b"VDKS{c&UF;B=-SmF5({!N1mw3z;|o3*6*VxS(;S9F#F280DbM6xnG#ohZy`3i_jjE)A}W*!n&M3?W*L}$n!eT)l2<W%5#=QTR#x?"
    b"cgh~uk9Yj{91bolC4yVOEWHD^pcxAM#;RXXzj5GmfP?4ofi4R5Hw_8zaD7O-PRqnLd}R+-2Vp*coBEPpX~iAClQl>tw71__zhJ<W"
    b");~4W@q0||K>q|sLM(8<Ntpz}HDNJLARK==mqMDLgEbB&-WUdf@RPW^OqoLzEF6=(UUf7$_2?UK^UczYDQS{+@XIj!N$XAV7r29x"
    b"<*Q6===6>@CO)3f#G4mb95L7^;WQqs9Cigc(=mWlB!Q1I<j<v%g_R(5pTNJwJus8f{R3;>jiCfrcRcwS(%gBjJC<n}U7l|_0$|)q"
    b"{#Tacj@#TMO1Jd&QV#l_FQ+5<(r@+!eXs^v(ygRS4$7@{{l0(fB<LC`<)J-ZQr9XiQOc6?LHdi4B)|rnaNC>_9q-lDf|v*C;A*6F"
    b"IFdY0l_H3W7-21iofohma>miV-Cw7+A*ewGPS7N~U;feH#Nr<6ERV%v$lcLUvx*dXJhsmSvqA2w#`f5r@K#G_K1!{$!7Wa^?uv(7"
    b"xCRgwvs7Q}&5%ex=_2bfu}j?-OfsnOV;sOTIenj{^blGu*r_VX`f}9^vUkQz3y|n9IrUUV+ec!|I*`1ErXBb&zvPW$8IyGmCxUzm"
    b"=AY^>sfUhHP^<nN4p@=TPjprLW}`DSQ&@=P%P*{Xkvo>iTr{No&ZQC9B(N!>Rd2&3&?vKq&O8lNK4@el*1aCBStuAm*@CL4dJeF$"
    b"fZD~s|AMW5FKEmKld&@!+d^KzoiAD?Wh=ki#*{wDT>M5y*SR75`MMC%$Q^kO3$~f(t1uu6L2bg-Fy~upZ^4kztNmAZktc3~OP6>j"
    b"tU%cw7w5B2<P6F|G8kzEWwMtr8E4dX{-)(;9H^I^*9;zoT=YZ%qC|lfsJt@JodUgJ05aiHDFAnWl`Y*enq&oeD!0+7&_U2cG9UFJ"
    b"s~jVmbw^ii2S=!M`OPP9xTQLOyM5q5QKQVYu+Q42oj@|==tK3bw=u2F<46KJ7!g%Zon7M;(!EQ*<?%V{Cw(M6KM`FD`=G^l_Fe=_"
    b"uIpYi7~Z;Bdtr#Vn~l<^3~M=qCd97H@9wz8g~3oXqnN7OIm01Ta*pL=!2VV?lsMr?Rq@5Ux44l)V(uIG8Gvan@&74h%Vs&<so^mA"
    b"!h%zPX;tE*QZkdH#xhcc@Mg2qy^SP^<Z&bZuF)0;KM_Dp;c>g;FQT9G5509)wh;a;xkUlD-l05Tf@aQpYkXXB^W4LV=K}qsiUnsS"
    b"M@+-IA0mof!bH&v5&dsq!#hzXuwBoBRa`(VcIuuUI-K~=iY?q4Ffr94WHOa|m0#kj!#{<Ci82Q!Bmxlk3H5GDVW@(!1cAo+Wa`T3"
    b"h(Q;6rM~03_{Bo8O4E9>!Texug${@aXZdXH0JU8wxdiUZDJW0(Le^rIr6i{VmPKmp`z&^bzyu3Hd;_`NpWw5?ew2QB2AHHGnb&&^"
    b"i`GC3uNmz-el?K+u%*>&;odm3MjsA9Gbxq7n2p06XSA>k&%xhWgV>cLaUF__UhpKq3})tklY>u&)>rbWU=-Q4exnFME+^trUNKjq"
    b"Z724RH_g0-q^eIm{HLJ7R?kgbaZ%{0QW2+XUowTp%m)8dd!s7_#tp4O(x3%d#3)16hB{4lIo}3@-)J~ga&Uii?FM`rfl1yULp1K{"
    b"!_k6^|3k!7o&-g2O+gE*-W;&RxPOJvaan79V7{qYW?7>aO;OkUHq<I+<q5;K!yKmiXh4!fJOOeoGYK$&EcZ4#q=)pES~NWJ6gujd"
    b"o@i62zKb`Q2B!6N<6!Dxs&}a9Y#|Z`vP6W;%5*~*3T|mDHV^WPzE*%{&_rX}gQeo0h{Own41SRZvF?QNtwyYXw81LP3x4&}sA57|"
    b"F6+Uqs*$aPx+YzXnC!+^?{cRn*vmgr0wpTvlJG-0TS5jAvQ%ru%?G&O6jg99;sG_=IQ~NI6~daiTOa4RkJyEMmQP-Hm&|KyfYK4@"
    b"L~5Yc=bveEJz{r$p<gSht+C9j)D9oSz)FVnkd}hm1CD7KfkraQFX6esFjsL|!lrTU^%r1!cC#%twgW&_t|=;|J3)~VUX+&l{7XjM"
    b"so{K;k&7PiWf@q!$DY+HN1$i3sBnBo4R^RmQe@skg{BK|ON0#m-8PzyZ!T|MaB%gZ{uk0kJ7b!S)aqckpRfhYHDPe<PCEL~`8mO+"
    b"mojRyW}^=38;bP0W&L!zMMJP^U$j$6n$CY$Odgk4)PZUxP`svvdvpr9M2a>@)m>Jsi#_o^__oH5wW%r^*dQWf#K?v5#JGSCjYmc$"
    b"D>IB%Xe`zn<kTS5XUg+X&EAqRLj}jGlDQOMlFIiK&P%+00z_7|C92i|`CQd`aLDD>Ai6q_xV53g79BXbRsi+*ytS?jmo>lw0-`2#"
    b"m<3Zx>29~52Ef5sOs>96vZqZ=!Aip6mIU(s*v&Rwdz=WgM*jZ#c!YoFn+TR=YP?-R|C*QD_Ab>LHD`A=GJ`Z?WCa6PG0jd(J%%q<"
    b"nM_fnd89MlE`-t_nQ^^0T4Ar&j&r0&1Vj89TRLB-^&DsNU<RB_O-n|)7uPOUl~Hn>%q*3kn|yC-yeREl#+}m^?eq)<3O2E5bY(3l"
    b"@F>A*MNP546db}%PWqCf1-dYSwv*I3Q-9fNpHIrOc#DD{!?4HZXj@t{gJ{CV#n}m^#R_l2L#^)(#{(M38@@(kq#R#&6|nY{A;?f4"
    b"ZP)-g!gBckLpBLO(7yt)%^Z^4Hk3gTVg@6=xTf0UZrJZ6kf65Nm^+w?@k`}fMbfm4PV6=xSR|A;R{+(FKL>A)OLi{-3Xq##!Ze9c"
    b"sXpzziICChafj)ot8uz58a_USL>PjC(K4YI+;2I-`W<5G30IMqh0$nnhmwtyDk^?O9xe}?@7pmZx$#zefU~8R`2KtZx8g4S1ERD}"
    b"wV3C*)>e@{dA3GlBBlvX>I6hb>~e#8Y9A0v!%|$FRSTs5PcUC|y==IvGVFkdY=L?)_S@-oL93`Z%pZF?vps(u)gx7P@(|l*=@;j6"
    b"#L`>1M+UYC2G8wx=Js8jyBX{EwbW0X!!Tw>5wqVUny$BKU19be<)fSZcUO11lv`4rjD>Ayfts6DV3iJ#^#W?GI9m&+C)y@&)7Miv"
    b"9Q<aQwIn*Ej<)?{EH<6vZ(^A2GVNR}BdAXJln~C_HDwmhdqNVlDHZY9S~lNO?Au&(^rv4O{iOEPB+~NPyS4k+hyAz)=a$uSOFZmt"
    b"M0Au^J~?gYNvn`JH?<v@Zt(XN^0P2jMfTSd$Y$(Nxm+br5&o^pEi!*@uE^x?eKvhQZWu56tvaYU3@qGqh>FYT6KY&<X&4l&gDNhH"
    b"WYXWi$-P~Uk0i^MS<)(xF#0Ps{b7iU`z}Hz{(ry<P3KR>2$!=xgS@%o&mf1=BC<w-QjnjT_)<Ckr6dA$m#rVkg;XO;7|%g1j+Xcr"
    b"yIqYM@@IZLPJ*Dc1wfm}lj8hVK#oHYffaayov}eU_%+0gr#7rfnZV(RE!eaig|a4clBD5hwO3x;C(%gg^=2yzXYUSfUrp<A<B2nt"
    b"Jp*r;x#dU=f6T!l%R~$n>S*vqip-iNmV@GDt5L$huAVTB|1hbnYJ5CgLxQJVwaY$|#=cfM(jIkR*+TI0mzw1domNVAeBCJAi3BkR"
    b"@Nf38@Aes8ZbIUwOZscuDn|Tz=soipe}jZa5lT%%t=#Gr54HM0{Z6bVZEd&7zKB&%oxF3Q0c?+9ZsRE7KC_L9h~PiOl=D08Z*$=a"
    b"Z7`a)5KtB#$J9C>E8Hv&0I@q<0hblNShrMMPPNmSb6Uu;<55M!y}E8@!ev+4lFawXPjas}UiEAwcYy?(0TSt_Lj^jjJwnJGzL<b|"
    b"6{V#jQ*K$!7es-r>Kgxk!b?-3$Do2Va2fqpaAb?byX*9oNxcynySE=X5ckXcoZiQg##<Wdb`KyWq(e#$99D=%D7A$UK_*F(=feix"
    b"lWbSAorsDj6z6Fdw^Ix9&V4HqPMT*|91euoU5(x?4Qd2(g5juC#`2u96K|%vjXmVgNiX5>J)CZj&rq*Lq3iO1Z{WRC&|*WHt5$u|"
    b"i$Q;9nrPzleYT%$BswC8exxhj3B9P5+((TE?8L|H2e1oktRv(rn=GGU-rNpd2emkJ)e?6dr^BZ?gsiS$5Lta&>({@kfRe{!w&@TG"
    b">;%2sU{~A>d;QvQ2UWqw5O)h#Nh7yVI$vMOVcL!>F_ZbTOQ}D-2y0xx4O1kRZ{c)NM191e;On??uq8-ze%yf|)>BH!@~XY=I=`@r"
    b"5dB;D`<$5JP8|roaW#zBOf=7^2R+n(CVI>W@j#pK5J6zR9N7vxKWg)w$&9yVuQjS@L}`DB$PYJufpK5Sgg1MAF<Y<5Fp}+)Q2PPu"
    b"%krgkDqBzZS;YSCDxDDO(`Ar?_*}igVY^Hw7ZbdU!w}6Qqi!PkP%K@#4(!DO<{@!nYveu3&fr(NFrgk2)wG3DoV*-Y%hMX3`xNt8"
    b"S~|>~$luNZLOX__fRz{<PPl<==27T6lsp@;){)vHtKc~+wZ#ghnq({C3YQ}DcUK5YMWH_n<!f!@Zn@!P19XGqSoLAn?4(Vd=^=$B"
    b"hYkxywhla`qHABBC4=!^FJ&{gMvvNGXOY0WhSHNoY;uR>PfbDIIH!ui6SX}Gq2s2Vf|+u6r$(o=a=k|kQusv?@{mT%kuKQGFvqZL"
    b"QXMI$>Lx`G4HY)P8e0Eh*_GzH3w2{8p>=C8>rYil7(tetI)&?tE|w-r`n>BEhn&p?cw}{HC3>)#$s`MIDn%MupgLmSzT+qMqdtt|"
    b"2B4s$&3LiWIh8as4`)!RELoXa_4>YIX8YTc--w{zqAbU4MnIhbJbbKNoV0trB(X5&09E_Ec^S+#nZLOI+8m-$yM-*(e9#37GNzu3"
    b"{{5o3751}6gPj)D<I%ZB{2)2~;&t4eUAI|qAdm(H-V8QJ2c^4-s@bT}H@MqhZW_?JvA2eJp1wge>>!0evRQ9_?n^)Rwy=c3x86S#"
    b">~(Q}-`Oe@)e6&k%8W&tQ^JJS1s@I6etX0i5qYEf!<DSL^=mUILqO|o(U0@m6DoR7JF6<gZ=$+gqCT{6p08Cl8Oalptoo<Qzt&#u"
    b"7UA{)H+4m5X;2i7+S-M%LQb2PACj3mH1Ldg7N8>a&~c1u2=#8+iid^x%^RVKAx4a*ED=!_bqp)f+nhIX7A`XX-gTLixY?xGd>zAL"
    b"X~kOwl1-%s+aB;6i&Xqubyg=FoS@J(F@CP`UXnu!Ls!Rdq3j3xY_VWlCz6#BY3f)H)1Mt+XnNdArc)=comRD_oB&yBjntGu_H4FS"
    b"NgYW21^F#2xDth~uxA7s0D8Tw$RW8(s}k4)E*cnzKZG7P!&u}V6#7C5r{S4qu7N}p#mF_-RxHzbH1aM(hzsQ`rjFoO9-b7eyLi5^"
    b"FF;=rc|l2V!4z2OO*o5(8W<pb2?|Ze|A9_A4Nn73=ps3C5Uq`7=<l=_c_Pr5eFf&5)X%JD+=&abipPF)?{wLSZQ`z2SF)Q4!%S$&"
    b"+l25zD;x2R8fO_}Qy38TzTtKJ09&o0R?7XZwx~l0vA_McZQH;wud6k#d4vwYw6O&h=5S!#Z6F;Qbe3KvYCy-%trAlK1G*DktJwx="
    b"e?rJkr(2#O=@E!6;H3j#lV{Mq&e{`b9}dROP`^oq8D~|5e<kf)o#DRyId$p&btTvy@|Al}EQ$m{IzE24mZw3x<+oheJ$vr1W<zN}"
    b"HfM`3&51b>cgRWV?0DiQ$p+^65D550_{lGLslhM;G9UUUPeKT0&@XN>xmhO=|9{9MC<t%ep~Ep7j(pj=@+Bo;h@6o}oV$T(q;FN%"
    b"q8D>11h$K;1K0i_1k$3!F2vkwM*E(tj*m;9qcna8dn$oPZVzMXbot>kW+<v5BrfaC8b}h8<L$ZOi=`bI%qo4uqO)lXjz1e)!t_lZ"
    b"(J+~EbZnY%)0d#x25!{G*j130iQoTG_#z^B^ZT0jr9z!$M(0%iw;){6<H3iyVk$ci!sRFu94k$yQ38iYw3lpD422kY3X}$~(zZ@2"
    b"6c8HoJBE3RpUvu@&V|>Gu#+E6Q{nF7<WYAEuI|*ZxZx_QB7I7zVzW`VFk)yD0EZgi;S2J9OUsvrCC;rrQaf&F?wv{(FqFrARBr7*"
    b"K_kq>HfRH`*FOPfyX(l+1z{OtB5Nl|QQ%S7-15$-8nME(jNmG}n0W}`)BA6vC5V~JC%7jb#1{utM}#dr0w01*bp+P<d*C_O02seF"
    b"xfvsnYkKcv;G%)Z)kiEWn!Zx0ds-!1kQ&+ea_mnGiln2tpp<X<G^P@DC34G$!8rI_47MWQ<}5!2SX;vLXk=dy;`l|PneE-6G=prt"
    b"YhUq95*4G})W^fj6rJ?M<;5Le8=op{<<f(|yW}#Gm1SA4zKs{)xu+7cotFI>AelTq+yAc7qzjYzU)DVkheN&KLOg4KNrEOb7|V0w"
    b"H&uFl&>rr6YSx?ubQlh1!pep*IQSl#?-6bg1>)Rd)raUBr~Ln4Xv*>N>K}zMMc%{GGWteF3J{7fa4?A?PYtw|@==>Vx%A`v%NMh@"
    b"NPDB(WUa1|E_X<z8jEB&oq{0o4TL02PlCEWp;bcZrO<#`owjWj|2s{B{Q*48&!ke`WLddd@{oQr*tA+?Tn13|j*oM{w9Z@mKE)_y"
    b";E2@gIdhM3uJr_8rsL%?+*8vlKGnXRsgb=||M-lj_ndkH$0Lf732#^K+lXQ#iJ>@yesFWLUz6HW1GZR6Q;#Fy;^I|5j7HS<%c@N<"
    b"*Vi9c(Gs^4j3_3$7{Vja-n|h>ak)uORBYj?+VWm|i>FC?BU<2(`p?ySDQP3#Q|y7>z}bD!+VfGK=M)A|<3xirJb|Z-S5cfxb-5G6"
    b"FSGv2({86I(!m>kiDPQOXj5s+NI7Khn?P4{T)c%rdV=JMVC$8k6a4~~xBcPW8FFY>r`>Ojs9ej5OTS0?2pFcK_(e$jmsj4X-e<t6"
    b"%cbI$3Pwopp{t?_A%rt+LB8v~Bu0I2ZrwnEGD&Oh6twuZ*o*fAo7vE_JHueh((GdAZ6!^9Rk3wh($hQ3(iP7x7H&MpvKv9T4i%Kj"
    b"G4v+$F|O(EJPt7;(UgqP1V~8;j-BZgr$NMxC3m;NkNBEi=B{J7;dE=_&C|)^Ruc0*b2~)ql2l<{g~20NMgWSggI)U&VJH?e^GF{)"
    b"R2jRvrI9t73b5d!b~TBh#gi+RD=@c4*d(`BQzd<qG}v^`VYTEW8PL8mdJ7=2?=@HU$BX2gB>06a&lwiVi%EL;yM8O3qq`KWC^QH9"
    b"LmIw{kGXz$F1P`Qq%!_Z#P(omc`3KNs(gh$Hxc<|e}Xw}&e0y|kose33Ndy|kX#)@C}&Ld_r>$^udv>U=BZ=8Yq9zc66nATD+v(Z"
    b"mL^m5o&}P+sTbt2Ka-)gNCp$+zma92nPw{{&T0?^ENW_cH=+Oq3E*1ZY%m742buIZC`?U%hwdNwVc%-}z@}j-kJX8C<MT7Gk9qGd"
    b"uW7-GaHJrRLSRy<y#3**#r{NdR1!MyE>q(IgYtKZRjs*ZC{FXAJP7qozt}UPEyO!Q#`|?x8;ZK!g=(mWsm(Q)%UP~BbJlmY$M8Vi"
    b"ya#0xU$D_WkbF#=56-o*s@%*siSc!(6R&qJL%NjljnOLToH?O>_WG{Ug=8FAbR6La2(B%jR7Sc#tJU@^!O&zx2g~sk%-E`TBw)H&"
    b"1<@1V+tFBe^3!-)pOe<Kc#fEoHfWaa>V1(&NZXk;>rO`B+W8NuldAS=2!yd5p}T)*Z__%V^g0A6snV84)a@2sRWSHJM`DV5A$p`#"
    b"51h`#F_bwQ5V6V<{S#=vEvJf+0A1rA2*mb8%~dxa4)HAUtyDr1rD@`Jig>aPA3U`$>(_3~(iap>J73CMKg3%G=pB$Zx%N=AbEv%m"
    b"AF}9`>xPYS)J`u0Ah9g4fDsVOz@F%^0K^Hm*$k>}Z|}jJ%)dmH{~u^FY8jUV>K9W2VlIas18G@oa+S|M2^CDxm%hGBM#!tkzk&}f"
    b"U3X<M=uEb`MU&!x4Y1VC$B<8Ko|#e+Gk}ivryAXZi<)bu5Z921zTbiaRRrxUf#V+wD$Y9OVt#yN-o!5M+A&v=uSlL(fK?Kt;@~*W"
    b"I`4M;96`QwOfSxVgWD_~GdxWH4;`l^$11DRlFgZ=3;WYAM}hO$;!u?>ce3^dLE`qbOVHVl3JYoEx?e;qTC%gCvPAB%bCH{3yR?Qj"
    b"sxD<|DVd(J^vDl27wDeE)g-|Zz2yaufw1Fn*<AvqhO9oiJTxWWYH|C8%dO^+vcIAlef}Z30voOP9JxwlQ$U`+jK7}A=IgaPvqMaI"
    b"`!^E;on|U&_F51kh=|oy68BmqY7!Hg*X1jPZ*{w*C-Rbpcq1}$mzDIymfbnWuTE>A#2g_SLv<R$5d4>hw&`)=<n_0(S{0@2Vz?rL"
    b"Xxo;d-3EWNN){hD(@JI9&B#k%{^F>P%)iksPt<8}$HR0Z0J_>eRIKLPGm~MNmDIauhXWL|R2~K_xTJ-DFumvFXm|IExAI%71R1gC"
    b"_wSW*7#fmS7xNH)ekKq>kM}h{`>0GT2RLdT>CL7La9;{vsSIGp!3z}el`rW90<{SR{Egd54c)=G*YZU_BjfXp0ipg8mVE#82(RG9"
    b"qv5oR4EZ^nlbYhT#}v8ErYaq;0RtJACqrPJaM1|Jt|(_S*HWmeol#&<bGB%jJ(@YJm1-t?N^&kxgK`L6_DeO9SW-yZnrad|5uOq`"
    b"3Y*(>7Wk1IFT`h&?|kF-1l^Oz5Wp|ZDoR-)eV;<2a=dpDhvw|fGDWSI9k9Y;Sk;XoEBYoQ7<}EJO1hR|>^1*+bj?B}2Oa9%$`#_I"
    b";y>pl*6$Z8;**yO>4T=ZLcjWKfIMxR@<@bz29h#&9JR3hQ0wLqe-vxE#`Wd^?(NJme@@5lTty5rKDaPL9_oK+tM|vIoWuj-wxi<s"
    b"*^au-`RGaZ1TBOMvlN!oJCbmx&4G-^k_(lBwm?S)%M6JGu&~>`RacV-s-^K~{a+mTbzk<Z=R7whuUNX@z8}c;Y$t84z2cK5MtlOZ"
    b"2J-eipiQ9D231#_H-b6N70)W-XQSY_D+^rRO9{=)k3XTuoCA5?sDFYXlCiXNsjRdnlTVh)cuh7_XN_)pIVXzsB1vy)#wRecj%x?+"
    b"^+E%HjJn*D8fcgGl+<l8PC?UfR1JOhd=&1mi7KyNfdRYernRPF*glO=zo_vPf^NE--<gdXhqzFVh%AahbAc<<-TN0dwKMo)w3rL3"
    b"(o=2Um&RMOa5N_p3TD{NIe@rUoAl68KPwzIq0Urwj-0|(FmIn-qYD4vFweVfSm~aaPrP;fhSyuM7*HiMisNtOYTq{27+@odzM3Xv"
    b"o7~ZXreO4}VcpdA`_?=Pn3yT?3F}o;H9qg#^VT5`n4c$j_;;+s*de@+JE2<*BLfnO8o+VzLwN~-m%s^39R$)6tmA`2y?v2W8j6<|"
    b"bL_zwhDX%-c84G0>EHD0ky?C3_(`_Z1x5N}#g~@y@fRDb8~x0+(*ZXmSD5#NjlelODGpM_!P|mW(I92lqnaAl2!^I9;3VX6R>|7i"
    b"U&R$k@pjkkQIsS<)cK^x(Aa=tbV@H_tZy!qmXEEb-}`R}L|2v?byS}#yaC8ftD>VFe3`f@i1eTGP1!76;zA%qnj^uObou$B#4t2+"
    b"6zDo%<_yV*w>N+=qwlVe`3W66+agj~>n3X_$R3thKEd%4t^h~FVCr;GkMVOwZQI4h=X~F_r^2G5V){6H=jVDAMh(~3ixl6yF&4MJ"
    b"n8D`427%3gPp|64wch&1%m8U166l`hRov#%6)y}u#G|#pj0;}n3Y6$@mtQl7%4jF&m7r#IIMq|qqGNjW>NTln=S;VLOlER^ENam3"
    b"m@+8<in|>XChmVk7|y$6KbE~s>K;)3sU0fDt<WP9iY%axwvO*)4hVB0XK^9CMULQ)r%?(5Uw0u!s8QMuu{6p96Z-F=Gw;J7K8&f8"
    b"+{b?TF*&&~4K_`nQ*1N-gJ1snBljf8Ih1aO&6C=`{qUskSGKKXv<u`NV=&>B0^?L`UyO-_VQ~?kf<8Ep(xjXc!J|9L5{FHsl$G$o"
    b"uA!!jrkU)0ecKVCq$9)CzZ(HeHgLm4;1q<<d4>4e&-i!J*&?Qh?~nA!{L-id)%7{EUlV+aZids`{O-raJ1taZ@V}}V#B*X7Tu81o"
    b"-eB+2Zb8Cfct^dc9FsIBoLwd+oCiA%XyJ$|=>xdqc=;0f{`@^`@xoyfCS|I)bz}|gh1z-Ws4k)C2mY*5XVwH2K46IJ$c#dk2!q$_"
    b"6pF-k#{Vp#&=M}#5E*866*PMYx~^YcC#lZ_Y8L*e5Ds`qRkcV`6vy}vm(8ap83HGD1U~?0i6^hX2udhXV^K)^xu;nR_dF%`wmW@e"
    b"Prtrjx-wgaG%gvV0$zB4KZ7w8x>?Kc4|na`0fxc|9Mq=y{P%i+D9jY<@|teIZ-U=9@DJq;5aKU(sY||K+VqDme22$)u7e}7ROzwt"
    b"&qi!A|8E%91xW+~{Zjp@r<KQmv$Fkr0w>t7z@;@t7J3$n_O@U#01ayw58>Y#+u+|T<`!u9ct3qPc2^UN`3bsoH3^XPZ4B2I`cIC#"
    b"*0E)x$)x-|ugDX;0Q;_B33Qk+B`dt-jZw%2yDpfMU!_{2*w&-f>jwuUA<vslDr)-ZEIF9~OExbVK9d|%#_as?k1-Wds`#@g;kVa%"
    b"M$dgSw6xXr$^xP*A$}`fD1V+xPMV&kSr!ms^z6DvtGD>l-8mb+?S<|Iz?kK?U9A-vpho1t%GlqWaf^u^6>5RkBpISv05|8w7{Qfh"
    b"jj!JcYrUR+BNb5W8(vR%@b#$h`CE^px;t#+Ra598G0%T<#f-jubo_-}n=2yk2FJy`#&m0{5U;HW=b%Ws0ziPkq@2=&_L-wDCmj!z"
    b"_Z-wa?gtO!rlA!cVYK0!rM}#%*vCHGhfO4!n!_dtL`*ISu1uxwx;pQ-g+Tp@$*)m!960fhBlG29lIbPr{Wx{xzIN6w02av<=gT2u"
    b")p}KM6P;o38w$vP9UQ4hR88~xCS0I->1wrDmk=~hvmic6T+(^)lE!RafUor~Z(LlWh@t7XrQPz23^wQth*gdU{m?+jW`|oFOoO0x"
    b"t0w_CjdGGc(Qf=H_Y`jt)ZWXhP<MY5zlsEPQ)q-ZqM7@}Cm@|TP^Db+YAoJ2AIctC^10;e4$J<c@uh-cosEuf$bT=V5ipb)eR&g!"
    b"otxK|AneY>_UzL0_nw@sWOKDFQWZ_XIoaCy^F??gD+(13qPWOflF-Xd+jHuRADTw~8$o=Jwq@#9#Pn9N$cCsX*ELE95#S>b4Kk=l"
    b"@c-_yQ~X8UpW61j(^XWA%|J{xu7102_!Iw%-V4Qyj)pe;E=MRWP+)8AIeJ~Ba87x{>VSF&8lBIf*}38OSfv(hJ_izqy~1B^k42}%"
    b"=ROh!+k}<nyX>-0{$Xk|_qraE=#8yWC=N44YKm2wy%|lXd+Y)twdyE<oKBOLPCMJGw*Pb{P_Of`GLNbDcO99N4AdhBX){5-?1mkU"
    b"g5h+0I`t;mVbc;jf-@*(Amu1Ic56r=p2qIlDY+SZYEjAp;X&V%Y=&MOaP)tEyQp1+8HUK%jUOg>5>ZO>F?E$l;)eqL+->VrW1*0-"
    b"nzGgv5i(Tr+=$`M<Yj8HDZjT_c$dn3wK-eA?Uj-z0`^uVC}L<(qw4kAhh|msI<PF!)9^#L__V9S-+vHU#_yO{j?u?~+(sXhCBE0D"
    b"NrUGgz!cbBh2=em;spmr2;CSfK@-g01$$!!#<H)=M2UWAmc0J#yW`Z6m_)mnlG*$=%a?Oa3yBxMUX?ai5=wZIkmBWoZKe*~g+xf="
    b"cYmf+tg>ZXw^R#I*KYk-Nx&xecs7Ph<-9W%`*+k-i+P^>J!SFQEWgpw$z8zd`qC-l^RPr)2IDLTY81<0ebLd7V=~fkh#AofV>hKP"
    b"AG=v3`L&VT!cf0q0dIbYn;n2v7k-=N0CuYH%Iq=zLtT9NT$BR8KRz&=DQbtN<7p{5?{#wG4r7)6s7nbTL?qAwK=4|Sm6@Zn2bKok"
    b"rSczY_AQH4a;#bNCU=ci4Wo-%Y{B9EfPgvn-QBHgSbG#W&R0*ky$QdA(^Wy6qanhm8i%qig2Y@T{1(yn_8DpgI788ey_~8MFekUf"
    b"z0#DThf!r^n)a5Km!o4bCTMTp3b74Lsjzc!^9T(jGG+npB!hx*RTsE;HsEdm2<u{G17iN6V-L8f?L+ruXv-Y<!_Iu9i#uYKai`ha"
    b"BD^P#*oqD_qCeeP7ur%VY8cCcNMRBgw{Q>}ILFGG=RMga(#U#>nWRru$D{m<mdc3fTBt;ub#*|ImK*yH^2ZHs=}GEKZE4v!M~sub"
    b"{boKT0BEJcM=qQ{js2+PoYo>}p=-3%hx4N_lhV(n1C<4#7Cd;yL!V%s{P??`g!$K&n|VThVIY_({3x$kNHr=)juEboFH%?n=VMv-"
    b"gf&;gFL;RXs?AERPEsZFH|C(ndH6hD;B-Cb>T+VY2iLG8dC!hcYU#iIC|HY|Q$h~eA*8NKK4is-+)EOW9nOtfcxeeQhTwJ%z1Eub"
    b"!P1c;&by$Ie%(zon8&7Pc159t&rZ4&*2|N=OcHB8WZaotA#8`3<&&~RV9Hf`QRh`uGU5P+V{_)eMDE_O`e|xk3-4(l9?9FkL&uRu"
    b"o`U_A_G;k9x-^rsZ)%vl2$jAx76DiF0iE7p9_4>uDf^$ocs<&TxFJUmO{36f>vdmZKOp9$9_LqLt@y~jaeb;;gzp0?p|L+xbJsw*"
    b"ayX`};Dk^`IJx)VzS@!Mn?_Hgu=&>pT%MO<_l=vQVHD|v0sH>}JYcE<aGY_3p(E#A!JrUm=`DQrx|siLs62Zi_tVRo&-ph9-R%RZ"
    b"XU^{;NM-52v*)FNms!tNsHR<j^#o>CMJ{V6-59PYA~&!weeUlA28JLv^=^>Yb#SGj4LLf&;*?o1Plri7Y7SSF1lLH11YC2t8AY~t"
    b"NTn@34UnHOp)cSz+tSo1-v!wOIkd|(G7cDCT4kR-k<X#}CwX=sj{}z(q>a;Q$%#}KCHm+Ki>v7dZNCW&6v?ky5(G}%?_!KIS4D{S"
    b"DcQ)|n<oY^gCOPFl0ppC4k*)dmNEovIQt1Fqr<p_Ru2{AyJYIe@Fm5#B`eKR>QRYnd|H79v22k(Lo|UeQcRqzy3DzT=omF5;I+{)"
    b"fY^U8(*D4Q#<WlRw*meaJby}2Hy%`EiDweM4i67(G2|lx0(jaXADJV?ZiJiPhl4%dL7eqKng*S=f+-3x9npPzOYGK55XSwt^0eh}"
    b"-%~$^F>kO%^6wHQ$s?EJ>Fm%Zf-J?+V9weCB<QH{0@;90d!VhgXJS9j_Z@~{D}inByXqCZlRMC>auLe#+gG19(ofBDSQUz%f1bcT"
    b"Jb&(r7j5jeao=5GEc2!b<X&$UOxXhJ<3Zj2I3EOXxH@>U254kp{E1+@9*=KEM$TABIVm`#myu~z&c;;Gg5FRAUD-l3{JJb)LnVqX"
    b"YIg(OTyGG3Ncv~A8=XdP<+M{s^9uo2Y;@g5*X#x73|-EiA52(At1Wy$(uVKrB3l()5Qq877NnS*Jf%hS+6X$GQ^r2g3j}BfLLP=n"
    b"&3guzuq=%2KgwE+Z{k*-dv?UZXMv0c3i|lB9`yh2sIY<jo1EJuFp<EKL+?iRh@5Mlnx&sDVwu7F7Q&9>^=45QkBXb-QiL8N<m3VH"
    b"QI-eFpXVIWRnrx7WZP4=_f~aW$p`w{{_krdrw;^i;yF?i8`-uKAD<b_6UsDCjs!_z67_eOoKy_t115ipSNLcVS(bF5UK3`&{)M0p"
    b"{EJ%jSl)l{gTZ@<6!!}c4SZp)A2`U)fN|Bn^)V}yh#hMbKWYERZvKB^@ON`sx*BQRW0QQ}$@b@3`kuB0!dg(SZE96(Q3oGwG83H;"
    b"jSf0TXU3iH%pc_i5C}gz5`h0P3-*14Oti1H@%gm}{BV7I##Xm^P2SmzrW(z(Z+8PpNbcrO8UaxmY&f_cAQJBdnJV=O%Byc$)*=$p"
    b"FJWRInNTk)WJb2iE9CnG*?{{Q$bDj&Mpa1iimcWGTAo=cGS=@fvo+Ilo=76!8XX+Hi+Hd|jvV{o_HHj`2H9_^7xd_4EU6S+4++Y3"
    b"+g<QmXDPit@&}6Co_^%&+%nDjvfD*3eHJZ~Jd^Ph<<~{_H>utLV51Jt<Xp49ob4`7R3_ih0&?F081-p%>Ax(67{&%0>2@k3Kxm4F"
    b"vUg;E56L<GmgHMbem+cQd;0`a_oi`lcx_7@**jKR#{SRD;+sORG6IUY4^JH7&?=-ZKM3_aTlXm9QcB?HHa^xZ&~&Q}do}n-2t*zX"
    b"0)>sIdlmYeBW-%8qYsb3Cj4o{6&e7G<aMTt#GzSL6KVKS<bRT>!*=-yy;)e#D*Xwpv{Y{J5VzJ5V@R@6`<JwPY^EJ1AT9$#U?iQR"
    b"d$MM_Qmj8qu%K8{rj}i2WrW(UbKL(a-F=Ba2Kq@*5PNV<j=6h)Xju6tN+B~;AJRJ4IbmDv=D0_cX~YIw7it}yn}`R^W=R!zC}?M{"
    b"lNki@Q`+~#gc)vBI&iUzW~8#02*dG4!Dr)ML;6Wc__){-vLPVSKH~Zhvxy*ZL2FrT3cY;)Wd(o8_fj(R_a~uN4!PrVI%|3}W^;6$"
    b"?YGukJLkjt|1v$@LfL(X+08^ok=0_dfSsw*p*fDX+IGq;NxD@)2H)d}2vO;uU<j{q4T#T<xJ!#_?D+9mAUN_>9e@chLaQJGxmf%#"
    b"^9Oz&36bccGYWi__SOGF{T-)K^+M_>Ay_h47qyH?Q~~8fiKcQmEoT{)d=T`@sMn=1?swoSTXY+6jIcX8d2y;dyA(@=^!1WvG_#&c"
    b"FRWw?9KlG6cl|1W#U}snjnu%0b@~#>fl>6oEWvmsllI*Rz&qE<Q3Q7Vb|WtP!<BjV1Tr@^s(h(}XHEkx`dWN~PC$GqmM^*n)Y?Fs"
    b"{>;F5uP3kF8m}IB<^+<rNLYY2=;K-L5KZCPKadhx**2F*ZXhy2s1~_Y4s#S(+_@^%^Ik7S+imQ-#QO;9Se6usu9Ygojx?l5DcEw-"
    b"G8x>3A8a_Gp>-A}H=m8o>r^Y-d$Li>{CZ<Mf&xGX9K}M0Z;Cu_O64u|Q=uyHE^Sa&<&?Jmi-h4EghayWZN=8uTrAEHF@E#cT8*#a"
    b"?M)m9nJlEX(i@V@e@GAG6)4(9_xrHAx+zoBCu%B&*{6bYan>0~t9hnlG|BKR2PHs`n!~z;CeE}ghlQxwJZ2F!P)1d*14zfm2KH~C"
    b"rYo!_<+B@wF*9w?68GhO=H9o)@(1A21Y0fgQNbASX9VY5bkt3i=`_1HQel^A&LvhH<=whiH?zw~MU`0wadfm1u<9)jxE!`DXP_N{"
    b"lwS$K3sd42t>WoklI>>q8Dd<D4@VD-6!!ciQqRYKh&sbWYw8qO`P7J^gDU*naN}`+VezN$$;^j;nT$JI8&fiz^pQ)Ay8~;8!V~^x"
    b"+p>3Q!ew?t%0v6KXp2-^Z)NlyuT2Q!iUUC?1PpT|BG7+2d9iYds1RtSRP;ucv9Rnm`<wY?$~1PH(#bnLgC5ib%pZEQo9*%5!E79Z"
    b"=KmhvN*0_vj6bo@5kb#@_BM{{-LQK~P+40!dI^MS<Vnv6{LGJhIS35yM5i+1#4VD2j17O6d$7GI2hot|%Q2b5)vZ2;rqI>IC)+uF"
    b"i)=^UI;SUp??Vch@Ib{K@sn=L#>mN*#|UM_B9_D6fzQw24VaO`<h<Mkep+I_Y|QpNaX!@58C}PzvcG-|o8OD7$H$KGAQOj-ZWr*r"
    b"?c=(pJQAOv0I=oWB_9<MHHA<A<{2d)PO8{HIAkV0j@i%kv+B+807(i{odt^3Npuy2cSv0ME+T%&VKyte(d?~<LGX&pQSJ#;yE)nl"
    b"hAw}zP;oNriUJ3qPE9IIELI(06v@1%X$-wXNT~GDae@)!k?uv34?euqpHJG@D$7Ir-ntROVHH{mNA@kF-Pqc{KxD_|bawuPVCwlZ"
    b"$9Uc5%}#acBAP~joNK8KdPIyVHv)GP3fF;66SXU^MjbH71WbD@h3?iw2%VtTbYW<YqY_FN+LMZm$3)^zyO(}ckwX+w<`zR&QzVU2"
    b")VxW{t&j4_a5r<)70WVx-RYBF7j1o#D_ZJlu(De=Xz__aeK)?=gyP6<@RQ-Px=evG$Tku;g;`YiIJk{;3PRD@5y<M*#!hjix|PZI"
    b"G*CdqScm){CU!pV%d%VKMt-A*vWgUcJad-J8aex_!c>-*{gq6}uqiYgTljU2K+-tGAdWOF^A6AW6|x!l%);yN2=+bFIPUt9Y6u+h"
    b"nZ?9bTIw%Cg365}W|<Qmb|5_D)#DNFZo^(&EUI)k1FY<dpyEki-DF6e(_uJWI3FM9ql)-RgE?6W7>pNZIg2tET70Kt98jtrx;QEM"
    b"V>((Ii09~S(!TE6$-4jvX}zYL5E|z+;?yNQW4wPyEXT<rXZW{F+22<sK<!VRauPGa1aH^DA6i02OPW($S2!tN<SQaiB|?9v*j)Ep"
    b"$kQ?XPG>oUFJJ!36&G|!s$2`7i2wq4XZ*^dobd%lH@I(GX_D2sX<hGkP)nJYeSEYv-tB!;K}BAEHj)Lp&hmJVOxd8Lwd~+lWH>s9"
    b";Opxw$(_X(Vhga7hx5y(+8UK@x~A^TwG{^(W!&hAfaCRi(|eF~97RXT8cT%<K$!3AzB|H<xe#WjYA}W#BB(V!+t++%OICqvuAGk%"
    b"9)#ncPB7h4OU4Moh<-c?%0#eWhBemH9JS|Fx`pzb-X8-WKjM;@d<@!}U%J8!P0L8G2vZvPS?%0_1(T%zdxj*K+%tl1LvojKC%SZU"
    b"2i;5IeqjYI3`1DNd&`+8xfw$q-z3yQzVaRa-5rW&08f=n&865z3&-3%>yK>70JMF2&87iI)FQb?oD3Ba!>G4l<u>+o#k{^A`ewT="
    b"!OF)07`z@CJo!5S9wd{#P}q@0OsTgmDEzJW+jR9<fxe|&)CQ~+z$q;?CI^%U(?$hFzK7X7+^3d5vy9{Ay78w5^KkVy0?|8%UD`uz"
    b"Xk@c8T8}+Md?&L1Mb|bm_9V;;R^F^Z`054}<}ecsB~82dutU5dWRXeKXz>-j2AEVURoQ0}xj7tP)}-a546OzkAVh5*x3<B!c<#S8"
    b"ZQ$Q(mPNaqH@i$c_o;A&)@i?$&ITj!3z_Juy>&^o@-wlbvN*xE;&vfU7obrl8r0$aHs%dz=C!~s4xh<?hq<+a^e_tdPf4d}5%l+C"
    b"i!mzYR&E6{=$w{Y9Hh!D7ZnHlb49b=V|xK^0A*C?!dMi8H~-8lACJPV?Xtd|44MIkt7dHnH{+QmX7#HS!hruQKm(%;uvAt;$(${+"
    b"`#l*^jBRBs`hzX?j4RbCl`cb1BsV9oVyqD2C4KO(6A9GmGzeOB{wUn+;dQJ!xbvj#4Rk}emn9Y#eG)8j`+jP(B=|ST-XFJ~fdTtm"
    b"N+c9B`mML-Q>atxSL5^A#0F_Pb>F3c-6D(;Dz3{SG7Xzm!#a{z%IGS5bipZBAR=W;ch7bDhi_%Ae3k>G)uwj#@0gRe(6Fqyl44DJ"
    b"$W&`$NnX=(8qn!am$piN(u^GhKnJCp7w+FM6AoJ=AqIMfuauH6O#mRij8BR!qW+wI(^<ha!5+taK+K*z8RDtKoLO=Q!k2O}>Z8e-"
    b"y1!RsbK30WG6@!qcyb~~``8)yBcJ=qZIVWc;_Th<+s%(bhh}e(n=0{KlVpyP)+0X1|1libnPu_N2#$G^uzT6EBmSvte!GiAHNjg3"
    b"pdZT+YbIqv^PEz&TekvxSrWdY*fG-FOsW6O6Qe<Fxi%krh-lHoA}^TpaNeYae8f5Ka_J$krmZ>=XdYtcKn8zOXD$hkj!9WMZvbpH"
    b"hZ%)&?>gh{2cft9Yw!W889=Fo85Ht@f;COCL9e)dS6PQmk(L{kjR73Tg>JRgrf7d%4n5#6U%LsxHAlAEtr=M?;eP&9H?6c;a-}b>"
    b"EzW<UcsQ?Mr0j$t*`7GuIB@*dWcglEAt~Gi5eJ~l96W^DqVJeL5c8QZtg|Dcshjc`?o<A{f1;qxR(UA&omRm|cJxX*-ZtR2j^NN0"
    b"bGXIk5T?|5&)9qlZz3;sa#M!C56%;rr7P~KI(?VLWd-N06uD1T^gZlL05FSdZ>Uy(S7A$`k#<Zo513T9G@OHJ!?yQjmdU4$z;|<D"
    b"q8+H`fH&A{Iwx63G$yj9wL9gd3PExktT1<k!~i=loWse%heKsR-jII|!=PSV-LhzH!)l2Zsn~|fY%(ztOiOtV{E`t45!X^!R>bxe"
    b"#dM&0%aLb|p~%@5aac-d4BX+5Zo-V+EkQF9a$6Uaf3?zz4sjlQggg+)mL!aLP=pvEAfBDsFE?rdS;joMfGZmrS*}BH#rk9RCz=Y<"
    b"LN;Cv@AvDy<kVG{W7T#EmG|kZZz$`XbIlRD65Ef7WH*<zbEcrLkv~`^^n3egfmy6NZ9S@niQ#%uN<Vuuv{W1!&~-*Vq0!z-vF(Up"
    b"B`b$MalxBd-BPzwmD&ys0(|B&HbvZ0SF5`A;_pkT-o0|g!uFpEXw)vFwoRlHaEEQtA%&#Q*`7iyS4yvsqC?BY;4TI1XKH>q&y12S"
    b"*`ng3%D6&sOrhpNT9!gpis2R=Oaq8>p$n+|8l;w$@u;+$OAPlls{<4+_FCsxQrZssniJH<3s#P)V5kKIOzl;a50>SZEFjY@8#0un"
    b"apWkuHXa|#Ap*{iW+>*SsAoSSu4dMx@Yk-8+elfgW7UstwOtk_4xNv78Rj>y2A+&Y{D==~_1g4#7J%K#>pvO)xIO86nU}1vB@i#1"
    b"$7st$NAdd2=n%9mT}&l^DJ_gHAD-<n#CV+yP1QgC0v`L|cI!7N+S<He?CvO<sv<>`bPXE4h+nuE6kA0yk|)1RwM@Vm$GIiM!6xV^"
    b"Z1KtA3zHqw4o_rN=~ha_&(TlA7LD8ZqM%0fXGFqqM&`0yuLm_tQ8X<*HG+&YktZraLWl~wI?h*vI3(-$mKYBPFgV{qKzy?x79>>)"
    b"&+^5!q0+iopfAfYih9$!tLc-EV3sj{s`o;_(Hda)sNzyC^UXFKt8QE?cT;^EVP#il$ifMf?9aJ<bz7?!ppx~&ZF45$oQRY9yzqn6"
    b"SpP<sFSv2%BEfRBuwe~6L}-Id6|T0z5Tu1Um)&6yP%p#fawgUB4JRuq_einc>O;Tis%K@5))W=HLD87B<s86K>&tV>W-!mwYkDfj"
    b"=srAmMsrVVf_EHYZX$f741Un~<U4_&#H63P1?*6TZC2l`O>aF?Z1{)4PM%sG6)d%g&M2K}LI+E^COjdbelEP$w~^#+s8gq)_9zlo"
    b"@7dAO1cT}^5YuwlOm_=J=G7f#<uQso)A{swUlNAlOuc1K0F0D{(*68Pdbl6k{ARNeG#xI^%Z(IP7Yv<G`Hr>!QX0QQEe=xyt3%9J"
    b"`3FI{aj8%-1OBXaca<HPQ0f%+e!^XBYS2w!i7*VCkZavl5h5BVp8)_N79oa5*)=lR?;;rembND$FbUTYrCnzRI@c5=nq@$5r!G%7"
    b"yza;L%~2wRv$Y~Qfk;Bu^KO0;&rW-*1~z6)X}K+O+Jvo9uOxIc_G&+qam5Y&t|-D-6g_!a_&87Ld`o-bB%;T%;(=V%DE)eH;xi!X"
    b"+nvjmu$GK(L-W#w=9-U9OWJ&hu-gntV1_XeuElas7o!u?u0INPJPL+W1N^sgh|<uxp(jmj$@8`x8S#}V>5}Mfy1nNH<^SGD6R^ms"
    b"9N0(H^C2fTdDV7WI_lGtVlhD^SvC;v&&0#m$hwk__fS}w6z*eG#t$fd9VhYHg#YaHCnF61h5AA4n}v!)0U$_1k}{<6KVJQ_t$n>y"
    b"{zO{_zD6Y$ET79gTrd-m^aH8aufsz4Y&tFQmWuUlZNNy`tacSjpgJe-6m2A!XtUuj9C?fVYGjTC0z8uH0J{;6Z3TUC^2qwU$ScuX"
    b"am1~UChlRNM{#tb4tswnUTUux6{!K!<?DH0Z^$RMLHd89W!;HBz<q?O+gW>jU$`&&qZXdeWpKF?x2?g-`um4bPYfzU9=^82xhkaw"
    b"H~nqmB?*$Og5s;sS)=WuaQd1y)176w%6roCd}s1Gp+Gtv$w!^EeU02LlvQsk0=Nqe+UX_@OPc`l)8VZJlKZtXK|_8LCJ)c*=Qjb6"
    b"Ps;Ik2}LujB+78Oupv?|39tb`s%097*UyN!FY`v-*Gef1d4I*<9l;1M>?F=`=BkA{?zs&M^1&3*JDMgn{;-vnlPU*ftDh@j*l1=E"
    b"<5cAA7hHrfEd+5Vzvn<jgRfUNR=L1k=MM6HAMt7*W<wJ_;3HbHeVsFhb+d2tEwjZIgw{$L<@{@Z<fYbW@C#YrIfXrs$QoQ5%zhrD"
    b"<HG7R?ox*6_}Vtm>7Ok#c|NAqCuUdY4^$Q!sz5@2gU0EL%t#DK?~l?k)5U3FdK^cUYGU(C@<x*lbp(}_H&~U%QDkk^gMf+4MkCiZ"
    b"OJG5B7J<AbW`Z`}Zm&&olVgjhFa$Viw60p$s-41{O(y%;oKc=urm%^LUhYRFJWo7jc0T0~l<iis=p#G%lewI(#ZNQ4jrs;HQY3Wm"
    b"5!>6WnJ<Tv7?-9Bf;9s*WPJ$w*Ge8h2ZV#pDPloYYs-NBxvsm)xyn!ne{~S1xJ2$j_@4K#5qm<<fWz$K$|{cv6&Hj2pC-4ng(PbV"
    b"9b$9RA(hT(;|Q#)i#vPW`Za>e7=#L%k$&1eYt-Q3g|`SOuIsU1Jqgjo=*U(bJ67NEf>}(gWrb$$7RAD0EcPuYzwI$bcK>IWF{`0;"
    b"Y%ABvfBstMnxZ%WCTp4htdq$~k2sZqc|z+7gUa{XFg5mD7b619<{F|4#J(bnTLdc7AWP=-o}w|2bW4NAH@GP<wW4W0BI7bf8Lc1$"
    b"X872n*a;E%$y0<!8<Df<Rg&p&7WgRwW0A~?;MPH`{>UL|Lb9oV=+9owGCR<}JM4BeJV25KUtICpWd)8**1}DBy3Ct*k30)8!VAW>"
    b"@54fML8kGH>J$6A`mZx<z{s4-XDH_ArX@vFB$=g)Kilb7;_N`qd8^a&m+F6@6$+raHz4Wuo0d<)r{+o;S{R{{2-}2cwdKq`0-a$<"
    b")mq2#GP_)^xkQWBv9dll!mxRqRjPij6hs1*SZ@&pXLQKlz_ABPh9b%kM<!LmG#9zjvasVDnr0`iVgw`I-69sANUU(I{I{KctS#+B"
    b"857>|R4_x=mWs3KiM>4Fp~qcm&e|Um5~BW{H0Aax+c-(}L*oeF1etO;SjNm-YkS`p2A9T8(T}topMy$^1A&`Qgd-<AFDf)DnDisY"
    b"@+RrD-lsK4>)*94{ngu{!CRZ$%@gK<^(5`D$PYU$i?$S|dMhiThAD6pS==DstE?~->>(!aKl}4Yg@qf!?-`?h>Dw9Uuv7mde}GAB"
    b"!W!xbytF5&^gy*KhO@T)&<gFBWQW%w+(KU<>V>}5iJFYc>;A^5)_3irBkKD&q$uIGAN)f}mqGu$NQV=`WMC@l-<Ln^x|!;%9q*Sp"
    b"mD}4vL9*+PNz_Muco7VNV#}(q<N~J{4KpXbcEkT8ahhTTXG7ec73^*_5Unw;-&9er{guny!~OXqv^0gpBIwpp#rAgqmYGSwiE*&c"
    b"#dv;2Kh2gCpdHL(*I7hdy;V>Pr8z&yez2sCUC3a)+SE#M<HEh>cptb9apA}H7Dh7v*Qy-VWn<%>^B;YNFjFsQkBhf{z(&cg!Elyi"
    b"MyS21{hH;m8HhL&$RxAmz?Ugo=5E_SVE2+!pe9i$uN~@L<{+=V3sgAE1HYf%`gb9DW3F74v-9=|RqtF8coP@QVX9~vnb95wRSNRs"
    b"u6LPY{G!p8-gkFl@pEy`jbm$mpR#73a0aaD<Nt?6HfA7*Y_3^a{=PCywyKn6f}hS%PMqn66lF}DJ2N)boiQmR^XAD@KTMVH;$1Yx"
    b"%%yO@*kd42Ks6S$eLeZBj$G+-)I}i2KQPPmLL;yqnGL8=bCYWE2hEO$)}#H-1L5onq;-Lq%yHQ6w~DAfALM5+GC@O52cFyY;JcYO"
    b"g>mZ&JVeGFsdPE`z4WFGV7X-uf)tv22u9!C19}*5wkj-=6@HM%e@el+jhUf0f^1P<0NBFkESI=xudmkF#ah{msQYDqJUBBU{t@o9"
    b"&FuRd<QPcjssACxmAcS$e?NR>9_D}A0TV?_idK2Wtd4}J0Zt5k1L>ATGIUC;Tn@O7ySz_zsoFwyYmE)_0k@CfIgCYeZ_cj=m^qIN"
    b"r#9cu^87=#j`>5J^_#R<KrH6WQryeK1(1}j`B6=+5c!Fud~<hxeT&8w;hY;0&ze*kf!tI7O-JhKGBH5nyr7mwGRBAr>^8yfJGdjQ"
    b"*yn+Mmk$7tZ10r4f}S&Q0eda}^}O%7?lJKWLz<vWIufKj@Ad)S;sZz*GE<>1VVKTaDMUbDi}=EcP<~R^5V8)#*-}@+_e!pgSk^qg"
    b"q#6{UG=i<33p?p^c{fCdC@KxGyUR1g5Q`tc%W9-VRB}Fh?#cz|wrlof0(+dX-ZFUVLqX`Pp2;w>iFNrSo@ymbKVwF+!?v}rWG5*6"
    b"V4r9afPSU@0_#L`!J&&n5FavJhvmUtmS~MZ8Joy6QP?<p=qRr%sU^4iUUhn!>ax)a*(JJT*pHIe`9!Tx=w%56+HX|_$OAR?bIqrd"
    b"8sqK`@qPDA<e4IRsNUdFcN8Y_93v0Nina90)v}6=nG}EZ8ep95KVmWd5pV9&cqC8%+erR<agAb7wdtm)B69U&eUK8GU{QztmeXSz"
    b"UQ{o`=p8Gk7Pb@1$Ga!7;9$3;JBXrA+qdaI@D?Nu7GDoLa{^-PniQjdw!`$Cr<wq+S;yiHxz9>>xi8tc;z%pv)b^%#<i7fr>QMNx"
    b"$I19Y7lIAQ0<J9H1~}P4F3!P;lj1fyX*%-i%c$(CyyVGDUkdJYe9()#<mfMaGh_nN@;BUj6p_M^02$MAGi{-AUg2yx{;M2i{|CA1"
    b"c403~QfgdxA?fcZ;GS_T@mxuO!TA^Cv-a!f7u!J@M3U37@;Cfk^>NlF)vmPDmO(S|lbA!%jm<ux7_2n~ET-F+)Wjy~9-}O>3b!rO"
    b"wq+)Yk9;C&URBXGQ1v_waVSeqBuNJ=T8GCQ2}d8&Ey5WOprjwi@wu~FH+X->D&crpt-+uCi{?2hZ3A<P{c-~F>M=$@JEJ_nh6~xh"
    b"%xZtml><PMMk*O$vDo-9gD}E-3P31NT{SJy#BQ4Hm=Gq}_CAL0KYN&vc7w~fuhXnsh!&*mem*2`m$aGtS_F9!%JCZg+)pZhK7-zd"
    b"(=i-C$uKtGD{1X>6wMfr+A_@C92F+F`_S{taw1YClX7$u(32@tKf)i4$uja-r@y!sGQCMcG`G<8rZ)T5tyMeEN`2DZ!1|j}dR$sF"
    b"i&KQ$un9AZ3@Xb3121noz|K6uU^5FR@3&Jv`M;QY2S-JJ-mu_-jNwo>)gu!owa71q>~Q>?Pau;`M4-aF+pVIFfqqe*p5Pv>c_NJc"
    b"KjjGC+o6EU@heG&>3G^L8{~_@gL3E;v~1rfoXS{?{0bk|IanG^9$396u1#$u7dhjXQBz4w;d?DmrMt0V!gR1q!A>C#sT9^IvTnv_"
    b"!`~7KR4psMrL<(I4IWAEs<kriB{W`zZ-U?(EO767L@DGELq?e;-BbQB7hen`odSPbJqx(Mt{w}jMdxO48TWi~l>h;Oz}6+T$S*Ba"
    b"xZvNSW1XyiiSLbKWZw)?o}(+i1DfLGAjul#H$3A!w*wE@*f_LWXp_~cOPmWdNN4G9N9mSw1?9V{m%ZF9(WO}(@j(-(D1^E47qW0H"
    b"yVco%6YtFsR!MZ*;BP53U}?`g6=6I6`EYc?QD1p~K$Gb_?kdEJ(gWU|n}Xd8<G2?RaP+AjQ!T~^Qx)X=!uU=@q4#2nhP{gr<wTc4"
    b"Zb+zU@&$MI_!-7~*r_c7e9mu7<KQgVT}cTl+5S0-q>`?!QW3ZJW|MV!_)5E5zk~zd{VxpPO3YO1UNmT1y+Y@sMNKgAYa@5LH7Oh2"
    b"vJdxkXiI?mGn7*UoD##!HF`eps93(uwXF6f$2eh-`W5(15n#I*vh#03=xRn=bxnQPa<5Au!i|VkD>qi7{5yujfH;5dv-lyJDA_gC"
    b"HU=)7cB9!H0ZZCg^U^js^>z|U>j=!ON`>D$H72P_hL-&B?M8$%+JK_eWqOd;!R_>)(`zQ#j#x^18M<f{#uB0dr!gS}vStyMA1Yrj"
    b"j=_ME#4K4MCwrp%7l+Pcow#>h!aE0%Ty-sKvTy#0z%^QNb{2I)Gc&`26(;5GZ#ZX5-s@N^He0xbAl}Q@_woZQONEuiW$%z!V>~jB"
    b")Pbz>ZsZq9v_#~&dEUNo&g};{2bf{keFLBnu|_qeXQ<04bf?H}9%^EvbjSDpM0`q^Q&T#0lj-qv?5zF7zYXAOEdFq2Sx9Uy+Rh!D"
    b"J2hxRyQI?7niix-$B()|GocgZlPn-O_!?x1;AU=$YT=`C%xNw_q4z=(`eanbI(n;=qt)peBT}V)B?G_r%Yhk<!quYREAn17^K*CE"
    b"cO+lSYYcN*ktCwjh(@oPAP<D@%@63_xiGf0uQUewZ#r1J`{3erKjFIFwwn84bD10agY}#(6lArGjiN8y3dJ-SsAgXc%$tGX1(57J"
    b"MD!3O5%7>aY`}}UkVn@{G(GudNnEOOim|yL%PaeD{j;z2QwaN;)mQs3FYo+e^IcxwEy-41H=y3A5B{87K>mH|O8D~-TlJb=J2=5e"
    b"6fUN|rwJu^?1HH5%>0>AOgak%ILnoG<+I&uj8+sxF|W~%Ke(iS^m>ici6+|fY#zFm`n@(B(bwC2845a_pOy_&IU6~F+wBNZ@sF8?"
    b"H=EiEOQh5QYF@7-uMM=0xoiXZ=Em~OZbSeUHGo$ymS59!0j}~XBDmAoJZ@tcTS-ciQoBlc7f_MNrjy*xlYT@|;eytoW80c1&a1#y"
    b"{D#-vD)}88FWhwX4NAh)*)^p~c9fG@@aMlXh5Z04SPl(q5;5(l&?N9X=}oUU<AJN<R(|ktpr;K{Na~wlWt@=msoFr^bY+`-$927h"
    b"a~@z6uNnSrrbHxBU^6|6yGR%UxCM%xbnM3rhv|DWnS>~;es~_fbI|8V@<=1)uDZ0`#C?vL5G<`q;<K_aNHI@wr|y)i$m~OL{*W8k"
    b";fN&K9My8)ho-e)=T9K>k?2>q%aTPl4jO@%rVa2l4r|(_eQ~f=r7m&ci6y+09O(IIog{0c45#xfmx43ZhOIiHNF11P!0B&k7&F$L"
    b"Zm8+J**@E5o#o&egx7{NlepzBwX1bU5+LoSki7#pB&+s_rVL;w%j%Za=!IE}Vf1AkFY?5>10J23R}@$G@CgZ<7G<Qk=Wp6t)*+u}"
    b"Be&ZTa=WGNzjKXGE)YILyH4)|VUnX>L>#ndC*BZ!{ik`3?7w=ef+q&ysl7LH&AFHd74L;PupJ4TxX`ZCM7&HH^bdWkB`CHNZKl<y"
    b"QD?oa*<hihD-*TS{fgufUMj2*QP{}C%nl(#X}<$VM?X){5+@<cwEq2z-*Kux_7d5WCzEc|jK@~HXJpf1)MaC)!xx$izRa9)^2;_r"
    b"(7Z%#YH;t^58K`9trH=ms$7c@GK}U6OL+!vq?)gvQn<%_DZ79*OQg3M_fs>vys@nh!z<ph1gy?Ee-|(S)S+3XXa%(b#@rYlDgIDf"
    b"TG7mFD+kFBCza3dorz>}yTm`WhSzjzlFnK+7u^|Ns}YuY6VMUwY(5D0Bpi95r7ea~=L0G#r|*QF=>pGlt?m&y>@N)Ma#naHGjX3L"
    b"Z_8VVNg9hoX(7Bu?6pL4u4crO(W*3|)VKM!5`=IQE-5xp+yZpKUW@&v<>$xq%PTT(yQ=pr@qG&)e)l;%F9aE`#U1Kg<TY2}@T|5w"
    b"D)2KCgeg&RD7PD0AtQQsUy=2{_X=z=&EfF6XVm)_+tSn$_v9Z3S4J>AbZB&;8=pUeMEYFu>R85FZGXDtf0f%^of@O&zN+r-sv8gd"
    b"HG0srq!>2F?Gbx5QtNv62#l`{+qlV_A$A-MX6dXw9=;ahAdN+oNX|XZT>N?Q@FTt(kt@YPY^p`Z-cTiS`LuT0$)RXFR1WBPCmReM"
    b"`RKDjs2-C63sl#Lqr6AE|5z6Ab`=s5WNRtKzPTRs8`vzfIm<Y5DK&xiMPzf7m}5hBlVq1%xUHE>eTE7c5b(Zy4d4q41w){k!38gA"
    b"^wa>7ix$o0lTQ+qoC0E?fv%v7k)MF;2bZgWPOyHcY;{!8SXC7q=HxF&!EVN0Ys3=buxvNLQT)<$1|4-pGwR|_F+;n8KHH$$^U%?L"
    b"TwtcqvBF3?vuM5r5pUJUzaoVe{jV2bKQEgzxm&Q<Z#F;dZ5ikOGGv|KvwBhc`JNW}w%Qd=wC9GNXS<b+0rcUktB1=1^5h`yf+yhD"
    b"!S5P)5LfYPUFICj1?3=M9781@eOlI;D+g)B_&X%`P~PC?8GA3E@lblx;}+sS3nf3Z0`#id-?zw$L_pA%-Z2W7;P(;eiU&r`3aDp@"
    b"xC|Y}E?hqdpn)dymEKeKtKe3d_6UNU$G*9(EP4qV4cqY>$Dai2RIw7JKHEvX=1h(-hg#NEc4$1@(#e1V06Jti#kLteZ|6>%zaB%z"
    b"7M)i55UBe{ctU-Zl>-sB@F+SSnt<WGe`Ikcg|=#h@ZAFNm6fISp_>RQEcDo0pxI<=w~ekMlH>_45{bN!rhSHJPkT^BAJ0AJkXhQi"
    b"q-fwcse`-dgvm%mgcS88iP-?t(OuT<#O81+9rkOQ9VsFC$*}C-<IQmW05h(h<YsVZpI;&iP;?hr;+j>;lJn_r$jDHtNQtynZM#^4"
    b"Oc4gi(Y1JZ%vZ%k$aQsD>ITtnlffzppskr8{4tI8E@C?qjSyR|1BzEE>Xfg86+dS;Lz+KhH;AW74xXh1I|@OEB~=R7HdS@DW7>>n"
    b"^DoM`)-gX%oD_ZDWho;L2Iv(~1IS1;3Pkg&B(7nwI%-;%U5oXX-RQZ)=F5V}eSb`djRv?QnrgHlX#6W-nMmiD`DV0$l5C6?MZT)="
    b"ozV?CmHr0ATeY}NHDe+HX6K)fQGNhGGXBVKn3JH~2^<U_o$k(K{gw=4Wme&RmRhdpbFyxkxp(>~;FF&Ljut=H*=b#P+f}+O-*PZ~"
    b"+nW9PU8|j&O*#@Ic?3}RKJ+7R&KLu|X1Z2t=@wd&-o=ioId|@?hDQp%jD!=u2t{Dhj%OrDk8jI`_4Ds-am!2<8Y^O$oUOC*F$3}p"
    b"&%!1&%Q#4sMX4WIGWB$Fu6K?fkw5WM{hh6hhTn9{V^MRE6RdC3Zp1VRWSKF1@L>X<D!kde7rqA%$ZL|D)rsp9Y1(RC(e`VDH~BeR"
    b"tq40z?GmrkT-;Vkm#o%4VV?)1P`$d{nj>~$^#eO*B691q!7F7!5##Zj<7_QjMF&GN+Dyt2av9sV2>*iP<Zwq*wqoLqYZs0hGB!1z"
    b"Z4uiQ?V#0X<Vq?ksXA|=L<(2UOesY@S%a5t;IxCj3sYqCaokliS$#kvGXKCM3@KYf#k$Ytd@%nYUj*&Lp%yw|O}sXoZQO#%_7Bl2"
    b"-$vVh-FN#rnM+;C(k$+IARJb3g1~W&@MJ2KBiIM$iE8XP%HB@NDLI|#_K=OP6<DIX&wdFANEe9cf_zsHZzO=BY4ofI5NSGc?4*m*"
    b"e-(~zk7GYPhYHQ6eZDElYGz&|#+g!WR$9)QqvOZW15{2aPDF-Yx?`UUa={+f_n|EJZZMp3d~4%eT7<?;=W|2^Gvxx?g+Ji-BWf78"
    b"t@)Vl9eoXue(WM6+Fq7?Jo885pRjk4gtWCvI5s<220g29v}BS_4BkHoHyGFo6X~ysPD5a@bI|naKSXwV>aisFP=`RWQwy>1M;-6h"
    b">28sD(l~>*m0bd834^k~PC76}SXFxP?A~VI?G)ERgNoft___5nu4BQ%r1Y1YO>Sc5oA&Lw>x$D)-C5+JE$3GUC}z8prd0;ozD_ar"
    b"SoFslu#DU)S*nec-MA#sKEy&`WIQ?uw*V5AqfC4!p%_<?gAGB%Xw@&6m`N0v(<67`fG)(iykjNjVppyoHLow&RO5Y$ac&84j$ccQ"
    b"x%RHBYHIMLXC(%0#jPUJ3CeYtW}I~)?ugnn1=H=gdtV=%3Y$=`RcsYV_oNFn21YuVrh=chJk%!_fHEABR0)FDt@F^m6(oSnFqJoT"
    b"xgSKKJFDqKz#2yiT1gL)P;3h+R7OW`SqImomohRr|H`5=dF(=g+HZ}j+y{5zGpcn}7yma8h1{A7qI8G=3h$#yj`W~&<#B!hXoJN9"
    b"cn}KLXn|#DYz4Xz+;jmv*ev>sRAJ}YrBLQ^Z%Yd-@;18)m3`fN#KO@}dw<6vOqGVeA>JxFg=$0ASXoTx<j?(qb5&?rivGIz#w;Fv"
    b"uXUH%DNqhY#2;sD^s_Z>@Zs>;QdcA50!0{v&b^U7LrwHN2@H_9*M=!&Y4Zpip_A#4fYkQNLLi7?Ql`5BlW6A}Vibx2=SHfDcCa<M"
    b";;p0E^%ki_T$!fYS5aV#)mdg;68<KuhsO(EtfE*&J_Xum5e;q9>2gQAH!4Gc_&}+d2>$`bw8zP>UWublK|#b1Fq#<0G)_db({o@("
    b"LvuO~EB5om6sNj4bohn-W9O|0bu0H#7vWGwQl@97qnnV^ohcLZB5YeqA~P6`2vC2_e<%p@LDzy;aS$^SPk3CU<_@i3oKu<uVkaO&"
    b"aQg~ZjGdTop>x_0I{Q{6tVaAtM2|aSjvx&wwqbr6RXq<8mZzdd`F*v?{(eZletitymj#SNuUgSrArxQ+YhQ$KX&bGLh%sgltt4xm"
    b"p96|~!#pl-ni;tqQ3fb>8~6UG_L$xVGXl}t5h>2*-?)l&aZpR=ksQ1-ze~ltUk1f*rhcJk*$^u%siOz!F)bX|ML(&lo8^}`*$Y<f"
    b"SmHt3S}mlFr9Fh$u)||)o$+tHo$Ne+q@8BD`{z-LO*YewP#*JrW28DqplRhSAVZTdx3}gfm~ADTj#gv(7tN?R{hz5K8&{$j$`aPf"
    b"j3n95EPo!>O2s?5T<aH_ECr6QU^Q2m>5Wrj1M8p5kT)XB0scM;1hw9=2r!BKY~Ntd1i=FYPH|}g2sH5dLv6p6#!m2iWI_i(LTn%|"
    b"xcxd}(_+-I!Go5O>Q_1p%`5o$JLqNW*g_^tnjkyWYdAEs2|oFLmB-w$urp@Wtk&|K0L`r8L(CE!g7kM((u+;i%EMX75Xf`<oI6Yp"
    b"pA{$K0is2#INZv3Awr6qgUroU<S{p;FDyg;Dq7h&nD~U;RcvWofouDzMg@N<(&WO42P=4kBjoNnx@qa7M=3txEh_}#ub9%U=I3M*"
    b"D@U-yumbVd9p~xdw`2Q4YMaz`g>EE)aS&HVS}yG7o(fo4+xyvcOvv){*&0~UTHHo6QI0zUzLR(`yw#kH4su7i>O2MOQh@%2aU&su"
    b"OnFKV<q+dwP-G!Dv3>Oq22~oJIzb2d?ZBv99x8~^MqQ5UVU+}|LE8a{()MWfdqBL!cdf&O{m9ZrY{b}!+sUGBe5$9t^?Agq?i~u9"
    b"4QumcnWRYDPDPvAT(n$+X^$l7DEy9~DM26&(QM+;z>beQ{UY8-QS_O|FSAW0sJ2l~%+c0r{K8D52Z;|%5{6UgdV%K7A)P&sF9&6p"
    b"TS>j+y0fH{wp^cEJN0!(8l2Q8wXi|1F!h{#PKv<ik7nKvusa(tj2gSvrCMg%*ajhMXBwH0Lke$`(tNN)a8!(AdYR7#K&)D`fVDQf"
    b"GMV*)HKH`XjQ#aM^z13jI&j$^?j?l8@AwPXAZP%iEEYwfk2>zgx1OiRmlR3QZTKRwH|eSuvq<*ZDzJo;G0)geb4mqLA)sNRV42K2"
    b"b1%nz(?wJ?l=7*iOf<Rqma&1Dn#;)O3KYGQE8ipxtJEn@kAxXX&-ieHm>F5Ls(ycn%HSXgg$>SNlU0g>K}9DrRxFVOaWW_$Ej1}m"
    b"4*A3+FGhy1(E{~4%z~r-nSNTKXPh6h);i+j<=kzoMlg}ip^q5JFag=uM96IREmxcLcuq&rtlH7)6yLM0V@<otPK}v1`>V;5I+iv9"
    b"Ka;|YL-b(m>0u=Nd~8^mcGhK~Vm*<4DW!bDpr8#i4A(~|XzZCrl&kSYkPlv@f+rqrztS^E1>9yK>E#xnY2Pss5mo<w<<oN{wUHL2"
    b"RdOM198&o|6BA7(K#29GKi!c)xc$x>HfM+i9`Tjc;i1-AzM^Zr2h)%&&&WCZ#Zmy%CV5-jlav)$eFKUhH+e}xZ~%k~yx0B2WYzGD"
    b"`howO(xZ|sSn&Gp<Y`|Yc%kP!VYqM$2-NZmD7X9-<<PUacQdzbEtg2yyRkKUR&;{8ki%(g#D53t!kgan>DQN1)D%%sfS{2TIk`RN"
    b"@Pv%o8Pf8D7k%iULMU1N3W<y0y61uQa+%*{H?t2)=t`{yJqE{Q6C}Twc~$$r%@BhWsO)}MeHWi^#m+2O<*0d_@>=)C(c}oAoj^_L"
    b"gcLV(pp4pzcdOcLZD*KI7=$XF_2(DH1XOoOctQgEid<^qn1#TF+%EcV&1oza7>}I(GAPvb(Gavm^X03&?9TC^4%P1H4ey$bPO6>*"
    b"-Mvunk#i%O`;eUqe|hc7VxLWJS9-bfClCdlsFuSPfi_CId$IP@E5i_gfpJ<3*aq7`bF4tkzgu_Bde=|CSQAYM>~haKf8b<%Rb-B_"
    b"F|{J0!Ck^e0~TjIM8D5VYmV1LUMfoHr}ezPP5LCeuZJEBp|3wab!7~rLhl2Pr9c+L-8w%NX~hihEVN0zbcC7dokuM{*OqJ%b_{-v"
    b"zNo9D*g+b};vH^Vs?%TyuWgF1Zh$u9f2EK$fDVU&xf3yQMG~5c4h(Z0l}aW?WB9R!8MKsu>a#XoMd-Y<!v2qWhnJtXe|*z-P6he)"
    b"$`FkVtfZF-y4J92s2}8ZBdQBU$3QRPUs_(?3-(Jn52C7I>V3r;vsT%9?mjNsY}iE%Dk2K6V#n(l#LF4Lkz?z5m6rermT~WGse2<&"
    b"8CQpBy2{ixpyb4hgOQi|JkwyfOVbRke$^~0T6g!r=d15&2qXZCq6?I()*2`)T&Y;g69~A>Q4To?i1OA^L=eR%Hu(0~n{mZOjlkTG"
    b"%jP2{PxvZ`k_MPp)c*fo#|#Crz57Y|TR(ybL=&!H;^8Qe87+hNNx}B#)r~U7PT8c8CS_p3R{8*kVZ$`o1#mcqKB|Nl+1uY_wgQkK"
    b"r;^?R{AURg+KEVcV2dj!Tbeng?6zCg%7nA?2i75LTT`p>f4YUQbHi^vZafu@|Jn%iPx&?AK4!s<O7|;zJ?%T(UbUY)hk>*R>#r@C"
    b"cZ6`XByTbpYE!8H%g#c!;K$LD-n9S94U^&|`7f%QN5b5i6Q{o*53k`<Oc}Y}3Z53<!*jpwm$h045zH|`)5J6=(;g91QHF%Nuc83G"
    b"mnP>zFO=r$qmR3@neIib*s(ut5ptOKL6}o>9hjoNn`HL!V>)36loc|K1WNtIpcyj}8xo+PuHFGg0yQClXstQxlih?f$pTFXp-4sh"
    b"G0xboF6_Dt*mG-U&>ureS-eFF<baD4x9(N^I_q<7^XQ`Ih0%ein~{iG`ZLVB<cs-yU$U0-&w0(-#qtpPpPnLX3dZRz%<&GjI4!BM"
    b"Jr~p<fQnM}4zT__p#eO5hZHu$F{rD;nJK+VAXe4Ly*3&<-W2-U7uycBk1N3&l*N{*AG&IIjVBDCnTfIS>E=7vB*Wo35m6TB?^VJj"
    b"z3`3-Em$v@^5d}dT~a9HNM|tTWfed?k|54x$kmBI2=>mQscUFV_i#>|4tL~cgPg_^+2bTqTs_I@bJulKP+ZIZCE@3MqDJPFVedi%"
    b"1bV^Kk~Q7$&BX!=UxvqZ$BfN3qZJ?xkH7+BW_Xv)PW~riyv-ABf;3PKaXTFKh^H}dXVRSxLgG+L8u<(XM%I$KKfmiDlH_`2Fb*h+"
    b"#t%3^!`m^vq{_!pU=+k6OmBToI<D>sfd*Q=3@_4@OwXP1S~yF__#j8g4JWcg`Fe>)=+26oFiMvRXjRXdeH;!L5GY5&0qT8pX)`(E"
    b"kppA$c+YHPLRI1S8YP;I#4}*J=hlVhwzJKHV_0E8vA;!2DFqATf1<zeLQ5*SaEs7|mq=c!ci8^W{(<uajqzGqoxbt>l`o(Q2isj6"
    b"-%`AxJO1c1{=W7M-zc-Tlp{<uJ@u;eA<|YG1fN7m@x_N=63zGlZbT$T6m!8mw^{8(e-LEYJ9Zw{NfP~M#;g2htgQL>pA3q}*05ZH"
    b"L6HELXh^4!qprIq`5em7D|PZ9$E+Q<AW%}ty&77-p<@ErluM2R&&5Z4k}$q~HmLX~OJ4lx8v#`5;^jIdPMC1o{sjo25Ntz&IR&|>"
    b"z}TAwBGUZzFHr1{4@P<`8yjjJb6tGZ-#T>X2P1#JvvXC7oOb|<GEroi=*g-x?<uO4KO>-r^Ol%r{K-|a=BQD+AkO}8c#@=l#-0_v"
    b"h~p$U`vw@jw3p0)&}M~r0J>Y8{Zukro8pS{^)#-na5Bc;xye{OdNrn)D_-6ak0#~@2(i6_Mn|3Yaz<rcBcoN_F2kK&s}byCne}`O"
    b"Rg?mk8#!#AQy<`t=)Qx8?nnPCpDvMvo?k;?laqs&Xr%pqK3E?9cLV6RM7aXg`}s?1=BY-AYVtY2w?yE1o>cm@To9A5Re2_xgq5q<"
    b"d>W?S)L{{RxrUA2RporNbfyY{{~pVyafRunD<3<I;Bu<v=h?k=H5_#*FwZ<M#6mBk5339aX@z_UAxJ=VQ-76&LC?BKAH)f+lK3K|"
    b"eUIl?eMvCt5j`Gos#^#<d&v^c)Y?*#^C=I+-t@+hnKDjt2R600{{wgrZAShw9W;<$!hqg@D4Wz9LHZ_@0;27b#0y`Gd#9xr9@m3+"
    b"-l*Q%&A_bl-tAFn>d3kLPR^J7F*nW{u*jSX<FCw+;Ufd5h^li@Y$p0QS|Humi91_%`4^4i5_{#~3!%QEu8T~86cltcbGPfr|ITbz"
    b"j&TOG&KKfEn>QLq+($!ctr$AX$UCaX!>jk~>)0h?#p|1EAn|<fA}VD79y>Uqw7V#G%t{7;&L7;{$*C)HQO*C`4;u8pxW3Z0x*z5?"
    b"HtJE+J-;opZ3iWnzWy#wS^2%=DsJ1c_qMRz;k1fP{CkY7{>vPOLoXvS(}+Q~pcp;_JGotYKV>g{Z|-VW1b=$b>BJu$T<dM%D>K~V"
    b"^5!9UKWBHMfBlTDfGbwWcuy}xc-2T&*ptwmxsCl@sv(1%HE5p6woikqVC-~0g%7Lu<E2&uO+O!|-_3#PVsrOMXz-C0P}V6?ik|b@"
    b"j3zYV>{%cc-~=og3u$?+*tWIeS2AD?pm8RpQSJpm_MU(O2mw7W^y$`~Ep#%+^&xsUn7~6y@-RKn`bY=$@CNu@&gK}Xk1n<~#ClH>"
    b"ODvTmGr5kC`T2f8)yYrbX`5kMyHZMZ&pDGgT<uAXz2jy$7A&6{(KxsX{i~$m^J1j>58%N9k%n)9+z`|N<|0uWS8fT$WDton7Tgqd"
    b"59>2H4HRH%JpOw@Cu8s~TKA7$wKx`*wu?!&Oc<8C3y6p}3LmCE`ls1AP(_g$4Zb0eA^LykEtm7uiNlB0k$XarA>*s`Q+Bs2NIDtE"
    b"HnnSf`;y);zsD3tQ|Ebv3)U&4_p1Z*5cK-*wawR^0|I#or4jz>7|#E#_4GVdNz_w7ERF=B&ZnK<nDR|by1dKYF9WYDE}ZvYRc<$+"
    b"&2aT^us^t2bXx^4>l)lv`QzAHhMHlobjBp|qtSW9@$HjX7im$X&dV+U<RCz^4gWHV$r0Z*DiXPK@wlQcwsiX7!uwmslznm=R?CES"
    b"cH6XFvK-B5;Igk4VOY2}6&pxVT=^#|+1?MiY>tiesd%Z$&vs1&2>5yT;P($2gcTbE=kz=NYI-Xs9()-H8#@t{WarP}#xXqkTL$;k"
    b"0|OWeM4?xpp3K<x4^WvW%7~eZacJTLJ(1v_UQXu8qiUX@Cu&hev_~*Ukd2+CtU(d!4GGN2N8mX9%gVv`!{f1hT4jvRqH2fhs|+mB"
    b"-fFaXCNK1qZP<hr#)rZ;!Kd>vt8S3MI2)w8r~%J;ciaFQ>tr<csNZOb+yK_6E&DUc?uek7;49uPz*J`RjZyt22vD3Krw{Wht7xLv"
    b"RMo<8gx!EAAp70=<|ZjpA7{j^bUcL{B}LkPC7y!`_?jrI2DEQ^^+eTqKg`ml8b-gdAU)dApD$7J6#M3jr|^EK>S~dIm6XzBRtF;C"
    b"S_Mu!8bEp)1)H(PP#l~cEDmg#L!dmu&zli|LV1&67-w7%u)QRz55Ll)$M{N)r`U`ZzxK_S{8WhLtjTw8<aIMbdz*fIkrf`Hcyi28"
    b"ePUqiC_khB>RQ$bvPuNZ1DHw{IAW|=5niM)k$r7L=IW*#M~8BRUS(em9s^o!=VV!jz~>=!F?}BXNg8b&C0+E|Aj0OZ=i&xQf7V8?"
    b"Z066LyZpI=XP9nVI54+2>4P1E{}^-@C+1i2MfKIeD-5`wO+=1aE+#E)xb1VlPhNpd@i<#3<rZtIp3|g>lxKV9gn{Fj1gYM&b?F&q"
    b"Y(3(EN3b$t{aTeN>J(kN)o6I-_K_kf@43Kekf(m9%VD^E_G<D6TiWRph^s|dhkv=vSn_<MzJKANYLPWK0X=SgX_0dKRF?78P09po"
    b"TFW!&|4|4kz34s^xT&G8F{j^liOI+75d<6gt<vfhFF*)$FK3T!93iATj!vBGH*NMYHI%8L4hl&33&#Tew<jY`UV>4CoiiFB4urF5"
    b"Lgr1A*-(N)hs_JHle%~W4p4w&%l(ru$_j+r?En=zPYkFZg(zK1mC6-sBbdyg?3N%VM;RC51sKZ&;|tH#^G@nKF%<KQVY{Cp+l>4>"
    b"<<?o+E=q8KgFnL<EIVl77ZkzU9p(d$4H8}%E}c1$?SQ=G4|jSKYR9x*i8HfG|9&OL8_hF)hosqoWYz_1rt*^xi^no?Dh2sEI+d>*"
    b"tNgr>pF#HCg3r|rnyze2C^xezO@1aF1K2gFt$E)`DgllEGwsvU$dr~V;I!7k1&*UY3f^#0#7Hrs@)0!_|6G4TJ0YCfIr-rIYQ5j9"
    b"tCWpOzKq}QKV-aAh#Hm-=ZzWzi9;d2ZZ9>T$=AyX@V50@huCojR4y45^1rVpkD|NTXR-fMAginp#b5zSd$b}ZCvaQsMe?obOJ8=z"
    b"9`#O3h8|cKxv`jXeJ^?!P1W<|U0I;KIiGYvqlRc<r%go5L@p<*@3M?Y!tc8uaE5-d9B|79#U@rpTszKaJqT6tFo*oXg_JhFhM9n?"
    b"$aqItAgdaG^2#}O<Jh>szSD&r&9+|9AJEwZGc@Ef^(m-_g%8MhZseFSQdDgonSN|L_HoIEZo2T#65(WO%Anp(lfVD5jJ>;v!wx*C"
    b"pV#5eM5smN?<xkT=I`91`k76oxyBZqa!+bHy=P?@CukB_X$@#aU%)6|x|c{R!kH4mG^APk)^=(<Y7mc@>gsAmV)@jn<nKJywjKPB"
    b"gDs`9P+_MzV-4Rf9=%UGB3xp5(-vwz%k;ny(hjG*{&4eZW*<Jq)_gpB%6GE~?8>4g1Zm{O>o*6-u|aFwF$BJijGRA8g{w$|sf=9#"
    b"pX5`VgSW%d9r)^j-J|e+5ydjtYs69L@z=Q<D<UFRIG9BlV)ogz*e|~2>aR<Z?=Fr|>bwSY<H`v+p~5cjXDre}DGX4!HDE9Sm+|pi"
    b"NB{Pwx~FO6gAzK_X_5qh;o1TOUyPXnVs$?k2WNOpL1zwC)bYB{AyLxMmTZ(7QAhY0;M{?v){n9OYO4F`4i-yu3U{pt&S1SfOLxPB"
    b"p9Y4%L$317Dpmqwk;Leo_&jLfapf|}Z>K)z$aeqs_Rc%+!t~IzQ}C_AL!)qIVrv^Be;B@vjwStZzFD4$#+B=qbSeOKjTaC0x%ou+"
    b"ShSCIQdBTKS|@1Ob~XyEEl+1Yd;nHD8`XTo1yXVuzlpUu(E|>6QVkXRzF<;ML`*zx?k{QD2AvFIr?RV>-c{7XOZPQ6x0+Lv``l{6"
    b"XUBFq6xmTm$O2+M@AVo)qwf%Rw{1&Bf%_v$;p!&aKE~fxuYc92&)a<(ClQ8QgRR}wl(LtPjTP??BZ+7N7v?~w^Ku^!Db=Z_CyfHx"
    b"OR`qJ{#pZ1(mf4fx>pbMSMe5$K$?5ks}c{bpp$OJ>bC<-c@@YMLH9Q~n$8lM7DFS2U$TzV+N}3w{+Im(`6{R5XrU0+0M0R%u=U9h"
    b"D3HQFL$ohf!qFhNCloz{_V<biD9u*q=b@Q-Td?-mNuDE3tTzL(7xB^GuwePHO7zk_eYel4Cu(O35?oTx2>8KSJu{_nK#nD<=1&%^"
    b"3+MXgnX`zO<4r=5{9f8Cl{?F48zz%o7a+0<^8VcUa@kUHoS0DDYL+$FSg0b4fiCge_o|)T2ZkGEF72Ob`YmtZL;LbyVICN3b2iIv"
    b"0|anxaI^g>BT+eJt-7tyG*}@psN544tfg!765<|5!IfAZ{Y7>$L@WG7_ei14F4+93cWIt!SPUHcw~PhT7@yP-O}|dH82OWXr2kB9"
    b"9H^~d$vDkiztpho30-$HL=wTfvH2BZxh=7TC;dq_V$iXd%*25)A=Wl#Piq#=sfi3CUpA+iM9z#35e`fh)hN}fE>w}|Co;$EKesSM"
    b"THAPTYvG#=%X1fuQ~g#{dHLzp*Q51pVj4SU+yubt^^uaAm`zPL88wTW!&v8eH869kouy0zx~3TyhPYs`{6!*W6>e7ZzsRRqv=kch"
    b"O8<Gwx+Ay5KB~8Cjo+8yFaN935;RKdX)*V+^qr{#0o*Yj#mv<36~7kExMB!-87SowW4DtdJUlj6aYyI}0=BIcbh<}EEL4Q@Q)ji*"
    b"ZzZ|M6-^%~Xpeoj_ff3EABpGw!=^vVP%-;VqtrT!weC{PrB(;XGJjmCM#3{A_r3B9NeBh0^c|6dg-?LC7~jwE*kd^h-y-BoPvT34"
    b"<}q1bxnabSWRUVZ$zb=|9Ifj*nddlPlK~sHIM$@_Bef)(zp{ApE*4a6e<vPZIhUU2|AbYocl+Kq^0;^o@l70)cX=I09tIrxd&0PU"
    b"eDl&dbBNlOt?uux@pAM!GF7g)+w~bHjAzMV;XKGI(rZvI6aEY^3c(0`-@?mLje6oA^n*L@C5{Ua84l3R)=KhbREhRIWw*`hgV8A2"
    b"=h#o*^b^rNw-vUNvXM0pquvB?G9NhSX;jl4!tR^0CaKTN`Gfo{v(M3LOoHSfa=1u8r_+Y>ltA@kTI2GT=e`q0pp0uq<61L5--3Lo"
    b"OrD_M)OVvf+eFH~>xBG_W5)%^Guv3c`{@MKpTk8V87!^vxaiZPSP5V|td7AN>;lDAmye|Q@0~+6c$kguNj0=Xh<!CYv9I=fGsE#q"
    b"V^$9dqXV=Nu{_l+jvud)o-=5|kczap@Op6ZY6zqdvG}~XHWxY>;kYEpH+%~ncQa!NndIjSmDA8JS(WTBAtEQqkZW4eCnQqnpIr12"
    b"xCDZE02K@}Y56j0m9pYx;QPQjst&jrUxr2NLg96I!?d(qKE&}hDeMF7N}~zryr4&K_=I*s5c);=Zcetj1KCZl$otK3L`N)djZ4_9"
    b"s>yW=VwXYSV6f$kL>k1OS+H4u-ImWQ_0G(12T6hg{B8_z;{;b7?0N$gW|97v2a_AMGzaEk0Yf;*xL-Mw*BiS>tqy=!s!O2+zUd>%"
    b"5E2m<))@mi0n(D}UD;%a8L#1MwV17&943qOOLtOmg>Y=1ks{t<;;Og&h{vMJ&(lk2w5Q-WWZ;P$bmEY;H`ctG5#KSN7y%9RKMA?@"
    b";Cj?zu)DHV(p$-A%P7X@&+tbOQSn0T1<CmcPf8z~tc-b5gJ#nn=tc1nk!d>gIQTd~k`BgebmJ>cYCF)X3aG~HUv#6ypWz-$B5?|D"
    b"meb<CFj?BNyzG(+#z^ZugTYV3vn7Z9&Tj%ezS3$!ktHb%nPF_WkGW`Uy^dQ+{v2%s0I^*bhF&fW54*hJ*vgRMxi1bzhT`r^!{Xpv"
    b"N+Gd2iQfS5Jl!?7mHk8jzGcNa*C(B+d?QHbs%`frJMQ2tYhUBUQS{OTu;TU=7F)>Z*?DCQC}X7CIvvey)ePnQZ-Lrv%_&yK9jXPa"
    b"i^NT2NmGF;$NfRbXW&^j=t_Pw=8R}PiOiBF*6~(2?;Vqo_#NuP5b5dt?p65DVGnA+3}70xYaOA9&XP7SktxB0rBuLNIvZ!he(y#U"
    b"wd7qzzfvjq==3FYuD>2e&BXqI&1&S@`(on#@Pbq4G<E~ZA+4#pxtCtbYa%MsYqHx|wfaIHPPguXU;lhIQ=#v+>5&11zvD+|LjAEt"
    b"C!rw-M<cM`%?4bQtuY$i@Pg18NeCfGAQY!mhr5~6p%Cr8q3vYpK5l`+lD$Mt<|LBF2}-#nf9JYwP(UIh*hLqL_n!^Yl|GnqXYN7@"
    b"B=KDl!{e5dg5401nG=V>moc?LO_X5w6^z6h)YFe%f!Lta?I*~HP$aNQK9>s#+_uFq$Y^z)V}-44OJslX;z(2C5B4>73V>J^9-6)y"
    b"JyfRJ)ZDkcq_7v%@5es6(P5@8sZUumdu!khuPk~d?>Wq6@1M(U$h_icJ1204D^{H4*Z>Mv%x7o%o~YI775oeXwiy+lVWF9?o|$C_"
    b"|DXi5tTR2a-4qZ2>Er>Vgr=HM4wdK6<|X8`?&vj&^*Q<4cPr@&unPozf`kQX`T~L7^teFt)kbe2XPYC#Uk9Wn%Yc~vkPnM=%x<EN"
    b"y<woRlC-(z23(B7Y3rXQVPW`k7I0ylWlJzzY8k$-%o7O>+nh~+K)mEyFPQl`j&D%!wR+foR$8+AGKz%I4Bg3_L?@i*{_A#-vs=6p"
    b"*`yR-QDT~N*2s(vt62|ky6Ny#MnL_uoJ$^#&Nrt4^Vc)Jn-^si%Z-MYGx#BXl(v25e7J`fvR6Y@{=khhtor!L6p^<Y2NiNkg${4Q"
    b"l%=eL3j<=$DM%XfyXPH~*rm*!_c%*S&IhSQ5;Bx%;NdV1-~|JHpK$LE$f4znzu7LfveA6>1uWoKXK>UH&&@|)ch=#*+_UsL%q49)"
    b"0;@rrr2qrHY0SMWnejcjs4_cI^#sErJH<P^^Qd4JOR|Ej{CTjKt_(i&$)Jh_wMlVV1Hw1+LbL9VW%A1ME7Ja4MLuf~N~nPj;@5s)"
    b"iVw{#uzpxwAlF*C+|7VY=X{w`V<rN{n!5_;0h@}Kt$r5o%pouraETtjX5v<>Y64)(F=Ha&2LSeXj+_xDA;(PwOr13$Z*g&{fbEgK"
    b"pM)Uv*In+7O*`cxg>VvU_-hJw!#Qj<uI_Ar#MfL(YIWEDKXh^lL<A;%hE~~G=FSgw2ACqIJ+*<X{R1AMvtM(WySADG6?m?;Iz%TL"
    b"WqXxC2$0h6xs*nA+p6X&wf;G^p(R2`@DxR7+mL4a*Krh!YJU@La=*C`-`F%93s;c43CS+*D2QPD@+loK=6w2Cx(Gz2UPMY}Be<|n"
    b"eZ;}U_{3r^lJB$3`-#y$s=S*Lr_|;K$@)eYDoYy@lSE~TQS}1FJmgVr_4xB|Xtf17q5qN2$gNUIe6f?J?mtkkGw78GuRLHoJ)_~;"
    b">+Nn0oE(Ha*ILbvOBsu5<>)h31WE!49U9z!^=boq7kHK2b?v&P=A>W_W!3=a?S3bcDH(f#kZOH;RIEuqce6IUC94@IL<XA&G0FR1"
    b"0r?9&%>&HxhPt2YD7u^o6y`_#Yi`2Fb%GO~?^OJrzv=z(TQJE39yibdkQx7AI)f8>>n$SBPnamn`X9;R0|*|>{n}K3Y|Ox{ZMQwM"
    b"Z8-w%ZoOndDOdP>Tg-e%3h(jxA&JnKT$qHj{+5Nc8LHiqP7`pzmw$?+PAU*c2X0z!8PO-F8NnkgUlz8)-!;P}{ok9UAn(Mj036sA"
    b"mW9CE7}gsojJj>_YN7zhC#NSf7d@YJr`#NABDPp$VK{{QmK$iJQ_fu|sgdl&P*^HxBoFCfbKb0F@+I5)d501h?pXnx3WtJ>;RBsZ"
    b"UxrU_4emlq7$+fju$>@Fi0g{zG=uVomay+|9@qNF50td~w}LurVMq5y?_?Iu*zwXUpSULJ1m|DG7exwY-<g9<H*Z&Cl+pLcLO^_D"
    b"nW=@-#S^2Lsi#MYy-St^!bJP@zr#b}))U;0?as&Nn~5rY<>ZvK==M}S8JbjGN5QO}xtZz%=KIgNe;%N?552O-mJ2^sShPB3%fSNo"
    b"$xhz|_rB18c~&9im*U<&^PL2KP2j{j>5@p|#q!Q?Ub^8RVgdhDW72%ixOaNM6$b&|APEiRQahR&5d0Q9XM>VVE9a?`W`7ECD($T>"
    b"F_IfDY{2pj*+5VvG^f`PbG#SpdPyo#LX9xu`n<N<dt5QV7XLf<4KCN)n3Sj(qfhDmm&jc=rH;X^f_hC|#})8){%?Bg$xjIedrAWE"
    b"kfiEp&X}fq2hci`oG38DY<I9F#CYPxkZe#a9Ipu`PGTL~S1VwZV^7#H%JqTdh^>c#Z-R@f-Bb~0!IM|lex@fA5sHT)gv=$dgi`%T"
    b"aPs<JV(#=cQzQ-Ot8JI)hpdg2?-k?%sbf<3HA|F2D;t?v9PB#6+Uy+d5r1AN$jz7Mun{z%mj(Vt(HnHBtV%>?P_qg*63-zzYQcf("
    b"yz{ZU5FeIpb1`X%+>+dpA=E-r>Cgm-;=1F<3@t$S5>mLbFphlgDFgijL8*~ez_FV1Mv))wgr;h|m<h;vQf>dIOH|74I(HAETRQ>)"
    b"^QfixO{knJ_+LD37W^GK45&k$o=l02p9EcJ`cW>~PQ8h|nClvkKJ?7uylZ0kbO!RJ)8~JXZA%+CDTR}7+BW}dDJ6(!ass=1R^?1U"
    b"?Fzc(F8ETfW=Fe=FgpTuw_3d3;5HfBjK}dhA-X6Gz|<Xz13q3EhM2R29zs=(F?=h3uEqMqG1YS%{vL+9XD&@z_bqS>kWSH6(^F^S"
    b"K>!SL0-F9jgvy`D8X``TY@W;+Ogp#MX9@&fdl%~%VHOUaRktpQ>_u0i>tr+EsYb>Ry3i+JADge#*<qlIB8YRI;!}2Yt^-IJuL#jA"
    b"DjWO1f@#6>S&Kz5$~bM=h=&?_T?OWv7o{$wPh;6F-y@VZg=~R^QK?E=c1uU2Vc`mVKYEbTLwI$FJY%ZjWbRhJ{6nCry(|#-EM1fa"
    b"BPi3>(C(H!`2uj02k*AyxT0KVb_uQ|eKQ>j#iJB>ja8fWUm{zGPNmL)VB`(3`lneqj1n5}l%h+-I7tH8q)q4g>)-H(yF@PSj5Emv"
    b"ooYG$${rhn!6+hnV-L~8=mxpLXxT1|)m+sm^N&l0SvIns5drJ9Krpd->1C>_g26{LF&f48@;A-0^<5Rg)8<RMP*PVeRtY=IP=lWj"
    b"k}Ea}I9!pzOl+`xnI!v)%`a<(&t1CJ&RVR#F5EJ>;FmlC6?fI$6s2~8f)pUFz!C5i*(ld-=U^?S2LQc=s~N2L!R8ZO>B;&<<G5EB"
    b"Cs)}~;h3@&?zRIMEYG&yZhto$WDvFERGjPA(nMl$yV1a+Q;_*c(NcnKe_#-`J}pODtABNJFn%RS3Og*>SImz02Gq^_=M|JU;je?2"
    b"lxKZ#@u|1BOX!%2oaRtPZPno-+QTsK=ELz=@Ka*BNkv95Fg{eJkg<MrjstaaysU)rm=&7Rc5ob3_?>uhy%k+b68nj8Y(anp4$OY>"
    b")ms_5tZT2NE+inikSSl%fmxb}|M%k)4=qMwT|yQUrw*l6IViTylw@aPY=)X9a;PJ=7KgV>k=g7rQHw6VU(l>JNQc|>iJwPkw=AVX"
    b"xWE=4_5%airoAa6CF+>a^>*<RXYOx8o}mRhgXjj@qB2f&4zZIx1OSv5E(xlIn2}>)fQNZjJ_If>2#fOZD2kEt%x;3O#oNoXPM7CP"
    b"?Q^8wxKH^y+3dz+;F|iVGb_-=X;)FBqh<+$NThH4{26csIR;4BRJ^<)fUT~Bt0^0M=fp~uhlG!8q+Ah{jz@9C0j3U?%@}RB&=%O-"
    b"C0-F0!}qo(ntgb4Vb2jXI(|}$4QH>i{wzK?J7n6HlV*8oG!Nwf3DEF(eT@@3p@@W`%^e5gPitlh55GyBY5zJfdWQm{t|(LQG3wRy"
    b"V5kA|zwQlq(Pw17s7qpzv#YH%sJvr(5>5><xGtUg27EHp6M?4iSI4N70lYz{r_u}!B#wL0VB30tR?A-)b<+1t)Y4Z`^3q^d9}~60"
    b"o|h{dC%A1OKY07Byn=>|zb7D8CT2$QNH_SpEZjoFE|xRzY}Jl3?1v9l5GkY|o=X-@{azDyu(gOn!r__!J7XhVum+vUS3><$FBQe;"
    b"%bSim{Vh=rH3_#MDU%?-j&CVwgsKSFe9uI=?~P4e`>TTDz?ig%mjzT7eEgRxVM)Wxn(Zfu;4%#XA~?FKP{z=t<7BDUkXM&6CTNI^"
    b"8g(PoFoEPZ{1y^CWNF3B=1L{?|Grs#)FR2Xbuo*nenc#JuFVGHwZlIkwVmWjn`UV3+HB4s=ROcvn-~YrKCE<^OWPPpFI=U^)219f"
    b"VL^UpNJiwtw$BL6=m)|L+=RN;Z}8CQn2Ab=BpevGf?mI7u0R$d;HWt?N%mr^*U>sE`Vpd&BzF4Tih6^CJsH)w$30Rn5Fy;97uqD9"
    b"fZDqL+Y7lOuCPz_6Cv84)OZ#?V%#9_ROH>2Dz~<M!3@~8jzkQVB0B$>T!@%s5lvdt#RmDT)BP682L1(2&S(TBt{1lM)!L`P103pG"
    b"U5ooBQjDh7XDj-m4`FhZthBfQRSoAnyCQBoo{Rrzb<3giTSK)BSm@DwEX~Jt(hh)R4%MlO*-;QFS!_ldEZ`h5WTTMIp+&jZ0TnIz"
    b"ZygA^$b-8bXrWJC(S*1$rAt2?oZomD;vw*N4_!h(81^+SXgq7VMcuh)u0=X_b^Rvr@CS$s`oa<v?lG`?T8H>8eDw6!L}{{e-%a`E"
    b"iO}Li!s>?2b0*huBlP78<<#dU$Ze8f@?!ktO0s8)47v#A*5|vSMhk$^hvrrk$*G3S$HZTp0sE#$n7g+_yM@u4H<`^(J{MGi;1B<#"
    b"UsTOynm;b>o=3u52{&18<?$qynVp!Fv1)~qOqdXss-~(}TkD)LOX2`rfy_|#RrwPh+00ilhois56VVg<agfimI{+2U+ODMH1}Am3"
    b"2Y`e7W709Ld}h;h00D)k@_@(?*c#fMpag4BAsaeOnLdDOD*f!1%>X&%nsc|uekT_~qN1_wg|jrxHI*KftN<t~L4d3&s1O)+POmHp"
    b"J5&WPI!r*i<#>naaBlW{GZ)j3-V^poQEZyZLZT@$h0<6r@IKhDuH9IBD>*NsVKCgNY{VH?a&nHg0ozrWy}FPiZO)Kjh2b$H1H0CU"
    b"{t7PJ@>4)YAGfg5VYQH%W3_N`evEAc6Umm;Okdfc7wK_NrT%1h$~fhtkhoK2>=1NYm%t1wYni&pw&TH+ZO1UsF888j;Pz%1a^F}0"
    b"`vI@7%MZic^VXu;5o&Zo?V>IAxLsywv^zd~3}u`yV6O3LuG(4tRU{zUr`azzy#Iz>BgyUq4kXYZ_1fbuD2dI`$&K(eR#yGdpkOA;"
    b"97n_O;X-*6tS?M^QnZGtW50NL=|n~3Xt@0_0QcYLgwB-o6$KSn%Ufn{FVJ>zea&KJv)SIPUHQ%2;O!y$lOeO*mH-5SR@~|BuzK@0"
    b"SVDh4E4t&a7i+^3&bpAm@FUZ;wFq<SW=f#C(moGYHsSdKZW9o2wAj`A?(lG~ESkh4O?x%9D_R0cu!r+?qhx;me0-(XvjbjrFgw_t"
    b"g+{@TG{>(f$H~F#P2t_`?z7KEgK`ha%tz<AFRjmp+yl5F``qW@F}<BGQt*jcKP}}nv(SVSMd$QCTa+Af&fdHJ<{p5$<@VHH@_R4S"
    b"Kg8H+YjL3#TD$vbLsg|WPEu)TD$M4-b<10<)coI7J$r(LChpAlwS@u>^$Q!@Ek*cNPj&u4pOumkrjC=L>*v9rK?Ocq<mOK6Kf+}c"
    b"vWjVZTC<2Xjl4D=8Q2b}1iNE_kezU{y2&^M0wABUcrFC`n}LQXX7dp!4}b9t_-H*{d&854KYO6E&vVFCLA$1qfqHC}qX&&W!B`>)"
    b"Z&%k2&$*i(<vn?qw^{6P=NumxP9MRLzow3*f}Zo`Kwo>&u*COUz^qxnfYN0GqzjFSekZn?WBU;;QXzztDtuCr#kn;udb>@^ox@5O"
    b"Vt@tKCZfKnnvqF%lWiuBOy4r1jitTOvyUS}gW8^uFWV2EE?o=|rnb>=y&Lc#weMOgGT-l_WxZY6jaCW$`urBoC~pGr;DNi#^&X3="
    b"zw~b>uIDY)+wcjuIJVY<GWgjb)k7&}lb9dR%JtCql}W1X8#H689WTu~5J4vE_xxWFMLQ?+>M4jM8KKzt<Dv{xWR*e8`40<VAx<z%"
    b"%!kNIejRf~yCbq}IHZI*t7$C~LOeR;f|c8C+_hbmE?=#x%0^vOup@@k35IAU$OERx1Vt}2h6>TUf@{c$$1nSZZqmkuWuLF4)r23Q"
    b"38r70+qnpI6>Z$0ma7;VYT?3M>Z+Pld(3LGRfc9F1j2JwA<Ry=S3r`rj`-RT`?#pHQtP-;I%#T8Tx{5ew?fO$6nDHEZXcM#OcR2z"
    b"1+Wpuq04N3X>^-po+i5#nawln(5{#Wv)BX4WCxX<*203cMwk%0A67d;3nU`N^Ffi)mZz$ge6Ry5k;Mu)yX1U`=LVr*n>pFeqFy~i"
    b"<u_r+d0aaxV0&@VZ7A{ATb1$g%+#akrTl!N0K7@ruk6rU<bi`ODQMM7FC!jwQlQT@CF%k<XMAGig^B4f6(^Gt1ZqOn)ZwxbJ73RP"
    b"fmW3HT+>n}^!95T5KF5g-OTHHEWBQRHr#E0aIde`Z0*c?$Fr!uJjvX6Lxko2f)wTeVGtktTcc5P9>pE{weDwhPbzuWV=)FOisA?9"
    b"8=o?4C`<~$f-6E=bb9nvdn|B~g^R+m77A2@R@swSj1+`>(_RTYc8^Bo>8|IypIEEsC)%3apX6Y;LuK64qOT23!Gh_TnxTC%|A<Mo"
    b"xwJCDdaN+o_a-AzLQRw%=H*4pV^`WFgBd{+giPcZNgjS_Jqg(_WYm9kculcE<bICE$RYdx?EzFI?2f)ldRzJGs_p9KV@G|};?YEG"
    b"5At?;p2EvNl8}F}ns;pWw(?|oD|wC@iKhM460h8@QZ(GPUaGHPoaf=XlIt{dsafP}rP2J4B1SQEDJ}>OxqTE)JGi9?;ilAr;2hux"
    b"G<%gcz<8N4sx{2_y!aa09F*aGf1d{rhC2Q2iSieUr`OfIN``lA%z@o@*&(l5GD<&IRXnj}6Yytjw1W-%mMr<0@LxVoI^f}C(9S!N"
    b"$9J)9b?u}yw---u*45~VdKyG`3WkkJ3_L(4X3>1=7|4<{_poXCP!mLcyYmvvJGS_Q>vA+#v5*O@l!J&_&!<2nr|=NNhC6!FJuQxu"
    b"$n_gBWQSIM;X2!*;zN$IvZVNhgMHCafF?m!IF-c%fc)c?4Lsh#YA7H4bIkdWoey)lTnT)T`?{y>3H!jTp)rmX1F#%H8G3#1E$Llc"
    b"-LX3+>UiF~!oq*SkcUmS{Z8ntJm5tfj+Anff~)`=++gA@UVZrvWTHn*P~!Bgn^sMu^)%w4w#d)^X2z#u&D5eG7;=mC+JAyet7TEZ"
    b"2!k!X3i#p=Vo^vF>mz4!D0?g+UNrXxC8s~tP%D!q$~lhlx*cKoBEp*iKf0DZJM~Zo3h+F=sQB3s_|$@!qE0iFZV64+fi|W@UAbIu"
    b"Xt_ASwKTvLu=}jXMwYO3pa{B~YJDw5;z(yXtdIQ^=T-yhIg?6plb@g!$6~qV>JA`L?Y>uC$d_*js3cN^QT@sdwRO|ZRPH+^UBuFY"
    b";n@4+3D0kr5(>pA7hh=M<L@u5|3D^kLYnAMx6voGvMowtJ0hUqC4(LaT(mkQJUJX!KGGI87%{`@x)ST(PD@+BWf5W0b5i`d9kuE)"
    b"6#Hhuj`m7q;>*!i`1X5)lFG?rVgVZLrq?Y;91?LIz0#8#USiuII@ASp^?Jjs17Nj>hDS^Q8?;lu22%FrvMWpp)9qDp@gPISiEf~9"
    b"yzx?0GqI<qyULLA`olX<5<Iv{prgisKM$=Sofh7JZlVwu2x@w;Mw`L~Ejj=|{;JUPRS+mqFc%JM!&zVpR0yfL^(@3F)hf=7@QO@Y"
    b"kYb^vB(P18`}s1X!B^&A_ZLpDpAUhOmoVmsP5GdxEc`mM*2l%AW<>coLdj+HLs-%^M>w;ORSAK*wTkRa<-9t28(hD4jQ>j+JXJ)Q"
    b"6vuX4Ec3H0SwGcZcvGfywSB2j>?8{C!YcS&6X(L%J5eu#$ks+f#k{aj=-dGVSyF0v0YGQirrEzo_z>oATc!G3GDZ(pTj2l<vNUm;"
    b"X5|M%hI+2bYFrO&tH2(Xh2pL10c@ofl`x^{oY?pFh-IlQKcN9j>~VIP#Lo#e*d0_*v%lH=s$T<#<}MRNVZrt9QcyLT>29)?$uF_W"
    b"V4^D09#q;0lnVm$4G7XqluYnRbWs&gQ^ox?xcpDM`=nmjH0BxVEn4&NJy=HtYp+LFlB&7vt(7;TD~xX~Toi@8A9;8?8pLg3b7TnM"
    b"+SVn@|I!Q%8;K1u3|7&0@yR;DnT#L_w1C#GRM}5{!5Sniw3{#_e?Q*O#mk#5mzjaG3qu^Sbb(i$p!#pr%1n#q3|sSP>$8O1q>w3W"
    b"X7Y9l;#<0a8^!4OCih`j>94KWEA>Fi`rR*gkMvpi+lmB)3_lRNuZmRB{(wwHi5mqazCGNSjyfFfb9A-IH!CJSq@eZs2ARO>V$nEJ"
    b"=ow+5Si|)8{)pT4qd&`1ImFMMfq`HX<iFLmEhFy?|KDPWoCMhYWIT!&{~5XMG5T<>t+0#-bLu+0H?%P!88{%qRWmGSA#nn%dVTM8"
    b"LFu&d7h4)qD^+Fsi_d_@k7_FXwv=F3yOJ|<F2Vk`rkU8`V!(vi*;PXsTgbn6v7!89?wOErQ*!2-RdtlX&Y;V-rhMr}TH#iR<?$n-"
    b"C#acAhrjnm2%cs-GA6j!s=x0zBJ0RThZ&5JKxT->>mdv!_NcPWDCrL27EMp?UG6NeeR4NO0bzJxifz>CA(7TZj2)XDNS8{=90;RP"
    b"4cR^}E<J1!vSGg}PhAhka~=%{Lrfrc{%7sWcG(YZbWb@__fsJ~Z{0M=gK<N|3xwe$n=T8w&OAI??PcUc)dEwtlK_VoJdaUtWcQ;n"
    b"<Jcp<wL?}gNR9|Udikf8VFJ6sSD;!CPyI>5(OPwFp?Z{Pd;;3REFcq(;Rh7x6~n-}{+~RJpC3KqP32XUxv{QO8pGV$6S+D)l??nL"
    b"31gDAL8hslA}EP~kMvaX{H8zIeeCj@DaJ+Ka4-hKF{~>>&-{e*8v;v~NALE>-VO68`Y`~CJz`PK1@I^N#+@h^RK@XqxKSb_P!I!n"
    b"BS}Y49{FJ@Iwy+K=d(g}=Fjf4VmHJ}y1p&#YI6+L>(wphOY^&{8M23_j=*FKvOGoQ!4ni>HRkbNM8aV7%@4l&6;p@$6c(W%JklHL"
    b"L^t2?kW2rS2D_*nMPXB15DLEDYk^?;@qF@mt%Ln|B39^vZ;i+@z1OiqkEG5iW7W`oR5R1;11X%ClZ*tCc3^zMccUGqda{z8{S=_{"
    b"Zp9Cq(BPy&dPyg0BHYohl`u7tF+>RTnk0vp`^te;M_T-pGKS7)^f|N_DimuYK4G=)FKAMQuGh!5Mi_T!HAmK4o5$cZ7U2U~I7~dN"
    b"^`yR2sw>|K;~=+I*st8`=(iOq6QD3QEE|slSJI6<DfYly@NQ@O1gr81S#Xl5WM>5Ps4S&M^dv?BzuqSh@G9-s(TRrv(A*H%#Ga&<"
    b"UXTkI`yMo&lU8ax(P#~qZ-h-A<c0J3n0&ya`zu6}=3aK_2OD(^`@^r#IYt^_>m=(6@IkDL<4TuQC<zu9Ok#q7I^jS%z)GT~Ycml*"
    b"9!c2J{oA&o5ln=^`3eH>-fCTiV(yIxemrQe<Go}wcSe|+f!)38{8*i-`B@hz{aa?9i8S_ROnc%wV66riC%#o6!?YT$2(;)G2nH39"
    b"6rexM^1gSM*)`d-ae=c<(Jy!MqySh<4sL&jB^IA+(^|CLtYf5=0~91MD<{wtD?J16ByjN>$V`r9j3nxNP2(^nUp>U)qg?WM#wbLP"
    b"FEhEoHs7~X)_R5zVm5Po5sB~PVLP5=LRg&G$cwm?9fsYwRs1|hr`+k2>dL0>A^EkB*DSxQjN=Q34oXbaAER$R*@1MN0USb%>l0D9"
    b"x~GNHi$TY^SLfk~=iEiH2Xg(Py}yyC0nA;b%7EIa8NGbSss0TKU+beRuu1@;O>cYlk7x566}Gw&@AMHSz(@^CT&pdAIFNM~Zid8z"
    b"hr~}O-+wXt>`mzP=Xefets^G;RBT_3W``i5*8?-c8H;$#9aSzIjA7?+Mf4N6a*>6*l2KB_p8)lj7%I9~Y|UW-lMG{WCuZzf;4Jg#"
    b">9^1tp#<CRRly7hd(l_KAO?YTK3}r=P_oqCnD5|`mFM=TZqZ$$2Wyln#EA>B`Rj9Argn$&6!IZ2liLekoh`T1YmCh@qsW|9?YDz`"
    b"k$>@YPN418h5(Ya=StpCibw9508GpPw9Cu8^nAZg$hXbrfjdoQ<ysIwms(#<P3$|*;IcKVSn%ncU*drJR)nhcpdx%HSuwOc`7`T{"
    b"swmDNXn5*Ykm}JggsiU4N1xeiMmoy&jIDrbK$EEAgt7LBd)T#uWkKD=kLfdjj0I7E$@a)E5d^-S>rQlsASbEVy0o88ITlHVk7&fd"
    b"VI9gkDKiiD8O`wqB?FD2|G%hPJNXs(;(Ti5$w@^^K>|0tMzlfCNtuUaGUlLrkH$5P<n1|cRxrN)#Co}Eror`M*<Ke~TwJ926lfyd"
    b"%Wn`Zu(>2E!j?J5fSS)tQ)=@l9X=^6W+Dc@rVkhxNm)Vr+VraqBi|q3CAJqBdiMWp3c9DurQjrlQ<jHwzK2d&rEQ^b;*?)GQ6}nh"
    b"12-lazqampK|0gblh!(C|7vBw{*VF~)aGskrcR6i^fFiCrauYzdj1n(g)qTwI#A*KFu?>8lzVU8WAuj(SV1^@>8v7mX;4xT<7Vj_"
    b")K8n%uFOL0;~Dp|{&toakCYpWI7M!U#DJ0%;w_pPkMyF6>%Frd2|aE|Ql(U_YLmlRa4{Y1xispYD4SPX1dmFhPpN?{-$Z>f;s7=^"
    b"SzIXLt2Dv3{k^5CsSe0h#MkswLun2uts+iZe6o^{u4_cy=CkJhZT^J?$K7gE4W@!|QS2<~*0d_rXa^V?S*67vspcO@@WXW-)+P4#"
    b"hwXArv4X&EWUAbUs1Ir0K~1_%+n4i}P^GU#F}KU0vlJB!XZy;2hg03|Se!<_Hw$Sxu2-jHcc4DqYCBrz_quI)yzV`60<qJVKuDig"
    b"1EB&Bq9cH#hyJW@=26C7qKlK|6?^Jui#{zE>d4^aF%31UIZ@C0DJgo)gS8I4>AzC%>sU6MFezZq^pc}OHM$`&#Ux-mXSn1i`vX&{"
    b"9-);;v$6&k|3RF^eAhpL3=*URaN_?NMgih<cht_ariSVQc@q>YX$9ksy8~O5q>{h#qB+E!3&5)#>TwCGM*N&pG>tA>?bNJ2r$AFg"
    b"%mwBuZEBO!2QtZir0i-J4ZY7!@~nRyt=zfqgXq|});rY;W8@v<Zj$yc+sriw@8;cjNP6J|XV%5dKQ1b!Sx_V!?i6XNOY&`?h-*1Q"
    b"bT@=rkvBApA^ZM1msx;>(u0LumfevFG|wvbp(4}2G`=S5Cb!i<`Io<py=eV(#7fX>>d+dGNRFwx<AaRC{7H;Gw#UVUBhk#zb77_$"
    b"&lB*nnkqwT_Q-3~oF_k)=YAWRH5+I1-+%mJB`%U4#pd_z1w81cWZuEpr?C(9J2_|aDdEJfJr&V&TJ+>Ck-$eDg)dQ)?K>aK0<c@v"
    b"jPef>`jxYwz*VgOZyLddJ=Ez4<6OGvS3B2n`n)n?6e0=e^K$JQTRDYB`k}XEV4oTV31&pDFkvhqQssqAWKCjQt1s*?-4@x$(XfX@"
    b"r<ryBKp%|huVC0jn~uVe#lpq84gQ>{pdd8@3~V^U4etr4(tsW;ZqdP-{sYorpW`rX7tev2URdcFSLhjK4kjyuh=|z()&5+gcy!F*"
    b"lic43twWQ1T-(>64@|!Nn+=?#rBK4p4T#64(<(|<uDNuO78vZh2B_%ZtxhqEE#bI)+$f~i8RopvPKA3NZ>wMO2?qu+D~vm5EXK+w"
    b"#qLPLKF1BRD<YrSH-VU<T<Ib*o&01nyeIl70g*veTH)C83f-q4tv$D@o>mUgFhz*b)B1f`@V^jHqa1?yy#g1E4rsB|bl0|QUFU)G"
    b"g`R#wPcJ{-_>8~`{H@~kd>C_G2RAeE&Jp7BiWy3$hfEt*F_=i2sfVGl{IGs_B!8^l9ojlm7MgOan%CHM%)*3e{*WhbiUvyNZR;ur"
    b"!aOgaVGTnd&pqa6T6WA2SA#=yPs2mRqmGv+W`KrL9Ai+UvVWb$=MsZ5DHsBJe7}=@GD;>?Nu{WF+v$6KA7x*+PLVHZp5ra_O#}r3"
    b"VVYp*rI9L4XMODSg9xmN55lyT*AXjXna)Yr!%-7T{Gc)LpmrP*l{KH!Ejl42DF>orH?<-j;H1hW!bvcK(zV!X1-Ys&<6(-C&`9!9"
    b"y1%$8hY^x{Fe4`T$P*^i$q4|9n5S|T!L?)Q#lB^uwUEtmT>FHL8`yj3va<5UPSHubM1Zy#1{E!JaAoJfjn?26Q0LZ4vfp$>$nx5^"
    b"M!zZ{pW*6Y&lf83SA*>ct^AJy*Mn7cl_48?l=y!sZBW0@J3?H-zp?KX6DqSKJ8Sp#6&1vz%n`do(I`5Y3eQcs<OfGtvC&ZJDLuw#"
    b"c6OA25e&KSnSd9J>JCPxL)C72!0R0Q!gF6YLs6qa;2oRLJZVKm{)gQZvdf^o{?q6FD$uF4C4{hcFP;JVlGe#LnaQ?sWtE5QoWv#I"
    b"+tV(QCzu*`yI*iq9$FP8bjwAfmM$;Zc~(*TElM*XwXE>_3JOO25E)%fEBT>^*=5a#nfeNaCZC{X>&_q0DIG<~w8`XZj}w{qu?@^9"
    b"3$`)tp#Jnl1tDVZ6~)xV8KXX}q3Q@TIeiz5f|{{M3z@f0{R2_Rf=l{$t@xCNf%600{&SK)INJlQh`B(oc>c7Rc+rEYP2I$bzP{PW"
    b"<P_vb8KngwAC~u_(=@dIC~!JidD!z|R>JQL;>+^X<1n5M%f-+E_FQInO(Eu!w%AO+W7-XurL2u2!8Mz_B^Nt(goj7nXD}Z+?4I6m"
    b";&Pc`IsRJrb+gPK`b3U{#uDW~=m3JHbUS+<VZ+HFFR#e*$qD5wJ**{E3X~M%YFjGf=RBkH((7-;pjF^`pB}WM4$6eFZCC`P+lQ(("
    b"d{(gMzRvXYG|jS7&u)?QteJ&al4STAPlJrawCoi>j7R#`5@+!K|1FJE1e=Oh1ak^s9NznyebB2-aU~@9Ct@6vFvY8PET*OmY3n!p"
    b"1bz=wc;;{P$2voKa|kkDfi0bB!PEjf<(KtS4o$`K0B+Ok`asJN1Vipdv~7N6GL3!<LfTC&UvDp;Y#=O``K?_i+u({^Rdb?8BaC~Z"
    b"hB*4fbYYnwXtgT6Rg;(eP-QHqY0tFJ@2GVH)9Q#yT*O8b4HWFFzdCCuzrbG9J3-gax*e=;u9Ct;PDVtMF6s{WfH8$@-9aUi`tNh5"
    b"8eWJ5kaYz{(6~fjo>CrWw>U0CQ)V({@Bk(>yXvW&7<la)`8HhAehZi^ZxQqtijytkV!2DU$V`;jdc;)d;oQ7-9c<sHi-C4C*s7h|"
    b"*m@;c-@+eYjgy7oAwzY+@Fx*mESyL`GAUk0M{ApS|Kug#fUyKT_GuS}n9{g*rNNqY*%E*Vea5_6GG7U0YRmuVPZ|+DW=~A2@&33u"
    b"=8paeokwso>a)V;mW*}2S<S^u#MmXhm;i<xyAReqmT>gZ#Es%=qQDAia+F@cSjND+&k;`YC7$=NWb6kp$IjQqiZA+MH*Y#-m+S=W"
    b"VQ8%>998$ZJC|{bsNRJ$8G3xZpaEH3#?T3i$Ru~8IFYvQM3)KES(=2ejO4<XhH0)sRWY5bReW`pf=-!G(+Y+m->N<aDz#DU54P1N"
    b"gt;?Dl(V<wmI?GV*Vhkf)PZoq_2?(-m?;2Il6!k&vo`5pgQvU!id|0uo1&e~RDcX|8hKm9477h^&g`UJ`T3^|_?`AF2#Ypq1gQD!"
    b"S$AP%v4A<e&%EgdL1G>4%1rR8flO`%&7-Qt73C!^TKf4kilaA(II%<S5|i1E`kAaLyfSLcahnNF1;OJ3pIcLI*B!>+hHB-pFw+p>"
    b"Vp-BR^T)voi7oQ3qcXBv#K^HUOhZBA2Oj6AoRQM$N@^wcQ)Q+ap!@`@Y%o1_w2bw46r6;Rc${?9DE7>`ljN^g6}AD+n2Wc`Vt*9h"
    b"mlRpzBjfi^E5=A7#<iwzdG;XPo61WbgNq8ubEi~h&3-7ZZ?{<1X>mR1b}DAKxSiynWQJ@9gvzaGJ=%UJ)wdI<(+>Z>9>(lKf>D_L"
    b"X5Q2^nD&LXJOC=CQr`NLQ&&@rZ3oL%W&H61?%8cei28c~J1!z0Ffj2XuyruG&DS8$D3)4fgQofJGjL8`>_n5$PvI1dTiH_nM3@TU"
    b"=DWs~TCL<q{rD%eL{H#^6b}^=+TKj5;A)q$yeGw5pqc0&;fPXKT4iqpr;6qZIX@J5dX<IIPxr~H>v>~+&O6IOQJ9VZoBr66T%M9A"
    b"=r$AWm4#dyt~>d2iWd(aZ!GE{WY>*_*)17qm@86u0E~E~lUeGVEcCx}lYM3Haez_Va@m-Bm}l39ZU9xEhdAp!YZQmzXh#B4A6-YM"
    b"4L^q(*lcdX=!<ufhAgjZKBa!xRquVyw$UDH=dU*SZ*zbQK`{0OsFzP_FO{o#3Bc8Xc~y9Crn3Ma!P&1_sH6s1)=zvNRAS=)*doBQ"
    b"wK0@`7f!uQFacvQm`$&@I{UKeCLJrrbPwLozRNe=D2p24v`ix;EIqqn(VJFDgx5dL{htf={{sO;9lW$Lj(Aa-B_BeLGh9=!?iX`3"
    b"-v)0Ej)RGDTtS2n+~|qHjhX&|h)r2KjWW<y<V+WZV_yyc=o<H)fUfeLMQ$rd%c{;3qrW1*u-*Z{%b-EnsOs*tyQi8b9q=BApav65"
    b"rqvcR!u}r<NyfTj7p2HsKoWlQ8DQJ2_gLG{*VyPf^zuZ7-4|u4HmDnuK?rz>Rql{x`dJ)#n#M(15ONLN;|`#t?V@~mC$`FfT6Cqm"
    b"tJHB}Ko7h0P>HZJ@kF`_5=V7(@@tOSpvv5R7Rk1Yj{1b|HAk>nf<_+zr-taT=N$H6QX!_8D0JD1sCrP0E$Vef^vNw(26a4P#|>6x"
    b"OU4;d3$tg;9FLA4v`rST>b?f1<KV){<D3$*Nh3d%HBL@98X-;*?$*tpFpX)4X}G71l8<&4>>Liaczt_e_N~URC|)2S-r#TZwuFS`"
    b"S!3DY>}m#%PqF+}7#xlhoI3b+B-9Y4!Y3y{cZvOjqU{{gduk2ODYxBphYB8Voz+r((%ZDg+cAsBkm{#nG)2A<TAif3)r~MY-R`Q)"
    b"l0OM%^P0G&E3t%fhKh*vvT3G$oB{RDOjy;aKbze3m5TNAhhaC~KNutT$`=^y`QTJMI7y=FmInikGXDS~2EStgWkBtaX6VJ4@&5dk"
    b"AHWm#<!a00iD52+wLoq$4pMGj4pcw0jT+wZsSk~BT%Yv|K5&7()Y(Bp{>ipXNPH<?%bYyR7B*g~x_lCnb{aH9e)wSPt?5+BLQ{rB"
    b"((o7iKcg@C1H9+ihlwp&3c@A}2z$x$96rTKq?$%0WR1NRkH250SybTJ2vrKITD4}Wx9k{XkR!#NJpgyp2+@@T6lmq)kUg`~K|^ci"
    b"at8$u%SXcyp%$y*%q(y5X7J;~jahSoQ#1ph9G3&AO~y9v%00Cx7<Oy*C~!?xu(F2n44jI&n3PyH%-zMIjIOATaE5o{zv`=qVP$Xx"
    b"T-7QMc_(<fRx}**TRHSA!P5u9F)<mwhOO={zqx|9SK6Ud3N^0YCUl4Z$;2u)#b-KT`gB9I2{Xn~&UFYD!g!rjanZzsl72M&o{Q-g"
    b"tJ!IQF=eo%oi$pyaDU07oimpU9;>LqO5XL!SeSoKA3qMP#I;~*y0~^CnlRBjviCszf)u^I0;Z*xlC^onRKLfgX<igdipHz_xYOp6"
    b"Tb1$gZ1pX&NYO|+;-5A-nMRQ1pWL&cQ4)#Jr(j6Zv4wcZ^T7SmB%C8ba|dOcecO+dcc;@kNP6@*P#256id#O<nPkdGKm?4(0^$qM"
    b"(mNm=VNlVtf-Q>oCFyy5YHEOjLJy*!@qKYpd#iyZ!vC!qo=P&8;Dw{)f&9>8s1n4b6}JUTu|~p0mg$by9hsKH7*;rt7qt*XghTSv"
    b"@umUP-;bQtrc3)8S0N4T&R<+`vcliSKmzrh@iVFzBPo_M=G(dXiTzc5`nXZY3J5x%QpvIGvW!;68zzYH<d$>lnVOXC-Luj)xu}ow"
    b"o(s9C=(Q+zTlt*rdDJh2k;-&2dOocTM8Mt|H@*cofST33a>vIDk?*=rH)Q+lWuP7NP-W}0EDM+Kw9Xw~EJ}Wvx9TN5hXt*Dx<OLn"
    b"{wBOM#i3{6&^F0ax_r?~jl`*Sq_l<4{UtFbrB}yYf8DsASw2DFyr;K()A8Op5#SP)%LQkGV6?;>f6QqhjtEn7QRT5zNbX<a6?8k~"
    b"9^rXsvZVB&6TlXrB_mXn#9~(()bWaRn!s>{R8MLaN`WPfkxHzi{*T|j>lu;fo%j8J;0Gow02>hrjenoo=>%0^i{Op1ZL%J}hFrEq"
    b"wH9l*2=Yy@avg3XD3OF$^z$znUM}XcD6yN?QV_lh6sbTm*LG%%bMO&fUV^f1U#j5xGb)_(up1fs3L+tiz?5e|p(^TeY8=fpd*k~U"
    b"H4kkrx#%!w^KRB{be7Dbh}X-AwD4-2o7~iSnz&3b@c2uFLwRdsiD+ocy-|l(Yk)&u<(o<<QNKc}lNnU@#ac0$1$T2cQTsQGYQr3@"
    b"WVzi6!b9u84a_bzAOx8JX@Q1^ti$A^2At2ugok1A0M%X3zse&V`Lfy)$lS;VDLXqh0;`@j)E3Hf8bvRTpGTu(rVcYBq?7ZRm)sH|"
    b"L!g4|3cE}Rvt0jT9X!)fX0%o5h^dW4r-&_bzTX%<=oL9=y^Q_sr=1fqU4FvLo?5Z8uo_H!gE1!o*|G_2STcF<3S#@7$9(MZXS8O+"
    b"IzmU_9Ua$DBoStq<YUCIcFWEkK2r<-(uof^<3F)2=fBuVxWFpvV~rq9b(4Xi)#0Wbbt<D@k{)gYdC>XqA9kO7+^$y0JIERih1Wai"
    b"Ng&X_rUPdv2y|zO0nngllb4sBBf!tXq*5ibGI73FLziGf=IV!5?1i9Qd4QS>_?woc%^DJ`A$GQF>k$k7k@F7*t}z*?IT0m_s+=M+"
    b"I5l*>6cLa8`7VMO{Rd|*t0F0(F{REW{bab!U#^LG$)47Zu9irbnzp`&_J@)E6xbNISy#1XtvYu|c0|4IAblYm#V`|IJFxKEjUqzV"
    b"t|PmyW9Y^H`5Kd2v1uk=!z^j3>(ZZFPjOvo@P4idSexhl{d-^R`(Bm<UQVub^&|qDWC;Cd_-n;J>oCYJ?7x=bWTLN=HUk|;4bR2r"
    b"yY|)vqQZc!c$xk}9Y|$zR$%6eME*_AFET@n>I|~TIv%Sm<qoO?^dr!TOSWS_nS^#ZkIaY?O~T}iNv5bRajTLKu=_na6(^q<5`Tf4"
    b"1vJAro^Y#0Y9FJ(1bYR4zGPQtZTpw!A(F>L31rb|9&#dxsojPsixJs^9)M$$y;B^1b?Duyme(yFpq8O2GI;b1QyhYxUAR-A#C{mg"
    b"GQxRPLX>_LHoBW&SGg;3%uicdqX!chc-JrLNCI033{xdBb)RPONh;uFO99EQg^=jeku^Y%6R0P+4vQD|`&1@A$`g|KC>*2s+Nk-5"
    b"VIwVuxNkWug`C@vqVGMmT~X2B1M1NxjX+|ojVcsTp5Axw--B?Nu~`P4;5!Ttl%_Zy1yeMG`*w>(d23pqRsWNa61FOpvS>w+54P^m"
    b"rkXcd%c)VH4D8!l!dUtFRc5X<k^PIu&(k3M0`w|4rC}^L!F!Oy2rcJ|O)K{%XO;(fSx#P;msz}PYRp76noT0fX7>^pU#*Yu8>z${"
    b"a@3!I)77s<o1V2p){<-J^-6qi7I$1HBC%9QBKx(UcJApLr{ZJRP{pAih&4B7_rusPn%_bX6e}1sPN9Rkv5I`!jrc9^NE5GbUijAc"
    b"-3~*Xd2mE%j;nFd_h;qmJ-sl0eB});_W#nQT*~n2*NRxljT>WbO3)$0Y|kxs73SGhsA45#urdEB5Lx`t9dmUF>F(+wvA655_>7`h"
    b"!3`}hC_Ol6+f06-L&lMkHO4#r(&!W3kpke5&8QlJimPEH$f3nAiM`jvxR>+Xfh3Hszw@S}GTfovkh!;C5*vfD6!St}yTxLm_LK+9"
    b"B>_g?`tY(_b#pB}o%Q-VbXv&aYtNKD2zf1u?~{q5baArvc5`7{l|F+`xbl^djMCOB;VwR3dMScw8&YXE1A@3NCS4Ohn$j&sG#PAL"
    b"0b8)!&o2$zIO@vfL}hIl4b7twPY11N;ugUqxAyVNFJtIb6fa6dE2N>%ObZiOeh8gi#*1`IitJ5GBQh^ha>A5yDZE3lpkA~JNW@zg"
    b"gaCk6CB=3$a%ItC3*!DN<}Rf=Nz$%)B~NWV@HW$xbxrYc5Lq>(He^TOxbKWqegLlwDwJIusQGymW{j};9`oXjDnsgvX=GF%D$z|0"
    b"we+QH!(|0gL(uvlzr!mJVcihCB@D{mayDa@<aXGnPqy$NTq^Hnzb$p%!j2rYGIb@T{yVQSCJahG#y;E_jNF%sPL(g+ph0qSKKWQ+"
    b"ERspc_+!X%au8!ef--skNJn3F+8ZT;s^T#047>$VYmuNZ^Y{6kxE8)3ADqMQCw?}2!<z<yh}&2XgQ|6Z2oJbdeRg)0DGL^+zoy=q"
    b"D5ogv7{?JOm;)Jg)ohBOg6LvX$A*rZhy+nWkFk`)qwIi*P+?`9FMBZBJTuAJ+&{R*j99dz;=^+9U-r@Zy5{r%h1uF+5X@k<dKenw"
    b"<`r*s=s8XAYKbJofgv<WuCIwcbYtjYV#<dIy7rFlcUaR$r-oG{K~p%jaU#o)3CGrdAufEK+>$u>V%ik+ova-Imx4n!^Wvc0u>n>("
    b"TMMyyi3hYI$h(e5Sw3Oa5kHO{#F-7B2Nk5mfg>lDFkUeZj)>cJqddBjwFWWX__!54ID3z<HM(UyIpLl{5GHFOreBZuckL@Q2C71u"
    b"c0B9?n;!KEcuME|-V~s9vI)5;WFJ`JnQr91+_;^%oI&kTIx@-|AP)xO-&6T2h#VN%82u>8J4Gz@kpdba$TlKfcdqS<H-Rx$m-e;2"
    b"B&p4TB2-C)2f$rXtO0HF*B0i5@8VARPpn1qw`VGMmdDdZK2ZeC>xWM)g$9B}W#`q<VX1d=p{s%3e;T79pk2hQe=T+S3wU+Xd9>4z"
    b"NBYlRe@XJugap#jv!euWKdJ@f3}n&=(#`qA*r5tvT*}tNw#x`gbjjr6`sim7ur|%N7`=jLys;Y~G!FC-S`Bz#B;EBZ^lnlapZ)n_"
    b"!vo)u`n-zb*KH?L&SWeX^4ntL@;2suJ=RgT@l#8f&dniz&xrb;OpjWzdfwGNQ?+YdLvXf4@TQZSu+f3<jK5}yQS*Ax0uu!NRhP32"
    b"49Z(Whr8bN#4l9%-t|H@+FaTV)l9STCdG#Sqkq{B_6+CV5tN&uYf1aR+P+j;JFqQ7fy^B@0v)1tQM-x>bMe5}Y2j1D=o_6ym@L%R"
    b"TlKz8u4<MNlxTbnH5b>o>aM#}X18dQJ;1`Qh^Q^|8UT@_SRl^1@B+@oB5JT#Z5|J*Q&@gt`DGTB9XpC|xeucQhJ*oRM+obPkug+U"
    b"Ft%2}Ak+Bjap?QSGqRt$N;^j*k%Zvq`_D<J&u`Lg9#__*ek)U7IdZe0qDQq3IT*eX-<LVRa|+iQ658lzek?^Aa_VVGkHTK&r@3Ls"
    b"wvwVAS3*vgffv&ktc2leUV4R79J}~SMyC*i8*v>{N#f?9)-wM8lgg!-DNkTSH4Y!1L(nC#mutE10S1=t#kEMQu&BP!%y$@z{DRaw"
    b"&rok3V9dK)!s2EJr^t_{>@07I690dYY6XM|%Eivc)_yz&e71XtBB}~Q$4>0RA_eh9Fo4G?Cp#h-#-u^^sRF)_`$|rzS9wP_qRSH+"
    b"x^f46QMU30>E@N36YpCEmpEy%OS$B6>ZR!3aBFbLZ#A^oAY#!YUp)$hd}^cR94LR_LSi=QYeSfA=^z1Vc9sgsaYdW*9Zm=fi$)3z"
    b"bUDdG%H#K^okGaQm_oSLomeL_;AH#Qs@eHu*Ue?pNTtisJi9H6b|#xM!bx(7{su??Rz1F`lA@oF7rL@$gU20J_ZbkFwJj-xC;@;9"
    b"w;ptU0<w_JrDKaSJ~CoWayL57b5wbp9YNm%isfru<XEM&3mh+xW3A4PVv}@1IzVbRftPE*U$D)7%8M%GxOYoiQyPou5<=~S*MfWY"
    b"K+^B8G&WooF@8CM*ZVLNo!(Yro$KRD#)}dm&Y71C@OT0oxTlnD6ND>5Me+#odPpufA1_-jbeNR9*j*-)BtnGH9j)Tkp@JfVh}-%t"
    b"x2{2sH9WU}I&Td9T6q#tXcawZ*cb#7EHGhoF_@c0ftaAy26W;xNKh^=^IQg@PQ4Mvu{yQb@iBZw%O)9sj;f~-NFqhL-44t?DBgbk"
    b"+G=?;#I*|<f$9>@jjKlYbPphn?)4=Qg}>DKx@32*c<8=+A*#_ewH(Em9gy_(##D-}=b{7SwB!@!#<te>2V`-<uGrEC6La9VUzGtp"
    b"J5FPdyLAN~94;~Q29=UzObk>dkpQwC3M&x0;tf<-FjNT*4JFrbNzq{~j?lX8q*O4PQQOq)p|QT$)H}?AE_Bog+@_Yy7i2*<Z|r+("
    b"L!^R*q3;R*qPkh{_7FrB`o#-ywwRO|troHcbmsY{axYu--(Wn@ry)Kxhr!QWUkvx7#TCukR2mv3M$W4+5+e4@VTxW=p(~RvOR~4w"
    b"Vh;P8l9Gi0yuCHC4(U8>h+nIeJWSm;N*d1=QzLAPb)IEZpe^02*Nh+FB7a(bb<5E!+b&~FqrgXGtHYzsKf<z!?-7M-N83aCbd@Gq"
    b"cEqrnS1g2zq2>{zEyE2jBd|T<p#x9%5OHO{a#Zrp!C+yJB3!q2eY4t&L(pmuD>d4g-sTJj!yH^v_8Pzy-y^ddpIbLHIeb36cdhUU"
    b";ESF={1u}+p10&K@Db7!B-sb=>TS51nv(l)^tSh*=xezu%gjzzMs-R=3=aEwKN$bBDXa6Q#%uzXQQ{Hy)QVcC)P~jhl8WPLwxT+m"
    b"R(Bd_%5Do)7oE^WQzf{SW(HJtgsYP`rWz9^p1EbeX+R)LGTujKcb^o9r`7T{YnTH-1p=b?G{-<j{C^7S>%aq0k9WHus4}&ICc_Q!"
    b"UrWj#I8Nyor?&+^i(fU)(8%=G2SW!U6K4Mr)IO<f9PMKr5cm9im6z<5+)B)GqRX%4K7;5+8SGOWbWybslo1wJ>9wgJaDI@}&}!V5"
    b"A#Z>?PXqnKY|ylz;fxUW+fZboo61m~yJHCGcOLPG^TEewx+i%154PyS0!|p}T??mizm{iM7HDl0Fkt#VkJ{M*VC_@an~J+lulP6{"
    b"7dyr7NZuFn(S`9)v-FL4;;n$Zs${Xo`g-;ba?ydbsNjzaSW%L!NkYnHl29_dNNOC*HpcuBK~VX_000006U5FVeu_U&00H~y4&Z@I"
    b"i<=9LvBYQl0ssI200dcD"
)


if __name__ == "__main__":
    main()
