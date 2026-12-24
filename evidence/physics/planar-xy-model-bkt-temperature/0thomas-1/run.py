"""Rigorous enclosure for planar-xy-model-bkt-temperature.

For the free-box square-lattice XY model with unit coupling.
Part I uses rational pivotal comparisons, following the triangular
reflection framework of PRabahy (#335607) and qadmium (#334926).
Part II adapts the tensor-train certificate of detochenko (#314618,
revision 566080d4) under Apache-2.0. That program descends from
treybeathard-jpg (#302858, d633dd25) and nikcron-1 (#270384).
Changes include the resolvent bound for the free projection, variable
bond dimensions and a matrix enclosure for a family of residual tests.

See README.md for the infinite-volume proof and numerical error bounds.
"""

import gc
import json
import math
import os
import sys
import time
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

# Make each contraction single-threaded before loading NumPy.
for _var in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "BLIS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[_var] = "1"

import numpy as np  # noqa: E402

# Part I. Exact pivotal comparisons.
BETA = F(100, 57)
AUX = F(557, 125)
CUTOFF = 20
GRID = 10**96


def need(test, message):
    if not test:
        raise ArithmeticError(str(message))


class Box:
    """Closed interval [lo/GRID, hi/GRID] with directed rounding."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        need(lo <= hi, "empty interval")
        self.lo, self.hi = lo, hi

    def __add__(a, b):
        return Box(a.lo + b.lo, a.hi + b.hi)

    def __sub__(a, b):
        return Box(a.lo - b.hi, a.hi - b.lo)

    def __mul__(a, b):
        if a.lo >= 0 and b.lo >= 0:
            return Box(a.lo * b.lo // GRID, -(-a.hi * b.hi // GRID))
        t = a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi
        return Box(min(t) // GRID, -(-max(t) // GRID))

    def __truediv__(a, b):
        need(b.lo > 0, "nonpositive denominator")
        return Box(
            a.lo * GRID // (b.hi if a.lo >= 0 else b.lo),
            -(-a.hi * GRID // (b.lo if a.hi >= 0 else b.hi)),
        )


def rat(n, d=1):
    f = F(n, d) * GRID
    return Box(f.numerator // f.denominator, -(-f.numerator // f.denominator))


def lower(*xs):
    return Box(min(x.lo for x in xs), min(x.hi for x in xs))


def upper(*xs):
    return Box(max(x.lo for x in xs), max(x.hi for x in xs))


def not_less(a, b, label):
    need(a.lo >= b.hi, label)


ZERO, ONE, TWO = rat(0), rat(1), rat(2)
EPS, PRE, RETAIN = rat(1, 20), rat(1, 25), rat(3, 4)
KFREE, CFREE = rat(949, 1000), rat(405, 1000)


def bessel(arg):
    # rho_n = arg / (2(n+1) + arg*rho_(n+1)).  Start with 0 <= rho_100 <= 1.
    x = rat(arg)
    ratios = [None] * 100 + [Box(0, GRID)]
    for i in reversed(range(100)):
        ratios[i] = x / (rat(2 * i + 2) + x * ratios[i + 1])
    weight = [ONE]
    for v in ratios[: 2 * CUTOFF + 3]:
        weight.append(weight[-1] * v)
    return ratios, weight


R, U = bessel(BETA)
T, V = bessel(AUX)
r, s = R[0], T[0]
f, g = r * r, r * s
# Unnormalised cell weight derivatives. The h=0 gain is shared by the two ends.
delta = (f + g - ONE) / TWO
D = delta / TWO
loss = g * (ONE - U[2]) - f
p_two = R[2] * T[2]
extra = g * r * (T[1] - R[1])
gain = U[2] * V[2] * (ONE - PRE) * (p_two - (ONE - r / T[1]))
# Each positive side-cell derivative may be used for two target cells.
paid_closed, paid_open = f / TWO, g * U[2] / TWO


@lru_cache(None)
def reflected(h):
    """x_i is for the edge opposite i. Site order is corner, end, end."""
    m = tuple(-v if v <= 0 else v - 1 for v in h)
    x = []
    for i, w in enumerate((V, U, U)):
        a, b = m[i - 1], m[(i + 1) % 3]
        x.append(w[a + b + 1] / w[abs(a - b)])
    return tuple(x)


@lru_cache(None)
def all_nonpositive(h):
    # Order is empty, the three pairs indexed by the omitted vertex, all.
    need(max(h) <= 0, "signs")
    x = reflected(h)
    b = tuple(x[i - 1] * x[(i + 1) % 3] for i in range(3))
    d = lower(*b)
    return (d, *(upper(ZERO, y - d) for y in b), ONE - sum(b, ZERO) + TWO * d)


def original(h, i):
    x = reflected(h)
    return upper(ZERO, ONE - x[i] / upper(x[i - 1], x[(i + 1) % 3]))


@lru_cache(None)
def mixed(h):
    """Link probabilities at interpolation times 0,1 and positive derivative."""
    need(sum(v > 0 for v in h) == 1, "mixed signs")
    i = next(i for i, v in enumerate(h) if v > 0)
    q = original(h, i)
    if min(h) == 0:
        if i != 0 and h[i] == 1:
            return q, U[2], ZERO
        if i != 0 and h[i] == 2:
            return q + PRE * (p_two - q), p_two, (ONE - PRE) * (p_two - q)
    elif h[i] == 1:
        bump = EPS * q * (ONE - q)
        return q, q + bump, bump
    elif h[i] == 2:
        first = h[:i] + (1,) + h[i + 1 :]
        q = upper(q, RETAIN * original(first, i))
    return q, q, ZERO


def first_checks():
    need(0 < BETA < AUX, "coupling order")
    for x in (D, loss, gain, extra):
        need(x.lo > 0, "wrong sign of interpolation")
    # Local comparison and the unbounded cases of the sign coupling.
    for a, b, label in [
        (T[1], r, "first end ratio"),
        (r, T[2], "second end ratio"),
        (U[2], p_two, "decreasing target"),
        (p_two, ONE - r / T[1], "gain"),
        (ONE - s * s, EPS, "boost budget"),
        (R[1], V[3], "odd product"),
        (TWO * R[1], T[1], "even product"),
        (rat(2, 3), T[2] * T[3], "product induction"),
        (R[2], T[7], "separated heights"),
        (T[2], R[2], "ratios"),
        (ONE, TWO * g - f + delta, "zero-cell mass"),
        (f, delta, "empty mass"),
    ]:
        not_less(a, b, label)
    need((s - r).lo > 0 and (ONE - s).lo > 0, "strict ratios")
    h0 = (0, 0, 0)
    law = list(all_nonpositive(h0))
    law[0] = law[0] - delta
    law[4] = law[4] + delta
    not_less(law[0] * law[4], law[2] * law[3], "zero-cell association")

    for h in [(-1, 0, 0), (0, -1, 0)]:
        not_less(law[0], all_nonpositive(h)[0], ("first monotone step", h))

    # Exactly one zero. For the other two magnitudes <= 7 evaluate the two
    # monotone envelopes, including all smaller nonpositive magnitudes.
    def envelope(i, j, m, n):
        def at(a):
            h = tuple(0 if k == i else -a if k == j else n for k in range(3))
            return mixed(h)[1]

        return upper(*(at(a) for a in range(m + 1)))

    for i, j in [(0, 1), (1, 0)]:
        for m, n in product(range(1, 8), repeat=2):
            q = envelope(i, j, m, n) + envelope(i, 3 - i - j, n, m)
            not_less(ONE, q, ("one zero", i, j, m, n))


def profile(i, a, b):
    """Data for a side cell. All entries use its weight at height 1 as unit."""

    def hh(v):
        return (v, a, b) if i == 0 else (a, v, b)

    w = U if i == 0 else V

    def weight(v):
        return U[abs(a - v)] * w[abs(b - v)]

    x, y = weight(0) / weight(1), weight(2) / weight(1)
    prev = weight(-1) / weight(1)
    if max(a, b) > 0:
        qneg = ZERO if min(a, b) > 0 else upper(*mixed(hh(-1))[:2])
        neg = (prev * (ONE - qneg), ZERO)
        q = ZERO if min(a, b) > 0 else upper(*mixed(hh(0))[:2])
        # F0 = x exactly for the only status. Using q maximal gives an
        # admissible lower bound in every increasing expression in isolation.
        iso, rest = x * (ONE - q), x * q
        return ((ONE, ZERO), (ONE, ZERO), ZERO, (y, ZERO), (iso, ZERO), (rest, ZERO), neg)

    row = all_nonpositive(hh(0))
    isolated = [x * row[0], x * row[i + 1]]
    if a == b == 0:
        isolated[0] = x * (row[0] - delta)
    attached = [x * sum((row[left + 1] for left in range(3) if left != i), ZERO), x * row[-1]]
    # At (0,0,-1) the CE pair can move to ALL. Drop its mass for
    # lower bounds on both statuses. At (0,-1,0) use the other end.
    if hh(0) in ((0, 0, -1), (0, -1, 0)):
        omitted = 1 if b == -1 else 2
        if omitted == i:
            isolated[1] = ZERO
        else:
            attached[0] = x * sum(
                (row[left + 1] for left in range(3) if left not in (i, omitted)), ZERO
            )
    row_minus = all_nonpositive(hh(-1))
    neg = (prev * row_minus[0], prev * row_minus[i + 1])
    start, end, rate = mixed(hh(1))
    p_lo, p_hi = lower(start, end), upper(start, end)
    pl = (ONE - p_hi, p_lo)
    ph = (ONE - p_lo, p_hi)
    start, end, _ = mixed(hh(2))
    t = (y * (ONE - upper(start, end)), y * lower(start, end))
    return pl, ph, rate, t, tuple(isolated), tuple(attached), neg


XMIN = rat(106, 10)
AOPEN, SOPEN, BOPEN, NCURV = rat(9, 10), rat(83, 100), rat(729, 1000), rat(569, 1000)


def enough(u, w, rhs):
    return rhs.hi <= 0 or (rat(4) * u * w).lo >= (rhs * rhs).hi


def free_tests(data, label):
    _, ph, rate, b, iso, rest, neg = data
    for status, pay in [((0,), paid_closed), ((1,), paid_open), ((0, 1), ZERO)]:

        def add(v):
            return sum((v[k] for k in status), ZERO)

        u = D * add(iso)
        v = D * KFREE * add(rest)
        w = gain * CFREE * add(b)
        n = extra * KFREE * CFREE * add(neg)
        rhs = loss * add(ph) - rate * pay
        # Other side has a positive fixed height. x <= 1 or x >= 1.
        if not enough(u + v, w, rhs):

            def tangent(i):
                t = rat(i, 16)
                return enough(u + v + TWO * n * t, w, rhs + n * t * t)

            need(any(tangent(i) for i in range(1, 17)), ("small free", label, status))
        need(enough(u, w + n, rhs - v), ("large free", label, status))
        # Other side has two nonpositive fixed heights.
        u = D * AOPEN * add(iso)
        w = BOPEN * NCURV * (gain * add(b) + extra * add(neg))
        rhs = loss * add(ph) - SOPEN * rate * pay
        need((u * XMIN).lo >= rhs.hi or enough(u, w, rhs), ("negative", label, status))


def tail_checks():
    M = CUTOFF
    # Fixed positive side. Curvatures for steps at heights 1 and 0.
    not_less(rat(1, 2), f, "curvature floor")
    not_less(rat(M - 1, M) * f, CFREE, "free curvature")
    not_less(ONE - EPS, KFREE, "boost at height one")
    not_less((ONE - RETAIN) * R[1] / T[M] + RETAIN / TWO, ONE, "positive height two")
    not_less(ONE - RETAIN, KFREE * T[M - 1] * T[M] * T[M + 1] / U[3], "height two at minus one")
    # Cross-edge ratios when one magnitude is large.
    not_less(R[1], T[M - 1], "large to small")
    not_less(U[3], T[M - 2] * T[M - 1] * T[M], "large to medium")
    not_less(
        R[1] * R[2] * R[3], T[M - 3] * T[M - 2] * T[M - 1] * T[M] * T[M + 1], "large to medium 2"
    )
    not_less(R[2] * R[3] * R[4], V[7], "three ratios")
    not_less(rat(1, 2), T[7] * T[8], "induction")
    # Fixed nonpositive side with a magnitude at least M.
    for a, b in [
        (ONE - T[M] / r, SOPEN),
        (ONE - rat(AUX / BETA) * T[M - 1] * T[M + 1], SOPEN),
        (ONE - T[M] / R[1], BOPEN),
        (ONE - T[M - 1] * T[M] * T[M + 1] / U[3], BOPEN),
        (ONE - rat((AUX / BETA) ** 3) * T[M - 2] * T[M + 2], BOPEN),
        (ONE - T[M] * s, AOPEN),
        (ONE / (T[M] * s), XMIN),
        (rat(M, M + 1) * lower(R[1] / r, T[1] / s, rat(2, 3)), NCURV),
    ]:
        not_less(a, b, "large negative neighbour")
    # Both sides beyond the cutoff.
    dk = D * KFREE
    not_less(rat(4) * dk * gain * CFREE * CFREE, loss * loss, "two positive sides")
    not_less(
        rat(27) * dk * dk * (gain + extra * KFREE * KFREE) * CFREE * CFREE,
        rat(4) * loss * loss * loss,
        "two positive sides, both large",
    )
    not_less(paid_closed * EPS * SOPEN, loss, "side derivative")
    not_less(D * AOPEN * XMIN / (ONE + EPS), loss, "two negative sides")
    not_less(D * AOPEN * XMIN * KFREE, loss, "mixed, large ratio")
    not_less(
        rat(4) * D * AOPEN * KFREE * gain * BOPEN * NCURV * CFREE,
        loss * loss,
        "mixed, small ratio",
    )


def records(i):
    out = []
    rng = range(1 - CUTOFF, CUTOFF)
    for a, b in product(rng, repeat=2):
        if i == 0 and a > b:
            continue
        data = profile(i, a, b)
        free_tests(data, (i, a, b))
        pl, ph, rate, twos, iso, rest, neg = data

        # Lower endpoints in helpful terms and upper endpoints in the
        # adverse term. Each number in L has denominator GRID.
        def L(xs):
            return tuple(max(0, v.lo) for v in xs)

        out.append(
            (
                L(pl),
                tuple(z.hi for z in ph),
                max(0, rate.lo),
                L(twos),
                L(iso),
                L(rest),
                L(neg),
                (i, a, b),
            )
        )
    return out


def cuts(n, m):
    choices = []
    # Enumerate nested increasing Boolean tables L <= H in the two statuses.
    cells = tuple(product(range(n), range(m)))
    ups = [
        t
        for t in product((0, 1), repeat=n * m)
        if all(
            t[a] <= t[b]
            for a, (i, j) in enumerate(cells)
            for b, (k, col) in enumerate(cells)
            if i <= k and j <= col
        )
    ]
    edges = [
        (i * m + j, k * m + col, c)
        for (i, j) in cells
        for (k, col) in cells
        for c in [j if i != k else m + i]
        if (k - i, col - j) in ((1, 0), (0, 1))
    ]
    for lo, hi in product(ups, repeat=2):
        if lo == hi or any(x > y for x, y in zip(lo, hi)):
            continue
        required = tuple(i for i in range(n * m) if hi[i] > lo[i])
        closed = tuple(c for a, b, c in edges if lo[b] > lo[a])
        opened = tuple(c for a, b, c in edges if hi[b] > hi[a])
        choices.append((required, closed, opened))
    return choices


def finite_checks():
    A, B = records(0), records(1)
    cuts_by_size = {(n, m): cuts(n, m) for n, m in product([1, 2], repeat=2)}
    d, z, t = D.lo, gain.lo, loss.hi
    b0, b1 = paid_closed.lo, paid_open.lo
    count = 0
    for pl, ph, rate, twos, iso, rest, neg, ha in A:
        n = 1 + (ph[1] > 0)
        # One factor of GRID from the coefficient, two from the two profiles.
        row = tuple(
            (d * iso[i], d * rest[i], z * twos[i], t * ph[i], extra.lo * neg[i]) for i in range(n)
        )
        for ql, qh, speed, more, alone, touch, below, hb in B:
            m = 1 + (qh[1] > 0)
            total = (alone[0] + touch[0], alone[1] + touch[1])
            values = [
                ii * total[j] + rr * alone[j] + zz * more[j] - tt * qh[j] + ee * below[j]
                for ii, rr, zz, tt, ee in row
                for j in range(m)
            ]
            count += 1
            if min(values) >= 0:
                continue
            slopes = [rate * ql[j] for j in range(m)] + [speed * pl[i] for i in range(n)]
            for required, closed, opened in cuts_by_size[n, m]:
                v = sum(values[i] for i in required)
                if v < 0:
                    v += b0 * sum(slopes[i] for i in closed) + b1 * sum(slopes[i] for i in opened)
                    need(v >= 0, ("pivotal table", ha, hb, required, closed, opened))
    return count


def lower_temperature():
    first_checks()
    tail_checks()
    print("Side-cell pairs verified:", finite_checks())
    return 1 / BETA


# Part II. Diagonal strip and spectral certificates.
Q = 8
UNIT = F(1000001, 1000000)


def require(cond, msg="certificate inequality failed"):
    if not cond:
        raise ArithmeticError(msg)


def fac(n):
    return math.factorial(n)


def up(x):
    return F(int(x * 2**60) + 1, 2**60)


def root(x):
    require(x >= 0, "negative radicand")
    return F(math.isqrt(int(x * 2**120)) + 1, 2**60)


def compute_constants(d_edges, tilt):
    def log_bounds(r):
        x = r - 1
        require(0 < x < 1, "log series domain")
        lo = hi = F(0)
        for k in range(1, 22):
            term = (-1) ** (k - 1) * x**k / k
            if k % 2:
                hi = lo + term
            else:
                lo = hi + term
        return lo, hi

    def atan_bounds(x, terms):
        lo = hi = F(0)
        for k in range(terms):
            term = (-1) ** k * x ** (2 * k + 1) / (2 * k + 1)
            if k % 2 == 0:
                hi = lo + term
            else:
                lo = hi + term
        return lo, hi

    _, a1_hi = atan_bounds(F(1, 5), 14)
    a2_lo, _ = atan_bounds(F(1, 239), 6)
    pi_hi = 4 * (4 * a1_hi - a2_lo)
    log_lo, _ = log_bounds(tilt)
    require(log_lo > 0 and pi_hi > 0, "positive log/pi")

    x_e = d_edges * log_lo**2 / pi_hi
    require(0 < x_e < 1, "x_e out of (0,1)")
    e_lo = sum(x_e**k / fac(k) for k in range(15))
    e_bound = F(int(e_lo * 10**15), 10**15)
    require(0 < e_bound < e_lo, "E enclosure")

    return e_bound


# ---- Untrusted single-site power sweeps ----
_a = 2 * np.pi * np.outer(np.arange(8), np.arange(8)) / 8
_k = [0, 4, 1, 2, 3]
_f = np.concatenate(
    (np.cos(_a[_k]), -np.sin(_a[1:4]))
)  # rows: Re f0, Re f4, Re f1..f3, Im f1..f3
_f = np.where(np.abs(_f) < 1e-12, 0, _f)
_g = (_f * np.array([1, 1] + [2] * 6)[:, None]).T / 8
FW = {np.dtype(t): _f.astype(t) for t in (np.float32, np.float64)}
BW = {np.dtype(t): _g.astype(t) for t in (np.float32, np.float64)}


def rf(a):
    return (FW[a.dtype] @ a.reshape(8, -1)).reshape(a.shape)  # real transform over Z_8


def irf(a):
    return (BW[a.dtype] @ a.reshape(8, -1)).reshape(a.shape)


def cj(a):
    a = a.copy()
    a[5:] *= -1
    return a


def mul(a, b):  # product of two transforms: 2 + 3*3 real products
    out = np.empty((8, a.shape[1], b.shape[2]), a.dtype)
    np.matmul(a[:2], b[:2], out=out[:2])
    p, q = a[2:5] @ b[2:5], a[5:] @ b[5:]
    r = (a[2:5] + a[5:]) @ (b[2:5] + b[5:])
    out[2:5] = p - q
    out[5:] = r - p - q
    return out


def Tr(a):
    return a.transpose(0, 2, 1)


def rev(v):
    return [Tr(g) for g in v[::-1]]


def cast(v, t):
    return [g.astype(t) for g in v]


def ov(a, b):
    x = np.ones((1, 1))
    for g, h in zip(a, b):
        x = (Tr(g) @ x @ h).sum(0)
    return float(x[0, 0])


def lqr(a):
    s = a.shape
    m = a.reshape(s[0] * s[1], s[2])
    if m.shape[0] > m.shape[1] > 8:
        try:
            b = m.astype(np.float64)
            g = b.T @ b
            d = 1 / np.sqrt(np.diag(g) + 1e-300)
            g = g * d * d[:, None]
            z = np.linalg.inv(np.linalg.cholesky(g)).T
            t = np.abs(z).max()
            z *= d[:, None]
            if t < 30:
                return (m @ z.astype(a.dtype)).reshape(s)
            if t < 3e5:
                return (b @ z).astype(a.dtype).reshape(s)
        except np.linalg.LinAlgError:
            pass
    q, _ = np.linalg.qr(m)
    return q.reshape(s[0], s[1], -1)


def sweep(v, w, y=None, srcs=(), back=False):
    """one single-site update of y ~ T_w v + sum c*s over (s, c) in srcs, left to right (and back); returns rev(y)/|y|, |y|"""
    K = len(v)
    dt = v[K // 2].dtype
    w = w.astype(dt)
    W = w[:, None, None]
    y = rev(v) if y is None else y
    n = len(srcs)
    tg = [rev(s) for s, _ in srcs]
    R = [None] * (K + 1)
    R[K] = W * np.ones((Q, 1, 1), dt)
    right_source = [[None] * (K + 1) for _ in srcs]
    for k in range(n):
        right_source[k][K] = np.ones((1, 1), dt)

    def rstep(j):
        return W * irf(mul(rf(v[j]), rf(W * irf(mul(rf(R[j + 1]), rf(Tr(y[j])))))))

    def ostep(j):
        for k in range(n):
            right_source[k][j] = ((tg[k][j] @ right_source[k][j + 1]) @ Tr(y[j])).sum(0)

    for j in range(K - 1, 0, -1):
        R[j] = rstep(j)
        ostep(j)
    L = [None] * (K + 1)
    L[0] = W * np.ones((Q, 1, 1), dt)
    r = [[None] * (K + 1) for _ in srcs]
    for k in range(n):
        r[k][0] = np.array([[srcs[k][1]]], dt)

    def center(j):
        F = rf(W * irf(mul(rf(L[j]), cj(rf(v[j])))))
        p = irf(mul(F, cj(rf(R[j + 1]))))
        b = [r[k][j] @ tg[k][j] for k in range(n)]
        for k in range(n):
            p = p + b[k] @ right_source[k][j + 1]
        return F, p, b

    for j in range(K - 1):
        F, p, b = center(j)
        y[j] = lqr(p)
        yt = Tr(y[j])
        L[j + 1] = W * irf(mul(cj(rf(yt)), F))
        for k in range(n):
            r[k][j + 1] = (yt @ b[k]).sum(0)
        if not back:
            R[j + 1] = None
            L[j] = None
    F, p, b = center(K - 1)
    j = K - 1
    if back:
        for j in range(K - 1, 0, -1):
            if j < K - 1:
                F, p, b = center(j)
            y[j] = Tr(lqr(Tr(p)))
            R[j] = rstep(j)
            ostep(j)
        F, p, b = center(0)
        j = 0
    sc = float(np.linalg.norm(p.astype(np.float64)))
    y[j] = p / dt.type(sc)
    return rev(y), sc


def nodes(n, th):  # shifts of a Chebyshev cycle on [-th, th], the largest first
    return sorted(
        (th * np.cos(np.pi * (2 * i + 1) / (2 * n)) for i in range(n)), key=lambda x: -abs(x)
    )


# ---- Certified circulant Gram enclosure ----
# certified Loewner enclosure of || T_w v + sum_k c_k u_k ||^2 using the block-circulant reduction
UU = 1.02 * 2.0**-53
_q = np.arange(Q)
_SUM = (_q[:, None] - _q[None, :]) % Q  # [l, s] = l - s


def cnt(m, nb):
    c = -(-m // nb)
    return -(-m // c) + c - 1  # roundings per path of mm with inner dimension m


def mm(a, b, nb):  # a @ b, the inner sum split into parts of length at most nb
    m = a.shape[-1]
    c = -(-m // nb)
    if c == 1:
        return a @ b
    e = [m * i // c for i in range(c + 1)]
    out = a[..., : e[1]] @ b[..., : e[1], :]
    for i in range(1, c):
        out += a[..., e[i] : e[i + 1]] @ b[..., e[i] : e[i + 1], :]
    return out


def conv(a, b, nb):  # c[l] = sum_s a[l-s] @ b[s]
    p, m, e = a.shape[1], a.shape[2], b.shape[2]
    x = mm(a.reshape(Q * p, m), b.transpose(1, 0, 2).reshape(m, Q * e), nb).reshape(Q, p, Q, e)
    out = np.zeros((Q, p, e))
    for s in range(Q):
        out += x[_SUM[:, s], :, s]
    return out


def conv_split(
    a, b
):  # the same through x^8-1 = (x-1)(x+1)(x^2+1)(x^4+1): 22 block products instead of 64
    p, m, e = a.shape[1], a.shape[2], b.shape[2]
    a4, b4, a3, b3 = a[:4] - a[4:], b[:4] - b[4:], a[:4] + a[4:], b[:4] + b[4:]
    a2, b2, a1, b1 = a3[:2] - a3[2:], b3[:2] - b3[2:], a3[:2] + a3[2:], b3[:2] + b3[2:]
    c0 = ((a1[0] + a1[1]) @ (b1[0] + b1[1])) * 0.125
    c1 = ((a1[0] - a1[1]) @ (b1[0] - b1[1])) * 0.125
    A = np.empty((2, p, 2, m))
    A[0, :, 0] = a2[0]
    A[1, :, 1] = a2[0]
    A[1, :, 0] = a2[1]
    A[0, :, 1] = -a2[1]
    c2 = (A.reshape(2 * p, 2 * m) @ b2.reshape(2 * m, e)).reshape(2, p, e) * 0.25
    A = np.empty((4, p, 4, m))
    for i in range(4):
        for j in range(4):
            A[i, :, j] = a4[i - j] if i >= j else -a4[i - j + 4]
    c4 = (A.reshape(4 * p, 4 * m) @ b4.reshape(4 * m, e)).reshape(4, p, e) * 0.5
    s0, s1 = c0 + c1, c0 - c1
    lo = np.stack((s0 + c2[0], s1 + c2[1], s0 - c2[0], s1 - c2[1]))
    return np.concatenate((lo + c4, lo - c4))


def check_cores(tr, k):
    require(len(tr) == k, "train length")
    prev = 1
    for g in tr:
        require(
            isinstance(g, np.ndarray) and g.ndim == 3 and g.dtype in (np.float32, np.float64),
            "core type",
        )
        require(g.shape[0] == Q and g.shape[1] == prev and 0 < g.shape[2] <= 2400, "core shape")
        require(np.isfinite(g).all() and np.abs(g).max() < 1e15, "core entries")
        prev = g.shape[2]
    require(prev == 1, "last bond")


def check_weights(w):
    require(
        isinstance(w, np.ndarray) and w.shape == (Q,) and w.dtype == np.float64,
        "weight shape/dtype",
    )
    require(np.isfinite(w).all() and (w > 1e-3).all() and (w < 1.0).all(), "weight range")


def gram_circ(v_tr, w, extras=(), side=1, fast=False, nb=112, matrix=False):
    """Enclose the Gram matrix of T_w v_tr and scaled extra trains.

    The stored leading block is block circulant. Mixed blocks need two
    cyclic convolutions per site. The initial weights bound each exact
    weight with relative allowance 2^-51. See README Sections 14.3-5.
    By default bound the squared norm of the sum of all the vectors.
    """
    require(side in (-1, 1), "side")
    check_weights(w)
    n = len(extras)
    K_ = len(v_tr)
    for tr in [v_tr] + [u for u, _ in extras]:
        check_cores(tr, K_)
    require(
        all(math.isfinite(float(c)) and abs(float(c)) < 1e15 for _, c in extras), "coefficients"
    )
    W3 = w[:, None, None]
    cv = conv_split if fast else (lambda a, b: conv(a, b, nb))
    wm = float(w.max())
    ct = (lambda m: 4 * m) if fast else (lambda m: cnt(m, nb))
    kap = np.array(
        [
            [
                [
                    np.sum(w[(e + _q) % Q] * w[(e + _q + d) % Q] * w[_q] * w[(_q - m) % Q])
                    for m in range(Q)
                ]
                for d in range(Q)
            ]
            for e in range(Q)
        ]
    )
    kz = np.zeros((Q, Q, Q))  # [b, m, a] -> kap[e, d, m], b = e+m, a = e+d
    wt3 = np.zeros((Q, Q, Q, Q))  # [s, b, t, a] -> w[b+t], a = s-b-t
    for e in range(Q):
        for d in range(Q):
            for m in range(Q):
                kz[(e + m) % Q, m, (e + d) % Q] = kap[e, d, m]
    for b in range(Q):
        for t in range(Q):
            for a in range(Q):
                wt3[(a + b + t) % Q, b, t, a] = w[(b + t) % Q]
    wbt = w[(_q[:, None] + _q[None, :]) % Q]  # [b, t] = w[b+t]
    pick = (_q[:, None] + _q[None, :]) % Q
    C = np.array([float(np.sum(w * np.roll(w, -d))) for d in range(Q)])[:, None, None]
    r0 = np.full(1, 32 * UU * float(C.sum()))  # error row sums of the leading block
    Y0 = [np.full((Q, 1, 1), float(c)) for _, c in extras]
    M = [[np.full((1, 1), float(a) * float(b)) for _, b in extras] for _, a in extras]
    ag = None
    an = [None] * n
    di = 1

    def left_maj(k):  # sum_j w_j 1^T |Y0k[j]| majorant
        if ag is None:
            return (Q if fast else 1) * (W3 * np.abs(Y0[k])).sum((0, 1))
        if fast:
            return (
                Q * wm * wm * (ag.sum((0, 1)) @ an[k].sum(0))
            )  # the split products are bounded shift by shift, hence Q
        a1 = ag.sum(1)
        return np.einsum("ti,tie->e", (wbt * w[None, :]).T @ a1, an[k])

    for s in range(K_):
        us = [np.asarray(u[s], np.float64) for u, _ in extras]
        ab = [np.abs(u) for u in us]
        rows = np.zeros((Q, C.shape[1]))
        pads = [np.zeros(u.shape[2]) for u in us]
        nk = []
        # Complete each mixed block and form both its row and column allowances.
        for k in range(n):
            u1 = ab[k].sum(2)
            c = (ct(di) + ct(us[k].shape[1]) + 64) * UU
            if fast:
                R = (
                    wm * np.abs(Y0[k]).sum((0, 1))
                    if ag is None
                    else wm * wm * (ag.sum(0) @ (an[k].sum(0) @ u1.sum(0)))
                )[None] * (u1.sum() if ag is None else 1.0)
            elif ag is None:
                R = np.stack(
                    [
                        sum(w[j] * (np.abs(Y0[k][j]) @ u1[(t - j) % Q]) for j in range(Q))
                        for t in range(Q)
                    ]
                )
            else:
                V = (an[k] @ u1.T) * W3  # [t, i, a]
                B = (
                    ag.reshape(-1, ag.shape[2]) @ V.transpose(1, 0, 2).reshape(ag.shape[2], Q * Q)
                ).reshape(Q, -1, Q, Q)
                R = wt3.reshape(Q, -1) @ B.transpose(0, 2, 3, 1).reshape(Q**3, -1)
            rows += c * R
            pads[k] += c * (left_maj(k) @ ab[k].sum(0))
            nk.append(Tr(cv(Tr(us[k]), Tr(Y0[k] * W3))))
        for k in range(n):
            for left in range(k, n):
                am = np.abs(M[k][left])
                c = (us[k].shape[1] + us[left].shape[1] + 24) * UU
                pads[k] += c * np.einsum("zie,zi->e", ab[k], ab[left].sum(2) @ am.T)
                if left > k:
                    pads[left] += c * np.einsum("zie,zi->e", ab[left], ab[k].sum(2) @ am)
                M[k][left] = (Tr(us[k]) @ M[k][left] @ us[left]).sum(0)
            M[k][k] = (M[k][k] + M[k][k].T) * 0.5
        # A common diagonal on every leading residue preserves the cyclic form.
        p0 = (r0 + rows.max(0)) * (1 + 1e-9) + 1e-135
        require(np.isfinite(p0).all() and p0.min() >= 0, "row sums")
        C[0].flat[:: C.shape[1] + 1] += side * p0
        for k in range(n):
            require(np.isfinite(pads[k]).all() and pads[k].min() >= 0, "row sums")
            M[k][k].flat[:: M[k][k].shape[0] + 1] += side * (pads[k] * (1 + 1e-9) + 1e-135)
            require(
                np.isfinite(nk[k]).all()
                and all(np.isfinite(M[k][left]).all() for left in range(k, n)),
                "extras range",
            )
        require(np.isfinite(C).all() and np.abs(C).max() < 1e100, "C range")
        require(
            all(
                np.abs(nk[k]).max() < 1e100
                and all(np.abs(M[k][left]).max() < 1e100 for left in range(k, n))
                for k in range(n)
            ),
            "extras size",
        )
        g = np.asarray(v_tr[K_ - 1 - s], np.float64)
        ro, ri = g.shape[1], g.shape[2]
        ag = np.abs(g)
        # Leading recurrence (24) and its absolute row majorant.
        G = mm(g.reshape(Q * ro, ri), C.transpose(1, 0, 2).reshape(ri, Q * ri), nb).reshape(
            Q, ro, Q, ri
        )
        X = (np.abs(C) @ ag.sum(1).T).transpose(1, 0, 2).reshape(ri, Q * Q)  # [i, (m, a)]
        Z = (
            (ag.reshape(Q * ro, ri) @ X)
            .reshape(Q, ro, Q, Q)
            .transpose(1, 0, 2, 3)
            .reshape(ro, -1)
        )
        r0 = (2 * cnt(ri, nb) + 64) * UU * (Z @ kz.reshape(-1))
        Cn = np.zeros((Q, ro, ro))
        gt = Tr(g)
        for e in range(Q):
            Se = (kap[e, :5] @ G[pick[e], :, _q].reshape(Q, -1)).reshape(5, ro, ri)
            Cn[:5] += mm(Se, gt[pick[e, :5]], nb)
        Cn[0] = (Cn[0] + Cn[0].T) * 0.5
        Cn[4] = (Cn[4] + Cn[4].T) * 0.5
        for d in (1, 2, 3):
            Cn[8 - d] = Cn[d].T
        for k in range(n):
            an[k] = np.abs(nk[k])
            Y0[k] = cv(g, nk[k] * W3)
        C = Cn
        di = ri
    # Keep a Gram bound for arbitrary terminal combinations.
    G = [[F(0) for _ in range(n + 1)] for _ in range(n + 1)]

    def pad(value):
        return F(float(value)) * F(1000001, 1000000) + F(1, 10**130)

    G[0][0] = sum((F(float(v)) for v in C.flat), F(0)) + side * pad(r0[0])
    for k in range(n):
        for other in range(k, n):
            G[k + 1][other + 1] = G[other + 1][k + 1] = F(float(M[k][other][0, 0]))
        G[0][k + 1] = G[k + 1][0] = sum(
            F(float(y)) * F(float(wq)) for y, wq in zip(Y0[k][:, 0, 0], w)
        )
        p = pad((ct(di) + 64) * UU * float(left_maj(k)[0]))
        G[0][0] += side * p
        G[k + 1][k + 1] += side * p
    if matrix:
        return G
    return sum(map(sum, G))


def temperature_upper():
    require(np.finfo(np.float64).eps == 2.0**-52, "binary64 eps required")
    require(Q == 8, "Q=8 required")
    K, beta, tilt, c_scale = 192, F("1.0946"), F(101, 100), F(697, 1000)
    # untrusted search parameters: rank of the trial vector for lambda_0, sweep schedule, source strength, Chebyshev interval
    w_low = 96
    ranks = (
        (48, (-2, 16, -2)),
        (80, (-2, 15, -2, 11, -2)),
        (112, (-1, 7, -2)),
        (176, (-1, 4, -2)),
        (240, (-4,)),
    )
    alpha, theta, n_sl = 0.000114, 0.985, 64
    t_start = time.time()

    def log(*a):
        print("[%5.1f s]" % (time.time() - t_start), *a, file=sys.stderr, flush=True)

    d_edges = 2 * K + 1
    e_bound = compute_constants(d_edges, tilt)

    i_og, j_og = np.ogrid[:Q, :Q]
    circ = (j_og - i_og) % Q
    plus = (i_og + j_og) % Q
    minus = (i_og - j_og) % Q
    ridx = (j_og - i_og) % Q

    def coefficients(z):
        require(z > 0, "tilt positive")
        lo = [F(0)] * Q
        hi = [F(0)] * Q
        for n in range(-30, 31):
            a = abs(n)
            s_val = sum((beta / 2) ** (a + 2 * j) / (fac(j) * fac(a + j)) for j in range(24))
            rem = 2 * (beta / 2) ** (a + 48) / (fac(24) * fac(a + 24))
            t_pow = z**n
            lo[n % Q] += s_val * t_pow
            hi[n % Q] += (s_val + rem) * t_pow
        tail = 8 * (beta * max(z, 1 / z) / 2) ** 31 / fac(31)
        out = np.empty(Q, dtype=np.float64)
        for d in range(Q):
            l_val = c_scale * lo[d]
            u_val = c_scale * (hi[d] + tail)
            val = float((l_val + u_val) / 2)
            require(math.isfinite(val) and 1e-3 < val < 1.0, "weight range")
            v_f = F(val)
            require(
                v_f * (1 - F(1, 2**51)) <= l_val and u_val <= v_f * (1 + F(1, 2**51)),
                "weight rational enclosure",
            )
            out[d] = val
        return out

    def balance(
        v, dt=np.float64
    ):  # diagonal rescaling of the bonds; the represented vector stays a free trial choice
        x = np.ones((1, 1))
        s0 = np.ones(1)
        out = []
        for g in v:
            g = np.asarray(g, np.float64)
            x = (Tr(g) @ (x @ g)).sum(0)
            s1 = np.maximum(np.diag(x), 1e-30) ** 0.25
            out.append((g * s0[None, :, None] / s1[None, None, :]).astype(dt))
            s0 = s1
        out[-1] = (out[-1] * s0[0]).astype(dt)
        return out

    w0 = coefficients(F(1))
    wt = coefficients(tilt)

    def check_train(tr, max_entry=1e15, nonneg=False, max_bond=2048):
        require(len(tr) == K, "train length")
        prev = 1
        for g in tr:
            require(
                isinstance(g, np.ndarray) and g.ndim == 3 and g.dtype == np.float64,
                "core type/ndim",
            )
            require(
                g.shape[0] == Q and g.shape[1] == prev and 0 < g.shape[2] <= max_bond,
                "core bond shape",
            )
            require(np.isfinite(g).all(), "non-finite core")
            if nonneg:
                require(g.min() >= 0.0 and g.max() < max_entry, "nonneg core range")
            else:
                require(np.abs(g).max() < max_entry, "core entry range")
            prev = g.shape[2]
        require(prev == 1, "trailing bond != 1")

    def product(x):
        arr = np.asarray(x, dtype=np.float64)
        require(arr.shape == (Q,) and np.isfinite(arr).all(), "product vector")
        return [arr[:, None, None].copy() for _ in range(K)]

    def reverse(v):
        return [g.transpose(0, 2, 1) for g in v[::-1]]

    def plain(v):
        yield np.ones((1, 1, 1), dtype=np.float64)
        for g in v:
            yield np.asarray(g, np.float64)
        yield np.ones((1, 1, 1), dtype=np.float64)

    def combined_plain(a, b, coeff):  # the train a + coeff*b, one core at a time
        for i, (x, y) in enumerate(zip(a, b, strict=True)):
            if i == 0:
                yield np.concatenate((x, coeff * y), axis=2)
            elif i == K + 1:
                yield np.concatenate((x, y), axis=1)
            else:
                z = np.zeros(
                    (x.shape[0], x.shape[1] + y.shape[1], x.shape[2] + y.shape[2]),
                    dtype=np.float64,
                )
                z[:, : x.shape[1], : x.shape[2]] = x
                z[:, x.shape[1] :, x.shape[2] :] = y
                yield z

    def image(v, w):
        out = []
        for g in v:
            r, c = g.shape[1], g.shape[2]
            t = np.empty((Q, Q, r, Q, c), dtype=np.float64)
            for z in range(Q):
                t[z] = (w[plus[z]] * w)[None, None, :, None] * g[minus[:, plus[z]]].transpose(
                    0, 2, 1, 3
                )
            out.append(t.reshape(Q, Q * r, Q * c))
        out[0] = (w @ out[0].reshape(Q, Q, -1))[:, None, :]
        out[-1] = out[-1].reshape(Q, -1, Q).sum(2)[:, :, None]
        return reverse(out)

    def gram_plain(cores, side=1):
        require(side in (-1, 1), "gram_plain args")
        count = 0
        x = np.ones((1, 1), dtype=np.float64)
        for idx, c in enumerate(cores):
            count += 1
            require(
                isinstance(c, np.ndarray)
                and c.ndim == 3
                and c.dtype == np.float64
                and np.isfinite(c).all(),
                "gram_plain core",
            )
            q_dim, m, n = c.shape
            require(q_dim == (1 if idx in (0, K + 1) else Q), "gram_plain physical dim")
            require(0 < m <= 2400 and 0 < n <= 2400 and x.shape == (m, m), "gram_plain shape")
            require(np.abs(c).max() < 1e15 and np.abs(x).max() < 1e100, "gram_plain range")
            v = np.abs(c)
            r = (v.transpose(0, 2, 1) @ (np.abs(x) @ v.sum(2)[..., None])).sum(0)[:, 0]
            require(np.isfinite(r).all() and (r >= 0.0).all(), "gram_plain row sum")
            x = (c.transpose(0, 2, 1) @ x @ c).sum(0)
            x = (x + x.T) * 0.5
            x.flat[:: n + 1] += side * ((m + 32) * 2.0**-51 * r + 1e-135)
            require(np.isfinite(x).all() and np.abs(x).max() < 1e100, "gram_plain x range")
        require(
            count == K + 2 and x.shape == (1, 1) and np.isfinite(x.item()), "gram_plain terminal"
        )
        val = F(float(x.item()))
        if side == 1:
            require(val >= 0, "gram_plain negative upper")
        return val

    def norm(v):
        check_train(v)
        return root(gram_plain(plain(v), side=1))

    def lower_dot(a, b):
        check_train(a)
        check_train(b)
        p_lo = gram_plain(combined_plain(plain(a), plain(b), 1.0), side=-1)

        m_hi = gram_plain(combined_plain(plain(a), plain(b), -1.0), side=1)
        return (p_lo - m_hi) / 4

    def from_left_blas(a, left, w):
        h, j = left.shape[1], a.shape[2]
        m = (left[:, None] @ a[None, :]).reshape(Q, Q, h, j)
        n = m[np.arange(Q)[None, :], ridx].sum(1)
        return (w[plus] * w[None, :])[:, :, None, None] * n[plus]

    def pos_ip_t(xs, ys, w, sign):
        """Positive enclosure of <xs, T_w ys> with directed per-site padding and exact Fraction sum."""
        require(sign in (-1, 1), "pos_ip_t sign")
        check_train(xs, max_entry=1e10, nonneg=True, max_bond=64)
        check_train(ys, max_entry=1e10, nonneg=True, max_bond=64)
        check_weights(w)
        rev_xs = reverse(xs)
        left = w[:, None, None].copy()
        for jj in range(K):
            a = from_left_blas(ys[jj], left, w)
            left = np.maximum(
                0.0,
                (rev_xs[jj].transpose(0, 2, 1)[:, None] @ a).sum(0) * (1.0 + sign * 1e-11)
                + sign * 1e-150,
            )
            require(
                np.isfinite(left).all() and left.min() >= 0.0 and left.max() < 1e100,
                "pos_ip_t range",
            )
            require(max(left.shape) <= 64, "pos_ip_t dim")
        require(left.shape == (Q, 1, 1), "pos_ip_t terminal shape")
        return sum(F(float(x)) for x in left.ravel())

    def pos_ip_tt(xs, ys, w, sign):
        """Positive enclosure of <T_w xs, T_w ys> via Kraus-factorized 512x512 steps."""
        require(sign in (-1, 1), "pos_ip_tt sign")
        check_train(xs, max_entry=1e10, nonneg=True, max_bond=64)
        check_train(ys, max_entry=1e10, nonneg=True, max_bond=64)
        check_weights(w)
        x_mat = np.ones((Q, Q), dtype=np.float64)
        for s in range(K):
            ga = xs[K - 1 - s]
            gu = ys[K - 1 - s]
            ra_in, ra_out = ga.shape[2], ga.shape[1]
            ru_in, ru_out = gu.shape[2], gu.shape[1]
            require(
                x_mat.shape == (Q * ra_in, Q * ru_in) and max(x_mat.shape) <= 512,
                "pos_ip_tt X shape",
            )
            x4 = x_mat.reshape(Q, ra_in, Q, ru_in)
            xw = x4 * w[:, None, None, None] * w[None, None, :, None]
            m4 = np.zeros_like(x4)
            for z in range(Q):
                m4 += np.roll(xw, (z, z), axis=(0, 2))
            m4 *= w[:, None, None, None] * w[None, None, :, None]
            m_mat = np.maximum(
                0.0, m4.reshape(Q * ra_in, Q * ru_in) * (1.0 + sign * 1e-11) + sign * 1e-150
            )
            require(
                np.isfinite(m_mat).all() and m_mat.min() >= 0.0 and m_mat.max() < 1e100,
                "pos_ip_tt M range",
            )
            ba = ga[circ].transpose(0, 3, 1, 2).reshape(Q * ra_in, Q * ra_out)
            bu = gu[circ].transpose(0, 3, 1, 2).reshape(Q * ru_in, Q * ru_out)
            x_mat = np.maximum(0.0, (ba.T @ m_mat @ bu) * (1.0 + sign * 1e-11) + sign * 1e-150)
            require(
                np.isfinite(x_mat).all()
                and x_mat.min() >= 0.0
                and x_mat.max() < 1e100
                and max(x_mat.shape) <= 512,
                "pos_ip_tt X range",
            )
        require(x_mat.shape == (Q, Q), "pos_ip_tt terminal shape")
        tot = F(0)
        w_f = [F(float(x)) for x in w]
        for i in range(Q):
            for j in range(Q):
                tot += w_f[i] * F(float(x_mat[i, j])) * w_f[j]
        if sign == 1:
            return tot * (1 + F(1, 10**13))
        return max(F(0), tot * (1 - F(1, 10**13)))

    def scale_pos(cores):
        check_train(cores, max_entry=1e10, nonneg=True, max_bond=64)
        _, n_est = compress(cores, max(g.shape[2] for g in cores))
        require(math.isfinite(n_est) and n_est > 0.0, "n_est range")
        s_core = float(n_est ** (1.0 / K)) * (1.0 + 1e-7 / K + 1e-10)
        require(math.isfinite(s_core) and 0.05 < s_core < 10.0, "s_core range")
        scaled = [g / s_core for g in cores]
        check_train(scaled, max_entry=1e10, nonneg=True, max_bond=64)
        for g in scaled:
            nz = g[g > 0.0]
            require(nz.size > 0 and float(nz.min()) > 1e-200, "scale_pos underflow guard")
        return scaled, F(s_core) ** K

    def compress(v, rank):
        left = []
        carry = np.ones((1, 1), dtype=np.float64)
        for g in v:
            a = carry @ g
            x, carry = np.linalg.qr(a.reshape(-1, a.shape[2]))
            left.append(x.reshape(Q, -1, x.shape[1]))
        right = []
        for g in left[:0:-1]:
            a = (g @ carry).transpose(1, 0, 2).reshape(g.shape[1], -1)
            u, s, vt = np.linalg.svd(a, full_matrices=False)
            carry = u[:, :rank] * s[:rank]
            right.append(vt[:rank].reshape(-1, Q, a.shape[1] // Q).transpose(1, 0, 2).copy())
        top = left[0] @ carry
        sc = float(np.linalg.norm(top))
        return [top / sc] + right[::-1], sc

    rng = np.random.default_rng(7)
    f32, f64 = np.float32, np.float64

    def rank_profile(rank, j, K):
        if rank <= 96:
            return rank
        return min(rank, max(32, 16 * round(rank * (math.sin(math.pi * j / K) ** 0.25) / 16)))

    def padded(
        v, rank, dt, eps
    ):  # v with bonds enlarged to at most rank, small noise in the new entries
        d = (
            [1]
            + [
                max(g.shape[2], min(rank_profile(rank, i + 1, K), Q ** min(i + 1, K - 1 - i, 5)))
                for i, g in enumerate(v[:-1])
            ]
            + [1]
        )
        out = []
        for i, g in enumerate(v):
            a = np.zeros((Q, d[i], d[i + 1]), dt)
            if a.shape != g.shape:
                a += (eps * rng.standard_normal(a.shape) / math.sqrt(Q * d[i])).astype(dt)
                a[:, : g.shape[1], : g.shape[2]] = 0
            a[:, : g.shape[1], : g.shape[2]] += g
            out.append(a)
        return out

    def grow(v, w, rank, dt=np.float32, **kw):  # one sweep with a randomly enlarged output space
        y = padded(rev(v), rank, dt, 1e-3)
        return cast(sweep(cast(v, dt), w, y=y, **kw)[0], f32)

    def relax(v, w, cycles, src=None, al=0.0):
        """Chebyshev cycles (n > 0) and plain steps (n < 0) for (sigma - T_w) v = al*src, |v| = 1; untrusted"""
        sig = None
        s0 = () if src is None else ((src, al),)
        for n in cycles:
            for x in nodes(n, theta) if n > 0 and sig else [0.0] * abs(n):
                v, s = sweep(v, w, srcs=s0 + (((v, -x * sig),) if x else ()))
                sig = s + (x * sig if x else 0.0)
        return v, sig

    delta = product(np.eye(Q)[0])
    free = product(np.full(Q, 0.5))

    def half_corr(w):
        return np.array([w @ np.roll(w, -j) for j in range(Q)], dtype=np.float64) * 0.5

    def first(w):  # T_w applied to the product vector 1/2
        u = product(half_corr(w))
        u[0] = u[0] * float(w.sum())
        return u

    # 1. positive short products: first cap on lambda_0
    a2 = image(image(delta, w0), w0)
    u3 = image(image(first(w0), w0), w0)
    c6_lo = pos_ip_t(a2, u3, w0, -1)
    c7_hi = pos_ip_tt(a2, u3, w0, 1)
    c7_lo = pos_ip_tt(a2, u3, w0, -1)
    require(c6_lo > 0 and c7_lo > 0 and c7_hi > 0, "C6/C7 positivity")
    cap_cur = up(c7_hi / c6_lo)
    log("cap %.5f E %.6f" % (float(cap_cur), float(e_bound)))
    del a2, u3
    gc.collect()

    # 2. lower bound on lambda_0
    v = compress(image(first(wt), wt), 8)[0]
    v = grow(v, wt, 36, f64)
    v, lt = relax(v, wt, (-4, 14, -2, 16, -2, 16, -3))
    z, _ = relax(v, w0, (-3, 14, -2, 12, -2))
    z, _ = relax(grow(z, w0, w_low), w0, (-1, 12, -3))
    z = balance(cast(z, f64))
    z2 = gram_plain(plain(z))
    y2 = gram_circ(z, w0, side=-1)
    require(z2 > 0 and y2 > 0, "z2/y2 positivity")
    low = F(int(math.sqrt(float(y2 / z2)) * 10**11) - 1, 10**11)
    require(low > 0 and y2 > low**2 * z2, "LOW bound failed")
    l_target = e_bound * low
    log(
        "LOW=%.7f L=%.7f lam_t(36)=%.7f gap(36)=%.3e"
        % (float(low), float(l_target), lt, float(l_target) / lt - 1)
    )

    # 3. certified chains: T v_{i-1} - x_i v_{i-1} = l_i (v_i + r_i), |r_i| <= e_i, |v_i| <= UNIT
    def chain(initial, w, is_free, spec, keep):
        data = [(initial if 0 in keep else None, F(1), F(0), F(0))]
        old = initial
        k_ex = 3 if is_free else 2
        lam = float(low)
        for i, (x, r) in enumerate(spec, 1):
            fast = r < 0
            r = abs(r)
            x = x * lam
            if i <= k_ex:
                require(x == 0, "prefix")
                vv, sc = scale_pos(first(w) if is_free and i == 1 else image(old, w))
                err = F(1, 10**9) if i == k_ex else F(0)  # one combined exact step
            else:
                y = None
                src = ((old, -x),) if x else ()
                b = old[K // 2].shape[2]
                if b != r:
                    y = rev(compress(old, r)[0] if b > r else padded(old, r, f64, 1e-4))
                if i <= 14:
                    tr, s_f = sweep(old, w, y=y, srcs=src, back=i <= 7 or y is not None or x != 0)
                else:
                    old32 = cast(old, f32)
                    tr, s_f = sweep(
                        old32,
                        w,
                        y=None if y is None else cast(y, f32),
                        srcs=((old32, -x),) if x else (),
                        back=y is not None or x != 0,
                    )
                    tr = cast(tr, f64)
                if i <= 4:
                    tr, s_f = sweep(old, w, y=rev(tr), back=True)
                require(math.isfinite(s_f) and s_f > 0, "positive trial scale")
                vv = balance(tr)
                nn = math.sqrt(ov(vv, vv))
                vv[0] = vv[0] / nn
                s_f *= nn
                sc = F(s_f)
                err = up(root(gram_circ(old, w, ((vv, -s_f),) + src, fast=fast, nb=72)) / sc)
            require(sc > 0 and norm(vv) <= UNIT, "unit norm bound")
            data.append((vv if i in keep else None, sc, err, F(x)))
            old = vv
        return data

    def rnd(x, side, bits=160):  # relative outward rounding of an exact rational
        k = bits - x.numerator.bit_length() + x.denominator.bit_length()
        y = x * F(2) ** k
        return F(math.floor(y) if side < 0 else math.ceil(y)) / F(2) ** k

    def power(data, i, cap):  # plain steps: T^i v_0 = size (v_i + s), |s| <= e
        size, e = F(1), F(0)
        require(data[i][2] > 0, "inside the exact prefix")
        for _, sc, err, x in data[1 : i + 1]:
            require(x == 0, "plain step")
            size *= sc
            e = rnd(err + cap * e / sc, 1)
        return size, e

    def start_above(data, lam):  # <p, v_0> <= result whenever T p = lam' p, |p| = 1, lam' >= lam
        q = UNIT
        for _, sc, err, x in reversed(data[1:]):
            require(lam > x, "shift")
            q = rnd(sc * (q + err) / (lam - x), 1)
        return q

    def end_below(
        data, lam, q
    ):  # <p, v_N> >= result whenever p T = lam' p, |p| = 1, lam' >= lam, <p, v_0> >= q
        for _, sc, err, x in data[1:]:
            require(lam > x, "shift")
            q = rnd((lam - x) * q / sc - err, -1)
            require(q > 0, "overlap lost")
        return q

    plain_a, tail_a = (
        (1, 1)
        + (64,) * 6
        + (48,) * 5
        + (56,)
        + tuple(-min(72, 56 + 8 * (i // 8)) for i in range(1, 22)),
        ((-0.987, -80), (0.955, -80)),
    )
    plain_b = (
        (1, 1, 1)
        + (48,) * 5
        + (40,) * 5
        + tuple(-min(56, 48 + 8 * (i // 20)) for i in range(1, 30))
    )
    plain_u, tail_u = (
        (1, 1, 1) + (40,) * 5 + (44,) * 4,
        (
            (-0.985, -80),
            (0.95, -80),
            (-0.9, -80),
            (0.0, -80),
            (-0.985, -80),
            (0.8, -80),
            (0.0, -80),
        ),
    )
    ia, ib = len(plain_a), len(plain_b)

    def pl(t):
        return [(0.0, r) for r in t]

    pairs = [
        (0, 7),
        (6, 6),
        (8, 8),
        (12, 12),
        (ib // 2, ib // 2),
    ]  # (0, 7) stands for the exact positive C_7
    da = chain(delta, w0, False, pl(plain_a) + list(tail_a), {a for a, _ in pairs[1:]} | {ia})
    log("chain a", " ".join("%.0e" % float(d[2]) for d in da[3:9] + da[12::4]))
    db = chain(free, w0, True, pl(plain_b), {b for _, b in pairs[1:]} | {ib})
    log("chain b", " ".join("%.0e" % float(d[2]) for d in db[4::4]))

    def c_low(ra, rb, d, cap):
        (s, e), (t, g) = power(da, ra, cap), power(db, rb, cap)
        return s * t * (d - UNIT * (e + g) - e * g)

    for ra, rb in pairs:
        j = ra + rb
        c = c7_lo if ra == 0 else c_low(ra, rb, lower_dot(da[ra][0], db[rb][0]), cap_cur)
        if c <= 0:
            log("pair", ra, rb, "no use")
            continue
        s, e = power(db, j, cap_cur)
        p0 = rnd(c / (s * (UNIT + e)), -1)
        lo_m, hi_m = 1.0, float(cap_cur / low)
        best = None
        for _ in range(14):
            mid = 0.5 * (lo_m + hi_m)
            m = F(int(float(low) * mid * 10**6) + 1, 10**6)
            if m < cap_cur and start_above(da, m) < p0:
                best, hi_m = m, mid
            else:
                lo_m = mid
        if best is not None:
            cap_cur = best
        log("pair", ra, rb, "cap/LOW %.5f" % float(cap_cur / low))

    def smooth(a, b, theta0, rank=80, steps=(13, -2, 13, -2)):
        # Arbitrary test vector for the resolvent bound.
        A, B = cast(a, f32), cast(b, f32)
        m = 400.0
        hcoef = float(low) / m
        sigma = float(low) + hcoef
        y = cast(compress(a, rank)[0], f32) if a[K // 2].shape[2] > rank else grow(a, w0, rank)
        y[0] *= -1
        n_h = math.sqrt(max(1.0e-10, 1 + theta0**2 - 2 * theta0 * float(d_mid))) / (m * 0.05 + 1)
        for n in (-3,) + steps:
            for x in nodes(n, 0.982) if n > 0 else [0] * -n:
                srcs = ((B, hcoef / n_h), (A, -hcoef * theta0 / n_h)) + (
                    ((y, -x * float(low)),) if x else ()
                )
                y, s = sweep(y, w0, srcs=srcs)
                n_h *= s / (sigma - x * float(low))
        u = balance(cast(y, f64))
        u[0] *= n_h * m * 1.065 / float(low)
        return u

    def floor_root(x):
        require(x >= 0, "square root")
        return F(math.isqrt(int(x * 2**120)), 2**60)

    a, b = da[ia][0], db[ib][0]
    d_mid = lower_dot(a, b)
    if ov(b, z) < 0:
        z[0] = -z[0]
    # Lower bound on (z,T0 z)/(z,z) from ||T0 z|| and ||(T0-eta I) z||.
    eta = float(low)
    delta_z = root(gram_circ(z, w0, ((z, -eta),), nb=64))
    require(y2 > delta_z**2, "trial defect")
    ray = rnd((y2 - delta_z**2) / (2 * F(eta) * z2) + F(eta) / 2, -1)
    cb = rnd(lower_dot(b, z) / root(z2), -1)

    def triple(a, b, z, c):
        # a+b-cz with all scalars on dummy leading sites
        for g in combined_plain(combined_plain(plain(a), plain(b), 1.0), plain(z), -c):
            yield g

    offs = 1.625
    dz = root(gram_plain(triple(a, b, z, offs)))

    # Section 12, equation (18) at n = 0.
    def shrink_cap(cap):
        errA = power(da, ia, cap)[1]
        errB = power(db, ib, cap)[1]
        q = d_mid - UNIT * (errA + errB) - errA * errB
        if q <= 0:
            return cap
        pole = (2 * floor_root(q) - dz - errA - errB) / F(offs)
        if pole <= 0:
            return cap
        return min(cap, up(F(eta) + delta_z / pole))

    for _ in range(3):
        cap_cur = shrink_cap(cap_cur)
    log(
        "new cap %.9f, cb %.4f, ray %.8f defect %.5g distance %.4g"
        % (float(cap_cur / low), float(cb), float(ray), float(delta_z), float(dz))
    )
    del z
    th = 1.125
    u = smooth(a, b, th)
    su = norm(u)
    td = F(th)
    app_norm = root((1 + td**2) * UNIT**2 - 2 * td * d_mid)
    eu = root(gram_circ(u, w0, ((u, -eta), (a, -th), (b, 1.0)), nb=64))
    log("test vector norm %.4f err %.5g" % (float(su), float(eu)))
    del u

    # Equation (21), using an independently certified resolvent trial.
    def projected(left, r):
        (_, ea), (size, eb) = power(da, ia, r), power(db, ib, r)
        res = eu + max(abs(left - F(eta)), abs(r - F(eta))) * su
        energy = su * (app_norm + res)
        require(r >= ray, "Rayleigh lower bound")
        correction = root((r - ray) * energy)
        p2 = max(F(0), cb - eb - correction) ** 2 - (res + eb + td * ea) ** 2
        return rnd(floor_root(max(p2, 0)) * size / r**ib, -1)

    du = chain(free, wt, True, pl(plain_u) + list(tail_u), {len(plain_u) + len(tail_u)})
    log("chain u", " ".join("%.0e" % float(d[2]) for d in du[4:]))
    slices = []
    h = du[-1][0]
    cut = [low + (cap_cur - low) * F(i, n_sl) ** 2 for i in range(n_sl + 1)]
    for i in range(n_sl):
        left, r = cut[i], cut[i + 1]
        c = c_low(ia, ib, d_mid, r)
        require(c > 0, "center overlap")
        a0 = start_above(da, left)
        f0 = rnd(c / (r ** (ia + ib) * a0), -1)
        f0 = max(f0, projected(left, r))
        p = end_below(du, e_bound * left, f0)
        if i % 20 == 0:
            log("bound %d relative %.7f P %.5f" % (i, float(left / low), float(p)))
        if i in (0, n_sl - 1):
            log(
                "slice",
                i,
                "P %.5f; <p0,f> >= %.4e; p0(0) <= %.4e d_mid %.5f accs %.4f %.4f"
                % (
                    float(p),
                    float(f0),
                    float(a0),
                    float(d_mid),
                    float(power(da, ia, r)[1]),
                    float(power(db, ib, r)[1]),
                ),
            )
        slices.append((left, f0, p))
    del a, b
    log("cap/LOW=%.5f P=%.5f" % (float(cap_cur / low), float(slices[0][2])))
    da.clear()
    db.clear()
    gc.collect()

    # 4. trial vector of the inhomogeneous equation
    src = cast(
        (compress(h, 72)[0] if h[K // 2].shape[2] > 72 else h), f32
    )  # cheaper source for the untrusted sweeps
    if ov(h, v) < 0:
        v[0] = -v[0]
    for r, cyc in ranks:
        if v[K // 2].shape[2] < r:
            v = grow(v, wt, r, srcs=((src, alpha),))
        v, mu = relax(v, wt, cyc, src, alpha)
        if r <= 128 and ov(h, v) < 0:
            v[0] = -v[0]
        log("rank", r, "sigma %.7f" % mu)
    v = balance(v, f32)
    gc.collect()

    # 5. All residual tests by projecting against one upper Gram matrix.
    # A small exact scaling of the source is removed after contraction.
    s = 4096
    matrix = gram_circ(v, wt, ((v, 1.0), (h, 1.0 / s)), nb=80, matrix=True)
    return final_test(matrix, s, du, slices, e_bound, end_below, log, beta)


def final_test(matrix, s, du, slices, e_bound, end_below, log, beta):
    """Exclude the whole half-line in (23), one untilted slice at a time."""
    G = [[matrix[i][j] * a * b for j, b in enumerate((1, 1, s))] for i, a in enumerate((1, 1, s))]
    worst = F(0)
    count = 0
    for left, f0, first in slices:
        x = left * e_bound
        for j in range(120):
            P = first if j == 0 else end_below(du, x, f0)
            P = min(P, F(9, 10))
            H = G[2][2] - P * P
            require(P > 0 and H > 0, "projection denominator")
            # a*t^2 + b*t + c is the necessary determinant D_P(t).
            a = H * G[1][1] - G[1][2] ** 2
            b = -2 * (H * G[0][1] - G[1][2] * G[0][2])
            c = H * G[0][0] - G[0][2] ** 2

            def check_point(t):
                nonlocal worst
                m = t * G[1][2] - G[0][2]
                D = (a * t + b) * t + c
                require(m > 0, "direction")
                worst = max(worst, 1 + D / (m * m))
                if D >= 0:
                    log(
                        "projection ratio squared",
                        float(1 + D / (m * m)),
                        "point",
                        float(t),
                        "P",
                        float(P),
                    )
                require(D < 0, "quadratic projection")

            count += 1
            check_point(x)
            if a <= 0 and 2 * a * x + b <= 0:
                break
            if a < 0:
                check_point(-b / (2 * a))
            x += F(1, 4000)
            check_point(x)
        else:
            raise ArithmeticError("final ray")
    log("projection %.6f (%d intervals)" % (float(worst), count))
    return 1 / beta


if __name__ == "__main__":
    lo = lower_temperature()
    # No lower-bound memo tables are needed during the strip contraction.
    mixed.cache_clear()
    reflected.cache_clear()
    all_nonpositive.cache_clear()
    hi = temperature_upper()
    print(json.dumps({"interval": [str(lo), str(hi)]}))
