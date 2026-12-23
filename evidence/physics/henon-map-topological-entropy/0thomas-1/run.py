"""Enclose h_top on the bounded two-sided orbits of the classical Henon map.

The last line is JSON with two exact decimal endpoints. Run with Python 3.12
and assertions enabled. See README.md for the argument and error margins.

Adapted under Apache-2.0 from detochenko #314132 at 8f98c92b5ebb057cd076af5da7917008645920a7.
Earlier work includes magnusbjorklof #324848, vladimir23904-afk #307077,
tanaeem-moosa #327094 and the right-resolving copy idea of Cameron-Lyons
#332512 and RickyDash (desk note 2902739). See README.md for the lineage.

Modified in this submission by 0thomas with Codex (gpt-6).
L grows binary words by overlap, adjusts the partition by six past bits,
tries extra chart copies along difficult transitions, and determinizes
sets of charts. All selected geometry and graph constraints are checked.
U conditions intervals on a later fold, splits by future and past edges,
and contracts the resulting graph path intervals. Its search is followed
by the multiplicity inequalities and integer spectral checks.

The two computations run sequentially. No intermediate files are needed.
"""

# Part U. Upper bound via periodic points. See README U1-U5.
import json
import sys
import time
from fractions import Fraction

import numpy as np
from mpmath import iv, mp

a, b = 1.4, 0.3                       # rounded; the exact 7/5 and 3/10 differ by less than 2e-16
M = 10 / 7 + 1e-12                    # |x| <= 10/7 on K
PAD = 1e-12
PAST, FUTURE = 4, 16                  # a state is a word of PAST + 1 + FUTURE symbols; "now" is position PAST
CELLS = ((0.0105, 0.035), (0.0, 0.035), (-0.0910000, 0.0440000))   # (centre, half-width) of the cell C after L, C, R
DEPTH, TOL = 25, 0.0000005              # refinement near the fold: bisection depth, piece width
NEAR = (-0.18, 0.12)                  # centres of the refinement: states whose interval meets this range
WBLOCK = 4000                          # rows per call of window_box(); rows are independent, so this only bounds memory
BLOCK = 8192                          # source words per block in extend(); rows are independent, so this only bounds memory
T0 = time.time()


def log(*args):
    print("[%6.1f s]" % (time.time() - T0), *args, flush=True)


def rational_log(x):
    """Independent exact logarithm bounds from 20 terms of the atanh series."""
    assert isinstance(x, Fraction) and x > 1
    z = (x - 1) / (x + 1)
    partial = 2 * sum(z**k / k for k in range(1, 40, 2))
    tail = 2 * z**41 / (41 * (1 - z*z))
    return partial, partial + tail


def up(x):
    """an upper bound for a non-negative quantity whose computed value is x"""
    return x * (1 + 1e-9) + 1e-13


def inv(lo, hi):
    """Compute approximate reciprocal endpoints of the padded real
    diameter, with a flag for whether inversion is usable. For a disk
    avoiding zero, its reciprocal disk has these exact reciprocal
    endpoints. The rounding here is covered by dist() in the proof.
    """
    lo, hi = lo - PAD, hi + PAD
    ok = (lo > 1e-4) | (hi < -1e-4)
    return 1 / np.where(ok, hi, 1.0), 1 / np.where(ok, lo, 1.0), ok


def dist(l, h, mu):
    """upper bound of |z - mu| for z in [l, h], or in the disc with real diameter [l, h]"""
    return up(np.maximum(np.abs(l - mu), np.abs(h - mu)))


# ---------------------------------------------------------------------------------------------------------------------
# Step 2: words and interval enclosures. W[i] is a word (0,1,2 = L,C,R); the orbit points x_j, j = 0..n-1, of every orbit
# with this word satisfy lo[i,j] <= x_j <= hi[i,j].

CELL = np.zeros((4, 3, 2))            # CELL[previous symbol][symbol]; previous symbol 3 = unknown (hull of the three cases)
for _p in range(3):
    _c, _d = CELLS[_p]
    CELL[_p] = [(-M, _c - _d), (_c - _d, _c + _d), (_c + _d, M)]
CELL[3, :, 0], CELL[3, :, 1] = CELL[:3, :, 0].min(0), CELL[:3, :, 1].max(0)


def propagate(W, lo, hi, sweeps):
    """interval constraint propagation with x_i^2 = (1 + b x_{i-1} - x_{i+1})/a and x_i = 1 - a x_{i-1}^2 + b x_{i-2}.
    The operations of #324848's propagate() in the same order, on preallocated work arrays (same numbers); the comments give
    the original expressions."""
    n = lo.shape[1]
    lo, hi = np.array(lo, order='F'), np.array(hi, order='F')            # private column-major copies
    for _ in range(sweeps):
        lo, hi = np.asfortranarray(lo), np.asfortranarray(hi)
        R = len(lo)
        alive = np.ones(R, bool)
        q0, q1, t1, t2, t3 = (np.empty(R) for _ in range(5))
        m1, m2 = np.empty(R, bool), np.empty(R, bool)
        for i in list(range(n)) + list(range(n - 2, -1, -1)):
            l, h = lo[:, i], hi[:, i]                                     # views, updated in place
            if i > 0:
                pl, ph = lo[:, i - 1], hi[:, i - 1]
            if i < n - 1:
                nl, nh = lo[:, i + 1], hi[:, i + 1]
            # q0 = (1 + b * pl - nh) / a - PAD ;  q1 = (1 + b * ph - nl) / a + PAD
            if i > 0:
                np.multiply(pl, b, out=q0)
                q0 += 1
                np.multiply(ph, b, out=q1)
                q1 += 1
            else:
                q0.fill(1 + b * -M)
                q1.fill(1 + b * M)
            if i < n - 1:
                q0 -= nh
                q1 -= nl
            else:
                q0 -= M
                q1 -= -M
            q0 /= a
            q0 -= PAD
            q1 /= a
            q1 += PAD
            np.greater_equal(q1, 0, out=m1)
            alive &= m1
            # big = sqrt(max(q1, 0)) + PAD ; small = max(sqrt(max(q0, 0)) - PAD, 0)
            np.maximum(q1, 0, out=t1)
            np.sqrt(t1, out=t1)
            t1 += PAD
            np.maximum(q0, 0, out=t2)
            np.sqrt(t2, out=t2)
            t2 -= PAD
            np.maximum(t2, 0, out=t2)
            np.negative(t1, out=t3)
            np.maximum(l, t3, out=l)                                      # l = max(l, -big)
            np.minimum(h, t1, out=h)                                      # h = min(h, big)
            np.negative(t2, out=t3)                                       # -small
            np.greater(l, t3, out=m1)
            np.less(h, t2, out=m2)
            np.maximum(l, t2, out=l, where=m1)                            # l = where(l > -small, max(l, small), l)
            np.minimum(h, t3, out=h, where=m2)                            # h = where(h < small, min(h, -small), h)
            if i > 0:
                np.multiply(pl, pl, out=t1)
                np.multiply(ph, ph, out=t2)
                np.maximum(t1, t2, out=q1)                                # s1
                np.minimum(t1, t2, out=q0)                                # s0 before the zero case
                np.less_equal(pl, 0, out=m1)
                np.greater_equal(ph, 0, out=m2)
                m1 &= m2
                q0[m1] = 0
                # l = max(l, 1 - a * s1 + b * ppl - PAD) ; h = min(h, 1 - a * s0 + b * pph + PAD)
                q1 *= a
                np.subtract(1, q1, out=q1)
                q0 *= a
                np.subtract(1, q0, out=q0)
                if i > 1:
                    np.multiply(lo[:, i - 2], b, out=t1)
                    q1 += t1
                    np.multiply(hi[:, i - 2], b, out=t1)
                    q0 += t1
                else:
                    q1 += b * -M
                    q0 += b * M
                q1 -= PAD
                q0 += PAD
                np.maximum(l, q1, out=l)
                np.minimum(h, q0, out=h)
            np.less_equal(l, h, out=m1)
            alive &= m1
        W, lo, hi = W[alive], lo[alive], hi[alive]
    return W, lo, hi


def eliminate(W, lo, hi, rounds=2, sweeps=4):
    """README U3 applied to V = x - c, c an approximate orbit with residual e: |V_k| <= v_k. Rows = positions."""
    n = lo.shape[1]
    if n < 4:
        return W, lo, hi
    L, H = lo.T.copy(), hi.T.copy()
    alive = np.ones(L.shape[1], bool)
    for _ in range(rounds):
        c = (L + H) / 2                                                       # centre: Newton steps, no rigour needed
        for _ in range(4):
            d, y, x = np.ones_like(c), np.zeros_like(c), np.zeros_like(c)
            r = 1 - a * c[1:-1] ** 2 + b * c[:-2] - c[2:]
            for k in range(1, n - 1):
                d[k] = 2 * a * c[k] + (b / d[k - 1] if k > 1 else 0)
                d[k] = np.where(np.abs(d[k]) < 0.02, 0.02, d[k])
                y[k] = r[k - 1] + (b * y[k - 1] / d[k - 1] if k > 1 else 0)
            for k in range(n - 2, 0, -1):
                x[k] = (y[k] - x[k + 1]) / d[k]
            c = np.clip(c + np.clip(x, -0.1, 0.1), L, H)
        e = np.zeros_like(c)
        e[1:-1] = up(np.abs(1 - a * c[1:-1] ** 2 + b * c[:-2] - c[2:]))       # |residual|
        v = up(np.maximum(H - c, c - L))
        A0, A1 = a * (L + c), a * (H + c)                                     # range of 2a mid_k, mid_k = (x_k + c_k)/2
        mu, s = np.zeros_like(c), np.zeros_like(c)                            # slopes: any values are allowed
        G, R = [None] * n, [None] * n
        for k in range(n - 2, 0, -1):
            G[k] = l, h, ok = inv(A0[k] + mu[k], A1[k] + mu[k])
            mu[k - 1] = np.where(ok & (np.maximum(np.abs(l), np.abs(h)) * b < 0.35), b * (l + h) / 2, 0)
        for k in range(1, n - 1):
            R[k] = l, h, ok = inv(A0[k] - b * s[k], A1[k] - b * s[k])
            s[k + 1] = np.where(ok & (np.maximum(np.abs(l), np.abs(h)) < 1.2), -(l + h) / 2, 0)
        tau, sig = np.zeros_like(c), np.zeros_like(c)
        tau[:-1] = up(v[1:] + np.abs(mu[:-1]) * v[:-1])
        sig[1:] = up(v[:-1] + np.abs(s[1:]) * v[1:])
        d0, d1 = A0 + mu - b * s - PAD, A1 + mu - b * s + PAD
        dm = np.maximum(d0, -d1)                                              # |2a mid + mu - b s| >= dm
        for _ in range(sweeps):
            for k in range(n - 3, 0, -1):
                l, h, ok = G[k + 1]
                t = up(dist(b * l, b * h, mu[k]) * v[k] + (tau[k + 1] + e[k + 1]) * dist(l, h, 0))
                tau[k] = np.minimum(tau[k], np.where(ok, t, np.inf))
            for k in range(2, n - 1):
                l, h, ok = R[k - 1]
                t = up(dist(-h, -l, s[k]) * v[k] + (b * sig[k - 1] + e[k - 1]) * dist(l, h, 0))
                sig[k] = np.minimum(sig[k], np.where(ok, t, np.inf))
            for k in range(1, n - 1):
                ok = dm[k] > 1e-4
                t = up((tau[k] + b * sig[k] + e[k]) / np.where(ok, dm[k], 1))
                v[k] = np.minimum(v[k], np.where(ok, t, np.inf))
        L, H = np.maximum(L, c - v - PAD), np.minimum(H, c + v + PAD)
        bad = (L > H).any(0)                                                  # no orbit has this word
        alive &= ~bad
        L, H = np.where(bad, 0, L), np.where(bad, 1, H)
    return W[alive], L.T[alive].copy(), H.T[alive].copy()


def bisect(W, lo, hi, tol=0.06, rounds=3, parts=4):
    """cut the widest interval of a word into parts, contract each part, and take the hull of what is left"""
    n = lo.shape[1]
    if n < 7:
        return W, lo, hi
    for _ in range(rounds):
        width = (hi - lo)[:, 1:(n - 4 if n > 8 else n - 2)]
        rows = np.flatnonzero(width.max(1) > tol)
        if len(rows) == 0:
            break
        tag, col, f = np.repeat(rows, parts), np.repeat(width[rows].argmax(1) + 1, parts), np.tile(np.arange(parts), len(rows))
        l, h, r = lo[tag].copy(), hi[tag].copy(), np.arange(len(tag))
        l0, h0 = l[r, col].copy(), h[r, col].copy()
        l[r, col] = np.where(f == 0, l0, l0 + f * ((h0 - l0) / parts))
        h[r, col] = np.where(f == parts - 1, h0, l0 + (f + 1) * ((h0 - l0) / parts))
        tag, l, h = propagate(*eliminate(*propagate(tag, l, h, 3), sweeps=3), 1)
        nl, nh = np.full(lo.shape, np.inf), np.full(lo.shape, -np.inf)
        np.minimum.at(nl, tag, l)
        np.maximum.at(nh, tag, h)
        lo, hi = lo.copy(), hi.copy()
        lo[rows], hi[rows] = np.maximum(lo[rows], nl[rows]), np.minimum(hi[rows], nh[rows])
        ok = (lo <= hi).all(1)
        W, lo, hi = W[ok], lo[ok], hi[ok]
    return W, lo, hi


def keys(W):
    k = np.zeros(len(W), np.int64)
    for j in range(W.shape[1]):
        k = 3 * k + W[:, j]
    return k


def extend(W, lo, hi, cols=None):
    """all words of length n+1 whose two subwords of length n are in the (sorted) list, minus those proved empty.
    The source words u are processed in blocks of BLOCK; every row is contracted on its own, so the result does not depend
    on the blocks. cols: keep only these columns of the enclosures (to save memory)."""
    n = W.shape[1]
    k = keys(W)
    assert (np.diff(k) > 0).all()
    out = []
    for b0 in range(0, len(k), BLOCK):
        u0 = np.arange(b0, min(b0 + BLOCK, len(k)))
        q = 3 * (k[u0] % 3 ** (n - 1))                                        # u = q0 w, v = w q1: key(v) in q, q+1, q+2
        u = np.repeat(u0, 3)
        want = np.repeat(q, 3) + np.tile(np.arange(3), len(u0))
        v = np.minimum(np.searchsorted(k, want), len(k) - 1)
        ok = k[v] == want
        u, v = u[ok], v[ok]
        W2 = np.concatenate([W[u], W[v][:, -1:]], 1)
        cell = CELL[W2[:, -2], W2[:, -1]]
        lo2 = np.concatenate([lo[u], np.maximum(lo[v][:, -1:], cell[:, :1])], 1)
        hi2 = np.concatenate([hi[u], np.minimum(hi[v][:, -1:], cell[:, 1:])], 1)
        lo2[:, 1:-1], hi2[:, 1:-1] = np.maximum(lo2[:, 1:-1], lo[v][:, :-1]), np.minimum(hi2[:, 1:-1], hi[v][:, :-1])
        ok = (lo2 <= hi2).all(1)
        if n >= 17:
            W3, lo3, hi3 = propagate(W2[ok], lo2[ok], hi2[ok], 2)
            W3, lo3, hi3 = eliminate(W3, lo3, hi3, rounds=1, sweeps=3)
            W3, lo3, hi3 = focus(W3, lo3, hi3, PAST, 2)
            W3, lo3, hi3 = bisect(W3, lo3, hi3, tol=0.11, rounds=1)
        else:
            W3, lo3, hi3 = bisect(*propagate(*eliminate(*propagate(W2[ok], lo2[ok], hi2[ok], 3 if n > 6 else 10)), 2))
        if cols is not None:
            lo3, hi3 = lo3[:, cols], hi3[:, cols]
        out.append((W3, np.ascontiguousarray(lo3), np.ascontiguousarray(hi3)))
    return tuple(np.concatenate([o[j] for o in out]) for j in range(3))


def graph():
    """states = words of length m, edges = words of length m+1; returns U, V (edge U -> V) and the enclosure of x_now"""
    W = np.array([[0], [1], [2]], np.int8)
    W, lo, hi = propagate(W, CELL[3, :, :1].copy(), CELL[3, :, 1:].copy(), 3)
    m = PAST + 1 + FUTURE
    for n in range(2, m + 1):
        W, lo, hi = extend(W, lo, hi)
        while True:                                                           # a word on a bi-infinite path has neighbours
            k = keys(W)
            ok = np.isin(k % 3 ** (n - 1), k // 3) & np.isin(k // 3, k % 3 ** (n - 1))
            if ok.all():
                break
            W, lo, hi = W[ok], lo[ok], hi[ok]
        log('shift',n,len(W))
    k = keys(W)
    c = PAST
    W1, lo1, hi1 = extend(W, lo, hi, cols=[c, c + 1])                         # edges: only positions c, c+1 are used below
    k1 = keys(W1)
    U, V = np.searchsorted(k, k1 // 3), np.searchsorted(k, k1 % 3 ** m)
    assert np.array_equal(k[U], k1 // 3) and np.array_equal(k[V], k1 % 3 ** m)
    while True:
        ok = np.isin(np.arange(len(k)), U) & np.isin(np.arange(len(k)), V)
        if ok.all():
            break
        new, e = np.cumsum(ok) - 1, ok[U] & ok[V]
        U, V, lo1, hi1, W, lo, hi, k = new[U[e]], new[V[e]], lo1[e], hi1[e], W[ok], lo[ok], hi[ok], k[ok]
    N = len(k)
    I0 = np.maximum(lo[:, c], np.maximum(emin(U, lo1[:, 0], N), emin(V, lo1[:, 1], N)))
    I1 = np.minimum(hi[:, c], np.minimum(emax(U, hi1[:, 0], N), emax(V, hi1[:, 1], N)))
    assert (I0 <= I1).all() and np.all(np.abs(I0) <= M) and np.all(np.abs(I1) <= M)
    return W, U, V, I0, I1, lo, hi


def emax(idx, val, N):
    r = np.full(N, -np.inf)
    np.maximum.at(r, idx, val)
    return r


def emin(idx, val, N):
    return -emax(idx, -val, N)


# ---------------------------------------------------------------------------------------------------------------------
# Step 3: the multiplicity certificate (README U3 and U5)

class Certificate:
    """The edges are kept twice: sorted by source (U order) and by target (V order). A maximum over the edges of a state is
    np.maximum.reduceat over a contiguous segment; the maximum is exact, so this gives the same numbers as the unsorted
    np.maximum.at of #324848. Factors of a state are formed before they are copied to its edges (x[V] * y[V] == (x * y)[V]
    exactly). refine() keeps only states with an incoming and an outgoing edge, so no segment is empty."""

    def __init__(self, U, V, I0, I1):
        N = len(I0)
        assert len(I1) == N > 0 and len(U) == len(V) > 0
        assert 0 <= U.min() <= U.max() < N and 0 <= V.min() <= V.max() < N
        self.I0, self.I1, self.N = I0, I1, N
        assert N < 2**31 and len(U) < 2**31
        U, V = U.astype(np.int32, copy=False), V.astype(np.int32, copy=False)
        o = np.argsort(U, kind="stable")
        self.V = V[o]                                                         # U order
        p = np.argsort(self.V, kind="stable")
        self.UV = U[o[p]]                                                     # V order
        self.cu, self.cv = np.bincount(U, minlength=N), np.bincount(V, minlength=N)
        assert len(self.cu) == len(self.cv) == N
        assert (self.cu > 0).all() and (self.cv > 0).all()
        self.cu, self.cv = self.cu.astype(np.int32), self.cv.astype(np.int32)
        self.su = np.cumsum(self.cu, dtype=np.int32) - self.cu
        self.sv = np.cumsum(self.cv, dtype=np.int32) - self.cv

    def maxU(self, x):                                                        # max over the outgoing edges (U order)
        return np.maximum.reduceat(x, self.su)

    def maxV(self, x):                                                        # max over the incoming edges (V order)
        return np.maximum.reduceat(x, self.sv)

    def choose_slopes(self, crit):
        """mu_k ~ V_{k+1}/V_k and s_k ~ V_{k-1}/V_k: a heuristic choice, any values are allowed"""
        N = self.N
        cold = not hasattr(self, 'mu')
        mu, s = (np.zeros(N), np.zeros(N)) if cold else (self.mu, self.s)
        for _ in range(24 if cold else 2):
            l, h, ok = inv(2 * a * self.I0 + mu, 2 * a * self.I1 + mu)
            ok = ok & ~crit
            B0, B1 = -self.maxU(-np.where(ok, b * l, -9)[self.V]), self.maxU(np.where(ok, b * h, 9)[self.V])
            l, h, ok = inv(2 * a * self.I0 - b * s, 2 * a * self.I1 - b * s)
            ok = ok & ~crit
            C0, C1 = -self.maxV(-np.where(ok, -h, -9)[self.UV]), self.maxV(np.where(ok, -l, 9)[self.UV])
            mu = np.where(np.maximum(-B0, B1) < 1.2, (B0 + B1) / 2, 0)
            s = np.where(np.maximum(-C0, C1) < 1.2, (C0 + C1) / 2, 0)
        self.mu, self.s, self.crit = mu, s, crit
        self.muU, self.sV = np.repeat(mu, self.cu), np.repeat(s, self.cv)     # mu of the source, s of the target of each edge
        theta = (b * s - mu) / (2 * a)
        self.alpha = np.maximum(np.maximum(self.I0 - theta, theta - self.I1) - PAD, 0)          # |x - theta| >= alpha
        self.zeta = np.maximum(np.abs(self.I0 - theta), np.abs(self.I1 - theta)) + PAD          # |x - theta| <= zeta

    def start(self, v):
        """the trivial bounds tau_k >= |V_{k+1} - mu_k V_k| and sigma_k >= |V_{k-1} - s_k V_k|"""
        return up(self.maxU(v[self.V]) + np.abs(self.mu) * v), up(self.maxV(v[self.UV]) + np.abs(self.s) * v)

    def parts(self, v, real=False):
        """U3 factors independent of tau and sigma. real=True: V is the difference of two real
        orbits (all states may be used, the midpoint lies in I). real=False: complex V, |V_k| <= v_k; critical neighbours give
        only the trivial bound."""
        r = 0 if real else a * v
        use = np.ones(self.N, bool) if real else ~self.crit
        V, UV = self.V, self.UV
        l, h, ok = inv(2 * a * self.I0 + self.mu - r, 2 * a * self.I1 + self.mu + r)
        vU = np.repeat(v, self.cu)
        kt = dist((b * l)[V], (b * h)[V], self.muU) * vU                     # edge u -> t: |b/G_t - mu_u| v_u
        del vU
        dt = dist(l, h, 0)                                                    # |1/G_t|
        okt = (ok & use)[V]
        trt = up(v[V] + np.repeat(np.abs(self.mu) * v, self.cu))              # trivial bound |V_t| + |mu_u| v_u
        l, h, ok = inv(2 * a * self.I0 - b * self.s - r, 2 * a * self.I1 - b * self.s + r)
        vV = np.repeat(v, self.cv)
        ks = dist((-h)[UV], (-l)[UV], self.sV) * vV                          # edge u -> t: |-1/r_u - s_t| v_t
        del vV
        ds = dist(l, h, 0)                                                    # |1/r_u|
        oks = (ok & use)[UV]
        trs = up(v[UV] + np.repeat(np.abs(self.s) * v, self.cv))              # trivial bound |V_u| + |s_t| v_t
        return kt, dt, okt, trt, ks, ds, oks, trs

    def sweep(self, P, tau, sig):
        """the last two bounds of U3: new bounds tau, sigma from old ones, with P = parts(v, real)"""
        kt, dt, okt, trt, ks, ds, oks, trs = P
        t = np.where(okt, up(kt + (tau * dt)[self.V]), np.inf)
        ntau = self.maxU(np.minimum(t, trt))
        del t
        t = np.where(oks, up(ks + (b * sig * ds)[self.UV]), np.inf)
        nsig = self.maxV(np.minimum(t, trs))
        return ntau, nsig

    def real_diameter(self, rounds=38):
        """Bounds for coordinate differences of two real orbits on one walk.

        For real midpoints the slopes in parts() do not depend on w. With
        a vector of ones, kt and ks give the per-edge coefficients, before
        multiplication by the actual width. Reuse them in all sweeps.
        """
        w = up(self.I1 - self.I0)
        tau, sig = self.start(w)
        kt, dt, okt, trt, ks, ds, oks, trs = self.parts(np.ones(self.N), real=True)
        del trt, trs
        for _ in range(rounds):
            t = up(kt * np.repeat(w, self.cu) + (tau * dt)[self.V])
            trivial = up(w[self.V] + np.repeat(np.abs(self.mu) * w, self.cu))
            nt = self.maxU(np.minimum(np.where(okt, t, np.inf), trivial))
            del t, trivial
            t = up(ks * np.repeat(w, self.cv) + (b * sig * ds)[self.UV])
            trivial = up(w[self.UV] + np.repeat(np.abs(self.s) * w, self.cv))
            ns = self.maxV(np.minimum(np.where(oks, t, np.inf), trivial))
            del t, trivial
            tau, sig = np.minimum(tau, nt), np.minimum(sig, ns)
            ok = self.alpha > 1e-4
            w = np.minimum(w, np.where(ok, up((tau + b * sig) / (2 * a * np.where(ok, self.alpha, 1))), np.inf))
        return w

    # --- the search (no rigour needed: verify() checks what it returns) ---------------------------------------------

    def moving(self, v, tau, sig):
        """Update tau and sigma one at a time in the search for v."""
        r = a * v
        l, h, ok = inv(2*a*self.I0 + self.mu - r, 2*a*self.I1 + self.mu + r)
        i = self.V
        term = dist((b*l)[i], (b*h)[i], self.muU) * np.repeat(v, self.cu)
        term += (tau * dist(l, h, 0))[i]
        trivial = up(v[i] + np.repeat(np.abs(self.mu) * v, self.cu))
        nt = self.maxU(np.minimum(np.where((ok & ~self.crit)[i], up(term), np.inf), trivial))
        del l, h, ok, term, trivial
        l, h, ok = inv(2*a*self.I0 - b*self.s - r, 2*a*self.I1 - b*self.s + r)
        i = self.UV
        term = dist((-h)[i], (-l)[i], self.sV) * np.repeat(v, self.cv)
        term += (b * sig * dist(l, h, 0))[i]
        trivial = up(v[i] + np.repeat(np.abs(self.s) * v, self.cv))
        ns = self.maxV(np.minimum(np.where((ok & ~self.crit)[i], up(term), np.inf), trivial))
        return nt, ns

    def local_tau(self, A, v, tau):
        """sweep()'s new tau at the states A (sorted), from their outgoing edges only"""
        e = np.repeat(self.su[A] - (np.cumsum(self.cu[A]) - self.cu[A]), self.cu[A]) + np.arange(self.cu[A].sum())
        u, t = np.repeat(A, self.cu[A]), self.V[e]
        r, mt = a * v[t], self.mu[t]
        l, h, ok = inv(2 * a * self.I0[t] + mt - r, 2 * a * self.I1[t] + mt + r)
        mu, vu = self.mu[u], v[u]
        x = np.where(ok & ~self.crit[t], up(dist(b * l, b * h, mu) * vu + tau[t] * dist(l, h, 0)), np.inf)
        return np.maximum.reduceat(np.minimum(x, up(v[t] + np.abs(mu) * vu)), np.cumsum(self.cu[A]) - self.cu[A])

    def local_sig(self, A, v, sig):
        """sweep()'s new sigma at the states A (sorted), from their incoming edges only"""
        e = np.repeat(self.sv[A] - (np.cumsum(self.cv[A]) - self.cv[A]), self.cv[A]) + np.arange(self.cv[A].sum())
        u, t = self.UV[e], np.repeat(A, self.cv[A])
        r, su = a * v[u], self.s[u]
        l, h, ok = inv(2 * a * self.I0[u] - b * su - r, 2 * a * self.I1[u] - b * su + r)
        st, vt = self.s[t], v[t]
        x = np.where(ok & ~self.crit[u], up(dist(-h, -l, st) * vt + b * sig[u] * dist(l, h, 0)), np.inf)
        return np.maximum.reduceat(np.minimum(x, up(v[u] + np.abs(st) * vt)), np.cumsum(self.cv[A]) - self.cv[A])

    def search(self):
        """find slopes, critical states and radii v: push v up until the inequalities of verify() hold. As in #324848 and
        #327094 (rounds end up to 6 sweeps after a new critical state; stop when no value moves by 1e-9), but tau, sigma
        start each round from the values of the previous round, and once few states change, a sweep recomputes only the
        states that changed by more than 1e-13 and their neighbours."""
        N, slack = self.N, 1.0005
        self.choose_slopes(np.zeros(N, bool))
        v = self.real_diameter() * slack + 1e-9
        tau, sig = np.zeros(N), np.zeros(N)
        for outer in range(400):
            changed, crit_acc, C = False, self.crit.copy(), None
            for inner in range(400):
                if C is None or len(C) > N // 8:                             # full sweep
                    nt, ns = self.moving(v, tau, sig)
                    nt, ns = np.maximum(tau, nt * slack), np.maximum(sig, ns * slack)
                    A, tA, sA, vA = slice(None), tau, sig, v
                else:                                                         # the states C, their predecessors (tau)
                    mt = np.zeros(N, bool)                                    # and their successors (sigma)
                    mt[C] = True
                    ms = mt.copy()
                    mt[self.UV[np.repeat(self.sv[C] - (np.cumsum(self.cv[C]) - self.cv[C]), self.cv[C]) + np.arange(self.cv[C].sum())]] = True
                    ms[self.V[np.repeat(self.su[C] - (np.cumsum(self.cu[C]) - self.cu[C]), self.cu[C]) + np.arange(self.cu[C].sum())]] = True
                    At, As = np.flatnonzero(mt), np.flatnonzero(ms)
                    A = np.flatnonzero(mt | ms)
                    tA, sA, vA = tau[A], sig[A], v[A]
                    nt, ns = tA.copy(), sA.copy()
                    i, j = np.searchsorted(A, At), np.searchsorted(A, As)
                    nt[i] = np.maximum(tau[At], self.local_tau(At, v, tau) * slack)
                    ns[j] = np.maximum(sig[As], self.local_sig(As, v, sig) * slack)
                al, ze = self.alpha[A], self.zeta[A]
                T = (nt + b * ns) * slack + 1e-11
                disc = al ** 2 - T / a
                ca = crit_acc[A] | (disc <= 1e-12)
                crit_acc[A] = ca
                changed = changed or bool((ca & ~self.crit[A]).any())
                r = np.where(ca, ze + np.sqrt(ze ** 2 + T / a), al - np.sqrt(np.maximum(disc, 0)))
                nv = np.maximum(vA, r + 1e-10)
                dv, dt, ds = nv - vA, nt - tA, ns - sA
                step = max(dv.max(), dt.max(), ds.max())
                moved = (dv > 1e-13) | (dt > 1e-13) | (ds > 1e-13)
                if isinstance(A, slice):
                    C, v, tau, sig = np.flatnonzero(moved), nv, nt, ns
                else:
                    C = A[moved]
                    v[A], tau[A], sig[A] = nv, nt, ns
                del tA, sA, vA, nt, ns, al, ze, T, disc, r, nv, dv, dt, ds, moved
                if (changed and inner >= 6) or step < 1e-9:
                    break
            if v.max() > 1:
                raise SystemExit("no certificate with these parameters")
            if not changed:
                self.v = v
                return outer
            self.choose_slopes(crit_acc)
            if outer % 10 == 0:
                log("search progress", outer, int(crit_acc.sum()), "%.4f" % v.max())
        raise SystemExit("search did not stop")

    def verify(self):
        """Check U5 with the outward error allowances in the README."""
        v, al, ze, crit = self.v, self.alpha, self.zeta, self.crit
        assert np.isfinite(al).all() and np.isfinite(ze).all()
        w = self.real_diameter()
        tau, sig = self.start(v)
        P = self.parts(v)                                                     # v is fixed from here on
        for _ in range(48):                                                   # every sweep keeps valid bounds valid
            nt, ns = self.sweep(P, tau, sig)
            tau, sig = np.minimum(tau, nt), np.minimum(sig, ns)
        T = up(tau + b * sig)
        assert np.isfinite(w).all() and np.isfinite(T).all()
        plain = (v <= al) & (up(w) < v) & (a * v * (2 * al - v) * (1 - 1e-9) - 1e-13 > T)
        critical = (v > ze) & (a * (v - ze) ** 2 * (1 - 1e-9) - 1e-13 > up(a * ze ** 2 + T))
        if not np.where(crit, critical, plain).all():
            raise SystemExit("certificate rejected")


# ---------------------------------------------------------------------------------------------------------------------
# Step 4: spectral radius

def radius(U, V, weight):
    """a rational lambda with A x <= lambda x for a positive integer vector x, A_{uv} = weight[v] on edges; exact integers"""
    N = len(weight)
    # Candidate only. Scale an approximate eigenvector to integers
    # and raise entries whose row inequalities appear to fail. The
    # spectral test starts anew from X with exact integer operations.
    w = weight[V]
    x = np.ones(N)
    for _ in range(159):
        x = np.bincount(U, w * x[V], N)
        scale = x.max()
        x /= scale
    X = (x * 2**50).astype(np.int64) + 1
    trial = scale + 3e-13
    for _ in range(67):
        y = np.bincount(U, w * X[V], N)
        target = (y / trial * (1 + 4e-16)).astype(np.int64) + 1
        if (target <= X).all():
            break
        np.maximum(X, target, out=X)
    del x, w, y, target
    assert np.issubdtype(weight.dtype, np.integer)
    assert weight.min() >= 1 and weight.max() <= 2 and X.min() >= 1
    # A row can have many very small entries. Use its own maximum.
    degree = np.bincount(U, minlength=N)
    local_max = np.zeros(N, np.int64)
    np.maximum.at(local_max, U, X[V])
    assert np.all(degree <= (2**62 - 1) // np.maximum(local_max, 1))
    Y = np.zeros(N, np.int64)
    np.add.at(Y, U, weight[V].astype(np.int64) * X[V])                     # Y = A X
    X, Y = X.tolist(), Y.tolist()                                           # Python integers from here on
    r = np.array(Y, float) / np.array(X, float)                             # only to choose candidates for the maximum
    lam = max(Fraction(Y[i], X[i]) for i in np.flatnonzero(r >= r.max() * (1 - 1e-9)).tolist())
    if not all(y * lam.denominator <= lam.numerator * z for y, z in zip(Y, X)):      # A x <= lam x, exactly
        lam = max(Fraction(y, z) for y, z in zip(Y, X))
        assert all(y * lam.denominator <= lam.numerator * z for y, z in zip(Y, X))
    return lam


# ---------------------------------------------------------------------------------------------------------------------
# Step 2b. Local refinement near the fold (README U3 and U4).

def focus(tag, lo, hi, c, sweeps=1, out=None):
    """Project both tails onto x_c, solve a quadratic inclusion, then back-substitute. out: table for quadratic()"""
    n = lo.shape[1]
    L, H = np.ascontiguousarray(lo.T), np.ascontiguousarray(hi.T)
    for _ in range(sweeps):
        if not len(tag):
            break
        C = (L+H)*0.5
        W = (H-L)*0.5 + 2e-15
        A = np.zeros_like(C)
        D, E = L-C-PAD, H-C+PAD
        for direction in (1, -1):
            # For j=i+direction already have V_j = A_j V_i + [D_j,E_j].
            # Outer coefficient of V_j in the equation at i is f.
            f, g = (1., b) if direction==1 else (-b, -1.)
            for i in (range(n-2,c,-1) if direction==1 else range(1,c)):
                j = i + direction
                v = 2*a*C[i] + f*A[j]
                t = np.where(np.abs(v) >= 0.25, 1/np.where(np.abs(v)>=0.25,v,1), 0.)
                err = 1 - a*C[i]*C[i] + b*C[i-1] - C[i+1]
                lin = t*(err - f*D[j])
                alt = t*(err - f*E[j])
                sq = -a*t*W[i]*W[i]
                pad = np.abs(1-t*v)*W[i]+PAD
                dl = np.minimum(lin,alt)+np.minimum(sq,0)-pad
                dh = np.maximum(lin,alt)+np.maximum(sq,0)+pad
                ok = (t != 0) & (dh-dl < 2*W[i])
                A[i] = np.where(ok, t*g, 0)
                D[i] = np.where(ok, dl, D[i])
                E[i] = np.where(ok, dh, E[i])
        # (x_c-z)^2 in an interval, using residuals in absolute coordinates.
        z = (b*A[c-1]-A[c+1])/(2*a)
        const = (1+b*C[c-1]-C[c+1])/a + z*z-2*z*C[c]
        q0 = const + (b*D[c-1]-E[c+1])/a - PAD
        q1 = const + (b*E[c-1]-D[c+1])/a + PAD
        if out is not None:
            out[:5, tag] = q0, q1, z, b*(E[c-1]-D[c-1]), E[c+1]-D[c+1]
        large = np.sqrt(np.maximum(0,q1))+PAD
        small = np.maximum(0,np.sqrt(np.maximum(0,q0))-PAD)
        low = np.maximum(L[c], z-large-PAD)
        high = np.minimum(H[c], z+large+PAD)
        L[c] = np.where(low>z-small+PAD,np.maximum(low,z+small-PAD),low)
        H[c] = np.where(high<z+small-PAD,np.minimum(high,z-small+PAD),high)
        for group,step in ((range(c+1,n-1),1),(range(c-1,0,-1),-1)):
            for i in group:
                j = i-step
                l = A[i]*(L[j]-C[j])
                h = A[i]*(H[j]-C[j])
                L[i] = np.maximum(L[i],C[i]+np.minimum(l,h)+D[i]-PAD)
                H[i] = np.minimum(H[i],C[i]+np.maximum(l,h)+E[i]+PAD)
        ok = (q1>=0)&(L<=H).all(axis=0)
        tag = tag[ok]
        L, H = L[:,ok].copy(), H[:,ok].copy()
    return tag, L.T, H.T


def window_box(words, c, path, base_lo, base_hi, depth=0, tol=0.0):
    """enclosure [lo, hi] of x at position c for every orbit whose code contains the word (row of words); lo > hi: no orbit.
    Intersect all shifted orbit boxes before applying the contractors."""
    n = words.shape[1]
    m = base_lo.shape[1]
    L, H = np.full(words.shape, -M), np.full(words.shape, M)
    assert path.shape == (len(words), n - m + 1)
    for j in range(path.shape[1]):
        L[:,j:j+m] = np.maximum(L[:,j:j+m], base_lo[path[:,j]])
        H[:,j:j+m] = np.minimum(H[:,j:j+m], base_hi[path[:,j]])
    tag = np.flatnonzero((L<=H).all(axis=1))
    tag, L, H = propagate(tag, L[tag], H[tag], 2)
    tag, L, H = propagate(*eliminate(tag, L, H, rounds=1, sweeps=3), 1)
    tag, L, H = focus(tag, L, H, c, 2)
    if depth:
        tag, L, H = bisect(tag, L, H, rounds=1)
        tag, L, H = propagate(*eliminate(tag, L, H, rounds=2, sweeps=5), 2)
    if depth:
        tag, L, H = focus(tag, L, H, c, 3)
    # Ordered by original word and then by position. Only refine the two
    # extreme pieces in each group. All interior pieces remain in the hull.
    for _ in range(depth):
        if not len(tag):
            break
        sep = tag[1:] != tag[:-1]
        cut = (np.r_[True, sep] | np.r_[sep, True]) & (H[:,c]-L[:,c] > tol)
        if not np.any(cut):
            break
        split = np.flatnonzero(cut)
        x = np.repeat(np.arange(len(tag)), 1+cut)
        where = np.flatnonzero(x[1:] == x[:-1])
        mid = (L[split,c]+H[split,c])/2
        tag, L, H = tag[x], L[x], H[x]
        H[where,c], L[where+1,c] = mid, mid
        sub = np.column_stack((where,where+1)).reshape(-1)
        keep = ~cut[x]
        pos, l, h = propagate(sub, L[sub], H[sub], 1)
        pos, l, h = focus(pos, l, h, c, 2)
        keep[pos] = True
        L[pos], H[pos] = l, h
        tag, L, H = tag[keep], L[keep], H[keep]
    l, h = L[:,c], H[:,c]
    lo, hi = np.full(len(words), np.inf), np.full(len(words), -np.inf)
    np.minimum.at(lo, tag, l)
    np.maximum.at(hi, tag, h)
    return lo, hi


def adjacency(U, V, N):
    o = np.argsort(U, kind="stable")
    p = np.argsort(V, kind="stable")
    return (V[o], np.searchsorted(U[o], np.arange(N + 1))), (U[p], np.searchsorted(V[p], np.arange(N + 1)))


def walks(starts, adj, r):
    """all walks of r steps from each start: (index of the start, the r states visited)"""
    nb, st = adj
    idx, seq, last = np.arange(len(starts)), np.zeros((len(starts), 0), np.int64), starts.copy()
    for _ in range(r):
        cnt = st[last + 1] - st[last]
        rep = np.repeat(np.arange(len(last)), cnt)
        nxt = nb[st[last][rep] + np.arange(len(rep)) - np.repeat(np.cumsum(cnt) - cnt, cnt)]
        idx, seq, last = idx[rep], np.concatenate([seq[rep], nxt[:, None]], 1), nxt
    return idx, seq


def cross(na, nb):
    """for groups of sizes na, nb (laid out as na rows then nb rows from start s), all pairs (i, j): offsets from s"""
    tot = na * nb
    g = np.repeat(np.arange(len(na)), tot)
    loc = np.arange(tot.sum()) - np.repeat(np.cumsum(tot) - tot, tot)
    return g, loc // nb[g], na[g] + loc % nb[g]


def join(ea, ka, xa, eb, kb, xb):
    """all pairs (xa[i], xb[j]) with ea[i] == eb[j] and ka[i] == kb[j]"""
    e, k = np.concatenate([ea, eb]), np.concatenate([ka, kb])
    side, x = np.concatenate([np.zeros(len(ea), int), np.ones(len(eb), int)]), np.concatenate([xa, xb])
    o = np.lexsort((side, k, e))
    e, k, side, x = e[o], k[o], side[o], x[o]
    new = np.concatenate([[True], (e[1:] != e[:-1]) | (k[1:] != k[:-1])])
    gid = np.cumsum(new) - 1
    ng = gid[-1] + 1
    na, nb = np.bincount(gid[side == 0], minlength=ng), np.bincount(gid[side == 1], minlength=ng)
    g, i, j = cross(na, nb)
    s = np.flatnonzero(new)
    return x[s[g] + i], x[s[g] + j]


# ---------------------------------------------------------------------------------------------------------------------
# Step 2b, continued: windows whose lengths follow the overcount (README U4).
# Rigour: Windows.lengthen() lists every extension of a word and joins every pair of words that agree on their overlap,
# Windows.enclose() is window_box(), Windows.drop() removes words without an orbit or without a neighbour.
# No rigour is needed for the choice of the words that get longer: branch_shares(), Windows.weights() and the loop of refine().

RMAX, FMAX = 16, 40                   # longest extension of a word: past, future (only the width of the array below)
NOW = PAST + RMAX                     # column of the present symbol in Windows.word
PAD_SYMBOL = 3                        # marks positions outside the window
FIRST = ((2, 6), (4, 8))              # extra (past, future) symbols of the centres, of the core centres, before the loop
STEP = (1, 2)                         # extra (past, future) symbols per stage for a chosen word
SHARE = 9e-11                          # a word is chosen if its estimated part of the overcount is larger
STAGES = 9
HASH = np.uint64(0x9E3779B97F4A7C15), np.uint64(0xD6E8FEB86659FD93)


class WordRows:
    """References to immutable 77-symbol words after the last lengthening."""

    def __init__(self, data, rows):
        self.data, self.rows = data, rows

    def __getitem__(self, key):
        if isinstance(key, tuple):
            rows, col = key
            return self.data[self.rows[rows], col]
        return self.data[self.rows[key]]


def select_words(word, index):
    if isinstance(word, WordRows):
        return WordRows(word.data, word.rows[index])
    return word[index]


class Windows:
    """States = words around a base word S: R extra symbols before it, F after it. word[:, NOW + t] = symbol at time t."""

    def __init__(self, base, word, S, R, F, L0, L1, U, V, new=None):
        self.base, self.word, self.S, self.R, self.F, self.L0, self.L1, self.U, self.V = base, word, S, R, F, L0, L1, U, V
        self.n = len(S)
        self.new = np.ones(self.n, bool) if new is None else new

    def base_state(self, word, t):
        """the base word of the orbit at time t"""
        W, k, power = self.base[0], self.base[1], self.base[2]
        key = word[:, NOW + t - PAST:NOW + t + FUTURE + 1].astype(np.int64) @ power
        i = np.minimum(np.searchsorted(k, key), len(k) - 1)
        assert (k[i] == key).all()
        return i

    def rows(self, x, f, near=None):
        """f(words, position of now, path of base words, near) for the states x, in blocks of equal lengths"""
        out, kind = None, self.R[x].astype(int) * 64 + self.F[x]
        for q in np.unique(kind):
            idx, r, l = np.flatnonzero(kind == q), int(q) // 64, int(q) % 64
            for i0 in range(0, len(idx), WBLOCK):
                i = idx[i0:i0 + WBLOCK]
                w = self.word[x[i]]
                path = np.stack([self.base_state(w, t) for t in range(-r, l + 1)], 1)
                res = f(w[:, NOW - PAST - r:NOW + FUTURE + l + 1], r + PAST, path, None if near is None else (near[0][i], near[1][i]))
                if out is None:
                    out = [np.empty(len(x), y.dtype) for y in res]
                for y, z in zip(out, res):
                    y[i] = z
        return out

    def enclose(self, x, depth):
        """intersect the enclosures of x_now of the states x with window_box()"""
        if len(x):
            lo, hi = self.rows(x, lambda w, c, path, _: window_box(w, c, path, self.base[3], self.base[4], depth, TOL))
            self.L0[x], self.L1[x] = np.maximum(self.L0[x], lo), np.minimum(self.L1[x], hi)

    def drop(self):
        """remove the words that no orbit has, then the states that lie on no bi-infinite path; returns the kept states"""
        assert not (np.isnan(self.L0).any() or np.isnan(self.L1).any())
        ok = self.L0 <= self.L1
        while True:
            e = ok[self.U] & ok[self.V]
            nk = ok & (np.bincount(self.U[e], minlength=self.n) > 0) & (np.bincount(self.V[e], minlength=self.n) > 0)
            if np.array_equal(nk, ok):
                break
            ok = nk
        new = np.cumsum(ok) - 1
        return Windows(self.base, select_words(self.word, ok), self.S[ok], self.R[ok], self.F[ok], self.L0[ok], self.L1[ok],
                       new[self.U[e]], new[self.V[e]], self.new[ok]), ok

    def lengthen(self, R2, F2):
        """Windows of lengths >= R2, F2 (raised further until R[v] <= R[u] + 1 and F[u] <= F[v] + 1 on every edge u -> v).
        A changed state is replaced by all its extensions along walks of the base graph; an edge u -> v is replaced by the edges
        between all copies of u and v that agree on the symbols both know."""
        U, V, n = self.U, self.V, self.n
        R2, F2 = np.maximum(R2, self.R).astype(np.int64), np.maximum(F2, self.F).astype(np.int64)
        while True:
            e, f = np.flatnonzero(R2[V] > R2[U] + 1), np.flatnonzero(F2[U] > F2[V] + 1)
            if not len(e) and not len(f):
                break
            np.maximum.at(R2, U[e], R2[V[e]] - 1)
            np.maximum.at(F2, V[f], F2[U[f]] - 1)
        assert R2.max() <= RMAX and F2.max() <= FMAX
        dr, df = R2 - self.R, F2 - self.F
        x = np.flatnonzero((dr > 0) | (df > 0))
        W, succ, pred = self.base[0], self.base[5], self.base[6]
        parent, word = [], []
        kind = ((dr[x] * 64 + df[x]) * 64 + self.R[x]) * 64 + self.F[x]
        for q in np.unique(kind):
            s, q = x[kind == q], int(q)
            f0, r0, f, r = q % 64, (q >> 6) % 64, (q >> 12) % 64, q >> 18
            w = self.word[s]
            bi, bseq = walks(self.base_state(w, -r0), pred, r)
            fi, fseq = walks(self.base_state(w, f0), succ, f)
            bc, fc = np.bincount(bi, minlength=len(s)), np.bincount(fi, minlength=len(s))
            g, i, j = cross(bc, fc)
            i, j = (np.cumsum(bc) - bc)[g] + i, (np.cumsum(fc) - fc)[g] + j - bc[g]
            w = w[g]
            for t in range(r):
                w[:, NOW - PAST - r0 - 1 - t] = W[bseq[i, t], 0]
            for t in range(f):
                w[:, NOW + FUTURE + f0 + 1 + t] = W[fseq[j, t], -1]
            parent.append(s[g])
            word.append(w)
        if not len(x):
            self.new[:] = False
            return self, np.arange(n)
        parent, word = np.concatenate(parent), np.concatenate(word)
        changed = np.zeros(n, bool)
        changed[x] = True
        same = np.flatnonzero(~changed)
        n0, n1 = len(same), len(parent)
        par = np.concatenate([same, parent])                                  # new state -> old state; the unchanged ones first
        word = np.concatenate([self.word[same], word])
        o = np.argsort(par, kind="stable")
        cnt = np.bincount(par, minlength=n)
        first = np.cumsum(cnt) - cnt
        assert (cnt > 0).all()                                                # every base word has a neighbour on both sides

        def copies(s):
            c = cnt[s]
            e = np.repeat(np.arange(len(s)), c)
            return e, o[first[s][e] + np.arange(len(e)) - np.repeat(np.cumsum(c) - c, c)]

        touched = changed[U] | changed[V]
        number = np.full(n, -1)
        number[same] = np.arange(n0)
        EU, EV = [number[U[~touched]]], [number[V[~touched]]]
        u, v = U[touched], V[touched]
        t0, t1 = 1 - R2[v] - PAST, F2[u] + FUTURE                             # the common symbols, in the time of u

        def overlap(e, c, shift):
            """hash of the common symbols: equal words have equal hashes, a collision could only add an edge"""
            h = np.zeros(len(e), np.uint64)
            lo, hi = t0[e] - shift, t1[e] - shift
            for t in range(int(lo.min()), int(hi.max()) + 1):
                k = np.flatnonzero((lo <= t) & (t <= hi))
                y = word[c[k], NOW + t]
                assert (y != PAD_SYMBOL).all()
                h[k] = h[k] * HASH[1] + (y.astype(np.uint64) + np.uint64(1)) * HASH[0]
            return h

        for i in range(0, len(u), 1 << 18):
            eu, cu = copies(u[i:i + (1 << 18)])
            ev, cv = copies(v[i:i + (1 << 18)])
            p, q = join(eu, overlap(eu + i, cu, 0), cu, ev, overlap(ev + i, cv, 1), cv)
            EU.append(p)
            EV.append(q)
        return Windows(self.base, word, self.S[par], R2[par].astype(np.int8), F2[par].astype(np.int8), self.L0[par], self.L1[par],
                       np.concatenate(EU), np.concatenate(EV), np.arange(n0 + n1) >= n0), par

    def weights(self, weight, left, right, rounds):
        """approximate eigenvectors of the weighted graph and the share of each state in its long closed paths"""
        w = weight[self.V]
        for _ in range(rounds):
            y = np.bincount(self.U, w * right[self.V], self.n)
            right = 0.4 * right + 0.6 * y / y.max()
            y = np.bincount(self.V, w * left[self.U], self.n)
            left = 0.4 * left + 0.6 * y / y.max()
        share = left * right
        return left, right, share / share.sum()


def quadratic(words, c, path, base_lo, base_hi, near):
    """the interval [q0, q1] of (x_now - z)^2 from focus(), for orbits with x_now in near (a pair of bounds or None); also the
    widths of the contributions of the past and of the future, and the interval left for x_now. alive = False: no orbit"""
    n, m, N = words.shape[1], base_lo.shape[1], len(words)
    L, H = np.full(words.shape, -M), np.full(words.shape, M)
    for j in range(path.shape[1]):
        L[:, j:j + m] = np.maximum(L[:, j:j + m], base_lo[path[:, j]])
        H[:, j:j + m] = np.minimum(H[:, j:j + m], base_hi[path[:, j]])
    if near is not None:
        L[:, c], H[:, c] = np.maximum(L[:, c], near[0]), np.minimum(H[:, c], near[1])
    tag = np.flatnonzero((L <= H).all(axis=1))
    tag, L, H = propagate(tag, L[tag], H[tag], 2)
    tag, L, H = propagate(*eliminate(tag, L, H, rounds=1, sweeps=3), 1)
    tag, L, H = focus(tag, L, H, c, 2)
    out = np.full((7, N), np.nan)
    for _ in range(2):
        tag, L, H = propagate(tag, L, H, 1)
        tag, L, H = focus(tag, L, H, c, 2, out)
    alive = np.zeros(N, bool)
    alive[tag] = True
    out[5, tag], out[6, tag] = L[:, c], H[:, c]
    return (alive,) + tuple(out)


def branch_shares(g, x):
    """For the states x: which part of the two branches z +- sqrt(q) lies in the cell of the present symbol. Returns the number
    of branches in the cell (1 or 2), the estimated relative overcount, whether the past is the wider side, whether a branch meets
    an end of the cell, and the width of the interval that contains the branches found (-1: none). An estimate, not used as a bound."""
    test = lambda w, c, path, near: quadratic(w, c, path, g.base[3], g.base[4], near)
    alive, q0, q1, z, past, future, lo, hi = g.rows(x, test)
    W, s = g.base[0], g.S[x]
    now, before = W[s, PAST], W[s, PAST - 1]
    c0, c1 = CELL[before, now, 0], CELL[before, now, 1]
    r0, r1 = np.sqrt(np.maximum(q0, 0)), np.sqrt(np.maximum(q1, 0))
    tip = alive & (q0 < 0)
    share = np.where(tip, q1 / np.maximum(q1 - q0, 1e-300), 1.0)

    def inside(p, q, k=slice(None)):
        return np.clip((np.minimum(q, c1[k]) - np.maximum(p, c0[k])) / np.maximum(q - p, 1e-300), 0, 1)

    ends = ((z - r1, z - r0), (z + r0, z + r1))
    part = [np.where(tip | ((q >= lo - 1e-9) & (p <= hi + 1e-9)), inside(p, q), 0.0) for p, q in ends]
    wide, edge = past > future, ~alive
    for side in (0, 1):                                                       # a branch across an end of the cell: look at it alone
        k = np.flatnonzero(alive & ~tip & (part[side] > 0) & (part[side] < 1))
        if not len(k):
            continue
        near = [(c0, ends[0][1] + 1e-9), (ends[1][0] - 1e-9, c1)][side]
        near = near[0][k], near[1][k]
        for _ in range(2):
            al, p0, p1, y, pa, fu, l, h = g.rows(x[k], test, near)
            near = np.where(al, l, near[0]), np.where(al, h, near[1])
        p0, p1 = np.sqrt(np.maximum(p0, 0)), np.sqrt(np.maximum(p1, 0))
        f = inside(y + p0, y + p1, k) if side else inside(y - p1, y - p0, k)
        part[side][k] = np.where(al, np.where(np.isfinite(f), f, 1.0), 0.0)
        wide[k] = np.where(al, pa > fu, wide[k])
        edge[k] = True
    count = np.where((now == 1) & (part[0] > 0) & (part[1] > 0), 2.0, 1.0)
    over = np.where(alive, np.clip(1 - (part[0] + part[1]) * share / count, 0, 1), 1.0)
    lo, hi = np.where(part[0] > 0, lo, np.maximum(lo, z + r0)), np.where(part[1] > 0, hi, np.minimum(hi, z - r0))
    width = np.where(alive & ((part[0] > 0) | (part[1] > 0)), hi - lo, -1.0)
    return count, np.where(np.isfinite(over), over, 0.0), wide, edge, width


def refine(W, U, V, I0, I1, base_lo, base_hi):
    """Longer windows near the fold. Start with FIRST; then repeat: estimate for every word near a cell of the fold how much of its
    weight in the spectral radius belongs to no orbit, and lengthen the words with the largest such parts."""
    N = len(W)
    power = 3 ** np.arange(PAST + FUTURE, -1, -1, dtype=np.int64)
    k = W.astype(np.int64) @ power
    assert (np.diff(k) > 0).all()
    base = (W, k, power, base_lo, base_hi) + adjacency(U, V, N)
    word = np.full((N, NOW + 1 + FUTURE + FMAX), PAD_SYMBOL, np.int8)
    word[:, NOW - PAST:NOW + FUTURE + 1] = W
    zero = np.zeros(N, np.int8)
    g = Windows(base, word, np.arange(N), zero, zero.copy(), I0.copy(), I1.copy(), U, V)
    centre = (I0 < NEAR[1]) & (I1 > NEAR[0])
    p = W[:, PAST - 1]
    core = centre & (I0 < CELL[p, 1, 1] + 0.002) & (I1 > CELL[p, 1, 0] - 0.002)
    R2, F2 = [np.where(core, FIRST[1][i], np.where(centre, FIRST[0][i], 0)) for i in (0, 1)]
    g, _ = g.lengthen(R2, F2)
    g.enclose(np.flatnonzero(g.R + g.F > 0), 0)
    g, _ = g.drop()
    log("windows: centres", int(centre.sum()), "| core", int(core.sum()), "| states", g.n, "| edges", len(g.U))
    g.new[:] = True
    count, over, wide, left, right = np.ones(g.n), np.zeros(g.n), np.zeros(g.n, bool), np.ones(g.n), np.ones(g.n)
    for stage in range(STAGES):
        x = np.flatnonzero(g.new & core[g.S])
        if len(x):
            count[x], over[x], wide[x], edge, width = branch_shares(g, x)
            loose = g.L1[x] - g.L0[x] > width + 1e-4
            g.enclose(x[edge | loose], DEPTH)                                 # cut x_now into pieces
            loose = g.L1[x] - g.L0[x] > width + 1e-4                          # still loose: the certificate would count 2
            y = x[loose & (g.base[0][g.S[x], PAST] == 1) & (count[x] == 1)]
            count[y], over[y] = 2, 0.5
        g, ok = g.drop()
        count, over, wide, left, right = [y[ok] for y in (count, over, wide, left, right)]
        left, right, share = g.weights(count, left, right, 65 if stage else 160)
        # A nearby second C will be tested jointly. Spend fewer extensions here.
        watch = (over > 0) & (share > 0)
        nearby = np.zeros(g.n, bool)
        nearby[watch] = np.any(g.word[watch, NOW + 1:NOW + 11] == 1, axis=1)
        x = np.flatnonzero(share * over > np.where(nearby, 1e-8, SHARE))
        log("  stage", stage, "| states", g.n, "| edges", len(g.U), "| overcount %.2e" % (share * over).sum(), "| lengthen", len(x))
        if not len(x) or stage == STAGES - 1:
            return pair_folds(g, watch, core)
        R2, F2 = g.R.astype(int), g.F.astype(int)
        back = wide[x] & (R2[x] + STEP[0] <= RMAX)
        R2[x[back]] += STEP[0]
        F2[x[~back]] = np.minimum(F2[x[~back]] + STEP[1], FMAX)
        g, par = g.lengthen(R2, F2)
        count, over, wide, left, right = [y[par] for y in (count, over, wide, left, right)]
        g.enclose(np.flatnonzero(g.new), 0)


# A second encounter with the fold
# --------------------------------
# Every decision to refine can be heuristic. What matters for the upper
# bound is that every periodic orbit still has a closed walk of its own
# period. The last multiplicity check uses the final graph only.

def separated_copies(g):
    """Split some central vertices at a *certified* gap in the possible x values.
    Keep both pieces, with all Cartesian products of the old edges."""
    x = np.flatnonzero((g.word[:, NOW] == 1) & (g.L1 - g.L0 > 1e-4))

    def test(w, c, path, near):
        alive, q0, _, z, _, _, lo, hi = quadratic(w, c, path, g.base[3], g.base[4], near)
        return alive, q0, z, lo, hi

    if not len(x):
        return g, np.arange(g.n)
    alive, q0, z, lo, hi = g.rows(x, test, (g.L0[x], g.L1[x]))
    keep = alive & (q0 > 0.004**2) & (lo < z) & (z < hi)
    split = x[keep]
    gap = np.sqrt(q0[keep]) - PAD
    left, right = z[keep] - gap + PAD, z[keep] + gap - PAD
    assert (left >= lo[keep]).all() and (hi[keep] >= right).all() and (left < right).all()

    old = np.arange(g.n)
    par = np.concatenate((old, split))
    second = old.copy()
    second[split] = g.n + np.arange(len(split))
    u, v = g.U, g.V
    e = second[u] != u
    u, v = np.r_[u, second[u[e]]], np.r_[v, v[e]]
    e = second[v] != v
    u, v = np.r_[u, u[e]], np.r_[v, second[v[e]]]
    low, high = g.L0[par], g.L1[par]
    high[split] = np.minimum(high[split], left)
    low[g.n:] = np.maximum(low[g.n:], right)
    log("central gaps certified", len(split))
    return Windows(g.base, g.word[par], g.S[par], g.R[par], g.F[par], low, high, u, v), par


def pairs_with(x, p):
    """All (i,j) with x[i] == p[j]. p is sorted and every x[i] occurs."""
    first = np.searchsorted(p, x)
    size = np.searchsorted(p, x, side="right") - first
    assert (size > 0).all()
    i = np.repeat(np.arange(len(x)), size)
    return i, np.arange(len(i)) + (first - np.cumsum(size) + size)[i]


def carry_forward_coordinate(g, d):
    """At u with d[u]>0 remember a label of the vertex visited d[u] steps later.

    For d=1 group the successors by their label. For d>1 group their
    previously constructed copies by the label they remember. Each group
    carries the hull of the terminal intervals it represents. A label
    has no numerical significance in the proof.
    """
    u, v = g.U, g.V
    assert (d >= 0).all() and d.max() > 0
    assert (d[v[d[u] > 1]] == d[u[d[u] > 1]] - 1).all()
    parent = [np.flatnonzero(d == 0)]
    lo, hi = [np.full(len(parent[0]), -M)], [np.full(len(parent[0]), M)]
    src, dst = [], []
    offset = len(parent[0])
    for k in range(1, int(d.max()) + 1):
        e = np.flatnonzero(d[u] == k)
        assert len(e)
        if k == 1:
            a, b1 = u[e], v[e]
            # One deterministic label per terminal. The midpoint is only a way of grouping.
            L, H = g.L0[b1], g.L1[b1]
            label = np.floor(((L + H) / 2 + M) / 0.0015).astype(np.int64)
        else:
            i, j = pairs_with(v[e], parent[-1])
            a, b1 = u[e[i]], offset - len(parent[-1]) + j
            label = previous[j]
            L, H = lo[-1][j], hi[-1][j]
        assert ((0 <= label) & (label < (1 << 20))).all() and g.n < 2**40
        _, first, group = np.unique((a << 20) + label, return_index=True, return_inverse=True)
        p = a[first]
        assert np.array_equal(p[group], a)
        assert (np.diff(p) >= 0).all()
        parent.append(p)
        previous = label[first]
        assert np.array_equal(previous[group], label)
        lo.append(emin(group, L, len(p)))
        hi.append(emax(group, H, len(p)))
        if k == 1:
            # At the terminal the label has served its purpose. That vertex
            # may itself need to remember another label, so defer this join.
            one_src, one_dst = group + offset, b1
        else:
            src.append(group + offset)
            dst.append(b1)
        offset += len(p)

    # Every edge from a row with d=0 or d=1 goes to ALL copies of its target.
    zero = d[u] == 0
    idx = np.full(g.n, -1)
    idx[parent[0]] = np.arange(len(parent[0]))
    free_src = np.r_[idx[u[zero]], one_src]
    free_dst = np.r_[v[zero], one_dst]
    par = np.concatenate(parent)
    order = np.argsort(par, kind="stable")
    assert np.array_equal(np.unique(par), np.arange(g.n))
    i, j = pairs_with(free_dst, par[order])
    src.append(free_src[i])
    dst.append(order[j])
    h = Windows(g.base, g.word[par], g.S[par], g.R[par], g.F[par], g.L0[par], g.L1[par],
                np.concatenate(src), np.concatenate(dst))
    return h, par, np.concatenate(lo), np.concatenate(hi)


def joint_boxes(g, x):
    """Intersection of all available shifted base boxes for a block of windows.
    Unspecified tails out to the common length get the universal orbit bound."""
    r, f = int(g.R[x].max()), int(g.F[x].max())
    c, m = r + PAST, PAST + 1 + FUTURE
    L = np.full((len(x), m + r + f), -M)
    H = np.full_like(L, M)
    for t in range(-r, f + 1):
        i = np.flatnonzero((g.R[x] >= -t) & (g.F[x] >= t))
        if not len(i):
            continue
        v = g.base_state(g.word[x[i]], t)
        sl = slice(t + r, t + r + m)
        L[i, sl] = np.maximum(L[i, sl], g.base[3][v])
        H[i, sl] = np.minimum(H[i, sl], g.base[4][v])
    L[:, c] = np.maximum(L[:, c], g.L0[x])
    H[:, c] = np.minimum(H[:, c], g.L1[x])
    return L, H, c


def pair_folds(g, watch, core):
    """Mark paths between successive central visits, and test the two coordinates jointly."""
    g, parent = separated_copies(g)
    lag = 23
    w = g.word[:, NOW + 1:NOW + 1 + lag]
    dist = np.argmax(w == 1, axis=1) + 1
    found = w[np.arange(g.n), dist - 1] == 1
    chosen = found & (watch[parent] | (core[g.S] & (((g.R >= 4) & (g.F >= 11)) | (dist <= 10))))
    if not chosen.any():
        return g
    d = np.where(chosen, dist, 0).astype(np.int8)
    for k in range(int(d.max()), 1, -1):
        v = g.V[d[g.U] == k]
        assert ((d[v] == 0) | (d[v] == k - 1)).all()
        d[v] = k - 1
    assert (g.word[g.V[d[g.U] == 1], NOW] == 1).all()
    h, par, low, high = carry_forward_coordinate(g, d)
    x = np.flatnonzero(chosen[par])
    for i in range(0, len(x), WBLOCK):
        s = x[i:i + WBLOCK]
        L, H, c = joint_boxes(h, s)
        column = c + d[par[s]].astype(np.int64)
        cell = np.arange(len(s)), column
        L[cell] = np.maximum(L[cell], low[s])
        H[cell] = np.minimum(H[cell], high[s])
        tag = np.flatnonzero((L <= H).all(1))
        tag, L, H = propagate(tag, L[tag], H[tag], 2)
        for sweeps in (3, 4):
            tag, L, H = propagate(*eliminate(tag, L, H, rounds=1, sweeps=sweeps), 1)
            tag, L, H = focus(tag, L, H, c, 3)
        h.L0[s], h.L1[s] = np.inf, -np.inf
        h.L0[s[tag]], h.L1[s[tag]] = L[:, c], H[:, c]
    log("joint tests", len(x), "| impossible", int((h.L0[x] > h.L1[x]).sum()))
    return h.drop()[0]


# Conditioning by graph paths. These operations only need to retain
# one closed walk for each true periodic point, for each period n.

def reach_hulls(g, x, u, v, seq, L, H):
    """Use only the vertices needed for the requested projection.
    Layer i contains vertices at shortest directed distance i from x.
    """
    if len(x) == 0 or len(seq) == 0:
        return
    degree = np.bincount(u, minlength=g.n)
    assert (degree > 0).all()
    begin = np.cumsum(degree) - degree
    dest = v[np.argsort(u, kind="stable")]
    seen = np.zeros(g.n, bool)
    seen[x] = True
    layer = np.unique(x)
    levels = [layer]
    targets = []
    sizes = [len(layer)]
    edges = [0]
    for _ in seq:
        count = degree[layer]
        start = begin[layer] - (np.cumsum(count) - count)
        y = dest[np.repeat(start, count) + np.arange(count.sum())]
        targets.append(y)
        edges.append(edges[-1] + len(y))
        layer = np.unique(y[~seen[y]])
        seen[layer] = True
        levels.append(layer)
        sizes.append(sizes[-1] + len(layer))
    del seen, dest, begin
    s = np.concatenate(levels)
    del levels
    index = np.full(g.n, -1, dtype=np.int32)
    assert g.n < 2**31
    index[s] = np.arange(len(s), dtype=np.int32)
    root = index[x]
    y = index[np.concatenate(targets)]
    assert (y >= 0).all()
    del targets, index
    ends = np.cumsum(degree[s])
    start = ends - degree[s]
    low, high = g.L0[s], g.L1[s]
    for j, k in zip(seq, reversed(range(len(seq)))):
        n, m = sizes[k], edges[k + 1]
        assert n == 0 or ends[n-1] == m
        low = np.minimum.reduceat(low[y[:m]], start[:n])
        high = np.maximum.reduceat(high[y[:m]], start[:n])
        L[j], H[j] = low[root], high[root]


def projections(g, x, r, f):
    """For each x, enclose the coordinate at times -r,...,f by all reachable intervals."""
    L = np.full((r + 1 + f, len(x)), -M)
    H = np.full_like(L, M)
    L[r], H[r] = g.L0[x], g.L1[x]
    for u, v, seq in ((g.U, g.V, range(r + 1, r + f + 1)), (g.V, g.U, range(r - 1, -1, -1))):
        reach_hulls(g, x, u, v, seq, L, H)
    L = np.ascontiguousarray(L.T)
    H = np.ascontiguousarray(H.T)
    return L, H


def contract_boxes(tag, lo, hi, c, repeats=2, out=None):
    """Contract independent rows. The tags identify their original vertices."""
    tag, lo, hi = propagate(tag, lo, hi, 2)
    for _ in range(repeats):
        tag, lo, hi = propagate(*eliminate(tag, lo, hi, rounds=1, sweeps=4), 1)
        tag, lo, hi = focus(tag, lo, hi, c, 3, out)
    return tag, lo, hi


def partition_boxes(tag, lo, hi, c, column, parts):
    """Split one coordinate per row into consecutive closed pieces.
    Retain the hull of all surviving children in each coordinate.
    """
    if not len(tag):
        return tag, lo, hi
    row = np.repeat(np.arange(len(tag)), parts)
    col = np.repeat(column, parts)
    k = np.tile(np.arange(parts), len(tag))
    slot = np.arange(len(row)), col
    l, h = lo[row], hi[row]
    x, y = l[slot], h[slot]
    step = (y - x) / parts
    l[slot] = np.where(k == 0, x, x + k * step)
    h[slot] = np.where(k == parts - 1, y, x + (k + 1) * step)
    valid = (l <= h).all(axis=1)
    sub, l, h = contract_boxes(row[valid], l[valid], h[valid], c)
    L, H = np.full_like(lo, np.inf), np.full_like(hi, -np.inf)
    np.minimum.at(L, sub, l)
    np.maximum.at(H, sub, h)
    keep = (L <= H).all(axis=1)
    return tag[keep], L[keep], H[keep]


def tighten_paths(g, x, c, future, parts=0):
    """Intersect the projection with all overlapping base boxes. Contract and discard empty rows."""
    L, H = projections(g, x, c, future)
    # First five fields are heuristics only. The last two store rigorous bounds.
    out = np.full((7, len(x)), np.nan)
    out[5], out[6] = np.inf, -np.inf
    block = 640 if parts else WBLOCK
    for i in range(0, len(x), block):
        s = x[i:i + block]
        lo, hi = L[i:i + block], H[i:i + block]
        left, right, c0 = joint_boxes(g, s)
        a0, a1 = min(c0, c), min(left.shape[1] - c0, lo.shape[1] - c)
        sl, sl0 = slice(c - a0, c + a1), slice(c0 - a0, c0 + a1)
        lo[:, sl] = np.maximum(lo[:, sl], left[:, sl0])
        hi[:, sl] = np.minimum(hi[:, sl], right[:, sl0])
        t = np.flatnonzero((lo <= hi).all(1))
        tag, lo, hi = contract_boxes(i + t, lo[t], hi[t], c, out=out)
        if parts and len(tag):
            # Cut first at the widest of the next 18 coordinates,
            # then at the present coordinate. Both tests retain hulls.
            col = c + 1 + np.argmax((hi - lo)[:, c+1:c+19], axis=1)
            tag, lo, hi = partition_boxes(tag, lo, hi, c, col, parts)
            col = np.full(len(tag), c)
            tag, lo, hi = partition_boxes(tag, lo, hi, c, col, parts)
            tag, lo, hi = contract_boxes(tag, lo, hi, c, 1, out)
        out[5, tag], out[6, tag] = lo[:, c], hi[:, c]
    del L, H
    g.L0[x], g.L1[x] = out[5], out[6]
    h, ok = g.drop()
    keep = ok[x]
    log("path tests", len(x), "| removed", g.n - h.n, "| left", h.n, "states and", len(h.U), "edges")
    return h, (np.cumsum(ok) - 1)[x[keep]], out[:5, keep], keep


def split_arcs(g, x, backward, bins, lag=24, ordinary=False, launch=None):
    """Remember the group of an edge taken at an upcoming branch.
    Work in the reversed graph for a split by past edges.
    """
    u, v = (g.V, g.U) if backward else (g.U, g.V)
    degree = np.bincount(u, minlength=g.n)
    assert (degree > 0).all()
    # follow is read only at vertices with exactly one outgoing edge.
    follow = np.empty(g.n, np.int64)
    follow[u] = v
    active = np.zeros(g.n, bool)
    cur = x if launch is None else launch
    for _ in range(lag + 1):
        active[cur] = True
        cur = follow[cur[degree[cur] == 1]]
        if not len(cur):
            break

    forced = np.flatnonzero(active & (degree == 1))
    count = np.where(active, np.minimum(degree, bins), 1)
    for _ in range(lag + 1):
        z = count[follow[forced]]
        if np.array_equal(count[forced], z):
            break
        count[forced] = z
    copied = np.flatnonzero((count > 1) & (degree == 1))
    assert np.array_equal(count[copied], count[follow[copied]])

    # At split branches partition all outgoing edges into groups by rank.
    # This sorting key can be arbitrary. No edge is deleted.
    mark = np.zeros(g.n, bool)
    mark[x] = True
    bypass = ordinary & (count > 1) & ~mark
    size = count + bypass
    first = np.cumsum(size) - size
    start = first[u]
    e = np.flatnonzero((count[u] > 1) & (degree[u] > 1))
    if len(e):
        z = g.L0[v[e]] + g.L1[v[e]]
        e = e[np.lexsort((z, u[e]))]
        a = u[e]
        origin = np.r_[0, np.flatnonzero(a[1:] != a[:-1]) + 1]
        rank = np.arange(len(e)) - np.repeat(origin, degree[a[origin]])
        group = rank * count[a] // degree[a]
        assert ((0 <= group) & (group < count[a])).all()
        start[e] += group

        del z, a, origin, rank, group
    del forced, copied, follow, active, cur

    # At split vertices outside x keep an additional ordinary copy.
    # An incoming edge uses the ordinary copy if it can, unless it must
    # propagate a group through a nonbranching segment.
    stay = (count[u] > 1) & (degree[u] == 1)
    num = np.where(bypass[v] & ~stay, 1, count[v])
    idx = np.repeat(np.arange(len(u)), num)
    group = np.arange(len(idx)) - (np.cumsum(num) - num)[idx]
    dst = first[v[idx]] + group + np.where(bypass[v[idx]] & ~stay[idx], count[v[idx]], 0)
    src = start[idx] + np.where(stay[idx], group, 0)
    del idx, group, stay, start
    # From each ordinary copy take every old edge. Its target is an
    # ordinary copy if present, or all copies of a marked target.
    e = np.flatnonzero(bypass[u])
    num = np.where(mark[v[e]], count[v[e]], 1)
    idx = np.repeat(np.arange(len(e)), num)
    group = np.arange(len(idx)) - (np.cumsum(num) - num)[idx]
    i, j = u[e[idx]], v[e[idx]]
    src = np.concatenate((src, first[i] + count[i]))
    dst = np.concatenate((dst, first[j] + group + np.where(bypass[j], count[j], 0)))
    if backward:
        src, dst = dst, src
    del first, e, num, idx, group, i, j, degree
    par = np.repeat(np.arange(g.n), size)
    h = Windows(g.base, select_words(g.word, par), g.S[par], g.R[par], g.F[par], g.L0[par], g.L1[par], src, dst)
    y = np.flatnonzero(mark[par])
    if not ordinary:
        return h, y, par[y], count[par[y]]
    del src, dst, size, mark, bypass
    h, alive = h.drop()
    y = y[alive[y]]
    return h, (np.cumsum(alive)-1)[y], par[y], count[par[y]]


def branch_candidates(g, x, estimate, limit):
    """Heuristic. A quadratic branch may meet a cut between two cells."""
    q0, q1, z = estimate[:3]
    now, prev = g.word[x, NOW], g.word[x, NOW - 1]
    r0, r1 = np.sqrt(q0.clip(0)), np.sqrt(q1.clip(0))
    c0, c1 = CELL[prev, now, 0], CELL[prev, now, 1]
    hit = q0 < 0
    for a0, a1 in ((z - r1, z - r0), (z + r0, z + r1)):
        meets = (g.L1[x] >= a0 - 1e-10) & (g.L0[x] <= a1 + 1e-10)
        hit |= meets & (((a0 < c0) & (a1 > c0)) | ((a0 < c1) & (a1 > c1)))
    return hit & (g.F[x] <= limit)


def near_cuts(g, margin, width):
    """Choose rows near the fold or a shared cell endpoint. Any subsets would be valid."""
    last = g.word[:, NOW - 1]
    c0, c1 = CELL[last, 1, 0], CELL[last, 1, 1]
    near = np.minimum(np.abs(g.L0 - c1), np.abs(g.L1 - c0)) < margin
    near |= np.minimum(np.abs(g.L1 - c1), np.abs(g.L0 - c0)) < margin
    near |= (g.word[:, NOW] == 1) & ((g.L1 - g.L0 > width) | ((g.R >= 5) & (g.F >= 11)))
    return np.flatnonzero(near)


def priority(g, x, estimate):
    """Heuristic estimate of the fraction of path weight to gain by splitting each row."""
    q0, q1, z = estimate[:3]
    lo, hi = g.L0[x], g.L1[x]
    now, prev = g.word[x, NOW], g.word[x, NOW - 1]
    c0, c1 = CELL[prev, now, 0], CELL[prev, now, 1]

    def fraction(l, h):
        length = np.minimum(h, c1) - np.maximum(l, c0)
        return np.clip(length / np.maximum(h - l, 1e-300), 0, 1)

    r0, r1 = np.sqrt(q0.clip(0)), np.sqrt(q1.clip(0))
    tip = q0 < 0
    guess = np.zeros(g.n, bool)
    guess[x] = tip | ((lo < z) & (hi > z))
    left = np.where((lo <= z - r0 + 1e-10) | tip, fraction(z - r1, z - r0), 0)
    right = np.where((hi >= z + r0 - 1e-10) | tip, fraction(z + r0, z + r1), 0)
    part = np.where(tip, q1 / np.maximum(q1 - q0, 1e-300), 1.)
    loss = np.clip(1 - (left + right) * part / (1 + guess[x]), 0, 1)
    _, _, share = g.weights(1 + guess, np.ones(g.n), np.ones(g.n), 66)
    return loss, share[x]


def focus_cuts(g):
    """Select rows near shared cuts or inside the central cell."""
    last = g.word[:, NOW-1]
    lo, hi = CELL[last, 1].T
    dist = np.minimum.reduce([abs(g.L0-lo), abs(g.L0-hi), abs(g.L1-lo), abs(g.L1-hi)])
    width = g.L1 - g.L0
    boundary = (dist < 1e-8) & (width > 1e-11) & (width < 0.0005)
    central = (g.word[:, NOW] == 1) & (width > 1e-07) & (width < 0.003)
    return np.flatnonzero(boundary | central)


def path_refinement(g):
    g.word = WordRows(g.word, np.arange(g.n))
    x = near_cuts(g, 0.0004, 0.001)
    g, x, estimate, _ = tighten_paths(g, x, 18, 45)
    for backward, bins in ((False, 8), (True, 4), (False, 8), (True, 4), (False, 4)):
        s = x[branch_candidates(g, x, estimate, 21)]
        if not len(s):
            break
        g, x, _, _ = split_arcs(g, s, backward, bins)
        g, x, estimate, _ = tighten_paths(g, x, 18, 44)

    # Reconsider the remaining boundary cases on a slightly longer segment.
    g, x, estimate, _ = tighten_paths(g, near_cuts(g, 0.0006, 0.0001), 19, 48)
    loss, share = priority(g, x, estimate)
    take = loss * share > 3e-12
    x, estimate, share = x[take], estimate[:, take], share[take]
    for backward, bins in ((False, 8), (True, 4), (False, 6), (True, 4), (False, 4)):
        take = branch_candidates(g, x, estimate, FMAX) & (share > 1e-12)
        if not take.any():
            break
        weight = np.zeros(g.n)
        weight[x] = share
        g, x, parent, degree = split_arcs(g, x[take], backward, bins, 36)
        g, x, estimate, keep = tighten_paths(g, x, 19, 48)
        share = (weight[parent] / degree)[keep]

    # Resolve the residual ambiguity near a cell boundary or fold.
    # An unmarked vertex can retain an ordinary copy here. This lets
    # us condition selected paths without splitting all paths nearby.
    for stage in range(2):
        if stage == 0:
            x = near_cuts(g, 0.001, 0.00005)
            threshold, gap, steps, future_bins, past_bins, factor = 4e-14, 4e-14, 6, 6, 4, 0.65
        else:
            x = focus_cuts(g)
            threshold, gap, steps, future_bins, past_bins, factor = 3.5e-15, 9e-15, 5, 3, 3, 0.82
        g, x, estimate, _ = tighten_paths(g, x, 22, 52)
        loss, share = priority(g, x, estimate)
        take = loss*share > threshold
        x, estimate, share = x[take], estimate[:, take], share[take]
        if stage == 1:
            g, x, estimate, keep = tighten_paths(g, x, 22, 52, parts=4)
            share = share[keep]
        for k in range(steps):
            backward = k % 2 == 1
            take = branch_candidates(g, x, estimate, FMAX) & (share > gap)
            if not take.any():
                break
            # The last two projection estimates indicate how much each
            # tail contributes to uncertainty at the fold. Use this to
            # choose starting rows for a split in the current direction.
            past, future = estimate[3], estimate[4]
            large = (past >= factor*future) if backward else (future >= factor*past)
            launch = x[take & large]
            if not len(launch):
                continue
            weight = np.zeros(g.n)
            weight[x] = share
            bins = past_bins if backward else future_bins
            g, x, parent, degree = split_arcs(g, x[take], backward, bins, 46, True, launch)
            g, x, estimate, keep = tighten_paths(g, x, 22, 52)
            share = (weight[parent] / degree)[keep]
    return g


def upper_bound():
    """Part U: proves h <= u and returns u as a decimal string (rounded up)"""
    W, U, V, I0, I1, base_lo, base_hi = graph()
    log("graph: words of length", W.shape[1], "| states", len(W), "| edges", len(U), "| widest enclosure %.4f" % (I1 - I0).max())
    g = path_refinement(refine(W, U, V, I0, I1, base_lo, base_hi))
    del W, base_lo, base_hi
    U, V, I0, I1 = g.U, g.V, g.L0, g.L1
    log("refined near the fold: longest window", PAST + int(g.R.max()), "past,", FUTURE + int(g.F.max()), "future | states", g.n, "| edges", len(U))
    del g
    cert = Certificate(U, V, I0, I1)
    log("widest", max(I1-I0))
    outer = cert.search()
    log("search: critical states", int(cert.crit.sum()), "after", outer, "rounds | largest radius %.4f" % cert.v.max())
    assert ((-M <= I0) & (I0 <= I1) & (I1 <= M)).all()
    assert (np.abs(cert.mu) <= 1.2).all() and (np.abs(cert.s) <= 1.2).all()
    assert np.isfinite(cert.v).all() and np.all((0 < cert.v) & (cert.v <= 1))
    cert.verify()
    log("certificate verified")
    lam = radius(U, V, np.where(cert.crit, 2, 1))
    iv.prec = 100
    top = iv.log(iv.mpf(lam.numerator) / iv.mpf(lam.denominator))             # an interval that contains log(lambda)
    units = int(float(mp.mpf(top.b)) * 10**12) + 1
    assert (iv.mpf(units) / 10**12 > top) is True
    result = f"0.{units:012d}"
    assert Fraction(result) == Fraction(units, 10**12)
    assert rational_log(lam)[1] < Fraction(result)
    log("exact ratio", str(lam), "| spectral radius <=", float(lam), "| h <=", result)
    return result


# =====================================================================================================================


# Part L: lower bound by covering relations of h-sets (README part L)
# =====================================================================================================================

def lower_bound():
    import time, hashlib
    from fractions import Fraction
    import numpy as np
    import mpmath

    T0 = time.time()

    def say(*a):
        print('[lower]', *a, flush=True)

    # =====================================================================================
    # Part 1. Interval primitives and the chart, covering and side tests (README L1, L3).
    # =====================================================================================
    INF = np.inf
    # Round the basic operations to nearest in binary64, then move
    # each endpoint outward by at least one representable step. The
    # guard exceeds half the spacing to either neighbor, including at
    # zero and powers of two. See the proof in L3.
    def pad(x):
        return np.abs(x)*(9.0 * 2.0**-56) + 2.0**-1022

    def dn(x): return x - pad(x)
    def up(x): return x + pad(x)

    class I:
        __slots__ = ('lo', 'hi')
        def __init__(s, lo, hi=None):
            s.lo = np.asarray(lo, dtype=np.float64)
            s.hi = s.lo if hi is None else np.asarray(hi, dtype=np.float64)
        def __add__(s, o):
            o = o if isinstance(o, I) else I(o)
            return I(dn(s.lo + o.lo), up(s.hi + o.hi))
        __radd__ = __add__
        def __neg__(s): return I(-s.hi, -s.lo)
        def __sub__(s, o):
            o = o if isinstance(o, I) else I(o)
            return I(dn(s.lo - o.hi), up(s.hi - o.lo))
        def __mul__(s, o):
            o = o if isinstance(o, I) else I(o)
            p0 = s.lo*o.lo; p1 = s.lo*o.hi; p2 = s.hi*o.lo; p3 = s.hi*o.hi
            lo = np.minimum(np.minimum(p0, p1), np.minimum(p2, p3))
            hi = np.maximum(np.maximum(p0, p1), np.maximum(p2, p3))
            return I(dn(lo), up(hi))
        __rmul__ = __mul__
        def sqr(s):
            l2 = s.lo*s.lo; h2 = s.hi*s.hi
            lo = np.where((s.lo <= 0) & (s.hi >= 0), 0.0, np.minimum(l2, h2))
            return I(np.maximum(dn(lo), 0.0), up(np.maximum(l2, h2)))
        def recip(s):
            if not np.all((s.lo > 0) | (s.hi < 0)):
                raise SystemExit('FAIL: division by an interval containing 0')
            return I(dn(1.0/s.hi), up(1.0/s.lo))
        def __getitem__(s, k): return I(s.lo[k], s.hi[k])

    # a = 7/5 and b = 3/10 are not binary64 numbers: enclose them.
    A_ = I(dn(np.float64(1.4)), up(np.float64(1.4)))
    B_ = I(dn(np.float64(0.3)), up(np.float64(0.3)))
    if not (Fraction(float(A_.lo)) < Fraction(7, 5) < Fraction(float(A_.hi))
            and Fraction(float(B_.lo)) < Fraction(3, 10) < Fraction(float(B_.hi))):
        raise SystemExit('FAIL: constants')

    # h-sets.  Set number k is the parallelogram
    #     N_k = { c_k + al * u_k + be * s_k :  lo_k <= al <= hi_k,  |be| <= B_k }
    # with exact binary64 data c, u, s, lo, hi, B (s is computed by a fixed deterministic
    # recipe; any values would do, the checks are made on the values used).
    def stable_dirs(cx, cy):
        """Approximate stable directions at the centres (non-rigorous, only defines the sets)."""
        a, b = 1.4, 0.3
        zx = cx.copy(); zy = cy.copy(); orb = []
        with np.errstate(all='ignore'):
            for i in range(30):
                orb.append(zx.copy()); zx, zy = 1.0 + zy - a*zx*zx, b*zx
            wx = np.zeros_like(cx); wy = np.ones_like(cx)
            for i in range(29, -1, -1):
                x = orb[i]
                wx, wy = wy/b, wx + 2.0*a*x*wy/b
                nr = np.sqrt(wx*wx + wy*wy); wx = wx/nr; wy = wy/nr
        return wx, wy

    def stable_dirs_ch(cx, cy, ch=32768):
        """stable_dirs, computed in chunks (elementwise, so the result is the same)."""
        sx = np.empty_like(cx); sy = np.empty_like(cy)
        for c0 in range(0, len(cx), ch):
            sx[c0:c0 + ch], sy[c0:c0 + ch] = stable_dirs(cx[c0:c0 + ch], cy[c0:c0 + ch])
        return sx, sy

    def quad_coeffs(cx, cy, ux, uy, sx, sy, ac, cjx, cjy, tux, tuy, tsx, tsy):
        """Enclosures of the coefficients of the target coordinates (al', be') of H(p),
        p = c + (ac + s) u + t sv, as quadratic polynomials in (s, t):
          q = q00 + q10 s + q01 t + q20 s^2 + q11 s t + q02 t^2 ."""
        a, b = A_, B_
        X0 = I(cx) + I(ac)*I(ux)
        UX = I(ux); UY = I(uy); SX = I(sx); SY = I(sy)
        two_a = I(2.0)*a
        dx0 = (I(1.0) + I(cy) + I(ac)*UY) - a*X0.sqr() - I(cjx)
        dx_s = UY - two_a*X0*UX
        dx_t = SY - two_a*X0*SX
        dx_ss = -(a*UX.sqr()); dx_st = -(two_a*UX*SX); dx_tt = -(a*SX.sqr())
        dy0 = b*X0 - I(cjy); dy_s = b*UX; dy_t = b*SX
        TUX = I(tux); TUY = I(tuy); TSX = I(tsx); TSY = I(tsy)
        iD = (TUX*TSY - TUY*TSX).recip()
        al = [(TSY*dx0 - TSX*dy0)*iD, (TSY*dx_s - TSX*dy_s)*iD, (TSY*dx_t - TSX*dy_t)*iD,
              (TSY*dx_ss)*iD, (TSY*dx_st)*iD, (TSY*dx_tt)*iD]
        be = [(TUX*dy0 - TUY*dx0)*iD, (TUX*dy_s - TUY*dx_s)*iD, (TUX*dy_t - TUY*dx_t)*iD,
              (-(TUY*dx_ss))*iD, (-(TUY*dx_st))*iD, (-(TUY*dx_tt))*iD]
        return al, be

    def eval_quad(q, s, t):
        """Enclosure of q(s, t) over the boxes s x t, written around the float midpoint sm of s:
        q = q00 + q10 sm + q20 sm^2 + (q01 + q11 sm) t + q02 t^2 + (s-sm)(q10 + 2 q20 sm + q11 t) + q20 (s-sm)^2."""
        sm = (s.lo + s.hi)*0.5
        SM = I(sm); sig = I(s.lo, s.hi) - SM
        base = q[0] + q[1]*SM + q[3]*SM.sqr() + (q[2] + q[4]*SM)*t + q[5]*t.sqr()
        lin = sig*(q[1] + I(2.0)*q[3]*SM + q[4]*t)
        return base + lin + q[3]*sig.sqr()

    def exact_coeffs(*args):
        """Use rational arithmetic for the coefficients of a few hard edges.
        Convert to binary64 intervals, checking containment with fractions.
        """
        def one(values):
            x, y, ux, uy, sx, sy, m, X, Y, U, V, S, T = (
                Fraction(float(z)) for z in values)
            a, b = Fraction(7, 5), Fraction(3, 10)
            r = x + m*ux
            D = U*T - V*S
            assert D != 0
            c = [1+y+m*uy-a*r*r-X, uy-2*a*r*ux, sy-2*a*r*sx,
                 -a*ux*ux, -2*a*ux*sx, -a*sx*sx]
            d = [b*r-Y, b*ux, b*sx, 0, 0, 0]
            return [(T*u-S*v)/D for u, v in zip(c, d)] + [
                    (U*v-V*u)/D for u, v in zip(c, d)]

        def enclose(column):
            x = np.array([float(c) for c in column])
            lo, hi = np.nextafter(x, -INF), np.nextafter(x, INF)
            assert all(Fraction(float(l)) <= z <= Fraction(float(h))
                       for l, z, h in zip(lo, column, hi))
            return I(lo, hi)

        coeff = [enclose(col) for col in zip(*(one(v) for v in zip(*args)))]
        assert len(coeff) == 12
        return coeff[:6], coeff[6:]

    def check_cover(P, i, j, K=16, exact=False):
        """True where the covering relation N_i => N_j (under H) is verified, by
        (C2) the exit edges al = lo_i and al = hi_i are mapped to opposite sides
             {al' < lo_j} and {al' > hi_j} of N_j, and
        (C1) every point of H(N_i) with lo_j <= al' <= hi_j has |be'| < B_j
             (checked on K pieces covering [lo_i, hi_i])."""
        g = lambda k, idx: P[k][idx]
        ac = (g('lo', i) + g('hi', i))*0.5
        form = exact_coeffs if exact else quad_coeffs
        al, be = form(g('cx', i), g('cy', i), g('ux', i), g('uy', i), g('sx', i), g('sy', i), ac,
                             g('cx', j), g('cy', j), g('ux', j), g('uy', j), g('sx', j), g('sy', j))
        h0 = I(g('lo', i)) - I(ac); h1 = I(g('hi', i)) - I(ac)   # enclose lo-ac, hi-ac
        Bi = g('B', i); T = I(-Bi, Bi)
        loj = g('lo', j); hij = g('hi', j); Bj = g('B', j)
        Lft = eval_quad(al, h0, T); Rgt = eval_quad(al, h1, T)
        ok = ((Lft.hi < loj) & (Rgt.lo > hij)) | ((Lft.lo > hij) & (Rgt.hi < loj))
        s0 = h0.lo; s1 = h1.hi
        for k in range(K):
            a0 = s0 + (s1 - s0)*(k/K); a1 = s0 + (s1 - s0)*((k + 1)/K)
            lo_ = dn(np.minimum(a0, a1)); hi_ = up(np.maximum(a0, a1))
            if k == 0: lo_ = np.minimum(lo_, s0)
            if k == K - 1: hi_ = np.maximum(hi_, s1)
            # consecutive pieces share the same float a1 (then widened), so they cover [s0, s1]
            S = I(lo_, hi_)
            Al = eval_quad(al, S, T); Be = eval_quad(be, S, T)
            if (np.isnan(Al.lo).any() or np.isnan(Al.hi).any()
                    or np.isnan(Be.lo).any() or np.isnan(Be.hi).any()):
                raise SystemExit('FAIL: invalid image interval')
            hit = (Al.hi >= loj) & (Al.lo <= hij)
            ok &= (~hit) | ((Be.lo > -Bj) & (Be.hi < Bj))
        return ok

    # For equal histories the two open sides must be disjoint.
    # sym packs six past bits and the current bit, oldest first.
    # The two linear forms of README L1 include the exact stored
    # displacement DELTA[sym >> 1]. Check them on the entire chart.
    def cI(num, den):
        """Interval enclosing the rational num/den."""
        q = Fraction(num, den); f = np.float64(num/den)
        lo = f if Fraction(float(f)) <= q else dn(f)
        hi = f if Fraction(float(f)) >= q else up(f)
        assert Fraction(float(lo)) <= q <= Fraction(float(hi))
        return I(lo, hi)

    KU = cI(41, 100); CU = cI(182751, 10**6)
    KL = cI(27, 100); CL = cI(72855, 10**6)

    def side_ok_ch(P, idx, sym, ch=32768):
        out = np.zeros(len(idx), bool)
        for c0 in range(0, len(idx), ch):
            out[c0:c0 + ch] = side_ok(P, idx[c0:c0 + ch], sym[c0:c0 + ch])
        return out

    def side_ok(P, idx, sym):
        """A uniform open side from L1 must contain the entire parallelogram."""
        al = I(P['lo'][idx], P['hi'][idx]); bt = I(-P['B'][idx], P['B'][idx])
        def lin(fx, ky, c):   # range of  x - ky*y + c  over the set (c=None: plain y)
            cx = I(P['cx'][idx]); cy = I(P['cy'][idx])
            ux = I(P['ux'][idx]); uy = I(P['uy'][idx]); sx = I(P['sx'][idx]); sy = I(P['sy'][idx])
            if fx is None:
                return cy + al*uy + bt*sy
            return (cx - ky*cy + c) + al*(ux - ky*uy) + bt*(sx - ky*sy)
        Fu = lin(1, KU, CU); Fl = lin(1, KL, -CL); Y = lin(None, None, None)
        shift = I(DELTA[sym >> 1])
        Fu, Fl = Fu - shift, Fl - shift
        sym = sym & 1
        pos = lambda F: F.lo > 0
        neg = lambda F: F.hi < 0
        ok1 = (pos(Fu) & pos(Fl)) | (pos(Y) & pos(Fu)) | (neg(Y) & pos(Fl))
        ok0 = (neg(Fu) & neg(Fl)) | (pos(Y) & neg(Fu)) | (neg(Y) & neg(Fl))
        return np.where(sym == 1, ok1, ok0)

    # =====================================================================================
    # Part 2. Search for the charts (README L4). No error bounds are required in this part.
    # Part 3 verifies the resulting data afresh, including the edges between copies.
    # =====================================================================================
    a, b = 1.4, 0.3
    M_PAST, N_FUT = 9, 21                       # words: 9 past symbols, current, 21 future
    L = M_PAST + N_FUT + 1
    N_ORB, N_STEP, N_BURN = 262144, 700, 300    # two sample passes for the seed charts
    TAU, MG, EPS, BFAC, KP = 0.0025, 2e-7, 1e-12, 1.012, 8
    NREF, SHR_REF, NBIS = 1, 1, 22              # frame refinements, shrink rounds in them, bisections
    DEPTH_C, FR = 34, 1e-3                      # copies: number of generations, smallest part of a strip that is kept
    K_BASE, K_COPY = 8, 32                     # pieces per covering test
    CH = 32768                                  # chunk length for array work (fast temporaries)
    NPOW = 230                                 # power iterations for the Collatz-Wielandt vector

    # The proof uses the resulting binary64 entries as exact displacements.
    DELTA = np.array([
        -0.001691124,  0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000004021,
         0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000078969, -0.000146505,
         0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000000000, -0.000016240,  0.000000000,  0.000223666,
         0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000268101,  0.000070206, -0.000253896,
         0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000000000, -0.000078266,
         0.000000000,  0.000000000,  0.000489785,  0.000000000,  0.000000000,  0.000000000,  0.000023561, -0.000058942,
         0.000000000,  0.000000000,  0.000000000,  0.000000000,  0.000071891, -0.000022189,  0.000000000,  0.000229715,
         0.000000000,  0.000000000,  0.000430800,  0.000000000,  0.000136147,  0.000281393,  0.000082532, -0.000264909,
    ], dtype=np.float64)

    def gam(x, y):
        """Unshifted float score. Compare to the displacement for the known past."""
        gu = -0.0839 + 0.41*(y - 0.2411)
        gl = -0.0072 + 0.27*(y + 0.2965)
        return x - np.where(y > 0, gu, gl)

    def Hf(x, y):
        return 1.0 + y - a*x*x, b*x

    def orbit_pass(tab=None, W=0):
        """N_ORB orbits from a fixed grid of initial points; pass 1 (tab None) marks the words
        that occur, pass 2 sums the points and unit unstable vectors per word (fixed order).
        In pass 2 tab is the sorted array of the words; the index of the first word of each orbit is found
        by binary search and the next ones through the table of successors (checked against the codes)."""
        N_FUT, L = 17, 27                       # seed length only
        Mk = (1 << L) - 1; R = N_FUT + 1
        x = (np.arange(N_ORB) + 0.5)/N_ORB - 0.5; y = np.zeros(N_ORB)
        vx = np.ones(N_ORB); vy = np.zeros(N_ORB)
        for i in range(N_BURN):
            vx, vy = (-2.8*x)*vx + vy, b*vx
            nr = np.sqrt(vx*vx + vy*vy); vx = vx/nr; vy = vy/nr
            x, y = Hf(x, y)
        if not (np.all(np.isfinite(x)) and np.all(np.abs(x) < 2)):
            raise SystemExit('construction: an orbit escaped')
        code = np.zeros(N_ORB, np.int64)
        if tab is None:
            flags = np.zeros(1 << L, bool)
            for j in range(N_STEP):
                code = ((code << 1) | (gam(x, y) > DELTA[code & 63])) & Mk
                if j >= L - 1 + 6: flags[code] = True
                x, y = Hf(x, y)
            return flags
        bx = np.zeros((R, N_ORB)); by = np.zeros((R, N_ORB)); bux = np.zeros((R, N_ORB)); buy = np.zeros((R, N_ORB))
        acc = [np.zeros(W) for _ in range(5)]
        NB = 16                                  # steps per accumulation block
        kb = np.zeros((NB, N_ORB), np.int32); vb = np.zeros((4, NB, N_ORB)); nb_ = 0
        def flush(n):
            idx = kb[:n].ravel()
            acc[0] += np.bincount(idx, minlength=W)
            for i in range(4): acc[i + 1] += np.bincount(idx, vb[i, :n].ravel(), W)
        # successor table: index of ((word << 1) | bit) & Mk, or -1 if that is not a word
        nxt = (((tab << 1) & Mk)[:, None] | np.arange(2, dtype=np.int64)).ravel()
        si = np.minimum(np.searchsorted(tab, nxt), W - 1)
        succ = np.where(tab[si] == nxt, si, -1).reshape(W, 2)
        del nxt, si
        k = None
        for j in range(N_STEP):
            sg = np.where(vx < 0, -1.0, 1.0)
            r = j % R
            bx[r] = x; by[r] = y; bux[r] = vx*sg; buy[r] = vy*sg
            bit = gam(x, y) > DELTA[code & 63]
            code = ((code << 1) | bit) & Mk
            if j >= L - 1 + 6:                       # code = symbols j-L+1..j, centre point = time j-N_FUT
                c = (j - N_FUT) % R
                k = np.searchsorted(tab, code) if k is None else succ[k, bit.astype(np.intp)]
                if not (k.min() >= 0 and np.array_equal(tab[k], code)):
                    raise SystemExit('construction: a word of pass 2 is missing from pass 1')
                kb[nb_] = k
                vb[0, nb_] = bx[c]; vb[1, nb_] = by[c]; vb[2, nb_] = bux[c]; vb[3, nb_] = buy[c]
                nb_ += 1
                if nb_ == NB: flush(NB); nb_ = 0
            vx, vy = (-2.8*x)*vx + vy, b*vx
            nr = np.sqrt(vx*vx + vy*vy); vx = vx/nr; vy = vy/nr
            x, y = Hf(x, y)
        if nb_: flush(nb_)
        return acc

    def extents1(cx, cy, ux, uy, fbits, steps=NBIS):
        """float: largest interval around 0 of t with c + t u having the word's future symbols."""
        W = len(cx)
        # Predict the sign of the preceding abscissa from its symbol,
        # to pick a trial linear form once for each row and time.
        # This is used only to estimate strip lengths. The full side
        # and crossing conditions are checked independently in Part 3.
        previous = (fbits & 2) != 0
        coefficient = np.where(previous, 0.41, 0.27)
        extra = DELTA[fbits >> 1]
        fbits = fbits & 1
        offset = extra + np.where(previous, -0.182751, 0.072855)
        def match(t):
            px = cx + t*ux; py = cy + t*uy
            ok = (gam(px, py) > extra[0]) == fbits[0]
            with np.errstate(all='ignore'):
                for k in range(1, len(fbits)):
                    px, py = Hf(px, py)
                    ok &= (px > coefficient[k]*py + offset[k]) == fbits[k]
            return ok
        m0 = match(np.zeros(W)); res = []
        for sign in (-1, 1):
            t_in = np.zeros(W); t_out = np.full(W, np.nan); active = m0.copy()
            for it in range(60):
                t2 = t_in + sign*1e-5*(2.0**it); ok = match(t2)
                newout = active & ~ok; t_out[newout] = t2[newout]; active &= ok; t_in[active] = t2[active]
                if not active.any(): break
            for it in range(steps):
                tm = (t_in + t_out)/2; ok = match(tm)
                t_in = np.where(ok, tm, t_in); t_out = np.where(ok, t_out, tm)
            res.append(t_in)
        return m0, res[0], res[1]

    def extents(cx, cy, ux, uy, fbits, steps=NBIS):
        CH = 12288
        W = len(cx); m0 = np.zeros(W, bool); elo = np.zeros(W); ehi = np.zeros(W)
        for c0 in range(0, W, CH):
            sl = slice(c0, c0 + CH)
            if fbits.ndim == 1:
                bits = np.array([((fbits[sl] >> j) & 127).astype(np.uint8) for j in range(N_FUT, -1, -1)])
            else:
                bits = fbits[:, sl]
            m0[sl], elo[sl], ehi[sl] = extents1(cx[sl], cy[sl], ux[sl], uy[sl], bits, steps)
        return m0, elo, ehi

    def qcoef1(P, s_, t_, ac):
        """float coefficients of al', be' (same formulas as quad_coeffs)"""
        cx, cy, ux, uy, sx, sy = (P[k][s_] for k in ('cx', 'cy', 'ux', 'uy', 'sx', 'sy'))
        cjx, cjy, tux, tuy, tsx, tsy = (P[k][t_] for k in ('cx', 'cy', 'ux', 'uy', 'sx', 'sy'))
        X0 = cx + ac*ux
        dx0 = (1.0 + cy + ac*uy) - a*(X0*X0) - cjx
        dx_s = uy - 2.8*X0*ux; dx_t = sy - 2.8*X0*sx
        dx_ss = -(a*ux*ux); dx_st = -(2.8*ux*sx); dx_tt = -(a*sx*sx)
        dy0 = b*X0 - cjy; dy_s = b*ux; dy_t = b*sx
        iD = 1.0/(tux*tsy - tuy*tsx)
        al = [(tsy*dx0 - tsx*dy0)*iD, (tsy*dx_s - tsx*dy_s)*iD, (tsy*dx_t - tsx*dy_t)*iD,
              (tsy*dx_ss)*iD, (tsy*dx_st)*iD, (tsy*dx_tt)*iD]
        be = [(tux*dy0 - tuy*dx0)*iD, (tux*dy_s - tuy*dx_s)*iD, (tux*dy_t - tuy*dx_t)*iD,
              (-(tuy*dx_ss))*iD, (-(tuy*dx_st))*iD, (-(tuy*dx_tt))*iD]
        return al, be

    def qcoef(P, s_, t_, ac):
        if len(s_) <= CH: return qcoef1(P, s_, t_, ac)
        al = [np.empty(len(s_)) for _ in range(6)]; be = [np.empty(len(s_)) for _ in range(6)]
        for c0 in range(0, len(s_), CH):
            sl = slice(c0, c0 + CH)
            a1, b1 = qcoef1(P, s_[sl], t_[sl], ac[sl])
            for i in range(6): al[i][sl] = a1[i]; be[i][sl] = b1[i]
        return al, be

    def evq_pt(q, s, tB):
        """float version of eval_quad at one value s, |t| <= tB"""
        c0 = q[0] + q[1]*s + q[3]*(s*s); ct = np.abs(q[2] + q[4]*s)*tB; q5 = q[5]*(tB*tB)
        return c0 - ct + np.minimum(q5, 0.0), c0 + ct + np.maximum(q5, 0.0)

    def bprep(P, s_, t_, ei, tbx):
        """Per edge ei: summary (Ms, Cs) of the KP pieces of check_cover that meet the target
        strip for every source thickness, and the list of pieces that meet it for some
        thickness up to tbx (evaluated in each iteration of compute_B)."""
        n = len(ei); K = KP
        Ms = np.full(n, -np.inf); Cs = np.zeros(n); a5 = np.zeros(n); b5 = np.zeros(n)
        uq = []
        for e0 in range(0, n, CH):
            ec = ei[e0:e0 + CH]; ss = s_[ec]; tt = t_[ec]; tx = tbx[e0:e0 + CH]
            ac = (P['lo'][ss] + P['hi'][ss])*0.5
            al, be = qcoef1(P, ss, tt, ac)
            S0 = P['lo'][ss] - ac; S1 = P['hi'][ss] - ac
            loj = P['lo'][tt]; hij = P['hi'][tt]
            ca5 = np.abs(al[5]); a5[e0:e0 + CH] = ca5; b5[e0:e0 + CH] = np.abs(be[5])
            ms = np.full(len(ec), -np.inf); cs = np.zeros(len(ec))
            for q in range(K):
                p0 = S0 + (S1 - S0)*q/K; p1 = S0 + (S1 - S0)*(q + 1)/K
                sm = (p0 + p1)*0.5; r = (p1 - p0)*0.5
                c = al
                c0 = c[0] + c[1]*sm + c[3]*(sm*sm); lin = r*np.abs(c[1] + 2.0*c[3]*sm); q3 = c[3]*(r*r)
                Al = c0 - lin + np.minimum(q3, 0.0); Ah = c0 + lin + np.maximum(q3, 0.0)
                Ac = np.abs(c[2] + c[4]*sm) + r*np.abs(c[4])
                c = be
                c0 = c[0] + c[1]*sm + c[3]*(sm*sm); lin = r*np.abs(c[1] + 2.0*c[3]*sm); q3 = c[3]*(r*r)
                Mq = np.maximum(-(c0 - lin + np.minimum(q3, 0.0)), c0 + lin + np.maximum(q3, 0.0))
                Bc = np.abs(c[2] + c[4]*sm) + r*np.abs(c[4])
                sure = (Ah >= loj) & (Al <= hij)
                ms = np.where(sure, np.maximum(ms, Mq), ms); cs = np.where(sure, np.maximum(cs, Bc), cs)
                wx = (Ac + ca5*tx)*tx
                maybe = ~sure & (Ah + wx >= loj) & (Al - wx <= hij)
                e = np.nonzero(maybe)[0]
                uq.append((ec[e], Al[e], Ah[e], Ac[e], Mq[e], Bc[e], loj[e], hij[e]))
            Ms[e0:e0 + CH] = ms; Cs[e0:e0 + CH] = cs
        U = [np.concatenate([x[i] for x in uq]) for i in range(8)]
        return Ms, Cs, a5, b5, U

    def compute_B(P, s_, t_, W, B0=None, Binit=1e-13):
        """B_t = BFAC * max over incoming edges and over the KP pieces that meet the target strip
        of (an upper bound of) the float version of the |be'| enclosure of check_cover;
        fixed-point iteration.  If the final B_s exceeds the thickness bound used by bprep on
        some edge, those edges are prepared again with a larger bound and the iteration goes on."""
        E = len(s_)
        tbx = np.full(E, 3e-4) if B0 is None else np.maximum(4.0*B0[s_], 1e-6)
        Ms, Cs, a5, b5, U = bprep(P, s_, t_, np.arange(E, dtype=np.int32), tbx)
        has = Ms > -np.inf; Ms = np.where(has, Ms, 0.0)
        Bv = np.full(W, Binit) if B0 is None else B0.copy()
        for rep in range(20):
            ue, uAl, uAh, uAc, uM, uBc, uloj, uhij = U
            ua5 = a5[ue]; ub5 = b5[ue]
            for it in range(60):
                tB = np.minimum(Bv[s_], tbx)
                mb = b5*tB
                mb += Cs
                mb *= tB
                mb += Ms
                mb[~has] = 0
                ut = tB[ue]; ca = uAc*ut + ua5*(ut*ut)
                hit = (uAh + ca >= uloj) & (uAl - ca <= uhij)
                np.maximum.at(mb, ue[hit], (uM + (uBc + ub5*ut)*ut)[hit])
                nb = np.full(W, Binit)
                mb *= BFAC
                np.maximum.at(nb, t_, mb)
                del mb, tB
                conv = np.allclose(nb, Bv, rtol=1e-4); Bv = nb
                if conv: break
            over = Bv[s_] > tbx
            if not over.any(): break
            oi = np.nonzero(over)[0]; tbx[oi] = 4.0*Bv[s_][oi]
            U2 = bprep(P, s_, t_, oi, tbx[oi])[4]
            km = ~over[U[0]]
            U = [np.concatenate([u[km], u2]) for u, u2 in zip(U, U2)]
        return Bv

    def shrink(P, src, dst, keep, lo0, hi0, W, rounds=3):
        """Shrink every target strip to fit inside the images of its incoming sets (margin EPS);
        an incoming edge is dropped when keeping it would cost the target more than TAU of its
        length.  Alternates with compute_B."""
        P['lo'] = lo0.copy(); P['hi'] = hi0.copy(); P['B'] = np.full(W, 1e-13)
        keep = keep.copy()
        for rnd in range(rounds):
            k = np.flatnonzero(keep).astype(np.int32)
            P['B'] = compute_B(P, src[k], dst[k], W, B0=(None if rnd == 0 else P['B']))
            s0 = src[k]; t0 = dst[k]
            ac = (P['lo'][s0] + P['hi'][s0])*0.5
            # Recompute coefficients on the dirty blocks to keep peak memory low.
            E = len(k); loc = np.ones(E, bool)
            jl = np.zeros(E); jh = np.zeros(E)
            lo = P['lo']; hi = P['hi']
            dirty = np.arange(E, dtype=np.int32); check = dirty
            for it in range(5000):
                # images of the exit edges, for the edges whose source changed
                for d0 in range(0, len(dirty), CH):
                    d = dirty[d0:d0 + CH]
                    sd = s0[d]
                    alk, unused = qcoef1(P, sd, t0[d], ac[d])
                    tk = P['B'][sd]
                    Llo, Lhi = evq_pt(alk, lo[sd] - ac[d], tk); Rlo, Rhi = evq_pt(alk, hi[sd] - ac[d], tk)
                    pres = (Lhi + Llo) < (Rhi + Rlo)
                    jl[d] = np.where(pres, Lhi, Rhi) + EPS; jh[d] = np.where(pres, Rlo, Llo) - EPS
                # Decide which edges to discard before modifying any strip.
                modified = np.zeros(W, bool)
                for c0 in range(0, len(check), CH):
                    c = check[c0:c0 + CH]
                    t = t0[c]
                    a0, a1 = lo[t], hi[t]
                    size = a1 - a0
                    cv = (np.minimum(jh[c], a1) - np.maximum(jl[c], a0)) / np.maximum(size, 1e-300)
                    loc[c[(cv < 1 - TAU) | (size <= 0)]] = False
                for c0 in range(0, len(dirty), CH):
                    c = dirty[c0:c0 + CH]
                    c = c[loc[c]]
                    t = t0[c]
                    a0, a1 = lo[t], hi[t]
                    np.maximum.at(lo, t, jl[c])
                    np.minimum.at(hi, t, jh[c])
                    modified[t[(a0 != lo[t]) | (a1 != hi[t])]] = True
                if not modified.any():
                    break
                dirty = np.flatnonzero(loc & modified[s0])
                check = np.flatnonzero(loc & (modified[s0] | modified[t0]))
            del modified, dirty, check, jl, jh, s0, t0, ac
            P['lo'] = lo; P['hi'] = hi
            keep[k[~loc]] = False
            del loc, k
            alive = P['hi'] > P['lo']; keep &= alive[src] & alive[dst]
        if rounds == 1:
            return keep
        k = np.flatnonzero(keep).astype(np.int32)
        P['B'] = compute_B(P, src[k], dst[k], W, B0=P['B'])
        return keep

    def refine_frames(P, src, dst, keep):
        """u_t := direction of the sum of the chords of the images of the incoming sets."""
        W = len(P['cx'])
        ax, ay = np.zeros(W), np.zeros(W)
        for start in range(0, len(src), CH):
            i = np.flatnonzero(keep[start:start + CH]) + start
            s, t = src[i], dst[i]
            p1 = Hf(P['cx'][s] + P['lo'][s]*P['ux'][s], P['cy'][s] + P['lo'][s]*P['uy'][s])
            p2 = Hf(P['cx'][s] + P['hi'][s]*P['ux'][s], P['cy'][s] + P['hi'][s]*P['uy'][s])
            dx, dy = p2[0] - p1[0], p2[1] - p1[1]
            sign = np.where(dx*P['ux'][t] + dy*P['uy'][t] < 0, -1.0, 1.0)
            np.add.at(ax, t, dx*sign)
            np.add.at(ay, t, dy*sign)
        nr = np.sqrt(ax*ax + ay*ay)
        has = nr > 0
        ux = np.where(has, ax/np.where(has, nr, 1.0), P['ux']); uy = np.where(has, ay/np.where(has, nr, 1.0), P['uy'])
        return ux, uy

    def side_caps(P, idx, sym, margin):
        """float: largest alpha-subinterval of [lo,hi] on which the strip lies on the right side."""
        lo = P['lo'][idx]; hi = P['hi'][idx]; B = P['B'][idx]
        cx, cy, ux, uy, sx, sy = (P[k][idx] for k in ('cx', 'cy', 'ux', 'uy', 'sx', 'sy'))
        cx = cx - DELTA[sym >> 1]
        sym = sym & 1
        def F(kind):
            if kind == 'y': return cy, uy, sy
            if kind == 'u': return cx - 0.41*cy + 0.182751, ux - 0.41*uy, sx - 0.41*sy
            return cx - 0.27*cy - 0.072855, ux - 0.27*uy, sx - 0.27*sy
        def interval(cons):
            a0 = lo.copy(); a1 = hi.copy()
            for kind, sgn in cons:
                f0, fa, fb = F(kind)
                f0 = sgn*f0; fa = sgn*fa; rhs = np.abs(fb)*B + margin - f0
                with np.errstate(all='ignore'):
                    t = rhs/fa
                a0 = np.where(fa > 0, np.maximum(a0, t), a0)
                a1 = np.where(fa < 0, np.minimum(a1, t), a1)
                a1 = np.where((fa == 0) & (rhs >= 0), -np.inf, a1)
            return a0, a1
        opts1 = [[('u', 1), ('l', 1)], [('y', 1), ('u', 1)], [('y', -1), ('l', 1)]]
        opts0 = [[('u', -1), ('l', -1)], [('y', 1), ('u', -1)], [('y', -1), ('l', -1)]]
        best0 = np.full(len(idx), np.nan); best1 = np.full(len(idx), np.nan); bl = np.full(len(idx), -1.0)
        for o1, o0 in zip(opts1, opts0):
            A1 = interval(o1); A0 = interval(o0)
            a0 = np.where(sym == 1, A1[0], A0[0]); a1 = np.where(sym == 1, A1[1], A0[1])
            ln = a1 - a0; better = ln > bl
            best0 = np.where(better, a0, best0); best1 = np.where(better, a1, best1); bl = np.where(better, ln, bl)
        return best0, best1

    def debruijn(words):
        assert len(words) < 2**30
        W = len(words); mask = (1 << (L - 1)) - 1; base = (words & mask) << 1; src = []; dst = []
        for xb in (0, 1):
            tgt = base | xb; pos = np.minimum(np.searchsorted(words, tgt), W - 1); okk = words[pos] == tgt
            src.append(np.nonzero(okk)[0]); dst.append(pos[okk])
        return np.concatenate(src).astype(np.int32), np.concatenate(dst).astype(np.int32)

    # Search only. The verification below accepts arbitrary proposals.
    def match_future(words, cx, cy, n):
        """Check the n future bits and the current bit by ordinary, unverified iteration."""
        ok = np.ones(len(words), bool)
        with np.errstate(all="ignore"):
            for j in range(n, -1, -1):
                ok &= (gam(cx, cy) > DELTA[(words >> (j+1)) & 63]) == ((words >> j) & 1)
                cx, cy = Hf(cx, cy)
        return ok

    def grow(words, P, n):
        """Extend each candidate by one symbol at the right. Intersect the unstable line
        of the prefix with the linearized inverse image of the stable line of the suffix."""
        mask = (1 << (M_PAST + n - 1)) - 1
        key = ((words & mask)[:, None] << 1) | np.arange(2)
        pos = np.minimum(np.searchsorted(words, key), len(words) - 1)
        u, digit = np.nonzero(words[pos] == key)
        v = pos[u, digit]
        new_words = (words[u] << 1) + digit
        del key, pos, digit
        cx, cy, ux, uy = (P[k][u] for k in ("cx", "cy", "ux", "uy"))
        x = P["cy"][v] / 0.3
        y = P["cx"][v] - 1 + 1.4*x*x
        sx = P["sy"][v] / 0.3
        sy = P["sx"][v] + 2.8*x*sx
        with np.errstate(all="ignore"):
            step = ((x - cx)*sy - (y - cy)*sx) / (ux*sy - uy*sx)
            cx = cx + step*ux
            cy = cy + step*uy
        del x, y, sx, sy, step, v
        ok = match_future(new_words, cx, cy, n)
        # If the linear intersection misses, sample the prefix along its unstable line.
        bad = np.flatnonzero(~ok)
        if len(bad):
            old = u[bad]
            X, Y, U, V = (P[k][old] for k in ("cx", "cy", "ux", "uy"))
            bits = np.array([((new_words[bad] >> j) & 127).astype(np.uint8) for j in range(n, 0, -1)])
            good, lo, hi = extents(X, Y, U, V, bits)
            for s in (0., .99*lo, .99*hi, .9999999*lo, .9999999*hi, .5*lo, .5*hi):
                x, y = X + s*U, Y + s*V
                hit = ~ok[bad] & good & match_future(new_words[bad], x, y, n)
                cx[bad[hit]], cy[bad[hit]] = x[hit], y[hit]
                ok[bad[hit]] = True
        words = new_words[ok]
        del new_words, u
        cx, cy, ux, uy = cx[ok], cy[ok], ux[ok], uy[ok]
        sx, sy = stable_dirs_ch(cx, cy)
        say(f'overlap extension to {M_PAST + 1 + n} symbols retained {len(words)} proposals')
        return words, dict(cx=cx, cy=cy, ux=ux, uy=uy, sx=sx, sy=sy)

    def seeds():
        flags = orbit_pass()
        words = np.flatnonzero(flags).astype(np.int64)
        del flags
        cnt, cx, cy, ux, uy = orbit_pass(words, len(words))
        say(f'{len(words)} seed words on {int(cnt.sum())} orbit points ({time.time()-T0:.1f} s)')
        cx, cy, ux, uy = cx/cnt, cy/cnt, ux/cnt, uy/cnt
        nr = np.sqrt(ux*ux + uy*uy)
        ux, uy = ux/nr, uy/nr
        sx, sy = stable_dirs_ch(cx, cy)
        P = dict(cx=cx, cy=cy, ux=ux, uy=uy, sx=sx, sy=sy)
        del cx, cy, ux, uy, sx, sy, cnt, nr
        for n in range(18, N_FUT + 1):
            words, P = grow(words, P, n)
        return words, P

    def construct():
        words, P = seeds()
        W = len(words)
        fbits = words
        sym = (words >> N_FUT) & 127
        src, dst = debruijn(words)
        # frame refinement
        for ref in range(NREF):
            m0, elo, ehi = extents(P['cx'], P['cy'], P['ux'], P['uy'], fbits, 12)
            hull = ehi - elo
            keep = shrink(P, src, dst, m0[src] & m0[dst], elo + MG*hull, ehi - MG*hull, W, rounds=SHR_REF)
            P['ux'], P['uy'] = refine_frames(P, src, dst, keep)
            say(f'construction: frame refinement {ref + 1} of {NREF} ({time.time()-T0:.1f} s)')
        # final extents, with cuts where a strip crosses the partition curve
        m0, elo, ehi = extents(P['cx'], P['cy'], P['ux'], P['uy'], fbits)
        hull = ehi - elo
        caplo = np.full(W, -np.inf); caphi = np.full(W, np.inf); dead = ~m0
        for rnd in range(12):
            lo0 = np.maximum(elo + MG*hull, caplo); hi0 = np.minimum(ehi - MG*hull, caphi)
            bk = m0[src] & m0[dst] & ~dead[src] & ~dead[dst]
            keep = shrink(P, src, dst, bk, lo0, hi0, W, rounds=2)
            mask = np.zeros(W, bool)
            mask[src[keep]] = True
            mask[dst[keep]] = True
            used = np.flatnonzero(mask)
            ok = side_ok_ch(P, used, sym[used])
            if ok.all(): break
            bi = used[~ok]
            a0, a1 = side_caps(P, bi, sym[bi], 1e-12)
            pad = 1e-3*(P['hi'][bi] - P['lo'][bi])
            caplo[bi] = np.maximum(caplo[bi], a0 + pad); caphi[bi] = np.minimum(caphi[bi], a1 - pad)
            dead[bi[caphi[bi] <= caplo[bi]]] = True
        say(f'construction: extents and widths ({time.time()-T0:.1f} s)')
        del src, dst, elo, ehi, sym, caplo, caphi, hull, lo0, hi0, bk, keep, used
        sym = (words >> N_FUT) & 127
        # keep the sets that are usable (the checks of Part 3 are repeated on all of them)
        fin = np.ones(W, bool)
        for key in ('cx', 'cy', 'ux', 'uy', 'sx', 'sy', 'lo', 'hi', 'B'):
            fin &= np.isfinite(P[key])
        sel = fin & (P['lo'] < P['hi']) & (P['B'] > 0)
        det = I(P['ux'])*I(P['sy']) - I(P['uy'])*I(P['sx'])
        sel &= (det.lo > 0) | (det.hi < 0)
        idx = np.nonzero(sel)[0]
        sel[idx] = side_ok_ch(P, idx, sym[idx])
        idx = np.nonzero(sel)[0]
        return words[idx], {key: P[key][idx] for key in KEYS}

    # Tailored copies.  If the image of a set i crosses only a part of the strip of the next word j, the transition
    # i -> j fails.  It is replaced by i -> j*, where j* is a new set with the same word j: a part of the strip that
    # the image does cross, with its own frame (chord of the image) and thickness.  The image of j* crosses the strips
    # of the successors of j or a part of them, which gives further copies.  (Right-resolving copies: Cameron-Lyons,
    # #332512, who credits RickyDash, desk note 2902739.)
    KEYS = ('cx', 'cy', 'ux', 'uy', 'sx', 'sy', 'lo', 'hi', 'B')

    def exits(P, s, T):
        """float: interval of al' crossed by the images of the sets s (all thicknesses) in the frames T, and the
        coefficients of al', be' with the parameter interval and thickness of the source"""
        n = len(s); Q = {k: np.concatenate([P[k][s], T[k]]) for k in KEYS}
        i0 = np.arange(n); ac = (Q['lo'][i0] + Q['hi'][i0])*0.5
        al, be = qcoef(Q, i0, i0 + n, ac); tB = Q['B'][i0]; S0 = Q['lo'][i0] - ac; S1 = Q['hi'][i0] - ac
        Llo, Lhi = evq_pt(al, S0, tB); Rlo, Rhi = evq_pt(al, S1, tB)
        pres = (Lhi + Llo) < (Rhi + Rlo)
        return np.where(pres, Lhi, Rhi), np.where(pres, Rlo, Llo), al, be, S0, S1, tB

    def be_range(al, be, S0, S1, tB, lo, hi, K=32):
        """float: range of be' on the pieces of the source whose al' meets [lo, hi]"""
        bl = np.full(len(lo), np.inf); bh = np.full(len(lo), -np.inf)
        def rng(c, sm, r):
            c0 = c[0] + c[1]*sm + c[3]*(sm*sm)
            w = r*np.abs(c[1] + 2.0*c[3]*sm) + (np.abs(c[2] + c[4]*sm) + r*np.abs(c[4]))*tB
            q3 = c[3]*(r*r); q5 = c[5]*(tB*tB)
            return c0 - w + np.minimum(q3, 0.0) + np.minimum(q5, 0.0), c0 + w + np.maximum(q3, 0.0) + np.maximum(q5, 0.0)
        for q in range(K):
            p0 = S0 + (S1 - S0)*q/K; p1 = S0 + (S1 - S0)*(q + 1)/K; sm = (p0 + p1)*0.5; r = (p1 - p0)*0.5
            Al, Ah = rng(al, sm, r); Bl, Bh = rng(be, sm, r); hit = (Ah >= lo) & (Al <= hi)
            bl = np.where(hit, np.minimum(bl, Bl), bl); bh = np.where(hit, np.maximum(bh, Bh), bh)
        return bl, bh

    def tailor(P, s, j):
        """Propose a new chart j* for a partial crossing from s to j."""
        T = {k: P[k][j].copy() for k in KEYS}; len0 = T['hi'] - T['lo']; e = 1e-12
        jl, jh, al, be, S0, S1, tB = exits(P, s, T)
        # Extend the provisional chord a little. Only the final checked
        # chart matters, and it need not be a subset of the base chart.
        lo = np.maximum(T['lo'] - 0.005*len0, jl + e)
        hi = np.minimum(T['hi'] + 0.005*len0, jh - e)
        good = (hi - lo) > FR*len0
        def solve(v):                            # parameter of the centre line with al' = v (bisection)
            inc = al[0] + al[1]*S1 + al[3]*S1*S1 > al[0] + al[1]*S0 + al[3]*S0*S0; p = S0.copy(); q = S1.copy()
            for _ in range(50):
                m = (p + q)*0.5; f = al[0] + al[1]*m + al[3]*m*m
                left = np.where(inc, f < v, f > v); p = np.where(left, m, p); q = np.where(left, q, m)
            return (p + q)*0.5
        t0 = solve(lo); t1 = solve(hi)
        b0 = be[0] + be[1]*t0 + be[3]*t0*t0; b1 = be[0] + be[1]*t1 + be[3]*t1*t1
        x0 = T['cx'] + lo*T['ux'] + b0*T['sx']; y0 = T['cy'] + lo*T['uy'] + b0*T['sy']
        x1 = T['cx'] + hi*T['ux'] + b1*T['sx']; y1 = T['cy'] + hi*T['uy'] + b1*T['sy']
        dx = x1 - x0; dy = y1 - y0; nr = np.sqrt(dx*dx + dy*dy); nr = np.where(nr > 0, nr, 1.0)
        N = {k: T[k].copy() for k in KEYS}
        N['cx'] = (x0 + x1)*0.5; N['cy'] = (y0 + y1)*0.5
        N['ux'] = np.where(good, dx/nr, T['ux']); N['uy'] = np.where(good, dy/nr, T['uy'])
        N['sx'], N['sy'] = stable_dirs(N['cx'], N['cy'])
        jl, jh, al, be, S0, S1, tB = exits(P, s, N)
        lo = np.maximum(-nr*0.5, jl + e); hi = np.minimum(nr*0.5, jh - e); good &= (hi - lo) > 0.5*FR*len0
        bl, bh = be_range(al, be, S0, S1, tB, lo, hi); good &= np.isfinite(bl) & np.isfinite(bh)
        bm = np.where(good, (bl + bh)*0.5, 0.0)
        N['cx'] = N['cx'] + bm*N['sx']; N['cy'] = N['cy'] + bm*N['sy']
        N['lo'] = lo; N['hi'] = hi; N['B'] = np.where(good, (bh - bl)*0.5, 1.0)*1.05 + 1e-15
        return N, good

    def covers(P, i, j, K):
        """One box settles most edges. Subdivide only those still undecided."""
        ok = np.zeros(len(i), bool)
        candidates = np.arange(len(i))
        for pieces in (1, 4, 8, 16, 32):
            if pieces > K or not len(candidates):
                break
            for s in range(0, len(candidates), CH):
                e = candidates[s:s + CH]
                ok[e] = check_cover(P, i[e], j[e], pieces)
            candidates = candidates[~ok[candidates]]
        return ok

    def estimate_cover(P, src, dst, K):
        """Fast screening for the search only. The final pass uses covers."""
        accepted = np.zeros(len(src), bool)
        for start in range(0, len(src), CH):
            i, j = src[start:start + CH], dst[start:start + CH]
            T = {k: P[k][j] for k in KEYS}
            jl, jh, al, be, lo, hi, B = exits(P, i, T)
            ok = (jl < T['lo']) & (jh > T['hi'])
            left = np.flatnonzero(ok)
            for cuts in (1, 4, 8, 16, 32):
                if not len(left) or cuts > K:
                    break
                g, h = be_range([a[left] for a in al], [a[left] for a in be],
                                lo[left], hi[left], B[left], T['lo'][left],
                                T['hi'][left], K=cuts)
                inside = np.maximum(-g,h) < T['B'][left]
                accepted[start + left[inside]] = True
                left = left[~inside]
        return accepted

    def subset_graph(words, src, dst, base):
        """Determinize a sublanguage of the verified crossings, as in L2.

        A state denotes either a single chart or a nonempty tuple of charts
        with the same word. For each bit take a nonempty SUBSET of the
        successors with that bit, or omit the transition if there are none.
        Keeping fewer charts can only weaken the resulting bound.
        """
        n = len(words)
        cap, limit = 256, 2600000
        assert n + limit < 2**30
        key = 2*src + (words[dst] & 1).astype(np.int32)
        table = np.full(2*n, -1, np.int32)
        table[key] = dst
        rows = np.bincount(key, minlength=2*n)
        rep = np.flatnonzero(rows[key] > 1)
        multi = {}
        for k, j in zip(key[rep].tolist(), dst[rep].tolist()):
            multi.setdefault(k, []).append(j)
        assert len(multi) == int((rows > 1).sum())
        del rows, key, rep

        # Explore from base charts. A singleton copy is queued only when reached.
        import struct
        pending, index, single = [], {}, []
        issued = np.zeros(n, bool)

        def singleton(z):
            if z >= base and not issued[z]:
                issued[z] = True
                single.append(z)
            return z

        def make_state(ids):
            if not ids:
                return -1
            if len(ids) == 1:
                return singleton(ids[0])
            x = tuple(sorted(set(ids))[:cap])
            if len(x) == 1:
                return singleton(x[0])
            # Membership keys store each chart number as four bytes.
            packed = struct.pack(f'={len(x)}I', *x)
            k = index.get(packed)
            if k is not None:
                return k
            if len(pending) >= limit:
                return singleton(x[0])
            k = n + len(pending)
            index[packed] = k
            pending.append(packed)
            return k

        # A separate typed table retains physical choices, including
        # keys not yet encountered in the symbolic exploration.
        phys = table.copy()
        table[base*2:] = -1
        for k in np.flatnonzero(phys[:base*2] >= base).tolist():
            if k not in multi:
                singleton(int(phys[k]))
        for k, ids in multi.items():
            if k < base*2:
                table[k] = make_state(ids)

        extra = np.full((limit, 2), -1, np.int32)
        i = 0
        while single or i < len(pending):
            while single:
                chart = single.pop()
                for k in (2*chart, 2*chart + 1):
                    many = multi.get(k)
                    if many is not None:
                        table[k] = make_state(many)
                    else:
                        table[k] = singleton(int(phys[k]))
            if i == len(pending):
                break
            packed = pending[i]
            charts = struct.unpack(f'={len(packed)//4}I', packed)
            for bit in (0, 1):
                ids = []
                for chart in charts:
                    k = 2*chart + bit
                    many = multi.get(k)
                    if many is not None:
                        ids.extend(many)
                    else:
                        j = int(phys[k])
                        if j >= 0:
                            ids.append(j)
                extra[i, bit] = make_state(ids)
            i += 1
        del phys, issued
        # By induction on discovery, all members of each tuple have
        # the same word since all their parents had the same word.
        del index, multi
        table = np.concatenate((table, extra[:i].ravel()))
        del pending, extra
        k = np.flatnonzero(table >= 0)
        dst = table[k]
        src = (k >> 1).astype(np.int32)
        assert len(dst) and dst.max() < n + i
        say(f'{n+i} symbolic states ({i} nonsingletons), {len(src)} edges before pruning')
        return src, dst, n + i

    def prune(n, src, dst):
        """Remove sinks, then sources. This preserves every cycle."""
        live = np.ones(n, bool)

        def trim(u, v):
            # Remove vertices whose successors all disappeared. Use lists
            # of predecessors so each edge is processed at most once.
            assert len(u) == len(v) < 2**31
            degree = np.bincount(u, minlength=n).astype(np.int32)
            gone = np.flatnonzero(degree == 0)
            if not len(gone):
                return
            size = np.bincount(v, minlength=n).astype(np.int32)
            start = np.cumsum(size, dtype=np.int32) - size
            parent = u.astype(np.int32, copy=False)[np.argsort(v, kind='stable')]
            while len(gone):
                live[gone] = False
                count = size[gone]
                k = start[gone] - (np.cumsum(count) - count)
                pred = parent[np.repeat(k, count) + np.arange(count.sum())]
                np.subtract.at(degree, pred, 1)
                gone = np.unique(pred[degree[pred] == 0])

        assert n < 2**31
        trim(src, dst)
        if not live.all():
            e = live[src] & live[dst]
            src, dst = src[e], dst[e]
        trim(dst, src)
        e = live[src] & live[dst]
        ids = np.cumsum(live)
        ids -= 1
        return ids[src[e]], ids[dst[e]], live

    def tailored_copies(words, P):
        """Keep earlier generations immutable. A new copy has only one incoming edge."""
        W = len(words)
        sym = (words >> N_FUT) & 127
        src, dst = debruijn(words)
        ok = estimate_cover(P, src, dst, K_BASE)
        nextword = np.full((W, 2), -1, np.int32)
        nextword[src, words[dst] & 1] = dst
        # Also try a thinner copy *before* a difficult transition, even
        # when the original graph already has an estimated option there.
        mark = np.zeros(W, bool)
        mark[src[~ok]] = True
        mark &= np.abs(gam(P['cx'], P['cy'])) < 0.014
        special = np.abs(gam(P['cx'], P['cy'])) < 0.0016
        special &= mark
        for _ in range(4):
            special[src[special[dst]]] = True
        for _ in range(3):
            mark[src[mark[dst]]] = True
        mark |= special
        del special
        use = ~ok | mark[dst]
        parents, targets = src[use], dst[use]
        edges = [(src[ok], dst[ok])]
        chart_words = [np.arange(W, dtype=np.int32)]
        layers = [P]
        size = W
        say(f'{W} base charts, {len(targets)} transitions need copies ({time.time()-T0:.1f} s)')

        def select(D, i):
            return {k: D[k][i] for k in KEYS}

        def pair(A, B):
            return {k: np.concatenate([A[k], B[k]]) for k in KEYS}

        def fit(sources, target, targets, margin):
            i = np.arange(len(targets))
            with np.errstate(all="ignore"):
                candidates, good = tailor(pair(sources, target), i, i + len(i))
            sel = np.flatnonzero(good)
            N = select(candidates, sel)
            ids = np.arange(len(sel))
            bits = sym[targets[sel]]
            sd = side_ok(N, ids, bits)
            if not sd.all():
                t = ids[~sd]
                lo, hi = side_caps(N, t, bits[t], 1e-12)
                pad = margin*(N['hi'][t] - N['lo'][t])
                lo, hi = lo + pad, hi - pad
                valid = lo < hi
                N['lo'][t[valid]], N['hi'][t[valid]] = lo[valid], hi[valid]
                sd[~sd] = side_ok(N, t, bits[t])
            keep = sd & estimate_cover(pair(select(sources, sel), N), ids, ids + len(sel), K_COPY)
            return sel[keep], select(N, keep)

        def add(parents, j, N):
            nonlocal size
            assert size + len(j) < 2**30
            new = size + np.arange(len(j), dtype=np.int32)
            size += len(j)
            layers.append(N)
            chart_words.append(j)
            edges.append((parents, new))
            return new

        # First fit whole available chords. For a chord
        # near the fold also try a narrow piece at either end, starting
        # again from its parent chart. All search data are provisional.
        origins = []
        for narrow in (False, True):
            if narrow:
                all_parents = np.concatenate(origins)
                initial = np.concatenate(chart_words[1:])
                assert len(all_parents) == len(initial) == size - W
                x, y = (np.concatenate([A[k] for A in layers[1:]]) for k in ('cx', 'cy'))
                dist = np.abs(gam(x, y))
                selected, widths = [], []
                # A lag k means trying a narrow chord k transitions
                # before the close approach to a fold.
                for lag, cutoff, frac in ((0, 0.007, 0.12), (1, 0.006, 0.07), (0, 0.0036, -0.61), (2, 0.0038, 0.08)):
                    indices = np.flatnonzero(dist < cutoff)
                    for _ in range(lag):
                        prev = all_parents[indices]
                        indices = np.unique(prev[prev >= W] - W)
                    selected.append(indices)
                    widths.append(np.full(len(indices), frac))
                focus = np.concatenate(selected)
                fractions = np.tile(np.concatenate(widths), 2)
                if not len(focus):
                    break
                parents = np.tile(all_parents[focus], 2)
                targets = np.tile(initial[focus], 2)
                sources = {k: np.concatenate([A[k] for A in layers])[parents] for k in KEYS}
                del all_parents, initial, x, y
            else:
                sources = select(P, parents)
            for depth in range(30 if narrow else DEPTH_C):
                if not len(parents):
                    break
                i = np.arange(len(parents))
                target = select(P, targets)
                if narrow and depth == 0:
                    jl, jh = exits(sources, i, target)[:2]
                    # Negative tags use the full projected chord, including
                    # the part outside the original target interval.
                    raw = fractions < 0
                    al = np.where(raw, jl, np.maximum(target['lo'], jl))
                    ah = np.where(raw, jh, np.minimum(target['hi'], jh))
                    width = np.abs(fractions)*(ah - al)
                    left = i < len(focus)
                    target['lo'] = np.where(left, al, ah - width)
                    target['hi'] = np.where(left, al + width, ah)
                sel, N = fit(sources, target, targets, 5e-5)
                j = targets[sel]
                new = add(parents[sel], j, N)
                if not narrow:
                    origins.append(edges[-1][0])

                row, digit = np.nonzero(nextword[j] >= 0)
                t = nextword[j[row], digit]
                i = np.arange(len(row))
                full = estimate_cover(pair(select(N, row), select(P, t)), i, i + len(i), K_COPY)
                edges.append((new[row[full]], t[full]))
                if narrow and depth < 2:
                    full[:] = False
                if not narrow and depth < 8:
                    full &= ~mark[t]
                parents = new[row[~full]]
                targets = t[~full]
                sources = select(N, row[~full])

        def trace(px, py, left):
            """Guess labels from each proposed start. Only used for chart selection."""
            # Six warmup steps and nine past bits. Save the negative times
            # to avoid propagating the round trip errors into positive times.
            x, y = px, py
            history = []
            for _ in range(15):
                u = y / 0.3
                x, y = u, x - 1 + 1.4*u*u
                history.append((x, y))
            state = np.zeros(len(x), np.int64)
            for x, y in reversed(history):
                state = 2*state + (gam(x, y) > DELTA[state & 63])
            x, y = px, py
            mask = (1 << 31) - 1
            for _ in range(22):
                state = (2*state + (gam(x, y) > DELTA[state & 63])) & mask
                x, y = Hf(x, y)
            start, bits = state, np.zeros(len(x), np.int64)
            for j in range(int(left.max())):
                bit = gam(x, y) > DELTA[state & 63]
                bits = np.where(j < left, 2*bits + bit, bits)
                state = (2*state + bit) & mask
                x, y = Hf(np.where(j < left, x, 0), np.where(j < left, y, 0))
            return start, bits

        def guided():
            """Try thin strips along a few specified sequences of words.

            These untrusted search hints give positions and trial scales.
            Varying or omitting them makes no change to the proof tests.
            """
            px, py, left, size, steps = map(np.array, zip(*search_hints()))
            start, suffix = trace(px, py, left)
            scale = size/1000.0
            j = np.searchsorted(words, start).astype(np.int32)
            assert np.array_equal(words[j], start)
            parent = j
            N = select(P, j)
            u, v = N['ux'], N['uy']
            roots, ids, pool = [], [], []
            while len(j):
                # Search for a copy along the approximate orbit, carrying
                # forward the expanding direction. Drop any failed guesses.
                digit = (suffix >> (left - 1)) & 1
                t = nextword[j, digit]
                q = np.flatnonzero(t >= 0)
                if not len(q):
                    break
                t = t[q]
                u, v = -2.8*px*u + v, 0.3*u
                mag = np.hypot(u, v)
                u, v = u/mag, v/mag
                px, py = Hf(px, py)
                target = select(P, t)
                x, y = px[q], py[q]
                target['cx'], target['cy'] = x, y
                target['ux'], target['uy'] = u[q], v[q]
                target['sx'], target['sy'] = stable_dirs(x, y)
                dist = np.abs(gam(x, y) - DELTA[sym[t] >> 1])
                radius = np.minimum(scale[q]*(target['hi'] - target['lo']), 0.95*dist)
                target['lo'], target['hi'] = -radius, radius
                sel, N = fit(select(N, q), target, t, 5e-6)
                i = q[sel]
                j = t[sel]
                parent = add(parent[i], j, N)
                left, suffix = left[i] - 1, suffix[i]
                px, py, u, v = px[i], py[i], u[i], v[i]
                scale, steps = scale[i], steps[i]
                keep = left <= steps
                roots.append(j[keep])
                ids.append(parent[keep])
                pool.append(select(N, keep))
                more = left > 0
                j, parent, N = j[more], parent[more], select(N, more)
                left, suffix = left[more], suffix[more]
                px, py, u, v = px[more], py[more], u[more], v[more]
                scale, steps = scale[more], steps[more]
            if not roots:
                return
            j, parent = np.concatenate(roots), np.concatenate(ids)
            N = {k: np.concatenate([A[k] for A in pool]) for k in KEYS}
            # Seek paths back to the base graph. Retain the new branches
            # only as proposed vertices and edges, exactly as above.
            for _ in range(35):
                if not len(j):
                    break
                row, digit = np.nonzero(nextword[j] >= 0)
                t = nextword[j[row], digit]
                i = np.arange(len(t))
                full = estimate_cover(pair(select(N, row), select(P, t)), i, i + len(i), K_COPY)
                edges.append((parent[row[full]], t[full]))
                idx = np.flatnonzero(~full)
                sel, N = fit(select(N, row[idx]), select(P, t[idx]), t[idx], 5e-6)
                i = idx[sel]
                j = t[i]
                parent = add(parent[row[i]], j, N)

        guided()
        del nextword, mark, src, dst, use, ok
        # The input dictionary belongs to this search. Release each
        # component as soon as its concatenation has been formed.
        D = {k: np.concatenate([layer.pop(k) for layer in layers]) for k in KEYS}
        del layers, origins, sym
        say(f'{size - W} tailored copies ({time.time()-T0:.1f} s)')
        wo = np.concatenate(chart_words)
        del chart_words
        return wo, D, np.concatenate([x for x, _ in edges]), np.concatenate([y for _, y in edges])

    # =====================================================================================
    # Part 3.  Verification of the sets and edges built in Part 2.  Everything the proof uses is
    # checked here again, for the final list of sets and the final list of edges.
    # =====================================================================================
    say('Henon map H(x,y) = (1 + y - (7/5) x^2, (3/10) x): certified lower bound for h_top(H|K)')
    base_words, D = construct()
    wo, D, src, dst = tailored_copies(base_words, D)
    src, dst, live = prune(len(wo), src, dst)
    nbase = int(live[:len(base_words)].sum())
    words = base_words[wo[live]]
    P = {key: np.asarray(D.pop(key)[live], dtype=np.float64) for key in KEYS}
    del D, wo, base_words, live
    nset = len(words); nf = N_FUT
    if words.dtype != np.int64 or src.dtype != np.int64 or dst.dtype != np.int64:
        raise SystemExit('FAIL: word or edge type')
    if not (0 < nf and nf + 7 <= L <= 62): raise SystemExit('FAIL: word length')
    if not (nset > 0 and words.min() >= 0 and words.max() < 2**L):
        raise SystemExit('FAIL: words are not words of length L')
    for key in P:
        if len(P[key]) != nset or not np.all(np.isfinite(P[key])): raise SystemExit('FAIL: data')
    if not (np.all(P['lo'] < P['hi']) and np.all(P['B'] > 0)): raise SystemExit('FAIL: degenerate set')
    for start in range(0, nset, 65536):
        k = slice(start, start + 65536)
        det = I(P['ux'][k])*I(P['sy'][k]) - I(P['uy'][k])*I(P['sx'][k])
        if not np.all((det.lo > 0) | (det.hi < 0)):
            raise SystemExit('FAIL: degenerate frame')
    del det
    say(f'{nset} h-sets (parallelograms) with words of length L = {L} ({time.time()-T0:.1f} s)')

    # 1. Strict separation by the current symbol, for each common six-bit history.
    sym = (words >> nf) & 127
    if not side_ok_ch(P, np.arange(nset), sym).all():
        raise SystemExit('FAIL: an h-set is not on the side of its symbol')
    say(f'side condition: all {nset} h-sets lie strictly on the side of the curve given by '
        f'their current symbol ({time.time()-T0:.1f} s)')

    # 2. Verify each physical edge as a shift and a covering relation.
    # Multiple choices are allowed here. Resolve them after verification.
    mask = (1 << (L - 1)) - 1
    if not (len(src) == len(dst) > 0 and src.min() >= 0 and dst.min() >= 0 and max(src.max(), dst.max()) < nset):
        raise SystemExit('FAIL: edge list')
    if not np.array_equal(words[dst] >> 1, words[src] & mask): raise SystemExit('FAIL: an edge is not a shift')
    ok = covers(P, src, dst, K_COPY)
    retry = np.flatnonzero(~ok)
    # This is optional for the bound. Accept an undecided edge only
    # after checking the entire covering test with the sharper inputs.
    for k in range(0, len(retry), 2048):
        r = retry[k:k + 2048]
        ok[r] = check_cover(P, src[r], dst[r], 64, exact=True)
    src = src[ok]; dst = dst[ok]
    say(f'covering relations: {ok.sum()} of {len(ok)} edges verified ({time.time()-T0:.1f} s)')

    # fingerprint of the construction (information only, not used by the proof)
    hsh = hashlib.sha256()
    hsh.update(words.astype('<i8').tobytes())
    for key in KEYS:
        hsh.update(P[key].astype('<f8').tobytes())
    hsh.update(src.astype('<i8').tobytes()); hsh.update(dst.astype('<i8').tobytes())
    digest = hsh.hexdigest()[:32]

    # 3. Build the graph of nonempty sets using only verified edges.
    del P, sym, ok, hsh
    assert nset < 2**30
    src = src.astype(np.int32)
    dst = dst.astype(np.int32)
    src, dst, total = subset_graph(words, src, dst, nbase)
    del words
    src, dst, live = prune(total, src, dst)
    nset = int(live.sum())
    del live
    if not nset or not len(src):
        raise SystemExit('FAIL: no symbolic cycles left')
    say(f'{nset} symbolic states and {len(src)} edges after pruning')

    # Spectral radius of the symbolic adjacency matrix A (edges counted).
    #    Collatz-Wielandt: if v >= 0, v != 0 is an integer vector with (A v)_i * q >= p * v_i
    #    for all i, then rho(A) >= p/q.  Checked in exact integer arithmetic (v_i = 0 allowed).
    if np.bincount(src).max() > 2:
        raise SystemExit('FAIL: symbolic outdegree')
    v = np.ones(nset)
    for it in range(NPOW):
        w = np.bincount(src, weights=v[dst], minlength=nset)
        w = w/w.max(); v = 0.5*(v + w)
    if not np.all(np.isfinite(v)): raise SystemExit('FAIL: power iteration')
    w = np.bincount(src, weights=v[dst], minlength=nset)
    q = 10**13
    p = int(float((w*v).sum()/(v*v).sum())*(1 - 2e-12)*q)       # Rayleigh quotient of the approximate eigenvector, a little less
    V = np.floor(v*2.0**50).astype(np.int64)
    for it in range(2000):                      # lower the entries that violate the inequality until none is left
        AV = np.zeros(nset, dtype=np.int64); np.add.at(AV, src, V[dst])        # at most 2 terms <= 2^50
        cap = np.floor(AV*(q/p)*(1 - 1e-15)).astype(np.int64)
        if not (V > cap).any(): break
        V = np.minimum(V, cap)
    AV = np.zeros(nset, dtype=np.int64); np.add.at(AV, src, V[dst])
    if not (p > q > 0 and V.min() >= 0 and 0 < V.max() <= 2**50 and np.bincount(src).max() <= 2):
        raise SystemExit('FAIL: vector range')   # so the sums AV are <= 2^51, exact in int64
    # Iterate with unbounded Python integers for the cross products.
    if not all(int(x)*q >= p*int(y) for x, y in zip(AV, V)):
        raise SystemExit('FAIL: Collatz-Wielandt inequality')
    say(f'Collatz-Wielandt: (A v)_i >= c v_i for all i, c = {p}/{q}, so rho(A) >= {p/q:.12f}, {it} corrections '
        f'({time.time()-T0:.1f} s)')

    # 4. h_top(H|K) >= log rho(A) >= log(p/q); the logarithm is enclosed by mpmath interval arithmetic
    mpmath.iv.dps = 40
    lg = mpmath.iv.log(mpmath.iv.mpf(p)/q)
    units = int(float(mpmath.mpf(lg.a)) * 10**12)
    l_str = f'0.{units:012d}'
    assert Fraction(l_str) == Fraction(units, 10**12)
    assert Fraction(l_str) < rational_log(Fraction(p, q))[0]
    assert (mpmath.iv.mpf(units) / 10**12 < lg) is True
    say(f'construction fingerprint {digest}')
    say(f'h_top(H|K) >= {l_str}  (total {time.time()-T0:.1f} s)')
    return l_str


def search_hints():
    """Unverified starting guesses for the optional third search in L.

    Each three-column line gives the shift count, the trial radius in
    thousandths and the number of earlier positions to try in addition
    to the last. The following two-column lines are guesses (x, y)
    multiplied by 10**15 and rounded to the nearest integer.
    """
    lines = """26 310 6
1272538517376384 -16791614137920
-669242384684369 -362798776460697
703814548279270 -4059751296874
1269458840615736 -22474032491908
-666952116702530 -362015568923199
-666942570784041 -362013725762852
-669240815293260 -362800182298466
-666911062266538 -362009013852471
705682776174797 213573477885
703816002169352 -4056851392038
-669227413400902 -362792407312828
-666926768584635 -362010639613679
-991404654855575 362473777622706
1272214452372755 -16416937863890
1272214461179784 -16416880477396
-666964018086551 -362020821465326
-669246458905545 -362800378457387
-667006791336094 -362028888923616
703814848659659 -4059024087642
-666929979808511 -362010742000322
-669222080671002 -362787060108799
-666936819329038 -362011580579329
703817232347854 -4054274761067
-74702258286991 278536542746221
-660075136590318 -361960071802649
703815601380258 -4057655679549
-663057022047096 -361655381114378
-660042498668720 -361966009497946
-660033192166651 -361967429721022
-667006883736829 -362028794981752
-660045733248251 -361968754953308
-660037736536813 -361967995774768
-666932873549079 -362012705008459
809014907450394 -178774364831882
809013818020937 -178774575221719
1270363199305530 -24359507247294
-669241636063456 -362797761831879
-666952064742957 -362018689566171
-666978735654052 -362021154769826
-660048911850267 -361966571521083
-663042562550262 -361654101450802
-669234070359176 -362792125600299
-660038262804714 -361967768064258
-666918923962479 -362012547782271
-669252979333950 -362801087429813
918257955702111 122709036193399
-660069299130742 -361964418569775
-663027607169964 -361655480575344
-97888704156636 243110550711531
798168463399906 -180846956055805
798167234599761 -180847190399402
-662982377269994 -361655431047999
1272301232619467 -15814019814301
-69986496369423 239043478448356
-662973383839203 -361658614148367
918251762147416 122717770164248
703815200087857 -4058454325541
798167610809738 -180847379088325
809014873407545 -178774282485962
809014324823876 -178774388428126
27 310 6
707495913421 -294317086769599
-13770988486728 -295950915613038
810381938428470 -178504090284932
-13875333053437 -295960676256166
799676019544898 -180568078033212
799675226048843 -180568229616399
-74960190705758 277321445660701
928449568168867 132137612374016
799651573580470 -180564027925474
924310779215619 133053238337550
924310343637493 133053334284014
885383115689 -294293389114636
799658140531922 -180565484616447
1056098603509 -294270565534894
8389605915154 -293438438444212
-13873126712682 -295960421709100
799659463317345 -180565236228731
799660897106825 -180564962327188
807554783981919 -179051334869799
968143675741 -294282342817916
1232073122939455 -21646788996172
799658164916019 -180565445501154
924308410373935 133054761467155
926007831752126 126433804094900
926009148543178 126433522180819
1269651133844073 -25497329386466
1269651136118474 -25497324217242
-13776033399425 -295951464102973
-73960162814995 277199328936641
-78729040818014 277709919628578
807553756719680 -179051560901390
807558920396477 -179049249769216
-13691993389510 -295943644458242
1270852593080203 -22428820837527
928459931860797 132139236955881
921903259500574 133583516831786
921903223772185 133583524671214
807536424904269 -179059547461970
807537431069884 -179059353488744
-13874985332271 -295960631487073
-1280617387742354 380863253402757
1270762903237022 -22740542620754
3070317707604 -295325236369239
928449523315932 132137570544105
807536833909410 -179059553857702
922448824962639 127193157359833
-13654361628675 -295940158599753
919085528558137 122536412236919
807569597203173 -179044324664254
-13815245661396 -295955079171521
1067176166692 -294269099096185
799655025438781 -180564809313863
796800522211841 -181107893192500
-13863373349582 -295959531498699
807569505115643 -179044315460150
922449030915190 127193119450032
29 310 6
797143970893424 -181045086502244
929445396265548 131916460428358
929445338349034 131916473293594
919630254611126 122417937712068
925221523836450 136532749809646
925296753233594 136469933587149
928268647862592 132177601192016
794708677833822 -185782669153005
808880518696235 -182874999323019
808689875605524 -178837118403408
797860009727813 -180905926196683
808238499912268 -183293073784775
798128217532823 -181013965198798
930201551787913 135472080804241
930200753188203 135472251694161
704603484594766 753572538740
930197246443474 135471175282126
928274479751652 132178332103386
928274693004335 132178284825514
797859946810064 -180905782664317
797860235697715 -180905727590199
930022590698846 135433236581646
930090460317501 135447548932820
930090241740964 135447595712723
-979108074230678 349295075161203
-979108619856926 349295134018890
794632176288979 -185736642859838
930197362124315 135471152084083
808925949895874 -178942966072517
797859967495461 -180905778720812
797860214999917 -180905731536070
808925948975216 -178942974480898
-989340865736588 350434997046296
-989341461620278 350435061453595
-1716054295639 -295860338321971
929444645889803 135336599616054
928280440918035 132179034591577
928280253844185 132179076064411
-985738062129336 359876991359673
-991693756729027 360318553295435
808225709413111 -183301122754869
-679313335270668 -363696883602315
808926753875308 -178942550158305
929352594201935 133384180152323
923112011455689 128315524247970
808702961744333 -178829852111915
924443816648498 134453399473390
925344459966874 136431166579114
920499370835833 122228265440150
704586155265963 713982251523
925344659114335 136431083931736
924443720451278 134453437115464
704602198661618 750641616197
925303354791165 136464464064396
924446672248076 134450835770247
930523062093549 133128482477989
-1935756614900 -295888084264565
808690036512571 -178837002836813
798494749705909 -180784711530876
928926840397278 133302435998186
809337647135615 -178704799935060
809338168041029 -178704699296505
924493936405007 133011969445820
808227775584296 -183299619632324
-985738073011641 359877006499435
920293848476956 133934254600936
703575812913500 -4527961247770
703574578244720 -4530349603862
808873541625241 -182879653632933
930089838758433 135447681958548
808937988199495 -178936126751658
-990714371672954 360244960216603
808714439103721 -178823580835249
-990656555364354 360271079550066
808709962278528 -178826023385701
798128222383928 -181013960856201
798511290327392 -180790345169236
797874460914593 -180911793039180
797874218167282 -180911839315874
-991775679846214 361901153062308
925237664988112 136519153913404
925238278735472 136519023518244
925222744950166 136531800240867
-991776624857770 361900605020569
930200867692268 135471950703284
930200189063755 135472095921028
-989340925620015 350435379737063
-990714268928904 360244938424055
930201047976393 135471912367239
930200009981551 135472134484741
28 310 6
-61986175639149 277333539635442
925909807275398 121035625050270
925909688826433 121035651126109
809307142021709 -178864862021958
809295940573869 -178871539669338
809296858431629 -178871362439169
929510680848681 135612823372892
-16898622489261 -297683213529049
-16389005585360 -297496899344000
-986476084468764 348704465750166
797753524424516 -181085103629039
797746844006171 -181082301131795
797745906076048 -181082479832139
-980900135034571 348090297138056
929531281865668 135615270054743
809307161970280 -178864855426473
-74179083185776 278480693129957
797747088078735 -181082254787166
928027078514746 132231149686850
924037490950006 121324659319196
920486303558350 122102028064589
-647821889444365 -360853089796521
-658646691461 -295745343471435
-473956849522 -295721376692599
809295918689771 -178871550649991
925892267127056 136391313406294
809295784230614 -178871569920986
929371108861561 135597355276170
706045705858853 1686869354332
928027116625468 132231215307113
-647827558542172 -360849678834986
809684661256506 -178638872017348
809685581525500 -178638694150716
797508965480125 -180974274291913
928027326861917 132231168585070
-13876261914061 -297214348129484
809691096530220 -178634919669116
-74096918924514 277228398696840
918684843208572 122623692385318
918684887445605 122623682765421
929531399115529 135615374821601
-558359948336997 -274724884939600
-558359904010388 -274724879916717
2028238629736 -295445239761013
-16528347379490 -297508839502534
798934794611392 -180704896003873
-13682520010137 -297196327325535
440461261559113 200063243379730
443515570036793 199697306245414
-16519631917852 -297508024380379
305785879407048 211151359053483
918829263953387 122450428371560
918829405704020 122450397514076
925918432086836 136374531077368
-75789110153849 278805623839039
-104848787197086 243480214404113
928039938455384 132232341538685
797753964349186 -181085278001049
-681131308551645 -363310840841138
-681131630250750 -363310870239607
923997604344259 121320454795654
929531001800897 135615459735855
-73417201078457 239548543845294
-74206493676150 278484038297684
-75646052772572 279026926772979
797746959708671 -181082279246512
1080414535732721 91782229635202
797510854971954 -180975186695071
797506775474535 -180973254032804
702891195859711 -5525642839278
704352301446562 65200729035
-72135999903195 239359948264526
-72137306564623 239360140102155
924874931424445 121140607331758
-980996508023502 348138934409108
924736350604294 132958471539691
-8675169252923 -203713610221289
929383966202038 135598675450375
443506330280184 199689436216339
443506276742857 199689442645849
924404115487655 121373834517462
924404476355827 121373755279934
-980901077352401 348091190410149
931978739318012 134819950242930
-58124120513898 277113545966535
929383995851761 135598669111324
920210714799463 122291067153442
920211009817389 122291002833380
929531668314671 135615359981425
923971159915468 133156887672279
923971256817752 133156866347688
931726031167799 134700977772003
931726106441354 134700961595215
924018379864106 133117631894029
924018561802899 133117591836614
-75649157347708 279027259036982
10843044125472 -293160554322884
10843465073268 -293160506336323
-980979866257882 348130593400176
797753783496025 -181085200765464
-487987032725 -295723204798381
797509817735120 -180975384353190
797510750290864 -180975206643200
925892905212818 136391138018195
-15167580711861 -297532941044913
925918102056527 136374518954444
924874617400391 121140532964026
793899987050540 -185930058547988
-15170711009846 -297533219881929
929511090773215 135612735702939
19 310 6
-43212143192865 275318130037760
616720649098580 89639526958065
1210069877154608 -74281650312418
12 310 6
514531378477782 206489192286718
363112065788632 194125349182528
363117850420940 194124008259414
513806887253942 205621771887338
971346757511226 126377014482589
971019333625405 126451716584016
967426363587711 118734373721839
967442772118038 118730696194468
514462873318982 206634817098019
380383848150163 214215595431647
380389144637975 214214945049581
783402788051824 164073876927128
380390284252346 214223750763659
380396365709598 214223003988563
514369705362208 206512554856387
514743118415597 206816392049696
514227681109026 206532902581621
-656410280096663 313898874468850
-656401445803806 313897870093994
-94727501041990 -216301510079616
514464379675810 206634444183422
-559893925524814 324696238295478
363227422669154 194248735994031
388529378273474 223970500148714
513651888508839 205644127577299
357924695683635 188245533395668
-559611931934468 324687768748497
-656388634854404 313873731803599
-656395052268370 313874461332815
486953790684005 165177267663427
878604991374787 130927766955865
514574895931384 206809029778176
777174093169122 150236214133524
-94722201069072 -216301196537333
374739445614325 207552262887493
882495135542002 145339330462847
508417029584465 197610092472959
508733637609770 197566807396477
881917665498700 143221667490282
971192500727076 126417666216292
483654218471623 160344448602323
964088750455719 112345474827879
964445277768197 112261314696881
969937203750039 124233645303812
970270344388301 124155903020650
970998148065392 126408220969592
971325679939492 126333470531917
-655875086824456 312984278922223
514612311815861 206613248621152
964022133465858 112210816909588
964378587272392 112126601617584
388528805699856 223970801859766
882480557160956 145347219352375
363222985664589 194250163201687
971179423863067 126422386017250
971193332124213 126419212949955
483655733739256 160346185038240
387220448920698 222396254601024
363205840710588 194223897573708
514441444644027 206863680411768
971022823053869 126458011724714
971349470524501 126383489492375
-560168667304532 324720838768540
483654514476718 160346509863560
388491386862829 224168820089130
970819466394351 126041425200935
971147901048833 125966341760049
882457907769626 145351758177006
971215718420635 126103798909099
970885371912667 126179264179244
374598628632373 207392144442527
-896513911513181 340390070159628
-897253074807135 340469924219643
514380382663346 206508060596400
363227546862086 194249663084664
363222744405259 194250782778568
388657977300202 224126980684993
388652740707052 224127674427737
882398969493637 144943393940226
783400514718511 164068132082707
513312022933344 204858031855871
513807585046972 205622804948692
374594495813159 207381211771889
363205248804880 194223552532069
374592974598170 207386954145280
374598095745234 207386437829360
514380567912145 206508359494849
-656410090584266 313898052589137
-656400645933793 313896978828345
374589036349269 207381762314533
513312392219851 204859800606921
-94727950897679 -216300255650650
971193568605738 126419358716516
971179361951804 126422599856371
777867687951827 150231604786676
387798182185490 223086801526404
387791949104936 223087632242461
971193590246582 126418151601191
971178289217245 126421642438872
970110372432477 124191156914946
970095752814779 124194568617766
514381958141390 206510791313795
958565260500862 -146771219149667
783402587389948 164072935738615
969572674134676 122720192170058
969236491175475 122800335282697
379758216966634 213467301125138
967605881511763 118692180754477
339523710028884 168018645921084
388515306372037 223953785025275
971158486761170 126345297380507
971142697006880 126348901591439
513957018542254 205600088806194
513651338010076 205644207019637
127781705865702 -182084536866396
607694947651950 93381319322050
-94914319429155 -216258300702126
969571651193429 122723518957916
969240217783172 122802524323435
127789243706318 -182084049599633
881976818419180 143371862368337
881967174732319 143373828521749
508256227013552 196836842848856
619164632263786 -215287338312678
617299178310152 -215578015597925
618997327091040 -215050977213675
357921301047234 188249078205282
505123628787074 192060439585658
339499709124671 167994228971313
339495493022284 167995123111586
-656403206812151 313898713580300
339524236901199 168019647364325
374734032248398 207552449565119
374739574978965 207551885073799
971176285087204 126421378729048
504872010477587 192093479058921
-656396606553559 313873898291443
-656386165888890 313872711405748
507939035810807 196880207568820
880276566961019 137053975613390
880285106050417 137052287694141
967264240160734 118770859800524
967604604128911 118694576703882
-94963715655356 -216264564177738
-94917012423323 -216257916039924
514382831346478 206510478195732
388515212432817 223953793779197
388509321473956 223954574080872
969385487126298 122734351358602
969397453882188 122731497093215
882479297337016 145276226007753
882487726033069 145274536174820
970820452519751 126044654306969
971149934021746 125969332859070
-94963625018417 -216263570801941
-94923632637650 -216257877970525
388690028443969 224173219647126
514741632440017 206813362147209
514437161849530 206856979862693
779405310194948 155793756342768
-561097111849222 326382844814324
508732879521142 197566920887878
508417802201823 197609996694380
782616517728457 163816571424355
618957674687760 -212092835551935
620818557243433 -211793818884479
339524811418628 168019989403423
388665257391729 224142892074598
388670597611488 224142184630537
881648397166086 142150276730335
881639820711021 142152047977595
513807800959681 205623290397768
882388663526620 144942047239663
-655879399636343 312962369585504
504800715091002 192102825030285
514450973044133 206617085413992
514550624338456 206795086899505
970974746919060 126009166715790
387790713058627 223086120762049
504800071867144 192102906681850
505124128848588 192060376822286
339030986248452 167495792847105
514227310010997 206532958412905
744659878334426 71191899116547
514410793086361 206815119976233
-94740561011044 -216302868026296
363205478242684 194223499551795
486914770785405 165119034227657
882397238099080 144940242129669
388693502415680 224168809976775
513795027139551 205623469823960
970096369986884 124196503082934
970111572890945 124192955305357
684651748200635 -71497049337956
339495920228315 167995829310529
339500521461051 167994853495934
969223911998199 122770412410359
969556465523647 122691088478951
967413174058325 118710746536603
23 310 6
1145697571019079 -89331160012769
-1056046620881047 366471503800424
-907095829375400 -383575357777861
-907095687131173 -383575345931686
-18158670089177 -296443851309487
-306031127449971 270884200739428
-303170122320925 270496781189524
-534524428331820 -272028910747650
-534524298682502 -272028895939323
1141367064540526 -91154068911500
-1146914251055313 369592323960270
-1146914545187492 369592269727142
-534524871485050 -272027932442493
-864939701860097 337001318754874
5118061570980 -293815838245146
-534537821616722 -272012841929288
-534537419241272 -272012795906258
388626039929065 188347956075904
-1056082291045071 366602945660110
-993033663963301 362531080344293
389728744223569 188121245032757
1141367001411113 -91154281081594
-534524149691237 -272028891683390
-534524558078303 -272028938328716
-537694881951604 -272377070581132
-923454486390216 -384962911922394
-923454550233344 -384962917161129
-577621008398624 -276899641416615
-918814176323238 -384475711069677
-536345022833069 -272236105693303
-534536668049948 -272013714837790
-534537059109524 -272013759570225
1122114143175127 -98761102562306
5115695341354 -293816178337519
-561078313694550 -275034109386628
1145697458806214 -89331389230486
912785635779882 -162595192999770
1123195054062543 -98367675803270
21 310 6
439756815158219 206744403985515
-862699970243931 336758298455082
-916204801148205 342545974833468
-886813827505126 338207570990485
-533323392449187 -271891593014186
439750652648684 206736163093862
-916204962609052 342546305557773
-656378496863015 -361041792276563
14 310 6
149093373570526 -277079790938121
-168957479062574 -312955283221182
-302807926096791 -244144102216770
24 310 6
-1280677581677160 380879506718446
-1282572786517040 381736615483096
-1282572797322103 381736614665128
-922998024086481 -384925424543395
-907957006964168 -383546290023775
-1280677371287956 380879444112754
-1280677537258446 380879493579435
-919504545709806 -384536797751406
-906753298531219 -383444403445845
-906753437320080 -383444415741839
-1143215811032852 368466292762352
-907956954210417 -383546303694993
-923025325237105 -384848491973579
-923025338889081 -384848493187027
-907921910725890 -383644165640748
3940778186910 -295227862867163
-919470018167428 -384633933836041
701915025839445 -4993885348613
1123331426451873 -98315892716635
-922998708091344 -384923489546967
-1146587488991068 369641283170453
-560904153687839 -275024989595461
-1280677356922606 380879435493791
-907447504471986 -383501216440600
-539197285352593 -272562018848030
-532511181508644 -271781530334379
360377539576642 -138089438842759
-535076043089772 -272075405582620
-1280677772595558 380881038253631
-1280678004720773 380881107695648
22 310 6
1125013737612265 -97658074044093
1122527718133613 -98604257589759
-922021031844463 -384844987060364
-922021699907714 -384843186604048
-535529030238217 -272126258773676
-917455009682462 342680456304720
-560704821846088 -275003317195228
-560704912316992 -275003327419115
915639324985288 -161992873900136
1121901590471876 -98841215873943
1125007569316967 -97676456423240
-535516610086413 -272141166143108
683400404701014 106850877742922
-922021401862564 -384843894130204
706158463481671 1560528861627
1125013939247082 -97657484690314
1141820909952629 -90947674198674
390689161082796 187900027987063
-1145933111383340 368797115144254
-864561617633257 336958511941180
16 310 6
-368450266991001 -333499502905176
1181935302049344 -87425619075597
-811458600425417 331173229790311
300604901318844 -257907718340150
431361451552224 -121956286981142
-896535881875599 -382708063923119
576372207002844 105214885280292
431361008183109 -121956869788020
25 310 6
10207175850602 -200767293705850
-924150556513907 -384948837694291
-1283121021336738 381682306704963
-1283121036762267 381682304693340
-1143949213522435 368640854872549
-1281819529577468 380784507220708
10136549895385 -200776321245751
-1278235783097934 380697575046280
-1278235836688445 380697592031161
-1282085357515886 381767034416448
10146129182441 -200775113142440
-72749171659230 239450563075373
911364001309438 -162893694006757
-924126199989819 -385017952873533
-924126940857294 -385015771512499
-924126861680414 -385015765054081
-1278561147806035 381182524438903
-1283705698327864 381088355434685
-1282948388424852 381043710516522
-1282948366965202 381043704575004
-908112462074751 -383560128103809
30 310 6
1199714425444031 29219204564084
1199714503173757 29219302608817
1168117894589548 -79041638594361
13 310 6
691840025275659 44834511991110
15 310 6
1119917840187273 -99602799387560
20 310 6
1028206200293019 107825593050749
1142696406688028 -90581148077940
-561380074429864 -275066844300068
18 310 6
399570525836192 185828144596835
1121643597374093 -98938525811440
15 22 0
-905038646267996 -383403759014402
647084497275092 -50682248952107
647139219708597 -50561209281222
-371269923041715 279167422468228
-905086757872299 -383271589116304
-354464816337861 -333084712362062
-905079213992964 -383292103182144
691839698622860 44834906177265
685410117511111 171507749774853
-818623065603239 330951034296290
311330078730797 -256651847569180
391357359998558 181212533205803
1130655259136378 -106561825402719
1197144336383328 -62512235675131
-720872208218168 -367431093272277
691289274121786 43627884558318
746164522547106 167897118424271
457712698833105 -239072798342201
741318867236348 156600016045156
477909721871352 201731699928222
477913460415482 201731201521349
714078384447169 94262831098639
1130714561758582 -106386111122763
-371280233538981 279176716753239
-720996852667643 -366936445777570
-826621792964030 347501070370841
-826622607272757 347501136434472
-819138273813241 332014509906886
743617645792660 161951002853999
453183144426940 167509291837689
194391401407202 196249540950697
545873626320219 200106525606809
-720996767445587 -366942720368560
407294887360331 -144904723313710
-720998138937725 -366936212274158
-372146122393243 279988427252392
560064898163587 -221332276767168
-1256350140774855 377207109675247
-1256351060353175 377207843260543
747091319299694 170061300165781
1228262306885615 40544848137283
711558222020206 88599076293010
558313500551177 -224564530467697
-905032463012181 -383417397281116
647141159341347 -50562433711173
-905084114742744 -383279206043743
743252246414142 161098266438142
743253925665526 161097981225887
711557861153418 88599238955920
743618754792701 161953621798856
647472703557307 -49870958197296
547071669131795 202083154386068
407291053912285 -144909442554746
547081703052340 202099817639628
298351024184796 175929696489028
298349665306030 175929970137173
572261005367768 106707125560411
691794175267378 44737468804978
258084736981742 -158891599057428
258090669155773 -158890471335402
-1145089005666359 369741271215763
-1145090167197698 369741230469012
-372148303526452 279988267484139
-403011061971100 310270542581590
-403009996712554 310270441824650
627487555733411 -90842013632644
-403872147090082 311154966151571
-403874190583571 311155160473189
16 24 0
-855505789193728 335977184730625
1216989549397531 -70271735905961
1269529715683450 -969185515205
-302809619981436 -244143000001945
-166048174147782 -313897670281867
1216679730479103 -71299419728938
595090983112429 184510335924143
1269529669048444 -969046586645
135173660807173 253844980361442
-1223146434789594 373524337183377
1270095675896025 996543894693
1216685344344555 -71281565005497
1231395892118611 -22126418746799
-166052413836925 -313896692775070
1072904012457409 100288351953482
1232502179467161 -18406731383599
-277998939327431 298931523757265
137514836819050 254948273716578
1257360506682466 -43012841443516
1257360819770584 -43012525976382
138640025793670 205495145319548
-1277597248065308 380072750577575
-1223160702105071 373576941753045
653850849078882 -82393564315510
653852871970070 -82392888241732
571668291915098 142933396451642
-589466719560321 -278229554301358
314210975289703 -147701611616614
173991204224243 224321639723182
173993367403334 224321218321804
-1224728903509074 379069904749236
-483012573413913 -266081883392920
-1277568846055198 379967896713235
174002121970502 224326519688857
1034178341909525 94340030478174
-1223161053229301 373576917826707
-210206379689422 258836862221728
-1223160504238245 373575593681145
1037172678847046 102146187942197
-440958463954816 315423743167009
554142987146348 112819502436120
1232500423594713 -18412819772395
145281687183501 -279180194544431
588059294816870 -216993329083150
568994841780081 138283676467470
-483013501616069 -266081692408905
1034238055029177 94495655577868
592579942132901 179979987325878
39161387379424 221796645428105
-1223126526744955 373457120524354
673080904669900 181230287118443
586351456615423 -220341312922727
522023446034686 122832921993052
1231397436311659 -22121032889465
1034177699066646 94340208066981
-355204562195239 307293784940843
138566232601308 205460352554262
1037187201790025 102185099994714
574638350426112 -80917631121495
599683385062075 192841511847041
586353325635538 -220341110224285
-387989949302776 -254762185197063
-1277999197513744 381555874341841
298326057835611 175907148866077
350558587638318 229170195560603
350559467151924 229170081547181
-826622685848048 347501167930270
1130660404509008 -106549429558725
-826611404812457 347479649725083
-818595825666638 330896832973448
193679968808306 195793288159726
298326604833190 175907052891910
617664485095194 189177080373425
194425147563316 196269953324896
-718082327650658 340135234450000
500964181588576 128895070408626
484449517157145 211064769340127
558316204152115 -224565706217375
-818596517720929 330896381759399
298371253928180 175949158072233
545875026936503 200106345838750
-403868121673563 311150843391492
258303584792051 -158707140626213
743623082303678 161958998300112
547102337810302 202133369376969
298865891969700 176417830220713
-827520624926796 349369637508955
-238953486883638 -235963760408341
-238950642829218 -235963388070453
-826612415616041 347479731702889
741274677765210 156493636579786
1130659894529188 -106550585098313
298370466820403 175949294608231
298325273217736 175906648581333
1130689073610968 -106459632922341
-819138297228480 332013165931263
-819139066970441 332013250060027
-818596831788515 330896929505611
-826611772157397 347480459870638
298326077153674 175906486687307
1130657048694124 -106559409463045
746167992333358 167898032208089
1130657294124770 -106558222761951
-818595572085556 330896180327682
18 24 0
-144017296388260 -223207517312098
985859980222205 123023841766809
797354873316917 -185299433845327
1033705042585186 111324376528027
707429990795608 18154111112564
-826744959378246 332843975386807
640350383595638 -211952574666155
1267853988879991 6374238598641
576015938112530 104585608646097
-342025568970637 -330858199125835
1222233284247315 45069455340433
-553636367480412 -352192969043144
-1154775464525322 374570533632066
-652005447047395 334477259008531
-1152307151395073 365913849965885
664853858337908 -40689053856639
373487611489793 191728564356460
-1272273745722998 379211670183213
1222229013198182 45055209631313
-734470345643776 341578728255255
-384630364286096 310101939783964
-699035887016389 336880610408782
-108949024330435 -306502990702269
-1046325780597320 366667912677080
-269734890420006 -323502474898232
-269733026417867 -323502283110702
850790315854715 151504419844122
-493023307872168 -345690806397838
-886867906897262 -381883156355389
684867912565462 -204772209888417
-384639299854532 310110377878573
-274644076419112 -240547767921688
1272711567069917 -10356455360626
581220921365078 103534661120790
-529859962983894 323610250029084
-835931717781934 333846907334151
-135288373287252 283690217475118
-1267526039462996 381484659122473
1024316727794555 113709832868835
-493015538841271 -345698984319194
-930600173230006 357706243230190
-347965354711114 276228457074321
-135287399447598 283690140679532
-274642011447436 -240547501949837
488028708686902 131834805589881
349976019700981 209737967997393
349976533182068 209737923187813
335921901080180 231060715737906
747755925003682 -43204736307279
-493015839244167 -345698926333684
172024818009415 199697956833322
1119917699604588 -99602676687614
1119917263083062 -99602839995887
562507183704441 109997826081956
562506848700696 109997938831894
996440239999491 112050750581833
-1127207114278013 366023955873154
740470310040296 -191517126370158
1227636906151414 525859601317
1227636970877750 525737358622
1266597950385540 -31593261663483
-509630587976854 296821487099276
488425186083816 132422343193995
999672219209824 119673325776727
615582368724083 90179046116100
282545075427206 179055498747887
846109662422806 137410102411101
-494004110367357 320332148065919
1022573160198041 109297333048406
-699997238571360 338638140158804
-554457707131178 -274282368751826
-922958753853391 342049694248821
-734470684186927 341578224485853
218687146882743 -166091810564190
1272711586469303 -10356394817990
-734474237439778 341585488894148
-234273357386134 293823685278265
-234272664904458 293823615696993
1023223245262951 110940466751256
-1129136320192697 372740500793965
-1129136526042414 372740515486490
-347965048789299 276227882627703
-269724242115693 -323508986905464
862793461042604 -168031111660480
1142559783465958 79073347560073
5129695904903 270288430625360
5128928176160 270288515049863
998008147659078 115744116239534
-733537948401033 339804667716980
-835932068134021 333847595943966
1237951054083739 35239619722864
-922941030620998 342013602757115
93943674537211 258623521744156
-699997571941039 338638714974249
-1043194051307862 354613419906566
314467389719158 172623969034791
314467776060127 172623889659767
-529860340341948 323610777922674
-813809828604003 -375608380230431
-1043644745192773 356340162555168
289506444479832 -152808154921865
289507966440686 -152807854903731
-528589610740421 321894091020425
-886938980790696 -381688454978580
-922955717107138 342042914126442
-886938676588509 -381688488620374
-1046322303773551 366654110321194
557205547043574 198420473094363
-554456734308024 -274283461644098
-1126401157356250 363221828767853
-1126400766747998 363221788132756
739321564974706 -195602733482717
349976775484536 209738272285537
349976402220901 209738304860547
557205015847076 198420525751240
-930600142482434 357706804196467
1021313224517597 106116169642470
-194636370822338 -230037026164323
-930594288769182 357694617920431
-1046074235774572 365697172777358
-1046075600673127 365697277885840
282544271978805 179055657569430
369777143253099 -136141948121320
-554457488886342 -274282260156933
-922945459425237 342022183297711
591421823356237 193242228635100
-508971463621020 295968405849270
-508972174610181 295968490260571
-813809701841688 -375608570341465
1024316853421722 113710089469768
14 24 0
654529103280341 184231712976655
654530597470800 184231473132959
392755690432802 -245578987024706
782935866170754 163759439193847
339030498486236 167494864086493
14 22 0
779725920730900 155737425815195
338916574839969 167573282063021
882432173021582 145098013620691
882439016004829 145096641075610
-542700581672879 300719201759872
380388549113384 214215021043556
-896323763735026 339256286853406
625369148661777 127019621991621
1086185764429907 -111387258458481
1051309785949923 89497497407078
1051308192286219 89497958579008
782993103730846 163901558903471
-1071557030621306 368558792923173
970268162146764 124154314777045
339498605686218 167994472311855
388476585951386 224150965657893
467664855396044 137367720937282
967594045867709 118670038183257
1149061596047503 76253960426690
363225743106857 194249519543325
388524561332526 223971136609678
620815819459773 -211799602891756
-466368747608994 -343121132095987
684086795546900 -71708813709386
374587771123325 207381101067277
491009753140238 -106338669913197
-1071551875786600 368541950745659
625367708883637 127020513894798
467634821205543 137325058905506
-542084546085274 299874635703436
-668993490075526 335909546468884
483652588812792 160344958408280
881646816122374 142175837182905
513321428326180 204873334427763
882389053766495 144942245254006
127784047690065 -182085386118071
-1068378346805530 357181112614064
880275627678180 137039421430401
880278579169013 137038837846537
964378408448586 112126221640938
388529035202573 223970544791333
783067947583376 164089428198971
783065596263145 164089848574076
490797828948620 -106667491458547
-530141571276928 -271510138431374
127781242828168 -182086283473560
1057122604348577 105167377597549
779731295191835 155750163898197
779733692428589 155749743476595
970184340072376 123984884112859
971214511278942 126104083618979
339031386538966 167496408788841
-896299117681502 339197135786830
19 24 0
1264056968380884 -35299198125763
962312237778610 119875961747872
397314374561676 205148809123628
-343986758337988 305756204402301
-1112382995081393 364163094653050
-744023534017644 -369017423904211
-406518139156132 -337278266420812
654474626545801 -46731179311400
939071135524381 131247073959156
-1102860559009917 360796863393198
-1111668924801412 361681925506284
939072592031439 131248736126831
575408280105976 -222000939738027
1138581939053063 80447679458207
567943191407026 108150858259697
567943381064251 108150793204531
665380518026375 -39559507709738
-1272273820573888 379211682862202
-801819222762510 -374565024994411
-801820188540300 -374565109191066
397731712699647 220988970097176
458415382740255 140350115814222
-651012367944956 332748822890942
-258837494594830 297871968159663
664850412160198 -40695636659452
-105686263721874 282202868497271
1138618736894526 80559382392169
1138618647208424 80559413107495
665381878569485 -39556649113656
707435078504116 18165106461185
900956480281140 141526522463540
1078700943956286 99173688813183
114899744727427 256206059782922
114900025722042 256206027211675
-578301921300141 327974438564285
1210708017691926 -74258945749764
476633539160890 135574677118827
4175447219623 227878289544987
-470780673684401 -264649630246362
985858153726171 123019599665360
1192332305194624 59722174792999
-32240267675979 274363428255187
575408833504068 -222000674294950
769135090879766 163813223528713
986556340712376 -146359501777193
986556640767506 -146359431120764
4173932408149 227878122038693
1078672011728656 99093069761673
1055159544381729 -129102028620421
263956302967701 240139195153040
575408699952202 -222000876373840
866413584171553 148535992579165
1078705367021090 99186416964493
1138581996111786 80447543933584
-172699096121037 253671554988317
1140098499860852 -103194388083792
-340871447594720 -331743732438174
-554217021414374 -351530430469684
1192359944332074 59810161134241
1112819255724572 -102217843679673
1033701239951454 111314305797069
1078705487935469 99186739795882
1031933583845037 106746763301835
575408438427712 -222000734047348
1144477454417794 -89831611847707
796395295656862 161735000186692
-1272274250542954 379213243690108
1192332338249915 59722217502304
-32439059936253 274364258082206
596847312903081 -218739123089935
-801819297926219 -374564597598272
-801820422249547 -374564695615141
373586837850256 191844841646084
-172788398939776 253706658787176
118162757837139 257560218962118
811384509110800 158996303435300
900956818912742 141526503896371
900969961042608 141598475563838
-553633430978597 -352194808846136
-553634582877298 -352194916201467
377536487489324 223686890195940
1067761228443420 102158791644188
-331984050549287 274218987501000
985862909484252 123030397353969
985863145899308 123030342048613
-1252016784337126 380753408216144
1128762675388400 83755026469517
1128762813326297 83754980817503
985863279864288 123030610958053
985863016591044 123030672546327
1140039245231300 -103374849827375
1138618792197471 80559560063082
1138618708484976 80559588732542
664850877557926 -40694631999518
1222233195378010 45069396473569
1192360061354937 59810567617104
-1078355497001008 358261635986492
953840887893014 130322642042830
953841230542642 130322566036320
1078700923517515 99173583990316
1222233043441857 45068907502879
-681597303789513 335388494802242
1138618783643498 80559588759670
1138618732342700 80559606328921
707435033145611 18165359264458
596847486263973 -218738913294462
596847827266823 -218738861005283
373586417211602 191844348482755
-144021427899751 -223206330185329
-144166045655426 -223164625023956
-258837411802235 297872093857362
1076251840304827 92328488933455
-1272963697820073 381745451948693
-331983840094955 274218958097976
118162418173109 257560239658958
596847186969731 -218739173640069
300604699961504 -257907919216676
-1272964187484970 381746968167238
-1272964057679408 381746764385030
811384449686766 158996106012537
377536178655357 223686915817526
707324295984579 17913012165516
-652009251695020 334483811582004
986556699543046 -146359234488916
986556441034548 -146359295362100
-397915329009135 -337354142444004
-397914905929856 -337354101193902
22 24 0
951424156442258 128482504864566
951424347650387 128482461640979
-920823219770998 -384670409639468
858824982413477 148020853292654
-841254727925017 334427305963720
329898977187331 -160000201061866
-573678602733529 -276465563992907
-573678440096400 -276465545711521
-965699543115406 347883318499506
-922321539233142 -384787695021799
-922321469731691 -384787688846565
-1050830968177343 366064468066265
362830407049714 -137590724733859
-879359985372923 338564228783774
-1084808488168807 358931067618658
-928485960897141 343869145859447
670086927590706 62069269598716
-746594358974748 324026928668033
1177903973116126 -88859433930265
1177903868756519 -88859476770278
-922293189728016 -384867419306370
-922293281022280 -384867426828055
670086788164630 62069437632902
356495517686068 195792918499857
909946541814590 136209121616830
909946495590664 136209131566654
809277545555620 156426250766496
713141006866126 174443424121229
461131012964506 203958929081965
461131115918499 203958915546173
1079901079671878 91538904042080
-1087092841286121 366952366023762
-335389167129354 -248282932525289
-335389226632059 -248282741456677
-1038510114862611 354127064957779
1152465498519233 -98678915310762
-693091833743882 318046747462978
-922322169767667 -384786070246796
-922321994645379 -384786054710222
502134504428106 198475975085522
-335390326467168 -248282040534503
-34307860375050 -207540180090464
-34310890462586 -207540628286971
-922293444376134 -384867115964232
-922293249829529 -384867099940392
370346898847124 192595026684965
-922293969482489 -384865604846770
-922293795674859 -384865590552315
-928486728456421 343871224527068
15 24 0
423401053643694 -123656282626974
333567799565686 211008773648661
-717154955135992 338401915499778
-827521296239401 349371083820616
-434533394888231 -260335439512809
714051863498557 94202445402754
457892604433283 -238803616519239
407295971258734 -144904509277097
-827520126976168 349370889399649
714051986080283 94202984006309
-354460149846503 -333088944938695
1228528832237216 41440504559292
-1143734086314543 365004326915156
-1143732861643854 365004199166148
423399762846098 -123656420708457
1219649846719580 11749674721225
1143282076657162 58121654689485
-1068912881891258 359092656175981
388524810977922 223971103548543
879986499579950 135954947072427
390666103003007 -248255852276259
-530131416680490 -271514164911173
1051314653665271 89511076290756
684097346482024 -71686277311923
684100889146511 -71684948785655
684096723739136 -71685797631672
491013090791098 -106337762983137
618256984496702 -215372994363540
618262407023248 -215372149353932
390876134645675 -247983866727045
491009337777702 -106340305910400
880279549083499 137053519665017
-465638006930630 -343885655559762
-465633229526194 -343885199035693
387221468467538 222396142150257
-1071542032746398 368506299186925
387213086840075 222382021383905
357922761367173 188248644871158
655234303701548 185640879546898
655232678942830 185641137842143
747857874206581 77425772591448
619815755107763 -212100966571558
625358407542888 126998645344564
625356666353404 126999197762624
-1068380964521625 357193236684926
1086186587746342 -111384777142995
648233299770322 171677737694279
1086185242106641 -111388519891011
-530121806147384 -271525590352724
878680885318770 131047919387648
956060054029455 -152997640390190
882430513226853 145098115945521
745148694551825 70894226966445
745150847724635 70892912238065
-832457048526534 -377224508499239
1086188093964946 -111384074239631
777547753124548 150295689903155
878687915657030 131039349087858
878679514910601 131041063612196
374611621219656 207403547234544
1086188939771640 -111381528045649
607676056985362 93448434940739
-466375302225305 -343120313513724
1143281022777542 58122091809509
881967424353485 143374477230255
1082886923583845 -120898790818593
-530133223199638 -271511657051239
388692222821779 224172929824772
339071662172439 167540362719799
878681889674435 131047350752169
878688940905672 131045911662532
-465978534301018 -343527531875322
655236625222628 185645324460208
655234808666131 185645613242916
879992578132538 135953295604885
747854098798941 77427375288352
392758452426911 -245578607675495
1051310665793336 89500255848726
1051309336980209 89500640372838
882397610023218 144943451810716
882391123584409 144944753721874
782936500762960 163759321381457
879992887354883 135953690211506
879983446499254 135955579487802
1086183466493706 -111397268995719
1086182053229008 -111397732770012
783081857246423 164131250954238
783084704443936 164130742032803
783081457437440 164129747863760
392631345656805 -245741519550044
1086100858316068 -111635966039839
-896299928204169 339207398707515
-832574795835637 -376905535780325
-832577439498383 -376905769159613
1051309910438663 89497232165100
-903112747695377 353600422846440
607650582011342 93400759756095
-903099961821378 353575001121000
1086187705810694 -111381491400040
-1071552801992469 368547489378648
-896298809437340 339206540183161
956058778604379 -153001266440079
779368228747688 154843466007032
779370408998531 154843080883775
-896327545516342 339256166133043
363223539240082 194250396740707
625369585168054 127019918729142
880274747057932 137049934049058
-904046172828033 355582589710373
-904043329552683 355582361850157
881925355390986 143220098729700
392757474990110 -245579862464722
955896802120722 -153389184267761
1143348213627061 58327605096098
880283271525938 137048248937556
339039991084142 167504832589972
490948161232107 -106438274514676
-1070814670783962 365898202720758
618228194374018 -215434316644560
-466362525350397 -343127682648179
339072145528123 167540907228711
-466370180071107 -343119790901514
1082797296551366 -121161873144791
607673088191252 93446772528884
-466370102785716 -343119933671153
363116563462028 194123779524510
625339334593923 126960985310285
880273254427805 137039890675231
880280952569668 137038368559248
392628026375405 -245741989852030
390873734599909 -247986979462228
881646865932705 142147160123332
879986586737797 135954495356583
879989516476468 135953909062118
607649054436460 93401378504665
956056636019964 -152998089123196
777499655607536 150178193259753
-530124092849408 -271522860707334
956059557974984 -152997755319904
684091527861369 -71707303645016
955897573077596 -153388312721828
777547565590348 150295552268686
374726418975324 207537884415148
-896323912259514 339255781435800
380394715679326 214223204865590
1055235659967971 100075191206221
745151024804791 70893301229622
1051314715739604 89510887385423
1057122678955326 105167644232919
1057121136126956 105168060763688
392754849972543 -245582573059124
392752489358064 -245582897278753
882501869448767 145333859371955
392756702986296 -245580863509999
390714758765597 -248192704013822
955894161598676 -153395163618863
958656260300677 -146739060690892
958658789045105 -146738453764736
388694952789882 224173651377926
388692576596415 224173966136927
607674660929358 93446106516278
1055236321217750 100069502309765
1082886785316530 -120903159182185
-903111611895608 353599280474686
1057121794368720 105165676433526
625338969534159 126960469408455
782418045409135 162468470173480
782420741948434 162467981923399
625346168813386 126978622599074
388527528331083 223970887231052
878649347823008 130931302854669
379757234872367 213467447234232
882397855412957 144940474334964
1143276386753761 58104587559195
967427015527751 118707474820045
618256935153907 -215372957147457
618262502808229 -215372089522084
-896304485579573 339214040615326
339075611464125 167539553821894
779732484462230 155746175938341
779729677641707 155746668201733
388422613515153 223847731048333
-1071555937771772 368556567341350
390669777659940 -248250896148176
491007904721186 -106341489646027
390665919087986 -248256013993955
881645884417272 142173951887349
881654102979316 142172254989254
1086099647220642 -111636153073870
491011278682483 -106340581738948
388422948971364 223848006253223
388425735198729 223847637221462
-530126185607218 -271520386745314
1149194518240053 76206239265305
-832574439774615 -376907649162319
-465628369521202 -343889843851775
-465633848287068 -343890367418294
374591941055898 207380677805375
-466373885659119 -343121524584291
625347751908046 126978141418213
390666318026410 -248251358509814
881639939030599 142148593413280
392758734489191 -245578442794605
388524726871155 223971258293926
880280795935148 137035021338559
777497510694184 150178585751233
882430521937780 145098447351433
1057122192857541 105166425928373
622849126815066 122189017253403
490802286536385 -106664957710901
618369107464211 -215146032092623
618365203674128 -215146641004772
956060837749262 -152997145166828
882391087773994 144941832710226
881654001206853 142174253227095
392754333548866 -245583474101753
392751555669181 -245583855629602
1051313246483687 89511312734289
388694591989162 224173104741872
388692052031080 224173441194106
387213607755407 222383233742472
1057118438837376 105160336151798
1057119692343950 105159997712764
880271014044444 137036959253437
363201515357601 194224925298873
654531087253995 184231838640086
654529024235358 184232169789719
390879051730587 -247983472270508
607673844263378 93448477222553
607675511837858 93447802095657
955921052582340 -153323075612025
955925105913059 -153322168088871
878657841556354 130929415756101
878651314779350 130930748580238
955898720790400 -153384358227319
956059105568561 -152997603194696
-1071543760668796 368512092039498
648230080890579 171670792116760
777544455567044 150296276994455
491009802272808 -106339150010822
-465642365049606 -343882293018931
607673842764457 93447560788858
648230173982943 171670970012163
-1071556163161990 368557287480158
374599195957994 207392087228383
388653680997688 224127901496373
388657560764554 224127387506062
618362480846118 -215150021281978
881976669711022 143372595125930
475319988631683 -130352538557486
475322988460418 -130351864828449
-896307974047981 339214242043685
684091989971189 -71707446116247
625336550954412 126961236494307
1143349141700631 58326816684605
390662534714510 -248256343184957
1051369779151785 89659450054686
878649262531021 130921492640633
878655036857921 130920313448574
490803037946259 -106663939488911
622850812432532 122188476911447
1143275406362240 58104994273566
390663143589384 -248255433443174
475318546439041 -130359785393017
490849285549515 -106590981548911
490945869266410 -106438957991670
880277503167413 137049464652300
880281978536248 137048579966659
882392343730701 144941225920054
619814053239971 -212101000241980
747857298285826 77425739906322
-904050768993103 355589027293702
-904044691058544 355588540162718
783068945664651 164092751477390
618229624551653 -215433084053558
618232436687433 -215432645863564
1057119388712846 105159294543070
1057118214517178 105159611570423
374608698876624 207403521502739
882391416223760 144944908135798
882488107805216 145274987226598
882479185043324 145276776107239
882503046869563 145343262882781
882500646873550 145343743848843
878690077239688 131045941854357
392753804837028 -245581283066376
-896313411138636 339227072434545
-530121446133116 -271524566252783
374723158326074 207538603903030
-1070815199436294 365894967299410
491012146798197 -106339363891029
684086134204466 -71709642421172
-530135815143396 -271514669362158
783066859655175 164093156382218
783069317545338 164092716960492
783084128765840 164129869257962
783081704374075 164130302606901
392755212288078 -245578921790900
390875959036855 -247983650579438
969410600771797 122761915517857
969401667384799 122764045012702
625356353562135 126998691680020
390666778021993 -248254362811223
-1068383338542903 357201633915209
782937224918722 163761907627288
782934850275411 163762332524400
881973834815360 143373502886435
881970683766639 143374145323970
1082817056704334 -121100097987991
1082818256772593 -121099750307707
878687400955566 131039267341705
878679935778353 131040790924396
618309495271228 -215273126942797
618303969569897 -215273988623643
-896295735657779 339196777704005
878659443916777 130929088539519
878649712583895 130931075761594
-896884917649850 340430127304601
-896880519074289 340429652113266
607287808895587 92725562793031
607289414498827 92724909216681
618229255477919 -215432537221898
-1068378071143899 357182337659711
-832460973069788 -377214806811043
363201367443684 194224456090992
882500875951173 145344836544081
882503399363000 145344330848100
490946604032420 -106437073806145
392631248843848 -245741627021166
878646969600191 130919116582328
878655902092448 130917292447863
1143345161179081 58317891232874
881925964030338 143220007527720
655207701558281 185591495170912
655209706507802 185591176366175
363226254455143 194249763693853
390879517836968 -247983173983275
782990587246491 163902008950326
-896304090719034 339207099679978
618364351542627 -215149593389005
-466374694188048 -343120378054350
619816729766287 -212096832856933
619812034848267 -212097587069183
607675330363715 93447283234418
-1071534489892196 368479260531958
783081848643168 164125095623477
392752127767641 -245586529325332
374590052187285 207381653451478
374592220109320 207381434975842
388654025923781 224127461048315
955894535514229 -153394292295445
955891725983096 -153394921121941
-904043475783194 355577639717485
-1070827004887981 365941004796232
-896327777949900 339256760221579
648181734132813 171576310506571
648180367386561 171576520699870
1086187499335265 -111381997302371
374608615149498 207403850698215
387211022944186 222383559294845
390778226967475 -248111943808809
491012340093076 -106338452475676
490798459851229 -106666794488075
783083688700746 164129349049585
363220128430089 194241746481430
363216107919236 194242683663400
490801483206200 -106666173860657
-466366856021530 -343128179607814
-466362879127554 -343127794486736
-1068912597769853 359094205761410
747881708250035 77492256300566
747882075347918 77493077795166
747884572193714 77491671903945
1086185741466354 -111390649203873
1086184367378658 -111391100152842
1149193856473708 76201092359315
1057118108508433 105155142574262
1057116470420695 105155584863743
625358188647676 126998108931663
390876860193687 -247986428618720
745148750368312 70894695135189
625345932146952 126978059137775
878648790495247 130918751092661
-1071553668418368 368548358153870
955963722738925 -153221408779905
-466368177698867 -343121894804062
-466372881374167 -343122350278963
490801162748599 -106666603502596
878648046753042 130919162086686
878654958105706 130917750696641
747854312885683 77428235480354
881970271324592 143373206014778
648233442574770 171678101389141
618229130818400 -215433950440849
618232128995351 -215433483262742
882434492723254 145097396668917
625337467390500 126961577515072
1082885247642195 -120903609069007
490949159227213 -106436375366896
881642542538460 142149785242350
881932627979177 143218647430501
881928756836119 143219437517184
881975039109067 143372232146392
650876087186230 176929834518552
650871351643820 176930565804555
625367484778573 127019923347646
648181910162504 171576120199391
390876734118198 -247986569790514
782936123063197 163759052401531
-832462721925834 -377214933917135
881974940412789 143374124273289
881970009452211 143375129588647
684102158436768 -71683749334368
882501940672691 145333932901620
390666658695754 -248254962465842
-832571870004531 -376914576129198
1057120436235000 105166045102938
1143276591332169 58103865177438
1082739263334932 -121323632840196
1082740763002990 -121323199383165
390775660935979 -248112288220984
390663539942865 -248254796050995
490848653880782 -106589407679028
490851047890927 -106588752026837
339072285044315 167540259310872
747884701136798 77491009776044
-1070825727266529 365939180147524
882438645668147 145096563680591
392631148855825 -245738038293874
363217061136249 194242461461227
-466077612151848 -343423464299358
-896300524770492 339198772334826
475313418756390 -130360936963593
-896299633930354 339197025205427
392634332218643 -245737601037191
363223400086106 194249673362412
-530129986554166 -271520908783260
-903102567728060 353576048391380
1057120597268227 105166856693940
1055234123483256 100070520117992
1057120926267772 105167958817748
-530138063818663 -271512211867080
878656139643460 130924099250743
878650173284048 130925317640237
1086189581994184 -111380875597315
618362708448955 -215149849732222
618368735580321 -215148909627197
490798687299219 -106666159042856
607674216700794 93449172373458
-903100572872440 353573962069395
24 24 0
-920149206786353 342971878619891
-914961334187037 342412100388905
-540848185012500 323988410792688
1121900454670657 -98844676411802
1121900496864043 -98844660483350
284236199782408 -168320973797480
284236180073260 -168320977378012
985233159993421 114686396596863
985233195241166 114686388468824
325031643246808 -160903356127077
683396200013154 106841775634332
-922596161068640 -384821425665797
-922596255574530 -384821434167687
-329040769910409 273833150273648
-547250458026342 -273463241039493
-861557347589870 336634301756730
-572956576354255 -276384260195841
-533336406886907 -271875400668898
-559929987073749 -274902663274627
-559929862805366 -274902633062352
1270264161204337 -23685874006880
439750965816078 206736156687463
-320988938039109 272793636416584
-533336716794496 -271875419113258
-533336308904145 -271875372437115
-559920199188901 -274914620497707
-559920383070824 -274914641284345
1140951012234072 -91309015738952
-1053203067710943 366402814275812
1103505968000245 -105521605809934
-301950531420057 270338876607658
-559929819838593 -274902627773315
-533336614169167 -271875482212092
464232106289855 203550637288875
464231922875404 203550661464859
-559920985640444 -274913885323323
-559920809037790 -274913865361963
-559920335314095 -274914497740880
-559920450192480 -274914510726887
-559930021106514 -274902650565682
-899960493880680 340792374326952
1109052923360280 -103561184975006
-1257780597313740 377428816320719
547422064864225 192200874339063
546971250670852 191455079589745
1002447631484168 110658478675654
-533336084762890 -271875994723324
-533335963687658 -271875980867629
624192180317296 127367477613316
-1254903221604314 377083362888526
-321014877186978 272814377734270
-559921024629053 -274913819269260
-559920873715969 -274913802211792
711798020238034 174807093118664
1140950709884822 -91309687989785
1140950808997233 -91309646856261
-1254903095484955 377082904332894
1140950916242959 -91309060378780
-269496626229143 298090277009932
1109053877952723 -103558363670672
-533336272388785 -271876016193245
1002448423343978 110660391693101
-559920367526415 -274914639527152
-559920214734119 -274914622254992
-533323772271087 -271891133992831
1109054054417932 -103557837231924
1140950943631117 -91309043371879
-559920962940105 -274913881982842
-559920832878968 -274913867282062
-533323964585876 -271890744975098
307423908222849 211591506970558
18 22 0
1140143405460146 -103057818953076
335101753024199 218804028959536
707429915109497 18154538960578
1267854051498356 6374128227256
982412603199923 115329241089249
-331959732986138 274198406475532
1055159526234447 -129102236839492
1076254744572025 92336601960399
17 22 0
-3229006355339 269544150079041
1232464354379973 -61689386872218
-347965758477000 276228508280225
-886930372242473 -381711476946213
-734473195630684 341584111052564
-75345755812690 239201719803897
-723309803426393 320509671911210
-733537683729475 339804631401829
237312158046678 243414297541210
-75384682240147 239206504579056
1204222190801028 -77172871576722
13 24 0
-458861048628350 316570676459896
55001174063221 264750879827726
55015319139164 264749291331678
584579923272972 196570356266289
584576163382748 196570922051230
538438271899123 117788464266845
836110446831386 154378501575636
579072404456000 186854400830133
1012627164874274 116527406356886
-457862933579792 315410259872124
-433585246790347 287622076226064
-192073417956141 290281764453529
305580266847304 234880106257050
836109748982544 154377864043052
836087409150269 154314374444097
1011143590655011 112323057353342
584575787205871 196569808454083
584579081743367 196569312693296
579067051126822 186855178774024
538079511817423 117198733742551
553343624195925 142596667706466
-189910040408013 289314909527439
-193836646809127 291080707375765
293105510274559 224505345493515
-194466017990359 291368155846380
583385577804407 195329275072165
709926637650504 -197053041151382
-346251754480315 -249595430135340
585002809777035 196450117101986
832932476608178 146120985571685
711434535168492 -196638225575322
1006190167656897 101811990721098
1006246483486417 101948871041685
1006249370560719 101956019077508
556474440898413 147209771065126
579188103709434 187655800788403
583841788813325 194400949637624
584004121207199 196427503540723
-192066981054536 290278567286898
538457659193855 117825579254276
538460458541179 117824706601066
1006577691460826 101708899583480
249477250510936 185468745220612
249470291562557 185470070544003
770794766236554 -28719664055179
835848766864095 154359054080162
-432866240582577 286842197236851
-432461717359905 286792715361080
293105646593761 224505389451383
250062155305145 185944094134501
-191154287385729 290037560873284
249521356321579 185510781303210
249527789147483 185509556351842
-194418147105410 291345202295976
54336976446445 264593091926984
54361026657191 264590393093970
888471139883678 -162636160843024
1009732894573183 108885890696624
-432624064709894 286768331931630
888477031678604 -162625538284679
1012875815967765 116554283885803
249522146738442 185510042208460
-432622130817183 286768327656713
1010936000840594 112383524837005
835871686500160 154423808167927
710693072961748 -196919986713342
249477079429084 185468476809330
249469852571596 185469853157061
-763097189738702 325830270027111
835856243873163 154380201612576
-189911415179181 289313993098690
305625504504458 234923510976685
538081025711958 117200686602572
538077549664172 117201773287329
835852600994961 154016537500209
836102157842737 153969215456125
1010934936531614 112383802555682
1010940927622521 112382239471004
1011161579596045 112366869079791
1012621339402118 116528116252087
1012765623257580 116284680747795
305626076001765 234923848733640
-191580017274282 290228781447581
-432622922936017 286768986079156
710733105586331 -196764319554248
295744156154074 224216526358484
23 24 0
304059927763186 -257603661095199
-916204006469488 342544323036652
692756370962699 96858205102570
-862700141522470 336758294231525
1125746834318799 -97379514215631
439755970443968 206744510406751
326369145748110 -160654870224737
1140949614602644 -91313300402845
1140949507684569 -91313344773654
1196410919923244 -80847539755810
-1282856458558056 381712110654467
-1282856507655576 381712105838588
684863971642193 51121035897195
-1282685381983903 381079265179510
798264876106799 158485870592113
629719987820623 83906412755538
-561379417702685 -275067660073738
1079295266578937 92274832919355
633962212010681 81933687352771
305129640995572 210246891676791
-913784956587407 342283271576965
-913784659419047 342283239505358
-561379075835769 -275068161592914
-871607950803427 337724402566962
465488230206492 213539619829894
313026574447797 233761257689596
689171633586408 47290470845425
-974254567235964 360161925295810
487446198836877 200461389195079
-1055474264421417 366426446900651
-561379058640084 -275068159639246
684863975672178 51121032573817
-699286858084741 318744122904096
612963577352408 91219209966951
-913784885500494 342283262981526
-913784729575523 342283246153475
772606496300867 164091338872397
-1055510608232173 366561873669860
-827613111444071 -376466826890109
-561371819787396 -275077210651274
-561370778708003 -275078540033095
617673956205652 89233515988946
-827613117677268 -376467125580887
536318964440473 193761285285159
1141858200259800 -102460901819785
329412337736252 202360126776219
466884655906193 203191594087199
466884590206207 203191602766426
772263451140637 163249135823391
1180399416916368 -87828376515925
629719973149330 83906365710352
1061714288197528 -119103623867025
31 22 0
452051710261581 215622005304730
403802024439194 153153436342113
-5177523590972 -296487547217387
454637016063021 215265871556548
403801776546754 153152842039631
809341996579311 -178702250115745
809342481072640 -178702156510633
809342084165006 -178702199096660
809342566222844 -178702105962065
-985818647303171 359912910034645
-985818250161778 359912880574245
926622011376524 120885649695570
798127792764934 -181013781202376
927833412898746 132306770567593
452038251171498 215571142888345
808714898457210 -178823329129240
407007459398417 152403124826153
925345484962262 136430323534349
929520923169896 135346814763289
-1638762628270 -296091747602950
452037369841686 215570856031159
925238022702967 136519160282741
452038199740629 215571149696090
-5165276176173 -296486115009974
924116263305749 121436953752992
-990258700222113 349066712017581
-990258868219978 349066729534625
25 24 0
-537697024222249 -272374066578428
-572278177440678 -276307972462722
-578353948463513 -276982004893638
-578347900047889 -276989901583496
-578347694491670 -276989878523406
-537687006146783 -272386595701150
-1282770336365396 381106974480308
-578354244388856 -276981898103745
-578347750288094 -276989848920503
-568220922076302 -275851273513145
-578354038982588 -276981878559008
1121071649635794 -99156734254721
-923458817365694 -384950927374498
-578354199410602 -276981893041460
-550073822047084 324781232223469
285866731805526 -168030269282447
-568220979555485 -275851222004756
-560713289058286 -274992764006961
1141821124378674 -90947026981816
-560713262630029 -274992774284296
527209326443102 195021220010754
1147056926944878 -88749763718187
-856892467062714 336127073479738
1141814398647352 -90967804988342
-432917935487026 -260172068752919
-906259450435198 -383505712695514
-906259533186784 -383505719596593
628195557452189 84602195550695
-858678361851572 336319996961707
-906297497943389 -383399640007684
-869228273273902 337464630116329
-906297668781935 -383399610649293
1246922631929875 -51503698624018
-547238960622953 -273477398988958
-547238932006616 -273477395737334
1141821097740514 -90947142196889
-524840778273700 -270920659321034
-524840813748801 -270920663389038
629926487014002 83811643797181
-1143920237558509 369513026153359
-903831405654366 -383299008593923
539593218021146 193293049271875
-1278626395143752 381164002646062
-345217904785454 275897072136016
1129643586938430 -106808348960848
1129643461080633 -106808390872069
-925406677847636 -385120597464207
-906296109305462 -383403912042276
-906295982201668 -383403900788751
-861556404562500 336632428952547
629926488443287 83811642137631
-925406076939163 -385122294262390
1135973317594763 -93350808673077
582690303374945 187137218219630
-925406945133165 -385119743445089
-906261051357882 -383501536106349
-906260937340620 -383501526621983
-925406136696263 -385122023340100
-547250439205852 -273463230251581
527214780419809 195029897048109
-324598374955880 273256585851596
-324624035267076 273277310029590
368847005953730 192913147588195
646240795199854 120156976132255
1141814401854680 -90967803651067
-903830070741295 -383302718588914
-345227688042835 275905545761459
-560714328922545 -274991460641278
-1146189439473930 369693249223772
-906259404974837 -383505692640576
-906259589979106 -383505708068893
472593739189636 202444737070978
472593654682196 202444748286920
-906297535392518 -383399655108184
-906297606592275 -383399661397194
-925426223123644 -385065245391456
975476507907714 116916549488597
406037843472824 -145165175636599
-903872189379238 -383185655937580
23 22 0
-673548893847556 -362618980510864
27 22 0
-599361402231620 307357858512417
-599305544646880 307327945377730
-600519974410606 307468396112818
923818452707787 133160651912302
795605237850085 -181494168364330
25 22 0
-457777197833475 -342761400138912
5333311651687 -293784488095901
17 24 0
-347963572615794 276226887598183
-1126407772957908 363244735734315
476650357075132 -110222365889701
97591890391349 259923156471750
97592504073402 259923086265111
-1163971356867023 367123583461413
-237654627155070 295752528143066
-143414691799842 286152257201516
-274646762184009 -240546039473761
1272908275214224 -9671895587163
409442761482220 -243277692130789
409441871619882 -243277815575621
1073633125027174 -124004311452871
-922940556660988 342011819297307
1119922698702855 -99587746920864
-492340275738267 -346430820255993
-734473523440781 341584138906689
620582591940652 175868239058835
-849206859273544 -378375696096546
-687808877965939 316547898668550
-687808497416526 316547856140565
947555006119680 -155249415691313
947556200860982 -155249151730217
-1129141956125788 372760159250348
-1129142175404582 372760174914941
1238011590674346 35444134492073
512357065419393 125674331441837
340467389502574 199455534566428
-923591904910156 343343281355897
739322460713593 -195600864648420
647245618999499 186912430770794
996448329570828 112069862680763
97594357070199 259924090940640
97595144696307 259924000834383
-1127209042362482 366030698782942
1164569911303763 71192187068433
207309333366044 245257641557485
1034178775887305 94342839945153
1102985278124796 -115389112170424
1037172314287098 102146120160875
40870756987297 222141757803560
-166047573468121 -313897797339189
136393062707912 254417780801016
1216681597777406 -71294357161362
-1277571825699102 379979392582893
1102984946821740 -115389191402516
652643869700751 -209998237569184
521636622548163 122220268882569
-1108066405500125 363638170578643
-355203856742771 307294185221828
1037171753202048 102146426808591
-355144984721048 307241406525465
314210458906768 -147702119167418
1103038961168150 -115230354880946
-483031484942675 -266061488611831
-483030762233403 -266061404181933
933293245081739 -152695117388592
933294151803082 -152694909175509
-748551654217058 342777594666648
-1110297109876102 371401507010734
149468229159397 -276881756042444
654234135262279 -206345220721067
-279422082332602 299910702882127
-867784623835616 -380262649396877
-1110272571611453 371316296246402
-1110271968167825 371316252636994
136180575740842 254317374975235
-1109421874367437 368353640731441
930558358215858 -158956182586726
138567523389233 205461117927706
-854944029995497 334797763644889
314209018745697 -147703906149303
1067290837145732 84763105696318
-483015735330038 -266079216600724
-1109404591963062 368294947504254
-1109404905026085 368294965154355
-302806872304933 -244144754656001
1269529344114981 -970459057255
654234527395744 -206344067568114
1103076210989710 -115120694598409
930630030552463 -158792083933100
1038278072446880 105036329061641
1038277593596397 105036463424781
-483029972169918 -266062976819898
-1108066099496904 363638183563752
1216843869833764 -70755723644994
314011796015819 -147904509694418
314010383417755 -147904796701536
-1278058670132725 381773568678681
566870102422070 196971300670021
566870882990682 196971183207884
-302805575085585 -244144570691547
138127838209282 255239580052616
-867786187093878 -380262269572594
574641512794919 -80916526863738
586352203768858 -220342062484219
-210149442476027 258808435787079
149464149240849 -276882460396249
763902615232727 167525242056554
-483013634943556 -266080659769380
-1108066741035674 363640142018664
1102984897718926 -115390229228869
137749751821332 255059279845362
1216681151195060 -71294557518349
574637066431840 -80920675941162
149467759455027 -276882023382650
138134927685633 255242629568835
314209830025924 -147703077758599
-483015064262096 -266079138259902
-1110297388840756 371402415463452
933293913661822 -152693429766142
933294969326573 -152693187347181
1164570210803466 71192072844589
-353216310955024 305520114165988
1158263565941825 51592258209460
1158263329565529 51592366010405
-867875291458638 -380016686774284
-867786002588583 -380262874646465
40871453620516 222141860535722
-483014376679738 -266080746304764
-302753984220907 -244180787541292
-1278058416257160 381772630585451
-412187654369284 -338740890624151
1269529166004283 -969929226372
138638187205930 205495417645884
636696908450507 186174756292143
-302755335947572 -244179977146620
1164569944983422 71191173306633
135149102627291 253833217897289
-483029497528490 -266062919308252
574637456802016 -80919883742927
138568132059656 205461501497012
138570080594293 205461168078156
1034179372714667 94342675072789
138569245695615 205460726672949
24 22 0
-566382933999317 -275644245689382
-1281253145939294 381348456058657
706171632521429 1590651139176
31 24 0
665631475486164 63797642363899
-987324542527762 362090198449788
-4933839518831 -296458954832022
15087506851588 -292672628872779
-51780687769182 276088027876788
30 24 0
931978806228189 134819935870948
-81108266810941 279611685993282
303162454324510 211756591366908
-96605253104965 242903076845974
1272427438157165 -15841986741789
1272427438896755 -15841981266102
402838323193547 153319179116335
409030811606010 152486557504449
599352514132722 -71837300486330
26 24 0
-542017933986054 324077746195506
-1143589324473209 369770927381852
-919033583944889 -384589379036086
-925971928389922 -385112171051088
-864711514703309 336974772381405
-61655656625523 277145488949161
-579107018609198 -277066554668535
-864712401207121 336976656144682
-925952873954963 -385166108792909
-561845844527884 -275132136968254
-566649563295469 -275674133609887
-984979268912953 361908484101962
-923480756653462 -384888777603702
-923480796707666 -384888781168161
-992964928964178 362592628549015
389728648930126 188121253078944
1121066642811661 -99171739248566
-303197887897013 270517711706690
389728189340546 188120550622557
-921281281174372 -384693627937967
-921281303314304 -384693629897460
1121066572982855 -99171940979985
1121072736811118 -99153513490683
389728676616837 188121260548666
389728415094101 188120837155309
1122108106685526 -98779188367650
1122114329030067 -98760525460339
-537697074714696 -272373972553852
-915321179035380 -384169530192633
1120426191079144 -99396049281030
-923480790581030 -384888780821510
-992963150851297 362594335139409
-522777849402681 -270684017174465
922835297943950 133376949208986
-923455254811432 -384960882525355
-923455222239167 -384960879859095
1122114321004041 -98760541440110
-983508283306479 360881467133198
-985075184659321 361969487163527
369760967736824 192730832716887
1270199612556239 -22405120044362
-545676609886904 -273299801660008
-985019847853778 361934365524018
-923480750677471 -384888812376291
919646416366391 -161164922425091
910886528862327 -163010003488911
-923455214211078 -384960895930704
-923455251322749 -384960898968608
30 22 0
929530853207913 135615491524143
926629817776386 126300102933980
932251276668968 134954870991400
-94425371448151 242609972522621
918828985388357 122450888654519
46451720610036 -195249867997420
440458345631385 200054457076494
-16516525912519 -297507795328535
-681132283311627 -363312801507154
797746859038983 -181082169698002
2033877701142 -295444466389616
929498219307136 135611242600161
926409625066895 127622253827153
-681131381394227 -363311064454126
797746728841065 -181082189167423
-16393835952099 -297497290980741
808287884109619 -178905777936399
929508935919581 135612566401567
809670727975765 -178647664264157
809670038112606 -178647797592975
32 24 0
1159119586168650 -96220346687252
666738640692072 63128020062507
29 22 0
1006645727200 -294277158114930
3060495732425 -295326594670876
811465135412171 -182395333628155
-63795999218026 277767686293137
810037837467587 -178723711001254
928449437657981 132137529477781
799674983304881 -180568191468897
799675826391492 -180568030412294
923685905490504 121531439013707
926007334523574 126433407669022
-21288622761645 -296796163278300
810037892111533 -178723697258576
807568765663782 -179044632226787
801730488916080 13939142012392
26 22 0
-982490532398608 349661141984547
-982487402326301 349659706347766
-982613640636719 349706341933240
20 22 0
1137067113218834 80965547352525
797523862979071 158623533181038
28 22 0
-663042839727864 -361654263248716
798168761911149 -180847159431526
427975239255656 179172482839616
-663055692182785 -361655462204310
-669220274219286 -362786797813380
809030978999410 -178765164763409
407933345813602 152777315787592
-663076105662821 -361657317165152
21 24 0
980594517671109 115746024979920
283729481536580 -168411250983406
994752373754826 112467679549595
-571750601132932 -276248758383479
670121970460574 62142577333334
655191277759539 71158225928760
137314858459583 -278355601881785
680976948146994 179000331302197
-958130125999898 345746524342483
736650087765288 169562897340220
455226399584449 204724316730208
648931233420852 74475929394914
648931402196297 74475840277878
-117663947907277 283439696094506
-20346580924272 273051486131392
453279245723795 141664860140778
453279185458256 141664875489845
227225712336715 190242904055795
826676192063729 156113208825157
-793035598752513 346502825370144
736650159456661 169562848635719
707791628190096 12691986839237
519549806990913 123524927231573
-20196225391526 273055927818374
683829465344642 51985928841390
-1180254832620428 368900510633426
-783909676900390 328151216102193
1019187601062771 110253142397909
137315069665841 -278355511641768
797523792923922 158623586934887
797523746233800 158623595605149
-1031301599322441 353378289287643
-1034266370491189 365742908711390
1020885361019882 114513771023391
-155770449923921 -311555093089861
-958116718817936 345724872692997
1020885371038956 114513824738877
-793035668225366 346502922330368
-20196681729629 273055915365655
1215429368809107 -71509060036779
771404724255837 163404114887481
-20346739038760 273051503082752
1270541796898557 164157648152
737718910644092 172019183436902
27 24 0
-905973358694551 -383400244230037
-1282344310275286 380891824110613
52083126269193 -194365504254411
-62808534522598 276006100793429
-923700850335789 -384909666479197
-906719183232762 -383539630064134
-906719198807312 -383539631358518
-14440708134023 -204581541623544
-906717689149882 -383543843979672
-906717668971509 -383543842298168
-923676304837198 -384978969176378
-923676287267578 -384978967739729
-906754961138851 -383439994205595
-906754944735069 -383439992756030
-920582157963023 -384633476818423
-923701146082273 -384908762343472
-923701169020477 -384908764387078
-1280583868930924 380533867513816
-920582363952657 -384632932472135
-923700540342954 -384910472003155
-868231164459591 337358266643850
-923675579930539 -384981014299568
-923675563653411 -384981012965190
-920582739701109 -384631843462570
-979385911331110 347994670753568
-67184708233201 238632517823912
-923700533797815 -384910487836335
-910999330556280 -383788895576164
1081091350056868 91820013985089
-101229388136027 242959220900207
20 24 0
-838096854804332 334081723669833
161354309905759 -275591221285910
-240786373027006 295219314790590
-199791806183611 256772159146163
-1034267585250820 365748045426001
914033931516400 -162332200702887
914034179028296 -162332148510773
914544320716916 138737568309740
-680695922240574 315781337029444
914034087522296 -162331699324253
1272241915607820 -6904639259978
939071663124317 131247764093430
410096304928413 221312793325210
466034129509212 -237912256926568
695249400723803 41199598162322
60512667833564 -287443527659485
60512475775656 -287443480483451
1219831678019042 -69132081151801
1272241913069437 -6904586982443
-131841964836247 -310281015959893
858520884331652 150034253682331
-1173976563976367 375872799026533
-729126915471034 341124321242690
654471911865078 -46736095394416
371063101350751 226465866669990
279535854970401 238194509513931
558132901336299 -86256101507097
1039680349960309 -125594686718212
692828519617372 177032227521628
688003234614005 48501221793994
-580736698425470 -354711143817831
471989290192973 212853095317019
-1280561351480082 381486397137507
310940565749919 211951103705935
-1280374067770155 380794870969708
845682342896861 -171533353508842
-131842595718118 -310280872559240
695198555313606 41087236055696
310941762598241 211952280285858
307694231218445 208790652742208
1114924166489724 88272981005510
654471554802119 -46736961449951
-580736468237248 -354711292552606
932978596943066 124933258506390
741523094859736 168712482288746
307695537068535 208791919251750
465089878516768 203428423728128
-729126622705747 341123763780452
858520869347124 150034239874878
940697212602165 133159493694509
-344571647174540 306261965387384
938002140355646 130035980353002
914544336670794 138737614256033
1272489214694836 -6043792423786
-299478412367905 270035842017436
751497825368455 169681664220562
-1280561797360472 381487946477071
-344571652286470 306261902740694
687960529152430 48408437817260
644485287420410 76854415432407
-1280374525958418 380796475927704
917361730005607 122772371390902
423127042126319 149131054783567
695198326970008 41087495380375
857569049398646 147065430420764
330615172115094 231733786779090
940723704811701 133191310525259
471995149434987 212860813262007
371062994745136 226465871076436
1264039047659138 -35361216785121
1264039021077983 -35361252177146
1264068518349196 -35259254160918
1264068551716178 -35259209542378
-580737783733759 -354709950920833
150218614721213 253823905728896
1264068328091461 -35259976036803
126872568544058 208062300670063
938001531016833 130036075963236
-536841094094137 324235123646262
466034027583750 -237912398130660
-739999150722194 342047530887449
466034029547540 -237912270798480
989564445080646 113684160186373
508630254177500 126710387188909
913967193538403 -162479001014449
940697129515443 133159543773680
565437927366300 109006441620270
565438029621892 109006406853843
22 22 0
424982425236808 207826890231300
357410274721268 -138732034335288
29 24 0
-102363225191222 243757715611615
928449661916523 132137463599798
-102362759737849 243757649540521
1271029658761089 -22644967652380
1271029662972928 -22644955376041
-604554016778505 307121497301712
-604561488121751 307136957393177
-594873546561343 306838327608192
926128840833074 120851527329022
-604980641770216 308007318262310
425249805572131 179805773591914
-594853355222792 306813276711362
-604980282745885 308006655893605
-594872307634072 306836778691574
-604554311676882 307122121195222
-604980364772226 308006798692875
-604554609300788 307122716705477
-604553893400252 307121256918302
-539447863147256 -272590703882700
-594136770272396 305923604707469
-608629750096409 329025094376984
425279866859537 179902501926180
16 22 0
-168957025559686 -312955356702462
1034237630576448 94495772683831
28 24 0
-92079650565618 242270745704819
-74689167676964 278534937153572
-1282556041161168 381039550731447
-1282556045113535 381039551897087
1270465250558627 -18977224177866
-555598260059661 -274411688351669
1269674800408261 -25443442447434
922700047391785 128423111423527
-647013666851949 -360786873435591
1272495363351824 -13970563026420
1272495364153224 -13970552507085
1080776007373281 91940828792685
-681938157507094 -363384574859795
-918231398741342 -384424362393914
-918231394533186 -384424362023080
-600494913214468 307488697680357
-682119911831894 -363961295220975
919803753149628 122380140769429
912855676548866 -162597264558383
-921867651131986 -384831115603358
-921867642479188 -384831114890333
-647013748113194 -360786845571128
795443290862119 -181367451067941
811722587505456 -178243257229715
-918878601251263 -384584892019993
-918878614873348 -384584893151083
-921179773176453 -384684644841094
-921179761011402 -384684643764633
-918879138988648 -384583417666510
-647884978706282 -360259929272435
-647885188656179 -360259948620681
-600495693856006 307489007560232
-921896645355558 -384749348979688
-918914296429276 -384484544221041
-918914283894377 -384484543115590
19 22 0
-739999424042864 342048086713758
765026880636383 164551022758598
14 29 0
467625764760412 137312618177644
971189341139112 126412934201269
467646434747652 137342320438784
513310401022498 204859236332265
964204067858212 112167672216042
468032926836219 137888759205127
-656407673648787 313898948838496
-542121013130101 299924196194313
513731220003472 205508111011548
357923425714266 188245708680140
-542701002702103 300719906340853
374593567557672 207380612902585
339038292384338 167505192814775
467664306115006 137367072343923
-655865335377252 312960542091741
970015489444350 124024356884276
387224961403922 222395650362177
339077323022085 167539810389663
387705725171925 222975507124991
387700037128570 222976265209394
1082764353956862 -121257391287463
513321931953948 204874309615876
513732585049809 205507914855999
363132499767408 194141603622966
467634320237579 137325190370285
387706113864395 222975498476939
1082761377691267 -121258399887409
514564742916729 206793091790858
-542084362590279 299874361342298
-94952982160206 -216262403105243
971042154295072 126143463315703
1082761970298096 -121256772517863
1082764637765246 -121256001299036
-668457640643762 334963520083695
339043350607480 167504119928241
514449145550416 206617346839899
-669023208437720 335963186628035
-656406870141373 313897686431544
514461846125291 206634874439097
-542106253484750 299904209944115
339076837052282 167539265123765
339521759886606 168019879816396
514564509961059 206792681995511
514596331248600 206842794276755
-542718023839075 300742886212363
467626345695221 137313837180689
-542100710351620 299897178935974
966789380615129 117406799723703
966779222093729 117409126594534
387220713380431 222397180433254
-542091257639723 299883466933902
357927985623918 188247676848965
388692949309695 224168431613715
967418629189086 118713644097197
-656407557315915 313898573799146
374734978145344 207552698864375
782985336507399 163903244736786
782998473800456 163900895149303
966788027221186 117407688422999
357920024001591 188246443016717
388510296287909 223954449453860
-656403393662127 313898216471515
339523017457246 168020399369036
-656392675046426 313873493012363
966788469286243 117407618185749
964196492164652 112169633736478
374603383189180 207391661384900
387224368303656 222396667761576
339521420547765 168019115557696
-559895395671480 324713948328694
-559882777018512 324695261284753
128143877671675 -181914957597384
-94945583377611 -216262751113265
970023957933860 124022376307948
-656393480869421 313874262050744
127773671241949 -182086498101632
387227307488607 222396323210519
-655874027389835 312984292370796
486905529588327 165104922338395
339053523309957 167520177302544
339056597185834 167519525257333
24 33 0
975477252687740 116918457904489
288265724931965 -167604095892485
-578838365360903 -277036580057337
-578838214192320 -277036563056385
-578832312319902 -277044242520302
-578832133021709 -277044222410120
132728897099964 -279053490104457
325031625989694 -160903361737792
-918071599658168 -384509902368778
291114406771530 -259289592969479
-577176766281999 -276849582983788
-329043797099753 273835741455448
-578832321393362 -277044204053249
-578832181386667 -277044188350209
1141817010797486 -90959431166302
284233129979965 -168323812015848
291715122838959 -259211567530980
-578838426157144 -277036586847952
-572956731350692 -276384211569375
-572956629830343 -276384200154938
-861557333898581 336634289973586
-888466163822103 338376059358588
-888465930964291 338376034649195
-920148378371329 342969876664037
325031669374617 -160903355152457
1122797635498611 -98511661874342
-1283046892460985 381551366091132
1141817001091529 -90959436267309
-572963903333110 -276375046904268
-572964003275397 -276375058166960
-329040757526028 273833150519208
-927003810844991 343709332337159
-578832329171737 -277044244907831
-194857560883569 -316814070965743
322860700678969 -161308996399995
-1282943692996298 381169539043605
-538596873227029 -272490321533740
-922046904135496 -384772101359972
325027985904150 -160907137663016
-922595903491491 -384822459983737
976908186956816 116593410396637
976908254512036 116593395026338
-922575646191544 -384879584486744
-1282910284312560 381046022077952
-864562516745578 336960405237448
-864561672584749 336958535581060
-577176782856710 -276849571592064
-577176779213737 -276849657158098
-577176984369714 -276849680243837
-329040726581935 273833146564168
-329040611170050 273833131804996
-864561707437018 336958539343397
949371552983925 128947741211453
-869229118598628 337466529322484
-329040842854763 273833216646744
460582079202872 204026732571322
1121360376106996 -99054646561022
1121360326017140 -99054665423111
-862353384750256 336718904850540
987086548149962 114258366384133
325027949081973 -160907245905475
-578832393192152 -277044211776598
284235979231043 -168321041158957
284232971036962 -168323840395284
289632449961539 -259481813077409
-929624587875353 343991950436645
-929624096996912 343991897504338
325028003979234 -160907227261266
1122797596641177 -98511677550997
-329040877011217 273833221013340
-1282968364262991 381571938215320
-985995012771844 350038299479034
293426285645653 -166676541671154
-928536721184152 -385349361730846
-328864707731742 273812772218881
-931034955176632 344144028836351
-921614037535920 -384801293107114
-576911755882849 -276828522378716
-542009840719830 324066575011768
321679735812739 -161527700360475
-572685651538066 -276353927730049
-573214050529150 -276413336046272
-539207692206140 -272549352305058
-1282850056797661 381134381893680
-564841600634048 -275458445938769
-548078815914227 -273572791055486
281903428490841 -168736112708274
-579106994957353 -277066592182595
-925971941708942 -385112172251317
-580624989979786 -277244980315855
-920553745311716 -384713668794295
22 33 0
988759058832244 113864711846358
237193487898216 -266044103753259
917727306022745 135899013395110
917727351580030 135898992990581
-913785536919759 342285252806177
278876301909767 -260872857857711
276021071865416 -261240773682051
917726995909272 135901002319525
936004976283759 131926809830560
237193791071398 -266044063624193
951425593495630 128484208660470
1116874855101290 -100727015848383
278876316327620 -260872848946554
936004901469787 131926815011233
-913786018116407 342285316080357
988759115714421 113864694334700
237193068403080 -266044154835514
278875896537700 -260872823777608
988759056235070 113864604209246
-245036945088915 295646103943647
988759027398474 113864618992788
936002331211152 131925398153100
294806256400352 -258809934698433
936002193668554 131925439057102
936002131080914 131925462695682
-862354281164250 336720739200391
1125012727395710 -97661121531719
-577170744424814 -276857591197244
-577170483259712 -276857561885767
-891252273361054 338671618418690
143734920687219 -277727755578588
-551663216661168 -273964976564954
-922575531835415 -384879569455264
-891252276289376 338671618760427
-540814066969024 323941388240921
1079876346636453 92033144664283
1125012735823986 -97661118296130
-557117475936446 -274583969776652
-557117568122939 -274583980227676
-906286891678998 -383428868476149
-566391558959330 -275633520261119
-868394834601773 337374263706130
948351769478133 129177279189762
987606038189110 114138334216260
286913444008482 -167843404572560
28 33 0
-928349023266836 -385356048117511
-69985735455052 239043366575341
-1283660620675097 381770213124103
-915109950373172 -384185238179342
-1283990855546916 381748413511735
-915092697125222 -384233699812989
-1283990217423725 381746046598615
288563369136418 -167550617262911
304104941799725 211999622592593
304104860016686 211999607256320
-10443168562798 -203979622308663
288563151331985 -167550896242974
288563105274014 -167550904481752
-915092708028012 -384233666095044
1080222637408498 91749539094670
1080222620657972 91749521827189
1080223894508617 91753083096589
-980384535193702 349432777350961
-988054702727370 350296389829717
806771367645279 -179200980423168
-81142358925429 279616486761270
-988057394113521 350294434441146
-23790426597391 -297077601995342
-980386703833975 349434142502693
-980386931524883 349434199098164
288464798527004 -167568336884290
288464818236329 -167568333359082
-980448270318140 349472527491811
305795168597141 211160312117783
305394459134376 210774613985720
-980452696323193 349475272864560
-56722599465023 277008961074663
-980452362366383 349475168657830
305406870524966 210822685122668
25 33 0
-356001814003926 307078539328828
-571101127289741 -276165055149347
130586885857255 -279310800626553
-568220913526656 -275851272549908
-571093633370060 -276174841830446
-571093401657794 -276174815756569
-568220978346730 -275851220371049
-573916227480475 -276492268560933
-923458807604023 -384950934275999
-550073864010735 324781236120376
-325551714310900 273388693943799
-550073962014594 324781461909589
331225997527341 -159749675891418
-550073993494002 324781383203649
325630285771043 -160795397130602
-571101183108157 -276165056837917
-550073893688749 324781350917368
-536355460051912 -272223436033483
-573923519560812 -276483163928154
-864038946059990 336903599015074
-550073927766353 324781460847231
801836803843006 15624747968752
322197704959281 -161431667773869
-568228971495720 -275841163930725
-571093444306114 -276174705633367
-565458131694301 -275539958583776
-568220987958602 -275851222953639
-561673316698136 -275112744790365
-571101178670140 -276165059428278
-571101381067740 -276165082252489
-923476514940368 -384900914450572
-923476444402544 -384900908055675
-536355521499982 -272223443066445
1122113142629622 -98764101940643
-864038893019848 336903539916693
-330171509225715 273979957731804
-330171573333105 273979965927891
-568229022641924 -275841111862286
-921277840503996 -384703294783328
-921277882437902 -384703298529002
-356001850430637 307078543035666
-571093391520667 -276174781920240
-923459211453028 -384949743692446
-923459156943423 -384949739323808
284516456612369 -168271044475946
-568228989879822 -275841167496618
1123200057841262 -98352610937400
-550073802676198 324781230398990
1140430039870241 -91535525737245
322197594853966 -161431757401921
-573923455746224 -276483157537279
-922835425689810 -384900635976339
-579422143486664 -277110245260644
-579422254596614 -277110257719031
-568229047043103 -275841103897066
-571093381211473 -276174812803016
-923476030448134 -384902098499113
-923476086075583 -384902103556464
-470945182786758 -343914588775241
-542471977374212 324127771156010
-534534935245805 -272015727381855
-537687009856789 -272386596125746
-537686979761659 -272386592932377
-578354201534168 -276981899048663
-578347870954905 -276989670502528
-578348055062931 -276989691155043
1232186165047674 -20995702887028
-1283886976701752 381759349023532
-541662386222828 324021525419490
-541662363319897 324021523247216
-1283043419618466 381678105855293
-1283043413399629 381678106655883
-579945826791307 -277169105205676
1080274594667762 91487995102209
1080274608648975 91487993569532
-1283706594892991 381091821725140
-79949621742021 277838724128182
-921176072932824 -384695080861362
320003683292868 -161834365644661
-464090206601701 -343351456496659
1228288904868568 -31050588044228
-1283882407773047 381742284258391
-549709826773128 324747039459764
-1283711283077137 381108995042320
1123254358394720 -98331744983013
-1283887572081428 381761556229657
1080258024746535 91722715880427
-580360704700885 -277207536727651
-1283707233527444 381094048561879
-549740039680351 324789265494362
-924145931214125 -384961864107044
18 29 0
-368450152048225 -333499729027486
-1152310042810326 365923952223140
699715523520997 35580632185530
-413347751612319 312832016005293
-368449868680812 -333499607759914
769135400823728 163813165870402
-517495623690253 322477661939321
245840296916683 240544363923568
576017198713475 104587871067781
1140098844255735 -103194213410528
245840355459787 240544355588186
13 33 0
-193952976984351 291297529798336
-193906451364053 291292794149179
835974985624616 153993434250031
709336908462114 -200706603157381
-194043304471717 291353138968331
1006631999881794 101857261607683
-194008666952786 291321647696322
-193955401358423 291316226040147
710734483728021 -196760122266147
-194032931113200 291352082855474
710733479739249 -196760539709750
836025060793954 154142099406265
-194070405722226 291351413661974
-194026784395159 291346973797610
1012653766666227 116608981669478
1009534975609626 108933562089469
835973365508993 153993639322046
833202038672042 146086510104454
1010948231509122 112418399434081
1010955677478772 112416458628348
-193900269634158 291292517656281
1006639335369563 101855492907649
1012661013742987 116607346806014
1012654644127118 116608912070791
833202299748864 146082305960793
835426185442709 152430070805948
836108501852841 154378011473262
709336610958057 -200705755306502
710743756822396 -196758669172755
836108563801180 154377475578350
-193264457731188 291003301774793
249498783210467 185492617266030
249505926761259 185491260704528
833201035436748 146082535828625
831210935506824 140409901136165
831209907322204 140403181660204
836108574441571 154379104291213
-194016524541243 291342744029622
-194062610768555 291347434764486
885839983462698 -167964700816501
1012473257767043 116164126690620
-194067918181349 291350723997635
-194026798409603 291346538746982
831168695886528 140287907506132
710730872517034 -196769041005318
833197958855889 146074639997858
836109486855684 154378779934737
1012660958859748 116606122931408
833196776426845 146071721754563
-194087416009396 291357172175136
-194032595895778 291351592451917
1006572864235108 101710358817585
1012660700352784 116605400834954
1012653461974702 116607179611978
831168736250221 140288217475378
710673936597034 -196923316234756
-191156778335639 290037754713883
-191544060966055 290227233458001
1006572727233253 101710127574237
-193960136244463 291298587672971
888383601843266 -162815252413925
1006571787767935 101710636867136
-191579947395602 290229195830701
888476346906265 -162628578306213
-194089089938146 291357730389688
1012652170077232 116601712411593
1012657715435701 116600349637129
710733966922609 -196762837716003
710743816264960 -196761123376586
709332531608211 -200707457455310
709337022209895 -200701461956339
836106893623200 154373016760460
-189399359733835 289261417090648
-191101586866411 290032116502334
888383507921807 -162815565875312
-194008985640824 291321640931150
-193954860268044 291316131762475
-192848304884337 290814258979694
-192898562749029 290819365047735
-191111549141172 290033190823821
1009536026217633 108938504445815
21 33 0
1261183906670122 -38613565037816
1029887040608162 103995896202336
-333992357060548 274467968858253
-193181617790306 -316653160656542
903108985123066 139000448137551
-844721461084117 334804685610837
910033321269043 137541505633604
1079929226386070 91617396092483
-164991855674019 251984953266361
903109273078649 139002295559476
173278991422839 -274135505778217
-550820874079913 324852492640268
-847099894027507 335061718785751
1120770659204250 -99269858948157
1120771058412337 -99269709007035
903108931957895 139000459328976
980596987797983 115751677697406
173278915901522 -274135512687661
173280114004412 -274135366021500
980597051128028 115751663184800
-130868370324850 -221383613086097
910032936885227 137541587133639
910033251040825 137541520523844
1029890104253238 104003769295265
-847100047847199 335061735517642
-847099936463125 335061723402304
655190939877916 71159117248834
984066896936443 114955081322108
-860968955552528 336568667640521
1140949518045312 -91313074282341
284847826496698 -168214282225321
284847548404922 -168214331789796
290886954214447 -167132443625409
1140949545326895 -91313060225956
974204501443974 117201236971888
974204700971485 117201191765143
905481147583096 138501613507546
-673563206249666 -362621401025928
-869575469875112 337502272268312
-859483749401341 336409172699255
-910505319192755 341929258526002
-872580223464631 337827985058079
947923372393677 129271591029218
28 29 0
926149427666332 120859874933027
926129102790455 120851519899238
918374073084098 122549879829588
305404042867583 210802150681833
-1145378593101223 368681500056635
706457670711141 2504638392458
926351796013364 120945344500618
1269288538668382 -22923018848363
809038515589109 -178760870171147
-1283344331598972 381630344134701
809038017648442 -178761206990582
809036863718890 -178761429851925
798170224349203 -180848214616179
17 33 0
-849206623861554 -378375718005318
947555374029465 -155249439206608
476442724907163 -110534999868570
-1043192101171132 354606122459046
640073633979162 172805036608038
-1087604092636372 359185748836894
-923593276621996 343343465905464
617573306445320 129467285015773
-1043646948587509 356343216732055
-872093725861674 -380386940475408
-1111668838528343 361681905682862
801812014556616 145902859535566
722307842736347 -55949303945975
350854989056350 -251265384552961
18 33 0
415551218566527 -143209437432730
615569782037563 176607295246801
247844761114368 242124379816621
321030295239386 204328521080160
-413030660668938 312498961478332
431362930765056 -121954459795987
-1262191129078286 381273874884049
-896537877930056 -382701929167195
431362595109658 -121954541162002
-368447772761094 -333501434015522
431362736438707 -121954505939915
-368448116054554 -333501451370096
414636438976384 -125952714029451
-367737947263371 -334091589913663
300436026688767 -258076818046099
-826745831045028 332845753321681
523442068163224 189629167109090
-344699501452065 275828564050502
470173792914634 196556804550920
-837554315454935 332950328051143
23 33 0
-533333754304881 -271878256566659
-869575517082392 337502295217001
-893341030523284 338893096780312
678876204092661 108559139194660
264024352290108 -171887381715406
-886810534956360 338200352021947
-916204614937203 342546320732724
-916204673698938 342546323344539
358284697025670 209150491718901
359404626040072 209044932913300
-869575499159596 337502273834142
986349458684923 114428747581056
986349469616267 114428746675686
-824840110041728 -376225952493540
-893341186659030 338893113354622
-886810249377541 338200313945900
-893341055920906 338893091733561
1122259440779107 -98708803514296
326369094660180 -160654875908346
986349534510932 114428929376292
678881259022476 108569865738972
1140949746904336 -91312979300795
1140949577405234 -91313049642915
-860969846735326 336570533356641
-860969752852153 336570523165966
-916204006106314 342544302907507
907036594250048 138175530869546
989158472178731 113778539504831
-575009729156254 -276615022890046
-575009821104521 -276615158898191
1140949467778332 -91313095138039
-533324638436098 -271889229492662
304059932242886 -257603750389208
-869575525216824 337502295205956
140638255848196 -278101452374630
-859482869313672 336407326789512
-859483014897300 336407342595084
-923156220046148 -384873078544823
-923156708641715 -384871969136701
-923156598002888 -384871959138543
1122256921016863 -98716355704151
907036414113402 138173657670350
1140949390685230 -91313393328473
140638141392465 -278101458936491
-575009922714776 -276615171156837
907036607990184 138175527401812
326369012118407 -160654904649183
326369675900514 -160654781240307
326368904149372 -160655106606888
-886810487421285 338200346999383
-863456623171087 336840379496650
-863456579934652 336840374805146
-916204621213451 342546321409836
1122259340025659 -98709083165264
-860968825380559 336568634389794
-893340983386033 338893091806204
140638191676369 -278101414206244
-863455843535605 336838538593834
-576484279789106 -276771506740534
-576484741886634 -276771558748910
326369798559687 -160654747425496
326369811906924 -160654742563991
320407136085161 -161762938580153
-573437378457028 -276438249070553
-561079405530155 -275032784727305
-913259168685954 -383993663252801
-325551617019122 273388680447154
1122113057049760 -98764378113403
-356001887923481 307078546275743
-915292633772761 -384249710526580
-922855237694954 -384844760921852
1143238413271745 -90357426450763
305877972601342 -164426316391861
-573444518019632 -276429398967536
-571093303883133 -276174804858814
1141369818380274 -91145658088238
-567053416595870 -275719829234574
-195853567594967 -316930885894368
286489980051376 -167921223770461
-579422194743633 -277110396195641
-573444597221185 -276429212483671
-915309211754935 -384203239202272
1122401457544256 -98655083424179
680084952576913 108102927196711
-923458727200779 -384950921635023
-556159954756145 -274475542714016
-539991247238337 323864021584195
-539991226467173 323864019637462
-907120916673469 -383505481164290
20 33 0
-344689088822296 275819613336266
-865703851585154 -379826090851444
-1125042807467748 365747102361761
-853224458128225 335727556606553
-532426399547337 323244617676434
-857847684395261 336231547590495
754639706711342 -39259176853145
-857848027318292 336229834054584
-857846606063121 336229679716441
333853616257456 230967101293558
333853439453131 230967124001156
-884738969103430 -381495713977752
-853225475461164 335729428640339
-1265433169398758 378358113088660
181299938307240 -273151958219828
181303033608424 -273151577878285
936002470368638 131925367667204
278876254700904 -260872862728129
-245036848838072 295646094286977
1116012025934231 -101044964536730
-795642960247936 329441105771313
981533212541549 115537238112169
399277298114 -202258391338136
1116014486475576 -101037625078319
27 33 0
1080258029187515 91722722700987
-921871102553772 -384821329466901
1080275041595900 91489264798873
-584371774983064 -277664791997998
-584371926583576 -277664808959355
302575509676392 210777739965906
-926337003471998 -385197248059629
302572002061566 210774390806108
1080258225659560 91723273250460
-1281838309446272 380853906207028
-1281838267656202 380853755761793
302572049974304 210774320649537
1080258025770755 91722714821632
-918881489715834 -384576823790297
-918228349879798 -384432908573340
-926337066266548 -385197055826596
-918911382923809 -384492753616037
303789364576496 211937342712710
-926354988182778 -385146320141220
1123254359203107 -98331742203511
-1281838309816204 380853902710745
701915001067189 -4880640590552
-1281138811010968 381042989659627
-467967044088432 -343613534807355
304948039165218 210512661585920
-81039679670600 279209342615032
-52788279062124 276196024477668
305843542791105 211180303418058
-81998982118052 279707473476783
1272507211328177 -17007429250493
-542308854999629 324113830746538
-99476895218788 242706581297002
-82938443136975 279410747403583
1269847695792688 -25643127631742
705013096603401 1993627765100
706665413307363 3231345942130
16 29 0
595510137057263 185268755308563
-796897807560733 346779104092867
-796897626498078 346779065257690
554120331242287 112781103939970
-737795410641319 322142864472429
758160530200606 153706781175879
31 29 0
404415434899172 153009494891130
923354853331258 136929711755748
929443915008352 135336747301418
919473247605422 122310153988910
919473205412132 122310163183857
705893450677359 774119260507
923112106018091 128315504416886
812872111346738 -178179564313080
454635794342851 215264876477498
702444009109978 -4305924580079
923055409815445 128348789857048
923055454508998 128348780488234
923055721062678 128348636131371
923055601429924 128348661209235
808706639416406 -178827832987967
924445768745488 134451798973243
924445773940397 134451797845017
928695237770072 132115829669436
924445781524900 134451796201721
930080670688517 135445571894231
930081011821086 135445498884074
-992277845729697 361561131419098
923270087165747 134705475871584
928926856725976 133302465758887
928926313278599 133302584449512
930021172855448 135432951365555
925220318357436 136533856464503
925220920584063 136533728527778
809341756708662 -178702532638622
809341524531050 -178702577495733
925230994569742 136524885209302
21 29 0
-138809641649528 285427357048845
980594405921565 115745946157630
1127914087064948 84074781622361
-130863854649023 -221384770978384
585630287973326 101879817103858
1211586190990244 -73509643892856
1229634949634893 -63449225437259
1229634670036638 -63449396392356
-847100729221291 335063491228318
980594430710500 115746044892378
16 33 0
571668572870229 142932875096039
314009743506459 -147906723321421
553763281898324 112176223291526
522022920377792 122833079133714
-737772444507647 322099225770734
295327948946172 -166334250413132
522021785392961 122833416382417
-737773754354200 322099370052505
266975794736595 182103757941640
314007708908989 -147907136480594
-737773305833168 322099320605115
571703641262101 142994811548132
-796926686118584 346837852212302
-1223126241146441 373457089158905
-796011596167004 344980901698882
-168536575015886 -313093918703630
-295447868631694 -327202660953859
321711915601098 -255143736519976
-810922117744157 330076273965878
-945258347888827 344389713762099
-1060040367544649 366862660816200
-908421759496839 340496106637737
247840492296863 242121018084032
247450149814816 241812443899492
-206797957816489 292231782748382
26 33 0
-468648576084549 -343772666957437
-928529924813980 -385368695279396
291767940442410 -166976589698322
-542017929988724 324077745910694
-928529634603125 -385369504195726
-535065620594084 -272088048481050
291770779802247 -166973996331995
-919501591689041 -384545131493763
291767820099425 -166976747069300
291770934893732 -166973866540148
-925971953308442 -385112169304570
-566657974043775 -275663588113302
-542026708765735 324089922311934
-919501585622209 -384545122543268
-921614003749582 -384801300534971
-566657958487234 -275663613200675
-547878742115665 324575191225864
-925952713713554 -385166568609797
-576911592752117 -276828724330165
291771089612532 -166973722033132
-574607083422606 -276560284644420
-574607048175664 -276560280674636
-564841644672558 -275458353393436
-928536744604513 -385349364762426
1268887889996170 -23992231755127
-925952722143782 -385166576283162
-574607122224643 -276560163823383
-547878760807039 324575190271478
-547878600904855 324575175350019
-925952729435752 -385166507116118
-572693177003936 -276344531848977
-547919197764276 324631782655887
-864712392050648 336976628690518
-538104213307430 -272423311813019
-578564336553096 -277014145341872
-864712412458731 336976667675305
-542026623248187 324089806739574
-925952713707039 -385166575627605
-574607114802907 -276560168159875
-920579465278438 -384640989606990
-572693168779569 -276344531633848
-574600104238939 -276569091186202
-925971993066294 -385111991169987
-920579187350182 -384641797839796
-329225021857559 273856768786268
-542026623962661 324089806800469
-329224936408381 273856701565614
-925952720854970 -385166576205208
-468648618337306 -343772641053907
-925952721354163 -385166569232221
304901394911082 210693853988198
1230046175253159 -28530107730290
1230045830297752 -28530959418111
-584704470658601 -277695375050618
-666907211787247 -362010352880871
-550301162430063 324802851133304
702569371656410 -6386553278061
-1283985866707862 381729930214049
-1283990203253609 381746099844340
-915092698974954 -384233665942021
1080261421900940 91858382503605
-915092666080925 -384233697687857
-1283822002912761 381123476604730
-1283985839142106 381729958604846
-666894569530836 -362007686368666
-58099505459692 276227190244666
-986662256998788 362106428193144
-1283822625748370 381125800838669
1272435700894867 -17149625964617
1232374784477141 -19665368640354
-1283827602056719 381144207229926
-1283985871497274 381729944197135
1229089584042358 -30704399360965
-65147612793215 276984765175926
1270296861158834 -24590123074281
302687870214309 210644911997599
-1282846132055121 381028282087496
-1283990190962474 381746048844380
-1283822083890567 381123801221942
305391579446388 210790162964283
702569483206754 -6386291657753
-1283822001025669 381123474824956
-1283990859615148 381748411514706
1270408822775314 -24200915644763
27 29 0
-600500744201106 307489139800979
-647883070889835 -360261350203585
-647869921730627 -360269237885742
-600517024488486 307468054794906
-600519568674391 307468335666748
-600499413183076 307489475820991
-600499360681730 307489212187922
-600521179213499 307468540062447
15 33 0
682861243960364 166129334003957
682915159577513 166243023534907
550592371760246 -88633726104933
682911617600190 166236164911077
627488540292258 -90841416183171
298321199312851 175906798895435
459521726081066 -236365257450032
-239027466568746 -235921943505012
457709683242954 -239076866671850
714050551448258 94203620625036
689310631539588 179772866866664
682861047579092 166129365622933
694980034059790 -67526001139630
93484623171867 -283574298597257
17 29 0
1062700558945113 103552771306947
-922946029514028 342022243383543
-1046076424931090 365697320282907
647217965017315 186857746078610
1244903809665561 -53430690259505
599576343453116 95808562065951
1232464320442710 -61689408373633
1062700395836341 103552840857086
-1043187209093244 354588652165241
29 29 0
-21288841740655 -296796185410475
797012398547247 -181226506992452
930843311596060 131605576834592
930843276190489 131605584717578
799652645804686 -180563667124615
923427131866168 133246770708178
923427253642448 133246743921835
921904550506644 133581381537675
921904578741929 133581375342160
925523083878893 121127638833073
925523236864542 121127605177042
8349226524553 -293444684108442
-21288542545928 -296796154564307
919093949979478 122527245322680
-13797919918036 -204400989439769
-21289002421220 -296796202729029
810037937845893 -178723683611765
926007461415093 126433396695293
928451996108347 132137956966599
796811623642881 -181114378406499
1003684409917 -294277584714542
801953529424991 17416901423196
801953528269360 17416982588209
807567469005586 -179044865196331
807567242008373 -179044744707671
-64209315107183 276155062454117
801952808881779 17414860472671
801952810308371 17414759827141
924312587467573 133051922477039
807567387258986 -179044716880821
-17431255506371 -297609087742427
19 33 0
-343986980577917 305756235070397
962308843162852 119871075982826
962311079133808 119876219346780
-1280647226759896 381804560265101
114170343355528 237243678020308
-299449443494366 270014768641816
-851019765019990 335487955457868
-228003381109585 260588641551107
-406517987811168 -337278251502659
-406263406883952 -337512287513182
-477363459487421 -265422294355812
-291135561915299 300625460300071
962311673752234 119876146655365
-477363432199040 -265422290525048
962309570943091 119870914158986
-847100787311698 335063544633748
-233231992365860 294459204026598
1014895249286962 107670141387851
1113610679224275 -101917324054881
23 29 0
-533324570434398 -271889223622634
-673563316479926 -362618619935743
-863456718138506 336840393301416
29 33 0
-65526658852854 238388215659073
-84961340328437 279624946207504
796803555348234 -181109917040549
288349922469047 -167589038275663
288349940349839 -167589035072843
288349940401676 -167589031099991
305843513110367 211180287260559
703537376473047 -4615541616534
-990694248380712 362350312337545
-73890295491777 278603575747114
-1599211777976 -296086747434818
-1599767492391 -296086809503477
704331374480733 195726997
923068358235659 128341099497421
-977162690803860 347701531663890
-12655341705649 -297320487424013
-12756545682305 -297330210478945
-12756864690351 -297330245954335
-979159117569808 349333350919255
-1598889210341 -296086700097404
-1598608963055 -296086668796114
-12663093828082 -297321232026405
-12663551438000 -297321282917052
928615387076203 132100707813943
928615330448663 132100720375672
-985738582447652 359877104312257
-985738696778386 359877112783588
-990692561413096 362350747613800
919630445865527 122417708811120
930197082945992 135471210617859
-650832116417454 -360531406742049
-63875880220563 277535672675625
-12667544155486 -297321660793208
-12667908833915 -297321701348902
-12654212483505 -297320378306929
-990694056305677 362350354086063
924146042552095 133088532260022
30 29 0
-986464205893161 348709864915080
918691980316667 122614878617437
918692034773600 122614866774749
800443034651500 -180412600614993
801668708591781 13313646272001
923368909053979 136489619360399
923050417155246 136992585680336
801668715894919 13313679501599
-988096969091821 350265230613738
932083145260860 131329260043639
-595745578871753 306915920747819
407113083462210 152969203836766
925909398631580 121035531141754
925909480504713 121035513117868
922202822369995 133515818210374
925699919610205 120959058684681
925699858137653 120959072222942
918692224579388 122614630527170
918692174753514 122614641362757
-23641342099019 -297067914781052
919472717267238 122444791505261
-24984970685313 -297377205607219
-988095644830908 350266210023397
809040665988779 -183140962444236
918829147725101 122450714504002
929497403564923 135611324533939
928026760078494 132231218202569
808287786271224 -178905815598857
-19988548407329 -296810660031062
-981056857295973 348168739519717
-984475810986225 359814453722891
923630507304520 133205933926187
923630422033644 133205952687525
809625228372359 -182736926435420
793582577635170 -185690197768045
797746686123565 -181082202559957
797745650752975 -181082399825329
809691597471119 -178634658506433
19 29 0
1166575466053768 70285161939154
799415670193648 158271892025210
799415527329917 158271918611758
964389545044228 123953042026824
964389854300875 123953008605809
1042740949227861 108893671567205
-851020607214190 335489790986169
1074925242487584 100155342752861
765026965497183 164551061078061
20 29 0
337345567900593 230518190437160
1114487056783857 -111562116577135
1272681866222539 -13040464355990
1000572830980380 111097734557407
526413792537260 194335038401387
1268267143730080 -28386302162480
1272703895794610 -12963718069427
14 33 0
513310767477218 204858644435475
262968214641948 -262915866823849
262964358911011 -262916361314503
15 29 0
1046330556299049 -123676514151405
682862410917160 166131724194227
-720996765636129 -366939164360891
-239026826920406 -235922946812113
30 33 0
-56687981679353 277006438217332
304911229077382 210621468495849
-2458615966648 -296182720432798
-10196672713695 -297046914568285
-10376409425797 -297065390906167
24 29 0
-869228229213750 337464642273304
-551652364743936 -273978412714934
-578832140618146 -277044183448245
-1283083572502289 381686928059986
-329040883915356 273833223344760
284233145548812 -168323809242659
25 29 0
5336131447029 -293784098790962
-923480736454256 -384888776603451
5277974492930 -293792572842753
801837967003487 15628186277998
-537684378477738 -272389495539258
-537684316893257 -272389488514306
5333728926572 -293784440631907
22 29 0
-1055511557490206 366563942684266
278876322236337 -260872848178660
26 29 0
-979307860841311 347941462699739
-560100882824623 -274935060974744
31 33 0
-990709873463936 360246998457042
928695306283019 132115814476649
-990709868050945 360246996821505
-650831982043886 -360531666910023
22 18 0
291418111004319 -259249991015113
-805404439361453 330511792054691
-927830318044321 342543844849488
283729254781579 -168411525725113
682424603426872 107213560726957
910032932648244 137539673387411
283729559136510 -168411226112525
585915186076230 -102940643934510
-879359047023614 338562290094355
-779640717008921 327681157848768
-376147058195525 308831105143514
-34323065627851 -207540709553265
-34319873188694 -207540237347951
-769734612180943 326588633607560
910033041694900 137539643158115
910032886583798 137539676046341
-846671506802865 -378152498576918
721733321208289 173123666361476
994754858245041 112473817892809
910033009734549 137539666193288
-716356066495583 320658001758884
528740298530096 188915981790561
-769734440983933 326588586430468
-531777267003379 298684144357241
323959053462547 -161105453960789
-928486932084668 343871220915581
867815546387762 146232129889906
269888208990647 239042909169511
269888280446674 239042900298918
994754591948267 112473743187005
555104034025425 185302182105001
555103997968184 185302187121182
323959066485493 -161105563155618
-756485426807060 325123612507038
-928485646055737 343869132526006
-511357679529070 -269349194293742
-693092717452782 318048344146400
-918638349028272 342808872875359
340418125264163 -252805463203652
-335387816767380 -248283951272311
565205095101235 183889077023951
-335387741835143 -248283881360239
-666302262936639 315021072385997
394466950870407 205459176202828
-666303144535960 315022640489882
-1087091771696758 366948669350842
-511341441389303 -269368269990448
-619497982721296 309679864539780
-805403666488728 330510095011062
-805403607116289 330510088504938
-832429521792807 333465770031926
-832429580636208 333465776448059
-1234374493806425 374703622016304
980596907571351 115751695508415
910033078989344 137539632451923
910032848912172 137539681235215
585915672782780 -102940217820455
381611053034297 224751066867006
-769733641741722 326586943630261
-769733737070672 326586954155256
-693092742112601 318048341579676
1080049621685932 91955578672980
42278488501578 -289709598276879
342266788523515 229884067301804
342266722338265 229884075841683
323958982009628 -161105582662142
-130864717964405 -221384866233738
-716355200948980 320656388444665
898018149261568 140067216376725
1050446567679553 98834221808128
1093836332380849 -108840438372824
713198703615574 174572144612234
278876607548109 -260872585064252
1263913563840877 -35176624452192
556278799270870 190945899868938
-330924008228232 274083552872319
429194101580141 208093808990181
1090308630946018 92031623552439
991010646680531 119022536867338
-13626953006675 272110954799711
26 18 0
-571101239102713 -276165063047343
-579428233069231 -277102671536369
1124884687885662 -97716812194399
-498206881163841 -267849657211940
-571101212812176 -276165060071406
684217394011710 106526399108980
1257254918311743 -42878227416944
1257254907822731 -42878238027830
-525808430080694 -271015117314473
384210737413120 -149551260972335
-497379936578154 -267730810738452
-534537552496043 -272012914889474
-525795993607742 -271030084478864
-497379953988089 -267730777288826
-25401111672643 -206218748545304
423547115647208 -141555280260085
423547122000385 -141555278935178
-579428210238030 -277102709892382
-915282338750761 -384278510745232
626901756772760 126484377110075
626901753245464 126484378233199
-525795891617420 -271030162831344
382180658354407 -149956565151823
-525795951815189 -271030121908329
-568220594403345 -275851351138946
-571101221899837 -276165061108388
392413078097500 -147915386001485
1124884691574875 -97716810816260
-918309518130196 -384439411180027
-918309503610437 -384439409893937
-1281002775472101 380987241777443
444263119901696 -137173649207135
472493127800238 -130992248227050
-525810351961051 -271012864395180
-525810319726598 -271012860695344
-525797755486564 -271027968856673
-525797722769589 -271027965107191
-356002032071922 307078560462642
-356002136516801 307078570487116
-567061684517270 -275709356415867
-567061733205264 -275709361914809
384207470343656 -149555278128167
1124887232543486 -97709165113987
1124887245557891 -97709160133097
-579428173392380 -277102664812938
-919504069419421 -384538141940389
-979279340385574 347921861067812
-62888415972719 276013289368941
-920550248244452 -384723282812459
-920550338489814 -384723290280339
-920582713446372 -384632131442028
-1053425999905859 366266138950694
1082604510214325 90771614289384
-1283007015311704 381073702215552
-1283006990262116 381073694885544
-75281153853424 277340474897322
1082604597483104 90771848691231
1082604894278647 90772691748783
-62113789483082 275944578185750
1272045912928759 -17413019467511
-75281229625087 277340482976375
-100225368318261 243426811103342
-902714906467656 -383209347274913
-76233036360801 278702267296461
1272306532894681 -16659056170280
-527783917616781 -271239286528302
-15344736157490 -204634852892246
-907956871988087 -383546356670470
1270178178676580 -23908944420490
16 18 0
-905031524650734 -383424876264880
691270223317340 43585471443089
-1256351221081834 377207261909422
-1257378530950702 380937248223712
258088965868577 -158889063169211
258091737024232 -158888536361378
1228528469710638 41438148383671
-355296374321850 -332419818264371
558320767348895 -224556867300031
348964974013984 227433380520400
-1257356325229594 380856898764557
423203785076260 -123919136414155
-489808234651537 294449054173044
193681640065732 195792690636590
-511322295914037 321923783072256
1130661100194891 -106543883540310
-355558068581262 -332211665379124
-1257415504428575 381072210673140
-1256360060719137 377240557959801
746570692239625 168840010136897
350560075557257 229170590338924
-1257383082144629 380954488691790
-1257403467883946 381028312134017
-354462644096742 -333088313867570
741273703648796 156491312903506
-355304560707099 -332414492849966
618098459919186 189992670306230
-1257415883039884 381076094897151
572260169345376 106707415986987
-354796270857844 -332821300164378
-1256410127387890 377421858305939
-718112321686965 340191387468375
618821282876997 191351046413274
423203908708184 -123921032047232
423201925129228 -123921506224069
254002965712011 239518456850416
254004313050780 239518289708045
-355548977204231 -332218684452732
340374010755331 218186498124592
423399272674132 -123657633461351
-1257415057265294 381070289295293
423203603323373 -123919179837014
-355556044095927 -332211553318694
326084707689741 203265898793667
311494948368231 -256483528205343
-404710409489505 312016167588428
-1256352570206048 377213031740766
500985950152652 128928960105334
348966917198385 227433157332585
350262626167382 228847129352757
311487677663456 -256491422445213
311488736880819 -256491283500317
1190604482555118 -83824138387476
-827520086306466 349370100283718
618099526091042 189992503996666
627486460666834 -90842350045245
741272754264674 156491343788336
456784962576509 172392270753886
333804020108010 211257409999427
298863824108397 176418725105094
-1257408784257395 381046895101527
-355552754520393 -332216020473391
-477055326928269 318249781777971
559661024434065 184674876773445
522023230512682 122832612669318
599233984112660 192023902417569
-452543462000130 289195007692084
-1223121313249544 373439735212333
-388020551139241 -254732693813820
-388021657092662 -254731692100032
289478491865117 202027621908454
-737771132790542 322099074328133
-412255998736616 284267379723680
567951406138019 198828567281427
24 18 0
1132555346733005 -94720104088181
681014593989883 107762332827249
681014683764843 107762298697744
304059901608386 -257603665377646
299972301606578 -165496648353359
-215258691113839 292642471042552
326369297931455 -160654838454292
326369420184399 -160654815725306
681014606375772 107762331362904
681014673956537 107762305670914
279683548022468 -260768640508944
528281333789143 188977943182351
-916204709191533 342546338403474
-215258712888408 292642473250658
723138295394425 172882414294603
1002445756028724 110653995301421
-215258672290600 292642469123350
1002448441680334 110660512304150
1002448415636858 110660518481223
-916204743431018 342546330957130
-526976831624793 -271146818181523
1140949542698528 -91313330238670
598032489077838 193096562152734
-916203788670307 342544279444716
624181663355148 127347307487667
366246761069695 -153080933274429
-893931406022894 340138901823823
-916203761426285 342544296620474
-916203947520282 342544316701261
1140946883537505 -91321360339960
1002445666188281 110654016614132
-916203958766300 342544298746046
-916203777535811 342544279973096
-916203912681005 342544294556162
281620600032706 -260518713646842
1125746791632970 -97379530591305
1125746811956874 -97379522781619
764630247826008 -32977244450345
974207149534676 117206483611269
785668515963620 161879583706439
-269495441046358 298089495829322
284847626372229 -168214294816171
308156654723444 -257067586228183
1125746725426630 -97379804193322
711798720767976 174808649321284
711798734632485 174808646980616
1002448393733591 110660527271812
1013141043071882 108102000565660
-893340556395172 338893038780259
-893340751505095 338893059463308
326368944608036 -160655099086864
987351934262161 114197129952907
1132555221648256 -94720408006051
-462541158121523 -343094300314861
396246830715250 -147144773290406
-916203950970805 342544296924838
-851704993889179 335562438870669
-1228230053366817 374019768688410
343434511438902 -157456475279459
598031649912287 193095039034030
473202279395362 -130827711691248
681014573734604 107762284849071
681014659778344 107762252137876
-923137817567683 -384925064487138
-923137861362059 -384925068021312
-368609276419828 278848681840513
281620600781480 -260518709681268
-893340466204237 338893029130004
-893340841618781 338893068926634
757983375413865 -37238552645049
757983303425319 -37238596968900
1140949685480840 -91313002095669
273107592981222 -261615644235421
624021342575700 121811250007495
-916204714513752 342546332057226
-551652911618818 -273977752014829
1121901686922702 -98840937799462
-906295921666594 -383403897277216
359207473582468 -138343301133642
1121901727962484 -98840828941708
-535516306511977 -272142191336520
-535515871277990 -272142141644908
706176464186636 1601722800981
460585069243227 204030669544718
-1278626199384156 381162959304074
-1278527882429821 380800739680474
706175953033320 1600544445101
-1282906544965057 381032153790896
359207643230379 -138343112013832
-906297475135160 -383399577392078
19 18 0
118160511557096 257559268500313
118160219972921 257559302165723
796965883871246 -185196554849721
-144015766544564 -223207305749501
-682568092523080 337127430317581
633105747576341 189127400921338
458026160087304 139811895882567
495342443040189 193336854948870
-560092022962847 301979657510132
1030781075821862 103774156031302
1030781170549138 103774132507023
1122932388384965 66332600552908
1138615695187374 80550178340892
-144170641580148 -223163415298103
-1272961775034733 381738119175564
664850809093710 -40695283970718
-170206338657370 252700864652313
-170205977584027 252700814652398
-1152306930584582 365913826930304
-32172505315456 274363129013481
-1252028700561877 380796942673356
1087124990242596 -120042331496149
1087125973067450 -120042044079625
1181897733848914 -87547674499208
796712093814297 -185118792992066
458436495544653 140379278555772
364479179815110 208574690921902
-331970812779236 274207658857805
-331970419149501 274207608586551
1072977635742905 83204396901335
-331970219310317 274207581639539
-553635150454070 -352192839706918
-423492720105835 -259047568658466
1230793561734279 -7336847678250
989402002935942 -139147057278571
797219421201487 -185264351758003
985829505354530 122954356963035
1716224544330 227637747458296
1715799150371 227637812943524
1027851491701294 96235410261763
-105765760456092 282219518521751
665536436179568 -207924658798115
982412421332107 115329282957702
-518858895579005 -270214391787802
1033705148629411 111324350254859
-638361013154135 310979430127330
1078704878494248 99184557190521
1242228925992234 31270049903738
-170201114053254 252698837422063
-470779633775043 -264651132111184
985860192959899 123023792031606
-652002896617122 334473247638461
1144473397379511 -89843608313283
898479484656222 126938219474533
665384144399190 -39552346232997
4170730639235 227877715047285
1721406949893 227638341295631
-1078353204598183 358253942861466
1031936346480445 106753853982118
1192359039194520 59807471692964
1242532513537655 32299721788252
1242532417718247 32299790825753
668231806948252 183567783640494
668231890387983 183567770232248
650067674233316 184035777379820
418912592073285 -241960200032198
900968336371496 141592007649907
-36066282954108 274399659063714
797346707083071 -185294938607766
-144170290935573 -223163366833946
118153275851661 257556220126060
982414622081735 115335057397959
707434916558344 18165885265068
-258827502809879 297865805158884
4170384534306 227877782186443
-82808406212012 278144759354143
811382472172773 158990438037508
-840961364272783 -377649343659221
952608844565350 128216447437797
1140042914004182 -103363644402749
1138617976598425 80557094777480
811383969352055 158994829812662
-819990364774734 348738738480031
-1272961700499507 381738124248940
811384655881260 158996309078985
797219017828179 -185264378591877
1138615616643233 80550209311703
-1272276141632401 379220493185592
796965448519166 -185196615040390
-1250856324752570 376559003074654
797338253326008 -185293342529040
1128797940850188 83860826696999
-1154774688654629 374567789922535
796706023776398 -185116722016454
-1252027214563511 380791610604347
-652003239683812 334473277280322
173133387590462 -174220733500794
-569665290851049 -276003093954069
-453808061472861 -341905714788492
-840850861758879 -377946711908515
1132679164450238 62609682378958
-652008421694172 334482366050961
575409164491203 -221999236180510
797357765054363 -185297373303472
-105754395645737 282217139262910
-840852792386057 -377947082641840
665537100349581 -207922911498140
900969298267116 141596846358699
476253222314866 135025377845386
505231895774505 208174753926765
735789581360402 83886399237491
664853364755485 -40689315120857
865474441814903 145475646816337
865473517455407 145475833467248
-1021667106664942 352353987016384
-170200933489108 252698812441616
770200054818642 166412614476554
979409229246781 108667664893585
979408987031832 108667723822006
797360581836410 -185298483844146
1221981246425897 44226547979555
986556955827453 -146357905907317
1078704720203858 99184602309076
567966685638676 108191636850008
735789771027613 83886281127633
862076383892169 134388176868980
862076079059110 134388237577392
-453804637492180 -341905365975246
945629749511639 116618746848020
985862491297843 123028813563166
1090616971598811 -109925224713523
1261605626311275 -38396919733910
1242528689473150 32287068585909
1242528750094953 32287024896036
-1078344100288952 358225905541767
477588019830484 167384593238036
1252083999995370 -47943191886265
920756422405699 -161054529069467
699032631348273 34056029839828
1078702715745066 99178612045839
945630272450821 116618627527627
945629850655266 116618723672380
797358954552395 -185297820901145
-823602090954626 -376456017912824
796711690687834 -185118721525042
458026079295480 139811899203068
495265337467252 193221797593472
1222232060508963 45065599236111
364479624612289 208574775067861
1055160454214854 -129099587107239
1144367734022358 -90166766270013
668229949069666 183563772143993
668229846854206 183563788569559
985673747574383 122606772928402
-1152309802484660 365923911696476
920757253659889 -161052379662733
-560108525236627 302002905595333
-638375059596429 311003525694201
-258835134332244 297870650013766
1055162660538973 -129093485045770
811382321227860 158990458625264
-1152302648661038 365898759658473
699715783240429 35580526963442
505230027236294 208171722865987
953839942348031 130320977134009
953840241541156 130320910766334
900968698719481 141591933285685
699032811617646 34056031644506
-1021667232145588 352346342157950
796706221825991 -185116533171514
797361881627746 -185298398939555
-82772887821079 278139595802090
797337829272580 -185293491786822
384444675082933 189329727965635
-299465467256380 270025311314886
1269227282004162 3292387466965
-366393974610829 278562774838501
-1112381542879912 364158018898768
-1253752156324609 376927479196338
418967795801129 -124928020596039
1135586234482572 81469233222494
-1275673160351021 381740658050708
592991854108419 99135628897979
1255298770597474 -44780219175497
1186828301354791 -85105970623518
1042740684275724 108892970154931
609078886930207 177567801450195
1105806893366700 -114280312618793
1135586265245000 81469221359151
18 18 0
-723306163932174 320502670758867
237307666431855 243410957216124
-1046323568285842 366660133374561
-923590322538385 343341180948446
-1043645538214129 356343061763935
-384630580224607 310101960117795
-1043182766261500 354568944016508
1018397662873744 98771970836580
5148389990778 270290277961130
218447435293715 -166267337401536
1266558738333712 -31729178928372
5147306224284 270290388937302
-734468032044629 341574526345004
-384101154346491 309586162129528
747754847996299 -43205842636139
489867448990410 -127048534183125
369973220019470 -135911754614828
505367732981622 -102608787912260
1238011447893324 35444235331503
171963083144221 199662078148589
1174312098261814 67391143408183
-699998007123985 338639622859885
-529403164846005 322992243272203
1212143203178760 -51060198743118
-922947876359882 342029457519410
1204078022725715 -77646429097702
172767646325007 200128205219001
172767225202720 200128279506920
-384634424322341 310105669830872
5152786668639 270290977521813
1272875695866616 -9785159305376
-923591139753127 343341268111266
-529390584093134 322975196104123
-775148336486476 327184404898024
-886876675274056 -381859574769671
850809935131338 151564469848620
317514738725540 212230082574875
1266582550362639 -31646659155609
-1267526110356908 381484130122642
822470537075313 156537619313837
822469644274529 156537786018548
747737595711600 -43250468444132
862691820653346 -168215621357886
850808703219626 151560707709052
598702485629788 135131065378903
-108960268190183 -306501438571493
1272891025236770 -9731816373947
218451747218086 -166264857351146
282542871337282 179054306289807
-723307158063005 320502780671286
684868653577282 -204770424243009
1238012927481324 35448665013660
-775149275811587 327186071537637
-775150657334119 327186223886783
850811595220146 151568982255036
-1163970596048102 367120711596214
-1267540750432470 381537708197221
783814049148419 51938326709045
783813584648152 51938775940811
-384638911360734 310110350040140
-235857379651161 294723599313565
-347974704982430 276236570479880
1024316152959851 113708180634452
5153840998839 270290861571090
340616327124747 199614262011955
365625903583701 227209537866954
1212142571052830 -51061917057623
1238012786400661 35448711163677
-143409935638159 286150551044642
-143409075418449 286150461827839
218691102183575 -166090082042752
218689344201429 -166090402964613
97577264087992 259917854637255
-1129138687230221 372748027692667
-1129138471213032 372748012269254
615583994324251 90181331398319
1024314025386654 113702822036524
-734470611547196 341578750850906
349951205047914 209710326328005
-194639725195491 -230035620139898
-835931264292719 333845798561670
1119922814204201 -99587703716095
-492338481109707 -346432605083996
407400324169659 -245997767976774
-61355440484365 237772457812970
-269732476461408 -323504288080552
-236769418882836 295244118854945
3323304450015 270111203411909
740471458508174 -191513641885609
-529861518332091 323611693144793
-509629462676920 296820013954678
-143390864410500 286144596149257
-1126394128602220 363198407990558
-1126394335716314 363198429524589
747755455988008 -43205961011953
-1129141233504025 372757649897225
-1129141457622756 372757665905928
171960733100995 199660990983998
240088301395142 -265678495512222
314984827512071 173139120032712
846149781375867 137531293771505
-347988607547301 276248681110970
1272914860834694 -9648851660761
218688855053275 -166090492268244
1119919770505236 -99595380053200
488424053905657 132420676527283
-734468242896996 341574534274220
558420483060058 200469762659378
558420652513727 200469737638460
1204350920962708 -76749794529050
684867346301759 -204771261956187
213978430225347 192104363234689
213977881960706 192104463867174
-493020564489404 -345692867604578
-269729241232696 -323503953859519
862694818162935 -168210222025710
-347963972974609 276226942294126
349950887235420 209710353952186
1267603272958707 -28108407557106
-813810399412295 -375605012664858
-813811088338152 -375605072517870
1227845443976666 1224393177461
354098727776097 226778163896496
-176095921939104 288494553147776
699714826157740 35579069368550
-176095539929365 288494512154366
431416109162291 -121881441009308
-834974640803000 349977204908020
621888434771678 188513533209188
-1152309572445005 365923887636034
-445155335975980 -261626068253389
-411689123571161 311090875043180
-826745974336730 332845765295871
431360711512175 -121956964820059
-517502801366616 322487627096651
-179438745329079 289863401951597
-834978151874772 349984658869323
13 18 0
718114728283418 175316621351559
1103979236378936 91160779086914
1103972265816277 91162916799131
1104131526376474 91625939442463
717983301749375 175017858314223
717983089608351 175017698539446
711860634559225 161429959519032
1260086512085851 15022777665908
1104039280684651 91337154976013
1104033602106545 91338893906398
1104117866618090 91588135033326
1239051845012634 -56812321862442
1239039035958966 -56821297839641
1260516547999585 16500283345720
1260511475349734 16505997297664
1098406049993169 75026168717698
1098397266052303 75029127155620
718034277659605 175132142784796
718041632960832 175130907540270
1260509168342460 16502892819402
1238704139444028 -57984492823298
1238694755189292 -57990898220440
714299913830449 166831564047191
1021912672943721 -137359623390032
1104149876110705 91678870600207
1104159425518471 91685930939651
1021841665233724 -137534644707407
1021847813119099 -137533095612788
717048989207210 172941112458632
711906068152624 161531724730897
1260516063677802 16494634647841
718123662551821 175335371467070
510683860654469 -228777050941441
1103980656660774 91164871962518
1260417464860633 16184084223700
1260423358782934 16177365310452
1104159598945833 91683719901476
1098393983238886 75020883870175
1103973844865278 91167231914972
1104157127850279 91676655887236
718125970837283 175315237981906
718115679304238 175316965886956
1104130263507796 91620711999856
1104136716891228 91618739700456
1260509066972590 16472592325457
1024738270596922 -129792928077246
1098396486990696 75029046714403
1098406617213900 75025634838953
-318997474143195 303743815709670
-319022359977108 303764962267462
717041710503900 172922381048723
718137342780654 175365539422822
1104051138138498 91370802286589
1103974497238273 91166760584573
717042689889474 172923438345518
1098333437898936 74843715150656
1104138410347006 91623836384557
1104153526343088 91688107896463
1104045967242646 91372496687704
718147640085481 175367367064634
1104152125849002 91686002321926
1104138207766348 91623944354156
1260455128653754 16285239849349
718150283929628 175372817845080
718142851592881 175374065371366
711865173088328 161429211110942
718052090073795 175150837866633
718138513947006 175365273835601
718146673025355 175363904284247
711911717034188 161530793535054
711859247587246 161426463762652
711863241249266 161425805185811
718115369485819 175316513688871
710744801275383 -196759799761838
15 18 0
-465641399995404 -343882131405862
-466369594053098 -343125178690104
390670219695720 -248247678692453
1082708252521830 -121413140025372
363116302898302 194124705511062
388511339159902 223954306432993
625347194335427 126977634971241
-903099388725593 353574245985910
475317675032353 -130359357309265
1055238365760648 100080401030183
1082709676910350 -121412731255212
1148026335008565 72627264067907
655060990769991 185297072111146
339031657420785 167495650460736
475315417567111 -130359857730813
1055235116891326 100072894131240
392751618905413 -245586666451943
1143348412105904 58327423900181
783080039403303 164124874230050
475321847588952 -130352508764498
475320525802722 -130352805623664
388513272413958 223954049939204
882428131131309 145073791507473
1143281976460566 58121910788182
1143346223547683 58317753004729
689373312945098 179905280747180
689450114245488 180067942459064
-720991057151473 -366947941813264
560065772873901 -221335343345978
560066938541504 -221332873589866
689476177723243 180123594086320
1043255709110192 -132139395932656
688369560489699 177773856318666
1043281331207888 -132066120820486
-720997116351238 -366938133340026
-404658067228404 311963462890324
28 18 0
795604828308154 -181493980094506
795600446295460 -181490612901859
811715321102349 -178248447665295
811708468948987 -178253351164067
-918881484591256 -384576823343445
811413889161276 -178462072590081
809863648161042 -182997975358367
-1282410646759961 381857578329847
952849273640460 128162002708268
1123251831346579 -98339330923255
793042109562753 -186084463314730
811717618456628 -178246826549720
811725190031341 -178241403142914
795445868980224 -181369540323422
811422769789475 -178455829823390
795600224123442 -181490651526930
795600546543441 -181490590388507
811422804881948 -178455820310827
1272252190889342 -17093855900332
-61292672139058 276570674901835
811720100331349 -178245037380304
811708614700838 -178253237166799
918251882480431 122717577741176
924890572187723 134355419323924
-660071894478762 -361963785646425
702569531907799 -6386049513424
918374165656802 122549720924144
1269513010397771 -25509714088164
924892094615828 134354335403702
1272573215698347 -12492036220307
926129407242103 120851648071531
706469394035056 2531474236016
706468920487379 2530519385856
926351944926352 120945428587522
930182574484899 131752736140073
922567060864313 133439765359839
918363029749368 122564685117492
925296504618032 134093103857084
918257806913197 122709263326679
926351956928432 120945425849020
924892142543846 134354304895879
1080515537012138 91471082503420
-1281922745329962 381774807297104
17 18 0
-855504993352853 335975353451979
798393436323725 146408871302724
798393969650357 146408773809603
697329658268812 163922648733001
-279422977997930 299911496493780
145288686679289 -279178049506266
-413066737770662 -337923063457961
-166049923426337 -313897054039605
-855503338365940 335975154983242
521636497311533 122220030732834
703360495654594 26167830027966
-168953237022741 -312955024184251
-1278082773313257 381862714699728
209547534614803 246775519245385
-1110296639285802 371401472901569
145286356677775 -279178325318615
-1110297821191395 371403852757233
766953403586948 65606371440289
1257460550342072 -42669511535781
138567896545702 205460067822557
766954196511020 65605816883527
-855504266613718 335976975091068
1106716657411378 -104389431901033
704188494396191 28039127194794
1164371933693324 70574037156156
652642865003998 -209998482016238
716926293043491 -58391225257004
676878601004784 -32685162781610
1067291704126184 84763139586354
139496338417083 205910564441366
145286939289114 -279178257020014
654164949594056 -206503893918902
766925150300710 65534572966338
-1107371796815369 361223012242347
-412188469842234 -338740970943204
-867787528647548 -380257853806827
-867786613066500 -380257775542960
1071054182475104 95160480227176
676872324868599 -32694799627533
-412511842332319 -338439820112052
-529630201123278 -349196232915520
1071054022651728 95160771734898
1040054146892466 109687485828516
1158340251048660 51830845868913
-354620665312838 306771749336495
-166067155278164 -313892016615285
-1278086093476395 381874507717389
763902524825316 167526196570323
1164570832723064 71193945060965
-529017650002432 -349890676659329
-867787847937900 -380257886591120
521637052426553 122219916661146
798439431255611 146527467062135
676875797215049 -32687142618952
-855505199426668 335975374962471
1158262203757416 51588953812624
1158262483202611 51588826364643
558373687166094 -110325711096487
630586497517014 174359026366406
1103168211611956 -114850601902819
429761397414300 -240441470458432
1106621341835612 -104670964520148
1106621026812291 -104671075730948
766954377437695 65605701904906
-786549933256532 -372826564087263
703026453167155 176281979112165
138136394879896 255243486558101
149465518683139 -276883277559350
1102984305600650 -115392050671428
1269790697249712 -62076904753
-786407468763837 -373215297414600
485984301160717 -232545057682945
-354619982721954 306771705445365
1037185570183320 102182666969951
608359821672736 132248536455449
-1110297090429202 371403799785734
-529635995160476 -349193395482990
-413069774824379 -337920346115956
-413068206808238 -337920191879432
1128072358922970 64401406092569
588061223037852 -216992997502440
1128003496378614 64193889029083
1128003057945952 64194057077416
-168952864578239 -312956818854352
697326653918361 163916152875780
1164371596414701 70574158404389
1072903388873403 100288529184976
-355203403869502 307293672919945
654234355039969 -206342821061890
-354837347430780 306966753215633
1158340494370974 51830747048631
766925708871749 65534182423177
586352827561862 -220342050628244
-302807808444198 -244142770300180
1270253330056362 1544131645234
703360164215806 26168788015363
-413067014732958 -337923090377606
1067291082468022 84763361299814
-302753282465356 -244181319129370
654235209456629 -206342773764635
-412187088884802 -338742542855036
-208370599549182 257930208403978
617541816615438 129408696940616
373920685384300 -250493452715227
-923591885891066 343341348590371
646536021166702 185510474127194
1073719075656696 -123759393425246
1142559514494883 79073325457755
615557464345001 90132010550860
599575780072942 95807557955458
1060046956696268 96317583928485
1156087912755040 74234062416855
476492869316915 -110459688508807
646110514492706 184670961553774
640074985409015 172807647367551
1244785885859609 -53831582067483
1232359720902007 -62039706511676
476586080619429 -110319356249149
27 18 0
-83401946353612 -214683672057018
-65707601678339 237830190482541
-572692983932019 -276344706558355
-572693018364647 -276344710439182
-75361345528732 277350432030195
-577407689130604 -276884369293582
-569407081622151 -275974135572560
-569399188506490 -275983982502655
-864711510100682 336974771831818
-574607168269783 -276560169132774
-574607145580879 -276560166577448
-577414189749310 -276876174603823
-566649437034565 -275674261078251
-577407766542177 -276884280596878
-579106903859469 -277066685448376
-579106856165888 -277066680085242
-569922703131150 -276032134434480
-527769830300673 -271256289648737
-544415382231505 -273156373544928
-577414175779226 -276876147250561
-577414205832536 -276876150631899
-436616554087041 -260614396109165
319331459258154 -161958463642583
-67184166024143 238632437948749
-566649474110107 -275674179768815
-566649505111479 -275674183263634
-869365000472738 337481256322102
-864712385386218 336976631509994
-864712378815471 336976630797139
-477952928542810 -265491233499980
-564841573035314 -275458452835962
-1281483943347407 380774087452306
-906761136240489 -383422739328955
-906711217650875 -383561864391842
953285030509863 128063230676387
-566649520419574 -275674128777242
-14452727495248 -204582271820123
-408277387745211 -257219599558360
293426155090690 -166676565062583
-577414153903306 -276876168564971
-572693036108236 -276344646972720
-572693061683810 -276344649855246
-329228135284182 273859322730108
-478957471514619 -265583299876788
-478957476040151 -265583300406344
-647885423444512 -360259923212766
912855892763505 -162596781411727
-79948881440708 277838644468588
-1281817090494533 380775493924985
-647885062545330 -360260187839814
923818472860814 133160647259460
795763982927090 -3442237969629
912855896685394 -162596769661748
922737371123200 128397557019729
-647885493314496 -360259921692907
-647881522134867 -360262303181218
-1281817076080688 380775434359905
23 18 0
340066619347744 -158093077445833
340070493740139 -158088839472577
521415540539858 189900783513584
286167561405752 -167978771281613
-871607849998186 337724342765148
983256473549054 115141485902203
329901558439274 -159996901106313
329901760346759 -159996872870915
340066910386649 -158093022687079
-915730847827789 -384242018222446
-915730912703849 -384242024186293
951425347355450 128484241900116
917727175401599 135900963820256
677611320599511 180490030396373
329898159683448 -160000668433566
621671387192769 189436796565027
-737948516659662 -368470230748484
329901715467392 -159996868029180
896463935377346 140388885972890
896464061194641 140388859806698
792439887025839 160644779051458
990399891709952 113490028957938
320000231686870 -255511760746389
-827611628853364 -376470970358354
1061711981451936 -119110100924640
-845297315142005 334867353752423
-845297249368149 334867346595940
286167318668607 -167978802276995
286167605966171 -167978751006294
1088627577102950 -110580277222767
286167553324852 -167978772723721
-1282826562476745 381601329989924
917727322737452 135900953196640
340070676325128 -158088904102439
677611313926908 180490037065866
286167340738461 -167978810661728
-737948574831114 -368470233722855
-871607052741087 337722495062894
983254200192849 115135795937617
983254020274444 115135837299297
-699287251016002 318744815695635
901834250650260 139267804079836
-561380214252084 -275066849988206
-827611678545134 -376470975960668
792439251661704 160643160881779
454037581106377 198556855064444
-761699907189800 325700724025442
-810337411420672 331052153460635
-561380125320990 -275066919196315
329898026869471 -160000768715988
-825558220367852 332714417958868
986841102085825 114315283055906
286167460394386 -167978686223561
-764517348295408 326012265883811
247963792894558 241011886506805
440130791992455 216000107064246
1080088806762899 -113365643202126
581441270229392 195625649790757
-781804638179225 327919464752557
-781804603734096 327919460959564
-328933665918991 303941462182924
1067588215130326 94445850620807
-882637771733206 338917242917713
-882637583073860 338917222497500
983256792133258 115141494360055
901834547363503 139267736739500
621652244190977 87515846223088
-923137773066308 -384925073343465
-540503970475529 -272697365982696
917324864824565 -161656167980532
913573964795697 -162446428093037
-863455697205206 336838540353803
-117393153090983 283195224191912
-655059773407128 -361514611581541
20 18 0
199362161555820 248002865424132
1114943039193246 88328470336019
1264044131781283 -35343635919502
371083664758543 226489730794714
410098537703170 221315641830551
914600665973795 136569875378539
-739999667234854 342048107355564
1248566906071546 27711705223043
-24448107523282 231631068219615
330617873076682 231736600673610
150229598764491 253829607454555
-299436675658150 270004806186372
-739997257306640 342043874804509
268526794094823 239567587913343
447982927805855 143042604200348
662946935719254 114359381848352
371086729685278 226493263106596
-743878944061838 -369471394657703
-743877897887285 -369471302038113
613452234612434 176921441507962
914543694443392 138778106050034
-1139685461644210 364628855727550
917363532224931 122769148324998
150223433519593 253826449600470
644074195273478 76029864729603
-822417889536171 331316235474857
-806530640019832 329601664863013
268526907260210 239567579393770
1264056991095766 -35299191856507
-430335310451915 314423932417511
466037366039429 -237907230600521
557950432801869 -86579458155241
-291830670636109 301128460672218
471991391749978 212855998356550
268530864605163 239570975607771
558193906133821 -86148007469396
150223528812070 253826440334903
914600270021494 136569962662690
51871168301879 -289940263609730
51872578076207 -289940102675810
279539124129181 238197238116528
758792937030538 -192210059736971
-1258826404112271 377538200121406
471756785590558 212533103209986
471756966474180 212533078006055
1272471887411102 -6104065929169
1272471892014644 -6104092561832
118598422393953 -280592854299337
662956924742831 114379946934135
330618010919920 231736577394008
1006601821803707 -141546504843839
654474195410809 -46731417444758
688004280261452 48503486726225
-229585196391545 261455430847266
-487856842646215 319763595530917
-487857072037870 319763616638278
858532095906972 150069644151555
-822957676530746 332430474986356
687422850135773 165513868211632
639097535872468 -54687907881413
494896599139763 209284694508776
-463817440635167 290579992433327
695247008344861 41194304465043
759593500056300 -188051724393647
-693076223755909 338033897001426
107671990106951 258763510812495
107671761271557 258763537109275
529984680227122 204621440197532
118590011977685 -280597026501703
118589209115463 -280597122319823
-487859842925766 319767342113086
858532211091398 150069621790239
279623803522509 -154744903851445
471994131353372 212859644185986
1272484844532786 -6058949585849
1264044069576387 -35343792890740
467933635378428 -235016263545746
-400394309881726 282819193953079
470173533766449 196557078568072
-135283456578151 285061286370657
-344712998539367 275840188135540
363085327034821 227316406556301
-1128629631629911 363484377431859
-1125040937155396 365740611570694
-1124260800325407 363029417336326
790811621270391 -10293927112502
21 18 0
137321248323263 -278352116133113
906260218194971 138337416949977
316233241944717 233219306283711
289012388981803 -167468146430751
289009407749544 -167470914183521
-833712203798049 333605645943010
-833712089870037 333605633523329
-640700322653048 333488893546213
-1231574227710638 379607517029308
562370562282978 184287208268121
284659858292904 237202107483974
450639516590243 198971875366461
289011896255602 -167468366261389
-575735605020594 -276696554937013
-575735137515033 -276696502433688
594236343058147 -100616883481995
594236684731659 -100616787126759
-1128627317576692 363475871043452
289009289178567 -167470835351105
900016710373041 -165394854402467
845480704728783 150638656284666
-783908845737425 328149547216387
-589579013152423 328974407637831
985927978805003 114526276185160
450631988044236 198962539994866
-589558751770424 328944842633548
-381745605942638 -254001954088285
-1182366504239043 376448982690694
-935320318134796 343345156641919
294115092208952 236016360575877
-793037524772026 346506644311386
682070070433844 181291690349380
584956258835172 102125479640694
-640700325070132 333488391280813
-1231574574454474 379607537825381
1080814136126839 98575112449654
-182298962011670 -314377283684780
-117831667400513 283480459038608
-117831787792818 283480471646599
269154378165785 -262123297018061
985927106166408 114524039047963
-1119836775762152 365082644083254
1078420252602579 91863404984138
590103293331990 180338599032673
1080783947062358 98490598296075
-1109562486636072 361492917602991
-1109563154364070 361492986973608
294115201812958 236016356551570
-1031294083494707 353346374276186
919438993265184 -161187843984102
796114774065513 158885021346126
616720859132354 89639440658903
614290664979373 90664851477347
910033269936594 137540650995023
-949206152892363 344810597668639
1271512497282018 -2838361048474
1048852201425388 104094703160497
620725772492163 87919296829987
620725681356768 87919336416018
801487993249148 11321675682685
677931354678748 56595470224378
25 18 0
975477321474339 116918520549531
975477414421083 116918499450434
993634205000726 112735903910215
975477282893730 116918452610755
975477388383515 116918428664323
-324610051039232 273266030265001
-854139429934484 335828748223641
406041481239623 -145160471410083
3650383948383 -295493811458280
-565056865705610 -275482675476817
-565056824013338 -275482670764563
341923710537056 -157738999666441
-572956600441390 -276384274745913
-572956647108114 -276384279992977
975477325713146 116918441322614
-861556417489708 336632412033855
975474818745941 116913130253663
999817959457673 111283073742610
-864562515072455 336960350041073
341923977096735 -157738786885246
327968017959660 -160357551822451
-514095144074487 -269665009095338
-514095132255157 -269665007732278
-572963891069055 -276375160573705
-572963847739628 -276375155690705
-858679216667515 336321819899862
1256878512406742 -43256720971471
-565048136086404 -275493545194647
-565048177328375 -275493549846919
-906270039809737 -383476623958659
-324610057900515 273266031186350
110550924193011 238537854266827
-505859534738442 -268735520950210
-557107442437036 -274596474678703
288268622957117 -167601350424745
-578832423893961 -277044021973935
422471042135320 -141779202789275
-531934836770964 323201889170688
-858678324152528 336319973812232
341920007473738 -157743085615315
-903863427302230 -383209839736203
-58897680090039 276850546372225
-578832281586882 -277044097459124
-578832369761668 -277044107348424
-856892818773278 336127823719403
-869229156267725 337466500867662
-557107603946201 -274596360239061
341920062017776 -157743093654890
-903863494164488 -383209846086559
-572963782326650 -276375226324092
-572963842712165 -276375233129344
1001318392223538 110928168301017
1135970646169723 -93358909216369
979004559656547 116115565029318
979004515077426 116115575206244
-551663130761845 -273964966733726
-903838737066907 -383278679296062
-324609954295184 273265955456002
-927004668160305 343711404766854
-858679212749170 336321842226530
-864562543181329 336960408103897
408541106532071 -144649692413243
979004590730344 116115666472718
979004573848558 116115670326636
-858678311503516 336319991494932
-499698211823706 -267999879032285
-499698206999430 -267999878472630
1017227863449544 107112221174359
1140433954004129 -91523627390704
801942035100376 15937753594309
801942024010849 15937381312734
-923480823956776 -384888788823309
1122114341457628 -98760520441435
912777147692190 -162613746702331
912777105809141 -162613755492521
-328372152043555 273757259293992
-923454919517982 -384961682446679
1256562656333014 -43552148610957
1270199743517443 -22404697256432
-534524767911492 -272028337120377
912777173203096 -162613733693590
801941211730277 15935289196822
801942877330642 15940260161512
-524048418761661 -270829799318570
-1056046895488471 366471528319687
-561070548495352 -275043789241173
1270565108051483 -22873712401644
-329481353557259 273881679339364
-923454917450323 -384961682280934
912777100002756 -162613768930755
912777141159479 -162613760292986
-536344639852487 -272236628607017
912777161315903 -162613745984994
-545678902935132 -273296949071609
433847659284788 207496766735241
5276639917002 -293792742911763
1270202595601727 -22394787413460
801943123107748 15940665395158
801943132946906 15940996781913
1143232847232944 -90374305889872
5277487299053 -293792628240647
14 18 0
584576939685700 196564998114124
584573104109812 196565575295660
576404266427303 182186776644506
54932165932060 264727367533754
576407374922387 182186332200931
249471698155757 185470553476091
54989940392577 264747866008641
50128840841973 263604223511394
-762576467319880 324812972128113
1012651696737453 116596963425169
584561839681692 196538143517528
305287152850926 234605044662084
54984776743896 264748445841092
1012475255918192 116163852299557
-763110053836715 325855106236585
352569193183658 -139690295402460
513806582800553 205623463100221
967439035426962 118729749370532
514379367856359 206508208011073
513310937791374 204860031419554
964194529547101 112169671873177
467625944740431 137312976620941
514594536941063 206842251251113
32 18 0
-985744613981645 359879827156703
-985744693727146 359879833065916
-985821871063008 359914397447635
-985818493068957 359912899617256
-985818409917555 359912893448991
808041875761200 -179113423300847
31 18 0
931367881365734 131488729914184
-604077309445097 307879482422075
-84162575065974 279540343173175
305356609455125 210608047931158
407006666762780 152402628701159
920498574890200 122228670527746
920498722445776 122228638341996
926736079618874 127553321726978
-977160553547398 347699788786793
930323069870890 131721355652592
930323057016267 131721358512185
702499106354034 -6221241784787
-990258998257137 349066399609201
923536790645159 133222631861501
923536756670580 133222639335995
923354732728518 136929897851878
926621915899850 120885670408538
932052721202053 135073585139540
705855103259210 686286315892
920515934547172 122217422476720
917979416709364 122776817641179
925296989844280 136469864960466
-977201683755979 347735718913661
930201055253613 135472190235290
925238094573454 136519053013682
925237879704163 136519098664253
404415600928190 153010108269356
930201033369741 135472189185076
930201259975909 135472140694312
705855156288824 686434715521
705855094682291 686262303537
702499984311881 -6219240356883
-990226344697438 349126228532002
29 18 0
-44362363862714 235247301604854
288563457382893 -167550599371960
288563435093202 -167550603359054
-112648054005006 245235792787971
-112648094463722 245235798584921
-1283022552109074 381680761158614
-51258288255425 276423506698588
926149376043542 120859886129358
1272868430621760 -14139786621094
796800032104410 -181107879656306
-21240671569292 -296792765234248
931132803359776 132997093355690
810027816059523 -178730075135336
-1206752817683405 371779697369885
288349970204164 -167589013906900
305378429492705 210732596106804
928534753719302 132151377587016
-16605119296416 -296429137579972
1270132556871726 -24024706974537
1270132551902914 -24024719593587
796071833468164 -2927906199085
810027607132769 -178730208817537
807536373582618 -179059650273411
925523922798035 121127833686473
30 18 0
930843299319664 131605577991344
403135200964151 153865774543720
408497930917026 151993301962346
408498978426535 151994273128987
408549474434661 152040732413793
929530984645104 135615506533065
929497330320506 135611432638543
706030317834759 1651661539300
-681133612589894 -363317136209041
-989320977134211 348968588305236
-989320753504778 348968564984807
919462662726472 122454434101514
919462555991571 122454457342661
924657296415991 133008183427905
918829367178563 122450405990160
925892914278964 136391180015592
-988058229816886 350294523645499
925677125956948 120951059721490
925677190373188 120951045534869
443647970142301 199808293239524
407114339183192 152969947861206
-681336961201814 -363890605486771
440504692913791 200196755372190
443524914318308 199704992376209
-986421954129030 348729093303098
-681135890688262 -363322640351399
929497091078174 135611401005679
-980385958208566 349434094712295
931725989560980 134700986569373
-986514151152757 348686371798234
440458250984476 200054547014782
440458354931718 200054534596402
931725982135879 134700989581325
931726534789157 134701244018814
-988095724592984 350266186438108
925148243170569 121210222478770
925148350495068 121210198883083
-647811469394705 -360859345249297
921375619825996 133697271617026
-986421838357082 348729082037245
-988095715041749 350266184365010
928129929489426 132241129023005
443524898647321 199704984716516
-980384888488411 349432880990594
812520285532322 -178089934390925
801957495443503 16874387328710
921375553927822 133697307978611
706045726940913 1686922473711
19 30 0
1103914373693596 -105381336578328
635658968747545 188728273050497
628378622746695 174691847670629
-366395942558099 278563022368194
705493933370942 25023117460085
628378581923022 174691853632914
628378537677498 174691866758170
-419843034954327 -338588951204204
1271015875392619 -525564788259
-863398441858827 -379882439224678
-211278511084969 -232315495950817
-860256279741511 336493074307235
-863397942351951 -379882396467965
-860255475927661 336491219927602
702757623820035 30786366335559
-780297007962198 -372679994369680
-405619636589684 -338102634381328
807082651709857 159780595898432
-792082034724005 -373711593192494
-792082410711273 -373711626052894
26 30 0
-1282370095185234 380987141717525
-1282370079966722 380987137575958
-576918236547500 -276820381013865
-576918263240469 -276820384017684
-574600052200732 -276569098880085
-574600080949323 -276569102110335
1123010803788013 -98424204331505
-1282850166896558 381134672048356
-535982637620606 -272180816531004
-925972012574493 -385111993244443
-1282347172439601 380902438164215
-931034965149517 344144028907196
-564832833572034 -275469420625329
-574600182515200 -276568930546872
-578570487026084 -277006359806013
-578570442258075 -277006354770934
-1282370030327340 380986944854312
-919501591179817 -384545127090409
-566649429362881 -275674290225325
-542026712526903 324089922633171
-76077492752895 278682514261137
293426201636655 -166676556825704
-925971826070645 -385112001831744
-574600087082965 -276569100921947
-572685706347779 -276353933893551
-564832821470162 -275469393004274
-14458699869225 -204582544685761
-574607110007770 -276560184433065
-925952889317033 -385166110033086
-330536862230642 274026664676993
-580624874514359 -277245067563541
-925971941651301 -385111686341635
-577407725855649 -276884276030528
-1283165810626222 381661089016040
-560110372805746 -274923228967786
-463427753069846 -343183859858444
-928536729585481 -385349363295294
-564832827003835 -275469393644554
-564832849637996 -275469396198065
-919473235964660 -384624879185627
-14439925606045 -204581419084245
291767749477287 -166976763644861
-328861557441196 273810230454797
291767784981505 -166976757830776
-920998627477560 -384750969586236
-468727770069992 -343689975401469
-573221468630611 -276404066077780
-573221419169258 -276404060504414
291768010569612 -166976576984285
291768078605083 -166976564775877
-925952563926788 -385166520045400
291768101530842 -166976461756394
293426438660803 -166676373089288
-919501591303089 -384545123047835
-572685725890450 -276353902360996
-542026711699293 324089922296332
-1282370042530059 380986955267802
-919501597080020 -384545127603837
-542326325865499 324115313716783
291767744601650 -166976765184238
-923684945372500 -384954601603693
-572693178691648 -276344535015430
291767910054625 -166976719368710
291767856350402 -166976729005546
-542009912817288 324066668957019
-925952883033186 -385166106006058
-925952712979879 -385166095534128
-985991281147586 350039011353256
1123334022864306 -98308107530479
305417895972437 210421774939630
-542009846074420 324066575560368
-468727812041425 -343689979672473
291767776015197 -166976756468560
-925952894502282 -385166106492660
-925952891814891 -385166106715003
-572685711244544 -276353934380346
-574607029860782 -276560359877316
-560100991432299 -274934919890168
-527783976264695 -271239293254501
-574607040553760 -276560279764946
-578564249218576 -277014171336678
-542017736921319 324077470832661
-1282547506486626 381643092945784
-1282547492927028 381643094632772
-572685695716958 -276353931912577
-547919278807580 324631865393314
-923020943060904 -384860833698464
-542326315262780 324115312540824
-513344289085533 -269599227338573
-576918225226699 -276820367693902
-566649435552756 -275674286550188
-189554989847505 -316276035112929
-76077007998552 278682462527169
-580624884031600 -277245068691953
-923002097750670 -384914104099103
-928537170766173 -385348130489130
291767789650621 -166976739406675
-919063157890218 -384506211730666
960628694308135 120244264489814
23 30 0
-886810415574633 338200331599827
157626636817616 -276044871763834
-336802942857028 274824106726906
-656361619010730 -361046038499340
-859483917336809 336409223929029
-916204639044185 342546329404359
-576478030071956 -276779919972014
-576484350268915 -276771517447553
-576484667394759 -276771553139611
-886810342953285 338200331632475
1140946760818546 -91321411262993
157627798027013 -276044634941576
1122259421582204 -98708808306477
-336802949665793 274824107594499
-860969680444457 336570515284889
-870801718806411 337635223052497
326369041940956 -160654907736792
-335746324966933 274691788591942
-540516972923682 323913362921842
907036393104275 138173642574406
1140946737006742 -91321422206967
284850595528020 -168211487335270
256763935170153 -173152876528832
359404629040943 209044919523209
-673568369733517 -362619047142760
281620579517895 -260518710024271
-863455770149075 336838529916101
326369051773616 -160654886267140
859305856974345 147926316825830
859305999777051 147926288559898
947924527611001 129273338805733
1140946818725697 -91321387275323
164267548775181 -275236328294796
-576484481603509 -276771660771573
-576484348935731 -276771645839499
1140946741854992 -91321419132745
681010014404223 107752274102327
-673562722782131 -362620248146723
-540506171016129 -272694682133735
1140946680665560 -91321444564259
1140949340528928 -91313414138100
-123201873515175 283802368892310
128482503105014 -279563301258214
1140946702357547 -91321436594123
281620641352693 -260518622498559
-575016605757678 -276606313764395
-564499305548355 -275431792310145
-576478046658068 -276779837418211
1140946844835938 -91321376440673
-564508128661458 -275420759315890
704454626638451 1019949126082
-167700776781429 288391024277971
1140946794313919 -91321398430116
907036379921328 138173645366662
-886810034962605 338200291276937
1114754266853468 -101506339786098
-923137793485196 -384925067337880
-923137882145156 -384925074492750
907036636587636 138175509979020
-335743000399434 274688948497796
140638916839198 -278101365431447
987351844377022 114196992081561
281620677332707 -260518614154932
1140946715748645 -91321431036293
-576484264496787 -276771636469259
-576484565830160 -276771670385047
987351881615206 114197066790036
-886810120331416 338200300250106
359404626174746 209044919378064
1132552737508527 -94728045960131
859306120741270 147926683502932
859305986931611 147926709989067
681009992960318 107752224042025
-580141568771463 -277182905373347
-916204099967300 342545476513779
987351923617980 114197132436098
-886810375674708 338200335105861
-870801731473098 337635224431972
987351936231842 114197171320450
17 30 0
-1043185242903787 354580614802914
1150008238699711 55504417161174
1156126707638406 74353779579097
409322200487603 -243437705647204
460945682186150 -133546219148378
647245533846846 186912305830918
-507995972009658 -268960747102888
1156123441633625 74343823169301
1244788256727880 -53823509534454
476494284528668 -110457529569850
640131655817092 172918595205131
373921498159645 -250492391662471
673425564352100 -75618252993422
-507995395779913 -268960695818978
607012804343211 -217173402758933
-849103321038819 -378657569479640
617550876807979 129424796112747
617542164186519 129408215102293
599957799689191 96512681724298
607012950171515 -217173380226285
947554826262431 -155250809902098
599575035265135 95806072381163
-507994700756726 -268960615600169
-507995259635954 -268960664743686
741536515550637 80889254479007
1156125807597811 74351125073985
24 30 0
-329040779636371 273833152369942
-920148259554465 342969862089849
-920149270375285 342971885046603
-566391522296529 -275633486507360
-920149356178296 342971954810528
-920148202832293 342969855981271
325028029345289 -160907129652322
-920148209384151 342969857665020
325031545928523 -160903376601593
-927003857882512 343709315905921
-329043698911612 273835669030423
-328033123750481 273704262207853
-922024553375772 -384834778504079
-858678291967546 336319971886870
-920148287187030 342969866058318
-538604926598506 -272480514369716
325031375889294 -160903523588348
325027899265524 -160907246516088
1125455742774070 -97491540909964
-535518256784138 -272139723946410
-329040863908642 273833219289663
-535518292349110 -272139728012601
1121362889288898 -99047126225260
-927003903101275 343709342265482
1141817021317762 -90959426786480
-917455412531259 342681296084991
-578838481435832 -277036499873710
-868394829033395 337374279989216
987086631693529 114258547208589
-918103187090892 -384421131337166
-888466256258694 338376069134352
-578838398943406 -277036583630375
-871162182780307 337674276350937
-912349200261002 342130236031496
1121898028427823 -98851940722620
988046631435149 114036308088114
-917455428605262 342681291702529
988046632719409 114036328294978
-329040702866550 273833143531388
-329040634885041 273833134837736
-535518320420730 -272139722544281
-861557357359801 336634302792737
948350686241879 129175535155900
-1282943740700012 381169848380109
325027823451454 -160907269212927
325031571685235 -160903371820622
988046599220174 114036223911664
-861557362669812 336634303392920
975477235757512 116918463395591
-194857584370168 -316814072852446
-917455439694911 342681292901359
286910330251670 -167846315264241
325027934666341 -160907240128260
-577177177536864 -276849481124075
-577176907483382 -276849450737449
1004519021449944 110168568610249
-578838454210970 -277036497000806
-328033147850649 273704265266680
680381331798534 108002718894991
706176494107430 1601807245517
-329040787985343 273833154416572
-864561704078612 336958520619851
-535526973457653 -272129214535090
-535526567548117 -272129168108565
-920148577983540 342969896498070
1141817173849248 -90959364251027
-535518285773379 -272139720024408
-912349141477199 342130222657697
-864561693190987 336958537844060
-329040731601597 273833144726550
948350550876552 129175549884766
948350663380932 129175524580627
-329040774895756 273833150196748
-578832348780979 -277044241365112
-920149280113850 342971946841485
-1282943652490745 381169529913639
-577177005347655 -276849682610077
-577176758226160 -276849654802053
-920149377375487 342971949637311
322864104809668 -161305510773158
322864018091372 -161305526836276
988046672279297 114036319173057
988046653986916 114036323410541
31 30 0
-1598502079231 -296086656096116
-1598896291111 -296086700126303
-989367487100435 350403519929153
926136063876697 135901014250662
452051900601016 215621774338145
5505226668891 -293927282323685
-977160723802115 347699806570529
930197134483597 135471199216576
452051611498624 215620707395263
924089660653468 133133257190951
-990258922255957 349066391684636
703547171498240 -4593192018863
-990504549403211 362395404686768
924089675612465 133133253524461
924089700594145 133133248026119
-989340767790371 350435425474433
-990709647903922 360247007870402
705893276546724 773725650492
-12663040833729 -297321226132927
-12663604455754 -297321288813145
-601522252373790 307584281098240
-985738400154034 359877025311602
-985738533248434 359877035173203
-979159299913052 349333393918499
-983129358789392 359714396928634
926136799046250 135900641019105
923534159493665 133225199315262
923534132141092 133225205332670
-985738526670956 359877025821090
-985738359925657 359877013466136
-63057833386543 276624575291043
-985818300872496 359912850616739
-985818414192205 359912859022914
925220168255454 136534137574695
-12654095708317 -297320365358174
-63057693900590 276624563502468
-990653862430725 360272111634413
-985821890191921 359914398867545
-990656317671799 360271027481877
705893325716518 773823994889
-977160511111221 347699656306388
924662259638037 121174362456496
924662165565070 121174383138555
-990709667537264 360246982023795
705886624533505 758479724350
-990249643801172 349083415048106
-985818460027861 359912862024388
-985818252883852 359912846658228
-990226268686426 349126220599193
22 30 0
-841253905482140 334425530307496
278875828177678 -260872874732940
-841254757833594 334427327112438
-328731029635285 -247452484586157
-247609368939073 295904090703089
-1121911509636751 365344764279917
-333001463093221 274341474956315
237193349366429 -266044119373327
-247609356807321 295904079171182
298793729618708 -258290966493794
278875875012738 -260872826229332
-330913894364030 274074855796275
-330913473032099 274074801947534
188644930387899 -272247909654495
-841254779733326 334427358832207
1116874921631890 -100726991286786
-332998228405665 274338840342618
-330910103291173 274072103879130
276021001816645 -261240789824721
990397277352892 113484206233380
990399786829071 113489970304108
28 30 0
305001666876961 210415294292236
-1283990861761292 381748414166390
-97889769880295 243110718204815
-666893502494160 -362007430505773
-915092752987410 -384233553920709
-542054081197643 324058664436122
-64311331781670 237580249078065
305001512550020 210415146351987
-1283826994447918 381141941390490
-541948991088212 324053616470611
305391583868545 210790165715183
1272548750609668 -16755987000720
-666897316948550 -362008062744404
-550301188028309 324802932310295
1270070965304984 -24553473446973
-97921713281241 243116619256436
305389734590073 210788386453325
306129180905030 211500464077164
-915092732214826 -384233552504567
1080135878692720 91505946764178
1080135881917540 91505946342357
-97921740765082 243116623244702
-915092691643445 -384233700221756
305001670339572 210415298869759
-327783920030112 273672433354855
-1283022547716225 381680759020277
-1281459941101647 380768867948033
-1283826946016204 381141905619042
-549136155240077 324692949717270
-1283344320770354 381630349192995
-69954293380177 239040008015646
-1282976683414918 381064892502616
-1282976678721176 381064891148705
-472384319926309 -344061213242238
305001670648271 210415298666376
-1283822003510806 381123474148546
-1283826979081237 381141915524497
-1283826945061192 381141905580476
302687900849399 210644873921962
-542380195739552 324120008225896
29 30 0
-84961562090540 279624980651881
1080201072726978 91614255774024
-84961566070277 279624981193108
-21239751074382 -296792661643489
-84961577894952 279624982442719
-54806368514323 276412511478731
1272505691508273 -17012689363818
288350983555507 -167588061093538
1080200093639901 91611505400220
288803202656375 -167507811995358
288803106661376 -167507829170720
-81999253665519 279707502310878
-52788240017240 276196021604403
-81999502099763 279707547187858
1232420421533348 -19273212977436
706679371398293 3263276182186
-55833144573338 276914762984945
-52788271628626 276196023677530
-84963655746954 279625297378877
706684898176382 3276008427156
1272507236422892 -17007344584444
-55833075314967 276914756006618
-84961447696060 279624962975747
1272628354758808 -16249463640047
799659904821638 -180565113037853
-52788232476442 276196021803830
1080244360340414 91735762761640
-54808924719917 276412682980848
16 30 0
-796925874113002 346836438162223
592583795235626 179987643344333
704189348414793 28037484683524
-796923035240098 346830781198628
-1224768635972497 379211466254667
369757795988533 -152398222825824
600298384455464 193960763344475
-737768423868850 322091525639879
-787883599863235 328586830813281
-738300032568381 323103838235896
-796011628246398 344981231205982
-296847580489759 -326283815224353
-748548070336470 342768044969772
704191585683744 28047460967984
-748547695996880 342768013311644
-296851016909865 -326280300445916
-787884390267583 328588546683677
-748546139780190 342767881549333
554142228913360 112818084537326
18 30 0
-445152817784810 -261628717687274
-423522343837720 -259019368281386
-1262198776904460 381302264584943
658200123485513 182723627862297
431559459086802 -121685405205026
339371668755698 210828220565208
-810922767139868 330076351484648
-826745906354308 332845757875726
-1057085129526218 356023137779671
-823603494840950 -376456139556470
-1060021654566837 366794343761569
-1152306658510427 365913810552329
629322803387938 125690843653828
-225090006758993 -234088833661613
431559553687737 -121685346644251
-826199235633885 331714178080413
-367409493451450 -334364261692630
699712889473523 35574755350513
-826745100863855 332843990836867
613285871301304 189860018190081
1140075610127503 -103261659634574
-909026599045150 341770770675325
-834977374569130 349983038120306
-823724847591311 -376125850678535
658198583140982 182723875198470
576395888601805 105256855897890
30 30 0
-980386867284268 349434190863068
-988054952991453 350296462590633
-988054710663505 350296438229355
-988094884592920 350266128245397
-988054740500832 350296441190265
-988054906041303 350296388456794
-558626929172619 -274759450796093
-81143461443422 279616633028822
288657906684786 -167533933929234
-988096105704136 350265138043555
-988057512984506 350294446182514
-604088248605977 307904246518386
-980448365108042 349472562197711
-980384619161525 349432785184055
-98683930459558 243226759264434
-980384817139677 349432873235051
-988054699581922 350296435189410
-980384724310620 349432808699407
-988094876888828 350266093889825
-64237322746221 238198066239385
-988096174802200 350265145562345
10919421026517 -293148225209567
305394895402653 210775033368639
-542400600964405 324121737581005
-980386928250605 349434166685593
-988095975881444 350265123405071
-988094738112326 350266079919056
-980452609138640 349475265294218
-988054798217752 350296434203455
-988094750055068 350266080166857
-988096078900637 350265098585866
-988096079771027 350265089432821
-56687409483696 277006396257399
-81108513383735 279611711154385
21 30 0
-531068215673654 323391945182949
-550842868747094 324883294695781
343634006097784 -252376324050294
950203220202833 128758215515856
950204307470805 128759993256179
-1115456990034711 362105490969338
910033151416512 137539627007344
1080022183312638 91878289952497
-844720581406243 334802852165000
994755122748918 112473729042330
910032788780980 137539713218482
630246747199457 83662815739986
910033190484435 137539611371353
-550820587003414 324852325537183
1119094478385814 -99903595258623
1120768136071294 -99277366924873
-1266080886763261 378440722952783
367498127391254 208262658226504
801486535407875 11317427546180
984066859840969 114955284862610
367498027604650 208262667969333
601257361187001 -98620062678646
-847100943884300 335063568354338
1119096984775742 -99896145307528
-333989110454731 274465247141071
27 30 0
-921151788403049 -384763506537254
-921151791140296 -384763501564847
302575579101705 210777815081798
-600496215314600 307489102955172
-53969245615261 276474769289352
-1282644362407983 381630312168069
-328092027291602 273711797026250
1080259142559268 91725857637245
-1283707226953556 381094046729220
-1283706710938023 381092134583546
-58155753657470 276771157913658
-1283882978434496 381744386343265
-327976279222393 273699158098027
306799973811156 211480894087514
306799983601972 211480896173702
-600497503906807 307489251974409
-1281838265548901 380853753798949
-1283882981475186 381744394485092
-1283887027231170 381759391938500
-926337053419958 -385197498165334
1229695370667020 -29366848064248
-924130784495526 -385004692443997
-926355004295410 -385146282382864
303789220739838 211937310394387
303789189075850 211937293827031
-925127679028500 -385099667776511
1080384392122348 91796236574342
303788447625044 211936569120300
-600498245343771 307488507126860
-924130783821067 -385004684540189
-600500606630004 307489618867620
-925127774981374 -385099411300648
-921176380707420 -384694224319903
-1283882404618936 381742285363304
1123254360615844 -98331741649088
-600499913784986 307489538560952
1123251832003060 -98339331609042
-926355011781375 -385146275508280
-600497550112000 307489002607518
1270625825298953 -18188398012246
302575580342636 210777813695140
-600517837127702 307468153625108
-926354975125320 -385146347289090
-600518066739948 307468161465097
-926354888705491 -385146587945502
-600498079709216 307489325528179
1232186164806605 -20995700404721
-600518803261733 307468265321561
931390734736866 132938649550892
-918197494749224 -384519633632096
-1283882981194130 381744394626160
-600496782982113 307489133869453
-549740034163562 324789243594461
-921152091093708 -384762662431093
25 30 0
290158139747181 -259413669434264
-571093458774704 -276174789754280
-571093623605222 -276174808302041
1080227104000611 91493503347182
1080227070863704 91493507259324
1229363644103838 -30067592863274
1141369824264056 -91145655623000
-329495774187721 273893552802633
-571093610558486 -276174839380579
-571093424295572 -276174818420980
-550073900792149 324781456216242
-572278160571080 -276307982207779
285165081453352 -168157733732261
-356001783284430 307078536591067
-568220948496357 -275851217159288
-567053321439697 -275719814102244
-573437336190688 -276438321922602
-573437405010220 -276438329658901
-864297928513350 336929921748688
-459213266604121 -342877258140133
1145700621625149 -89322412189923
-325548565348665 273386203083793
-550073857071173 324781347449517
-561069947962264 -275044577926321
-579428309123679 -277102680095975
-567061821508568 -275709304939499
1121069137502102 -99164245994818
-325551613954229 273388616828109
-1282741503165269 381000264046527
-537694606095056 -272377038833565
-1281422756791806 380760825859134
-571101141926739 -276165055020947
-571101410687425 -276165082385791
-571101153736274 -276165053409639
-534526421629438 -272026486286996
-534526301097206 -272026472523861
684221331609355 106535214890335
-329492668951308 273890992359263
-329492595671207 273890982990001
327095484602321 -160523016342557
-907107114599403 -383543477724077
-567061763885887 -275709366840594
1140430014779528 -91535537165782
-325551719743366 273388696297738
-573444653550697 -276429213806170
-573444570536302 -276429204452768
-550073830702065 324781294266912
-356001981646718 307078555605984
-329492593615842 273890924030052
680084939069697 108102876632008
320410666622563 -161759304973676
284513358902294 -168273861771256
284513430831225 -168273848955498
-329495642172159 273893475488868
-579427976805528 -277102883183327
-579428079571867 -277102894738492
1125583538849905 -97448933162397
1124887131718596 -97709448331317
130586861615549 -279310802589621
-470945167219109 -343914629992434
-568220876703080 -275851279196526
-864038025033215 336901704385631
-572278066797747 -276308089110964
-461253133844964 -342964750980099
-550073738575879 324781228126134
286492883064545 -167918507172992
327099089786877 -160519221364895
285165294621367 -168157547199846
-572285784519399 -276298636487818
-572285641260879 -276298620339660
-356001918377893 307078549557007
323429522669996 -161200666186754
327099189558815 -160519107723798
-1282754076309972 381613558367686
-459316955095908 -342770864957658
-325551716092219 273388694172024
-568220942337061 -275851217725352
-470945164247988 -343914627117757
-572285478202251 -276298774232060
130586853979792 -279310804257063
1122113146834691 -98764100327517
-923476528915624 -384900915732519
-864297924665570 336929902082119
-325548655323110 273386275414436
14 30 0
-655865739697650 312961434208470
514595274389080 206842769111197
13 30 0
-192858613444422 290819195220729
-191583086986369 290231235027053
831207858994457 140410667909412
-189408470225559 289276952690110
-189452109137729 289281411708415
-192899653563266 290823059263586
835096944078616 151491040411257
-192898639891741 290822964037985
-189405893502190 289276709570144
-189360566289678 289257435655777
12 30 0
173111462969061 249351217610064
1239050773030256 -56823346082347
1239032453527885 -56836179916026
-266561883013156 265751516690807
1239037638973208 -56821961397805
173136462862459 249362098003398
94967713573617 212831068064807
94932447082391 212836886621271
173112597620705 249365808273492
1239056636548101 -56809389759420
175129982381944 250531170542867
175150662631949 250528725881089
1239051970426942 -56822520897640
175130927551893 250531268209336
1238742225502204 -57860628471468
175317603008796 250627945276269
1238627171207287 -58200211465292
1238745095677821 -57858664483675
12 18 0
96040435011333 213218747553109
1239053476880814 -56810862846960
96012922765533 213223278366113
1104127858915525 91585983546169
1104117019600771 91589297363497
-266526918987174 265729393590130
1238691406249772 -57993183885296
-318977651287906 303741885722793
-266515018152300 265727823423086
96015032087549 213224258971808
-319043567479287 303790102522747
-319005560425944 303763346332052
-319028160974915 303765546814119
1238650867382064 -58184104097543
1098342931539167 74840511368356
1238653578598137 -58182260806138
-266562033761772 265751963996876
-266477415116911 265705698303846
94966318940792 212831800804807
94935764005898 212836842004956
15 30 0
999635310556766 -143116771244146
-404185887358620 311477361085981
-404188281315794 311477586339914
459627211044085 -236206988333503
746165736082886 167898394107284
560068327256350 -221330535171799
689309849507272 179770217848319
1046244736644015 -123912978187508
457708999711374 -239077876747027
534488628346978 -116397079968235
999747267441220 -142828437659010
560070310059006 -221331446577623
1082316647967726 80092931261503
1002481114862352 -135763090007428
999657422747227 -143058489564963
20 30 0
-1265433105191141 378358104958037
-838097730768789 334083549770138
-857848924084190 336231659506376
-1266280138935716 381453754814432
-1128627419756988 363475857464537
523441943068434 189629183710111
405449068661300 204249325127521
1121639911298214 -98949317990719
-857848678720576 336231611063320
523441988329481 189629177408065
-774383930657830 -371740560657452
523442010426252 189629167408565
-379835718397304 -334637813394611
-838097687463508 334083543802205
1118298152946763 -100193437965367
32 30 0
-2497840017213 -296187604356286
20 320 0
326366085942625 -160658667462019
-656380415928005 -361044711478833
691192576709079 97509078800121
-576477531794266 -276779864031934
-656382461847689 -361042434650346
-673561063923027 -362624389459492
-656381499821035 -361043705878289
326365454740965 -160658610261217
25 120 0
-669246128558707 -362800662240293
-669223308011317 -362787081130219
705700515226446 254186887155
-669253089045363 -362801257156620
-669222390725340 -362786998302738
809033152857041 -178763493815329
-669250950430592 -362801092767695
809029934380047 -178765370134293
809031148172383 -178765135717169
-669253465374262 -362801324855084
-660056827546174 -361963276148519
-97905732131905 243113699397306
809037575726052 -178761021001713
809038743889082 -178760795390929
-669249441215128 -362800927712814
-660057851411074 -361963382401464
-660066991155483 -361963341472210
798169946165057 -180848267667817
798174634648043 -180849959495125
798175603066945 -180849774810006
1271870218576462 -18296389097804
1271870234509805 -18296314236271
-660055980020164 -361963212902300
-97333630913850 243008438282057
-669216209142528 -362786440281968
-1144429747491711 369495714882637
798174516987301 -180849950171740
798175610148550 -180849741697210
704644870865983 882730780125
809032941621901 -178763658233523
809034140844800 -178763426627500
-669246491548664 -362800693768520
-660061579165252 -361963719846375
-660064456763669 -361963980231312
-660062704271096 -361963810491487
-669236788207555 -362793239957461
-1053845445569487 366447334806311
-669218176103178 -362786613372971
-660059757163620 -361962686629327
-74053156657314 277802323355373
704645891799916 885288760908
703815026390732 -4058799787466
798171193634786 -180848028496057
809023290831200 -178769171556691
809026508744595 -178767343837112
923128029015532 133312531316545
929635667128019 131878256300242
798173311760352 -180848862926490
798172165593784 -180849077875814
798172150548382 -180849115186377
809037896082953 -178761230466171
798177692686385 -180850531714565
25 320 0
704661206482521 920050661790
-92075168355803 242270118365271
1232256027110384 -20556396756732
-660045777271516 -361967116675579
-75842405430103 239902803130886
-74694264615955 278535584890698
-660081576665230 -361960743049012
-63042647858215 277293694266824
1270695552829973 -17840338020732
-75787369275403 239896029947899
-97919923291735 243116321145370
-541945199177238 324048395466422
-666992197250917 -362023405704707
-63041769204457 277293613818502
-15345680087282 -297377548475587
-69969385071316 239041643007242
-63043126246814 277293758882967
-75782048289922 239895245725212
-75782182649230 239895270186247
-75837616579316 239902101669265
-64980239179358 276968711099267
-927849704105951 -385286313982967
989343456645 -295557890618013
-74689082210780 278534928064927
-1282339471883302 380978686330292
-660076553948568 -361960293597524
27 120 0
-984418007810988 359779173535857
928122404268486 132240332418396
929508303710919 135612701553875
-980942714273596 348112043487434
-984473482669694 359813035914353
797753640374359 -181085255145666
797752770736406 -181085420832516
809691733600665 -178634904714283
-75801536137534 278807154132428
929383416649472 135598775627110
921823770600499 127326700886067
925918567492810 136374410521485
797509916726435 -180975365669836
797510651809604 -180975225590680
-647820544213441 -360853803617534
797506830372091 -180973350266288
925893428258424 136390791442301
925918716853089 136374378754955
797745686963233 -181082385136891
797746624876085 -181082206439782
919660455135276 122272235059069
797506788895359 -180973355907117
797752397806162 -181085315426614
922961152024011 128350639212023
922961023100740 128350666244511
809021509034484 -183153905792803
797753752078472 -181085326683083
797752957754696 -181085478020755
798926081471480 -180702451054912
809307077976958 -178865009740246
809307798703264 -178864870569650
924403774362352 121373645887103
924403426251606 121373722323393
2033592375213 -295444498424622
-986533489339315 348677851953597
797752542733519 -181085287947894
797753300904530 -181085143498097
-984420520175260 359780660115719
925918648375984 136374393214844
929497689909415 135611355486864
-16393400926193 -297497246578948
924726520041580 132964627255976
924013724588827 133121594269611
809670911361171 -178647539843089
809670285087646 -178647660882121
925921805703646 121040206581944
925921900277019 121040185762128
809307958981430 -178864835518657
809306938311080 -178865032607766
918828851157832 122450914557950
809297548328124 -178870965720748
809296579875314 -178871152720729
929131528462457 131990171693745
929131599950026 131990155823288
-980898694724985 348089817522472
809308298756344 -178864636154327
809307272384584 -178864834344556
920224573051098 122280963344354
809670801389204 -178647642232968
809670002615114 -178647796610849
704372977777026 112432097152
797753843562004 -181085308218391
797506563273465 -180973294231979
797505870391825 -180973426270667
809297156818201 -178871151532084
809296415480250 -178871294678010
809691009753323 -178635044393817
809690959964311 -178635054245144
925677350132787 120951079646374
925677208693699 120951110796015
919645533785117 122285427875432
-19878991014769 -296802366470079
702407951316832 -4370859211390
924013690646240 133121601742304
924013503377602 133121642970752
797753869019726 -181085298918264
800452129395209 -180413702728595
920516938492478 122082509084643
928129961399058 132241119803716
924657165670960 133008256572432
-986531078642839 348678739683236
797745680587956 -181082389857629
797746642516785 -181082206584845
925893194452366 136390841159416
929497538055698 135611388237697
809691053708823 -178635033966413
702407962678701 -4370827686172
-980898415218386 348089810406681
704374597139365 116133165766
924846262808159 121133902488223
809691969820022 -178634750879519
809691347781754 -178634871107998
929370508773662 135597483575056
920210081339235 122291518367802
925918514544241 136374431109588
809306974260062 -178865029659218
809307902932724 -178864850334658
797512391045690 -180976172977709
797512018770057 -180976243919709
-75526803386557 277381178464695
797506260887339 -180973190525117
797505688861716 -180973299532985
809307413634220 -178864806973388
809308158040900 -178864663230024
-65094540005499 276251426973320
924736624089395 132958411252732
921823957085655 127326646078085
922969677402802 128345306167266
920515918776886 122083137960863
797506583764879 -180973290565857
929497312235368 135611353849260
929497368060960 135611424288460
929497143156899 135611380257067
809688237369202 -178637052186975
809687454796590 -178637203441781
920516350298340 122082880754883
809691648632114 -178634680124515
809692309951620 -178634552303569
919664693891463 122268480317247
782529971407 -295756055482783
797753419000998 -181085123720536
797752433437651 -181085311494036
924874805092521 121140644832367
924019308030726 121322721275552
929530615573966 135615412491383
797506422885387 -180973159215213
797511976479406 -180976285565850
797512534270263 -180976179271528
797506488723155 -180973153016315
-648705967175704 -360335831886007
-984475940828805 359814483948275
797753509893630 -181085252893069
797752813933681 -181085385490125
797506008970897 -180973506677673
797746535259136 -181082231388168
797745801836735 -181082371124455
809296630712706 -178871145644597
809297483690065 -178870980941944
809040758412473 -183140869572826
809678696668680 -178642548015067
809679357811508 -178642420233337
797745745270679 -181082381817226
797746591571069 -181082220574707
918828983737594 122450723081447
797752849757027 -181085498566934
924846244134387 121133914019175
809669997630080 -178647805416973
809670768446411 -178647656442456
797752971783745 -181085355417255
797753352014666 -181085282974149
-980924347499576 348102964404954
-74680083096714 277276262568230
702387027041283 -4418540522045
797512719480975 -180976144045322
929370397831047 135597507294567
809670142875395 -178647684142903
793900366751276 -185929990214477
809306964610783 -178865027536593
809307932655685 -178864840609338
704352321776244 65255704521
-648703952175454 -360336995065884
797512648142169 -180976124183050
782505811132 -295756057569300
924013577485093 133121676829549
924013450308392 133121704828323
928811443073703 132087587727282
809690934548151 -178635059157437
925893464449896 136390783985271
809688549728268 -178636866795020
809687745957542 -178637022147137
797746583070900 -181082222198212
797745753780902 -181082380199802
928129952541349 132241123274016
809307874160582 -178864851904620
809307023127032 -178865016237251
920224518229759 122280987120396
809307357759106 -178864820367175
809308200779690 -178864657581677
702407033543883 -4372947498586
797506425923351 -180973157934475
924736285509972 132958610870157
797506843909822 -180973347462403
797752720995540 -181085430305115
929123219559897 131988005728405
929123306655301 131987986391810
929530246791863 135615384421092
918829137032734 122450689710422
918829038419264 122450711177417
812522620025129 -178088307477391
793582738312375 -185690320007126
924037101739136 121324588867634
809681564625487 -178640788676886
809682311805902 -178640644264586
924385513882598 121370752420262
929510150701879 135612944807972
702407065088289 -4372878082514
797509928327711 -180975357641726
797510622733199 -180975225314196
925917833546664 136374658366905
929498173478309 135611252311861
809296084618445 -178871400634308
925918006363824 136374615755050
928039880878519 132232301255603
-15168143884356 -297533004155862
-64814231091486 277486329947031
924736457617953 132958445845427
929384123261172 135598624091247
-13689910135367 -297197012690565
-15167806741207 -297532966715866
-15165167407499 -297532673616793
924736118044422 132958646791173
928039962244474 132232283107747
797519806403589 -180979474200271
-73458950313424 239553404649594
-15171122664700 -297533265595448
797746780013496 -181082176977462
-476716478790 -295721738113276
925917905364282 136374642958812
929497913346638 135611217853717
-15167974814365 -297532984420515
-15171066505862 -297533260029363
46455461549348 -195249001949467
797746769818418 -181082186617868
-16517166998209 -297507863818426
808272062227263 -178914188860103
925917914771679 136374640812415
925892484333744 136391098406115
929497882495949 135611314603255
924726337979846 132964667332913
-984422238795198 359781810461532
-986421883819978 348729716872423
702385342576234 -4422385915078
921824610577420 127326013688037
-984422339994683 359781819125993
928039801127900 132232372053844
-986532987457108 348677831347527
809691632193928 -178634924315622
809691163395082 -178635014925681
809681530363060 -178640792558150
809682359295386 -178640632345133
797512572603143 -180976138405218
797511837329338 -180976278521275
-984422142779455 359781778874841
809296962199207 -178871231188984
809296397868739 -178871340156273
925893032528095 136390981836310
809033124175192 -183146077197523
809681487476604 -178640807380883
926629018884197 126300244852369
929530559858527 135615317735513
440458409199170 200054522231854
923967212399423 133160204445016
923967311765139 133160182579445
809296804134447 -178871326737511
809296227906460 -178871438002045
797512746781408 -180976138950512
797752750974447 -181085399158139
797753578255967 -181085241541174
809691571178304 -178634714288760
-648697831311654 -360340533988731
-648698267707201 -360340574201182
919645329516130 122285614124913
-681131807464788 -363311208296206
809684954776877 -178638815204003
809685288478230 -178638750707278
7081039108835 -293747587568097
925677959593044 120951277557606
925677761426795 120951321200470
929370713282231 135597438836764
-984473593894711 359813044181707
925918624176205 136374398361339
809691805966861 -178634888572226
808275398630274 -178912374103412
-648706378206081 -360335597767737
809691520682371 -178634723637049
809692347245446 -178634563877573
928039764718734 132232380048089
921824753548800 127325996593368
925892651950606 136391206184057
798931997675376 -180704149685190
702387024486469 -4418551276293
-980926822634819 348104018831564
809691560353223 -178634670085997
-980924879561356 348103019944670
793898283858204 -185928581655926
929530837338018 135615349588352
809684782051040 -178638848587941
809685461168713 -178638717330261
-681133996393705 -363317186346975
-980903303264071 348092157376225
808287249510579 -178906140857651
809691785390981 -178634894480348
797505682365972 -180973349339371
797506413078020 -180973210091501
919462830571203 122454283211556
918684973761505 122623477044626
928750348115904 132074817200614
928750259387510 132074836886213
809296463078505 -178871285502458
809297109156149 -178871160750471
924662958824826 133004563363219
26 120 0
799652341125003 -180563725329246
807568444594857 -179044519932091
924305064716602 133057488065749
797006535200129 -181223153451090
-62221844182108 277205998149756
810368591188335 -178512725886549
710423292010 -294316683326087
-17423871523588 -297608478600759
801954126303781 17418805709927
920930790683530 122134244766241
799674798574650 -180568226600358
807537316811333 -179059468650935
845910878319 -294298636239121
799674495251297 -180568288770508
-13516625097504 -295927279114569
1083087510506168 90952289353106
-13513593314958 -295926936905003
-13510875865115 -295926700012119
924305102938532 133057430296182
305833117979326 211248658415372
924312669414818 133051829813873
711240957580 -294316593806008
-1284389614574617 381680333521069
796811470016271 -181114315421759
799652186716335 -180563748960038
924312752277809 133051811226899
796800256209071 -181107724628032
807567824078662 -179044796686916
-13513354361944 -295926981153363
796800173739345 -181107740331154
807537798687717 -179059286986218
807553531497881 -179051569807774
807552952969377 -179051681344227
-13515513569521 -295927153766982
924304630994337 133057532085178
924305082759058 133057432579260
807567371271033 -179044991757424
807562544925011 -179047390651093
807560921143572 -179047703710485
810379059563201 -178505955925743
1003976976897 -294277551495700
928460087913011 132139202223475
922447316095399 127194004786777
924312448697306 133052003996338
807537221636525 -179059486981090
-74913231205832 277315650764689
928451975452100 132137960694518
924304606493947 133057585811495
924304920027836 133057516752441
920931548780553 122133815074663
-61828030641640 275899419133011
799665789788740 -180566498198981
-101933445129863 243673212783928
1008717708021 -294276921879343
801952822265162 17414935103635
305831966492127 211169177917611
846207750077 -294298602531167
-13516226640686 -295927234078381
799674957077044 -180568288741549
807567223068469 -179045020326680
807566443925023 -179045170544927
704566825084455 649104632725
-13511942567583 -295926820425901
-63209952159965 276063044837631
801953401468344 17416647721935
-74912205518837 277315522178624
799653053307581 -180563852202785
-13512185543787 -295926849094864
928460410158638 132139130868147
2945429998097 -295342666861283
702540505802521 -4107186314119
2945769314714 -295342632907058
-71396601566423 239251977738537
3061098692351 -295326527473402
-96463380593510 242905328447951
807538577484290 -179059136845944
702540522741082 -4107152155085
2950749614989 -295341936651830
799661708765930 -180566093274406
807559672813168 -179049073334189
-77416190150156 240134255345122
3061183430429 -295326517987917
807559442118370 -179049153564765
-63878065783927 277775281180695
799662343581540 -180565965608692
801954126758999 17418789928554
928460379245272 132139137747968
799652618871385 -180563935082168
796803790041856 -181109872390691
799663917900872 -180565698577529
799663183115664 -180565838946730
807537082117411 -179059513678916
-985632255152178 361958582893103
807554158804504 -179051455300288
799652010869714 -180563831221093
928454550895739 132138405148170
796805482586273 -181110831057036
807552667563409 -179051770883406
928450148947980 132137484634262
799652503857265 -180563691984835
-73906484582625 277922890606688
924305044017650 133057489396069
807562832792831 -179047335149817
924305038460309 133057494571239
799652116066206 -180563811097521
797012360847708 -181226253387111
1007297105780 -294277084150167
807557195030250 -179049588360400
807558162402697 -179049401856807
28 25 0
425109369083392 179838431185208
929452999563558 131918783073414
926279594476285 127653252600140
-598303587900599 307212031197404
427925048960045 179286003127752
1160300755456250 -96082479418603
408169621369055 152072396190564
454637250767697 215265946689927
425432695652049 179867005372000
-605077679941569 307196211684287
404579375654934 153562474581915
1020245924889894 -137779576424083
404404618011422 152966646656292
930090528683309 135447534776415
920877287059266 122004061792922
404408982003499 152984704097875
921966894174539 128576758798657
424422680224592 174011744028578
407006694679523 152402622996912
-458984432394960 315514279736544
-992277133239286 361561511241052
403801901098532 153152811949038
1023569825626918 -136941086797466
801956395310043 17260439761081
403802149315700 153153406561041
924981790755307 121246859060888
440774477385589 200034696771221
923055345333923 128348803812071
28 120 0
-679318868183027 -363709106565542
925296916920089 136469898528619
926279739901164 127653221961020
924447382247580 134450681976999
924445316877874 134452107554528
929354359583142 133384561365207
809341781784100 -178702527662779
809341500106053 -178702582083458
794700359723545 -185778004728889
929357097521766 133385158329906
929356520785476 133385284198091
930197520224072 135471131500002
-985744255976862 359879827582066
794700971235504 -185778503078733
929521346874880 135346831541866
930185098647074 135468578209540
930185429833248 135468507338999
930200944082322 135472210846544
930201360818544 135472121670428
927377698002788 127417961263074
926267522316450 127652196887424
926267398662219 127652222940491
-979109774392641 349296385714070
924115770786432 121436868682788
930089994612428 135447631309536
930090626846380 135447495998389
925711899495368 136159580730249
918080312037829 122626157787016
925296907358775 136469865723898
929520034928142 135346756019504
930090607061534 135447535997089
930090181161157 135447627148578
798495214573187 -180784785529172
917984878950225 122768367470661
925220460573290 136534100845662
925219918013708 136534216106499
-984755106651926 359804130052024
-984755285765337 359804143334105
798495245793215 -180784884271280
801954689462511 17255419539792
-985818851743893 359912925169023
924961686177292 132938733551121
924145884686799 133088690501988
794630935710558 -185736821922173
929357153104969 133385145839537
929356463531543 133385296333544
-990654163970914 360272166161670
705873972362494 729564689444
794706682776134 -185781871213780
925711942496002 136159569143062
920878129705156 122003640172654
925303508357153 136464430501568
925220356576854 136534126997001
925220009325964 136534200766645
925220843299425 136533746825956
925220389778516 136533843171711
809342290288396 -178702190771430
929356528189714 133385281998525
929357087461355 133385159941863
925303589444354 136464413347959
798504813154505 -180788135863995
808706851102530 -178827751164011
798500140176378 -180786553591291
809342207813399 -178702182298923
809342406759274 -178702143862160
929444185665221 135336698559961
924961655899481 132938740323114
924621805982390 121326076641688
-649866428146533 -361044446414835
808706677036456 -178827825701370
-650832643220930 -360531473246461
929444203505349 135336693898471
798128018140603 -181013886454806
930198935450212 135471508681393
407603174440198 152821129183684
798511577138048 -180790382862478
930201335843814 135472127013481
930200969044754 135472205503695
930081322296122 135445432435271
930080360341518 135445638315517
-649867869252849 -361043645416344
-650832429608609 -360531586947088
702071533782750 -5022569912221
705893562111200 774423400394
924961638055042 132938744137321
924954662686218 132942657633055
-989340414905302 350435395562641
-985744191040354 359879797003377
797864749196367 -180907697553968
797864609723433 -180907724143059
928280217924138 132179084025536
928280476828089 132179026628522
925230728165618 136524935782461
704310589719175 -47272939263
809319651820481 -178715502225899
809319500501592 -178715531458993
404579257033035 153562502274840
924493747537569 133011939343335
924494029816056 133011877145131
794696341020333 -185775598692903
794706080723055 -185781408704927
930021591558786 135432931693500
925220400928540 136534073848744
925220101968912 136534137359462
-991776371753599 361901209603838
920877297772915 122004086598631
794701104284007 -185778470225071
925296872833112 136469858763934
-989342823570734 350433330596602
930090175604129 135447610342666
798120410092609 -181010983027910
924485195954517 133017807233404
924485369922947 133017768903875
794700503559566 -185777978506651
-16060375383937 -297632000667671
-16059431444415 -297631895879538
798128184527555 -181013878485621
-649874153381379 -361040274269775
924749782641759 134211823497197
924750355079163 134211699273292
925238202077193 136519116456664
925237498913132 136519265848974
930021326270013 135432920699163
930200390277742 135472054998451
930200676049796 135471993846919
813140280891606 -177970965119824
-985038880835829 361000663841140
924445950382138 134451962652519
-16060259094765 -297631987758281
-16059547573173 -297631908771209
794336144856518 -185549566866972
797860503094894 -180905849239353
797860238724369 -180905899639451
-979158781284305 349333337929172
-979159426458624 349333407577610
-985744229978108 359879825668994
705855205016144 686561519348
705869775926205 719932497060
928926929027680 133302455387017
928926269343316 133302599464154
801956387047957 17260455070687
930080430533474 135445622143736
930081246688376 135445447467955
-649864064269905 -361045725290302
929354162430995 133384762941821
929354732061107 133384638618049
794708227114948 -185782545749362
923460574074514 128258763504110
924445169797744 134452204015150
-985821274339137 359914339797687
-991695518379691 360317310038855
794708367541594 -185782599282563
794339846515703 -185552213090805
918084925831646 122619396792221
924139060155930 133094044196713
794340173122152 -185552161557435
924954442165834 132942820610737
924954490393238 132942741071345
798120634040567 -181011069031845
924445231032612 134452190695301
924494001404140 133011880333609
925345210885570 136430451328159
797866747884397 -180908638225843
797866900272436 -180908609174506
924493864151033 133011985238441
923312012400084 133272099923916
930022923808577 135433207921850
-619763775252331 331648968119262
-679318836949651 -363709103762468
798504886207001 -180788121910277
-990654258729418 360272140934983
-979109913551480 349296433346460
928268929083618 132177623874777
809319962878885 -178715348735864
809319663803128 -178715406513954
924116528834132 121436965788705
705855220531515 686605199197
929354743441604 133384636609723
929354153214080 133384765428854
930185546586552 135468480247256
925345651670443 136430288527566
808706807507052 -178827759580304
-649867888451050 -361043644679633
705873950170987 729511462782
808706675409895 -178827784942126
925220454102710 136533827387199
798502556093923 -180787377015643
929520333732710 135346689955745
924493829477354 133012001635854
808926169932461 -178942810701687
924493758610368 133011949352331
929444060145281 135336716680042
794696119072055 -185775714396077
797866700759106 -180908640900090
797866926930404 -180908597782671
702054699852163 -5060917347132
798495135295012 -180784800652539
925296746512084 136469885162117
924444357478404 134453299090155
-679315646510659 -363702129652290
798511542605164 -180790389451468
924749656629981 134211829428812
929444171163349 135336692458367
930021419189691 135432967773257
928847036498354 132049385241079
924954274155682 132942858999243
794336233253131 -185549542374386
922634499575094 128419211070036
930198801568008 135471537319191
798120381371638 -181010988506043
930022917880827 135433209130586
929520424129347 135346752632036
808714758534863 -178823362060515
801956395084807 17260463267344
924485163540168 133017810465486
924485419174904 133017754142853
928280211243418 132179081410081
928280460215942 132179026214784
-649864440648195 -361045460196162
794336407773124 -185549782549455
809319491539500 -178715533190470
809319660778807 -178715500495355
794489173498707 -185648963655702
-985821247080267 359914318079590
925296981008335 136469835323883
930175943874307 135466281058871
930175256717984 135466428104845
924493971837570 133011886491404
924493820379442 133011919864207
809335121017069 -178706457092779
809334767533283 -178706525384785
705892904279207 772930859281
929521293934515 135346840867740
924493766154367 133011933924010
924494016908847 133011878671912
925711353863426 136159968599808
797860685778145 -180905904163478
797860346883173 -180905968771041
924749621560065 134211843444842
702055257442610 -5059645827394
924981589669104 121246903257847
808706782036492 -178827764414508
930175325225752 135466419342640
930175902163558 135466295882552
809334932480259 -178706452428601
809335164440991 -178706407614459
796618448611076 -181297015214815
930022775669658 135433196991702
929356961816967 133385166600124
929356559223504 133385254463008
-979161660541862 349335452531706
-1700953827227 -296099660725402
930080619696828 135445582807588
930081062825333 135445487967972
-985817942804253 359912857773174
924749592040554 134211864858725
930200786665266 135472204615417
930201338072486 135472086621453
-979162327140241 349335958723660
928927039577628 133302429083416
809319738542829 -178715392212385
809319887479741 -178715363439440
930200910657608 135472178083757
930201214048129 135472113162136
794336557708086 -185549758238410
925221681401216 136532716667760
808714717040946 -178823413253648
929357114644534 133385133064783
929356405493267 133385287831519
925345442572690 136430332810491
924445294269982 134452104777933
809335090684788 -178706425498675
809334987832062 -178706445369523
705892921334193 772978434188
920878069212424 122003647811868
794696367858810 -185775669040601
705882844407256 749868469456
797874325041618 -180911903391502
797874628806138 -180911845482666
-990654347149234 360272110380257
808937844828643 -178936162274803
809331840627396 -178708367253344
809331575023652 -178708418567092
928926977238260 133302438418390
928268943037557 132177611992464
930175245463555 135466430522477
930175955176300 135466278649609
924961702860618 132938729865215
794708025706084 -185782675618623
808699748858562 -178831643664279
809342151256416 -178702350664156
809341665618749 -178702444490260
809342541711488 -178702110725813
809342108559332 -178702194411728
924485487706329 133017743076778
809338556095617 -178704500650789
797139913492863 -181042991973957
797139598851248 -181043051908393
797874066034017 -180911872647751
797874627276101 -180911765654070
925221423755685 136532772306648
924493662284693 133011980316954
924493688166908 133011964874225
924494035233378 133011888400438
925710828800349 136160080742870
703575125598618 -4529416916332
798120226563108 -181011010098997
924485456292148 133017749873627
924485109584518 133017826261857
930022903301163 135433169712593
808938081336602 -178936110101261
928280010947810 132179078865412
808706865949818 -178827748132386
924116815214494 121437012700060
928280150631492 132179098942493
798497728259552 -180785743916514
798120173679052 -181011021628101
705892526507267 772095795179
928268658500360 132177614947740
794696564149991 -185775553894405
798127682815753 -181013802152237
924485568159305 133017672917730
924485223032005 133017748957864
703575160458089 -4529349129841
928280157339190 132179097455420
928280171646665 132179091944466
798127962180707 -181013897119882
809334743152350 -178706492640925
809335335172289 -178706378264394
924491938006597 133013328770645
797862547696962 -180907002921437
797863197256630 -180906879088821
703575653815543 -4528394757698
703576043542909 -4527503259017
703575656950678 -4528389037305
703575728323064 -4528244175724
797866720724084 -180908670793498
797867016382998 -180908614428939
-679041036132280 -363122624166889
404578860777718 153561378225234
404579023216192 153561340302834
925237985506011 136519168186014
925237697451924 136519229385194
798511606176809 -180790369558957
704283284671647 345527408436
798502596066655 -180787371976478
809342204620253 -178702176002188
925345466023040 136430397091919
929520837171059 135346830843647
-991657402167275 360344997247038
925344370333416 136431187667063
925345446341913 136430401274420
801955421499293 17257593781229
929520274806600 135346702248878
-984759687200034 359806840519996
809341465098865 -178702591128925
809341805209311 -178702525419008
808706708701844 -178827778572469
930197491070276 135471136779162
925344355286601 136431188812060
925220507734543 136534051513705
925219994021230 136534160646504
801956085530240 17158164928878
925344319528998 136431198474837
920498926960686 122228408689304
809341848209810 -178702409211950
809341968797594 -178702385914165
809341688578608 -178702545666899
809341593368238 -178702564061705
-989368730869684 350402494486693
808714732372554 -178823360134146
794489063239895 -185648965392769
925220537163119 136534088796674
925219828161890 136534239416211
926936511776665 127511177146137
809334911078922 -178706456506085
809335186119950 -178706403368955
-979159510221855 349333393345512
798495089172133 -180784809623004
-18300749017080 -296624401925177
703575370988186 -4528804258747
-991655898652123 360346130772649
809331606657843 -178708410656456
925221886089256 136532575333162
705874001333665 729646124398
808925844360255 -178942994693802
-990710099939043 360247013997824
925230960765416 136524884261426
794339976229534 -185552044474105
798502581308315 -180787372205077
923268223019125 134707828196171
930022840655142 135433225659508
-679318063635384 -363707334154005
703575000578762 -4529658395405
929520487197036 135346739217160
808706833428505 -178827754455409
928269078378174 132177633624009
925220114494642 136534005740952
925220792380719 136533861731291
797864914712298 -180907696880625
797864544457658 -180907767465874
918090641130539 122611114241230
808714622741592 -178823412678028
797867048789355 -180908608343068
797866688640282 -180908677002062
925230791226382 136524920244176
797860448054760 -180905947338378
797860577600870 -180905922641468
-989341141182782 350435465828758
930526326012004 133129750430851
-989368596953926 350402547214058
808926618090588 -178942573615473
28 320 0
-985822025590964 359914339963906
811069137203334 -178528802144825
-990653985027432 360272154229673
-12654635790893 -297320430574414
-1701623853866 -295858516410271
-985821331129849 359914324075721
-979110399667589 349296453165565
-985822164556556 359914419221072
-12418631032616 -297055721760708
-1631919848858 -296090905883499
-1633432546207 -296091074837124
925231965096465 136524044022395
-985817953430059 359912824446092
-1698357756862 -295858101989022
-1637224343625 -296091576157351
-1638385809883 -296091705881624
-1598019871835 -296086603725224
-1599572801837 -296086777174579
-990710014773796 360247007667957
-990654128157696 360272164804241
-990653975806460 360272151410674
-649863855867705 -361045658628926
-990713413860878 360245371717886
-991776889633501 361900625277190
-991777134032527 361900643727485
-991775765218008 361901163812232
-989342403893185 350433285237188
-10241281413956 -297044363156694
-9147062561942 -296930081182640
-985738971874957 359877132547919
-985744458923778 359879816883576
-985744855237859 359879846250801
-18307192791438 -296624919739853
-9417285872785 -296958613757395
-990709903980821 360247026809010
-985738819193486 359877048778217
-9149144004555 -296930296485760
924445403822548 134452081046933
-990656407020220 360271036202531
925222850943430 136531792480509
-985738704043004 359877047822824
-650832376089049 -360531393448184
-650815258533877 -360540516701267
-985821376182276 359914348310579
-985821401961380 359914340550934
-985818710199288 359912914700349
-985818187278382 359912875909482
-679043452555275 -363127103712086
-985854157155668 361452601692204
-650815106439066 -360540598441686
-979110361251996 349296481642164
-10241391429704 -297044371690163
-985738780245140 359877058904965
-985818121000696 359912870960823
-992277341241024 361561527337192
-679039822833366 -363119695582597
-679317692603336 -363706442004891
-650828075154819 -360533756211175
-9416103549116 -296958482106211
-985821993482532 359914406142078
-12409365751865 -297054828402118
-679319000160268 -363709113432299
-679039759061353 -363119689788149
-650831855599484 -360531655013426
-985818699381626 359912881912368
-985854125177369 361452593779550
-990653886137398 360272144803084
-3013307620024 -294739122441189
925232000189876 136524036562579
-985744271226551 359879802944238
-985745042819246 359879860119943
-3013191139311 -294739112635552
-12648651484588 -297077916613004
-979162147961205 349335505152437
-1702889560118 -296099876922515
-649864314188089 -361045448863421
-679040107068115 -363120009900824
-979162829905681 349336013001747
703556025266478 -4572924607547
-9183969614938 -296933989627059
-985855442433145 361453293163380
-985854941562260 361453255197154
-12724011158412 -297327098049778
-985744329783179 359879833063510
-990654056291679 360272157357690
-985818738803587 359912916790136
-985818158507348 359912873743102
-679042909782583 -363126018357112
-1926033092129 -295886860820087
-990709999484143 360247032608618
-679042862191574 -363126011073141
-650829772316758 -360532813737318
-649873979039975 -361040247460005
-985855365815342 361453279112851
-985854980588261 361453249912498
-12419027626815 -297055765964828
-650832570558781 -360531419330714
-18423006795721 -296634189653666
-985038920773393 361000666938497
-679318847574240 -363708888852160
-985038118099898 361000192135311
-18418945770371 -296633866088923
-985853738985131 361452573428678
-985853952085442 361452589580965
-12631188153302 -297076240179043
-989368191204226 350402475959622
-989368126277681 350402429195038
-990709796148341 360246991515720
-650814752142503 -360540565698268
-985822055982509 359914411111305
-650823270678062 -360536314792380
703575087744633 -4529352170517
703555944119311 -4573076885400
-1700131829300 -296099534929340
-1699178005353 -296099428399066
-1693729534169 -296098715727152
-985855084022675 361453265204476
-985855296359641 361453281299707
-989368185259509 350402434569990
-650832543646091 -360531464101200
-985822014145059 359914374982226
-991776200071210 361901196642271
-991775936907686 361901176774219
703574672562905 -4530292881892
-650821583312934 -360537170826710
-979160940614875 349334481483962
-990713367927321 360245368330687
-679040778491197 -363121479049564
-1699800946729 -296099511151885
-989340507987927 350435397387761
-74537449630737 278866792969009
29 320 0
-990012733399773 362325831277737
-13142851873580 -297136217028071
926918630326700 135734119776471
-990012517525081 362325885750648
-990037557022639 362323006038054
926920169627880 135733569623905
926918764357464 135734080418805
-13345513298775 -297155371300743
703372156878324 -4927175291614
-13133986654381 -297135375931694
26 320 0
-77014416055082 277540033099179
-58977939028087 275607580664943
-542344233909592 324116837778487
-75510218987103 278622225582581
-75510729537533 278622279851218
1080243386568380 91733052648855
-62222554267753 277206074028988
50516411010383 -194611923894791
1080200090136400 91611504889836
-62221230555544 277205946115283
-74073521033419 277943079776081
-100427068921904 242887558123776
305851481992421 211187972433799
-77403553586662 240132653996914
1080202528621106 91618348899752
-71394329707536 239251643644867
1080242897965020 91731683845492
305843483001732 211180264703981
1271953738423918 -18598085977374
-423444599659 -295847384276173
-96476153721611 242907558293130
-61143262886654 277090730243749
-58978328274401 275607622521706
-73943093622549 278849531291750
1229784978058814 -29157729395230
1232001317001867 -22028881632367
305424447854681 210855259643946
-96439264317175 242900963409919
288349863230520 -167589031416099
2944755436998 -295342747529144
-1284287746144296 381303212732318
305355942823026 211240986459495
22 70 0
-578353919879292 -276982001634037
331222213950366 -159753600508923
-328361498192814 273748453964869
-578353962212540 -276982006252762
328924380073016 -160179275622313
-536355427776754 -272223432345048
325633770739101 -160791536348018
325634029731539 -160791488234141
-578347857236195 -276989900678414
1145700382894685 -89322513935428
-925758132926771 343574968889588
305907979868305 211210047136993
-534535805995183 -272015330392197
-534535338982241 -272015276961106
-356001640247662 307078522855894
305356998662868 210679640358485
328924880951560 -160179088088275
-578354212819373 -276981919072491
322201087000121 -161428085749954
285863954498884 -168032838562792
328920926210962 -160182919756261
-923476122642714 -384902106644071
22 320 0
331222697916327 -159753510076441
331226520186008 -159749578277394
-577614663579430 -276907635008009
-536346877644378 -272234276653816
-536355333257538 -272223944523298
-536355683393049 -272223461569579
-187289398290053 -316040176329234
-577614589130055 -276907402576508
-536347221548650 -272233785579491
285866361275178 -168030591859225
285866465062276 -168030573340076
-534535452175482 -272015288599437
-534535694797640 -272015316357905
-577614660706654 -276907596274989
-577614483674726 -276907576408807
331222898501947 -159753494144984
331226462245735 -159749487437873
331225860137760 -159749710820802
19 25 0
1123441757611498 -98267162807146
1069020944950464 98397649863262
23 70 0
-1281314041921135 381311946626397
704400752923086 674791389815
-1938775680287 -296016773626159
-584704533624687 -277695377652655
800881508771213 8437730560696
1232037700727462 -21836025526241
-584704491487081 -277695404787420
321683563164122 -161523851461085
321683349518853 -161523890986147
-907435422137651 -383534842490268
-923021294822210 -384859744424253
-923020919573833 -384860831610494
-532510092557210 -271783475449971
704007769195767 -222307800537
-533932568487578 -271958160110314
-533932842268300 -271958191377592
-535974219539522 -272191227212676
-535974038585877 -272191206564682
-907423403592356 -383568337365095
26 70 0
288803189991785 -167507714160254
-90455923830475 242035141550242
-73933881735752 277926196787642
-65972561290646 238430527008800
-101921429349821 243670859480342
288803193833680 -167507713476265
1270319092177650 -19528762331518
1232224468953238 -20760874517966
-65550755321443 238390463720574
-61142909977345 277090692515810
801730706410416 13939808000077
50535479680933 -194607235159204
796071161134825 -2930318142273
-65960313715494 238429355937502
-79224044773373 277776611280384
288803091766601 -167507819757394
288803249269488 -167507791577099
-65526231460948 238388148716258
288803203254742 -167507711610042
288803369212898 -167507681917098
23 320 0
-923277460016165 -384935158465256
-923002051466895 -384914112724368
-923002107740757 -384914117272113
-923021390578596 -384859753192756
-532500177303668 -271795023564659
-584699678812778 -277701475633592
704400796461984 674913505084
-463354577286501 -343259950940190
-923295070691640 -384885664700249
-923295011874269 -384885659364544
-532509756073935 -271783436922492
-532500546751658 -271795067631656
27 320 0
305398055324744 211257172703907
922918128335542 128377533184427
796282283398954 -181365433041234
305406289043769 211265090421413
928026850079618 132231223941737
928033422153236 132231764213447
924020037039849 133116349733634
924019954664167 133116367870628
-63552345866827 277348136779342
1080380457385728 91686540281109
7075260340051 -293748450110138
7073407623429 -293748661150099
924736685337818 132958395998226
-69935253329817 238408961000082
928811534380825 132087567475067
305406287413849 211265089667143
2164481328303 -295426538126605
-70647966775878 239141991797123
-75909860249603 279060146586237
-72120094565481 239358198912366
921824132758388 127326115324648
305736575110855 211205742693699
796282143233964 -181365307996162
-81680772019399 279277423746430
-13868287190350 -297213605908724
810747541005627 -178590966836597
924016879175827 133118961840271
924016742299563 133118991975756
-74186072022487 278481543833302
928740943775587 132072935659526
25 70 0
1231738619393201 -23241934353864
1080224035374458 91753497522107
801815392595527 15154682932626
1232375970098044 -19661283927669
-660040688105439 -361966775698878
-542356794442946 324087703058250
1080223887697716 91753082100636
-660038126216098 -361966424059350
288563037520431 -167550916565914
-660039551944225 -361966673734216
-75789569022133 239896312819703
-15957743248955 -297687511746811
-1283064218977564 381546213347292
-1283806335701778 381770864305819
-63044042299159 277293843194611
-75788288687579 239896157498579
1230582766797409 -27127313370910
1270553354205849 -18528516432728
-927850688754697 -385283891064930
20 70 0
-673548800536469 -362623254612040
-673541754891803 -362616931128889
-673542729872637 -362616700799903
-576484007162269 -276771693447943
-862699074070152 336756438167028
1124741925410476 -97767787346660
21 320 0
987605966448932 114138247292150
-472030684843794 -344026319402726
-535518232321634 -272139191035527
-472031613474054 -344026360917015
327967892085169 -160357495937605
-191669801019027 -316496012740254
-863802039041097 336877895752569
683396601929614 106841621598812
283217999641606 -168503618428958
-922596082333353 -384821425544068
143735821256076 -277727561034027
1122526490551879 -98607761107328
24 25 0
28095213242094 -198016504927556
28094813443560 -198016566421988
23 120 0
-923273409381986 -384946805595956
1271006932918829 -21969270900611
-923299669178598 -384872667947417
-560903546417662 -275025748771612
-906719275722110 -383539637750603
-906719106309140 -383539623670876
-923272911067677 -384948000252774
355088285333593 -139260059622431
-1146382095308863 368923099223000
-923299561146833 -384873009273873
-923299488158546 -384873002780075
912633759335441 -162643395842267
-906755031440555 -383440017425230
-907955277417853 -383550994525424
1024411837940564 110631746437589
1024411829977227 110631748271258
-906717578777641 -383543888161612
-906754860126125 -383440002583892
-923272993783435 -384947797197445
1271956036784279 -17879060847701
21 70 0
683396425026853 106841626762077
-194829833810405 -316824592865971
-325892533268756 273430319032671
284235676634316 -168321330821472
-922575840342555 -384878554578911
24 70 0
-600501545769179 307489684278246
-600502655390996 307489850750248
-95118575116293 242711109432549
-95082063286505 242704562421837
-72773394303437 239453334493129
704291443193418 538201284586
-600502040361708 307489522061643
-542209324298161 324079032302178
-600502127105455 307488955933108
20 25 0
327991241437471 219631457666075
326369753736054 -160654766774727
17 25 0
288943458258295 -259571233110039
29 120 0
718012632263296 173754860207347
718012573378403 173754874372752
-988747628228456 350371311480194
718012791524035 173754842922381
718012774141040 173754838603854
-990150206089969 362308260111429
1203335600030632 42184103578226
27 70 0
702007435321466 -4816930252928
-63551747893812 277348080888463
-77499917665456 278833634775185
-61914171335372 277566345645989
-61911168160971 277566024228248
-61912800887126 277566227882666
305398076864256 211257189349993
24 320 0
1230406106801746 -27605891963958
-1282901524302297 381153275303200
-1282901509271550 381153269640121
-538796038200799 -272502887327288
-1283011704828414 381560761857442
-1283011679654702 381560768512940
10179506043070 -200770763053653
-1282901583466938 381153569302352
-1282901613710700 381153580709134
-600503121425208 307488512949786
18 70 0
-329820046721394 273935020529922
21 25 0
-578832597684372 -277044039665821
-578832601636519 -277044041792645
-535526500683064 -272129160661939
-864561721596652 336958521969590
30 320 0
718243836923662 173715611919177
426486318380228 179518391483969
718243867574988 173715606573909
30 120 0
718243711553596 173715633212227
-990518026385376 360230458933768
24 120 0
-95121456104940 242711526529299
10174525651812 -200771525857422
-1282865839833774 381021291433820
-1282865819838926 381021286069475
-1278449274257977 380769983368572
-1278378078146112 381222032646210
-1278378034290472 381222040587567
-16643951905721 -297696845791902
2249426285662 -295592149313055
-16646530453484 -297697062759418
34 120 0
256139994394103 208520504179764
256140000196995 208520500575219
28 70 0
-990859182470738 361831322923117
-985744378447882 359879809765714
-985744929622292 359879850608227
923913620767799 133139705284578
923913718150576 133139683847069
-985738238048599 359877004713712
928920498936616 132065865099188
-12409147092104 -297054804118837
-1701266348057 -296099674818938
16 25 0
-860257112912160 336493164759682
14 25 0
631300002952524 -210101075056115
631297014346408 -210101559797688
19 70 0
690220604776644 97909888830963
22 120 0
-578347818762742 -276989666609272
-864038073437616 336901728874140
-577619326582571 -276901766179366
-559487611829085 -274852549256320
32 120 0
-668013381676722 334924834834258
29 70 0
703383776724984 -4900641470355
-13336902551780 -297154561462231
703363543059296 -4946866746075
26 360 0
-96475156120646 242907452370168
704278355663302 -142066864960
-96475056690847 242907439021042
704253060428281 -199834557158
28 360 0
703559887517969 -4564020320818
703574545567396 -4530538880149
703555725734256 -4573526796031
703574512752168 -4530601998101
-10249296286182 -297045188789762
33 120 0
235312339373833 -176839021866046
8 70 0
-600522351446928 307469373342965
-599304336382745 307328507505808
407114366013323 152969642798066
405104691056213 153439989785491
-612578817007546 330986718390367
-617065959134236 329785236035979
27 26 0
928121505499372 120555106749538
-1281642511079942 380739157064501
-604568203333838 307150901029473
918257960296254 122709229799971
1272300770665381 -15815605910030
407932147632205 152776372257715
-1282207023057478 381760509043503
1024959028343833 -129738745211125
1272565786506014 -10401897743803
1272565786437073 -10401895858858
427992349943512 179185533015878
404056569905066 153034866335105
1269515218707170 -25802883825345
707474761485754 6799110791605
918362966017989 122564835284106
918363110183645 122564803926748
425250099085845 179806391411503
927467574695438 127399065855111
918251879093776 122717800178900
1024963240430662 -129725581524209
1272526873364819 -15028423811460
-594136896518040 305923782256369
1024963040803583 -129725566994824
427974653098877 179172054755447
925296638906697 134093076743037
1269412384186080 -25736829258690
1269412388938315 -25736818646687
921907460328054 128567803207504
425249909973800 179806105546291
918252192090522 122717360690686
-327772476724906 273663072111492
-327772481713126 273663072749838
927512727431046 127411403833364
-620120999695890 331357070077668
916528748241025 122963039484349
1269512509848520 -25511437971878
1269513000157996 -25509722808027
404056378060821 153034911547706
404056531013906 153034875809834
926149257125752 120859912338961
926351990983039 120945468676917
707207317561463 6186159882578
918258129736553 122709010407785
1082630541291515 91184465341235
809037639641410 -178761280100071
1266651216743599 -30946050197166
809037269316848 -178761351517919
809037612106513 -178761285314081
404270662661198 153601037572557
918251738513168 122717842262910
404057141276683 153036558207423
809030629291719 -178765273448958
1270306075381399 -24558062983885
-620283379196026 331694779635363
918374590266594 122549436877583
926149476353090 120860013210583
928381703308202 133421445632892
1269512503632305 -25511465843409
926133411650644 120853416515322
921907179958441 128567998951369
926340497132835 120940592442346
928911159066896 133481254840554
809030267646962 -178765337406103
1272585829960486 -11263651308224
1272585829923652 -11263647366392
1272301240609592 -15813970762845
404056326905504 153034873327182
918372059234377 122552790546712
918368212126588 122557792632393
918368357070176 122557761105097
918374561450017 122549443733065
1269512493969994 -25511480161766
1269512508572730 -25511447026526
407933866828404 152777697983398
407933968439689 152777674130665
918363079797816 122564667393830
-1282314094349218 380884838132662
-609202615988891 329768775605783
921902464896480 128572454701123
-1281922727793772 381774759100022
1024893145641532 -129947841469065
927967946439579 120458590551379
404270643950418 153601041441611
918252167961383 122717369517900
926351377039248 120945289730970
927952754590083 120449143675999
924890728814580 134355383397668
916534865372411 122949328556722
1267170244236844 -30078963282208
1269515214260806 -25802901491121
404056893339682 153035857980904
926129504599448 120851790117904
404282947103854 153631660671480
427991899080214 179185202481422
926351956111720 120945543733476
425272899284407 179880326373389
1082631250672266 91186459717520
427974616180570 179172139030166
926133443293011 120853409534302
407345367140563 152323080255351
798177323510337 -180850602108301
798176938312686 -180850675568115
425249915868715 179805747439086
1269513000401087 -25509736775096
1272526874092289 -15028417158951
407287446457169 152279769095049
-594873117018825 306837794678105
407933819736843 152777709024461
-594873052383036 306837644090036
926340784079146 120940713139516
-604969028254209 307983178359056
407900435236956 152751335537916
927502455797554 127408546691654
927502385329347 127408561559700
918363230278252 122564641323471
581115878398770 -104270770704786
407900584605448 152751298785212
407900447191963 152751331048018
443133384669698 206307588277546
927474949552306 127401097840220
918374413925440 122549666919577
-56981814607696 276797688109538
-594852701245928 306812528358674
427974796096037 179172265195539
-1281642480935114 380739060455526
798172572822295 -180849000218422
926140084600095 120856143957466
916535020027986 122948968483862
407346035050270 152323577940535
407932997425439 152777070303531
918374232968501 122549706272134
918374236696946 122549844230869
425272779152199 179879951769710
13 26 0
-465631327236237 -343888330038008
650870983236283 176927090597433
-896899268060458 340459678536489
655128848674167 185429775947818
387210560406715 222382858453181
654469566738484 184109411623112
654468199731079 184109630079468
1143276653974624 58108117328712
1143277240540298 58107873692560
-1068390111370952 357220440951498
970989129340495 126005873217221
650867920107637 176920248446004
-904051174969073 355590437315212
970980886131095 126007985692629
-896296648760763 339197812945056
618232129406773 -215432076056619
-904028578305823 355552343394496
-904032717659642 355552675021313
-466366841074702 -343124912443456
654098395736427 183370075036453
1143279414838884 58114089547663
1143278699567738 58114386629779
1082709895617748 -121411432150842
1082710114870715 -121410395305675
1082709406891640 -121410599807632
-465633711901866 -343889302446322
-465630364655985 -343888982577097
-466366939774152 -343124072545059
-896316363776282 339233631328576
-904017526862922 355526722281284
392754738641880 -245580238290471
-903109364707404 353599103598381
18 26 0
-882170548818313 -381264377705294
-340701532402498 275330277128502
-617322958910123 330486648245087
371063126764634 226465891418779
371063034776307 226465903482545
-401159724990456 283596102318246
857568973631161 147065444605481
629295369740073 187347882219743
336755908930075 -255385996322750
-617664783634943 331469881970980
465096017809262 203436778667730
-822418473812120 331316305825809
-882170288224347 -381265060221210
-400381740628614 282806548102753
940726775071032 133195039729686
410096259873464 221312735226699
1174567504756200 -90217151855260
-617662805678038 331463652304325
-796528513919324 329536699649667
-617323012865579 330486756958137
30 26 0
452038138588281 215570772061594
452038228165901 215570759734796
5509961798818 -293926596702432
801709759964194 13712285194424
451966822901770 215273386430751
452051491037200 215620723374138
923494724827864 133264054457047
452049689546323 215613725327119
452049597008102 215613738059508
452043399945195 215590316243985
454637040177239 215266007401870
454628104933197 215258744511933
454628187743994 215258733099654
-22592121005829 -296942954468946
801835042403718 14085483777898
5627328368318 -293909393618313
403170168816174 153241825820243
403170162747474 153241785820231
454628096394903 215258676467892
454628050574551 215258682782463
-998222781751146 360799613832939
666026824346055 64676127858695
-22432180045221 -296932001246108
930201212745332 135472157604505
930201111304188 135472179311586
923497773753888 133261024894253
452042571925996 215587456771141
-990225999456622 349126826703840
451966132485625 215270532056389
454602429935591 215237919371510
454580918182988 215220537077639
454581006841517 215220524857990
931556091542125 132902443198053
929287406672443 131984378365524
929287536627248 131984421008332
931943330564904 135021582666365
454245860350208 214956597771029
454245804877914 214956605415383
-977160208957335 347699444533448
454396229067850 215073401725706
-979108360938425 349295135648433
932751168654131 132640494128738
454245791709856 214956608475834
929282519751486 131982997829344
801837351239622 14092365073419
665631268577634 63797187327936
451996335151187 215403956950382
801708639778154 13708945793217
932438911761032 131249862442960
-990258971794793 349066427113204
923536732150198 133222669987496
923536748364793 133222666420246
454637054544580 215266004767919
932438914714578 131249871612764
801837389271731 14092475861729
454580937395842 215220535587457
454580990080093 215220528326079
454637023692981 215266009775643
702161385157917 -4857599242043
452051626204652 215621204871394
702180024988898 -4815129885180
451996362325556 215403955393016
702753476805118 -5775562835433
454396213370707 215073322705680
454636889794012 215265823338152
445657593265440 199430544539395
441447070897792 206516854978142
454581399625157 215220903377325
454599343154198 215235357403587
666848217313709 63019462463477
801837389111333 14092473172563
-989368440632416 350402493318281
451966139095443 215270541290955
-22595338472542 -296943174284479
-979162532410412 349335972684092
454636274289572 215265300238697
454375589560792 215057202222156
437764191270600 200375645081569
454581379023663 215220905567239
25 26 0
-919470297810318 -384633038156937
801950544618108 17593948750924
-903426593230055 -383146316769073
-919504040857914 -384538140184223
-903383762291477 -383265357791846
-903383746511831 -383265356470947
-62113704642575 275944569074095
-919504043164261 -384538139601030
-919470519315087 -384632437290366
-988149117876352 348848260615861
-919469925145436 -384633964872061
-101233798578397 242960078800481
-869098454451732 337452361764779
801949847489459 17591892448268
-923701264116821 -384908413333021
-923701297831359 -384908416335562
-329213682793816 273847443475265
-903426587138958 -383146315774673
-903426571814205 -383146314424209
-104850236001858 -217735380891585
-906754913512837 -383440064690323
-906754940392136 -383440067065677
-102088084317248 243126837143298
1271318536538421 -18362185798398
-67197528592448 238633790356281
-919504161790214 -384537635409021
-919470461797259 -384632444375988
-74682374383591 278008178249400
-329213687948099 273847450629002
-919470464367061 -384632443822005
801951132965232 17595683253750
-101255786109746 242964342943955
-101731191581977 243056920833590
801951482225455 17596753088599
-101402235397638 242992796072250
53125470421627 -194106726398842
965055807591040 119264852079586
965055929332348 119264824896527
-100698454251134 243517594731460
-988089806977220 348903853863445
-988090197694721 348903894651426
-1143589277714874 369770711920535
-102079289977147 243125108871517
-326106676528341 273467263239392
-303791021465993 270577143018678
-539209826708870 -272546782866686
-919504029892852 -384538139236229
-330547473863625 274035433107013
-1143153498053714 368248659096121
-330522450347844 274014773605889
-919504522438048 -384536617235534
801951490299771 17596758776118
-330522422568823 274014763575031
-76056794533674 277437784427991
801949833585844 17591831273926
22 14 0
913379791138615 136830236151586
1050858843375538 96478082806685
-526964387219968 -271161644128931
-830825211663223 -376754866484688
723138276640893 172882402217871
299225131957195 234597377962556
785668548767936 161879587579832
1132555190180183 -94720166233233
284847927542528 -168214119977595
284847831391590 -168214137114513
284847962947550 -168214113752587
-916203993232690 342544322592354
612542497087600 190858173214130
624022048418546 121812530460878
785667900130859 161877955900776
308156646277331 -257067584835237
-830825097506358 -376754896147245
661857737332079 67315871699439
645859284104250 120304703435663
284847580313565 -168214330843934
668186670414326 112505298262400
1002445692826662 110654013471879
326368999098063 -160655088954199
1132555338497358 -94720107359090
326369175256075 -160654882767894
621682193233844 122562431447409
373012246407245 -151758827560303
390805989906124 -148237200830578
390805979515868 -148237202909098
698639636288770 177016854787526
-916203891385820 342544290528403
-916203797068472 342544280350934
989158343924006 113778563881427
661857730534220 67315898144066
674884257499657 104009016513214
-559926384097083 -274906908012367
913379784733292 136828296434582
314453165753288 -256241565875203
297441199396931 -258466920958702
-893932329155292 340140864521791
-462460027995112 -343177999425126
557893870147696 184913460487500
668192280321850 112516950235257
343434336906500 -157456600980964
348050094431540 -156576703853664
-851705846751370 335564245552538
284847642514514 -168214291939625
609847011810548 191275908407390
662177882447950 108766845803317
-533323026404529 -271891667609862
1013141082498625 108101853043469
532120655571525 188458662810529
1259134161449456 -40915912468276
1057153691257830 97122865953529
-526974604109474 -271149410418326
723138997306038 172883982683257
284847607930122 -168214321184829
-368609339575142 278848690063185
626516333730918 126606996356664
-860968893046481 336568641704549
-389720903812444 281493010804884
723138978038346 172883971810516
-353842684808853 276990148177402
-123201748721234 283802357019516
915340562123587 -162069040852639
843300890951280 151062190486072
626526609813557 126626775735413
985489612531240 114627444347515
764630440566872 -32977083099491
522708897954599 194848680838385
-899959694830382 340790386926135
985233221503390 114686383990517
-922025005071662 -384833852682064
284236167112822 -168320996681504
-922046781849764 -384772095500809
680982157877970 101635021799139
-329043724076833 273835673775437
1121362743967102 -99047421522994
309829298552831 -163705782318332
1141817017477670 -90959428403209
284233137597233 -168323793690273
14 14 0
-717154816741899 338401343773812
-717153451136022 338401228099874
547102710484332 202134020139351
254002612856118 239518500623437
-511314504610346 321913873829500
611226208182612 177135610104030
611227043866727 177135486584463
-489140174862516 293618783870450
-489142432413932 293619053906611
-489127027019102 293602243966064
-489128985465082 293602478231709
558468862819099 -224284216724002
-355554163631481 -332213279638296
-354794891569962 -332821364708123
691269140846802 43585553436685
350374598089947 228969560405481
350376011293050 228969377231821
333782640004715 211235169814883
-239027704916790 -235921992596718
333805216922795 211256540960382
-1146301394647897 373976422953067
349599305673674 228121932058429
1196975373810955 -63062662248763
193681615561633 195793612376950
1178667984644875 41849464170965
298865348293219 176418692085632
-489127182034697 293602482650288
558316814154942 -224564628914105
341103712321426 218963373018423
341101330105654 218963655213393
1130854574827275 -105959668839562
333582014112160 211025368659134
-905085471095196 -383271088525806
-718107707212615 340180764985357
-238947737667157 -235964888279128
423399815018491 -123657503367938
341096335729928 218955285011709
325909378920544 203088393957459
647501164673735 -49815396998767
-510731172602038 321149593620918
309082228738049 -258966184159237
746159165915892 167877922091816
746158333650951 167878068393466
519167034386100 157080036989955
-404709961792660 312015473682478
325884068547539 203062345868514
350519986477485 229125260681330
747246495418717 170421450857980
-818599868254730 330904810774462
1134766689452096 -94110181117185
349597659915263 228122152963091
258085998488747 -158891359307110
714077362901857 94263283608447
341093281340790 218955648313181
1178667323936783 41849461509774
1185087349597997 62187748369891
-371291054204447 279185810113945
-489142685103051 293619303597208
-489140312129397 293619019756118
348979879543041 227447709202691
547084655273825 202102458727565
747091325991102 170058457929703
-354466498324375 -333084880365801
-354788919309446 -332826461135997
-238950919887675 -235965322940845
-818609439158522 330922945130924
500595266956393 128331788205852
-355550308372352 -332215775603956
-404711649495846 312016284863660
747246938817642 170422259835180
-1146299967163662 373976319314298
-412257908069952 284266958360088
539836480483025 151610784318070
15 14 0
-786408948807913 -373215424896771
-1107371074779879 361222899626776
643420056717852 121148609230019
933294831980247 -152691509708098
566860693660798 196954748382347
-412503377375149 -338447277432766
677558156287511 -31196296483230
-1277568407027286 379967830264980
39167104806409 221797126027679
-786407927789183 -373218248288122
-1110294278128093 371392391162055
1071049425163277 95148048351380
443658318036064 -137298646302970
930724801849602 -158576789187501
654166677418154 -206499567853862
930558534754976 -158956909008980
-529632898251752 -349196489446866
-529016024267215 -349892552918092
654166337171191 -206499624077225
145555780843390 -279032064505775
1164570425308508 71193793131618
1133972418090494 82137072711687
1065369943898852 -117987288395422
673611774985192 182326125396385
-855505271402109 335977102452765
981495922342094 -141138123125132
-312640620809635 271711854587980
-354627361647055 306777056601298
-412194649062104 -338734650860488
-529633865565106 -349193193015767
1133972125348525 82137431132229
1103167967532086 -114850671099576
559591532696454 184558584879314
149122228398092 -277072735752282
136396261696265 254418957338340
677556738851116 -31197521862469
1106714517350427 -104395683866832
652770112553624 -209707707725791
-354191143657045 306389496983794
1133786112907138 81575347285085
1216680191524000 -71299138341806
559660058263515 184675011159216
559655621528995 184667378955078
574640189591484 -80919654488276
1037183449427502 102176430219645
295327456326905 -166335995109546
1038259201866502 104987154485712
1038258842520258 104987255530463
-412185969396779 -338742341483696
568074580992046 199039215571849
933295756525344 -152691297396130
654164257778096 -206504011295184
429647444612252 -240600702701826
-786548419273149 -372826427007230
978675422177607 -148201272258318
314212292089734 -147701348177549
539875321074459 151675193551334
1071053443619317 95160722061500
1037186107440796 102182536320866
427771511541411 -243221105051074
1102983987776638 -115391928114411
-1278085676046694 381874317210877
539874672963294 151675144948513
933209223705723 -152889083053141
523601158861359 -97011286088850
-353197492295026 305502613650573
-1108067164062018 363641982391169
-1107383574484825 361266549238405
139498809870363 205911290821998
588062101253116 -216990725873008
1246267576282927 28183425852867
-854944289710241 334796803098444
207290223752196 245244709473233
1073079778986182 100776515710532
-867877128390409 -380011824942178
716926811839868 -58391527409990
625046805973342 85140549215513
673780710419400 182675451989429
930557333752434 -158958230678938
-168541932839833 -313090334536407
798439115565447 146527628971098
608383013357258 132291834850145
608382596207354 132291961626166
-748548979383532 342772181612156
1133785655647792 81575517427846
-854943533652180 334796764756316
539863639064132 151656833958940
652768335804842 -209710867824337
1149936327147078 55283383249209
93469104903362 -283578489025813
-493021874213172 -345692993412301
1245039273199156 -52974323116117
16 14 0
1272908252677296 -9671593719757
999705545544609 119752187543042
-237663038207723 295757436288770
684867213732217 -204772287410303
-1267531598500269 381505012829288
-1244061840671005 380359143678677
1266565283134102 -31706236994336
-835931721660947 333845848401561
-930595926270520 357699631634318
-103993328407953 -307302057722708
1021310312958543 106108827344363
999704822832806 119750384143745
-1242744335850668 375629140341086
-367751205339036 -252288900764680
1142593995108932 79177318421276
-802003030012002 330138969850817
-493018609409786 -345695932794380
-1242750156194184 375649953206634
1115990383936059 -111336061796530
817481200033301 142876387932787
1021310612719728 106108749019770
739322704218397 -195597149055317
488027972739306 131833727600149
-699998570848302 338639639571618
-194635118938474 -230036874344854
1115990113642340 -111336167946713
314984530366047 173139196540075
-1128132707163136 369244931020326
1174107379406829 66747682898410
-687809392186506 316549419582798
859768047895481 -173490588875378
-687809675299050 316549438948792
546409911019886 115319276592892
488027946041956 131833769086859
317146338495164 211862441695945
97583819859210 259920202291096
1142407820233128 78610630191789
1024316419769105 113708113950631
1204076586745495 -77651118873224
862795249454445 -168027815737025
-723301599351600 320493489610117
1212127232445685 -51112972195566
1266565518022679 -31705768370452
-494001645711453 320328431757592
-1266704828693511 378480417402513
-688345772217171 317512363463130
-1166304627031660 375356129906518
-813809291792765 -375608534711352
608917544524788 192873427602175
739405781041027 -195300372487408
171962852099533 199662131783257
-1244055069530967 380335266118055
237313086095012 243415292352782
558419980021043 200468478213085
-1244055566649615 380335303611873
-108967067561728 -306502178520807
1204077780150365 -77646545417288
1227633928446809 515879584744
686308217566816 -201114466740402
350121588303949 209897189187227
218450568018103 -166265070764110
237304137291893 243408266668195
-886865994656004 -381889171939610
-529600564249874 323259124233362
850812024705993 151570519842579
740426538559395 -191671184912894
-492339485908540 -346430759999673
-688345434023176 317512325339469
1227853812367249 1252730199979
608191449869253 191530380581629
-384640645036640 310111742341161
1227633994947345 515755688894
87231727550413 -285985701019767
686369915867044 -200957701808337
686369566394694 -200957761268749
846108921622778 137407679642494
237311802677187 243414331945074
488028301657802 131833635969072
365625545312265 227209584691523
862791829388210 -168034010654297
-554456805211333 -274282274890651
350137282800508 209914606017210
684869914978704 -204766681982604
-775149656834856 327184533331838
-1126397985713583 363212349814495
-1166308564026180 375370034197708
-103996642822704 -307302413821862
-1127208800456609 366030751062767
663463768974392 184332453642710
740427785659040 -191666686715607
218686566620623 -166092681107717
335920819325563 231059588186060
1022575068383299 109302175564236
581219745531029 103532597254644
-1267540649075774 381537757983946
-1242743011912601 375624366007270
289503951256477 -152810431287622
289505652042452 -152810096021098
1266558433266550 -31729962553795
-237655052416641 295752567374073
-1163985601084617 367173915784181
-1163985128734900 367173866115406
-529402777747595 322992208672489
-194532401090077 -230080046026320
505585609220500 -102261433022540
-393289987855853 281917908473645
-75030582151153 239163476919689
1022574808051309 109302151966318
-723302764731466 320495073169573
-237663741497657 295757506750916
-699024977031437 336860488231107
656514615989297 170276492493324
171961241860451 199660940983699
-108349102163515 -306605075625706
-108345682663840 -306604702965437
1024317159984182 113709993470895
-1242750551107793 375649977018099
-75003523493166 239160205454435
-886940962497941 -381682201584090
1272695205711290 -10414144825404
1211908639511876 -51836034518599
273790144981037 238917489116080
-1126398059490486 363212357487891
-529856691920062 323605432739097
-529856437141576 323605409613224
-1043187203931632 354580808913022
562150427881616 109384495835187
1116178858583320 -110773867312937
-1166307723780340 375367180623894
1238007998724053 35432156648177
312407537014342 207172305173588
633384840233369 124449007951028
403829790693710 -128269847469442
-108976570355172 -306500717963353
-1244062178899525 380359149840538
1227649873769077 569011756427
-1267531977089911 381505027569907
-179434762524527 289861787493978
-1250864421705652 376589537354678
401099791228992 -244431235940690
-179421886298015 289856458867263
-811459398077885 331174974839718
-945243986457724 344367699407687
-178570060064482 289504758275283
613285426280348 189860117243245
25 14 0
-100699032227984 243517678140036
801950417540953 17593612338699
-15364554105687 -204636071820712
-569399250300746 -275983989461237
-566657811538246 -275663739858975
801950417331649 17593620359462
-458856631319068 -342844133586689
-436643329735251 -260587016963971
-436643335655544 -260587017669428
-864712393383406 336976664194944
-988148659149646 348848212770634
-65716957535628 237831077792766
-566649500983106 -275674182798246
-564841635538214 -275458376777504
-564841648849261 -275458378282109
-472790392825711 -264860727702961
-472790395128928 -264860727973175
-923684767678592 -384955081573231
-903377891114652 -383281639950578
-903377901660633 -383281640838194
-463016824240340 -263739157528687
-923684763149469 -384955082241712
-906760999620672 -383423164091420
-572685826165377 -276353750540505
-100672911860126 243512648619998
-864711514301404 336974791595548
-864711506977961 336974790801052
-906711202980502 -383561863211084
-928529673886382 -385369424633225
-100690829562178 243516097231966
-1283165799351692 381661090132673
-565264392367391 -275506297456489
-565264368471003 -275506294755750
-331343154733066 274127487994059
-441513296376597 -261196736534067
-477973700426237 -265468160063875
-919472895549158 -384625592434896
-476812772519577 -265357959829618
-566649383617288 -275674285068276
-566657904514624 -275663607331897
-566657946871086 -275663612116351
-473754362247442 -264973790040005
-472768845067230 -264884439037828
-546006220995677 324464698302638
-1143528232640044 369557527173025
-498501189384191 -267883715609020
-869364113149224 337479374673307
-569407224113337 -275973975031111
-325711660793512 273409121401531
-325711765781524 273409200700942
-473754359823827 -264973789755792
-400211694821005 -256210666298196
1268886200330326 -23998167603758
-499840490831147 -268038999682886
-100686351225304 243515262455076
-569407033465979 -275974130048848
-864711508216666 336974773224509
-919501494821787 -384545122903342
-489526085312503 -266817250978918
-543366639058218 324232762136878
-920550791330149 -384721855106262
-579100825654783 -277074357007774
-579100784297755 -277074352369687
-923692000739660 -384934649431330
-489506863807562 -266839048754000
-566657833866338 -275663741166127
-74649378579547 278004127944337
-67189405694375 238632956464650
1268247857340690 -25534601275211
-566657830832518 -275663740737550
-498519200356322 -267862978813144
-569407182331351 -275973966495782
1271015379597048 -15921466832650
-564841666223622 -275458352063835
-473732943915821 -264997401620623
-471830779888738 -264774397776302
-923691839480049 -384935117924155
-565255715833543 -275517127070804
-565255738817347 -275517129663323
-471852325395263 -264750725383470
-471852329147774 -264750725823891
-569399274260613 -275983931202585
-494301293606872 -267396458163065
-494301288201000 -267396457535262
-903432030869015 -383131180421673
-569914763262806 -276042122914498
-869364111654657 337479374511291
-432412873278353 -260082407466296
-432412878353802 -260082408072203
-499858374778944 -268018364525810
-499858370525900 -268018364032456
960631303699132 120249331756153
-436616517412659 -260614439942356
-537138511910096 323581793041607
-928529687077314 -385369415419886
-887271292310759 -381715318313061
-537199519934703 323665344298070
-566649399322211 -275674266616186
-276452274357420 -240827200511422
-498501133591383 -267883771920284
-863672930313634 336863886973159
-66571083354828 237913073025481
-577414164468136 -276876171759972
-577414179623506 -276876173465135
-566657967997898 -275663589058749
-498519122882068 -267863061826832
-1281838271978625 380853760136561
-916412820074032 -384372439795537
1080258027192355 91722713385944
-549709672811647 324746829772251
-918228347014463 -384432908462663
-543048273983126 324154661020158
-926336885343007 -385197547245703
-1282478731885244 381651137139990
303788432704708 211936565760415
303789215513168 211937311600892
29 26 0
923049110441698 136994655556113
923053888632568 136986679427280
932252109909200 134955287136690
932252157934390 134955276823553
923050330494225 136992590920708
923050393905303 136992577491679
923056806381046 136981754637405
923056748505188 136981766894920
923240170088688 136684615118544
923240220759447 136684604372799
923049169032941 136994645676360
932358275225223 135009666856226
923368893120862 136489622638205
702353007660271 -6753621438409
403481273980843 153169172752743
440504669846213 200196899289862
932342927631613 135001746453364
440504668178529 200196913621010
443647741618193 199808042871916
931731554132120 134703464959829
443659277117503 199817791545856
932356018017737 135008503502574
932356087579530 135008488569782
932292034357123 134975620718231
923081778638648 136939910167590
923049356811310 136994333900495
443524962529895 199704976782065
443648028440227 199808286219944
440458434045967 200055028173500
920651460672562 133859868147612
920651500801894 133859859360500
923049169454518 136994649774391
923049101922562 136994664075950
923049863805891 136993376801890
923049297401558 136994346485589
923049347578584 136994335859346
932087994973660 131332272269663
932087956638054 131332280822033
933693184648412 132435648480636
920653364206868 133855597254238
443319169410058 206274562603694
443319152377508 206274564810347
932356084423606 135008490200227
932356023779824 135008503218594
932252103958608 134955290478432
-974022776531602 348778998487251
928382153379167 120490012021631
933102643429854 132563382230460
440463810784092 200071840185952
932358513422248 135009789404234
932358572871010 135009776642493
932286375833082 134972733620702
920651528245593 133859803901525
-972687115577858 347232036318135
-55779568019847 276668821705712
706031329880964 1653975269824
914164139838102 135269302630347
914164143122911 135269301918364
407859606664892 152144684134221
923101854188658 136906513290629
923084552645873 136935285528326
511067212633013 -231495549126352
923368836280463 136489642436167
932358473276895 135009771222405
928227061124674 120388315731910
928227068550641 120388314089269
443525204813387 199705181802841
937454299968026 130125506040363
937454304144403 130125505100128
920667029885798 135269180189354
932348936562599 135004798617417
932348874057025 135004812035676
-558358988076367 -274726060625429
-558358972472572 -274726058856919
-994450776893320 350987972403467
923259710899302 136654389554834
931726649475773 134701215284933
931726587525085 134701228598538
931731231961673 134703316980212
923049161593158 136994650403638
923049121092880 136994659876514
-978104995915824 347799939127717
923368991291034 136489396733599
923369066895676 136489380683583
923056749342112 136981858312375
443659163223138 199817689996940
920071782788939 135397329755233
403481793560935 153170291479614
923056812237830 136981753420366
923239967135274 136685012292023
931978352701686 134819759962869
931978408983588 134819747873769
407858449883730 152143708457821
407858528968134 152143689863146
440504589097981 200196654178098
932348071883317 135004352017100
932348008237189 135004365680238
932343042451651 135001804720264
28 26 0
791933896922468 -186287531645465
791933960041304 -186287520173050
810968497616345 -182783705975803
810968539340540 -182783698237268
-49751469075811 276021741458259
409059423809736 152513212100519
402838442096457 153319379640007
409058725342366 152512569369215
402866597761174 153371668898653
408499550556235 151994776415440
925278321408169 121051725665723
811465084076744 -182395343362068
409059014562390 152512824153444
810952417490440 -182796173866595
810952352251121 -182796185965720
925278585140899 121051804306636
403151209465523 153894969458232
403151459372582 153895447894617
811459548279692 -182399746633704
811459516437118 -182399752551317
-81967110334867 279702898273828
921901844246751 133585797662139
409030122924151 152485905975118
922657475625215 134839836135079
922657452614538 134839841105996
791706411200720 -186031949436175
791706452927502 -186031941842898
925523568916049 121127724927086
919085396537847 122536557793226
-49751439917826 276021740485643
597239963064913 -72651734248081
1080172459398445 91899270376177
810952445690128 -182796144561144
810952405987242 -182796151924346
403150865656831 153894365688518
1270094284658332 -24450848280333
791934099575488 -186287741318970
791934146866422 -186287732723425
931132833040965 132997084004362
931132808919549 132997089283118
931132800782890 132997089331131
1269378857921269 -25810908699912
1269378861067018 -25810901711799
919093743995585 122527478089262
408498239590685 151993568513073
-908627030922700 -383605679365134
932781221104359 131173407208899
447847630907646 205686739628374
932781229355472 131173405454959
919239462792179 122374048821645
1272312915975863 -16733879215561
-114671218051335 282752850596302
791933917191350 -186287527749429
1272339722720211 -15515302042117
-35680018449435 -298411126780389
-51413922903667 276200351151589
919239638400294 122373867369803
791934111543281 -186287733944213
1082577775374741 91208778522702
919093960088471 122527243122111
931131063641236 132996283822787
402839221600555 153320825690231
1272379317178779 -15186883033793
1272379316778449 -15186886526736
925523781878816 121127794354025
402853727701542 153347782339176
817448896059117 -177131301335456
817448915448483 -177131297553178
402844615018782 153330854240315
817241389178620 -177330121970342
810968397548388 -182783804734069
930843301409948 131605576949936
930843280332157 131605581642868
408509388652394 152003828374639
403135635075536 153866563114758
922657480546670 134839835071887
922657447693173 134839842169114
1269822352493162 -25102602084182
447847670257971 205686803032960
922658991438268 134837556709982
408548907366360 152040181872075
789580136866392 -182476834609754
789580154171470 -182476831341551
922658155783783 134838776260608
922658187855730 134838769332104
931132810295518 132997070237873
-55865218599027 276917004354856
1272267862156736 -16053623434230
-88056648723188 280107338371589
1269229122474539 -26140314884038
1269229123787902 -26140312032355
918446108144885 134338104208262
918446097269680 134338106581415
-81977750127218 279704422005739
912241444991084 -162725685972755
810952785232228 -182795858379196
810952826080190 -182795850803621
791932710837481 -186286222643428
925510139504406 121123388918767
1272339722359836 -15515305537100
403151723008742 153895914376568
14 26 0
691271992883815 43590355373852
1228528229387559 41436735727647
618819982152735 191350056207618
618821007956846 191350434937158
618820760956337 191349935674693
254019253190556 239531856865966
194422985045612 196269367291584
571882126496320 106044537278907
-354461343453083 -333088184335152
-372145519338106 279987053270899
743622300912791 161959130343250
572237589580871 106666382403541
1130712412737411 -106388301520603
647082408628469 -50681869793470
647083991487706 -50681050394329
254020120886597 239530891369825
-402992536024562 310253272646406
-403871119819024 311151115838189
-355549444460483 -332218656083956
614109114305449 182511483527060
614108180223113 182511623123161
193740721067019 195830939492558
-905083893185762 -383275614941569
-905030031494511 -383425069302311
-1146300034782957 373975164929186
311494698759567 -256485438877113
-371324990357893 279217450835731
-355555617729691 -332213425280108
691840825543732 44836448390014
1228262024671506 40544149430038
1190605039871115 -83822470473747
-434509170713541 -260361975089255
194393632963884 196249825933930
618707956873265 191137406773196
618706825128132 191137581589582
1130661017491029 -106544037116909
1197144644129965 -62511241863835
618820266643472 191350549083586
423398551905512 -123658520122724
309087383900934 -258961201209806
-434532464050602 -260338204815083
-905029807931678 -383425712574792
-1146282263060833 373913403329816
194423827676204 196270642903689
647499484572042 -49818130440135
-402994854943828 310254885774076
-819139531523632 332014273628229
-905087048427000 -383270794404625
617656192460130 189161154922798
26 26 0
-681941942853170 -363396311254743
811725918493214 -178240989966809
922737349495875 128397561553121
924469438106839 121216992540441
-682119342092496 -363959535130131
-647884583898532 -360260143721556
913413314747170 -162480182456896
795450571664298 -181373236751858
-647869789001413 -360269227666793
-682119825979714 -363960966993591
926633848030271 127574995554207
426877427477854 208399093515776
-682116237679992 -363949170744359
-647875609252598 -360265749338118
-647014151395566 -360786612617471
-918878693584177 -384584638042290
795441520794958 -181366241834551
919815208989644 122370188130450
-918913965637948 -384485442474555
926644000243160 127576456847305
-76980376383144 278253815585686
-918878937735447 -384583989826656
-682117512641974 -363953466821193
795445663239742 -181369579536629
-647881431307905 -360262291620137
-647885338772583 -360259908739079
-921179163277458 -384686328020686
-647029506356116 -360777188996954
1268643650786944 -27360510910432
1268643645094890 -27360522315430
-682119103283765 -363958669565826
-1278077210013239 380112909429166
-918879130777908 -384583405222104
-921179161227047 -384686340935714
-681940295427275 -363390871874378
922736963131856 128397735143844
-682117853930971 -363954388563743
-647884809842832 -360260167046021
931393531919890 132940002135012
809863942046680 -182997756096770
1272203628864358 -17262906535276
-647881390705039 -360262291137645
-647029586412068 -360777205600433
924792602105340 121281145911466
809881165003676 -182985334169642
913422202965618 -162460683390190
1081321747382552 91002188225803
-682119217506714 -363958679883025
911355961741821 -162911237925167
-682119961480271 -363961082746539
-647885106775693 -360260073699593
1272143618378536 -16858353775664
920020374236264 122203831275487
426877451389651 208399090454902
426877432475949 208399092871829
-682117788367688 -363954382736151
426877408951736 208399017655987
912855681285984 -162597255929806
-647869472619102 -360269189233428
-1277233201009160 380436446842043
58655711580200 -193231851610966
912864170401526 -162578659090881
-682116329844694 -363949178827767
809866986210170 -182995567520024
809874221119150 -182990337321513
-1281817095997808 380775533416803
-682119511343180 -363959674330287
926643548631297 127576461735243
920044280744730 122185662696540
920043858976615 122185754698550
924809284403168 121284956329260
-647022679475876 -360781333843993
-80408743749113 277902140722279
1081549010927503 91641290415537
924501367590097 121222748255995
792987000440613 -186036252003459
795450372428802 -181373366516326
912855910372999 -162596766044119
912855906671973 -162596766820897
-682120024893078 -363961297257079
1270245654385499 -24073365136524
1270245666178140 -24073335283853
-1281817070512966 380775433403948
-681940519084319 -363390889353772
-681938264990046 -363384633878058
-681938468611031 -363384652482235
-681939412013991 -363387573051362
924809331627638 121284828583727
1269956510362172 -24464681124239
795450653637073 -181373313196558
1166794342186446 -80022803832077
1272143640097944 -16858284979874
810422713683256 -182589010282844
-647022758286562 -360781350980658
919803437666499 122380204650179
-647015852590379 -360785580626003
-647013921969278 -360786709793975
-647876726226886 -360264846845300
1272203632523600 -17262886198439
1272203630114312 -17262899587069
-681938161088190 -363384765278139
-647017165533885 -360784770104735
913413534638063 -162479684342297
912270473393214 -162720058653637
912270478022162 -162720057682843
-1282085309552418 381766936581048
811423045676717 -178455781729887
1122879625016297 -98470822026711
-1277473338258757 381321233300466
-681941997112956 -363396316106040
792982581809921 -186032352054374
-682116285716676 -363949276976102
-647882715939837 -360261445194936
1270245665229198 -24073337620490
17 14 0
920759586527453 -161047486001999
665538877306286 -207919146717417
664853602065633 -40689213658766
399170252354765 222776782449831
-1021672106797427 352370501382392
1128795748852526 83854091132353
1122867224781118 66138317395976
791001090323041 147873367220834
866413399877195 148536031147822
1721791837832 227638282044756
-105754930237423 282217186308617
-682574356971533 337138177299343
866411488515754 148529828440015
866411676584496 148529791508550
-340873472388121 -331742157699769
379029485101223 225445393775267
-914277900473897 -384190217520840
-914278095557366 -384190335437681
-669842259072600 314535991776352
-170200711267494 252698781675391
1271812635149533 -3032076260518
1072977536917623 83204420563318
613322135476457 130731946563835
586228659032354 101712446308735
366656311199674 -249282168979824
699713017870005 35574479127128
-669842458784249 314536003227451
665537091643976 -207923542761490
379032500386791 225448937377174
468097355641611 -131965735212713
1072977524286674 83204424244790
1122932478690295 66332566686794
862078378896214 134394714345877
1030784200059794 103781959999701
-670380988154773 315483212061583
1076583756397294 93255249211248
796393025537882 161729203454624
-560093041383213 301981136056168
-508715138346354 -347979968223721
-508714258551057 -347979885185699
-669841372044630 314534441132341
706202114972064 15354557837739
-172783399320981 253704686636474
1078705578216082 99186705301392
635737138968663 173579547123466
699035710581574 34062581753234
699035650897286 34062670920124
-397916680089384 -337352479910966
1192356336644974 59798976890385
1078702613932904 99178651750999
1223737422477304 -67424106577312
-1078345213379758 358226030975774
1261601396010249 -38411664122648
-953288552435300 359491903297542
1231107292297106 -6282547151343
503934036625198 206211673330744
1187662048265900 -68876479979937
-638361931254530 310980960885952
379029755698976 225445354412679
1152629189351880 75497992366676
-819990146738935 348738720536593
1251227573083172 25490548986443
-1252016676192636 380753445624362
1138617886170143 80557106762645
-801821550825206 -374561681883449
-801820384462496 -374561580215993
350161455505338 165115535096610
690578557370812 -19932954600397
505234419618111 208178447262765
439446620073807 -241612757890627
439446903867853 -241612718693806
577132131297435 -218700576033040
-32161064766614 274363060829378
-682570776537182 337131529489077
-682570322257477 337131490233996
-371124131464725 308816373974346
-766932334622561 -371073949631212
414831932967663 -125695105252867
-1152303441910019 365901518307020
1271801874397913 -3069505773397
1271801861891208 -3069459239075
-766786192574216 -371493248255326
1055160606731181 -129099527572540
1128798099840561 83860775551403
797348431497496 -185295231975400
-682573576991303 337136706896900
614445255750180 192024493655127
866413154843776 148534396133750
866412845843895 148534456811508
699713066258171 35574414768386
1271693141930630 -3447539772627
476253410808798 135025327421861
-819992319470062 348743226515885
-669855306490718 314559019343878
644137816722564 172298786856676
644137182209970 172299080885841
1058378720281849 -120114544538158
495348513184356 193345476085468
1132679235009428 62609654542485
-172783761052003 253704737249376
-371129179934149 308821086252403
-682568516714637 337127476128158
797347495271499 -185295398742315
-105716999494553 282209247883659
-578301011118723 327973063573131
757362777021006 168662977042142
-840963496638553 -377647724739069
328761325644879 169658542679454
667095419048987 -204208810783947
441295589215336 -238958603685622
986559589680982 -146351755011816
986559476034035 -146351781774576
-651001964651793 332730698959708
-578294950469092 327964261810266
-1252020894246138 380768196917075
1058295253912072 -120347939383778
450438309895786 -117244716482446
-914317396042872 -384080022944378
-810917697043538 330066760016797
1242228960139748 31270028719001
1128795839970378 83854064986856
-669841619114186 314534506937637
791001311885686 147873326955705
439446997231437 -241612717135475
-766930968667267 -371077908976132
1242533870662695 32304604484865
575411307993594 -221995607962662
575411199273393 -221995624376078
1231095952163767 -6320661687518
1231095932228704 -6320597184428
-1154771475000029 374556221282392
1223737241225542 -67424245933817
495304705021984 163028230993038
495304960297506 163028167542011
797215398112432 -185260329043650
366655969836184 -249282212214034
384395777340655 -246726391624237
1058376557247591 -120120569206109
1058376661761384 -120120537762711
-578297569897392 327968123715679
757364546431167 168667169814831
757364686498477 168667145416931
1261616364558332 -38360018712203
603756000434701 94961995386903
384395433676969 -246725619079227
399173194471154 222780358797158
665658459034964 -207634280169800
-885590392986879 338071543264228
450438302872006 -117244718284866
-36065613085767 274399586599646
1271816746126138 -3017786192522
596848267718576 -218738009264931
1027851391713714 96235437511787
665538719869484 -207919178022871
398611050913895 -146668304771233
398611286373392 -146668257212556
640348711128648 -211956263971232
966207991739799 127544759342962
-406263028592852 -337512509744707
-863491605864937 -379629716650181
658258504618049 -209096859007461
-299460751284800 270024699933800
-488891541360377 -266767401024516
-488891335068100 -266767377012654
1048481457667670 -130809780407540
-850470053529510 334334233428454
632867049736607 174014431003927
-581854009362760 -277382933680924
-290507349137732 300172335165129
-581853722781883 -277382874563603
18 14 0
-487860047104955 319767362677866
-211278082920548 -232315492311779
370808352628074 226171836913811
-859700319897859 335321014440309
-859700552709756 335321039299401
745620269331255 155864917279120
565529393833069 -223485521437172
688002225143488 48499021271715
199367384135400 248006117925590
-822958466623192 332432211678688
-135645768015628 -309388807902739
-135646127913718 -309388846687912
858533642475857 150074187396569
914543579989992 138783251517516
-20948830249968 231721062603075
-131845948211797 -310279834464481
758792824903675 -192209519322239
-617535983240669 331103816009133
1048449168500933 -130897826401464
-418985483352348 -339400144843043
450085511425910 -240138629128320
450085667838673 -240138607385933
613452545733693 176921395409145
940519629055313 132946602066910
758793566024202 -192205667438487
541976235024111 -114524063488238
-863398223426887 -379882420525394
60542339804220 -287434992732049
529778943532532 204293079230775
410101279267934 221319249789171
113524705040766 -282923778695959
-830939869081382 333301636986722
-830939693371374 333301617823189
-1259822852967985 381164916757077
751497921173242 169681647617371
-1238314795363966 380007015610178
-343987926447407 305756326595420
-299450305471810 270014886918930
1117958918758220 68167659648537
759563405489951 -188204961705869
-135638438344159 -309390538339224
-744024060401956 -369017497682035
-1248542785685680 380581699220561
-1248542505061710 380581683951597
-430331778763406 314420199776709
60526416908607 -287439204963716
1006599699845787 -141552033152265
113860350656824 -282771609518921
370898152196269 226275510824191
989564640309611 113684247840897
220460028833722 190910790592569
-135639106430790 -309390610647506
644483894628619 76851616971304
220461735974878 190912024735588
565531274715806 -223481951930164
1114945277319881 88334924615890
-859706166196323 335332906573052
311335498390772 212337452300519
410101171982388 221319255473018
-680692457671999 315774971600559
-863490239776378 -379631688327689
1269234321636264 3316584671754
1255199799120842 -45119432990189
-430331859082443 314420207569608
-344581498865672 306270341560881
1269312303276422 3587415013881
-430339480054519 314428646917896
-300554185414886 270833836876378
-362088554598540 -332869636065332
-680692334255998 315774957149090
-728998530514442 321147106810556
-728998452514767 321147098197195
251660453422704 241295176937217
1109159837698970 71317972220828
51190095353600 -290128187493088
1219664189080731 -69689782666438
-1122499288099882 365419775313156
126870346512123 208061294964996
-299438919858244 270006436894318
-1173978315127992 375880574278829
118599190200039 -280592761694194
-355273566435130 277168183620432
914600139590071 136568063381045
940730546923906 133199488912228
1219668166798670 -69676526492508
-706522988979912 339193277638271
-66453055395619 -303240361935371
842333438223528 -176868264876770
-796529498691820 329538406906913
-796529384375998 329538394357532
1048449089616742 -130897848691929
1255207553800948 -45092822888879
693931610693644 179392594535802
1123790909414726 85494530385089
1123790838324886 85494553488641
989562051283995 113678329570736
989561943330389 113678354644220
330621300402069 231740083300566
845574899173420 -171705756604240
59690726135336 -287690061369161
-740002399593714 342053504236152
-830940566943762 333303397373325
539113526781048 203295805251684
-228004567580442 260588800917193
-580738299978167 -354709279528650
293932323426340 -258923418848572
-143710193576982 249011924686908
279538969502348 238197255521324
529986949341363 204625197216147
279186037274034 237885883282603
1248562843291552 27697847644502
562225739857068 199901639412848
842330603520500 -176872816112420
-1171754684899995 367992159901076
1036601165280178 -134002785863565
113524076933503 -282923850780238
-706520761804731 339189156239333
-491685813649940 319805288310935
1121642401761707 -98941793985928
362978898554756 227196100315010
527568071675624 189074158484771
527567878030206 189074184595698
413167968726027 203379430697751
234287315924218 243422559182215
335828658957443 -253416424746417
790812002296916 -10292675908426
21 26 0
1088623186396737 -110593134561387
605325911675316 94337059011069
633962203474906 81933688719673
-702823991461440 319141939528541
-827613192738469 -376466919633264
-1002990285830728 362744424738364
684863942906533 51121055400184
976235337565194 116746345067113
1061708935812904 -119118613087772
927451740090663 126123850899256
-903798468760431 341206945754759
440053310643888 215888113184952
-939364696014421 357426188732021
1115011487580020 -101402837847121
1115011478354041 -101402841226400
621275712378488 87680094678757
1079084876159712 91685051232095
792045904553600 159637700045188
633962197922206 81933691368040
458471919772754 204308127263958
458471822353871 204308140043956
684863963165749 51121044236597
978057763952117 120683062819961
710566724155893 174878292264240
986838562035252 114309488627366
-913785323862922 342284092694654
1076708254497199 92233159381232
-1260508183655342 377761728076871
-882638693068861 338919189342268
305132559195410 210249683050390
-864167578976471 336917556888614
305132424126845 210249565195002
1029437022929258 107489741309962
-827613356550435 -376466902071143
-903798361976039 341206973467033
-1002995817551684 362388962667540
24 26 0
-923480052989726 -384890799161644
-992964859506386 362592607916168
1141373853833795 -91133418728469
1141373879691374 -91133407972076
-984978457421343 361907917075580
-992964773102823 362592601275483
430591056498623 207923821664955
929926200575900 131813634289450
929926019535327 131813674533703
-984978197604759 361907870711933
-993802805618024 361679534126428
1141373875184949 -91133409846737
1141373858340243 -91133416853900
-993033213277385 362531642413609
1271836814467494 -18450376009380
-985098043810130 361983959168109
-992962889718157 362594317791438
-985028070926212 361939725374535
922831495120204 133381619770387
922831305325840 133381661475257
929919259321362 131811155989942
-985099996923829 361985052482669
-303170015501915 270496767444874
-992963120423036 362594028290400
-992964095645044 362593268849836
-993803078202831 361679111783482
-907097264661542 -383571037831466
-907097345436939 -383571044539310
801836782576291 15624957062221
-992963502000927 362594057627072
-993518482156133 362032022210762
-993004672221790 362557235536921
-985028395871638 361939789235393
-993009801149005 362552807595076
-534537192514318 -272013365635208
-984978382833026 361907911348825
-985075009871197 361969364910669
1120426165667087 -99396139694054
-985019769837549 361934359447143
-985028267227338 361939726887091
1123195109292480 -98367499931141
911442422252065 -162877209547246
-907097256561867 -383571038953698
-985100200540295 361985068426730
-907132388522705 -383473354064995
-985097140699983 361983178322925
-985075337647267 361969491284454
-993517980202785 362032615871140
-992964219191624 362593277428552
-985100397255846 361985272046522
-985098282061045 361983979062784
-984108714722153 361320806259720
-985096878636200 361983173113640
-985084602313781 361975414451730
-992972761820016 362585636031160
-303197903085038 270517713650331
-303171127645096 270497559470623
-993518131362946 362032629419899
915504583593394 -162021780638689
915504600981284 -162021776964856
-984108451731101 361320790231709
-993033082040810 362531633911350
-993004790919141 362557205766277
389710382927971 188098742032624
389710426118561 188098732089051
-992963087495213 362594291078933
-985098147452949 361983861254706
-992964097081570 362593160763862
-992963103706905 362594143646360
-993004936079397 362557203108808
-993009696906255 362552801334621
-985099829775318 361984924152669
-993004655583580 362557181001536
-985100498966659 361985284527690
-992963313607235 362594043220642
-907132400347971 -383473372193698
-992977653364298 362581336076356
1121072834087066 -99153186146703
-992962805509075 362594311283382
-985098472235831 361983993386950
-992977718497290 362581450082349
1128905409244526 -107053922639433
-985100274141146 361985265941016
1122108041916806 -98779389870974
-907097252059696 -383571036763675
-907097358053629 -383571045565746
1270153392009896 -24304773730678
-985075486310267 361969510960592
-992977492407540 362581432607022
-992977792716842 362581360311463
1141373888222680 -91133299166285
1141373925185474 -91133283790253
801942035058279 15937699354565
-985084772915009 361975427671066
-992972146477592 362586291742428
-992971962976488 362586269463540
-923480353111120 -384890010830268
389728109231560 188120562180107
389728152249075 188120552271742
1121072830840112 -99153233346548
-985075304515677 361969380882649
-984979191225422 361908509551331
-985028321284922 361939802195395
-144189055025656 285985195527523
-144188935283998 285985183123121
-303197924880355 270517713908392
-992977516285963 362581442515940
-992972041338110 362586275462748
-985100198343836 361985261182712
-992977527771202 362581339829885
-984108642946349 361320808872382
19 14 0
1017871015604087 106955695918982
443853212371504 216502545604058
-317778080853250 272381156873745
-1276856683476478 381792474072289
826049634551618 154375193700314
-1230054168725746 374221996544875
-1182366223593676 376448963849928
-958112173254100 345717198729708
-889222577644319 -381888564765928
-889222512466479 -381888559054577
989299317936526 122166925521218
989299218478395 122166948938900
772369264212686 165769011754253
565490420139180 199174467114508
978021733267911 116339867692304
255980765849025 -263807893458432
462612758585157 214158342547773
476807235765840 -233734185471002
-791505696485270 328986643089038
284659718601915 237202128868124
161675596383192 -275401492485387
500249009010413 208882510198414
161354728582485 -275591172777338
1000575399725780 111103869256537
594236841002636 -100617029935805
-446698200028495 315953713172030
543662689977317 -223978291714093
490212348199928 193999901219454
948479351909926 131453159618952
946322950409626 128145802231889
136948921665596 -278545932347089
91847237190708 260331017332765
-853224707281506 335729298100883
594236875313760 -100617026485547
-287527024370740 -326127714238818
1111010203032446 -102859261484706
978021852701446 116339651395886
-626839203409769 309691641375169
137329232761223 -278347991975065
-626839097149114 309691458826736
284773569239157 237304191257273
1080794789048022 98520647267187
1120962065343893 67064539396777
-833711327764158 333603830371487
-833711221008892 333603818733968
92378144463129 260514625946111
906521743830565 140403360277048
846099747666463 152468918481765
-407112963387997 283650936772136
-20177190353365 273056478389510
862474956917556 149026095268694
862474905374558 149026105351338
-791504853019437 328984918622079
543662584429691 -223978221278448
-853223873964180 335727493417797
-1230053956382221 374221973052861
-231394771203738 294706648104195
1258452207304244 -41642888331329
-589578389260013 328973864409209
858129257173811 135172026683301
269153820966081 -262123465757905
-958125408685457 345739552125929
-958968257520212 347157454284938
906260154690693 138337435557781
737732075406908 172049631554733
753905422811808 166531185098886
772468136037312 166011478740992
978019186527352 116334304850515
633300736755894 82243218583327
754877558313707 168837029277642
-179840095955631 -315263392753646
-571758175792383 -276239136294797
-233233068986843 294459312500889
367497044396775 208262355178467
24 14 0
382183511113812 -149953083474416
478149474566579 -129716064498765
478149479486782 -129716063388895
-567053338993936 -275719820381501
-568220867227944 -275851278129074
-579422073216602 -277110382557756
-525798051860754 -271027557589845
-568228747523594 -275841140138203
-461313015628453 -263510917068490
-522790850042437 -270668491104436
-522790866672027 -270668493015844
322197752942901 -161431728142509
322197697471400 -161431738409188
382180656215184 -149956574759925
-455654840184338 -262871320382948
-478694646637350 -265578029735605
-453868270574947 -262660349460479
472493115130356 -130992257284752
-568220620537232 -275851327648318
775578604387547 -25019129555692
1122113124999284 -98764108602485
279367564038749 -260809499068730
-483885361024346 -266159428007719
-453868292895609 -262660321296969
766874195572002 -31453487223336
-483865443714511 -266181791220643
472497482655052 -130985705498535
413260418249403 -143681872438202
413260412204871 -143681873682019
416347331429220 -143049293335675
-482164186193983 -265983330882386
-452034905643008 -262443621237948
-534524344006218 -272028912036810
-927353665642344 -385274626051757
-522792698072510 -270666281890346
414693546204493 -143386688079265
644328008063108 120818517426209
1271164400610908 -19050869308409
-927365627099122 -385240725739273
-444038273598899 -261496502884596
-534524379460350 -272028897368934
416351130691086 -143044259863674
674803587936465 110094854545556
-478715375471223 -265554969541944
-523848145593159 322480938877972
-534537526869055 -272012911955385
384211116047814 -149550806339004
-568220869951691 -275851267637147
-534535565838459 -272015294986624
-579428058155042 -277102797115352
-515473885270083 -269823964732295
478144605812655 -129723452702266
478144613623148 -129723450940682
519557882424802 -120054073792574
-571101264899939 -276165192269678
-497361793591954 -267751654819795
-449746039430974 -341805610110188
-579428062481891 -277102797738094
-867982875959327 337331396649573
-867271201537127 337254209411009
423551311747232 -141549635074814
423551305509405 -141549636375839
-482184448257323 -265960650522147
1145703230910577 -89314197919724
1145703258078361 -89314186339745
509413368402877 -122483923832250
-534535589718471 -272015297682290
650088179958772 118873116675472
-571093507907825 -276174795016851
-452059352388556 -262417793098253
-515459771670341 -269840644578009
1124884699258056 -97716807881115
-525808157070060 -271015522912561
-515458079258470 -269842646767621
397696790346293 -146852571062841
-544386641423625 324250811420515
-453892480532097 -262634671399717
650080300712192 118857289001765
420806065805218 -142125866935225
472497495983589 -130985696194671
-463354127291582 -343259935546708
-920998626097997 -384750969370858
319331397611904 -161958488849156
-539207680046355 -272549350978355
-928530066974730 -385368262553159
-1282968318495623 381571656319883
-542026697461061 324089912769968
-864711526445796 336974792904910
306423009903239 211390189881747
-573214099982992 -276413341606253
-580624897453023 -277244972096048
291768000650944 -166976567154136
-325708718713835 273406715248805
932960030782750 132594664274480
-578564296366328 -277014174767404
-921023309361336 -384681431628504
-564832915095846 -275469266267747
-910997247097208 -383794712241795
-564841560433514 -275458451408060
13 14 0
1149194333755554 76200642368264
777542581457818 150289491680645
619811616332195 -212101391715769
-1070813472024266 365896715540514
-903098260183625 353574868057126
390672050352610 -248247439406606
-465636795155019 -343881691380062
-466081545413890 -343424736355282
782934311445619 163759717382629
1146060024187411 66609721491784
-903809779331831 355087802093761
618233521551398 -215425102310697
-904050454956605 355590652514024
777499587174811 150178596698807
777498065463006 150178867703484
-904029118177299 355552449174424
-904032238968714 355552699198769
1082888169577838 -120898251955706
607288717744056 92726649010427
-465637591874449 -343884942463808
655061801097258 185299669688412
711559918175300 88597982657050
1086999959434849 93320640433719
1086998181808449 93321181318710
711559665735392 88597638673279
20 14 0
1058299244904045 96816853878506
1119096682031280 -99896258147729
-839275139046949 334211763259868
-697234857673017 318512684573313
-456792472750727 316587831134285
641380085524535 172720631916601
-779639769765439 327679453227384
-1038508675123374 354119888143171
-217503150242695 292870589847504
-1047922316283086 355097106306712
-922297058079172 -384856953641190
-805404508361537 330511819545794
1079928300633845 91614880035301
1111530518996909 89016849018275
-558233915591136 -274714846135514
-731587801794452 322358190807030
1003933858132914 110307639653931
-832428754488427 333464016978734
713198011619693 174570579019173
555104064159120 185302178135170
682428825891753 107223095710735
281366363827975 237613761217585
791068073635275 160895679937226
-798479853258914 329752500556391
596663782144215 179387082643076
994752035185284 112467763227856
-756484710969233 325121952686379
-927836895951733 342557438215563
1047185225919482 99652395812466
274143902700781 -261482367578953
-832428661556182 333463988484185
944782487260218 132015980362442
555104050469493 185302173155320
-746593516287157 324025333515319
-746593453676434 324025326565537
791067396717211 160894058419879
358307041954528 227805136423123
1058303725374174 96829026857111
1003933533691791 110307846122121
367497801235733 208262690636846
898018243401203 140067184056899
-922318306416905 -384796452856994
-918638201887174 342808857050086
721732597813116 173122088364032
1093834105999110 -108846918961504
-873744669565448 337955973321017
663241166574592 66484270817204
1014898200010810 107677195488596
-918008166297444 341508564499100
-746594309098315 324026961780558
-779640622601539 327681146160484
-779110423082580 326626190058169
1112017669410258 -102495405014882
1112017641043216 -102495415274761
544675763915740 186744522451650
281481144107268 237715781535307
-737946863869717 -368474969865403
-211505065775805 292262160204103
344011349490480 217758576348032
-752603523168236 324693476796229
26 14 0
811414159522975 -178462023571679
1227471751108631 -33789792691087
1227471759630494 -33789777835083
793038446955922 -186081289803532
303762282341379 210025486309550
306068494172108 212240630531027
-1282109776556559 380745301252268
795605100087107 -181494074842978
795444594970961 -181368467832217
-1283882367493660 381742289554311
-1272850602791329 381670438901448
-922928146176441 -384897477725064
-1272391687222966 379302350851411
-547320660449911 324523186586078
795604816245535 -181494154100496
-600515874277526 307467926645828
811414070113220 -178461924456624
793034896778470 -186078196583916
-547320619208044 324523161685295
793042743088614 -186085009729567
-455498085117087 -342547193476779
792987032301024 -186036293559764
-433895503781085 -340240103028020
1232598511068447 -15521119591453
-199385767146562 -317297285260170
-918911364317692 -384492751883273
320003470323619 -161834604444156
320003485817818 -161834601582693
810422330772068 -182589300271057
-1278087567140947 380151074058871
793043793979803 -186085928258056
809865902116502 -182996346678095
795605061212808 -181494082228492
-600495576456627 307488198424712
795444350977367 -181368514298410
795444476409472 -181368490452131
1078674472954422 91800551166393
-584376578837258 -277658747395254
-584376679096268 -277658758650418
-85401014757865 278433822224238
-921149030662867 -384771254522117
1227471018441343 -33792249830139
-922940265309446 -384863278860085
-1283882938653759 381744400365613
-1281789594856838 380673923025133
-1282106730412724 380734044353856
303676952305663 209943808331498
-77176526863483 278799292445691
-915109999141220 -384185086961146
801924509719464 15479126532720
1270307113663798 -24554480943006
1272548749710701 -16755992521210
-1283821124103818 381120219684631
-915092699379786 -384233700841929
1272304852371297 -16783529964470
1080514921292958 91469382016951
17 26 0
797213569273640 -185265421439998
-877026571392280 -380813713280500
797352952810046 -185298827238249
1033705864239858 111326267685771
1033705780289041 111326306074377
450489467298416 -117172058052813
222491999038241 243411351491091
342855707478342 -254589560201185
379033501284322 225450068066484
792575795965960 -181911716417974
1030784118249937 103781980309035
-371130485930342 308822316064231
1271816831050896 -3017389987890
797332945633542 -185294304915112
797333530262503 -185294273126165
414829968267137 -125697641920456
797355544965083 -185299557737820
-397915079767207 -337354012171693
-397915367812985 -337354040256050
814533021656003 -177697844140603
567965509384929 108189581391992
689491332241471 -22364762000836
814531108024392 -177699476594191
797340716836180 -185296033595890
-554216981843214 -351530514408968
614445820822323 192025585475215
1109004046878601 -113535845226068
-371130641786358 308822468793049
797341972887305 -185296406330664
1128798911588491 83863179756029
116013363398263 256664893196934
797351233053989 -185298567323380
1210708014854377 -74259054949169
505235125625206 208179684693226
792576587592424 -181912830769417
633104094800925 189124194428695
-369246412395455 307058760620570
-766933517395894 -371070632994059
633108431700068 189132596310086
797213498990111 -185265386842211
450489237531932 -117172113152721
27 14 0
927952570145548 120449019306047
928121064894763 120554822164592
305901407570047 209669657041073
-116227213851635 245748078723038
-541582282878339 324051737337845
306041439069915 209804621583123
-108435676856040 243995134060579
1272548765477798 -16755899730019
307965793809069 211664885199381
1081944992431562 91483008951704
-51730470029336 236345557030930
926128886431928 120851517465332
8439571147084 -293430769612865
1270398700006436 -24342958785236
-82011538978177 279312399739878
702135528974408 -7124568294040
-21284713873772 -296795932579408
-55728723540223 276511349211433
11 14 0
1103978547729683 91161137944198
1103973046822921 91162824944669
717049142082281 172922336222472
1024655889813871 -130013049843075
1024665343378453 -130010449626418
718147398419832 175363846648665
1021780931721829 -137714632992075
1021741486284755 -137801691034192
1021747744642089 -137800117610463
1024659515722509 -130006106453811
1024666672108502 -130004137970334
1104126668459533 91585441480986
1021749127615454 -137798904612390
1021744146625350 -137795026614975
1104159480388576 91686285913500
717049203732470 172921174748960
1021745496525736 -137789918366408
1021752647398237 -137788120398783
1098394164110229 75021054831049
1098403496118198 75017911604527
1104152474465986 91686858256262
718151012421116 175371213645912
718125071904231 175314939367393
1024659951267105 -130005813725564
1024666380659604 -130004045211111
510677500767594 -228777992749464
1021751616194540 -137788292518574
510690114350135 -228771558083690
718140962247410 175372900608020
717989122357223 175013748905122
717981590602538 175015014140511
718138675628838 175368866907236
718125878073352 175338357836852
23 26 0
961303389972793 126045184784578
-304404493981156 270673849729632
-1146185781647625 369680832036230
-315733737813730 272118213678442
543494685839046 192744847327814
224383130493612 -267655803921199
622718533585110 87048764108148
-535516257518310 -272142067215528
359174273465220 -138381384175307
-931877677993342 344236832952355
-931877706862446 344236860392368
-324624000266278 273277308008116
-560705907049703 -275001971639251
-560705985901948 -275001980547939
-560705893576841 -275001983833760
-560705979205871 -275001993508114
-1145936416007922 368809070515700
-560714316344308 -274991455659196
-560714251780070 -274991543089035
629521058940588 83997591307111
-560714297260074 -274991608277632
-560714227685569 -274991600400823
-315760223587386 272139010655246
-315733838155726 272118226654598
-315733787297190 272118220110088
1001315741717821 110921815723016
430905294990179 207874597472611
1256886272176422 -43230050608416
380657065894244 190211702239375
380657098271967 190211694770988
-1143992737701241 369766445801037
961303368426139 126045191309558
961303338899352 126045198106937
-560714239022846 -274991601680418
-560714285928440 -274991606990788
-432916454280125 -260173577435709
-18028635373761 -297909889787862
1141814330558529 -90967824641891
-535516200847199 -272142179272827
1141821150873083 -90947024363648
-878395726189809 338459798734574
461672135349482 203878711540384
-560706001660111 -275001982305386
-560705891325565 -275001969839844
-1145932895854805 368796404354012
472587794309155 202436415576016
-83305318413206 279604123854642
-914960495037841 342410114339600
472587690393564 202436428461071
-903870816029235 -383189487501977
1141814388715421 -90967800396516
-931877688307446 344236894801872
1135970708321674 -93358883121947
-931877706925332 344236897822038
-925427124128735 -385062738026723
382091497165229 189881068803750
621070440729755 87769487336351
621070432151094 87769491069996
1256886316160693 -43230005970227
1256886281371890 -43230040771876
16 26 0
-835932543585412 333847637745289
-1127207909603881 366026827803384
1237950965647398 35239679443716
271918444285904 237301077204497
627947576346687 189878620082907
-802002647632294 330138927920122
-347974970464825 276236604173693
-269732512381822 -323502340869150
1272575430507812 -10830603448666
-509630184358708 296820981761287
-75329744781993 239199837322312
580841640789208 102858943204524
580841806503377 102858883254513
581197043975848 103491969257120
-1242744698180371 375629219535490
623351412669168 181117713967700
623351149684141 181117753594474
615195079988090 89442949398075
-194536478087367 -230078736914671
1021313532625089 106116094279567
488403413487194 132389495917760
-194535779098332 -230078624921737
862794365488399 -168029528086013
97584321360924 259920146467391
331036774629578 -256130216232844
488402952717968 132389590584766
627974917134615 189931254025193
314985621765268 173140051090138
740470227558876 -191517217284723
312391121386853 207156186345703
-723302447035164 320495038035767
-494003581180756 320331627575650
1212140083002484 -51070506137764
-143410702208311 286151026590192
817482087168154 142878659510334
1116045636328320 -111170748993804
23 14 0
-436091056560146 -260551882945162
341919968722952 -157743112998456
-535518243316134 -272139713759033
-510258339661708 -269241323715816
-1282943749442860 381169851836882
-931876631692531 344234761461542
-1255844783697144 377178842617902
-1255844753416414 377178838995601
-891252323494702 338671623676241
-920149473229440 342971967699469
-277090133969714 267100127483519
-78839115860623 278975832088997
612496492758534 130986188791985
451481820514461 -135617324405919
987086556261757 114258364507906
678489945459124 108717261592676
-891252311039462 338671630105908
678489864421807 108717293608496
-535518249458385 -272139714459947
-927003696883790 343709300310896
-927003623109403 343709292354813
648011587343290 119559469523270
-858679198975564 336321850959604
-436117986766073 -260524377641382
-578838271406078 -277036567610170
-510273187468127 -269223897495800
-510256737739135 -269243201981041
-856892877563063 336127852749149
1017227797638758 107111991680440
-861557295892498 336634296121245
400743789968934 -146236954401063
-864562529122835 336960406781953
975474882125879 116913119930013
975474837123215 116913130146942
993631607685024 112729864677595
-861557324948765 336634297847404
1256878560321986 -43256673676178
1141819786105436 -90951316473539
413609895062094 -143613770439672
-861557290983710 336634294171762
-861557308774461 336634296649130
987086642193741 114258543870512
-912349361400082 342130193984908
-535518614890131 -272139234704029
341923921986088 -157738777195842
-505876625343409 -268715616417617
438560196270395 -138387366878432
341923888108713 -157738893358599
341923809641364 -157738908193124
-861557326193204 336634292454108
-454230544636329 -262703143924852
-578832236739112 -277044233684422
-906303674786706 -383382604822714
341920077638508 -157742985819286
-562053356136923 -275143011764988
-562053392842228 -275143015918330
-861557280823709 336634261365745
446454049721865 -136703206787163
446454057153902 -136703205187824
-856892812682680 336127801262091
-531869039023995 323112600559236
385928117445647 -149213443933480
-858679205113822 336321850759176
-324612988499955 273268397004328
-357354448717794 307208333079373
-510271495099930 -269225893361755
446458275714418 -136697212544349
446458285198911 -136697210503043
1018518078987926 106798379309586
448940138602654 -136166963968865
-578838312419231 -277036574104130
678484759369347 108706489863366
678484855573740 108706453720156
288265509372247 -167604134183280
408537425385274 -144654480866224
-914961370403403 342412103818419
-914961457062277 342412113170557
975474808370122 116913041898361
-494139619164860 -267354219498979
-494139625830889 -267354220274072
-914961382389802 342412105591620
-914961445563780 342412112409291
-861557289292807 336634295406914
-567061794246772 -275709198712897
-545688294020475 -273285404888316
-568220997298258 -275851223914913
-573437479578408 -276438260535398
338786221322243 -158331141699388
-922855336639608 -384844769840285
-913250701172348 -384017379834847
-561673315230648 -275112717406788
680089792763677 108113209951144
-922835441534644 -384900625342412
-922835537680389 -384900633124586
-550073914297065 324781459533628
680089801999576 108113261857079
-864038876887078 336903559688688
-1282602679320408 381053679689780
-537694556679062 -272377033181218
-923458801544820 -384950927599789
795033588030788 -4609120023707
-568229054181496 -275841104702933
-923458803036458 -384950927732090
-536357543461223 -272221009537769
-573437354949906 -276438411106320
-573916428117387 -276492094694093
20 26 0
427152859905768 201766386485905
-756485579543772 325123623750904
-60030626263932 276299412210880
-78111620094226 278235794088852
614290749379360 90664818455548
-335390161993490 -248282040165242
356495148697615 195792479935210
461124945865027 203950672006238
1144437698197921 -101680612390878
1144437584996986 -101680652218009
563476963722309 199473160126306
-43214834872303 275318306688650
362867107439634 -137548238577278
898018037728236 140066073101538
910188290760235 139642542923472
-716355248700722 320656410041388
1152416375315288 -98828424147915
-34313937517601 -207540648361410
30 14 0
452051570888744 215620712387444
-990653748410188 360272135456365
-22591992304015 -296942939988379
-22511941913772 -296937467061842
452051859690454 215621779964385
452038314967027 215571134114020
454631459040132 215261466896011
-985738598356844 359877105472077
-985738680768342 359877111578353
454396157220377 215073332687021
-985738590892892 359877104319130
-985738685064776 359877111296791
-22595192606959 -296943158434410
-990653817837812 360272108358051
-990709647025900 360246980512186
22 26 0
360679213355041 -138024104202798
425005755459954 173879805897560
655731446344562 184038610692527
-377906096352777 280024877465518
-559921305385899 -274913313066960
-559921384404424 -274913321997391
459919495792927 204118076286091
-301951547959701 270339656414627
459913254075156 204109859231092
-559928979159972 -274903949449371
547416704425679 192192004631255
704476204110728 1069233826588
-559920254286240 -274914639555152
-559920309101168 -274914645751628
-1053203137645159 366402819104996
385123516044255 189181689049008
459919444859660 204118042366561
-559929847076215 -274902785500885
-559920385663354 -274914564263264
-559920310346609 -274914555749289
-899959536793440 340790368507340
1272004466656980 -17632999084038
-930786247607954 344119194983926
-1053203103380160 366402821493888
799322790274945 159378556874400
843301515026119 151063879465512
1017568558464472 110683050484533
1017568597099266 110683040249664
381051044349496 190120993636471
1140950819298053 -91309420863753
-559929863894359 -274902649342240
484278212707646 200886426057517
305782428107852 210006644522040
307420628776734 211588331562908
-368622134146921 278860567963575
1129730562065146 -95830901610244
843300936508700 151062184385651
-320989864172804 272794394905759
-1228249976387529 374090091989789
-899960145073732 340791619677997
1013141146466034 108101837602778
484278195182738 200886464000473
-397041693542068 282410071481060
21 14 0
679850552833883 108203782941358
670002664004509 181731596260569
670002655309869 181731597674685
772661605108665 164226623956116
-423592098816319 286394484293474
661574625205221 114885513874298
798657485212852 159502965686872
-913785841822461 342285257081762
296839376734076 234901508747370
-864166678745244 336915681130261
792439265574101 160643149789892
772660949449087 164225009102590
-810336551815487 331050404316254
-825558259924621 332714423805388
296837737333189 234899977263532
-699286333605699 318743209334202
-699286310584568 318743206748037
-1260503005342357 377742863818739
221379993622921 -268179673718949
-915716096923932 -384283407049358
-845296459251557 334865530439347
749572828710297 168315904713437
1101705043210139 -106148694164714
-882638515907834 338919159558304
-333001803040460 274341518411965
462693312244329 197489894810636
398778585068862 204988279574551
896464437163123 140390670572078
-1282826554482690 381601331464258
936004582219169 131926899604010
-343132755304993 -249247991468899
595952548725415 193413719287402
1046052672457674 99950127707727
1046052685314421 99950124449190
920997346334067 127502375516789
670003414606712 181733138704392
670003405537331 181733140179454
-810336516152923 331050383354355
543534135099532 201288504540446
1067594016431066 94461831737202
-781803757056955 327917780464767
286167210244923 -167978980519938
286167293401949 -167978965679740
286169833666052 -167976431647990
306271648899122 211346406058215
1146233313399819 -89095030433472
1146233362841603 -89095009296523
1067593896645450 94461534218717
1073549264808167 92978951647585
329901393825052 -159996931854803
983256630854467 115141531376278
-561370935036428 -275078428226945
896464314582141 140390715981542
660056844292812 183342339455726
305386480515372 210493937616709
344012058126080 217758493415731
664971587824489 182549775473611
-871606980120612 337722505814942
1040887000474418 101255346539878
1040887007724042 101255344714031
543533203866602 201286984177286
-443034239359489 288779570827069
-882637610087182 338917243647416
-882637762877938 338917260185270
535386716891711 188015110323842
-256028102576274 296746728203586
-256028427886171 296746760715675
-812683678334721 331308962436630
-343133078300228 -249247990252638
286169961004182 -167976302731667
792439909974958 160644792044934
1088627718134086 -110580018000699
798656847846347 159501318675269
798657468086159 159502968844016
286167540254740 -167978762732973
286167384377605 -167978790550577
986841103382297 114315207869305
951425259356346 128484284297089
581440415658402 195624147036153
-781803791654626 327917784903666
-810337352116292 331052096888476
595953390211713 193415237940215
-871607026044378 337722492173145
-965699371972903 347883272166351
661568125082877 114872182076947
-172005310040663 288832633790436
-913785804394199 342285256856702
252197041159743 -264289737823550
586223199876625 194899985567475
206891654393604 -269988092965800
1061713287211998 -119106432090720
1079102612705861 91734766413473
759750381495154 166523441275463
759750374050136 166523442592142
340068007028480 -158091826033769
-443035507003723 288780996219193
872550980523465 145283444360826
-577976487123331 -276948235553679
454037794465209 198557082265546
-362810118031506 278119091476821
-362814093085237 278122720125486
905481060508800 138501631849204
157627583276386 -276044712318523
264024624221094 -171886981612619
-1214302609528044 372542637285170
281620552721355 -260518719323785
-533334013469964 -271877799599216
-1282425221469928 381657308417797
-564499410431036 -275431775896362
1122256914786070 -98716357092003
-576477823199002 -276780005535703
299970057144205 -165498693911404
-533334038143803 -271877803709461
-907493105767598 341605975662342
1122256930268963 -98716352181439
12 26 0
-459338563338056 317135435321038
352568088143708 -139691546754271
352574458712642 -139690180988282
-763096004248281 325829372629988
584560189180894 196535254599436
-772230876945913 343818623994632
584579347046606 196569724693306
-772230402779178 343818436030649
576406335680570 182189816935778
576409125024330 182189419856113
214504191044442 -268894061595939
584384940363420 196232569272875
303872179946766 233251225675037
583380641011995 194453618002584
-772227091611715 343818311459663
584556784897387 196535766871571
583383484765653 194454106488384
214505582617613 -268893093127995
15 26 0
-168956402807786 -312955183626648
1270240719769966 1500469365518
-854944311376881 334798436566767
1270250480841550 1534234172385
-279421344651871 299910227941772
636696304646915 186174852079213
653622804062367 72027253064038
1270234319628457 1478225656219
729852319411779 86851499690421
1257526488392344 -42442085073277
-854948218192923 334806564509399
139497575506803 205911315531993
139460083783572 205892965495827
1258066357541648 -40585390342452
1270253785743580 1545613046131
1258066853091036 -40584847306489
1270253612336763 1546056587859
-862748837946093 351290253541388
-166059455761663 -313894471352944
1102984551289370 -115390195884780
1270251560995256 1537933636397
1270148626134265 1180563391022
145285594728768 -279179732196592
1257528087549373 -42437421174682
207310035244637 245257556529524
-355204946946865 307294289443197
-1109404306784268 368292894065128
39289868784058 221821818769973
28 14 0
22638382800174 -291811058071117
-55832859512003 276914732402378
-81999240266001 279707500872594
409057960228408 152511846859308
-35654969070591 -298410322482560
402866306588964 153371114890963
-55833635321534 276914786452174
-81999744112771 279707572868554
-47113360084025 275977626007457
409057959056593 152511863627029
402838356884250 153319172106263
-980384580086132 349432782323063
-980384791558599 349432825649610
302867784472624 210745933347336
302867923766489 210746064363921
19 26 0
524660194216873 122002629018198
942730600677634 -156156819340410
-1034266416141562 365743038756905
737718911310066 172019214054906
942657228811185 -156328841289470
-942571868144270 357679186758747
-958112751781537 345717267708815
726771614072702 173881140999554
917738965380283 -161548542846190
-306759485227812 270978335282207
-306760868864998 270978514080678
621856385941246 87426596113435
1256424970598024 -43706863660536
-744951751007228 342463719081698
1137067076562091 80965671423214
1098461393453603 -107264916463323
985925363846195 114520386763438
1226640475383996 -65248933106595
917738851839446 -161548978230755
767026247437330 164192393795832
978019336182170 116334171718831
31 26 0
717568440095408 172832458497396
718012473363558 173754891355719
-979698039362404 349358716241868
-989773322083025 349079526455081
-989773664661551 349078982941064
-988779719651669 350340080103134
717568411898196 172832390215660
717459625093632 175250025067562
-979753794946345 349397549911292
442465901221140 206385059460651
716530359798382 173031112513294
717551043869318 175467481303373
32 26 0
579182990785411 187646550277310
29 14 0
16217837687055 -294091264059436
931367877540741 131488732553106
921375506236060 133697418566377
-604088283537312 307904232555411
-604088315021589 307904236192089
932083238331175 131329300360969
920653377057409 133855545662352
703537455052840 -4615390123133
-93240967747568 242416547271663
10 26 0
453336185019412 215412354513378
453310957491593 215415828650037
-614068890949672 329521069431949
-614056699966725 329504084193002
453305038698354 215416618104773
453309650235769 215415982805983
12 14 0
584389405839237 196231906699758
538077411116346 117200993781194
211370476040963 -271206418727247
584389062692067 196231948701433
55020747319665 264748286471956
-762574394907756 324813588435039
-762573248140555 324812619962709
249476157605819 185469598239286
339032777513316 167494426709095
11 26 0
718039983860976 175152664792439
718038394816517 175152861004564
718034401777404 175132115917688
718041503813472 175130923206300
29 90 0
929520664287448 135346870171109
-990238670240680 349103752370760
925231052397552 136524870214341
705873762540682 729020225874
922428732715146 133466315623979
922428721162288 133466318161096
926429973105296 120798020213744
-989367718489594 350403544918336
703575289385492 -4528962124437
929443933581139 135336752492091
931654258714920 134889629072068
931654183509094 134889645218161
930175723033052 135466334130508
930175503923124 135466381018285
923268178831632 134707849474597
923268120709462 134707862619565
-989342704402586 350433340825114
427817990411991 179209096594884
794707440483968 -185782934360007
930175558799068 135466369070012
930175667217498 135466345869332
930022322271148 135433294033617
928625176174654 132102534403210
928625226505459 132102523238923
925238037606027 136519074855602
925237905838019 136519102850689
932055308367615 135074819974238
926339987557844 127658634710522
926339946991664 127658643254516
923363122015126 136916951732530
452042423154656 215587478196626
1167648016992526 -79294705343951
406941991447376 152359393094084
930524726184197 133129070153039
-989367610896600 350403565799787
-990258843789823 349066388354755
930198650462868 135471569319613
930198541148795 135471592711470
702071571642131 -5022485844046
-977160131803949 347699414490708
703575233025150 -4529083025909
5506522008096 -293927090168186
920292181019644 133938467541524
924116484981795 121436904198649
1667861873000 -295657103785881
1668061476768 -295657081472590
921821260222692 133603425624783
921821275244024 133603422329393
930198516946451 135471599134964
930329355254572 131724039284060
930329374755027 131724034946338
705892410225727 771767963936
931390986145858 134776630786018
404569023945550 153531362341547
801709537405692 13711613996526
-979110058742886 349296447019511
930198479798492 135471507750022
924094473894823 121434445112249
-993339024799417 360470323453097
452051747254304 215621187902832
-979109954016112 349296404164732
926622477060091 120885930182998
446192295684042 199375049612349
923068401717188 128341090381858
-16057189590399 -297631715256880
-16056990113831 -297631693112634
923715004237813 136412583417396
1167650837232967 -79284448899356
927413678229878 127427273263556
932053733910253 135074063223217
808937428141254 -178936368647752
923312034278923 133272095097214
923312085101650 133272083920146
-977162515033015 347701513303618
-989368556278996 350402496750545
-915762601882254 -384287207754052
-915762592371239 -384287206998891
666848580133756 63020188542324
407637726421108 152846371182351
930200450748820 135472042194872
925237948654329 136519176007897
929519975779344 135346765791888
452051953771438 215621971800588
930175740378286 135466330213509
930175485647366 135466384723894
798128159441639 -181013857839899
925297095017990 136469811543039
925220695141326 136533778442540
-979159017839377 349333340153072
-979162415328440 349335968244384
-915762625546818 -384287102640496
-915762642887989 -384287104016798
-679318771087735 -363707397898235
920878383456437 122003588259854
931385460924232 134774348059111
929222059541120 131966145229885
929222025477943 131966152793683
921823931340255 133599019824638
921823916443402 133599023092953
797860491890746 -180905941246339
930923324588153 131587758746629
930923309731269 131587762054926
-979161792908768 349335466823799
923714750604612 136412918508233
791267379587019 -186399618768120
920856294870616 122015466339082
920856436140163 122015435481918
917984996273814 122768339727359
923359965989589 136921842824213
932300964316085 132741220253119
921823965050536 133598938165709
921823986083215 133598933551209
-558445922096806 -274735340550542
931385155566558 134774215517723
452051433336104 215620741951883
-990258055259064 349068177099792
404409149633629 152984659793854
929507193693610 131935657228555
-993361883037714 360440086581888
-983083634908343 359680100272900
925297012293948 136469878524158
797866824555973 -180908646792599
924447290180607 134450704080819
1023139518460536 -130227074134869
924116822924854 121436902648395
924116692166442 121436931345576
452042454384780 215587473876253
930200977947146 135472164018493
930201148254532 135472127574931
1164780642874583 -80987349423490
811608117379184 -182668837914737
930923507347854 131587848450155
930923488230871 131587852707072
930196972323746 135471234289692
932053721836182 135074065349846
1164912183742144 -80621480405753
918090405731912 122611569005701
924094606157568 121434416128822
925345692520595 136430279839779
-993339115066987 360470259692211
1023137202780603 -130233127003288
923356095542470 136927821046235
-650831685106808 -360531367023935
930021285427390 135432996403842
930928923657817 131590552218969
1167553789322541 -79640370603500
927385522309650 127419970499867
-977160342831050 347699476636542
-977182997204843 347719347406632
-977182814920228 347719328363082
930198726897656 135471553308920
452042411730177 215587478877906
-979158978689514 349333360366912
791273089307472 -186406646174176
929520634055704 135346874317206
404401657413993 152954531553163
407618086215076 152259018328148
451966288858958 215270679223078
794116550172949 -181772403963861
931385760305363 134774455885775
931385864018920 134774433608309
920515622094670 122217679361089
920515510868783 122217703623498
925220558883305 136533911478248
925220350957779 136533940237361
925220603831102 136533886517117
-990478285735401 362400944182119
-990253607563288 349076424077646
-990253448321714 349076407471599
926421319489394 120794145264113
704283659878961 346379714434
404579435427651 153562995586703
-977160356266956 347699478016859
-977160171028673 347699458668099
454375548751633 215057202717846
923714645001453 136412945193896
923714714664230 136412930397636
-977210223979061 347743332107812
-977210380982666 347743348516272
-989342684418194 350433338665168
-979108253808276 349295094530771
-990474289930402 362401772468620
924116040027492 121436809590173
406941652363002 152359155925768
-16059830491619 -297631939780168
-16060008810422 -297631959575604
930021303817974 135432992430263
920838222528438 122025322067493
930080974258867 135445505774559
930080702871225 135445563857710
702070874153853 -5024076198866
-983127576448774 359713066636436
921821277668602 133603421725895
921821257897619 133603426063265
-977240727339806 347769873694914
923359956401376 136921842782226
-990258828166488 349066722871264
930175304413649 135466341067218
930175546708016 135466289218147
1167650874452519 -79284431832304
-983083579605966 359680095427122
1164780623094293 -80987352482488
923307419053337 133277001438865
923307369572608 133277012319962
930526439679578 133129728430408
-915762606915918 -384287208181424
-915762587316173 -384287206625234
1203334018724705 42179572987511
28 45 0
407112323850151 152968710086142
-681135585120416 -363322511859058
-681336836432258 -363890755943286
-681336889227990 -363890760695901
702226598706116 -4725569528190
-79708145626860 279417290018427
-986530052439301 348678749594583
932355994119707 135008509585474
931726525551799 134701246160699
794629896903590 -181523286406331
-79708505057986 279417327636904
-681335951993780 -363888180572937
923371407801849 136485830464639
801670565634528 13319180836601
924846398089754 121133872737005
932291955136178 134975587686066
113970270404652 240550512596386
-81143071272580 279616587616594
-681336149433742 -363888178005668
925918663899001 136374481498010
427707859966454 179336704030410
-23749050426906 -297074913380444
923371846319886 136485365110331
923371554770312 136485794644667
923081798649074 136939888700580
427610898936501 179274316625734
-58693024608148 276981002601896
929497305306388 135611432109552
427590500096494 179261368555422
-648690782081713 -360344884814804
801803181659854 13714424157524
-986530359162831 348678664627318
443515753453255 199697284260592
702191349786261 -4328089293610
26 90 0
924890156242123 134355707309382
305753039890235 211138053915059
1270370302476386 -24334856568751
1269773120025471 -24906994523315
1269773095716063 -24907052181144
929682713852024 131894135356907
929682782856085 131894120029622
798174837838727 -180849887111573
798175282736123 -180849802266106
923128204442948 133312517445245
-1142875357678580 368199560383329
1082489616413878 90787554804580
926340968548890 120940672336814
928381947170379 133421418903637
809027266748557 -178767203991065
809026818244716 -178767290609426
928911452736114 133481188707525
928914451190996 133481717182500
-669210722784233 -362785935096056
928911402998170 133481199554901
925296518059216 134093127919497
918371883090051 122552828861761
-669209255045312 -362785802633371
798170920271646 -180848081897832
798170319454775 -180848196478582
1024962080888860 -129731260174361
809037119951807 -178761380590278
809037760264590 -178761256925045
1272122884279772 -16980788964879
928909359583421 133480859607627
926140272010449 120856102687218
809037930227942 -178760951750655
809038393602102 -178760862257832
926340640586662 120940553173756
798168594216664 -180847191417106
1024959992044020 -129738479467318
798173142142363 -180848926083639
798172507854514 -180849047046839
809033621041873 -178763402115423
809034123872054 -178763305003682
928381983612222 133421390993141
926149625747618 120859968165237
912205365958767 -162716814702572
1024964311019395 -129725590147376
1270363333269308 -24359081281889
923123720392089 133317443817400
923123791538682 133317428176501
930188737487484 131755314825249
928382298225975 133421354408052
1272481225860388 -16991106428529
1024962870243365 -129731051113735
-1283348974668197 381647643598171
1024962736403822 -129729931651888
1024963576785338 -129730786675441
924888209190163 134357106817951
928909132889216 133480909634996
-1283822050735231 381123791908479
928911956991598 133481335903212
926133639703450 120853363936717
1024962198271150 -129729995534046
918362934524286 122564847453098
918374407601959 122549403405625
1272467140060183 -15537204897147
1272481223095594 -16991122122156
444011672342950 199775397368373
-992302928661196 362534536047589
3057590438347 -295326919858344
810027537073714 -178730214177849
928449810708932 132137434060312
1271820751193704 -18524947184562
796805546314181 -181110846475833
928460451022256 132139117682229
1007934977428 -294277011730143
810388017661855 -178500179757517
807566660755591 -179045021026428
847019938987 -294298510621736
810388335653314 -178499970616722
28 90 0
-681135916260270 -363322542127229
932087942238277 131332284885400
-980980471769467 348130527767346
-647811520997423 -360859162807174
923368924613128 136489626765659
923101915587278 136906500006990
-978102887112961 347798084502927
-601883782431688 306829724311120
-989313624057368 348978394667738
-648696402279182 -360341392263153
-980383990485153 349432718585343
-988055806865838 350296509153304
-648704336740469 -360337029127493
-647814868049998 -360857248662456
-647813447736780 -360858032986895
-23791828753107 -297077721527316
-989308786597430 348985101958278
443659231685296 199817797017939
-23639920025662 -297067822660191
-23639397325858 -297067763891751
-989319915864986 348969622575080
-988058346037069 350294537308767
923371759357069 136485470148672
920651541976968 133859798764218
923371492555373 136485812472071
920651542783187 133859800718228
-981057453233244 348168771683758
-681332919355637 -363878788421342
-988058448377913 350294547262008
-596816927972127 306233545014547
930940303361118 133037228903258
-980904082728842 348092239583362
-986532410229920 348677743113257
-681334653526776 -363883901950538
-681334376651102 -363883877029632
-988057250590259 350295351986913
925699644921555 120958963288955
925699589603231 120958975471854
-980386069522407 349434106098631
-647827442524348 -360849760239993
-56688507081906 277006485075549
-647811247396093 -360859325087005
-986420771599090 348729570466821
440458281457285 200054582012011
920653395482460 133855541627378
-988096885999292 350265185474076
923101522929586 136907166250578
-57550631811334 277070085977427
928122338476295 132240346994931
440504725084584 200196908373190
-56687646166037 277006422250343
-978117741538109 347809858977237
932087873878376 131332246013936
918685210784734 122623232915559
918685265167616 122623221089299
924662988018424 133004555332574
-980447373072049 349472430619107
-980943357762702 348112095050972
932087885200288 131332243449476
931731120882134 134703335219037
923371679083206 136485597267116
-604077255263551 307879517500282
-986531642671674 348677997533027
-986532181236910 348677719221268
812509787588706 -178097948842345
-980899564276142 348089948940558
931731437071748 134703487049522
-23749608699780 -297074976145104
929510067682091 135612959902059
918815885808361 122466140803407
918815808742146 122466157578772
931731142261431 134703336260467
929383267845450 135598824265169
288658052291780 -167533780222753
923240187998553 136684694337029
809143579336695 -183070819840106
-603699727037382 307038246474614
-603699606517318 307038232639229
919664638917584 122268438325814
-989294430056022 349005230204440
925148578864587 121210266812838
931940286884872 134801465516150
931373062885508 131491622316934
931373116676038 131491610330934
-595767225619481 306941842515466
-23749217259973 -297074953000763
-980383813654570 349432720148854
-681336081090152 -363888171853775
-978102590841366 347797843221972
-681336884121622 -363890617370605
-980449252863547 349473570722393
929530964548720 135615506873999
443525152647236 199705191810427
931369211553005 131489456826262
443659093505241 199817699600929
-595766640935171 306941147392033
925682171071734 120952833487273
925682235836459 120952819223878
-681132397009764 -363313802748462
-980383728355916 349432689132931
-79097115140297 279157338461908
-986476028385137 348704348342750
-648706482076674 -360335573128624
-648706787233062 -360335601244826
-986501728968529 348692268304143
-988096810123870 350265214130012
-601883815964902 306829729130808
-601883517995443 306829694903815
932357021580760 135008970576681
932356950346722 135008985868411
-988095426101114 350266186915365
-648702361182110 -360337944081478
-648702705225376 -360337975781952
-981059052594612 348169511354882
919645394520329 122285451567329
-980451766136377 349475172429479
-980943945909189 348112341425888
-648696724509724 -360341421948825
440463888484400 200071820719249
930697700334307 131638067746072
925909450571919 121035514900160
925909412432184 121035523296397
919654018662054 122277810232307
-56928073725912 277023947755540
925689560616088 120955403273972
-980447300812760 349472447320264
440463927774849 200072046000632
923050009023719 136993248466933
-988055615654172 350296488490658
-988055432623117 350296514409211
-681336426186315 -363889192856404
-980925650109951 348103100318087
-980451834823668 349475111697550
-681132737341176 -363313855335136
-980943704183816 348112310606097
443506788789987 199689880620685
443506866249517 199689871318133
-989319496797474 348970306167244
-915816689256817 -384291541621711
-681337027879101 -363890772739236
925892916035973 136391179645994
923371791409644 136485383798118
923371688555112 136485405633442
-988057146368239 350295340584193
-980451423487553 349475067840561
-980386191208754 349434119910120
-681332620885320 -363878755931738
-681332877320010 -363878677231065
-986529154378431 348679280405698
931731464586914 134703478938582
1080308493833412 91484495619807
924965910283225 121243060270884
924139068267543 133093994059004
929229961958578 131968317391806
929229907546603 131968329473386
801957189999075 17161444034981
923460217615078 128258922774420
924750432107454 134211667549145
809342444966043 -178702129566872
928846734851153 132049393318922
930090831345770 135447469524520
794116589295464 -181772530310158
925219949216042 136534170164735
925220552522783 136534041998788
924493989416722 133011882631536
924493802740777 133011923764353
809342065887994 -178702252902100
809342329905647 -178702201893350
928855783479007 132051374076082
928855885111449 132051351523610
-979162246337581 349335941132359
928920389537649 132065889367443
925220566878287 136534038949451
925219934853336 136534173216269
918090767180546 122611086835593
924095039753371 121434516421210
798497750782926 -180785739619501
27 90 0
-558503043763302 -274741023514572
-1280616966306298 380861699359276
810037982549501 -178723676551448
807567996709567 -179044606280876
807567509415639 -179044700230987
-80668640610948 279519330048561
-558503046033302 -274741009890107
919255576909417 122357630837687
928534634273428 132151365471330
810368832115158 -178512593867267
1082431588921586 90797069683038
799653043431445 -180563747184049
1272154218074963 -16793137085067
807567856307352 -179044657702552
1270412714436964 -23292361120056
-21283608569740 -296795808017764
1269929551311197 -24530031821856
1269929556406670 -24530019385120
1272340175588120 -15513729504024
1082797909375971 91104589343975
444936417405516 206064842262638
-21259366862978 -296794058497756
924250788641915 133097789093104
1272486988637236 -17077836239508
-21111180441615 -296783368041056
925267116702266 121048405368224
1270412751764201 -23292232179504
925253339102728 121044353697302
922447804732662 127193885082147
796800096639181 -181107755011309
930849043771048 131608388968593
797012413753476 -181226349633520
-1280616964369298 380861708243743
810028250470451 -178729815520032
-21113014319065 -296783503312657
1272154839106835 -16790976100064
1272154836790801 -16790990112383
919085522711730 122536528909194
-21285405059084 -296795926744470
919085632371730 122536273113269
8433705923486 -293431625464014
-558502888166135 -274741139853191
1272066821331892 -17297427018924
1272066817732664 -17297446872916
1082798727280433 91106831767418
799663430586048 -180565791845667
1272067516355679 -17295013932912
921901853763489 133585745943217
-21197957040442 -296789640859770
926006833279501 126433531167770
926007179498994 126433457044627
1080283738829168 91846317041911
-1280616967378213 380861698704205
796805445079148 -181110869949660
796805242029766 -181110908612077
807567013044742 -179045058543904
796799878230280 -181107796643361
796811522271607 -181114389989616
1269822362679433 -25102570093796
924304704621863 133057568204660
1080284102954714 91847340326217
810368871279846 -178512679508285
1272433077721383 -17265549980674
1272433094334773 -17265457566533
1270456036707523 -23528933896253
1272067501415016 -17295061782057
8439037379179 -293430806438293
810388376333096 -178499979353230
-21238806543717 -296792574907005
1080036791837114 91518480277001
928460171342042 132139130508514
922447864892050 127193869691951
1270473056235801 -24084483067758
799663329802431 -180565810924531
1080160932485176 91501573587129
1270411589052355 -24298151538965
810379261695781 -178505882264187
912249768963050 -162707474957844
807562355647150 -179047303717637
1271926060774346 -18028703292084
1080291915384122 91486146104157
1080291912120146 91486146450722
799653020641201 -180563751539313
-986502612350203 348692521257910
926476639743755 127629749481542
704353240366822 67356085592
797505823240666 -180973452349460
427707790835563 179336818611581
922969715365041 128345298147271
702382911363333 -4078803228970
918684804548051 122623700490932
918684926695132 122623673928519
801955729942161 17323579563810
797753595657432 -181085238235660
797752733610529 -181085402476263
7178263033452 -293732912369324
809688575019736 -178636863191446
809687714454686 -178637029520719
797507878781168 -180974481377148
808287241422109 -178906051888353
801954634080563 17320322070875
706030252261294 1651473377715
806783625470699 -179195756468449
925677331464778 120951053679456
24 90 0
-301190408972920 270240415125710
-907411467182171 -383601697013951
1024411647919675 110631784218560
-301190147562360 270240387767226
1024411635995260 110631795210896
-560110498732873 -274923088266826
1123331489747629 -98315702124801
-535063600971155 -272090500187424
-921027012056688 -384671172678778
-921026976844239 -384671169563671
-919470358020061 -384632948206329
-76093806061710 277442495261929
-931613737700909 344208427354005
911045831990118 -162976184234050
-903385077793649 -383261723992241
-1278478298195680 381202194226440
-327866387891326 273692541563828
-327866370725773 273692539367152
1270355744897526 -23445078264322
-907445861859707 -383505793743828
-923701302203623 -384908444438886
913257714081394 -162512845677443
1123331493121490 -98315700850626
-1282569936732178 381726039102694
-1282569927321906 381726039245224
-560525769552085 -274970109227981
-301218569363886 270261388531981
-560109463756681 -274924378567435
-74554869421025 278674518181573
42166897685294 -195920207726450
23 45 0
5226537563821 -293800071352793
-864037993234858 336901700935614
431186506890650 207838444480263
-325551611275164 273388681677061
-536344656705043 -272236677257386
5202158581780 -293803609842257
-325562558804137 273397567802841
-325562658223339 273397580538921
911434084024677 -162895342144383
5340405151618 -293783476566315
-325562649190330 273397576841721
-325562560408415 273397565468329
5302647563521 -293788954992016
1271837861634186 -18446752485007
-534525102851647 -272027950886632
1080255085939557 91572161690225
26 45 0
706446358097315 2478711128618
-97350251135908 243011456669654
-991408085551002 362472202248679
801926235205314 15484253655431
926129444936560 120851639654176
305742410896112 211127817019860
795334429066034 -4133561895645
930182289980993 131752672910391
1272122887480862 -16980770275782
-114768426417088 245539413174932
1269513017410483 -25509683474060
1270370260758422 -24334960078897
912196845734829 -162735493490659
1228835415469966 -29900940799156
1272100403928755 -17109088619192
-1283985875433912 381729953002398
-85223450058475 279807471615051
705863855340617 1144493561332
926129719371631 120851742978056
926351529867453 120945252125854
12 90 0
514461381007800 206635113300690
339518407424031 168020391604422
-669013296910612 335956925912709
-656389366968739 313873116932363
969383430793542 122732368796366
969397348397783 122729049031681
-655872005268655 312969771613995
339499244025958 167995125123762
513310668512510 204858238589432
128114542626271 -181921635532195
128116143960915 -181919841626894
128142403780508 -181915439923242
128138707813867 -181917569038928
-655878903840222 312990836380515
-655884534408395 312991471949080
339517928808963 168019872593356
-669001336685874 335927843752640
-655864774025470 312969610971959
-668993391469896 335909915462003
514575520306793 206811960619064
339519029870172 168020259540265
-655872552078179 312970488843580
128117128303942 -181919442122950
27 45 0
1082676177318050 90761602762325
929331082627147 131941934254359
304903609262573 210668222201872
1272154215161932 -16793154701916
925253153978878 121044394438190
1080160962664683 91501656270225
930849019841960 131608394296010
1269378391226090 -25812534960044
810028447270762 -178729777486867
929338857997133 131944187390303
796070354534623 -2932323078022
797012039923406 -181226314476956
921901889248208 133585736081857
801798046035515 14850454959212
797006268632745 -181223212065076
8409699850854 -293435335704719
-99480472431774 242707255342772
926008412952883 126433709099384
-1206752351921704 371778530268665
701384330557944 -6282372597730
-55945152010240 276686653840938
1272433146110796 -17265316745137
706684371069423 3274730797952
705001532145356 1967186870834
810379441287658 -178505847524763
-57164686745762 277010685327952
-13778364720091 -204399773376784
25 45 0
-922761739277033 -384826831219751
801772574785486 14456877890623
928941854204904 132028395021713
1270447933149190 -23196948643800
926633336329307 127574997894167
922745067625198 128392322839004
910982581717815 -162973820143458
1272143633771219 -16858298982201
1272143629909176 -16858322051239
-562453594936289 -275200873270015
924468369530852 121216983243998
-1058041560621064 366735454461557
1080178870899677 91500501322684
1080384377873881 91796243849453
1166872999512327 -79654524886388
-924149909344948 -384950646031049
30 90 0
1200903415809014 28380339492626
1168011690258953 -79415536087136
1208001436118500 52493727532676
926372967197894 126355111943953
1205203693778588 41244636664561
1205203732729440 41244617096221
449018247005330 205534413867206
-15392798105319 -296131915742973
2571869130300 -294098402963348
-986875983654484 362082952846965
-15312008409888 -296124779851047
1208001402504132 52493547823785
455112714473740 215199131569815
718012508337990 173754889468740
442465880778455 206385012888117
-990185698995164 360236249581799
-2458497528588 -296182707208718
1168011819837984 -79415152249932
-991221738732239 362391685016262
453003263710407 213432916828905
922080918063694 127271992885240
451573355978652 215686510347073
-1212363806980330 378437138013903
1206104413750103 45703926611675
1203333988508716 42179530317050
1207906482103678 52045446901484
1207834394833120 51715335946011
1207984662964986 52413248313553
455112706422854 215199143289748
1205203696767008 41244631882982
1207971820612649 52351891618557
717552787378132 175471600090621
1198942377441735 29360886379939
926374319052242 126355344730578
-12116569459217 -297256109621284
-2010480563786 -296126619012052
1203334027478869 42179626463232
1207971529834113 52350528216083
1163560551027321 -94835523903890
-986861983961692 362077145165611
-986861885875020 362077137566225
718012536389347 173754878973179
1199590095083237 28884584481189
1199590149819949 28884546712043
-15097243209995 -296105722159278
-988747711522436 350371333723778
452983392173268 213418652547978
1168118058450920 -79040982876079
1207835903656508 51722143307576
-988747677568362 350371316800311
1205203703036018 41244647519886
1205203730745656 41244633598981
452983352119268 213418635975338
453002142690928 213432084309071
1164444625920402 -80855431020340
-2580009880318 -296197823362016
-2580123696515 -296197836069478
-991100889851720 362436309988577
455113187865560 215199566893115
-988747870556816 350371308095747
-988747778311456 350371298125916
439725469806745 200151110933479
439725502452091 200151107037492
926372962866500 126355112927239
1154530709222 -295714481420403
-988780834214709 350339006959882
439890745628007 200131383682165
439890763518542 200131381546445
1164317048826994 -81220574036313
1163555713241336 -94852085878431
1208005444303893 52513069794072
926374258561397 126355333070788
443763283524169 206220584705718
-988747741273908 350371265563686
29 45 0
925220146083436 136534127986612
925220356825584 136534083216738
932443506429299 131252937860045
925223089967272 136531728524560
925344874859321 136431038068643
925297127233047 136469854096188
-18299908047105 -296624357425112
404401642759714 152954166526647
919630351272247 122417729414291
-989340949451089 350435444417306
-989341286512396 350435042527843
925297025934552 136469826225324
813132100194096 -177977315568847
704513906101232 509296674284
1167654881630335 -79269879064078
929502454316176 131934168848408
404579479453028 153562932763228
1167550343825439 -79653066963591
704531816044051 550208549622
597537804722901 -72537386013048
922715645670212 136624973668666
-14427107515311 -297517273909434
21 90 0
-655069542390490 -361511526096332
379549006316294 190439510594561
456872523761855 204517764225197
453003080639276 205023965496962
439751005180404 206736092694206
456866162596904 204509581669009
-325895153858547 273432629744266
-922600050070830 -384810838614944
25 90 0
-1282139352976671 380854570297152
-327987063107079 273707984026074
1023856982700920 110775973296968
-681940095264234 -363390838661619
702313673950499 -4556061489360
1082105734722054 91414631975128
-647870090707907 -360269156321089
-555587976774325 -274424330239659
911527709168786 -162859795627811
-1282381514611170 381749940680894
-1282381519480359 381749936642829
-681941856798538 -363396202422046
-1282082934218638 381758059453239
-1283888564033623 381765061719381
-681938983894980 -363387506855560
912279044243930 -162701320225515
912279037061547 -162701321736365
-63240767646784 277467580526242
-1282136661147135 380844622533715
928950341034357 132030389849204
928950499606273 132030354656255
-924126095958545 -385017943659063
-921148434048681 -384772906802334
-681938687735497 -363386489845968
-923581187751167 -384897749233628
912278781286401 -162701869202061
-647877174513379 -360264890759196
704420081358743 249609967435
809026419467814 -178767367631360
798183954365471 -180852869534388
-660064578059116 -361963123030787
1653497458519 -295723202525617
798168924013657 -180847128648341
798183805436156 -180852809963899
-660060024748316 -361963567936779
704645509588903 884170629012
929635487130246 131878296293462
798172231069638 -180849069021939
798173499508916 -180848857930018
809036985322003 -178761406363745
928914956029112 133481607086471
-669234584884706 -362793051454250
801926076250924 15483974407259
22 90 0
390688820281501 187899625687908
-1208737633535939 371903593277558
1125007507596463 -97676636496760
-1203500363285538 371426537603525
-1203499986905062 371427534266873
-535515956858287 -272142130848122
-1208768658231924 371997321873320
22 45 0
430911127753620 207882775151778
910463556050800 -163098022445126
-927004772746787 343711404417761
-1203501513773432 371427752247049
359174227025184 -138381547320205
454222165637521 204855562248012
23 90 0
-864939351857421 337000623296835
-303198059507194 270517733854731
5339458970697 -293783582115718
-303171204856485 270497569454269
1146639726851734 -88928759705554
915164145141712 -162111910294787
-864939510270465 337000963370528
1024027720912863 110731611138631
912347553944616 -162703888862392
380120505131311 190334788312737
912355866837138 -162685651690404
915164341642787 -162111470858711
-295774003971094 269537785961389
-921250149126213 -384781311957796
1146639807085380 -88928525223974
-984107895832252 361320159135281
-1278351766748447 380735826172471
-906754892017918 -383439988111623
-906755016539272 -383439999174216
-906754904168653 -383439989173625
-906755001700705 -383439997792315
-906754908190233 -383439989831317
-906754997469273 -383439997720707
15 45 0
1244903505052676 -53430925623011
14 45 0
600414119555001 194172399972851
-1223127092046594 373458783844673
-296848679654727 -326281934609433
-1223120878533282 373438200722725
21 45 0
1221421595186117 33144393714858
-870802559643961 337637053433401
-540495886624982 -272707260649651
1078929466658343 92371010308084
1078727091052533 91804015312826
-674196393378163 -363247386806424
-886813332282749 338207352910654
-674184059566202 -363234788270345
10 45 0
94877672773235 212800226815527
94854741874273 212804601384223
24 45 0
-1280677993932173 380881400230112
-1146587263158993 369640867332477
-81551381315626 279418052063256
-76055427790741 277437639231333
1270355788901104 -23444961061459
-75282800356584 277340650890954
-297741615267238 269810546453459
-923701240717890 -384908438962944
913257684589190 -162512851871373
-62076573279707 275941320800818
-76056636261546 277437788435752
-925961452039856 -385141403670942
-100211393204800 243424139748358
13 45 0
-720870799684389 -367430659348207
-720867764445994 -367430521336947
-720867587480530 -367430718027525
30 45 0
-991221514416257 362391667678212
448169117679345 205644927297700
1168116719902869 -79045700969117
1207971545881374 52350563411450
11 45 0
710744204365621 -196759903655935
9 33 0
1207593639159362 52538414021478
1161271544948831 -95720628989782
19 90 0
984064272443613 114949452865058
1120771729259907 -99266347981205
10 14 0
94879730671901 212800572539715
94848436740375 212804958857916
94848387005910 212804778771652
20 45 0
936004091069206 131925821684592
19 45 0
1021057921537485 109754549810431
1144483791502744 -101539549135209
12 33 0
486904380580405 165105571986021
-668448212590032 334962586361323
-668816740427701 335601043859076
33 90 0
514307837206326 206656872189980
17 90 0
-1147937255105456 365491056369401
29 190 0
407428692661758 152896266751017
-603031402302943 306974465950958
-603031531151333 306974480747434
1200820444290842 28045722333397
455113583187773 215200325291894
455114177426291 215200243375529
447372708754125 204949040328948
406695014018517 152430211324238
-603369870253567 307797805720708
454767660514637 214884681439839
-595694504371642 306124632767603
-595694762673272 306124662504038
-596454499999746 306998704784866
444341933758047 205341837279063
453866858996132 214104113089540
1168118247449452 -79040822187620
-991034705988618 360268588363176
718012681219310 173754851895093
444615790924589 206110763379522
444615548454142 206110794809763
-1212323246371661 378305392194018
-603370200941080 307798519770074
451492034166767 215473175027409
451491725218012 215473217525278
-602634651547989 306947402953583
451122239369106 214360052411071
-595694566000683 306124640480643
454770711496238 214887209103828
-602634549763108 306947431784869
718012648867932 173754865635652
447372281974201 204949041329451
447372540343495 204949007795511
444615404539410 206110812443228
-618506928562845 329910960786412
-596077922393977 306147097309423
1199595382213164 28898957077665
453866817621100 214104118587472
1168118269585211 -79040793812644
455080288337046 215169061494987
451491995584289 215473177918074
451491762082502 215473210037732
-596453860374706 306997923176618
440593204698336 200042900528659
444341879489203 205342014749865
444341632962621 205342046662651
404781600532182 153482606763064
-13345872131547 -297155407168444
-1210438039560190 372178890016535
444615452284190 206110871339980
444615933958105 206110808892782
-596454500946832 306998704332760
447372627225662 204949002457835
447372207250037 204949056966787
1199595357751000 28898973952167
-596105572814545 306178200742257
-596105525254007 306178192829224
-992105510684031 361926047917253
-992105859990405 361926074282762
451491685908702 215473387746856
451492191235960 215473318235926
447372242110963 204949051987724
447372591448111 204949006646994
451554658538098 215637680521376
451554392239075 215637717155796
407428671181849 152896266070895
447372860984672 204949089730519
444341934002910 205341892917145
26 190 0
-1206543130148167 377982312995808
-13513885961352 -295927041125175
1221463857415277 35061475009793
-595896508386434 306154133212957
-13517254311587 -295927353514820
-595877569810936 306132416284536
-985769509759176 362035343143053
-602843494577900 306970945489318
-602842855070446 306970895124421
-602843415571253 306970959497382
-602835819887805 306952005260487
-602843602121389 306971419477875
-602843040525428 306971354979071
28 190 0
425432586283224 179866554067750
-1201149522607062 371173866148607
-1707898844502 -295859313029296
407638484100875 152847052672355
-1599708043688 -296086790814550
452037804367446 215570818053765
404579343482921 153562162807965
451996012998034 215403838617777
454581167557716 215220502704365
407637905201255 152846651276771
451995828804319 215403944826029
-603264981604170 307019833130620
-609124367470376 329070153316023
406942849486280 152359944839120
-595491719839371 306125556876702
-595492241270020 306125616911118
-595456785796437 306083972904242
-595456177392798 306083902865457
404401726976132 152955388648417
407604115854330 152821755691403
403176024136361 153253559273440
403176151574930 153253529542738
404579582999603 153562929473651
-595448581433287 306074913162468
427817587545397 179208863224961
-985853547575685 361452549739138
794119881765592 -181775967372569
-603264757807029 307019346807404
404569244575405 153532200504425
421001663066503 174769681954013
443348571177828 199844063534932
407636701182576 152845727508561
407636865390852 152845688980024
-610236294651311 330487130098757
-595492700098439 306126111402452
451995816546572 215403863271258
440801129787446 200150256079085
-603618194422716 307849955626204
-603617821284034 307849912519393
-594342843949335 306776813676720
406977575618198 152383022213422
-595456271955632 306083913735527
-595456691173363 306083961995429
407638461784432 152847057058540
440770601441775 200017142451706
428114660549406 179139347507795
-603245065637456 306972393029826
404401512439332 152954227926771
-619606919171655 331311900357338
929354294014526 133384828743644
454636109064088 215264822495981
-593644122368478 305894757405001
439961762848441 200118320373358
454637070956809 215265796699630
-603248144032155 306979725078905
-603247763503222 306979681387925
-601382267324462 306785030424954
408179882516416 152081369335890
408179779646275 152081393533843
-987324427987356 362090189364167
-609137669500078 329087162466708
404401775441897 152955377317983
403196819808922 153294722856680
-603247642207448 306979674040567
404579310708484 153562170159492
404579125271609 153562213450837
406943754203316 152360493603086
427817211999508 179208608397991
-603265292334595 307019385443147
-603264784408423 307019327116595
27 190 0
-981055776589609 348168596468067
926420465180069 127623479676278
-981056036264482 348168623649011
403481146412325 153169202457228
-601888377092010 306843179914714
440504671240515 200196644331470
1208432484982134 52122401977940
-596865660661698 306284188616235
-595746309812234 306916701052327
-604077493657880 307880221282779
1208471221590744 52270789911077
-986423672977599 348729272973864
-986424450831988 348729353993177
-981056347143702 348168686983654
-601878571833657 306814075615688
421444549613549 174669243834927
427680901349389 179319347033530
423979837344745 174110029027010
423979903103862 174109996848283
-603696363074769 307031190697337
925699800360453 120959084877730
-991995975849761 360371185472392
-992028318379158 360344259490155
24 190 0
1221403805628680 35090726806459
1221403868785488 35090946621350
-1283159884936684 381825993900646
-64548494733636 277588797063832
32 190 0
235195505039567 -176859676699822
-668013368010588 334924836965642
-668013395503849 334924835096035
25 190 0
809027665423837 -178767127003167
-660073971136257 -361960054511149
30 190 0
718243680790092 173715638297751
21 120 0
-1208725301307571 371871144097358
"""
    for line in lines.splitlines():
        row = tuple(map(int, line.split()))
        if len(row) == 3:
            n, size, steps = row
        else:
            x, y = row
            yield x/10**15, y/10**15, n, size, steps


def main():
    if not __debug__:
        raise SystemExit("Run without -O. Verification requires assertions.")
    assert np.dtype(np.intp).itemsize == 8
    assert np.finfo(np.float64).nmant == 52
    assert np.nextafter(0.0, 1.0) > 0
    assert Fraction(10, 7) <= Fraction(float(M)) < Fraction(143, 100)
    assert np.all(CELL[:3, 1, 0] > -0.1359) and np.all(CELL[:3, 1, 1] < 0.0459)
    assert np.all(CELL[:3, 1, 0] < CELL[:3, 1, 1])
    assert abs(Fraction(a) - Fraction(7, 5)) < Fraction(2, 10**16)
    assert abs(Fraction(b) - Fraction(3, 10)) < Fraction(2, 10**16)
    lo = lower_bound()
    hi = upper_bound()
    assert Fraction(lo) <= Fraction(hi)
    log("h in [%s, %s]" % (lo, hi))
    print(json.dumps({"interval": [lo, hi]}), flush=True)


if __name__ == "__main__":
    main()
