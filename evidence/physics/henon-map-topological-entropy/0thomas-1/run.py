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
        o = np.argsort(U, kind="stable")
        self.V = V[o]                                                         # U order
        p = np.argsort(self.V, kind="stable")
        self.UV = U[o[p]]                                                     # V order
        self.cu, self.cv = np.bincount(U, minlength=N), np.bincount(V, minlength=N)
        assert len(self.cu) == len(self.cv) == N
        assert (self.cu > 0).all() and (self.cv > 0).all()
        self.su, self.sv = np.cumsum(self.cu) - self.cu, np.cumsum(self.cv) - self.cv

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
                    nt, ns = self.sweep(self.parts(v), tau, sig)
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
    x = np.ones(N)
    for _ in range(200):
        x = np.bincount(U, weight[V] * x[V], N)
        x = x / x.max() + 1e-12
    X = (x * 2 ** 50).astype(np.int64) + 1                                  # = int(t * 2**50) + 1 for each t in x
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
            threshold, gap, steps, future_bins, past_bins, factor = 8e-15, 1.9e-14, 6, 3, 3, 0.82
        g, x, estimate, _ = tighten_paths(g, x, 22, 52)
        loss, share = priority(g, x, estimate)
        take = loss*share > threshold
        x, estimate, share = x[take], estimate[:, take], share[take]
        if stage == 1:
            g, x, estimate, keep = tighten_paths(g, x, 22, 52, parts=5)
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
        key = 2*src + (words[dst] & 1)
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
            k = index.get(x)
            if k is not None:
                return k
            if len(pending) >= limit:
                return singleton(x[0])
            k = n + len(pending)
            index[x] = k
            pending.append(x)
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
            for bit in (0, 1):
                ids = []
                for chart in pending[i]:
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
        dst = table[k].astype(np.int64)
        src = k >> 1
        assert len(dst) and dst.max() < n + i
        say(f'{n+i} symbolic states ({i} nonsingletons), {len(src)} edges before pruning')
        return src, dst, n + i

    def prune(n, src, dst):
        """Remove sinks, then sources. This preserves every cycle."""
        live = np.ones(n, bool)

        def trim(u, v):
            # Remove vertices whose successors all disappeared. Use lists
            # of predecessors so each edge is processed at most once.
            degree = np.bincount(u, minlength=n)
            gone = np.flatnonzero(degree == 0)
            if not len(gone):
                return
            size = np.bincount(v, minlength=n)
            start = np.cumsum(size) - size
            parent = u[np.argsort(v, kind='stable')].astype(np.int32)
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

    Each row contains an initial x and y, a shift count, a proposed
    radius in thousandths and the number of earlier positions to try
    in addition to the last one.
    """
    lines = """1.2725385173763846 -0.016791614137919804 26 310 6
0.0007074959134208827 -0.2943170867695993 27 310 6
0.797143970893424 -0.18104508650224438 29 310 6
-0.061986175639148995 0.2773335396354417 28 310 6
0.9259098072753983 0.12103562505027048 28 310 6
0.9259096888264329 0.12103565112610902 28 310 6
-0.04321214319286499 0.27531813003776 19 310 6
0.5145313784777823 0.20648919228671794 12 310 6
0.36311206578863214 0.1941253491825275 12 310 6
0.36311785042094036 0.1941240082594137 12 310 6
0.5138068872539419 0.20562177188733838 12 310 6
0.9713467575112258 0.12637701448258945 12 310 6
0.9710193336254053 0.1264517165840157 12 310 6
0.9674263635877107 0.11873437372183854 12 310 6
0.9674427721180383 0.11873069619446794 12 310 6
0.9294453962655475 0.13191646042835847 29 310 6
0.9294453383490343 0.13191647329359413 29 310 6
0.8093071420217093 -0.1788648620219583 28 310 6
0.514462873318982 0.2066348170980192 12 310 6
0.380383848150163 0.21421559543164664 12 310 6
0.3803891446379754 0.2142149450495807 12 310 6
-0.013770988486727571 -0.2959509156130381 27 310 6
0.7834027880518236 0.16407387692712844 12 310 6
1.1456975710190787 -0.0893311600127692 23 310 6
0.3803902842523458 0.21422375076365877 12 310 6
0.3803963657095985 0.21422300398856342 12 310 6
0.4397568151582188 0.20674440398551508 21 310 6
0.5143697053622084 0.2065125548563869 12 310 6
-0.669242384684369 -0.36279877646069725 26 310 6
0.7038145482792701 -0.004059751296873668 26 310 6
0.5147431184155966 0.20681639204969612 12 310 6
0.8092959405738691 -0.178871539669338 28 310 6
0.8092968584316289 -0.17887136243916915 28 310 6
0.9196302546111255 0.12241793771206821 29 310 6
0.5142276811090265 0.206532902581621 12 310 6
0.81038193842847 -0.17850409028493158 27 310 6
-0.6564102800966627 0.3138988744688498 12 310 6
-0.6564014458038059 0.31389787009399445 12 310 6
0.14909337357052582 -0.2770797909381207 14 310 6
-0.09472750104198956 -0.21630151007961632 12 310 6
-1.2806775816771594 0.38087950671844567 24 310 6
0.5144643796758105 0.20663444418342208 12 310 6
0.9295106808486812 0.13561282337289174 28 310 6
-0.5598939255248137 0.3246962382954781 12 310 6
1.2694588406157357 -0.022474032491908172 26 310 6
1.1250137376122646 -0.09765807404409264 22 310 6
-0.6669521167025295 -0.3620155689231991 26 310 6
-0.01689862248926052 -0.2976832135290486 28 310 6
-0.6669425707840406 -0.3620137257628522 26 310 6
0.3632274226691542 0.1942487359940309 12 310 6
0.92522152383645 0.1365327498096462 29 310 6
-0.016389005585360092 -0.2974968993440005 28 310 6
-0.986476084468764 0.3487044657501663 28 310 6
-0.3684502669910014 -0.3334995029051764 16 310 6
-1.0560466208810466 0.3664715038004243 23 310 6
0.3885293782734736 0.22397050014871436 12 310 6
0.7996760195448975 -0.18056807803321204 27 310 6
0.7996752260488432 -0.18056822961639918 27 310 6
0.5136518885088394 0.20564412757729864 12 310 6
0.9252967532335935 0.1364699335871491 29 310 6
0.01020717585060225 -0.20076729370584986 25 310 6
-0.9070958293753997 -0.38357535777786095 23 310 6
-0.9070956871311726 -0.3835753459316859 23 310 6
-0.9241505565139067 -0.38494883769429095 25 310 6
0.7977535244245163 -0.18108510362903885 28 310 6
0.35792469568363455 0.18824553339566835 12 310 6
0.7977468440061711 -0.1810823011317952 28 310 6
0.7977459060760476 -0.18108247983213943 28 310 6
-1.28257278651704 0.38173661548309595 24 310 6
-1.2825727973221028 0.3817366146651277 24 310 6
-0.980900135034571 0.34809029713805617 28 310 6
-0.8626999702439314 0.33675829845508237 21 310 6
1.1225277181336126 -0.09860425758975859 22 310 6
-0.9220210318444629 -0.384844987060364 22 310 6
-0.5596119319344677 0.3246877687484972 12 310 6
0.9295312818656675 0.13561527005474275 28 310 6
0.8093071619702796 -0.17886485542647254 28 310 6
-0.07417908318577637 0.27848069312995744 28 310 6
0.9282686478625926 0.13217760119201596 29 310 6
-0.9229980240864809 -0.3849254245433953 24 310 6
-0.6692408152932603 -0.3628001822984665 26 310 6
0.7977470880787354 -0.18108225478716622 28 310 6
-0.6563886348544036 0.3138737318035994 12 310 6
-0.65639505226837 0.31387446133281477 12 310 6
-0.9079570069641677 -0.3835462900237751 24 310 6
0.7947086778338222 -0.18578266915300543 29 310 6
0.486953790684005 0.1651772676634268 12 310 6
-1.2806773712879564 0.38087944411275443 24 310 6
-1.2806775372584462 0.3808794935794352 24 310 6
-0.07496019070575759 0.2773214456607014 27 310 6
0.8786049913747868 0.1309277669558649 12 310 6
0.8088805186962352 -0.1828749993230188 29 310 6
-0.1689574790625741 -0.3129552832211824 14 310 6
0.8086898756055244 -0.17883711840340805 29 310 6
-0.9220216999077135 -0.3848431866040485 22 310 6
0.9280270785147458 0.1322311496868501 28 310 6
-0.6669110622665383 -0.36200901385247086 26 310 6
0.7978600097278129 -0.18090592619668278 29 310 6
0.9284495681688666 0.13213761237401572 27 310 6
-0.9195045457098063 -0.38453679775140587 24 310 6
0.8082384999122679 -0.18329307378477486 29 310 6
0.5145748959313842 0.20680902977817614 12 310 6
0.7981282175328226 -0.1810139651987978 29 310 6
0.9302015517879128 0.1354720808042411 29 310 6
0.9302007531882028 0.1354722516941614 29 310 6
0.9240374909500065 0.12132465931919612 28 310 6
0.7996515735804702 -0.1805640279254744 27 310 6
0.7771740931691219 0.15023621413352364 12 310 6
0.9204863035583499 0.12210202806458861 28 310 6
0.9243107792156192 0.1330532383375502 27 310 6
0.9243103436374926 0.13305333428401386 27 310 6
-0.09472220106907178 -0.2163011965373327 12 310 6
1.1819353020493435 -0.08742561907559665 16 310 6
0.7046034845947657 0.0007535725387395254 29 310 6
-0.9174550096824623 0.34268045630472016 22 310 6
0.9301972464434745 0.1354711752821262 29 310 6
0.0008853831156889203 -0.29429338911463576 27 310 6
0.7996581405319216 -0.1805654846164467 27 310 6
0.7056827761747971 0.0002135734778854478 26 310 6
0.7038160021693523 -0.004056851392038261 26 310 6
0.0010560986035091779 -0.2942705655348937 27 310 6
-0.30317012232092533 0.270496781189524 23 310 6
-0.9162048011482048 0.3425459748334681 21 310 6
-0.0006586466914609983 -0.2957453434714348 28 310 6
-0.5345244283318197 -0.2720289107476505 23 310 6
-0.5345242986825015 -0.2720288959393231 23 310 6
0.37473944561432454 0.2075522628874927 12 310 6
-0.6692274134009019 -0.36279240731282764 26 310 6
0.8824951355420021 0.1453393304628473 12 310 6
1.1413670645405254 -0.09115406891149988 23 310 6
-0.9067532985312192 -0.3834444034458454 24 310 6
-0.9067534373200797 -0.38344441574183924 24 310 6
-0.666926768584635 -0.36201063961367896 26 310 6
0.008389605915154098 -0.2934384384442115 27 310 6
-1.1469142510553128 0.3695923239602699 23 310 6
-1.1469145451874925 0.36959226972714154 23 310 6
-0.00047395684952183855 -0.2957213766925987 28 310 6
0.8092959186897712 -0.1788715506499914 28 310 6
-0.01387312671268204 -0.2959604217090999 27 310 6
0.9258922671270562 0.1363913134062943 28 310 6
-1.1432158110328523 0.3684662927623523 24 310 6
-0.5345248714850497 -0.2720279324424932 23 310 6
-0.8649397018600966 0.33700131875487394 23 310 6
0.005118061570979977 -0.2938158382451462 23 310 6
0.5084170295844652 0.19761009247295933 12 310 6
0.5087336376097699 0.19756680739647706 12 310 6
0.9282744797516519 0.13217833210338562 29 310 6
0.9282746930043351 0.13217828482551444 29 310 6
-0.5607048218460883 -0.2750033171952276 22 310 6
-0.5607049123169918 -0.275003327419115 22 310 6
-0.5345378216167225 -0.2720128419292883 23 310 6
-0.5345374192412721 -0.2720127959062581 23 310 6
0.7978599468100634 -0.18090578266431717 29 310 6
0.7978602356977149 -0.18090572759019938 29 310 6
0.8819176654986998 0.14322166749028192 12 310 6
0.9711925007270762 0.1264176662162924 12 310 6
0.9156393249852885 -0.1619928739001363 22 310 6
0.809295784230614 -0.17887156992098643 28 310 6
-0.9079569542104167 -0.38354630369499276 24 310 6
0.9300225906988465 0.1354332365816463 29 310 6
0.4836542184716233 0.16034444860232283 12 310 6
0.9293711088615606 0.1355973552761697 28 310 6
0.706045705858853 0.0016868693543315323 28 310 6
0.9280271166254683 0.13223121530711313 28 310 6
0.964088750455719 0.11234547482787942 12 310 6
0.9644452777681967 0.11226131469688122 12 310 6
0.9699372037500387 0.12423364530381227 12 310 6
0.9702703443883012 0.12415590302065012 12 310 6
0.6167206490985795 0.08963952695806514 19 310 6
-0.9914046548555748 0.36247377762270633 26 310 6
-1.0560822910450707 0.3666029456601102 23 310 6
-0.6478275585421716 -0.36084967883498614 28 310 6
0.8096846612565055 -0.17863887201734835 28 310 6
0.8096855815255001 -0.17863869415071593 28 310 6
0.9709981480653925 0.12640822096959214 12 310 6
0.9713256799394916 0.12633347053191707 12 310 6
1.121901590471876 -0.09884121587394278 22 310 6
-0.6558750868244559 0.3129842789222234 12 310 6
0.7996594633173446 -0.1805652362287309 27 310 6
0.7996608971068253 -0.18056496232718772 27 310 6
0.7975089654801247 -0.18097427429191346 28 310 6
0.9300904603175014 0.13544754893282016 29 310 6
0.9300902417409638 0.13544759571272252 29 310 6
0.5146123118158611 0.20661324862115243 12 310 6
0.9280273268619168 0.13223116858507017 28 310 6
1.272214452372755 -0.016416937863890053 26 310 6
1.2722144611797843 -0.01641688047739647 26 310 6
-0.9791080742306778 0.34929507516120323 29 310 6
-0.979108619856926 0.3492951340188899 29 310 6
-0.9930336639633008 0.3625310803442934 23 310 6
0.9640221334658575 0.1122108169095885 12 310 6
0.9643785872723916 0.11212660161758353 12 310 6
0.8075547839819186 -0.17905133486979863 27 310 6
0.38852880569985554 0.2239708018597656 12 310 6
0.8824805571609563 0.14534721935237496 12 310 6
0.3632229856645891 0.19425016320168656 12 310 6
-0.9230253252371046 -0.38484849197357923 24 310 6
-0.9230253388890807 -0.38484849318702746 24 310 6
0.9711794238630672 0.1264223860172503 12 310 6
0.9711933321242131 0.1264192129499548 12 310 6
-0.6669640180865513 -0.3620208214653258 26 310 6
0.48365573373925597 0.16034618503823955 12 310 6
-0.9079219107258895 -0.3836441656407484 24 310 6
-0.6692464589055447 -0.3628003784573866 26 310 6
0.003940778186910249 -0.2952278628671631 24 310 6
-0.8114586004254166 0.33117322979031144 16 310 6
0.3872204489206983 0.2223962546010245 12 310 6
0.36320584071058787 0.19422389757370842 12 310 6
-0.013876261914061206 -0.2972143481294838 28 310 6
-0.6670067913360938 -0.36202888892361623 26 310 6
0.7946321762889793 -0.18573664285983751 29 310 6
0.7038148486596586 -0.004059024087642482 26 310 6
-0.6669299798085114 -0.36201074200032174 26 310 6
0.514441444644027 0.20686368041176836 12 310 6
0.9710228230538693 0.12645801172471394 12 310 6
0.971349470524501 0.1263834894923754 12 310 6
0.9301973621243151 0.13547115208408336 29 310 6
0.8089259498958739 -0.1789429660725168 29 310 6
-0.560168667304532 0.32472083876854013 12 310 6
0.80969109653022 -0.17863491966911635 28 310 6
0.48365451447671776 0.1603465098635596 12 310 6
0.3884913868628293 0.22416882008912956 12 310 6
0.7978599674954612 -0.1809057787208124 29 310 6
0.7978602149999173 -0.1809057315360695 29 310 6
0.8089259489752165 -0.1789429744808985 29 310 6
0.0009681436757407499 -0.2942823428179156 27 310 6
0.9708194663943511 0.12604142520093536 12 310 6
0.9711479010488326 0.12596634176004867 12 310 6
-0.8868138275051257 0.3382075709904851 21 310 6
0.8824579077696265 0.14535175817700574 12 310 6
0.9712157184206353 0.12610379890909892 12 310 6
0.9708853719126669 0.1261792641792436 12 310 6
-0.9194700181674277 -0.3846339338360408 24 310 6
-0.07409691892451357 0.2772283986968398 28 310 6
0.3897287442235694 0.1881212450327566 23 310 6
1.2320731229394548 -0.021646788996172082 27 310 6
-1.283121021336738 0.38168230670496284 25 310 6
-1.283121036762267 0.38168230469333975 25 310 6
0.37459862863237253 0.20739214444252665 12 310 6
-0.6692220806710022 -0.36278706010879885 26 310 6
-0.9893408657365877 0.3504349970462963 29 310 6
-0.9893414616202776 0.35043506145359477 29 310 6
-0.8965139115131813 0.3403900701596285 12 310 6
-0.8972530748071353 0.3404699242196432 12 310 6
0.5143803826633463 0.20650806059639995 12 310 6
0.9186848432085721 0.1226236923853179 28 310 6
0.9186848874456054 0.12262368276542107 28 310 6
1.1413670014111128 -0.0911542810815941 23 310 6
-0.0017160542956391046 -0.2958603383219714 29 310 6
0.3632275468620865 0.19424966308466404 12 310 6
0.36322274440525887 0.1942507827785676 12 310 6
1.1250075693169672 -0.09767645642324001 22 310 6
-0.6669368193290378 -0.36201158057932875 26 310 6
0.3886579773002017 0.22412698068499287 12 310 6
0.3886527407070524 0.22412767442773665 12 310 6
0.9295313991155291 0.13561537482160094 28 310 6
0.703817232347854 -0.0040542747610665215 26 310 6
0.8823989694936374 0.14494339394022623 12 310 6
0.7996581649160188 -0.18056544550115436 27 310 6
-0.5583599483369968 -0.27472488493960034 28 310 6
-0.5583599040103877 -0.27472487991671735 28 310 6
0.0020282386297364504 -0.2954452397610134 28 310 6
-0.01652834737949035 -0.29750883950253365 28 310 6
-0.5333233924491867 -0.2718915930141863 21 310 6
0.9294446458898028 0.1353365996160536 29 310 6
-1.2818195295774684 0.380784507220708 25 310 6
0.7989347946113923 -0.18070489600387324 28 310 6
1.199714425444031 0.02921920456408358 30 310 6
-0.013682520010137367 -0.2971963273255353 28 310 6
0.44046126155911336 0.2000632433797299 28 310 6
-0.660075136590318 -0.3619600718026491 26 310 6
0.7834005147185112 0.16406813208270746 12 310 6
0.9243084103739346 0.13305476146715486 27 310 6
0.4435155700367932 0.1996973062454145 28 310 6
0.5133120229333444 0.20485803185587062 12 310 6
1.2100698771546083 -0.07428165031241796 19 310 6
0.7038156013802584 -0.004057655679548837 26 310 6
0.5138075850469721 0.20562280494869217 12 310 6
0.3745944958131589 0.2073812117718886 12 310 6
0.3006049013188441 -0.2579077183401495 16 310 6
0.9282804409180354 0.132179034591577 29 310 6
0.9282802538441849 0.13217907606441096 29 310 6
-0.534524149691237 -0.2720288916833895 23 310 6
-0.5345245580783029 -0.2720289383287164 23 310 6
-0.9857380621293356 0.35987699135967294 29 310 6
-0.5355166100864126 -0.27214116614310796 22 310 6
-0.01651963191785235 -0.2975080243803792 28 310 6
-0.9916937567290274 0.36031855329543505 29 310 6
0.3632052488048802 0.19422355253206927 12 310 6
0.3057858794070482 0.21115135905348315 28 310 6
0.010136549895384797 -0.20077632124575143 25 310 6
-0.6630570220470965 -0.3616553811143779 26 310 6
0.8082257094131107 -0.18330112275486862 29 310 6
-0.66004249866872 -0.3619660094979465 26 310 6
0.9260078317521261 0.12643380409490004 27 310 6
0.9260091485431776 0.1264335221808189 27 310 6
0.37459297459816987 0.20738695414527966 12 310 6
0.37459809574523384 0.2073864378293595 12 310 6
-0.6600331921666508 -0.3619674297210223 26 310 6
0.691840025275659 0.04483451199111004 13 310 6
0.5143805679121454 0.20650835949484864 12 310 6
-0.6793133352706681 -0.36369688360231495 29 310 6
0.9188292639533866 0.12245042837155952 28 310 6
0.9188294057040202 0.12245039751407583 28 310 6
-0.6564100905842661 0.31389805258913733 12 310 6
-0.656400645933793 0.31389697882834483 12 310 6
0.3745890363492686 0.20738176231453265 12 310 6
1.1199178401872734 -0.09960279938755955 15 310 6
0.6834004047010145 0.10685087774292243 22 310 6
0.5133123922198506 0.20485980060692147 12 310 6
-1.2782357830979336 0.3806975750462797 25 310 6
-1.2782358366884448 0.38069759203116144 25 310 6
0.9259184320868357 0.13637453107736813 28 310 6
0.8089267538753083 -0.17894255015830474 29 310 6
-0.6670068837368293 -0.36202879498175217 26 310 6
0.9293525942019351 0.13338418015232284 29 310 6
-0.07578911015384876 0.27880562383903873 28 310 6
0.9231120114556892 0.12831552424796963 29 310 6
-0.09472795089767927 -0.21630025565064964 12 310 6
0.8087029617443326 -0.17882985211191488 29 310 6
-0.5376948819516042 -0.2723770705811316 23 310 6
0.9711935686057375 0.12641935871651552 12 310 6
0.9711793619518039 0.1264225998563711 12 310 6
0.9253444599668742 0.1364311665791141 29 310 6
-0.923454486390216 -0.384962911922394 23 310 6
-0.923454550233344 -0.3849629171611289 23 310 6
0.9280399384553841 0.13223234153868454 28 310 6
0.38779818218549045 0.2230868015264036 12 310 6
0.38779194910493603 0.22308763224246114 12 310 6
0.9711935902465816 0.12641815160119077 12 310 6
0.9711782892172449 0.1264216424388721 12 310 6
1.2696511338440732 -0.025497329386466205 27 310 6
1.123331426451873 -0.09831589271663545 24 310 6
-0.6600377365368126 -0.3619679957747682 26 310 6
0.7977539643491858 -0.18108527800104904 28 310 6
-0.6811313085516453 -0.3633108408411385 28 310 6
-0.6811316302507505 -0.36331087023960745 28 310 6
0.9239976043442594 0.12132045479565434 28 310 6
0.9701103724324767 0.12419115691494623 12 310 6
0.9700957528147791 0.1241945686177656 12 310 6
0.5143819581413897 0.20651079131379516 12 310 6
0.9585652605008614 -0.14677121914966682 12 310 6
0.706158463481671 0.0015605288616267522 22 310 6
1.0282062002930188 0.10782559305074887 20 310 6
0.9295310018008972 0.13561545973585512 28 310 6
-0.07341720107845663 0.23954854384529436 28 310 6
-0.0742064936761496 0.2784840382976838 28 310 6
-0.07564605277257191 0.27902692677297924 28 310 6
-1.2820853575158861 0.3817670344164476 25 310 6
0.43975065264868374 0.20673616309386156 21 310 6
-0.013776033399424932 -0.295951464102973 27 310 6
0.797746959708671 -0.18108227924651182 28 310 6
1.080414535732721 0.09178222963520176 28 310 6
0.7975108549719543 -0.18097518669507145 28 310 6
0.7975067754745352 -0.18097325403280362 28 310 6
0.9204993708358328 0.12222826544015031 29 310 6
0.7028911958597106 -0.005525642839277988 28 310 6
0.7045861552659628 0.00071398225152255 29 310 6
0.9253446591143348 0.1364310839317359 29 310 6
0.7043523014465617 6.52007290352151e-05 28 310 6
0.010146129182440579 -0.2007751131424397 25 310 6
-0.0739601628149954 0.2771993289366412 27 310 6
-0.078729040818014 0.2777099196285777 27 310 6
-0.07213730656462275 0.23936014010215517 28 310 6
-0.5776210083986238 -0.2768996414166146 23 310 6
-0.9229987080913444 -0.3849234895469674 24 310 6
0.9244437204512785 0.13445343711546448 29 310 6
0.9695726741346755 0.12272019217005811 12 310 6
0.9692364911754747 0.12280033528269736 12 310 6
-1.1465874889910677 0.3696412831704531 24 310 6
0.3797582169666344 0.21346730112513798 12 310 6
0.9676058815117629 0.11869218075447704 12 310 6
0.7046021986616183 0.0007506416161966571 29 310 6
-0.980996508023502 0.3481389344091085 28 310 6
0.43136145155222405 -0.12195628698114197 16 310 6
0.9247363506042937 0.1329584715396906 28 310 6
-0.008675169252922672 -0.20371361022128884 28 310 6
0.3395237100288838 0.16801864592108365 12 310 6
0.9253033547911647 0.1364644640643961 29 310 6
0.38851530637203746 0.22395378502527544 12 310 6
0.9711584867611699 0.1263452973805069 12 310 6
0.9711426970068797 0.1263489015914391 12 310 6
0.5139570185422536 0.20560008880619365 12 310 6
0.5136513380100758 0.20564420701963734 12 310 6
0.8075537567196803 -0.1790515609013901 27 310 6
0.44350633028018427 0.19968943621633903 28 310 6
0.4435062767428566 0.19968944264584917 28 310 6
0.809014907450394 -0.17877436483188178 26 310 6
0.8090138180209372 -0.17877457522171913 26 310 6
0.12778170586570234 -0.18208453686639645 12 310 6
0.924446672248076 0.1344508357702467 29 310 6
0.60769494765195 0.09338131932205013 12 310 6
-0.8965358818755987 -0.38270806392311885 16 310 6
0.9305230620935493 0.13312848247798895 29 310 6
1.1250139392470815 -0.09765748469031356 22 310 6
0.9244041154876552 0.12137383451746157 28 310 6
0.9244044763558267 0.12137375527993433 28 310 6
-0.9809010773524006 0.3480911904101494 28 310 6
0.8075589203964767 -0.17904924976921635 27 310 6
1.2703631993055304 -0.024359507247294344 26 310 6
0.9319787393180121 0.13481995024292986 28 310 6
-0.6692416360634558 -0.3627977618318789 26 310 6
-0.09491431942915493 -0.21625830070212612 12 310 6
-0.5609041536878392 -0.27502498959546096 24 310 6
-0.058124120513897946 0.27711354596653504 28 310 6
-0.013691993389509525 -0.29594364445824184 27 310 6
0.9695716511934288 0.12272351895791553 12 310 6
0.9692402177831718 0.12280252432343527 12 310 6
-0.0019357566148997221 -0.29588808426456525 29 310 6
0.8086900365125712 -0.17883700283681334 29 310 6
0.7984947497059093 -0.18078471153087594 29 310 6
0.1277892437063176 -0.18208404959963284 12 310 6
-1.2806773569226055 0.3808794354937912 24 310 6
-0.07274917165923048 0.23945056307537316 25 310 6
-0.6669520647429572 -0.3620186895661709 26 310 6
0.8819768184191796 0.14337186236833743 12 310 6
0.8819671747323193 0.14337382852174857 12 310 6
-0.6669787356540524 -0.36202115476982644 26 310 6
0.5082562270135522 0.19683684284885647 12 310 6
1.1426964066880283 -0.09058114807793981 20 310 6
-0.6600489118502669 -0.36196657152108286 26 310 6
0.6191646322637862 -0.2152873383126785 12 310 6
0.6172991783101517 -0.21557801559792453 12 310 6
0.6189973270910396 -0.21505097721367503 12 310 6
0.9289268403972778 0.13330243599818636 29 310 6
1.270852593080203 -0.022428820837526908 27 310 6
-0.6630425625502616 -0.36165410145080157 26 310 6
-0.5613800744298639 -0.2750668443000678 20 310 6
0.8093376471356146 -0.17870479993505958 29 310 6
0.8093381680410289 -0.17870469929650504 29 310 6
-0.3028079260967908 -0.24414410221677002 14 310 6
0.3579213010472339 0.1882490782052817 12 310 6
0.5051236287870741 0.19206043958565847 12 310 6
0.33949970912467103 0.16799422897131294 12 310 6
0.3394954930222835 0.16799512311158588 12 310 6
0.911364001309438 -0.16289369400675655 25 310 6
0.9244939364050073 0.13301196944581997 29 310 6
0.9284599318607971 0.13213923695588134 27 310 6
-0.6692340703591759 -0.36279212560029866 26 310 6
-0.6564032068121507 0.31389871358030047 12 310 6
1.141820909952629 -0.0909476741986737 22 310 6
-0.9162049626090516 0.3425463055577726 21 310 6
0.9293839958517607 0.1355986691113236 28 310 6
0.33952423690119904 0.16801964736432512 12 310 6
0.37473403224839796 0.2075524495651189 12 310 6
0.3747395749789651 0.20755188507379918 12 310 6
-0.656378496863015 -0.361041792276563 21 310 6
0.8082277755842964 -0.18329961963232358 29 310 6
0.9711762850872043 0.1264213787290478 12 310 6
-0.6600382628047144 -0.3619677680642581 26 310 6
0.9202107147994627 0.1222910671534421 28 310 6
0.9202110098173889 0.12229100283337993 28 310 6
0.9295316683146707 0.1356153599814249 28 310 6
0.5048720104775867 0.19209347905892057 12 310 6
0.9239711599154682 0.1331568876722791 28 310 6
0.923971256817752 0.1331568663476883 28 310 6
-0.9857380730116411 0.35987700649943477 29 310 6
-0.6563966065535586 0.31387389829144285 12 310 6
-0.6563861658888903 0.3138727114057485 12 310 6
0.807536424904269 -0.17905954746196964 27 310 6
0.8075374310698836 -0.17905935348874386 27 310 6
0.9202938484769562 0.13393425460093597 29 310 6
-0.9074475044719864 -0.38350121644060003 24 310 6
0.507939035810807 0.19688020756882033 12 310 6
0.7035758129134996 -0.004527961247769561 29 310 6
0.7035745782447201 -0.004530349603862403 29 310 6
-0.01387498533227143 -0.2959606314870726 27 310 6
-0.666918923962479 -0.36201254778227066 26 310 6
-1.280617387742354 0.3808632534027573 27 310 6
0.39068916108279583 0.18790002798706254 22 310 6
0.9317260311677994 0.13470097777200302 28 310 6
0.9317261064413538 0.1347009615952147 28 310 6
0.8802765669610187 0.13705397561339003 12 310 6
0.8802851060504169 0.13705228769414118 12 310 6
0.8088735416252407 -0.18287965363293343 29 310 6
1.2707629032370218 -0.022740542620754242 27 310 6
0.9240183798641062 0.13311763189402873 28 310 6
0.9240185618028987 0.1331175918366135 28 310 6
-0.0756491573477083 0.2790272590369824 28 310 6
0.9300898387584329 0.1354476819585485 29 310 6
0.9672642401607338 0.11877085980052374 12 310 6
0.9676046041289112 0.11869457670388237 12 310 6
0.0030703177076036392 -0.29532523636923896 27 310 6
-0.09496371565535583 -0.2162645641777382 12 310 6
-0.09491701242332286 -0.21625791603992436 12 310 6
0.5143828313464784 0.20651047819573223 12 310 6
-0.5363450228330691 -0.2722361056933027 23 310 6
0.9284495233159326 0.13213757054410527 27 310 6
0.38851521243281717 0.22395379377919736 12 310 6
0.3885093214739558 0.22395457408087244 12 310 6
0.8089379881994953 -0.1789361267516579 29 310 6
-0.6692529793339498 -0.3628010874298128 26 310 6
0.80753683390941 -0.17905955385770222 27 310 6
0.9182579557021109 0.12270903619339923 26 310 6
-0.9907143716729538 0.36024496021660296 29 310 6
0.9224488249626387 0.12719315735983316 27 310 6
0.969385487126298 0.12273435135860161 12 310 6
0.9693974538821875 0.12273149709321513 12 310 6
0.8824792973370156 0.14527622600775347 12 310 6
0.8824877260330692 0.14527453617481995 12 310 6
0.8087144391037208 -0.1788235808352487 29 310 6
0.9708204525197512 0.12604465430696937 12 310 6
0.9711499340217459 0.12596933285907042 12 310 6
-0.9241261999898192 -0.38501795287353274 25 310 6
-0.9906565553643538 0.36027107955006593 29 310 6
0.8087099622785275 -0.17882602338570117 29 310 6
0.7981282223839286 -0.18101396085620122 29 310 6
-0.09496362501841743 -0.21626357080194084 12 310 6
-0.09492363263765029 -0.21625787797052465 12 310 6
-1.1459331113833398 0.36879711514425423 22 310 6
0.010843044125472366 -0.2931605543228842 28 310 6
0.010843465073267776 -0.29316050633632307 28 310 6
1.1997145031737573 0.02921930260881743 30 310 6
-0.5391972853525931 -0.27256201884802983 24 310 6
-0.013654361628674557 -0.2959401585997529 27 310 6
0.3886900284439694 0.2241732196471264 12 310 6
0.798511290327392 -0.18079034516923587 29 310 6
0.5147416324400174 0.2068133621472089 12 310 6
0.5144371618495301 0.20685697986269344 12 310 6
-0.9809798662578815 0.348130593400176 28 310 6
0.7977537834960251 -0.18108520076546428 28 310 6
0.7794053101949485 0.15579375634276824 12 310 6
-0.5345366680499477 -0.2720137148377903 23 310 6
-0.5345370591095242 -0.2720137595702252 23 310 6
-0.5610971118492216 0.32638284481432384 12 310 6
-0.6600692991307424 -0.36196441856977474 26 310 6
0.919085528558137 0.1225364122369188 27 310 6
0.8075695972031733 -0.1790443246642545 27 310 6
-0.0004879870327245036 -0.2957232047983814 28 310 6
-0.532511181508644 -0.271781530334379 24 310 6
0.7975098177351199 -0.18097538435318972 28 310 6
0.7975107502908637 -0.1809752066432002 28 310 6
0.5087328795211424 0.19756692088787808 12 310 6
0.5084178022018229 0.19760999669437984 12 310 6
1.1221141431751271 -0.0987611025623059 23 310 6
-0.6630276071699643 -0.3616554805753445 26 310 6
0.6189576746877604 -0.2120928355519354 12 310 6
0.6208185572434329 -0.2117938188844794 12 310 6
-0.0978887041566357 0.24311055071153118 26 310 6
0.33952481141862834 0.16801998940342341 12 310 6
0.7978744609145931 -0.18091179303917965 29 310 6
0.7978742181672823 -0.18091183931587446 29 310 6
0.38866525739172914 0.2241428920745984 12 310 6
0.3886705976114881 0.22414218463053717 12 310 6
0.9258929052128182 0.13639113801819533 28 310 6
0.7981684633999057 -0.18084695605580484 26 310 6
0.7981672345997609 -0.18084719039940172 26 310 6
0.8816483971660866 0.142150276730335 12 310 6
0.8816398207110209 0.14215204797759465 12 310 6
-0.9241269408572935 -0.38501577151249894 25 310 6
-0.9241268616804136 -0.3850157650540806 25 310 6
0.513807800959681 0.20562329039776803 12 310 6
-0.015167580711861476 -0.2975329410449134 28 310 6
-0.9917756798462143 0.3619011530623084 29 310 6
0.8823886635266204 0.14494204723966278 12 310 6
-1.278561147806035 0.3811825244389027 25 310 6
0.5763722070028436 0.10521488528029181 16 310 6
0.9252376649881116 0.13651915391340444 29 310 6
0.9252382787354715 0.13651902351824405 29 310 6
-0.655879399636343 0.31296236958550366 12 310 6
0.5048007150910017 0.19210282503028459 12 310 6
0.5144509730441329 0.20661708541399157 12 310 6
0.9252227449501657 0.13653180024086725 29 310 6
0.5145506243384563 0.20679508689950457 12 310 6
0.00511569534135379 -0.2938161783375186 23 310 6
-0.6629823772699939 -0.3616554310479991 26 310 6
0.9709747469190597 0.12600916671578966 12 310 6
1.2723012326194671 -0.01581401981430068 26 310 6
0.9259181020565271 0.13637451895444377 28 310 6
0.3603775395766422 -0.13808943884275895 24 310 6
0.3877907130586274 0.22308612076204934 12 310 6
-0.013815245661396174 -0.29595507917152086 27 310 6
0.0010671761666922964 -0.29426909909618515 27 310 6
-1.2837056983278634 0.38108835543468483 25 310 6
0.5048000718671443 0.19210290668185 12 310 6
0.5051241288485885 0.19206037682228616 12 310 6
-0.0699864963694231 0.23904347844835638 26 310 6
-1.282948388424852 0.3810437105165216 25 310 6
-1.2829483669652018 0.38104370457500364 25 310 6
-0.56107831369455 -0.2750341093866281 23 310 6
-0.6629733838392026 -0.36165861414836675 26 310 6
-0.5350760430897717 -0.2720754055826201 24 310 6
0.9182517621474158 0.12271777016424802 26 310 6
0.7996550254387813 -0.18056480931386285 27 310 6
0.33903098624845196 0.16749579284710536 12 310 6
0.43136100818310946 -0.12195686978801977 16 310 6
0.5142273100109968 0.20653295841290475 12 310 6
0.7446598783344264 0.07119189911654655 12 310 6
-0.9917766248577696 0.36190060502056914 29 310 6
-0.015170711009846046 -0.29753321988192916 28 310 6
0.9302008676922684 0.1354719507032838 29 310 6
0.930200189063755 0.13547209592102843 29 310 6
0.7968005222118411 -0.18110789319250017 27 310 6
0.5144107930863608 0.20681511997623298 12 310 6
0.7038152000878571 -0.004058454325540668 26 310 6
-0.09474056101104442 -0.21630286802629614 12 310 6
0.3632054782426837 0.1942234995517953 12 310 6
-0.013863373349582033 -0.2959595314986993 27 310 6
0.39957052583619157 0.18582814459683544 18 310 6
0.4869147707854047 0.1651190342276574 12 310 6
0.8823972380990804 0.14494024212966944 12 310 6
0.3886935024156804 0.2241688099767751 12 310 6
0.929511090773215 0.1356127357029394 28 310 6
0.5137950271395508 0.20562346982396035 12 310 6
0.9700963699868841 0.1241965030829341 12 310 6
0.9701115728909446 0.1241929553053566 12 310 6
0.8075695051156427 -0.1790443154601501 27 310 6
1.1456974588062143 -0.08933138923048567 23 310 6
-0.9893409256200149 0.3504353797370628 29 310 6
0.7981676108097383 -0.18084737908832538 26 310 6
-0.9907142689289041 0.36024493842405525 29 310 6
0.684651748200635 -0.07149704933795648 12 310 6
-0.908112462074751 -0.38356012810380913 25 310 6
0.9127856357798817 -0.1625951929997702 23 310 6
0.3394959202283147 0.16799582931052856 12 310 6
0.3395005214610512 0.16799485349593413 12 310 6
0.9302010479763931 0.13547191236723927 29 310 6
0.9302000099815512 0.13547213448474074 29 310 6
0.9692239119981991 0.12277041241035859 12 310 6
0.9695564655236472 0.12269108847895131 12 310 6
-1.2806777725955576 0.3808810382536311 24 310 6
-1.2806780047207726 0.38088110769564804 24 310 6
1.1231950540625426 -0.09836767580326962 23 310 6
-0.8645616176332569 0.3369585119411795 22 310 6
0.9674131740583252 0.11871074653660287 12 310 6
1.1216435973740926 -0.0989385258114397 18 310 6
0.809014873407545 -0.17877428248596247 26 310 6
0.8090143248238759 -0.17877438842812635 26 310 6
-0.905038646267996 -0.38340375901440193 15 22 0
0.6470844972750917 -0.05068224895210654 15 22 0
-0.8555057891937278 0.3359771847306248 16 24 0
-0.1440172963882603 -0.2232075173120985 18 24 0
1.216989549397531 -0.07027173590596116 16 24 0
1.2695297156834504 -0.0009691855152048185 16 24 0
0.6545291032803408 0.18423171297665533 14 24 0
0.6545305974708006 0.184231473132959 14 24 0
0.647139219708597 -0.05056120928122194 15 22 0
-0.37126992304171547 0.2791674224682283 15 22 0
-0.30280961998143635 -0.24414300000194517 16 24 0
-0.9050867578722986 -0.38327158911630405 15 22 0
0.7797259207308997 0.1557374258151947 14 22 0
1.2640569683808835 -0.035299198125762744 19 24 0
-0.16604817414778242 -0.31389767028186694 16 24 0
0.9514241564422576 0.12848250486456567 22 24 0
0.951424347650387 0.12848246164097904 22 24 0
1.216679730479103 -0.07129941972893827 16 24 0
0.9858599802222053 0.12302384176680946 18 24 0
0.5950909831124294 0.18451033592414343 16 24 0
0.42340105364369435 -0.12365628262697374 15 24 0
-0.354464816337861 -0.3330847123620625 15 22 0
0.33891657483996906 0.16757328206302083 14 22 0
-0.9201492067863526 0.3429718786198906 24 24 0
0.8824321730215825 0.1450980136206907 14 22 0
0.8824390160048289 0.1450966410756102 14 22 0
-0.9050792139929642 -0.38329210318214446 15 22 0
-0.5427005816728788 0.3007192017598717 14 22 0
1.1401434054601456 -0.10305781895307564 18 22 0
-0.0032290063553390893 0.2695441500790415 17 22 0
0.69183969862286 0.04483490617726531 15 22 0
0.1351736608071734 0.2538449803614424 16 24 0
0.3335677995656862 0.21100877364866089 15 24 0
0.3803885491133843 0.21421502104355597 14 22 0
-1.2231464347895935 0.37352433718337724 16 24 0
0.7973548733169166 -0.18529943384532718 18 24 0
1.270095675896025 0.0009965438946934826 16 24 0
1.2166853443445549 -0.07128156500549694 16 24 0
0.30405992776318636 -0.2576036610951986 23 24 0
1.231395892118611 -0.022126418746798562 16 24 0
-0.16605241383692487 -0.31389669277507 16 24 0
-0.8963237637350264 0.3392562868534059 14 22 0
0.0550011740632213 0.26475087982772616 13 24 0
0.055015319139163944 0.26474929133167796 13 24 0
1.072904012457409 0.10028835195348182 16 24 0
0.5845799232729718 0.19657035626628866 13 24 0
0.5845761633827484 0.1965709220512297 13 24 0
0.538438271899123 0.11778846426684514 13 24 0
1.2325021794671611 -0.018406731383598558 16 24 0
0.8361104468313858 0.15437850157563562 13 24 0
1.033705042585186 0.1113243765280273 18 24 0
-0.2779989393274308 0.29893152375726517 16 24 0
0.5790724044560002 0.18685440083013313 13 24 0
0.6854101175111107 0.17150774977485336 15 22 0
-0.8186230656032388 0.3309510342962901 15 22 0
0.39275569043280184 -0.24557898702470615 14 24 0
0.3113300787307966 -0.2566518475691802 15 22 0
1.0126271648742737 0.11652740635688585 13 24 0
-0.8275212962394008 0.3493710838206163 15 24 0
-0.45786293357979213 0.3154102598721241 13 24 0
0.13751483681905013 0.2549482737165782 16 24 0
-0.34796575847699984 0.2762285082802247 17 22 0
-0.5993614022316203 0.307357858512417 27 22 0
1.2573605066824658 -0.04301284144351613 16 24 0
1.1306552591363779 -0.10656182540271934 15 22 0
1.1971443363833274 -0.06251223567513085 15 22 0
-0.7208722082181684 -0.36743109327227746 15 22 0
-0.34796357261579375 0.27622688759818315 17 24 0
-0.43358524679034705 0.28762207622606417 13 24 0
0.6912892741217865 0.0436278845583176 15 22 0
0.6253691486617771 0.1270196219916211 14 22 0
-0.1920734179561409 0.2902817644535288 13 24 0
0.3055802668473044 0.23488010625705022 13 24 0
0.7461645225471061 0.16789711842427088 15 22 0
0.457712698833105 -0.2390727983422012 15 22 0
0.7413188672363479 0.1566000160451563 15 22 0
1.0861857644299069 -0.1113872584584813 14 22 0
1.051309785949923 0.08949749740707783 14 22 0
1.0513081922862189 0.08949795857900768 14 22 0
0.13864002579366955 0.2054951453195482 16 24 0
-0.5420179339860539 0.3240777461955055 26 24 0
-1.1264077729579076 0.3632447357343153 17 24 0
0.3351017530241993 0.21880402895953588 18 22 0
0.8360874091502691 0.15431437444409699 13 24 0
0.7140783844471693 0.09426283109863855 15 22 0
1.1307145617585823 -0.10638611112276251 15 22 0
-1.277597248065308 0.3800727505775754 16 24 0
-0.37128023353898143 0.2791767167532387 15 22 0
0.7074299151094969 0.018154538960577955 18 22 0
1.0111435906550106 0.11232305735334201 13 24 0
0.929530853207913 0.13561549152414326 30 22 0
0.6538508490788816 -0.08239356431550966 16 24 0
0.6538528719700696 -0.08239288824173166 16 24 0
0.5716682919150984 0.14293339645164205 16 24 0
0.47665035707513204 -0.11022236588970064 17 24 0
-0.7209968526676429 -0.3669364457775696 15 22 0
-0.8266217929640302 0.34750107037084077 15 22 0
0.5845757872058708 0.1965698084540828 13 24 0
0.5845790817433668 0.19656931269329608 13 24 0
0.5790670511268216 0.18685517877402352 13 24 0
-1.143589324473209 0.3697709273818521 26 24 0
0.0975918903913487 0.25992315647175024 17 24 0
0.09759250407340155 0.25992308626511074 17 24 0
0.57601593811253 0.10458560864609659 18 24 0
-0.8191382738132407 0.332014509906886 15 22 0
0.7436176457926604 0.16195100285399924 15 22 0
0.45318314442694024 0.16750929183768948 15 22 0
0.5380795118174233 0.11719873374255116 13 24 0
-0.5894667195603213 -0.2782295543013583 16 24 0
0.7829931037308457 0.16390155890347125 14 22 0
0.5533436241959248 0.14259666770646592 13 24 0
0.31421097528970254 -0.14770161161661438 16 24 0
0.19439140140720212 0.19624954095069727 15 22 0
-1.0715570306213063 0.3685587929231726 14 22 0
-1.1639713568670231 0.3671235834614131 17 24 0
0.17399120422424283 0.22432163972318198 16 24 0
-0.9208232197709981 -0.38467040963946775 22 24 0
0.8588249824134774 0.1480208532926543 22 24 0
0.5458736263202186 0.200106525606809 15 22 0
-0.3420255689706374 -0.330858199125835 18 24 0
-0.7209967674455869 -0.36694272036855974 15 22 0
-0.9149613341870367 0.3424121003889049 24 24 0
-0.4345333948882311 -0.2603354395128086 15 24 0
0.3394986056862177 0.16799447231185496 14 22 0
0.40729488736033087 -0.14490472331371002 15 22 0
-0.9824905323986083 0.34966114198454673 26 22 0
-0.18991004040801301 0.28931490952743877 13 24 0
-1.2247289035090745 0.37906990474923646 16 24 0
0.7140518634985566 0.09420244540275383 15 24 0
-0.23765462715506974 0.2957525281430661 17 24 0
-0.7209981389377252 -0.3669362122741579 15 22 0
-0.48301257341391346 -0.26608188339292 16 24 0
-0.5783539484635133 -0.2769820048936377 25 24 0
1.1370671132188344 0.08096554735252502 20 22 0
-0.5783479000478893 -0.2769899015834958 25 24 0
-0.5783476944916699 -0.2769898785234059 25 24 0
0.9623122377786105 0.11987596174787243 19 24 0
-1.2775688460551982 0.3799678967132349 16 24 0
0.17400212197050247 0.22432651968885717 16 24 0
0.45789260443328256 -0.2388036165192392 15 24 0
0.397314374561676 0.2051488091236276 19 24 0
1.0341783419095252 0.09434003047817448 16 24 0
-0.5408481850124996 0.32398841079268775 24 24 0
-0.5536363674804123 -0.35219296904314373 18 24 0
-0.19383664680912716 0.29108070737576536 13 24 0
0.38847658595138584 0.2241509656578932 14 22 0
0.29310551027455856 0.22450534549351514 13 24 0
1.1219004546706568 -0.09884467641180228 24 24 0
1.1219004968640427 -0.09884466048334957 24 24 0
0.4072959712587341 -0.14490450927709675 15 24 0
0.5600648981635868 -0.22133227676716832 15 22 0
0.28423619978240805 -0.1683209737974797 24 24 0
-0.14341469179984223 0.28615225720151566 17 24 0
-1.256350140774855 0.3772071096752473 15 22 0
-1.256351060353175 0.37720784326054285 15 22 0
-0.19446601799035862 0.2913681558463799 13 24 0
-0.8275201269761676 0.3493708893996493 15 24 0
0.9805945176711091 0.11574602497991969 21 24 0
1.2729082752142242 -0.00967189558716307 17 24 0
0.7470913192996943 0.17006130016578092 15 22 0
0.7140519860802832 0.0942029840063087 15 24 0
-0.3439867583379882 0.3057562044023009 19 24 0
0.46766485539604397 0.13736772093728175 14 22 0
0.9675940458677089 0.11867003818325736 14 22 0
0.5833855778044073 0.19532927507216483 13 24 0
0.7099266376505039 -0.19705304115138192 13 24 0
1.149061596047503 0.07625396042668955 14 22 0
0.5850028097770351 0.19645011710198634 13 24 0
0.8329324766081775 0.1461209855716854 13 24 0
0.7114345351684919 -0.19663822557532193 13 24 0
1.0062464834864173 0.10194887104168497 13 24 0
1.0062493705607192 0.10195601907750818 13 24 0
0.5564744408984127 0.14720977106512576 13 24 0
0.5791881037094344 0.18765580078840258 13 24 0
0.5838417888133249 0.19440094963762353 13 24 0
0.5840041212071988 0.1964275035407234 13 24 0
0.982412603199923 0.11532924108924925 18 22 0
-1.2231610532293014 0.3735769178267072 16 24 0
0.4094427614822202 -0.2432776921307891 17 24 0
0.4094418716198821 -0.24327781557562111 17 24 0
1.0736331250271742 -0.12400431145287094 17 24 0
0.005333311651686918 -0.29378448809590113 25 22 0
0.3632257431068573 0.19424951954332512 14 22 0
-0.922940556660988 0.342011819297307 17 24 0
1.1199226987028554 -0.0995877469208644 17 24 0
-0.33195973298613835 0.27419840647553223 18 22 0
0.2842361800732603 -0.1683209773780121 24 24 0
1.0551595262344466 -0.12910223683949187 18 22 0
-1.1547754645253214 0.37457053363206577 18 24 0
1.2282623068856153 0.04054484813728266 15 22 0
0.3885245613325259 0.22397113660967802 14 22 0
0.9278334128987461 0.13230677056759307 31 22 0
-0.9162040064694881 0.3425443230366516 23 24 0
0.7115582220202059 0.08859907629301028 15 22 0
-0.4923402757382669 -0.3464308202559929 17 24 0
-0.6520054470473946 0.3344772590085306 18 24 0
-0.21020637968942152 0.25883686222172775 16 24 0
-0.06379599921802612 0.277767686293137 29 22 0
-0.1920669810545358 0.2902785672868978 13 24 0
0.538457659193855 0.11782557925427581 13 24 0
0.5384604585411786 0.11782470660106584 13 24 0
-0.8380968548043325 0.3340817236698326 20 24 0
0.9852331599934206 0.11468639659686317 24 24 0
0.9852331952411665 0.11468638846882402 24 24 0
-1.2231605042382447 0.37357559368114457 16 24 0
-0.4663687476089944 -0.34312113209598744 14 22 0
1.0065776914608255 0.10170889958347999 13 24 0
1.0371726788470457 0.10214618794219672 16 24 0
0.3250316432468075 -0.16090335612707674 24 24 0
-0.35446014984650315 -0.3330889449386954 15 24 0
0.4249824252368076 0.2078268902313001 22 22 0
0.692756370962699 0.09685820510256957 23 24 0
0.6840867955468994 -0.0717088137093858 14 22 0
-0.8869303722424731 -0.3817114769462126 17 22 0
0.3745877711233252 0.2073811010672766 14 22 0
0.558313500551177 -0.22456453046769745 15 22 0
0.2494772505109361 0.18546874522061196 13 24 0
0.24947029156255743 0.185470070544003 13 24 0
-1.152307151395073 0.36591384996588494 18 24 0
-0.9259719283899218 -0.38511217105108847 26 24 0
-0.9050324630121809 -0.3834173972811155 15 22 0
-0.9824874023263013 0.3496597063477661 26 22 0
-0.10236322519122218 0.24375771561161536 29 24 0
0.7975238629790706 0.1586235331810376 20 22 0
-1.1123829950813926 0.36416309465305047 19 24 0
-0.7344735234407808 0.34158413890668937 17 24 0
-0.7344731956306838 0.3415841110525641 17 22 0
0.5541429871463478 0.11281950243611988 16 24 0
-0.8647115147033088 0.33697477238140483 26 24 0
-0.5783542443888565 -0.2769818981037446 25 24 0
-0.16895702555968584 -0.3129553567024622 16 22 0
0.8358487668640953 0.15435905408016243 13 24 0
-0.4328662405825772 0.2868421972368509 13 24 0
-0.4324617173599052 0.2867927153610803 13 24 0
-0.8627001415224704 0.3367582942315252 23 24 0
1.2325004235947132 -0.01841281977239454 16 24 0
-0.7440235340176441 -0.3690174239042106 19 24 0
0.6471411593413474 -0.05056243371117258 15 22 0
0.29310564659376076 0.2245053894513831 13 24 0
-0.4065181391561323 -0.33727826642081243 19 24 0
0.6833962000131539 0.10684177563433234 24 24 0
-0.09207965056561772 0.24227074570481852 28 24 0
-0.19115428738572887 0.29003756087328386 13 24 0
-1.0715518757865996 0.36854195074565943 14 22 0
0.6253677088836369 0.127020513894798 14 22 0
0.249521356321579 0.1855107813032101 13 24 0
0.24952778914748303 0.18550955635184216 13 24 0
-0.19441814710541006 0.29134520229597577 13 24 0
-0.07534575581268975 0.23920171980389665 17 22 0
1.1257468343187993 -0.0973795142156314 23 24 0
0.05433697644644542 0.26459309192698405 13 24 0
0.0543610266571909 0.2645903930939702 13 24 0
0.46763482120554256 0.13732505890550584 14 22 0
-0.8492068592735443 -0.37837569609654614 17 24 0
-0.9050841147427444 -0.38327920604374327 15 22 0
-0.5420845460852741 0.29987463570343614 14 22 0
0.1452816871835009 -0.27918019454443077 16 24 0
0.5880592948168698 -0.2169933290831502 16 24 0
-0.7233098034263934 0.3205096719112102 17 22 0
0.6544746265458008 -0.04673117931140008 19 24 0
-0.7335376837294753 0.3398046314018291 17 22 0
0.5689948417800814 0.13828367646747006 16 24 0
-0.0616556566255226 0.2771454889491606 26 24 0
0.9238184527077873 0.13316065191230192 27 22 0
-0.687808877965939 0.3165478986685502 17 24 0
-0.687808497416526 0.3165478561405649 17 24 0
0.8884711398836785 -0.16263616084302415 13 24 0
-0.32904076991040887 0.27383315027364813 24 24 0
-0.6689934900755262 0.3359095464688841 14 22 0
-0.5783477502880935 -0.27698984892050293 25 24 0
0.939071135524381 0.1312470739591555 19 24 0
0.483652588812792 0.1603449584082804 14 22 0
0.9475550061196805 -0.15524941569131326 17 24 0
0.9475562008609822 -0.15524915173021706 17 24 0
1.0097328945731832 0.10888589069662406 13 24 0
0.7432539256655264 0.1610979812258866 15 22 0
0.8816468161223736 0.14217583718290516 14 22 0
0.4397559704439676 0.20674451040675104 23 24 0
-0.4326240647098945 0.2867683319316301 13 24 0
0.1613543099057586 -0.2755912212859098 20 24 0
-0.5682209220763025 -0.2758512735131448 25 24 0
0.7115578611534181 0.08859923895591983 15 22 0
0.888477031678604 -0.16262553828467932 13 24 0
0.6648538583379076 -0.04068905385663859 18 24 0
1.0128758159677647 0.11655428388580291 13 24 0
0.2495221467384417 0.18551004220845974 13 24 0
-0.5783540389825879 -0.27698187855900785 25 24 0
-1.1028605590099174 0.36079686339319833 19 24 0
-1.1437340863145433 0.3650043269151564 15 24 0
-1.1437328616438536 0.36500419916614824 15 24 0
-0.43262213081718265 0.28676832765671295 13 24 0
0.2837294815365798 -0.16841125098340584 21 24 0
0.7436187547927012 0.16195362179885614 15 22 0
0.9284494376579813 0.13213752947778087 29 22 0
0.5133214283261801 0.20487333442776334 14 22 0
1.0109360008405937 0.11238352483700537 13 24 0
0.3734876114897931 0.19172856435646027 18 24 0
0.8823890537664953 0.14494224525400648 14 22 0
-1.2722737457229978 0.37921167018321295 18 24 0
0.8358716865001597 0.15442380816792659 13 24 0
-1.129141956125788 0.372760159250348 17 24 0
-1.1291421754045814 0.3727601749149409 17 24 0
-0.8647124012071213 0.33697665614468203 26 24 0
-0.24078637302700642 0.2952193147905897 20 24 0
-0.4830135016160693 -0.2660816924089054 16 24 0
1.034237630576448 0.09449577268383051 16 22 0
1.0342380550291774 0.09449565557786846 16 24 0
0.7106930729617478 -0.19691998671334238 13 24 0
0.9264096250668951 0.12762225382715323 30 22 0
0.3574102747212682 -0.13873203433528827 22 22 0
-1.2812531459392942 0.38134845605865664 24 22 0
0.592579942132901 0.1799799873258778 16 24 0
-0.9234588173656942 -0.38495092737449826 25 24 0
-0.10236275973784863 0.24375764954052107 29 24 0
1.2380115906743454 0.035444134492072774 17 24 0
0.24947707942908406 0.18546847680932982 13 24 0
0.2494698525715956 0.18546985315706105 13 24 0
-0.7399994240428637 0.342048086713758 19 22 0
-0.1997918061836108 0.2567721591461631 20 24 0
0.42339976284609815 -0.12365642070845687 15 24 0
0.03916138737942379 0.22179664542810504 16 24 0
-0.7630971897387016 0.325830270027111 13 24 0
0.32636914574811043 -0.1606548702247367 23 24 0
0.8358562438731628 0.1543802016125763 13 24 0
0.33903049848623606 0.16749486408649325 14 24 0
-1.2231265267449554 0.373457120524354 16 24 0
-0.18991141517918078 0.2893139930986903 13 24 0
0.9947523737548264 0.11246767954959508 21 24 0
0.3056255045044576 0.2349235109766848 13 24 0
0.5470716691317951 0.20208315438606786 15 22 0
0.40729105391228454 -0.14490944255474555 15 22 0
0.5123570654193934 0.12567433144183673 17 24 0
0.5380810257119581 0.11720068660257164 13 24 0
0.5380775496641719 0.11720177328732916 13 24 0
0.9236859054905041 0.12153143901370664 29 22 0
0.6730809046698998 0.18123028711844266 16 24 0
0.586351456615423 -0.22034131292272724 16 24 0
0.7061716325214288 0.0015906511391757662 24 22 0
-0.5717506011329321 -0.2762487583834793 21 24 0
0.8358526009949607 0.15401653750020863 13 24 0
0.8361021578427372 0.15396921545612485 13 24 0
0.12778404769006543 -0.1820853861180709 14 22 0
1.0109349365316145 0.11238380255568234 13 24 0
1.010940927622521 0.11238223947100444 13 24 0
0.23731215804667816 0.24341429754120966 17 22 0
-0.965699543115406 0.3478833184995062 22 24 0
1.0111615795960454 0.112366869079791 13 24 0
1.0126213394021175 0.116528116252087 13 24 0
1.2710296587610892 -0.02264496765238046 29 24 0
0.88027562767818 0.13703942143040077 14 22 0
0.880278579169013 0.13703883784653745 14 22 0
1.0127656232575803 0.11628468074779491 13 24 0
0.9260073345235736 0.1264334076690222 29 22 0
0.3404673895025738 0.1994555345664283 17 24 0
-0.9235919049101559 0.3433432813558968 17 24 0
0.30562607600176545 0.2349238487336403 13 24 0
0.54708170305234 0.20209981763962762 15 22 0
0.9643784084485864 0.11212622164093797 14 22 0
-0.9826136406367187 0.3497063419332397 26 22 0
-0.5500738220470839 0.32478123222346866 25 24 0
-0.02128862276164512 -0.2967961632782998 29 22 0
0.2983510241847955 0.17592969648902781 15 22 0
0.29834966530603035 0.17592997013717301 15 22 0
0.739322460713593 -0.1956008646484202 17 24 0
-0.8615573475898698 0.33663430175672965 24 24 0
0.5722610053677682 0.10670712556041069 15 22 0
0.6472456189994991 0.18691243077079428 17 24 0
0.5220234460346859 0.12283292199305151 16 24 0
1.2313974363116589 -0.02212103288946503 16 24 0
0.38852903520257304 0.2239705447913327 14 22 0
0.6917941752673779 0.04473746880497771 15 22 0
0.25808473698174234 -0.1588915990574279 15 22 0
0.2580906691557729 -0.1588904713354016 15 22 0
-0.1915800172742815 0.2902287814475811 13 24 0
1.0341776990666462 0.09434020806698072 16 24 0
-0.4326229229360169 0.2867689860791564 13 24 0
1.2196498467195795 0.011749674721224835 15 24 0
-0.355204562195239 0.30729378494084286 16 24 0
0.2858667318055255 -0.1680302692824474 25 24 0
0.7830679475833763 0.16408942819897096 14 22 0
0.7830655962631449 0.16408984857407638 14 22 0
0.13856623260130826 0.20546035255426168 16 24 0
1.0371872017900248 0.10218509999471431 16 24 0
-1.03426758525082 0.3657480454260014 20 24 0
0.7107331055863307 -0.19676431955424784 13 24 0
-0.5301415712769281 -0.27151013843137395 14 22 0
0.12778124282816838 -0.18208628347355965 14 22 0
0.7956052378500851 -0.18149416836432963 27 22 0
-1.1450890056663587 0.36974127121576256 15 22 0
-1.1450901671976976 0.36974123046901225 15 22 0
1.1409496146026434 -0.09131330040284548 23 24 0
1.140949507684569 -0.09131334477365408 23 24 0
1.2222290131981826 0.045055209631312744 18 24 0
0.9964483295708285 0.11206986268076317 17 24 0
0.5746383504261124 -0.08091763112149526 16 24 0
1.0571226043485769 0.10516737759754888 14 22 0
-0.37214830352645245 0.2799882674841388 15 22 0
0.5996833850620752 0.19284151184704137 16 24 0
0.7797312951918354 0.1557501638981966 14 22 0
0.7797336924285888 0.15574974347659545 14 22 0
0.9701843400723759 0.12398488411285874 14 22 0
-0.07538468224014665 0.2392065045790556 17 22 0
-0.4030110619710995 0.3102705425815899 15 22 0
-0.40300999671255366 0.31027044182465047 15 22 0
-0.5666495632954692 -0.2756741336098871 26 24 0
-0.5729565763542548 -0.2763842601958407 24 24 0
0.9712145112789419 0.12610408361897876 14 22 0
0.7650268806363831 0.16455102275859787 19 22 0
0.2957441561540743 0.2242165263584837 13 24 0
0.586353325635538 -0.22034111022428474 16 24 0
0.3390313865389661 0.1674964087888411 14 22 0
0.09759435707019916 0.2599240909406402 17 24 0
0.09759514469630737 0.25992400083438305 17 24 0
-1.1272090423624814 0.3660306987829418 17 24 0
-0.3879899493027764 -0.25476218519706295 16 24 0
-1.2779991975137437 0.3815558743418411 16 24 0
-1.1116689248014122 0.36168192550628403 19 24 0
1.076254744572025 0.09233660196039907 18 22 0
0.939072592031439 0.13124873612683083 19 24 0
-0.4038721470900818 0.31115496615157145 15 22 0
-0.4038741905835712 0.31115516047318914 15 22 0
1.204222190801028 -0.07717287157672227 17 22 0
-0.8962991176815015 0.3391971357868303 14 22 0
-1.0689128818912574 0.3590926561759806 15 24 0
0.5754082801059757 -0.22200093973802681 19 24 0
1.1964109199232442 -0.08084753975580972 23 24 0
-0.7344703456437761 0.3415787282552551 18 24 0
0.1373148584595833 -0.2783556018817854 21 24 0
0.3885248109779215 0.22397110354854272 15 24 0
0.29832605783561134 0.17590714886607722 16 24 0
0.5679431914070258 0.10815085825969675 19 24 0
0.567943381064251 0.10815079320453122 19 24 0
1.1418211243786744 -0.09094702698181621 25 24 0
0.8799864995799499 0.1359549470724267 15 24 0
0.39066610300300736 -0.24825585227625874 15 24 0
-0.5301314166804899 -0.2715141649111734 15 24 0
0.6653805180263751 -0.03955950770973794 19 24 0
-0.6990358870163891 0.33688061040878176 18 24 0
1.0513146536652709 0.08951107629075597 15 24 0
0.6840973464820242 -0.07168627731192319 15 24 0
0.6841008891465109 -0.07168494878565525 15 24 0
-0.5333364068869069 -0.2718754006688985 24 24 0
0.20730933336604407 0.24525764155748464 17 24 0
0.5272093264431016 0.19502122001075398 25 24 0
0.6840967237391364 -0.07168579763167233 15 24 0
-0.5599299870737487 -0.2749026632746273 24 24 0
-0.8266226858480484 0.34750116793027047 16 24 0
-0.9849792689129532 0.3619084841019616 26 24 0
0.49101309079109773 -0.10633776298313717 15 24 0
-0.5599298628053664 -0.27490263306235185 24 24 0
0.618256984496702 -0.21537299436353985 15 24 0
0.6182624070232482 -0.21537214935393223 15 24 0
1.0341787758873051 0.09434283994515258 17 24 0
0.9140339315164 -0.16233220070288726 20 24 0
0.9140341790282959 -0.16233214851077277 20 24 0
1.1418143986473523 -0.09096780498834178 25 24 0
-1.2828564585580557 0.3817121106544668 23 24 0
-1.282856507655576 0.3817121058385876 23 24 0
1.1029852781247957 -0.11538911217042416 17 24 0
1.0371723142870979 0.1021461201608752 17 24 0
-0.8793599853729233 0.3385642287837735 22 24 0
0.39087613464567483 -0.2479838667270448 15 24 0
-1.272273820573888 0.379211682862202 19 24 0
0.9145443207169162 0.1387375683097405 20 24 0
0.6848639716421928 0.051121035897194585 23 24 0
-0.9234807566534622 -0.3848887776037018 26 24 0
-0.9234807967076658 -0.38488878116816116 26 24 0
-0.8018192227625102 -0.37456502499441074 19 24 0
-0.8018201885402999 -0.3745651091910665 19 24 0
0.4910093377777018 -0.10634030591039983 15 24 0
-1.2826853819839033 0.3810792651795095 23 24 0
1.2702641612043373 -0.023685874006879583 24 24 0
-0.9581301259998978 0.3457465243424826 21 24 0
0.8802795490834988 0.13705351966501733 15 24 0
0.3977317126996472 0.22098897009717575 19 24 0
-0.4656380069306299 -0.34388565555976225 15 24 0
-0.4656332295261938 -0.3438851990356934 15 24 0
0.3897286489301259 0.18812125307894387 26 24 0
0.3872214684675377 0.22239614215025696 15 24 0
0.04087075698729684 0.22214175780355963 17 24 0
-1.0715420327463978 0.36850629918692457 15 24 0
-0.6806959222405743 0.31578133702944394 20 24 0
-1.0463257805973196 0.3666679126770799 18 24 0
-0.9062594504351981 -0.38350571269551403 25 24 0
-0.9062595331867845 -0.3835057195965929 25 24 0
0.3872130868400746 0.22238202138390512 15 24 0
1.1306604045090085 -0.10654942955872486 16 24 0
0.3579227613671733 0.188248644871158 15 24 0
-1.0848084881688067 0.3589310676186575 22 24 0
0.45841538274025484 0.14035011581422163 19 24 0
0.6552343037015476 0.18564087954689842 15 24 0
0.13639306270791202 0.2544177808010162 17 24 0
-0.6510123679449562 0.3327488228909415 19 24 0
0.7478578742065813 0.07742577259144823 15 24 0
-0.2588374945948299 0.29787196815966294 19 24 0
1.1210666428116614 -0.09917173924856616 26 24 0
-0.8586783618515722 0.3363199969617073 25 24 0
0.8507903158547154 0.15150441984412205 18 24 0
0.619815755107763 -0.21210096657155791 15 24 0
0.6253584075428881 0.1269986453445644 15 24 0
0.6253566663534038 0.1269991977626236 15 24 0
-0.8185958256666381 0.33089683297344796 16 24 0
-0.6045540167785047 0.30712149730171223 29 24 0
-1.068380964521625 0.35719323668492625 15 24 0
0.6648504121601984 -0.0406956366594519 19 24 0
1.0861865877463417 -0.1113847771429953 15 24 0
1.2166815977774057 -0.0712943571613615 17 24 0
0.7366500877652884 0.16956289734021968 21 24 0
0.7982648761067986 0.158485870592113 23 24 0
-0.32098893803910855 0.27279363641658405 24 24 0
0.6482332997703216 0.17167773769427924 15 24 0
0.4552263995844492 0.2047243167302085 21 24 0
1.0861852421066414 -0.11138851989101145 15 24 0
-0.4930233078721684 -0.3456908063978383 18 24 0
0.9140340875222961 -0.16233169932425282 20 24 0
-0.10568626372187381 0.2822028684972708 19 24 0
-0.5301218061473839 -0.2715255903527236 15 24 0
0.87868088531877 0.13104791938764832 15 24 0
0.9560600540294547 -0.15299764039019026 15 24 0
-0.906297497943389 -0.38339964000768395 25 24 0
-0.5613794177026853 -0.27506766007373806 23 24 0
0.19367996880830643 0.19579328815972633 16 24 0
0.8824305132268526 0.14509811594552138 15 24 0
1.2722419156078197 -0.006904639259977772 20 24 0
-0.8868679068972624 -0.38188315635538883 18 24 0
-0.928485960897141 0.3438691458594469 22 24 0
0.670086927590706 0.0620692695987159 22 24 0
-0.7465943589747475 0.32402692866803273 22 24 0
1.1386187368945255 0.08055938239216867 19 24 0
1.1386186472084237 0.08055941310749545 19 24 0
0.6489312334208515 0.07447592939491376 21 24 0
0.6489314021962967 0.07447584027787786 21 24 0
-1.2775718256991022 0.37997939258289276 17 24 0
0.6848679125654616 -0.204772209888417 18 24 0
0.7451486945518248 0.0708942269664451 15 24 0
0.7451508477246348 0.07089291223806506 15 24 0
-0.8324570485265342 -0.3772245084992392 15 24 0
1.0861880939649455 -0.11138407423963129 15 24 0
0.7775477531245484 0.15029568990315492 15 24 0
0.8786879156570303 0.1310393490878582 15 24 0
0.8786795149106014 0.13104106361219628 15 24 0
0.6653818785694849 -0.03955664911365612 19 24 0
0.37461162121965624 0.20740354723454427 15 24 0
-0.869228273273902 0.33746463011632866 25 24 0
1.0861889397716396 -0.11138152804564894 15 24 0
0.29832660483319023 0.1759070528919103 16 24 0
-0.38463929985453205 0.3101103778785733 18 24 0
-0.11766394790727656 0.28343969609450576 21 24 0
1.1029849468217405 -0.11538919140251569 17 24 0
0.6076760569853615 0.09344843494073893 15 24 0
0.7074350785041164 0.018165106461184556 19 24 0
-0.466375302225305 -0.34312031351372424 15 24 0
1.1432810227775418 0.05812209180950924 15 24 0
-0.9062976687819353 -0.3833996106492934 25 24 0
0.9390716631243169 0.13124776409343003 20 24 0
-0.5948735465613432 0.30683832760819224 29 24 0
0.8819674243534851 0.14337447723025495 15 24 0
0.6526438697007512 -0.20999823756918432 17 24 0
1.0828869235838448 -0.12089879081859296 15 24 0
1.272711567069917 -0.0103564553606262 18 24 0
-0.5301332231996377 -0.271511657051239 15 24 0
0.3886922228217793 0.2241729298247717 15 24 0
0.33907166217243934 0.167540362719799 15 24 0
0.410096304928413 0.22131279332521006 20 24 0
0.8786818896744353 0.1310473507521693 15 24 0
0.8786889409056717 0.13104591166253243 15 24 0
0.521636622548163 0.12222026888256855 17 24 0
0.9009564802811404 0.1415265224635402 19 24 0
0.6176644850951941 0.1891770803734251 16 24 0
0.4660341295092125 -0.2379122569265684 20 24 0
0.6952494007238031 0.041199598162322444 20 24 0
-1.1080664055001253 0.3636381705786433 17 24 0
-0.5333367167944961 -0.27187541911325847 24 24 0
-0.5333363089041446 -0.2718753724371147 24 24 0
0.19442514756331572 0.19626995332489608 16 24 0
-0.46597853430101793 -0.3435275318753221 15 24 0
-0.529859962983894 0.3236102500290841 18 24 0
1.078700943956286 0.09917368881318324 19 24 0
-0.5599201991889008 -0.2749146204977072 24 24 0
-0.5599203830708238 -0.2749146412843446 24 24 0
-0.8359317177819336 0.3338469073341508 18 24 0
-0.13528837328725218 0.2836902174751175 18 24 0
0.11489974472742735 0.25620605978292194 19 24 0
0.1149000257220421 0.25620602721167546 19 24 0
1.1409510122340718 -0.09130901573895188 24 24 0
-0.020346580924271766 0.27305148613139213 21 24 0
0.8799925781325378 0.1359532956048849 15 24 0
0.7478540987989414 0.07742737528835247 15 24 0
0.39275845242691076 -0.2455786076754953 15 24 0
1.0513106657933364 0.08950025584872642 15 24 0
1.0513093369802087 0.08950064037283807 15 24 0
-0.7180823276506576 0.34013523444999955 16 24 0
0.8823976100232175 0.14494345181071636 15 24 0
0.8823911235844093 0.1449447537218742 15 24 0
1.0371717532020481 0.10214642680859108 17 24 0
-1.2675260394629964 0.3814846591224727 18 24 0
0.7829365007629604 0.1637593213814568 15 24 0
0.060512667833563655 -0.2874435276594848 20 24 0
0.8799928873548828 0.13595369021150555 15 24 0
0.879983446499254 0.1359555794878018 15 24 0
1.0861834664937058 -0.11139726899571949 15 24 0
1.0861820532290078 -0.11139773277001176 15 24 0
1.024316727794555 0.113709832868835 18 24 0
0.783081857246423 0.1641312509542378 15 24 0
0.7830814574374405 0.16412974786375958 15 24 0
0.6339622120106813 0.08193368735277146 23 24 0
-0.5783019213001411 0.32797443856428526 19 24 0
-0.3551449847210482 0.3072414065254652 17 24 0
0.31421045890676763 -0.14770211916741835 17 24 0
1.2107080176919256 -0.07425894574976367 19 24 0
0.45327924572379535 0.1416648601407785 21 24 0
0.4532791854582564 0.1416648754898453 21 24 0
0.3926313456568049 -0.2457415195500435 15 24 0
1.10303896116815 -0.11523035488094557 17 24 0
1.0861008583160676 -0.1116359660398388 15 24 0
-0.8325774394983827 -0.37690576915961316 15 24 0
0.4028383231935471 0.15331917911633455 30 24 0
0.926128840833074 0.12085152732902238 29 24 0
1.1779039731161265 -0.08885943393026498 22 24 0
1.1779038687565186 -0.08885947677027796 22 24 0
-0.4830314849426752 -0.26606148861183093 17 24 0
-0.4830307622334028 -0.2660614041819334 17 24 0
0.060512475775656084 -0.2874434804834513 20 24 0
0.933293245081739 -0.15269511738859218 17 24 0
0.9332941518030822 -0.1526949091755091 17 24 0
-0.9031127476953769 0.3536004228464402 15 24 0
0.6076505820113418 0.09340075975609526 15 24 0
-0.7485516542170577 0.34277759466664753 17 24 0
-0.4930155388412713 -0.34569898431919394 18 24 0
-0.9030999618213779 0.3535750011209995 15 24 0
1.2198316780190421 -0.06913208115180096 20 24 0
1.0861877058106935 -0.1113814914000405 15 24 0
0.4766335391608899 0.13557467711882706 19 24 0
-1.1102971098761016 0.37140150701073366 17 24 0
-0.9306001732300064 0.35770624323019046 18 24 0
-1.0715528019924692 0.3685474893786477 15 24 0
-0.8962988094373396 0.33920654018316077 15 24 0
0.9560587786043786 -0.1530012664400793 15 24 0
0.779368228747688 0.15484346600703233 15 24 0
0.7793704089985313 0.154843080883775 15 24 0
-0.8963275455163419 0.33925616613304255 15 24 0
0.1494682291593972 -0.276881756042444 17 24 0
1.246922631929875 -0.0515036986240176 25 24 0
0.3632235392400819 0.19425039674070688 15 24 0
0.6253695851680542 0.1270199187291425 15 24 0
0.5009641815885755 0.12889507040862647 16 24 0
-0.301950531420057 0.2703388766076575 24 24 0
0.004175447219623458 0.22787828954498718 19 24 0
0.880274747057932 0.1370499340490576 15 24 0
-0.9040461728280326 0.355582589710373 15 24 0
-0.9040433295526832 0.35558236185015707 15 24 0
0.8819253553909857 0.1432200987297001 15 24 0
0.39275747499011043 -0.24557986246472222 15 24 0
-0.3479653547111141 0.2762284570743207 18 24 0
1.1418210977405134 -0.09094714219688911 25 24 0
0.3051296409955717 0.21024689167679106 23 24 0
1.1433482136270607 0.058327605096097725 15 24 0
0.6542341352622786 -0.20634522072106698 17 24 0
-0.913784956587407 0.3422832715769653 23 24 0
-0.9137846594190469 0.34228323950535805 23 24 0
0.8802832715259378 0.1370482489375559 15 24 0
-0.1352873994475982 0.2836901406795319 18 24 0
1.2722419130694373 -0.006904586982442629 20 24 0
0.6700867881646297 0.0620694376329023 22 24 0
0.9858581537261708 0.12301959966536022 19 24 0
0.4909481612321072 -0.10643827451467629 15 24 0
-0.2794220823326015 0.29991070288212734 17 24 0
0.38972818934054615 0.18812055062255703 26 24 0
-0.8677846238356165 -0.38026264939687704 17 24 0
-0.13184196483624747 -0.3102810159598926 20 24 0
-1.0708146707839623 0.3658982027207583 15 24 0
0.6182281943740185 -0.21543431664456048 15 24 0
-0.6819381575070937 -0.36338457485979464 28 24 0
-0.46636252535039674 -0.34312768264817867 15 24 0
0.3390721455281234 0.1675409072287113 15 24 0
0.6076730881912525 0.09344677252888446 15 24 0
-0.5599298198385928 -0.27490262777331465 24 24 0
1.1923323051946237 0.05972217479299881 19 24 0
0.8585208843316525 0.15003425368233128 20 24 0
-0.561379075835769 -0.27506816159291436 23 24 0
0.34997601970098136 0.20973796799739333 18 24 0
0.3499765331820682 0.20973792318781342 18 24 0
-0.4663701027857163 -0.3431199336711534 15 24 0
-1.173976563976367 0.3758727990265333 20 24 0
0.2272257123367152 0.19024290405579533 21 24 0
0.3631165634620283 0.19412377952451018 15 24 0
0.33592190108018 0.23106071573790565 18 24 0
0.6253393345939232 0.1269609853102846 15 24 0
0.8802732544278052 0.13703989067523076 15 24 0
0.8802809525696681 0.1370383685592482 15 24 0
0.3926280263754048 -0.24574198985203044 15 24 0
0.39087373459990876 -0.24798697946222756 15 24 0
0.8816468659327049 0.14214716012333214 15 24 0
-0.8716079508034272 0.3377244025669617 23 24 0
0.3564955176860676 0.19579291849985664 22 24 0
0.8799865867377968 0.13595449535658302 15 24 0
0.8799895164764675 0.13595390906211782 15 24 0
0.6076490544364596 0.09340137850466496 15 24 0
-0.7291269154710335 0.3411243212426902 20 24 0
-0.5333366141691669 -0.2718754822120924 24 24 0
0.7774996556075359 0.15017819325975273 15 24 0
-0.03224026767597945 0.27436342825518667 19 24 0
0.7477559250036815 -0.043204736307279154 18 24 0
-0.5301240928494084 -0.27152286070733433 15 24 0
-0.6049806417702156 0.3080073182623099 29 24 0
0.6299264870140016 0.0838116437971813 25 24 0
0.6840915278613694 -0.07170730364501558 15 24 0
0.5754088335040679 -0.22200067429495 19 24 0
-1.1102725716114532 0.3713162962464025 17 24 0
-1.1102719681678253 0.3713162526369937 17 24 0
0.7691350908797662 0.16381322352871328 19 24 0
0.13618057574084247 0.25431737497523504 17 24 0
0.9865563407123763 -0.1463595017771934 19 24 0
0.986556640767506 -0.14635943112076436 19 24 0
0.777547565590348 0.15029555226868638 15 24 0
-0.9212812811743721 -0.38469362793796735 26 24 0
-0.9212813033143038 -0.38469362989745953 26 24 0
0.9099465418145904 0.13620912161683035 22 24 0
0.909946495590664 0.13620913156665443 22 24 0
-1.1094218743674367 0.3683536407314412 17 24 0
0.4642321062898546 0.20355063728887504 24 24 0
0.46423192287540366 0.2035506614648593 24 24 0
0.37472641897532416 0.20753788441514834 15 24 0
-0.5599209856404445 -0.2749138853233227 24 24 0
-0.5599208090377905 -0.2749138653619631 24 24 0
0.6544719118650778 -0.04673609539441631 20 24 0
-0.8963239122595145 0.3392557814358003 15 24 0
-1.1439202375585087 0.3695130261533592 25 24 0
0.38039471567932637 0.21422320486559016 15 24 0
-0.5599203353140946 -0.27491449774087995 24 24 0
-0.5599204501924798 -0.27491451072688705 24 24 0
0.7451510248047906 0.07089330122962195 15 24 0
0.3710631013507509 0.2264658666699904 20 24 0
1.0513147157396034 0.08951088738542308 15 24 0
1.057122678955326 0.10516764423291879 15 24 0
1.0571211361269564 0.10516806076368779 15 24 0
0.31302657444779713 0.23376125768959635 23 24 0
0.39275484997254334 -0.2455825730591241 15 24 0
0.39275248935806395 -0.2455828972787532 15 24 0
0.6891716335864078 0.04729047084542472 23 24 0
-0.9742545672359638 0.36016192529581015 23 24 0
0.484449517157145 0.21106476934012736 16 24 0
0.8825018694487671 0.14533385937195487 15 24 0
0.3927567029862964 -0.2455808635099992 15 24 0
0.9558941615986765 -0.1533951636188627 15 24 0
0.004173932408148645 0.22787812203869331 19 24 0
0.9586562603006767 -0.14673906069089251 15 24 0
0.9586587890451049 -0.14673845376473635 15 24 0
0.388692576596415 0.2241739661369274 15 24 0
0.4090308116060103 0.1524865575044486 30 24 0
0.6076746609293577 0.09344610651627812 15 24 0
1.0552363212177505 0.10006950230976491 15 24 0
1.078672011728656 0.0990930697616732 19 24 0
0.9305583582158578 -0.15895618258672642 17 24 0
0.13856752338923314 0.20546111792770574 17 24 0
0.17202481800941538 0.19969795683332237 18 24 0
-0.854944029995497 0.33479776364488895 17 24 0
1.0828867853165305 -0.12090315918218525 15 24 0
0.5581329013362991 -0.08625610150709667 20 24 0
-0.9031116118956082 0.35359928047468636 15 24 0
1.1199176996045876 -0.09960267668761393 18 24 0
1.1199172630830625 -0.09960283999588702 18 24 0
-0.5599300211065139 -0.2749026505656824 24 24 0
-0.9038314056543664 -0.38329900859392346 25 24 0
1.0571217943687201 0.10516567643352623 15 24 0
-0.6821199118318944 -0.3639612952209754 28 24 0
-0.793035598752513 0.3465028253701438 21 24 0
1.0551595443817294 -0.12910202862042092 19 24 0
-0.8999604938806804 0.3407923743269518 24 24 0
0.6253389695341588 0.126960469408455 15 24 0
0.7366501594566612 0.16956284863571858 21 24 0
0.7077916281900964 0.012691986839236814 21 24 0
0.5625071837044406 0.1099978260819563 18 24 0
0.5625068487006964 0.10999793883189384 18 24 0
0.31420901874569723 -0.14770390614930287 17 24 0
0.4874461988368774 0.2004613891950786 23 24 0
0.6928285196173724 0.17703222752162753 20 24 0
-0.5807366984254704 -0.3547111438178312 20 24 0
0.5395932180211458 0.19329304927187482 25 24 0
0.8092775455556203 0.15642625076649597 22 24 0
1.1210665729828548 -0.09917194097998538 26 24 0
0.9964402399994908 0.11205075058183275 18 24 0
-1.0554742644214168 0.36642644690065135 23 24 0
0.4719892901929732 0.21285309531701857 20 24 0
0.7824180454091352 0.1624684701734798 15 24 0
0.782420741948434 0.16246798192339854 15 24 0
-1.2786263951437515 0.38116400264606193 25 24 0
-1.1272071142780127 0.36602395587315384 18 24 0
0.6253461688133863 0.1269786225990738 15 24 0
0.263956302967701 0.24013919515303966 19 24 0
0.7404703100402965 -0.19151712637015808 18 24 0
0.38852752833108317 0.22397088723105188 15 24 0
0.5195498069909128 0.12352492723157321 21 24 0
0.8786493478230079 0.1309313028546689 15 24 0
-0.48301573533003817 -0.2660792166007241 17 24 0
0.5754086999522018 -0.22200087637383983 19 24 0
0.8664135841715528 0.14853599257916528 19 24 0
0.3797572348723671 0.21346744723423183 15 24 0
-1.2805613514800818 0.38148639713750654 20 24 0
-0.020196225391526063 0.2730559278183742 21 24 0
-0.3452179047854536 0.2758970721360155 25 24 0
0.8823978554129567 0.1449404743349644 15 24 0
1.1090529233602795 -0.10356118497500634 24 24 0
-0.561379058640084 -0.2750681596392458 23 24 0
-1.1094045919630622 0.36829494750425407 17 24 0
1.1432763867537612 0.058104587559195064 15 24 0
0.3109405657499191 0.21195110370593487 20 24 0
-1.2803740677701552 0.3807948709697076 20 24 0
-0.8185965177209286 0.3308963817593988 16 24 0
0.6182569351539068 -0.21537295714745663 15 24 0
0.6182625028082286 -0.21537208952208411 15 24 0
0.2983712539281801 0.1759491580722333 16 24 0
-0.8963044855795729 0.3392140406153256 15 24 0
1.2276369061514145 0.0005258596013171318 18 24 0
1.2276369708777504 0.0005257373586221325 18 24 0
0.683829465344642 0.05198592884139047 21 24 0
0.7797324844622302 0.1557461759383408 15 24 0
0.7797296776417072 0.15574666820173275 15 24 0
-0.3028068723049329 -0.24414475465600088 17 24 0
0.38842261351515295 0.2238477310483326 15 24 0
-1.071555937771772 0.36855656734134995 15 24 0
1.26659795038554 -0.03159326166348337 18 24 0
0.49100790472118555 -0.10634148964602669 15 24 0
1.0787053670210895 0.09918641696449348 19 24 0
1.1210727368111182 -0.09915351349068316 26 24 0
0.3906659190879862 -0.24825601399395525 15 24 0
-0.1318425957181182 -0.31028087255924053 20 24 0
0.8816458844172724 0.14217395188734927 15 24 0
0.8816541029793165 0.14217225498925423 15 24 0
1.269529344114981 -0.0009704590572546222 17 24 0
0.6951985553136063 0.04108723605569604 20 24 0
0.3109417625982409 0.2119522802858576 20 24 0
-1.1802548326204283 0.3689005106334259 21 24 0
0.6542345273957435 -0.2063440675681135 17 24 0
0.3076942312184446 0.20879065274220754 20 24 0
1.1385819961117862 0.08044754393358373 19 24 0
-0.5096305879768543 0.29682148709927586 18 24 0
1.0860996472206426 -0.11163615307387027 15 24 0
0.4910112786824831 -0.1063405817389475 15 24 0
0.38842294897136387 0.223848006253223 15 24 0
0.38842573519872914 0.2238476372214617 15 24 0
1.1296435869384303 -0.10680834896084775 25 24 0
1.1296434610806327 -0.10680839087206906 25 24 0
-0.5301261856072178 -0.271520386745314 15 24 0
0.5458750269365034 0.20010634583875034 16 24 0
-0.17269909612103665 0.25367155498831656 19 24 0
1.1149241664897238 0.08827298100551029 20 24 0
0.48842518608381563 0.1324223431939949 18 24 0
0.6544715548021186 -0.04673696144995073 20 24 0
1.1400984998608517 -0.10319438808379218 19 24 0
-0.8325744397746152 -0.3769076491623194 15 24 0
0.5469712506708523 0.19145507958974523 24 24 0
-0.4656283695212023 -0.343889843851775 15 24 0
-0.4656338482870675 -0.343890367418294 15 24 0
1.1923599443320745 0.05981016113424131 19 24 0
0.3745919410558977 0.20738067780537517 15 24 0
-0.46637388565911886 -0.3431215245842911 15 24 0
0.9996722192098235 0.1196733257767271 18 24 0
-0.7839096769003905 0.3281512161021926 21 24 0
0.39066631802641 -0.24825135850981364 15 24 0
1.1030762109897105 -0.11512069459840946 17 24 0
0.8816399390305991 0.14214859341327984 15 24 0
-0.4038681216735634 0.3111508433914921 16 24 0
0.6155823687240831 0.09017904611610027 18 24 0
1.1128192557245715 -0.10221784367967326 19 24 0
0.2825450754272063 0.17905549874788668 18 24 0
0.9306300305524627 -0.15879208393310004 17 24 0
1.0191876010627712 0.11025314239790891 21 24 0
0.392758734489191 -0.24557844279460458 15 24 0
0.3885247268711553 0.22397125829392606 15 24 0
0.8802807959351483 0.1370350213385586 15 24 0
0.7774975106941837 0.15017858575123297 15 24 0
0.8824305219377805 0.14509844735143318 15 24 0
0.8461096624228063 0.1374101024111007 18 24 0
-0.4940041103673569 0.32033214806591903 18 24 0
1.03827807244688 0.10503632906164098 17 24 0
1.0382775935963966 0.10503646342478061 17 24 0
1.0571221928575414 0.105166425928373 15 24 0
-0.5807364682372484 -0.35471129255260564 20 24 0
-0.5333360847628902 -0.2718759947233238 24 24 0
-0.5333359636876583 -0.2718759808676293 24 24 0
-0.48302997216991816 -0.26606297681989777 17 24 0
0.6228491268150658 0.12218901725340288 15 24 0
-1.108066099496904 0.3636381835637524 17 24 0
0.9329785969430664 0.12493325850639043 20 24 0
-0.9254066778476365 -0.3851205974642071 25 24 0
0.7415230948597364 0.16871248228874627 20 24 0
0.4908022865363851 -0.10666495771090129 15 24 0
0.6183691074642114 -0.21514603209262315 15 24 0
0.6183652036741282 -0.21514664100477165 15 24 0
-0.9062961093054617 -0.38340391204227636 25 24 0
-0.9062959822016677 -0.38340390078875125 25 24 0
0.3897286766168372 0.18812126054866551 26 24 0
1.0787054879354694 0.09918673979588176 19 24 0
0.9560608377492616 -0.15299714516682783 15 24 0
1.0319335838450374 0.1067467633018354 19 24 0
0.3076955370685351 0.20879191925174984 20 24 0
0.46508987851676803 0.20342842372812842 20 24 0
0.882391087773994 0.14494183271022607 15 24 0
0.8816540012068527 0.14217425322709507 15 24 0
-0.6999972385713602 0.33863814015880417 18 24 0
-0.5544577071311777 -0.27428236875182577 18 24 0
0.3927543335488661 -0.2455834741017534 15 24 0
0.3927515556691809 -0.2455838556296016 15 24 0
1.0513132464836867 0.08951131273428897 15 24 0
0.3886945919891623 0.22417310474187183 15 24 0
0.3886920520310795 0.2241734411941058 15 24 0
0.7436230823036775 0.1619589983001125 16 24 0
-0.9067549611388509 -0.38343999420559516 27 24 0
-0.9067549447350692 -0.38343999275602964 27 24 0
0.5754084384277118 -0.22200073404734752 19 24 0
-0.9218676511319865 -0.3848311156033583 28 24 0
0.3897284150941008 0.1881208371553092 26 24 0
-0.9229587538533908 0.3420496942488206 18 24 0
0.3872136077554068 0.22238323374247188 15 24 0
1.0571184388373758 0.1051603361517982 15 24 0
1.0571196923439499 0.10515999771276353 15 24 0
0.8802710140444441 0.13703695925343662 15 24 0
0.3632015153576008 0.19422492529887253 15 24 0
-0.7291266227057466 0.34112376378045167 20 24 0
0.6545310872539948 0.18423183864008622 15 24 0
0.6545290242353583 0.18423216978971932 15 24 0
1.216843869833764 -0.07075572364499406 17 24 0
0.3908790517305873 -0.2479834722705085 15 24 0
0.6076738442633778 0.0934484772225529 15 24 0
0.6076755118378578 0.09344780209565721 15 24 0
0.9559210525823403 -0.15332307561202496 15 24 0
0.9559251059130592 -0.15332216808887086 15 24 0
0.5471023378103023 0.20213336937696935 16 24 0
1.1444774544177945 -0.08983161184770727 19 24 0
0.796395295656862 0.1617350001866922 19 24 0
0.9558987207903995 -0.15338435822731947 15 24 0
0.9560591055685609 -0.15299760319469555 15 24 0
-1.272274250542954 0.37921324369010795 19 24 0
-1.071543760668796 0.36851209203949825 15 24 0
0.6482300808905789 0.17167079211675995 15 24 0
0.7775444555670444 0.15029627699445514 15 24 0
0.491009802272808 -0.10633915001082204 15 24 0
0.3140117960158188 -0.14790450969441807 17 24 0
0.3140103834177551 -0.147904796701536 17 24 0
0.2186871468827432 -0.16609181056418976 18 24 0
-0.8615564045625003 0.336632428952547 25 24 0
1.122108106685526 -0.09877918836764961 26 24 0
-0.6470137481131945 -0.3607868455711279 28 24 0
0.6076738427644566 0.09344756078885821 15 24 0
1.1923323382499154 0.059722217502304276 19 24 0
1.2727115864693033 -0.010356394817989762 18 24 0
0.6482301739829428 0.17167097001216255 15 24 0
-1.0715561631619899 0.36855728748015815 15 24 0
0.374599195957994 0.2073920872283831 15 24 0
-1.2780586701327248 0.38177356867868106 17 24 0
0.795443290862119 -0.18136745106794078 28 24 0
0.38865368099768816 0.22412790149637293 15 24 0
0.38865756076455416 0.22412738750606165 15 24 0
0.618362480846118 -0.215150021281978 15 24 0
-0.5948533552227924 0.30681327671136227 29 24 0
0.881976669711022 0.14337259512593023 15 24 0
0.4753199886316832 -0.13035253855748552 15 24 0
0.4753229884604181 -0.13035186482844852 15 24 0
-0.2342733573861344 0.29382368527826536 18 24 0
-0.2342726649044584 0.29382361569699333 18 24 0
1.1221143290300668 -0.09876052546033913 26 24 0
0.5668701024220695 0.1969713006700207 17 24 0
1.0232232452629513 0.11094046675125595 18 24 0
-0.8018192979262192 -0.3745645975982715 19 24 0
-0.8018204222495474 -0.3745646956151413 19 24 0
-0.8963079740479812 0.33921424204368467 15 24 0
0.8585208693471243 0.1500342398748785 20 24 0
0.9406972126021649 0.13315949369450927 20 24 0
0.684091989971189 -0.07170744611624717 15 24 0
0.6299264884432867 0.08381164213763125 25 24 0
-0.30280557508558464 -0.24414457069154694 17 24 0
0.13812783820928207 0.25523958005261627 17 24 0
0.6253365509544123 0.1269612364943075 15 24 0
1.143349141700631 0.05832681668460532 15 24 0
0.4611310129645061 0.20395892908196453 22 24 0
0.4611311159184989 0.20395891554617324 22 24 0
0.39066253471451007 -0.24825634318495665 15 24 0
1.0513697791517846 0.08965945005468617 15 24 0
0.8786492625310208 0.13092149264063344 15 24 0
0.8786550368579209 0.1309203134485741 15 24 0
0.49080303794625874 -0.10666393948891065 15 24 0
0.6228508124325318 0.12218847691144716 15 24 0
1.1432754063622406 0.05810499427356589 15 24 0
0.3735868378502561 0.19184484164608387 19 24 0
0.3906631435893843 -0.2482554334431737 15 24 0
-0.8677861870938774 -0.380262269572594 17 24 0
-1.1291363201926967 0.3727405007939648 18 24 0
-1.1291365260424138 0.3727405154864895 18 24 0
-0.17278839893977643 0.25370665878717585 19 24 0
0.4908492855495151 -0.10659098154891088 15 24 0
-0.9205821579630232 -0.38463347681842297 27 24 0
0.4909458692664098 -0.10643895799166998 15 24 0
0.8802775031674133 0.13704946465229978 15 24 0
0.612963577352408 0.09121920996695118 23 24 0
0.5746415127949193 -0.08091652686373839 17 24 0
-0.9237011460822734 -0.3849087623434718 27 24 0
-0.9237011690204772 -0.38490876438707783 27 24 0
0.8823923437307014 0.1449412259200544 15 24 0
-0.34457164717454036 0.3062619653873839 20 24 0
0.6198140532399711 -0.21210100024197986 15 24 0
0.11816275783713853 0.25756021896211795 19 24 0
0.7478572982858265 0.07742573990632153 15 24 0
-0.5376970747146959 -0.27237397255385176 26 24 0
0.5863522037688583 -0.2203420624842191 17 24 0
-0.21014944247602682 0.2588084357870787 17 24 0
0.7830689456646506 0.16409275147739028 15 24 0
0.6182296245516532 -0.21543308405355832 15 24 0
0.6182324366874331 -0.21543264586356423 15 24 0
1.057119388712846 0.10515929454306962 15 24 0
-1.2549032216043143 0.3770833628885258 24 24 0
0.3746086988766235 0.20740352150273922 15 24 0
0.1494641492408493 -0.2768824603962495 17 24 0
0.7639026152327268 0.16752524205655409 17 24 0
0.8113845091107996 0.1589963034352996 19 24 0
0.9009568189127419 0.14152650389637106 19 24 0
-0.9254060769391633 -0.38512229426239036 25 24 0
0.8823914162237605 0.14494490813579797 15 24 0
0.8824881078052162 0.14527498722659768 15 24 0
0.8824791850433243 0.14527677610723946 15 24 0
0.938002140355646 0.13003598035300173 20 24 0
0.8786900772396883 0.13104594185435667 15 24 0
0.8627934610426045 -0.16803111166047985 18 24 0
0.3927538048370283 -0.24558128306637614 15 24 0
-0.48301363494355615 -0.2660806597693798 17 24 0
-0.8266124156160409 0.34747973170288865 16 24 0
-0.8963134111386358 0.3392270724345452 15 24 0
-0.5301214461331163 -0.2715245662527833 15 24 0
1.1359733175947628 -0.09335080867307714 25 24 0
0.9009699610426084 0.14159847556383798 19 24 0
0.9145443366707937 0.13873761425603334 20 24 0
1.1204261910791435 -0.09939604928103016 26 24 0
0.005129695904903311 0.2702884306253599 18 24 0
0.005128928176159951 0.27028851504986273 18 24 0
-1.070815199436294 0.3658949672994097 15 24 0
-0.3210148771869785 0.27281437773427003 24 24 0
0.49101214679819727 -0.1063393638910289 15 24 0
-0.5599210246290528 -0.27491381926926006 24 24 0
-0.5599208737159688 -0.2749138022117917 24 24 0
1.1029848977189256 -0.11539022922886923 17 24 0
1.2724892146948363 -0.006043792423786049 20 24 0
0.6840861342044663 -0.07170964242117196 15 24 0
-0.29947841236790534 0.2700358420174362 20 24 0
0.1373150696658408 -0.27835551164176786 21 24 0
0.7412746777652096 0.15649363657978646 16 24 0
-0.9137848855004935 0.34228326298152645 23 24 0
-0.9137847295755233 0.34228324615347544 23 24 0
0.13774975182133203 0.25505927984536164 17 24 0
0.5826903033749447 0.1871372182196303 25 24 0
0.7117980202380336 0.17480709311866421 24 24 0
-0.5301358151433959 -0.2715146693621579 15 24 0
0.7830668596551748 0.16409315638221808 15 24 0
0.7830693175453375 0.16409271696049174 15 24 0
0.7830841287658398 0.164129869257962 15 24 0
0.783081704374075 0.16413030260690079 15 24 0
0.39275521228807747 -0.24557892179089968 15 24 0
0.7975237462338005 0.15862359560514877 21 24 0
-1.2805617973604717 0.3814879464770709 20 24 0
-0.9254069451331651 -0.38511974344508865 25 24 0
-0.5536334309785972 -0.3521948088461364 19 24 0
-0.5536345828772984 -0.3521949162014671 19 24 0
0.37753648748932384 0.2236868901959397 19 24 0
1.06776122844342 0.10215879164418815 19 24 0
0.3908759590368552 -0.24798365057943786 15 24 0
-0.33538916712935396 -0.24828293252528913 22 24 0
0.969410600771797 0.12276191551785696 15 24 0
0.6253563535621348 0.12699869168002043 15 24 0
0.3906667780219927 -0.2482543628112231 15 24 0
1.1409507098848222 -0.09130968798978474 24 24 0
1.140950808997233 -0.09130964685626126 24 24 0
0.9980081476590779 0.1157441162395342 18 24 0
-0.3445716522864704 0.30626190274069404 20 24 0
-0.3319840505492871 0.27421898750100027 19 24 0
-1.068383338542903 0.3572016339152091 15 24 0
-0.7335379484010334 0.33980466771698026 18 24 0
0.811722587505456 -0.17824325722971493 28 24 0
-0.5948723076340725 0.3068367786915737 29 24 0
0.7726064963008668 0.16409133887239719 23 24 0
-0.8359320681340209 0.3338475959439659 18 24 0
0.8819738348153597 0.1433735028864354 15 24 0
0.8819706837666386 0.1433741453239701 15 24 0
0.985862909484252 0.12303039735396853 19 24 0
0.9858631458993078 0.12303034204861349 19 24 0
0.6879605291524299 0.048408437817259876 20 24 0
-0.6045543116768815 0.30712212119522236 29 24 0
1.0828170567043343 -0.1211000979879908 15 24 0
1.0828182567725928 -0.12109975030770652 15 24 0
0.8786874009555657 0.1310392673417047 15 24 0
0.8786799357783526 0.13104079092439647 15 24 0
-0.6049803647722265 0.3080067986928747 29 24 0
0.6183094952712277 -0.21527312694279668 15 24 0
0.618303969569897 -0.21527398862364347 15 24 0
-0.896295735657779 0.3391967777040047 15 24 0
0.8786594439167771 0.13092908853951868 15 24 0
0.8786497125838952 0.13093107576159438 15 24 0
-0.33538922663205917 -0.24828274145667678 22 24 0
1.237951054083739 0.03523961972286439 18 24 0
0.64448528742041 0.07685441543240701 20 24 0
-1.2549030954849547 0.37708290433289393 24 24 0
-1.0313015993224413 0.3533782892876434 21 24 0
1.1306598945291886 -0.10655058509831315 16 24 0
1.2166811511950595 -0.071294557518349 17 24 0
-0.8968849176498499 0.34043012730460087 15 24 0
-0.8968805190742888 0.3404296521132661 15 24 0
0.6072878088955866 0.09272556279303114 15 24 0
0.607289414498827 0.09272490921668086 15 24 0
-0.9234807905810304 -0.38488878082150974 26 24 0
-1.0683780711438986 0.35718233765971114 15 24 0
-1.2803745259584183 0.38079647592770355 20 24 0
1.140950916242959 -0.09130906037878028 24 24 0
-0.8324609730697877 -0.3772148068110427 15 24 0
-1.034266370491189 0.3657429087113898 21 24 0
-0.9229410306209976 0.3420136027571148 18 24 0
0.36320136744368353 0.19422445609099165 15 24 0
0.09394367453721135 0.2586235217441563 18 24 0
-1.2520167843371266 0.3807534082161441 19 24 0
-1.0385101148626108 0.35412706495777874 22 24 0
-0.6999975719410394 0.3386387149742492 18 24 0
-0.9188786012512627 -0.38458489201999324 28 24 0
-0.9188786148733485 -0.3845848931510826 28 24 0
1.1287626753883997 0.0837550264695172 19 24 0
1.1287628133262972 0.08375498081750325 19 24 0
0.9858632798642879 0.1230306109580531 19 24 0
0.9858630165910442 0.1230306725463268 19 24 0
1.1524654985192333 -0.09867891531076238 22 24 0
1.1090538779527226 -0.10355836367067199 24 24 0
0.8825008759511727 0.14534483654408106 15 24 0
0.8825033993629996 0.1453443308481 15 24 0
0.5746370664318401 -0.08092067594116213 17 24 0
-0.5333362723887848 -0.2718760161932455 24 24 0
1.1400392452313006 -0.10337484982737512 19 24 0
1.138618792197471 0.08055956006308214 19 24 0
1.1386187084849757 0.08055958873254185 19 24 0
0.14946775945502702 -0.2768820233826496 17 24 0
0.4909466040324205 -0.10643707380614519 15 24 0
0.3926312488438483 -0.2457416270211657 15 24 0
-1.0431940513078621 0.35461341990656553 18 24 0
-0.9211797731764526 -0.38468464484109405 28 24 0
-0.9211797610114023 -0.3846846437646327 28 24 0
-0.9062610513578819 -0.3835015361063492 25 24 0
-0.9062609373406195 -0.38350152662198267 25 24 0
0.6648508775579264 -0.040694631999517936 19 24 0
1.2222331953780097 0.04506939647356872 19 24 0
0.29832527321773616 0.17590664858133298 16 24 0
0.8786469696001907 0.13091911658232816 15 24 0
0.878655902092448 0.13091729244786307 15 24 0
1.192360061354937 0.059810567617104266 19 24 0
-0.9254061366962627 -0.3851220233400996 25 24 0
0.31446738971915794 0.17262396903479124 18 24 0
0.3144677760601273 0.1726238896597668 18 24 0
1.002448423343978 0.11066039169310067 24 24 0
0.13813492768563276 0.2552426295688346 17 24 0
-0.9188791389886475 -0.3845834176665102 28 24 0
-1.0783554970010079 0.3582616359864923 19 24 0
-1.055510608232173 0.3665618736698597 23 24 0
0.42312704212631935 0.14913105478356728 20 24 0
0.3142098300259235 -0.14770307775859856 17 24 0
-0.6930918337438817 0.3180467474629779 22 24 0
-0.48301506426209556 -0.26607913825990154 17 24 0
1.143345161179081 0.05831789123287389 15 24 0
-1.110297388840756 0.3714024154634523 17 24 0
0.8819259640303379 0.14322000752771982 15 24 0
0.9538408878930137 0.1303226420428299 19 24 0
0.9538412305426415 0.13032256603631992 19 24 0
0.6552077015582813 0.18559149517091222 15 24 0
0.6552097065078023 0.1855911763661751 15 24 0
-1.0436447451927733 0.35634016255516804 18 24 0
0.3632262544551433 0.1942497636938531 15 24 0
0.3908795178369683 -0.24798317398327496 15 24 0
0.6951983269700079 0.04108749538037513 20 24 0
0.2895064444798321 -0.1528081549218648 18 24 0
0.2895079664406858 -0.15280785490373053 18 24 0
-0.8276131114440712 -0.3764668268901091 23 24 0
0.5272147804198094 0.19502989704810855 25 24 0
0.7829905872464914 0.16390200895032625 15 24 0
-0.8963040907190344 0.3392070996799783 15 24 0
-0.5285896107404212 0.3218940910204246 18 24 0
-0.4663746941880475 -0.34312037805434986 15 24 0
1.0787009235175147 0.0991735839903164 19 24 0
0.6076753303637149 0.09344728323441773 15 24 0
-0.3245983749558797 0.2732565858515956 25 24 0
-0.9234552548114318 -0.38496088252535543 26 24 0
-0.9234552222391668 -0.38496087985909516 26 24 0
-1.071534489892196 0.3684792605319582 15 24 0
-0.886938980790696 -0.3816884549785802 18 24 0
0.7830818486431684 0.1641250956234769 15 24 0
0.933293913661822 -0.15269342976614153 17 24 0
0.374590052187285 0.2073816534514779 15 24 0
0.37459222010932053 0.20738143497584222 15 24 0
-0.6045546093007885 0.30712271670547736 29 24 0
-0.5613718197873956 -0.2750772106512736 23 24 0
0.8575690493986459 0.14706543042076384 20 24 0
-0.8869386765885092 -0.38168848862037447 18 24 0
-0.9223221697676666 -0.38478607024679634 22 24 0
-0.9223219946453788 -0.3847860547102224 22 24 0
1.2222330434418571 0.045068907502879195 19 24 0
-1.0463223037735512 0.36665411032119377 18 24 0
0.5572055470435735 0.1984204730943631 18 24 0
-0.561370778708003 -0.27507854003309545 23 24 0
0.3886540259237812 0.22412746104831452 15 24 0
1.1645702108034657 0.0711920728445892 17 24 0
-0.8191382972284804 0.33201316593126345 16 24 0
-0.8191390669704411 0.33201325006002663 16 24 0
0.9558945355142288 -0.15339429229544518 15 24 0
0.9558917259830962 -0.1533949211219413 15 24 0
-0.9205827397011094 -0.38463184346256957 27 24 0
-0.3532163109550236 0.30552011416598773 17 24 0
-0.9040434757831942 0.35557763971748474 15 24 0
-0.6045538934002525 0.3071212569183024 29 24 0
0.5021345044281065 0.19847597508552217 22 24 0
-1.0708270048879813 0.36594100479623215 15 24 0
1.158263565941825 0.051592258209460444 17 24 0
1.158263329565529 0.051592366010405434 17 24 0
-0.33539032646716804 -0.24828204053450345 22 24 0
-0.8963277779498999 0.3392567602215786 15 24 0
-0.5544567343080238 -0.2742834616440979 18 24 0
0.6481817341328131 0.17157631050657055 15 24 0
0.6481803673865614 0.17157652069986995 15 24 0
1.0861874993352651 -0.11138199730237057 15 24 0
0.3746086151494982 0.20740385069821526 15 24 0
-0.681597303789513 0.33538849480224214 19 24 0
1.0208853610198816 0.11451377102339075 21 24 0
-1.1264011573562496 0.363221828767853 18 24 0
-1.1264007667479976 0.3632217881327556 18 24 0
0.3872110229441855 0.22238355929484538 15 24 0
-0.15577044992392117 -0.3115550930898609 21 24 0
0.49101234009307615 -0.10633845247567604 15 24 0
0.49079845985122933 -0.10666679448807521 15 24 0
-0.5599203675264153 -0.2749146395271519 24 24 0
-0.5599202147341195 -0.2749146222549916 24 24 0
1.1386187836434982 0.08055958875967034 19 24 0
0.7393215649747059 -0.19560273348271737 18 24 0
0.3499767754845358 0.20973827228553657 18 24 0
0.34997640222090126 0.20973830486054704 18 24 0
0.6176739562056515 0.08923351598894587 23 24 0
0.7830836887007465 0.16412934904958523 15 24 0
0.5572050158470759 0.19842052575124017 18 24 0
0.36322012843008883 0.19424174648142997 15 24 0
0.36321610791923586 0.1942426836634001 15 24 0
-0.03431089046258606 -0.2075406282869707 22 24 0
-0.8677860025885828 -0.3802628746464647 17 24 0
-0.9306001424824345 0.35770680419646694 18 24 0
0.4908014832062001 -0.10666617386065692 15 24 0
-0.4663668560215299 -0.3431281796078145 15 24 0
-0.4663628791275543 -0.34312779448673575 15 24 0
-1.068912597769853 0.35909420576141027 15 24 0
-0.5333237722710868 -0.2718911339928306 24 24 0
0.747881708250035 0.07749225630056564 15 24 0
0.7478820753479178 0.07749307779516612 15 24 0
0.7478845721937137 0.07749167190394529 15 24 0
0.9407237048117008 0.13319131052525895 20 24 0
0.7074350331456108 0.01816535926445762 19 24 0
0.5968474862639734 -0.21873891329446193 19 24 0
0.5968478272668232 -0.21873886100528264 19 24 0
0.04087145362051553 0.22214186053572157 17 24 0
1.0861857414663538 -0.1113906492038733 15 24 0
1.0861843673786584 -0.11139110015284238 15 24 0
1.1491938564737085 0.0762010923593148 15 24 0
-0.8266117721573969 0.34748045987063814 16 24 0
0.47199514943498727 0.21286081326200718 20 24 0
1.057118108508433 0.10515514257426205 15 24 0
1.057116470420695 0.10515558486374328 15 24 0
-0.4830143766797384 -0.2660807463047635 17 24 0
0.29832607715367376 0.17590648668730677 16 24 0
0.37358641721160185 0.19184434848275536 19 24 0
0.3710629947451358 0.22646587107643584 20 24 0
1.0208853710389565 0.11451382473887747 21 24 0
0.6253581886476759 0.12699810893166305 15 24 0
-0.30275398422090666 -0.2441807875412923 17 24 0
0.3908768601936873 -0.2479864286187198 15 24 0
1.1090540544179324 -0.10355783723192405 24 24 0
1.2701996125562394 -0.02240512004436171 26 24 0
0.7451487503683122 0.07089469513518859 15 24 0
-0.5941367702723961 0.3059236047074687 29 24 0
0.6253459321469517 0.1269780591377751 15 24 0
0.8786487904952474 0.13091875109266096 15 24 0
1.0213132245175967 0.10611616964246978 18 24 0
-0.7930356682253663 0.3465029223303676 21 24 0
-1.071553668418368 0.36854835815387044 15 24 0
0.9559637227389252 -0.15322140877990478 15 24 0
-1.2780584162571595 0.3817726305854507 17 24 0
-0.46636817769886735 -0.3431218948040621 15 24 0
-0.4663728813741671 -0.34312235027896304 15 24 0
-0.1946363708223377 -0.23003702616432276 18 24 0
1.2640685517161783 -0.03525920954237793 20 24 0
0.4908011627485989 -0.1066666035025958 15 24 0
-0.8276131176772683 -0.37646712558088735 23 24 0
-1.046074235774572 0.36569717277735786 18 24 0
0.8786480467530415 0.13091916208668583 15 24 0
0.8786549581057056 0.1309177506966411 15 24 0
0.28254427197880533 0.1790556575694302 18 24 0
1.140950943631117 -0.09130904337187873 24 24 0
0.7478543128856832 0.07742823548035371 15 24 0
-0.14402142789975056 -0.22320633018532862 19 24 0
1.2640683280914613 -0.03525997603680294 20 24 0
1.1418144018546796 -0.09096780365106699 25 24 0
0.8819702713245924 0.14337320601477754 15 24 0
-0.9038300707412946 -0.38330271858891424 25 24 0
1.130657048694124 -0.1065594094630454 16 24 0
-0.14416604565542632 -0.22316462502395631 19 24 0
-0.06718470823320093 0.23863251782391187 27 24 0
-0.9189142964292755 -0.38448454422104056 28 24 0
-0.9189142838943773 -0.38448454311559027 28 24 0
0.6482334425747703 0.17167810138914105 15 24 0
0.6182291308184003 -0.21543395044084945 15 24 0
0.6182321289953508 -0.21543348326274186 15 24 0
-0.2588374118022353 0.2978720938573618 19 24 0
0.8824344927232536 0.14509739666891686 15 24 0
-0.4121876543692845 -0.3387408906241508 17 24 0
0.6253374673904994 0.1269615775150724 15 24 0
1.2695291660042827 -0.0009699292263717815 17 24 0
1.0828852476421953 -0.12090360906900724 15 24 0
1.0762518403048267 0.09232848893345529 19 24 0
-0.5456766098869043 -0.2732998016600085 26 24 0
-0.9109993305562805 -0.383788895576164 27 24 0
-0.9222934443761338 -0.3848671159642322 22 24 0
-0.9222932498295286 -0.38486709994039164 22 24 0
0.49094915922721327 -0.1064363753668962 15 24 0
-0.02019668172962894 0.2730559153656548 21 24 0
-1.2729636978200733 0.3817454519486933 19 24 0
-0.3452276880428354 0.27590554576145904 25 24 0
0.37034689884712446 0.1925950266849652 22 24 0
-0.3319838400949553 0.27421895809797586 19 24 0
0.8819326279791773 0.14321864743050075 15 24 0
0.11816241817310946 0.25756023965895763 19 24 0
0.13863818720593046 0.20549541764588394 17 24 0
1.0810913500568684 0.09182001398508902 27 24 0
1.2154293688091073 -0.07150906003677916 21 24 0
0.8819750391090672 0.1433722321463924 15 24 0
0.6508760871862305 0.17692983451855215 15 24 0
0.6508713516438203 0.17693056580455488 15 24 0
-0.9229454594252373 0.34202218329771106 18 24 0
0.771404724255837 0.16340411488748088 21 24 0
0.6366969084505071 0.18617475629214342 17 24 0
0.6253674847785732 0.12701992334764567 15 24 0
-0.3027553359475725 -0.24417997714661954 17 24 0
0.6481819101625036 0.17157612019939122 15 24 0
0.39087673411819845 -0.24798656979051448 15 24 0
0.7829361230631967 0.16375905240153107 15 24 0
-0.8324627219258343 -0.37721493391713534 15 24 0
0.5968471869697306 -0.21873917364006887 19 24 0
0.8819749404127886 0.14337412427328936 15 24 0
0.8819700094522112 0.1433751295886466 15 24 0
0.6841021584367679 -0.07168374933436775 15 24 0
-1.1461894394739303 0.36969324922377195 25 24 0
0.5914218233562369 0.19324222863509966 18 24 0
0.8825019406726906 0.14533393290162042 15 24 0
0.300604699961504 -0.25790791921667605 19 24 0
0.7461679923333582 0.1678980322080886 16 24 0
0.3906666586957544 -0.24825496246584156 15 24 0
0.12687256854405823 0.20806230067006265 20 24 0
-0.0203467390387595 0.27305150308275233 21 24 0
-0.9062594049748369 -0.3835056926405755 25 24 0
-0.9062595899791055 -0.3835057080688934 25 24 0
-0.8325718700045311 -0.3769145761291977 15 24 0
0.9380015310168329 0.13003607596323608 20 24 0
-0.536841094094137 0.3242351236462624 20 24 0
0.5363189644404733 0.1937612852851594 23 24 0
1.1418582002598003 -0.10246090181978519 23 24 0
1.057120436235 0.10516604510293838 15 24 0
0.4660340275837503 -0.2379123981306603 20 24 0
-0.5089714636210203 0.2959684058492696 18 24 0
-0.5089721746101813 0.29596849026057104 18 24 0
1.0827392633349318 -0.12132363284019573 15 24 0
1.0827407630029895 -0.12132319938316517 15 24 0
1.2705417968985573 0.0001641576481516058 21 24 0
0.3906635399428652 -0.24825479605099474 15 24 0
0.4725937391896361 0.20244473707097801 25 24 0
0.4725936546821957 0.2024447482869204 25 24 0
0.49084865388078186 -0.10658940767902811 15 24 0
0.4908510478909274 -0.10658875202683657 15 24 0
0.7377189106440915 0.17201918343690156 21 24 0
-0.7399991507221945 0.3420475308874494 20 24 0
-0.9222939694824891 -0.38486560484677007 22 24 0
-0.9222937956748587 -0.38486559055231545 22 24 0
-0.8138097018416877 -0.37560857034146516 18 24 0
-1.2729641874849695 0.3817469681672377 19 24 0
-0.48302949752849034 -0.26606291930825227 17 24 0
0.5746374568020161 -0.08091988374292708 17 24 0
-0.906297535392518 -0.3833996551081844 25 24 0
-0.9062976065922749 -0.3833996613971938 25 24 0
-0.9234807506774713 -0.3848888123762912 26 24 0
-0.9254262231236439 -0.3850652453914562 25 24 0
-1.2729640576794086 0.3817467643850303 19 24 0
0.8113844496867657 0.1589961060125374 19 24 0
0.9754765079077142 0.11691654948859664 25 24 0
0.7478847011367985 0.07749100977604417 15 24 0
0.46688465590619277 0.20319159408719914 23 24 0
0.46688459020620743 0.20319160276642637 23 24 0
-0.5333239645858755 -0.27189074497509796 24 24 0
-1.0708257272665291 0.3659391801475235 15 24 0
0.8824386456681473 0.1450965636805911 15 24 0
0.4060378434728238 -0.14516517563659861 25 24 0
0.39263114885582456 -0.24573803829387414 15 24 0
0.3632170611362488 0.19424246146122745 15 24 0
-0.4660776121518475 -0.3434234642993585 15 24 0
0.9196464163663911 -0.1611649224250914 26 24 0
-0.896300524770492 0.3391987723348258 15 24 0
0.37753617865535727 0.22368691581752595 19 24 0
-0.8962996339303536 0.33919702520542705 15 24 0
1.1306572941247703 -0.10655822276195105 16 24 0
0.3926343322186429 -0.24573760103719133 15 24 0
0.7722634511406367 0.16324913582339123 23 24 0
0.3632234000861062 0.1942496733624123 15 24 0
0.7073242959845794 0.017913012165515906 19 24 0
-0.530129986554166 -0.27152090878326 15 24 0
1.0571205972682267 0.1051668566939396 15 24 0
-0.65200925169502 0.33448381158200363 19 24 0
1.0552341234832556 0.10007052011799226 15 24 0
0.9865566995430461 -0.1463592344889164 19 24 0
0.9865564410345479 -0.14635929536210027 19 24 0
0.9895644450806454 0.11368416018637348 20 24 0
-0.8185955720855566 0.3308961803276824 16 24 0
0.1385681320596564 0.20546150149701167 17 24 0
0.13857008059429274 0.20546116807815587 17 24 0
1.0571209262677719 0.1051679588177483 15 24 0
1.034179372714667 0.09434267507278901 17 24 0
0.5086302541774999 0.12671038718890937 20 24 0
-0.5301380638186632 -0.2715122118670796 15 24 0
0.8786561396434605 0.13092409925074305 15 24 0
0.8786501732840476 0.130925317640237 15 24 0
1.086189581994184 -0.11138087559731517 15 24 0
0.9406971295154427 0.13315954377367967 20 24 0
0.618362708448955 -0.21514984973222193 15 24 0
0.6183687355803209 -0.21514890962719693 15 24 0
-0.9038721893792384 -0.3831856559375796 25 24 0
1.1803994169163678 -0.0878283765159251 23 24 0
0.49079868729921866 -0.10666615904285562 15 24 0
0.9108865288623271 -0.16301000348891082 26 24 0
-0.928486728456421 0.3438712245270683 22 24 0
0.6297199731493298 0.08390636571035237 23 24 0
0.6076742167007936 0.09344917237345798 15 24 0
-0.90310057287244 0.35357396206939534 15 24 0
0.13856924569561496 0.20546072667294887 17 24 0
-0.9234552142110777 -0.38496089593070426 26 24 0
-0.9234552513227492 -0.3849608989686083 26 24 0
1.0243168534217224 0.11371008946976835 18 24 0
1.0617142881975277 -0.11910362386702505 23 24 0
0.5654379273663 0.10900644162027008 20 24 0
0.5654380296218924 0.10900640685384277 20 24 0
0.97547725268774 0.11691845790448924 24 33 0
0.9887590588322442 0.11386471184635838 22 33 0
-0.3560018140039262 0.3070785393288277 25 33 0
-0.3684501520482252 -0.3334997290274865 18 29 0
-0.19395297698435135 0.29129752979833584 13 33 0
-0.19390645136405313 0.29129279414917914 13 33 0
-0.5711011272897406 -0.2761650551493466 25 33 0
0.28826572493196523 -0.1676040958924846 24 33 0
1.2611839066701223 -0.03861356503781558 21 33 0
0.13058688585725453 -0.2793108006265533 25 33 0
0.926149427666332 0.1208598749330274 28 29 0
0.41555121856652716 -0.1432094374327296 18 33 0
0.8359749856246164 0.15399343425003087 13 33 0
0.7093369084621143 -0.20070660315738129 13 33 0
-0.19404330447171705 0.2913531389683306 13 33 0
0.9711893411391125 0.12641293420126895 14 29 0
-0.5333337543048814 -0.27187825656665865 23 33 0
1.0066319998817936 0.10185726160768312 13 33 0
-0.5682209135266562 -0.2758512725499085 25 33 0
0.4676464347476522 0.13734232043878386 14 29 0
-0.19400866695278549 0.2913216476963222 13 33 0
-0.19395540135842326 0.29131622604014673 13 33 0
-0.3446890888222962 0.2758196133362665 20 33 0
0.7107344837280211 -0.19676012226614684 13 33 0
0.5955101370572633 0.18526875530856327 16 29 0
-0.13880964164952772 0.2854273570488446 21 29 0
0.5133104010224976 0.20485923633226533 14 29 0
-0.5710936333700605 -0.2761748418304457 25 33 0
-0.571093401657794 -0.2761748157565687 25 33 0
-0.8695755170823926 0.33750229521700065 23 33 0
0.23719348789821557 -0.2660441037532586 22 33 0
0.964204067858212 0.11216767221604192 14 29 0
0.9261291027904547 0.120851519899238 28 29 0
-0.1940329311132001 0.2913520828554744 13 33 0
0.5716685728702288 0.1429328750960389 16 33 0
-0.4686485760845494 -0.34377266695743686 26 33 0
0.9177273060227452 0.13589901339511012 22 33 0
0.6155697820375631 0.17660729524680116 18 33 0
-0.865703851585154 -0.37982609085144386 20 33 0
0.3140097435064593 -0.1479067233214206 16 33 0
0.7107334797392493 -0.1967605397097497 13 33 0
-0.5682209783467296 -0.2758512203710489 25 33 0
-0.5739162274804753 -0.27649226856093306 25 33 0
-0.9234588076040234 -0.38495093427599864 25 33 0
-0.8933410305232836 0.3388930967803121 23 33 0
1.0802750415959004 0.09148926479887272 27 33 0
-1.1523100428103266 0.3659239522231397 18 29 0
0.678876204092661 0.10855913919465995 23 33 0
0.8360250607939546 0.15414209940626525 13 33 0
1.0627005589451128 0.10355277130694747 17 29 0
-0.1940704057222256 0.29135141366197437 13 33 0
-0.19402678439515883 0.2913469737976098 13 33 0
0.46803292683621867 0.13788875920512744 14 29 0
1.0126537666662272 0.11660898166947849 13 33 0
-0.6564076736487869 0.3138989488384959 14 29 0
-0.9285299248139801 -0.3853686952793965 26 33 0
-0.5421210131301007 0.2999241961943134 14 29 0
0.9805944059215652 0.11574594615763012 21 29 0
-0.33399235706054853 0.2744679688582535 21 33 0
-0.5788383653609028 -0.27703658005733695 24 33 0
-0.5788382141923203 -0.2770365630563846 24 33 0
1.0095349756096255 0.10893356208946918 13 33 0
0.35792342571426605 0.18824570868014046 14 29 0
-0.542701002702103 0.3007199063408526 14 29 0
-0.9229460295140276 0.3420222433835434 17 29 0
0.29176794044240967 -0.16697658969832224 26 33 0
0.8359733655089928 0.15399363932204582 13 33 0
0.24784476111436815 0.24212437981662138 18 33 0
-0.550073864010735 0.32478123612037646 25 33 0
-0.02128884174065542 -0.29679618541047487 29 29 0
-0.34398698057791677 0.3057562350703973 19 33 0
-0.5420179299887236 0.3240777459106937 26 33 0
0.962308843162852 0.11987107598282605 19 33 0
0.8332020386720419 0.14608651010445378 13 33 0
1.010948231509122 0.1124183994340811 13 33 0
1.010955677478772 0.1124164586283476 13 33 0
-0.5333245704343975 -0.2718892236226339 23 29 0
0.2640243522901084 -0.1718873817154057 23 33 0
-0.19390026963415838 0.2912925176562814 13 33 0
0.7970123985472473 -0.18122650699245152 29 29 0
-0.6478830708898351 -0.3602613502035846 27 29 0
0.37459356755767176 0.2073806129025849 14 29 0
0.3210302952393857 0.20432852108015984 18 33 0
0.3390382923843375 0.16750519281477536 14 29 0
0.4676643061150055 0.13736707234392273 14 29 0
-0.8868105349563596 0.3382003520219466 23 33 0
0.9177273515800296 0.13589899299058084 22 33 0
-1.1250428074677479 0.3657471023617606 20 33 0
-0.913785536919759 0.3422852528061769 22 33 0
-0.578832312319902 -0.2770442425203019 24 33 0
-0.5788321330217088 -0.27704422241012017 24 33 0
-0.9162046149372027 0.3425463207327235 23 33 0
-0.9162046736989377 0.3425463233445392 23 33 0
0.5537632818983238 0.11217622329152584 16 33 0
-0.3255517143108999 0.2733886939437986 25 33 0
-0.19318161779030554 -0.3166531606565416 21 33 0
-0.6478699217306273 -0.3602692378857425 27 29 0
-0.5843717749830635 -0.27766479199799776 27 33 0
-0.5843719265835757 -0.2776648089593551 27 33 0
-0.4130306606689381 0.312498961478332 18 33 0
-0.5500739620145944 0.3247814619095886 25 33 0
0.3025755096763921 0.21077773996590618 27 33 0
-0.6558653353772526 0.31296054209174107 14 29 0
0.3250316259896935 -0.16090336173779227 24 33 0
0.9700154894443497 0.1240243568842763 14 29 0
0.35940462604007156 0.20904493291330012 23 33 0
-0.06552665885285412 0.23838821565907325 29 33 0
-0.9180715996581675 -0.3845099023687781 24 33 0
1.006639335369563 0.10185549290764938 13 33 0
0.3872249614039215 0.22239565036217745 14 29 0
0.3390773230220853 0.16753981038966306 14 29 0
0.3877057251719252 0.22297550712499062 14 29 0
0.3877000371285697 0.22297626520939393 14 29 0
-0.9285296346031254 -0.3853695041957258 26 33 0
1.012661013742987 0.11660734680601405 13 33 0
1.0126546441271178 0.116608912070791 13 33 0
0.43136293076505555 -0.12195445979598653 18 33 0
0.8332022997488637 0.14608230596079283 13 33 0
0.2911144067715303 -0.2592895929694792 24 33 0
-0.5771767662819993 -0.27684958298378826 24 33 0
0.5220229203777917 0.12283307913371441 16 33 0
0.9308433115960595 0.13160557683459173 29 29 0
0.9308432761904887 0.13160558471757777 29 29 0
-0.7377724445076466 0.32209922577073424 16 33 0
0.9031089851230658 0.1390004481375514 21 33 0
-0.6005170244884859 0.30746805479490574 27 29 0
0.29532794894617204 -0.16633425041313185 16 33 0
0.6829151595775128 0.1662430235349068 15 33 0
0.27887630190976687 -0.26087285785771075 22 33 0
0.8354261854427094 0.15243007080594773 13 33 0
0.27602107186541636 -0.2612407736820509 22 33 0
-0.06998573545505171 0.2390433665753408 28 33 0
1.0827643539568617 -0.1212573912874626 14 29 0
0.5133219319539478 0.20487430961587588 14 29 0
0.33122599752734133 -0.15974967589141817 25 33 0
-0.8447214610841167 0.3348046856108374 21 33 0
-0.5500739934940023 0.3247813832036494 25 33 0
0.32563028577104275 -0.16079539713060229 25 33 0
1.1665754660537677 0.0702851619391541 19 29 0
-1.2621911290782863 0.3812738748840488 18 33 0
0.29177077980224714 -0.16697399633199528 26 33 0
0.5137325850498086 0.20550791485599937 14 29 0
0.3631324997674075 0.1941416036229658 14 29 0
0.9177269959092724 0.13590100231952454 22 33 0
0.5505923717602464 -0.08863372610493277 15 33 0
-0.9195015916890408 -0.3845451314937634 26 33 0
-0.7968978075607334 0.34677910409286694 16 29 0
0.33734556790059317 0.23051819043716026 20 29 0
0.8361085018528409 0.1543780114732618 13 33 0
-0.8695754991595963 0.3375022738341425 23 33 0
0.5133107674772182 0.20485864443547475 14 33 0
-0.9263370034719979 -0.3851972480596288 27 33 0
0.9623110791338076 0.11987621934678046 19 33 0
-0.550073893688749 0.3247813509173678 25 33 0
0.5220217853929607 0.12283341638241739 16 33 0
0.709336610958057 -0.20070575530650173 13 33 0
1.1144870567838574 -0.1115621165771352 20 29 0
0.7107437568223959 -0.19675866917275497 13 33 0
0.8361085638011803 0.15437747557835046 13 33 0
-0.32904379709975307 0.27383574145544803 24 33 0
0.38770611386439524 0.22297549847693857 14 29 0
-0.1932644577311881 0.29100330177479344 13 33 0
0.24949878321046703 0.1854926172660301 13 33 0
-0.5363554600519117 -0.27222343603348337 25 33 0
-0.5739235195608126 -0.27648316392815403 25 33 0
1.0463305562990493 -0.12367651415140506 15 29 0
0.47644272490716305 -0.11053499986857 17 33 0
-0.8640389460599897 0.336903599015074 25 33 0
-0.7377737543541995 0.32209937005250505 16 33 0
0.9863494586849234 0.11442874758105613 23 33 0
1.0827613776912668 -0.12125839988740936 14 29 0
0.6997155235209971 0.03558063218552974 18 29 0
0.910033321269043 0.13754150563360368 21 33 0
0.9863494696162667 0.11442874667568638 23 33 0
0.2917678200994249 -0.16697674706929952 26 33 0
0.2917709348937319 -0.16697386654014795 26 33 0
-0.5788323213933616 -0.27704420405324903 24 33 0
-0.5788321813866674 -0.2770441883502088 24 33 0
-1.2806472267598956 0.38180456026510107 19 33 0
-0.5500739277663531 0.3247814608472309 25 33 0
0.8018368038430058 0.015624747968752491 25 33 0
0.6829116176001898 0.16623616491107698 15 33 0
-0.8248401100417277 -0.3762259524935401 23 33 0
-0.9259719533084421 -0.38511216930456976 26 33 0
0.5145647429167292 0.20679309179085764 14 29 0
0.2495059267612592 0.18549126070452832 13 33 0
-1.2818383094462718 0.3808539062070277 27 33 0
0.28423312997996486 -0.16832381201584795 24 33 0
-0.8692282292137501 0.3374646422733039 24 29 0
-1.0431921011711318 0.35460612245904627 17 33 0
0.11417034335552825 0.23724367802030816 19 33 0
1.0799292263860698 0.09161739609248341 21 33 0
-0.08496134032843719 0.2796249462075037 29 33 0
-0.8933411866590297 0.33889311335462174 23 33 0
0.8332010354367478 0.1460825358286246 13 33 0
-0.853224458128225 0.33572755660655257 20 33 0
0.29171512283895895 -0.25921156753098 24 33 0
0.9360049762837592 0.1319268098305602 22 33 0
-0.5420843625902789 0.29987436134229833 14 29 0
0.8312109355068237 0.14040990113616536 13 33 0
0.8312099073222039 0.14040318166020355 13 33 0
0.2669757947365948 0.18210375794164022 16 33 0
0.9183740730840981 0.12254987982958815 28 29 0
-0.09495298216020578 -0.2162624031052426 14 29 0
0.971042154295072 0.12614346331570303 14 29 0
0.322197704959281 -0.16143166777386905 25 33 0
-0.29944944349436614 0.27001476864181645 19 33 0
1.0827619702980964 -0.12125677251786325 14 29 0
1.0827646377652462 -0.12125600129903594 14 29 0
-0.5788384261571439 -0.2770365868479517 24 33 0
-0.4133477516123189 0.31283201600529303 18 29 0
-0.5682289714957197 -0.2758411639307254 25 33 0
-0.8868102493775414 0.33820031394590033 23 33 0
0.8361085744415709 0.15437910429121268 13 33 0
-0.5666579740437749 -0.27566358811330244 26 33 0
-0.19401652454124343 0.2913427440296221 13 33 0
-0.19406261076855538 0.2913474347644858 13 33 0
-0.6684576406437625 0.3349635200836953 14 29 0
-0.5729567313506916 -0.27638421156937515 24 33 0
-0.5729566298303432 -0.2763842001549377 24 33 0
0.8858399834626982 -0.16796470081650103 13 33 0
0.2371937910713983 -0.2660440636241932 22 33 0
-0.8933410559209056 0.33889309173356114 23 33 0
0.33904335060748025 0.16750411992824069 14 29 0
0.6274885402922582 -0.09084141618317101 15 33 0
0.3140077089089893 -0.14790713648059434 16 33 0
0.005336131447029433 -0.29378409879096223 25 29 0
-0.861557333898581 0.3366342899735859 24 33 0
1.122259440779107 -0.09870880351429569 23 33 0
-0.8510197650199894 0.335487955457868 19 33 0
-0.22800338110958474 0.26058864155110734 19 33 0
1.012473257767043 0.11616412669061983 13 33 0
-0.8578476843952613 0.33623154759049473 20 33 0
0.3263690946601798 -0.16065487590834557 23 33 0
-0.4065179878111682 -0.33727825150265917 19 33 0
-0.1940679181813489 0.29135072399763523 13 33 0
-0.19402679840960343 0.2913465387469825 13 33 0
-1.2818382676562023 0.38085375576179326 27 33 0
0.514449145550416 0.2066173468398988 14 29 0
-0.16499185567401894 0.25198495326636083 21 33 0
-0.6690232084377201 0.335963186628035 14 29 0
-0.5420267087657354 0.3240899223119336 26 33 0
0.8311686958865282 0.14028790750613232 13 33 0
-0.5516523647439356 -0.2739784127149344 24 29 0
0.2983211993128507 0.17590679889543534 15 33 0
-0.8884661638221026 0.3383760593585879 24 33 0
-0.888465930964291 0.3383760346491952 24 33 0
-0.6564068701413729 0.31389768643154436 14 29 0
-0.920148378371329 0.3429698766640369 24 33 0
0.9514255934956296 0.12848420866047006 22 33 0
0.7996526458046856 -0.18056366712461455 29 29 0
-0.919501585622209 -0.38454512254326845 26 33 0
0.3250316693746174 -0.16090335515245702 24 33 0
0.6788812590224755 0.10856986573897236 23 33 0
-0.5710934443061143 -0.27617470563336677 25 33 0
-0.921614003749582 -0.3848013005349706 26 33 0
0.5144618461252914 0.20663487443909667 14 29 0
-0.8965378779300563 -0.38270192916719514 18 33 0
1.1409497469043357 -0.09131297930079507 23 33 0
1.1409495774052336 -0.09131304964291478 23 33 0
-0.9880969690918214 0.35026523061373765 30 29 0
-0.5421062534847503 0.29990420994411526 14 29 0
0.9031092730786491 0.13900229555947577 21 33 0
-0.5682209879586021 -0.2758512229536388 25 33 0
-0.566657958487234 -0.27566361320067523 26 33 0
-0.9150926971252222 -0.38423369981298894 28 33 0
1.122797635498611 -0.09851166187434203 24 33 0
-0.7377733058331684 0.32209932060511454 16 33 0
0.3025720499743035 0.21077432064953747 27 33 0
-0.8609698467353255 0.3365705333566414 23 33 0
-0.8609697528521529 0.336570523165966 23 33 0
-0.5711011786701404 -0.2761650594282778 25 33 0
-0.5711013810677403 -0.27616508225248876 25 33 0
-1.283046892460985 0.3815513660911319 24 33 0
-1.0555115574902063 0.366563942684266 22 29 0
0.33907683705228164 0.16753926512376532 14 29 0
0.8331979588558891 0.14607463999785772 13 33 0
0.33952175988660593 0.16801987981639613 14 29 0
-0.9234765149403683 -0.38490091445057195 25 33 0
-0.9234764444025442 -0.3849009080556753 25 33 0
-0.9162040061063143 0.3425443029075072 23 33 0
0.1732789914228391 -0.27413550577821666 21 33 0
0.8361094868556836 0.15437877993473695 13 33 0
0.7546397067113424 -0.03925917685314496 20 33 0
0.9219045505066437 0.133581381537675 29 29 0
0.9219045787419294 0.13358137534215958 29 29 0
0.43136259510965774 -0.12195454116200226 18 33 0
-0.8578480273182916 0.3362298340545838 20 33 0
-0.8578466060631208 0.3362296797164411 20 33 0
1.012660958859748 0.11660612293140754 13 33 0
-0.5508208740799133 0.32485249264026816 21 33 0
0.5145645099610591 0.20679268199551085 14 29 0
0.8331967764268452 0.14607172175456273 13 33 0
0.9070365942500476 0.13817553086954576 23 33 0
-0.19408741600939555 0.2913571721751362 13 33 0
-0.194032595895778 0.29135159245191716 13 33 0
0.9891584721787309 0.11377853950483105 23 33 0
1.1418170010915292 -0.09095943626730886 24 33 0
-0.5750097291562545 -0.2766150228900463 23 33 0
0.6400736339791625 0.17280503660803848 17 33 0
0.5145963312485998 0.20684279427675462 14 29 0
-0.5427180238390749 0.30074288621236284 14 29 0
-0.5729639033331096 -0.2763750469042678 24 33 0
-0.5729640032753973 -0.27637505816696045 24 33 0
-0.5750098211045206 -0.27661515889819055 23 33 0
-0.5746070834226061 -0.2765602846444203 26 33 0
-0.5746070481756641 -0.2765602806746359 26 33 0
1.272681866222539 -0.013040464355989979 20 29 0
0.9320831452608594 0.13132926004363926 30 29 0
1.0126607003527837 0.11660540083495395 13 33 0
1.0126534619747019 0.11660717961197758 13 33 0
1.0005728309803796 0.1110977345574074 20 29 0
1.1168748551012895 -0.10072701584838258 22 33 0
-0.3290407575260284 0.27383315051920804 24 33 0
0.45952172608106573 -0.23636525745003162 15 33 0
0.8311687362502209 0.1402882174753777 13 33 0
0.7106739365970335 -0.19692331623475628 13 33 0
-0.5648416446725584 -0.2754583533934356 26 33 0
-0.8470998940275066 0.33506171878575114 21 33 0
-0.9270038108449908 0.3437093323371592 24 33 0
-0.13086385464902328 -0.22138477097838397 21 29 0
1.1409494677783316 -0.09131309513803938 23 33 0
-0.9234807364542563 -0.3848887766034512 25 29 0
-0.5788323291717367 -0.27704424490783075 24 33 0
1.122113142629622 -0.09876410194064328 25 33 0
0.27887631632761983 -0.26087284894655355 22 33 0
0.4676263456952214 0.13731383718068912 14 29 0
-0.19115677833563904 0.2900377547138832 13 33 0
0.9360049014697873 0.13192681501123266 22 33 0
-0.54210071035162 0.2998971789359737 14 29 0
-0.533324638436098 -0.27188922949266214 23 33 0
0.9667893806151288 0.11740679972370312 14 29 0
0.9667792220937291 0.11740912659453409 14 29 0
-0.8640388930198479 0.3369035399166934 25 33 0
-0.19485756088356898 -0.31681407096574266 24 33 0
-0.9188814897158338 -0.3845768237902974 27 33 0
-0.3301715092257148 0.2739799577318042 25 33 0
-0.33017157333310504 0.27397996592789087 25 33 0
-0.19154406096605467 0.29022723345800056 13 33 0
0.322860700678969 -0.16130899639999466 24 33 0
-0.2390274665687459 -0.23592194350501164 15 33 0
-1.2829436929962976 0.38116953904360545 24 33 0
0.00527797449293034 -0.29379257284275284 25 29 0
-0.913786018116407 0.34228531608035734 22 33 0
-0.5385968732270286 -0.27249032153373953 24 33 0
0.27887632223633674 -0.2608728481786599 22 29 0
1.1207706592042503 -0.09926985894815708 21 33 0
1.1207710584123367 -0.09926970900703515 21 33 0
0.3040599322428858 -0.2576037503892076 23 33 0
1.0065727272332534 0.10171012757423732 13 33 0
0.38722071338043096 0.22239718043325415 14 29 0
-1.283990217423725 0.38174604659861466 28 33 0
-0.9263370662665475 -0.38519705582659564 27 33 0
-0.19396013624446307 0.29129858767297107 13 33 0
-0.36844777276109436 -0.3335014340155223 18 33 0
1.2682671437300799 -0.028386302162480108 20 29 0
0.8883836018432663 -0.1628152524139253 13 33 0
0.799415670193648 0.15827189202520994 19 29 0
0.7994155273299174 0.1582719186117585 19 29 0
1.0065717877679348 0.1017106368671357 13 33 0
-0.9259527221437815 -0.3851665762831619 26 33 0
-0.2911355619152991 0.3006254603000714 19 33 0
-0.5420912576397234 0.2998834669339018 14 29 0
-0.5682290226419238 -0.27584111186228605 25 33 0
0.3579279856239176 0.1882476768489649 14 29 0
0.45770968324295397 -0.23907686667185002 15 33 0
-0.3684498686808115 -0.33349960775991366 18 29 0
0.3886929493096954 0.22416843161371525 14 29 0
0.9805969877979827 0.11575167769740559 21 33 0
0.9674186291890855 0.11871364409719729 14 29 0
-0.19157994739560233 0.29022919583070056 13 33 0
-0.656407557315915 0.3138985737991458 14 29 0
0.17327891590152214 -0.27413551268766134 21 33 0
0.17328011400441187 -0.2741353660214998 21 33 0
0.5541203312422874 0.11278110393997007 16 29 0
0.37473497814534373 0.2075526988643754 14 29 0
-0.8695755252168242 0.3375022952059555 23 33 0
0.2885633691364183 -0.1675506172629109 28 33 0
0.7829853365073992 0.16390324473678633 14 29 0
0.7829984738004563 0.16390089514930345 14 29 0
-0.5478787608070386 0.3245751902714776 26 33 0
-0.5478786009048546 0.32457517535001906 26 33 0
-0.9220469041354965 -0.3847721013599715 24 33 0
0.5717036412621013 0.14299481154813198 16 33 0
-0.5376843784777378 -0.272389495539258 25 29 0
0.8884763469062654 -0.16262857830621338 13 33 0
0.14063825584819586 -0.27810145237463024 23 33 0
-0.1940890899381459 0.2913577303896875 13 33 0
0.32502798590415 -0.16090713766301576 24 33 0
-0.7209967656361294 -0.36693916436089136 15 29 0
-0.5726931770039358 -0.2763445318489772 26 33 0
-0.5479191977642759 0.32463178265588694 26 33 0
1.0126521700772317 0.11660171241159338 13 33 0
1.0126577154357008 0.11660034963712904 13 33 0
0.7140505514482575 0.09420362062503611 15 33 0
0.9667880272211865 0.11740768842299937 14 29 0
-0.9189113829238094 -0.38449275361603746 27 33 0
-1.0460764249310897 0.36569732028290697 17 29 0
0.9643895450442276 0.12395304202682399 19 29 0
0.7107339669226089 -0.19676283771600278 13 33 0
0.7107438162649597 -0.19676112337658572 13 33 0
0.7093325316082107 -0.20070745745530982 13 33 0
-0.8647123920506484 0.33697662869051753 26 33 0
0.9643898543008746 0.12395300860580895 19 29 0
-0.53810421330743 -0.27242331181301876 26 33 0
0.6472179650173151 0.18685774607860983 17 29 0
0.709337022209895 -0.20070146195633942 13 33 0
-0.9225959034914908 -0.38482245998373726 24 33 0
1.2115861909902437 -0.07350964389285594 21 29 0
0.35792002400159134 0.18824644301671734 14 29 0
0.3885102962879092 0.22395444945385973 14 29 0
-0.9212778405039964 -0.3847032947833275 25 33 0
-0.9212778824379018 -0.3847032985290025 25 33 0
0.9769081869568161 0.11659341039663669 24 33 0
0.9769082545120358 0.11659339502633839 24 33 0
0.43136273643870715 -0.12195450593991487 18 33 0
0.9887591157144207 0.11386469433469991 22 33 0
0.9805970511280276 0.11575166318479974 21 33 0
-0.3560018504306373 0.30707854303566634 25 33 0
0.3338536162574563 0.2309671012935583 20 33 0
0.3338534394531309 0.23096712400115593 20 33 0
-0.5710933915206673 -0.2761747819202403 25 33 0
-0.6564033936621267 0.3138982164715146 14 29 0
-0.5785643365530964 -0.2770141453418724 26 33 0
-0.7969266861185845 0.34683785221230234 16 33 0
0.3395230174572459 0.16802039936903565 14 29 0
-0.8594828693136718 0.3364073267895124 23 33 0
-0.8594830148973004 0.3364073425950845 23 33 0
-0.9235932766219955 0.3433434659054637 17 33 0
0.7691354008237281 0.16381316587040198 18 29 0
-0.9225756461915438 -0.384879584486744 24 33 0
1.2449038096655611 -0.053430690259505365 17 29 0
0.8361068936232 0.15437301676045953 13 33 0
-0.923156220046148 -0.38487307854482344 23 33 0
-1.2829102843125604 0.38104602207795185 24 33 0
-0.8645625167455785 0.33696040523744836 24 33 0
0.23719306840308016 -0.26604415483551375 22 33 0
0.28856315133198507 -0.16755089624297356 28 33 0
0.28856310527401413 -0.16755090448175178 28 33 0
-0.9234592114530277 -0.3849497436924465 25 33 0
-0.9234591569434233 -0.38494973932380755 25 33 0
-0.7377954106413187 0.32214286447242885 16 29 0
1.2727038957946097 -0.012963718069427014 20 29 0
0.28451645661236924 -0.1682710444759458 25 33 0
0.27887589653770045 -0.26087282377760806 22 33 0
-0.9231567086417154 -0.38487196913670146 23 33 0
-0.9231565980028883 -0.38487195913854255 23 33 0
-0.6563926750464262 0.31387349301236256 14 29 0
-0.1308683703248499 -0.22138361308609716 21 33 0
1.1222569210168634 -0.09871635570415078 23 33 0
0.5995763434531163 0.09580856206595104 17 29 0
0.9100329368852269 0.13754158713363934 21 33 0
0.9100332510408253 0.13754152052384352 21 33 0
-0.3684481160545541 -0.3335014513700961 18 33 0
-1.2231262411464412 0.373457089158905 16 33 0
0.30378936457649586 0.21193734271271045 27 33 0
-0.5682289898798216 -0.2758411674966175 25 33 0
1.229634949634893 -0.06344922543725925 21 29 0
1.2296346700366383 -0.06344939639235571 21 29 0
-0.864561672584749 0.33695853558106 24 33 0
-0.6005211792134992 0.3074685400624471 27 29 0
0.9667884692862427 0.11740761818574934 14 29 0
0.9070364141134022 0.1381736576703501 23 33 0
-0.8647124124587307 0.3369766676753047 26 33 0
1.1409493906852295 -0.09131339332847337 23 33 0
-0.85102060721419 0.335489790986169 19 29 0
1.123200057841262 -0.09835261093740003 25 33 0
0.9623116737522344 0.11987614665536503 19 33 0
-0.4773634321990404 -0.26542229052504823 19 33 0
1.0749252424875835 0.10015534275286128 19 29 0
-0.517495623690253 0.32247766193932076 18 29 0
0.9887590562350699 0.11386460420924632 22 33 0
-0.8847389691034301 -0.3814957139777515 20 33 0
0.4146364389763838 -0.1259527140294513 18 33 0
-0.36773794726337067 -0.33409158991366317 18 33 0
1.0627003958363408 0.10355284085708598 17 29 0
0.7064576707111409 0.002504638392458245 28 29 0
-0.02128854254592809 -0.29679615456430725 29 29 0
-0.5500738026761977 0.32478123039899026 25 33 0
-0.24503694508891533 0.2956461039436472 22 33 0
0.2458402969166829 0.24054436392356812 18 29 0
0.6893106315395879 0.17977286686666424 15 33 0
0.3221975948539664 -0.16143175740192092 25 33 0
-0.5788321406181459 -0.27704418344824455 24 29 0
-0.5771767828567103 -0.27684957159206436 24 33 0
0.6828610475790917 0.16612936562293276 15 33 0
-0.5420266232481871 0.3240898067395735 26 33 0
-0.847100729221291 0.335063491228318 21 29 0
-0.8532254754611643 0.33572942864033944 20 33 0
-0.9259527137070388 -0.3851665756276051 26 33 0
-0.5739234557462242 -0.27648315753727887 25 33 0
-0.18939935973383462 0.28926141709064784 13 33 0
0.9641964921646519 0.11216963373647786 14 29 0
0.3746033831891801 0.20739166138490042 14 29 0
-0.5746071148029074 -0.27656016815987494 26 33 0
-0.9228354256898099 -0.3849006359763386 25 33 0
0.14063814139246467 -0.2781014589364906 23 33 0
-0.5750099227147764 -0.2766151711568373 23 33 0
-1.2830835725022893 0.3816869280599863 24 29 0
-0.5771767792137372 -0.2768496571580977 24 33 0
-0.5771769843697137 -0.27684968024383727 24 33 0
-0.3290407265819349 0.2738331465641684 24 33 0
-0.32904061117004973 0.2738331318049962 24 33 0
-0.19110158686641118 0.29003211650233407 13 33 0
-0.8645617074370181 0.33695853934339676 24 33 0
-0.5598953956714797 0.3247139483286944 14 29 0
-0.9205794652784375 -0.38464098960698967 26 33 0
0.8883835079218071 -0.16281556587531182 13 33 0
-0.988095644830908 0.35026621002339675 30 29 0
-0.5726931687795688 -0.2763445316338484 26 33 0
-0.869229118598628 0.3374665293224839 24 33 0
0.9070366079901836 0.138175527401812 23 33 0
0.3263690121184071 -0.16065490464918275 23 33 0
0.326369675900514 -0.16065478124030716 23 33 0
-0.5598827770185124 0.3246952612847531 14 29 0
-0.5746001042389386 -0.27656909118620204 26 33 0
0.7581605302006055 0.15370678117587863 16 29 0
-0.5601008828246229 -0.27493506097474385 26 29 0
0.962309570943091 0.11987091415898586 19 33 0
0.12814387767167482 -0.1819149575973835 14 29 0
-1.0431872090932437 0.35458865216524105 17 29 0
-0.19400898564082358 0.2913216409311504 13 33 0
-0.19395486026804376 0.2913161317624751 13 33 0
-0.09494558337761067 -0.21626275111326546 14 29 0
0.9700239579338602 0.12402237630794793 14 29 0
-0.9259719930662945 -0.38511199116998746 26 33 0
0.3263689041493724 -0.16065510660688778 23 33 0
0.005333728926571564 -0.29378444063190673 25 29 0
-0.3290408428547628 0.2738332166467436 24 33 0
-0.16853657501588615 -0.3130939187036301 16 33 0
-1.281838309816204 0.38085390271074504 27 33 0
-0.920579187350182 -0.3846417978397965 26 33 0
-0.32922502185755936 0.273856768786268 26 33 0
-0.542026623962661 0.3240898068004689 26 33 0
-0.5682290470431028 -0.2758411038970663 25 33 0
-0.6563934808694208 0.3138742620507435 14 29 0
-1.2654331693987586 0.37835811308866 20 33 0
0.12777367124194897 -0.18208649810163233 14 29 0
-0.32922493640838074 0.2738567015656142 26 33 0
0.3872273074886071 0.2223963232105191 14 29 0
0.6175733064453203 0.1294672850157731 17 33 0
-0.19284830488433735 0.2908142589796943 13 33 0
-0.19289856274902864 0.2908193650477346 13 33 0
-0.1911115491411717 0.2900331908238214 13 33 0
-0.5710933812114726 -0.2761748128030164 25 33 0
-0.8868104874212851 0.3382003469993828 23 33 0
1.029890104253238 0.10400376929526539 21 33 0
0.988759027398474 0.11386461899278835 22 33 0
-0.6558740273898354 0.3129842923707956 14 29 0
-0.8634566231710868 0.3368403794966501 23 33 0
-0.863456579934652 0.3368403748051455 23 33 0
-0.847100047847199 0.335061735517642 21 33 0
-0.8470999364631248 0.33506172340230395 21 33 0
-0.9234760304481343 -0.38490209849911333 25 33 0
-0.9234760860755833 -0.38490210355646354 25 33 0
-0.9162046212134511 0.3425463214098358 23 33 0
1.1213603761069955 -0.0990546465610216 24 33 0
1.1213603260171399 -0.09905466542311094 24 33 0
1.122259340025659 -0.09870908316526422 23 33 0
1.1400988442557347 -0.10319421341052805 18 29 0
-0.8609688253805586 0.3365686343897935 23 33 0
-0.8933409833860331 0.3388930918062037 23 33 0
0.33905352330995664 0.1675201773025444 14 29 0
0.33905659718583453 0.1675195252573334 14 29 0
0.6551909398779163 0.07115911724883373 21 33 0
0.9870865481499618 0.11425836638413332 24 33 0
0.325027949081973 -0.16090724590547498 24 33 0
0.1406381916763692 -0.27810141420624407 23 33 0
-1.043646948587509 0.3563432167320548 17 33 0
1.009536026217633 0.10893850444581495 13 33 0
0.30490139491108215 0.21069385398819784 26 33 0
-0.5788323931921521 -0.27704421177659816 24 33 0
0.2842359792310434 -0.168321041158957 24 33 0
-0.4709451827867582 -0.3439145887752407 25 33 0
0.2842329710369623 -0.16832384039528353 24 33 0
0.28963244996153914 -0.25948181307740903 24 33 0
-0.3290408839153565 0.2738332233447601 24 29 0
-0.5424719773742116 0.32412777115601005 25 33 0
-0.5345349352458051 -0.27201572738185464 25 33 0
0.9360023312111521 0.13192539815309967 22 33 0
0.2842331455488122 -0.1683238092426594 24 29 0
-0.9844758109862246 0.35981445372289067 30 29 0
0.29480625640035224 -0.25880993469843266 22 33 0
-0.8634558435356048 0.3368385385938338 23 33 0
-0.5376870098567892 -0.2723865961257456 25 33 0
-0.576484279789106 -0.276771506740534 23 33 0
-0.5764847418866335 -0.2767715587489098 23 33 0
-0.9296245878753526 0.34399195043664466 24 33 0
1.0802226206579715 0.09174952182718872 28 33 0
0.326369798559687 -0.16065474742549626 23 33 0
1.2300461752531593 -0.02853010773028986 26 33 0
1.230045830297752 -0.028530959418110888 26 33 0
0.9840668969364432 0.11495508132210838 21 33 0
0.9360021936685538 0.1319254390571018 22 33 0
-0.5847044706586014 -0.2776953750506178 26 33 0
-0.8634567181385062 0.33684039330141563 23 29 0
0.8090380176484424 -0.17876120699058237 28 29 0
0.8090368637188899 -0.17876142985192528 28 29 0
0.32502800397923387 -0.16090722726126622 24 33 0
1.122797596641177 -0.09851167755099711 24 33 0
0.9243125874675726 0.1330519224770389 29 29 0
0.8075673872589865 -0.17904471688082096 29 29 0
-0.32904087701121676 0.2738332210133403 24 33 0
0.3263698119069238 -0.16065474256399115 23 33 0
-0.5783478709549047 -0.2769896705025277 25 33 0
-0.578348055062931 -0.2769896911550427 25 33 0
-0.01743125550637093 -0.2976090877424269 29 29 0
0.9360021310809138 0.1319254626956816 22 33 0
-0.5711012391027128 -0.2761650630473428 26 18 0
-0.9050315246507342 -0.3834248762648801 16 18 0
0.1181605115570964 0.25755926850031335 19 18 0
0.11816021997292116 0.2575593021657232 19 18 0
-0.723306163932174 0.32050267075886746 18 18 0
0.7181147282834183 0.17531662135155932 13 18 0
0.7969658838712459 -0.18519655484972058 19 18 0
1.1039792363789362 0.09116077908691446 13 18 0
1.1039722658162767 0.09116291679913095 13 18 0
-0.46564139999540394 -0.3438821314058624 15 18 0
0.23730766643185516 0.24341095721612416 18 18 0
0.7956048283081538 -0.1814939800945057 28 18 0
-0.14401576654456444 -0.22320730574950073 19 18 0
0.3040599016083861 -0.257603665377646 24 18 0
-0.855504993352853 0.33597535345197893 17 18 0
0.34006661934774374 -0.1580930774458327 23 18 0
-1.0463235682858416 0.36666013337456116 18 18 0
-0.6825680925230804 0.33712743031758097 19 18 0
0.19936216155581993 0.2480028654241322 20 18 0
0.3400704937401389 -0.15808883947257737 23 18 0
-0.9235903225383851 0.34334118094844623 18 18 0
1.1149430391932464 0.08832847033601932 20 18 0
-1.0436455382141292 0.3563430617639348 18 18 0
1.104131526376474 0.09162593944246347 13 18 0
0.7983934363237246 0.14640887130272412 17 18 0
0.798393969650357 0.1464087738096026 17 18 0
-0.805404439361453 0.33051179205469133 22 18 0
0.13732124832326287 -0.27835211613311256 21 18 0
0.9062602181949706 0.13833741694997664 21 18 0
0.49534244304018926 0.1933368549488698 19 18 0
0.6912702233173402 0.04358547144308879 16 18 0
-1.2563512210818346 0.3772072619094225 16 18 0
-0.06570760167833903 0.2378301904825409 27 18 0
0.6973296582688115 0.16392264873300116 17 18 0
-0.9278303180443207 0.34254384484948835 22 18 0
-0.2794229779979298 0.2999114964937795 17 18 0
-0.5600920229628472 0.3019796575101323 19 18 0
1.2640441317812827 -0.03534363591950184 20 18 0
0.1452886866792887 -0.279178049506266 17 18 0
0.717983301749375 0.17501785831422334 13 18 0
-0.4130667377706615 -0.33792306345796136 17 18 0
-0.38463058022460694 0.31010196011779506 18 18 0
0.2837292547815792 -0.16841152572511325 22 18 0
1.0307810758218618 0.10377415603130165 19 18 0
1.0307811705491376 0.10377413250702276 19 18 0
0.6824246034268723 0.10721356072695655 22 18 0
0.9100329326482435 0.13753967338741058 22 18 0
1.1229323883849651 0.06633260055290817 19 18 0
1.1386156951873736 0.08055017834089213 19 18 0
-0.21525869111383916 0.2926424710425516 24 18 0
0.2837295591365095 -0.168411226112525 22 18 0
-0.85550333836594 0.3359751549832417 17 18 0
0.28616756140575234 -0.16797877128161254 23 18 0
0.9754773214743387 0.11691852054953106 25 18 0
0.9754774144210827 0.11691849945043398 25 18 0
0.37108366475854343 0.22648973079471357 20 18 0
0.41009853770316984 0.2213156418305511 20 18 0
0.5859151860762302 -0.10294064393450991 22 18 0
-1.0431827662614999 0.3545689440165077 18 18 0
-1.257378530950702 0.3809372482237118 16 18 0
-0.8793590470236134 0.33856229009435457 22 18 0
-0.5726929839320187 -0.2763447065583552 27 18 0
-0.5726930183646469 -0.27634471043918224 27 18 0
0.7179830896083508 0.17501769853944593 13 18 0
-0.8716078499981862 0.33772434276514784 23 18 0
1.018397662873744 0.09877197083658038 18 18 0
0.5216364973115328 0.12222003073283357 17 18 0
-0.14417064158014753 -0.22316341529810285 19 18 0
0.5845769396857 0.19656499811412417 14 18 0
0.5845731041098117 0.19656557529566007 14 18 0
0.7118606345592254 0.16142995951903183 13 18 0
0.9936342050007264 0.11273590391021462 25 18 0
0.27968354802246786 -0.26076864050894366 24 18 0
-0.5794282330692314 -0.27710267153636853 26 18 0
0.005148389990778014 0.27029027796113014 18 18 0
-1.2729617750347328 0.3817381191755636 19 18 0
0.25808896586857727 -0.1588890631692107 16 18 0
0.2580917370242315 -0.15888853636137765 16 18 0
0.21844743529371527 -0.16626733740153615 18 18 0
0.7033604956545942 0.026167830027966462 17 18 0
1.2665587383337122 -0.031729178928372466 18 18 0
-0.577407689130604 -0.2768843692935815 27 18 0
0.9146006659737954 0.1365698753785385 20 18 0
0.005147306224284252 0.2702903889373016 18 18 0
0.9832564735490539 0.11514148590220295 23 18 0
1.2285284697106376 0.0414381483836709 16 18 0
0.6648508090937102 -0.040695283970718414 19 18 0
-0.7344680320446288 0.34157452634500407 18 18 0
1.1248846878856622 -0.09771681219439904 26 18 0
-0.46636959405309814 -0.34312517869010406 15 18 0
-0.17020633865736995 0.2527008646523129 19 18 0
-0.3841011543464909 0.30958616212952805 18 18 0
-0.16895323702274123 -0.3129550241842513 17 18 0
-0.3552963743218496 -0.3324198182643706 16 18 0
-0.0343230656278508 -0.2075407095532651 22 18 0
-0.034319873188694346 -0.20754023734795066 22 18 0
-0.7697346121809433 0.3265886336075595 22 18 0
0.576404266427303 0.1821867766445062 14 18 0
0.7477548479962989 -0.043205842636139274 18 18 0
0.9754772828937296 0.11691845261075455 25 18 0
0.9754773883835152 0.11691842866432295 25 18 0
-0.32461005103923246 0.2732660302650014 25 18 0
0.2890123889818027 -0.16746814643075064 21 18 0
1.2600865120858513 0.01502277766590776 13 18 0
0.7956004462954605 -0.1814906129018589 28 18 0
0.4898674489904095 -0.12704853418312503 18 18 0
-0.03217250531545586 0.27436312901348137 19 18 0
1.104039280684651 0.0913371549760132 13 18 0
1.1040336021065449 0.09133889390639757 13 18 0
-1.2520287005618769 0.38079694267335557 19 18 0
0.9100330416949004 0.1375396431581148 22 18 0
0.9100328865837986 0.13753967604634088 22 18 0
0.2890094077495435 -0.16747091418352097 21 18 0
-0.8337122037980489 0.3336056459430095 21 18 0
-0.8337120898700374 0.33360563352332906 21 18 0
0.054932165932060066 0.2647273675337545 14 18 0
0.40604148123962286 -0.14516047141008318 25 18 0
0.5583207673488954 -0.22455686730003077 16 18 0
0.3299015584392739 -0.15999690110631323 23 18 0
-0.5693991885064902 -0.2759839825026552 27 18 0
0.36997322001947014 -0.13591175461482752 18 18 0
1.181897733848914 -0.0875476744992076 19 18 0
0.5053677329816219 -0.1026087879122602 18 18 0
-1.278082773313257 0.38186271469972827 17 18 0
1.2380114478933235 0.03544423533150272 18 18 0
0.7967120938142973 -0.18511879299206646 19 18 0
-0.7399996672348546 0.3420481073555645 20 18 0
-0.8647115101006816 0.3369747718318182 27 18 0
0.4584364955446529 0.14037927855577237 19 18 0
1.10411786661809 0.0915881350333259 13 18 0
0.3644791798151105 0.20857469092190195 19 18 0
-0.846671506802865 -0.37815249857691835 22 18 0
0.5282813337891429 0.18897794318235053 24 18 0
1.239051845012634 -0.05681232186244171 13 18 0
1.2390390359589658 -0.0568212978396409 13 18 0
0.7217333212082894 0.17312366636147572 22 18 0
-0.331970812779236 0.2742076588578052 19 18 0
-0.3319704191495013 0.27420760858655124 19 18 0
0.171963083144221 0.19966207814858886 18 18 0
-0.640700322653048 0.33348889354621325 21 18 0
1.0729776357429053 0.08320439690133503 19 18 0
0.9947548582450412 0.11247381789280862 22 18 0
-0.3319702193103169 0.27420758163953896 19 18 0
-0.5536351504540705 -0.3521928397069175 19 18 0
1.2605165479995852 0.016500283345720353 13 18 0
1.2605114753497344 0.01650599729766382 13 18 0
-0.9162047091915327 0.3425463384034736 24 18 0
-0.4234927201058352 -0.2590475686584655 19 18 0
-0.5650568657056099 -0.2754826754768167 25 18 0
-0.5650568240133376 -0.2754826707645632 25 18 0
0.9100330097345489 0.13753966619328806 22 18 0
0.3419237105370562 -0.1577389996664406 25 18 0
1.248566906071546 0.027711705223043014 20 18 0
1.2307935617342793 -0.0073368476782498145 19 18 0
-0.5711012128121761 -0.2761650600714059 26 18 0
0.34896497401398446 0.22743338052039982 16 18 0
-0.2152587128884076 0.2926424732506575 24 18 0
0.7231382953944254 0.17288241429460313 24 18 0
-0.024448107523282123 0.23163106821961502 20 18 0
-0.57295660044139 -0.2763842747459134 25 18 0
-0.5729566471081139 -0.27638427999297743 25 18 0
0.9894020029359418 -0.1391470572785713 19 18 0
-1.2315742277106378 0.37960751702930823 21 18 0
-0.7163560664955831 0.3206580017588841 22 18 0
0.8117084689489873 -0.17825335116406685 28 18 0
-1.2573563252295938 0.38085689876455725 16 18 0
0.7972194212014868 -0.1852643517580031 19 18 0
0.32990176034675905 -0.15999687287091477 23 18 0
0.5287402985300962 0.18891598179056082 22 18 0
0.9858295053545304 0.1229543569630351 19 18 0
1.0024457560287245 0.11065399530142099 24 18 0
0.42320378507626044 -0.12391913641415518 16 18 0
0.39067021969572047 -0.24824767869245265 15 18 0
0.3306178730766824 0.23173660067361043 20 18 0
-0.7697344409839333 0.32658858643046834 22 18 0
0.1452863566777754 -0.2791783253186152 17 18 0
0.9754748187459411 0.1169131302536629 25 18 0
-0.21525867229060006 0.29264246912335046 24 18 0
0.0017162245443302078 0.22763774745829604 19 18 0
0.0017157991503712578 0.22763781294352364 19 18 0
1.0984060499931694 0.07502616871769806 13 18 0
1.0983972660523031 0.07502912715561981 13 18 0
0.15022959876449113 0.2538296074545552 20 18 0
1.0278514917012942 0.09623541026176338 19 18 0
0.7180342776596054 0.1751321427847963 13 18 0
0.7180416329608315 0.1751309075402698 13 18 0
-0.1057657604560917 0.28221951852175137 19 18 0
0.6655364361795683 -0.20792465879811475 19 18 0
-0.9162047434310175 0.34254633095713 24 18 0
-1.110297821191395 0.3714038527572326 17 18 0
0.5623705622829778 0.18428720826812064 21 18 0
0.3239590534625473 -0.16110545396078907 22 18 0
0.24947169815575668 0.18547055347609065 14 18 0
0.34006691038664916 -0.15809302268707884 23 18 0
0.19368164006573182 0.19579269063658958 16 18 0
1.2605091683424599 0.01650289281940166 13 18 0
-0.9157308478277888 -0.3842420182224461 23 18 0
-0.915730912703849 -0.38424202418629266 23 18 0
-0.9284869320846679 0.3438712209155808 22 18 0
0.982412421332107 0.11532928295770245 19 18 0
-0.2994366756581498 0.2700048061863719 20 18 0
-0.699998007123985 0.33863962285988464 18 18 0
-0.5188588955790046 -0.27021439178780166 19 18 0
0.8678155463877621 0.14623212988990633 22 18 0
0.2846598582929035 0.2372021074839742 21 18 0
-0.5294031648460051 0.3229922432722031 18 18 0
-0.5345375524960427 -0.2720129148894745 26 18 0
-0.7399972573066403 0.34204387480450865 20 18 0
1.0337051486294113 0.11132435025485853 19 18 0
0.2698882089906465 0.23904290916951096 22 18 0
0.26988828044667407 0.23904290029891784 22 18 0
1.238704139444028 -0.05798449282329835 13 18 0
1.2386947551892915 -0.057990898220439964 13 18 0
-0.6383610131541348 0.3109794301273302 19 18 0
0.268526794094823 0.23956758791334334 20 18 0
1.0787048784942475 0.09918455719052134 19 18 0
-0.5746071455808789 -0.27656016657744836 27 18 0
1.2422289259922343 0.03127004990373802 19 18 0
0.7669534035869476 0.06560637144028925 17 18 0
1.21214320317876 -0.05106019874311806 18 18 0
-0.17020111405325386 0.25269883742206317 19 18 0
0.9858601929598987 0.12302379203160585 19 18 0
-0.864562515072455 0.3369603500410732 25 18 0
-0.5257959936077418 -0.2710300844788641 26 18 0
0.3419239770967346 -0.1577387868852458 25 18 0
-0.6520028966171221 0.33447324763846115 19 18 0
0.45063951659024276 0.1989718753664614 21 18 0
0.28901189625560253 -0.1674683662613893 21 18 0
0.714299913830449 0.16683156404719054 13 18 0
-0.9229478763598823 0.34202945751941005 18 18 0
0.44798292780585514 0.1430426042003477 20 18 0
-0.5757356050205944 -0.2766965549370126 21 18 0
-0.5757351375150331 -0.2766965024336878 21 18 0
-0.5774141897493104 -0.2768761746038232 27 18 0
0.6629469357192546 0.11435938184835237 20 18 0
1.257460550342072 -0.04266951153578052 17 18 0
0.9177271754015994 0.13590096382025577 23 18 0
0.898479484656222 0.12693821947453277 19 18 0
0.3710867296852782 0.22649326310659598 20 18 0
0.9947545919482668 0.11247374318700545 22 18 0
0.5551040340254251 0.18530218210500068 22 18 0
0.5551039979681842 0.1853021871211822 22 18 0
1.1306611001948907 -0.1065438835403098 16 18 0
1.204078022725715 -0.07764642909770177 18 18 0
0.13856789654570237 0.20546006782255705 17 18 0
0.17276764632500746 0.2001282052190012 18 18 0
0.1727672252027199 0.20012827950691986 18 18 0
0.7669541965110204 0.06560581688352678 17 18 0
0.6653841443991899 -0.03955234623299734 19 18 0
-0.3555580685812625 -0.3322116653791238 16 18 0
0.004170730639235042 0.22787771504728477 19 18 0
-1.2574155044285746 0.38107221067313973 16 18 0
-0.3846344243223409 0.3101056698308719 18 18 0
0.005152786668638924 0.27029097752181297 18 18 0
1.2728756958666154 -0.009785159305375882 18 18 0
-0.8586792166675146 0.33632181989986226 25 18 0
0.3298981596834476 -0.16000066843356645 23 18 0
0.0017214069498934907 0.22763834129563118 19 18 0
-1.0783532045981827 0.358253942861466 19 18 0
-0.7438789440618375 -0.3694713946577027 20 18 0
-0.7438778978872853 -0.3694713020381128 20 18 0
-0.8555042666137181 0.3359769750910683 17 18 0
1.1067166574113778 -0.10438943190103254 17 18 0
1.031936346480445 0.10675385398211795 19 18 0
1.19235903919452 0.059807471692963556 19 18 0
-0.9284856460557366 0.3438691325260057 22 18 0
1.021912672943721 -0.13735962339003216 13 18 0
0.704188494396191 0.028039127194793612 17 18 0
1.242532513537655 0.03229972178825152 19 18 0
1.242532417718247 0.03229979082575312 19 18 0
-0.9235911397531269 0.3433412681112656 18 18 0
-0.566649437034565 -0.2756742610782508 27 18 0
1.1643719336933238 0.07057403715615636 17 18 0
-0.529390584093134 0.3229751961041233 18 18 0
-0.5113576795290701 -0.26934919429374204 22 18 0
1.0827082525218306 -0.12141314002537203 15 18 0
0.3631163028983017 0.19412470551106156 15 18 0
-0.6930927174527824 0.3180483441464 22 18 0
-0.9186383490282722 0.34280887287535894 22 18 0
-0.5794282102380295 -0.2771027098923815 26 18 0
1.104149876110705 0.0916788706002072 13 18 0
-0.7751483364864765 0.32718440489802453 18 18 0
0.050128840841972735 0.2636042235113941 14 18 0
0.594236343058147 -0.10061688348199498 21 18 0
0.594236684731659 -0.10061678712675917 21 18 0
1.1041594255184712 0.09168593093965148 13 18 0
1.021841665233724 -0.13753464470740748 13 18 0
1.021847813119099 -0.13753309561278754 13 18 0
0.7170489892072096 0.17294111245863242 13 18 0
0.6526428650039983 -0.20999848201623775 17 18 0
0.7169262930434909 -0.05839122525700404 17 18 0
0.7119060681526241 0.16153172473089697 13 18 0
0.6768786010047844 -0.0326851627816103 17 18 0
-0.3353878167673796 -0.2482839512723111 22 18 0
-0.8868766752740557 -0.3818595747696707 18 18 0
-0.577407766542177 -0.27688428059687786 27 18 0
0.8114138891612757 -0.17846207259008148 28 18 0
0.6500676742333164 0.1840357773798205 19 18 0
0.613452234612434 0.1769214415079621 20 18 0
0.41891259207328524 -0.2419602000321978 19 18 0
0.7465706922396252 0.16884001013689665 16 18 0
-0.5650481360864043 -0.2754935451946472 25 18 0
-0.565048177328375 -0.2754935498469187 25 18 0
1.0672917041261836 0.0847631395863542 17 18 0
0.13949633841708275 0.20591056444136624 17 18 0
-0.906270039809737 -0.3834766239586587 25 18 0
-0.3246100579005149 0.27326603118634984 25 18 0
1.2605160636778017 0.016494634647840588 13 18 0
0.32990171546739167 -0.15999686802917967 23 18 0
0.1452869392891137 -0.27917825702001436 17 18 0
0.8508099351313377 0.1515644698486199 18 18 0
0.654164949594056 -0.2065038939189018 17 18 0
0.31751473872554004 0.21223008257487488 18 18 0
0.35056007555725704 0.22917059033892367 16 18 0
1.1409468835375047 -0.09132136033995962 24 18 0
0.7669251503007105 0.06553457296633786 17 18 0
0.9145436944433921 0.13877810605003385 20 18 0
0.3885113391599025 0.22395430643299288 15 18 0
0.900968336371496 0.14159200764990687 19 18 0
0.40313520096415134 0.15386577454372047 30 18 0
-0.76257646731988 0.3248129721281129 14 18 0
0.7973467070830712 -0.18529493860776605 19 18 0
0.7181236625518208 0.1753353714670702 13 18 0
0.11815327585166059 0.2575562201260603 19 18 0
-0.5571074424370357 -0.2745964746787033 25 18 0
-1.1073717968153691 0.3612230122423466 17 18 0
0.5652050951012353 0.18388907702395058 22 18 0
1.2665825503626393 -0.03164665915560858 18 18 0
0.288268622957117 -0.1676013504247451 25 18 0
1.012651696737453 0.11659696342516918 14 18 0
-1.2573830821446288 0.38095448869178994 16 18 0
0.5106838606544687 -0.2287770509414409 13 18 0
1.0024456661882812 0.11065401661413159 24 18 0
0.8098636481610423 -0.18299797535836682 28 18 0
-0.41218846984223373 -0.33874097094320404 17 18 0
0.6253471943354272 0.12697763497124098 15 18 0
-0.903099388725593 0.3535742459859098 15 18 0
0.9173635322249313 0.12276914832499752 20 18 0
0.3200002316868695 -0.2555117607463892 23 18 0
-0.9162039587662995 0.34254429874604575 24 18 0
1.1039806566607735 0.0911648719625176 13 18 0
-0.3353877418351432 -0.24828388136023866 22 18 0
0.2890092891785673 -0.16747083535110505 21 18 0
-1.257403467883946 0.38102831213401733 16 18 0
-0.3544626440967422 -0.3330883138675704 16 18 0
0.7412737036487959 0.15649131290350574 16 18 0
-0.8677875286475479 -0.380257853806827 17 18 0
-0.8677866130665004 -0.38025777554296 17 18 0
-0.3553045607070994 -0.3324144928499665 16 18 0
0.7477375957115998 -0.043250468444132224 18 18 0
1.0710541824751039 0.09516048022717569 17 18 0
0.982414622081735 0.11533505739795911 19 18 0
-0.8276116288533639 -0.3764709703583538 23 18 0
0.8626918206533465 -0.16821562135788606 18 18 0
1.2604174648606328 0.01618408422369958 13 18 0
1.2604233587829339 0.016177365310452187 13 18 0
0.6768723248685988 -0.032694799627533154 17 18 0
0.7074349165583438 0.01816588526506769 19 18 0
0.6440741952734783 0.07602986472960253 20 18 0
0.8508087032196257 0.15156070770905247 18 18 0
0.6180984599191865 0.18999267030623 16 18 0
0.5987024856297882 0.13513106537890335 18 18 0
-0.2588275028098791 0.29786580515888444 19 18 0
-0.529630201123278 -0.3491962329155201 17 18 0
1.071054022651728 0.09516077173489752 17 18 0
1.2728910252367698 -0.009731816373946508 18 18 0
0.004170384534306259 0.22787778218644344 19 18 0
-0.08280840621201194 0.2781447593541427 19 18 0
-0.806530640019832 0.3296016648630126 20 18 0
0.21845174721808555 -0.16626485735114596 18 18 0
1.104159598945833 0.09168371990147599 13 18 0
0.8454807047287829 0.15063865628466597 21 18 0
0.8113824721727727 0.15899043803750793 19 18 0
-0.8409613642727833 -0.3776493436592213 19 18 0
-1.2574158830398836 0.38107609489715094 16 18 0
0.5722601693453764 0.10670741598698676 16 18 0
0.9526088445653504 0.12821644743779675 19 18 0
0.5845618396816916 0.19653814351752755 14 18 0
1.1400429140041815 -0.10336364440274907 19 18 0
-0.7839088457374247 0.3281495472163873 21 18 0
1.1386179765984252 0.08055709477748031 19 18 0
0.2816206000327065 -0.26051871364684226 24 18 0
1.15834025104866 0.05183084586891349 17 18 0
-0.3546206653128375 0.30677174933649515 17 18 0
-0.16606715527816351 -0.3138920166152847 17 18 0
0.28254287133728245 0.179054306289807 18 18 0
1.0983939832388865 0.07502088387017498 13 18 0
0.8113839693520551 0.15899482981266236 19 18 0
-0.35479627085784404 -0.3328213001643779 16 18 0
1.1039738448652778 0.0911672319149716 13 18 0
-0.7233071580630046 0.32050278067128585 18 18 0
1.104157127850279 0.0916766558872365 13 18 0
-1.2780860934763947 0.38187450771738873 17 18 0
-0.8199903647747336 0.348738738480031 19 18 0
-1.2729617004995066 0.38173812424894005 19 18 0
0.6848686535772815 -0.2047704242430088 18 18 0
-1.2564101273878896 0.37742185830593905 16 18 0
0.2685269072602101 0.23956757939376985 20 18 0
0.47531767503235345 -0.13035935730926512 15 18 0
0.3419200074737379 -0.15774308561531455 25 18 0
0.81138465588126 0.158996309078985 19 18 0
0.7639025248253162 0.16752619657032322 17 18 0
1.2380129274813234 0.035448665013660036 18 18 0
0.7972190178281793 -0.1852643785918769 19 18 0
1.1645708327230635 0.0711939450609651 17 18 0
0.7181259708372826 0.1753152379819061 13 18 0
0.7181156793042377 0.17531696588695622 13 18 0
-0.7751492758115872 0.32718607153763696 18 18 0
-0.7751506573341188 0.32718622388678253 18 18 0
-0.5257958916174201 -0.27103016283134385 26 18 0
0.8508115952201463 0.15156898225503637 18 18 0
1.2640569910957655 -0.03529919185650674 20 18 0
0.28616731866860734 -0.16797880227699516 23 18 0
0.2861676059661713 -0.16797875100629442 23 18 0
-1.1639705960481026 0.36712071159621373 18 18 0
-0.5290176500024321 -0.34989067665932944 17 18 0
1.1041302635077959 0.09162071199985615 13 18 0
1.104136716891228 0.09161873970045646 13 18 0
1.26050906697259 0.016472592325457405 13 18 0
0.7838140491484187 0.05193832670904453 18 18 0
0.7838135846481523 0.05193877594081119 18 18 0
-0.38463891136073414 0.3101103500401396 18 18 0
-0.7181123216869647 0.34019138746837535 16 18 0
1.138615616643233 0.08055020931170301 19 18 0
0.985927978805003 0.11452627618515965 21 18 0
1.0827096769103504 -0.12141273125521243 15 18 0
0.46603736603942925 -0.23790723060052066 20 18 0
0.6188212828769967 0.191351046413274 16 18 0
0.5579504328018692 -0.08657945815524075 20 18 0
-1.272276141632401 0.37922049318559153 19 18 0
-0.23585737965116113 0.2947235993135653 18 18 0
0.4232039087081835 -0.12392103204723223 16 18 0
0.4232019251292281 -0.12392150622406929 16 18 0
0.9742071495346756 0.11720648361126867 24 18 0
0.7856685159636195 0.16187958370643862 24 18 0
0.7969654485191663 -0.18519661504039028 19 18 0
-0.2694954410463582 0.29808949582932165 24 18 0
-1.25085632475257 0.37655900307465434 19 18 0
0.28484762637222893 -0.1682142948161708 24 18 0
-0.34797470498243005 0.27623657047987976 18 18 0
0.4506319880442365 0.1989625399948656 21 18 0
0.7973382533260083 -0.18529334252904042 19 18 0
1.024316152959851 0.11370818063445184 18 18 0
-0.5788322815868823 -0.2770440974591241 25 18 0
-0.578832369761668 -0.2770441073484239 25 18 0
1.1287979408501876 0.08386082669699889 19 18 0
1.0247382705969217 -0.12979292807724643 13 18 0
-0.5774141757792255 -0.2768761472505611 27 18 0
-0.5774142058325358 -0.2768761506318991 27 18 0
-1.1547746886546293 0.3745677899225352 19 18 0
0.005153840998839104 0.2702908615710905 18 18 0
-0.8677878479379 -0.38025788659111953 17 18 0
1.0983964869906964 0.0750290467144028 13 18 0
1.0984066172139004 0.07502563483895257 13 18 0
0.5216370524265526 0.12221991666114572 17 18 0
0.7967060237763975 -0.18511672201645377 19 18 0
0.3406163271247474 0.19961426201195545 18 18 0
-0.29183067063610896 0.30112846067221793 20 18 0
0.36562590358370095 0.2272095378669537 18 18 0
0.47199139174997823 0.21285599835654972 20 18 0
-0.6663031445359603 0.3150226404898816 22 18 0
0.340070676325128 -0.1580889041024392 23 18 0
-0.869229156267725 0.337466500867662 25 18 0
1.21214257105283 -0.051061917057623016 18 18 0
0.6768757972150492 -0.03268714261895245 17 18 0
1.2380127864006614 0.035448711163676906 18 18 0
-0.8555051994266678 0.33597537496247115 17 18 0
0.6550609907699907 0.18529707211114563 15 18 0
-1.0870917716967585 0.3669486693508415 22 18 0
1.1582622037574155 0.05158895381262395 17 18 0
1.158262483202611 0.05158882636464316 17 18 0
-0.5571076039462012 -0.2745963602390612 25 18 0
-1.2520272145635107 0.38079161060434724 19 18 0
-0.6520032396838119 0.33447327728032217 19 18 0
0.17313338759046198 -0.1742207335007945 19 18 0
1.12574672542663 -0.0973798041933216 24 18 0
0.28616734073846084 -0.16797881066172762 23 18 0
-0.31899747414319524 0.3037438157096702 13 18 0
-0.7379485748311135 -0.36847023372285503 23 18 0
0.5583736871660943 -0.11032571109648652 17 18 0
-0.3555489772042308 -0.3322186844527317 16 18 0
0.40849793091702574 0.15199330196234587 30 18 0
-0.45380806147286057 -0.3419057147884919 19 18 0
0.7117987207679758 0.17480864932128395 24 18 0
0.7117987346324848 0.1748086469806161 24 18 0
-0.8716070527410872 0.3377224950628939 23 18 0
-0.31902235997710804 0.30376496226746225 13 18 0
-0.5895587517704235 0.32894484263354756 21 18 0
1.0024483937335908 0.11066052727181179 24 18 0
0.9832542001928486 0.11513579593761722 23 18 0
0.9832540202744444 0.11513583729929681 23 18 0
-0.8408508617588786 -0.37794671190851503 19 18 0
0.26853086460516334 0.2395709756077713 20 18 0
0.7170417105039005 0.17292238104872315 13 18 0
-0.6992872510160018 0.3187448156956348 23 18 0
-0.3817456059426376 -0.25400195408828535 21 18 0
1.1326791644502376 0.06260968237895818 19 18 0
1.1031682116119557 -0.11485060190281894 17 18 0
-0.6520084216941717 0.33448236605096127 19 18 0
0.5754091644912027 -0.22199923618050962 19 18 0
0.5581939061338208 -0.08614800746939553 20 18 0
-0.14340993563815865 0.2861505510446418 18 18 0
-0.14340907541844908 0.28615046182783876 18 18 0
0.21869110218357524 -0.16609008204275194 18 18 0
0.21868934420142877 -0.16609040296461283 18 18 0
0.4297613974143001 -0.2404414704584322 17 18 0
1.1066213418356123 -0.10467096452014825 17 18 0
1.1066210268122911 -0.10467107573094804 17 18 0
0.7181373427806536 0.17536553942282243 13 18 0
0.797357765054363 -0.1852973733034722 19 18 0
-1.1291386872302211 0.3727480276926672 18 18 0
-1.1291384712130323 0.3727480122692536 18 18 0
0.6155839943242507 0.09018133139831917 18 18 0
-0.10575439564573737 0.2822171392629105 19 18 0
-0.9353203181347964 0.34334515664191917 21 18 0
1.0131410430718821 0.10810200056565966 24 18 0
0.3193314592581537 -0.16195846364258343 27 18 0
0.05498477674389598 0.26474844584109203 14 18 0
0.7669543774376949 0.06560570190490608 17 18 0
0.2941150922089525 0.23601636057587722 21 18 0
0.15022352881207005 0.25382644033490337 20 18 0
-0.8933405563951715 0.3388930387802587 24 18 0
-0.8933407515050947 0.3388930594633079 24 18 0
0.3390316574207851 0.1674956504607362 15 18 0
0.3263689446080363 -0.16065509908686357 24 18 0
0.9018342506502603 0.13926780407983633 23 18 0
-0.8408527923860574 -0.3779470826418397 19 18 0
-0.7930375247720257 0.34650664431138567 21 18 0
0.6820700704338438 0.18129169034938014 21 18 0
-0.5613802142520837 -0.27506684998820574 23 18 0
1.024314025386654 0.11370282203652436 18 18 0
0.34192006201777575 -0.15774309365489003 25 18 0
0.4753154175671112 -0.13035985773081268 15 18 0
0.6655371003495808 -0.20792291149813996 19 18 0
-0.571101221899837 -0.2761650611083877 26 18 0
1.0124752559181924 0.11616385229955745 14 18 0
1.1040511381384979 0.0913708022865894 13 18 0
-0.7865499332565318 -0.37282656408726284 17 18 0
-0.7344706115471956 0.34157875085090567 18 18 0
0.3499512050479138 0.2097103263280049 18 18 0
0.9009692982671155 0.14159684635869868 19 18 0
1.0552351168913265 0.10007289413123993 15 18 0
0.7030264531671553 0.17628197911216542 17 18 0
0.4233992726741325 -0.12365763346135077 16 18 0
1.1039744972382726 0.09116676058457311 13 18 0
-0.9038634941644876 -0.3832098460865592 25 18 0
0.392751618905413 -0.24558666645194321 15 18 0
0.45403758110637676 0.1985568550644436 23 18 0
-0.19463972519549072 -0.23003562013989798 18 18 0
-0.5113414413893032 -0.2693682699904479 22 18 0
-0.06718416602414265 0.23863243794874922 27 18 0
0.9146002700214936 0.13656996266269036 20 18 0
-1.2574150572652936 0.38107028929529313 16 18 0
-0.5729638427121646 -0.276375233129344 25 18 0
-0.46254115812152324 -0.3430943003148608 24 18 0
-0.8693650004727375 0.3374812563221023 27 18 0
-0.8647123853862184 0.33697663150999413 27 18 0
-0.864712378815471 0.3369766307971393 27 18 0
-0.8103374114206718 0.33105215346063466 23 18 0
0.42320360332337265 -0.12391917983701439 16 18 0
1.1433484121059045 0.05832742390018125 15 18 0
-0.5613801253209899 -0.2750669191963149 23 18 0
1.0013183922235385 0.1109281683010174 25 18 0
0.2795391241291806 0.23819723811652824 20 18 0
0.5052318957745051 0.20817475392676543 19 18 0
0.7357895813604018 0.08388639923749107 19 18 0
1.1359706461697232 -0.09335890921636868 25 18 0
0.6648533647554847 -0.040689315120857134 19 18 0
-0.35555604409592706 -0.33221155331869356 16 18 0
-0.8359312642927189 0.33384579856167007 18 18 0
1.1199228142042008 -0.09958770371609536 18 18 0
0.8654744418149031 0.1454756468163366 19 18 0
0.8654735174554069 0.1454758334672475 19 18 0
0.14946551868313881 -0.2768832775593499 17 18 0
-0.8517049938891788 0.33556243887066856 24 18 0
-1.258826404112271 0.3775382001214056 20 18 0
0.4717567855905576 0.21253310320998597 20 18 0
0.4717569664741796 0.21253307800605506 20 18 0
0.31149494836823083 -0.25648352820534315 16 18 0
-0.49233848110970707 -0.34643260508399615 18 18 0
0.7702000548186421 0.16641261447655406 19 18 0
0.32989802686947084 -0.16000076871598823 23 18 0
0.979409229246781 0.10866766489358484 19 18 0
0.9794089870318323 0.10866772382200565 19 18 0
-1.231574574454474 0.3796075378253807 21 18 0
0.7973605818364102 -0.1852984838441462 19 18 0
1.221981246425897 0.044226547979555386 19 18 0
1.1029843056006499 -0.11539205067142763 17 18 0
0.9865569558274533 -0.14635790590731662 19 18 0
1.0787047202038582 0.0991846023090759 19 18 0
1.2724718874111025 -0.006104065929169419 20 18 0
1.2724718920146443 -0.0061040925618317836 20 18 0
-0.8054036664887283 0.33051009501106193 22 18 0
-0.805403607116289 0.33051008850493807 22 18 0
0.5679666856386757 0.10819163685000771 19 18 0
0.735789771027613 0.08388628112763304 19 18 0
0.8620763838921693 0.13438817686897964 19 18 0
0.8620760790591102 0.13438823757739177 19 18 0
0.4074003241696589 -0.24599776797677417 18 18 0
1.0983334378989362 0.07484371515065599 13 18 0
-0.8255582203678518 0.3327144179588681 23 18 0
-0.40471040948950476 0.31201616758842843 16 18 0
-1.2563525702060483 0.3772130317407663 16 18 0
-0.06135544048436503 0.23777245781297035 18 18 0
0.5009859501526522 0.12892896010533392 16 18 0
-0.4538046374921803 -0.3419053659752464 19 18 0
1.104138410347006 0.09162383638455718 13 18 0
0.7930421095627531 -0.18608446331472966 28 18 0
1.269790697249712 -6.20769047531004e-05 17 18 0
0.3306180109199198 0.23173657739400821 20 18 0
-0.786407468763837 -0.3732152974146 17 18 0
0.9456297495116391 0.11661874684802027 19 18 0
-0.26973247646140786 -0.323504288080552 18 18 0
0.9858624912978429 0.12302881356316646 19 18 0
-0.832429521792807 0.3334657700319265 22 18 0
-0.8324295806362079 0.3334657764480587 22 18 0
0.7830800394033031 0.16412487423005004 15 18 0
0.3489669171983849 0.2274331573325846 16 18 0
1.0066018218037074 -0.14154650484383877 20 18 0
-0.23676941888283606 0.29524411885494545 18 18 0
0.35026262616738213 0.22884712935275706 16 18 0
-0.9038387370669071 -0.38327867929606246 25 18 0
0.8117176184566276 -0.17824682654971977 28 18 0
0.0033233044500154477 0.2701112034119087 18 18 0
-0.35461998272195444 0.3067717054453646 17 18 0
-0.3246099542951835 0.2732659554560017 25 18 0
0.7404714585081736 -0.19151364188560904 18 18 0
0.6544741954108091 -0.04673141744475809 20 18 0
1.2425286894731502 0.032287068585909316 19 18 0
1.2425287500949533 0.032287024896036375 19 18 0
0.8117251900313409 -0.17824140314291395 28 18 0
-0.5298615183320906 0.3236116931447932 18 18 0
0.6880042802614514 0.04850348672622532 20 18 0
0.7954458689802243 -0.18136954032342184 28 18 0
-1.2343744938064252 0.37470362201630386 22 18 0
-1.0783441002889522 0.3582259055417669 19 18 0
-0.5096294626769203 0.296820013954678 18 18 0
0.4775880198304845 0.16738459323803648 19 18 0
1.0371855701833204 0.10218266696995057 17 18 0
1.104153526343088 0.09168810789646334 13 18 0
0.9207564224056988 -0.1610545290694672 19 18 0
0.6990326313482729 0.03405602983982782 19 18 0
-0.2295851963915453 0.2614554308472658 20 18 0
1.1040459672426461 0.0913724966877038 13 18 0
0.47532184758895196 -0.13035250876449778 15 18 0
0.4753205258027223 -0.1303528056236645 15 18 0
1.0787027157450655 0.09917861204583878 19 18 0
0.2861674603943859 -0.1679786862235609 23 18 0
-0.14339086441050042 0.2861445961492572 18 18 0
-0.7645173482954081 0.32601226588381077 23 18 0
-0.5296359951604763 -0.3491933954829905 17 18 0
-0.413069774824379 -0.3379203461159555 17 18 0
-0.41306820680823836 -0.337920191879432 17 18 0
-0.4878568426462154 0.31976359553091693 20 18 0
-0.4878570720378702 0.3197636166382781 20 18 0
0.8585320959069723 0.15006964415155538 20 18 0
0.9456302724508213 0.11661862752762675 19 18 0
0.7973589545523946 -0.18529782090114488 19 18 0
-0.8236020909546259 -0.3764560179128245 19 18 0
0.7967116906878344 -0.1851187215250422 19 18 0
0.4580260792954799 0.13981189920306755 19 18 0
0.4952653374672519 0.1932217975934718 19 18 0
0.6874228501357731 0.16551386821163158 20 18 0
1.2222320605089627 0.04506559923611075 19 18 0
0.9805969075713513 0.115751695508415 22 18 0
-0.927004668160305 0.3437114047668541 25 18 0
0.3644796246122894 0.20857477506786085 19 18 0
0.5880612230378521 -0.21699299750243992 17 18 0
0.6390975358724685 -0.05468790788141324 20 18 0
0.6810145737346045 0.10776228484907131 24 18 0
0.6810146597783443 0.10776225213787592 24 18 0
0.747755455988008 -0.04320596101195347 18 18 0
-1.1291412335040247 0.37275764989722476 18 18 0
-1.1291414576227565 0.37275766590592835 18 18 0
1.0551604542148545 -0.12909958710723873 19 18 0
0.17196073310099477 0.19966099098399845 18 18 0
0.3114876776634565 -0.25649142244521317 16 18 0
0.31148873688081874 -0.256491283500317 16 18 0
-0.8586792127491698 0.3363218422265299 25 18 0
1.1906044825551176 -0.08382413838747552 16 18 0
1.1280034963786143 0.06419388902908321 17 18 0
1.128003057945952 0.06419405707741625 17 18 0
-0.46381744063516683 0.2905799924333274 20 18 0
1.1443677340223586 -0.09016676627001285 19 18 0
-0.16895286457823902 -0.31295681885435206 17 18 0
0.4401307919924546 0.2160001070642463 23 18 0
0.6952470083448609 0.04119430446504327 20 18 0
0.7595935000563002 -0.18805172439364734 20 18 0
0.9100330789893445 0.13753963245192263 22 18 0
0.9100328489121717 0.1375396812352151 22 18 0
-0.9231378175676827 -0.38492506448713787 24 18 0
-0.8275200863064657 0.3493701002837178 16 18 0
0.6682298468542064 0.183563788569559 19 18 0
0.6973266539183609 0.16391615287577957 17 18 0
1.1041521258490015 0.09168600232192571 13 18 0
-0.7631100538367148 0.32585510623658503 14 18 0
0.31498482751207146 0.1731391200327117 18 18 0
0.8461497813758666 0.1375312937715046 18 18 0
1.1041382077663477 0.09162394435415636 13 18 0
0.58591567278278 -0.102940217820455 22 18 0
0.7956005465434406 -0.18149059038850748 28 18 0
1.1643715964147008 0.07057415840438934 17 18 0
0.40854110653207143 -0.14464969241324288 25 18 0
-0.6930762237559094 0.33803389700142566 20 18 0
-0.5258103519610512 -0.2710128643951797 26 18 0
-0.5258103197265979 -0.2710128606953443 26 18 0
1.0729033888734032 0.10028852918497588 17 18 0
-0.11783166740051253 0.2834804590386078 21 18 0
-0.11783178779281785 0.2834804716465991 21 18 0
0.10767199010695076 0.25876351081249516 20 18 0
0.10767176127155682 0.25876353710927513 20 18 0
0.9207572536598887 -0.16105237966273311 19 18 0
-0.35520340386950205 0.30729367291994486 17 18 0
-0.3479886075473013 0.27624868111096956 18 18 0
1.2729148608346945 -0.009648851660761246 18 18 0
-0.5601085252366272 0.3020029055953329 19 18 0
0.3816110530342969 0.22475106686700594 22 18 0
0.28162060078148043 -0.2605187096812676 24 18 0
-0.7697336417417223 0.3265869436302614 22 18 0
-0.6930927421126006 0.3180483415796765 22 18 0
0.21868885505327518 -0.1660904922682437 18 18 0
0.618099526091042 0.18999250399666615 16 18 0
1.260455128653754 0.01628523984934935 13 18 0
0.8114228048819476 -0.17845582031082688 28 18 0
-0.6383750595964294 0.31100352569420125 19 18 0
-0.258835134332244 0.2978706500137663 19 18 0
0.3885132724139577 0.2239540499392038 15 18 0
0.5299846802271215 0.2046214401975324 20 18 0
1.080049621685932 0.0919555786729795 22 18 0
0.6542343550399694 -0.20634282106189047 17 18 0
1.0551626605389728 -0.1290934850457705 19 18 0
0.7181502839296279 0.17537281784507963 13 18 0
-0.3548373474307799 0.3069667532156331 17 18 0
1.1199197705052364 -0.09959538005319991 18 18 0
0.48842405390565746 0.13242067652728348 18 18 0
1.078420252602579 0.09186340498413786 21 18 0
0.5901032933319896 0.18033859903267263 21 18 0
0.8113823212278598 0.15899045862526356 19 18 0
1.1583404943709745 0.05183074704863058 17 18 0
0.7669257088717494 0.06553418242317678 17 18 0
0.6274864606668341 -0.09084235004524452 16 18 0
0.5863528275618624 -0.22034205062824422 17 18 0
-0.7818046381792246 0.32791946475255723 23 18 0
-0.7818046037340954 0.3279194609595642 23 18 0
-0.3028078084441976 -0.2441427703001804 17 18 0
1.143281976460566 0.05812191078818155 15 18 0
0.11859001197768458 -0.28059702650170254 20 18 0
0.11858920911546345 -0.28059712231982303 20 18 0
0.5584204830600583 0.20046976265937821 18 18 0
0.5584206525137267 0.20046973763845988 18 18 0
1.2043509209627077 -0.07674979452905008 18 18 0
0.7412727542646739 0.15649134378833585 16 18 0
-0.356002032071922 0.3070785604626423 26 18 0
-0.3560021365168012 0.307078570487116 26 18 0
0.45678496257650936 0.17239227075388583 16 18 0
-1.1523026486610382 0.365898759658473 19 18 0
0.6997157832404289 0.03558052696344174 19 18 0
-0.4878598429257659 0.3197673421130858 20 18 0
0.3338040201080095 0.21125740999942685 16 18 0
0.9538399423480309 0.1303209771340086 19 18 0
0.9538402415411564 0.13032091076633426 19 18 0
1.2702533300563614 0.0015441316452340609 17 18 0
0.7118651730883276 0.16142921111094205 13 18 0
0.7033601642158064 0.026168788015362515 17 18 0
0.8585322110913977 0.15006962179023897 20 18 0
0.27962380352250943 -0.15474490385144493 20 18 0
0.4719941313533716 0.2128596441859855 20 18 0
0.04227848850157821 -0.2897095982768792 22 18 0
0.2988638241083967 0.17641872510509402 16 18 0
-0.8933404662042373 0.3388930291300036 24 18 0
-0.8933408416187808 0.33889306892663373 24 18 0
1.0807839470623581 0.09849059829607487 21 18 0
0.3525691931836583 -0.13969029540246042 14 18 0
0.6848673463017592 -0.2047712619561868 18 18 0
-0.3289336659189912 0.30394146218292395 23 18 0
1.2724848445327865 -0.006058949585849167 20 18 0
0.7181385139470062 0.17536527383560138 13 18 0
0.7181466730253553 0.1753639042842468 13 18 0
-0.5670616845172699 -0.27570935641586686 26 18 0
-0.5670617332052642 -0.27570936191480877 26 18 0
-1.109562486636072 0.3614929176029908 21 18 0
-1.1095631543640698 0.3614929869736079 21 18 0
0.21397843022534715 0.19210436323468924 18 18 0
0.21397788196070583 0.19210446386717356 18 18 0
-0.4130670147329576 -0.3379230903776058 17 18 0
0.8117201003313489 -0.17824503738030417 28 18 0
-0.5774141539033064 -0.27687616856497127 27 18 0
-0.4930205644894043 -0.34569286760457835 18 18 0
-0.5726930616838101 -0.276344649855246 27 18 0
-0.2697292412326957 -0.32350395385951913 18 18 0
1.0672910824680222 0.08476336129981354 17 18 0
0.3422667885235149 0.22988406730180427 22 18 0
0.3422667223382651 0.22988407584168263 22 18 0
0.29411520181295764 0.2360163565515696 21 18 0
-0.3027532824653558 -0.2441813191293698 17 18 0
1.124887245557891 -0.09770916013309663 26 18 0
0.8117086147008374 -0.17825323716679933 28 18 0
1.2640440695763868 -0.03534379289074008 20 18 0
-0.3479639729746091 0.2762269422941261 18 18 0
0.3239589820096279 -0.16110558266214164 22 18 0
-0.7163552009489803 0.32065638844466454 22 18 0
0.9009686987194814 0.1415919332856846 19 18 0
0.6990328116176461 0.0340560316445061 19 18 0
0.6542352094566286 -0.2063427737646353 17 18 0
0.796706221825991 -0.18511653317151436 19 18 0
-1.2574087842573949 0.38104689510152673 16 18 0
0.3499508872354196 0.2097103539521861 18 18 0
0.7973618816277465 -0.18529839893955521 19 18 0
0.4679336353784275 -0.23501626354574573 20 18 0
0.7119117170341881 0.16153079353505448 13 18 0
-0.08277288782107949 0.27813959580209047 19 18 0
-0.41218708888480166 -0.3387425428550365 17 18 0
1.267603272958707 -0.028108407557106502 18 18 0
-0.20837059954918183 0.2579302084039776 17 18 0
0.8980181492615675 0.14006721637672467 22 18 0
1.0504465676795531 0.0988342218081285 22 18 0
-0.813810399412295 -0.3756050126648582 18 18 0
-0.8138110883381519 -0.37560507251787045 18 18 0
0.7118592475872465 0.16142646376265152 13 18 0
0.7118632412492658 0.16142580518581073 13 18 0
0.9832567921332585 0.11514149436005522 23 18 0
0.7973378292725802 -0.18529349178682228 19 18 0
0.6240213425756997 0.12181125000749518 24 18 0
1.2278454439766666 0.0012243931774614347 18 18 0
-0.4003943098817261 0.28281919395307864 20 18 0
0.9018345473635031 0.13926773673950021 23 18 0
-0.35555275452039253 -0.33221602047339144 16 18 0
0.7131987036155742 0.17457214461223416 22 18 0
1.017227863449544 0.10711222117435854 25 18 0
-0.9162047145137515 0.34254633205722557 24 18 0
1.1039143736935964 -0.10538133657832756 19 30 0
-1.2823700951852341 0.3809871417175247 26 30 0
-1.2823700799667215 0.3809871375759583 26 30 0
-0.6478854234445119 -0.36025992321276584 27 18 0
-0.886810415574633 0.3382003315998274 23 30 0
-1.0431852429037867 0.35458061480291386 17 30 0
0.9194389932651841 -0.16118784398410183 21 18 0
0.15762663681761607 -0.2760448717638343 23 30 0
-0.32904077963637146 0.2738331523699423 24 30 0
0.9182518824804313 0.12271757774117618 28 18 0
-0.9201482595544652 0.3429698620898491 24 30 0
-0.5746000522007323 -0.2765690988800849 26 30 0
-0.5746000809493231 -0.27656910211033486 26 30 0
-0.9201492703752846 0.34297188504660286 24 30 0
1.1230108037880133 -0.09842420433150459 26 30 0
-0.84125390548214 0.33442553030749617 22 30 0
1.1561267076384063 0.07435377957909682 17 30 0
-0.5663915222965288 -0.27563348650735964 24 30 0
-0.9201493561782955 0.3429719548105283 24 30 0
0.6997148261577404 0.035579069368549786 18 18 0
-0.7969258741130021 0.346836438162223 16 30 0
0.2788758281776777 -0.26087287473294013 22 30 0
-0.44515281778480975 -0.2616287176872737 18 30 0
0.32502802934528896 -0.16090712965232168 24 30 0
0.5925837952356259 0.17998764334433334 16 30 0
-0.9201482093841514 0.34296985766502047 24 30 0
-0.5359826376206059 -0.2721808165310042 26 30 0
-0.9211517884030487 -0.384763506537254 27 30 0
0.2901581397471812 -0.2594136694342636 25 30 0
0.3250315459285226 -0.16090337660159326 24 30 0
-0.65586573969765 0.31296143420846967 14 30 0
0.704189348414793 0.028037484683524277 16 30 0
-0.9195040694194214 -0.38453814194038943 26 18 0
-0.6563616190107301 -0.36104603849933975 23 30 0
-0.7969230352400983 0.3468307811986275 16 30 0
-0.9259720125744929 -0.38511199324444306 26 30 0
-0.5508428687470937 0.32488329469578137 21 30 0
0.4093222004876033 -0.24343770564720385 17 30 0
0.8019420351003759 0.015937753594309125 25 18 0
0.8019420240108489 0.01593738131273425 25 18 0
-0.19285861344442198 0.29081919522072935 13 30 0
0.1731114629690606 0.24935121761006368 12 30 0
-0.988054710663505 0.3502964382293553 30 30 0
0.4609456821861495 -0.13354621914837764 17 30 0
-0.9211517911402963 -0.38476350156484707 27 30 0
-1.2839908617612914 0.3817484141663903 28 30 0
-1.282347172439601 0.38090243816421515 26 30 0
0.302575579101705 0.21077781508179844 27 30 0
-0.9270038578825123 0.3437093159059208 24 30 0
-0.5710934587747041 -0.2761747897542804 25 30 0
-0.5710936236052224 -0.2761748083020407 25 30 0
-0.9205502482444525 -0.38472328281245927 26 18 0
-0.9205503384898135 -0.38472329028033864 26 18 0
0.6167208591323536 0.08963944065890339 21 18 0
0.0960404350113334 0.21321874755310866 12 18 0
-0.3290436989116125 0.2738356690304229 24 30 0
-0.32803312375048055 0.27370426220785327 24 30 0
0.6142906649793733 0.09066485147734742 21 18 0
1.0802271040006108 0.09149350334718248 25 30 0
1.0802270708637038 0.0914935072593236 25 30 0
-0.08496156607027729 0.27962498119310797 29 30 0
1.2293636441038385 -0.030067592863274466 25 30 0
0.9996353105567659 -0.14311677124414587 15 30 0
-0.17609553992936486 0.28849451215436644 18 18 0
1.1221143414576276 -0.09876052044143538 25 18 0
-0.8594839173368093 0.33640922392902894 23 30 0
-0.4770553269282692 0.3182497817779709 16 18 0
-0.9205827134463718 -0.38463213144202796 26 18 0
-0.9310349651495167 0.34414402890719586 26 30 0
-0.916204639044185 0.3425463294043593 23 30 0
-0.6668935024941601 -0.3620074305057726 28 30 0
-0.922024553375772 -0.3848347785040789 24 30 0
-0.5764780300719564 -0.27677991997201407 23 30 0
-0.40418588735862 0.31147736108598134 15 30 0
-0.40418828131579404 0.3114775863399145 15 30 0
-0.8586782919675462 0.3363199718868704 24 30 0
-0.8868103429532854 0.33820033163247515 23 30 0
-1.0534259999058593 0.366266138950694 26 18 0
-0.5648328335720344 -0.2754694206253295 26 30 0
-0.9201482871870297 0.3429698660583184 24 30 0
1.1409467608185466 -0.09132141126299269 23 30 0
1.0826045102143251 0.09077161428938446 26 18 0
-0.4235223438377199 -0.25901936828138583 18 30 0
-0.5746001825151995 -0.2765689305468725 26 30 0
-0.5785704870260843 -0.2770063598060126 26 30 0
-0.5785704422580747 -0.27700635477093405 26 30 0
0.6472455338468464 0.1869123058309185 17 30 0
-0.3294957741877214 0.27389355280263267 25 30 0
-0.841254757833594 0.3344273271124379 22 30 0
-1.2823700303273395 0.3809869448543121 26 30 0
-0.5710936105584862 -0.27617483938057946 25 30 0
-0.5710934242955723 -0.2761748184209795 25 30 0
-0.5500739007921488 0.3247814562162423 25 30 0
0.15762779802701274 -0.27604463494157583 23 30 0
1.239032453527885 -0.056836179916025825 12 30 0
-0.2994654672563805 0.27002531131488583 19 18 0
-1.265433105191141 0.37835810495803684 20 30 0
-1.2621987769044596 0.3813022645849432 18 30 0
-0.5722781605710803 -0.2763079822077791 25 30 0
-0.566649429362881 -0.27567429022532464 26 30 0
-0.26656188301315564 0.2657515166908072 12 30 0
-0.32809202729160164 0.2737117970262505 27 30 0
1.1219016869227023 -0.09884093779946238 24 18 0
1.1222594215822037 -0.09870880830647659 23 30 0
0.5596610244340652 0.18467487677344538 16 18 0
-0.5386049265985059 -0.27248051436971626 24 30 0
0.47017353376644916 0.1965570785680721 20 18 0
0.5145952743890798 0.20684276911119714 14 30 0
-0.9234549195179819 -0.3849616824466787 25 18 0
0.6175418166154378 0.1294086969406164 17 18 0
-0.054806368514323335 0.2764125114787306 29 30 0
1.2692272820041617 0.003292387466964869 19 18 0
-0.32873102963528494 -0.2474524845861566 22 30 0
-0.9880547405008315 0.3502964411902648 30 30 0
0.5220232305126815 0.12283261266931773 16 18 0
-0.3368029496657934 0.2748241075944986 23 30 0
0.4596272110440853 -0.2362069883335028 15 30 0
-0.3663959425580994 0.2785630223681939 19 30 0
-0.3663939746108288 0.27856277483850106 19 18 0
-0.19158308698636917 0.2902312350270526 13 30 0
-0.860969680444457 0.3365705152848894 23 30 0
-0.870801718806411 0.337635223052497 23 30 0
0.9502032202028328 0.1287582155158558 21 30 0
0.6582001234855127 0.18272362786229657 18 30 0
0.7054939333709417 0.02502311746008548 19 30 0
0.6893733129450976 0.17990528074717987 15 18 0
0.3250278992655242 -0.16090724651608776 24 30 0
0.4314161091622907 -0.12188144100930762 18 18 0
0.7461657360828855 0.16789839410728355 15 30 0
-0.5420267125269027 0.32408992263317066 26 30 0
0.6894501142454877 0.18006794245906363 15 18 0
0.6002983844554639 0.19396076334447537 16 30 0
-0.07607749275289476 0.2786825142611369 26 30 0
0.4315594590868018 -0.12168540520502583 18 30 0
-0.5682209484963571 -0.2758512171592876 25 30 0
0.9502043074708051 0.12875999325617946 21 30 0
0.37392068538430023 -0.2504934527152268 17 18 0
1.1561234416336248 0.07434382316930122 17 30 0
0.6283785819230221 0.17469185363291373 19 30 0
0.32636904194095584 -0.16065490773679159 23 30 0
1.2695130103977708 -0.025509714088163517 28 18 0
-0.7377684238688498 0.3220915256398786 16 30 0
0.5600683272563496 -0.22133053517179932 15 30 0
-0.9259718260706453 -0.3851120018317438 26 30 0
-1.2837067109380227 0.3810921345835461 27 30 0
0.9128558927635054 -0.16259678141172743 27 18 0
-1.1123815428799122 0.36415801889876803 19 18 0
-0.5746000870829652 -0.2765691009219466 26 30 0
-0.5670533214396971 -0.2757198141022445 25 30 0
-0.5726857063477794 -0.2763539338935508 26 30 0
-1.1154569900347109 0.3621054909693377 21 30 0
1.24478825672788 -0.0538235095344536 17 30 0
-0.8380977307687891 0.3340835497701379 20 30 0
-0.05815575365747009 0.27677115791365803 27 30 0
-0.5648328214701618 -0.27546939300427353 26 30 0
0.6893098495072717 0.17977021784831942 15 30 0
-0.9880549060413029 0.35029638845679395 30 30 0
-1.2818170904945327 0.38077549392498544 27 18 0
-0.8109227671398677 0.3300763514846483 18 30 0
0.9100331514165119 0.13753962700734376 21 30 0
0.6283785376774984 0.17469186675817006 19 30 0
-0.7209910571514727 -0.3669479418132639 15 18 0
-0.5746071100077703 -0.2765601844330652 26 30 0
-0.5734373361906877 -0.27643832192260204 25 30 0
-0.5734374050102196 -0.2764383296589008 25 30 0
-0.1352834565781508 0.2850612863706568 20 18 0
1.046244736644015 -0.12391297818750766 15 30 0
-0.3357463249669333 0.2746917885919419 23 30 0
-0.826745906354308 0.33284575787572596 18 30 0
-0.33053686223064155 0.2740266646769932 26 30 0
-0.5405169729236824 0.32391336292184186 23 30 0
-0.07528115385342407 0.277340474897322 26 18 0
0.5138065828005532 0.20562346310022114 14 18 0
1.0826045974831038 0.09077184869123069 26 18 0
0.640131655817092 0.17291859520513056 17 30 0
1.0800221833126376 0.09187828995249682 21 30 0
0.37392149815964515 -0.25049239166247056 17 30 0
-0.844720581406243 0.3348028521650001 21 30 0
-0.9235918858910666 0.34334134859037146 17 18 0
0.09601292276553251 0.21322327836611296 12 18 0
0.5600657728739006 -0.22133534334597796 15 18 0
0.9070363931042754 0.13817364257440565 23 30 0
-0.9259719416513011 -0.38511168634163534 26 30 0
1.1409467370067423 -0.09132142220696743 23 30 0
-0.5355182567841377 -0.27213972394640973 24 30 0
-0.5774077258556487 -0.27688427603052784 26 30 0
0.9947551227489185 0.11247372904232959 21 30 0
1.1041278589155246 0.09158598354616894 12 18 0
1.1041170196007706 0.09158929736349687 12 18 0
1.0826048942786466 0.0907726917487829 26 18 0
-0.32904086390864234 0.2738332192896635 24 30 0
0.28485059552801995 -0.1682114873352702 23 30 0
1.2701997435174428 -0.022404697256431728 25 18 0
-1.2831658106262223 0.3816610890160401 26 30 0
-0.5355182923491104 -0.27213972801260067 24 30 0
1.145700621625149 -0.08932241218992311 25 30 0
-0.2665269189871739 0.2657293935901299 12 18 0
0.6734255643521003 -0.07561825299342241 17 30 0
-0.46342775306984635 -0.34318385985844435 26 30 0
0.6216522441909769 0.08751584622308799 23 18 0
1.1213628892888976 -0.09904712622526014 24 30 0
0.9674390354269625 0.11872974937053236 14 18 0
-0.9270039031012752 0.343709342265482 24 30 0
-0.3255485653486648 0.27338620308379324 25 30 0
-0.6004975039068071 0.30748925197440885 27 30 0
0.45770899971137397 -0.23907787674702652 15 30 0
0.3594046290409431 0.20904491952320856 23 30 0
-0.4198430349543267 -0.3385889512042042 19 30 0
-0.9285367295854808 -0.38534936329529396 26 30 0
-0.8236034948409499 -0.37645613955647045 18 30 0
-0.550073857071173 0.3247813474495167 25 30 0
0.9100327887809799 0.13753971321848205 21 30 0
0.17313646286245893 0.24936209800339795 12 30 0
-0.9880961057041361 0.3502651380435554 30 30 0
0.09496771357361707 0.21283106806480723 12 30 0
0.09493244708239124 0.2128368866212712 12 30 0
-1.152309572445005 0.3659238876360344 18 18 0
-0.5648328270038352 -0.27546939364455436 26 30 0
-1.1523066585104274 0.3659138105523291 18 30 0
0.629322803387938 0.1256908436538283 18 30 0
0.28162057951789454 -0.2605187100242707 23 30 0
-0.8634557701490747 0.33683852991610136 23 30 0
-1.2838870272311698 0.3817593919385 27 30 0
-0.9174554125312594 0.3426812960849906 24 30 0
-0.5788384814358315 -0.2770364998737096 24 30 0
0.32636905177361647 -0.16065488626713953 23 30 0
-0.5670618215085677 -0.2757093049394994 25 30 0
0.5600669385415044 -0.22133287358986634 15 18 0
1.2386914062497718 -0.05799318388529616 12 18 0
-1.1219115096367507 0.3653447642799174 22 30 0
0.6894761777232434 0.18012359408632034 15 18 0
0.8593058569743453 0.14792631682582955 23 30 0
0.8593059997770511 0.14792628855989845 23 30 0
-0.9194732359646596 -0.38462487918562693 26 30 0
-0.01443992560604481 -0.20458141908424496 26 30 0
1.272045912928759 -0.017413019467511053 26 18 0
0.6465360211667017 0.18551047412719351 17 18 0
-0.3189776512879061 0.3037418857227927 12 18 0
1.1210691375021016 -0.09916424599481773 25 30 0
0.2917677494772873 -0.16697676364486091 26 30 0
-0.6040882486059772 0.3079042465183858 30 30 0
-0.3255516139542286 0.2733886168281093 25 30 0
-0.1894521091377291 0.28928141170841515 13 30 0
-0.8683948290333952 0.3373742799892158 24 30 0
1.2296953706670202 -0.02936684806424755 27 30 0
-0.8578489240841896 0.33623165950637607 20 30 0
-0.5079953957799128 -0.26896069581897813 17 30 0
-0.6478850625453295 -0.36026018783981373 27 18 0
0.630246747199457 0.08366281573998596 21 30 0
-0.33300146309322076 0.2743414749563153 22 30 0
-0.07528122962508674 0.27734048297637515 26 18 0
0.9479245276110014 0.12927333880573252 23 30 0
0.6070128043432106 -0.2171734027589332 17 30 0
0.29176778498150463 -0.16697675783077584 26 30 0
0.9100331904844353 0.1375396113713532 21 30 0
0.41896779580112864 -0.12492802059603886 19 18 0
-0.8884662562586937 0.3383760691343516 24 30 0
1.0737190756566963 -0.12375939342524592 17 18 0
-0.5508205870034136 0.32485232553718313 21 30 0
-0.46872777006999217 -0.3436899754014691 26 30 0
1.239056636548101 -0.05680938975941985 12 30 0
-0.8633984418588269 -0.37988243922467757 19 30 0
-0.22509000675899332 -0.23408883366161318 18 30 0
-0.9803846191615248 0.34943278518405535 30 30 0
-0.45254346200012996 0.28919500769208434 16 18 0
-0.5376946060950557 -0.2723770388335649 25 30 0
-0.26651501815230044 0.26572782342308554 12 18 0
-0.5711011419267393 -0.27616505502094657 25 30 0
-1.2662801389357163 0.3814537548144316 20 30 0
1.2715124972820175 -0.0028383610484740917 21 18 0
-0.5711014106874251 -0.2761650823857912 25 30 0
-0.571101153736274 -0.2761650534096391 25 30 0
-1.128627419756988 0.36347585746453714 20 30 0
-0.5345264216294381 -0.27202648628699616 25 30 0
-0.5345263010972056 -0.272026472523861 25 30 0
-0.19289965356326583 0.29082305926358615 13 30 0
-0.5788383989434062 -0.2770365836303755 24 30 0
0.6842213316093547 0.10653521489033495 25 30 0
-0.9062959216665937 -0.38340389727721574 24 18 0
-0.4451553359759804 -0.26162606825338874 18 18 0
0.2917680105696118 -0.16697657698428478 26 30 0
0.29176807860508264 -0.16697656477587686 26 30 0
1.1409468187256973 -0.09132138727532264 23 30 0
-0.2968475804897591 -0.3262838152243528 16 30 0
-0.8711621827803071 0.3376742763509374 24 30 0
-0.3294926689513084 0.27389099235926323 25 30 0
-0.3294925956712074 0.2738909829900009 25 30 0
-0.576484481603509 -0.27677166077157284 23 30 0
-0.5764843489357308 -0.27677164583949915 23 30 0
-0.988054699581922 0.35029643518941045 30 30 0
1.1409467418549923 -0.0913214191327451 23 30 0
0.4315595536877371 -0.12168534664425139 18 30 0
0.23719334936642894 -0.26604411937332667 22 30 0
-0.2112785110849693 -0.23231549595081682 19 30 0
-0.9263550042954096 -0.38514628238286347 27 30 0
-0.8602562797415108 0.3364930743072354 19 30 0
0.2917681015308417 -0.1669764617563941 26 30 0
-0.8261992356338846 0.3317141780804134 18 30 0
-0.8633979423519508 -0.3798823964679649 19 30 0
-0.9803847243106204 0.3494328086994069 30 30 0
-0.7485480703364701 0.3427680449697718 16 30 0
0.30378922073983833 0.21193731039438704 27 30 0
-0.9123492002610019 0.3421302360314961 24 30 0
0.9261294072421031 0.12085164807153137 28 18 0
1.121898028427823 -0.09885194072261984 24 30 0
1.0432557091101922 -0.1321393959326562 15 18 0
0.09601503208754873 0.21322425897180824 12 18 0
0.5344886283469781 -0.11639707996823473 15 30 0
0.9127771732030957 -0.1626137336935901 25 18 0
0.8019412117302768 0.015935289196821623 25 18 0
-0.9195015913030892 -0.3845451230478346 26 30 0
-0.5726857258904505 -0.27635390236099616 26 30 0
0.5234419430684335 0.18962918371011134 20 30 0
0.9997472674412203 -0.14282843765901007 15 30 0
-0.5405061710161286 -0.2726946821337346 23 30 0
-0.5670617638858871 -0.2757093668405935 25 30 0
-0.05583314457333803 0.276914762984945 29 30 0
-0.9880961748022002 0.3502651455623447 30 30 0
0.6155574643450014 0.09013201055085956 17 18 0
0.5995757800729419 0.09580755795545785 17 18 0
0.3037891890758501 0.21193729382703072 27 30 0
-0.849103321038819 -0.37865756947963963 17 30 0
1.1409466806655604 -0.09132144456425921 23 30 0
-0.9251276790284999 -0.38509966777651133 27 30 0
-0.05278827162862623 0.27619602367753043 29 30 0
-0.8602554759276612 0.33649121992760245 19 30 0
-0.36740949345144985 -0.33436426169263034 18 30 0
0.6997128894735231 0.03557475535051299 18 30 0
0.9880466314351493 0.1140363080881136 24 30 0
-1.2823700425300588 0.38098695526780185 26 30 0
1.0600469566962676 0.09631758392848454 17 18 0
0.7041915856837445 0.02804746096798415 16 30 0
1.1409493405289286 -0.09131341413810032 23 30 0
-0.1232018735151746 0.28380236889231053 23 30 0
-0.9195015970800198 -0.38454512760383686 26 30 0
-0.08496365574695419 0.27962529737887654 29 30 0
-1.2231213132495442 0.37343973521233326 16 18 0
0.8019428773306425 0.015940260161511864 25 18 0
1.119094478385814 -0.09990359525862345 21 30 0
1.140430014779528 -0.09153553716578179 25 30 0
0.12848250310501358 -0.2795633012582142 23 30 0
0.29176774460164984 -0.166976765184238 26 30 0
0.9880466327194086 0.1140363282949776 24 30 0
-0.31904356747928725 0.30379010252274724 12 18 0
0.5600703100590056 -0.22133144657762283 15 30 0
-0.325551719743366 0.27338869629773777 25 30 0
0.7064693940350559 0.00253147423601572 28 18 0
-0.5726931786916475 -0.2763445350154299 26 30 0
0.30612918090502994 0.21150046407716355 28 30 0
-0.24760935680732146 0.2959040791711821 22 30 0
-0.32904070286654963 0.27383314353138793 24 30 0
-0.3290406348850408 0.2738331348377357 24 30 0
-0.5734446535506972 -0.27642921380617036 25 30 0
-0.5734445705363023 -0.2764292044527684 25 30 0
1.1219017279624834 -0.09884082894170833 24 18 0
-0.5355183204207301 -0.27213972254428115 24 30 0
-0.861557357359801 0.33663430279273726 24 30 0
0.6175508768079792 0.1294247961127469 17 30 0
-0.5500738307020651 0.324781294266912 25 30 0
-1.1286296316299111 0.36348437743185885 20 18 0
-0.9231377730663075 -0.384925073343465 23 18 0
0.5143793678563594 0.2065082080110727 14 18 0
1.140946702357547 -0.09132143659412259 23 30 0
0.9263519449263516 0.12094542858752233 28 18 0
1.120768136071294 -0.09927736692487307 21 30 0
-0.5420099128172885 0.32406666895701924 26 30 0
-0.5750166057576783 -0.2766063137643948 23 30 0
1.0488522014253878 0.10409470316049702 21 18 0
0.9483506862418792 0.1291755351558998 24 30 0
-1.1250409371553964 0.3657406115706935 20 18 0
-0.9259528830331855 -0.38516610600605844 26 30 0
1.0823166479677255 0.08009293126150333 15 30 0
0.9301825744848993 0.1317527361400734 28 18 0
-0.3560019816467181 0.3070785556059839 25 30 0
0.2788758750127382 -0.26087282622933156 22 30 0
-0.32949259361584227 0.273890924030052 25 30 0
-0.5644993055483553 -0.2754317923101454 23 30 0
-0.5764780466580678 -0.27677983741821094 23 30 0
0.6800849390696971 0.10810287663200806 25 30 0
1.2390519704269425 -0.056822520897640345 12 30 0
-0.9259527129798794 -0.3851660955341285 26 30 0
0.30539489540265286 0.21077503336863904 30 30 0
0.4605850692432268 0.20403066954471805 24 18 0
0.32041066662256296 -0.16175930497367577 25 30 0
-0.9211763807074196 -0.3846942243199026 27 30 0
0.2845133589022945 -0.1682738617712557 25 30 0
0.2845134308312247 -0.1682738489554977 25 30 0
-0.3294956421721594 0.2738934754888676 25 30 0
0.8350969440786161 0.15149104041125735 13 30 0
0.17513092755189275 0.25053126820933613 12 30 0
1.1409468448359383 -0.0913213764406727 23 30 0
-1.282943740700012 0.38116984838010853 24 30 0
-0.3880205511392413 -0.2547326938138199 16 18 0
1.1232518320030598 -0.09833933160904161 27 30 0
-0.4056196365896842 -0.33810263438132765 19 30 0
-0.9263550117813748 -0.38514627550828034 27 30 0
-1.0560468954884714 0.36647152831968666 25 18 0
0.5929918541084186 0.09913562889797882 19 18 0
0.36749812739125365 0.20826265822650378 21 30 0
0.3250278234514545 -0.160907269212927 24 30 0
0.3054178959724372 0.21042177493962952 26 30 0
1.255298770597474 -0.04478021917549712 19 18 0
0.6175421641865191 0.12940821510229267 17 30 0
-0.19289863989174136 0.2908229640379849 13 30 0
-0.3880216570926623 -0.25473169210003216 16 18 0
0.3250315716852351 -0.160903371820622 24 30 0
-0.4687278120414248 -0.3436899796724728 26 30 0
0.2917677760151974 -0.16697675646855956 26 30 0
-0.9259528945022819 -0.3851661064926601 26 30 0
-0.5645081286614578 -0.2754207593158896 23 30 0
0.704454626638451 0.0010199491260824338 23 30 0
-0.16770077678142903 0.28839102427797053 23 30 0
-0.9259528918148912 -0.38516610671500323 26 30 0
-0.09792174076508196 0.24311662324470218 28 30 0
1.2705651080514828 -0.022873712401644365 25 18 0
-0.3190055604259435 0.303763346332052 12 18 0
-0.3190281609749148 0.3037655468141186 12 18 0
0.3025755803426365 0.21077781369513965 27 30 0
-0.41168912357116055 0.3110908750431803 18 18 0
-0.8615573626698123 0.33663430339291983 24 30 0
0.9754772357575119 0.11691846339559121 24 30 0
1.1409467943139189 -0.0913213984301161 23 30 0
-0.5726857112445435 -0.27635393438034617 26 30 0
-0.5746070298607823 -0.2765603598773158 26 30 0
-0.19485758437016784 -0.3168140728524455 24 30 0
1.15608791275504 0.07423406241685479 17 18 0
0.3250279346663413 -0.16090724012826008 24 30 0
0.17531760300879642 0.250627945276269 12 30 0
-0.5771771775368643 -0.27684948112407515 24 30 0
-0.5771769074833818 -0.2768494507374493 24 30 0
0.907036379921328 0.13817364536666182 23 30 0
0.47649286931691504 -0.11045968850880665 17 18 0
0.5999577996891909 0.09651268172429825 17 30 0
1.1255835388499047 -0.09744893316239663 25 30 0
-0.6005178371277018 0.30746815362510765 27 30 0
-0.3294813535572587 0.27388167933936375 25 18 0
-0.8578486787205755 0.3362316110633202 20 30 0
0.18864493038789923 -0.2722479096544947 22 30 0
0.9227373711232002 0.12839755701972883 27 18 0
-1.2785278824298212 0.38080073968047423 24 18 0
0.5234419883294806 0.18962917740806473 20 30 0
0.5133109377913737 0.20486003141955442 14 18 0
-0.7878843902675832 0.3285885466836768 16 30 0
1.2386271712072872 -0.05820021146529238 12 30 0
1.238650867382064 -0.05818410409754263 12 18 0
-0.9234549174503226 -0.38496168228093386 25 18 0
-0.5788384542109697 -0.27703649700080596 24 30 0
-0.9803869282506054 0.34943416668559324 30 30 0
0.28947849186511715 0.20202762190845355 16 18 0
-0.6478854933144956 -0.3602599216929074 27 18 0
-0.32803314785064913 0.2737042652666803 24 30 0
-0.5746070405537594 -0.27656027976494624 26 30 0
0.6207257724921631 0.08791929682998659 21 18 0
0.6207256813567684 0.0879193364160183 21 18 0
-0.5785642492185765 -0.2770141713366778 26 30 0
-0.8267451008638548 0.33284399083686694 18 30 0
1.1248871317185956 -0.09770944833131673 25 30 0
-0.08496144769606043 0.27962496297574707 29 30 0
-0.3290407879853431 0.27383315441657197 24 30 0
0.13058686161554883 -0.27931080258962054 25 30 0
0.9127771000027562 -0.16261376893075496 25 18 0
0.9127771411594794 -0.16261376029298602 25 18 0
-0.9880959758814445 0.3502651234050711 30 30 0
-0.47094516721910923 -0.34391462999243405 25 30 0
-0.9231377934851958 -0.3849250673378797 23 30 0
-0.923137882145156 -0.3849250744927504 23 30 0
1.0432813312078881 -0.13206612082048635 15 18 0
-0.5363446398524867 -0.27223662860701725 25 18 0
-0.542017736921319 0.32407747083266075 26 30 0
0.9070366365876358 0.13817550997902045 23 30 0
-0.5682208767030805 -0.27585127919652563 25 30 0
0.6132858713013037 0.189860018190081 18 30 0
1.1400756101275027 -0.10326165963457441 18 30 0
0.9475548262624307 -0.15525080990209814 17 30 0
-0.9804526091386396 0.3494752652942176 30 30 0
-0.7485461397801902 0.3427678815493331 16 30 0
0.4291941015801411 0.20809380899018107 22 18 0
0.9641945295471009 0.11216967187317704 14 18 0
-1.1242608003254067 0.36302941733632615 20 18 0
-0.9201485779835402 0.3429698964980701 24 30 0
-0.3357430003994341 0.2746889484977955 23 30 0
0.5541422289133605 0.11281808453732627 16 30 0
-0.737771132790542 0.32209907432813295 16 18 0
-1.2825475064866256 0.3816430929457837 26 30 0
-1.2825474929270282 0.3816430946327721 26 30 0
1.098342931539167 0.07484051136835562 12 18 0
-0.3277839200301119 0.27367243335485525 28 30 0
-0.83497737456913 0.34998303812030573 18 30 0
-0.8412547797333256 0.334427358832207 22 30 0
-1.2830225477162254 0.38168075902027737 28 30 0
1.1418171738492482 -0.09095936425102716 24 30 0
0.1406389168391976 -0.27810136543144715 23 30 0
1.11687492163189 -0.10072699128678636 22 30 0
-0.8267459743367305 0.3328457652958711 18 18 0
-0.5722780667977467 -0.2763080891109643 25 30 0
-0.33299822840566484 0.274338840342618 22 30 0
0.5234420104262524 0.18962916740856534 20 30 0
0.28649288306454523 -0.1679185071729917 25 30 0
-0.5726856957169578 -0.27635393191257673 26 30 0
0.46762594474043073 0.13731297662094055 14 18 0
0.9873518443770216 0.11419699208156131 23 30 0
0.6461105144927062 0.18467096155377358 17 18 0
-0.5355182857733793 -0.2721397200244084 24 30 0
0.2816206773327071 -0.2605186141549324 23 30 0
1.1409467157486453 -0.09132143103629312 23 30 0
1.0024811148623518 -0.1357630900074276 15 30 0
-0.9123491414771994 0.3421302226576967 24 30 0
0.6400749854090153 0.17280764736755055 17 18 0
0.9127771613159028 -0.16261374598499376 25 18 0
-0.8645616931909874 0.33695853784405994 24 30 0
1.0427406842757245 0.10889297015493052 19 18 0
-0.6005188032617327 0.30746826532156085 27 30 0
-0.5764842644967866 -0.27677163646925906 23 30 0
-0.5764845658301596 -0.27677167038504735 23 30 0
-0.3290407316015967 0.2738331447265505 24 30 0
1.244785885859609 -0.05383158206748322 17 18 0
-0.015344736157490225 -0.2046348528922465 26 18 0
0.36749802760465045 0.20826266796933257 21 30 0
0.5995750352651353 0.09580607238116311 17 30 0
-0.8868101203314163 0.3382003002501061 23 30 0
1.2386535785981367 -0.05818226080613798 12 18 0
-0.3560019183778932 0.3070785495570069 25 30 0
-0.9880957150417489 0.35026618436501034 30 18 0
-0.9880947500550684 0.3502660801668572 30 30 0
-0.41225599873661556 0.2842673797236799 16 18 0
-0.33091010329117315 0.27407210387912984 22 30 0
0.9135739647956972 -0.16244642809303725 23 18 0
-0.5666494355527557 -0.27567428655018755 26 30 0
0.9483505508765517 0.1291755498847663 24 30 0
0.9483506633809318 0.12917552458062695 24 30 0
0.9182578069131972 0.12270926332667895 28 18 0
-0.32904077489575567 0.2738331501967483 24 30 0
-0.8237248475913109 -0.37612585067853527 18 30 0
1.232359720902007 -0.06203970651167614 17 18 0
-0.26656203376177157 0.26575196399687556 12 18 0
0.9313907347368655 0.1329386495508919 27 30 0
-0.578832348780979 -0.277044241365112 24 30 0
0.9263519569284318 0.12094542584901985 28 18 0
-1.2818170760806882 0.38077543435990524 27 18 0
0.2760210018166448 -0.2612407898247214 22 30 0
-0.18940589350218978 0.28927670957014445 13 30 0
-1.2827540763099714 0.3816135583676863 25 30 0
0.8070826517098572 0.1597805958984322 19 30 0
-0.07607700799855167 0.27868246252716894 26 30 0
-0.5806248840316004 -0.27724506869195265 26 30 0
0.6012573611870009 -0.09862006267864569 21 30 0
0.4313607115121746 -0.12195696482005883 18 18 0
-0.4593169550959085 -0.3427708649576579 25 30 0
0.8014879932491477 0.011321675682684735 21 18 0
0.567951406138019 0.1988285672814266 16 18 0
-0.8471009438842997 0.3350635683543378 21 30 0
0.999657422747227 -0.14305848956496325 15 30 0
-0.4723843199263093 -0.3440612132422379 28 30 0
-0.3255517160922186 0.2733886941720245 25 30 0
-0.7209971163512383 -0.3669381333400264 15 18 0
-0.568220942337061 -0.27585121772535215 25 30 0
0.3050016706482709 0.21041529866637634 28 30 0
-0.05278823247644238 0.27619602180383035 29 30 0
-0.5079947007567263 -0.26896061560016943 17 30 0
-0.572285478202251 -0.27629877423206023 25 30 0
0.13058685397979214 -0.27931080425706306 25 30 0
0.3594046261747458 0.20904491937806383 23 30 0
0.6581985831409819 0.18272387519847028 18 30 0
0.6090788869302067 0.17756780145019505 19 18 0
-1.283822003510806 0.3811234741485463 28 30 0
1.1325527375085274 -0.09472804596013062 23 30 0
-0.5079952596359545 -0.26896066474368585 17 30 0
-0.8634556972052061 0.33683854035380295 23 18 0
0.005276639917002144 -0.29379274291176305 25 18 0
-1.2838269450611925 0.38114190558047617 28 30 0
-0.9880960797710272 0.35026508943282075 30 30 0
-0.9079568719880874 -0.3835463566704698 26 18 0
-0.9285371707661734 -0.38534813048913 26 30 0
0.8593061207412697 0.14792668350293242 23 30 0
0.8593059869316114 0.14792670998906726 23 30 0
1.122113146834691 -0.09876410032751741 25 30 0
0.5763958886018046 0.10525685589789043 18 30 0
-0.9201492801138494 0.3429719468414854 24 30 0
0.6810099929603175 0.10775222404202534 23 30 0
-0.26647741511691103 0.2657056983038456 12 18 0
0.741536515550637 0.08088925447900737 17 30 0
0.9903972773528922 0.11348420623338042 22 30 0
-0.18936056628967798 0.289257435655777 13 30 0
1.2702025956017267 -0.022394787413460005 25 18 0
0.2917677896506208 -0.16697673940667487 26 30 0
-0.9234765289156239 -0.38490091573251917 25 30 0
0.3592076432303789 -0.1383431120138324 24 18 0
-0.5801415687714627 -0.27718290537334656 23 30 0
-0.013626953006675093 0.27211095479971137 22 18 0
-0.8642979246655701 0.3369299020821187 25 30 0
1.1058068933667 -0.11428031261879296 19 18 0
-0.919063157890218 -0.3845062117306661 26 30 0
-0.40465806722840447 0.31196346289032434 15 18 0
0.9873519236179795 0.11419713243609779 23 30 0
0.47658608061942903 -0.11031935624914889 17 18 0
-0.5771770053476547 -0.2768496826100774 24 30 0
-0.5771767582261597 -0.27684965480205254 24 30 0
-0.6004967829821134 0.30748913386945326 27 30 0
0.5145945369410626 0.20684225125111272 14 18 0
0.09496631894079229 0.21283180080480665 12 18 0
0.09493576400589825 0.2128368420049563 12 18 0
-0.8868103756747082 0.33820033510586084 23 30 0
1.1190969847757422 -0.09989614530752798 21 30 0
1.0802443603404137 0.09173576276164024 29 30 0
1.1182981529467626 -0.10019343796536719 20 30 0
1.2387450956778212 -0.057858664483674875 12 30 0
1.156125807597811 0.07435112507398545 17 30 0
-0.9211520910937081 -0.3847626624310927 27 30 0
0.9606286943081352 0.12024426448981357 26 30 0
0.6779313546787479 0.05659547022437801 21 18 0
-0.17943874532907947 0.28986340195159654 18 18 0
0.8019431231077477 0.015940665395157715 25 18 0
0.8019431329469066 0.01594099678191332 25 18 0
0.990399786829071 0.11348997030410773 22 30 0
1.1355862652450004 0.08146922135915109 19 18 0
-0.9062974751351595 -0.38339957739207814 24 18 0
-0.9201493773754871 0.3429719496373114 24 30 0
-0.8349781518747721 0.34998465886932334 18 18 0
-0.33398911045473095 0.27446524714107084 21 30 0
0.32286410480966754 -0.161305510773158 24 30 0
0.32286401809137216 -0.16130552683627605 24 30 0
0.9873519362318425 0.11419717132045024 23 30 0
0.9880466722792968 0.11403631917305725 24 30 0
0.0052774872990534 -0.29379262824064734 25 18 0
0.3263660859426248 -0.16065866746201873 20 320 0
-0.6692461285587066 -0.3628006622402928 25 120 0
-0.6692233080113167 -0.36278708113021907 25 120 0
0.7046612064825206 0.0009200506617902956 25 320 0
-0.9844180078109882 0.35977917353585714 27 120 0
0.7996523411250034 -0.1805637253292455 26 120 0
-0.09207516835580334 0.2422701183652714 25 320 0
0.8075684445948573 -0.17904451993209147 26 120 0
-0.6793188681830273 -0.3637091065655417 28 120 0
0.9252969169200894 0.13646989852861938 28 120 0
-0.9858220255909638 0.3599143399639055 28 320 0
-0.9900127333997729 0.3623258312777369 29 320 0
-0.07701441605508191 0.2775400330991791 26 320 0
0.928122404268486 0.1322403324183955 27 120 0
0.9262797399011643 0.12765322196102022 28 120 0
0.9295083037109192 0.13561270155387464 27 120 0
-0.9809427142735955 0.34811204348743435 27 120 0
0.811069137203334 -0.1785288021448248 28 320 0
-0.058977939028087414 0.2756075806649431 26 320 0
-0.5783539198792923 -0.2769820016340365 22 70 0
-0.9844734826696936 0.3598130359143533 27 120 0
-0.9906539850274318 0.36027215422967274 28 320 0
0.7057005152264457 0.00025418688715473037 25 120 0
-0.6692530890453633 -0.3628012571566196 25 120 0
0.9243050647166023 0.13305748806574896 26 120 0
0.9244473822475795 0.1344506819769986 28 120 0
0.7977536403743589 -0.181085255145666 27 120 0
0.7977527707364057 -0.18108542083251566 27 120 0
0.3312222139503657 -0.15975360050892343 22 70 0
0.8096917336006648 -0.17863490471428342 27 120 0
0.9244453168778741 0.13445210755452833 28 120 0
-0.5423442339095921 0.3241168377784868 26 320 0
1.1234417576114983 -0.09826716280714569 19 25 0
0.9293543595831425 0.13338456136520732 28 120 0
-0.07580153613753395 0.278807154132428 27 120 0
-0.07551021898710254 0.27862222558258143 26 320 0
-0.07551072953753252 0.278622279851218 26 320 0
-1.281314041921135 0.3813119466263966 23 70 0
0.2888031899917851 -0.16750771416025367 26 70 0
-0.9232774600161652 -0.3849351584652561 23 320 0
-0.66922239072534 -0.3627869983027378 25 120 0
0.9293834166494723 0.13559877562711034 27 120 0
-0.32836149819281435 0.2737484539648692 22 70 0
-0.013142851873580417 -0.2971362170280706 29 320 0
-0.012654635790892666 -0.2973204305744137 28 320 0
0.30539805532474434 0.21125717270390743 27 320 0
-0.0017016238538664615 -0.2958585164102712 28 320 0
1.2317386193932012 -0.023241934353863573 25 70 0
0.7970065352001289 -0.18122315345109033 26 120 0
-0.6735488005364689 -0.3626232546120402 20 70 0
0.8093417817841 -0.17870252766277855 28 120 0
0.809341500106053 -0.17870258208345757 28 120 0
0.9218237706004986 0.12732670088606735 27 120 0
0.7947003597235448 -0.18577800472888875 28 120 0
0.9293570975217665 0.133385158329906 28 120 0
0.9293565207854765 0.13338528419809073 28 120 0
0.930197520224072 0.1354711315000019 28 120 0
-0.9858213311298489 0.35991432407572105 28 320 0
0.9259185674928104 0.13637441052148477 27 120 0
-0.9857442559768622 0.3598798275820664 28 120 0
0.987605966448932 0.1141382472921505 21 320 0
0.7947009712355039 -0.18577850307873325 28 120 0
1.0802433865683805 0.09173305264885519 26 320 0
0.7975099167264351 -0.18097536566983646 27 120 0
0.7975106518096037 -0.18097522559067994 27 120 0
0.3312265201860078 -0.15974957827739392 22 320 0
-0.6478205442134412 -0.36085380361753433 27 120 0
0.9295213468748801 0.13534683154186644 28 120 0
-0.062221844182108466 0.2772059981497558 26 120 0
-0.06222255426775341 0.2772060740289876 26 320 0
0.7975068303720914 -0.18097335026628822 27 120 0
0.9301850986470741 0.1354685782095399 28 120 0
0.9301854298332483 0.13546850733899946 28 120 0
0.930200944082322 0.13547221084654365 28 120 0
0.9302013608185442 0.13547212167042838 28 120 0
0.028095213242093603 -0.19801650492755649 24 25 0
0.9273776980027882 0.12741796126307403 28 120 0
0.9258934282584244 0.13639079144230146 27 120 0
-0.923273409381986 -0.384946805595956 23 120 0
-0.5783539622125401 -0.27698200625276154 22 70 0
0.8090331528570414 -0.17876349381532888 25 120 0
0.9262675223164498 0.12765219688742366 28 120 0
0.9262673986622186 0.12765222294049092 28 120 0
0.925918716853089 0.13637437875495498 27 120 0
0.028094813443559928 -0.19801656642198845 24 25 0
-0.9791103996675891 0.3492964531655654 28 320 0
-0.9791097743926411 0.34929638571407007 28 120 0
0.9241157707864316 0.12143686868278837 28 120 0
0.9300899946124278 0.13544763130953646 28 120 0
0.9300906268463803 0.135447495998389 28 120 0
0.8103685911883348 -0.17851272588654868 26 120 0
0.9257118994953678 0.13615958073024878 28 120 0
0.7977456869632333 -0.1810823851368908 27 120 0
0.7977466248760848 -0.18108220643978204 27 120 0
0.9180803120378294 0.12262615778701595 28 120 0
0.9196604551352758 0.12227223505906945 27 120 0
-0.9858221645565558 0.3599144192210718 28 320 0
0.9252969073587747 0.1364698657238979 28 120 0
0.6833964250268526 0.10684162676207702 21 70 0
0.9295200349281416 0.1353467560195045 28 120 0
0.9300906070615335 0.13544753599708875 28 120 0
0.9300901811611567 0.13544762714857758 28 120 0
0.798495214573187 -0.1807847855291723 28 120 0
0.9179848789502253 0.12276836747066117 28 120 0
0.9252204605732894 0.1365341008456615 28 120 0
0.9252199180137082 0.13653421610649924 28 120 0
-0.9847551066519266 0.3598041300520237 28 120 0
-0.9847552857653371 0.359804143334105 28 120 0
-0.19482983381040533 -0.3168245928659707 21 70 0
0.7975067888953594 -0.18097335590711652 27 120 0
1.2710069329188287 -0.021969270900610804 23 120 0
0.7984952457932151 -0.18078488427128 28 120 0
-0.012418631032615915 -0.2970557217607081 28 320 0
-0.5983035879005986 0.3072120311974043 28 25 0
1.232256027110384 -0.020556396756732334 25 320 0
-0.5776146635794305 -0.27690763500800863 22 320 0
0.8019546894625111 0.017255419539792087 28 120 0
0.0007104232920095712 -0.2943166833260869 26 120 0
-0.9858188517438926 0.3599129251690231 28 120 0
-0.6692509504305915 -0.3628010927676946 25 120 0
-0.4720306848437937 -0.34402631940272643 21 320 0
-0.6600457772715161 -0.36196711667557885 25 320 0
0.7977523978061623 -0.18108531542661385 27 120 0
0.9229181283355418 0.12837753318442738 27 320 0
0.9229610231007397 0.12835066624451066 27 120 0
0.924961686177292 0.13293873355112132 28 120 0
0.8090215090344843 -0.1831539057928034 27 120 0
-0.001631919848858197 -0.2960909058834987 28 320 0
-0.001633432546206937 -0.29609107483712443 28 320 0
0.7977537520784719 -0.18108532668308272 27 120 0
0.7977529577546956 -0.18108547802075456 27 120 0
0.924145884686799 0.13308869050198818 28 120 0
0.9252319650964649 0.136524044022395 28 320 0
0.7946309357105583 -0.1857368219221733 28 120 0
0.7989260814714805 -0.18070245105491242 27 120 0
0.9293571531049694 0.13338514583953687 28 120 0
0.929356463531543 0.1333852963335444 28 120 0
0.8093070779769577 -0.17886500974024633 27 120 0
0.8093077987032644 -0.17886487056965025 27 120 0
-0.9906541639709139 0.3602721661616698 28 120 0
0.9244037743623517 0.12137364588710312 27 120 0
0.9244034262516055 0.12137372232339286 27 120 0
0.8090299343800469 -0.17876537013429303 25 120 0
0.8090311481723828 -0.17876513571716882 25 120 0
0.32892438007301583 -0.1601792756223134 22 70 0
0.0020335923752132262 -0.2954444984246221 27 120 0
0.7947066827761341 -0.18578187121378004 28 120 0
0.9257119424960022 0.13615956914306168 28 120 0
0.9208781297051564 0.12200364017265411 28 120 0
-0.6005015457691789 0.30748968427824647 24 70 0
0.9253035083571527 0.13646443050156806 28 120 0
0.9252203565768535 0.13653412699700146 28 120 0
0.9252200093259642 0.13653420076664544 28 120 0
-0.9865334893393153 0.34867785195359663 27 120 0
0.9252208432994252 0.13653374682595606 28 120 0
0.9252203897785163 0.13653384317171102 28 120 0
-0.9232996691785976 -0.38487266794741665 23 120 0
-0.9858179534300586 0.3599128244460921 28 320 0
0.8093422902883962 -0.17870219077143012 28 120 0
-0.5847045336246871 -0.2776953776526548 23 70 0
-0.656380415928005 -0.36104471147883305 20 320 0
-0.5355182323216341 -0.2721391910355273 21 320 0
-0.0016983577568622937 -0.29585810198902246 28 320 0
-0.47203161347405403 -0.3440263609170153 21 320 0
0.9293565281897145 0.1333852819985252 28 120 0
0.929357087461355 0.13338515994186328 28 120 0
0.7977525427335186 -0.18108528794789364 27 120 0
0.7977533009045299 -0.1810851434980969 27 120 0
0.925918648375984 0.13637439321484443 27 120 0
0.9253035894443539 0.136464413347959 28 120 0
-0.6692534653742624 -0.36280132485508415 25 120 0
0.28894345825829476 -0.25957123311003927 17 25 0
0.9294976899094153 0.1356113554868644 27 120 0
-0.016393400926193145 -0.29749724657894805 27 120 0
-0.001637224343624528 -0.29609157615735077 28 320 0
-0.0016383858098830964 -0.29609170588162403 28 320 0
0.9247265200415797 0.13296462725597644 27 120 0
0.7985048131545046 -0.1807881358639951 28 120 0
0.8087068511025305 -0.17882775116401076 28 120 0
0.8008815087712128 0.008437730560695599 23 70 0
-0.0015980198718352928 -0.29608660372522355 28 320 0
-0.0015995728018368927 -0.2960867771745794 28 320 0
0.7985001401763779 -0.1807865535912914 28 120 0
0.8093422078133988 -0.17870218229892262 28 120 0
0.8093424067592739 -0.17870214386216016 28 120 0
-0.017423871523588087 -0.29760847860075884 26 120 0
0.8019541263037814 0.01741880570992709 26 120 0
0.92093079068353 0.12213424476624127 26 120 0
-0.5363468776443782 -0.2722342766538164 22 320 0
0.9240137245888274 0.13312159426961118 27 120 0
0.8018153925955271 0.015154682932625535 25 70 0
0.05051641101038293 -0.19461192389479076 26 320 0
0.9269186303267005 0.13573411977647115 29 320 0
-0.5363553332575375 -0.2722239445232983 22 320 0
0.8096709113611714 -0.1786475398430891 27 120 0
0.8096702850876464 -0.17864766088212097 27 120 0
0.9249616558994813 0.13293874032311426 28 120 0
0.9259218057036461 0.12104020658194445 27 120 0
0.9259219002770194 0.12104018576212806 27 120 0
-0.9907100147737956 0.3602470076679574 28 320 0
0.8093079589814296 -0.17886483551865706 27 120 0
0.8093069383110804 -0.1788650326077655 27 120 0
0.9188288511578316 0.12245091455795007 27 120 0
0.8092975483281242 -0.17887096572074762 27 120 0
0.8092965798753137 -0.17887115272072932 27 120 0
0.9291315284624573 0.13199017169374486 27 120 0
0.9291315999500261 0.13199015582328846 27 120 0
-0.5363554277767539 -0.2722234323450483 22 70 0
-0.5363556833930492 -0.2722234615695793 22 320 0
0.7020074353214661 -0.0048169302529280705 27 70 0
-0.6600568275461739 -0.3619632761485193 25 120 0
-0.6498664281465328 -0.36104444641483513 28 120 0
0.7996747985746502 -0.1805682266003579 26 120 0
-0.07584240543010265 0.2399028031308858 25 320 0
-0.6508326432209296 -0.36053147324646073 28 120 0
0.45463725076769734 0.21526594668992735 28 25 0
0.9294442035053486 0.13533669389847125 28 120 0
0.7981280181406032 -0.18101388645480643 28 120 0
-0.6735417548918033 -0.36261693112888893 20 70 0
1.0802000901364 0.09161150488983584 26 320 0
1.2320377007274617 -0.021836025526241178 23 70 0
-0.062221230555544293 0.2772059461152826 26 320 0
0.9301989354502124 0.13547150868139327 28 120 0
-0.9808986947249847 0.3480898175224725 27 120 0
0.40760317444019806 0.15282112918368354 28 120 0
0.325633770739101 -0.16079153634801802 22 70 0
0.32563402973153893 -0.16079148823414088 22 70 0
0.8093082987563437 -0.1788646361543271 27 120 0
0.8093072723845837 -0.17886483434455566 27 120 0
0.9202245730510975 0.12228096334435397 27 120 0
0.7985115771380485 -0.18079038286247753 28 120 0
0.8096708013892044 -0.17864764223296808 27 120 0
0.8096700026151136 -0.17864779661084887 27 120 0
0.7043729777770255 0.00011243209715150437 27 120 0
1.230406106801746 -0.027605891963957543 24 320 0
0.8075373168113332 -0.17905946865093483 26 120 0
0.9302013358438135 0.13547212701348077 28 120 0
0.9302009690447536 0.1354722055036947 28 120 0
0.0008459108783189155 -0.29429863623912106 26 120 0
0.7962822833989542 -0.1813654330412344 27 320 0
0.7977538435620036 -0.18108530821839058 27 120 0
0.7975065632734651 -0.18097329423197914 27 120 0
0.797505870391825 -0.18097342627066745 27 120 0
0.7996744952512973 -0.18056828877050832 26 120 0
-0.09790573213190527 0.24311369939730565 25 120 0
0.9300813222961222 0.1354454324352714 28 120 0
0.9300803603415179 0.13544563831551681 28 120 0
0.8092971568182014 -0.17887115153208394 27 120 0
0.8092964154802494 -0.1788712946780098 27 120 0
-0.6508324296086092 -0.3605315869470875 28 120 0
0.8090375757260522 -0.17876102100171284 25 120 0
0.8090387438890824 -0.17876079539092857 25 120 0
-0.07407352103341909 0.2779430797760813 26 320 0
0.809691009753323 -0.17863504439381717 27 120 0
-0.9900125175250806 0.36232588575064834 29 320 0
0.8096909599643111 -0.1786350542451439 27 120 0
-0.07469426461595519 0.278535584890698 25 320 0
-0.66008157666523 -0.36196074304901177 25 320 0
-0.18728939829005348 -0.3160401763292344 22 320 0
-0.013516625097503593 -0.29592727911456906 26 120 0
0.7020715337827499 -0.005022569912221495 28 120 0
-0.6692494412151277 -0.3628009277128137 25 120 0
-0.9906541281576955 0.3602721648042407 28 320 0
-0.5783478572361951 -0.27698990067841406 22 70 0
0.30540628904376915 0.2112650904214128 27 320 0
0.9256773501327866 0.12095107964637385 27 120 0
0.9256772086936993 0.12095111079601469 27 120 0
-0.990037557022639 0.36232300603805406 29 320 0
1.0830875105061684 0.09095228935310642 26 120 0
0.7058935621111995 0.0007744234003940687 28 120 0
0.9249616380550418 0.132938744137321 28 120 0
-0.9906539758064602 0.3602721514106737 28 320 0
-0.013513593314958243 -0.29592693690500277 26 120 0
0.924954662686218 0.1329426576330555 28 120 0
-0.6600578514110742 -0.36196338240146386 25 120 0
-0.649863855867705 -0.3610456586289256 28 320 0
-0.329820046721394 0.27393502052992175 18 70 0
-0.013510875865115363 -0.2959267000121186 26 120 0
0.9196455337851174 0.12228542787543178 27 120 0
-0.019878991014769108 -0.29680236647007946 27 120 0
-0.989340414905302 0.35043539556264136 28 120 0
0.9243051029385319 0.1330574302961817 26 120 0
0.7024079513168324 -0.00437085921138956 27 120 0
0.9240136906462396 0.1331216017423043 27 120 0
0.9240135033776019 0.1331216429707523 27 120 0
0.7977538690197262 -0.18108529891826447 27 120 0
0.3058331179793257 0.2112486584153719 26 120 0
-0.5609035464176618 -0.27502574877161184 23 120 0
-0.9907134138608784 0.3602453717178861 28 320 0
0.7978647491963672 -0.18090769755396816 28 120 0
0.7978646097234331 -0.18090772414305925 28 120 0
0.9282802179241385 0.13217908402553627 28 120 0
0.9282804768280886 0.13217902662852168 28 120 0
0.9252307281656176 0.13652493578246144 28 120 0
0.7043105897191749 -4.72729392630614e-05 28 120 0
1.1457003828946848 -0.0893225139354282 22 70 0
-0.6600669911554832 -0.3619633414722096 25 120 0
-0.5387960382007986 -0.27250288732728806 24 320 0
0.8004521293952088 -0.1804137027285949 27 120 0
0.8093196518204806 -0.1787155022258987 28 120 0
0.40457925703303504 0.1535625022748403 28 120 0
0.4045793756549342 0.15356247458191458 28 25 0
0.9205169384924781 0.12208250908464323 27 120 0
-0.10042706892190359 0.24288755812377644 26 320 0
0.9281299613990581 0.13224111980371642 27 120 0
0.9244937475375693 0.13301193934333466 28 120 0
0.9244940298160561 0.1330118771451313 28 120 0
0.9246571656709602 0.13300825657243207 27 120 0
-0.9865310786428387 0.3486787396832359 27 120 0
-0.577614589130055 -0.27690740257650764 22 320 0
0.7946963410203327 -0.1857755986929028 28 120 0
0.7981699461650569 -0.1808482676678167 25 120 0
0.7947060807230554 -0.18578140870492663 28 120 0
0.7981746346480427 -0.1808499594951247 25 120 0
-0.991776889633501 0.3619006252771901 28 320 0
-0.9917771340325273 0.36190064372748476 28 320 0
-0.6005026553909959 0.30748985075024793 24 70 0
0.9300215915587858 0.13543293169349982 28 120 0
0.7977456805879555 -0.18108238985762887 27 120 0
0.7977466425167847 -0.18108220658484508 27 120 0
0.9252204009285403 0.1365340738487445 28 120 0
0.9252201019689119 0.1365341373594619 28 120 0
-0.5847044914870813 -0.2776954047874203 23 70 0
-0.9917757652180075 0.36190116381223214 28 320 0
-0.9917763717535989 0.3619012096038385 28 120 0
0.9258931944523664 0.1363908411594155 27 120 0
0.9208772977729149 0.1220040865986311 28 120 0
-0.6735427298726367 -0.3626167007999034 20 70 0
0.9294975380556981 0.13561138823769708 27 120 0
0.7947011042840071 -0.18577847022507146 28 120 0
0.9252968728331119 0.1364698587639342 28 120 0
0.809691053708823 -0.17863503396641256 27 120 0
-0.9893424038931853 0.35043328523718853 28 320 0
-0.9893428235707344 0.3504333305966019 28 120 0
0.7024079626787013 -0.004370827686171766 27 120 0
-0.010241281413956133 -0.2970443631566938 28 320 0
-0.009147062561941697 -0.29693008118263986 28 320 0
-0.9808984152183855 0.3480898104066813 27 120 0
0.924312669414818 0.13305182981387342 26 120 0
-0.06304264785821495 0.27729369426682365 25 320 0
0.7182438369236624 0.17371561191917712 30 320 0
0.7182437115535959 0.1737156332122271 30 120 0
0.704374597139365 0.00011613316576622012 27 120 0
-0.985738971874957 0.3598771325479194 28 320 0
-0.09511857511629279 0.24271110943254876 24 70 0
-0.09512145610494041 0.24271152652929917 24 120 0
-0.5363472215486502 -0.2722337855794906 22 320 0
-0.9857444589237784 0.3598798168835755 28 320 0
-0.9857448552378594 0.35987984625080127 28 320 0
0.9248462628081592 0.1211339024882231 27 120 0
0.9300901756041289 0.1354476103426663 28 120 0
0.8096913477817538 -0.1786348711079981 27 120 0
0.9293705087736618 0.13559748357505558 27 120 0
-0.018307192791438238 -0.2966249197398532 28 320 0
0.9208772870592663 0.1220040617929215 28 25 0
0.7981204100926089 -0.18101098302790955 28 120 0
0.3279678920851691 -0.16035749593760493 21 320 0
1.2706955528299728 -0.017840338020731806 25 320 0
0.924485195954517 0.13301780723340412 28 120 0
0.9244853699229469 0.1330177689038745 28 120 0
-0.09045592383047468 0.24203514155024167 26 70 0
-0.19166980101902745 -0.3164960127402545 21 320 0
-0.009417285872785371 -0.29695861375739546 28 320 0
-0.8638020390410966 0.33687789575256855 21 320 0
0.0007112409575799625 -0.29431659380600794 26 120 0
-0.9907099039808211 0.36024702680901 28 320 0
0.9202100813392354 0.12229151836780236 27 120 0
-1.2843896145746172 0.3816803335210687 26 120 0
0.9259185145442408 0.1363744311095884 27 120 0
0.809306974260062 -0.1788650296592181 27 120 0
0.8093079029327238 -0.17886485033465782 27 120 0
-0.9067192757221105 -0.38353963775060285 23 120 0
-0.9067191063091404 -0.38353962367087646 23 120 0
0.7947005035595655 -0.18577797850665104 28 120 0
0.7981281845275546 -0.18101387848562067 28 120 0
-0.649874153381379 -0.36104027426977464 28 120 0
0.9280268500796179 0.13223122394173728 27 320 0
0.7968114700162714 -0.1811143154217592 26 120 0
0.924749782641759 0.134211823497197 28 120 0
0.9247503550791633 0.13421169927329205 28 120 0
-0.9857388191934863 0.35987704877821736 28 320 0
0.925238202077193 0.13651911645666426 28 120 0
0.9252374989131323 0.13651926584897411 28 120 0
-0.6600559800201644 -0.3619632129023 25 120 0
0.9300213262700133 0.13543292069916277 28 120 0
-0.07552680338655698 0.2773811784646947 27 120 0
-0.9230020514668951 -0.38491411272436765 23 320 0
-0.923002107740757 -0.384914117272113 23 320 0
-0.9257581329267712 0.34357496888958755 22 70 0
0.9302003902777418 0.13547205499845066 28 120 0
0.9302006760497958 0.1354719938469191 28 120 0
0.30585148199242096 0.21118797243379875 26 320 0
0.8131402808916065 -0.1779709651198241 28 120 0
0.7975062608873391 -0.18097319052511665 27 120 0
0.7975056888617161 -0.1809732995329846 27 120 0
-0.9850388808358292 0.36100066384114027 28 120 0
0.7996521867163346 -0.18056374896003846 26 120 0
-0.07578736927540289 0.23989602994789877 25 320 0
-0.009149144004555475 -0.2969302964857603 28 320 0
0.9244459503821381 0.13445196265251885 28 120 0
0.9244454038225475 0.13445208104693335 28 320 0
-0.9232729110676768 -0.3849480002527741 23 120 0
-0.01606025909476492 -0.29763198775828087 28 120 0
-0.016059547573172708 -0.29763190877120854 28 120 0
0.80930741363422 -0.1788648069733884 27 120 0
0.8093081580409001 -0.1788646632300238 27 120 0
-0.9906564070202205 0.36027103620253115 28 320 0
0.010174525651811933 -0.20077152585742222 24 120 0
0.7943361448565177 -0.1855495668669723 28 120 0
0.7978605030948941 -0.1809058492393526 28 120 0
0.7978602387243693 -0.18090589963945072 28 120 0
-0.9791587812843048 0.3493333379291717 28 120 0
-0.9791594264586244 0.34933340757761006 28 120 0
-0.07393388173575156 0.27792619678764247 26 70 0
0.9243127522778088 0.13305181122689944 26 120 0
-0.06509454000549894 0.2762514269733197 27 120 0
-0.9857442299781077 0.3598798256689936 28 120 0
-0.06597256129064624 0.23843052700879977 26 70 0
-0.6600406881054386 -0.36196677569887775 25 70 0
0.28586636127517756 -0.16803059185922517 22 320 0
0.2858664650622762 -0.16803057334007618 22 320 0
0.9247366240893954 0.13295841125273208 27 120 0
-1.2830117048284138 0.38156076185744175 24 320 0
-1.2830116796547018 0.38156076851294035 24 320 0
0.9218239570856553 0.12732664607808478 27 120 0
0.7058552050161444 0.0006865615193477182 28 120 0
0.9229696774028018 0.12834530616726625 27 120 0
0.7058697759262047 0.0007199324970600267 28 120 0
0.9289269290276798 0.133302455387017 28 120 0
0.9289262693433156 0.13330259946415404 28 120 0
0.7968002562090707 -0.18110772462803149 26 120 0
0.8019563870479571 0.01726045507068689 28 120 0
0.9300804305334742 0.1354456221437362 28 120 0
0.9300812466883758 0.13544544746795545 28 120 0
0.9252228509434296 0.1365317924805089 28 320 0
0.28880319383367997 -0.16750771347626472 26 70 0
-0.6498640642699051 -0.3610457252903021 28 120 0
-0.09733363091385025 0.24300843828205707 25 120 0
-0.9857387040430035 0.35987704782282415 28 320 0
0.9205159187768863 0.12208313796086298 27 120 0
0.7975065837648792 -0.18097329056585687 27 120 0
0.929497312235368 0.13561135384925999 27 120 0
0.7180125733784026 0.1737548743727525 29 120 0
0.3550882853335926 -0.13926005962243068 23 120 0
0.8075678240786621 -0.1790447966869155 26 120 0
-0.6508323760890491 -0.36053139344818413 28 320 0
-0.6508152585338768 -0.36054051670126736 28 320 0
-0.6692162091425286 -0.3627864402819683 25 120 0
0.9294973680609597 0.1356114242884602 27 120 0
0.9293541624309952 0.1333847629418207 28 120 0
0.9293547320611067 0.13338463861804864 28 120 0
0.7947082271149477 -0.18578254574936212 28 120 0
-0.5423567944429462 0.3240877030582495 25 70 0
0.9244451697977435 0.13445220401514962 28 120 0
-0.985821274339137 0.35991433979768706 28 120 0
0.9294971431568986 0.13561138025706695 27 120 0
-1.1463820953088628 0.3689230992230004 23 120 0
-0.07740355358666166 0.24013265399691364 26 320 0
-0.9916955183796906 0.36031731003885475 28 120 0
0.7947083675415935 -0.18578259928256297 28 120 0
0.010179506043070103 -0.20077076305365263 24 320 0
-0.013513354361944297 -0.2959269811533627 26 120 0
0.3216835631641219 -0.16152385146108506 23 70 0
0.3216833495188528 -0.1615238909861468 23 70 0
0.42442268022459245 0.1740117440285777 28 25 0
-0.9858213761822755 0.35991434831057945 28 320 0
-0.5764840071622693 -0.27677169344794283 20 70 0
-1.144429747491711 0.36949571488263727 25 120 0
0.7943398465157028 -0.18555221309080464 28 120 0
0.9241390601559296 0.1330940441967133 28 120 0
0.7943401731221515 -0.18555216155743523 28 120 0
-0.9887476282284559 0.350371311480194 29 120 0
-0.5345354521754824 -0.2720152885994366 22 320 0
-0.5345356947976404 -0.27201531635790516 22 320 0
0.9205163502983397 0.12208288075488305 27 120 0
-0.9232995611468326 -0.38487300927387325 23 120 0
-0.9232994881585465 -0.3848730027800749 23 120 0
-0.9230213905785957 -0.3848597531927558 23 320 0
-0.98582140196138 0.35991434055093435 28 320 0
0.7968001737393448 -0.18110774033115412 26 120 0
0.7981745169873014 -0.18084995017174005 25 120 0
0.7981756101485505 -0.18084974169721044 25 120 0
-0.9858187101992884 0.3599129147003493 28 320 0
-0.9858181872783817 0.3599128759094824 28 320 0
0.9249544903932378 0.13294274107134532 28 120 0
1.0802025286211057 0.09161834889975162 26 320 0
-0.679043452555275 -0.3631271037120858 28 320 0
0.809691648632114 -0.1786346801245147 27 120 0
0.8096923099516197 -0.1786345523035691 27 120 0
0.9196646938914629 0.12226848031724658 27 120 0
0.7981206340405669 -0.1810110690318447 28 120 0
-0.9858541571556685 0.3614526016922035 28 320 0
0.0007825299714069584 -0.29575605548278333 27 120 0
0.9244452310326126 0.13445219069530145 28 120 0
0.7977534190009984 -0.18108512372053645 27 120 0
0.7977524334376507 -0.1810853114940364 27 120 0
0.9280334221532355 0.13223176421344665 27 320 0
0.9240200370398488 0.13311634973363365 27 320 0
0.9240199546641671 0.13311636787062825 27 320 0
0.807537798687717 -0.17905928698621815 26 120 0
0.8075535314978807 -0.17905156980777362 26 120 0
-0.06355234586682684 0.27734813677934167 27 320 0
0.9244940014041403 0.13301188033360872 28 120 0
0.9253452108855701 0.13643045132815948 28 120 0
0.7978667478843969 -0.1809086382258429 28 120 0
0.7978669002724361 -0.1809086091745055 28 120 0
-0.6508151064390657 -0.3605405984416859 28 320 0
0.9244938641510333 0.13301198523844074 28 120 0
-0.06355174789381163 0.27734808088846347 27 70 0
-0.01351551356952122 -0.2959271537669821 26 120 0
0.9233120124000839 0.1332720999239164 28 120 0
0.9300229238085769 0.13543320792184974 28 120 0
-0.6197637752523313 0.33164896811926187 28 120 0
-0.679318836949651 -0.3637091037624685 28 120 0
0.9248748050925214 0.12114064483236654 27 120 0
0.9240193080307256 0.12132272127555167 27 120 0
-0.09791992329173521 0.24311632114536993 25 320 0
-0.5419451991772385 0.3240483954664218 25 320 0
0.7985048862070007 -0.18078812191027735 28 120 0
0.9295306155739659 0.13561541249138268 27 120 0
0.9243046309943369 0.1330575320851779 26 120 0
0.9243050827590584 0.1330574325792597 26 120 0
0.8075673712710332 -0.17904499175742408 26 120 0
-0.9906542587294177 0.360272140934983 28 120 0
0.30590797986830454 0.21121004713699268 22 70 0
0.4070066946795233 0.152402622996912 28 25 0
0.9126337593354407 -0.16264339584226722 23 120 0
-0.9791103612519965 0.3492964816421641 28 320 0
-0.9791099135514797 0.3492964333464598 28 120 0
0.9282689290836181 0.1321776238747766 28 120 0
0.8075625449250111 -0.17904739065109254 26 120 0
0.8075609211435718 -0.17904770371048456 26 120 0
-0.5788326016365194 -0.2770440417926453 21 25 0
0.8103790595632007 -0.1785059559257433 26 120 0
0.809319962878885 -0.17871534873586417 28 120 0
0.8093196638031281 -0.1787154065139542 28 120 0
-0.07139432970753615 0.23925164364486742 26 320 0
0.797506488723155 -0.18097315301631545 27 120 0
0.9241165288341324 0.12143696578870546 28 120 0
0.0010039769768965979 -0.2942775514957002 26 120 0
0.7058552205315152 0.000686605199197333 28 120 0
0.9293547434416035 0.13338463660972288 28 120 0
0.9293541532140797 0.13338476542885397 28 120 0
-0.4589844323949601 0.3155142797365445 28 25 0
-0.09508206328650513 0.24270456242183744 24 70 0
-0.9857387802451398 0.35987705890496463 28 320 0
-0.6487059671757038 -0.3603358318860073 27 120 0
0.9301855465865521 0.1354684802472563 28 120 0
-0.9858181210006964 0.3599128709608226 28 320 0
-0.07749991766545643 0.2788336347751848 27 70 0
-0.9844759408288051 0.35981448394827537 27 120 0
0.7046448708659834 0.0008827307801250027 25 120 0
-0.9922773412410245 0.36156152733719177 28 320 0
-0.9922771332392865 0.3615615112410515 28 25 0
-0.679039822833366 -0.3631196955825971 28 320 0
0.9253456516704432 0.13643028852756564 28 120 0
0.8087068075070524 -0.1788277595803038 28 120 0
-0.5345358059951826 -0.2720153303921971 22 70 0
-0.5345353389822409 -0.27201527696110567 22 70 0
-0.5355265006830645 -0.27212916066193893 21 25 0
-0.6498678884510505 -0.36104364467963257 28 120 0
-0.9074354221376513 -0.3835348424902677 23 70 0
0.705873950170987 0.0007295114627815048 28 120 0
0.7977535098936299 -0.18108525289306907 27 120 0
0.7977528139336809 -0.18108538549012515 27 120 0
0.8087066754098949 -0.1788277849421261 28 120 0
0.7975060089708973 -0.18097350667767323 27 120 0
0.6833966019296145 0.10684162159881239 21 320 0
-0.6793176926033363 -0.36370644200489083 28 320 0
0.9252204541027105 0.13653382738719913 28 120 0
0.922447316095399 0.1271940047867771 26 120 0
1.0802428979650203 0.0917316838454915 26 320 0
0.7977465352591359 -0.1810822313881677 27 120 0
0.7977458018367352 -0.18108237112445535 27 120 0
-1.282901583466938 0.38115356930235184 24 320 0
-1.2829016137106997 0.3811535807091339 24 320 0
0.7985025560939232 -0.18078737701564287 28 120 0
-0.3560016402476618 0.30707852285589365 22 70 0
0.809032941621901 -0.17876365823352283 25 120 0
0.8090341408448005 -0.17876342662750042 25 120 0
-0.6669921972509172 -0.36202340570470654 25 320 0
0.8092966307127062 -0.1788711456445971 27 120 0
0.8092974836900647 -0.17887098094194392 27 120 0
0.3058434830017316 0.21118026470398057 26 320 0
1.0802238876977162 0.09175308210063586 25 70 0
-0.8602571129121594 0.3364931647596816 16 25 0
0.9295203337327097 0.1353466899557451 28 120 0
-0.906755031440555 -0.38344001742523 23 120 0
-0.6508280751548192 -0.3605337562111753 28 320 0
0.9243124486973064 0.13305200399633835 26 120 0
-0.06304176920445695 0.2772936138185025 25 320 0
0.8090407584124729 -0.1831408695728264 27 120 0
-0.00941610354911601 -0.29695848210621084 28 320 0
1.2719537384239175 -0.01859808597737398 26 320 0
0.8096786966686799 -0.17864254801506735 27 120 0
0.8096793578115083 -0.17864242023333657 27 120 0
0.7977457452706789 -0.1810823818172255 27 120 0
0.7977465915710686 -0.1810822205747074 27 120 0
0.9244938294773539 0.13301200163585428 28 120 0
-0.9079552774178531 -0.38355099452542407 23 120 0
0.9188289837375936 0.12245072308144678 27 120 0
0.8089261699324612 -0.17894281070168663 28 120 0
0.6313000029525236 -0.21010107505611486 14 25 0
0.6312970143464078 -0.21010155979768835 14 25 0
-0.6692464915486644 -0.36280069376851964 25 120 0
-0.015345680087281554 -0.2973775484755867 25 320 0
-0.9858219934825323 0.3599144061420779 28 320 0
0.9244937586103679 0.13301194935233102 28 120 0
0.929444060145281 0.135336716680042 28 120 0
0.7977528497570272 -0.1810854985669335 27 120 0
-0.07491323120583226 0.27731565076468895 26 120 0
-0.864561721596652 0.33695852196959025 21 25 0
0.7946961190720554 -0.18577571439607712 28 120 0
0.9284519754520998 0.13213796069451775 26 120 0
0.9269201696278796 0.13573356962390543 29 320 0
0.7978667007591065 -0.18090864090009048 28 120 0
0.7978669269304045 -0.18090859778267063 28 120 0
1.0244118379405638 0.11063174643758875 23 120 0
0.7020546998521626 -0.005060917347132136 28 120 0
0.7984951352950115 -0.18078480065253896 28 120 0
0.9252967465120835 0.13646988516211667 28 120 0
0.9244443574784044 0.1344532990901549 28 120 0
-0.6600615791652521 -0.3619637198463749 25 120 0
-0.5764775317942655 -0.27677986403193394 20 320 0
-0.6793156465106586 -0.36370212965228993 28 120 0
0.9243046064939474 0.13305758581149452 26 120 0
0.9243049200278356 0.1330575167524408 26 120 0
0.30535699866286803 0.2106796403584849 22 70 0
0.7985115426051641 -0.1807903894514678 28 120 0
0.9247496566299812 0.13421182942881205 28 120 0
0.9294441711633489 0.13533669245836702 28 120 0
0.9209315487805529 0.12213381507466334 26 120 0
-0.9230212948222103 -0.38485974442425325 23 70 0
0.9248462441343872 0.12113391401917496 27 120 0
0.8096699976300804 -0.17864780541697323 27 120 0
0.8096707684464113 -0.17864765644245625 27 120 0
0.9300214191896906 0.13543296777325672 28 120 0
-0.9809243474995755 0.34810296440495353 27 120 0
0.9288470364983543 0.13204938524107904 28 120 0
-0.061828030641639546 0.2758994191330108 26 120 0
0.9249542741556819 0.13294285899924313 28 120 0
-0.07468008309671449 0.2772762625682295 27 120 0
-0.10193344512986291 0.24367321278392773 26 120 0
-0.532500177303668 -0.2717950235646591 23 320 0
0.7943362332531311 -0.18554954237438587 28 120 0
-0.3258925332687563 0.2734303190326708 21 70 0
0.001008717708021197 -0.29427692187934273 26 120 0
0.702387027041283 -0.004418540522044594 27 120 0
-0.012409365751865358 -0.29705482840211783 28 320 0
0.8019528222651615 0.017414935103634652 26 120 0
0.7975127194809747 -0.18097614404532217 27 120 0
0.9293703978310468 0.1355975072945673 27 120 0
1.0803804573857276 0.09168654028110852 27 320 0
0.9301988015680078 0.135471537319191 28 120 0
0.7981203813716377 -0.18101098850604277 28 120 0
-0.6793190001602678 -0.36370911343229867 28 320 0
-0.6790397590613533 -0.36311968978814857 28 320 0
0.3289248809515599 -0.16017908808827508 22 70 0
0.3312228985019473 -0.15975349414498413 22 320 0
-0.06996938507131593 0.23904164300724245 25 320 0
0.8096701428753947 -0.17864768414290252 27 120 0
0.007075260340051013 -0.2937484501101384 27 320 0
0.007073407623429411 -0.293748661150099 27 320 0
0.7939003667512765 -0.18592999021447704 27 120 0
-0.6508318555994836 -0.3605316550134257 28 320 0
0.8093069646107831 -0.17886502753659264 27 120 0
0.8093079326556848 -0.1788648406093377 27 120 0
0.9295204241293472 0.13534675263203572 28 120 0
0.8087147585348631 -0.17882336206051472 28 120 0
-0.5783478187627419 -0.2769896666092725 22 120 0
0.8019563950848074 0.017260463267343755 28 120 0
0.9244851635401682 0.13301781046548597 28 120 0
0.9244854191749038 0.13301775414285308 28 120 0
-0.8626990740701515 0.3367564381670282 20 70 0
0.9282802112434176 0.13217908141008122 28 120 0
0.9282804602159422 0.132179026214784 28 120 0
-0.6498644406481952 -0.3610454601961623 28 120 0
-1.2828658198389258 0.38102128606947544 24 120 0
0.7043523217762436 6.525570452145486e-05 27 120 0
-0.985818699381626 0.35991288191236764 28 320 0
-0.07277339430343682 0.23945333449312864 24 70 0
0.7943364077731238 -0.18554978254945473 28 120 0
-0.648703952175454 -0.3603369950658838 27 120 0
0.7975126481421686 -0.18097612418304962 27 120 0
-0.0004234445996590446 -0.29584738427617313 26 320 0
-0.9858541251773689 0.3614525937795504 28 320 0
0.0007825058111315496 -0.2957560575692999 27 120 0
-0.864038073437616 0.3369017288741401 22 120 0
-1.2784492742579772 0.38076998336857226 24 120 0
0.9240135774850929 0.13312167682954865 27 120 0
0.9240134503083919 0.13312170482832297 27 120 0
-0.6600644567636686 -0.3619639802313121 25 120 0
0.7944891734987072 -0.18564896365570216 28 120 0
1.0244118299772271 0.11063174827125827 23 120 0
1.2703190921776502 -0.019528762331517787 26 70 0
-0.9858212470802674 0.35991431807959023 28 120 0
-0.9906538861373976 0.36027214480308356 28 320 0
0.9252969810083346 0.13646983532388332 28 120 0
0.32636975373605437 -0.16065476677472681 20 25 0
-0.0030133076200240102 -0.2947391224411886 28 320 0
0.930175943874307 0.1354662810588707 28 120 0
0.9301752567179845 0.13546642810484452 28 120 0
0.9244939718375698 0.13301188649140439 28 120 0
0.9244938203794423 0.13301191986420666 28 120 0
0.925232000189876 0.13652403656257925 28 320 0
0.8093351210170687 -0.17870645709277894 28 120 0
0.8093347675332832 -0.17870652538478468 28 120 0
-0.6600381262160983 -0.3619664240593496 25 70 0
-0.9857442712265512 0.359879802944238 28 320 0
-0.9857450428192461 0.3598798601199427 28 320 0
1.232224468953238 -0.020760874517965777 26 70 0
-0.9067175787776411 -0.38354388816161167 23 120 0
0.7058929042792074 0.0007729308592807304 28 120 0
0.929521293934515 0.1353468408677397 28 120 0
-1.2783780781461118 0.38122203264620963 24 120 0
-1.2783780342904723 0.38122204058756737 24 120 0
0.3058319664921266 0.21116917791761067 26 120 0
0.9244937661543674 0.13301193392400965 28 120 0
0.9244940169088471 0.1330118786719118 28 120 0
0.9247366853378175 0.13295839599822615 27 320 0
-0.6600627042710958 -0.3619638104914868 25 120 0
0.9257113538634258 0.13615996859980806 28 120 0
0.7978606857781453 -0.18090590416347843 28 120 0
0.7978603468831734 -0.18090596877104098 28 120 0
0.0008462077500774914 -0.29429860253116735 26 120 0
0.9247496215600651 0.13421184344484155 28 120 0
0.7020552574426095 -0.005059645827393566 28 120 0
0.9249815896691039 0.12124690325784689 28 120 0
-0.0030131911393108937 -0.29473911263555236 28 320 0
-0.06993525332981657 0.23840896100008155 27 320 0
-0.6692367882075548 -0.3627932399574609 25 120 0
-0.013516226640686387 -0.29592723407838134 26 120 0
0.28423567663431554 -0.16832133082147185 21 70 0
0.8087067820364925 -0.17882776441450773 28 120 0
0.9288115343808254 0.13208756747506656 27 320 0
0.928811443073703 0.13208758772728213 27 120 0
0.930175325225752 0.13546641934264042 28 120 0
0.9301759021635584 0.13546629588255157 28 120 0
-0.012648651484587934 -0.29707791661300414 28 320 0
-0.09647615372161084 0.24290755829312988 26 320 0
0.8096909345481513 -0.1786350591574373 27 120 0
0.9258934644498963 0.13639078398527127 27 120 0
0.7996749570770443 -0.18056828874154918 26 120 0
-1.0538454455694868 0.3664473348063106 25 120 0
0.8093349324802588 -0.17870645242860098 28 120 0
0.809335164440991 -0.17870640761445936 28 120 0
0.28856303752043055 -0.16755091656591392 25 70 0
0.7966184486110757 -0.1812970152148151 28 120 0
0.9300227756696577 0.13543319699170236 28 120 0
0.929356961816967 0.13338516660012395 28 120 0
0.9293565592235039 0.1333852544630085 28 120 0
-0.9791621479612048 0.3493355051524367 28 320 0
-0.9791616605418617 0.3493354525317063 28 120 0
0.8075672230684693 -0.1790450203266804 26 120 0
0.8075664439250233 -0.17904517054492677 26 120 0
0.8096885497282679 -0.17863686679502047 27 120 0
0.8096877459575424 -0.178637022147137 27 120 0
0.704566825084455 0.0006491046327251469 26 120 0
0.7977465830709001 -0.18108222219821155 27 120 0
0.7977457537809022 -0.18108238019980188 27 120 0
0.9281299525413493 0.1322411232740155 27 120 0
0.8093078741605825 -0.17886485190462048 27 120 0
0.8093070231270324 -0.17886501623725123 27 120 0
-0.013511942567582579 -0.29592682042590074 26 120 0
0.9202245182297591 0.12228098712039612 27 120 0
-0.6692181761031781 -0.3627866133729711 25 120 0
-0.6680133816767225 0.33492483483425795 32 120 0
-0.5846996788127775 -0.27770147563359154 23 320 0
-0.0017028895601176738 -0.2960998769225153 28 320 0
-0.0017009538272272176 -0.2960996607254023 28 120 0
-0.06320995215996524 0.2760630448376311 26 120 0
-0.6498643141880889 -0.3610454488634211 28 320 0
0.9300806196968281 0.13544558280758767 28 120 0
0.9300810628253329 0.13544548796797165 28 120 0
0.8093073577591062 -0.17886482036717546 27 120 0
0.8093082007796903 -0.17886465758167658 27 120 0
0.7024070335438828 -0.004372947498586406 27 120 0
0.7975064259233512 -0.1809731579344747 27 120 0
-0.9067548601261246 -0.38344000258389244 23 120 0
-0.06555075532144305 0.23839046372057351 26 70 0
-0.9858179428042528 0.3599128577731738 28 120 0
0.8019534014683444 0.017416647721935144 26 120 0
0.924749592040554 0.13421186485872455 28 120 0
-0.6790401070681147 -0.363120009900824 28 320 0
0.9302007866652656 0.1354722046154171 28 120 0
0.9302013380724858 0.13547208662145302 28 120 0
-0.07491220551883744 0.2773155221786241 26 120 0
0.9269187643574635 0.13573408041880544 29 320 0
-0.9791628299056813 0.34933601300174694 28 320 0
-0.9791623271402411 0.3493359587236597 28 120 0
0.7033837767249838 -0.0049006414703551444 29 70 0
0.9247362855099714 0.13295861087015723 27 120 0
0.7035560252664785 -0.00457292460754674 28 320 0
0.7996530533075813 -0.18056385220278545 26 120 0
0.9289270395776283 0.1333024290834161 28 120 0
0.8093198874797413 -0.17871536343944047 28 120 0
0.7975068439098221 -0.18097334746240254 27 120 0
0.9302009106576077 0.1354721780837566 28 120 0
0.9302012140481288 0.1354721131621362 28 120 0
-0.009183969614938281 -0.2969339896270593 28 320 0
0.7943365577080859 -0.1855497582384097 28 120 0
0.9252216814012165 0.1365327166677604 28 120 0
0.8087147170409457 -0.17882341325364848 28 120 0
0.7977527209955405 -0.18108543030511548 27 120 0
-0.06304312624681403 0.27729375888296703 25 320 0
0.929123219559897 0.13198800572840544 27 120 0
0.929123306655301 0.13198798639180975 27 120 0
0.9295302467918634 0.13561538442109242 27 120 0
0.9293571146445345 0.1333851330647833 28 120 0
0.9293564054932666 0.13338528783151882 28 120 0
0.9253454425726904 0.13643033281049138 28 120 0
-0.06114326288665372 0.27709073024374936 26 320 0
-0.061142909977344964 0.2770906925158096 26 70 0
0.9188291370327341 0.12245068971042244 27 120 0
0.9188290384192634 0.12245071117741696 27 120 0
0.9244452942699823 0.13445210477793262 28 120 0
-0.013512185543786637 -0.2959268490948644 26 120 0
-0.9230209195738329 -0.3848608316104945 23 70 0
0.8125226200251291 -0.17808830747739104 27 120 0
0.8093350906847884 -0.1787064254986748 28 120 0
0.8093349878320625 -0.17870644536952254 28 120 0
-0.6600597571636199 -0.36196268662932723 25 120 0
0.7044007964619845 0.0006749135050841875 23 320 0
0.7058929213341926 0.0007729784341882156 28 120 0
0.30540628741384857 0.21126508966714255 27 320 0
0.9208780692124239 0.1220036478118684 28 120 0
0.79469636785881 -0.18577566904060125 28 120 0
0.7935827383123751 -0.18569032000712563 27 120 0
-0.6563824618476887 -0.36104243465034563 20 320 0
0.7058828444072563 0.0007498684694559637 28 120 0
0.7978743250416178 -0.18091190339150207 28 120 0
0.7978746288061381 -0.18091184548266603 28 120 0
-0.9225960823333527 -0.38482142554406795 21 320 0
0.002164481328303343 -0.2954265381266054 27 320 0
-0.990654347149234 0.36027211038025664 28 120 0
0.9240371017391362 0.12132458886763414 27 120 0
-0.9858554424331454 0.36145329316338043 28 320 0
-0.9858549415622596 0.36145325519715377 28 320 0
0.808937844828643 -0.17893616227480288 28 120 0
0.8093318406273959 -0.17870836725334388 28 120 0
0.8093315750236525 -0.1787084185670924 28 120 0
-0.012724011158412402 -0.2973270980497784 28 320 0
0.9289269772382595 0.13330243841838968 28 120 0
-0.9857443297831792 0.35987983306351 28 320 0
0.9282689430375571 0.13217761199246447 28 120 0
-0.9906540562916792 0.36027215735768964 28 320 0
0.9301752454635547 0.13546643052247745 28 120 0
0.9301759551762995 0.13546627864960917 28 120 0
0.8096815646254867 -0.17864078867688601 27 120 0
0.8096823118059024 -0.17864064426458562 27 120 0
0.924385513882598 0.1213707524202617 27 120 0
0.9295101507018789 0.13561294480797217 27 120 0
0.9230553453339227 0.1283488038120708 28 25 0
-0.9858187388035874 0.35991291679013643 28 320 0
-0.9858181585073476 0.35991287374310216 28 320 0
0.9284604101586376 0.1321391308681469 26 120 0
-0.5783542128193726 -0.2769819190724909 22 70 0
-0.9232729937834352 -0.3849477971974447 23 120 0
0.7024070650882887 -0.004372878082513872 27 120 0
0.9249617028606182 0.1329387298652154 28 120 0
0.7947080257060837 -0.18578267561862288 28 120 0
0.7975099283277106 -0.18097535764172615 27 120 0
0.7975106227331994 -0.18097522531419552 27 120 0
0.002945429998097178 -0.2953426668612831 26 120 0
0.925917833546664 0.13637465836690513 27 120 0
0.7025405058025211 -0.00410718631411914 26 120 0
-0.07578204828992202 0.23989524572521212 25 320 0
0.0029457693147139853 -0.2953426329070577 26 120 0
0.8093421512564158 -0.17870235066415577 28 120 0
0.809341665618749 -0.17870244449026026 28 120 0
0.9294981734783087 0.13561125231186127 27 120 0
-0.09647515612064625 0.24290745237016753 26 360 0
-0.0713966015664233 0.23925197773853674 26 120 0
0.8092960846184453 -0.17887140063430834 27 120 0
-0.07578218264922984 0.23989527018624723 25 320 0
-0.07064796677587845 0.23914199179712264 27 320 0
0.9259180063638243 0.13637461575504978 27 120 0
0.8093425417114876 -0.17870211072581324 28 120 0
0.8093421085593323 -0.17870219441172752 28 120 0
0.9280398808785187 0.13223230125560256 27 120 0
0.9244854877063291 0.13301774307677822 28 120 0
0.8093385560956173 -0.17870450065078902 28 120 0
0.7978740660340167 -0.18091187264775138 28 120 0
0.7978746272761007 -0.18091176565407044 28 120 0
-0.015168143884356422 -0.2975330041558618 27 120 0
0.9252214237556848 0.13653277230664762 28 120 0
-0.06481423109148589 0.2774863299470308 27 120 0
0.9244936622846933 0.13301198031695383 28 120 0
0.7042783556633019 -0.00014206686496026042 26 360 0
0.801730706410416 0.013939808000077044 26 70 0
0.9244936881669079 0.13301196487422515 28 120 0
0.9244940352333779 0.1330118884004375 28 120 0
0.0030610986923511386 -0.29532652747340205 26 120 0
0.9247364576179531 0.13295844584542735 27 120 0
0.9293841232611715 0.1355986240912469 27 120 0
-0.09646338059351005 0.24290532844795068 26 120 0
-0.09647505669084712 0.24290743902104217 26 360 0
0.9257108288003489 0.1361600807428701 28 120 0
-0.07583761657931555 0.2399021016692649 25 320 0
-0.07394309362254924 0.27884953129175044 26 320 0
0.703559887517969 -0.004564020320817903 28 360 0
1.2297849780588137 -0.0291577293952296 26 320 0
-0.013689910135367342 -0.29719701269056514 27 120 0
0.7035745455673963 -0.004530538880149236 28 360 0
0.7035751255986178 -0.004529416916332249 28 120 0
0.7981202265631074 -0.1810110100989973 28 120 0
-0.015167806741206512 -0.297532966715866 27 120 0
-0.015165167407499413 -0.29753267361679264 27 120 0
0.9247361180444217 0.1329586467911732 27 120 0
0.9244854562921485 0.13301774987362713 28 120 0
0.9244851095845185 0.13301782626185682 28 120 0
0.928039962244474 0.1322322831077468 27 120 0
0.797519806403589 -0.18097947420027108 27 120 0
0.930022903301163 0.13543316971259298 28 120 0
1.2320013170018673 -0.022028881632367197 26 320 0
-0.07590986024960295 0.2790601465862368 27 320 0
0.8089380813366016 -0.17893611010126065 28 120 0
0.9282800109478103 0.13217907886541244 28 120 0
-0.0734589503134245 0.23955340464959374 27 120 0
0.8087068659498179 -0.17882774813238617 28 120 0
0.9241168152144935 0.12143701270005973 28 120 0
0.8075385774842896 -0.17905913684594424 26 120 0
0.3054244478546807 0.2108552596439465 26 320 0
0.7025405227410818 -0.004107152155085072 26 120 0
-0.01517112266470012 -0.2975332655954482 27 120 0
0.7977467800134959 -0.18108217697746226 27 120 0
0.9282801506314923 0.13217909894249266 28 120 0
0.7984977282595518 -0.18078574391651395 28 120 0
-0.000476716478789929 -0.2957217381132761 27 120 0
0.7981201736790525 -0.18101102162810126 28 120 0
0.705892526507267 0.0007720957951789385 28 120 0
-0.6005223514469281 0.3074693733429646 8 70 0
-0.5993043363827446 0.3073285075058079 8 70 0
-0.07212009456548149 0.2393581989123657 27 320 0
0.9294979133466382 0.1356112178537169 27 120 0
0.002950749614989047 -0.29534193665182956 26 120 0
-0.01516797481436505 -0.2975329844205148 27 120 0
-0.09643926431717496 0.24290096340991946 26 320 0
0.9282686585003604 0.13217761494774 28 120 0
-0.015171066505861884 -0.29753326002936253 27 120 0
0.7996617087659299 -0.18056609327440618 26 120 0
0.7180127915240349 0.17375484292238128 29 120 0
0.7946965641499906 -0.18577555389440475 28 120 0
0.046455461549348216 -0.19524900194946698 27 120 0
0.8075596728131685 -0.17904907333418865 26 120 0
0.7981276828157531 -0.18101380215223722 28 120 0
-0.06191417133537157 0.2775663456459889 27 70 0
-0.061911168160970705 0.27756602422824833 27 70 0
-0.07405315665731403 0.2778023233553726 25 120 0
0.7977467698184185 -0.18108218661786765 27 120 0
-0.016517166998209196 -0.29750786381842614 27 120 0
0.924485568159305 0.13301767291773048 28 120 0
0.9244852230320048 0.13301774895786356 28 120 0
0.7035751604580887 -0.004529349129840777 28 120 0
0.7035745127521679 -0.00453060199810107 28 360 0
0.8082720622272628 -0.17891418886010302 27 120 0
0.9259179147716791 0.13637464081241535 27 120 0
0.003061183430428813 -0.2953265179879169 26 120 0
0.9282801716466647 0.13217909194446628 28 120 0
0.8075594421183697 -0.17904915356476536 26 120 0
0.7981279621807067 -0.1810138971198819 28 120 0
-0.061912800887125655 0.2775662278826663 27 70 0
0.9258924843337436 0.13639109840611519 27 120 0
-0.06387806578392734 0.2777752811806948 26 120 0
0.9294978824959489 0.1356113146032554 27 120 0
0.7180127741410396 0.17375483860385357 29 120 0
0.7042530604282812 -0.00019983455715757138 26 360 0
0.8093347431523501 -0.17870649264092542 28 120 0
0.8093353351722892 -0.17870637826439376 28 120 0
0.9247263379798459 0.13296466733291265 27 120 0
-0.010249296286181996 -0.2970451887897615 28 360 0
0.9244919380065971 0.13301332877064537 28 120 0
0.7046458917999158 0.0008852887609078969 25 120 0
0.7978625476969615 -0.18090700292143694 28 120 0
0.7978631972566301 -0.18090687908882086 28 120 0
0.40711436601332285 0.15296964279806577 8 70 0
0.40510469105621294 0.15343998978549098 8 70 0
0.7035756538155431 -0.004528394757697571 28 120 0
0.7035756569506783 -0.004528389037305316 28 120 0
0.7035757283230638 -0.004528244175724117 28 120 0
-0.6125788170075464 0.3309867183903667 8 70 0
-0.6170659591342363 0.3297852360359788 8 70 0
0.7038150263907321 -0.004058799787466187 25 120 0
-0.4656313272362368 -0.34388833003800845 13 26 0
-0.9194702978103184 -0.38463303815693733 25 26 0
-0.7171548167418987 0.3384013437738116 14 14 0
-0.7171534511360215 0.33840122809987366 14 14 0
-0.7864089488079132 -0.3732154248967714 15 14 0
-0.34070153240249834 0.27533027712850183 18 26 0
1.2729082526772966 -0.009671593719756852 16 14 0
0.9997055455446089 0.11975218754304234 16 14 0
0.8019505446181078 0.01759394875092386 25 26 0
-0.10069903222798364 0.2435176781400365 25 14 0
0.6912719928838151 0.0435903553738519 14 26 0
0.5471027104843323 0.20213402013935097 14 14 0
0.9207595865274533 -0.16104748600199917 17 14 0
-0.4878600471049546 0.3197673626778663 18 14 0
0.6655388773062858 -0.207919146717417 17 14 0
-0.21127808292054823 -0.23231549231177942 18 14 0
-0.9234800529897259 -0.38489079916164354 24 26 0
1.0178710156040869 0.10695569591898153 19 14 0
-0.6045682033338383 0.3071509010294729 27 26 0
-0.5670533389939362 -0.27571982038150117 24 14 0
-0.9929648595063861 0.36259260791616804 24 26 0
-0.31777808085325016 0.27238115687374465 19 14 0
0.37080835262807377 0.2261718369138112 18 14 0
-1.1073710747798793 0.36122289962677584 15 14 0
-0.9033837622914773 -0.38326535779184584 25 26 0
-0.9033837465118313 -0.3832653564709474 25 26 0
0.7775425814578181 0.1502894916806451 13 14 0
1.103978547729683 0.09116113794419839 11 14 0
1.103973046822921 0.09116282494466915 11 14 0
0.9182579602962535 0.12270922979997141 27 26 0
0.9613033899727932 0.12604518478457838 23 26 0
-0.6821193420924957 -0.36395953513013074 26 26 0
0.7456202693312552 0.15586491727911983 18 14 0
-0.23766303820772267 0.29575743628877044 16 14 0
-0.8359325435854122 0.3338476377452891 16 26 0
0.91341331474717 -0.16248018245689555 26 26 0
0.6434200567178522 0.12114860923001902 15 14 0
-0.526964387219968 -0.271161644128931 22 14 0
0.30376228234137914 0.21002548630955048 26 14 0
-0.8308252116632231 -0.3767548664846882 22 14 0
0.6848672137322169 -0.20477228741030326 16 14 0
0.7954505716642977 -0.18137323675185793 26 26 0
-0.7564855795437723 0.32512362375090403 20 26 0
0.7231382766408934 0.17288240221787085 22 14 0
0.4305910564986229 0.20792382166495507 24 26 0
0.9332948319802468 -0.15269150970809836 15 14 0
-1.127207909603881 0.36602682780338375 16 26 0
-0.07811162009422598 0.27823579408885224 20 26 0
-0.6972348576730172 0.31851268457331344 20 14 0
0.5655293938330692 -0.22348552143717243 18 14 0
0.6880022251434876 0.04849902127171523 18 14 0
-0.70282399146144 0.3191419395285413 21 26 0
-0.45933856333805556 0.3171354353210379 12 26 0
-0.8276131927384689 -0.3764669196332637 21 26 0
-0.16895640280778565 -0.3129551836266484 15 26 0
1.2379509656473986 0.03523967944371566 16 26 0
0.1993673841354004 0.24800611792559 18 14 0
0.866413399877195 0.14853603114782152 17 14 0
0.6700026640045093 0.18173159626056856 21 14 0
-1.0708134720242655 0.3658967155405144 13 14 0
-0.8229584666231918 0.33243221167868825 18 14 0
0.9234947248278643 0.13326405445704717 30 26 0
0.37106312676463404 0.22646589141877901 18 26 0
0.37106303477630703 0.22646590348254536 18 26 0
-1.1461857816476246 0.3696808320362298 23 26 0
0.0017217918378321442 0.22763828204475556 17 14 0
0.34191996872295194 -0.15774311299845595 23 14 0
-0.10575493023742266 0.2822171863086167 17 14 0
-1.2768566834764774 0.38179247407228933 19 14 0
-0.6825743569715327 0.33713817729934276 17 14 0
-0.6821198259797139 -0.3639609669935912 26 26 0
-0.9195040431642612 -0.38453813960103045 25 26 0
0.797352952810046 -0.1852988272382492 17 26 0
0.7074747614857536 0.006799110791604543 27 26 0
-0.1356457680156277 -0.30938880790273904 18 14 0
-0.13564612791371833 -0.309388846687912 18 14 0
0.2719184442859035 0.2373010772044971 16 26 0
-0.45679247275072726 0.31658783113428496 20 14 0
0.7954445949709608 -0.18136846783221747 26 14 0
0.9183631101836452 0.12256480392674815 27 26 0
0.37902948510122303 0.22544539377526707 17 14 0
0.8585336424758568 0.15007418739656878 18 14 0
-0.903098260183625 0.3535748680571263 13 14 0
-0.4891270270191025 0.2936022439660639 14 14 0
-0.4891289854650819 0.2936024782317088 14 14 0
0.9145435799899923 0.13878325151751555 18 14 0
0.5434946858390458 0.19274484732781433 23 26 0
-0.4125033773751492 -0.33844727743276565 15 14 0
1.033705864239858 0.11132626768577132 17 26 0
-0.9929628897181568 0.3625943177914375 24 26 0
0.5584688628190988 -0.22428421672400164 14 14 0
1.0337057802890406 0.11132630607437692 17 26 0
-1.2300541687257456 0.37422199654487504 19 14 0
1.2702407197699666 0.0015004693655181905 15 26 0
-1.2440618406710051 0.38035914367867724 16 14 0
0.3525680881437078 -0.13969154675427142 12 26 0
0.35257445871264187 -0.13969018098828215 12 26 0
-0.9194705193150872 -0.3846324372903658 25 26 0
0.22438313049361214 -0.26765580392119925 23 26 0
-0.13184594821179735 -0.3102798344644813 18 14 0
0.62271853358511 0.08704876410814766 23 26 0
0.40905942380973637 0.15251321210051938 28 26 0
0.9182518790937756 0.12271780017890017 27 26 0
0.402838442096457 0.1533193796400074 28 26 0
0.5246601942168733 0.12200262901819839 19 26 0
0.7587928249036746 -0.19220951932223884 18 14 0
0.6188199821527349 0.19135005620761802 14 26 0
0.4504894672984158 -0.11717205805281274 17 26 0
1.266565283134102 -0.031706236994335925 16 14 0
-0.9142780955573656 -0.3841903354376806 17 14 0
-0.3547948915699619 -0.33282136470812307 14 14 0
-0.6175359832406689 0.3311038160091326 18 14 0
0.6912691408468016 0.04358555343668509 14 14 0
0.6188210079568462 0.19135043493715803 14 26 0
-0.5355162575183101 -0.2721420672155282 23 26 0
-0.4189854833523478 -0.3394001448430426 18 14 0
-0.8359317216609473 0.33384584840156134 16 14 0
-0.9305959262705195 0.35769963163431834 16 14 0
-0.854944311376881 0.33479843656676717 15 26 0
0.3503745980899473 0.22896956040548067 14 14 0
0.35037601129304957 0.22896937723182081 14 14 0
-0.17020071126749356 0.25269878167539117 17 14 0
-0.6470141513955658 -0.36078661261747097 26 26 0
0.6775581562875113 -0.031196296483230284 15 14 0
0.6188207609563373 0.19134993567469283 14 26 0
0.6551288486741669 0.1854297759478175 13 26 0
0.7986574852128515 0.1595029656868718 21 14 0
-0.9188786935841767 -0.3845846380422895 26 26 0
0.3591742734652197 -0.13838138417530738 23 26 0
0.9274517400906627 0.12612385089925554 21 26 0
1.0213103129585428 0.10610882734436329 16 14 0
-1.2427443358506678 0.3756291403410864 16 14 0
1.0729775369176233 0.083204420563318 17 14 0
-0.59413689651804 0.30592378225636896 27 26 0
0.6133221354764574 0.13073194656383458 17 14 0
-0.36775120533903627 -0.2522889007646803 16 14 0
0.3872105604067147 0.22238285845318098 13 26 0
1.2702504808415505 0.0015342341723852783 15 26 0
0.4090587253423656 0.15251256936921534 28 26 0
0.33378264000471475 0.21123516981488302 14 14 0
0.40286659776117406 0.15337166889865253 28 26 0
-0.9137858418224609 0.342285257081762 21 14 0
-0.8020030300120022 0.3301389698508172 16 14 0
-0.802002647632294 0.3301389279201223 16 26 0
0.19442298504561217 0.1962693672915839 14 26 0
0.4084995505562347 0.15199477641544007 28 26 0
0.7587935660242026 -0.19220566743848738 18 14 0
-0.2794213446518709 0.29991022794177224 15 26 0
0.923049169032941 0.13699464567636024 29 26 0
-0.4930186094097856 -0.34569593279438 16 14 0
-0.6698424587842489 0.314536003227451 17 14 0
-1.2775684070272864 0.3799678302649802 15 14 0
0.3790325003867907 0.22544893737717445 17 14 0
-0.9194699251454361 -0.3846339648720609 25 26 0
1.079928300633845 0.09161488003530059 20 14 0
-0.5599289791599722 -0.2749039494493713 22 26 0
-0.06571695753562769 0.2378310777927662 25 14 0
0.5419762350241114 -0.11452406348823796 18 14 0
0.5718821264963199 0.10604453727890686 14 26 0
0.9252966389066973 0.1340930767430366 27 26 0
0.4680973556416106 -0.13196573521271296 17 14 0
-0.3031700155019152 0.2704967674448736 24 26 0
-0.9162039932326903 0.34254432259235434 22 14 0
-0.3479749704648246 0.2762366041736931 16 26 0
1.1159903839360588 -0.11133606179653018 16 14 0
0.8174812000333013 0.14287638793278712 16 14 0
0.7044762041107275 0.0010692338265880787 22 26 0
-0.8255582599246213 0.3327144238053877 21 14 0
1.0213106127197285 0.10610874901976959 16 14 0
0.40905901456238997 0.15251282415344355 28 26 0
-0.3353901619934896 -0.2482820401652421 20 26 0
-0.7864079277891833 -0.3732182482881216 15 14 0
0.9182521920905224 0.12271736069068581 27 26 0
0.6536228040623667 0.07202725306403834 15 26 0
1.0729775242866744 0.08320442424478967 17 14 0
-1.1102942781280933 0.37139239116205497 15 14 0
-0.3544613434530828 -0.33308818433515225 14 26 0
-0.7915056964852704 0.3289866430890375 19 14 0
0.4880279727393055 0.13183372760014944 16 14 0
-0.6999985708483016 0.3386396395716184 16 14 0
-0.32462400026627813 0.27327730800811617 23 26 0
1.122932478690295 0.06633256668679369 17 14 0
0.9307248018496025 -0.1585767891875006 15 14 0
0.4031512094655228 0.15389496945823244 28 26 0
0.28465971860191497 0.23720212886812356 19 14 0
-1.1463013946478968 0.3739764229530674 14 14 0
0.3790335012843225 0.22545006806648377 17 26 0
0.8620783788962145 0.13439471434587696 17 14 0
0.31498453036604696 0.17313919654007512 16 14 0
0.5297789435325323 0.20429307923077508 18 14 0
-1.1281327071631364 0.36924493102032613 16 14 0
0.4101012792679341 0.221319249789171 18 14 0
0.11352470504076574 -0.2829237786959593 18 14 0
1.1115305189969087 0.08901684901827454 20 14 0
-0.37214551933810625 0.279987053270899 14 26 0
-0.8309398690813817 0.3333016369867218 18 14 0
-0.8309396933713737 0.3333016178231886 18 14 0
1.2725754305078123 -0.01083060344866636 16 26 0
-0.687809392186506 0.3165494195827979 16 14 0
-0.5096301843587075 0.29682098176128724 16 26 0
1.270234319628457 0.0014782256562190798 15 26 0
0.7925757959659596 -0.18191171641797374 17 26 0
-1.259822852967985 0.38116491675707737 18 14 0
-0.647885338772583 -0.3602599087390789 26 26 0
0.3906720503526095 -0.24824743940660615 13 14 0
1.0307841182499373 0.10378198030903504 17 26 0
1.0307842000597942 0.10378195999970134 17 14 0
0.6541666774181543 -0.20649956785386217 15 14 0
0.4031514593725816 0.15389544789461665 28 26 0
-0.5682206205372319 -0.27585132764831755 24 14 0
-0.9157160969239315 -0.3842834070493579 21 14 0
-0.5582339155911356 -0.274714846135514 20 14 0
0.9305585347549763 -0.15895690900898027 15 14 0
-0.68780967529905 0.31654943894879173 16 14 0
-0.731587801794452 0.32235819080703043 20 14 0
-0.07532974478199277 0.2391998373223117 16 26 0
-1.0532031376451594 0.366402819104996 22 26 0
0.2793675640387487 -0.2608094990687295 24 14 0
-0.9935184821561329 0.36203202221076153 24 26 0
-0.9270036968837904 0.3437093003108955 23 14 0
-0.9270036231094034 0.3437092923548129 23 14 0
-0.4838853610243462 -0.26615942800771947 24 14 0
-0.9034265871389576 -0.38314631577467306 25 26 0
-0.9034265718142054 -0.383146314424209 25 26 0
0.1613547285824849 -0.2755911727773375 19 14 0
1.0765837563972935 0.0932552492112479 17 14 0
0.6541663371711908 -0.2064996240772254 15 14 0
0.5464099110198857 0.11531927659289166 16 14 0
1.0005753997257802 0.11110386925653663 19 14 0
0.14555578084339024 -0.27903206450577506 15 14 0
0.5942368410026355 -0.10061702993580458 19 14 0
0.3171463384951641 0.21186244169594495 16 14 0
-0.682119103283765 -0.3639586695658261 26 26 0
-0.08196711033486685 0.2797028982738284 28 26 0
-0.4656367951550189 -0.3438816913800624 13 14 0
-0.8586791989755638 0.336321850959604 23 14 0
0.7514979211732423 0.16968164761737095 18 14 0
1.0243164197691048 0.11370811395063062 16 14 0
1.2040765867454952 -0.07765111887322393 16 14 0
-0.9188791307779082 -0.3845834052221036 26 26 0
-0.5726858261653771 -0.27635375054050487 25 14 0
-0.5788382714060781 -0.2770365676101702 23 14 0
-1.1459364160079215 0.3688090705157003 23 26 0
0.7920459045536005 0.15963770004518799 21 26 0
-1.0342664161415622 0.365743038756905 19 26 0
-0.5600930413832129 0.3019811360561682 17 14 0
0.8575689736311606 0.14706544460548124 18 26 0
-0.99300467222179 0.3625572355369208 24 26 0
-0.1006729118601261 0.24351264861999844 25 14 0
0.35649514869761534 0.19579247993520962 20 26 0
0.713198011619693 0.1745705790191728 20 14 0
-0.8308250975063578 -0.3767548961472452 22 14 0
-0.3439879264474066 0.3057563265954198 18 14 0
1.1786679846448749 0.0418494641709648 14 14 0
-0.6698413720446297 0.314534441132341 17 14 0
0.6736117749851923 0.18232612539638504 15 14 0
0.5722375895808707 0.10666638240354098 14 26 0
0.7595634054899513 -0.18820496170586934 18 14 0
-0.5102731874681269 -0.2692238974957996 23 14 0
0.6618577373320794 0.06731587169943928 22 14 0
-0.9849783828330264 0.36190791134882533 24 26 0
0.7062021149720643 0.01535455783773862 17 14 0
-0.1727833993209806 0.25370468663647355 17 14 0
1.2665655180226791 -0.03170576837045167 16 14 0
0.926149257125752 0.12085991233896141 27 26 0
0.40286630658896366 0.15337111489096344 28 14 0
1.0787055782160824 0.0991867053013924 17 14 0
0.55510406415912 0.18530217813517022 20 14 0
-0.5599298470762154 -0.2749027855008855 22 26 0
-0.48386544371451057 -0.26618179122064334 24 14 0
0.7072073175614633 0.00618615988257802 27 26 0
0.9182581297365534 0.12270901040778455 27 26 0
0.40903012292415103 0.15248590597511832 28 26 0
1.082630541291515 0.09118446534123452 27 26 0
0.8098639420466806 -0.18299775609677013 26 26 0
-0.6140688909496721 0.32952106943194864 10 26 0
-1.266704828693511 0.37848041740251254 16 14 0
-0.89995953679344 0.34079036850733996 22 26 0
-0.6883457722171714 0.31751236346313033 16 14 0
0.5583168141549417 -0.22456462891410492 14 14 0
-0.7440240604019565 -0.36901749768203496 18 14 0
1.1307124127374106 -0.10638830152060304 14 26 0
-0.8555052714021093 0.33597710245276485 15 14 0
0.6470824086284689 -0.05068186979347045 14 26 0
0.6470839914877063 -0.05068105039432872 14 26 0
0.4584719197727544 0.20430812726395797 21 26 0
0.4584718223538714 0.20430814004395592 21 26 0
0.9814959223420943 -0.1411381231251321 15 14 0
0.7973329456335425 -0.1852943049151123 17 26 0
-0.6140566999667253 0.3295040841930022 10 26 0
1.1308545748272754 -0.10595966883956166 14 14 0
-0.985028267227338 0.3619397268870907 24 26 0
-0.8962966487607628 0.3391978129450561 13 26 0
0.7181473984198316 0.1753638466486653 11 14 0
-0.9285296738863821 -0.38536942463322515 25 14 0
-0.9050854710951965 -0.3832710885258055 14 14 0
0.7973335302625034 -0.18529427312616484 17 26 0
0.4902123481999276 0.19399990121945357 19 14 0
-1.1663046270316602 0.37535612990651834 16 14 0
0.911442422252065 -0.16287720954724627 24 26 0
0.41482996826713703 -0.12569764192045624 17 26 0
0.6848639631657486 0.0511210442365969 21 26 0
0.5845601891808941 0.1965352545994358 12 26 0
0.7377189113100661 0.17201921405490636 19 26 0
-0.48216418619398316 -0.26598333088238557 24 14 0
-0.647881390705039 -0.3602622911376447 26 26 0
1.2720044666569799 -0.017632999084038016 22 26 0
1.192356336644974 0.05979897689038482 17 14 0
1.078702613932904 0.09917865175099916 17 14 0
0.6295210589405875 0.08399759130711114 23 26 0
0.06052641690860738 -0.28743920496371556 18 14 0
0.6089175445247877 0.19287342760217455 16 14 0
0.7829343114456188 0.1637597173826292 13 14 0
-0.8615572958924976 0.3366342961212446 23 14 0
1.2575264883923434 -0.04244208507327671 15 26 0
0.13694892166559647 -0.27854593234708913 19 14 0
0.9360045822191692 0.13192689960401036 21 14 0
0.28136636382797536 0.23761376121758546 20 14 0
-0.3431327553049933 -0.24924799146889862 21 14 0
-0.7181077072126154 0.3401807649853571 14 14 0
0.6182321294067727 -0.21543207605661904 13 26 0
0.9134222029656184 -0.16246068339019024 26 26 0
1.0065996998457873 -0.14155203315226542 18 14 0
0.17196285209953344 0.19966213178325704 16 14 0
-0.41219464906210396 -0.3387346508604882 15 14 0
-1.244055069530967 0.38033526611805496 16 14 0
1.0460526724576744 0.09995012770772656 21 14 0
1.0460526853144212 0.09995012444919031 21 14 0
0.23731308609501203 0.2434152923527817 16 14 0
0.9230491019225624 0.13699466407595032 29 26 0
1.002445692826662 0.11065401347187885 22 14 0
-0.8549482181929229 0.33480656450939944 15 26 0
0.9895646403096108 0.11368424784089746 18 14 0
0.5584199800210432 0.20046847821308475 16 14 0
-1.2427446981803711 0.37562921953549044 16 26 0
-0.9850971406999829 0.36198317832292526 24 26 0
-0.5296338655651057 -0.34919319301576673 15 14 0
-0.4663668410747021 -0.3431249124434565 13 26 0
0.6700034146067123 0.18173313870439203 21 14 0
-0.8645625291228349 0.3369604067819532 23 14 0
0.6233514126691675 0.18111771396770002 16 26 0
0.6233511496841407 0.18111775359447396 16 26 0
0.22046002883372162 0.19091079059256902 18 14 0
-1.0532031033801599 0.3664028214938878 22 26 0
-0.13563910643079016 -0.3093906106475057 18 14 0
0.46112494586502656 0.20395067200623773 20 26 0
-0.9581127517815368 0.345717267708815 19 26 0
1.133972125348525 0.08213743113222939 15 14 0
0.6540983957364269 0.1833700750364534 13 26 0
1.1031679675320862 -0.11485067109957647 15 14 0
0.32636917525607545 -0.1606548827678936 22 14 0
0.5380774111163455 0.11720099378119367 12 14 0
-0.5666493836172881 -0.2756742850682757 25 14 0
-1.0783452133797582 0.35822603097577355 17 14 0
0.7973555449650828 -0.18529955773781961 17 26 0
-0.08199974411277063 0.279707572868554 28 14 0
0.42339981501849105 -0.12365750336793814 14 14 0
0.5595915326964541 0.18455858487931426 15 14 0
0.6151950799880898 0.08944294939807543 16 26 0
-0.9532885524352999 0.35949190329754227 17 14 0
0.9183745902665943 0.12254943687758257 27 26 0
0.34109633572992837 0.2189552850117088 14 14 0
0.8145330216560027 -0.17769784414060333 17 26 0
-0.5666579045146245 -0.2756636073318969 25 14 0
0.644483894628619 0.07685161697130406 18 14 0
0.9261494763530904 0.12086001321058275 27 26 0
1.2311072922971056 -0.006282547151343135 17 14 0
0.5039340366251978 0.20621167333074422 17 14 0
0.9283817033082018 0.13342144563289232 27 26 0
1.1876620482659 -0.06887647997993747 17 14 0
-0.9935179802027846 0.36203261587114044 24 26 0
0.911355961741821 -0.16291123792516699 26 26 0
-0.40387111981902435 0.31115111583818916 14 26 0
0.6475011646737352 -0.04981539699876748 14 14 0
-0.6176647836349429 0.3314698819709795 18 26 0
-0.6383619312545297 0.3109809608859519 17 14 0
0.2861672102449233 -0.16797898051993823 21 14 0
0.6894913322414707 -0.02236476200083564 17 26 0
0.9292874066724434 0.13198437836552362 30 26 0
-0.6478851067756929 -0.3602600736995929 26 26 0
-0.3555494444604828 -0.33221865608395584 14 26 0
1.204077780150365 -0.07764654541728773 16 14 0
-0.9195041617902137 -0.3845376354090212 25 26 0
0.3790297556989761 0.22544535441267852 17 14 0
0.1491222283980916 -0.2770727357522821 15 14 0
1.1526291893518803 0.07549799236667566 17 14 0
0.2861698336660521 -0.16797643164798987 21 14 0
-0.9194704617972589 -0.38463244437598776 25 26 0
0.13639626169626523 0.2544189573383399 15 14 0
0.8433015150261188 0.1510638794655123 22 26 0
0.4031508656568309 0.15389436568851783 28 26 0
0.6863082175668157 -0.20111446674040176 16 14 0
0.465096017809262 0.20343677866772983 18 26 0
1.0175685584644725 0.1106830504845334 22 26 0
1.0175685970992665 0.11068304024966359 22 26 0
0.9936316076850237 0.11272986467759483 23 14 0
1.024659515722509 -0.1300061064538109 11 14 0
1.0246666721085018 -0.13000413797033364 11 14 0
-1.2520166761926355 0.3807534456243617 17 14 0
1.2721436183785364 -0.01685835377566419 26 26 0
-0.9851003972558461 0.3619852720465215 24 26 0
1.0013157417178211 0.11092181572301592 23 26 0
1.1386178861701433 0.0805571067626446 17 14 0
-0.53452437946035 -0.2720288973689336 24 14 0
0.218450568018103 -0.16626507076411015 16 14 0
0.9263404971328351 0.12094059244234558 27 26 0
-0.801821550825206 -0.3745616818834491 17 14 0
-0.8018203844624965 -0.3745615802159928 17 14 0
-0.8532247072815061 0.33572929810088314 19 14 0
0.23730413729189323 0.2434082666681951 16 14 0
0.6141091143054489 0.18251148352705954 14 26 0
0.6141081802231134 0.18251162312316058 14 26 0
0.9289111590668958 0.1334812548405538 27 26 0
0.6905785573708118 -0.019932954600397415 17 14 0
0.19374072106701865 0.19583093949255767 14 26 0
0.8090302676469623 -0.17876533740610287 27 26 0
1.1067145173504267 -0.10439568386683211 15 14 0
-0.8615573249487654 0.336634297847404 23 14 0
-0.9050838931857615 -0.38327561494156903 14 26 0
1.021313532625089 0.10611609427956739 16 26 0
0.31133549839077246 0.21233745230051884 18 14 0
-0.8868659946560042 -0.38188917193960975 16 14 0
0.618233521551398 -0.215425102310697 13 14 0
0.5052344196181113 0.20817844726276538 17 14 0
0.48840341348719446 0.13238949591776006 16 26 0
1.1444376981979207 -0.10168061239087836 20 26 0
1.1444375849969854 -0.1016806522180086 20 26 0
-0.3541911436570447 0.30638949698379414 15 14 0
1.1337861129071378 0.08157534728508482 15 14 0
0.13949757550680342 0.20591131553199296 15 26 0
-0.6821177883676874 -0.36395438273615055 26 26 0
-0.32571166079351166 0.2734091214015313 25 14 0
0.8508120247059934 0.15157051984257908 16 14 0
-0.30319790308503847 0.27051771365033067 24 26 0
0.8145311080243917 -0.1776994765941908 17 26 0
-0.9040504549566046 0.3555906525140245 13 14 0
0.5596600582635146 0.1846750111592155 15 14 0
-0.9050300314945111 -0.38342506930231063 14 26 0
0.5942368753137599 -0.10061702648554723 19 14 0
0.5845793470466055 0.1965697246933056 12 26 0
0.5596556215289947 0.1846673789550785 15 14 0
-0.2875270243707398 -0.3261277142388184 19 14 0
-0.1945357790983316 -0.2300786249217368 16 26 0
0.5771321312974348 -0.21870057603303975 17 14 0
1.1432794148388845 0.05811408954766348 13 26 0
-0.03216106476661424 0.2743630608293777 17 14 0
-0.680692457671999 0.31577497160055856 18 14 0
-0.6825707765371818 0.3371315294890766 17 14 0
-0.6825703222574769 0.3371314902339956 17 14 0
-0.7564847109692329 0.325121952686379 20 14 0
0.7973407168361795 -0.1852960335958903 17 26 0
-0.8224184738121205 0.33131630582580857 18 26 0
0.989158343924006 0.11377856388142747 22 14 0
0.9183745614500173 0.12254944373306492 27 26 0
0.40849823959068504 0.15199356851307322 28 26 0
0.7774995871748114 0.15017859669880723 13 14 0
0.7774980654630064 0.1501788677034839 13 14 0
0.41483193296766324 -0.12569510525286717 17 14 0
1.140950819298053 -0.09130942086375275 22 26 0
0.5746401895914843 -0.08091965448827564 15 14 0
-0.8634902397763781 -0.3796316883276892 18 14 0
0.5191670343861001 0.15708003698995496 14 14 0
0.740426538559395 -0.19167118491289373 16 14 0
-0.4923394859085404 -0.34643075999967293 16 14 0
-0.6883454340231757 0.31751232533946866 16 14 0
-0.5613709350364277 -0.27507842822694456 21 14 0
-1.1523034419100187 0.3659015183070203 17 14 0
-1.1463000347829568 0.3739751649291857 14 26 0
-0.7722304027791776 0.3438184360306494 12 26 0
-0.7667861925742162 -0.3714932482553265 17 14 0
-0.9278368959517332 0.342557438215563 20 14 0
0.6618577305342205 0.06731589814406613 22 14 0
-0.99303308204081 0.3625316339113499 24 26 0
1.2278538123672487 0.0012527301999789907 16 14 0
-0.912349361400082 0.34213019398490807 23 14 0
1.055160606731181 -0.12909952757254017 17 14 0
0.8019511329652315 0.017595683253750445 25 26 0
0.44784763090764645 0.20568673962837422 28 26 0
-0.10125578610974607 0.24296434294395466 25 26 0
0.9780218527014465 0.11633965139588606 19 14 0
-0.535518614890131 -0.27213923470402895 23 14 0
-0.9137853238629225 0.34228409269465393 21 26 0
0.5764063356805702 0.1821898169357777 12 26 0
0.5764091250243295 0.18218941985611256 12 26 0
-0.37113064178635824 0.3088224687930494 17 26 0
-0.5599298638943586 -0.2749026493422395 22 26 0
0.797341972887305 -0.18529640633066433 17 26 0
0.8098669862101695 -0.18299556752002424 26 26 0
0.7973484314974956 -0.1852952319753999 17 14 0
0.8098742211191498 -0.18299033732151318 26 26 0
-0.6825735769913032 0.3371367068968999 17 14 0
0.6218563859412458 0.08742659611343466 19 26 0
0.3114946987595674 -0.2564854388771129 14 26 0
-0.38464064503664014 0.31011174234116123 16 14 0
0.274143902700781 -0.261482367578953 20 14 0
1.1432786995677384 0.05811438662977883 13 26 0
-0.5694070334659793 -0.275974130048848 25 14 0
-0.8185998682547296 0.33090481077446243 14 14 0
-0.3445814988656725 0.30627034156088134 18 14 0
0.8019514822254551 0.017596753088599017 25 26 0
0.21450419104444238 -0.2688940615959386 12 26 0
0.3419239219860883 -0.15773877719584228 23 14 0
0.13946008378357175 0.20589296549582706 15 26 0
-0.5345375268690549 -0.2720129119553847 24 14 0
-0.9929630874952133 0.36259429107893265 24 26 0
-0.3005541854148859 0.2708338368763778 18 14 0
1.082709895617748 -0.1214114321508424 13 26 0
1.0217491276154536 -0.1377989046123901 11 14 0
1.0382592018665022 0.104987154485712 15 14 0
1.0382588425202584 0.10498725553046283 15 14 0
-0.04321483487230326 0.27531830668865015 20 26 0
1.080794789048022 0.09852064726718711 19 14 0
1.134766689452096 -0.09411018111718518 14 14 0
-0.41218596939677865 -0.3387423414836956 15 14 0
1.2276339949473447 0.0005157556888938461 16 14 0
0.9266435486312973 0.12757646173524279 26 26 0
0.08723172755041322 -0.2859857010197674 16 14 0
-0.36208855459853967 -0.3328696360653323 18 14 0
0.8461089216227775 0.137407679642494 16 14 0
-0.43291645428012465 -0.2601735774357087 23 26 0
-0.6806923342559983 0.3157749571490896 18 14 0
-1.2605081836553418 0.37776172807687075 21 26 0
1.2580663575416482 -0.04058539034245184 15 26 0
-0.37132499035789296 0.2792174508357312 14 26 0
0.6997130662581711 0.035574414768385944 17 14 0
0.9200438589766151 0.12218575469855046 26 26 0
1.0827094068916396 -0.12141059980763239 13 26 0
0.7140773629018569 0.09426328360844716 14 14 0
-0.7289985305144416 0.3211471068105563 18 14 0
-0.7289984525147671 0.32114709819719517 18 14 0
0.9332957565253445 -0.1526912973961298 15 14 0
-0.46563371190186637 -0.3438893024463222 13 26 0
-0.4656303646559848 -0.34388898257709744 13 26 0
1.1091598376989698 0.07131797222082836 18 14 0
-0.9929631037069049 0.36259414364636006 24 26 0
0.5843849403634199 0.19623256927287505 12 26 0
0.47625341080879785 0.13502532742186105 17 14 0
0.23731180267718693 0.2434143319450743 16 14 0
1.2702537857435798 0.001545613046131199 15 26 0
0.8627943654883992 -0.168029528086013 16 26 0
1.2196641890807307 -0.06968978266643805 18 14 0
0.654164257778096 -0.20650401129518411 15 14 0
-0.893932329155292 0.34014086452179104 22 14 0
-0.055779568019847216 0.27666882170571166 29 26 0
0.48802830165780203 0.13183363596907172 16 14 0
0.36562554531226465 0.2272095846915231 16 14 0
-0.35555561772969135 -0.33221342528010805 14 26 0
-0.8716069801206116 0.3377225058149415 21 14 0
-0.46246002799511216 -0.3431779994251257 22 14 0
1.040887000474418 0.10125534653987793 21 14 0
-0.5794280581550418 -0.27710279711535224 24 14 0
1.1786673239367826 0.0418494615097735 14 14 0
0.05502074731966475 0.26474828647195603 12 14 0
-0.5154738852700831 -0.269823964732295 24 14 0
0.8627918293882103 -0.16803401065429666 16 14 0
0.6918408255437323 0.04483644839001407 14 26 0
1.2282620246715055 0.04054414943003813 14 26 0
0.5353867168917107 0.18801511032384186 21 14 0
-0.25602810257627395 0.29674672820358566 21 14 0
-0.25602842788617136 0.29674676071567513 21 14 0
-0.5544568052113333 -0.27428227489065077 16 14 0
-0.9850998297753184 0.36198492415266936 24 26 0
0.49534851318435585 0.1933454760854685 17 14 0
0.34192388810871294 -0.15773889335859942 23 14 0
0.34192380964136354 -0.15773890819312364 23 14 0
-0.7465935162871571 0.32402533351531854 20 14 0
1.1041594803885761 0.09168628591349999 11 14 0
0.7910673967172109 0.16089405841987872 20 14 0
0.9182521679613833 0.12271736951790019 27 26 0
1.1326792350094277 0.06260965454248546 17 14 0
1.1418143305585289 -0.09096782464189145 23 26 0
-0.5711012648999394 -0.276165192269678 24 14 0
0.35013728280050777 0.2099146060172103 16 14 0
1.2580668530910364 -0.040584847306489015 15 26 0
0.9235367321501983 0.13322266998749588 30 26 0
0.9235367483647933 0.1332226664202457 30 26 0
-0.34313307830022827 -0.24924799025263777 21 14 0
-0.8826386930688612 0.33891918934226767 21 26 0
1.1297305620651465 -0.0958309016102443 22 26 0
0.6848699149787044 -0.20476668198260378 16 14 0
0.3038721799467658 0.23325122567503745 12 26 0
-0.8615573261932036 0.33663429245410853 23 14 0
0.2861699610041821 -0.16797630273166722 21 14 0
-0.051413922903666975 0.27620035115158914 28 26 0
-0.37112917993414907 0.3088210862524031 17 14 0
1.185087349597997 0.06218774836989134 14 14 0
0.9146001395900714 0.13656806338104452 18 14 0
0.9263513770392477 0.12094528973096996 27 26 0
0.7973512330539889 -0.18529856732337974 17 26 0
-0.985100498966659 0.3619852845276898 24 26 0
0.8433009365087004 0.15106218438565114 22 26 0
-0.6825685167146373 0.3371274761281577 17 14 0
-1.1263979857135828 0.36321234981449496 16 14 0
1.2107080148543772 -0.07425905494916947 17 26 0
-1.1663085640261803 0.37537003419770776 16 14 0
0.5052351256252061 0.20817968469322623 17 26 0
1.1906050398711148 -0.08382247047374657 14 26 0
1.2702536123367627 0.0015460565878590228 15 26 0
0.5833806410119954 0.19445361800258448 12 26 0
-0.7865484192731493 -0.37282642700723007 15 14 0
-0.5794280624818912 -0.27710279773809426 24 14 0
-0.5355162008471994 -0.2721421792728269 23 26 0
-0.9071324003479708 -0.38347337219369815 24 26 0
0.92489072881458 0.13435538339766806 27 26 0
-0.4345091707135411 -0.2603619750892548 14 26 0
-0.7722270916117151 0.34381831145966274 12 26 0
0.9407305469239065 0.1331994889122277 18 14 0
0.5845567848973872 0.1965357668715714 12 26 0
-0.10571699949455303 0.28220924788365903 17 14 0
1.2196681667986695 -0.06967652649250755 18 14 0
-1.1435892777148746 0.36977071192053523 25 26 0
0.7986568478463473 0.1595013186752689 21 14 0
-0.10207928997714744 0.24312510887151687 25 26 0
0.9407267750710324 0.13319503972968624 18 26 0
0.7404277856590405 -0.19166668671560705 16 14 0
-0.840963496638553 -0.3776477247390692 17 14 0
-0.3209898641728036 0.2727943949057587 22 26 0
-0.16605945576166298 -0.31389447135294435 15 26 0
0.21868656662062338 -0.1660926811077167 16 14 0
1.1418211508730831 -0.0909470243636484 23 26 0
0.33592081932556295 0.23105958818606037 16 14 0
0.7925765875924244 -0.18191283076941664 17 26 0
1.270245654385499 -0.024073365136524125 26 26 0
1.0583037253741745 0.09682902685711105 20 14 0
-0.37129105420444736 0.27918581011394517 14 14 0
0.3142122920897336 -0.1477013481775487 15 14 0
0.3287613256448794 0.16965854267945446 17 14 0
0.3419200776385079 -0.1577429858192855 23 14 0
0.488402952717968 0.13238959058476643 16 26 0
-0.992962805509075 0.3625943112833822 24 26 0
0.4028392216005553 0.15332082569023134 28 26 0
0.926129504599448 0.12085179011790419 27 26 0
0.1943936329638844 0.19624982593393037 14 26 0
0.667095419048987 -0.20420881078394665 17 14 0
1.0225750683832988 0.1093021755642365 16 14 0
0.6187079568732647 0.1911374067731961 14 26 0
0.6187068251281319 0.1911375815895825 14 26 0
0.2848476425145135 -0.1682142919396253 22 14 0
-0.8103373521162919 0.33105209688847564 21 14 0
0.9263519561117195 0.12094554373347585 27 26 0
-0.4663669397741518 -0.34312407254505944 13 26 0
1.1029845512893695 -0.11539019588478015 15 26 0
1.1971446441299651 -0.06251124186383493 14 26 0
-0.6510019646517928 0.3327306989597077 17 14 0
-1.2675406490757737 0.38153775798394635 16 14 0
1.2702515609952558 0.0015379336363971108 15 26 0
-1.2427430119126008 0.3756243660072704 16 14 0
0.9323584732768946 0.13500977122240534 29 26 0
0.2895039512564773 -0.152810431287622 16 14 0
0.2895056520424519 -0.15281009602109832 16 14 0
1.0710534436193166 0.09516072206150042 15 14 0
-0.4821844482573228 -0.2659606505221468 24 14 0
-1.2520208942461377 0.38076819691707486 17 14 0
1.2665584332665496 -0.03172996255379506 16 14 0
-0.9851002741411456 0.36198526594101593 24 26 0
0.7930437939798032 -0.1860859282580557 26 14 0
-0.23765505241664067 0.2957525673740726 16 14 0
-1.1639856010846172 0.36717391578418085 16 14 0
-1.1639851287348995 0.36717386611540576 16 14 0
-0.5294027777475946 0.3229922086724894 16 14 0
0.31498562176526795 0.17314005109013803 16 26 0
0.7404702275588763 -0.19151721728472262 16 26 0
1.122108041916806 -0.09877938987097368 24 26 0
0.6188202666434719 0.19135054908358592 14 26 0
-1.145932895854805 0.3687964043540115 23 26 0
-0.8641675789764711 0.33691755688861397 21 26 0
1.037186107440796 0.10218253632086587 15 14 0
-0.02017719035336527 0.2730564783895098 19 14 0
1.0983941641102286 0.07502105483104866 11 14 0
1.0984034961181985 0.07501791160452673 11 14 0
1.0826312506722655 0.09118645971751967 27 26 0
0.36749780123573283 0.2082626906368462 20 14 0
0.5055856092205003 -0.10226143302254008 16 14 0
0.4279746161805701 0.17917213903016568 27 26 0
1.1237909094147258 0.08549453038508924 18 14 0
0.47258779430915543 0.20243641557601558 23 26 0
-0.9070973580536291 -0.38357104556574567 24 26 0
0.41009625987346354 0.22131273522669886 18 26 0
1.082888169577838 -0.1208982519557057 13 14 0
-0.9143173960428721 -0.3840800229443776 17 14 0
0.8980182434012032 0.14006718405689852 20 14 0
1.270148626134265 0.0011805633910218112 15 26 0
-0.5333230264045292 -0.27189166760986233 22 14 0
1.1370670765620907 0.08096567142321386 19 26 0
0.7954506536370728 -0.18137331319655756 26 26 0
0.6500881799587725 0.1188731166754715 24 14 0
-0.9195040298928518 -0.38453813923622854 25 26 0
-0.5710935079078253 -0.2761747950168507 24 14 0
-0.8716070260443777 0.3377224921731448 21 14 0
-0.8963163637762821 0.3392336313285755 13 26 0
-1.2780856760466934 0.38187431721087683 15 14 0
1.2721436400979442 -0.016858284979874148 26 26 0
0.539874672963294 0.15167514494851253 15 14 0
-0.9656993719729026 0.34788327216635057 21 14 0
0.4252499158687148 0.1798057474390857 27 26 0
-0.3692464123954553 0.3070587606205699 17 26 0
-0.6698416191141857 0.3145345069376374 17 14 0
0.933209223705723 -0.1528890830531414 15 14 0
-0.858679205113822 0.33632185075917564 23 14 0
0.1452855947287678 -0.2791797321965922 15 26 0
0.3051324241268449 0.21024956519500215 21 26 0
-0.43453246405060153 -0.2603382048150827 14 26 0
0.8104227136832557 -0.18258901028284424 26 26 0
-0.3246129884999548 0.2732683970043282 23 14 0
-0.6470227582865619 -0.3607813509806575 26 26 0
-0.07503058215115338 0.23916347691968856 16 14 0
0.5236011588613588 -0.09701128608884953 15 14 0
1.022574808051309 0.1093021519663175 16 14 0
-0.5948731170188248 0.3068377946781052 27 26 0
-0.85322387396418 0.33572749341779745 19 14 0
-0.9850847729150093 0.3619754276710662 24 26 0
0.5470846552738248 0.2021024587275652 14 14 0
0.7470913259911017 0.17005845792970295 14 14 0
1.2425338706626947 0.03230460448486505 17 14 0
-0.7625732481405547 0.3248126199627089 12 14 0
0.7021800249888978 -0.004815129885179769 30 26 0
-0.3544664983243751 -0.33308488036580136 14 14 0
-0.5948730523830366 0.30683764409003583 27 26 0
0.33062130040206866 0.2317400833005662 18 14 0
-0.23766374149765687 0.29575750675091644 16 14 0
-0.8276133565504351 -0.3764669020711432 21 26 0
-0.6470158525903787 -0.3607855806260029 26 26 0
-0.913785804394199 0.3422852568567018 21 14 0
0.5754111992733931 -0.22199562437607784 17 14 0
0.985925363846195 0.11452038676343766 19 26 0
1.2310959521637668 -0.0063206616875184345 17 14 0
1.2310959322287045 -0.0063205971844283075 17 14 0
-0.35319749229502645 0.3055026136505733 15 14 0
0.7217325978131155 0.17312208836403223 20 14 0
0.7181250719042314 0.1753149393673931 11 14 0
-1.2300539563822213 0.3742219730528609 19 14 0
1.1745675047562003 -0.09021715185526007 18 26 0
0.40313563507553557 0.15386656311475827 28 26 0
0.9263407840791459 0.1209407131395156 27 26 0
-0.35478891930944556 -0.3328264611359971 14 14 0
-0.6049690282542088 0.3079831783590557 27 26 0
0.6565146159892968 0.17027649249332386 16 14 0
-0.9050298079316784 -0.3834257125747919 14 26 0
-0.9195045224380478 -0.38453661723553406 25 26 0
0.8019514902997709 0.017596758776117886 25 26 0
-1.1080671640620179 0.3636419823911694 15 14 0
-0.2313947712037381 0.2947066481041952 19 14 0
0.47258769039356424 0.20243642846107085 23 26 0
1.2575280875493728 -0.04243742117468234 15 26 0
0.7231389973060381 0.17288398268325691 22 14 0
-0.9234803531111205 -0.3848900108302685 24 26 0
1.226640475383996 -0.06524893310659494 19 26 0
-1.1073835744848253 0.3612665492384049 15 14 0
0.9101882907602351 0.1396425429234721 20 26 0
0.13949880987036276 0.20591129082199813 15 14 0
1.2584522073042446 -0.04164288833132862 19 14 0
0.17196124186045125 0.19966094098369855 16 14 0
-0.8309405669437623 0.33330339737332476 18 14 0
0.3666559698361843 -0.24928221221403404 17 14 0
0.20689165439360369 -0.26998809296580045 21 14 0
0.3843957773406551 -0.24672639162423698 17 14 0
-0.9038708160292351 -0.3831894875019771 23 26 0
1.2462675762829267 0.028183425852866553 15 14 0
0.5106775007675942 -0.22877799274946373 11 14 0
0.38972810923156004 0.18812056218010678 24 26 0
0.3897281522490746 0.18812055227174157 24 26 0
-0.5807382999781674 -0.35470927952865006 18 14 0
-0.7669335173958943 -0.371070632994059 17 26 0
1.1210728308401126 -0.09915323334654834 24 26 0
0.2073100352446371 0.24525755652952408 15 26 0
0.7180344017774035 0.1751321159176876 11 26 0
0.7180415038134716 0.17513092320629972 11 26 0
-0.6819381610881896 -0.36338476527813873 26 26 0
1.0243171599841816 0.11370999347089489 16 14 0
-1.2427505511077928 0.37564997701809905 16 14 0
-0.8737446695654475 0.33795597332101696 20 14 0
0.2691538209660806 -0.26212346575790546 19 14 0
-0.07500352349316622 0.23916020545443545 16 14 0
1.141814388715421 -0.09096780039651553 23 26 0
1.073079778986182 0.10077651571053216 15 14 0
-0.14371019357698167 0.2490119246869083 18 14 0
0.6632411665745925 0.06648427081720429 20 14 0
0.40854890736636024 0.15204018187207544 28 26 0
0.9183632302782521 0.1225646413234709 27 26 0
-0.9589682575202115 0.34715745428493805 19 14 0
-0.8678771283904094 -0.38001182494217783 15 14 0
0.7231389780383464 0.17288397181051599 22 14 0
-0.8869409624979411 -0.3816822015840898 16 14 0
-0.6470171655338849 -0.360784770104735 26 26 0
0.7169268118398683 -0.05839152740999044 15 14 0
0.34006800702848006 -0.15809182603376887 21 14 0
1.2119086395118757 -0.051836034518599465 16 14 0
0.6474994845720419 -0.04981813044013482 14 26 0
-0.9285296870773136 -0.3853694154198862 25 14 0
0.9177388518394455 -0.1615489782307547 19 26 0
0.27379014498103693 0.23891748911607988 16 14 0
0.6656584590349638 -0.2076342801698001 17 14 0
-1.2820853095524174 0.3817669365810484 26 26 0
-0.9318776883074461 0.344236894801872 23 26 0
-0.5779764871233307 -0.27694823555367887 21 14 0
-1.1263980594904854 0.36321235748789055 16 14 0
0.6550618010972585 0.18529966968841172 13 14 0
-0.40299485494382764 0.3102548857740759 14 26 0
-0.887271292310759 -0.3817153183130612 25 14 0
-0.5154580792584703 -0.26984264676762126 24 14 0
0.9062601546906928 0.1383374355577813 19 14 0
-0.14418905502565557 0.2859851955275234 24 26 0
-0.14418893528399832 0.2859851831231209 24 26 0
-0.6176628056780374 0.3314636523043252 18 26 0
-0.2389509198876746 -0.23596532294084538 14 14 0
-0.5371995199347032 0.32366534429807015 25 14 0
-0.05586521859902684 0.2769170043548562 28 26 0
-0.7163552487007218 0.32065641004138773 20 26 0
-0.5298566919200624 0.3236054327390971 16 14 0
-0.529856437141576 0.3236054096132243 16 14 0
0.2791860372740338 0.23788588328260324 18 14 0
-0.8855903929868786 0.3380715432642281 17 14 0
0.5833834847656529 0.1944541064883842 12 26 0
-1.0431872039316323 0.3545808089130225 16 14 0
0.45330965023576925 0.21541598280598304 10 26 0
1.1524163753152876 -0.09882842414791526 20 26 0
-0.8186094391585224 0.33092294513092396 14 14 0
-0.5788383124192308 -0.27703657410413046 23 14 0
0.6737807104193998 0.18267545198942858 15 14 0
0.2494761576058186 0.18546959823928602 12 14 0
-0.03606561308576739 0.2743995865996465 17 14 0
0.5621504278816163 0.10938449583518665 16 14 0
-0.7465943090983146 0.32402696178055845 20 14 0
0.9183744139254405 0.12254966691957683 27 26 0
1.1161788585833203 -0.11077386731293663 16 14 0
0.6784847593693466 0.10870648986336605 23 14 0
-1.1663077237803394 0.37536718062389446 16 14 0
1.2485628432915516 0.0276978476445023 18 14 0
1.2718167461261376 -0.003017786192521732 17 14 0
-0.594852701245928 0.3068125283586738 27 26 0
1.238007998724053 0.03543215664817652 16 14 0
1.135970708321674 -0.09335888312194747 23 26 0
-0.35555030837235185 -0.3322157756039555 14 14 0
0.9305573337524342 -0.15895823067893838 15 14 0
-0.16854193283983268 -0.31309033453640667 15 14 0
0.3124075370143416 0.2071723051735883 16 14 0
0.8423306035205004 -0.17687281611242037 18 14 0
-0.4047116494958463 0.3120162848636596 14 14 0
0.7984391155654472 0.14652762897109847 15 14 0
-0.9040175268629216 0.3555267222812845 13 26 0
0.4085374253852741 -0.14465448086622396 23 14 0
0.76702624743733 0.1641923937958316 19 26 0
0.5968482677185755 -0.21873800926493137 17 14 0
0.8019498335858445 0.017591831273926384 25 26 0
-0.7796406226015387 0.3276811461604844 20 14 0
-0.35520494694686505 0.30729428944319676 15 26 0
0.4038297906937101 -0.12826984746944178 16 14 0
-0.10897657035517205 -0.30650071796335304 16 14 0
-0.9254271241287353 -0.3850627380267234 23 26 0
-0.8191395315236324 0.33201427362822944 14 26 0
-1.283882938653759 0.3817444003656128 26 14 0
0.45403779446520887 0.19855708226554594 21 14 0
-1.244062178899525 0.3803591498405377 16 14 0
1.227649873769077 0.0005690117564266071 16 14 0
0.7179891223572226 0.17501374890512209 11 14 0
0.7179815906025376 0.1750150141405106 11 14 0
-1.0029958175516835 0.36238896266754017 21 26 0
0.633300736755894 0.08224321858332688 19 14 0
-0.9050870484270002 -0.3832707944046249 14 26 0
0.9165350200279855 0.12294896848386219 27 26 0
1.027851391713714 0.0962354375117868 17 14 0
-0.6819419971129559 -0.3633963161060395 26 26 0
-0.03431393751760116 -0.20754064836140992 20 26 0
0.6331084317000678 0.18913259631008592 17 26 0
0.6655387198694841 -0.20791917802287088 17 14 0
1.1337856556477919 0.08157551742784569 15 14 0
0.9183742329685006 0.12254970627213449 27 26 0
-0.8549435336521795 0.33479676475631615 15 14 0
0.6500803007121915 0.11885728900176452 24 14 0
0.3927547386418804 -0.24558023829047076 13 26 0
0.9780193361821696 0.11633417171883097 19 26 0
0.6527683358048422 -0.2097108678243374 15 14 0
0.4031517230087425 0.15389591437656827 28 26 0
1.0366011652801785 -0.1340027858635648 18 14 0
0.5446757639157396 0.18674452245164952 20 14 0
0.7472469388176419 0.1704222598351802 14 14 0
0.11352407693350283 -0.28292385078023774 18 14 0
-0.8615572892928072 0.336634295406914 23 14 0
0.039289868784057574 0.22182181876997262 15 26 0
-0.9031093647074042 0.3535991035983806 13 26 0
-1.1462999671636618 0.37397631931429803 14 14 0
0.3986110509138952 -0.14666830477123283 17 14 0
0.39861128637339177 -0.14666825721255605 17 14 0
0.30367695230566333 0.20994380833149828 26 14 0
0.4504892375319315 -0.11717211315272141 17 26 0
-0.8999596948303817 0.3407903869261351 22 14 0
1.2568863161606927 -0.04323000597022705 23 26 0
1.2568862813718906 -0.043230040771876484 23 26 0
-1.2829683642629912 0.38157193821531976 24 33 0
0.9295206642874483 0.13534687017110902 29 90 0
0.4071123238501509 0.1529687100861418 28 45 0
0.9248901562421229 0.13435570730938215 26 90 0
0.9252310523975525 0.13652487021434065 29 90 0
-0.46335412729158226 -0.3432599355467083 24 14 0
-0.6811359162602699 -0.3633225421272292 28 90 0
-0.6811355851204157 -0.36332251185905784 28 45 0
-0.30119040897292043 0.27024041512571007 24 90 0
0.0052265375638209655 -0.29380007135279324 23 45 0
0.706446358097315 0.002478711128617747 26 45 0
0.5144613810077998 0.20663511330069034 12 90 0
0.30575303989023467 0.21113805391505883 26 90 0
-0.9074114671821709 -0.38360169701395086 24 90 0
0.9320879422382773 0.13133228488540025 28 90 0
0.7058737625406816 0.0007290202258742087 29 90 0
-0.9227617392770328 -0.3848268312197513 25 45 0
-1.2806169663062976 0.3808616993592757 27 90 0
0.9224287327151458 0.13346631562397918 29 90 0
0.9224287211622879 0.13346631816109644 29 90 0
-0.86235428116425 0.3367207392003909 22 33 0
-0.9809804717694673 0.34813052776734593 28 90 0
0.9264299731052958 0.1207980202137436 29 90 0
-0.8720937258616743 -0.38038694047540833 17 33 0
0.3395184074240306 0.16802039160442248 12 90 0
-0.6478115209974232 -0.36085916280717356 28 90 0
-0.9893677184895939 0.3504035449183362 29 90 0
-0.09735025113590774 0.24301145666965374 26 45 0
0.9233689246131284 0.13648962676565887 28 90 0
0.8075679967095669 -0.1790446062808755 27 90 0
0.9293310826271468 0.1319419342543595 27 45 0
0.3217119156010979 -0.25514373651997624 16 33 0
-1.2838869767017522 0.38175934902353187 25 33 0
0.9231019155872782 0.13690650000699006 28 90 0
0.9252201460834357 0.13653412798661244 29 45 0
0.9252203568255835 0.1365340832167381 29 45 0
-0.5670617942467724 -0.27570919871289723 23 14 0
-0.17943476252452717 0.28986178749397773 16 14 0
-0.6550695423904895 -0.36151152609633186 21 90 0
0.9294439335811387 0.13533675249209148 29 90 0
1.2703703024763862 -0.024334856568750795 26 90 0
0.18129993830724025 -0.2731519582198282 20 33 0
0.1813030336084235 -0.2731515778782849 20 33 0
-0.5416623862228285 0.3240215254194905 25 33 0
-0.5416623633198974 0.3240215232472159 25 33 0
0.9301757230330525 0.13546633413050813 29 90 0
0.9301755039231245 0.13546638101828506 29 90 0
-1.282139352976671 0.3808545702971515 25 90 0
0.3906888202815012 0.18789962568790822 22 90 0
0.923268178831632 0.13470784947459652 29 90 0
0.43091112775361984 0.20788277515177786 22 45 0
-0.0527882790621236 0.2761960244776677 27 33 0
-1.281838271978625 0.38085376013656075 25 14 0
0.32040713608516075 -0.16176293858015336 23 33 0
-1.1116688385283433 0.3616819056828622 17 33 0
0.8018120145566158 0.14590285953556623 17 33 0
-0.8649393518574208 0.33700062329683494 23 90 0
0.008439571147084449 -0.2934307696128654 27 14 0
1.244903505052676 -0.05343092562301076 15 45 0
-0.08066864061094783 0.2795193300485609 27 90 0
1.2052036937785877 0.04124463666456124 30 90 0
1.2052037327294405 0.04124461709622148 30 90 0
0.6004141195550008 0.19417239997285085 14 45 0
0.9192555769094174 0.12235763083768672 27 90 0
-0.9893427044025856 0.3504333408251141 29 90 0
1.2697731200254712 -0.02490699452331544 26 90 0
1.2697730957160627 -0.024907052181143755 26 90 0
0.7947074404839678 -0.18578293436000656 29 90 0
0.8103688321151583 -0.17851259386726692 27 90 0
-0.5734373784570277 -0.27643824907055325 23 33 0
1.2214215951861171 0.03314439371485768 21 45 0
-0.7379468638697172 -0.36847496986540257 20 14 0
-0.5456882940204746 -0.2732854048883158 23 14 0
0.7022265987061157 -0.004725569528189551 28 45 0
1.0244116479196754 0.11063178421855956 24 90 0
0.9852332215033904 0.11468638399051713 22 14 0
1.12501272739571 -0.0976611215317187 22 33 0
0.7981748378387273 -0.18084988711157338 26 90 0
0.7981752827361229 -0.1808498022661064 26 90 0
1.0824315889215859 0.09079706968303802 27 90 0
-0.9893136240573679 0.3489783946677378 28 90 0
0.09487767277323525 0.21280022681552663 10 45 0
0.9231282044429481 0.13331251744524503 26 90 0
0.9300223222711475 0.13543329403361729 29 90 0
0.09485474187427344 0.21280460138422339 10 45 0
-0.6486964022791823 -0.36034139226315326 28 90 0
-0.980383990485153 0.3494327185853429 28 90 0
-0.9803845351937018 0.34943277735096095 28 33 0
-1.280677993932173 0.38088140023011235 24 45 0
1.2721542180749632 -0.016793137085066703 27 90 0
-0.07970814562685952 0.2794172900184268 28 45 0
0.15762758327638632 -0.27604471231852284 21 14 0
-0.3011901475623595 0.2702403877672256 24 90 0
0.8075678563073516 -0.17904465770255232 27 90 0
0.9289418542049044 0.13202839502171262 25 45 0
-0.9880558068658379 0.3502965091533038 28 90 0
-0.9880547027273704 0.35029638982971684 28 33 0
1.2704127144369644 -0.023292361120056473 27 90 0
-0.5771707444248138 -0.27685759119724407 22 33 0
-0.5771704832597124 -0.276857561885767 22 33 0
-0.5682209972982576 -0.27585122391491296 23 14 0
-1.14287535767858 0.36819956038332896 26 90 0
-0.985995012771844 0.35003829947903403 24 33 0
1.0824896164138782 0.09078755480457995 26 90 0
-0.9220250050716615 -0.3848338526820636 22 14 0
-0.648704336740469 -0.3603370291274929 28 90 0
1.0238569827009196 0.11077597329696781 25 90 0
0.9263409685488895 0.12094067233681449 26 90 0
0.9283819471703787 0.13342141890363665 26 90 0
1.0244116359952595 0.1106317952108959 24 90 0
-0.5717581757923833 -0.27623913629479707 19 14 0
0.3193313976119039 -0.16195848884915576 24 14 0
1.2699295564066706 -0.024530019385119804 27 90 0
0.9320553083676146 0.13507481997423756 29 90 0
0.9233631220151258 0.13691695173253027 29 90 0
-0.647814868049998 -0.360857248662456 28 90 0
0.9104635560508003 -0.16309802244512572 22 45 0
0.7025693716564105 -0.006386553278061064 26 33 0
0.932355994119707 0.13500850958547442 28 45 0
0.9317265255517986 0.13470124616069887 28 45 0
-0.8640379932348585 0.3369017009356137 23 45 0
0.7946298969035895 -0.18152328640633106 28 45 0
0.8090272667485566 -0.17876720399106513 26 90 0
0.8090268182447162 -0.17876729060942625 26 90 0
0.45204242315465615 0.2155874781966262 29 90 0
0.9662079917397987 0.12754475934296208 17 14 0
1.2723401755881198 -0.015513729504024123 27 90 0
1.1676480169925256 -0.07929470534395071 29 90 0
1.082797909375971 0.09110458934397532 27 90 0
-0.5601104987328727 -0.27492308826682627 24 90 0
-0.6478134477367802 -0.36085803298689456 28 90 0
0.801926235205314 0.01548425365543054 26 45 0
0.40694199144737575 0.15235939309408414 29 90 0
0.444936417405516 0.20606484226263752 27 90 0
0.9305247261841972 0.13312907015303865 29 90 0
-0.0212593668629778 -0.2967940584977559 27 90 0
-0.8109221177441567 0.3300762739658785 16 33 0
-0.9893676108965999 0.350403565799787 29 90 0
-0.30319805950719403 0.2705177338547312 23 90 0
0.37954900631629407 0.19043951059456116 21 90 0
-0.3255516170191221 0.27338868044715414 23 33 0
-0.023791828753106918 -0.29707772152731576 28 90 0
-0.9902588437898232 0.3490663883547554 29 90 0
-0.9893087865974303 0.34898510195827837 28 90 0
0.44365923168529653 0.19981779701793917 28 90 0
0.43118650689065 0.2078384444802632 23 45 0
0.9289144511909955 0.13348171718250032 26 90 0
0.9360024703686376 0.13192536766720403 20 33 0
1.2724869886372354 -0.01707783623950791 27 90 0
-0.021111180441615474 -0.29678336804105615 27 90 0
-0.023639920025661603 -0.2970678226601907 28 90 0
-0.0236393973258578 -0.2970677638917513 28 90 0
-0.9906942483807116 0.36235031233754467 29 33 0
0.7020715716421314 -0.005022485844046236 29 90 0
1.1221130570497595 -0.09876437811340333 23 33 0
0.7035752330251497 -0.004529083025908501 29 90 0
-0.9893199158649865 0.34896962257507985 28 90 0
-0.6819400952642344 -0.36339083866161875 25 90 0
-0.6692107227842332 -0.362785935096056 26 90 0
0.92891140299817 0.1334811995549014 26 90 0
-0.3255516112751643 0.27338868167706065 23 45 0
-0.8471007873116985 0.33506354463374766 19 33 0
0.9252965180592162 0.13409312791949674 26 90 0
0.44901824700533033 0.20553441386720614 30 90 0
0.9183718830900508 0.12255282886176136 26 90 0
0.005506522008096417 -0.2939270901681859 29 90 0
-0.8708025596439611 0.33763705343340095 21 45 0
-0.35600188792348103 0.30707854627574255 23 33 0
-0.536344656705043 -0.27223667725738565 23 45 0
-1.2087376335359388 0.3719035932775578 22 90 0
-0.9285300669747305 -0.3853682625531586 24 14 0
-0.08114235892542858 0.27961648676127 28 33 0
0.3387862213222434 -0.15833114169938817 23 14 0
0.005339458970696838 -0.29378358211571787 23 90 0
0.27887625470090444 -0.2608728627281286 20 33 0
0.9202921810196435 0.13393846754152414 29 90 0
-0.24503684883807206 0.29564609428697736 20 33 0
0.9241164849817947 0.12143690419864948 29 90 0
0.4530030806392759 0.20502396549696242 21 90 0
1.270412751764201 -0.02329223217950358 27 90 0
0.9218212602226918 0.13360342562478253 29 90 0
-0.928536721184152 -0.38534936173084594 24 33 0
0.7023136739504989 -0.0045560614893600535 25 90 0
1.121642401761707 -0.09894179398592783 18 14 0
1.0821057347220542 0.09141463197512849 25 90 0
1.1233314897476292 -0.09831570212480074 24 90 0
-0.6563893669687386 0.31387311693236286 12 90 0
-0.015392798105319402 -0.29613191574297276 30 90 0
-0.9452583478888268 0.34438971376209887 16 33 0
-0.8609689555525276 0.33656866764052057 21 33 0
0.0025718691302998044 -0.29409840296334777 30 90 0
0.705892410225727 0.0007717679639357744 29 90 0
0.9313909861458585 0.1347766307860179 29 90 0
0.7115599181753005 0.08859798265705009 13 14 0
-0.01531200840988801 -0.2961247798510471 30 90 0
0.9261294449365596 0.1208516396541764 26 45 0
-0.6692092550453121 -0.3627858026333711 26 90 0
1.2080014025041323 0.052493547823784605 30 90 0
0.4045690239455505 0.15353136234154735 29 90 0
-1.250864421705652 0.3765895373546782 16 14 0
-0.32886470773174153 0.2738127722188807 24 33 0
-1.2143026095280436 0.3725426372851695 21 14 0
0.9693834307935423 0.12273236879636645 12 90 0
0.9693973483977828 0.12272904903168091 12 90 0
-0.9880583460370691 0.35029453730876686 28 90 0
-0.9880573941135209 0.3502944344411456 28 33 0
-0.9152926337727612 -0.38424971052657975 23 33 0
-0.5350636009711546 -0.27209050018742376 24 90 0
0.801709537405692 0.013711613996525608 29 90 0
0.926633336329307 0.1275749978941666 25 45 0
0.9224478047326619 0.12719388508214655 27 90 0
1.0801609626646833 0.0915016562702253 27 45 0
0.9233717593570694 0.1364854701486721 28 90 0
-0.9791100587428857 0.34929644701951135 29 90 0
0.30574241089611176 0.2111278170198597 26 45 0
0.7968000966391806 -0.18110775501130885 27 90 0
-0.9310349551766315 0.34414402883635103 24 33 0
0.9301984797984925 0.1354715077500225 29 90 0
0.005202158581780108 -0.29380360984225684 23 45 0
-1.146587263158993 0.36964086733247703 24 45 0
0.9240944738948231 0.1214344451122491 29 90 0
0.4010997912289922 -0.24443123594068972 16 14 0
-0.9228553366396077 -0.3848447698402849 23 14 0
-0.9228552376949535 -0.38484476092185177 23 33 0
-0.9933390247994168 0.360470323453097 29 90 0
0.45205174725430447 0.2156211879028317 29 90 0
0.7981709202716462 -0.18084808189783166 26 90 0
0.7981703194547746 -0.180848196478582 26 90 0
0.9206515419769683 0.1338597987642176 28 90 0
0.9233714925553727 0.13648581247207098 28 90 0
0.9233714078018493 0.13648583046463866 28 45 0
0.9308490437710482 0.13160838896859253 27 90 0
0.9308490198419601 0.1316083942960096 27 45 0
-0.9791099540161117 0.34929640416473207 29 90 0
0.9266224770600909 0.12088593018299831 29 90 0
0.9227450676251979 0.1283923228390042 25 45 0
-0.4062630285928518 -0.3375125097447069 17 14 0
0.9206515427831868 0.13385980071822798 28 90 0
-0.3255625588041374 0.273397567802841 23 45 0
-0.32556265822333935 0.2733975805389211 23 45 0
1.0249620808888598 -0.12973126017436057 26 90 0
-0.6478700907079074 -0.360269156321089 25 90 0
-0.9150926989749539 -0.3842336659420212 26 33 0
0.8090371199518067 -0.17876138059027769 26 90 0
0.8090377602645903 -0.17876125692504505 26 90 0
-0.9810574532332436 0.3481687716837577 28 90 0
0.7970124137534755 -0.18122634963352002 27 90 0
-1.280616964369298 0.38086170824374316 27 90 0
-0.9151099991412196 -0.3841850869611459 26 14 0
0.7953344290660337 -0.004133561895644579 26 45 0
-0.6813329193556369 -0.3638787884213417 28 90 0
-0.988058448377913 0.3502945472620083 28 90 0
0.8016705656345278 0.013319180836600608 28 45 0
-0.549709672811647 0.32474682977225133 25 14 0
0.6949800340597897 -0.06752600113963043 15 33 0
1.2693783912260896 -0.02581253496004404 27 45 0
0.9301822899809926 0.1317526729103909 26 45 0
1.1499363271470777 0.05528338324920911 15 14 0
0.28162055272135533 -0.26051871932378484 21 14 0
1.0802614219009397 0.09185838250360462 26 33 0
-0.7208707996843894 -0.36743065934820734 13 45 0
-0.9194703580200609 -0.384632948206329 24 90 0
-0.9809040827288422 0.34809223958336183 28 90 0
-0.9865324102299197 0.34867774311325744 28 90 0
-0.07609380606170994 0.2774424952619288 24 90 0
-0.021113014319064913 -0.29678350331265735 27 90 0
-0.08199898211805241 0.27970747347678343 27 33 0
0.9114340840246774 -0.16289534214438342 23 45 0
-0.30317120485648513 0.2704975694542686 23 90 0
1.0869999594348494 0.09332064043371859 13 14 0
1.0869981818084489 0.09332118131870987 13 14 0
0.9293388579971327 0.13194418739030286 27 45 0
-0.5555879767743246 -0.27442433023965923 25 90 0
0.911527709168786 -0.1628597956278106 25 90 0
1.2721548391068351 -0.016790976100063963 27 90 0
1.2721548367908009 -0.01679099011238335 27 90 0
-1.2837065948929913 0.3810918217251395 25 33 0
-0.6813346535267758 -0.36388390195053805 28 90 0
-0.6813343766511024 -0.3638838770296319 28 90 0
-0.6558720052686553 0.312969771613995 12 90 0
0.7107442043656209 -0.19675990365593515 11 45 0
0.9237150042378134 0.13641258341739626 29 90 0
-0.4122579080699524 0.28426695836008786 14 14 0
-0.9803860695224066 0.34943410609863057 28 90 0
-0.980386931524883 0.3494341990981642 28 33 0
-0.08155138131562631 0.27941805206325626 24 45 0
0.28423616711282185 -0.1683209966815041 22 14 0
0.45300326371040656 0.21343291682890528 30 90 0
-1.282968318495623 0.3815716563198831 24 14 0
0.8019245097194642 0.015479126532719718 26 14 0
-0.6478274425243478 -0.36084976023999304 28 90 0
0.28846479852700374 -0.16756833688428951 28 33 0
0.2884648182363294 -0.16756833335908172 28 33 0
0.3629788985547563 0.2271961003150101 18 14 0
-0.056688507081905856 0.27700648507554915 28 90 0
0.923312034278923 0.1332720950972143 29 90 0
0.9233120851016497 0.13327208392014586 29 90 0
-0.647811247396093 -0.3608593250870049 28 90 0
-0.9771625150330148 0.3477015133036182 29 90 0
-0.989368556278996 0.3504024967505453 29 90 0
1.2075936391593625 0.05253841402147752 9 33 0
0.6800897927636771 0.108113209951144 23 14 0
-0.012655341705649296 -0.2973204874240134 29 33 0
0.09348462317186716 -0.283574298597257 15 33 0
-0.9864207715990897 0.3487295704668209 28 90 0
0.44045828145728455 0.20005458201201143 28 90 0
0.6668485801337557 0.06302018854232351 29 90 0
-0.5420266974610615 0.3240899127699677 24 14 0
0.9206533954824597 0.13385554162737842 28 90 0
-0.9880968859992924 0.3502651854740764 28 90 0
1.0789294666583427 0.09237101030808373 21 45 0
0.9302004507488199 0.13547204219487205 29 90 0
0.9231015229295858 0.13690716625057778 28 90 0
0.9252379486543293 0.13651917600789665 29 90 0
0.9110458319901175 -0.16297618423404986 24 90 0
-1.2838220029127607 0.38112347660472956 26 33 0
0.9109825817178149 -0.1629738201434575 25 45 0
1.2695130174104827 -0.0255096834740605 26 45 0
-1.2823815194803587 0.3817499366428294 25 90 0
0.9840642724436126 0.11494945286505782 19 90 0
0.9295199757793436 0.13534676579188756 29 90 0
0.9261402720104486 0.12085610268721787 26 90 0
0.4520519537714383 0.21562197180058837 29 90 0
0.4405047250845842 0.20019690837318976 28 90 0
-0.05668764616603722 0.277006422250343 28 90 0
0.8090379302279421 -0.17876095175065546 26 90 0
0.8090383936021021 -0.17876086225783155 26 90 0
0.9263406405866621 0.12094055317375609 26 90 0
1.1409495180453124 -0.0913130742823414 21 33 0
-0.9211760729328246 -0.38469508086136234 25 33 0
0.9301757403782858 0.13546633021350898 29 90 0
0.9301754856473662 0.13546638472389405 29 90 0
-0.9781177415381093 0.3478098589772369 28 90 0
-0.02128540505908429 -0.2967959267444702 27 90 0
-0.5769117558828492 -0.2768285223787158 24 33 0
-0.7208677644459939 -0.367430521336947 13 45 0
0.523442068163224 0.18962916710909042 18 33 0
0.33949924402595805 0.16799512512376205 12 90 0
0.5133106685125095 0.20485823858943233 12 90 0
0.32000368329286805 -0.161834365644661 25 33 0
1.2078343948331194 0.051715335946010944 30 90 0
-0.5734445180196319 -0.2764293989675358 23 33 0
0.658258504618049 -0.20909685900746078 17 14 0
0.12811454262627095 -0.18192163553219456 12 90 0
0.09346910490336165 -0.2835784890258134 15 14 0
0.7981685942166636 -0.18084719141710562 26 90 0
0.932087873878376 0.13133224601393623 28 90 0
0.9190856323717298 0.12253627311326887 27 90 0
-1.2784782981956804 0.3812021942264402 24 90 0
0.008433705923485805 -0.2934316254640136 27 90 0
0.9186852107847345 0.12262323291555922 28 90 0
-0.6819418567985379 -0.3633962024220463 25 90 0
-1.2820829342186384 0.38175805945323865 25 90 0
-0.08114307127258037 0.2796165876165941 28 45 0
-0.9228354415346443 -0.38490062534241204 23 14 0
-0.9228355376803886 -0.38490063312458644 23 14 0
-0.5420098407198304 0.3240665750117684 24 33 0
-0.3278663878913259 0.2736925415638282 24 90 0
-0.3278663707257731 0.27369253936715177 24 90 0
-0.23323199236585967 0.2944592040265982 19 33 0
-0.5333340134699643 -0.2718777995992156 21 14 0
-0.5516632166611682 -0.27396497656495444 22 33 0
-0.9791624153284397 0.34933596824438357 29 90 0
-0.5500739142970653 0.324781459533628 23 14 0
-0.8647115264457955 0.3369747929049097 24 14 0
-0.9804473730720489 0.349472430619107 28 90 0
-0.98044827031814 0.3494725274918112 28 33 0
-0.49302187421317184 -0.34569299341230103 15 14 0
-0.9809433577627016 0.34811209505097224 28 90 0
0.9208783834564367 0.12200358825985425 29 90 0
0.9320878852002881 0.1313322434494764 28 90 0
1.2052036967670077 0.04124463188298159 30 90 0
-0.666894569530836 -0.36200768636866576 26 33 0
0.30642300990323884 0.21139018988174726 24 14 0
0.9219018892482084 0.13358573608185745 27 45 0
0.9313854609242317 0.1347743480591108 29 90 0
-0.46409020660170075 -0.3433514564966586 25 33 0
0.2848478264966977 -0.16821428222532056 21 33 0
0.2848475484049218 -0.16821433178979625 21 33 0
0.9286153870762031 0.13210070781394254 29 33 0
0.9286153304486631 0.13210072037567155 29 33 0
-1.283888564033623 0.3817650617193808 25 90 0
0.9317311208821345 0.13470333521903688 28 90 0
-0.9225755318354153 -0.38487956945526386 22 33 0
1.2450392731991555 -0.052974323116116766 15 14 0
1.2721436337712189 -0.016858298982201373 25 45 0
1.2721436299091755 -0.016858322051238675 25 45 0
1.228288904868568 -0.031050588044228354 25 33 0
1.0827987272804334 0.09110683176741778 27 90 0
-0.07605542779074134 0.2774376392313334 24 45 0
0.9292220595411197 0.13196614522988495 29 90 0
0.9292220254779433 0.13196615279368304 29 90 0
0.7115596657353918 0.08859763867327898 13 14 0
0.9218239313402546 0.13359901982463765 29 90 0
0.9218239164434021 0.13359902309295285 29 90 0
0.00534040515161782 -0.293783476566315 23 45 0
-0.21150506577580525 0.29226216020410345 20 14 0
1.2079718206126486 0.052351891618556995 30 90 0
-0.9220467818497639 -0.3847720955008087 22 14 0
-0.8912522762893763 0.3386716187604272 22 33 0
-0.5726856515380655 -0.2763539277300489 24 33 0
-0.57321405052915 -0.2764133360462721 24 33 0
0.9233716790832056 0.13648559726711626 28 90 0
-0.1794218862980153 0.28985645886726286 16 14 0
0.9309233245881527 0.1315877587466293 29 90 0
0.9309233097312689 0.1315877620549265 29 90 0
-0.6040772552635507 0.3078795175002821 28 90 0
0.7970062686327453 -0.181223212065076 27 45 0
1.2703557889011041 -0.023444961061458845 24 45 0
0.9259186638990008 0.13637448149801018 28 45 0
0.923714750604612 0.13641291850823267 29 90 0
-1.2838226257483705 0.38112580083866854 26 33 0
-0.8649395102704653 0.337000963370528 23 90 0
-0.9865316426716738 0.348677997533027 28 90 0
-0.9865321812369094 0.34867771922126795 28 90 0
1.02495999204402 -0.1297384794673182 26 90 0
0.3440113494904805 0.21775857634803217 20 14 0
-0.5710933038831327 -0.2761748048588137 23 33 0
0.9360040910692065 0.1319258216845916 20 45 0
-0.562453594936289 -0.27520087327001524 25 45 0
1.2720675163556792 -0.017295013932912322 27 90 0
0.8125097875887061 -0.17809794884234484 28 90 0
-0.980899564276142 0.34808994894055756 28 90 0
0.9179849962738145 0.12276833972735868 29 90 0
0.1281161439609147 -0.18191984162689434 12 90 0
0.12814240378050776 -0.1819154399232422 12 90 0
-0.09948047243177435 0.2427072553427717 27 45 0
1.024027720912863 0.11073161113863125 23 90 0
0.9317314370717481 0.1347034870495218 28 90 0
0.12813870781386713 -0.18191756903892833 12 90 0
-0.5408140669690239 0.3239413882409212 22 33 0
0.9233599659895894 0.13692184282421255 29 90 0
0.9219018537634892 0.13358574594321676 27 90 0
0.3057951685971408 0.21116031211778294 28 33 0
1.2033340274788693 0.04217962646323233 30 90 0
0.9188158858083613 0.12246614080340736 28 90 0
0.9188158087421465 0.12246615757877241 28 90 0
0.9317311422614313 0.1347033362604674 28 90 0
0.9293832678454506 0.13559882426516895 28 90 0
-1.2838824077730469 0.38174228425839063 25 33 0
1.0787270910525328 0.09180401531282589 21 45 0
0.29088695421444716 -0.16713244362540855 21 33 0
0.2886580522917804 -0.16753378022275264 28 90 0
-0.3255626491903299 0.27339757684172133 23 45 0
-0.32556256040841486 0.273397565468329 23 45 0
0.9232401879985528 0.1366846943370292 28 90 0
-0.021197957040442344 -0.29678964085977 27 90 0
0.005302647563520906 -0.29378895499201596 23 45 0
0.9260084129528826 0.12643370909938448 27 45 0
-0.580624897453023 -0.27724497209604776 24 14 0
-0.5497098267731276 0.32474703945976374 25 33 0
0.931385155566558 0.13477421551772273 29 90 0
0.798173142142363 -0.18084892608363878 26 90 0
0.7981725078545142 -0.18084904704683868 26 90 0
0.809033621041873 -0.17876340211542263 26 90 0
0.9260068332795007 0.1264335311677704 27 90 0
0.9260071794989944 0.12643345704462694 27 90 0
0.45205143333610376 0.21562074195188322 29 90 0
0.9283819836122221 0.13342139099314115 26 90 0
1.272548749710701 -0.016755992521209608 26 14 0
1.2724357008948672 -0.01714962596461697 26 33 0
-0.6036997270373818 0.30703824647461386 28 90 0
1.2718378616341866 -0.018446752485006736 23 45 0
1.1409495453268947 -0.0913130602259563 21 33 0
-0.6558789038402225 0.31299083638051495 12 90 0
-0.6558845344083953 0.3129914719490797 12 90 0
1.0802837388291677 0.091846317041911 27 90 0
-0.0994768952187879 0.24270658129700184 27 33 0
1.1413698183802745 -0.09114565808823775 23 33 0
0.24784049229686256 0.24212101808403247 16 33 0
-0.9074458618597074 -0.38350579374382826 24 90 0
1.207971529834113 0.052350528216082624 30 90 0
-0.5644994104310357 -0.27543177589636214 21 14 0
-0.6819389838949801 -0.3633875068555597 25 90 0
-1.283711283077137 0.38110899504231993 25 33 0
1.232374784477141 -0.019665368640353908 26 33 0
1.12325435839472 -0.09833174498301268 25 33 0
-0.3446995014520652 0.27582856405050227 18 33 0
0.9742045014439742 0.11720123697188786 21 33 0
0.9742047009714853 0.11720119176514342 21 33 0
0.9261496257476175 0.12085996816523703 26 90 0
-1.2828500567976608 0.3811343818936799 24 33 0
-1.2806169673782133 0.3808616987042049 27 90 0
1.1250075075964632 -0.0976766364967596 22 90 0
0.9233718463198856 0.1364853651103313 28 45 0
0.29176800065094394 -0.1669765671541361 24 14 0
-0.48889154136037655 -0.26676740102451635 17 14 0
-0.4888913350681004 -0.26676737701265385 17 14 0
0.92950719369361 0.1319356572285551 29 90 0
-0.9933618830377137 0.3604400865818875 29 90 0
0.7968052420297657 -0.18111090861207732 27 90 0
0.8075670130447421 -0.17904505854390365 27 90 0
0.9233715547703123 0.136485794644667 28 45 0
-0.9892944300560221 0.3490052302044401 28 90 0
0.7967998782302801 -0.18110779664336102 27 90 0
0.9122053659587673 -0.16271681470257174 26 90 0
1.0249643110193947 -0.12972559014737609 26 90 0
-0.9270047727467868 0.34371140441776055 22 45 0
-0.8114593980778853 0.3311749748397175 16 14 0
-0.8640388768870783 0.3369035596886876 23 14 0
0.3801205051313113 0.19033478831273704 23 90 0
0.9122790442439301 -0.16270132022551514 25 90 0
0.9122790370615468 -0.16270132173636523 25 90 0
0.9313730628855076 0.13149162231693437 28 90 0
0.9313731166760383 0.1314916103309336 28 90 0
-0.983083634908343 0.3596801002729002 29 90 0
0.3395179288089629 0.16801987259335607 12 90 0
1.1222569147860695 -0.09871635709200262 21 14 0
0.7968115222716068 -0.18111438998961585 27 90 0
1.2703633332693085 -0.024359081281889065 26 90 0
1.1612715449488307 -0.09572062898978187 9 33 0
-1.282602679320408 0.38105367968977993 23 14 0
-0.5670534165958704 -0.2757198292345739 23 33 0
1.0231395184605363 -0.13022707413486884 29 90 0
-0.5957672256194809 0.306941842515466 28 90 0
-0.8504700535295106 0.3343342334284542 17 14 0
0.9241168229248543 0.12143690264839499 29 90 0
0.924116692166442 0.12143693134557615 29 90 0
-0.023749217259972703 -0.29707495300076303 28 90 0
0.718012536389347 0.17375487897317907 30 90 0
0.9054811475830964 0.1385016135075462 21 33 0
0.48690438058040525 0.16510557198602108 12 33 0
-0.19585356759496741 -0.3169308858943678 23 33 0
1.269822362679433 -0.025102570093796413 27 90 0
1.080178870899677 0.09150050132268377 25 45 0
-0.9803847915585991 0.3494328256496099 28 14 0
-0.9803838136545702 0.34943272014885385 28 90 0
-0.6813360810901518 -0.3638881718537746 28 90 0
-0.015097243209995297 -0.29610572215927844 30 90 0
-0.988747711522436 0.3503713337237782 30 90 0
-0.29774161526723847 0.26981054645345925 24 45 0
-0.3257087187138348 0.2734067152488049 24 14 0
0.5275680716756237 0.18907415848477083 18 14 0
0.5275678780302056 0.1890741845956979 18 14 0
-0.9781025908413656 0.34779784322197244 28 90 0
0.9302009779471464 0.13547216401849324 29 90 0
0.9302011482545322 0.13547212757493068 29 90 0
0.4529833921732684 0.2134186525479778 30 90 0
1.125012735823986 -0.09766111829612968 22 33 0
1.1681180584509205 -0.07904098287607866 30 90 0
-0.9893409494510893 0.3504354444173065 29 45 0
-0.6813368841216224 -0.36389061737060524 28 90 0
1.2290895840423575 -0.030704399360964856 26 33 0
0.42761089893650145 0.1792743166257344 28 45 0
-0.6558647740254697 0.31296961097195863 12 90 0
0.3390327775133155 0.16749442670909526 12 14 0
0.41316796872602746 0.20337943069775083 18 14 0
-0.058693024608148396 0.2769810026018957 28 45 0
0.9320537218361823 0.13507406534984584 29 90 0
-0.5785642963663279 -0.27701417476740425 24 14 0
1.0148952492869625 0.10767014138785112 19 33 0
1.0802580247465348 0.09172271588042717 25 33 0
1.207835903656508 0.05172214330757599 30 90 0
-0.9804492528635467 0.3494735707223931 28 90 0
1.1649121837421446 -0.08062148040575316 29 90 0
-0.5571174759364463 -0.2745839697766523 22 33 0
-0.5571175681229392 -0.27458398022767616 22 33 0
-1.2067523519217036 0.371778530268665 27 45 0
0.9295309645487205 0.13561550687399893 28 90 0
0.9180904057319124 0.1226115690057006 29 90 0
0.44352515264723635 0.19970519181042676 28 90 0
0.28648998005137566 -0.16792122377046145 23 33 0
-0.0829384431369754 0.2794107474035827 27 33 0
0.9240946061575674 0.12143441612882222 29 90 0
1.2702968611588337 -0.024590123074280632 26 33 0
-0.906286891678998 -0.3834288684761493 22 33 0
0.9253456925205947 0.13643027983977912 29 90 0
-0.9933391150669867 0.36047025969221086 29 90 0
0.539836480483025 0.15161078431806954 14 14 0
-0.5957666409351706 0.30694114739203315 28 90 0
1.2288354154699659 -0.02990094079915584 26 45 0
0.9123558668371381 -0.1626856516904043 23 90 0
-0.9887476775683621 0.350371316800311 30 90 0
0.9301887374874841 0.1317553148252491 26 90 0
0.9233560955424698 0.1369278210462346 29 90 0
-0.9263368853430066 -0.38519754724570265 25 14 0
-0.6811323970097636 -0.36331380274846153 28 90 0
-0.8695754698751118 0.3375022722683123 21 33 0
0.8103688712798461 -0.17851267950828453 27 90 0
-0.9150926993797864 -0.38423370084192887 26 14 0
-0.5648416006340483 -0.275458445938769 24 33 0
-0.07909711514029708 0.2791573384619079 28 90 0
0.9300212854273905 0.13543299640384196 29 90 0
-1.2035003632855386 0.37142653760352545 22 90 0
-0.9864760283851367 0.34870434834274977 28 90 0
-0.5663915589593302 -0.27563352026111865 22 33 0
-0.6487067872330622 -0.3603356012448264 28 90 0
1.2724330777213833 -0.017265549980674352 27 90 0
1.272433094334773 -0.01726545756653256 27 90 0
-0.9865017289685291 0.3486922683041432 28 90 0
1.2052037307456565 0.04124463359898082 30 90 0
-0.9880968101238699 0.35026521413001155 28 90 0
0.45298335211926827 0.21341863597533836 30 90 0
0.2819034284908406 -0.16873611270827352 24 33 0
-0.6018835179954426 0.306829694903815 28 90 0
0.9323570215807602 0.1350089705766809 28 90 0
0.9323569503467216 0.1350089858684113 28 90 0
-0.5791069949573527 -0.277066592182595 24 33 0
1.167553789322541 -0.07964037060350021 29 90 0
-0.9880954261011142 0.3502661869153653 28 90 0
-1.2034999869050615 0.37142753426687336 22 90 0
0.6809821578779703 0.1016350217991391 22 14 0
-0.5333340381438029 -0.2718778037094609 21 14 0
-0.6487023611821099 -0.36033794408147823 28 90 0
-0.6487027052253761 -0.36033797578195165 28 90 0
-0.5355159568582867 -0.27214213084812194 22 90 0
0.4275905000964935 0.17926136855542235 28 45 0
-0.5345251028516471 -0.2720279508866323 23 45 0
-0.9771829972048428 0.3477193474066318 29 90 0
-0.977182814920228 0.34771932836308217 29 90 0
0.913257714081394 -0.1625128456774434 24 90 0
0.91325768458919 -0.1625128518713729 24 45 0
0.9252970259345517 0.13646982622532353 29 45 0
1.270456036707523 -0.023528933896253486 27 90 0
-1.282136661147135 0.3808446225337152 25 90 0
0.9301987268976556 0.13547155330892033 29 90 0
-0.9210233093613365 -0.38468143162850355 24 14 0
-0.5648329150958465 -0.2754692662677467 24 14 0
-0.8683948346017727 0.33737426370613005 22 33 0
-0.7208675874805298 -0.36743071802752514 13 45 0
1.2721004039287547 -0.01710908861919165 26 45 0
0.4520424117301768 0.21558747887790605 29 90 0
-0.9810590525946119 0.3481695113548815 28 90 0
1.1668729995123273 -0.07965452488638763 25 45 0
-1.2231208785332823 0.373438200722725 14 45 0
-1.2833489746681972 0.3816476435981711 26 90 0
-0.6689933914698954 0.33590991546200305 12 90 0
-0.9234588015448202 -0.3849509275997889 23 14 0
1.2720675014150165 -0.017295061782057426 27 90 0
-0.055945152010240244 0.27668665384093805 27 45 0
0.3026878702143093 0.21064491199759877 26 33 0
-0.979158978689514 0.34933336036691187 29 90 0
0.47017379291463424 0.1965568045509197 18 33 0
-0.886813332282749 0.3382073529106535 21 45 0
0.9295206340557043 0.1353468743172057 29 90 0
0.23428731592421773 0.24342255918221517 18 14 0
0.40440165741399314 0.15295453155316274 29 90 0
0.45196628885895807 0.21527067922307766 29 90 0
-0.062076573279706775 0.27594132080081757 24 45 0
-0.9804517661363771 0.34947517242947934 28 90 0
-0.9804526963231927 0.34947527286455954 28 33 0
-1.2828461320551208 0.38102828208749634 26 33 0
-0.7526035231682362 0.32469347679622856 20 14 0
0.632867049736607 0.17401443100392713 17 14 0
-0.9452439864577246 0.3443676994076866 16 14 0
0.5145755203067933 0.206811960619064 12 90 0
0.9205155108687834 0.12221770362349779 29 90 0
-0.002580009880317919 -0.2961978233620163 30 90 0
-0.002580123696514983 -0.2961978360694775 30 90 0
1.1233314931214897 -0.09831570085062631 24 90 0
1.2724331461107958 -0.017265316745137496 27 45 0
-0.980943945909189 0.3481123414258883 28 90 0
0.00843903737917859 -0.293430806438293 27 90 0
-0.05672259946502301 0.27700896107466316 28 33 0
0.8103883763330965 -0.1784999793532304 27 90 0
-0.021238806543716817 -0.296792574907005 27 90 0
0.7950335880307878 -0.004609120023706865 23 14 0
1.024962736403822 -0.12972993165188756 26 90 0
0.9252205588833046 0.1365339114782485 29 90 0
0.9252203509577792 0.1365339402373612 29 90 0
0.9252206038311015 0.13653388651711687 29 90 0
-0.9904782857354008 0.36240094418211893 29 90 0
-0.7956429602479358 0.3294411057713133 20 33 0
-0.9887478705568165 0.35037130809574657 30 90 0
-0.9887477783114561 0.35037129812591633 30 90 0
-1.2837072335274438 0.38109404856187895 25 33 0
1.0800367918371139 0.09151848027700094 27 90 0
0.9263729628664998 0.12635511292723936 30 90 0
-0.9153092117549348 -0.3842032392022715 23 33 0
-1.2825699367321783 0.3817260391026935 24 90 0
0.9248882091901628 0.13435710681795116 26 90 0
0.2474501498148155 0.24181244389949152 16 33 0
-0.6486967245097236 -0.3603414219488249 28 90 0
-0.08522345005847463 0.27980747161505143 26 45 0
0.9289503410343573 0.13203038984920412 25 90 0
0.9289504996062733 0.13203035465625546 25 90 0
0.40457943542765135 0.15356299558670333 29 90 0
0.35917422702518415 -0.1383815473202048 22 45 0
0.9284601713420415 0.13213913050851417 27 90 0
0.33951902987017235 0.16802025954026506 12 90 0
0.7045139061012322 0.0005092966742843947 29 45 0
-0.9241260959585451 -0.3850179436590628 25 90 0
-0.648690782081713 -0.3603448848148038 28 45 0
0.9483517694781332 0.12917727918976207 22 33 0
-0.977160356266956 0.3476994780168586 29 90 0
-0.9771601710286733 0.3476994586680993 29 90 0
0.9876060381891103 0.11413833421626038 22 33 0
1.270473056235801 -0.02408448306775849 27 90 0
-0.9804473008127601 0.34947244732026383 28 90 0
-0.29577400397109427 0.2695377859613886 23 90 0
0.7050015321453555 0.00196718687083364 27 45 0
0.9815332125415486 0.11553723811216854 20 33 0
-0.9212501491262128 -0.3847813119577958 23 90 0
0.9230500090237188 0.13699324846693292 28 90 0
-0.9887808342147086 0.35033900695988185 30 90 0
-0.9074931057675981 0.3416059756623421 21 14 0
0.4397510051804036 0.20673609269420581 21 90 0
0.7996633298024308 -0.1805658109245308 27 90 0
-0.9880556156541721 0.3502964884906576 28 90 0
-0.9880554326231173 0.3502965144092112 28 90 0
1.1676548816303352 -0.07926987906407812 29 45 0
-0.9791082538082763 0.34929509453077107 29 90 0
0.3037884327047083 0.21193656576041484 25 14 0
-0.9259719417089417 -0.3851121722513167 24 33 0
0.09484843674037542 0.21280495885791637 10 14 0
-0.6813364261863152 -0.36388919285640353 28 90 0
-0.9809256501099509 0.34810310031808694 28 90 0
-0.9904742899304023 0.36240177246862026 29 90 0
-0.9211484340486814 -0.38477290680233406 25 90 0
0.9241160400274925 0.12143680959017264 29 90 0
0.9289091328892156 0.13348090963499645 26 90 0
-1.2087686582319237 0.3719973218733197 22 90 0
1.0801609324851758 0.0915015735871288 27 90 0
-1.2838220507352314 0.38112379190847917 26 90 0
-0.5806249899797865 -0.2772449803158552 24 33 0
0.7050130966034012 0.001993627765100035 27 33 0
0.30539157944638773 0.21079016296428318 26 33 0
-0.32904372407683324 0.27383567377543705 22 14 0
0.3674970443967749 0.2082623551784671 19 14 0
1.2704115890523546 -0.02429815153896493 27 90 0
1.1224014575442558 -0.09865508342417909 23 33 0
0.4069416523630017 0.15235915592576846 29 90 0
1.1222569302689633 -0.09871635218143933 21 14 0
1.1207717292599073 -0.09926634798120451 19 90 0
0.09484838700591006 0.21280477877165244 10 14 0
-0.5682290541814962 -0.27584110470293266 23 14 0
0.000399277298113924 -0.2022583913381363 20 33 0
0.8103794412876577 -0.17850584752476326 27 45 0
0.810379261695781 -0.17850588226418737 27 90 0
0.930021303817974 0.13543299243026283 29 90 0
0.9122497689630502 -0.16270747495784432 27 90 0
0.9208382225284378 0.12202532206749311 29 90 0
-0.6684482125900315 0.3349625863613231 12 33 0
-0.9804518348236675 0.34947511169755047 28 90 0
-0.9804523623663829 0.34947516865782985 28 33 0
-1.2825699273219056 0.3817260392452236 24 90 0
1.1213627439671023 -0.09904742152299377 22 14 0
-0.5605257695520847 -0.2749701092279806 24 90 0
-0.6819386877354972 -0.3633864898459684 25 90 0
-0.05716468674576248 0.2770106853279522 27 45 0
0.8018031816598536 0.013714424157523985 28 45 0
0.9300809742588673 0.13544550577455908 29 90 0
0.9300807028712248 0.13544556385771003 29 90 0
-0.6811327373411755 -0.3633138553351356 28 90 0
-0.3012185693638858 0.2702613885319811 24 90 0
-0.9234587272007787 -0.3849509216350229 23 33 0
0.44350686624951724 0.19968987131813298 28 90 0
1.1444837915027446 -0.10153954913520949 19 45 0
-0.9235811877511668 -0.38489774923362835 25 90 0
-0.8594837494013414 0.3364091726992547 21 33 0
0.7025694832067544 -0.0063862916577525014 26 33 0
0.9122787812864006 -0.16270186920206062 25 90 0
-0.9893194967974746 0.34897030616724384 28 90 0
-0.5601094637566808 -0.2749243785674353 24 90 0
-0.07605663626154642 0.2774377884357515 24 45 0
-0.9772407273398062 0.3477698736949135 29 90 0
0.7066654133073628 0.003231345942130078 27 33 0
0.9289119569915977 0.1334813359032117 26 90 0
1.2719260607743461 -0.01802870329208353 27 90 0
-0.681337027879101 -0.3638907727392364 28 90 0
0.613285426280348 0.18986011724324514 16 14 0
0.9261336397034499 0.12085336393671671 26 90 0
-0.5497400396803509 0.3247892654943623 25 33 0
0.9301753044136492 0.13546634106721805 29 90 0
0.9301755467080164 0.13546628921814666 29 90 0
0.9233717914096436 0.1364853837981176 28 90 0
0.9233716885551118 0.136485405633442 28 90 0
-0.9241499093449478 -0.3849506460310493 25 45 0
1.0802550859395572 0.09157216169022545 23 45 0
-0.20679795781648916 0.2922317827483817 16 33 0
1.1418170174776705 -0.09095942840320947 22 14 0
-0.980451423487553 0.3494750678405611 28 90 0
0.28423313759723334 -0.16832379369027317 22 14 0
0.9183629345242861 0.12256484745309837 26 90 0
-1.2838220010256693 0.38112347482495573 26 33 0
1.0802919153841215 0.09148614610415694 27 90 0
1.0802919121201455 0.09148614645072185 27 90 0
-1.2839908596151484 0.3817484115147058 26 33 0
0.7908120022969158 -0.010292675908426292 18 14 0
-0.9841078958322518 0.361320159135281 23 90 0
-0.9830835796059655 0.3596800954271224 29 90 0
-0.9259614520398558 -0.38514140367094246 24 45 0
-0.5734373549499063 -0.2764384111063201 23 14 0
-0.10021139320479987 0.24342413974835778 24 45 0
0.30378921551316845 0.21193731160089227 25 14 0
-1.1479372551054565 0.365491056369401 17 90 0
0.9183744076019587 0.1225494034056252 26 90 0
1.116014486475576 -0.10103762507831851 20 33 0
0.7045318160440509 0.0005502085496216367 29 45 0
1.1647806230942932 -0.08098735248248769 29 90 0
-0.9803861912087537 0.34943411991012013 28 90 0
-0.6813326208853199 -0.3638787559317382 28 90 0
-0.013778364720091295 -0.2043997733767843 27 45 0
-0.6813328773200104 -0.36387867723106465 28 90 0
-0.5739164281173872 -0.27649209469409264 23 14 0
0.9233074190533366 0.13327700143886453 29 90 0
0.9233073695726085 0.1332770123199622 29 90 0
-0.9205537453117155 -0.38471366879429464 24 33 0
1.272467140060183 -0.015537204897146889 26 90 0
-0.9071209166734694 -0.3835054811642895 23 33 0
0.9305264396795779 0.13312972843040805 29 90 0
-0.6478771745133788 -0.3602648907591955 25 90 0
0.7044200813587433 0.0002496099674348749 25 90 0
0.9479233723936774 0.12927159102921842 21 33 0
1.272481223095594 -0.016991122122155814 26 90 0
-0.9865291543784308 0.34867928040569834 28 90 0
0.4440116723429495 0.1997753973683732 26 90 0
-0.6558725520781793 0.31297048884357953 12 90 0
0.9317314645869136 0.13470347893858167 28 90 0
0.9263742585613973 0.12635533307078844 30 90 0
0.4437632835241694 0.20622058470571827 30 90 0
-0.9241459312141246 -0.3849618641070445 25 33 0
0.7996530206412013 -0.18056375153931284 27 90 0
0.1281171283039422 -0.18191944212295025 12 90 0
1.0803084938334118 0.09148449561980697 28 90 0
0.9263515298674534 0.12094525212585383 26 45 0
-0.9887477412739075 0.35037126556368553 30 90 0
-0.016643951905721453 -0.29769684579190236 24 120 0
-0.6600395519442251 -0.3619666737342165 25 70 0
0.4074286926617577 0.15289626675101695 29 190 0
0.9249659102832252 0.1212430602708845 28 90 0
-0.6030315311513327 0.30697448074743366 29 190 0
-0.9865026123502033 0.34869252125790995 27 90 0
0.28834986323051964 -0.16758903141609935 26 320 0
-0.4633545772865012 -0.34325995094018963 23 320 0
0.7978667207240836 -0.18090867079349846 28 120 0
0.7978670163829985 -0.18090861442893924 28 120 0
-1.2783517667484467 0.38073582617247087 23 90 0
-1.2065431301481668 0.3779823129958085 26 190 0
-0.679042909782583 -0.3631260183571116 28 320 0
0.9241390682675433 0.13309399405900368 28 90 0
-0.6790410361322801 -0.36312262416688934 28 120 0
-0.0019260330921293776 -0.2958868608200874 28 320 0
0.9264766397437553 0.12762974948154227 27 90 0
0.4254325862832235 0.17986655406774998 28 190 0
-0.9844222387951976 0.3597818104615322 27 120 0
0.929229961958578 0.13196831739180578 28 90 0
0.9292299075466027 0.13196832947338605 28 90 0
-0.9907099994841432 0.3602470326086185 28 320 0
-0.9810557765896087 0.3481685964680674 27 190 0
-0.9067548920179175 -0.3834399881116228 23 90 0
0.4045788607777179 0.15356137822523358 28 120 0
0.40457902321619216 0.15356134030283403 28 120 0
-0.986421883819978 0.34872971687242305 27 120 0
-1.2011495226070623 0.37117386614860715 28 190 0
0.05053547968093277 -0.19460723515920417 26 70 0
-0.9067550165392722 -0.3834399991742163 23 90 0
0.7023853425762342 -0.004422385915078403 27 120 0
0.801957189999075 0.0171614440349811 28 90 0
1.2214038056286796 0.03509072680645945 24 190 0
0.9218246105774199 0.12732601368803723 27 120 0
0.9218241327583879 0.1273261153246476 27 320 0
0.9264204651800692 0.12762347967627774 27 190 0
-0.0017078988445021937 -0.2958593130292957 28 190 0
0.0022494262856622396 -0.2955921493130551 24 120 0
0.8019541267589994 0.017418789928554314 26 120 0
0.45511358318777345 0.21520032529189367 29 190 0
0.4551141774262914 0.2152002433755292 29 190 0
0.9252379855060108 0.1365191681860144 28 120 0
0.9252376974519241 0.13651922938519387 28 120 0
-0.9810560362644816 0.34816862364901086 27 190 0
-0.6790428621915737 -0.3631260110731407 28 320 0
0.40763848410087533 0.15284705267235454 28 190 0
-0.9844223399946833 0.35978181912599266 27 120 0
0.003057590438346888 -0.2953269198583437 26 90 0
0.7985116061768087 -0.1807903695589571 28 120 0
-0.001599708043687563 -0.2960867908145502 28 190 0
0.4034811464123254 0.15316920245722762 27 190 0
0.4520378043674458 0.21557081805376507 28 190 0
-0.9857443784478819 0.35987980976571426 28 70 0
-0.9857449296222921 0.3598798506082266 28 70 0
-0.06498023917935757 0.2769687110992665 25 320 0
0.40457934348292124 0.1535621628079651 28 190 0
0.8090264194678136 -0.1787673676313599 25 90 0
0.8090276654238368 -0.1787671270031667 25 190 0
0.9280398011278997 0.13223237205384394 27 120 0
0.7981839543654714 -0.18085286953438848 25 90 0
0.9234602176150785 0.12825892277442014 28 90 0
0.45199601299803444 0.2154038386177769 28 190 0
0.9284603792452725 0.13213913774796823 26 120 0
0.4545811675577159 0.2152205027043653 28 190 0
0.30573657511085484 0.21120574269369885 27 320 0
0.4473727087541251 0.20494904032894784 29 190 0
0.9247504321074536 0.1342116675491453 28 90 0
-0.013513885961351849 -0.2959270411251749 26 190 0
0.002944755436997798 -0.2953427475291442 26 320 0
-0.6735610639230266 -0.3626243894594922 20 320 0
0.4076379052012547 0.15284665127677094 28 190 0
0.4066950140185172 0.15243021132423756 29 190 0
-0.6600645780591157 -0.3619631230307868 25 90 0
-0.6033698702535669 0.3077978057207083 29 190 0
1.2214038687854876 0.035090946621350094 24 190 0
0.8093424449660427 -0.17870212956687198 28 90 0
0.8093422046202533 -0.17870217600218774 28 120 0
0.1437358212560763 -0.27772756103402657 21 320 0
-0.9865329874571085 0.3486778313475272 27 120 0
0.7043532403668223 6.735608559196717e-05 27 90 0
0.45476766051463735 0.21488468143983933 29 190 0
-0.6508297723167585 -0.360532813737318 28 320 0
0.9239136207677987 0.13313970528457833 28 70 0
0.9239137181505763 0.1331396838470686 28 70 0
0.9288467348511529 0.13204939331892224 28 90 0
-0.06596031371549427 0.238429355937502 26 70 0
-0.6498739790399746 -0.36104024746000546 28 320 0
0.9300908313457702 0.1354474695245201 28 90 0
-0.9232950706916396 -0.38488566470024893 23 320 0
-0.923295011874269 -0.38488565936454444 23 320 0
-0.9278497041059506 -0.38528631398296714 25 320 0
-1.2842877461442965 0.3813032127323183 26 320 0
0.9253454660230398 0.136430397091919 28 120 0
-0.9858553658153422 0.3614532791128511 28 320 0
-0.9858549805882607 0.3614532499124984 28 320 0
0.0009893434566452123 -0.2955578906180132 25 320 0
0.9295208371710587 0.13534683084364713 28 120 0
-0.013345513298774668 -0.29715537130074343 29 320 0
-0.9916574021672752 0.36034499724703767 28 120 0
0.9253443703334162 0.13643118766706333 28 120 0
-0.07922404477337315 0.27777661128038383 26 70 0
0.9253454463419128 0.13643040127442027 28 120 0
0.4519958288043193 0.21540394482602931 28 190 0
0.8019554214992929 0.017257593781229087 28 120 0
-0.6032649816041696 0.3070198331306204 28 190 0
0.9295202748066002 0.13534670224887826 28 120 0
0.8096815303630605 -0.1786407925581502 27 120 0
0.8096823592953859 -0.17864063234513314 27 120 0
0.7996526188713848 -0.18056393508216784 26 120 0
-0.0757895690221333 0.23989631281970306 25 70 0
0.7975125726031433 -0.180976138405218 27 120 0
0.7975118373293377 -0.1809762785212752 27 120 0
-0.9844221427794551 0.3597817788748409 27 120 0
-0.9847596872000337 0.35980684051999595 28 120 0
-0.9905180263853759 0.3602304589337684 30 120 0
-0.6091243674703763 0.329070153316023 28 190 0
0.9258930325280947 0.13639098183630968 27 120 0
-0.6563814998210348 -0.3610437058782891 20 320 0
-0.5956945043716421 0.306124632767603 29 190 0
-0.5956947626732716 0.3061246625040379 29 190 0
-0.5964544999997459 0.3069987047848662 29 190 0
0.7975058232406663 -0.18097345234945997 27 90 0
0.8093414650988647 -0.17870259112892542 28 120 0
0.8093418052093113 -0.17870252541900836 28 120 0
0.7182436807900922 0.17371563829775086 30 190 0
0.7182438675749878 0.1737156065739093 30 320 0
0.8087067087018442 -0.17882777857246904 28 120 0
0.8090331241751921 -0.18314607719752288 27 120 0
0.9301974910702756 0.1354711367791625 28 120 0
0.32220108700012073 -0.16142808574995446 22 70 0
0.8096814874766037 -0.17864080738088256 27 120 0
-0.012419027626814853 -0.29705576596482813 28 320 0
0.8100275370737139 -0.17873021417784868 26 90 0
0.40694284948628 0.15235994483912027 28 190 0
0.7968037900418565 -0.18110987239069062 26 120 0
-0.5954917198393711 0.30612555687670157 28 190 0
-0.5954922412700198 0.30612561691111806 28 190 0
0.4277077908355633 0.1793368186115806 27 90 0
-0.5325100925572102 -0.27178347544997133 23 70 0
-0.5325097560739346 -0.2717834369224915 23 320 0
0.9266290188841966 0.12630024485236913 27 120 0
0.3053980768642559 0.21125718934999327 27 70 0
0.9252205077345432 0.13653405151370493 28 120 0
0.9252199940212298 0.1365341606465038 28 120 0
-0.6508325705587807 -0.3605314193307137 28 320 0
0.8019560855302398 0.017158164928877513 28 120 0
-0.07468908221078023 0.2785349280649269 25 320 0
0.4404584091991697 0.200054522231854 27 120 0
-0.018423006795721113 -0.29663418965366567 28 320 0
0.7042914431934177 0.0005382012845863586 24 70 0
-0.5954567857964369 0.3060839729042418 28 190 0
-0.5954561773927985 0.3060839028654573 28 190 0
0.4044017269761315 0.15295538864841737 28 190 0
0.4076041158543301 0.15282175569140274 28 190 0
0.9239672123994231 0.1331602044450162 27 120 0
0.9239673117651388 0.13316018257944517 27 120 0
-0.6005020403617075 0.30748952206164315 24 70 0
0.44434193375804737 0.20534183727906333 29 190 0
0.809296804134447 -0.1788713267375107 27 120 0
0.8092962279064602 -0.17887143800204539 27 120 0
0.40317602413636106 0.15325355927344048 28 190 0
0.40317615157492964 0.15325352954273827 28 190 0
0.9253443195289979 0.13643119847483737 28 120 0
0.7996639179008721 -0.18056569857752874 26 120 0
0.7996631831156635 -0.18056583894673 26 120 0
0.40457958299960284 0.1535629294736512 28 190 0
0.7975127467814077 -0.18097613895051182 27 120 0
0.7977527509744473 -0.18108539915813895 27 120 0
0.7977535782559668 -0.1810852415411744 27 120 0
-1.2831598849366843 0.3818259939006465 24 190 0
-0.32589515385854706 0.27343262974426574 21 90 0
-0.5594876118290848 -0.2748525492563199 22 120 0
0.4405046712405152 0.20019664433147022 27 190 0
-0.5325005467516577 -0.2717950676316559 23 320 0
0.9204989269606855 0.12222840868930362 28 120 0
1.203335600030632 0.042184103578226065 29 120 0
-0.9850389207733932 0.3610006669384966 28 320 0
0.4538668589961321 0.2141041130895401 29 190 0
-0.5954485814332872 0.3060749131624679 28 190 0
0.809691571178304 -0.17863471428875993 27 120 0
1.1681182474494525 -0.07904082218761999 29 190 0
-0.6793188475742401 -0.36370888885215996 28 320 0
0.9229697153650412 0.12834529814727122 27 90 0
0.4278175875453968 0.17920886322496127 28 190 0
-0.9850381180998975 0.36100019213531065 28 320 0
1.203334018724705 0.04217957298751137 29 90 0
1.2719560367842793 -0.0178790608477014 23 120 0
1.2084324849821346 0.05212240197794045 27 190 0
-0.9857382380485993 0.3598770047137123 28 70 0
0.8093418482098105 -0.17870240921195024 28 120 0
0.8093419687975943 -0.1787023859141651 28 120 0
0.7981711936347865 -0.18084802849605705 25 120 0
-0.9858535475756849 0.3614525497391385 28 190 0
0.7941198817655917 -0.18177596737256876 28 190 0
-0.01595774324895469 -0.2976875117468108 25 70 0
0.9252199492160424 0.13653417016473507 28 90 0
0.9252205525227832 0.1365340419987883 28 90 0
1.2718207511937036 -0.01852494718456224 26 90 0
-1.283064218977564 0.3815462133472917 25 70 0
-0.9910347059886176 0.3602685883631761 29 190 0
-0.6032647578070293 0.3070193468074043 28 190 0
-0.6486978313116538 -0.36034053398873056 27 120 0
-0.648698267707201 -0.36034057420118193 27 120 0
0.7180126812193103 0.17375485189509335 29 190 0
0.4045692445754052 0.15353220050442493 28 190 0
0.9196453295161305 0.1222856141249131 27 120 0
-0.5958965083864345 0.3061541332129574 26 190 0
0.8090232908312002 -0.17876917155669145 25 120 0
-0.6600739711362572 -0.3619600545111487 25 190 0
0.001653497458519431 -0.295723202525617 25 90 0
-0.018418945770371196 -0.2966338660889229 28 320 0
0.9244939894167222 0.13301188263153613 28 90 0
0.9244938027407766 0.13301192376435292 28 90 0
-0.9858537389851313 0.3614525734286785 28 320 0
-0.9858539520854416 0.36145258958096455 28 320 0
0.4210016630665033 0.1747696819540132 28 190 0
-0.9067549041686527 -0.3834399891736254 23 90 0
-0.9067550017007048 -0.38343999779231497 23 90 0
-0.01263118815330237 -0.2970762401790429 28 320 0
1.1247419254104762 -0.09776778734666006 20 70 0
0.44334857117782794 0.19984406353493228 28 190 0
-0.9225758403425548 -0.3848785545789108 21 70 0
0.4446157909245888 0.2061107633795218 29 190 0
0.4446155484541423 0.20611079480976344 29 190 0
-1.2123232463716611 0.37830539219401843 29 190 0
-0.9893681262776813 0.3504024291950375 28 320 0
-0.9893687308696845 0.3504024944866926 28 120 0
0.7981689240136572 -0.18084712864834077 25 90 0
0.40763670118257617 0.15284572750856082 28 190 0
0.4076368653908521 0.1528456889800244 28 190 0
-0.9907097961483411 0.3602469915157202 28 320 0
0.7040077691957674 -0.00022230780053714776 23 70 0
-0.5968656606616985 0.3062841886162348 27 190 0
0.8075370821174107 -0.17905951367891643 26 120 0
-0.6033702009410801 0.30779851977007383 29 190 0
-0.5957463098122336 0.306916701052327 27 190 0
-0.6102362946513106 0.3304871300987569 28 190 0
0.8090265087445946 -0.17876734383711249 25 120 0
-0.5954927000984394 0.306126111402452 28 190 0
0.8087147323725544 -0.1788233601341455 28 120 0
0.7981838054361565 -0.1808528099638986 25 90 0
0.45149203416676675 0.21547317502740906 29 190 0
0.4514917252180119 0.21547321752527815 29 190 0
-0.6811318074647882 -0.3633112082962058 27 120 0
0.7944890632398954 -0.1856489653927689 28 120 0
0.7968055463141807 -0.1811108464758329 26 90 0
-0.6600600247483163 -0.36196356793677864 25 90 0
-0.985822055982509 0.35991441111130507 28 320 0
0.8093420658879944 -0.17870225290209976 28 90 0
0.8093423299056474 -0.17870220189335048 28 90 0
0.28586395449888385 -0.16803283856279216 22 70 0
-0.9856322551521783 0.36195858289310295 26 120 0
0.8075541588045039 -0.17905145530028754 26 120 0
-0.06304404229915907 0.2772938431946112 25 70 0
0.4519958165465723 0.2154038632712585 28 190 0
0.4408011297874464 0.20015025607908485 28 190 0
-0.013336902551779784 -0.2971545614622306 29 70 0
-0.6040774936578802 0.307880221282779 27 190 0
0.796282143233964 -0.18136530799616168 27 320 0
-0.603618194422716 0.3078499556262045 28 190 0
-0.603617821284034 0.30784991251939336 28 190 0
0.7996520108697138 -0.18056383122109254 26 120 0
0.9252205371631191 0.13653408879667447 28 120 0
0.9252198281618904 0.13653423941621137 28 120 0
-0.5943428439493349 0.3067768136767198 28 190 0
0.918684804548051 0.12262370049093156 27 90 0
0.9186849266951319 0.12262367392851915 27 90 0
0.8093349110789224 -0.17870645650608477 28 120 0
0.8093351861199496 -0.17870640336895485 28 120 0
0.2888030917666008 -0.16750781975739396 26 70 0
0.28880324926948847 -0.16750779157709872 26 70 0
-0.6508232706780621 -0.3605363147923795 28 320 0
-0.9791595102218554 0.3493333933455122 28 120 0
0.007081039108834558 -0.2937475875680972 27 120 0
0.9284545508957388 0.1321384051481702 26 120 0
0.9284604510222556 0.13213911768222936 26 90 0
0.4069775756181978 0.15238302221342195 28 190 0
-0.5339325684875781 -0.2719581601103145 23 70 0
-0.5339328422682998 -0.2719581913775917 23 70 0
0.7968054825862727 -0.1811108310570358 26 120 0
0.7984950891721327 -0.1807848096230044 28 120 0
0.001007934977427708 -0.2942770117301434 26 90 0
-0.5954562719556324 0.30608391373552657 28 190 0
-0.5954566911733629 0.3060839619954292 28 190 0
0.7046455095889029 0.0008841706290122417 25 90 0
-0.07455486942102477 0.27867451818157346 24 90 0
0.8075526675634086 -0.17905177088340615 26 120 0
1.122526490551879 -0.0986077611073276 21 320 0
-0.9864236729775993 0.3487292729738638 27 190 0
0.9231280290155325 0.13331253131654497 25 120 0
-0.013517254311586584 -0.2959273535148198 26 190 0
-0.9864244508319879 0.34872935399317656 27 190 0
0.4076384617844318 0.15284705705853988 28 190 0
0.440770601441775 0.2000171424517065 28 190 0
-0.5422093242981607 0.3240790323021783 24 70 0
0.4281146605494065 0.17913934750779478 28 190 0
-0.6032450656374564 0.3069723930298261 28 190 0
-0.018300749017079752 -0.2966244019251773 28 120 0
-0.6026346515479892 0.30694740295358275 29 190 0
0.3312258601377596 -0.15974971082080236 22 320 0
0.7035753709881865 -0.004528804258746591 28 120 0
0.7035750877446326 -0.004529352170517099 28 320 0
0.7035559441193111 -0.004573076885399606 28 320 0
0.45112223936910584 0.21436005241107126 29 190 0
0.3053559428230261 0.21124098645949543 26 320 0
-0.001700131829299592 -0.2960995349293404 28 320 0
-0.001699178005352844 -0.2960994283990656 28 320 0
0.4044015124393324 0.152954227926771 28 190 0
0.8103880176618546 -0.1785001797575171 26 90 0
-0.9916558986521229 0.3603461307726489 28 120 0
-0.5956945660006829 0.3061246404806428 29 190 0
0.8093316066578431 -0.17870841065645593 28 120 0
0.925221886089256 0.13653257533316207 28 120 0
-0.619606919171655 0.3313119003573382 28 190 0
0.9293542940145264 0.13338482874364388 28 190 0
-0.06552623146094821 0.23838814871625802 26 70 0
-0.6005031214252085 0.3074885129497865 24 320 0
0.4546361090640877 0.21526482249598142 28 190 0
-0.5958775698109362 0.3061324162845356 26 190 0
-0.9857695097591758 0.3620353431430526 26 190 0
-0.9791622463375812 0.3493359411323587 28 90 0
0.7058740013336646 0.0007296461243979882 28 120 0
-0.5936441223684782 0.30589475740500127 28 190 0
0.8089258443602548 -0.17894299469380195 28 120 0
0.9256779595930444 0.12095127755760565 27 120 0
0.9256777614267954 0.12095132120047007 27 120 0
0.8019557299421609 0.01732357956381019 27 90 0
-0.6028434945778999 0.3069709454893179 26 190 0
-0.9907100999390432 0.36024701399782383 28 120 0
0.9293707132822311 0.1355974388367639 27 120 0
-0.9810563471437024 0.3481686869836537 27 190 0
0.2888032032547423 -0.16750771161004233 26 70 0
0.2888033692128983 -0.16750768191709822 26 70 0
0.7977535956574321 -0.18108523823565956 27 90 0
0.7977527336105291 -0.18108540247626323 27 90 0
0.4547707114962379 0.21488720910382775 29 190 0
-0.984473593894711 0.35981304418170745 27 120 0
0.9259186241762052 0.1363743983613393 27 120 0
0.8096918059668611 -0.17863488857222629 27 120 0
-0.6026345497631084 0.3069474317848693 29 190 0
0.9252309607654164 0.1365248842614259 28 120 0
0.8082753986302739 -0.17891237410341196 27 120 0
1.2305827667974087 -0.027127313370909602 25 70 0
-0.0016937295341694072 -0.2960987157271516 28 320 0
0.7180126488679324 0.17375486563565204 29 190 0
0.007178263033452329 -0.2937329123693245 27 90 0
0.794339976229534 -0.1855520444741049 28 120 0
0.4473722819742009 0.20494904132945063 29 190 0
0.4473725403434948 0.20494900779551134 29 190 0
-0.013868287190349932 -0.29721360590872387 27 320 0
0.928920498936616 0.13206586509918825 28 70 0
0.9289203895376493 0.13206588936744262 28 90 0
-0.6487063782060809 -0.36033559776773744 27 120 0
0.8075666607555911 -0.17904502102642783 26 90 0
0.9284501489479795 0.13213748463426214 26 120 0
-0.6018785718336568 0.30681407561568846 27 190 0
0.7996525038572646 -0.1805636919848354 26 120 0
-0.6005021271054553 0.3074889559331082 24 70 0
0.43996176284844135 0.20011832037335778 28 190 0
-0.9858550840226746 0.361453265204476 28 320 0
-0.9858552963596414 0.3614532812997073 28 320 0
0.7985025813083148 -0.18078737220507735 28 120 0
0.7981733117603526 -0.18084886292649002 25 120 0
0.7981722310696382 -0.18084906902193928 25 90 0
0.4214445496135491 0.17466924383492655 27 190 0
0.45463707095680933 0.21526579669962953 28 190 0
0.9232682230191246 0.13470782819617072 28 120 0
0.7981721655937838 -0.18084907787581414 25 120 0
0.8096915206823706 -0.17863472363704938 27 120 0
0.8096923472454463 -0.17863456387757273 27 120 0
0.7981721505483823 -0.18084911518637695 25 120 0
0.7981734995089165 -0.1808488579300175 25 90 0
-0.9893681852595092 0.3504024345699895 28 320 0
-0.6013822673244619 0.30678503042495375 28 190 0
-0.906754908190233 -0.3834399898313167 23 90 0
-0.9067549974692731 -0.38343999772070736 23 90 0
0.40817988251641557 0.1520813693358903 28 190 0
0.40817977964627516 0.15208139353384334 28 190 0
-0.650832543646091 -0.3605314641012002 28 320 0
-0.01664653045348353 -0.2976970627594176 24 120 0
0.4276809013493892 0.17931934703352967 27 190 0
0.9300228406551423 0.1354332256595079 28 120 0
-0.9858220141450587 0.3599143749822255 28 320 0
-0.012409147092104111 -0.2970548041188366 28 70 0
-0.9917762000712103 0.36190119664227066 28 320 0
-0.9917759369076855 0.3619011767742189 28 320 0
-1.282339471883302 0.3809786863302925 25 320 0
0.8107475410056274 -0.17859096683659675 27 320 0
-0.9873244279873559 0.36209018936416676 28 190 0
0.42397983734474487 0.17411002902701017 27 190 0
1.270553354205849 -0.018528516432727737 25 70 0
-0.07390648458262458 0.2779228906066882 26 120 0
0.3289209262109618 -0.16018291975626064 22 70 0
-0.6091376695000782 0.32908716246670794 28 190 0
0.44461540453940973 0.20611081244322813 29 190 0
-0.6185069285628454 0.32991096078641247 29 190 0
0.4239799031038621 0.17410999684828266 27 190 0
0.9243050440176496 0.13305748939606918 26 120 0
0.928039764718734 0.13223238004808852 27 120 0
-0.596077922393977 0.30614709730942297 29 190 0
-0.9278506887546967 -0.38528389106493016 25 70 0
0.9252205668782871 0.13653403894945082 28 90 0
0.9252199348533363 0.13653417321626857 28 90 0
-0.6028428550704459 0.3069708951244214 26 190 0
-0.6028434155712529 0.3069709594973822 26 190 0
-0.6793180636353837 -0.36370733415400497 28 120 0
0.8090369853220029 -0.17876140636374507 25 90 0
0.8090378960829532 -0.17876123046617137 25 120 0
0.9218247535487996 0.12732599659336832 27 120 0
0.7035746725629048 -0.004530292881891731 28 320 0
0.7035750005787617 -0.0045296583954053055 28 120 0
0.45386681762109965 0.21410411858747153 29 190 0
0.9295204871970361 0.13534673921715987 28 120 0
0.40440177544189687 0.1529553773179827 28 190 0
0.9258926519506063 0.13639120618405695 27 120 0
0.7989319976753765 -0.1807041496851904 27 120 0
0.9240168791758272 0.13311896184027058 27 320 0
0.9240167422995632 0.1331189919757561 27 320 0
0.0008470199389874156 -0.29429851062173557 26 90 0
0.4550802883370457 0.21516906149498663 29 190 0
0.45149199558428943 0.21547317791807413 29 190 0
0.45149176208250186 0.21547321003773198 29 190 0
0.8087068334285046 -0.17882775445540947 28 120 0
-0.603696363074769 0.3070311906973367 27 190 0
0.7023870244864691 -0.004418551276293434 27 120 0
-0.9809268226348192 0.34810401883156433 27 120 0
0.7033721568783234 -0.004927175291613844 29 320 0
0.8096915603532233 -0.17863467008599698 27 120 0
0.9282690783781742 0.13217763362400894 28 120 0
0.8096885750197356 -0.17863686319144614 27 90 0
0.8096877144546855 -0.17863702952071936 27 90 0
-0.5964538603747057 0.30699792317661784 29 190 0
0.40319681980892175 0.15329472285667994 28 190 0
0.9256998003604531 0.12095908487773048 27 190 0
-0.9809248795613555 0.34810301994467047 27 120 0
-0.6508215833129338 -0.36053717082670955 28 320 0
-0.9791609406148754 0.34933448148396207 28 320 0
0.04216689768529425 -0.19592020772644989 24 90 0
0.925220114494642 0.13653400574095156 28 120 0
0.9252207923807189 0.13653386173129128 28 120 0
0.7978649147122985 -0.18090769688062472 28 120 0
0.7978645444576585 -0.18090776746587436 28 120 0
0.44059320469833624 0.20004290052865936 29 190 0
-0.07418607202248662 0.2784815438333025 27 320 0
0.9180906411305393 0.12261111424123014 28 120 0
0.9180907671805459 0.12261108683559258 28 90 0
0.8087146227415917 -0.1788234126780278 28 120 0
0.793898283858204 -0.1859285816559256 27 120 0
-0.9907133679273212 0.36024536833068704 28 320 0
0.44434187948920306 0.2053420147498649 29 190 0
0.44434163296262086 0.20534204666265135 29 190 0
0.4047816005321818 0.15348260676306383 29 190 0
0.924095039753371 0.1214345164212101 28 90 0
-0.6600765539485685 -0.36196029359752424 25 320 0
0.9289149560291124 0.13348160708647056 25 90 0
0.9243050384603092 0.13305749457123914 26 120 0
-0.013345872131547311 -0.29715540716844424 29 190 0
-0.6790407784911969 -0.3631214790495642 28 320 0
0.9295308373380183 0.13561534958835242 27 120 0
0.8096847820510394 -0.1786388485879413 27 120 0
0.8096854611687127 -0.17863871733026082 27 120 0
-1.2104380395601897 0.37217889001653465 29 190 0
-0.6811339963937054 -0.3633171863469746 27 120 0
-0.001699800946729403 -0.2960995111518847 28 320 0
-0.0017012663480566253 -0.29609967481893845 28 70 0
-0.9809033032640713 0.348092157376225 27 120 0
-1.2087253013075707 0.37187114409735794 21 120 0
0.8082872495105787 -0.17890614085765072 27 120 0
-0.5359742195395223 -0.272191227212676 23 70 0
-0.5359740385858767 -0.27219120656468176 23 70 0
0.32636545474096496 -0.160658610261217 20 320 0
0.8096917853909813 -0.1786348944803484 27 120 0
-0.603247642207448 0.30697967404056664 28 190 0
0.7975078787811685 -0.18097448137714775 27 90 0
0.4446154522841902 0.20611087133997974 29 190 0
0.44461593395810495 0.20611080889278235 29 190 0
0.40457931070848374 0.15356217015949217 28 190 0
0.40457912527160916 0.1535622134508373 28 190 0
-0.5964545009468316 0.30699870433276005 29 190 0
0.799652116066206 -0.18056381109752126 26 120 0
0.7978670487893553 -0.180908608343068 28 120 0
0.7978666886402822 -0.18090867700206226 28 120 0
0.9252307912263822 0.13652492024417595 28 120 0
0.44737262722566234 0.2049490024578348 29 190 0
0.44737220725003685 0.20494905696678672 29 190 0
0.406943754203316 0.1523604936030861 28 190 0
-0.9919959758497613 0.3603711854723923 27 190 0
0.7978604480547595 -0.18090594733837775 28 120 0
0.7978605776008699 -0.18090592264146815 28 120 0
-0.9893411411827824 0.35043546582875823 28 120 0
-0.9893405079879273 0.35043539738776125 28 320 0
-0.9226000500708305 -0.3848108386149445 21 90 0
1.1995953577509995 0.028898973952166757 29 190 0
0.7970123608477083 -0.18122625338711068 26 120 0
0.8019546340805631 0.01732032207087459 27 90 0
-0.5961055728145448 0.3061782007422566 29 190 0
-0.07453744963073708 0.27886679296900946 28 320 0
0.9287409437755871 0.13207293565952638 27 320 0
-0.6692345848847054 -0.3627930514542496 25 90 0
0.798177692686385 -0.18085053171456514 25 120 0
-0.6028358198878051 0.30695200526048727 26 190 0
-0.5961055252540074 0.3061781928292244 29 190 0
0.7975056823659721 -0.1809733493393709 27 120 0
0.7975064130780202 -0.1809732100915006 27 120 0
0.9305263260120042 0.13312975043085135 28 120 0
0.4278172119995081 0.179208608397991 28 190 0
-0.9074234035923561 -0.38356833736509477 23 70 0
0.9194628305712029 0.12245428321155599 27 120 0
-0.6028436021213891 0.30697141947787493 26 190 0
-0.6028430405254278 0.3069713549790707 26 190 0
-0.9921055106840307 0.3619260479172526 29 190 0
-0.9921058599904052 0.3619260742827621 29 190 0
0.9186849737615047 0.12262347704462637 27 120 0
0.798497750782926 -0.18078573961950067 28 90 0
0.4514916859087017 0.21547338774685565 29 190 0
0.4514921912359601 0.21547331823592564 29 190 0
0.8019260762509235 0.015483974407259345 25 90 0
-0.989368596953926 0.35040254721405767 28 120 0
0.0010072971057800487 -0.2942770841501673 26 120 0
0.9287503481159043 0.13207481720061448 27 120 0
0.9287502593875097 0.13207483688621302 27 120 0
0.809296463078505 -0.17887128550245798 27 120 0
0.8092971091561489 -0.17887116075047102 27 120 0
-0.01313398665438087 -0.29713537593169403 29 320 0
0.4473722421109629 0.20494905198772392 29 190 0
0.44737259144811065 0.2049490066469937 29 190 0
0.8089266180905885 -0.17894257361547278 28 120 0
0.4515546585380979 0.21563768052137555 29 190 0
0.45155439223907534 0.21563771715579638 29 190 0
0.8103883356533145 -0.17849997061672182 26 90 0
-0.9920283183791578 0.36034425949015525 27 190 0
0.80755719503025 -0.17904958836039966 26 120 0
0.8075581624026966 -0.17904940185680743 26 120 0
0.4074286711818486 0.15289626607089543 29 190 0
0.7060302522612935 0.0016514733777146095 27 90 0
0.4473728609846716 0.2049490897305191 29 190 0
0.9256773314647784 0.12095105367945606 27 90 0
0.4443419340029101 0.20534189291714525 29 190 0
0.9246629588248255 0.13300456336321861 27 120 0
-0.603265292334595 0.30701938544314716 28 190 0
-0.603264784408423 0.3070193271165954 28 190 0
0.7033635430592963 -0.00494686674607485 29 70 0
"""
    for line in lines.splitlines():
        x, y, n, size, steps = line.split()
        yield float(x), float(y), int(n), int(size), int(steps)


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
