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
        self.U, self.V = U[o], V[o]                                           # U order
        p = np.argsort(self.V, kind="stable")
        self.UV, self.VV = self.U[p], self.V[p]                               # V order
        self.cu, self.cv = np.bincount(self.U, minlength=N), np.bincount(self.VV, minlength=N)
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
        dt = dist(l, h, 0)                                                    # |1/G_t|
        okt = (ok & use)[V]
        trt = up(v[V] + np.repeat(np.abs(self.mu) * v, self.cu))              # trivial bound |V_t| + |mu_u| v_u
        l, h, ok = inv(2 * a * self.I0 - b * self.s - r, 2 * a * self.I1 - b * self.s + r)
        vV = np.repeat(v, self.cv)
        ks = dist((-h)[UV], (-l)[UV], self.sV) * vV                          # edge u -> t: |-1/r_u - s_t| v_t
        ds = dist(l, h, 0)                                                    # |1/r_u|
        oks = (ok & use)[UV]
        trs = up(v[UV] + np.repeat(np.abs(self.s) * v, self.cv))              # trivial bound |V_u| + |s_t| v_t
        return kt, dt, okt, trt, ks, ds, oks, trs

    def sweep(self, P, tau, sig):
        """the last two bounds of U3: new bounds tau, sigma from old ones, with P = parts(v, real)"""
        kt, dt, okt, trt, ks, ds, oks, trs = P
        t = np.where(okt, up(kt + (tau * dt)[self.V]), np.inf)
        ntau = self.maxU(np.minimum(t, trt))
        t = np.where(oks, up(ks + (b * sig * ds)[self.UV]), np.inf)
        nsig = self.maxV(np.minimum(t, trs))
        return ntau, nsig

    def real_diameter(self):
        """w_k >= |x_k - x'_k| for any two real orbits on the same path"""
        w = up(self.I1 - self.I0)
        tau, sig = self.start(w)
        for _ in range(38):
            nt, ns = self.sweep(self.parts(w, real=True), tau, sig)
            tau, sig = np.minimum(tau, nt), np.minimum(sig, ns)
            ok = self.alpha > 1e-4
            w = np.minimum(w, np.where(ok, up((tau + b * sig) / (2 * a * np.where(ok, self.alpha, 1))), np.inf))
        return w

    # --- the search (no rigour needed: verify() checks what it returns) ---------------------------------------------

    def local_tau(self, A, v, tau):
        """sweep()'s new tau at the states A (sorted), from their outgoing edges only"""
        e = np.repeat(self.su[A] - (np.cumsum(self.cu[A]) - self.cu[A]), self.cu[A]) + np.arange(self.cu[A].sum())
        u, t = self.U[e], self.V[e]
        r, mt = a * v[t], self.mu[t]
        l, h, ok = inv(2 * a * self.I0[t] + mt - r, 2 * a * self.I1[t] + mt + r)
        mu, vu = self.mu[u], v[u]
        x = np.where(ok & ~self.crit[t], up(dist(b * l, b * h, mu) * vu + tau[t] * dist(l, h, 0)), np.inf)
        return np.maximum.reduceat(np.minimum(x, up(v[t] + np.abs(mu) * vu)), np.cumsum(self.cu[A]) - self.cu[A])

    def local_sig(self, A, v, sig):
        """sweep()'s new sigma at the states A (sorted), from their incoming edges only"""
        e = np.repeat(self.sv[A] - (np.cumsum(self.cv[A]) - self.cv[A]), self.cv[A]) + np.arange(self.cv[A].sum())
        u, t = self.UV[e], self.VV[e]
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
        for _ in range(95):                                                   # every sweep keeps valid bounds valid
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
        return Windows(self.base, self.word[ok], self.S[ok], self.R[ok], self.F[ok], self.L0[ok], self.L1[ok],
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

def projections(g, x, r, f):
    """For each x, enclose the coordinate at times -r,...,f by all reachable intervals."""
    L = np.full((r + 1 + f, len(x)), -M)
    H = np.full_like(L, M)
    L[r], H[r] = g.L0[x], g.L1[x]
    for u, v, seq in ((g.U, g.V, range(r + 1, r + f + 1)), (g.V, g.U, range(r - 1, -1, -1))):
        degree = np.bincount(u, minlength=g.n)
        assert (degree > 0).all()
        begin = np.cumsum(degree) - degree
        dest = v[np.argsort(u, kind="stable")]
        low, high = g.L0, g.L1
        for j in seq:
            low = np.minimum.reduceat(low[dest], begin)
            high = np.maximum.reduceat(high[dest], begin)
            L[j], H[j] = low[x], high[x]
    return np.ascontiguousarray(L.T), np.ascontiguousarray(H.T)


def tighten_paths(g, x, c, future):
    """Intersect the projection with all overlapping base boxes. Contract and discard empty rows."""
    L, H = projections(g, x, c, future)
    # First five fields are heuristics only. The last two store rigorous bounds.
    out = np.full((7, len(x)), np.nan)
    out[5], out[6] = np.inf, -np.inf
    for i in range(0, len(x), WBLOCK):
        s = x[i:i + WBLOCK]
        lo, hi = L[i:i + WBLOCK], H[i:i + WBLOCK]
        left, right, c0 = joint_boxes(g, s)
        a0, a1 = min(c0, c), min(left.shape[1] - c0, lo.shape[1] - c)
        sl, sl0 = slice(c - a0, c + a1), slice(c0 - a0, c0 + a1)
        lo[:, sl] = np.maximum(lo[:, sl], left[:, sl0])
        hi[:, sl] = np.minimum(hi[:, sl], right[:, sl0])
        t = np.flatnonzero((lo <= hi).all(1))
        tag, lo, hi = propagate(i + t, lo[t], hi[t], 2)
        for _ in range(2):
            tag, lo, hi = propagate(*eliminate(tag, lo, hi, rounds=1, sweeps=4), 1)
            tag, lo, hi = focus(tag, lo, hi, c, 3, out)
        out[5, tag], out[6, tag] = lo[:, c], hi[:, c]
    g.L0[x], g.L1[x] = out[5], out[6]
    h, ok = g.drop()
    keep = ok[x]
    log("path tests", len(x), "| removed", g.n - h.n, "| left", h.n, "states and", len(h.U), "edges")
    return h, (np.cumsum(ok) - 1)[x[keep]], out[:5, keep], keep


def split_arcs(g, x, backward, bins, lag=24, ordinary=False):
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
    cur = x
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

    # At split vertices outside x keep an additional ordinary copy.
    # An incoming edge uses the ordinary copy if it can, unless it must
    # propagate a group through a nonbranching segment.
    stay = (count[u] > 1) & (degree[u] == 1)
    num = np.where(bypass[v] & ~stay, 1, count[v])
    idx = np.repeat(np.arange(len(u)), num)
    group = np.arange(len(idx)) - (np.cumsum(num) - num)[idx]
    dst = first[v[idx]] + group + np.where(bypass[v[idx]] & ~stay[idx], count[v[idx]], 0)
    src = start[idx] + np.where(stay[idx], group, 0)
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
    par = np.repeat(np.arange(g.n), size)
    h = Windows(g.base, g.word[par], g.S[par], g.R[par], g.F[par], g.L0[par], g.L1[par], src, dst)
    y = np.flatnonzero(mark[par])
    if not ordinary:
        return h, y, par[y], count[par[y]]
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


def path_refinement(g):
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
    g, x, estimate, _ = tighten_paths(g, near_cuts(g, 0.001, 0.00005), 22, 52)
    loss, share = priority(g, x, estimate)
    take = loss*share > 8e-14
    x, estimate, share = x[take], estimate[:, take], share[take]
    for k in range(5):
        backward = k % 2 == 1
        take = branch_candidates(g, x, estimate, FMAX) & (share > 8e-14)
        if not take.any():
            break
        weight = np.zeros(g.n)
        weight[x] = share
        g, x, parent, degree = split_arcs(g, x[take], backward, 4 if backward else 6,
                                          lag=40, ordinary=True)
        g, x, estimate, keep = tighten_paths(g, x, 22, 52)
        share = (weight[parent] / degree)[keep]
    return g


def upper_bound():
    """Part U: proves h <= u and returns u as a decimal string (rounded up)"""
    W, U, V, I0, I1, base_lo, base_hi = graph()
    log("graph: words of length", W.shape[1], "| states", len(W), "| edges", len(U), "| widest enclosure %.4f" % (I1 - I0).max())
    g = refine(W, U, V, I0, I1, base_lo, base_hi)
    g = path_refinement(g)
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
    units = int(float(mp.mpf(top.b)) * 10**10) + 1
    assert (iv.mpf(units) / 10**10 > top) is True
    result = f"0.{units:010d}"
    assert Fraction(result) == Fraction(units, 10**10)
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
    # Interval arithmetic on NumPy arrays.  Every elementary operation is computed in
    # IEEE-754 binary64 with round-to-nearest; the exact result lies within half an
    # ulp of the computed one, so moving the lower end one ulp down and the upper end
    # one ulp up (np.nextafter) gives a guaranteed enclosure.  Inputs are exact floats.
    def dn(x): return np.nextafter(x, -INF)
    def up(x): return np.nextafter(x, INF)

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

    def check_cover(P, i, j, K=16):
        """True where the covering relation N_i => N_j (under H) is verified, by
        (C2) the exit edges al = lo_i and al = hi_i are mapped to opposite sides
             {al' < lo_j} and {al' > hi_j} of N_j, and
        (C1) every point of H(N_i) with lo_j <= al' <= hi_j has |be'| < B_j
             (checked on K pieces covering [lo_i, hi_i])."""
        g = lambda k, idx: P[k][idx]
        ac = (g('lo', i) + g('hi', i))*0.5
        al, be = quad_coeffs(g('cx', i), g('cy', i), g('ux', i), g('uy', i), g('sx', i), g('sy', i), ac,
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
        extra = DELTA[fbits >> 1]
        fbits = fbits & 1
        def match(t):
            px = cx + t*ux; py = cy + t*uy; ok = np.ones(W, bool)
            with np.errstate(all='ignore'):
                for k in range(len(fbits)):
                    ok &= ((gam(px, py) > extra[k]) == fbits[k]); px, py = Hf(px, py)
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
        cap, limit = 48, 2100000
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
        """Delete vertices that cannot occur on a cycle. Partial pruning suffices."""
        live = np.ones(n, bool)
        for _ in range(200):
            e = live[src] & live[dst]
            src, dst = src[e], dst[e]
            nl = (np.bincount(src, minlength=n) > 0) & (np.bincount(dst, minlength=n) > 0)
            if np.array_equal(nl, live):
                break
            live = nl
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

        def guided():
            """Try thin strips along a few specified sequences of words.

            These untrusted search hints are just positions and labels.
            Varying or omitting them makes no change to the proof tests.
            """
            start, left, suffix, px, py = map(np.array, zip(*search_hints()))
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
                radius = np.minimum(0.31*(target['hi'] - target['lo']), 0.95*dist)
                target['lo'], target['hi'] = -radius, radius
                sel, N = fit(select(N, q), target, t, 5e-6)
                i = q[sel]
                j = t[sel]
                parent = add(parent[i], j, N)
                left, suffix = left[i] - 1, suffix[i]
                px, py, u, v = px[i], py[i], u[i], v[i]
                keep = left <= 6
                roots.append(j[keep])
                ids.append(parent[keep])
                pool.append(select(N, keep))
                more = left > 0
                j, parent, N = j[more], parent[more], select(N, more)
                left, suffix = left[more], suffix[more]
                px, py, u, v = px[more], py[more], u[more], v[more]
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
    q = 10**12
    p = int(float((w*v).sum()/(v*v).sum())*(1 - 2e-11)*q)       # Rayleigh quotient of the approximate eigenvector, a little less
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
    units = int(float(mpmath.mpf(lg.a)) * 10**10)
    l_str = f'0.{units:010d}'
    assert Fraction(l_str) == Fraction(units, 10**10)
    assert Fraction(l_str) < rational_log(Fraction(p, q))[0]
    assert (mpmath.iv.mpf(units) / 10**10 < lg) is True
    say(f'construction fingerprint {digest}')
    say(f'h_top(H|K) >= {l_str}  (total {time.time()-T0:.1f} s)')
    return l_str


def search_hints():
    """Unverified starting guesses for the optional third search in L.

    Initial 31-bit word, number of shifts, their appended bits (MSB
    first, including leading zeros), approximate initial x and y.
    """
    return (
        (535024894, 26, 16203454, 1.2725385173763846, -0.016791614137919804),
        (2122223475, 12, 3710, 0.6253695647548196, 0.12701978422135393),
        (1476193021, 12, 1855, 0.5145494365186705, 0.20679525708894944),
        (1857904317, 27, 16087679, 0.0007074959134208827, -0.2943170867695993),
        (1589242111, 29, 418856571, 0.797143970893424, -0.18104508650224438),
        (1945234037, 28, 246374394, -0.061986175639148995, 0.2773335396354417),
        (719910014, 28, 150421119, 0.9259098072753983, 0.12103562505027048),
        (719910015, 28, 150421119, 0.9259096888264329, 0.12103565112610902),
        (1945233877, 19, 483319, -0.04321214319286499, 0.27531813003776),
        (1945233877, 19, 483319, -0.04321214319286344, 0.27531813003775985),
        (738061053, 12, 1863, 0.5145313784777823, 0.20648919228671794),
        (1586394227, 26, 45080063, -0.6669516702117372, -0.3620155544554998),
        (1606324083, 12, 4009, 0.3906675178443993, -0.2482542620555444),
        (1786047221, 12, 4092, 0.36313418638459016, 0.19414171216492435),
        (980806389, 12, 4092, 0.36311206578863214, 0.1941253491825275),
        (980740853, 12, 4092, 0.36311785042094036, 0.1941240082594137),
        (1778248445, 12, 1855, 0.5138068872539419, 0.20562177188733838),
        (1778248445, 12, 1855, 0.5138068872539739, 0.20562177188733372),
        (1340729159, 12, 939, 0.9713467575112258, 0.12637701448258945),
        (1340663623, 12, 939, 0.9710193336254053, 0.1264517165840157),
        (2099167006, 19, 359028, -0.5582272476871868, -0.2747231774880317),
        (2099166494, 19, 359028, -0.5582270491409823, -0.27472315502820943),
        (2095638343, 12, 1963, 0.9674263635877107, 0.11873437372183854),
        (2095703879, 12, 1963, 0.9674427721180383, 0.11873069619446794),
        (2112419191, 29, 418674554, 0.9294453962655475, 0.13191646042835847),
        (2112419191, 29, 150239098, 0.9294453383490343, 0.13191647329359413),
        (2029289246, 19, 474783, 0.43094360156792916, 0.20706617286539222),
        (603843325, 12, 1855, 0.5144592188188915, 0.2066159085985997),
        (1789520126, 28, 150421119, 0.8093071420217093, -0.1788648620219583),
        (1946020605, 12, 1855, 0.514462873318982, 0.2066348170980192),
        (1946020605, 12, 1855, 0.5144628733189904, 0.20663481709801798),
        (1476193021, 12, 1863, 0.5144107910859427, 0.20681512096339683),
        (1962273525, 12, 4087, 0.380383848150163, 0.21421559543164664),
        (1962207989, 12, 4087, 0.3803891446379754, 0.2142149450495807),
        (1587371709, 27, 16087676, -0.013770988486727571, -0.2959509156130381),
        (2147196815, 12, 1343, 0.7834027880518236, 0.16407387692712844),
        (783244989, 23, 3104757, 1.1456975710190787, -0.0893311600127692),
        (2096491253, 12, 4087, 0.3803902842523458, 0.21422375076365877),
        (2096425717, 12, 4087, 0.3803963657095985, 0.21422300398856342),
        (738061053, 12, 1855, 0.514390356222109, 0.2065093998620327),
        (2096397045, 21, 1007607, 0.4397568151582188, 0.20674440398551508),
        (2125451758, 15, 15988, 1.1199239491020827, -0.09958427671236196),
        (603843325, 12, 1855, 0.5144647951128395, 0.20661511039648167),
        (1811737341, 12, 1855, 0.5143697053622084, 0.2065125548563869),
        (529429619, 26, 45080061, -0.669242384684369, -0.36279877646069725),
        (1607789301, 12, 3758, -0.5611312691243847, 0.3264344729988919),
        (1564130682, 26, 16088703, 0.7038145482792701, -0.004059751296873668),
        (2001684393, 13, 8079, -1.1437607245858887, 0.36509686481925924),
        (1855950675, 12, 3983, -0.46636259472630215, -0.34312777446967574),
        (1342040829, 12, 1863, 0.5147431184155966, 0.20681639204969612),
        (2057955582, 28, 150421114, 0.8092959405738691, -0.178871539669338),
        (2057955583, 28, 150421114, 0.8092968584316289, -0.17887136243916915),
        (2063135868, 29, 242513839, 0.9196302546111255, 0.12241793771206821),
        (1568324986, 26, 16087679, 0.7056827373032332, 0.00021347804060815488),
        (1811737341, 12, 1863, 0.5142276811090265, 0.206532902581621),
        (1588193535, 27, 16203391, 0.81038193842847, -0.17850409028493158),
        (492694269, 12, 3743, -0.6564102800966627, 0.3138988744688498),
        (492628733, 12, 3743, -0.6564014458038059, 0.31389787009399445),
        (2124313715, 26, 45080063, -0.6630446112117052, -0.3616542899475155),
        (1786047221, 12, 4092, 0.3631339531597057, 0.1941417659125791),
        (1375529725, 12, 1855, 0.5137189246963627, 0.2055099280076723),
        (1066319198, 15, 24573, -0.8138091691713912, -0.3756081452329368),
        (2088037109, 12, 4093, 0.3579231942413067, 0.18824576029902965),
        (1048481651, 12, 3710, 0.6253695177330962, 0.12701955331807474),
        (1048547187, 12, 3710, 0.6253673810069686, 0.12702023110447017),
        (1058859239, 25, 11525631, 0.010150550528303033, -0.20077456695398482),
        (985496253, 14, 8181, 0.14909337357052582, -0.2770797909381207),
        (1049577385, 13, 7913, -0.9050867578722986, -0.38327158911630405),
        (1025370877, 12, 3580, -0.09472750104198956, -0.21630151007961632),
        (1025370877, 12, 3580, -0.09472750104188492, -0.21630151007960138),
        (488607571, 12, 3817, -0.530123586908656, -0.27152280283402835),
        (1375529725, 12, 1855, 0.5137091877312924, 0.20551133268653768),
        (1732751182, 24, 11493372, -1.2806775816771594, 0.38087950671844567),
        (1342040829, 12, 1855, 0.5146041291362046, 0.20683630272138176),
        (1409149693, 12, 1855, 0.5144643796758105, 0.20663444418342208),
        (1409149693, 12, 1855, 0.514464379675788, 0.20663444418342533),
        (981062094, 24, 11525630, 0.8003726578381384, 0.006914673861351791),
        (2111105781, 12, 3758, -0.5599001141127413, 0.32469678378904776),
        (2111105781, 12, 3758, -0.5599001141127449, 0.3246967837890481),
        (1318936253, 23, 3104756, -0.018044337264565693, -0.29643449462456894),
        (1375529725, 12, 1855, 0.5137200914707059, 0.20550975902726124),
        (1339002719, 12, 1017, -1.071553766680998, 0.3685483749037881),
        (1339002719, 12, 1017, -1.071553766665092, 0.3685483749026061),
        (1027595951, 16, 55103, 0.4313613260000985, -0.1219565297908678),
        (1027595951, 16, 55103, 0.4313613260000994, -0.12195652979086759),
        (1340667711, 28, 150421149, 0.9295106808486812, 0.13561282337289174),
        (603843325, 12, 1855, 0.5144507364018909, 0.2066171239409216),
        (603843325, 12, 1855, 0.5144507364018701, 0.20661712394092455),
        (2111105781, 12, 3758, -0.5598939255248137, 0.3246962382954781),
        (2111105781, 12, 3758, -0.559893925524817, 0.32469623829547845),
        (524193651, 12, 3774, 0.49101185920793056, -0.10633944490135828),
        (1335871417, 13, 7870, -0.35446737037930115, -0.3330849647023088),
        (2046683901, 12, 1855, 0.5138071487863144, 0.2056233760113248),
        (2046683901, 12, 1855, 0.5138071487862303, 0.20562337601133687),
        (801613815, 26, 45078335, -1.2799651881785448, 0.38176910762281707),
        (801613815, 26, 45078335, -1.2799651881785494, 0.38176910762281707),
        (732156371, 26, 45047807, 1.2694588406157357, -0.022474032491908172),
        (1319014227, 12, 3983, -0.4663716268576912, -0.3431245400121172),
        (2099220295, 21, 1392361, -0.5269626685661732, -0.2711638926560846),
        (1051712826, 22, 3104762, 1.1250137376122646, -0.09765807404409264),
        (1051712826, 22, 3104762, 1.1250137376122646, -0.09765807404409267),
        (2124242621, 27, 16087675, -0.013875333053437367, -0.2959606762561657),
        (1586394227, 26, 45080063, -0.6669521167025295, -0.3620155689231991),
        (597516207, 28, 150239183, -0.01689862248926052, -0.2976832135290486),
        (512652403, 26, 45080063, -0.6669425707840406, -0.3620137257628522),
        (1342040829, 12, 1863, 0.5147426582800995, 0.20681645637531235),
        (2096491253, 12, 4087, 0.3803906161505479, 0.2142237071961152),
        (2096425717, 12, 4087, 0.3803960295034014, 0.214223042461196),
        (738061053, 12, 1855, 0.514385949780854, 0.20651003136398802),
        (738061053, 12, 1855, 0.5143859497808497, 0.2065100313639886),
        (1970959594, 20, 1007612, 0.6891702417788417, 0.04728824723115461),
        (1047849717, 12, 4092, 0.3632274226691542, 0.1942487359940309),
        (1047849717, 12, 4092, 0.36322742267791386, 0.19424873599198864),
        (536409919, 29, 150421116, 0.92522152383645, 0.1365327498096462),
        (1805475771, 28, 166262131, -0.016389005585360092, -0.2974968993440005),
        (659468126, 28, 150305396, -0.986476084468764, 0.3487044657501663),
        (2124406447, 16, 55103, -0.3684502669910014, -0.3334995029051764),
        (2124406447, 16, 55103, -0.3684502669914497, -0.33349950290522107),
        (1909366429, 23, 3104759, -1.0560466208810466, 0.3664715038004243),
        (1408559861, 12, 4083, 0.3885293782734736, 0.22397050014871436),
        (1857677561, 27, 112186687, 0.7996760195448975, -0.18056807803321204),
        (1857677563, 27, 112186687, 0.7996752260488432, -0.18056822961639918),
        (781121002, 20, 1007605, -0.7379457098689222, -0.3684795612699193),
        (781121002, 20, 1007605, -0.7379457098689184, -0.36847956126991893),
        (1778182909, 12, 1863, 0.5136518885088394, 0.20564412757729864),
        (1744369471, 29, 150421117, 0.9252967532335935, 0.1364699335871491),
        (1595730151, 25, 11525631, 0.01020717585060225, -0.20076729370584986),
        (1334790097, 23, 7814815, -0.9070958293753997, -0.38357535777786095),
        (1334790129, 23, 7814815, -0.9070956871311726, -0.3835753459316859),
        (2123323303, 25, 11493365, -0.9241505565139067, -0.38494883769429095),
        (985262334, 28, 150421118, 0.7977535244245163, -0.18108510362903885),
        (1741655903, 12, 1017, -1.071543450377041, 0.36851204713058394),
        (1741655903, 12, 1017, -1.071543450328272, 0.3685120471269631),
        (1573883743, 12, 1003, -1.0708143561564918, 0.36589818349087466),
        (1573883743, 12, 1003, -1.0708143564558457, 0.365898183510682),
        (1962273525, 12, 4087, 0.38038374754402393, 0.21421561065436712),
        (1962207989, 12, 4087, 0.3803892496282246, 0.2142149350260821),
        (2088102645, 12, 4093, 0.35791904278811226, 0.1882467036293937),
        (2088037109, 12, 4093, 0.35792469568363455, 0.18824553339566835),
        (716826878, 28, 150421114, 0.7977468440061711, -0.1810823011317952),
        (716826879, 28, 150421114, 0.7977459060760476, -0.18108247983213943),
        (1338485496, 24, 16021455, -1.28257278651704, 0.38173661548309595),
        (1338485480, 24, 16021455, -1.2825727973221028, 0.3817366146651277),
        (1476193021, 12, 1855, 0.514541404129145, 0.2067964072264476),
        (1811737341, 12, 1855, 0.5143684756676655, 0.2065127298498208),
        (1063169886, 28, 150305396, -0.980900135034571, 0.34809029713805617),
        (1778182909, 12, 1855, 0.5137900393702878, 0.2056241896921955),
        (2103422709, 21, 1040031, -0.8626999702439314, 0.33675829845508237),
        (2125453114, 22, 3137183, 1.1225277181336126, -0.09860425758975859),
        (2140099898, 22, 3104430, -0.9220210318444629, -0.384844987060364),
        (2140099898, 22, 3104430, -0.9220210318444629, -0.384844987060364),
        (1440082676, 12, 3759, -0.5596119319344677, 0.3246877687484972),
        (738061053, 12, 1855, 0.5143961885024146, 0.20650856428338712),
        (1072232255, 28, 150421150, 0.9295312818656675, 0.13561527005474275),
        (1789520126, 28, 150421119, 0.8093071619702796, -0.17886485542647254),
        (2077354750, 28, 150421118, -0.07417908318577637, 0.27848069312995744),
        (2112419199, 29, 418856574, 0.9282686478625926, 0.13217760119201596),
        (488607571, 12, 3817, -0.5301225336657938, -0.27152315714432246),
        (2140100430, 24, 11493370, -0.9229981175097962, -0.38492543222261655),
        (2140100446, 24, 11493370, -0.9229980240864809, -0.3849254245433953),
        (738061053, 12, 1855, 0.5143905382422918, 0.20650937395638772),
        (1050500797, 23, 3104757, -0.018158670089176918, -0.2964438513094867),
        (2140042355, 26, 45080060, -0.6692408152932603, -0.3628001822984665),
        (716826878, 28, 150421117, 0.7977470880787354, -0.18108225478716622),
        (1432152829, 12, 3743, -0.6563886348544036, 0.3138737318035994),
        (1432218365, 12, 3743, -0.65639505226837, 0.31387446133281477),
        (1318012766, 24, 11493373, -0.9079570069641677, -0.3835462900237751),
        (1375529725, 12, 1855, 0.5137189896376471, 0.20550991450186554),
        (2142894325, 29, 166258926, 0.7947086778338222, -0.18578266915300543),
        (1778182909, 12, 1855, 0.5137901873080215, 0.20562416874495554),
        (1778182909, 12, 1855, 0.5137907228056077, 0.20562409105437737),
        (1048439549, 12, 1343, 0.486953790684005, 0.1651772676634268),
        (1048439549, 12, 1343, 0.486953790683984, 0.16517726766343196),
        (1732751198, 24, 11493364, -1.2806773712879564, 0.38087944411275443),
        (1732751182, 24, 11493364, -1.2806775372584462, 0.3808794935794352),
        (1342040829, 12, 1855, 0.5146031237722942, 0.20683644671983917),
        (1976690921, 27, 112156671, -0.07496019070575759, 0.2773214456607014),
        (2130306887, 12, 1967, 0.8786049913747868, 0.1309277669558649),
        (2099112701, 12, 3580, -0.09472641404160297, -0.21630179572375705),
        (2099112701, 12, 3580, -0.09472641404167818, -0.21630179572376773),
        (2074736885, 29, 166258927, 0.8088805186962352, -0.1828749993230188),
        (2124233405, 14, 8188, -0.1689574790625741, -0.3129552832211824),
        (2054548213, 12, 4092, 0.36311287054297464, 0.19412461223137925),
        (2029581801, 27, 112156668, 0.9224500034937974, 0.12719291242732536),
        (488607571, 12, 3817, -0.5301236871624788, -0.2715228143020045),
        (1856628986, 29, 246374396, 0.8086898756055244, -0.17883711840340805),
        (1066358074, 22, 3104430, -0.9220216999077135, -0.3848431866040485),
        (1066358074, 22, 3104430, -0.9220216999077135, -0.3848431866040485),
        (2112419199, 28, 150421237, 0.9280270785147458, 0.1322311496868501),
        (2123265139, 26, 45080061, -0.6669110622665383, -0.36200901385247086),
        (1052371198, 29, 514840378, 0.7978600097278129, -0.18090592619668278),
        (1606919124, 14, 16105, -1.2780828504444923, 0.38186271072433337),
        (2132774739, 12, 3817, -0.5301347549244136, -0.2715088847218563),
        (2112419199, 27, 16203694, 0.9284495681688666, 0.13213761237401572),
        (2123324664, 24, 16118763, -0.9195045457098063, -0.38453679775140587),
        (2132709347, 22, 3620511, -0.5355290302382169, -0.27212625877367647),
        (2132709283, 22, 3620511, -0.5355293124847976, -0.27212629104397246),
        (2113792765, 12, 1855, 0.5133108129814072, 0.20485824089364474),
        (2113792765, 12, 1855, 0.5133108130180525, 0.20485824088833815),
        (1336539381, 29, 166258927, 0.8082384999122679, -0.18329307378477486),
        (1207823101, 12, 1855, 0.5145748959313842, 0.20680902977817614),
        (1207823101, 12, 1855, 0.5145748959313604, 0.20680902977817955),
        (2059004158, 29, 514840383, 0.7981282175328226, -0.1810139651987978),
        (1778182909, 12, 1863, 0.5136517756449673, 0.20564414386980281),
        (1434352762, 17, 127993, 0.6444562042164866, 0.07679571428891073),
        (1434352762, 17, 127993, 0.6444562041472212, 0.07679571432417141),
        (2145974079, 29, 150421116, 0.9302015517879128, 0.1354720808042411),
        (2145974079, 29, 418856572, 0.9302007531882028, 0.1354722516941614),
        (1196926909, 23, 3134716, -0.30603112744997113, 0.27088420073942837),
        (1196926909, 23, 3134716, -0.30603112744996847, 0.27088420073942804),
        (1433725685, 12, 4090, 0.33949989676614806, 0.16799498593600884),
        (1433725685, 12, 4090, 0.33949986146497557, 0.16799499342256766),
        (1962704527, 20, 474751, 0.45846547616902666, 0.20429985768817413),
        (1962704783, 20, 474751, 0.4584655663461586, 0.20429984585785452),
        (1860760692, 28, 246374397, 0.9240374909500065, 0.12132465931919612),
        (1052371195, 27, 112187199, 0.7996515735804702, -0.1805640279254744),
        (2130354063, 12, 1343, 0.7771740931691219, 0.15023621413352364),
        (2132774727, 21, 1392361, -0.5269769982880408, -0.27114673937187933),
        (1811737341, 12, 1855, 0.5143655350761186, 0.2065131537607726),
        (2099154759, 21, 1392361, -0.5333230510197146, -0.27189155496496314),
        (2099154887, 21, 1392361, -0.5333232783373699, -0.2718915809413631),
        (788067444, 28, 246374397, 0.9204863035583499, 0.12210202806458861),
        (1473220447, 12, 1017, -1.0715343492602727, 0.3684792883065074),
        (1473220447, 12, 1017, -1.0715343492747904, 0.3684792883075842),
        (1476193021, 12, 1855, 0.5145503023949659, 0.20679513230499447),
        (2050842301, 23, 3104757, 0.25077865318896747, -0.1741878651824115),
        (1575548287, 27, 16203690, 0.9284599245862647, 0.1321392385690649),
        (1039725951, 27, 16203691, 0.9243107792156192, 0.1330532383375502),
        (1039725949, 27, 16203691, 0.9243103436374926, 0.13305333428401386),
        (2099112701, 12, 3580, -0.09472220106907178, -0.2163011965373327),
        (2099112701, 12, 3580, -0.09472220106893127, -0.2163011965373127),
        (1430249135, 16, 55103, 0.431416060609696, -0.12188145276898847),
        (1430249135, 16, 55103, 0.4314160606114296, -0.12188145276856797),
        (1025370877, 12, 3580, -0.09472747152702944, -0.21630150586576188),
        (1025370877, 12, 3580, -0.09472747152696795, -0.2163015058657531),
        (2054482677, 12, 4092, 0.3631175640937787, 0.1941236670095396),
        (1739021999, 16, 24572, 1.1819353020493435, -0.08742561907559665),
        (1342040829, 12, 1863, 0.5147428150189133, 0.20681643391942725),
        (1962797821, 12, 1855, 0.5085903130997953, 0.19758641324624232),
        (1962732285, 12, 1855, 0.5085606453768922, 0.1975904692704437),
        (2073911227, 28, 166262135, -0.0165281831461625, -0.29750882608142815),
        (1375529725, 12, 1863, 0.5135783248127139, 0.20553021894058487),
        (1375529725, 12, 1855, 0.513718615070335, 0.20550997276685382),
        (2004533111, 29, 418674554, 0.7046034845947657, 0.0007535725387395254),
        (492740474, 22, 3134783, -0.9174550096824623, 0.34268045630472016),
        (492740474, 22, 3134783, -0.9174550096824621, 0.34268045630472016),
        (1856999239, 12, 1999, 1.086183739603302, -0.11139717221459682),
        (1856933703, 12, 1999, 1.0861817911953389, -0.11139781160055208),
        (1609103167, 29, 150421119, 0.9301972464434745, 0.1354711752821262),
        (1321033405, 27, 16087679, 0.0008853831156889203, -0.29429338911463576),
        (1811737341, 12, 1855, 0.5143657719788624, 0.20651311727576288),
        (1589242107, 27, 112187198, 0.7996581405319216, -0.1805654846164467),
        (1568324986, 26, 16087679, 0.7056827761747971, 0.0002135734778854478),
        (1564130682, 26, 16087611, 0.7038160021693523, -0.004056851392038261),
        (1052597949, 27, 16087679, 0.0010560986035091779, -0.2942705655348937),
        (1331144689, 23, 7814846, -0.30317012232092533, 0.270496781189524),
        (1029611335, 21, 1523390, -0.9162048011482048, 0.3425459748334681),
        (1321033405, 27, 16087677, 0.0008836484933625111, -0.29429359976343533),
        (1794960125, 12, 1855, 0.5049457156992704, 0.19208379132851341),
        (1795025661, 12, 1855, 0.5049787731332387, 0.192079452806889),
        (262042868, 28, 246374391, -0.6478218894443653, -0.3608530897965207),
        (262042868, 28, 246374391, -0.6478218894443649, -0.3608530897965207),
        (733831102, 28, 150421411, -0.0006586466914609983, -0.2957453434714348),
        (1962207989, 12, 4087, 0.3803885491133843, 0.21421502104355597),
        (1050590558, 15, 24567, -0.4930236242961457, -0.345691095063142),
        (1811737341, 12, 1855, 0.5143589560275482, 0.20651409654481256),
        (488499965, 12, 3580, -0.09471677629468293, -0.216299323239154),
        (488499965, 12, 3580, -0.09471677629487397, -0.21629932323918116),
        (2099154929, 23, 7814783, -0.5345244283318197, -0.2720289107476505),
        (2099154897, 23, 7814783, -0.5345242986825015, -0.2720288959393231),
        (2062936821, 12, 4085, 0.3747347343227412, 0.2075527427141767),
        (2062871285, 12, 4085, 0.37473944561432454, 0.2075522628874927),
        (1334735987, 26, 45080061, -0.6692274134009019, -0.36279240731282764),
        (1341777735, 12, 1967, 0.8824951355420021, 0.1453393304628473),
        (783241169, 23, 7814783, 1.1413670645405254, -0.09115406891149988),
        (1587371709, 23, 3104757, -0.018102619835718165, -0.2964393969245973),
        (244271080, 24, 16203391, -0.9067532985312192, -0.3834444034458454),
        (244271096, 24, 16203391, -0.9067534373200797, -0.38344441574183924),
        (1946020605, 12, 1855, 0.5144625312895255, 0.20663486386717758),
        (1946020605, 12, 1855, 0.5144625312895287, 0.20663486386717714),
        (1049523315, 26, 45080063, -0.666926768584635, -0.36201063961367896),
        (2129980149, 12, 4085, 0.3745921088930786, 0.2073807679317432),
        (532511421, 14, 8181, 0.14528485323346732, -0.2791789977974733),
        (1589468829, 27, 16118755, 0.008389605915154098, -0.2934384384442115),
        (1795025661, 12, 1855, 0.5049809504198799, 0.19207916732950006),
        (1794960125, 12, 1855, 0.504943537890955, 0.19208407742223735),
        (1339913169, 15, 26863, -0.7344710044088306, 0.3415787885762986),
        (1375529725, 12, 1855, 0.5137185338862958, 0.20550998033500537),
        (2132601597, 12, 3580, -0.09491953154226775, -0.21625724582300285),
        (1439647729, 23, 7814815, -1.1469142510553128, 0.3695923239602699),
        (1439647697, 23, 7814815, -1.1469145451874925, 0.36959226972714154),
        (2076008382, 28, 150421411, -0.00047395684952183855, -0.2957213766925987),
        (2057955583, 28, 150421114, 0.8092968462379794, -0.178871371548692),
        (2057955582, 28, 150421114, 0.8092959186897712, -0.1788715506499914),
        (2101012724, 16, 30671, 0.6648508879485753, -0.04069536449005372),
        (2124242621, 27, 16087679, -0.01387312671268204, -0.2959604217090999),
        (527815144, 15, 30671, 0.31446689657015625, 0.172623514190925),
        (527823336, 15, 30671, 0.31446734446705427, 0.1726234221688391),
        (2147022655, 28, 150421151, 0.9258922671270562, 0.1363913134062943),
        (1565509624, 24, 16203391, -1.1432158110328523, 0.3684662927623523),
        (2074736893, 27, 16203391, 0.8114649925637355, -0.18239541970278736),
        (1025413073, 23, 7814783, -0.5345248714850497, -0.2720279324424932),
        (2103421905, 23, 7699060, -0.8649397018600966, 0.33700131875487394),
        (738061053, 12, 1855, 0.5143899588846009, 0.20650945678588492),
        (2099154897, 23, 7814783, -0.5345243460496371, -0.27202883550516666),
        (2099154929, 23, 7814783, -0.5345244801662139, -0.2720288508236645),
        (784162493, 23, 3104757, 0.005118061570979977, -0.2938158382451462),
        (1588498247, 12, 1999, 1.0861854484612412, -0.11138750253257),
        (2112551156, 16, 30671, 1.0765841115898638, 0.09325609035016101),
        (1562241789, 12, 3580, -0.09471940710300521, -0.2162990412915662),
        (1562241789, 12, 3580, -0.09471940710345594, -0.21629904129163033),
        (1953819381, 12, 4093, 0.3579268908695199, 0.18824792467439674),
        (2096921149, 18, 81641, 0.45523303733182385, 0.2047324766459275),
        (1962732285, 12, 1991, 0.5084170295844652, 0.19761009247295933),
        (1962797821, 12, 1991, 0.5087336376097699, 0.19756680739647706),
        (2062871285, 12, 4093, 0.37479802684802777, 0.20754616647423232),
        (501806463, 29, 418856571, 0.9282744797516519, 0.13217833210338562),
        (501806463, 29, 150421115, 0.9282746930043351, 0.13217828482551444),
        (523943758, 24, 11493367, 0.7022880422921435, -0.004144073157581181),
        (2099167203, 22, 3620473, -0.5607048218460883, -0.2750033171952276),
        (2099167139, 22, 3620473, -0.5607049123169918, -0.275003327419115),
        (2132709361, 23, 7814783, -0.5345378216167225, -0.2720128419292883),
        (2132709329, 23, 7814783, -0.5345374192412721, -0.2720127959062581),
        (2088037109, 12, 4093, 0.3579237776349492, 0.18824565573494131),
        (1206103895, 17, 90109, 1.2692272750127662, 0.003292402349671356),
        (1476193021, 12, 1855, 0.5145503097899917, 0.2067951319682588),
        (1558904125, 27, 16072591, 1.0800368204167605, 0.09151855595265884),
        (1476193021, 12, 1863, 0.514410897632715, 0.20681510569969971),
        (2126113022, 29, 514840383, 0.7978599468100634, -0.18090578266431717),
        (2126113022, 29, 246404927, 0.7978602356977149, -0.18090572759019938),
        (1912203079, 12, 1967, 0.8819176654986998, 0.14322166749028192),
        (1609099079, 12, 1963, 0.9711787372494682, 0.126420806284108),
        (1609164615, 12, 1963, 0.9711925007270762, 0.1264176662162924),
        (1375529725, 12, 1855, 0.5137160401115701, 0.20551034440617105),
        (1403780410, 22, 3104755, 0.9156393249852885, -0.1619928739001363),
        (1403780410, 22, 3104755, 0.9156393249852885, -0.1619928739001363),
        (2145974079, 28, 150421183, 0.9295309570541421, 0.1356155130784742),
        (1342040829, 12, 1855, 0.5146111944578324, 0.20683529217634905),
        (1953819381, 12, 4093, 0.3579269769133188, 0.1882478745950129),
        (2057955582, 28, 150421119, 0.809295784230614, -0.17887156992098643),
        (2145974079, 28, 150421183, 0.9295309308918284, 0.13561547491729023),
        (1853159283, 23, 6878549, 0.3886260399290652, 0.18834795607590382),
        (1318012766, 24, 11493373, -0.9079569542104167, -0.38354630369499276),
        (1474885439, 29, 150421119, 0.9300225906988465, 0.1354332365816463),
        (1962797821, 12, 1855, 0.5085954727055809, 0.19758569912937032),
        (2088626941, 12, 1343, 0.4836542184716233, 0.16034444860232283),
        (2088626941, 12, 1343, 0.4836542184716542, 0.16034444860231545),
        (1778182909, 12, 1855, 0.5137872129460958, 0.2056245980268577),
        (1206449983, 28, 150421151, 0.9293711088615606, 0.1355973552761697),
        (1778182909, 12, 1855, 0.5137907121626408, 0.20562409299770604),
        (1811213045, 12, 4083, 0.388429892180798, 0.22384969920563563),
        (1811213045, 12, 4083, 0.3884298921807926, 0.22384969920563638),
        (1434107198, 28, 150421183, 0.706045705858853, 0.0016868693543315323),
        (2112419199, 28, 150421109, 0.9280271166254683, 0.13223121530711313),
        (989394037, 29, 166258927, 0.9204997247152241, 0.12222803824331208),
        (738061053, 12, 1855, 0.51440109819358, 0.20650786066571158),
        (2099112701, 12, 3580, -0.09471749385590426, -0.21630051950382465),
        (2099112701, 12, 3580, -0.09471749385625192, -0.2163005195038741),
        (988342087, 12, 939, 0.964088750455719, 0.11234547482787942),
        (988407623, 12, 939, 0.9644452777681967, 0.11226131469688122),
        (2045306695, 12, 939, 0.9699372037500387, 0.12423364530381227),
        (2045372231, 12, 939, 0.9702703443883012, 0.12415590302065012),
        (1434369310, 19, 359028, 0.6167206490985795, 0.08963952695806514),
        (1946020605, 12, 1855, 0.5144628650164123, 0.2066348182067058),
        (1946020605, 12, 1855, 0.5144628650163997, 0.2066348182067076),
        (2144251859, 26, 45047799, -0.9914046548555748, 0.36247377762270633),
        (1942920893, 23, 3104759, -1.0560822910450707, 0.3666029456601102),
        (1872655604, 28, 246374391, -0.6478275585421716, -0.36084967883498614),
        (603843325, 12, 1855, 0.5144579366082778, 0.20661609305660686),
        (603843325, 12, 1855, 0.5144579366082711, 0.20661609305660777),
        (1778182909, 12, 1855, 0.5137894932945507, 0.2056242685158213),
        (1811737341, 12, 1855, 0.51436411041061, 0.2065133565244376),
        (2099112701, 12, 3580, -0.09472331001952046, -0.21630134671918522),
        (2099112701, 12, 3580, -0.09472331001963853, -0.216301346719202),
        (1588193534, 28, 150421114, 0.8096846612565055, -0.17863887201734835),
        (1588193535, 28, 150421114, 0.8096855815255001, -0.17863869415071593),
        (2062871285, 12, 4085, 0.3747388327107491, 0.20755231331126542),
        (2062936821, 12, 4085, 0.3747353283630263, 0.20755267021513166),
        (1048547187, 12, 3710, 0.6253672706427265, 0.12701999095597222),
        (1048481651, 12, 3710, 0.6253693823056317, 0.12701932111924108),
        (2007224810, 15, 16105, 1.266909209621298, -0.03051480149325471),
        (1206445895, 12, 939, 0.9709981480653925, 0.12640822096959214),
        (1206511431, 12, 939, 0.9713256799394916, 0.12633347053191707),
        (1476193021, 12, 1863, 0.5144104568768494, 0.2068151688664314),
        (1051711395, 22, 3504756, 1.121901590471876, -0.09884121587394278),
        (794159861, 12, 3758, -0.5420911831164876, 0.2998900487726411),
        (1734142717, 12, 3743, -0.6558750868244559, 0.3129842789222234),
        (1734208253, 12, 3743, -0.6558807748030469, 0.31298492097766634),
        (2123265139, 26, 45080063, -0.6669299219283642, -0.3620107353670153),
        (1375529725, 12, 1855, 0.5137187301892316, 0.20550995395194124),
        (1962732285, 12, 1855, 0.5085625331267798, 0.1975902109544303),
        (1962797821, 12, 1855, 0.5085884256575618, 0.19758667105580605),
        (1589242107, 27, 112186687, 0.7996594633173446, -0.1805652362287309),
        (1589242105, 27, 112186687, 0.7996608971068253, -0.18056496232718772),
        (515500286, 28, 150421119, 0.7975089654801247, -0.18097427429191346),
        (1743320895, 29, 150421119, 0.9300904603175014, 0.13544754893282016),
        (1743320895, 29, 418856575, 0.9300902417409638, 0.13544759571272252),
        (1778182909, 12, 1855, 0.5137934013961306, 0.20562370686155307),
        (1409149693, 12, 1991, 0.5146123118158611, 0.20661324862115243),
        (488607571, 12, 3817, -0.5301238443772993, -0.27152283228958785),
        (246320967, 12, 1999, 1.0861840236680824, -0.11139121295876578),
        (246386503, 12, 1999, 1.0861860910696008, -0.11139053447762785),
        (2112419199, 28, 150421237, 0.9280273268619168, 0.13223116858507017),
        (1473571573, 12, 3758, -0.5610961369067465, 0.32638275662410726),
        (2002751319, 12, 2676, -0.8963237637350264, 0.3392562868534059),
        (513629885, 23, 3104757, -0.01812305905122268, -0.296440978013216),
        (1342040829, 12, 1855, 0.5146031664846438, 0.20683644061498338),
        (2007224810, 15, 16105, 1.2669095893656093, -0.030513441150952926),
        (1600032599, 12, 2676, -0.896300754061972, 0.33919879662033636),
        (1600098135, 12, 2676, -0.8962960344144735, 0.33919829663452156),
        (1474549050, 26, 16118759, 1.272214452372755, -0.016416937863890053),
        (1474549054, 26, 16118759, 1.2722144611797843, -0.01641688047739647),
        (2111105781, 12, 3758, -0.559896904719378, 0.32469649618314217),
        (2111105781, 12, 3758, -0.5598969047193569, 0.3246964961831403),
        (1375529725, 12, 1855, 0.5137186349000328, 0.20550996575339125),
        (1342040829, 12, 1855, 0.5145999031645532, 0.2068369081244221),
        (1342040829, 12, 1855, 0.5145999031645445, 0.20683690812442332),
        (1375529725, 12, 1855, 0.5137205151599195, 0.20550969432957417),
        (1871613791, 12, 2293, -0.8324610615640726, -0.377206462585087),
        (1969139535, 29, 150290319, -0.9791080742306778, 0.34929507516120323),
        (1969139535, 29, 418725775, -0.979108619856926, 0.3492951340188899),
        (2010034129, 23, 7814772, -0.9930336639633008, 0.3625310803442934),
        (1962797821, 12, 1855, 0.5085873315053288, 0.19758681216835502),
        (1962732285, 12, 1855, 0.5085636174065963, 0.19759005424250334),
        (2099112701, 12, 3580, -0.0947205270361415, -0.21630095951399358),
        (2099112701, 12, 3580, -0.09472052703629728, -0.21630095951401573),
        (1375529725, 12, 1855, 0.5137187296520732, 0.2055099520355492),
        (1476193021, 12, 1855, 0.5145502597119446, 0.2067951391212635),
        (1589242107, 27, 112187198, 0.7996581545863586, -0.18056548778034648),
        (1073605373, 12, 1855, 0.5145968251282715, 0.20684262541320148),
        (1073605373, 12, 1855, 0.5145968251282684, 0.2068426254132019),
        (2124313715, 26, 45080061, -0.6630530755079539, -0.3616550665557193),
        (1811737341, 12, 1855, 0.5143650544645905, 0.206513220086976),
        (732860231, 12, 1999, 1.0828851876238448, -0.12090340353754295),
        (732925767, 12, 1999, 1.0828868390073707, -0.12090292434090953),
        (1318936253, 23, 3104757, -0.018049374777078544, -0.2964350621586786),
        (1475934015, 29, 150421119, 0.9253444866080894, 0.13643116294525268),
        (1055450951, 12, 939, 0.9640221334658575, 0.1122108169095885),
        (1055516487, 12, 939, 0.9643785872723916, 0.11212660161758353),
        (1319758075, 27, 112187199, 0.8075547839819186, -0.17905133486979863),
        (1945430773, 12, 4083, 0.38852880569985554, 0.2239708018597656),
        (1595838291, 12, 3817, -0.5301362892842406, -0.2715147235209307),
        (1610213191, 12, 1967, 0.8824805571609563, 0.14534721935237496),
        (1047915253, 12, 4092, 0.3632229856645891, 0.19425016320168656),
        (1047849717, 12, 4092, 0.36322648481473013, 0.1942493473880481),
        (738061053, 12, 1855, 0.5143963133424673, 0.20650854633429316),
        (2123323230, 24, 11493370, -0.9230253252371046, -0.38484849197357923),
        (2123323214, 24, 11493370, -0.9230253388890807, -0.38484849318702746),
        (1072228167, 12, 1963, 0.9711794238630672, 0.1264223860172503),
        (1072293703, 12, 1963, 0.9711933321242131, 0.1264192129499548),
        (244216947, 26, 45080061, -0.6669640180865513, -0.3620208214653258),
        (2004533117, 28, 246404415, 0.7043745459949877, 0.0001159721514338009),
        (1954409213, 12, 1343, 0.48365573373925597, 0.16034618503823955),
        (1954409213, 12, 1343, 0.4836557337392076, 0.16034618503825113),
        (603843325, 12, 1855, 0.5144599130692763, 0.20661580989148245),
        (1979020241, 15, 26868, 0.3342945065116061, 0.22935795637478246),
        (799710862, 12, 2292, 0.9558989145234718, -0.15338440324906347),
        (2029316853, 12, 4087, 0.3797630993256426, 0.2134666994846),
        (2029316853, 12, 4087, 0.3797630993256376, 0.21346669948460062),
        (1334789982, 24, 11493373, -0.9079219107258895, -0.3836441656407484),
        (1066300531, 26, 45080061, -0.6692464589055447, -0.3628003784573866),
        (603843325, 12, 1855, 0.5144698096527531, 0.20661439152419897),
        (2076008377, 24, 15267198, 0.003940778186910249, -0.2952278628671631),
        (1566527151, 16, 24567, -0.8114586004254166, 0.33117322979031144),
        (1442179829, 12, 4087, 0.3872204489206983, 0.2223962546010245),
        (1342040829, 12, 1863, 0.5147428019870769, 0.2068164357872711),
        (1334790129, 23, 7814815, -0.9070956924681627, -0.38357540519226463),
        (1334790097, 23, 7814815, -0.9070957830531282, -0.38357541273649337),
        (779414261, 12, 4092, 0.36320584071058787, 0.19422389757370842),
        (779414261, 12, 4092, 0.3632058407069449, 0.19422389757455702),
        (2073911230, 28, 150421411, -0.013876261914061206, -0.2972143481294838),
        (1375529725, 12, 1855, 0.5137191476392675, 0.20550989332668523),
        (1854829683, 26, 45080063, -0.6670067913360938, -0.36202888892361623),
        (1740241141, 29, 166258921, 0.7946321762889793, -0.18573664285983751),
        (1778182909, 12, 1855, 0.5137930895880115, 0.2056237495102326),
        (1342040829, 12, 1855, 0.5146034079482156, 0.20683640601096065),
        (1439647697, 23, 7814815, -1.1469146469963096, 0.369592864593597),
        (1439647729, 23, 7814815, -1.146914482573618, 0.3695928948101548),
        (1811737341, 12, 1855, 0.5143678830030293, 0.2065128147738318),
        (1564130682, 26, 16088693, 0.7038148486596586, -0.004059024087642482),
        (2123265139, 26, 45080063, -0.6669299798085114, -0.36201074200032174),
        (1811737341, 12, 1855, 0.514369496975583, 0.20651258617584167),
        (1610410749, 12, 1991, 0.514441444644027, 0.20686368041176836),
        (522096467, 12, 3817, -0.5301384090862234, -0.2715117920343133),
        (1072228167, 12, 939, 0.9710228230538693, 0.12645801172471394),
        (1072293703, 12, 939, 0.971349470524501, 0.1263834894923754),
        (1052597949, 27, 16087678, 0.0010613661489622072, -0.2942698838801291),
        (1946020605, 12, 1855, 0.5144617198187937, 0.20663506703047288),
        (1946020605, 12, 1855, 0.514461719816917, 0.20663506703074178),
        (1609103167, 29, 150421117, 0.9301973621243151, 0.13547115208408336),
        (2123265139, 26, 45080063, -0.6669302420539199, -0.36201080288085125),
        (2062505967, 30, 687292331, 1.199714540661209, 0.029219394404101675),
        (2112419199, 27, 16203694, 0.9284494301546297, 0.1321375912044841),
        (2088626941, 12, 1343, 0.483653015827584, 0.160344709247409),
        (2088626941, 12, 1343, 0.4836530158366369, 0.16034470924523328),
        (2057955582, 29, 514840382, 0.8089259498958739, -0.1789429660725168),
        (1375529725, 12, 1863, 0.5135781927716958, 0.20553023799941664),
        (603843325, 12, 1855, 0.5144592286721816, 0.20661590717910758),
        (2111105781, 12, 3759, -0.560168667304532, 0.32472083876854013),
        (1051322622, 28, 150421118, 0.80969109653022, -0.17863491966911635),
        (1375529725, 12, 1855, 0.5137155643084953, 0.20551041304799794),
        (1562241789, 12, 3580, -0.09471814443130443, -0.2162988608973781),
        (1562241789, 12, 3580, -0.09471814443097491, -0.21629886089733122),
        (2126113018, 29, 246374391, 0.7984948820428492, -0.18078471742076743),
        (1954409213, 12, 1343, 0.48365451447671776, 0.1603465098635596),
        (1954409213, 12, 1343, 0.48365451447678665, 0.16034650986354304),
        (670427893, 12, 4003, 0.3884913868628293, 0.22416882008912956),
        (1976536927, 12, 1003, -1.0708270392753425, 0.3659409094224253),
        (1976536927, 12, 1003, -1.0708270392757937, 0.3659409094224553),
        (2126113022, 29, 514840383, 0.7978599674954612, -0.1809057787208124),
        (2126113022, 29, 246404927, 0.7978602149999173, -0.1809057315360695),
        (2057955582, 29, 514840382, 0.8089259489752165, -0.1789429744808985),
        (1589468861, 27, 16087679, 0.0009681436757407499, -0.2942823428179156),
        (1778182909, 12, 1855, 0.5137935209599626, 0.20562368760999702),
        (1564130682, 26, 16087610, 0.7038158355891345, -0.004057189351097477),
        (1978985205, 12, 4087, 0.3872275908355806, 0.2223962859942977),
        (1978985205, 12, 4087, 0.3872275908356082, 0.222396285994294),
        (1005119303, 12, 939, 0.9708194663943511, 0.12604142520093536),
        (1005184839, 12, 939, 0.9711479010488326, 0.12596634176004867),
        (1811737341, 12, 1855, 0.5143663421712547, 0.20651303822829561),
        (1794084679, 12, 1914, 1.1433464308045287, 0.05831738351955761),
        (1794019143, 12, 1914, 1.143344971101872, 0.05831798809046592),
        (1868533493, 21, 1039868, -0.8868138275051257, 0.3382075709904851),
        (1610213191, 12, 1967, 0.8824579077696265, 0.14535175817700574),
        (1676273479, 12, 939, 0.9712157184206353, 0.12610379890909892),
        (1676207943, 12, 939, 0.9708853719126669, 0.1261792641792436),
        (1052597949, 27, 16087679, 0.0010569093199538086, -0.29427047181799465),
        (2140101880, 24, 16118763, -0.9194700181674277, -0.3846339338360408),
        (1976536927, 12, 1003, -1.0708267637987796, 0.36594098910722667),
        (1976536927, 12, 1003, -1.0708267638010118, 0.36594098910737494),
        (1439820011, 28, 166258927, -0.07409691892451357, 0.2772283986968398),
        (2121594865, 23, 7815081, 0.3897287442235694, 0.1881212450327566),
        (1778182909, 12, 1855, 0.5137937208648984, 0.20562365875835298),
        (1739496798, 15, 24570, 1.0736641588871747, -0.12391609012146189),
        (2101001594, 22, 3104756, 0.7030958010288443, -0.005445114943016307),
        (1811737341, 12, 1855, 0.51436642803663, 0.20651302592512769),
        (988259323, 27, 112187194, 1.2320731229394548, -0.021646788996172082),
        (1969023741, 12, 3743, -0.6563882824270956, 0.3138729940972788),
        (1969089277, 12, 3743, -0.6563945422820106, 0.3138737057123123),
        (1338485735, 25, 11523390, -1.283121021336738, 0.38168230670496284),
        (1338485743, 25, 11523390, -1.283121036762267, 0.38168230469333975),
        (250931957, 12, 4085, 0.3746014990543366, 0.20739185495118143),
        (250997493, 12, 4085, 0.37459862863237253, 0.20739214444252665),
        (797865075, 26, 45080063, -0.6692220806710022, -0.36278706010879885),
        (1430199951, 20, 343785, 0.35737841748050553, -0.13876839286729023),
        (1028566863, 29, 418725775, -0.9893408657365877, 0.3504349970462963),
        (1028566863, 29, 150290319, -0.9893414616202776, 0.35043506145359477),
        (2054803918, 24, 11525626, 0.8003574089430745, 0.00686927630053634),
        (1969196887, 12, 3829, -0.8965139115131813, 0.3403900701596285),
        (1969131351, 12, 3829, -0.8972530748071353, 0.3404699242196432),
        (2080238333, 12, 1855, 0.5143803826633463, 0.20650806059639995),
        (2080238333, 12, 1855, 0.5143803826633194, 0.20650806059640384),
        (2063135870, 28, 150421119, 0.9186848432085721, 0.1226236923853179),
        (2063135871, 28, 150421119, 0.9186848874456054, 0.12262368276542107),
        (1055450951, 12, 939, 0.9640217150879695, 0.11221091571890926),
        (1055516487, 12, 939, 0.9643790033408237, 0.11212650328191705),
        (1558963153, 14, 14287, 1.0371832705684916, 0.10217661997302548),
        (2123355644, 25, 16203705, -0.8913214965798053, -0.38206568654026923),
        (1805619027, 12, 3983, -0.46597791216267387, -0.3435274736204255),
        (1856982993, 23, 7814783, 1.1413670014111128, -0.0911542810815941),
        (1002266559, 29, 418856564, -0.0017160542956391046, -0.2958603383219714),
        (2141442538, 15, 16105, 1.2665586402345441, -0.031729590503053726),
        (2121591541, 12, 4092, 0.3632275468620865, 0.19424966308466404),
        (2121657077, 12, 4092, 0.36322274440525887, 0.1942507827785676),
        (783277434, 22, 3104762, 1.1250075693169672, -0.09767645642324001),
        (1067703546, 26, 16203454, 1.2711953339362447, -0.022181687686094142),
        (1049523315, 26, 45080062, -0.6669368193290378, -0.36201158057932875),
        (1052371195, 27, 112187198, 0.7996514676914641, -0.18056415285169838),
        (2012539637, 12, 4083, 0.3886579773002017, 0.22412698068499287),
        (2012605173, 12, 4083, 0.3886527407070524, 0.22412767442773665),
        (738061053, 12, 1855, 0.5143896917823838, 0.20650949506360508),
        (2145974079, 28, 150421149, 0.9295313991155291, 0.13561537482160094),
        (1403473807, 20, 390115, 1.1836570928664305, -0.0864605660211931),
        (1403473807, 20, 390115, 1.183657092861658, -0.08646056602321492),
        (1564130682, 26, 16087678, 0.703817232347854, -0.0040542747610665215),
        (1811737341, 12, 1855, 0.5143657518620874, 0.2065131201608465),
        (1342040829, 12, 1855, 0.5146040006656425, 0.20683632274933705),
        (1962704783, 20, 474751, 0.45846561198530933, 0.2042998888248869),
        (1962704527, 20, 474751, 0.4584654987373136, 0.20429990368187143),
        (1375529725, 12, 1991, 0.5135776379456876, 0.20553032227771872),
        (1943399157, 12, 3758, -0.5608665267427145, 0.3260991542897746),
        (1943333621, 12, 3758, -0.5608791956354505, 0.3261002895389287),
        (2124386131, 12, 3983, -0.46636967709954874, -0.34311974219915065),
        (513629885, 23, 3104757, -0.01812799968403279, -0.29644153470981566),
        (1811474247, 12, 1967, 0.8823989694936374, 0.14494339394022623),
        (1811539783, 12, 1967, 0.8823898739893596, 0.14494521952300277),
        (1342040829, 12, 1855, 0.5146061158345923, 0.20683601973511953),
        (491767719, 25, 11493367, -1.143949213522435, 0.36864085487254866),
        (491767719, 25, 11493367, -1.143949213522435, 0.36864085487254855),
        (1589242107, 27, 112187199, 0.7996581649160188, -0.18056544550115436),
        (2124313715, 26, 45080063, -0.6630438380587063, -0.36165416815558254),
        (1337888627, 12, 4009, 0.39067018381882085, -0.24825083553822475),
        (1375529725, 12, 1863, 0.5135784466400923, 0.20553020497873306),
        (1811737341, 12, 1855, 0.5143694144239738, 0.20651259819704387),
        (1778182909, 12, 1855, 0.5137944082242732, 0.20562355922340073),
        (738061053, 12, 1855, 0.5143988810922914, 0.2065081784757061),
        (2132721439, 28, 150290153, -0.5583599483369968, -0.27472488493960034),
        (2132721438, 28, 150290153, -0.5583599040103877, -0.27472487991671735),
        (603843325, 12, 1855, 0.5144527403466906, 0.20661683758456234),
        (603843325, 12, 1855, 0.5144527403467108, 0.20661683758455943),
        (603843325, 12, 1855, 0.5144625882537925, 0.20661542657640394),
        (1807572923, 28, 166262103, 0.0020282386297364504, -0.2954452397610134),
        (2073911227, 28, 166262135, -0.01652834737949035, -0.29750883950253365),
        (1025412947, 12, 3817, -0.5301313800572197, -0.27152605479518976),
        (2099154887, 21, 1392361, -0.5333233924491867, -0.2718915930141863),
        (602470207, 29, 150421109, 0.9294446458898028, 0.1353365996160536),
        (603843325, 12, 1855, 0.514461307258792, 0.20661561012182694),
        (1025370877, 12, 3580, -0.09472099911626425, -0.21630076064558426),
        (1025370877, 12, 3580, -0.0947209991159852, -0.21630076064554457),
        (256355964, 25, 16118763, -1.2818195295774684, 0.380784507220708),
        (2126113018, 26, 16203423, 0.7981685003325035, -0.1808469917220489),
        (2126113022, 26, 16203423, 0.7981673460499216, -0.18084721185442615),
        (1025370877, 12, 3580, -0.09472311155104694, -0.2163008862770897),
        (1025370877, 12, 3580, -0.09472311155110436, -0.21630088627709787),
        (1320806650, 28, 166262142, 0.7989347946113923, -0.18070489600387324),
        (988764143, 30, 687292334, 1.199714425444031, 0.02921920456408358),
        (1971228531, 12, 3700, 0.6076511673392863, 0.09339902361923898),
        (1805475774, 28, 150421475, -0.013682520010137367, -0.2971963273255353),
        (250903231, 28, 150421419, 0.44046126155911336, 0.2000632433797299),
        (1003612922, 26, 16203691, -0.07470225828699142, 0.27853654274622114),
        (1872655475, 26, 45080063, -0.660075136590318, -0.3619600718026491),
        (1341890447, 12, 1343, 0.7834005147185112, 0.16406813208270746),
        (502855037, 27, 16203689, 0.9243084103739346, 0.13305476146715486),
        (251427519, 28, 150421417, 0.4435155700367932, 0.1996973062454145),
        (1777049230, 12, 2287, 1.0560662688203468, 0.10232991764721466),
        (794159861, 12, 3758, -0.5420920194082139, 0.29989014753119714),
        (2113792765, 12, 1855, 0.5133120229333444, 0.20485803185587062),
        (2113792765, 12, 1855, 0.5133120229333532, 0.20485803185586934),
        (1403517909, 19, 513855, 1.2100698771546083, -0.07428165031241796),
        (1403517909, 19, 513855, 1.210069877154608, -0.07428165031241815),
        (738061053, 12, 1855, 0.5143909033825949, 0.20650932145746356),
        (1375529725, 12, 1855, 0.5137188652840159, 0.2055099365414384),
        (1409149693, 12, 1855, 0.5144626033882309, 0.20663476821172025),
        (1409149693, 12, 1855, 0.5144626033882249, 0.2066347682117211),
        (1564130682, 26, 16087615, 0.7038156013802584, -0.004057655679548837),
        (1338485735, 25, 11523390, -1.2831209748159955, 0.38168215169895264),
        (1811737341, 12, 1855, 0.5143668119781607, 0.20651297108726516),
        (1027259709, 27, 16072591, 0.7021354046593625, -0.007124778934546201),
        (603843325, 12, 1855, 0.5144537165535936, 0.20661669754879),
        (603843325, 12, 1855, 0.5144537165536008, 0.20661669754878892),
        (1025370877, 12, 3580, -0.09472751484051008, -0.21630168735365168),
        (1025370877, 12, 3580, -0.0947275148405873, -0.21630168735366267),
        (1201919209, 27, 112156671, 1.2708526136915825, -0.02242876083581127),
        (1911092538, 29, 514809855, 0.928926912431449, 0.13330242049940003),
        (972942077, 12, 1855, 0.5138075850469721, 0.20562280494869217),
        (972942077, 12, 1855, 0.5138075850469999, 0.20562280494868818),
        (1954409213, 12, 1343, 0.4836552791229214, 0.16034618080057153),
        (1954409213, 12, 1343, 0.483655279122938, 0.1603461808005675),
        (738061053, 12, 1855, 0.5143932035994475, 0.20650899199295444),
        (1342040829, 12, 1855, 0.5146031643499017, 0.20683644095974413),
        (1056238325, 12, 4085, 0.3745944958131589, 0.2073812117718886),
        (2123324664, 24, 16118763, -0.9195045170620311, -0.38453688495957045),
        (2099112701, 12, 3580, -0.09472618006999194, -0.2163017548444872),
        (2099112701, 12, 3580, -0.09472618007014794, -0.21630175484450936),
        (2126466735, 16, 24563, 0.3006049013188441, -0.2579077183401495),
        (1979381114, 13, 8179, 0.7461679942167614, 0.16789803368713685),
        (1575548287, 29, 150421115, 0.9282804409180354, 0.132179034591577),
        (1575548287, 29, 418856571, 0.9282802538441849, 0.13217907606441096),
        (2099154897, 23, 7814783, -0.534524149691237, -0.2720288916833895),
        (2099154929, 23, 7814783, -0.5345245580783029, -0.2720289383287164),
        (2132709329, 23, 7814783, -0.5345374812745908, -0.2720127904683816),
        (2132709361, 23, 7814783, -0.5345377784720403, -0.27201282446129776),
        (1375529725, 12, 1855, 0.513719950688818, 0.2055097790159564),
        (2046358842, 29, 514809854, 0.9244436640489658, 0.1344534493300179),
        (2111746015, 29, 150421423, -0.9857380621293356, 0.35987699135967294),
        (2144309087, 12, 1017, -1.0715567640704042, 0.3685587398408769),
        (2144309087, 12, 1017, -1.0715567640769954, 0.36855873984136683),
        (1025413091, 22, 3620511, -0.5355166100864126, -0.27214116614310796),
        (1000169402, 28, 166262103, -0.01651963191785235, -0.2975080243803792),
        (500084701, 29, 434697559, -0.9916937567290274, 0.36031855329543505),
        (1853156085, 12, 4092, 0.3632052488048802, 0.19422355253206927),
        (1853156085, 12, 4092, 0.3632052487931024, 0.19422355253481277),
        (1778182909, 12, 1855, 0.5137907788187642, 0.2056240830158091),
        (1329250142, 24, 11493367, 0.701915025839445, -0.004993885348612622),
        (1056276159, 28, 150421417, 0.3057858794070482, 0.21115135905348315),
        (1778182909, 12, 1863, 0.5136518940478452, 0.20564412684954916),
        (1476193021, 12, 1863, 0.5144107069427885, 0.20681513233526902),
        (2132601063, 25, 11525631, 0.010136549895384797, -0.20077632124575143),
        (1602025717, 16, 62457, 0.458026031594971, 0.13981192897742742),
        (1602025717, 16, 62457, 0.4580260315936531, 0.13981192897776692),
        (2124313715, 26, 45080061, -0.6630570220470965, -0.3616553811143779),
        (1434369310, 19, 359028, 0.6167207528377193, 0.08963948528711516),
        (1434369822, 19, 359028, 0.616720837573473, 0.08963944929688146),
        (1778182909, 12, 1855, 0.513793072766126, 0.20562375196527058),
        (2141845749, 29, 166258927, 0.8082257094131107, -0.18330112275486862),
        (2140102003, 23, 6875375, -0.9182755707480811, -0.3845347887612214),
        (2132720295, 22, 2681071, -0.5650568666055096, -0.27548267625158934),
        (1811737341, 12, 1855, 0.5143692369860483, 0.20651262361652342),
        (1060814685, 28, 246406815, 0.7029171660490289, -0.0028253214948845353),
        (1604220019, 26, 45080063, -0.66004249866872, -0.3619660094979465),
        (1760097769, 27, 112156660, 0.9260078317521261, 0.12643380409490004),
        (1760097771, 27, 112156660, 0.9260091485431776, 0.1264335221808189),
        (1587371709, 27, 16087677, -0.013772720882855794, -0.2959511083595183),
        (1954409213, 12, 1343, 0.48365458611365686, 0.1603463473594876),
        (1954409213, 12, 1343, 0.4836545861137142, 0.16034634735947384),
        (1979314667, 15, 29689, 0.8498275790552606, 0.14860451659114532),
        (1979314667, 15, 29689, 0.8498275790552754, 0.1486045165911424),
        (1025370877, 12, 3580, -0.09472127104175362, -0.2163006239921205),
        (1025370877, 12, 3580, -0.09472127104173934, -0.2163006239921185),
        (519432949, 12, 4085, 0.37459297459816987, 0.20738695414527966),
        (519367413, 12, 4085, 0.37459809574523384, 0.2073864378293595),
        (1610213191, 12, 1967, 0.882492421007939, 0.14534484186455654),
        (1067349107, 26, 45080063, -0.6600331921666508, -0.3619674297210223),
        (1962732285, 12, 1855, 0.5085584085567164, 0.1975907663623741),
        (1962797821, 12, 1855, 0.5085925386607605, 0.19758610026356196),
        (1564130682, 26, 16087614, 0.703815692777103, -0.004057466912158004),
        (989129461, 12, 4085, 0.37473819953086795, 0.20755166576911635),
        (1568339322, 13, 8181, 0.691840025275659, 0.04483451199111004),
        (1051322618, 29, 246374396, 0.8087141897884689, -0.1788237348899677),
        (1805475771, 28, 166262099, -0.016388472846176744, -0.2974968402113095),
        (2124320595, 12, 3983, -0.46637490692345873, -0.3431202510733329),
        (1006496509, 12, 1855, 0.5143805679121454, 0.20650835949484864),
        (1006496509, 12, 1855, 0.5143805679121386, 0.2065083594948496),
        (1871607031, 29, 418674490, -0.6793133352706681, -0.36369688360231495),
        (1861128007, 12, 1914, 1.1432810140512428, 0.05812231046936111),
        (2130244734, 28, 150421119, 0.9188292639533866, 0.12245042837155952),
        (2130244735, 28, 150421119, 0.9188294057040202, 0.12245039751407583),
        (1574866775, 12, 2686, -0.9031025826671811, 0.3535760693979952),
        (1576658759, 12, 1967, 0.8816392232903563, 0.1421521694079312),
        (1566436093, 12, 3743, -0.6564100905842661, 0.31389805258913733),
        (1566370557, 12, 3743, -0.656400645933793, 0.31389697882834483),
        (1056238325, 12, 4085, 0.37459324617747064, 0.2073813380625028),
        (1056303861, 12, 4085, 0.3745890363492686, 0.20738176231453265),
        (1589468861, 27, 16087677, 0.0009667520162366776, -0.29428250083101576),
        (2088626941, 12, 1343, 0.48365339574560506, 0.16034461790891488),
        (2088626941, 12, 1343, 0.48365339574563576, 0.16034461790890744),
        (1962273525, 12, 4087, 0.380384257967446, 0.2142155618605476),
        (1962207989, 12, 4087, 0.38038876038119346, 0.21421500898670623),
        (1857016302, 15, 15988, 1.1199178401872734, -0.09960279938755955),
        (1786047221, 12, 4092, 0.36313394478811073, 0.19414180428823932),
        (738061053, 12, 1855, 0.5143840180521522, 0.20651030815263802),
        (738061053, 12, 1855, 0.5143840180521664, 0.20651030815263596),
        (1476193021, 12, 1855, 0.5145427023168294, 0.2067962219490503),
        (2096491253, 12, 4087, 0.3803902497877803, 0.21422375216035883),
        (2096425717, 12, 4087, 0.3803963958470145, 0.21422299745245446),
        (780025146, 22, 3104759, 0.6834004047010145, 0.10685087774292243),
        (780025146, 22, 3104759, 0.6834004047010146, 0.10685087774292235),
        (1576921853, 12, 1855, 0.5133123922198506, 0.20485980060692147),
        (1576921853, 12, 1855, 0.5133123922198732, 0.20485980060691816),
        (1025304807, 20, 292779, 0.0022456621245634883, -0.2020646681542668),
        (2088037109, 12, 4093, 0.357923214668274, 0.18824578247749377),
        (1875336879, 16, 24573, -1.252016596310996, 0.3807534419458171),
        (1342040829, 12, 1863, 0.5147429643926106, 0.2068164141185877),
        (1056238325, 12, 4085, 0.3745939860483468, 0.20738099301652665),
        (1056303861, 12, 4085, 0.37458787117988823, 0.20738160923994606),
        (1464312820, 25, 16203391, -1.2782357830979336, 0.3806975750462797),
        (1464312828, 25, 16203391, -1.2782358366884448, 0.38069759203116144),
        (1868478952, 16, 59631, -0.9452477682042942, 0.34437520959338247),
        (804845375, 28, 150421183, 0.9259184320868357, 0.13637453107736813),
        (1375529725, 12, 1855, 0.5137202064476563, 0.20550973889536475),
        (603843325, 12, 1855, 0.5144587452081767, 0.206615977217698),
        (1066358074, 22, 3104430, -0.9220214018625642, -0.3848438941302038),
        (1066358074, 22, 3104430, -0.9220214018625642, -0.3848438941302038),
        (1342040829, 12, 1855, 0.5146009452163003, 0.20683675882894495),
        (1342040829, 12, 1855, 0.5146009452163041, 0.20683675882894442),
        (984213758, 29, 514840378, 0.8089267538753083, -0.17894255015830474),
        (1375529725, 12, 1855, 0.5137168107525366, 0.2055102310295706),
        (781087859, 26, 45080063, -0.6670068837368293, -0.36202879498175217),
        (1049577385, 13, 7913, -0.9050868771938413, -0.38327159957462603),
        (2141090931, 26, 45080060, -0.6600457332482508, -0.36196875495330777),
        (1811737341, 12, 1855, 0.5143664515157502, 0.20651302244705944),
        (1432155262, 26, 16072425, -0.6049690783976832, 0.30798318413362236),
        (1741655903, 12, 1017, -1.071543848608274, 0.36851207628500376),
        (1741655903, 12, 1017, -1.071543848605208, 0.36851207628477617),
        (1778182909, 12, 1855, 0.5137894154833438, 0.2056242797420794),
        (1953999843, 22, 3438543, 0.1452120716055405, 0.23006225803154123),
        (1588498247, 12, 1999, 1.086185457873442, -0.111387488806194),
        (603843325, 12, 1855, 0.5144586221333206, 0.20661599408256093),
        (738061053, 12, 1863, 0.5145315137356112, 0.20648917290822627),
        (1776874810, 29, 514809853, 0.9293525942019351, 0.13338418015232284),
        (1406265972, 28, 246374397, -0.07578911015384876, 0.27880562383903873),
        (1962472949, 29, 434694383, 0.9231120114556892, 0.12831552424796963),
        (1375529725, 12, 1855, 0.5137175223872774, 0.20551012630796764),
        (1607438175, 12, 1017, -1.0715561014893693, 0.3685565970907505),
        (1607438175, 12, 1017, -1.0715561014817345, 0.368556597090183),
        (1062466045, 28, 246404927, -0.10484878719708597, 0.24348021440411322),
        (1062466045, 28, 246404927, -0.10484878719708475, 0.24348021440411305),
        (1318936253, 23, 3104757, -0.018049172527093052, -0.29643503943513466),
        (659876597, 12, 3758, -0.5421099358654458, 0.2998984353836446),
        (1576921853, 12, 1855, 0.5133122382832855, 0.20485984453547923),
        (1576921853, 12, 1855, 0.513312238283285, 0.20485984453547929),
        (1962732285, 12, 1855, 0.5085574065731606, 0.19759091202755802),
        (1962797821, 12, 1855, 0.5085935506685537, 0.19758597058577443),
        (1562241789, 12, 3580, -0.09472795089767927, -0.21630025565064964),
        (1562241789, 12, 3580, -0.09472795089747126, -0.21630025565062005),
        (1811737341, 12, 1855, 0.5143655838320109, 0.20651314677255225),
        (2126424552, 16, 59631, 0.41891454411298673, -0.2419577588228932),
        (1319758074, 29, 246374391, 0.8087029617443326, -0.17882985211191488),
        (522096317, 23, 3104765, -0.5376948819516042, -0.2723770705811316),
        (1564130682, 26, 16087679, 0.7038173350852852, -0.004054063542035578),
        (512724831, 12, 2293, -0.8325905105418809, -0.3769090692778308),
        (2046358842, 29, 514809853, 0.9244438166484981, 0.13445339947338963),
        (1375529725, 12, 1855, 0.5137205519133826, 0.20550968902628955),
        (2146035527, 12, 1963, 0.9711935686057375, 0.12641935871651552),
        (2145969991, 12, 1963, 0.9711793619518039, 0.1264225998563711),
        (731877203, 12, 3983, -0.46597844685053696, -0.343526616644804),
        (731811667, 12, 3983, -0.46598359604071204, -0.3435270932174553),
        (2122289011, 12, 3710, 0.6253675313025304, 0.12702055207531027),
        (2122223475, 12, 3710, 0.6253696967408036, 0.12701986518193026),
        (721133199, 12, 1343, 0.7778676879518267, 0.15023160478667608),
        (1475934015, 29, 150421117, 0.9253444599668742, 0.1364311665791141),
        (603843325, 12, 1855, 0.5144611723962771, 0.2066156290603398),
        (2140100561, 23, 7815097, -0.923454486390216, -0.384962911922394),
        (2140100593, 23, 7815097, -0.923454550233344, -0.3849629171611289),
        (1575548287, 28, 150421109, 0.9280399384553841, 0.13223234153868454),
        (2046094069, 12, 4087, 0.38779818218549045, 0.2230868015264036),
        (2046159605, 12, 4087, 0.38779194910493603, 0.22308763224246114),
        (980740853, 12, 4092, 0.36311834863527487, 0.19412422266077134),
        (1811737341, 12, 1863, 0.5142279916140975, 0.20653286066316726),
        (535422791, 12, 1963, 0.9711935902465816, 0.12641815160119077),
        (535357255, 12, 1963, 0.9711782892172449, 0.1264216424388721),
        (1201919359, 27, 16203705, 1.2696511338440732, -0.025497329386466205),
        (1201919357, 27, 16203705, 1.2696511361184735, -0.02549732421724177),
        (2136903511, 12, 2676, -0.8962993306470348, 0.3391969659125258),
        (488607571, 12, 3817, -0.5301223759115045, -0.27152314695768914),
        (1857017320, 24, 16087668, 1.123331426451873, -0.09831589271663545),
        (603843325, 12, 1863, 0.5146000223311434, 0.2065957341607373),
        (2102366047, 12, 999, -1.0689286226636792, 0.3591433009149982),
        (2102366047, 12, 999, -1.0689286226637136, 0.359143300915002),
        (1811737341, 12, 1855, 0.5143693196171302, 0.20651261174847926),
        (2141090931, 26, 45080061, -0.6600377365368126, -0.3619679957747682),
        (1473571573, 12, 3758, -0.5610993338517104, 0.3263830444465019),
        (2059004158, 28, 150421119, 0.7977539643491858, -0.18108527800104904),
        (2123265269, 28, 246374391, -0.6811313085516453, -0.3633108408411385),
        (2123265268, 28, 246374391, -0.6811316302507505, -0.36331087023960745),
        (2129196148, 28, 246374397, 0.9239976043442594, 0.12132045479565434),
        (2121596861, 23, 3135295, 0.3804612255016145, 0.190257055835478),
        (1776936775, 12, 1963, 0.9701103724324767, 0.12419115691494623),
        (1776871239, 12, 1963, 0.9700957528147791, 0.1241945686177656),
        (1463754106, 22, 3104765, 0.3638546518623121, -0.13733315935004237),
        (2088037109, 12, 4093, 0.3579235481040862, 0.18824570179903394),
        (1811474247, 12, 1967, 0.8823992400088341, 0.14494333645134752),
        (1811539783, 12, 1967, 0.8823896018734018, 0.14494527094708248),
        (1778182909, 12, 1863, 0.5136517163453928, 0.20564415282485324),
        (1811802877, 12, 1855, 0.5143819581413897, 0.20651079131379516),
        (1811802877, 12, 1855, 0.5143819581414133, 0.20651079131379177),
        (1811737341, 12, 1855, 0.5143655912898953, 0.20651314316829208),
        (2146822901, 12, 4083, 0.3886909171132657, 0.22417436776781635),
        (2146757365, 12, 4083, 0.38869688304657907, 0.22417357749936853),
        (1050500797, 27, 16087679, -0.01386270468904621, -0.2959594560273424),
        (1778182909, 12, 1855, 0.5137926171258319, 0.20562382139190502),
        (782999183, 12, 2293, 0.9585652605008614, -0.14677121914966682),
        (494583162, 22, 3104757, 0.706158463481671, 0.0015605288616267522),
        (1978400234, 20, 1038143, 1.0282062002930188, 0.10782559305074892),
        (1978400234, 20, 1038143, 1.0282062002930188, 0.10782559305074887),
        (2111105781, 12, 3758, -0.5598976532532008, 0.32469656925642776),
        (2111105781, 12, 3758, -0.5598976532531951, 0.32469656925642726),
        (2145974079, 28, 150421183, 0.9295310018008972, 0.13561545973585512),
        (1375529725, 12, 1855, 0.5137168778518558, 0.20551022346936476),
        (1962797821, 12, 1855, 0.5085912039506556, 0.19758629145254908),
        (1962732285, 12, 1855, 0.5085597542203641, 0.19759059110397797),
        (1342040829, 12, 1855, 0.514601157055022, 0.20683672846882187),
        (1342040829, 12, 1855, 0.5146011569945896, 0.20683672847747922),
        (738061053, 12, 1855, 0.5143915656344805, 0.20650922668726518),
        (1857015695, 20, 390137, 1.128540964384099, -0.09631244821794274),
        (1857015695, 20, 390137, 1.1285409644308195, -0.09631244819975274),
        (1342040829, 12, 1855, 0.5145994499279528, 0.20683697307910717),
        (1342040829, 12, 1855, 0.5145994499279712, 0.20683697307910454),
        (2104742388, 28, 246374397, -0.07341720107845663, 0.23954854384529436),
        (1003612927, 28, 150421116, -0.0742064936761496, 0.2784840382976838),
        (1339158143, 28, 150421109, -0.07564605277257191, 0.27902692677297924),
        (2122223475, 12, 3710, 0.6253696672754331, 0.127019892398818),
        (2122289011, 12, 3710, 0.6253675767305967, 0.12702055553539768),
        (1338486396, 25, 16118763, -1.2820853575158861, 0.3817670344164476),
        (1962179189, 21, 1007607, 0.43975065264868374, 0.20673616309386156),
        (1962179189, 21, 1007607, 0.4397506526486839, 0.20673616309386153),
        (1962732285, 12, 1855, 0.5085601800618195, 0.1975905328780133),
        (1962797821, 12, 1855, 0.5085907782484856, 0.1975863496454129),
        (1587371709, 27, 16087674, -0.013776033399424932, -0.295951464102973),
        (512652403, 26, 45080061, -0.6669328735490793, -0.3620127050084588),
        (716826878, 28, 150421118, 0.797746959708671, -0.18108227924651182),
        (1575681374, 28, 150305404, 1.080414535732721, 0.09178222963520176),
        (1589242110, 28, 150421118, 0.7975108549719543, -0.18097518669507145),
        (1409149693, 12, 1991, 0.5146122964654279, 0.20661325079333315),
        (1473220447, 12, 1017, -1.0715344188564788, 0.36847925526305775),
        (1473220447, 12, 1017, -1.0715344188461164, 0.36847925526228914),
        (1052371198, 28, 150421118, 0.7975067754745352, -0.18097325403280362),
        (1778182909, 12, 1863, 0.5136517555379755, 0.20564414683773827),
        (989394037, 29, 166258927, 0.9204993708358328, 0.12222826544015031),
        (536584079, 12, 1343, 0.7834025873899484, 0.16407293573861495),
        (1429912894, 28, 150421183, 0.7028911958597106, -0.005525642839277988),
        (1342040829, 12, 1855, 0.5146010649932276, 0.20683674170831942),
        (1342040829, 12, 1855, 0.5146010649937355, 0.2068367417082467),
        (2145636842, 15, 16105, 1.2729149256396686, -0.009648702138036994),
        (2099112701, 12, 3580, -0.09472151664337015, -0.21630105049508563),
        (2099112701, 12, 3580, -0.09472151664343119, -0.2163010504950943),
        (1476193021, 12, 1855, 0.5145505068772837, 0.20679510302448878),
        (1467662199, 29, 418674554, 0.7045861552659628, 0.00071398225152255),
        (1475934015, 29, 150421119, 0.9253446591143348, 0.1364310839317359),
        (1795025661, 12, 1855, 0.5049819840049915, 0.19207903140868524),
        (1794960125, 12, 1855, 0.5049425035349717, 0.192084212901991),
        (1794960125, 12, 1855, 0.5049479118456525, 0.19208350319534048),
        (1795025661, 12, 1855, 0.5049765778539121, 0.19207974101291925),
        (2132601597, 12, 3580, -0.09491872749189899, -0.21625713088459952),
        (1979314667, 15, 29689, 0.8498277392043758, 0.14860446077921735),
        (1979314667, 15, 29689, 0.8498277393873558, 0.14860446074302358),
        (1977528287, 30, 514839870, -0.9854922261009963, 0.35988991765022754),
        (1467662204, 28, 246404414, 0.7043523014465617, 6.52007290352151e-05),
        (1058859239, 25, 11525631, 0.010146129182440579, -0.2007751131424397),
        (2110908649, 27, 112156671, -0.0739601628149954, 0.2771993289366412),
        (1878911741, 12, 1855, 0.5145917380335301, 0.20683477070122466),
        (1878911741, 12, 1855, 0.5145917380335384, 0.20683477070122347),
        (1574037757, 27, 16203391, -0.078729040818014, 0.2777099196285777),
        (494129661, 28, 246404922, -0.07213599990319483, 0.23935994826452578),
        (494129660, 28, 246404922, -0.07213730656462275, 0.23936014010215517),
        (2132717213, 23, 3104762, -0.5776210083986238, -0.2768996414166146),
        (1066358622, 24, 11493370, -0.9229987080913444, -0.3849234895469674),
        (2046358842, 29, 514809855, 0.9244437204512785, 0.13445343711546448),
        (1441392455, 12, 939, 0.9695726741346755, 0.12272019217005811),
        (1441326919, 12, 939, 0.9692364911754747, 0.12280033528269736),
        (1439647736, 24, 16203391, -1.1465874889910677, 0.3696412831704531),
        (2029316853, 12, 4087, 0.3797582169666344, 0.21346730112513798),
        (2029382389, 12, 4087, 0.3797542287886158, 0.21346778824925053),
        (485025607, 12, 939, 0.9672610896577779, 0.11876946208598504),
        (485091143, 12, 939, 0.9676058815117629, 0.11869218075447704),
        (1786047221, 12, 4092, 0.3631341819693607, 0.19414174815675092),
        (1860760701, 28, 246404415, 0.9248749314244452, 0.12114060733175826),
        (1860760701, 28, 246404415, 0.9248749314244544, 0.12114060733175623),
        (2004533111, 29, 418674490, 0.7046021986616183, 0.0007506416161966571),
        (1197387614, 28, 150305396, -0.980996508023502, 0.3481389344091085),
        (527815144, 15, 30671, 0.31446681904319396, 0.1726234191524111),
        (527823336, 15, 30671, 0.31446723696042694, 0.17262333328972088),
        (1027595951, 16, 55103, 0.43136145155222405, -0.12195628698114197),
        (1027595951, 16, 55103, 0.43136145155222577, -0.12195628698114155),
        (2132667133, 12, 3580, -0.09495507956452755, -0.21626231329226728),
        (2132667133, 12, 3580, -0.09495507956366454, -0.21626231329214443),
        (2113467775, 28, 150421236, 0.9247363506042937, 0.1329584715396906),
        (1562175983, 28, 150239038, -0.008675169252922672, -0.20371361022128884),
        (1567943413, 12, 4090, 0.3395237100288838, 0.16801864592108365),
        (2146757365, 12, 4083, 0.38869748735083487, 0.22417351685796844),
        (1778182909, 12, 1855, 0.5137935058338025, 0.20562368963675998),
        (1743320895, 28, 150421151, 0.9293839662020384, 0.13559867545037457),
        (1562241789, 12, 3580, -0.09472594152165828, -0.21629998694784752),
        (1562241789, 12, 3580, -0.09472594152165766, -0.21629998694784738),
        (1207498559, 29, 150421116, 0.9253033547911647, 0.1364644640643961),
        (1375529725, 12, 1863, 0.5135783549825907, 0.20553021462992527),
        (603253493, 12, 4083, 0.38851530637203746, 0.22395378502527544),
        (1474946887, 12, 1963, 0.9711584867611699, 0.1263452973805069),
        (1474881351, 12, 1963, 0.9711426970068797, 0.1263489015914391),
        (1778248445, 12, 1991, 0.5139570185422536, 0.20560008880619365),
        (1778182909, 12, 1991, 0.5136513380100758, 0.20564420701963734),
        (1342040829, 12, 1863, 0.514742797156908, 0.20681643813040745),
        (2123324913, 23, 7632762, -0.9188141763232383, -0.3844757110696766),
        (2050848583, 21, 1341306, 0.2752502752146733, -0.1699148801997952),
        (1342040829, 12, 1855, 0.5146035599127124, 0.20683638425332895),
        (737471221, 12, 4083, 0.38843102583313976, 0.2238493567641318),
        (737471221, 12, 4083, 0.3884310258331158, 0.22384935676413498),
        (1319758075, 27, 112186687, 0.8075537567196803, -0.1790515609013901),
        (492032499, 26, 45077823, -0.09204923317721536, 0.2422657461752188),
        (1442114293, 12, 4087, 0.3872248879563415, 0.22239566017090437),
        (1442179829, 12, 4087, 0.3872199095340939, 0.22239632508094598),
        (2130475710, 28, 150421433, 0.44350633028018427, 0.19968943621633903),
        (2130475711, 28, 150421433, 0.4435062767428566, 0.19968944264584917),
        (1856628990, 26, 16203423, 0.809014907450394, -0.17877436483188178),
        (1856628986, 26, 16203423, 0.8090138180209372, -0.17877457522171913),
        (1342040829, 12, 1855, 0.5145989550874428, 0.2068370455641117),
        (1342040829, 12, 1855, 0.5145989550874382, 0.20683704556411237),
        (794645457, 15, 26863, -0.7233097357566733, 0.3205094929715296),
        (794653649, 15, 26863, -0.7233109699806157, 0.32050962946686756),
        (1564338941, 12, 1276, 0.12778170586570234, -0.18208453686639645),
        (1564338941, 12, 1276, 0.12778170586564153, -0.18208453686640666),
        (1375529725, 12, 1855, 0.5137187623511484, 0.2055099514899543),
        (1562241789, 12, 3580, -0.09472143745146205, -0.21629932922246697),
        (1562241789, 12, 3580, -0.0947214374513854, -0.21629932922245612),
        (1777923386, 29, 514809851, 0.924446672248076, 0.1344508357702467),
        (2061981679, 30, 687292329, 1.2009071149941986, 0.028395322930433134),
        (779452155, 27, 112186687, 0.3049014493902916, 0.21072244158950315),
        (1811737341, 12, 1855, 0.514365952775565, 0.20651309134535273),
        (1971228531, 12, 3829, 0.60769494765195, 0.09338131932205013),
        (603843325, 12, 1855, 0.5144514324111122, 0.20661702421849565),
        (603843325, 12, 1855, 0.5144514324111219, 0.20661702421849423),
        (2123324664, 24, 16118763, -0.9195045907040641, -0.38453665655053265),
        (2113792765, 12, 1855, 0.5133111276629027, 0.20485816078959418),
        (2113792765, 12, 1855, 0.5133111276628269, 0.20485816078960517),
        (1953819381, 12, 4093, 0.35792566332014303, 0.18824817836272426),
        (1953884917, 12, 4093, 0.3579223479771894, 0.1882488647171297),
        (1066393263, 16, 55103, -0.8965358818755987, -0.38270806392311885),
        (1066393263, 16, 55103, -0.8965358818755954, -0.3827080639231185),
        (1911876341, 12, 4087, 0.3877043798942766, 0.22297569021396854),
        (1911941877, 12, 4087, 0.3877013880188929, 0.22297608896163593),
        (488607571, 12, 3817, -0.5301233568303274, -0.2715232512743772),
        (1342040829, 12, 1855, 0.5145928801435072, 0.20683791419468972),
        (1342040829, 12, 1855, 0.5145928801376368, 0.2068379141955307),
        (783244975, 16, 24565, 1.1444707593291923, -0.08985211069059852),
        (1794435829, 12, 4085, 0.37472614483863215, 0.20753793630364978),
        (494201589, 12, 4090, 0.3395226873327179, 0.16801967823382583),
        (494201589, 12, 4090, 0.33952263798949905, 0.1680196886968857),
        (257920855, 12, 2676, -0.8962994265821851, 0.33920734564660376),
        (1778182909, 12, 1855, 0.5137898079166082, 0.20562422336944502),
        (2125064443, 27, 112187199, 0.8075696265219001, -0.17904428614280024),
        (2134806387, 12, 3774, 0.4910128569162873, -0.10633781677297356),
        (2045306695, 12, 939, 0.9699402594776477, 0.12423291929919764),
        (2045372231, 12, 939, 0.970267291698711, 0.1241566024770355),
        (1776874874, 29, 514809845, 0.9305230620935493, 0.13312848247798895),
        (2125454650, 22, 3104762, 1.1250139392470815, -0.09765748469031356),
        (2125454650, 22, 3104762, 1.1250139392470813, -0.09765748469031353),
        (1978333428, 16, 30671, 1.076640570740419, 0.09341383262099175),
        (2062087285, 28, 246374397, 0.9244041154876552, 0.12137383451746157),
        (2062087284, 28, 246374397, 0.9244044763558267, 0.12137375527993433),
        (526298974, 28, 150305404, -0.9809010773524006, 0.3480911904101494),
        (1811737341, 12, 1855, 0.5143690295087578, 0.2065126504930628),
        (1588193531, 27, 112186685, 0.8075589203964767, -0.17904924976921635),
        (738061053, 12, 1855, 0.5143874157537734, 0.20650982118375202),
        (738061053, 12, 1855, 0.5143874157537665, 0.206509821183753),
        (1336136954, 26, 16203454, 1.2703631993055304, -0.024359507247294344),
        (1944646975, 28, 150421182, 0.9319787393180121, 0.13481995024292986),
        (1603171443, 26, 45080061, -0.6692416360634558, -0.3627977618318789),
        (1962797821, 12, 1855, 0.5085874637805814, 0.1975868027959233),
        (1962732285, 12, 1855, 0.5085634955566211, 0.19759007961284647),
        (1408933519, 12, 1343, 0.7826729689476267, 0.16395880772111804),
        (1595730685, 12, 3580, -0.09491431942915493, -0.21625830070212612),
        (603843325, 12, 1855, 0.5144590164513843, 0.20661593789332824),
        (1025425337, 24, 15267198, -0.5609041536878392, -0.27502498959546096),
        (1475471998, 28, 150421119, -0.058124120513897946, 0.27711354596653504),
        (1318936253, 27, 16087678, -0.013691993389509525, -0.29594364445824184),
        (2111105781, 12, 3758, -0.5599150821302797, 0.32469813002005665),
        (1978263367, 12, 939, 0.9695716511934288, 0.12272351895791553),
        (1978197831, 12, 939, 0.9692402177831718, 0.12280252432343527),
        (245194429, 23, 3104756, -0.018020325305844066, -0.296432553558269),
        (1807572927, 29, 418856565, -0.0019357566148997221, -0.29588808426456525),
        (782887162, 29, 246374389, 0.8086900365125712, -0.17883700283681334),
        (1962732285, 12, 1855, 0.5085596124233878, 0.19759061027172278),
        (1962797821, 12, 1855, 0.5085913454358199, 0.19758627189136294),
        (2126113018, 29, 246374389, 0.7984947497059093, -0.18078471153087594),
        (490597117, 12, 1276, 0.1277892437063176, -0.18208404959963284),
        (490597117, 12, 1276, 0.12778924370648506, -0.1820840495996048),
        (1732751182, 24, 11493364, -1.2806775490690065, 0.38087949276144284),
        (1732751198, 24, 11493364, -1.2806773569226055, 0.3808794354937912),
        (2126113022, 26, 16203423, 0.7981671451946452, -0.18084720479008126),
        (2104742388, 25, 16203423, -0.07274917165923048, 0.23945056307537316),
        (1476193021, 12, 1855, 0.514550608267574, 0.20679508920344772),
        (1317958771, 26, 45080061, -0.6669520647429572, -0.3620186895661709),
        (738061053, 12, 1855, 0.5143963334715959, 0.20650854351113196),
        (1811737341, 12, 1855, 0.5143668897490217, 0.20651295991097737),
        (1318936253, 23, 3104757, -0.018047932809058392, -0.296434900963302),
        (1777919815, 12, 1967, 0.8819768184191796, 0.14337186236833743),
        (1777985351, 12, 1967, 0.8819671747323193, 0.14337382852174857),
        (1317958771, 26, 45080062, -0.6669787356540524, -0.36202115476982644),
        (2029906685, 12, 1991, 0.5082562270135522, 0.19683684284885647),
        (2029841149, 12, 1991, 0.5079392981947798, 0.1968801710901714),
        (2125418383, 20, 390115, 1.1426964066880283, -0.09058114807793981),
        (2088037109, 12, 4093, 0.3579246034900499, 0.18824548477051062),
        (2088102645, 12, 4093, 0.3579190332964488, 0.1882466378835936),
        (1978197831, 12, 939, 0.9692406064069313, 0.12280243093735872),
        (1978263367, 12, 939, 0.9695712637581988, 0.12272361056329575),
        (1604220019, 26, 45080061, -0.6600489118502669, -0.36196657152108286),
        (532389775, 12, 1359, 0.6191646322637862, -0.2152873383126785),
        (532324239, 12, 1359, 0.6172991783101517, -0.21557801559792453),
        (787802869, 12, 4085, 0.37461316777775827, 0.20740307039234038),
        (603843325, 12, 1855, 0.514461696852001, 0.20661555384997343),
        (2112552308, 25, 16021455, 1.0802591539850184, 0.09172584168974456),
        (1601879903, 27, 16021455, 0.7037928542475319, -0.0007930364216786772),
        (1794960125, 12, 1855, 0.5049447010304655, 0.19208392458070145),
        (1795025661, 12, 1855, 0.5049797875205652, 0.19207931976181697),
        (2111105781, 12, 3758, -0.5599022539717549, 0.3246969753355351),
        (2111105781, 12, 3758, -0.5599022539717762, 0.324696975335537),
        (1807458191, 12, 1343, 0.6189973270910396, -0.21505097721367503),
        (738061053, 12, 1855, 0.5143941761269818, 0.20650885262546276),
        (1911092538, 29, 514809853, 0.9289268403972778, 0.13330243599818636),
        (1201919209, 27, 112156669, 1.270852593080203, -0.022428820837526908),
        (2124313715, 26, 45080063, -0.6630425625502616, -0.36165410145080157),
        (2132721551, 20, 475065, -0.5613800744298639, -0.2750668443000678),
        (514451710, 29, 246404926, 0.8093376471356146, -0.17870479993505958),
        (514451710, 29, 514840382, 0.8093381680410289, -0.17870469929650504),
        (522025661, 14, 8189, -0.30280616122313664, -0.24414387839248503),
        (522009277, 14, 8189, -0.3028079260967908, -0.24414410221677002),
        (1331166165, 19, 513855, -0.3339781360755576, 0.2744560987833456),
        (1331166165, 19, 513855, -0.3339781360751134, 0.2744560987832889),
        (1953884917, 12, 4093, 0.3579213010472339, 0.1882490782052817),
        (1953819381, 12, 4093, 0.3579267054052775, 0.18824795937534952),
        (513629885, 23, 3104757, -0.01812604854970098, -0.2964413148458558),
        (2007735950, 12, 2292, 0.9559479361181635, -0.1532575511959772),
        (1794960125, 12, 1863, 0.5048005702516447, 0.19210283840522416),
        (1795025661, 12, 1863, 0.5051236287870741, 0.19206043958565847),
        (738061053, 12, 1855, 0.5143933787176209, 0.20650896677515487),
        (1970596597, 12, 4090, 0.33949970912467103, 0.16799422897131294),
        (1970662133, 12, 4090, 0.3394954930222835, 0.16799512311158588),
        (2123265139, 26, 45080061, -0.6669143796034632, -0.36200931547816523),
        (1564130682, 26, 16088703, 0.7038150260509807, -0.0040586588154206205),
        (1403778900, 25, 32041199, 0.911364001309438, -0.16289369400675655),
        (2096491253, 12, 4087, 0.38039171631008756, 0.2142235153341508),
        (2096425717, 12, 4087, 0.38039484264075685, 0.21422313143525612),
        (1962732285, 12, 1855, 0.5085584315936729, 0.1975907621006564),
        (1962797821, 12, 1855, 0.5085925142975207, 0.19758610248217173),
        (1868468055, 12, 2676, -0.8963076993648265, 0.3392143685275747),
        (2113467775, 29, 418856573, 0.9244939364050073, 0.13301196944581997),
        (1575548287, 27, 16203690, 0.9284599318607971, 0.13213923695588134),
        (260994163, 26, 45080063, -0.6692340703591759, -0.36279212560029866),
        (1434369310, 19, 359028, 0.6167206577527612, 0.08963952522807174),
        (2103307005, 12, 3743, -0.6564093144274575, 0.31389940795976284),
        (2103241469, 12, 3743, -0.6564032068121507, 0.31389871358030047),
        (1375529725, 12, 1855, 0.5137179713814253, 0.20551006568767802),
        (1051676643, 22, 3620542, 1.141820909952629, -0.0909476741986737),
        (2103353159, 21, 1523390, -0.9162049626090516, 0.3425463055577726),
        (1743320895, 28, 150421151, 0.9293839958517607, 0.1355986691113236),
        (1031072501, 12, 4090, 0.33952423690119904, 0.16801964736432512),
        (738061053, 12, 1855, 0.5143837389315464, 0.20651034815191308),
        (738061053, 12, 1855, 0.5143837389315352, 0.20651034815191466),
        (1375529725, 12, 1863, 0.5135779486199237, 0.20553027649246922),
        (1342040829, 12, 1855, 0.5146101082429294, 0.20683544773600457),
        (1962797821, 12, 1855, 0.5085915407350591, 0.1975862366966876),
        (1962732285, 12, 1855, 0.5085594068542444, 0.1975906298817458),
        (2007224810, 15, 16105, 1.266909168591918, -0.030514870018136644),
        (514756423, 12, 1999, 1.086186545732086, -0.11138458024273633),
        (1969196887, 12, 3829, -0.8965139339513615, 0.34039010292515526),
        (1969131351, 12, 3829, -0.8972530826734608, 0.3404699554475759),
        (989194997, 12, 4085, 0.37473403224839796, 0.2075524495651189),
        (989129461, 12, 4085, 0.3747395749789651, 0.20755188507379918),
        (2124313715, 21, 1341355, -0.656378496863015, -0.361041792276563),
        (1976690921, 27, 112156669, -0.07495942435703268, 0.2773213524603292),
        (1962124189, 23, 3137018, 0.11006933938690414, 0.24010749490337774),
        (531233013, 29, 166258926, 0.8082277755842964, -0.18329961963232358),
        (1609164615, 12, 1963, 0.9711949636921806, 0.12641711730009958),
        (1609099079, 12, 1963, 0.9711762850872043, 0.1264213787290478),
        (1067349107, 26, 45080061, -0.6600382628047144, -0.3619677680642581),
        (989394036, 28, 246374397, 0.9202107147994627, 0.1222910671534421),
        (989394037, 28, 246374397, 0.9202110098173889, 0.12229100283337993),
        (2145974079, 28, 150421151, 0.9295316683146707, 0.1356153599814249),
        (1777049230, 12, 2287, 1.0560646851827182, 0.10233035530390351),
        (1465814871, 12, 2676, -0.896327904377295, 0.3392562041342409),
        (502855005, 27, 16021455, 0.9219032595005744, 0.1335835168317861),
        (502855007, 27, 16021455, 0.9219032237721853, 0.1335835246712142),
        (1794960125, 12, 1914, 0.5048720104775867, 0.19209347905892057),
        (1375529725, 12, 1855, 0.5137190330799188, 0.20550991023505447),
        (1442379132, 28, 246404414, 0.9239711599154682, 0.1331568876722791),
        (1442379133, 28, 246404414, 0.923971256817752, 0.1331568663476883),
        (1342040829, 12, 1855, 0.5146028215920936, 0.20683649001795634),
        (1606389619, 12, 4015, 0.39058501808479446, -0.24826534894066404),
        (2111746015, 29, 150421423, -0.9857380730116411, 0.35987700649943477),
        (1969089277, 12, 3743, -0.6563966065535586, 0.31387389829144285),
        (1969023741, 12, 3743, -0.6563861658888903, 0.3138727114057485),
        (1342040829, 12, 1863, 0.5147428347731663, 0.20681643110307577),
        (782887161, 27, 112186687, 0.807536424904269, -0.17905954746196964),
        (782887163, 27, 112186687, 0.8075374310698836, -0.17905935348874386),
        (2113467871, 29, 418856873, 0.9202938484769562, 0.13393425460093597),
        (1318012894, 24, 11523391, -0.9074475044719864, -0.38350121644060003),
        (1318012894, 24, 11523391, -0.9074475044719864, -0.38350121644060003),
        (1562189290, 20, 1039868, -0.3287335079673546, -0.24745059601354347),
        (1562189290, 20, 1039868, -0.3287335079673496, -0.24745059601354286),
        (2029906685, 12, 1991, 0.5082564891970862, 0.19683680761198122),
        (2029841149, 12, 1991, 0.507939035810807, 0.19688020756882033),
        (1342040829, 12, 1855, 0.5146098611391805, 0.2068354815512139),
        (1604220019, 26, 45080061, -0.6600461752206273, -0.36196634232830666),
        (1778182909, 12, 1863, 0.5136520265553756, 0.205644110052743),
        (1573883743, 12, 1003, -1.0708144640024637, 0.36589822379772385),
        (1573883743, 12, 1003, -1.070814463830549, 0.36589822378634884),
        (1564130682, 29, 246374375, 0.7035758129134996, -0.004527961247769561),
        (1564130682, 29, 514809831, 0.7035745782447201, -0.004530349603862403),
        (1795025661, 12, 1855, 0.504971068359955, 0.1920804640133694),
        (1795025661, 12, 1855, 0.5049710683599495, 0.1920804640133701),
        (1342040829, 12, 1855, 0.5146043265015786, 0.20683627607137398),
        (1811737341, 12, 1855, 0.5143649322415745, 0.20651323757182993),
        (2124242621, 27, 16087674, -0.01387498533227143, -0.2959606314870726),
        (1586394227, 26, 45080060, -0.666918923962479, -0.36201254778227066),
        (2145974079, 28, 150421183, 0.929530853207913, 0.13561549152414326),
        (659009375, 27, 16021455, -1.280617387742354, 0.3808632534027573),
        (1778182909, 12, 1855, 0.5137899064914248, 0.20562420927421404),
        (2121594787, 22, 3504762, 0.39068916108279583, 0.18790002798706254),
        (1341890447, 12, 1343, 0.7834006418432217, 0.1640681023116425),
        (1739021999, 16, 24572, 1.1819353935281391, -0.08742557979925737),
        (2054482677, 12, 4092, 0.3631170074302122, 0.19412379604811777),
        (2124242621, 27, 16087678, -0.013872062201044052, -0.2959603401484521),
        (522023889, 15, 26863, -0.2746452143850322, -0.240547159622678),
        (522015697, 15, 26863, -0.2746429608057722, -0.24054686974170503),
        (1342040829, 12, 1855, 0.5146120231957305, 0.20683517345616004),
        (2078864703, 28, 150421182, 0.9317260311677994, 0.13470097777200302),
        (2078864702, 28, 150421182, 0.9317261064413538, 0.1347009615952147),
        (2096752455, 12, 1967, 0.8802765669610187, 0.13705397561339003),
        (2096686919, 12, 1967, 0.8802851060504169, 0.13705228769414118),
        (1806301429, 29, 166258927, 0.8088735416252407, -0.18287965363293343),
        (1738790123, 27, 112156670, 1.2707629032370218, -0.022740542620754242),
        (1039725948, 28, 246404414, 0.9240183798641062, 0.13311763189402873),
        (1039725949, 28, 246404414, 0.9240185618028987, 0.1331175918366135),
        (1339158142, 28, 150421108, -0.0756491573477083, 0.2790272590369824),
        (1743320895, 29, 418856564, 0.9300898387584329, 0.1354476819585485),
        (1610213191, 12, 1967, 0.8824625812106102, 0.14535082167619157),
        (1777049230, 12, 2287, 1.0560663326932112, 0.10232992355326731),
        (2122223475, 12, 3710, 0.6253695771838313, 0.12701977922217259),
        (2095638343, 12, 939, 0.9672642401607338, 0.11877085980052374),
        (2095703879, 12, 939, 0.9676046041289112, 0.11869457670388237),
        (2076008377, 27, 112189086, 0.0030703177076036392, -0.29532523636923896),
        (522054397, 12, 3580, -0.09496371565535583, -0.2162645641777382),
        (521988861, 12, 3580, -0.09491701242332286, -0.21625791603992436),
        (1342040829, 12, 1855, 0.5146011633279326, 0.20683672922071789),
        (1342040829, 12, 1855, 0.5146011634078785, 0.20683672920926507),
        (1778182909, 12, 1855, 0.5137941935146046, 0.20562359384017678),
        (738061053, 12, 1855, 0.5143828313464784, 0.20651047819573223),
        (738061053, 12, 1855, 0.5143828313464613, 0.20651047819573468),
        (1025413053, 23, 3134783, -0.5363450228330691, -0.2722361056933027),
        (2096425717, 12, 4087, 0.3803961718495872, 0.21422300578637987),
        (2096491253, 12, 4087, 0.38039044450611065, 0.21422370907778815),
        (2112419199, 27, 16203691, 0.9284495233159326, 0.13213757054410527),
        (1676995317, 12, 4083, 0.38851521243281717, 0.22395379377919736),
        (1677060853, 12, 4083, 0.3885093214739558, 0.22395457408087244),
        (1789520126, 29, 514840382, 0.8089379881994953, -0.1789361267516579),
        (1342040829, 12, 1855, 0.5145998189796193, 0.20683692018976085),
        (1342040829, 12, 1855, 0.5145998189796247, 0.20683692018976005),
        (2140077178, 17, 96894, -0.7438780941631626, -0.36947420611995413),
        (1794960125, 12, 1855, 0.504941083724238, 0.1920843993115642),
        (1795025661, 12, 1855, 0.504983403255635, 0.1920788452143431),
        (1066300531, 26, 45080063, -0.6692529793339498, -0.3628010874298128),
        (1856628987, 27, 112186687, 0.80753683390941, -0.17905955385770222),
        (1856628987, 27, 112186687, 0.8075368339094124, -0.17905955385770175),
        (1962273525, 12, 4087, 0.38038368410984047, 0.21421561608936782),
        (1962207989, 12, 4087, 0.38038930947067895, 0.21421492532334527),
        (1794700410, 26, 16072425, 0.9182579557021109, 0.12270903619339923),
        (2110697439, 29, 150421422, -0.9907143716729538, 0.36024496021660296),
        (2105446259, 12, 3700, 0.6076760915805225, 0.0934484231613232),
        (2076008377, 27, 112189087, 0.003070101805167202, -0.29532525715515157),
        (1805475771, 28, 166262099, -0.01638851454061301, -0.2974968448127744),
        (2029581801, 27, 112156661, 0.9224496297865507, 0.12719298600112505),
        (2029581803, 27, 112156661, 0.9224488249626387, 0.12719315735983316),
        (1575544647, 12, 1963, 0.969385487126298, 0.12273435135860161),
        (1575610183, 12, 1963, 0.9693974538821875, 0.12273149709321513),
        (2012866375, 12, 1967, 0.8824792973370156, 0.14527622600775347),
        (2012800839, 12, 1967, 0.8824877260330692, 0.14527453617481995),
        (1051322618, 29, 246374388, 0.8087144391037208, -0.1788235808352487),
        (1810425671, 12, 939, 0.9708204525197512, 0.12604465430696937),
        (1810491207, 12, 939, 0.9711499340217459, 0.12596933285907042),
        (2140100527, 25, 11493365, -0.9241261999898192, -0.38501795287353274),
        (532582259, 12, 4009, 0.39066649210708126, -0.2482549848206491),
        (532647795, 12, 4009, 0.3906631251614864, -0.2482554368229563),
        (488607571, 12, 3817, -0.530122864231057, -0.2715232010309911),
        (1562241789, 12, 3580, -0.09472244834138939, -0.2162994745298511),
        (1562241789, 12, 3580, -0.09472244834157686, -0.21629947452987777),
        (1778182909, 12, 1855, 0.513789851744082, 0.20562422047628773),
        (1439608799, 29, 150421423, -0.9906565553643538, 0.36027107955006593),
        (2099112701, 12, 3580, -0.09471276799643917, -0.21629985617497108),
        (2099112701, 12, 3580, -0.09471276799653712, -0.21629985617498498),
        (2046683901, 12, 1855, 0.5138071187669172, 0.20562338574432504),
        (2046683901, 12, 1855, 0.5138071187669232, 0.20562338574432418),
        (2104742388, 28, 246374397, -0.07341675917460237, 0.2395484918768782),
        (514451706, 29, 246374389, 0.8087099622785275, -0.17882602338570117),
        (738061053, 12, 1855, 0.5143910636656704, 0.20650929854469383),
        (2059004158, 29, 514840383, 0.7981282223839286, -0.18101396085620122),
        (989129461, 12, 4085, 0.37474053887834274, 0.20755178576327446),
        (731811655, 21, 1392361, -0.46955773357267244, -0.34385573279640863),
        (1566372990, 26, 16072425, -0.6049799398928893, 0.3080058228915986),
        (2132667133, 12, 3580, -0.09496362501841743, -0.21626357080194084),
        (2132601597, 12, 3580, -0.09492363263765029, -0.21625787797052465),
        (1051322618, 29, 246374391, 0.8087139825847168, -0.1788237748925432),
        (1968130019, 22, 3489513, -1.1459331113833398, 0.36879711514425423),
        (1321033375, 28, 150290319, 0.010843044125472366, -0.2931605543228842),
        (1321033374, 28, 150290319, 0.010843465073267776, -0.29316050633632307),
        (2062505967, 30, 687292331, 1.1997145031737573, 0.02921930260881743),
        (1953819381, 12, 4093, 0.3579269011439454, 0.1882479028762665),
        (2099154664, 24, 16021370, -0.5391972853525931, -0.27256201884802983),
        (1979314667, 15, 29689, 0.849827733381494, 0.14860448852018066),
        (1979314667, 15, 29689, 0.8498277331623123, 0.14860448856353517),
        (1342040829, 12, 1855, 0.5146039944029842, 0.20683632359372336),
        (2111105781, 12, 3758, -0.5599050186667733, 0.32469722420869235),
        (787868405, 12, 4085, 0.37460762298829886, 0.20740363086222902),
        (787802869, 12, 4085, 0.3746119909378292, 0.20740318992463994),
        (245194429, 27, 16087674, -0.013654361628674557, -0.2959401585997529),
        (1609886453, 12, 4083, 0.38869588630042806, 0.22417244369314668),
        (1609951989, 12, 4083, 0.3886900284439694, 0.2241732196471264),
        (2138750813, 28, 246406815, 0.7034749233318637, -0.001553257077291692),
        (1375529725, 12, 1855, 0.5137185321469329, 0.20550998463073797),
        (524193651, 12, 3774, 0.4910117608483528, -0.1063394719225761),
        (1375529725, 12, 1855, 0.5137186638928329, 0.20550996561289323),
        (783935738, 29, 246374389, 0.798511290327392, -0.18079034516923587),
        (1342040829, 12, 1855, 0.5146116274932558, 0.2068352300922007),
        (805169917, 12, 1991, 0.5147416324400174, 0.2068133621472089),
        (805104381, 12, 1991, 0.5144371618495301, 0.20685697986269344),
        (1558963153, 14, 14287, 1.037183242822668, 0.10217648202430142),
        (660516702, 28, 150305396, -0.9809798662578815, 0.348130593400176),
        (2101012724, 16, 30671, 0.6648510163632454, -0.04069520789087787),
        (985262334, 28, 150421119, 0.7977537834960251, -0.18108520076546428),
        (1962581647, 12, 1343, 0.7794053101949485, 0.15579375634276824),
        (1586394227, 26, 45080061, -0.6669296182089326, -0.3620135055492349),
        (603843325, 12, 1855, 0.5144569438092976, 0.20661623492575415),
        (603843325, 12, 1855, 0.5144569438092954, 0.20661623492575448),
        (603843325, 12, 1855, 0.514461536674387, 0.20661557716272128),
        (1962797821, 12, 1855, 0.5085955894383606, 0.19758569185087377),
        (1058967505, 23, 7814783, -0.5345366680499477, -0.2720137148377903),
        (1058967537, 23, 7814783, -0.5345370591095242, -0.2720137595702252),
        (1741655903, 12, 1017, -1.0715437803788583, 0.36851209284801284),
        (1741655903, 12, 1017, -1.0715437803736196, 0.36851209284762393),
        (1473571573, 12, 3758, -0.5610971118492216, 0.32638284481432384),
        (1335784563, 26, 45080060, -0.6600692991307424, -0.36196441856977474),
        (2063135869, 27, 16203423, 0.9190856369923237, 0.12253638864068744),
        (2063135871, 27, 16203423, 0.919085528558137, 0.1225364122369188),
        (2140101880, 24, 16118763, -0.9194700680722951, -0.38463370595327856),
        (2125064443, 27, 112187199, 0.8075695972031733, -0.1790443246642545),
        (658995903, 14, 7676, -1.2231423111553072, 0.37351152627154777),
        (658995903, 14, 7676, -1.2231423111553823, 0.37351152627155604),
        (601355179, 18, 251711, -0.3815082119471217, 0.3095159089408579),
        (1778182909, 12, 1855, 0.5137827251430455, 0.20562524537543087),
        (1002266558, 28, 150421475, -0.0004879870327245036, -0.2957232047983814),
        (1058967390, 24, 11493367, -0.532511181508644, -0.271781530334379),
        (1589242111, 28, 150421114, 0.7975098177351199, -0.18097538435318972),
        (1589242110, 28, 150421114, 0.7975107502908637, -0.1809752066432002),
        (1962797821, 12, 1863, 0.5087328795211424, 0.19756692088787808),
        (1962732285, 12, 1863, 0.5084178022018229, 0.19760999669437984),
        (1778182909, 12, 1855, 0.5137905592797851, 0.20562411465551594),
        (1946020605, 12, 1855, 0.5144629255573251, 0.20663480961505887),
        (1946020605, 12, 1855, 0.5144629255573075, 0.20663480961506137),
        (1573883743, 12, 1003, -1.0708150691493277, 0.36589826517509655),
        (1573883743, 12, 1003, -1.0708150691551621, 0.3658982651754826),
        (1051711441, 23, 7815097, 1.1221141431751271, -0.0987611025623059),
        (1006280335, 12, 1343, 0.7826165177284566, 0.16381657142435516),
        (1811737341, 12, 1855, 0.5143664132492956, 0.20651302821890483),
        (1587442803, 26, 45080063, -0.6630276071699643, -0.3616554805753445),
        (1811737341, 12, 1863, 0.5142278175744267, 0.20653288571164313),
        (1589288847, 12, 1359, 0.6189576746877604, -0.2120928355519354),
        (1589354383, 12, 1359, 0.6208185572434329, -0.2117938188844794),
        (1439680488, 24, 16203391, -1.1435893386351665, 0.3697709272701258),
        (1463754723, 22, 3620479, 0.3592075977232838, -0.13834326986606232),
        (1962797821, 12, 1863, 0.5087328811808479, 0.19756692042522636),
        (1962732285, 12, 1863, 0.5084178002527175, 0.1976099967250979),
        (1565774334, 26, 16203391, -0.0978887041566357, 0.24311055071153118),
        (2104814325, 12, 4090, 0.33952481141862834, 0.16801998940342341),
        (1962732285, 12, 1855, 0.508560112300486, 0.1975905421496622),
        (1962797821, 12, 1855, 0.5085908459957713, 0.19758634039099432),
        (783935742, 29, 246404927, 0.7978744609145931, -0.18091179303917965),
        (783935742, 29, 514840383, 0.7978742181672823, -0.18091183931587446),
        (1962797821, 12, 1863, 0.508732862389833, 0.19756691339449234),
        (1962732285, 12, 1863, 0.5084178075639615, 0.19760998612531103),
        (1067700714, 15, 16105, 1.2665596055506518, -0.03172621756521646),
        (1207298805, 12, 4083, 0.38866525739172914, 0.2241428920745984),
        (1207233269, 12, 4083, 0.3886705976114881, 0.22414218463053717),
        (1855975255, 17, 120639, -0.4065149666815182, -0.3372810859718409),
        (1855975255, 17, 120639, -0.4065149666815184, -0.337281085971841),
        (2147022655, 28, 150421183, 0.9258929052128182, 0.13639113801819533),
        (2126113018, 26, 16203423, 0.7981684633999057, -0.18084695605580484),
        (2126113022, 26, 16203423, 0.7981672345997609, -0.18084719039940172),
        (1576593223, 12, 1967, 0.8816483971660866, 0.142150276730335),
        (1576658759, 12, 1967, 0.8816398207110209, 0.14215204797759465),
        (1066358703, 25, 11493365, -0.9241269408572935, -0.38501577151249894),
        (1066358695, 25, 11493365, -0.9241268616804136, -0.3850157650540806),
        (1375529725, 12, 1855, 0.5137189389964396, 0.20550992181606975),
        (246320967, 12, 1999, 1.0861840379747147, -0.11139120825644006),
        (246386503, 12, 1999, 1.0861860766569935, -0.11139053920040018),
        (1025413091, 22, 3620511, -0.5355166205675767, -0.2721411767741095),
        (1778182909, 12, 1863, 0.5136518209450261, 0.20564413732607476),
        (1318936253, 27, 16087679, -0.013690913061095576, -0.2959435224614717),
        (2145636842, 15, 16105, 1.272915021124498, -0.009648366284235476),
        (1811737341, 12, 1855, 0.5143655892163137, 0.2065131434334396),
        (2046683901, 12, 1855, 0.513807800959681, 0.20562329039776803),
        (2046683901, 12, 1855, 0.5138078009596906, 0.20562329039776664),
        (2054482677, 12, 4092, 0.36311771975549123, 0.19412348816322403),
        (1738366895, 28, 150239047, -0.015167580711861476, -0.2975329410449134),
        (1942925271, 29, 150239047, -0.9917756798462143, 0.3619011530623084),
        (603843325, 12, 1863, 0.5146001229273528, 0.20659571914089475),
        (2079909703, 12, 1967, 0.8823984364395715, 0.14494008566456856),
        (2079975239, 12, 1967, 0.8823886635266204, 0.14494204723966278),
        (1472701415, 25, 11523391, -1.278561147806035, 0.3811825244389027),
        (1875873631, 12, 1017, -1.0715516177108826, 0.36854193969441157),
        (1875873631, 12, 1017, -1.0715516177678257, 0.36854193969864213),
        (1375529725, 12, 1855, 0.5137187029116279, 0.20550996007024092),
        (1597685597, 28, 246406815, 0.7028078768244115, -0.0030744904484410864),
        (1434443439, 16, 55103, 0.5763722070028436, 0.10521488528029181),
        (1434443439, 16, 55103, 0.5763722070027975, 0.10521488528030817),
        (1878587199, 29, 150421117, 0.9252376649881116, 0.13651915391340444),
        (1878587199, 29, 418856573, 0.9252382787354715, 0.13651902351824405),
        (1476193021, 12, 1863, 0.5144106349185666, 0.20681514263606685),
        (1063119613, 12, 3743, -0.655879399636343, 0.31296236958550366),
        (2125453114, 22, 3137183, 1.122527758763166, -0.09860415975896925),
        (1795025661, 12, 1863, 0.5051234912803798, 0.1920604632620413),
        (1794960125, 12, 1863, 0.5048007150910017, 0.19210282503028459),
        (1677585149, 12, 1855, 0.5144509730441329, 0.20661708541399157),
        (1677585149, 12, 1855, 0.5144509730441454, 0.20661708541398974),
        (1610151743, 29, 150421117, 0.9252227449501657, 0.13653180024086725),
        (1476193021, 12, 1855, 0.5145506243384563, 0.20679508689950457),
        (1857904317, 23, 3104757, 0.00511569534135379, -0.2938161783375186),
        (245265523, 26, 45080062, -0.6629823772699939, -0.3616554310479991),
        (1375529725, 12, 1855, 0.513715839827032, 0.20551037336527112),
        (2059004158, 28, 150421119, 0.7977539576256, -0.1810852792822441),
        (736683847, 12, 1963, 0.9709747469190597, 0.12600916671578966),
        (1342040829, 12, 1855, 0.5145987215781593, 0.20683707740068874),
        (1342040829, 12, 1855, 0.5145987215781558, 0.20683707740068924),
        (1049581553, 23, 7815097, -0.9234800675250316, -0.3848908004848565),
        (1049581521, 23, 7815097, -0.9234800545352997, -0.38489079932630377),
        (1962797821, 12, 1855, 0.5085851945499229, 0.1975871032007699),
        (1962797821, 12, 1855, 0.5085851945474587, 0.1975871032011068),
        (1474549566, 26, 16118763, 1.2723012326194671, -0.01581401981430068),
        (1878587199, 28, 150421151, 0.9259181020565271, 0.13637451895444377),
        (738061053, 12, 1855, 0.5143937195012126, 0.20650891794468654),
        (1463754718, 24, 11523903, 0.3603775395766422, -0.13808943884275895),
        (1463754718, 24, 11523903, 0.36037753957664215, -0.13808943884275898),
        (1472701415, 25, 11523391, -1.2785611591653723, 0.3811825561288589),
        (1777658613, 12, 4087, 0.3877969184660933, 0.22308529373779812),
        (1777724149, 12, 4087, 0.3877907130586274, 0.22308612076204934),
        (513629885, 27, 16087678, -0.013815245661396174, -0.29595507917152086),
        (1811737341, 12, 1855, 0.5143692607698399, 0.2065126202057867),
        (2121596861, 23, 3135295, 0.380461136053578, 0.1902569561446514),
        (2121596861, 23, 3135295, 0.3804611360535789, 0.19025695614465118),
        (2126339773, 27, 16087678, 0.0010671761666922964, -0.29426909909618515),
        (2135403004, 25, 16203455, -1.2837056983278634, 0.38108835543468483),
        (603843325, 12, 1863, 0.5146000336638336, 0.20659573193239728),
        (1069453171, 12, 4009, 0.39066618485821736, -0.248255853164668),
        (1375529725, 12, 1855, 0.5137157133010941, 0.20551038944985883),
        (1794960125, 12, 1991, 0.5048000718671443, 0.19210290668185),
        (1795025661, 12, 1991, 0.5051241288485885, 0.19206037682228616),
        (1567871486, 26, 16203391, -0.0699864963694231, 0.23904347844835638),
        (1778248445, 12, 1855, 0.5138072419487957, 0.20562171059235762),
        (1778248445, 12, 1855, 0.5138072419487879, 0.20562171059235873),
        (2096397045, 21, 1007607, 0.4397567359762326, 0.20674441150417147),
        (1330097135, 25, 11523390, -1.282948388424852, 0.3810437105165216),
        (1330097127, 25, 11523390, -1.2829483669652018, 0.38104370457500364),
        (1674934845, 18, 96884, -0.4817802810801238, 0.31889572916583503),
        (265260895, 12, 1017, -1.0715534752741696, 0.36854753921455957),
        (265260895, 12, 1017, -1.0715534752499647, 0.368547539212761),
        (1058979773, 23, 3135295, -0.56107831369455, -0.2750341093866281),
        (1058979773, 23, 3135295, -0.56107831369455, -0.2750341093866281),
        (1403756174, 12, 2292, 0.9559636025084977, -0.15321961145730387),
        (1978985205, 12, 4087, 0.387227583319232, 0.22239627246821955),
        (1978985205, 12, 4087, 0.38722758331920165, 0.2223962724682236),
        (1962732285, 12, 1855, 0.5085625929839143, 0.19759019429511507),
        (1962797821, 12, 1855, 0.5085883556429709, 0.19758667215194395),
        (603843325, 12, 1855, 0.514469892424579, 0.20661438005865532),
        (1744763453, 18, 212905, 0.6820714643358704, 0.18129476173304257),
        (1375529725, 12, 1855, 0.5137160593392548, 0.20551034168518292),
        (782136435, 26, 45080061, -0.6629733838392026, -0.36165861414836675),
        (1058967528, 24, 16203385, -0.5350760430897717, -0.2720754055826201),
        (1811802877, 12, 1855, 0.5143823168702601, 0.2065107494589116),
        (1811802877, 12, 1855, 0.5143823168702647, 0.20651074945891093),
        (738061053, 12, 1855, 0.5143903770824744, 0.20650939686526465),
        (787018877, 28, 246404415, 0.9248746174003906, 0.12114053296402624),
        (787018877, 28, 246404415, 0.9248746174003921, 0.12114053296402585),
        (2046683901, 12, 1855, 0.5138070516162646, 0.20562339543606284),
        (2046683901, 12, 1855, 0.5138070516162201, 0.20562339543606928),
        (2142894324, 28, 246374391, 0.7938999870505404, -0.18593005854798814),
        (2096425717, 12, 4087, 0.38039544690714083, 0.21422305726422422),
        (2096491253, 12, 4087, 0.38039111210718085, 0.2142235895575386),
        (2057133757, 23, 3104757, -0.010675405857861536, -0.2957632372402122),
        (1604220019, 26, 45080063, -0.660042547740941, -0.36196601397753186),
        (2122289011, 12, 3710, 0.6253675437920235, 0.12702047849839718),
        (2122223475, 12, 3710, 0.6253696220654074, 0.12701981925422734),
        (1430228851, 12, 3774, 0.4908470899238088, -0.10659151809757543),
        (1050500797, 23, 3104757, -0.018158519617853676, -0.2964439031055647),
        (2063135866, 26, 16072425, 0.9182517621474158, 0.12271777016424802),
        (515500283, 27, 112187199, 0.7996550254387813, -0.18056480931386285),
        (527821557, 12, 4090, 0.33903098624845196, 0.16749579284710536),
        (527756021, 12, 4090, 0.3390337208357148, 0.1674952127220428),
        (738061053, 12, 1855, 0.5143932393402848, 0.20650898687175942),
        (2101337775, 16, 55103, 0.43136100818310946, -0.12195686978801977),
        (2101337775, 16, 55103, 0.4313610081831096, -0.12195686978801976),
        (1811737341, 12, 1991, 0.5142273100109968, 0.20653295841290475),
        (2113792765, 12, 1855, 0.5133107141202284, 0.20485822138466386),
        (2113792765, 12, 1855, 0.5133107140547397, 0.20485822139414725),
        (1778182909, 12, 1863, 0.5136517223257712, 0.20564415378731943),
        (2088411023, 12, 1359, 0.7446598783344264, 0.07119189911654655),
        (2088476559, 12, 1359, 0.7456401930372555, 0.07059330805252581),
        (1406054359, 29, 150239047, -0.9917766248577696, 0.36190060502056914),
        (664625071, 28, 150239047, -0.015170711009846046, -0.29753321988192916),
        (1576264663, 14, 13305, 0.13514968415751996, 0.2538338259256021),
        (1576264663, 14, 13305, 0.13514968416096562, 0.25383382592519893),
        (1559993999, 12, 1343, 0.7800538421738792, 0.15568981159948458),
        (1962273525, 12, 4087, 0.3803837892474225, 0.21421561821794563),
        (1962207989, 12, 4087, 0.38038922728880925, 0.21421495045372632),
        (1810425671, 12, 939, 0.9708196197118479, 0.1260448469190562),
        (1810491207, 12, 939, 0.9711507649134699, 0.1259691451402951),
        (1072232255, 29, 150421117, 0.9302008676922684, 0.1354719507032838),
        (1072232255, 29, 418856573, 0.930200189063755, 0.13547209592102843),
        (2099220307, 12, 3817, -0.5301214908860296, -0.2715254615404379),
        (782188093, 18, 127993, -0.2885982527781548, -0.3254450137033263),
        (782188093, 18, 127993, -0.28859825277797124, -0.32544501370330753),
        (1587371709, 23, 3104756, -0.01809803549674805, -0.296438878644169),
        (1052371199, 27, 16203391, 0.7968005222118411, -0.18110789319250017),
        (977178483, 12, 3743, 0.4753222256882198, -0.1303526702775911),
        (1476193021, 12, 1863, 0.5144107930863608, 0.20681511997623298),
        (1564130682, 26, 16088637, 0.7038152000878571, -0.004058454325540668),
        (488499965, 12, 3580, -0.09474056101104442, -0.21630286802629614),
        (1853156085, 12, 4092, 0.3632054782426837, 0.1942234995517953),
        (1853156085, 12, 4092, 0.36320547823885335, 0.19422349955268756),
        (1953884917, 12, 4093, 0.35792137117043404, 0.18824903511648003),
        (1953819381, 12, 4093, 0.35792659237166335, 0.1882479542043967),
        (1339913169, 15, 26863, -0.7344713163894186, 0.3415788151076254),
        (1050500797, 27, 16087678, -0.013863373349582033, -0.2959595314986993),
        (779384747, 18, 253436, 0.39957052583619157, 0.18582814459683544),
        (779384747, 18, 253436, 0.3995705258361959, 0.18582814459683447),
        (712895229, 12, 1343, 0.4869147707854047, 0.1651190342276574),
        (712895229, 12, 1343, 0.48691477078538886, 0.16511903422766133),
        (2079909703, 12, 1967, 0.8823972380990804, 0.14494024212966944),
        (2141109598, 15, 24567, -0.4923387053887146, -0.34643266355692776),
        (2096425717, 12, 4087, 0.3803945762651063, 0.2142232236543958),
        (1341516533, 12, 4083, 0.38868652988205016, 0.2241697335882166),
        (1341450997, 12, 4083, 0.3886935024156804, 0.2241688099767751),
        (1567943413, 12, 4090, 0.3395231435857654, 0.16801875097837138),
        (1946020605, 12, 1855, 0.5144622080532771, 0.20663491017753902),
        (1946020605, 12, 1855, 0.5144622080532513, 0.2066349101775427),
        (1794019143, 12, 1914, 1.1433450773604201, 0.058317933945318284),
        (1340667711, 28, 150421134, 0.929511090773215, 0.1356127357029394),
        (1953819381, 12, 4093, 0.3579259037807831, 0.18824799443437815),
        (1953884917, 12, 4093, 0.35792190607570873, 0.18824882205377666),
        (1778182909, 12, 1855, 0.5137950271395508, 0.20562346982396035),
        (2045306695, 12, 1963, 0.9700963699868841, 0.1241965030829341),
        (2045372231, 12, 1963, 0.9701115728909446, 0.1241929553053566),
        (2144309087, 12, 1017, -1.0715570306213063, 0.3685587929231726),
        (2144309087, 12, 1017, -1.0715570306203352, 0.36855879292310045),
        (603843325, 12, 1855, 0.5144648209996205, 0.20661510667907423),
        (1607725546, 15, 16271, -0.23766382699072555, 0.29575750651161054),
        (2124320595, 12, 3983, -0.46637476649561105, -0.34312023752582166),
        (2125064443, 27, 112187199, 0.8075695051156427, -0.1790443154601501),
        (1856986813, 23, 3104757, 1.1456974588062143, -0.08933138923048567),
        (2102308687, 29, 150290319, -0.9893409256200149, 0.3504353797370628),
        (1051154343, 30, 955596687, 1.1681178945895476, -0.07904163859436125),
        (2121657077, 12, 4092, 0.36322301379196786, 0.19425071930743357),
        (2121591541, 12, 4092, 0.36322727649823716, 0.19424972545651545),
        (1811737341, 12, 1863, 0.5142276877570423, 0.20653290419683584),
        (1052371198, 26, 16203423, 0.7981676108097383, -0.18084737908832538),
        (2104742388, 25, 16203423, -0.07275035163493208, 0.23945069763607407),
        (1196926883, 22, 3489679, -0.3044045309823786, 0.27067385450263703),
        (492740495, 20, 343951, -0.9137853261649268, 0.34228409282863176),
        (2110697439, 29, 150421419, -0.9907142689289041, 0.36024493842405525),
        (2099154759, 21, 1392361, -0.5333229036896742, -0.27189165358668904),
        (2099154887, 21, 1392361, -0.5333232514920827, -0.2718916933316343),
        (2099112701, 12, 3580, -0.09472219218977454, -0.2163011952639908),
        (2099112701, 12, 3580, -0.09472219218991852, -0.21630119526401126),
        (1794960125, 12, 1855, 0.5049462784494436, 0.1920837231022412),
        (1795025661, 12, 1855, 0.5049782174083535, 0.19207953137102257),
        (1044094863, 12, 1343, 0.684651748200635, -0.07149704933795648),
        (738061053, 12, 1855, 0.5143937468248375, 0.2065089143338935),
        (1875343933, 18, 96894, -1.2315709753842679, 0.37959606952263075),
        (1875344957, 18, 96894, -1.2315713277140268, 0.37959609058539123),
        (1562349395, 12, 3817, -0.5301257488084143, -0.2715204197728908),
        (1562241789, 12, 3580, -0.0947294527150289, -0.21630047073122263),
        (1562241789, 12, 3580, -0.09472945271503146, -0.216300470731223),
        (1318012756, 25, 32041199, -0.908112462074751, -0.38356012810380913),
        (1403778545, 23, 7632847, 0.9127856357798817, -0.1625951929997702),
        (1433791221, 12, 4090, 0.3394959202283147, 0.16799582931052856),
        (1433725685, 12, 4090, 0.3395005214610512, 0.16799485349593413),
        (1962273525, 12, 4087, 0.3803840264288675, 0.21421559950336996),
        (1962207989, 12, 4087, 0.38038900599098896, 0.21421498803805464),
        (1072232255, 29, 150421108, 0.9302010479763931, 0.13547191236723927),
        (1072232255, 29, 418856564, 0.9302000099815512, 0.13547213448474074),
        (501802823, 12, 939, 0.9692239119981991, 0.12277041241035859),
        (501868359, 12, 939, 0.9695564655236472, 0.12269108847895131),
        (659009374, 24, 11493372, -1.2806777725955576, 0.3808810382536311),
        (659009358, 24, 11493372, -1.2806780047207726, 0.38088110769564804),
        (1375529725, 12, 1863, 0.5135782658414522, 0.2055302306968614),
        (1857017329, 23, 7632847, 1.1231950540625426, -0.09836767580326962),
        (1566550947, 22, 3438543, -0.8645616176332569, 0.3369585119411795),
        (1778182909, 12, 1863, 0.5136521180171092, 0.20564409486151286),
        (1961420615, 12, 1963, 0.9674131740583252, 0.11871074653660287),
        (1778182909, 12, 1863, 0.5136518934700403, 0.20564412693237166),
        (1342040829, 12, 1855, 0.5146004091001252, 0.2068368356175311),
        (1342040829, 12, 1855, 0.5146004091001365, 0.20683683561752947),
        (1051710379, 18, 221171, 1.1216435061140864, -0.09893856022437549),
        (1051711403, 18, 221171, 1.1216435973740926, -0.0989385258114397),
        (2029581801, 27, 112156661, 0.9224493957482564, 0.12719304177177368),
        (2029581803, 27, 112156661, 0.9224490309151896, 0.12719311945003206),
        (782887166, 26, 16203423, 0.809014873407545, -0.17877428248596247),
        (782887162, 26, 16203423, 0.8090143248238759, -0.17877438842812635),
    )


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
