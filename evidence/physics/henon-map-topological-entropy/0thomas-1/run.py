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
        if not alive.all():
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
            l, h, ok = inv(A0[k] + mu[k], A1[k] + mu[k])
            mu[k - 1] = np.where(ok & (np.maximum(np.abs(l), np.abs(h)) * b < 0.35), b * (l + h) / 2, 0)
            G[k] = dist(b * l, b * h, mu[k - 1]), dist(l, h, 0), ok
        for k in range(1, n - 1):
            l, h, ok = inv(A0[k] - b * s[k], A1[k] - b * s[k])
            s[k + 1] = np.where(ok & (np.maximum(np.abs(l), np.abs(h)) < 1.2), -(l + h) / 2, 0)
            R[k] = dist(-h, -l, s[k + 1]), dist(l, h, 0), ok
        tau, sig = np.zeros_like(c), np.zeros_like(c)
        tau[:-1] = up(v[1:] + np.abs(mu[:-1]) * v[:-1])
        sig[1:] = up(v[:-1] + np.abs(s[1:]) * v[1:])
        d0, d1 = A0 + mu - b * s - PAD, A1 + mu - b * s + PAD
        dm = np.maximum(d0, -d1)                                              # |2a mid + mu - b s| >= dm
        for _ in range(sweeps):
            for k in range(n - 3, 0, -1):
                coeff, scale, ok = G[k + 1]
                t = up(coeff * v[k] + (tau[k + 1] + e[k + 1]) * scale)
                tau[k] = np.minimum(tau[k], np.where(ok, t, np.inf))
            for k in range(2, n - 1):
                coeff, scale, ok = R[k - 1]
                t = up(coeff * v[k] + (b * sig[k - 1] + e[k - 1]) * scale)
                sig[k] = np.minimum(sig[k], np.where(ok, t, np.inf))
            for k in range(1, n - 1):
                ok = dm[k] > 1e-4
                t = up((tau[k] + b * sig[k] + e[k]) / np.where(ok, dm[k], 1))
                v[k] = np.minimum(v[k], np.where(ok, t, np.inf))
        L, H = np.maximum(L, c - v - PAD), np.minimum(H, c + v + PAD)
        bad = (L > H).any(0)                                                  # no orbit has this word
        alive &= ~bad
        L, H = np.where(bad, 0, L), np.where(bad, 1, H)
    return W[alive], L.T[alive], H.T[alive]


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
        for _ in range(14 if cold else 2):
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

    def factors(self,v,forward,real=False):
        """Bounds for one direction. For real differences, reuse the
        coefficients for every sweep, before multiplication by the widths.
        For the complex comparison, only eliminate at ordinary neighbors.
        """
        u = self.V if forward else self.UV
        count = self.cu if forward else self.cv
        shift = self.mu if forward else -b * self.s
        scale = 0 if real else a * v
        lo = 2*a*self.I0 + shift - scale
        hi = 2*a*self.I1 + shift + scale
        l, h, good = inv(lo, hi)
        del lo, hi, scale, shift
        if forward:
            k = dist((b*l)[u], (b*h)[u], self.muU)
        else:
            k = dist((-h)[u], (-l)[u], self.sV)
        d = dist(l, h, 0)
        del l, h
        if real:
            return k, d, good[u]
        k *= np.repeat(v, count)
        slope = self.mu if forward else self.s
        trivial = up(v[u] + np.repeat(np.abs(slope)*v, count))
        return k, d, (good & ~self.crit)[u], trivial

    def compare(self, v, t, forward):
        """The forward and backward estimates are independent for fixed v."""
        k, d, good, trivial = self.factors(v, forward)
        for _ in range(48):
            if forward:
                z = up(k + (t*d)[self.V])
                z[~good] = np.inf
                np.minimum(z, trivial, out=z)
                np.minimum(t, self.maxU(z), out=t)
            else:
                z = up(k + (b*t*d)[self.UV])
                z[~good] = np.inf
                np.minimum(z, trivial, out=z)
                np.minimum(t, self.maxV(z), out=t)
            del z
        return t

    def real_diameter(self, rounds=38):
        """Bounds for coordinate differences of two real orbits on one walk.

        For real midpoints the choices in factors() do not depend on w.
        The arrays kt and ks give the per-edge coefficients, before
        multiplication by the actual width. Reuse them in all sweeps.
        """
        w = up(self.I1 - self.I0)
        tau, sig = self.start(w)
        kt, dt, okt = self.factors(w, True, real=True)
        ks, ds, oks = self.factors(w, False, real=True)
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

    # Real diameters above are rigorous. Search for complex radii and slopes is heuristic.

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
        """Compute real bounds first. For the complex comparison, push v up until the inequalities of verify() hold. As in #324848 and
        #327094 (stop early after adding a critical state; stop when no value moves by 1e-9), but tau, sigma
        start each round from the values of the previous round, and once few states change, a sweep recomputes only the
        states judged to have changed and their neighbours."""
        N, slack = self.N, 1.0005
        self.choose_slopes(np.zeros(N, bool))
        # These initial slopes have no further role in the complex test.
        # Check their ranges, then keep the real difference bounds for
        # verification even if subsequent searches change the slopes.
        assert (np.abs(self.mu) <= 1.2).all() and (np.abs(self.s) <= 1.2).all()
        assert np.isfinite(self.alpha).all()
        self.width = self.real_diameter(20)
        v = self.width * slack + 1e-09
        tau, sig = np.zeros(N), np.zeros(N)
        for outer in range(400):
            changed, crit_acc, C = False, self.crit.copy(), None
            for inner in range(400):
                if C is None or len(C) > int(N * 0.125):                             # full sweep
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
                moved = (dv > 2e-12) | (dt > 2e-12) | (ds > 2e-12)
                if isinstance(A, slice):
                    C, v, tau, sig = np.flatnonzero(moved), nv, nt, ns
                else:
                    C = A[moved]
                    v[A], tau[A], sig[A] = nv, nt, ns
                del tA, sA, vA, nt, ns, al, ze, T, disc, r, nv, dv, dt, ds, moved
                if (changed and inner >= 3) or step < 1e-09:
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
        w = self.width
        tau, sig = self.start(v)
        tau = self.compare(v, tau, True)
        sig = self.compare(v, sig, False)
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
    for _ in range(111):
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
    # Floating ratios only select candidates. Check the maximum
    # against every row using unbounded integers in bounded batches.
    r = Y / X
    cand = np.flatnonzero(r >= r.max() * (1 - 1e-9))
    lam = max(Fraction(int(Y[i]), int(X[i])) for i in cand)
    for i in range(0, N, 262144):
        j = slice(i, i + 262144)
        rows = X[j].tolist(), Y[j].tolist()
        assert all(y*lam.denominator <= x*lam.numerator for x, y in zip(*rows))
        del rows
    return lam


# ---------------------------------------------------------------------------------------------------------------------
# Step 2b. Local refinement near the fold (README U3 and U4).

def focus(tag, lo, hi, c, sweeps=1, out=None):
    """Project both tails onto x_c, solve a quadratic inclusion, then back-substitute. out: table for quadratic()"""
    n = lo.shape[1]
    L, H = lo.T.copy(), hi.T.copy()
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
        if not ok.all():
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
        # Queue deletions. Begin with all impossible vertices and
        # vertices of zero degree in the chosen direction. A vertex
        # is removed when its last possible continuation disappears.
        assert self.n < 2**31 and len(self.U) < 2**31

        def trim(u, v):
            # Process one layer before sorting any edges.
            degree = np.bincount(u[ok[v]], minlength=self.n).astype(np.int32)
            degree[~ok] = 0
            gone = np.flatnonzero(ok & (degree == 0))
            if not len(gone):
                return
            size = np.bincount(v, minlength=self.n).astype(np.int32)
            start = np.cumsum(size, dtype=np.int32) - size
            order = np.argsort(v.astype(np.int32), kind="stable")
            parent = u[order]
            del order
            while len(gone):
                ok[gone] = False
                count = size[gone]
                k = start[gone] - (np.cumsum(count) - count)
                pred = parent[np.repeat(k, count) + np.arange(count.sum())]
                np.subtract.at(degree, pred, 1)
                gone = np.unique(pred[degree[pred] == 0])

        trim(self.U, self.V)
        trim(self.V, self.U)
        e = ok[self.U] & ok[self.V]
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
    sub, l, h = contract_boxes(row[valid], l[valid], h[valid], c, 1)
    L, H = np.full_like(lo, np.inf), np.full_like(hi, -np.inf)
    np.minimum.at(L, sub, l)
    np.maximum.at(H, sub, h)
    keep = (L <= H).all(axis=1)
    return tag[keep], L[keep], H[keep]


def tighten_paths(g, x, c, future, parts=0, repeats=2):
    """Intersect the projection with all overlapping base boxes. Contract and discard empty rows."""
    L, H = projections(g, x, c, future)
    # First five fields are heuristics only. The last two store rigorous bounds.
    out = np.full((7, len(x)), np.nan)
    out[5], out[6] = np.inf, -np.inf
    block = 1090 if parts else WBLOCK
    for i in range(0, len(x), block):
        s = x[i:i + block]
        lo, hi = L[i:i + block], H[i:i + block]
        left, right, c0 = joint_boxes(g, s)
        a0, a1 = min(c0, c), min(left.shape[1] - c0, lo.shape[1] - c)
        sl, sl0 = slice(c - a0, c + a1), slice(c0 - a0, c0 + a1)
        lo[:, sl] = np.maximum(lo[:, sl], left[:, sl0])
        hi[:, sl] = np.minimum(hi[:, sl], right[:, sl0])
        t = np.flatnonzero((lo <= hi).all(1))
        tag, lo, hi = contract_boxes(i + t, lo[t], hi[t], c, repeats, out=out)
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


def priority(g, x, estimate, rounds=66):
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
    _, _, share = g.weights(1 + guess, np.ones(g.n), np.ones(g.n), rounds)
    return loss, share[x]


def focus_cuts(g, lower=1e-7, upper=0.003):
    """Select rows near shared cuts or inside the central cell."""
    last = g.word[:, NOW-1]
    lo, hi = CELL[last, 1].T
    dist = np.minimum.reduce([abs(g.L0-lo), abs(g.L0-hi), abs(g.L1-lo), abs(g.L1-hi)])
    width = g.L1 - g.L0
    boundary = (dist < 1e-8) & (width > 1e-11) & (width < 0.0005)
    central = (g.word[:, NOW] == 1) & (width > lower) & (width < upper)
    return np.flatnonzero(boundary | central)


def path_refinement(g):
    # All later copies refer to the unchanged table of words.
    assert g.n < 2**31
    g.word = WordRows(g.word, np.arange(g.n, dtype=np.int32))
    for col in (g.S, g.R, g.F):
        assert (col >= 0).all() and (col < 2**31).all()
    g.S, g.R, g.F = (col.astype(np.int32) for col in (g.S, g.R, g.F))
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
    for stage in range(3):
        if stage == 0:
            x = near_cuts(g, 0.001, 0.00005)
            threshold, gap, steps, future_bins, past_bins, factor = 4e-14, 4e-14, 6, 6, 4, 0.65
        elif stage == 1:
            x = focus_cuts(g)
            threshold, gap, steps, future_bins, past_bins, factor = 1.33e-15, 5.1e-15, 5, 3, 3, 0.72
        else:
            # The previous refinements made some paths impossible.
            # Reconsider the remaining ambiguity, starting in the past.
            x = focus_cuts(g, 1e-07, 0.05)
            threshold, gap, steps, future_bins, past_bins, factor = 1.12e-14, 1.37e-14, 6, 4, 4, 0.72
        repeats = 2 if stage == 2 else 2
        g, x, estimate, _ = tighten_paths(g, x, 22, 52, repeats=repeats)
        loss, share = priority(g, x, estimate, 108 if stage == 2 else 66)
        take = loss*share > threshold
        x, estimate, share = x[take], estimate[:, take], share[take]
        if stage == 1:
            g, x, estimate, keep = tighten_paths(g, x, 22, 52, parts=4)
            share = share[keep]
        for k in range(steps):
            backward = (k % 2 == 0) if stage == 2 else (k % 2 == 1)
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
            g, x, parent, degree = split_arcs(g, x[take], backward, bins, 56 if stage == 2 else 46, True, launch)
            g, x, estimate, keep = tighten_paths(g, x, 22, 52, repeats=repeats)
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
    DEPTH_C, FR = 34, 0.001                      # copies: number of generations, smallest part of a strip that is kept
    K_BASE, K_COPY = 8, 32                     # pieces per covering test
    CH = 32768                                  # chunk length for array work (fast temporaries)
    NPOW = 144                                 # power iterations for the Collatz-Wielandt vector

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
        def sparse(t, ids):
            px = cx[ids] + t[ids]*ux[ids]
            py = cy[ids] + t[ids]*uy[ids]
            ok = (gam(px, py) > extra[0, ids]) == fbits[0, ids]
            with np.errstate(all='ignore'):
                for k in range(1, len(fbits)):
                    px, py = Hf(px, py)
                    ok &= (px > coefficient[k, ids]*py + offset[k, ids]) == fbits[k, ids]
            return ok
        m0 = match(np.zeros(W)); res = []
        for sign in (-1, 1):
            t_in = np.zeros(W); t_out = np.full(W, np.nan); active = m0.copy()
            for it in range(60):
                t2 = t_in + sign*1e-5*(2.0**it)
                if it >= 2 and active.sum() < 0.18*W:
                    ids = np.flatnonzero(active)
                    ok = np.zeros(W, bool)
                    ok[ids] = sparse(t2, ids)
                else:
                    ok = match(t2)
                newout = active & ~ok; t_out[newout] = t2[newout]; active &= ok; t_in[active] = t2[active]
                if not active.any(): break
            for it in range(steps):
                tm = (t_in + t_out)/2; ok = match(tm)
                t_in = np.where(ok, tm, t_in); t_out = np.where(ok, t_out, tm)
            res.append(t_in)
        return m0, res[0], res[1]

    def extents(cx, cy, ux, uy, fbits, steps=NBIS):
        CH = 16384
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
        # Trial strip endpoints suggested by running the same search once
        # without this list. Each window is only a proposal. Side and
        # crossing tests on the final geometry still apply without exception.
        for word, low, high in (
            (245194431, -0.003164454913527387, 0.004088366581416444),
            (247291583, -0.004169517387048863, 0.0030719109809507596),
            (521988335, -0.0036822228714630738, 0.005255447190764827),
            (524085487, -0.0052374945012334875, 0.0036629776411970572),
            (530407342, -0.001520533275406244, 0.0024322198714694294),
            (532504494, -0.002427271895467567, 0.0015238013260815315),
            (714956477, -0.0017745315540611433, 0.0028511037972590385),
            (717053629, -0.002853267384842475, 0.001768616767719539),
            (782065343, -0.0032937442251452604, 0.003820947884710185),
            (784162495, -0.003918488969066916, 0.0031863877680778484),
            (983391933, -0.001977421349400605, 0.002335683665096438),
            (985489085, -0.002342253700823112, 0.0019692947817463195),
            (1000169405, -0.0012648740174250048, 0.002167458198205937),
            (1002266557, -0.0021854202142200614, 0.0012428471867054164),
            (1031000529, -0.0029458344845393787, 0.001457587596521976),
            (1052597951, -0.00456176827515749, 0.002886914280962475),
            (1058859247, -0.00366987433846955, 0.005299626425688218),
            (1060956399, -0.005283543736957198, 0.0036484614496427245),
            (1067278254, -0.0015722885241444605, 0.002301785765342986),
            (1069375406, -0.0023019012351329104, 0.0015708900353212857),
            (1318936255, -0.0031183983881867368, 0.004172956490715795),
            (1374809073, -0.000579922538149367, 0.00039488978956844404),
            (1587371711, -0.0030095862282869777, 0.004364756129723376),
            (1595730159, -0.003714044434093354, 0.005200554664039918),
            (1597827311, -0.005183257919926339, 0.0036946217032787928),
            (1604149166, -0.0014664907138654886, 0.0025489631033778896),
            (1606246318, -0.002537869159291722, 0.0014724764713176825),
            (1671258043, -0.0014505892845412553, 0.0014510900787578491),
            (1673355195, -0.0014577431016090064, 0.001433081277013552),
            (1788698301, -0.001765910817440038, 0.002871379335631556),
            (1790795453, -0.0028719455942760406, 0.0017600439590857214),
            (1855807167, -0.003297978807967887, 0.0038125491864973624),
            (1857904319, -0.0039108556782031815, 0.003189719992386726),
            (2057133757, -0.0019988212654597905, 0.002297592266818106),
            (2059230909, -0.0023053449168479886, 0.001990768728738021),
            (2073911229, -0.0012565709174423216, 0.002215265647858118),
            (2076008381, -0.0022296302416132487, 0.001235487549361628),
            (2132601071, -0.003658491888689932, 0.005328189023432547),
            (2134698223, -0.005311649206936393, 0.003637574089062838),
            (2141020078, -0.001587873958223823, 0.0022752061608989774),
            (2143117230, -0.002269973100714923, 0.0015879274020162888),
        ):
            i = np.searchsorted(words, word)
            if i < W and words[i] == word:
                caplo[i], caphi[i] = low, high
                if high <= low:
                    dead[i] = True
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
        cap, limit = 256, 2940000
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
            x = sorted(set(ids))
            if len(x) > cap:
                del x[cap:]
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

        # A separate table retains physical choices, including
        # keys not yet encountered in the symbolic exploration.
        # Mark keys with multiple targets by -2. Use a typed view for
        # direct access to the other targets and the -1 empty marker.
        phys = table.copy()
        phys[np.fromiter(multi, dtype=np.int64)] = -2
        table[base*2:] = -1
        for k in np.flatnonzero(phys[:base*2] >= base).tolist():
            singleton(int(phys[k]))
        for k, ids in multi.items():
            if k < base*2:
                table[k] = make_state(ids)

        phys = memoryview(phys)
        extra = np.full((limit, 2), -1, np.int32)
        i = 0
        while single or i < len(pending):
            while single:
                chart = single.pop()
                for k in (2*chart, 2*chart + 1):
                    j = phys[k]
                    table[k] = make_state(multi[k]) if j == -2 else singleton(j)
            if i == len(pending):
                break
            packed = pending[i]
            charts = struct.unpack(f'={len(packed)//4}I', packed)
            for bit in (0, 1):
                ids = []
                for chart in charts:
                    k = 2*chart + bit
                    j = phys[k]
                    if j >= 0:
                        ids.append(j)
                    elif j == -2:
                        ids.extend(multi[k])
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
            parent = u.astype(np.int32, copy=False)[np.argsort(v, kind='stable')]
            size = np.bincount(v, minlength=n).astype(np.int32)
            start = np.cumsum(size, dtype=np.int32) - size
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
        ids = np.cumsum(live, dtype=np.int32)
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
    if words.dtype != np.int64 or src.dtype != np.int32 or dst.dtype != np.int32:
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
    for k in range(0, len(src), 2**18):
        j = slice(k, k + 2**18)
        if not np.array_equal(words[dst[j]] >> 1, words[src[j]] & mask):
            raise SystemExit('FAIL: an edge is not a shift')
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
    hsh.update(np.ascontiguousarray(words, dtype='<i8'))
    for key in KEYS:
        hsh.update(np.ascontiguousarray(P[key], dtype='<f8'))
    for array in (src, dst):
        for k in range(0, len(array), 2**18):
            hsh.update(np.ascontiguousarray(array[k:k + 2**18], dtype='<i8'))
    del array
    digest = hsh.hexdigest()[:32]

    # 3. Build the graph of nonempty sets using only verified edges.
    del P, sym, ok, hsh
    assert nset < 2**30
    src, dst, total = subset_graph(words, src, dst, nbase)
    del words
    src, dst, live = prune(total, src, dst)
    src, dst = src.astype(np.int64), dst.astype(np.int64)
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
        v = w/w.max()
    if not np.all(np.isfinite(v)): raise SystemExit('FAIL: power iteration')
    w = np.bincount(src, weights=v[dst], minlength=nset)
    q = 10**13
    p = int(float((w*v).sum()/(v*v).sum())*(1 - 1e-14)*q)       # Rayleigh quotient of the approximate eigenvector, a little less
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
    to the last. The following two-column lines are base 36 integers for (x, y)
    multiplied by 10**14 and rounded to the nearest integer.
    """
    lines = """26 310 6
193VM1Q6UE -LFE9CN1C
-NQ0KJNGB9 -CUYQUFJLI
OY4SL0BYV -56I33YVR
-19DCSEJ5FI DJ68AYW4Q
18ZY4TQ35Y -SOFXV9D3
-NN3CV0BU5 -CTYRK9Z8G
-NN2X2O41W -CTYOIJG2L
-NQ0HY7PBI -CUYT64QQF
-NN1GYQFA6 -CTYGQ06QN
P0IMAH2YW 9T7M30T
OY4UZKIUF -56DAGGSK
-NPZVSASOQ -CUYGB8903
-NN26XUIJJ -CTYJESRA0
-Z54I1F379 CUJTCU8RJ
193GQ3QF4S -KY6M3CPH
193GQ49AOQ -KY6IOCQK
-NN3WJL4I7 -CTZ08ZZZ9
-NQ0RA7X8A -CUYTHT6GB
-NN5VA71K9 -CTZDLBD1M
OY4T2W5GU -56GVTB24
-NN2C91A5V -CTYJKW7HC
-NPZMYSWM4 -CUY7GVC3K
-NN2NK8QY0 -CTYKYTKNH
OY4X0T80X -56911UOB
-2NBRVKZFF 9VFSILF7I
-NEBFLDAC8 -CTW7S4E09
OY4UBPHRE -56EMCC0J
-NI4F34OPY -CTI7VMI1A
-NE9XM6W6W -CTWHLMXIB
-NE9I83TW9 -CTWJY6YME
-NN5VFP38Z -CTZDFQ0FZ
-NEA2YRPY1 -CTWM53E77
-NE9PQNZQP -CTWKVW7LX
-NN2H1BKM4 -CTYMTRM5Q
-39GOLOGD6 8L5J90KAA
SODMQRWEN -6C4S43M2C
SODKXWVHQ -6C4SGMJUK
1913OGWM9L -V32660L5
-NQ0JB2WCQ -CUYP60UC4
-NN3CRWYM0 -CTYWQ2LL5
-NN4KVTZA5 -CTZ0SUDX3
-NEA880KG3 -CTWIJ3JHO
-NI3R68YSY -CTI5RFQK8
-NQ06SMYVI -CUYFUGFXA
-NE9QLZYTZ -CTWKIC5CQ
-NN1TYSRMG -CTYMKEMIB
-NQ122FGPF -CUYUO0R45
WJS6RT6OZ 4CL6B6TQK
-NEB5XTL2Q -CTWEYX0PD
-NI32FUE9W -CTI81JOHQ
-3GWY0PCTS 8M8CEHVHT
SAJCPI17B -6ERZSTWEK
SAJAOCADK -6ES06S6H0
-NI0ZMZ0UV -CTI7YLIXS
193KPMELTN -K6HHWQ9I
-2HB4VAL3I 8H1I7IJ8K
-NI0KRIZAO -CTID840J9
WJRWJ28YE 4CLKR6R8P
OY4TNTDUA -56FXW3XM
SAJBAQMXA -6ES0I0LSX
SODMOQXN6 -6C4RZ747O
SODLS34NO -6C4S5I6RH
27 310 6
WI2HA26 -AFKQNFWWW
-HKMP3K4H -AHNSPE5AW
SQ4FK9PR3 -6BSD4NGJX
-HPF9I6F4 -AHO8UILCH
SCGLXI1TM -6EF6L5IGP
SCGKM9B9W -6EF6U6EP4
-2NNMG7O8G 9TVYYUO1I
WWSDU3PIV 4OMBG9RX6
SCFHI1V4V -6EEZW0Q5F
WRI91AM1M 4PSDQ9ZFF
WRI8BD0MD 4PSDVZMPD
14O9FAFL -AFJNGJM5K
SCFSD14CO -6EF2AQX59
1CILDTRZ -AFILPORGX
APEVH3FF -AEGDIZM85
-HPBM582S -AHO8FD0DA
SCFUJSB4M -6EF1VYJFD
SCFWX5F17 -6EF1FNH1R
SMIJYSKJ4 -6CHI66IYS
18H4RW46 -AFJ56VKG0
17O8NOMD6H -RMFTXCPT
SCFSEHDUA -6EF28F2ZN
WRI549D1T 4PSG8YKUZ
WTO7NF5T9 4HCAE94EQ
WTO9TTI26 4HC9XGVS2
1906YUD7MF -WJBX5QQF
1906YUI347 -WJBWUNVG
-HKV1GK2U -AHNTM1R21
-2MDOL4UCC 9TQD0C5B4
-2SGRFTG21 9UDTFL78Q
SMII9MSGW -6CHIJMZOB
SMIQT2CBK -6CHEQ1FKQ
-HH01XNEV -AHNGOHJEO
191Q5U5BLG -SMD62ZS9
WWSUZ4P40 4OME4ZTGK
-2NNL6L4DZ 9TVYTAWNL
WOFNFSBXL 4QGQPOTWR
WOFNDNR43 4QGQQ5MSX
SMHPLQP17 -6CHVR4YMT
SMHR9N99O -6CHVFL7KA
-HPEOSW2Z -AHO8RUMXV
-19E6R0T5UJ DI0M6QX6C
191M1I8V06 -T0OP6YIJ
3X1QSEIW -AGV1Y2DVG
WWSDRFKND 4OMBDS4AZ
SMHQA3C2L -6CHVRIO4Q
WP4PPCGEG 4IB686PBJ
-HF9TFQ5V -AHNAWY4UF
WKU7FD0XY 4CD8TLS0C
SMJ8GQFZX -6CH6KT81L
-HMNW21KS -AHNZLA3J4
1D0WWW0T -AFIJADOC3
SCFN7KE86 -6EF16JIGQ
S8SIDTBLS -6F3ZCCQQA
-HOVHGDRI -AHO6YCZAM
SMJ8B92H8 -6CH6K9HUN
WP4Q1LVSV 4IB65XG6J
29 310 6
S98ADV1HA -6F13H07HS
WY24R4X8B 4OC5PGEL0
WY24NOSD3 4OC5Q7Z9R
WLJ8AY06X 4C7SVXR5Z
WSO38OEQL 4U887EMW5
WSRJNN467 4U5CBHO57
WWK2MKPCJ 4OO5L3OV6
S64EUSUDY -6L2QKG0DH
SO7GHM5RS -6HD5TAGEM
SNYP77UQW -6C7NWAAMT
SA56KYRJH -6EUPBRDLG
SNDYPH3CR -6HWD8D4BX
SAHI5D682 -6EZO04GCO
WZ0VAOMQV 4SVI1WUNC
WZ0TZ4YEC 4SVIC34LK
OZ51C8NO5 YM9RH82
WZ0O6CS8R 4SVGK0045
WWKC9SGSD 4OO6SMACJ
WWKCMHJGY 4OO6PSYD3
SA56H7WRY -6EUP37QKG
SA56YF3HN -6EUOZXP0S
WYSNBSWQL 4STPT8791
WYVRKL212 4SUDHCJC2
WYVR7KKK0 4SUDK4SW8
-YPFLQR9SS CDQE6X6U0
-YPFMN8QL9 CDQEAFCBL
S60WC3HEQ -6L0MG5OV4
WZ0OD8Q8G 4SVGIMA54
SO9JMGZKJ -6CCIY6L1W
SAYCJMGVX -6EP4VAWL9
SA56IG8VE -6EUP2ZAA9
SA56X6QFS -6EUP065HJ
SO9JMF0J6 -6CCIYOLUI
-Z2HOWQRMJ CF6REXEEU
-Z2HPW7YB0 CF6RIRG3Z
-26U1FWVW -AHJMWNKSL
WY23IGLV8 4SP9ZPN9H
WWKM4PBBW 4OO7YFYOM
WWKLTKCMA 4OO80WUQX
-YXW6J4A4M CR8IQW2CF
-Z5HS5SQIV CRST0CJD4
SNDDJYM4F -6HWQJKUU7
-O2V821OUZ -CW405EU5J
SO9KYC70R -6CCI9F4WM
WXXV9XW6A 4Q7L1P5A8
WPZ6HR9PD 4JQQF0GNX
SNZAUBZOH -6C7BVO3ZR
WROD2002A 4RKPC983V
WSTQJZ79R 4U3K7EINR
WMN5NVPA7 4BZ37C8ZZ
OZ48OHW3O WSSNR40
WSTQVU1L5 4U3K2HDJQ
WROCW9TFS 4RKPEHWL6
OZ4Z7OGFM YHF9HSK
WSRUKOJM4 4U539UL2G
WROHS0JJC 4RKL3MBI9
WZFN0KSP7 4PVU64AGN
-2GXDY8C2 -AHKWSKRFD
SNYPGSQEX -6C7NPELGH
SAYCBQTPB -6EP4UYA4G
WXEB5NQCW 4Q3TUV1ZF
SOSGHV1W9 -6C1L2DW9U
SOSHCVJ7R -6C1KWE6YB
WRQNY0185 4PQHH8FD2
SNDGYZ4WU -6HWO2355S
-YXW6JRLT8 CR8IRSIJB
WMDPRLYKW 4QWURPLDQ
OXTTRBL92 -5S0F4DWP
OXTRPT9LK -5S4DBGN6
SO74Y7VJ0 -6HDDIE999
WYVQJKU83 4SUDP9NNZ
SOA3J790U -6CC7MZJOE
-Z48SFQNY7 CRPFAT124
SNZTTNYEC -6C71IAL6T
-Z464TI90Z CRQMHVTQ7
SNZMF4KCT -6C75JPTL6
SAHI5NKJD -6EZNZV59W
SNZT2HH60 -6C71TUIQU
SAZ3OJ483 -6EPE6D4FW
SA5UHCO8Z -6EUZ12226
SA5U2WDQW -6EUZ3T8SJ
-Z5LJNAEP9 CTTIC92WN
WSOTXOHYZ 4U7LPXWTO
WSOUY7Z0R 4U7LI6FGW
WSO59DOH5 4U86MVDP3
-Z5LL7JW9D CTTHFMFQH
WZ0U5YDL7 4SVHU5ZZS
WZ0T1JUA0 4SVI2T92F
-Z2HP0B49D CF6S1PN0Q
-Z48S9MG62 CRPF9IBJA
WZ0UGOSEF 4SVHRVTYS
WZ0SQW07F 4SVI53WNU
28 310 6
-273LSUQRV 9TWIYW93S
WTJPJAOS4 4AGASLZK3
WTJPC8T77 4AGAU5VKZ
SOR21O08R -6C8XS2HXW
SOQJIREZV -6C98TN0IE
SOQL1EPCR -6C98J35CD
WY54Q0FWK 4T1YTD0QX
-LKB8CO9Q -AJVDLXRYH
-KWWF2SAW -AJMTH9TFK
-YYU332AAK CCZ9FK90P
SA0AH3SYC -6F2XNISRC
S9ZZFDCKP -6F2T0O2OS
S9ZXVJ1F9 -6F2TBB3AM
-YRPXHFIE9 CC71PJRM6
WY62SJKJR 4T22V13XE
SOR22URHG -6C8XROD13
-2MNQN369E 9VD85GB8K
S9ZZTWHC2 -6F2SXWQPP
WW8Z45R6B 4OQM58P65
WR5P2F0IH 4ATKSYQHC
WMMK1VZP7 4BTAFHQRF
-MYOIYO5KL -CSHD19RR8
-U9A4FYY -AHECQ5PC7
-LRU60K8 -AHD938KUK
SOQJHGIEP -6C98UAJS7
WTIWJ029U 4U1QANC5X
SOQJ9GBH1 -6C98VFUQR
WXYPW98GC 4T198FIRL
P0ZAIDCM5 25HRUGEH
WW8Z6FFTF 4OQM95CGN
-MYOSC6ZYH -CSH7E6WA3
SP8EE6QTV -6BYK17HL3
SP8FWZ78M -6BYJQM9B4
S9P20P418 -6EXUD12DJ
WW8ZIY1RK 4OQM6D7D7
-HPGST1RI -AJ9U6WI6S
SP8P1BRQ6 -6BYDHW8G0
-2MJYR8NAB 9TRP32QD0
WKBSRL9I1 4CH961FD0
WKBSU82UP 4CH95GT32
WY62ZIVLT 4T2319NSG
-JSIP9OIZO -9QKOQBWJS
-JSIP71IQ7 -9QKOQ14ZC
2L6C3A9Q -AH0KERAUD
-L3AV4LY5 -AJND85PYL
SBIK2VRWZ -6ELGUXWN7
-HGKDWWS6 -AJ90DZO22
FM2IE9XMV 73AS0YNUD
FPYTNX02N 72TYU0DUL
-L2WG8CMH -AJNBVMMQE
AU7LXQSF5 7HG5QQOUC
WKIFM11HN 4C9AMCIHW
WKIFUGV1E 4C9AKIDIO
WTK3SSNHO 4U0YJGZDL
-2OPPBXQ6X 9VS5IZL7K
-3PSOQ2TB1 8MPBRBGKB
WW9KDT2JM 4OQO4791O
SA0B7APRB -6F2XXWJE1
-O56QNHCZH -CVM9PF82A
-O56R6MVG3 -CVM9R68GP
WR3V3O6BE 4ATDUMZD9
WY62BVAM2 4T236BNTE
-2LOQMLEME 8HOPHSYOH
-2MOZZ1D8F 9VDDOM614
-2OJ4QO409 9W2BISKVM
S9ZZM9C8J -6F2SZD60B
12APK3WR6G 394F0Z77K
S9P556Y5N -6EXVVCNUR
S9OYEB64E -6EXSOAAOG
OWYDIZNAR -71UEIA6W
OYTHXFZWW 2ZTVSG8
-2K1VR6N8V 8HG1LB6J9
-2K1XWZ9VY 8HG1WQCTK
WS861GL2L 4AL4EZG8O
-YRUCV89TA CC9A5ABGV
WS1SUPSJX 4PO103UI9
-B2J56FL8 -77YH2DNZL
WXZB5QZ70 4T1BF1425
FPYEDSZW2 72TLTG6IQ
FPYEAM8XA 72TLTTYMH
WRMJEAMVY 4AVU4Q92A
WRMJZS3NJ 4AVU00F21
-YRPZ1J83S CC736QCXJ
X1AIFUA6X 4S1JJQQHX
-2266O2A4E 9TMF51GZ2
WXZB7IIZC 4T1BENIXO
WM9WA1MYY 4C1Z2E47K
WM9WRLYP7 4C1YYK98Q
WY63FJV57 4T230DUPQ
WR2ND8L4R 4PX55AHA4
WR2NJ0A5R 4PX540RV5
X0YWI90J0 4RW2SFFW0
X0YWMQCO7 4RW2RGROH
WR4TGLBOR 4PVC83Q1N
WR4TRFA6A 4PVC5PV71
-2OJ9VIAK3 9W2C2KQJ6
DU4EUNB7 -AE3LYHI74
DU53WVUN -AE3LVMNJ4
-YRTLCF6YK CC8WCON3M
SA0AWJ31F -6F2XTAZUQ
-MF1HKFC -AHDC42UE6
S9P3FFSG8 -6EXW74B93
S9P4YYKWU -6EXVWJF28
WTIXKZPAA 4U1Q07F4S
-JCSELDW2 -AJOH33OVF
WTK395A6T 4U0YIQZYS
WS85IRITJ 4AL4AK1ZN
S539FFU72 -6L9IBMMVJ
-JCXKYP89 -AJOHJPC2P
WY55EF1VU 4T1YO543A
19 310 6
-1J54ZFO3A 9RBXUM1A8
LUZR74DUQ 36DZDZQIN
16W5UC6EMD -2MSG9O4EI
12 310 6
I8L8TSKWY 7BHZDDATC
CVD4YVAUN 6VPZU2NAL
CVDEJ9RXQ 6VPXM8L05
I7NYNGGB6 7AE4TECFY
YFJ1XZYZ7 4H9OH59VN
YF40G0Y99 4HD40PSWY
YAIYBV7UB 47IKY1QMW
YAJPGSE58 47IEV3IT3
I8I3J6916 7BOO7HT62
DHELC7354 7LCXFGOZH
DHEU3JARA 7LCWCQP6M
RRP0ZBBNI 5TDG707U1
DHEVZDVYR 7LDAX0EFI
DHF61GK7K 7LD9OJSW8
I8DTG6ZH9 7BJ20BE87
I8UZ08R2W 7BX0HZY3U
I87AKFPYV 7BJZNRMR6
-N9N2L9XHE B4KBCITT1
-N9MNZAZ31 B4K9OQ3QV
-3CVPYTZEV -7O0R5FPAY
I8I60UW9P 7BONLAIW6
-JUH66Q0BL BICC7OQP8
CVIFQX4PV 6VVNW7ELN
DRSSK11XV 7XT29AY6V
I7GUB8CLG 7AF5SECIQ
COQU08VVV 6O7VP0TKF
-JU47TJVMV BIBY7FK9U
-N9M2SKNWG B4J5RLDC8
-N9MDENEQD B4J6Z1069
H9ECJF46O 5US501HXJ
V56K0P1HJ 4N2QL7602
I8N8SPL4I 7BWOBO1LM
RJQVUWILS 5BPR8AH9K
-3CVH7AAVV -7O0QMRO85
DA7AJ1K48 7CUTHUJCD
VA59LU2HK 55GSOHB0T
I0SCT8WVJ 7062YOWG0
I16WF9SGH 7043DLYKG
V9EQKRCRY 52RIGAMAS
YFBC2I8LV 4HBOWEAWR
YFBYTY5C4 4HBJPG1Q5
H56RNEQUY 5OM4EH0LK
Y69MIZYDG 3ZD2VI4YS
Y6Q05PPV8 3Z97OTRP4
YDQAST2OS 4EJ7QH9L9
YE5LR52UM 4EFN5WKMP
YF31EOXZF 4HB433LTR
YFI333F4T 4H7OGNH54
-N8YHH90B2 B3EARV5RY
I8OYOCT8Y 7BNOJD2UB
I0Z38PHMC 7055TO0OQ
Y66KCSMJE 3Z6W6BHHR
Y6MXV4U9Z 3Z30WCVZ2
DRSRLXTVM 7XT2R9MD5
VA4LHVJEO 55H5Q5XMT
CVI8ER397 6VVQ96END
YFBD7DW1V 4HBRIG7WD
YFC07G4CL 4HBM9J8GJ
H56U5MHNQ 5OM79USUO
DQ4NTR6P2 7VSQQSEBQ
CVHG1ZI4Z 6VUITE1TN
I8H43D5W3 7BZ6PFBH5
YF467S0A3 4HDEFIH2V
YFJ6FIWF6 4H9Z6NGTY
-JUTSK4ZPX BIDGWC3CM
H56S516RC 5OM7T70J8
DRR1Q49XN 7Y268REQ9
YEUTWG40B 4GU9H0Z6M
YF9X2LK4Z 4GQTAR3T1
VA3K1E16R 55HD8E7L1
YFD189Q1C 4GX4MLHB2
YEXUWAICJ 4H0LFLQTG
-VS1A3K79Y C2DAXWZDN
-VSZ8JFO22 C2GZ07Y30
I8EB3W5B3 7BIUKQMWO
CVIFYBBI9 6VVPFEHDE
CVI80DZKE 6VVRA2DI9
DRYP8HECK 7Y091R1N7
DRYGKPK8H 7Y0A71Z6E
VA0UKCUPG 54YLVFXEV
RROX7YS4R 5TD6OZ0SV
I7188IGYE 79F1QAEGJ
I7NZT02D5 7AE6IWJYT
DA0MT3TVO 7CMYLWMSL
CVHF2QUEG 6VUI8UI8N
DA0KAJC6H 7CN83SJ5S
DA0SRFQEZ 7CN791VYW
I8EBEX773 7BIV2JA25
-N9N29ZQM3 B4K9ZL95U
-N9MMNOKPV B4K87NT8Y
DA0DS2AY7 7CMZIOMXP
I718UHZA9 79F4NLG5W
-3CVQPM6I0 -7O0P2R0Y1
YFC0LIZDQ 4HBMI7NVO
YFBD3P6Y4 4HBRV6JTX
RKMQXQUJZ 5BPJLV1SC
DQV7AI2PH 7WOGS643K
DQUWZEF4U 7WOI5MMK6
YFC0MTD76 4HBKICE9J
YFBBBTY7W 4HBQA6H0V
YDY96TNQO 4EH9GTWIV
YDXL0EQTI 4EHF3YD75
I8EDPOXYZ 7BIZ3BIES
XZ7VOO1T2 -57AKRFP7B
RRP0ND8HF 5TDEMYX9H
YD9JXNLJW 4CLORDYEM
YCU3Y6UEJ 4CPDAWGJY
DGLUNQC2F 7KEJVYARM
YAR77WFIG 47GN5ZKFS
C19I52JUW 5YEO4D7FW
DRS5A832S 7XSAM4N0G
YFAEKUEXH 4H880SIMB
YF9OGRHOW 4H8DZDLBC
I7UUXVWNL 7AD4YFZ6Z
I7GTEGFU8 7AF5X4MBW
4J27KUEOA -6GCUJ72WG
LJH4C5T3F 3B5VMND4D
RQRHZRP63 5T85W2Z2O
-3D4AXIMF7 -7NYROV0ED
YD9I8R2WF 4CLU9GF00
YCUA429AL 4CPGX8C0O
4J2K1MM6G -6GCTQ6P5N
V9HGEKLBY 52YEUID9E
V9H0GETOW 52YI3KIMN
I0KYVH73F 6Z6K5ELLI
I06EQCQXI 6Z8JT223D
LY413KHSB -7MQ5W9MXW
LVQBZ99IF -7N3IMFXTC
LXWCENG1C -7MFAZXRTK
COQOE502B 6O81K2KTS
HWL24O0Z7 6T34UOR3A
C18EG4A8J 5YDJQN7JF
C187H3PP0 5YDL7VNUF
-N9MQW5FCV B4KB2XZKE
C19J0FTL4 5YEPRZNAP
DA71KQU4O 7CUTSYNHC
DA7AQQTYH 7CUSVCR1W
YFB80IEK0 4HBPUH91L
HW9HZYNYN 6T4NHRT5W
-N9MFZ6S58 B4J61I7MG
-N9LYPKTAX B4J42UAXR
V7BCHZN6U 4UW67UFAZ
V7BQMDVJM 4UW3FCMME
YABI7GG5L 47K9AC2HG
YAR53UK0R 47GR4MX2S
-3D6KMFVMO -7NZ21RT9Q
-3D4FDUN6K -7NYR1YJO8
I8EF5OIWO 7BIYKOE2D
DRS54MQOI 7XSAMNEGW
DRRVDWDDW 7XSBX3UXJ
HWCO8ELS8 6T48H6RDG
YD0YD0VJQ 4CMC6E0DW
YD1I5HSCB 4CM7GGBUY
VA4JEVARQ 55DWBEK3R
VA4XCOX4B 55DTISNRE
YEUVJ5PXJ 4GUETA2LL
YFA0FMXBZ 4GQY8U2HF
-3D6KH1M1E -7NZ0EMNWI
-3D4QC026T -7NYQZOY7W
DS068Q4FH 7Y2DIP6SP
I8UWJRSGY 7BWVHLTC1
I8GX0DNCP 7BYVMHPST
RMLDVSY5J 5IT2E06LH
-JW0G1BVA2 BKHTJVUL4
I16V64XYQ 7043KD7MC
I0SE38WEU 7062SZM4E
RQOWMT57Y 5T1MNP86C
LXUITUL0O -7INERTKE2
M080DZPYV -7I9O952O0
C19JYN7MV 5YEQCCR7A
DRZ19X5T1 7Y0ZD2OBO
DRZA3V3ST 7Y0Y6YDLA
V92D97V9D 51EAKGE6I
V91Z2LJR2 51EDHWSHR
I7O05UUAO 7AE7BT1GH
VA0DIRL7A 54YJN9HBY
-N8YOM0V02 B3DAJFUJA
HW6837WQ4 6T52Y7GXG
I8HJUNTY5 7BNUVSNO7
I8M4NN512 7BW19JM72
YF1YPG5Z6 4GSS4FUJF
DQUUXT56V 7WOFNMZZH
HW670X996 6T5332H7D
HWL2YFTYZ 6T34QY88L
C0MV9KHN1 5XQNF1M1Z
I879YCBV0 7BJZR3AQ2
QE97AI1K3 2IUIDV0BR
I8FPEG8KC 7BWYE9GAF
-3CWBKE12O -7O0TEA952
CVHFGELXO 6VUI5OY98
H9CK09XJG 5UPGOZ19Q
VA0RP9VG4 54YGNSI5J
DS0BZK1SW 7Y2685QGE
I7NF1C40Z 7AE7MHM2K
YDXM15K4G 4EHIB4LHH
YDYB6ANPI 4EHCFWH7S
O9OGTDASG -2J8J1PU3O
C1886JD4F 5YDMDXAI5
C18FSHEIH 5YDKRTS61
YCTJ59AVG 4CNZTDCY4
YD8T4MX4D 4CKCMMN87
YAICILH8P 47HHVCHCS
23 310 6
14M0MB9WES -35ZTEMCQL
-11FM416BOP CZNGV4UTM
-W5JENMN5W -DLH7IFU2I
-W5JEF5RJ1 -DLH7HQG0H
-N674BZBQ -AIAFXIF2D
-AUIVJ6GIT 9LO8XWR13
8W0M1IPDD -66A2VR469
-AQVFYBJX9 9L6G7Y78O
-IY3POD0RI -9N4U2ZKJX
-IY3PGN4YI -9N4U23TXO
14GHOG3M05 -38BK5WRKE
-14NKIH9GU3 D3MU4PJI3
-14NKIYRW7X D3MU1HAUI
-IY3QEQUOP -9N4SGQQ1L
-UNQS4N28Q BY1MKENJ3
6J4C6696 -AEXPOED8J
-IY4BTRH8O -9N43IAILD
-IY4B5T1R3 -9N43FJVFM
DRX8F0J0R 6OCL3065I
-11FNR0VV5N CZTI8UDMJ
-N4K8561U -AIAB6FY3U
-Z77C4EYEI CUMG4HV25
-14NKJ4U3U7 D3MV0WB1C
DTBW36IXH 6O2657Q3W
14GHOCCAWN -38BKIJIPR
-IY3P7RSPW -9N4U1UPJN
-IY3PW342E -9N4U4MOQ0
-IY4BR706C -9N43H92R6
-J25D0ZFQ0 -9NKTVIX8H
-WQEWVTWRY -DN8Y9TX2N
-WQEWZMQXY -DN8YA55AP
-KH3JJGSZA -9TCLDPS9P
-WKHQNR0HW -DMMKJ5EOO
-J0FCLUVJF -9NECQU8VM
-IY49X2ZGJ -9N44Y9GN7
-IY4AKD5T4 -9N450XC7Z
13RX7MVDU1 -3I10T1WMF
6J0FAIT3 -AEXQ8NAXK
-JVZKY4WDR -9QYW4R7L3
14M0M4LE0D -35ZTS9NAH
WCSSK0F44 -5RHIPZDS9
13TAV9IJOU -3HIY5FTLZ
21 310 6
FL65DCTGU 7BTPG0JIW
-UKVW0SWP5 BXQGNLT6S
-WH5V8AFES C54CEWWNN
-VFNNXLR1T BZL1HJTPL
-IWKJDSAYF -9MYIZG0FF
FL5V6GF6S 7BTBTDG96
-WH5VHWHT5 C54CYLRI9
-N9LM0ZFHA -CSQ144OAW
14 310 6
5A996IJ25 -9TKVBCQB8
-5ZLSS2G9D -B3CYTJB5Y
-AQESY3CEN -8NJTPHG19
24 310 6
-19E9IKLNL0 DI1D2FF1H
-19GOKW7CXK DJ4QKGYL2
-19GOKWUINM DJ4QKF7GX
-WPTXZ8S08 -DN789XGEC
-W6MYVX36P -DLFVFTJT6
-19E9I82PUK DI1CYP8CR
-19E9IHYG7P DI1D1N988
-WLDGEK7AD -DMPDK3D7P
-W53O6862Q -DLB6XR955
-W53OEHN3C -DLB6YHLWO
-14IULXOYB9 D273VPW7F
-W6MYSS0OI -DLFVGMUOR
-WPV74OM9Q -DN3P1K9BI
-WPV75HVNW -DN3P1MUY7
-W6LCUDO3X -DLKDB2YQZ
511BRAYR -AGQKWP6D8
-WLBVAVP2F -DMTU7BPH0
OVPJ4CIH4 -6DEZ1FM5
13TH4SRWLF -3HGKIEP2O
-WPTZ3YU5Q -DN752Q349
-14N5I2OYLF D3P33M4C5
-JVRKX3K9C -9QYH1SBZU
-19E9I77XET DI1CY6RB7
-W5ZK9GFA7 -DLDSW97VG
-J42DQ7C2J -9NTBQV8UB
-IVJ84UDOW -9MTGYLHPA
CRVIK8LY8 -4W7QONHF8
-IYT1Y2VW1 -9N6YZ64ZA
-19E9IVYUXW DI1FLM11V
-19E9J9SDU5 DI1FPQV8D
22 310 6
13VMF18KI2 -3GMCLKZG9
13SG7M21V5 -3HTTEWP34
-WOL27NC5A -DN3J8W0HG
-WOL3BF88J -DN3G9P0DX
-IZDV3RJYM -9N9B2U6BC
-IZDVKKI8W -9N9B4RCB1
-WIRAUH7AU C5AITLDE0
-JVIF9E8WX -9QXH7GUW3
-JVIFES5OZ -9QXH82RRS
WGFW1ARFL -5QPULGIM6
13RNG416AC -3I4PASJB6
13VM4TZRSH -3GN700SWK
-IZDAKAUWX -9N9ZQDUAV
O82ZBLWET 3SCNTDOIC
-WOL2TOEXC -DN3HFTHGC
P14GZO2H3 1ZOTUXLF
13VMFD8QQS -3GMBMHSMF
14H2J0VU4F -3822TP9LN
DUK0FX62G 6NS0AITMA
-14MBFUQN8E D2MB012K9
-UN9EUHCLA BXZNRSSNA
16 310 6
-D26DDL3RW -BTKR7BZ9Y
15W9CW7TVQ -33K9ZMT0O
-SRHW5Y14E BQLVZ1CYF
ANLLJOOMK -95447NGYN
FAGGZ2ZRQ -4BMLEG0SI
-VS2AFMBAG -DKDD603Y0
KFI6920L8 3Q9I6M271
FAGG8OP6V -4BMMD56GI
25 310 6
D0WSW97O -7474EAUOP
-WRAW21R9B -DN8AZVYOL
-19HDRKOUCQ DJ28R2EG0
-19HDRLLWLF DJ28QY386
-14JSAUL0L0 D2F4KP2TZ
-19FPZ58BHV DHWZYEIVR
CXO00BMQ -747JBS04F
-19B5CA7VDT DHT06OPDG
-19B5CDEQGC DHT07P3XO
-19G26RXUHX DJ64VJAI5
CY3UC25G -747HBUM9W
-2KU1TUIQR 8HK7GA635
WAZHFKDC0 -5RV8DYMW4
-WR9RRX9TY -DNBHATS1L
-WR9T017J5 -DNBDOYD5E
-WR9SVBI7D -DNBDOKITC
-19BKADLCXO DIFA7BJZM
-19I4MIUJPU DIAYGQP4C
-19H5U2KLMD DI8WMP56S
-19H5U1ALS8 DI8WMCEQK
-W6U3ZBCAB -DLGIBPCWD
30 310 6
16IY4BBITV 11AB7ZXEG
-YXKVYOCS4 CR944HLB3
16KGWSZ5I4 108GO7NOZ
16IY4FY4HS 11ABDU2KY
15EMLFGAVF -2SV4F2YUK
13 310 6
OIUOWTRNY 1L7O331QF
15 310 6
13P4BCNUP3 -3J3OTIBB8
20 310 6
10G352EYRA 3TLFTEV03
14I6QXP6KJ -37L8NOL4I
-JWDG06VQI -9R0E9PHO7
18 310 6
13RBLFSFGH -3I968DI54
15 22 0
-W2WWG9APC -DL9BPW4QO
MXQNG8TN9 -1SOB68TEZ
MXT5Y9ZN0 -1SIQZUSMY
-D5RWKML2K 9W8RVJM3R
-W2Z40P5UM -DL394U64U
-CKBVZYOZE -BT1P7RW4U
-W2YRJK0E8 -DL4726XL2
OIUODDMZ2 1L7OQJXBZ
OANB0PXAF 62UYGLNT9
-T0N0VPC90 BQBOI3AWT
B1AB12248 -93IF8CK3A
DVEPIRCDS 6F8SECLTW
142TL2V38M -3RZDRY774
FHEFJKAUY 561RXPTO0
FHE9CI9HN 561TGSB9P
16FO1UUPQ5 -27RRT3YXL
-PJWEU1GE1 -D0VJUM4CC
OI5E2IWNN 1JO8JLP5K
QG6BP4S1J 5Y934XLRV
G8314B4XA -8H2UP58Q4
Q9ZPVBRCJ 5JU3SMJDW
GXUVAWWE7 75FFCK31Y
GXV1HHWB0 75FEIVTQF
PB8B3BB8T 3CADHL148
142WB5L6UQ -3RRB6DIL0
-D5SDMHK4Q 9W978WHQ4
-PK24Z1RNW -D08TSKVDP
-TAUHBA1EB CBFZ8IBA4
-TAUINRDV0 CBFZCFWS7
-PK23H26HJ -D0941X0QY
-T1AOXVC5O BROJAOM75
QCXBMNZYA 5QNXCKC0O
G2AY2C24M 5XR9QQMU1
6W27U4WC0 6YFKUYT3Y
JCL36B23A 73CRLVHUX
-PK24TZ3VZ -D09465HX4
EFQV9ZM01 -54WTX3CRV
-PK273MOWD -D08TEOE54
-D6W5N9VQ4 9XAHO1SON
-D6WA9AMLC 9XAI8Y18I
8KY0O9OYP 85M0BY5LE
JUP0XZPK7 -7UFV4AN8T
-18J7XFKY0E DDCNLE1NP
-18J7YYBX4L DDCOT2DGM
QHCWG7V5D 610IAQ5OI
17JDLAH0KY 1FQLRKOF4
P80J7CLUT 3526O8VED
P80JSSCF9 3526EAXY4
JSGKGASWE -7YKCOC2YA
MXT95RANR -1SIT0R699
-W2YZNC0O2 -DL3LQBW0M
QCGJBQBGM 5PKR2U92E
QCGM3PJBT 5PKQLUXY5
P80ILV572 3526XXIJS
QCXDGOYXY 5QO1OHN3I
-W2Z1OE2E0 -DL37GSEAA
MY8HH1M37 -1RN1G364Y
JE44IOL24 75VKL8YKV
EFQOXR798 -54X1Q2BQR
JE4L42RBM 75WC5C3GB
AKQ21NRXS 68I3JW3YF
AKPZSR86J 68I406MS5
KA9B2Q47D 3S622QV49
OISL31ADU 1L37LDTKI
95C8YVURI -5MRDNK89B
95CIS2K8P -5MRBSF4O4
95CLT1HJG -5MR9OP22P
10ZBOFQUXZ -4OIZ5HYPH
-14L8NUV59O D3TOGN7AG
-14L8PS0PLM D3TOE7V91
-D6W994T1H 9XAHEJCVY
-EAA2M33HY AZXMR0DM7
-EAA0UNVMF AZXML0F5T
-EBDMOVCI8 B129FB111
-EBDQ2J9H1 B129QVIZB
16 24 0
-UBPE5U66L BWQKU40H2
174ZQ7LI09 -2HO8LPWLG
1901E1FYE1 -18IUSWYO
-AQEVQXXDS -8NJRVV0LF
-5VW5BKCCA -B4K9CTU57
174LHTS19I -2IZG7CZVI
L3E3ONL1N 6JGAD0C4E
1901DYO00C -18IMJ560
4SHSIR8B1 8ZXH6Q08G
-17CUKKNNAN D8NGYMHJ6
190RE193VM 19S3NF19
174LR40HW7 -2IYMOC4LI
17NDJO1OLX -S8H1UD4O
5AQAJPWCJ -9TBSTVYQS
1214J2QUCT 3JZ6LJDUC
17OSD9JEQK -NHLD9FAW
-9UR3F2PXJ ALGQ33TM7
4VHCEBXIP 91C5TYKCQ
-19AR2L1O09 DIJVZU1FL
18KICE5QDZ -1IVZDIUOW
18KICWSSF6 -1IVYUQP3A
4WX196EG7 7A8BEDNXV
-19AC09HOXV DH0AU90TA
-17CV863GEJ D8PVYKC3S
N6DHRD08G -2X53W32RJ
N6DL3SRIN -2X52RU0KT
K9I2U3HHY 52E9PDQLO
-KW7Q6IVY8 -9V1OTAN7C
B4YNI779M -58HBGLNEL
6611N2FIW 7Y96Z8X5Q
66157UVHP 7Y96A5PMC
-17EV9ORB5N DFQ8BEDGS
-H4DAHIPCF -9FJMSC124
186CM9548Z ZY9NVJ9N
-19AAPAIBTC DGVHFISUZ
661JP2Y7U 7Y9F1SDPY
10NPHWB33D 3CDX5U3D5
-17CV8R01BM D8PVX51XR
-7G8QX3YGE 96ASUH9P9
-17CV7UBCWG D8PTQAY7M
10RJ1ZEBVL 3MCJ4AO6K
-FMPCOF80Q B6ID79NKT
JN4Z6P72J 3ZYUTVTB0
17OSACZYR3 -NHVFQYDZ
55E5CJR4E -9W9CZYLT7
KUF2K37PZ -7OWJAJX97
K639FS0UW 4WGNX24GR
K9JOZMMOE 52H2XDSMR
121B2TXRUJ 3KHD84H4E
-H4DC0S5VR -9FJMGYOMZ
10NS8NH0W6 3CL2JCOWR
L06QVRB1M 6DO5ZR12K
1DZ1RW55I 7V173LUFV
-17CTNNDSQO D8KDSPUXF
NUWWR7XYM 6F9LRDEHW
KS8M3T8PY -7T6C8V7N5
II5FC5HE5 4CQV7137T
17NDM7ZFB2 -S8856LPV
10NPGU190P 3CDXGEQ7E
-CL9VEISN8 AW4VQJO1W
4WTN7PZAB 7A6PUWOZM
10RJQ021BU 3MEBH0PDB
KDAIRPMWJ -2V9AYU0NQ
L992OERC0 6U30LPOHS
KS8P7378I -7T6BWSRBW
-DR40FTK6E -913M2QAAI
-19AUH0IUVI DIWFNLYVC
AKOWR883T 68H29GQ8G
CFCFT6XIW 84FXLQRX8
-TAUISFSRP CBFZEBF0J
-8GXBT168V -8D426FFMW
142TTL7EQD -3RYT9XLR4
-TAU04SMHQ CBEZT6FOC
-T0LRTWPAG BQ96V322P
6V5J99XOF 6XUMAUQG5
AKOXNSMPJ 68H23R0TJ
LW744OHFZ 6PEOAXAE7
6W3RNAMEK 6YGIM9LZE
-PGC8VR62Y C21LHNM6G
HR9Z5X53E 4KHCVP0M7
H67AXFU6A 7HC6JEVST
JSGOX9K2Z -7YKEMC4DL
-T0LSZ40JH BQ9647Y6C
JCL5HP2C2 73CRB66V7
142TSN4I9Z -3RYV85PKE
95MAWINVP -5MIWLDSM5
QCXKMCBTS 5QOAKLCL7
JE5J8M7FQ 75XVMX42P
ALDPJK4H6 694IU43QV
-TBZRTEVIG CDTTI66EO
-8GXDDNDNW -8D40X1YF6
-8GX8OBL0Q -8D40AVWN9
95CIGZWS5 -5MRBDF30W
-TAU1SZ4LG CBEZY254H
Q9XOSEDXL 5JP7V2FAZ
Q9XNB2C9J 5JP840YE4
AKQY783AW 68IZYPOIF
AKOVGIILQ 68H1FOG0L
142V5038SP -3RUORO8Y2
-CKBR44G3O -BT1TXLOO7
6V5MF0769 6XULJOFTC
-T1AOZ9IW0 BROH2O0DI
-T1AQ93CK4 BROH7OBSJ
-T0LTHT65G BQ970TYJL
-EA9C79INX AZWULCXQW
-TAU0QNZ0C CBF15EUWO
AKOWSDMP3 68H161G6Z
142TO1EQEC -3RZ9S403L
H4JE9T0EB 7EYFAM6TS
QG6HFPQGO 5Y94NC5S9
142TOG0RY5 -3RZ7TGHNN
-T0LRET6UK BQ95S87LS
18 24 0
-53S29ZGYY -7WU0F9XQI
YY1S5T2DP 4CZMXWF8P
S9HZ6G4MK -6KGJDV1ED
10N3R5ADHZ 3Y265Y3WJ
P2QVV4DXL N5ZKWIFS
-TB050AEQP BSQN2X08P
MP5AGI4NG -7IGYT1T6G
18XWEOZUPR 84TTPI1K
KF1T1Q52T 3PGLH3UCI
-C4GFRAJAG -BQ7EYXBBB
17BOME14IK 1LIGN06L7
-JMHPBVFGP -CHFIS1HTM
-14XLNHM69G D9ZJ6GK5J
-N40PSW06B BUTO8EN1X
-14UG9CMI7N CYXULV5KC
NKEYQ4G8V -1FX897KXS
D8LS82KVN 6SNVZOYIM
-193JG5WNBG DFWQRQWCX
169K9EII6G 24BNY4LCK
17BOFBQS96 1LHT2UOMZ
-Q193O17A2 C3VWRJT12
-DMTOASX8I AZPVWU2HO
-OS19JUT3B BXW2XQRXQ
-3V11RLZBN -AV4JWP637
-1137JJFYZ8 CZWHOT8QK
-9K7G6XV81 -BGTHY3HGF
-9K7D3YNWB -BGTHMOF1A
U5ORMQAPS 5DC0LZG64
-HH56ESVPT -C94TE2D60
-VFQ5DCNNI -DJBGX4WNN
O9YEB8JXE -79B3SO52I
-DMU32SY3X AZQ9V7U1D
-9QGZ3777B -8IYM10XUX
1943K8NQNK -D7ROM1XB
KLOX4ZN7G 3O4BEEKB3
-IS5FI4Z2T BGYG6QZRW
-TMQ685XU9 BU0PQW8KN
-4SN28FVX1 A20JR2YBC
-18XHCBQFR0 DIT5VN1DJ
10B4GL9K1S 413R9UX5W
W3RH0D7XW -5TK27BEOX
-HH4TK95GF -C956WYHM7
-WZJ6JKQ2H COGSQ5GP7
-VFTFYIZH6 -DJ2ES64GX
-CC1B2SS93 9SHRD4SYW
-4SN0MGLYW A20JMICQ9
-9QGVO98YW -8IYLL6VC8
HARQ99G42 4O8ENXQX8
CELOCLNSI 7FN8934ZF
CELP7688V 7FN86F3GD
BWO1ENYPE 86US6FME7
QI7FL4JGW -1J4SQG554
-HH4U250OX -C956TI7FC
13P4B4AJ9N -3J3OM7BQ1
13P4AEAX1U -3J3OVXCO5
JXT81D7YK 3WD8AK4EC
JXT7HF6WM 3WD8H9S8L
ZBJTZ5NM5 3YZJGDSLJ
-13YF6H7Z6H CZ2WPABQR
Q8WQIF726 -6SE6B7Z2W
17IKUZQ739 O5OBMIS
17IKV3KXEN O5H1M7Q
18WAPFPG7U -14BDH87KC
HB9XYI3UM 4OZECEQLJ
ZFOB2V1G9 48PPSTSHL
LTJGOUI1K 372RNKJ6I
A0JXWA4E9 6CHP235UT
TZPQOPKH5 4VCJ6PQVQ
-HIE8H90LC BCRUT0THC
108WD1R3A4 3VH1T0G09
-OT9FG8TTC C04TKIZD4
-JNJFOBCIM -9Q0CW24Z3
-WPS5171FF C4HJNNDO2
-Q19486TFP C3VVXK1XL
7R2CK3B4I -5VY5HKBS3
1943K9TBIQ -D7RL0AFB
-Q19A3QO6I C3W7Y279J
-8AYDATMGL AEY2NLA6R
-8AYC5LE8E AEY2JG59F
109Q864ZX3 3XKJ8Y7XY
-140VT15S92 D7NGN12N8
-140VTDEZPT D7NGNWKBT
-CC1AKL36A 9SHQEXKDU
-9K6YKYUSX -BGTSPSZ5E
-159CEP0E3S D0IHU00XE
JR1N7SIOA 717BBI778
UL06N04W4 -5YF8QJM1S
14I0GZI7AC 2SWKUYAAV
6JNKUL7E 9KWVNAMTK
6JMB52VK 9KWVSBL22
ZDJV0BWWK 43P7LU6MP
-Q029NIBL3 C1MESKDTE
-TMQ6T0V6I BU0QVW61P
-VFTGE785C -DJ2ETJL6H
17VQOPGQYE 18YVVZ03I
-WPRBQ002C C4FVYUSCF
3BVPNTR89 96100QL3K
-OT9G03CS8 C04UIR0EP
-10Z7O8D8GY CKIPRFPQ9
B5AFKGB9O 64A8HEX4N
B5AG7GDJ1 64A8COSIH
13P4LAG9TQ -3J2UL9VA6
-SUHWO00HC -DBB7L6077
-10ZSDLIN71 CMQ1H8H7H
A9FQQ7Y7J -5EZWR06L6
A9FT8U1GL -5EZW9551H
-IQJ2KN8MY BERLZ2N6I
-VFTEWWODA -DJ2IX4A9U
-VFTEESNZ7 -DJ2IZ4E39
-1137DSFXSE CZVUV205S
JR1O3LX45 717B6NTDO
-JNJE2E902 -9Q0EP4L2Y
-13XE5KML3D CVI6HVGJ5
-13XE4XDDKG CVI6FGD3W
Q7FYP3UIN -6XLV5PXGW
CELPLLKFA 7FN8R7C0A
CELOZDJ7U 7FN8T55IF
-WZJ6HQTKJ COGTNJT4V
I5BKRI6D0 4FLMIMKK9
I5BL8LS2Y 4FLMDNG4V
107AHCFNZK 3REWQR8NR
-6WDGYZDDM -85JR6LLDC
-WZIWT8A5Y COG9I0E23
-112VZJ448H CYNW9GQP4
-112W1SDKHD CYNWFQ0X4
A0JWKG1X5 6CHPBJKLR
D3VBSDFEM -4TQ9W2ZMS
-JNJFBBKMY -9Q0CPLDQL
-WPRJ1OGSC C4GA5PV3F
KYPJKCUBS 6ULFBCTQU
-I1HTQTGXI AHOLMPSKF
-I1HUX5D7E AHOLRQPS9
-SUHWGGBFT -DBB7WHH9F
EIHL1C7TY -8MFXCVLO3
10B4GSQTI4 413RP4WM9
14 24 0
N78NGV5CY 6J3HKINWI
N78PXTPU0 6J3H68LG0
DX6Y3QR80 -8PDQQTKEF
DUITDTT2R -8SSQG9JTD
RR3KRZOQB 5SZ067121
C0MUGJ1O0 5XQLVQYFD
14 22 0
RN0444LFM 5IQH88B9R
C0HM1T4V1 5XU7KJW7Y
VA2DH7JBI 555PL3KB9
VA2OSMFAB 555NBDQ21
-J8JBJF660 ANQUKU73N
DHET42VSA 7LCWH9KX0
M6128GF0I 4I378C6M2
12I2ONYRFZ -3Y525RWPK
119KI69580 367GHX484
119KFJDDCE 367H9DKH9
RR67FRN4T 5T5J7MW17
-11ZENEXAPF D2BCUXUAL
-ISHSZ4UQB -9MHHT2M13
C18CMF8DQ 5YDK54RTD
YAJ27G0QD 47HIXDDLX
YAIOR9CFT 47HLXYDRJ
12I2TYP0RV -3Y4SDKRIT
DRQD8WSAR 7Y1CPR5ZX
GKS860JYS 4VAL3FJFK
YAQNN8JDF 47FMJOCPI
14QB5SN0UM 2PB23X6ST
CVICYX8V2 6VVP6UTNH
DRSKL8OED 7XT3B73U0
M07VUZP89 -7I9XTI7IW
-GJ4ON3R2B -C5URMAJ27
O8YIHJP1E -2JI99MDKR
DA0BOQHHP 7CMYFBCRS
HEKOCYA94 -3RP4PUJFC
I71N0OIZN 79FSXFTIL
-11ZEEW0P44 D2AL077K6
M60ZUQH0S 4I38PFUAW
GKQUHUUZU 4V8MJFZZR
-J7R0Q940F AMO1TK148
-11YH3OIGND CYZ3EV85P
-NPP4X3XDT BWNGZ3QSO
12DR1HYFBA -4AM14PMMY
V92AN3559 51FGU9BBN
I71NSHHPM 79FR1D4GO
VA0E600AY 54YJZ1W7T
4J2BG9QZZ -6GCVXRBKV
-11VCMGAPRD CNSO98B1A
V7BAY2FNU 4UVI5BRCW
V7BFTSI5H 4UVH6KXQM
Y6MXKHK57 3Z309QGSE
DRSRZLQF5 7XT2BYMU5
RR9N7RZR6 5TE5WVZND
RR9JBSAQ2 5TE6LX000
HEAXVJ6Z2 -3S48J188V
-ISID8DA19 -9MH04MGG1
4J26T9YGX -6GCXF6NZ0
11GZJIGBE2 3Q7BM4LXN
RN0D03XHS 5IR2AMG1O
RN0GYU1GR 5IR1LLC3W
YE1NINZD2 4E7SBVP92
YFCZ8EEDY 4GX53JPNU
C0MVXEG95 5XQOFPSF8
-VRREVAH5I C0UI1OM2J
19 24 0
18T1Z475XK -191MF4734
-C7PLPCH3P AUTNC16TX
Y400I0QX1 48Z0X92GZ
-19E84FJN9I DJ7UXOV4K
E30DC0XT4 79SEMF017
-C6YJ7FZD3 AU68UYYEE
-13FI63FTEZ CWPF6EX21
-QDFYW7BTW -D2WFCN79X
-EER6OEMZH -BYECL5M75
N765DGLMC -1NMSTRCSK
XACBYSRW6 4NHENWW24
-133CPQ6JPC CSES1P2PK
-13ELD5JDZH CTJFS0CF8
XACEDIKP4 4NHHEVHQJ
-ABIL069DI ANMJJRJCD
KE9W3C57Q -7VAKYRGA3
14CXQCX40Q 2UNPR4I8T
K4QY78AQN 3U0DQV35E
K4QYIISS9 3U0DMZNGL
NL35Q2XVY -1EHC6Y6FY
-193JGAD2UL DFWQSI2OC
-14XLDGBG87 D9YJWRGO7
-SF72EACGR -D9ZA2HMY9
-SF73ZSCCU -D9ZA7I3LV
E3JJJ9EML 7U03CPB1Y
G8ZB8AM7D 4Z3LFISXA
-96ATW4NX7 AK41RWGGU
NKET0Y3H0 -1FXJ54T95
-3QV5R9NIZ A047Y5WOV
14CZF7RNN1 2USUHMNSH
NL37Z322C -1EH7GR7RA
SREGY5D64 5MW4CWR6M
P2R4A1418 N6HRJCYU
VXPDAMV9U 50LMZQIXE
128IU52VHP 3IJZ5DFHI
42MF64ZS7 92XXZAMD0
42MFMV9GS 92XXXCT5C
SREBSOBRT 5MVR5SQPQ
-KHYTN9GPQ BMIXR9MB1
16WZ5PF1M1 -2MREPWD4W
GW88QAG8P 4T07Q8CY3
5BTFCHEY 82SL0ZTS3
-GORD5SHRS -9DPU3OGZG
YY1P5291L 4CZFXC4LK
169IZMXUW6 247LK37GK
-1553IAMZY 9Q42Y4SA7
KE9X0A9ON -7VAKIYIK7
R9HKTGO2X 5T1H4DIW7
YYXRTB9OM -56RNUUHFB
YYXSB6E33 -56RNQN1JG
5BQX5PTB 82SKR0SWT
128HIAJ2IQ 3IG9TITNR
11EHCYXIXP -4KQV5GAFU
9CTZGRHS2 8IFUBNP9K
KE9WSC0R8 -7VAKUZN2G
UPMHNSD8J 59JNDHMIL
128J1GF1CT 3IKK769XD
14CXQGBEP7 2UNPJ213I
-64DOQAC7C 8ZPIDF8SW
14EVEH18V9 -3NOONFCQJ
-C2ZF1VVZK -BRC3HAIZT
-JN8COMD8D -CGL2Z04VF
-JN8DMIBR1 -CGL327EBC
169K9CI4DZ 24BN2KH00
13G27L9S2X -3MFTMHS9R
10N3KUW0EH 3Y1PID1BV
128J1NM763 3IKKQE7R8
10KUDH7IBC 3S7VMOATK
KE9WCRHEB -7VAKMIL33
14KGKGOKXF -36MT28BGJ
S89W7O6IE 5QE04BNJH
181JD0Q5CJ 151QV0B4B
169IZOWPGG 247LMMQXI
-15E89VFYX 9Q44BJE59
L5MSBZV0K -7R4QIMCXU
-SF72IRG4U -D9Z9D1KUR
-SF74DP9H7 -D9Z9IVNVU
D8QCBR3UQ 6ST8AJJLS
-64HSF59SQ 8ZR4FEV9A
46SBLIIOY 94O5IFPCK
SREHMQMP4 5MW6TE1RE
VXPDUSO96 50LMYMQ9X
VXPZL8THH 50OXZMZOG
-JMHKH1HJ8 -CHFLTKTXI
-JMHMDMELU -CHFLZYXIR
DDRSBP0G4 7XG17WE6I
11UK9UNW6U 3MD3YOS1V
-BRN4X7N4H 9PXG2I4D0
YY1X07HOP 4CZXS7BL1
YY1XEA7L7 4CZXOWS71
14CZ70KKLO 2US5PQYRG
-18DOUUQ7CH DHVKIUKBY
140EN3BAMW 2YVNI0YW8
140ENBIXZQ 2YVNFB4D2
YY1XM9CE5 4CZY4X5DP
YY1X6L23K 4CZY8L5K9
14ESOH60E2 -3NWZ3NHZM
14CZFB26UB 2USUS7GYS
NKETSNLSH -1FXHHBH74
17BOM8QNBD 1LIGJI0E5
169K9JGXXI 24BNQRPF2
-1282YU25TX CP6B8SW1L
XT6UFPYD1 4MAXTMGVV
XT6V04DDK 4MAXP3K6O
128IU3V2FB 3IJYZ4RAW
17BOLZOZUI 1LIFQDZ68
-O5S5BMVNR BVZJ916W0
14CZFAJUTA 2USUTWZ7J
14CZF7HWF2 2USUUYMV0
7YNP9R1GC 8OL8X6DRD
P2R47BW5D N6I6L7E6
L5MSMBFML -7R4Q64P0M
L5MT6MBKQ -7R4Q30MCW
D8QBMPJ60 6ST7H6IVO
-53S93YQFR -7WTYGLIG5
-53YWA4RVR -7WS1HKVLO
-96ATR77LS AK41ZDVD4
125EBRRSB7 39TIFUGF6
-194F57VFUF DJ556KKMT
-BRN4KOKD4 9PXG0R3LY
46SB1AI1R 94O5JO2BS
YY0V2392U 4CXKPLR2Y
L5MS4HXXP -7R4QLMPEV
ANLL7P3SM -9544JM0P0
-194F610YMP DJ57OUCT0
-194F5TAQRP DJ57CPKVB
SREHJ79ID 5MW6HMWIU
DDRRTB2O0 7XG19FB5L
P2M12BQ4A MUWUHSMG
KE9WLQL0B -7VAKWSHQS
-N40W3EONY BUTZ2J2UW
YYXSEOD8H -56RNEXLBW
YYXRZAALB -56RNIK2C2
-E3RZ7AVQQ -BYHU2M9M8
-E3RYI42QI -BYHU05UQM
-BRLK2MVKJ 9PW4FU21F
-3LU9HWNOD 9Z3CATX54
22 24 0
XQ3TLRQ6A 4JYEKLVI1
XQ3TX5JVZ 4JYEI18CI
-WN2190D1O -DMVIJ00H7
UFXVI164K 58VZFFCS1
-TTIPIG14M BURDMBXG4
-TVCDAB3CO BUYG5M8OX
-TVCDCZH7A BUYG5WQDM
BOZCLBSUL -5O6B2V2DN
-KC2FIT8ZT -9SSNHV7WB
-KC2F94NU0 -9SSNGS1AO
-Y8BMHFNG5 CBXJEKPNJ
-WOYV72YNM -DN0WHVAHW
-WOYV2XZW1 -DN0WHI20G
-118YIAOHFQ CZ4RPA0KI
CV075MVGR -4VKTWI2I2
-V658N377W C01FC1961
-12GBEWHR01 CQ12D17D6
-WWU20TYEQ C6T4P3MFT
NR3D9K00V 277F81XQ8
NR3D1T5NJ 277FD5THK
-QGQ2KHF2B BHHLAPXBN
15R45TAUM5 -35E599N9E
15R45N366C -35E5BTGTG
-WOXKB84UA -DN4KCG3NX
-WOXKGNT5G -DN4KCW81I
NR3D195U7 277FI23BU
CMX6EOFTR 6XULOUFB6
W96D7OQQB 4TTCZF3PV
W96D4XO2I 4TTD00FG9
SOPP3KIAY 5JM4F38OA
PA18U9U6T 66LTJ2M3F
W96DGEZSZ 4TTGPX5RN
GCG2DWNCZ 789QS14F8
GCG2K1BCA 789QR83ZT
12A1YY27YS 38T8M00A8
-12J8CSZ9LW D09K4FHFS
-BVZKD27ZB -8STYKR6I9
-BVZKGLR8M -8STY9DNK4
-10T8HUVVAT CJWDF49PE
14UNJ87CIB -3HX8VU3PG
-OKG769R90 B9UV666D6
-WOYW8MF0F -DN0TT4U20
-WOYVY72HM -DN0TS7J8U
HSRQNX5BV 719UZ3UFC
-BVZMA3325 -8STX3NC22
-17S2XFCOX -7CU9IGWRA
-17S7XTVQR -7CUA95JTL
TFUX41U 9L8WOGD9Q
-WOXKQDXM5 -DN4JUDXMV
-WOXKESYAX -DN4JTFL87
D4LI25EEG 6TROYMFO1
-WOXLLNF2X -DN4HCF32D
-WOXLBAVZY -DN4HBKG3K
-WWU3AJ3NU C6T84UXGJ
-WK9MCBZ47 C5GBVMG70
15 24 0
F0ARXJM35 -4DSOVSOBT
BTNW5JFBT 7H9LXKOLE
-PF5N6E0VZ BZTYWBK0Q
-FEI6SEDYV -987N7WHIP
PB738BPR4 3C7LMDJ03
G8BANF9VK -8GQHIR6C4
EFQX2IS4X -54WTKCLLQ
-TBZQZRLE9 CDTVKPEWT
PB73FMG7W 3C7MIFXX3
-CKBOA4S7E -BT1W7RRU6
17JPU2PCBU 1GVR0N88P
-14JIF2GQZI CXS2F7LTO
-14JID1JUSH CXS27LSNB
F0APSOZIA -4DSP40MRI
178DXUTX3Q EZRTANSQ
14IXNIZ6LW 2262L95W4
-11W16H4WXY CQ8HLLK8U
DRSL03R5S 7XT3988TI
119KO5UKTC 3683JVFCZ
V6Y0S4KTN 4THOMIUCR
DUIYB3P8T -8SSPSGT4A
-ISHWFSGCX -9MH6SCLM5
119KQ82CJJ 3682YDDLG
O8YZXQ0EI -2JH7ZV20O
O8Z5SN657 -2JH5SRK9Y
O8YYWN996 -2JH77AXNJ
HEKTVO11I -3RP37UO96
LWYC0KBUU -7MU3K0A4I
LWYKZEOOL -7MU25P4RL
RK81SQM44 5BSHM2BML
DUSLNUEIF -8SG7Z5DTS
HEKNO80OA -3RP7F91S0
V7BHFJD8E 4UW5GP63Q
-GI744OVGN -C6TW01N2G
-GI6W898KR -C6TV8V5G1
DQ4PIGFFM 7VSQK3DKI
-11ZDYLZN9S D28Y1LJOK
DQ4BNFOX3 7VS37DO9J
COQQT2Z2L 6O80U9SJW
N851QOE3V 6KW82NOCI
N84Z1XYX7 6KW8I1AJA
LX3BA285B -7MJOXZWCZ
QIC46X2B6 2QSW2LC3T
LYXMNMB2R -7INU15THV
LYXXXQPYW -7INS7X5VO
M60KGYGZ5 4I28JFY60
M60HLAHXO 4I29GBZ0M
N851ZE3ZB 6KWF3XZ9W
-11VCQS5E0Y CNT8B2EBX
12I2Q0ZEY2 -3Y4Y21L6K
MZ7FCZ9HK 632RL8RMC
12I2NSV8Q0 -3Y548VLGT
-ISHGJLQVM -9MHPOLABS
V5A1J83OL 4N89ARIZ1
XW0SJ55C1 -5F8M4HAWB
VA2AQE0QL 555PR6VQW
14OZNYM2R5 2KOFCU8T1
QEVNPCUA6 2IGU38A85
QEVR9JU5R 2IGRWYD4V
-TIAJRBU7H -DDDGD9RIC
V5AD5SK1Z 4N7V4IEEQ
V59Z9MUB8 4N7XYL7YC
DA1F4PIPA 7CNZJPA4E
LJG93GJXK 3B8YMJFEI
-GJ4ZHCKHU -C5UQ9K0UK
V9H0V9UL0 52YJ66XAP
12DV4ZHYPC -4AA0HUQO3
-ISHZFCG9O -9MH2N1DWK
DS09VDFPE 7Y2D1FZYL
C0OQJB40S 5XSP4MBFW
V5A370S9G 4N88CWQS1
V5AEUU0QV 4N85Z89WT
-GIMRAT7IU -C6DFQAAQ4
N855KW7TJ 6KWFFAO1X
N852KQPF9 6KWFWHMO4
V6YAU10XY 4THLW76AW
QIBXY51ZQ 2QSYQ0GZN
DX72O6O1V -8PDQ48HMM
119KJMMYDI 367L25EY1
119KHFIUHX 367LP1L0K
VA0SBF1AQ 54YLYVYQ8
VA0HL8CH5 54YO4EEU3
RR3LTRU6G 5SYZZ6ILE
V6YBCFSOW 4THMJOYCF
V6XVQCRLX 4THPO6BU4
12I2KV5HJV -3Y5IPRYPG
12I2IJ0DCL -3Y5JHDZRD
RRAA7X882 5TG32WO3K
RRAEXFRE2 5TG28LVGW
RRA9K4ARK 5TG0LF0W8
DX18GKQWG -8PL7JL6BG
12HYS8VHRR -3YGHH6KI8
-VRRG7JPHD C0UZ0PM3J
-TIFYHP6Q4 -DCYSUGJ01
-TIG2V3H1Q -DCYT8CQNT
119KIDNYU2 367G24M0U
-W0GFD89S2 CJ86G7GBO
LJF2YQUCU 3B6RS2YM2
-W0FU7ZPFE CJ70ENVFO
12I2RVJTCD -3Y4SMF3MS
-11ZEGF5VM7 D2AU5YF7T
-VRRECXSVQ C0UXLLHXO
XW0QF7GWM -5F8S4D6P4
RMJOK2JDD 5HLES670F
RMJS5VKLP 5HLE58QPM
-VRSPVT6XE C0X7O74QG
CVI9BPLEW 6VVQN2YMV
M612YG01X 4I37Q070Y
V7B9HMYKH 4UVZJ7Y7E
N75XCGIJ1 6IXVB91TW
-W1NB2Y9YR CLR8LAYE5
-W1N6DO5FO CLR87QKL4
DS01BPRKW 7Y22GN5CR
V9F3ALGNV 52RFUW7YI
DX711ZOJN -8PDS6XXS8
XVTAJJNFS -5FQLNZPUG
14J0OWLNV6 22FJ70CYY
V7BNL5UQA 4UVWQW664
C0NA5OZ7I 5XR2D8X2T
HEHUHXG7F -3RTPG1RNW
-11YGJOQJ24 CYX4Q9OEK
LWX0EH3RU -7MWWYZ7M0
14QH6LAOB0 2P8MWCKS6
-GJ4ECNAIO -C5V2GAMWI
C0OYDKJF0 5XSOJ9VUN
C0ORC33ZG 5XSQ11E0N
-GJ4R0E0JR -C5UPEFVTZ
LJG46PEB9 3B8VVKAVS
-GJ4QVSD64 -C5UPMXW0B
CVDCENDJV 6VPX8MBPF
M5ZOXEITC 4I0I99FBO
V7B70RQHP 4UVIX9IIR
V7BJR3IX3 4UVGEN3AT
DX12YYDIC -8PL8BL71V
DUSHOY9SN -8SGD4H20F
V92AQ1WJA 51E5EWF8T
V6Y0XBDYS 4THNVMNQI
V6Y5RQU1R 4THMWQ0YS
LJF0FSPXA 3B6SSX5K2
XW0MVN618 -5F8MV73CW
RK5UA1T4I 5BN39VLZR
-ISHKBQXXP -9MHL62PJH
XW0RPLXIY -5F8MBBMXI
O8YQBAORD -2JI6RPS9I
XVTBTG2UO -5FQK83OXJ
RK81IHJ23 5BSHD4P2T
DA6OZGY7W 7CU5PSHBF
-VRSJVHV1B C0X71ALB0
DHF3B7Z25 7LDA0ICNZ
11EKUUNN5P 3JPE2HXBI
QEVRK3DR3 2IGSK43WY
119KQBRE88 3682N4HKE
11GZJMW831 3Q7C203NG
11GZH31EOO 3Q7CQSVDD
DX6WPPCW6 -8PDWOBOL4
DX6ST5QPQ -8PDX7MLJ7
VA5KQR625 55GJMQUY3
DX6ZS10CM -8PDTUJIXK
DUL6RXVWW -8SPTCS606
DUL34OBI5 -8SPTUEJIA
XVT66C3GC -5FQVJZJJ2
XZC26K7AS -5793KSYN5
XZC6D46GU -5792KO3X6
DS0EDWPE4 7Y2E8EJCX
DS0AGFP4Q 7Y2ER56BH
LJG6SCBK8 3B8URWT0S
11EKVY0XIN 3JP4NSN9C
12DV4R9LXH -4AA7PXNRF
-W0GDHLUWP CJ84K6YCT
11GZI688Y0 3Q78SUFA1
M5ZOBO2MG 4I0HEJO32
RQFSEA31U 5RBP58DXG
RQFWUTPCR 5RBOC5WB8
M6008AMKB 4I1BFC98J
DRSPHVZH0 7XT2WCLNL
V58LDKAXP 4N2WFPTP7
DGLT19D6T 7KEK4NGM7
VA0SQ0ZOW 54YH1M788
XVT4YMM3Z -5FQXMYGVP
14IXE47QUO 225AD4DOW
YAIZEOJUV 47HCGK239
LWYBXMKJJ -7MU3HSIII
LWYL53ZHZ -7MU224W40
-VRRNQVQTH C0VA05IZH
C0OX2FTBG 5XSNSGKH9
RN0EYWY6N 5IQVP6V3E
RN0ABSYIZ 5IQWIHYDP
DRYHSRFVR 7Y0ANOLQN
DRO0WZZVZ 7XNEKFYPK
DRNVZJ4GR 7XNF7Y5S1
-11ZELLUXW9 D2B96FNAV
DUJ4DVRL6 -8SSHLE3TU
HEKLAWHBR -3RP9DQ7EJ
DUIY05I9R -8SSQ23FC4
V9293M6BJ 51FDQ0GZJ
V92MOXEMK 51FAWZFHP
12HYQ8RP1S -3YGHSBG57
HEKQVS1UG -3RP7VO8UF
DRNWJI4FK 7XNFOC0Q2
DRO15DZ41 7XNF2D21U
-ISHNSCG5U -9MHH2S5ER
14QH9MHEV9 2P8V6Q6F7
-TIFXWI0VQ -DCYWCA8LK
LZ1FPICWW -7IGEKV6DS
LZ14VDF9K -7IGGBK0MQ
-GI6O6WK6W -C6U2XELQY
-GI6X93GGZ -C6U3SKSED
DA0IL03JQ 7CMXQ45OA
-GJ4X50DJS -C5US9NRNH
M602UJQXH 4I1AMOX31
DUIYNWKK1 -8SSICX3VP
V91Z9N5CK 51E7S8GLS
MZ75Y8D1Z 632GR2A5T
DX734Z847 -8PDPUF3C4
DRSKV3HFW 7XT3IFX1T
V7BJHRSX7 4UVAVCU3K
RK5QQCIJU 5BN3X8UTV
VA2AQWOVM 555QAX76V
11GZITYCJE 3Q7A1GUO5
V92CV8VP5 51FGBY1W1
M2TAKV0V7 4BXAALRJ0
HEB58XCNB -3S44C6J0Y
LX3HG2RED -7MJO79D7Y
LX3AZNL11 -7MJP7IH6L
QID8ASP3K 2QVXNDGVT
XW0TTSXJI -5F8LAZV7V
VA0HJ3LBR 54YJAHO4V
V92MIV9T9 51FE7YCIE
N85584MD3 6KWEKQH7V
-ISI22Z8XV -9MH79XEAG
DX6VUYHDZ -8PDY5YXHB
DX6R9KITI -8PDYSOOCW
119KNWA9PT 3683CG5P1
DS0DSFDTW 7Y2DBUWNF
DS09L7DES 7Y2DVW1GZ
DQ4CIG705 7VS57K6G7
11GZCMG6HM 3Q6ZYWCI4
11GZEP2VOB 3Q6ZEQYDO
V7B3BDTEK 4UVE2QGKG
CVH8WGRRK 6VUKIKTLR
N78QQZHQV 6J3HS005L
N78NC5Q7K 6J3IBPRTO
DUSQHIQ83 -8SG7BNXD7
LJG5FPX7M 3B8YP21VZ
LJG87042Y 3B8XKV0RI
XVUENCT16 -5FNKC1XBM
XVULCOI16 -5FNIU0SDZ
V58ZF9BLF 4N2TBD48Q
V58OMO69B 4N2VIPTM0
XVTDPS0XS -5FQDONU6K
XW0QYO9MG -5F8M29KVI
-11ZE1GV6M8 D297MHN1Q
MZ7A1C34Y 632G3PZFG
RK7WDBO4G 5BSIKA19Y
HEKOFVLCH -3RP5IFJZU
-GI7BC5U2P -C6TQFUJR9
LJG5FMPJY 3B8X6HTEU
MZ7A6VM6U 632GEB9XC
-11ZELZA147 D2BADB5KG
DA0UKXVDJ 7CNGLEIDY
DRYOJOM93 7Y09PZ05Q
LX36HJM9W -7MJUSRL1I
V9HG5PUXQ 52YG24X75
GUJWCVSQO -4MCB9L2PX
GUK1BHH0A -4MCA5H1GD
-VRRTIKQRI C0VAC59AO
O8YR2T5DR -2JI7075EX
M5ZKBO7TD 4I0IO7ST3
14J0QFUUHB 22FHW2IR1
119N9E3EAY 36EWC5UHP
V58L8HHRI 4N2G7N4QN
V58US9VOG 4N2E9FPP5
HEB6HNVSY -3S42NK4IJ
M2TDD7VXX 4BX9EFMH5
14IXCHUFCW 225B1C3Z1
DUITEWNFE -8SSP3J3R1
GUJTZ0OG0 -4MCN91K4M
HEDAZ4JPK -3S0PZTXU3
HEHQPGZ01 -3RTQKQP33
V7BE1Q9C5 4UVYR9VBI
V7BLG6J09 4UVXALOJE
VA0JLVJKE 54YIAD3WL
LYXV4F10D -7INS9XBWM
QIC38MNZB 2QSW0NA3S
-W1NIOLGBY CLRJ8KXI2
-W1N8MQBWE CLRIFKU8G
RR9OV7875 5TEBEQXGB
LWX2RMGZH -7MWUXLCA4
LWX7F1URR -7MWU7I5BO
11GZE703CL 3Q6Y8VTGJ
11GZC93DTY 3Q6YRRBG2
DA1AAPX9Q 7CNZI64N6
VA0I2NKO8 54YODLDHO
VA4XZF6UI 55DU9NF50
VA4J86M4S 55DX85M1W
VA5MOUSFG 55GZ6LUHI
VA5IPYRJV 55GZZ8Q2C
V5AGQHKU9 4N8610ZJ0
DX6UZH9PZ -8PDUJIS3Y
-VRS2IABD4 C0VVK18LB
-ISHFY6400 -9MHNZMA9Q
DA6JLC8WV 7CU6WMLCV
DA6PVUVFR 7CU69KZNU
-11YGKK7M4T CYWZDN1P1
HEKSBGQ30 -3RP5V5Z3J
O8YHE67J3 -2JIAMYLDX
-ISI3PNVXG -9MH7MDTAW
RR9LF06OD 5TEC2US3Y
RR9PHCAP2 5TEBCOY41
RRADZ5VS8 5TG0SN7QC
RRA9YTKIO 5TG1IG15E
DX6XB9XC8 -8PDQMXQXE
DUSLDE0G6 -8SG7MA3RS
YD23W84U4 4CNLRHKIY
YD1P4CSA8 4CNPA9TEE
M60H2O2T1 4I28M79FM
DUIZFAI1J -8SSNBSD9E
-11VCUPHQOI CNTM70KRL
RR3N0VYE8 5SZ495QLL
RR3J3I9QT 5SZ4YGFVC
V9HBGXOZK 52YHK6KG4
V9H69BWIG 52YIMFJ8T
12DRXFSZS1 -4AJ9F5V9R
12DRZF95MZ -4AJ8UGO37
V5ACB5DFP 4N7UZN6U2
V59ZYOWOB 4N7XICR88
LX0QUX55F -7MPIE5QMG
LX0HPXNB2 -7MPJTGMCC
-VRR99XMJ6 C0UHGD480
V5922NQIM 4N2SRVS1S
V58LZA42E 4N2W27333
LJ0DU9A3B 3AFF9BHKB
-VSIBOB3ZT C2F56TCGS
-VSI4EFFQD C2F4EIUGV
LIYF065LJ 3ABR4LJIF
LIYHNRIQJ 3ABQ1OP8K
LWX25NF2O -7MWU11AHA
-11VCLZVVKM CNSQA605V
-TIAQ8ZHWJ -DDD0BNOGG
CVH8NNQNK 6VUJQN5AJ
VA5J3LRAL 55H1SAQYW
VA5N9UAZW 55H0Y6V7U
HEHRX7TWQ -3RTNGK8EF
DX18AT8RL -8PL7PZIUD
DUIS3BQYD -8SSQTGNUM
V58HFYY37 4N2CA6EWP
V58W7SDLP 4N299KNSI
14J0JUV7H0 22F34O6HJ
DQ4C2VIP1 7VS58F2E9
V9F4ATZKQ 52RFPGQRO
N83TQURLG 6KTYEFTIB
N83X282HO 6KTXVGIDM
CVIDTD8QY 6VVPLE4FD
DUSR99R81 -8SG6TWLDJ
119N7GN083 36EX96VAS
RR639XXYH 5T5JYFHVD
-VRRN3DF6N C0UYIWOZI
LX39KX653 -7MJU3AGLX
LX3E2C5TG -7MJTE42I9
-GJ4YH5C1H -C5UQDECU3
LYXZJRR3P -7INLDT6F1
LYXRS8WWR -7INMMPPT2
-VRRP8QOOA C0UZZ5W9P
LJG7W75G3 3B8WPYX6A
-11ZDM4WOX0 D27PBSBPO
RRAA7ESE5 5TFSWFNQK
DX6S7MQ7W -8PE37VC1H
DA0FGJLIG 7CMZC7B0C
DA0J1M7G4 7CMYZ71BK
LWYEI7EXY -7MU33DFI8
LWYIH8SC5 -7MU2H2ZJY
DRYIP886Y 7Y09UCMPR
XVT6SLIYN -5FQU43ZS9
XVT25BQ5I -5FQV5JSCI
-W1N6MDKNJ CLR0ELEHW
-VRSQ9NDM6 C0X8NKGWE
MZ522W7FL 62Y3UJ3Q9
MZ4ZTISM8 62Y471MCJ
12I2RJ99LJ -3Y4TGJFB1
DA1A5QGUE 7CO01RPJ2
DQ488K1OZ 7VS5QXY8D
DUO3QO9PN -8SM3SJ0PD
LZ11LN3YI -7IGN4ZVCB
LZ1CIOQUO -7IGLDU8AK
HEKSMZ0T8 -3RP4CWHU8
HEAYX3FQB -3S47DJDNS
RRAD8YO57 5TFZXO873
CVI3ON1MP 6VVCC2GCV
CVHX19P10 6VVDVV5S4
HEB3X3JAK -3S46CL5QQ
-GJ4LIHF8P -C5V39VSJX
-GJ4EXPK4Z -C5V2MYCF6
-11W1607XZT CQ8K5UV0T
QID7LXOVG 2QVY0UZXL
QID87SIBS 2QVZDRQV1
QIDCCG46J 2QVX22FLN
12I2OMLJKB -3Y57RNGAR
12I2MCSEA2 -3Y58IHZQS
14QH8J30NF 2P8MOAKM3
11GZC2S657 3Q6RDOPHU
11GZ9D96HI 3Q6S40ORQ
M60K3XAWW 4I27NI8A6
DUSMV1I5L -8SGC7OENK
QEVNSOH3Z 2IGUV3QCV
M5ZZU7D9J 4I1AHSKAA
V58KGDR91 4N2BOF1JM
V58T7K263 4N29W1Z4U
-11ZEHUQXGT D2AVLOICB
XVWD7TRDX -5FIW72MCM
XVWIJZJL5 -5FIUZZ78M
-GJ4NP68IN -C5USVP9ZQ
-GJ4VH7UFD -C5UTMTINS
HEB3E0OMK -3S472614K
V58J83NQG 4N2CCVY1P
V58UNL34B 4N2A0UUHS
QIBYAVX14 2QT0585TV
11DIEJMX5L 3GTUSOYCV
V9H5KRWA3 52YH2I9OM
MZ7FLHCCL 632S6WAHU
LWX1Y88A8 -7MWWD6B5H
LWX6WQD3J -7MWVLCZGI
VA2HBBGN9 555OKD80C
M5ZLU8GH6 4I0J8IQ4Z
LJF3YCWK3 3B6OYAUY2
12DV27PU7W -4AA8GPX91
HEHW5CI01 -3RTMAZ8HE
V923KNDAU 51E9R6YQ3
V9FFBL55Q 52RDGHKZU
V9F8X3XUK 52RERJ0H2
V9HDGMWVV 52YFGIXIN
N2KU1PVKV 69S1LJ07J
N2KM7RYSE 69S2T2ELJ
M60ZHE4YP 4I37QA3E5
MZ52DDHYY 62Y3J77J7
DUSMNJA3W -8SGCG2ZJF
RR3H5QT2K 5SZ097IIT
RR3L7AAOG 5SYZJ5ZYX
-TIAT53WHZ -DDD0J840Y
V9HDARDFJ 52YIL6EYP
V9H556M2T 52YK915LD
DS05ZFVG6 7Y21UFAXB
O8Z7W7P7H -2JH3TCQ0T
VA5KUZTQD 55GJR4GJ6
DUIZ86QRR -8SSOBHMWO
-TIFTNI45H -DCZ7SP4S8
11GZFXDAOC 3Q79ESLZQ
14IXEGE881 2259642CW
12DOCS6SZ9 -4ATJ3UMUS
12DOF9H43V -4ATIE1L3H
DUNZHWDGE -8SM4D17PU
DUIU2I69B -8SSO1KY97
V58KV7IHL 4N2C8WNO6
V58T4JA7M 4N2AK6T0I
119KJ01V3M 367L8J37E
HED9XINU6 -3S0NE4L9B
HEDDW1UUD -3S0MB3AT8
C0ORKE54F 5XSOYGOCV
RPXJIL5H9 5Q23V4GZH
RPXQ969AR 5Q22MUGQ8
QIDCK4HHS 2QVVYN9HG
-11YH1Z0EPP CYZ0HYIW0
VA2O6KNXB 555N6RU7V
DX184UXN2 -8PL1SBMVF
CVHYM0RQ1 6VVDIMWJV
-GIRB5NFF5 -C68NMDD68
-VRRH72CU1 C0UKR4AX7
GUJLHQ9X3 -4MCP5LRVR
-VRRFQ0Z63 C0UHV3LJZ
DX1DEDZHK -8PL12AFXJ
CVI93FC83 6VVPG0IEP
-W0FYJ52H2 CJ7250JC2
11GZG6YG2V 3Q7AR44R6
11EKSB6F8M 3JP6CE5UF
11GZGQJLUH 3Q7CKQD67
-ISI7FJKTM -9MH3K2JRO
V58WLXJ5M 4N2KIU02A
V58MQPJX1 4N2MJDFLK
12I2UZ94L6 -3Y4RLR7ZO
LX36V3G80 -7MJUIJW6E
LX3GTXONK -7MJSYKX7K
HEAZAMXQA -3S46BPEE6
LJG61W6NZ 3B8ZUG02Q
-W0FV8DEFG CJ6YOSTP8
24 24 0
-WM72K0MAZ C5NWS4J51
-WFKQRH6MO C4Y70DIEI
-J6680I936 BHFTLGR1H
13RNE8ERAY -3I4V0TO4C
13RNEAX6YS -3I4UZVJ2N
YX8ZIJRZI 42CMBXWO6
YX8ZKNBPX 42CMBGHIA
BIRQWTYDL -5PBSQDT7O
O82SD9SMB 3SC8RGPBD
-WPBHDCV3K -DN2GA3RN8
-WPBHIZF7X -DN2GALZNL
-BNVX9VRK1 9PFPYR1D1
-JECC7B8GA -9OYQ7B66L
-UJFEC00GB BXKRL5UPL
-KB59F850H -9SOX18YRK
-IWL4WMREB -9MXS7E72I
-JUITTQF8V -9QSUQSKO7
-JUITMC2MX -9QSUOZTH7
190Z4OFLGY -U843S73K
FL5VP3NC8 7BTBSZPXM
-BDM10LO5J 9O3YSS2T6
-IWL5F300Q -9MXS8HQ8U
-IWL4QSQZY -9MXS5POOV
-JUIDMZL7U -9QTEIP1WR
-JUIDXXPMY -9QTEJXLTE
14FYKDF4KV -38IOF1LAF
-11BZHBD0UU CZKB9JD6L
-V86YVMNI2 C09BP68Y6
1346D46049 -3QNLFYLQ9
-APBEZ0ZQU 9KZ72PVQ6
-JUITJRZAR -9QSUOOHDF
-IWL58Z1ED -9MXSC8YZD
GGEJ0ZVQX 77QZJE41K
GGEIQ2REC 77QZKTXH2
-JUIEXT87G -9QTDAXBHO
-JUIENAPGJ -9QTD9QJ9G
-JUIDV3CPD -9QTEBDXXK
-JUIE1XKS0 -9QTEC5RXT
-JUITVRD8B -9QSUQ1C1K
-VWFM46CRO C2VSA2FLJ
13B96RKEXO -3O5J9KDZX
-18L1N59QY6 DDMU98BWO
E8BTY1X9B -56FCS61WH
JEK80C8T2 6T9L3T60I
JDZIG0Z0T 6SBBP46V3
ZJ7T3QH6P 3X7KW3WRX
-IWL4DGC5D -9MXT6RGLO
-IWL468TXA -9MXT5XRHN
M4IZQSSC2 4IJ6IRI5W
KIVGRFAC2 4SU8EM39A
-18HDGHR0A7 DD6YXTQHH
-BDN7WY9M2 9O4X3NX4J
-JUIF04SL5 -9QTD6ZQQ6
-JUIER5C25 -9QTD5Z6KB
P8BJSBERF 672IYZHIY
14FYJVF35U -38IPJ2GHU
14FYK1BIQ3 -38IPGMAM2
-18HDGA8OUN DD6Y6IW3T
14FYK7PDUW -38IOHP9PY
141N3V7DXQ -3EAERMCYI
-9JWI5B0LE AKE2TG35T
13B98CEFRC -3O5ELLCRF
-IWL4OMHGE -9MXT81H8D
ZJ7UEVPHA 3X7O2065A
HFUA2JKCM 730W96FRQ
-BGYCBOTOW 9OJEGK3GR
-JUIDX0E82 -9QTEJTU8B
-JUIDNWWP0 -9QTEISTI3
-IWKK0EE79 -9MYI84643
153RSJ7ZZY -2Y2M310GI
13B98MWNWH -3O5DQ90HK
14FYK9C354 -38IOGOTGK
-JUIEOPT21 -9QTD9UNF2
-IWKKBULB0 -9MYHKYDBA
AWAUXR0R1 7I0DO0FHC
18 22 0
14EXGQLJ33 -3NIESGB64
BVMD161P0 7R7PUY5W2
P2QVQM5YE N60ADJEI
18XWESQ2DO 84TN4XQE
YTNETVOXK 4365H8R5P
-BRM0PENXY 9PWI15U9T
11EHCXUMOL -4KQVHUKQ5
125EGKON02 39TVUVHL4
17 22 0
-44C6P8Y6 9JYOQR4BK
17OQMPJ4BX -26PYYTEYE
-CC1BQU710 9SHRG6K1I
-VFT0ODKJB -DJ3KZSCNX
-2O5C3RIAD 8H8RWSODI
-PN0E65YEN BD00EC11T
-Q0297R1EC C1MEQEJPZ
8ETYX622K 8MMAQSQVD
-2O74HCCNJ 8H8ZTO3ZM
16OP7C13TZ -2QH9TIOX4
30 24 0
WR5P2F0IH 4ATKSYQHC
FM2HTJCCH 73AS3FVJY
X1AIJTP0J 4S1JIVXJR
AQV39SDJ7 7I7YOPL0Z
-293ISBFSS 9TX6ZXLQA
WXNJ131HJ 4OFHT9Q39
WXNIW1PCG 4OFHUDZEI
OW96E99PT -8NC6N2K0
-3F9ZFCBVK 8LYTA1DKL
-1XD167N5U 8E3H97RDH
193QICCVFO -K7RQZK77
193QICEGI3 -K7RQNTOY
EA24XNY4B 5FNDW2DSH
EHYM6FQ1L 5EL4VXB1P
L8TVH7J14 -2JO5RE4QH
NN58LWKU5 28AS7UO8J
1907J5RY4M -W41SGRXR
-1QOBJ6WUR 9S54E1J28
-1QOBKOBSC 9S54E79S1
12AX1RRU1Z 3906L5SY5
S2KM7RXT3 -6LPKQ3X6O
S2KM3MX80 -6LPKQV0A0
X07KWTWG9 4PPRPCN2B
X07KY9VNJ 4PPRP19JM
WNE1Q1SCK 4SI1O6TJ0
WNE1PLKZQ 4SI1OAB90
193QICBEIP -K7RQZL3N
193QICAE3H -K7RR72RK
13 24 0
-G9JSA3A7N B7Z20PQUE
1Y6PVW7SI 9DUHJTGOL
1Y7DA20U4 9DUEX8RJK
KPZ8BAH6P 6YUBFHDAD
KPZ23FQ77 6YUCD61J7
J33IGI36G 46B4L1HZ1
TMYDT8BK3 5H01TE1VG
KIY7VU9I8 6MFZ0KXTX
KIXZ1M3AL 6MG0ATR1F
ZW7G6VCHV 44P70WQW9
-G89XKWC63 B6HQWI9VW
-FDAMQ3YIJ A716BST72
-6T3QBDWKE AAFCYRQ95
ATY5W3PRU 8BQ8R30YX
TMYCNOL72 5H00RFLJL
TMXBPMKPF 5GX3RFCQI
ZUBAMOX3X 3ZC1STPK6
KPZ1H1G7F 6YUAIV7TS
KPZ6X6SCH 6YU9PCMOI
J2N14UQ3Y 45K1A0BHR
JM496OZ2G 51YSTF6C7
-6QCCHH0M9 A96XYQ2P4
-6VCQDH9LD ABG29ROO9
AE12XB08W 7YHMSM548
-6W5N8M4QK ABT9NPIM6
KOGD31N15 6X9AWPNGW
P5XKV1262 -6ZGHPALDU
-C9UL3GS80 -8UI97H28U
KQINOV0O8 6YOSKR3ZR
TIWE137RM 56GPE7H81
P7UUNCRAP -6YXFO8UOS
ZNZQKOCFU 3LX6F21KE
ZO2BPKPNM 3M3GSK2P4
ZO2GHGPQG 3M3SM4SO7
JQ42ZFPWX 57UQ1ONKH
KJ3J89X1B 6NGSDV6D4
KP1BKO5RO 6W2NMM2IA
KP8S1ITG0 6YNR6EEFS
-6T3FO5E26 AAF7OF3AQ
J34EIRSEY 46CTYRSQC
J34J5FRFQ 46CSITEDN
ZOHJGUCIR 3LSFX9YH8
8UCTRD42E 6KOBE82Q5
8UCI91O68 6KODL4PC0
RBLTM8Y7B -10ND2N91Q
TMMD1HC22 5GZ5NJBIO
-FBV0M2GTZ A5Z2PSNAK
AE135F6PC 7YHMV8CXE
8V3P332TU 6LA5J9RNU
-6RXI8Q3V1 AA453IPEO
8UEUPB672 6KQ8WXZM9
8UF5CAY7W 6KQ6W0HRK
-6W3G2I7M5 ABS7P43BY
1XC7FA7OL 9DN8LJ8CA
1XDB765TJ 9DN44UP1X
1WT6TWXRK 9DIPAJNMA
1WUB6OMIU 9DIKRMKFZ
VHRSTPCLS -5RJEH3OSU
ZSIHLHMSM 3UY5CSOYM
-FC2H3T6J1 A5XYE2HU3
VHS2KHIES -5RIWWNUYC
ZWIVEWXNS 44QFH4MAS
8UEW0DB5G 6KQ7OXUPA
-FC2DWO6EU A5XYDTBZB
ZU1RBBWIJ 3ZETSWIGL
P6WSELX9R -6ZADNKR8M
8UCTH6FB0 6KOAY8RZ9
8UCHIWREW 6KOD86RNE
-R1S78F2CU BJSFP0B4N
TMMPEN5RO 5H04MLTKA
-6QCERBMN2 A96WG5ULP
AU08PFPQM 8BS8JAEKK
J2N3MZIYK 45K4I9Z4X
J2MXW15E9 45K6AZ49P
TMMJDR7HK 5GJF6ZF2D
TMY03Q53M 5GH8XJURW
ZU1PJYPWP 3ZEU9FRDC
ZU1ZGNPFW 3ZERODIZG
ZUC4DPGOL 3ZE299G0B
ZW76K1C6S 44P876ARD
ZWDT6BPQ6 44E1LNJ17
AU09NGMR5 8BS93EC2C
-6SH2BL0AS AACXCARCM
-FC2F7TYOY A5XZH0K6K
P6YMM1QCP -6Z387K0DD
AHEARGVCF 7Y4D52I14
23 24 0
AS0BJ1F9B -94Q5CV9SG
-WH5TWZ5LX C549OKJ75
OK0SDOLE6 3FLLRG8XD
-UKVWB00MV BXQGNCRAP
13WK3FX8EG -3G9JWULIZ
FL63Z2AWD 7BTPMCN1F
BKH6W9ZVF -5P0DS6AA2
14FYI27INC -38IVI542L
14FYHVUCSP -38IVKS7QT
16EQCX4PHG -2V631RW9P
-19H1M1AZPA DJ3M1ILWN
-19H1M4883A DJ3M18AB7
O9Y7SLSCB 1T8GUHIS7
-19GTR3UIRA DIAJFJ4JJ
SANS5NXA0 5M8QNJBIJ
MBKXQ6P2M 2Z2LV6BHE
-JWDEX3ACD -9R0FM9Z66
129A51IIJQ 39R1PAZVK
MGZTL9EI4 2WJZC757X
ATDGN04IT 7GALX37EN
-WE2P8ZQ45 C4S9Y8NNL
-WE2ORASGH C4S9WBWZS
YZAQK7B9A 41VAZSBLC
-JWDECQJQ1 -9R0GG4WMZ
-UW946YRO7 BYYUEY7JS
GI08FDDGP 7KHVHMDQL
B3G8Q15F0 8AAUDQ8ZK
OFG3VOB75 1OCHSJ7R2
-YJ8MXHDAK CRLLZ4DKD
HA0YW4OFC 73T2HJBKK
-11EVTGJSM6 CZLECKA6P
-JWDEBPOW8 -9R0GG0PW5
O9Y7SUFAQ 1T8GUAECM
-OSCSM0WNU BAQWI3RSA
ATDGNYCWK 7GALW340Y
LQ75ORQKP 38EJW8NKN
-WE2P4RD0H C4S9XQ8FD
-WE2OVH5RK C4S9WQ5YS
RDX1VZ8NB 5TE92N85K
1404R0MGT3 -3EVN3TULI
-11EXHKD701 CZRMBIUKQ
-TC40RTKUV -DCENAV4DV
-JWD2CQBG4 -9R0VEW6G7
-JWD0MQX8W -9R0XM1I7I
LW7JSKD05 35VBX5BN3
-C40CPXVFJ 9RI6TKT09
-C40CN8OUD 9RI6T8G30
-TC40S6XTB -DCENSNBIH
OLVIMHJGI 1HUDSGRMW
J0E5IEP3J 6V99QND6S
14H48P1WN0 -3MQZLJQE3
BOCZS2KHL 768ANGWZA
GJSDUYA1N 77AHQVXAO
GJSDR1GLP 77AHREIZN
RDHAJYEOG 5SBK81SZN
15UASTKYK5 -342S2RS09
MBKXPB911 2Z2LSDHGB
11MUHBGCO9 -47ZJM8Y6N
25 24 0
-J25GKJ2DT -9NKOWOAWJ
-KAA3H3TTW -9SLEV9VLS
-KI17OTQBZ -9TGDLFATW
-KI0XOPVLH -9TGQNKNBI
-KI0XCHARZ -9TGQM77ZP
-J25002UQE -9NL9MMK77
-19GXNLT8SC DIBT99RVJ
-KI186G02U -9TGDF2EVA
-KI0XFSW21 -9TGQKFRTE
-K53PILIBY -9S0FKLJ4I
-KI17U7QTV -9TGDDWISD
13QLBJHXIZ -3IJ73XXDS
-WQF41OOZD -DN8EGAVFU
-UMLECZNZG BXX4Y6TCC
-KI183RLJ8 -9TGDERK9E
-JHY1J46JO BIG8S085N
A4SJB4IVD -5YF7CE3QT
-K53PM0PGD -9S0FHJ4PO
-JVITE9SPK -9QWZRP4B0
-JVIT9IF6T -9QWZR5PO8
14H2JDNFCB -3821R6212
-JVIT7XRYZ -9QWZRRQOE
IORNU2YMU 6WV5FWQSZ
14NR2FTEXK -3593VSBJF
-UDH3H23BZ BWXGQ3MDI
14H2897ULB -383048J9U
-FCFZ448TB -98051890C
-W4GZFSB40 -DLE0BY94F
M9MWLJD1F 2ZYKKABJX
-UFR50MF5X BX6BS9LIJ
-W4IQD1BMR -DL94WNO5C
-UT7SN3YCE BYMWSROZ5
-W4IQN7HMA -DL94UWQU9
1876U21NZ0 -1TQ1P8JR6
-JEBT6SB4N -9OZDM8KK0
-JEBT52Z2U -9OZDM1LNP
14H2JC2BXF -3821Y102X
-ILQUOU88A -9LPX8K56V
-ILQUQY9I8 -9LPX8SV2W
MBUF8M4T4 2YY94VJUU
-14JQYXFGWB D3J6ZITK8
-W1DFW9OSD -DL4IHBMKG
J4KKJ0GAR 6UNRD336B
X68FO79AC -5L6U47GA4
-19BNAA91QF DIEFKKXB2
-C8J3AQ381 9S2JBBVHE
141J3YIGUR -3SAPHBQOL
141J3R0PLR -3SAPJTKKN
-W4H20RO3O -DLDTF3HEY
-WSWLG9POC -DNG720RCL
-W4IO2CZN6 -DL9BZ04G4
-W4INUSK93 -DL9BYC04B
J9JSVFT1Z 6TYKQH9PX
-UJFCRURZU BXKOHNS7R
MBUF8P73D 2YY94RZSZ
-UFR503YC5 BX6BS5TRA
-WSWKGHRA4 -DNG9V1L4V
149LW6C038 -3B4H64GDO
KNKF878PI 6MSYQSR9N
-WSWLW6LK5 -DNG5N6AT9
-W4H1WB9GU -DLDTEQ1ME
-WSWKK1U62 -DNG9EWWMY
-JECC66W95 -9OYQ6O1S6
IORWUSQ65 6WVJSINAJ
-BI7UD5N38 9OP8FLDU0
-VZCIA366Y C3712XHLY
G511Y9TSY -4RZVRWJKT
-W4GZJXN1O -DLE0BCETT
-BI90RB2S7 9OQ6P949W
-BI90SWLDG 9OQ6PGHN3
D2OLIEE25 6U6B2PXNO
MWNW4EGVL 49BXO4F56
14H289EQ2K -383045O37
-W1DDOSI8H -DL4OM7FM3
-C8JJH7070 9S2XBTSLU
-JVIUZF7MM -9QWXLK5C0
-14MN7RUPA9 D3RH1JEO9
-W4GZD2VD8 -DLE0AR9OA
GR2NN13HW 76C6KY53U
GR2NHZYV0 76C6LM6J8
-W4IQF9L84 -DL94XK1B6
-W4IQJI717 -DL94XXIKN
-WSXHRY0TO -DNDNII22Y
YKSRSOAYB 4572LHJ3W
-CW2NN9FUS 9V18FCOS0
-CW2NNW86G 9V18FFK2Y
EE54CUAVM -558SNR2MK
-W1FBCFD50 -DKZB0LJMM
-JX7Z626QQ -9R4E44MXO
28 22 0
18VLWTGRZ8 -14P2QXW0B
SAJD79UH7 -6ES04XSZ5
-NI00X7HVC -CTIBKRTIG
F64WSQURI 6CN2J0O56
EFQJ9RNZC 5EBMUPB6Q
-NI2D5TFCT -CTIAT9QIT
-NI4CVYBQF -CTI80GAZ3
-NE9RA6E4S -CTWIKDF4E
-NI160F1G0 -CTI6VIX2Z
-NPZJZ91WP -CUY719596
SOEDBMT2D -6C4CWCO8L
EGK765NJK 5EYHQX7RB
31 22 0
EHLII80Y7 5EPR2Z08C
SROF7277Q -6H3YOP133
EBAEPY64V 5FFRS63HF
G45QI3JJ2 7MP6E6XFR
EBAEB6UMR 5FFQSSAT7
-LYVP2RG93 BR81ACQC2
-YXWI3W70R CR8NJA667
-3UQD7FA4 -AG45YWC8T
-N1ACCS6KF -CSQ7JI1AW
WUGFE38XG 4A9ERGR4L
SAHHG2QX9 -6EZNP633I
S64CLNNU2 -6L2P7IH7C
WPX6LL5TH 4JRWIF7VA
WPX6SOYCX 4JRWGXLDA
SAH4YN7Z6 -6EZJ3ZYTN
P0RT0LH58 YFPZ2AI
P0RT4GTK0 YG0V5XL
SNZUL0IC9 -6C713B3FG
EFDNX9QIQ 5EHAWK4DZ
SOSN9Y09T -6C1HBN0LU
SOSMWNL5K -6C1HE7G55
WSTS904F6 4U3IT7KWR
WY5LNTAGU 4SPQVW92H
-23A7P1NV -AHU9M5Z6V
G0UB5VHBD 7N36S6I3W
-YXW9MQRDP CR8JSD2TL
WSOUIZ7FD 4U7LQBKAA
WSOTXEC8X 4U7LUWM46
SOSNWKYXW -6C1GRGZ77
SOSOI11QS -6C1GNBT6O
WMN5CW5G6 4BZ3GOHR7
-6F4XL6KB -AIBNUZNE2
WQ6FXRNRI 4RWA7SCGP
-6LCNHRBA -AICE2QKGE
WR9BCBIDR 4AYQIOOG3
-2KYOB9KSG 9VOU59AV9
-2KYP1CMQ2 9VOU81DF2
-Z3NUU8LS3 CDFWIRPWE
-Z3NV48OKU CDFWJT9IU
23 22 0
-NVIEQ360K -CUQHHUFBI
27 22 0
-L8UA6DT4Q AW7TPBKH6
-LAAHBT6PM AWDTNQ13B
-L8RPSRMB4 AW6G8DC8D
-LABI8S2LH AWCWIG0B6
WQVMTG1KR 4PXBDEJWE
S79LLO3ZL -6FLQ66HQP
25 22 0
-G85ZSEVN7 -C5E8OS3LV
6T0BLSS1 -AEW9TW48M
17 24 0
-CC184P4WB 9SHOROVEY
-13XEGII46N CVJ8DP1DK
FMH03BXDY -48OPA27VB
GW90JL2T5 -3WNJN2UUI
3GJB56G4F 97OPDMUH3
3GJC5PS4S 97OP9GDAN
-159C3TAWJ2 D0HFA9VH9
-8F9PAW7LF AHEOLWY5F
-530DOGPCG A55NIKJFC
-9QH3J3Q5D -8IYJ649YO
194CLK5K7I -CCBJOVR0
EIHJGV9XA -8MG0TNXXZ
EIHHZVZPG -8MG110J0A
12220W84AL -4E8OGJ8EF
-WPRAXS52R C4FT0O7PF
13P4JDXC5Q -3J2ZXBNJQ
-HG9SSTYYR -CA2T8KVWF
-Q198X8BNY C3W5POPKD
LZX6586OH 68F9WVIAJ
-U3O0VTAYI -DEUC80B07
-ODPI4Q2K2 B7Y0CL17R
-ODPHI2F6D B7Y0A1VQG
XL62QJSLC -5I425D94B
XL64POJF6 -5I41PNHR2
-140W2CPJMR D7OD5FYUJ
17VTGTNO6J 198A494ON
I5TCWT3LF 4GDED7NG8
C2GUTB629 72IUZJRPF
-WQL85DHMW C64Z0HHNQ
Q7G06FQ67 -6XLS2GDAI
MXY1X0LGU 6MIMZJ8PJ
ZBK7CSEXN 3Z0F29NL8
3GJF81EA4 97OQX9QK0
3GJGIXJWF 97OQRWLWU
-13YF9O0J4O CZ37UQPZQ
15A3LPOSG8 2IUIV06U3
10NPIM5917 3CE1T3R83
133IFZMW74 -438WHT9CI
10RJ1DOY92 3MCJ09E54
1G5KRCG8A 7VH1UPFR8
-5VW4BSVLO -B4K9KE5Y7
4U1T6SP53 90NSHS50M
174LKWYAX9 -2IZ7TY5NS
-19AAU7WQLY DGW0FYFU9
133IFFWSOU -438WMJ2XO
N4U1MXBDN -7FZ6OV5O6
IHNNLOI5C 4BYPZ8UO1
-139ZV8U9OD CW1B1SG94
-CL9U8IRL1 AW4WEDLXJ
10RJ0GACNH 3MCJIIN8B
-CL74VFLBD AW2H42JNN
B4YMNGEWL -58HCATI9Y
-H4E5RGO8S -9FIP22XOF
-H4E4KFNN0 -9FIOX1Z0X
X2YWE4C26 -5EUPT1IP7
X2YXW3R4K -5EUPGN8VJ
-QJ7ZKSEIY C5EZGYLD5
-13CUCF7WWQ D5XY6SP3L
5AQH4G5ES -9TBRSV7YS
5AQB7M1KZ -9TBSIM8FC
N6V3N8BF8 -7BBD9O9PN
-9WKH1C2ZW AMPPGWIFP
-URDH3Y6RU -DH90WC3HK
-13CT7U9WAH D5U19KGG0
-13CT6UCIA7 D5U16YZIR
4TS1RVDTW 90J6FVLX0
-13BQ4XYGUG D21XKPHVC
WZH9E0MXE -5MUCGP59T
4WTPCKL4B 7A6R4H5KZ
-UAZL4591A BV8EAFB2H
B4YK9PND6 -58HF97MOI
-H4DFPRSCS -9FJIDK620
-13BPCD09ZM D1Z8I9JH5
-13BPCVNA34 D1Z8JBDD8
-AQER7CPB1 -8NJUSBUKG
1901DFBJZE -18KYMK3H
N6V4AKSMU -7BBBD0NUZ
J4XJI02NC 5DJVM1SEJ
133MMDJKYJ -42WKKX8XT
B4PE7KPW6 -58QP6UF27
WZKJX7BTA -5MMT2OS4E
10SXU3OFWW 3Q1AVU46S
10SXTB63KO 3Q1B3U3PQ
-H4E39E9Y8 -9FIRIOOJQ
-139ZUQMEBE CW1B2KA6V
174T1A7MXC -2IAH13LJN
B4PI3KW4U -58QN0MNAA
B4PFRH7DC -58QNHPSWA
-19AX7DDBIW DJ6FOKHEK
K3DNIA6QN 6ZCQIODH6
K3DOSR7SS 6ZCQBOM1G
-AQEP24B7Y -8NJUHDJS3
4W9I6UNI8 91PJLL53I
-URDJP0SJW -DH909Q023
KDANZZOUC -2V99537L2
KS8NCANG6 -7T6DHHS6E
-7G64R7QYB 969HU1JYS
-H4DC8PXHW -9FJKRHDNU
-139ZVSTFRJ CW1EB5XJE
133IFCZJW5 -438YCBI4N
4VS4WKB3P 91H9EZ82G
-UBPANWSHF BWQIQQ3IW
174LJBRCE8 -2IZB1SH1D
174LK6D4EQ -2IZ85VLAZ
KDAGN9L9S -2V9G044G4
5AQGCHESF -9TBS8S82H
4W9TWXV03 91PON5B9V
B4YLM0I5C -58HDVW3N8
-H4DELTGF6 -9FJI8W98M
-13CUCVTTYK D5XZOVTRD
IHNQAJ71Z 4BYSJRBUX
4W9IC4K92 91PIVAI3Q
X2YXHXC12 -5EUN0KCX2
X2YZ8RZN5 -5EUMM4RR2
15A3M7IPZV 2IUIO7D9N
-CIQJ76D3I ATVEERN6F
1521W6622U 1TU45UH3M
1521VS3F61 1TU4C9J2P
-URDJE1C16 -DH919QVUU
1G5LWTKSK 7VH20TMMC
-H4DDGVQ86 -9FJKWMURW
-AQCBQJ6MJ -8NLIDMTSH
-19AX6Y96D0 DJ6E4PTO1
-ELZN0PCLC -C09JI0W0F
1901D4PSVG -18K32Y31
4WWY7PO41 7A8BULCRW
MKHGA0Y9N 6LKR0ATNI
-AQCDZ0EIT -8NLH1DVC6
15A3LROZ6U 2IUH6NCH3
4SGNWMJ0P 8ZWXQEYOX
-H4E2H4YDT -9FIRF9EX5
KDAHAIAFE -2V9EOY61H
4Y0GIY7MP 7ARG7J92M
-19ADZ15BTQ DH7K4LGD2
4WTQCT6FI 7A6RRB9Z9
4WTTKTKBP 7A6R7GN7S
10NPJLOGIZ 3CE1JADLB
4WTS7434P 7A6QH6K67
32 24 0
-YXKVRNEE8 CR943YTKT
15357VEHI9 -3ESAV0ALX
15357S3248 -3ESAW927E
L8QU9FH9O -2JLTG0HEN
4YSX8T1TM 86X16R12L
NMTJT75G7 28K27BMCR
-Z4XS3TW0N CFG73P8IT
-Z4XRWNNP8 CFG72XBHL
S5NG7KNZ7 -6KS5KJ64T
STATLI139 -6BDGGPDB7
24 22 0
-K2R9TJ6NW -9RQX6P20A
QSNNTO00P -1D3P3ZW6A
-19EZYG7MA1 DIMWMGLPM
P152RPW33 212N9FEM
-MOFIM5WM -AK4TTF5VI
31 24 0
NLEORFVEW 29ETMWLT2
-YZX2A2D48 CU26ZIYCZ
-YXWGZLML5 CR8NGAOL6
-6ANO2DQJ -AIB4WQIBM
-YXW8Z35H2 CR8JQLZ70
OXSWPL551 -5U3EK808
L6KHPJRM3 -2KG26662P
WMHSEMXQ4 4QW545EH2
WMHSFBV4F 4QW53ZY20
-LEE9CT8MK AVUN9JYCT
-LEE9FP1J5 AVUN9VVES
SSHLUZLAJ -6BJ46HL4B
-L3AJFPN9V AUJ9JM7TU
J93Z7BAF -ADH70NXIM
-MSFSO21ES -CR54B69XY
WPWCKOANY 4UTCODP38
WPWCI37S2 4UTCOXEQB
EAVOIK8J4 5FGICT2MB
-L493YRL4R AVON55FTL
-L4942OOEH AVON5LS2F
X1OWIZ6AA 4S8OXC0XU
X1OWHDWSS 4S8OXOBKO
-1U2RSGEZA 9SBB4CAQN
30 22 0
WRMJEAMVY 4AVU4Q92A
WY6230T3R 4T2387SM6
WY51QX50N 4T1YEQGR6
WUGSAV2LJ 4H65A14T2
SOQJSXH3M -6C98L1YB2
X1N160ES1 4S7QOKQ2S
WTIX6NBRB 4U1PPDN5N
SBI6CCYLU -6ELD1UK28
SFDBJTML1 M3SA2RFZ
-293IMYM6G 9TX6ZEZFN
SBIZE5V5Y -6ELLQP5Z8
WU76TPT3S 4IUXWHY6D
-3CHUATER3 8LLCJD38M
1N9YNIDE4 -6X5NL0QDA
-O56S9ILY3 -CVMCY5M0R
S9ZZG9KII -6F2SSUD6W
2LFNTRSY -AH0J4PP4I
-Z2GPXE2QN CDBH57E89
SBIAT2HP8 -6ELELT77W
WY4K4317E 4T1W78VJK
-L5M2P185F AUSVQ6WGX
-O56QRTHJZ -CVMA2QI5H
SNF0HS8DC -6CBGJ9U22
S9ZZ8IIDM -6F2SU03GM
-KX4ENXSA -AJMU4L8BE
WY51U4GBA 4T1YE28PP
SP7RCMW08 -6BYYKOBOW
SP7Q7K9TP -6BYYSM3EQ
26 24 0
-J7NYKC9JH BHJXC9IU7
-14JBRNPVTL D3V1IANPL
-WTLOR7TK6 -DNIABMB0K
-WTMK9TSNK -DNFT4C15H
-UNGAQYSJF BY0ENWK8S
-26OF6LSGO 9TNVYUDAC
-KIZT4OENS -9TK9FAT7Q
-UNGC7QVM0 BY0HS24CK
-WTLORDJ1K -DNIABNBY3
-JWYUAXUIC -9R3E92C6X
17LNIWB869 -10EP1Q2NJ
-K33IRYATN -9RSAM58PP
-YWXBMJ2U7 CTTUGQ1JO
-WQG4BW79E -DN5JO2CFM
-WQG4EA1V3 -DN5JO9ZGW
-Z746G3ZXE CUP9WX0XH
DTBVXIA1H 6O265OYYE
-WNN1TLKVF -DMWNR7AH3
13QL39EKI6 -3IJVXAU49
-AQWPVETHH 9L7EU3KA5
-G94T82H8H -9BVO44T6L
-YWZKZQSON CTVAA01OU
DTBV657VR 6O24ZVD2O
-IMYQYUKRD -9LUXHF66E
-WNN2SSX4T -DMWKXCVUT
-WNN2U4DGM -DMWKXH31U
-H5HBJE6UM -9FN9PUWKX
13QL358WH9 -3IJW9B7TB
13QLDC84IG -3IJ1S6PN0
13QLDBF4ZW -3IJ1SHM4H
DTBVZ5MD0 6O2664ZBN
DTBVJL34Y 6O25GXI2Z
13RWXNH3BD -3I1UPU2AL
13RX7XXQHR -3I0ZUOZ5E
13VGNTFD9G -3GOJ3040L
-J25GNJAEM -9NKOR2RX5
-WG19VPKTU -DM8I5XJ0F
13PRO2K8JU -3IU6W52ZR
-Z768H5EN3 CUNG1OQC2
-WQG4DWX4N -DN5JO98PZ
-Z743I8VUY CUPCQIUAD
-IJ42ZDPT8 -9LF1VHWAV
WPMGUY6HN 4Q7936Q4J
-BOHBEQGXM 9PIWEBMIV
-WQEY5KWJB -DN8UX07SO
-WQEY3N38T -DN8UWUI2E
13RX7XGJ78 -3I0ZVN85N
-YV1QVUF14 CSINYS92G
D3UL1BOKY 6TXXK5W5L
6J82TEBO -AEXPCY4E2
190W5XDFWO -SL9YZYVO
-JCC1CGGSY -9OR7WJUY9
-YWZ6QHTYA CTV19MWUQ
-WQG4BJE5F -DN5JQ4VI5
WLJZ1697J -5PNTBD5XP
WADJS37IX -5S0KQQ7YZ
-WQEY35VSK -DN8UXSY5Q
-WQEY5DFCJ -DN8UXZGKD
-WIEN2O9LV -DMGB42TNK
26 22 0
-YTQZPL0DX CE77LLFP3
-YTQUJ86GM CE7584D95
-YTWNB4OU0 CE9ACOM24
21 22 0
-IULQQNJD7 AL5O9EIB6
20 22 0
14B0543ML7 2VBI7N4PH
S9PQNNMER 5MF2BM0UW
33 24 0
O7S40Z8C6 3KLCGBNGB
O7S36XBQT 3KLAKXHZB
PBT7W8HXK 5VPI9VHMF
29 22 0
3WLI0I2I -AGV46XP3K
SRI6Z0RXD -6GR4J8EIO
SPOMHDXON -6C2GCAVH9
X1YJFMEBF 4NH2UOOAX
OZNAUEKFK 2IBKNPN3
WWSDMBZ8M 4OMBBC3LU
SCGK7T114 -6EF6RWN7U
SCGLM020D -6EF6IBG0D
SCGIOJ3OR -6EF72PI4G
WQPJLXCU2 4B32S3DTN
WTO6TTFET 4HC9QNFZQ
WP4N77SL5 4IB7KYFPF
WRHZKHS1R 4PSKRC289
-R5ZHMT6T -AIQML98K6
SPOMKN21D -6C2GBHF36
SMJ73860A -6CH734FPZ
SF2ZNAX20 HSCSIX7B
21 24 0
YRBW1RFPJ 43PARH9ZC
Z9EAAUR9I 3ZIOVB0T5
A22CORGOQ -5YWPF23XH
Z9EAJYINV 3ZIOZ99N4
-K9LUYKPE5 -9SIOXTK0C
NR4Z7X161 27ASGLUQD
N832L0V6A 2ISYP1OJ0
4V85O4WJQ -9V7H9UCR7
O4ZND9FXN 6CF5TK6I4
-XYNW1VSTY C97DJD9AG
Q418K91SH 60DM13XJA
G4WT8GZ3H 798WL8HBX
N03HM5AMD 2N1DKJMCJ
N03HW71F2 2N1DF8M18
-465ENNQ6G A1P1FOOVF
-PYPIW7T7 9OFT8HI4Z
G2FCZYHNG 50RZS06F2
G2FCWDBJ6 50RZSX2RD
81YLS8E4O 6QRMZBC24
TAWZA26SL 5J7QPDPW4
-S3ZJVZQ9F CA64BKU2E
Q418OIPJ6 60DLY7JH0
P37HY2TVM G7284K5W
-PRSV44NL 9OG0KXKWD
O8MOWRRK0 1UC77Z9GR
O8MOSOT06 1UC7BCSDV
-RSCBA61IV BMR2458FF
104KTYAWIT 3WOYJFLF3
102WB6WONJ 3SHDQ8RBM
4V860PLBS -9V7H4GXSH
S9PQGPEAC 5MF2FBTJ7
-10K1CAHCGK CIXZ2Y58C
-K9M950DQJ AR42CZPAO
-10NTJHAVXB CYPZWGPYB
106QTQJP7O 424OU9E6B
-5IRZUEFT4 -B1KN5TX6I
-XYN9VNK1U C96DQA9BO
106QTR56AG 424OXGIW0
-S3ZK04MTL CA64HCNKD
-PRTMA7XF 9OG0K6W1H
17301YH1CF -2J92WSXJY
RCDUDKO6O 5SIOJ3Q3W
-PYPSB404 9OFT9HU43
191BVU58QO 7JHIT73
Q5EC77EXL 63IGA1HQI
27 24 0
-W43UAMF4F -DL95WMQ8S
-19GE31BHAH DI1XFRV3P
1UGNYV2ZR -6W110AB8H
-285DTZ8BO 9S7JMM4J3
-WQQ8BPCH7 -DN6I7QGDS
-W523R38SS -DLFKFAY19
-W523S0MJF -DLFKFDPWS
-IFEAH6U2 -792CGRVLE
-W521A4WMK -DLFRE6TU7
-W5218XNNJ -DLFRE383D
-WQP3QBTOO -DN9OTU6PY
-WQP3PA606 -DN9OTR3V9
-W53QX7PP9 -DLAZN8PZK
-W53QW8JZ7 -DLAZN5M4Z
-WMQYKT8WE -DMTTG45RM
-WQQ8UOECG -DN6GQ0YIC
-19E57KPDZK DHLHFVGIU
-19E57L6PT0 DHLHFYNBQ
-AGR5LDT37 9JW06IZ3L
-WMQYX2R5U -DMTSJPFQM
-WQQ7T8X9Z -DN6JJOZ0C
-WQQ7UNDKM -DN6JJTH5D
-URXZLTPTZ BYI0W5UWX
-WQP2J63J2 -DN9S7LLFP
-WQP2I77KT -DN9S7IQH3
-V3HYQ9C30 -DIAAM90FC
-WMQZJG43J -DMTQQVB81
-WFKP0JA76 -DM6ZX5X8M
-WFKOZ1V9F -DM6ZX188A
-YPSD8GLO7 CC2NK78KD
-2DQF828WO 8GIMJZAIF
-WQQ7SUW92 -DN6JKMWPE
-WQQ7UD8WL -DN6JKRRDM
-WAIQC0DXO -DLR0NXG1C
12BKNFOQNR 3965IK6B1
-3L6EWEIEB 8M1E4PKIT
28 24 0
-2NB7OZSVF 9VFQ1BVPT
-NI0ONOSQS -CTI5A5RTG
-39I2WNH2Q 8L5RIOAGI
A88EN1FQL -5XT6IS6FB
A88ERNOYM -5XT6HYFSR
-2NB6879HS 9VFPV02VX
-19GNT78905 DI8PR1A49
-19GNT7GPYY DI8PR3S25
AS2DQUYKH 7IJ4I5ZGX
-NI2HISA24 -CTI49V8Q0
1918D8RVCN -O7SUXH17
-JOZTXW3PQ -9Q6AREX5R
19081ZEVEI -WGUSVBWN
19081Z3O28 -WGUTKW69
WPG96HB3F 4JVOCH49D
-MXNEB6N7V -CSEBIX4NB
193TMOG4ZY -HTSR925U
193TMOHUU2 -HTSQMIHG
12B65WZXGW 39BPBK8IT
-O67T16OTX -CVPNNCTCR
-VO1ZPPKU8 -DK15JJS16
13VIMICOES -3GOJMLAMY
-WJQYUOEHI -DMK7LZDI7
-WJQYUFDS7 -DMK7LYKW4
-LAACSP8BR AWDU35BAC
-O6G5MDAAD -CWG5FSP82
WLR78LL3N 4C62DLSEN
13TDCZGFI6 -3HHZT7TXR
WCW0E23FR -5RHM5BG9Q
-WOE0JR8MN -DN2WB0O0G
-WOE0J8OZ3 -DN2WAZ4ZT
-MXNEG0TDJ -CSEBH9EM1
S725RRIF8 -6FFWLRCKQ
SRU0R1YKY -6BGDRBP7F
WRPIBMRD7 4AOML0L2V
-WKKP7FZRA -DMRL3I2Q7
-WKKP896UF -DMRL3KI04
-WNIEXA1VX -DMW62IZNX
-WNIEWJZ84 -DMW62GOLR
-WKKQ3GJU9 -DMRINQ0VV
-MYRFAUC6C -CRQ420WSS
-MYRFNCC0I -CRQ436DPW
12BQTVGJB8 393SD309N
WUJQX59Q5 4IT4JN8D3
-WOFCHZX8K -DMZ52UEY9
Y5TQ8G8HQ 48KENJYV4
-WKMC8N5BK -DMMZ51X08
-WKMC7WA4E -DMMZ4ZJPJ
-LAAG8IJHL AWDSL6GZD
20 24 0
-TPHMYTZOX BUBI394ZR
5PWIJ09GW -9ROHHRCUN
-8J9KMYHM5 AGQ6RROK3
-72YB4AJQX 93NY7E0S8
-10NTLHMJDM CYQ8EAHE0
MOSCKY2GR 6NWVZPRBL
WEE50BEL4 -5R5FS3MA9
WEE5F1WQ6 -5R5FOZR45
WF1L3KLCC 4X1IKLV5Q
-O4MQLPE7T B6YSLHELC
WEE59LS2U -5R5EY8ZNT
193HZITNWU -8T70E6ZY
XACCU7LRK 4NHFT035R
EJBKB5OYX 7UEYWAV8P
GIPB8T18P -8FLJDI7ZL
ON7BE8KVW 1GKOLP7OO
257WW04U4 -A6SZ1H9MK
257WKKHJY -A6SYYO5I1
178MAKLHYO -2G7VTM8Z0
193HZIO81S -8T6XA58K
-4O8QI6HWP -AZY42KGNP
UFJWKTFYL 5BGH83549
-15M3QLI1XH DBNCVZ931
-PUFMLZWF3 C3B19BVJH
N760VU3IK -1NN0YG86Q
D5IEIZX9F 80ZP4ZF93
9WPP72BWW 8FYI63H0H
9WPPEDNMI 8FYI56M0Q
10UQ97NTBZ -4G9QNDD8T
-4JBR71RZI A33KCCVTE
OK43P877T 69WQXQQW3
ODYFK7TI0 1PW45IOUF
-KL2OBLU2B -CKN7DNYZB
-19E46CK06G DIT8R47H3
B0SEUGK5S 7IGWDH15T
-19DVKM60MW DHXH3FMVF
TZ63Z7ITY -62W4SZCKK
-4O8RJQP2C -AZY3U13SK
ON4ZB17XD 1GFIRY81U
B0SGTPTKG 7IGYBIUNE
AWNA030L0 7EFPKDS31
13IQWQ826K 34N7DDHZB
N760AKSD0 -1NN2E0HGJ
-KL2NXWGML -CKN7MIRFH
X2KG0S6AR 4FFCRN5SF
QA93MIFME 5ZAJLLC7F
HJT96D941 7FH7OIA48
AWNC5TWME 7EFRNSCL3
GHHXMJGD9 77LDF41CD
-PUFM4KEI7 C3B0C51H9
9INT2QP3P 8HPGG1BMR
UFJWJXBQW 5BGH79JQ8
XCF178A7S 4PX9GG38R
-C7PEI7QTQ AUTHAO9RM
X8Z7CY3GW 4LXRW2RE8
X8Z81L4RX 4LXRQIZC4
WF1L4ISCN 4X1INCCEB
QXB78T12Q -6NZ6X2SPX
193TCIDFL8 -7PNBSO0B
-AM5UJFWVR 9KL9WTL3K
QMZC07NGU 60J2G6KO8
-19E4733OJ3 DITBBCZA3
-C7PEIIP9J AUTH6XZX1
ODWGXN6ZV 1PRUPEFDQ
MUF8U01P5 2Q2N5GNK9
-19DVLDG2O2 DHXJQZM82
WIN0KUHDD 4CO3204UQ
EZY6RLU3C 5AAZHYG2D
9INSWO1IH 8HPGGSFX7
ON4YXFSTL 1GFJ7E1O6
ON4Z3VBK8 1GFJ0A0QQ
UEC6F0UHL 57O3C0K64
BPW91Q35H 87PPBCGB9
XCG90IA6Q 4PYQ2QLM6
JRZSYAJV7 -32HJUE3SA
GQB5OJIFF 7JMOV8BQX
D5IECNFIQ 80ZP58V98
18T15H8U6Y -194GZJPGW
18T15FNV6E -194H1NKC3
18T2I7UR6W -18ZSCYF18
18T2I9U9SY -18ZSAAS8U
-KL2Q480ZK -CKN5EN6GJ
5BOY4GTX5 8ZWIBZR6I
18T2HWIYT6 -18ZTJXNC0
-ANJD5YZY3 9LM0839C9
C0NCP4811 -8YNFAHEXY
4HWG15LZA 7DI906IIM
X8Z71B3W3 4LXRW7WO4
18T16070DT -194F2HNSM
-J1250NR0M BHR5M40NM
-J1256TVAK BHR5MO4TB
GIPB2QKMF -8FLJLWVD6
-Q8B3AT9EJ C4HG2UJMX
193S0UJ2LL -7U98NUKM
GIPB2US5E -8FLJEBYCO
Z2RYO2W81 412KTDGB1
I125G37RQ 4HOZTAOIZ
WEB2MWR8W -5RC6K7MTH
XCF12A77C 4PX9JFFDK
K1JUYA06U 3V3OQ35RF
K1JV4D6A5 3V3OO0N60
22 22 0
F2BF8BR4X 7D7FOG8T6
CO378Y8E7 -4X19F4MYH
29 24 0
-3MMI24THU 8N22P0URU
WWSDZON50 4OMB7EWFG
-3MMHAF6VT 8N22L38P0
191YAO6IZ1 -SWAMWMRA
191YAOFJYL -SWAM6BIC
-LFGTT8VTM AVWYSZGQJ
F69L0H863 6CQMQ2UYQ
-LFH662KCV AVXODFT12
-L34431LDY AVJYHSJCJ
-LMCQYND7V BQ1UV3JIA
WTTRRZM97 4A7UBWOH2
-LG0FDEAV2 AX1NSH7HZ
F2NPFGLUL 6DG5VIJBR
FLLNMGCRR 73CDDY5MV
-LFZVRI5KJ AX0IP9WHO
WTTRYXB99 4A7UF5ZK7
WVJA1ELSV 4IKMTQVCN
-LZJK7RVAG BRA4OE7I1
-L336OWJQF AVIT2BRS0
FLLNX72ZP 73CDZILUM
FLLNUJJ2H 73CDZU0K0
-LG0ES0SD8 AX1MP1ISW
-L3421A55B AVJVXKO6D
-LFGUASYBS AVWZU4OO2
-LG0EWWLK7 AX1MXJL9J
-2PQSN5JTR 9W517ARZD
-19FUM0VO9L DJ63M2MFI
-19FUM0MQ7P DJ63M31PM
-LFGUSIV4V AVX0TL2J8
-LMENFIO30 BQ4BC4FDG
-LFGTLWFW9 AVWYEO8MU
EFR2CS4P0 5EC14QKM6
-J4DW4YIG6 -9NUN6P8A6
-L269LAB3C AUDXPJWM3
-19GL4XKSRG DHYTSAK7B
-19G7NTUWNK DJ5EP1101
-LKO2BVVC9 BNV7CLNNM
F2P358DMQ 6DKLUGXD6
16 22 0
-5ZLS12FR5 -B3CYXWT0M
10NS7Y79WT 3CL2QBOV3
19 22 0
-Q8B3R32YM C4HGZXVGW
R48UL8CYE 5TZDB1BTG
32 22 0
-LDYG4722H AWS2GG9JB
14 29 0
GKQFINR7T 4V81YR7AC
YFBTLU1YV 4HBBVPP3Z
GKRDPAPN1 4V9F35GFA
I715JY5II 79F3Q00GB
Y6EX8P63H 3Z4WTLFMS
GL94W1E1Y 4VYISPDHD
-N9MYA3EOF B4KBGY87E
-J7SP1EN76 AMQBS9D2F
I7KHIF9WB 7A8WUBN4Z
COQRWMWF7 6O7VZGILQ
-J8JC8HKZM ANQVQSCX1
DA0L9U987 7CMXM91QQ
C0N7CK2OY 5XR2YP07A
GKS79B965 4VAK0TDNC
-N8Y1CO9TP B3D7IMW7Q
YDTW9QHIR 4E9LLZJSC
DQ4VAF04O 7VSPQTAYI
C0OZWC9Z5 5XSO7QHDI
DQQYDULVT 7WJCPZL4J
DQQOZ75ND 7WJDZ4FAJ
12DPIA0PRA -4AQHJZZXM
I71OMGXVN 79FSNFAGK
I7KJRP1JP 7A8WIN7OG
CVE2RGEQT 6VQQPTJY1
GKQTO1426 4V8MR9RVO
DQQZ0ZPL4 7WJCPH1U6
12DPDCTJMV -4AQJ81S05
I8MS085I1 7BVXYREMM
-J7R0FBTG4 AMO1D7Z9Y
-3D62VE9UD -7NYYH3VUK
YF5ULE8EK 4GYRQHKEF
YF526PKEB 4GYY842IA
12DPEC3PGY -4AQGJ5RD6
12DPIQX0JX -4AQF98RQO
-NP0IQ0MM0 BVG0F4VQQ
C0NFPPLOS 5XR16TFQW
I8HGTUVMQ 7BNVBCZFA
-NPQI2GOVW BWPXOP7YS
-N9MWY97ND B4K9DSG9E
I8I1U0M9D 7BOOAWPMU
-J7S0MNLOB AMPEQBW4S
C0OZ3EOB0 5XSNB9SE1
C19EWYPX1 5YEQ5TVEW
I8MRMCUIY 7BVXAD2M7
I8O88WWSC 7BY85X2ZF
-J8K4DVSBN ANRXQY75G
GKQGH8WFM 4V83ZBY5X
-J7RRGMQSA AMP33Q02L
Y9POVJN49 45TLDPXCI
Y9P82QEL9 45TP897UL
DQ4O9I0JF 7VSS9WRZX
-J7RBTUAV8 AMOGFCF7Y
COQZG4DAW 6O7Z8MZHC
DS0B2MJVE 7Y25LMRRW
YAILJDPTP 47HMNUYK8
-N9MY362DK B4KAUMDZF
DA7352806 7CUU7SZJA
RR5ULBSC4 5T5M007RJ
RR6GBHKCU 5T5I448FM
Y9PMMYUKN 45TMUMPTO
COQMA3ULB 6O7X76GDK
DRRWZXQIF 7XSBPOQNE
-N9MR79WSL B4KA9CIEN
C19GZU4OT 5YER0RGCO
-N9M9H4743 B4J5DDK38
Y9PNDACJ4 45TMQG6A7
Y6EKPNTU9 3Z502DNIO
DA11I8K7A 7CNFW1S3E
DQ4UB3S7Y 7VSRFDXZY
C19ECRED4 5YEOWBSU2
-JUH8M91KC BID5I3HLX
-JUGNQYW2J BICALIO2J
4JIUJMA2N -6G522VURE
-3D5QMW44H -7NYZ1TSBJ
YDUA9XECQ 4E9IC2HJF
-N9MAT3CTA B4J6N5VGY
4J1UAHF4Z -6GCXRYOS3
DQ4Z63H6L 7VSQUVG9O
-N8YFQ69T4 B3EASNZH4
H9C4Q2U7L 5UOTCSCXB
C0NWJD8FO 5XRRQTYOE
C0O1MDM7R 5XRQO0EJP
24 33 0
YKST10MJQ 4575R3XF5
A7UQSZD71 -5XVMJ4MIO
-KINGTR9CQ -9TIVUOTEU
-KINGKR940 -9TIVTODLY
13RNEAC6ES -3I4V03IL0
13RNE8ZQIC -3I4V0LSXA
-KIN6TDHPY -9TJ8IW4U6
-KIN6IP6ZF -9TJ8HP14K
4PDHBU5D8 -9W3JGB0NI
BIRQVSYT5 -5PBSQPU4Z
-WJJMKNIBD -DMO52T87I
ABHM056OX -96VLKWDRO
-KGJ4UFRVS -9TAALD6VF
-BNW2A42ZB 9PFU90U89
-KIN6TWXU0 -9TJ8GLOP9
-KIN6LKUUJ -9TJ8FO11P
14H2CKQLDX -382M9OJ12
A2PHMOVAK -5YSOT620H
AC97H873S -96S0JGSEI
-KINGXDKF6 -9TIVV3DDN
-KB59OGCM5 -9SOWYCQQ2
-KB59IER96 -9SOWXO9ZA
-UJFEB6O0Y BXKRKGLIN
-VHRKLFX8I BZSS4WVEB
-VHRK7KTT9 BZSS3FWT4
-WM716P1E5 C5NTGXN8K
BIRQYDYEU -5PBSQBQ0E
13SSM08N1H -3HPK9ZXYI
-19HACZ8XOY DIW87780P
14H2CK5SGX -382M9ZGMJ
-KB5LJGEBJ -9SOHSPOMZ
-KB5LPELX0 -9SOHTDTO8
-BNVX957YZ 9PFPYRKB5
-WUXYTG0GJ C6LSE7S50
-KIN6UDM0M -9TJ8J1927
-6WNMS2FQD -B8A8JSN3Y
BG00KILRT -5PUFL5OZJ
-19H5MB0O1A DIEOQ7CH5
-J3ASR7RYN -9NQ1670NY
4PDHIA5Y3 -9W3JI22HZ
-WOM900MWE -DN06PGNUL
BIRKV300F -5PBYZIYE6
-WPBGY0SBH -DN2HZOO4M
YMMJJ5DDU 44S86MB74
YMMJN65Z8 44S85PD7U
-WPAJ9Y3KD -DN54G8RDY
-WPAJFYD1U -DN54GQAZM
-19H431Y9I0 DI90GBMER
-UN9GC0GJI BXZQWISBL
-UN9EXR4OB BXZNT7GPM
-WUXYSLQ8W C6LSCUCPK
-KGJ4V7HPA -9TAAPS676
-BNVX7AWB5 9PFPYJ34X
-BNVX0FJ2L 9PFPXNGB8
-UN9EZTTW6 BXZNTFJ0K
XNHIZ25P4 4KJRZKTRT
-UT7U1FS0N BYMZXUCNS
-BNVXE83Z8 9PFQ2PAQQ
GBQUJT38F 78CUWVJ58
13QYL1IYMK -3IEI9WKIU
13QYKYJLO2 -3IEIB0ZXJ
-UKFYTZWUQ BXONI7N7I
YZM4OHTEC 41SYG4M31
BIRKSW2SL -5PBZ5YYFN
-KIN6Y6TV3 -9TJ8H28N0
A2PMCBSWW -5YSK875BS
A2PHD8768 -5YSOUUVS8
A9LJ49FEI -974FH6S7X
-WYAD3QQBZ C6YRSKG9C
-WYACAILWR C6YRPEZZ6
BIRKW5QOZ -5PBZ4UZU7
13SSLXXCS6 -3HPKAXJKS
-BNVXG9BIA 9PFQ2YNO6
-19H6R3VR5N DIX680FA4
-W5ZUT2B3O -DLCZMROYS
-YY7ZHAOLC CEOJCKU7Z
AEFTFFYAD -5WP0IY0QZ
-WWWDYYV7Z -DNQPE1Z4T
-BNNU3LEWM 9PES9HSLC
-WO2D49ABC -DN1IZGPH3
-KG6YKGEL7 -9T9BRH7TI
-KG6YKEIM5 -9T9BRH06O
-J7NL6HL4F BHJEV5SS9
BEHRGX1I2 -5Q4HA86KV
-IYSZS1JL6 -9N71L2EE7
-KASTD28EN -9SNIVBYQ5
-KBH38KNHV -9SQ94CLQR
-J42UXSU12 -9NSQSQG4Q
-19H1BG5SPI DID2L1DFC
BDPZC1T0A -5Q9M0XT7V
BDPZI39CJ -5Q9LZTM1S
-K0SGQIV1P -9RIDWNPHX
-JFEE5LO5B -9P3RDMVIL
9ZQGQA1X8 -5ZBMOHJ1N
-KIZT39PO7 -9TK9HJ7TG
-WTMKAMCCU -DNFT4ELRG
-KKXJKRV8B -9TSGIAW9U
-IWKURFBEH BGHNKW995
-WMPNL72P0 -DMXI2JE85
22 33 0
Z1QYPGNKO 41AVEYBJW
8EOINUQTA -9FHWB15EM
WJ3T6ARDV 4TF44DK6V
WJ3T90ELV 4TF435TRM
-WE2Q7JKUG C4SD874A2
9VVEEZ81T -98WC0EIEJ
9S88DYBU6 -99D8H5T3H
WJ3SNU2VJ 4TF7ESIKW
X6FH3LEQG 4OCMTMRKG
8EOJ5WJT0 -9FHW8N50Z
XQ3VZBTX7 4JYHE1P8F
13L8IT6QR5 -3KJC2GCLI
9VVEFU4JE -98WBZVETB
X6FGZ521V 4OCMTXVB7
-WE2R06Y7T C4SDBYQJO
Z1QYSUKMQ 41AVDWSCE
8EOHYVMD0 -9FHWE2MXR
9VVDQUDCA -98WBYDGRL
Z1QYPB36B 41AV8JM7X
-8OOUB1KYK AH9SLOYD9
Z1QYNLA4N 41AV9FAXB
X6FCQ43MJ 4OCKHL1U6
AG77NC76R -969KBA8PF
X6FCHXARR 4OCKK0Q0E
X6FCE75H7 4OCKLFDZ4
-UKG0BD8LL BXOQJFAJR
13VMDD3BOZ -3GMHN0T3O
-KGIUVWUEP -9TANU5KKS
-KGIUGD2S3 -9TANSEQW1
-VLBKB7L49 C06CXQIFH
53F3A2CFM -9UEMXHTYB
ZKFDH4320 3WXCAHL9B
-JJZ23KFUT -9PLRZCJ3J
-WPAJ9599Y -DN54FU35I
-VLBKBDV2I C06CXR8SR
-J64NL7G06 BHDNTV3Q4
12A0U1IQQL 39FXZT6RG
13VMDDLE0V -3GMHMTVFX
-JQXMG2YZX -9QE7OLSZL
-JQXMLKK5I -9QE7P87E8
-W4I8TKF18 -DLAH8UF7J
-K2RO31GU5 -9RQFG4QO0
-US5IABMTT BYIRCL451
XM6OFS6SL 4KUBLODJ4
Z09ZTL9CV 41NFXQ0QI
A64MDO1CG -5Y6MAY6G8
31 29 0
-289JE8DVA 9UC1ZOY3A
EC2L6TO59 5F95Q9M1L
WQAC3XOQU 4UQGPHUON
WSOJ2VR1W 4U7V5GNPD
WRODL9DJS 4RKP92Z7W
WPAFX3677 4S3AEERNO
WUXC29WLJ 4IQ9CPGZQ
WUXC38EOZ 4IQ9CI74Y
WLC0N5I3I 4C2UMRTUZ
WLC0KN2FX 4C2UNBJCI
P0SAPHNMG ZK928F7
WPZ6NDY6P 4JQQDTYHL
S64B5EOFO -6L2PGZQCG
STATUQHUA -6BDGF7OB0
X1DKEJ8D4 4SD1238RS
FLFHE4CEH 73D3X08RH
WPWKVUB6W 4JS9FK7HL
WPWKYI3RO 4JS9F04L3
WSO1U5RJS 4U8AARKCJ
WSO0FOHNJ 4U8ALHMIM
SNZGXAIO9 -6C78JGFE5
WROGA80TX 4RKMOYSQ4
WXXY4LNDP 4Q7LOXFSX
WUGG62ZV6 4A9F47X8S
WROGAJ5O8 4RKMOWDO6
WX3O4MX9R 4OLBFDVOG
WROGAZEWA 4RKMOSUVG
WYVBDQHF8 4SUA7N227
WYVBY1NDP 4SUA3AKK7
SFDAA8EDB L0J7T6BB
SFDAA7DZP L0J5SZF3
-Z68M4Y696 CTDW08P06
WQ6FX6DJZ 4RWA88FH2
WXEB6MQAE 4Q3TWMUC1
WXEAA9XMC 4Q3U3P8K7
OWEUEECAS -5FI5BMDZ
WMN4T312H 4BZ3RYQCS
WSO18WNDS 4U8A1AKXE
WSO28RFHI 4U89TOD9M
WMN5A6CCJ 4BZ3H9TT6
S64AX53PQ -6L2OE60F0
-O2INSK03U -CVDHW5S0N
SAYPN2W8N -6EP98VLCF
SOSNAJAKY -6C1HBEAK6
SOSMWPNN5 -6C1HE2FR9
WSOIWJH72 4U7V762G2
WSOK9O8UY 4U7TUX9EG
SOS1DVXR8 -6C1U0U8SU
SOS1UKFIA -6C1TXM8DI
25 33 0
-CMAHWU3WP AVUZRDMC3
-K8S0UKUXA -9SEUICH4N
4MN2U0O3H -9WFCZWRLR
-K53PI36MY -9S0FKJGSV
-K8RO2M5CJ -9SFANGUEH
-K53PLY46P -9S0FHFMNL
-KCDCIDJTC -9STVNSDJX
-WQF413RRM -DN8EGPNYO
-WQF41FAW2 -DN8EFXYX8
-JHY1LM4HE BIG8S8KUE
-BJFN0IQIA 9OVAWYVGS
-JHY1RG6IB BIG95OIUN
BQOB8OXLQ -5NUSR8OIE
-JHY1TBNH4 BIG90ZTV1
BJJ8YGN68 -5P6U6S7QC
-K8S0XWHWG -9SEUIG3F4
-JHY1NDQGB BIG8Z2MMX
-J0FTV9GHZ -9NDRSIRO4
-KCDOKJ0C1 -9STGLPZLB
-UMLEFYRVZ BXX4YFC5F
-JHY1PERWB BIG95M8VN
SF7VH0PBH JXSH5H6Z
BF5K3GOMW -5Q02GP0RV
-K542TU7IC -9RZYUP6R5
-K8RO55K43 -9SFAGWT8P
-K1KSD6W46 -9RM4PPLFU
-K53PMIPUC -9S0FHL5XG
-JWQWZ2TYU -9R2I6I664
-K8S0XMZGM -9SEUILNAK
-K8S19OSK6 -9SEUJYKF5
-WQFXBCQL1 -DN63QNTJ5
-WQFX75JUM -DN63QA43K
-J0FTYX5V2 -9NDRSXUC4
13RX5ZAV8Y -3I15RMM4W
-UMLECT3A9 BXX4UWO39
-BPBVB6JIJ 9PMGRADBW
-BPBVEZY2N 9PMGRRXQT
-K542WVTZ4 -9RZYRLL4L
14IVNSHRY5 -37AY0M9S6
-WNMX3YDB4 -DMX0WWAF1
-WNMX6G8Y6 -DMX0X4BFO
-CMAHZ06M0 AVUZRLKCV
-K8RO20F5V -9SFALGBKO
-WQF4P5CYF -DN8CHTTY5
-WQF4LWIYU -DN8CHKGV1
A32I7865X -5YQ9JIWKR
-K542UXM1A -9RZYUWTWE
13TB3JFDQ6 -3HI98IL4C
-JHY1HYNVO BIG8RWBDN
14FAMS2JPS -38T30V4M5
BF5JWWOUT -5Q02M14IO
-KCDOGQ8DA -9STGLCAGW
-WPMH2JZF9 -DN63A2YBM
-KJEAAEDTM -9TM9OIWVK
-KJEAH0J4D -9TM9P9M67
-K542YC4S6 -9RZYR4IIZ
-K8RO1EBP7 -9SFANAII6
-WQFWIIAX9 -DN65P5NAV
-WQFWLTJ5Y -DN65PGHJ2
-GOYX88LCK -C6V7UNK9G
-J88TGWTL9 BHM82MDHT
-IY471WZFP -9N48A31JD
-J2500ASZZ -9NL9MNGYN
-J24ZYIAUE -9NL9MGMK6
-KI183W5E1 -9TGDF4FS2
-KI0XMZIRM -9TGQ9TCZX
-KI0XXY4MT -9TGQB1MK0
17ODUMUU2N -QSJ1XV0F
-19ICYBP0KF DJ5S5YTSH
-J77MJY0JV BHHCD0VZX
-J77MIKXCM BHHCCW8DU
-19GJ559FZT DI3LB8RJH
-19GJ55K9L4 DI3LBBDPU
-19HA78HFG7 DJ21SYIT5
-19HA7843LN DJ21T08L0
AVWVN8DX6 7I4N00U7D
-KK2CD5G7V -9TOZ0W7AW
-WBMHHHV33 -DM0F5IBG9
12AJ4O6HI0 38QWF0HCD
12AJ4P0GAP 38QWEX72X
-19I4O0874J DIB4745SY
-2U0U21YWQ 9UJQG9Y1E
-WNI8SZ59E -DMWNBV054
BCCRL2TDZ -5QIKGABCI
-GG80CNLQI -C65CJ7NK2
17JETA1Q2X -13MFZUB47
-19ICQRO7RT DJ4ZXZ433
-JHHBJRZGH BIEO899MG
-19I4VRCLQA DIBWLKJFS
13TDLCCB8W -3HHAQ7LRX
-19ICZB54CV DJ5VTDMWM
12AID9NE71 391OLOKI3
-KKLEHWSLK -9TQQL0AIL
-LAAGR7DXS AWDUJMJYT
-19I4P290H4 DIB7VP1MK
-JHIPIKQAR BIGM2ABB0
-WRAOEO4UC -DN8WJG34G
-BMIVMCGZF 9P9G455M0
18 29 0
-D26D6QQQF -BTKRKSMZH
-14UGE4RT8P CYYBBBSQ2
OSWHJNPES 19EJUZ249
-ENGXLWCR4 B37AYIVWX
-D26CPVDYP -BTKRDKPX3
R9HLBWZID 5T1H0XXY8
-ICDF5ATC1 BFIF3DNGS
8PPQWJCPG 8IYGECZOL
KF1V4S1O3 3PGP7SZX6
14EVF1JEJP -3NOOD0YV1
8PPR00TX7 8IYGDV4IR
13 33 0
-6VI2RH7CZ ABQ0UTDVE
-6VFXTGNIT ABPT0V8UE
TMS5S7XY6 5GICZH4VF
P56HK2QRN -744C0XXZU
-6VM85CCW4 ABSKTN4W1
ZOK1A853N 3LZ9AD9J4
-6VKMV44TR ABR4QQESG
-6VI6RTH9E ABQVRXX4F
P6YOW3KG2 -6Z319NRJR
-6VLQZQNFC ABSJ2RIP7
P6YN8BO6D -6Z31YIHPB
TMUGLKEQR 5GP6UM5QR
-6VNGYVQRJ ABSHYX7ED
-6VLGTS3MK ABSAML19T
ZW8O6O7WF 44SXXOYAS
ZS9E9WLTV 3V0C7116B
TMS33RH0Z 5GIDBOOBX
TJ8RU49QC 56F4DML59
ZU2BJIGXS 3ZGFH8VLC
ZU2NUTRMT 3ZGC9P22B
-6VFNLF26W ABPSKEMIK
ZOKDEYMYK 3LZ6D2BRH
TMYD113SU 5GZZOEV4N
ZW90657X7 44SV8CVFD
ZW8PMWX7S 44SXTJS13
TJ8S9NUJQ 56EXFBNCF
TM2Y62OWF 5EIJGUPHV
TMYALFK1W 5H0107LBY
P56H2D37I -744AMGPEI
P6Z4870ZK -6Z2YV5A57
TMYAP4C0M 5H004AZEZ
-6UMG2THRZ ABCI98M9Z
8UDTDD5SN 6KPEVI5JF
8UE56O9PA 6KPCMQKL1
TJ8Q6DZLN 56EXT0C26
TGPAWZ68Q 4Z6CAZHW1
TGP97RF0C 4Z616XBT0
TMYAPR519 5H02T9VPD
-6VKZUXO8C ABS3MR6AA
-6VN42SGAG ABSBE11PD
VEEXDFZTQ -5YC6WM4J6
ZW0DNN03K 448I86CG6
-6VNCUS2VR ABSGTV0K4
-6VLGUM4ZK ABS9WOKJU
TGND250A5 4Z0QJST5H
P6YIX3HMF -6Z3G0NPV8
TJ8L37T3P 56EKQWTUY
TMYC82RCW 5H029YO76
ZW902VL3R 44ST7HONP
TJ8J4TGAL 56EFX60RK
-6VO93MOX8 ABSRHRP4A
-6VLQFS5VU ABSI9KEX4
ZOHBHFXEF 3LSIC5LPB
ZW8ZNHIKU 44SS0HZC7
ZW8NOJ5R2 44SUYEINI
TGND4JIRI 4Z0R296J6
P6VWRA1X3 -6ZAJ5T2R8
-6RXMD12SC AA45F268S
-6SFEUU5ST AACUS4VPK
ZOHB9AA9P 3LSHYDYUO
-6VIELPZEM ABQ2LSS01
VHNS1WY6F -5RRMNR2UP
ZOH9PCONT 3LSISPK56
-6SH27F8FC AACY0YXCU
VHS1FPT1F -5RJ1XNOIL
-6VOBVAI3B ABSSF0589
ZW8LJM6AZ 44SLWWERR
ZW8UPRSWI 44SJNRIF5
P6YO1BVHH -6Z35RBX00
P6Z4BQFLS -6Z32X9HQ3
P56ABHMK5 -744DFT01N
P56HQUJLQ -7443IUKDU
TMY7XOK9C 5GZSQU6TQ
-6POVWV3LZ A94HHX7UX
-6RV332LRL AA3W3DJ21
VHNRWBN5H -5RRN6EXOR
-6VKNE36YA ABR4QBWSB
-6VI5VLQGK ABQVMBUM0
-6U3BU5ILU AB3TM4AUP
-6U5MYDK9J AB4224DL1
-6RVJK77T1 AA3XVC68E
ZS9G0GF9F 3V0KDA7TX
21 33 0
18PDZLITJ8 -1D9VRYQQU
-UR7YIGGBM BYF4EQY1N
126ZCMC54U 3AMHFFELT
10I8CVB3IO 3OPI75EYY
-BU7EALHAF 9Q8VU7KU9
-6UIN2QR13 -B82UFM06U
W0G957RUB 4XDLBSKHN
-TXXYUSBNG BV8PQJHDO
W9ACQB8AG 4VIKI4GF4
12A39HUEBZ 38WUF7PNK
-5UJMD399M 8XK11IF1O
W0G9MCYMX 4XDODS8H8
654BRR824 -9PTM07TEM
-JIWD0NYBB BIJIMO13V
-U0Z8CJK3J BVKITMS33
13Q7HRAZ6X -3IOE73ELC
13Q7IF2MAA -3IODY6128
W0G921TLA 4XDLCGK0Y
YRC04TRX2 43PK410GD
654BN9CSO -9PTM0MMJI
654DMLB09 -9PTLRW9PI
YRC08LIHV 43PK35WNK
-4N00CVKMD -7UI80Q6YQ
W9AC3FD1N 4VIKMZ504
W9ACM4PG3 4VIKJ0DCW
10I8HXPJVW 3OPV7W6PJ
-U0Z8LP8WG BVKIUMN4K
-U0Z8F2IG8 BVKITWOAU
N8320WO28 2IT064383
YVREQ9AKS 42OYOQIR7
-UIOD8NOAD BXHR1H5W4
-N9KHBZDHO -CSQ8M6G04
YNBWMND66 44MGENIAN
YNBWSXSXF 44MGD7XY9
14FYHWGK8J -38IV4OGI2
A3HQ84U2U -5YNNO1PAC
A3HPRKSDO -5YNNQZXPG
AB75U7F2D -5X9YI64OD
14FYHY31AP -38IV3UBWK
YJ6C4P025 45K5F1LWL
YJ6CGKNP9 45K5CCPQA
W3H89N6P2 4WQOCGU3N
-NVJ2E7M13 -CUQLHYFGH
-UTNQUARJR BYON1VW0F
-UGS4ZBG86 BXAF9K5GL
-W9W1BUL64 C4C0H7TTK
-UXHS5KICF BZ3LPZFPS
XLMZY4K7C 4KYNKRDMY
28 29 0
WTUPTOCH5 4A884WHPZ
WTTS7L30L 4A7UBGR6S
-YXCCWEQX6 CT70TZP7G
WJXIT518A 4CDV3FI3Z
ATQ2G6KH2 7H047RYFR
X4D61TGQ6 4OSZYBKDS
-14LLYS5IQY D2GZSLTB4
M0I5DO2Y2 -27QT0RTQ0
P1I7TP022 3727PB7Y
WU40I5Y2G 4AC5HJFRI
18ZQB6DWT2 -T92HCUCK
SOEPSCC1R -6C45SNVDN
-NE9TF136Q -CTWIRCF22
-19HO0W08GP DIZUTCKV2
SAJCY5PR2 -6ES00G1ES
SOEOYP2P8 -6C46CPSJ6
SOEN1ZSXD -6C46PZGMH
-KDAL0QKJ -AJVLD4HZS
SAJFMCCX4 -6ES1VRFJM
SF6ZDCC4Z JCHBJ4HD
17 33 0
-U3O0HSQGB -DEUC9B9HW
XL63CGCOZ -5I426RNKL
GVZH5PA70 -3X1WOHZ1L
-10Z7L09EYH CKIDOYR2P
MOSKRJNKS 64IJXPKHW
-12JVUBKC9H CQCRK3FXL
184GOKZWZJ -1WOYFIVJT
-WQLAF1JLK C64ZBH1LE
LW2XC4ZSK 4L7N7VIA1
-10ZSH8PA7Z CMQ6J2N05
-UWVFKRB1Z -DHEQGB0HH
-13ELD0EH42 CTJFQTUU6
SF6QH4NQM 566ONJOK5
PLQD40GRN -1ZE9X3LR9
CFQ2061B7 -8WMZ08XS0
18 33 0
EQA5QMR2L -52QY85D0P
LTIVVGV3G 69D86DEQ0
8S9TX5S25 8KZ1GFE8U
BDNXEWI5F 78QQ0L1IO
-EN2D74EZ2 B2S05BG55
KF1T100HV 3PGLHH0GM
FAGJF5GKA -4BMIDNQA7
-18QO9CXZXX DIJHA39G5
-VS2DQGJU6 -DKD30R75C
FAGIV6186 -4BMIII4IW
-D269933RH -BTKUEB0PC
FAGJ3KY8V -4BMIGEMRR
-D269TIWGF -BTKUFC7SI
EP44V0M5I -4GQ6RE5DT
-D19NBWPTT -BUBYENX8M
ANDU9BQRX -95BVVETS2
-TB06G6OZB BSQQ0RQKO
IJYLH91DU 6PZFZ0265
-C7V9YBU0N 9RZE0J9RU
GNZHHODVR 6YTP0NC8K
-TOSPPFVKL BSVIYVOCA
23 33 0
-IWL0IPCUW -9MXWXFDJU
-UTNQX3Y33 BYON392QS
-VNZIQF38O C0GJ7ZI6N
O2B54DVAQ 3UJ4YUTPM
9CX408T3N -63CEAWNTH
-VFNIHKOD0 BZKPJR2J7
-WH5UX7BA0 C54CZIAEW
-WH5V0P9D2 C54CZNVXY
CP7DDSP7R 7EW8O9L82
CQMTJH90N 7ERE3KFNM
-UTNQW1J5K BYON1Z8TY
YYO9O3AA4 420S86NDM
YYO9OQPQZ 420S84PIP
-T8KMQH79P -DC3KXTOZU
-VNZIZPQR3 C0GJ8Z12E
-VFNI0KKYI BZKPHHGKE
-VNZIRXIXN C0GJ7OORW
13S3VXIKPJ -3HYMBAW92
BKH6T8HWI -5P0DSIGTV
YYO9SLT1X 420SJ0ASD
O2BDHCC6G 3UJMPHJ61
14FYIA3342 -38IUZ0VOG
14FYHZZSH7 -38IV37NB7
-UIOEPPSE5 BXHU4K1GW
-UIOEK4KBJ BXHU3Y75H
-WH5TWYDL3 C549NDE0V
-UIOEN4TVS BXHU105PV
W5GOOX7N1 4WBP2CKQ3
Z29B9I2MP 416WWH34J
-KDRKYN549 -9SZIO9I7H
-KDRL447W4 -9SZIWD0NV
14FYHTGTM1 -38IV5X5QK
-IWKLFYVX6 -9MYF2Q5XU
AS0BJB0WX -94Q5I6NRD
-UTNQXLDQQ BYON391W4
4ZGTYMW8K -9UVSYFR9Z
-UGS3IX487 BXAC7NQ5J
-UGS3RL5J6 BXAC8LLPW
-WQ17LTMDJ -DN4TPDTAQ
-WQ18EWUNG -DN4RVBYTI
-WQ188BPPD -DN4RUQJCU
13S3RRHULY -3HYYSXUY7
W5GOE747G 4WBLYTNQZ
14FYHOVL2J -38IVNOA9B
4ZGTRTKRY -9UVSYTTLD
-KDRLA606U -9SZIX3AJO
W5GOPQNU2 4WBP2555H
BKH6OBKXT -5P0DU82HI
BKH7RUAOZ -5P0DMVK73
BKH6HW5ZT -5P0E68XN5
-VFNIEQSJ5 BZKPJGAZM
-ULUNDYQ7P BXU8EHYW1
-ULUNBE22H BXU8E7WW3
-WH5UXKRK1 C54CZJQNS
13S3VRIMIU -3HYMRYA9A
-UIOD0WO5K BXHQZHW8Z
-VNZINM23V C0GJ7OUDO
4ZGTUTCPH -9UVSW5Y6O
-ULUM3JP5K BXU5CW9X3
-KFNBLKW4F -9T6PGWPDX
-KFNCD3BSN -9T6PK06DN
BKH7Z574X -5P0DKV312
BKH7ZXT0K -5P0DKKNWV
BCVATM62S -5QFABPBRZ
-KBRCKXWP3 -9SREBLUZZ
-JVZMR52YG -9QYTXW07V
-WDEJOXRZN -DM0FB9N34
-BJFMUQ7FC 9OVAW5Y23
13RX5U7FV4 -3I1682JRG
-CMAI18JKS AVUZRSID2
-WFZYO769O -DMC6RNT6A
-WPNDU3ZIV -DN3IVFBIX
14IVNBDE86 -37AYNVHW4
AUBU8QGRQ -5TTN2CAZ6
-KBROE0GVF -9SQZOP0OI
-K8RNWSL09 -9SFAMTHIX
14IVNK3YC1 -37AY3Z8D7
14IVNMORXZ -37AY2W7VZ
14GHT021MZ -38B695GAG
-K3M2OC2WZ -9RUE6QTOH
-6XXDZQHFT -B8FLQNKOT
BCVDH1G4H -5QF7DMMGW
A5L61PTAQ -5YA703Q6U
-KJEADG8U3 -9TM9XIF3G
-KBROK21UL -9SQZDQPHI
-KBROIQ83Q -9SQZDLBHR
-WG0Q37JK5 -DMA1WVMUB
-JTY28WRBC -9QR3UZ4D6
13SAESTSFU -3HW5GY3KI
O3UO65D97 3TY6H66NR
-WQF3WBFTA -DN8EFYKKU
-JPPMVQRVI -9Q98D4ZAI
-J52USN796 BHA3VNIAB
-J52UREOJH BHA3VJC2Q
-W5KK59FGZ -DLDZY6025
20 33 0
-C7USQDYD2 9RYZ7MS8R
-UOPVW54DV -DGOYWRMJC
-13VNR3ZCWN CYQ6U5634
-U8SL99YL2 BWF3ZWB5B
-IVFBX57OU BGHNHXYVV
-UEOZ88CFA BX29I7WCP
QQZO3PRFI -1E3JI0X8I
-UEOZSNCJ9 BX26O772Q
-UEOXG13S8 BX26F0E9O
-13VNR3DTR3 CYQ6NBL18
BU10UBSEQ 86QHCVDN0
BU10JSU3L 86QHE81RO
-VD0CHW45J -DITO5TFGV
-U8SMXUGHW BWF73CQ76
-18UT73NK2S DETJ55TFM
6FCSY82MC -9OKFEC23J
6FCY2IDL6 -9OKEROUR8
X6FCYED34 4OCKFRPJ4
9VVEC61E2 -98WC0OY7H
-8OOU5BA73 AH9SL4996
13K4VUKE4V -3KXXWAQEH
-S7BBZKAU2 BOEBCUGA3
YSJ0H8BGR 43FPGUK5T
ICBXTHV -763MEEKC6
-8OOU6GMTJ AH9SLTMMF
13K4ZX26PY -3KXLRBQ60
-J1PPO2651 BH1NR1BSQ
27 33 0
12AID9WWV4 391OM36S3
-WOE698U1D -DN2G4DKW2
12AJ5ESEP2 38QYILVRJ
-Q99LZSUB -AKJ4169C4
-KPPO2OGCI -9UBQST0ZC
-KPPOBPDX2 -9UBQTTDQ8
AQ44KMAMV 7GYZUFBJJ
-WU3C1GE9S -DNJPTLL57
AQ3YRS9CD 7GYUB0WPV
12AIDLM0QS 391PIV7G6
-19FQU7C3G3 DI06Q8MXR
-19FQU4UIWK DI06HA6IB
AQ3YUMYBA 7GYU6UJEI
12AID9PL84 391OLMASZ
-WKKTZEZ3Z -DMR7R5252
-WJQTT5MTO -DMKLQSSXI
-WU3C56ZJ3 -DNJPI5KCK
-WKM7F6HST -DMNCPTHZ8
ARNW2EM5U 7IG9M6G4N
-WU45S7VFQ -DNHDLHDT6
13TDLCE1MF -3HHAQ1NB3
-19FQU7CVZO DI06Q155V
OVPJ2VF1B -687OQM5R
-5GSYEL30 -77435SNW3
-19EUPD06QX DI8VFS3IJ
-GL63XJSP7 -C6HDYOFFJ
AT54AWDM2 7GMTGCCU8
-2VEWTAEZ8 9WAP7D1BZ
-1VD25U8PW 9SG9Q6HSN
17J5NHT5JJ -145109JJT
AUA9AVFLZ 7HHHM0IB2
-2WMZBOHJX 9WXL0SCM6
193U69UGPE -LPB6FBP5
-J81BP0YM3 BHLL0N8M6
-3IXWLHZH3 8LPSB77Z8
-2XU50RHPE 9WJYAHE9Y
190FZX5ON9 -WQ11LZC6
OZNURHCJ8 2JL3G6V2
P1RRE5HDC 44G1ZSMD
16 29 0
L3XCVZYF2 6KF4NCACO
-S8WZ9XL61 CAIT8I0QV
-S8WYZ5IA8 CAIT66S7D
JN3XPTQBP 3ZX3BQIDP
-Q5HUPTGHW BF31EEHL7
QVHEWGEJH 5G56WW444
21 29 0
-4X4TRO1ND A48CNVXO4
YRBVV3X25 43PAMSC0J
13ZBNOK0JJ 2ZACBF8E4
-4MZSW0WUE -7UI9XNYI6
KRBHFAK5X 3M0AL9IR6
16Y3I1L6Z4 -2LSZIEFTY
17L4NE2SYP -28YTF27OU
17L4MXFJ0W -28YTP8MO4
-U0Z9Q9O29 BVKLR5QMO
YRBVWL1SA 43PASNYFQ
16 33 0
K9I3ATO4V 52E8UCAJO
B4PEPDNHY -58QQOF7U6
JMNJ812MG 3Z5AYPCU9
II5EGUTG3 4CQVGDW9N
-Q5GSQH2A5 BF1189LTD
AGV6FKDND -5W9AFT28X
II5CLA5GG 4CQW0GQJM
-Q5GUWGIOS BF11GUUO3
9GOP5I9RV 6GDQBKIK4
B4PBC8SYB -58QRD0REJ
-Q5GU5R6L1 BF11DWVA7
K9JPAPEKI 52H39VLRX
-S8YB1ACYA CALIE7MNI
-17CTN6DNTG D8KDQUMR6
-S7S9N70E4 C887C680W
-5Z2GOJ05X -B3JC3J9GB
-AH0OR9VSX -BLJHDMCRE
BEJ8OTHV2 -91L53B6SE
-SQT8X5GI8 BP7HT4BU4
-XI8KHG5CJ C7H1MDAVM
-11KPKYJGGX D05FRM3BO
-W78BI3244 C2I6B1YE6
8S9MV07ZQ 8KYVWA1AR
8RRPB0TBE 8KKPKKGU5
-7BW60GZKH ACWXXTOUU
26 33 0
-GM1F27E2V -C6OP4ZUPS
OUSWAA0E4 -7VV9BY12
-WWW2QBVXY -DNRLD4HAC
ACBMTUNGX -5X2SR12P4
-J7NYK3P3S BHJXC8WV1
-WWW291V4P -DNRMPA9O5
-IYSKPJUZ4 -9N7JVW99L
ACBRIWDVL -5X2OGML9S
AT2ZLFTCZ 7GV5K1RZT
-WLDBIOPL4 -DMPRC9GW0
ACBMMOPQU -5X2T0EDIQ
ACBRS4ST9 -5X2O8WEGV
-WTMKBB7DO -DNFT48AE1
-WWW2F9X43 -DNRMQE7N0
-K33WOPGBD -9RRT6AKZM
-J7OD2RNVI BHKHH75ZT
-WLDBIBPGT -DMPRBQA9J
-WO2D28VCE -DN1IZWMM1
-K33WNS3YR -9RRT7SCQS
-JF579Q31R BI6S0UV16
-WTLOHU2QJ -DNIB30VN8
-KG6YAOVD8 -9T9C3HUUX
ACBS1CEZP -5X2O0AO8H
-KD9325LH1 -9SX05AG56
-KD93021SU -9SX051XU0
-WWW2BIEYB -DNRMKK243
-K0SGT592W -9RIDR5CNK
-WWWE0D2CJ -DNQPE8H1V
18Z7WKSREP -UM6RJ68P
-WTLOIC57U -DNIB3HBQ4
-KD934GRGG -9SWZY3HJ6
-JF57AU5A8 BI6S0STE4
-JF571BF5H BI6RZWU1M
-WTLOIRRVB -DNIAZD2RG
-KAT5T3X2I -9SN3BXBWI
-JF726CKVG BI9DM5XPX
-UNGC7793D BY0HQF9Z0
-J2O5ZIL9Z -9NMYCLXIU
-KIAVMSF7Y -9THUQZFOR
-UNGC8EZSH BY0HSQU22
-J7OCXODAR BHKHABGDH
-WTLOHU28G -DNIB3FX55
-KD9340USJ -9SWZYCS4Z
-KAT5SMAH1 -9SN3BWVAX
-KD8RIMS7Q -9SXEPLX98
-WTMKDOF45 -DNFSTMHFR
-BO4DZRMSC 9PGT0XPGJ
-J7OCXPWFE BHKHABL2N
-BO4DUOHHI 9PGSWXMOH
-WTLOI9DRT -DNIB3H5PL
-GM1F4PYBN -C6OP3GBZJ
129T6R46SR 39GZT6EKE
129T6QU1U8 39GZTAYYU
-WTLOIAGAG -DNIB327O6
AT2Z5TJXG 7GV542K2S
17LNIWUNTB -10EOZNQ2B
-KQ4YAIQYS -9UD5DN4FA
-NN1ALHIED -CTYIXQ6TZ
-JI8HIDIRI BIH8J51WY
OWJLAEOUH -85E6W4SE
ATPHU5AP7 7GZKE2TUT
-19IHHVCM9U DJ4FIG3X9
-19IHP1JCA9 DJ56958KY
-WFQS0LIJB -DMBG8EP3U
12AIIVWOB2 397WYX854
-19IHHTGV9U DJ4FJLSQZ
X12YOE302 4PIUSV81U
-WFQRYN0F1 -DMBGAAQMQ
-19I9YVBMX8 DICKJRJY1
-19IHHTPJAB DJ4FK4YKL
-NN0POSRNG -CTYEIYXFN
-2251YJODT 9SHP9PJRN
-YZ2MZAMNB CU2XTSXDE
-19I9ZWEL85 DICOE56ZF
193QW0ASCV -LVUCG8DQ
17OMIKRQEA -P3EX9VKZ
-19IA84OJMW DIDIU0H81
-19IHHVMVTR DJ4FJA2V6
17KFLGF2J0 -136JGNTCW
-2B4U8NQS9 9TGI5RJKP
1910MRAY3V -VDNKFROK
AQ9AG6LEY 7GSW46ZNI
AQ9AE9X87 7GSW66VWW
-19H14YHPMW DI8744NZI
-19IHP0SZW7 DJ5663XEE
-19I9Z0577L DICL33BKI
ATPHU54QN 7GZKE248C
OWJLH1S4J -85DRBE1B
-19I9YV7LBB DICKJNQM8
1915RX7JQ3 -UVRW167W
27 29 0
-LAAMFV24V AWDUTGXJ6
-MYRC59848 -CRQ6EMGJQ
-MYQQEE0HZ -CRQJG8HZY
-LABDD5D5D AWCVY4G1V
-LABHKMFSF AWCWEUG9F
-LAAN99SZK AWDUXG869
-LAAK5HP3H AWDUXS2Y0
-LABK8IDS6 AWCWR0JJ9
-LAAI1CKWW AWDUOZ3O6
19 29 0
123PE5LX1P 3JT2J59JR
B7XJWQCNR -92MZIKXP0
15CNQJ8NCX 2HOUT2JY3
SC4NCZ1B9 5LYWRSZMH
SC4N4GTVK 5LYWTDZ20
Y6NFZJ5D3 4E6BO3262
Y6NGHXZRB 4E6BM3FDX
Y6NG76L8C 4E6BOMW7R
10YMUVU882 3UYI81SS0
-U5ZCHOLQJ BW46RY2GP
123PDTK9ME 3JT2MII8M
R48UQA8UU 5TZDDBGKE
15 33 0
O7E7NDBES 5VZVJM2X8
O7GOTD71Z 5W53KE79V
JILV486HL -353RZ7FZX
O7GIYHIC3 5W4S81SH0
M8QFBK7U2 -37X73DGNH
AKOOPYQ39 68H1OMMBS
GAE4X4CQ3 -8DMGX5GFF
-8H0RQ7IP7 -8D23RDTID
G82W4ROHZ -8H31FD31T
PB7127JAY 3C7NKCFQG
OFMHR95WN 6DENGC05M
O7E7BOEJ9 5VZVLHUNP
OMUXWUC2J -2E63NRE3V
3BAMH3D6R -A1V81KKGE
17 29 0
11O3SFGULR 3O55CMZ7R
-WPRJZMD4B C4GA9ANCI
-112W35G8MT CYNWI8WAR
MXWS6KIJO 6MG4JQYUT
184M3AKX3W -1W6KLCDY7
L945NFFXC 3E9DUEXVN
17OQMNIDPR -26PZ03I0J
11O3S5R91U 3O55GS1QL
-10Z7CWZZT8 CKHKSTUKS
19 33 0
-U5ZCJPH2T BW46QA6SE
-C6YJKOBI8 AU68WSORK
Y3ZUVWWOT 48YSUD6FF
Y3ZYL1DB9 48Z1CL6XI
-19E84DCJ6E DJ7UXQ7IM
41OWVGPQ9 8EQTO1LF3
-AM4IMPKAL 9KKB26112
-U5ZB3JHM7 BW43QNW6Z
-82YBWMGOE 98J9YWBTZ
-EER6FE94T -BYECK9N3U
-EEFHEAZ2J -BYP3M6192
-GX5RVV13A -9EPBY3T8D
-ABIKZO016 ANMJJPPRR
Y3ZZKFUD3 48Z189E0X
-GX5RU8JI8 -9EPBXVLND
Y3ZW38SKL 48YSKQC0R
-U0Z9TQ6CI BVKLUC7F3
-89MJ2MZ8Q AFR9OQIN8
ZZ3N6RDTK 3TEAQ7ZXD
13H2KGL058 -3M20MBXM8
29 29 0
-R5ZUO5PU -AIQMMKOAF
S928SDU9X -6F9FIBA3X
WZUCNEMGM 4NXVK8YYR
WZUCLAQJT 4NXVKPV7Y
WRFPE6PUP 4PU9OOC65
WQDNN7O6X 4Q19SP0PU
WQDNUGOID 4Q19R3LVC
WOFPKNELK 4QGN6K5K7
WOFPMBX8X 4QGN66VIG
WSQP76W3P 4AH1EZSN6
-1Z49GO0L8 9SURIR9TW
WT1XYS8J5 4AKIYVGH7
WT1Y7W4ZA 4AKIWVBK8
WRI8LJ7RN 4PSDTQYOU
ANK3E1PJ -AEGNUU8RG
-R5ZCUVPD -AIQMKQK6N
WKULCR1Z0 4CCTNTWDO
WKULKADWP 4CCTM6UQ2
-HLV8IYNW -78U1V5VXL
-R6048JWQ -AIQMNLSLJ
-23WO17D6A 9RR35Q7UW
SPOMND2X9 -6C2GAO63C
WTO71DEF9 4HC9PZX95
-37EJ9T4KJ 8KUS7W7VP
WWSHUNMJ7 4OMC0SCUS
60SWMOZY -AGML8OQAF
SMJ49HA39 -6CH7EXNR0
S8T0QRJI8 -6F4A2GT1M
1A3WS0PS -AFIXBLAU6
SFD8IK4V7 M84DCAR4
SFD8IHNP4 M84I69HH
SMJ4Y0Z7Z -6CH7GZRRL
SMJ42VTQJ -6CH7MZXFQ
SMJ4KIG05 -6CH79TISV
-29XQGU5Z2 9SEDZENTW
SFD7BNREA M80ZTU03
SFD7BQTH1 M80TU456
WRIC0YBNP 4PSBJXMZC
SMJ4T5RM3 -6CH785VO2
-M8S3Y2WD -AJRZ0OHNN
23 29 0
-IWKLBX4VK -9MYF2DL07
PVDD7B2NJ 2TIQXV6JK
-NVJ2KRVG9 -CUQGWDL5Y
-ULUNJM9Y3 BXU8FBK2M
C71AZLQUG -50OSPYN8N
29 33 0
-2BM942ZXH 8G7EIUYTV
-30F2IU7YK 9WTSJBRRI
S8SNEEDWN -6F42OUJUF
A7YM1VWQH -5XUXMMXDA
A7YM2Y8FC -5XUXMG28K
A7YM2YCFC -5XUXM7JOV
AUA993TFH 7HHHL1VL4
-Z3MXLJH6V CDHLRMEQF
-O2IP182ZJ -CVDI08TOT
-O2IOKPC05 -CVDHYQG0M
OXS26WYIX -5W19FIET
S8BDDC3OP -6F78ST5GC
-L4UT19BP4 AVR7URQWK
-L4USV40J3 AVR7U24C5
-Z47V5NGS7 CUE561AE2
-2MAH1EX6I 9VIVDKENR
-21GSXUIU -AHU1CGVQY
-21HQ0XPZ -AHU1G5WZW
OYSJBI8W9 BNIE4
-O9JLTHVYA -CW0VOKPCJ
WPX6AR9OU 4JRWPP3JI
WTULNZOKF 4TEXPJ916
-YMY8FNFWI CBP6RGFN9
-G5DMDBK5 -AJEPQ5UKH
-GA0ZSKDJ -AJF5T1QAF
-GA1ISB6Z -AJF5V5RL5
-YPHY5QV1X CDS5HRF85
-O2VGMDUVI -CW4HI10YH
-21G9QH1M -AHU19NF64
-21FT1T0Y -AHU17SBY3
-G5QFWT5K -AJEQYHSGG
-G5R75MK8 -AJER1IV7D
WX002J6AS 4OKMF2HUA
WWZZZ5SW2 4OKMFTF3Z
-YXW7E3I59 CR8IXM5TM
-YXW7KWJYN CR8IY4BH3
-Z47SD7PJ2 CUE5VY8IS
WLJ8MBXH5 4C7SIB520
WZ0NWMCP3 4SVGM3QMY
-Z47S77ANQ CUE5XDHHP
-29IF0ZHGO 9U5T9DIAZ
-G5XSVEM5 -AJERO0SBD
-G5YEL1DS -AJERQFPM2
-G5BR507Y -AJEPJNZ1H
-Z47UU7S6G CUE58IRQ6
-Z3XRJH655 CUGI7R8YB
OWFSVUK4J -7Z2W9MT8
-MUC52CVMB -CS3GUQOGS
-MVCXUL0CM -CRF2WT7XQ
WRAOLARQI 4PU03L3WY
28 33 0
-2HB3LZOKH 8H1I0UR26
-19I2JZ1HRQ DJ6A4SD5M
-WFRKJP8XX -DM985570U
-WFQS0HJT6 -DMBGAFALV
A88F1Y6ZU -5XT635D1V
AS2DZ24JP 7IJ4M5UEZ
AS2DU6U4L 7IJ4L8Z28
-DBR3AJFC -78AP01W0I
A88EOZD3J -5XT6JRBAH
A88EM8N8P -5XT6K8YZZ
-WFQS14X2P -DMBG8F0WW
-19IA74F54M DIDF3H8Q1
-2NBEDI57N 9VFQWHJ18
12AGQPS58L 392WXN0LB
-2NB7NH8A7 9VFQ163OU
12AGSTMG6M 3932TO1WB
-YR28RY422 CDWPXCRSO
-Z0ULTX2OX CF0E6M14S
SLIKC7H4G -6CODNOVRH
-2GAQUDAMT 8GW7N4W02
-2VJMMJOZJ 9WTEJO8PR
-Z0UQA5NDK CF0AY6YDV
-UCX0KOM3 -AJ3K1E2Y6
-2ZC6TZNNI 9WWRVUM1R
-YR2CD29EU CDWS6MRKT
APXPM4M5P 7HI7DLB4T
-YR2CQMA5K CDWSA02IG
A83W1B63G -5XTZE4NSD
A83W2HEVL -5XTZDX3S4
-YR566KLQE CDYJNZ4AL
-YR2CPU2PW CDWS9YHPV
AU81ASQWY 7HGKJS7PE
-1PDU45MRC 9RT60R42N
WOTEXBB0G 4QDMP2IET
-YR5DI32GV CDYO7FEM0
-20DST49VQ 9THM6BR2I
-1WRDJCU4G 8E09HLT1K
-1WRDIHDRU 8E09HH4VX
-YR5CY7A72 CDYO181YV
ATQ74J7WX 7H126CE17
-WGO1BY96J -DME3Y3236
20 29 0
BYHFW41M3 865UXVM9W
13I6TTU9F6 -3YD3CDJHU
194274CILQ -GN2JKTFZ
ZGTOIYCHI 3XRRC9PJ1
INR461PLQ 6VZMMFEYZ
18YFDZ62Z4 -1081R50S8
19437JXJ9H -GJJMAW2N
14 33 0
I7165RLCA 79F2QRDEJ
9BKLCJAMB -9BI6RVR4H
9BKEYZ4IL -9BI7LBM9M
30 29 0
WKC4KIKAB 4CGULAGOG
SDFUFLM7Y -6E81GFG3F
SF05H28Q2 GZMC4GZK
WQAZCRZ92 4U68VJ44O
WPWCMLB2D 4UTCOUHR6
WKIFNL6GA 4C9AQ4DFL
SF05HHW8K GZME3P00
-YYVUM29ZM CCYFKFTP8
-Z0WJQCK8U CEYYNH0N2
-ZQA1R6L6 -AJPA4O4S9
-20EMONMER 9T6QDCB5W
-L39X0COB2 AUIIID3TA
-L39WWVKQO AUIIHYPAL
EFIILURFX 5F7B3FWE5
WTJOUYTME 4AGAN0PJ3
WTJOZUAZR 4AGALY2SR
WOTEUZIVC 4QDMR36UL
WTA2F4KVX 4ACS61OZ8
WTA2BGTMT 4ACS6UPLI
WKC4Z23PV 4CGU6IPWT
WKC4W3B4N 4CGU75XZO
-YR57G6SS1 CDYLCP1KL
-U62GGV3I -AJ340N0PL
WLBZRKSXW 4C91AQR3Y
-O5G6OAUEN -CWCWCO0JP
-Z0WHJI7MB CEZ09S8DG
SP84CC3SA -6BYQ5CA6T
SOETCDDY6 -6HPDO1Q6G
WY4IRIM4S 4T1WC4HLE
-PI9EK9ZX -AIRAKCT5U
-YRX4O9PH9 CCANFT0IS
-YWA6ZY0LA CR5NBK7EP
S508BSF73 -6L7AWMNJW
WY516CQJN 4T1YJ56BI
SA09OBHDL -6F2Y8T8MS
SOQKZMDJX -6C983WY44
SOQLQTR54 -6C97YNU6A
WQMZZNTG4 4PZE9DMGB
WQMZUL1WK 4PZEAHU34
S9PB3K9CN -6EXYTCNU7
SP5O3PG50 -6H6TGSC7Q
S4OOHPAYL -6KYHMXQN8
S9ZZ5YY9W -6F2SUSSU4
S9ZXGBSKH -6F2T6JLXH
SP8PV5GKO -6BYD2CH03
15 29 0
1137RFRYHD -4DTMCBUQT
O7E9KUIDG 5VZZHX36N
-PK24TV89P -D08YAFQM1
-8H0QO4J49 -8D25F496J
31 33 0
-YXWFT55CW CSQMTNWEF
-Z48KP3EJX CRPINCWF1
-Z48KZXFX6 CRPIO5OP4
WX3O8PRRI 4OLBEHBE9
-YXWH703CS CR8NF9O5J
-Z48KZLU93 CRPIO26HY
-O2IU2MZVC -CVDTVDKYZ
-N2IT3T90L -CS2LGKZ3U
WY2B48K2A 4OC7NH5RM
-Z09NJEQF6 CEWJIMQVZ
F4K7MTQAC 6D094SDCQ
-YRP3NAJQD CDZ6R3NP9
30 33 0
-20C7K2CFZ 9THI04E5H
WXNC0RF49 4OFG0DEEH
AT3FFBL22 7GRTEFBQP
-34Y3NA49 -AHYG2GBO0
OXKTUYUI3 -69J3BAJ5
-D0FFKDZE -AJ25AC9X9
-D8OOMJG4 -AJ2ZUDHA1
24 29 0
QHIURTGB9 2GU17QU7H
-UT7SKHIN3 BYMWTHR0I
6YXR4AS9 -AGQSUXMFM
-JJYK5H0KA -9PME7AV2D
-KIN6J5H4N -9TJ8FDIT4
-19HC1N2ZSL DJ2GE7KHB
-BNVXGO48G 9PFQ33NKC
A2PHNM8LD -5YSOT0416
25 29 0
6T4ZHLKV -AEW96PPA0
-WQG4AOWOI -DN5JO0795
6QGSZ2A5 -AEWN78JAR
SF7XE9RCT JXY5UYU0
-J24VNMUHQ -9NLEF9X52
-J24VJYULQ -9NLEEUV3B
6T10G5WX -AEW9R2DW7
22 29 0
-11EXJ4VS7X CZRPQPGQZ
9VVEG6SGI -98WBZTRKA
26 29 0
-YPOS5JBC3 CC07KBWUU
-JUQOGFBRY -9QUCBO37M
-YPO9M3B87 CBZUVJM86
22 18 0
ABVK9WR9S -96TS33NEV
-SJRROTRPT BPRI2QQN1
-WVZXPJS40 C548W3M1H
A22CB9G5Q -5YWPVEZ4V
O6U5IX47Z 3STBML6NS
I0DZ6IOB7 7CTJMHL0U
W9AC36A48 4VIHH1BED
A22CTDSC3 -5YWPDKSVO
KROKLE2H3 -3ND105KVF
-V65737ZQ1 C01C4LYXN
-RMW77BG64 BM5GQ39GT
-DBZYGNU00 AY3I6ME27
-17SS2PHI9 -7CUADZQDB
-17SMSMZBP -7CU9LVMRV
-RA94BEVQM BKR9W0NHW
W9AC9O07M 4VIHF8IW3
W9AC0FJRG 4VIHH70KA
PKZYYHFY5 64X6W3PMC
Z9EENVN5K 3ZIZ4PV8H
W9AC7RI4V 4VIHGLWAP
-PE4XYMEVQ BD6TPIDCG
IQPZS7GWI 6P2OHSESW
YRBZVRPC0 43PJULHD1
-RA9417Y3D BKR9T7JAF
-IULIDGW1E AL5CYRWY4
BHEH1LSY7 -5PL2YRLV3
-WWU3MNJPV C6T84N6SM
UREW8ZY60 56LT7GBPB
9KEHR4RUH 8H1H9MDEF
9KEHVDXFF 8H1H93CXW
Z9EE80VKB 3ZIZ09QWD
JOD4KY6UN 6KGNXHIH0
JOD4ISWNM 6KGNXS9IU
BHEH2DPT1 -5PL359NE2
-LXVK4XQIY AY1UL7YQL
-12J8AZYYBZ D09DUK2LQ
-QTCGSBSTN BIVZ18PQG
-QTCGL4HHE BIVZ0FZWW
-WWU1I353A C6T4OB1MH
-I4JG3YARV -9JPQBL7NI
-OKG8MVUNY B9UXT8F8W
-WK9NVG3L7 C5GF76NE8
C2ELC8T3K -8YLQ0JYZX
-BVZI4NXDU -8SU09EPJ3
K195W1NN0 6INQWUWL7
-BVZI07BKQ -8SU058V2W
-NM9I4E6CG B5ZV9AF9K
COK0L1PG4 7EYFIJC7Z
DZDK7RRNL 7A6NWVD4R
-NM9JKVQZG B5ZXUNEXO
-I4IP96BW2 -9JQLVB1TX
L5ECS1571 6CWXFWO6D
11JH2ILQLX 3I80TFJBW
-LYJCEE7PE AZ6HVKC7U
-SJRQET8H5 BPRF9PDWY
-SJRQB9Z9P BPRF9BFWE
-TI9A8GHU9 BTJ7EYQ49
-TI9ABYM85 BTJ7FCH6U
-17R6DQATR7 DA5NA75LQ
-8TUMBH42R AHSF5L1KI
YRC001TLB 43PK536RE
W9GM5GSPC 4XW6O4G8A
W9ACBVXVA 4VIHELKSO
W9ABY6T01 4VIHHI4XU
KROLED8ZQ -3ND0AS9PA
DIYYWT212 7YSX68BN1
-RA92PMW64 BKR73EG0I
-RA92VB7SR BKR74104M
-OKG8OCPFG B9UXT2X74
12A8SLVB4H 39CDPQCKI
1HY8W1N1Q -A9P2PH1IG
C4RIOVR3Z 85CQ7TO04
C4RIKXW83 85CQ8BYY0
BHEGXCNLV -5PL36FGIU
-4MZUBFAOO -7UIA3C4GE
-PE4WJ38VM BD6R1GH82
VTYDTZQRX 4YQLKF4MG
118GUKGT77 3I4DQDTQL
12RU5B10LH -3UW26OL7M
PA3W9DZV9 66RQERAQV
9VVEX6B97 -98WBK5TIX
18SVDY9GT4 -18VZPE9WJ
JPV3FFTBJ 6RNXLVC5Q
-BQAFT125J 9PR832PJ4
F7OWKNTMM 7DJP43S22
EAJG2JNAE 7GPHLRJKP
12NC34SJT6 39FVH8X0S
Z4MEF6TUD 47VTIJD8U
-HE0HLJCS 9N8LROG4J
23 18 0
-UMR9OFWXK BXXOXRS34
C1YG022DM -5LQP2U4U2
C1YMF5T1A -5LQI1BU9M
IHDHZ117M 6QBX6CA2M
A56CTQRDR -5YCU6C0KH
-UW940YPHN BYYUBE17N
BOZGV0BIV -5O65ME46F
BOZH712T0 -5O65KPLIR
C1YGHTFPL -5LQOYDX5W
-WGK3EBZ5N -DMBU1OJ6T
-WGK3I710X -DMBU21BD1
XQ3VKO9MH 4JYHG0Y0S
YUQ6I4GMW 42XJ33LPX
YUQ2DVPSY 42X9MFLA3
YUQ2O6UVL 42X9K29OO
WJ3SYISLC 4TF7CHZYI
O0P18HKBZ 6EBLIEC9H
BOZB8NLUH -5O6BUOT0D
-TVCEQTDZA BUYJ3UKSN
-TVCEPV12Z BUYJ3QU5Q
M1B6TAA0D 6PQLTR7ZR
-Q5OVXCSHA -D27AE6D5S
BOZH4CVW3 -5O65KF7XI
VRYZG3ZYF 4Z5DJSPIH
VRYZNLO2W 4Z5DI8MIM
S386OUR94 5OZX3DED6
Z3UCCEYPF 40TNRAUUQ
BCCLVKTRJ -9221QITU7
W6O3UY9U9 4W2IU6FWW
-TC3YBJVFC -DCEU5K0FV
11MUDI471M -47ZUBVJ5C
-TYOF7NF4P BVBLDN24Q
-TYOF3QFZJ BVBLD7PXM
14H4820JTM -3MR1KA2LH
12919U2P2D 3926VLVR8
A56CFAHNX -5YCU86G6S
A56CWE9OP -5YCU54K45
12L6UZ6R4N -3X3ZK721X
A56CT9FUT -5YCU6F3UC
-19H08LDBAZ DIYITX74G
WJ3T7AL3L 4TF7BV88G
C1YMQ15DT -5LQI56D50
O0P1839GZ 6EBLISMVV
A56CGLSL2 -5YCU8OF5P
-Q5OW0TH0N -D27AECQNY
-UW92PHWQL BYYR9DRLD
YUQ2OE4ID 42X9K0NQA
YUQ2DOHX0 42X9MHB7U
-OSCT9F3FK BAQXNCNX7
VYTOYTEF6 4XPVHH50W
-JWDG8IKHK -9R0EA1OKL
-TC3YEIDO1 -DCEU5W0PV
S385N0Y8Q 5OZUF13LE
G3E75AE9A 71DKQHPJG
-R000DTMV8 BJMHG69O0
-SQ2DX8VUB BQGBQGRKF
-JWDG37YIR -9R0EE60PB
-TVCDCRMNR BUYG6WMPI
-TVCDBK0EF BUYG6RVSE
BOZB0QXUR -5O6C0NQUN
-T9HMCWUNL BSKOTEH4F
NF20J4AHY 6JI2LFKQO
YZAUR9PVR 41VKKSSL3
A56CNQ9AN -5YCU19PG4
-R3LFWZPWL BK0SOKLB1
8SFAS0700 8JJXLG52X
FLNBUYYOD 7NMWOOFSP
12AALEUJ0I -40NY1P0ID
KLZ1JZQE3 6XMX23J44
13EFYV3KRD -3N0BNG47A
-RPNLXLI9U BMGEU9NUG
-RPNLVJOGY BMGEU1J6C
BOE4Z0ZU7 769H9SXUN
-BNR056QOR ARUVLWKL0
11UCBPWBIH 3CIS63DTT
-VABTI0XFT C0HN5L22J
-VABT6SKE2 C0HN4DAFQ
-BNR06TIZ7 ARUVM293A
YUQ6YPJWU 42XIZACTI
VYTPGHCYM 4XPVDGT0E
VYTP2HLNV 4XPVGED8P
-ULULUU4L8 BXU5BUWOI
M1AB5K6JE 33OF7IW9X
-WQ0D3JCAV -DN77P0PMY
-J5QEQV1FL -9NZJL34LA
WILBLZLSP -5QADQUVL1
WDT0B339U -5RAOOWK48
PORX1XRMZ 2WXQOSXSU
-ULULUU289 BXU5D01PW
-45SYT8GFE A1DT4GK53
-N7X13LEEH -CTBR2KJD6
26 18 0
-K8S118IGV -9SEUITEJI
HXX92RYNS -4DADVZZ96
-KJEKCYH0R -9TLX5LSKL
13VGHLY7VA -3GP1QP84W
17NRZJSDNR -PH88HHPH
-HNRB3DEOW -9HSUD0TWQ
I21W3DH72 -4CB7RUL1U
-K8S0ZO5VM -9SEUIN0X1
O94IH1J2R 3RXR6RCVM
18KDHRP7K6 -1IPSQY9XA
18KDHR2Q81 -1IPSRL0NZ
-IMZB0BVID -9LU9GCELZ
DMAEBAWHS -5AUAFY53M
-HMPBH863B -9HNDT7LBP
F398075QS -501X8Y7MA
F3980KC3H -501X8VGEA
O6CR6V7T5 3SZYJPDSJ
-IY4BDQNR8 -9N43MMW8J
-IMYQFW746 -9LUY7G8EM
-HMPBI9HG9 -9HNDR7WC3
-WEWSLSF4 -7B5K3UI6A
F0HHHP6EP -50MYJWGPK
F0HHI2SMF -50MYJTMHA
-N1JQLWDF -AIA2XAA6G
-KJEKBLJCR -9TLX7W052
14GHXMF1EL -38ASEK73B
14GHXKG5MU -38ASFDOJC
-WFZHN9DAC -DMDIECO9N
M7ZGVZHP8 4HEM18N8F
M7ZGVRXJ6 4HEM1B1W8
-IMYQ9TLHQ -9LUYC464E
-G6W3WSKK1 -9BM8JN34U
9XAFY742G -98PQZEVGX
DJP4XMXTD -5BCWQPNQM
-VT76SF57I -DKF4Y95QW
-EL4YBQ53J -BZRONEYAU
-FO9GI5L06 -99EUK1JUO
-FO9GIEGO7 -99EUK2LTA
-199VBTPS1O DGW20BKOB
-IMYQDEMDR -9LUY9OGHD
-ECNX055OT -93POECTK4
-K53OZ36XB -9S0FP7WRR
-K8S107N34 -9SEUIP8XJ
17JSZHYKKP -12TI8GFHR
-EO1UXIGMX -BZN36VJVG
-W0BTHHR69 -DL2AVVDUG
DWR7HHM8M -58R506CID
13VGHM64J4 -3GP1QM9SQ
-WJUK1PD3W -DMKWHY59V
-WJUK0U8R8 -DMKWHVE1E
-US6GWG65J -DHBCPHNG0
-19EOGDSTE2 DI6B8P1E8
-XAI4CY0W -7B6HB2IJ7
FQX5Z3ST6 -4V1O4WGW9
GQY18VZ08 -4N5P88WQ9
-IMZE6R4QX -9LU5Q7M8U
-IMZE4U1IS -9LU5PZORI
S6JF4SRE1 -5VHJ7Q30
13QLBKAJNQ -3IJ73HWMB
-K542QAMNP -9RZYQ84VK
-IMYTCSIK0 -9LUUPHPYB
-IMYTAUE3J -9LUUP9ON3
-CMAI9TI54 AVUZSMX14
-CMAIG1D5S AVUZT8EIW
-K3MGCL3TB -9RTWV7XTF
-K3MGFHGLQ -9RTWVJQ49
DMA8WSFSU -5AUH34ATT
13VGLTGAX9 -3GOP3EVMV
13VGLU874D -3GOP347B2
-KJEK9EKBQ -9TLX57DSE
-WLDFM7CHI -DMPFS4FHZ
-YPNGZI2VX CBZB5AT99
-2891XWWGO 9S7VILQKE
-WMPHSZN99 -DMXXYXKM6
-WMPHYD2MT -DMXXZDKUA
-11C9Q0633U CZE188PLP
12DI5XC3ND 37TZNJS22
WAL8DGT4S -5RY85EH1S
-19H8IZKOBO DIAA7W1WQ
-2O2D9J37I 9TWUFSXC4
12DI62J5CM 37U01I6MB
12DI6K7A8P 37U1FP5CU
-279GUNHZO 9S4PVPTQN
1938ZDBWEK -M7XY7X4V
-2O2DE1HSD 9TWUGA8PY
-3JWAFNLG2 8MMVFTNI6
-VZY5ESG6M -DL0E74AWZ
-2PA3I5NJK 9VNELENCE
193KYDYXOC -L9B16WSK
-2O390T6QE 9TWYCBRRP
-IPI23R9CE -9M4K6STUM
-JKXDYZK5 -794SMSFEX
CSLNUSIPZ -4W3KMK11K
-W6MYNVSD5 -DLFVJSEAV
-KSH5VIVVG -9UMLLZ433
190V6H9762 -UID0TIDD
13WN6JPM3D -3G8ZDM18L
16 18 0
-W2WKO9775 -DLAAN5Q7S
OI4IKAF6E 1JMAEFO8L
-18J7Z7WF13 DDCNUGC4E
-18KJ679ZTQ DI40K7I3N
95CFYNTRE -5MR9GKXVD
95CKJNDHZ -5MR8L7T4A
17JPTH4BLK 1GVN4D4KF
-CLE38S1O9 -BS75LP37P
JSGWGY2LM -7YK00395F
QGOZ1JDDL 5ZGELNT29
CDB89JVAU 828589DQG
-18KI5H7FF3 DI0BOEQ5K
KWKERON6T 4VTQ4O03Y
F01POOM0A -4E4RLFKCO
-HD1H9N6BM AFQSWFUXK
6V5M0S0Q5 6XULBA19N
-I4HTLAXKC BESZ2V0KA
142TUQMI75 -3RYK3QK8F
-CLQ41DNYM -BRXLCT7SO
-18KKVCKZMX DIA7RIVCI
95CGONKBL -5MR9BOTTM
-18J8DU6TT6 DDE6WTBT8
QGOZFFE3F 5ZGEI9RY2
CFCI9S232 84FY98X7O
-18KJDQ8S73 DI4T2NT4R
-18KKBFYHWR DI875X2E2
-CKBSEMTSA -BT1V6762T
Q9XN6EIMO 5JP40PZAN
-CLEGS6B7A -BS6WSMVLX
LWR1UF567 6QG551KDB
-18KKVZ4HH0 DIAE6S3ZN
KA99OY8AY 3S62K1CKR
-CKR45WRFC -BSPLKW4VQ
-18JAON12P1 DDMIQYW1U
1487AEBVL6 -3BOQCNFHB
-PGDMHISQG C246CV0T2
BTPEHNQPM 7HB8J5EYN
LXO99FLJO 6S6JN8ZLB
F01PW1LIA -4E4UQAKC3
F01MLY3KR -4E4VIIW1Z
904QGRFWH 8HNBQI3AQ
904SOZ986 8HNBGJUIC
-CLPP03OTJ -BRXWYPIZD
C2CKDS3T9 7QFCKR9PN
F0AOZIDLH -4DSR47ZDJ
-18KKULYKAP DIA4L4OVT
F01PDV1V5 -4E4RO0MVP
-CLQ0OUHO9 -BRXL6515P
BK44HKITQ 77DWMSP53
B1HVOYWRB -93AOV1QUU
-ECG50UL7A B25TP0L6J
-18J81G824D DDCXDZ35P
HRAZ5YQ8X 4KIWXEECL
CDBBH8SDA 8284UZ0GA
CEYUCES9U 8413B7RSC
PB71QLBEU 3C7MRK7IJ
B1HJO39L6 -93B1X1UAX
B1HLF5JBM -93B1OS18W
BTNRVJ3F9 7H9LAXJ72
167BM4UAS8 -2YYTSRSM4
-TBZQXCFAV CDTU9Q2C4
LWR3LWBIO 6QG4V53UB
M8QBVQUWR -37X8MZ1WS
Q9XLLVNOJ 5JP42K6DU
G6WETAD83 63ZLAP3CT
BTYQTI10X 7HL14QO7B
ALDM4FZA0 694KBE5GT
-18KKK8HBWR DI91WATC9
-CLPV8ZSEF -BRXSK3P0R
-GWRMAG0NV BA46YB6DH
JU6H0E55B 6JNUHCHB5
II5EZBJLW 4CQUOM3N8
-Q5HCKL7HB BF230V44S
L8OFG8K5E 6T1GFCX5P
-G1HK5AM6L A91FO2TVC
-17CTF0ZGUY D8JL1N3O1
-DR5F1RWZO -9129AW0LI
-DR5GVMCWI -9127N8ZV7
A9EGHZSNK 75T0QZL6L
-Q5GQKDLJI BF10Z90FH
-EM2S1R1Q6 A2R29TYFK
K4RBSBBFU 71Q23JADR
24 18 0
1458VH68IC -3CVDQFQSY
O51DMLJRG 3TIJ728X1
O51DRXYUC 3TIJ513GU
AS0BHHD53 -94Q5D4G85
AMSJCBYFM -5V6T755OO
-7MOUIOQXK ADFT558FZ
BKH75C6EX -5P0DQA6UT
BKH7CM7IG -5P0DOXH2R
O51DNC3GP 3TIJ6Z3XE
O51DRCY12 3TIJ5G1IR
9WWHGBSQV -98RJNKKB2
14FYDJTDOJ -38J8TZJRK
Q3R8HX6VQ 61PBFS2YF
IQ4WQMQUA 6P5IYT6E3
-WH5V2TBZL C54D0K5WB
A3HQMYV7A -5YNN6FD4Y
A3HQGM911 -5YNN7K3ZH
-7MOUJZF2H ADFT59YTM
PMSIJ0PYR 64M3WKT04
ZJ7Q02Q48 3X7DH6HEM
-7MOUHKEIS ADFT514CV
ZJ7UFZ0BL 3X7O96OJZ
ZJ7UEF6SM 3X7O9JX6I
-WH5V4UPXA C54D047C1
-IOGZBXVN3 -9M0B9H2JS
-18L1DWQ8AI DDLWLJ7YZ
I5IEBYBRJ -4BH93P3OZ
14FYHXXEHP -38IVJX27V
L758EBPXK 6UEQER015
-WH5TK0C47 C549LZ3MG
YXKRM612W 429WU540H
M4IICNACB 4II95VXB3
P3J2P3CGZ 67VO6OKM5
CZD56J6QI -5FCFVIUZ7
-VOQN3UOC1 C21RK02JY
-WH5TIDXYD C549MZWWV
-WH5TTGT24 C549O6YCU
14FYDJLWBA -38J8U0CSS
F8BM8DLLZ 7CFV2E66C
ZJ7PUQ5ZG 3X7DIG5WL
-WH5TU4WT2 C549N4GX9
-WH5TJCGZ1 C549M08E6
-WH5TRE4UC C549MVHMO
ZWUXONXMQ 3TXTG220A
ZWUXKJ35Z 3TXTH1ZQZ
-C4PIQ8Y6S 9RKXPBL9Y
-C4PIOMJ4S 9RKXP45XD
9ZDGZEIFB -98G2BKK7G
AW3DWCLFH -5TI2GAUA4
KPJZ1KX6X 4QX03V7XM
JIJAFVSFE 6RO54KIF6
13WK3DDQQP -3G9JXTP2Z
13WK3ELAXZ -3G9JXCYHE
R3QMMQLFT -162YBZMUJ
R3QMTEH7H -162Y7J8RN
YJ6GICS1O 45KE3EZ6V
RUL42WK7E 5QKN8GBBO
-9JWG6QRB0 AKE1IXQVO
A3HPW7WDJ -5YNNOSOSX
AX8IRL2L4 -941ISCSBM
1458R562KL -3CVQVH5US
YJ6GBV51V 45KE4SWCK
13WK39FU87 -3G9KE44CK
P8BKY0VZY 672LJMYW0
P8BKYULSG 672LJHYA6
N0TOPG3N8 -2YYPOQEOM
ZJ7UD48Q7 3X7OA2RGT
-TG7LSR1UU -DCRSYFY36
ZWV21UNZO 3TY4Y03CM
-VNZHY6VA5 C0GJ4J6VE
-VNZI9T225 C0GJ5RISB
BKH6KAVT0 -5P0E5STE6
12QUK2DWFK -3V8AZBAHA
12QUK1RNQ8 -3V8AZIRNL
YZYBKWCVC 41Q569OT7
1458V9Q4WQ -3CVE8J599
-GE8UIB41K -C5TJ8SPKU
-WZROK3U8K C74IRMD8E
E1NBT7ZFP -57RQJVV69
-WH5TTO7AX C549N0KEC
-U6USCARJQ BW7IX7P3V
-17JC3Y6J56 D9A8BC549
C695W37WY -5KXG7ZWUI
-IWSVEZRKB BGM2TCEVQ
L7570D3I5 6UENW2FFV
GRUM1XYA8 -4MY5460DH
O51DLE4US 3TIJ47EWB
O51DQIK16 3TIJ29AVW
-WQ0D66Q1S -DN77OHQA2
-WQ0D8SL8U -DN77OPAZ7
-D2DOCLHTR 9VU4QJTV7
-WNZ7TGQUQ -DMYI5J1A8
9ZDGZG478 -98G2BC27Z
J5IQKMNO6 75GOLV0Q8
-VNZHSTK3S C0GJ3YI94
-VNZIF679Y C0GJ6BSZB
QV99X47PN -1BIPR9ZI1
QV99STX1G -1BIPTWZJU
14FYI6FFN8 -38IV0DQJJ
14FYHXEFZO -38IVK4VQX
14FYI0NHA4 -38IVISB8N
9OIE0XYDM -99UGFZI46
-DLRN55BD5 9Y9JMDNN1
-WH5V34QNJ C54D06K7V
-JJYL215P6 -9PMD3YR4B
-KIN9W8VU0 -9TJ468GWW
13RNG9RWHA -3I4OU8IY2
-19H3WVDTDI DI8DINOGJ
-W4INR6TC3 -DL9BY4H62
CQDRHJ413 -4WJEIYH5G
13RNGC7V4O -3I4ONR7FF
P15ARDTRC 21KYFUAQ
GBQZHTS83 78D1F9TYG
-19BN9YLGTS DIEDUGOIV
-19BIRD242U DHXQSUBHR
P159WY8X0 21J0A7RY
PLWPF0S72 2YDOMEC20
-19H3WVBJLM DI8DIN2J6
PVVKK2CK0 2T959Q31Y
CQDRRMQ5A -4WJE7P4KN
-W4IQBOFQK -DL94SXGP4
19 18 0
46S7VRYM6 94O3XUJ8V
46S7EEZU4 94O3ZUOVW
S903V0QWL -6KBT8PNAK
-53RZQWHH4 -7WU02OHGM
-O70QTW1QS BY7F4RHZI
MFWH5KVSY 6PCE54ZC6
G8HFIZE3E 4YEVBAP7L
HK3PU4EJ7 6UPRT5UUF
-JUQ9SXKGT APCR54B8L
10JDFFUU3U 3OFBHB9VE
10JDFLHVB6 3OFBFWUQ6
13SYSV2UAP 2CN9ZRRI3
14CZA6O80H 2USF9N6ND
-53Z3VRFPB -7WRZHK0K2
-194F21E8S1 DJ4T1ZW8K
-1282UN6NM0 CP5YHB4GN
NKETOKV23 -1FXIK4VM8
-61765XZBD 8YGX10Z4F
-6175KG2PV 8YGWY1T3S
-14UG8ZH8D6 CYXUKHS4M
-151ZFWDSQ 9Q42GBEN8
-18DPEK6T4S DHXKIS0JS
12J9TZ1MYS -496O2H6EN
12J9VLK67T -496NLD57F
15W7MRI4ZF -33PVUHXS1
S8OG50KS6 -6K88MYZYF
G90A5AOM9 4Z4XNSOGP
CX3XXB493 7E5SEKNDQ
-C2ZJ0HGPS -BRC0XQ2KM
-BRMJ12I90 9PWXC0WNP
-BRMIDMTL2 9PWX915PB
1217WU33F7 2Y6CUYPHY
-BRMI1QHW8 9PWX7FEGI
-JMHNBEX3Z -CHFIKCA6C
-F0EZJ4NKO -96KHBEAEV
17MLVIUMPG -9D1SYTZL
Z2KI0P04A -4XKBSIU7L
S9BR5Z8ID -6KEXD5Y7S
YY0DREUJH 4CWG0YDGW
192SRXX59E -4EEB7A2X
26UBKTCX 82HJ7QNL2
26TM91R1 82HJBN0GG
10FMUFZCNL 3ESZRURGG
-3QYT8AQSP A04ZHGOSV
NLABL1NL1 -7DBXDC7PF
YTNEJ1VX7 4365JQHQY
-IE41QZLHO -9KTH77PJW
10N3RBLNX9 3Y264DSNI
-MMLWEIUZ9 B0U74CEPP
128J0NBYDT 3IKH4G4UK
18177IWVXZ 13WIY18KM
-616XIVUA5 8YGTOBX1A
-GORBFVLUO -9DPWL3HM6
YY1SIH1BQ 4CZMUXTND
-G33HOC6D6 -C4AWXXMJ3
-N40LL1JPS BUTHLKVRA
14KGDR4XUN -36NCWGWO0
VUJKSPLNA 4HZGLUC71
NL3BPZILR -1EH0CKND0
5BLMJ7QS 82SK2SH94
272W4IBX 82HK73GD7
-1282V1KQWA CP5YIRUPV
169K7UM3J0 24BIMG2DS
181L5LQCVA 157TU1FNT
181L5G0ZE9 157TY5EMN
NOQ58GN55 6I8ZJVOGH
NOQ5DFHE6 6I8ZJ2XVD
N1JP2WCX0 6IUHJ0OHQ
EUKKU4QSH -8KRHXL504
VXPWWIL26 50ONAK08V
-1A0V1D78Z 9Q5QV7ZCZ
S9HLO91ZN -6KGBY86ND
-53Z3AVVSL -7WRZEO51F
46RVWZC0E 94NYWCT6M
YTNI62UUM 436F3J4ES
P2R40E07U N6J1WLUZ
-96ADD8SV0 AK3RKZ0A8
5BL1XE47 82SK6SDQS
-2XO5YP8CX 9UXSKTN7A
-TT58CBWUM -DDWYYUY8Y
XRM8V1IS7 4JM6K8H2C
14ESUJLGPU -3NWGKIDW3
14CZDYI2TF 2USQPFIB8
SREGQLQNA 5MW4DNKB6
-T2DU55ZJ5 CD0U42LS3
-194F1WYHLR DJ4T2ARPA
SREHVH7KU 5MW6TQ58A
S9BQHYO0Y -6KEXERGQC
-SQTNS7V74 BP8BFZJT0
14CZA1ZVIB 2USFBHKDE
-193JK4JWVC DFX5D1NKV
YTNEEP2LE 4365F6HJG
S90353MX9 -6KBTCANMV
-18C7JNYKQH DCIVQSOAX
S9H7OXPX5 -6KG9B78FC
140G9EXF2Z 2Z0IH3KP0
-14XLM7F7P3 D9ZEN3U66
S8O63MDNS -6K857O6GD
-18DPC3PSRJ DHXBPBJGZ
-N40M5GUWT BUTHNCEXS
64XMYVOG6 -66BL8NBUN
-K6Y28L29D -9S7ENLFBJ
-G33NKA5ZQ -C4AXJHFEP
-TT05LAOB4 -DEAMREB7O
145EK8YKPS 27W8YU2Q0
-N40UPZPE1 BUTWOGSYW
KE9XJZOTC -7VAI5C4XV
S9I3YM4IK -6KGFZ6KYZ
-3QYAFO0F2 A04VJT40J
-TT08S8OGE -DEANDGX6G
NLACOL79Q -7DBUHB56E
HK3QAW3DU 6UPRQZG3H
VXPYHS9EG 50OVAN1EM
HWQ16LR6Z 7DNEZCVC5
Q2XPFX6NC 2Z1ORMEJP
NKEXWQJ6K -1FX8ORK7Q
UOFCHOD82 55N24EK6A
UOFAYN56T 55N2FIM91
-107QQLNX8E CHMX2MW5I
-616X84TV3 8YGTMUDJ6
RAUI2NZIG 5WCW1EG2V
YPTFSQZK6 3UO4G728E
YPTFEBU4V 3UO4JPD6H
S9I8MBGT5 -6KGHTAUU7
17BD1KCLR2 1KFQMH6DG
YYXSTXO9L -56RL7TZBG
K4S120L98 3U296PRBD
Q2XPR7PGP 2Z1OKL94R
UK387XKS7 4RHPKOO17
XIPMPQPZ0 44TE334AQ
YY1WBB67S 4CZV5WPI5
12NQ92LKUH -3W9W826YG
18PXD1MDAV -1CZXHGO3Z
181KZA225V 1578WP8BJ
181KZDNZRR 1578U3L6S
-1282FZJ1WF CP4O5I5A9
GXG39LS20 5XLJII9B0
18DRY0KOQ9 -1P6H9UXLE
WMYYS2FCQ -5PIQQTW3N
OS1460S4R 17GIG348F
128IX2KFL7 3IK7AHMJS
XIPNKVK7U 44TDVZDH7
XIPMVRI9J 44TE1PG1Y
S9I5XFMRR -6KGGPTXTU
-T6ZRA0N53 -DCE5FBQCY
S8OFH0JCF -6K88IPTIW
G8HFE685O 4YEVBHTF7
17BOKD689C 1LIA9F7OB
CX3YNSH0T 7E5SJL04I
11EHEH3M3X -4KQR43A2S
14KBJ07P18 -3727CGK6X
NOQ25UKBB 6I8SX1NEN
NOQ1ZRHBH 6I8SY0UT8
YXT85ZVB2 4CGH6P5PK
-14UGDQGPLE CYYB8WXO0
WMZ05K3C5 -5PIN6UYTD
128J0KY96O 3IKH54NU7
-JUR13FO27 APDTL90Z1
-MMMJMT9EJ B0VAYXKJW
-96APZLSW8 AK3ZLF7OH
11EHI4GJ61 -4KQH0SG01
SREE0H8KI 5MVX5ELBY
-14UG1WJL14 CYX5NFDZR
OSWHZ4DHN 19EJOPJ4O
HWPY3CTV1 7DN9YW96V
XT6SVFBN7 4MAV2HZP5
XT6TD8LJ8 4MAUYJQQH
-1282GEVC16 CP4O7OXOT
-1282HJ15YD CP4OBUSL1
VXPXI380C 50ON64M9K
OS14GR5T1 17GIG6ZHF
-107QQT4VDR CHMKFHB3N
S8O6FEV9J -6K84WFF33
S9IARPDCN -6KGHO8VK4
FN9U9XL8H -8GQFKHLC1
-2XMJ80ZRW 9UXK1ECZ5
S9H6ZOTQY -6KG9K358A
DML57CIMD 6PLOR61ZN
13742ANZ1G -41TZ2RG9B
-AM594Q1OM 9KKSHUMW1
18ZNHVBMCG 47908YTK
-CZJWN8W9N 9VGZWDWEI
-13FI3OZ8TZ CWP6S7TCL
-18FWKUAMVH DCZT4WVTE
EUN4AR08R -4FF41A6VK
EUN44THOX -4FF43SI1G
149440EK01 2VYN7SR61
-197VM69YQM DJ4X95L3J
L0PO3XMHM 3II87DTMU
18HVMNPRXF -1L56AMP9Q
162I50RGL3 -30LPPR4Y8
10YMUG2CDW 3UYH2AFGL
LL8P4BZ8D 6ALCOFJP8
13742FBLNI -41TYQR0DZ
1494428HN8 2VYN73BSB
18 18 0
-PN085H98H BCZOTI4OF
8ETRHQYUQ 8MM57X9QK
-1137FVQ7XK CZW4TNHWW
-WQL5J5X1R C64VJFL6L
-10ZSEWQD45 CMQ69UHL5
-DMTONNR5P AZPVY1NGK
-10Z75KHGPY CKGO7GG37
103KJJF7RI 3I1IS4E16
6KIHUI3Q 9KWYPA45T
7QRC4A6JG -5W67RZ98A
18W8WL4EXN -14HM9E2UD
6KGPBM58 9KWYVVZ4Y
-Q18ZUACTR C3VPTDNK4
-DM5D30CYH AZ26WRJYX
QI7DT051Q -1J4UKBE0U
HD47741Y9 -4I4J1P1L5
D44C29ZIZ -4TFP6YEZV
HWW9U016A -3MXS6AYBE
17VTGL5N4K 198AA99I6
63FVHZ3G6 72SCKMCI3
15MJ5ICH39 2DZWMOGYA
-OT9GQ03PQ C04W0SXB8
-IRKG1K16H BG6248184
16YT38NMIC -1T5O8EDXK
-WPRN1KSNO C4GM6T1MT
16OIKWMVY4 -2R30ZWT3E
64GU3L7SL 73DRGMFFW
64GTEILSG 73DRL1NJ8
-DMTV0IZMY AZQ22WUR3
6KPRM3XS 9KWZUXILX
194B3OGPNQ -CHIV4C6I
-WQL6VTHQP C64VOMEPJ
-IRJV8J42P BG59XA1BG
-RH5TMKWLK BLIN6PAH6
-VFQJVEBXQ -DJADX5DUV
U5PO2T7SE 5DERX7G66
B96FBQTGQ 7ITPR5KGF
18W9ZYTUUG -14DTSDKFD
-18XHCFYDYJ DIT5057HK
T5JRW7Z0R 5JR8LOOS8
T5JQF2E2L 5JR8VLZSV
QI6L9UI8O -1J6WD7ZEL
UKVIJLI9J -5YNPVRXF1
U5PM1GSVF 5DELP7VMH
L800G6UQR 4SFU2QG0Y
-3V1KD1H3E -AV4HCAEWT
194BT14VFH -CF2N7X8Z
7QRJ904R5 -5W63OBNBF
A0JU91ZQ8 6CHN33B79
-PN09SO0V0 BCZP01PKP
O9YFJCSRK -79B0UCVSD
17VTJ18WV8 198HLZLYU
-RH5V6I7DZ BLIPXXH7O
-RH5XGRACK BLIQ700JQ
U5PQTND27 5DEZDV3OG
-159C2K07D6 D0HAJAGXX
-18XI0NL5F3 DIVLM1M6I
RS7X4QKYI 1UA0HVDFC
RS7WD2ZVZ 1UA18M8DD
-DMU2FO9QH AZQ9TK60E
-8CZ4ZF2NW AG3EY5DJX
-CC1QJHNSZ 9SI4S6NCK
10B4FN1HIP 413OJHLXX
6KRIDWKS 9KWZO0ZSL
C2NP4O6JF 72Q5HRRSC
CYKMEA4IQ 81XV18W1Z
NIN0IXBX6 6J7XL281V
16YT270RCZ -1T5R2PBXE
17VTISUJ0I 198HOQIXC
-Q19A2C5DS C3W84OPN7
-5305TALK8 A55KOZNIO
-5304E2UL1 A55KJOFI8
7R2J3KW3A -5VY2MNI7N
7R2G6WXBJ -5VY35RCP9
3GIMYD7BZ 97OGLZ6B2
-140VWY361A D7NT35TV7
-140VWL861J D7NT28RSD
LTJJDMQ5L 372VFMOOO
10B4C4DCX5 413FOG9VO
-Q1943V4IO C3VWSW8IR
CEKJB78WN 7FLYJDG4G
-6WDMIOYGT -85JOUVZTY
-TMQ5H5YE0 BU0NWVR53
13P4JKSWAS -3J2ZUR1UI
-HG9PTZGJF -CA2W6UE40
EFVPNFA9Y -8PWZBYHGT
-26AMOIER9 8FF4687CH
-9K7C77WZH -BGTKY1RHZ
-8E51BVO64 AGRBSJEEV
48O4YSI2 9KOQJN7IF
Q8WSESREP -6SE0JRIJ5
-IS5I2QMIH BGYIKO3AN
-I2C1YDT0S AIRQ19IJ0
-52ZA9UC7U A55AUG8UM
-13XDTY5IYM CVH3RGLSG
-13XDUAHFZJ CVH3SQRD7
QI7ET79ZL -1J4URD3YJ
-140W15OPS2 D7O901JX6
-140W1J12W4 D7O90ZV5T
63FRM24YB 72SARW6CG
-9K78F5SY9 -BGTKISZ9F
-9K7B5PFAF -BGTKSXZWN
8IDI5KPRU -9F13NNSZA
B5Y7BD2W7 64XWG6AIV
TZRL1AEPF 4VI3M4W3I
-CC2DJ7OKQ 9SIOT7XMH
194CWG8TXP -CB9FPR0C
7R2FDSIEO -5VY3B2REW
-DMEL2MB1P AZB63616S
13P4EJL6ZG -3J3CJS3T4
HB9W33GFA 4OZBL6HRS
-Q1906UAAS C3VPTUNDQ
JSLHNUN8T 73TGAKXL2
16OV48AIOF -2PXU4LQZT
O9YDDIUQO -79B288E5F
7L2179CJR 6T55HSDJH
7L20AM86F 6T55NS2E5
-HH51VGUY4 -C94WSS8WA
-WQL7DRKQH C64YZLU5G
-9K76ULP52 -BGTKE5EU8
-CC18SJ8S5 9SHOUY3S5
CEKISA2C6 7FLYL0NMB
18XKW20MF3 -ZVA60FSV
-SUHXLZGBY -DBB20O56E
-SUHYR026V -DBB248FGR
15MJ3XNV87 2DZRZHVK2
15MJ3RFNXV 2DZS1ZILT
17IUFVJ4O3 1K8X7I7M
CJV2JZURU 81E1MCRGY
-68PQGIXRQ A8598TNBU
OSWGE50IM 19EH9XEDZ
-68PPTS5PK A8596DS99
FAIZD97YD -4BJ5MB4N7
-CSWEXXH7V 9UNNDAKTM
-TLI7E9TIK CELQB5YYA
M1L5RQKDS 6OK6X1FIV
-14UGDCRNMC CYYB7HD5F
-FS25JCHPA -99UXOLSHN
-ELCQJGU0S B0ZBFHJGE
-TB06OPTFT BSQQ1HEIB
FAGFR0TWX -4BMMISV6E
-ICDR0N2DY BFIVKOFXD
-6CZAVLLBG A9W52JP08
-TLID7B9JP CEM2MYEAC
13 18 0
PGDQGSYWM 67PXMZBLG
134S3TCDXI 38BV9F00J
134RSAC1VG 38BYSOUY1
134Z3OAPCF 38X8JV2RA
PG7P40AMY 67C7JEG3I
PG7ORDLQB 67C79VZSP
P8EFC7MPF 5PZZMZMZJ
18NZKPHDHL J64XE7CV
134UV4867L 38JYYDQPT
134ULQ50BI 38K1TWVG0
134YH313N5 38VI133VP
17X597PQMN -20HX6YIDG
17X4O13HQ1 -20IC1D57G
18OJBWPKYF L20G9N8S
18OJ3IP4SD L29WGMLI
12XO2S7S7P 2NQNKDG7U
12XNO98QZY 2NQSGIEQY
PGA1EZD1L 67HGJLQA8
PGADKWBPV 67HEI267F
18OIZPCEYU L24RMNIS
17WPA6818Z -21ZRQZOKA
17WOUNIBIP -2202CCO64
PBIHGLNUT 5WW4WKRU7
134ZY0SJWE 38ZO38X11
1350DTC8X3 38ZZRLOB1
107YRAFILO -4VI95N3YT
PF0RXG9HT 64OSZBCBR
18OJB3VIG4 L1R3YIXC
PGE58Q7GU 67QSNBBRN
134S65WJKT 38C213GBG
18OES1K10V KNHIL6UA
18OF1SGQZ9 KN6EK86D
1350E3NYNR 38ZW3YNIC
12XNITSJHT 2NQETQ6RT
134RUWCI2O 38C5XLNEX
1350A0JJPG 38ZKFE0OK
PGE925NWW 67PVCMA3Z
PGDS1FC54 67PY7HS48
134Z1L3XRW 38WZWMUPE
134ZC9BS0Z 38WWN7J3Y
18OIZJB57V L0QNM6G2
10BNTQU2UK -4LMLRTLPP
12XNMYUY7Y 2NQSBPZV4
12XO3PZJ8U 2NQMOL5VB
PGFCWLCDQ 67SIN2YDD
-BB2JHZEI8 ARLSQJL3R
-BB3ONMDQN ARMRPJZY2
PF0FW3H5I 64NY03FHK
PGERV7OOH 67S6JFQ4Q
134VEQ6T7E 38LILNLTF
134RVZ6RHV 38C55JFBT
PF0HIEN0Z 64NZR1L14
12XKQP2V5Y 2NI9TK4VU
134ZF25FWT 38X52NHRS
13504249MT 3903D7NDA
134V66BSBT 38LLEJAN6
PGF8WADT0 67S9K8ZVJ
13501QQITG 38ZZVUO75
134ZEQ38OR 38X592WRC
18OGIBYLWF KS4T4SVB
P8EMUF9UP 5PZYEFJG6
PGAUVHJPW 67IBGNS13
PGAE2JQG2 67IEA8U0N
PGETSXWGD 67S63MHAG
PGF7APMYW 67S3U3215
P8ED1MV9H 5PZTUV0P5
P8EJNEO73 5PZSRNGL1
PGDRIZAEE 67PXGKKAF
P6Z5YDNHU -6Z30QGIYG
27 18 0
-JAQN2NUAG -9OJYPO8WT
-2YFFKJQSH -7LYFJJCJQ
-2BUKCY9P6 8FHRNHCN2
-WAIMMCWDJ -DLRB2SYCY
-KAT5HM3JM -9SN3MBSKC
-KAT5JNWDT -9SN3MK40E
-2O61VXOH5 9TXAWMIMJ
-FYRLGS1M1 -9ANO814MZ
-KGTQQZKX0 -9TBW4GBPQ
-JAQ3J0RTQ -9OKMPAX56
-K6M77H2NB -9S62RHKAW
-K6LU5JDY1 -9S6J1QYAI
-KAT5HXDJ6 -9SN3M9VL7
-KAT5JH9RA -9SN3MG6DR
-UNGAQOXEC BY0ENVDU6
-KD9377GBM -9SWZYEV7H
-KD935UTMW -9SWZY9E1D
-COOH2WTW2 -BSIRT5NBD
-KGU1I0NV7 -9TBIKK9EM
-3KHGTHZL9 8MQXPYTBC
-K33IKFOGX -9RSATQG8H
-KGTQVLI16 -9TBVZ67U0
-KIZSXUGIJ -9TK9N3492
-KIZSV08GD -9TK9MRMFG
-K79VY8WWR -9S8QOL94O
-2CQ71AVAO 8FKSOA2FS
-JAQN1XGES -9OJYPNIVZ
-2CX05DZZG 8FLGFFRZ4
17EI5LU4A6 -1D2TQE6VN
-IPHET192R -9M5CB4F0Q
-JAQ3I7W32 -9OKMP7MRH
-IG9S11JD -792ECWKUZ
-KGU1H6PXF -9TBIIXMTC
-KGU1IZ4UU -9TBIJ4VPY
-GFEJB84OE -C5WNS5G7W
-FH5VYBIGW -98KGK9A91
-WQPHPM1VF -DN8LE1WLR
BBHVULEWN -5QO9ORE5E
-2DQEBS3SE 8GIMF83AZ
-KIZJ4GP9L -9TKLYOCPB
-K33IMN58J -9RSAOW6CY
-K33IOHLBG -9RSAP3O0R
-UTE2RHSIY BYNOANF82
-UNGC6SYV2 BY0HQLBIV
-UNGC6EVUZ BY0HQJSIQ
-GXWURBSI1 -9ESHYKBN2
-292RKSBFF 9T8M48P1B
-K0SGOVPIJ -9RIDX2HOS
-19FAK5AK9H DHWIQ1CEN
-W5414V3LD -DLA73XJ6O
-W51QKU8KG -DLGL72TQO
XSHB5EO6I 4JF563S3B
-2DQTNHFWZ 8GINZE6B4
-K33IPEEHX -9RSALUVTO
-IFY62UOL -792DO8XX8
-20GHWLFKC 8EK0IS178
-EH005IWVT -948I6U3Y4
AEFT7O4LP -5WP0KC5N6
-KGTQU1GPE -9TBVYZJCL
-KGU1FVTYZ -9TBIK7BG1
-BO4J54SBM 9PGX8ZP0Z
-HCOG37VZZ -9GHHUTLPN
55PEOS5WF -9U4OXMPFB
-GZ703809Y -9EWQ7YIQN
-GZ703HPGV -9EWQ7ZNLM
-MYRG1BKEB -CRQ41NX8D
WCW0QXINZ -5RHLCJWFP
-WPHU8QRK3 -DN683J0QC
-2U0STZ8W7 9UJQBJ7GR
ATVI5VWW8 7G5UUORK9
-MYRFFU18L -CRQ4HF3ZH
WQVMUN8LD 4PXBD4KVU
S7GW4XWIT -4E4TYLLV
-14MABH24NR D3RU521J2
WCW0R5XA3 -5RHLBUPSV
WPHYWN0N4 4JUI315UD
-MYRG5HBLM -CRQ41KNYJ
-WOE0HSNLA -DN2WHFSNX
-WM55L6SM7 -DMW7UVQZH
-WM55WSC9W -DMW6ZDWJ6
-MYR9L1PF3 -CRQ7ZD0RU
-19FPV35MH1 DHWKY88GN
15 18 0
-GI79QPE0K -C6TQ685M2
-GJ4Q1HZ3Y -C5UYB7S9E
DUJ5477AC -8SSC9TZCT
12DMXHVVBR -4AXN4VLGP
DRRYQ0Z12 7XSBH6737
M601XCOCN 4I19SJFDW
-W0FT9VD2N CJ6Z5PCU7
GUJSJ4Y9V -4MCMJK0Z3
-VRRLELT43 C0V9H7O73
11EKZBR3GH 3JPMOODWQ
12DMZUOTUJ -4AXMGJGK1
14OZLNVBUG 2KOG7S8SN
N7X342MPZ 6KGFH90TN
C0MWDJ1MN 5XQN6KFGA
GUJOSQF53 -4MCNDCLQX
11EKTYBN3H 3JPA9QHVO
DX6RDC25P -8PE3G18SQ
14J0P8F2LA 22FIW7ZSY
RRA77OYJU 5TFSJ94WT
GUJZFK6SV -4MCB7T7VM
DRS1X4LV8 7XSB1WFWG
VA26SKD2J 554LIZ63F
14IXND0FE1 22630I2LE
14J0LM48CW 22F2WFWQH
OFPDF563Y 6DKQFWWKE
OFSWFP0DH 6DS7GDEKY
-PK1VDZYRV -D09CT0V66
JUP2E2IN2 -7UG06VDZA
JUP4BGY4M -7UFW3TUDN
OFU3JG36S 6DURHQ5MG
10Z9EN7BAA -4OPDOZSG3
OFPDNF7Q6 6DKQ98KP8
10ZAI7BAY3 -4OMEEGK6Q
OEF9EBAYY 6AUTGEN3V
10ZBOKSCNP -4OJ17UKCH
JUP4L3H6D -7UFW2AFSJ
-PK25EQXMC -D08WL1WJ7
-ECDQGIYHK B23EJ44NC
28 18 0
S79KXABJ3 -6FLPUYYQZ
128RLLZR0U 39X7RPZ9T
-1BFOUKGOB 9QB2TQM3G
S79DOE59M -6FLKAHWI2
-USG21ZXTS -DHC67K07K
SRTOQFJBV -6BGMCCLS2
17OVGZODNN -L9SZEVZ1
17OVGZNXR4 -L9SZX7JP
SRTDEGZSJ -6BGUGAI5Z
-WKKTY9XS7 -DMR7R1MCX
-WKKTZ3ZP2 -DMR7R43NT
13TDLC7GNL -3HHAQ43Y4
13TDLC2SQY -3HHAQ5VQ5
-4JLVLCLM7 8RRY0PEP6
SRFU7Y9WG -6BQFN0YGW
-LABC4INRY AWCVUMKHC
SPGMELSRS -6HIT6YS0T
-LABBZG9SM AWCVRM4XN
-19GH4QTL7G DJAAMABKP
-LAAEHXOX1 AWDTWZIWL
-1VR64YJ7F 9QVHQ3YAG
XRXAHKGY6 4JJOIQIUJ
B0FE6GZ99 7IGJ6B1BB
-WQKP7ZGM9 -DN61UPSDP
13TDH5VYYQ -3HHN9UWO5
S3ZUNMNLF -6LGLOHMXD
SRTSJ7KBJ -6BGJNTZP8
SRU5202RI -6BGAOXQYB
S72A19BAE -6FG025CK6
-U9TWBSS4P -DFQRKFV02
SRG8WOJK4 -6BQ5BCJIB
18WRCBARMW -ZZSX88DG
S79DB5YD4 -6FLKCSOTX
S79DUD0G8 -6FLK95NCZ
17OWJO52EL -L66TA2NJ
SRG8YRRB7 -6BQ5AS5IJ
193IGIL5PI -LTA41MOH
-F7D1FBSVT -C1JWA6HN6
-267QVG28I 9SXHBWDJB
-WKM6ZCJPM -DMNDV7TFH
-WKM70492V -DMNDVA9XJ
SRTWMZ2ZZ -6BGGPB6I6
-LAADNNFA3 AWDU6Q5JH
SRTDN5E2S -6BGU9I62W
-264WPV0WK 9SX8M9KEB
-264X2ZEOP 9SX8NOCLU
WJRWQ85WR 4CLKFQBS6
WS8VWO638 4RG7ARRE0
-NEBA8CBES -CTWDX8G0Y
-19FYIN48PU DHYFR9362
OWJLJY5X8 -85DCWE26
WJXIYNG6O 4CDUTYWVY
1900MEUQAP -WJWEIGFK
-YYU9B7LDV CTZ5TJG20
SFBZQBXMB JRD6LZN7
193X7FKQI3 -FXVJKZNZ
WTTSPPMNM 4A7UJ3H0X
SAJQLJDUX -6ES5Z58GJ
P1IR7O5IQ 38ALFU5U
P1IQFH6CI 3890L9GA
WU40R149N 4AC5MJNY8
WYZZWTOOA 4O4MXQFNB
WPA58T0YN 4QA4Z3JCG
WJX0JNC2H 4CEJKWDFP
12CUBWR7IW 37XREW575
WSRJ8U8VF 4R45H6OFG
SOECYQYN7 -6C4D1AGI8
SOEBWJN5P -6C4D8O2JR
SAJN4CFAF -6ES4O8B2J
-19GMNO9CYJ DI4G7EVC0
WJS6IYA2G 4CL6OPNGC
WU40RQUCR 4AC5MDSNA
WSRJ76RTD 4R45HK3DG
AU1F9TUFT 7G4IKCAHJ
12AU759JRY 38Q4G2WVA
-19FUPUFHXG DJ6HQB9TA
17 18 0
-UBPCUGEPH BWQHT2Y3Y
SATORT33O 56TXI6IE8
SATPNK6UK 56TXCDJS0
OPUVREGCH 5T6I39PP0
-9WKIINSZ5 AMPQS5HWI
55EGXA3O9 -9W99G91LV
-EN40V25YI -BZ7YYPG04
-5VW87PNJE -B4K8C50L4
-UBPA3X73M BWQHH9K5W
IHNNE82TT 4BYPL2EWZ
OXJXNVZ83 XE4T1BCD
-5ZLLRIADE -B3CYE43QX
-19AYB8ESU6 DJAJ43CET
7FEHB6B54 8QWPL9DFE
-13CUBN79XG D5XY4RL7X
55ED2K3LU -9W99WO7FA
-13CUDLKICK D5Y22GG23
R6PCPFN6V 2BPWXYQJH
18KMXUI0KF -1IG7KJPGQ
4WTPYSE22 7A6PDYEY8
R6PE0N5LQ 2BPW0Y4O1
-UBPBN6R5O BWQKHMOKZ
1389V0BOLU -3P7L18ZTJ
OYLZS9WSQ ZS1ZURQF
OYLZ0SN0J ZS3L8KTZ
159UIAM29G 2I24JYECG
MCM6GHA4F 66D1LJYO6
N4TZZ3WHC -7FZ73F3BS
PEV50FSWT -22IGESG04
NZRDG96KE -15PJA791T
11TYPCEC0A 305YQH8TN
4Y0DFTJCC 7AREFD0IX
55EE18U6N -9W99SLTGX
N6RX83F3I -7BINOO00I
R6O1ZB1O7 2BMM79OU2
-1393YHMSJL CSYCTHYCR
-ELZOD96VZ -C09JMT1GW
-URDLWW7HV -DH8SYTHE3
-URDKEDST6 -DH8SU5QIG
11YRJSN7FA 3DFM1AN5Q
NZR32L8SS -15PZ7YCU9
-EMEJ60NWW -BZVPL2AMD
-IRUVIPKG8 -CDLUQ3YCG
11YRJJ4NDH 3DFMING1E
10V7FEKD7J 3VYZ1P96S
1525EZSUSI 1U52QQMQ3
-CKJ1QT4US AVGWDW70Y
-5VX0PNHQG -B4K0082FS
-19AYGQ329J DJB2M7VH7
R2T73ZNC4 5XS1P7CCO
15A3N8JPMA 2IULRO6EP
-IR2QGZXGZ -CEHR7HWJX
-IRUWKEP09 -CDLUTPRAR
186RHML5IV 11CVP1CCY
186RH7KMAE 11CW0NO8U
-URDMFWK3I -DH8T0RR1K
IHNOB9VRZ 4BYPE9X37
SAVSU86RD 56ZDN2DRA
NZR8TBORL -15PMK2Q9Z
-UBPD6Q3GR BWQHUD1VB
1521TX2F9A 1TTYP407I
1521UDPDDX 1TTYHIU9C
JSJBZNLTT -3WSAJZI1D
MCOQ4JHNQ 66HY1S1HK
MCOQRXP5H 66HXY8XNL
133QUJ0UEK -42K5WAV62
F8EYRZOC6 -8ITQ8CL3N
1385HDHBPL -3PKIMZ3QN
1385GUQ4CT -3PKITLGTJ
R6PEBEXZT 2BPVU3OUZ
-RVPLS7PSL -D7REZ0KUU
OX4L7UZXO 68YA5W14H
4W9WCAKFQ 91PQ264ZM
5AQCN2NQ2 -9TBUBGCYN
133IEDQFR5 -4391CRHJB
-RVJ268V6O -D899V70D0
H85T6ILT4 -88QZ0BJVQ
-CKJ0M63SZ AVGWBA4D4
10RJNAWXR0 3ME7G5VZ7
LKBNX1KVE 4OREWEKTL
-13CUCE28DK D5Y1ZAWR1
-IRV53O780 -CDLQ16CNF
-EN45VVMIU -BZ7UGX8JW
-EN43AITMG -BZ7U7QNL3
13ZIXFNJ9L 2A6K5FT9L
KUF5QW27D -7OWIQT8BO
13ZFRJR7C5 29X0YEQ64
13ZFQTNHNN 29X18EWV2
-5ZLL5C0DC -B3D1CYPDN
OPUQSJ36K 5T67CIU56
159UHQJ5OE 2I24R69X3
1214I1MAB0 3JZ6W3942
-CL9THK3NQ AW4VJVKGQ
N6V40BDKT -7BB9ASYTP
-CKT03I42U AVPUVX6MZ
1525FEADNT 1U52KUTPB
R6O2WK9AF 2BMLK0MBY
KS8ODFNMI -7T6DGSDD4
-AQESR369W -8NJRI6OOY
JSJB3SXKD -3WSAVJFED
190YMRKOQS 1YXPM0A3
OXJX45L8T XE6E2M4G
7FEWQ5QXK 8QWZBF9VZ
-EN41BJSI8 -BZ7Z0B54X
11TYOBDWK2 305Z3OGCD
-AQCAKR2TK -8NLJ9A7E1
N6V5F6OSF -7BB97ZLCG
-ELZM31BJ4 -C09M8E6YO
-7DWEVI09Y 9555ENHE6
L9LQIE73Q 3F5U13DTO
DBW9VP7X3 -8SAISPI1Q
LW1H9BCYW 4L4YBOXGU
D95OG68FY -8VNIDF3Z7
-WQL848Q43 C64VTEWIL
MX1GDE69Q 6KQ8ENLRJ
1225Z1I5BA -4DXFEQWFX
14I0GJHPCG 2SWKTMWVK
LTIBI3RUS 370LV6ZQM
L944PVX8E 3E9C6MS7U
11KPVUUANV 3EWRO9G5S
14Z9Y1E7SG 2MQ9KEQVP
GW1S365M4 -3WYG4NLC1
MWHWNTP6F 6JNO08T0X
MOSN008KM 64IO95BZN
184GO9PA09 -1WOZLENTO
17OLTNX9I1 -2762BXZC0
GW628QBQV -3WS01MUVN
20 18 0
72EKKD03I 8SH3EA6OD
13IRRXUTB1 34PR52E4I
LN4M1M3I6 4NWNZDB2E
-DUPYUEU1X -BWF3IVUH4
18T1DVXVKG -193NWTT72
D5JCJAFYM 810SLSIWF
EJBO03AZ1 7UF3LW7BJ
WF46A816S 4U9XLRM4E
-Q8B45KBRX C4HH16478
189ADDVSQB ZD23DNSW
-V74P75MW 87KZFQXJE
BPWDIJ6OK 87PTYVLSX
5BPGAFG4H 8ZWRRGJ5C
-HPQ86LM7U BDFWYIHS7
-AM3XIJNQV 9KJUL111P
-Q8B0630IW C4HA16AGZ
9INY8066I 8HPKZN0DI
FVO1UV3MY 52JABBUF7
NHZD0VHAT 41XLIBT6R
D5JHLRN80 810YG3HTW
-QD9BROVFS -D3HA4W2SQ
-QD9A1EK3D -D3H9ZDK83
LQTLU5U2J 69RNPTVD8
WF1K2A9RN 4X3DM4B7V
-14ECFDT03P CXATGMJKJ
WIN3K59I5 4CNXQ3ZHW
5BP63D6S7 8ZWMJG5KF
71T7QX1Y6 8S367RA3E
-T5HCTQ0WH BQSGH8672
-SL7I7WMNZ BOLOW4B31
9INYEQQ2T 8HPKZ4R01
18T1Z5JUMH -191MEQRCJ
-F95BXAHQF B58FP48EV
12R2ZVWL2Z 3D6BCUGJU
GIPGLI1IF -8FLB2926S
JRZW06M2J -32HELEAJO
-ACEIKN86Z AO9NF22VQ
GQAZGTHLI 7JMGWKB9J
9IO4YCORO 8HPQLC0JT
JSB2NYGLI -31XL1XQKC
5BP691FLJ 8ZWMIWAMQ
WF45MNDB9 4U9XQYP0D
1U6XFFLKC -A9ZO6OWI5
1U6ZRD8G5 -A9ZNX3YRH
9WPULP9TI 8FYMOJTC5
QWAGSBPU6 -6TA0AONUP
-18MDOPWNYZ DDRV5NRZH
GQ07GZ2HC 7J7MW7YAV
GQ07RQRJU 7J7MUPXJY
193SJUR1TI -7SF0BPG5
47CC3UV1F -9Y29A2Q3Y
47CD5LJY3 -9Y295KKK5
NHZTJLFAJ 41YJIPXD1
BPWDQQMQG 87PTXHPJD
ZOINDI1OZ -50MK1FP9C
N764NSJ15 -1NMT7XRA4
ODYHAH069 1PW7WD84V
-84YZXTKZ7 99N3HALYV
-HAJU0SVJI BC1QIVF44
-HAJUEGJIJ BC1QK4NRO
UFKF4BQND 5BI3R5778
-T665VR5QI BS7N9JBJS
-T665J8VYR BS7N86558
OD7RPMGJT 5V7LODAGB
MNJQH6NN3 -1XSBSU2I5
HJJ8HQ708 7F2EMCQRI
K3S46YT8F -7T88B8Z2G
-GFVH8VH25 AAT26HSG5
ON77FSVQU 1GKFUIZE0
QXB8RS48U -6NYZ64V9H
-OKFHCW4VB BZD29G6Y7
3TEDSAG07 967FJBQQQ
3TEDENYYC 967FKW3TC
ISB5RHB5K 7946G8D9L
47BY74F60 -9Y2G6H7AY
47BWVBLX6 -9Y2GC6KOE
-HAJYZFILD BC1WPXN8T
UFKFB6MC4 5BI3PT9SG
9WTQNALMJ -5HGVS1AEW
GQB3ZXEQX 7JMMXML9J
193T5A6NQ7 -7QCE7Q49
18T1DS8JT3 -193O6696A
GL4KOHC4Z -8BWHXJCLR
-E6XUZF825 A0WJ8L97W
GNZH28XVP 6YTPGYNJB
-4SMU3PO7R A3RJ8ZFD6
-C7VW9WRXT 9RZX8LPWY
CVBWQWVEI 822RRXKWE
-1408J28CJ3 CVU8PCD3M
-13VNO0MMOK CYPW3P5FX
-13UNTTANML CV9CA6ZGH
S15DU45HB -D4W9UBF6
21 18 0
4V8G8KLL2 -9V7BIB6NZ
W4H0PHVU1 4WJ4SMMMU
B7JJYQH0O 89LY3CAVN
A8T1NFK04 -5XPDP1QWZ
-143OUELWUK D7UYPQ1MC
A8SWPXQNE -5XPI9U034
-TJW7K16SD BTPMQTCHP
-TJW7D901O BTPMQ2Q6L
13XX1JC2D6 2ZU6IT6AH
-MPLD6YZ4P BTK9NOFWD
-17NLQLOQYG DGEXFG2HF
JXMY3A3M2 6J61CKBZW
A393CZQNE 8EOWX1IB1
TZOR5M73F 5EIR4PINL
FZ23DAU4W 71WN3Q8ZQ
A8T0U3H08 -5XPE24X5N
-KEOXFF19N -9T39IGZ7P
-KEOWNL0B3 -9T39FCG15
FQECIJYIM 7O9ZKCBC9
L2AU9LCEV -3KE9XGGTJ
L2AUTXO3Y -3KE9RPY04
-1408F8GJ1H CVTUMW7YX
-CQ5MI6B6U AW8C8508S
A8SWIVLNL -5XPI551C7
VWI735T2W -5V24ULE5Z
TYWUI6Y7I 5C88SNODV
-RSC9WOKKU BMQZCS8DJ
-KWCVW70YY BNSVIUDTZ
YY4WM9MLW 4259ISAMS
FZ1QX2JT4 71W7NXB3Z
-KWBYDVUQA BNRIMMBI3
-15WT60VRS0 DCDTSGT59
-X5K0STDUW C65244VNK
AFBGL7GV3 8D6FWQDBO
-S3ZN2NUVN CA6AMY5GJ
O6DV6XVEG 6FCFB5U4A
KQGIPC70D 3MBKVDLET
-U8SLVIZPN BWF6ZLIUL
LCHV7ZSEM -7M8O5T9Z4
JQZFWXYHW 6K3J1KFF4
-MPLD745MT BTK8TRWUP
-17NLR6BXVR DGEXGON4A
12B7WZ32X8 3HSH7OJOL
-6GMP5IKZZ -B56AJRT5Q
HQCCEU8IA 7EIRLLT14
-46D418T3N A1QWULTRP
-46D48EUMQ A1QWVCULW
9JGS4QN0J -9AHS0BLIM
YY4V6B9DT 4255TLC0S
-13P0LAANMF CXVNY0H6T
1285XXFW0Y 39859Y57Y
KX0YYHEJ3 6E4N2KDGJ
12B6J1PFSS 3HOLFXDUV
-13BWLHNCXJ CTAR6YT9N
-13BWMLEJ5J CTARB3HXT
AFBGRQDYO 8D6FWHQT1
-13BWLMRIGO CTAR7HVWL
-13BWMGADF2 CTARAKB2B
-10K0ZV0BHB CIWIAT76R
WLAFZQKAE -5POV820QY
S7X0A51ZR 5MR2RXWT1
LUZRJMK5V 36DZ8URMQ
LRW4G5381 37P3360RB
WLAG0WHTD -5POV7U6WI
W9ACN97GB 4VIJ38O32
-XN9XFKCYC C80DOPKY8
192KH751OQ -3ME4OS5R
116FLS0LOR 3OU1LV0NM
M03QXTSQO 346YFXKC7
M03QSEGOT 346YIAETE
M03QWNHCB 346YGFUMN
SERULQJN7 EG3ZC6MK
O13QIHNXF 207YK66W6
29 18 0
OR0KOIGQT -DUZ6HO3K
-3ZE39Y05E 8OV2J3OWV
-195ZXKSFKU DGCOCV4EU
-1KLZ8LQZJ 8C740Y3C5
18XY50H189 -XL8E5F1W
ARXEPTXC7 7FU9Y8ALC
ARXEPPYG0 7FU9YAHFA
A88F77C4X -5XT6230KS
A88F5VK94 -5XT62BK81
-19GM5QNQ4J DJ0LG6AVY
-19GM5QJIPJ DJ0LG6T57
-3ZQZAABP1 8OXZ5X7M5
-3ZQZCP1IC 8OXZ69MWS
AX619XH22 7I9UARBGN
-BMA6OPLN0 9P8C64UZZ
-19H98Q344B DJ2671RBP
-2A2EA9SBQ 8F6A74NM7
-1KMAN7DWX 8C74FBUKC
-1TERU4YIV 9SQPXVUAR
-32HOF6EFU 9XJXQSODL
-32HOEDQK1 9XJXQPN04
-JGQYYIJBS BIC6XKLV3
2Q7D88W1Y -6QUUJTR0Y
-10TYN3SXW 9P5SX6ZSR
WTUPQLP8I 4A885KHMW
194C1DAJT5 -CZTBOGJB
194466P3Z3 -DR7IGFLE
194466P98I -DR7IMB2S
-2PRK0R9BP 9W54PYRE5
194ARNWRS0 -I1KMDYAL
-1YKMRAK2T 8E9W2BNDL
-BJK43T8JH 9OVVJZ64I
WL211JL06 4C5101XX6
-19EE5HY6IC DIRY9ZZGJ
S8SHKMUO9 -6F3ZBJQ9R
-R3S6QRI9 -AIQGYY1SX
SMIHNN16B -6CHILTNZY
WWSICU8J4 4OMBWPBX4
OVZEIMA00 -93VVXZFE
X07NEZXWQ 4PPSVJSWH
-R0YQJIS9 -AIQ9KUFGC
WZULYETM7 4NY05V477
SPO5WQKW0 -6C2QV7F7I
S0HD95HPB -6LPVW8UGR
A7YM4Q800 -5XUXL6P2A
ATOW387TJ 7GWX6OD2W
WWWAPTWNU 4OMY7TEJY
WL1ZX2CIH 4C51WH36X
WWWAUE7F0 4OMY8VMRN
WQDNOJJF9 4Q19RGLMG
190T311U6D -UNOH0U7I
190T30R6S3 -UNOHRVWF
-U93CCOCT -AKZ1Q9SCI
S7V19KGAO -3QI7Z478
SPO5KARZX -6C2R35Y6Y
WSQPEWB79 4AH1M6DL0
WSQPOQ9LP 4AH1K0HBE
-Z6A2VC0U3 CUMDU118I
SMHPIOP12 -6CHVX9BM5
WRHZ58Z6X 4PSKRPNGA
WT1ZCQBY4 4AKJAH3GN
WQDNKKR8G 4Q19ZV7N1
12AOW46WPY 394REDITE
193GU3JB5P -LXN9B0C5
193GU3F6P9 -LXN9Y86I
-Z69A72WGB CUMX277TK
-Z699H85NN CUMX0782V
-YXXTUWHZW CTZRT5BDZ
-YXXUQ3GHV CTZRVKFDA
25 18 0
YKST5425M 4575UU755
YKSTAN9Z0 4575TKZ4J
Z7YXB2TEX 3ZV0KN5RH
-4EEKKNDVT -7TB348ZX5
-4EEKRI7IR -7TB357H3I
YKST2TD99 4575QSKYB
YKST93GWG 4575PD98G
-BI8DOBJG3 9OPO1W1FO
-U9YMGC2ZS BWJRCL2AK
EE5ADFARE -558KVOA6O
4NP2FO46 -AH2SQLAZO
-K12CQUM9T -9RJHZ80MA
-K12COD99Y -9RJHYXX0O
C4BRAWK96 -5LAFGRQ2C
-KB59GNRL7 -9SOX245GF
-KB59JFSEZ -9SOX2FEBM
YKST5D583 4575Q4DYD
-UJFCSMHGR BXKOGNIRE
YKSP03UEA 456WXWX92
ZFV03UP0N 3Y09UVWL1
-WFKQZDWQM C4Y72MM6J
-WFKQUHPR6 C4Y723LNH
-UN9GBWVFY BXZQT8HCB
C4BRQRW4P -5LAF43NRH
BMIN501A6 -5OMQ2LRJ9
-TP29XA0DY BU9WNJBVM
-I817DIUXL -9K48MDXPA
-I817CTIY4 -9K48MB0J0
-KB5LIQ40P -9SOHZHBFF
-KB5LG58P7 -9SOHZ6UNJ
-UFR6FIL6N BX6ESSSBM
HTR4RWTGE -4E9F4CBIF
18JW79GQ1U -1J76PHBI3
-K11YB40JK -9RJZYDLEX
-K11YDKESM -9RJZYNKDW
-W4HGY90HA -DLCO82ZTM
-BI8DOQ8V7 9OPO1Y0IZ
-BMLS4DUFR 9P9X2TTW8
-BMLS5T8ZK 9P9X30EPV
3X2N0LBS5 8GE9ZYFP7
-HXIV6LVLG -9IXJF29F1
-JQX5UPP88 -9QESD45EM
A7UVLIU8W -5XVHZO4VF
-KIN700MTW -9TJ85RFDE
-KIN6W8PVZ -9TJ85C6M7
EZ41V26U4 -50X8VO5N3
-IUSQYRL48 BGFOTZYA5
-UFR4YDMAD BX6BQVZAF
FJMZ4MBA0 -4WLPIH556
FJMZ4W54T -4WLPIF1TY
C4BL6FM26 -5LAM81BWB
-W1EWUR6Y7 -DL0F0FTH0
-235PZSX0S 9TAC6Q2EF
-KIN6RJMCG -9TJ8A97UG
-KIN6WSLYF -9TJ8AUEWQ
-UDH41ZXHS BWXHYRN8K
-UT7U3OIL0 BYMZW5D2M
-KINH07OXD -9TIVHEB8H
-JQX64BVCS -9QES6AV6Q
C4BL9OIPE -5LAM8IK8H
-W1EWYQI2P -DL0F0TFGW
-KB5LC91EH -9SOI3E8RD
-KB5LFUGS0 -9SOI3STUU
ZHRXJQU6Q 3XJYWQDG6
149LRRA7M4 -3B4UKEQAT
KJ9M81GCL 4ZP1XA97Y
-JBDQRKZWG -9ONBJ3NG8
YPAUJRM53 4469WXUOK
YPAUH42E7 4469XJNXS
-JJZ1YGBTL -9PLRYRGIL
-W1DS0RG77 -DL3KUYVWM
-BI8DIK6MM 9OPNXFP4W
-WUY08HJBY C6LVTLPU5
-UFR6FA6UD BX6EU4N25
O2V643NTY 3UBL85K5V
O2V66JDS2 3UBL78GX1
-UN9GDL4C5 BXZQWOXHY
-GB4YPOE39 -9C49F2RBP
-UMAGZUX5R BXVVBVPSS
-UMAH2F0LH BXVVC5PIX
EHC4ANSPJ -54L457MJW
YPAULM7T6 446A2ZA3S
YPAUKM17C 446A37JH4
128RUSATWE 393V9P5P0
128RURVHC1 393V9S0HK
-UWTHC1WHM BZ0YVQGFC
-UFR4XMIA8 BX6BRXVP1
-HPNTHCKV7 -9HZQSUBR0
1022SWL2II 3SOO13CQK
14FAT93W7X -38SJCGUBI
SFCPI7T3Q KC64P5TZ
SFCPHK1FH KC5IJ8EH
-WQG4FWGF2 -DN5JOQE57
13RX7YODER -3I0ZUE7W0
WCSEINI2R -5RIDEMEMX
WCSEG5QCY -5RIDF58W4
-BN17I3MRO 9PC8GEBW7
-WQEXLM94M -DN8W8MQ4C
18JHOW7JF9 -1JKRAHA20
190W6564XS -SL99TSCR
-IY3Q8KUWD -9N4T4U36U
WCSEK66IE -5RIDDUIVJ
SFCO571GK KC21Z3PE
SFCQWD008 KCA9XLSN
-IKQG9SSZQ -9LLQYZMJ5
-11FM4HIWJ3 CZNGWLEQP
191CYE14T8 -T6SXS0KK
-BOG5X3FBI 9PHY81O1C
-WQEXLHTL4 -DN8W8MDBX
WCSEFTAC4 -5RIDFY1SJ
WCSEI9I0C -5RIDFFJAR
-J0FBZ20KH -9NEDLZ15Q
OPRFIJL84 1DB0U4TJS
-JCC54Z9JD -9OR36PRTL
FDMOPH067 7CS9PR0TW
6QELILQS -AEWNHD1WO
190WAUZ565 -SKSVTJZ6
SFCRAZSAF KCAY25TO
SFCRBKVHF KCBHSFSF
14IVE3ZFXA -37BQKTZQZ
6QFZYU5T -AEWNAJ9TT
14 18 0
KPZ3DNM4A 6YU2KGZMC
KPYX1AN6T 6YU3IU38E
KFJN9SHM2 6GHJMAEO3
1Y3JRBUBA 9DTENYGGV
KFJSEV2MN 6GHIVTT6L
1Y0N385OB 9DT1444BO
8UCKKSHLK 6KOEDVSM1
1Y67B2K7U 9DUCKDSWW
-GA4JMS6OG B8NKS456I
1RYVXR6CL 9CDT6V12B
-6VGGIMAU1 ABPVIDWM1
-R14A1Y7DG BIHP9PUVF
1Y3AV4B62 9DTFNYXI6
ZW8KRFN69 44SE25OMT
KPYEEN2CP 6YSU5M9OP
ATKP4UP2D 8BDLUMKGW
1Y5YRN2JA 9DUDIWL2L
ZW0GYLQFF 448HRU8AS
CHWSZGEAM -4Y9A7IO46
I7NY5BWJB 7AE7M379I
YAJJABD7S 47IDAQ5EL
I8E9FH2AS 7BIUTILHV
I716FWMV5 79F51C5S3
Y6EHGT9AU 3Z504NE5Y
GKQFTDIKB 4V82K3GY6
I8O5A334Q 7BY79L6UV
32 18 0
-YXWHD76AC CR8NFQ5UE
-YXWHHY3HN CR8NG2TSW
G0SF87YS7 7MVII3KPU
G3NWIZ4XS 7MB2S6PI7
OVWAOASCS -5ULK4YYJ
G45P107FK 7MP5D37Y9
-Z2IYFZ204 CF59MXJ9M
-YY014VWU5 CRA8LYAKB
-Z4604FAQ1 CRQO8OITL
-Z46031KB5 CRQO8KUJ3
G45HBV9B2 7MOZ3V4OM
OXTS4RSTO -5S3RVZPQ
-YN00SQFX0 CBQRAEV1H
-YY015349I CRA8LYTVJ
-YXZVJRP5C CRA64RX8E
-YXZVETH58 CRA64EPAB
-3AFTHIO2 -AHZ4O1X9Z
-3A286CIJ -AHZ2Z9B78
PG91FHXJJ 65Q6SWKXG
SN4XIZARC -6CKCURKYT
-36QRF4BV -AHYO4E0OI
-39RZ4BGZ -AHZ1PEGWA
-2US85ODR -AHX6DR2MP
31 18 0
X0IG6XOXP 4NSIBHGVU
-LEUXFBMKE AWVSDGMXR
-32SBCOT3D 9X2TEN283
-VEH1IIF0 9OKLZUHHP
-LED94Z894 AVSF4Y03W
-LED92L0W9 AVSF4O3UL
-2ZEDIF1UT 9WPWMA3UT
-LEDQ5V2EY AVTGWBA5Y
-LEDQ9K1NR AVTGWQJSS
-J85JFB27F BHLY3E7S4
-L39YOGC25 AUIKLQ7KU
-3AFSLP77E 9YE86S5SU
-YH8PHHLFX CB3PNJXSB
ATNW04AY0 7GR77EECC
-LEUXFY62J AWVSDHKVU
-136VKH61A -ALYN43TGS
-LEDFMHEHU AVSTH8ZOK
-LEE9DRPLA AVUN9P886
-LEE9ERTSY AVUN9TDIE
SORMP8EVC -6C22RCEEY
WOIWGN3X9 4K2FOSX4L
WTU3DUU8Y 4TF7I3I3A
EFDMM2UD2 5EHA30R50
WHU7Z4GB0 4CU7AAUNB
WMN4CHPQ4 4BZ3VGHRB
WMN4L9Z6Q 4BZ3TJIAG
X1DWZ8ZJ4 4SD6ZUU5Q
X1DWV09XM 4SD70RLSO
WTU4GVOHL 4TF6WVYM0
P0QJ9FAH1 VIX12II
WULO5J40M 4IRPUKQ5U
WULO1F2U7 4IRPVFXQY
WVGSCVABO 4ILXC3BPQ
-YMY4WEK50 CBP3VOUDZ
WZ6G9K21D 4O371F5QJ
WZ6G8SI63 4O371LADV
SORN1IY54 -6C22K525Y
WR83FNPPF 4PW21OV45
X1E0RN4PW 4SD8WM4OO
SSALJFP8R -6GLZRD8GO
OWGD2ZREZ -7XSSO8BZ
WPAH1ASGH 4S38OCYXP
-Z3NVBZEB6 CDFW064BC
-O2V9A6YUX -CW40EU6Y4
-Z7MC4HNMF CRYHQT3H5
X1DIV6CKI 4SD0C7ABS
WSRK1YEGU 4U5C7DVRX
WQIP00HQC 4Q05VJ3DY
WQIOXZO8I 4Q05VZ44G
WQABTABS2 4UQH1B6CB
WQABWR6Z8 4UQH0KPYC
WP3SNS4OX 4QBCN2H2F
X3JL89IUU 4N4BVI9JL
-Z2HQTH5SU CF6Q3OH52
-Z5HUQAB1L CRSQXHHRF
-Z5HUMTSFB CRSQX8BAA
WUGF8ELWH 4A9ESP5CM
WPGVJANMT 4UCMUTL24
X1DWSJ4WD 4SD70ICDE
-YUIEAMSRF CQZLEMADR
P0QIP1MLP VHN9PZY
WTAMFI1HX 4TR30DAEC
WJK14TLM1 4CHD80T3I
P0QJADTWH VIZPR1H
SQLM8GINT -6BOWM0RRV
WUGG47U7O 4A9F4BQK5
-YMZRXPTWM CDGZ074GU
15AJKIPP9R -2UV0KYZ4R
-Z011G1FWU CU3JR0VY2
WLVO2JP8D 4R0Z9NTDV
WP421VQTP 4JXF1GRJZ
WP4201OR8 4JXF1ULT3
WSO14OVTJ 4U8AIS7DI
WSO0WZL40 4U8AKF43B
WPGZDAQ5L 4UCG1AHN0
-YMYSHPCV5 CBPOCH2MQ
-YMYS5CMLT CBPOB6M3O
WJFE4BGGO 4COAEPZPY
SOSHH7R01 -6C1KO6XFK
WSRK1Q964 4U5C7EKVJ
-Z2HP3BID5 CF6S69DHW
-YPI05OM9I CDS7942X8
-YPHXT9DXV CDS5HSVEN
WQ6EC7U0D 4RWC6GGB9
WXEAIB9TD 4Q3U0AHH7
-YUKC9PY85 CR11ULAJZ
-Z2HP65PI4 CF6S40HU4
SA5AXC5H2 -6EUQVL3MR
WRODN5PIF 4RKP87KC8
-YMY4XFXE1 CBP3VSQVV
SO9KH4MMB -6CCICKU6R
-NID4FBXN -AIJ6TAZMU
WXY24MU2Q 4Q7MSLTR4
WXY2D4CFL 4Q7MQR5G4
X1DKDMEEJ 4SD125TKE
-YN00X6VCE CBQRAVKPY
WSO177KR4 4U8AGHQ5A
-Z011FUIXX CU3JR49Z0
WXRYFUWEI 4OEGQJ66E
WXRYH3FFD 4OEGQ9A88
WYVBKK9K5 4SUA666B5
WZ0UH4DWX 4SVI8FEEH
WOJZ6QAI5 4K1GLKPGC
-YN00P0IPR CBQRA0V6T
WUGG4A1VT 4A9F4B8ZZ
WSO43T5TS 4U87UZKMW
WSO4ATINP 4U87THYN6
F2UY5ANP2 6DEHL521H
WSOUN98ZL 4U7LJXNCO
WSOUAGPKG 4U7LMNHRT
EC2LGPJ0Z 5F96QSAM0
S64931IJF -6L2OQ7R42
S649P0LM8 -6L2OM7JSO
-YMY4PCZT3 CBP3NBWO5
S5NG2UPQN -6KS5KXACK
WZ0UFTHCE 4SVI8D5D8
WZ0UTB6DZ 4SVI5H7SN
WSOU3P24D 4U7LT7W6T
SF9DJYUX7 II5PN6Z9
SF9DJV7AN II5O8T4P
-O2VIE32BM -CW4KEXN8V
-Z01VXI6ZB CU3TXGRSP
WQQVT4VIW 4U2PBD0Z5
WQQVOIRWN 4U2PCCB1G
G0UVMESTK 7N55S7XKT
WQQVOQ75S 4U2PC8A1B
WQQVT1U9B 4U2PBB7Y1
P0QJDJHOY VJ8JTMO
P0QJ9VG3P VIYAA8I
P0RZITWTP YUOHL7H
-Z3N3LP0KG CDHB55EEK
-Z3N3CA9R9 CDHB4626Q
SWOYJFA7K -6APQ2QY9M
WQABW57XY 4UQH1X49U
-Z3NG45QMZ CDGO66C4Z
WZFPBNHEO 4PVUZ71X3
OWGEJ9J2S -7XPHIH60
WSRK4IKXE 4U5C5S9UW
-Z3MDBVHIO CDIMY89JK
30 18 0
-LDOUUO5JP AWQXFSZY1
-1BYKEM3S4 9QD46LAE5
17J5N5X078 -15NFEDLPG
WZUCLRK7J 4NXVKIQQ1
WZUCMOB7I 4NXVKBG7Y
EAFRX01I7 5GCHUY2W4
-3IH65M3VE 9YQG6WZFN
EHA4W3GXJ 5DYH4RHU3
RZKWNN5UV -6GV3FTKRN
EHA6MGNA6 5DYIQL1J7
17CI7JALT4 -1FQ0CWUG2
EHCI4V47E 5E0NKNEW3
WS5NE16V2 4TRWTRC4H
WY62AUIV2 4T2393YPN
WHRDN61RH 4RX5KA8JU
WY4IN5MK3 4T1WIK6ZY
WY53QJIGB 4T1Z1FD26
1YCWZI6FG -6VALJCZ72
P0YL27H2S 23VJNW0A
-QU0AHYTK -AKAAU7R6W
-MYOH5CSHN -CSHE9PO3H
FM2FV0NO9 73AKR79XD
-YYRK7M1LW CD0F28SNO
WNRDR0GKC 4QM0P0JDV
-O56UGNPPP -CVMK48DRC
-Z2GS0ML8T CDBE8QJSS
-Z2GRNB9VY CDBE7CKDT
WLBJ4YFLZ 4C9H8U6LJ
WLBIYLNW5 4C9HA7ZWA
DQTGWXOT -AE455RZ4R
WRY6418CF 4PQB7TOCM
WLBZ5K6TS 4C91QU4R9
WLBZC5F62 4C91PEH2C
X1RXV00I5 4SA96REYJ
WTA2AV3TM 4ACS6ZHGV
WTA2FQ9O4 4ACS5WWPR
-YYRLOHU1Q CD0E80VHH
WKIFS6AE8 4C9AL0JJC
-YRTLKEBGA CC8W561PN
-Z0URNWUNT CF0B3I5FQ
WT90Q1VCF 4ACEXT511
WT90TVXQF 4ACEWYQDR
SSURSB0WI -6B99B24CZ
WPWIE3ZY6 4UT2WWH3J
X0YWGSOKS 4RW2TFM52
EFIKOM7HR 5F7CBQLOP
-O5G6RID11 -CWCWJ42F9
DVQJAAFR -AE3CMECLC
FM4I82EER 73GWTX743
WQ52552XN 4UF80GJPN
-Z2G89SUNH CDC5WKBNY
-Z2G7VV714 CDC5V400H
-YYRLKA6JR CD0E5TN5Y
-O56Y8AGWQ -CVMT7XO3O
-MYO2CHEIY -CSHN4KV7H
-YO5JAOV2H CBTPK69P6
WY4I8WUI1 4T1WGOE6W
FPYEQFK9P 72TM7WYI2
-YR2B4O4L5 CDWS3SC1Q
-3PTLCO602 8MPIF4648
X0YWFRU4I 4RW2SYAP5
-YRRXFGRP9 CC81T2VND
SP8QFNOZN -6BYCYSZEV
SP8QR4KS1 -6BYCWL6II
FPYLYY2RG 72TS8UUU0
-O56Y4A550 -CVMT7KPJ3
-O56Y06B04 -CVMT7771Y
-YYVU1GEFG CCYFIAMR3
FM2DF187K 73ADN7C12
X0YWFBX78 4RW2T4R3O
-YYV988GVK CCYPJEIIK
-3V8FZI64Z 8OANX955G
WTA29PCCF 4ACS6HXEN
WTA2EASWD 4ACS5HHKU
-YRTLGXBZG CC8W4TC8Q
WTK9N7IEH 4AGIELG2A
-U8NG99NX -AJ3A1RUSL
-U8OAQYG2 -AJ3A579ND
-YYRLX0YKV CD0E8WXVW
WSKQ1QIDD 4AOBJOVD1
WSKQ84JKZ 4AOBIAAPG
-MYO1KVQCX -CSHND7P4W
-MYO1QADE6 -CSHNDPDKY
WXQFNQ239 4OG9KBKB8
WNRETHE2W 4QLYUCTBB
-YYRLDE1J0 CD0E55HVW
1NAMHS96O -6X5ICMFMA
-Z0WHNOP4F CEZ0898K5
WWDP7N367 4OR2NDVOD
-YYV9IIODE CCYPKH5MR
-YR29CZCG9 CDWQ3IWOJ
SSUNZXO9C -6B9C6VN91
SP8QV2RWS -6BYCVNXUW
SP8QCH9AS -6BYCZ9CGA
S60U416S0 -6FN47F1IL
1YD9S214Y -6VAI9T05T
S60OCI5WQ -6FMYE6298
SFDF2OOTA LJ75GBBB
-2VFDYDNP8 9WHUD9AVE
WNRATQ1N7 4QM67Y84G
WNRAWDYUG 4QM67D73Q
WNREPK5CE 4QLYWIQZP
P0ZAJMJBF 25HV0B4B
19 30 0
134P4JL53K -3QH5GOYJT
MJ5RPRY83 6OU223FQ2
M9VBCRTKE 66X8DKHUF
-CZJZWEW1U 9VH0B4FWZ
P09XZ9EYU VXJNT0BD
M9VBACBLA 66X8DX9WB
M9VB7PHL2 66X8EPEND
-EVRBMAQYX -C02K7XZC4
191XNVJZGE -O56RQLM
-ULRZ5ZZFF -DGRK3LQUC
-7HM011MDT -88GFCT39M
-UHRMLS2RR BXEA0UEYS
-ULRYC9D8B -DGRK123PO
-UHRL9X83I BXE6YFU48
OWS8MGER7 13AB0RHLG
-RNQCL6Q7W -D7KOKMT2G
-EDLWPVT94 -BZG7XW94L
M8IX4XOA9 30GLVDX23
B7XJS2X2G -92MZM0YPW
SLWV5999M 5NW7W4ZIR
-S2RQV92XC -D8W2ND3O1
-S2RRHMYAF -D8W2PBJ6X
26 30 0
-19GF9OHHOB DI6B2QKQ0
-19GF9NKVEO DI6B2HP5O
-KG79A8TWE -9T8YAR8GB
-KG79BU1JJ -9T8YAXO88
-KD8RFJ8X5 -9SXEQ2EX4
-KD8RH8V6C -9SXEQ9C61
13T2EJQ9IP -3HLJN02RI
-19H1BMPRZS DID32B9WK
-IZYPADLL9 -9NBTB2DT8
-WTMKEU8DL -DNFSTQXI4
-19GE7RQ3AW DI2EZPGPY
8NOKX4JDP -67PQQ0IRP
-K0S28K07N -9RIW229QD
-KD8RNAK1S -9SXEG1M8V
-KIB5SZ0R4 -9THHVGBW9
-KIB5QB2FJ -9THHV5JDX
-19GF9KMH7I DI6AR0MNR
-WLDBINMAM -DMPRC014H
-K33IJZ8IO -9RSAVGX8K
-J7OD2ZQ36 BHKHH7US5
-2P2Y9HPY1 9VMHXD1DU
-WNB8RHWJF -DMVZDX8Q9
-WNB8OE55A -DMVZDN9PR
AEFTAFW41 -5WP0JUI2Y
-WTMK3QHND -DNFSU9C3Q
-KD8RHM0G9 -9SXEQ6SGZ
-KASTGBPJU -9SNIVP6AZ
-K0S27U2FC -9RIW0F2H7
-IG81NQ0A -792E4HSDC
-KD933QKSP -9SWZZBNSB
-WTLOSAGDZ -DNIABPZN1
-BPSNJCTSO 9POM03KAB
-KKXJDWDV0 -9TSGNHWCI
-WTMKAM7WQ -DNFSBH4QC
-KGTQT6AN1 -9TBVYWFHP
-19HFTNBU1Q DJ19NTJ38
-JUR45FNEN -9QTSR7ZPN
-GFDKRVS2X -C5XNCXW6S
-WWWDZGVH0 -DNQPE5BUH
-K0S285XEO -9RIW0GFVR
-K0S29IFVC -9RIW0LWWV
-WLC0MGJW2 -DMTF88G6B
-IFCZVYL8 -792C9H8EG
ACBMIHCI9 -5X2T1DWHY
-BNNOW18XK 9PEO25WTK
ACBMKLG12 -5X2T11FVQ
-WNA3CBYB0 -DMZ7RBXR4
-GM5217L3R -C6KWDR5F7
-KBHFI87V9 -9SPTSFUEA
-KBHFFA7EM -9SPTS3WCP
-JVA6ZK72T -9QVYFCTR9
ACBMY0YIP -5X2SQ9TOC
ACBN22S64 -5X2SPJNO4
-WTLO8X147 -DNIB04SE4
ACBN3FX4S -5X2SJEUMV
AEFTOJX0G -5WP08WOW1
-WLDBINVT1 -DMPRBRD73
-KASTHHLH1 -9SNITTL8K
-J7OD2XY89 BHKHH74SH
-19GF9LCMRY DI6ARMY64
-WLDBJ09K2 -DMPRC14QO
-J824L7392 BHLNGXRBY
ACBMI6WAT -5X2T1H7A0
-WQPI0RHNM -DN8KJ20S1
-KAT5T7JAL -9SN3C4487
ACBMS1IQE -5X2SYR04N
ACBMOUEW0 -5X2SZBNPN
-J7NLAS475 BHJF0R5NA
-WTLORWZIV -DNIABHCWU
-WTLOHSI4K -DNIAAUWW5
-YY7TB4IMF CEOKIYMSE
ATQPCYKVW 7GIN56QBV
-J7NL6T2AA BHJEV6Z45
-GM523PJN2 -C6KWE0AZ3
ACBMK286O -5X2T0YIRS
-WTLOSLKHG -DNIABIEGI
-WTLOSFT4H -DNIABIVM4
-KASTGM7DY -9SNIVQ7V7
-KD92YYSM6 -9SX09RP5G
-JUQOMW3ZY -9QUC39P21
-IPI278YNA -9M4K778UI
-KD92ZLPOW -9SX04ZZN3
-KIAVHL8G2 -9THUSJ5GK
-J7NY8LVXG BHJWVVBPE
-J3VPW2QQ4 BH62PU37L
-19GNF33HAV DJ0FWDPF6
-19GNF2AF1B DJ0FWHBL9
-KASTFOX9S -9SNIVKXGA
-JF72B6A7Q BI9DR39S3
-WQPI0ZI4K -DN8KJ2LO5
-WPUZVS3E2 -DN49GCUWM
-J824KKD52 BHLNGV8LE
-KG797ILYT -9T8YG6B0C
-I72PLK16X -9K17TWSV5
-KG799KKDQ -9T8Y9YOOE
-K33IKCI4S -9RSAV91NV
-6PW1AOG1B -B7LIQJ30D
-2P2XGMQ27 9VMHUA5KD
-KKXJEGS7S -9TSGNKBEZ
-WPU4PS1Y3 -DN6PJXTBQ
-WPU4O4INS -DN6PJT04E
-WWWEPQH6X -DNQNCQZWX
ACBMKVGAU -5X2SZXY9N
-WKT6FGX5Q -DMNYZ2WQZ
Y1UO86TCU 49FY11NX1
23 30 0
-VFNIAGST3 BZKPIJAR3
5L59MZ55U -9S9BQXRR3
-BXSIHM9AF 9QP8TQMNN
-N9KU44C29 -CSQ84XSY6
-UGS59BE7L BXAFCLYDJ
-WH5UYMZDU C54D00VIS
-KFN19HKV0 -9T73DT6HD
-KFNBPRYDO -9T6PHJNJN
-KFNC8NNYS -9T6PJO5K9
-VFNI655B5 BZKPIJD9S
14FYDCAV9B -38J8X1I1N
-ULULXYUMF BXU5C7500
5L5BK40NH -9S9BCU6FI
13S3VWDFGS -3HYMBL60O
-BXSII0UNN 9QP8TSHLM
-UIOEFTDB2 BXHU3HB1L
-UV82TZSN5 BYUQXFK6A
BKH6Q3I28 -5P0DUEOQ7
-BWFZ1BF3P 9QJ5ZUY0Q
-J5R08ZSR4 BHCDHB49K
14FYD7FHKP -38J8Z4KOO
W5GOCY34S 4WBLXXAXT
W5GOC8EUQ 4WBLYP33B
14FYDAVTXE -38J8XOYHL
A3HUSZTWI -5YNJ1NA6V
93NKLR6QF -64YJ778K3
-N7XSX2IB8 -CTBF0SVYB
CQMTJNOKE 7ERE2RQGX
-NVJAXMQZS -CUQHLT8O4
9ZDGY6JHP -98G2BCSOR
-ULULZ6EM3 BXU5CDOCA
BKH6QOKR6 -5P0DT4O4A
UGJYS28PN 58RN2YWBB
UGJZ0KBFT 58RN1ABAU
XLN1UWLCC 4KYQGTGXP
14FYDFQZEI -38J8VM358
5TMCHQ79Q -9R86KCIEG
-KFNBXLG7Z -9T6PQ2UHX
-KFNBPP3ID -9T6PP6UBY
14FYDB680R -38J8XIDA3
O5161XWO6 3TI2K6WQH
-NVJ1LFDFP -CUQJLBEQ8
-J5QIDVK8D -9NZF5APH9
14FYD7J2M4 -38J8Z0VL6
14FYHLW2ZH -38IVOWVXU
-4D7TDG8V1 A25P8AD1R
14FYD8TKDN -38J8YJSLW
9ZDH1V2P1 -98G26575S
-KDRWC232W -9SZ49QTRR
-K0CQN5P78 -9RH5TRQCN
-KFN1AH4NJ -9T738W8L9
-UV82TAXWS BYUQW78A2
14FYDHAY2Y -38J8UYV4Z
-K0D58GOYQ -9RGNKW72D
OYY75ME91 1AUT4Y8W
-5Y02F9BNJ A80I0ZCLX
14FYDEANS0 -38J8W9ZUS
-VFNHNT0LH BZKPG4VF2
13IJ3QU6B9 -3LJ4XE0HU
-WQ0D4R3U0 -DN77ONU8S
-WQ0DA14VO -DN77P36BF
W5GORFYFG 4WBP13SSU
-BWFTJDPTZ 9QJ1ARMYC
4ZGV1ZMMO -9UVST9EP5
YZYBFJPAE 41Q4Y26L8
GDZS7I67N 7825SWC93
9ZDH406XJ -98G25NBD1
14FYD9M9N5 -38J8Y7VRH
-KFNBKO45R -9T6POMRBI
-KFNC2LZ6W -9T6PQNGA1
YZYBHRILT 41Q52IB4S
-VFNHSVZP2 BZKPGO3SJ
CQMTJHJER 7ERE2RF9Q
1458R5TRGL -3CVQV9XKD
UGJZ7RL3J 58RNOSTAT
UGJYZSSA1 58RNQDKZF
O5160NY1S 3TI2H7M23
-KKBC34G2I -9TPLUIR1Z
-WH5U2JJY2 C54BL8U2A
YZYBK9JK6 41Q56F0EY
-VFNI83A3Z BZKPIQTA2
-UV82UQY0E BYUQXIIM5
YZYBL0KUO 41Q58QCR1
17 30 0
-10Z79NXRNV CKH7IAZQB
14RINDARDF 1YTU5OTQT
14ZBQ7545D 2MVRK268M
EIC02Z81K -8MNDGGFW0
GC7JVSGZB -4QF112Y8M
MXY1RY31P 6MIMS3GAC
-I090GKEH2 -9J7VWG2KX
14ZBKSOXLU 2MVB3A4QQ
184GS6UVDG -1WOM8SF6T
GW1UFFG1V -3WYCK48JD
MOV8Q0L8T 64NRQP1XD
D95PSKAL9 -8VNGM8WMF
NVCQRD98Q -2OHURJJBI
-I08ZI9CAV -9J7VTE5HM
LILS73YJ5 -7P4T3OB05
-12NT522PBR D446G6557
-U3J9NEXMY -DF7AE0SFW
LW1W8QHWE 4L5OY71JF
14ZBQ5O3R8 2MVRN9X7Y
LW1HU0BQ4 4L4XJ06L1
L9LOICJH3 3F5QBVQFI
LILSFSIPR -7P4T2C0DH
MDLH0029I -7G3X0IYGQ
XL62FUAPV -5I44GDJ42
L943HJJHU 3E99Q6OKK
-I08YCVNYX -9J7VOM7RL
-I08ZA5JD7 -9J7VRJJPD
QA9PTJMRC 2V801D0WT
14ZBOPK0KL 2MVN60NBB
24 30 0
-BNVXAGM0L 9PFPYVJ42
-WM70ZMDFB C5NTG2EOP
-WM72NSWUW C5NWSIB10
-K2RO4K2YY -9RQFEJFW9
-K2RO0UVX1 -9RQFE4E7K
-WM72SWTGM C5NWWNU1P
O5XHGLN7Y 3T6B61UA9
-WM70W8SPP C5NTFPBCF
BIRKXO3Y9 -5PBYZ1SA8
-WM70WMU9B C5NTFSX9I
BIRQR1D90 -5PBSRLP1B
-WUXYW8TWB C6LSD8KAO
-BNW249MQH 9PFU4PLVM
-BMLMT8C94 9P9ST36K1
-WOL81B78P -DN32D3J8O
-US5IBCPEF BYIRDR67Q
-UFR4WGMVN BX6BQRUQ7
-WM7119LKF C5NTGAWW8
BIRKWA1HA -5PBYUSW9O
-J3B62OY2Z -9NPKYAV1O
BIRQGWWXT -5PBT0CQLV
BIRKPXAXK -5PBZ609JT
13W6Q7RP8I -3GEOPGMDV
-J6YNFL9QK BHI39FRJJ
13W6Q13127 -3GEP6MOL0
-IZDDACAXA -9N9XCIPOX
-BNVXFH8I8 9PFQ2UYO6
-IZDDCGJ4V -9N9XCRFFW
13QYP75KZE -3IE5U5VPA
-WUXYYXR00 C6LSET27O
14H2CLD54W -382M9F52W
-WIRBIGNBA C5AK7LB8Z
-KINH0O1R3 -9TIVPWYEJ
-US5I9ZP64 BYIRDK0JU
YZM4TGVNT 41SYQW6L7
-WJL2TAC81 -DMK29M3KL
-VHRKQY1OT BZSS5HTP7
-KINGVR8LH -9TIVUWH3Y
-UVOMZ36VJ BYWJIKBYU
-WC8QTA9KQ C4L8RHYBH
-WC8QRRMYC C4L8UWDE6
13RNA7YH7I -3I571BLXI
Z0U8HDHSR 41IR7CMAZ
-WIRBJF3LA C5AK7BX3H
Z0U8HG8W5 41IR8JXH6
-BNVX5W2F3 9PFPYCL4J
-BNVX1UCXK 9PFPXTYBI
-IZDDE4P5L -9N9XCFPI4
-UJFECKYB0 BXKRL82NE
XM6MNAFR0 4KU8PUB0M
-19H5MDUWVL DIEP8MD17
BIRKLET2X -5PBZ7CWUL
BIRQSKKNG -5PBSRBG4U
Z0U8FGG2P 41IR2C77I
-UJFECWC11 BXKRL9CYK
YKST00C7B 4575RFP47
-6WNMTGRYX -B8A8JWOOT
-WIRBK2V9V C5AK7EHLK
A64H8A6BZ -5Y6R48SUW
BIRKS16H6 -5PBZ5MKNU
ZLUYSY1UQ 3WL2O4M75
-KINGZ1P2H -9TIVPQSQ9
-BMLMUNZU1 9P9ST9QKS
O48ABSWCT 3TTKR10M3
P15AT5YGN 21L3GU2W
-BNVXAYI86 9PFPYZX15
-UN9EZMMR9 BXZNSBEAP
-IZDRPB5R9 -9N9FYTEBP
-IZDR155KS -9N9FW1W15
-WM71IKVKI C5NTI45N3
14H2CUG2JH -382M5P3TB
-IZDDC2FQY -9N9XCAB2H
-WC8QO9N60 C4L8U3PGQ
-UN9EYZANV BXZNTCBBQ
XM6MF8AW7 4KU8QPVI5
XM6MLXFSD 4KU8P7N0V
-BNVXA6G88 9PFPYQVFF
O5X9WEL8E 3T5UWWFIS
-KIN6VJN2Q -9TJ8ITNPB
-WM72ODSAH C5NWW6R5H
E0B0T56QU -581H4YHEP
-19H5M8LULU DIEOPNS04
-KGJ4TYIAG -9TAAPN4EL
-IZDDEAACA -9N9XCGEQF
-WM72U691P C5NWWCQVN
BG0676U6F -5PU9TMSAS
BG0620YY9 -5PU9UL7QK
Z0U8JT1CQ 41IR80DMI
Z0U8IPTWK 41IR89GLA
31 30 0
-21FMOPTF -AHU17140C
-21GA5NEF -AHU19NHEE
-Z2IWXPL7F CF5BCV0IB
WTU3Q13VA 4TF7FI36Y
G0UZ6ZXVQ 7N5IZQ3TJ
WX00161FD 4OKMF8WYT
WWZZZWUF9 4OKMFIXVW
-Z2HOPE9GR CF6S27EQ7
70WMZCEH -AF2TZHPDD
WTU4SJLGT 4TF6UEGIN
-YMY56JH2R CBP3WQYL9
WZ0NZOTD4 4SVGLFAWQ
G0UYPSALI 7N5H879ZA
-YPHYEQHUL CDS5K6PCM
-Z2IWS1IX5 CF5BEAYW7
WR83CGSLF 4PW22E5O7
-O2IOKZL0T -CVDI54LJJ
-Z2IWO7QJR CF5BDW57I
-Z3NV7GI0S CDFVZP4UO
-O2V8S6MQY -CW40D7T8W
-MUC4TKWJD -CS3H0SLE6
SQL7JHLUL -6BP6DOH39
OXSIE33I8 -5V0ASKF2
-28GU6ZK76 9SZYH8VXP
SREIZNHN0 -6BJFY2JBM
SREJCCUQ2 -6BJFVLYLY
-Z3Z5FGQ01 CUG7QPUBP
WTUL1WKU9 4TEY0TBYV
WR83DCUU7 4PW226ARI
WR83EUEFQ 4PW21UIIC
-Z2HOQWU1P CF6S4FO4Z
-Z2HQBXKS9 CF6Q1S7MF
-N2I0D2Q35 -CS3064JXL
-YUIE7KJAS CQZLEE3LQ
-YXW95JJWM CR8JR2DBZ
-YXW9G5YLN CR8JRUPE1
-Z48KMHZLK CRPIOPV1C
-O2VIDJN8X -CW4KGUMN6
-O2VHYHRRG -CW4KFHTNM
P0SAF4FM8 ZJLMLA1
-G5QCR831 -AJEQY55PP
-G5RAB9FR -AJER1VI5F
-LBLJTTL6R AWI85XR0G
WTUL5FRUW 4TEY0253Q
-Z2IWTNCP4 CF5BEH7PR
-GA1X7V5Y -AJF5WPK97
-YXW738SA3 CR8ISWU3C
-YXW7B61WR CR8ITHZ0O
-YPI0SG7ZL CDS7BKK86
-YPHYGLOQX CDS5KBL2I
-YPFMITYS5 CDQEDSR28
WTU3QVUS8 4TF7F7KOP
-YUKC7NO63 CR11UFRR3
OXS0J0R6M -5W521AZG
-Z464DJ59J CRQMEOXNI
WTU4XSTWX 4TF6TA4GM
-N2HZQAYHH -CS30413GR
-N2I0A5N3A -CS305UX74
WQIKND0S7 4Q0A4E1DY
WQIKLQE8T 4Q0A4QXOZ
-1K10H9SU -AHRTB6J5Q
-YMY55I3WJ CBP3WN229
-YXW7ARYE0 CR8ISXXEL
-YXW70UK8M CR8IS7G3A
-O2VBWC8HB -CW47CVP6D
-28GU4L7RY 9SZYGZM6O
76HYF5RE -AF20H6D2F
-YXZV8BR6A CRA61UWBU
-YXZVF2MZ8 CRA62CWYB
WSO0ZYXFT 4U8AI13J1
-YXWHDOUEP CSQNMZM4L
WXXYIAXT9 4Q7LW854R
S8K5MS7IQ -6FCO1OM8S
-Z47V24C9E CUE55RKC2
WYVBR6IYY 4SUA4R6JP
-G5BK6PSG -AJEPIW7WP
-28GTWA8YZ 9SZYGACKN
-Z2IWQE03R CF5BC4QA7
-YN00TSJAR CBQRAIUCA
-Z460D6CXS CRQO7BXV5
-N2IDVR1RH -CS2T3P829
-O2ITFPJC8 -CVDS2P4E5
-YY0160WU0 CRA8M1C4J
-Z464FCSJW CRQMES84C
P0SAI1TL0 ZJRHDKX
-YMY4TVLQQ CBP3NSW4V
WRYEBJ50C 4AMO8OEC2
WRYE5XIAJ 4AMO9WQ68
-Z2IWSFTRN CF5BECKIG
-O2VHW38C0 -CW4KDBAP3
X1VR96052 4NHLT30U0
X238ARXE6 4RVCS7I2J
-Z48KNO2IM CRPIN6GP7
P0RZF2UZR YUDXA37
76I2YZBF -AF20GGQRT
-Z3NFV1JV9 CDGO583ZF
-YXZVHSVOI CRA62JCJR
-YXZV5GWCH CRA61MEVZ
-Z3MD7CKGZ CDIMXR9FZ
-G5DCPXU8 -AJEPP38Y4
22 30 0
-TTIO5H912 BURAOM2XQ
9VVDMRUNC -98WC1EOI6
-TTIPK84VZ BURDNL9AK
-BNHP0QUYW -8RRT611FC
-8RZ0MINKJ AHLN9K44L
-13RNWILDY3 CY7PFZ108
-BSXVJBTFU 9Q32N38WG
8EOIFLTMR -9FHWBYMNP
WC64IO73A 4UWJ4BOWG
6FCTI13JJ -9OKFERICN
-8RZ0LSNH8 AHLN8VEBI
ALAE775U7 -95LQ199R7
9VVDPK8GQ -98WBYIPXX
-BQ9Z2VJEB 9PQTP9UUJ
-BQ9YDSH7U 9PQTM2FUP
6OQ8836PY -9NEW9M8CP
-TTIPLJ2OL BURDPH8T1
13L8IX5CAD -3KJC0ZPEV
-BSXQ6QRCM 9Q2YA8CT2
-BQ9ST5YCD 9PQP5FJK9
9S889S6U8 -99D8I4EO8
WC64E5KMP 4UWFY42KN
Z3U80RHMH 40TE4MQJU
Z3UC6661N 40TNNT53F
28 30 0
AT7KZR6C0 7GICFCGDK
-3GWZS5KLA 8M8COGVCX
-NN0NX9QKO -CTYE3QIXD
-WFQS3TA5X -DMBG1QLHJ
-J7PMCGA8K BHJ1S6OV0
-2A2F6NAYF 8F6AAM6FZ
AT7KQKEE2 7GIC6JD8F
-19IA74I88O DIDF33ZXL
-J72LEUT6R BHGV6WARF
-J7KSJNPHX BHITFN5CL
ATPHUELYE 7GZKE80HQ
193W2YZK6F -LDRC7BJC
-NN0U8DFRB -CTYF5DMRS
-JI8HJWDXR BIH8NZ1KM
WLSJTJ3WG 4R1HGUDFG
190Q961QGY -VBYYEWC9
190Q95P39E -VBYZ9Q50
ATQ7R6Q8R 7H09BJZJF
-3GYGLZD6K 8M8MFSVF0
ATPESAYPR 7GZHGAFRP
AUNDP11JB 7HW73JWV8
-WFQS2KRCB -DMBG1NK7T
17KFMUC9EA -136ESCDKQ
-19I9ZWMKTR DICOEDZ02
WPZX2UYBA 4Q4AK4TBX
12ACR9E0D4 38RQ3T4G2
12ACR9KX6Y 38RQ3S7WC
-3GYGNM9UK 8M8MG1F5I
-19IHGURKE5 DJ4BS0TDR
-WFQS05SU0 -DMBGAG65C
AT7KZYLID 7GICFM9KW
-19I9YV328Z DICKJRIFN
-19H98PTP5Z DJ266X6BW
-KFWM7V0L -AJVTFCZZL
-19F9GG9F4L DHWA3A4VN
-19IA73IXXY DIDF1JCT4
-19IA71MF84 DIDF0ZBSG
-JGQYSUSO8 BIC6RW6DR
-19HO0VD0X7 DIZUTNF5W
-2H9NM0EJM 8H1CGW6XP
-19H74V6L10 DI9VNTHP2
-19H74UWIUU DI9VNQL87
-GQT1AQXPZ -C71YCAOJK
-19HTJ5GNHP DI8W5Y224
-2QWAHUQTL 9U7QQUZOK
-2QW9N4YHL 9U7QNKYW1
AT7KZZ9BV 7GICFLTVY
-19I9YVCX2H DICKJMAFB
-19IA73LAJG DIDF1KK3M
-19IA71KDJB DIDF0Z8TC
AQ9AG3L1O 7GSW3X9Z8
-J84LOGXC3 BHLV8FPZ2
29 30 0
-30F2W1J8E 9WTSLDLIC
-30F2WA2B8 9WTSLER9R
-R3QNXTNY -AIQGSS0OT
-30F2WZEPJ 9WTSLHFOW
OTRUNUUHT -9NF1G146
-1XXRPOBFS 9SQ7R99PD
193U3RCYNF -LPJVLKN2
AT2SPC49Z 7GTP0LXMI
A7YNT26OV -5XUW0GHII
-2PX7NEW52 9VPV0WBHS
A8JFP0NTY -5XR7AMTGW
A8JFJAWT6 -5XR7BNMQ8
-2WMZRUIAG 9WXL2I5GW
-1VD23IJZW 9SG9Q0C3C
17OOM1VS6V -OLEDC6Z4
P1Q8MBXES 4OAZ7S2D
P1SEH6IK5 45WV1DPN
-JSP4MSHU3 -9QLM0EYZD
-1VD25EB5B 9SG9Q4S21
-30F6COYSN 9WTT48GBK
-1UEHFN3T7 9SCK6YXET
SCFVE18VD -6EF1O2VIP
P1SNM8BHI 46HX300S
193U6BC90X -LPB1DUTO
-1Z8XP5B6X 9TDADLLHY
-30F2P8CHY 9WTSKBPLZ
-1VD1NKBXS 9SG9OZXEK
-1VD21G3J7 9SG9PUIDG
S8030SWFV -3BFVMSLJ
193ZQMEVMX -KQHN3YW5
SCFVA2LTG -6EF1OMHYH
-1VD232E58 9SG9Q0RHB
SCFVGGHGF -6EF1NEL3D
17K6Y93RYP -13OL0AQ28
190UPSOVXB -V10KBK3O
WQDNGHAMS 4Q1A0RNC4
12AHQO3TVD 392A6GKAS
-1XXVXV5IW 9SQ81GUW5
16 30 0
-S8Y9OXY78 CALG20TUM
L06X95UCR 6DOINKJ8H
OYM0FN3IF ZS0VG3UO
-S8Y4ZX9D6 CAL6P7ZQV
-17EX3EBRNM DFWQFLT4R
D3UFSHIX1 -5EH2SPFME
OYM4C1BVS ZSGW3XGG
LA1BRVW8A 6VIFN22R4
-Q5GM33FT1 BF0OHTJX0
-RXEVFA3RO BNB2JIQNK
-Q6519PDL2 BGB6OARQE
-S7S9P3RNK C887VSGYE
-AISZMI5ZK -BKD9RX2IR
-AH0LBEVCN -BLJJJ1V8N
-QJ7TNEWJ3 C5EJOEA1D
JN4XSD7VT 3ZYSJ1GIZ
OYM44UCAE ZSHDEQVY
-QJ7T14KAW C5EJMIFA4
-AIT5B3LUY -BKD3YNOHC
-RXEWQC7RA BNB5DOG28
-QJ7QGH1UR C5EJEO0FP
JN4XXK1FS 3ZYSHGRJ9
27 30 0
-GBDTYN747 -C5P3I391K
-WNH4N4YY9 -DMZSHQZ31
-WNH4NAU5Q -DMZSHGBET
AQ44OR3IY 7GYZYWBIS
WXF72ENA9 4OHCEAOR0
WXF6WIP11 4OHCFLQ8K
-19GRV9NC0U DIZURG2AV
-19GRV98EBW DIZURI5JO
-BMOC872KO 9PA59OWV5
-LABE8N3X2 AWCW3FG2M
12AIF4796F 391TSQG0C
-19ICQRCJYQ DJ4ZY0NVG
-19I4P1UX8C DIB7VL47U
-J32GP26CM -9NP2YXK3H
-19I4O74X7U DIB4PQQ43
-227MZF33N 9T6OW51QE
-19ICRPNCAI DJ53F4LZR
-BMJ0SUSE7 9P9KD7AX7
AVI72B1FG 7HVAQEMSV
AVI72W0W5 7HVAQJ3RU
-LAAKCIA9B AWDUD7U2L
-19FQU4Q0AY DI06H5Z1Z
-19ICRPTUWV DJ53FM27X
-19G5MP4J7Q DI3S1IZ2Z
-WU3C4FGA4 -DNJQ8HNF9
17L7FBE1N2 -11H3EB6S9
-WR9ZCVGK1 -DNAVDC2R4
-WU45T6EP1 -DNHDJ8GCU
ARNVTUBNK 7IG9K96FJ
ARNVRYGG1 7IG9J9O33
-WSJS1EF0I -DNF8FX6B7
12AO698JBF 39526WXJU
ARNUJT9QG 7IG8C4DCU
-LAAIB352H AWDTRSW32
-WSJS742S9 -DNF80NGI9
-19GBR5EL69 DI5D4HOMP
-19GBR69TIQ DI5D4PY7O
-WNI9BATAU -DMWLWV4ZA
-19ICQRHGEE DJ4ZY1HCA
13TDLCH2MO -3HHAQ0GJ1
13TDH5XDMA -3HHN9WDL4
-WU45TMGBD -DNHDITPWS
-LAAH5P0N4 AWDULAVM8
191FQSZ9LZ -N7KA98JT
AQ44OTRA0 7GYZYTCIY
-LABEPJ4SI AWCW409U7
-WO74M6PQZ -DMYVHWEQO
-WO74KGO5J -DMYVHQUKW
-WU45RFVX0 -DNHDN3KJX
-LABF379SB AWCW4H2RY
-WU45MANPX -DNHE1FDPY
-19H3OK57P9 DIDXTWFTX
17ODUMUBH1 -QSJ1SJH4
-WPHUTFMCF -DN66IXNM3
-LABGB1W65 AWCWANOE4
-19H8QWAZD9 DIWO947MH
X0JHZKEC7 4PN47YG29
-WJPES4DPM -DMOL66PAI
-19ICQRGATC DJ4ZY018L
-19ICRPT985 DJ53FMD3S
-LAAM7JAPK AWDUL2CXI
-LAAFW0SIR AWDUT47UP
-JHIPI8WMC BIGM0ZDHY
-WPXBKG1SU -DN6YUBRGV
-WPXBN1KZ2 -DN6YUJBE1
-WNH555QPN -DMZR3HRFP
20 30 0
-UEP0NNY1Y BX29MGCS2
-18UT6ZTXSA DETJ4OE2K
IP852HD9C 6P9Y33YRW
-TPHOEZHJJ BUBL3Z3SM
-UEP1A1FFN BX29OVRU6
-18VW3U17T0 DIRQRODPF
-1408FEJJBN CVTUM347Q
A1JDDZ8XP -985ZUCAL5
IJYL9SX0B 6PZFZZN43
-18VW3O5BIP DIRQRGOCW
EDE2MPJO2 78N31GMPC
13RBFCBW0T -3I9O2WW0W
-UEP0VFJ22 BX29LZXY4
IJYLCHXDG 6PZFZM4UE
-RG6PFTXDJ -D6DIX6BWX
IJYLDTADD 6PZFZ0PA1
-DGPETYSQA -BV11REERP
-TPHOCEO33 BUBL3MBB0
13N1WONZDG -3JUTMLRND
18 30 0
-FS21DF4TT -99V22CG47
-F0GCIULCS -96J6OF3E3
-18QOM09XZI DIKS8C8SE
NBXANXH8N 6H67H0VQU
FAPKFXUX4 -4BA5EUD6F
C12IOXC4Y 7H1BBWRIH
-SQT9ZTC77 BP7HXQH81
-TB06KO3VR BSQQ11HYT
-11GXTJARLA CMBH6ECZ3
-T6ZTLLNPB -DCE5MKGFZ
-11KOQ0F1V0 D02AS6XNH
-14UG8JA2ZN CYXUJIOE9
MB2OUUM3U 4GE5OB1VR
-14UG8JEDJ4 CYXUISY7Q
-OTOVQ4YKP B9QL3HM46
-7Z8HPU52Z -8APW4R8R5
FAPKLKMDI -4BA5BCULL
-TAB2HB14S BRAQLPA5L
-D0UK4M7I1 -BUOHCU6CV
OSWD6U108 19EA52YMJ
-FS21A8KHO -99V1XH3FK
-TB058PNU9 BSQN3U4DJ
LQLYPBITU 6QA1RA1KW
14EUCM8LQM -3NRRWLMTD
-W803SO4CJ C44QD9CZW
-TLIBX189D CELZYGKHR
-T75EAMPUJ -DBYZE0RIM
H53ANVCDP -3UM8MX8PG
NBX847ZHU 6H67VR0BR
KFJ9EZWGK 3QBFLFNRX
30 30 0
-YR2CMSLBF CDWS9IF37
-Z0UM8TH6X CF0EAXZEF
-Z0ULUE31Q CF0E9HRO8
-40Y3X3QXC 8P45KNQEK
-Z0ULW61B7 CF0E9O44Y
-B1LM1D3C -77YERGAGH
-YR2CGI12J CDWS70228
-3HWTNB3PX 8MDK6UVK5
-Z0UM60UHU CF0E6J373
WOXDZEDP7 4S60OBRSP
WOXDYTSJ5 4S60OG7TL
-JSUYT143Y -9QM9WAJ3T
-2VJOG6RTI 9WTESDQSI
-21PED5GVZ 9T4QL2EOF
1R6ZZYHHO -6WJG8GUB7
-Z0WIAY0TQ CEYYHYLVO
-Z0UQH8FIR CF0AYW4CR
-LEVFIM1ME AWWXBUOU7
ATP022UPT 7GY8ZNWD2
-YR56C7RRO CDYJQ1I7V
-YR28WY320 CDWPXTK7A
-3HXH6FB2C 8MDOL94TN
-YR298QF5C CDWQ32A9D
-Z0ULTQBZK CF0E9B93X
-YR2937GEU CDWPZ7YNP
-Z0UQDSZ2Z CF0AX3L6B
F5O5H91XB 6CRQEXEFP
-29Z0SC98E 8FYO1URPE
-Z0WIF24GS CEYYIEQ16
-WGO1BOIL7 -DME3Y1Z1I
DXMQ4UPO -AE31KFXQ5
-L4967UP5Q AVOPPG38T
-J85JFCEK8 BHLY3EBV8
-YR2CQF9ID CDWS82LJJ
-L39YNGM1A AUIKLJLN9
-Z0WI37RN4 CEYYH38D7
-YR5DCW79K CDYO6Z6HA
-Z0ULZLQRZ CF0E99516
WNREQJJVI 4QLYV00NQ
-Z0UM4X5N1 CF0E7SU37
-Z0WI9CKNK CEYYFM1AZ
-Z0WI9EFTB CEYYF2F1U
-20C6LZXJM 9THHXMGI4
-2VI2NGY9Y 9WT6NCGJ3
21 30 0
-ITOXQDTAD BGOF5FY1J
-ITOWVSNZ2 BGOF2OBF5
-JIXDE65P1 BIKXKJIX6
C6IBTHIB6 -8Y20APU05
-6UJZKXTOW -B82CMR9C7
XOJQEDN0B 4KB2JPHIA
XOJS74155 4KB5HJSTU
-13JFDX5U1B CU2WA04PY
W9ACG76DV 4VIHE9WOU
12A7J89COW 398TW5SQA
-TXXXEEV9S BV8MPDRSK
Z9EF3MKEK 3ZIYZFFHL
W9ABULX8Y 4VIHJEOS8
LB9DXU21Q -3HUJHKHIS
MC94W2UVE 2YRF01DGV
W9ACIIWVW 4VIHDCE7J
-JIWCJKNCL BIJICPVCM
13O2HNTRHX -3JHIA499I
13Q7DL3109 -3IOQM3LS7
-18VMYB2NS6 DEXBRJFCE
D0YMPNI2D 7DRGCYAII
SERS6XVW4 EFWYEYBE
YVREO1S9T 42OZ0US1H
D0YMJPMHD 7DRGDJ69X
LB9DQVUEK -3HUJJWHJT
-U0ZA31RKE BVKLVR1PM
13O2LT1TS6 -3JH5YKFCX
-BU78XAVKX 9Q8RC5ZSR
25 30 0
AA9OIH2V2 -971AS3B2A
-K8RO60KIM -9SFALX41W
12AGY4PI65 38R5IYK8U
12AGY2QHB6 38R5J6Y3W
17KS6P8W7K -12DAAUHIV
14GHT0ENMU -38B69062K
-BOGTRNUAC 9PIHUYMBR
-K8RO3YO39 -9SFANMJZM
-JHY1NSYJZ BIG95CBJS
-KAA3G3O5W -9SLEVURJE
A3WAWOB7B -5YL25ANMY
-CMAHV09KR AVUZR7R37
A3WB94MC7 -5YL1U88KZ
-K53PK64X0 -9S0FH8QU1
-K3M2IO4MA -9RUE5UE28
BJJEU1T3M -5P6NS5S99
-KBRCIFBEL -9SREFY0AS
-KBRCMITJY -9SREGEL8I
-UMXAR41VR BXYCHM39X
-G9ZYS8N5O -C5JKAO071
14M0RCWEOJ -35ZEXSQEO
-JHY1L790T BIG8YV720
-JVZ7428CI -9QZDG0XA0
-KJEKHHHF4 -9TLX6451A
-K3MGKQQ4P -9RTWS5LVI
13QL7DXK1U -3IJJJ66YI
-BJFMUJMXR 9OVASDL6J
-19GWBX5OTR DI6WS0A3X
-J25CKK6HU -9NKTTMVKS
-19F7QYEJF1 DHVWSH5BT
-K8S0VG8BM -9SEUIC77Z
-K8S1BGA13 -9SEUJYUPF
-K8S0W5JJV -9SEUI8QW4
-IY3SZ1CLC -9N4Q2N3Z0
-IY3SRV09L -9N4Q1TM02
O94OZH61Z 3RY5RMMX5
-BOGOMS8PN 9PIDMIP92
-BOGOIF6DT 9PIDLYMBC
BLEK4M8JS -5OUBPXNM8
-IY3SYFW9E -9N4Q2ZTVC
-IY3SRTLV0 -9N4Q28MC0
-W5JXBISMC -DLFQSDTDK
-K3MGHB7XP -9RTWVUA6Z
14FAMQKRPD -38T31JMG2
-BJFN0UDOH 9OVAX3X3I
-KBROM2YIM -9SQZDO5JD
-KBROH5132 -9SQZD43TP
-JHY1JMQDB BIG8VP7GJ
-CMAI6TFB4 AVUZSCIAE
-BOGOIARSG 9PIDIG8XP
O3UO5CF16 3TY6E5T29
BCVGNTC34 -5QF4BD8WO
A32D2SPBP -5YQE79CH2
A32D72VEA -5YQE6HVLQ
A3WAZCL4U -5YL235X4N
-BOGTJSVWG 9PIHQCWRB
-KJEJXP7L5 -9TLXI7FCT
-KJEK3TH37 -9TLXIW6YH
13WCLDQDDQ -3GCQPVHQO
O94OZ9T52 3RY5RPH83
13VGLNG784 -3GOPK9WTO
4MN2SKPLF -9WFD00Z2Q
-GOYX7B853 -C6V7X3WLN
-K53PFW9B8 -9S0FKXPNP
-31QBGRCUF 9X5WP3EQ6
G7NTR831W -4RF6HGICY
-HTHUVDYSQ -9IGRKVYYE
-UMLCX4P0A BXX1TMHLV
-KAA3AIOKF -9SLF27W8O
-GCLOCO2SW -C5NKZRIXM
-JHY1E59V8 BIG8RRG05
BLEQ39EDC -5OU5FZP9L
A3WB9D7CP -5YL1U6UPD
-KJEK9768A -9TLXEOW8M
-KAAG20FS4 -9SKZFFN66
-KAAFTHDVS -9SKZEH166
-CMAI31TGD AVUZRZJJP
BGQ5APJI0 -5PPGFGG8J
BLEQ978TL -5OU5984NW
O38NQ0RAT 3U6HXUTGA
-19GWWPQAVP DIZ31YUSH
-GA4Q9L2DZ -C5EOCAHP2
-BIPHHW0OG 9ORUUR84P
-BJFN0MJYE 9OVAWZD2Q
-K53PJSXNU -9S0FH9YIF
-UMXAPR5B2 BXYCGBJ21
-GOYX74UVZ -C6V7WXQSG
-KAAFJRW75 -9SKZNMVL2
4MN2S4CEZ -9WFD04JQI
13RX5ZJVPP -3I15RJ5O0
-WQFXC6OX6 -DN63QQKG4
-UMXAQVSZH BXYCGFXSK
14 30 0
-N8Y20QVDX B3D8ZR0DR
I8O6HZOZG 7BY84F574
13 30 0
-6U3SVWC6Y AB41S0DND
-6SH7ECGST AAD1EDMR5
TGP5TT512 4Z6DKMYHP
-6PPAZA1NG A9576VEDV
-6PRB5FDNX A95EKCMFU
-6U5ORBK13 AB4862D3R
TLNTNW6NQ 5DBEHEOIU
-6U5N2YWMU AB480E9G6
-6PP6PV8EJ A956SEB4M
-6PN3R7AAW A94AWVMDM
12 30 0
64WMPJLU2 8U71BOV72
17X57FW3XU -20IFFB8MJ
17X4D57238 -20J0NELKJ
-9G5OM9SSK 9F4GF5J6H
17X4LPX9M1 -20ID4VDOK
3D2NS74JI 7JJYCLMCA
67I5D2LV7 8VP19WT0X
64XS1Z1YE 8U7JBHBPW
3D6R8GSZ6 7JLBOA1N5
3D54WSH3J 7JLLAP8BZ
64WOL3K47 8U7PGDPZP
17X5H4ZNVE -20HSCDZUU
67I9M0UQM 8VP4VUBXG
67HCYZ8J6 8VP8R1I6N
67IB686U3 8VP4PHQVH
17X59F6JNQ -20IE26KYS
67HEJ92B9 8VP8WUU6E
17WR15ROB0 -21U2WFE0B
67PZ9FCR4 8VTOSRCEJ
17WLQVQE3D -229OIBLI9
67RCG0F9H 8VUCXYAY9
17WR5WNGH2 -21TZNHVQN
12 18 0
3EK1BJ4UL 7K34TPQEN
17X5BWVEDT -20HUS3C0O
3EIRTIUDL 7K3CBGU6B
134YXLY28W 38VEGZQ2H
134YFOLND9 38VJYADUM
-9G42SLRA5 9F3FU01T1
17WOP44DOX -22064FN76
-BB1MPS57B ARLPJMYD3
-9G3J424ZI 9F3D8IMXX
3EIVB3UPF 7K3DXUM71
-BB4NQ9F2X ARNXACAGJ
3D6N22MKL 7JLCD20JB
-BB2WVF42Q ARMP1CHKL
-BB3Y8ZXLF ARMSOCVUS
17WMU2JIN2 -228XVBX22
12XL6EB14T 2NI4ITBGK
17WMYJYLEU -228UTL3S6
-9G5OV8WMP 9F4H5S9JC
-9G1SX9S7F 9F2CN8TTD
3D6OXFMF3 7JLCVWK81
3D5AE9SJY 7JLL81LPS
15 30 0
ZFMM1EPML -52MOZ1K5B
-EBS1K5MK6 B1H2LV9DI
-EBS5IOPH7 B1H2ZA22V
GAIZDF8K9 -8DF767T8M
QG6DPDT29 5Y958VU3S
JUP6M5G1V -7UFS8LSVW
OFMGGOZWN 6DEJ2M8LC
1133TIANIQ -4E4HESCJJ
G82V02MV5 -8H333I0Y7
QG6EOECNX 5Y952PVKJ
IY22GX896 -44J7HM2DZ
ZFRR7164A -529G4EMBX
JUP9W7A31 -7UFTQV9EQ
12D4XUREJP 2U7F2C07A
ZJ9CH8Z6J -4T8VBUKH3
ZFNMLWT5V -52K0L3P00
33 30 0
F4X6VR7EH 6D1Y46ZK7
-Z07G8GNIL CEXW5N3CL
F4X6EGS4J 6D1Y0AY3I
F4K4G2AM4 6D096WNKU
5GZS9VL5I 8G9O3B8S0
5GZSI3Y29 8G9O2NO35
33 18 0
PGJNT951H 65ODVNEBA
32 30 0
-36QYY189 -AHYO589M5
20 320 0
BKH1U3RRQ -5P0K292ZE
-N9LP78NHC -CSQ5XXJE3
OI0Y5ESJG 3GFI6SGUK
-KFN0FTLIB -9T73AHA49
-N9LSL1RNL -CSQ26DI6J
-NVIYUNV1R -CUQQFVOGT
-N9LQZRT7B -CSQ4A26R9
BKH0SIVXS -5P0JYUHCA
25 120 0
-NQ0QQJVI7 -CUYTYPFA5
-NPZOZVISS -CUY7I4E4E
P0JFMM0YD BODMPQJ
-NQ128YM3C -CUYUY4JBI
-NPZNH9GK6 -CUY7D6V42
SOEGX24ZS -6C4A4V925
-NQ0YPMTIR -CUYUOC6ZL
SOEBLFTPX -6C4D8KUR9
SOEDLPEJA -6C4CUMF0L
-NQ12VD7TE -CUYV25MYS
-NEALBANG9 -CTWD2WEX0
-3GXQ6I7T3 8M8HLYLN7
SOEO8DVR1 -6C461N5JF
SOEQ5XNSC -6C45O7LAT
-NQ0W7S1PL -CUYUEIF9T
-NEAN095DF -CTWD985G2
-JK2PNKAXO BINNE6J5H
-NEB24ESKC -CTWD6SFBP
SAJF5S43E -6ES1YX51A
SAJMWX5R8 -6ES4RNB9K
SAJOIKTFQ -6ES4GNGVD
1930WSXXF2 -NCIVRM1G
1930WTW2UC -NCIRB5OR
-NEAJWU3XC -CTWCZ4UT2
-3G7G12RAX 8M3NIZI0E
-NPZD986KT -CUY6FYTYD
-14KEDKC2YB D3IECURD4
SAJMPWYZU -6ES4R3BVA
SAJOIZZUV -6ES4EOHVD
OZ6XS9SSM 14JVIEWT
SOEGKHDZI -6C4AENNNC
SOEIJVQM8 -6C4A0V8TA
-NQ0RC5VZM -CUYU0L00K
-NEAT670Q5 -CTWDTBEV1
-NEAXXIPN3 -CTWE8TIAJ
-NEAV16IG6 -CTWDYPP31
-NQ0BAG9EB -CUYHOSW9U
-11CSZOVPN9 CZMCW6BAV
-NPZGIC28E -CUY6Q9TQP
-NEAQ5PU6I -CTWC3SVBP
-2MHYDQX4Z 9UI292GFL
OZ6ZH20K8 14O3T1YZ
OY4TDH3A9 -56GIGJY3
SAJH81VH3 -6ES1KOIFA
SOE0LWE7K -6C4JIWMDX
SOE5XHHZV -6C4GI36N3
WPZWZEGJ5 4Q4AJWTQE
WYAVFDEXU 4OAEIVP6W
SAJKQ5R37 -6ES2YCZHL
SAJITX4B6 -6ES3B5P31
SAJIT0VEE -6ES3DDNZI
SOEORGINB -6C46E43X5
SAJRYZLI6 -6ES5PPS01
25 320 0
OZ7OSUP18 169LFVER
-39HVHSJJW 8L5QHBOMN
-NEA54J94Q -CTWJMCXW5
17OH269HBY -Q8CISD21
-NEA31E2SW -CTWJFJZVQ
-2OS5H000Y 8I4ZDHK3L
-2NBENNRTO 9VFQXKELQ
-NEBQ8SLP7 -CTW8W33PH
-28G50HCWT 9TUP2LSSA
191IY4DKC5 -MRKNNVQ1
-2OPMGAF5G 8I4O689YE
-3GYDNESPI 8M8LY1X0P
-J7KM9WBRW BHIKSSQ36
1901PB4NK4 -SC1OWE5E
-NN575AUQS -CTZ4IUX5Z
-28G3K63JY 9TUOXTDCQ
-JKYY65NC -AJHC3FHHJ
-2HACKJ4VW 8H1F68JP0
-28G5SYPM1 9TUP6GALL
-2OPDNHPA8 8I4MVJEY1
-2OPDVHOIJ 8I4MWZUDD
-2ORXJVTXO 8I4Y7Q2Z2
-2AX5FO034 9TFRLY33B
-WW0TRQU77 -DNNT4CRRT
19G6YDOH -AH5QPP6LL
-2NB6342VQ 9VFPUGLLP
-19GDV194KQ DI5X3BQV9
-NEBHXR6EH -CTW85BRT4
27 120 0
-YW7JEHR1N CR40Z2IR6
WWDCRLXEP 4OR1BYH9S
WY50SHES4 4T1YM3X4R
-YRRVWHLI8 CC81O9QO7
-YWA35BMJD CR5KZ5CLN
SA0AO0BP8 -6F2XWJJUV
SA0988E09 -6F2Y6EOC4
SP8Q398EA -6BYDH06IS
-2OQ9VQX89 9VS823JEJ
WXZA913G3 4T1BKZTQV
WOBZZ815E 4IHB30TR3
WTK40UVHD 4U0YCAL84
SODY0F61Y -6HPYXWHMV
S9P3LBYO4 -6EXW609MW
S9P4T3I1S -6EXVXO124
-MYOGQKUW0 -CSHE7RQJD
S9OYHKU1L -6EXSU0K3P
WTIYG4RQQ 4U1PFKL5Y
WTK49R071 4U0YAEI3R
S9ZXIHEKJ -6F2T5O4K9
S9ZZ2BOE0 -6F2SV147E
WLKM907JS 4C13X6EIB
S9OYF3XOG -6EXSUCNCO
SA08M12IW -6F2Y04R5X
WPS8ZZ5GH 4JSCHO0MQ
WPS8SATOA 4JSCJ9YGZ
SODXNTDW8 -6HPZ2NTCG
SA0AUNQUF -6F2Y0SVPW
SA09JD8FI -6F2Y9T90B
SBI5O4HQK -6ELCTDJ6B
SOR1XUQIO -6C8Y0V3YH
SOR34RI46 -6C8XSKTHH
WRMITZHHN 4AVTTHY92
WRMI99D3D 4AVTY1S43
2LF6U7WX -AH0J6MCYM
-YYWQ0SUGC CCY1F1NC0
SA08UNP6W -6F2XYHUW5
SA0A3SQ1H -6F2XPW92Q
-YW7NK2MBA CR43FKRZO
WTK45O8GU 4U0YB9HU4
WY4J8KCM6 4T1WDYTXQ
-KX3ORIYZ -AJMU1Y293
WS1CLFHHA 4POB6LOM6
WR4LRFGCJ 4PVIS0GWH
SP7RNJY45 -6BYYD9NAT
SP7QM9MJH -6BYYKH2QC
WTK9DNHFH 4AGIDDSSY
WTK9JA6RA 4AGIC56C5
SOR3EB19B -6C8XQHOXM
SOR1PJDTW -6C8Y284FD
WKIEXG9ZB 4C9BFAKVN
SOQM6HE3W -6C97VGUCR
SOQKKTNT7 -6C986LND5
WXNPO9AJQ 4OFJM187Y
WXNPSIIKB 4OFJL37ND
-YRPV3OFEA CC70WZS8N
SOR3YJAGI -6C8XEMDVT
SOR29FF3U -6C8XQF6C8
WMAJ74OIE 4C1ICU5B7
SP7RH08MG -6BYYJD3R5
SP7Q5G6TJ -6BYYSJZML
OYUG4GJS7 55XX04Z
SA0B03TRC -6F2XZPAZ3
S9OY1OCKZ -6EXSQOGGU
S9OWWF9HQ -6EXSYJGMZ
SOQLJ690C -6C986J3NC
SOQKB1B09 -6C98F1WUX
SP8OW5RZ8 -6BYDPBK9I
SP8OT728F -6BYDPWOEA
WT913ECV3 4ACEYZUFX
WT90UZ7CQ 4ACF0ULYP
WLJXKMKSW 4C1PQN6QF
-PD87SRHH -AIQWUKTWG
OWC6BUVQB -5KSLO777
WR4LPEPBK 4PVISGHHY
WR4LE9BKW 4PVIUWUPF
SA0B1ME39 -6F2XZ5DDE
SDG9H2T4X -6E83A1NQ3
WMNYPTACG 4BSE5DSMO
WWDP9JHC2 4OR2MU4B8
WRY5W8ZZS 4PQBC6G7V
-YYWM19VX8 CCY2VWCZO
S9ZXI3QNG -6F2T5Y8TF
S9ZZ3DHJY -6F2SV1FED
WTIY27N5H 4U1PIJ5D2
WY4IZIVIA 4T1WFX10A
SP8OYRZLU -6BYDOP7OH
OWC6CJ8F2 -5KSJSMP5
-YRPUN1CJ3 CC70WKJ6K
OYUISVEKW 5C29OF5
WS6UMLSHC 4AKTBSN7A
SP8QHBJ76 -6BYD7UGK0
SP8PGAAF3 -6BYDF05G0
WXYOWJ1DI 4T19G2IDE
WM9V8BWV8 4C1ZT984S
WTK3XPDY0 4U0YDIPTB
SOR1ROFO6 -6C8Y21SWY
SOR3AYWIG -6C8XRDG56
S9P7ONAD5 -6EXXI2LWR
S9P72HDE6 -6EXXMANTV
-2ODNIVAHS 9TYPR6SP1
S9OXJO8BI -6EXSKI6E8
S9OWLM6JG -6EXSQZTHU
SOR2HU5ZY -6C8XOSID7
SOR3Q5OSA -6C8XG8F22
-2B2EGUC9Y 9SITCP9PW
WS1TAZYSS 4PO0WIMQH
WOC0ABQFQ 4IHAZRCQO
WPSN3JZW8 4JS3O5G9J
WMNX13OL5 4BSF6TP12
S9OY2W9PK -6EXSQGLL6
WY4IM2V3L 4T1WDVBKU
WY4IPEIMO 4T1WI2APA
WY4IC0GX6 4T1WFFX7V
SP8KB3LG8 -6BYH0UYKQ
SP8J0I9RF -6BYH9V5GY
WMNXQSKZU 4BSERIEW0
SP8PY746J -6BYD3MT2B
SP8R1KJX6 -6BYCW0UC5
WLKT9DC2I 4C0XPMORX
ZY5TB11 -AHEUFX9FA
SA0AATUF8 -6F2XOPV12
SA08O5FV9 -6F2XZWBQ4
WS85TXT8K 4AL4H7TT1
WR4UZUPHD 4ATHLKU2R
WY61OVH5H 4T233IEEQ
S9OXTBG63 -6EXSIN2I9
SOR3PNGHP -6C8XGETD3
SOR2HXWLO -6C8XOUNYA
S9P6ZYQ85 -6EXXORX9L
S9P7X69N6 -6EXXIG3JL
S9OXX8K8S -6EXSI9S74
-MZT52DJWI -CRTLL2JY1
-YWA77OBB4 CR5NDCZM4
SA0AG8NQR -6F2XWEQ1N
SA09ASZ4O -6F2Y4AXAT
S9OX4OABM -6EXT3BSVR
S9ZYWZLI2 -6F2SWIL8H
S9ZXPBM9M -6F2T4U3CU
SOQKNUMG7 -6C9866HD8
SOQM2MULQ -6C97WDGTU
SOETHVHEN -6HPDIIO6B
SP84J2KAC -6BYQ42FDV
SP85MFME7 -6BYPWGJOM
S9ZXLYDLO -6F2T5H0EZ
S9ZZ0CAK3 -6F2SVVEV3
WKIF5CFWF 4C9B3W6GH
SA09CXR9Z -6F2YB1AD1
WS6ULHRLR 4AKTCHCXP
SP7Q55I68 -6BYYT2V41
SP7RF1MQP -6BYYK7K5Y
SA09K7AX2 -6F2Y2IGV2
SA0A6U9Q3 -6F2XY7747
-YRR1IZ85I CC7MNQ46N
-2NAR7BUSN 9TTW8RMBB
OWB7Q2WAO -5MZGHSOC
S9P8878LD -6EXXGCLH0
WXYOPX8ZL 4T19HHCKX
SP7QDSTDF -6BYYLUXJM
S53A21O3C -6L9I7K688
SOR1R3R4M -6C8Y1X94R
SOR3CQLY8 -6C8XQSLQE
OYTHYNKK8 2ZX5MDW
-MZT1QEPHL -CRTNIBNH8
S9P83YC21 -6EXXF60W1
ZY4DIT5 -AHEUG1QF6
WR4LIO5R1 4PVIWXF9N
WR4LB3KQF 4PVIYLFO0
WX90B77VU 4OK0PXLH4
SP8OROL3Z -6BYDQ77FK
WTIYIACAM 4U1PF4LRZ
WMNYS2SVE 4BSE4VZZV
SP8KTP38B -6BYGPTLN2
SP8JHUBVU -6BYGZ2KOQ
S9ZYZU2OI -6F2SVYW4T
S9ZXMGM96 -6F2T5DJM4
WWDP90HVB 4OR2N1K2Y
SOR3998FU -6C8XRGTA6
SOR1UL69R -6C8Y1919P
WMAJ3V6GW 4C1IE93VS
SOR2EIENB -6C8XPL7U6
SOR3SPAJ5 -6C8XFWB88
OWC4T7RX0 -5KW204GZ
S9OXTHYKV -6EXSIKBON
WS1SQU9UD 4PO18EHBC
S9OYIDUME -6EXSTUJR4
SA0959RZ6 -6F2Y6YZ8W
WXNBXKFIU 4OFG12T9L
WXNC2R3UI 4OFFZXD8T
WY612X1QQ 4T231U8HP
WKIFEH089 4C9B1WNJ6
WKIF8LN5Y 4C9B36NXQ
SSURUXAVL -6B99I0LSR
S4OOR9OW6 -6KYHU7QO9
WR5OF8ST6 4ATKORQEJ
SP899TL91 -6BYN7BJZD
SP8AIB226 -6BYMYQ123
WRLOMSXUS 4AVP188X6
WY53UG5IK 4T1Z0LAQL
OWC4V3DWD -5KVXVCAJ
S9P3M0TTV -6EXW5J26L
S9P4RD6I0 -6EXVXNFQ4
WTK2T5RU2 4U0YR1T3N
WY4K1CT13 4T1W7TOWI
SOQJRC5JP -6C98LD0HZ
WTK33G6HQ 4U0YOIH5D
WW9KADNVW 4OQO1SWS8
-JCTC4GK4 -AJOH6UYJM
-2APIVZ21P 9U3JNMWZZ
WS1T135S3 4PO0YKRXB
WXZBF3LYD 4T1BBZ15X
-HGWLWIHT -AJ91ISN5T
-JCSS1UFD -AJOH4MPNN
-JCOEWU4U -AJOGN6HZJ
WS1SGVC4A 4PO1AJGZX
WW9KF824F 4OQO0Q0HJ
S9PJY4Z1J -6EY2YM9VF
-2LQNO8I7I 8HOXJ7CQN
-JCY9H0PY -AJOHMFBCP
S9ZZBK6VA -6F2ST9YVM
-LWEGUX3 -AHD9OR88W
WTK2XFPBG 4U0YQ4S7D
WY4JLV954 4T1W5RU3G
-JCT22319 -AJOH5ONR7
-JCY64NH6 -AJOHM3DVC
1NA4U8I47 -6X5M5GHOJ
WY524SYU7 4T1YBRLQD
S9ZZAYC7M -6F2STUMQJ
-L2SDH67H -AJNBM2HOZ
SNFI7OS5I -6CB7CV14Q
WTK2XZV74 4U0YQ06L6
WTIWVXM1Q 4U1PXUIN8
WY4JK14OR 4T1WBJ7C6
WS1CAL9I9 4POB8ZKYZ
-YW7QEE7VK CR45C2D8P
-YYRLG3HGU CD0F6Y62Y
OWB4XSI53 -5N5TFT3O
WOC1D8E6M 4IH9Y3X7O
-YW7QKF4H8 CR45CKXSN
WW9K5MQAE 4OQO60NM0
-YYWP6X4Z3 CCY1DTHCX
SP8PX7VSX -6BYDI66YY
SP8P5B31W -6BYDNKEHK
SP897S5JM -6BYN7JVGN
SP8AL4UDF -6BYMY0HCH
S9P7ZGFFE -6EXXG0IA2
S9P6ROHC6 -6EXXOCTPC
-YW7Q8OF96 CR45A6NZW
SOQL7L441 -6C98B9U0I
SOQK9ZK3E -6C98HRDZF
WTIXSKKZT 4U1PQWO27
SOEGVCNVZ -6HPM4KF2G
SP89588EK -6BYN8FN6W
WUGQZAROK 4H65IHBAT
WY61LK24D 4T22XVAZZ
FM2DOGC4T 73ADLQ7RL
WR2GU7OUE 4PXAMRH3Q
WR2H04NYA 4PXALGLY1
SOQKY6BR9 -6C98GYML3
SOQJZV9PY -6C98NL3T9
S9P89TR3X -6EXXG1OCR
SA097215X -6F2Y547XI
SA0AKB6M5 -6F2XVQE4L
SP8PTL3T2 -6BYD5O170
-MZSRLZKM5 -CRTTD0SIH
-MZSSBYX40 -CRTTFEZBQ
WLJX8GRB1 4C1Q1QDU3
-O56RH6PDB -CVMABAT2T
SP8EVNV08 -6BYJXTPU8
SP8FFJ3KF -6BYJTZH8O
91AQSAG3 -AEUKSXHAI
WT923ON48 4ACFAS1DD
WT91RVWIG 4ACFDDKVJ
WXYP8PDCV 4T19DEMCC
-YWA3BY0PR CR5KZN2IJ
WTK448D79 4U0YBKIXY
SP8Q7KC7I -6BYDG1KZR
SNFNQBUNN -6CB4CTDLX
-MZT5QUJ7K -CRTL74R9I
SP8PQKVIL -6BYD682IH
SP8R3SHJ5 -6BYCWPNE5
WW9K3GOXT 4OQO6HSG9
WOC1LQTXC 4IH9X3A6H
WTIX5WVG5 4U1Q49IUE
SBIFGCYYA -6ELFMIABR
OWB7PXF5Z -5MZH4UH9
-YRR5MCAT6 CC7OEI49G
SP8PSXWJE -6BYD31AHK
-YRR2ENMAW CC7MR15NN
S536M1B18 -6L9FVP55L
WY6222SKQ 4T22ZRKS3
SP8ELDNE8 -6BYJZT9RE
SP8FPT8G7 -6BYJRZXUQ
-O56V3IC7F -CVMK77UFD
-YRQ2Q24JR CC74SAWIE
SNG7BWEFM -6CAU1PDAD
SP8Q6C8KA -6BYDGE8V7
S9OWL89BP -6EXSTYKKX
S9OXSQFFE -6EXSLO45A
WLBJEY6LC 4C9GZURUS
WKBSZD312 4CH8T7VKF
WX679RIRQ 4OJFLLXBX
WX674HCFZ 4OJFMS4A5
SOQKDVBPM -6C98EI8VA
SOQLGC3DR -6C9872UXZ
WRYFH5QLV 4PQ58AMDE
26 120 0
SCFIRQZ90 -6EEZE05OD
SMJ6K4066 -6CH6WFR09
WRHZL2GH8 4PSKRAMJZ
S91Z3ANIL -6F99YNH79
-27EFJY7XF 9TQO1EL34
SQ3THLY41 -6BSRESJU7
WMWRO1D -AFKPZF70H
-M8FWBN53 -AJRY0EVZG
SFD9I3GBU M87IPUGH
WN6Z5I5S1 4BURPLBDC
SCGJWT35L -6EF6TZXZ8
SMHR2UD0T -6CHVMG1J9
12UZCL3S -AFJW4Y0VC
SCGJEQYKQ -6EF6XP723
-H8Y0YJEE -AHMPM4XEP
12E4CPXCOP 382AGH573
-H8T0GDK8 -AHMP1RGCK
-H8OINXSG -AHMONNPKS
WRHZNCDP9 4PSKNUT0Y
AU9S27FZH 7HKMNOZNL
WRIC5TYQY 4PSBEF11N
WO9G7IM -AFKPU3BLL
-19J01LGF1Y DJ25HL6LN
S8T0HM9LN -6F49YPT40
SCFIIK101 -6EEZFET1G
WRICARKHX 4PSBDB6V6
S8SHXZ6P7 -6F3Z2BG7N
SMJ5J60U2 -6CH7CWXJO
-H8SM87TU -AHMP4EAKO
S8SHT2FAM -6F3Z393VF
SMHRVJ6UC -6CHVBMO72
SMIHW828S -6CHIK62W9
SMIGXS2P6 -6CHIQT53R
-H8W6S5CO -AHMPEO9IY
WRHYV8U96 4PSKTWZ46
WRHZM54N6 4PSKNZP6U
SMJ4S7HZ3 -6CH7OJ1A6
SMIWSUYQD -6CHBNCP3P
SMIU46MYD -6CHC5ZOX4
SQ4ASVB34 -6BSG7Q6BI
1A4E73BU -AFIX9M3NM
WWSV8F66D 4OME2XDHN
WWSVPBK36 4OMDZ6GKJ
-2NLGXJO6B 9TVPEFHL7
WP4N7IFGK 4IB7MN17A
WRIBSOW2R 4PSBOSD1U
SMHQX6DAC -6CHVNJBWD
WWSHTFCOQ 4OMC10CI4
WRHYTSBSJ 4PSKX44NX
WRHZCGC80 4PSKT0418
WN70EN0X3 4BUR00C5M
-26WC9B4O4 9S2N72AXH
SCG50G4SA -6EF3Z3DOA
-3M2RA4ZQ2 8MY6XXYUX
1AC8G4HE -AFIW84M5A
SFD7CGG2C M8149SKB
AU9Q5NENX 7HGZ7MP75
12VH0VVK -AFJW2XRY5
-H8XD8I9X -AHMPJGEE6
SCGK68TA0 -6EF6XP4TN
SMJ4JDULB -6CH7Q89P8
SMJ38ZVHY -6CH7Z68M5
OZ3CPMLR2 TTI0I09
-H8QA692U -AHMOUTSRI
-28NTPCJGD 9SA5SWZ3N
SFD8AXVO2 M83Y8J1E
-2NLF3ARIK 9TVP66L8M
SCFJY5FLY -6EEZLK3AV
-H8QON18R -AHMOWJ8VI
WWSVRLUT4 4OMDYOFOF
3RB7AP6Q -AGVURTZ8W
OWI9JT5B0 -58OJ9O8K
192ON4DOMI -OTKFR4F8
3RBRHZ0V -AGVUPT7BM
-2J3WXBEG2 8HB310VFI
3WMHWUR7 -AGV42XO3W
-3F3GSMATZ 8LYX03CAJ
SMHT5WF65 -6CHV2OVAQ
OWI9KTGAK -58OH8GID
3RK00HGB -AGVTKCVXB
SCFY9H31T -6EF3AZHHT
SMIS1V15X -6CHEFJ9RF
-2QSG82U7C 8IFM5JZ8W
3WMMYH6R -AGV42DC7C
SMIRO4KN1 -6CHEKB8E5
-29IIN3WM1 9UGTJ1OVP
SCFZB9PQI -6EF33DUQT
SFD9I4FGC M87HS0RB
WWSVPRLIN 4OMDZ36J1
SCFJ8AAAQ -6EEZQHQBD
S8SNSDEZE -6F42M6UN1
SCG1X00ZR -6EF2NHIHL
SCG0P94LQ -6EF2VUDG1
SMHQOVBX9 -6CHVP4JX0
-YXRBJN7IQ CTW5BH50E
SMIIXKLJ6 -6CHIDCNFX
SCFI834L7 -6EEZKB4CD
WWSM2RF6U 4OMCRGYRL
S8SQL54JN -6F4479LT4
SMIGGSCMT -6CHIW51ZP
WWSESOIQ6 4OMB8NZGI
SCFJ1FRR2 -6EEZC0OT0
-2MB7T9RFA 9UNLNBX31
WRHZJU3C5 4PSKRDH7B
SMIX9ZYR7 -6CHBK1QLI
WRHZJI6J3 4PSKROKIS
SCFIECLLP -6EEZJ3ZLK
S928Q51CZ -6F9F37PSN
1A9VVA42 -AFIWHSF1L
SMINYCA7L -6CHFA75FS
SMIPJXP5A -6CHEZ3EQ9
28 25 0
F2H968H0Z 6DHNVV3CP
WU0P3GZT9 4IWB52H9Q
-L7HOQUKZ0 AW14J50U4
F62LSJMRO 6CSA9Q1MV
154NHB6715 -3ELYUQW2S
G45QW2LGI 7MP6INYRL
F2W3W9IQD 6DIZ53HPS
-LG4VUSS31 AW0EDABE5
ECA4BFLTH 5FYK99027
105XG865NH -4VTI88S6G
EC23ATBQU 5F76V6Z31
WYVRONL63 4SUDGI70Q
WN4IO1BPJ 4BOSEU0V0
EC2AIMVJ2 5F80QAC6Z
WOIKOFISU 4K2QG8RLM
F1LPIJXKR 661ZLYCYY
EFDMNQOFK 5EHA2OIZV
-G9PGC1IKO B6MIXKXZQ
-Z68KYJ255 CTDWMUS95
EBAEILT3X 5FFQQZT08
10A65CMZYC -4UQZIQIIR
F6EUBHRRB 6COCIIMTE
SFDD96PZ0 M0XM0NN0
EBAEXDTO2 5FFRQE9K8
WSD2RL7T7 4AQ04XS4P
FMGWEC5HB 739GTDDFM
WPWKS03RK 4JS9GE49J
28 120 0
-O2VH7GN3Z -CW4KD4W16
WSRJXDYAX 4U5C9EJ0E
WU0PC4OV8 4IWB38T52
WROIYABG6 4RKKUGOQS
WROFJBII3 4RKN7C70D
WXXY71PUY 4Q7LOE7UX
SOSNC11EY -6C1HB3MME
SOSMV9AZX -6C1HEC9QY
S6413K8W2 -6L2IUQJ3T
WXY2Q22K1 4Q7MNXPY7
WXY1RPXAS 4Q7MVFI01
WZ0OMNLAF 4SVGHE5V4
-YXWGRVUGM CR8NFR2NZ
S6423YXGE -6L2JOEO0X
WY5MD1FR4 4SPQWW7PN
WZ0433U9V 4SVC9DKPM
WZ04MTORH 4SVC55OB0
WZ0UAI3VS 4SVI9NKRY
WZ0UZBBGE 4SVI4CFWJ
WVF55PY6V 4ILI0FHIB
WU054Q5ZX 4IW9E7PYE
WU04XD4RY 4IW9FRK81
-YPFOJZB4W CDQGCY5QN
WR9AIZVCJ 4AYQDMCDZ
WYVQSUVZV 4SUDM93KA
WYVRUHZHA 4SUDE72VZ
WTAM8DMQP 4TR31VSG1
WJK0ZD5TZ 4CHD8TMZ2
WSRJWTGJP 4U5C7G7S6
WY5K6XHAM 4SPQSECDA
WYVRTBKVD 4SUDGKT7H
WYVR3YQ6S 4SUDM06I2
SAYD3F73B -6EP4ZCVV9
WJFN5IXNZ 4CNWFMCE2
WSO1HDGTT 4U8AFUDHY
WSO0L2KNV 4U8AMPF2Y
-YWN0WHK2X CR568WZV6
-YWN175GK6 CR569PGPU
SAYD5A41M -6EP558IUW
SFDAFMHXN M0PB4KVV
-YXZW54GOL CRA66AOTI
WSC5IM4N5 4PN4CYHK8
WRAOBWERS 4PU0D09XZ
S60UA8HRK -6L0MQTHEH
WXY2TD7DT 4Q7MN6Y6Q
WXY1OB7K2 4Q7MW5IDM
-Z460V4NXF CRQOAKT7R
P0REHSV89 XIKEBPS
S64BK0QR1 -6L2P8XQZM
WTAMAXSOW 4TR316YDE
WN4K27EOK 4BORPQCFL
WSRUTTOUB 4U537UNCD
WSO1B6KET 4U8AHEFCK
WSO0QIAD0 4U8ALSJG9
WSO245S5Z 4U89URL5W
WSO1D5Q9O 4U8A0I38Z
SOSO6AXUW -6C1GR1JX3
WXY1S5SM3 4Q7MVASA5
WXY2PGIAG 4Q7MO16BU
WSRUYNHKJ 4U536TVRG
SAYSYWAD6 -6EPAITTCW
SNZH9W8H9 -6C78EL1TD
SAYL8OH2E -6EP7WMGEX
SOSO1E61O -6C1GQJE6C
SOSOD8KT3 -6C1GO90DK
WY22R26PM 4SPA5LPTO
WSC5GT8E4 4PN4DD03B
WRWJF0WYN 4ATN5CJS9
-N1AG985H9 -CSQ5I5EX8
SNZGZJ5GE -6C78J0T5L
-N2IU76DRH -CS2L51VXI
WY22S4F9J 4SPA5BQ53
SAHHTHT0S -6EZNVFOFD
WZ0QYWWU5 4SVH3ULD7
EG514LTBO 5F0I7GJ1C
SAZ45LUOD -6EPE8LWVC
WZ0UXTSE5 4SVI4NW6C
WZ0UBZLZV 4SVI9C4IP
WYVCGJ3SC 4SU9ZC5C7
WYVAV9AW8 4SUABLF5S
-N1AIN0XYD -CSQ46GLHE
-N2ITUGJBX -CS2LBTL4L
OVWPYFCO3 -6EQEUEPI
P0SAW4HWW ZKR6407
WSC5FQZI8 4PN4DL6EC
WSBTWGCLQ 4PNAUL5NU
-Z2HO5WH9E CF6S2NK4O
-YXWGO0NXF CR8NDXJ76
SA5EF539X -6EUS980ED
SA5E6U5H3 -6EUSAT00Y
WWKLRFD0E 4OO81DX16
WWKM6UA61 4OO7XYW90
WSOIGOHBM 4U7VA6GP2
OYRKY1AFI -266IBC6
SORMQGUHS -6C22RKMBI
SORMHGINJ -6C22TB9YJ
ECA44DCW8 5FYKAWCV0
WRQNMR84D 4PQHFFWN1
WRQO3K8VA 4PQHBQLE9
S63UGARRL -6L2EVHK6I
S64AK6C1E -6L2OHEFKT
WYSLOBELJ 4STPB2PXI
WSO1DTMLY 4U8AE8IEI
WSO0W0UQJ 4U8AI0MX6
-Z5LKSHEM8 CTTIFM9OG
WN4IOOADO 4BOSGB6VR
S642BW3JL -6L2JMG90R
WSRJURGJ3 4U5C71AQX
-Z2HS5B32P CF6ONPMBW
WYVR3MTEL 4SUDL05QZ
SAH58J4A5 -6EZJ2KMKN
WRQ9HM7R0 4PQR4STXO
WRQ9RZ38N 4PQR2IOER
S641C4JCL -6L2IT6BS9
-KHSXA7OA -AJT0WUUA7
-KHRD30U2 -AJT0QM8S2
SAHI3EFIR -6EZNUYLIQ
-N1AT160EY -CSPYLR25D
WS2F2FB74 4R9LTG2HK
WS2G0I8R0 4R9LM1TB5
WSOUTNO13 4U7LNPMN6
WSOTNSJJL 4U7LWLTTT
WYSL8ISS9 4STPAF5LO
WZ0TDJ41Q 4SVI0DJGL
WZ0TUJMD0 4SVHWQGZ8
STN5CUWCP -6B3VFR7JI
-YX027O48V CSO53G5WY
WROGL1C06 4RKMYPMAS
-KHSQCYQS -AJT0W366S
-KHRJZXDX -AJT0RDVI9
S5NAR5DW4 -6KS124WVD
SA57EC7ZL -6EUP76FJ3
SA56YLL11 -6EUPA6GFD
-YPHXLQ33I CDS5GZKWL
-YPHYO4X2E CDS5L4V0H
-YXWGQC4DV CR8NFMZ1V
P0QJGFXIM VJG3LVJ
P0R7JYG4S X2MX6ZU
WXEBAXP4G 4Q3TW0M1A
WXEA7NRJW 4Q3U4LF3J
SFDD8P0GS M0XMXGXP
WYVAZFQXV 4SUAAMRC6
WYVCC11UU 4SUA08D9O
-N1ACCHJLB -CSQ7MAHL2
WXXXVB5I4 4Q7M0E9LY
WXXYT82FZ 4Q7LSZSQ5
S64E3YSP3 -6L2QD3IHK
WQF6Y9XI3 4JO4JMHMZ
WROFAK9Q6 4RKND2XYJ
-YY005CXBU CRA8IIQ9L
-Z5HV2OKCX CRSQYBT2L
S64ECBS33 -6L2QGA94W
S5NGVJBQQ -6KS5FOOT4
WJK8M24FX 4CH22AH9Y
WRAD1L2LL 4PU97R3O7
S5NHEZCUV -6KS5CM8GW
WSBTJBP53 4PNB4AH3M
WSBTM72E4 4PNAZJZSV
SAH5LV47T -6EZJ7OYOG
WROFE7IN1 4RKNCAE6Y
WRQO1VCLA 4PQHBXFF5
WSTRSOOJ1 4U3J0THJK
SA5HQ4Z14 -6EUTT873S
SA5HZ7LD8 -6EUTRHXHN
WRQNTP62N 4PQHI69XG
WQ8D9APC8 4Q2FOQBIG
WYSNVMVNE 4STPRIRUH
-LYVJYZUNL BR7QR9PCM
-O2VH5LP4L -CW4KCYVQV
SAYT38V4S -6EPAHZWOK
WS2F2JLMT 4R9LTFK69
WS2G0CBJR 4R9LM3IRY
-Z4610RRJI CRQO92QPM
-YPFOS9KP8 CDQGFS92U
WWK33BGI2 4OO5MGB2U
SORN8ZJWW -6C22IFMYA
SORMR6J2X -6C22LVH4Z
WR9BS4MOL 4AYQJEH4N
P0QJHD6OW VJIP88G
WXXYTWGKG 4Q7LSVHRG
WXXXUREBK 4Q7M0JLID
WZ04TRXI7 4SVC3JLW6
WSTSIXFPG 4U3IR4JRP
SNZH7ASMP -6C78F337Y
-N1AIO63AP -CSQ46F0MZ
P0REGHAX7 XIH88PY
SNZGZFNY6 -6C78GLG5H
WSO1GZLJZ 4U89ZK9B4
SAYP8IMGG -6EP99NC8S
WY5KOPX7B 4SPQOGQUV
WRQNRMUMV 4PQHJ5F5T
SO9JZKLPA -6CCIOXKK9
WRQNNEYI5 4PQHG1CXT
WY22JL5J4 4SPA6OJZ8
S63U3324M -6L2F2DJW8
SA5HNBYTJ -6EUTTDXG9
SA5I0SQB4 -6EUTQTIHN
OVVY46E9S -6GHTY9Q1
SAYCYP9Y5 -6EP509ASM
WSRJN8PJC 4U5C8LVN8
WRODY76RK 4RKP6A2HJ
-O2VBVNHA2 -CW48TQXYL
SAZ43JU3O -6EPE901A3
WS2EUX82E 4R9LTSS69
WY22Q73QN 4SPA58N0T
WYSLE1YIH 4STPD81V2
WXAN6CA3V 4OI9JGERW
WSBT9BLE8 4PNB6KR6C
S5NAWEUM9 -6KS10OF0F
WPD8RXL6T 4JVHW9B24
WZ0QQXYF5 4SVH5JZ2N
SAH56TK5O -6EZJ2WD9O
WYSNVA69F 4STPRLD43
WY5KU3O93 4SPQS72ZO
SNZUCOLV2 -6C7159OF7
SFDD968LD M0XNF1E6
WRQ9FOQN5 4PQR4ZRBP
WRQ9UWNJM 4PQR1N1FX
WWKLR11IU 4OO818B80
WWKM5UOD6 4OO7XY0BQ
-N1ACYW94K -CSQ76IASG
S5NB6SWO0 -6KS1EZ71D
SORMGXB4U -6C22TEZK7
SORMR01Q1 -6C22RGWSF
S5UBU2VHR -6KWLFYQ6A
-YY003QI0R CRA8H86HJ
WSRK17BDT 4U5C5N23O
WYZOY1ZHJ 4SV8GLZFJ
WYZNT565Y 4SV8PD5KK
WRQO03Z7X 4PQHCAMK4
WRQNR3CMW 4PQHEA5MD
SOSCBGPCB -6C1NT1RDQ
SOSBQF2CW -6C1NX44TQ
P0S9SYJ9T ZIAB2SO
WY5M9VYUK 4SPQXG7AU
WRQNNV4LP 4PQHF4AHD
WRQO2SKXX 4PQHBTV7B
WTALBW5IF 4TR3OZ4NH
SA57P7RX3 -6EUPAG5I4
SA5751EM5 -6EUPEAMNK
WS2ESU21Z 4R9LUMTNO
WROGKO48J 4RKMZ29LX
OVVZ1DI85 -6GFQ8YMR
WSD2FM7WE 4AQ07KIE1
SNZH5S7B5 -6C78FDG8B
WYZNX809B 4SV8OUDH4
WYZOVKL2C 4SV8HHR8F
SOSC08LQY -6C1NSRRHO
SOSCE1RYB -6C1NQ3PLY
S8K59MENO -6FCO46VD6
WYSNMTD6E 4STPQVCGY
WXY2HZ7I9 4Q7MOFG30
WXY1U0B72 4Q7MTNRML
-YPI2D5C16 CDS8YVWOJ
-2652EDAB -AHUMPAJMK
WYVBAP6VN 4SUA8AG53
WYVC12YW5 4SUA2N69P
-YXZUN0AG9 CRA62A8IT
WS2ER2SBB 4R9LVWPYO
WZ0U14PI7 4SVI9A7ZA
WZ0UXYKCX 4SVI29BI9
-YPI3GU33C CDS9T0UPA
WXEBHIN7N 4Q3TUG8FQ
SORMVMQ17 -6C22L0TMF
SORN4HY2U -6C22JB5HK
WZ0U8IGTD 4SVI7PCS8
WZ0UQKQKT 4SVI3U7EE
S5NBFQ9Q1 -6KS1DJ36P
WSO3I24II 4U885FLNC
SNZUA7O67 -6C718BEID
WXY2R2RR9 4Q7MMFKHA
WXY1KUTAN 4Q7MVNACW
WSTS6H9MD 4U3ITRGNT
WROFHZ22E 4RKN768RL
SOSC9NOVZ -6C1NR61KB
SOSC3J8PY -6C1NSCMT4
P0S9TZ38R ZID51P7
WN4JYLR16 4BORQ6PVN
S63UHWAMX -6L2EZOC8S
P0RT60QL2 YG58DEQ
SA5U99G82 -6EUZ7MKWE
SA5URCIUE -6EUZ46GMJ
-Z46161A23 CRQO7993E
SOA3ANYGG -6CC7P3ONS
SOS6W5OUS -6C1QYRWBA
SOS6GCEQL -6C1R1TVPH
WXEBDT12Q 4Q3TV08Q7
WWK345D70 4OO5LQU8E
WYZNSH1RN 4SV8PIC48
WYZOYQ7JY 4SV8GGTJ5
WSC5JLVXQ 4PN4CQL5M
S64DRZ3W0 -6L2QKTV9I
SNZ5J1NTS -6C7EUC124
SOSNY0Y2Y -6C1H0K9BK
SOSN5421F -6C1H65CZM
SOSOL9TSD -6C1GM9ZK5
SOSNVHFJX -6C1GR9CT1
WRQ9YZJGP 4PQR0ZBKU
SOSHZZ9P6 -6C1KKKFCN
S983OAMG6 -6F100AWNO
S9835K8JP -6F103VD87
SA5TTUB2I -6EUZ5SOP3
SA5UR98SA -6EUYZFD0F
WSO32PWGG 4U888QURT
WRQNHOHYT 4PQHHVQ6N
WRQNJ7Z1V 4PQHGYMM7
WRQO3VUVE 4PQHCEPV0
WTAKGMRDV 4TR3VNHNZ
SPODWJ6E6 -6BVQUS7P6
OXTSMEFP2 -5S2TSE0H
SAH4XLR1Z -6EZJ46NE4
WRQ9X47J3 4PQR1DW0Z
WRQ9CH3EC 4PQR5XM6I
WYSNUEXAC 4STPP8VLN
SOA3OQVJ0 -6CC7LZUXA
WWKLF3QM5 4OO812UVH
SNZHAS23Q -6C78EEJW7
WR9C96FXL 4AYQM70TY
WWKLNF4OD 4OO829W15
SAYH92WDF -6EP6KF1IB
SAH4UGEHT -6EZJ4VCZE
P0S96GU7B ZGWL8U6
WWK2N7I5W 4OO5LX69I
S63UTL0K7 -6L2ESTJI8
SAHH9J36V -6EZNQEZLK
WRQA3RZ96 4PQQWSY2L
WRQ9J8928 4PQR1BXD6
OXTSOH5GX -5S2PR3KO
WWKLNTI8V 4OO826PAE
WWKLOO67U 4OO81UW27
SAHHQ5V4N -6EZNW2JCK
SOSBOYT43 -6C1NV5YAL
SOSCO7PNX -6C1NOCSXZ
WRQKN0RTG 4PQJQ5XJD
SA5AS2IHS -6EUR3V67K
SA5BUQQU7 -6EUQWHR82
OXTTHUL6A -5S14XJQY
OXTU51WQB -5RZNUR9Q
OXTTI1B30 -5S14LACZ
OXTTMAA7M -5S0VYSRO
SA5HOIRBS -6EUTV601I
SA5I64GIK -6EUTRT6XA
-O2IPQ24VG -CVDMFHKJ5
ECA3GS1N0 5FYIFZ4MZ
ECA3QG7GZ 5FYIDPUIZ
WSOUGRHAH 4U7LQSI3T
WSOTZM2W8 4U7LUFO9J
SAZ47C3BL -6EPE7TED4
OYQBSD3H9 FVFT5GS
SAYPAWART -6EP99CJF4
SOSO17BNT -6C1GQ5WBF
WSTS7VJ28 4U3IXL8NC
WY5LIOYR6 4SPQWUPU5
-Z5G41CAL4 CRU0QR3Q8
WSTQEN33Y 4U3K8NPTE
WSTS6PCGF 4U3IXU7DE
SFDBN7I95 M0SWKQFF
WY5KL7MFO 4SPQP73EG
-YWN8H79FN CR5AQAGWW
SOSMT69TQ -6C1HEVNP9
SOSNDF8WZ -6C1HAYTHP
SNZH1F0RS -6C78G7SNZ
WZ0OKX3RO 4SVGHPH7G
WSTQDQU38 4U3K8Q65Y
WSO1K6JTA 4U8ACWN0Q
WSO0PLHFV 4U8AJEJRE
WRVP92OMS 4ATHIXR9P
SFDCQQR7K LW8GU72W
WSTQBM70K 4U3K9AVR0
WMN4XGBNP 4BZ3FVA6A
SOSNFZEUT -6C1H41QWB
SOSNN5VGV -6C1H2NT89
SOSN6H9MT -6C1HC67TU
SOSN0T75K -6C1HD9N6I
S5UBMHJ1D -6KWLG8IDC
-Z2IYZRF20 CF59NT4V1
SNZUB4J5Z -6C7155JS7
S5UBNIJVA -6KWLG2G7H
WSO1LXMJC 4U8AF4JSJ
WSO0FPZNH 4U8AO3DO5
WUUVIMR43 4IPS69H2U
SOSBYYQES -6C1NT0I40
SOSCFC8PN -6C1NPUM0V
-YPHYT4GA2 CDS5KACUV
SAYCVYF31 -6EP50SIYK
-NCQ3CFKC -AIIQJ11QE
OXTT10E2R -5S1TB91V
-Z5G1JTQM4 CRU2M8N4H
SOS6I87NC -6C1R1CXBI
WSO3U8UCE 4U87X0O78
P0REJIYNQ XIP8VA0
SO9JG6SE1 -6CCIZVXHG
-Z48LDEUUO CRPIP2ZTY
WSOIUJ0U6 4U7V741B3
S5NH39CIX -6KS55NA9E
SAYPA0O0F -6EP99D124
WQ6CU6V2W 4RWE4AA01
WYSNQONHM 4STPSKSHR
-O2VFVK7TE -CW4HFLZVS
OXTSEYH3O -5S385YNP
WY5KXUUL4 4SPQREBW4
SNZH8UCQQ -6C78ES3S5
WWK3C7G55 4OO5N17C1
WSO0WRP88 4U8AA6J67
WSO214N94 4U8A1LVBD
SA5EOZUKE -6EUS96KFY
SA5E2Y9JA -6EUSDDUU3
WJKI2BZQ6 4CGOD63JV
SNZU4LJZJ -6C718A63F
SA5I81X08 -6EUTRG5C3
SA5HMLZQ4 -6EUTVJB3I
WSOIKFN4E 4U7V995R6
SA57B292C -6EUPD0OWE
SA57IRWWN -6EUPBJR9V
-Z2HPD556U CF6S6U5WC
WZFSEWI9C 4PVW9LYBX
-Z2IYRSE1T CF59QY5BY
SO9KQ95SZ -6CCIATEVF
28 320 0
-YY01E34AG CRA8IJ33B
SR002B6KT -6BTHZXJV6
-Z460KH4K7 CRQO9V8JB
-G5CGCATT -AJEPMS00X
-2666AGVF -AHJJW6L6R
-YY008QNBT CRA8HL15G
-YPFPL7HNR CDQGGYQBX
-YY01MCYY0 CRA8N8YM3
-FUI5874U -AJ2JUP58N
-22YWALFA -AHU881VPA
-231ECTWD -AHU8I408W
WSOKIBNIM 4U7TT341S
-YXZUNN2CE CRA60ASZL
-260RU37Q -AHJJ7IC8M
-237O3YUY -AHU9BYID3
-239L9E64 -AHU9JOJYA
-21ETZ6GG -AHU13WV1M
-21HEFNAW -AHU1E8MHE
-Z48L8CBGK CRPIOPFF0
-Z460SZWKA CRQOAHWH4
-Z460JXD2E CRQO9P70R
-N1AC02V6A -CSQ7IBLYL
-Z48QUPQP4 CRPFZB0P9
-Z5LLNBEHI CTTHGTUQV
-Z5LM1V8FP CTTHHXEDO
-Z5LJSDE15 CTTICW4DJ
-Z2HRGBKJR CF6OL0EDJ
-D2H7GBBO -AJ212FPQT
-BO7KHKCI -AIWS2DS6W
-YXW81A6JS CR8IZAOI0
-YXWH3YTY2 CR8NF455Y
-YXWHRK9QI CR8NGV35K
-ND0QZODK -AIIRDUWKH
-C0MGVWGF -AIY394ZR0
-Z48L1QUMA CRPIPUGCL
-YXW7S6XKL CR8IUB4SE
-BOB0ETHK -AIWSF7934
WROFOHV73 4RKN5RDO5
-Z464KOAPY CRQMFAX0D
WSO5FOUYV 4U86MEQWJ
-YXW7LC4I4 CR8IU932I
-N2ITR9TQH -CS2L0AUNM
-N2I1G4YQ4 -CS303H5DB
-YY00BF7LG CRA8J0Z4I
-YY00CYGQ2 CRA8IKCDX
-YXZVWP315 CRA65O91V
-YXZV1KA72 CRA63D3XG
-O2ITPXD9K -CVDTU6SG9
-YY1IJ47OV CT8WINTOK
-N2I172Z0J -CS308CCI1
-BP85MKJ9 -AIWVXSUEB
-YPFPIX5HS CDQGINRLK
-D2HE046Y -AJ212Y06W
-YXW7PVGAQ CR8IUWU68
-YXZUXM86E CRA632I36
-Z68LAWVNQ CTDWNTA8N
-O2INPTM4P -CVDHL4LIS
-O2VF9GYSU -CW4FYHT7T
-N2IMN7FIY -CS2OWZ2M6
-C0KIHRS0 -AIY31ATH9
-YY01C6ASD CRA8MGXFK
-FU2TLHHV -AJ2IDID90
-O2VHFBIJF -CW4KDJLVI
-O2INM0XG7 -CVDHKS6F3
-N2ISWA8I4 -CS2LFVH5R
-YXZVW1WC3 CRA63PZ45
-YY1IH7O89 CT8WI6V4Z
-Z460EL65O CRQO9B16C
-3UFGK00I -AG44MCTQV
WSOKKEVCC 4U7TSN4G2
-YXWGSSJ4V CR8NEA9LK
-YXWI2QBLX CR8NHOTAY
-3UF9MCAZ -AG44LRT4Z
-G52K1USR -AJ3KK4F04
-YPI3661JS CDS920OX8
-2689NBE4 -AHUN25XI4
-N1ACRD7EH -CSQ75U0CM
-O2IO6QTTN -CVDI3UAGY
-YPI4AROQ0 CDS9W96TR
OXSX17SMW -5U2S4GYB
-BPWLU6S6 -AIWYJ2XOY
-YY1KNN0C3 CT8XNTVXU
-YY1JTTGW2 CT8XLKIG3
-G8J6RSG1 -AJF0NQPPU
-YXWGWA1E6 CR8NG2TM7
-Z460OPVCG CRQOA1XW9
-YXZVYEE5J CRA65SQAU
-YXZUZUM7J CRA638GRQ
-O2ISTM0NM -CVDS1KHXB
-2GHB1CIL -AHKURQHUH
-Z48L7FJPA CRPIQ6VUM
-O2ISQS0ID -CVDS14VW2
-N2IPG91DO -CS2NCV0V8
-N1ASQSC59 -CSPYK5LHT
-YY1KJ2SGU CT8XMZRSL
-YY1JW545M CT8XL96OI
-FUISU8JD -AJ2JXBW1V
-N2IU2UN46 -CS2L1UBRJ
-NICA9A50 -AIJ6PRJP3
-YX02A1PUJ CSO53MSWQ
-O2VH68GXC -CW4K0695S
-YX00Y9B5Y CSO4BD4UZ
-NI5KH3F1 -AIJ66I1A4
-YY1HU7XG1 CT8WGZ8US
-YY1I6WODC CT8WHXV68
-G49OBVJ6 -AJ3HSB8J4
-Z2IY3MQ7B CF59MPFAY
-Z2IXZRKFS CF59JX6XC
-Z48KVBQ7M CRPINQT3O
-N2I0LZLBE -CS306E603
-YY01FW9BF CRA8MRKUZ
-N2IEP5RQ6 -CS2T5B006
OXTSK5AV3 -5S2PXM70
OXSWWDVA3 -5U316USC
-263PGJIQ -AHUMHSX52
-2624O5ZR -AHUMBGL7N
-25T4A79L -AHUL5133F
-YY1K2AT7F CT8XM5YM8
-YY1KEXX8C CT8XN4GJ7
-Z2IY39ZI7 CF59K8PNR
-N2IU18YIP -CS2L4IAA0
-YY01DEL4A CRA8KM54F
-Z5LKI9FIP CTTIEUHK3
-Z5LK2LDOX CTTIDNWJ2
OXTRVFF8I -5S49XVY5
-N2IBWP5ST -CS2UK9S1B
-YPI16AA40 CDS7D2M5O
-Z48QRZAFW CRPFZ3RCD
-O2IPAPX5S -CVDKJB6PO
-2635RCGH -AHUMGDYGK
-Z2HOBFZK9 CF6S2RGYG
-2N47BAU4I 9VUYOU9HH
29 320 0
-Z3CK20CAX CUD0OHVQ6
-GRRVGSV2 -AJ68Z6FTJ
WUU1Y0LLQ 4T7JF1B5B
-Z3CJP5NB0 CUD0RQMVT
-Z3DP3XZAW CUCW0AEU5
WUU4HNUUC 4T7IIA53R
WUU25ZVHE 4T7JCOYAH
-GRDSDUX3 -AJ67MY4R6
-H131EKID -AJ74NKOYI
OXKGY6108 -6ACNAMO9
-GRD7NK66 -AJ67L3OEP
26 320 0
-2Q9ZRHIMC 9U60GZEQM
-239EQ7OBD 9RP8JR6M6
-J82Y7E8RZ BHLPZOCOP
-2OCW3H61I 9VJQ7XH6A
-2OCWXVGD5 9VJQB5SKI
12AHP24P52 3925P3UNQ
-27EGQ86HJ 9TQO5X7YR
-27EFC6RL2 9TQO1DQL2
1SGOWOJXQ -6WCCJH4DJ
12AFPGDF2G 38WKOGTJS
-27EEJF076 9TQNYB22W
-2MIW26UGE 9UOJ1CBD4
-3K5K0DZMM 8LY3M3DAY
AUAMFJWAY 7HHUALVCK
-2QRVBQAQ2 8IFJI7QFF
12AFTHJXR3 38WVZXWQF
-2J3T620OY 8HB2H4SLJ
12AHO91G9I 3923FM145
AUA97BA8D 7HHHJPJ3Y
1934QXHY3C -NQDU0Q95
-JGASQF2 -AHJ1HEK81
-3F41X3JPD 8LZ0OUO8X
-260VS06JD 9TLDENGJB
-239FDDYR4 9RP8M8WAZ
-2MCWCVN0V 9VU654HXZ
17LBJIDS8P -117HJXB0J
17O5CXHBKR -S3ZQQH7P
ATR071JCS 7H2K1QW6J
-3F2CWSR1H 8LYPS7JSW
A7YLYCXV0 -5XUXM882Y
3RA34VPW -AGVUWMVMA
-19IVD4H0NY DIKTSSGB4
ATNUWFHA7 7HK9YXBR2
22 70 0
-KI17N4GRD -9TGDL8BBG
BQO4ZFEXP -5NUZ8WHXO
-BN0PVSQDT 9PBTW5GCN
-KI17PN77Q -9TGDLI7P8
BNQKSBY86 -5OEJ8HZW7
-J0FTTCA4R -9NDRSAV2H
BJJEPY512 -5P6NSX7UA
BJJF5D90I -5P6NQ23CM
-KI0XM6484 -9TGQNIPHD
14M0QYOQ4C -35ZF3UT53
-WTCQOZX51 C6FM6KA67
AUD7VAGB2 7HIUSVMCJ
-IY48HRAVY -9N47MG5MC
-IY47PYBXS -9N47J9MUN
-CMAHMHOSE AVUZQEB9X
ATNWNAIEN 7GUHLTTE0
BNQLM5I9G -5OEIXC1OC
-KI184KC5T -9TGDGBCTT
BF5POTKKS -5PZWJFI1F
A4SEPRSIO -5YFBLCYON
BNQF2P4IW -5OEP9GN2I
-WQFWNZWPB -DN65PN3RR
22 320 0
BQO5S8PZL -5NUZ3IO4C
BQOC3T67D -5NUSLFGKB
-KH391PNLJ -9TCYLMTQ9
-J0FFOADP2 -9NE9PXZAE
-J0FTNPOZE -9NDSMSMZU
-J0FU8K5M1 -9NDRU1I1Q
-6MZYF7GNH -B7AOO3USB
-KH38XA31Q -9TCY7SN77
-J0FG8RHIP -9NE8WPFR1
A4SIP2CKE -5YF7VLHXF
A4SIV8STW -5YF7UHSZC
-IY47WOXZG -9N47JYKVC
-IY48B4YTW -9N47LM2Q7
-KH391JHXL -9TCYJBT2J
-KH38R0229 -9TCYI586P
BQO646N9V -5NUZ2KIUA
BQOC0CZI6 -5NUSG0RCB
BQOB0IGK0 -5NUSTBJOG
19 25 0
13TM79LVCU -3HEBX5L6Z
11W656XJYE 3HKBQ0MVQ
23 70 0
-19F2R5SUB6 DIL88S7W0
-2H2DP4WT -AHQTMEQ48
-KQ4YE9PGL -9UD5DSP75
SDZZL7TTT ARMGOWUE
17O713O9T6 -RV4SKWTS
-KQ4YBRE3O -9UD5FEUXI
BEHXSSDTO -5Q4AX2NLP
BEHXG2GUL -5Q4AZFDDJ
-W5Z0A3SED -DLFCI9IGZ
-WPV0GQ1GT -DN47NI5YX
-WPUZUDR47 -DN49G8DSP
-IVJ6C0DNT -9MTK6EJS5
OYDO4VTAX -A7NMRO6
-IXCIUJYWM -9N1L2OEFR
-IXCJAURYM -9N1L4JF1B
-IZYBD6QAO -9NCAIW35G
-IZYB2EVTO -9NCAHNTXW
-W5YGEJVIC -DLGVWGNJX
26 70 0
A8JFO9IMJ -5XR74T4GP
-2J3V3TL5R 8HB2P33RH
-37FHK5KCN 8KUXVETJK
-2MCH4FDAF 9UNR467N0
-2C6QJYO89 8G9CHYVGW
-3M27ER07A 8MY31U0SI
A8JFOHR2G -5XR74RNOQ
1911NIVQHX -OX5035C0
17OFLZDECC -QHQOV639
-2BNCYQ3CG 8G7I8PCD5
-260V6ZRVQ 9TLDCELFH
SF300930Y HSDW6D54
1SHKFZBZ1 -6WC4SBJ80
S7V05JEQ3 -3QM7KQXF
-2C66ARVA5 8G9AK8V12
-2T3I32PP5 9UGVQ8K12
A8JFIEZIS -5XR7B3GE3
A8JFRSKIT -5XR79F1ZI
-2BM8EMY5R 8G7EEVHHM
A8JFP1Y02 -5XR74NNOS
A8JFYXNEY -5XR72W0KE
18BN1G6Y -AFJ5TBSVO
-2BM8MVBB8 8G7EFXBGO
23 320 0
-WQ6S44YC1 -DN7ODGMM6
-IVIPYWM1F -9MU3A77NA
-WPU4N0UO2 -DN6PKGAUT
-WPU4QDGSC -DN6PKQ1RF
-WPV0MFA2S -DN47O0YJW
-IVIPXOJSV -9MU39Y60I
-KQ4QD85RY -9UDFGUSF3
OYVQ4PN92 V06LVCC
-GFA7R6OI2 -C61577HMR
-WQ7L8MQR0 -DN5EIQB9L
-WQ7L54ODF -DN5EIEVK6
-IVJ5RZ6G1 -9MTK43YZD
-IVIQJOELA -9MU3CKM8U
27 320 0
ATPSJP6PM 7HL0QM2D3
WPQ9UGGEQ 4JTKYV4TN
S84PB7OVR -6FFT9M0MZ
ATQ65WWJD 7HLDU0HCT
WW8YQK50A 4OQM9NUPQ
WW99LUDGC 4OQN5TUCH
WR4W7986P 4PVA3RLWZ
WR4W2CO1D 4PVA4UHDJ
-293JYL2YJ 9TX73YZXQ
12ANZQZ13H 3900RVPE7
9116QDSL -AEUM8A7GM
90Y4FD9J -AEUMKUJEQ
WS1TEN8RA 4PO0VLXOV
-2H8S4EYUU 8G8CTZFL4
WX90GMX6R 4OK0OQ6SZ
ATQ65TERT 7HLDTYV5M
2RFNMO66 -AGZPHB7HX
-2I5ITJ8B8 8H614QTVK
-2OV91337K 9W3UGM62O
-2K15G7ZJ8 8HFYP5PNP
WOC0KS9FJ 4IHA45RJL
AU5CEAKKT 7HINOLPDM
S84P2V9OK -6FFT2603K
-2W8D29T78 9WDTSQJ1V
-HP3M0G57 -AJ9SYPO2G
SQL87AX5F -6BWCT226K
WR4QZ8TU7 4PVEFA9CR
WR4QR3GEC 4PVEH2UMG
-2MO276OCP 9VD9K3NXE
WX5RPUR87 4OJCHL4OX
25 70 0
17NTAH56D4 -TNPWRG8Q
12AGT20DGM 3933ICB6B
SF6W28YW1 JC72OYVJ
-JK2PSLO21 BINNEOWQI
17OMKJCXHO -P3862X4V
-NE9UME88G -CTWIV95Y8
-J83IZ7TQF BHKDT2JA9
12AGST7UNG 3932TLX1S
-NE9QDV7L6 -CTWIABH9R
A88EI7FCB -5XT6KYVF3
-NE9SQR1H3 -CTWIP6MB2
-2OPQ398P1 8I4ON2KHE
-KD36TXGF -AJVKPUCK9
-19HB5MTO9O DIVZOF3RD
-19I98YJD6Q DJ6B7K2NQ
-28G7BI4NW 9TUPBH04L
-2OPNZ11G6 8I4ODTNTU
17MC6WNXA5 -YM7M73WJ
191CEY8KA1 -NN6S11U1
-WW0VEDA6M -DNNP43M7X
20 70 0
-NVIEKJ633 -CUQOKBB2S
-NVI2X1WNW -CUQE3TVZT
-NVI4J3MO0 -CUQDQ47P2
-KFNB5CK3N -9T6PS0VTM
-UKVUJG3HJ BXQDKUKFZ
13V9XI8OS8 -3GRE1MO22
21 320 0
Z09ZPBHUL 41NFSJPMN
-GQCSG884B -C70CMT2NL
-IZDD8VVDV -9N9WGSI0X
-GQCTZILOT -C70CPA1X2
BMIMXI8QT -5OMPZ9ZFK
-6SL6T2QDR -B7VMJFHD5
-UMAIN4TBI BXVYG4BQ1
O82T178OX 3SC8IAJUX
A1EUSG935 -5Z0Y6DLN4
-WPBH8O3UF -DN2GA3I93
53F4ROKRS -9UEMLWUSR
13SG5KYX1W -3HTZ7HY8D
24 25 0
ZUOCGFXT -70OR3FU50
ZUNONJAC -70OR73N2V
23 120 0
-WQ6LEZ1EF -DN87MWGZ0
191X9355RF -S195NZPP
-WQ7SUEW9W -DN4T0XREE
-JVRJWXYZQ -9QYIAZIEH
-W523WLHBN -DLFKFRF4K
-W523MIDC2 -DLFKEX8Q8
-WQ6KLAZ80 -DN89M11A5
CL4J3P4KV -4XPIOE2V7
-14MW2E30NA D2S3CSOAK
-WQ7SNZCHN -DN4TL9CBF
-WQ7SJMWOF -DN4TKVF93
WCLTDOHNS -5RJQFUSWZ
-W53R1EE7S -DLAZOMHMJ
-W6MW0Y2JD -DLG37WXHA
10B8TVVLVS 3X6COJG33
10B8TVEJFF 3X6CONDKM
-IXCGLPQLX -9N1OBJ0WV
-IXCG9M3Y5 -9N1OA59DI
-W5213KC90 -DLFRGTIXT
-W53QR77IC -DLAZNQOGL
-WQ6KQ89M0 -DN899XTFK
1934UQC4PO -MTCP4C6A
21 70 0
O82SQO2SD 3SC8ILM9C
-6WMCX9P2P -B8APY8Q4L
-BJVAO01LO 9OX7R7VVN
A2PLUB8EG -5YSKPFZTV
-WPAJRIHU7 -DN52REUSJ
20 25 0
BMJPJO0AR 7S9Q9X1HS
BKH7WH4IT -5P0DM0K0X
17 25 0
A8PVNH3C5 -978JD0Y3G
29 120 0
PG91M9RKQ 65Q6RR6GV
PG91IRJZK 65Q6SLJH7
-Z1QFSWWJI CF3U394OJ
PG91QV1H8 65Q6RGQFF
PG91VR47N 65Q6QQ4R2
PG91UPUXK 65Q6QGVJ5
-Z3IVES0YT CUC7MCRUV
EC2A6JQIM 5FYUQB0GY
16NKH2PE5Z 1HTWSLZR3
27 70 0
OVTRY63QR -65ABL91P
-2OFKZD869 9TYYHFD3P
-293IYZF2D 9TX70N7DA
-2QWAOZYMQ 9VTFUOQVI
-270APWJ4X 9U77ZKBUF
-2705R3OPT 9U77GFF3D
-2708GB6O9 9U77SJX63
ATPSKZCPM 7HL0RLQS7
24 320 0
17M42QS8RZ -Z873J4H8
-19H3OKEIS6 DIDXTWI8G
-19H3OJIB03 DIDXTKD9O
-J3JY4ZFOW -9NQLYBVI1
-19H8QS9ML5 DIWNQLLZK
-19H8QQRO66 DIWNQZVJ2
CZN1I977 -747A4UV9X
-19H3ONXBYE DIDYBENCR
-19H3OPQ5KU DIDYC33I9
-LAAQDE9X5 AWDTS5DDV
18 70 0
-BOVQ20F4B 9PKEFUCN4
21 25 0
-KIN7AD4L1 -9TJ86TCHI
-KIN7ALLJ8 -9TJ86XWLD
-IZDQX5U8I -9N9FVLXG2
-UN9F0O6GH BXZNSEAFZ
24 70 0
-LAAPLNEHO AWDVZSQQ9
-3DDOQDG3X 8LPZSSL5J
-3DC0CJXAJ 8LPOZ02KO
-3DDSNQ69F 8LQ0CCH2Q
-2KV5W01XK 8HKC1AA1T
-GQL1WQ94U -C73K0WH48
OYQPA3N1Q OQ344WB
-LAAOL16IZ AWDVG88YC
-J7WR384JC BHJZGU3GQ
-LAAOQ73PU AWDUIIU73
30 320 0
PGJNZLLCE 65ODV0H66
F48IE8OQV 6D2YLIXYL
PGJO1FAEZ 65ODUP0Q7
30 120 0
PGJNS4VQ8 65ODWA45J
-Z3ZRPUKLM CRORBFQWX
24 120 0
-3DDTHWEM6 8LQ0HMKJM
OW6YE1BCM -5VBU98ND
CZESZJR1 -747BE9TLA
-19H21JUBKH DI7VJX9P2
-19H21INGR9 DI7VJLRS4
-19BF5CXIPY DHWBXOVA1
-19BBVM3JKJ DIH3JJCRX
-19BBVJHJNB DIH3K0DJ9
-L8M1X8A4 -AJW05KG3A
2VC51712 -AH7BDDGFE
-L8QBFYAS -AJW0IHHEU
34 120 0
92UWPXKC2 7E3ASFNLK
92UWQA037 7E3AS7XGY
28 70 0
-Z4FFXEGMA CTQAUQUVS
-YXWGZ6CDW CR8NEOVY3
-YXWHVZP9X CR8NH4FDJ
WR007I830 4PWCQANRE
WR00DAY6Q 4PWCP0PMR
-YXW6TLC58 CR8IROOQZ
WXE0O3S4E 4OJ0SMGRJ
-FU2GKTLM -AJ2IC2BJG
-265L07JQ -AHUMQ4R3A
16 25 0
-UHRNZDUMO BXEA68ABK
14 25 0
MDLIS7GWK -7G3WRJKY3
MDLDU9UKX -7G3XKEJUH
19 70 0
OGSAOPM8W 3GXX1ZGRC
22 120 0
-KI0XJVNLE -9TGQ9L0LB
-UMLD00FWY BXX1V2Z5I
-KH3GRC381 -9TCOW7W0H
-JTYI7UQWS -9QQJV4U9S
32 120 0
-NOG3ZDY5U BVE8FY9ED
-NOG3ZZHBS BVE8FWYSI
29 70 0
OXL05ZE42 -694RJFX8
-H0OSQR0Q -AJ73BCXF3
OXK2PBMH6 -6B97O90V
26 360 0
-3F409PCBL 8LZ0IJN6H
OYQ3MWIRE -6IYALGG
-3F403S89P 8LZ0HR15K
OYOXSW1XO -96HMT44
28 360 0
OXT3F5XV9 -5TO1ZHSI
OXTRNV878 -5S4OL5AN
OXSWJDSKY -5U3RZ643
OXTRLWW5T -5S4SCFIA
-D2UGMYTM -AJ22FLC00
33 120 0
8CA3L4LPJ -69NVERZ3H
27 360 0
AT2OF5TFP 7GWXA847W
8 70 0
-LABM6AVW5 AWCY4MJVC
-L8RNSTW1U AW6H5U6B9
EFIKQ7PPW 5F7BTKQV3
ECY93CTLH 5FSXOTKOL
-LPPHD4SCZ BQDBIMP8D
-LVFM9ZMQ8 BOU4HH1FY
27 26 0
WWDBA3JXT 49U83SI6I
KLK95USKU -3P1KUQUIV
-19FHUE08T6 DHUWYDEFM
-LFHH9VLFS AVYBFLUW3
WJS6S316H 4CL6MPSIL
193KOUWH7U -K6K4CA6Z
EBWI1G8WH 5G1QOSE29
EGK56TJ9W 5EYG6QWJ0
-19G7RZLBRO DJ5U315I6
10BXYU6JM7 -4LK45WX08
193WV59ECP -D9UU4UNG
193WV59917 -D9UU0T7I
F65P3GZVZ 6CNO3ZQ6S
EBM3OXFZF 5FABOTF6V
1900Q2BWJH -WXD92Y4N
1900LL3OHC -WJZ86RAZ
FQL4N17FP 72X4148T6
P2SXWNIHR 8OCHI29K
WJX0FUQIV 4CEJTU8D7
WJX0OFQF1 4CEJRZ0TF
F2NPWXPIG 6DG6WAQLA
-242E7RNNL 9TVI970YZ
WVJ9SQW6G 4IKMRG2HZ
FLO26XNG6 73ID4MT19
WJRWQ0WLE 4CLKSZ36Q
-BMVIA2Q3U 9PAPC89N4
193V2SH15U -J6E9JUQI
-L269SSW9O AUDY04GDH
-2RT4CVO6P 9WEQ9LHXJ
10BUYBGERR -4LTPNDYAC
EBM4ENY0U 5FAEIKZO9
EBM4JXB3E 5FAEHCQV3
F64VTUIM8 6CN1TJ4YH
WSRJGU2NI 4R45FKKAO
18ZVZZTU40 -WUC0D359
18ZW0040SO -WUBZQCBH
WOFUDW5UT 4K2BN1TRI
18RBIJQ0YN -1AONMEIVQ
18RBIJPIN5 -1AONMF62A
F2NPLODJ8 6DG6FA139
WJRX8NRKS 4CLK2T425
-BM9NQZB1N 9P7WOQIDP
-BM9NR9ZXT 9P7WORVMW
-4DRR1X3GE 8QY0DU474
10BY2U5RBM -4LJS2O484
WVLCH0VK1 4IL760MZS
10BUXQ11ZD -4LTQ0EHNH
WXDL898K7 4QC1L3O2N
EFQJ0UIZD 5EBMWSQVC
EFQJANAKR 5EBMUHVQZ
EFT7YU3I5 5EDNF3257
-LZBYR7T4L BQUC0EWBB
WHKQZ9H2E 4CWUDW13N
1900LL1VO4 -WJZ95C5G
1900ME8S6W -WJWF159F
EBM3DI96Q 5FABRIBTF
EBM3MM34F 5FABPDQ9J
-BK8M2SWLE 9OZCW4ZDF
WTUPJITHB 4A8874NZC
WU40TRU0W 4AC5OXL9O
P2GNLQD82 7W6RZJFM
WJS72679Z 4CL69NK3U
12DJCZ5QF4 38CYFMV3F
SOEOC6VHP -6C46H2HP3
WVKV76V0Q 4IL2D72P0
18WD5J1QPK -13HN3XF7P
WXDQHQJ3S 4QC2EWWG8
F2NXMG4BV 6DGWNFXZO
SOENQ552D -6C46LBKC0
SOEOAJUVV -6C46HDO0G
EBVXRGIRS 5G0C16VGO
-1F96CUSBD -7DUE4KRZ0
WJRWHNLBP 4CLKVHAER
EBM4MY3AS 5FAEHJOW6
-2643OI1X0 9U1MFPB68
SOECQT9G4 -6C4D2TMGW
19111ZW82K -VC6JNV9X
-LZJFAVFJN BR9UIROK0
WJXJNXJAB 4CDUD23PQ
WTUPWKP65 4A88D4VAA
WWP9LLRD0 4Q9AOE061
1900LKOK0U -WJZAT2QD
WTTZC4GSO 4A7XGDV0S
WOFTX78EC 4K2BYPDGH
WU3HTGIV8 4ABXMM4LN
OOUZ6YBTA -GS975X0T
OOUZ79X24 -GS96QYZB
WXDL8175U 4QC1L9W5Z
SOEC5A4RC -6C4D6MPFM
193XSALH75 -EDG0PT8M
193XSALECT -EDG0HD33
193ET8GQHS -M8SSL2MF
EBMZ8OJDY 5FCT0YP2H
193KPMVQCF -K6HEZLFG
-2RYJAOCC8 9WFG67YS8
EBM3AGM0M 5FABP8EPA
WJXFH8NLA 4CDZWQ6HB
WJX946YUR 4CE86JDVR
WJX9CTMRU 4CE84NT7Y
WJXJM7RSA 4CDUDGSOQ
1900LK3UH3 -WJZBNRJL
1900LKZ589 -WJZ9OQT9
EGK816DAW 5EYIDOE6C
EGK8785OH 5EYIC99OR
WJX0MMLTY 4CEJJUDVB
-19GCP2C9II DI1LVUHLE
EBM3Y89XA 5FADE7EGQ
WVJM10D2T 4IKQ46566
WVJM4GI79 4IKQ3FXY5
-LLEDQUAI1 BOTD9GMIQ
WOFM4H7W0 4K2JBZLB4
-19FUPTDWTT DJ6HNFYWI
10BUXVP1RT -4LTPYYRIY
WW69BL71Y 49PSHGSO2
-19FHUDYTAO DHUWYB3IA
EBVXQCF1E 5G0C1F601
WJRX781RE 4CLK3C166
WU3ZT7XTH 4AC5EA1PL
WOFU8X1E9 4K2BNUL7T
WOFUDP8DM 4K2BMUJBX
WW5K73SG0 49PCV0V3K
SAJFZPI88 -6ES1T7N3S
WS8W5ZVHU 4RG78MRAV
2Q6UTIW4J -6QV0EDY1T
WHL13GLY1 4CW7PKR5K
EBMAH74LV 5FAVSS2YK
18X0ZWLSEC -12DT3T8NX
FQLM3FFJL 72XJVMM77
SAJG14ZAH -6ES1SV3QF
SAJGIDL4X -6ES1PKQYI
193VKDK7KQ -LFK16RLU
1900Q22DGH -WXDA4T88
EBM486OCW 5FADBUV2I
EBM3XGWW7 5FADECZW5
WTTSVIASP 4A7URJXE6
F64VHKMAW 6CN1QZTMS
-3ZQ9IF7FU 8OXTC68LE
EBWI2UCFL 5G1QOESWC
F65OCMN1X 6CNNKB9ZI
WU40RP3C4 4AC5TEGO4
18W7RQUEUT -140AKKXQR
F2ORMEG3D 6DJL670RF
12DJE5E6L7 38D1QDI5K
F64VRNDZD 6CN1YJRMX
WTTZE0AC5 4A7XFYWD2
EFT6RFARS 5EDMIWTRZ
SAJQQ2PNP -6ES5YA3T7
F2NPM10DZ 6DG5TYHD1
1900ME9AY5 -WJWFV2YU
4ATK7B7UO 8C9MPOLP3
193V2SILAL -J6E95LFB
-1KL55DVMA 9RHJCUMDX
EFQIYZ68L 5EBMW9Z9D
-L343DGXOA AVJXM2A77
EGK7YDFP0 5EYIEC23Y
-L3439MECG AVJXD3IR0
WU3IAJJSB 4ABXTSTNK
-LFZW5YI8D AX0JV90N6
-BM9NQW1FV 9P7WOQ3AV
X9ENWVJGJ 4LSQMGIQQ
EGIOQQV74 5EXAS4IV4
WVKVHH78R 4IL2FWSJ1
WVKVDA5VR 4IL2GSNR6
WJX0VL4Z5 4CEJIAI9N
KLK3F041X -3P24SGVBJ
EGIOZN0JL 5EXAPXR09
EGIORGHNG 5EXARUWF6
FPH9LL4EY 7B9N14VSB
WOFLVQPAF 4K2JJI6YH
WOFLRYFKL 4K2JKAQ0L
WVJLZTRRZ 4IKQ4FBH2
WJXJDFKPS 4CDUQR5VA
-20PPI4AAQ 9T7WROGQY
-L335LYUK1 AVIRTRSIJ
F64W2D0CK 6CN2626MA
-19FHUC7MTJ DHUWSMC1D
-19FHUCF81J DHUWSNW9L
SAJJI5Y9I -6ES36J902
SOECQJ5RB -6C4D2VL3O
SRVPFS9M4 -6H2NTWF9F
SRVPD7ZOY -6H2NUDJVI
WTUADEWVE 4A81YRPSZ
WHL1CO38V 4CW744ZR6
EFT7V6V0J 5EDNCJJEU
EGK6LEXQO 5EYHCB235
WJXJ2NPZM 4CDUT3IBX
WJXJ2VPOF 4CDV1B7AN
F2ORF8YMS 6DJKJW45N
-319J42FBJ 9XD3T9GW4
-319J4XN4F 9XD3TCS20
29 14 0
X1FB4GJP2 4NL6K63F5
-L4962SEJE AVOPMAMPZ
-L4963XP40 AVOPMFEVX
-L3B31JT2K AUJX2YVWN
-L493Z7AO2 AVON4CR6T
-L4940OAK1 AVON4IW5A
-LEUXGV0RK AWVSG3M8Z
-13800YJA6 -ALYOZCW69
-LEDV5TZ56 AVTRQ3CC1
-LEDV287S0 AVTRPOG0H
KP1C6KQQ -AFAD6JH2W
-4WDFRKJKR 8TL0JS3PL
X0IG6PHSQ 4NSIBN4I7
-LEUXGNIGZ AWVSE14KI
-L3BV7ABMO AUKUUQRL1
-L3BV58WTM AUKUUIB9E
F0VW6NFBK 6DUZQYLSA
-L3A9CTVSE AUIXD6MXB
-L3A9ASJN2 AUIXCY6Y5
-1WDJSCWBJ 9SK6S7GII
-L39WTR7CW AUIIBTMD5
-L39WSTVAY AUIIBPS73
-LEUXFHNIE AWVSEXJUR
J7IZ1EZB -ADHGV0B2G
-19I56XXYR -AL0CRAXD2
-Z2GPT4NXG CDBH4UNAJ
-LEDFN8OLF AVSTGXV9T
-LLJKQVP6E BQ1CKBMY6
-LEUXWSHO1 AWVTKXMN9
-LEUXZ025U AWVTL6THR
-2WNQA7N0I 9WMJKQXKJ
WNREMPXFA 4QLZ33RZY
AU80ZFALL 7HGK8SLCM
-LEUXYRUSK AWVTMCVDP
-LEVFKOWXV AWWXB0RG5
-LEVFMKEA7 AWWXB8K21
WNPDPOTS8 4K8M681YK
X1FB9FXNI 4NL6NGLTT
X1FB3XLHN 4NL6K2SRU
-L495QRT86 AVOP7VMYE
WMU8D0HE5 4QT8LL0T7
-LED8Y79KQ AVSETORW6
-LED8ZCEHS AVSETTHWE
OXS2BLDS4 -5W10ET3T
-3AZFIH8BP 8LCGNBNCU
13 26 0
-GI6T2ZYY0 -C6U0F9Z4P
N2KLLUCA4 69RX25TWF
-VSIZEP0RI C2GI27W41
N2KONS4SF 69RWKTRMU
11DIJOA42A 3GU21N93M
N807C5O49 6KMIY3EE6
DQ47H0O2N 7VS4L7SXY
N75X07OE0 6IXVB0F2F
N75UQTPF8 6IXVO0N9N
14IXEK4HQU 225G79WG7
14IXFJ1PFY 225FSRPD4
-11VD5WQ9FR CNUHAQKZ2
YF2MHQOPT 4GSMOCQKA
N2KGJGZRG 69RLQSQ48
-W1NJCRLMZ CLRLKJ3GH
YF28UYMLY 4GSQ64I7J
-VRRASAQ0C C0UJ5ZZXM
LWX6WR8UD -7MWT9KUQM
-W1MHZF3XY CLPUKILQ2
-W1MOTV6J0 CLPV49E7N
-GJ4LHLDXQ -C5UXVD4JE
N6OV5NEKR 6HZWKTIXP
14IXJ4HZE8 225Q2UFTA
14IXHXWWPY 225QKJ6TE
12DN07PLF3 -4AXKB710S
12DN0KRJ33 -4AXILGPJC
12DMZEM32K -4AXIXN10B
-GI6X0Z4X7 -C6U2166MW
-GI6RHOTRY -C6U1I4LDA
-GJ4LNGXMV -C5UWHCXKA
-VRS7E2UCC C0W6EJ83E
-11W1SRQKW6 CQANRS1H1
-W1LZPG15G CLOO73NZ4
DX6WJ2QKC -8PDSTBGON
-W0G9RTCR8 CJ849NUHQ
18 26 0
-V9QCSS2LJ -DIJ1KNIG1
-C2RM1KNUI 9RCHXTGSY
-LVRFB3CCK BPQCHQTVH
D5IEKIE7J 80ZP6GGVQ
D5IEF18CF 80ZP76BQ7
-E7X0U9FTY A1W83PIC1
UEC6AIG8C 57O3CUYO4
MB1FHISAF 6N2N56TJQ
TUW2CQNT6 -69PIRNEJK
BXQCPC89B -91W9QU0SZ
SXYUGY4G3 5LOJ4YES4
-LW74MGCX2 BQZIKXXPM
GHI7S237I 77LR8JKLX
-T5HDSIBX8 BQSGLEYID
-V9QCD9J1F -DIJ2PADPL
-E6XA72YA5 A0VYBOT5V
87E9E3UJP 8NHM1H9PV
XCGE3AWWV 4PYW8RKVD
EJBK8H4IA 7UEYSUCBY
-IJOORO5CO BG6E47KM3
15MUVWL8BO -374IOACTY
-LW71COWSC BQZ8A1LK1
-S8G0J55FG BOIPG9B53
-LVRFEAZKU BPQCO7U86
30 26 0
G0UCFN66K 7N36N6IZ3
G0UCKZ61A 7N36MG3U0
-Z3NMBSXNF CDGCL6FEN
FZXCZLK9Y 79WI58NKG
714GWDD6 -AF2SUO6HV
FYA0JI64I 7NHXCUTVM
EGUZ95FC4 5E21HFJDA
SF21D5KW3 HHXM213M
WZ0UL0ZPU 4SVI79157
G0R2HOWLD 7MPITLWUB
S649HWXL7 -6L2ONI61X
S649A56FU -6L2OOX5VI
G0UYIM3QG 7N5H95IX2
WQGRFIUHU 4Q22DQ3BD
15E1BTIAM3 -2T5M01SFH
WZYA821XC 4NX6PTN4A
WZYA7KTU0 4NX6PXH6V
G0UVJCVT4 7N55OIA5K
G0UVDUJII 7N55P9KLB
NLH2F655D 29K44ZF4X
WTU3JQQBB 4TF7G6RC0
G0UL4W32V 7N42YSHQN
G45QJJ870 7MP6MA3BV
G45BRJWCO 7MOULV75L
G45BWHE2N 7MOUL6QKT
FPW5GY91N 7B7AP1H3A
-STV8JXEV -AIXDCTPBJ
109YUDLQS8 -4VAXM1HMN
109YUDYMY4 -4VAXLY8JE
-YMZ685SE2 CBQ0JWW3M
NLYAHZ9D6 2AMDQ2TUQ
SF7SK5BSK HZ2TC43I
-Z4YGKXYJA CFERRLATO
-Z4YGDZE38 CFERQU8EE
FNVL8VPGT 7BGOXZ33C
-O4IQXSPV5 -CVK2ROWF6
X2A1V5952 4P9GESBXM
X2A1VG840 4P9GEPXA1
76IKLNTS -AF20EG013
-Z5OACMOKC CDNFW0BTG
-Z5OA800H1 CDNFVIYBI
-YL0JB97GN CBKOZNG7U
-YL0J7VAO0 CBKOZAPB4
G0SF8813Q 7MVIRW9N4
WLVQJUB6K 4R0SC0UED
WLVQJLA13 4R0SC2TIN
G0UYJEXXI 7N5H91K5D
EAHDQWA8H 5FJTYNF9K
10DPNL7GZ4 -4L283Q2MV
10DPNK5JVA -4L2840K4S
-ZD7HVAK5N CV67RELTI
EAHDQJ9YZ 5FJTW9OUF
G45BR1LJ6 7MOUHTCUD
G45BOBE0F 7MOUI6W2U
-ZDTPZ39FV CSEWLG7ZY
STMRG5XB8 -6B460R4PP
NLWULHOOE 2AJ6HNWEM
G0UWP9285 7N5A4PE3S
G0UWMC2AD 7N5A53U6Q
-SMIQ2XWQ -AIWV8P58J
NNKE8V5B4 29LY25X4F
NLYCBXBYU 2AMHSOYZX
WZ0UQHY1X 4SVI6HGLE
WZ0UKGISZ 4SVI7RZIV
WQGWH1R4T 4Q1XDCOR5
G0UYTY310 7N5I1BAOU
G0UYRJQXL 7N5I1N6BV
G0UJRLCPK 7N3Y8JNEI
105TD467D7 -4W45HH594
105TD5I8VG -4W45H52XV
105TDA5CNW -4W454IGTC
105TD99GHQ -4W454QH54
G0UJQFEWN 7N3Y8R8NQ
G44597LC8 7MNW68HXF
WQQVRNDWM 4U2PBQAQP
WQQVPWU6C 4U2PC3L08
-Z3MCRBIKE CDINXUCS0
-Z4YHF039X CFEPZ7V33
X4AFHW4T8 4OTLMOVBX
X4AFHS3O8 4OTLMPR92
G0R1CL3QQ 7MPE3NZWN
G445AXGUV 7MNW5ZP1B
SF6Z7N9Z7 PJDS6AWG
G435Q6BEJ 7MN3F3ENO
G435VGCC8 7MN3ED7S7
70Z924TJ -AF2TM4CYJ
714FNF5E -AF2SUTAON
X2A1F6Q5R 4P9G43IRT
X0R3GHF38 4PLGCBNZX
WSO1633HJ 4U8AFVOH3
WXUVGUE7G 4OFA1445K
X1ATCFNOB 4SBPSUB26
X2DFGMFJQ 4NDKDL72F
X2DFGRZ7N 4NDKDJYGR
G0UL2D6BK 7N42ZVWYK
G0UL3V485 7N42ZOHQY
-XXQ2987X -AJPMC5RH1
10A295YB3J -4V1MF7YTJ
10A296KNJR -4V1MF2BGN
G445AKC8L 7MNW5B68P
STAUCA59B -6BDFVKTVS
STAULDL3G -6BDFTTC4K
WXUVOKXL1 4OFA3NIHT
X18VVP1BE 4SAT0EZV1
G3NRLP3KD 7MAYWTVF3
G3NRIE7AN 7MAYXA99E
KMZASRNLC -3OO4ADM8C
-YMZPUSR1C CDGWXEODR
-YMZPOBAQI CDGWWPHY1
105R73O7C2 -4W9SUZ70R
-YMY4BVZEE CBP3B6ZMP
FYA0J3GOQ 7NHXCWUMU
109M528DO5 -4M7686DPF
109M53D41Z -4M767V7CE
-YKXULCTKE CBI0OUD2D
FPK2WYF0P 72VBPFCKK
-YKY82KRTZ CBIE4HRH6
-ZA16I5XW5 CG0503VDJ
EG52JC6WG 5F0JBOLA6
WQC4P3MZ3 4UNPIEHHW
G3UOA9G2P 7MGC31A8R
ECA4GC9IY 5FYL0TQMB
-YPFM7TSB6 CDQEAIU23
WZYA7XLSH 4NX6PPYJ5
WZYA7CC6G 4NX6PUP07
X29ZWAF7P 4P9F4JWGA
G45GLT340 7MOYFS81T
FJB132MR9 73M7ZF8D8
109YUD2BI4 -4VAXMTLNO
109YUDZBME -4VAXML9XY
G3NRHLZ8Q 7MAYXGTEN
WNB71L2KZ 4SIM7155B
WNB71VLHS 4SIM6YVHP
WXUNDW0Z1 4OF7QX5AU
-LXUZMRC10 BP1SNYSBG
SF7WDLYPM HZE7149A
12ALR1MIXM 38V28NLLZ
NLEOF4E8Z 29ESVTB0A
G0SFARWBZ 7MVIRFUM6
10A28CSCGE -4V1OOJKFL
10A28C16QS -4V1OOQFLD
G0UVHZUKW 7N55P4YH4
G0UVFFUX8 7N55PHM4M
SF1ZIGMS7 HHS38J96
EAHDQTTCZ 5FJTW73LB
EAHDPI4I6 5FJTWI85P
L4RFWUCHR -2L8H14WWJ
-YKLV8JO8O CD990AYPR
15AJBGAN28 -2UVPCDG30
X1VNGTRE9 4NHJA1JNU
X1VNHBJ53 4NHJ9XKUG
-Z3NVAEOGN CDFW1T2JC
WQIOWJ48C 4Q05XST7I
WQIOXHVCV 4Q05XL5YH
G435OVGFI 7MN3F9NRU
G0UYPF76C 7N5I1Z0A8
S57K45OMA -6FSHI63O7
G45QKE0SA 7MP6M4G3C
FSP85ZTZU 72HPNM0TN
X1VNHHV1E 4NHJAH8E4
SF7WFVHAD HZEDMKQL
105XG4KH7G -4VTI9GTCK
105XG5OD18 -4VTI96SCC
X0VKT8PNE 4S4QEU6ML
X0VKW9D3L 4S4QE6UV9
-YN00ZON4B CBQRIAKM8
-Z2IX37KXY CF5BDIKRC
G0UZ4LO5W 7N5JC909W
FSPKHC6SK 72I31TAE6
G435RBHVK 7MN3F07OA
G435UGF0P 7MN3EKNDS
G45QIJW9E 7MP6MF6HO
WSO146K7T 4U8AIN9UQ
OW0UJY15C -675KX0BW
G0UCLP9C8 7N36MCM1U
15AD9YR22U -2VCIEW0HO
X1E14IF58 4SD91LXQC
X1E165NLJ 4SD919860
105TC6N0JK -4W47Z9BNQ
105TC5YKAT -4W47ZFGPJ
G0UYQNTBL 7N5I1TJHF
109YXMEHZ9 -4VAOQ5Q7V
109YXNMCCR -4VAOPUO1J
OW1PDPNPM -657CEFS6
X1DYL0STS 4SD7S2MJA
X1DYI4DKS 4SD7SP162
G0SFCE54C 7MVIRCIG6
G0UYPTJAR 7N5I1VQEA
OWS1RJX1C -7DBQ3KIF
G3UO9BSVJ 7MGBYBX0O
-YMZ5U1AKA CBQ07GWN0
G45QAKWJT 7MP6BBKVR
WTALPR1MU 4TR3LVA06
FSP86G66O 72HPNPGVO
-YMY4ZS4SP CBP3VW19O
FMGQJ0AQY 738OOIYX6
G435QR256 7MN3GFD5Y
FNBSQTH0Z 7BJ94C1QU
G0S7ZIH3H 7MUO5DXPI
FWYYOCMGJ 7L1SHBQZ4
G436IU7PW 7MN40WIIT
WTULNWT7I 4TEXKDVRE
109MAODGT1 -4M6RMCVH9
109MANG4GT -4M6RMM0V1
-YL0I2HAJ6 CBKNTYHGM
-YL0I5KELJ CBKNUA3PX
G44075FA4 7MNRXGIBR
10DM2QA3XK -4LC1655EF
G0UWL84TC 7N5A59BYV
G0UWQCZRN 7N5A4JWBB
WXUND8PST 4OF7R225Y
FPW5IXCR1 7B7ASAE9C
FPW5JIZLJ 7B7AS7LCE
G0UZ15AHM 7N5J0J301
FXDPGX6D1 7A8IAUZAW
NLEOENF8B 29ESVBUBH
WSO13S5E6 4U8AIX44H
OVVWWG5ZK -6GKM2KGW
FYA0L2NB9 7NHXGI0BC
NMYL13VOR 28F2O30EK
EAHDZYKCM 5FJUFGZSI
EAHDZOT06 5FJUFJ9RK
SWZJTWFJ8 -6AG9X78V6
NLYBS19K8 2AMGK5VSZ
SF7WFV4WT HZEDGT8O
-19EN0CF72S DIQGHCYIC
EHLG02Q0G 5EPOS79SQ
EHLFZDQVA 5EPOSD55H
-Z2IYIHC7E CF59NQMPG
G0R1CZ9RC 7MPE47SG8
-SU0K42QE -AIXDPWUE8
-YPI3T21U9 CDS9TURW9
EGUZ8JPML 5E21H8JUN
X1VNH7DQ7 4NHJ9YHHP
X1VNGXV7T 4NHJA0LYC
G3TQ5FTIN 7MFLAK4JS
WQK38SKBU 4UC0NB3AN
WQK3C71PF 4UC0ML3R9
NNKCUULQL 29LVC92YS
NNKBH8IGF 29LSKXQY6
WRQNWH4KW 4PQHD3HKC
SFDD6FHW3 L7CTSOWG
SFDD6FAQG L7CT7XN1
X1PBCOZL7 4PE1PFWZ7
FIMLXOAAC 73P4OJXFH
G436HM23I 7MN4117HW
25 26 0
-WLBVRJ2G8 -DMTSPZYFI
SFD3KUNOZ MG96A5ZO
-W0UUES67Y -DKXHYG1YJ
-WLDFKI4NZ -DMPFS0NZQ
-W0SVKQLUK -DL2YTUA29
-W0SVJSSA7 -DL2YTRG53
-279GPLNNL 9S4PV6AOH
-WLDFKN2MI -DMPFRZEZR
-WLBW4PTV9 -DMTRQ839P
-YPNGGY383 CBZB3D247
-MQOEJXHHG -CRRI0W9UJ
-AGR5M49KU 9JW06M7G7
-Z0YXZ5I7N CD5V8QJV6
-BO50V1OLB 9PHBSY12T
-WLBV5CBG0 -DMTU96886
-3L6M6ZMB4 8M1FJSCJ4
-UT1TY15X1 BYMCICCWU
-OD9L80UR6 -CX23S0HUT
SFD2FCGWI MG5RUSNV
-WQQ90C80Y -DN6G54J06
-WQQ92CHGG -DN6G5AYOK
-BO3V8O312 9PGDLQBUV
-W0UUEF488 -DKXHYDX8B
-W0UUDI9RH -DKXHYB111
AU8ASY5AE 7HJZTSQU7
-3PSR4C3SQ -7PUMIEH8M
-W53QUDMUS -DLAZRFSMG
-W53QVZ8VI -DLAZRKVWO
-JEOMIZIIX -9P09XUBS3
-3M9V0YFSD 8M93C5CM2
192BKF7UXE -NFJP4RY8
-2DR0FCQ5P 8GIONQRQK
-JAQ7C5NQT -9OKI2X211
-WLDFRPBV1 -DMPEXYRAE
-Z0Y8KFFBO CD6IVHU34
-WLBW1AJRI -DMTRQN9ZZ
-YPNFZA6PH CBZB8EW33
-2NAUZQVMF 9URIP4XPO
-BO3V8Z4QI 9PGDM5NUC
-OD6K8QYPB -CWCU1H735
-WLBW1G21U -DMTRQM395
SFD4JVOUJ MGC1JT33
-3L7MK2J33 8M1MLNVY3
-3LTGSHG3A 8M5VPIFMN
SFD54O9XU MGDT8U2K
-3LECRA6GK 8M2XNOTDL
1VSJTCCJ7 -6VP51BK3W
Y7I1V30HS 486Y9CYON
Y7I22BY43 486Y7QP85
1264IZRODN 3AW582W2R
-3KI0TYXND 8MR1KUH2Y
-Z0W7VXNY2 CD8F6M6AX
-Z0W8J73WG CD8F91LIV
-14JBRKXNXB D3V15GULY
-3M9GHD45V 8M90H92B4
-BK54TJD9E 9OYWUS543
-ARNYT1WKN 9LA54HHNW
-J42YGVTBB -9NSMJR8ZX
-WLDFJUMLH -DMPFRYMUF
-BPT5358MZ 9PP0I5COD
-14IRQVQM2J D1X3YDF1O
-BHZKP0XVN 9OOZ4D1VY
-Z0XB8HHVR CD7F27IMF
-Z0XAHHTOB CD7EZE44J
-BPRZPB5SW 9PO2C4VD9
-ARP8SFOV3 9LB3QN8KW
-WLDGD6BML -DMPD9CGIP
SFD555KYH MGDTL0X8
-J0UQCT422 -9NG51ZXFN
-Z0Y89NBIV CD6J4JHKI
-J1PEHHVKP -9NIVP5CTC
-IKBSGAIM8 -9LK2F6WON
-BPRZNNMCY 9PO2BJDDR
-2P201694N 9U1BDD0RZ
-2W2FAF6TZ 9WKAE4JPI
-OD6JMQ05F -CWCOMOYYF
190L1EVTRO -TGXHNBTY
SFD2EIO3C MG5O7OF5
22 14 0
WDK36HK05 4ULW6Z3XZ
1215DZ49U1 3AUE5SG4A
118ZSEAPHU 3F453Y8V1
-IOGER177X -9M0ZS67Z1
-TG7KZZ3ZM -DCRVNZXQT
PMSIHWIXL 64M3VUX5N
JK90I41DV 6L18DI97D
ALU7NS3BB 8BD96665C
RUL44UVEI 5QKN8OM73
JRAWG54G5 6QF9KAW4B
1458V7UOTE -3CVDU4XY3
A3HQE5ETP -5YNNEDY68
A3HQ8FBRR -5YNNFEOGR
A3HQG9AOZ -5YNNE0LUJ
61FW17SYL -9Q9TEYWS1
-WH5TW6S91 C549OJKWZ
BE4FEM54P -5Q6SWTOH1
-ADLEZ3M5M ANBXX5UTY
K5RLRPQSF 6OCN6V7MN
LPNTAQLEG 6RJWIUO5H
AMSKZRJI9 -5V6RLC3MJ
M4B6DL30F 4BFZNJWP4
R3VOACWEO 5VDC7EDXD
A3HQ3U2TH -5YNNP3CRU
RUL328M8U 5QKKJJD1A
AX8IR2YVP -941IS9SUC
-TG7KT6FL8 -DCRVPRIIT
NGLBOTBVC 2DWG572QG
MW6D67SC9 49IPZFATQ
A3HPTH6GT -5YNNQXWQ1
69LWZFOBQ -9P9TJ76DR
ESXOAJWK0 -527ENVPOS
M3IEVD1TE 6PE54PE3N
NOO2L5DW9 3ZKF6Z83K
ZJ7PWB9EY 3X7DI9FG4
BKH6NJOA6 -5P0E573JW
1458VGOL1K -3CVDQMR6T
1299V7SXLP -40ZQO2E46
BKH6Y18Q0 -5P0DSX645
M1BOONDH4 4CEFUPZ51
9OIE0XERG -99UGG8TU7
D7ZY228D1 -5DNPCRH6M
DUPDNLVRO -595X877N6
DUPDMZM1V -595X8BO0U
ORJ283Z9P 69W1IHN4X
-WH5TQ4HP2 C549MMUUG
-WH5TKIC4F C549M11JP
-UGS51Z7BG BXAF8KPGZ
-C4POI4V6P 9RL2NNGD4
Z29B1V6FL 416WXXC1B
-5A92NJ2LA 8UQ4JCCHW
NGLBOERCE 2DWG6RR7R
NX7R66WUM 3OQ3WASMX
-JUINV7ZSC -9QT1RIIQD
A3HQDOYM7 -5YNNEGXDP
A3HQ8VNKK -5YNNFBTD0
WDK363TRL 4ULSZHMF6
B59S1LF1D -92ZKP8HZ4
QYFF4JW1G 5WC5CBVBS
AJK9D1I0D -95TT14R5Q
-VOQOMT9OP C21USUTAR
-GE54C13FB -C5XDO0Y9D
YZYBLZLI8 41Q561BB8
YZYBMPWWG 41Q55V83C
13JUHCTM98 -3L1MPWM9Z
JU82MQTVB 71SYD8JBE
JRXAGL7QQ 6JYT206I6
NOOBV5D4P 3ZKYGPG2U
C695LP4WQ -5KXGFHC1C
CC577ZEXE -5JT18OF6E
-U6UTR2QTD BW7LWS1KM
A3HPX6HX7 -5YNNOMIUJ
LM7ZGI6BJ 6S33DQ5YB
K1R3YO0BK 70OGPFEUB
61FW3T0LV -9Q9TN0PDV
NH015FF3V 3USOH667G
19371I63JM -MI6EYBGE
-IWKIRZQRP -9MYJ3VW9M
-6ZLH7QZKS -B8L9YIDRZ
ZWV24766F 3TY4P7WGR
IV1A9XRJ4 6OHO674GT
18MRTOZG36 -1G7NFSBFW
E8C0YF5UC -56F3SHH4L
13JUHM3JA5 -3L1LY94BI
CZD3X4KFN -5FCHCRF9R
11H0YXACNR 3FXRGOAVT
SLPMTWUJJ 5LL5KQP2W
-IOGVNBJGJ -9M0FJT4TL
PMSJOT5T8 64M6HYENA
A3HPV4DDG -5YNNQD7F7
-D2DOGCUX6 9VU4R1GBZ
P09GWJ4HT 38L6V5SBQ
-ADLGDT969 ANBYRQXIQ
M7HRGW5GK 4HK8TO8UQ
-UIOD4XPAG BXHQZXKNR
-UXHS6E1TZ BZ3LQ4KAT
-DTBJ4DSXO 9Z7LZ2ILK
TCMA6SJ0N 5GIR5CMQR
PMSJNNV3V 64M6HB3P8
-CJJB3UWZ9 9TGR296MK
-4D7T60RP7 A25P7KWXS
WG25XQ9HJ -5QTCK8QA8
WG25VSCLK -5QTCKNFG0
TW4PHPIOO 5CRP8SGIN
BHLVYFNUT -91D2FNZKZ
KXPAMEBA6 6KAEJG990
KXPANA1PJ 6KAEJBLJD
M7I8GPD2K 4HL5JABHH
-C4POKEKLJ 9RL2R0B77
YXKRN2KG4 429WU2RZZ
9ZDH0FFPN -98G2BHC7G
R3QMY7PF3 -162Y2DSXP
YXKRJ3MCU 429WO5NFY
IJ0WY6U10 6WN83DF26
M3IG78NPA 6PE7NKB3I
CRWZTEKOW 7EN0FI145
-VWFKSLPNI C2VOZQQRQ
YX8ZM7M4J 42CMB6VYK
-WOL8S7CBI -DN30TZ6CU
EAWZORPEH -55W93TTMZ
-WOM8SQJ9S -DN06P43R5
O4ZVZFPCL 3LP1QS85M
-BNW25RKHV 9PFU4ZS08
13QYOYI3VQ -3IE6BQT0R
AZDD0HAGJ -5SWJFLQ1L
14H2CL4WTZ -382M9ILTT
A2PHN571N -5YSOS2S03
19 26 0
13I92RILNU -3LN3GMRAU
ILIK1BX87 4BOQ1J398
XF0G1WM9F -5J9QTU6S9
ME905SV62 6PK9PNA0M
92WDQM95Y -9CFK7VV7Q
-10NTJK0QBW CYQ047GBU
Q5EC78UBJ 63IGBV48J
XEX2PJ8TA -5JHNBKXBN
-V6BEA0VJR -DI8GB9N1A
-XET5JDPLN COFJZA203
NWBRYBUNH 23NHP8KW2
-XYN3BGTKA C9615I4ZM
PRFFDFLEU 65VZM6QR7
13I92KJG20 -3LN3TD30K
13I92MKAVX -3LN3SMGFV
WJ4CGGT64 -5Q5FR4V2J
-AVGC3PYCD 9LSKMFQU5
-AVGEE3KH0 9LSKX2Z0K
M1JORMSST 33KBLSXQN
18JBD6R84A -1JRV5TBOM
-QEMLZUH4J C50KDMA8A
14EY8OU1FO 2U0YEG1S0
14B051X24X 2VBIF1229
12XQMB80Y8 -3SVOK6CN0
YY4SAKV3G 424ZS57Y0
17HB32T90G -2B9HT0C77
WJ4C9PGAX -5Q5GH21K3
R6SP6DANP 5TIW76ZY7
176O36QLYQ -2HAAL0QZ4
YO1L63SBT 44GBG7USR
14 14 0
-PF5MY5EBY BZTXYA5D1
-PF5KOUFIA BZTXRE7WJ
JE5JUSZ5D 75XWPNX7Z
904PVR5D8 8HNBT3WUG
-T1AQ3G1FK BROH75AOI
-8H0XOR1OV -8D24HC7U8
-I4HGPFGQ3 BESIOW2HY
LNZCEANH1 6A1HWVI03
LNZDS1T9T 6A1HPIR66
-HC6SF373G AEONSAGDH
-HC6W5HWVL AEOO8D8HX
-HC66OAT06 AENWFJP6M
-HC69WWFNW AENWTHT8J
JSNPE627Q -7Y7H36G28
-CLPXKW03W -BRXO0X4TY
JSNLNUKU8 -7Y7MPB5PR
-CKR1VSGW4 -BSPLOQH3W
CF3ZIXH43 846PSG09W
CF41V2GK9 846PHJEI6
BTXRGL1P3 7HK0CM8KW
-8H0S4EDR3 -8D23UB1G8
BTYSSR7UF 7HKZP00PY
-14MSCXDHSM D988MN6RV
CE4DC0REV 833RYUAFN
C2CGKQTD4 7QFD0X5M3
16FGAF9A7C -28H243564
6V5LZBHZ7 6XUMU5N7J
ALDON6U4Q 694K9FDO3
-HC66XJ232 AENWTRA6D
JSGPXL07A -7YKCU734I
C3A36BSZZ 7RF1DVS5U
C39Z8HW1X 7RF1UOMGR
1432QPLSDK -3R7PX3PF8
BTOJNU4R4 7HADDLJSP
-PGDEUSDM6 C23OSFCRS
-8GX3VCTA4 -8D42S7DHL
F0APVST5L -4DSQWH5AY
C39QZ57K1 7REO0CDKJ
-I3QNZCIWC BDTEPMC6K
AYF1HVEML -96GQPZ29G
QG62U7NQD 5Y87E17A6
QG61GNTRB 5Y87MQRZN
IEI7CS00I 5KG5NU0J7
-ECG4A70OY B25SJPB20
BJUWO17J6 774JZS4WZ
CFANYZ8W4 84DVAFQG5
QHK13054G 61H1X62XY
-T0LYILDDT BQ9K22952
1482GMT4QI -3C3D1755Z
CE4AM1BVQ 833SBZRJP
95CB1ZP9N -5MRD9AD07
PB89EHSAY 3CAE8IWZX
C39LXALDR 7REOLZ23A
15S3898KWE 1HEJCVWHT
160A5SZNAW 27CV5Z27X
CEYWJIYJZ 8417K4YI4
-D5SVIQ00T 9W9MAAPXF
-HC6WKJIHT AEOON8EQX
-HC6SN9EOC AEOO6C1FG
CDBWWZLA8 828SXCPXP
JE4PZUE6U 75WGIKV3P
QHCWGM7GM 610DLI9CA
-CKQS07UBL -BSPU45W00
-8GX94TEZJ -8D43I3079
BK42YC8L2 77DZ1C8BC
-T0MECF51O BQAE1QH1G
HQT11P1W7 4JRHBBROP
-CLPR7CUER -BRXS5IURW
-ECG72OCPD B25TVZY72
QHK1TEI04 61H39C00U
-14MSAKDWEM D988GH1YE
-EM2V7FETV A2R1KQTT5
J4VQU8BZI 5DGWINFI7
15 14 0
-RVJ4MD447 -D89A2S8Y5
-1393XAN7XG CSYCMSKVQ
MT2B4WYND 4ALHNEANU
X2YZ0LLXL -5EUJU90AI
K3D7Y3Y2O 6ZBZ572SB
O0MLB7ZRJ -13T4YY283
-URDHVK8BL -DH90YQUV4
J4VQ8KSRM 5DGWB7ID1
-19AAOKDC7D DGVHBKDOI
1DZB8AKN5 7V17W7XQO
-RVJ2XKPT2 -D89EQVR7W
-13CU7QMHU1 D5XJ429PQ
11YRBXEMW8 3DF1H4THE
FQ5DQRI6U -4V7EUWMJD
WZOWNN3WG -5MCX0LF8E
N6S02YQUV -7BIGJ3QP6
WZH9OJ0RU -5MUDNY4DE
-IRUZZAG7R -CDLV5DSFJ
-IR2NS7EXT -CEHUB7DLT
N6RZIPH8F -7BIGMG8X7
55QQNDL9V -9W2K0OIVM
15A3MKAHB7 2IULIMJGQ
1471Z1XY8P 2WTBP8JY9
11RIEC9SGO -46K9MYGLD
11RIF3R7UL -46K9EILX2
NVLAPV9NB 6GNY2R56F
-UBPDB0D4J BWQKP7NVG
YSHAT2H9D -503SNFY69
-B2YIFCK3O 9MQ9QA6PA
-CKJCTHPB6 AVH55VI76
-ELZYL5EJM -C0996IWRL
-IRV1KVQLB -CDLPP4E6H
1471YKII4L 2WTCAKRUV
JU3A318CT 6JII5MLBV
5AAKWGFSX -9TKJNB0OS
4U1YH98NV 90NUFTV7U
O0MIYTXO8 -13T6ZWH3B
1389RGWSG3 -3P7VDH4L7
N4ZUF3K8Y -7FLU7GVHF
-CJZBE75S8 AUZC7KQQ3
146TEXTAAI 2W3IPK0N0
JU6FEVAY7 6JNUPCIKY
JU682PUBN 6JNI2Y1XW
KDALT7LT8 -2V9EBASN0
-EME5WKIB8 -BZW20OMZX
-B4B7ZQXS7 9NS7FKDHD
10RJJSNF6M 3MDX4UD8S
AGV5M8IWI -5W9DBOJVV
10SWYW68M2 3PZ1K3XMJ
10SWYAS1A2 3PZ1Q4IAE
-ELZK8DVA6 -C09LWEL1U
K4WZHTS05 71ZQGZOHT
X2Z0JN8AE -5EUJHLY71
N6RW2WM8I -7BINVNKTQ
F89QBJ9UX -8J11KMJMV
-RVPJA2Q37 -D7REQUROZ
YOVQ7RRQ9 -5949T3T9K
B4YPOLK7H -58HB0X0BF
J4XJ2P77A 5DJV1ERR1
11YRIKNKY4 3DFMFOZ7Q
10RJO6WGSW 3ME78DV13
F5VJVBNQ5 -8MDF8M6XF
133IDUT8AO -43915GSZ5
-19AYG18D6L DJB2AVJWG
J4XI042MH 5DJUYILJ7
X2V1FPD70 -5F3ML995U
7DPH92YHR 8PR8I0YU0
IK5WL3M7S -3FSMXHXF9
-CIPO2RFZZ ATULGTYRL
-139ZWI04OQ CW1HCQHL9
-1394HYUFC3 CT0CTKUGW
4Y0HIYPWC 7ARFMLWEW
KUF776DQ8 -7OWEZKC9X
186CQPQ2RP ZYQ8EOJR
-UAZLJLWR4 BV8CP8ITW
7CIS4PQ9G 8OYDWSRGB
121CLRFIII 3KLLXJQEL
KUF63JIKK -7OWF09X0N
-URHQ3FJWH -DGXI2W8P6
PEV5VBRHV -22IGWS29Z
M5M9505ZQ 30NAWH26N
NVT23UJ6C 6H3ZSR9LR
WZH7P0UTN -5MUFUMX2U
7DPGKIJ90 8PR8KVOHP
-5Z2PJIOI7 -B3J6655C9
SAVSBFJY9 56ZDWPEQE
LKCQ9TEPA 4OTEIA2C7
LKCPKZB7J 4OTEPTSFT
-IRV7ZTII5 -CDLMM9QLY
-QJ7V5JB1T C5EQIOJEO
146TE6L7XN 2W3IZOOXT
-UAZKALEXU BV8CMYCC0
J4WZR6LIL 5DJ0OBSJA
N4ZRHBDFO -7FLZFM28Y
14RFCFVCGK 1YJOLWFY1
3B9WT6BXC -A1VEZ23ZP
-HH541G1VP -C94X09WA6
30 14 0
-Z3NM8992I CDGCKT42D
WZ0UO3OKQ 4SVI6LCFQ
G0UYND94A 7N5H8HZ6G
-18JBKNKZ96 DDMJLCUIB
-STV1FJDC -AIXDC0V57
-Z4606DZ23 CRQO8QZZ9
-STV0W2PT -AIXDBYNZQ
-SQ6MWB2P -AIX4A4AA0
G0UZ4K979 7N5J025XY
G0UYMKEWW 7N5H8LY3M
G0UJVBASH 7N3Y817V9
70Z2WLXT -AF2TMTKSJ
G45HB8WWD 7MOZ3Y7NL
-Z4648PXEP CRQMGEVXS
-YMY4FM6AH CBP3BL08E
OXSBR5W0I -5VFG4TUQ
G45O8L5HV 7MP4RLA8A
-YXW7F1LPG CR8IXONBC
-YXW7JY8MA CR8IY1QH7
-YPFMBLVN5 CDQEAXIK4
-Z3NV76QEF CDFW1GZB8
-YXW9D72BE CR8JRMSEZ
-YXW98IGV9 CR8JRAAOZ
G3UO5ZGAE 7MGBYXB6M
-YXW7ELLS9 CR8IXM6CP
-YXW7K7G4U CR8IY14R3
-SU0BFFO8 -AIXDOYVE9
-Z2IWYT4RI CF5BD1GQ8
-Z460AIS4L CRQO74X25
G3UO6ABC1 7MGBYR06O
G45Q7TMDL 7MP6BP9FT
-YMY52RO74 CBP3W79NG
-Z48KMG3UM CRPIN382B
G4403J41M 7MNRXYGVU
OVVWWNDSK -6GKLOVUZ
-18JBLMRLZX DDMN4GI4Y
-SU0CFLQD -AIXDP1QWK
-YPI3X16T6 CDS9UA87F
16 14 0
194CLIT98Y -CCB1PVIG
ZFPU70NZ1 48TC81ZPC
-8FA37O0KK AHEWQ4T3H
O9YD5MPLY -79B3XAAP2
-18XHLIPDT7 DIU3JG3G1
-183JETX5P9 DHDGHCTX8
18W97ES6YQ -14GKBHJVU
-TMQ68E95B BU0NZUKT8
-WZIZIQ0KS COGHSIIP4
-3OPDY9QOR -AW59F33ZJ
107ACJ36NI 3REKLM5B8
ZFPSZZN69 48T98OOIU
-181UVX3357 DBC5X64L9
-D1A999DHS -8XXZPRE44
-SFFIDP2LS BPADHVDA2
-HH4YN2G1F -C951VA0GE
OBVHOCTCU -74FMYZPBQ
-181V5JM3Q2 DBD4CBBKN
SZ6KFZ4ZM 52BNF8P4V
107AD0XODH 3REKGY9QX
Q7G0KXN4G -6XLLX8KAK
HARP1G217 4O8CVR8PB
-OT9HNKCYM C04W1SQSQ
-6WDEWG5EF -85JQXK6WL
13K3VLYQVE -3Y2PNZ7LB
B5Y6TO6YL 64XWKQ9VC
T5Q335DYG 5K8MOYKA9
T5Q3I2VF9 5K8MM6BPQ
15M9QXWX57 2D6CGPA9D
-ODPIZC82J B7Y2V4VPK
UH575PSFG -65E1PPZZM
-ODPJG7169 B7Y2WADZZ
JD9Q3BACL 435OZZDP5
HAROZUU1W 4O8CY85U6
B8PI259RG 7ICTQRKOQ
3GIXSOHVL 97OKHR0FQ
10B4G2XCNI 413OFIOL3
16OIIJ5306 -2R38R4MHM
UL09LHBMS -5YF3ABAYU
-PN00LPRY0 BCZ9MVQPG
18W97SRN30 -14GJJL4MT
-18WFM6YR8N DEZ5EUEOR
-OEE620S45 B96BEBT1L
107ACLAY2L 3REKKRYMT
-15CBAM6MNY DAZMEU0N0
-SUHVS1FV1 -DBB7UD40V
LL1AAF7JZ 6U4HDW7X5
Q7JTZ43S7 -6X7Z3XDR9
63FV47VXD 72SCNTAZA
-183J3MS96X DHCCZQXJX
8EU0GF6QL 8MMCE0Z0U
JSLGJT9DK 73TE7LJP8
14ACLPBXMB 25N6L5H5I
14ACUXJ0DW 25NYE0YGD
-183J4GDR41 DHCD1ZALF
-WPRAA0NTD C4FT0FKNA
-3V1VLUVYL -AV4IKCDRL
16OIKI6YPO -2R316U4DD
OBSKBA13E -74N2K35H4
CESD3DP2Z 7FUJKPEMB
7QRHASP3M -5W64112D7
8ETLNMSO5 8MM0RQHQC
-VFQ27I268 -DJBQVAE3T
-IRTII7GNV BGIBHMJZC
U5PRJ7WEF 5DF1XEOOY
A25R6XQ50 -9AKVIA1T0
-DXVL0YHCS 9ZR7B29I0
-18XI403XUL DIVXR4LHW
Q8UQ4DPZ8 -6SL93GWBD
-HG9RHT3BA -CA2T4ZQHR
-OEE5HVWWE B96BC23EJ
17IUTPRHTH 1LJSBKV2
-HIE4F9C73 BCROOC6HQ
LK3XGMDD9 6SES8CCKZ
-DMU5AW50W AZQC4GCN8
17IKQ6EH5A NOYRFND
33BDBTZ6P -A4Y028U6X
OBVECMWEO -74FVAPHWI
OBVDRTUY5 -74FVE8XWB
TZPPGLRZA 4VCF6GWUX
8ETYC0DL3 8MMASUHHN
HARPL11JO 4O8CQAUEJ
CYKLSY84A 81XV41928
UL03XUXMT -5YFDJ55UE
-JNJE6M7XP -9Q0CQGYLL
CET31SG6R 7FVCDNPTL
O9YHMGF4E -79AUNJX4K
-RH5VT6VBY BLINECKHS
-13XE0BSNKU CVHQTIRT6
-15CBH4KZ3U DB09ENQM3
-3OPJFLOKE -AW5A0ACRU
-13YF99M1JX CZ37XURXH
NIN3RSIHR 6J846CVFZ
Q8US6MOSW -6SL1NNP6X
7R2BLJLTA -5VY6XE7CK
BWNZM9DZG 86UQBAVXQ
CYKB8K0UI 81XILXBPK
CYKAYPAK3 81XIN7P6K
108WG7CZSQ 3VH9TBMX4
KLOV6ZF9R 3O47ZIZDK
-18XI0HJWOP DIVLP0BQZ
-181UTQ9FFG DBBY0X2MV
A9FMLS3V4 -5F00IJ83E
A9FPF1HCL -5EZZYKMRI
18W8W2YJSV -14HNK1NRO
-8F9Q07OZK AHEOO918F
-159CRDD7E6 D0JQIXICY
-159CQL8SNM D0JQFZ1W5
-IRKFEICH3 BG6225VHT
-6W8P0W5HS -85LQBW360
HX6A5SFCY -3MHTPOVHQ
-DXVHQFK8H 9ZR4ODOJO
-2NQUV4YX7 8H70NWWJL
108WFRV0GB 3VH9RX23C
-PN02J3L8B BCZC95UXP
-8FA4DJERQ AHEWUBTZO
-OS0RIAX9K BXV5NPYRR
N9RV55YHE 61AE6PZXW
63FSGCL31 72SAOX0AQ
-3U9HLSKO0 -AV98QKL6Z
-3U9BY7EDS -AV984DUJK
10B4HAZW0I 413RJF5AP
T5Q2PAQDA 5K8K5MWBC
T5Q23U2U9 5K8K9MZSO
-181V674JGB DBD4DQCVM
-2NPM44VID 8H6V950O4
-VFTI6W5VM -DJ28KT39L
1942T6JO55 -DAF3ALIK
16YIBBCA50 -1U5BBNPHW
9PDQUBRQW 8GVPUFO54
-13XE0G6S8P CVHQTZ7W5
-IS5A3DY6E BGY87XVAU
-IS59O7VCE BGY86KAWA
-10Z7CWOXJF CKH7TV1D2
JXCU11OHU 3VL1YGJOF
13KCJRCNQ4 -3XCVQ1T0E
-15CBFQK1BM DB04ORJG5
B2NSY53CQ 7CDD45AI7
MG9AQ1B1L 4ET3WM5SV
EBBON2W1N -4JOMVJ9VK
-3V2BBMO71 -AV4G5DWFJ
-183JFE23KW DHDGHQ1DI
17ILGFSAVG Q51HO4B
-18XHM58TZ3 DIU3KBOU7
-6CZ4AH25H A9W2EFCNQ
-18C7X215MT DCKA8Q8FG
E7U9PYL77 -8NX0KONYT
12NQBLAU4P -3W9M05VOM
-6CYIZUU5M A9VTL696U
-SRHXHFODP BQLYUXLTW
-XI7WQEM8C C7G17OWF5
-6BVE8BLBK A9FNXTTU0
LQLXYTOSJ 6QA1X6CKL
25 14 0
-3KI1SDQMM 8MR1PT8XG
SFD3DAACV MG8M949A
-JLU5VQ89 -794UND0JB
-K6LU97U0R -9S6J25V7W
-K33WF15B5 -9RRTFBTRD
-IB7HH2JRC -9KICBZICP
SFD3D9U7H MG8MQB56
-DL1WFSTD0 -BW9SXHLO7
-G9JKZ3GG3 -C5I1IILAL
-FH748H0PH -98J7A69VX
-FH748TPIQ -98J7A7SBJ
-UT1SGX7MW BYM9E0VAX
-WQQ7UDZRU -DN6JJSO6V
-WLC0HO7K3 -DMTF7UB2O
-UNGC7A3XH BY0HSJDIE
-Z0YX7UAMT CD5V5W03R
-DJQDMK5S5 -BW569HMHM
-WC0K236X3 -DM1KMV1DU
-VZE3E5GJ7 -DKS5023L5
-VZE3DPYZ3 -DKS500QPV
-2BUZTZ49N 8FHT4B5XP
-K33IMVZS6 -9RSAOX69Q
-K33IO8QRR -9RSAP2O41
-K0SGSLO9P -9RIDSJGZA
-K0SGTE7CU -9RIDSMP2R
-IB877KORF -9KHHTUEH7
-GRBOVA363 -9DZJ7VKZC
-GRBOVF0VX -9DZJ7W5TX
-WQPHQ6MPF -DN8LBMRGR
-W0SLV6MY1 -DL3PR8LGY
-W0SLVT8OF -DL3PRAHYJ
-URXY6BB1J BYHXVFKQV
-URXY63UQ8 BYHXVERNG
-GEUP68OO2 -9CK0CHGH1
-WWWE0LD1T -DNQPETEYC
-WQPHPWX8J -DN8LBO71N
-IVJ9EQOI8 -9MTG4CAQL
-W540WQ9XV -DLA7T7Y2E
-WLC066F8P -DMTGFIKM8
-KASTNGIQI -9SNIKS6OY
-3KGUL8Q59 8MQTED8OG
-UNGAQXXJ0 BY0EP1QTF
-UNGAQI8G4 BY0EP01IH
-W51QJYSLE -DLGL70AMS
1UHIY3LPE -6W0TD2A4Z
-BHZ2GLC97 9OOKDIOQR
-VMUH292MY -DJVYQ66CY
-WWW2BE28U -DNRMKJQL7
-3KHO80KVU 8MQZ3OTA5
-19HFTMNO3L DJ19NVX8Z
-K1BVYG9Z7 -9RKL1M48H
-K1BVX124C -9RKL1GBUF
-BQTOZXHGB 9PT8QUX7Y
-FNEU9PNOC -99B7NAX0F
-HFC3LB435 -9GTN0B33M
-GXXT415A8 -9ERFSTXX0
-WLC026X9G -DMTGEP6UA
-IUD692E6T BG9P4BPK8
-GWGH5DQPI -9EMDJSLF6
-K33IH96RL -9RSAV5VBG
-K33WKKFEU -9RRT7FRWM
-K33WN37NP -9RRT7Q12R
-GSJZ3J3S8 -9E4Q7BEQO
-GRAP8DRHF -9E0MFL7AF
-G8LLRFRDO -9BS7AR7BR
-EK9B2ASHN -94MMYW277
-E91OCXP11 -BY5HGOPLX
-JWYUCLSXQ -9R3E5LMTI
-JCR6GNGQ8 BI1PAE6IG
-14J8YMGVT0 D3L8KZY7R
-11EJJSQ2KL CZKFNX4AC
-HO4TTQ2B7 -9HUEORSNA
-UTE1ANY7E BYNL6ME9V
-K6M7FYHC6 -9S62HXGUF
-BJMZJBK3B 9OW8P606X
-BJMZPKL0O 9OW8TVYZ2
-UNGAQYYW7 BY0EOZXAP
-UNGAQF9LV BY0EOXSCK
-GSJZ3DWRZ -9E4Q7AST7
-E6PGYZRSL -92Y5LJZCS
18Z7TS77YH -UMGKXR94
-17FLSL1ZEO D8XV6BW9S
-HPUCS9VCB -9I1JHZGGX
-JKYDZJ3Q -794ST3PDD
Y1USK5B85 49G6FB96P
-K6M74LUW6 -9S62R5Q39
-UNGAQKW0Z BY0ENYDAR
-IHYTK8UVO BFAKQP5MB
-1981INEH8E DGNI4PT4M
-18WOVGWH01 DF36ASDGF
-WLDBCX39F -DMPRBR21Q
-HCOIN77ZM -9GHEY7Z50
-J9DX2RAXQ BHR1PIHFC
-EK9B090JH -94MN08M9O
-WMPIPBO0N -DMXVLXI3M
-KASTEQI8H -9SNIVILSW
-KIZIVYR8M -9TKMBTXK9
-KIZITI43Z -9TKMBJZOP
-WQPTOTL9Q -DN7NJ5LB1
-9O32HF9SW -8INGLN8R2
-HCNMUSV6C -9GIF00688
-G8KIP6UR8 -9BTD2TEEP
-K33WGD05M -9RRTFEMMD
-W0V3MAM9J -DKWS9SNYR
-2N9CF9F37 9URBZZQ6A
1942ZAQCQG -CUAL09T5
-2DQMZQJBX 8GINA3G8X
18YEI2WNN9 -WL1K8C2P
-GAU2UNIWC -9C2Z8Q7VH
-K33WG6I2C -9RRTFDPJV
-HO5NM1TTC -9HTGE5N8I
-3L77TB4G7 8M1JQKJQH
-K6M7DGXF3 -9S62HF696
-18W7XAFHOX DF0ZCFYMK
191XN21BMH -KBF70Z9D
-WQPHQBPJ4 -DN8LBPCHU
-VVQJNXZ2J -DKODF3MET
-GMC2W9T5G -9DFO7938A
-GMC2WGKIW -9DFO79VSS
-K0SGUFFYY -9RIDR2I28
-GSIZOC6QM -9E5T937YM
-GQ3LUEJ2I -9DVKG0L7I
ATQOB2LL6 7GIM29OHQ
-WQPTF7YED -DN7OB1QFZ
-WQPHPFIKF -DN8LDZC9L
-K33WMPKSH -9RRT5WTYK
-JXHRORN7C -9R5JDC4S8
-K1BHLVGCA -9RL2YDQMG
-K1BHN8PS7 -9RL2YJANW
-194NC1K4CU DG5QP7IHC
-VZC5PKXX5 -DKXIIEDH2
-GQ4LH60ZQ -9DUHAMFOR
-GQ4LHE2JD -9DUHANDO5
-K6LUAN6RX -9S6IYOZYA
-HIRVYRU3Z -9H80UPZHU
-HIRVYG8ZO -9H80UON1Y
-W0V3EIX4M -DKWSX9LX3
-K79ITJ0QX -9S977A16I
-UTE1AKQVU BYNL6M1RT
-FBSRU0NDN -97W0R0ZUU
-FBSRUBJ04 -97W0R2ALW
-WQPTE53N1 -DN7OCX6V4
-K1BHNHOOX -9RL2YC4ZX
-K1BHLYGGC -9RL2Y5WQ9
-IZ0W3OEAF BGT3QOZI5
-HPV6D1DL2 -9I0LDF5K5
-HPV6CS9F2 -9I0LDE3HQ
-UIEQHWDTU BXGSBTFWW
Y1USJJN95 49G6EQKOV
-HFCYYZQLN -9GSNAL37C
-FH5VW4WNM -98KGMV8FW
-J1FSW5CKI BGX54HSKH
-WWW2C6C2B -DNRMJZZOL
-VG8OHVLD0 -DJ3RCHQFE
-J1ILSEPVI BH0ZAX4RZ
-K1BHU3M8S -9RL2PD843
-K1BHTL4EU -9RL2PB50F
-3JVP6W02J 8MMRBJ42S
-K33II6UKD -9RSAU2BJN
-9SS1IMX26 -8JBG5PYH2
-HO4TQEHB6 -9HUES4HNG
-19IOMUPWAD DIIWBLB8B
-197L1PSSOM DJ4PJ4ZDY
-14HFIQJ8DC D1XHCM86Q
-14HFIR1KIH D1XHCPQGX
-UM4L4C05F BXVBA2NDW
-2CY8EF69N 8FLKQ3EL0
-19D8PXHMGR DJ6A6588Q
AWGEOTBTZ 7I1ADZKNY
AWGEOL8HK 7I1ADYEMY
-K1BVZO0P9 -9RKKXW9O4
-9O01MJMY0 -8IPCG2W1Q
-2DR5432ZU 8GIP2I342
-KGU1GIH5Q -9TBIKE5Z1
-KGU1HEYJZ -9TBIKHTJM
-HFCYYJ04K -9GSNBFP2Q
-JBCDZY13J BHX92YD7C
-K33WOCHTA -9RRT6CLXV
-HO5NHFRV3 -9HTGJ3KM3
-19FQU53SFA DI06HJK2G
-WHFF976GB -DMHTQN86A
12AID9SMX0 391OLJ80Y
-JHHBALZPP BIENVRU15
-WJQTSZHQE -DMKLQSKE2
-WM5AJU5F0 -DMVTWOM7O
-J8ZAK4GIX BHNGJKOOW
AQ44KTKQ0 7GYZU545S
179Z0TY5AI 16LLNRNET
-WU3BUF7DP -DNJQBEUHM
-19GK9CFN3G DJ0T7B7F3
ARNUIXAH3 7IG8BX63T
17NZM5P3DY -NH15AUOQ
AQCOYGSJJ 7H75QM2QV
-WKD8W4YS7 -DMMLAJBJ4
-WKD8VHLA5 -DMMLAH8W5
ARNVTJ4D1 7IG9KBRIX
29 26 0
WPWAGSKEI 4UTG42YE3
WQAZL785I 4U68HJCXC
WQAZIMPWF 4U68I2ZWG
FQ5FCZE4M 72ZI6MGWP
X1RUGOFR5 4SA7CBJM0
WPWID9VYX 4UT2X7CCO
WFVPGGRGM 4SC1E6G4U
WFVPGJV9V 4SC1E5RV0
X1N2JMC08 4S7RDCO1X
X1N2MH9NJ 4S7RCQKAB
WPWBTS2L7 4UTDT9HCA
WPWCHFK9B 4UTCP5Q3R
WPWCL7H36 4UTCOCXWW
S2KYDJMBQ -BBSANP8F
S2KYE4A2I -BBS9WWBO
WQ5YRNIOL 4UDTDH4LK
FPZ96KTB7 72UBIRWYI
WPWN6ZMVT 4USURZT4S
WPWN3JL5J 4USUSQ2XG
-YO63FB2TY CBU5V5B93
WQ52FZP45 4UF7D2P4E
WQ52J0AW9 4UF7CFNZ4
WWPNNDWUH 49RH8YN23
WPWCLA5D5 4UTCOCDGJ
WPWCHCW2M 4UTCP6AEQ
X3H7SZZGE 4OZYUJ046
X1N15TMO2 4S7QMHD72
X1N148UJT 4S7QMTK5R
P1N1TSS7N 3NXCWA1Z
WPWAKA5BY 4UTG3HS2C
WKC4WEHWE 4CGU7T71B
X1RY4FG7U 4SA9AZA2F
WQAZBTTUE 4U68VQ51O
OW9NGNK23 -8M996LB5
XAY0WJ7QJ 4NCOU2S15
-MSFSCJ99E -CR54KQ8R8
P1NZXJTA8 3Q3INT19
P1NZXSCB6 3Q3JHBET
X1RIMGSR1 4SA1A1OOA
X1RIO07MS 4SA19PSFD
FM4I6OYI5 73GX2HNVE
X1R8QO8BD 4S9W7F3VC
WH8ADP9ER 4CYYXRPGW
WH8AEAO0S 4CYYXN2FQ
FPYTY36K8 72TYSSI0A
FM4I6LDTP 73GX3CDO5
WWIU5RC8T 49N0304E0
FQ4W92KKB 72Z1YZEMW
WNRDRRQ2Z 4QM0OSR0V
WNRDU5T8E 4QM0O9VKZ
WPWICODEM 4UT2X7H9Z
WPWIA4CYW 4UT2XQYSQ
X0Z5N2N6K 4RW6WICJ3
FQ5FBV5DY 72ZI3E74Q
X1RUE1GZ2 4SA7DPT4H
X1RUI6KE9 4SA7CTSWI
X1OWKMA4G 4S8OZYL8V
WPXSHRUM1 4UQXKOL6F
WPWAVGMEJ 4UTFKXJAA
X0YXJ6FPH 4RW36T5NF
-Z9BZIPGHN CE1NLHPG9
FPZ974DHA 72UBIP08U
FPZ94JF7W 72UBJ06B8
FM2MQEF11 73B6LCZII
WMU59XP8Z 4QTFNBOX3
FQ4WQ5BW7 72Z2DGZHM
OWA4I0LCG -8L6E1M3O
X0Z50ILG1 4RW6OEX6O
X0Z534TB7 4RW6NUO9A
FM2DPXLBP 73AEFUMH2
X0Z5M7VIE 4RW6W1LVO
-M0D93ZR04 BRAEZIDO6
WMU56X06W 4QTFQXLWP
WMU59B0L9 4QTFQERW2
WPWAKB1V0 4UTG3QK9R
WPWAGAB28 4UTG4L7SB
WPWBPNACT 4UTDZY531
WPWARXABG 4UTFLOICV
WPWAUWU02 4UTFL1QFJ
X1FJ4N2JA 4NLBKEFRQ
X1FJ2CWJH 4NLBKWROB
X3H9THMIX 4P00CKL34
WMU8C8XU7 4QT8ONLO0
X1R8TE6GP 4S9W699GH
X1R8QC1I8 4S9W6WWN1
X1OWGEJPE 4S8OXVT3R
S2I438IKI -BK6KX7NE
S2I43SMWD -BK6K7B6U
FPPSTPSHJ 7B84F04QZ
-2VCTDUF68 9WSG13O5C
F5SMRHQUD 6CUM912I1
X1RUHZSVT 4SA7CXAPJ
X1RUEDTKU 4SA7DP77N
WKC4L86NN 4CGUL4VOS
-2V8OWVUHV 9WRV6WT70
WLWT65PHT 4VNOKJKBL
-YO5H6RMKX CBTO5JDWY
WH5DVPGVB 4D630BGX2
WPTYWGOM1 4RR1FULPU
WPXX2O3Y5 4UQPXEDEJ
WPXWZT1HZ 4UQPY07HK
X1N2J9KUT 4S7RDJTWJ
-YIXZL9G2W CD2OP1RTH
X1RY4B9AF 4SA9B0HQD
X1RUG3VVO 4SA7CFYFU
WPXSGTZUC 4UQXLYZA6
X0Z5LW9AT 4RW6W4CFD
WWPACEF25 49R8G7WTV
WPWN010KA 4USUYXHTN
WPWN339LZ 4USUYA57X
WKIFKX03A 4C9AQQN6L
WLT2398KO 4SU9X6A4C
X2Q566UH5 4P5VLICAU
-Z2GRK9NHT CDBEREPRC
FM2MM1T3D 73B68SLNN
-30Z26LJHJ 9X30K7SV2
X0Z53KSFG 4RW6NFO3X
X1RYILZM9 4SA9I9XXJ
X1RYM5EPP 4SA9HIL89
X1OWJDEPI 4S8OZ5QI0
X1OWM96SE 4S8OYJGAX
WQB3IRSO1 4U62LOSX0
X1ON7Q3M4 4S8K82JDI
XEQA9QYES 4KLDHC9KI
WPXSIZBS2 4UQXIKY4K
EAVO999I4 5FGHTKBA9
-36SF1BU5W 9Y0BSGPPG
WMU5AXU5R 4QTFN3WNC
-YH8MNGHAY CB3MAWYX1
-1Z6H7GLVL 9T1ZNB1E3
P1NR26B39 3PJ6QJ55
P1NR2FA0R 3PJ7LJ3I
WTJOWRCUQ 4AGALWV57
WPWN4E21P 4USUSOGL8
WPWN5YLRB 4USUSCHG3
X1AIIK0X3 4S1JJ2YIE
-M0EGTS562 BRCV2RNKG
FYZZN11PX 7A0WIFPNS
FYZZNCQRX 7A0WIE6SJ
P0YMQGN28 23ZDF0LI
WEK4CL0ZM 4SM6P0UM3
WEK4CS2G3 4SM6OZBOC
EGGT7X2EX 5E5FHO0Z2
-Z2ETZW940 CDE3F2L7T
WPYPP0PYQ 4UPECBHNR
WPXX2XIDN 4UQPXCDQ9
I463QAXMT -87ERBAHDN
WQAZ8G00E 4U68WWKO1
WQAZLQB9A 4U68HFBBB
WQAZI3MEU 4U68I723L
X1RYG7XZD 4SA9H6Z0H
X1RILNWIS 4SA1A7ZQZ
X1RIOTE5G 4SA19JMOA
WMU596KER 4QTFQFL5V
WMU571LZI 4QTFQWFSW
FPZ9LP4ML 72UBV3SRL
EAVP4BOZV 5FGJNNP3W
WWI5ULW43 49MK9HGW7
WWI5V1T3S 49MK9DY5B
FPZ9LJO6Z 72UBUWFR0
X8A20L1XF 4M1VSNLL0
X8A20U06G 4M1VSLL19
WMUVJXOF1 4SM4V0AB4
-LLJKQGN52 BQ1CKAAZR
WKC4LUIQX 4CGUKN90W
WPYP06GRR 4UPFIRP7H
WPYP15UHE 4UPFIK7B9
X1R8SQSGF 4S9W6EQ58
X1R8R0N5O 4S9W6S2FV
X6BLX87SA 4RAPS08Y1
WMUUXV8DG 4SM6HQF07
-2WNQ8LOSU 9WMJKKS7J
X1RIOFGEC 4SA194YCU
X1RIKPHFQ 4SA19XPPS
-JSINOICT1 -9QKQOBT1R
-JSINNKWT5 -9QKQO80L8
-Z90FRNRW4 CFW5XNI1N
P1N25547J 3NY3BJI3
WQ5YREFPM 4UDTDITP7
-Z2GQHXZO3 CDBG647V2
X0YXJ29H5 4RW36KII5
X0YXFDHBX 4RW37D1SE
X0YXICLA5 4RW36ZKJS
WH5JAWH5C 4D5PIWZH0
WH5JB9YHN 4D5PIU2D4
-M0EBM5GUN BRCKL1XN6
WPWBQ7ITL 4UTDZT4PB
X0Z53W4CN 4RW6NP6CL
WPWAGU5PS 4UTG4ESJ8
WPWAJU79W 4UTG3RWTO
WPWAHFE94 4UTG4C7R7
WPWAJ6D7R 4UTG3YVO5
-YO5IU2BOE CBTPIDS5G
WQAZHO8PB 4U68I9Y4W
WMU7LUO2Y 4QTAC8E0F
WPWN3LDQB 4USUY60QT
WPN3OREG6 4S0IG7L3R
-Z9C260VKR CE169KO36
X18QWY8T3 4S0OZ897D
X18QY9MVO 4S0OYY2PH
-MSFN15TVZ -CR588XJOZ
WQAZBKM61 4U68W8QXP
WQAZ86XIS 4U68WYKWA
WQ52G9EDE 4UF7CZ1QP
FQ5F5318Q 72ZHXCJKE
WM3IIE4FI 4SS2FFESJ
EAVP489FH 5FGJNOI7T
WPWN7C6SN 4USURX785
-YO9JDAJ6Z CBWWB6BEL
X8A79HKSB 4M21G7O51
X8A7996M5 4M21G9K5V
WQ523WP4N 4UF80PZ82
-WGO1FVRF1 -DME3PD0EB
WH5E614WC 4D62BIGKN
X1RH52MTZ 4SA0JDPBO
X18QZ2I2X 4S0OYRW7H
X18QW5FQ6 4S0OZEGQB
F6IECQVBT 6CJWCX8CE
-36RHYX18E 9Y06BI8K2
X1AHSTMOP 4S1J8EWE7
X1AHW69FB 4S1J7OZLD
EGGRB1OLX 5E5DVKTAU
EGGRFR6ST 5E5DUGYIZ
FM4I1VVXI 73GWNWAXE
X1RH8Y5BG 4SA0IJQGE
X1RH55QCN 4SA0JD0PK
X1R8XIBVX 4S9WAVZRU
EH83GSGYJ 5ESTONQVD
EH83JOYSY 5ESTNZ712
28 26 0
S2KXVID07 -6LPXINJLV
S2KXZ9NAA -6LPXHYYE1
STVE3JSQ2 -6GP9GYOE2
F1WRSCIFW 6DMFDLV4T
-321A11H9B 9XI75X0M0
SQV31KX9P -6H972FG7I
SQV2XRVOE -6H9734V7P
SQVDMHMCI -6H8YTX4NG
SQVDOZ1T2 -6H8YTGJJJ
SRHY2U0LP -6GRBIFG4A
S2KWR2X8Q -6LPWANO3N
-1RHJU0IIL 9S89HTHYA
F1WRY89T1 6DMFQXYFP
EHZXHXLTA 5EMCYVCUC
EA254QSQ6 5FNE806AP
S2IMD6KZ1 -6LNE4R4FB
-31YW03W0C 9VEWAREUD
RXBX5XE34 -6HA9DL8NB
RXBX6L59U -6HA9DGRGL
RZHRRQ4F5 -6MA1ICDZ2
EHZWCCJQ5 5EMBWLRDM
S2KWQ7XWI -6LPW5GB8T
EA3FP25PX 5FPSP67BD
EHA7KIX3B 5DYJKJRD4
L64U6D26V -2KPJPZUDO
AQ6BT58JI 7GVJTBWQV
WSQP69BF5 4AH1F76ZW
L64TN6AY5 -2KPKP2R3D
SRI6VYQUY -6GR4JT9LB
EHZWTKG33 5EMCBRUNK
L8TXBDRY7 -2JO2II6S8
SQUN14BW4 -6H9JG859F
SQUMX8HZS -6H9JGY2U4
WSQPLYL62 4AH1JVQYW
EAGIE3TDK 5GDU54WWV
-JSP9U3F6K -9QLFFEYZT
-JSP9V8WL5 -9QLFFJO7J
WIVYQ4TV0 4ROHP2002
EAGISZGBU 5GDUXMDAU
-5EWXKFWX4 8W6VFWVDY
AQQA2VN3L 7GE7Z6UYS
SRHXQDM0X -6GRBTZ07E
SRHXOHD1C -6GRBUBOT8
-2WLIM470V 9WXDGE3P3
BB56P5YSD -5QQM8QV5B
OU9CKPBSZ -BJ5L3RKZ
WOFL3IY8Z 4QGUHHFWM
RZKVWAC5S -6GV1ND4S3
RZKVVKO6T -6GV1NHZA0
193IW31683 -KIHS5RN1
EHYL1FN0F 5EL3T4UQ0
WKUL73IMV 4CCU08RFX
WKUL06FI0 4CCU1QYTV
P2LUYQECO 8P6TEKJ5
18ZUGKHPQV -WXQGED1B
18ZUGKK79R -WXQG8U5U
L8WCRI5FT -2JJRRIYEA
WPEARV8KA 4S2GFP3R8
WPEAQHX1Q 4S2GFZRBC
S2AHNLIDK -6LE6TY64H
S2AHQ2Y1A -6LE6THW82
WT1YRNU8L 4AKJ3ZZJ9
WKU77I26X 4CD929R7F
S2KM57VKI -6LPKQKQ5K
-1RHJSA0O7 9S89HREWK
L64TPDFEJ -2KPKOOBZC
12AEFRB5OL 399SLA4KY
SQUN2SRSL -6H9JEHC1E
SQUN0FOAS -6H9JEX46R
RZNP88CSA -6H1LP474R
RZNP7JYYY -6H1LP8SUG
STVCHH6G5 -6GPAVUSC3
SQUS075Y3 -6H9FJHLFV
SQUS42A2M -6H9FIRSMW
EAGHTMWXF 5GDT56TQS
WL1M6PTRQ 4C5FVX7KC
190RBQF7AH -V798DJSX
S2AE5XGUA -6LE2NN21A
S2ERVV3OD -6LJ3PFX9G
S2ERX1MLU -6LJ3P86RC
WT1D4GLZZ 4AKC4P4XJ
RZNMCHZJS -6H1F3FJ4O
RZNMCU9SE -6H1F3D7N4
193NWJTFE8 -JH373BZ7
193NWJT0FK -JH376VWT
S2KY7KPT9 -6LPXV4Y49
S2KYAE2SY -6LPXUMIVR
X07NGRK4H 4PPSUZRCK
X07NFBUWJ 4PPSVB2NS
X07NEUF2P 4PPSVB6D5
18ZUGJREYN -WXQIV1EV
18ZUGJY5OU -WXQIG27G
-O3NNFFRC9 -CVHR2BOKG
RZHTC87NU -6MA45B9R0
WPEC1J4A5 4S2EJCAQE
WKUL0HK5J 4CCU1OSRI
EHA5EH2CD 5DYHKMT0R
-W7HQZEYPA -DLILNPIPT
X2BDLJ944 4NE0TZH8A
18ZTUNIJ7Y -Y230DTHN
SR8COGY85 -6GYV8RFQW
X2BDM0XRV 4NE0TVPW8
193OA382G6 -JDQNVI5M
193OA37UEM -JDQNXGB4
NNQUC67PC 29HQUA5Y1
SQUS044RI -6H9FKDT96
SQUS15LQY -6H9FK6V2M
WL1A07IGI 4C5SAWMPH
193L8Y03DE -LCQRYNX0
-42BX890LQ A0THIOF1Q
S2KXWPSYN -6LPXIF6ZJ
S2KXY1HFW -6LPXI6J02
-3PLIOEXK6 9ZOLGEBG3
193MHA0905 -JSRH0VG4
-19J486BBJ -AKSTG0HW7
-1TLX880U7 9SGGVS23B
WL1AANWGT 4C5S03PSK
X07DZ607M 4SMEAHVKU
12AJJTEW89 397D3ADUI
-O3YOSB26F -CW83HICJJ
S2KY8AD94 -6LPXUP52T
12DGXPM282 38E2N6G6M
X5X4E9QQG 4OGOH1TAH
X3UD7Q2UK 4RU6QXX15
WKULDCPZJ 4CCTNP6KZ
FRS5XZF58 7AYP5RIAN
X07KJF4D8 4PPRJCOXZ
EA26F5JNC 5FNGM3K8V
-4TV1Q2LJR 8T88SQ11M
SZ4PRPFHZ -6A1NIMMOY
193OARCWZA -JDOBSYKZ
193OARC239 -JDOC0G3M
WT1Z4CAJU 4AKJ84SJV
-1TW92XT3X 9SSJL06CR
-Z7TRHWNXV CUR93QEWJ
EA2UET5KA 5FOP710LA
SZ530OIE0 -6A1ASCBAI
SZ531U2HC -6A1AS47G6
-GRM7O0YKV -C76SJ18G9
-O3NNH9A15 -CVHR8PQSX
EA2FC9IGM 5FNX7684G
SYVJU990M -6AAFLLXNU
SQVDGJ51Z -6H8YZSSVZ
SQVDEP2CD -6H8Z0522B
WZUCMSSHV 4NXVK97V6
WZUCLJM4G 4NXVKJ9Z3
RZNPAD3N3 -6H1LVPBMC
RZNPB171T -6H1LVKRVC
OZORBYBBY 3NQKJ7GN
SRHXNZ992 -6GRBU6ME8
EHANU9DG7 5DYYJH908
SZ55HRDXO -6A18EU4G2
SZ55IPXBM -6A18ENDW9
RSNQ4UODP -6I5WCYV0A
193J6FJD4A -KHHRUY9O
EAFSMUHR6 5GCJ5W9F8
-20DK2J5IC 9TG6SMR0I
WPEAS5SAZ 4S2GFMTPX
WPEAQ7DB9 4S2GG21CF
190EU0A750 -W174455U
WK0SCSEAN 4RFL8YIK9
193IHMMQ8L -KMDEB2AJ
S2KWS28GR -6LPWAJKW6
WPEDA45G3 4S2CNZI6U
EHCH73OXO 5E0MNVETK
EJN8GI0ZK 5E8DISYG6
SQV4OH4DO -6H95R6HMX
SQV4QFOCY -6H95QTEK4
SR8CQDXHW -6GYV78VPZ
RZKT6POQ7 -6GUVBLAI7
RZKT7QRZV -6GUVBEABV
WPEBWD1XM 4S2EOLFBH
WPEBY9SMD 4S2EO6KPM
X07NFET2O 4PPSU694B
-1ZAEUVIV3 9TDE3GL5Q
SYVTR7TI0 -6AA64KA26
SYVTRU43B -6AA64FXM5
193J6FM4FU -KHHRAFWF
-34D9LIC8V 9XFYBPLD3
18ZNKWWDY6 -XCVAUT90
18ZNKWZ7AE -XCVAOP7O
-1ZAFAK00L 9TDE4K38P
WK0TXX63C 4RFENVGII
WK0TX9UYG 4RFEO0JML
SRHXQVYK8 -6GRBTVOZP
SRHXNYORN -6GRBUF9AA
-UUPYUF6N -7AX6YFKXT
X06LR1UQU 48T6YBRA4
18WIGWJXP1 -138X0DLGZ
-2WM07KYNM 9WXFZ3ZLQ
-3PLH9KBNF 9ZOL5USS3
SQUNN0J13 -6H9IXFY3K
SQUNPG2VN -6H9IWZPKA
S2KVYHV1F -6LPVCFEUY
S2KVWW63O -6LPVCPWD3
WT1CK3Y7D 4AKBXUEZP
193MH9ZH74 -JSRH8D4E
EAGJ8OIMI 5GDVPE7A1
S2KWQLDVP -6LPW5DV9Z
23 14 0
-UN9EWCG70 BXZNT1Z8E
MNEAVE26I 4CFXIILVO
HLIP5OXTB -4G6MOH1ED
HLIP5E05P -4G6MOJKU2
-FGHQVJXSF -98HL6DVN8
-W4GOZ8SJV -DLETKQ4Z5
C4BL44K13 -5LAM9O0SM
-IZDD9JFQ5 -9N9XBWVMN
-I34Y03FQ3 -9JKRX94LA
GADYG38WC -4QTOJBS7Z
-19H5MEDNHA DIEP8TRRC
-X15TKM7DX C79XCWQUI
RYPDATP04 -G0R863K7
-18IKPNXCC2 DDBCUFXJY
-18IKPM4FUX DDBCU8620
-VLBKE71GE C06CY1S3S
-UDH42DXRI BWXHXIIWL
D6FACH6WV -5DYWTMMH2
-WM72ZVP6O C5NWXFGKB
-9TLCF5FQJ 9GUERYHXC
-2SLTHEGPA 9VZZ0QXTW
LPLP7RCNH 4N5F7HFQ7
G04SDWGVQ -4T269CAOG
YZM4OZ7B4 41SYG0LBB
O1TEBJKE0 3UQEH2010
LM7F4J8CN 4O6TM1D15
LM7F4BWFS 4O6TM3LHP
MYXMNDM6Z 48L9FZEV4
-VLBKDGCEI C06CYFK7Z
O1TE6PVID 3UQEIYMDU
-JYKAYDFJU -9R9BFZNNI
-JYKATME6D -9R9BFGB77
-IZDD9WLNZ -9N9XBYDPN
-WUXYMNR5N C6LSCB4Z6
-WUXYI9MOS C6LSBU32X
MYX8OSL4P 48KHI4E4N
-UFR6EGO2C BX6EUNCWO
-FGIZEWPRZ -98GBOSGTM
MKWUJ48DH 4D8CPI3KH
-KINGO5VR4 -9TIVTY4ZD
-I35MK3FST -9JJZ3QOUK
-I34VCPYL5 -9JKV12WGO
-GZGR4E2ZA -9EZ1C1TUN
-UDH45HXQQ BWXI0HV6R
-W1FKOQP52 -DKYKW1Z7S
1022SSO0IS 3SONNFGVG
876WJOTQ6 -9GFVL9PXZ
-UJFE8X7GI BXKRKTRVG
E7DWYKC65 -56M16OXD6
-W1D3VB9R1 -DL5FUZXHN
CAF0SDTIG -5K512L3IX
-CW39TLC74 9V1SQ0O5D
-UN9GCQZKS BXZQWM3HV
MKX9T3CIJ 4D96OPR48
YKSP3VOTO 456WXASO9
YKSP178EA 456WXWP0M
-VZCJSWLDP C374B3ASA
Z7YT0FV92 3ZUQL2ZLB
-UFR4YOS6V BX6BQX5CT
-UJFEANHGD BXKRKXH2C
14NRBXNJN3 -358ASX11E
-GB93F4SUU -C5IPPTUYV
18JW7CBF7R -1J76MNY6A
-IZDDS29OF -9N9WIYTOU
14H2H5Z1IO -3828UJXBU
ENSZ58QSH -539IX3BI7
-UJFE8MOOZ BXKRKPLG8
146U4L7NTL -3C8KKY6VD
-UJFE9OTFQ BXKRKUWLT
YZM4U3DV2 41SYQP10R
-UJFCT2RC7 BXKOGQTGX
-WC8R1D0IW C4L8SE923
14NRBPJD9W -358BD07MU
-IZDDVNUK5 -9N9WJE3IB
C4BRNHRRL -5LAF3IW4G
-HXJNG4Z45 -9IWMHZXUQ
FJN6DR95R -4WLFEINS3
C4BRLH5RR -5LAFAFVAS
C4BRGSZ6W -5LAFBBNXS
-WUY0CZHI5 C6LVTZQK0
-UJFEAQ5H4 BXKRKLWWZ
-G3N29U7IP -9B8EYWR6T
-KIN6OVHVB -9TJ8ID722
-W4J0KSFWV -DL8CQFCV3
YKSP34MSN 456WXGGOF
-19F4Q3W6F2 DJ4IXH2IF
C4BLAM00B -5LAM23FL5
-UFR4Y6V71 BX6BQV71I
-JX8DHN8QK -9R3W8ISVN
-JX8DJTWXR -9R3W8RPCP
-UJFE80WQR BXKRIRA4F
FTPTDEROB -4UG23Z3GC
FTPTDUP4U -4UG23VO1Q
-UDH41MVJG BWXHXFIF5
ASMQR068S -5U4OQWZVH
4C0UCAG2 -AH4G6Q6Y7
-IUPQ5C6GV BGBL5ZGXG
DOHAJOBW5 -5AERR6ZK4
14H2H58LMG -3828UUY9C
-UFR6ETTP2 BX6EUMXFY
-BI8IJ7JD7 9OPRYSS7L
-HXJK8RBVT -9IWQ80J9L
-CO0MX7QEB AW0YEYO81
YQGLJ0P4L 43WGHJVA9
-I35JRC3U1 -9JK2EKIUO
FTQ0D0JCI -4UFS73CPV
FTQ0DKV6B -4UFS6YZ7K
-ILRIRFT8U -9LP4F4RV4
11M0W06INR 3EN4T1CC5
YKSTA2DBU 4575XXT2A
-EEAWHVOYZ -93V87H30E
103Q2OOQLL 3SA8ZRBGV
-MQYDIHYK -AK51D5NSJ
-X15TK8OW6 C79XCT4ES
-WFKPBMSEG C4Y3Q1621
FWW0WQ1EX -4TRF9GMS7
-KINGQLSCJ -9TIVUC225
O1T5QRZ53 3UPWNQG2P
O1T5WI6BI 3UPWLKZ8W
A7UQG5CI1 -5XVMLEP20
EHBY7HTLR -54LC2AXY6
-ILRFO2RRL -9LP83Z0H3
-ILRFQEAIL -9LP848LSC
MU64BPNZT 42V7ME3QY
4PJ15EPXK 88WVGJ6SL
-J64NAC1JF BHDNNJGRP
-WFKQTMT3O C4Y70KV0Y
-WFKQYSJQS C4Y714WN4
YKSOZHLSK 456WSNJPO
-HIKGL3EBQ -9H62ZXVBE
-HIKGLHOOH -9H62ZZJ4F
-WFKQUCHZ8 C4Y70ONUI
-WFKQY3WII C4Y7139WH
-UJFE8J281 BXKRKS8R7
-K3MGJ4ALH -9RTWLTXDM
-JCCKO3MBJ -9OQK3EKXS
-K53PN2QHU -9S0FHN83N
-KBRCQYN9T -9SRECAFMS
C0BMGWB28 -5M1MRDLQR
-WPNE00255 -DN3IVYFOC
-WDE5OSYGJ -DM1IJAI9P
-JWQWYZOQH -9R2I4VH8N
O3UW6BKGG 3TYNHDP2I
-WPMH3HY0O -DN639G5SX
-WPMH980O7 -DN639WUA3
-JHY1OLWLN BIG95JFIR
-KBRCONGF9 -9SREC0VG3
O3UW6VD3Q 3TYNKGY5O
-UMLEBUIH0 BXX4W31PH
-19GPYBY0EH DI9D48JIQ
-J25CHM9J6 -9NKTTARFU
-WQF40QS8I -DN8EGBCTN
-K542Y9PFA -9RZYRR7K7
S6JC745MV -5VQN3T4Z
-WQF40TZBY -DN8EGBN15
-JPPN36J5N -9Q98DZCI4
-J0FXBAXE2 -9NDNS1Y29
-KBRCJJIVJ -9SREL95RC
-KCDCUBL23 -9STVDFPWH
14 26 0
OI4LHN7SU 1JMIH7MQX
-PF5NZBNVQ BZU03RU0P
-P27CM6AR6 BBUNIBSTG
MY9Q1F5AB -1RKLG3CRR
8KXV929PB 85M0WJ0JW
17JPSY8TC7 1GVKUZBVH
LXO73ZP0P 6S6I0AMU2
LXO8T2CKL 6S6IMUDSK
-W2WHVOXU3 -DLABURDYB
LXO8ECXW2 6S6HT4AGD
905HEH5SG 8HNXWAZ45
6W3O2JLGX 6YGHNDJD2
K9RWH97DS 3RBM9Y843
-CKBQ973H8 -BT1UYHJAJ
-D6W4NDBOZ 9XAFE8VLE
QCXJBTJBJ 5QOASGD3P
KA88CLYIV 3S46P050I
-D5SUVOSXB 9W9LOE6N9
MXQJZW4N3 -1SOAJO5CJ
MXQMM4QUB -1SO96VW3T
905IU4XN8 8HNWATKYE
-EA97Z3KBC AZWU6SWW1
-CLPPRX6JK -BRXWX0Q18
LRNS72ZKH 6GWGMHY2Q
LRNQNGXBB 6GWGUT5DO
6V8BQB3YM 6XWCKILVS
-W2YZA5580 -DL3FSIWST
-W2WI7CUIZ -DLAAYNH2V
-14MSAOETY0 D986JQT13
B1HVA3WTX -93AS0SZ8F
-D5UFN6YDP 9WB2M3RN9
-CLPZZGN1L -BRXO9LAMJ
OIUQ8H0QT 1L7RADF89
17JDKTO4SV 1FQKLZ3TO
-FEH2Q5KOQ -988V3RFP9
6W2BIZWCK 6YFLBXMK1
LXJ1UAN4U 6RWQBP3GO
LXIZYWX4D 6RWQM3SDQ
142TULP8Q7 -3RYKCVQA3
16FO2D6BLX -27RQ5XVYN
LXO7KXGGR 6S6ITN1DZ
F0ANSLIQF -4DSSL0ELS
AYFA0SPJH -96GIHAVF9
-FEI58ZA2S -987RSJHLW
LNZFZ5DTU 6A1LYA6AU
LNZEQWCNK 6A1M4TN34
-14MRHABV37 D95CEM9IU
6W3PGPN9G 6YGJRBM81
-EA9BT5T9R AZWWUUEM8
-T1AR0R1PN BROIWM6TJ
-W2Z4HZX70 -DL37TITSE
LW6QEYHML 6PDXYRIRC
26 26 0
-O67ZAK005 -CVQ723ZDU
SRU69DF8P -6BGA0C62X
WPHYVCNV7 4JUI3AVN4
WRPIP86KL 4AOMWITMT
WRPJFFOFW 4AOMQRGNW
-O6G4OG4WY -CWG2J07QT
-MYRENC4M5 -CRQ4ESJSS
-WQJK6UTHX -DN99OFDKQ
WDLMMEA71 -5RC8IJVI2
S72HT8SPQ -6FG6682SY
-MYQQ6HJ1P -CRQJFMLHZ
-O6G5H99W3 -CWG4W971B
WUGYYTAZ7 4ISPPUGYL
F4QH7V7UX 7DXPZYGT6
-O6FZJMAWV -CWFLDXQMC
17NWC41UDA -OK0BZNRX
-MYQZT0CI4 -CRQDOJBXW
-MXNF416UD -CSEB3E3SJ
-WKKPDIO8V -DMRKOFFS9
-WKKPCXW7M -DMRKODPOL
S722UDN60 -6FFULRJJ3
WLRQ6NFDG 4C5LX1TV9
-WKMBOY5AR -DMN0MJ6OW
WUHFR90QK 4ISS4UJ22
-2Q8FGUOQ2 9V2SXQZVT
WP2887X25 4S529DU3R
WP287PDME 4S529HU8B
-WKKPRH71L -DMRJLSD1M
-O6G1NIZLX -CWFSHPQ13
S729P0C92 -6FG04HE9R
-MYR9FN15Z -CRQ7YO8PQ
-MYRFWA32I -CRQ40SWFO
-WJQYCPHPR -DMK90P0XQ
-WNIDWYTS2 -DMW8UQMMT
-MXO4I876K -CSDVIC0KV
18YWONFDEU -YWXA6D7N
18YWON367L -YWXAUT87
-O6G4A8ABC -CWG13H0DJ
-MYR9A4DYL -CRQ7YCX6L
-19AY216PV0 DH2597DMT
-WKKQ2YYAN -DMRIMZCO2
-WNIDWUFKH -DMW8VIB5V
-O67WKGZT4 -CVPY29I3Y
WPHY8CJTU 4JUIDMXZK
-O6G27UHMX -CWFU0LC52
-MYRF0SEL7 -CRQ4G6JIY
X0JMM3QD1 4PN6GHI4D
SPGMW3P4S -6HISTWTOT
15CXSR5WHY -2U46ABHJG
WDLMZAP46 -5RC7PKMHJ
WDLMZITYG -5RC7PIWZ4
193G87BVVO -M11OVT5K
-MYR9D8088 -CRQ7YN7HG
-MXO4MZSC7 -CSDVJBLPN
WS4DVSA5I 4ARKUAEGB
SPHFDIH00 -6HI8ACBNO
WDM1BKTIQ -5RBC9MLVV
-WQJJIKCDH -DN9BKQGQI
-WQJJJ2GV0 -DN9BKRY8P
12BV8GY633 384KZBQUS
-O6G4H13TB -CWG1434GF
WAZ44WSBQ -5RW1EHCAT
-O6G5PBP6J -CWG535ALA
-MYRFIGU2P -CRQ4AMGVB
WPIASC37W 4JU9U89LI
193DGYGL5Q -LIGMUUFY
WM15HNR4A 4BXYSLCSD
F4QH9AGWL 7DXPZRWMQ
F4QH85XIJ 7DXPZX34F
-O6G23XYQP -CWFU08UHB
F4QH6RIDI 7DXPVFVFJ
WCW0EC8YE -5RHM4SYHH
-MYQQ41ZMZ -CRQJEUNNM
-MYQPNNETY -CRQJDC7YN
-199VA72IB8 DHH0BSC6K
22ULTMFB8 -6UKY5J9FT
-MYRBHE76B -CRQ6CF9UI
-199XFJOGY6 DJ7LS6G3B
WCWEFRDAX -5RGRDLH7K
-O6FZP3UDX -CWFLEF2C9
SPGRXCEAH -6HIP7LY0Y
SPH3W3BFV -6HIGK7TBR
WM1ZP91ME 4BXBJE7JU
-19FPV4CBAD DHWL44JQO
-O6G4YIWDQ -CWG2RAKHX
WUHF0D256 4ISS5507O
WM290ZP49 4BX4QVS9I
WM28BVPA6 4BX4WCZ6N
WS55H08HP 4ARR55G66
-MXNT7RTQC -CSE2D3V0V
-2ULXCZRPB 9UMNBXPR8
12C5OBMTFY 38XXXTJF6
S3XBIKOIL -6LEDY42CA
S72HHDRLS -6FG6DY7HT
-MXO3V28OZ -CSDVM8RY8
WCW0RZ9F8 -5RHLBMYNW
WCW0RRBUL -5RHLBOMLM
-O6G5T3M58 -CWG5FX2BW
190YA2L26U -UPWY060K
-19FPV2TOV5 DHWKY66P7
-O67WXSDAO -CVPY3AYTT
-O67T7L29P -CVPNQVB8E
-O67TJPHRJ -CVPNRZ6QN
-O67V3VJ7B -CVPSLUZAO
WS55JTGCS 4ARQXJN9H
190KZVP2K9 -V7W3Y4VC
-W7BF6Z8YA -DLNO1DCUN
WUJ496F2M 4IT11R1X3
S72HY4HRV -6FG6ARXBC
-WKKP80M5X -DMRL3IIVK
15CXSIK5UD -2U4734L48
193DGZWNMA -LIGHUFY2
193DGZR51E -LIGIRE4J
-WIIGKWG2Y -DMGAGA1DQ
SQ6AZX8JQ -6H00U8OU4
-MXNTCGQSW -CSE2E4LAQ
-WPQEW4G0E -DN6UJ5M8J
WLR6PTE9M 4C62HEPH6
WM1N6VB7W 4BXL5XFY8
-MXNHXBFVI -CSE9DY6TK
-MXNEQDG74 -CSEB96DZA
-MYR1NIESH -CRQC6SZ5E
193G87JQ88 -M11NO7YC
193G87EKBR -M11OGX0Z
WUGXYTXE4 4ISPOTD34
-O67T1ED5F -CVPNYOY4M
-MXNK3HJ8S -CSE81OYLM
WDLMZHL32 -5RC7OW8QE
17JCZYX3PK -13SIY10EO
WC54KKMYH -5RN985TAS
WC54KUK4O -5RN983QE4
-19G26P31M2 DJ64PPLH5
-14F7A7RI5E D3U1TXS4C
SRG9D3V5K -6BQ58HGL9
13SWDLOMPQ -3HNOQHZ5B
193WXWHMVA -G6EB7YO5
-19A6BC7Z2S DILNLOS8V
-O67ZDSAPS -CVQ72EDPO
S3X47I0SG -6LE7HX4CD
-O6FZMH9G4 -CWFLK9FII
-MYRBK4G00 -CRQ6KA24M
18Z8TRDWJY -Y8689XYS
18Z8TR97BK -Y868JP0P
17 14 0
WMZ40G8JT -5PIF3I5JC
NLAFMDU4L -7DBO95WU6
NKEYAV65F -1FX8IQ3CL
-107QYVCXXB CHNODUWSF
140G5SF7GL 2Z07C2X77
13SVT3EMG0 2CECONJ66
S1E36M35C 58P7IHIN7
UPMHCTCZS 59JNFSAHQ
273J1GH3 82HK3KGJG
-3QYBBHTRY A04VMLY32
-O7116UXOH BY7WWM0EM
UPME70NEF 59JD6HQHU
UPMEI7QVM 59JD4AKUF
-C2ZIEFQ1O -BRC0VJBEH
DFODGX1GQ 7ZOTGNURB
16WX37F1YI -2MY8RSRCT
16WX32IAAC -2MY8U9XSE
-WEPCHLJTQ -DM9GDLNH0
-WEPCT7OK9 -DM9GKMDZS
-NQS4MMGCC B5DL0UBVN
-616WUWJ4T 8YGTL0FLF
192Y9KKNRD -3VAHZPL0
1217WO7A0I 2Y6CWDF9O
LQNMOE8HQ 4MTQQK3UN
KS2Z0REKJ 3LSLSFTJU
CZVYI390F -8U3V4POSE
OSWDEH855 19E9OMX3D
-NQS4YII6X B5DL1IVG9
NLACO2JJI -7DBVIW5RP
DFOIGFUDZ 7ZOZBN0TX
273ERG1E 82HK46P0Y
GLC3FYOHT -4OEF75D9Z
1217WNG7EJ 2Y6CWLBBZ
13SYT0GEAU 2CN9XR6DJ
UK3C0UXCL 4RI0AAMOS
10JDKLV5UJ 3OFODXVXE
-NRGVL5UD1 B6L3JW4UM
S89SGIJ0C 5QDQJ78TY
-JUQBHKEA9 APCTL5CKX
-I161TVG5N -CC1Z8UM3O
-I160DHQPU -CC1Z3WMUI
-NQS35T8TR B5DIGIRF6
P16H6KD12 JLDMQ99A
-64HK5HCQQ 8ZR15ZV4V
128J1SZP9K 3IKKOCA57
MJ9CZTV36 65I4U2ECB
OS199CNAL 17GTA653V
OS195SQ0X 17GTFH99O
-E3S1FQPRE -BYHRBMVQX
169K3DPLGX 24B4KOR7Y
128IWWI7PM 3IK7CUQ7W
10JDKLYFPM 3OFOR3TQ5
17DLPYJD4I -2E1F57ZCZ
FN4UOA71L -8GXM023CX
-1282HTSSJC CP4OCYZU1
18PX61RD6P -1D0LVB0FD
-XSHGZ3DOQ CQQTVQPAY
17N0ADK3V3 -80M6MWOU
HV2ERF6BC 7B58ELV4I
163KFVWFZ2 -2FW53S8BU
-MMLXX6O25 B0U9NHCSZ
DFODX10X6 7ZOTEBHIS
14UV1XXLZO 2OCBVJ9Z0
C8E72Q2X9 -8XMFFUGNU
-T2DTS6NS6 CD0U30597
18COLN4L99 WJ0PGZPW
-18DOUOAEV4 DHVKL2QRO
14CZDT49BQ 2USQQ573C
-SF768W6XL -D9Z4JG6UX
-SF74BG9T6 -D9Z4DEA5B
CEU70YY12 5UPAWN6L9
OH8QOA96H -PFPGNGEG
HWQ5CV87N 7DNL38YYT
FKRWD53KL -8KBJBS1S7
FKRWU1D9D -8KBJ9G1C5
10N3SHOK9B 3Y29BOIDL
KGH30ZIFJ -7R2YRMMZS
-151GIRBED 9Q42C99IY
-O70V9OTLI BY7LWTG30
-O70UIN55G BY7LUHB54
-D5L7GKMZT AY2TTKDRV
-R6ODV1JHS -D5IWGVJXT
EPD468326 -4GECQ14YV
-JDV8LZVWJ BI2I3BAZ7
-14UG37RSII CYXA7O4OE
192XRRWMUN -3X0EG5A4
192XRR5TTT -3X0BOEO4
-R6HO64EVI -D625WU0U5
11EHEQ6ICE -4KQR0JOCM
140G9OE6UW 2Z0IE1Y9W
S9HOIX2NQ -6KGCFOZ1G
-O70ZWF60Q BY7UH2FFE
LS3842RFU 6T1HEK5C9
UPMGY863E 59JKQFVZZ
UPMGFTVIE 59JKU1XXB
-IP9SPMKU1 AKHVGN2DM
OSWDHCXSP 19E9KSZ53
192SRY97ZB -4EDLM7CF
GVQS2FGVK 4SAZ7DB1M
-T2DXDJKSE CD11JA0UD
-NQSQ7FLKG B5EN3UED0
MTZA6HR28 63VAOWNOK
MTZ94PRR9 63VB6EV48
11IL8WCP3T -499ZHUSE0
HK3ZVITUS 6UQ62FY03
145EKD5T3J 27W8X6EUH
-64HKR0O34 8ZR190CGA
-D5LFT59DZ AY31M4FH4
-O70RJ58KO BY7F7HOR4
S9HMZ6EZY -6KGCPMEUW
CX3Y6HPRN 7E5RXVUX6
-3QWKL72XB A04IHZ5AM
-KHYS52MO0 BMIVHEJB5
QUGRKAH91 5Z89Q6EXI
-TT5BVAB8V -DDWWAH1KJ
BNJ34HQ14 60I07L355
NN9XUUZNN -78L81CBY3
FN4U7ZNLQ -8GXLUAGMQ
YYXX6QXPE -56RB1MH6M
-N2QM84YZF BSLFQQB6R
-KHYI48JY5 BMIGXDAXV
-18DP1NF5YE DHW8ZBVSR
11IHEUZASN -49KPHKXXM
FYSULZ28B -45M5BPAET
FN9TVP2X4 -8GQFMI3RH
-NQS3IG38U B5DIIB3WN
-WER5T29FJ -DM4E4WFJA
-SQT1LYD2A BP722OMTS
18177KY2S7 13WIWRTY4
-194F1Z1CAM DJ4T5ZVWV
140G5XUI5Q 2Z07AIVSU
XB6HHS4UR -5KB05RVAG
S1E3JSZ15 58P7G37RN
FKRWZLH8O -8KBJ9CP3G
-R6OBLPTPJ -D5J30LSY5
-194F5TZE7W DJ57CMWF0
181L7UJ5B1 1581WQQXZ
KEA13LYIN -7VAC5BLUY
KEA0X4XM3 -7VAC6ASBS
-14XLGW38IR D9YVIC86N
17DLPNQVNE -2E1FDIO6E
HK1ZFAQEU 5S1EVY36W
HK1ZUHVLJ 5S1ES63A1
S9BKIGCYZ -6KEQPNVL9
CZVXXRL8I -8U3V7ACRF
DMIWC3OOI -8QUGCBTX4
11IL5BKKBB -49A9GJQQR
11IL5HSKNE -49A9EOCJZ
-KHYMG6WBV BMINBAPGW
QUGUHMXT9 5Z8GNSZCB
QUGUPZ5H4 5Z8GMCOSD
18PXUSY5QX -1CY8GGZ1W
LEG61EWNI 3D6HS0QV6
DMIVRN3F5 -8QUF2BZYR
130AJ7MNT4 -3S06D5KX7
E5DRHD3YJ 7WADZCZS4
NLFXDYZD4 -7CYL4Y1CK
-VE3GLGZGG BZESIT76F
FYSULK09T -45M5BT5HJ
192YGDBWQU -3UMV74VO
L5MTWUD1U -7R4OOB1NH
10FMUA11KB 3ESZTH62Z
NLAFD0E84 -7DBOB10DR
E4NXSSDHA -575UK6GXV
E4NY6T1NF -575UHCJAG
MP57OXG9T -7IH4WP9S3
Y8YZD5IE4 4IRBPNRYW
-EEFGRS5XX -BYP3ZECQV
-ULW98QS5A -DGFY55K6Y
NBZZ7SI99 -7ETRZ42Q2
-AM51BY2ZK 9KKRHG8F8
-HBVD83BAE -9GF4IA81G
-HBVCVT5OA -9GF4GUR9T
115YKMW29B -4MXBGL1O2
-U5A1Z4ZJR BUN3P16NX
MFLIE4KM5 66241XHBD
-KMI05EXQS -9TYSNOU1O
-AAPQ1HZVX AN1Q5TALD
-KMHZOCP0S -9TYSK64IW
18 14 0
-HAJZBL55R BC1WR5Q17
-7HLZBJX07 -88GFCLAH6
D56P7X00N 80M6V7M2D
-UH235D6OQ BVWFNFCU7
-UH23J86KG BVWFOWMZ8
QFHBLP952 5IWC2QRL4
K1O27YDXN -7X6S6X9B9
ODYDW4699 1PW0II7GK
72ET7ASX0 8SH8RXFAN
-T666UABVZ BS7Q3KH6L
-4T3HASTNF -AYT4ISYDE
-4T3HW87KC -AYT4L431Z
UFKHOEKO2 5BIB9MY89
WF1JVGYHJ 4X3M4GU14
-QQDJ9J6T 87P49S4LW
-4O8X3C94S -AZY2483W0
QWAGLNE2N -6T9ZEID6O
-ETT4FULSG B3SJTI9LX
-LW17M0EW3 BQIP6BJBL
-EUNXDW1VN -C13TSBH3K
FYCN59I2N -8IFTDYIIO
FYCNEKQYJ -8IFTCNWV5
LQTMCOOC9 69RNN32CZ
XC6VID41N 4PNHDFG4J
QWAHTRVAS -6T9T16FXL
J7M1LOX1N -4255V1PUG
-ULRYSZT41 -DGRK2HNZV
2599YLGQU -A6SKXBYET
IS1PIG679 78P3EGUX2
EJBSJBFGP 7UF9KPB6T
40V93TQJ1 -A11C7ANMK
-TGCUMDQZU BTBNYWNAO
-TGCUBX54H BTBNXRKMN
-ABU1ZJL4J ANUV5KCPE
-18NNGNWDR2 DIEH306KC
QMZC5WZT8 60J2F6ZK9
-13607SGH3G D1NA2Z8PM
-17W7E9OJRH DGXA4K69M
-C6YL4ZN9H AU6928UVQ
-AM4K212WD 9KKB97JCL
QX9V010N7 -6O60LHLY3
-ULS359O6Y -DGR7RJGN6
-4T356ESKW -AYT7DTVPE
-QDFZRJJWK -D2WFH1C0B
-18999HTFUG DHNOJQLFS
-1899913YRF DHNOITVA0
-F95630UWL B589IVW07
258JML699 -A6SRW48AC
ZOIJV5YDF -50MT6KS9N
41AO7AS0I -A0UCJJAS4
D5ATQCN1N 80QYBOS6R
Z2RYZPC6P 412KYLBRU
7TBSKWLYK 6RMBJJZ21
-4T36A6QH3 -AYT7I4V1R
MUF6J2T72 2Q2IIUKX6
7TBVEJLTC 6RMDL1653
K1O5BXRRX -7X6MAEKE0
13IRVN3W9G 34Q1TC5JP
-UH2CTFTYO BVWZBGBO9
-V9Q96LORM -DIJBJNHE3
B1AJZQ9R9 7IYNBO5IC
O284W5DEF 5WYSPXRHU
O2853019Y 5WYSOUJY1
-SJQJPW7RY CBHGQL21O
12ZZKCZOK7 -44BILKO2I
EJBSCXH9B 7UF9L1HRA
-O4MKVFME8 B6YI2I2YG
-C7O0T7OS1 AUSA0FSMY
-ULW6ZES2U -DGG1EJJSX
18ZNTIFZU2 48D0VZ3B
18HR2Z7JX0 -1LKRAJMQ3
-F9567T0D0 B589JCLB5
H6SVRXJPD 6WFG5BE50
H6SVXCPLM 6WFG4MFBC
3SS57RNXO 95YS3LSWQ
-C7PUSRC6F AUTV5DBG8
18ZREH9PP6 4KSXFE18
-F95ITJEBW B58NHT1LA
-ANJ9O6WFL 9LLXNDIHI
-CU249NLZI -BSRTIOQV9
-O4MKO33K0 B6YI1N3VH
-PU9QAADRO BDTALK8O0
-PU9Q5N79X BDTAL1S20
8X54DMMV2 8JWY3TUL6
13BE3KYY3T 2J0AVXFB7
1TBN23WJK -AA8AZ7059
178ELKQKRT -2GXI5Q590
-13SEWLEMF8 CYB5HXPDG
4HWCCV0WC 7DI7CAXTG
-AM4185RC0 9KJXA47A0
-15M3THRDNJ DBNPQWBE3
47CDDKJC4 -9Y294K8NF
-CLD1IUTVD 9TOXI0XBV
WF45EVT5R 4U9ULVVI0
XCGKBVAXZ 4PZ3LNPZR
178ES5K7GB -2GWW8HKBN
-P1L7UKPXJ C0UBNZ9F7
-2CST7CANE -AQYO47F9D
TUW9I2KGH -69P7RTW8T
-S8G25RUYM BOIS9WJYB
-S8G1YYUAO BOIS95NMX
115X33S3GQ -4N1D3XXZD
18HRFSWIV3 -1LJJA8Y60
40V8TR6XM -A11C8DY1G
OLIS0F7EC 6CX6JWFBG
13U28P7CWX 313KBLK19
13U28KYZL5 313KCZ2PS
Z2RUPK5OW 412B68F4I
Z2RUJ4RXR 412B7Q5T2
BPWJ6L4SV 87PZQ830P
TZ16AAC2M -6341XF0JS
2465JPTI6 -A74ARGKES
-Q8B8O8PXN C4HPYHI67
-TGCVRXIEG BTBQVPRLG
J3YJ7FNBT 77FA3CM7K
-82YDV9HCS 98JA8DWLJ
-KL2QYYINT -CKN4AO5I9
AF32BMJCA -96ERZU5RT
-53DYDVKEA 8TRG72DOZ
9WPUCHUQJ 8FYMPL4AS
ISB9IKT4O 794CNWYOF
9W9MNTLPN 8FKBRACLG
B7XN8L8MH -92MZAPAIP
189A6NZUMB ZCF6C276
JXGAKXDPN 733CRH9YD
TUW4TATDE -69PFASRU2
-15J9O0K368 D1LBR2MHO
10QSSSYETU -4R003VVG4
40V82FHGM -A11CBL5OO
-P1L45Z3ZT C0U4ULO8T
-HFFQFUL1E BC3NH5ILX
13RBJGLTEZ -3I9BMYC3L
CV70QFPBO 81X8T7JWT
IP854UHXM 6P9Y37YN1
IP84TBG5P 6P9Y4RXDE
EN8OA38GR 77J4E6YXB
8AZ0DVM5I 8MMOEOB66
BWJR79QGW -8ZDSFMLCI
S15EGSTOC -D4U7CJWB
21 26 0
12L6NPRY2I -3X4KTOSNF
LGGADVJ8S 3CDS8X7HV
MGZTKR3VN 2WJZCA2OV
-OWVADTAQO BB96F2UZA
-TC40WNTKN -DCENGDWHQ
-ZJWQJZ2JL CUW8YGXV0
-WE2PQKE2A C4SBANO7J
13IUWVYUYI -3LEEI8JPM
13IUWVHVMI -3LEEIERMN
O9Y7QW731 1T8GVNBN6
YLRMRFM1Z 44Z93YDW7
11MU8GSC16 -4808EO1UX
WVIJLZU96 4GY1SFURQ
12L6WVW2WL -3X3U2723V
-W1BXFAHSB C3ETWKVP0
FLJRPXJK5 7NHRGUORJ
-XAPTGMS9U CO3XKFHBM
13IUX53GMQ -3LEDR5FRC
13IUX4JOR0 -3LEDRCOI8
-TC40YMUJS -DCENBIU1N
M0T0FTTY1 33VYUGC84
1290H3ETWJ 38ZYB85MY
S2Q345L4W 5NPNKHKX3
MGZTKF7FH 2WJZCFR1G
G91WQD3JV 78PSAE0L8
G91WKKANV 78PSB5EP8
O9Y7S3MAN 1T8GUZE98
YO3CPZU18 4A03PYRRG
-W1BWY405H C3ETBC97G
1290HGMKZ7 38ZZCZZSI
YZAQK1IBP 41VAZTBM9
LCQH92YE9 3DV03HS6Y
LCQH876BF 3DV03UC1C
-WE2PUUX9W C4SBB4LI1
YSIWFETEC 43FFWJ3E1
125ZALHSS8 39P4S653F
-18OIY2PW0U DE24TXREV
-VABV0VO5I C0HQDGX5F
ATDLGQU9H 7GAQJA367
-UMRB6FR8V BXXS1FWKD
ATDL8PCB0 7GAQC9HE4
10HNOMF16M 3T60DO0TW
-TC416EXDW -DCENFC9E2
12EYBGZRZ1 -3Z67FNBH8
12EYBJNNBW -3Z67ES47Y
-W1BX8XM90 C3ETY89ZJ
-ZJWZPBGV4 CUFX36CXU
26 14 0
-G5GEJ7F53 -C4X5KQTER
SRFUO1R55 -6BQFK3W6O
17ID9UTMFJ -174A50ID1
17ID9VBVZD -174A44O2C
S3ZOLKF1K -6LGGFJP8H
ARMN9ZZIY 7G0FR6NXN
AUKLBWB97 7IU775HYN
-J4X0HEPJ5 -9NWNZ2W5F
-19G3B5SBQG DHV746IZV
S79LDGU4N -6FLQ0M1L6
S727XEO3S -6FFYAAMLY
-19ICQP9VSM DJ4ZYAGPZ
193RRX2LPY -K4NWNV2B
193RRX5C8J -K4NW39W0
13SWBM9013 -3HNUONUYF
-1949Y6HJKT DJ1P4HKV5
-WPQQEW5YK -DN5Y21Q3E
-1VRH446AZ 9QVIEPWKJ
-195N2WCCMA DGATSSM6I
AYH76739N 7DUG4DU4Y
-193OV7U7P5 DG0WQN1HX
-JEFKAZE4F BI4E0MVCG
S79KWKGRT -6FLQ5BX4Y
-W425PR863 -DLDU88OGD
-LABBGO2AX AWCVQHS07
RZFI8BC0S -F6TTCEN4
-VBXKU9TM5 -DIQ5NVEJM
-19I4O0EKS8 DIB46YF5M
-E4IV9QR9C -BY5W7OZIZ
SRFUIQ48Q -6BQFE7GF2
S3ZIQ75LJ -6LGBBDUVS
122YWH87R3 3C00UMBA0
-19H9JQGIBY DI3LWBE5K
-19H9JQNA4Y DI3LWCX1V
-1VCZZHMBO 9QUM3YJLA
AV8BQ11Y4 7FASOC2QB
-WM6II33V1 -DMSE2BSLG
-JEFK8IZVO BI4DZ5HZM
S3ZVPCIRH -6LGML0SKD
-G59AJXCYL -C54EFGVRY
-198WSXAKAL DJ5LGIDRY
S3XBKGYVQ -6LEE0L4UG
-FDOVU0D4S -C26EX9DG2
-VJ1BWIOE2 -DJCK84N7S
17OWSKVGNX -JT13DWFD
-WJY4RI6Q5 -DML91PUAK
-WJY4S6E0M -DML91RZIQ
B355TWMQZ 7IES6JB4V
-WHUWT8BUY -DMEKCE0R1
-WHUWSX9HW -DMEKCD1K0
-72FNLRZ4W -B8WFP4KOX
-WKM7E2M55 -DMNCPPS9Z
-VA5OPSPTT -DIUFXYB6X
BCCR8ECKQ -5QIKUI58G
BCCR9BK46 -5QIKUC0FX
-19AX7EPUUZ DGZ0CX83U
-WJWQAF30N -DMP6Y14V9
-WJWQAVC6G -DMP6Y2H7J
-WR9SXC9KU -DNBDOQBOV
-WHTC6QTZ4 -DMIZB4S6H
-WHTC6FPPA -DMIZB3UZ1
SQ6AD4IXJ -6H01BI8GY
-19AYJ5TMY7 DH3WDFFB3
-V2Y4HV30H -DHXT53L0K
-195RGP2ZNB DGBGG8NPB
S3ZXFWY1O -6LGO3PIOE
SPGQ4ST36 -6HIQHZY8Y
AW2MCXBYV 7HZ5CHUT5
S79LB5IKH -6FLQ11VGH
-LAADW6SF3 AWDT9F8H3
-30KR9AKFR 9V8V49BI6
S727IVPFT -6FFYD27YP
S727QCJUB -6FFYBN3Z1
128HMD2BWY 3959BSLLR
-VO21NKL4X -DK106Q5W4
-EOGEP07JC -BZOX704D3
-FPQPD1LQA -C3D9G7CB5
-193F1D6FMH DFW6QZ272
-KPPW0OS3Y -9UBGSXCG5
-KPPW6NO57 -9UBGTLGWI
-30Z9NX422 9VB2MVP08
-30M5S0YEA 9V92SCIWE
-LAAEPXHHE AWDSESKIC
-WNH02Y6CV -DN05B1LF8
17ID8N79GM -174E7B0FA
-WPRAGFO8X -DN4DHXOS9
-WKKUD0MNA -DMR6LSRKB
-WKKUDPFWY -DMR6LUT8Z
-19ICRNA2SG DJ53FYNYP
-W428QH621 -DLDLVGTZU
-19FOLMZTO4 DHRX2I7QP
-19G364FDRS DHUOHZ35M
ARIQ5O3TY 7FWOOAETA
-2QHFV58NG 9VRV217RT
1PI6740MS -6WSZZNYE8
-22326PNX6 9SHJSC3MH
-WFRKMLRWQ -DM97W52YB
SFBWISU22 JR3N87A0
P1HPIB1BY 35W9H7K5
19113PPMGC -VC0MEB8D
193W2YXMTA -LDRCJ5I1
-19I9XF01LA DICF5UUDR
-WFQS0MDRV -DMBGAHI01
193KVLWZNU -LF0W1G7Z
-2QHFVO5U2 9VRV1KKJY
12AU64LUKW 38Q1MU6HR
22 26 0
-VOQMZ7BGB C21RIANFO
-JUITMT48I -9QSUP95CY
12151MBXAX 3ATFUCRBS
CS9DH47O0 -4W4QMSOC8
F2CHTCIOB 65VXEP5MK
N8RVX9LY0 6IUM7PGAT
-DE8RL92VI 9XC5Y794O
CC4WU1F5W 70G06P60N
-JUIFGUJXA -9QTCCURWO
-JUIFLJX16 -9QTCDDWZF
-APBGNJSG2 9KZ8D5A0N
GAW4FOQ3G 78GOE0T9H
-JUIS5Q44D -9QSWVDAJT
JEJZ56YQ0 6T96FQAZA
OYZ6UAEO1 1D4BF62R
-JUIDQ9OK0 -9QTEJTWE3
-JUIDTJ63P -9QTEK76IJ
-11BZHFIX0K CZKB9TPT0
13J6TXZMEP -3LAQNVWA4
DNGC5K7EU 6PEVV26OU
YZY7FHW9W 41PVJUOG0
GAWEO9Q32 78H1X841C
-JUITLECYU -9QSUY2JPL
-JUIDY39OF -9QTEFCITY
-JUIDTLU79 -9QTEEU9W1
-VWFKJ6ZG0 C2VOYN9KE
GAW4FMVVB 78GOGNRG6
UHXQAENLL 58HR6SVG3
19372TQ5LU -MI1R8KZ8
-WZRQ9YOYJ C74M8DOD5
-I6TSNO1WS -9JZC27P0V
-11BZHDHH40 CZKB9YU4T
SC0DR54X3 5NDQZRTW0
INEPIZLZ2 6X1XYRY5U
TW4QIV4LW 5CRS1CJ07
102IGCOQ3Z 3X8PJ1TOL
102IGEZJ6V 3X8PIFVYE
DI98RC3D2 6QM1D2ZWF
14FYK1XLJH -38IP35WX3
H5ZFMEY99 74CLF4TRS
DNFGRK4ZE 6PDU4ZUNV
DI98KVQ11 6QM14S4BJ
AU7G89GGX 7FZKLE6B0
AWAPII12H 7I08EYFGJ
-D2E9M42EC 9VUOE7WZP
141N3SSCKZ -3EAESGC5C
GAW4C3J2H 78GOD15Y2
TW4PKF5X2 5CRP8FDT1
-BDM2JQP34 9O401XS7K
GAW4GLECU 78GOGJ8DL
-17JD0WCH9D D9DGM7DS3
-VWFLJEQNH C2VR14YIG
ZWV2809XN 3TY4OAT1Y
JU843P94D 71T0UW6NZ
H5ZFLDE0Y 74CLHE5GV
-E2NUDAVOF A0DQMHT8Q
190Z3DU3ZW -U88MEQNH
24 26 0
-WQG36007X -DN5N0F8UC
-Z746BZ4J3 CUP9VOSW1
14GHZOBF83 -38AM0G98V
14GHZPUUEP -38ALZT7A0
-YWXAA7RQU CTTTIYPIE
-Z7466TXL6 CUP9VAKHO
F9H2VR0ZQ 7DBVZHY3K
WYO7WZF92 4O7FNGAXD
WYO7M7E2L 4O7FPUK6Y
-YWX9UQW64 CTTTG7C2H
-Z86O54GAY CTJBTMSDF
14GHZPL6OV -38ALZX7XE
14GHZOL2Y0 -38AM0C8LQ
-Z77BDKZ96 CUMH1YKLT
192ZDK5BVH -NJLJR06I
-YX2S22WK5 CTXBABAX7
-Z7432P6P4 CUPCPHNPK
-YWZKC2QA5 CTVA4QXKD
WPMAKJEQC 4Q7GT9CY7
WPMA98M3S 4Q7GVQQX2
WYNWFPWMG 4O7BJWG42
-YWZKKTBSU CTVA7Q8ZP
-YX2VAD3RZ CTXD3ENM3
-Z745MQ0F6 CUPB0JM9T
-AQVFRYLPS 9L6G74QP3
-Z743GFO00 CUPC895O0
DI0JRXWTT 6QO1JEQTM
DI0JRGWIV 6QO1JIO1V
-Z7452HWM0 CUPAZ1EUW
-Z86OLCP2Z CTJB4HK6K
-W5JH12YJU -DLH0D8OVF
-W5JH5W37Y -DLH0DN2GB
-Z74435IQL CUPCA01AR
EK3UCRO83 -4HTKKFM8P
-WQEY4PIHG -DN8UXXI5X
DI0JSW2ZX 6QO1JPZOL
-Z7606BLB7 CUNNDPIN0
-YWZKVF78C CTVA8JT3N
-Z768NONV9 CUNG22WGK
-IY4ASB3E0 -9N44DH001
10AR6OD1MB 3XAXTQLON
10AR6PGD55 3XAXTGDTO
-YWXA5RWH3 CTTTIMFMR
-YX1PYP6GG CTWN5EQT7
13PRO11RQT -3IU71IVB1
-YWZ6LUM6J CTV199VYI
-YX23J4KML CTWVTSRW8
-YWZKNRGZ2 CTVA4U69X
13TAVCSX9C -3HIXUYV8A
WB334JNZQ -5RUH4IPUT
-W5JH0LLKR -DLH0DB3GQ
-YX2VMHIXA CTXD4CTV5
-VR0RHD3FY -DKA6WF27E
-W5L349L0V -DLCITEH7N
-BHOBFO47C 9ONJ65PJ4
-YX2QKB84U CTX9ZTOIT
EK6MA5Z51 -4HPYD6WE2
-Z77BJ6IYG CUMH0JR89
-Z7TL3CQLY CTZJR7I5M
-Z7459UPIY CUPAZJSSN
-YWX9F0CRN CTTTD9TND
-YX2VY75LD CTXDGH99O
-YX2SG9K48 CTXBBHY06
-YVTBVZBKN CT2UJWH10
-YX25TT42A CTWX5L0DX
-Z74JEGIYA CUOYCLMSS
-AQWPWBDEG 9L7EU7Q95
-AQVHM6B8E 9L6HIABSM
-Z7TLCCQ7B CTZJS0JL2
WG9P7573F -5QR6EHOU5
WG9P86GR4 -5QR6E9TD2
-Z86ONAQ2P CTJB52LZN
-YVTBGBN1Y CT2UIY4AR
-Z7TLYUZ3R CTZISAJE5
-Z77B5ROZ5 CUMH1GCKF
-Z760DE022 CUNNBXPIS
DTB1PZWAL 6O14XFZI6
DTB1SKGWG 6O14WUO95
-Z743EH39T CUPCNWEK5
CRD0XHPT6 -4WD7WN9K8
-YX2S891OV CTXB4HFVJ
-Z7452KZGD CUPASLQW2
-Z743FFU6A CUPCF4EL8
-Z760M14P0 CUNNBS0GX
-Z7448S7GV CUPCAB7DM
-YX2V0EUIK CTXCVRLLV
-Z7605BXHY CUNNAGMNU
-YX2W495NE CTXDH80BL
-Z743RXQ6S CUPC955OW
-Z747CF9LN CUP9ZF1CM
-W5L34YXGT -DLCIUHC16
-Z74J9VJCV CUOZHSTF9
-Z74RHOSXA CUOR8LC5W
13QLDI0MDF -3IJ18P3M6
-Z742XOP30 CUPCP3PJM
-YX2SRL63J CTXBCCN9J
-Z74RLKEM9 CUORFDOX7
140L75BHGL -3SLZM5CZR
-YX2VQVA03 CTXDG465Y
13RWXJM9Q9 -3I1V1TYE1
-YWX9TF3F7 CTTTHNYHM
-W5JH0BY6Q -DLH0D6EHB
-W5JH6N4QB -DLH0DP9NJ
190U1HIRQ6 -V0JNH3F0
190U1I0ASF -V0JM9IWZ
-Z74R83TF6 CUOREC8IM
-Z74RPZHFO CUORA1A5M
-YX2VDE2QH CTXDEU9N4
14GHZQD4OS -38ALTBZRP
14GHZSKCR7 -38ALSF1CH
SFCPI7PUS KC61GWO0
-YX263YRQL CTWX6DCEB
14O937X367 -351CW58LA
-Z74IDTMTR CUOZFN1SZ
-Z74I2WBSH CUOZEBAR6
-WQG3NV9QG -DN5LPHKSZ
-YX2W4PADS CTXDFJMYO
DTBV1DIMS 6O250K4UZ
DTBV3XPVV 6O24ZYWBQ
-W0BQR0TU5 -DL2IHDJN4
13QLDHTNU3 -3IJ1BI9KV
-YX1QG8PDC CTWN6CZ7T
-YWXBHWKFI CTTUI8L8D
-YWZKQZC30 CTVA9BL3O
-Z74S3765R CUORA911J
-53ZYC1U92 A4XZ85E5S
-53ZY4X6XC A4XZ7ET14
SF7YLGRX4 JY279JOB
-H3B6F8885 -9FE531UZV
-AQWPXM34Z 9L7EU8A5Z
-YX2Q2PF5U CTX9YGLWY
-Z745J7L2Z CUPB0CVWE
-Z74R9IZW4 CUOREXH3E
-Z77BWJKOR CUMH1J5UD
-Z74I7KA7N CUOZEO5NN
-YX2VMCTG0 CTXDFTZ0F
-Z74RA7M3K CUOR8TDSD
-W5LGMON7X -DLBH1DEYW
-W5LGM5MTT -DLBH1BR06
-YVTBRPHBF CT2UK22ME
WYQFSW658 4O89S5CCW
19 14 0
102WCK7CD5 3SHH5ZEQI
FQEC29PCU 7O9ZMKLNA
WJ48FNR5B -5Q5OG4RDQ
-B9IIUGE31 9NL0MT9LA
-QO8EFUTTU C5TT3PJMH
-199DZI6RK0 DJ7AY5AWT
O69H781F5 6F37Z77FV
TA472FZQY 5GZWCG4KV
-17LNWPAT1B D9JIRGME0
-15WT5K691K DCDTRCFDT
-XYN2D0U3M C9611EAIZ
-J761VUH86 BIB21266N
-VIQBKD9AO -DJBPV50A9
-VIQBGHK54 -DJBPUSRLE
Z2FS73EUT 4BW9RBIKA
Z2FS168M7 4BW9SPPHE
RDM5JSJKL 5VJBMYG75
K1M9RK8GU 725Y5IOBF
LCHUYW8CA -7M8OFBDIP
IP84ZM9AI 6P9Y3HVMU
YO1P4TKNB 44GKVCAXA
92NLDVJ5Y -9CN60UER7
GEC4X7R6C 7LAAQRW6X
GWG7ZQK20 -8A9LLX38C
-S219PK7TB BNTFRB7AG
A3934OC0V 8EOWYBCBG
5QB9VKOQ7 -9RFRPSOWR
5PWJ7XMRS -9ROHEVDWM
ZGTSRW25E 3XS1HIHXY
L2AV38M20 -3KEA66D9O
SUDZ1FIJD 5MA9RWI3Y
-MPKKYO75D BTIWH2NTX
-FU115HLWH B76POBAVN
J9RIOV61W -7XTF56Z81
HDK1LIRA1 6VK8D84IH
XMCJFPM8H 4NQVHPZC7
XJLH54TKZ 4JIXQ7A39
4URCH7CTC -9VG81MLG5
-13O27SBQ4H CUK8RRXN0
-1408F64KU9 CVTUL7K8Y
397EJCYAN 987FWM7X8
-U8SLO3ZDJ BWF6VKXPK
L2AV5A5IO -3KEA5YZ1N
-5QIQGNSH8 -7ZYFODAJ7
-A6WT4NP3M -BK63M2HE2
-J6ISX15PE BHEZU5LA7
13DR3QY0ZX -3N9AEUQUV
OL0QOJ2E2 -72VNDTIKJ
YO1PBXK75 44GKIGPDX
-M7WLFPXBL AZ71CQ6NH
4V8TFY0RE -9V74OROLE
-M7WL9E673 AZ711UX4I
13RBJMLCE6 -3I9BKUDPN
A3EBF1RF0 8ETLQUGNZ
12B70Z7KRM 3HPZ4YRB3
13QGAB4RG5 2DKWHIQ5A
-TJW63VJKW BTPJQPY3H
-TJW5XIQAH BTPJQ1051
39VSK7HM1 98FVK7777
OPV1OGNX2 1AQ6C2TDQ
L72O94ZQY 6W8Z4Y0NQ
TZPAAESZA 5EKBPQRCG
-EFIIEPEGG A1YQSERVI
-PQXDTFPL 9OG1HPN8N
-PQXIG62J 9OG1I7SHH
UKLJW39BG 5A65WXS2D
UKLJT0S8G 5A65XJE1Q
-S218BCDKO BNTCWN2KG
18YV8OZV68 5UMF2MZ1
J9RIIKXY1 -7XTF100DH
-U8SKAHW76 BWF3W4VH0
CY96O71DG 7MMP1MSQY
-17LNWCNOI6 D9JIQ29QE
-87A4N8F3Q AG2MWX1V8
18LWHV71H4 -1H51Q1W19
-KWCUV1T4H BNSUMI21L
O0QXL6QXM 6G9IHYK42
UF1WWCJ2D 4SHPTGQI2
9JGR7KD7K -9AHSAD9KF
-XYNO90YIQ C97209DM9
-XZQE62ITX CB06YHSEM
W4H0LPRT9 4WJ4TQIF6
GE4GDMXB8 7L0DE732C
Q5EXZ02J7 63JUMUDJL
QQ1XQCJ4T 5WIC4SFUP
13XW34EGIA 2ZRBI7CCZ
RDQP2D6DV 5VUGMTCMR
YO1KX70VZ 44GBO57B0
YO1L36M5B 44GBMS22G
-TU858VG3Q CFBGOUPT7
13XVK1OWHO 2ZPQF6ULJ
MG5FMQD6T 2WY78VZTP
QRALGSAIZ 5ZG9KSRDG
-6DHQMZ9UZ -B6B00F2HX
-K9M7HJTUU -9SI90Y2W8
-89MKUQJUK AFR9V70KP
D0YKX69OD 7DRFUWR6F
24 14 0
DJP9NHE51 -5BCQZF7SI
GY5VT64R6 -4LJ2NKA1G
GY5VTGOEE -4LJ2NHWEI
-K3M2JPR42 -9RUE67UKM
-K53PFBY7E -9S0FKVFAJ
-KJEA67RR0 -9TM9WP6SG
-IMYTUFQXN -9LUU108EG
-IMYTXK0TE -9LUU1D3LA
N8IWEVY9K -2WEG861YD
-K542GI5PJ -9RZYTA6WS
-GCOFDVISD -9C9IVMXUP
-IJ4OHELLG -9LEC7452K
-IJ4OIE8QR -9LEC788K0
-I676J8UJW -9JWMJ3YZZ
BF5K6BJ2Q -5Q02KAEUJ
BF5K30MV8 -5Q02KWF13
DMAEBEHGH -5AUAGE6XR
DJP4XICR2 -5BCWRA93T
-GYUXFB2YF -9EWHI6S1L
-G36F4Z61J -9B6G71D6O
13OHT7NO7B -3JBHQHSC4
-GCLO7F7H8 -C5NKZ8I27
GQY184TE4 -4N5P8SBMJ
-K53P0N7FF -9S0FNTK80
RHPL7MCBN -VXD2DJN5
13RX5Y92VS -3I15S0W60
9WHYVGGIR -98TF86MYH
-H5HDX1GDF -9FN7151TW
-G36F6B0BD -9B6G5D02P
MU773GUEV 4A4OTJF45
R6LPPLDN4 -144YBF2QM
-H5GGZ7QWR -9FO80L6DS
GQY8G5XR5 -4N5EEPKKE
ENCX6ANCC -53CNJPJCC
ENCX5XOXZ -53CNJS7BE
ERAQD4WP6 -52JLDKZEO
-H3ABEQGHY -9FF3SRSOF
CMU0KFVLU -5HRGUTGOO
-G0U735UJ1 -9AWHRLKIB
-IY3PJCA5Q -9N4U32C0X
-199VRRNHZS DGXOQM0YQ
-WVE1EW9E2 -DNN9SHH88
-IJ4RJFKIB -9LE8JL10R
EP6RB182P -52Z3D70FR
MU80PZSTJ 4A6BQL02L
NFEWKNTFR 42W5V0WTQ
1924HID2N7 -OB6NKJO9
-WVEL71TAW -DNLPQ5CDJ
-IY5L3DBCK BGN2IQTJN
-FQMU4C51U -99OZEM8NG
-IY3PLG9TF -9N4U26W8T
ERAWNC1MD -52JD1WI7Z
NX41RC1IN 3WHORDSKC
-GYVVPG60I -9EVFD8S42
ED69638RY -55FPWI8CE
D1OIH8LDN 7DOWCCLEX
-IMYTXXEZT -9LUU1EMY8
-JLA86F8VD -9PRSU93NK
-IKH921WES BFIKIH9O5
-IMZB18IG2 -9LU9GG5E2
-IY4BC7QD5 -9N43MGLUA
-19AHNHQA4W DJ6BDLKJ6
QU5ER8BSU -1C74SJ80O
QU5EQHSXY -1C74SZE6K
-K53PFHSDD -9S0FK8XQB
-IY483GK9Y -9N47KC9PI
-KJEK2JKK0 -9TLXD2YB3
-I9SJK7QG0 -9KBJI7159
GY5NRAPAP -4LJEVFRGZ
GY5NRRFYJ -4LJEVBZJO
IF05QUZOW -4977HKZSP
-K8S12RSZU -9SEUQIDEG
-HMOHH1GBF -9HOCA7OXN
-FXX1PZ7AX -C46BZICZV
-KJEK2SUF1 -9TLXD4ACX
I21WFA42T -4CB7808KS
-URMKZDAJH BYGSGE4VX
-UQPW040OH BYD8SV3FX
-IMYTDQ0A5 -9LUUQ1O4U
G302G56M2 -4SFHWMVLW
F0HOFIVK3 -50MP7SVFD
F0HOF5I8S -50MP7VNTC
-H3B8X33B8 -9FE2AFWVR
14M0VO90FM -35Z1CQP9G
14M0VPV8PO -35Z1C1VQV
CMTW23Z37 -5HRM09EVX
-VLBGSL5WJ -DJJRRCOVT
-VLBGSFLR2 -DJJRRC7CO
E7VC3TRJ2 -56IHK93ME
E7VC3EMWB -56IHKC5Z2
I224KOS4G -4CAU0KWS9
-IY484VQVB -9N47KI1PH
N1KMZR8TH 47OYEG1GB
-K8RO8XVNJ -9SFAM8E45
-XA2I0B4M -7B6GV4OYG
-JGFHGKSVI -9P7Z29ZDH
-JGFHF9YCV -9P7Z24NV8
-F8PS1BFFU -C216E7MXT
-G0VBINPHK -9AVB1UWHT
-WHRH3OICI -DME9EOYYT
-WHRH300DK -DME9EMT1Y
A32HJEKQQ -5YQA2ZUJ3
-I9RW7XE4A -9KCB39QA1
-K53P6QR66 -9S0FQ2VW2
13VGHMMLDA -3GP1QFZBK
WYO23TVK4 4O7DNTB99
WYO2EAKX3 4O7DLHKJP
-IMZAK2PVI -9LUA4HQRC
-WDB6M61PO C4PB054CD
C8I5OJZUW -5KHXPY23L
-FXWH7EWID -C46WNTTC4
-I9RTF5YS7 -9KCEEH47U
-IMZAK6DUR -9LUA4I66U
N8II5UA7T -2WFAOAH8M
-WTCSW7NW3 C6FPPIDSW
13RX5TCB1S -3I168ECHB
E3HXS2OLH -57EBAX2ZW
-JAORZ2D5M BHRVK4D2C
-FTDW0RRT9 -9A0QBMZ9A
-G37J6DIAI -9B59Q8DC4
N1K9YNA9F 47O883UC0
-JLA8FUFGV -9PRSTW8KM
EWZKAO2ZU -51D675QC2
-WFKGHHFK -7B5KTH14P
GQY8GYI6V -4N5EE5MOB
-GFA70E6O6 -C6156AHV3
-WNA3C8ZUW -DMZ7RBH4U
BBHVQXA92 -5QO9Q9F3O
-J42UX2RRW -9NSQSNLRF
-WWW2YSL4X -DNRKNCZX0
-J42DRON43 -9NTBXJ2GS
-19H6R15NQ2 DIX5R8838
-J7OD23FLM BHKHGMPQD
-UNGARNYLG BY0EP4JUJ
AV0VMUK50 7HR4Q41HR
-KBH3BINDN -9SQ94OIR5
-KKXJF9JTI -9TSGHTA11
ACBMXFP6U -5X2SPOR6E
-BJMUO5NRR 9OW4PWS9C
X2JLBEG77 4P7BBYM9K
-KIAVKEAE1 -9THUSQI6C
-WNB85TSNA -DMW0R7YLE
-K0S2DEQMP -9RIVSVFFB
-WAIMVYT7D -DLRAA8KTW
-K0SGO4P5J -9RIDWZFIE
13 14 0
14QH9BHZYB 2P8LXI32Y
RK7T9QSXI 5BS7CAR41
LYXR3BW04 -7INSX8E7T
LIYIDXL89 3ABSIDVI7
-11YGHPD663 CYX29Q4UB
-W0FREOI7U CJ706QO5T
12I2RLPXDZ -3Y51ESITU
DUJ856XOD -8SSBVL3XX
-GI724JM9A -C6TPG1106
-GIRHNTRV1 -C68PQ3TMW
RR3I7FDDE 5SZ0MRA8N
14MH9QSTV9 2D00AU3ZU
-VSIQ1V8IR C2GJ04S8X
-W1CG4OZ27 CL4IAXDK0
LWX97N3ES -7MWHQDP26
-W1NI5WD4C CLRLXCCAY
RK5U5Z4TL 5BN3XWBJT
RK5RNDKSD 5BN4E16EK
-W1MIVK8OY CLPUQTBR6
-W1MO1D6HZ CLPV5P7R9
12DV71OK7S -4A9ZLRRQR
LIYGIA4SM 3ABSX9OKZ
-GI73FZ9IT -C6TUTL88D
N7X4GBFZ2 6KGJRWJ61
12IZZ7VWGW 3ARSTJKEI
P80M0C20Q 3524V4TWP
12J437183H 3B339ZG4S
12J40975KD 3B3466R33
P80LLAZMR 3524ANJY8
20 14 0
11IHLGLDPG 3FJPDI823
13O2LB0XVC -3JH65AA5X
-TQZRMU1PZ BUHH5H3Z7
-OPQIZ7VK6 BAG9QV3W3
KBP0VIP8Q 70NXXYFBH
-G6WR8F9Z5 B7ZUE25ZO
MQGLEAPZA 64EOCH0TO
-RMW5MX6E8 BM5DWLO1E
-10T8FH60B5 CJW1JTV59
-7PJYFZLOT ADQAER032
-1158VX20WL CL4XOVJ7Z
12V7Q2IZD3 3BH3N1CD3
-WOXQPJCQ5 -DN431CJRR
-SJRRSXNSQ BPRI4DNV7
12A37YQ6U0 38WQ9EXFU
13EF097PRF 35LDLCT6R
-JSCWU0M2Y -9QK84N9GV
-PXKOGTCDX BFCXIDJWF
ZL431TZCB 3WRGO24LT
-TI98YRW97 BTJ4ILBO1
PA3V46T4H 66RNTJOT9
JOD4MQRZC 6KGNX905P
O6UCIBBP3 3STRE9YPU
9Z1SIU3BI 8F7TPUBOF
S1H5YMKLK 5PBG1D2M3
10KIQZ6VWF 3O5G55ACC
-SAXNOUKHV BOSMCHJO7
JM081BOJ9 74H0T8BII
L5ECT1R12 6CWXFQIYC
Z9E9ZSUGW 3ZIP48MAQ
NK1JH37Y1 6IODSCZKS
-QTCFEI72Z BIVW9MFBY
-WW08L6IP1 C54VDEWVO
114B0WLKGC 3J5YUCNY7
IG1A1JZ4D 7AKUIOJOT
12VE2RW79W -3TOPB8PYL
9PTZW5C3I -99OC11DHJ
-TI98T8PK2 BTJ4GW90J
XHMPHXO92 4OGQAM5UC
-TUERZT6WZ BUUSILTOT
JOD4LXFOL 6KGNWYBWS
-QGQ16B8VG BHHINQYJW
-QGQ12L1SR BHHINC2AY
S1H4UBP9L 5PBDCTLJ8
-SAXMCP8XS BOSJGYS4S
XW365B9XU 4L9Q5YAAX
CP8EC5MYL 82P81NARS
PLQLNVT83 66KDTTEZ6
11IHSVCKZT 3FK9I953J
ZL42IILAZ 3WRH0CNSK
D0YM68FQT 7DRGEVRB9
VTYDZLIMW 4YQLIHUT6
-WOYPULWYJ -DN1AZADDV
-NLLBVDE0F B4TKF7CQ6
-WK9NMOQ3X C5GF68QB5
PKZXREYF4 64X4A5IK3
11MJNLG6F9 3EIZRINSM
12RU1MH3VR -3UWCWIQMU
-UYZ9XOMIP BZ9HE2PAE
ABVJO1VD9 -96TSJLDLE
NICVMMBEB 2CU8TTRZS
ZZ3S2FT4P 3TEME7DTO
-TO4CT6FFI BU64TAGJ7
-TO4CNGSFY BU64SO1Z8
-WJGPNZSVK C3SOQ6IYE
-QGQ2HIIKN BHHLCOWAW
-RMW71P3NE BM5GPE7LC
124MGXZVJI -42HD393EP
-RM7U6ZIXU BKT0015RT
13F1DWW482 -3MSKNS1YO
13F1DV7BEQ -3MSKOE1MC
JB224O7FA 6MAXAPFVX
9Z72CK2CN 8FCIFV9RV
-Q5OT6YAE4 -D27I8BXRG
-7HWEPIY7H ACYC6F4CA
C6ZNVJCU0 7PVOVEE43
-QOE4MLRQ0 BIC7N9W1Z
27 14 0
WJXJHVEQW 4CDU9M66T
WW5JW4GM3 49PCNMANH
-19HQ1O0688 DJ7C7NHSN
WWDAJV6O4 49U7MUJGR
-J72QWEM77 BHH2R8V4N
-J3S5538GW -9NS19WK3P
AUCWZZQJ1 7FK3A11UZ
-44BEK80Y4 8PLIE3RCG
18Y9S3QGCC -WVOX90IO
-1TFVGI9KR 9SQS7S8XD
-1TFVH5DH8 9SQS7UQC6
-J73Y2SQXM BHIQBRIJC
-57ASUWA6C 8V4CZS457
-3ZQYW65Y8 8OXZ2S3YY
-J7LO7AZM0 BHK149KYH
-19GB89359P DHW6NOVZJ
-193OLT7T8K DJ1277XXS
193MWIBG98 -8GCZPOT9
AUJCL3U7K 7FQAHGWKO
-195SV6WCLS DJ37LVT1P
-19GKZFOHK9 DHY9GU3KY
-19GKZFQ6O9 DHY9GUG6E
-3UDGS86P0 8NCZCAZJE
193W2ZVFES -LDR709OQ
AWZR47W6J 7I3R0RFUQ
-19EPCJ6RV2 DHS2564BN
12CNV7CLUC 38QO65FIA
-1U0GQMDDI 8DLKC8MD1
WTTRUPCOP 4A7UBBJDX
ATOZ8M485 7INPJU3AJ
ARPI9XEC -AEG0UENEV
1915B6IXVO -V2ASWX30
-2WNJHV8FX 9WFFK1DNT
-2WNK3A72Y 9WFFN47Z8
OVZNSJ99D -93AQEFVG
-R5T0WPGX -AIQM7IRPX
-1Z454B8PY 9SUR7STYV
21 14 0
-C3ZQB4SDD 9RHNNROJZ
O3JWILDBW 3U2T9V1Q0
NQZHWPW3N 6FWMU0VGP
NQZHW797V 6FWMU3WKS
RDZL10JGY 5TKGT640S
-F0JJVVPY8 A5GS459GJ
7UI1R1A8L -9I8072AHI
NG8BH1SCQ 42LRMVC4M
SB5TGLHS5 5NJGQR3AN
117ZR84JG0 -4CFFGPLM5
-WE2QPP3AE C4SD8GA6O
AISM22O5C 8BR85BZOX
-UMR9OU8YK BXXOXRI4I
S385NURQA 5OZUEDBQL
RDZJXZ8GD 5TKE50X4J
-SQ2CI2GA5 BQG8UBQQ1
-T9HMF9MVI BSKOTR08R
AISJCGV5Z 8BR5M5HN5
-OSCRPFFA1 BAQUZK4QC
7UI218FEC -9I805CQK7
-WGJF03O4P -DMDQHV5IG
-TYODSOY78 BVBID32E7
QKIWEVQPI 5YSBQDYNK
-TVCERHP4R BUYJ4YOCX
-TVCEQ8HVW BUYJ4TR8E
-BSXQSHWJM 9Q2YD0BR0
131VMPR5YU -3RGEJ6KUV
-VABUQBYBJ C0HQBP306
-BSXW3KFXQ 9Q32PODYL
GEFU567AP 700K6FLGO
E4VMVC7LY 79L14WGR3
VRZ09ZHZS 4Z5GI1Q2G
-19H08KW6H9 DIYIU0CVU
X6FGG4SIL 4OCMYZ6J5
-C5VAUB3LV -8U2ALVF62
L4HOK1P7H 6UTAXGT5W
112UZVAG1Z 3JJN8JG0L
112UZW2036 3JJN8CGL3
WNA1820N3 4IPDM8J0F
NQZJ5EOXR 6FWPDUV6V
NQZJ4V951 6FWPDY109
-SQ2CFY0JG BQG8T2TAK
J9LM31G75 74V2DUK2L
11UCLBAIQR 3CJILKGNS
A56GY9WH0 -5YCQ2CNF5
-RPNKH4YG0 BMGC1ZND9
A56C8U3N0 -5YCUISHI2
A56CDSC2R -5YCUHWOFA
1291AF7795 3928JO89S
A56GL103X -5YCQB1DA7
AUTXB7EBC 7HP4BC41P
-TYODNQTDB BVBIBIW2V
14MP8BZR2M -35OYW2PSJ
14MP8EXQ0W -35OYUTEUS
11UCL45S0X 3CJI3URZK
-8VSY91FCC AHZHEUHTK
BOZGL7HT5 -5O65O80QW
-F0JJ64B14 A5GRCBEMS
YUQ6P3VK7 42XJ1HP0C
-JWD0W1ZMJ -9R0XFDV6U
VRZ02ORL2 4Z5GKR1VU
NEALCAJMP 6HYMPIJTX
-TVCESJM4S BUYJ6TSRN
-TVCEQY4B7 BUYJ6NJGU
ATP9EKCPD 7GLYHKE4N
C6ZP1Q7I8 7PVOQGN0L
NKKDFFLKH 6GY7YAVKX
-UW92L69B1 BYYRA0T86
10W9OSIMVM 3L7LTWDNO
10W9OSY69G 3L7LTSGRV
P6TNJAJQ4 67BP515EG
J9LKJLHT0 74UZVBW3L
-FPCPMQBBH A8ICM1G7N
-VABT8EGR2 C0HN5MMDI
-VABTHHY5U C0HN6M2FZ
IZ7BQSNV7 6NXAM87K0
-92PRO6KEZ AIOCU0PS7
-92PS7JTHL AIOCVYEFK
-ST267X5KW BQS4G7IZ3
-C5VBDJE2V -8U2ALSTBK
A56GSLXKY -5YCQ3D21B
S386Q7Y0O 5OZX458Y5
12L6V7L15T -3X3Z4RGCM
SB5SENE9N 5NJE0OZ2F
SB5TFKSA0 5NJGQXUWI
13EFV1N5YD -3N0N3WW2E
A56CSHFCY -5YCU5TOY9
A56CJ7BSW -5YCU7HBDE
YZAURCHX2 41VKGBN5E
XQ3VFFNKJ 4JYHIJTE5
S5H9WXE92 5OKZEQV4G
KLZ05439S 6XMUKMLTR
-RPNKJ740N BMGC295VJ
-SQ2DTPRVX BQGBN3IFK
L4HPY5APF 6UTDFVT5X
-UW92NWOT2 BYYR97KMA
-Y8BM78U0A CBXJBTEKB
NG80Q1RPC 42L5L4O27
-63HTC1ZMQ A8KSD9SO4
-ZJWQKRRU7 CUW7TW8DW
-WE2QNGVB0 C4SD8FSTI
O3JWNVTOH 3U2TB4N1F
8XTRSODMU -9D9AWM3WZ
KS2PZQJF2 6WPKXX9AJ
7C0GYX9Q8 -9KJ2XYSP0
11MUFNUW4W -47ZO9FY40
1291AFEEKA 3928J51KZ
QXIG7NJ2U 5WHZBTK7I
C1YIB3X4W -5LQMZ52SX
-FPCRQ7BDG A8IEYWK67
UXGFSIQKA 55E895ZSJ
-TVCES3EA5 BUYJ58F99
-TVCEPU8WR BUYJ4ZL9K
G3E7HZP4P 71DL40OHN
-CUZ9LOGSV 9UWM4MH42
-TCDRMLBGF BSW2141MJ
-TCDRPY3Y3 BSW21H85A
-CUZG6CDWS 9UWS4NXFP
9CX0NOGCV -63CH7L6OM
W3H84GK00 4WQODK5CO
5L5B7BQDZ -9S9BHG0VG
9CX4GFNFH -63CDN33OU
-171KAI4USK D7EDEQWLH
9ZDGWL3UW -98G2BWQ8Q
-IWL0Y4U5W -9MXW67XPU
-19GHSUK90X DJ13EQE9G
-K0CQTEI00 -9RH5SSJUS
13S3RR4HU7 -3HYYT0U1C
-KFN0X66FW -9T73IWKMA
AMSFMPALX -5V6WKXHYC
-IWL0ZLQ0C -9MXW6GQV6
-W61NOFTRS C3X5TSGEY
13S3RS1OI8 -3HYYSQB4W
17 26 0
S9BHHKIV8 -6KEZ4UNEO
-V361LN864 -DHYC998VM
S9HW03TD9 -6KGIDQVAP
10N3SI7GS2 3Y29AJIKH
10N3SD7J3C 3Y29CTSNI
FYV77R4OI -45IT5T23L
7VX535YDS 8MM5VEC6T
C5IKBQ18E -90VOMMWAI
C5IKNLGHM -90VOL30D3
DFOK4144W 7ZP16YHDK
S3EFGIS6S -6G4WPWVR9
10JDKGZTCY 3OFOF5F08
-D5LHYWGP6 AY33NCCD3
192YGIDXKY -3UM7LXJ9
S9GYWXHQY -6KGAWHYLZ
S9GZVQK0A -6KGAULTRC
EPD0X91SQ -4GEGX23HQ
-R6HNHA78P -D625UNC6B
S9I0AFPBW -6KGJL8L06
-E3RYSGO41 -BYHTUV1QP
-E3RZ9M1V7 -BYHTWJ8QT
SVF4P1PI8 -6ARBQU5WS
7YNPIYZ65 8OL93S26F
K4RZ3ZGXP 3U25SC75R
OFUSLPHAR -SJF86OB8
-VE3ODL0F6 BZF3I2G6K
SVF1J44QV -6AREG12U3
S9HBRLVKY -6KGDRF4H1
-JN8DK5IF5 -CGL377B41
LS391PWOO 6T1J7KAPT
13B6XXL5H0 -40VRJ30Q7
-D5LI86IMK AY33WFOZT
S9HDUE13U -6KGEDM0VE
140GB0Q1Q9 2Z0MD6ZW3
FKRUSXJQF -8KBM3UJEE
441KW4ACY 93J0T1V65
-107QNWFB9Y CHMK54OVB
S9HT5PS53 -6KGHY9S4Y
16WZ5P8YNY -2MREWEF0L
HWQ6IWG2H 7DNN4X7PN
S3EGRNIH6 -6G4YK9BNY
MFWEF6EU4 6PC8U8CS6
-D36Y210CA AVU31SZFT
-R6OFTGMV9 -D5IQZEUKU
P2QZR7EGE N69FKYEG
MFWLLDW47 6PCMQGI3L
S9BHDDVR7 -6KEZ2SHTP
FYV6U2NS9 -45IT935MW
11 14 0
134S2OCDEW 38BVUS5MC
134RTKU0QC 38BYN7ZER
PF0S6JXES 64NXXFCO7
107U6QWNBI -4VUH47DNI
PF0G7IA3M 64NY2HQAR
10BK1I3GY3 -4LWPTAXV8
10BKH4XQNP -4LWLIHRV6
134Z34CIZ4 38X8SQ7K9
PGF8HWERJ 67S3QNIUB
107VYUIITZ -4VQITOGW8
107U5M19FF -4VUISW2EZ
107UFYN3DD -4VUG77O9I
10BK7HZ1UJ -4LWEBWUIT
10BKJC1O4I -4LWB2PPD5
134YVN2I2P 38VDKPW1V
107UI8ZAA1 -4VUE6ZSQF
107UA0FAMF -4VU7S3WJE
1350DWLUQ2 3900CQI9I
PF0SA82DB 64NW09WSW
107UC8SLLQ -4VTZBZ5K1
107UO2JEGG -4VTWCXHHI
12XNJ4K7M7 2NQF3WM75
12XNYK5XYK 2NQ9WRLAD
13502BHQ9Z 3901AT8II
PGFEH2GW0 67SFX9JZJ
PGE7KMXSN 67PUUU8V7
10BK87WKOM -4LWDUHFGS
10BKIUOZS8 -4LWAX6W0N
107UMD569Q -4VTWN6EC1
107UE2HJ23 -4VTYQ9PZF
107WKKAU5S -4VNYUO207
PG7YQJVM2 67C0QQK28
PG7MA4PPA 67C2U2E8Z
107WYW4FXM -4VNUX78I7
PGEU2KFWK 67SC1JOH0
PGEYS1ZDQ 67SJHAIMX
PGE8WMU7B 67QXL45J9
23 26 0
Y2PO1TS0V 4GUFOV2II
-BMM9YBT4R 9PABO6WU6
-JVIUWV49P -9QWXUA03Y
FRPZRSVAP -4UV91M5P9
-ASG5DMESK 9LEL25J8J
-14MN1Q2PLM D3QWI92CN
-B6WLVJRLP 9N8XRUQSK
J9JSUBZS1 6TYKQK2GD
7YC0O8ZDD -9HJXRHY9K
M2NALOER3 332YQNTMN
-IZD9ZB6L3 -9NA1815HT
CQC8KVQL6 -4WL5IBNGB
-BI90QTKP0 9OQ6PC5NW
-JVIH207RE -9QXEZCV4L
-JVIH6P81F -9QXEZVYIY
-CFLSDDE0P 9SZ61DMD1
-JVIH17C6S -9QXF03028
-JVIH6AVD7 -9QXF0NQJF
-14MBLBHLP4 D2MURTKXE
-JVIUYO933 -9QWXL9GWW
-FQ7NKSA98 -C3ONOBGSO
-JVIUUTV9Z -9QWXQGV1K
HGB6M340G 72Y6RTSQS
MBBSQH2GB 2Z6SNPLJR
-JVIUXJCJB -9QWXUCL0Z
-JVIUTE84T -9QWXTVP8Y
-B6XTOFYZ7 9N9W61VSL
-B6WM1IU1H 9N8XSMK1G
-B6WLYHTRR 9N8XS8J29
ZHRT5XVUU 3XJOEILE6
F9VIMBBXG 7D9MKLYN7
F9VIKP66I 7D9MKTF3X
-BBOGXI0RJ 9NVU0UBYD
-BBOH096Z5 9NVU172LG
18JWK3GLPM -1J5YLLH4A
-MPWRWTYD -AK4Y6HHEG
DHR56VJ74 6QQ7DN0HT
DHR58SXH9 6QQ7D708B
-14JUATWFPO D3UU3H2Q0
Y2PO0JLH2 4GUFP91ZG
Y2PNYSB67 4GUFPNMH2
4NS1SSA8 -AH2SB7ZQ5
-JVIUU2IX9 -9QWXTYFZE
-FCFWNXI5O -9807J1VPV
-N082EGGW -AK5SHNO0Y
14H2855WTP -38305ENR1
4IWGR473 -AH3H5DLE1
-BYYONO4W6 9QV2D1SDN
-IZD9VXPTC -9NA1EPBW3
14H2JF87NW -3821R0G0D
-II0S7HTZS -9LAJFYC8C
-V4WXXL4H1 BZWMMJF01
GD4XAXPT0 7862433AU
-JVIH7MZY3 -9QXEZZQ4R
-JVIH12IH8 -9QXEZ90A8
-14MBFHWOY0 D2M9TPLMX
GR2DT35L0 76BSTIAG2
117OJTVNF3 3IBL408Y4
HGBG6R2LH 72YKVPGE4
HGBG7AXEY 72YKVMRYQ
-2YAZRKJ6X 9WSU3M8QG
-WFKPDILGO C4Y3Q4PUW
GR2DMWFEK 76BSU9WNV
YQGLI6247 43WGHQVHQ
-W1F92NSRW -DKZHCPX12
14H288MK8M -38303YOYS
149LRUZFAF -3B4UIUSUB
-N0BCXNU0 -AK5SULC68
-WSXJ9L6TM -DNDJD7WKW
DJL1H7KFF 6QB0KKTBR
M0JKYHG5S 3402ONTTV
M0JKXZ285 3402OVTX4
-U9YL007I9 BWJOAK0G7
18JWK62VK5 -1J5YIXSTB
18JWK40B8L -1J5YL0E4K
31 26 0
-Z1QJNH81T CF3QOP4DM
-Z1QJKXA8J CF3QOF6OE
-FGMQEEV8 -AJBR9R1AF
FYMSPW133 7A2EXGWSY
FYMSPOOOD 7A2EXHV9B
PFON07SJP 64JTAC70S
PG91CT6SK 65Q6TLXW4
1532PV93N0 -3EZK2HUP8
-YQ6PFRAPC CDTBFY41N
-F1MIM702 -AJAA8NDAT
-Z31K42SVI CDGHPPI84
-Z31KOH2EJ CDGGTCKEY
-Z1RWVJYLR CF2EFTG7D
15EHK010O4 -2TCVELXRD
16ISUAO4H5 10W3SP5ZF
16ISUC46NJ 10W3RP9GB
-Z31K2HJAF CDGHSU4IR
-2UT6ML2L -AHX6HZGK2
PH162EGLB 67CWHDOML
OE8B98NPZ 3PYU7ZDBI
PFOMYJCU4 64JT69UDA
G0IETLXNC 79TLHV80G
G0IETO5KF 79TLHUXL3
PFJN1NH9V 67MVI0DFO
PG68FVMEG 65KCY8YCL
-3A2C71EA -AHZ2ZP8FP
-3A2F3A8N -AHZ300VFS
PFN6TVXHU 67VBIKZ3Z
-370RA4DS -AHYPD5Z3H
OE85UTTBN 3PYIUKUPE
15357PO6WQ -3ESB8BQRD
PH5O712NT 67MBRQL0Z
FOMLPCFWI 7BD75KIJ5
OE85SNZ8U 3PYIQFZR9
G4RN6CEZF 7MM5VZH0F
1532OPPXIX -3EZNF0C4X
PG68GVZJR 65KCYEZE1
-F4DU7XU2 -AJAK0YV5V
G21ROXZOE 7KCBCCGT9
-2KKRO2N8 -AHVW9MWXL
PFJ95NJ9X 67LYFG0MF
PH6FCSUB7 67NWKT6F3
G4RN73UIE 7MM5WRLOY
-OF3XND7E -AIN2EFCCN
PECY7LG72 64SXTOOZL
PFNU8HN5G 67WV4SJZ5
16 26 0
-TMQ7LBX8T BU0QYDRGH
-13YF7SKMX0 CZ31G9VAQ
17VQOK775W 18YVZJ06S
9MZRE3LTA 8ETGLFYTE
M9BIHDSH9 6QAWISCTF
-18WHH3SJ5U DF5XB4ILP
10B4FWCGI2 413PM6WCZ
-SFFHQXHZX BPADFDHVW
-CC1QZAOK2 9SI4U6V6H
-9K7C9CWME -BGTHQ47PF
CYKFFYWON 81XNBWU9L
193XB3FUAL -DTJU5YJN
-2O4LMIB93 8H8OSPV5Z
IWOKWTEOG 75P7XRAXV
54URPCLI 9KRULY6CD
KL7HVLQO9 3N99VWK78
KL7I5GX9E 3N99SC2FF
-CC27DQV7B 9SIJGQDGN
KLNTNE429 3O2CSN30W
-181UWINOOL DBC61VV9P
M3GD9NXET 6F4FL22LE
M3GCU09CU 6F4FNF07R
LT1O6OBX5 364YA9SWW
-6W8VRMKM9 -85LO5Y7GR
107AHUS1PP 3REWM9PMD
HB8XY7VJJ 4OXW0RMJK
-6W8UM0EA1 -85LNZA61A
UL084UODK -5YF649GNT
3GIYMJDZW 97OKEFD1V
LL1BFRJ4B 6U4JIJ212
BQFMAULDA -92UGJRKL0
HB8X6SAD1 4OXW6EJ3H
M9CRP6L6E 6QDBKH5SN
Q8WQDIER4 -6SE6GMU3C
B2N1SSPFH 7CCMGH1SA
-PN0206NMK BCZC72JZT
CX95UO6X1 80FX04ID7
-HIE7LQSAK BCRTY1871
16YSY2W060 -1T65A2PLC
-53072XMHR A55LHAWUJ
SZ6LWSKR3 52BR6HH6H
15 26 0
-B4B6OYMTC 9NS79IUVU
-5ZLQZZNWR -B3CYNLUEH
190Y1WSGTH 1WXI2L7S
-UAZLKWCK8 BV8FEHM1X
190YI1XTX7 1YHCCADZ
-9WKFTEZ6R AMPOOMJSX
MKHFA2SHF 6LKR604MP
N630M5E59 2JWVWOFFO
190XRBQQQM 1VWPQLME
NZR5SEZQC -15PT01X1W
PVCYAOAPM 32TWI1PQQ
4SHQKSQUZ 8ZXG0822Q
PVCW733VL 32TXIXPV9
18KPYWA536 -1I5RG5VB4
-UAZS1I0F0 BV8SUEM4C
4Y0FHH1SO 7ARFO2V1R
4XYPHB9X1 7AQLBKD73
18LERQP391 -1FSGTCOZP
190YNIPDSM 1Z05T5WL
18LESK7834 -1FSFX0S2H
190YN8DPN0 1Z0W7TSY
-13BPBHO0GW D1Z53760U
-UKY4U9CQ9 CGA1UOVX7
-5VWNZ8R8M -B4K42DF7I
133IESD17T -438YAC1A6
190YJU8Z46 1YNGLIUW
190TTLRUEQ 1I8FP28U
55EBT6Z8T -9W9C8FMTN
18KQ1JHOU1 -1I5JQHIL8
-13948073DA CSZD8SMME
7CJOW8MSW 8OYZ5OGNS
-CL9W1FG9R AW4WKKZPC
-13BPBW11GB D1Z540B3L
-ULJRZ6Y69 CHK2FHF38
1E4Y9CDS6 7V2CQD1XH
20 26 0
F534QEI0H 75H0PPEZ3
-QTCGU7UQ1 BIVZ143HU
-24LROHRA1 9SL0PMACG
-2ROEC6K3Z 9V1Z4SOAD
-P49NEH7P4 C12L893AH
LRW4L5ZKG 37P3178S3
-BVZM0AK6T -8STX3MJKC
CMX5SPKHU 6XUKYQFG1
17ZBVU48UF 16MDRKTNZ
GCFSCOQYV 789D4FCDS
14KEQPP7DC -3LR554OQ8
14KEQIYKQB -3LR57I1T5
JZ1RVKD1J 72JO4XGLZ
187T2FZV7R -1TVGJBFDH
-1J59FOVEM 9RBY54NR5
CV1VUOJOB -4VIVMZHOG
-17S6V7P6V -7CU9NV9VO
18SF8R8UQY -19IKYDNUC
VTYDNCOT4 4YQJOCOY2
13JIEIRB6X -3L5RMDXP7
13JIEJUWTE -3L5RLZEDT
-PE4WLXLFC BD6R2QRMZ
14UL9ZJ9U1 -3I4457FEW
18XFN9LB2V -11Z4MB01M
18XFNJ89UT -11Z45J3G6
-17SCZ8S0G -7CUAACKRX
12 26 0
-GA5Q0310U B8P00ZZGO
CHWR5NWV7 -4Y9CA0R1F
CHX1OY940 -4Y9A0PFV0
-R1S59U5BW BJSE7KVIV
-RE1CM95DT C7XYD68YQ
KPYBODGW9 6YSPDMBC8
7LQ6NUONY -9J4TME71I
8V3RKWCLP 6LA69V02T
-RDFSOKLQ7 C6QT55QEF
KPZ7CZF9X 6YUADVOSZ
-RDFRWCASE C6QSTYV09
KFJQOZM7T 6GHONAT1M
KFJVB25CX 6GHNZNQ6J
KPQ9UIFLI 6YESSIM2G
ARRP10P11 89NEVQMVK
KOG4X4DOW 6W52QCNK2
-RDFMF7BH0 C6QSMJV1Q
KPY61OWP7 6YSQ84AID
KOG9MFJ4L 6W53JFND2
7LQ90JVGH -9J4S0I4GV
KPYWB7PJH 6YU4FHWNI
28 14 0
SVZQV0B5 -ACDM4YOZS
EA25XTYNE 5FNFPEQUL
-1Z8XCARQ8 9TDAC706M
-2WMZR1SDK 9WXL2F2HN
X47H2TSLY 4MYSKNAOS
EHZV2SN5L 5EMAPL65N
-19HYSSSVN -AKSS44LVK
EA3F7Q2Q8 5FPRS6RT4
-1Z8YMHLKP 9TDAFEUOX
X07D5J44V 4SME04M1D
RZKV1ZBKY -6GUZO2SML
-2WN0L1PFX 9WXL6PDQF
WZKNDIJHF 4SESZFD81
WRHA9QG40 4UHCR6KH1
P27EPQ77F 5RNH5WSV
193TJTDWFQ -LRHBPLJP
-1O4CVTDXU 9S68JARZE
OU1WPAN85 -96JMQUS6
EHZV2Q4QJ 5EMAQL3YN
WZUCWMKHU 4NXVPRFDL
12AFT0LEVC 38WUNBLKC
EA24ZO5PL 5FNDVNCW2
-LD9BWHST1 AVNTTV6Z7
-YR28UMBZ9 CDWPXNFG2
-YR2977LAS CDWQ08AJL
AQHJXWM8U 7GXJ8QP5A
AQHK67689 7GXJGJIG8
32 26 0
KJ3ARV5AL 6NGD344CZ
10 26 0
G2HZ5Z5TH 7MVWNEQQ2
G2GTFZTBB 7MW2E90TO
-LRLXOADKN BOHZLOBTN
-LRLDIGVB5 BOH7IF2EC
G2GJNLSAZ 7MW3P93JH
G2GRA5WT5 7MW2NFFKM
12 14 0
KPQH8DHX0 6YERP2HLK
J2MXNS6Z7 45K50KD6V
7HQ84EFSW -9M31TXQ39
KPQGNY0IF 6YERRKIGV
1Y7M98HXA 9DUD9F02K
-R146MKB14 BIHQAETF4
-R144QADWN BIHOOR1M7
8UCRYAMYU 6KOCT0E2H
C0MY87SIS 5XQL5PI66
11 26 0
PGAAUPQCY 67IEHFIJ0
PGEMSHYAO 67QVA2OLS
PGA883UWK 67IET42CO
PGA1MDE18 67HGI057D
PGADD7IN7 67HEIZR06
34 26 0
-14KFLMBTQD D3IA0MYZF
29 90 0
WY5L8EEYX 4SPQZ70D3
-Z3MXPPEIS CDHLS21UC
WSOIZZF7V 4U7V69XFE
P0RE5B59W XHNZCMZ
WP3SH3SNV 4QBCVTYU6
WP3SGF18L 4QBCVZELQ
WU7LSML36 4A5DU8D1A
-Z2IXBHJB3 CF5BECKOQ
OXTSW5HKL -5S22PM1O
WY22C1VS2 4SPA8TB95
X0VLT3QMC 4S4QS8ND3
X0VLOMJP9 4S4QT797C
WYZOKWN9L 4SV8JRQGR
WYZO7V0MW 4SV8MK8CL
WQ6CRK5JV 4RWE5JVUS
WQ6CO3KTE 4RWE6C24K
-Z2HRY7O03 CF6OOBJKF
F5XOQK0BZ 6COR2WNKW
S64CT4RV1 -6L2R08FVL
WYZOB4MW3 4SV8LUMEX
WYZOHL0IE 4SV8KGW8L
WYSMVTKQ3 4STPWNC9U
WX0G9CLYX 4OKPFTIDD
WX0GCCHIQ 4OKPF5KXG
WSOUJV5CR 4U7LL8GOO
WSOUC0Q2I 4U7LMWGST
WP3R8O3Z0 4QBEKQ2AG
WP3R9F1KI 4QBEKK5D1
X1E12KBVD 4SD9210TS
WU3GZ4BT4 4IWK1I7KC
WU3GWPDPA 4IWK20ITO
WQAPS8CH5 4UPVLSOZP
G0UJIQHFU 7N3Y9TKLR
15E10C5JG5 -2T6QY0U7V
-YPI0DYPUK CDS7A09MW
EFANNH736 5EFAKVUCG
WZFPRNIR8 4PVV53VRC
-Z2IX52XDO CF5BFLBWR
-Z3NV2SBJA CDFVZHZX0
WZ0QHY32N 4SVH7GK8P
WZ0QBFSCG 4SVH8UP63
OVWQ0OHX1 -6EQ9U7YT
-YMY47AM7F CBP39ELIN
OXTSSSOS3 -5S29WQV3
70YS3PEY -AF2TO1UK3
WMDN0C0R0 4QX1QJDYG
WR9BPIN0J 4AYQFQGT5
24MC6TR8 -AHAASLFMK
24MO2NA5 -AHAAR9LX7
WOBVTRF5P 4QHNN0A7I
WOBVUNM7M 4QHNMT7XN
WZ0Q9ZWVP 4SVH98GT4
WZ6QNRTCH 4O3BH742E
WZ6QOXM0F 4O3BGXTD6
P0S8ZJLV1 ZGD2L7U
X0JIEJ96I 4RZJWM3T6
EC9N74AT7 5FX4SWO8B
SF20ZWK61 HHWI3F51
-YPFP0WRQP CDQGGLK3J
S5N9WFYI7 -6KS1GD5KS
WZ0Q7SAIX 4SVH3SLI2
WR8BB18OA 4AYMDBSHL
-Z7LD4T7BA CRZS0CNOE
G0UYXV9KM 7N5I0T66J
X1P8XQRRV 4PE09L12O
-YPFOUOAYZ CDQGE1PEH
WUGG5TDAX 4A9F85XOC
FTDSH90US 72F5VOKWJ
WPX6DCGQV 4JRWP5K6I
-KHNNLY9S -AJT0FV3UG
-KHNBQEK7 -AJT0EJN6N
WQQVQE2JP 4U2PH0CQ4
15E1502ALD -2T69ZDPW0
WVGSNW2A4 4ILXEUC2C
X1DYGTPYP 4SD7SZ1JM
SOA2LUUNH -6CC81E0HZ
WQ8DALLIS 4Q2FOFZ2X
WQ8DDMJ11 4Q2FNS0NJ
-YMY856PC5 CBP6QD2YI
-Z2IYPD7JW CF59NXZJJ
-WGLJWVXOH -DMDWS5DRH
-WGLJWBJT0 -DMDWS3RHT
NMYLMPJ28 28F3VB908
EG6KQUJDP 5F1MTIO2U
EG6M9QP8F 5F1NYAW4B
WZ0TH4Q0Y 4SVHZM3J3
WSOUEKHSP 4U7LR99NA
WY5K3EPCE 4SPQSZAET
G0UZA5WJC 7N5JBHC4B
WYZOLXTMT 4SV8JJC87
WYZO6RUGX 4SV8MS69X
SAHI1WNVO -6EZNTQCHI
WSRK7ZOFB 4U5C4835S
WSO1VC87P 4U89WNCPQ
-YPHXZT3SY CDS5H4CI3
-YPI3M33QK CDS9TL9BQ
-WGLJYANNE -DMDWLW35E
-WGLJZBTPB -DMDWLZ1CG
-O2VH1OJ6T -CW4HJEMF4
WN4KHBA98 4BORMN2TD
X0J99KSCN 4RZG4PFH3
WJKI42VQB 4CGOH6OOC
WXRVE8TA8 4OEFVK6EK
WXRVC7SYA 4OEFW0E14
WOC08SJWP 4QHGCP4HS
WOC07WMGK 4QHGCW4OF
SA57DO7GZ -6EUPCNMU2
S4H4HCYU3 -6LDJDAHNS
-MY5042OOP -CSFX0M2JE
-MY4ZT5OEX -CSFWZMDBD
WZY0Z68FZ 4NX23EMHZ
WZY0YAE2V 4NX23LPRP
-YPI2L11J1 CDS8ZQJGS
WQQVBAG31 4U2Q0YKHZ
S1QBKSE9A -6LV2W15CC
WN3JY7S2E 4BPB9TX9W
WN3K6MKHS 4BPB7ZSBK
WJFNCIEET 4CNWDYVPC
X229EZV3W 4S81K7NEN
WQAKKBVZJ 4UQ3P001H
X1PBCAA61 4PE1PIXY8
WOC0AST0E 4QHG7U3NF
WOC0C1VWH 4QHG7K7LD
-JSMNGC4R5 -9QL60TWNI
WRQNTSQO4 4PQHF7JX7
WRQNQSUTF 4PQHFVBPB
WPI8QMXGH 4S1LRKAWZ
WPI8PM74B 4S1LRS8M3
X0J8REASW 4RZFWTCIK
G0UYF6FHM 7N5HA9CDW
-Z3NTRU842 CDFYXZWD7
EC2ASM5YB 5F80NNDO9
WY4YYE9AP 4OD1GDT60
-Z7MEXQC9N CRYE04JRH
-YUI8LDIXE CQZH4I4UY
WSRK32DEB 4U5C87NGG
SA5HUPB1P -6EUTTQK4C
WROISSZIL 4RKKVS2AA
109MDP9EHY -4M6JRR9WV
WR9C9MYV9 4AYQFN56V
WR9C1UPHG 4AYQHCNHA
G0UJKLF66 7N3Y9KB8P
WZ0UCIOWR 4SVI6V7I1
WZ0UMNPWT 4SVI4P3HX
15ADA83OIQ -2VCI9OJ9P
SRORFSR3Y -6H3OUZ0C2
WZY1A1Y9T 4NX28QW2F
WZY18WZ73 4NX2900J7
WZ0NQ1913 4SVGNIH61
X1DYG3UBM 4SD7T3LMX
15AJBRPETI -2UVP6S96N
WJKHOBG93 4CGP48TEI
WR8BIWQ4T 4AYMBLO42
WSTSLCZQ3 4U3IQLXEY
-Z7LDA6OEJ CRZRWJZUT
109M9VE3HO -4M6TS4O89
SOSNHTD48 -6C1H4PJVH
WQAE5W6DJ 4UQDKXELR
SAH5H1ASV -6EZJ0HCH8
-N2ISM4T7D -CS2KYQ7QY
WYSL639CJ 4STPEXF0G
WZYA8IZFA 4NX6PQ07D
WVFI3K5KL 4ILLC1Z7N
-YMY4JUX5T CBP3D3SPY
-YMZ60N3TW CBQ085R5J
-YMZ5PSENR CBQ070XQS
WZ0QMHWTI 4SVH6I8UK
G0UJI1ZX6 7N3Y9V167
-YPHXXH6ZB CDS5IBO7N
SA5HV717M -6EUTTWDQ8
S1QL0QB3V -6LVEIFBGQ
WY5L6LM9U 4SPQZFWA1
EC1YEJQL3 5F6MTW3QS
EG5PSEX8K 5EAOKTVU7
G0R1LW9L4 7MPECFFD0
S5D7L1RNZ -6FYIBLY02
X0J9REGQW 4RZGB4JFM
X0J9XKRC4 4RZG9SSHR
WMNWJFSFV 4BYLP2LWT
WMNWCTE72 4BYLQIM0E
WSO1N86H6 4U8A4KHTD
WSO1AUIUA 4U8A6A4VS
WSO1PWIO6 4U8A32ZSW
-Z3XXZSKF8 CUGGWIWIS
-Z3NMF19PL CDGCL0191
-Z3NM5JYJV CDGCK0FX4
WU77HEVT7 4A57FJ00B
OYQCEPANS FWUJXTF
ECA4EZPWT 5FYL49P1Q
SFDCUIHE7 M0WEZWVT
-YMY4KNPVS CBP3D6R86
-YMY49MOSZ CBP3C1A9M
ECA3JVJ02 5FYIF5VFQ
G3TQ30CNV 7MFLAL6SP
WQQV503OX 4U2Q2JRKU
WQQV95EWN 4U2Q1O1W4
-YN0F1NJ6A CBR3W5AJH
-YN0FB01NF CBR3X4GMJ
-Z2HRX0TZV CF6OO6WWL
-YPFM1G63G CDQE82PED
-Z3XRDW64W CUGI9U7IM
WR9AZ0Y4D 4AYQA3ORT
EFAN3AF64 5EFA6RIBL
-KHS0UBII -AJT0T8C69
-KHSBGIOI -AJT0UERLK
WYZO9942R 4SV8GRSQA
WYZNUJF9O 4SV8JX5AX
SROT3GFVN -6H3NJ5BGH
WYSL76ODH 4STPEOWEQ
WN2Q28H7W 4BPRKM659
WYVBVT527 4SUA3PC8G
WYVBFNGNM 4SUA75TYJ
OVWOV5JDL -6ESWIWJ3
-YUK99JHVX CR0ZN8HR0
WOBVUSTAK 4QHNMRXD9
WOBVTMFR6 4QHNN181I
-YN1THQTJX CBSBSD4IB
WQAKJRC5M 4UQ3OZWSV
-Z3NV1UU15 CDFWJEZDI
WYZNV71LT 4SV8JWLQ0
WYZO9605D 4SV8GWZ2D
WYZNVZEDX 4SV8K6LPE
WYZOAEPXU 4SV8H3H07
15E152A2H0 -2T69YD4ZI
-YUI8I2ZRP CQZH47QYG
15ADA6XA9H -2VCI9V3AX
15DWOJIG9M -2TMMLC66V
-2MZ8VM0NB 9VW85A9Y6
WQ85NTKFQ 4Q2NSJYTQ
WQ85KVIH9 4Q2NT7AF0
WZFSLO4WM 4PVW8ASRL
EC9NMPNP9 5FX668G9K
-WGLJX6Q2W -DMDWS6AQM
-WGLJW0PR5 -DMDWS2YNV
16NKEGK3TI 1HTPAVD4V
28 45 0
EFIHCMNEF 5F7AA1MCM
-O56XQ3J56 -CVMT0A9KI
-O5G6K2XQY -CWCWS2JQ1
-O5G6N83HR -CWCWSCQFQ
OW3UELAQC -61387IER
-2TPQP6UM6 9WK940HO3
-YYWKC6DJU CCY2WHLR6
X1RUCM8ZN 4SA7E2UHF
X0YXBONFW 4RW38EOW6
S60SKDYWN -6FN2BSK8P
-2TPRAL8HZ 9WK9694BU
-O5G573Z1E -CWCSJ2KVF
-O5G53FA1E -CWCSIQMVI
WQB3HJNVD 4U62LY728
SF08JMJ25 GZVHMYQ4
WS6UUNQVJ 4AKTA0VL1
X1OWFWHEA 4S8OXZSGV
-Q34OU2GC -7A3V6M9TZ
-O56UPEN7J -CVMK5QX8R
-O56USCDAP -CVMK60L3U
41FPZMY1D 8IYQKFQBB
-2VJNSYI1M 9WTEPOERF
-O5G5F6GLQ -CWCSIL4S7
WTK46LI8C 4U0YGIPT5
F5SMLO8RP 6CUM4BOBL
-UB0L56V7 -AJ3FLBG3G
WQB47NK51 4U61U8S3D
WQB3QAO13 4U62JTF6B
WPXSIYQMJ 4UQXJEKRU
F5O68V3TE 6CRQXXTD9
-22WBJ56Z3 9TGBXR1I6
WY4ILO0GF 4T1WIJ26J
SLJ47N01R -6CO55AR4Q
F5N8IDB8X 6CR5J1LVA
-MZSFYAMJV -CRU0K24EG
SF6BV8P29 HI15EKJS
-YYWKUFSHN CCY2RFHN0
FPYTYU4KU 72TYSP9HN
S66ZI5Z73 -6FSUVBPQT
OW283YMO2 -5ITV9F81
26 90 0
WS8V7WNIS 4RG7RX0HM
AU63MKB33 7HFJQL5SI
191407T6FR -V1XEJ223
190CKL3XMB -VS7M5964
190CKJNTW6 -VS7PKU2Q
WYD18EVEA 4OB4SA11N
WYD1CIRS9 4OB4RD6DU
SAJN90O1T -6ES4NC645
SAJNZI8JW -6ES4IABEB
WPZX9UGLJ 4Q4AJ33F1
-14IEYVZ9DE D1UUR5U4D
12DCVWUT9O 37UQ0LU2Y
WU3ILIXK9 4ABXRDDAP
WWPA04FVY 4Q9AMSPQ4
SOE76M5YG -6C4G9RG1V
SOE6FWV6G -6C4GEX3KF
WXDLPIMTN 4QC1HC5B5
WXDQO1D30 4QC2CSUP6
-NPZ46L0GN -CUY5LW1K6
WXDLMK10P 4QC1HZEAQ
WSRJ9N202 4R45IM93I
WJXF6R47H 4CDZZ0AW0
-NPZ1R7503 -CUY5E04O9
SAJGRRYN1 -6ES1NUYXJ
SAJFS07B9 -6ES1UOK1E
10BY3VX7HY -4LJRS9VVG
SOENH8ZZH -6C46N1VKK
SOEOJDEU3 -6C46FOTI1
WXDM9ZWI3 4QC1MMOEX
193CIO07UX -LO34BY3S
WXDI8WA4M 4QC0XQRSR
WTUAOKLJP 4A81WB9DE
SOEOTHPAI -6C45XIQ3E
SOEPL2VGY -6C45S6WS7
WU3I1ZZU2 4ABXK9YM8
SAJCXAF36 -6ES06UCZZ
-11CSZQEUEQ CZMCW9GCX
10BY0FK376 -4LK3Q3C30
SAJKG27A4 -6ES324CQ4
SAJJEAPBF -6ES39BMB0
SOEHOXMD7 -6C49ZEPG6
SOEIIVCZP -6C49TMK9C
WWPA2AJRA 4Q9AL4W4Y
WTUQ5GWIY 4A88AGBKC
WC24W8T5X -5RN3V0WFL
WOIMVODKH 4S991O7SY
1913OOVQZ7 -V31GT0VX
WPZPUVL0P 4Q4IOE0Q4
WPZPZ42Q4 4Q4INGHV6
WZ0A3R4ZW 4O4R79G9P
WWPAL0VIE 4Q9AIYH7P
193SZAQL6F -LOK6LUP1
10BY56X2HC -4LJRFTSNH
10BY4YY7CU -4LJPL6EF9
10BY6CZFLY -4LJR030GO
WS8RZZG14 4RGA38N9F
WXDHVEEAI 4QC10PZXO
-19I9YY64XF DICL2JCXS
WXDMJJFFC 4QC1Q3N01
WTTZPP9GP 4A7XD9614
10BY42WSRV -4LJPOZBLP
WJX0DZ8GD 4CEJUKBBY
WJXJD20SK 4CDUB2D03
193SC03TVM -JTRP2AK3
193SZAKNUF -LOK7JHMG
FQLM4KF07 72XJZCRGL
-Z69RMBLMW CUMLU8MTZ
3WGP1G57 -AGV4QAOQ2
SPO5G4M7F -6C2R3HFSP
WWSE8JK19 4OMB5NL5B
192YMZS5QI -NN0VIWVS
S8SQOXPTM -6F4486NJ3
WWSVU1FV6 4OMDXW68V
1AAXUGLR -AFIWDH72U
SQ4PM7MEH -6BS6NTUBS
SMJ3LWM93 -6CH7Q9ROZ
12WTDORV -AFJVXGS66
SQ4Q556S3 -6BS6BDKX4
28 90 0
-O56Y9TA23 -CVMT2352R
X1FJ1I1G4 4NLBL5H7G
-YRTMCH0J7 CC8W8RYU7
-MYO1TCZ32 -CSHN2UC99
WQAZDPBSX 4U68VYZIU
WPYPSOBIG 4UPEBJ0OR
-YO5FCIFEO CBTMFYODX
FM4I3U79I 73GWK2A79
-LC25QDYZL AVJK9KOP4
-Z2GFUUE7D CDBUGKZKM
-MZSP8WNRI -CRTUS4DE3
-YR27VIM2R CDWPTUTEU
-Z0UNNNMK8 CF0EDPS76
-MZT2DAYPR -CRTNKCNOT
-MYO7CMVBC -CSHJWVNWM
-MYO502N8U -CSHL7KQRL
-MZSPDZDW8 -CRTUSL6ZN
-UCZC1ZN3 -AJ3K8IA3G
-Z2G7UU1EN CDC5JX1F8
FQ5F95RTE 72ZI3PXCY
-U603SV7Q -AJ33V5KMB
-U5Z8OJFU -AJ33RNM0N
-Z2GQ9FX6R CDBFYBCKK
SA09RGFWL -6F2XSEQCS
SA097INOB -6F2XW7HJF
-Z0URUTY9N CF0B4BFP9
WQB42H61N 4U620HWWJ
WMU5BR9OH 4QTFMSW92
WQB3MLBHT 4U62KVMQV
WMU5BSZVZ 4QTFMX30V
-YRX5NR0AK CCANHPYBC
-O5G02VA6K -CWCCZJZTI
-Z0US0XAXR CF0B4WRP5
-L5LE2YEQL AUS6ALJRJ
WZYT21MY8 4PRN947KM
-YRQ40GSFO CC74X73NK
WS6WCBV2C 4AKTMJYY4
-YYWO8JXU8 CCY18KD5Q
-O5G2Y47OM -CWCLG029A
-O5G2HMRTI -CWCLEINCJ
-Z0UQ1M11U CF0CGTKO3
WTA1YRTRV 4ACS0D874
WTA1VH9DV 4ACS13C8H
-YR2BBAPM9 CDWS4GQMF
-MYOS5ABYR -CSH7J1DJ3
-20C8FCGRJ 9THI2WTR7
-MYO1D2JVD -CSHNCI5UK
-YYRJLVLYD CD0EY8DCQ
FM2DGUJI8 73ADPACFL
WMU8E3Z2U 4QT8LCDGY
-Z0WJLEGS9 CEYYKS9N4
WPYP5APUN 4UPFF70DE
-21FU80YML 9TKF9JMR3
SP8Q51AYO -6BYDA7XK0
SP8PSKLQC -6BYDCMNOD
WWDCNOWUM 4OR1CTQ05
FM4I9ZCQ2 73GX314QV
-20C70382K 9THHZ664Q
-YO63WWM6R CBU5WZGN0
X1FIXFIRI 4NLBIU5V6
WKBTDH3UX 4CH8EOMG4
WKBTGPO2I 4CH8DZ9XE
WRYFIWB76 4PQ57TEQ1
-YR54P5HS5 CDYJI7HJR
-YRRWYSTFY CC81RC9C9
X1FIY3SD9 4NLBIONZO
X0Z4XA1ED 4RW6OS9O0
-O56R9LWWY -CVMAAM81S
WQB3XP42P 4U6282DFC
-LEUXC3HW3 AWVSFJTL8
-YYWMYUSNZ CCY1NPOBB
-YYWNUX4MJ CCY1755N3
SSU6MWXQV -6B9PG1EA2
-YRPWJG6E6 CC714TGIW
X0Z5G3QQV 4RW6XTOZC
-UB1IDRH6 -AJ3FP1Z1Q
WY53PI7O1 4T1Z1HNEM
WKHTHJ17O 4CA0LTPHX
WKHTCXUQV 4CA0MTNW5
X0Z4YJV1B 4RW6OUI0V
WXZA065NL 4T1BNW2OL
A8CRN520Q -5XSE8PQPV
WQ52H231R 4UF7HSHNR
SOJJJKEP1 -6HM5NXS7F
-LEDKZ1HIY AVT54G1T1
-LEDKRV650 AVT53ME9F
WLKT63I9A 4C0XN4OP1
-Z2FK42ZKY CDD2UAUU4
WSKQLQ0OR 4AOBMBW78
X18QUHDGN 4S0OZ7JUN
X0IORFHK7 4NSN3OW3X
X0IOUMS2C 4NSN2Z79H
-L4962DYU4 AVOPOSWPN
-UB0V2RSD -AJ3FNOD7W
-MYOS8Q5H4 -CSH7JCFVS
-YR27KZLQP CDWPTY61X
-O5G5B3Z6F -CWCSI7Y3L
WUSPNF1PZ 4IR8J17II
WNJ803HU4 4SGXIRSJ8
WNJ7ZGMFH 4SGXIWQ0R
-YO5EUVEY1 CBTM1LJ11
-O5G6MX5HE -CWCWJTJDX
-YR57T2JF7 CDYLE34HB
WY629NG7S 4T2394P0O
FPZ9IFV10 72UBVHVXV
X0IIE4QUC 4NSJIRHS2
FQ5F0XLRW 72ZHXX4M5
-L4953KSB1 AVOOJF0N7
WT992FAW5 4ACHVEXO7
WT996A466 4ACHUKD3O
-O56SGAAY8 -CVMELRMAM
-MZSZC8ED6 -CRTP22Q8Y
-YR27FWS20 CDWPS3OUL
-2SXO60GJ2 9W8B76373
-O56Y4KKMC -CVMT1L9P7
-YYU2ZQ2UQ CCZ98KLSZ
-MZT5X15WZ -CRTL5NY3I
-MZT6F77XM -CRTL7C7K3
-YYV9HVCK5 CCYP9CW26
-MZSRQQQ2F -CRTTCCZ95
-MZSSAHTCY -CRTTE6I5A
-Z0WJGVU77 CEYYMHOQX
-LC25SDUFE AVJK9V0L5
-LC25AN6YG AVJK7TNM6
X1RW1SGE4 4SA85IWSK
X1RVXJRXS 4SA86FOPL
-Z0WH6HEBJ CEZ08EPCH
-MYO28BBOM -CSHMX5KSX
WLBJ8R1AR 4C9H17DAB
-MZSZ3ONNN -CRTP2TPZO
-MZSZO627E -CRTP4PO0J
-YRX8AYZT1 CCAOPRBPC
WLJXCC329 4C1PS1YT9
-YR5BYPCSM CDYO1G4ZO
-YRRXXTF47 CC8260BR1
-MZSPS3B8C -CRTUTVZYA
FM2MQOCHK 73B67MVLH
WZNNU35LJ 4NZDAO9QN
WTJOY25D4 4AGAM1WBK
WTJOVSEHE 4AGAMJW6G
WLKBLSM3H 4C1D53XMN
-MZSFC1XXK -CRU0I0C2R
-20N8MIXBJ 9TIAYLERM
WT9LADNS9 4ACM4EVOL
WT9L7DBSR 4ACM52QL3
-YR54KUM7W CDYJJ7A7U
FM2MT0K5P 73B6L1QF3
WPWBYAJFO 4UTDSB2P1
-Z0UNC9SKP CF0ECHHUY
-Z0UN1DHT4 CF0EE11QX
-O5G5VNMYW -CWCU70B60
-YRR3OJ67N CC7MVTFB5
-YR5C2SKQN CDYNXTYVV
-O56T0JR3A -CVMEOWBWQ
-YRRXJFBGU CC82469OI
FPYF53QQF 72TMJWOZ9
FPYF9PRJS 72TMJCR6T
-Z2GPKHPQB CDBH30IVO
-WGO1D3Y7M -DME3Y6D4R
-O5G6VH9VQ -CWCWT2JPG
WTIXLMWEL 4U1Q2ON5J
WQB44DV8K 4U61VCU1W
WQB3Y9EXJ 4U61WNMVK
-Z0UPVEN88 CF0CG54TV
-YR5BEAXUB CDYNV7YUW
WLBZ6TF0T 4C91QKJ92
-YR2BIJIZV CDWS5ACBO
-O5FZL3K2C -CWCCXMCWM
-O5G00D6OX -CWCCSXOBM
-YYWIUPIQB CCY3S3BEI
X0Z5HQPTV 4RW6XCB4Y
12AKOQG5V1 38QQMNVJX
WSCCI3UQR 4APTURNM8
WRAD22GHU 4PU94RN0S
WXS8GQFPU 4OEJGVVHP
WXS8DHT9G 4OEJHLRPN
SFDEKI0KK LWDW2GIY
WQF6D1WX0 4JO4T3V0I
WS2G53CAH 4R9LK5TGJ
SOSOFIGV0 -6C1GNEDCF
WXAMODQUZ 4OI9JXQ2C
WYVS6OAR5 4SUDCMC5G
S5D7NDMDM -6FYIJ4QY0
WSO0MXG90 4U8AJYY6Y
WSO1MUJP2 4U8ACC8UF
WRQO15NMW 4PQHC2CQA
WRQNQ1JMM 4PQHEIIK3
SOSNSXZ0F -6C1GUQPYA
SOSO8NUQT -6C1GRPE3B
WXB1N43GD 4OICTV69K
WXB1T5XGP 4OICSIU3T
-YPI3C0WBI CDS9RZ5CK
WXE0HLAUD 4OJ0U2HBC
-2NKEVPZQR 9VYTQ6UU7
WSO1NPBDH 4U8AC5PK1
WSO0M2O0M 4U8AK5HNF
WJKI9U5T3 4CGOBJCX3
WR8C8Q2LL 4AYMHKMQ1
SAYHAF6AD -6EP6K5TY6
27 90 0
-JSP9X7OQY -9QLFF6GYP
-19E6QBPVMU DI0JM82EW
SMJ5TG14D -6CH71KTQ0
SMJ50FLA4 -6CH7766YJ
FVI1V9IDF 7AHAOQDR8
-2UXV6KXWN 9WOXV7OS8
-JSP9XCJWI -9QLFED9OZ
WL20NLNPA 4C515F6YH
WWWAIPW5R 4OMY73FP9
SQ3TVYC58 -6BSR6XL5Z
12DA7Y1RB3 37V5R3ISW
SCFJXK9K8 -6EEZFB005
193DYHJEYW -LFGS0UE3
SMJ5L33M7 -6CH74N1FZ
1915YCWQ9C -TQ1B1IFA
-R5R73NNY -AIQM03SHC
190JRAMGVK -VAW6RCYY
190JRAXE1N -VAW60PCG
193MI0YWIK -JSOVEDMQ
12DR1RTMGT 389AC0VPA
FRS3HI0P4 7AYHKNXEG
-R4N3T9LM -AIQJ3XYNK
WRFHTLZR3 4PUFEPPQ6
-QXU16C5E -AIQ1FGLQI
WSQ6D18HW 4AGVZQV25
WSQ6N5QS3 4AGVXIN7A
WXZSP5TP4 4OE6RY3WA
1915YF4QG4 -TQ13D5B2
WSPJUVKE9 4AGP8AI9U
WP4O0LQYA 4IB7FIGQF
S8SHOH67I -6F3Z44KLN
WSPJT3NJE 4AGPD3KJC
WZUM4ONWX 4NY07OCM3
S928TAFLG -6F9F8Y07S
-19E6QBLQ6A DI0JMR3XY
-2UFOB9E10 9WE1JAES9
SPO6MLO91 -6C2QFQZ5V
-QXX2CZ1E -AIQ1NIJCY
193DZIII3G -LFD7D3PY
193DZIDJE0 -LFD874X2
-R5U625O4 -AIQM769HR
WKU7LJJ91 4CD8LBL5R
ARFT2PUL -AEG29D1B5
-JSP9QIJAA -9QLFMEAEN
-JSP9NY6SL -9QLFM3TPJ
1939XY5V45 -M2MS56PW
1939XXY5EA -M2MTBQNW
12DR34IODN 389E1J67A
SCG13ZJJH -6EF2T1F3R
1939Z3JJHS -M2ISH3T7
WOFL43CKD 4QGUEEL8Y
-R1TJMPD8 -AIQBSXFIX
WTO5ZZ366 4HC9Y057T
WTO6KL5MZ 4HC9TL9U7
12AJJSLLID 397D0KR5R
-19E6QBS6CD DI0JM6NV8
S8SQIWQH7 -6F449KYS6
S8SQ6TJ35 -6F44BVTZS
SMJ46VP22 -6CH7SI6K6
S8SHBH1O4 -6F3Z6LSY8
S8T0KQ9ND -6F4A35MSY
190EU0W147 -W1727KRO
SCFQPKUP2 -6EF0PRBHR
WRHYZMNE2 4PSKW2E42
12AJKEA1M7 397EPI0A6
SMIH0TNN3 -6CHIQ80JL
SQ3TYAA41 -6BSRC159O
193QRO4EZU -M1629MPF
193QRP40W5 -M15WRJZH
SMIWBBD9U -6CHBJDWXI
1917Y07E1S -U0WJZ2NT
1939Z2NINY -M2IVBNVI
SMHQ1OMBZ -6CHVO25XZ
AROMHVLQ -AEG0WLKVP
SQ4Q7KDNI -6BS6BWB17
-R3P3PD7O -AIQGNM424
12A87E0HNJ 38SAU0SHG
WWSVDDZLO 4OMDYNNXF
WP4O46OVP 4IB7ELH7V
-21E9VDJTM 9TAJJ2TSW
-21EA1E4SW 9TAJJQ167
1918Q5I598 -UQFBXR2W
SCG0XZJ0Z -6EF2U6B8L
12ADWP0ZD2 38RIVFVY1
1915WHWN0Z -V08P7FU0
WL20VVIBG 4C515EIGK
SQ4B4WJQI -6BSG3CAK3
WC46BVUWH -5RMOEYL48
-YXTZPCPK8 CTXN28BGN
-19EE63T00F DIS0K0TIW
1933H5N4ZF -N086G12W
12AJXBESJ0 38QTCXFQO
12AJXB7SOF 38QTCY6HC
SCFJW7F20 -6EEZFKC23
-YYVAYGQQ4 CCYPOF23J
WU9QZ1DYG 4IV89R516
OYTJHCFGQ 33E7GTR
S9OWTM7AB -6EXT03CW2
F5SMHK2LG 6CUMB59GM
WPSN5TD2W 4JS3NO9FR
OWB0X1KJX -57DLEVDD
WKBSPAEFP 4CH96ISSL
WKBSWK7D5 4CH94XV84
SFDC5KLUW M3U175ZX
SA0ALCHBJ -6F2XVJB2M
SA0960TCT -6F2Y5BBYI
95RJ8WHD -AETWJ7FPG
SP8KV7AQE -6BYGPLVL5
SP8JFYT3X -6BYGZIDMW
S9P07ZXT1 -6EXUPCX6B
SNG7BF2BN -6CATWEODF
SFDACBSMW M3ON988F
P0YKYAXE9 23V8GLD7
SLJ4M08ZI -6CO50O4U5
WT912ACFI 4ACEXG6TM
24 90 0
-AOCHVASCS 9KUO8KR5N
-W5XWNW07D -DLIF2LYJ7
10B8TKKBS0 3X6CQSFA8
-AOCHFQHSC 9KUO6Y45V
10B8TJUROM 3X6CRFZGI
-JUR4CXK07 -9QTSIUF5N
13TH4WJKIZ -3HGK726WW
-IYSHDB3VF -9N7NXV452
-WNBEA9YG5 -DMVJSFGYU
-WNBE86HFS -DMVJS8SLR
-WLBVV449I -DMTSKN5SP
-2P3P8QSWR 9U1J5TZ1T
-X0TQSL563 C78PT1M3T
-W0SXR26N9 -DL2STHSAG
-19BGHCXW34 DIG6QEQIC
-BMDZ27J0T 9P99F9RVJ
-BMDZ16QIP 9P99F52DN
1913C538GP -TX1VFCOW
-W5ZHJNQIB -DLE0GRYUN
-WQQ92LUTM -DN6G6Z75D
WDEHAC1ZF -5RDQJ8HQ8
13TH4WQSUT -3HGK6ZGLJ
-19GOG6JA4I DJ492S3UL
13TH4W5OSS -3HGK77HCO
-19GOG5Z40V DJ492SEUI
-JVA7531HK -9QVYACNQM
-AODSFWA11 9KVMXA1JI
-JUR2NB8QC -9QTUNNZE0
-2N504FHQU 9VM4PANXP
1HT4C7SK1 -6Y0G7BEW5
23 45 0
6O3QJVFI -AEWZLOG1B
-KR5RYV0NU -9UHK3158X
-UMLCV8JFI BXX1TF3EH
FVLX236FC 79FV73TD0
FA8FNBVAH 7D7YSD0D6
-BJFMUDW7W 9OVAW8KYI
-J0FC024X4 -9NEDOVB1N
6MZF394Y -AEX5GCNMQ
-BJG4Y68YM 9OVPLAMT8
-BJG543C72 9OVPM1XJ8
WB2PC3Y90 -5RVB43606
6TC1XMQI -AEW85O248
-BJG53JZ7D 9OVPLU098
-BJG4Y9OQX 9OVPL5MOH
6RLLY0LC -AEWH7U85E
192ZFAHRRV -NJFK0J91
-IY3QSIR1P -9N4SHU97B
12AI8EOIEC 38URM2OU7
26 45 0
P1HP4656S 35VC26QM
-3G87ILNUF 8M3SIOYAD
-Z54NPO9CS CUJQR1O4K
SFBZDJ5EB JRC4HELJ
WTTSRYF6G 4A7UILFJE
AU5M1QONF 7HF2T3XWI
S6X5QEWH7 -59W5LP4S
WYZZFVW7N 4O4MTYWTB
193CIO72UU -LO337W1M
-42GDZSA3X 8PBXAP2LX
1900MF9REG -WJWCOU8E
WO0W6U2DE 4SD4CDB1N
X1KKYPENU 4PF1HFEFS
191405BRGI -V1XKOWYA
WC1QSZ0H7 -5RNYR40Y2
17K3X3VLYT -125MOT9YK
193BHHL0VF -LTZAYMSF
-19IHHVVBKV DJ4FJSYA8
-30R406C5Z 9X26EF2CH
P0QXRGKTQ 1GKS6WDH
WTTT8AMQ3 4A7UOQW26
WU402BI49 4AC5C1G2X
12 90 0
I8I12BPKC 7BOOP4OB9
C199DD88Z 5YER0AT8A
-NPQ1OCUK5 BWPNBYC2V
-N9M405U7E B4J4QZHKK
YD0UYLFWA 4CM8WCOWL
YD1HZ7P42 4CM3EPA80
4JHU2OZ9Y -6G58TILX4
-N8YCDS5XU B3DMS4YPJ
C18DOFEZO 5YDL7ZZ3S
I715ZVH6B 79F22LI4F
4JHI133HF -6G5D4GZIB
4JIDU3W45 -6G57SJJMU
4JHKOFB97 -6G5A5O0W1
4JIS3V7WJ -6G52VLN9G
4JILZTHAJ -6G56ED2VP
-N8YNSI74M B3ELMA2HV
-N8YX3QGJS B3EMO4BA4
C198KVE2O 5YEQ5EE2W
-NPPHW9XPN BWOB8H68W
-N8Y0F93N7 B3DMIKNHO
YD1G8SCLX 4CM3TMRBT
YD0WP2FW4 4CM8HHNJ4
-NPP4R8KXA BWNHL2MHK
I8N9TVU8N 7BWT65UQA
C19AEFCI1 5YEQSFR3F
-N8YDAC616 B3DNYU8HY
4JHMB13NE -6G59HVQYV
27 45 0
12DLGG7KRH 37TJ3HLOP
WXWVP74FV 4ODBU3NKS
AT32TNODT 7GTYQ0QSB
S8T048XP3 -6F4A1IW33
WL20YOBK3 4C5130CHE
193DYHD675 -LFGT2LPS
WN708KON1 4BURCTAGZ
WSPJJUS5C 4AGPAPTUZ
12ADWQTO10 38RJ0D3TB
WZUM39DJ8 4NY07ZROH
18ZUFRZ4J5 -WXT7OOG4
SPO6YBHGK -6C2QDHGI7
WXX8K4FTT 4ODFK8WNQ
S7UYTIL1Y -3QPIY0RE
S928716OL -6F9F6UNIO
WOFL67EL1 4QGUDTGCA
SF63DH9R4 IY7XQU7L
S91YNFB1N -6F9A253VW
AQC3TDFH -AEG8E9DBC
-3IY2IH6ZT 8LPTFBXOL
WTO8M0VJS 4HCA8LIIA
-16RXFRAHD6 D6F9PSDV6
OV15G4CHE -80LW8S1P
-1ZE31WKCG 9T2T4ZHR2
193QRS6ZYG -M15ODQ4Y
-YWCKBWUY5 CTUXN38E3
P1SMQUJNI 46FT0LIR
OZNBMYP8O 2IDD86EJ
SQ4BFLH4U -6BSG19U1O
-20Y3XUQS0 9THP0ZFAZ
193WRO5TMR -GB2ZPGW6
ST9J0XD9L -6GFI29462
-HKYW9DXL -78TZURFWU
25 45 0
-WPJ37GFFB -DN2P7XQUV
SF4X8ZJIT IG516L8M
WXEZZJJ62 4OHATR32Z
1917KLQNHJ -TLNIFGN0
WUGY4CJVN 4ISPPZHIH
WPIBMVAJC 4JU9FEHVG
WAHYMTTAD -5RYWWGR62
193DGZDKV6 -LIGJLEJW
193DGZ5AVA -LIGKYUKK
-JXQRETW59 -9R6JXG36I
WRPHNTCL9 4AOMQ7JCG
-11I5RAQJ6I CZZLE2Q6K
12AEQD18A8 38RH3LNHO
12AO68DZWC 39527CIWH
15D1ELM3Y9 -2TNA0QZSV
-2TK9R6E61 9WAPH7FF1
-WRAUZINDR -DN8DZJUU9
30 90 0
16KGQOQIJP 107RW4Y8F
15EHPSBK9Z -2TCARZ216
-J9K75COW -AHUWQNMG9
16TITIJETM 1UZJ10390
16KGQPD1ER 107RXE0JQ
WU4ZIN54D 4H8O94J6J
16PYAK6M9V 1GMR36CRC
16PYAMI3QO 1GMR20EUU
-FGMS2T3Q -AJBR9XR5F
159Y0BLATY -2V5ZDIEB1
FWZM33GC5 7AA4CBSGX
-JN4VGF6S -AHW41O8PL
3A5EG45I -AFAOZKMFJ
-YZCGG10Y0 CU1V0542G
15EMLPYFX4 -2SV3BAIO3
16TITGJD4D 1UZIQAWTM
G4RL7YBTA 7MM40NZ3P
PG91EW5FR 65Q6THWAI
FOMLO4MJ9 7BD72SOZ0
16LB9DLS1J ZN6H620M
-Z3KI3XN24 CRP0W746C
-34XWLFDN -AHYG1NZAG
15EHQ01ANQ -2TCA54CYP
-Z4W3J2CSO CUG1L9APM
G22OKP97L 7KCZ0STHN
16KCT7A0NR ZRXY1RMS
WONT94AE9 4IESLULE4
-16NR5XT2F6 DE641OGCQ
-16NR61IAEO DE641X3TY
G08ZROQI1 7N8I1XU8J
-16Z382U4S1 DEX5U3NOU
16R3O6Q42Q 1MBLXSB73
16NKEERCC8 1HTP8BWNT
16TEGH805C 1UEXNJ4DG
16TB59BYR4 1TZRPKS15
16TI1RWQ0J 1UVTXH6YJ
G4RL7H2LP 7MM41D3F3
16PYAKD0V1 1GMR2W3T6
16THGJB3RL 1UT0GGI2O
PFNX4AL5H 67X1Y0JMU
16HYNHKPPQ 11GTJD8A2
WU51R4MVC 4H8OMZH42
-2W3YJVZD -AHUHNX1SX
-2KCYTL4R -AHVVABIC5
-16WL0MJSWV D6RZMWSUT
-16WL0HHOOO D6RZMD4IY
16NKEH2VAN 1HTPE1ZCJ
16THG1ZV5F 1USY7A99K
158T8EZF2K -3D0OM8GS5
-YZBTAITQH CU1LED8I9
-YZBT4OLBI CU1LDWY4V
-1JPUJF6M -AHH7B8COJ
-1JQ04DU5 -AHH7BUSIG
109QV75JK3 -4MEBYPUT7
109QV4KA30 -4MEBZFF7D
PG91GK9W7 65Q6SVEG6
16ISEP0ESK 10UXTKYK7
16ISES9QAZ 10UXRC09W
-J9K2VPIG -AHUWQ6AUW
-Z1QFXVFJO CF3U4KT0A
G21RPLNLB 7KCBFJIJ2
15EMLP7IHW -2SV3C1JAW
16TB7R5WB7 1U02YVBEU
16PSGFGDVZ 1N3U0NHLU
16PSGHTGVO 1N3TZ9MSO
16PYAKQGKY 1GMR3TMD1
16PYAMDUO6 1GMR2ZS7U
G21RN7T07 7KCBEJZRY
-16Z2TCNOS9 DEVTWX7M9
G22MPYISL 7KCXN8FUJ
159XUIIQEG -2V6G3LM4Y
-3AIV4KG0 -AHZ51N556
-3AJ1WIK3 -AHZ52EDNO
-Z4QJO19HW CUI3E43M2
G4RM04YYK 7MM4QL0V3
-Z1QG7CAPU CF3U31VJB
-Z1QG1UL0Q CF3U2GI9C
FL4PJ4UO2 73ETCDBOK
FL4PL2TLL 73ETC4Z2D
WU4ZIDUWQ 4H8O96N1W
1H1DRZNU -AHCXOPM8O
-16Z385YZ54 DEX5OYR7T
-16Z383149A DEX5OS05X
-Z1RYPWUU7 CF2CNXBXW
FLCAV8ANL 73DWPUZ89
FLCAWAN3I 73DWPQEFO
159RZIWQVF -2VN7Z9TKF
-16LMMVL3HJ DDY9H1GZ5
16TJ0QBQ6O 1V0HW0S3X
158T0EYD46 -3D1G0AIWZ
-Z3NWA1HI0 CRNVRPUWE
WYBEYJGLN 4SXDP7B06
WU51NIZD8 4H8OMAHFR
FQA7C4Z35 7B5N5617W
29 45 0
WSO0YNEMW 4U8AHGJPH
WSO1B73LQ 4U8AESL8Q
WPD8YOF0T 4JVHP507A
X9AGQP24I 4LTOIEMK7
WMDODLX1G 4QWYA4HVN
X1VV2VI0I 4NHOD19JP
-O4IYMLN0F -CVKM4APYX
WSRKEMZQ5 4U5C2T85I
EFANJU2QR 5EFALQLVB
WSO5TX65Z 4U86ILO14
WSTR8OGKS 4U3JZR2Q8
WSRK9WQ5L 4U5C6RAKZ
-NCOP9XWM -AIIQGDO33
EC1YATVN2 5F6M8TOD8
EC1YDOBUR 5F6M85Q49
WLJ8GP6M1 4C7SJJAT1
-Z2HP1Q72T CF6S5K9S3
-Z2HPLSMW8 CF6RHMVSG
X0J8R4JWJ 4RZFWYKKJ
WSRK3VLWV 4U5C53K1W
STMRTSTOY -6B45XUFBP
OZ0X6YUVF NEA7IW4
S8BIOJKN6 -6F7C30R4G
L6KG08MQN -2KG5YSCN6
L6KG27M4M -2KG5Y124G
15E1BOUUAI -2T5LVXI7C
WY4R484LE 4OCYZRP0P
ECA4HM2XJ 5FYL0J1K3
15DWISY1N4 -2TN7LY5RB
WMDP35JSK 4QWWHOJ9M
OZ1QTA2WL P9XZVEA
L6IICMVVW -2KKBJP9B1
L6IIA3GTE -2KKBKODP5
WPGYZ5TYL 4UCGQ6DEB
-LGO6YK9HW AX3BQZ5QA
-IERSQCDN -AJNR6BKYN
21 90 0
-N7XH97PZD -CTBLYV9SX
DGC8NVAZ1 6R0O4RDOG
G70FMGDIY 78ZEZMS1K
G22O9SVCO 79MO5JS5C
FL5VRG0PK 7BTBP6K6L
G7053Q6WA 78Z1GGPYT
-BJVF00VLR 9OXBKSJIZ
-WPBNSWCFF -DN1YRS1KM
25 90 0
-19G4O2OUWZ DI07TS0GJ
-19GFO6OGFR DJ4WEH7UD
-BMJIMWE9G 9P9YYOBVZ
10AJC989L8 3XCZ7FNS1
-O67W8JZ4N -CVPY0ABEA
OW7UETRL6 -5TAW4YFC
12CV91J4CT 38NJ35U89
-MYQQOG6VB -CRQJBDOFH
OYWM1XDD5 BGVFA0B
-JOZCXNGC8 -9Q6VO2VHA
WB706B4LR -5RTOBQN8D
-19GFSKDA7X DJ5CLTHFD
-W42J2QURN -DLCSTB67X
-19GFSKNPXG DJ5CLKTUJ
-O67Z5FJZI -CVQ6VMPST
-19G22RNVOO DJ5Q16TWS
-19ID0Y77VM DJ61M3482
-O67UEDXBU -CVPSHX3LG
WC5IQUY15 -5RME8IUXK
WC5IQFJU3 -5RME8M3ID
-28P8O0TMU 9U2ONCEFK
-19G4JMFC0Q DHZRDII4C
WXFE0TR4C 4OHE4IOYG
WXFEA9MLV 4OHE2F9GA
-WR9RLQAQ7 -DNBHAA11U
-WNGZ3FFB8 -DN081F06H
-O67TWR5IM -CVPQTDAMT
-WQKQFAWCT -DN5YI7NTV
WC5IB7C3K -5RMF57I8E
-MYR2E78SQ -CRQC9F3KG
OYWM0VVEQ BGT4SCN
SOE5S65CT -6C4GJI6M8
SAK2BSJR7 -6ES9KWJBZ
-NEAY4QOUW -CTWCTS89Z
23YKYWFW -AHDC3XZ0Y
SAJDGXADY -6ES033TQA
SAK22XCAO -6ES9HCUUE
-NEAQLND5C -CTWDK9TFY
OZ6YUASYY 14M98ID1
WYAV4NM81 4OAEL9F36
SAJIXTGGK -6ES3AMPWY
SAJL1C5V0 -6ES2Y29YI
SOEN98FVS -6C46OL49J
WXDRI3EN3 4QC268VMV
-NQ07N9RX3 -CUYHDKV9T
SFBZ42GEC JRBNUVO6
22 90 0
DUJZVMPO6 6NRZMKK0N
-16UGN1TZ3U D6L0JPTE4
13VM4QBHEM -3GN7AQRGS
-16NS1KA8A2 D5Z3L1Y01
-16NS0XVIKQ D5Z58E51B
-IZD9HERID -9NA1BTJF0
-16UI2CYNYW D6PBK2Q4K
22 45 0
F9VS7YT36 7DA03P0VE
W9U49DOIG -5S4MB5E3L
-WUY0EPP9Z C6LVTKYWG
-14MN1XBAI7 D3QWHO4XM
-16NS3GS4HR D5Z5LDCHT
CQC8I4792 -4WL5S1BSK
AHUX2EEYS -961SV3IS4
13VM4QVI54 -3GN7AJ3II
G3MOEZ3U0 79EXN96AP
34 90 0
-11VF26S56X CNUOEXU98
S69IDF68L 1DDWMN8O9
-11VF29TMTO CNUOM98GS
13KNG5SZU5 2Q5WRK6PL
23 90 0
-UNQRJSVV2 BY1LF01N7
-AQWQ5MN0F 9L7EVF18H
6TAHLMY6 -AEW8BYAD0
-AQVHQRSWH 9L6HIVQ4Z
14N7WGSTPX -35HBWQUBF
WFU26BG1N -5QVBGKTLZ
-UNQRT8F3B BY1LZ8XWD
10AR6MJIC6 3XAXU85QF
WC8O1R0DA -5RMIHGC7Z
DH2HTFLRF 6QVUXV6P6
-UNQRH594T BY1LEPLZZ
WC91SOF9E -5RLOBNR0W
WFU2I0M5Z -5QVAQEYI7
-AHFO4J3N9 9JYE7ULUZ
-WNLNBA4X9 -DN0LXU64K
14N7WLKSL6 -35HBIS9LP
-YVTAJ85MH CT2THDGL4
-19BAO3L34T DHURG255R
-W53QT3KAO -DLAZMVNRU
-W53R0IGFB -DLAZNJDDA
-W53QTTLUP -DLAZMXXPV
-W53QZMNH2 -DLAZNGEQO
-W53QU285R -DLAZMZCGS
-W53QZDKZ3 -DLAZNG97R
15 45 0
184M2SG110 -1W6KZCUPP
14 45 0
LA6N6GDNW 6VS5NCTID
-17CTOL1FOZ D8KGJQXJN
-AIT1FY23L -BKD6NY9CF
-17CTEB3PXS D8JIIA5OW
10 45 0
3D2MBO4CS 7JJWO2JM9
3D1KEF8V7 7JK3WIRHY
3D15QIPWG 7JK4VRFS3
24 45 0
-19E9J959DT DI1G75VC3
1VSG5IYC4 -6VP5TY1BV
-14N5HP8XA3 D3P2EUU2O
-2W2F2OMLN 9WKADDTFA
-2P1XRSUKI 9U1B4PTBX
1913C7PJSU -TX1OG59E
-2O2FZK47E 9TWUQA53B
-AJY270YX0 9KAXBB04I
-WQQ8YY2JX -DN6G6NGME
WDEH8KUCN -5RDQJLRNL
-277RAW9CZ 9S4KHS4B6
-2P1ZRR0RV 9U1BDLM0N
-WTM2Y3CB6 -DNH5GROJA
WAVYOCU12 -5RWPYNT6L
-3JVNBM2SG 8MMR0S0FO
10 14 0
67HYMJ7XK 8VP1HQ0GN
3D2PQ6WTY 7JJX8NJV8
3D19Z15ME 7JK4HSYCG
3D19W2K33 7JK472YST
21 45 0
-UV8482030 BYUTYEP9O
YXKNCEEA3 429N49LVD
-J5Q1DKJJ6 -9NZZY6TZ9
128TC2QC16 39VGRGIOO
128K1DT6CL 395F21GUR
GAWEU629V 78H227SP6
-NWC5KJDJS -CVJCRJ7EQ
-VFNN44BG3 BZL14KEK9
-NWBL67QJ0 -CVIRXG657
32 90 0
L7CURL6LG -2K8LW9EP2
L7CUCF337 -2K8IKK0S7
L7CUQ7ZVG -2K8MG6MY0
L7CUJQA8X -2K8MINUQN
L7CUJ40WU -2K8IHZ3KF
L7IHNCQN3 -2JM4L7Y9L
L7CUE2774 -2K8IJX5AG
33 90 0
5GUYETTI4 8GA1WPK23
I8AZ4Q20P 7BPOOLIYE
13 45 0
-PJWCI6H87 -D0VJ4S2JP
-PJW7HGWQF -D0VIWK9J3
-PJW76XLZP -D0VJ89U9T
30 45 0
-Z4W35PKGQ CUG1K84WD
FVWLS4M7Z 7AF740FCA
15EMJHIJGV -2SVB4Y1OW
16THG2Y9D5 1USY9DOYH
11 45 0
P6Z4YU9N6 -6Z30WN7H6
9 33 0
16SZFB2DPA 1V1WNFWEC
16T033D02O 1V1KXIQSK
19 90 0
YVRAE03EX 42OPDMS8A
13Q7JJ0H7R -3IO8E26NC
35 90 0
17JK0JSTSI 1G6XVS2RE
17JEWB5XKQ 1FPRVB0PR
20 45 0
X6FFMW355 4OCL6STQJ
31 90 0
-YZHMX0YPN CTCVOF31C
19 45 0
106YR4CRYT 3W21YIN5F
14KGUXZ5J6 -3LKNUL69D
12 33 0
H9C2TO46X 5UOUFGS22
-NP034P1BV BVFYVJL9G
-NPH0LW39U BW9ARNL2S
17 90 0
-14OVICA6J6 CYEFDTQVG
29 190 0
EFX0KET4W 5F3YGYEU6
-LDIVOPMZA AVQ7N493S
-LDIVWDSZH AVQ7NZYT3
16KCXGTR8C ZSEHW8ZG
-Z4NI83JUM CRQID1DLR
G4RMNOA7T 7MM5ZQJAD
G4RNN1XYD 7MM5UUYKX
FUW0NZW9H 79J88P56N
EEZB72UPO 5EIJP7VYG
-LDYFG7X71 AWS1AN4BR
G4BQKBXXK 7M7NZ47SG
-L45TSR3FW AUN668T08
-L45U84Q4F AUN680JHG
-L54QOXHEV AVRBQ8HHZ
FR0SBH8VX 7A19UTBTU
G36CSXNX9 7L7T23CEY
15EMM0GLPT -2SV32H4I2
-Z4NI7M9XQ CRQIDKCIM
PG91P6P1N 65Q6R9D39
FRDD8873F 7B0LIOTGG
FRDCTSHYE 7B0LKK6MO
-16Z1CZYO6M DER3YAN62
-LDYFZWP7G AWS2H5KQ7
G0599ZVC5 7MYP8I7MD
G058RLOP5 7MYPB1AS0
-LD0NJ72SV AVOYVUUV2
FZO9PDA4V 7LJKC24UR
-L45TWF6RO AUN66PC5C
G4BVLZ96G 7M7S5LVLB
-LD0ND4X13 AVOYXKNHZ
PG91N9CSP 65Q6S2TBH
FUVZYL5PO 79J88RADT
FUW0DYXM5 79J86REVZ
FRDCL81F9 7B0LLLZ8J
-LX9TDL7FH BOZWEST9T
-L4NFWGZDY AUO7BQ45A
16ISNFSKCK 10VLLAF7B
G36CQGZEM 7L7T2F4MZ
15EMM1S1Q1 -2SV30SB2O
G4Q3LDV3D 7MKQADDA3
G0597P6AL 7MYP8OENZ
G058TSP6I 7MYPAL919
-L54PMUJMN AVRAFP87Y
FM8KLTVEY 739UDSVEQ
FR0S88XH4 7A1A5DPKA
FR0RTKJD2 7A1A7A3YX
ECJERDP7M 5FUW64JPU
-H13MRO83 -AJ74PPKJ0
-16WMR7M7N7 D6XNU69PX
FRDCO2DFN 7B0LP47QM
FRDDGQRMQ 7B0LLEDA6
-L54QOZIHN AVRBQ7IM4
FUW0J55HI 79J86FZ13
FUVZU4ZYK 79J89OSYV
16ISNEC4U4 10VLMAL8X
-L4OPMPFHQ AUPMRJKDU
-L4OPJVHP5 AUPMR2LT6
-Z60P4KD0Z CTUNIFE7H
-Z60PPD1OH CTUNJZWL0
G058P9FKM 7MYPL655Q
G059JCIVG 7MYPH15NT
FUVZW7PUG 79J89E4S4
FUW0H0GVF 79J86OY9N
G084UHMR6 7N69AQKRU
G084EMUZO 7N69CX3I4
EFX0J4RQH 5F3YGWYCY
FUW0X26G3 79J8BN118
FR0SBHRS3 7A19Y4KW3
26 190 0
-16RNTQRM01 DEC9MZSOT
-H8THVMAV -AHMP7YU11
17AP9WCE6W 18QP9P22B
-L4F3VJSZ7 AUOIYMHXS
-H8Z2F5VB -AHMPQKE62
-L4E8JZV52 AUNJ1NL0M
-YXXMJFGRY CTZO9KZSX
-LDA8X664E AVQ1TIOJO
-LDA7V3HET AVQ1QIQD6
-LDA8SGTXH AVQ1UCPEY
-LD9W88N8T AVP6HV74X
-LDA93KO8B AVQ2LQLQJ
-LDA864Z7J AVQ2HWCZ7
28 190 0
F2W3PR3S2 6DIYE86UV
-16KS1PASMA D5NHPNBRH
-26GJVY8Y -AHJL7M0PE
EG6NIUO6G 5F1P2VK83
-21HMHIMP -AHU1F1UY7
G0UBVQTJD 7N36PX3R5
ECA49INES 5FYJQORFH
G0SERLEU3 7MVIKE80I
G43650TA4 7MN3D1QED
EG6MKDVZX 5F1OEZ8CD
G0SEGMMCW 7MVIQPV3F
-LDTLZF57L AVSAO5V3A
-LLASC4K66 BNX9VALN6
EFAP2K9SK 5EFBHQF9K
-L3WIFHGSH AUN7P9HPY
-L3WJAJ2MY AUN7SU608
-L3UWNLOSC AULAXGLVC
-L3UVNDO28 AULATAHN6
EC1YIOU19 5F6O8X5MY
EG52ONLAX 5F0J8RCOK
EAHNFI9MS 5FKDD8AB4
EAHNN3EUT 5FKDBGK9U
ECA4NS0MW 5FYL0BZQD
-L3UJ34W2P AUKVY2FPZ
F5XO2KIY4 6COQP0GN4
-YY1HITO74 CT8WFKGYI
S5DD3EIZZ -6FYO7RKDL
-LDTLM3GWV AVS9V7I5G
EC9NK96PX 5FX66T5AI
EX8JS0W9M 670T3MDL5
FPR5H8HNB 730PJK6S5
EG6KKP9BM 5F1MVZ9XK
EG6KUH7PP 5F1MTOP1U
-LMPV9EEJV BPQDAFLXW
-L3WK1UI2C AUN8MA179
G0SEFWCJL 7MVILV2AE
FMI4H5HYX 73ERXH2P0
-LE9U4SSPS AWUFJIGSC
-LE9TIL15F AWUFGY2N7
-L2FQEDPRP AVH4REU0O
EFCAI2FA4 5EGDNP8V2
-L3UVT0CKR AULATXSDT
-L3UWHYVMG AULAWT853
EG6NHIU8B 5F1P34YNY
FMGPZKNQQ 738NS8DGZ
F6BBDJ2N1 6CLJQ85KR
-LDSP1OBDU AVQ47P9HJ
EC1Y5X09P 5F6MBTBS5
-LYOCK6U0E BQS9B4IDY
WXXY356JX 4Q7M4BAWS
G45P03J1L 7MP4NQFEM
-L1JMUAVJK AUCM024IC
FLFKBEUGC 73DB43RVC
G45QLD75T 7MP69QHFV
-LDSU4YDU8 AVQGC8E0J
-LDSTIAS1E AVQG9MQSP
-LBF4BH1NI AVHICM6DB
EGVIWBDA2 5E2IS2FV9
EGVIQ6VRO 5E2ITIAZS
-YZX238V4G CU26YZHB5
-LLBEC3FCO BNY1ZZ43Z
EC1YLKPOE 5F6O88VDI
EAILTMLZW 5FM9G04PW
-LDSTB2SSP AVQG96ZVD
ECA47KEIO 5FYJR4IOD
ECA3WIY49 5FYJTPB24
EFAQKFE7G 5EFCEEM5X
F5XNG7LN3 6COQ9UA2F
-LDTMHX5BO AVS9XIBAZ
-LDTLNOHHM AVS9U1ASS
27 190 0
-YRX2VXDN5 CCAN7AEL3
WU762JSVR 4IUXWGRRG
-YRX3BDYA8 CCAN8WNVP
EAVO1P74H 5FGHUUCPN
-LC2DBXX8X AVK6IOPPR
FM4I6RY38 73GWNB75N
16U2ME2Q05 1UIGX8K2Q
-L5NMODH4Q AUUI1SD2V
-L487H44TJ AVNK3Y101
-LEUXQAGIK AWVTLG9SM
16U4EGCPUQ 1UPABVE9W
-YYROEM9R4 CD0EGIQNE
-YYRPOXHDR CD0ELCE52
-YRX3TW9VM CCANCOET9
-LC1X45UO6 AVIUDW3MP
EXSW8CGY3 66W6ZSMPX
F5RE0MKKB 6CTTEXLVD
F11D4TYA2 666I5L7ZH
F11D8QWAA 666I3O924
-LEDFERCID AVSTGD2JQ
WTA280ZIL 4ACS7LU1P
-Z5VNZ574G CRV81XK4N
-Z5X5GQGNW CRTZITU1K
24 190 0
17AMIL0KOK 18S1N9T52
17AMIORXW5 18S20CY5Z
-19HFJUJ0X0 DJ8UDTXF5
-2ADBEPTG4 9U8949IBZ
32 190 0
8C4QD42S5 -69OTKIG9Q
-NOG3Z66UB BVE8G1J90
-NOG40T48H BVE8FXIZO
25 190 0
SOE7UCNXS -6C4G56FML
-NEBDNZBBU -CTW7R3BSB
30 190 0
PGJNQAY01 65ODWL0JZ
21 120 0
-16UG2NLQ9X D6JIVRYMG
31 270 2
FQ4WLLQ3T 72Z2DI7I8
-U9EGZCOD -AJ3BUJHXL
-L486939BM AVNISAYWJ
-YO7ZHEAQK CBVNSYFL7
WS1PCO9NV 4PO3EYNY5
FPZ92Z85I 72UBJ74TT
-L3B35YK52 AUJX3GY0Y
-L39YSLTET AUIKM4XAS
-Z2GF4883B CDBVQ74P7
-YYTJVPYUA CCZIEIC2C
WKHT80PGB 4CA0X3URT
WKHT33RKP 4CA0Y6DBZ
WKC4OY6Y0 4CGUJYM1X
FM2DKAFWN 73ADIIUVF
-YR5AAVL6Z CDYN355YS
WUGRKEZIG 4H65DYY8A
ATPNCEQ1C 7GYVE2QBK
OYJZJGKTI 5VBMKC6
FM2DP6GD9 73AEFXUQG
FM4CA7K4M 73GEX62UT
FQ4W4MXYR 72Z1ZBCOO
-LC2CLUG0J AVK6FOU1I
-3HW2NJFQW 8MDF5B3NY
X0YXCWRIJ 4RW385NLC
-Z0UOJ12L6 CF0DTFA0A
F35DR26VT 6DC1YTXBE
WX99KLYCQ 4OK2P1GDL
WRLNTJT52 4AVOWQ2S0
S9PJNEM7E -6EY30NP8K
S9PIJVP22 -6EY386UOQ
SP8A95B50 -6BYN0PVIZ
SP89HW7UH -6BYN5ZHWS
OYUIULOB3 5C5MN4V
WS1CRSMK1 4POB576FH
WKIFGEQJT 4C9B1GUNF
-YRQ1MOYWZ CC74NDARB
SNG87IOS8 -6CATFOB6O
WY5488WNY 4T1YXA4VQ
-2L8YGHN33 9TM2K9I5V
F5N963UAC 6CR5YLVWS
WPQTFUPZZ 4JT8OQWFM
WPQT6X9T0 4JT8QM9YZ
WRLNP8NLM 4AVOX97Q4
WR49OHHVV 4ATFCIZSL
SLJ4096H3 -6CO5FMUNI
WKHTJOADT 4CA0LQE30
WKHTA08N2 4CA0NU5HO
S9P82D50W -6EXXFU06G
S9P6PW7N2 -6EXXP2IUR
-YYWMP8K2U CCY2YFCMI
WU6NKELT7 4IUVTNLBT
F35HUQNWG 6DCTOAQXR
-YYVAPZ75R CCYPETSZA
32 50 2
WSTSHFWAX 4U3IVI7T1
WSTSOY1PU 4U3ITWSBU
-Z7MEWQZHB CRYDZQBAQ
WSS4CS1Q9 4AMDBPYR8
EG52JAS3R 5F0JA0LKS
WRODKUWAK 4RKP8M4JR
X0XKHMVT3 4PK30QR0Y
WN2QZV9ZI 4BPR54RYY
SF1ZWQTXB HHT9GRWI
WSO15ONRJ 4U8AIKL28
WSO0VZV8L 4U8AKMOK4
WSRK4TE4Y 4U5C4VFA6
EGUZ9K2PE 5E21H2O0O
WQ8D3RSTU 4Q2FVYXZH
X3CG8K2OA 4RY42OMPH
WYSKU2F86 4STPDDR8S
-N0H40R5IK -CRW3R3Z5X
WMNXA1EVI 4BYL80F2U
WTDA9QH48 4TPB7JXY4
P0UGEMP3I 1RG3IN8T
WN2Q9053X 4BPRJVC4B
-YXWGMQQ1G CR8NDRNXQ
WYVBXKPR6 4SUA3DWUK
WYVBE63A3 4SUA7JFMH
WPWL17LFC 4JS9EB5BC
WXY1MZ7AR 4Q7MV70ZW
WXY2P0ATK 4Q7MMW8DO
WLJ97SQTR 4C7S266VS
30 26 2
-R3S0KRAY -AIQGY8ZBO
17OFLXF110 -QHQZ69XQ
-3IYTX4W71 8LPYM1KRO
WWSDZA0QA 4OMB7N63J
30 280 2
-R3QU82XW -AIQGTHEAH
-2WMZECYLW 9WXL12JSN
-19J26XR3MX DIM1IXJYI
-1Z8XQFJA1 9TDADQEKS
4OUMHKYM -AFCEC6M9C
A8JH2QU6K -5XR6014GJ
-1ZAFNVTMO 9TDE5ZJW7
SQ4G1BIBC -6BSD1CQAJ
12AFPFJ8BS 38WKLK4K7
AUAM8GUPK 7HHU2V13C
19068FRQAR -RYB2EICF
AUAM8PNI1 7HHU38QO3
19060DBME7 -RZ335K2J
29 26 2
-NI5I7I121 -CTIBIIGGB
68QR6HWU -AGWR8TWE0
-19IHPZJ9A1 DJ59JDF5P
-JGQYV7UUN BIC6XDB3O
-3UECOIPKU 8ND666A7D
-19I2JZ860I DJ6A5X7O1
-WFQS1IQEY -DMBG32F38
-JGQYRPL05 BIC6SXER1
-19IA84V4Z1 DIDIU0X7O
28 26 2
-W44KZU4S4 -DL735A74B
-33CPN03WK 9X4Z4002P
-L8UBV54S2 AW7TUSWYN
-WHH0TE2VF -DMDC6M2OO
-J4WZUF2XT -9NWOUMV8G
-6OE0DLVSM -B7FWAUXWC
32 270 2
-Z7MEUQOBA CRYDZKZNR
WY2H75GQB 4OC9KWPUC
WY2HA5BJJ 4OC9K8RE1
WU6QVTUT7 4A5013H66
FMGQ7TOOH 738NRTJZK
WSSRQALNO 4AMK8F01D
WSSRO8ZIB 4AMK8V6UU
WSS3MRPSR 4AMD5S2Y6
-Z4XQE7OQL CFGARGT84
-Z4XQ490C0 CFGAQE15W
F62LV19KB 6CSA954VP
WY5K3DGN8 4SPQY2BA9
WY5KCO7MM 4SPQW2O5L
NMYL37IG5 28F2T7BRV
STNH39HHG -6B3M5PI3Q
-YMY73YMO2 CBP5LS0LB
-YMY6U0583 CBP5KQKJZ
EG6NR5VFL 5F1P0VJFM
SROH1MBDK -6H3X7I6ZJ
-L1IKTR9NE AUB9SSVU6
WSC5REP00 4PN4B9389
WU6Q22D2Y 4A4ZJAPHW
WJFDYPVWS 4COAMUA2A
S64AJ9OCS -6L2PL0ATL
X1ACDMP8P 4RTMEIMBK
WN2QSRX4V 4BPR6OJUR
F2W3IJFT2 6DIY18G72
FPK2VCZ42 72VBLHAX3
-1SUE465I -AHSXU9L75
FMGQEWWU3 738OOZS7K
X2DMR43SY 4NDPIO2LX
WYSKK420O 4STPFIGME
-YZWYSZVT6 CU25S8TCU
WY229G12G 4SPA8VIWI
WRQ9OET95 4PQR3B6GX
WRQ9L5GSL 4PQR41181
WQQQRAEVU 4U2W1X54O
WQQQLG5X7 4U2W35SQE
WWOB0L673 4OOQ1GYJS
WWOAXQYB9 4OOQ23M4A
WQPJ20K8U 4AX4BM090
WQPJA4UMW 4AX49TUU9
WQF704WEI 4JO4J8SJ8
G45OH15P3 7MP4QZTVB
-2893HR00K 9UC0K9IEZ
WQALCKTDL 4UQ2HNN6L
SNDIYB3XP -6HWNOTXX7
-Z3NUGKSHU CDFXT66MZ
-Z3NU4VGAA CDFXRY91G
15AJHPDIZ9 -2UV8L2ID5
WQQQGKIV3 4U2WGEZHC
WQQQABKWI 4U2WHQRFU
WU2PII9RO 4IWHIHWN8
SA5UHULAE -6EUZ6FX6K
WJFN3WN56 4CNWRFY6P
WJFMYTFYW 4CNWSJQQF
WKLK141TM 4CF44SFWI
WRNITC8K4 4PSNPPFWO
WRNIWQJWO 4PSNOYI85
76BLPLXC -AF21ENZLI
S57JQ1C1T -6FSHHVJUX
WZ045NWRU 4SVC8TVAQ
WZ04K9KYB 4SVC5PDPM
-Z4YH91EIU CFEPWOD2R
WZ01T4JK4 4SVBP8R6B
SAYT7X29Y -6EPAH3UYW
SNEBXFLV9 -6HW4J386S
WROFUXRW2 4RKMWR6C2
-O2INMWQB1 -CVDI20F81
WYZO0QFPP 4SV8O3B65
SAH5J1JNQ -6EZJ804MI
SAYLDA1MD -6EP7TOVY4
WQIGGCIS4 4Q0E8Q99M
WQIGCY2RU 4Q0E9H6YP
SO7FDYT8A -6HD6GPNOM
WW02ZEYAX 4OU383VD4
WY2HH8C7X 4OC9LH9BF
WYSLIB3WX 4STP86YV3
WSOURGG25 4U7LO6GKD
WSOTPZST7 4U7LW4ZMQ
WPWKTSCFZ 4JS9FV63I
WY5LEFCVC 4SPQXWKWC
WSTRW5ZPO 4U3J02PEF
SNE0F5KHU -6HWBWTDTO
WRNIR8YQV 4PSNUG08A
WW02TNZJY 4OU37IXBY
OWDR47H44 -5HZP1PCQ
-YXZUO0HZH CRA62F6I2
WY5M7Z5PY 4SPQXZ2Q3
WSO3IPWW2 4U885CHHV
16OEM5ZH3A 1HEN046UA
WYZOK7ZXF 4SV8EJT6F
WYZNK56LE 4SV8M9QVL
WROGI2OR4 4RKMZCPX4
OXTSVG8HT -5S24S7XZ
WWK3N94MU 4OO5KNF89
WSOU6XY7Q 4U7LNZ21T
WSOUOYNQT 4U7LK58F5
WX00OPRBB 4OKMHN93R
WRQ9TG5IH 4PQR26ZG2
WRQ9G55R4 4PQR54IO6
WYSL2IRFE 4STPCKLTL
WYZOI7MMF 4SV8EZAP0
WYZNM5IVV 4SV8LU9KW
SOSNTGYRR -6C1GROURX
SOSON2MOF -6C1GLYYSC
32 110 2
EGVIWR0HU 5EVS0K8M4
G45P7P3YT 7MP5C60RC
G0UYUN6BX 7N5JBQ8WC
-L527GIXFX AUS0HT8A7
G0UYWV043 7N5J5P2H3
G45OJXF1J 7MP4QLFUF
EG364P9DH 5E8MXFNKK
FWYXDDYCH 7L1PS13NP
G0SEXG46A 7MVIO9LIP
EC1YZWSIS 5F6P5P9W6
-LCNJXNLME AVMBT3XTR
G45QWGRHA 7MP6KGITP
G45PBP0IO 7MP5FW82X
EC2LFMWKE 5F96UF4HF
G0S7WBLEP 7MUO63WMJ
G4KS9607T 7K0DYYHZJ
G0UZ186BZ 7N5JCPRHS
G4KS78O96 7K0DXOGD7
G45QTRPX1 7MP6IYVZ2
G0UYXCU0C 7N5JCYA57
EG3452AC8 5E8LC0OF8
G0UYCFVAC 7N5HA03OZ
158E0DKUM4 -3D77IMG6Q
G45PGSXV4 7MP5F6DE9
-LG573XGI7 AW11F6L5M
NLEQ28MJE 29EWIIN0B
EBL2REUJY 5G4EMWWPF
NMYO3FBQ0 28F8PM0E3
F2H96L31H 6DHNVS53V
G436TO5E8 7MN3ZEBKN
-WGL4XLAIG -DMF2TVA7V
-WGL4WE7IQ -DMF2TRPR1
G0UCJP9ER 7N37808Y4
G0UYJ0WUP 7N5I2TE1P
EG4JSAA0T 5E9QQ7CT0
G0UYUWTM4 7N5JBOD32
G45OKAHZT 7MP4PWSUF
G45QOX066 7MP6JNGNM
EC23BSGEP 5F76UCBQ6
G0SEY0C5O 7MVIJIINN
G45PHZG6N 7MP5F2H3Y
EBKGCYT6E 5G30GIEST
-L2RATY3CE AUIGV01TU
NMYKY31RC 28F2OQBMB
F2UY99HW9 6DEHK3Z9H
EFAN4EWB9 5EFA5D9FW
F2W3WG7WZ 6DIZ3ZLO5
-LLAQAKAG0 BNX7940AJ
-L1KDGZ7HH AUDJNJR8O
29 50 2
193VA4FNIR -LGJSKVRN
-11HO4E59BY CZYETXXGU
10BY28YA09 -4LJV94EOA
-3GXRQXPIJ 8M8HUDL6J
WPA9MJI63 4Q9Z3IA1J
OTC1D0CKY -AUO0CANG
-3RVV0DQ93 8N04DRJUI
-25D6L7JDK 9RWS5RW23
15 26 2
I8E8PMOSP 7BIVG8O1M
27 280 2
1934W34RCQ -MT81QHK3
-J2NSIYIRJ -9NNEREG2Y
-26HCPK0CJ 9TNA1HNNA
-IPHEURCBM -9M5CBBL5V
-X035LP3RS C75RAYJ4M
-WMQU405MT -DMU5VWTDD
-WKRTX9JS5 -DMRRCO9YR
-WNU444NG1 -DN0T8XSGT
13TH93GDBI -3HG7MV2LX
-YTX1BGIXR CE9FIVZ81
-YTR1RR286 CE77VKBZM
17LNMLQLRE -10ED4FW1J
191S22I1IA -SJBJ02SC
29 270 2
WPYACLS6K 4Q64RL90Y
SOE1ZGYZP -6C4J9CXNR
SOE13PSF6 -6C4JFHPMV
-11CMDUR54U CZLWE28M6
SAJRKVNL1 -6ES5SDOU7
17KYMDOIMM -1219JDGT3
27 50 2
-2P1YEF99T 9U1B735UE
-JLSV6BSV -794UGCSMW
WAVZ2CBKJ -5RWP2VN6Y
-IVIMIX6PR -9MU6ZOJLC
28 50 2
-19FPV4LQGN DHWL46ILD
WQTFQHS5A 4PZA0TQOC
15BJCNVN90 -2UDVF5MW3
WQVCTW11Y 4PXK2A92W
WQVKC4PWU 4PXDK0007
32 280 2
-36ZTVT7L -AG18KIRLN
-2NKF2D7TS 9VYTQWBUT
-N2IT886IK -CS2L1T8DD
-2L1W9LWO4 9VP7SUTKC
-2L1VJVAFY 9VP7Q42TK
WXG14LHS4 4SNACKC1I
-2L117L4Z1 9VNSSPPPN
-2KX2I17K1 9VONC0QZ1
-2KX1QJEJ6 9VON939NY
-NCQMASQI -AIIQKXN77
-2ATDI747T 9ULVVIWHN
G0S855UGI 7MUO4W42Y
OXSBOBMNP -5VFLLQ95
S8BIH2UOE -6F7C4S45J
-Z096BHMT4 CU66HL70R
WXG130CLC 4SNACZ0PW
-Z3XT5NYRL CUGHWE96B
-LBLO6IJ0R AWJAFTMYM
-2GX90W1Z -AHKWRNFA5
719H178C -AF2S3U90U
-G89PTP68 -AJEZQEXQV
WU2PL6CY8 4IWHHXO1H
WXG3CDZKZ 4SNAHPWJR
-2YL1PFJY -AG06XOHHI
G0UCRSVN9 7N376W4A8
76BPWUMK -AF21E6RRN
-260M5X5D -AHJJ6KXNJ
-Z0922OPKB CU655P76C
-Z68L2WGD1 CTDWN4N25
WZ025WUHL 4SVBMI95M
WXGME3NCL 4SNBHKBUM
-N2ISGFF4A -CS2LE9Y4H
-N2IS17PMI -CS2LCVIE2
-YX02H8NHD CSO546W7E
-6LUFI6EF -AICG628RX
-O2VC9MRNB -CW48V04HU
-58FIZ6V5 -AI6LD708B
-LBLNGSE2E AWJBBARMS
-YXZUZBHST CRA61607K
-YXZVNYEHD CRA62ZSPO
-6N0GJBSE -AICL2WJ7Y
-2ZEYIEIL -AG0AO2RSZ
-O2V8AXRUR -CW40BZD5L
-58EFVPU1 -AI6L8GR0T
-N2IEBCMFM -CS2T54P99
-3E9LN6I3 -AG24ZFBC1
-Z5LLFOG1Q CTTHG8KMT
-Z5LM9JRKI CTTHIHR2A
-G52CV7YE -AJ3KJMEWD
-N1AFX75P1 -CSQ5H50WV
WRQGU770T 4PQM7XZ3B
WRQGMUJGD 4PQM9KACC
-BW1XHW77 -AIXLWX8DO
36 280 2
-8HE29U0WC -BE9EYPDUI
-8J4WX35WS -BCZPEBKEB
-8J4X8ABYR -BCZPEPBXW
-8HDQN3LMW -BE9LJ023B
-8J4L2I42A -BCZU7GZPT
23 50 2
13K4ROKD1S -3KYAAHWXS
30 50 2
12DLG2HBUM 37TI3EF6V
-16QD5YNGWD D653XQNDW
X5BP7MHJZ 4MPS3CYUM
SQ4QQOCXR -6BS656UNY
WQDFM8PPJ 4Q1I3PH6I
WQDFEMFYT 4Q1I5DSVG
SQ4PQRK7Z -6BS6SCKLD
193RXMBT76 -IE6GRGZL
-JSP8A386X -9QLHGVUWW
SCG1PZDGD -6EF2OTS6A
-2UFSDUNQD 9WE23VKYL
-3J2ZFTBV1 9YSQPBVKJ
FKFND5BET 73HSYJJT6
-L6TJB8J9 -AI9RKHXH0
OVHFGPLLA -9LEIOHEE
-1VWPKTUHB 9SPCV11RI
-1VWPMGPNX 9SPCV7D7C
25 26 2
-BMLS86J9W 9P9X3B8OS
-WOL8Q55HB -DN30TSTDX
-KGJ52171W -9TAADQ9TD
-J3LR3NFS4 BH7JOVVY0
C7US7XVU7 -5KMJD530R
YYYOZKRSC 41YDU4LIF
-BNVXAZVAN 9PFPYUM5D
-IZDRO4W3L -9N9FYOK00
-IZDR2BFNR -9N9FW6PU7
JGKBU40ZA 53GPAQWRA
-6WNMV8ZVI -B8A8K3DVG
-KIN77D5JG -9TJ86L3GG
33 270 2
16SI0E8J7G 1VAERY823
-YZ8PUMTZI CU0B4BB4I
-16WM3NBPYP D6VIOHK0X
FJQES22BZ 73KT8JS9J
-L30YGOEAE AUJLNOMDK
-YZ8PE98IR CU0B12I2X
EFZLN4F01 5EC4AOUHQ
EFZLST4ZG 5EC49CRAI
30 270 2
S928WLEDP -6F9FC7YOG
WL19XE70G 4C5SC921S
WC3SK7M7V -5RNIJ7RAL
16S2DQYIU3 1V2N5D03S
SCFJJH4DS -6EEZB9XPM
S8SKNGMTP -6F413ZMFJ
-16RXGTYOFP D6FBOGKTY
-16QDFRENA4 D6993Y2UN
SMIVINWJQ -6CHBOU1FX
SMIWU02JB -6CHBFPHD4
1915PPS5YT -OJ0W14EK
-2SFQ2B0RC 9UDOFAILS
1A8XV98P -AFIWLLBPL
SPO6J6KG5 -6C2QG8LKU
S929AQIZA -6F9FEUMIM
-29ES2J6CF 9UGH2MXU5
26 26 2
-19GPYB688F DI9D3OYYH
-6XYKS2H40 -B8F4OJAV9
B20DBOB1U -5SF5T04IG
-BJFMUQQSZ 9OVASE9L7
-K542VZNX4 -9RZYUXXVR
-1YL1EIPDG 9SSPCWRBO
-19GORK7WTH DI4Z1E8XO
A5LASPGMF -5YA2JOQQJ
-K8S0MVJ40 -9SEUOPU2Z
-KI17KIIRO -9TGDQDU06
-GOYX5LUXQ -C6V7WS4J5
20 26 2
LHLWL3J6C 4PL1CHBKJ
CCVJ28MJ3 -8ZWS9F919
O559A99H0 -11NV72OXW
-UFX3X8GQ1 CH3AY3IKY
33 110 2
EBEJT12BS 5G4E1H2EB
EBEKHPO6Y 5G4FCQOZK
FXAI82M6E 7L0W4QG6I
158XPS53DL -3CLCHSYA0
136LV8MJ1N 382DIFMRB
I3U3N39CP -87GPMBCSV
I3U3LY6WT -87GPMHAC6
HYUSY1NDV -886KP4GPZ
FZHM57R0L 7KP4KKBU1
EFVAVVHAR 5F2SCO8CK
15FD2FOJDF -2SXB93J1G
FZHQ1ZD81 7KPUK72HD
31 110 2
-L5NL6G0DO AUUH2WCX8
EH859O51Q 5ESVAMXZV
F5N90QXC5 6CR5LTX9O
-LC1XLH0B1 AVIUEEHCP
-L4862F2IZ AVNIRJ5K1
-M0EBNEMAK BP91BSTXO
EXSY1BUY3 66WAKHSUZ
EH85ZGD83 5ESVX3BQJ
F35DGPKAE 6DC218JSN
S7WDLRYHH -6FA7TENPA
F5N9HS94A 6CR5VW17M
F35HIT8BW 6DCTR2LAU
-L35KWNXK -AJNCNJ7JF
1N9YHWRSF -6X5NLU2MD
1N9Z8LD81 -6X5NFSL8P
31 26 2
-L5LBPLZDD AUS3R17I2
-YR561JB0B CDYJNJWX0
FPYE6BWDV 72TLQMN5M
-31PDN117S 9WYP1LIZU
-Z0WI2SCEM CEYYEVZ39
-B2J0HNDI -77YH2NR4E
27 26 2
-WQPTQGVPJ -DN7NJBEP0
-WWWDY8UGZ -DNQPEMCW2
193MUPZK8G -L2P4XWPO
-14I13WIOPI D21P6YQAU
-WLC0MS8TJ -DMTF89GIY
-14IH4FVQSG D3LMI5YEG
-YTQSPKT07 CE74YNY5A
-YTQSCRKJV CE74ZNKWM
-WQPTG3FJ5 -DN7OD8Z2L
-YTQTHFW9Q CE755N9RA
-WKRTVGZRU -DMRRCIYCG
-YTQZ69BF6 CE77LGI2Y
-WNU42I86I -DN0T8T0RO
-YTR6D594K CE78DEUNC
33 50 2
FVX068M1Z 7AFK4PFCF
-YZ8PXP9TM CU0B4JV1A
WXJC9RFIV 4SUI231T7
29 280 2
-19IHPYZ4N0 DJ59JG4US
-NI5AH3DUV -CTIB9IUS0
-Z55A2KOJ1 CUJH3QFAB
-NI4POWU0I -CTIBUIM13
1PH6JWEXC -6WT8DRA2C
-YYX2X0GM4 CU0GAYOOW
-WWNRIVN9G -DNR0HAY0O
-NI38VVUGK -CTIDQTPOF
-NI0AVXBV3 -CTICHTZDN
-YZ1JJ1ZO4 CU2GFW9IH
-NI1NTGLVF -CTI8I7BOI
12AGU7RL0R 3936PE343
-NI3Q9O7SA -CTI63WW2L
-NHZ9E1A00 -CTI8VTWV8
-NI4TB5ZUV -CTI9OXYRN
-NI1DI49N9 -CTI7J8Z24
-19HO0VU5GM DIZUTMR8R
-NHZ71KGUY -CTI8NR798
18ZEMTX2QY -U4PJ7GKZ
-NI4GG8BM2 -CTI8IG1Q1
-19HHW92T4F DID6M8JC1
-NI4O2O7J1 -CTI909WI5
17 75 2
-DR5IEZNTN -9126FWTWK
L8ODZ5AVB 6T1DD9MUC
-164BBLF4DA D3U28WH5K
-166UG212K6 DCZDEMO5J
-FMPCKCBO1 B6IBFAVYG
-DR5JAOBXB -9125NA552
-EM2SHZ17V A2R0ZJY7Y
29 110 2
FLLQL0ZD0 73CKKQZU4
EFQHSJLI8 5EBM5A9QA
EFQGBSL7R 5EBL1B8PN
-J85FXZEIU BHN11PWL4
X12YOVR8S 4PIURJRDX
EBWHFVJVX 5G1OUCEPH
-9HBRM72IO 9F96Z8XP8
24 26 2
W5GOAXT7W 4WBLYCKF7
13IJ3R7K5L -3LJ4X91CU
14FYHQXSNW -38IV6T32K
BKH7UEDF1 -5P0DLLWL8
HK7VUSL4K -4GHSRAJZN
-J7CTVTJ7K BHIAY722G
-NVI7FFRO2 -CUQH1P9IW
31 280 2
-LEVFBB57G AWWWIIS0J
-LEVF69FIX AWWWHXSEH
S52Z44Q18 -6L9AXAWOR
X1FF238VM 4NL92OCOH
WQN8VVKVD 4PZ5TN3ZQ
WQN8UF1VL 4PZ5TYO2Z
WUGRU0W5W 4H65BWTM5
-Z0WG1HN5T CEZ040VOC
-L3AJKQZ8E AUJ9M0J9T
-2VI2P5U7K 9WT6O41F0
WX99QVAAD 4OK2NNH6V
S7WD6A2GT -6FA7WCSSO
A8CRDRPQ2 -5XSEISSM3
SNFTPRBRE -6CB11A9YF
-2NWNPD0UC 9VI046O9C
20 280 2
-KLSNJNU91 -CJU1T84S8
29 75 2
-14IHPHOKFH D24F1I82S
19 280 2
-69C14N7JJ A8ECNB3O7
15 110 2
-N8Y3MCB2E B3DA3L0G4
19 26 2
BMTXSDPYD 7I319F4XC
BQ4N9XGKT 75JIQRZ6L
FAPHCNO4E -4BA9LC372
ANDQZS87C -95BW7YWX7
26 50 2
WCSEJ3W4D -5RIDEXDJ9
-Z7TLMO0L1 CTZIR2AGN
-WQG4GHVTK -DN5JOH2YV
31 50 2
-YO7Z3ETU6 CBVNRHTLN
FQ5FGLOS1 72ZIB1Q51
SSUVVEAMX -6B969Z2OR
-YO6L6RB78 CBUJTSXB8
-YO6KSXIOM CBUJSCXDG
-L3B2YJN0F AUJX2M7KA
-B28GCLGK -77YGIEKFH
X1FB8WLB0 4NL6O4021
-Z2GFJHCY2 CDBVRSEI8
WKC4K1JF8 4CGUL111V
-YRX7U6Q10 CCAOO05Y9
-MYO7KSX3V -CSHJWMNUG
SF2U1K2H6 QN4QZIWN
WMU5BASWC 4QTFN126G
P0ZAM1K4M 25I2EG4J
ECY9ULZ96 5FSY23D9N
-MZSFUFDCC -CRU0E0S11
-MZSFWUWXZ -CRU0E8UGO
EAVOA9MHB 5FGHTBYXO
-Z0WHOYC2D CEZ0ABMRS
-YR549FUYD CDYJGIEFY
SP8R6XOT9 -6BYCTJ6JR
SDGGDMY0Q -6E846RJQL
SP8R89FOW -6BYCSUQYA
SA0AJAG3P -6F2XXCJPT
SA09CNDCQ -6F2Y5H0LD
12 50 2
1566XA6GXL -3D9F2XTFS
16T1DWEU5A 1V83PJPM6
27 75 2
-WQPI204LH -DN8KJ57ZM
-WTLPUN2X3 -DNI6GGFLR
28 280 2
-L8U780I1A AW7SJNQKK
-LAAIVMHKT AWDV83QB2
-WR9ZCWDJ9 -DNAVDC7WY
-WJQU80VFI -DMKKN0LX6
-5H9F96GL -7744MDTXR
28 270 2
-2UN2T2MR4 9UMT1SEV8
190YA416EM -UPWTPXSN
WQVCW7G7J 4PXK4MC9S
2VGW6G19 -AH7AQCG05
25 280 2
-KGJ5J9959 -9TAAFO1IO
A2PMNL0WV -5YSK4ISFB
26 110 2
S6JE16CK1 -5VL7FJCO
O3U6ZYYIX 3TX5U3PLW
4MNJ8VCG0 -9WF4R3CGQ
26 270 2
-YX1QVSXA9 CTWNDZ44P
17 26 2
-AIT5X5DDW -BKD5QF8D0
-Q6528N8WR BGB8EYH5J
23 26 2
YSJ18ODKU 43FPAI5TR
YSJ14XK62 43FPBD2BS
8EOI627ZL -9FHWD5ZXZ
8EOI4OZGQ -9FHWDC0PU
IFO01JQXW 6QK5BKWAY
33 280 2
-D1DOSR0A -AJ28TDEEJ
30 110 2
FVHU4YJVF 7AH47SW43
-16RNYWOW6O DEC9YP2XT
16PBB0N2HW 1NDHZAWAE
1915G2HV25 -V1TQZ29N
-GDFS1F11 -78R8K5R1N
14 280 2
-6UMFCKH05 ABCI6DPCW
-6UORKQENR ABCQQRVE8
18 26 2
D9FSHDHQV -8VB4RHD8G
DBW3BF42H -8SAQYDFU6
18522UBCFF -1UO78W3XD
26 280 2
BNQLA51HN -5OEIYA4QB
-K8ROPHNN1 -9SFAEUKXK
-BIPHL6RMZ 9ORUYS638
-J2502SGFR -9NL9MXOTH
17 280 2
5AA28IACI -9TKRQ2JQR
32 26 2
-2ATD2XZTT 9ULVTW793
-G89RF1LG -AJEZQN8BH
-G5DF5IBE -AJEPPCYE8
19 50 2
-18QOOUB8YE DIL2LAQW7
23 75 2
9XVBL3D0X 8FRESEH6O
22 26 2
PWN8BQTR1 64PXAKIA5
17 110 2
-17CTC0NVLN D8JEGEQCF
-17CV60DQQM D8PTIVHIW
16 26 2
G8B7JFSES -8GQMQ5XWY
OFTXP1JUY 6DUEFWP5H
34 270 2
-EO57P7J2 -AJ5QA5MWJ
14 26 2
-6U662MCQ7 AB4AG0BVG
-8J5A1VQQ3 -BCZK6QNBD
-8JGTDVLI8 -BD0RC0QYE
34 110 2
NNXDG8IAH 27W3S8J6R
25 50 2
YYYOXXKS8 41YDUI9ZH
-IZDA2K2I9 -9NA1FFIA3
28 110 2
WRPIF4LMQ 4AOMYQI4N
17AZNDT0BZ 18FW7DXGT
-O67WQEI1O -CVPZSRLQ2
-HF5RWR5E -AJJQFDW4U
33 75 2
7GJVF8U44 -9LXNSTWWU
13 110 2
-BB5RCOGDL AROARJSQ3
-BAC25V5OF AR0L2VJJL
13 50 2
3D19LQ4EW 7JK6NE93V
24 280 2
13IJ7NU1MF -3LITAHR4L
-IWL1K5GEA -9MXX1Q3HR
4JYENQBI4 -9WQYKBFU5
14 110 2
-RE1UI6KXE C7YUYNES8
-RE1ZMPQYO C7YVE4O14
19 75 2
SL7U1JGU0 -6HX88LHZZ
20 50 2
-LNQW8RL4J BO5RCH5RB
35 280 2
TMH7AZU3N 5GKKP57ZO
15 50 2
I8N6ESHA3 7BWONZB2U
18 50 2
MXY0S9QZD 6MIKSL4TA
17 50 2
-S8BPHQ1GN C9BNEGQWY
25 110 2
DIPQHUAH8 6QGXTXEDH
13SSQ57Z72 -3HP8677NQ
27 270 2
4VS4N96Y -AGRBSVRE0
25 270 2
12AG70K7SQ 395JL2NRO
38 270 2
92UWPX34F 7E3ASAE21
27 42 2
13IUN70Z1B -3LF7EW9SC
13IUN5JJDG -3LF7FFU8O
2SQN4IAO -75V3OENQF
WHZPPHYUX -5QE290SVJ
YZAQIKSSV 41VAU983Q
-OSCRS1V5U BAQUZTGGP
16UHEGK4SO -2NMUS9DVZ
24 12 2
WIMPZ90IQ 4COM0HIAR
OD9Q4HQHB 1OEE7S7QG
ON7B492PO 1GKOKEUEK
13MMBNPO4R 2EZKUVKGS
GKZZD1VNI -8C3IBO48N
178NOPR39T -2G38T1LZE
10HMBVFX88 3ZGK64AV7
10HMBSY2D8 3ZGK6R4TJ
S6N3N289R 57QWID9SV
Z71DO26UT 4AVGLN03W
-17UET7XTJZ DAIPQX5AW
-FLC3558D0 -992BQNH4C
CS13VGAXG -8V623SG9F
WF1JOC03E 4X3DP6ZWJ
-C6DIM8B8Q ATO2DDQRN
-FLC38B60M -992BVGW2C
WF458BA7U 4U9XU0U03
QFHBD1WBP 5IWC4KBIW
192AAJOTZM -D17SBMU8
WV3UMVSNZ 49XOEBG26
WVCHOVJIO 4A2C6WG4Z
-15J9AW2YCZ D1K17K0RY
BCQA7DYG6 62R00XMLD
XC6VIKZ90 4PNHDXLOC
XCGEJXR42 4PYW5B65D
-PU9HV8N2V BDSUSQFZ3
GQAZYCEWU 7JMGU14SZ
MTWCYI9DG 2P0RG7KG4
HJJ8OYCIE 7F2EL22D1
193SJV623L -7SF2OI3N
ISFWDZ16P 6OUBCWVO1
10HM89ETD5 3ZGB7V2PH
-4JDP1VQ6F A343AZ099
HJTCODKRV 7FHCLX0GB
HJTCGDHOF 7FHCN1R4S
FG0PD5DQ2 -4A9RJRLOK
QXB936QUD -6NYWWYNOA
5AYN149XM 8ZJ3Z5N9W
-5LXOLMP0W A6LFLRDZ4
ISB9LAT4Y 794CMZ7YD
WIJ1P7T36 4CVBGY349
-5NY52G5QY A7BCL2XRI
-15J8ZO8GVL D1IXM5D5T
-GFULYZ1JJ AAS17CVXZ
YYZUX0O5D 3SF4V6RCU
OLB8V9HGA 6CH24FGP6
-HAK5GGYZ1 BC24MMLR2
30HYF9TRW 99IE7MSMA
CS7FAKGQW -8UYLMB786
-14ECE0IDDE CXATBHNHF
-F95BM0WKT B58FNUV4E
WV4NBZ200 49Y3MRGKR
-EUO2CUIOD -C13OXWNXX
U9T1SBYFS 4TJ09IMF2
XC26SP41Q 4PHVMLE58
KORJ3G7JN 3N0A2NXGS
-PU954R1ZZ BDS6SH4OX
-PU952JFX9 BDS6S8C92
-17UET2WBN7 DAIPQC9U9
WIMQ69W3G 4COLQ4DF3
QWD1QNYZH -6SWBQXIR3
WV3V857KC 49XOO7DRW
9IO4VSN3Q 8HPQLOKOM
115X6T04ML -4N1350NUN
115X6PG7FP -4N135YOK2
LOU16VM3Y 6TJB4I2UI
SDGS6JW2I 5PFZEYDRT
MFLI2RSZ5 66243NBGV
-OKFQ0WLE2 BZDHNPCDG
9I76I9T7R 8HBBK7BRZ
MXT8TO151 -7H3JFXUYX
115X38HQ34 -4N1D2M0R4
7TBVCLWJA 6RMDM3U40
WIMW6XZB4 4COAW32LJ
-4O9CITEVF -AZXYVBVR9
-E6XNMHBUU A0WBUCVZJ
QMYQ0X2LR 60HMLXL16
-FTAM1ZPD 9MVQ1D396
23 12 2
KGDDKVI8F -7RA2ZXD37
-I1ZYMX0L1 -CB4WLJB6D
12NQC3GPOK -3W9PSRZOM
9CTXC8AZ9 8IFSJ98HE
-N40PB0IEY BUTO6YE5B
157T5H7H1Y 1RII031I9
KGH7N46W3 -7R2QDSTQN
KGH7IZMG8 -7R2QEFWS4
N1JQGNN8V 6IUH948PU
18COSMX735 WJOS5Q1K
MSF3W73X9 6NDXU6O4P
PUM52NYOX -1V8VOBXP9
HK06BRBVS 6UKHJDTAB
14KBON5RYB -371PYCCHD
GXIGQ17BL 5XOXXSNYV
17BN44W4N2 1LDFE4B20
SK12NZ4AA -6IIWENLWW
10MVP0OEC5 3XHBHSZZF
-2XMVYYBKX 9UXLW4O3W
SREE8ALWL 5MVX4950V
SK166J9NK -6IIUMP4GF
-R6OEAR8HB -D5IWJY4FM
C5IMRZUVK -90VM495RK
KGH3CKI74 -7R2YPTT7Z
42L7O9QMS 92XFZM3XB
BNJ5GBPQQ 60I2IYL9N
128J0DWBGT 3IKH5ZSPM
-NQSQLWHXB B5EN6P5D9
S89WCV0HC 5QE0331KG
OFUTCOYQD -SJEJMMDU
125U0JGOY6 3B1BQ2B0R
SK114252T -6IIWOZIMV
-1Y8KGTNCN 9R5RWU58S
16WX98AEM8 -2MXOUAT1E
16WX944T63 -2MXOWEAHL
160U6J6TWS 1CJZ7OUB1
42L7HQTP4 92XG0DC7D
9ACZ9NL99 8GDJ60YR4
R3LQ9B892 5EPUGW7T9
-JVJ0JUP6X AQH3TEIHO
-1086RVLF0D CJPJG75CE
-1086TEXQQX CJPJM82CP
NLABSBI1A -7DBXDCOHR
MFWKIR6M0 6PCKMIMQA
-G24EISWX7 -C5AMYJDVD
VXPZ1D4XO 50OV6M929
10FMUE29IZ 3ESZSD22W
NNA1LSCAL -78KZC1VJW
NN70EZ1RC -78S7OKMEX
S8NZS13P2 -6K86KDOXM
10KUDE73X1 3S7VOOCCD
SR80SP9F7 5MEXUQEM9
DDR9CHN6L 7XFF6POSI
-SRHX248T0 BQLYQ700G
MP56N7I1Z -7IH7SL20F
163R8XATD4 -2FA1FDVAZ
-D5L1C8MJ7 AY2NQ34Z5
SK0VGA1KD -6IIZC2QZK
SK1Q3VK27 -6IIKKLOWX
SK0X8A103 -6IIYZFI3O
SKAMW0XFD -6IE73A8Z1
160UCU1AJQ 1CKJ0M5T8
NG07GMTRH 60GRD7JFY
MJ9CTE2U2 65I4VEK3K
GXHV0QFUN 5XO2YDMKO
OZVZE5YGS -28VUCVFFV
13B6ZGXGHN -40VMWQTNK
-1Y7O324W3 9R5PPSMSF
125TKLPYV9 3B034JYME
GLXML82XP -3ZOYIXLOO
RAUKO8ZZ5 5WD33FPRZ
-JN8I6D055 -CGKXRHFPO
-18C7M52H3H DCJ4M4ZFC
171AXHVPQN MWVDO3JK
DFOITL7PO 7ZOZ9WQOZ
12157CJAL2 2XYTUGM7Q
SK0WCN1Y4 -6IIZDROU0
SKQKVAJG0 555WMTIUB
SKQKNCJ2E 555WOAB15
-D4VYQI4ES AXF58CVSQ
E5DMMBKSF 7WA82F1TS
K4AL7D5UV 3T7XGPFEW
MM543IJDN 4CSUP8EY2
MM548SMB0 4CSUNHZ8M
181L7UTD8D 1581O77VQ
-D5LIJYM1C AY33XIN2F
VXMJA6WYC 505YXDQES
-1A0U75DP2 9Q5QR918V
18COSIFX5Q WJOVZ4NJ
SK0UBX0LJ -6IIZR6GMY
VXPYVOUWL 50OV7S8QT
KGDGYVN9M -7R9WAFEWH
18XWQIECIZ 85Y6U0SK
ERZYGW5MX -8O9NWCH1T
ERZYTYL20 -8O9NUKCYZ
SK140JN55 -6IIV1YB2G
10KUI3SR01 3S87I8G8U
KGH5C0BBS -7R2ULWWR9
17MZRMFR4R -82D7W7NW
17MZRL7BIV -82D3WFVL
GVQRPXUPG 4SAZ8OVL2
125TL01F0R 3B03YF85D
SK2JLNPZZ -6II9095CJ
XT6O9M9T0 4MAN8AJKK
XT6OTV1Y9 4MAN3SVO0
-XSHM5D1JF CQR50O1A2
-E3S21K466 -BYHRCY5FH
-E3S1NUGB4 -BYHRBM0PA
KGDDF39UM -7RA332DW2
-10B5N5P4XM CXRLYA90W
YYXX11F6Q -56RB39WRR
SK1SPHVLB -6IIK3C6YN
VXMJ2HAHP 505YYU6CC
130AF51KRE -3S0HTKM18
-JN8O5NS4H -CGKQYI47L
5BU2IFC0 82SKYFBIO
-XI7PXA7UF C7FJUBMWL
-XI7PG91YU C7FJSJ9QZ
22 12 2
14HTHLF8XX 2SBBMTVUZ
JHLUEHKI5 6LEEREWBQ
JSLG6IQTF 73TE9K7VA
-15CBGD6Z1V DB098KM2T
A0JVKOX35 6CHMVF6CH
-530F7CBOG A55NMJ6Q5
LTJH8V9SY 372RDBH6Y
-159C8Y8I7E D0I0EF4P7
-159C9T66QH D0I0HO1VN
-140W2TU16C D7OD6KS0O
-18WFPRCIDJ DEZHIKUX1
8ETL7ZE6S 8MM0T8BCB
9PDQ9LFKC 8GVPX0JHK
M9CT5I0JZ 6QDDNCFCO
-50J9CR0KO A4DVIHHQH
-DM5CU1BSA AZ26WAAMI
10B4CEYAHJ 413FLEROJ
3GINWGUKQ 97OGHYD69
-183JD3NU79 DHD8M8G31
-SQKQZUB2B CC277A9C4
-SQKRINRIS CC278UDQD
18YS783HIL -VP0WPFA2
-2M3QMT921 8GZZIRMH8
-VFTINXEDF -DJ28MAUG4
-PNOK4JUNX BE97UPGGI
-VFT9ITTE3 -DJ2X8IM9I
-9K71SXLOB -BGTOCD1Q9
-G80Q63HKX -9BQVXEVGK
9PDEWH297 8GVFPCUN3
9PDEND2GC 8GVFQHNSL
-WZJ5J1X2M COGSO1EHE
9PDSQB5PU 8GVRMJGSU
9PDSD5LJL 8GVRO6DYQ
7L23WULGZ 6T57JE1BL
-181VDPTH4N DBDW68ZQC
B5Y8F6X8P 64XY1GSAQ
-WY8R2BTOP CLTINBQOL
-OT9B3Z1BU C04KXH37F
-OT9BELDVH C04KYDXXO
T5Q0394OK 5K8CTXT1C
103KOLZS4B 3I1UF9SKT
14AFQEM1T9 25WNM1M50
7L20VNBA4 6T55JIPWU
JXCUDVL0C 3VL1U6XRO
-OS0SQLNRQ BXV7TW1TD
JXCW8AU1L 3VL5IUS2Z
-183JCNIJE4 DHD8LBRGE
-HG9X2JFLQ -CA2O1WBOF
U4G6PNK5E 59LSAU1LC
-2M4IA4S3K 8H02RG9WU
-39WHNXN0Z 8KER899AQ
33BHQBYS7 -A4XZJ6NHE
JR18WSS8N 716MC4YAV
-47RLGKIT 9JYFGGOUE
7R2CKGHJR -5VY6R40FY
194CPP5S9R -CBWHM06D
JD9OZ62C8 435LJ3EGF
LT1MC8UUN 364TUTA36
U5JURB7AD 5CX9QKQE1
-IQIFW921O BEQRX4YZW
6EEYTBX4 9KWCRTQU5
-Q199NOGOC C3W85LNNT
17VTAW57EH 197QC0S0Y
BWO08H65B 86UQ920SK
-13ZLP8E15D D36VM0ZXA
-CD8CF10O0 9TJD298L5
-SEQXZZ9EU BNWJ0109D
-Q198EJON6 C3W5O3LF2
BWNUCXFUO 86UKICM7U
-3ACO9H1KO 8KHI0YLPG
UKVNI2WAE -5YNGYAYHH
-47R2WXY7 9JYFDGL04
-39WQSPKTC 8KESS75JR
-26BCYQA5W 8FF5YOZNG
13K3W0RLWR -3Y2PJ6INL
-GOCLX8S2B ABSY4TGCQ
-TM0YK8UKF BSK5REVAP
BWO1ZNFT7 86US1WZJK
14I21J1B9F 2T1CSZZ76
OA3O57B0K -78XNGHRNS
-DM534ZYCB AZ1X72VDW
JSLHDHKDH 73TGBSYAB
-G80LXA9JD -9BR0K6WU6
-TX0DWPL5A CFJYNJQ2P
-TX0EAFBZU CFJYOO5T5
U4XIRK2RW 5B1ZSMBTE
7L23H016K 6T57MAREL
-Q01SN3IT2 C1LINTC05
14I26O3EKB 2T1SJAIPN
16YSCU1OQS -1T83I6C5Q
B5Y8MLM1Z 64XXZO0LQ
-183IXBU8HG DHBO7227J
TZPVC4VOB 4VCYAY2PM
A19OQNU2N 6D4WWVKDV
A19P23L1B 6D4WUM6TL
CYKKNG8WR 81XT5F8QL
-TX09C7AOB CFJOWUT1T
-QMG23BPQO BI4G2G427
31 12 2
-JVRZE0P1P -9QXYXF1CE
-JVRZD7HX4 -9QXYXBQCO
-WQPHOYO5Z -DN8LDZ039
-HH6BUUTFS -9H1C1PQW5
-VFAXU166F -DJAAIHQWK
-K0S2CPFG3 -9RIVW13QQ
-USCPU0SCA BYJMFAY4S
-HB2AI80X0 -9GAMOVRW3
-HISQMYKAK -9H71S0XF3
-HISQN43OU -9H71S1KLP
-WCJP8O4NK -DLXPL710O
-19H6OCJ63O DI3FO2H4A
-GAU2VLJ7Y -9C2Z7ZY7Q
-KIZIVRO6D -9TKMBT50T
-E6NYLNNKF -92ZKNETGK
-3XU0UMZSH 8OO3BW4ZB
-JVRJTU06M -9QYIB92WA
-UNGC6WDKF BY0HQLM3M
-UTE19LF8J BYNL5GDBN
BBHVWI1XI -5QO9PQZYN
-YPNIHBNKD CBZCHPMTW
-WLDBCUBB8 -DMPRBHF60
-WAIQ0CO3K -DLR1KYFB4
-1ZRSKOP7J 9T4A208ON
-KASTK9CGV -9SNIP1B0P
-19IU4P8STW DJ38OTSF3
-GMD3FO0S8 -9DEKALNVA
-GMD3FJ6LR -9DEKAL3EF
18WR3GZ9ZO -1368XRGNI
-K33IJOWUP -9RSAUBREZ
-K33IIZWJA -9RSAU8XX5
-IB878YVA3 -9KHHTLNYR
-KAT5J2CC4 -9SN3MI1IT
-W51O334TU -DLGS3KBQL
-H2NSBODQJ -9FBBO27B3
-H2NSBA18K -9FBBO0IXT
Y7HXMGZZ0 486PMRWX8
-V0C9KKF1M -DHPKVNO8V
-J9B7C433E BHNAHD3DW
36 83 2
FZXEDUBTC 79WJS2J0G
X5D3L2HJN 4RIHF6ZU6
WRNR4XMSN 4PSHVYSHN
WRNR3VNZC 4PSHW75HY
109IIXNDRJ -4MGM9XO7D
109IIY8E39 -4MGM9RWYL
109MDEYA3A -4M6KGGQG9
105XGAEUK6 -4VTHWP4KR
105XG9FE6R -4VTHWY1HP
WL9ZGMEGJ 4SYF1MD34
105TC6XZSZ -4W47YN03W
105TC6470F -4W47YUHIG
-YN1UNSEF4 CBSCXTD08
WOB99AX8E 4V5IJYND7
SWZ9SDKM8 -6AGIW59II
WQGWDEI75 4Q1XHHBU7
NNKBGFW2E 29LSLG2WW
15AS734VSL -3C9K5ZVBL
NNIR9V7IU 29IPZW908
G3NS2MADT 7MAZDQ38D
G0UWU8JLK 7N5AVETZP
WY5LM5QH3 4SPR2NCIM
WY5LEQ1T3 4SPR48MXQ
NNIPRGQTY 29IN1JK7X
WTUJSX65R 4TEYKLUP1
L4TKLAFYD -2L49JBPJR
WZ6IUK7HR 4O385D3UL
WZ6IV2ALA 4O385930E
EAV02DJL5 5GAFH0HY9
EAV02ZP7J 5GAFGVC2T
76BVA4EF -AF21DSQIW
109YPFP0TN -4VBB5V0A5
109YPEA395 -4VBB67USG
G3NRSRZCU 7MAZ5WQFX
-YMZPPRJXW CDGWWRMB4
-YMZPT3TYF CDGWX4LBG
WSTSJM862 4U3IV1HIF
WSTSMRZL9 4U3IUDAVW
EFAMVXWBI 5EFA5IEPY
WNB6B2ARV 4SINXSA44
X18UL9PQ3 4SASCVB1K
X18UJKMM3 4SASD8F2Q
109IIT0VZA -4MGMLH8BT
109IIU2K5Q -4MGML6WPS
-Z5O4FMF97 CDNWQFHHG
-Z5O4BBNS7 CDNWPZCLG
WQAE14ANE 4UQDLZHOM
WQAE4663Z 4UQDLC7MZ
P12CAOM1Y 2FFD2U29
-SRXKT0EY -AIX8LH397
G3NRH4E6T 7MAYXTOR8
109IIYUW52 -4MGM8YUDA
109IIXKGTU -4MGM9BKBY
WZ0TWYU6H 4SVI2G4YP
153ERHXQU7 -3F2PNHS34
G0UVK0VN6 7N55SJQU1
G0UVFBXBS 7N55T6ZPC
-YKXBWHCQV CBHHW6WP2
-YKXBRWQS0 CBHHVPPKG
G45P934MP 7MP5G9Y8W
G0UCIHKUX 7N36KPFII
G0UCH2L6E 7N36KWG4F
-Z3NMB1G6X CDGCL3M4E
-YKLRCI6NI CD94W26J5
G0UL4TBMW 7N42X9WIE
10DM2PYYH7 -4LC15L5U9
10DM2RCS3J -4LC157EKG
12AK86PZOB 38QS7N5QE
WOUKO16OG 4S6PSID1Y
WOUKODLK1 4S6PSFOKU
-YKXDEYSQD CBHJJ8XL4
70WS8OSA -AF2TZ6428
-YKXBIN405 CBHHJ5L9L
-YKXBFTSGN CBHHIV06L
G45HE982I 7MOZ3EX0I
G0UVGCMVM 7N55T1Y7Q
G0UVJ067Q 7N55SOSZS
G0R2J9768 7MPITE5S2
WMDMYMRIK 4QX1TM8S5
WMDMYVUM0 4QX1TK976
WNB7SQ7M5 4SIKEH118
NMYN1VQH5 28F6N606A
34 83 2
P2KDJRZ0S 7FUEBPO7
WLXT600EG 4R0C4UH98
12DA7TX9S9 37V5EOZJE
12DA7U1TU1 37V5EOA7P
P2KO6STOW 7GIS8Z8P
S2KQ6ICQY -6LPP25VL0
S2KQ3ZU9Q -6LPP2MBUR
X279B5AGC 4PA40D509
WJMFW7CZ3 4TB7GP162
WSPT3SN18 4AGRYZWV7
WT1D4QW1C 4AKC4NN6N
SQVDENBVX -6H8YZW4M1
SQVDHGBVH -6H8YZDE90
WIVZXIOV2 4ROB4FQI9
-14NPM29X6Q D3MW7BNIT
-14NPM2IOVW D3MW79YCB
EHBF9DVH1 5DZNRK5DW
-19E9JJYZPB DISNG7D4W
WV2M3TDKO 4IP5DP6WC
-1UQOP8FCN 9QRLW32M8
-W7HO45MOE -DLITNL3AE
-356R974PL 9XJ31FODX
RZKV114QW -6GUZOLCT4
L64WJNDTA -2KPESTGSS
193XLXWE6P -IH9AWZJI
L6GUCDFKK -2K0QEA52J
193NYBTG66 -KPUZURMG
193NYBRS5L -KPV062HS
WMAXK66VU 4QXN4Y4BG
WMAXKNWNL 4QXN4U8RB
S2KM1HK86 -6LPKN00QJ
S2KM37Y9O -6LPKMOOHH
L98LNG90H -2IY2LYJKZ
SRI6R69W7 -6GR4O8HP8
SQZCOOD3R -6H5VXBWL8
1905EQYGIQ -W8XXN69N
27 12 2
GTIG92AET -8AVH4PP28
GH376YUU1 7JA2LR8M7
GH375W7UO 7JA2LWMYO
-EZL47KPHN A4FRRMNQA
L1N1ZV0SU -7NYDJ79IX
Q2MUSC6SQ 61WAKL507
FLNDLI764 7NMZ75M7K
FLNDKHUQK 7NMZ7AM72
UXGEY0MV4 55E5DHF38
AHVQW05LK 8AWL769JP
OBC792ZEP 6CKMXIVR8
12AAHSTYTS -40O8ALAI8
1142VTKV32 3MSAS29WE
O0P2GQCTQ 6EBO2LTVN
SSOIEE7ER 5KA9VAMUY
-ST24SYDUX BQS1JR0OT
MG80HPDTZ 6NE8ZYFES
12AALDO0UP -40NY22Q0R
14MPD4142L -35OKM0FJB
S5HAYVEK3 5OL2439KS
-R3LEISNSO BK0PX75L9
M1B5HBKNK 6PQJAREXM
-C3ZW0UWPT 9RHSKX67X
-C3ZW2PNV4 9RHSL5NV3
-IJY6600ED -9LHQ78CVR
-4K3S1B883 A2UPAGV5W
11VYPAMURK -456W6QBKV
11VYP9XI5I -456W6Y6SZ
GHLE8RBSB -8CLAUBKY2
-W1BVNB9CP C3EQM1XKF
OP8CCHHM0 6A9TU3NV4
OP8CD6KX5 6A9TTZHFN
S3860ABET 5OZV9VE4C
-KHJVGYO71 -9TETPKJNX
-CGM4VC59E -8VE9C7UCG
LMEG1J0MQ 39YYBRDNX
QXIHB8C88 5WI1YWQGC
PT0B2OEE7 63JWV4CUJ
FLNBTVINL 7NMWOTV4T
OSMSAW3NR 69PEUV8JI
MK4KRFQAB -7F8FALJMP
VVNBWO8GO 4YDVUFZHT
QXIG8LG83 5WHZC5UUK
-QZZYYLYHE BJMEOAQJG
J4JB9UAHG -42XDSKQS9
121Y5RRCUB 3AND0ZKN6
-PZCGFJ2SQ BFK196NF6
NKKDF1DI7 6GY7YDNGQ
121Y5YPGKW 3ANDI588V
EK022C16X 7SRNJFR2N
10W9J9XZCO 3L77AE6S2
10W9J9MKXD 3L77AH273
LQC7QJK8F 6RG1H4K9R
LQC7QZLUR 6RG1H22MD
13EFYWPEBJ -3N0BMV7UF
11KUZI6W9Q -48LKT8HTN
11KUZHNEXF -48LKTEDWT
1290H1DL08 38ZYB21V3
30 12 2
-JGG04YKJY -9P7C2EOEM
-H3ABEDL1Z -9FF3RTHEQ
-ENKP2L4XM -94ZH3IJMF
17NVEZEK81 -P5P18ZMW
-J24ZLTE6V -9NL9L01JH
-IKH91JV07 BFIKI4MKI
-IMZB3GHLR -9LU9GPBXD
-HMOK16IXI -9HO9CMN2A
-G5GHR9N30 -9BG55BZIE
-G5GHQT1WP -9BG55A10C
-WV2HB1YJG -DNKIT8KZ4
FM71PXEZV -4W1UY4RTS
NFELN9VGY 42VJGZUKD
G9936QA4P -42YSM288U
-HNS4WTXPW -9HRW1VM7B
M41FUXMUF 4IOQA3K2R
M41FV4QO3 4IOQA1B8Q
-IY85FS3SW BGQKFV61O
XP1A881XX 4K73YWSPL
-WJT4INUEA -DMOXCJSJA
EIACI6W0Z -54EAPJS7P
13QLBJT8Y1 -3IJ73OF2N
H6NGYY5AQ -4JLSIMUH3
-G5HLCPMIT -9BEZ08M3Q
GIIPZ3GB5 -4P16Y21PQ
-K8S0U0SRG -9SEUOUEOP
-BTT9OODV7 9Q730LB04
-KJEA93BNF -9TM9WO2SU
-19HXCP2LWM DI9VLOWC6
F5VV976W8 -4ZIB038JK
-IOX3IUVYZ BFSAB3F8Z
-JSWZ4JPH3 -9QMWMR3WG
-JSWZ7VINU -9QMWN4NPW
-G86P30CXA -C5DIUWYSQ
-HNRB4MN7D -9HSUCK8EQ
RWMPAYKCP -IAZI8TZX
LJXKB4X3R 4OWX646I6
-KJEK8BUZI -9TLX5FU5J
-KJEKDHMSN -9TLX60Q2W
3Y4HSZYT4 8FYA31WCH
-EDLS1N1K6 -93S6YBJVR
NX41PSO9P 3WHOUOPLR
-GAIW29F6O -9C1NOXQT9
20 83 2
CEYZSRX1K 841758WZC
MY9QMSUN3 -1RKH55PQZ
-HC7A2KBL0 AEP9CQS70
-HC7D2KTQY AEP9PNY60
-ECG7M5BV1 B25U59ZIE
-W2WLXY7PJ -DL9Y8VUKR
160JZBIDDN 2883CQU7Q
-EC2CZRKTZ B1RNJM1LJ
-EC2F6NXIC B1RNR27X6
167IR2LPFJ -2YBKHQC7U
K9SB7UJIV 3RC9OCVGC
K9S9TYOGH 3RCA5SIMT
-FEGYU8Z1H -988WGF3W3
CE4AY4UL0 833PFXL5N
BB6A11QP0 6YBDML1G2
-14KSZGZVS2 D2AX03AY4
167IQUKV3Q -2YBKL9CPH
160I20IPGK 281U6SAM8
160JY80BY7 2880GNS3M
LXO82J70J 6S6JY5AGB
ALCIZG8SM 693GV673P
-14MR0WIQLE D93TICR3T
160A6ZST82 27CUN77EK
-14MSAOKFAR D9896OJUE
-W2WYPK8UL -DL959HXDF
D94Z2M3CV 5O2WPU6P1
16FGJFMUT4 -28G7LIXUH
LXO87HG5R 6S6K5WOUJ
BK42EUFAK 77DX76DE7
CE4BTRZAO 833PXY1A5
LXNCHK99F 6S4WFC0N4
-T1A32BI6W BRN8NCPRH
-EBDO4FSR0 B12B2KMYM
15S39H04H8 1HEJ9XRXQ
15RZH54WHH 1H2P4SBTE
LXFWYZHEO 6RQTH9BUN
-EC1BFOB50 B1QKR4APU
-EC1D8TDML B1QKX9OGS
LXO9MQ4NM 6S6JY43IR
15S387ZXZM 1HEJYV5D8
-T1A4UE606 BRN8VZ29Q
-W2YPBO4O3 -DL46V56HU
178E0PYBLS F0360UHG
-I4GR2AVM1 BERIB8O8M
H629TED2I 7H4YXEH8J
160JZBKYMB 2883V8CL3
1482MJCDU7 -3C2W9SZOS
1482KESQUU -3C2X4GJBA
ALDOEO3M1 694HR8LCF
AYRB0ETCY -9645KEJS0
AYRETLU0C -96452RW36
167N0Q56E3 -2XXOTLA4M
K9RUKHSUE 3RBJEWRDZ
160IP0VWG1 283V7QTDF
160INUK4CK 283VPPZMN
C2CHB91V2 7QFD3KNWF
-D6V0POP4A 9X9CI9CTO
-ECEPULZYR B24CT8C39
BK3LVG5DB 77DGFHQJR
-D6W7GIHP8 9XAGXCPC1
-TBYY24WWQ CDS2FQTSO
167DKWX83D -2YSDXSDF1
KA9BDJYTX 3S6347EIL
-EB45VIZ16 B0SIPGJSR
-EB479B7FX B0SIU6ELJ
OI5D09DBJ 1JO9K1J28
-D5SFC0TW3 9W98IUGVU
-ECEK9SD4R B2479C65C
1432QX2QJC -3R7P3AYT1
-HD0JL9P5A AFPN9QM8Z
26 12 2
9TMNW6QRW 8FW601GA2
PDWT6W9AF 5P87YFAK1
-153R69BS29 CZYK1X0RJ
-153R66PO22 CZYK1N533
105B3MMCTM 3RVZ5GJNP
BMXZH7JD3 87N6RBWCI
13EC9SER9H 35DBYPPLX
-PE4Y182HI BD6TQBODB
JY9ECU2E5 717CAOUC2
-U0FJUOBRC -DEK33C122
-TO4E8YMZB BU67TS8KV
-TO4E3SEMT BU67T7Y4K
13O2H6M0AU -3JHIGL8F5
K195ZXF31 6INQVWTWW
118GO5QI6I 3I3WKONPL
ZDYFNLJMS 3YG4KKS3P
ZDYK27HLX 3YGEZCUXR
VTYDWOQ60 4YQLIOUB9
-OPQKE0XSP BAGCDY1CU
12A7XWULMB 399ZVMNM4
LB4M8DF9G 3EKD2N6M9
-TUETEWASS BUUVJR51N
-TUETJ9617 BUUVK87TK
-7BFVUTL1I -87MVHJ7LQ
-7BFVSOK9S -87MVH8Y6F
NJALM81S6 6H5JX2M2E
NJALN4A84 6H5JWXEAU
O6U55THIS 3STBNXDEM
-V5F8IXIFM BYIFMP20B
-SAXNSJSXC BOSMCXN3O
-OKG78500W B9UV6D566
-WJH0C8C1N C3TAR80B5
-13U5XSAOH7 CYJ85C3C7
-EBCX0YAL6 A2CMGCM6Q
-TUETIE3MN BUUVJMEMZ
-TUETF8RRB BUUVJA2HO
KLUUEDMRZ 6FQHIHOCL
YRBVSG288 43PATLRLF
LF5F376HB 6UPFM1HOS
HZK6CRD9K 7BK5LHH3I
114B6V56OJ 3J6EPHXTP
-CQ62EPTEM -8WKQTOMS1
-CQ627R89G -8WKQSTQDM
PLO8MLC88 66F4MFZB8
-OPQKDZGVK BAGCB9PLX
-HQEALNP88 AHCDW6U7S
-DMSRSBS8X 9YE6E0AGG
114B0RYQ1Q 3J5YLTOLI
MYM8MKMC8 6KH90N0HL
PKGOS45I4 63QCUZ2PW
RWFMMPO88 5Q8JU5N80
-4ZTL6G7CZ -B11ON1FK1
-4ZTLC4EAK -B11ONN3JP
4BR8Z5XR0 -9ZM59G27U
BNN18PF2X -90KCID88J
M8VCP8Y2Z -7H26K6BYA
-JSD2153WZ -9QK1KTCET
CP8EDDTVX 82P81GZH8
NR4WM2RYK 27AMP3IT6
ILC2523NU 6PSSV0PIS
23 42 2
-C2ZFP7QRH -BRC3JWWQV
13B6XXR58U -40VRX0XU6
13B6XT1ARF -40VRYHS6H
SK15X5GLM -6IIXNJE72
-N2R38VEAG BSM9P63L7
SK20EIDAD -6IIIO979Y
125TKKPS1P 3B0350OP2
SKA8CZ9VF -6IEHL2MNS
125EG3T2I6 39TV1RJ8O
SK1FKRGV5 -6IISX7BWS
RAULOLBJT 5WD5HT8NX
YFCHGKLFM -5BBKPHNQK
-J7JQUP4WP -9O70Z361L
28 12 2
12IQI3TD40 -3XXE3YLD2
-E4NKPPBO7 A0MBV81SX
-JUITQ62X8 -9QSUPEJFK
-JUITOI0SD -9QSUP7QKW
BHLW7FZGG -91D26LJJZ
7M0DM3GD0 8OQWT658T
MW5ZD27BB 49HYG74GK
THJ87IKXQ 5FL1QAS64
THJ84FO36 5FL1QW0D4
NH01WBNI5 3USQ0XECZ
E8C0FTHDK -56F4H8USS
-E4NDFLGWZ A0M4JAZFP
D7ZTN7QYS -5DNUMBYR7
OYY6AK360 1AT3SQMT
-IWKMCXAEM -9MYECAT8K
11NTQDKJSQ -47OY47MGU
LGZQP0S7U 6SW6U0CHL
LGZQOV2V8 6SW6U186E
-WH5V3RMF0 C54D0O76I
-14I736YQAJ D3LRJCTQZ
-WH5V5KRXB C54D0RTVO
-OQS4E8MAR BAKKALKH1
BQM9ETH1R 6V79N4SGG
-KKB22R7Q6 -9TPXY1PQ4
GX97GQ1RW -4LQPQYCCP
CZD9BK27Y -5FCB136MS
-DE86WZC4Y 9XBM83XZP
-DE86YAF2L 9XBM89U3S
1346D4TMAZ -3QNLFQD5O
J5IP0QMTY 75GM3ALJZ
KIVI6EO9B 4SUAVTK78
-HW26541KZ AH28KF2SI
-GE9QP0LZE -C5SLS7275
-I6TVIGTU2 -9JZ8P0U4E
174MQ07CPP 195GPMVH5
XQRX0L8JS -5GPJMAJ9X
LB7XRYLM6 6TS4I9CK2
FW932FDIR -4TW5J67GZ
-WH5TUMAIF C549N4D3W
1458R04V9F -3CVQXH4EO
AX8IBY3OU -941J2ADUM
AX8IG8PJE -941J1Q4X3
-E4NDIEGQN A0M4LJZMO
OVE67GBQ3 -6T1GJ0YJ
O0BGPQ2KK 3VA4ENOPX
-IOGWGN4LX -9M0EX2EED
-IOGBTGW71 -9M13HO8IW
-18HD8NJZ5U DD661OTVG
O0BNEL0V2 3VAIKAFBR
-WH5V3HQS0 C54CZYWKM
YXKNAZZ5U 429N44600
B59RVCB4E -92ZKY6JWS
N8RX7B85N 6IUORX53J
35 83 2
WPWICL439 4UT2XPGZE
WPWI9K5TL 4UT2YCJNN
S1768J1FK -6GJUAEK4O
S1766IRGN -6GJUAS88I
WWIB7IIGG 49MNQHTF1
WWIB6YKDI 49MNQM89B
WPWI9FRGM 4UT2Y0LSQ
-35GIN7729 9XK3VPUQA
WQ5YNNOBF 4UDTED85P
WQ524OBVC 4UF7U2VCT
WQAZBPJN0 4U68WDZTW
WQAZ7S0ZM 4U68X81D7
WM3IIMP43 4SS2FISOM
X1N2IAY5I 4S7RB7INV
EB8G7JFWV 5G7D0IR6W
WPN2HJZGI 4S0K7HM96
WPN2G6QBK 4S0K7S9ER
WPXX3BT0U 4UQPX6Y81
-YH8N601D6 CB3MWUOST
X1FB8OG78 4NL6NMJ0G
WWPOD7HHY 49RHQ3WED
FM4HWH12J 73GW8VBLD
FM4CBRLCZ 73GFDVX6U
WH5DZ5WN0 4D62SM9M3
-J55A1NIA8 -9NWZWG206
WH5E2BMXN 4D62L0N9Z
WMU888WSN 4QT8SINC2
EAVOB1VL2 5FGI695TY
EAVOE612D 5FGI5IZCR
-Z90FWWJ81 CFW576A16
WFVPXI4M0 4SBV4V76J
WH5J5YRTT 4D5PVBLFY
WH5J67NT3 4D5PV9O5A
FM4C5P9SS 73GEXQ8CA
EB8GEET0C 5G7DGJPV3
EB8GD20QF 5G7DGV3BR
WPWBR131S 4UTDZOLPT
FPPSTXZGC 7B84CY77X
WH8ALIMQO 4CYYG17FS
WH8AL34PN 4CYYG4KE5
P1NJ1Q7UC 3P0TM5OS
X3H878OYM 4OZZ5ACJO
ATPNBOE0B 7GYVDKAMR
EGGRSNUZY 5E5E6892Z
EGGRPI606 5E5E6YZG0
J90HNUWC -ADH7MF1IO
FM2I1UEVN 73AS2B4GE
WZMC2E2MN 4PMBT9CAU
X1N2KEZDN 4S7RDAXTQ
FM4CDI6D0 73GFD6D5V
-OCI655V9S -CWZRCYA8M
-1C1RMLNSL -AL31S5T93
F6MU5ZE9E 6CNKM9L2E
FM4CEF4M9 73GFDKHOK
WPN42Y6I5 4S0HWH1UR
WPN43QEEK 4S0HWAYBW
ATJKWS781 7GN21MGCA
WTK9MPKJR 4AGIEPLAX
WH80ZIQBK 4CZLOBKG9
-Z2GRT4IWS CDBEAT1IX
X1RYJRY8A 4SA9I2D0K
X1RYL3CJQ 4SA9HS6Q2
WKC4WO2NY 4CGU71C66
1WOI8NJ80 -6VK1XK14T
X3RM48Q6R 4OXQJAKE6
X2Q8QVEV1 4P5Y1QBYS
WQAZ97QJB 4U68WXQUG
WPYP16BLE 4UPFG2F9N
FXJU5TOQ6 7A7HJR1FL
WH80V9UQ2 4CZLYGMJE
X1AHL894G 4S1J51MGY
WQ5YO67CV 4UDTEP7GE
WM3JMOADQ 4SRYZGS88
-1UVIOBHSC 9SLD551U9
24 42 2
X8Z7RZ5MA 4LXRRTD4D
-LW6XZZY6G BQZ75L6HI
-LOKI3CXKR BP3GYYV8C
-LPPWZ64IS BQDIES568
-LPCGNUVO1 BPYOYO3GB
-LVF6VJQMO BOT8XYO19
-LOKJ60ZCV BP3GW19IR
-LPB94GXO9 BPXERU46J
-LPPRBBDB1 BQDCEA09Q
-LW71POIGZ BQZIBOJYH
HI5BVVBLM 7D0PZRNOF
-LPOZWVBV4 BQCI9KYDG
-LPOZ1K0R9 BQCHH2NQV
10HKUZT2E6 3ZCSVPM5U
-1514CMW0C8 CZNFSLIRI
-LVFISZ67F BOU46YKF0
-15J9SAYZHJ D1LRSAEYK
-TSRE05TKZ BUOELUI2D
-TSRDS7B1N BUOEKZAYD
FVN0US5YY 52HWMHODX
4GN0O8RVR 7CXVOTIB5
22 83 2
KLOWLCJM8 3O4AG8W71
ZFOAR54MK 48PPVNEAK
21 12 2
13ZG0CYJ0P 29XRZ10SD
133QXC9O8J -42JWT3I60
190DDRFF5F -2UYGONZ
190DDNEP1W -2UNGEP7
II5BIJ0XM 4CQSS9MDM
133IN44AUV -438AFMUG3
NVT19WXHQ 6H3ZPSOFS
N4XA6ZYKY -7FRPMWU5L
X2V0Q0B3X -5F3MQLGWE
-5Z293QYFP -B3JBHQC4J
F8F0ZL82D -8ITMJC6G6
-UBPAYDT13 BWQHKLULT
KDMJ580NQ -2UNF6HXMM
WZLT8H6SV -5MJYPAFF6
1389PCRXDT -3P81MLPWG
1389OZVEAT -3P81R64ZZ
13ZFR88LQ8 29X0OJ7RW
133NLOYL3V -42TP0R5WB
KS8P60PPX -7T6BS3I5M
174LWVJMRI -2IY3CLPZ7
IK5XNOYZP -3FSMM2YPO
-IRV518VP5 -CDLMIDHWZ
-19ABZXLP3Y DH0ASFP3M
KUBGBHKJJ -7P3RG3A4L
KUBJ50WN9 -7P3KLCP4H
4VH67OD85 91C2120ER
186R46E6K3 11BN529YU
-5VWB7JGGO -B4K7N3H94
-1394408Q42 CSYYOL955
7EU5ARCP1 8QIU4UOOO
MCM71XRIF 66D1IB5VG
11U1IF0A9P 30DPW67QY
17JN0086EL -14SC57JZU
563U51TLI -9VVFBVXSI
190DDSLZSL -2V1MQI2
11REHV59VQ -46VAB1TD3
HZZDX0LZ8 -4CSJVAECG
HZZEWDI3H -4CSJMX2AY
10NPPPI5S8 3CEJ0MFM1
-UAZMDSZKQ BV8FGTZE2
-RVPJUPT6X -D7RESKIUI
M1UGJGZD4 -27RQ2J44J
133QU4I20E -42K60F2GG
-UAZXO2PYB BV94NAPRI
WZOZG1PUD -5MCQ8QVZS
R2M9U2MO7 5XBANII14
R2M9LYO0Z 5XBAOXQGB
WZOZ3BRJT -5MCQBHJXE
CLWBMBODV -8VT2V0KAK
AGV7Y0Z9T -5W9A6LOO4
-CL9E4T7C8 AW4HMWTSU
O325C3LCT 1YW08XP32
CJ2G7TJTV -8Z3NC05SQ
KDML9IQ2P -2UNEK71IM
4Y0ED2O7V 7AREAIXZ5
152246O51O 1TUT9UUS6
10V7G7UVYK 3VYYTXGA0
-IR2O4H8PN -CEHQYITDY
-EME55CNW2 -BZW1WZWGS
186RIHDYLY 11D0HWK3V
32 42 2
-2WJ4SLO3Y 9WV0VQWXO
SRFU9E7I9 -6BQFK86RZ
SRTSYBYL7 -6BGJIY6Q9
-W7DRR97BV -DLH44B2A0
-19BYRLXZ5A DJ8JGLAHK
-O6G4T0COW -CWG140CJQ
126RFSLK2C 3AWNPUMFL
RZFJLZPFN -F6PRUCRQ
190L0VZE9X -V7SM6P0L
18V3R1LEFT -15Q8FPAAO
SRTSIBETC -6BGJLY1MM
WP29JKUEU 4S504PCRB
WRQBTZ2RI 4AORT870T
-2Y2WKXIV0 9X33HT9CV
S72HAJOHB -6FG69RYG7
SRG8EY8ZW -6BQ5MLZV0
WRQZMCZ9T 4AOW50GJN
32 12 2
S79KUONUG -6FLQ46YKW
S2YGLRJZY -AU6GUCJN
12AYG7QJFY 38Q17AWLV
-194AULAVUS DJ506J2N3
-WJQYAKYRD -DMK95TZKI
-L8RX4XUNA AW6H37C0X
17FQ8YGV5C -1BBZJXHKB
S3N8KA2AM -6L56HTZSF
-VNE90ZCRY -DJYZO76R2
1941AMAOYM -JZP3JL48
-19BY883E4E DJ6JYOXP7
190W1KT9DX -UXOP8PES
-WJWQAX6QV -DMP6Y2E80
-WJWQADEBF -DMP6Y0RD8
-1X26BQ1PA 8E1V7YVWL
-1909J4XQ2O DIWYBC38Q
-194JGY3MQV DJ5B0HSN2
-V2UCUDSCK -DI84A6CQH
-4O4MIB6FD 8SF15FWGY
-G59YR8UZE -C53PTT2M2
-G59ALLTA8 -C54EFOPQ2
X0JI2KH74 4PN48IZYX
-LAAD3PSU8 AWDTJ5KOB
S3ZX7YO3U -6LGNW4HQ7
-EO2KDXIVB -C01UX40DW
-EO2KE1K4Y -C01UX4EDG
-WOFC60TP0 -DMZ61KHD8
20 12 2
14873P3H0E -3BP9KIGZX
167BX7KVET -2YXUMUNRD
-CKBYSELPS -BT1PHT1Y4
-18J8LQDBO7 DDEZR6Q9Y
-18KKARB7J6 DI87T3M4E
-I2TCTZ4XD BCM1SSZNQ
D94EE0VXS 5O2GL68QC
D94J72U70 5O2FILNOH
-D5RZIPAE7 9W8T63ENA
-PGDOOFZLP C246JM6P3
JDW9ZDW5Y 75IINLZJY
LXFUBZONV 6RQPQI2UP
CFCGNMT1H 84FYGP74X
-18KKJ06INC DI91UBE67
-I3WRYR784 BE1H1ILA3
-TBZJ38HBQ CDTCIPH4H
-W2YAX46K1 -DL5EF2AXR
G6Z30GJL6 6435U62P8
-18KKI1BVSR DI8Y1D96A
-P27DDTOBL BBUP75BCL
-P27BR8V6P BBUP0KWAS
JD6H8U1VJ 74C02XK1A
GSR6P4D7A 6Y7NZLOC4
GSR3FJUA4 6Y7OEF4NX
-W2Z1PCQ1D -DL38X2P0G
M8QQ8LD57 -37WIGQJ9J
-18J8LA7ZJV DDF0GBNG6
Q9ZS77VG2 5JU3PLYX5
G6Z52QFOS 6434VSD2N
AKQZ4TVE1 68IZRY6IW
-D5S05TVNL 9W8T92HQX
E0XWXG4BU 6M5KCC4L4
-D5T1E2520 9W9RXBS1U
-I4HV6KCZN BESZ1DMVE
JE4OOYGVD 75WGQ8NBC
CFCGWPWEK 84FXGLJFI
-18JANNZR9Z DDMIMIEG7
1432O3M2FE -3R7YXLE25
-CLE4QF2M2 -BS762CW0V
-18J80KB4EW DDCXA5XB7
-T0M3WP1YK BQ9VEIX4L
26 42 2
-DNUR8RY3O 9ZF4J2YNN
-COB57FEVR 9U2SO4PQM
W9HH1HIFR 4Y738BPHG
-PXKOEC0ZZ BFCXGXHR9
7X9O8XTLY 6RMZYEC1V
YRBVPAIXB 43PAO45X9
33 12 2
-19HB2MZ96W DJ8Y0FBW6
-19HB2N1B69 DJ8Y0F7NC
1942QMRX5S -CPEG3ELY
-18W534P8WC DF0M61OBM
AXU5S34W0 7IX96A017
-19GB9BF65E DHWALED21
-J4DZN0VDL -9NUIWLM7P
-19GXT3E9VS DJ9OKWNTE
-19GXT3FT6H DJ9OKWLAM
16Y2IP1NGE -1UIYTRGC6
A88EZHHSX -5XT69KLEX
A88EXJYIL -5XT69X172
-Q2R2INCN 87LLC2ZD3
-19FGM2F90C DHQD6W9R5
-19FGM2GKSC DHQD6WIOY
-J7KMAMBPJ BHIKSVG58
25 12 2
-TW7J8QWX3 BV1X55PWG
-TW7JCT8FO BV1X5LN7I
1227N80MHZ -438SVOXPD
1227N79WX8 -438SVXCOB
IKLPBAN8O -81LQKMBG6
E9JSLI6I9 5GLF6F888
VQ3OYQYC4 526XG27NF
EIWBXHA03 5EENNJ31M
E95NI7S9Q 5FXN0Q7UV
DIG2DABX8 -4QI5Y0K47
E949KLXZK 5FVANT46A
-ULDARLG5H BXSCO1PDY
LAG4TFLLK -7QDV7MBOH
-XZQDJAU27 CB06WRM0B
XF1MNU7SV -5J6Z2EQJV
-10NTL3NKIO CYQ8D89GE
UQCHT61OJ 4Q8ORIAOO
18EMOQOTNW TL1FEQQ4
-J765UCQEN BIB7HKTDZ
-Q1FGATAPQ BFSDW44H0
92WJW0AAD -9CFEW0N4C
-KAEB0V9Z9 AS7R7FH5S
-MPKLDQT0J BTIWIBJHO
W4T15HK0G 4Z61I3E3X
E05YLRWE 9JRVKJ0UD
EIWDWVF5R 5EEPLEQV3
Q5A6OIP6S 638WV392M
-FT3Y0YKPB B6501VRT8
8ZEDUKAEG -9FGAR7IWC
TTNEC8P67 4WOI2876F
4V8GZGMNT -9V7BF3D0G
RDAEH30YV -6Q1Z13TW9
-5BXQKJMMF A62OHDZ7J
E9499LAKG 5FVA4RIJE
-S1CTWE7QF BMG9AEB9J
-72YD2J5YK 93NYGYSVQ
A3EB55DAU 8ETLS31ZR
-J6KACXL64 BHH1IJMH7
GE0QDFTD2 7KVKSR3LD
EI7S7QWYM 5DQJVIHPR
K57RGNBBG -3TG941T38
K57RN1ZYG -3TG92CHMP
W4T1JLNDG 4Z61F67W1
-DJ55IUCOB -904OP31CW
-MPL9SKUQ5 BTK39CXPW
102WCRVZC9 3SHHDQZZ6
PXPWXROT3 5LX129SND
FZ1R7DJSD 71W7N782K
-KEOWTJ5G6 -9T39NE37S
-KEOWYPZNG -9T39NZ2ML
HQD4EFF00 7EJXHCAR0
P3EENK0NQ GMVHFFHE
-QVUNTE9K3 -D4JX6DS7V
MVQRV2GOO -7DC267MDC
GMRIP5MY4 5SZXXQZ49
190AEHI8UU 2UJEGTAP
MQGD1G2HI 6NNGI4BFN
11B5OTV5BE -4LGV5LUWW
-10K19EI8K2 CIXN9K79W
TZLBTJ6X2 5E8MH4LFK
EI7TOHODC 5DQLB2M3Q
M4WMYESKZ 67O2V5RJ0
UJY2TY8Z4 583EF83HR
-13P0L9BQ62 CXVO66CHC
4PWDS98YH -9XY4SVKB7
4PWDEJBNW -9XY4UHXBM
21 42 2
-19AAS03ZNG DGVTWEE2F
-AQERE7G8N -8NJT86O64
11Y3OI2VTY 3BLJYVG7P
-5VWQ4HH8P -B4K3DI879
MKH2A5HKC 6LK0AR6TJ
190XR52SSZ 1VX03O48
11RIBAJ7JN -46KI62DJ4
11RIC3VAEW -46KHX22O4
11YRD43AHC 3DF7KCXVB
-UBPAW8HNG BWQJBF01Y
11YR8F0C7F 3DETXR53U
1389R6ZAWQ -3P7V584NW
7CJN3WPHL 8OYZDHZX1
55EB420WL -9W9CM7NQA
O327VUXCX 1YW73R2LE
37 83 2
EBFLZOZBK 5FBXA2GDY
EBFLWTTYY 5FBXAQJT6
-Z31KPK2ER CDGGVA1GE
-Z31KO8TWH CDGGV53Z2
16IXW6HYTR 119OY4I2Z
16IXW7ECUH 119OXIBE2
PFNXGEFKR 67X2T7598
-39S0J00R -AHZ1PGPUQ
-39RVH84R -AHZ1OWF8B
16IXWFI2V0 119PK2ZD1
-YTPXCCKGL CCHG4983J
-KGIXI9VFW -9TA9J5G5W
-F0W0U7T3 -AJA7MK5NY
158SYNRT30 -3D1M2FPWG
15927RO2M9 -3C5Y53QG6
PFNRV1M83 67WPIWF29
1592FHM5P4 -2VKL6BTPB
1592FIULIR -2VKL5QJ2Q
16KD29DTOE ZSYH1LLG
PFNU822H1 67WV4QFE2
16KCQT2HT8 ZROI2FUE
PFJN2B0R6 67MVHSMQX
-YQ9G0MNS1 CDV83JP0C
PFN905RGO 67VGPD7KB
FPBII7KDZ 7B9YZG524
34 42 2
18ZJ1UBTZ6 -Y1CSQ41Z
-16CO5XCKC 9PY7SX07M
-2VM5V2G0C 9WSCKK8NZ
WLXT6CNYI 4R0C4RPLW
1905ERENU8 -W8XVQDBN
EA257X1K2 5FNE79J0O
18Q21W4W6A -1C8TD4IGM
X279AHFL6 4PA40IDF1
SZ59BA9T0 -6A14RAWA3
SZ59AOZVG -6A14RF1OZ
P26P5MTPM 6KHVM222
P27IM141O 5RWEQQAA
EIZCPZ89L 5DK3MY9U6
NLRV0VF5I 2AQLR07NS
OPND909WK -I3HX4BDK
193MI1OWVW -JSOSLKXD
WPED91ZQS 4S2CNKTOA
RZKV2L3SD -6GUZOAS9B
-16UASZF1F -AKPFEKE7P
S2KY93ZKR -6LPXSI3B0
S2KY54T0R -6LPXT846X
19 12 2
RK7UZ69YI 5BS71PTCW
RR5S8H1TG 5T4KQ39W4
-W0FQYSO8Y CJ6YZ7I50
-VRRYD9AGB C0VV49Q4N
RK614KQTK 5BNMKPFT5
119N4DW6BY 36EKC2VB4
VA505CWK0 55F2MJXMA
VA53XT3H3 55F1V79IJ
YFBI6T4BE 4HB6X91MJ
MZ4QIVWWC 62XKSIQTO
YAJ4S4XCW 47IA4RDHY
YAJAQIS00 47I8SPFXW
LYXUT9SDU -7INMCJSIG
RRA5GV0RV 5TFNHI847
-VRRFQHBT4 C0UJOVJE3
CVDBFLW9M 6VPY6QNZV
N84WUGPYV 6KW31PNOS
12DN4EV0PM -4AX7SV558
11DIIC9ASO 3GTWHPU2J
33 42 2
WOEHZGJVI 4K3KYDNR1
WWCWSR6W5 49TYWR8R2
-1KL58MJZJ 9RHJD2MJV
-1YKN1JG9C 8E9W32LSH
WHHVZ60GB 4D3D7DS8F
SOEOOXRAA -6C4686EK7
-1UMZN35D9 9STBF4HBO
1943E1FRLE -DTXIWACP
1943E1FVML -DTXJ15QY
-LZIDS18OL BR7OBZRAW
-LZIS1IBL6 BR8I3LIQR
-LM28U5OLR BPO9WBES5
FQF21PNMU 72RLNY40G
FQF1YH018 72RLOC4O2
-LZJKEHH9Y BRA521XWZ
-L284O5FTW AUG9DBYK8
-1S62IDIVF 8CIWHTSDD
EGK7R03ES 5EYHZNI3J
-2S73O7X8J 9WGL9XBH3
18TAX02FPR -182G0OVPM
-19FVVQS1GF DHXV4J3LA
-23OJU9ITE 9TUE81BCA
FLO9308TQ 73IUAKI0O
30 83 2
140L76BTGS -3SLZLTI4P
14GHOEH494 -38BKHN7C1
-HMOMJLVP9 -9HO6FYRRV
-YX2UFMXGO CTXCU144V
-W5L0G49IS -DLCQ9E8FQ
14O936JS05 -351CXQ7VZ
-AHFPWPFM4 9JYFITRAW
14GHZIHMFL -38AMGKXEO
-BHN51I0K8 9OMKWZ44P
6JBCZMY7 -AEXOVUD1B
-Z746W4SBF CUP9Y5NOS
-WPMBRKR5I -DN6IGI7E0
14O93BXPV1 -351CJDL1N
DP11P4KYD 6P1TZGT7R
-Z760H1QRM CUNNEJAUB
22 42 2
64FB2WZAS 73CVN3DS3
-WY8R48RIQ CLTIM2794
-39Z0U1KU1 8KF6NOKJP
-OT9GBYLV0 C04TNWEIO
-39WGXE4NX 8KER345K4
-TVV59QRKM CD56TLFU7
-39WRCRVE7 8KESV405W
BWNUNDEWC 86UKH4V84
14I259VORJ 2T1ODNGX6
-TM0Y3T69W BSK5PNC9Q
UL051FI8M -5YFB7FL25
32 83 2
SQ615YUQC -6H084PKDF
-W7BETDDOO -DLNP2RMJX
-W44O3QQTI -DL6UJ9KUL
WS559JTA4 4ARQVM484
-MXNDTU1BL -CSEBGVY8J
-199VA7IGZA DHH0BWTD3
15D1EW187Z -2TNAXUDU6
WRPUC6744 4AOOQ0L4Y
WLR77MBS5 4C622T2AP
-WQKQELAHE -DN5YGPJJ7
15BIZWECGT -2UETCNK4Q
WPG8NAJ40 4JVOPIYXS
-VYMHAC981 -DKXCSFJMK
WLR86H1E4 4C61JQKET
-O67ZTO3IC -CVQ6Y697D
12ATMRVENB 38CI21ZUI
-MXO4DHJBZ -CSDVNLLQZ
-WNH02OEX3 -DN05B0QPH
E3ACVK8AC 6LQDV7LD2
E3AD1ZXX9 6LQDTQ7Z6
WA9VXVE5L -5S0LWGOUP
193O2WBYF2 -JFH22L6L
193O2WDIH6 -JFH1P5A8
18YOP20PHL -ZONFHH0O
WRR06BKD5 4AOW95X8J
-JOZSBX1HU -9Q6CQZH4B
WAZ443Z8W -5RW1FC8FK
15CXWU2RSE -2U3NP1XXT
WS4E3QVFM 4ARL3IOTM
WUJRA41P4 4IT4IL5JP
17JE7769Z6 -13OHZDE6C
31 83 2
-W6MVX8XG4 -DLG37PD5X
-Z0W8S2F5V CD8E8AHR4
-YPO8IWTIE CBZURGC8P
1VT1TIH4M -6VP0JHOEB
-19FN35JP3S DJ6TBA9UL
-WTM5JDRPE -DNGY5OXGA
-YPORHDXQ6 CC07953VT
-YPOQPH69K CC0768641
-WTM5K7IOL -DNGY5V1V4
-Z0Z0A11ZH CD5SFZFG6
-WQQ8ZU7U4 -DN6G7X7MW
-YPNHUWQ6B CBZCFDDCS
WDEVVLP71 -5RCUHZLNR
-YPSBOZSTQ CC2MI6OON
-J2NO9EGMV -9NNJRFLS0
-Z0W9LLJR8 CD8EBCV0Q
-19E5AQYPF9 DHLT49Y5H
-2919GWIMT 9T8H69LAN
29 42 2
-E1N4J4KKT A08D04R6I
-FCG0O8HVS -9803GN7ZK
-W4IO45LIZ -DL9BZ5PCY
LYUJZ9A02 4KBGUWS37
SFAD2S5QZ OAVGLVKP
-JVIGI3QVX -9QXFTOQU7
-JVIGEP60W -9QXFTAW80
WRS9ASS6D -5OB0TXWUK
-2YB0ESHWC 9WSU66Q2Y
GD57JDST6 786FQX3GV
GD57HSRYP 786FR4LHI
-G3O67E9KT -9B78L9X08
-W4H1UA9ZU -DLDTEJXYU
103PXXCOO6 3S9X205YU
-B6XTUIE7J 9N9W6OIAK
127DG2IX87 3AFMD7Z4W
HUKLKPA2V 7111DQZIS
-UWTITOLJE BZ121S43D
10A3RF3ZMJ 3QQ305CD5
I72IK31O6 6ZB3RIJ70
29 12 2
LX3GOO389 4KU1CZIXA
GHD7TX8IP -4PACZ8HPX
GHD7TK1RI -4PACZBEO8
AQJKJ3M0X -5UICA3C4O
-JX7Y42N3W -9R4FFRRPB
-JX7Y66MCC -9R4FG0CMW
FWW0K5U5R -4TRFR0O6J
-R6ACOYRSE BKBI6P120
-FQ75TNP9T -C3P5D3O3X
HPXIY8Q0S -4F5XZNN8V
LYUJZ20R2 4KBGUZ1RN
-SZVGHP3NQ BRIY948HH
MW084YG7E -30K67P0TR
I9FGWQVGO -4AJULTE3I
-JBEA8J8IJ -9OMNLH4IX
-H26Q2QF6G -9FAHDZ3DK
EZ487J3OI -50X0CP4MI
EZ48725CZ -50X0CSNQL
GE5CVPM2Q -4PZO7E2EY
LNWBDWXS8 4NPEGOZQT
13ND76DX7Z -3JQXA5U1Q
-UMAIFSL3R BXVYDCGD5
-HPNTII2VR -9HZQR4QWK
-KB59EKSAP -9SOX7NWT3
-KB59D32EL -9SOX7HVD2
I9FPKGNC0 -4AJGFB9JJ
66ZQ4EZXR -9PLD9SVCR
GNUOXOXDQ -4NUAP4UR6
-JVIUYF5MK -9QWXRFN1Q
-JVIUWXZPI -9QWXR9MD8
-J2VC6XVES BH58WDU6C
-FCH5YRL7W -97YXKMK7W
KVSD3Y5ST 4W38NR95W
L0LLA61HX 4UNBRZ2OM
-3WA27YMAG -7QRJQRZ9T
-H9ED1NMK0 -9G4NZ438I
17IN2RNB76 -155EE3UZK
DMUOCC5CV -5AQF4B1DE
DMUODCK21 -5AQF43T5R
XM6MI78L7 4KU8QZ34A
XM6MJZJ63 4KU8QKMJ4
33 83 2
WOEHQ7TZF 4K3L40144
WOEHTY7IQ 4K3L37WRJ
EBWHV9RVJ 5G1Q74BW9
-19FM28OY2E DJ6UX8429
19206R7T1L -JWTYVWUI
EFQI0FSYI 5EBLW03R7
SOEO9SZ8G -6C46B3MAF
193XUJJ489 -ESOAVK2X
10BE4GSO1K -4LP0ZSEKG
EBWID8TKY 5G1RH9GKO
-BJKM6VTX6 9OWA8QLM8
WVJ9EUOQC 4IKMQ0ZLS
F69M797HR 6CQNN7FNP
-LMDELLXN1 BQ2PCHKEC
2CIEICVWW -6T1PKABWN
-19GNAZZA3A DJ4U01R6P
KLK3SN7S8 -3P248VFUV
EBMKURKTY 5FBOX0J6I
-2303NYZWT 8E6RYM5AZ
10B9K6WU1I -4LZLNWIVP
-L336FP0Q3 AVIT013WD
EGK5G7S2D 5EYG5K8Z4
AUGEKR891 7FNGAT8IA
F64WRARO5 6CN2JDH6W
-LZJJ8GWC2 BRA2PK1P8
FPH23HOYU 7B998VPH6
EBVY7VKJG 5G0DBBTFR
EBVY13QS3 5G0DCWQ2N
-19FLYKSV8A DJ6HDRJDJ
EFQG6TDZJ 5EBKH4BIB
EFQFTMD61 5EBKK7WI7
-19FVZYH2YW DHYAOGC3L
-L26VH3I6W AUEP5U5GO
10B9KQ5HNM -4LZLF138Y
F2P2YAYUM 6DKL97NYS
F2P2U6Y5X 6DKLA64SU
-2S619G0IA 9WGG5LGK6
1911BSE589 -UI5B6O07
1911BSWD06 -UI59VX6S
FLO9HMIGB 73IV4JPET
EFRYGNKTY 5ECP85UDL
35 12 2
-LEE9QGDLZ AVUO19VFL
-LEE9R0YVX AVUO1C8JJ
-L3BUHTR7I AUKU1H5ZO
-L39YPEL20 AUIKL4SHM
-L39YOJ1MJ AUIKL15RE
24 83 2
1898EPOYQQ Z6DDXEVR
I125LLD8P 4HOZPOEVZ
-EUO2E0HUL -C13OY0QCC
41 83 2
13KNG64X8R 2Q5WRP1WK
20 42 2
-14JIEOTZWG CXS65LAP8
-D5UDBZUZK 9WB2CYT2I
-D6W7BAROY 9XAGWMLU0
-D5S0BSBHO 9W8U5NSXG
-14MSA7YU24 D984UBEO4
-D6W5W49AI 9XAFJW5F3
B1HUTUBTC -93AQNG3R9
167BR3C8MX -2YYAKEXUI
6V8APPAO0 6XWBV3PB8
-FEH4KSKV0 -988T580A1
-D5SFIJUSL 9W97HG4VP
-TBZRUBD0R CDTUHRZ82
6W3OZTK74 6YGHGKRET
-D6W622RDY 9XAGR06A7
K9RWLPS8Y 3RBKR9Y4Q
K9RVVK6UU 3RBL0F34M
25 42 2
VQ3ORTFSQ 526XHH20V
15HFPBPMQ4 2FW3ZCGB9
M7TZJILVT 6QK8TL7UE
13RBLMNY5F -3I95NOOZ3
CMQGBKAXM 5TRIWU771
-191SE6AD70 DFRHNYK7M
XEX2X8XXE -5JHMTDGAD
27 83 2
J9ICB3HFO 74PP5KOGI
13IUN3C13E -3LF7QF7H3
28 42 2
18MS83WBIT -1G69T1R9B
N111FZ7FI 6A05UKF1T
ZYLYO38CN 3Y9S20EHF
IUGMQ8AWE 6W2N1RQO9
-BZDKMMKFN 9QWYN6BNB
-BZDKLXPL9 9QWYN35NU
AU7GHLMOK 7FZKSIK9O
-CX8IU0UHR 9V7BD4KPA
-CX8IW4WOM 9V7BDE5EI
P00OEOJBH 3QRQ0ULN
100T4UUPHY 3SZR49BQD
100T4XN41D 3SZR3KYU3
JOC6JZGRZ 6RVQIM5VQ
-IWL43E4DW -9MXTQQGM1
30 42 2
-J25FWEIAR -9NKPO0MO1
-Z74JN8AOE CUOYDAC8H
WVHFMC1LB -5NJMBYWRK
-Z7689ILPO CUNG13I7M
WPMFEOBGG 4Q7AX0LW5
-Z768VHTDL CUNG2OMI8
-Z74ILKMK5 CUOZG8QE4
-YX2QBIWRM CTX9Z6WP7
DP11VRB8U 6P1U83CXX
-PT7TQ7GMZ -D1375WB7M
-GE6DAXG94 -9CH2JXFBQ
DP11Q3Q7L 6P1TZ8PPC
-YWZKASGDA CTVA82MT1
37 42 2
16IY4OOKC3 11ABPKXI5
15EMLSXVYQ -2SV355YJV
16KCQSO5M6 ZROICJ05
36 12 2
-YY011JURH CRA8LPDAW
29 83 2
W9U3ZR6B5 -5S4N5DSAT
13QYGQFHU1 -3IEV1MK63
J9K1TCAH6 6TYZH48VP
-WR2HA2YQB -DN7LKAU1C
36 42 2
OYLTEAODL BS13BL2
WMQ0HLNVV 4VHLT2XDK
-Z3NVAASNI CDFW0251A
S869AKGTJ -30UDOLMV
EFAMX2ZYF 5EFA58RCM
-Z48KFN287 CRPIO7N26
X12KV96N5 4NO7H1ONZ
-Z2IYHQ5ES CF59N4X2A
WLZTQXI8X 4QZW6DESJ
WLZTR6O8P 4QZW6BELS
EAILFFEHD 5FM8EY95T
EAILF15X6 5FM8F1KPP
NLEOS9847 29ETP9X6L
SF2107L8U HHWKX3V5
OYMZ210T4 EF511BF
WN7BGL0FG 4QQDEU3NA
105PTA8DBL -4WDER1J61
105PT9UKZC -4WDER4ZJQ
35 42 2
AUIS5RD2M 7HKY0M4SW
WMU8AL9FB 4QT8S06CW
WFVPXQ8NA 4SBV4TFS3
-4MRWY741F A2YA8MYYQ
WWPNNUL6V 49RH8UYC0
X18QYPLMG 4S0OYAWAX
WFRH78L98 4U4WWOUDS
WFRH7342O 4U4WWQ0I4
7JMWAXAEX -9JEC65D2H
-14NT9HLKZ4 D31VMR2JY
18 42 2
7HQ8PEQWG -9M3BNXSOD
-G8A31HM8Y B6HQ51VJU
KOG8TAZVZ 6W524Z6J5
-GA5J88ZSI B8OQPSZ51
28 83 2
-171KH1ULOR D7EXBU32S
-171KGLPSY1 D7EXA2QZS
31 42 2
193XPL3XNM -E7TSQ5MI
FOW8TXNDG 7BBY7L8V0
FOW8Q7TMC 7BBY82KOW
-HCODS1745 -9GHKH2T1Y
1UGSTCD5D -6W0ZTETOZ
-OD6LCVA87 -CWD2UATD3
-3KHHSRRIR 8MQXV23D6
-WQP3PHW72 -DN9OTNTPO
-MRN708RK8 -CR2HS9GEH
-MRN23MQW6 -CR2LAK96I
-W51O3DKRC -DLGS3L7CB
-OD9JFSZP7 -CX1O8LUZ1
19 42 2
-W0FNCIEDY CJ6Y13DK6
YD19V2PBQ 4CM1BTYJN
YD0ZKF7GD 4CM3S8XYO
MZ4TWHWB4 62XONPFX9
-VRS3MK8IP C0W605YTI
-VSIAOMXJM C2F6MZR84
-VSI71PUI2 C2F68UKVG
YAJ39HC4M 47IAB6R03
YD112LVSS 4CM3GHKER
Y6EN2K517 3Z4YWB6U8
12DN2W1WQI -4AX88OZL6
12DMYSU86G -4AXKPTLSN
VA4XV66P8 55EWOHVQN
34 12 2
WRVAX7EBK 4U20CH8V6
X013F72I1 4SK662WXV
-37RT5R1TR 9Y40O7DHB
WRH9TSK48 4UHD8JVUY
-3P9KQTMHP 9ZYHJ80SU
23 83 2
-18C7JWTWWN DCIWP2DD6
18 12 2
-GA5F0M6ZR B8OLEX5DX
ARROKVH8K 89NDPUTN6
-6PQHS4D1O A95BKAHCL
KOG7KU9NE 6W51DU7FU
-6U4QU1D4N AB3YS1KIE
-6U47V8JGJ AB3WUO809
ARRSYHN2X 89NCD3PNF
ARRN8IJA0 89ND3C9WE
-6RW8HFAA9 AA40F0HJN
16 42 2
-LSYIL80SP BQP5SXREQ
26 83 2
14XWZG3OHN 2NA91O9AZ
38 83 2
1557X5PYZ8 -3EEC620MO
21 83 2
GA32QALLO -42ODSARC4
32 420 2
SOSCKAFL9 -6C1NOW4QO
SOSBU0O7N -6C1NTYULG
OXTSTELPA -5S2G8LHG
WSOI9D3B3 4U7VBXIL3
WY5L1Z5D6 4SPQLR57W
OXTTC95V5 -5S189Q0E
WYZN9F2ZI 4SV8P0FK3
WXXYGNY0R 4Q7LMFFIN
S60M1COK8 -6L0GGP1Q2
OXTU1JANT -5RZV1Q75
OXTU23E1P -5RZTKO3H
OXTTJY6WX -5S10VLAV
30 420 2
SMIZA40BI -6CHAYPWYW
SMJ7C1UEJ -6CH71F6TS
32 320 2
OXTRGV8FH -5S524K6C
OXTS4V7PJ -5S3K767F
OXSW79SIQ -5U4FGGGK
31 420 2
WY4JI3A81 4T1W6GCML
S9OXYEZ63 -6EXSI1LAN
WY4J22NJ6 4T1W9V89B
WTIX5NAEQ 4U1PVS9UU
SOR1I34UX -6C8Y3WEI6
-L2YRCMZ4 -AJNC4UQJJ
S9OXYOXKP -6EXSHKPT4
-HP42RB6K -AJ9T0KNCD
24 54 2
OPF99W9WB 1DPW7XOF7
23 14 2
CPX7ENGWM 7ETSFIFLC
12 54 2
-L8U7B8HRP AW7R2A6ZR
21 14 2
KQGFUILCB 3MBLW2TF5
KQGLR2V3Q 3MBJQASAD
31 320 2
-2OSL9168E 9W3I9W7Q3
29 120 2
-29RQ7KWEW 9T4ZQJDZH
11 14 2
-Z09EX1T9E CU697A2FT
29 420 2
OY4TPTQVO -56FLGHB6
"""
    for line in lines.splitlines():
        row = line.split()
        if len(row) == 3:
            n, size, steps = map(int, row)
        else:
            x, y = (int(s, 36) for s in row)
            yield x/10**14, y/10**14, n, size, steps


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
