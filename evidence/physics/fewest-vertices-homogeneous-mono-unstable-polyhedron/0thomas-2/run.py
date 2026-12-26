"""Homogeneous convex polyhedra with one unstable vertex.
All tables encode choices of inequalities or subdivision instructions.
See README.md for proofs, conventions, variable names and credits.
"""

import base64
import json
import lzma
from functools import lru_cache
from time import perf_counter

import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertion checks")
import copy


# Earlier covering and exact upper example
def earlier_result():
    import base64
    import json
    import lzma
    from bisect import bisect_left
    from fractions import Fraction
    from functools import cache, lru_cache
    from itertools import combinations, combinations_with_replacement, pairwise, permutations, product
    from math import ceil, gcd, isqrt
    import numpy as np

    def require(test, message):
        if not test:
            raise ValueError(message)

    R = 10**7
    DIR = 10**6
    S = 40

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
        d = -a[: len(a) // 2]
        s = b[: len(a) // 2]
        num = (h[: len(d)] + d * R) * M
        den = d[:, None] * M + np.outer(s, np.arange(M, dtype=np.int64))
        t = ceil_div(num[:, None], den).min(axis=0)
        require(0 < t[-1] < R and t[0] < 2 * R, "slope grid")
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
            aa = p * M * M * L
            bb = q * A * M * L
            cc = q * (L - j - 1) * B * R
            y = max(ceil_div((L - j) * k * R, L * M), ceil_div(bb + sqrt_up(max(0, bb * bb - aa * cc)), aa))
            require(aa * y >= bb and aa * y * y - 2 * bb * y + cc >= 0 and (y * L * M >= (L - j) * k * R), "section bound")
            if balanced:
                y = ceil_div(100 * y, 98)
            ans.append(min(y, R))
        return ans

    def radial_test(box=None, fallback=None, depth_cut=False, cut=362, earlier=False):
        """Reachable points from r and possibly q, with section constraints."""
        balanced = box is None
        if balanced:
            N, L, M, steps, limit = (36, 4000, 8000, 5, 50)
        else:
            N, L, M, steps, limit = (21, 250, 720, 4, 10)
        if depth_cut:
            N, L, M, limit = (36, 1600, 3200, 25)
        if fallback is not None:
            N, L, M = (40, 1600, 2400)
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
            exlo = np.r_[lo, np.arange(L // 2) * (R // L) + R]
            exhi = exlo + R // L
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
                bound = ceil_div(h[1:-1, None] - min_axial, b[1:-1, None])
                top = np.minimum(y, bound.min(axis=0))
                use = (top >= 0) & (lo * N <= h[-1]) & (-hi * N <= h[0])
                x = np.r_[lo[use], hi[use]]
                z = np.r_[top[use], top[use]]
                radius = bounded_norm(x, z)
                twice = np.outer(norm, radius) + DIR * (np.outer(a, x) + np.outer(b, z))
                h = ceil_div(twice.max(axis=1), 2 * DIR)
            if earlier:
                top = np.minimum(e0, np.r_[np.full(L // 2, 2 * R), y[-L:], ceil_div(exhi[-L // 2 :] * y[-1], R)])
                xx = np.r_[exlo[good], exhi[good]]
                zz = np.r_[top[good], top[good]]
                radius = bounded_norm(xx, zz)
                stop = 2 * N
                twice = np.outer(norm[:stop], radius) + DIR * (np.outer(a[:stop], xx) + np.outer(b[:stop], zz))
                extra = ceil_div(twice.max(axis=1), 2 * DIR)
                h[:stop] = np.maximum(h[:stop], np.minimum(cap, np.maximum(fallback, extra)))
            elif fallback is not None:
                h[: 2 * N] = np.maximum(h[: 2 * N], fallback)
            if depth_cut:
                h[0] = min(h[0], N * (cut * R // 1000))
            if 3 * h[0] < R * N:
                return iteration + 1
            new = section_bounds(h, a, b, L, M, balanced and (not depth_cut))
            if not balanced and w > max(new[l * L // R : r * L // R + 1] or [0]):
                return iteration + 1
            y[-L:] = np.minimum(y[-L:], new)
        raise ValueError("radial test did not close")

    def loss(t):
        w = np.maximum(0, t - R)
        return ceil_div(ceil_div(w * w, R) * (R + 2 * t + 3 * ceil_div(t * t, R)), R)

    V8 = 40
    W8 = 100
    I8 = np.arange(-W8 - V8, W8 + 1, dtype=np.int64)

    def vnorm(x):
        z = np.sqrt(x).astype(np.int64) + 1
        require(np.all((x >= 0) & (z > 0) & (z < 300 * R)), "support norm range")
        require(np.all(z * z >= x), "support norm")
        return z

    @lru_cache(None)
    def tables8(k):
        n = k + 1
        b = {2: 0, 3: 50000, 4: 70711, 5: 80902, 6: 86603, 8: 92388}[n]
        D = 10**5
        ratio = []
        power = []
        for w in range(b, D + 1):
            x = 1
            y = w
            for i in range(1, n):
                x, y = (y, 2 * w * y - D * D * x)
            ratio.append(y * R // D**n)
            power.append(ceil_div(w**n * R, D**n))
        require(ratio[-1] == R and ratio == sorted(ratio), "Chebyshev lookup")
        return (np.array(ratio, np.int64), np.array(power, np.int64))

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
                and (2 * e * R <= z)
                and ((c * R + e * Y8) * R**2 <= z * (R**2 + Y8**2))
            )
        if k == 11:
            return 10000 * R**2 <= 165 * 165 * z and safe10(0, 100, 105, B) and safe10(100, 100, 210, B)
        if k == 10:
            return inside10(B)
        if k == 9:
            return 100 * c * R <= 132 * z and 100 * e * R <= 42 * z and ((200 * c + 100 * e) * R <= 270 * z)
        return near8(B)

    def clean8(k, B):
        a, b, c, e = B
        if k in (2, 10):
            w = max(0, a, -c) ** 2 + b * b
            if w > R * R or (16 * w >= R * R and 2 * w - c * R > 0 and ((2 * w - c * R) ** 2 > w * R**2)):
                return None
            return B
        m = min(c, max(a, R // 2))
        if b * b > m * (R - m):
            return None
        e = min(e, sqrt_up(m * (R - m)))
        h = sqrt_up(R * R - 4 * b * b)
        return (max(a, (R - h) // 2), b, min(c, (R + h + 1) // 2), e)

    def second8(B, L, steps=2):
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
            return np.maximum.reduce([endpoint8(7, x, y) for x in (a, c) for y in (b, e)] + [endpoint8(1, R, 0)])
        if k == 10:
            base = endpoint8(4, R, 0)
            if L:
                base = np.minimum(base, np.maximum(endpoint8(2, R, 0), second8(B, L, 3)))
            return np.maximum(base, bound10(B))
        if k == 9:
            return np.maximum.reduce(
                [endpoint8(3, R, 0), reference10(B), boundarm11(B)] + [endpoint8(5, x, y) for x in (a, c) for y in (b, e)]
            )
        h = np.maximum.reduce([endpoint8((7, 5, 4)[k - 1], x, y) for x in (a, c) for y in (b, e)])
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
        return (i, 1.0 / (2 * M * V8 + np.outer(v, 2 * i + 1)))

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
        return (int((P + Q).sum()), int(((3 * i + 1) * P + (3 * i + 2) * Q).sum()), K)

    def test8(B, H, t, M, sector=False):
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
            require(max((x * box[2] + y * box[3] for x, y in profile10())) < R * R, "step from w")
            return 0
        if node == -2:
            require(inside8(k, box), "required position")
            return 0
        if k == 10 and node == -6:
            require(1000 * int(bound10(box)[140]) <= 333 * R, "five step extent")
            return 0
        if k == 10 and type(node) == int and (-13 <= node <= -10):
            require(beneath10(box, bands10()[-node - 10]), "inside band")
            return 0
        if k == 10:
            L, M, D = node
            require(L in (24, 150, 450) and M in (30, 62, 122), "two-mark grid")
            joint11(initA(), box, (-64, 64), D, False, L, M)
            return 1
        t, L, M = node
        require(all((type(s) is int for s in (t, L, M))), "test type")
        require(0 <= t <= 40 and M in (30, 62, 122), "angular grid")
        require(L == 0 or (L == 24 and k == 2), "middle step")
        H = envelope8(k, box, L)
        require(test8(box, H, t, M) > 0, "directional comparison")
        return 1

    @lru_cache(2048)
    def dir5(t):
        return ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))

    @lru_cache(4096)
    def arc5(t, g, high):
        u, v = t
        l, h = g
        L = ceil(16 * (v - u))
        a, b = dir5(u)
        pts = [(h * a * a, h * a * b)]
        for j in range(1, L + 1):
            c, d = dir5(u + (v - u) * j / L)
            m = a * c + b * d
            pts.append((h * a * c / m, h * (b * c + a * d) / (2 * m)))
            a, b = (c, d)
        pts.append((h * a * a, h * a * b))
        if not high:
            for w in (u, v):
                a, b = dir5(w)
                pts.append((l * a * a, l * a * b))
        return tuple(pts)

    @lru_cache(7000)
    def corners5(t, g, U, opposite):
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

    def h55(pts, W, U, m):
        x, y, z, s = pts
        D = vnorm(U * s)
        t = -40 * x + W * y + np.maximum(0, W) - m * z
        return steps8(4, np.minimum(t, D), D)

    @lru_cache(500)
    def slope5(c, sign, n, f, side):
        J = np.arange(-180, 181, dtype=np.int64) if f < 0 else np.arange(-60 if sign else 0, 61, dtype=np.int64)
        i = np.arange(96, dtype=np.int64)
        D = 3 if f < 0 else 400 + f * f if f else 1
        if f > 0:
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
        return (J, i, np.where(ok, inv, np.inf), den, slopes, D)

    def loss55(H, F, c, sgn, n=0, f=0, side=0):
        J, i, inv, den, slopes, D = slope5(c, sgn, n, f, side)
        mult = 2560 * D
        v = (H.mean(axis=0) + R) * mult
        if side == 1:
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
        return ((A + B).sum(axis=1), ((3 * i + 1) * A + (3 * i + 2) * B).sum(axis=1), k)

    def poly55(A, E, Y, U, Z, H, K):
        m = 64
        B = (Y * m).tolist()
        Z = Z.tolist()
        D = (U * m).tolist()
        E = E.tolist()
        A = A.tolist()
        H = H.tolist()
        K = K.tolist()
        q = len(A)
        d = [[(-3 * D[i] * H[j] + (R - (E[i] if K[j] >= 0 else A[i])) * K[j]) * R for j in range(q)] for i in range(q)]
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

    def integral_at_corners(pts, H, n, m=0, c=0, f=0, sign=True, full=True):
        x, y, z, _ = pts[:, :, 0]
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
            require(np.all(Y > 0), "sector mark")
            u = (400 - f * f) * y + 40 * f * z
            den = 400 + f * f
            Y = u // den * (R - 100) // d
            Yu = ceil_div(ceil_div(u + (400 - f * f) + 40 * f, den) * (R - 100), d)
        require(np.all((Y > 0) & (A >= 0) & (E < R)), "mark bounds")
        a0 = (int(min(A)) + int(max(E))) // 2

        def tang(t):
            f = (3 * R + t) ** 2
            q = 27 * R**3
            return (
                np.array([R * f * (3 * R + t + 3 * (v - t)) // q for v in A.tolist()], np.int64),
                np.array([ceil_div(f * ((R - t) * (3 * R + t) - 4 * t * (v - t)), q) for v in A.tolist()], np.int64),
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
        require(np.all((Yu >= Y) & (E >= A)), "mark intervals")
        return poly55(A, E, Y, Yu, Z, h0, k0)

    def root9():
        return ((R, 132 * R // 100), (0, 48 * R // 100), (Fraction(0), Fraction(1)), (Fraction(0), Fraction(1)), (-64, 64))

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
        return (low, down, high, up)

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
            min((v[0] * R // 1 for v in E)),
            min((v[1] * R // 1 for v in E)),
            1 + max((v[0] * R // 1 for v in E)),
            1 + max((v[1] * R // 1 for v in E)),
        )
        return (Q, H, X, Y, S)

    @lru_cache(4096)
    def above9(f, C):
        (a, c), (b, e) = f
        require(R <= a <= c <= 132 * R // 100 and 0 <= b <= e <= 42 * R // 100, "previous position")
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
        return (K, h55(K, I8, 1600 + I8 * I8, 0))

    def middle_support9(B):
        k, h = direct9(*B[2:4])
        return (k, np.maximum(h, above9(B[:2], B[4])))

    def reference_support9(B):
        a, b, c, e = frame9(B)
        _, _, X, Y, S = orb9(*B[2:4])
        f = np.array([[x, y, 0, x * x + y * y] for x in (a, c) for y in (b, e)], np.int64).T[:, :, None]
        x, y, _, d = f
        H = np.maximum(endpoint8(3, R, 0), h55(f, I8, 1600 + I8 * I8, 0))
        J = -40 * x + I8 * y
        K = -40 * y - I8 * x
        K = ceil_div(K * np.where(K < 0, B[4][0], B[4][1]), 64)
        v = ceil_div(J[:, None, :] * X + K[:, None, :] * Y + (np.maximum(J, 0) + np.maximum(K, 0))[:, None, :], R)
        u = ceil_div(vnorm(d)[:, None, :] * vnorm(S), R)
        require(np.all(u < 16 * R // 10), "successive length product")
        D = vnorm((1600 + I8 * I8) * u * u)
        return (f, np.maximum(H, steps8(4, np.minimum(D, v), D).max(axis=1)))

    def tryB9(k, H, n):
        if np.all(H[:, 140 - n] * 3 < R):
            return True
        return integral_at_corners(k, H[:, 80 - n : 201 - n], n)

    def aux9():
        return [(1080, 105), (1040, 150), (1000, 180), (1120, 50)]

    @cache
    def prior9():
        return np.maximum.reduce([radial8(3, x * R // 1000, y * R // 1000) for x, y in aux9()])

    def fallback_table9(H):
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
            require(type(j) == int and (2 <= j <= 3 if small else 0 <= j <= 4), "triple split")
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
                require(Q[0] >= 84 * R // 100 and Q[3] <= 100001 * R // 1000000, "near step")
                return
            require(0 <= D <= 20, "triple shear")
            pts, H = direct9(t, g)
            H = np.maximum(H, np.maximum.reduce([endpoint8(4, R, 0), prior9(), middle10(), boundarm11()]))
            require(tryB9(pts, H, D), "small triple integral")
            return
        if D < 0:
            require(D in (-3, -4) and any((1000 * x <= a * R and 1000 * y <= b * R for a, b in aux9() + [(1090, 60)])), "small region")
            counters[1] += 1
            return
        mode, n = divmod(D, 50)
        require(mode in (0, 1) and 0 <= n <= 40, "triple method")
        pts, H = reference_support9(A) if mode else middle_support9(A)
        H = np.maximum(H, reference10(frame9(A)) if mode else middle10())
        H = np.maximum(H, boundarm11(frame9(A)) if mode else boundarm11())
        require(tryB9(pts, H, n), "triple integral")
        counters[2 + mode] += 1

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
        a, b, c, e = B

        def minv(l, r, w):
            if 2 * C * l <= w * R <= 2 * C * r:
                return -((w * R) ** 2)
            return min((4 * C * t * (C * t - w * R) for t in (l, r)))

        return minv(a, c, X) + minv(b, e, Y) >= 0

    def inside10(B):
        a, _, c, e = B
        return all((100 * x * R >= 92 * (x * x + e * e) for x in (a, c))) and all(
            (safe10(*p, B) for p in [(100, 0, 135), (0, 100, 48), (40, 190, 128), (40, 25, 62)])
        )

    def bound10(B):
        a, b, c, e = B
        return np.maximum.reduce([endpoint8(5, x, y) for x in (a, c) for y in (b, e)])

    def bands10():
        return [(400, 370, 580, 275), (520, 330, 680, 215), (650, 253, 770, 123), (750, 143, 820, 43)]

    def beneath10(B, band):
        a, _, c, e = B
        A, E, C, F = band
        return A * 10000 <= a and c <= C * 10000 and (e * (C - A) <= E * 10000 * (C - A) + (F - E) * (c - A * 10000))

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
        h1 = np.maximum.reduce([ceil_div(norm * sqrt_up(x * x + y * y) + DIR * (a * x + b * y), 2 * DIR) for x, y in box])

        def advance(h, steps):
            for _ in range(steps - 1):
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
            h[: 2 * N] = np.maximum(h[: 2 * N], radial_external11(a[: 2 * N], b[: 2 * N], norm[: 2 * N]))
            if 3 * h[0] < R * N:
                return iteration + 1
            new = section_bounds(h, a, b, L, M, False)
            y[-L:] = np.minimum(y[-L:], new)
        raise ValueError("radial test did not close")

    DIST = 50
    FAR = 30

    def initA():
        return (R, 0, 165 * R // 100, 105 * R // 100)

    def rect11(B):
        a, b, c, e = B
        return [(x, y) for x in (a, c) for y in (b, e)]

    def inv11(B):
        a, b, c, e = B

        def lo(x, y):
            return x * R * R // (x * x + y * y) if x else 0

        def hi(x, y):
            return ceil_div(x * R * R, x * x + y * y) if x else 0

        return (min(lo(a, e), lo(c, e)), min(lo(b, c), lo(e, c)), hi(min(c, max(a, b)), b), hi(min(e, max(b, a)), a))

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
            H = np.maximum(H, np.maximum(ceil_div(D + dot, 80), ceil_div(np.maximum(dot * 100 + D * DIST, dot * 172 + D * FAR), 4000)))
        return H

    @lru_cache(1200)
    def arm11x(A, C, m):
        a, b, c, e = A
        j = I8 * np.where(I8 < 0, C[0], C[1])
        H = I8 * 0
        z = vnorm((1600 + I8 * I8) * R * R)
        w = max(a, min(c, 210 * R // 100 - e))
        for x in {a, c, w, min(c, max(a, ceil_div(210 * R, 100 + m))), max(a, min(c, 100 * e // m))}:
            y = min(e, 210 * R // 100 - x, ceil_div(m * x, 100)) + 2
            for v in [b, max(y, b)]:
                P = ceil_div(z * sqrt_up(x * x + v * v), R)
                dot = -40 * x + ceil_div(j * v, 64)
                H = np.maximum(
                    H, np.maximum(ceil_div(P + dot, 80), ceil_div(np.maximum(dot * 100 + P * DIST, dot * 172 + P * FAR), 4000))
                )
        return H

    @lru_cache(1024)
    def inf11(B):
        V = np.maximum.reduce([endpoint8(4, R, 0), arm11(initA(), (-64, 64))] + [radial8(5, x, y) for x, y in rect11(B)])
        m = next((m for m in (12, 25, 40, 60, 80) if test8((R, m * R // 100, R, m * R // 100), V, 0, 62) > 0), 105)
        return m

    @lru_cache(1024)
    def focus11(B):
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
            l, r = (a, d)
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
            l, r = (d, c)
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
        return (a, b, c, e)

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
        pts = np.array([[x, y, 0, x * x + y * y] for x, y in rect11(f)], np.int64).T[:, :, None]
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
        return (pts, np.maximum(H, steps8(5, np.minimum(dot, D), D).max(axis=1)))

    def shapeP11(A, B, C):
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
        require(min(u) >= 0, "positive axial component")
        dl = max(0, min(v), -max(v))
        cross = min(t)
        vy = isqrt(dl**2 + cross) // (64 * R)
        uy = sqrt_up(max(s))
        if C[0] < 0 < C[1]:
            uy = max(uy, sqrt_up(max(map(abs, v)) ** 2 + (f[2] ** 2 + f[3] ** 2) * B[3] ** 2 * 4096))
        upper = ceil_div(uy, 64 * R)
        Q = (min(u) // (64 * R), vy, ceil_div(max(u), 64 * R), upper)
        if not vy:
            return (None, None)
        c0 = max(-R, min(v) // (upper * 64 if min(v) >= 0 else vy * 64))
        c1 = min(R, ceil_div(max(v), vy * 64 if max(v) >= 0 else upper * 64))
        H = endpoint8(1, R, 0)
        for x, y in rect11(f):
            h = vnorm((1600 + I8 * I8) * (x * x + y * y))
            j = I8 * np.where(I8 < 0, c0, c1)
            H = np.maximum(H, steps8(4, np.minimum(h, -40 * x + ceil_div(y * j, R)), h))
        return (Q, H)

    @lru_cache(1024)
    def park11(B, L):
        return envelope8(10, B, L)

    def proved11(A, F, C):
        H = shape11()
        for x, y in rect11(F):
            for u, v in rect11(A):
                X = x * u + C[0] * y * v // 64
                if 100 * X < H[0][0] * R * R or 100 * (x * u + ceil_div(C[1] * y * v, 64)) > H[-1][0] * R * R:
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
                        ceil_div(length + dot, 80), ceil_div(np.maximum(dot * 100 + length * DIST, dot * 172 + length * FAR), 4000)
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
                    np.maximum(ceil_div(length * DIST, 100 * DIR) + dot, ceil_div(length * FAR + 172 * DIR * dot, 100 * DIR)),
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
                H, np.maximum(ceil_div(length + dot, 80), ceil_div(np.maximum(dot * 100 + length * DIST, dot * 172 + length * FAR), 4000))
            )
        return H

    def radial_slope11(H):
        V = np.maximum.reduce([H, endpoint8(4, R, 0), arm11(initA(), (-64, 64))])
        b = 12 * R // 100
        require(test8((R, b, R, b), V, 0, 62) > 0, "initial slope")

    def local11():
        for h in [
            ceil_div(endpoint8(4, R, 0) * 3590, 3465),
            np.maximum.reduce([radial8(4, x, 100001 * R // 1000000) for x in [84 * R // 100, R]]),
        ]:
            H = np.maximum.reduce([h, endpoint8(4, R, 0), middle10(), prior9(), boundarm11()])
            b = 6 * R // 10
            require(test8((b, b, R, b), H, 0, 62) > 0 and test8((R, R // 5, R, R // 5), H, 0, 62) > 0, "near middle arm")
        h = prior9()
        z = vnorm((1600 + I8 * I8) * R * R)
        for u, v in [(60, 60), (100, 60), (190, 38)]:
            a = u * R // 100
            b = v * R // 100
            length = ceil_div(z * sqrt_up(a * a + b * b), R)
            dot = abs(I8) * b - 40 * a
            h = np.maximum(
                h, np.maximum(ceil_div(length + dot, 80), ceil_div(np.maximum(dot * 100 + length * DIST, dot * 172 + length * FAR), 4000))
            )
        return fallback_table9(h)

    def sector11(A, B, C, h, k, M):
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
                require(len(D) == 2 and (not tight) and (inner == (j == -6)), "tightening")
                joint11(A, F, C, D[1], inner, L, M, True)
                return
            require(type(j) == int and 0 <= j <= 4 and (len(D) == 3), "joint split")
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
            require(max((x * x + y * y for x, y in rect11(Q))) <= 3 * R * R, "later mark corners")
            if method == 2:
                require(3 * int(np.maximum(bound10(Q), H)[140 - n]) < R, "later position cone")
            else:
                pts = np.array([[x, y, 0, x * x + y * y] for x, y in rect11(Q)], np.int64).T[:, :, None]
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
        require(radial_test((0, 0, 0, 0), fallback_table9(np.maximum(cap, H11(12)))) == 2, "five-step cap")
        trials = []
        for A, E, C, F in bands10():
            band = [(A * 10000, E * 10000), (C * 10000, F * 10000)]
            radial_slope11(np.maximum.reduce([radial8(5, x, y) for x, y in band]))
            trials.append(radial_band10(band))
        require(trials == [5, 6, 13, 5], "radial bands")
        count0 = visit8(10, (-R // 8, 0, R, 2 * R // 3), early)
        require(count0 == 2320, "outer comparisons")
        joint11(initA(), (92 * R // 100, 0, 135 * R // 100, 48 * R // 100), (-64, 64), inner, True, 24, 30)
        count = visit8(9, (0, 0, R, R // 2), first)
        require(count == 85, "previous comparisons")
        h = local11()
        require(radial_test(None, h, True, 359, True) == 14, "small extent")
        require(radial_test((84 * R // 100, 0, R, 100001 * R // 1000000), h, earlier=True) == 7, "near step")
        c = [0, 0, 0, 0]
        certified9(root9(), small, True, c)
        certified9(root9(), main, False, c)
        print("successive marks", n, trials, count0, count, c)
        require(c == [69, 153, 2708, 3058], "successive mark inventory")

    def difference(a, b):
        return tuple((x - y for x, y in zip(a, b)))

    def inner(a, b):
        return sum((x * y for x, y in zip(a, b)))

    def cross(a, b):
        x, y, z = a
        u, v, w = b
        return (y * w - z * v, z * u - x * w, x * v - y * u)

    def check_upper(vertices, parents=None):
        n = len(vertices)
        require(n in (14, 15) and len(set(vertices)) == n, "vertex count")
        require(all((len(v) == 3 and all((type(x) is int for x in v)) for v in vertices)), "integer coordinates")
        total = tuple(map(sum, zip(*vertices)))
        P = [difference(tuple((n * t for t in v)), total) for v in vertices]
        volume = 0
        moment = [0, 0, 0]
        corners = set()
        facets = []
        for i, j, k in combinations(range(n), 3):
            a, b, c = (P[i], P[j], P[k])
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
        require(len(corners) == n and len(facets) == 2 * n - 4 and (volume > 0), "hull")
        edges = {pair for face in facets for pair in combinations(face, 2)}
        require(len(edges) == 3 * n - 6, "edges")
        center = tuple((Fraction(moment[i] + 4 * volume * total[i], 4 * n * volume) for i in range(3)))
        if parents is None:
            require(n == 14 and volume == 216973 * n**3, "six times volume")
            require(center == tuple((Fraction(t, 867892) for t in (-26727889, 1583918, 254078))), "centroid")
        elif n == 14:
            require(volume == 504911256939 * n**3, "second volume")
        else:
            require(volume == 75762752 * n**3 and center == (Fraction(72029795, 75762752), 0, 0), "symmetric example")
            require(all(((x, -y, -z) in vertices for x, y, z in vertices)) and vertices[0] == (1100, 0, 0), "half-turn")
        radii = [difference(tuple((4 * volume * t for t in v)), moment) for v in P]
        maxima = []
        for i, d in enumerate(radii):
            slopes = [inner(d, difference(v, vertices[i])) for j, v in enumerate(vertices) if (min(i, j), max(i, j)) in edges]
            require(max(slopes) != 0, "zero maximum slope")
            if max(slopes) < 0:
                maxima.append(i)
        require(maxima == [0], "unstable vertex")
        if parents is not None:
            require(len(parents) == n - 1, "parent count")
            depths = [0]
            for i, j in enumerate(parents, 1):
                require(0 <= j < i and (j, i) in edges, "parent edge")
                require(inner(radii[i], difference(vertices[j], vertices[i])) > 0, "positive parent slope")
                depths.append(1 + depths[j])
            require(max(depths) == 6, "height of example")
            for i, k in permutations(range(n), 2):
                if depths[i] > depths[k] + 1:
                    require(inner(radii[i], difference(vertices[k], vertices[i])) < 0, "shorter path")
        return n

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
    EARLIER = (
        b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k;i_p`jsO5Hjb`T8N3SpmXU#>C%x?%{q`pV&Ow!U*3py#8xh41_j!PT7NFnXB!U%0Y+gM6&a~nG?Y0uMIUJl(gi78TPYUsxFYneU`vE`MuQq&4C9gle@RJLNJ(UJ-RcPk&G&uh*H#A7pCn%kIgd3IWf6ww9V`*en#My~X8c(NKU-}(@9s4EcIC%d_nIVS6@-GZ>4kHv^&_qB1qnnBVy#RnX+SVU9&`lcv&Z=FdArOjkZ^xL{l9l5fG9N^wB8p;O<9V`)yd7Ry9tT^&_<yd}N4|klk)-9um@Xn<u6zCy>SzJ(Qq2ysPI)~5?_4#c=0h$Rd27Mi}Cl&kxmGNX1RaNWL+>{8v!iI8@?p9R{j$;mLG`d;Pvu1B>Y&^uRl?L7_G@TzH"
        b"xXI1%i)n&qc%RXUjQn$yQ*SP_<%jdElJv@NIX?*#j|zVw<<aB-jbT=BTY~3r;V1#h-F<M4xIj1ZP}KS+v@|o#h%1|39T{bDP?w+vsk`OJ$AJ;M_lEc11)j6Kr3uxEVKo0oa*1GqRya~Cm?Tlf9r%tPi_y@=5Kis!Z8nKi98i#ixT5+iA%^#LsK-J3`hOu#Hi$=T?u=V>?g?7NrD0KAHc<r-f=s~s+HvCGnm_AceZ+eu@6cb(jCs$uk~Gc)q2hQsc8KwQ=CM3^!W3AcP5oUN7SQa4&BT%TzlJvs-so&_CVqFilbF(w3P15&UxML||L0hzYim8hTdKJ=Q2t@5dw`r@ZUs)Ll3co~f{a_sLA*Gp5|Gd3ne)r}z~{k8SFh7eHIe~a`%(-1d9nH7?Vc<n0S%iT1)!k%7V;?E"
        b";CxWjGEdOvJp3ExK=+L6cE0KqCR2qm1~p|veBS#8Li@KuQ?1o0jfQvjir_xJ=-#apJS3fXhsqkcCk`$e{L|=2O|A;jrBieeayFK&{kZ@<AhA!8vIhue+tX&FVfJl*LT%s+nt=C-b3`UQpHokU=9=PKH!6JDl<Fj&ghtu0>X%ZcYk3aK@C43AcnnGxhj0q_3xd!L$)Jp2N<JLB(ZX$zI9?{W@D0SAz23dN<^Ldnk;GvE6*@+v`S!}*gVg`ir0)o6!Pci?M#voKn_}$ktOTku0`bvh)aeaBX{P+DCsz6N4CUC%n1ykxpIcCq>pP`xX`Ozi!o3G~3Em-)V!5!~L2cHIiH|m#8Kuk>H}3lyHYe50OMgu&KOvXoI@(%%6r;eGISmnG8*|8?tWk(~pQhS!BF0BMmN)8<=)%5}"
        b"5~Jm5^@4wf#x+acx~8{Q;=&~3%~%*@=q!A)NsdCCLXuHSdIJ{2I3sVDf@QAe_hL-?s4n)b96LWwLkmI#o%Z~u%S6qtyh|{AyT*MXi6HRaubY^uKqzXv1uFmrKYKkkf>drp{)woW3|V847sj1yh$;!{c-mvH@YfWa;a-AM4@gfpyL%z7<(I9cG_-dLqOhKJ!1ck1o)_-#yU*Dx>dac$EZD@jlW~!2DHhydFu1u)KOW;zfD;m_o@8(t1V=dt;@l0J-O0HPH#3JX_*$bhLG%EmP9WoH{3xgAw^Ryye&)rDpDyc~8W@!Ew!H+v4Lc=Yg&c);wevK;^;L*u2SdUiG)Yeel-Fl>nUUou63Qb;=HTCv(&ksD^WblyR7_ifCR^X3qCxgJ6Wog(=0X&TqHy%Y=|LYIqkBSrwFe>i"
        b"(&_h*TFH>2w(C?L)4SWO8nOnsm)=wqxXhvA^=5T-(-1kDXh-|y_{M&bPX?qyeux{oB4n6AO6bpO@-=r@API^7FChziQ7ya?b>m#ed{86!iRjMa9)Vw4hU%Ct8{MAF`msi640trQo@<7A*_7_;vbu{oeH6Y3Ny%&=5i<Z}8x`woQmVFpm^xFMclEdzrX9uU`srfEAzo&s0tQf#IY>W<D2WMlm1k##sN}k?C`BMUY)@zxPrSQYI(s6}zs7>cKxl<>^0>N9Gn`#5#&03HX>k;u88O;e3%>0!yLtvLNN`$<5_t1}J;Y#jQxr`ckHoiDCPoM{TjXS|gR)0LpPs=a8d6JfY^x3YL>kxr%tHlHC?Qg39L#(DN`W@i^v;Pde9c@`AS$QRAWxvGKi3{IwFGItsXN{5oM^+Y0ipHI"
        b"T<hT*9!1f!`m!4sRVkKA=>k@e?tS}~P^V=?`R*QyLT`i2YANOZWRYD9lkar>y!QA;X#?^72xu)tbVflUEyz5|y|Wlg*cb9^s2xX+aMC=`T}KL51CNJNXbt1yjYfduTVC`86eRA_fGe;l=8*v2Mn7Sg#>$wRo^$USBHi>M)9Kh!vD}OVOR~2y9!Mmk9h)q<V-y$5jr)`SxFobfv7<yFuf%!TLSkhO0zjwe)w-1$bVW0WcnL1<mVgh2;^`_G3%oHTWgUQ?)W$9MITOaA0-9=!4v8ad7$*$XFk%wyuGL1lXsOkXm>$)-2y6O^J8w6LRWY|^QMQ!UlRSbZ&R!4fvHJ&Hyt}EK^k%OCjyL=szcc@G>7!__v(CbvwG`MM6+<*P2xo6oK7_$;S;q?9_*}dqOK@)VNuC-Xmcwt("
        b"yTZ8a+_PhcAe=yRAQ}jz5q3?IACXw3*r%gz3F2H<Ay0@*n}^1Q_`V7ekK{AgFT+_A?^yy1ILc7+k(l=DA-jgCUOXyFj;%GVvk6jD*;iZ7PCXvL1Je|%s!@IARcdZ#gU7Na#Xu@<=GiX94|iBcj~;o=DbJ`~XK^~7rpmj3z0MwHcI$~zxe80#CE)aNxAut&Pl<qpl)vEML$@_d-UVkF`fDt}eB@^UXoZUeAWQB<->&92cgKWWpWIkjH!munEQ5@FvBEJ=<pP+n9Xy*&cC=}rOZpX;%;XBjfc)wtCzU<viwh?nS;goY+vU_>6cn6$a(@>#Ko@WAPkd1U@T8$n!YVH|kmdz!#eS)Gm|{aj9`F{6FWhCQ8X5z}@_Q$*!|bbd;Hlg#IR12id%pG=rGETqr0Y^J{ejUe4oT`8"
        b"e^SQ7o9F&lUEFO3wM>y`*mb{hvsyyAT1QXL>u|co*SJ*~p*D`CJ!J0FYxe{<P+2Ib2L$tAqW!2%rzt~}$i2J*mr&XKOFLt{KW`mO;x2lUPQ<#iS<S&AS0~G5RX?2+h%*ME;T1uly<X_O86Z^%p7x6R;m!GV==lcw?_^|Qe;@RP8(pr5WZ-HLcnlxv&efn05V5qtsW1LEg~f#fT{%PuDGD61tU2-E-@rf9ve7xr?T`=_iDT49>F?eMgXbw%@i^iOfDh?FUTZ#z7+V&5HJO5Vl)o`g{G<DX*fCCN+o3yomu&v(v7(jM%QrsNpV`ej&om$^CQN6a%WIgGenxJ=J4|2yf%-l@8~hSf6NhQP|D^{Fv9h)C-`1oebKTqF^?+Ye_cyMb8row2%DO&~u<d<QS-2Um9{BK{&XfIo"
        b"p=5L)6^VwgT5*V0xv^m*mHv2;({|4AdjE8WM79o#2xrn^IM2(rR*z`*evpiMs`33QQWASH<HKWxsYu%PQ=GusfmS(u@z<5++P5;hDB>3(AWDs70oAJ}tlKHxn-MGir@gOx?~{X+Rku-&rb?_^V$h1PmJz|v#%x*)9$#d?_P3@O2nTT+5(i7c72wiB(?|qIXsh(oowK)Na~Ken8Slp~Xq#f<M_%%OjV~@7gCSQ@QXEmjgxz{Yw+a1S*n?&95?9P<GhXi^dY=U2iA?#f&ukm%S057ezba?Dx#3xG^^!CM`vz+Q{~Y=51~y?=N*3^9jb|DvDw!$&KHj3(F~kK+1FT7cH?@TFK7OvEB>9^lIX^s$@?%fnsw~L{CWJQ3zVjiF5+=u+vX*E)PRCqxbTF}5T*c1zVsv-A7~M60"
        b"|73v7doFM?p#*E)ochi%?i`vW9zWDo*!Fwi;gKN9$jggZam@23EFNw#H^b2yLUF{@{N0#*#`q-?%+LMrupW;|Rp`j=(8)=D(NhyHqbDV!jsgs-;fFf0DZfFw>PXEBW00YAjY;DV%aiFZCFMJJd`6OUf*Q8|)vtSCf%}oPNDyjV3LU`^^P-8oul!&XgGA8e+KJQj2#T|{D|P;xp<ZUy_m+2q?4<RW$KYHvG1)TU$lZ(h(5-u1F0qo~*NF|787GHNwbrzJj{Bj+@MjQhz#Pwz6y42cZiQLCI`2`R*?{Rl-qXPKXzG6%juV_4MlYhaKpTKCzRD2I^rcj;E|>km|DP^t7!(&$Pk_)x8?+%rKWm>exn~}CO=st>C$tp|MUwhSYNX<6iW=#z3N)T1)?i>7)gb&xo@K(U79!J<"
        b"`6`CpDaW3!@7V*?HZ?8J?Q6AhSLdhQXnun2M{2%&<^%U#P0}+lxLF^R#pUq~Ah=Sq$9eJ0Yme{HXqSq%K~&>6Ic}^ZZW@6cnv@N}ZN+c>sAB{&#i@vP6GW!WxH;5^%v5S5ktzU5i{%)vw^nsd$t%6U&@OC_^FYLVBa+{4N_e_#<zWH~0+-)eOguL^k`&)rx#Cd;JS&vXFGE@5eL{Rk-&LD01B{*^gjep1G9egKjR?#vQOx8zM8#*wm_l8Z2c1BVtm!5u(e67R@2a06_fF|@y$FV!@C*`DVQI!)v!q+H^ub<seeD$83Tzt~y>pX|+D<m)zQ9U%y8y{TkG0ZjrDaf$`2d;ZeQL~p<ftSE%-ydqd`LD)O{)Ya=Yi~M8Oi+}M1>37DK|>ff0Qkpn^_eoK<?#Hi&f^?Rn%Sz"
        b"U<KA94IMXwcZI!j^ZkEZG?L|!B=Ldw>TW1*LI`l*^?(Gk%eh1*GcRoGv^*@$88tUYcyKpGqW(f*>%x|Y-8s_qUwjuUk?bZj6z$Esll15X(l^X_l5QobZFDjdTDLpGjxY~5ePO6#AgM%lF|qUH$zC0+HHxD&CeRBp8dlyjSosE5lu$g@&IU~t6AZZXY|#fFA1D=+$|J_I_`he$Ek_^ah^&8S>e}v4X1s1h_5>>_<f*Dl2t-x2eWVpPBuLDrRQ;132@z_PExHI6^%MqG{JT%*3@?wbtDIeRmu|lUV|u(I9k@K#hk#E<Soad91<7Vz%%5j2z~?qdu2}6hI@oz4AQ&2lks#$fyJIT$;<b%+u2CRUz~nRzR>HKQX+cjwSW=LC^Y@5-+n1LPHj_VE*$nOw9w|YGR``UJ12iSw"
        b"-%CmH{L!Pz#l>RncI4Qnujrl<_h1-U)q;6Jc|p$DhOX77nDJ=5oK&<LPr*jv=+vR%Izv@^Tp))wSBL6n;T`f*BDDP&>zX=b5zSB;V&!?VRXx3=H!mSo$?y}^B8p1S?|<uOY@k+%6b}xr-Gi_u?Z{mpa@X%X?OMgh<mXjday9LI+g!_!KZNP8T8TxFquzjh2TFTm3^exJYem1lE|wbEBn)N)U2)7?1+u)&h^a1?&k)7c3R$id^}s@pf#!X-tRRf;GlbXEi+2Qns8Ejr5;e&bOY_4(1eV4ck*lp^W5X@<S<)T3u2V>!lC25u1BoQ_cQTt@n8<8&=gL3SdGUOxHMmR*I3oHZH<wEfA(cOFgHXgLIu#GPY^t-x4Qya^lN#+U=BwGAAn9Lq7z%m6oeA0%>-u0PI90V}mz}}3"
        b"SXmw8Nhg6jg;s*N?<dR~IOZ3DJlL3KhLvI83XuXn5*e{ZmMJsXg=9~8Y!~+jVjr6RlK|AnXeLA9Lb;fNkadnrw*Qltn@%~^eFLkD_sCLo7@T=$*&(as%oVW3Oj`-XjW;CdJIgXYU}ni6)Dk0lmq5#ew;qU+0fLFW(sfU-M2(MRgVsA3cv9BgxabP{LI6LGuFm#1AEH&L-6}>}Y?<IKUB0JqROtJ(ULHq~M`VA~SmGs9aRt8ocu^%8rq$=PuOUhU71egcn|k!JO=d5n`*b&0c(;(VR-l>>5^gK^#ext+w_mnpRTpG4O3<KRByK|HQAw|7c2*rpLE#H@z1CW#nb4V7-#J-m4}tdl#s@7DYVGg*JZaDUG|MEX=TnAL5ykrf2nbgCJD9SZym0m`bmIL*kGd*uf^!~f2ce#n"
        b"AuT8-nYj$%kKBL5P5)a`*QsQH5)?q9jo37lDys6xAjVGSy8N%<zlXXg?y+srE<~phQ~Z+@VeWu0fOmy<zsXSybXDKD6=DJP9|M9bu3cRUJ*;2Gy#dQjUzkFTLotk3Wk!?c1<$aJ;0YxS#|_ZX=<~XAAtUVL>=<x|>M?rxh|*iSp%nkMM^@Tn1sEZ|(s@;rN4#E{k12PLuoKQ=jkKFZQ{k`O6LA}w2T?@|5Hdc(EvYjIE)3qHSRODvG!Ey`Z6wjB*%e`Szit?$SqvA&j4e5)_Et$cuw^k(&~zys<yp{z3SM+dLY|0#1;b*WmFV#Dy(q?oamb(Lj4&d0fEB9ZFvhI{iwGP<HerR}4=Lf4tQqS6TeqCi3s&~~Wj(gJKzB_Z^V-;R$n#EX`3_PqrzCBs+J_LCYqd7<O*n$2"
        b"!o;uPOmxB4?ik#gzo{pv(^W{8u_>5-4c1T8t{Cg>u~o~2rrfby^)_F8u~>KQ23H(zq5Su_vd$Ya_pW^8hmJddpTR5wJRh)GnfQ!&{jS!|t`A%Er&!EIrC^gc;{&P$MvyagY6aZRFFWrat7~aiFq)gaD2OKr>Ugp%v+W0;%S(Qldk4Wqd8v^SF5RpVj6V!Epoh1A|8F2eMxY}!czqO+&LZQMdJ{hQ@jOs^{jZGywDg28wBbgKT>u58fT?$8x5kIz+@Z5*xUBEc&U-P#k||}ZqwpU6P7<Ur%9+Hy{P1nNd-#7?r|o&-6!Qc+_^hDeM~S%nLzVIazsjKX9NGG}F#L<q<-d*wPz68TAwGAE+>`=~kfjdHwYGzz(kQHMBA<*h6}=Cp+}9nMH_0jl#+e?a<HEv@LpHO2b6#QT"
        b"?#(3Xj%8qeGnmFjAm1&0w@WiWx961aiuExgI{rm4{RMQyt(hEry@Wrd-@cvnxfO%j#dMv_qTsWdFeMuDWh@Lkz-09aQC<cR#($Hpp4@JUlEH>4ZB?b5inQ5#@)T`u!OjW9c3`t>4CJ`QRh|QW@l2W8!Ro4m`?&CBMnlrh7%X_Ex-AFlkFsDd8RgtzDaf|T!f{_e8ie(%BIUs!SWvKjBHEM9r$B9NuHJaTQA1sO2=~vR!RmJ}n<I`IC-fI&YcU=ohh%x4wRL`A99I7|Renoq!iq?+)ZGgn)<}04%amq%dW4tsYV8w&gsiEF4!N%9)2`(HrogK#&=4u&r&CHsAWl0dVZ#bqUVevDz6&bFpDoZ@byBC#oc!IJb2MSNs@QYw_gX~$-%49c^+|WI>enge6)U+t6>fHjNCk41"
        b"JCQy7(Dpkj_uoD0tv;gXyBSN*a2T3$a2Q;()ncX>P!B6T#`iMGuid2-z=@q(*vepx0jtHDh~70tsd4Ol>pP&Ylk}z&yzFO7ymkY4wM5EcIR?xo7#_4hkyX%|lHn&-ORY45rbR!{W2+D^-4q3#w?t(oZWsy?A~lxrRSD(Xf@DNp$e8a-rxZ31-re7^fjZqfZxlV^*<fzI@}eOcln^FF&(fNhU4oZU2pGKo*V?dH2Q@%iv+mK;D1uQ+NoQMp*{kmv82a@@4miUSl|T8c`AB}ef_&22&!qoy=;>tJH5jTZe~z(UPrmf|ja;)}%fTtz2I|jrGPggqHPb~|hyW-<e4z1%3SEcLiGOcsHa-as0h8W{z_nhB^A)OK0EO-hmv<957&3y`)h)Pi=JTk+FhaW8Yc2T+o~Sh}jho(l"
        b"s5v#jG4BhxW9<|(NObWq7%&2r%B=nVyf}8aa=P_a_SnRVy|_}05ZD$hct$vR&uBcD*!3bY0UZD5lr3D^aEnHXmxIpeo=4!Yv|eG9$scJm<qjnaK5n4OA`@rIu^U>ko3s8RS6OpvJ95+(7MyEt)D!n)Iu`A&0#r5vCEOASI1}|I=dm_XQJrfqRJ|DH$Ymbd%fv0bxW9kH1XBT<b_>P%af3+2Qhipj$|Q)St)1*Op}>2U=bYkhmpdQr*|sd(QUO!W)=%tyqmft$3fD3Q9glgYqtDZS)91Q-9aTa~jJ<yeeBn~TEv&32ZUEXm>1n?BKdv&`W(}?8nkvQ8L>nd*s2;q7Xg8tRoL|M~)DMg$5E&-Jk1lFdfC6A%9d9oMAT~dZb2)1o<W{KDrNg95<On@mKtsw3L6ct}+mj+&"
        b"(Vo}9z;1T^%#xU6V}fFvqkA~uB^XfH%zDw<`FPG#N{rjHUk2|#a9d?h9?&&TSl-|V*d~h(%4W^=sGv~x{_}f9;}j7t@VzeVDQP4Ii*S-Fk+rEXGYE*`pKKWox|L_OrS6@$8@&Yxo~dK(pMTwXAzz44Tk|wcSvl7Q4*_#2+hkuGDQIu1SYTqYJuJr!=tIwuI6HkXublf6N55G=A?rE%m!9BOZNl3pGLV{qh>&>ItjY5zB=Me{h7RZ5a$&*EjDD|Zyl1ypdchEO^Z*FjD{0==Y?Gk}I(VXHwsV9{`8`HCWuoPj3jvUOyai>axpXkxtu|E-^{z2HEqb#dR+gDp&q@Qg0NQ;O$*G*V{iE*^l4r0uD<!&lu4G5nz{bf04F%Q(E0vGh*|fzoPpEG|EShK2DXw+<v0W!;8a1Gz"
        b"U%dm#D~tyOKA_2x!c+t#RXo=J)-K4JjG)hYzoFP}TrirbT$8kgAb5iR>JltMaba~sl?P^kXZ2o*fi!1&JKBx|*$5izsDVvsJkZQIk?&2w5B=P3R!|$-j3%tsc8G4jf%n1AZQceeQFM;}Kf<go_sJgpr!q(U<c=pez0BePKEZ#Io955`t~#&!Ll4^EaiM);qhf@nSWGX}AV93WP4Fr|at@$70{(yD<T1L#T_{`@8VX3a)MPhTyM-_%TbrnQa8Q)CdydPw59sM!ZK5^lJk7ofjV;ro`Ai>)Q@?T?FgVH=jzLOt2eP(VEB$+M5;+WGEhqQHtdL8F`OR|zbEiA^lW`iyZG1vs0a}Dqg2X3vJ~CBWqDhN2+sX*s+n)iOsP8>smX6-<?3L|haI3oIfxSn|M(SeTc6;HvWXwa_"
        b"5$KT|<g*)Im9AH%ZeXLX<Rr)}4>@eR=?j8}t!+H(<)EM-8X+Rbm?M&z<isT0s}s_n|Jqow`wqoQd?r*Br!TnVLB<Pyt!XQWUG9J$%D-#weK~KNq=A>?xavQtz0{6U)_#dTyWer;ZzTxta~(cUCtC7B$QBIuhEtH`nxzZ0=~j~R*z`X9vhO?t^4ms(kR2u0wNyC$g`}3k+g!exF-78){bPdV&9e|<c5b*%L<zBfshro|FS(rYVFeZ*;4+W&uKCmMD<T#u<K#RXx=&pQWo{Z8@;p>TDl&Ml{@ZJ20Kn4ly2rqX0?|Al30nuzU;BX?5J8+Tv!x>T;}wtm8NGwfU@=+aS>AfSa_bf<Nl&&scuLu<e!kor*O<yxaWj;?c_fRodmiGjkEhmooGj&F$40%ykyJ6AbX!j<CS`%W"
        b"iy8_4pS%e}D8aUiOp0`uGblm1Wydk5Y~dLn51>ONC_4Q<iG=p}HjKTG)X@n)&hjuBp0xSm_#HJhYKiyRW4B@DtS)#v1#{nhHPIGaD=_(?y~n<b`KW$So)p>bc25H4IRqez%N>O<K1ni!-ygnIdp!-^r&WiVa~}QY{Dt}W6#oac)k^L8OFU6@j_9&hNssa$b5Ci#bs2UMba>58ysR>+Wqkj7An-KGQ7Mb5``6sx^y!OI0C$EV1Xp=?fw^9xxHoi+=fEiiELT~ui~g^#TzMInX_2RorgsjIHed~NP&?iu;6P45mLB*Q?r1bkG&D7s9c=-5$4H&v^u83Kr1an^r$ZN~E`q`%h8iI^`vuNM<7Yj)*{KyJ4k+-GI#xGRLgf5uUzL2fG+NGth4y(jz|zENuC^%4NfdHk`=0Ap"
        b"#fRHgqmB#m2g|XO%wi3MZ5w;F11y@U4+tntFUH4=Y8q8{pf&8*CdrUXF93NSp;UpZ?Qy%Avz1!p`NjTs#67u?kZk%|uXpuXI7|yQgydMP<CxNKu6}|;8hjnKW@A4|V)O?#it{FH_#I|}650%=w>_-?NPMk$$A$tpab|Cf$chhSo}e29R?7N#wS$_8lj_y_Wzir_cX$nVD_yTdBHek96c^6zZ(_?N`YQR%ZSNi+KY*M@zJM3XpZaoZk+3;k3Zz4M!>fBPvNQ&X$v2V_6bue7MYep1acutpTM%jK(MdqSGYcD^h1|^wliGbdg7OZ1w%wV7t5>DhCp>}(3e?rROy_xf4rPs7_=Z^ulli4~eP(TjfEQ;Fly`KBwJa2qX%a)Vl5RxXSb>a*2;{eJU|$JO05mCEOT3&KD0#f`"
        b"`>FijT2REOZq50^TwyiNsR`s=1tsRQ{DpP%9AqM#mumu7tXA%~_C^6*>F#h>+%vKI$#rw8d-EOlA*d-BhkW*c@e`?D8&e{%GU7|ehcULi8Mh=mngzWo`%;jgL!O&w5L+TzAyC_pbfkADR$i~nPIF}`LL&g-1Y9?ZjpXHh`j5oJh<SmMf<?9iS@l#9ZOeI*;IQm-+`hOl*`~g<NO2#2vVULiiu2EerdLqFkqEF`aas}427Ri{sb#|iiCeX)Z_ni~yKF~z*L1n$s1Ux;nQ$8fDqU4h6iS?Tk(&rkTUbtD@EksLn$$4JX!PzHm8zhfSKklqh!?DG;*m3t>)_$ivdRflo~EYS>_8S{Xj}_d^hf<@AEY6Xexq1M*2w$Oa?k&91+;v3Q$ZKqL444C!4Pim`hM;Err0NqxlVnt"
        b"%B&APs7@97bYrgMykN2|Sq-hH)N8Fpp5?snu27H!V809vN>KNaHhHR7h<lz|)Yzm(#<CgaS%2WMLC<EkF0B}uhWN|w+i$r&g*YMvaVwz<ef#}$rr0E0<6W^O2Vjml7JJqCu`#`p$FuUK4>M;bGK9w^G{9BvCo%{tG<D_Ggbmk22Pnv8pnGmfk$WVgZ{VaJ>vf7Em;|)duX|~=yq(4jGn(G#b@Cx5Af|5LIb}_j*&-`r5wJkNYVgb?mi}kUP*1|}%;SWK8O<v63rzoPiLQ1mS~Vlt!z<T1QjxCM$~JRMa<o9V=qRu*);Z#xb#&Fi0XYK7ybofLC&-ggK?uvFvlX}(lgoT1GgmQ=aM|?!Jay$rimF-eSz~F#Rqy8)Eq{Vsac`wNWW+9Fdriwuja(wt-sPl<ALg^(#11pQ"
        b"#vLs^>!EzbPaL!h<gOTVHW64JB#0DhORX4ty5zpS*mr03ep#RHo#1alg9=Yx(jmQN;5+Dx<W)>`5}C7uT%Hk5HK~U+9IOl^4DQv@9e=fva(t@thmJiE5pY-Bb`J+4T?48x5G4=x(e7X>a}+@Mt5attFe&j6b=JJpX}l^FWyXX|tIpc+K|(s0l$kJv`~IismtRpn7iz{75*o2=`OnF&DDYhK#^CuOOTryvy;%JqkW<nR%Ba32KiS8cY+04Mmo(sT@T&1Xd|;rMluuWW5t$dYA~#MZ{D?toI<M`fdOat7KKDT)8CTU2pfCNYnkh870XwWe&*$rMC=1RUywc~UkBHcfo|~O?I*cu<rPrx}wp^%P^(u3H2*L#}^mD`)B?n&{8Sftrc)-q3n3281lh5h>gZv_!eW_M;v?p)I"
        b"rxYbs3jx|kS`WaeE|y)@8+znd2?26ap4FQ21N5lz<XvT_seI(ed}SJEc%y1ssTr#*+QJWeZT?*j7MK?I^7Kcg^6|%=iTeh9H(~`-x}qYlykP$q?$vjVG6u@=14FFOEtafV?ZIrk$A+Z?J_$1k{Y|XBA76>g23C^(naEpC)=$;3-Fv8pcp|FN))Zb)3VOLayKmy&b7|5*14eV3+t3?fxI0yVuB!;RBYGY=w_`vY&Qp*Vvi^wW!R(ud&;qZ8Dz>xu(tiX3<xHGi$t>-@?I@mVlS29($cfY$rU2TACp?lk2XC<R9p@p1bk)itJQ0?)tx?^_c|PMKQ}%Kk)nQ9n?jUNaizVeHmq0B?MjE-vg2GNm?0hw_gO$cSX{<+)hlpj>>Q|7@x*q;OB%48Kx_>v=tkXpAG(P50_tdO^"
        b">n{0>6rqQP{gI`qskNU!Ea3l!o5ONGm7F{U6lWf`RMgezrXsV)lo%Q&3gRqUVM67gfv+F5XN3!adYe^B2}Q}g1%(*rS{5n`TvzmxD;WwLWLQ;*KNhe?$z9QMM{_JCKw_bHQO$B8;W;+Rlu3Yw6Wh0)c;P366STo10EJZVGu^$8*YytLNNr(F-m4B&_~nrhv(}85Cu`E0w6Db<S<jsRfu!jNsUc%Ad;8>wn`%pLh8#_q!;yxnR=1OayTzO=d@^q=4;N+-Ot)ddWe#;wz(Myul7}sCou7iO4Tc)p&xE(Ef9rex-5^ayZdL{*Gw1^ddW*tVFXn8Jch0pf2n|gtMH`FSL5B#L8C@NuP8f}PgcpN|RZ!KP-0Tp}r=+c~lsIxg9OF4w$p+PAo(U@D+rZApkx@~*el{ZDTP5w8"
        b"6sdsC=urvcE^_NQqwJxXO=jK$Pgca<z`AH`e8g75q}Hr@LC~*235eVf4a#fo^|L=6w)uUIj3J5ZNe?tX@<fl5z>NLKaDZw#l{NxbDWYgw4jG?^g7{Kcqot@=Q*)#tP~Rqv;o$&aO)7aFrWY<IG-I6Q<&Mbkv9p@iS=rRj4q};2lXhi6QhpY^4|JA@6~wlefZ^m>L93+<K?E)CAbY^gXFd)bA)Br|;;2|4Mk9GuT2^>fTib2JB73RFCngnZyC-<(h5y|@!ET#{nU1CUL#2Z?E(KJqR3mKZ>N!qCCl%CKdFlKm0)b9DkSIs98_rZ|{H05nSeb$&>-|u2R8O`7xr@uUVz7E2L)IW}zfF7N2lX5Jk&H$%WMARFF;-+S3Inlxb#vZtTZzGKyhUAfN{DTTq=QuXn&`eupiDK;"
        b"yI5cSVKt43Ne*OgN+i{kPS#YM-WW#W+C6s|=j6*c5j1Ty7Q%w1s%dhz;eRC{X&5fmjL|ObM)1OepU5y%;Iw!(H9=_RNAVeQYVGro0NZ(lpY$#FV$iZrQav_FkTPwP=x!+@LcpCO(W6N;lKN=0@Zqt0UE_Z>E>&uI*?#3v<H8Hz|CmHMF-(r$FUf#OmK@sWw8zC5m79Q=%_Jvkg5cSnF-zn&+R?RPg)Cp>Jd*Q2OeG%^Xq9iL*i~(&GjwUvM#z?z<t`ZCVc2hotpe2@X{Dh4g(}=WkS*>e2NmGU^C%sK<=AC<Y3^Wp{yHN8?#%FDEeZFvAE{hR(zbZLnrIu5M5Lh@+|ns@i1cnM8az*GDJM`9;yr!$bL%_Skf^o1%KG=%G)`Hedw6uu6rvO}*o<u)i7NE`-Mm-5w_kt`"
        b"cBy`{n-Wb)v{DOsvu!qt6&25&dSyGdoW!({z=t+Dv%ZS4(tJ>cPMxg#8x6I%i8~ZH@_&+<#!_m@3^&loX3rU#kTVGd^QP!C%f+}4W_8o+EVJ4x-)80$E^N1?8S*x1S<pT*H(4`Ttm)mVC{%W*0gpvMtXtJLS7=$kQh<ZRt~TRf8q`Z%d0yNs;8d(%@e>jZMh0Usl*8?+miKMFs>pu~A<tlI@#r2nvUW>a_(P`a(VXO}t|_V9JClS4JeYnbU3Zu8O0rdL!o`p=LL&#Ei7#4+PFD{R%C`d($*f{|JYL^&l9h~0?;R+GJ)9mM{M@^Pq29^)xfK3f-LM4Gq#hHy;Fe?qW{Wk$v*m+aBbISgIjSIf8hrfUX6clvMDfSjBg)On=b4I60Df;U2E~U<s>McyibVso2A{H4dc(uR"
        b"@2=H8<uGWB$zdIIJ=dfTcz^*ttXAJa=UK@(ozol%{G9XwrFesevK-t%O9-j#im%Fc7uh{tTtw~`dt}xMpF7`ArseU(KpUOJg~no+N~lsRVak4}`p7O!RP(?$f94JJGOV|eV0!#kpIh%9*NX6VN<JB)(3V{9nRipM);!32J-n2C@BUe<s%-xSXua#+j`E_t-N(A~Uhta?HJXwhhx?Nu{FxS!IfA?GYs8%jbw6HYO#H|^^Cq9=*JB0EiBm~1hbT;m#DTHU#SUNAWt#j2{N>nJc+DV@LuO0mQp1gpgZ2VRK@n8>hJ_O=qqZp}rl8L*m5JP0PB(&#1zEKsy`hs;eBz9O%D*hhZ3re=G%V19;iDp9R`V_eXvK*pFco&TvIy0!KNPiEl7?1PHQ$i(JoQllL-7uQ{w8o%b`+>O"
        b"d0H6}@t4OWjCnPG{F`sw8IR3D6Kl&;w}*lN(LKMPtw$()e`L~DRlR9jWBynumgvpaOjyUWI^EJDDJf4B72QGAkI7n|JUmLU=Vmx@`T_2Rar$K4b2dJk&t;&0abntkj$+I0HA$Jn)RXtjIYJN6Fz_n^yG=+(3SQBxEmf7{xAw8Rws?$itQV8w7Zr(_uJ5|g96<Vio*!WwDCNYPss?9^^tOF=NXqqBGAs2aYQ(2LR31L`V@2dfxBfTv9<Ik-K7?0dOkeF$6ApMvsSF|I69kFz&kyl>fnqpE3NYLO3|33Bt_(f-Y8o33Ocy-UWp?VRA&x)2ASrAXQ<b#?P7B3Or$V?7Hd;{)u)qJ(Y=-Ioega$If!?7zE&O&QV)JIakROi&FoQ}Ge-Tph11q%f$CbS0xsC~ijf@m$4459;"
        b"!b#n94Vo6*q_SP7<M<afZUuS2rgJm@u~c%zlWR)?6C+jEeLyVX8C9F0cZ1Xsz_1!>Urk|IW@dfvHcU~!1I0bF^3pq9xYc9TP4;zj;;tS|Wz0K>TETW(6@-bNQ*(egH^MI|mRluzpZVuV()|OelSHenYxx0+j7cfXGr&p;c<<JCMah@RKWp5FB@~nN3!9m)?gPXgt}29PC-1bF_lM@O%#9(Sh8nM>D>uV})aLOi1~g~w{f4vSnFyeLv2KD5(*hZPsds$}PG9bUedckQFi|;C8e5-miCG~x%}jCGlFv9xZ)}v|tA3sIy|}I5qA+qKIj+ThrHGf?X9>uB*jn@2#o<5jk`AW2zbM+btxi&8d5BoXH(8RkhVfVNepMfI301!t5NOe;2h5mkwyO7168CVhO}q9=nwi3J$&2vP"
        b"G0;qVX7;+RJhvJgeeLWQAIeVgbZY7Cq8`10R;&gH$af)8am&Z9vIxX7a!mj-9ISx|@l*Qjwu9$<Cvx3$;elVSe5mPB00ge-SP6jaus##MD|p~L$=laNCdwJJz3SOlo7rU8CddC63-ro%GGh50p39EORID;9E*&{9e|@T~?pXxX#R^875@g&Sf_akIlNxWdm&_&XEQvl98n8vqpcUwa)$PZuuktd>aC1MwP$-Idr-*k!@8e~0p_bXd{6dJcT;&(Pth?D260d$Yk!wAI;6Gz|&a0@JeZxpmDVQ`)Yqn(EefYSFmY%3Hcp#Oqpx$iUcs)6q=?%dqvL*2JF=HWIy-pqCiVmBKjB`jJ6x1j3XCTP%ItudWUH~SL6Oi_Zh0s>&dslOP3~I5oQrvRgFm=~i#l$9Sn&eh(!FnaD"
        b"y>Ozz>+nUX@cd*=iBw`-OqiO?oU)Rb+5+|x__tuFOQ)}U=oVF?=11^*YJMPxa%o2Az}<m3FieCP@<W;L2sAeY3v7NBaF7qo9Zat5vm#-+KP3w?yd>|-M<GVt{@nFi!=U5CK)jL+VeHD!dowE5w|~8!*<%E4F_F=Tg{_zl!!%Bvv{BYb)`dLQqt0>_;J*%&1)!-66nbb435p)fA*y=ylrU%U6!{O<Jtebnym^rj8j1&x5u}OK*lYdX!yv8O@QdSDFv5QC3-Ame><*pTVCU|#O^=tsdXXke?F*d2|HEWa$WD|I2h7;(77|D+etKxj%^SX-C6GxjFf-xV-~4=iZpE|stFYRxw*=2B6-yWGIDt-*++BNgHF!Z9#$K@ec~B_=m)bu)ci$vQvv7bdsQrC}0D}_?XO3n~+@wbQ"
        b"_ZjMGKU+7|u}uXAD3DygiCKTI7C+X%`i9ZJ1`*fmp`knifz*Q)Ls!aTpy^wTVAM(gBEk#%5JP%>MIn`OOY}mF<RD+s;4tCJNh?U|I#Mv~4MwUi;NiI(z!Iq(Hosmo)Xk8KX%=mn%+fk%(U0Ia)fwc(>H5mKB7LJ_fWj2?k;UCa!#Yd)2)32Y!GF34un6czguA;E+CL^6?1c*x(t>F2RqM!H{d08@GL7b$z68Wy-htffpU@O9WHI?q=VMi=Z3Yuagqa%CS6a1FcHXCQRq4>Cy#d}m{vdA0qJI7dmkL${kqo3f5b1>$ka;RLWBxWv<x@sK#!o+=VKn!eQ&{TWZhU4XfJ{6i%qG$~w=<M%E8`=F3+edo(xp-g0uJ}?<HIHcoP0|>H?5I#P)_j;Ny4G^DX&HdM$2&@LwQ#7"
        b"Cpvm}lwtNKIZt~*x@D(`DC+M}bWl{6!<I;YIzaiOF^Y6mNf$}aXoOm&{2W{;{{u_a6}keM&*yr^_6ZPE1(J4v@QJ*C?x+0shynA-?kqDqW5K*smGeOl$KUO!!@Bp5&NbmKa1{R|OJ&+)di1e+$t>T0t1*LgTlZ6;+&dy_F7Dz23oSB#CI;ydbrJrTUKRm#w&>iK1~~F=Ee+&}3-u#O)maDZqn3-<qyFytA!;f%409}mP0ccl&NE1La0>|E(vChvx>;%D4gM5@w<Bqj^~E+>v|B!+BjLedMDkZ#J{rNi=o#H_BtSG6XJ1n1qJ@<g&!Z`-+f7VyjRp9vKS^<{;z2d-Q&VRm6cyAW#(EEjzWb33`tnlrRbAyCII$O%JhQz)md7sCN(7}Y-I~D0s2p^Xv#`f&MknsbFvc@4"
        b"ZlvcbOO&;9E1H>rfOVrh__9Q#<{=3#^58M)Icp~f_I0&0UZ+YcD9sJuqGgAI!WjC%oK!<dHLf2DKm&6ZGI~ohzmVYjZH;F06anl+Ea93rj5R++&b{G6+VY79vZ1k|_SewzVtgn{oNA(EedS~6H=owMOt3r@Jbwlx-ea*I3!KuMAMK^d%H4A@O>7$F=PbENk(piY{z|vrxT(Vo@`k|WlgsxiWU=DnrDiDWfp=Jyf0?@Cu|_VD*OZ6s`bAvvT!u=aM3u_5*>E!?FT$)p?&tuve)3mnn;Kz*o3XVlr|3giAn)R(pIyINIy;nBB;(W5f(xn!(nU<a%Iqd6zNt!%7od<|s`!9+Ozo2ne*woVBwrAfs1JI-gs8B!oiwBPuYDLM9hdL`f&aXxvB;cF%<fl3T$lj<+7=TPJUQ4q"
        b"+DTkJ3tl{Nx)^Gp(tG%GlyU1}Z0Ffj`r7jaQj2!Wd`G^9R^i$~5R}-<e*x^Rp@9k?dArGf?YBZEJQgYEs2uT3yQcgq0@J(kV+bAhsf6TqbK|;?z3ENFihVSw9x_ID-?tT29lY7#PO8vn7TTwC?CYwFR}Cb=X*ko2JlSCPKsH%hu>vK&c&Z;CwWR^W3Try0_2aEz)5=l|Jk7V<ws314jZb&G$UBsf>FbJajDeqLVRKBK-pS$9QB3gzcg9-yow16IlR+D`g<O-=nF$HzfZb88DApPQM{JcLAA95Apphjk<6Q78#M3gu?&XNZw;O=Ovf_bNH+V#|E!mNS0qX$IDy7fM&=hg$rOURV+tA(zdr>KtpXgZ#z%h|2Qs0_E9Csh&NM+XQt=svGBPwL7t%JS@(QjqyVD?1dM~34k"
        b"Egi1_gCpBIZ?%TmkZ>3ebSgDzUdE)bB|w*<M8Py&TfBM%WMr~XW3!O;<GKhD*b1Z3yrOha#ZOGv%&@&G%Ap@*=GlpLKWa{#2Zhx+QiTrb&B_cO&Je381PQNc)fBf`@qa)uBmg>wh=rm>mk-GR<UcPk#iO3x_GjfGV~8g#Uq%>YJ%Mal1*Mc$%F<|*wX|4^^6w?y!)6`jkQE;Pe;?_GL78K$N+ME?4ye1|`p)>(=KO)$_jnH=THBE9^lUnm^RXS5K-^<qI8Jgw-R@!A+@7g|U^ue6#w3`}x3*o$9=Er`7#x_z77B@F=^UXD&~K9?LOXx-p8(cK*NK@w_<*@e=xy{CCAjF*4xVxPjW55B4Aot70=a$I9O5_tw)PJ8L4H@5fm)Sx`8Jlg90tCQ(h;nQl{Yk!g!}rx@a;CC"
        b"7q}vu7)%Iu>CD4p)_R&L>vDKf{f&u@!@w=`43m&-KM>zwuE#^U6?y&W`!;5E6DwP%fJ3^aa7Vb+Dd^iqslT)~`3rEBK=lqne4A$U6^41jg0n@vm%I6jX%{Q&YtT#Y!Zx+ww0dU>yX>^sH7NVPyQ3zH$-~v>&zf@zjz~@L$KFaxWFvQ+?ikiETq%H>^g}XL2!6^u?ccknXTc~LcA@Cs*OV(^ryUCg(IErd3Fo{c{R4RNqr<j6OClCNL3A!UO{WE3)MiWBI5f7Svi}4+Psb^(ln|rEp%3~IY^5CsyW=tRauQ)*4)*K~>C02ES0w1Mcc&swOqorD6#Td8@g{+K7K65G-*n$|@l21oN;e5m@%#~hS|@vav_0^^K9_Ye1}LnMqh}#6DZOdn>KtncfXS*eRRf7#xPFIQBH3TP"
        b"t52vQ$<UTI1TuGW`7>@&_u;~mL>nd6lmvv+WgkNMC{hV4c?LL6-CD5ugZRCKX*}dzO%|!u)+(XF`j|omZOfoHYc*Y{3nOqI4geJYA-=TRiWM!-&BiV5wzqJ!Hxlr<OE+GeS(*;XvFrE6iXjEebRBx#@2A$uYhIFaK|~!*3^3|*5`^o>4P;Robd@DP!*Bo(grFU8%&u#7m?p3q9fs%o`1kQZ*f?hp3Y0&|be?tXCv!e%>8(*7PeaEdJ9_>JlbGf#%E`7yCZHMWa$)`V4B~T!plnha$t>Vq^!~{vuBG<y!%|rr=pb_GXld>0a{1AL^&4QwoE4a0K252dwk{@XT2jkY>FN{mVW*zWTdLF|K(Xm>)e(XUq$}Z8n1<|m{rh2?GAUghwkfp+^u#ON$9XhkDwT4~;J2<x^VKBC"
        b"00-?5zS5su6HmZcJKKp%`XBYc32EIZ>~IYpRAK#4T-5V1Vkqx!kQhY*zfMJE@KTr}29_Hz{9EEw_}o|Sz(SJm$T+%3Qk`uDG5@$QeE}~3gUNO<{~Y&qUFlJ0mW>@^zjJv2ma>>$nmhnVikhPkcm?aq*O5);h9PUddmzPX6^~ZOL1D)JJ5;Ixo)kv%hddTO_^)Q_Vo$HjlUdrxAo=?1^RB_%fBhG2avN$ECIc#k%Vvch_FKSxKn!VqfHXV?Oj@40Tf7l~9`R0{Ww*E)^n_gNv4bq0CHc(a1&>k@{~=bS5!y(y?F<&T8<Wx$DP%{G%RXi@G+S|)M&1kPi~9}~q9D*9_ch*~V;MDXH&{4D%_I3-ZQ<c&(b0MA2iZz0r|;W6*+V5!^s1})NTaSTPXH&cj<#vu=@a$oqppBz"
        b"KI*DuIaynFo>Y3^U(_*LrAx~qK!tu%=Lrg=aYMKD8#$CyZoF2ky`OlJJH{Q|*lLom+pO(&R2mMPB^xnvW&LqgR%@KRsVc9=_6Z?()GO*NJR#N-s-B$$%dC&KZ#M<bFc`yuIYMJvJ+B4&UA1LD*CY=s5erj->VfoE6WF+@o}dDl^+ocAM^gJjSQ%K^3H(F@t?=5I7yMLKY@R*Sm7$>*ya9GGJ%mpTC53jcik%e~O;n}@Lck<%fwE{ToT?5F8%l^LFLUV7wGJhWbGNMeJwZkGAa*tJA!@aZRf$omV1FD2wbJ0{&@db#3L?y=15wktb6Xl1Xm^%F=7P(2V2L0mh(Xp<3*e!!SN);<|9d7B@6U{*Ua-76LpG^aE&*@!&nxf<=N3m&da2whN-2gRC3Kij4pD+a0|&bY0Z`y1"
        b"&lX)~QVJQvmF7M?$d>&J(YTp+51+qXsANAYF=mB|Vr|nCm9wtSFI2rhGNIIe9ObzTk<#JSb(+&2%k$e*W^xd4Wnc|_#bJXX;D>ugutyS_Y~nunid~xnmfy~kbBFd$J*@ypbUF-SQmANd;3q<r9qN^^0VP$~t1htht=&54F>$X#MUeM|xUC87UERCgA_7wf=bY2>Ff+nidvu7*@OfDptf|v=?$@@<F2NOV%|HPBULfA8H+Nr8XBZvL+i32#jA%vE=Quo$ThCoEY6V2ls4yq5=?J;e)$S)*;tEeY=S&ZTPBhK6h1(U}&>81$Yp-Rjr3KoxhLRASZ<j*&{!U@0ZmN25NVESCF;^29E$N$L-M1&xAWDd8wF~}k_;m2>P(PPp=_9dw1cl$0de_cj<pt=UuZu(5kp)EBX!&|Q"
        b"faSt){sMR70Cm4JHcGCvYp;xpU5#kMAu(cyd&qB`RScPbN6p_R$({g=m!p-9j7iMI)$6qmE!9Qx-BF8OjsgJrU@9kQ#gHGC5f|K@|H#rhnD0jTyvhOtW<in&Hyw5?($jbK`*M&oF0L02a_Y6C801!&jUPn3cZhLL<MFx8QWX4i%fry6+|y%L573-<cDU~cLz4*WMhyCBHo7h8$42)n#mL9k*U$DurT6pN6_~XJ-#EAYc>L0&B=8mI-qI4@wm9Cq5IaiO=%G%`acHddu#z+t1ye!*FWS;|={#2U6urf@&^Olp#JWr9-2X}|bSYi#IcwDg-B$U|uO^e^1u&^k>0k#D&P?6qV(Yg24iTbIJa-#Y2&)mKP|Oxe8YE!2%&2p*c<Arc_p)Q7OseJel(szk??3gDK)ax#3qQ*2"
        b"=c7Yl2#rRpZdnz)WajYXvpY7LVRsA=)2jC@WA&P|G7!X-!%M<B9@LxTNVc6u@zd~?M`)ei#a88uK8mdgKU<N>jDz77cwW#ss9|GEg~Xe?ko<W^F;J9YE_9%p=(<iNP}-5e12nMOy6n}w;RU_vw8~5=)4@3xjgOj)gfQ#EGWJckcY|@?^D~;O55BYpx`Dw*Oc{ZXGYciG^zw6T(wV*ni5TaWPfaocxrLJ<cLo1>SNX-A#4y;+39}IFSA9lIX?BOzRKT-!1V9%63UkUKcG(uB&;8q_(sHUI-bT7sW{wzlB7l94lBm(VwcWPhA<7=hvz|ai(&iLgi)(64w{0P!1Wiv9dj}{{H>zDzI>F8rtSrp#<~fALauZ#wq=Dtt<b!eX8t!I7A$k}qej5?1!ER^hkxtgQQ&Z*^cC2fV"
        b"tb{?Q@W3QZ47x!A%D@i7cMmoxvyWf{wR+GgauPBW3*KETj3>&{?=T{P@Zrs&A()ocM&%edYnLeov5UJIQX9UOsY7A>^m?q3^aX5I21f<>pTUex7FSUV7SW#(-QV4UzMk40bkSMdzcoFv>z9;p!Dc8$;ek@6Tw{7}c-_No`$lqxfiXTgdeyQLxc5hMu2qi#B%0Svu5c8E9fRDxS=iZ<#KWiVsg9n^CfteKRuY^O&j5eO29yM8svf?Ar>NzCf1y+9^e+-e??ArqmM}ODxUPfB7AfJJ3K%+5zKq%-M!sM|{#a<>A1NNX;Ff9~zNbAyL%K*6YlwZKO4v3K+9jVQZNTstS68N`h<Pt#ao2QQ1F$(M)7cSIn}TK@Zv_N9xO|H1U#gmdxR!bZftt)Wrj#6U(l3vA1L2cTOS2ew"
        b"<Z`3lWcl*(AJ|cy^Z;>0vx}8k`sp15Jr#|+D};T)5l5=(2?rluyvqSa!&R^6&hK*D44lb=>SW8xEm^Lw$t%ElPqTqzGb+cQm#h=_0h_9{YUokfzgy@%#fQx;7ouBlfHVdcbZ8*Qur1()In^Tn3d5+OP<0Svz&HjYmS&>;n3)w6x>Rxs3KXaZoer+j4<eC&V<8NT0E=2^@HBXW{Z#g(MB^HztiMpm-p_qm0T+)BV@}AEuP6xQR1O#kX!Xzn0I_-2E`P2=QLF0z)e{<q<w-a4c=U)_FYimso!nPOr3J^-d_`Ko;4Vfp{flYD*pmUyZH95zdqo8V`yH_VvM!So=P3AeW>{G$e2@cNkn&Y4)CGkPuAj0uK1QiOOVr#CAI$cO9Rp~ab&d&$h=F2kbyHmAO?a~B%z>^R_A}ds"
        b"m)N{8<IThUZpn%ax3}WbXN8M6Ulnza{Gk%zb(*HzozVVyexB*f`IWw<8)>oDdLkVXz{3Q9H~WeteA#KZZYzGx!51ru2a7YJk5{JBn(YtZ$(npo*0&QDsW+X5EHeJMd?>4P%T~ScWE`!ma&&FTdJ=0zFjCvDvy#Ki;Ddd<k{L_b<}Zp(A01#y%Z$C%+D{MV^<o8rW&V~WahNp}0o@m<g24cTu;j6x_y5(gATdr_P~ScZ^-Ke|6Y8?r<<H9WJq^LsG!FM+S^1IHo8mbaht|iy)2djEzw&T8zK0sAXKw|Av~J-X5Jm}a5n7)E9B<3zrP#0UBI*<2?QNr@jLlf(wAMlW*guO+1WRv~Uj1Mg|7M5`DN*1q+tXax$W4Zsk_Yf?C)-2P9mMTGhhe6mr3F+sN+I}1H(dt6W%822"
        b"p7<p$sA;BX*Bq^?eej!)NGwVT6zL~G{rfFr_lk+d{Dy;UK!*W3SZ$;0n!IVIfc2EXX6~e$pZ^vU5ls6{?JF>#d0$~<JU0F)sq4zV^sC48u0P-t-X<0X5SFsvje>$zw24O?4?b1tRh7@I?0<bw7JztK;3P)~?ayyNZ`<Qc?&chXAI}phxMl%!&sm$*P8{5MFj!>r5FJDzA$HVSoAR+U#hj2&RSGy94qICSt}a7B6)r}o6AE!|iy8{S8Jj|Nxq0t9Ur_sgpIH#S6218yEznAVM&s8TuV7V@NJU>kW!ZKA+3uePTg_jDUnrQ))23z2N8#A3Z@?}ZCs-7@DCZJect?an4!|G1jfXI@uD#1|!ABVdG-}5Q`f(k!6!OYt17~t!(jZdwbPK6BP(%v<8Tsrkr}u8atWtMm=~Ehs"
        b"A3UuKi%fLJ@&;nNUHRNal$fsRSm`sHDBb-Lm&?@dlF9)||J^rrnn#7QLqLw&M2-vh<>3{HqpCf~agigH`?$X%#iyrvBP||aLekf-m;H3O%<)*{7uYPbw651mzH(be0-d3AkO{=TY|LP-(I8&Wq7SDgpR**_;0swlIZDb_IuQl_q7@BVL}97!POtZS)&aK^E=oOB6p@f8uGv_h`5?8J8dpzFd{5Y1ugr|(KmmR&B}BG3pC~eXan{JE55GRXPX_wFtVUS@1xhr$jg(};V&4PuO_=Pl1Q;m2DXFaK#-AQhoLSB21~;mczb5)%>3@M(yk5fHU1z@kb}Bgn+7e7atQ~9B18RS_pJbGyga_uN_TKG#X3>pyYQg~0#<TK3|1OQD89;BZP9cNWG`WtCg@>PfAkOWvm~f$(LZCK("
        b"YxH8he>;0sGR`5fv63sw26s1O*NUjw*55ND<wTkgRx_y%Q3`X>IzL@BGE~YCMvL$B?dm8Is2^#8+tL$U3b8e?{cv(wG7>D1C8k!e-jbE@_B-FM9c%FvQ(A0{;Zydbp*}nYAIAla+@`W?qX_Ely4vb_K`~OH{bd{bu}^oo^rQrTFDpsVFFFAYm$?hH-jn_VISb%aj2mYbl)b7~!GT*I8B;^*Y0ISvXRs|PNChLO?;*FPl==z|R!1<c2VuWPS}oi<43iA72Wt0}VAkMUX~h^6X=C)$&{mUIwIB*CP_xd{ToY^B6KG)4IUyCjW{4}hlP@CQrsVkKWfv)oEGeEr07N!v9MgldNsQFI9e^@EhQw5d*DzJU>r6Jd^HdeOWDcUJ0D6L`X(xdfocRqo1(EAhe9cMcxjaWE((sdD"
        b"=3%}!fjVj~DRhTbT~B8|$hTn9UfHeaexTXn)oli}qM<rJ>%2pNoK?`*=>50qNr9wDN{eW!2uHT9{4U&OGu^mD=%FT{E}o1$sCzzV@hp^`J}(gRvtpIJpx#L1v+h>J1>#b~$UwJ|tH2tMun#cE*F-L>vk>oM7>j)7hw7li`}Fq3SCl!XS%XXPECT>X-K(zRIF^DyL=P^u*V|TjBChJk2s!sul+asM=l`_N+ft@NE=(~b%$f$M!VrkT=>*6?KGgjx&?q{DN+oOqX8V(vlFbKHhThk}K&}}BPOu6sQu@b%7Tz{rl)}tzJL6x9Q5ds)isXW$YXuvt_+%Fpd6A@AsC>Z5Aa5jX8fPM=scoXj784)TzGVipN2`d&y`Me&koUV^IIjTgR$AOVGI5i}o81eCUC?ky^E}dXE0?Ou"
        b"9+KQE9&685PnZTMLvB$9U!#TV!hvoqTE<Bf%zJ+B<pYkJ*nzowoc9n(E*w6{8*=2&Snyp(jt{exLs?=Th7lmcf+pZqJnV6f|JuWc+|+FtnSSl<M*C@2JFo_ntTQlf*_q#Y*P|~Z$t%-mb!kET!`h-tJYW9(;)gi0Zt#M9^FEYC8?j!`{~=lvBSAW5_oY~J{{B#-tyh@CV$k={sugx(XT6{&*|nm@j+g<j+JtD;8Rev+X)COzeqEUiu6PwaY{}Q8b?&<wu(!`IEj~~Hsi{7qb@4#gSm187v4x;?$am2(IGVM%npzFSY*tQ&P~Su>F-UlZT<}0Uh$!c`=nw9PFn)Zpj~lJapELvn^8r4#W<qq1?6;S>|CxuNf-<KZe?O?p^D+D1^Lp2G@d$S2@Fz2v{1-YafjKhzl3cQV"
        b"w4#XpNl#T(J)^?;^tZ$jby`2j+FhW)A?`a8cQoW84d>XW47R-!ofRjH$LG#3B$v=U_P%9A#>L0MN0gxLGw%ZV{x?jpJ(QueE)}vE!t28EzCOAHUpt;m#Qbkv{Dhk`x&!LppsJG;v+UkRAd#CoYXRa`J|<7Ia9oob1%!wG&iXB}&SAWMp}C0|&cM5oS!9Bv`Um4Nc7%#0+<-So<EWPyXREdj1ntnpS~xC>S&#_PN+W5S7Ug0kmn_!6OywPR1o2h{Vqk%}A@JB_pFs>L>AHSyg&KjqV%et95xNg3SS}D51Wz&3!<^vK%W~5*LJV#l>0kXX_}$Lr_)1Nw%1!*pkM{75Njf6{FOPkSEO#>I*KcoH0OD2ZJS+t3YR9<n%_*jLFIGuPn467IzwV+KC(V>w+MPOMw`L&SWFWFD"
        b"fZI$PYA$Nz%9Lk*st}d;5f%O5?k~x+S8_@sT|Ga7QGP8m`646bjYYUlWit6yU>b!3@7O@5*g(XeoKfMG5ojIAt?oB4DDafx;H=BdNbbYt9?ib#sT?cKOW}5n2LUJ+5~6m|wb7ddQl>&-QeUMA2IR#{y@2kZ;R-(G_NN{v4rU`yV6@{mlstx<=pu#(*3cT-ypBHsI5#Ife`XqMQ``L%D#No_?mgfoHud%_hh^~}<=p<o#Y3cOc2Heb>%4qyU4G2G6(=<-sv~s>B)G&yHs{VGRH=8pB83(P+!oDYrLIx6MuLb07HL`~Ul~Ht1(23{yp+4bUk1Q&zrg~WE)}-45Mb8dC=6{=q&)>!9wE(XZkXwI@R?)c#P@f_o^U{He`<DMNZnJmL>}RwXvM2B*M$Wx;zZUW;ab{#qMHCm"
        b"i;X<q^Bt{z+JPGpKY{FrR11M@6K%h=Jg1PPF^aD-MKCZ@nn2<TMc%XFLI@m+y<~vv@LbfXgkKUA@p}PVm3-btyPyZ(-1Fc5wB9|?OPte5-UgmxH8uM`*xw)N8E5B&iW^v&)X5aRZHNY2OGvO5Jm1yCZW5&(k)0V5tMUR@o>P-D!d<4oSMpLiReHP&OhxX(V7qEt)c}u*%-G)xjE{;UJ#tSQ_4%}w#d(eT5MCUU2Len%iY9UIg+@qqPC1EmG@hij=;c151InIm5K5NFh$3hUD9hV&jT#Kn=jyk$miG)UKNrhWopVlblm<dysRPL=;#k*1Mmo|4va~(bR1G|J`r{St=txmZ<(=q00#<3cORhL_>XD>=BGD=AzF<`ZH%OkPemJ&tcgBox{Fc>X>%#uA?9;n})XI<Vd0PVN"
        b"t}9-b;hM<}AO-5qOi5|f^syKhdzR8+YIooh36SufI^k)PEok&=MX9f!81uN$m$Aj+3;_S*ExR~|QVFRRjfRHjw!}pTqTKr)A0;KQ{Pm`eeQO}gsx8YBK(#*tOD||&x0NjmJ)kRh4K(jUC$%Vqj4{{S$oFlebCpO0_?VU!m`o-Ol4DtXdpr(AiX{T@s<oka!l)Y8%KcP<YCjv<-|8E-B{(@J41mzzt=q3KJ5y0>X1xjU)LukkQGGSu-r6CLCO37tHv?h^y_^IY_ILCz1vnWJ^NXM#nR7HPxO~+5Qbu0PWr3m`yM!g3beMbZCmiq}-<s0Z1ocXj{<uDC$<1rv3&N&PI>p&*@X}Vuu<E^BZm@C1N|q1Td`qgtx1HWFSejKL+6Hs~LGYOWwLoil*`tUohWv#fcSBx{Ud96`"
        b"iYx5JKaGTu{vf@TV8o(r?9#N!2QYx1Nh^>rdYSO?MvIMYN|{TrNR>|vb$%Jue8Sn84)<=F37h~&1sU)olRjRAmVUu>zjyn609OE*jS~#P5_gL~QlR$_$(BbixkC;?<~lx=NVu!?B;&*LV8xmVF-4w|Z={zUuoUi7pF0sUyGLcpv~((0+J)Nwm7`n3Z-rneZps5@AJ>P;%7HQ69?J)Itb{})@lMyyA>*rbf#j6B-6+YmFw;)^{A>64VkX_ommC$iAvtEIZg}I8#q`;{vC0HsZ_tE6mbiDSM!{Y_vyK7$@ce}Z^T!2zSb~~DU8IHtTqooWGmv^3<dUU(>ePIH4zndgIyA|C(Aqx93p?5tbhp=V1rk`6f;58GK+yB286%4{n8rMFlfL6_W#BM;jRk!&0b3iIn&NKR$mvqu"
        b"ZcuAo5iQ{yC&9D1z9x9BICmbPOC^zs6oHT%4VgbcaE$C+vIUHxz@7;Sw5s!Pj|j&Q%-wA3A>2faJNV!@x$hX2-KNBv85xqa=bh$w#m?@3l|7nAK3a$ktvrf!hKuS>85wrP>csV>KI7Ma(ohc*Hd2pO?jni_{&nHJZ=0#fQK%xmUb#*J%0u^UaFoYuw!Wucqp1}t9wg4Jc7Go|3_<y5`HWQo`+y%ye80shb04$3%INYySiOj?mQLmdOU#QalkpO*fT9{c;#L(DW@uP7f@nb?&#o2LZ52iU*x(f?f%(LV1?T)U2Y$$-3n>^7-YH}qd$bVdVNlRT(XN0P^f9X_21Z$${EmLgzItZ=rX~%qA=QeJQY%=Om|uNX+Zek8x@PXX#({mrWM!v1{4KBArMW0U$kne}=FcB;A(GI$"
        b">U#4GuxP{P4cK%_e>d6XUwWBk;}>vKT8PBTU+Et!Iv{5I2C*MPTlCDeOsE2vX69Pnkyt$DQHsD&vjcnwb%RZzjGh6XOq81(&9It^9^eMKV0%0;tVL+Q?KCCD+bNJlSLks{G>vx0^+gTeXrPk5NbSI~#wvU6=5VU&`JIjkXUM`<7GV`IUt=tAF4Q5VfJSlbuJgQa^pD7N#@7=Oq6{ksXA2c=H3%yx0zdcd^N>lWz@g5z>T*4+oN*zurh(E-XuTBUisJ_{72RvMrfWW_)|C_JHImtU0Jj8@931X>odm)Sa^La8U}VVl1qjOBtQjgDxss{f&0gfDy^nw7+9#Y6F{3x1lg6`!AyCQ*Rco<Kt4)Lc#D6x+NMvkP?}fl<aGA&uc)MhgM>e6QmZ~Cbl3$Z6Yl!0+d_$jViqITV"
        b"uP};o0mi&?xR2x`%{P)_9-ZgskFkY|$%^;?lURb@21?IH@fO?py@#@^@0VS!j&gV>vvkm&qCuKF-hFUX<Ev!|2oi2L?iT02!A__Jcy(a+(L8tW9G>Hx!T43lwsPKzlu}bh3CK4=V1cC4$mnOg^Eg1MLf{7yY9R-%Pa%d_YOCVG@x|F0?z9@>(!$QfW#ks1!Yy;?@oS}66w1?&DE!rOoG10f_7nf^wutv4R`-He(dXRRAvsr6b~WMB5b;d1$gg{3PM&oxm0#g-O=;HX(+ZpA&!!hO&-Lqp__Uhhu)8#DcOR+S8UBgGM;T+-`cFF*e}P9llUxq)vIh=GBEyK@ZJDlT8johzw|!MnOZw;>R`nC^9GKPfk;M_8ZNy04roi>g2%?iaCIV`t3<B{pHdJ22mvtyMt-VBV0wn!?"
        b"tz2)GjE4T>HF^sjH_u71xz{GLACE8K`nYj8f!;kZm*_Pc>HqgHKnOY3uG+WnBAH+gB`KfRSW;pb1}RpJVEgnTNN-zC)BWWrmF^9m>9z4&vf4EBAQ99}L38-uYnmF1!jH4>zY=R~HWFDn=`P00`+&LAmx_Qw|9Pg(y~h%)I0YGrk!p26^{U3HvpRpZKik9ttUR0ff2D16@~VYt`;V=i3cLKJ<oM(DUDC>%$&$5`cE6$719H))=HWQVJQo-#Aig&S*o!s(i_RDeK@1>Kl(mNl`K7a6b6jalsgi`3;KQuiEybET<rq+=Y$lSwY9IR&4R(Pq|4taofX&<4F$(;0PR^AyIEQxi^7Y;!A6Q9x!137_UObr?W8)e>4udK^A;x7Yx<c9J5c-R91zIjRL0BFHCw(0B7U5vk=EOIC"
        b"`CLL$oBfu4Sx!UC$=v9bduOp;E&V)L(~R5}%1#$0rmk%9F2OczC7Wk!F~IY(Np~t$+WI+3gUXi36I(dm`LjGPlx9E}mK)k`M+8do(cS9Z!+P#&D?k?VQR=Wdq@%XUFLVBh2-GH~@?m7j+03c3HldI>+h6qOubk%vgtorkjR45R1fc@C6hMt*YAxwO{uD<QK?!xHq>3NMqVCWR+tpx8j97Whhm+<>VxE;K`R)5%hL5EB=m$ZFl%B7!#=8ZJ;6FA{8D;Oao%lMm3Hl<=_h(YcqY8Ckkbr4&2ed=s0ZI&mA1i3`L|^Uq?U5)HD_rWHfkt7-jd-`^=7$8zvO~6EICdex0#QbVmmB?eWZ|}B#*c=-*k*}cQZK=-{UO+17<GXx)zN(+MDLj>JjLpeU|`#KqoBODH)E`Q$nh*4"
        b"6E-<tY)RaH-mV9!hv2|aawyCc$Oxs?bfdi1-5$kTyTv+cIjGSYc?Sg*F3P1*votFO(>~m*C8Kk)HFP~6_366{Rv(l<X#Alht|GZict0(FjoTGoSfSkW8J8Sd_tpvGx1@0il`I<i3QXC{#)sS#XIpfItD>by-Z_RwVzNBC=XOTU?|Dq^@E&(K+7W_o*=-sV(;KmYuO^M=IvYJo_Z(2VlwYr%<}m`~18S{SKN|Tw6fNh$AxaeJ2%w+tDVk`;#9GV(e<V+MB=It=IYUINntl^{uprefE|y|QMRUe6v4+Ay-5Tu4KxH$vSP^u#ab0zpV8mTKFzX~bitj2=KuVM*C@@MmQut(O_QK&nNB?>aT-WO<Dl{v*l`{=2uzu(0wt<Q<0;Ye`lsNa0LHn%5Y^tTo*=I|>tH3qMM}#~f"
        b"zp{yQax0-g6zu$aD+~^qMy|o0bkw$GXl=(1Y8U&cl$xZaiNVjaaFxwZ`JXwKveo(0L9)p9z{2;9C>-R*wctA7Rv0SfA&g^ZjC6`phSTz8hytQu1bo{(;F+rVesBK~^ObruK8M+H;Gg5?BfE~wyX;D*qc$=>rS*ClWymiA(~1FB?OnW60#=f4_7q}ni<narw+iT#AB~X}$Vg^CV}-)`UOc5;pw|H#6T&{PhLu%ye^;Lo!rg&MQM4YjXWRZvME2}JFcagNkasju$+-xf8)ra@A31vFd0lm{-?(HP)(uLsB2JVgy%MKvoR83hczp*Qf^Nq>pVkt*b<8wx%7Ica2Za-^(RT<hQ^F1a!g!+gBot9Y5HH?LP<jO1SK3!{fMNsmb)CWTfigN)CN&i6h)>a_pgwG5*g=@Pl?+SF"
        b"E_Y{qRZ+{{qY!^Uo5X2yakI&3s&TscF7BNRhgL7e!A?zWz@F?_pb^W&p745a>H^I13^T>j6uMK=kdf&)_DR)p0Z=o%)NO>X*_7P4Q8peGzc(F#o%6TP4iFu8s>X9F)T{AD9$;(xNXeb9K-wC1@Hx!#XH}_ENK@QVs@aHGRvsAH^-k3xS`_^TP0r|R0$l#xHmojE?Bk+RVk7~>dkr@$H`WSb$5a}a%C<T-I92IVt^&MNeL*)&HoN5VZz?wQa)x@n5hnasojGX<^h(4l3bdDq7GAa%erqUMm1Syjnk?L^x^q!5a%0`+lV=E-jsSbV<4vrUd?JR=6Z*oL+YE;W4#NPmXgHAaL)HILGMjw=Ko1oLdF;X8<4auY2GdQZ))S$5HUIzs^({|7Puy@x00FAC0qWES4E77NvBYQl"
        b"0ssI200dcD"
    )

    def unpack(buf):
        """Read a list tree, using a frequency-ordered dictionary of integers."""
        table, tokens = lzma.decompress(base64.b85decode(buf)).split(b"\n", 1)
        values = json.loads(table)
        it = iter(tokens)

        def read():
            j = next(it)
            if j <= 6:
                return [read() for _ in range(j)]
            if j >= 253:
                j = 253 + (j - 253) * 256 + next(it)
            return values[j - 7]

        tree = read()
        assert next(it, None) is None
        return tree

    def earlier():
        c = unpack(EARLIER)
        check_five(c)
        check_upper(VERTICES)

    earlier()


def supporting_estimates():
    from fractions import Fraction

    def support_bound(steps, count, numerators):
        """Bound the sum over the last count nodes of a steps-long chain."""
        assert len(numerators) == steps - 2
        b = 0
        a_squared = 0
        turns = [Fraction(x, 100) for x in numerators] + [Fraction(1, 2)]
        for i in range(steps, 1, -1):
            b += int(i > steps - count)
            v = turns[i - 2]
            if i == steps:
                assert v == Fraction(1, 2)
                correction = 0
            else:
                assert v > Fraction(1, 2)
                correction = a_squared / (2 * v - 1)
            a_squared = v**2 * (b**2 + correction)
            b *= v
        b += int(1 > steps - count)
        assert b > 0
        return a_squared / (4 * b)

    def steps():
        for length, count, coeffs, upper in [
            (4, 1, [131, 81], 347),
            (4, 2, [111, 61], 568),
            (4, 3, [80, 59], 601),
            (5, 1, [150, 100, 75], 422),
            (5, 2, [138, 88, 59], 747),
            (5, 3, [119, 69, 58], 931),
            (6, 1, [162, 112, 90, 72], 482),
            (6, 2, [155, 105, 81, 59], 887),
            (7, 2, [165, 115, 94, 77, 58], 999),
        ]:
            q = support_bound(length, count, coeffs)
            assert 1000 * q < upper

    from fractions import Fraction as Q

    from functools import cache

    from math import acos, cos, hypot, isqrt, pi, sin

    grid = 10**10

    u = Q(1, 3)

    one = Q(1)

    def need(x, *msg):
        if not x:
            raise ArithmeticError(*msg)

    def high(x):
        return Q(-((-x * grid) // 1), grid)

    def root(x):
        need(x >= 0)
        z = isqrt((x * grid**2) // 1)
        return Q(z + int(z * z < x * grid**2), grid)

    def cheb(k, z):
        # The proposal z is rounded to a rational before the actual checks.
        if k == 1:
            return Q(1, 2), Q(1, 2)
        a = Q(round(grid * z) + 3, grid)
        v, w = 0, one
        need(k >= 1 and a > 0)
        for i in range(k):
            v, w = w, 2 * a * w - v
            need(w > 0)
        return a**k / w, (a**k / w) * v

    @cache
    def reach(k, j):
        b, c = cheb(k, cos(acos(-1 / hypot(1, float(j))) / (k + 1)))
        return high(-b + c * root(1 + j * j))

    def propose(k, i, x, y):
        # Two inclinations for a pair of enclosing balls.
        n = k - i
        d = hypot(1, y)

        def value(theta):
            if n == 1:
                a = b = 0.5
            else:
                den = sin((n + 1) * theta)
                b = cos(theta) ** n * sin(theta) / den
                a = cos(theta) ** n * sin(n * theta) / den
            A = a * d
            B = -1 - b
            C = abs(x + b * y)
            lo = 0.0
            hi = pi / (i + 1)
            for _ in range(21):
                t = (lo + hi) * 0.5
                v = -A * sin(t) - B * sin((i + 1) * t) + C * cos((i + 1) * t)
                if v < 0:
                    hi = t
                else:
                    lo = t
            p = (lo + hi) * 0.5
            return cos(p) ** i * (A + B * cos(i * p) + C * sin(i * p)), p

        l, r = 0.0, pi / (n + 1)
        if n > 1:
            for _ in range(16):
                p = (l * 2 + r) / 3
                q = (l + r * 2) / 3
                if value(p)[0] < value(q)[0]:
                    r = q
                else:
                    l = p
        t = (l + r) * 0.5
        return cos(t), cos(value(t)[1])

    @cache
    def pair(k, i, x, y):
        # Upper bound on (-1,x).V_i + (-1,y).V_k.
        z, t = propose(k, i, float(x), float(y))
        b, c = cheb(k - i, z)
        A = c * root(1 + y * y)
        X, Y = -1 - b, x + b * y
        p, q = cheb(i, t)
        w = Q(round(grid * float(A) / (2 * t**i)), grid)
        need(w > 0)
        H = X + 2 * w * p
        ans = A * A / (4 * w) + w * (q * q - p * p) + p * H + q * root(H * H + Y * Y)
        return high(ans)

    @cache
    def arm_width(k, m, j):
        # No predecessors. The other arm has length 10-k.
        p, q = j - m, -j - m
        W = max(2 * reach(k, m), reach(k, p) + reach(10 - k, q), reach(k, q) + reach(10 - k, p))
        for x, y in [(p, q), (q, p)]:
            for i in range(1, k):
                if reach(i, x) + reach(k, y) > W:
                    W = max(W, pair(k, i, x, y))
        return W

    def primitive(t):
        return t**2 / 2 + t**3 / 3, t**3 / 3 + t**4 / 4

    def ab(a, d):
        w = (d - a) * (d + 3 * a) / 12
        c, e = primitive(a)
        k, l = primitive(u)
        return c - k + w * (1 + a), e - l + w * a * (1 + a)

    slopes = [Q(j, 16) for j in range(1, 49)] + [Q(4), Q(5), Q(7), Q(10)]

    def cap(k):
        d, e, a = (reach(i, 0) for i in [k, k - 1, max(k - 2, 10 - k)])
        need(u < a < e < d)
        F = lambda x: root((x - a) ** 3 * (x + 3 * a))
        z = (F(e) - Q(1, grid)) / F(d)
        need(0 <= z < 1)
        f = d - (d - e) / (1 - z)
        need(a <= f < d)
        w = (d - a) ** 3 * (d + 3 * a) / (12 * (d - f) ** 2)
        A, B = primitive(a)
        A0, B0 = primitive(u)
        return d, e, a, A - A0 + w * (1 + f), B - B0 + w * (1 + f) * f

    J = Q(13, 4)

    def junction(h):
        if h == 6:
            d, e = reach(6, 0), reach(5, 0)
            A, B = ab(e, d)
            v = Q(1326, 1000)
            need(d + 2 * e <= v)
            j = Q(53, 100)
            t = Q(577, 1000)
        else:
            d, e, a, A, B = cap(7)
            v = Q(138, 100)
            triple = support_bound(7, 3, [158, 108, 85, 65, 58])
            need(triple < v and d + e + reach(4, 0) < v)
            j = Q(33, 100)
            t = Q(704, 1000)
        w = max(arm_width(h, 0, j), reach(h, j) + reach(11 - h, j), reach(h, j) - 1 + 3 * j)
        need(w >= 2 * d)
        b = Q(81, 8) * (A * w - 2 * B) / j
        need(b < t)
        # The affine comparison for S2, at the four corners.
        x, y = Q(21, 100), Q(62, 100)
        u, z = Q(66, 100), Q(47, 100)
        need(u * u + z * z <= u and x * x + y * y <= x * u + y * z)
        slack = min((p - x) + j0 * (y - p * t) for j0 in [0, J] for p in [1, v])
        need(slack > 0)

    steps()
    junction(6)
    junction(7)


# Two second positions. The common integer arithmetic begins here.
K = 24
S = 1 << K
ROOT = S - 1
DK = 29
D = 1 << DK
DROP = 2 * K - DK
JJ = np.array([7, 11, 17, 23, 31, 42, 54, 73, 96, 128, 173], dtype=np.int64)
J0 = 64
INF = 64 * S
lo = np.minimum
hi = np.maximum


def check(ok):
    if not np.all(ok):
        raise ArithmeticError("range check")


def bounded(x, limit):
    if np.asarray(x).dtype != np.int64:
        raise TypeError("expected signed 64-bit integer")
    check((x >= -limit) & (x <= limit))


def root(x):
    a = np.sqrt(x).astype(np.int64)
    bounded(a, 3037000498)
    a -= (a * a > x).astype(np.int64)
    check((a >= 0) & (a * a <= x) & (x < (a + 1) * (a + 1)))
    return a


def up(x, k=K):
    return -(-x >> k)


def cap(d, e, a):
    """Enclose the quadrature node and mass from the three greatest levels."""
    a = hi(a, (S + 2) // 3)
    d = hi(d, a)
    e = lo(hi(e, a), d)
    bounded(d, 3 * S // 2)
    n, m = (d - a, d + 3 * a)
    q, r = ((e - a) * S, hi(1, n))
    L = q // r
    H = (q + r - 1) // r
    x = L * L >> K
    y = up(H * H)
    x = x * L >> K
    y2 = up(y * H)
    top = S + H + y + (y2 * n + m - 1) // m
    bot = S + root(x * (e + 3 * a) // m << K)
    z = lo(2 * S, (top * S + bot - 1) // bot)
    check(z >= S)
    return (a, d, z, up(n * m))


def part(x, y, upper=False):
    if upper:
        return up(x * y, DROP)
    return x * y >> DROP


def coeff(l, h, x, y, upper=False):
    x2 = part(x, x, upper)
    xy = part(x, y, upper)
    y2 = part(y, y, upper)
    a = 3 * l * x2
    b = a + h * x2 + 2 * l * xy
    c = b + l * y2 + 2 * h * xy
    d = c + 3 * h * y2
    w = h - l
    for p in (a, b, c, d):
        yield ((up(p) if upper else p >> K) * w)


def gain(l, h, x, y):
    p = (3 * l + h) * part(x, x) + 2 * (l + h) * part(x, y) + (l + 3 * h) * part(y, y)
    return (h - l) * (p >> K)


def loss(l, h, a, b, c):
    return (h - l) * up((3 * l + h) * a + 2 * (l + h) * b + (l + 3 * h) * c)


def choose(x, y):
    ok = (x >= 0) & (y >= 0)
    return (np.where(ok, lo(x, 4 * S), 0), np.where(ok, lo(y, 4 * S), 0))


def ratio(n, d):
    a = lo(n >> K, 16 * D)
    b = up(d)
    return np.where(b > 0, (a << DK) // hi(1, b), 64 * D)


def grid(a, b, n):
    l = a
    for i in range(1, n + 1):
        v = b if i == n else a + (b - a) * i // n
        yield (l, v)
        l = v


class Envelope:
    def __init__(self, H, brief=False):
        j = JJ
        bounded(H, 8 * S)
        self.H = H
        self.j = j
        self.ind = np.arange(H.shape[1])
        self.brief = brief
        self.sl = J0 / j
        if brief:
            self.sl = self.sl.astype(np.float32)
            self.b = np.ascontiguousarray(H.T.astype(np.float32) * self.sl)
        else:
            self.b = np.ascontiguousarray(H.T * self.sl)
        check((j > 0) & (j <= 4 * J0))

    def pair(self, t, u, v, k, r):
        j = self.j
        if self.brief:
            t = t.astype(np.float32)
        ind = np.argmin(self.b - self.sl * t[:, None], axis=1)
        h = self.H[ind, self.ind]
        J = j[ind]
        if type(k) is int and type(r) is int:
            check(k == S and r == S)
            return (-((u - h) * J0 // J), -((v - h) * J0 // J))
        x = -((u - up(k * h)) * J0 // J)
        y = -((v - up(r * h)) * J0 // J)
        return (x, y)


def compare(P, Q, U, C, mode=(3, 1, 1), cut=None, V=None):
    """If V is supplied, use the whole domain. Otherwise return a sufficient slope."""
    a, d, z, w = C
    A, p = P
    B, q = Q
    ok = (A > B) & (B >= 0) & (A <= S) & (a >= A // 3) & (B % 3 == 0) & (A % 3 == 0) & (p >= 0) & (q >= 0)
    A = np.where(ok, A, ROOT)
    B = np.where(ok, B, 0)
    p = np.where(ok, p, 0)
    q = np.where(ok, q, 0)
    ng, nl, nc = mode
    R = A - B
    diff = q - p
    scale = hi(1, (np.abs(diff) + R - 1) // R)

    def pair(u, v, k=S, r=S, end=False, checklow=False, gain_only=False):
        if not end:
            t = (u + v) * 0.5
            x, y = U.pair(t, u, v, S, S)
            if cut is not None:
                b, m, g = cut
                l0 = m + up(g * (b + u))
                l1 = m + up(g * (b + v))
                best = l0 + l1 < x + y
                x, y = np.where(best, l0, x), np.where(best, l1, y)
            v0, v1 = A + u, A + v
            dx, dy = p + (diff * v0) // R - x, p + (diff * v1) // R - y
            if checklow:
                return (dx > 0) & (dy > 0)
            l, h = choose(dx // scale, dy // scale)
            if V is not None and not gain_only:
                ex, ey = V.pair(t, u, v, S, S)
                v0 = (hi(0, p - (-diff * v0) // R + ex) + scale - 1) // scale
                v1 = (hi(0, p - (-diff * v1) // R + ey) + scale - 1) // scale
            return l, h, v0, v1
        u0 = a * S + d * (k - S)
        v0 = a * S + d * (r - S)
        u = u0 >> K
        v = v0 >> K
        U1 = up(u0)
        V1 = up(v0)
        t = (u + v) * S / (k + r)
        x, y = U.pair(t, u, v, k, r)
        if cut is not None:
            b, m, g = cut
            l0 = up(k * m) + up(g * np.where(g >= 0, up(k * b) + U1, (k * b >> K) + u))
            l1 = up(r * m) + up(g * np.where(g >= 0, up(r * b) + V1, (r * b >> K) + v))
            best = l0 + l1 < x + y
            x = np.where(best, l0, x)
            y = np.where(best, l1, y)
        v0 = (k * A >> K) + u
        v1 = (r * A >> K) + v
        x0 = up(k * A) + U1
        x1 = up(r * A) + V1
        h0 = diff * np.where(diff >= 0, v0, x0)
        h1 = diff * np.where(diff >= 0, v1, x1)
        dx = (k * p >> K) + h0 // R - x
        dy = (r * p >> K) + h1 // R - y
        if checklow:
            return (dx > 0) & (dy > 0)
        l, h = choose(dx // scale, dy // scale)
        if V is not None:
            ex, ey = V.pair(t, u, v, k, r)
            x0 = hi(0, up(k * p) - -diff * np.where(diff >= 0, x0, v0) // R + ex)
            x1 = hi(0, up(r * p) - -diff * np.where(diff >= 0, x1, v1) // R + ey)
            x0 = (x0 + scale - 1) // scale
            x1 = (x1 + scale - 1) // scale
        return (l, h, x0, x1)

    s = A // 3
    ok &= pair(s, d, checklow=True)
    n = 0
    for l, h in grid(B // 3, s, ng):
        x, y, _, _ = pair(l, h, gain_only=True)
        n = n + gain(l, h, x, y)
    den = 0
    best = 64 * D
    worst = penalty = 0

    def diffs(x, y, X, Y):
        nonlocal ok
        ok &= (X <= 4 * S) & (Y <= 4 * S)
        X = lo(X, 4 * S)
        Y = lo(Y, 4 * S)
        return tuple((hi(0, part(p, q, True) - part(u, v)) for u, v, p, q in ((x, x, X, X), (x, y, X, Y), (y, y, Y, Y))))

    for l, h in grid(s, a, nl):
        x, y, X, Y = pair(l, h)
        if V is None:
            for r, t in zip(coeff(l, h, x, y), coeff(l, h, X, Y, True)):
                best = lo(best, ratio(n + r, den + t))
            n = n + r
            den = den + t
        else:
            penalty = penalty + loss(l, h, *diffs(x, y, X, Y))
    for k, r in grid(S, z, nc):
        x, y, X, Y = pair(None, None, k, r, end=True)
        if V is None:
            for p0, p1, q0, q1 in ((x, x, X, X), (x, y, X, Y), (y, y, Y, Y)):
                best = lo(best, ratio(n + w * part(p0, p1), den + w * part(q0, q1, True)))
        else:
            a0, a1, a2 = diffs(x, y, X, Y)
            penalty = penalty + w * hi(a0, hi(a1, a2)) if nc == 1 else penalty
            if nc != 1:
                extra = hi(a0, hi(a1, a2))
                worst = hi(worst, extra)
    if V is not None:
        if nc != 1:
            penalty += w * worst
        return ok & (n > penalty)
    g = -(-diff * S // R) - scale * root(best << DROP) + 1
    g = hi(g, -12 * S)
    return np.where(ok & (g * R <= diff * S) & (g <= 12 * S), g, INF)


def mark(rawx, y):
    bounded(rawx, 3 * S * S)
    bounded(y, 2 * S)
    a = rawx >> K
    b = up(rawx)
    B = lo(ROOT - 3, 3 * (hi(0, a) // 3))
    q = np.where(a < 0, y * S // hi(1, S - a), y * (ROOT // 3 + B) // hi(1, ROOT // 3 + b))
    return (B, hi(q, 0))


def main_slope(P, Q, U, C, mode, ways=None):
    R = (ROOT, 0)
    A, p = P
    B, q = Q
    if ways is None:
        ways = (0, 1, 2)
    u = INF
    if 0 in ways:
        g = compare(P, Q, U, C, mode)
        test = (g < INF) & (g * (ROOT - A) <= p * S)
        h = compare(R, P, U, C, mode, (A, p, lo(g, 12 * S)))
        u = np.where(test & (h * (ROOT - B) <= q * S), h, INF)
    if 1 in ways:
        u = lo(u, compare(R, P, U, C, mode))
    if 2 in ways:
        u = lo(u, compare(R, Q, U, C, mode))
    return u


def test(M, upward, downward, levels, mode=(3, 1, 1), more=0, ways=None):
    d, e, a = levels
    low = d + e + a < S
    C = cap(d, e, a)
    U = Envelope(upward)
    V = Envelope(downward)
    w = main_slope(*M[0], U, C, mode, ways)
    z = main_slope(*M[1], V, C, mode, ways)
    ok = low | (w + z < 0)
    if more:
        for i, u, v in [(0, U, V), (1, V, U)][:more]:
            for Q in M[i]:
                ok |= compare((ROOT, 0), Q, u, C, mode, None, v)
    return ok


T = 1 << 42
COUNT = 1024
WEIGHT = np.array([2, 4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384], np.int64)
GRID = 256
RAT = 64
PEN = np.array([1, 4, 16, 64, 256], np.int64)


def ceildiv(n, d):
    return -(-n // d)


def mult(v):
    mu = np.rint(v * T).astype(np.int64)
    check((mu > T // 2) & (mu <= 16 * T))
    return mu.astype(object)


def select(x, y, count):
    val = np.clip(x / hi(y, 1), -1.0, 1.0)
    return np.clip((np.arccos(val) * (count / np.pi)).astype(np.int32), 0, count - 1)


def narrow(x, scale=S, limit=256):
    p = ceildiv(x, T // scale)
    check((p >= 0) & (p < limit * scale))
    return p.astype(np.int64)


@lru_cache(None)
def law(k, i=0):
    g = lo(3.025 if i else 3.128, (np.arange(COUNT) + 0.5) * (np.pi / COUNT))
    if i:
        g = g[None, :]
        wt = WEIGHT[:, None] / 16
        l = g / (k + 1)
        h = g / (i + 1)
        for _ in range(20):
            u = (l + h) * 0.5
            v = (g - i * u) / (k - i + 1)
            t = np.sin(g - (i + 1) * u) + wt * np.cos(v) ** (k - i) * np.sin(v - u) > 0
            l = np.where(t, u, l)
            h = np.where(t, h, u)
        w = WEIGHT[:, None].astype(object) * (T // 16)
    else:
        u = v = g / (k + 1)
        w = np.full_like(g, T, dtype=object)
    b0 = b1 = w
    c = 0
    for j in range(k, 0, -1):
        if j == i:
            b0 = b0 + T
            b1 = b1 + T
        if j == k:
            m = np.full_like(u, T // 2, dtype=object)
            q = 0
        else:
            a = u if j <= i else v
            x = g - (j - 1) * u if j <= i else (k - j + 2) * v
            m = mult(np.clip(np.cos(a) * np.sin(x - a) / np.sin(x), 0.500001, 12.0))
            q = ceildiv(c * T, 2 * m - T)
        c = ceildiv(m * m * (b1 * b1 + q * T), T**3)
        b0 = b0 * m // T
        b1 = ceildiv(b1 * m, T)
    c = ceildiv(c * S * S, T)
    check((c >= 0) & (c < 170 * S * 170 * S))
    A = root(c.astype(np.int64)) + 1
    B = narrow(b1)
    Bl = (b0 // (T // S)).astype(np.int64)
    check((Bl >= 0) & (Bl <= B))
    return (A, B, Bl)


def reach(k, x, y):
    if k == 0:
        return hi(x, 0)
    if k == 1:
        return hi(0, (x + y + 1) // 2)
    a, b, c = law(k)
    j = select(x, y, COUNT)
    return hi(0, up(a[j] * y + np.where(x >= 0, b[j], c[j]) * x))


def joint(k, i, x, y):
    a, b, c = law(k, i)
    j = select(x, y, COUNT)
    ii = np.arange(len(WEIGHT))[:, None]
    return hi(0, up(a[ii, j] * y + np.where(x >= 0, b[ii, j], c[ii, j]) * x))


@lru_cache(None)
def mixed(k):
    c = (np.arange(RAT)[:, None] + 0.5) / RAT
    g = lo(3.038, (np.arange(GRID)[None, :] + 0.5) * np.pi / GRID)
    l = 0
    h = g / (k + 1)
    for it in range(20):
        x = (l + h) / 2
        ok = np.sin(g - (k + 1) * x) > c * np.sin(x)
        l = np.where(ok, x, l)
        h = np.where(ok, h, x)
    z0 = z1 = T
    p = 0
    q = T
    for j in range(k, 0, -1):
        m = mult(np.clip(np.cos(x) * np.sin(g - j * x) / np.sin(g - (j - 1) * x), 0.500001, 11.0))
        p = ceildiv(m * m * (z1 * z1 + ceildiv(p * T * T, 2 * m - T)), T**3)
        q = ceildiv(m * m * q, T * (2 * m - T))
        z0 = z0 * m // T
        z1 = ceildiv(z1 * m, T)
    Z = narrow(z1, limit=16)
    Z0 = (z0 // (T // S)).astype(np.int64)
    check((Z0 >= 0) & (Z0 <= Z))
    return (Z, Z0, narrow(p, S // 16, 64), narrow(q, S // 16, 512))


def combine(k, x, y2, c2):
    z, z0, p, q = mixed(k)
    norm = np.sqrt(y2 * S)
    hr = np.clip((RAT * np.sqrt(c2 / y2)).astype(np.int32), 0, RAT - 1)
    j = select(x, norm, GRID)
    u = p[hr, j] * y2 + q[hr, j] * c2
    r = 4 * (root(u) + 1)
    return hi(0, up(x * np.where(x >= 0, z[hr, j], z0[hr, j])) + r)


PI = 52707179
HALF = 26353590


def cosine(a):
    a = np.abs(a)
    cut = a > PI // 2
    t = np.where(cut, PI - a, a) << 6
    y = t * t >> 30
    v = 1 << 30
    for j in range(18, 0, -2):
        v = (1 << 30) - (v * y >> 30) // (j * (j - 1))
    v = v + 32 >> 6
    return np.where(cut, -v, v)


def sine(a):
    return cosine(PI // 2 - a)


def posroot(x):
    return root(hi(x, 0)) + 1


def sphere(q, L, d, e):
    q = hi(-L, lo(L, q))
    s = root((L - q) * (L + q)) + 1
    v = hi(-L, q * d - 2 * np.abs(q) - (e + 2) * s >> K)
    return np.where(q * S >= -L * hi(d - 2, 0), v, -L)


def geometry(l, r, g, h, vl, vh, t, kind, sign):
    if kind == 1:
        f = root(vl * S)
        j = root(vh * S)
        a = root((S - vl) * S)
        b = root((S - vh) * S)
        return ((a, lo(S, a + 1), f * t >> K, up((f + 1) * t)), (b, lo(S, b + 1), j * t >> K, up((j + 1) * t)))
    check(t == 0)
    a = S - 2 * vl if kind == 2 else np.full_like(vl, S)
    b = S - 2 * vh if kind == 2 else a
    return ((a, a, 0, 0), (b, b, 0, 0))


class Arm2:
    def __init__(self, l, r, g, h, vl, vh, t, k, sign=1, kind=1):
        self.geom = geometry(l, r, g, h, vl, vh, t, kind, sign)
        self.sign = sign
        self.t = t
        self.k = k
        self.n = len(l)
        self.c = (cosine(l), cosine(r))
        self.y = (sine(l), sine(r))
        self.d, self.e = (cosine(h), sine(h))
        self.ds = lo(S, cosine(g) + 2)
        self.rad = [hi(0, lo(S, (c + 2 + self.ds + 1) // 2)) for c in self.c]
        span = r - l
        self.err1 = up(span * span, K + 3)
        self.err = up(3 * span * span, K + 4)

    def form(self, i):
        a, b, v, w = self.geom[1]
        v0 = self.geom[0][2]
        eta = a + (i * np.where(i >= 0, v0, w) >> K)
        L = posroot(S * S + i * i + up(np.abs(i) * self.t) ** 2)
        mi = []
        ml = []
        for c, s in zip(self.c, self.y):
            z = c * i + s * eta - 2 * (np.abs(i) + np.abs(eta)) >> K
            mi.append(z)
            rl = c - 2 + hi(0, self.d - 2)
            rh = c + 2 + self.ds
            q = hi(0, np.where(z >= 0, rl, rh)) * z >> K + 1
            q = np.where(rl < 0, lo(q, rl * L >> K + 1), q)
            ml.append(q)
        n = lo(*mi) - np.where(eta >= 0, 0, up(L * self.err1))
        first = (i + sphere(n, L, self.d, self.e)) // 2
        ok = (n >= 0) & (self.c[1] + self.d >= 4)
        second = lo(*ml) - np.where(ok, 0, up(L * self.err))
        return (first, second)

    def marks(self, m):
        a, b, v, w = self.geom[1]
        z = []
        for c, y in zip(self.c, self.y):
            rad = (c + self.d) / (2.0 * S)
            z.append(rad * y * (a / S) / np.maximum(0.05, S / 3 + rad * (c + y * (w / S))))
        i0 = -(S * np.clip(lo(*z), 0.0, 4.0)).astype(np.int64)
        left = np.stack([i0, np.zeros_like(i0)])
        right = np.stack([np.full_like(i0, 4 * S), np.full_like(i0, 7 * S)])
        for _ in range(11):
            v = (left + right) // 2
            y, q = self.form(v)
            cond = np.stack([y[0] <= q[0], y[1] >= v[1]])
            left = np.where(cond, v, left)
            right = np.where(cond, right, v)
        i1, i2 = (left + right) // 2
        i1 = hi(i1, i0 + S // 1000)
        i2 = hi(i1 + S // 1000, i2)
        check((i0 >= -4 * S) & (i0 <= 0) & (i2 < 8 * S) & (i2 >= 0))
        v = np.stack([i0, i1, i2])
        y, q = self.form(v)
        z0 = lo(-i0 // 3, q[0])
        z1 = lo(y[1], q[1])
        z2 = lo(i2, y[2])
        x1 = np.clip((z2 - z1) * S // (i2 - i1), S // 100, S - S // 100)
        x2 = np.clip((z1 - z0) * S // (i1 - i0), 0, S - S // 100)

        def one(x):
            z = hi(0, lo(z0 - up(i0 * x), lo(z1 - up(i1 * x), z2 - up(i2 * x))))
            return mark(x * S + m * self.sign * z, z)

        return (one(x1), one(x2))

    def dot(self, j, b=S):
        f = self.sign * j

        def term(a):
            p, q, l, h = a
            return up(f * np.where(f >= 0, q, p) - b * l)

        eta = hi(term(self.geom[0]), term(self.geom[1]))
        return [up(-b * c + y * eta + 2 * (b + np.abs(eta))) for c, y in zip(self.c, self.y)]

    def fields(self, j):
        L = posroot(S * S + j * j + self.t * self.t)
        v = self.dot(j)
        n = hi(*v) + up(L * self.err1)
        f = hi(0, (1 - S - sphere(-n, L, self.d, self.e)) // 2)
        err = up(L * self.err)

        def bound(k):
            a = hi(*[up(rad * reach(k, x, L)) for x, rad in zip(v, self.rad)]) + err
            return lo(a, reach(k + 2, -S, L))

        return np.stack([bound(k) for k in range(self.k, self.k - 3, -1)] + [f])

    def joint(self, m):
        L = posroot(S * S + m * m + self.t * self.t)
        v = self.dot(-m)
        k = self.k
        err = up(L * self.err)

        def law2(i):
            return hi(*[up(rad * joint(k, i, x, L)) for x, rad in zip(v, self.rad)]) + (err * (16 + WEIGHT[:, None]) + 15) // 16

        earlier = hi(*[up(rad * reach(k - 3, x, L)) for x, rad in zip(v, self.rad)]) + err
        return (np.stack([law2(k - 1), law2(k - 2)]), earlier)

    def mixed(self, m, j):
        b = S + PEN[:, None, None] * (S // 32)
        check(m % 32 == 0)
        y = j[None, :, None] - (m * b >> K)
        B = up(b * b + y * y + up(self.t * b) ** 2)
        n2 = S * S + m * m + self.t * self.t
        C = up(up(n2) * PEN[:, None, None] ** 2, 10)
        D = posroot(S * S + (j[:, None] - m) ** 2 + self.t * self.t)
        check((B >= S) & (B <= 200 * S) & (C <= 160 * S))
        v = self.dot(y, b)
        err = up(self.err * (D + (PEN[:, None, None] * posroot(n2) + 15) // 16))
        return hi(*[up(rad * combine(self.k - 1, x, B, C)) for x, rad in zip(v, self.rad)]) + err


def sides6(l, r, m, t, kind):
    a, x, b, y, v = l
    c, z, d, w, u = r
    check((l >= 0) & (r >= l))
    check((c <= PI) & (d <= PI) & (z <= HALF) & (w <= HALF) & (u <= S))
    check((t <= S // 2) & (t >= 0) & (np.abs(m) <= S // 2))
    E = Arm2(a, c, x, z, v, u, t, 4, 1, 2 if kind == -1 else kind)
    F = Arm2(b, d, y, w, v, u, t, 3, -1, 0 if kind == -1 else kind or 2)
    return (E, F)


def terminal(top, l, h):
    j = JJ[None, :, None, None]

    def row(edge, rev):
        x = -((edge - top) * J0 // j)
        g = np.minimum.accumulate(x[:, ::rev], axis=1)[:, ::rev]
        return edge + up(g * j, 6)

    return lo(top, lo(row(l, 1), row(h, -1)))


class Pair:
    def __init__(self, l, r, m, t, kind, h, restrict=True):
        self.n = l.shape[1]
        A = (sides6 if h == 6 else sides7)(l, r, m, t, kind)
        self.M = [arm.marks(m) for arm in A]
        j = np.r_[JJ, -JJ] * (S // J0)
        fields = np.stack([arm.fields(np.r_[0, j][:, None] - m) for arm in A], axis=-2)
        self.ranks = fields[:, 0]
        self.H = self.ranks[0]
        self.dirs = fields[:, 1:].reshape((4, 2, len(JJ), 2, self.n))
        z, earlier = zip(*[arm.joint(m) for arm in A])
        self.dual = np.stack(z, axis=-2)
        self.earlier = np.stack(earlier)
        self.adj = None
        if restrict:
            self.adj = np.stack([arm.mixed(m, j) for arm in A], axis=-2).reshape((len(PEN), 2, len(JJ), 2, self.n))


def initial():
    return (np.zeros((5, 1), dtype=np.int64), np.array([11 * S // 5 + 1, HALF, PI, HALF, S], dtype=np.int64)[:, None])


def trim(l, r):
    for i in [0, 2]:
        l[i] = hi(l[i], l[i + 1])
        r[i] = lo(r[i], PI - l[i + 1])
        r[i + 1] = lo(r[i + 1], lo(r[i], PI - l[i]))
    ok = (r >= l).all(axis=0)
    l, r = (l[:, ok], r[:, ok])
    q = hi(0, (cosine(l[0]) + cosine(l[1]) + 5) // 2)
    ok = 1000 * up(q * reach(4, -cosine(r[0]) + 2, S)) > 253 * S
    return (l[:, ok], r[:, ok])


def split6(l, r, weights=(100, 62, 95, 52, 136)):
    ix = np.argmax((r - l) * np.asarray(weights)[:, None], axis=0)
    p, q = (l.copy(), r.copy())
    at = (ix, np.arange(len(ix)))
    p[at] = q[at] = (l[at] + r[at]) // 2
    return trim(np.hstack([l, p]), np.hstack([q, r]))


def basic6(l, r):
    js = np.array([0, 15, 35, 60, -20]) * S // 100
    ts = np.array([0, 23, 50, 75]) * S // 100
    J, T = np.broadcast_arrays(js, ts[:, None])
    v = J.ravel()[:, None]
    t = T.ravel()[:, None]
    a, x, b, y, z = l
    c, w, d, u, h = r
    E = Arm2(a, c, x, w, z, h, t, 4, 1, 1)
    F = Arm2(b, d, y, u, z, h, t, 3, -1, 1)
    p = np.concatenate([E.fields(-v), F.fields(-v)])
    q = np.sort(p, axis=0)[-3:].sum(axis=0)
    return (q < S).any(axis=0)


POLICIES6 = [
    (1, 32, 38, 0),
    (0, 44, 0, 1),
    (-1, -64, 0, 2),
    (1, 0, 21, 2),
    (0, 32, 0, 2),
    (1, 20, 38, 0),
    (1, 44, 38, 0),
    (-1, -32, 0, 2),
    (1, 32, 31, 2),
]


def sides7(l, r, m, t, kind):
    a, x, b, y, v = l
    c, z, d, w, u = r
    check((l >= 0) & (r >= l))
    check((c <= PI) & (d <= PI) & (z <= HALF) & (w <= HALF) & (u <= S))
    check((t <= S // 2) & (t >= 0) & (np.abs(m) <= S // 2))
    E = Arm2(a, c, x, z, v, u, t, 5, 1, 2 if kind == -1 else kind)
    F = Short(b, d, y, w, v, u, t, 2, -1, 0 if kind == -1 else kind or 2)
    return (E, F)


class Short(Arm2):
    def joint(self, m):
        L = posroot(S * S + m * m + self.t * self.t)
        v = self.dot(-m)
        k = self.k
        err = up(L * self.err)
        z = hi(*[up(rad * joint(k, 1, x, L)) for x, rad in zip(v, self.rad)]) + (err * (16 + WEIGHT[:, None]) + 15) // 16
        earlier = hi(*[up(rad * reach(0, x, L)) for x, rad in zip(v, self.rad)]) + err
        return (np.stack([z, z]), earlier)


def fit(l, r):
    for i in [0, 2]:
        l[i] = hi(l[i], l[i + 1])
        r[i] = lo(r[i], PI - l[i + 1])
        r[i + 1] = lo(r[i + 1], lo(r[i], PI - l[i]))
    ok = (r >= l).all(axis=0)
    l, r = (l[:, ok], r[:, ok])
    q = hi(0, (cosine(l[0]) + cosine(l[1]) + 5) // 2)
    ok = 10000 * up(q * reach(5, -cosine(r[0]) + 2, S)) > 3265 * S
    c = hi(cosine(r[0]) - 2, 0)
    h = hi(cosine(r[1]) - 2, 0)
    ok &= 2 * c * (c + h) < 3 * S * S
    return (l[:, ok], r[:, ok])


def split7(l, r, weights=(100, 55, 72, 33, 124)):
    ix = np.argmax((r - l) * np.asarray(weights)[:, None], axis=0)
    p, q = (l.copy(), r.copy())
    at = (ix, np.arange(len(ix)))
    p[at] = q[at] = (l[at] + r[at]) // 2
    return fit(np.hstack([l, p]), np.hstack([q, r]))


def basic7(l, r):
    js = np.array([5, 20, 40, 65, 90]) * S // 100
    ts = np.array([0, 24, 50, 75]) * S // 100
    J, T = np.broadcast_arrays(js, ts[:, None])
    v = J.ravel()[:, None]
    t = T.ravel()[:, None]
    a, x, b, y, z = l
    c, w, d, u, h = r
    E = Arm2(a, c, x, w, z, h, t, 5, 1, 1)
    F = Arm2(b, d, y, u, z, h, t, 2, -1, 1)
    p = np.concatenate([E.fields(-v), F.fields(-v)])
    q = np.sort(p, axis=0)[-3:].sum(axis=0)
    return (q < S).any(axis=0)


POLICIES = [(0, 90, 0, 1), (1, 75, 38, 1), (1, 48, 38, 2), (0, 128, 0, 1), (1, 100, 38, 1), (-1, 32, 0, 2)]


class Line(Envelope):
    def __init__(self, H, j=JJ):
        bounded(H, 8 * S)
        self.H = H
        self.j = j
        self.ind = np.arange(H.shape[1])
        self.sl = J0 / j
        self.b = np.ascontiguousarray(H.T * self.sl)
        check((j > 0) & (j <= 4 * J0))

    def pair(self, t, u, v, k, r):
        j = self.j
        ind = np.argmin(self.b - self.sl * t[:, None], axis=1)
        h = self.H[ind, self.ind]
        J = j[ind]
        if type(k) is int and type(r) is int:
            check(k == S and r == S)
            return (-((u - h) * J0 // J), -((v - h) * J0 // J))
        x = -((u - up(k * h)) * J0 // J)
        y = -((v - up(r * h)) * J0 // J)
        return (x, y)


def selected(M, upward, downward, levels, tag):
    d, e, a = levels
    low = d + e + a < S
    C = cap(d, e, a)
    U = Line(upward)
    V = Line(downward)
    mode = (4, 2, 2)
    if 9 <= tag <= 12:
        i, k = divmod(tag - 9, 2)
        return low | compare((ROOT, 0), M[i][k], V if i else U, C, mode, None, U if i else V)
    if tag < 9:
        i, j = divmod(tag, 3)
        left, right = ([i], [j])
    elif tag in (13, 14):
        left, right = ([0], range(tag - 11))
    else:
        return test(M, upward, downward, levels, mode, 2)
    w = main_slope(*M[0], U, C, mode, left)
    z = main_slope(*M[1], V, C, mode, right)
    return low | (w + z < 0)


def frontiers(b, which, plans):
    n = len(which)
    check((which >= 0) & (which < len(plans)))
    size = max((max(p, default=0) for p in plans)) + 1
    skip = np.zeros((len(plans), 2 * size + 1), bool)
    for k, path in enumerate(plans):
        skip[k, path] = True
    f = np.arange(n)
    h = b.H
    l = np.full_like(h, -3 * S)
    key = np.ones(n, np.int64)
    parts = []
    for depth in range(19):
        z = skip[which[f], key]
        keep = ~z
        parts.append((f[keep], l[:, keep], h[:, keep]))
        if not z.any():
            break
        f = f[z]
        l = l[:, z]
        h = h[:, z]
        key = key[z] * 2
        w = lo((h - l) // 2, np.asarray([S // 24, S // 20])[:, None])
        b0 = w[0] * 4 < w[1] * 3
        i = np.stack([~b0, b0])
        key = np.concatenate([key, key + 1])
        f = np.tile(f, 2)
        v = h - w * i
        l, h = (np.hstack([np.where(i, v, l), l]), np.hstack([h, v]))
    check(not z.any())
    f, l, h = [np.concatenate(x, axis=-1) for x in zip(*parts)]
    ix = np.argsort(f, kind="stable")
    return (f[ix], l[:, ix], h[:, ix])


def armdata(self, i, f, l, h):
    z, e, a, u = self.ranks[:, i, :][:, f]
    y = lo.reduce(self.dual[:, :, i, :][:, :, f] - (l * WEIGHT[:, None] >> 4), axis=1)
    a = lo(a, hi(self.earlier[i, f], y[1]))
    e = lo(e, hi(a, y[0]))
    q = self.dirs[:, :, :, i, :][:, :, :, f]
    pen = lo.reduce(self.adj[:, :, :, i, :][:, :, :, f] - (l * PEN[:, None, None, None] >> 4), axis=0)
    prev = hi(q[2], lo(q[1], pen))
    last = terminal(q[0][:, :, None, :], l, h)[:, :, 0, :]
    return (np.stack((hi(h, a), e, a)), hi(q[3], hi(last, prev)), u)


def collapse(self, f, l, h):
    rays = []
    slots = []
    base = []
    for i in [0, 1]:
        idx = np.lexsort((h[i], l[i], f))
        first = np.r_[True, (np.diff(f[idx]) != 0) | (np.diff(l[i, idx]) != 0) | (np.diff(h[i, idx]) != 0)]
        j = idx[first]
        ix = np.empty(len(f), np.int64)
        ix[idx] = np.cumsum(first) - 1
        z, R, b = armdata(self, i, f[j], l[i, j], h[i, j])
        rays.append(np.take(R, ix, axis=-1))
        slots.append(z[:, ix])
        base.append(b[ix])
    U, V = hi(*rays)
    v = hi(*base)
    s = np.concatenate(slots)
    levels = hi(np.sort(s, axis=0)[-1:-4:-1], v)
    marks = [[(x[f], y[f]) for x, y in a] for a in self.M]
    return (marks, U, V, levels)


def prove(B, which, plans, tag, block):
    f, l, h = frontiers(B, which, plans)
    total = 0
    retry = np.zeros(B.n, bool)
    for passnumber in range(2):
        for d in range(19):
            z = np.empty(len(f), bool)
            for k in range(0, len(f), block):
                i = slice(k, k + block)
                z[i] = ~selected(*collapse(B, f[i], l[:, i], h[:, i]), tag)
            total += len(f)
            if not z.any():
                break
            if passnumber == 0 and d >= 4:
                retry |= np.bincount(f[z], minlength=B.n) > 32
                if d == 14:
                    retry[f[z]] = True
                z &= ~retry[f]
                if not z.any():
                    break
            f = f[z]
            l = l[:, z]
            h = h[:, z]
            w = lo((h - l) // 2, np.asarray([S // 24, S // 20])[:, None])
            b = w[0] * 4 < w[1] * 3
            i = np.stack([~b, b])
            f = np.tile(f, 2)
            v = h - w * i
            l, h = (np.hstack([np.where(i, v, l), l]), np.hstack([h, v]))
        check(not z.any())
        if passnumber or not retry.any():
            break
        f = np.flatnonzero(retry)
        h = B.H[:, f]
        l = np.full_like(h, -3 * S)
    return total


def join(B):
    if len(B) == 1:
        return B[0]
    b = object.__new__(Pair)
    b.n = sum((u.n for u in B))
    for key in ("ranks", "dirs", "dual", "earlier", "H", "adj"):
        setattr(b, key, np.concatenate([getattr(u, key) for u in B], axis=-1))
    b.M = [[(np.concatenate([u.M[i][j][0] for u in B]), np.concatenate([u.M[i][j][1] for u in B])) for j in range(2)] for i in range(2)]
    return b


def order(z):
    return np.lexsort([z[i] for i in [2, 4, 0, 1, 3]])


def makepair(h, l, r, m):
    k, mm, til, more = (POLICIES6 if h == 6 else POLICIES)[m - 1]
    shear = np.full(l.shape[1], mm * (S // 256))
    t = lo(til * S // 100, 3 * root(S * l[4]) // 5)
    return Pair(l, r, shear, t, k, h)


def cover67(h, raw):
    plans, buf = lzma.decompress(base64.b85decode(raw)).split(b"\n", 1)
    data = np.frombuffer(buf, np.uint8)
    l, r = initial()
    past = []
    at = 0
    splitter = split6 if h == 6 else split7
    for d in range(40):
        if d < 9:
            l, r = splitter(l, r)
            continue
        n = len(l[0])
        f = order(l + r)
        q = np.empty(n, np.uint8)
        check(at + n <= len(data))
        q[f] = data[at : at + n]
        at += n
        t = q != 10
        m = q[t] % 12
        tag = q[t] // 12
        check((m <= 9 if h == 6 else m <= 6) & (tag <= 15))
        past.append((l[:, t], r[:, t], m, tag))
        if t.all():
            check(at == len(data))
            return tuple((np.hstack(x) for x in zip(*past))) + (json.loads(plans),)
        l, r = splitter(l[:, ~t], r[:, ~t])
    raise ArithmeticError("truncated subdivision")


def verify67(h, raw, cols=2400, block=4700):
    st = perf_counter()
    l, r, m, tags, plans = cover67(h, raw)
    total = 0
    base = np.flatnonzero(m == 0)
    if base.size:
        check((basic6 if h == 6 else basic7)(l[:, base], r[:, base]))
    for tag in range(16):
        ix = np.flatnonzero((tags == tag) & (m > 0))
        for p in range(0, len(ix), cols):
            u = ix[p : p + cols]
            i = u[np.argsort(m[u], kind="stable")]
            group = np.split(i, np.flatnonzero(np.diff(m[i])) + 1)
            B = join([makepair(h, l[:, v], r[:, v], int(m[v[0]])) for v in group])
            total += prove(B, m[i].astype(np.int64) * 16 + tag, plans, tag, block)
    print(
        "Two second positions, lengths",
        h,
        11 - h,
        "leaves",
        len(m),
        "cones",
        len(base),
        "intervals",
        total,
        "elapsed",
        round(perf_counter() - st, 2),
        flush=True,
    )


INPUT6 = (
    b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k;~TA#vj6}s;$*c;OhN6X!L8Tt<19*e$WQXi9D@ymC%Om%hY>n0LZ;YmBt`!b>D(dbzam}uj963NEh{>YrR}d#V0r=m-6%(`tDb=Rgz8b&Mmt5$6Qn^o3!mfVDIy>Oo(XGT;d7+a0FrQ+M?B&+FA7nm>=w6<OPNtz0;*7JxTflX21^7`cWk%{@hqv{3y50Njb05?-hziUSobCmK#8#_lA6l4IS50`RCbJcEuaP&;I<#_H-l2uQnn;ty>V2z;_O}Qc1WgV06%#1gOjLBK>U5G2=*l1IL(XSem_DG`+siRmz_JrKg-U`77_Udy;(Y^H};xLWOQEL!J|*5x(gdY%s5W?vFi2hvU%sGPX@hL6`()P2r6xV{DVHfp|)Hutxs~~=VKf<"
    b"N(%Rcjxz(&HgdlQ^pi2pn|=`_tAv}r*j#>43iue%x6Tj(QcDuARY~GnAG2mT<nWd1(g@9|#)9XMxGpl=ivg)`mZtb4+|THUrsvCt^VXSci;tJnp5Thnr%D(Jlg9qvsC1y!IIJcwUX77?K5v4#tCvD{kemcM24sn6FQ{qeoq|=MA_%%*Ie>C6gjR*A0oM3TAeU)I#~9IgC$`{YEY%~DG-)Wja{q^ur5vcf0Se+_uS6qrry=ns1oEx$zM$;#qMNe5dcps(a^Bw>nCP<z^~0lbK>T<duM8p>&VEZ%akJxKLJ~}(z5w!_H<to<x^7?|wSg%YR-QL($++iB-efcK6(hu=K~!<8I$2p$WOVSojAtyP&u2~VJdOG_;y>adsiz*J$UW*>dY;;eJ}gNO{sgIO{<N{Ju%AN%N1$B?"
    b";Mt}9i#N2CDnv!92OhkRHR^`u4D*KomiZT4*iaz!kb}JDY$JS`cDr7{rniQL8xIw0&Zt`;Tw!$L;2m+cu`KG5Hh0@t!W%|JT7{8a+2oSSe$W$ot*2kU<~ED4>`zszuLu=`_iJef*JIc5Q-JZLM0F&)*NW~h_U&NGar$!y-}aLfitTef;UGIeKBR=XNgQ0mRVp#mc6U1d`jomJZVlkMfh9&CXM6SS<FuKn5%bb4`QSoX<OZS@m!f54$6hW#l{s&Hd}lJYSL9-epZoMh;#N!imET>T1FqEdMHZZHgUT)5tW9X3{|RY0!gJQzm3QlL7aiT{DpWVsITFbR#(pphbBZN)XkLiUk8SKqP`;NzdRE09TRc%L+r;L8_|l2~X-x$G!i6iGR9}vRU9qI$QS%5y;rsW&^&xCOblum<"
    b"-U1n#=%C%K?URp1z;tq8G5^-fg<usIKC>4{Cu!G^S*nJ?nl!_(ZFN>DkxT1AOhl|p?VijS%`PoQxHXSd_??n5-<J`33W>@qdtN;Id0L1=xymmH9%RXAT_1FD)gdQ<P`mhe0C)p6f7w}vyfi`MgxUHc3+)ZaASHwZS$-P1fjIk!JiT1rCA@x4Kewd4NPm3zjEt^PvZaFy0z(T{)MVQvYU7{5l2goSu&f0RSLZ(h-(f=p-EF8dY^JiiJ5Pv)W}<jJW7Cp5h>jwQA2XQxM)T=cs||5KV-qgQs~O%tC?@6^T`^kF$*7VQ|0^hDuprT{rOv{-7Nb28tMpAd0fllD^fmA4UR9OY5hl*cLK_l0nmBAS9j8A3q!IZ8$LvX{cwXYFRW_b4t}gmkYWE{0)_ymJt0R8eBs9dV{1aP0"
    b"nV}4W5#XLaCD`&Qey&pL?-vYLb_MF)Az3hJJc{xP0jgN0xBcSJOYTO-aZL8}8<b?|6zIC!sGfgc^x*(n;%N|NxU08Z%``i*RiSar7R?DhxBCV`_$EmGtV_@kAIJOu@?Uk0cQa{;vhS>S(i=j`z&#q|G>^ZJ(dAsmSXKvYz;T6}M>kg&C^ojDkzvri3h=UCD}C{LmR()>h|RwmF{R{HkKb`s+wXCFYY~o(H}o?iwqLXbAUoa)_nHB9;)q(!eM?^mY(<fh$Dc7Lv93B&l>;Nv@5JzPWVa)FGrJRgsrY>!)zPfo!8UmC#!^^#QA>_-o%(lp@}i(eEowq+Wah7RN7qOzJVVT57KW8-BA9A5!>iOGPd)7w1>K@_sqIz)j{rvJ6it}27IF)C6|k4VBLE;t9Lah127J2vwpmC`"
    b"-0v{_e(bvHfgkC1elgMo<va1tu)Y>v*IoF9i273orvwloKx@6*YuyyRToeRs-0s{$ZH(OPq=I9n?bU@OP>^zddyt&JUW(&lmfL8{PCN9|!7{j6kNU*L{)IMn=-#^9rS;mxc>}+nkD_fqcNejf8UH&w8e^?jO?QQm*i2(kxgVPeC~x4&U7tf{36F{ebj})_n)@<IMTXFzEcG*%7kqIj(9v@f*6OS!gY&+6sm(75Ly5N+y4R;G5iNE9N!|J3dK%(a!+o6f_AyM|*j%$~)R(<B-_=|~GVL@A1A~#wY;b07J*uVJ+}N28)UCB<hv@T#f>kYND6zc+^SQo)r{XOV8t8N5$dK4<gQDDCSeOQqL+OLLPozB$xu+!GJWMs?IBGqEzGj%y=xxM4YK`sxqn6jPU==zHz*3jSn%who"
    b"WA}}2Lc+4Mv|kNL_V>KGyBaCHDz$|NMtDVV`h5dlQ6$5<1tQ}io(z-qz<T^K60uJc(=%O$a)0C=KOr7k?pRzxjzsHd5p_QW&~w2$A``XsQ~%cnf8`L$22K?UJZ9-OAq1fR>S^OA;0JU`VxcG@c!K!9@GA=X{a7ZM&cuzK1De5cBp_QKbkJa>tU8Q>Mnjaz@|-I3`qKa;1~|&C6(Nq+?_*L&UJkk47|A4$Od26ZQY=lSpwN}udx5f9F+)X_uXW3tUrUQyl(xZB@~PwA6qdef^i@#SG1x9b&Wb?EOl66P*yi|3Vj~9I$I{(Sye)M7qB}buz(iK7b^W9{>GKb*H!fxDG>RQIEI4LWH3GK!>QXl|lyqYCb?^{~cD}F^iM`yZj<a;i4h|)0Ay~qVNzVopSwa6DZhH7i@JJA1"
    b"B1dYL61mtBe7y%spKhppx^ofG+nIXZl|rd9itJUZ{7YT6PYix40wn4)n&=jpTx%yY#-Zr9G`7bp>1cQudgQUbcTfV{RO8TjIJbMBw%Lb_zYCHOOcP}xgOzyvcd|OD4w+SiO7ZpMf}f}o^x8)hAgI;s5&hx#3eA_MC35^e7tAv(<ZOogzY$`=6Tr~rk43*-qvNA(uX`4+Y;(9Bj%y<k?q@N(h+z-!;b*(eHzSLIy=Kc{<W&wOck`pW&iJ(q%uZ6S;Z}a$FiIwJEwDZ9p8xBJXPf52oA=n75DPG^!puvi?|$;g9t{Gi1{MI|tbtlMEl74pKBH{bd+p-VRdQeAR-B3hiX1v^A(6gYO7EA)|Ka4rc9}#?GKN|K0&Ip)<#TI#$#dCOz-+|c^|el!%(z-Iv3Z&11pN7~#(zue"
    b"uygp3i0^>JZ;tcnq+e~le*k1vo=|FLlJ$w&RBN8t2HOMy(uD&C1E$~*ty0UC?PS9B;?&s<n9EBkt8(L23nPyY2)PRUE@HO4Az`cX3c%cfP1$<t;?Pry1Nwj2{OGl%r@Le<UH6)i&(z|E!2iX9*VD#Ev>T&tHn!A>#0!1xiL4)A3Q{4CfpZu#-OAlSxmo}r&I%}E$<qI+T+3Y(3)`9YyrY{8?YCA^eH1GPkCZKlkueFR>?Pz@v?};xOV=VL6yaJ4gi=4`R+Ar^A)llV!{2Noi`5l^q3LM?otF%id}8_YqS-cot>}v4DSI4wgqIvNv?~*8S8cL^<utE0OqyWo4MjOM8p^RO9C=${Uct7iXBSv;IKB(+t(5mj3Et^=Rdj2;?0CikXRcXt@58A<))6L^ci-l9^*`0iysmKW"
    b"vUd|7F#{zLru=wWsY><cC=MRse~>U4sJnw;!I4g9xlv|4g-4086bbL@Cz7?{%6yZC<vYv%s9n$CNV<W))I~&U&}KmLrX&I6(|QO&&=+ex=yFlgsxGdq!RbW=QE{f>h>~GxW(WpS#2*rr`Vd-S2<0aagNSMp?hl}Eplz(!e$`71-x0zggnkIDPEaLG_92ChYcT$u@$q}6W=+moRtnV|7IhO7<&ooB^WsrK-GqaGw8nCK{bBP_x+>doXz8K^<fL#%E<g>Zau)OwHi^KHlooi0-7PlFt#(eFfgAcY#q5G7&OSv^UQ2tq>uz;7B$O=sw$cmiwE{#@YCLBR&#<bi%7^ONQdSlBLIF)2g4*v=PE8rTR*y=^j-Me3G#eaKEE91g(q2&H{jHp-J<G)ri#?x|GX85fa776$5j*xG"
    b"ylyxBT<s_0(!>26I-*P=IDla}D*)VU`BRT%k4RJ|Qzh&wtSvN&EU}DGncH>s<HeKn;z65z1w~!4++F*pIE|q5JX%LVo8yEuyegN{pO?Nr=x8xum)(i};y@4?o3atBfW$1Wd64seIH?a+gHZGzM(2)W;o}WF7PvobY?}NKt*;9T@V-o)9}riG@MLhajifFerjOA`1dLLGjW8(E5r>YOgJj8zMf7#?xyLB0ui;GrtoI8?@fw}Yfd1_tTTRexsDws{o`AU>%aKV$`1rIl4D8|VEYU%|9VFS0ArrYeiAKhQ^|eO;3G!Ac%?W>8h&|3vbkyfVCLVlhFTeoR3*E&C<_?m6V4S}cgxS%0*NQ;ubGX#`S<1yeejZrWMa@A;{n5U>E&WY)&($BgxT&nRpl5<QTBHGAF|nV7V2tU$"
    b"(dPBat9`ls5xmxIg=p!a3PhTv487ShJ9U8diC+)o4`#1byklti&IncRmlgOa#mYTpQXoIQ;V@+46#ZY_3{dSh@!ex#X-1I8!dwdy2KDV+<Tb>?Oxh)bLaK{#>YY@`7O)xHQuK>%5C?BzUv?jz@NP(g9B3phPy8HXfzmw^Zvb3>i!A5^#=_V4r=cymxq-fJJpe^807FeKsZ90=fb&AD`H7_Pt}u(C)8d#)o1dWfSknOEfbh$iqJb571CsU{2-~bW3<xx$qG7oYcTYV1ycKk**Ya3r$^v2K8;O`Bg3V4|9iuFhNJV3)p5103t@$S)0BgEg87|%ST#GB!A$A4t-#fj}Ky{7Pu914<#p4|>0ax`HsO6#b+Hr2w4Y#f_0s+Kv4%h(Cmu!AXdLX{zD>uSeO&ad&6kexd?X~yE"
    b"AAek|6W4+Opa&a>Em+Jz+JLB$9h%NebZmxnLG>VEi|PV%o{mi#fY_LQ94Mj}g<wZ{H}-M9Wc85N_D&p^#5Q#F{DH{jsr0~_NK)4UwMbiqO#zY}+FgJjpsR{XY}STVhf23?NGDVrD2$05E7gLxfmdw<u*^h%O#mZcEK&qc0mp-(28~nLK$J|#RjnJorSo<MaHv_{eVdA`b1WL{XqVCEu0SpwXIT*yEPBsz={wngHPV!}V)9XGQl;SH=J_CL%8v}jL&U#z=?)64Qq7q*BA+KT1OlJG)~D9pHW1oxm=Iq{fjY|!$8;(ZoeEcTc;hXzchjc6i#j<F8C_)2m%&1GFQ^a=p;k~5Rx&j!nn2Xfc-z4pdV?;jQMulL8DH0%gJ~ulI=;hn4vMq$c8`UqK0=-E&vv1o)B76Gp$};Z"
    b")=%j6B71I%hT+~Co?x+*HC=;oAs^<5+X@@=T{jEH?jf#x=WxR{VTkN|7o`p(9OS<;AG}4`g$n-E3kXQF``)=)7TIQ6|Botf(ZN8&?=u0hD!5ZHGlhh)YhRQjKX*eUHQn_2Ms7}Db)Am$62hWK*{Ypj{A=iL7-?e#sUL1#*9;N=<?`;<?&!49Ra}|2il>E*iIb3BUAKXc2F+^Rvecw&5|9H*l<6ewpea)T!GVH&5+#t~hH<K4T(!lJGJjoT(WY9TkMf88!ER`q%Xlm|Gi033csp1<yosTp7zBYbIY&fv1H<vlhZNV*sE#@RK-`V8Lc`6MqgQE}jcU++4KS5JCC0qwoMcK4GH_~&roG(Rzu(u{>jjeeS)V>~gj7JNe7$>PlCi*0on`jlVAe>b0|ES8rLX3#8(1~|Zf5L^"
    b"+0g5mc&aZ~qt!fT%j1+fJC=K_)961dir3|*G1OaGHKl95dgH&>0GtAc2*(mRrz3BU&D={c_k?^Q*)@e^Oj+*jHR`f5lZjE-Tq)>MZgX{Bg973etbggrtJes^JfB=9+|QPT(7KVnvZ-$g!&bbES1REEZuzSquWz-O=_%YLH;8A19m3IkXR$6IZS;>Pv%%tyBhD~7)SAeSBVX1O`E<)uot3ph&1$1|e7U}iNM#4OzFW7!b2A|zYs2QQ<vpJl?<-!;0W@P?V3?cEi-tkt5CC63$1xkBOzy|LFV8cXWwu#JXcdGB=TeMH1-gFC+s--Xv<rkHc$t+W-&f)Io9Japk$cR>pw9Jo4N*l3Z|G>|H!>I!$bhesnHu|@`93U`0zXBg(#zr+j~U3V6>)iBI7@Sua&k&32P{o1yW&Hl"
    b"5|vZeS!Mr2gANm&FnzSKPnq#+H<s&`$tgp465z25L7a?WQ~sBDBg@8@HAR!L5QxbOaeqg;o*-Gp1up+AI_4+lA-0w-Tb{TN*S>@UYqva~Dmi?H`@s?BZ-l^^!F_P;Zl8{0j{85F`*IE&sPMC9P<-}(C<yM=<E75@1Q)8C*7HMBw4t`WXYu?%U>NV$#>H{uzL1K{Q6kldB@MY69U%z<GgQM$y>2*c77o6zgHH5Y386Wvl!W1UweN`o3K_Yu^{L_)B3|6)jdne}kQ!V=lUz8zWu#>eItM?Lg&?0>bry*Lt1f_DB2~t#IZCXUDwGIrKd%<12GuyTbHh}7@jMgB#n%vk9}sfB)FRvr0fo5bpF2`lUDNCSNiGJYoY4QEkO0Srz2z%!9E?_GVC9qOWG(8Gl}4=PhXyN%LZWi_"
    b"<(dU4L&nYn#E(W?`=N@wEwS<$U^r7r80~UU`x27$C~sA^1AOTI7}gAo523@N|I=g2&lnG4&Lwme`(FZ*4;pP5JSy*W?|hz29mUb~Q{#%iu$hsWEkrfp-TW0~^Wm}Z0kRMaBIp3Irc5zjb|RCyn{$6oS!(SXad}xnD!=i37}(%7wY0zjj@iQy!fWnLtlZxRrN`6Ld>-v#ebP?Vaw)l#sf=^JZS%-R<GC4eW1RZtgSSHls`u)r&1l&S=U!dgg!H$8xiTnG{AGaqjAu!mPCsmVIeYGVDBa>LJXlsmW>9y>(sSQ`C|eFZX3GK|p^+mReo}rMcfOOYr_sLgh8OWZx=1j~?=_x|+$}b+EKI(^CZ1as^B!^9g%De0#L82ul{m9k6%nnppKI>bL!JfhfJ;#&=QO1@usL695Tan!"
    b"l`1t?z$4YFk4dN+cF!!IB!LN$^h62?@Bz?Uog?5si^P(PBr@Pxt*S&{-J+#54Avy!7X7BpZZP4LISEaFe={#Q{-JMU<_8+GY8)l{h7CY?-2HiZfq+>jFWI#WCm*5FyHZqNf)hNphr~^4M}}LHrz{Ek5?Qj)0QNeTML-yAG%Xyv17$baC^Qya1K;vdzVjEspoHe|mX3TZ_#I0h0@C=bUUuS;&H=mKmlIYbG5ERngG+I(BCM_W2?$Ft@g(ZO9AyzAr7YZ4uT^<NmaIY72a-AdIz{Dq*F<<kB6vQoA(}AIWRW9Uqq^4fG?_l)dG~aJtxRg-+!ebskVuVJOiM}<sLdipry(}R_Cq>CtZFwh-d=dBhF|cMzBNuceMK<(uV~#Q;@td55Bnx*7c~~UbW;T+$3kW!*<{wIwR+_s"
    b"uB}^LS-k%u_^L>(B(RmSiFd!+RUH)AdEfMbSF=*VXgvY`&g2ePj?7Xq|H`ciA=g!<%0cZOwo3&5y`a;36<=cS{u&dCA;e_v$PM`^8zC8<jkC1IBlbxm^ctxVk^9cClOl5uPRv1-A`xe4fhJ2|%s@u5BM*#OoRuCabq6U7Co6#(<Aj7s#iyrvq8fwMtRRFI!ML)?&}haiH3`nRC5Ldb&yX5<q3$z1g0iRf*hINw0HWaUuMEZA8(E9`@2MVH-mVXEMoXJD_L)98VNZ_*6mZ3`KG{ni!&h=$N$aQ7U|MxY3XWx~RZ$>sTa>NL&%K?_Diq_<mO8OOY$E52XOhh)tsB;5i60g1l6rl9P^{AAGhY&6@6~(rJSHz7PCa*m{`xARXW*ywW9Vcox4DQd5gHMoMyMLsI=3SbkGTLo"
    b";zI|C#<QgYAB~(1iXDW|+bmekkqgJ917b&H%4#E&jFj8e3rh5=;#FZaVvecKeOE;yNqS&A32eJ*jtxNea`ceJ9}4VhDhcu+JoLnko(|^Bt1hOPnQf+lWB*E7)37ogIcyy33C{CEDfTYI${%WQyUj^=CO?4wRK?i5uH+L}1<oDMIRNX#KOY5{c&sZ_wv61Gz7<=JJk}Wn3MZy5C!0gQpnGzh!$#LvtEHMHP?C7k=bYeq6(iXeYf{BzdK2~{owv%W6QG~32ypyfPQ9!l<C8yUDip!X+I`BHjxt@|#AGY82{7pHu}@Go>mGR@&_J0MV|r-7na?#NV<I;Qe7g??PjWNMNsJy^+{$6P89l!V;eT^*74`75(k^s*)2V@tO-=<Y_P=X(>{5!UJ;I(jhcRl2dK<#1_u3}*lHqRq"
    b"J&p{7?`#4=Ft*Sc=9U!dQ)2#pXAl~V6Wp(f<0%Jv?HrVfw_>M`WnzO3d>HwW%hnRh-iosfgPZ*y*7iC8=|)+Y_Rlqqws&HAN)C+W((Dk=dq6*f$TJGFP8SEJ;JpzlFMS)4GZO;IE%^GPdP(f^`fCX;$dx%^2II3)Yx#o<D#Xwp9ca*<ft4s@k<PifsX>gD-jY+c#8nF}N@~Ens@x28n>cdLMHo(l{Y=<QxkW*@O$jU(TZ<=ag|_Xy+?P;iqcKMC@KD@s<N8uPe(m~{9ydSpN>I1Q8sQ^S&o)IqnQuox2y?L|ySsp8aHIQlm-J`4aKu3kL4hnLEv{@Q9ZnMtqJgj5pbuc6s-GH=IN#}<dMLoiE}uL~&cyNE<Z<SB0yjfgYN9^M3yT<zjvs>qZiNBM6$M(2`1@>6rt5ko"
    b"12J)MWzaP-*^mD4XKFl<rqZ-Q$ueRxI?81HC7*yDptm4jG1HIZzJNvwuHx6EueQj3L7b%fXebpsJM!zSjS?i1R-$eXlSWJk!?F8KKVNS?PT+TmtE9{<T(H$ATr5Y`4P>#ZeH;=r=2jspvl%GO&wnywE8uBVF=9B-w3m{Yd>tolwg(x1{+d6*EqXRuDlA0-5uv58x@5wm>^U!a&@GT4b~YaoPp~&1;$5DmzD5I5$?>8AwjB2iNC8Q?3Svo-wHjx_N%8pPR1(q+;s4|B2v+D0L7k|E&6!hOBli+rH97ETm#Nt?+)m)_mK1`WwO_e0432R->gQ29JlOWsU!(zBozCh;x2*`LG7Isb$#vG9$gn9uvp>`}@j$T2a#`1{Siom87dkvHNL@$lR$Jd+XVn4Gph=X?qiJn-dbe$c"
    b"<2p~tl04Ntd)#+|&K2Jpbx@n0%A8FgUPxQ>QK};6noX5`Cu5nr>^jz+u(^@_vL-z0iuLjf%+6O#uD{6lVJatnc~Ay<ST%*pAf_jsQ^)jny}uXPrjP*`@5uQooieesp1*7OhRie1v#qF33839UG+jceZaCPL@b5nYNzO_8_GyXU2h!e#r3#tc?#$XGXudq-Vi1f}!GI5qZ`o?orF=x&0IZnMQ$>>IhwY=wTI$`DJFM%b2HxEXIa0-g;lUe<<tzt$y@S-GqvH<#V?a%Bi&Tm#WeM051Afkog{FI%#eI&4okJ92#<<hYFY2mdQuOh5mIJ=S^O)2TJ`~iYx9YEa);eL9Qjz)}>azh5C9rb@#KZ`Laf#&Px+ar~!1JdEu6HKYkSiPBA&7#Whw^fq`u8kR%n+vGg0B)n9f9TG"
    b"*E<u5=+|EMHQVLetTw%tBk#m|u`}+jKd#PB#-at8L5s>URi-vAq&yRx0Il0X8(S8<h`q;V;`9qwjoDbvdya9tOqo&x>@A&IsMn|QEwScw2$htJ2Pi>(Yz&z$JPx}Jv?^tjmltyMlIbBYlzt&2RQoj<6Wb`GZLr=-=+PNuZ)hUX>>UkQbPkYM$|1zs25evkN)srtzCWG<L}hIna04EipnlW(acAIR!!%E=jdBBMvFn=U@|XRS%~xeCSx>2clEvM$wh*3`gGWW`=uYK5tz{?RPsM$seX9=%p51p8Z`0u^5_<r3O~8G7u2#}0;tW7`Gp}BcHhX{O)<95kEWQI@&VmnIc7}u%pL>0n#-NZnZLgjz9m~ROs`vcqIe8C+7n<P`Lz?E<8e8oiy$K!yRM;G|tnzk~lwC8~3i<S&"
    b"5Cn*nGU>Kl@o2Qa#1p_b>fR!68d>?iiyIY&+FF64iQ!<(=GhasHO-c(M*8n}T3{#X%}rB=u2S{Gn^f&y(RM54ULPc$JdDhzY#s>uW4DK@jNYGl4mE>=T@+ewYV8)0^z@X(yz3A>qhh_6FK>R98d=xN@u%JYDewzLF_ii)u;UO|38=u}?|^l?jB;Lz@ZZRhKlCjO<n2|NazaF|Op-)b@&d_U$@jM5RF3VpD12Z;<_-sK9)0_oc8k=rf^_5<g9ynlfgVvcYJkM)77>FGFP#=9Na7LtR*oB}oS*hmV#uCGQnt>w6-fhlZT?rZ_Z$(8$Lwgz#20RFhbp|K!DS(v@KqJWFbPIJ)5C6lFK)7n>~+cFFmrcX!AX#Dm~|ZCfW;NJ|E`MYM?ZdOx&4haoT4KY1PGNPXkKf@RF_=C"
    b"6trTffZuXh(Q+t6F#g}n;kz{GP3#+jl1^UEO@EW_=FZ3m*<K|K3Zp3z?J*nUu$GR>)e@%C#)Oi_PrX~#Y49Zdp0aQs=iiyW9J#RvuwP_gBUca?v{l$pS6+oxOd&WPj_Cr+kspy<sA!PHPmnJ$;?-D_NdTeP@Df&)FewC&y*$`jxQ!Gp@`Ba50v|N{*PVu!ze|}VI{Is7KvatBYkkwVObgsg0yk?5ZyxN(#mCDiaM=}6>o6S3Cj50l<4~aw#hMGphDe37;3f{)eWo@W4pw!EO`q{|@R`UK@z_;Qs#@trqjVi?VU0_;4BZ-BuyKEx=Xf_|cLXU!l&W!>JOZar<e<{Y2jn+@damzc$0{i(+DjpRl}LI?d7e9s(-KJ!Yw2oj>Bup_K{AZm+mmMUvs!$3_gg`df}Uvg7epL3"
    b"T8>cFfl#vG<~Dp@w^ipN|8$^m%peU=->mm=-jKuW%Sh}HaxUQ}JJ{zxQXv6rcpy8K-fnnXZxHqY1Lp@vWOin_TZQW7d>r8Jl-(mmpu*DNK)@>4>imgyWQh!oFZ$nf0TXh~Z{!>p!o4QE|Fi2k0i)-24qML|vj3sbI(96Jc_S+(6D_KVv5HgO4&NXnA@@=9eip(ho|GOQ6RuB!H6cm)=%j|^hN*!VUhVBT>d>5dzay)ah-3$h%(Va^)8$VS1*>49osI>KdiJfAXhSYUr71cqD5)XRudZip{?Y?3>6{QVY|6^$#~Me>LN^Ouc2qs<lYo6yD6d(gT+)5-a#G#bwsZ%+M=ree0tP0wz6p(t$NPvD&Qr*Ps=eL`n&a}T4dd-yfO)<4HsZMxpep-gBS3(&_H>aJ)QB-g#mMFO"
    b"F2wiffyruh##C*;<cRcj7a;4xrS^~JKyZ=10*P32d-wy6D|Pxp&$){HoEKZYgEDkLiY0;e2lx=A-+Z*%nTV+HDwgx{Nn}42jOfbLbpx!cI-D%M-JPW=sZ$Tj&TGSohpiB8V(cgdbNg59pxX#iF9@&cw{Q*v{@4FJKrZ{!7M?(KyW5I+Fxv|mscx#_F@;FkIz0$Ruos<xdG;K#^}Eq_0Pxn6)Z@C{{>&-jJ3-WZ{Y-#e;95QM>j<y8BD17}`p56}tSqGR44Z8Iotg(2Zwj_?CDhM@@FW=LYNIxk46A}6y6^gbnm5_#)1EPH0Bif||NnhJyDHe6Y&ww!1H-^kGSD{zPAhuMg$_t<^n<sTkrQSma>bc!uk1p4mg`IwanF_XEMKhc5IGM$B<}00|KYH~cR+@H1A?8w$hU}9"
    b"C-Ca(FD9cZwn7?MRFj56PYYUyrzqq{(z(*2r6qQzUwC{gjn7dYdR70>d0Js|Dc7NV>~2=R(pWd#YMOLd`WAoiByJqX8${?-zq?P*0Pg))3v2=ReSjd0YPuQJ(=*upB+e-0#<yiB<<_1<<4(>YD>;(@deTdAwL|lYor5qMgBPusW`#^?ba?FAMxsjHXcsUFA;T8?ro|sy;v7*?rW7pJ&VK{y@4%Jvya#c8gD_4H^v>yW>Q{RPTwmBLAV0M7yKU3=L|CeAW>L$yH=+gPWP}jrjd0NB6CnxQDwaZDUs)zA2C}+cO7`e3Me|N!CO1i3k3qw?Bg^B)8^%@-i(<wr2WKVP$&wBNvMj4f>Mh6tG69upLEm_l+@{^(T0F~R-+qC8hj#Ye@C7d5?$w!Zk>w@9cV<=|3<4KJyM3nA"
    b"kYZK_Uq62T*1O#99<ZBuGIo2$>`bv=BHaI5D+p9^JgFHCPCso^N@rhgi_?K{47VFzHWJB@7ppn=wRp5r44F7-r&q(_tnNBIi*TuScA$Hg0&wu>6+-|o9!Ig@?fPDUGIdR_wSFF)%#bdgsSuH;N4qrR^&UzCr|sUl@>GJ-<0j(VR_W|m<$YbF1Um8w+d_FxNHAoc-S1s%c{t0aHCSBStXG93+fl{(_#t$Hly{CGi81VqNFOa~;2KINU?RQPxNhMxke^p*XQuzeor|c#4Lf#zR~WHbz-~&dLW}uq?5%RP@%K>I>;?&!Al0@mQ~9&SD}!_@I09wy##VqqgRTYnSAL|1&ykNEPg`^;EpIQ`p7y{|jH1ym<!>unrK;zHu&Kr(#DfXSU=XG8Rn(EN@4f&8SM0o=nH|=l1)lzG"
    b"s1lsx?z!nLH32rweWb^ojiQg-lSN~6ZEv4zz1(LWg@D2(Y?I6Wx8$sUeSv)!j-gTXOmNOa)l#%{tZm;5o$!xjtr&uouyz}hL>qGhRA0c5`bWf_gC@TdOmC4FUFiKWEvYmPz$bO3db#`01(X2vkPe~6cxL0ySH|tbPH+4^BA;2nm*j~eA1&&)ka{3Z_1(OXZ@Dk&qs@!FrK?@Xm}cGG<#WcW9Ca83DyYQ1!7I88UsDcZm(Ik}(Aoe}w9|GmrsxK=J>z0=L@WYVNnur%=w<+UtPzhVW&pZHaDpBmgv83gmZ3p}z(n%D2p`H7n_yf^+*(rWe!@9vWvI_~oG@K=PnwHyi;NK7+QqI1y!bDDKsJM{=0)frTKaVmiB`!Yqc<@_i$o1R6vr1Nb>7{<604XDMgs=yENA3JjQH!T"
    b"SCNMqN#|K>XQyleLh1~Qy7*Q1?a{zT1iUVhR=!}zG(JpG_LgT^9GikZWVv|62U(NDN>!5Sl=#|Kje(En0YR&%zEo0vlcX~@@V@w>s{eml1jT)&CvINo>4lG%!Q6zQ$i+9<ZVY2$C^O4j8~@)3JiFM(v9lXxVK3ZnJe;-{)(M5#Obc>=@GoFL)zK<Q!Rn+b=_oZ}7B9DU<DWD<0f=+B;LBCw8Kw}LGqXo+6db^(Q>?rG9W>a|q)hf#Uz9?cf>J-LIG@eY-l0Sv%;8$VbDB!;RMx3;jt2j?8g!!;odH(M*Y?3s1Kj#X_k$<7ZLVE5KtFN5K5k6_Re6JX0$w}%-WkkWvEPlSTmIsw!!Bz_?EawGC?r>0Yjr6<n$-P^ng;Go8V{6gG-6iosHhm<&s3$+jsFAI(C*kz*?O2h"
    b"Kk0PyogFcq{0}Z1cq8Q~p9}57hl@W(D$MXvBUh%uiYq0D=Yn&8d`7;02BiyZCR<2T;1OI8h+3^l8dJ>=YS`@%*mTD(8;{m=`HLJ?aXcT0S0=xo#L=5b#=d-|M>M({x-cZ0HTs5_8sHW)>P${eg&Bou-+&ZM=}|`%#RGF2gtO)M+`{558S!m)w5>NKzww=(slRhnnIu~7hf1Udw)GvWUD8W<%*fH$-(Q48lR?O1*2?HEP3-tAi^;jb=weVIf?~2zB5a;UF8<Z$V8HqA=jh93wgk>p5kdBROK>(jLCpgRKB{Ya-bX`srEDjLx9Y>YpN{0xFTwU91W{gmOeHP_U{79e;Y;G5UL3Xj-(YsBXjSM3>mb!U&c)w0_|{`~k40#B+~WUq2dUNc3+O!R$dRxTJo6bR|3_$PKT`_3"
    b"zN+e0HT~F$chlii&pVwHO%9`337J(oto2l8me`!c8{O2!Pme|6`rxM_(Vj724$CEwICT;~EmF{WoG|rQe!-kFzq#U#>*GQJ)W*$?q)tXd>Q@gXuDZPUuJI)&1&5AEzjq0=F9?h5f{Wy(FY<vxg;_HE`3ck+bHJ{~M=%C0XDR{;!^8TxSCy;^^PRLQb-ar>C^qD(vHzJhD+hmoJ6|WW2Pq2@XDip$`;`9_8}lzM;KH^Fb)a!tnB0AAst<;KC&l0M>xPNb$l*+l+ilv|@B`uGOxV)aj)b{623;7*3G9fYLe>o!HWXqYLMUQO5(!<5;6)tac9RFT1veluzAk!WAZ(pN-(c%`YVw?;NNvI8fy<K2piUw>!OqVnBo(*f)G3~YZ^pSz71~+=qog^QGFeKQGCc;L=Zn^==^dK5"
    b"HF+O}ed&^t1GD(eHgmC<<Cxf%5Las#^JC{Dy5`}A+|}R1stIke)-c^mZ`j(IG|qg~GU}uHcGA)I>Wmpxa2hHhvO<VdZE^-eERe<V36NbMWgN=p)!W9^7<-?p>GIadv}bbV5eMX9>y<hGD9`JIx`a2xrjb)79J~7b#*G~r<~+<__AjuEXl`PFR$!*5`L~bgPAYRiZQ#m2OOGd~x!i^3SdZ+`JxyS_K<C%B)V-mzc;iPEG4q)BG<T>5z=ba~8Wi_KBQRdQEjE;)41g$jsiXsSQu%XdB&^|%L;Suc-S79i(%Y2)B|NKJHpRz4YMjq<#}A4k7j&bXg`x-7z0>qZ%U;sY)W_2GVSO$l9rIqqe>b!>y|QT<sj^0UHV6`>DC7P^R-w=l6*k5(5`6>&OuYz*vPZ_eD8K#jvx3;Z"
    b"fvi$(d7DQQ=8+6<7D}EwH5Buk&_bjqjz6~85msaB$!@#tO>TunYqs3Bu<`oy6&cOGAL8zmH`fQ~(dj`)y9YzQ?^$aVQjGhN9{7H)ev|~iuzgiYWwp_OM^TYHSJgxy<-vI+-ssai<3>?IWrG`MQ#jqJ_4$P=1{~9mY-Ow5@-%-V4PPZSn!pl3>oO+0XY*_CEu1f2ucP1I;ddH7T2SRTQad!baMZbAW2W^{95E!ee7t4>de$tZFV)Bo2H96z0zNJ-G4m@LNGoM_sz4fL5!yC{ya`LAp4<-ibhHo|7RL21PFuCmQPxyr194$cgdiIoVy2AAJH2R0jr;AatA6>*0`gf=K?0*|%P1@IDw<=wb_%Fsmq;gCs@J%PS4Lhm7)sbG4<B35V00gE(suPAJ~vu^lq_l<Bi79h*S*Kd"
    b"s6FY#LwQr-K@rftUNyT=q>dB^u9Ek+>`H50mD(SlX=_8r47$PP+%I!08Z#iPgFSCe%8S<{vtqaDZz`(Ws3Yy0yGsGZ40}mPrI}0ag;T1&uN}MFjJxiPC)gHtCu}Uh+$Ul%<nWZ9-oIF|Ee{3>GfsNy-XMCx=meixc|9w>eXULT(ed7uvnX>XWEeG)M}Z+>d{29q$w>{)S5gSYW(7ass@i-AGwKQP2XA`d-v>j^OlU;~&Y=u;5ImK|09PrmtAP7tBG=)TSgirkL%v&-Y@xzeUY_G+=R8yGE+kS(45sCp>!`Uylk0}{bTW0{Jy+2dO%r9D1op`7sIs%*pU^ng_SMHDv*`^!{t^$Ei{$8(c*9hxJ94p_R>kbP^MZwdUewP+-PYH^GZr*oz#>P1#?D<)PAqq&-LB$(&Lx`&"
    b"X25n`69sbAviKCYn~aIRQ>;%&R2N$;f`+wRn}1<rY4sNKXi|asa$h_TvE81x4U}h1-|_W_9H`4S4kXDuc}O%K(z+(uGKR=~6T$zrG2ZmeY{R4-6(S~5I9JRlC@Gh(u{I0dkow}fI83S?uutYisVyU!q|Y>vs*euT3;r`x+9sVlq+FdjPkOo?Pyo{HqFgM}=6$3G?my->WME|jW6K@dwhl55Z*hj@e8K4-z%EWJP!v4#A|a5SyDSaT#kvY+`-Y-;MIfKsLrn^$GRz+4AK7V+?{Y;fC6>}7I=<snUkpprRG3T9+`D+r7vs_w(Y9+)f8>+E9CEGLB4=yQyMeK-lA=Unkdap^wKGw%vY>U=#Et010q~YPgJB`)W|1YrQt3*4IkWs;p~HeldX{u#MaOU<D&Q9q2K%GZdUY~I"
    b"!bVXMPZr0ko+DCn;yb%aaU~f?n)=>etQx`&Q18{0^nR^hWJBYUd{eYN)rz@rBv}qnW&Snp$}ul73|nAz9mZ$E0UEzTx7NhkJ$^{58jde@OKtA?%sq>osJmhGEUG0^Zoh+aRAb57s2a%gJOUE!k4TP^(z3$dSF05Nf1&4IFGSm>td^!6i9o)B&3ilTy|7Q7S{|Zu(bF0lUc^5jb8{jq>=16QhA`7?ZEG{_h+Fj#Kxn(y{4TM+Zv`#zYVdbIaBjihVtYrz%u#aQK=-Vr%YNdL#$9Jr)tn8)04x#;Jpn^p+VcV<=1Q#nY3nY1i>pnYTP4VG-K$2QzE6~|*VN$demX6|#3lOJ1>USG)|gMdV*dsV&E*RKiJ@BnihQs#cmt^(mjC^-egLvy42b-c4SSR=>T1Z{n#}vMg#&^3"
    b"af%<J%Mz73|7OKgw-({g;de#YAsmNx<9fE2Zjb9~$st%~2=$5?TE=ycLfTAt3RTHIGkVrnj$QH)w79@=#f!~>CVSa0f@yTkCE&B}(n@G}1XtA9IzCn5bP+-fXCnU>r$`UAC)pxGtrGkoR|QArY1VwwP-z@XQOlj+5qd7ypZZr~s(j;-VqZMh9Ntk{U`SJY37c{7s)!B9dqifD)D_(euP7x*z#jqgUX;SzKZ9QM=cMFX7N(>0gR^_k0jdgt;JaqloQ4k>Np8d-QkO`5rA?WyMzr%;R}bB3?g<olW7xH0o~%N+b&e^5^Rp=&llH2A<6*y*Wd=Gl%jP&;I5JrU<Bpq|&Jd6>ef_&(Ppgv$&9Ss0OWRUQ6iVk7Xe6c?9B%HClVtSEp^@RwG4J+BnXO#xwXGg?aj^)w8SF(x"
    b"Zu9ZZLl?p$7KlK=w?oj<9ztwKRW=9^uFN>F9HZ^41xny?5ZEc16I_c{_%M6sG7#*fx#0770<1gtoF&|0=5u56v6M(KKIFMSE27A+)zj$TaZ;>fAlIPAz{@n*m|Ul#LfSed=PGbHZtDcM|7oM3C5m>zR1kWsfOMmc+>Ln`@^UuY`_oBXO7=PZRMS<av4k0&du6+9IVx{&bJj;Vh34KVm&B{=&mlT8me<P)Lsl8JtH}sU8o;fG#I{r$La1mKV1E7ll*2NBX>01F4}q1UD;X&}^LxA>smhwW*I|Sig2lbz{}-dJwN6XiBZhS|X~skS%Ad1$2U>1&D7BFfj$`j;dXxCJYv9W;0_^>ClX2LTM53EkY?#j01ED)^qg{Z#cb6HE`%+$&MTzX(<})L`<AqjFvgp`J3X1r*s;mD~"
    b"r@e)xN#Fk>)ed|7%+NF37y|_~+UOCBrJ%tweA{<`^5G2+#E6MB1yRtuUE8cd>HCd;E@iHTB-jaKB*t&_htHS}&|@R-9?n~@&Lyao(uoyrx;qH!YAzOqVX$<wCX#<7%njcwbGrfeMABYDY&iE}9zP2WbCT>SKOp<4sqAq#d8q?B*mL~OD%kX=({kcyjqyTQvm_e^2Nw9-(AB>>>j3ccQ$XwNYGA!BSo<b6jeN8AL$lZG7$8ZRK#5}k$r8J0kVcQRWgzp9s4ivjq%b<*Xf&If>a_=)$Gi;yUVoa!^z0~jn$fk~7I3sjFYHfef)nT<Q`$C~Goqg$L1c4qlLYCjoqYd1MQdi;{to7vY>h1Cp$}*Q>Y60R5GluE0nXkPLq^q=?q7ki3z47c{zSOYGWO0JC7nL}plLoo*2&b#"
    b"v2u<%KD0oo@&e`CU3OjGO`Rl*YII&<&w_2qL1YSS3(#yv;CzkbXARt0UmQ{NH+1k9KOBo=X9{d|8-vR&W<G$im@!&ZUb?}0J-Di5oc9Q6HO+pllTP5!3=T4^v6(+-=!7b`ci%*_z#pyysvVU{mp8tCnj~ojNztxW4D?4Dq?+O2Gy3qyq&x2myYa-N0w|^0Q75AYVa1SX4h3ZTtPV^&Te=%kQ6VU{*k<}^FX6tY32!)eu7MQd`mntHfT-y&!7*wuj&%MKwW>bL%<-u8OOscFg!JT%S5_bno)t%%angbvY0}C9&IH=pa$B@Bl^{8c$W;yo4?qr1phYyt1@^glQ%o*;I>jH#an{;T5Eyrk+xld6GEN)awt~o_3J$JicTe$R37O&AOhV2*&gp;^+uj0U&wF13TA`iO17-0m"
    b"FHx<>Rq?ZTn{|XQ&ailes<g4G!DVu)2~foW=)}MNKz6*U5qK;6ld7smM0oO)wa3&I#bYj3j1Zq{dcKcJO_XD_9{#ZEf<dZ!BJzjp!+~L1VT4zNwCMQNbg&2c;o6F*)b~S@IfO1Wc&7Jq^U-HxNi+Iv#Y>v$#?M|t+k*Y1x?3!Xgp@EZXp<o^2Fc5Y%m)J)V6lwNin~6*QxCHht1<ht?#aSwE6am{DU==`-mmjpADgPfDL9{ti(Mo)5>$2FrE>^u%B%t7FL+a2^76j-<7X<m$%THfDcq%0`;R&BQM<S&w|zlFxl+sz8H<kvi?Y;AKgyc!J`p2tQV2ZM_kN~F3O`}#Kr3w47()$<E`Y8*IV0BtLRFS_KxtIjV9$kUi?#56U^H~_qKurALl69L1nqw%?YDQ2ggaUu56H+J"
    b"I+%PuU<@FfCo}(#(r!#!ZEh!CHuiA780r7k8mTzRj0VFtMcHw>IeR3;2q5kET`K5Di0zgf6hDQ)2DIjl`j>04flUS18dWl&!`tk;3J-nmvpe`_aZ5(;gX216J`>FM9;Y5F?X9Er$uUUscE7)<$+MT2I?|*FDJ=uL_Oxg_eho+)6)!9rX$dFd7}6Aix}@L$5XflLT>{o0n;N(5ptX>rip^(9GmNsm2_7wm$PBV{HgHM?Gj5|Bi`mGzS-xx@7lu(q0cJ5ci32pb=D-$!DlvbY^9Op;pxl|?))sqxwsIKxZo>D7VR@6(-r}&8n=mK(5EA(&l5h6k7(bnGP|{231X@nvqeEL*M5BlniygA`RIEUO-9*a&6<@@b5>Q0r5KDWc=^QzfwX%{>71FZce#DdC--z4$^O70u1;%qb"
    b"H;`WYWBDfX24gyru_6nz`~?SBR0R8kX@6-Y?^X291<Q0gTHi;~U*iMa>$3a&!U-TB5{8#{Y6eiB?mibvaAd@i&oF?XH#T&twGDS}$NcU==J}?mgv!7ieo;p$xJ=$K%4jgA2Af6gYj2hPy)wov4$^+f|1ee?N}mMiO4oS=r|=%|Kh{aUyzw{3a;^Niu>J{_L-hlBT~abP$mfC-Mk#JZ+(0`7Fi;19K2zm>kg~b8@GB;ou^znQs)=u)4Jvgax&y+jznatKD!eDcS>~b}+bXB@4QTP({zV8GuXheUW75KPo}mCX&p4CfK3R5+wuveOr!UZ714UHLocWbYsd+Cka$%!3jE5J`r1kPRiMw01RHgjXByH2DYd%UDzAO>3hHV=aVyS1(I)<q;?6vB#eFUJX&h-`x0*Ky-P3)_D"
    b"szWeTvF3aGHPXg;{#NDnBYZ1phC@|PAydv)xR1g}5}^6)QHMDPl)MpbeFrx|0few1Q)qkmr;P!Sy=zbnq`Z#xw_>$}Fm>zwPMGhVFxkMK>(CaEkR*v<`HtLLtQ)pubV<~ZV@rmWwWK4-eA<Xsu<LvL_m{q_InR8ntI6m&X&eq|t}|2sf-ZOQnDa1YYxUSh8KxC?@3>h$cHxA7pHrIdTO)&+3Er12U>DK|QL9s#f1z?G&K3Eqm}t5ODz<AIan={UqdH+18wB2??G6q?<P11m$`GO}OxuxiChaj^_WzJdFgjerrk<7Av<z9NgtNm<*=KY;dfyS1nngQxrVHBMa+$c?*vdjq#bBPS!kUfs?6MmIEbb7<Oq-{{_g2(ie7E=hEWChum}IGVAf<GUaB{W~){X5{z_<p2CRsg!"
    b"G^eJ0bc(h|G|O&92ChH-2aiq#VdMq}?>Ae81>+^nd9lTY^zrIAIY<LIyxV3sW{vWVh27VDf74rydaNtSQ_0;Iu@w~FJ~nk3Q88WH1Xqv~ag7rE9Y^T7nKP2C14hYp{xBM)M}BN%@m^Sa41;H)ui9~xaRa2z9VJ7X-%0aKBxgJw?pjraq=s`<;i>>6!%qH13y>(Ul1*PhBq3F2Y=!z5XJWbH4t|Lej;Cimi8;93ar6}l@9kSB%;;}o1*=tIig0L!_W9ZW$&fc>6XMN8VJ1}8$~oTG<+poEgznq_zmlqbrF9^23`8K+EJWx-rEuqH&y|f}iHc*+vM4b|Sn5c4YI0l%AL7qv+|vJjB?or}ujxu`=!WFsZ2{L}bu~BM#@FX&))~=Uzg7M(UZrWkZEi%>|El1jmz%K?-T&^m"
    b"9f#VK<<pdPR}e>|tm^cCe#3SeKyS-OO?}}RPVsrzClkpM;?2KW!z&lZTkl;tt4XoNC&rCJ=^|<8WuV5IitVC2Qs*)jJn(bWJNnP`)sgdNyXBL#^uPcuJ|aKTv3LUBN8@R;FI=wSovE(-);5w^>-)xU{&27S&Suh|_xC|k>;;RmRxL`=m4-`SL0qssWYnD{O;B;8q?an>*>^EZAEyy+&w04CTZd>6M#S*9#s0IW7Ye>pFfT?miamCYnnrt#GJEr`&hkhfOZi7%Tg%vWLKOcoSsjeJRPynE(I?PaE@x&EHX+nhw8`C$v6WPD<1^)o;OjH@dg_a4MB64ruc0$lxsDjsWaeRRyCv^Ky`luz#NfOjDwF+h&*J@GGSDbBIKYO$HbDbyUt2588q#ROtz{Mt7#L>Cc-rVMhPJn0"
    b"v)6hm0>h5@p?DYETIzB0Lfg(41p0WF>>cWag^iXl?jH2*@1NZRTAN_C##3Y3$qF$l^9;KgT;3n#hO$;5A&Ey|vU0u+m*ByzRfBB7nXm*~oNBcztwtO|Ms|2QLBrt2aQ*4!fWQ+b88)hYq^e_nUHDz5pj6#leX74#6d4`N<2{?@6(%o9LeXg;+96q{SbwQ0_QJD!umZA8C?za{U)~(2A{pHvx0Or#zeoe4!%E_73J-c6D{V+Y4s=!vmYa9UMxV@ieY6#4K3}ss!*Q}v62)?4T7b6uY@16?l!UjSWT!NqK@-k9Rs)YDKI_Iv?)g~4I5ljMY8jJDkA<&3#Xv(~yBD0+=3{8}TQH!~ZQ+mEav0&d9g**+&(SluvwSZ|L<Q*SZh^bx`WE|2Jkr09H_iws0M!NEcxtqQX?ni0"
    b"A=Yd!d>$EiQH!wqga{aQe$*!Qm?(;6_NVs(VzP|(6S|2Yr{Qodf8Uh?3MR00R2tP=78rA~dG12$<Uz=?;c%+R$X#6<=1AcUasxP=1dagZUEQ~DZ!1obPCqpDy@eJ6T5pJ<-k|?3%&@5;&P&gpL}lbR=m++KsyVC)Qw~XZ@YD0WCfW9q4(r-d1h^KhPM=TX@!xgh0oaqA+a^XN;cFlmQoE@{#aGpxq}N~UcAI=RPYUlb4ev{(!l-@NMq3FA?>hu_NSLnqzhb4VNujiZ6fOK6z5QwbWI?(BkE%+itLn1-1Sf!I#AyePK%q?;k%?E^<IScT)4Pnahb`;Xb>)V@@wDqX%q_J)tD&Syw?c@geN%uI#bZRnR=p%LyY1A$DILAYh5QKaCvazkL4!wjdT=i~=rJ)z!e(CLw!roi"
    b"6I<_i9P<Kle`3|P)_32NnQk&GoZzBxhF|>W^~05Tb5i9MW$tqdne9xfcwfvaw0Ph+JK3`^&CNr&o_)LEuVwC|ENl#lyg4D$0tR(Dtg??I><O-D7Sg7D->O9M9B6|9d;D9V`EX&|>2-Qk!2-(7V&J>p+ro}>y%^b-!XoPs7)&zJC$$RTWs2nq$?+fbGL<ITVBMu|bU9Sqj!gNj0gZRV+}zCh1d%v>CbL>I$W1$SVqQ6NpJs$pzL&&`?AmZBGJp@LmV0E?6biJNGu#FM$4a2!Sbbo{1==U`?M2;Tg6QC%0eQ?5rPWt!_bTt?DJ9AI2NypD#_gf#sHDGg6Su&4wk5DGp$_*Uf$%H!>tW+qBc9<H?d)-WorTxlCQ+XJE6X}h-%SW{rX7c$!wpKv)FGH)mPE`lT)8AOix$Ac"
    b"@6D$ZA9R7lXmIltdj#0(fB_6+B4i&ZSrYaFz1nvxpcdapEV6CAQ5KGu*&yoKSDE$+>1mCCZL={bxmXx;y`WDuoy{3XB*g2`e-U~;D5**}_D_;j+&}tg;3*1e6kIlC$i7O~Tv+*XkZ8{bAcoGCHca)j;=7?|)S?cMrX6w?fVSkQ&UT5X;q!^^T$A6Emq5s|Ta)e}yJ6j96xO8C{jbHp5rdMLvy(*U8=4#GDPee2u5Sgj5kIT*G^#5x!gJ&wh~IC-FUxhfmU-ct?mqP8TBh##hgSV6RTFCwwh{<)7QJGYx#V}JmUgSo(J?>)>$(4;KEL3hxVH6VO2IEN{Qy~;(nO@I+6zZ2EJ_fig4!_}p&89*O&n5<obTAj%~~*iRMc)<CqEt@iKOC4rcT|mP6(QHr(tYROJR6(HUZqe"
    b"+nT>3MJ*yPNmxDPd;~kNRNNnh_`a|!@Y*Bo7H9AGtN5FcEM0ZuHMzTJ1kp!USPZKg)&1*6bt@-&5fCc87qXdp2@(Xh<Ds(_0Osdmpujhi9TBh-b517NLnlu8E9k}x&vuyVQvhbYDEIA?xO}fiX%8Ext?P#&(<Q0B@1Qtyebd9YG|^;H+r})R^f!?D1nEy|772#-XH-M|d+<_`KCcLp`CY{gNFmohA(5ncg>@fJF4!K_+w=Yiu?er=`#ZQ+d6Ah6+C-r~qEUv6#<p8Cn638I*{C->tV8>4%)p+6iTdKmxv9gg`j2Nhu%y){bJy^2+g~r5Xh64~O-VY&W-kVwi5jRsrtADUkMC+-MN*HfA0SyPPbjOI#<-&k<P$~`t<${d{;-7kRQD0(my1MzEviM0?W;R`J`juIt7Oy_"
    b"D3X}iU|B6d$fiKQQZ+s#-|uWs^r47XZ%k;QS2pp9P7=)p1w@BtCLW7WZpi4zvbX<~`dV9*`dOj#TXf>=p)DMPua`(@%@X2PinvW==j}s&PhQG5hgxF2HP8Xd=`km$<lH_7RIjTA$?kHDah~*qvsf^mb0srbqS|SAkfEk|#RGJJZb7Ra?P6Y3p8biSxvwMUH`xb^06N**$C|~lplWx`aIW?K**noGPg+OH0#U!iiXLzI=E6R|EFIm!N6(BqWg7(fPvKb_Tx`c{;xDsG7N?SHF1baS<Wzd_BKxsIliuu!Mls#CQjq%2hm@<F%DORn30Z8q1Gg*<>%7Zl^ferbqP|Q8ZJY{+nF>gBV~|OUWj^0uu7A_s!9`cRMA<>7CYc*oJ(&3db>Y+UEK><8A54sHD%jDS1PVL63GR8b"
    b"HsZAcX+6jEThucdAuX;}%q2~QKM_miRqO_bL1e(F;APyC-69UXM1jcb4%(u?K>Ut$+~C{H3xPBF&%9e4et;ZuOBW@UX3qQ|`}GH>uADC1a)6X*8&+NC8)ye&F1AkqA@6TiI}ui;ePk&$NzXE(bi~QU{E>nm9?y9zYwZG#g9p#2Okag^ZnTa#B%$xHwS7ipi>{FrE@MLHq|t(#e@A_rl3t163PiSRX}nP<!J&Tmk|~73tmF}jQk9}oup1l+R-LzQy`c=mEy;nF{u=j`**Uo}3mVvd(%Fs%ONmo%?|$81p}(cbqWiyYy&y(?FGkdD9$u|vc_`ZwRldIpQ(8#Yar1kh+;|&^NO^q`lS~%yR7oK<$w9kelPxJ64WT{e#YAvTrR*GQig!w(7F>-2^_KR3bK}IV_NsoUMyISX"
    b"on_dUWuocfq2<Z+IXTH@tUqE!{Z*B}KLY7?4Jlu<elrXf=v6pk^l#h;L^(S?w1=`s-0w5-Lfi+ndyj#tj|Ox>1JAm9opB8_EKs`ZmSvX5TyxQvTXGN)*;y$8?GIIW)l1`xHkIkI3%e3o3seG7T-P--s7*3s&46t~83d}KI<f2cxyU~o`0}t7^5Q56l(={6bM}WEZQ>@+oHsQ|9_NH;Po8GPwTCC(?YZ{ggAmf5$nTGxV6{u1ndr7PBY^!PlF^k$pM;n*CE1%>IM`f}uv#RbId=9vLCP<i)6?AL5v~syTdJ46s)1~eP6vvMMUQ-n?_ZEL$xdalctc~FME21w$59Z7K9!s^)CZc*!n}I01-aX{BZ}2$uPw&=67dl%(}?Hals}z@d%`+waY}x}xuP!$*P7eAg!FI|*#k9B"
    b"T1@6BbX6W=QE&I(NfE6XRLpFETr2#@R`?KLHxlJq!S3!_vfs)LKEAxGUlYzv(xiH~$ONs=d^+Z|QjlR(OOlKL?uWM;=|RT&Jv@3BM~L7r4IR3jMM||{KecIg;wTA!@W7cl1d>A_4<I+H2d<ghq-~|5h;L*(*}Nk(g!U8sle|n7Y}Q7>sREB&4N7Lk()yl3cv&2|<ga}77mK906%=Ffq%_s2m=$XZy~&}c{Zo1!6$sr4Y8NFheu}THVwJg2@b}}v#n_1$gCkYeILA?*tKJ;%qk+%Wh@FbbuQwyBx_FYW*|!6@fviVv9U>4+;KdN|zI!{@<%hBNi}Zv}xdW;08ePNWMt);xTcg>S3=wkia)0CXi%4*BxOK$SVnE@xT>rbx^R(#g9nZiVY!?a7qWd_M5GFP-BwEN3y!wIK"
    b"6hy9Wx2IJ8EZ9QNwII^HOLotOff2fgD%?flMg%oh6O*@bDWhG(N`Lhi4wT0Z!<SX`76JL<nPl{QaMOmtkfN;9Z~%g>t|QWi#%vOlI05c12fYTKGZX%Q+%+ojQ8PTYy#9TY+x`Gy>ZZ)E!yI0eC3mf9YQG*+^^KbcCR25{YF7vz^%d0~`tIOq7c88t({T}oKGEgEw+$<G-hPJbhA{j-pht)901v)AJNm5Oz9Pq76E+_OkG*t{{mU!PLFi{j-*K}NaP($-S4dy?lfY`o<PMyw7CD{Z5H6=5O%C7aA}i8|C;`W2s>=vfy4*JsU64>nP0H!5>G=ZrSwZ*IjJGs6fw1qcZ8BUY-9-SdGo$1Wdcp_x{j`?h&vE?vn>}x`HtFbFfN~}X%;;O2k`%37d3WQ8*5)JRV08t$n<>RS"
    b"sZa0?nOZ4a=#pCLbnt&9oa3yr)7jj|;E{4(e;=z=&|`isG1avrT!*%fiM4<3%20w<H&+S3$OtoR6L*AWcSj@&b(mkVD%+1ucrk9mk~W#SZcQEC0yn2P!AIRdbb{Su)va;^dvwzwze`J~{lhpkB;#(N5cxPwxq4&^cx?(E5T90%epFs;Y9Q<yXY=<&k=nV+>P@wXt&eoZdyit0l#Tnw(Z``1m*M1qT%UNUOX4Z;S7n`K_)?&(P>`1gTnQiS*)E6Awy%?DUk_}v7vhg}c1C<#L}CIlv9Uji8tycvX_JLI_oZ^7|8q`{oZM88$C~I;AW6=C2^PS{W(MT8<Kd`LC8ul$q{e@vKhQ)cacK}anuVzBV9+6lp?;9$z+oxVX~8KJ=LRYh6#k-T5u~(H@yoyLOd;)a2c4N#8lQ3k"
    b"o62M+4#PCxG1nM197bGfR%-T|Tiizw32^I#_Dqstk%G#J6-V*nNh&^%FM#-|RSu7tSJxcxv$aLiZCgm%a$_&X4Mi{Q*OgXY(i-<qIe?fxfG$zptRtu@;fvS6$<4f??I2P>@<6v*F>f=`#{I)xJZfX!NC-#o#FGK8*_@97d0?vO@dHxOy-Zc!H8!m8#RX$?{EVSx0w3(-WL_}LG^`0$`O@WF)t(`-@ABLSgOLH&No^$)@&a~JWGxp-@Ib{Qz7RQ7>yeqF+00gW_DG+%_d$lYy?;~c2a}YgS#*U58{4=e#y~!KC9a464(I+oqtCFla0F3M;*RgVw47I&EY7QPJm=(a9pf_vO2P&A97T3A6mqHT!HrcOP%^^tTLIjsCzqXM;=Ry17=1_<d)j&l+(sIM`xC@cXEw%yK<Jgx"
    b"bM<r+3>hQ`2_=ho*R9?Pj`X89!+zM31D3)e5eqrF?-R+B6Yk$of_$q4lXm_bdDE!r#A4K15S}vyu0i{&J@lSI1<$^RKaD&R{d&U^%jwd~PdFAdDIvhKTM#osrfA&3=s^0;n+J3dpLu3DRrk8B-c>Qo@r2m7SA78NUQi|gSp1hQD4?hhj{hf-cjBs}l6`2o(K2NCY)|q%Bg(Ri77krp;r<0rtqb}hjFQ%I(qMdu1DV@V!2Naf$z4FVsPor6Hjc<yrl`+{R_7=4bja?Sy3%ZgicBFXO4<8Eq*9$iJZ=u&RlTBoy_p`8+?zw*swb_}Qf~?MHZ~MAMr08vTwA(yT4<>xg{oFW2-zDgrt$pA=?Q@P-5VVIUV90Ei^gsbzn27TO0|(vS4SGs;D@g2wBRI?$ETH2cbXaGltp9Q"
    b"Lzxd<B)c)^%(8CfnzG<$7x3i8Y9Sq!?G~s9)$85CTyyte+!YfmR$)NB+0@+I*?BwA<}^7BsAThVqTWPay%7wW8i#Lp=*!YR=9>yGp*S`+A-@Hu-bJ(=M0gqizb&?N7Pw-{XqTk@shz+iMeP;gEBk;ut&@BjtPZF=E^7?sbh>fn7UaZ#E{gr8oNh3deF0yHfaN6&q5QwSdQtGVO(%lFvGEmpM@$#=Z@;Of*u08ty}iMIaZ?7KMU*>{rAFTo3M>L~n4B-OBD2nG8LLg&!j!hfVTh9TZEr`%6=nQ}Wfc6X^3||R%VCE9I0?Ht4)cmW`=AgH-V;8uhWuFa7E(e>{;PJ9hBzKt89Gt@A{7+_jg66&jy#`Y#|F;?d8&yrB*APgZfroCkd&-BF@m|A54J#%H+^9-tD+_U>JkHi"
    b"nh{jbyrBs*Zm%rKVK*g<9k`FaCM6L&4q!OEL{DWutq>9fSTv-$kvCWF=K#_WiDOiO$;7ktRW5#D+Tpd;yXgW^K7Fu9mhf};O{3wFGza4l!xvXi)P&@Ie{!MI7+0I4=W5@xnkhsLSxFEM?>0BAT;YI7Ndqe?IJ-SDEUnQ4Se4Q#L?3@M)KH)FMa6*9pO)2uk0W<@oJg8pwO>~4@Iw&&@LJT{K7?Ub1K>@2UT~)&<Q}4Q6Da)!Q5B)imR;QEl($VXO(87ttEvYckz<Fn>=&XeYB969<<o%s7oEyQZ1r?*Wemr_R93`!kh`jIBhe_W7Up+8#&Wu0j*E$C>E_FHXa|H{`!zrUKnEw!miRF~+eKjAHcs;>01Cs!TdU1&k2j3hrvSpFme~&U`Mt1}wmyv`d2KF<$i$pkMp$70"
    b"2Z4yXtHbdC@y`$2_V?)2N&KIClQE=wYgi7d^7_qcAmt*}7+_>kU8yxt3zw8VhzS=`XP9>ojeRvYY#sW&=PE<vycvl@UJ07ZzW_i4SIoB?$Ww(vL~F*AS{m?#z6ms27Q&c51y}$7-kqgC^ae}W+3f0N$C*;BVK;V2iq%Za<gY@Mf!2GQK_`hv8dqPVO2@7+SoTIWsW5L(zi_%-49};SzM&vm({a^8*28u>(>DYVLnm;F8a*oCd&c+?nKRrE+CJ1rX{^3(FW$aU(PdmSQaL4B8+gvWLxWRw<jB$EBI>fj|1@v6hYXmV(cf;Wn=%ye-@nEt0Cx~skiSQLkZHnQ4AP~)RQ>l&pa&r58LP^w`ni|piH*->OtBQe@JbMskbrWN07(*8pQ)zmc0B-db+9}=>8}EjdeO!Lz_;7;"
    b"6+&U*X@sANQD~t&rK{kUyu_;LNKaq+8@vYIJQP@V-y`CZqH4qzp_Ly-mH<0IA8yjWf4-G7>X~D@{WN3n8mUF&S`ksEX#ym5lc|uUdYVoIUUc~<Jk)NV#|H<(ZZQnW3UoV8hSw{<DshZ&S3hSMy{P-D3Hb%IWqNSf?~E|V1tA^27jU-?-tdFphu!rzGJx$SnETgpQqUeoz|y&9Zz+)hSE>t#f-R#+It#S_qp?*Z1uH<6P=UJFq>}`(QLTA@-YLcxGkKrx(3B-^6c-1k$nawtK-xnB^&%B-tUQoidhl)E)trOGJ>>S{d98A?UQ3VK<zQ|=PsnQz%haK127%#_z!{BPc{?*|Ze%xL6j#Tn5~skl-~P2z<n)E~l|vi>8k=udTjc}P!PQt}<#>Px8$;%`JwI9QGYfYGrmYKI"
    b"s9a&}G13WK7gcl<wP&7Z5AngP_v~RuSd6Y=-#gfvbh{L3grZbAAgGWRzX4C2Mrt<f5U48=W};;%B~Jt$lu|Z*LC0WDQ?t|n^LNdbK^bLYG*3GTkoN^(IY37YS4S*nS5quzF3UJ*&`-=^4vWtO(g_A3CM8(aArD#~akl0X=v~rJ9<M&3rGa!A+K=m^5@Sc!`bOJWOm$*^82QuUm>E-&Xge@~-xg1>M&i*~X(O2^{K{K-P0>J?)1@Q@X$o{4E_^lH+mWj;&L3d^VA_TaU>xLJca02?gb{AS3!s2wfHANlSmmB%VJp)G11u`9CS2z~l)FMK*oQbod4a=H^x4!ZI_H(SoOc{#aTRpB8sW|gS|P?*XplmJcNZAlznXBsLfu|sX-UQOK)NpKUz=moHm*ej2<RUa(BGwcJupsS"
    b"(+aFpwMOVB!;b}CpsjqXt_xTP&TiqdR|?J6XG6QkD_g$?%aVQ6NE&~{)C*NQVksf57F_!la!obk9?VM`Vy>JSlcE$pu;wzlx-m`5T6sCqtkQxB2b4CK-=+VT4Q;runzp~RvUREQAk6fxW3j7(_Ex9{lUt*9YVD>~X%mozMzX!?<_upa`79i=N%Y{PJ%!-u*1|Sg-5KbGNnD9-D)F<35Cv!JTRmFygmRb=Q!K;G&s2H9^+1OO^AAp?q?GL97m0@A&|$k48J6{6gktVafDg4u3`LjY>NBJFPvfrNDmfFp9}RZY`&-v@@7Ll2`^G-|He?%M-7^Mnkq&Fz(q8L9Z_z03kC|K+Ywae7okKIV`Xj$=Ba+aGc1e=ro!&hw`yHs1Ku#6n;`DL#4gMk-`fVzNGVFmHB)Bm>o_p_d"
    b"<R(!j#A($MJo&|E=`!kLnMlKcUt^naht$I)w#q8iTG3DKJ@kq&JVhH;TfIhxdcSqammuax{|EUkh+ixC0SAaDr2A_GR0Gx`yRwR~=Xqcu&XlG3ZOj}dH+$xz>;h7--gXnG>Zma9Q=ki-KeYjoE`G*bT@lOK^)56-#bf^FTHwIVbNVOJZSK&M@#Pmb2+ltYP$su+$&Ij5^(aCor|1N~>1Z<GS=PhO{f#y0*LNQtRP~9a2*_^f?I-k*8$4yORhzGc=p)XG{0OG?9qN<+uz$D^8R$b$F6^<R_i}i*@mj{M(!}co4=jh~f%0}Im2`gV^b82NIXKzGgTCa2`I?1IW;tje3zw3XlHWP*oOvrYr>dTUC^-|z<CLDlGViw$Iw-NIWa=Gn(=I3cck6ok+aQ~}*Hqg<>3-BXz$QNf"
    b"cXd5W59*$M!5`US;-0!568j+3)a5<k^gH_fOYk}7SzVgDbZ@VURr?+RPi9QC>ODt>P|&FvR{uXrzk7>Y@nZ;B)<K#xF3nn=at1!h)F-HG;Xc9!>m-6pgQ8c5o;YY~aS#tX7rAsYqk}o@z1LW<QdBwripo!B03itxbU)1PHg6R?6H+cSC5(#!nHC@TOpdH^rb6x3u%pm`CY;Mg_9s*cyx-`FWJe(fq@a8OG%ibt+_{QAHSAFq!;>0@evt}SpMs$5vUz@g$IUffLhQ_{{WKRW1Sg$N&$_1`@s`%NA8F+FIQv&!x44SAU+HA=R#kXZ4V_48*p{!99WP<OtSg6mXU&%JaChIj@CiE7UEE*=Yh8a9(Na_Z2OID}KnXK*Z?GjalrD5ETKrFA5rp2DrMHCx?%en@M;-rd6zh$6"
    b"xYo@X>O-f-WVM**A9<DOKV<3!_-5$+=|Ya^GwS>!iic~roMxFgVF{K;f?v`JFe+au->ij<o&Z&5PVFxFD*f?G6U-AH&s*h3%Nx`+g3RmJhPBaTez{7`QXgGhVwDqJ%euzT^xs(6;At3^2Y&iqj;i+b2%fl*4SZPnjee+9kt}#lw=$6(Iu-bA?xjrhD$!C;Q0saxo>Dsf4f;^&M_pZX2#ClY4K6vq0@m76-sK?0dQF{NhpCtN6Tp`TaqsA2@mY}$KMD*>gV+M~c=n6e{b86>?+TDZ+1+p`CJ-GMK_vWrnj9WO3RbG=tgfz0n4*ae4IX#Mv%q1ov-MSxSB4MDC>m(1FX(z`WpT}z#D*U5hdiLN_6uJHKN@_AVIQ{L-YFjsy|tkMlG5P;w$*M1-IFl+!5LiLP&>zVZb9O="
    b"tLp7cYUnhg<?tamcYdZ#R{!Ln{HaTjFR~ylEkZ<t03SG$V2N}Nu#tzVHfUOW{)pVp^Gt*Ua4M5v9zw&@%cuCrbZ%%N4XEwErlxr>@yKJNk%9@>pULTeyzUTXj>7#*R+RX7OV!x!5mx3656zr-j42M^=OY`z8P8b+L#So08$+7@*bNbI8K&GvUE2Xr0bJZ(pnDYALNv7OvBV2W)=;@W*+5>2yys_bAS4oA-<OXb{T~e?5n_$j7Vg!`Gu)6(uPs>LIvb<K7_L4RQ9X=GhO7#OB1W}lkrb%_(M3RzMnV0Mc?Xv2)seJ%f@%bDkUj50d{#s~ko{S;rU$dpYpGWSF6mUakm#0m1l-^Gj2rXq^jdS1CzJ5=(b51h<UmgZyTQsnWaD;y+^+Y4dU=`(jjS=nkV8amE*Fi!|Hqp^"
    b"cW1x}22Pujv5k9*4}w1|SJwFFZt1emUcf5zauGY}v6p>?$cekxz%^bu3lyj$&!`sIxEPt#Oxovb_*|ZDS~aL)>M|s5vmUc-H?9zJNW>Q%6)Rp_-^7LYS;jLpQ7>Gvmk!^egxndVY6SS0^a93%9^s5h0Rl0cbdwJTRX7v^z8%gMyqhq)!ywNi%hu5L=PPv2!I<{HUkz|+-g?_<EN}02!{{QR@gBhY@Zts+hgYSi)mS=61NjwMXrk`$$ViDNOEL|+F%~pgZyd1t&w*gv%uUGKfOms6zk|e9w!>w-7<^{@wA0zTPO>jll1E!s&JZJERZmMr;_&Nh$Ighsw-)06y>9a8dW?h>E0LgkjDPbSA@@6DcYp6;A0j0CCq7~@PoLe+<O5cgUS0wm(k=mB!zegxMY{Au#ctOiJ&!4+"
    b"pcoe^E<?6W;2P5S?G2>19-jLtr4j7h^{dCW2Z}!+l&7@O2<}>uG~^<j1EH_7o)rJG*yv>}!1#E?4ome1q~pydV4)gs%*o*alsaWPM9~3*_%sO?uPUxxL5F)<6tm40&F(Y)L0ZP0DGYd3A+a$n8-&6f!K+P}3TOiObRd!HSRtaYxId7_9^d<CLAs+Wta}yFhGbe2(*X_L0~9}mbXd@eNPBk#ZsNegJJKZKi=zx8%9}g&<T&OIaJB60+Fa_k5i~t(3~Y8&>=7Ub+79XAxHb?`JQPmsd-ZsHYWcskY4?Z2b)OfOc>jt33#q6F$<H514GA2%gi<em;$`{IlHfkA`-pz)t=5Q7w*}F17KRHiBC0}8f}dp_c!qgMcLcNIh>_v%r-q&^`?_&zNk*WOl{?u7*HnQxt%IPTW8v|X"
    b"+~k&FGWD-L8R3D0kzbJ<{W{`?Y%%B&L)GK4sjY787PvY#=E%#3CEDGMS&y1XCNNl2(E{Jv5d>pQib{cY`_j(wOk}Vea;6ZX+ljZBqql4)G{84cXC0VoO1d#1hx~##Lpa`ln}ZnrcG{Rf1ouc9olHs#Le9L9E{jSh%K-$UiKK+ZVGgWKVro+0M5OV69ru*d3v_M_2=@g1Xjno^C~EHI>jzzgU2qEvv=fK>lf$<C_nSU&-$Sw`n?<VT-qLi!wAU21_y#0;7;&WoSvp`gZ2cUF;TTP~a(B~$kkanePeMx2uGZZjI1<=SIg>VWUZY12Lz%7mWA~wT#|E><FAPfUXAG`@^7|y2F(xyJRd6!8V^uvN=rv2JaT$1KR)(@7SVgmu=Kq~VzqxOyIBrYI_cAJgUm={(zgEh}21^L5"
    b"Qo=?9jyP?#Qj!iH*I-dGPbU{FT!VsLZhqo`OyPAj`C1*hm(0_UVTB9UW$fhoq}a#a3VTJm&UVxSyN!TfJTK5V2T@P;=@O4aW3w(M@iZte2mdw4zciXWf0aVVs$7e}(by$Ej|F5ia?W+~`m?}!&a5;O9W6mOQ{$B`hij&yD^*Zg(u<`F_(AhT7QnN1!+$bKK!UoW9{_d42XvyE6{iBK#y(W&@?K<Qw6|~Ukpc@SEXM>}<<R)nOIq*d`DbzD@ucNuctMq$LgKS&I))j$zyZ_6#+9W{%YA^^PGV?ra9ns8OgX7W7t|pst4dw>XR-`Nzkn!HV2V>xxGjue+nE;<BUWuIoWkGp-liB0qFR0xd&xX!1-s<s+;=0^ZT%1GRmv=serGpf=~`9|`<4nIX2k6nOPEwwJGe%(_3l&Y"
    b"Uo7^;lDNm<Yo}ve84o1Sq~O(e`>Wj3O>f%~E&V%yV1IA6QT9$MoSS{A{(_*772idr@p9be<8-Y0F2ID>t#HqAI$^cqi3D!Oe;hM4ka{}v_&My;bnV%mY=qsYNG|#GSgw993G)*9nOG(#HhOwqnSc?ZfE4u)WPEfKr+nr-D+@7T=M9U|KhJ;m?aoQM@Fw$QrQM~5QFWr6SVw_*<IpWY3wHvp0<3Mwd&-wDrAx>dlII_}BKs9=G9ZRHZ%{{bEcTs>cOEIEpC~4Dy^E>rMk6<P8#n+2gBKx-A~_g{Tr>rZ4FMOKMgRO~ZL<+zBJJg#nBxtIZ>1>Sr{@(kw-(&k>D-|r1R3EGt|jYhOAtK!pMzvkT@cpc)OrE|R#WXC&rz4Fy77#r#k&0AiQHJXo`Ah7Cw=_XD#+s22>~;P"
    b"PgL5)oU!BmVY?vJ=&mpU^`v!hy-9Ii&eqNBGH3EwwkrvHeJB^e(OErgt3||i_>R?(uiip8`ga5%3&O4+)pRHzMfn1(ah6N4GmACEVE7G`-XgIQx%?qIdHj)-P2NP?0ffh;?9u3^03!gFQf*Gdh<cib-?c^#6KV)HAr9mjg^>xA8KoIk%oLi<Z7ZEAJ#T6CpD?=KEc=ajg0_t>dNCQu?jXYU3sA!$yDQ8yZB)7IIi|lUl`5`xDK#eY0`{C$z+T0E@mq(#&{#Ba)4AbH2WDtnt-+8fbnu&%wR)nRI6~S8IMxzrX>_d#l5B?m^_RnR@WCs+FTEzEQaaq0vF!|nhp?gQUf>EawyzO)Sv1~bs-~!-gk&oz$q<__p1~(i?AhX%RzFlH^)79kcy)YY=hqTCTp`;0vd@OY!u-7W"
    b"jNC`_d1jF}G#*nL6rcWRcciT`5}$AKCcX}{NGOK&PV@fw%o-keA=KI&q_zWOBD|<O!&L#;3sSN5_A~@!hz1fyC)fa9>oNDgL;>tr&$>1M*deqHQ|6cRY^XD>)erEIwj25t*QEv}ddWxVGNhH^b3s4vk#H>Cj@v`0pY;qCs*UuwI!L*PS1z=slqv1aTlv3T$r>OAOtL)YZ~s~gJE|{K@XM124vgla7#Kf%Z*Iw*SJ%8@Ek9!v{1~H>%FE=^tsx3@f2`%d?riE33CE?s$`TL*SMX}|b~u18t^Z#W2HnQvAa!>>hX7W~*RE$dUDr#CEYEHqki8cFhKO-95Onfm1PNYTZr?h-w;H%U;Y0{wM!;U?eH{NUrtfWVY|?I{fw1=6n*rBY@BKnVun@Cg5A26OH$Fnw8gX*{i{?Pj"
    b"o?(2)l<2XFZ7=3H0jvVPJjy=UEZ>`||AgjISG%Sx!M)zv&htbH;XLMCJ6)Kdtis!8t1=68E}xS-#cx*`njFLS>#E)y$Wnq!?L0EDN0o4!OHJXLmEyx%TO5P;LtY!1;syYOlB7p-pD3Bf<X~##o>=flp^H6W!~a1xzZpm&y*?S#Djh;q^zZLp>i7e&g?<9pS)X#>YvXjLMh6sK7>=NOsI3!FJJP>Wbwmr&ORj<#wOgkctA(5zN^HVso*6XKj5pVfDdWFQrUBuOD6!nz=RE2tS7A1Jh&)sE1V_Z<ItJ3fSQJ$EayP3L<6=kWc<%?}*C`I6N0ccX2N$D$;QL($y6S$+Oa>i+ajX(_sBmcVf#j$Sk>w>__bNbO{KO_?7NquWqf6e#JK?_GY$_k+c3lm$y{QqlhW09vpX^(?"
    b"OD>RvKLjeM@RgTGF329iY|Qw&{8W%+as_=o3Js7wW_=Rhr78*bfWxwzC%jZEnh(udPk)Oft=cU_I+^y_`=<OFRhTh<eTh3YjUOQc0C2Gp_YQdcTT7|eI=~HyB-#WuY)^`B6|J&9X|>572vJ&^cjj{i<O#~u3L$RUWe}{LmVlil;s|0%Pov7B#^n5ac9v9^`mIvGpA89mk73+F;vT_S)K-7jM37q%M;MN-+m7PaW&B1JCkr-U&JWFOxbU$2Vi77^%Ae`%BP9yTRgb<+1Bvzfr36u+%eU7@amys69#P)6*MuTWfQg0m@lu}YM;EDxQz`jE#$|WksS*VYF==(Go|shChJ1Xb42%!l+I>+%QjoSau-ynb0gTUf+^px}$kUL{z=Sq$Z_?6vxL^qTS_bsd?ALXO`!2gJ3^RZy"
    b"mC+$un5n}Fc#E2CHz7@q)L^qWJczDpyu)AYN=zeOmRA!tX)N@ax+<H}(c)*gR=3MUNNc6)x1i&WBcm|KzU+1Z(rI;^gATiUDzVJGu;@<#{<ql-5t4;4%tlj2a@b_6Qt}FId?q!pZnEN5P^mz@$^xYcUT#2))ke&hHL8T}ON$ECJ(TS*U*(!CU^N6Tr#(amPI1Bo%7h?b^8E<ziziiVdD26mUSQ8%+zXR9O{%^*Qacj=eJ#Zg9_x<j;vQLlpCyrpo!tPQh}li_!yb+;MV};N$X-e&Ig-ui!VxL~D~ULh+c#1!>C<@M{vo+KZE}+!ARhuTH10^xLdj9Xa!n-SRq?l&e8#bff!CSyYI@+@Bm!C_RlIKkmkqN90mK&7j@j}L6Y;M#N0{JVo9Hqi@d&?90$}EU(h{Zpqa1Xw"
    b"%vd#SzYL}*^HpSn+2PUsr-)|@|D#g3=`;r#s!4kYgb%xUFk~aPzx3;VbsJq+3d@ilE^+h2(%$*{mV(;r{XyP^OuYy&%e4U7y3WxmFBqJkr<=W>sa{C`!~?q`a=Nv=j6x?u_?xnJAi~8f9_Lxwk4(dPPbtB3J>+<~Jq=GlhitV$9;W&0cO_N4iVb@xYM*|#v5a|*DV9f85+Ae?=6w_wy1jtxbXQjAb!uH~?ng#Cm+&=i70VVrdbCx>3xCu!gU9(`nxS0@%J<D5)H1GL?c?<}EVYH>E7c2q_&oiT0zsD{6GXGAyH1pa)xU(IDiJ$82I~9$6%f>-^WNt3Oz>2Z2pRE0{R_unD8exUR>?w}O?`!rZ}_VwQ@mxv2-lH@j~2;54I@v{4ovGa<|X^JXFO!K%os(>4xB`0<;%04"
    b"#yctIn4{^r=o}lZbgf)ukV1GbfMuY;_RS@Rwh@m7tbAI(>5G*co_;0PX*KkAsNRQNAEE&WmQ1xK`a>o(frdI}mzB$xnF10ZQ!9=g*@GCU6e{GSnv3)fjfUewB9%?g8=QpmA#1?B`#O#f)q<c!IoB0bJdT$bD~mGH!-(*!LP)k|yi|H8Z5b}NTvYo-O=;`g3OHyzHBA+`2SyH^3$k);-e=ZeL=vco(tTIaAi-z1ZOArbH<IYYA2&}B)MtsYR!cPSM=eLg)v_%=&ek5HDe?K=0CifyBCQ8=PDqSu8U|4R-l2Swv8QgsYrQ?;s2T*Z0KH8!tN<QGGfH(|BT9-Xk?MnQ_r-qSW9Z=Do6geiSF2d4=23jU9BG~Jhd^|$byB1Ap-U8=o+F|I(wWG8Z1GAkms-bO2!Xn-*u;GB"
    b"yR&zP#o0r&1QtV|>865?K}X88XB#oEq-bRH%d_z6j0mIe-6iWLumkP4Cs6DZkjE;XME8uuzAjwbS&l>V{BL?F>&i%ck6Y*<v1z7M$+wcinILu{LKSc2Zy@!624~y~&|3qOPuKp}n<VEp_r`9(lYVo{EmTXxzl*6+B{Q{#eap4hY;)H?MT6h&7(Uf62^Jj7msxk~8Oc@-(t@(wr>hn*%zPRYzeu{XD_E7HosNNM0HazhlH}A09Q1#z>+G&Cdpz2F3nw&fth+kIq@>2PK7vq0o{Nm$%4k{1<~PsS`PO@Sk27G4Yrt^4lDt_0tJp|)c72j*anfu^w~E0Zm!z!!#<mL0yG&B4uzxT9@iCW0Y`ZSR0``9_j~j=b&{L5B+`v4C?c=BBqv$_7_Do!;!VF65)WqAxRcy;U$SyF}"
    b"{qoq$LO3jaHQ1$o$};C1EbAKf8p$-d{>UEWZsk?WQ}+BNv$QksG3j6gm6eA=AMoSH&HueH`}n(oemnWMsrT=L_(zOsW7}#rlX-M<5uiNjwy?ou5hT?mc@JDJq?tjC8**_Fw&wRtB~rFA=rUo-o2C9D7!7{Ed5L+d`=fHU&d<WT5Lm*yh+5*#Cg$9z!vddo?G(WAs@2KghIdUAB(_`3K61k|(q~A^O#&d1CQ~HIp;d`V{WWye;6>AgxX=iASCYUNck*bw+s`^y#EY&j?$F3xX$&l#E+pz~m7!tBl4iZia5iU=Ourj(JoL3mWDBr-xvc$m|54ZS(y1cF9Q~$p7U418vOFS|=O`uPQH%L-t=i}kO&H4*p34TCub_a}O5NAPTb0IVUY-khLJ3JyLg5CrIujV4vYf{_!2G)H"
    b"i?W!bzB6w!1SYJwf##~WZj6|efl}I-`eTcIO%HSW!rkNaxykxBj~p({sq*XGw;aAe38eDjl?Pkt20T`{&umhFOsE<-fEa5YpcHf`H;%`fgT5aa*761dlxTY)Tj7lB!R!MC%-kpmX!2%K0qsDc&KF3ZTx*oV2@=D2Hl;GoG^Pfk4I8ortQ)R*8`Hbfwd9Kd>9UVEo*kOUpB0e$mqk^RbcEVt%z$Da+5hi&dnU=DKI$>*<qqEqBXQ7yVd6m2_q0z*fh@B&W(6%AP1)SEI1WEhOe8tAbgV4pb|RP8p-uGoFj^51S~h~<^jO>sFgOg8Y}yC=+dFsEY?7=JdW)^wG+HZ-V~sa{$m^NH@q}C*bq%%NY);Mc)Ae?fIOKMDtAx*!7|wz*-owHSJzMmd7Q5B|1ld`Am9`>&khGHd"
    b"G*_P#v~WeaZ~Gn^oNUwEmo2LlpZN)#l2wnzu6@Hc&NVm5HN3R>I6kdW7owzaW<(&Y5880X!l+DV?!M${R5{d4hfaDv?sup?!}|>=r-=s^bl}GY!ez@-#Qz*(2;Ib61ooI#eMA~?>jFhkz24TEH6evVIEZ8}f=|-XZYvoOsT7k+&X-O0#b%R5P3?j^5w4OzvATTHKb+-b(Gt7i7+;!}FiSt5`byW8v@Rn@#{c++@skhdq%Zi0Tug?HfMsM|w4EuH@<s|A?m?{yW6j>mU7;k5;}#kl(R!}X`=?7(C#yP|*$H!n<kTKVze61yR8)S+O^d<_$DpEdD5)b}9&FeMHO1{lu2DPD`lVg2O$eI{G!>7quTJtQ;(iXuWRN$~E`+6|x6~x%;~Rifc<Fr{`l~Mk%6b_l1NoZ?gbuXh"
    b"{s_UF9ipe`SuHd$#B56vz``bclou}z_GWHlN*hFuy1(b6T2N+%f0WK|X-@nN17nvL#m<@dZlU08dNU(-ykDzWu1}d1p3~;W&?jBcl?-n&dtrx)WOzxyhbes=)1RfjbYr?)`>)^mPD~B2l|@d?p=_`ktFYquT$BJ~ED*Sv<?KRtqmY;AJ{2SHCP>AZvq#F_Zy&2qL&IPhzs$7=yT5a`C@@RdNiH+|vTM#yEoye=kqsllzp<7oLft${a_VXyBz!h~&{>q|e5%D>3^oQ7bS9sr$%%(7?KpzpW_Bl80*l?GQ{`&g=bKykYp>zH$1$-<@~FH}(a|cdaGmoh!p{U9j`0D4q3|WB+Xd4tuT+4ri^51kN`mNFsPWBu0D6q0#y+lJ*SY4@EmR~sUGGb#+qD&XQ;k47UU|T_U%bA+"
    b"k_|8hK5Ck~Xzuzb*UYN0aW)O#zEaY9+zXQaRAd&aZ^Vml7OuLdM2~+I14SdZYR`kKzLig-LLybB2YRkU)Hr~po_Hd%MkpxC`A1CCBU#0Z@i~Bf5DLkZwh_G)J!s^aP~&)i+!(HP;N=pIOiIken_TFB>Mnjq7O-fYjR8JY5@U$S$J#*8#@N_sZIAv#bjJPJpNZlpXd}l|r7hD1=|)d@4YsnnPe$uo%mVQpVyb?=psefmdWpHkO<UdGB2BM?Y&Z>BTD3!m!(-7N=VulC&xGO1`#t5>vX-R(qvJ9O(jv5wjQHhso6>U}jp$!5JBMX)Gro$Mqw}HFVV&!Z2K1s8r|cWBlglp*Yu7m)`45z0OMbwrB84tdZ(vXUJ26YZ-+Q&V!l-uO=tQ-eg$M)^%4vRnr3Z8JJslVR%Bz*#"
    b"rcK~f{Taw`7+JMkPsEF5(TVc#u}q116G7$|4*5%~wLQQ8JXQ2*EOtbGHX}R|tkQ!aW#T==n#R~wJTY<pBqCJQBu&xGf_H54LBVkK9^xbUM^f!647ZVf&<_^<F6P4aQIiR?C(Fxx6@uw>>X+sDmk=<f<#R!2T+DS|^yTj7;^VxbY+{4cLQ7C*EAW<JfLN5+#sOS;tq*j-Y^%y(CDyK(NS@V7*-iV?jt6-BD~X15q^Ab?Z_YpC5u}94kEv4)XTW^6^y4!jh@`U@FqnS=6$tyjm<~cU-TAExv6-i4F8PvFaf`LP(CMNI>7?i?S=Ib#>S-MwFIkNT6eCGr;~&VP<T5I4Wl=3TXbw3@q8qS+xO9zm9ukM6lL$L)TJ>zNy~uiYl|yhAxGxBk<ja-l`hv*Oo2|MrLf{-%-+HKz"
    b"M@Xa+eHlc28Fcz@7)jeV*B@np`ugq>DU=?BfH{#yI1m1itZkNlQRQt7PbT9CIW@;OK5-H>^Try!bDSF_Uq>s6g4zJ_Rz}WX3m8(2CgwesdN#THNZH5Q*V}>7QxKX;o+t0&1KD961oQ2;zIPA0S)aR8a)7BF3d)qo<$jKO6Ue})P(3e2WRaF9+8U|mrT~e)XNBs9VS0#ie4FCKJ%deqk434x&*5gQ=-F!w)VIj4-6m3*O*0goWo4oTyD1N`?vy)yClx#;d8(Ch7}pEI;V)tqYmWVLSp-Qi5EhJ-*_naKF4ZKYh^PbEc&USK2L{-sDrOEG4tJ+S+l8M;c6wfUrmd60O@~JLLr{a|&lBT3PW0qa$|qP8L=yl@0jbV_3$CAwKozXZQ;O0)cWw)g#{gXAJ4^l!!T#I0M@7)&"
    b"^JLVmdPl<DxD{f=`T;leTcG(J-;sA8d-1Hz0r8Xgbj|;GL!hfBOXkQ#FYYc<@a4dNrMkaNkMx7QkyzcRh}J8uv+TBP&ic_n`Gk)~_rwuE|GkhJG&~MEgUK;DFQGd3^LDqO-1eP?sil4gkKF$K3wEPbV!=7fp?shlXNP*%_x~Ov@jGqbS30Q-TI<{Uu+T=TwvoD(v5EgP@qvYI#rkVzcl(PlpJA4MyLSbTP=Za_>YXV!>D9p}@g9CY{>a-&R2=8yRwHkyb@${Ri=cY&eR+8eiw~_NVIoa+<3L>NpuJzmCJss(^})+p{HMWp03G;W+K0YgN9IA;rX?sriqani+N#Vf-Y(+QX#3~u@rzxVhKyU!wM7ZtB$pkNPYyr5>!iYN?#Cyo^G5um0S1iDN;!n$*+2?!eS^&6rTPJS"
    b"ZcyBbh>el*8uJR`Rej<_*csKJX_*@l;x2V%RpF?|5JvWrX(AN`XJna<UW@off%!@eThD9R6FvJq1ZL&{F~Y#MbH9e{7FNB6ore{+4F73YNrsM^&WmmKy~kj&s~xn^P$dk}wecf`19w`D3EH)c{UNNVxmooC$YzofzRMl(Q>VVPYsV(S<-Gv$(v*0fj4zRC-S*#B47B3RYyC%xue-$_hESgTaywDWFYKV+Z3~BT<n<j%GxG)VrfJZ)&cP5Kn+<q^$Wi7qCBuBv$z=}+SH;o@{;Vk@0O3=5TLOA+^3*o#Bg-ybi}&U2G?y761eu(K>XuKeii+!(#~1(6@_*9~pS}9N+SGr^Bj(N=VunqJ>ABw?QB?l)v(=sQ<1Y-{&+TJ+2w-hgx(0WF;`uxm7K8K@tU=D>r4ItA&J9T)"
    b"#wsCmsJy(m6j&!$1(J2uvOUowRJEkEh}=6Ms*JHJuFT5=Iz+^o$DCak2bafqj@0Zv)~}wOLb|<D{XB2}pWe#K$usQ58ouOYOB2xY+H<x6U_YIDreia+0-1cIR&uN0Q4DZx%tDScxvg75?(@i5y|P#N@i)89HWnq;j#T$|#P{&s-rdSWk<&<LvlYq!N$wRLpZ#J<3ra%Ynfi^UdA;vzcJTmHA_}zRKHvCYQjZ=O(2bJSxP~!x&T_IH@}kkCrzhXNqGSoI)m{Xq+vMkQ`qRK*8o&g8Ak-okKlLJI><{2IWaH3u7YQkg5NC}t043P!c^G%Ba!sWwCYxuqrr%4^_GV0>o6}OPG9FfP`}zGjrsQLNjt~?<LuKsl64|;91ZX?`W?Z2?J~fmFD;~T*vq{&q5!L1F6Xm^lTXbi1"
    b"(KO2<LrR@>@0fH?SmpW0^g$-8*Z2k+sjRnr-L<eoqMt1E^n2!-YhQApvTbe+H`&kLeF*OEGGqLwkGGt3avyVCxeupOg{Jv_^uLP^b~!>Y)B&nY1jkqTkb8D<v|)7>L&+uv?6B@=pehlg%`KE8Ucekzqlh2z!hcjL5Um@sRkgq^I`e%q`=KEHR0A^cVM$RNS&0O@qBH=WE90;AvbPV?)!=TO)s^WPqkmDMYdH8Yr0mR^j5?#W;xK~|CjY`687KCsj+1f|%Jiwh=>ZD!u3VM)SrSrjx{6LOm{)sN2a=P=LVec5tgC_jPDv!!x6I}fv4gsgR4)y$M9uw-*TS_Bn8f=JPum0fhJ+X9PfXVEWO*tr*K{A#x--#TgRRBb#kdLcis%5}l-9yX%3bnrxx>U%odxkhlGOLx1;SP>"
    b"dS#yR13ytjmotxk@#KK>&QLL+5ElcBTNz!@>z<L1-{f)pclvQKE&iIZmwgV6gg&cn^}RHUkA|C|D(0DYkBBv@{^69>_(SVKf-Mf|CGMNO456y$)o6w94txAi)9qxwrNYH>`QE@~6~a%BXy^+Rmq7C`icZ}x#MR)^Wj0f1Stl?TUQAl&R%RIA$B$(_!6m=MRpPPW_nYXDsef7g0)CL=e(+0E-63pFT-qXr&k)3T!pihZb?*)&76^E6`L68bho5mdvi}XUBwpZh1_6l_9j+)y*)gr}TH`{z_y<T`c?P;`4ah2CUXeH?exCUIp6fl|3B>MiAKETLTDCYhx%u$WWvHm19eO_6>Masp*U1xgxO;1mV*nobeZA^~M&d)EaGUVbedX83XY5eiLER-y#UeEfnkh_}tP-ctfm-$V"
    b"M>(BCP^e3`7vmlv%>uCN2+16<-=LS}orx9ogR#Qrfu$=2Z$J5yO&HcuntCkr=dm6K3#PID^r*?{5<Xk8AuFU@?3lDP7@XL-?0P&Y4`al5AAa(o<v$Duo5@?K_0#))cmYF;YA%IbIoyZewY61gKG%|p1fuwN>&0#F2)LLEKtUO@=4NQTfX5otAWp^z!e4YiBDJy5tPo#5pNt!6rZ{r(8$_7g`qf3><~!J5%`k>b^Re|he%7Lw*$r|VNouzz%sM*__Cj72$(LW)Gom3!@l5&yFLS$kHR~+$X|%_C&lS6vwiz~V6J)b!k4lwUMUR#K;)nQ{49g}*jxXL7jzo*C41(gDIAxhvW7ZFp^(;H-Dzw&DwEMMmby4l{keO<WV0VCqWoXLfC+I_flJn2to5tJU6--J5M@bZp=~L?h"
    b"rx;)PL|&+ciSvdC7SNF_3W;0GcTAToHRbig2V8oiAT|d6DDwJ2tj!PITW!m<D{mlU(_DCNzt|LLQZ<bV>6NqvIxLy>I#)`%0~hZehmg$897osoT!wxZ-MNdgo6|sZ2#q*Pq_-%@IwhMgg8B7x|B<DB_@Z9UF;g0kUZ*3s#3*R^9@GC8W=F_yVUUPGtV`rsVoGq083|)yi59fQ*sYjK`z6LMfv2+C9zKZVkB9UW-UB8VLQs{oUFr6>6L7LHn(C4Jewm9RV>6QId`%{(=0taqQ{mCk&ukPIFhNS!vCEpS?P6QYJ27nnXT4nJsa5BHX1|vpfgYPF;L7QvmZB+mdP0{_Alh_xebQvZU-9*|QAh4szYRmlK>XfI+2H=@jEzn>PdgL^RP3LAEotM89GIGCoA;Iu@}^*%A5wWd"
    b"3h?C?acoxb?l=_wDO$?kGkJ<@d%+g?a{02#;$HBOHPeLm7d%mz=+q6;&fYo;)f1w-yjq9T7~HkejdZ4<lhK>;$rWW!t7;`f#~=N1(bVymD$Y26h#{suw0WVQJfvqI*o9YGVW9OqN?%rlo-+k9$uvi&YkwwjwsSlAb+K6%-Y`L&{m1wLgNn-|U(DA;ltY_43a&}6wqi{b{I2Il9*40ooB&6{<DY_=Y|ndU;Na>Ano<D?!`fgoC@rrsLR(>dY_$gJ;e?gUX$`ukZ~`<dwIqGPmm`P$d`I{l3$K@dh>3UHcEqrU7#c_G@N{Gk_`ahSncsgU)dO~PR*F4#JKv@eN;3;8=|utA#Erh_cfnOGG<owW1rzc;LOiIKq}z`Rj0IX2;N!N3z~jp-DTL`uAq^(U4n79e|BGp{_RDz*"
    b"BhzmKN1om#SpGs_jIFuT`mbPYn<^lVCN1oi6bj2d0SHfkVoES91bm{qUm;<-LjG|RikLIY(*tFtI$AYo_Fp;g%e;a8Jj1PFw{`-pmdQIi;HBs``wm?dfG`^XsFn~%48;^fv(@wr$56j0f=_rj`z?#NQTnDZ8$7!GY2-(xw*)k~aKWzw<BZF)kUadE?y%;51q_e3o%crgEYcpxpO6sY`nxIUI?5A55$VhQ;*SHn_bP{<=!Y1*>tLj+qzVBT0qw0+p>(8{__o@p6$)F4*2R+#0dsPNlGVvzJINR_ew}A=|F%f><`f8k#7!&}CZA@guH1z17hln~HT}KoYClDbe8p9Jt9lq+Jgs+-NbL5me(+PUDL=Sz+w%;!=~AcgG)~Wuu}njY_c6Y%u5YSGkEAJ0hojiu8`Y(WLaVC1"
    b"&o;Xz*~1QtL2QjDvD-*-c-s&7A~7B4P#6pDad3xv3B<FFU3;nZ<VrviCAdJn^8m?`9ybfGz&EJ9cG7-$A_}ySO`R@NRVP8MYk7l)tn9XnNJGCo;2=|X{dQR>pxN9oBhFZls_t16wgc-L;cpLBhuge0hRf=Zfu&O^OxIllh!4GMDuT-KIR@8*GQ%b}?Nf!~el9Vs9*x&dbKzKce~Xo3OXvA|x^9d|4wO3U%@j{r2O;k>X5&Vrqtli#WPA0!BUf(sMOeh4x-{Hybd^5`q{*L;0G~{blPJ%m0gpl~wiZdJ8<3)a^j!OlI2~@cwDs+ayS5U<_DH()pu#`Y$LVjzJGEBrD^6<!FZehxzKi#w<O*JJhosS}{J)o<{Yh@tYDNOjCfgdi+{yY4A}<saRP)%&Nq7YI6u87KM$*S9"
    b"bJ+Co@&&#kKQHI-p9BDYiF|&DyB}>B5mwSqW^&ET`$o2T)Y+rEJE?<0a`tEhJ-=yxjaO!z?lW=Uf^4aJdbL!cOvRm-zC|?1;rdobEWn}G28!Xe5y(p5UIduMv@1T<AO|+MfWupLw(+OCTj`}-HIW&vF-;>61{)DhYX2oR4FDgK2=uaWBTEv~yC;U-sKQRoKXIkoNFd2Ei3ip&GVi#PIZ$Iv=Bx@rB@GUvJCCIK?P!{e!qoRwa{UG&L*5Qb2&i2Qx6S{%hNnjI#FKw2O>HE8#J#F#Kb+KWlzEw~BL<OpRfmFV4R7~ewjc4baEyg)H$oH@&?v=sj(rc8-t*kk?lH&u^w?KxTxJ_yX5p1NUa~$ZD#kok)|We#?(@R~OrU}r^T&s^k!FNf6269we>~?ce#OG{W)W-rLCewS"
    b"`#?~l-De8JtfVYH-`DSWe3dWSf%{Ao=JlApoDEi)zz|)gNJL&!wb5>hyFr`ngr38pi7$leEqO#OLhN-d96iUsVMZJD6Oru*Ztrd;Y@<2za9HN}K27pLeJ?sdsw_*aYJ_fy*Wh@9AL3>KmeLdJ$m^RcXpkt+>sWw-FYL9MyY9bD+t-kN;IU@3I<og7g}TwVp*6s4ifg%tL3I8pG9B_G2-VsP(TxW!_}+@CeitkVD>%DaUcl@N29rvLrlIOMUa%@Q2mh+?opyikB(<-wM`>Tn=Aj}}Q6=88^2)X-d8*HO<l2jc<D^jzB#&YND~rCubY4(p`P|Q#;4XC!6XF|<Agc?PV4(Q|MFe<ptIvaNJx8)s!CFhv180|*PFm6hl|nGijA=*7YQ}t7zjNnBXQwq-B^dg}iMraQG4&Nh"
    b"5U7DI@gB!?jJrQh&Vm2<HBmw=1gL*Nz8hK!lkZ6v0zRXne<@Dt7wOe4<P-`ltq4KChNxIOp$M@qoBepbwbpw0l7`q)h5bBjED3e?RuNFO&^tUmAtwJJz#s!*bxr_76fMth8>E)Z@5*3+GjG6vx$FK_a#hZT_7RDfpPXR-MH1fox223ywIH*LFo^X?zBV8oE%WYELN!jcJ|Oh);+QiQ-KygghQ@z&S0LZ*Kpo9HxMf52x2FPUNh{7mn)h>P4;#;4v36a2k`&ALP;q#EZG0vc!pg~xYH-1~F->OfC6KW_Z)n`VL+j>bV);#0BYoB9%r7d);I@UsoT-Wu34yy6VLx37Q5a7-_YGpHkD@O5bEwS^#vWdxR8}0K?1X2oKNu_uNn9iiwt886CA*&W%cSaJ`kUPa$vQn2Z-5>Y"
    b"K4J`U*>_qdiD+le%GFoCOka|m-R<|7t+y&K-_85corav#D~V~xYgO>Ro1>~8dAg}_)gzwaelRE`k0xN)NHB%H)Mpu==Bbk*u~PXPKIBcyK5b>!DXr->_Be94IBW-2U6-w7!(2ScwdXE<dt<E(Vcige0&j<g2FOxir7UdTnq_&REhT121CMaky+Kl@{n%HolMpYUFnbFiP0NK0i^pN*#k;lyxBvOja7;w==7@=-=<r>tHxE1V0T&ttEaxwrj5+US{GKlKmUU0jBAs29Eev<?MJOgr%=<6%(p8wp>q3vry(%{VbSY8y@Tt5V#lm63zUi`AtcFbgy}*+KL?G99&DlS-X~FGWEZ4|4CG)B>My^G?#^MJ)ZO2O@bUv?JP?qNoG^N-&pFc!jb+8u~=j7a^_I%Q}U!fbgAFCPc"
    b"uDVkHmSu)a-|$1f;sDmaP|J;J%-ZDz*_-LYfQ#WSh?D}2lWybZ>fgz&j5)?rS-`Ped9;q3vV{+gNjW{k@G<_Gw*0ihBxOvR%`0MGm|8GhvGJJfc_{+s03>VBe84+UcEF4WTvw&qKU;xdCcL-dgo=wey>Qn`4JQ#(joz;P=<_F?ga+s--XfS~l-z;t)WZUQdwNJFcOf|ZvX8|r88w13F`&3NTeWDm90u|}_nf$OxZEXBc-9nByg~4zaePH-=^+B}^b;ZW0&C%zO7+VtLO@A1KX=8A{`(@1q%cp|Cg{Mw5KpfjUfRaBftpVVgpWh6TdTlBqARTuU2u&Qwxc+Sudh4T8fi6yj7NP_7ELMf+vw=<|C!P(cB#W(7qU>g{AVo#XKZRx$upd~oT@vuJ*&O10V;29Akjuij^i@A"
    b"(VG?+(z}}$j^1$Qw}}pv`9Qn;vaA;5)Q#y{aLy}PfSYa5Md(XK?Rc9ot|1UNR~@eepYnSpY1OF>!wu#?tA*2tlq<j$$kos-3K`9eTE5fy9xBz^mL?YXRpYTG9ooESU-X>;q(X^mW*KKnMJc)IgOH4^-)mIM&@-{!Nf*kg*uILf8DC6>AZJ%Y0VOC>yp$l(i%UyT$5DT7ssGr9d1eaZM3LlRYYUo_HI<$qLzwI?33-;y_&?4pAqoiD%xR`|Zrc<Z9pn2Ke^;GCgaH7SRSn90VER5b_%OsCaLYR~_+0D?1<g(y@ht7<JYTQK7EUdKCa31*xD#4xu-H#*vRjaq6e*}69ygg2!dqbKFgr5SO}xXeJsa6~hW<&FNovOlEoY*lKYnHeDzNyy`dkm#oGJwNQ4g&r-bS{lTaUA&"
    b"h@!0h#V{vsg_QZ=U$TodwJx#8qY|5DAt^ueT_$H5l(ggu)eLoDIfW3H373_@7{bwAFYdL|AP|cpR<LVd5Mn|2D9r08U`xZ%T@U7Ea3bFR?qmGWlsa-pYG-J?36Gg3S$D~A!g!0zhl|88Ozl98dyOL`U9>}z(H^MMMA0_qpy$LKOK!9mT|DF3%fQ}_$h!B#Oo1Fja(e16$csKi?vh&Gfd9uWlm~?GDZ48-lNMQl!izZ0(CSdA_AqagGRd-?O`ulh|F5oIshprD<r6r+6e5NPpiCL66>FNT>+vC6o!SVY|BZq>`%Nb?onfaMn5w0InsASzTwwQ0YBN}w=}sw+K3&~G29#r5zuZ(aY6ZXPNlun_iF<=bI&SbPmU_(MeIzv%d>!*yag^t_1V#slA@jouwvkp@`)ecU{Gype"
    b"Fl)-%r-D`IvqLrQX^7(;YxMT}(OE;AQ_}RHW#~7e%-GTKoc@8pYNIAfdT5K<zCvx9w@$lfL<Su3kY_&j+MG=&H{h|Lr8z#rKfyLfk?&(`D}?F{F4E9-`L`=T9(=dnlMHWN^e-7#V>(8&6zqQ^DD<GgG7kQm$u@POSHHom7M`Q8ZqaP0_ZXjN)fn-AUh?dk%n>LOx;enl*VL*mi8hRcG-N{}8A~nonrqHnE!P+Xq_C-{{n?R*E$|w9Yv1)-q=C`(lxJU9+_BZD={)wvUW(N=`4O44k?usdG0U)uXj=u_01n$w+X9cV1GyL;lPja^i31Xe_)4SP*BO!X?xEkA#WEd61ih}3<ZCkQLqfgu>|ZYLXb%$HHTW{1=9+Ras`+wUK`GltC|Iy8kK?=6a4$v*G6x)KW$k9YxD>NM"
    b"IKE-6-|35F^5h9wtLzpH`Jm|;!7uD7i7T9&C>v#?;2N>>6Q#CBPk3@&W0x017$tyBq`Z~!(zcjyOc_ZL?zIS))7Sc7UO##N>ub{Ly7xrc&E2?`@&utEx{W)XtM_CEpswu-f)Q>IS&wIMqX$LJQ|{Cdg8f*e*5h6|Dmg++1NnA$pgEQWPI|WX8pphtZA%n&t<+fybom1Lfd=(`r40B;*-VkPeC<He!ec4xqy+Q{)d?aZ?woZ}_iJeuLwdp#j#Y7I_w3ZTyq<0C7r=iOmtaeD$7!F*n#Uqv|Ca*N0?`jtW|tmCrweO&;7=IH<EgB(ZYLyQX}JkVU2oRt%d{R2JR?YdNGGdbdRdHFy}Qww5Pxa8EU`z#YHYZn*ABq;HQfBSU>>G5De~pyrl+W35Ed$`igQVzn5p}AZWfA("
    b"1GbX0nff&|KiC%ck5-jYK0Y4+BTZW!n0%8uV4^xe#DS*>Evl**>3WWo2q^A@?ckOs&Hi?#XsT}N)3pP3GYCd+-+fL3S4m6~$G78LsO>6nBd<gZp+ehg7AR!_4<!C+ER;4^1b!NS+XRv_rPxx$_HU%^Pj;RQU-D=h9#z^_e;W`|{d*qYj@N*h5PB}1w+tLv*}X|{4P_>)F)H40`T=OVY1V*J?PbF<uP>DT9eXZ_9#{CArjkL13O^m{Hrgz(d(IQdRL*dEHU`2J8VLit6*6Z6By4ND4|i>4^<F;X9SQ@6<Jy;hHE#>4)VU+SS9V+~&^4o7Ft&bVrVc~`h`0U+;ZhWb!eiEI6{C*G!&)s4Hx@ai=vd!_;@Uo%uYw^QG(j`M7>tF}+?>vi*|y+WYCJ%tdZ`LnxufcE1PktC"
    b"-FM;W>h033JyV*wJFFIC<yFP9KySR>Q^j#L`EWmpGhYTIf>@b-DtV+4N?Gi^<PT^7asQ?Ip&nsvx_uu$8*;l1H`wG()+~j#oprI*>ni_tGF3#;*mQOyu<!w@(xwcZpp|$=n|!-ePFY}`0-rnG*g!5?9mExO(3Z#psuin<={YW<m^dVYdJ*x!T|g#=ff$}z=_R5A@nAj+vZ-Ht87sNJ5{MrF{ICqPo_hQ)wA39)bpgBG1}r{CbE_&VnfppZF{6rnpJjfFwSbY2bYQTh*z505nBtkCxrQvluPUaL-fU5zvHjuo#Wo&F4CA_f9FC|#pGhB|C5Pj9D$SsFK+b~*yE#Yms)Pj}mfsgb0@`U%F`Om&zz!V+?WjdVdwfVQ*$dt!&r_7ZVAyNyzyo%R+{iQMyz~>C#N#sbKh6ri"
    b"+%?$njuNSn&-Oq8WP>KU&t7d$(7zhF^PAPC>()}gic6h!r*0QzLTBI#dHxxNEW_TH)NRenY%O>}w$f<)<mOoLGynhq|0Mut%seJ!00GaX0<O0V@1*fSvBYQl0ssI200dcD"
)
INPUT7 = (
    b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k<zzeX0000j;$*c;OhN6X!L8Tt<19*eMNW`gv)%1sjQ}?2i81piI5^TB0hR?+>E_1H4D<C>ZOr^nk)KPHw_kC-%k~M$!T)ET#CbJCp0E$%keyN6HEx|8UeMeMMhV!Ug(Kp$*Ecx=F<#-|^HrD~S3!wUf`NhzXwR&H9`1^(YKxUFpGxAnJ~==Bx!G4@!UmGLAU~!FBPKhcj&EYiloS@K!YFS5uvmUtJ7c38P%h?cH0b-&B!`V)b2R*xFs;j2DnprdsSqe|cZB8;{>X2tL5I5TDVbKl-O7Oo&yyBSNXrfM3W;>ZIWAnRd3&8EaYgon+xOg?60<_{<&YV56JV-1c&05Fr|gYoYa51I?akQvQEYi*tAcG{Ho+#fg7C3CCjc)O_fi6g"
    b"&scy*A>j#IGSyb1Zv}W+${E%@XP@@j7H3vw=0y)Emz9}%lunoUp>ee{mR@e^1Kwba7zSR|6!uc>%COW?up}q-=EK|LkH@S<Kvd<r3#}~Bae`2!3q3s}On@P)sbRPxJ|QTXtN=dE@OT1?%~SK3^hL26p|cL4MFz5<yHFqj1B+7}dVEAxMlqC`k4vw8@pr<8`N4KK0_Lpr=3gYYy~k*X@hnaey~1$^s4EZ8E!5=X3^I#o*&b;h740wOC&2Q1FnlDvgrtqC1yr1gYGrzcxJ$+lqk?0ZvNNqsU0p$_9F}nkrdk<u(tV6TGjeU9Gdm@&K^uka3?;4}9i6V2o(j^unqMi3l&wcf<@c)j=k|rmz~`neGGH8H5I-vK{VtReZgK(OLw_dd6>ajt)hEy2=ImT&$;>o5(kk=j*v0`~"
    b"Vtkl_uD8MkE<|<UYHF*eZloIoRXHY+mx@aAc0!Oa%K6AtVhIwNsY3CJX#k2%DP45sH@&3`hL_R3!iXtG5htwe;O`x1?g;STOyYo|1Vb>@N}$0Kafpcf_)Ofuy@^u53$+g0@G4wg=~+lu>Q+#-kMyfFXcJzRqF~#Q9fva2idGJ5_UG~kVv03{pBDe7KybF3TIhzJ09xczNLyV&E4R{Mxf;Ln@;&LlS{T8@P7o2_?H)BI3HYlD%*f@nWaq^G)+m60E@s!r(k7v|E6+2l<N0sD5EbkXQvWOe8@GBV_t=b}kpXKbY3V-HnALtfr7n{9)nCJ&VxmuCQQ^Q#kO8ReHSC1@Z(lWQps2VTqvqivEp;-!F2LoDJ^lbCUBuKj=>B7sK>};f_UYG{S!@)Cfwz(ugcr%%^9R>8%pm2K"
    b"&_av4QIeE8=vVO*hqOa@m7sj=sa`ltU{~<wt&rtVB3_OB%B}As(CojeIeN#I`<+MkG@TL=_D$SyoeT;~^Eefn>4RIa^56k3bZxaOwx{;`4y0DoC17>alC;sIH0c>(R|3qNn2s^KVGjnvlNqW@s78;GEk99OumJ2MlQ(}iA=JlfN34buo7jRZuKRsKyxL^DXnW#QxxYBJ!zN0`>c=U1dCGane{-VTTNG5_2OV>Sz_9rr1(mXWJl|DDQ>t#ACB5X38hvto;pbx)hZi|qsN7(lMQ0sa88w>}i1aLe^ALdpe0$}!T`bw6_jH!~f-eCWV9da2Jw?uwV*@cp3^BjmPBy2|-Q*4p_>6cXO0zD9QV|N-yz~?5V|DHGl$WgHA=wwccE3?D!NtQBt(4Z#2$x;(vUBV%)H*)k0`OUH"
    b"Zt1CziY6P;Rk6fFyU!cm<=Z)*{);C&*M(B%|12$@`G=>a_VxBq($U00AFd*spg({^=!7T69MDpBbcASSyAq!#KeO`m<#@?<V!OmYdv!#gJ~M13>6Wihp(>pF>XkT7wA_w!`aF#rszX~E%LD|XY0-tEpBNXe4^Fd>M~v@5Dxq~}A)KSNUH4jE2)-N#kPD}dqQGosQIs$?ES4#j6c?kR8@2(~RqzntYXPeL%aeBQr^7~+_yHCnbA{D6?TT(BX4Ygs{)oy$JdVD^jUvKl#|R%!KsMR}8y&?pD~Y^vH{1~*_~v3IHGkCY82Wz*_TW71)d%tP4W}R{W-wrByAboBzMV4-4>(IO=e<WVMHgR%MemCb>!?E!BcI8#9;%rvB4A7V(?aN~jyaIT#=YZRqPmp7oz!HNuk|2xSR$M<"
    b"gjMebtZFV&fTl{b|0M2$c`Yo#+PAXRoeEIEkYZ%c)RbKh%!#GbovjwVOi@{-pDCG=o*-`jQrbCc;vw2s?N<1J27zA|?FG3gnY-Ogrt!Ia+xP>IztFY@{Tk$c#ee~udGC+Q`tCv&#PV=g%#c3QS1m-KS1SH86;!PrGW%iaE>2HSzdkAIA+pYZ3T54W)m|HOKhGhg#m-5;7#%(BE;Y!_@-^1jOpPSMn)6{xe~F0|(7QoHfLl6vIt0LFkK8mt`5?$HLoDtAth#mJ6_ynCxv{|S1m-oyhtNro)%KKGswsPZ%N`u_*+nk1Tx)Q5D~8Duj0%R=`Xhv12rgfTndp&NR*E*Ju6>PowvGuc=gpV|$Mt}VMjfM0uy~#p8GLf^6w%TjO}AaK@~a{<+g40zNbuo5%+b-HR}Pj@xCt~c"
    b"EIo)vF|!<e9=(z=03b(Kuy_S$-uPPv7nlLus{%`v%>crXTw~_~97Q29ElFO;pbjUNn4kZpL6xhy)CT4w<m6G(04$G4K1Oe!->5&=zF6Z4oZ#?5$7Bm|5<_h6-Q{dv_Ng>w1Z&Rvzc$6kzLmuNGW?JKqqZ26lt|1tzRH4l-wX*MB(DcMtKNSTU84S(B&^uaIoq(ZR*ppwyKfTban~TsEcu_(CCIbJRmF*RqvT)gQ_{`=)9%(%l?cK)u0E5!P^o2@ADY0*Msn7(Zpqs&%{FN-V^#Q>>~bD&EOwaAMK(c8Ze}zPjm;3#qDm^(8#}R`JP%~dr`tSn&q+>Rcf@*&aruK1(9N<3t3DXapUc8X#UkWqI4fZgMO~L}crDZ&=4o6S%D{*qW==xcijQ>n3l#)U%0qqrErjI9(-jQe"
    b"gZwy+#?*YGyX8ipeCz9&0a#`#gnpZ~vpmACv6r5R#w;F&xmVE?$cwi#i_%mJx$^jdrNyWlP3vMoOLOhkf}{ljjbsh*!A0-viuBv<5j?gn?|IaQpib&38&g6soRV}xLcs4%HwjVA*8!gnfuRDw*-DpGE^uURqsJEcQ_#pP>b*Q`lWMWA&dpd3Q6jkhVxkko_tVeoK5?tXf)aJwQG5N!+|fj*DkY!eFEEQb^L8t(#Yf-HqujVOL!frdqREL=mD8(go&@=0rJ{x1SvX0CEZC30`R7{UT11e*bHTr=@1EF)ZqO%&3-zp;=@)qN!>81uEX6#R2gq*DMP+*hhH&0%I{WoSPIu%#gx{l_TWBM7Xm7F4IbJjU%()c+cSNIxTC~l-8g-q~Kmia#w8(o+&H?`sKzTBMUE>M*#7z|h"
    b"W|x-MFXHkE17h1O3FE>^6c6*Dq4#r<Cg+hXF@AP@Y#0a+eW0|-&WS=MNyc95Z!b-~Dp1BNjmP<uo6<i%mAp1st97_ih1Dt;!bWb9Zj_UmZEHm00U?5^h9tWJqZc%qXYvfr9}4*X3x_iPP+~(h8HuPN6&al`6bP*!e3Q6An}-2khLCay8v+evurh-b^CGJE2e~`bj-B}B3!XW`_0(-npofBnVS_a&=m3`x@>r)nApm-FX2c;I8O&v4FMFn0nH8aTvP?XXHBOR?7|sg;&4&)3o<SSeo-8ji_F#0b!kdUeMH!^r25l~ZQP)zUOjB^cW_qI^Z1JVt*Ym#$GWq~1=R%8Z2FOSZqs-1>+CpX<;&6|=#J9SzcD<Ew+W43ozsf4$AzZ+nFZQGB0~#VUWORT$T@O#D++udDmJ4=|"
    b"nZ5F)LBW#M`xJx$kWt0jVL7ofbAO3YCrYy3HR>o>16j;2ba*nyIA8uj9Z01u-hZ3ET<X!sNsOe5%i>KX-p;Lk<_ye&RaC<ICo5oJYfS0AYEy`VhLfOHrqT-yNUy;M{>;|2Ru>cOz^w~xQ^;h#9;8dUGDU#N;G=Af9WI2b>}b~W?<af>F%NH&dj%*Wo5)2HO;EDWm6rjx{T7lwfqG&~)zW4!jaWGTCBG628T9vo-(s?ML7%gsXOx^Qt%Ajr*9_AtU!p@u0Bijll8A<5i9G|0g>w)aR518(3B*Xd=Lo{1ZpkcZ4pMj_&6kv|S-gwISr`<ci9AZHMgV4FJ+n*WaQ8+ABNq$C%hwG2PajjBfs=a+xJGr?-+O{F$Ur{lT+LP~aloC19<bHY@*-xWVgNHtZ914XRLxLbUDRFS"
    b"j(H~;#ElF?&B{-JOGKt_pl2>0M+PE2l<`T#ll&ovs=jgti<))(0dQ9LGX3&@m@bF&f9>vU_1U*iwp6lZ<3A4<nrwuPD(g=5l!SZ28Z_>x&?~{Wd2az?^~8J3!yBCVqB&?c@Tejv?d5k6%E2%swa19}hT$EGrqQNnNgK=ANmUy&&WAfPCB1R<$RMP_yeDd6QS6d>A8~BJ<T>LdTZk)PFx41F(V?h}g-9-B22PuuZHy6;&Byn>gLBPY4OIrLB^1y@7OS}M=bhnb)>5?4Ve|X6D~-!=mLF&PS-8MMm<wanXj-Pam8WFW6O%=%CCBe&FrZ3|81q(@QIF%*Xt?S#?2Gd~R5+i9A4c;_V<Y+oVaOU%h&{5)(%<iwtDfh;4mE+$D$c360HVgo?KOf0;_U2VNwusFJco6$Me0$o"
    b"^Y517)HH5wvfh&Z_m0;8Z7w9!@#UPCvF(;dsqt14NgSi<NeNdJIBEcze8qRG85jeksqXt?>d|DhP|VG-=Pvhm7G3x|O_PJ(Okc>0zTXsUY(Wnu_U3lYzhbEje3!%@U+HyrvMr?n!5uZ^S13(%^;$h0@I;KyG%Yzd1OE3l58<*Fbix3JKg>Qvt7#c8_{kj_K7G?-zqq;j(6ADU;R&-F-*@=#>o|mS@2uobQhdRBFhDkoB7dlQK*ybyQwjgvkAPN>=e=|%sJBtUm4?SdiDKI25LFvXzBZV)YyFejt%iJ*%2OV9y&Ai4em%#9B=4}}#nR6u=Y&`-V1LsW)^<x`c3MHj_yi^XNODfJ6UQ>J&x5n21Qnp=WoHd#h5a_kcNXhZs$)COGTJ=d)}cz#@VIvTdo*FG=%XjmW-l3y"
    b"4K3#?Rnp!QMvf`MjejG20hgyV3<V0(gnk;L^~!;-W1{oVq8CNI1%uWDCT(W8G^}<&v^%Iz*ra8LUTGvwJF%%fOF>9h0*-Sjv=s)YB<ilxVlcxA^cM1$9)9^L=RIv6XE}$p&Jl<qK6L$yZ)KpyjE?mMT!1Q<A}y0C7z6Rkka97#o`@%H>Dw<e`4}S4+$IH;NcT|u*DvX+kVs@~R(U}4%4k&#F_B$7>}XnoXOkOhnNxEJCW$FxwyBe89^z~x8jT~2)q<)X3BTpux9=xTBw5`3t({o<nVEt9L-wumc3em)FGj1;;h8$igwgs*)hei?WvFlCp5&S8$l}wj!pQ;d4L_;deY-z?i(~QWIh*@=`ZH2=K<Njel=y_<l9#9!vTOrE7b9C~?Bv1obI*LH+l?1BYfpAuqWlbKS=^aA"
    b"ZkBVfX2OCiIQ%K?q?Qb7C_6%F765vw>Uay3;q0kkVHB6bgTQD+<3P<^$|VB&O^6hD@eYtHpjM*r4Y*xUB+|@G1}Wj+M;=Ogi?>cyrM71209|G6iwjWfCG4@R&XVfW#I+A9EUsjZnY}2>{iJ*Nmr*O#{@qCe>>e-T=2(Ss$P$NIXq6mA=mWe;y6vYxdu|3fI@OZ;bj%5v8b!4s@?Bd3OE>v??)c5QOo^{)y@)(o*z`KsGX@Yy97kU*1v!b4R9sX$KP(IZ{n$kEKz0=DO$46kC(5EDH38#ag~gCK&?nSr<Ba9Dlu4PTsIut429H5kFqy<1S>n#s3iRX+-?N*pQrI#Y@KHHBfNzV}A?|Kg2bF@U2VObBB+UsuA^jKefMoHBBY)v~9$5ib$2}Y=g{dTSqI_@0eLk&*9Hcv~"
    b"`9>$FfOes)pw@9)FV4U67H!1V$MlhtYmIHaqpQ&{9^3mx_{d@*$Y;>CWnKGL!$NknorMa{+L|g8=X|@Ao5l$Sl=_57c)QHbm}^#&3Pj@E%h1GqxvWa0?r3=j01%u7RuyzXOpmhi9wVH<M7W>mIh-w%xtj_(kiQFn4Hkj4Lot%4ann-AY&8W?VCm%9z1J5FNrp}|h<=uvF0(0?@k>}@*R5Z@p=}dR@v(ScgKk%Ax_kIT9szOT;+3w{)KlglxU(cjitl6{PUQ=V=*w>TF>vL1oF<iMm2MePq<gFe0y(jk0Swkm+DEFWsn(lk0DqEAJ5a2x{E7G}<bpfMmzxSnGF!RH$B13dNP1>gI=Hk%viTDp0RgS-QK;*`dk_1lgqI9XSHNR+j~C+gLv4E+hxIABWP!)nFf(;^JRaO%"
    b"J0OcK?%4GyO=E}VY!Tlf{VD=8fz2@Wd?m&VZE(5J<MUF*(tr`lxv?x0d8yI9^690pamv?uwH`|yRUCUwRpjE9a3;lO2wc+ze3kKNpsQWcDIOgh<_R6d9LN_(+ntek&z;vbg)iZqQv0(L%*?F7#mz+$))tmbty4jELQ`re-U15J(8l}vaG7Gz4CrqR3~27)q1XwwfKARiK-tz&SgupNi*2lPue}<U7O&Y|yD-1trlx#h{0$vvEFl4SOQ%??&VWCCX44J3;q#aw9~C#tU^VQ;(cq^A6y9B$TRi`i=Q!xpG&Gy52)uy)aW&-xttUhcPrVA*o>go72*Am*J!`qE182w0D4^r_IWs~?G!wRv#bopXdr11meoNSmxWsQ@;+(!@K@@!(S=zG)i2d>#veVx5wkNm%)m{_d{>QD`"
    b"xVSHTA|uo#B1YHumv@{7$6)bAV%S%khxG|Az{O{`>X%j<&AeL<D=!W}8kF*Pfx~M}=@Y;y%B;Da8ez-3S44WFIC$V|##IfM|7g+@A|W5}B%<?)_harADKQ5i-(eZ?(B!$lmP^rti)L^L2mqENC9pQx!^`J$w<z72V=vbW9bke%je#!gIzFa&LNV`lw&C*ojqz4{AUPIQ`JGyC1CfDyM=!pVY>mQ$+x_~?Eo7n&($(I}L(Z+K>4A+l2)NU8_0#4B6tu5{=ZJEKqXS&eNCf+Isax)V^stX{y?&iMxR9^@nPb5fsPYa&s=sh-hxen(SZFRe4M8i9A~l_Gp#}n`KCaf>4d1^9HeR6&Cb63)hW_Rawb#B!*bQBxlq<>kjeL&I#iw*9F|+V^XHgU6zmjGphvxQJ4(Y*R2oI$y"
    b"2p3%V3*9mBcate8zR%Uwr9FC*hv^;0w0^U&;uTSeD+%ijg7HIMc5<eHBP%Y&%PU81hfNjsUDgszo!@qvBuFk&zdAW=&_PUq9`{9Q2^;3V%Ou^pq2AW0e~(!_2liN&6tB@qm!@tO2};o9yh=W#msvq^Fqvm#QBhZA#YV-u77EYm8d2Il6eFuq#F61%e<ZYj{_@bu;$KSuUwD)<C=FfMIiP&xiKpxSd$RWq&MX0#&pnO*6u=}uIqXv>R{{EYMFS8?4!Kx*C{<WREC?l6k>ho25oLh<d@f+46boKZ?zCVkgjQA>uWm?3A2WrFqLtS-6?o+U0iD=Gz)ch~W`sWA3R(Zzn8Z@<k{c$}TUw?LYKLJmk8k7_lJH_&6HSwP3um3vr_xS69T^4^ukeI<e*MK8*LniTOf+M;@qy&3"
    b"X*Xe@;oItGAEb-!XCN#=l?e7%!dM-Buvg7xg0FTIH#$+D^18?6KOP5A`bWI>)U3F$wS4S-GRG_qQOhhK(umDQj#Q(StEe{gu6n-YZNF|29EUveC5U&toB;qj2|7QO_BesnrzCB>4Nv<}uY)V3rWinXoh_BIv7NCg3M2oKelX4832PZ*DxpL@w_Q7@im&yVqMNXpAn{F*x{8ZOZv2Q|eE_@LJz4>|?%0SZZfM>iJfT%Tfw*Y~fSbGJl+Sz`-1$ogi=!zAX)XObdw?2X7Dzv~BmMu8x}4Oas~&NHuJv*&Tt2D?K%9RaJkz+Q3rSW|MMwPf^yC+&%OES896QA8FbZ*csNB>nb%?s6d$Weg^s^1^iS%?>_6pQsj!+4>lmvZI)q!WwZ<6Z=h~D~<(5wRADCPJiBppeiyG(NG"
    b"0~Z3P3FVcSK)seQ;PgKuQjV*gg9xn#Rth$UTjDNZ6%!`*lBi4=dCV5ijeJ;QKk&(-6-5U)V8h|$3oNVlXd))}N|*H_a;<!gra!lgazXZePQBd9yt?yl8>dz(-W+vMmBqR$gRMer=w87&!X>*YBr~L54O=#t_oODH;UV`TFd~_pEdryBd6kYmu4eo7kOsXX*FzAV10?Fje_Rm<=PQo<zAcqrD}mpa9dL3+I7+-8GWv*@cZs@c6WYTyCWH4l?>oNt;fSP)hO)e@3=zV)Fbp@udUhK;U;0Qi7{FQ^)L`WM8p2WqG9`N6MMnS7TwID%-H6mhYahls+7f%@bRrm+C-l1g8;@?fK0~{wyjv>rcA=#UCs*1Nf-}ueZ!Q-A(OXlVq2)gMbdAK{`SMR9x5#fpMAB_`q~v$QZH60i"
    b"uxvkq^()V4v6(ppmZS4b%CdwoBY{RU$y*T_vNXJwf_-8@OC4SATDElns&)13d{L?v(<rgi#1022&%r8;<U$dJ9oK>s7}Qv{q)(&J@i%Bk0bIXMb`k`&n-jbrJJFN8Z+yjLfvytZHB*AW$xRbUjuzEwLJOuB-CUNN@#CAcBx?{BB((233>a@>WfRR5(K2Hc34KLCLvM9_=Ao9q3Vz8MGr@Ttl#P1G($b+WyI1D=38+iA8k)s|%k@S<CTrfTQd+lNwbA!YnBW~f;tCaF8(P&VSLJ#BfHJogO>S34n^9|W<@&ge#y@jc(ff#3j75X92r;M#mpDQ=@^|RTI1zW$DZ4`xDy2E3_wsN1dH|3z1DFi>urlQVnIbd0BP2T@njv$PQ0iB)7E{}XJgVr5S=#M-Ln;z_SOd3K3#g*@"
    b"^@C+%UlGzX2O;<#kJk-z?wuKFJWhh<9<(h@45Ryw+TQI3l1lnwtiBGB*|z8YQ3oJ5e^<gl6j`TB!CBd=3+3CjWvIWEg#>c30KO+g=a$DTJezb`=^$ZeEtYSNw~(9Wr>JrM`Qz1!i@pb7I!@k7Ol)!%TN|f=;>O3*bH)W430=o?@T&VveR0%wS=Qkr$HiaJp*6Cknw5BhgZ~91h%t$hosv9*<DK_^dQYn^9gaowy97yTp#e&z*jeTxSVWpT3jE{+!agIS0@Qtkdh%=g*$v!wBr|!_<F|N-99^ViW;vyt+5Ze2ykDoik9FZs4(jK`Ws?0qS^?<ME4$V5@D7wJT#@nO3AsBN7|MGcO^R&mg+wm>gU=3C%H4xfTZl?U-e*el9&zc%8@nR5lIwq_9}enAYze6=u<9Lv&#>RZ"
    b"eQR3J{B+kZ*6zvDvhN4#c3=Bh-lck1I+n#qmPEtK)0_zlcstwJnVPD9oHkxK8M)l2oN(`FqO1B5=e%LR^kV{hk02zLz98iLwt8FC1N(=fDkn@BAJst>*?h~$gL|vrQ}r;&*k0l#HzA8l``1&0EU}Nvcab=vt(yLNb6@ZUFk9Lju#g=6^?aDqI6lhv{KFo&7LRf$8vk7v8XgZ(eah8!>7C?CPb&EV5<E@)zF}|WTBon{5kVYPQq&hpb-A=4bCFsE;$2uXCAKm*v7>i0*r$_mprzgmVv%A34mB5IYf{EcQ-{6Q<}Ug-T5-7{nbe7L0UIod<|UUJH4U0}r9bc6KpS;iRJ0aky$sc69j{7(DZt#P+dQ}^#aolXow;p>4WB*YS*tjJkyrRR^gr<97>K*#*T0l`L`_Nlyhpia"
    b"eql~p%%{wprjgQmgp<zakpak2j(&diaWxHzNYVlR3ur<eedjD~FYI|+1V{1@oxFxf@^HHP(6SVt$$(d~0&I+#RY_n9@A%O*Rhz-PVQ{EkFgQOyHWMdWuO0CY?<$D^V%TCwvoY{hc{%Ax#T;Zm_mPP_P(xV4i5M=jg6U!H0ut&Z2y<9{WxoiOM8*Jglh`x!Z4fePahL2er!LIwNJ+XmVCE@*7uaA4yBhlh6c&j335U9t4fAtzVy_Hp`HN()M%Y+KajEitv8Gc+zeyE}{UM86)BiHZqQrPc%UdP0f>L>>=A)%X$U{4$Wr3zOhEJTmw~z;}^Ry`ohxJdK1Y*!Hvbr@ML73WY&}yjF%nAw+*eAUg*eOup@l0bJ;Y<7GTH0zpC5yua>OOmo`B^h@y)!GT&E_*s7i<NOY1W!y"
    b"nhMF!LNG|ix=a4d7WZ1X@A`tBlXT6!WH)6{^8}N+6w)STgNP!VqmZ<_NTgXQAeSGKd;P#HNUrm{7kfj({1&LWjVB5~5k9K}m)hej%_%}aE*u=OBK>sayJc}<6ue<Mu!&jjF=aWY;C-XH)Y`#*$$4{3C3VZiU4P$m&|bfzaGcH6TD+7bD;(jQ;Z8(+NSvBH&zx*<R0A&H_CuJtJ)$z-{rX(se;!b^tUy&l++g^ufIjGen9L7!4l`1kosWDJqY@w;wOn=EIS9Cw_Aei3hUC#Mm9R;6^1VRvUXLXYFQ%7!^~~%zmG(=<AZ2Ft;AJwU$Cint6#Yw^ol@p?U$@bhkq${2V<J9moA>UMfD+MhIzxq9B*I&NI-h@U8mi0y2G^>kzXDu~tI*a#;m*Og`#!j@RJ><@cAq{zq(kvi"
    b"Sc*!cPupt8LRC;^@&B=2bd;$_El|TD|IQK34LbGKzU8&;*ca#>85m~Le^pT-4HP`LRSSFKjTfC!7K2Po24F6nt0c_|e71=e71i|CJ$Y#3P)s>cQbZg??1rU8&Yu{zD1^6Rusg~}v9LPeK3dP3>UBxs&EDy~TZ_7MYz~*N3G%%{1pRVMpZ``3OmRA9r9-|T-x%g=OC`wQFpzyHsS=rS+x;rqAK-*uAG@+X<UE@J)o_ZM!!;695C@J^d~4%Xv$mw<GWuz_K?lytH?VR3Or*0QJ6_9i;=VMXogAoW<qIO}{rQM1mUugV4Zy_A#BV;LzO{K+J-t?hWoUvNJH1BaFU%`Q(-aR;XXOpA{DagA;m5p3mBF4kAal-*uTFbSgRjzW%iD2fcun#OL)IaDO6>bwM}2oC4^aJmd!p#R"
    b"JPG!K3DW>ui?s^GBP0HQv~Ph`qg#5326jkQS7C|ZLW&2^Z|1M9Ql-N6I)vJw`OIx%r;0Z`C+vP^L$(Uo6>>0%8zrQ<;gs{D?7}%c{-$csZ^suhH{05&o-us1Sa6MxOka!VMIkkWpki`f71QNJ!26_2hsUPJyB(~m*;%ciBmWgg^$0?Tl4KSyt6Ck<!CQa8gn|9iOwbtNbOn`+bvO^+ev6a4K@F<E3*;of#5xA}+KBD1pesCo#0vrN{Zg442wBW9F9AmD{w&!C!s&R_JW+UOK14ERzQ~jDo|&BMZ`49so3?tbj9XI?ON4jmY0147At=S{@P#a2+uZ2^tB66Rv(XYxt5dlfy^vr4*)8*<*C4uUt&&7aamgEnGM;lQxITVg++k@1j}uOgOJ&#^=V@MoLV#B$_5xiiz1@>k"
    b"GFKz0^5Z1fgTW9nMvhBT4+J92ZKo6#S=}*G(8EysJzSJbFXS?eK?WC0S^d0N@>@%-E;_BDiom>t1wAIrhuTL7S<{H5O}Bm#Ap2g*7Cnbd(2lBeoOARREs$NCztFFiqpUjLI<4O{sNG@`0n@lP6|YpHr!4kTe{|BiIbMj_Y@>>+P!`NG0-WAV4dtz=(@m;NOMwat@WR?7@dA;;;g@!LFHPM7VreDSF58v%o|yx;EAHO5rIZ9{Ma}^(I2xlcr9f63|IDsM1J)d|l_A(Z-+088IxHo4kLUPuYQ#ZDQu@{sTH?P4E$xCX993&4E#k-<s5XFWT>wb=ko&xD{TkQOr@L^A-37Q9p%@A-=+^)(Dj2(t$u#@dys8Fx9(i>hjxJ+K#BCY>cYcn_T{U-H43TPN4k+(ES8t<M<b4jq"
    b"S65yT1?IuW{~h@_i&_-I0QwHqG=NZc@ROIcBbpl)T>rjlFkXmNTxX^uJ2tJNE%zhz&x`ZberbA=cv5pZR>6oP5B#F|)x?3#k}{8;*jM$0lI*LXL_X?h${^U)?*T5P9ww_dT<&0>jwyWxB{;`xT{1)$=}T7+0#;8v=K2-46PrjsWcQTqp3J-ePVFPXD8Z)vBhEWjGC?RjvbU4*#??=zEi?6d1Gn@obGl{RWz(Hr0`9Nx(8+B49lZDe{&M+~rr|(S-`F3WlS*>u{p5Ln`W3_2lw_vG$hoh6M~om#<uy-<P#1*BnW5+;idr}j{TiUR$Fc5EAUn=Ziu)UiFScvPo(RxwF6Y4yd)P270;5n2;f~2mNUh!Sw0ROr>Fxzv^c>8x(a)~Z@ME8)7)#NV?ChmJTv)aISpe$G<aG#c"
    b"!So;$8lUVhi;`d4zWL&@LdgnyEa4Q_;p#IjiE?_o))-+Iqg-IQAXE?OYkeJdLRlDXhp}PmiJ|gDRG-rd{O1mhmVgA2!C|YM{i204>=H|;L44tsEIUApM52An6k*Ns^a|Z|(dQ$(YRJA;V(UIqoKF8j=?_4a0|9LwOPgwP?*R<iGw|+gd|1Ij)w$K9J8?9QZ1h!Y&dh8YLG7Rb9nZ`w(&O?B{IITkNpr=fBQXe~G*=`(@5jdR>&5_$m8k9gpNEr&HkYpAaR4@c4`3B~b9~y{98YQL=XW5&!ZaT_gmstmw_JB(Ld)SM+2^vGB61wi-k-1j$_^;cWfnE?7qP(a-!o6F2xmdXmZw>S2xQSU7?Z=|4rf~|*g<@^k4BZ-`1Zw_Km0uhvX0xDo#;zP^~}{ANy-RzsbtF%*5WFB"
    b"h2u2R%jVt4I!5Q>orcQ3`=StZ-8x7Ex_xUCMUm}9nokHy=Pk2-hj8JW)??#%;)@+0->;Errx3w%?J0TTFVo==zxM}THN)`oH=h<Z*A{!Ut<N+cq1l0#mxJfgfC6_Q|EB1yJXgfwwPXTzI{3d!{?K(S+$XId2J1rwopl*eQB!0Swanc;DXf}Vbr5QYR%vJUKM*&Mu6v5IY^>ZF|2rx;Ba2h3xN8Hv?lK~^ADAr40H#(I(A?B9(e>CbYafBN84|CAj<Q@OYz#VW%b~9l2S+^-(;X)`Hqkj}>S+_f2B&AGc(}uZj>0j0ndV{;={f2Ob6DUDx#RJS+7h$am&R%(Ees_R)%nki=tL_NEm`{M(v)bu-UI8_6)(U&N8!t|`o*Y4p_E<hUV$cp^}6#C#po{)8`VZ}GCxnczmD)8"
    b"rz5ix7PotS)-H1Ry}V3Rd+y;;+EvPv(w@5oTLi6bJGxWl=Yx4)H6&e^sU17@goQ}vGc{_fsKjt+^`a^>X+brtW79+X039Sflgdc206&-lSG7cj3WVmDnMN~9=E+4ce);}QdBsOFrPlEaa|g-qx$u?~f-q>#y|xToPR%G3CTd!=BrR1F;1)7pY|LtGUA^)b&ew5#AAO_-AoMBqAi%M}2>0Twz$ye}IE<b?_>v2mj1Q9YsnGo*9JaU3u?9q}r?znCXm?5_=P`Z^6Vc<}jdE(YjCT8s5p~WDU@GsdxUpkv)PKpwjm&dSy*f%r-d*USv<9@coh*5m3Lc@m`E{lL_H#IGi?8>Ua}(~f|B@ySXq~ijIl$}GnB;Exn_yN~l53~sy+!lLr^F$wBoCbaoCFLWv}bxg8%~_uyx|ia"
    b"0J~V1V3Q;@7I*^$z|e5sN&$JV8X(|?e6dvjp^N&4%oEM11BP@fU!LRSndCd!a?&dCg+%>{r?qg&5_k7Vcv$_=bK6u`C~WctF5T9m>3wByk2jxkEsjr^XQRf@tl+*fPM6*=d^dP9haqr~5bdu-Xg+E+^o4k9<1Tj7(#J-G17E30<L@PPszKNx>&`lNCDq`03j;t56ZE0!<ajrMO}o@iu3_)5jp!6L8VzUaA~g3wUrAql-=;&|I}>-bcd_kSLikBV5@dpB7=IVUvbtftjiIiBHnRVATD?7lgMJa6b`MU~54)N~yvvHAad?8m->GEPUNccBnJJDUUvOl1!@hisvK3xKi#9JgffZ)%DRkiDtKakbkUxseGKk#nh0Y1si-0X=xG8DGgy2?ImmduQ;hu)Hocq=#$wwWF5CYM)"
    b"1=<yN(a(vv62OkSr5dKl(7cFNAokYBNVUgM#AemnVqcYvS)@RfqdU#b0)N;f^*Dpvwh^Uu>S~sTmUJjPjnA)zETk=y4OzjL-0-Y|*Ps~v5W#-H)dnon#4sw!m=^kgsl?{{SdPMN67rC3z&Efjd#x0a_be(yLCq+Fksak!g2gn0xKX}$lp(hA)k{5UTEiGJ15f{GXEUV#NTbN^GY(9TD2&lUwi0apR@e|?LJXhxy*<P!axR?agV1=I>36p}%R?OECb=2wKv-$SYw(?Rlc5*DBqqKf&kDrNj!a9~u1L*eT)a}vu;sx0T<FAMUGYt?WC`o94H8LylV?ElJ;JdUL!21GQgwb*n85Sayv%E=61v+U5_1<Rj1it{V*pPY(M)>QjRnyGx9Q{C<P_sf>(LF<3xpidK-IBRTxYFI"
    b"=7KA0xD^8*0E<JDaPX0;qr@}~=kE^7Kz327BnYzvNy3Si)0}JjXeXm)mup)?-E4pp#JI=Q-aJ#?!~B~bEjN_>Ove{PvQb0k0Hc@+xZT#_aEDtP%5n`cgmzjil_ng30D9Q_uyyVZe5l!|w*sz6_Au+v&L2B6|5Xpps;bFJXgR3R&m*3&ve6{M3KVz*O=RK_fGg+KuN_8=7^)>nfn%qw%c?_fJ?iRiYI#z^@D#;HV6ouil(INasp3xu99@;-XU%-w?W9>sI#3ceov<@q*G-optM5p%6lSUL`};vsD{Hq<06K8Es>nChAqf}Xm1Zo-ML^8x+wPpIvL-f(M;e7)Qjs$}S$A(6QZKr%Ej2bhp6g+#k?Vd(A+-p%yPdZu9&P!oyi(Tz+)Pbt_d3_?-}VO=(LCeqv3f+=s5F-l"
    b"x6QME8jid|iHd)mPPd_O?-atL;kDe`C^r5^UJwlxtme`@EIKy9OgV#&08klP70Y1c!Mxai;ko4;Xf;U%I}H-()MusDbZ~1upZJ$$&@K-PrMhKfO_SeD@eFfGBD0!khb&F%;zNg!XGISrebA6{*$NseqLm3~2sBxSyV(hHK(Zp9azIySBShs#hu7&Pxf<nx-Wj2eUT)`xw?AXG&SoF^L*qoWO>&c1C+9%tODJaYb3S^Bc!TjCtsY#2y=6#Q+SDZWUA!B0BdT2P?~}+9pGc;V(rPs2Mqqp@bY2D<y8`0?^df7nvs9f!E;Xd&OyGg07zD}Xr}{X9k{s~Ns%u;FNySfwR=_b^e}hpE`HAln17aJchiiS4cqj+Xsmp{4xp%cLI(&9avQ-Z0qv>J6uFlMIPtn=W*Db0pUE?Qg"
    b"UwtWw^A=qWwX)F~+?rxspz>3Eva;MHpVyrO;t5k2i8TcDzo=FV3H_sE;VU)>0qmsH6~Ex%S@LM%z8?8b17T{ydX_NHSkgt^vgYsDUv!}vR**FDrzwB>xgA)N{3=t69PcuuUmdl2pBr5zXaRS6<O-Jv>6&Vk7V>O0-qpcFQE?F&fpk;t6Wy|u8;|<FR07I;`!wZ>Cg-2D@qnyJbd;gDf<LyirY-N3Yja~6;%w=JXG4Q}R}o)hr=_2?=MUR+b4Ir~M9Fa{$^j_1IHXIGJn!sRH9P3J*gfqSH+x<|hcZ?OW4<Zj`woK2i<Yv399?ViiY=+YTX-&dec@U6^O00yC7a;ywtsO42v}l#ha0{q#P>HNT1)v1CLvRs%*{~Mj-vPs8F9NwtSLA~(Kotew)rivnG?B`rS}GmN2@ac"
    b"8&p?WfG5`!;|28=(GUfiv;&L7KeaaU3W`C--3w8~Q<xINR@3Xwa!#_)B%tsl7vYC6{px-EM7O1xM=EL{8bYP$T@pR$VNIWs3F89Dq=2qagnnt4HybaZB4AL#p{BqQoAXxKa-ny)OW%I-k|oe?>gFpQJqh3wjAElYx&l@W%2+A`N_6cWlELrPhOp{*9unb1aqrI!DO*kmQxD3lwIzN<a3hr*QOoED+-R-Rxe1{7OES8D*3c=r@)`@#ye%mnwGl@51)b`kkHmbL?*M;J^;@%fHO$d&u?_Jkz4JLnfT9m?8xS#{$HM$7Eqv@A)-$V0iO)%+7|-uwjnq6?JdLK}Z{Qzq|HO@&0$J}ZYS4c04xFF?zPS(dSdU}+fVLGrKMyBHVYj9;9#4awgPfqsUW84dd0=$A_bg^vnOX1M"
    b")PV!D4W;EAk!+M5X5-rWe}Gj}SCV|#+$WfJie_iocLjiq^LYHw=Fot@Kq+k!-G#c=+aMwwM-Q_r2cB70)2CU~ZmzmyvALat1Es}}#gTgsE7p~La|-{{RKQXOQ=m@D7KL6A^k$OcE3r%`%M<p6f}#*`;-{LfO+02Idbth&7wDHjtA4AQfE=xgFrrQ3)Fv)fvDhvGE42)-VEocW>(SR!KAZ`s1h1@VO;>j@?3HC6cD|y&ro2Y;XUltoGGU$x(bm-RiZ|7!$S$5N`H<G7Ifo@03>pTdQ-r~j#07zl1%vUE=~vkPeU+E?Nf_Ro0Bd}{p$tZm8-0hr7GM1nK_eQ%glVw#;zRDAEsPk2{Ci`l0j#wG&0=iV?BWbq#k$Ptx;bJQXU_&?=TNN_$;nXF{Mf%Ec7=Ru83!V^p$3C5"
    b"z1Sp4AJ5R*AD?(AOXDeLFQ!ggd<}O-c+y!E;yFk3R!g*{9POK)$oc`B0z<VPC;?{zABY+4JrJ&NHE%-y;PAJl+43eK!r8?So4jVH^VU}_{unOB^d89D6RIX<lmm!*0L2PEM9U?lp%9-|2pD`gSm?iyjF>gSCsh>ZvUBrbnYcgrVE#xd&;2q-Pu8%gFF?lZIrr<I#x6Ll#GrK%*L<ZD3CRD1{MB#h*?L_;yh*zEAM#T#Trc1Ti666Kf;8FM?|8oCCKsv#ov>re*rs2rGAAoE>!UNF*Lfu?{(@IFAV1I+<5!g4xa~K2C!=%cqEP#at4WL(1w3=HrA=EPik%GjnM^MTs+c&E9uL`hh!3Op7XE#PG)LbOLM0xzr<RFzL9Th2RB_%R&jR3m$6=ldz9wVIE=NS)eTVA@w3U~+"
    b"3{6+(O<=H!Jshxbb##2Y{a~EWQAe&tc>`#G<cct9<S@No)F<&v3;S%`{6v7u9gsvixHXyQld1Vosun9Y_isA}4D*;Ys|a3GDr~nsdO{xFRJEPt5R2xh5Gd&dU}ty7<kmHR!-<`c0a{+q18vmfvUF_@2(s0;GmJ;)gUgSS5(e^E2*CtjgF@nX_bA##^GYV&%!>&iqL3HHwfL?wurkSueGZ^Ydw;XrN(Ze++e$~I8w~?~0tdsaQ4AY?&SN#SS+G!EA%zbsKE-O^6J6kr1|Ga>A#UJaF_+BEstLUEN@BM+A6B(51~z9TN-M9SD=<e;#|~kF3KG_ysncNS_;#ZuZAw7;TI%P+J+y*f$GmzA4N4bX#|F-qC+D&5)jx0P%PoAS>DQzxct4mdBt+}@j?sn+mE{^IOwW(EKj(&a"
    b"7$mjJ$D1^rR3uwa9bj89%scU+*y~+ot`R<f%ry`?p$6@y7(nnn-dzNgl4!*{WQk@-T@ubmcr-3e_DFolNDKl|#(EH-#2#jFbpwv3fV5j5+k2-zsNm*2=U@~yY6Mvlp#o4hHHr_nqk6QxdmlOy0yRiNhw>Pk38*SH_jW?6%i7_YUzX=tb(Nf8MXqkHNFKC57kA=ck`v;+j785Jpmn9iYvx>C30d4Zr!Cz25yHH?YPIskbbYU+O}mM(ELduEwk`FEj=4bzJDH@pvKT;EjV0|NXxtYhgHgM$dVH~qj^2b%plZ-VAFfG&?iC_*K76%<cjHK0N#wenlDv5t@^~YkT)>*=Fvt7ixLZURfv#m~6Bt%>vYhkLg38HVqji4$pSC2-EWxG6bA>VjnX7a%Ml%C@*~KuwHz-Y>p8Z#y"
    b"+A#<8aP=r1_4`e7en8?GE=BO;IrZ;Cf%`L7%gaYw<KD4*UFRmiVZX=PPmFa+XV@h3$m2W||IudlP>2~R-*nH|1sR65#=c2>Q*0=n6iigB?+iH?dx%#j7DA~EPU<Pqsaf_rLqxTyy2~Q300_Ob4Z@LJ>eBTMxVLI9Ig3E}r9XQ{Be9CBM9b)M2S|3Sc^t~hgT8DiI3N7I3%GtB7zf3@s>6NVZRpm}`X6h`xFjdZ=j_R{pWTE~#Wr}w6A?G6;U0AyMS-7_Dom6XE^VG3C46)fov~P!<l3=nz8SJJE<pK*I9b-4>Sez$y^Klv*{~QeuBQ8*7&O_Jw)st_nhp4hXZ#<(gd(_|YadRuQ@WCKVd7Xy9{h#}Efse^hEHjX6FC>(?Qy6by3=$`n@HuMQYaJxy^KHlqvH2R9@OhJ"
    b"BnELa-Qa0L$hp)JlZg1Pj5Dze*(S*0f=j4|2(B7>wGO226i57ezXPC`3Krq}Nmdl=eH_NIn<=iSGP|sTrdg`fPka72eQ<*2bRq$uzdn9i2$+@c#eo<J^arQ&2CfvrAlfpm@ZpA-=}*;RmEQjXybAK1)#$_n4#4GeEk17%Kri;eAhf8QmJybrm@1f~g$E(K<iG{36V+(0ln4;&m|RX?S}lW6=OIb7KeYgKoyR6opIuk@Y~0B-WT@UZ+NjNmVSCG=w4|wPx+34^XLWTLd>*iQu49E`@=pSUNXY1AXK28B=y?~tEDb3K4x+PW@W$-bXG;&UEUe6G5=Yq15vr>Tt}HgmzmiJl@8J^2@O7*UriDAjBh_{H(Ehe7Zg8cE`^^FtlJBWF64n$E&&{gc&c15%&eU;LuTr68rF8iF"
    b"VV0z@g0C{(MRD{pbl`~&;tTw2Mof*O{Vs<6f4qeoMVU=w*o8uXk5snh*a|glIx@Cwa6}<w+r;QJEA+ZlHFB#lO^+?AEoMk|>m!8-gIkFgF87A4vJM52Sh;C?!1rdcyjF1%$OSK^|GAe@EcG$16}52E#o_6cAq6yezTXHbS;^R6Aco>=DKnT^=FjeB{J(fnKrh(UQ!ZG!#o;NOipwu}q^XIAFTsk*{{VjaOV83>)0YLmPt@Kwwg-1IxNd)V5lh{X<~5rmPb2jB?Vg0JUN_%Emg2m#{mrF`Y|k8X3OQ1ZvOJ~ulqHwJU!-Xd*|Ej9WlD4_CxhrgfYRnxJEJ^JFuz0J{S#V)9K)o9{T(${v43>(_X^_v3L!R5-Igh`DIk%9Z?aIo(n(2Fl9aA`5&4nj6!U;kawhuXsc?C="
    b"Yt<K`$%}QAkd&JgyK7GTB1tXmDJ@@2yd?W?%c4GQ+2hVAXl-9VGVz)fFNjN?Let(UWsQTm@rx+cx!m~zCJTmJkcC9lh(k8Rza}s)9C(W$P2zBP^?<>+oZ+uo9G5#zu}(^Jf!&O}S(!ES%Tn)J081m_@HgXq2>y7o9L<0I2`E)|cG-T0z*7j3nk$>&cr^at+fS)+j)_NRE53}t#FpiBd}^O)p9@q#HiGd6=mrey^ib+rrymiU&BUrPSf#l!4}$PQQQKR9zZMNCYf8iu!sP;5=-UW^Ge=)_r-#OItBygcH}p|QyoYe5I)M#uxguIRUUgK#S`v8Pj+fN*;oBm~iI%9g*Qo+05S;gQ`YveeH*y5y0yAk#E`zp(_L3ps*RZHu9WNM?S)p)2wnn&QllgKj!KjTplWT=Vf?$Ho"
    b"Zq<r8bSqR2;KkM52O(Y&+O!k-S+9zB@4)aRI#GEJHrbNSDa^?W@d+_y&v2X6TOaa#zU4EWWVdBfP6_v5twAHpC3b<Ulb1oK)>*h+F32XClgO>dHnL@|cmh_th=o|kb!bUl-|sUI0z-W11~D&6@L_q~O)gO;oUI_H9hUY-aHrQ1{{P5%({4EDv%c~x67CFn{HwFv0lgzeSK1H6q@soBbl<R|ar?pinnpHYV%#bHUf4+$CWZev;BSg1thMfj+DnbJT2FM(le{r~L|;}wLA_~rl0#TG&m2yq{6jI2e7U0HPl#Eiv66mOq;(NkmKWgoH{vjEcqA6$c}cl8fX7tx>@Wj``|^Y~%j*m2#aO!QUFr)_SU0ySwV%U%C}P>k{ajtpX+Ys_e=2ns5E!-Z?Usv}$W+h0>^K27@jVr9"
    b"n+HHxlmMcyB6ek?FPlZprs9*)?=zJEMrI{oQ$=A>U9a~K<x|`8<@!n)dl@5q=@0a9#fX9I1R`+g$6I}2K>#m9P=L?Y9=ymHNu?N&N^3;&U!l;D{Fwb3(pNxeJN^5@V+T~)O3OXPY_ApK2#tvHN=Nr)3m^wc1qxi~+D+f1KbmX$u$x}*E>w*K6iVnu%Ggz1fNxK2`F~H-zYi;Vj@1+>udgD`>5(<h7}-7pAR$o37LZXv0DTJpwdLxNg!bFAD$O3yGG~=nA5B4C-uY_m8Q7~%s*Xl0-D*Op`e^QfaP$iFM_;(4<k;Ax*k8BTWt1jmiFtU<38_AlIuZ)&3!%6*lNoGQwGLsMI{C(WVgg!?>X?hHtKo*E7gIVNTM7b?QGK)9@cojJn~|}Aqnrd(wSnEOPsRIUaHyk-;+5xv"
    b"dJ4O8_^9&I%kB&0tbC^$C8(z2V%xim+<b7neb_z+k3#3gGY>z<UKxe)@Zz3j-D}9RqIyEqj57p3*3_0-egu>6Hp`W+7};}+5Y$Mr2Bn%g^~h{Sad|rI7!&g?#8_C*x!21$y|}wkSzbz94m1Fh{13c!Z-VVpjfD_o4=1g45)}{yD@iT;3Si}AM%#or9%~_<JK?1`*gB-|^EuAuTWK<q0V;V;%^NCY{&S7+P;G^=Wkvpx#xuFPhtyD=^(OJ_*urZ*2|Mxebdbth6!+*9=?~f~pivB*suqc}kUBc3t`_>|)X~A7mEC*!XjD*1Z}8Ia)bbJK>1tHkAXBOTPJ{7rk?ZJilw0Y7b8-4DtP8gpNivua0CSUa&MhAVdKt@^%Kkz<!CW|$y-;#wI@pqGe@s%}z_MqUngk&!O+Q@V"
    b"C&5q^h<kcO6S4Er>9C;9VQQ#YH+#zLvh3bQ**i11V5k^{tp4=ckQ{at*u=1~={-*@*lfqHEfjvag%a;863V{BUeH8m`t`c3Tbz=C>`X)jZtbLUL8$wGB>nYJXf}g(H)Y|w6{8g<AlCUeFV}}A3)vLAbOlLuWwNmz=Sz{O*aE>D9hDNt<F4S8C-nbNMT%C(7w#)Kzm<%o9Kun>@EfS8N(07$n@Z(ziXpHXfIYrYhodfIKg5<_n(lkcl9qVG8vRC4dGM=GvPZLQk9gWa9aDIJD`KpmxMgMxTe44XfT9qYn?U#|>YP-oEG`b|$?RGeSbOOBaFE(WJj0^vuP)mUgl+7zMeHd>sNswuzD;WpCcyYeN5;qS4?(9W9=FVpiQNVmcLqB1$*Lj<*Q&|~1Vc>R>TQ5BK9>~_Jin86"
    b"8PR?2xX0wG-7&PF*i!Hut1GTMoI5z$M};eMbzIT4F7<%gaY$}^ITw?T*d6Kp>xbKzpSgfeuM**=3F{bzW<~SjDI4kVEbYW1F(PUqDIMAx5y`y?F75=MkQ-AroYen%d<OSm1F@z{kQb5aP2rmEU7ILwBETVpOMdTAFn@-bU{-H50;9S`t%uTjnlM{Ap3++|f4kS0_2faH<9V4^==36phhW_PfO^a0PLz@fHj5`8olDOdouxN3I)k<SCqS@7@6xNp|GE}3{Ki_RV`X7T;XN)^)lc)B-CndOzot04cIJKAes~^^;8$q_%%s4itUqBvZ+lN$J#(U-muZe-D%6J}=I+qB{uJHku!Mt6(PtJo;QLFVws$gB08^4OY&BnM)T#JaLn+u_ypVu-L>O3^oj>5g-3l~6d=;Y#{bUkq"
    b"6tOfl?tcz_n8wX#Nj6H=Xb${0LC1(ELj3E5aN$1lLXcDXm~Q=g?kp+w75=0-arPkqPx0&klc-lK!%~%F0Hg9wchQ_A6sBn9LJ_vF8zCH;i*9_*h9hP0>m5TqPs$F55W)Jpn4dz3TzRNwTpkcCF6aalEN{lR<vb#=_;O`v7%)#=*kM4XmBf=WzwK&Cvm(HW3=4z2S5cFpR~NJz%!Nnge{K7mF;)C?4PMEGD~P9d5;121cRm`6HXGd2q%fRHMU?Bjc2Cr)vC6&Xh=AR=9Fq<V^59&xA00#$Gug1;SeLF-h(bEOr3?T43?9MKY3tVrM2pY*PdY{emxF5YMJ1Bt*@OjS87~l&MhwC?+l1Kh+Jsh!{_dY(5f^|+6`rzmz|uQB-JzK~ZKWP{tJ8?~WqOrgVA-2O_}hk2$a`F="
    b"NMXndNMT;J16ZTb<W$4RXU*IclQ{kR6aSAK%!2Ue;i)TdxbTjbdV$T3Schxq@Ua`%PyMJ*Z222Xv)?YH?zZV<rUW<v%!9^lsV|0;GH*w=LZwEjdUP;t7zrBiSLY1oJy88*nNc_0uanJHh_(D&eohzf5t6{x)!82<lzsHZR-O=rM*=W8Ew8)VAyYexm4We4%O)kiPf;S@^0chU<ATTJ;sf_BA$#FG60XQ;Ib;j_0XF7t#2PAkDk@AcuEC@GTKuq)mxIGEVKnA?TsChs)Jk-bOFP{O%#$Q%GrH+}w0WNMk(ZDXwhZhjK4l3K;uJF6ez-YTNh(nFoj##B005EQ^ZZVg6=4vS(6kn8ZlYzX@NhYYzQi+CnmTvjjK#68;ov{e<#su?M#JW-mHWwJN;PoWR86WI${9xIiPcSL"
    b"8}&6ifL!K&T3HCeyG*Kgh8r^LuQ>5ULL)LR4P9%17>3?7VI2x>IMeGjeWUSi%Qhfi!N2dBnxPC|kUZDbqmJ!Fx1@LLJP2`!5_2w^ugBSxIvxrq$GvG&hlAomI9)Q-m@a|sl)eF9;2&-QxdecwP4tgf)?{RmTe;p>VA050=pRK0qs(J{y7bl&9Wh^A%EwBK<tqEfBk%^|hepRxZ#Y>S1TtPu`z^7cOnFAhnW^6@QcY>nD%#obRs~FUyk$22NP5=*+>kOye3fl}mte8@k@1vzT8(1%Bj|2=fs>*!vN+%R)uu1ft6YY(Bi9Kp=#cw?2n|2;H<_(nM?aV$^EIk5df><lPN);}s_#7nM?;G4vPXbWmLj4)<QtA}nKpACwo#3!9k==P$4vT7D0<Lgv<F8_IN4Fycp3<c^n5g4"
    b")=oVtW*gUEwwQx>R=sPf=%N<HQRms*)&m&N96aKWI?G__k&SUlpd-?V%Y-+SJI3>j+}Q%qsXjkd^5Hq!q<R04r-ASvCw=@3os12Ni*AX=58Vk-5yBWT+oV!Y-%deCrB8LXDjY6#6M;C{|4(qZ8ye17`^%fNh+zrsRWHK?ujPb~Cro(yriG-P5|||!7cU}22BLwVR{CvO(ba!sl6vBf#j9*BpRFSXX|{j6Ac&GB-CIQ{iO%-UczCMar1dgiXzSJyBS~t7gFT6w)q4&*sAYzZ)EPgVnGl;DqXq0sZFS}xK_c(0KX(5eGxd-CJy1gAge-z|7mb+rTPDdYigByVC+z%e4kap*V-P?hSgfZ@t+5}wvVd1lge4y;ugn+Bi7iCUdM@(BJRpi9$Uc>StErg1?i5a@Q3wOd@hQZt"
    b"OZFkdCHD3<U4@pTNAv<Q_O89yc;HAa7SVRDTJR&k8%0~KCVJ0E!+KHAX-c^t`^i&I;d3)*LPKiq8!e`rE^<cHob5Jdib=>!Uba|i#6HuY0ppgMQ+O$TsEceLEqS7v5>W<0_{a7hA<aC?_O=26f-6%J#+Al^;1PnkKF7P_u8sm93i3E~oz+X_z8${8ztvFK;sW!#-VKS;R>LwD?9vijyp2Ovy9{#P+7CP5A6;-D-JtDY31+7!!0%og!J+NRI+DHYpw+Wga)dbxMGwr8x72&cG*(GWRD;{+0*aIyPmI2D&*06s*8hh^tK~UJ0F-k0Ri5qMgFvjp%V6{(012QRnBr$nYeK2fBN%2^42FDL6##oUB$04GBjp?h{qM&=3S8+RJ>frTDwhAss@XYYXKo`^G-bgZ30?%D4TvU("
    b"Xu#m6;z}TIq}6_9JI<v%?Zt2u6y|%6H(igk+^6t*kBjBBJ^SAVtp!9L)t|6?D<gWM$)Y769ohJn_KQ1Wnx$$-wfq+Vv6cd)tih$)yR#zhAlGyz;(RPy80|(W-At|&G0>|14Qn~vt?slL6kamA17SXD8ea7}m)v4WK5;-Mv*=b85b_P&hQFhnRw^r3W9FFNR?dOE>5rwL{|EF6Nh4@#wAgr$wl+*&#^>(~OK;SYc|$Bah*J=RVF6RY&N|Zw9hl*KV=)p8DMcx@7{X%1a$)^dg5cO3OBH3bOu)Qm&%7N!L>;rmz7DLf402S1=6+R9D<f_SLNW0XzJHB$k+VPW;d?;-qMHLE=P@%0ssdxx$+5d1s<J*yj{=;<&t&EJZuPu?&&&f7CQ_Q!OlUh(5A)r{2#i0Qo}mu{<}jw="
    b"@qc>T?0E_t#lH18FJrF=bu|!-pQmB%yLB3gCg6gLX-jP<X+RByB>)`Qt~5@XhDfn1zY_Y)0;$Z#Z)B$k0psr{ym1|7vR>y#$9T~(&`Ooi1)6<W0*{T<1|X5->qESM<qDM-2fdUHiU8&M2?o|QnmJRCjbM5oGc-K@c76Ufm^Xwa?^&Rd+a6UjD71MT0<Fi3^yrqtc(7vC>e8;WhCq2Kl{K%cd_ZnCN&08GL2aD~LhS7S+Bc*jwK~9R;QaGn6Oc;dThavtLrVhXG9uzHV;f6GafZ@8QkcN3#ba*;57SM4npc4oPyMCg@ae0!mY((Dz=s#=*l_?dD6nHXmOUt5=|X8MUx|-5$KEf+>sSN!Pm}m_soq3ST2Gay^6lGyFM8G@c?edQs*z~^+|7ik<lHe!qYAo6%kD^dPBj$z"
    b"?5Wa*o5jDCZ#m0;>NT>k*Viz+%&C2fjG*$Ecn6E=ed!&xlICvtjQrhn84f?8lYO-$Y_fl@(r55CaI06?S@=r%92YHWP}9u?)N#-;+a<Cn4~w)R=YEqa#3?`88D`r!ngh7=!NVR-n~1d?{$A4aasl3RGLBC>!*fl!1>IP)ZG#T_<+rgB>vQ{|1TN<(t3qG?5?f4GN;Zj9Tc{yC%-QU$3_O!M*$SB9on(xLi4=pEgF$~N^Z+0KIh95}7_>DsM9cI6$JMx?Em<6woKg~XcasEbqb8v8=;U1aQE5w5a{htKrQTU8cCXcPGd-v=by>W3(WW`LJ%9+(l6+Zb-#&jQ!e2hh6Hsw8S~b8YgDM!`K)F?P1I-@$2-dCd&BMeg5DJJ2wQT5v)!P7I1@+cI8KWo3z#iQ&Ve%a+3c}G|"
    b"bpUmZLwtT8M`=A7%MC|j>M&tWcqpJGbG_IX0rj9iBQb*CxY%d@BKHTf;HbXJp@NHIc(mAaH7WvX>4x3~J!-~uu3&=Cfw0J^9R<32n(r`zSN&ujaD&55eUwUBVH6c{0Kr!cEJshyP5b37;5RDwYkCkM9yIvD+zdRGU;=kPEkU#sVlh7A39gGDG6<vD4y1Z6;e1T^4jW9RVnDJ-WbVfsx$^%(+H{j07s3vamDGU<h$qpK6y2cWFI7kYGZb{ZuMd3$yEUW=H^98}WcMv7`X4QrV!yPhEn42-uoqQ^Y$COmfS$|2@|$`(jOflI@Xf~5LbyRRvWob9-OKsDu%VBzD`NO#TV;n;O10=kI4vgFrwz1j6z?t%&HEWVJ`+fjZcA3`Kp_O6i<9hLm5BSfL2l7E`qjn_Dy&6UX5HrT"
    b";?ogyr0ci5B|#}KNOdIrb9}{@33gSb`~&0edNMpHdEz{xvi>PHD^ajhTFe8v3vg6eic`T;G5>OT`aDZuvs;{V?G4wq&--yMP4<RFaxu}iqWDi{PNH}7m%y8lf`{*v7Ta;^s6^Hb7siUfhR=*4GTny}WhLgDbl-_Ye#mF?c94DGA6-uHEiPX8VO}FA{3~f$6RN2Y58-r0JC`q|u*}H;V7zQfIfDv`I>=iK`m}eAmBRS#y^lrS9HPM&b-Jeb9ish*2v|GVVMVj~EJAFL-7oYUrR-Zd@^?;!w4%RA6+Cq_U<<g1rYc>tLLLCdVfY<A-0icpj2au<;Gy>g+c#qk2R^WQbM&oG*pWwh%v25!S*--E=rG9TcmYq$Voz>NZb7WoPBwbQ9-16)a>h25JTyB7j72F8XzOe50`zMj"
    b"_i?S@{`ch_sRIVY&6{f?VcUUAu2xcEZvGff6`s6u2+_Bs1JCkea@Z^uMWU`5SMgmtSNknFm`54<85U426rW7Q?9{$zUtN;#9G^HZ$487(k?hfU%0vud?@hkW8R?E3yj8uAd}cI_L}<5lyxz~!moqdJ!K?tp|Is_hc83%$X=E)sch>4#<Z3L%p9tArL}=EOLBcVV=-ss8|FL2_*P%PJDU~U`mcn5G%Q_tas!Cg=gdHd$=p#Syw_VrLba&RDEyJM3y*5!POYJvlRr|2wJ$GR9T&;YjtkYhI0joM0VR-RD)32|*7_tMIW4f__Ux7BGsj)*OqBG5|+W{MT91G7^8A)r`k8)|^^mDtLYNA2%d9|g9MH^ZFNN)+1GjF8wno_t?XNgIXN2Zu@aU3J?olBQ&zp<AKO|eGwnFy%W"
    b"^KL^3jDP+ER@}tUo{BYJcjg%Ia)^fl7A=SWJB!7r*hjpndM0_#=dR;f&%QXUP`%m0Hz@BiRdUvul>@;V#sX5|9Gw(svuW7`DJyWZt%6DUvm1VTQYX~-fE{LBu6JK$571}VRJFb0GqfZsO|I4zT{25EW2-5ra>(E$1fS6$PKkkrdyd=eG4YG{<)W#Mmh3r{Ih&flobPop=7dw4xS{|K@5_#z1lN^rB)Hwl_Ci4z<jApNS~-y|rvw#!B?>cMj*FM-VA&J$&O>4P9ibC`yDyx|S((&X9&MX8o987i^sR^1cSzlG)HPF~+zjEIad5r(W~^hlJ6V#n0_J&ERy-r{*CWA95|tEuFLZKQFOsoTbm4`1>%Q6*Z$`mpp--ZIdP&_iRjRxG_5oEDt;^WAc6u1G(udUt)D;~XiN^qF"
    b"S3M2x*^?c(?8@MBxwYYXx<_;kstc`#t$@VyslRZX76l-MQOOmKLb0<ED-o;r&=lcCAp*aJQwa8}0qPAYG-g3?EBaVP@3L@-u7DCKP*^N)To2{a8%-=e7%2_G5IGtT+&{3rA+ndqya`-qlql2k{{o?9-CeUio-8bdTA|jwT&Fh#C365li6RV!el-wG@&-i7vls%`=vJ0$8vvUDy*)fh*sWBkn=BA!M>4wP!?9g&Cg+4wVq?#Y*wIC^)#8t_%h+lsmd0m50yvi!#w3!QB-wig-rakCO{cAfXsm5mHN1F;j)kj1@0>?9IyCO2HFyw{6(d$M3fc*fF#!~g^;8L4XPP8Pwmv|5&QnfRs1KTDbY9c#iSCRfFoO=*?ov(^mjmZea>xZd)JDENv5xXK7?KEvnR)KgM%jA&L{fz;"
    b"_NNw>vSHC78&vox$~g3W?ue|sA9&_ak)a5+45crSmZc<$CeX3@El-Ed0YOOeYHYgrVt{?o?%uR<My{z0M@%7)>KG*k%zjt%abwUWB`kwiMqk&2b$|%mTJuh6LnX}Fs#6S6YnG2&BL|ia94i`eY9_BqG4YaAj-3ML40^?barHq;Z>zv~8@_9yivCh^Mil~dDE&f|_~SD`cmpIX8w6!blCR&OfV55MI9w3*(`=BaVV@P!FoJ9DK28BB@7r~1R(WsWynm`xIUmNIU8<7JrX^W&7ThPnibX5y@C%VZh`Iv*<d3}Y!G}+z*0-t+=J0KTU;%_Q7<W10dn~f3qGcI02odYA*V-_NW<J|CKY<mxZ5%dhx))oBXp*$ba1fxwO=I~#tz$Ry<9mq_L8mV*o=pVTmS_X5Wh91yOw&w9"
    b">77%>hY%!e^Ab2a*8IXK7W^Z8eHppWA=#?fhlW%me(^9NX@Bknv-6J)3eN8Q3dihYgxYxdF3Vkl=mU&?ha4MP=hU;f+pdr@Tgf`+kp0>(D{X>V85~tSptV8dWh{#93NhfJmyFZw*+dTMUXrQ*g(y~H1Wp}2LgoyY<IDi`KvBq{TH>tTAW<v_=sr1xhH3WZIf5{*-?_0sXnKk*Rx)9u6<kzuTktNoM4I`?PDn1dMG#k?lz`NqCUk(=o{_-=ri4mjP-|H~5oeudDR8@?S@-@88)&it!H8uI?LQ78ixhJt{{|<6%dVKnDN1G*aJO`VTOms_C;^F4Cm8ZRpErbE1;q7smZMjp1X_ElML)ZdRjKiX+Pu=-*tj`VHxfcL_v%0C$@Xb32X|W2vQ}nIFb_2UZ(cdkAUXPM!`2JY"
    b"VYSTrVP$#N`pjp|qK_UtU#L+p!&kLeR4d0dWz91V$n#fQx33_7=@`)YVz@LFQGhsm)S~OGo9sqI1Vltw-BVjY%<bku;}=6-<H?#5N`(1OvZ+Tyc0EytQ)XDn6p|Vwx(>IXuK-OE$Ef*k0%ey*2i}c6m-l)Nn1{Z`A?XQHKE4%XLCY5lv6hNgVs<sPT%*KsU5r3W>ARy={5Y{tSR^47=-p<vZbfC}M?wR!l3TJWGmipS>mq~`43}rL_w7@rk@*MsgU%ab?2=RujWch4%Uw|!;(Vg{=%CNB5%uM-Zv3<+x65vyKwgKX@8Be-OCzE9G)%A)-BPIh-hxcVu~C(oqn#<7i8<A8IE8*9TL`>hlK31aWp)et#l86IvGPeyl}ACy3qUivPGdzl-mS8TJ|@tf_VO3K-{Z7f?TT7C"
    b"L4d|7&uXm!0O_D5yYwolcbQhY6O~};yB@tU{&fmZ!icoYoF>oGYmxJ>Js?<z4@(7uy3DJ5DD(x=RM%eqqU{)z#Cn*(Ml)aTHnhoP>my_#$l${Uos5~60k52grgUN@ApsBhx3kQ(Al!3s9?nc?EY5>RIDB(U+B1Rzd1TYmqO_2}h5IjB4pv4!b)P&qEeD9vAb~nzC(7+hk;-~<1UBCzdw6A``&=rR2<0sII{)2s$SRk#hdMg2%i(@c%JQjbeZ=C7U@HRtZ<^a-b&KIE=o?6ETiCDEymEhu!9Gt-ZC@ML(_XHb!TFkdhCmpc-malA%F{MqMGE2aUbNo&bS9b+JF3J~U#WDdi#6P-Z#~iG@<6p5M8EzVM>WnW(gG!0N;qt`oWtEe<v@V{(S37}q}N-_fz?DqE?U6&<OHP%"
    b"Vfz55;XY%ukrEgQEko`Ao{Ov)3{%QSDlte=olr?kDPn-cgb2*AUDZ+r(*d)nL3cAWfczKzRI|+l^3i53zryYe1BJ@qXPp)#H0ii?Pm`{If){?sW%8THcGNjIq1y!bU-BtUznZpW^rOuu0><x~>PBM==v);X)AtqS4@x!8LtiitZSM1-ZzT=>N{F59tg7;}Yq6Liu)<n{o7=c9{j(V1za+Wkwf{-l;xh+v+Ik)gPCJtk!GkU|o5h+qRaQ})H^cadymBs3k$LQpM`Kf`=;`FHMceu-q;*f4W-$y;Gbfzl+4f9u<FaehMI_el=r}o%;)%fib;qb&A`E_ixD%Anm8ez2YSo;_oiPMaNDqDUs3*)3Yx>pLBuqzzqB=pQ<S|^)|1V_Ux6pl0bDlbZ1=5%X_9KFhPNLZIA9w_7"
    b"Gs_MKvfdPGF~D(RvEi+D)uo<z+heyn%&nMz3}>o(6(`?_8);GH@-{;~S8}qdDnR%$FXm|}=3^)3Wx}x*ju?QIR>Pm~u@FGTWx&^`*WzS|13`O`L{B+*x2~I~iOF}7^Cr=QD;GuS4;$4K-_X`#3Ty0p`O|sRuvJ$f5n<MDB9p}^D%3t4CNW@1vy0*J`+m2$O0cu;kkbrKE&(qIQdrCTsY6Q1Us{zKen04c-7sF6^{;J|4$)c9g(=h~AYam*pxd>0ZVi5(Ex-pJig5^t^uN|+;j}5bO)z!&Yu+<p$a7Ec3}QpR0$;#k`(1DI)o&HYZ}e?L#Epy93LM(9?{aiEe=tKU>!QFSFC4p^^#Cj^)dpLt5z(pBCl9cqVC(R#3Yn$8y#61tiNI}|1MW9{O{i44i)UhPyoOJQ1!_;<"
    b"x1iN;K_GioU1Yio?~$&&Xc1qR!L<n?Yc_f{IL0e+#Q82i`IU&rkA9Jrv#AiyJ|1Zq<D$KOh;PJ6&zZjt1z{j=;Mbr6=T}Ts<^VpN$i3p>&C7VxvdpHdU*|;DbvqDxQGaWRuP<2Mgk!_B+X4v^H&|jmL!+XfFI;moIK73tj0I%O^#S{Yo=>wq%KCWp7G>`z4y=kD&~9KE{)qOFxD?9M)g8O;^sJ}R(8M2nvrv_`7IP`BKx}`n6i~x;(6(_*M5$?^Eo{wwF}T)S;KIu8x(8k!I+k3Bld!QN^Y^m}a!nv1qfG2MmZ4GZE+P5t3;-%5b6EmpT5KvZLG^Ri0@`+)=CmT!kn*oeV#b3KzIqqpr-WH(>8$8;kti(lQ0)(5K$2=x0xKkTC8;%#e-8hS-6du!B7pHT3snmtSWcgI"
    b";v-PRPl8=Lm@G_hi*nHVKcy9a6kELGr1|<QcvHt|B<5#Qt>)5tcy2dUI0eddyT+2SP)nS0{neFI)i-O51^)J4s7TrJ9_AZ$POU4e7mklyNv0mqG{KffS=Rg1Zzd!dYd${OpIi-9KGtN_>9Gx)ZGeEM7IZRy=fa&U(HP%G7TpRpApWwB!MfmKiB<pn2KY%2MOS)@d<Gz_Ti=O>EPf+?a=7d)bL2CHz|+!hHEIixL9ddJgbEp<LMs%}<|Jx)7}R?<{eimXdp@bfpIu{nPb#4*w@hLl_DN;-;A$b~fM^Fcr2q*k#*hsl1`-dETh@gl0Ch}XcCfl%Xzg5&KqqgicNM*1O8UgnFIc!XtYrO951y4v>-k;h1+NaM=`M(WAL~~kw0%W&SI>@-`R*D2AM|FEz#M4J5z~LEr6hc^"
    b">*A-ocfLctU}!q6YRv{4wjj;tPoxbC<!GhrKF5loh5Foj)3&PZlDc-_-%kX%yfvx?Bfos_5B!v=ClH+9)$`vEKlKV<dy5Vio6U#Feik=xihns)7QO(IIP~b%1P<NsLqxTV+U7m8Cmn+&m0jNm&D0gMb6pi9O_#v%`iOipJS7J<1rkM^G;p?|6ag3onZ+c0W~)%|RGxMF%!<8CA@PIh@+EJ&R?-uK-tel>|A%on3%o%ZhLK7({rPOy)nJH~y6E9SiON~i&hRJjeSRrNp{kP8bKel;{RE!a?2bd*xgTTIa_irHA#~avIh#13$vvSW#$@UjB*d2*um^>W>fHDn%}RLg^V~lx15Zg*z$Pkqt0&sE&)OU=Gi<lr@68-wP9=6a@0>{BG<u<BEQ>{&-_>nda7l@){iq|n)9R7V"
    b"V4u16p<2^TdMyIO#V~RCY?$u7gT-`GZC?GCRW?2fWsw=bb^$mCFJ!@>1vyN!OPFAf+Yj?9!<5v}G3f)<TfRhgt|MejXve4_!=CebV~-M+ete04Z%*IHJp=VXqhzu(a*lmPIW&8`1ecBgiy<yZM*lD&AfIkXT%vs!0!H$^0)m6XJC3#My-hX4@#Vx5M=;nR@|f$fKtQ6DiaOaM`Nmib<##7o>+7JmmB~-m-(7_Fw->2uTH4#FNzaCpT}&<)*D~uxfmZ3S*Zwa4eyq7U@(B+<TkqukyLn5GzNZQ*86<a?asTTWh4i<NDBkRJ$dtEfW>dvq=obga#fd$Ohl<3n{@zTle3vXir{+mm$D>I_SyYK^lBX}<WU8c;oqPbzFSqvp=M^T)<7kRAJ0y5UGk8@liv@6Muj4*T(J~oj"
    b"kPkoEdYojCSm25D<7*O9^SB{l#>B7QKz&zh&vA2@^C9~f;;M`D#)y-jeVuXrd(D9G{j{h22(ro3lhLI|h4)-tiFMquGPM%jqIiAMQ21hZx+nBoP6U%vOuEb|1L-HZu-}Z~eTZ#jyl~E3Z*yU|O-w<5&P3XZ3LWP7^^3d|DN#n_f1Su#8i!;MZ)vV{r)Du-J{3<LA*G&hd*B+Fqy3ut)yjofWl1KPywfAX+m#@L5(7J|+@&ISHf?}*B^gHs@$-;krcY9E!8O!P$(DtpIH8acNdonrR7e4S^Xk)@glsRHBC(vBv7_g^4Qd^{^2}lCZR1n1mBlTsG1>7O3gnHJ7Ek5E^DB%sN_aVK!T8sHPBMF{20Vwr$naZ9p?Gu%X@WcR-nf=7Z8q3Q=U%-mQ4z%NYl!L}WI;Pe(o9bv"
    b"d-F)+wNv=Xytcf~M#<zZ)JFf5FAxY)DMDpOB3}?YZkq2YBtG57c3MX#211dSD5=+;O#63U^(vS$h=su>?H19A5F%&A#q!y12tUCszmQ{Lq8PPOk2g4^W}{+Mjm{ZDiJ*m;Yn`f}bhGrcyz#dB#fm<Jw&eH*6250d&#$MtB^CK^`PJKZ<U>r@Ln69GeQoS_nvWw2*q3z*kw+O%g_wYwy4N$HWeHGPu}AhocL1b*!tj80Eb8EzTP`YfCXl9~WOg+ybm<Or+qBW99u@7#jB^b;V2l0pW6?;vcZ=M~0Z2Fzx^|uAhzNGQU}S%<D)Hy?ZL4Lg%&Wh6Fqy(Pv`e&+C_HZ5F*@MxRI`A}g9-?9?>JE&D)X_{1Wt}#FTFzm$Qs=%4*FmF39&$TTW4k?GzbYFm=S}6=>gzf;A|8B"
    b"RubywVMK4sF^MnX=QHx(J&e3rT|)Kh-Pqn%|C<`L*eb*D4m7VpFSZnDG5J+_9u*{Bw)ejq97#Cfptj;cLehB?U>sz}DBAQ<*w@)S!#Aszdgg3gJNr8Je1k*=i`a@+u&q#3gSn1^V9<BpEW&SQP=NxChj-TLOk!C0E&t$fVe1Wd@0_Ga#c0t0Q89~A@2H{uvJP)Ze&T5>7f2I$zrrM407dq%ho$jllXdfCl2@1;w*r%Gy%cK`OCjPZD^60ktETN#Bp+8~Ej_>>_xrFecJqDS{}@1U5c@21%s$ORD9z{?Y+a%i{zF_;eU<p!3-@_7;n0(piRr-JT45))rPk7xEvgNk2MHT++g;sCf$VI{>!~5V80H8bl_D=|v_X*H1pqzo8m~R67UUWna0n_(lQ0-nd<7JoI59mBajt<{"
    b"YpFf+0!DfpNK@?$w87SC<q>y-4pavk0D<eZDAfs6!%Y!CKMBmqK3iZ3rvy3<PBVNg*pFgBDq2@#yA<59*)-$BW+?TUi112lK!|E9Lz8mHK(hQxOI>Da_Lwm$5^<ura7N<7LQG`zR)|8pd+&=k(3#jmM<_0yXLmvRjORzDtSViwLQ}{1iF=8o|EB+?#qb>b_9%Q~xeMc{AE6Ln$FRT<UGaH4(*FaHWJ0@;{{SC5E-1S)sj0=BgvSDZx+3;v<T(nOQ%EQSIjs_~K+#>UpaAhzwmTW>+HNl)R;iBx^^gX5$`Yb@hVniuR+W;X-BJgx{5p|h&7t4plC*^5ViB$04Vv?4vVeS+{oo6$1cVr?#9@pYoLw@r(YC%SFC#<79*={sLY_h!P?G8bQKPqjBTJ*10hsHZ7xLc2)Wlx@"
    b"gOBb0%N<R(cSSu`BTR$!q_^bWo4TC@w;$8+zQDZT*G7i0b-=YuHFRtWzIbtiBZ?Gox!3%-)sU_Kt*p6gc?4&j9fHyw#m3|3hn1`kMd18kWY-(>JF#j&G1CQ+T0lAlP0NX&K9WCLZ!Yi*dD&I9kVV4#<!!W3xz;k_gSs31*-;yyuZjHmTb91okdY8UnLCr?-=KN>zqIUlgdCn!skI%y*U^b0n6U?X!)C(YSxhhs(*G=&k)m;kJG$81TiJ`||H&ZujKAOw>_JF5W9hlV@{w+a1c&FrC3rh388KRTs{3Dvq(4L}DA_XhqY@u@)U{U;X{{B1wvvpHCWI!fFUODyuZg0hi3^dgnK{omwzK<Q@ay%54(r&9;|)E}+2q7UL|o<9U=|$|qPD{q<#-hU^_oyk*)HnqMPJB=c(yV8"
    b"L6hPMPuJglJB|mWZl86Xbr?HKkqHt29X=$C*v&-W0~~Mb-XsHMf-bpKs25^7K5IErLtJpSd)>lv&X!O}?R(N>wpQ2MhN95ohY*G3xy$L-W&hamvt+bVU<?^p)Zv&z^Cw4~)6^MEv#lox!Ts|+h=NF_e|ix#Q7eVNN@}=!7#Qaltye0-X7h)I$J9U5gBG0*l~v?ZOqdqfggi1!q$w-*-ehk84XE&SKTLyqiSx@&^Z4tQd2$AT<#LDC`1Jxe>UN#hqf9#b{7BP2!yv5qfjM*YkS`tiVv!Gj+<;CZK_qnh+(Z2Dx<HR+2ShN)AL)u)I2BqK2H*ky&R>n!eRcn;gjSGtBO<l{xW6GxL)u(mjp_i!X57e%I(dX$7@F~R)Vt<ow<Zk23mg_%b1c3jEr)bA*b)6^Z13vbu*OCh"
    b"vEnI2!q@SXlA`UI@8q{Z9U6Jm$qmyL`_Zj?*8rD}Ufcp*DrILP#bZZI)1)4sGI)rj*!*rBvryy=RI-fWeXfJUEq^U4vD>@F{@kIkqbjad9jJtNSO8{Q3`thdHh&@Y?&irI(fxNq2p?sl6=TMKny?!4lZ}_orWBsA$0>h2D(;dcp?3jiHZ>-Uq;W$=U$1R+TXvDvjc1B=dG#M`x{c;b|2`8yE-<;*%vxFx%_<1sOyVmWw*2!%n3;&XaRCCWtT;#oVNT?M)sdGD;dhn}-_}-)<Z9i8Zn3z_0>v~I3wuRp%<@!jX&U<z){@K{osT3{dg%PbMeY<@3*a%G4iBHtg#UXK5nRqC*>z0T5f}dcxpP&Q6rT~G+7DzQg7t`(aRp!`C8{w=S2vXm+2C2SGgyf7wH`$hHr5rb<o|3Y"
    b"D~SS(=g?{zCg7?HY-s3(sEbK1QWX98%Q$x8V(z2HQhgrbhn#3;NaTe5r(1>D!SEM(AjEF!LLiREfdu64n6hLFfA)IHEK4A%5le1~@m@syt&5AE@ZZf{A(<AsJDX@GV@sATaC?)4h(I9A2ZYg$I&neEqv*bQ*AV=dx^caCv#q6V3v7R0K3mt<yFbW8uU$n>zc#5MhWg7RRF#X2CT6vRgqJ84bq3~6tuXbXO>J>vC#^CFT|?%lEhkRG*Y6vulnOa2`#{ypXK1dKDugfs6#35rwa93WLlRmX5JfK5u5x(ESI?+QTZe|8|A(-lwdk)KMl)pQySdO;OYrqv47pon$@1dII|SzEEn`Pg-?Bc&p|l*r^U+S76<GgdjkNCT7~!Y)&xDEB=ta15yHNMM2SlKci6<dtzYG%=^>+C6"
    b";%0yUX=g?LuFc*fRCa)Lur^)~TVnhXdTY2|{=Hw|g^I1Az2W?ki7)BPzmfu=7BAdr+w6jm1Vjw<U$^A?hc`8(r^EVEfJ%-7UA_p#e<V)d-LcaZeYfpEkQ{*{RLrDhX<10rN-juP6`&x`1P5Zj%#<af$h9ee!VMt@tx(t-DpUw}1oQEl=Aif4qKze0bt+CTuU75#aXiNE$i}~q6I4B0*u@t^pLPuXYc^?ZFBUjtutRr%w@*uwx&$aZ1n^!z+PiN<*<&#tB<)>6;e!aA#?kHhy+=$upGk&71Za?}C^B`m5n0Om_aFcXLlXThQAU(j>hqp}CSP@ZEJ*z^x|u)$<j99>fRp}owMsNJY=#5)`sWCpuS=80Vxt*}Hhw7?iLq5k?jT<|DrsfP+_15k>iQ0U2Le)h&3_MTEYVSc"
    b"7Hm4^{)cq=mHFV&K@0c@s_KQ=Lb$@nfw&cH)9n<pE?(@v*-QjjeVPLrpDMxY3>ddw6IC@o;3Ao8_4Lb#9`scA;(N}-88?fP0szV`wM3=`Y>L!sRYSVOLjn|p>&1}@3p?ea!I_CT4O8lORajBn6Mo((M5BSJA!hLW-8i_$7s8KI_YD*-&Hso-k`;nk@qC@#4)Wc_e5Ku|G(b&+c!~0n;R0yCv#g~ga!YI!nG5pjK~EVzt8#2R6@bg^=z3}X$MNb{^VTMC<cs@|o$C!?xlplqm`yA9J^<Y+$Yk;{3&KQd&GbAfwbsuBa22$`<;G0gxU?(0q+_fmQ*eGb)xHRc9f&;Z9mkN3WIcrjdSbsW<_SB&&j^sO*clfqrZV4*v(e|cof_h1Mnt70`r*sR%5EgeG<k@LEcc)6wRs-W"
    b"n@^GkVDF4WOVH9jxAi0ug*DnMg_YjkK8GdbzZ87a1_%iK1OY^{M)h6=r(~kOZuUCAjJ5O-+VrcgZ)t$YO_N<v-mYG96i#m@dwZwzu8`$KGZ*)Jp)d?iuz3TAdO2Z$2<BtfQf&LKXgLThS0kzpuGmKKTvNwZUB6O+I<w{akPRJF(aNkBObQo)Fw;yidq(VLphK9&Hy?*^(a%W8>uJm<(4Ip9?6}7K{XT`2oRI@VC14fdOQCc<W+z#*+#hGtTaQb@Y_U1<b$7qyz)b8E_qHL`KKIQS+T7WR9Wq5pWUswM4k1|$_d=coO-<?xyw6@y9d{k5t_%1KIm0ilFIA_b3w0uI9iqjSKS{h0RAbc;2n|Z=p8@RmMeN6AT}R(_=Xb=O4{Hs`P|!_IcpJ$|cCsF8NnN+uTa;0RNlt8S"
    b"x<ib*INL447VYb3o@$!8%%RK<sEr3Z?!pN{-b&%*P*|t6tTye&2iNtc8=GSkG#k{wjE$XhZhLfE)Xp+i;@Y<4TtX|lTP}pqkq$L?B?hMYUo;qJ!QvKrBBbc+KST$nyS5u%LHNJwduQ6LiQ<X{p7Qi1;(kEXk9&D3T-}5|2H<R1N<$S#QLXRO9A}+fAZE4#@pWmV&6ZQ#V?$~55E@SQs{|{(rGH~>aGqdZ+R^=ms~R{keWe@)1bZ}_>!9PyOE^w@h0;-0+b7P`FHrjwaMlK(`%NuqxTLGxQN5>F92c~EQDlKvBI|E0T><`hH3K0;F-GS>jB+o*YgRHQtSrb#T`(!p40O^`$#mj?Ux4@(ySsWPI_C#i-hZsrRIiw@&@MaGy&1%dv)i~-{_&F%C&YJ6-I;ylv-8N$HXj(t"
    b"$fqt+q~y;{ZaG3JTBUm-h7^NCe#2Q$*nF5smu*;4a7P^828cNRjR#*`&%RjZqP(<Wtj%AiyQy}0MYdiH%F6yXEA=llA1H+_;}CngT55k+YAiuz^@L8l`_E4Pul$CacSRgii;T8|h>?v(z3>3U=9LyJNbB*H(`*B)M*(<-ljRtV19lfw?{CjX@crSXgsOWpGdRTWL2^f6q6=m0Z+Cls*dz%+r{ekaz7o7Hk9=N7IaJNn9*DE|jbU}c&3{@jBiZITS5M7P@ebN=QXb74#&f}>oyF*MXu`~(Hir3l6TNyg^SUBvxv4@<En&U|3?rZex8NvmaoFGT{~XZ;<2J<ZT5$z0+qauN&aR9ZylUVPGdI>r339D`)Ae|6ziwq!-cD;3XYRMZy>i%5sjzzb;bnM~4qC$opA?EQw5=rj"
    b"&|2sSFn?IsNs8+}r8G1S(pGs~PDEUJtt^(R4ha>3akei<^t6@+&O|nSmCJ;;-Lc6cY)Nso5Sp(_)3=PqKP?z0@w}wxr>muiy?HXgn26!cXRL=N>w7kQ2HQj3f6|6n_mMjY$);Xq!C<MS?<D{$GK)XxDEFCPDPVLEmJDTS>$|i!Uim9_;M14^2h&AUXNRhw&o5-F1efIxq41#Y-2uZiw-Yq`3_iAr)!*CZW!@`79*ekNA^Z+B$h?)C?eJ>I3YH#zY^w&e%3xIDnYVc~^1S;$eZ?}zSa0r>_F$G}zn@025oY&f^b5@>YfRgTaGb+BA&ly5vzJo<92(<sn$*7koJv)bKlB8|;&;s3x8jwNPpV=ep{sk!hhYfK!mydcu2A%uBzM9kTE#i3@D*0ho)As<(!haNx;8Joa7-pb"
    b"5K`#2)=mgUEqSg~DM?#6TM@ei8#O>g%6u~m15wdZc|3Q*tIP?Fe$#kd(%9Ucfu$LCwY4d&E4P1_zvr>*7jLSt_u2u-{V%Tzywu8Pg?Y7aGK=nHZqMKuKIUG)B)}nkvTDzJrq>A1-Bkd?J#LmZ>>^qtcOWxbCg7~Tyko=liQ!rKNzlx+PW1Gr)GEjqH;)MZjf!8w$L!49TIa{sX22$V)$s4(BcL3uJf^d*Yi2enbN#KjrKKT%{9LGS;OVE1kXxrlLyZ;azexn*(1wsvdVlmrSNRCI^{qO&>4j?KVj44zON4?>LQ14fo&}OcIDU5bjjfW<ENieQS?^urT9bR4dZc}y3p%JY{RR8+0(d&jB-)mbWhg686$)k*65xUtI2Kxj>#kQ?o<Dm|ZEY5KI+(;V5}N||(aHipgLy>%"
    b"Hzn&H|A>7%6(62daC>dBb!{L=mq0u7ogS`F1)61cFlX@Y=e-%GyQLZixFoRIQ19Y9^vME$|NE+xYjKs2qgtc_A&ee8rcZMEHY4}8T_H{5Odu~h;|ymLL!-V|X?ZUtS2wwX0#;_239}Hl>4Rx}rRolW=rNq=uP+`1b!9gF_%;O}QM1?;n1~7ybux9+vF<UghmjdzZIAh#Ky4#BnAVq6u$vpCCR2l92xb$jmR@71SO9)LCBk9lD!G3~E>EGQ`g}16J@srVfnp(JNBs5HkPZ(hbTBDG7-`;KeWvXH7#Raf>`lDTX^Y=Wx(CTD#r#ZT{*E-=wSZ4<YZ{w-xGD5US>ChCE$T^$B)`OpLRa(Xw8=cGEaRAgwZ?u1`zv8k531$f)%EP!qn~lR000@!no5Q|Ym85hVb8&uMs%ME"
    b"R6oH<Ki6?C>C&@VlgrTv;DNZ2w&a$Muf{n4q66O}F$-k4<n4GX-iiS9qe~bcxe+eYut!H`e4L6gz9At6q%&XN=sr$O#+6KOoUh`YbvEuDa0;^UYLjYcW~LM|G~-RrK^<t%1vKGr9?$E=A}r|_vm<^kTAI8V(TUd0+$1Bka@CE^J)Yxqa}3RN%&V-p5~PvdZuugd<qv5w`*pHMt~)9YJ4ftt7#dh@d@^y6mqmJBHJJD{Y+D6PCzJH6zcY<`hLQ=2-t12AtqIrPiWe=KzG35M*mHG*D7cT4qv*9qZbc=V+N~~{PVi<GY<IS^H!8e~R@q?q;}|g28v@G;5b)T=tK&$M|2{yl$-+iR))%B&KbdN~sFj1rP9w5{i6go}jzIq;78faDMl>)b)b%YJQx2!owOaWbG{Fr=;LrRS"
    b"yLOW?4Le7WPa1P8o0D==vmdLb|E56|KYI%@kf9SwBX}Ju65XN=rN^R}&pxsvO89mgUd5WLr-6UfTdo?2&9i~fc6og54Wn0mf~QKemn2xVl`?*<E<DNln?M4D@dO^T9bzYX$*}$fhgsQI|M_>axTI`o;t~x<jSycJ7Tz9TSfUotrGRx`_3imLVFXA~`1>CjoW2SWXYR;CK!7Aj>;-16-}*woVWcrlPqCOs6dZ=rC0YTWkyORWd7-#2_$H&zJ}YN*QJNic4Jday?sxPm@I;(fSc`ihG7qQ6`glI<Ho}nGC{j-<D~d&XIZD_;x6$M8nG=6oDVSDz4nOg^4DWD|ej>NT^x65(l|LyhsUP}?yhVODaR;B(hqgl`vX^D!>0X9X>Qbz+C#c)I;L<2fut-X@EZ(6b$bbP_cYa?V"
    b"M<lvf9Q*14S_14DaX+eeZ5E3_))yPZ{i2-NwrrCJFINo{M6A$Zh!qkcr9|OPPa~pWfM>tO!PP&xj&Rf6;3Nr#*xm@2*y6Aggw|RjuzZ4CjMszs>n&S1Ne$q!F+#QMueAfjdK#A8kG13Y%@PlNZIQ$tUu)V-c^=Fgk~qa6HNEWBnD>uo&Rm!D%`9maLGJdGEThv)1a)KZvPeR$VKxf7oH;fUHb@KVE?TGRjpfk3i9|C2T>?CBXYa02dM<BIt;bWq2`CKZggVI345e}?$O%h3Ff0rBUtIYKu{5~TM^I?gM|LrSko(L4kLTuhR3i|Q!AXp%4Z$aE?1i*i$_-f960yD4XBJJUqZA3eKAF*C;_Sg~aTp$-QS#?y(_<bHHTh%BYO}8UzXT-R{btTOxC@>#@eV<$t8((yvPCdM"
    b"@mS~H>25mny+X}ux<v}ccptGk31XL@XxXu0m9y`d6v+I$>zLx(h<y+(Pk~u{Fm}%nZG$g2G^r#wOH9|>Sn&?RScs_{{Zb66>LFKa-Uz?C=VWTh-XC2=>~IhryKA>vOT1r+&fgb?BA+B3x^YiRPghm`=ihRC7L~$3l?Oo*vt{2TEX7=ZTD<NR{9C0E9tT(`@F43lto6wT;crM8O80hfq}+!LgX>O5ob7I|XJ@sFISD>ZL!bMb>Fpz_vWA6<%b8Nbzib1w?i%qZShtUCTQU83eN4o4`v4H);b&N-hzAwca(exs5Ym@l*vzk8fW$!)e>T?G2(I>Dre9?Fr^I0)J*s61!RMpy6h=4t1#Wt+_9?IV%F%det1xbYApS^C>oqmazSFbM_!h9WBHXIPq^si9Wb^Ak7pVd1`L2Kw"
    b"86gRekRX?Y+_0pOngtU@9^=8sTjDqr^LeIFS*q8IjwQ;^`XY7!=r6pEe6dqh`SP*KqyNk>4ae--?3BH*?dh|i`ci*8>zVc%x;(xgwF}r@lsIhY=V4+_rA8^*AoF+o+NalH9D6f`bDEOo6nWIQD_&I%j{P@d10dh^Dr2UU2hk8$80}7Xf%OKi{06h{PH{u^{J**I%bbXAZa?S_<)o({2@s_C3Rw?j-vx=};*$fYAXFF}B{Vrwm*&w#J?o9qlSN8s_}zF+nT4WyUh0KH%%#HS>VuS9E9)un{2B^(i0TfBGAY&K#7f>|n@EIoUg3fph4Km^D)G0drVyaDCeyH#BS}IcIVCOn2QP6%>@PwO2?U<U!PnYWe&^*wS@Js3VSFpowED}Gba`5kvv=NB_0q#0&>*l*>jjSA-eu%k"
    b"MJWn7)nd58BIJm$>3u7Fw*vy+%3@c9F@73jyCaf~2n?J`4@z=o7ObHHMI8Z}-eGecK!>ZKrdBd(2r56-<9MTHcC|Y=k%Uuo002rds6*l0BTpLdTLYnLBTMYf)C4jg)idh~^wF+ZR`D;xOA~K%orx6+CF{deOIxt3)KXONGvfYRsv-wjwbBHLL>0tYQa*!!?-AU*%cmu+e%*W!McoU9Ud2PgU5DCFiY%>~%jf*<u|lBEf})Kyvl?Kz#Fdp{NfhQkv)s@EgcO-!0T#nCC*XikV-FK8(jh`jBBMY=F~XxcC5aj>=ej1bj>Mo0I0CJLH!j1s!^N0`MKJwB^O_`{Sfv!)CEui7Vx(6%9S^uX*B=WK9s7P$e)}2d+;WR$JVKtAV)w<*M6`!Z#fQd$!_XHA(o6KD`0ZCwEBI<T"
    b"T^$XGmzMZ)bvk}fmf=XWgL}n^Z*h0K?*p)PpNqbUj!exY=-3(#9+!*Koa+-ThaTkU#{nOj91rz-)Yai%=pN5A`d>PV?^$zgGr=41f5ac*qS>Es1Kx9rQqfi?a^)~<#Jt|Mk<R)89PJD)PU)&gpS9vBe;{Q>=`(j?FzV5>57ab#v=@Z3mW6A5#2ho9c|)T{5-4iv(_GE5Erg0nT2!dLqH-Hi3-j)-W=Ni-QpkRlOAumiJJF=r>suNiF<es#^fq&mCx#;zQ_b*%sEFG<@9^&C`ESK0qG4bu+|w>7@n(v@rtMkI*(kVe&dakWaID5C;5auWL-Z2L1fH7kE)HaeOX<BgGN%aF4mtQXqzhNEdlyY76PxPEZ{^Y)3Qc0JT}6@#r*bYG*7I?g+sbYwN~c$VX-PBKJHG!*r72mL"
    b"b%&>=)$d_$-u<1dV~{cC^F-hIW|Ehm{{@CLgSV?KOXo^fd>{7AoTFX3iwzMte>G-%#BwNLQNc)+qU4U^*aEAr(@5k+8?-yia*?@o3$$|`XKX(kq$2p1RW~I)f2hK$z?z_FC93DRZNc(T`lR}aShxFCZXjq`L*Ax<XP1t=&$dACD@zYu-IQ9FF^-eGJ6n=w0O7qos64=6>Z-+fWnGLV8L03}K}Ly_)PG#)(Enxc86Zv&4<h!Kh<zHj1Q^v2P(oZ+x%a{FSNZe%jTRq<gG8_j$ZXF^0sI(p6D)?mxKtr%kt#Fj{I#itB?%*Jzo=h_zC}u<I<1?4x*TP5w@1@*v6jE~QTAf4E(_O;!Yh|b+L>N=3D~k;NlY(@(QeH>3Ifk^Tc07o_U^saCSipJ?jqZ2S}gL0gO&cZ?QRJZ"
    b"*He*=C5dffXpOgy#4|)`%|r50UThTt>d$x;YGmJuS{)$)7%Pu?H`d{sdA}hSc%VTXMTWtt<3GOh&ImY3+3KaiJ{24uoCgZe@Q4kFu9A|Aov$dFsYJ0UqJ9il$q)*KIhE=DlEnZ2fXXcUTTeLX>qOj8=*^vx7Ynt63(Sx%Iv^)$gjTjY05dAU9PTDe<GG*ex{S)Gx-_vOd((<vn9HmzX?1mUvOME)_*u{lYFE`RM5L)nWRcpOa%w&+<)ENPuM~>Ynn*smdgI-Ua-4tEl%8uDyz*BjrEi-Ct79AJ$C_*B+2WXHg~Y~a`cWY{E=xt?r9x1huKGzMk~7{vv)^HQ93%U8xd3l&D~Wp>vYQPAj9^ZX<Rks|%CsBwEn)w!gM<t2Vz_r}Fs<7riSV}x42M~wq*rvz4?zb(0R#Oq"
    b"uDSIbDZWZuxkyI|cRYUNGb*f=JG>4$ij9Dbj32pCLzozYogwi%Ct)KoWL-l{@)yaJM#$8HyEW1H1WzxaUN4G!R5H$ASx)VNt?CIySt^XD6Q!!0NsjZ}R8KM$LY4+;CTc1b_83R4Rm$}CqfXp~J=4ACYL8#@rKfkX(*<gdr!W)ZkQt~<*y`E#2<EC3-ISqhMfB_#@o!QH4DbMDn01B!Xjk&86=yupuHl0ZIxLHA4VNP(3ue6~*iEql+28GX(XyIH99+qw9G(te()&5wty!wYR9^8$|3d^Ev4Jq1GfUgoH%XCX{iJzZtCDoUDGvZ-<k3)KPs2xDvNpt2bNZ3j93{oJpyJnUm@+flZ!JJQM_k;=)bod9^v84z%TC|K7TD~OP7ip5lo$2Cpg2z;NWPp$6*+7YS^kmCExikL"
    b"`*tpsy-d^h6~bi|ZAf5TE2FA<7Gg#HMQk;u95s4awm|eG1@qrVNgt>eI`IhP6eXneuJ{Po9dF3Hyqx+oWzUKH<0tU|{Z>qA5XWi^7T|s9iFdlR=}U%d_{CUeJE9STJ1XV+7wOnz=ZTd33i9U}>5y!_7pqP;6`+N_1J5PQq<37FLX95!Ak1ey7*PMhVyFdv&olm|aU?R2W|tbv)Umb;cp~z8s|8OW;=Ihk)^e;V(CAG%=Gh2%ovG^&*xFaqB3dM0t9rxbEcVw`tqkzU;lnN5#`Wx&@%V7zV3M~l*Qc9}W&}$pf5`ZL<P;6~7&T#9rW~Vks~8gn31xnmy1$xds>A3>0uN|<U{1gvmpps}8sFYKn@MeLj(Zx&jO`X7sj_S^X^3#I#rBe}8fluQ(>+hzx1aF_6bh4jS_Qev"
    b"aO$&qf{<`tNgkH)pjmtAqqhLXOO{;o9ZMfv3mr`9i;D>P1~p!ih_8J6HD=?atLc1S53lMNOEOS{HZuQr-NbqF5HQF)a1627^ZT+;lIP^-Q%=W!PU97cvaF@9W#G$M!vtTiU*M9qjC->X|EQrI(kMc@pls9SdGRGVdY^oY;ZB!RBj5MWAJZR5B1kTIn3Psoo=<uLa&5j4pQXYBx<Pq2JSddJ6zWN0HOYfZfLB6j@r7*B0nccY&@Q>322?zS_95~lK6>RO(CTPHe$$??9p>?M8Q+k_yo;Nh=!itjE*5<#++&I89!)J@7#@{-sBKc~426R62yzb^4g<5NnnvY@QV~)Db^rm4g{p&icm}_*uZL-%(8_QDeN_D!1Ag<H$2*6lr2lZdmKR`O$q{kCCq(=^eh*3-3m&zsPU`fA"
    b"FOjV=`La;waSXS-2)8l97@ie7Cb#4rz%?UFT6!Wx@>nJiLNG4uheA7g$SvIvk8>?KbLT&9iO_yO33aK)0oL&jw-77D-WorLMo@S3W}pO|Rbw~0^>P56#FlOEXq{i(HkamDE^$MBQBteQYan1{OX+&z>94iV#sJT<M_wUZzFVy_B}l_LM1dff!|GO^I3qjqexn)gOLZjM1V1Kk7+rg-S3rKqTkh&=W}6{;*F_+f1G+dS6yvywh!Q#3yLc2*gw_lcUf;|}sy>(<R6i3eb0}Nrfl{H9t4%;`6H1D}5NN6B|NTZFUoWX#eXE>H+@yfXhO!m!#RI5s403gwCIZV>mxHIPsr1Z2XJE56utBe*Hu00@>s0P@E8c*Wl42V%09#Lf{#(1`;c@MM3#?{xnjkgz<M_TJP6fsHs)=D{"
    b"d@qY5N=R6My2f!J9VVVwi7;L)y0%b|$h!XZs&*P<ziy6Yj)!b!nt0SvwDMRHJz!$ED(sYO!bZzNkTvrrC9k7ZHkwqeJ%0%KWnAhCRQRxSJ&{Ea*>?J#0l@g#;hP8E8BM{qXKlA?B2-rIwf)qaFf@!SSrC%J*}T5&g!6>E*Vj`lpFX1-sbTjN?+YL4Xe)>x%d95S>O9))6FsnQWBB;h(uLMK2CsDja_#;hxq>ymoLM2w!UF%3)&xxRP?EG@R-?BDN+xNr=4W5Gd8aGC_{Pv7u$z-5l&lpV?BjOAqrY2tqt8VZ4&3iCM82#6OCJpd>5mFc$yyRMLYzFrGnJN7VT*kBZZO%_2zH`$9eV_L#9^IAawLTg#4i^D;rE<(GCj5SlGo4R2GROR0ns*qyOj0)jq_Ubd1tU)MlE3b"
    b"b$)XtwV=b6GF?zl8XF}B_0V{JB+mmpiuF;8@bnpyK(<cf%VB>lwQ|FyAwuy_P4Tz$j;jwSk|lnepOSAhbE?ot@SgK9{%9Cn!ETG~1j!dKh-Hm$@IszCR`q4~75xh&NU#z3{ve?Cfbc+w7m)lk8QdN5TJH$7UpsJU)*mq7n$h@+dZ;|A$B={-Cu(MJMNZiM-M73;OZh_u-=`M7)6cJ4_Z}ljMvfUI@@UPKjFsmvs4wg1ex<7d-<PMlP4zu_JS`9{oL3zZc#B)RpYo8l4|h`Ze)GZ+UA}fak+x<u_&_5y;q7xXP2~AB3gR0d!VoZqy*Y#9_j<HB^DTU+-g|%p9Ih7WcciHZeUOgJR8;<kN?{%!QwqUsZ)yh%^lT+uDyTbok`Jj6zEO#;`L;-@NZhf%G0<iGYXyk@Zd3J6"
    b"`KwYQnG<~N_1+DjWW`REqu=U}f0|*IAQU4fT;Z5Ke-`7ie>!zq3A7@(DE`k-LM4^32%y~_Tnduf1ypIiE@(U*%MaWx68C1^mtgCMBBVFEE$-}e3GGQkT4y-C2}DZSorH#25aQm}I&4F2)GF_#1>tP^Y7JC(i`_q^aFicpy!_5)#!qfMffqdX)jac=fZPVsp@1p7DLgZG8^*B_+Z>;pOu~a|9)cxSOwRpC*FF=H_U;u6>GJv-yS!pW#4}$fOwDBRJb)uh9E5s7`atb?&S4}DFJRd&&s*l=fpO6{s}(clyN&t{1Q-XGxC5z$!Gh2(3mN&VS8S=t*EmdzQ%;>V)r{wI<frT>6T1sRa3S8<5ThHMSo|xGzCCige|&;;HM^}OpjAi%9^UeH`!P6-6Vlh0e=~nbBXrSzFagkp"
    b"@@X1qQtt55#rO~#(f(D<m<NrJ8MqQZus`+D?m6#e8E-Sn+w#>6S3kR^Mod{YLi_wHDxw2$3f{TcS^rI^h6?ECt4HU(^LM91DLj9#PgsTLMWnD!{={{w!XZohrZ3r^uEZ}LD<gEdAcvg7Cr{SN`4Z?1)r6Lnj^(j@n4&o$Rr9xpaN74b%FHAS`jV{42~SJVCOU;V;<)te3@896m3T*wE*kX@@WL6o6t_eB=rmx^zv2!vqAb$Re9Gs2HL{s0Wb|+M(2p~1;MGA58O~U`HT`fw9iE=U6jWGTCjX^LpU7&qLA@2PPp2{kIDL|^6)lflEv*io;Q2)SP13iVtii9}xE`u!hj&f(2@#zk_hN!On#*Ac;z_w|b~X4G9za-_;^ZFs{gI-EH0!m*GDnKxV#N-gUJd8Wz1ci8u&i$+"
    b"C+zw#GL6(Hb3j*ISX=e8l2^4?8W_|^rI0_H3kiDQqyAY#h4wOxANJeXy3o$Kf{wV__{+0By!}v>PU+((h;W_Db;dvTQN-f8`0L@MM2Q~vQ{x?##V4B((h$}NjDc<;Rdr)85mJRvwBWg3bjJ2e!g4>oIr0uQX1^H0`yE(+`^da5o9U-d&GC9ap(-yb(EnIEXgeC^9I81%eABEmlJKC^JDFiaAEG_|A0apuWrT5dathGL<=uHJ!({f}?caWmu;YOc2nD896Xf5o8%Qac`@)6*O<E>k7oa~E3IgfQAP?&%*=)l29_n*7z_81nd<-~+j~0PTP9ZiNfnSRnRFW_xyer8p{HNfReYzz}!X;2{A`LN4xMf~VbeZE>1%HTHxD&ndm$XsMw)=1=)kr*Sh{|h^pA}f#Rv$byv3*X9"
    b"MVLJ)_UG|#c&;n~AgzG14XIk6E^ljZD@Qjtc)ldiy7x6+B=hAe$a^Xd9%k2#jxdxQ3~GAuRI?2LeQ*L%&?yn}wMAs{2z<*WK+}3#SH(yBwh@80k~=&e+rjESp2$_GW0PY7>Qtwj7(b<Tpf~(%@0M?lKa51$+JYh}<YWQgOTBrEH>_YsnR-3YnlfTL3EVu@S#VcBYLB1T+viL+0^xd8d{ahi+x{Jw_f3QFS0Eh}zjmdTs4*hk5!7CNw!_j%H#XWb#tP~k6AnbqE%)wB2%I}GquI_>LxKTAeAAGUaJMVupf7KXSX;LvW-W`2xa!!@F!Wz4QQsOzE{{%6zggXNaIC=ro~g=vSM8uLf$_2scTPuKr$FH1B46<C*-C3VVTLc9iu;f3ZC)oA{FFt4&!<D$8tgZu3AYH)Zvr~z"
    b"j($;FzDQ1f^Tsz~iFL{9by$X9z$=f94)aDe{ifpVpBLstTV3Fk$LYP^t$lqNf1fqac;MzgMfG&*P3_^Z>!ahm`6y?`Yp-g7m>m_ft^&Qsst5Or^|3gbSF+j!1K$EiDZdSvOxXV;t_ABhovTRGJ;Ucv0TTQjm&watg84=G`Pq*KjCveT{V>~HhQS=|hDdI-3&w-;S{rzme0#JeztcQi;W|>Y8^#Fh+};fQXWu`Hgy-_ITTBsM#3Pg2?^ECTzRb;E!feY@{8~17tg<KI6Pc|BTJe{<13hJuF+uQ4OAA-?5~K_d_@H>ouVv%IJciRztjujdS0r0N3%gtEFP#tYaSziME|KdXmp9_MS{NyNxO9HOPGXX2x+!jw3MnOI3&vd~I`Gi}3^Kju7biV!gwI*nP)AoF>hF=?sJ#xg"
    b"_t};TE0^jglMvObUx>ESymYg$J)VmbMzc&>xAI&x`&e3MB+9^&_s)RA45`$r{V@cj4H)fl1-#iX5T>3|Ty#WUpZFP?(#-|Z2>_&oZy83)CNnWR+{Jd42OI{$aFDqT@G0AhsEEIQ-RF>{|FxEr4$n7<SA?C;s}Cf^YylG2+|jnyD1!_ycWJv4o6;zvgdh_g9g{a3U4O)e^!*o+!_BKEqY!SVa!m_GOD7(RrX*5_r5sOzbV;4Kb-e_XfiDLFPc3s*g1uDQfP8&k*DV!LlTev9)~N&2zOyJum9+uu2-eKC*}ml${8k?9eTPpMtu!A3FDM8z<QN@gFSu`aRG%k>OtKr4w8m(7ehwSjI>uvR#Yc89!zcS>XTB0hq6wiqc<2ZE$goPBKEHxC6@~p69O`bZqI<vh)nVqte*Q=z"
    b"-=$+f8Xe8K^{Jx{bygwC!En#}uvm~y-hZu~;JV`_`~PEELwn-tvg&X>>;Hvf(=S~D5)(X6v5QByTISpo)xfUw&1<Na#gwM53rzBs<&ydrrvdrxUmCr`g;UZ%Q;#GzyZAVB_7ApKP*3GW=w323<4pvqXw*tr0lc-Ne`|r~ZH_k6F57Rp8j^FtXNWz^ndiG?X!;sA^3b0PMkAnUU7kdvZ+Lcg|LU`{nk<t3@p7L|B}3152_UeF7H8#2ss6X9FJ$MScM1(eK~d8EpUMo4C)g@XW3};&8R>RkmY+G@;>{mWf!26zPmzr3Ii;d$Dc(09>IsbIT|d4Su`RG9K^=cdcm=&@Ow6=+I}k-$*z@#w{pJGVP6)`ye?9I9y;<K_JxvJ~QJE$9qwr%3zUWQTMSTB08kC(}zmr4A^tvoL"
    b"6IMqZMQvN*X{Gsth;!90>a5(N<$#HcZ(-4YAsgR&&u)*}l!Y1zSI8#kiLwB|ASK*zJbh2c17b6a<m)W@NoYZVvgo7{Cc*YgveES9<FQG4M8Row3n@*kB6dj4G|lZD*-p@BWMbk>FaLs2v$1)j59L#oRe9_YciKbR9S;^9$00798yEbeZ=z@^iD1Hh73-Ipl<WzI$d3rGFgeXcNSak5^6AuZyQ%&#ds*BVL+rOUwItMuTTkr!iw+G<Z*5r&vIcobz;-SGG^$b5E)k%7iAKO8M(hXzgk8kGM2T<XSlteP|Nq@)S%hKIuK};?`yX2;6Qa?~0>~tMli=lPulbp==meL0C@A6WyP<oN^85eny;szHWt3Kx8!mW_0G}d+|Bm`I{rg%bwLm)Y^ZY;g7aV2RsG(bfeoW{{qFTNT"
    b"R}o8+ARY4?2KtPC%}ipyyi7hl7`Lz|*@AIv?Ln3pJL_?lz>S%PKF5`g$h^*a)25c~gOxVLa0$SIC$G*GPMj!1LTtCj%LF^fU~zAih;*btb}urlQj63r=Gp*Wd`vBg$yUP7RS;pStp0lZLdhdF*96*pxOu|bjj-K{1KmN5<^E{flxQr!+e>?2?`^7@9Hg?w&mM)RMnkpu9P9|_c{nI(&T8{{a3m8I%F`ozau;sVix9pUA8(GV-cPctjyCaN@ye$@I`x;P^gp|3-EyVxy77Ci$KV80VO!%Fj+sx<*pvbDN1Khw%9elBOLcJ;Q_60vL@x6);ZmQM8%pi5b_o=ct_bhekYg9?ZyR$e*)5{eA079oX%%P=mo*SPiJt2s@a$+?zSU34^5taPA@t>BxuU{_A09ev!&ez0M5z3|"
    b"rnYfva*&35F_(??+%pzO6Dd5f?}QH`p<NsHv5~(1BjrF+rB!ZJ-q6hYxo74lZgU}2p2xT=R>@hRoAl0fNF6pWi9jzuyLmt)vo|FJyggWPEsx)Fw%^)>@I^cAIeg%7#gDfqS1<)U8UsT=A2@)MLVa(e3ML93vrm4>DhZbAPp@%L(57_Ep7$ZC@-@1YjG!!H;RcSJt-s`#e;^dH525_D2wsRzL;A8O45=&R$*joNMrXlqc*`}gf6zAVv|KSX9c{$i{cUc(r|bpEgCrPEq4-Cqe3zBrL5{BvEkTT++(}LA3CCSdEb&`^E^(EBpjzp(Uh*v9)IP#s2rN^k>t`pQLG$<b+peKi6On&iFHZuz_o_~6b>ut=t++zf=uC)Oo&EkQ=XO#%nn5SM;^d2Hkj~Zkd7qy_yf^glOS<S!"
    b"ZCBUe)yY7XzhH$4Ns5}Bk58uU7fyxBtbje<vMeNd;?!8~JR9S+f%x<vV^AUYsE6V3*z;f=njCs{e3SPe@B>x*;yYGe1d3pd?9wVsFD_7pcZ+c`0D0zGPDaBdhT`82e!&0(rb)d>=h<ecq<&xzO!oo>aK6O~2aAZ_)?&-PZ2R___7sOYRydrOPZIaW_=L@;f+E@~3?CI%i1=B1`l;GhteFbSiOh{uZhmKvgbs@>bqmsjaN|baV!}C+5^abj34NMK7vP-7MI>gn&U&;z%?hEh>vDHbt8sx@enU6H(Cp%#MbZ?Caa`6qW`xU6ux{_M)te-N^_<O;EBwmT5M^^1uz<Cs9@G$Jfe-$5FB=B(y=YCp?He|;)?80taDC~C=<@epLsT9xI%BYvmQbh)S8bASf&<)WYt8bKvjI;s"
    b"ow6CsqfYZG7rc1<;>%6OsY-bluy?$!;r9ZuCX<6p#ZzhmMzY>Sf7=U&M}PyVyi81}Pu64SixUoEur5mno7=2q-EN2u8{v<Sqo(Vxb0ZpKF$VuR0dkA_cbY}-x+USywzpcn;#UqLk8_Xv*lZN7gbwN0o5)t@!6zF^Mw>ty=QPArlI>k}y-66A4`F;V){ZO8ti<b~&4{C71V(d<b*=?%>(Aj@xKLw``Drv*YA&^xe(V1Zt%^nqDk5ZxO0nibB~hpWM7lskCTy}P?K_@wf?q>gwdBw~d9nbu=PKLT{u_e6O<urUV>i7-Gu)TuOca~jc$S=OsCI2jv))%($#dO0Y8Es1zc<S02)P|5BJ#&8Bp2SI%Zhb?Je=D0bCGpt{v`66Gag`6W#u-i0mgH@j2?e1YgqJ3^#yAliWF-F"
    b"sa2J6a!)n~=owR)6g4XDh7mS^Ek&zxS#7a!oFvaNy0g2A!iRTetg#$g90fKAmI^rTGdu29I<Nl`$bD%?<5bSV5T~7I5%4J6pm1|$NRw~f9pUlh!mKP!>6@{kY5&-;h?B5=^o<NrK>oKh%2Fks=s<3Jy%0%omMYVPD=#%q<$zjHCbK(A9yXnczbIdHbiFk)!GNmk+rSvXBSRFevjgSw@GD(W#f|O9GyElmjc=Tz9g+5=ykO>3_rTZ=S}|V_yBM2*=C2FEhBI&Cc~iT8I#t~L3YFPBp*h?OwcE8dav&*JVQ1EEhZhl`)DV&B$JmQ6R@)tX)BD`~^548MgAW)kK`BQsdAzJ!@HuL%eyW;O_nbD|w+4#jGQXL~Ca8?xx3BHwOeR0wWe6$NaLuL5A%S<)5Hur4lb@y5$ITu$"
    b"m@XNV%IOLP!)~k8cW}HBtGE~!D&kwWz6f?w1!0ui7!>!&dN4LjB$lj*;KWYGB~`)<00!e^|LljtU8<E+5@pY+d780R{ClhaR0MPn@nhcv^d(@HYNqYY|G4jHh1{}`6sx3^2d~2hE8nY+(1U(Ihomh3{k^eQp;)dBzcjA*vhYxb66r%lN^X*&(c<r`p%G+Ob0WT61uQ(W2;AQ3Y!<mah0@%^^YxccQ}XDGrWRAJM5Sn_;I2dVrM?*oAJoO$9a(^9C`JaS*NM~ge1Nu>(H6chh?Ee=XJ3|jVyk8GoqC!Q1laujSZM`ZYbFqQZE7~4K&tw71Z#*HXUsZV_BPEH*rQv;*_i9u(s$GTWjM}T9c~Til;uQH9a*^rKe^a?e@eBucY+cE<klE0J#8dJC3NVLlgqA=cn*F3-u_9&"
    b"nonYX1F$i41qIDl=Ne(<J<F^k_mi(w#;l_zI+rGkS1EoXhW!pR&Q&ZV_8617)nXCy$ba?tP#vv2$%}TlGUsdijv{%%b|R3AswS@i8h&}0sfIG%<?m-{@g8WM0Ng&mt}RY(^B;-IV2EhRD>$23CQ`lppK=vUiAS!yb!WSEpjP9$hILe`AZ~WR_YZ~x8>-Cuc@@0%8-|pDhk-&ZWYLO%8w}HyMH^@L@beS8RO6^l3-6zxie_V_GfW3@8TnHD8fV48`48{HtPyMw^NMJmA&cGF4%deh2a$mDTaW(u@}M5}M1hAx3K#T+yjt&yMrL<u86k?Kewg)&cG>`Z3__JSzTE0EL|r~lDYasOj&|QsMBWEfP7ZU}H09E5WTB_vxDMK)8cwuoS-}sYS?9uag<42}QID6Iav#j%e(brG"
    b"NCi4Nr7eAfj2eib%s)e34(;}FAPs<yG1XG0o7%D1hqm|8T$02znXaO^>s=U*$B>)}ePmD*@ZDZh)-Dw>a}#0QxR@;<)2+m7tk!J0gIR>#%b}pRqjGo?dJ^RwX=gLzy5wB003C<7?EOY9QPE8<jmTxp!5~srvD*k3R%b^<uX=>uKHrL@jl*s7<DD(6rgnw+MOM5_RPTW=_O2k`289=M8_mJQJI1dms3Ho5KKdV*fGs)f)c_WDd>k@hq(_a(xQz$fKnNY<T{(S$+sPkY<{D|$aPuR}A&1^wL8@IWk^%*Bmv4X@3?otC5g0ca7wkA-k}LdUU^{X%Z~4BTW4rWnc#WM_F3$*xnC1|}GyL**c|{g!J+cRB5SNE$?YFt~cx9MteZJ9##)<AJG;99d%NL*UsE{i_sb#UKP3%O^"
    b"F8MOds=aWs({hhgd(H?~f_bcn)P!mf$FZOgK9VHwZ~hi4x#(oqQg)fJ4bB<z^KxR?%HGfP4BDN;v`5ndSrXmIMqT34fPUA+L=2YrW;=+aK7zwlM+>HY=4z1VVv`yin!?`m8e$aXwV(>l)RP<KRN44wrG(XhR+yqUfzjRA_F}-LGOY-TWi1Z9HF7J}!>^^<3a*uY;^+1&kZv*M!5B38hjJ%nH_>Em7Ac&9gT~!VCI<5%7GS$H=#;)?MNh>@8HN4rEXCVk!nGdOF!OuTq2B!WPnx;{%8J?y8juUqEPH`6q~jE9ucDcg#?WhMIk0V`!l*A~PaSR320Owi<d(t7mvoXRt-1!Kj@(4<y|E;*c}f2t@?J!oARwcJ`;WT5`DXuckG4<}*5=gJ|8PJTjg@qNlbXMR(moPqIPnwo"
    b">In_>RV3>wtP|QO7YwXV7CqYJGj5RqA_pc?>%#ViYzlFgjrecuzH@NpLCakUwv9V@jh-G^vM(^tJ#(2jLS7yt*SAo&>TsV|t>?jt`9ON0*kSzFPEj6`Kfwks6={VQWDMq$0eidjEWZqtT{xZGlDdWC`VnN+7>&}pRCCEtr*Kq;ur^Z)kUgN|@Zc?sKE?H-Y$1a(9y|D4u+o#KVJmjwRDDnBa^>*gTT#BLo5&Nz`v2XVE=t!tELzQ~c)l?`XDip`F|A>psC9yN#f_eH93FtqRWQY!PyFY@cJ`9ES`<ky;u*G3yn2FsLsNw9%=@VV*isGDuYGuif{nGfY}BMjV1g=5!zm9)1B(?o$Zto52@%YQw+S3w-rz3;koWPIRB{{9{a%g`(B8}!7C-m7P&5{bewY)B`q9M)#;lW%"
    b"dgo04(Vc*jFsR|!#az*K02REMK|nDWp~tnA_#<%h8`K+j8j+|mAfXm#`)C3S;27%ldYKRpz=^eVjKOBqepoosXpjO8n|Q9Zt@-^kB(nWz2`bsEJy4BWs`ldi!g}N2@zcQ6v9{hpvzzy^feNS)FL}0TT@wvkF&z&aZ!}muGcY&8VYzF46wdm+>CV|Bw4efP`WKUdR->nK5UPDK+K(pe=_rmXda#2Sgry7<xjb)f#gedL{sSmin2oo3zf50G6ld~MG+Cd7CH`aA*^@82<OUi1S+L<~c))D)jw~zntiKz5a+d)=DrTIA;oSmwJCFM+O>wVT$r?Air~MbEt)q4+%71TM{>FDZk^e12e!iZl1NJ5cIgdjYn4K*Vwh$AQLDr;pc7XDLdA{W%+GpJ8$_sHXIWgxmf-Hg-79@ib"
    b"YT<+g$hNh*3EEt1`iG`imYSQPAeuS};u^VP#AL;`10XYSBLeb_BL;ir<2p0V3NK78bSpOwv5VVNhz&b5>2%!c=Y3lQ6ayBD@bfn{oz&1^GrE0k$UFfj<SGwZz}Z4x98SstCG1^#i88c$XUDGe4csEEa535ojrDrox%)K?=Qu`1N4~T>`{3u%cH!18kkbJI2Fk#&p!zul|6B=wi*El;+Z(`G-1#R1x*^e)(Asg=9_JIA>0Hx9Uw`<*jP3ilY|Nly%;TL?Bqs!?N{zmEsETsbP@UaW{|nUrV7-XLlF(3taC#3~9OvutwRLfwD=d`?sAe=Py8wo4)8PKMzwN~~;Ayqo_$cMPzvfVJQ=#@H^{C+_*n-uVok3E}gRnYc5yv-yxB+>jEA%+a*8<><h_A+^PiqjptwE<@L^o?u"
    b"u_`Y&Dimh`A2=@SNU*syf1h6~mpkoUgZcp5`%8e!4dW8AU*iO3Fa(Xc=7|M#zQA0;M>R+2TD5j@#&YycAl^EO6KUZDwi(}LG`=mh|1Jr;e>l&{55+GrCr19Xx8-%{D~HgNS1w@2Q2lgtcl~pC@f7vKH)AdCCK=36wi#Gss4=^*4F#8*eM#7Bq&tyFqdxK@I_{!Fs-Yb+6v}7xZ3WHz0i0BmV~0v9*ili{?^9hf#tFM^v>|0=t)<tv{d2UDqFQf_l3Nf=8nC-c@S@w;WMQ!{+@4v<-9nB7mrk+Nc_BPIEvMO6eh(AC%OU7wRhc6!s6w%nKQ}mX!aZ@0K187%S3JyLF8YjZ;Uyylgib6INftx>E^<N~G%}YjC8hDfS~Y~~$+8<B#2WSC7Qf-J9vVXUagkDz!;hQ8PLWQ*"
    b"_f>ob*>=8)2uup=Cyny8`D;MoFDOK=&HP8|9fZxQ0i=Ej{u$ENaO|;sV`xSkx+nOwST*J4!`seLRMkr1NDMSY2I;;~bLPyzDKqcIh4*PY!G6q)<3ZMb@*3o|&NT&-y@`<fjN=kJ`p4F^NButw9@?+E%AoTGImeOQI&E1w)c=w{y(BS2*+!<M(QJUp1iu}K2$?Zy#_F6A49$k^ur6V({Azl)SRWp2Q5LXStbt#`c0rUChq??0VN#1GAk35=*~eBE)*D+St&(BooZ(;Ib-K(sFg{w$a2Zkcw@;e!i(m7+_aV?921joBRf88&8*!f~Sz+Sz3nGhx9owt8cCier=+Lq2Z&2CBo$3rMfk@6&EP@a9#3m}@MHkgxk{IRp0H#(>89$mDj2mthKM>T`0xRg4WJ#yAm5Tu`8QxWk"
    b"x&nXpG{OqNF*7}*F6r&GSpONN`{fAmWFVLGNfcVGUW?fi_32f3cI_rg{a*`>K~1&^jnU?|LDZX@o%~z>MCMk3)?0lOsLtW=vJ6(=?wHa=e}40g$&&jN{?~@|V*_0!DYK5WXaLlJKVKG%pTC4A#9Fq98C`o2YG1YBusA5isFL3e<GfUsmY$fhGw`e8nRmvC$KXl?Eh>LGnKLz7hg~7;@zZd3!3{1;j(Rj*toNFKS`pz5|Hr^dg)aoec`7{KOz=ao<72-NHR_@7`a|%rGUj^_6taTa+^`Frp$u@|UaxQH&d0xP9=+I<mM5s0oc3clfeAf(KM;NVN&Pm=u&1d3Y@y(LBtN@?A#zT289Dm^`Wz4$pozhMQ8e>HAfwkW5Sat^ZSFTyu^h7eEn8npQw)1#{U)l0MlAq`IP><+"
    b"Sy<4<HoR}klyrY}ADMK~|BsspdPD@)<K8e121t&n-`FG)5}e|}d)M3SRhTOigE8C~UEEg5hS-*XdZVQ50E5^l6D0XZA8Q#H5%*1kF9^Wkx_s2*<b)9L&2K>TxBVksZ%K!cU9o}}b=WAnalSi*XB~?h=Oa`gG&jm5G4O-%hJ)!iMfyus5vZ#;2s9Mu$fSN3i~LUpqZ|fMzkQh9c|JNg??0GI_Sq@iW-JCSiVv$3E>wqmE8|PmU{^YaiA1olnDn`d3z=<@bOr5*ecYKj!d^>~*)Ec(gltW&)Y^2oy^SS7%x|z&Em77#{4pZ!rRI8(VoREKz*{BIQD{_!3ZMZxK5dTOkaPA$euldwb!mD+w8K}zlP*GF0%i@T!UlFnuf4yc+$t)%+O?#lp9d_&p1f?S7^yZ6b@L%&qnTcm"
    b"(x$Am>Tan~`c|P9N%EP1M$nT+AOh`x!?_P7ZdT!pVBQx$x*}?;L+dy_C?Im`J1(C)O<C+Kw5NJCOiSsGFc{Gd5X@YBo0}zLs61&%!^hI&_y{Q$U|E}wwHcaiQaRxmS?)WmKoAq5nDn8imW}+C$F7WbB@DTsA$A7W;G`@9yiA$jC=(J?_5>>(+C>h`5k_g=$|0<x)K7tN!>rl=Nt&#mx?YllOyl_?6{g+MHb4u0084l98Sx0xD1qJs?W?+%xpl8`upDl+8V^p<1^SMRGF8%Ldu07X%<jxey$jRavNd|!?X0qrt`VP!wVz06guwKC(q2ClR)xjP-R+AYM8PP+IWB!2XTAuJQ&9AI&;K?vc%Cxvi(oLc3WNn3*`jsrHGr^z)e$$w+Pg>?%52fnbhUzxwVOaWs+vQnQ4jzY"
    b"#oPLBxIEA<1aU6x)UWXK3{<pOI+dlEH?<ZLHW42=!$=v~g?`wF(HiyvU>z=y4&(kaW!LV}Mj^*7ri*(R)SIi3gPS&Zd{UpkEzb2W)3S11b<N%GNH}5it=9;=HF9|-4FnuwLP=OI!)B0c*oL=k=Tq+C!Hi%igJkRNi~Pd137COL$oYJkxqKfXvGo<w<3t?(dUBB?ckC7cKdanKCvUUi%6H4xQ6S>)Jb*mvwA3lVDHZbX<PSs55rNd=hCv&PWcj+yK}s#1x7)rirFh@2UDz>`%Ujd7z{YXKdqC7Q&42Z0k``5Gj9FHRLnZ}&=EUNcOL(~xAg*8n#}w%B8M6v@wV_Y5lW9@+23^8m$?Yim(0#6akCxVJ$UEAy!>4%%5VW7uc|RKv<vlLqB7bp}z@ls-*l4(KAa~q#I_8uO"
    b"9$|c(a&_v9)29xsQU4AYf3W%))>UXx3FdW*U=3lT;G=WBQMzjhn>;X<&nr~gn`o}9qFS#@cCYp^EwwCQ2+`&QAUsShv&@MaXf2$41`eJ%yp{^kw(d7D%G$q(jY@HFc>K>D_tTlqzzpF5T)~!3!)`2>`t*_;eDg(((Dcw7YQU+zBBE0D4x5I42ZrKiFy*(#$(Z|Yrxn7jvnjJGoR@{GAc5P&=$P6mOYlupZpt*BwR7gpTK$cc2vh`fgf~Igx!X2Hgr)3r0V>X67rxp#Z*@gIb9&8WSeVv6*kD$Gz^C@U&Er`I%@#j8nt)6tGwP=&6n#kXw2OXZabeWliWdco10Jt;+nsPkpS73sv*GVP6Q5Yu(mygI@WqDAM&kA-lmJZ>ixx(lAfT-tn#(KOtq5QR$#CaRf|7S5v0p~o"
    b"96*4CgZ^!0!lVK1qgYMegb!tT_&7n56?HngkS`BayLGcngSFV!uoUlAHZO`6EOl_dk&FfwpiSrwhw%nZJ~^`rtW)&AhFN7>PTcUcp5|RnPEAP~Xs|K550aR+e)K<>=6fzIHP$zrWB}DrPB^}3Yu?++qvmJ{lSKpQ<`wWgyttJze#rc~8`h~F$We}ACxw<5FYrZQ*3I*wo>i*c@k}&=Gw;|_K(Gga9M7@I4QP=s|8!jvvD{fWzUDTn(>G?QCVW>Xxa$$@J@<-t|8#nqP^cFv4wj4_A(d+w)e8k7o{NNm(5v^q1S+-)HL(9EOLyD|{~j3<KRYMX2Gi9Ga@?f5hy5AIn?q!r`5jiNc)&)nJt{K%H;Alt0hL>k(V<t$+FZSydFGr{0z}9qJbWu$tk4p;Q#9!!udi#Ftt{|i"
    b"|9j@?n|qqEc)TGV<e!YsuBFte2HII#zDqbnFi;*Sw$IDtxejhNoG$2T?E<c!nrcQ0Rn5JM-Zr~eAl~~IC+g#0dsN*Y$m2>rjv=mPIE#;iE<`6%{In<!Rx@#XD9&5hnuclw55RErKrnb^$NAuKThg|Z_+#H++%ef6c?{IM^J^l5KN;rN{@?$ZvShQ4TO}w`>1xy}a#)rJj1j>X*==sXxyI;E6*LeHKAl;0w0dg_Ed*Xwd+4YUjbeqA&@aQc58<UhR*!}%q0rWbJ+DW5_H@skDlD5=<BU#V9GhE?l-{!j#pO761XNhTk_rz!^{UI)retl#{QsLx_s4{YHQy3Azf61;O;p;c&G=S^6yMw4M>}ANPi<f2ij4@m5&joz0u#(zAn@qk$?=;X+rq-vgMrhkT1?t!y3_X%i2|MN"
    b"9Jc^i<Uw?V#2B?o(r5vzgTA38oDeRjKsMtvLx0j8>GfA65%zUMsdNul-S<ZtOn|7H8QU_Qr1(F6mzv1~-1MwXMQr!Sl=Vv<1vj9SrhFbxYd<1^2XJ-wMH!F2jK;0om*0gFW75&1J;Kp{jle+vL~IyO`&Y)%rAtEChw43m!6{Vrqg^9SwpZ`sGu)un)|j6a@ldODlyqA<HMVgMpE@(rI*}zGq4PYrm)9sIPS24zU*H(wrg&a>5_h%*%|Sg!H^~nf*ze7~7u0sc=c}fSVcLs=WR}of&Dppaqp3uK47rSrPCiIl`E91Nf0R#harAD6h4wyLXv1Tg=0((cJ=wR>lN`C1Ratz2P9fCd#=?LlouHr0tzpYsnQ$+rv?h%<E9g*bngkvvwhm7>HS!^wdCpuW()Jco0xpzdUtW)V"
    b"MoBty>v(6^RNpR;YlS4N$e@Ddlh6cL{rCfAW5laR4%xB@mh0o46dMGOUQlmnzz<+Q?Iisqd>51E(~2o_%V`ChDa$)4H6g*bTa<;}>vrj~X);J+eA>PTN67sW2_YjR-yYl<E8j>Cu%GAu;;-kBL?Th)m;CG23ojT2Aypdd$r<3La;1wEA~KaFTTA!YEDW{B4e13DQTF1gA+X^mUJ61a<hS5zfKVcDMkyit+m~8~!Mv=Fzo#tEL4Zd88qVzPOJgR6=cvixw;lM5WQG-8@E-A!Jj;pIMmrFp$sOM<=NkMfXV9RH8&o==JMzvN03~@1cC*iHpx!B(5byF0tx`k@r}WGoH)?xW!@RBQKqROI;p2P{Vf~CI<|<189rct0#j_fPRt?~3MuRiGzCD&AJL+`KyrX5Jo=V!cf87N_"
    b"jaipjs59-Zotm1~7z(*-S*9;BWv)>x!p#Rejv9hFkz^Rb1zj!-u<rM@0QRCE4Ov)s-Eac`qwTA~cZC>?S|9|a$Lc%O<HKT|5_bRQ$E_z#$ATPz0$iJzZ9+mWX(XJtU5X1V#8olc;WsOg7mRjy?j};<1-1?MJoM{OtgT@8Y;qU|ebZ>333!IWiZq-hCXau{yir@)vA>z*e6cAVO^#PBv6>@w*HrPaw)$gaeoMKtby_AC5Fuz$A`R=L2tXUeCajebwyvT*C7Y&|O^3FX-uzrtK1#5ONpZo$A}?N(Wq-mtGWU#q&T&SZszg)CUuiXA0>2@50&9-WH<9qJQw}Q*68*Sng|bsjy~VRnsKCZph2G3KiROmwCdbgo+HpF^-IgwsSE`eaxvrG(8)+8iMMoWqN-^`m);B7aiYPTA"
    b"5WTcWk(~q*Vdb!jbGjs$uIM#$`k>}kgk}HP)lo$W2(9%oYYEtcbPzF5K8~ZvtvXR2MkYG^6?6kb0$$7rso@#UfFR)y;ViyBO-3!~L(mNW2S3Dh7?8WwaiAka_rqroYM!6O=#8Wg#9QD7it4IZuC1N*E4c@#2Dn6I$vlYa^IT2x+0`&YgwQaE7tk53)A^v4Xen73Qr-v;i=|A^hoq6I<pEuDuBXzwvjm3n@OxO_q^FRo4XHI!Us|qM#VD2#pdlDI>Vq<5r7wu;YWS<OE6od#;PmNt<KcVX5oDqj@i#{Ww`_FWdMZ)jB;brfo@*x-R0>M|X$VqNZ9zU<+!e7que)=%N_*KdN><g`2V9D(QWXind~ENE-5rTTnBYsS;l6C>&(T8!<x(UelxVeAdvlT=D@A(!(hnb|bqIGs"
    b"WAnI4kA#7liJgrT^2GmmygK3AN?E>jSA^>BvvRuhZt1gktlw@y;b7Ctujgm{l<^i<`aDwy{R@qr18lJ&0KET5F+h_poQhrfe`Q8nEML<we2|#%QD}cl{V<@t)UU%VQ;fawT}ND2(KLAPGvpyyE@Tby`B~cDpQvnOAqhqj_;g+d)NcC1bwNXN$KI1iNV%`A2CPGn0>`#2xE;wjhH29d{G<WMHl;;OxYpl)o5$mY$_$Ti@;uR%e;7gyZX~n-e!?!aw$lj;6{{p`X-yd%;`)7qgmTK`0UEISPCfey7O~_cp`4N5ro7B`WC;ScG}j$+dG&x?lK>PA9eW>jb1r%|umW=I>f8&DmE*+H6P>%068}zarc-}FLJ+r<(Kbwt3gHu3wL0kJnV!6F0p0O0Sah)ciU_%f#-487z2-rQ"
    b"<OU}azJN7SZ<zC@sK{0B{3?@|iAi5kWsS~y?UayX=g9(>p5KDn5uD-YK{j&Lf_XuY<_21jxj2;D^0V#3Ya1EO0LA7aHPCD0a!4)M960O^zXq>}+XZYevbvcL`Dl)ry~=dnm>9eh;<y}!G@Z?{Ls#T4{Xn#_>l?|O%wIdIvr-PAgruwjj4I|i6#A7uo?k=o)I1zU5uXY^d{K<~M2aTogmMHsSBb&47)x2YG|(b1a<z2A2S`K6!c~Ma5PpPC87UIw_6TaJh>cX%=;C;H*D}N^65g`WM!0#5zm;!&CgDCby{Qdw9%Jd=7nk476u<l5*ijj-AE`4(dx}cquMu^r%C@7<a>5tC%i!fk4chA+O1?OBYUV_oJZ&80E;d<D5oB*8u0Q;wFE=3Z%pjZd5E|E3ev%y=$&$qKN-B^Z"
    b"WH2cF=ks}8sciZKhgU)3T~;=qJg`5Z(~yFEuQhWgL2>l>&>Z44?`wf)zMCOt(T5Hk_S%-2Yaj8S9pgd=tc%&LZ#HD~Rn4m4*ocyagp9uDpt~+$0J6h3T9+X_b0bX3)R@mFsyO&Ej5aV;LC0EP6dCT|6b-6~f?uqRmQStxoLI#J!C0swNgP%g!A}JTl7L1SMQ@XtmX|Z|bfj<k1T$nOi4?2zMBS^ajGWAIU^NzE97vwm;f72JmUs;ixxFe^?YBG^0WQZE(d2=5ZteNuN|$`LNT+X`%lz9;&AG)v2lResqH7uL*)0IN?6ssT2P65TKqx&Iv6FEvNx|h_kj}d*<Ot2$RXanm6I_UqDN$?o`Cslj{Yl0nxW~{1^l{U~DCED#kFQ6e?0{>I%~$eVHoeB&ffi0EB7G-?917Z&"
    b"nirG|I27Z*{elzWs%>q3?|5J`|Emb-p*)~-xYa_qmUsKl-k>$N!}yk2FKta@V<RpCH*W+BkuH(U;8hi#TG1NJF1MlN6c|72V?plznunMk#mG67f8qdPgP-~<<NPZ?9`s_*reeVkM&uTUxdC<CO78K7M#f=4*ik#@si&=|m<pH=5OVy^sF14!e_U0qkEY0KIE)L0qohOUMO`Pi6(J&as>%YR!5k#Py#>8MftsXHR2IRCyAgH#<z=3Y#D6hV-LEsTn^^<3S<TtVRtJAt{GY!AF#2!N^w^{zknYsLdtQk(2J(7gffp1gm<F`-Ggp?T7dGcMRy&(5Ci;~#hz94!?bd~5APiKH6-Dux;WgAl*Soh|i@7HR*Aqm^J^nVtt`8mI!KC{&+;LV1%g+s_JDiL!d&LT5-CND8MGa<k"
    b"TE~Z=Ql;NZU|nK1S};{jb#7G2lTyt4PN=QTUW1*-t9t<SL69bN=(@Xb(j-&%Qal$H)_h!vDded>6ew+z%;i-i<{@uJ;p|hG=pVZ<M8iec*_|slQ06Zf<L=bZ(RWuA#I00AMWs*!G?eDRee)XpBY>BPlz|;(+cKpIqHJnW)xASGC}DJW*k}Xr8-s5gwx#K6kWmoE;-RhSk6*K>u+5l@b5N;TSY3kmUit4o;NAH<aix|OtwpiHAbi-m2m)3E{d~XP0~c&hi^6ylp)=lFRM7%ijRa#rDv3qglr5o-WfwvMbj}=6c`ET=sAS=aNM6G)gGc=>A$w@`2UAmx?jgUoPJ@Gvf}Pr*kxd)3*mZJ7sHkT|1l8gKQM=%xxamVfy994)H0@x6-gWKE27q<r&%bp}L2&29s3V|mv0zcx"
    b"<dFrKMWM@pEWshA_G-x0&U;qp)4y&-Lx8+ZDX(_;NoY5OoB|}@@qF}wdIrIId4V~|Ne{LsG`p#D(=w{8aD25PYl{J9>c=O=*&0>hH%A|#cQ$l(OrK0Em6q^gU!4xrPsyaFp6N#c5rr54FR({J3lqBE-OhoxH|<Yima(^CJ2D@#%@Wj=uj2fVCs??!PkJ}zF&BUFx2wRzN7muiTaR;2p{`Y{mc*NhZNk0={#%53x+)$C|4+_eVvK25px^636JWpSs=O5H&!9S@#OwL9KvZG!$rA}HYZg;ZZ!@<S{2Xwz7Am%+-ilvIZxv6<fx&8$mwYrS%%qYtqV`*M-Z}tG9Ke&^Mn^9z)=q1}7H#oTDjeLPmt2#kVDRrYmN%<&Dk}FK5v2AFZ|^d!VAZz3vtzVOQBjir_fi4(wERyf"
    b"%TjqV?=*7xWC9dzq3De|LrQM!RM33-W6Z~FjLSHr6Ibq6R8NX6j!mULn$YzoNbjzY-qa)~<tq1G+6<WZiuHV?bot(nM(j`CKT6Cp>L-b(o8{yCJH@;gEiqGvn3<F^3RVHLp3mQ1mjSzRh7T~l=hQfdVR*q3ig6T|`Ejto2bFL{-&3hl{)7cp;yj`#t`()JJAfc_wCxmI<zQOYMzP?|MW5|z$E`WW5!7SF0XwZY;$!LwCJK?x+rkIQGP6H0!gjuRZ;|}O=(IK1;|s+vd{6<kEWL&Ym2=%1F;sH+Gfm!nq?^@klF@^@0P*2ax!wS+aEE7q&$qLKAce+08s!h?k@mUB<VwG{*esF#xa-b#u<mbM-DgdJAN3`cwPtRu#4Cvr@*8Uy|0QLMIa8}1;<m~xawp+1Wi(CMznZ#6"
    b"^js!bKI2O*U*4Vn)lfdipQxEL(1Q%ld*ebiH(kpv<7JrwWq=G?3T2p}LHnyh5rd$pv-4?hn}pindE%&_7bBCW4VtM*RdktpwQw*@<DM!AY)nzM_cLM5XO@J*pKcoFTZ^T+%sEf{-bX!^h#_O%{R<3;$FhYq_24bCnM2s965=!`?XFrcsI+EA+<^A3J45wz$^feLq16)ZHX0o?S;_%h_6EVlZrdQ~<$1X*j(uyBvDiLp&>k2hVy6Dq#Q^-b-t<XG`lJ0%(pIx~?%1|FI{-p&yn;*2_4K9Y16>eee<w~uz5Q&wLD&YZoX4ZT6U%lMu@NcQ-J-Zf*}G-R#O-VI2;Q(HUNtOb8gkMWa|&N|1oQ^4-zIEs#Jc-6$@Iw{P=?A-npE4}Ge=p4%7IFk-_&1Htf=ACD+MI3I{{&P"
    b"C2dbX&Rnf~p%E4)V{J{*cyWs3DezZtT($!FJ-Z3JHe|vAI^@0i#S|aYFnVrI?Iw}tNOZ-eW~xVaSfLiqoW-9*)3c45l}U7=oJ7cL*y1HoN)Xj<+jRYtm_nN{e{kX?%hl~WZm>R{AOidY#B{NK(wLhQ9YE?yB8A;-au!=h3?j<9>R44r=qW^lX?2A6D=P<UK3JD0-5~+ka>3u~8Om_Xl}G7Y3~O~#*0BQSF<yP8H?dZ>UYU>oPrm~w3lSpO>WmmR*^%}^j;MAaDo+2Pi5@$|@KFmnxLkzdZo-;!yLUk0DgP2OOaUi)*Xk+1SP*7&2O1m0Ik#@>RW3a~LnD8xEA{<0i991c=!z>DmwJ*ujA+5cZGJkMKZM?Vr_uo((h$c;mtPEs72i#a9VM><2+RCv=4h!Q!~BhR`XGWm"
    b"1QR%gru3VCZ(f^1+DB=Xj(Q)mpUT7^H@x=s|HWtK7_{Pq-A4!%1hO}QBE;6he`6ZWftkatu-&BIkaxEWZRNor(2@ghxbs=DCaj;eELuH#3rEwf2l4BRptEYv1oc6;C?jl-(CJm=5(-GPJ+c0M>ie>O6;iM{&J*uIw4}L)Ah>1g<bJ2PP`<lvmj#_LB4E&ZS`)Nk94#x17Yw#-mF{L_(<PHQ(aaTn@P^+Jssj=FAX6%nUYB8U@(uJ$G+LhQ$<<t(Bc5C1kM7c)Y^EUVm|9v0SYBCSo0>{6=Ja<o$t!~FWyZro(3tjAF5okFp)5(Dc3P6BGN0mdE*6^<$j<fe@xk{brfwwLfBIdZ=qETLg20>lD<n(YUw&hQ(p}te<Cm#67}x?n*iXU8Bi$k|gY3L-Oo8$FOQl!eyH}=^"
    b"r`Kl(A0wUQ3n@1{7anJc<0lXS<Gnj0^sdg|=;mK1!v42ilFRl6*8?*;MAlyD3}g42IA65b>p|JzO)z989Fujvg3>=LTl2uFCFV$4p{0^yS)X@AMJ$gjCXqh0qBNn%o{#iJ6V8R?d}~^X(kk&odR=RCkV-%$6ks1Bc`uBga#v9F=@Id?;>tInXyft>+y^rs1bp6^>fSthbsGlw`%&FBQGItfH`RkGFrr-<L36@LKQeb19Dqqm8iALltv@=iX?Rr9_o@FU%iCXREc+%Pss+y5+ybXE3WG=YIJBkQ>~)I<GKAa7XUm5PtS|)(F3u!B#%fu(2#C+V>SlE0u*5h7h5j2_Xg{jGJXdX#l?=&%0f1`al0~B&-uQ9SX{~{lVe&n7!!G3wB%%;Qh0)E3wS>aC?|;Ck#_Wu<?p}d+"
    b"rsO&e?n+PsQDU8l{}w5JZd#RJr0c|&;C64j@6DU-GZfeB!Zotj(W9W*O&cd}Q&w{sp)QU}0*n}=eN7T#*VGU9iZ1mS1OYE{kd?PFj%%>JV^HeYne{7&F(o{n0~317PXBaXV&0UeluGAn#JTM@Sqn&PbSU6Y0el!OOq^)ifoDjPZ$^U=f51+nVO(IOuyC{!paxaINCoVywhKlOfUYlHjgO4mVlR2tPu;VsrhI?;MQm4vcX`!vp)g!rxhV6J2S!n~!Lz{mo*v)-hwMTOFd86|x)8E87~y4u0-);#a^JUtXkE7k>Ox1C9i_6T!nzVdE@KVD^HOwV#(F@m7QB7Ck`3k#VF75_uq)1O9MQEAGTs2EQqY&h(es<9&qN7|WDN2hc)+wyiQ1dHzp!c4wfyy#1hLBq@w9#qfyh<f"
    b"k;xaTH<Hj|=U|-on*C5vU8mo`&Hbb?RwrA?G3}n#jSa?7fQ$q+g#tw&c@H=>9*VDPn#y^Dbc(Nr?*c}N-bm4Nh2pXyI<Ci;jQ!$@G-%El$g~*H7Yy{Z;aN8rm%8GeXQGpc#gRr%uFVX|^!k-nqoZK+{z{<0k#G1tr>_Xhz2OHg#cSu;@;pQI*0XGG4r8*EBqMmv7%!NrK#^74jcAXOEkR-vf0?oojS3Hgkr;<VFFtWZ)V=0{q#bzFH`+PGMu5uvPx}-0Kgb194ALEfnbfYR(u)cS;qcuF7c*!HIMRlU32v{F(pmfKMUY^}B1t}A{!a#_ol5-Kk9sBlj){0HbfaR8qJxNKEE??16xO3zF-tcZ)3I4FE_QFl&^H^|t$((I+&w$jD84q>TQN-vk}HHgAI$kDHo5TPVNEu#"
    b"m>bEw4KfCp$~nZx_0Kyzv+;w~2;b&RC6hy6W(gB<nbzEvva`6BOp8SqYPm~ojo++nRKdFY*cghGi-7O$Pwk_iAtN7%AmK%Vp^!kj7Ys!gfC*iaJeH21tkdKQpx$IQ+fal0(4y6=RZ|%(3Wgfn%VM)VXqLZysWiEH-Qy*VPB9=r_wOT0;`%s-`ChUC?jnC@E|@Fmhq5JGd_dMuz!=4+rtijNR8-W4adL!NADwCT`?8aQ@!F94ywDK?oT#6ouC9eC;)a{q5Wjahs^n^(lzHJm4NmiZJ@=k5b~)7_&GwvY-*>0L0h!bff`PpTxj<w;RA*$N_%)^!pWLj0Y1I}V!7u+L0Z$b=cT%4|1L%F+q8+qL^HZmn`2UNL$Iv~GbYqQ(JpEA9gWVA5vKu<s=7Q|iK+Gv&6Ucf*>LC!2"
    b"v$gP&wrQh=R1kPPT@#&!dbhwY((~yKd<*`~*FJ7=JuZpNTgiQc&8|pIl{6=t(hI}N{6MUb>5~evJi5DuuGeo+g}r+}=$ZN;wTYMdoP~#rr`S%UOBF)DV?)?wiu$wS%mD6}4;&zfngFf-ct|eHVvbl0#f#%#UjA<spwwJkKIO_X#s<?w)$~9>DXuQRS&Avt_=4n-jN(w8jL%s&>#+SYAtrfm>s)Lo@`tk5qzb>w8;yw>0~^N#3X7jR3<CNfERf6ua>Y2M1y5iuFl`FdIBWp@ogMcDyX^Y+Ojji<5ZFbY5u6vhzdU;bW;Jr2g&YRf4D9dl0-SNDGB|UPGEDLve5~Fmkj<liA#uSAV@Y#-&qG2&j>n_p2Y%EukuZ{xC(jqNZ5y5=dY7|7F{aDe_N0sXBwl5Dc3~zVu1+h)"
    b"kn)4j@A)|O;2N|_cd4eP-!oLCUYNBQ2abXRJpC6Oi|L_9)U2JWAH|fh)}zKb$Af;5lCNesGv74!3|TlM`Q%+pf0Yqro0Ue5QhS+7X=In*rQ`ED=iS@-@iJ_?GS$GwyLEPZ_`_TA8aj`uHgR7_hlod^8s>R8xzthj)-29}(>t_rsW6ABGWhIYEE5wpKi+<##W0SZ9uDjCqTZd=b^pM8g@uy<M57dop=&zVPF$+_z{FLa-<Q~~-#6XIRs*lVkfGj63ZBc-lxk@f)Hn$U$_HZcDi;yEUDd1);1Y<?T`)n|Y3Ye~t|+VW$7phL{-ikFJTCAk>7^c>f@AyroaVN5a^J99hV2t>1WX>-0~g7%yC3TKq7@sAh4xiMm(Hct1GtT+MMk-saydqTgp$7#V9$!~fcl~7%a(-;d1hf}"
    b"q8L-lqh_I;Bb{^sC;*)NWxq5EU)g1Dlt6%3748MkFj!AXi}VSkUP|&A(qVDL;ACE)l^hmdeSTh}Ez3RWTkvkur#R3eooIVx$tdf?_wGD&E;2wOdrUUV$TR_QSQ}1;HK29t|5*J>g%Z$Uc5qoo>ge<_Hk9keGj?F!nR`a+)*&TUml_wa+!yaCXTaOil!?X=k*zNU&)f;gY4jQn^oGngBW8%Ayx68hAwom3=t*gGUxQBN!mQJ@8U!&fkb8$yhN}V5OUqL--8x5Fuwd#RLH)FcxCj|8@`FQ&OAj@WDHW<7x5?TMkumAfN|5L{Xk?$VG%4ga>ao-S=oXOd^6?fK05Cv|)Y}5)>BnQTEzgLy=$W0kuMg7Hr$-1huwQEVj@0$CLYDmU8a4*+O?NP7F}GdlOOk%_@oLP3B{Cux"
    b"Xl6J}-g@pN5HHC4@hL=YyqmDQ`xF|5BjwB+1M2`{%6Vzdai`jDQU3so<%(ovi!kYq5GXZ-0m+U`BBw`%WfE5dBa9g-U8jJ!R3NuYiO1eGU<Og*IZ3S?*zF#T8z3(;SOo3MBV=e(#})MnD()cjt;2z74sm4SQknB~DzYWE8|fKub%9RJ*|Q*?JSAO0_cLdYhe<Q~G`I;ud`^cUp~`iQK^!`#L4*6$U;;7b_8!@Ig_EgwO?a3#yx|K^)gF44y3rsb>_F7y>{urMI0|y63LEL>HakasOciK4p3B#_8+x|yMjX8|;Mt+w%6c<~z=!$7`JL#l@+pQ}l*><^1usQ7^1bMwec;pb$3lEJiK7qe$?xnlW;n&$)#*aX&pszTvgEW9gNBMG|CHRJ72-l%wD#|hF#<r!=9JfNLq6jW"
    b"8hd~XILTM6+<z(mWCHz1Zh)o`;@74rGx=1mtn3Lk*y=I<R1bmQ%;(tgLyU@@;Y|6UK7u^2eA7pKgNdX-nP?PLq+WWR5ASgeJt}j^XH6kDJXSE)#F){S{wgo0evR1a?u2bv%F<EgRdwreXT8U9m^uXal@XxZH+U4C`K@tz?nNG;H;^`>JaT#jf5|=|pnUi3$xvDX`I42O*tnQ5m(THz1_O!~rU)CJg8Ij(4`Tq62S^^jU2}~?jCGy)QR^ih%B7RH;hAYWo0{c4WQc?Ac=#5#r?s9lES0es@kfHwS(+LD@dwQyY1oI0qHT(I#9KynTB)Kd+lYq0>JiANYWJ(@-4BkOMR_7qZF%UG=``L)WqNPVUQVe<3(lcZRK{%Ts{X+b=D@5k+VlX{@8T&hG!9$i8w+yJ3$lTtx^pQj"
    b"&pRdPa;?AhPMt?Z^j{b%7KM)NxEl6Rv|;5{C#u?v_!`hHT|%B#delORszCRO@8(F!M{Sl@#i|GNHdya!F>=y)h=6ghGF=~z^EF;E>Itq(OPpGlIM|{*Xwz!{86{&VGY7CKg@gO@r;3xfrBe0z%DZLL(iLh3F}k`OfF&K3PBX-?Wt&c<`r@MU=u1x^%32vdS4HA~?yuX<Zz`I1w4$iLZ};iCka9B<DDfW$4-ccHR(3LzUkrdihescii6t>8N$Rt3T>pk3-xVuhQaWt7cpz8cd+eu+dra<zd3YB1%vn=&_(bSp@Lc=z8xOeFO@w@3HbK|fY$P9}htf&acG38?Ouk!^b7=G2zV_3$ZfUCLpLGR|!(r!jS1)@cv-@GR#t@Z>cqeEZ{C&UlhbU*j?whYaZabf4t~-9_K4W5R"
    b"QGRV7p5?5A2wL04#>JMUca0zg+)H|uTrHn@@KYp{(2VfGr9F$3>PqJn)p;I5^+#c({K6$l3B^u%I}Fnn0#b%4{3#seJ8~O2SdSn1FM=p^Za3Eu`9v~tY8-{O_iEHtZ1<dCONEv~`5po>TSQZEZecI~iD~-wjHR9Dif`eMIDM+52q+jon=B1m?|(d`3~&hE>Qv!#w@<cqZ-SCN@Kafl6X6e^(ap8ZVfdH;AK(b|tZYFSMDU`dlwWKc$ivdNPB;}F0Z}M=NmNC_Q$o)~25}WLkI%_I`ATP{VRR`LoU{kd@Y^(i!9PPFSP(gy23JcBbD*qr)$kF3LVFc6yeNYn_D3`Og<jfsx**(RWB<pjc)0(q=2zVeC$pyaHTDeDbkcP&nVEWw3Jf;{X|5`jD7@ACU84(p{5<TMK)cfv"
    b"rh6(qvF!=OGWjLm7=Xm(6SUOR0Kk2Nb*X*%p|d&cr=$ng4CkjU=8ufN!suKEzBJ2)Eu*${&BITvTds8F>RC688|IoOdq4usNs6_AgDHRUPe(z;+c~`z?)qNfp3Emb)TU9=>C!(s25K8xt$+l9Qw+0m2p^3e7w%g4DOQ_AI#bE#IvpS!U<28<Mfh~D-)3)V9K@HZK3lwbhri#TT04UIh=t%I9;sX`5vr?|nTDORYkkV?S22NreDX}ptrwMTGqIO!g+#Sv2~J0?0gww;7UTt1DoD^QRQQs4CFXtIs16cHV`vclzAaGgba7sD>Q*o_V|%;!muX+7iL<Q3?LW5Bp&i$|u#A^mTU~sgY1cm0+dMkN{?dLmtk6@{?#L|eLqyYKz-{Duf<opz7q6RwP)+8xZL`R&YN?Xt^JHU1"
    b"QNn%<iwgX0rT(4ZA*lWzTkxwjwXLVsRo&PaCQA=X@l(;)XMB^dR~28>LEuy~+w*qnqAUdbsk7@@En2&n{tJJpqO=L_<m}0Ion*;hgvdb}AmJw)fS9xdioUo)Uah5Ju8d0c3oV@^_8Jdy6PRsGSXh_aE)eZwOwCbz?5uvg{Lvbr&Lw`-hq5HM^hk#sI0k}v(mmyZ_qpD<s(RZy&mcLe5>d6=HS#r6cSNK;wODw68>dl16ZQj{E?79PN(9U!xp+BSByKgG6V$k$4F?yD<56uF3APC7EWumVO!j&+wLdA?n{MvcOd-JY;1k(U^Jk%EHVx-g`>D7{wWXBT&s^_uMk|eu9J~}1Lxr3&d_0?_!lz#tD|7mopP<7_m?E9Nz&VlQ!&lG+AqBxZOPV8?49l0>U1HP!VO+8WhPMWs"
    b"bOjlN)L2(thasGQ218}c15H>E^Gexvp1-%U%FP{Ll6wkKu@>SWCOy^k7LM%_4HIxNj{XKL01d!gO)X?pnk%d%WBeoT;a;luYJ%QmbV57^YEC6ngr7$&^NS8)IMjRO)#o~j?nmYK$Q|@TB(htWt@5imNjd#m$#J*D2V9K5uCTI@O#%T_&WZu55Dc&Z*}YN;8QazZ91?3NDVVF6UQqn0`pA>>eqsLW3O>cv5~k!S$^iBzw*O3srHr4}O6=}8otBw{2ZjXK+O{@v=biDu8kfsw=!mnziDx?tpnQWL`X!yd8$_+2Ive*s(Q*t2Nyw4sr4{!DPHmAp)AWtS7*_T3TevuH;o;gXlfxj0@tpsO{+i60X&u%)@><FGJ?r`lo7#Go3>`+7YWa|5alwEg)FN1?X|EDv0xtFfRNONg"
    b">_NEpI!<k{dwnn97<Lj*&o+2VjlZ)a9;Rlzs(OFa9~$vRp8Yh<->VES3kM3(;?f-}imZe{Qk_sv&CGN}y5jAx0Sa(jx+`%4*St^}&%V<fys4+bQR4@M2Ijd#fn=O*)FH&|i3t&`#L#&Hj;s1AKie=S{bNIpHj@Ba@n9o^7Hc8LL~)Zx$R+gOQaH7`qUkF#2S4KVhbA_6L4YF4U`xN|0Jh;PPWigp61tf1X9zq;MT<^{1aurTg2DP>hgqTlExl?zGWdpmV!$4mXctw_9b2Ef?8mOn+f21d?6%>Q$X?z7wmQX4P4opHX6ADc$D6s#@5GaM;Z^r42MVcf!$q}hJzhK$&yJEl64yhW3?Rn^UtH+NR-xmVTw%ZL9hAU0J5EA}>*WaU1#I=KYXQHac6w9Ebss3vWJDN6Dl}fu"
    b")gv({?Dd%ZSN`Fb0E)PCc>7xX<)pMpsl|+j9GHns(tC*}aWsSMyG9o+q!$Exk8_(4hS_GyEaeN5H`mR+L(7Z-rgnpkQEVd|Ko@-pYR$^y!K2%{;@_*fTh`%4S;*?faHxgqZdYBN>}OMgZ-HM)N1z|eX=WHI#HKDgmop&=bx5%**`mP6>@REoJOLH+R0>h@!b|RAWKyMS?uqIxnvoe>Wvh<15GSIozfWx#>_%~3-zv74EN{yHFIMT7qexLjczwbFu8)l=7N5aa>iE7Wl9@pf>kcPErPw53J!phakkx}7z0tz^%@4SU(3k&nyMTpfpN!?!6uTyQX-c4L*-UfQEWbj7;e_*N?uuMSlTR<LZ)3v~D`%AbBg@6*r~)OQ(X9=1{E5jbc&RCHEGGb2hqV9{`02bmAXz4AqgC94"
    b"xqP#g-b-sxQ@4rUjAvMP_6#6u&3a74GSS;Fg@eeU=w4RStmCrY>D_N$41J@$tckyICHH*d_gz%ZdsR03h2CUkeJwUnBW(T{A$sNUVq-yz5AJI!!3FRO(-6B7!g|EWF`RGPZ&sIu#mh$V)Ne#X9Xhw@c|hPPR+xbx29B~g!lg9f2r+5VUN#V>&B}c6H$G_mIMA)N>W6PIDOT=??fO)eief$WL09Y~WJvkC)~@dZZ0xL;C8Vm0EbV3p(3aYyQu5<;$?;QFy?)<%3*k*u0_xx!xxJ-GfGJrC6`zd`pGe|@D!E*WlZ~-w-m{Z%NjpiHRV*|?N_Oh^RTQYx;WOq<dJD6|HAiz#Pau?`Q!E*Kk%p8x^KBfUaJ1|XM98eAe*Snh(oQhYkJw_NjN-`4<_r2jw?NqHR})`rn_xj("
    b"TG1oMbsd)FK=|)JjU8U>{j%c*s0+(LLBoMycvKiDSrrNs1%e7jk$jH$vCj+5D<$4AlC;l39wPke^p@49<N{<Ln!sAYPu`1<rm(R?Z$y_UNcSNl@BArK1lt|Sxj@YZqRYmKL|6cUWv>ZzjoF0_uElvX<@C1x0_G(dzurj05ApnIun+*DT)$gadvPReofQ?AQ0uRf`&u0Ntc#aOjue;<_OK^`XNbgb#l=n!5ASJz2KF%QMdJoq=UEY>Dm!Yc1Na?2Z;5UZ0}%E62+_-W2GC5E6U!RB$!7y`=kqDHf%@5lMW*gSILB7x`xQ_Cy4P=k<M}yd46()iiJ3P0!`IBZfHLmL+0L+=a_w>g2dV&Svpy-~P;U=I$dZ<8Zjb`p5%;~rf!CBc2uENV^D93Z)+>3umFcOxAYT{3qlbFp"
    b"s!fNS<H@e061-e92a6Ngy2AbrC+{T{l~Cte);C>9m}n+`Nn1T7EzRBU!01Q@u3GS7C?-xY09QT_<?p9Uu@pa50<^Ko#+xen^<{Jpu{&3})9)jC41E;`MrXjdSnf;bddS9bOcl4=14%bm2X0^xhZZh-G16*AWTZOX(rFqzWMhHc7y~9TR&FSRZW7i=09s&6S1tdNp!$T9cmg2n<B2^o#Ea$0&p^I1l{K#V9khM|<>y26eNSYvzV;ov_d1b@h3%dUdFuI4JV&wNebop|^Y`Z6U|)vDB~YsM=@<QAi&P;>w-l(h3)*(VC!pH#DUn)mv%ntPK&bq)g|5F+S9|ha8Xc0AfwC_9RTG|65UHfzhoJ4FQ}{23%y1b<IGxpAUP{aMszK`!w@V%>6q5G(AoO+#wBH5txDV$8?!tuR"
    b"r*o&Ug2qet=s+29*lP{-OY{Dju8MAiY}88gaj_(h!bnE!KQ&DbIj5JT2NajhqrTtst-pw{W09!paLO9}tGVG&wn+EC2PF5qbmy2AU5a(unA+V=yZt7Xz>7Z+4IuShD1Wkb>H!rNBQfeB{xE>W#gauszK-+W{KX;n0&r^IyEw7(P~?kYE#_H<;Xfh<&@?{BkP4nQ?ysKXCG0Ro#N`OeyIwx=5j=QI@D;IK$@9SFHdl5kRf_G9M^6RISw!k2$5q0vnBg<S-z_h$|KpLAaO#)8_ld3#gx&fteOXBX_pIiws8OYUoqT;<w#ls#vPcw?5_RqGKW>L2%N;7Oh#|wMk?~C_x4rj?4BfiWD(h^$Z2EvD-SHy_c1H8n%MaDEc#;?jTG(hh@?B2;j)oFFs(p-~uDh!E<u1cPWr_M5"
    b"otM(<VA_|F-9++EDVB`9^qCV4^K0AMNoPAQI1d3jyGW67oTYzR{?j4nvRik}^&fX-IzC0k9$Ae9^U*(%Ys}SVt=#Tl>%XgZd1*}j&fESEge*@P&UYU&2M-yh-ZI3h6ZqK4JF_Eel{yW#50*q>*JQe{Sf8T8o{d;^H9Nz@dSra)uR;(NG*XprYwch@+#xQRh*b@WsCuL)C!-QKNOI`BD%vnEf_No%B45iH6-4Bm?*V1vTErctDMJsS9uUKIw4=SF(h8<;f58b+zqshM{dDniv!~7P0$DRjZXnV4Ss^JEHPXRLT<Y#eV5(9ehBB*M=Xk=4i1ad2Z={>g6v9!JtFdj?e(8DR|HA#`A2dc;|7L1soL}01=?vYMYLA^jvy4bL*~~Iq?%2iB(uwPKSSB%y3>xwryDyH&pbdze"
    b"#>-hfNT%`I!cSAJVh@gVi4)~RkTUj`1AQ&j0h&zjC$Bbfw+o*2_+!PUiHslhS2_oy>KMdKU_|jxx#(2_|6B_dOLaIcp!EJVr{2+H(cVFaR!vp+sPPdH_e}q6lWfhY2HWOG$26?zxRpBOhRiQ!-K*DNY@v9q{2vPAq{I#Aua(+|<7rlxgZhm_Fj0~%){dD>s%0n_1C4#vqYAnYD$(Wh&}BqeLXfPNdneiG{M34ifr$w-9MRU{inTs%E19YI>R^nm=n6NxAH5?lO7wR~o&a>m$^syYm(=D?^8+N>tyKE9V1T3ReC9GrA*p+F?I*D>FROd>{bL?U6(i;vX2E0Xc9^g6#e!Ly%N$D14(6wU^|eknj|D-v()}2SkQgE2@*@T(jgEA*3M;uDk*rYc(@k3xz|3U&uj?V=c`Vhx"
    b"5LJ*8SF0V`US&=j*9v@fW*RJXcEk~La(kN)nuEp%TeJs2L<u%?%l@49U3GRBg1q;y!MiAJD(|B{Z5((~aR($H1jpnoIqdPMG`>eyJ`B{roLY;ity8PE9yc|Lf&6f#<3aU#E79#0<ZlM$Mjs#o7$UEGDR=P!*z7`b+z7W|Ae8gQMQ%DizudsG&Eb-S!mNvz2%@xc$5*-6!~KOB*~DHNDC&}%PQO^(kW#<cVlmeAa*H||A8G5e3W)E5YNg259Qt)c14#A&cT(eWdlwjgC<h`7Ez1Ewg&1Bbk^SDy+?k0Sy$Bf8CzR$FiZ0hB@7Mh}pxk+W78x7F+ljhtl65euFJYIeW^*Ta$&t^|X}+>D=%4~G%jU{0fWdNGc%hl>)W_(NZg{jImh*oC3LVoCfw47q*vV^a#hC@?0}<aO"
    b"sL+2+SV6pZDRbjTS0hZxsil&^4Yp31AdCXC4ylp0hdBzChaILr2@Z;`#Z%EE?wEbx;#~Z5*5l6fa_v7q<ter(-BgXioO%xAv*wsXjtaXLZhMeLTuBLj^cg*eQGTLe?1vB-%D-%UCJ#9w4EYVZ8Xg$^9%QM6vbuPQ=#kS11jvo6)>=Zr?<RC?2a{r3!>~4}3S>`v;V&;f?V#h*zV2Ul`u?R(;F*|aT)DBd&b#MH*4FVNEV}`b*n!m3`RhvlMz99SicBV|u~GYZv0djLMl$g&c*B3JWt>eaFbqG%8r?yKwZX7DR6hsoV74qT_z)Ed(%;1qu_&768)1=2g|P4vF>Zs%?44M2V`2ziM3n$(b}e=bJ?M&3QO@mI$>3})-K^mShG!Rzk1JQ{t9{o_dz|GMlvMdv(gqH&3Cm6+"
    b"cl7ny3gL?N@ig#cc;Xx_Z4VvCJC5hACksd+67dS22Xf`rUK4Q%0fwVy;)tIYCk0`x{A}$kn3CtWew=_HS|X$TC45oHMt1B-t&My8P7Na6JTLe$J0|Ox8S=&nbCt(&Rdk$Q=(%Ne4z>w*_@H&FyOJMi7(8bVJATj5vh+eW6JPJKD=g-3sC#Wn#n5vNTjlBOroi?v-1SW-Jh56J?G6z_=HYky)oNgF`AGJPf*$*=od@Pfj*h?D&j9s7t@?xP@<5)`0UCcbU03{}{*)yU4aQK-wu1bU&|OBKxLV8qE#*a6Zw*|{**AIbgIN1@P!W@lJ0gld=v>LHgP5ZxiEv2L5bW_cSNI-2jIz}?$&qp}t5+^k&-%#YvGa6SQ-cG;f_<_;lK4-Ae<<CMeD3%ZJLl_64sv%=N)3Hq2klNu"
    b"#YX4kCdqM~K$F?PTT&KC2|p)y0U=!5g0uXz^6~`h=1Lj{C8LnyK|3;qq`Z_2BJav!`-OSEgIW_|T#d;^KBTBr9?0~qe?44Yvu-BQl=7*i<^(6t|H%Kl00I~73h(0TyMk!hPG!_y;4R*u+(P|RZ^$!}l`j|nR5NV+({`|_TAH4k^$>MUe{51ORDo=H6FF+!ApFY~-$kPd0!IFN?7CLaQkNH0+)3vms(v31se`(xj$jqMtTvfml#fpa*`Zzolrq)vlvsLHKp?>Skuo&i__qRA$$k{m#WX+Fgc=KS(4G~%^BWdtvecB9o2*n=eKR=uv`~zo;AUt~gV(Ps!)yGLRHHp8b?Us6`UFUj?~w!LUtxMGOHpILG^)cfi)@YMD0vSa@pef`Y@_Jgp>rnH*D79A&Ap;cqO`JY*6h&^"
    b"c`LY1G-sPupTu<ylsguN5G5F|WRAZmSK+@kYl?Uf#x8f*Cb4K&@>+i5FIHz>O6O5S=9m;|Qg;wz^bZ|Qa^1fDUM@N0!84dSy#sQCIpLFM6x+VAZ!Y53(7ClZBE>}zs0W^3?8I6g_^AzCiu&L>AT&850|$0Z9hBxWqHzZ%u3x*st6ac39S~IZ&6&jbfO=EQlE$M+xjXBp1g52n_iUM(D8NE9jvtcTpoE6?iD|gCT?K}X*GUBTvI?xUz}Oe@D}CVLCy~Y=H9IzhBdYUnIzq_<H%@D{ywML6kf%B5LSg*OkN<4#94vB$?1HWpA2PxLuYs^deVtOxP8mgfsCwkC+jk#kdg`#rDA-@;WVkM~UYMj^+%TB@GcaQZFl#ZG7J+7jOqBO=w|1tM%TwR5pBpUKk;P;4pFx;iFPB$o"
    b"jtqASU0Dd@egf|+g?`1W!;&}vmyndU))5oA3j?Co(D?ylKRcy!<^=bL0~b=^s{sh>&v>(v#7p=|(p1s)i8xM3aE(fq+#z`<&^@%xHDmowD&ctM%4lzy0j%kC<#yhcJ`(A^a8C|4@NzWHkWqBC7|2G7nOI_#&^fWnEq)zDjwKpsK6W3y9ZIP#Lu?cUk8cCkd0~`Msfid`tCC<YNZc@>%-EX`J4L@{a^Tbi+pCc%S~SC^h(3sG=_yqhaY@7aVbhm9D}a+JiVk=9J5|LeXT#>{E}bo|2BG;RqWJm^l}8hHlPZY8Ic8>kX3l<ZTlI(a%}uJ#G`+0{<i0TsoM=oh%oTS`Q0?gRC9Q<c#$<`|hU0*BN$oM;==2Et@<Y;X2l=fxQoyikDgRCN5f3<sQ}Kr*d#q$@>phoO)vtmb"
    b"$1>yyY+z9{DF!P$#s1@>R0=l*iYXAV5Rka<2{evQZ&Gpo=MuD=Y1xC55p3XNa#HNwm`ln<SIQ_`b61`68zx9xS!TX6@Xbpp#M&T3G;b)P+Uj#X0rMuYtl2xs&uY1Q?AG8p8DoH=_R9&_OWSo{Y8{FJk{#Bgr<MQ`R;2h~3YxNcBRK!Pd@wokkWUFZbuk_gtuS^Juys>8u9ik@cf;U(PPQqjbSOx*nAn@{FDhFu$6-CM_qx1wX2-T>$CUyP!V03ZuO+mmjc-aMJJfCYhW}ADlSV^i<*t3bzCML2uPQ|xQeV7%$SoQEOX+SeP&rb5JyT!-hQp%?vMyYnvCg9<wGdyl!Ym1y-OR7N=GqZY>U6L1lhGrwrqY4z&s)VTr(9T9^0;IE{>)E`Dw4uui&tj8^s`3=k+q%U-h58@"
    b"ZyX*dpci^Z5(8bRh`O2947QXT78P4oXFP+N!j3orhVum$<-Z^oPf1*#*LQ_GL-q~*<!^QU&_p`8fvs((xi`g52$WG!ZUbeBvY9LG!jRC%N_$RC`~^6L+%KSH3v&#O6I`4^9Hxe@dK_=R#P5SKtt0U89j>a$3CKL>Pb7RGPr;R&f{USVt?|L*@9Aj-B3VC;;2@Y{xun9f?rRj<M@$=ZGZoGQDJ>NPVfGIHC7d`B#J?h`bwGkRQi0Do;FMLgw0N^t7KmXJH@}nm3;7~0-58M39@KFk+jJd#Wg#A2x09D6PZakTC#maRF+oVe2C=_d;}LQEj632DZ#lK_F+;vUr~%)b$_g?DjJI<8`<A4!;QRP4ykOohN};vdq`kS!UK!o5ne($f8zXiE1HH32Sz@->*HK)o5zC^D71wP@"
    b"9uC?Sa(PCeu`U`+cfDR^%De!cJ+WL1b$}~>j4AjzwYGo5F!eLsF@D4pyuwcszwjxz=WM^F<US_&5f1{uyntk%s<y<)hq$w*Bux~heoKArroPq2=s%^pWZ6=?`pemmp@kXx_~VASIha!H02X7-jK$byYwGst`1t^=lURN1r3iS*6~8A_IvaH4dQHZX1Ntv$f{3gF{JlO8{{TLe0!pXQ2;zI@p}1>iPV#;We3$IvTjui#Zou?xyx?BA)rIuc?xHPcC7}_QK%!lDY91d)ya=Zt8c;u0D(qOj(O?|?waSz(QS5O>J}w)J^rtarQWe|LL!V*1hUk(I_?rXxWt$T=k8@3yq7OrQ3Zm?w`(hzJ49v7it!LGzD|WpK-%1H&wZq$7qkiV>!p%FreW|s(yJ{6L26q2W(v<%QrlQ8R"
    b"XoQt>j^;CgqMq9Y`}|h6uos|7SjKiqj@YVC?g70kZpoPsj3_}N%c*jh)BkUDnMtV59k-={2vcm*LH7t|z}w=$q&io$yBIS8+tE8~8~r3ZTknZ*=K(T(3{=*3hg*4jzG1AfzMSC<J9r-mU=%}=^hs9>zL^nZoSo<<<ip|Otkp_JDJK%D(+m4QrrzzcL{XCsA?R#uSl{(}e1RU5yb9Eqsrr{k*YzbJfwDNq(|$j(2!c%({%RfORVg*DHp<z6pkmtkc*<GG+rRL~qrs~yLTB+H+Z=u)cm0LT6LzK|l3CnWvt23|4=E-Tbf-EziJ)pkHLEw=y@+8X3q~KS1zq=;)wAPouVJuLocfG|n2oq>iFm<sY3f0bJs6Dixcmi#pjru4umfXvJqNCr>#aBNiFIHn6{daIVe>u4Oea{_"
    b"x*%wJzVa2qt4KRd`AP;!7(MRt{N{7ijem&JDr)moh<%T?nr!Q19>K;Oq*eV65)8puC+vKw&KE>|MU*JacrF#&cqkQCEn4iOFpO{-CGmb$>id69l4bWUP2-IsF|tvb(0}PK)GIONI~ZjEi!VTf<BG^)2C$Y}0O#FZnQ$-r+C*We1H%lJ<{4>2XnjiEXAZ3zZtXhZxZ)8`&}&*nJ33(jOcSj3vJ4IEu@9M0!s$c`K*EW?71`mH3_7zZ^sgAhM`*8$p^pPQZm1hRO0Spqk=;ZT`||Dk!7xsJPs(hlzz9$G#n9Q?=Q&hzL)N_d<pGN|Zxe^+ZR025fUNdAJkq?qB>_dZRcu!A<|G32pHbH#(zsQ^FSgXw#sbAX(efr2p*k)pYiHRdbg$6WE;P7`+}JFNW-yyAfd0(`?)a=5"
    b"_`bWRGTrk0@;Tw`W$(1X4v6E4r+swvd>M-RKlU&ck+ucWG^`Y3k8#fGQE)C0Z;bgH85hIOb7!mFQE`C6yrX1**(?wbfA6uub%oX429GovG={V<`_A+cQYDO{u=?#4Oa=aFn<D!s!Uv5%QdnLe1$Pf{IJ`$pfFA!aVg_Xs0NVKT?@|BNL$Qo>&CM0Xqi1s$H{_r46saYo`OJ{He;hu^<db&Z!d~?usB+UANQs3t-L|*U%LN4ulP$#JkVzQ{FK4cP*jDnD>56QSU=0vB)z8wU*)=v+C~>*J=Q|dDbE2?I0>&D-5DRXTK#wg0G{&7V<{jj|-Emm+{r%Z>lV^hF&Qb_1yCs*EK@BQISQkSoyc<=Jz9!CWNzhP?)IU$45KzT=(q!od{Z><UqGsv~_}${uqE%#!jf5z~k(S%Q"
    b"0>(6(>1|*j&mA~s$(k%XqIT#K!l;{`_ZkIR&UZtj$gYK5r{-k}%hRpD#;X~`8uWubNlpN;oC1LA8HL*J=*!4*YcY|@WmUO+bG5_fgo+ceB7#RgIu&-yQ!6RBlH#hJs$DlxQPclqY@V9!^R2&cClLine*Q3#hN1G&hOD=hf*v%%H_3dv<F%sf=9o;3O?L(FFVY+0w+D=%+W+=q2GD2r@C?#C7={}N<HR);s1qxCh5FIsW5IK#H6V;bxp;Hlq)?U3Wt$_*Ri1IWj5x&`7CqpQm5&F|*@TSsGzETy3IrZyF(hphV!d{RpDdjtD<2^76x9D=sI|b2q_p#CM`^|jB%ki<(AJ!;{B^kfDdmxeY9+1Uk+W0`+JpI-1G-fod&nw~8dVN?k=&8I-=0HGhqN}9D|gDqCKK|0=sIfA"
    b"C&F3j1tCWW(dyuc5wbVp$rWO<t$d&V7Hw++V6)V7kW9KJD%7<++Q~J@D5v>2y|%r9R719-VS;Br5GMH)T`i&Ym+dNn0V-X1aze=izEPIkoDdbfU?7JapOrMAJF$L=egDPs{M#;oVQ@;fNuTrI>NX}ZfnS`nu}M|KRWIxpS7X$IIOfTTPuzY4@g_rEyj@)2O}c0hM-M(RGgBW`R|7s{Q4+Z!Qz}3^;s>$<8EF#%qu~Fd#=Q95+>M~sZuj*o=L`drdm~0xHgb2ATjn-c*aXzU!=DpeNMDM8cc#5Ne+ie#;4<HKf=om8y_+M{{C7N%bP2@@=7fHva_xme2JkEaQ3EcV%1Dcd8Y+#3SHC>@9sE%8O+MIS=W^e$(OX!^ak-F?E(F9vfTaQsGp|(zHQ-1wACWA(I?ZBX*E)lH"
    b"J=2jr5Ixjys5Od%Vv&t-3UKpdC!N}>Q|>TDREtAdf`WfO{fI~3i-Xqy5I}1qUPl=|RV0eD*K>wmQRW{CG365CmaTOJc!l_z??$v)sP~nx0qP%`a2250(9b4|dwl@!T#_Qz0OBH6MPdLm^`lxZk5$efRR2qT*fAgf)pzu@k%WpC-5=N}dHF2v<hOHiy=5O{+%2To7{#|>=*>5|NX4|{A<;pdHy_GNIIk^({;BZ-beH69Z)h@==O#kZ#o@eVQg~VHInU&jq%NvlqlS*oyfZBT+1|#%zngF`QTWe(X+G29mmz=%Tw6!WQZFv(-k|305{-60zu6DVqr#l%`e~nuKX0t9^ix5xjz&{86T_l*A@M1-P_it3?O7_f_;JxMrgl)`SJK2n=^}J2_3Iz;fc;FII!O(QV$()xY;+V1"
    b"Y1{kG9(MOJ=rbv){{Avjqgt3>=`Z_kx3jgu=wm==>g^-RfeyMQQR=|pisq62z@tWhaqSRA0G~Hfg|x<EZY?SnFUE+5t_<awJecNEl>T-oP4CCWuDc4}&Z>kU1iNP|<}2PJV$YngUYpZ9k8hUiF|N(4wh^z^;TO4}4&=i$izi8lf5ggio}!&l_E2*)>GmAOYQ9xA?RJK?j*Z@Ps*~TywbKch+U^l?ucwlnr@_EnAFhmeGl=g#YONhM&hZ(qfb~?D-&0z6790DYe7AsvXg~6J52x?S)Wm^)3BzbspJdc8_OEp6fMJYdC5NiRTRH!{sdAwRjh_U66pGhpZ&0FHY7B!gSk~MM{T3O*UER%aPu^Rl%W#5@?#sH3QN!Llkt+0(@i(eblMxih(o{5K5{w*dFQn|TB%<v}wG$Rt"
    b"mB~EUv9key?2nCpbT05(?H+G5mS5MTPoQ)l@+#^gox@hC-rrw?e*%vZ2(p+tlG7#69pCrUlDBd?-YF=D%Y8WYk16t~RDqx27Yv`()%ZF)zSeF929={b$l^Ki4n|9V>@1^f#1!=xow?tIYU|L1yAkUhqEnsS7Xo=M*<L8Z3I*zvu6RuBvrshfJ}6RDXO;%Kwm5hlj7WAgdDI0{(A=<emddm-#$wD)inT^?Am9{d?UcT=bgd_J3lIClt_I?pf#HU{{aiLgAW&f2w?}y!dPU1BhoDe!rxe6P=<}P)`HguIk8NqWFB{LSu0DNGS~O-taF%9#{TCIgZVgm9^&|jbm1+86iWyy=vwTSA_JwNjbK7ei8p$ur_nRVqFLtx-v@!j9REo|%>73$r)O_)=IH{enE4P2+(gDkort|J="
    b"w$W>5L;Rx;MJXwnUXfkC5ED_M&#0!9{2;@b7nn@A^7QHU^|3#~`)ZrmfE8Hz`B%5xAv=HvUymWPEzB=RVhR<Q^Fy67elj)|{^nWibmb9m4rLd`mxX<jwD^lAk*S~CK49mIel}()_;>9~2dm5M{V`DYyk_zJc0TNF&>6X){w6+FgZJR`HYlp`?;+tXpYLA2j49htl2sPLZY12lQ?K3m%Ty=#hP2JjxlA<ujAssq7g^Lzj2&?B6Y6<8JX=u26{;mu8<y!#L}UyaF5^b4{PWS{$3!RqtmCcWskYe8s32<nN`Ynp^jc$Nc~%5+Vz)!M(iQSvT!FA+DKHCERx_XZ{@Sy2<wWP=bB<}n-#UE?kLK7W<)2L|5rklBT_m!_p}fG?FdLR)>Wc;ZmnNjeFT)v{MBG61_a*pz(Hy}k"
    b"i>uO&@<tQMduCjWqmqF`Y`=3;o5f{~==vB&vOI{0HEJq#V;CZ*=GP?fcB$3cj=JPd0r#(72gG`$Lf<#FrlA^Az`_1F4`fF?;Y~5#Or#>Q-Ag3^6vObCx?_-A7Z6Q*D7DZO?dO^K(jBv+Je(kwOECEaJd92A$LFwBd9@VO%;_Xkb8W|O3kK6i&2O}V7*D*@@5QW?Qp4)&9S04IF{BlDkDl*&JLk!5&1tP}lOMjQM#58vrwU6)JgOkp@MhnPZqt1|0tiv)He(5UZ%%vUWMyXBK<9-5o~PtIwTqz2@yGWosZEYSxXQ09e<*i4nd(W7y$8IEFET*G=q>H(5Uye9%z)3oscMc_NF`OZ;xG2v2&WE9e!zgoNzZ6+7NQ}_yK-B&1jor#!bLmdVhl;kG7_a|Vw60MKL4?4(D6Rl"
    b"<ebfwg`>oPXaca10VZdXj_H&0Ix_8cV1aRVv;)Uh)1KeLv6(eV5&H|JN@fa-I>agf$H*+!D3{=s*auH<K!Irr*MF+WNOw@NUBq9a-)Lt*)W@$Kjx+)?LIMjuK38n#)1TOkA8mkf`=zW;3Mn}(akGpdAZ0j=7!or7b)5**7ic!Ow$WOYap=Dgo=jE`S@oA?n~&I&rD<r1^9R3IG33KBBc9tU<*q#Ls{X#^H^_!U-_6W>2Nb+m26|o!Ep!bK5}YO!MXjn6#~|6xwemF3w;?FQZiT|f+_GA|{AZl)uSZJC)AD(dLmztt<z3aHg*{EzUsda;`&ER``==~H;qzAO$2$nUkZM6ZlsgffJs7JVlPT3iW3-ey7Vk}ow5a7WQ<Yfr3CG&OGxOHH4^aoKsDo4>M2Gp~1Bs{(3~?!6"
    b"pz0r6aWFN4)^gl_;#}gAngarTFW%)SOO)N(Zr*Q5!L(CI*jiNsGv#aYNN-)r3(|O$q2O}l+1p{4_If)ib#*TDwS_|);v<2$mWWzC-q^hY=n*StSI8_80F>_ejiV_>EK>wqSa0QD`ae?T-)PN@!MMceT-UnO0aOfiJ66bmEmUqhor>KZll~~%0;%ikAcq)Y_Nsc(4O~9ZTeamqyCL#I?eYR?YgPjI#XB8<a(}w<bT2iwoJJb)V#`&*P?Fpn+)+CsSLKJ?O=QHFI)=uyM`^YWyJm89g~FBkpT8K)kMguWQxU^<5Lpw*EI0R0Y3DERGV<&Gfq$(xx(KnG-9o4RUn3X#c*w2`PuusYcfv3Y8^gqX#W$a_`X0CyvFgd#zCqzgl{OFSOZ}a8)hQ^Hbb5?h2g<y#b-f{1dJ!fy"
    b"^K423I+)j!UOQAg0-{efAuFM4xY|VzceHFCKI3H+DHDp}?1f5<z2|7~V%tB5r-=0={g1mv?8T~lVnp1`n5M^3F%e-Sx^GDCZ33#=?+vQS<XHxpA;4KiGpR-)dTV-*J6_}v18O=W+^CL9HWGCUEL%iEVA)DRW&@7o9bWaVzW83YX5;Cs5zF-Wbr9*imC9?-pEA!s-H|Avge04eAz)()uR1I(s3%Ai)d!j@+NZVl54y!-h;nkTe01@}hvyo=+ox8W_)UUkatOwLP{%L^It?S)gW2M(<i$NK9~S)#A@YUf-qhol1f5)+5}@I2+*tw;YT=(WGWKOp-Q)F*Kk!OuC)a->bDc23v<yZNA4u3N6^?N`5FHw69TC0ud-a<}LnR!+DZqo!>0<y(GWNz5r6k_;c%+l=@#Ns=`X{&^"
    b"AfC!j$0>v&-oTnBI$#%L`UR^smpv=gj*b#XU!-{Um1WbRC7587;bw9BumZ;b4~^YQ1k5XmCxctmA#{T2lqUdzssG7(Iw+Y4O^NPY*+siwJQyq}cRggp2pVO`2Shd;$PlHJVV=~S`jk+diC*VjM=Iq1VBk=a!VrA!LktP$qp9)!7+of=h}!L08m&)YplZy_<U<frnf-6`?4?6QvvkcB6~q)z+!8GxGEML>`K!Pfd00Gb^YXPa497w~C(_d;y_A2H2Rt_l+FG;F4bNG>tBmA_!2}U0EKs4;r{^9g?~_Snk$P1Bz&4q_PcJpaZsnOwtDdYa3_Ti8$^FR5DE`R@d)Z0cH2@q1QPRQpOQin{nQqGYDzACsrNy|_J`b!+8u>1UXvg{~8{_dN?$)U$dg#t?YGQqdeHVA;@b2aE"
    b"VxLC0y)FJUKm3&SU|ueS_%*sng@}lwfb`E1h?CrVy;WhlGoclY_iM)oW`#=y&bQYl{Ole%ZGJEuhrWy4xp|J9S=k_is+{#!NPkR)U+R@<$-rfy)vJ>H-epBjR%>3yLjc#<5@7_Z9K{n?fdG0qz+#h{#Aj96>va!FB$!`lX~aY|QGm?QAOq-6a`Yf^O2zm=&9)5op6a(k^!9-R6HMZfi1s&!N4D$i)f{6Tp6|E-;LTAcAS5~s(Y3JgBFDdn6-3`qGnEC4tgOq09pz5j90BfHS@HKQ>xGz2=Ilq5X;kCD@)1*pOBGLH{hN8eX{OlC;F%lPI?vo@&Z}?m#3Mplh_Vbcl2my95-Vb%<ua~8?m5f5>PFhmGPPsNakU2%`>)Enx9nXcE0b}XD^YdZt?&+ItDd?a5irJjLHe2d"
    b"4Fk-~U_idD^;tbR`yc`yF!4FQCol}5slkT=r~$1%v_L7v+pKT6IGL&b3L~Z@o%0*$czpBK@c792Cj2coe4jlEts&uTB@Ai$zwZC4Tkl6V*oI6G)AztTE+&9_L9sfq@|XPg%U0eLeM)ps!Ff@)Eq;s@@FU=pVBK&LKcnCRi;{77rqQhMJ&&FlZ5J>#LeJX)TCZNxL%Mpz9ZEUN4cmOit__dEnUy2GFw8`u-rsW{8@BQ%VpHg@YgNDw0L5PTsdWjEN6)+t<ecQFXFvan%EFn1`AAha#n2=Sd|!$4LZhFkNo{>#O|2~Xl7r}_?|^VIp~SA_06N>>WJM<QWaLURUXKLbtc|lqSTxvq3P<v1cEIMX5o8_%mXq-P<&L3eM8buIsAT)PNJlX$f$H5rW>h#>XyLq_btUDoF?*O("
    b"jgCaU!U(U{i*5gBCwJW37Yo?f6dUGFk6{7ClLq0<l5I;}*c?f6yslThW{~qHz5O&W7cfB~kX7GlyLLfTiBwiq=N<d|WATXp>6Se0cxyI*8@?l!`BFSsz6!IAe!a^tqw*%h9$~yuehz<I494$;R8d#D8HbSxaf9d;&w4y;x2qjMfhj6m`78{y;%;IbWMH<(PMFG*9hY>_;Xz#7p*1-`?G)a(vi~v{QxlKrwp!T^6u}t%5a1xp!JI_SV=RJDQHANTngm+iHQh|FJ+z>lX`je?yzYYU{6mixj3;(Vw>1ZP>9#A(Acnoq*-NVJ)4+VdUqL0cy`U_eUb`tZH&pz8DFduAyK4TOdGM|te!f9`-imiLgA1>qoO||HFML7a_OO16!BH(%+({Q~98+7-BcW+c)3j=$j?V+Wivv_l"
    b"l!OCu!cYQykIaQcDe$5S8f89f*nWShAZFm8F`d8+RWr}VS?QA}rwRzDTYR^NTjuW3KI*znLX`N8Ne>yyr70Y{CrN)0s4@W-+>)POZ?osrr>idXzGCXIL8qIr(xJ9B?g9zWd}j#B=b@tB(S3`tHC&yyzLBYwbgOXrtTxmgpcJ@+tE$ffE&z{{;x2y_L#&6KL%R|LztZhrs9@>edvIFMiS93`yY|KV$5h2X`zmYI3@K{>6J$^&PYLT40vzRV0$%T3YLQbQt{Q~aA{WW8(Z1y^$-;6C7@VI;p5>_su=^@5bI7%UgnmvxN_JrsI83B6(V?~}o3=(X<meIqy88n*jDy=Dn_B$>Mxep+5x3l<!W`>wDRz!AIfEjz<D!`5bMxrdQbKN0{C_Jf>Y}Efi53DCWF6yckJQrn24Hma"
    b"`q-%V6o(IbBw_q%xfnWGGcM=dfWoU)SGesy^i8o$l{=&M*-m~C`kxXoQs3Tb;)YY?*f)-Jb@ouDl{40U%hd9r9{(<0IS{@ZOD&&)f6d!KIiTOxga0=Oy}7ut!m99eF^&s>{n))XqdpiGC+YCq(nP2qu%6g?AxIjV$_*O)sAi<pQhQ}sV$p)5aR*Y_@VV)q@n(R85!obgCuwWarrl2HJDXLNMxJ{YC87-jXc`H3pt(bH)8|{K)_G6QohgTv7mNOaXiNXHwKS9#e(4(+q<P5Q_;8+^Mn)9vK$6}1ZdB*d4c-6%i1Djdh510N00HNK1gfkTwssz)vBYQl0ssI200dcD"
)


# Five, six and seven on a path of ten edges
def norm_power(n, x, r, upper):
    a = cosine(x // n)
    a = lo(S, a + 3) if upper else hi(0, a - 3)
    v = lo(S, cosine(r) + 2) if upper else hi(0, cosine(r) - 2)
    for i in range(n):
        v = up(v * a) if upper else v * a >> K
    return v


def line(a, b, g, n, minimum):
    c = cosine(np.stack([a, b]))
    v = sine(np.stack([a, b]))
    rad = norm_power(n, np.stack([a, b]), g, False)
    intercept = rad - up((b - a) ** 2, K + 2)
    ok = (v > S // 6).all(axis=0)

    def f(x):
        diff = intercept * S - (c + 2) * x
        h = diff // hi(S // 8, v + np.where(diff >= 0, 2, -2))
        return h.min(axis=0)

    fl = f(minimum)
    fu = f(S)
    m = (fl - fu) * S // (S - minimum)
    alpha = fu + m
    ok &= (np.abs(m) <= 5 * S) & (np.abs(alpha) < 6 * S)
    return (np.where(ok, alpha, -S), np.where(ok, m, 0))


def lower_two(L, A, D):
    a = np.full_like(A, L)
    b = np.full_like(A, S)
    for _ in range(13):
        x = (a + b) // 2
        y = hi(0, A - up(D * x))
        rad2 = x * x + y * y
        z = root(rad2)
        r = rad2 >> K
        t = 4 * z - S
        ok = (t > 0) & (t * r > 2 * z * x + z * z)
        dx = up(x * S - D * y)
        ok &= t * dx <= z * S
        a, b = (np.where(ok, x, a), np.where(ok, b, x))
    return a


class Prefix:
    def __init__(self, l, r, g, h, n, L, mesh=36):
        self.low = L
        self.n = n
        self.start, self.end = (l, r)
        self.g, self.h = (g, h)
        self.alpha, self.delta = line(l, r, h, n, L)
        if n == 3:
            self.low = lower_two(L, self.alpha, self.delta)
        else:
            self.low = np.full_like(l, L)
        c0, c1 = (cosine(l), cosine(r))
        self.rlo = norm_power(n, r, h, False)
        self.rhi = norm_power(n, l, g, True)
        self.xhi = up((c0 + 2) * np.where(c0 >= -2, self.rhi, self.rlo))
        self.xlo = (c1 - 2) * np.where(c1 >= 2, self.rlo, self.rhi) >> K
        self.ylo = self.rlo * hi(0, lo(sine(l), sine(r)) - 2) >> K
        self.mesh = mesh

    def support(self, j):
        n = self.n
        L = posroot(S * S + j * j)
        a = reach(n - 2, -S, L)
        e = reach(n - 1, -S, L)
        v = hi(-1 * S, self.alpha - hi(self.delta, up(self.delta * self.low)))
        t = up(hi(0, j) * S + lo(0, j) * v) - self.low
        return hi(a, lo(t, e))

    def rows(self):
        A, D = (self.alpha, self.delta)
        mesh = self.mesh
        grid = (np.linspace(0, 1, mesh + 1) ** 1.55 * 4.5 * S).astype(np.int64)
        k0 = grid[:-1, None]
        k1 = grid[1:, None]
        j0 = D + k0
        j1 = D + k1
        k = (k0 + k1) / (2 * S)
        j = (j0 + j1) / (2 * S)
        q = 1.0 - np.sqrt(hi(0.0, 1.0 - k * (2 * A / S - k / 4 + j) / (1 + j * j)))
        qi = np.rint(np.clip(q, 0.0, 0.5) * 64).astype(np.int64)

        def value(k, j):
            u = -(-(j * j + S * S) // hi(1, 2 * k))
            u = np.where(k > 0, u, 0)
            p = A - up(k, 3) + (qi * j >> 7) - up(qi * qi * u, 12)
            v = 64 * p // (64 - qi)
            return np.where(k > 0, v, -80 * S)

        v0 = value(k0, j0)
        v1 = value(k1, j1)
        return (k0, k1, j0, j1, v0, v1)

    def marks(self, m, choice=0):
        A, D, L = (self.alpha, self.delta, self.low)
        k0, k1, j0, j1, v0, v1 = self.rows()

        def mark_at(x):
            b = lo(A + (k0 * L >> K) - up(j0 * x), A + (k1 * L >> K) - up(j1 * x))
            R = j0 - up(j0 * x)
            w = lo(v0 - up(j0 * x), v1 - up(j1 * x))
            v = hi(R, hi(b, w)).min(axis=0)
            v = lo(v, j1[-1] - up(j1[-1] * x))
            u = self.ylo + (D * np.where(D >= 0, self.xlo - x, self.xhi - x) >> K)
            z = lo(S, hi(0, lo(v, u)))
            z = np.where(x >= self.xhi, z, 0)
            return mark(x * S + m * z, z)

        def direct():
            X = lo(S, hi(0, self.xhi))
            b = X * S // hi(1, S + X - self.xlo)
            b = np.clip(b, -S // 4, S - S // 200)
            z = self.ylo * (S - b) // hi(1, S - self.xlo)
            z = lo(z, self.ylo * b // hi(1, X))
            z = np.where(self.xhi <= 0, self.ylo * S // hi(1, S - self.xlo), z)
            return mark(hi(0, b) * S + m * z, z)

        x0 = np.clip(hi(self.xhi, L), 0, S - S // 200)
        q0 = v0 / float(S)
        q1 = v1 / float(S)
        a0 = A / S + k0 / S * (L / S)
        a1 = A / S + k1 / S * (L / S)
        y0 = j0 / S
        y1 = j1 / S
        target = np.zeros_like(A, dtype=np.float64)
        best = np.full_like(A, -20.0, dtype=np.float64)
        for t in (0.0, 0.17, 0.29, 0.4, 0.5, 0.59, 0.65, 0.71, 0.76, 0.81, 0.86, 0.9):
            x = x0 / S + (1 - x0 / S) * t
            z = hi(y0 * (1 - x), hi(lo(q0 - x * y0, q1 - x * y1), lo(a0 - x * y0, a1 - x * y1))).min(axis=0)
            z = lo(z, self.ylo / S + D / S * (np.where(D >= 0, self.xlo, self.xhi) / S - x))
            score = z / (1.0 - x + 0.14) ** 0.5
            target, best = (np.where(score > best, x, target), hi(best, score))
        x1 = np.clip(np.rint(S * target).astype(np.int64), 0, S - S // 200)
        pts = [mark_at(x1), mark_at(x0), direct()]
        if choice == 1:
            return (pts[0], pts[2])
        if choice == 2:
            return (pts[1], pts[2])
        return (pts[0], pts[1])


class Far(Arm2):
    def __init__(self, l, r, g, h, n, k, t, minimum, choice=0):
        self.n = len(l)
        self.step = n
        self.sign = 1
        self.t = t
        check(t == 0)
        self.k = k
        self.choice = choice
        self.c = (cosine(l), cosine(r))
        self.y = (sine(l), sine(r))
        self.geom = geometry(l, r, g, h, g, h, t, 0, 1)
        self.rad = [norm_power(n, a, g, True) for a in (l, r)]
        self.err = up((r - l) ** 2, K + 2)
        self.prefix = Prefix(l, r, g, h, n, minimum)

    def marks(self, m):
        return self.prefix.marks(m, self.choice)

    def fields(self, j):
        L = posroot(S * S + j * j)
        v = self.dot(j)
        err = up(L * self.err)

        def bound(k):
            a = hi(*[up(rad * reach(k, x, L)) for x, rad in zip(v, self.rad)]) + err
            return lo(a, reach(k + self.step, -S, L))

        return np.stack([bound(k) for k in range(self.k, self.k - 3, -1)] + [self.prefix.support(j)])


class Near(Arm2):
    def joint(self, m):
        return Short.joint(self, m) if self.k == 2 else Arm2.joint(self, m)

    def __init__(self, l, r, w, z, t, k):
        self.n = len(l)
        self.k = k
        self.sign = -1
        self.t = t
        self.c = (cosine(l), cosine(r))
        self.y = (sine(l), sine(r))
        self.rad = [lo(S, hi(0, c + 2)) for c in self.c]
        self.err = up((r - l) ** 2, K + 2)
        self.geom = geometry(l, r, l, r, w, z, t, 2, -1)
        self.lower, self.upper = (l, r)
        self.w = S - 2 * z

    def marks(self, m):
        v = hi(0, self.w)
        u = v * hi(0, sine(self.lower) - 2) // hi(1, self.c[0] + 2)
        r = v * hi(0, self.c[1] - 2) // hi(1, sine(self.upper) + 2)
        u = lo(u, 10 * S)
        r = lo(r, 10 * S)
        x = S * r // hi(1, r + u)
        y = lo(u * x, r * (S - x)) >> K
        q = mark(x * S - m * y, y)
        return (q, q)

    def fields(self, j):
        L = posroot(S * S + j * j)
        v = self.dot(j)
        err = up(L * self.err)

        def bound(k):
            if k < 0:
                return np.zeros_like(v[0])
            a = hi(*[up(rad * reach(k, x, L)) for x, rad in zip(v, self.rad)]) + err
            return lo(a, reach(k + 1, -S, L))

        return np.stack([bound(k) for k in range(self.k, self.k - 3, -1)] + [np.zeros_like(v[0])])


class Ten:
    def __init__(self, h=6, upper=0, mode=0):
        self.h = h
        self.n = 3 if upper else 2
        self.upper = upper
        self.mode = mode
        self.moves = [(1, 48, 38), (0, 72, 0), (1, 32, 28), (1, 64, 28), (-1, -16, 0), (1, 0, 38), (0, 108, 0), (1, 80, 40)]
        self.split_weight = (100, 55, 78, 40, 130)
        if self.h == 5:
            self.moves = [
                (1, 0, 38),
                (1, 32, 38),
                (1, -32, 38),
                (0, 40, 0),
                (-1, -40, 0),
                (1, 56, 28),
                (1, -56, 28),
                (1, 0, 12),
                (1, 80, 40),
                (1, -80, 40),
            ]
        if self.h == 7:
            self.moves = [(1, 72, 38), (0, 90, 0), (1, 54, 30), (1, 96, 38), (0, 124, 0), (1, 36, 38), (-1, 32, 0)]
        if upper or mode:
            self.split_weight = (100, 56, 48, 70)
            self.moves = [(0, j, 0) for j in ([32, 56, 0, 72, 90, 16, 104, -16] if h == 6 else [65, 38, 96, 16, 124, 0, 84])]

    def initial(self):
        if self.upper:
            return (np.zeros((4, 1), np.int64), np.array([PI, 13 * S // 10 + 1, HALF, S])[:, None])
        if self.mode:
            return (np.zeros((4, 1), np.int64), np.array([PI, HALF, HALF, S])[:, None])
        return initial()

    def split(self, l, r):
        ix = np.argmax((r - l) * np.asarray(self.split_weight)[:, None], axis=0)
        p, q = (l.copy(), r.copy())
        at = (ix, np.arange(len(ix)))
        p[at] = q[at] = (l[at] + r[at]) // 2
        l, r = (np.hstack([l, p]), np.hstack([q, r]))
        if self.n == 2:
            for i in [0] if self.mode else [0, 2]:
                l[i] = hi(l[i], l[i + 1])
                r[i] = lo(r[i], PI - l[i + 1])
                r[i + 1] = lo(r[i + 1], lo(r[i], PI - l[i]))
            ok = (r >= l).all(axis=0)
            l, r = (l[:, ok], r[:, ok])
            z = hi(0, (cosine(l[0]) + cosine(l[1]) + 5) // 2)
        else:
            z = norm_power(self.n, l[0], l[1], True)
            v = norm_power(self.n, r[0], r[1], False)
        x = cosine(r[0]) - 2
        a = up(z * reach(self.h - self.n, -x, S))
        ok = 10000 * a >= (3000 if self.h == 6 else 3333) * S
        if self.upper:
            u = cosine(l[0]) + 2
            s = hi(sine(l[0]), sine(r[0])) + 2
            s = np.where((l[0] <= HALF) & (r[0] >= HALF - 1), S, s)
            ok &= v <= up(u * np.where(u >= 0, S, 3 * S // 4) + s * (S * 662 // 1000 + 1))
        elif self.h == 7:
            c = hi(x, 0)
            d = hi(cosine(r[1]) - 2, 0)
            ok &= 2 * c * (c + d) < 3 * S * S
        return (l[:, ok], r[:, ok])

    def arms(self, l, r, m, t, kind):
        if self.upper or self.mode:
            a, b, c, d = l
            e, f, g, h = r
            if self.upper:
                P = Far(a, e, b, f, 3, self.h - 3, t, 3 * S // 4, kind)
            else:
                P = Arm2(a, e, b, f, d, h, t, self.h - 2, 1, 0)
            return (P, Near(c, g, d, h, t, 9 - self.h))
        a, x, b, y, v = l
        c, z, d, w, u = r
        E = Arm2(a, c, x, z, v, u, t, self.h - 2, 1, 2 if kind == -1 else kind)
        F = Arm2(b, d, y, w, v, u, t, 8 - self.h, -1, 0 if kind == -1 else kind or 2)
        return (E, F)

    def support(self, A, j):
        E, F = A
        check(E.k >= 2 and F.k >= 2)
        a, b = (E.fields(j)[:2], F.fields(j)[:2])
        u = reach(3 if self.upper else 2, -S, posroot(S * S + j * j + E.t * E.t))
        u = u + 0 * a[0]
        return np.stack([a[0], a[1], a[1], b[0], b[1], b[1], u, u, u, hi(a[0], b[0])])

    def basic(self, l, r):
        js = np.array([0, 24, 44, 62, 81, 100]) * S // 100
        ts = np.array([0] if self.mode or self.upper else [0, 28, 60]) * S // 100
        J, T = np.broadcast_arrays(js, ts[:, None])
        v = J.ravel()[:, None]
        t = T.ravel()[:, None]
        A = self.arms(l, r, 0, t, 1)
        p = self.support(A, -v)
        return (np.sort(p, axis=0)[-3:].sum(axis=0) < S).any(axis=0)

    def apply(self, l, r, p):
        k, mm, til = self.moves[p - 1]
        m = np.full(l.shape[1], mm * (S // 256))
        t = lo(til * S // 100, 3 * root(S * l[-1]) // 5)
        A = self.arms(l, r, m, t, k)
        marks = [u.marks(m) for u in A]
        j = np.r_[JJ, -JJ] * (S // J0)
        p = self.support(A, np.r_[0, j][:, None] - m)
        U, V = np.split(p[:, 1:].max(axis=0), 2)
        levels = np.sort(p[:, 0], axis=0)[-1:-4:-1]
        return (test(marks, U, V, levels, (4, 2, 2), 2).astype(int), len(m))


class Fine(Ten):
    def __init__(self, h, upper, mode):
        super().__init__(h, upper, mode)
        if h == 6:
            if mode:
                self.moves.extend([(0, i, 0) for i in [20, 10, 42, 50, -32, 122, 136, 155, 192, 64, 80]])
            else:
                self.moves.extend(
                    [(1, 20, 38), (1, 12, 16), (1, 64, 36), (0, 56, 0), (0, 40, 0), (1, 50, 12), (0, 0, 0), (1, -32, 28), (1, 104, 38)]
                )

    def initial(self):
        l, r = super().initial()
        if self.h == 6:
            l[0] = 12 * S // 100
        if self.upper:
            l[0] = 32 * S // 100
        return (l, r)


class High(Fine):
    def __init__(self):
        super().__init__(7, 1, 1)
        self.moves = [(j, k) for k in (0, 1, 2) for j in [0, 32, 55, 72, 90, 116, 146, 180, 210, 239]]
        self.split_weight = (100, 56, 1, 1)

    def initial(self):
        return (np.array([32 * S // 100, 0, 0, 0])[:, None], np.array([PI, 13 * S // 10 + 1, 0, 0])[:, None])

    def apply(self, l, r, p):
        mm, k = self.moves[p - 1]
        m = mm * S // 256
        t = np.zeros_like(l[0])
        E, F = self.arms(l, r, 0, t, k)
        marks = E.marks(m)
        j = np.r_[0, JJ, -JJ][:, None] * (S // J0) - m
        a, b, _, _ = E.fields(j)
        u = reach(3, -S, posroot(S * S + j * j)) + 0 * a
        H = hi(a, u)
        U, V = np.split(H[1:], 2)
        d = H[0]
        e = hi(u[0], b[0])
        C = cap(d, d, e)
        W = Envelope(U)
        Y = Envelope(V)
        mode = (5, 2, 2)
        ok = 2 * d + e < S
        for B, q in marks:
            ok |= compare((ROOT, 0), (B, q), W, C, mode, None, Y)
        z = hi(*(q * S // (3 * S + B) for B, q in marks))
        b0 = np.zeros_like(z)
        ok |= main_slope(*marks, W, C, mode) + compare((ROOT, 0), (b0, z), Y, C, mode) < 0
        return (ok.astype(int), len(d))


def narrow_angle(height, short=False):
    check(height in (6, 7))
    T = ((12 if height == 6 else 32) * S + 99) // 100
    l = np.array([0, S // 3], np.int64)[:, None]
    r = np.array([2 * S, S], np.int64)[:, None]
    total = 0
    for d in range(22):
        a, b = l
        c, h = r
        h = lo(h, cosine(a if short else hi(a - T, 0)) + 2)
        r[1] = h
        x = cosine(c) - 2
        ok = (b <= h) & (up(h * reach(3, -x, S)) * 3 >= S)
        l, r = (l[:, ok], r[:, ok])
        todo = np.arange(l.shape[1])
        for mm in [0, 20, 40, 60, 80, 100, 130, 160, 192, 220, 256, -32]:
            if d < 3 or not len(todo):
                break
            m = mm * S // 256
            a, b = l[:, todo]
            c, h = r[:, todo]
            j = np.r_[0, JJ, -JJ][:, None] * (S // J0) - m
            L = posroot(S * S + j * j)

            def reachZ(k):

                def piece(t):
                    p = up(j * sine(t)) + 2 + up(np.abs(j) * 2) - cosine(t)
                    return up(h * reach(k, p, L))

                return hi(piece(a), piece(c)) + up(L * up((c - a) ** 2, K + 3))

            HL = reachZ(3)
            nx = -cosine(T) + 2 + up(np.abs(j) * (sine(T) + 2)) if short else -S
            HW = reach(10 - height, nx, L)
            if short:
                HW = lo(HW, (S + 2) // 3 + np.abs(j))
            H = hi(HL, HW)
            ht = HL[0]
            hu = HW[0] + 0 * ht
            pt = reachZ(2)[0]
            pu = reach(9 - height, nx, L)[0] + 0 * ht
            sz = np.sort(np.stack([pt, pt, ht, pu, pu, hu, hi(ht, hu)]), axis=0)[-1:-4:-1]
            if height == 7:
                sz = np.stack([H[0]] * 3)
            U, V = np.split(H[1:], 2)
            v = hi(0, (lo(sine(a), sine(c)) - 2) * b >> K)
            z = cosine(c) - 2
            l0 = z * np.where(z >= 0, b, h) >> K
            z = cosine(a) + 2
            h0 = up(z * np.where(z >= 0, h, b))
            y = hi(0, lo(S, h0))
            p = y * S // hi(1, S + y - l0)
            q = v * (S - p) // hi(1, S - l0)
            q = lo(q, v * p // hi(1, y))
            q = np.where(h0 <= 0, v * S // hi(1, S - l0), q)
            P = mark(p * S + m * q, q)
            covered = (sz.sum(axis=0) < S) | compare((ROOT, 0), P, Envelope(U), cap(*sz), (6, 3, 1), None, Envelope(V))
            total += int(covered.sum())
            todo = todo[~covered]
        if not len(todo):
            print("Small angle", height, "short" if short else "long", "angular tests", total)
            return
        l = l[:, todo]
        r = r[:, todo]
        a = (np.argmax(r - l, axis=0), np.arange(len(todo)))
        u, v = (l.copy(), r.copy())
        u[a] = v[a] = (l[a] + r[a]) // 2
        l, r = (np.hstack([l, u]), np.hstack([v, r]))
    raise ArithmeticError("small angle not covered")


def cases(st, encoded):
    data = np.frombuffer(lzma.decompress(base64.b85decode(encoded)), dtype=np.uint8)
    l, r = st.initial()
    stop = 0
    queue = []
    for d in range(40):
        if d < 8:
            l, r = st.split(l, r)
            continue
        m = data[stop : stop + l.shape[1]]
        stop += l.shape[1]
        check(len(m) == l.shape[1])
        if not st.upper:
            keys = [2, 4, 0, 1, 3] if l.shape[0] == 5 else [0, 1, 2, 3]
            order = np.lexsort([l[j] + r[j] for j in keys])
            m0 = m
            m = np.empty_like(m0)
            m[order] = m0
        part = m == 50
        ok = m <= len(st.moves)
        check(ok | part)
        queue.append((l[:, ok], r[:, ok], m[ok]))
        if not part.any():
            check(stop == len(data))
            return tuple((np.concatenate(x, axis=-1) for x in zip(*queue)))
        l, r = st.split(l[:, part], r[:, part])
    raise ArithmeticError("incomplete cover")


def runsection(st, encoded):
    t0 = perf_counter()
    l, r, m = cases(st, encoded)
    for k in range(len(st.moves) + 1):
        ids = np.flatnonzero(m == k)
        for j in range(0, len(ids), 3200):
            p = ids[j : j + 3200]
            a, b = (l[:, p], r[:, p])
            if k == 0:
                check(not st.upper)
                check(st.basic(a, b))
            else:
                q, n = st.apply(a, b, k)
                check(q > 0)
    print(
        "Arms",
        st.h,
        10 - st.h,
        "high" if st.upper else "main",
        "angular tests",
        len(m),
        "elapsed",
        round(perf_counter() - t0, 2),
        flush=True,
    )


H500a = (
    b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k;()+VrvLyMXuTK*F&tim1Tgq=NX^?iBI5ZlrhkjnJy3Y84J;)UyTsO~hhe(v!8Rqh13iEliw|~bzM1;ug&mev_mKdwW3e}7k~~BOMZn9?e06Ke+#hWCW^4~cY#pZg634-ln)>-|Wl2sZPolPdoJD`jnwfJ&Su1OIeI@JBssMqa`WhJNF1i#95uB?-+ONFnpOy_bMviIL%RMsg6sHgQ;o=?%LO}`EDI8I~M3ZXn<zZJyz%(HrWc+z+Bum1PA$HJ_D%ho@F2C5U`PhDw{&<m63U5DGWVQi^R!ly`Bc>>+0g*JtAYsY%Dh$;`N2e4hvVG6i2Q=xol?mpvl8FRr^LqeS`Q^&hJ!w)_9;$IpQ^_~@f00EfE98(p^yQ2>P=)yCAimqz"
    b"4Ir2s55H$3u7|(Sw>&O@u#Jl_^h(<AFrgN0c>XaM;1AW9*rzwK44x6Knjf8n==&wbHRiuWz`GE4JC>qKXkS*gian%oP<cuY;3t*!oEo0(YIW7mD^dRpYfU`lrGQZqdzGefQ^Oz?yUB?|u)Er)WY45}ZI<)!39cb}3=A}8X}2=P=^kjzh>dANLgpSYQRZo}bRVpr8aKXc@o?9xTZLEitc@k52KFuf?qYw{Vq-n8l<Fp!@U=K<GY*S{IA)Kd9FV{kOT8JfPQ0j3PRd+;zsc>1i%wNZTW*BWJ9%JXn6SG#%b05uI`|7f9>@>d5@IkBuzK~(q_Ti50212?((c2D$9DwR1LT#um2R@x1Y5wiPYm+@@w&4;pTWNg8+pfRIvSxu58x0?gp&3}{$d_Tk+=Ha2E%jUwLzc@T~%X0"
    b"_<EROLqN3d>gBFhf$@$ueVqazSN9+yO#8xZQU4?YAkI@^$y9cB!t48X&9(eb^c;)M`C^U+6*_ChX@DMSPUr<f#>3R%z<lji#JKx@WoFcV;hilv_I*Zod~}?<>VF@au+U>NSM&dj{G7Tg`jkV+Aq~EF)QK*U%QtOMj!aq=7x0!t3|jK@1h85<0Xt%LP+x0R=yBNAq`hMb#uDVV*x#Czjbf(7dXU`F@(K|uU?~!kbvI<~7!p^FFyI~h<|<|EmCWe*VlyBk%zmcYiHMNf&_>!HWpI~1a!mFbWYT?#H6J!wujB?>qC!9qv4!p&(W8<yWgR3m**|`QFKr$}I2FJ(oRJ3}Mwv7m`df+n*()ei*nqSZMJQ<%C4+c`eWgSKiRI^KoH;U_k$if7!~RvpKj@;5Lc*!P2D#rUYd`Dk"
    b"@rbadOew(IB`#OBCQMs~P}CiUFcMDuVVHO!9~wIIlYSF%*!KUC5a04k;NpKAGeo+U>W5TBSTuAUDjp8Nu3R3F1Mp1-l<HB3P*kN0nk0-6nOcREo-6K9f<`v8Qvh!uoV(1Y2(F4+K!t|!YxLi4rVp9PA{4#`gJ|i7>RzDJxYa_xEt}wtzMIrpPj8H7RpK7*$3xS-oL3y;*Q&AjWH{e+N%EyptnTEw4{eWUsf9CF9{GDcH_fCAik6I;e~e<wEz#ds+`p%)@Oe-Jny2%D?2&DW3F0+-1Ifgy0AxB+&3FbIP$+ab6cMIqN$1&AKw#*&*uof1*N0c_DE%j8D-*{poBfSjwl5cs=927pKlf<)ZZ*WTMVx6j&b0wq^+uKsLV}-4DZcftHMQo;PQ!4gxN4f*unHr%SiY1^>(O41"
    b"EKcwM;oI-4PK9VjW{P&kqqb@7ntk64m@GELj+Qt&t`VrTGPnh<Bdk~)Xj}u~e+>pv)_0H0*1t`0HH9#)8%u<;3dDYHTWIJ;x4aE}`o5&EeT=iVa=(1KlZVz`Z?-zLE~u<#$z%fJQ~<`kZ-0EqUD*RT`HNkeP6$~W+>jXJdfwy+>FA#~BzWS+W4j_k33#vQV#A39ClZUvV%;Av8t(~>;GAVzHJHV_9*0D>>Fom-Ym!X5=Iz`Zx2;;DhIGT9TuS>qJp4{Zy>+6ZnPfH(hn`0<2V*6(e|_);KKox;7W2jOB)MREg|iP+LVszLLVKtIslIh5RZ{k_7=T`XRHUoC)g=TG%7`s@&H8=mF1LI8nqW)-XrwMY2M%RX<_++6kGUy@V_#fP0jox2NV`JJ^|d5LWrkfBMns>yAp7~@"
    b"XW_4@in$TZ$77$8QZpOco+7n{-h>8;j~-VY22+=I+}B<(UH-iTjGXS5bRkEZOxH)c$RG<~V@tHEX8tCBLBRu5Re|uXcwS`8=1wd&ywh@>b`_v(P+uUS)UFMbZ0rhnp6B~^Xk~__cQBmGf8ZnE3Y0w-Mx7W+?A~0B2s_^%_KVljH-|{M0&C{%iI)96!}OBn6LB?CPX~)>ev9-e1UAWSM;h0xUU(#EOzR}QqN%Tsz!!O8LRD@?o#!s1K4JkX#{nVT+A=^hm)rrgtWk8R7?r`7!$^d}RF^wI1wDyOY}Hp+z5z9vIUcJaes-Q0%^ZcQ-#^Pr*MKd(!F!L+Y{}H#K~qkzp2~ub{Fgfu^I%m>3bs8tDTf-k2Hqt%8@=cU^Lg*zIa>Wbfi0sfRDWviHHgp(EYB%=cmrd8g?c=A"
    b"r2ncxvvJfd1l|Qd+T+n=W*(~XeS~RbkTK?&PFbYFe0+ccbL`N<s4}u3%(;v<PK!X8X7DHhoY+2h!l)+_BA}WW*(_q;ywIUmeCYvKMQ+#uau%fFFk0%$Y}XKs9po8*lbbCEKd-rtRTxMk8T&(`*zhO~GknLC)I2M+-yQ$%`QEaXwXH0fTbhB;%`jhvyI>E8DRJPjgu(R}YI2C4vT(Yts&BQ#3LxcBvhL+J=iUdmk2!m8$C$y7?&FdvwrFfHTm~Q9wj(u?Oi01;LInnPh$`R7qnHQ47!Q@j@25~vm!0i7<nD+uv#a34(0w~@0H~>;HL@!)*g`^+MS)klr3b1s7oU&@P`#?@LV6p(N4{Mw<nSKFKg-O3+V%m6q$o(6?-qR%;Z&x;Gj69+tDj)*P?YKQU*n)8cM`bqPFW$F"
    b"xp@IG=0G)TKs;JREE1cfth=s3jf0*^?Q~Iwsf0-zdEne~Hq!4Nfz&30R(BVG67nX23}`bfgcikII5{2dFuSbo>#*I2!!-5RA?}&5j8mhmig0b`Qbq^f;JO8TS5Bi+l5FuEJ{;$zev=@D8)%BcY&$|2LZc$SxOf1@we_9AJl8B%7{bm;SPTB>Zyy6Z9H^ipz_l_OM}d<lY`TQ=GTo$CH+?R=%Zb198prMP1cB0fUNe53kOs2rjfO5Sa3H^!d>gfW1$vr*btE8Udg`iQKdfV(qwD9ofz93ViH*KPo5L0D;8m}3;>;C$HeejJVGC}g^<&;E5tkJ}4izzRH>J~p`|rGD_YsVk1xU#m-4MHaRmVp?)DfH@Ijk)!uUcI@=l6RkS;yejeXWP)cJZyjpsi4a;ar(3muO_`6EM)F"
    b"pR%I#34f`4G!!M}u|9oh-Pxiq^-Vyja^@Plp2pJTQ`(*stjK|0)6LJ?3)(`My~5d(9KuVB`nVcAyuttDOO6CPB3&#M_X<nCun>b+Zth#|${B&_RP}Ae`2ZewHTSPUgy<0z^0Fktn=Q{|X9^eaJz8QbC2AlK^7TmkJL#kfKY%>U$wkByU|(Sh^P%Q3^SkSE>sXp*HikJDva+y0iH<yS;>p^lCVuDu&I~|3g~iceH3@)}Idy#vGHm+{gROC~LcQBTPq4}2RbpKywT3aa!w$z`L>Y+Qj1a)MUe3eS26=+&`=T5;Ya-$O?B^$4=OIUVy0DSo@vr#DehfOR29DXYb2aQlGy{OykY%GoGK(Yj6R_j<-nc#gF|fLU**wo=^{18}q`O?~^h!-$zkHE{&(%#eg@^61dK;Cs@S#i9"
    b"n!T>quH3B!{n^RAQ&oKT&oIsR!MW@5%Yw6~!*a&R%+d#$llZRl3i_NCXPR=C>`Es4v}+c7e3<sj-A(@%dR~=6Nq0}y2W8|E|Ep`2PV@kYwfDqHX*jJ$Ljr=UGmpOd97sb%zh|>7Jh|0$KXAsk2ZM_dq|3)W6v)5g5MJB~eQ^CIPdR<Kb{83A&M6l$>56*Ge+><H9Ina?Lz6~L^)|Y1(JyOCk}SdQCTDo>3(9G$6^{sg0wq&f+^(bzDtN&U&zZuJL0-%`Psg-^T1g#dq<Xyqk$4t5twD)3(HuwcQE_k%&z=cyGqdq1rGeSyq>HXq)_$nQOfI{iCg#xCzyd=|cWmYZ&_7`fx6d2faZa3_hegx)?`qk?s;p$Qif&T?vW2KQmD(xnTD<JtHM$yN+M{Htt?E!R^64c-Zdf80"
    b"b>5lX3WZD_b7OR3J_n5G<*nZ03BLKN4ePENJs$vKK#JLq{v7^k20qYSh}0kJQZ9^9-yO)6fcb0>#~F`E*G*7_L83f;6m1A$(&Jmk$DT9MT$j!kkU3)4L+pv4qzWC%Om60SLH&O~HBr?Zp}C3o&zKh!aLyD)7y>AUW*T18i{TSYy^7WezzwJ>t|4bJTH^F)CZ1>p@Le>bGGP)iCcuk?JD-o%D^-K$Bty5gBRT;5!%a<s=|$cbQf9gD+HGi&Nd(ms)*m=fGcqi<b&A)9*Cx;ZEBeAGYX|Xiut6kiRN>t#*-!5aElGfr?9lcox#~LB$H_gK+(d`T>IX+o!6!sNCx`Vf!HkJ-Aswd!b3~a^Au?TsC)3=Y-61%ff3jLTkcd3)co;9fksy^Vxiwkb%O^L1cI|Z#&O)H8c|1W|"
    b"9p8UDP&@z`r_L;5ln}{E{g!{XhsASCpe8Vtx!%Af8X<oLh;a75Q_8#GeSSW9hg5n!k0DRScDcno4@cOHYgLikjUpe5n7^JS6Znotxe1Q`L4IdhENCy1qg+f{s1YaZd7RlL%I(1&g7x%4TY9>e$xhXt{{)quIH2-SxyhFgi{MVz-=KMUmFZJTWAnt6o+K*)WsC#83=)D(Y`vYFCvn2%&#B)_%TU0@x_|3QJXj)cvCHSjNJN#1ca&OtmV30qTHOiQuXXM=0ko4{@*VRItC$DF9TXho@}de4*kDZW4RK*KVB8m^TjV1Q&VzYjE4<!;G-jc)NQ1H`R6=4E00?a-p@o*G)-V6u<jt90{uW+-EVfK@YeuWkltt{X!qb=KVb7g?C_s~&fVFB>H_!mpkR#>`dhZTEVGORCy6^p+"
    b"Rdjq+PLHC+->#p&H<`cLhw)~H|H~5OT8-7N{ifPkx|xh-R=bj*xHU0QX$kUlgm<mTOVbL3`_2Q*`&lCd&`qgFND69bVh`~5>fhZ9(_tsRovF_#EQo;zMcj4_-XdR`#2e|otv;jP)<K($ZHOW3tN&P}oWaW9aZ78<{POi30c%JEHdn!E@DL*WVrkHzsb+K?Le*xG{|YlI>LTp4KZVDXzkN^upIkg-49O>Ww1=W>#IrbrI9cA4G17nWJA^QB?OdhNFku`s!xVkJ?+Ao~^x*chSn&y7=OKW(52X{>AX)}B4>rjl>uXL1>l(^OZY|zA>N+0En4|~#Z5ZW%VoUDqMr8y6V1Rxq4L;oONlucS+;;jgfGU*QUu-a$8A;EBNNlooVPy~P6$(>vpX><aYeb{s@@l3$!ZB#-@hE{!"
    b"(>w?^>A?}a<E8*fQwQ5blcc42?EZ+xU?Ei%@O;P?Wc?18ke0lmm5u#_jC}IOASE7RFO_8VL8L48^>%~Y_i?_+RU!bZ0pD9EUG<lXUu^@(D)P$J0{?dSvr#^H79sWujLNI$pavz@G&U=)Q=u6agzXu`;`#?iDn*`cyN;$+0KXWw_v{x;?_O90V4Pp|B?}a7`eD48{YoqS3FcIYO)~_Is$8;?dPU&3afN&Fusg%4K3g~7<N0rL(YKf^3otipiH!l!2uo6p^w$;c(dfD?I-5B0xn!Lv7>)ncFBziHy}#3RWa|Ea&jknuRBvTn`-?q27!R5VwXnDhzyp;RD~hhDZb|xs6#5%*s4y}B{|}j!-$4cT`+*AmN9$894r-=j#b)Z7XOcF}lTp`_on*}uYXQvN_~+a)2#cUp6x8{p"
    b"74gzxQ!Zgepn{h7XRW{)XLu84)cQCyYi-|HN7cDpJ1@C9JvMtSb;#Zbo+ahtd5qwK9BWpmE#c4Czuwe|sA_;W?a45IM$F^OH9RT6z!I*Wum}VFcabcRuI>pKV!&U>i50EIORELBxZ%2FEjV2%qH1AMU5<YVtr!t@`1;A0_CYE+7$v&U?@i-79-KHu`SgrpD|k94k)yU281Is<l($r>;EZ`mE8-^_1!2MEwA|AN=<DCchYm2{5^}Y^#4DzVIdu>OEsvY~pp&{U8ms0biLJ|KBI-%VE>?I4K|6w#-SLOh)EmK{&TN)w`h!qN5Z(g}`c(y4UU}KEOBUW+J`eTY|1(!m1kQP*w9!3zUaea4Znov>;O?ac=%!$fge!{)2j*%PeSfKS1Vp99nx?4Q{UMl^n@$L_x=p?<mc4kW"
    b"bkPN%#!p1I90ULJc7257C$aj%i;4|yG*DI-Gbb?0G>^=?i&oSCb8{su&n-?b+F(`n-@(xZ>BVwWR2!3@1v(=7JnO7DiBvwR5ZbdPpqSED@}E5<dPMOaOxE`QNO=w<Au$_Omk_#TYJc^^4|=aGDy!c-Fk_$nUS9kwP42kv5rzm#^7%Ltm?V0#)ijyfze#YXv3eo6Ox9c9%nv)2aTIF23BNM+tTpjAN?ZmsS@eHB&bu#+^n(4T?K&QT%+n5dN}WrPYFaJOQh$L^Z8L~@$#5_uua7uE7l3Q*=OW$sNeM50a7oKBjL!pT=OMI7O9Xd1qO(&-sS9~jlB(~*@=TyVE$XeM6KZ%-FCR5#$m98m2G1yw`aZU*cGg_pRAc`x$@LE^Il>4Wn$`BuQ9#T9mZz&(RlX$)XBc1KVTB+t"
    b"5#G-9s>}iS8`ia^<JX>Yjm3E*huW~1BKmmg!CirpS89loy`2>jfZLY=^vV8AK_Kc)aGq$q1Nomrpe;GzOwSNq@wzAkd7!iWJY1gHI=|Q@o;*%qOjuj#DZVw`9t;<<AYs3PeBDisWLeRqeG;*c4mmVrze6u#SHTPG@H#6c1yp~-Z<(??Ib4#?+w<v4fOfp>EHWUfI+}^b(k_g+zI#Kqap;yzE?HCisBtY3L1V*JzpywYB+wIJzRZgZB%W4&fu+LrxSF#4RHe=xqA2CX*fHhv3lqpY!F3SOF>=wrL33*&%ow>**+HZsI(PD9805G-qrv8Hdssvn(3^B8y`B5@DS#*QK&INCo(kR})1M%T_)&Vs9FH0gP9<#WI^+)S+;4si>uJrdWYaJmt%hpPPCu;)>t49^>=*TdE6vP*"
    b"xNu_ZMJP>pasdKMdXTY<$aWG{gJkXs0wT*nqq4f9S(ma!#&s;HK)mk3@uZrRf|=24M-g<`A2ez7NS;VmYdI(>SF-n=lGnH|sY!CSlD_YmPO^A!l{S=Oj|%043XWq4TMEoa$q!UHFCLv*+`V&t1YG!sP`oZ@IaNeH*g~Ul(0!TX4#r)whG42q1U1_^#(nQ)ViM?=mrd;*AP_!Uran|2q*Ej>P!CTQ^PWwG3HTH-^G+&m^>b;8{D`p6^&pslykFWC7|4tXtNnPm1B1f;LvofParmG}>*|Ln!y=gcSP$>bt7)BC;xu>mTz$f87u6bOTeo#!W}D^e2QZ;`Dq{td*+G&xw?82Y><|*aUjW{gqi&aXgVRu#OPk3#;>qkTm}{Hwhpy>$bhpm)2Yq)GpQ|<gUO!c6{Z(3u(w-{i"
    b"0jA_I+M-I`=Nrlcpc&(ccGj<nzlSBL04>P-US605S?0l>Bx9f7daDF#M=xhahYfMtHkXLu=uDSVu>mXFS!IDn8wO&LdM#wBh^x6XMYKjYqB5p6afO)`!(^8?0^}QbpXdLaBCgMjmaWLN5D2w$zu|oyQ;IH>-%H#j_oQNz6-?axny?yOR~#&WRADH{t`_-6;PM6p71Q$M#HZ;<%C&_)*pPh=|9zD#4oDTkwGIGUR2cSpUf$fCueJGSdCu123r`tMO_kl<XvJDb$ws6cuC*p$=~3!0yA$|Jub`Qq(9R7dJlVNAFUxAQztNEys*mmfTgM+(1|p_WIU%fDmk~Va6sgD%3@9~5ASUYUDtgJn<LYC+6(7}uH?UyqMyFgdr!j1vru+s}K4wcbcKet`G=WV|iuQYbj*QJI+ng<{"
    b"ml7;3gM0Z_b64KGJ=~AJ%8~lDUk*1vZ^V@-2OwM_tPq3A?Cv+U4Jmu3@A)JD()fs`3F#NG<H?1Wuno6ujy}4@{(sJlPcU(Thsh?R%wzug{i;>ob*3KVMOnQ8;gb?-O*Ju!SX0=jW!f~tJor=sHVg(<1f4MtSQhgPn7k$yD0B16E>M6%^n_i5;~Ie(V~uc&BF_3mAoNZOe30Rf63+X|8m;zCitVpnyi%t92L6Ngju}HdEafsvT2beD`X!KV8~aVhKbU6%v)FJwNOgn}u?5yTOw1NkI)pdM!CNGXi>G1fB~a!(zq1#I#ZH~u_HHh-EKX%|4^Z=nkWQ`e?_HX*X%p1B04yqga`HiJ*OYSR^WzHQB80xzjTR)5Ee7JyF&CgysWMv$^#V_ybj<tEa6kwWZSw{>DBQ&oq@{xD"
    b"<U%+?1BmP1Yd6kHVJ^TzQRI&UF>V^>E2((qi4)*ugbZ-Ni(WS&(22AKxeT!v5!s$(Up(Zko;RKXx!(qIHeO*2W1fhg*L=>+KQ^=?hgYi^cCgc-`@Cs+#*GgcN2+WL2I@gT=PtyGYXNW7X8G21>cqO^0Gf{WK>1$ca}}vT6>-*aZ4o}BFyZiW>%!7WrJFH|t2AlV#laX(br8Eh2MiCW))rXyR<ce;JmLB?#+uMH4@5~bE2JZiv%3!1rQZMcML^hgB;zEOl04J!G*8-^zT9t)ywllZ0n*-fUV(-I^U^IBrLOToq_=c0Oc}R-8GN$syHu5Rih+zX62*esIO6<Y0D&VVjcmD#Wr{2g3)pF-LhHi1&0{=@ixqMdf-=B2C+-1+c=kXXqf<1So@kH|-=wiTmR0)(gsI>{S0Uw{"
    b"j^R()ALifEpBb~>uhxYz7beE3HXFN0?-Hzn-{!bJqrPGblju&&GV0p~o!pam$U@&x@DeYPXgS?}q<ZuhuGc35eyIc3rY_LdHWMDJCTJfy8w=ZG9)7!`yg=G=qhBctpoUx~TTlVAFr!ut$Abm_V+;FNwE4I+J&yEq&kqaZL$$hT#-E6oiu(qzEl%fB0;az3OOKIpbavcVMvGP^zWiZKcEcWn<1-k4DMIgmFNFeNI1o!J@MG;N;j8YD*iUYP&~;A}1o>ENEqU~q62N7`G-P?qNR9gcK!(g~sb)DsK@fWJtJ+qi%0vOgb~VhU3QIgfKDu`@386wx=qz}_ah+~mj^28r691M;b_B;<<g9@1{@|_ppbawuqg~2~PcJXM<S#p5&|vo@48(z)*Q^B{Nw$xCG+jwyAQo~TDt;tw"
    b"(Ezu#IGoUE2BDJ=K^|Cx3mJ6xUD;H~e-P{9pIgZMWw0k9Rcdv63y<1UV-W`K-p=-L#LWM=t|dnq%OK(N%%xr%tos08FlHa$gmF$Xu?l1hRHBNB0Ux>YSP~0JO_4Gb+=2IqVSbNBaz&^rzm3*I_eDjU9vxZqg^27WX`_LrBnTd1&ycZDThtz<U51hdkQR5<muwkP!FzdFUgtzrMGo<RbVEf-c6f+w@fMIy2_JkS0NT7CGpv2wF~Y3fR+*>DdOZ#jxxKphW-)Q@^y2ieI*?B8cr;>8@WK#w`qN{^nZYw)DRv5gr<UtNedrWcRsSGbe9^9S)U3MHmv)kZ?gIkB13>x&QhQJ;a5-}9E&0-(Iyl<`4p@VAOpEPza}gOJsVd_16srSH#n}Z*LXL4~KAn<VC;|=wAH}DLf&X32"
    b"&{8-3gCw0A7l6+jt&+0x{L1Gs$|Y!2z32mB1IotC34m68>T*-7;5ymsh_t_}WkeylfeFfK$cM3`!$W5eywpFC@;PbJMJ$i6>*1@+NeH4T4n!#Iy@)$C@kfFA+Qh>j0<KV}(nRWj{E-r{IlV}==raN^$hN(<pjY5iP786u?cV%sgqSqquH7P{6<*Ls_UKAjsDBbKtM7S&hD&v|%t%wS(jrS*%NZ%E5x4GZQ|wEJw-h}5soOeRW7=M!uQ@ko4oMR;p+6spkFhsI03N<v`FwG=cW(2QXFk9g+R0$xr8katzi3Dde^)txhIv5-3;I~Ul+xKVHgTz!prR-CFFjILtY0sLYB@Sf4@M|A`0~o<rVaqsMnu_qBGy;8FV;8oD;I1SI&ci&2@t+_glZZ8vbtE;469To9Gz8jes1LP"
    b"(|tHS{s~YxkiS1eI=viET`y~6)@!R2!p~tu{R)lvj0|U(vN@|VxVUu*=wiu*9Rr!WFcrDNz#ZD!`kD>30dtAK$m<&DVdO-JCD$vm8i2?7dH^b**`LH?ykTnh0mK^X`;8n}cC7cxL;>TAWHq)dKp;@oR_b!~?vlm$<1AIEmM&|<92AnVV^r-|v6^{zO$~`-C1nGyd|#*D^Ar`0Jt@aPfs}OQrLz<i!dnNxFKxfFbFPT8yzT#{0qtyY9(+)v+&y0Fu$$KC-hj2p4P(n}Oi6F7$g;Coy~vipu}vH^fGsUSU<(*_s?A-o(`(jS=f$Wnw}A^)n57H?ZBRyE<65|<q8Ao*VYb8`)Q?Afi{pfE4!iIpYJR+Z_^;g_Y_^A_sf>)JB3rdP37cUnRQAhEfkeV?WFZPP(688=NWS#H"
    b"xhaLmKUVK%)nP(==^#y~=s|5<cf+uZp3%fQ5QsKld-rAZbm?Fpi#${A5h#S(^IgXnuf%aA6BdRoEHJK@EuF||kbtHT-5~l9$;P!cKB-T~98;|E!i(EypXerEHKq!Z2bZ!1P+aB7)$jv(=0MVlqU+otfM!s+)}D8-N%+bu&Y7!t>ZFt2>S3Or(6tWhSJn_`rEdxk6}_|zM-Clp)j`TV5+zjnd~g(&+glkZ6S)d)+=^x>(C9t3Ld$^6Cg}U>Iu5EfIjf2WfX5C3@zvt~(hKF%^$@tlUY5}836e7lMx8U5wGv}!WP2t+h(^>{WrV`X(4Gi(BVq{TtD`qLy8R`5+0g1_Cr#=KE_0f7=;X_94JajkS&Rvc9n_1LYF55#mossD32DZAx&#~(1NOTat2T?QOk;&eVjhy;Q=t5K"
    b"v5is3%#8;xgQR*Rcj;}3nM@Qi%J*XT$B)uJgzC&xs?RSz#^@B<?iVS?dv=+MVny{YNHsf^uqp$7iD(_cXR850Yz(eR09ERev?ZBfI4JUUGs4FGaqCa1rJ#*6?^@W`yzx~(u&y=>GM^MC`P0UI+&s5l9|uC?Kz;;n-p>{LPK0=+<;)z>q`6*CN2f_1-5<^t9G2!~6A6RBpU#@Z7yp}l1(irW#B84OYO_j&5Ewt3vmn=hHZG5i29y?Yg|-(0?OMVWy_bZQfGX?TmE5cn6yZB$W>y9CBs-1oST9!n^<vZpDka}Kg4uk<<wg1$2r5iZBNggcG?U43Y|z4%Ve!@icw$mIxoaJ-&%f=3^BubZERKY1CEcY$+TviXDrP`|MA#_EiLmHR`Dr>(F>JBjCnnI%brpXo^2;dZ8$$Oh"
    b"3H1AhyCXWWC(h6CXrZVBW>BvCc7N57pNGq!j%I~HeIOq?M39-bPal5k#}BcVv`^*Ans8WzZ~>?oDL@6ELe0Vk_W}{(XaDYhg_So1Ej?O^1M0&@4=6=WQ}`!@(BR4gb+eOoj|RmI0t52gv4XHvk#Wa9vXBlG6<>!(RS}4IDqgib8|Nd|Jv{0DwJWETop&Q878hSdTdSKR!FFJCKcd~-6Xbr8`R9cklu^*&1g(*?W6(by-#?tOy$31Mi>8wAj>$V_?;UFWb<6HX&y|ReBIW5>n?lofJhwI^k*jb5%{TpwK{X!ld5U94=zQQr<<p8`Dc`J^%eS_^xUNBS#}h?})lrK1xjy=xk;(Paa=|c0{qOr|-13zlV>p+&gsdxWk`SVWgIi5*nbgVk?Mo4|Y%-%<RtKevpjVB;k<>yH"
    b"=A`hSe-DrSf}NXLBxSY=dg8<m%_-Z;kJ#pO?O;93jy-)LmpPq(ui;(N?$~QP0*E_pXkN~)5(A#&{*P_MFI~l^b3y*Xa0bW=(-emH=MC*8h@Uw!T2ERX|ENoR-hd-ng-4*)9fgJxbByAmkI&#-xw%8{3JG@zmU&0j>2|j}E!^b+us_%6hU}LxsJYO?-guxwMp?bk&w_r;;QS4)6x%w;<dhvy`*3?ayv|O=i%|Ei1FXjXaauOz@bNmBmqv_&TAjA><AzJ@Kq0#Jyu9nDc$-kLs6S-9Kjx!(?;+-P3W|(e`f4C3O^O&ArN#_Wn4M7;MI=5F0GBJ(HG_3MP$Ls!HsW<_s6hANSPmDbv^1hYZBXtuMMSc6XAzdVm%k<gQ_0FJu>6y6!b5XUDnr2G_R^BV)agSOCICJ_G~lN0"
    b"@0rh3x(pd^m4Ej`9oCSOIn^Q@7MsKF(|m2TtEES}Qm5FAr;Eicpf%$7_uY%^StTk(!hgknIe@iXI-B|?vCF!d<+<<K6d20we(y1*eWp;-v$|>SvnkFOdNMrL#`L`{V$>9DO!8<0%GENcMp1%06R}N{DDj^)r72G``if%HXVP`ZQ_lJ>#xNks&bvOERM%?H^c1Lzdmx@zWRi`tE8en8K+B%g^|5dYu8K5C%3}<$08zQFgVq5fWEi&ual-%Bd|zz0(<Kz}@~AEm_U-{}pC|p7ZH7t?^LOWgW6M2Cppr!onXs<tZh2<b_Jg6}r6RbO-)<B7_=pdxbZPh=SDq|aaG!5t%FNBs;8`67Iww>kdw(JyU-xhekJD!TL837^<hcs)-W}1K61tRcq9D@XJYUMPQmLU2#jLnNn<LM8"
    b"B3s{CJ^u;38MsF_U8uRyTlGdGVw+Bx05rFb_jHk~Be=i*?*kRt2lZ?Q+3~qfz<YF})bGP=1vyi1j3;3=D!8JtXg3X@{c1j1UWZN9!9&#KBSpUC;TXYad;iR)0yGE0qZ2jKIy+TOph=Ki4R(!pS3TG(p@?20wS?xfvv^bcgRC5i=k(Wz>u!&iJb-z9T&lyHGSRDT*0!y}I?(-JMvkX$FK^-w4?Cy6Y`BI{&*lh78PThB{f=zh0#}0yZ-zAMXkrM}`3!QF6XGe)jbOV4I5S+AG+4m_-e|o1VKw(Vp&z%I{OoM}?|F0Nw^9>f;M+a8hbBL78XBI9K@S}}1`bEEj1U#l5hX%!6n<b-W{0H5EL%=$s};XTdK<We9lq_WCTIxz>;Jqtc?OJe?<lElvd&70S(W^}1B6SQ7|1)V"
    b"7aN`W;8`5myEV$q?QVMC9Vwa`(Fb=rrAi32WlLlA{^Ds1`cKPIkyclwV#tk-fk&!%nsq_83!)SAXlF4P+Rx^X7G{vt=RsJG#(xAj-bKEUb5y#CAf^#d@%tw?h0R{vLLANlFudY>0x%8KW(9@>#|0DT$_p)VvtNdn+|2sQXGNJZOQ^K*qZ!e9zcI~_NVps33MEzk9cxl`!h89wOtHBYCi%GS+&ioJXD{i;dsC^Cy1aGO*#NzHba`i)Imyw?V=rsw!J0hj`p5q$H5vQY7(O^~v8FVWHCKnfB%iEErRSS@_^n91x^Ye{KUo)~$`WP$CN0omCNCXOu;$XaipoZXPj~AuOEHJ6JhfcVs6GaHcmt>oqln_PzxPwR|0QNwe8{uy@n9RLL(`6|oeBq*CVrY&B_=o|TlP_>dUU&T"
    b"M}~6eBM3SL72Xk0j-)aiQk1pK9B;9gVC*%#%eW;XDYS^Cq>UbP(dlaxjXo{isT3FnqPA;405aLu5EGVgAZ}D5(IYdyGtt_Hm5ipM!OhkHfcve(tPHzBVHiLUr5B0wDUGY(>20%sMkGjMhNYChg|YqLzmDgrPmz?y*@jU6Sp$4o0rqlPCu?In(`PX{qH7Vz8nLb={IcFqcm_tO0p++s&@zv2W<-kY9*D+Bn~2lj|0Prv;LwwQCbCtuX%N7DA3;n~8k1EI{~Y3Ya_laqtQVtPMbjxEx_Dd9{qr$B1GzK5uaY^fV6ni5#c(NQ;aXc6JA$&;8L$wOA#e(6U%T)G67sZpWWW}KB9hR*^}ErNbs*fhzkkU_Zet|$`*uflliac3{1JEeFGhK72Ii*3E)Ozqhccn|6KS2ShxtXm"
    b"c99)bF@lb~%>ewtrl}5OYqVfn&7T05-vxKNp-3?i-Irjf0lEVl`mH~3sy_$u>@ufX{Y|^X08WAegZ+S(rg5$1HPqt5JU=T%jL5Ej)r&G%H%@5@Ksj1-3V|0o-KTJy{?3^X9sP9^1&}$gvA$T@J0HN~Ar_bSls?s1xO&Z)F~NI=U33kz#l-X9thEp(A}1idjAHUQ=hD{<PP!vae@=j$5sl2!Wql|;5WyxSKW!(nItliUp(W{}RlLQ$XYXr6Pd+4Y2JqPL<ZIYL2VN3*!=G7Q8&%8Uqu8Qbpa$A?IX4BwkB?&umvFHV^O>~z_hr{cs4dMW2a#zkxU>rjs~bA0{_lzCfmllB<jC`(;~0moH?oZ!H?QG9V%pva=*tyT6$k12`JV@L>X3%A<>VIvzoY6<PDNBL+!oBtK;+oh"
    b"0Q>$Hvy|`$_T<=dC0#q-Fg{$E_~TFy1)_Ug-XWt<PSVjH_v!#uN+faDiO{q1H<gu`CDs#ryT@1+k+Po?n#Im@K6GsOR4Efsp>gZ+CP?A1MV4Wu>qB^YHBgJjQ?LR7$2Kz7-RxaoT$TFhkUZXT7wBKP$tM>43M8h4h`SFLvtMLNZ$pk>4GX?UBeOx%;<rT9qNiyxtGdDPrNvyXqFI;8v>9H_WYDvx{?u}I+_?xe<<VLd&WdTv^Cjuq2+D4nyGgR@OV5Kl)IaqFG?@r=&G-2Ft)qy?MCdAw)y_$!)x>bpd`h6lmmn1~pQw#v?)wj~Qo#hT_VS!s>ph0vmLz<CxTHgyZpmS}$*RTmMAjYR+qNZznOLtcC#XU5(w_I--2%%I!T$rGdfw$~h1E*l#gUV=6C39bHE)<FS^u58"
    b"YQRMxWhMJ8^7V{E&Tsq<RTdcN79ur*)iy?6(A04u8(};=06ym+cHm~utJp8%#AtW)6VA+MKJENOdk=<6q*$n2tkT(^2;?Aq)UYmr{P+J&H)$k3e!4&x-Jb33u<4zY?6{a)t9Z;HZF>xL7S{Nzw=i%Hv4GDt03)u^$n)TEj3o;dG<c1Ay%xp3|FT|!NbVROt25RU?;rH6JeZcYEOSMJokma7Z$_4&`e$ZUbgHdEddWe`&5CW>X46sV;|8i8J|-yztGt)VFbX)`%AmX~V8f!-8eF$akCsq5Rq4sei3?(RQURtt<xgf?$q`FrqcVCyTBM-TO22bBUP)O9DecK)iSEa;kPM)JVR`i^vxSAgr!R-i{Fie_U5A$DU#l_6{Du<#$%E=o^12QOw<VD=1NbViSHU$#vTDf#ftTPQ"
    b"Bxfhqt0xJDpNY6FN5{b|t>t#i@jk{VCXy(Sgjo;JE_-M4w~n?9u9zM`%ynMe_;ekjldf>8V-Wc8P%`6=`sueqsJ{yCv^W(BwQCFqxjVxCkJWg&pdC4>F@KQ!XgVzINU|=nGW|(3=uWN|%V6i$Snh*GJ@JvQ=&ApaUDmesC30xog%htBSpii;QgE&U^^(hY`y!+>=Gt%SV>f5(`vtAjQ~xIG?G5%tH^kN$jKiN?c+G2ZHAFzC$;`<+fVMWlwZYOr)SE+bO5gE?U37;B322H`;$_QLC>ExtLv72%@ca#P;~+vxz;?oz%gJi>{FsqhiFW?s=qOX=6?s=+_$H$FINER0OrT<?Otv|>bfV1oN|e1V9*CR}Jxp^h<*7BIi{j4F10gfHk~l;MJgaC~@|3uJxLABK6LUY*!=&@-"
    b"1`Zsu2Y!2g8lU?!AkU0cUQv)Kms07@Y!40?rhdj8T#E%(-GsP4Y#V_)&fpeY>@}C!cb*e7Eg4!MT;tm$iI@GIMUj(1aZHkh8$Xpq`>F$<tQe=|c-YXFi75UCfR~|V7#F!nKLn=#XAzJRuubC`q7mLAY#;@?#aRK;s$?1G6hd4eXdBY56?=rbgZKw7FHU|iH#rhgw7ida9ZAY}6;<k5@KukX8`6F$j*0V?Rr#ucuvROk-0koJbmTE|gK^%=!kZPMPdB+ms=1}qWLe3EKGDcc!5m0)K~@y_rN=-0OuW_}g|pww%-G|L`nEz}XAER{(j>$aB4@2LDHZvJ4KpxZq7^kw=_*t^M&S2%OF@nJv}vTmBBC<o%EjOaPCe)D$16Ddsl8J!RT<BLGp|ww+h^QjDiRUsz!^UM$K;DN"
    b"zDbh;3{>m)E?H^Q4GP++d1G+W*Jc_|Zzs`^-U_Vs=1Fz@Bt9IqLnR8UyEc*94LtB3&GR9pa;NqwvBASQ!$-;BP)4(A9Zsc_Tug?d=G*mvtC{1`lHw7!Y6FI*wY%9uzV!rh%pfc0G$G>dgf5EC`j(Fh$d?X~8Ysn>WV2;ql<FuIbMEpaP!p()=tTZ1Z)d&qfX0-jw!$1coSu!(5m{l!EOKrMOs9^fB&V;PAq!|R<24bC9DFt7<UBY^Bx1~pDt8cHy%Dr<-%IcjKAJLqDwqszf=4*VH_D;`!!01Dw&B8wKlHBorb|<VTT|~8_p{z=GzVl@GZg9bQG`+ugOP|#?lK6XA)c!le0zrTQ-qT?6<`&-!*hGJ&HcgNLQUaGR4%)=L}9hmkuYnW9cVR=n1}&=WETKS0J3F|UwaPL"
    b"Ed+HV?J)?}<;Q$jyy}}KQZBa?HxR&qW=IhhB@B|%@5No*B>s&gppijb!h5waOIN4uG)!K&J_XT!DHz(VOqO|!Ma#As28Pt~7Ne){o5WS>HAmP*L@8N1?-n9CrNGL&`*};4t4WH&=9%qmmIas^QJJI4`bpe6(ncz~(3e%uRD|t<z3T7UBZx#>k&WX}&+@@rQ1(NVHo!VvcGGK~7C8+VJWJF_cJG~VhbuL=v5ZYQ{gqRr$J(LRgp|je)x_njB7o*w6P@nBNoD<Eq*pW6k4KCRZEvR1sCooL0D*RTnK+5~pPYKPcVq`PHHq-vTLcIVvO(ZP5zI;^KSLuSQ)fS=HXC+L^Uf2>{wq4)DbC&JRaEtzlaTsWt-bpRgO8N`R5-}y{kHMA7-=pH3<lYDqSY2@5o6>D<9WASus*#7"
    b"-Eu^``)LL*1vLaA#6r>paD_J3tah-0+Nf2z7;0>J5g`qBoTwYBc8F;(30rSC1x&62X3le_DcGgKo~R1V@7!$9OkRAJMahR$Zpogau$!;b@r=HSq0Y7<&7Rw<*C{dephvCpU<uIq5rPdMKAFsA6bS6#-17ZtJ_xr<)KNoL!`l#EIN0a#<Esd3i%V!ggDs#yz|)iGY4tpT|5HkXwzoR7eW>I*IbZyP0K5QtE~&XuRB=MmDUXgZu$4@Z=#aaSX%SBvH*5-RtE3H$$~cF4@R3$J34IeC4z&N*mii3r*Nx?6wTu78>U|mH6Xcg&OZq!h4bADU^RO!D8So2Ig8ce;_&7#cFsy9|us0j94L@9%6!oV5$a#&(dvnJIQB-a&c8TtMJo}IWSSv%N_2++7G}+=A$!Cq|wLo8GiUeQ~"
    b"+%?VUjVev_W((&MyX)-C;q6aDH(=wV-D0%f>Ojr;jCR!6-T(eUt%ZRrIeB~YRtajU?3#bl=z``dn}$()Kx>ggXKdak0z{|#YMaFIlWh*HOHknrpU(NsVvu4<OQ2@sPTCs<AtX!h6f5ICRuOwmp14CHAl39o9~bM;3BfuC)b?k5ac3h!fY}#Y7pTE@jYI)}cjf&ytDkG5iorp6X0iBh@Kc9w^BNEpU7u%9>Ni=w^=v13dvjTf{Pk<vo^c4Cbf-Pd(z{@5UDDhnMDZ=;GbdwKdjXENWL2v$6a^YjN)Fyn2nN~;&HO991nU%aB~@a9VqQcho!YbV+zoVqbFeseKamE|o3^OWveZ@$9kFR~p6x`Q+{cjFkWdo2YR}kHH$<UYa*NEzPdv8+^<8n)aycn8^2IPNARIG6aM7_h"
    b"UR>B=D~S)?)g2dUt6AT?Y~J-w5LRhd1pMFxtGYn^s5+7gW=+S6KlmSwwBjRS1iuK(x=ui7W{QWJuA%Z|4^Wja<u&5G7E*rGV!}WxtlE^}hUia?m{h97ANbDc3Vq{%h>PaQ=x#i~72q7MB5Us1x(}2RcB@BuU=pj#%W(=NFsi1`8lz)g+m!P?C&s#Bp<(YVnHXns%D)M+2oTpFpzS@49mz+(^QDuW+%#7@d%*g8s48s!0c(rwpSEIa)eW^dm=ZxI|7srdWkf|H+Z(id$$#$sy^$45_6v@==lXRJ3_3l+4Sf08qR8}s;pZ3SKrOo6jJ~sHlV*iH3B14H4eDK%fL!_R_?;#13czvVI}%?^c9ivhAZZ_EZ~NL2mFn(7U{2bC1ACD}qrfOtPf^LtYn4GDzYP@lvPs&(YdDXW"
    b"@dCmb19pj;5axbU*h@^1<50=hBi7ClK3-)WvbhE_&To3*fv2eo6(Am><!m0B<Gm-hZ6&nlh|>o<EyI4#A%cIEF=CkQ3sDh6Ow2ATG*vmzbpva52O%XP{5qp$v^<bV<*LFwe+bcwp;&)bg>LqT2;4_<_z1vrSEg&o-L)hR05F2&^aRTKCMpYL0_>v4E<63lysvF?NVSHFA>v#ORiop^s6&Vj=`@n@*_NIB%aS5;msF&Zm6w1Dd6(Th$@aGw>l;jBLwp!gL9i+=Mx4~6lG>D#)~=Zz547&GlieK@JI>^h!6Pd*N~V&s1b1SHUbXjhy9UpQt-WY48c5@uZ>%?J3mw{IU<;s_{Bmrtb=L~dZUVb;a>dxRSH7MRlY91kZ|-<T7|y)woi#o@H`=)Dl*q-%ZavK9=C^;jz>?xv"
    b"Bj$zmm1_s6l70;3HBNrTItTkRzfOEvbXM@azF7&256oeN8c{;dP?vJ#*0Q?Wlu<pu6k18Lu9_p%)l<CjFa04!k2=U(?OXKr8Y#G{lA@il8Jb1NXpnmCB9>Vxv9IAfKEc|e%_opQj9d%qeESt>j++l#)4lR{)I=Jl6HQ*4+(?dde@PO_{6-=rzRRbl5b+P;v8h#IK#XcsPA7BXL#ItD*SFegfl|dG&hvsi_3o8~)6_VO=>wdsS+A-uzB*R=JZdY3b!=VC9-6W`LJgs6cI=|JzfDK=a&^U_WZ90mDxy>00_7AC`QWGr&a7oGj3pe&drJLsA^*{8))*2Mr5QRG+0Ts|cf)9y;g9R8#~AZ054LH|rTAE5qVUX)l6je{*IjWsS;o*W{pV&jhz0-+nQY3gXkl#$e#N5d1(=&B"
    b"^<Yv|GPmpOZVIKa)H^%tOP|a;pw%K+<PpYF_!12wRno&-dk=l%%;0Si^0<XZwj5t_|3LiRX3fYf;PX!J4-GPqMoZGL`39xSYAv1Uy-;Y2ak!Td$PdJIO%HbNqpT;q8S<?pJaRA7UIoI=Q~3Qm%Ji)e_GGVgD(f%_*_Ytk7+=Xb-(d&|)bDVSmewJ}bp=OF0WDbg#=Y?;TL~+<q~*Z8gIQ;Gom848kG7_xzZIk={Yq1lFwC6A?9Y*oyYWCa>wvt23QO|a*kg{>9Q}5ha@#qHRurQ@=0v@($is}Jz>0r2Nb%Y{B#Y_453@aNdL#f4`2<wNmFY~p_4`5=13i5PQiu{1HD5$~AtYSJhW}Gt@L^d;h3<ngZN%N>xX<~}AzhW7+PqWa-n_{%9CBxO*C&kb3KC87yo^0j`<=wT"
    b"`UzQsX7H$w!{l-=rC0y1in0fyUwWx|bZ;1!6ON)^OF*PJHh#skcB6CJj^iI38SsxWqB>Bl&ccR#4|@SO%nV8EbS4m@6ukLM2|)R3&|$Jz4NH^oc_e{LjeYrWYY+d?*IaAV=vtc@$5xFy;bGzd?bs7DjZuD*g9Zh|*SzGK6w@`rrcU%+aAd~TbPpNWhU|3bv$GES;4Xd__gjYQ`W{IG{J>A8$u5Rnt%YUsF;=YwSbM+(3ZEC8Nb^cdM3N&@fua$!aG(41q_33Ea8^;f!^@?8QlAov8YwKy!aY#d-G$Ky_bUjxKlOB13R@7|B!99|0=52&VZ>s&$B6ztXE&5{{AT|WI`}!-u6%0ZTi5ha8B5t&!deN>?`vKZ1(s<udZ?s@hc{Nf=W6vL9k|)1j97E-g4swalh%o4fCK%*"
    b"Wm@8_2Pm}X$ZKl&y+Ltzgvd;6vT(!21eu$|K0`WXOeD=!exeQT1oS01#nlY>fMo1h){-+LlC~2_dk5&fBb)cE+CE_Ze%C#e(?>a68JfWdVIlxWi0~5D*;Q)y25ltkg{q#iq24;vj-EZ$pLb=&?6!*oI3F$x_I?O>wS*m<0e&0BH`|VX%w`c{a81l5+^>I%MBeHqHTTWWYLMl@iz)9lNT`PXLFrAed&Pbu&eYyHpWktpF?_Kaf@ECiOr{KrrrVAqr<W+j{^7;j-YqMK4@fxO21tWIs|7D{RYW>jxbc@ZCB;l}zEWf~J+zg<i2OnW_E1}xtIHHkM=l}glbEQo#ut^E_1BM@5orUPj{`hI_Ou{0Ra^Nv30y-bs^}9-mP+2S4GCBjRQ;<Sql%{X3>Q=pC&!Wg2*Yhf;FAX9"
    b"^y4frosQ^tZuM5fw~AvgerAM9-+CS73dQ&1aCb`oetJN%pb75rMAGcK9}K+5Za`N5*Eyq=A+hS=^v=S+PJ$HOZ6a;fxb1U%PXENunT-XjaG+h9l?DAkA}D1#Z470Hu3#~B5_51I0>7&TDQ>mi1id!$Vg>1k;5B|K;Diy1E)r>a&H=vC{$Bw-)kq6AZ55^%it&9uFte3mP1jxGLE13BStY03^Nla%(%f5!%(-^Al|Lh-Jl_P7gQo|lzgh}b<`6;1AN~@A=}N5uVJs8@dnsXiKRq%7tCbo@f6%tkOjS=dy>E+|^)AE)p=UJN9(A$t@~qc9xzh2Luk-seBx<}VtQf=#1A<uMde)hvpn(86>>5K+=^>QqP*3wgbLX|NIY0LPfZ5pyOdflOq9S}Kv@sS|yu<RTM0n6C<-J1)"
    b"{1|<*-hbQ~Dglq*R3bX23Mn=Q1W;v9s;k6|1l#=|{@|S>LmN{yO$!non38A@0$zvvE&xwCu37NZj@7)$n^Rztu9z`+(u4~|tUk&X*-3ZHUIuCmZF)i%^{B$nK`Azqj{1na%P!(a6y`RLm^p$@guylcZ7WdmMG0DU$drE#t}kh_{DH;j&b6-Y*`h2|TVqcW^YKHcO7UCz?vL_fcR)8hlo-4SM}xJDm>s+Z#1iia&IZf>Vqxre6+JHkcorx$_Ya7Ah4vli8L=2F+@?giK-fD(ZmV2^kB|(E4I2Mdg3adCuS<8Qh3%tEG#{ZV9R%%eQRk;uLjJDaN6{2stcca&JrzX^Pw|=~ItC5^9|?10e}K|qnQM9($gPUQ!W{7}#=@e#sE4k<xHg;x`uf#IvqX9}x1w@?0>8<n!(Us!"
    b"le%WZ&W*Ehdb?i+e=im;NJ3q&TYNvs=vjlJ)qzklRoePBnT;UgG)>I!1K$@5lEli@K@Ip`@9xJ|-}70o)0J5utgkMRVkz@x)Mr%y{fFCBnos{n#JTG*^@PB?ddz?k*)P-Qv}t1axR4;@-P^<eSY}>NvhU2DiaG_+qt1fL5nPH85tBC6!#ofNWY=hgxyq`MSgkDIi}|NL2-td6v)PQi&TQJhEl-XW>TS~n_bDvL7xhbBl(nn;FW#i0x9V)Iq0|V0{oRcFkfnw5f?4GOtbjB?KsK40gf17%182Cf;_db1di*ws?Ao{J4-K`$ru>FSgE2O-ObuO(U%6iuWO&*7dh<8PH73E6`wp@kG45^QGd5X54Z9$&HMmcTgO}qbFje?<q(wTXCCpYCGTvHcmxSTC^7=_onM~@v$ntVe"
    b"!oz^hiSTApo7`l1g&O#mHx}&``^x|q34U6Ulgs(|(Q1hYBqGFj@aqTQYy=j&9C}p&k;om!&;>n=Dz*F$x~76>ff`Jn9bFByjahS9smOmu2z6&CbR+xzTFoS!mOlm>NnbP@%n+$K{<H>U!e60xvaZvjz-RPu$S=1?3I%5@#jL0rQ>58R1^d^$AC<q7jH$r$gt-^2MGrt4T`IYj>TIk!_QSRPUir7{qS32cJJP!tHOAxdy<M}zhdoXNaVNHLFE51<or}FkdIh*VHh+?k?kvsj8|OoZhQ)+>&Kq>3)~**qyEsQkb0(!xsLYTtJ)bGFFs=Kh@m9^L2vmP1ys2uBA`-nOy!GPk?Z7TMvF%|GfL?DOjJ!R`xi32W#8(Rh(mRY{xwRsqk0q<2_ny#$ys>vzR>JRQ)|Jp^ZHrj)"
    b"5(AUoReb9TVkVEtRpfUyYRX8-ITtGg4WSVdY^V|pQnd5DWHU&{r4em(m4$f2`w)@dUGR6g;^iNn43WUt(W`6KKj^0-onI)L<PLsic`{(cg8Gb($8L=QPTGGW=@b(LU;e_9lYdeDa7EztId~r0l^)69dDkTY8_=}v==Urtu0nJa2@zp)688U^E<!QpJ_4JstR9iRx#`oF^LUCmw+o1q)pUN5lT|e2%j&sX4YG}JUiTtPjJWkG2u!l&_rdXrqq-6TIHId=5YO{ba<-|;g~CfLkrcyZ5!ON?`smfAyHZv31^rIRXiJCM7nuPo0Op{oyx)baAw~8t{vxk=6e<{Bw=xUrVASyX&eyG9d1VuWj}l@Nh>^$WPQXuM4a#Qr@o008x_FgUy*9H{-V4jH*;SxwvJ*&+oNsdY7nGD#"
    b"Xgo@fGrB)73M)<TWb;>J=0XcQ<H=g^1cJ%WXwa}O+omDQz5wj9hlM1>#?1+>F$f>D`(2TG@9CyppXF}_uOVtS1tc-m$~A*Uhj0t*?JfJV%5kW%D3vX-GDG{aG4kwWd%ee@+3P#-lNjd+5-*6EiIo%O@(ty^gkXs6LRFZH-KmJlDJt2_1CEng)oIXC@+&a~>=q9Vfry$qW-OkWY?19bKUzaIno_ZV$CtqmyU19VidaQDiTC<~D54S;#Kx&;t`N0GFRfcb?G@nWkXzOf(LDjF!{;O-;2{A#-ap6)POq3|9Wmd;_{rvg_*X=ud6H-;6!?dwVD6OUso%?K8Hbj>C~C)s?Oi}F2ZUY=PqPlvOaiWn*U!Ip)Gp@y2*6tyWnM14p;ByG+$+OxWOcDW6Xw(y9AA4euz~87UJB}J"
    b"x71a&?(me-x#h)Ebtq={bAptUBSt7Y_dp&NHKXxLFU(~@wA>ZrEY;m}b4&pIVvWrlL#K6ORA3=*l<2;ghN_u|fM$JjdG^uit5EN_h{+#VFC)~d{@g~~62prOxMnokS~J8kU=d!GW}oytXV(bJ?A+Uy7B#GkMLxP@gkD)quy2c%QHZZvNSXHoD2D*w-Z44ua+8E6GuPv65pH=5qb5DuhA`&wl@(qB&_4~)%8t$7>Il1%Tt`QwJ+-$;ZnHWa$F>%DI5vR4-O}O4d@T=<vCq8C{{OY2_c6$}>UT0Ma^lVRoN=MAYTLLt-<L;Qy|sgWc*76C9MeutJgN11gAk-#?>S)aM3Ry~w$s<~=53K#WF>)oP&XAZPP&iX|8h00Xf0UkrqTN5YH?#2X+gsGu&s$4k%kdekv4bwQyyEq"
    b"0b9YD9W0tEoI-;22m+$e#%{%vCZy|jn;4kw{{F{v2@i!M=?rg*4Q70q<lWTutzqwrGJcT&JR`S;*qB5ti>Z8DeR8b5d!x;8C?{jyKP7Ce)E3(1*=Ayu?p?LDTO610oX`12TsCogVme_e*{KxG(Wvi58zjFyy=b?I+YDj+mh`}>CtQ`fOvhtSwaHpIy00YDem_uRS<?ph()7Ud+%6hjv`}uY!h9^URu?`xG@0Gpf$Ls28fa4bQ-2(NNVq(65aiwvSUu?!w=G3tzPSrFL*6qQR<yILDObsNXTIaK<=5z0CAA_G(%Jd=f`?bbId!-yG|9GrrhJVD%dnM|CEwbv`l`YdhN;fU4PY^|SmcY*Zjpt=F;Kpq*Ms(V961&9m6{(KXf-5CK`$@3@7{Y08i8|bpq|YOYIUamb)+9-"
    b"Qm)t(Ba+(6MGLiwrd|L!hd}FT$sgH9a(F3w!x_=Ud$ex5st4udTfxVqJVJ}%r_KafRV+>#`G>i1c#cu3GZNzU-8R5dZ!?7+DGyDas+a<Vw)I;^bW@7ohQb=?ju~v1y>PUX(E7n#N9O8ErUM#{?`69jN}oVi%o;grNMY0Ktm)A_d6k*{9PVxvSn7b7+1#`&`9C8IL;#n<tEDuDP%?&WdFbZ%ewuTisk^-kSVq8v&||?k#67*Jsp=H<p9!Uk=trV%V(q{7mxY%0a#0@rHTk-y-9^hO*5lr1&Vav|f!%_9SWcQJXSOc0g3Ln0mUoZs=3bxCz-(79amrW}G67G)5a3}mJzD4#yrKt;Vz(OD`fye#;HLW|0Z3oaHzI}TK>AYcMY#3RITtB)4i$OvKh-!70<*loG18%=uT^w5"
    b")?Y3@6+AIKmBT_P))XW}@mudgN6F>fVMD7=uS_R-Ep@KdpOb5Bt;clU&x<j9uWM07*Jmkz;(C|f*W7CA>67%fAj?``HU+5r_RJ)D(;MqSYGvT!2R~14ZCCa%+*0+?*c;&?nSb<vHk^1T2Lo@`yi~7J02tsN#FTQAlIFmuXkixMl~3Du6GOop+D^N?-oQ(RGpuwiRetn=K6tXhr-zh*)%Lg_82*s~*df*(!k=I2hr}*}$lN&p)s!^FK8cd2k>N34Ihkr@@;|DALU;0OCII1<=-<un_P7gASF$n(G|7JwS9}+O$^=m-H^Cr$2G6*(1HHY};ej0Gd*dbGCyO^7D{IpYz=Q$kvX4?Lez_*PT?+X1OB$3s6jFh`R^(Z;@1v8hQFZu)1)LZu*iG`z=k>a->`&`^df@I0&~7u-"
    b"p#G3MVn!DBii^ff;y<O8qhVa4R3t?*<EjIFA_ipyU+*&C@j3EL_@_fLNI$a51;v;$7ElgNN@($pWjl^&E#I3G6dJRe$5zdnr&0$r5?z0+TCf0U<Mt2u-8$H?i-+D?n5zcx<Ueogt}U*xZrN=TD1<31%N-Fc>ys3tgAI*H&lkc03*E*$s9lR>lkKII6UH->guR^5`C0DzGP`VVtijtb*gnBfF;UCcdk1xO=?l?G9}8jnB9g}fs+|0#=y{XgtlALAMG!7DnGepWS|H_>XtC<FT(RdF&0zb%DxG&8+H-miduY@K)HFo@LnrMZ5MHwu%VOm7Z-DP?*r?Chu;Yp9`DXWCSo%mtNJM7M9T)OoTJ%g>Ig_ZDQjQ_rq6+s-!KtaCbnjlIFON9>jSgzp*aN_``YJDi>ze;fNqc+>"
    b"HX=b}g-^@~B#nPee>EN7Vhom!#sIqI3=mmZPWD&!KPfE%=NWatXY@nuQEWm5SqN_7W=OPfRi4`@g|BXUu-Z_6WetQgTT-%PfV)sqrkbK0h*$vl3X&BiiN5~Hn4ujd3CemL^qlx<jQN;dtRg{CG87knAb5FOcx&&uME$mss66tdh7_WiPN6D4>>wnc(izr81<jnKEz_Jhzqzq$2x=)dTxN~A;a&%uz&e;hX58PIq_yd0CrAtvg!DE`@mkIUR&*;lq%mC?-m>d1GA0geWjGn(&fdsq)lkD|f%mbSdsPa?pP45{DQ;5!ewGU=DK~+rY6Yb9V3GHSv@XmfTT3`j^rtN+MVCz@VkCSnx|J57a~eRv!#70LzCbDP>}KFEy9Oj|cA#B0M+PX+=sc}X#Zw(^uN^Dmxmk(67}$4D"
    b"=I<*47-}`LCbnsu56laVm%ueCV$-8sf|<zRuO%tTKK3sVb#e)NBDhjH#KjEN(29gDIxaX?FjkBVNRjg2q#SH$c~`7Y4gBuGG$E@0Hm8|9+?!_A=6b*>760&zc9P)rM@ZHLRza3-lWS)DQJ&|apeLlKW{882G!>uuP9Jq6hobL<ImZnpReFOZsW^hwaj0pK0HgFJ3fVo^!wqerL7a&Ko=<d?#dp+FtF%PUdnklbJedB&qpw&nfgU9U5w1lJ7e>~~CUomjHF=KJg3)a+M4brNbaf@+lTky^52DtAj(4jcNxTzJrH1zc$F9IG3(*TkwtSxzC7*xc2SL&Hd$DBTHg3?4rOaB$_471?S~1P&RVt1BAnJshBgD#33%H9rpAx^Y;#JkSBu8}L?{1ohaav$O|6^$mkij^lPp0NA"
    b"#%ZFmsVs}INr8duN4?fN+m9t24(FCe!}`FiSV}c5`G5`<L<<5!&&@~h0RPsBiLux{5`Uo1=rjJPLxv<INF+o{Nzgs<4D(4F1c&BT_q(}H_~}4EJ}4ef2`C@)@%gJGXij4$qi$<`2ZpWW@7J{{7w5+!J8kOEQKI2&Pp_~|OSd5Q#(}XM^|a%<0$;N$&SXTH@*pal7wmW5TQ*kDJqjz>Aq{4kvIRIENK{qaT|9a%Z6jn;_CTO-5>r_A$<KFPwqa!(G5iQxm&RqoRLg-!mp7$q{$MEEW#I=oP$}h){j4z-clmmWsF+vlJ#q5T`WBK6Iz>hmlKCjV{8ua^U*zIf(ggmTlE4Q6W8*Vpb`C2<<stezO4?11vXVAg_5QNFxI&n$T+%2c#HSf8Jg$%5d}}r!{6#E_qjS(MGf+db"
    b"?4=5y9j|~NCHQ*Z3;Y-g=ftL3fHW(jh?de`A}=q&n;zpPT^1~#R$R_%tF@2i7P5RC#gF>PX)mT8$8){AgZp#SYX_rt&bvkfw$r#g^9T|RvqqW->!qJiKmY&$`e4D!K8%B|00G0H0l|R^=hgD_vBYQl0ssI200dcD"
)
H600a = (
    b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k;ts1(0RR9Qa2YbY86+v;_r5JlO&36vARlmp0tNyFS`IWclsBpp`m24k3abn*W%gsnxH(r8hMhztRVaFwO~XP@B8KZBPH8NMUF~A`=RnYcPDYJ-!9Stb-+Rdfw1r^9xSr=h<|0lByCbYC<}Aw<o7-yE10lH_omWK(kkZ+|j8%!R+mdqZ$-}$u-i5f0g^pXKKkzCXdRUo$i)px}yt<QCGuWfsb7hznNyU4SXRsy7O@iY=+6&yrS!)MF_lG3p<y4va7Hp|9JipZexLlU;O}$~!=gSF3{Hb#~Nx+M;^f2S0wOt7JISE7dt~Uzyy_s7#quTiLFxa;K)blFPLbkrh-h8e`anxh%zVc&Q{P>Q;%KZx-pJMclMQ9S|bnTm5VVD|x^K*c>"
    b"(=Sc#SEi3p9LvyG+Z9inM!DInp0aX;eh;B{ouGm>6@7g`(neJ>gbzNkEpZ{GSsEP$I6)K!vz@jMtEm>|<e}fT6rB9t%AR(WuyG(ZGh4VRP%^Lnafhq5a2F<aj<?=7ZRM@}1HUe$7<bNRoBloNuE4<>@!C|ZX6%jk0`-yjhhu@6q3vec*sp&?Bk)Qzwrz>dbzCWK!WZNayB#$*fAfj0^ARAtchw-GsZwC?Y1P}hFGz39Bm5P;7)dL>0>7nNv!zVjVyUoQpxFH73w}3|1vyS%BUn7el1kkW2HDP>2&kaq%dT0~NX{GT{k8v^(hz69WiAd@39QD-o6;f%ph1e(vs<w)3G2alH64~F%ajdWO^lI_mO5$zF+|R@Wrd$0+7ifeelq5VQpV|5HH*Q?+zFq>i>>D}tQWILb|geb"
    b"j!2R29NbK`tTd79tDonezuGFz^y<YjD+zEVL*DEtq=Q80iCi!`w*0h!if5=rzB2SGP1jB2Skf9h3qxRwVPi2qk@LU*89>4AYGnTbzutxyk>5g36(`})yiInP!X|*xkmyYXPadu*c?evB39M*3_5y}FU2&tCz((vvrR!8DDZwsQTA=bf?!&qe^6-#ORVIK^gJ;}ZlX|sYMQZ+j9~)v9tAm!W@vWjM4E~A9r@Nmq-pKjn>Bwyck{y}QUUO7$0bb*=D)EXtq9WW6YoKtB{CPF#n$Xks#(-=#nkjsW(2in(niSeokdL(JS3D&c6#uq!^Ur$xjG(p7vq5NF<v|@H!lR{fcm1)n<_?5Ds0V!l+3q#UW;5?v^<ot6!Bob-RUGKY;<rT2Ua^+uDJji>N$UXZLoF`<>m#s8fi@iV"
    b"@1Um23Xd3$;9zOB2s_p3Cl&LF(V;xY&SQ6<4kE<*qpwC-w$4E5ExoN(qmi;lRvz{flca&svxZH2AjVl<n(`Or1?Ia-U9n$MWXXrYPfun5{NG#u=u>6c>lr#evT1cwZ3qDFS1(u(^*kcrXU-7+Sb7W!YIcD{gnhvCzj3sJJEDF1{*oIJale|+dSfnjbflJ2Lv7eAovH$l0NFLZRv(kT&6krI7+z^t8#kuNYc2-A?b3?P8j?M;N`Ma+K4YT`3zRXym?tqp^*hz<#D|Q)I!Fqd$A`#}C$Fk=IR=zbZ=C0;h?&X|Z!e{VLB>7e+YIU3yN1PUP0)w}66KVOf+LeKN2t<zTpPJzFEY)6f0nH`oxo?;mN`r{q7t8ZC+V%{7S#M_b5`i8o`(Of<OdeXw52c6h^(tK1L4s%QrmOs"
    b";S$uS(910#$ut?P81-E6TovC_v#{sdffdNb1B$6R#IBkBT7Hi*)EL6q9{dqv#Hb6*)|(+%P&0-p!12;tqvlRl97n|E+V?_#4E4O!uzJH3(}XZO6)S+Z^v`2Q52b>l_pdt^6O8t<wvt=ff;43xb-l1-mO6V`w}UgT^h+^<O*n6u;N8X}j*^vZ$U$-(WcXtb#JUZrBOZy+h5bhJAqSQQ>S{SwIyejU(WsmC{gS?w0;EL~KsB_-dkz;<{~z>Q>{Nkz^WDu_x5|QaLPJL&jNT>QLhcKLU`e9OP}=bW(DyEBD>9Nn7SbZG#jhe*fz!nzGERxvqWjUl<@;Pi;rC%#q2%{~?odG$l+oeed!b-NuBW6)-<_$>P1u>cg}Cp-aV+xdgCx1!V+PZ#C!}UkMDQ&NzdQwhUAJR*<$|&3"
    b"EiSu(hR7NT8x&x1UjXYV5`w;Nd7o_ehf!*l1eN#PA1o0(BuKGFgEtacGsb8@Y1QM;i1qa8_?^(y5S?{fyn;&?;A&EqdRpivn`5f>puYN&`hef-K%>LIs4O`RzT>5a?zjv+dx4>m`P2m5k=-cfo?*}NL;w_$wI)?`VTtGmQ3z)e8Z6Mgqhu*?K+lNOMb%z3EOp`#vIASy5p13V9&^n*?#3Gh(1+^Qd_n@`L;#^RTzlS`A#QSFA$=NiwB{xHYS=f|h4b0lFyB|?r-IK#4j?wffvCu#QKP=RzC_65?dY@m%h-4&4+A|OCYu6m(w5@I9U3Ipk_2_@ede(^6<{Pk#!^_2YD4YW_nFEOQ&g&)N%8&Q&0@btPUNI_8ijkxro$Z5JvmpbHc@OBzL4z6L?^lQzW<uR&)S6;X}(PD"
    b">nvDAiZ^8dX%AC~^-By^!f_z(uNl)HhAh;3G=hao9UF&L7o@fu@h1t*1TaYPVyzs1Ezo+p{Rfv$$7Qr>)fXQ>8ei+wHHDNb02`R?EQqwPuA62AXcY0ll%4_Sis5bs_({AlWCUPZ*O{K#IzeiHt_6;Iu2R?Cw&*Ngtv9&>)jI1G2iX%Wxa@;n(}HqrEZozilZ4o6R`PjYYx?p+1;m&jBPeQuus@ZGomN{~5TQO`q(4#lY;E@Zte!Gnq(24WdXgLGqCQ5BKtLzK{6?I*s^(7F!$S0;hI;l}$~e9Sg`}THJKLqA3!fgfun|i^6AVqW(HV7_?y^(Vy}PY;b2!n1k!X#!z-k9omtsQsf_`Flst6L8pVa4(qy;|29b$J408?j68=4{#l8$)co(kcvh3k@YuF6w8_|dk%{H}vq"
    b"+B*8V;zHXAzxfkrX0%FQ9k|WM$?y00V`nQ#03nd6I8R_nznPD3UXGbd;`-h&BNPRD%px1GDuJGy-^^r^V@d#>MJF*FypG5TDD~>{J5O(mfw>l!M0^ZHJ~^q|Jo2-RVbdMv%dw;RD9gw+>{NUu6C6jy-qCC2(Viz@w|e#^wrPURzh|)kxC~XG_&C+#Ce7mH)-OPi%x7_{u96l}tqAr<iYzoCG@xBvFYH*ylx&O>L~ZJKjCEkgksB%efl7c$yB*zH3tSOv$%46lFzEjkj-amETDyFw1A1xK{bx7QnC?YjsnD8u{i_#WqX3}yf1jjO&!F^-Yp9$06re_2luR38cb+rl;PJ@V;1eU8v@vgWz@ALZ{`W6Vr%V+3y6RLwc2wPY*KbYb)WONs#Vtpq**io_b_Yc*4V3mE34tSj"
    b"0!|ut6C}|~<QtRiDN;+g)3<2QrYUvM6!ayT)HIaQR{ckHSeCWH4^ym_P@suC)q*+hVMgs>#FFku8*fIrn{Wa(R-+W<fe?x)Bi{3Wtk)-Ukl1hRA=Gcl37iz$54`;|qa$m3C1PKAZ_!!Gj#~o}%lVc~LQ}7y1?qoVQ_mLma%1WR4X=&7%-4@r-OwY}N!P|3fcqM98v#V}T>k@4QGBqunas8{5Uy)_cQD8v(x5h6IudZGu$y|=s=c@e=ynHMV#*N>rO0Jl*kDrrNiwLcH}61VrJwesP4XoE3zQfz#NJAPhr*igT|4J{?!ir5niIuxrnvZ7Ed6iUxmE|SLMSxIddoy<fxrXP3s_bR*%WC*B+7SdSO+0M-a!sIep=u$RS4EN9VegLVyMh-L|FqO)nxoLNR*gEn2LC^W$z_k"
    b"70MtHNXleTr<%plvIO_`=hO}(4x*Vcg*a9?OfjqUZJr5#cX|Z0SE!SC|1<qYrmeuDO_oF31n^MwrVfYH5{6#!s1Z_}U-+;OR<|cv1BiFtt#2r7@Y4w%?|Pv9nl+Dh)N~81@H#Wh8{-2LR>nUcrQd={K~q$i#9(3;x&G3e$EU+6Wj%sIUtfKmp)+o-oNnx?DX;5o_7yQLnq~+b@@_d8p|VlI#8z~-{|DnLhf~S=FcCp!&joK_+#YfI8eg#P6mr%sr)Jl;ylHIIp0?X>pa~FI>3!J{0ItC6TnjIlt@qlng8jjHmE?=Kg)VUu>ZO)(3bgE7K%r&~@j535-rinpT2KA$OtP_}K&Zh-rwYK3W+ef;UXil`Uk;}@ypl!~?W0j;l~oc>9`t+cG&oJsfslHGh<%%_#5tpnSfs&4"
    b"7{o}RHb?<@mGz&AtZE9TIH2#ePbR$<Dd-lyXAZYQd)dD%;0_6gu-=7=J3Fj2Glh?ysF*0K?vcTDn@laRf228h#hvvDGQ$9D66@N^?P*kNNX>5$vny#!Z0ar)Jv^RUR-sKrf8yV}V`9nIT`tKw(_Xh<J6_DcH?=-JWw))=D0#MY;)U@kvwDdg-2-YM_I4?K4gtz`y$-|F`W>85AY;QKV<oT{yyx2vthWx;L$-_yM)?ARY3Q;fmM%atrVOc&0rMMDq!l}PL2=he1})k%*g$c8F#O7fr=CBrHW{791*ozz?n?$Ku+Ao=#1pGbs2?)YIPNnSb{MHI6OHwBit}E;lOiWf`N^9{GhFJH&^EE{U!xjyk3TtsbP^oet65U8YTnsqW>ODDOUXysfUeU+6dry4wMt_{%yklDawI-&"
    b"GyGfEcEgo{VkY4|a){cxR%X5i;!IRmQNbYHqwRznD}|&L%eV+I=O6Ox7iWGrfQTCND-p{KRCxYjrR4+hUkAuV!hJNBC}8t`gP^gnGjCYWi_Cl4DDy-Y<5t@$R}&wXG%MrdiWE%Q5o&}HCn9I{OS|V<P9|G~V$ZJSK8ow1)47koMTnrM<EK{z1}@!MprZlOwA4FfyFO3pL0M*NYVvFW^vh0fW4o=iiB${c^O*ryARZAgB5nGmZsKbV5LIFpiRjd_dlq)yLJcb?tt?xi)oSx;v48jP7PTZAkpZymoxKZPf*NFjY}cD*-ZrQ8I|ZEx5)&ja=AQO5fuLil(vU6LcIw~X2(rs-&fz9mTSOVSSN-!-nVqnA*YS+--!j0_lM#lw!ufF7WcODW$g__0M~?^I99ktI0KuOTnTRxE"
    b"duN<ti7wRVb_6;ybD_^Bwbru%V^(@Uyiy1LJuOdJFTPeV^Oy-9>L?^I=WHKeL8AHal52x6Q-wd^TaP|OM}JKChw4sJW3LO$tyR6D{rOXdv!88~1z=fWvU@U)zBbuGYzRG!XZc;NdHmBS2qS*DANU!DXGqC2cFm#`jSIbWkU2(g%ir#&!iO{q8?`z$KE?OFkrH>DJdh}zhxmu?iEI+dcL?k=yBZBDX%-{5hPtj|kz-TtTnC{@eS?%j7g23ljgxH;+YkP^J9p^5>EqlhRpjvmFA1)8{eIsh1jtXDPp={d;+DTPYB-ETn^WCST@|%pn0PG{oi;t4d+SuFl3BFP<LM-|zcDAxFgWL7x#;PdYTbXst{E#ZYcD~^5cQ{itAy>jT$r6LgFB;hS+Ksee5*L;x^rFmlo}iV#th!?"
    b"^z}P#(nXa<5)jX2nMNwqsVVq@am#v18;@k|wKQ<!P9dv-?kWXWp!!ZTm-%(*3iUBz)W^wf>P<%iA-%OX;M+P?@V3IM0ox@pkT42-HZa3oLS*$m+X-M4z)S82vbVc}U<Z*i(O5QkB)y`sHR&4grhK2%ozQ2ITy#2yH*cElH{0qKOv15?c-R>YYn|>G+!Pw1$k^lz2mFReX}eu`MovD^{@kH<oIrYYaQ$IW)PKB_NF-G{bqCvi=5-x?oB^GhUWyGLjl7~rQ4L}me^ZZ&^qv~^ibp^Lo4(^0pzK^<0-P2+fDo~ueV~VkQ-$~)DyT9)dEY}?a0g#a8WsRo7~`F6VWo_nJ-EjVwOLAio$~WJz^$}Ul4!dwr5$1Fj{;I7mY5w1LOJT@@cZr~-wI3{CS4enP+DomSp|B9hEnkz"
    b"_DEt?Ux*lY5?$0Lj*{5AIHHNW#4Q3*>rjn6lmO7Fy0SU@;CQ4qFURGZLu-fDvhYew?bAPzFRYJuzaDCpInfwj6(ts=Hijb~kAD}}mIOXg2%>HdAWs_8tmG&&1fgPEaQRe@clXDzqfV(k)3S~u1P|m`L0I`PzE~>DdwfQ<7V|^%hf2k_dFa-lmBeM>!DJ4uDk7~Qd<?=WBRhvi(Q_KaL->3D>Lght{d1(=5`4YD%j6i#hL7(C9}+hks)$C|zakF+_&}5<;jM*s^@5n0H-*i?r3>H#D`yX%G>po7?Usa$%JcZf&~>q(W+j$bO>&g>(>*0wU<V0ajiS;y3Pu-M7u!=cN@t8(eX^%uJ$K^39)H-dt1n>H9Z6^C$1Cf5lpPL$!U#aV9GPIkDrnLjKm6_2?T2t_75qZ^9u#Aw"
    b"l@P;gpp{QyQchDk>bR@|^OEa>cl%Nn(TsSf|9!Y}g61r<X8Xoc%hAiw=4sxiTusL}?+o&F-bqQ>tJ*weN*0Mso$N~NZmTwPLE1!~$iZ|}FWo<w(z5HTMhtXXiaB=F{f-aRKGJ(_%>0p3LMu}FY%c6ZezBbmhh4^U8LS1>&h4BrlSWM~Y;#^ia=z^P2){<C@HnVdN~)La(zfz-%+TVHBREezd_Xb5`Da0&_;Tju1KGKU8hfaVB@!MxgLXStTwNKY+qSJ1PbP)T!bEX`{=qY({q8+gZg^L&iz~4aEr^$3lB2P7$MDHD8erbfRhc4V>Z|Ca2g9teP$p)TM!^tP?oxcak!Otl#nFc++J!}*=j|mRo%ee8c{x6)DHQS!2~J{Vo@Q*qdjF{Foo0k{&T`BwBmB^0YLM2PI@zo|"
    b"!2<dE58_=xD+?F;j`xj%fX7}9Jv1q{CQRW38_pjOV3g-Hq%}RqYcMcP^K}BKPQnGZB(+{7LB7vjpw5Axkj@o+sq#1&csQlVOQ&_uQzyEtie`ZpNiLTaH@^G(ka{5oRsUb#+T0%DT8_CD_v#Ce=m_Qk&3>1SNedVspShPrkZP5*AUj^jYu%6iovG6QDBgxP6Bp8eXp7Aasji1$o1sDD0Qof9ol^9&a_*@=F-`N^q=T3eNpkWP02sf0^MHEos&}E$5iI)k7i}c1Lgz9!>y?6!^Gk|cEH8AJ%>_eO6Eok5l-xZihlQ>>A<ns(kjrbZp?_5p>I+_S*rdme;iiz}>O9yh8&KeRv<!zNs$=%nIdePKEGq~0*LhzO>UMZ1B?B<&&%H^^rufAXQN2hPxRLuaPxmd`t!k3ANwVmD"
    b"F7GR7xC;f3h?m-u%g%2%l&q!#cT&7Dn@xPxWh@h&D+PU^J0-ky`QMTU)20LwLL!z|CV}mK-V6v83fRweh7LfozZBj{GviTt)WAXTihIN5@ShHJ51-iO*`Q$mb7~mc9Tq}|H`9XcNJE!)iot!<8yR2t^Jb=P8vfFLTBJ#8o&D|&5PJevR3TE?t`aPoX&tIRRGY*@SNTUuLy~yujzM1Fy_Aqr@5HBg9fC>%!|+d*ku_k@Re5Dx^tN2$ESZT5Yryvd(PGbVGO9js?Gv!wDT``_bQ-Cknju6Y*fIlhqe5-=SGRUjkA`zx_1%<AH$G7MRRHZ|Tsl}7pO?O)gfq4(F8Y*j@?<W(bl{R5eGOxYs9A}&c<B>ROX=;FtOx*x!-3O2phVKmoMCZ3c11r^ad?w^3E;6;)V2V0uundQ"
    b"B5U#-681GSnZ5(qgx3KosP2|xQH~gl={t_2dK013)4~`NcX=Zz4lTV9EmIDaET9RI9r{+xget}WQ4(vAXe9BAwrk9I@R+8-6hyPT-J2xEOwBJ7>Y<w!9)-0SG&k=Q$54&*cXh6o=JMj}*0hn47b}21Y%{$t{jt4-5Z~nE4Yh7U=%ka>lp}7Pii^+GjJEIUizrD&(+al+nT}j*^AXVBAJpet4?Tn%?U`40vB$YQ(83MIhh}Dor6QR19vTg8^48Op2;WGBhN8U7kGSu&c_RNJd%Nm1^*Uqc+$L^1FEOb2T0MH0$K-i{1P0%we!`U^DrDlG_K$*4&Fjng!oNzf;0s1rZ~8s_P5aDk2;r1b-orJvdixl{3<tYdVbam0t6JJw)Ff19)7wqck-VTHcp`~BUoY9Zqy>atwr3!O"
    b"<k&hvpa(`ilpl$L+w<tDpc2!KwtDzH0U<+*XS|fAiuiS<!B~b?MaW%08!l~LM!4Q>%DFnkzW6E#Sq-K0@}YMj|0LL0XkEaD=z<3{fGe5Cm~zKj@9HOt7mGU}2Fd4?FiV-!@h4Hh;r=z|kDeTeX`##g?9I}W9)pG!zT77GRtz5_4Iy``VK4g;$SLQRX|uQM|GXmx4r$@IeZQl;7ew4%sdvS1A7_LmK{c{N`fu<Ec#91LvTjF;f<bwHO)(pTC~adD*iePY!q*#HL#Ku*vW|BP2KZ<IW~C_;IZ9Bg*GkSu^8}Z0%wqn)-wUWs7Ggg%8)#%&Pa3}W^=_HFpL-?xzjEq^#YRELs1TP0X8^b&&oV0AcW*8{1?GzG56DHR8W?TDwXf?UdejYr4TzjQm$%f(!m_yi#5ZC9Wg;$;"
    b"0D;ZtSwFdhY$FPN7P{Q{@$4I3b;2wewt`Lg=kYTXe$lEdSd}~R^MTz>ukh7d(h1kkzNAt@uv<%U(*KM;Z&JcuJ3n@8(I|k%T{_$pb*a>GUBF=njeVMRqnY8l=q$K*afuF+e@%&M+d3izB1UBsoKo*6PW0zHW&(*=kDKUW$R}}*;M&);%dFE57S-;LvX$PQ4CF%h5VPg551~wkwP_lSZ~*%EUO(M(9&qc3y92-?u;OyzLPPpHlo5GA%H}OlgN;BcX#`*0Xe>gN05t@o(#*a1XJ3-b!5r!@eog%Dl7cnvvy-QiN59NmX!i3r7YDob<5OTbaRqp65?SBh*Y<%uj4u)~vKcgJX)NAT7N}M-S8-IPgzZagi79rhZm0%Xlcqr7<T_K}SB4Bi(LHkwXf+3?{~G8Lu)Ue%Fm!I{"
    b"uRvgC=}+_bU69p@Z#81gpqTbk`6!4zN=vd>;-yg6?(epkY&<IZ18KnA$@$Hj<1n~6ufZRZMqbitlSJGB-_^8#f({fdPDqu+Ge|NvXGnUxr#MMTK%pT2Fg?(20K{D$YqgygdK&3mx(-^C+!lC`_=Xfsk{jUh&G)8A=TuPWPsM%6z^i3VoHw@|L5(taGiGMC#%2oC)3R=Y$K!%YLvlyA95~q~W6`??*c-hCTj*C(48}|`3oQ%H$we)O`0~n|$^G~NJHo;HRzNg<G|EK}E!s(iwn)tM{~!{Q=)cI8dDg>rmqDI7i_(mL9e+YL$j-%DbcL-iFZ!aPZvIr0I<ye!R*)d}o#{(E7#ASK_Q?%2b@I6+Z25RB%P6)Sgs8rvV3j$JhMquOqP-aP7}_Z<VBGEh%h=tGaF8iM`YoLA"
    b"1*8{Y*7oAoj>k4>QZ>O22W~C83<_W?h#69fOoQpVhq}Yb=;)oH%x!`c(k57@Zf8Om-=J2BPhHI-RdW0T9MnVy#vt*gtIU+TnKu2{u-ZidvV}P55q$@3oZlC3+Jo6T03}0!LXlBl(*0WWt;B3&g#3x|3}oM;2Ha6H{pjD!6xiNpk`h)UHD>|lY%d=?yqgM)KWL)JOzK?Oz{ZIR#K2=+KvRUu&dvkYc|F{omR^aF14XxECE3490jGps3?neH673u1Dk+A+WM*0Xq>RQ;IE}k7$bh`d{W9FSazton2rXaM@B;y$0WV(1cQr6$D4j>_wliMtu94Y<1ipSfi?>;O$|F?O=@6`qmlUUMu0^u%k3K%zyVBvxq_g9XD;pIYce5M^pymVIu5gqRz07+MT_=CYq*m2kR_<ty!G4Cd"
    b"Kbj2hqiuYk)e4u6?gF7oywb;>&?I+xTQ}^+I_S7)MZ8Ay0kjQ_x8g-7aCj~3JK<9ZU6k5jCl<|6cHSuj2~J{>ns;nBq{$SU4>;;rIoe+Zmt3U1d?88(?hjhyJ57g;^S1OLC^kJL2G`R0Gz?mGI^On4KH0FldwzTpURN!%37S`91~cQcLZiuYs1>NKi#mq`qiys)a*s`lf#V*3M)XWWDn?wx@v$4D`u3T^j6Gg<YxE2Nv8TNe3<vew-u1V^sVh8|KCg7^XR2frLry1h*k22!-}7!)>e{DF5V1Fo+nbyEumxmoA0XVh=c~-!M!@z6mSLS6a{6WvUBOo>OL{49r(>vrkqxNy6Lv-h)wXn_ivAn;{yZEr5=S0_!Wjf$s{xWQCjO(1>ROV-c;1wCG?MwF-&t&r`D1nm{E~s@"
    b"QJaW^a_PWHn_j|IYgpC&{Og&Dcg~&G)<<I^2C*t`lhLCbdv0}s(ZT8o&2%Nt%UFah0iFr$ggwt1htnOPt;+J5#yyg?bPZgR2Il2Fzhwp0_ebQuX=QAs<`NktG))3^a56Z8s_wHy>StT<lLV&^5Y_)=kBMXKb_=`{Lm9D;5ZI3;@Ek)%H3GhZ)4y9>Sq8IPpof=-Rz6pMu@V>o8k<z~Wganbw;*uK+mR&7>G^aUYy_bK0=$U&8+#_c^+5^!QC;-uu$Rd8c_P4>;kDlBK@D19&SC*Fd;oz=;l!C={ZLM2-E%u0#@lC7P=TDOP+ptK&8<xV&g0;6HS@qr<V670T}-<!UkihbllYmqZ&~h`2*@H|%4f5-E;}gu5>MXkal`rmWKqmGW#tmyj4tGJi2ST~8q2n>m$l9@5sN@C"
    b"9_1(WxA(&M)aZ7y=u)cuG|E?~0Lve|*=7889_%5y=hi$)Y+HcsJ=5aTc2v<W58Eo!0Zy4XfZcu)Fm+$g%%$St!U?F-0MK$j_f6~1ZJ?D@n%CVdkj%)DNQn`3mugs1pFsF}>qz|n8+UZ>^1%W8pAyQrmXi_=xO1uZOeG(PS@0#Z{<S)37=(fsmPL0kt>uaw0QH`IQ)Z!e={|bx#j>yBBAC8iO14K6`>Sk1BXN~Z8}hxO7W0Q#mDTDYNO41zhfXvV_$)wc$L&?|j#6JU_46;6c{3SvjakP|ee=3hvHj%scEOJUkYmkJVx+>cksx0EJ<}Zt#S0mc^hONt7u!h^!>$w85aOry2V=C@bqSETp3@rq2BZ11f46h(y_Lmyz}n8~vq}lVFWu5z?U?~}$ys6EW^$qMkNPJGKuDhK"
    b"uro9^jiTYs>4ZX!q-u@#thHbe4U&C60dJ?ce-N^oOc866w9e7tN0jT}Dbv<)jGb9|PGSHLNOWTgtY4FNDHO9r;HHMI2k_u_L6Z{|ScF!*NheArBS4@b!6rLt_Rl0>E8HdhVt%gHmyk0!0ypi8F+VvKwrrymN!!IcInzoJX8phZt`S{qU<bTxO(1E28IhX#`GFzXNEG<aZ5)vNx<fYyuKx`0PvFGzfK_;Dbd;+kSAXAk2E6NY#?6GAg0@a~D=`U;Vzg|gsDQ<C?va;!;#sM}f6||<@VjB6ACfQ&sXegJJlZ#YnXfGG@500HA@itau#T6#t|owkWTl{TnV;KNLxEB#S3N{;r|QZ(y=|S^5cb7L5et3Dq{QC_^J*#NllNM8<92~2)C{nq>Gs&#2JHlYM2i=}yjAmve4QQr"
    b"@xoz&$(28&Wmp5cPW#gb>g>geh%AEY(X|&me{-V><>K21B#GolVPW}&l9e!CwLCC8axuqB)2B(2zmLVgYhY-uz4c~=4VO=?!}1?A1T=ag8?m;bLR4SIxXDGdGE|t<hmLUfF`ld-X=v07&kShdbwAEU<bLpnkz5R?fL|o%c?%{az!4EYcDj4+-5@?`bm|gRD18Nh$B7if$a^%^l0(d7I&HmaQSo;wwhWDcWa<2k+K^*jYP+Bd#%3SEjw`{itfV}x36r^S9mI~p(xU2QzH$Ft^F#?qECHa_@r)AC2L{P~`oU-YCP<`t8>I7D0@#M0$xJB<GmcWLC}Q1=4)f_+xUc*h2$rVp!-d*oIF<w=I;UFSy{_G9+Dy2Hy^=Cf2-bGk;E&%VJ;uW^w{3xz7D`-xQ0kyxkSo<Hlm~r2"
    b"c8$)9Q{gB4fjEu&2N$Tt!*%oXQ;#%h{)S@6>X+2(ZB0UtZ)4oaUc+{@{xMVj$jlb%=_m4<c#)u=*rA6R6^&imtoTQMKmLeMyJ-|Jrg6bMT>5ksLUV-M7o=fl&oAIJQwVKazolA_Vj+}e;<C!k#V+@I24u%f>RcpEemf-;m$b#fd5h562<<3Q+$srsjM}{tM`~@PwmwwE266Q6{(soTbe_{Dxe5{mNHQ!*Ohmh{L0)x7ELhg7u&G$zU@i<Y2f07&ds>SD+%>`OpWaFA#&zv-@D1&XgIJrkPWu0rFC&2&y|%h4@r|JBvXHgD+4iL~gzILGVR%b4N9bho3|iYV#bOR`>?TcgiY_Br4WNJicl)2+(S_Ck#*z{lGFxrRwW{2z5^#d9tx7W6+HwhRXwS6Ea_-x39N?ZSwA|q1"
    b"LP$6AH@(_j2vP?;6tvX@J-r9|2Fr~bUkAX8{9piFXP>X{t;cDa@^P$c=tjEVv{@mbXOe4JfHj72UJjWBA=@{Zlgx+&ULUfy=U1hKX$xewA6PI~$g9RI6b`Z5%ZhK2skfUHCdwR6q<p0Dec@QZmO@|3eFuRS1@`c-<Gm>=#Wq>}HD%q$P0t}%<f|;Y)E@Vp2a*n6Wo7#HbkBpGOVcyE2P2iuq%LltC7p+y_Hf$*yNDS>iB57&!oc^6L#Uh?{MT)H7HYGHq4{Q-mMaF`K!ds1ybOBq&&7}~j#JZTQfm1}7SLMbp3wQ}dMHSzAnE#KFf`9s`oXBQZ^}(wsC8Povd~Den@b8#9=%<L3PJ~wGHh$OECd8tf%qVsQm(^S27YVFH|{W?-x|Tsva7}n2&F(FHIKomAV9V{pPx3n"
    b"z{yBE4CPKjCe-vbj=9@*jev#KL+`cKH3eaRfJHau8o`hCeXY%uK>+QTuZ=uy3ZEb!(R$b*C$T}AkV7GhWxVvQwe^e1eoK-9wy4fZJJnAY2F%a{Yp6l-%;TA<JpHnqMTz0mOBa_#YF;xOLmN<s+-({tPn@NT>7rF0Nxs!k({<UxVMXE7J3MP{p-D5)^gCKsn6x~`n-%4caT+0^7zDXuZyXNHQOda~I0Be)6~4=p)yy+fZ{Aq)Xk|1r__89y$h>uk7$DileLCLEe}thQNIGVXiQIr=$Jeko-i3i7k$g?dW;My{NJrpAryzVr1@etb1J9{^nDZ`~1O6#FUu>62R~40_2vpWfUuCv#VsZZTf6fH)A)Z*Wrx01v@(KNz&!rS**Q%}b+N}%jGGd7dyl`>TA5NWOQ^tDpZ5LY6"
    b"gc1<a?PM~_J8hWAvcjh&5T_o7hE&5C-R9w6ZOBZXIQKpkcIf(3E5>g95a$rjA6aeDIbQfsIQf7|_((--@tqR)xd*O1V~4nX;UEQIx8@pDA{L*%xg6_lA}N*Xe<tLdr0U`t-czdaO7dqQphS=j9U|6uv~{VSEad&dB)kj8bZALHIsjLsd)#jvr|^%-IoCK{zw7qGA8448Om6-<qf@v|#*I@^OAaPatnIt?U`1GmqizcyGMHTZ<k7US)9%d5s@h(HsHxh%VReSK{Nwyrypu-gUsDjr=FJdeH(21YUy|By2>DY!OH3v-P;77xg)+^H9qpI`r3V4qwkl*m3NF3n1eyOt+01FYrC55hU*hTB)pIY{v>ji}-C~5Uuo-;Rlh2qp(KN~Sdj$o`%wnP7X?_iDT0Mu$>47@VJwmyp"
    b"Z4m|8YX_7gk%Dw1&D|U)N7RsYYI8`8c|aPlGdNi~Y>ISaR2ZrkgGWt&zJu~6?-=SY=ulcnOVCLHRHn;j!f)cBu%w4_&1OLG+?ns_3(G|XLz+<pI{*R?*HYuWbBo@~Gg%$xgh&ni^mn-Yc<22BE0-x$@$y9pOK$BSBgbD__4NP*h_l|#6xGE%$qWQ1!v3I#C^H^`KU)jqu^h&*4wwU&hvK|yLr(f@7CVaxhHT1!2%>3i^+pb{F0TYX6<y8XUL^^KPCRpad&6$oIIHp00c0>&TD8axVkx>hL1p7r$WMcN)jx~f60D#P+K{jU!!a^aEP@g8QL)K{DPPWHNI*p*YvB7kLLhTv$Gw%MtB12b3s#U*VnpLP9Zw+moGzJM5^A)XBy)TLzA7ZIP~&cpTiTmEGR~j4?wSwngM}n<"
    b"-bAm5zi;s5W7my)5O6)ohMwBF-R%)k6ba4}m8zRuTNiLf`B0q$4YyYWsYKhL_jUB&FGsd8J!TB@aOW(*dK}|X&e?6bXh8*AO5BltDg%xeNQv38j*%IB(Ov|*RKx*YGm*XQQN`^Q+mV7;XXa-8l<RHLAnmlX!;SZ~tR*n;%Xs2cN&^0w@CZAGUz{`stz|sjEE!E}$XzTw@y6yUa$q#x)Jm&iMB^IsOremJo3HJ6l%T0=tSu2`nG*Ip<i+Q&yr@Nn=E2A!q5*a?WWC`hoMXE53q%6Fv_~-M!ejee&GEPGrChgdLLER(B1FtdIf90M+DWWRA>gwS;%9-25}b5<tVBPS7Tj{EW7Ytk3cY|jzLbxO*nq~~;}&3-_HRt1eF^*>bGT0RV(apTs1P0!{`IOJ6j`e+ruY6Xik5(h"
    b"q{Mj_L|pfp5MX!NUqg1)JFj8FOb6<_=Q++%5J1<rOhx%L&N3!ouRT~Vl>mZ-jR*<SQFO$25^oqZ*rgb|Rig=F*(K|1?ZjFn1&}4tn1onEa51r}*_lB=$~!xwq1IQM;=FoDQT`AeN}{^GOX8`YkC<EPOC~UZxcs&hT8C0w03(vRQxT8ghQoYmt`Xh%Qu!9hfvq_2_5dRti_-d=loxv&hySjdW*jz4wdzasvB=_u1e{lauz_(XC*O=47*qF+Z8zlgE)%M-8maobza4b0yc#BH3Kws^`>uTyq|?(9*<R!cu{auN-P_O27p_5BI$?}PFb2Wr0QF;B*6#~)ZJg0<gBOI(6_74klBzaa|INygn7n+!mJ=2PXWhb8iu_;5alARt13=$%50DuAl4qc}PzJ%ZTl?fL_9{vD)q>H^"
    b"`<Q@-7cV=1v_J7u*zSLW?22FF7c6UUJYl~x!1u=eSRc~altv{&b-Jw4TI{{ge$$9o$iMk1K#WEJ6|z8R6e#m~_3wzM+Rs3Yz|#S81?|i~g>=Lrhy9OZ=A|E0y+e&;ax)Ohf>i=<VYAOvxpfTh&S&TW8c!r}oBhjn(LdqZ*|J67oMOX-ZkKp#O5R#AAVUVX1gnW*G(9)^81noY<M!TCWVp3)NWGTNL)~~Yu*rBs5WFrD|7m}0n4{-$(qrk!2~N|Af5E&M0=a>wf8L%uSDy1o_xF>xTHsx=wN;&9LtGMTj_aA1??daCzPXxe%_q{g|M2>BWVSgz9BtPjTlBVbv*UNBqcp-Wn@g@-e$G&+l9CWJD%A7PF?(9h4ALk4aWerPemC?P8S;%P?*%ExS&I<=WyTH*tEHt_j?HhB"
    b"VOx0y+TR9{ZMW0`44_vV%Pwn|2g@=CTd@ApZcL{%E%|`z?5{1=?vwX_dZw*14imPc1d)nbrr{mke-BWB*jp^Lwr(#TFJtzYR&lrJxVlz5EvS4P@hjFZpmfb>w!!VuHw<5zAg+@Xs_E8^BH88!H#=^ZZj!q)@}r{|<jVyMA2hU|NvzS%$Mc8l5(0>}dNXN|!KnYvehbKNOzpFCht6GfZhfw%;J8f=BVR5k)S2j;G4JQ~<&qZ_$+)#e{s<P1i7d9~aa->kv$21DjQ1q2KFdRYERgKrsff*m4t*U&u|wLrht-I9kC!6Hi_<@@-^`?ifE#WkkL(kDe!0pOBCnSzHt|}?7<G5YC3N#$N>{Tz(m=txVA|ugv#K;iDP~sIXqGQw7S_d*J|K^#V9snx3|%acnEu}ICOh}olwEO`"
    b"Tm0uM$r8mmMzk#32P;lj`Rj(+SBuVC8PPdF#MUU}3B;==+#VSxiV6-`gc;d{&Y<5#gsFggOG1k$uv7MgRdrSmyP*gxf*1r{@gSUctC3LLLjt&|!ix{xL!0=&W+9gug~VtHD~Ds;%XO^=@sFYNu<dM1h-T@Du0pWJW<o0xDJ<dpc}7b|NwUJ%j#cWHxM=Qmug$^P34j_O?WeBOe+|06=;-DPh_X$+JkZMfcvv@I7q3vvg71guNJ4RH@$l8K;NsC8f{{1mE6k}-rRlH)F(oe=3b9ucxWb;zo61viERE0&Ej^P8xI<3$jZlY?8renchn#%=q&4zwXTM*uR?tv&K-i{h3$S6uQ^3ClmP&jtE3CKHBE{DwOQ!wEG>K}LH;1?eunT+@PT5eS2gU9jLD0=2$(T4LwlnIq1b(Cl"
    b">0icFjVaGH6May64Z4EVOOdPeuUI8L!HE3dg}Z){+lI}v!+ZV7=*EM}R?7RT23HZ*-LJJHTb$jKR=|EkL;uksJ?XUBB%RKEnjsR5ft)Pnv_gZNjdgMaisSga&h53QeY0v8kO_aX9?!SUQi_UH47UsCVD!Y4ECbT2TMHNUS|!IWJ<p`*|7)zFI~pHa%ddKwh?yt4gYev2?mGpI4|G-t>j!}E;|a|p2zRxCf;>>k1YAa7TLg}^Io7z82|?9Qfm4S{?F&hTGN?E4U=&SV?j$rZD&R=abu;TU5Vnk8b6_~H{I%%<cX#?4zw;r7z<eD7+6=Dh?*KQT!^fJz!w`aaf9nA*d;3t1FaGn@MW!|wr@#B>-E2M^I2?@zWCjUe{w1_(N=z<oaZzUM9VUD1-qcESbq$6Wov=!H(QZ_c"
    b"BpjX|_MMjz5@~_kN35j7bIPxW=x>nBYyOTxxjgNj0kw*rdA38y4BYFr$%UQ4{UBwRq-pH?3?Ct$2#b^^tLs82^*$(`n1o9&$0p~1y3!H2?5$szll1rhOCHFQ(4Y%*r=8B`S9&0eTtE{@N6kteDLvzjW}ome&L1){T>(5OlA+qdA?~!JlJP<_-yF%*Z9(+=2BSY0emfm<J&8OJHDPefix5dX6WZ+@u<92K+=EtEZC)E(&PGh#uP8c;sX6H)yPMpN6fDp6&@Ir_GHtTD;LrhFpI)Cqc6&K=^J|vzQ(-!Z`52tKBINPwiWgHhZV_Cn<OAeLBkr3O?B{VfME7-Zd*2Yyq69%p$HJ8nM<h;!!PH6HQnQp))er*w<86m%X)0h0PRf`y?B6H12YBLz-}%}D)r+TVsfG;a<Cyx="
    b"gJfP7G{XCMx{cZ{I-`-w<f_iJ-AEjuJ>G#A!XF5kJ5KDpw8`lI--8Rr)UU0W4$=O}P@rM(`b}UV753M%vDHbjZ}ZF5$2GqBcVL)R8sTR@WdEy_8+yJP)H)GV^oG!d-<9Z7CgEvr9svZN4tQkxX=Ut~e)P(N^6V0Fz6MR#40qn?Z8=~40wg&4u`F9(+dwmFZH-C)V{3Pvrs^YBYBev4jd%Vye)_l6xL)`AQPvRc!MYtfu9yH92&ow3+BhT-;~0ZZcPa8D&uqs?juaE%wOWq;Vmo(ixJ=RHbd*X}E3}}0HR#?;1Po*!aGA*|UhxUErb;Nh?I{3?Us_R-lN9J)hvmnpcFM0cJ`Z?u^%w;)&SZlz@ctKNMrR0GlpTNYkVO0YdU>7J%Dv_~QfVdY-2&Y6A05wVy^ytHW#}D$"
    b"Z=U4E(NS2mVEF2M60+whJo@FA#KOFwaJlk~3dx56t8_Tmpl~}uQI@s%Y!}(fwrFG6OF()msNzX5D1d}7)3oLFX};g_p6-TcCaj?+ypD{{20M7QcL3nGhRN+gDq{1@(otVkFY%qr#UGov^V@f(#?a5J^9=t48wm`e_Bk0x1SEE<{dijwqFuzc;I4UNIeN^V$ElNL{i*Kj>yOGVjDtIRHG>;8tw;j{ECJYgg=8QH$J@X7{FWxhgMefdlPqfRZ`Csisc#<Wp8p$wy(Fi*6MjE_1ktM0G>=q4Ifo_Qpe|%Vu7eq8H5ZT}7uom$Z2s&ZvEK|6C_~xE0|PN|i)N*dfGMR>SwuICPwbppz?q^DmCn>f^8CJJ`+lL6mmv-wmuqMK8x`yg1P5EJ@H>hx6ePZCwyJR6dtxIIV~zNE"
    b"KhlK7fE3||wLa7Emx#4UpxFLaO>#8AXB&EG!T=6^r&0P1Sh3?kKVOr}`2P3J-T2K?1aBN;@J6<zGUe9ufVMzdPAJ>bnSEat+lANomt$ekk;S(bw*}KkZ`J1>m;(>s=f^0d<|^}yfJm+^_MSG7HC>+boN%A|9P2!{Jz{)PKbdc2uZf|8JdhbAQdk$!NMxmu5>(?pM1q<!;Ks-(X=ec+PcwPvK;mtR3Ht1^#<OR5{A8!gfRcC`3&b8%R_5|3H;<i(Wlul7#k?S_H1QapxMV$id~xU&@aWp<1mLb!uxNTHDS0{=rr$9=-!{M?4i_y#0*LOBmtl!|ANQ7uY!I!Lfi!V>&}wKBPYiYubZFHE<-d)^e!c76irT{|ks7CC7Mc74JVZb+#iqH>|BRwrEF5K0x`;&wKnZlV5Go_C"
    b"DymklnN{UiGx0TTC}IR1e1lW&zS8vVSQG?sz|>se1^MF>F1({z_vfx_lx!Wz9jkOxzBd>Q7)tdG%VBf0T&7<}ju!z>a&+oD%7QbAwVk6Yy2(?A9Nz3f`7rQNBg&@@D`Z^sie-*Jst`%$>s;O3Q2PbOF>l!DZTH_hZPtW@XH-%(1zXIaR!tINOnKeb+SBUPFP-%eFV1kd5g%|gv1MC}dwb3%GrpuP=)VpJRHI+J>YIFRJ$*oM;zEv_><j((<-STC-t9`JA0Y%xm%L(>sQi4}1DKWW$C>NwyU8q9Je>FI^58yjH^V5RWB#LdtV&qsR41u3(xlzfm~mB^2tXIPGl0|>uX5}h1?!%NRsU4?5*x?y3>TEmxnT_}cb>nRnNMqbF?TnKgJJ_ci;5)Tt`UOFP4l9NOFExM7KNoA"
    b"4=Vr6d5VOuahw9YZ$5yYbs)pl4%JFbg7sYIiO>`FeK5TsZdcO$>(o8v97AQTC6_M*Mp+0oBE1WK=4=D!oo3_RQg@v__<9Q)OmTTNfb)LbC;gEQDOpIEY^LlBP#L2I*pbA-Wm0GXV8`x)Zn}4_uO)C1U3(+`?zILR3?C6isjPuY&o$E3BTJYaI@Geh_6n*I?42XyoyOG9L?oH}>h|z#s0b@OS+^F>obqja{xcE;iai{X#qSs!{U8{X_&2W5(}KgK%?}>cwb>REj3>n9!Emhnq`0LUOhVrNc*_1dNTs1qFQX4_q~!w7x3LESh;b1>yai>!DijQpUH#94uOOp84vkhE@WT=4MK;9nq@NEXs4#5m|GsLmW)LDiK9{stLfhYoP4kfx3QT?TUnE!RO1ATFR8rnCNKVdYU<!FF"
    b"dH9OM5f8$dxXGLvvq2<-39HS-B8`qXHM+j<$<iau)FKzBX}mE{pnNZ7)b_ZJLP(tQlge4EG@+<&D<(}lS$C6QH<mneZQn3vtfjsgNF)g4xYr|QEuTV(CZwL%z5dv;Vu5Zme+-Mc&`*K**zqFyBy#6|X_gaq7SmOS*Gw2pcIxR!1QE>I<u*%pLCpgDMvQ2UUG<1;7p@`&9X`lTR;uK%rE_BN&ua|0h4V;JImRiEC8-gQH@%+aWz`)K9>aMS#0dx!H(}x%jVp0GC0=!nOVWe`@_K*!7P4{|QTn<f4ot*wjfI$VR4FCgj2b-h48IMg{K`X*lwy(JII`bF18ypkeJNs~GOT1CdUe`5uZxd``CgCE#5*#`1__xH5%1l9qY6RR2<zd{1tVEg)Ks+51_@VYxsYA(z6)kMtChrg"
    b"!#2vy*G-nP!AUtJjg;!EFse)Dm_%~>SyoGg`I7R0;{sr=jXp@W{USna>%xy%GUX@o&d@8Ha<uJbL%}l+cIAdO{aPjYL}xdJ1_xSh;{lPB43k4&4gIdX0o2raOLGzdtn0->3H)c`L>37LJsKe_Nsn1^*t{xcd9|6{w@{ENaI${S&vsH`tkWztLWeem_X~!`GJRUQ3HoRVgEH798Vw4e(@PwFSRF=WF0x^qUZ%!Yl?4JQMjksYRb*~ed~R5x4p)>cu0~}6T+Hq2rJfVHXQ{vuRFa*LG|c0UrbKmSk?b^H=7tXK{OP3B`Ax`%O*ro*D3;hE&6t<8$5gPYOx&B9Fvlu}zwzkxm+)(RqUT9)O$c2K4H$^|hqHR`At{9wlPvi=lDq7+A`C_GZ}o5=997dM6%-vn(xVfdHaWA4"
    b"p9p8j+fa|uaqYFS)(jhvklIR-VZnp`e{)PZJnmQ_G9|S-qHU~mnZiYz@{V&k!9Vmk?x7*!`|^93tUYh|{HK^lQS-(3m#-PIe_ay#$r7l9cX2B3vLnWtHE&xa6KL^<%h2RnPu=DLZR(&|C$Cm-A1=11Jtae*{`gXfuse~N{)`mgLQRPp`!60jyOCNSuNI4jVz3C$2;3hzM#xR@B}536XALTh0O72w$EaX@d3wIPRg$tIK8pzUXvXX<BFH^N$P$SlC^>JZY`i;eV6*>Wl;V@AR^)~UOHEoVWcA`BA&*GU?sS7FnWExPZh9T}@fe(SWY(WQCRr}>38Wr&78GpqwT1vczc^S33$pgmH_GK*ABBEMeHH4RpS`p>z%Z}>O;#Tj1A_IHbrmXk7FY)VnamfUw%OtB(gdkq_=^T3"
    b"{QdSauo-E&$3MD^sm^`B8SO0Dml@t&!<Z`O$}O!rcneE1E}6A20K&_4n|Hc0UrBi@7bX$>&`fQo&2`e(4q$`h(n2hSVsb^8Qn*W2aZN>q*Ns{Ykahf~!a!5^-w^3j;Y6#0$B`L!oap@hvIjj$P;*cCc0Ta_xuq02SwR6o2aBPSgc&T^`5Q_>G)Y3S$`focQGK&RavV9XAQY)3oc1s)>5HHCB`$#I7`mz)EqyX=wSHcPZ>#Pb4?#npK-M)<O+?Sd=`!_6g+e6sOR(RPG}7;`sQdlm9CEbBm2<MD769<_gA>m@sxw_HQZ!Iw%{@y>UPZm#1_OD3uIDGnT52Qh7C}YUv9<Ibly|*G;3(s6fp2ERWr1ZrZ;nw<;DbQ#dfQN^XXn1+QQzvr&0L)0ZIr+YG%3GWa8p)77(K9@"
    b"L-)Ktp&I~TssNt$`r4e`8_QZ6(S^IqIlaRz>%WhKCQUqqx={CXQkKK(MYf2gSJMngrp9s`kcT+328t-d4cwz-Y|cq?d8h&u>v1*G!-MH=IGJpX@c`Z}!GcQ3Uzrz;GO*ffcl-bfKZTyrPbdVa%LjcpXeY!KBW;00nygtri2(Gt8G7h0l~O=@RC3Ey8rq-PPGccs+gpQK)1(qiFnHI*qsWIuTe%!v-~QRi_TYM@9xr<tX_rrF-EzNB{?#7=7F==#Ov|M(-s(rdwt)kJMVg#BBOqyqy-O*w2%km=J@{Y8b!{zAqtnAdCjTDe@TjMqU8IXLZ|(LnqVe1``~Mi?$MDQbK;IW`G+z*Q8vo>rzyMwVS=W>`(xi+9_PxWKfHcF<$JP}7dQX{UOB;y=w_VEN!UGpSBRuPFAKb=P"
    b"+uAD@mPd+{7Dw^t{I*yYfwuG=*7Qv2G<DoHTDSnp2Jlr>FW+E3Oh}T)CG0jXv~PEmK?C0nVGC-d8_p;^J=*{STk=v>t0XW2Ho>Qq6j=HuB;0}7?eV=t<4`^jDrQGmQK^qyo#t1WP2t;PdgsM7zjG#((!4qrdxb5Nb8Gt*PGX5~{KD0;+ru>Oz76&_{>8N6To|*Xw)#Z_<|tN6|Jkkp504n52KNHu@Wy-a#N~jc6%x{DC}Gj$`uH2J0&scfSD#=-68BZ1q-@zx1U|}{B92A^?pkbQ3h(3cUOr-x{a{J$6LTn?qH-Z_1N2~fn^!x4!0yN~mugvh+)<z2d>agS?(@iM(d3$Npf)uVX-=T|@8lkeKK;YT8xHo7MJ*y^u&krqk|tv3E;s^@hhCxQ3+<ml0S0nR9yL5Eq^B9G"
    b"EmF%=?u)2GP%4eMiUtY%#O8uTMbZdMz=Alr^-Ow$zG~0{2XVBUqn~oSUNoj^W}KGV)SB8_K1+h1fUarW8Jj~^Dv0#bxE0FKJbuiLewDrLtknmf-P1Ovn3R-_-=7Q+Lc6LyK?{$A%XL^_yDj)EaXtF5e~S;@-Phh21VeyZM(xCO2W!iiEzQ{b??$FEkK|N{GB7rrd8!x?RMKc?>lKI`Od8)i*a#T0ZzuIj=xJOS#V)hW)&>&@Y7OcM`Yl<LF`3OUAA!>9cG0p9d_KH6Iqb9P-Yq9kRB=m!Smy!yQfcm2urCy%@Q0@ax*Rqmci5=Sg8`aD-qe7fT5M{NHyyN&ppw`EXw>R%7=NPqN2stdv*~~aH~N9i7&OtB&&){Mx=iX7BZF?+>6YIyS|;6VLM$RjBNn*kEX^?K2LAs-"
    b"Fi1b0D_T6yU?z0UnCRh>)T;%8mEf(u34du_@DxTF^$JJ*&gXHj7Jv^u9K3@JkaKWEX3O6acL$^8h6uW4frtt3|4sKa4MRu*?7#c+%KV{wgZDz*jdV<EOYKZ48?|Cu64DX?c#Dj?Rsfmo6}mXjP2`5OKt36;0YpkSs`9d<uK2cbT*b3jKqj_|RJHRv-}lhHnh)IMd_Ctfk*;*38{VQ+aWi2gH=hZknpcE%xD;(&WhmF6sf!+uD^loOKozzbYP1FY{%A3d7c=ZP#iR~qa{D{#>Ys0V1mNF+>5eWN*~N6gKPKjG(`j;nb{*<{GfXj>n|V?Q#Qb?3Q(ki2sXG@aCUplL3p_RLuV^lPE|)FLJ;6iSy^O0N6An<~(@^9Sh*$LmQyqHuWNG0=Hd8eQ^}ykVL$#zF)%qWy6EC*^"
    b"Z>F7%T!~N(ePqut^PdBV00s;;7nMSxV)Vte09FJMdG4E4uaXX1`cX-Y0{OiJyKz<--!s*|&u1@xe>;vmo{{#m4gF;anj%+@`3z(C7E5am8bsD7{x)m;uz?4hXn~6B^|`x=mW>U;8n9pW(BCMVGjVSqmU7Od7F)hCNxqoRr>HQ$3R+=q#BFoVX|ce()CgLu^Dp1MmypbuDl)x4A-lSTso4;VNc|2SgW&3VP7^PMavN|*oQAVDEd8fvpz>E-nReEMkx7(@U?rj>S@xeudDNAR1ChS;ET8x4XDw-*1=!6OW3i|}Ptus{Y~bFMZjPWVQ#m%!M-Qtw%*H}{N;CWGj=drm#;3?iM{^_FH`&{MuF%+oYe4&QfYE4_0?kG3ymX#9*S9_5F$gG2yPjjok=Mp=_<fWV?7Ks~tA$~5"
    b")hE=#w>d-ImVk9zvp6Jwh5ALUx)5$ic+(n{^nUpXo$zkM?pm2IEx1%`k4z;M9Zbyj%SKN5oUed29}LJ<gH#P$^w1&2q?fY{ZslDVhp|v&Le&`KI_K+(SsB@_P>^z6F|}yTR6hh=a9oBZQ_RM&Om+ogNL)c7XD3rJcN4n|A+1!fI8xYjOAGM4Bh04vV>wDW>h!NeL!SHfWa|%x5aTAADUT0o@1X;f{Uz|nr?y{j@Q!8d)vYO6Yb>6YzRl~Z;-E-#UQOKZW`O2pwz#qCSvIYsO(-zH5Z_9djpwi|;F@K{alEFKFnJU>zu9wT#hbQ{DDIm>{_SyJ+x=_tAwU^w>;BC{vvy7f<cBRub%$n8&tH%ZxR$-m>kZ1K_%>2qDE@Q60&2bh8XP^Q6K%Y~;HtYiUlZZW^%LQz`(EMd"
    b"Ea7guo!KrVgU)ZxM~7rf@1uWP%ZQ)=%b-xbmiLj5ei6StEp{3(L(Sh^$X#Jv`<_Z-5XK7rv_Dx3)QTv@7XYW$fxf>~2J_@|QGYkCIhdCqH6fTb{ffCx1Bv5{yG52xxSRWMX&enk%06&9Zca%us<So!-Q`rI5G%hsqqK_06Ls{7@_;132mIWtOpNkozHIY0jitz)IY?xBZpjYyF>w~9(e@sHbs>gLlHckaFDHgTcwKMSXjTXt4WUY4F3gkXY@qv(oysw1wxV<Ovhl{yVtGowA3WnyMa$d^cvrUmq1eZe+0$7KM45#L#n}}<)MTbk5P753<?$x=C+V((83rCL^3WWTv2rzo9H$M=RWSG`YNI}nw^zaI_+pJU{wB-2HBHm{swSlW8?W4#A6<k=lOwv4(C(jx%1pzm^BzgK"
    b"gBHU|`pUikzuf)IXf(WtsG&HvI8TEK1s9TS*J0C{95Pk-J{x+fiW69{IEV9DCaN-T0wC%2>|-Kt8&F5smcOaQ8jj6iTV09=*OPTKrs{hFg?cy1nNCF&nuz)a&u)xX1ILVx2T#z+<^ja?(KQD>^Pt~;Gc*;JyaASXiumd%tUEyA>4UwHWw!m-9ZRXcoRJTshLDb`MRsqz14=2Zk^L<W7hgfNsfV(d)VR*R^pSq@1D>1lCHC=SS{uB@v=adrOp@8yqmf%RgnOKV2CWXBn?9#3-_*9!YbeYCA_JEv71sg3Q0I{b0F$l&+y?VMOjniLQNhL7T|L4VAFoIwD^eumYnZo#MmcgB?h+A?rggXm%GS$NBB9AUE5Is5W*xm6f`z{F4mprjO;J1hYSEqIk$xTPGQz_$@v0lLE4ocG"
    b"UNkOiBWK-ym1qMuCUT#DJo9K>%~>8%jcnGTBw|(WE)@(`L}3e%cyi(%Kh|z<;{e$Bt()XzyL#QPl7IJaz1Nd${b{x+M7?)x&kF6E=(oD7cxoP{WUS&W_xFG+4y<#?OY<U;wCgSL2<>+#&>}J)TtY1tnXoY7D3!g1Ot=U)F3P%e;=nPcj@%LTITR~v*B>rj2Ja{(n;AHNmELd#<NWs5r=9zPcdqDZRWPV}I;1@;q+TCBgZh(yJdP=!Ro^vNq{6t$BD)<-w?Uq0rHaW?9}b|YD~;7}u>Dd#yHt<Sk|ZvnwG`xejP{TJ(Z!PQE;5Eia>kUirp9q6Gciqa<287FSz7I@a|lWyV+<$gGiz{D?(roWd_q4MTUn%_PCX;2$ebt#FJHk6KA{dsT&WX4xzRNsm5FZCi&siF0x@a3"
    b"?r@RJ)U|hPtghTRFqHt!gcK+vq?Pc0)!wghcTSlvbL6B<P<vXrPnyZf7;kX+^6N0cy|JzkTYE<ztra$_N&-Cp(t#Hwy-^HKLWCrp>4*{aDT<TM@R-kp6(+!&Sw>zS5vsv?<-l#pi}ndrW-kFzSc-pv;5o#YixPPaMOA|PUKD<yaNG54QARA7kIU6eZ=cP=LkbN>YKg6C+UZz-&_~>osD(%+@#jYnL(NNLH@o2Ql4k(V1-`fZFC-?kVIVd5_Sd3<{*krHXPrlCziGPfC{Z!J&M3e8oeLTFWYHz2zUaZU6#gXbz#GI+9etykPAGKfOH=Ptaatzehe7kGV){irPaiJfgGt}EMhr-RZ92bpipw}8YX@9I#1OBZTLY1{UEV4TO&^!rh_OqhTSmeAB^7m<1DpLMX{7d^_@Xy1"
    b"w~%K0*1keY$J?S}XZXCiazpUVbo(<hTIF^h=2r6H4zx`7HI#dJb?wPEY1Y=SDB$bd(P)WFf|ZhM!OT=t@8VH0*5A5r15g~YJ2hY(Zjh{XbW%b-Mdgx2q;9}Hr4&{(X5Dy0f7z<!H?##3eiTHr^<q_tRs|W{Tl51C^!kXh{KV_OoUzASWNmRuI~gH`3+OrOq3kqk(-&C{C4m^BRM|}SJ^EInWHpA4HHN@Cq>{;$#r>p7*~M>bf*7Cj(joaqta2#e`=Op*ut0~7vrY5CwyIO9ziZYir}ikQX(NVuaiaCrGH*>=5%jAPdm)B`-*ri3AO4}e)lp0oXLGLgy3du21^36Bn+X<JiKfjo+yQTA=IiJbkiSBDI_p&gyUqdM2CL-Gs*a6@Fx|%lAz+Hu)MdQsB}BmBX#LZbxA55U"
    b"qp+R#9B^y~wJ92<p|nn=&A+a}C0Qn;G^P$rm%B|j+yaECAFj9+;O|P(4Ia*L0gP^WL00G~wv5s~_z&PObiBXXjb2y?m>5Z?Y(%5Bb8@^|xj9S0FjZG)(AP8MZ7(44G8I7a>w1da`%4PbPl?^0I-iD8$}fIk`}m+wd8;$(y@;%%uhq-I!SOi$G&zh1#A+NhhGp!BneEe5uw(Y|M{0G~;ZnLFswLel4Y6%@IDWx1wzZ1BO&!Hi*=dkB{-xu(C@xGUKekZ9WZ{H@OrRH#f%DNp7npkiNvM3O69GvOn}Pw{C=36emv}jmYR7GINOe?nymo}UsH?~F_}X(WK5*eO(Lq9F_M&uFcQ#{MektL$X5#tgNe;8M+oNTkB&NEsTjGO=2@6+MLH*&avOVxfEX4^<^ACCVKBVxH@=gy*"
    b"g+pm1d94kXWCsf}X@zH3)cH6}Tyb^)a7I&Rd`T1U-num4J<)xWRCe*biUtMa27{Y*hB*^MM9d&OIsP0ioz8pW&RL-S<jAe^(KgJ#CR|<nob4|6&koz?8XR^Falb_sWR4syAec7Y!k!>Z*o({0AHRD{EU<lS&#-|9Pyj6&RHNcLKCmn^Vc46)QO1&?gM_WW*~_;QSq7M6ilGe2b9e=oa-kDk!(<lP+e-G)HD8*s1=T^gtxg+&77D$1|6&okC!en#PZ<F}%9V;7VPw%1+MCc3t?2*uZ&%`@K~gNk2x~f&`>w2@lIR^!A(+t?S)x$JE+l4C=yG7LZrm6tDIYD#NOw@KmPFE9667g@Hk{X9xLOwl7Dm-wFwGQ+4}wR1uDYo6!b@ibxoj4A&Fs!ro5k1)<C=wSbhn?=dY>5>"
    b"#o`zQmhM!P4d&rYYI`{8P*=V-lCP$ZWgC_V75;40IfbRYU+AE6lfK7_zg0Ux-)qRYn2^{zEh~OOdMjbqrq_9S!|KR!zro#u6HJ;lyzm-Ij~HFmW+UYKUf{0h-19PJ58`!b=PkXzEX-QRwC!`_kP|-X$bF=|kRG2k-|zNm&0fyL1ONAI9S*F{y48y$RV=_Vax#z@O(BiwYc!Y-KupchoJ;7pe7Z$xf-YnX>jk}I00000j77PL_qD1200Et%0j!+}vZA2MvBYQl0ssI200dcD"
)
H701a = (
    b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k;PZ4E`TzhKY@9H8ux)!O4f-1kZEBMWWAZwETl|c?k$&yA!6nivMy)qpkZc+k0;4Z-C|=OK<&++YPe@f;nJsXy)mbfFvQOS}goCAjL?JLMWP4irXC&Ar2W&jc(D9Wpm&;H8S)`cA0sbx-jmFloR5hzzHInA1wW~@5zMH`aY{ZSe&l`AxFL(V#_&~^0{5;2v%qR*m!UW^EV`a5<!v)tIjXkZV`}s4BKvMRGk#ZqlR8!6el<L#s>=O}4+z+dR4O-Oyk81W+j@O7^`!@UkHZq-Cv8a5gI^oXINk*-2cPF7i2OTNnGNWyr2`JPnBUF^0INvXX$CX5s&y`9u{M{^QzawX*gCl9g1EQ~3qW=L$@xolwes+`le9N!#3p9L%Gv3l*HQq@A"
    b"tgWh^n%;_<K(FKP`V`O<mH@PgU3;eM{j8YSDie3deBns>F6Sgpb?#mMAQ0mFb)TBAvbA7O+=Y1^j&Wcv3!XWhds8b2QcpbyULbb`?X{Q*omKK}#;>>VwWw#Qp&#Q~k}q39)Wm2p7VUV_<&vfd)PM;k@w=mi2c!GAMnY(pZfHtqvn9*eXNqPeKh+bxaN6g^1`=nG-KABg{-z*`d#L6wr7Ol6Slj4N6kuRhMLHut$*&QPN#;!woj@o!kR`}8-?BK2E&bvzP;w+c464;84~r`>(p42B=gn!#il+XNjbCaKK&=IlP{2>mfv4C_*-m#l&50kbW^3m1bm-vhO;l>e-2J_f8D?53hirL->0kszaS>*7Lli!R*LGl4HX0RoZ(M1xq!72|cs9rNJTyNjl2v2&G)?Mr_h!;1bKR#h"
    b"qbdNG>e!C)X4Eo7i5N2ld2(cK=f!MEwPP;Dh(aPH;c8zlKAhPdSIeLi?~dN1DP}aF`QfX`1>g;zSp}QNk%Ud+ZTc)b0@hS)dFg>^*$1oGmXqu0vs_!QQ8_NpE9>IVc3l#4!1eG6P(~o)kYjXmVcGUW0VYj^Iu_NEgJSwh!h}FP^;D*}NLa<3lbR#<ps0;mqXR}Htc7ZzZ&ERU5ytj`khBc)<5LRu7G{B>my+0x<BP%Mw#S+vROl%tAY_rQ)NX2rxwsc9{~+2B&}n@MR)(j0FDJbrJ>lEPe3SzGE?|7BXp0fk#L2Lk(>{G;&fHEgoXK0a6Iu9{RSCH9Y@zB4i>sV=IxC~+j0)zn+M7B98<>*lU4ixncK#_i06nhQl4Ig%(f4P;|MaR3H?-$pPk+crsA#Tl9)#{OHiNye"
    b"{##TWLkf{#Q`Ps4Qsj>Q!+5GO?!ajpQ6OK}gBk;TB|#R0!zU0llL+{E^1QZj+#);Dc#7N=Tg{~$tVWL06?r80hQnLS>WXU7Qd7iDN%cjePR5YZ<ZS^sG?9id$~EP2u~U?X+9w%<<kVtb2aZHJ-mFmR1~oa?n3cC#7JHebS@ZpCLE`_vK?C3f(EJqSi0nAGm~VDR;`M0iwRokR_iNnAtwGzBJ7NSIpH<p)V<#H8xb2@~k=GP}qjQT#LYk^a<t##Dy;LVHfrryjg`i-5P)tKdC-<E-l14;@VruUxqq@{S8xQO?UT#>aV9YI}zVi6gj#~qDy7TLYmBMkC8w65n-h3)v2*S+&4lUH^*QQ5!Yt&){^Xyg31WP5Tg94%z5UjoEF6xncog+3i^~J~=o2(5k>eJb2kVECCwPW@M"
    b"_e2n&yQC`2mRZwy)Rd8_eE{eg9khgTcZ0C<Ag>=~O97GJHmF^%AMm?Q$qJ-kUkptyVVoGd49Xg|zXrn4@S4HCZotBmDH9a>{g`sYX+_c*3BEG+A0JGY1?**Gq7_kwm%82oJpojqQ`lZzzFervX0$~BD(Ap{OMcmZ16nMH)&pEcSaL;(xpESG-U~SaY0O>^q<t$dCeh4*L&o#fpK-myL#BT5b$*tFjjcby$BdiD<^FLFNkysIk`UG&B$|>_TY%=sBH3UVBr?JST)xX_#YZQ^X&7mO#LZs9y!~rz3k{=?#AYi#x&+1n-r$w-N-ac$Q%V;TPIb_{s8A8kbQ}Q-C|Cs5clU=Xyjr1x7fIl2HJnfjX9|nV!0=lOd=mu88vOa+CMhUSNEY;wg=Xon-G^AHRGap4FV)J{!<_f7"
    b"wo7eNl}nnAx~e&hNo+lQhPh~3)Bv(Db=vYtTzv4)B91F~tq5X(O$QomGB743%hl7`gCHO+H?h^S(sFAbJR7`}Dpk^<2Pj33poY}$YXyBp=v|+~77&;eFPDf*V$?>rpvY>+8u&*c?8Rd&)m+-c6k3~PP=z_U_$-$hAZ`Bb$K~!};`%&bgb!C?pPbRQP49?Vq<CHNpky{kL~*uC3>=xyF+LQ^^%*5E5Ol~1{s_6H;Wqvn9bX65%Vd!ULFZNEvFjf@fmKwYu*Sktk0Uj(5~n0vP1w&OgD^e<_*hR#E`knvSUgHq2}pDOm1rhdJ9R{4Q6HmVFom_MOw!jCjl|n%H`Hl`BI7j{)1xTv^0E@8rf?d9AopLgkj4@k#hmv)hf93-Ii`;H?*(RmY1vYz!s^vkcwZ^=?dvf>mi$S;"
    b"!<_f-cp7XqU(3D$ciML4yiLmN9D1kO^Hce{X$wWe`iVo@*sH-mU8wEJB6<T=qrcv46JfpLuUrW0Tk>cM;`#qNBq9PI)2Fo~<L|fz!ho3x4yibe$_CtI-D&Z7rIG6o4o@m(4!x(QuDw{RtUXzh^jVPnG_sqM?Pon-7xgr~7l*aq)V%}gf|3m@s65&g<DG)0q_o~o*((jgK7|8Bi0gdl5#Gy~#00AGhyfavui$ZC&N%$1Uz<MZvLM$l962{voY$yArC6efd#9nY8|=7<ZS0!wG`yX#Oyb#_pWNuawG05oH`mC?l=7iPWA^w<-NJ5J9{;3lT%ZH4j$^zek>4(K0}i%G0IOS`2v~#&TQyo<SCAXn>qETGqtdpy&NVP!59xtEkT)*S5Mpurd`F1eD8PN{<5C}C%u+@T*SNQG"
    b"aj1Y{6Lr3Yw`Bu_b8n{6UXR;$%uz@TYGTA=d(^(yr^)KcBUCI{&?}s=a*28pP6bP45vX*jK-ZhEsrr4p;m3Pfjh0->pwv_d>g&NDV}wG(SuNb}I$VG#TGONmq&cH|f!+Zq#fx5NV{Y#>#sQ4c&@96&m)8N4nxN^GG*AqI5+tef;vt>?Ri-?gfqTa?83&dic7zN(<J3O{Q++<*9Ip?JVyqF#J925ygnddyN`ZcHD8;8Ct-AyliHDy6mD+lzTO01=XDJgsH(-n6E`kNRlmCK50FPCclyRr1^h;hbY^J?S<6Dry0Sjz$v}PBu5>y)xD)Z1hje3E@#MEnjr(8feHZ9sJ9T5x7_08#^>*y$^jb?g&*{LT2vJMLwfdXuqM2*x`dw5dVy<Uh^CUpT+O1KO*<p}RQu+%nNT&$mb"
    b"*AmE6UANz0I~7YSj!*~a*5MO2M-pC3SwID&gfKVi8#X<>ShJejN;G&m8`yRSw4@1`raY{*52AbgP9ed^Nyx<he=kasCNMVC!mosY0g?Eac6xUk0)CYUq5)|3a8Q~MDok3mFCHDj`fm^NFU4faq!k7u>{8JWMW$M@MhA|uLYnwyCa4mTT84W@n-@SnWPl3%F1Fls22$Cc%Q%Qmh^-lJSTa8TTKFgi<H2rTPm7rO<XK!^z(jARBQ%tfE!HHTY%-g=Ma^Mv=3_It88apA%RR=<RKXp##YJzCYiA~azK`&j@RdYe6ONEb+G%Jp<6NqEPu7gh(v6^Wkhuxku`nCp>=ujA;A^-apUZk9<5T(Kp<qth$D^ttuZG9}u2I1iZ$k@=*&9c&3ZyBj%R!e#XL-OSUdITBp*=u^84^jG"
    b"x^okEbygGSUv1SRm31=%0;BBiP!iHYF>G|Yyp<<r1}ZKwiX|2OuXQTr-!bjz0EoLEEm>lb(BGJT;|rD5FO|7ZU^TbJsCr=9S&q+=CMS~e1)<_6Ne^biSHm?`)D3ObCJCU_feV2U43F_fcr~Q0i=M5pcLJ87;?}@KB9mJg0Z7Qg9YZR?A~f0*TB6UHyZdS3!kH{mND_JOG^&4mlFFJBMeyGgtwWs|`#)$c-2+x=yrDxUQmd|!Mn}q$O-uV7rV}PTmt=g|OQr3{gS?0h%f*lcXX<{`{mny}LuajQ=fEhHB%8P;9u1yp%!3>{Ee-h`?P^_8YD}At?GjR!*%&v+3I3c56m=~f*fwNX17e`5(Pm@7u<9nWQTerP^5rU5NEG;`uWJBiO|}_+ij9<e;+%bnwOf*kuz9D0n7e;e"
    b"tNgf$ALG^gNjAU~B+&T0&6E{)X;t-=dFU1-+AynKAXN?YH8Smxz)Pxn3!w$0;pbD^Ime$^(7;bT!p{|&ok17Py8XhB0(`{lhLd)d<GKA(0C(iWD$tRBIUvhCU$)X-6&8yetX9L=WYoSR^(9%@IL-X+?OpoFDtTBsDNHa2tI8pzC5LE#_pDZ1p5Brwk8C@~Bw%WypK`vK&kYV=jf^?=V97fp#xzQu1w_^~i%}sd=5j!^PizrR;Kjwc*V)jt4XC*ISiR#$8yXzewrll+T84%@mc=t3sTB6#k?zADnoEz50i;?s&~sI?c?M<xG81TT$cy$UzgbB3rxD-$E~Vu&gXsHdw`yPv0xLH+OR|VoSSn~E4^kAIs+;hCODJq4x4f1`nL`un(ic@8{@M!cp=C2It;;15WoYJg!Tf$W"
    b"JeJe?jUxm{Dpu;CtnSOO);Suzv93F+lz*-k|LZFw)&J!zsmtOn>1TrsA&WY!r|=|I(M%1KxY4T#HYb%Kf6VAjhy2wt%p)N9^#pg@+Q1?i?N<g4?3n8q+SihG<`0F=ZekW>Xv)F1siE9sbRM4Y9C^5nHsvgqJ5~Jukj8&nB;p#zm^!iw`^Qe77R_EyIw&PE&+Ke<mZQqRctfcnO;g%S;1Jm&47C@T!~gI1Z^{+GKCEgEm~x*>k~Gx?tcSAG=xZmfu6E=~!1xDLMk<ycCMZivLLb&=^};&-_anpG^lXz-wY1=UATx`57QCydvR;|46niXiROHs{q=k8qCl@-_PG)0MZe<KXW6``vp4g##Tw`K)Y&(+%AABc0xQi=6+%1z<G}kzB_m(&}IiquQYakrtF8OM&W~b*`nXR3T"
    b"-QjDOSN6Kx6rE^IH3tfy5P;VOA<*Ze@RFL9OIHGyTW+A&VlHFNtD|2GrE8H9H#LyK5~PF>8h^?;<W3EyenKcY&mbp@Y+}-ZKa2V*ErrtcR;bQhy4y@Z57!q&Vx&dE)Q~<PDT)-y7p6T9eSp+|xVma+iQuah^PeX0tuUANxfLS7-%ovpShR1WR8mxQ&(N_jjyN}^46Cb4rUAt^Y8_iSagE8>0gJ9~D4ijX1$=1z26BDDjKX2;5`2cb2EIm!T=7-l)PwarnpiqJni3Om?=c&S@CW(`mvH4o-Mq}eAJBvZxi!)?BJy^7+adL#Q(J;EyCNN%uz8*yiO68FzYV8eGEDF<YyV)clsTV}fx3-jND`aec>AnEu_rgbn+>1d3ZdnII_pE@_PGG!G4N7mISZmMa;180m5qgsO<7l2"
    b"eW22OwjSOXRcrGcrC9oH=MS~&6U(d7<f;v~)+jV(iY#(=OeI1IIw$rf9MWpwCf!cu4wvji(}@|4Cz}K)qbVgF(0U$VT3gsA?15f&x6R6+_dIC(uG)vcmL{6q8?oC%&cuPqzwB)7M?dOujUb;};Q0UqFS2352vukq1+9qlPMqLJl?rh`l+k!N+Msm2Jao~D(A$vwY}mD0MBt9!cxW=MxUR}CHe5A}0te<-{jD!VPQy;lWaQzOrB2&>Gg#L?rU!#)*7ncuD~>iM4&NNdPtDeI7$(+rHcQC-Z{VMCI>O6uF($S!+74A6cR!=F!Scq40YeYb#^TQS;GA`>6Vx{Px7r?!g-wjT6d09p2z~I*jo**TR97SXjKzUG^>5n3HTg6lYQ_i%<R%9`9+eT--ILmLCJVd07FF`Phd{@s"
    b"dS1By!*HZ-b$ci`!tQk*8JPxu+|eVaWeN>ZR}fI6L&Ox+DiD4>-CoYYC66(99F^(r6@$Y}A0>2(wIZ@#7al@*;}(fk*MAwmfgA!=4xpTSw16~c2PGemP;$T*S4`8}np`h#E#ieHk~&}W3&qOON}C5g22`nSB;^CT&*7+!i!4+kpvh=K(sIy4{1^V!Q6B+RkYdaGn&J`*o6>IF_Y;ka8UTyQKrhL+D)xcyF7uLi4~Uy(x$^EonQUBNc>SSo82#pbp&u<T;N7#|M|g9Iss-Chbl_+8nKi<Cg015Ec<;}KH6w)%UCDq1s!|(0ga8ABrQG24G%3Oj9bw`nLl|z@M--R*^V|YlGV|xsxfrS}lZ9OhecFl}#m}R8;eBy}Dr@@M*8w1@hD`Z6G58ff5|SjWR6ZEy8)UfptJ{5V"
    b"2txe@GU;a*3;_%)FM~toyrc@fSHshs?(GRvjeao0rs}(9APSD&y;N-1S^-hkauqf8uwv5(bMSwI_664+j8KxdPIF07VIwVTZL4XgiuqZ8?qw|EXS)8J-Nq6DFT)>01WN)C{+1P2yq|1<aea%AoY9K1qs1;A+{JY&Y(v|%pyhG9zUn-P#$b1&NhByPX(wSS((btzhbGCj8AP*OwFH*~CLpHS@Wm{6P??%^gTGJa?Fr>xdYGHM3{+9DIKw?S$8tkKbT~d=76Pjh?3IWytJl0DI1#RHLA8+&f4LTBpS;{!EJ6L7xnv#|)0=!20X$x=!51;e(7%ots`jh97$ZG$sX5s=lz((8>+f$68qc)jtk)x+GBW%yxZ<<&tK`K)dWJSlBZqHr>hKOgcOqCNpv!>o^?MKsX)_aekkXHz"
    b"vKY7}p^MY>a+8Xit_UD$@*)06y`CdcNE}emoCG5k0O|+JE)pSc8|R&y;S#~8oC2!Fo!eRjQh_mnPi38z_kw~O0v0$ZMb;^1?~3Y)CDV-(6M=F5Y5y?l_o#-~<Iy7=4Ht!wGWlevN}e>2${wmae*u0FB-d@IZbyAKGTU7tLl88Mp&CQqT@V`#H-y1@4NG26-P(<jv-UFZrY$MATn}<Iss#DX*1rp2OZK=)!Oq)VgzW9L6&Y0YZ?2Y9=hT+y){P|sSzC`8w-2NT{^tH`+n%v}5)TnJG6sy!=RhZ-m%6L($XFDWV|qNmzcRXi+Bo2u=F76Nh}s3LqnE=@51tTUcqpMid0%#WL?Fqol4Gr4Lv7G%SNZDQ76Q5Z){Ip$yKv}j<9IGe9hZ0mY8ri9g35`YujXqV=UtocSK3r9"
    b"wIwx2ITEq{*zX1+DIe3xfD~Evr=5bw4z((d5b{R#wg8Ln|L`I=Y0a2Eg>Q*GPn~DGx1=7~!`OI!Zu?1cUe4Q(CrJJeaXJtq^s6vnKl?~r&z3QZ_(sbc?#JdVU_@kshitWp`r`IEPgKphY8)wvY-te>sLw7q^qK-=?brNEq#%#RyD!OSHl=`hf^qtb2O}jlIhHIbYS$$lUES_lNHBP%d!CRwov+ya?Hcj%&6DK#a)@{z!a!Fns2NPK)2nUX*kMI0FHGf*0p{~4$yhUfGC2TL=E%ixaw9_P!z5p?eGj>xwN9>dPxq|XEOrUio+`xwr?4Q;TYLKdWh|yHO%z)#daNPn5K-}Rpm+bIbZ7$?kbMX>5m7lc<i-**wbrmp`utwxfX04eF~DOsV%_O1DdmXuU8DY>HDnWCbLl^3"
    b"@(0nE0M4jPM)mRv=-zg0%9yhnMcMdAG1uBCdXdo<>a0Y%3yFu9B-m-yr_7K^8bkE@E6J%T)b2txUVTo6Pc9X1Nhr&N4uc<5M#b-|czkKd0_%<QymlZ(Z1Z+LLyLq@{c`0-bJ@NDuVa(RI7Bj0l0#--A&e5NsF;#?dq+U64Qt>dQk@Hw=UV4HQWL$v<4h2`59xv(MBx_~RLc7Ngb+dPh?_F&w2>kPPu8~=UosKi&Oj{l4MgxW=mn_t+4m=(d$%xCv9mGZ%X(FMBbM?gA<z>R==UQZ8fo3=vxAgr_Ub+GXs>J_JqtU)EPAa{WM$Y}I3jw9ctz$pu@V*zL~63bq^llxZEn%NY>4HIRwU5Wcjgz^)z%~DQDS@mryt%T{!Go0+M#v;k4{=I9!gt~dmRC}z=N{H>|e$k?$AQ)"
    b"d-wT++2$8O0OCL&iAU!;8y>jv@z&);eQ>j4|3PDk({LT9lFsup#OcF~a5WpB($sc9U}=pK&(tph)Ke%&qOYg`G!ND<R!Tb)MWBkQQ0}9t>e1@b+pm&1VaWBmWq6#2t2BPxn9BR<;V2gXj&V37s<U{)06HV5bMd5jSgG)M(i^Z3N%`<QY$zt4SdO_}a$XS!QX1>}oOPlYauz++=2=z7rb{MC*x>#13~t{UNm4wfEPGY=VGsaQPIE;-{;7$3VD`(|v`yp@)?2JOA{q?Gtzdb2e_E_2heuO*@D4#t(yw*VTIkoIK4EZ{W1zWfX+S}>=!-}la@f=mJ#o%UI-8#}cW`;#GHcf*Vx_&@FTCp#dse2W`q2|z`@laAZ|9DU7>!inQl!--9goQh@JK@dw^QI(<y67FDH8@U8y&W4"
    b"21n|SDGi$SzyH%<wwa!k@+4i(|9@>R6aZH4`O_VW(WIj9H~w0NIp!SqXJe^_bj}-Dy?nb!Ix5%K?9$>4W4;CqXa<K*U_e8*SeF+z#&*mERqKp!qao{&f(V-DF=!8{d)i2fmm{$_z4V0&BAM~UA3n^viW$3^c$%n>GOd&&6+d3H+`b>f;NLMMkQF@)GKm1X+c8r89vn)z@ndH%eYmQUxm%aeWIpki2AsUli3aQmeb+X>33>iFAQ1w7mf5!j+?HtiZPdZ8W<f@)2F<JXqssZM077x!R6AA**b(Q`&wG&{!!!@|wdi^(&#wy31PcJI3e<oRIbSwM>4cx(>j__Rh#%w$n?ynXb`+;*X8<SAYI1x^``)YTOl4*a00000d`;=Kg$McZ00EXZ_2vTr;dSv5vBYQl0ssI200dcD"
)
Hhigh = b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~w0x@Ld1_jb$C>BXTafM<<oLcv$7<kA_8IodxEUP*4EPc~xz`P)x9D@jH3JVjSu;mM}cu&$&H5xG9s<0xLeXIZ!VCF934!xuD-FqP+tbRSQ(hAni*ToKZis#>=&FkM{|H(a4J76Cz`DkrtHU4MKJd!~VjPMeklKy}nRkCR^RrQzNjBk#5X77>4zW8o83+pv)tIKXl0hz*ri>PFkB=dhye9iC1t#Qy(^Zn`Ox!9!f}KfT`4SU>1a8=z2OujR&Mpm_$7=22$&S`aTu<JW-TOJqTquhU*B6S>M^+Yw2Yb8HSLziAbVbfvo@l$^M6lE5?CH00E2w*#rOp(G9YUvBYQl0ssI200dcD"


# The seven-step arm at high second abscissa
class Pair7:
    def __init__(self, l, r, m, t, kind=1, restrict=True):
        self.n = l.shape[1]
        A = sides(l, r, m, t, kind)
        self.M = [arm.marks(m) for arm in A]
        j = np.r_[JJ, -JJ] * (S // J0)
        fields = np.stack([arm.fields(np.r_[0, j][:, None] - m) for arm in A], axis=-2)
        self.ranks = fields[:, 0]
        self.H = self.ranks[0]
        self.dirs = fields[:, 1:].reshape((4, 2, len(JJ), 2, self.n))
        z, earlier = zip(*[arm.joint(m) for arm in A])
        self.dual = np.stack(z, axis=-2)
        self.earlier = np.stack(earlier)
        self.adj = None
        if restrict:
            self.adj = np.stack([arm.mixed(m, j) for arm in A], axis=-2).reshape((len(PEN), 2, len(JJ), 2, self.n))

    def data(self, f, l, h):
        x1, x2, x3, u = self.ranks[:, :, f]
        y = lo.reduce(self.dual[:, :, :, f] - (l * WEIGHT[:, None, None] >> 4), axis=1)
        x3 = lo(x3, hi(self.earlier[:, f], y[1]))
        x2 = lo(x2, hi(x3, y[0]))
        z = hi(h, x3)
        ub = hi.reduce(u, axis=0, keepdims=True)
        s = np.concatenate([ub, ub, ub, z, x2, x3])
        levels = np.sort(s, axis=0)[-1:-4:-1]
        q = self.dirs[:, :, :, :, f]
        prev = q[1]
        if self.adj is not None:
            pen = lo.reduce(self.adj[:, :, :, :, f] - (l * PEN[:, None, None, None, None] >> 4), axis=0)
            prev = hi(q[2], lo(prev, pen))
        U, V = hi.reduce(hi(hi(q[3], prev), terminal(q[0], l, h)), axis=2)
        marks = [[(x[f], y[f]) for x, y in a] for a in self.M]
        return (marks, U, V, levels)

    def go(self, f, l, h, mode=(4, 2, 2), more=0, ways=None):
        return test(*self.data(f, l, h), mode, more, ways)


class Prefix7(Prefix):
    def support(self, j):
        return reach(3, -S, posroot(S * S + j * j)) + 0 * self.alpha


class Far7(Far):
    def __init__(self, l, r, g, h, n, k, t, minimum, choice=0):
        self.n = len(l)
        self.step = n
        self.sign = 1
        self.t = t
        check(t == 0)
        self.k = k
        self.choice = choice
        self.c = (cosine(l), cosine(r))
        self.y = (sine(l), sine(r))
        self.geom = geometry(l, r, g, h, g, h, t, 0, 1)
        self.rad = [norm_power(n, a, g, True) for a in (l, r)]
        self.err = up((r - l) ** 2, K + 2)
        self.prefix = Prefix7(l, r, g, h, n, minimum)


def initial7():
    return (np.zeros((4, 1), np.int64), np.array([PI, 13 * S // 10 + 1, HALF, S])[:, None])


def walk(B, mode, more, depth=18, sub=230, early=True, ways=None):
    f = np.arange(B.n)
    h = B.H
    l = np.full_like(h, -3 * S)
    cnt = np.zeros(B.n, dtype=np.int64)
    ok = np.ones_like(f, dtype=bool)
    work = 0
    for d in range(depth + 1):
        block = 7200
        z = np.empty(len(f), bool)
        for k in range(0, len(f), block):
            i = slice(k, k + block)
            z[i] = ~B.go(f[i], l[:, i], h[:, i], mode, more, ways)
        cnt += np.bincount(f, minlength=B.n)
        work += len(f)
        if not z.any():
            break
        if d == 0 and early:
            pr = h[:, z] - np.array([S * 12 // 1000, S * 3 // 1000])[:, None]
            ok[f[z]] = B.go(f[z], pr, pr, mode, more, ways)
            work += pr.shape[1]
        ok[f[z & ((cnt[f] >= sub) | (d == depth))]] = False
        z &= ok[f]
        if not z.any():
            break
        f = f[z]
        l = l[:, z]
        h = h[:, z]
        w = lo((h - l) // 2, np.asarray([S // 24, S // 20])[:, None])
        b = w[0] * 4 < w[1] * 3
        i = np.stack([~b, b])
        f = np.tile(f, 2)
        v = h - w * i
        l, h = (np.hstack([np.where(i, v, l), l]), np.hstack([h, v]))
    return (np.where(ok, cnt, -cnt), work)


def sides(l, r, m, t, kind):
    a, b, c, d = l
    e, f, g, h = r
    check((e <= PI) & (g <= HALF) & (h <= S) & (t == 0) & (m <= 136 * (S // 256)))
    P = Far7(a, e, b, f, 3, 4, t, 3 * S // 4, kind)
    return (P, Near(c, g, d, h, t, 3))


def split(l, r):
    ix = np.argmax((r - l) * np.asarray([100, 55, 47, 63])[:, None], axis=0)
    p, q = (l.copy(), r.copy())
    at = (ix, np.arange(len(ix)))
    p[at] = q[at] = (l[at] + r[at]) // 2
    l, r = (np.hstack([l, p]), np.hstack([q, r]))
    z = norm_power(3, l[0], l[1], True)
    v = norm_power(3, r[0], r[1], False)
    x = cosine(r[0]) - 2
    a = up(z * reach(4, -x, S))
    ok = 10000 * a >= 3265 * S
    u = cosine(l[0]) + 2
    s = hi(sine(l[0]), sine(r[0])) + 2
    s = np.where((l[0] <= HALF) & (r[0] >= HALF - 1), S, s)
    ok &= v <= up(u * np.where(u >= 0, S, 3 * S // 4) + s * (S * 662 // 1000 + 1))
    return (l[:, ok], r[:, ok])


def basic(l, r):
    j = np.array([0, 24, 44, 62, 81, 100]) * S // 100
    m = j[:, None]
    t = np.zeros_like(l[0])
    U, V = sides(l, r, 0, t, 0)
    a, b = (U.fields(-m), V.fields(-m))
    p = np.concatenate([a, b, a[-1:], a[-1:]])
    q = np.sort(p, axis=0)[-3:].sum(axis=0)
    return (q < S).any(axis=0)


def apply(l, r, p, early=False):
    m0, kind = [(72, 0), (44, 0), (108, 2), (136, 1), (0, 2)][p - 1]
    m = np.full(l.shape[1], m0 * (S // 256))
    t = np.zeros_like(m)
    B = Pair7(l, r, m, t, kind)
    return walk(B, (4, 2, 2), 1, 16, 120, early)


def leaves(hints, splitter=split, start_depth=9, end_depth=40):
    buf = np.frombuffer(lzma.decompress(base64.b85decode(hints)), dtype=np.uint8)
    l, r = initial7()
    past = []
    at = 0
    for d in range(end_depth):
        if d < start_depth:
            l, r = splitter(l, r)
            continue
        n = l.shape[1]
        q = buf[at : at + n]
        check(q.size == n)
        check(q <= 10)
        at += n
        t = q < 10
        past.append((l[:, t], r[:, t], q[t]))
        if t.all():
            check(at == len(buf))
            return tuple((np.concatenate(a, axis=-1) for a in zip(*past)))
        l, r = splitter(l[:, ~t], r[:, ~t])
    raise ArithmeticError("cover incomplete")


def verify(hints, splitter=split, cone=basic, method=apply, first=9, block=1700):
    start = perf_counter()
    l, r, m = leaves(hints, splitter, first)
    print("Covered angular boxes", m.size, "load", round(perf_counter() - start, 3), flush=True)
    total = 0
    for p in range(10):
        ii = np.flatnonzero(m == p)
        if ii.size == 0:
            continue
        phase = perf_counter()
        count = 0
        for k in range(0, len(ii), block):
            i = ii[k : k + block]
            a, b = (l[:, i], r[:, i])
            if p == 0:
                q = cone(a, b)
                n = len(i)
            else:
                q, n = method(a, b, p, early=False)
            if np.any(q <= 0):
                j = i[np.where(q <= 0)[0][0]]
                raise ArithmeticError((p, j, l[:, j].tolist(), r[:, j].tolist()))
            count += n
        total += count
        print("mode", p, "leaves", ii.size, "trials", count, "seconds", round(perf_counter() - phase, 2), flush=True)
    print("All checks passed", "total", total, "elapsed", round(perf_counter() - start, 2), flush=True)


HIGH = (
    b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;4`ZVmt6n_YkXn~0DTSX+w7bvo+bro!)f5;^3<T_ip8|A)9|$XZY!UE|D1@U6#3JR0~$>%rsswdljdN|4|OyMc8Z6vrjH=&NK<eP_kKf%>+eZ%A-T5T@<soa%6MQhZ@Y)PgxbTMak$pq{%X<1)S*|SK+vOc?koCqq*o1ws@4+WCw|A_cr#ud#W(XkZFF0tXk||HTtLx=InH6^_l)eL013^odtT13?Yw`I;Y&fUtDLb06_fjq+7H;I0F%n88k=0KRF3Ng`E5~YAQgkpZ;7_Vflrk~sZ{(h*QC6W$*j5I`+BPBqi=Y^@151p)1@A5Z;0-GAf4JF`Kxw`-2;J}V939HFuk+>3iz;228)2fIoGMj$s)V(12DD1aTC)Uu1L*oxYfeO"
    b"`B!=zbS|2S&#Kr^-o}B=Sb};AMRdDC3;j95E@}ZH#X?-j=ufv4>O(4fQxjR%+!)K73!Egie@CS*ILnL>vpXyiGkT{(cIAkj)C&X#2P@}ybpYjqX}ZN<0mF%h>sB2^5_ZV9rH@y_OjMQT`L)pMV^3{2R-i%H+Y<AGk}Lg*kSyu&*7P2*A^mc>pVnQJ!0nntW-YiPX}ec@bejA%63=n^zb@Q0uC1oSiqEqBo7IUTQm&N;W#ePjjSX-F4Dbrh1|py76m?+ipdw?|F>tG;@gwWhik4lkaKGyyBg<)|(^G47rBZ9@Wnuv~EW9cJ9X;s^J3ao++LzXr5spg%(7sR<T6fD4ReA644z>?B<SO4}omRYrwRBj`;uzyO(o1NfR*}8S{`NifJ`R^T!SS9-Sh;sgXa|~oGt1QEzsn)|"
    b"#NovrKDgqYxfl^4lb#%k>c1tincoz65&I45NI5JQ=zt!4=*z1BIp^_YyUBXTt7nfvUa_s#9>^8Q7DjbZf4hTZ!m~pq+UL7%lAA3PEHP->xZ~g%$jA2W>6o7?_saf>Zv`g=%3IkYptMvz`E|;|oRVdW%0}!1M0*yS_Mi$%$asi(L&vowfNpn1sa0qSPRJIHJ)B}b8VhJ=nG~oDohMMost<!+(pN>fyUgP3M@+}tt6qSH%bq(_)PZ*0Nj5T}D<9NT8t{Y}CU%Z@=F7Few);I|9=K?kBxNRg<9>1uNslbPuW0^RRagqCSBHw3sQ}3h&jzR^27*6$o?$rE0C`RyWuqg*x+(dj)}y6crhEWTfx>OC5;O#dvm~^UaWk$YrAd^iF7s#4^AQJZs2>yg^AQb%hlBp6!Nb_j?VX;Z"
    b"byx>a*_@yH@&00JAvMWb*&m++bx}XNRe7RJXqHOTV!<#DltDG$u>UL09ad?D0iaJMp53Ba*tY7e9q+@>NVgOZo>a7hTfB@9KDAm7N!}IBqrB7){+-^)P4-5IP*ye{YVQDLX}6+aPfCSYSr<uYsUE+i8ZhhMV(LCUCW))yd%9vpg`P>X-?d_=X=jw)ry3hVo<{PM<0agu;1M&+3MApL1H-!4fMU{TmkKrStEH?evuOD1&orE=Q*CmW8bL{Bb&;hi2JBTo!B#yjvg=`ZL(13Dh`|b>UOvtZKp*|*hUesgv2>{`-(ewE`+yV|K3YmUgyBL3#6@||$6Lc#`-fX5ekXNRs52nUK@mkCCWAiQ57<>eqNu#oTA<OM=s)3FDX2N_nLb}5A!o6?$6P91IU9VJBP!QkZ>gUdGfroe"
    b"`8al~0^0(Y>KDUhlqX49e`(C}o`y?!il6|v!<{7lwk;r_7Qmqv9h8T4{h3;pLQ4!kxY&aO4kod?BWNNe$aJ0+JUL-{6PcwSg1Vq<-QA(1%9<}nApI;p3!mV-iG>({*}{mq@VWZ?NT>iN4h*9w$P^^Z8ls@E;^OF=1*jj9!K_^AN`5sbWcUm~Uv7eu=d5e;EcRjPAzW4d4n?se7OMFr6C^C7B<DsZWv(H9FUy+RSGAQ}!D~6g6z`N;Rr>u5Ob8Ye_zZ_;^Sl%9^)IiMt-a^2^_^upkRDV`t3m*x7A-~*8T_->e#8$^IkKT3Yj^#NWNqPdr7PvJY|~ntbw2uLiiQMq&+E71@DTiedf50*U>7#ijEnD32O(AY<S#I<uhpwB-0zV)6-zO=JyH=kCs^)fJ@!dDYgw?xWBPCQ"
    b"b>h)LR)6vl=1*Z!Sla%_u_B_v%8l;p!ui;{+(iF@8?ytL6@Z_m={0Z{s0ocs;~?Z4zOi51@>sf+n!}*;?Us7|ET0x~Hi-ab3WmA|+~P2q&fVTc7DsN+!UvUUz?m~Z<|7TI`m+7YPjq_87=CD+p0Ej^FIV=&vpS(q%H@t8`v5>fv7#=VKrZ1~{{26c5@7`ys}skw4y7kPQ@DA1aNSyvpQ9C=5V>!>^nuipfS4GQAo1t=_r}Vi6+!&5%8qNGjfabqeOn2of_q(>rB7>WFPV+P66BEyphoAKF(IbNl6uMo<w9r#Nl+-B$0)y)?5z3-__1>u>$$iwE<anw8*MS0K{pW>$qF{huCxW!?joDI3u~}#2DnlGF`BxT#kOTskM(sU_LuL!vw}pD2ngugZ_HZuhXX*hE_u!oh?*JK"
    b"1yhoJF($|K&bcMWq%h9g;<&FaH(ChUi8Tl<#BpgD0;{|sH0fc=+W5iTPBS+I8ongtf-muFSEaN679tCsVxq`)*k`q1xTVL8Ux)16Pq1aQckB195O5$mS<PNv%-AGYDPtPG^mqO+b+Bn5f5T#twRS7hO$F=Sp3^d{o8aO`+B!e$jf&;Bf;hI*)C8ZzGrRvG^!yC9NAEGFkwT!=0-@a8=%v2&A(d=Wc`1%d6DN&%V^)X<(a@iSzz+NymAnPokW1|B|I8=TgL3~IF<MlEGFNzQl>FhBIeGF&tIxIyVA<vn)+Otyf)gOTrKVn@U8dP?A#DXhe)u+STtpRns&v;7Wdl3C6jBszUK!2D+rRs(AM{_P03PI!asHQAJ>=disqIxCc);~Qv=|D0s%@{V0jBUO0!+GzNcNp&l5sWh"
    b"=mCJ=F}}g4&>;zb+_DI&S?c!zj&S0mQn{@q=(-{{0`oL1i1!$;Bbby*0!#%1;qThzm~`AF&po&>C-S6EI_fgGU91SyS<!y26Kaj#ofiDn+)QaL{$B>?s8}cp`Ic=(J3Tqyv>U37ugvk60P31O>7MY@SRS6u=v2Wdu%n1B^m8}My8F2OCU3+nfjiZigXuiPYdu!cRSqjVA3a_%B6-3MMonKo^lK>!Y6g@qKE_*Rd_4pKCp)wq6OiQ~@t!Y=s6v(_5QSPtC`~?CNStyD3^kEox*~t5J3<AW8ZF|Yi+yyMU?+10&u*j#oEy2!Jb6rj*TxM(N89WFy&>k4r`(j88z8EZ1ZHcs?H^BujU}fPHu4x`ddCLDZYZ<y^~@jl-A9#Vi|XEIcOq@Z7(45d5xv>6c7X80@StHN3C$Yf"
    b"az^5Tl!>nR$svwJ7**nbj%<uBMJvbLz~a3C$}jwgvM4);S1pBB*MVxyLX)gQP!NVWs@oPye$l0N4_VMx(B-eC>12*|NF2%pybW<dszS#H)Di#y-f+rxf=mYn00FZVtY-iK?A9*5vBYQl0ssI200dcD"
)


# Asymmetric diameter ten, then height and diameter nine
def orient(P, Q, U, C, mode=(3, 1, 1), cut=None, V=None):
    """If V is supplied, use the whole domain. Otherwise return a sufficient slope."""
    a, d, z, w = C
    A, p = P
    B, q = Q
    ok = (A > B) & (B >= 0) & (A * 2 <= 3 * S) & (3 * a >= A) & (A * q > B * p) & ((B + 2) // 3 <= A // 3)
    A = np.where(ok, A, ROOT)
    B = np.where(ok, B, 0)
    p = np.where(ok, p, 0)
    q = np.where(ok, q, 0)
    ng, nl, nc = mode
    R = A - B
    diff = q - p
    scale = hi(1, (np.abs(diff) + R - 1) // R)

    def pair(u, v, k=S, r=S, end=False, checklow=False, gain_only=False):
        if not end:
            t = (u + v) * 0.5
            x, y = U.pair(t, u, v, S, S)
            if cut is not None:
                b, m, g = cut
                l0 = m + up(g * (b + u))
                l1 = m + up(g * (b + v))
                best = l0 + l1 < x + y
                x, y = np.where(best, l0, x), np.where(best, l1, y)
            v0, v1 = A + u, A + v
            dx, dy = p + (diff * v0) // R - x, p + (diff * v1) // R - y
            if checklow:
                return (dx > 0) & (dy > 0)
            l, h = choose(dx // scale, dy // scale)
            if V is not None and not gain_only:
                ex, ey = V.pair(t, u, v, S, S)
                v0 = (hi(0, p - (-diff * v0) // R + ex) + scale - 1) // scale
                v1 = (hi(0, p - (-diff * v1) // R + ey) + scale - 1) // scale
            return l, h, v0, v1
        u0 = a * S + d * (k - S)
        v0 = a * S + d * (r - S)
        u = u0 >> K
        v = v0 >> K
        U1 = up(u0)
        V1 = up(v0)
        t = (u + v) * S / (k + r)
        x, y = U.pair(t, u, v, k, r)
        if cut is not None:
            b, m, g = cut
            l0 = up(k * m) + up(g * np.where(g >= 0, up(k * b) + U1, (k * b >> K) + u))
            l1 = up(r * m) + up(g * np.where(g >= 0, up(r * b) + V1, (r * b >> K) + v))
            best = l0 + l1 < x + y
            x = np.where(best, l0, x)
            y = np.where(best, l1, y)
        v0 = (k * A >> K) + u
        v1 = (r * A >> K) + v
        x0 = up(k * A) + U1
        x1 = up(r * A) + V1
        h0 = diff * np.where(diff >= 0, v0, x0)
        h1 = diff * np.where(diff >= 0, v1, x1)
        dx = (k * p >> K) + h0 // R - x
        dy = (r * p >> K) + h1 // R - y
        if checklow:
            return (dx > 0) & (dy > 0)
        l, h = choose(dx // scale, dy // scale)
        if V is not None:
            ex, ey = V.pair(t, u, v, k, r)
            x0 = hi(0, up(k * p) - -diff * np.where(diff >= 0, x0, v0) // R + ex)
            x1 = hi(0, up(r * p) - -diff * np.where(diff >= 0, x1, v1) // R + ey)
            x0 = (x0 + scale - 1) // scale
            x1 = (x1 + scale - 1) // scale
        return (l, h, x0, x1)

    s = A // 3
    ok &= pair(s, d, checklow=True)
    n = 0
    for l, h in grid((B + 2) // 3, s, ng):
        x, y, _, _ = pair(l, h, gain_only=True)
        n = n + gain(l, h, x, y)
    den = 0
    best = 64 * D
    worst = penalty = 0

    def diffs(x, y, X, Y):
        nonlocal ok
        ok &= (X <= 4 * S) & (Y <= 4 * S)
        X = lo(X, 4 * S)
        Y = lo(Y, 4 * S)
        return tuple((hi(0, part(p, q, True) - part(u, v)) for u, v, p, q in ((x, x, X, X), (x, y, X, Y), (y, y, Y, Y))))

    for l, h in grid(s, a, nl):
        x, y, X, Y = pair(l, h)
        if V is None:
            for r, t in zip(coeff(l, h, x, y), coeff(l, h, X, Y, True)):
                best = lo(best, ratio(n + r, den + t))
            n = n + r
            den = den + t
        else:
            penalty = penalty + loss(l, h, *diffs(x, y, X, Y))
    for k, r in grid(S, z, nc):
        x, y, X, Y = pair(None, None, k, r, end=True)
        if V is None:
            for p0, p1, q0, q1 in ((x, x, X, X), (x, y, X, Y), (y, y, Y, Y)):
                best = lo(best, ratio(n + w * part(p0, p1), den + w * part(q0, q1, True)))
        else:
            a0, a1, a2 = diffs(x, y, X, Y)
            penalty = penalty + w * hi(a0, hi(a1, a2)) if nc == 1 else penalty
            if nc != 1:
                extra = hi(a0, hi(a1, a2))
                worst = hi(worst, extra)
    if V is not None:
        if nc != 1:
            penalty += w * worst
        return ok & (n > penalty)
    g = -(-diff * S // R) - scale * root(best << DROP) + 1
    g = hi(g, -12 * S)
    return np.where(ok & (g * R <= diff * S) & (g <= 12 * S), g, INF)


def endpoints(i, n, l, r, h, L):
    b = n - i
    tmax = (PI * i + i) // (i + 1)

    def outside(t, q):
        s = up(norm_power(i, t, 0, True) * norm_power(b, np.abs(q - t), 0, True))
        return s < norm_power(n, q, h, False)

    a = np.zeros_like(l)
    c = l * i // n
    p = lo(tmax, (r * i + n - 1) // n)
    q = np.full_like(l, tmax)
    for it in range(13):
        t = (a + c) // 2
        u = (p + q) // 2
        y = outside(t, l)
        z = outside(u, r)
        a, c = (np.where(y, t, a), np.where(y, c, t))
        p, q = (np.where(z, p, u), np.where(z, u, q))
    s = q
    t = np.zeros_like(l)
    for it in range(13):
        u = (t + s) // 2
        z = cosine(u) + 2
        y = up(z * np.where(z >= 0, norm_power(i, u, 0, True), norm_power(i, u, 0, False))) < L
        s, t = (np.where(y, u, s), np.where(y, t, u))
    return (a, s)


def hull(i, l, r, g, h, n, L, mesh=20, detail=False):
    if i == 2 and n >= 4:
        L = -(S >> 3)
    l0, r0 = endpoints(i, n, l, r, h, L)
    mask = l0 <= r0
    r0 = hi(l0, r0)
    a = l0 + (r0 - l0) * np.arange(mesh + 1)[:, None] // mesh
    e = up(((r0 - l0 + mesh - 1) // mesh) ** 2, K + 2)
    u = norm_power(i, a, 0, True)
    v = norm_power(i, a, 0, False)
    co = cosine(a)
    si = sine(a)
    x = up((co + 2) * np.where(co >= -2, u, v)) + e
    z = ((co - 2) * np.where(co >= 2, v, u) >> K) - e
    Y = up(u * (si + 2)) + e
    m = u + e
    c = cosine((l + r) // 2)
    s = sine((l + r) // 2)
    b = n - i
    d = norm_power(n, r, h, False)
    q = b * d - (b - 1) * m - up(up(r - l, 1) * m) - 4
    num = q * S - c * np.where(c >= 0, x, z) - 2 * hi(np.abs(x), np.abs(z))
    y = num // hi(S // 128, s + np.where(num >= 0, 2, -2))
    y = np.where(s >= S // 32, y, -2 * S)
    y = lo(4 * S, y)
    if detail:
        return (np.broadcast_to(mask, y.shape), z, x, y, Y, m)
    return (mask, hi(L, z.min(axis=0)), x.max(axis=0), hi(-Y.max(axis=0), y.min(axis=0)), Y.max(axis=0), m.max(axis=0))


def pred(x, y, o):
    d = hi((S + 2) // 3, o)
    d2 = d * d
    A = up(d2, 1 + K) + up(up(d2) * d) // 3 + 2 - (S // 18 + S // 81)
    B = ((d2 >> K) * d >> K) // 3 + ((d2 >> K) ** 2 >> K + 2) - ((S + 80) // 81 + (S + 323) // 324)
    h, k = np.split(x, 2)
    j = JJ[:, None] * (S // J0)
    T = hi(0, lo(3 * S, -(-S * (2 * x + y - S) // np.tile(j, (2, 1)))))
    a, b = np.split(T, 2)
    v = b.min(axis=0)
    w = a.min(axis=0)
    for it in range(3):
        C = hi(2 * d, hi(h + k, hi(h - S + up(w * j), k - S + up(v * j))))
        ratio = hi(0, -(-81 * (up(C * A) - 2 * B) * S // (8 * j))).min(axis=0)
        limit = up(ratio * lo(3 * S, 3 * d))
        v, w = (lo(v, limit), lo(w, limit))
    return (v, w)


def upper(P, Q):
    A, p = P
    B, q = Q
    return np.where(A > B, (q - p) * S // hi(1, A - B), -INF)


def extras(U, V, C, M, mode, shortcut=False):
    R, P, Q = M[:3]
    A, p = P
    B, q = Q
    g = orient(P, Q, U, C, mode)
    use = (g < INF) & (g * (ROOT - A) <= p * S)
    cut = (A, p, lo(g, 12 * S))
    ok = use & orient(R, P, U, C, mode, cut, V)
    if not shortcut:
        ok |= orient(R, P, U, C, mode, None, V)
        ok |= orient(R, Q, U, C, mode, None, V)
    neg = lambda p: (p[0], -p[1])
    other = orient(neg(P), R, V, C, mode)
    end = upper(neg(P), R)
    ok |= (g + other < 0) & (-upper(P, Q) <= end)
    if len(M) > 3:
        T = M[3]
        L, t = T
        u = orient(Q, T, U, C, mode)
        k = orient(P, Q, U, C, mode, (B, q, lo(u, 12 * S)))
        ok |= (u < INF) & (u * (A - B) <= (q - p) * S) & (k + other < 0) & (k <= upper(P, T)) & (-lo(upper(P, Q), upper(P, T)) <= end)
        if not shortcut:
            ok |= (u < INF) & (u * (ROOT - B) <= q * S) & orient(R, Q, U, C, mode, (B, q, lo(u, 12 * S)), V)
    return ok


def minus(P):
    return (P[0], -P[1])


def both_sides(P, U, V, C, mode, arms, down):
    Z = minus(P)

    def shapes(p, F, first, remain):
        nonlocal ok
        h = []
        for i, q in enumerate(first):
            if q is None:
                continue
            u = upper(p, q)
            t = orient(p, q, F, C, mode)
            h.append((t, u))
            if remain is None:
                continue
            for r in remain[i]:
                z = orient(q, r, F, C, mode)
                use = (z < INF) & (z * (p[0] - q[0]) <= (q[1] - p[1]) * S)
                cut = (q[0], q[1], lo(z, 12 * S))
                limit = lo(u, upper(p, r))
                t = orient(p, q, F, C, mode, cut)
                h.append((np.where(use & (t <= limit), t, INF), limit))
                if F is V:
                    ok |= use & orient(p, q, V, C, mode, cut, U)
        return h

    ok = np.zeros_like(P[0], bool)
    upper_tests = shapes(P, U, arms[0], arms[1])
    lower_tests = shapes(Z, V, down[0], down[1])
    for g, q in upper_tests:
        for t, r in lower_tests:
            y = (g + t < 0) & (-r <= q)
            ok = ok | y
    return ok


def slope_both(M, wm, d, e, mode=(7, 3, 3)):
    R = M[0]
    A = hi(ROOT, hi.reduce([P[0] for P in M[1:]]))
    C = cap(d[0], d[0], hi(e[0], (A + 2) // 3))
    ok = 2 * d[0] + e[0] < A
    u, v = np.split(d[1:], 2)
    U = Envelope(u)
    V = Envelope(v)
    L, P, T = (M[1], M[-2], M[-1])
    ok |= both_sides(L, U, V, C, mode, ([P, T], [[T], []]), ([R, wm], [[wm], []]))
    if ok.all():
        return ok
    h = orient(R, wm, V, C, mode)
    for Q, X in [(L, P), (P, T)]:
        a, b = Q
        t = orient(Q, X, U, C, mode)
        k = orient(R, Q, U, C, mode, (a, b, lo(t, 12 * S)))
        ok |= (t < INF) & (t * (ROOT - a) <= b * S) & (k <= upper(R, X)) & (k + h < 0)
        k = orient(R, Q, U, C, mode)
        ok |= k + h < 0
    ok |= orient(R, T, U, C, mode) + h < 0
    if ok.all():
        return ok
    ok |= both_sides(P, U, V, C, mode, ([T], [[]]), ([R, wm, minus(L)], [[wm], [], [R]]))
    return ok


MOV = [
    [210, 158, 246, 116, 270, 180, 69, 224, 133, 195, 257, 93, 0, 234, 143, 167, 202, 280, 151, 121, 217, 187, 172],
    [140, 100, 170, 65, 191, 40, 120, 155, 0, 81, 105, 182, 52, 130, 148],
    [56, -12, 28, 84, -30, 65, 0, -51, 38, 73, 49, -6, 90],
]


def data(h, n):
    if h == 8:
        return (h, n, -13, 50, 1) if n == 3 else (h, n, 50, 101, 1)
    return (h, n, -13, 40, 1) if n == 3 else (h, n, 40, 70, 1) if n == 4 else (h, n, 70, 101, 1)


class Check:
    def __init__(self, h, n):
        self.h, self.n, L, self.target, _ = data(h, n)
        self.L = L * S // 100
        self.split_weight = (100, 59)

    def initial(self):
        return (np.zeros((2, 1), dtype=np.int64), np.array([PI, 13 * S // 10 + 1])[:, None])

    def split(self, l, r):
        ix = np.argmax((r - l) * np.asarray(self.split_weight)[:, None], axis=0)
        p, q = (l.copy(), r.copy())
        at = (ix, np.arange(len(ix)))
        p[at] = q[at] = (l[at] + r[at]) // 2
        l, r = (np.hstack([l, p]), np.hstack([q, r]))
        z = norm_power(self.n, l[0], l[1], True)
        v = norm_power(self.n, r[0], r[1], False)
        x = cosine(r[0]) - 2
        ok = 100 * x * np.where(x > 0, v, z) < self.target * S * S
        a = up(z * reach(self.h - self.n, -x, S))
        ok &= 3 * a >= S
        return (l[:, ok], r[:, ok])

    def init(self, l, r):
        self.l = l
        self.feasible = np.ones(len(l[0]), bool)
        self.c = (cosine(l[0]), cosine(r[0]))
        self.y = (sine(l[0]), sine(r[0]))
        self.rad = [norm_power(self.n, a, l[1], True) for a in (l[0], r[0])]
        self.err = up((r[0] - l[0]) ** 2, K + 2)
        rlo = norm_power(self.n, r[0], r[1], False)
        rhi = self.rad[0]
        c0, c1 = self.c
        xhi = up((c0 + 2) * np.where(c0 >= -2, rhi, rlo))
        xlo = (c1 - 2) * np.where(c1 >= 2, rlo, rhi) >> K
        z = rlo * hi(0, lo(*self.y) - 2) >> K
        p = np.clip(xhi, 0, S)
        q = np.clip(z * (S - p) // hi(1, S - xlo), 0, S)
        p = np.where(xhi > S, 0, p)
        self.landmarks = [(p, q)]
        self.arc = []
        for i in range(self.n - 1, 0, -1):
            u = 0 if i == 1 else self.L if i == self.n - 1 else -S // 8 if i == 2 else 4 * S // 10
            a, x, X, y, Y, m = hull(i, l[0], r[0], l[1], r[1], self.n, u, detail=True)
            self.feasible &= a[0]
            self.arc.append((a, x, X, y, Y, m))

            def minimum(v):
                return np.where(a, v, 12 * S).min(axis=0)

            s = np.clip(minimum(y * S // hi(1, S - x)), 0, 10 * S)
            selected = np.zeros_like(p, bool)
            for L, H in [(p, q), (p * 0, q * 0)]:
                delta = y - H
                span = np.where(delta >= 0, X, x) - L
                k = np.clip(minimum(np.where(span > 0, delta * S // hi(1, span), 12 * S)), -10 * S, 10 * S)
                valid = minimum(y - up(s * (S - x))) >= 0
                valid &= minimum(y - H - up(k * (np.where(k >= 0, X, x) - L))) >= 0
                v = np.clip(((s - H) * S + k * L) // hi(1, s + k), 0, S)
                w = lo(s * (S - v) >> K, H + (k * (v - L) >> K))
                valid &= (s + k > S // 1000) & (v > p + S // 2000) & (v < S - S // 2000) & (w > 0) & (w <= S)
                valid &= w * (S - p) > q * (S - v)
                valid &= ~selected
                selected |= valid
                p, q = (np.where(valid, v, p), np.where(valid, w, q))
            self.landmarks.append((p, q))
        self.V = self.previous()

    def fields(self, j):
        L = posroot(S * S + j * j)
        v = [up(-S * c + y * j + 2 * (S + np.abs(j))) for c, y in zip(self.c, self.y)]
        err = up(L * self.err)
        u = self.base(j)

        def bound(k):
            a = hi(*[up(rad * reach(k, x, L)) for x, rad in zip(v, self.rad)]) + err
            return hi(u, lo(a, reach(k + self.n, -S, L)))

        return (bound(self.h - self.n), bound(self.h - self.n - 1))

    def low(self, m0):
        m = m0 * S // 256
        j = np.r_[0, JJ, -JJ][:, None] * (S // J0) - m
        d, e = self.fields(j)
        a, b = self.V
        prior = up(j * np.where(j > 0, a, -np.asarray(b))) - S
        M = self.markset(m)
        cut = 144 * (S // 256)
        f = lo(prior, up(self.vmax * hi(0, up(-j * cut) - S)))
        f = np.where(j > 0, prior, f)
        return self.cut(hi(d, f), hi(e, f), M, 0) | ~self.feasible

    def previous(self):
        j = np.r_[0, JJ, -JJ][:, None] * (S // J0)
        d, e = self.fields(j)
        self.vmax = lo(3 * S, hi(S, 2 * d[0] + e[0]))
        self.forward = (2 * d + e)[1 : 1 + len(JJ)]
        return pred(d[1:], e[1:], d[0])

    def base(self, j):
        L = posroot(S * S + j * j)
        u = reach(10 - self.h, -S, L) + 0 * self.l[0]
        for i, (mask, x, X, y, Y, m) in enumerate(self.arc):
            a = up(m * L[:, None]) + up(Y * np.abs(j)[:, None]) - x
            b = up(m * L[:, None]) + up(j[:, None] * y) - x
            f = hi(a[:, 1:], a[:, :-1])
            g = hi(b[:, 1:], b[:, :-1])
            w = np.where(j >= 0, a.max(axis=1), lo(f, g).max(axis=1))
            u = hi(u, lo(up(w, 1), reach(self.n - i, -S, L)))
        return u

    def markset(self, m):
        M = [(ROOT, 0)]
        for p, q in reversed(self.landmarks):
            z = q >> 8 << 8
            M.append((p + (m * z >> K), z))
        return M

    def cut(self, d, e, M, k, mode=(7, 3, 3)):
        D, E = (d[0], e[0])
        u, v = np.split(d[1:], 2)
        U = Envelope(u)
        V = Envelope(v)
        A = hi(ROOT, hi.reduce([P[0] for P in M[1:]]))
        C = cap(D, D, hi(E, (A + 2) // 3))
        ok = 2 * D + E < A
        ok |= extras(U, V, C, M, mode, True)
        for B, q in M[1:]:
            ok |= orient((ROOT, 0), (B, q), U, C, mode, None, V)
        for i, P in enumerate(M[1:-1], 1):
            B, p = P
            for Q in M[i + 1 :]:
                if i == 1 and Q is M[2]:
                    continue
                g = orient(P, Q, U, C, mode)
                use = (g < INF) & (g * (ROOT - B) <= p * S)
                ok |= use & orient((ROOT, 0), P, U, C, mode, (B, p, lo(g, 12 * S)), V)
        return ok

    def at(self, m0, l, h):
        m = m0 * S // 256
        j = np.r_[0, JJ, -JJ][:, None] * (S // J0) - m
        d, e = self.fields(j)
        a, b = self.V
        prior = up(hi(0, -j) * b) - S
        M = self.markset(m)
        cut = l * (S // 256)
        end = h * (S // 256)
        den = S + (JJ[:, None] * cut >> 6)
        bound = lo(self.vmax, -(-S * self.forward // den).max(axis=0))
        v = lo(prior, up(hi(S, bound) * hi(0, up(-j * end) - S)))
        high = hi(d, v)
        mid = hi(e, v)
        w = (S - (m * cut >> K), cut)
        ok = ~self.feasible | (b < cut) | (bound < S)
        if ok.all():
            return ok
        if m >= 0:
            return slope_both(M, w, high, mid) | ok
        A, p = minus(w)
        R = M[0]
        u, v = np.split(high[1:], 2)
        U = Envelope(u)
        V = Envelope(v)
        C = cap(high[0], high[0], hi(mid[0], (A + 2) // 3))
        ok |= A > 2 * high[0] + mid[0]
        ok |= orient((A, p), R, U, C, (7, 3, 3), None, V)
        for Q in M[1:]:
            g = orient(R, Q, U, C, (7, 3, 3))
            use = (g < INF) & (g * (A - ROOT) <= -p * S)
            ok |= use & orient((A, p), R, U, C, (7, 3, 3), (ROOT, 0, lo(g, 12 * S)), V)
        return ok

    def verify(self, buf):
        tags = np.frombuffer(lzma.decompress(base64.b85decode(buf)), np.uint8)
        l, r = self.initial()
        out = []
        start = 0
        for depth in range(32):
            if depth < 6:
                l, r = self.split(l, r)
                continue
            n = len(l[0])
            z = tags[start : start + 3 * n].reshape((3, n))
            start += 3 * n
            good = (z != 0).all(axis=0)
            out.append((l[:, good], r[:, good], z[:, good]))
            if good.all():
                check(start == len(tags))
                break
            l, r = self.split(l[:, ~good], r[:, ~good])
        else:
            raise ArithmeticError("cover incomplete")
        l, r, z = [np.hstack(t) for t in zip(*out)]
        for i in range(3):
            for m in np.unique(z[i]):
                check(0 < m <= len(MOV[i]))
                j = np.flatnonzero(z[i] == m)
                t = MOV[i][int(m) - 1]
                for k in range(0, len(j), 1600):
                    a = j[k : k + 1600]
                    self.init(l[:, a], r[:, a])
                    if i == 0:
                        ok = self.low(t)
                    elif i == 1:
                        ok = self.at(t, 144, 256)
                    else:
                        ok = self.at(t, 256, 768)
                    if not ok.all():
                        x = a[np.flatnonzero(~ok)[0]]
                        raise ArithmeticError((self.h, self.n, i, t, l[:, x], r[:, x]))
        print("Length", self.h, "position", self.n, "lower", self.target, "angular leaves", l.shape[1], "depth", depth, flush=True)
        return l.shape[1]


LATE = {
    (8, 3): (
        b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;2=T+i(LQ!U<iPc-AU7=TDqmF1aeG0)IIPe=H&zu9*D#AllXQfcYh|(ss2tv&CHD*iH-*2FRXB>9o*)RiaYny(vl|Pu7)H2_9MiObvpSP8)9<`C_NDZYLQDu`|HXuJfm!kdjEH8=D%!y{*M;smIPO;7%kJn$0xpC_5Yd*+uMb^RJN}w20_x=-J%oZ*?~CI0Xen)DT0B9<y^CShL{Fh!zE+Zgc4&`0r9v03LwIJUY7zmgaV0SlIE2V<8}%X-WM64GkZQ>q<1DJ9K^riBLVpUq{}j26iC$|(ALvWY1i}!w+p-e?=rE))(cmrc&&PDLP{d?49?1ykCAguwa#88*$<o|uRbni0<MUxFZEk)ry|U5Y=LFU4zV57kQ(4h#QoNhU=5*w"
        b"&)b*)Sy_;2d2g%W;#wEeO3{HTwLR+_kI*Jbl$U4-)qYS_W%&swiOf=a&u3LEL3uO3q>RF9AOr^}L0pUiC*}u2okdP_!lP>_<AUZp#jfvL^{zVL9y6o5QQROqDbKN9v-&S@HW7*Ys!aME_Dn#&bV9>J1uw`BRPT}C0aO`kJ_1y$>adRFSx?Rq|FtSQ>&aG6dfZYrU9`W!Ij~19;pIN1ze$%Jz4nKEOLoT~UAmNT0-334R&w4G6C?T?EYtZP19#ht^syG53zy9CaZyXd0#vZ*hJg|ZSbaw@arO__eCeEa#Y)+JjHa5zfCDqjDg<W?QD~=L_Sdck(;lXHno@mmB&^r~<#T4&KMPU{_4s7a=eiA<R`9JjFC~3hb4ZBXjI>>}A{dg;9jvh5v9yw@BgUk3T81Eu1grfemgcCu"
        b"{fStQioGEp!(J7a;8{)KFfzvd!1M-@*L4qkwrb^A5vT3X5`L04e!q{qo+Pu!)3P-isu*p;fF5rl%U4?)N1KAPe!;IO>|vw0j0voZ!BHjc_O|%OfC+0-*d1d|_eVT;%?%>3mb$EtNrMLckAh`&#eUbMU)@d?(_M0%&@8kbZ)N5S!|w6`C7<H_Wgzy(=V$0LmqPlb=kuieK4l_hZ!J`|sc9ByJb5RCyU<Qq2TBg;zTxljj(|0(*^E~<Hj^&!^9}(IW~$*JHC0jgmr2)vgK<3d{$Abxti9&<&3ibl;B9R7g5dEb-p_dK?PwsMzh!82y#6LMcmL(W#NzgDS4#<9c_B4I`~Uy|j9pMQFne#100E~5!$1H4v*iw9vBYQl0ssI200dcD"
    ),
    (8, 4): (
        b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;68N&C|v*mXa2(k$E7-;N}#oiS&we$@3<4xF|uqH)EA#ra1!f^r_Dkt8W4M?70jo|KS0#b&xTMiO9>WCp0tZ_H&dBwOzn}7orz}c^!e6|RCXW{(5Ecz!p&=vlF2|Q?xKAN$%Y0$*9xjQwtwP4-nCLlR+=L;fskk=ufU0b1C9YTD_x*#5yTO86$b`qxkC%d7_$L_LxqYp5R09I@+aB5)FO1a&PJOj?6?0xTfFvXRJFgo0GmqK+S)=(0>E>!b_|$uZKB^4!Uo*Ep#-}{8adwKBJUThq!^*s$Wj%vymMEF)|O^QZy-~Du#$|ZAmn&?;B&mndH~-l*%{EmDx_QzTSW5{2(c6%9~;+9+HcxQa5VSy*F=xc(pef8fr2w2ruWZ*<$GSr"
        b"sdX_gk{J{hjLVL)?M=Y1bl25#IFRfHG`}N&O^L4xmy#a{_);VRiHlB=!0y{4Y+qQ{8i)P@oh0W#$#dpA!tm_osq;@S<LE`)-+<>EF_dYCEes?>h(Tbw3DSnYo;>;I@T9MK?~9K%?D_ENgqW07;9U+usFPh!wZ5(cbO;hVe+V#R(@wmiLTYoiInmtZdkHREHG``CO_jFKvZV`xdn<&cK>+gz7m4yLeGQ?u+FmksL<cV1`mgGpt@Ib8`azrP;%&P%3zJFq;E#-5H<yWo>lGLdM`$1bLD;;pSdxV7W?x5o*P}h`{cp9gWiZpWLzE3dQ(%*<!A($9V_uClr!10JYa`jF_#Xe~jEUhxJA!c74~iChlu?Z|^~67DV_Jsyf4d+d%UFjg3MWWdQ_fgZYd7Nhq04;^<}V&7XbC6*"
        b"4l{zq-XVFdGs0D0n@nF710+aAMtNxpMaj6W75$iP&>^DGm<=~v7gbg;n>GQ3T-A-qH#wxhNaL|Au#AeTeqy_D2!yDnM;rfa#Gu*Gc#cl$i;Qyx#>XTsMn8UsQ5_2zxT)2)XRTDnB05}v*OPEipdn!DmYPqZ{8>!JqpSfR-BP`?Y=mp0k(MUZbO|i3fUjU|tmQCXcd>}dC7cCqH%y~IU2*K}0e|)Y4d-0|D8{8=00G1X_Iv;Ukfn+^vBYQl0ssI200dcD"
    ),
    (9, 3): (
        b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;2h-x>RkW;08$LW)%KAZ#B~F`V;s5~qYToF!U=;+1zfWN>V8by5Y#*W?P}6Al$yY81%kR(d^_295QA;;gHMZjFmZHv1al!V6x|2(WaTo>*xPq*`($isIaR(?W9_2`wLS3Sf4`&W4?jF<Mdb_|D~~HM^s!-$c=EpYrarb)CdL!>3YscgNu?I=8&rKC(tX8xmrF>`0)HLVjt@;VWbtq)25^YVhTVMxK4k86PAEYUsZ`D8>y0Y5kxLyAatA>OZij$O-$=3W<98|TgEjPg`-T7R??}+2-ln$JY{GI)BMD*W91(fZ1`UlP{Inm&ETx2Wphj62K$|WE<}|~@@|img8yaaH|D`K?WCn5-eMxa?1)!(KlD*RPKSdHBNs%h9g4u9HyF$pt"
        b"=$_aOpaC>JB#DC^FZ{IJPi!RBkS7#$(N4L7{)AKFa9MxTKT3T}OeeIX>-+zA>5f?$KN3fnH#9ACvUlb)g-@xKvvx%9%`R&swwez-iqWRM2P0D%$Ki8rL{(8g1bq_V>}rx)Aq-lfGN*f8BdU%OK_uCBi7{f`w=<)EG`3cEr?L-dU8NiYN<2Jm1dhoCB7UdS*5|IyVBHt?`{#K|gP<YG7A)}VkL8?|2{bp6iBImYWG*!<(-(2*$R=R`ajD^#S2AEjpHHd{LSz0V>Z}h&&?a*rLwYhvr2Cu6dY`}-Ay~%lgEm9EP6jE@G;gk-xXjEDB--9cu9_|WGC9~_b*<u11h<WM?Y)Koy@G?S<7Y7+m_q;vfVbU@m7klF*i1B3=u_l)O20(MHl{bQt6t&HCe+&*&w;*QS-IoF&B5G<"
        b"2nL4jYmD8!Ya&hV6r)d<m;Jkn&fzvbeuZ0*qj(cziwiGlNB)n^DUjgcm;m-_7t=lODe!CzrF^|^r>#u@i+o(3p&gdJ-dO6=%{2{I&qP68mI|2cYa+*L@r)3-f3bi3KWzwzk|8GiW_<5Xw)bE{jc)+(N?uyR=$JPWI3a9lAFz2rK{nWL)2yDknkJ>^Gs3~5T_@tJ*+u!b)tS<~<~?nM-Yv~}f!lXpC_rfQaeioe30Sp`^Q`LRZj_Gs7y|3g^c7eE&i^E$_!fi)!99cOkslpOu61<8Q%?2cUS0O~s`48b7i6I#^|rB5*?yk#7OLXPy!8f99F+J7CVQN!uwf~M=sX+tSxI-%)kQxUGZ;GVZNpS%_RV@MI(V#dh7$xcc7&}#yS~;X0Izl9XzASp;B@kYxN#9d9p@j`CjSZE"
        b"5>@c<v;>#aBwCVofk3mX7qN|`mtEl~ma!V$g2t;ut^c@G_5c6?Gd`^L^f*7#00D*w<~aZWBB)~HvBYQl0ssI200dcD"
    ),
    (9, 4): (
        b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;0hlBr(FO5U<IG+fzUXcVrM=^0a^eS3e;~JRszu~7UF<g#J^@~@85RaOtxk@6BRz;?}d@j*CmpHUn)cL)%UY=y5y4Lz`2hHbQ@sPZ|z*A2soK;%x$Ipn3%RRymoB<tXw9uadU4;<(PPsgPt>u>igsFtQLQ8;;L-hNZTIU*q1e$ZE4_qe_v{+sqjGta%)*Y!K@R}CNgfJzqC=ty&rjWCMzWdy^ASoh|eBFeuD;jh~oJE2s5h#woOJVe13vFuNuP`U-EbO7sh(CfoZuoGHsV*oo*O374Bmke|gSmX_wl4*7||{{wkmtmw!<IqTQnglni60gclRt?uz6#BDEGl>s|c_(&ktH)JdyZr?T45nfDpj>zUqdzc%ZZEJ^*IfG0P5x({Sa"
        b"&4Weh-0ao3??cg>NQi|^D$H0Qr4i{$mneqhkA1xdT4x;9$rjC=SuV=>5n8B35G~?Y>4A#y&Pp4s>>QqCHBA%+Lx|;5DLsoxG$&FQBEz6~-e;oeq9n>1HJmwlxGKby!^?x>G(Kt13YjDa#JZ*&aiT!qEUN$j6!j?&G1sNL00F}TpcDWAzR=A@vBYQl0ssI200dcD"
    ),
    (9, 5): (
        b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;6Jtlk6i!&0De|P88hop56Re#C`Pp8Ma58TZn;xI)#Qm}h%gF=f8+P8@VUX<AV5*n`%y8VzW*UbB6zUIbvh1)a--`aVVeSAVBRD%%)0;<lNVO?UeG+$EgAH>60PVx;^5-X3W45?c1bfyE#4Sz^+U#xOjh?K6a>Z^6;>N~Dq@7Au7kh*<7@Q)uc7G-mz`eVgzCaokC{Ejn<Y2OSgY0$M!DsZ1lClnEvzgc`c&YrjOYNah2}Sdq*KRrC@NK@A9w$Py{Q+BrWma50QCE`^%8ElTP4HgrLFsg1roYyDb(Tr+q2e@4esl@nZX*O)t(!T4SRIjo{mBT$Eftd+K@%3ZCtX7n$mtdcA~aTEGb4a=%8_LaG~ywqBY*th|dyN&)OHdi8E}?"
        b"^(j2UN<1Ko>Den$%40_xdbM&q!kFMCm>pax%M?z-RfWeqDjG|T@H|%bx5;CmJTMVQ#pCk7#ILBgQkgC|SH~x<QX_r{jgbR+gLxv|^)6K@GbUmx7yXcEcBa67uLc~-7L{0b@HcfDoKE{r-2Pe9HyurU7@-G6PIv_m%+sR7DwgY{WLiPBo>JKDx7C+}=R!S7_xL@g*3Ymi)W_dU(hVjpd}TK#gWr)ZjDG*5Ns<SAKWTIsORE;a+1C%y!to|HdKWy}<N%_nju~)Uk}|^wsDM%NR_=oDzj|@-yme*=^3L!Y31<K0{EAvux@0>j(fIKEpKm)f7`bC3&~e2KdJ(wrFkur7w3d(I3H|7is$#)#_0fEwhA$$}!4cYVS9IzAnM2$9fDL-xM{Ywn+XkRHEGGd-l^rj$IfR`CWXRkP"
        b"Lp1v71PU}$0=`r!!ZfTK$rGJ?jSU&j3Gnczr`H`q7<=-X2{Y>ZT^i4=l#>(7_8OjRxsGqy$c}ylhLiFmvF0G1+44<yW7XJH(F7|2_wP+q%Gf30u`c&mSG7zr<9y=8oi;UA6+97_$SV+?Dx^JIngcLrROGPnGCTBy3MMm6|152g6-d0z`w{NqxT;!u;eexcmyYYDTOOAc&vh7)qt9^0ad`4GMR2-rkpg3r_2pWDKJ|&{Z(zU<%Xo`8l1|_u>}oU%3U=y<t&&6HP--nSKA<>h;Y%d6R_$YiSPxcnNdr5uDs;Y6pk?K3SDPPR%Ld10X1$#eZBVsolz1XpJ_84{r@jOfw=aj~b@~7Raw-_9RS&F100FB9w|@WtuCS)vvBYQl0ssI200dcD"
    ),
}


def verify_late_ten():
    start = perf_counter()
    total = 0
    for a in ((8, 3), (8, 4), (9, 3), (9, 4), (9, 5)):
        total += Check(*a).verify(LATE[a])
    print("All five stages passed", total, "leaves", round(perf_counter() - start, 3), "seconds")


class Reduced(Check):
    def __init__(self, n, mode, target, early):
        super().__init__(8, 3)
        self.n = n
        self.L = (-13 if n == 3 else early) * S // 100
        self.target = target
        self.spare = mode

    def fields(self, j):
        d, e = super().fields(j)
        if self.spare == 4:
            d = hi(d, self.secondary(j))
        return (d, d if self.spare == 1 else e)

    def base(self, j):
        if self.spare == 4:
            return super().base(j)
        return self.secondary(j)

    def split(self, l, r):
        ix = np.argmax((r - l) * np.asarray(self.split_weight)[:, None], axis=0)
        p, q = (l.copy(), r.copy())
        at = (ix, np.arange(len(ix)))
        p[at] = q[at] = (l[at] + r[at]) // 2
        l, r = (np.hstack([l, p]), np.hstack([q, r]))
        z = norm_power(self.n, l[0], l[1], True)
        v = norm_power(self.n, r[0], r[1], False)
        x = cosine(r[0]) - 2
        ok = 100 * x * np.where(x > 0, v, z) < self.target * S * S
        a = up(z * reach(self.h - self.n, -x, S))
        ok &= 10000 * a >= (3333 if self.spare == 1 else 3265 if self.n == 3 else 2800) * S
        return (l[:, ok], r[:, ok])

    def secondary(self, j):
        L = posroot(S * S + j * j)
        u = reach(1, -S, L) + 0 * self.l[0]
        for i, (mask, x, X, y, Y, m) in enumerate(self.arc):
            k = 0 if self.spare == 1 else 2
            c = up(Y * np.abs(j)[:, None]) - x
            d = up(j[:, None] * y) - x
            if k:
                e = up(m * L[:, None])
                a, b, c0 = law(k)

                def end(A):
                    ix = select(A[:, 1:] + A[:, :-1], e[:, 1:] + e[:, :-1], COUNT)

                    def f(p, q):
                        return up(a[ix] * q + np.where(p >= 0, b[ix], c0[ix]) * p)

                    return hi(f(A[:, 1:], e[:, 1:]), f(A[:, :-1], e[:, :-1]))

                f = end(c)
                g = end(d)
            else:
                f = hi(c[:, 1:], c[:, :-1])
                g = hi(d[:, 1:], d[:, :-1])
            w = np.where(j >= 0, f.max(axis=1), lo(f, g).max(axis=1))
            u = hi(u, lo(w, reach(self.n - 1 - i + k, -S, L)))
        return u


SUBDIVISIONS = {
    (
        3,
        1,
        50,
        0,
    ): b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~(0wd0hYiU;=^@V?A3V%daXQ%Zr$Yyp1;;`-M<5k>XPMI&DH5;zCy9zv@fvKEkyCr0VlFWgu;6RI5(aX0yo6yYkTsHIHArSiT0}A2&;w!)kBFGOfxy9d@LpG{ie)1%uSdRXYO?3NMxYL3YH7;NuRA^F$P0`Xh$>00000zsnl)K8|_%00ET&*9HIp4~LKpvBYQl0ssI200dcD",
    (
        4,
        1,
        60,
        50,
    ): b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~iMBD_sBpU<IJ<o$#JbV^Q<vHRU$o;FP+XV>r_qNlHF;7z|h&|Io6x1PRePoB#j-svcpmM8dZT00BqU0RR91MR}npvBYQl0ssI200dcD",
    (
        5,
        1,
        101,
        60,
    ): b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~g}yDqR2o=luZ-zYzV=Y6kN#TT`;~S8_1*eL_TINZ3QwVmAoE2g#Ca{)7f<00000qVB^%yV5Q200Bm^0RR91ZF^6TvBYQl0ssI200dcD",
    (3, 2, 50, 0): (
        b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;1xas$6WvbU;=^@VpUCd^md!WQYU)SAV9p6z@R%YWh?MRm?Qq#{f>=0wlpRWZ{dfFZgNSTVl-UcSFQJxgLt3N1m?eK>F!UtE_?mhQ)zbp<3X03L3M857Qt?3?-;2z=;)Mm)pM%p+UX3H=Lo{GSdnU^Hco}Eo8EwWGTsM`SFXB%Ay4$IT7Xg$Z~UO9wRH=4c*-OPQbzo*_kd$p+0FUwBI?6vDKRk-d-dV#Xvqyv9t%e|ko7hry32pF3{UvS*l#a{IEA?#cjXl8r_CiJ^-K><yfsSeqQc^-e*KTlEKrO{OOX&gDjUy9&yz)WREl_CiItJJ2ImW}j=oi}?kZp%;PbRG<vlL_brj92{o3mIFIsM-Ok<L|C&HR3S`ksYKR`#g6Er%&"
        b"rAN?qnMJA?Z}Pw={M)#IDMcelb(8ct-I6+S`tj$w-iJ`lEZQ|sDbR^+7)i*_tPMKo?Hj>^sIFq>+}e144fH>sPyc2Avs$|-av#WJ@oT1UB-L!2=S|ul3ApDNb#WFKpk@{l0&Y5U+X8uFwcm@ErF`J^&KD}g0=~qJy|nAl1MQG}=9*pn)xM^B#3yP2`|nO|PchezK{ghV?0*_pPFHgSsLvTpJq0i6_9jFtI4HYjO4)AsJSR8$-2kfX_{zPzSMuhc#c^r+>uu{^-)^J5Nft4tFmV=YgbGx&o!-YKo7ua3b^v_|lW**fOEE-HVT_bUo(T3-jWPX|_E2S~(d2aIhyo{~=|PomRcB06HPJ)NXw)?9EUm3U&yiLDn$?$Cag8<fA*3AY-CjS~CkJBGbbNvM1<4p^j|EQbc8({^"
        b"oaYUiE;#4<JT>_YCdj&_+@Lpi{t&3NY9aAYPK|Qqh=yn;Z1#6w>4ErQ1vAL`WW^Ie36(O3Db=#O$-ygE2CpSew-_5tGjtopHUIzsaV>nSVKcfZ00H9#zbXI#d#|qRvBYQl0ssI200dcD"
    ),
    (4, 4, 101, 50): (
        b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;B6%aXk7pRXa2(l_Hgu9L0j4dJoA`sz%aE26Mx%IlIph|L#(3i#G~6NBG`ylDjW1FT!4(cPdJXRj4zq}dH(!Jw%gwN8&h_h{0<TF<{%pati%Z_gJ_5s!QM&d%7OxBzyf4ah6pgcGT=~rDK5(SFtsv~s%ArsPgZ(?lE}1CnkDW+_p?O+K$xY-olIQ#lYM02MAGjOmhObfLjcx`a7a(U7+NXplAA*j4N)-Z)v=$ZG}<_+6x1lp_5f(?EWC%O?cg@Gt#WAJ;Tf&2o2g82PfIm8`4V+%31b`oiBfbU>z-zl%SdD8QTB0)q}f{}$fJkTv!P#W?+WAc{|4i?&V+zZg#qhI((|s7KN$XP0sNJ=Wql#<nu$_I-FB63EPKD@JXPv}iTnN@"
        b"W-TS0D^xyeqU%hstl6-L_{;Dt0CCdH>(r@mlg5g^-4gw;hWUp4(}Kjuq0Dk%Zm#1+dvqe=9O)aS#fKYUrn7z|;zy_W8LYX|9|H3WoEB@-VvmlE$q#-KZ7M*RoYrVcwy13f*T=KQO-_H(lR_oNBsWJY(4%oUH{vVL7fgtTL>VEx1|d^Hyg>#f^$VuQ1RBCK5_olpqm1ItSSVmg3HXj&p}+x{;NUs~D=;#?Uousx7)hMblCt4G`S&0A`%xb80qLP&?Cnwa@1C;b_Z&dR<W*Dvd%#3LpEFQ!AadagBoG1n+-}|9eEr8}y9f=ZibQ23K*^@%t+^@2YLXO}U)eCKb6hfbf+QBDVUlK{0FO7~sRg#Ly96gc7U$^cW{b~td(_c6L(n<Rgq>xfR~F{-0)Yzl0HN(!#v>SCHoGqC"
        b"*@}hjE^KFE4_R9}x-0!tSl<8{|2AMubuIw!AX#6JR>X<ORQfeycDS<tF4;MMbA{-&rQ^?odn#yU&@dwg*)!<^C5dl2|4p*Gcdqf`Mqfcrq5=3eicrWCcOJM@3tR6dqzA%&&!%i<GbtB%bI6AetL7vxW#{xwI|#JKVZ>d92dPZTk|knKk=n#`?{1CrWBc|nMc2(&l)L2KGr4wShgml{h2hZsP+hp)jCdyT&kCqxvZO+!iy2r?UdeyluG?&wBs)T!|Lg(O34Nst+z>*|7{r!<qg}8%Crf6s&5eE>q0K)<c-|YZz(<{)t#jrNvUZYxatHdW4R1A(y?j&ES7fNjlSYQmz0bV<&jG!MGWpJ3$yqPWSUWq>VAhe$L$rA|KWbE15v!*xy<h7^U%l-v4lM(3PCgd8o1!F-lnu5U"
        b"GN~|gyh6)4=_ZVwh9d1N<ax_<9dpF`04wdDKY<xnWAR6E0P&%EbikN`?zooLPTJPRL&EyjH_gtokX>Vtz<v6zhco!(TEXdf?v5M0*~*Gw&d<rY3tl7zLj33$*o7H+EtLvL65IV8q>3B|XCmi21!PN@u2_(b>Rt%Iqi-n4X*c@ASky7@M#l7d)DH%@IwUq+Ev5rVn#!5TrVc;?*{21!$>+>e;1<Z%W)@Mmlp4K#P<W7}+D4Rlez~bUaI<d%>e?fpWn1D2bfhzN4;tG?_>9Jc@6a;muw^D1L66Qd$b3`&wKNutJ3^A-qdMJGewEd?(E^wyiBzw~F8tPOh8ow1f-<k#AkV2dZE8p9D4ym5@i+fohA7>lBEzTGXmv0^vQRs8Z)uqCssu9WW!9FYr2H6B6wg_JY@-MQq43e;"
        b"Ln`|a(xc9*G~GIOVNNC&hT3T6MW*RyPa+haaKWj5sz{e^FgAjgLq|G=oIg_Ey>AyEarrQr(EMPZZ$%MoF0v&;tUW547lLO!;d!4aR|af#Fv2IL8Jju$X1_(_N?|`&ZxD$RB}>VvUO<k!bvxz$)+J?cV-IHkiSERxxC191=Q$B@yy;GV=J$`<VRk?C>2xr1^I|*9qpfkviowRtt^Bzb0P=HcHYp8P>*Bd8hr}z~U|L>rqkIjkuW{mMJ1SaG(er@ShoJa*^Vyq^Kt)uH%lrzW<b%G!$HDpdPEe{&JE!JxGHI)Y{|;TM{kVd3N2GGyzu-P4vo)!$<!|){tt$fP$?^}#DG<MCjZwnsmk)}eVTDv7B|TM88j6H<Amzwi6}?)jUgNlT?4Jld66rcIcO9uL6^2@(EA;R^kru|V"
        b"ApDmp&MeANG>`xQeiHH&OdOe*00D#zrrH4j+=1awvBYQl0ssI200dcD"
    ),
}


def reduced_nine():
    t0 = perf_counter()
    total = 0
    for args, data in SUBDIVISIONS.items():
        total += Reduced(*args).verify(data)
    print("Height nine, diameter nine", total, "leaves", round(perf_counter() - t0, 2), "seconds")


# Long arm with either a predecessor or a short arm
class ArmLine:
    def __init__(self, B):
        self.c = B.c
        self.y = B.y
        self.err = B.err
        self.rad = B.rad
        self.k = B.h - B.n
        self.t = 0
        self.step = B.n

    def dot(self, j, b=S):
        return [up(-b * c + y * j + 2 * (b + np.abs(j))) for c, y in zip(self.c, self.y)]

    def joint(self, m):
        L = posroot(S * S + m * m + self.t * self.t)
        v = self.dot(-m)
        k = self.k
        err = up(L * self.err)

        def law2(i):
            return hi(*[up(rad * joint(k, i, x, L)) for x, rad in zip(v, self.rad)]) + (err * (16 + WEIGHT[:, None]) + 15) // 16

        earlier = hi(*[up(rad * reach(k - 3, x, L)) for x, rad in zip(v, self.rad)]) + err
        return (np.stack([law2(k - 1), law2(k - 2)]), earlier)

    def mixed(self, m, j):
        b = S + PEN[:, None, None] * (S // 32)
        check(m % 32 == 0)
        y = j[None, :, None] - (m * b >> K)
        B = up(b * b + y * y + up(self.t * b) ** 2)
        n2 = S * S + m * m + self.t * self.t
        C = up(up(n2) * PEN[:, None, None] ** 2, 10)
        D = posroot(S * S + (j[:, None] - m) ** 2 + self.t * self.t)
        check((B >= S) & (B <= 200 * S) & (C <= 160 * S))
        v = self.dot(y, b)
        err = up(self.err * (D + (PEN[:, None, None] * posroot(n2) + 15) // 16))
        return hi(*[up(rad * combine(self.k - 1, x, B, C)) for x, rad in zip(v, self.rad)]) + err


def need(P, rest, U, C, mode, ways=None):
    g = INF + 0 * P[0]
    limit = -g
    for i, Q in enumerate(rest):
        z = upper(P, Q)
        if ways is None or (i, None) in ways:
            w = orient(P, Q, U, C, mode)
            better = w < g
            g, limit = (lo(g, w), np.where(better, z, limit))
        for j in range(i + 1, len(rest)):
            if ways is not None and (i, j) not in ways:
                continue
            R = rest[j]
            X = lo(z, upper(P, R))
            t = orient(Q, R, U, C, mode)
            ok = (t < INF) & (t * (P[0] - Q[0]) <= (Q[1] - P[1]) * S)
            if not ok.any():
                continue
            w = orient(P, Q, U, C, mode, (*Q, lo(t, 12 * S)))
            better = ok & (w < g) & (w <= X)
            g, limit = (np.where(better, w, g), np.where(better, X, limit))
    return (g, limit)


def sectors(M, u, v, d, e, a, mode=(5, 2, 2), W=None, unconditional=False):
    n = len(M)
    U = Envelope(u)
    V = Envelope(v)
    X, Y = [np.stack(np.broadcast_arrays(*(P[i] for P in M))) for i in range(2)]
    upidx = X.argmax(axis=0)
    idx = np.arange(len(d))
    A = X[upidx, idx]
    p = Y[upidx, idx]
    C = cap(d, e, hi(a, (A + 2) // 3))
    ok = d + e + a < A
    if ok.all():
        return ok
    P = (A, p)
    Z = (A, -p)

    def at(k, sign):
        return (X[k, idx], Y[k, idx] * sign)

    top = [at(lo(n - 1, upidx + i), 1) for i in range(1, n - upidx.min())]
    bot = [at(hi(0, upidx - i), -1) for i in range(1, upidx.max() + 1)]
    if W is None:
        z = np.where(X >= 0, Y * S // hi(1, 3 * S + X), 0).max(axis=0)
        W = (np.zeros_like(z), z)
    bot.append(W)
    w, z = need(Z, bot, V, C, mode)
    if (w >= INF).all():
        return ok
    g, r = need(P, top, U, C, mode)
    ok |= (g + w < 0) & (-r <= z)
    return ok


def segment(phi, z, b):
    lo0, hi0 = phi
    ca = cosine(np.stack([lo0, hi0]))
    sa = sine(np.stack([lo0, hi0]))
    t = norm_power(b, np.stack([lo0, hi0]), z, False) - up((hi0 - lo0) ** 2, K + 2)
    ok = (sa > S // 8).all(axis=0)

    def f(x):
        diff = t * S - ca * x - 2 * np.abs(x)
        return (diff // hi(S // 9, sa + np.where(diff >= 0, 2, -2))).min(axis=0)

    a = f(-S // 8)
    c = f(S)
    ds = (a - c) * 8 // 9
    al = c + ds
    ok &= (np.abs(ds) < 5 * S) & (np.abs(al) < 6 * S)
    return (np.where(ok, al, -S), np.where(ok, ds, 0))


def pack(markers, knots, m=4):
    v = np.stack(markers)
    t = v.argmax(axis=0)
    idx = np.arange(t.shape[0])[:, None]
    k = np.arange(t.shape[1])[None, :]
    core = v[t, idx, k]
    a, b = (core[:-1], v[t[:-1], idx[1:], k])
    c, d = (v[t[1:], idx[:-1], k], core[1:])
    den = hi(1, a - c + d - b)
    l, r = (knots[:-1], knots[1:])
    j = l + (r - l) * (a - c) // den
    H = lo(a + (j - l) * (b - a) // (r - l), c + (j - l) * (d - c) // (r - l))
    js = np.concatenate([np.broadcast_to(knots, t.shape), j])
    lower = np.concatenate([core, H])
    a = np.arange(-35, 128, dtype=np.int64) * (S // 128)
    z = a[:, None, None]
    out = []
    for i in range(0, len(k[0]), 90):
        sl = slice(i, i + 90)
        y = lower[None, :, sl] - up(z * js[None, :, sl])
        out.append(y.min(axis=1))
    y = np.hstack(out)
    x = a[:, None]
    y = hi(0, lo(S, lo(y, lo(6 * (S - x), 2 * S + 6 * x))))
    y = y >> 8 << 8
    X = np.broadcast_to(x, y.shape)
    bot = np.full_like(X, -S // 3 + 1)
    top = np.full_like(X, S)
    b = np.zeros_like(y)
    t = np.zeros_like(y)
    chosen = []
    for it in range(m):
        score = (top - X) * (y - b) - (X - bot) * (t - y)
        j = score.argmax(axis=0)
        q = X[j, k[0]]
        v = y[j, k[0]]
        good = score[j, k[0]] > 0
        q = np.where(good, q, chosen[0][0] if chosen else 0)
        v = np.where(good, v, chosen[0][1] if chosen else 0)
        chosen.append((q, v))
        new = (q < X) & (q > bot)
        bot = np.where(new, q, bot)
        b = np.where(new, v, b)
        new = (q > X) & (q < top)
        top = np.where(new, q, top)
        t = np.where(new, v, t)
        at = q == X
        bot = np.where(at, q, bot)
        b = np.where(at, v, b)
        top = np.where(at, q, top)
        t = np.where(at, v, t)
    p, q = np.stack(chosen).transpose(1, 0, 2)
    idx = np.argsort(p, axis=0)
    return list(zip(np.take_along_axis(p, idx, axis=0), np.take_along_axis(q, idx, axis=0)))


def combos(j, A, D, n):
    k = j - D
    H = k > 0
    k = hi(1, k)
    for u in range(4, 33, 4):
        if n == 3:
            penalty = -(-(j * j + S * S) // (2 * k))
            p = A - up(k, 3) + (u * j >> 7) - up(u * u * penalty, 12)
        elif n == 4:
            g = posroot((k - (u * j >> 5)) ** 2 + (u * S // 32) ** 2)
            v = k + g
            p = A + -v * v // (16 * k)
        else:
            return
        yield np.where(H, 64 * p // (64 - u), -12 * S)


class Solo:
    def __init__(self, B, mm):
        self.B = B
        self.mm = mm
        self.m = m = mm * S // 256
        j = np.r_[JJ, -JJ] * (S // J0)
        V = np.r_[0, j][:, None] - m
        self.raw = np.stack(B.raw(V))
        self.base = B.back(V)
        self.M = B.marks(m)
        self.L = ArmLine(B)
        self.dual, self.earlier = self.L.joint(m)
        self.pen = self.L.mixed(m, j)
        self.H = self.raw[0, 0]
        self.T = self.raw[0, 1:].reshape((2, len(JJ), 1, -1))

    def data(self, f, l, h):
        x1, x2, x3 = self.raw[:, 0, f]
        y = lo.reduce(self.dual[:, :, f] - (l * WEIGHT[:, None] >> 4), axis=1)
        x3 = lo(x3, hi(self.earlier[f], y[1]))
        x2 = lo(x2, hi(x3, y[0]))
        z = hi(h, x3)
        ub = self.base[0, f]
        levels = np.sort(np.stack([hi(ub, z), hi(ub, x2), hi(ub, x3)]), axis=0)[::-1]
        q = self.raw[:, 1:, f]
        pen = lo.reduce(self.pen[:, :, f] - (l * PEN[:, None, None] >> 4), axis=0)
        prev = hi(q[2], lo(q[1], pen))
        last = terminal(self.T[:, :, :, f], l, h).reshape(q.shape[1:])
        u, v = np.split(hi(self.base[1:, f], hi(prev, last)), 2)
        M = [(ROOT, 0)] + [(x[f], y[f]) for x, y in self.M[1:]]
        return (M, u, v, *levels)

    def test(self, f, l, h):
        return self.B.strict(*self.data(f, l, h)) | ~self.B.feasible[f]

    def walk(self, depth=15):
        f = np.arange(len(self.H))
        h = self.H.copy()
        l = np.full_like(h, -3 * S)
        cnt = np.zeros_like(f)
        ok = np.ones_like(f, bool)
        work = 0
        for d in range(depth + 1):
            z = ~self.test(f, l, h)
            cnt += np.bincount(f, minlength=len(cnt))
            work += len(f)
            if not z.any():
                break
            ok[f[z & ((cnt[f] > 110) | (d == depth))]] = False
            z &= ok[f]
            if not z.any():
                break
            f = f[z]
            l = l[z]
            h = h[z]
            w = lo((h - l) // 2, S // 24)
            f = np.tile(f, 2)
            v = h - w
            l, h = (np.r_[l, v], np.r_[v, h])
        return (np.where(ok, cnt, -cnt), work)


TEN = [0, 0, -13, 37, 44, 55, 60, 101]


class PathTest:
    moves = [320, 265, 366, 210, 140, 80, 0, 292, 238, 167, 118, 346, 380, 183, 312, 253]

    def __init__(self, h, n, limits=TEN):
        self.h = h
        self.n = n
        self.limits = limits
        self.target = limits[n]
        self.split_weight = (100, 59)

    def initial(self):
        return (np.zeros((2, 1), dtype=np.int64), np.array([PI, 13 * S // 10 + 1])[:, None])

    def split(self, l, r):
        ix = np.argmax((r - l) * np.asarray(self.split_weight)[:, None], axis=0)
        p, q = (l.copy(), r.copy())
        at = (ix, np.arange(len(ix)))
        p[at] = q[at] = (l[at] + r[at]) // 2
        l, r = (np.hstack([l, p]), np.hstack([q, r]))
        z = norm_power(self.n, l[0], l[1], True)
        v = norm_power(self.n, r[0], r[1], False)
        x = cosine(r[0]) - 2
        ok = 100 * x * np.where(x > 0, v, z) < self.target * S * S
        a = up(z * reach(self.h - self.n, -x, S))
        ok &= 3 * a >= S
        return (l[:, ok], r[:, ok])

    def init(self, l, r):
        self.l = l
        self.feasible = np.ones(len(l[0]), bool)
        self.c = (cosine(l[0]), cosine(r[0]))
        self.y = (sine(l[0]), sine(r[0]))
        self.rad = [norm_power(self.n, a, l[1], True) for a in (l[0], r[0])]
        self.err = up((r[0] - l[0]) ** 2, K + 2)
        rlo = norm_power(self.n, r[0], r[1], False)
        rhi = self.rad[0]
        c0, c1 = self.c
        xhi = up((c0 + 2) * np.where(c0 >= -2, rhi, rlo))
        xlo = (c1 - 2) * np.where(c1 >= 2, rlo, rhi) >> K
        z = rlo * hi(0, lo(*self.y) - 2) >> K
        p = np.clip(xhi, 0, S)
        q = np.clip(z * (S - p) // hi(1, S - xlo), 0, S)
        p = np.where(xhi > S, 0, p)
        self.landmarks = [(p, q)]
        self.arc = []
        for i in range(self.n - 1, 0, -1):
            u = self.limits[i] * S // 100
            a, x, X, y, Y, m = hull(i, l[0], r[0], l[1], r[1], self.n, u, detail=True)
            self.feasible &= a[0]
            self.arc.append((a, x, X, y, Y, m))

            def minimum(v):
                return np.where(a, v, 12 * S).min(axis=0)

            s = np.clip(minimum(y * S // hi(1, S - x)), 0, 10 * S)
            selected = np.zeros_like(p, bool)
            for L, H in [(p, q), (p * 0, q * 0)]:
                delta = y - H
                span = np.where(delta >= 0, X, x) - L
                k = np.clip(minimum(np.where(span > 0, delta * S // hi(1, span), 12 * S)), -10 * S, 10 * S)
                valid = minimum(y - up(s * (S - x))) >= 0
                valid &= minimum(y - H - up(k * (np.where(k >= 0, X, x) - L))) >= 0
                v = np.clip(((s - H) * S + k * L) // hi(1, s + k), 0, S)
                w = lo(s * (S - v) >> K, H + (k * (v - L) >> K))
                valid &= (s + k > S // 1000) & (v > p + S // 2000) & (v < S - S // 2000) & (w > 0) & (w <= S)
                valid &= w * (S - p) > q * (S - v)
                valid &= ~selected
                selected |= valid
                p, q = (np.where(valid, v, p), np.where(valid, w, q))
            self.landmarks.append((p, q))

    def markset(self, m):
        M = [(ROOT, 0)]
        for p, q in reversed(self.landmarks):
            z = q >> 8 << 8
            M.append((p + (m * z >> K), z))
        return M

    def back(self, j):
        L = posroot(S * S + j * j)
        u = reach(11 - self.h, -S, L) + 0 * self.l[0]
        for i, (mask, x, X, y, Y, m) in enumerate(self.arc):
            a = up(Y * np.abs(j)[:, None]) - x
            b = up(j[:, None] * y) - x
            f = hi(a[:, 1:], a[:, :-1])
            g = hi(b[:, 1:], b[:, :-1])
            w = np.where(j >= 0, a.max(axis=1), lo(f, g).max(axis=1))
            u = hi(u, lo(w, reach(self.n - i - 1, -S, L)))
        return u

    def raw(self, j, count=3):
        L = posroot(S * S + j * j)
        v = [up(-S * c + y * j + 2 * (S + np.abs(j))) for c, y in zip(self.c, self.y)]
        err = up(L * self.err)

        def bound(k):
            a = hi(*[up(rad * reach(k, x, L)) for x, rad in zip(v, self.rad)]) + err
            return lo(a, reach(k + self.n, -S, L))

        k = self.h - self.n
        return [bound(k - i) for i in range(count)]

    def axial(self, j):
        a, b, c = self.raw(j)
        u = self.back(j)
        return (hi(a, u), hi(b, u), hi(c, u))

    def marks(self, m):
        return self.markset(m)

    def strict(self, M, u, v, d, e, a, mode=(7, 3, 3)):
        U = Envelope(u)
        V = Envelope(v)
        A = hi(ROOT, hi.reduce([P[0] for P in M[1:]]))
        C = cap(d, e, hi(a, (A + 2) // 3))
        ok = d + e + a < A
        if ok.all():
            return ok
        if len(M) > 2:
            ok |= extras(U, V, C, M, mode, True)
        for B, q in M[1:]:
            ok |= orient((ROOT, 0), (B, q), U, C, mode, None, V)
        for i, P in enumerate(M[1:-1], 1):
            B, p = P
            for Q in M[i + 1 :]:
                if i == 1 and Q is M[2]:
                    continue
                g = orient(P, Q, U, C, mode)
                use = (g < INF) & (g * (ROOT - B) <= p * S)
                ok |= use & orient((ROOT, 0), P, U, C, mode, (B, p, lo(g, 12 * S)), V)
        return ok


class FastGen(PathTest):
    def strict(self, M, u, v, d, e, a, mode=(5, 2, 2)):
        x = sectors(M, u, v, d, e, a, mode)
        if x.all():
            return x
        return x | super().strict(M, u, v, d, e, a, mode)


class Gen(FastGen):
    count = 4

    def init(self, l, r):
        super().init(l, r)
        j = np.r_[np.arange(-48, -4, 2) * 8, np.arange(-32, 81) * 4, np.arange(84, 193, 6) * 4, S * 0 + 768][:, None] * (S // 128)
        j = np.unique(j)[:, None]
        check((j.min() == -3 * S) & (j.max() == 6 * S))
        j = np.vstack([np.array([[-6 * S]]), j])
        J = np.broadcast_to(j, (len(j), len(l[0])))
        H = [J, -((J + 2) // 3)]
        c0, c1 = self.c
        rhi = self.rad[0]
        rlo = norm_power(self.n, r[0], r[1], False)
        xhi = up((c0 + 2) * np.where(c0 >= -2, rhi, rlo))
        xlo = (c1 - 2) * np.where(c1 >= 2, rlo, rhi) >> K
        ylo = rlo * hi(0, lo(*self.y) - 2) >> K
        H.append(ylo + (j * np.where(j >= 0, xlo, xhi) >> K))
        for mask, x, X, y, Y, m in self.arc:
            h = []
            for a in range(0, len(l[0]), 180):
                sl = slice(a, a + 180)
                val = y[:, sl]
                h.append((val + (j[:, None] * np.where(j[:, None] >= 0, x[:, sl], X[:, sl]) >> K)).min(axis=1))
            H.append(np.hstack(h))
        A, D = segment((l[0], r[0]), r[1], self.n)
        H.extend(list(combos(j, A, D, self.n)))
        H.extend((y + (j * x >> K) for x, y in self.landmarks))
        H = [hi(-260 * S, h) for h in H]
        self.landmarks = pack(H, j, self.count)


def leafs(G, buf):
    data = np.frombuffer(lzma.decompress(base64.b85decode(buf)), np.uint8)
    l, r = G.initial()
    pos = 0
    inputs = []
    for depth in range(34):
        if depth < 6:
            l, r = G.split(l, r)
            continue
        n = len(l[0])
        z = data[pos : pos + n]
        pos += n
        check(z.size == n)
        check(z <= len(G.moves))
        done = z > 0
        inputs.append((l[:, done], r[:, done], z[done]))
        if done.all():
            check(pos == len(data))
            return tuple((np.hstack(x) for x in zip(*inputs))) + (depth,)
        l, r = G.split(l[:, ~done], r[:, ~done])
    raise ArithmeticError("incomplete")


def run(h, n, buf, cls, block=700):
    g = cls(h, n)
    l, r, z, depth = leafs(g, buf)
    calls = 0
    for i, mm in enumerate(g.moves):
        at = np.flatnonzero(z == i + 1)
        for k in range(0, len(at), block):
            b = at[k : k + block]
            g.init(l[:, b], r[:, b])
            t = Solo(g, mm)
            q, count = t.walk(15)
            if np.any(q <= 0):
                j = b[np.flatnonzero(q <= 0)[0]]
                raise ArithmeticError((h, n, mm, l[:, j], r[:, j]))
            calls += count
    print("h", h, "stage", n, "target", g.target, "angular leaves", len(z), "depth", depth, "interval tests", calls, flush=True)
    return (len(z), calls)


def prepare(B):
    j = np.r_[0, JJ, -JJ][:, None] * (S // J0)
    d, e, a = B.axial(j)
    w = d + e + a
    B.fw = w[1 : 1 + len(JJ)]
    B.v = lo(3 * S, hi(S, w[0]))
    B.Y = pred(d[1:], e[1:], d[0])


class Before(Solo):
    def __init__(self, B, mm, band):
        super().__init__(B, mm)
        cut, high = band
        m = self.m
        j = np.r_[0, JJ, -JJ][:, None] * (S // J0) - m
        yu, yd = B.Y
        self.done = ~B.feasible.copy()
        self.W = None
        if cut <= 0:
            t = up(j * np.where(j >= 0, yu, -yd)) - S
            bound = B.v
        else:
            c = cut * (S // 256)
            den = S + (JJ[:, None] * c >> 6)
            bound = lo(B.v, (-(-S * B.fw // den)).min(axis=0))
            self.done |= (yd < c) | (bound < S)
            t = up(hi(0, -j) * yd) - S
            self.W = (S - (m * c >> K), c)
        y = up(hi(S, bound) * hi(0, up(-j * (high * (S // 256))) - S))
        self.T0 = np.where(j > 0, t, lo(y, t))

    def data(self, f, l, h):
        M, u, v, d, e, a = super().data(f, l, h)
        z = self.T0[:, f]
        u1, v1 = np.split(z[1:], 2)
        return (M, hi(u, u1), hi(v, v1), hi(d, z[0]), hi(e, lo(d, z[0])), hi(a, lo(e, z[0])))

    def test(self, f, l, h):
        M, u, v, d, e, a = self.data(f, l, h)
        ok = self.done[f]
        large = (d > 3 * S // 2) | (u > 8 * S).any(axis=0) | (v > 8 * S).any(axis=0)
        if ok.all():
            return ok
        if large.any():
            d = lo(d, 3 * S // 2)
            e = lo(e, d)
            a = lo(a, e)
            u = lo(u, 8 * S)
            v = lo(v, 8 * S)
        mode = (5, 2, 2)
        if self.m < 0 and self.W is not None:
            A, p = minus(self.W)
            R = M[0]
            U = Envelope(u)
            V = Envelope(v)
            C = cap(d, e, hi(a, (A + 2) // 3))
            good = (A > d + e + a) | orient((A, p), R, U, C, mode, None, V)
            for Q in M[1:]:
                g = orient(R, Q, U, C, mode)
                use = (g < INF) & (g * (A - ROOT) <= -p * S)
                good |= use & orient((A, p), R, U, C, mode, (ROOT, 0, lo(g, 12 * S)), V)
        else:
            good = sectors(M, u, v, d, e, a, mode, self.W)
            if not good.all():
                good |= PathTest.strict(self.B, M, u, v, d, e, a, mode)
        return ok | good & ~large


LIMITS = [0, 0, -13, 30, 36, 50, 59, 101]
BANDS = [(-768, 122), (122, 170), (170, 218), (218, 256), (256, 768)]


def bands(n):
    if n == 3:
        return BANDS
    return BANDS[:4] + [(256, 290), (290, 340), (340, 390), (390, 512), (512, 768)]


class Stage(Gen):
    def __init__(self, n, band, limits=LIMITS):
        super().__init__(10, n, limits)
        self.band = band
        if band[0] <= 0:
            self.moves = [320, 265, 366, 210, 140, 80, 0, 292, 238, 167, 118, 346, 380, 183, 312, 253]
        elif band[0] <= 170:
            self.moves = [160, 224, 112, 80, 180, 144, 0, 64, 256, 312, 40, 96, 124, 206, 270, 240]
        else:
            self.moves = [64, 0, 128, 40, -80, -112, 96, 160, -40, -64, 145, 192, 52, 224, 70, -96]

    def init(self, l, r):
        if self.n <= 5:
            super().init(l, r)
        else:
            PathTest.init(self, l, r)
        prepare(self)


class Chain(Stage):
    def __init__(self, n, i):
        super().__init__(n, bands(n)[i], LIMITS)
        if i >= 4 and n > 3:
            self.moves = [100, 64, 125, 90, 30, 40, 120, 0, -40, -64, -80, -112, 175, 155]


CHAIN = {
    "3_0": (
        b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;1h5HF<k%vZzx3QM<y2m>*x2ty$X4(R-4Gv^qgQ(O<$g&>CwjuBmjBB2>XmCt)EU$R^aLETb*{<J1#A}@1UK2V>-q-VE%bm$&Z>0<=L5TEkB=(tBKq@(w!`H*kOHD)Gf(bbog)s!z+LRbtvyhphl*4rP-(Q{#sKE$zr<Fp9AZUcX`(uR-dpTn;(h}qfwCuA~*${ZJ@%)k!M*Wh&Y*Yt@3Nj<fl$g^y_l>lGKwqE<07vXZFd;M?F*5l(=obOD$G>t~P}pAZ2rY94*s}5jfmlHsBS=e{}_VXMiAne2uz}_)#o~Ult)S;w6O3=_k`dB8%pf9uVo${-Aj}g7(I<V>lht&5KiAipp)tJ<^wfTOgpyY*%Y`3Q<?c%)&%$3Vu~*aarg8"
        b"6@#<efE$_|d#SA*S3FFeAdtXkTYU}k&F{n!p^oRhQoHex;MWzviC3;x3!tm!4mdiXZ+38|nZljb=MpyCMVFQI739=F+3KXoY^|wou<^Rr+*}@}c9S&la*YPl0s)_&+81#|{+u43(`iko=Gp+)($)2RC>q3^6)Uxy_m3b!q>6xcd-fMKIzxn3n2(D9xr$e{Ljr6RWkS6dcH%XiOApVl7MyoEg1QH>Ax>o_R{XH1mS~gnei?@%Pk{DYU1mlh19;oKg*O`qRQux6hW*+?zg6{@EQ<AZ=Mim@*?O(&1kG$oMc_h4P1`QqUWKzM1fjJpe$U7JG$45Z00000Aqk4l)D=5?00GSe@g@KO=QO#QvBYQl0ssI200dcD"
    ),
    "3_1": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~wm>mt6n=0E>r}5f$xRhd6H;^MUZ|blOag?Jd(A$8)K9Wt}7IIj0(?!=d|&+u1fwyVWR!Lbutb;+-PTBe2U!Uj?IOnil!QT(TwoM~^jujzovUfKnz8?u~RFKPAVN0zBSpLw&CD?TbwOYqmEB_Krb5)VCfM2l6%)fuL0i8Ay&wPLzYYf_J571q)14odqWmO#hzy000007c504)ek0900FZB=>z}(*g6%?vBYQl0ssI200dcD",
    "3_2": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~s~xXk7pR0FCZ6$#oci=I#7c-=z>KDv`pZE;hUgeyD-FI4pa;iDxn!F8ZB$AG&B5f-B-%F5QA!8ABiG;@2%#BTw`Bpzj<%se}?_4kR5D7Iv&e#AcQ8cf>E1yP37K2l0=tcIZBA2mk;8v%t@Mgn=z@00D#ngaiNp6Cx%avBYQl0ssI200dcD",
    "3_3": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~kc<I9&h$0FCZXsb2o{r45$Me?8T&{`NF!!zghj>OSaXGmO(T;)qp5Dj3#GAnB8wV6f>9(W(q)!2kdNEYJ{<sruqL00C5!0ssI2cMIicvBYQl0ssI200dcD",
    "3_4": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~jjlKV1L-=lp;Pq7+azGGsu4YvUMds1e<fS<y$<8}_r&#sJzvz6&Y@jdjN47&XrUIdMAN_z98e#Yq>Ww68vR00000Cw{bll^n$w00CS10RR91pm~H?vBYQl0ssI200dcD",
    "4_0": (
        b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;0=fY(_H`n0FCYo=bdISxODT4q^g_#W1P|Bku|~~DHQ++Cffg1^n^UUG>~keJnwGY2Z%ZR7OYAJs!-2BsF}6|b$5W3g6o&PqV8)}34LeiLVN)LA`&<GE4BN@$dro%t-=>B-g%2X2b9+~(ADl!_?EiwjZ9)A{<&Td?Oh!ed^EhGfSNHXZH}EEGGm(4@J8M%5I2jN3f6qdbq0T3U@#$y=6j?HYvp{&A1>Q$E!xj~vv!3i4{y}fgSaECpBq=J?9Zy=V2z7fg@T<!0#$cfJc6Vt&oZoL<nm=*?lK~u71O`gEF&TR0ON<8IyljhNBaGwITZq*UG55SBfg$BN0C6f`rp&CXO-nQ4X(7(a?;SjQ_<teD)d6I#W>I06Rh2a+Y=zO31-C_"
        b"zi6T6XJ?84ufE#xB$Z0x?^km@=8I`~l1;0g^T~5^(lo2$Ri!j1+Rd)V<c2%#O}jlZEcr5P-(-el9k;+Bm#nB$2}dm|ZBg8j!ojNtjQ;|9-&|<N<z9PGb-!>H;1^d?s&fD*Z#M&Gl%)rg)9DRXL4Z--^>w1N{#**z+Xm<-J$v)@(~R0Wj6JQ`S;9Qvn3{Iimy+dwrvc(WnNZZDTkQY<97iIV_A~Gs00Hj<i5ma_da}jivBYQl0ssI200dcD"
    ),
    "4_1": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~-?Q#9aUY0FF*<IEd^gcu6&SQ`+xEJ?ml0b*y0g#NV6AH+Y*bt%-i4lX7)pL(F#Gi8LTm;@-+YlFMOQ+Q0bKQ^@+EP8LjHWKHCne<MmvgM3F(B!HoyA*hiGHk}?TV&^Xzh|dMApPMC|$Jy66AiY^e*DsEEn~Y!#92F&Ffapc>4k*ayFG>xH&Dz36CkqFLi27RC98vJ+8Au-^`9r&g+xqUFQ-!zfj6}xnvg2eD13l4@m=#k-@<7g1X-{8O&Hw-aBw^3%(Y&?*00H0u;RgT!H`e`wvBYQl0ssI200dcD",
    "4_2": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~=-Os$Bp80FCZX_CpE1shHWlTKs1*KuPqUrQv4cJA9&aZYku~?%+k*s}y>x4y-eCWY=mFatD6;b}zvp($nZjF%Azv>-yr#%ac)Cn>gKVC2e1x=xw=vqXw}eQ@u_GS}~VUSn5<PTvi(+_$t`gIvH|<#*M3u<>Y3G)zYG^h+!A+A1FG1LnCiIG}g0c{wc!Atw9T+mODH?Z;5si9skKSDJL=g{^nf600000I?2>D1R)Kf00G7Uv<LtIv51GIvBYQl0ssI200dcD",
    "4_3": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~=!LlU)D+0FCZX_CpEGyL@R{1uW@mE3lT{g}x7nno$Cs38RD}w-5fLGXfGfMZFyx0gDW-?3T82egQ>wji^7<g)7w?hzmo8woamsE1CAQ<CAtRT;o(!5zijMu{Dp0@foEoqanf&){0HVw%ZLq7$^HDf5~jxVv&6`L)uB$W2GNQ>id?8JyTG-?lr8kIJCzLqyPW_Gt_fk(V~&o00FN7u?PSF5hkL&vBYQl0ssI200dcD",
    "4_4": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~w*|lwAM-0FCZX_CpEEVlDOjcR$VzifzFr(s~AAk|REnwA94SlQn$}h0F8sB`W-2k#_EZ@@2*npSmY?Rs#MYab?HRtdh!sJ+w2Bp_ZeyR@&F%HO%j!($1;<c0?DmyOm{Qk~xsGnxfs-nMU^sT0l2cE~xlngo|-TlBDG?WF}9C4F2Kp^YYq+NCXt~%fVC@Q2+n{0H|{}+FB0r00FQ8@B{z=V^EM~vBYQl0ssI200dcD",
    "4_5": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~hz{H(dY#0FCZX_CpEEVlDOjb>EX8KT70H^Ig`Zafn-9>hn>2F=e~vG;9zrz1#uMT)VnvTZ04RXOjQ`cxV?Up_QmO00C3R0RR91n$)J3vBYQl0ssI200dcD",
    "4_6": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~f#PDqR2o0FCZX_K)q%yL@R>dY!meiD~VR2HF1VJsR-^?<+%OrwLf+VRF#T00000)Yqe(QLzGS00Bmh0RR91I#fQavBYQl0ssI200dcD",
    "4_7": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~lE8OkDr~0FCZX_K)psPrdBeM8Q+pYaIP-d7IWW8q(Yluke^=XW<c>)px)YLvrjsWqpX&X_}(CglreBH5qVbepFG51j4`38>Oq`5NiMcYO4ryqe}jG00C&H0ssI2=hFO7vBYQl0ssI200dcD",
    "4_8": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~c}W8(jbZ=lozuV1W4eEKtR+!V2?5)uYSDavL1vftvsTh)$TDjQ>!l00B2Zk5pa8AGY&-0RR9100dcD",
    "5_0": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~zk=tz7^BU<IG+f#=G7+i@KY>p=-s3A4och)^k%srb8h&@sHo6s;p3mZU<<uJM3p5#LIq&rW+5GP%d$ciG?e*b>E&q!Lj_9^bj$HYndkwRr&$_p43khm(rb2Ms&N$MdsYXKY~xNNL(g*Esd{+atUQk!&UHA6|43PclrXz%32R((c8~3W-iklRyfZD(_-kHy{^v6wW}$6XCL<JBDWxqvF&$-jynj=9&Ni00000%)9*FEf$dq00GGXy#)XOz2*TSvBYQl0ssI200dcD",
    "5_1": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~fvNF<k%vU<IG=8eTH77l3Ix-(lN<Tfj8iHXUrN?mw$MNYjnMwf60_XZ>TnlG(Io1N1&%00000?XVTxOf{w*00B*m0RR91nfE!ovBYQl0ssI200dcD",
    "5_2": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~j6YJ6!+(U<IG=8eTH77kHm(>Fb%*V|c0|BH{)4Wl)U~ayPbJC9xxl;N?BO++w|HZsZ_!f7}OD^4Kcjpa1{>+mf^_8~t#-00CF*0RR91DWOJ(vBYQl0ssI200dcD",
    "5_3": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~o>SV_g6MU<IG=8eT5X4vlOwH2i@Oqm>41J;i}98jk$aKxp}dpw0$2(@XQ>Cd-MAJ`(uFNd^RDJ&E?VZY-*;b@i!x?|V^NBdHV*7Cn1Bcbi7_1&$Mp|6zAJ=z}YLEv7$r0ssI2oqwlpGw<|b00DoH0{{R3H{+7}vBYQl0ssI200dcD",
    "5_4": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~h}3Ib8q%0FZkgy+rvtL*5KSw^DC(bO}4<uT(a*N+*OKzd}Kbr!yxsk{DRLF%@=G$2mPILf(YS`N&`Z00000{CkLzKD-fe00C9a0RR91mIg02vBYQl0ssI200dcD",
    "5_5": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~f04G+h7y0FZkgy+rvtpJPwxJ9$CWUGiXXKAUKVpREuZC(<1tGmO9V`xBdJBHVCO8{w9z#cBWm43dCC13RxF00B^W=ON^?AGY&-0RR9100dcD",
    "5_6": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~eI(D_sBp0FZkgy+rvtpJPwxJ9$CWUGhGPc%(_da<}+>&l}z8(5ix0o?>9H_5c6?N^EG#3F?Kh00Bp13tR<DAGY&-0RR9100dcD",
    "5_7": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~f~WH(dY#0G}N!KT+s927xZAUwi~e?deoYliJ_3;$+js|29Es3Z~R3WVGkodJM~$y9bY8m^5usga7~lB-Rn0-I_N!00C2#0RR91fngQsvBYQl0ssI200dcD",
    "5_8": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~c`V99;ka0G}N!KT+sCpp6Eo(6-fThY?302xjAXv3x)PE~f4`DDtE@00B5Z?IeGJAGY&-0RR9100dcD",
    "6_0": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~i|VRb2o8fSn)xWVe+mQ}7m-LHGwGAF%AGoqOJTh1t*URTYqaF3n{q5f34Eq*8d|t}PHdGOD-kcB1RKvX6kOZe36b!Wgb6+0UHyipUucsAdyr^_*i_00000y|{t(?N=<f00D970RR91a>!GjvBYQl0ssI200dcD",
    "6_1": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~cfI3S9sI?hHt9KUVjk00000VdJ{_jb7zK00Aa4k7ti7AGY&-0RR9100dcD",
    "6_2": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~crM3ta#J?R;N`Rqn{_xL^PPi84Z_e7f#Y00Ad9*OK`)AGY&-0RR9100dcD",
    "6_3": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~clK3S9sI?R;OxW5Y-g00000klv1PMYorz00Aa6y29+jAGY&-0RR9100dcD",
    "6_4": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~cfI3S9sI?R-ik(q?D?00000pO!>-Mq;xV00Aa4k7ti7AGY&-0RR9100dcD",
    "6_5": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~cfI3|#;K?R;H~vZ%NkF9-ktCBY2YB?Lm(00Ag60ZI(DAGY&-0RR9100dcD",
    "6_6": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~cZG3ta#J?R=mH-43AfY`_2jBPs);uG#0900Ad3;y0SyAGY&-0RR9100dcD",
    "6_7": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~cfI6I}oR=zQKrA2=0V@P4!If`M>^7yAGJJHGl`Q#`vx00A#D#@tQ%AGY&-0RR9100dcD",
    "6_8": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~cZG4_yEN=zQKruhpLifvaH%sEYsq{~Ma(v5X0S00Ap7?szY7AGY&-0RR9100dcD",
    "7_0": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~h4!MO^>@=lp>Sf$-8S1q2eMWC_?b${ly?sdOLGd5|+6UUI!0&?(L&@%gPGk8MjWN=z(gQsHUMM3)hRJz&DAKKPB2wl;7800000V?=_(>RaRj00CjM0RR91gB>RCvBYQl0ssI200dcD",
    "7_1": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~cuN3|#;K>wHp4tlXg3Bme*a3C~2=bzj}M00AgBj=pBaAGY&-0RR9100dcD",
    "7_2": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~cuN3|#;K>wHp4tlXg3Bme*a3C~2=bzj}M00AgBj=pBaAGY&-0RR9100dcD",
    "7_3": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~ciJ23-IE?mR~T00000*kRhQG=7M?00AO19g^fYAGY&-0RR9100dcD",
    "7_4": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~ciJ23-IE?mR~T00000*kRhQG=7M?00AO19g^fYAGY&-0RR9100dcD",
    "7_5": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~ciJ23-IE?mR~T00000*kRhQG=7M?00AO19g^fYAGY&-0RR9100dcD",
    "7_6": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~ciJ23-IE?mR~T00000*kRhQG=7M?00AO19g^fYAGY&-0RR9100dcD",
    "7_7": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~ciJ23-IE?mR~T00000*kRhQG=7M?00AO19g^fYAGY&-0RR9100dcD",
    "7_8": b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T-~ciJ23-IE?mR~T00000*kRhQG=7M?00AO19g^fYAGY&-0RR9100dcD",
}


def verify_chain():
    start = perf_counter()
    for n in range(3, 8):
        tot, cases, dep = (0, 0, 0)
        for i, b in enumerate(bands(n)):
            g = Chain(n, i)
            l, r, z, depth = leafs(g, CHAIN[str(n) + "_" + str(i)])
            calls = 0
            for index, mm in enumerate(g.moves):
                at = np.flatnonzero(z == index + 1)
                for k in range(0, len(at), 700):
                    subset = at[k : k + 700]
                    g.init(l[:, subset], r[:, subset])
                    t = Before(g, mm, b)
                    q, count = t.walk(15)
                    check(q > 0)
                    calls += count
            tot += len(z)
            cases += calls
            dep = max(dep, depth)
        print(
            "predecessor stage",
            n,
            "target",
            g.target,
            "bands",
            len(bands(n)),
            "leaves",
            tot,
            "max depth",
            dep,
            "tests",
            cases,
            flush=True,
        )
    print("Elapsed seconds", round(perf_counter() - start, 2))


# Nine and two
class Point(Solo):
    def __init__(self, B, mm, theta, w):
        Solo.__init__(self, B, mm)
        t, u = theta
        p, q = w
        self.F = Near(t, u, p, q, 0, 10 - B.h)
        self.W = self.F.marks(self.m)[0]
        self.ord = True
        j = np.r_[0, JJ, -JJ][:, None] * (S // J0) - self.m
        self.N = self.F.fields(j)

    def data(self, f, l, h):
        M, u, v, d, e, a = Solo.data(self, f, l, h)
        z = self.N[0, :, f].T
        u1, v1 = np.split(z[1:], 2)
        q = np.concatenate([np.stack([d, e, a]), self.N[:, 0, f]])
        levels = np.sort(q, axis=0)[-1:-4:-1]
        return (M, hi(u, u1), hi(v, v1), *levels)


class GridPoint(Point):
    def test(self, f, l, h):
        M, u, v, d, e, a = self.data(f, l, h)
        W = tuple((x[f] for x in self.W))
        X, Y = (np.stack([x for x, y in M[1:]]), np.stack([y for x, y in M[1:]]))
        y = np.where(X >= 0, Y * S // hi(1, 3 * S + X), 0).max(axis=0)
        W = (W[0], np.where(W[0] == 0, hi(W[1], y), W[1]))
        ans = sectors(M, u, v, d, e, a, self.B.mode, W)
        if self.B.checks == 2 and (not ans.all()):
            ans |= PathTest.strict(self.B, M, u, v, d, e, a, self.B.mode)
        return ans | ~self.B.feasible[f]

    def walk2(self, f, depth):
        k = len(self.H)
        h = self.H[f].copy()
        l = np.full_like(h, -3 * S)
        cnt = np.zeros(k, np.int64)
        ok = np.zeros(k, bool)
        ok[f] = True
        work = 0
        for d in range(depth + 1):
            z = ~self.test(f, l, h)
            cnt += np.bincount(f, minlength=k)
            work += len(f)
            if not z.any():
                break
            ok[f[z & ((cnt[f] > 110) | (d == depth))]] = False
            z &= ok[f]
            if not z.any():
                break
            f = f[z]
            l = l[z]
            h = h[z]
            w = lo((h - l) // 2, S // 24)
            f = np.tile(f, 2)
            v = h - w
            l, h = (np.r_[l, v], np.r_[v, h])
        return (ok, work)


class Capped:
    def __init__(self, V, P, slope):
        self.V = V
        self.P = P
        self.slope = slope

    def pair(self, t, u, v, k, r):
        x, y = self.V.pair(t, u, v, k, r)
        A, p = self.P
        b = -self.slope

        def value(l, w):
            return up(-w * p) + up(b * np.where(b >= 0, up(w * A) + l + 1, (w * A >> K) + l))

        a, c = (value(u, k), value(v, r))
        pick = a + c < x + y
        return (np.where(pick, a, x), np.where(pick, c, y))


def clipping(P, rest, U, V, C, g, mode):
    use = (g >= -12 * S) & (g <= 12 * S)
    if not use.any():
        return use
    W = Capped(V, P, np.where(use, g, 0))
    good = np.zeros_like(use)
    for i, Q in enumerate(rest):
        valid = (g * (P[0] - Q[0]) <= (Q[1] - P[1]) * S) & use
        if not (valid & ~good).any():
            continue
        good |= valid & orient(P, Q, U, C, mode, None, W)
        for R in rest[i + 1 :]:
            keep = valid & (g * (P[0] - R[0]) <= (R[1] - P[1]) * S)
            if not (keep & ~good).any():
                continue
            u = orient(Q, R, U, C, mode)
            keep &= (u < INF) & (u * (P[0] - Q[0]) <= (Q[1] - P[1]) * S)
            if not (keep & ~good).any():
                continue
            good |= keep & orient(P, Q, U, C, mode, (*Q, lo(u, 12 * S)), W)
    return good


def cliptest(M, u, v, d, e, a, mode=(5, 2, 2), W=None, unconditional=False):
    n = len(M)
    U = Envelope(u)
    V = Envelope(v)
    X, Y = [np.stack(np.broadcast_arrays(*(P[i] for P in M))) for i in range(2)]
    upidx = X.argmax(axis=0)
    idx = np.arange(len(d))
    A = X[upidx, idx]
    p = Y[upidx, idx]
    C = cap(d, e, hi(a, (A + 2) // 3))
    ok = d + e + a < A
    if ok.all():
        return ok
    P = (A, p)
    Z = (A, -p)

    def at(k, sign):
        return (X[k, idx], Y[k, idx] * sign)

    top = [at(lo(n - 1, upidx + i), 1) for i in range(1, n - upidx.min())]
    bot = [at(hi(0, upidx - i), -1) for i in range(1, upidx.max() + 1)]
    if W is None:
        z = np.where(X >= 0, Y * S // hi(1, 3 * S + X), 0).max(axis=0)
        W = (np.zeros_like(z), z)
    bot.append(W)
    w, z = need(Z, bot, V, C, mode)
    g, r = need(P, top, U, C, mode)
    ok |= (g + w < 0) & (-r <= z)
    if not ok.all():
        ok |= clipping(P, top, U, V, C, -w, mode)
    if not ok.all():
        ok |= clipping(Z, bot, V, U, C, -g, mode)
    return ok


class Strong(GridPoint):
    def test(self, f, l, h):
        M, u, v, d, e, a = self.data(f, l, h)
        W = tuple((x[f] for x in self.W))
        ans = cliptest(M, u, v, d, e, a, self.B.mode, W)
        return ans | ~self.B.feasible[f]


def split_line(M, W, u, v, d, e, a, mode, opt, force=False):
    R = M[0]
    Q = M[1]
    T = M[opt]
    C = cap(d, e, hi(a, (ROOT + 2) // 3))
    U, V = (Envelope(u), Envelope(v))
    g = orient(Q, T, U, C, mode)
    good = (g < INF) & (g * (ROOT - Q[0]) <= Q[1] * S)
    ok = d + e + a < ROOT
    if not good.any():
        return ok
    cut = (*Q, lo(12 * S, g))
    v0 = orient(R, W, V, C, mode)
    q = orient(R, Q, U, C, mode, cut)
    eligible = good & (q * (ROOT - T[0]) <= T[1] * S)
    ok |= eligible & (q + v0 < 0)
    if not force or ok.all():
        return ok
    use = good & (v0 < INF) & (-v0 * (ROOT - Q[0]) <= Q[1] * S) & (-v0 * (ROOT - T[0]) <= T[1] * S)
    if (use & ~ok).any():
        ok |= use & orient(R, Q, U, C, mode, cut, Capped(V, R, hi(-12 * S, -v0)))
    use = eligible & (q < INF) & (-q * (ROOT - W[0]) <= W[1] * S)
    if (use & ~ok).any():
        ok |= use & orient(R, W, V, C, mode, None, Capped(U, R, hi(-12 * S, -q)))
    return ok


class Lite(GridPoint):
    def test(self, f, l, h):
        M, u, v, d, e, a = self.data(f, l, h)
        W = tuple((x[f] for x in self.W))
        return split_line(M, W, u, v, d, e, a, self.B.mode, self.B.opt, self.B.force) | ~self.B.feasible[f]


class LowCut(GridPoint):
    def test(self, f, l, h):
        M, u, v, d, e, a = self.data(f, l, h)
        R, Q, T = (M[0], M[1], M[self.B.opt])
        U, V = (Envelope(u), Envelope(v))
        C = cap(d, e, hi(a, (ROOT + 2) // 3))
        m = self.B.mode
        g = orient(Q, T, U, C, m)
        use = (g < INF) & (g * (ROOT - Q[0]) <= Q[1] * S)
        ok = use & orient(R, Q, U, C, m, (*Q, lo(12 * S, g)), V)
        return ok | (d + e + a < ROOT) | ~self.B.feasible[f]


def crown(M, u, v, d, e, a, mode, opt, force=False):
    R = M[0]
    P, Q, T = (M[1], M[2], M[opt])
    C = cap(d, e, hi(a, (hi(P[0], Q[0]) + 2) // 3))
    U, V = (Envelope(u), Envelope(v))
    t = orient(Q, T, U, C, mode)
    use = (t < INF) & (t * (P[0] - Q[0]) <= (Q[1] - P[1]) * S)
    ok = d + e + a < hi(ROOT, P[0])
    if not use.any():
        return ok
    cut = (*Q, lo(12 * S, t))
    g = orient(P, Q, U, C, mode, cut)
    w = orient(minus(P), R, V, C, mode)
    q = lo(upper(P, Q), upper(P, T))
    r = upper(minus(P), R)
    ok |= use & (g <= q) & (g + w < 0) & (-r <= q)
    if not force or ok.all():
        return ok
    use0 = use & (w < INF) & (-w <= q)
    if (use0 & ~ok).any():
        ok |= use0 & orient(P, Q, U, C, mode, cut, Capped(V, P, hi(-12 * S, -w)))
    use1 = use & (g <= q) & (g < INF) & (-g <= r)
    if (use1 & ~ok).any():
        ok |= use1 & orient(minus(P), R, V, C, mode, None, Capped(U, minus(P), hi(-12 * S, -g)))
    return ok


class Bright(GridPoint):
    def test(self, f, l, h):
        M, u, v, d, e, a = self.data(f, l, h)
        return crown(M, u, v, d, e, a, self.B.mode, self.B.opt, self.B.force) | ~self.B.feasible[f]


def tune(g, delta):
    x, y = np.stack(g.landmarks).transpose(1, 0, 2)
    mm = hi(0, lo(373, ((S - x) * 256 + hi(1, y) - 1) // hi(1, y)))
    m = mm.min(axis=0)
    return lo(380, hi(0, m + delta))


B9 = [0, 0, 16, 34, 41, 55, 101]


def fine(what):
    global JJ
    if what == 0:
        JJ = np.array([7, 11, 17, 23, 31, 42, 54, 73, 96, 128, 173], np.int64)
    elif what == 1:
        JJ = np.r_[np.arange(3, 78, 4), 79, 85, 92, 102, 120, 137, 156, 182, 200]
    else:
        JJ = np.r_[np.arange(3, 96, 2), np.arange(96, 182, 6), 200, 225]


class Simple(Gen):
    moves = [250, 190, 300, 150, 225, 110, 350, 55, 0, 180, 270, 240, 135, 210, 165, 280, 315]

    def __init__(self, h, n):
        super().__init__(h, n, B9)


class Lift(Gen):
    def __init__(self, h, n):
        super().__init__(h, n, B9)
        self.split_weight = (100, 69, 4, 3)
        self.moves = [194, 138, 245, 112, 290, 0, 162, 94, 219, 125]
        self.base = len(self.moves)
        self.first = 3 if n == 3 else 2
        k = self.first
        self.policy = [
            (Bright, 203, 4, 0),
            (LowCut, 149, 4, 0),
            (Bright, 192, 4, 0),
            (LowCut, 183, 4, 0),
            (Bright, 217, 4, 0),
            (LowCut, 165, 3, 0),
            (LowCut, 139, k, 0),
            (Lite, 125, k, 0),
            (Bright, 203, 3, 0),
            (LowCut, 165, 4, 0),
            (Lite, 155, k, 1),
            (LowCut, 203, 4, 0),
            (GridPoint, 203, 4, 0),
            (GridPoint, 149, 4, 0),
            (GridPoint, 175, 4, 0),
            (Strong, 216, 3, 0),
            (Strong, 128, 3, 0),
            (Strong, -1, 3, 0),
            (Strong, -92, 3, 0),
        ]
        if n == 4:
            self.plan = [196, -2, 186, 202, 192, -5, 180, -90, -80, 159, 154]
        elif n == 3:
            self.plan = [-1, -90, -80, 159, 186, -104, 173, -75, 196, -67, -55, 212, -116]
        else:
            self.plan = [-1, -90, -80, 130, 148, 174, 90, 110]
        self.start = self.base + len(self.policy)

    def split(self, l, r):
        self.depth = getattr(self, "depth", 0) + 1
        if self.depth >= 19:
            self.split_weight = (100, 69, 18, 14)
        return super().split(l, r)

    def initial(self):
        return (np.zeros((4, 1), np.int64), np.array([PI, 13 * S // 10 + 1, HALF, S])[:, None])

    def back(self, j):
        h = self.h
        self.h = 11
        x = PathTest.back(self, j)
        self.h = h
        return x


def getangles(g, data):
    """Expand depth-by-depth. A zero requests both closed children."""
    data = np.frombuffer(lzma.decompress(base64.b85decode(data)), np.uint8)
    l, r = g.initial()
    pos = 0
    inputs = []
    for d in range(43):
        if d < 6:
            l, r = g.split(l, r)
            continue
        n = len(l[0])
        z = data[pos : pos + n]
        pos += n
        check(z.size == n)
        check((z <= g.start + len(g.plan)) | ((g.h == 8) & (g.n == 3) & (z >= 90) & (z < 130)))
        ordered = z
        z = np.empty_like(ordered)
        z[np.lexsort(l + r)] = ordered
        done = z > 0
        inputs.append((l[:, done], r[:, done], z[done], np.full(int(done.sum()), d)))
        if done.all():
            check(pos == len(data))
            return tuple((np.hstack(x) for x in zip(*inputs)))
        l, r = g.split(l[:, ~done], r[:, ~done])
    raise ArithmeticError("incomplete")


def instruction(g, k, d):
    if k <= g.base:
        return (GridPoint, g.moves[k - 1], 4, 0, (5, 2, 2), 0, 0)
    if k <= g.start:
        i = k - g.base - 1
        cls, m, opt, force = g.policy[i]
        mode = (5, 2, 2) if i < 12 else (6, 3, 3)
        return (cls, m, opt, force, mode, 12 if d < 19 else 15, 0)
    i = k - g.start - 1
    return (Strong, g.plan[i], 4, 0, (8, 4, 4) if g.n == 3 else (6, 3, 3), 16, 0 if g.n != 3 else 1 if d <= 24 else 2)


H9 = {
    2: b"{Wp48S^xk9=GL@E0stWa7ytkOM_4*T;0AF3uU!BDZw5$^|J%StAv$N(LuSbK9uuwYzj;r+Y_~`@E_1T>d5PVP%rw6pRL{8W;8iA`LJHgs0RI5bl~on-rJ~o~g5(-TYGx;+EGvTAhIvg5R2I)x1oyTCAk1{>GYt4}=~yLVhu@O)k5!(?BBW#Z=ESZ9CgABUR=)%}4F4-zMAR3w*MaKiuI9dW@|Foj1BS_V+WdF}cM$h=PcrJ(=CfI@-iqZwi+q_<o&Ep-m0spv&*NT(00GMZ@(cg~QZ#R%vBYQl0ssI200dcD",
    3: (
        b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k;MUm`cmMzZYBJJ0IxUf3UlxX6usbA5KLJ6UWI#qgYuji`fQmvUpymkQn;CvCLjPjp`rPwa!=o@~X{BPKR5p-?En5?$E3tuQd4;EAQY=wIz`lqA8>-hScHXg{;WIzwrPARfw+XhsrzkJz4>L<^!F-hw{WMHo*9b@p`<orF^6Zy_f43y7={UwafhuZ~cfnBT-0uu}sNUL*f&#$fq|ULm+TS_uW=7h-?%mFdHvV!2s=D_NSEt}*!sMXy*O35paWxntadCEOid>6<m>z3I*z5~CUEWVq$k@}=h;|gSwf;a1e{UZjSU?JW>2<oFy}QZyUM6Rmqhk2V7c1?B3Xox=^OCGD4js%F4^WdP^-I_fNhg!4?#^bJLNK+(fP|kx7tBGik6l(+"
        b"kx39#nub{x{Emr|^U21=0VF_>Zx96FrM}UzXsG?q)u5c1RKIc7+DxoGc+XT2)b6pcfy{sSp?GOY+HyT>C@_P|fo+jDZ5kGHpL<pK8paxFdPPY3vnv6G6D{JiHOtUjGTeFc$v;H8TF{pl850~qiHA|>lf>KegnKsS-IlJ$g=TZpQsjyfw%ggKgDE<vT>6)b>T*2}Jujp^PC2^Cd>4~vKN{>_ZZALLoc$2!C*i1r?XpN2l%X}vtJi#boKG!zvRkXZ^^+6uN{oi!%+qo_5w6*@(3%mbbKw|xa28EmW*SC!C}aUoWj+0|*icF*rR<K|X)kaL(HF<dwo3ZhDVtH2DF(o+Lnz(!z+cas$b7NyGE}O@%MCaPhS`d1V+5fxXSChEU~KkW@|c#3J=qvbUi{8I1aeh<W05AvZpP@Q"
        b"PNljJLli25*Xp(aFm#(<p_i5|oieaAPWwM#j?OUfM>AQktPd#v5JnE&l)!`3lMy9lrEcV@M(&*MfAdmA@o8eQ^06-TRvU$kl-s@X^UDD<z(w}lLIT<migDA+9qU4+MBHCY%a?NdxroE*X724Y549W-F|O?vn6B85b@q#zu;R&et~Ypy=dx(G8_bsVjL4CdB&`jyqz};NHNmTd76rln&7mZNaU+6U0B9;g#tw?9kg`ZaMHg)QEZ&a=hZRCoJLBSm(H0gNnv}-dM#@%&P3Ma_JaL4(P7Oa*Sl2%DJ&ra>Z#_%NO;F6!y!rrgHSrdjoe%dh475Ck_4@sWq*g`C5%^?6i#t;Qcl+MKz(Ja4c5iugo1=Xx7~t!V2}3==zxrV5GY$J+XP4nrJts*BB>=NCH=b%jIu#KSadySS"
        b"L*X25gBT<vX!x=cYFOJCe|?cUGLQ;GN2`C3uQ-O15@d=$vO^5F8bv-2E4RL-_x<UbS)gFw-mL?B(^7Ru$!Zv(?31&nxxnXlp0oyw0a*RZgqf?nGx!tW;d|jN>eLJO3RcB=ST9bMxL7(vqx5qhk@{Q}9X-DiO_c{cCH6qJt1>>u`Qo2tj%rvDx&ty1bAN+^M^4IGjDb`Z$nW`FoJk}*YQ4QJ()co9VOZlX8MXg0x;Uuw2rpo}PEoE{K90&wmxq3c*uGtCt-@gd?pr4OIcDLX(B_M29LZMaJH$9UwIRE)ps-+4k^d^0zQzn#jm&IQZNAKs{!l$x($`Jog-vxmCbE5I&?E{6$NuPGU>Bl`&L_jnRRTIW!Q?KlLhmu}v8szKnpvZ&o{lyw8F`VuuozYmsn3VDsW6#l^^+O{"
        b"+}Vc$%!!k?Pef&>SMm!H`@(f%+?I2R4|@R8n(+#NJ#5EE<ZqT_e*CID$D1Pv;@}Hzn^*{eKzIk$CEO^ShV?CCWpCeMg7;g(ircQoj;OHZj8xW)o(UazT%GR`V$mv|oUC$@7BKom(FOWZH4C=8N+)&sE=y4I8O|<9MKxhTs02mliW-;qBFM;Ew$M!4>kmxv>SORLl<)H=e7%rQLw{yQ^f_!k8{{b(zcn>XXsb~X7cTPR>d@^pz+$^Vr|Oho1y0H?(h7a_x<8b(`0zfn45f{NA%F;$KJYqMlTl=`hr(4d1K|&f)6@^$;4Ga^lF!@@1(|noH7__J+m~2*LQiNd568C*s|&6SCW<`+Jas@c>CoMT0iWKChq^*J3E2VZ+}oZb)j?yV5XJYvpK7uTFz201OK1)a|J8my#P`Y)"
        b"Uwv~di5%SAxl|0KK-mv-id`m9bJc3J81MlO(hL%QV0eRC*D#dkQI>-_vxFF{M?4eTTdwG{$*fc#4xU-~yb`;<FU=s@T|UMD%H(b5xM>;z&8#g9>Hg!lN>j<dDTZ95L_;{HLHegV6tczbqKIQ(Z^)OJSSru|XS7i}q~H<Lt|VAdeka@YHK>zfg~uLS_&9!(XO`PZON5$jD@84p18n0)(qrOpsF-4^q&G3(XKEw_`ULW5J3mMdkwbtvXn7^WlLnm8!o*NSPJ}j-g8K<zY;NR13->eN1qjEQ^RFNS9D~SeHU|#HM&LNrI6(Tx#2=vejl|1zT+48q+jB`&;oYmE%x}fNi9@4=Ff@MUSq@>w*{_22);ZU(<fV?wg`IrfsjODgaw9G%HLpFOG7GcF#B3`sBj6Ok0i8r!WYUe{"
        b"Fkr=P#BlA(0Vwb!g=d-+5i^;dKZcyAl;C+K2R88CXM-{o^{exOR)a3dVEcEoEj5?v2!du?#gl|oo1!O$Z+oAneGcP9N#r23M2-%DM+Q`-OX_1FvF#I#Syw~I0)r@)Ng|y2u<eP$?`yLar@|L$P=kf_f4_-sAw$!Jw?6gTN`^iyodtv1)ZftD!E?T(C9!Fyu)Jjoky}w#YzJbtpp>$!*P9?yea<+FoG%j}uB>9qrRtOL;#CRzC^i?&px{UUY~>-LZizuy`0luwaHD6Ub|^{3>@qASb7f%Pvnm=H?luIwj6KTyOw$)75+yv9bV3$+UNKS{LwMCL^1Fc~1yt-3bCm7N=OFUefukjycVh1rs-EtUg^@LOIC&YCr2nX!TMFnp+nmfCIK0XfmzOTgkFu*&PqIoWGNFjS@;(d8"
        b"S{0t8gwZ#ESGABXb0(1B_s-?*3V6)OD(3+>FnTZi?#z|8!bI&G;Ea+reCJ{Gvlqrrh{QOtqRu%|G9(r7r&X$A%JH%+$`H<e>Y(`ut{M9fY#!i&rJaE-%DeeaBD7=%cyJ^Y7_(Db;56GCb)3sk5&S>13N)g#<@a%gA4C46&acL-iIG57K|9MG7CS%9m+sJgp09SZK)eD>?!URt&d&QhATev8Y6K|^h;6u$yJZ;I33%gG>wvK;%s>6HH&2n0=E;V8o!KZ&tzGQd4IK>1+S}qaP6W|UQ=5X<Z-=Q9y~{1@^$!)`Qu1qgo?mF|eBuO!yY7Pb<Kq5H1YeY9o&w;Adi(s}QrX3eHbq<`)xrK$SQ~~1I{rQ5g6DVDZ6EH=I|dD!dj;bM27^yXdhf+W3$BoE4W<>Eq|+aByFMIl"
        b"63kHbsHf9N_e&Xljkl>xh(o5DqHD~vS(5cbRd}TfWa(d|Ln}!$C+7|Rh0&^#v0JH<G}gw<Hhdc&)ouGqF4X_#L)(*^D1Jf8+>pjsKCg`@9Oa76l}3`I7$@{)xzSxF((cJdsF*}?Vz0ZUy&E)&aF#S9wE`n_0LkS@CfPL17%#emlxfslOevqktJoYJ1(m*{sSS=zDEW*bUbbD{(}gA)Pn|kPFh_*s$!@4ATHB!D|DWB$)qY7i1DzSJHi>FmhR%aQT*hilRU)S~&&U`+_M^ju6^y)xWG6Qm2mUPi5j9cZzlu|-%n|Z-S1l8BQS|_iYiniUD*a8RSOk~Fl_`T@c$24E<MhB)E1srm>HE6VP+`1Q*c4B>WT)jg!MN3mS0&hk;6mWr<OuvY;9sZBe5w`GFlWa+HL+d%vn~Yi"
        b"Dk-Purkf()HUJT!raq0{w}nDeUi+$uR}BODRt6esQC}g}^DQ=}H9VOH32V|p?ihXoJR^k-8}z|DGj&5#50uO2Y5}SYePkJ=CqeRO+9O(llW})c4Hq?NPwbXN3F>OUQXLPXhi!u8wn%2<kZk+iyKz|IzbMaRsnT~iaUHR>lIdCfa_8S{1dJy|Xt0@>II&md$yaQtKj)T+bv?6LIqX^hTw1`0ngb?orYw7X0kK8|#0SXlr^7GPL24Z{CysK*DEm_SJ}%UndosdX#kr$Gi>IwhRaB^~qhM)a7hV%0esih8GGObKf^SqpDJ|k>1Gma!C2eQ}1)qPQU_^i$cu;}APmrfz0>B9YvCPf}F;NUwR}c`AYt$K}+N-#mS;(I_bMTS<xS|}$Sk!`0ZtjODDodJ&8cpRhrmJEtq&$T1"
        b"r;^w=WN1M4ViJNJeXuUm1a6o&53vxgQDS~cI}OW;%p{Yk%m-Y;hZje2FVDeolW0bLiw8ZvN`{eCB+b^+G84aMa_;~X+!#3u2HkY)iy;lv54erA=mU%NZ=pY^>#sQ<8}L%EHyVt7R$ASd<LM5bH>Ivw^&tU*jT`jYIaW1DG@?_~vBOI~Y=1D*vMW0W)RZ$l3^PXlDY0@=aXH{k;X!n{g<@dZ-%7%1oI$D_Tk?!m<9APX2eHroS}3)2EC&^KV6X}RF@`W_5PD6YGXj8Tn7AoD5MIc(F>kAnmo+3J&WUZknRD{vMLFB*yb@1>(qO#9wRQQ#wD&BVcR>Qx#W}~eSsENKC8w_n|0*GNt;4^203+TpAx{@iKCm7n!{Zeem|nMw;*4|jcKG_^0wItlw_x)EJ%y}!2)44==h~ns"
        b"l67mEujQo8p`mMry~EgaS_|cCx0$}hpJv*eWa!OpTIEP@N9z(P9LdEBENuuBz#6z64%mj)8$H2)>tK2FDF18cJM^d>+^8i$`CajMHGuCO*0v}HmD~WqiWi^9?Cj`y+4dpV!i>uZQKdT+Q&4u5<w8xvFey5NA5m{xc(5~mKXKE24UlOp#}w)6iP6x%>x>x6DgYVzqKzx?C$=n`|5UqXD|xh>^IBOof1tFZBE+%x&#@%=-1fpkoL$wa{F<4YXI2;aDY<`R_>{kK1U#1SGjz7{+O=SCSylCQBg(8U_nn=5LjD^nDB;>B4@XbMD`AH@|7E2Zs#9#aezM69eh0zQq2+0^!)~zm_g%*gW<F2!ksMa}9Z%7s^MG+M+$}SPe)lvUL1Am5Kmgb!FV4j>Qsd0>?D$#4tO-VLDPYoP"
        b"Mhg0^@HGk$;Sw<7#fa^uDg)pPQMZFNl3uOlyKLhSZmx2Urwi$4QI71#7?Ub-=A(b=<Am^tX|}!GSVjs!EpA$-y9#>J>e{^&U<cq&7sG0Qs&J_rF8K@@AV6YeDukBnjnaYaWsRBR<J!(6`vr#_`?UiI(HMhX(0*v~od0#ND2ahsyTHpI!73D71egh)omQP+I)^<6j1F&%^06wIue}@=OT|SQFBuJaUj&ue2lFH=8o0_q^r%`mA)s0$*LUUd_@0^>Ai^$S;t|o{(=JYkRCcSVku8EfA-|z*T1?+GVpvrj8P90_;*366gJn6K^m<mSAE&|h0<{Qi$*Xw=<}XYhMwC^ktPhTT8q1#RYS^j<xlOed|6fxEwVdOKe$T}C?MFmbdneZY(-TOmsq8i+v|n{oEoC?o!p?m{LZ_V!"
        b"$=jYb2n@ZJDJm^2+PFL9g9;>w0hn2Cl>|)<UG8s<8a>h?A;l!t*H7JP%-9x+J><T_qr)CYb`vc!A>MV|5l8eLi%&kBv<qqXgM)X><Kp>ab8V)l#u*1$`r9op(niV4q~*??$O!v-*UY%-zO@h_?`h$QPJP)8{wyHhoWqfibX620+Z8@Q^L(;X+4`k$np(?atfeEeZ$2X%gIkh_j6WT=b7=CF^|O&h^5`KxFbvrW<aDs-pp^s{s@~R#vl>Oby@Ix;y_$2-OfVg2FZo4V5+%Tesh%S?hWw_)VA7{N*%wOj@>@k;Bc=6w6~U;y!}+Ji<hp2lCNc+XBDyJFZF6!h%nC)M$mi^1;UF5w5ACG-jX{UN0&AML58(pE^@L6kZe2YJp=~)fGVEO4g|eLE-}&3I-@cEjo;|%gib;7L"
        b"Vg@N*(Wz#<AHc}$?!5j}OnwOoG`G7~Rq6!vy&-L2k2m&B!)kJ%KCfPDTEv$p$ka&(a=l!##JL^Dre4Ep3T2n|CW!y!z31Yb#DM~T&ye~}WktB2#qRK47(ITnpO5na*Q%A7E<X1Cm}K`Sg>U@+u;fO{=Xt$c`An8g!O#$XTpDgbd?x=f8@}SlJ4QF2WoZ)-sb;@KK$1`vr5>XG@xQQBG2mFXL-29GcgFJ=*3~o~bnoE*d}_vcptSZ>BJ19@+4udER?oedYk;shMJ<iyDVep64@J*+O1<XXO84GCo?r^h5l;|NjDx<}0mF%N1cGBL01sIM$Y`VU2`O2$O4gzfA|<_+rQJ;m<r(na711)!Sv%;*-al;^O>UjcD(|l5_IuJEAtBxZ@U=e%yYz|g_O&9@qHmoq=L~Dh&^Qp^"
        b"zm9F98L5^Dfy-!OVBpd$N51kl18)&;gnsqcPKO#oC?axMU@(ofmX&T;Qi@wulFym~js1);<b(ks|25gpM@yjGJ!4YQDASn{?7dX?16iq0_0`K>)SK<u)wwhI)Ipijc>S+|KGzSQ1vc4u37(eyT0B{7%uh;&%jR$F9$nN?^;@^_lRGcuwt)#N?Yxn+B8F9{LsU>O?y2}Vay8tkDnh!xoq##(7oyVR+SaY2z388FD3Abb>N1pw%eqAD>mWcXuK?z(UA7X1ph^<;&g6qDNxGwq^j}8_({Wrc_Xu$tDz$kxq2F47o(m}E3@xmgy3v_2DQeqk@bYMRC2peFU)&`3725y2!hW|BI?;62W*d7SfK6kyb36b57-rh2smU}<00ERK+N}cs@Cg?>vBYQl0ssI200dcD"
    ),
    4: (
        b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k;A1BVwg3PCX|~AT4l5>rQa)!}^fduXr+b2A#2y$YZ%&BRzo9~?-epI6hWVEIF&{0r5Tp^g7+3xA`Bh0Jo@<)GNRcB4lZk~TYfrxK*pJ=-8@9b<Ifod+eBRBm8tP>FbX-`jY1+zXcPsTlS#{l&Haf9X&wFi=kmxhZ+R8;+Z8u};F*bQq&7x>6=jW7>HCGrUi=Cp>a02x`+9fSWf?bGFbC##Zi$-nH4b>5MrVe5Cc5A98J^=GP+*J?b7w95yS|pee{V7H$cXr|F_o0C=*V()eF0{dDK4E7KiDPqF^)+TnJEf_bvAe7bi|6E(ZJt9pW^TQCW%Es@!LLowR}<qA)C-)yXaz{}<D-X#0%M&i6hQb|{jaw`{MZ34I5Wvyyd^nSwj870"
        b"T?eLHJkTrGpaY!Qe90hM^YpA{w5$3som+L-c}KskSDjgXEVJ;sU{*8^?jkTf{NhBd(Tgc@`A{}4sPo+5VXKWAJF>O2w+wrx0Y{sz`Gv&PuAKBEB3M%lVn%z|^C)n~Mywd2o2ge5?nEK^8Lp_(Z`9_Ee~*Gyz~@lGv$r^pWv!olbzJf9kX)2{h#gU$>^Xv_!ew_MjyMb2wR;iZVn0Lt*M>}}u#HJ=*qkT~lojNM^)g9Rt!i?ZLpjpn4Z|1V!GjNrsl5}B!~EEt;@i-YDv^C-b`znkXQIKRiR|@R+#<@PRqLiZi7YXl{n1Du8!{=lXLV7qp$SuiT|To<98#7m{+r4(D2?AAtS{^6D4|dZwF4?0eIy!qI1CruBX=S(wa);MFq)kGoE@^q66?#F$c%S7+?Dv0XY4#j_(PYl"
        b"L?RJ8jIxw*SX;Cfhq8pYZ;IduW_MnJqWbqGwrgsD{1Z^>iFW-8%BoP|JeDMkTGw&vVE57Wx|@MsH&r6}Zjz}DYRK7bMR0YJ2KnC}cs;0r;!@&0zV_B;`)!jep~-(fc~4TL&h?3E8KUco0(}~*VFtgQR>hgL%yf~sivj$p>Wvr)3}Zhsq=Up?o8>4YD4AhAR3!m?dXNi!T-9L(8W4vm@AS)OY;b7hxXvB*!+&8c*`A@dG6?SK8Q!U`f@%Eo@y;VR0KKB*-~`mi(}Js-Te~n6?hX-c>;neEerbr<U~a%Yn^cu;s5Y@BSkNdsZY>5%0R4~P?1iW179vYN3@;iVfTE^15JMAA2~<;ajmb~VKk>SxjWlpLgA5%odYR=Mbbq>%#st5GL>WDjYLta+BG_~M0XXJEngbI)DyAJW"
        b"Siu}E*_Co_n<7TBrB8O`zmt&JNJUr%6=8Otz#!li5N;Gi5L-<ELJQ~c`_;1dYLf76;tht`&B4Jg-5jmLHsTn1+H@FNWox6U8^eIqd5+Hc6%&$H3>kivyL>_j(sZ#S4I>rp!~-zS5^C5OR`$gqnrR@?Lh(YbBeeU@!PgR-8o%xJz{fBV#8xuRVNq`6@vgN|J~X9hvX|7_nfzbM|9_%$G8#p;oNeUj1un8jL<|JqkbjaJ)@1DY2|pe(Q1Ck)b`Gx)Eqx0=u`=tkhm^5P<(}D7`SWzhs5lKvi&!%A4V=1Ysrdw?#6|plopB`B;L&VVl1q;!pkVIWjq$|5=Ui~v`d=OEzCElqEs+AJZR+gRmMe1U7MBcWZVi&YIkuW{R6|3A`8p1DF-TH)Ji-UQc23s?mifOVnE@sEtm$Wr"
        b"mPTZ|loI1DsupPGsPB3MB*o%%{Gch_fj(?zBGpLU$0GPm5Y*<vRb?0k58&dlk*>b$uxEgM81Shyj`X)G06^Pxsw4p%BI~TXEucT~5UcCq%rNux%x0uoZ}lB;ezb#uD_^MC{5X50TGj>6hsF=|dGw2YsmuEHu0HustS0u_Pi`H=HXrD%RTfAo5B^5$O0K4lptEx0#n)%;H-4^00Ko7lR|^Ime<<kOdN`Uhv5drI!50)Y6Hw>q(NqEZaG$^<{A@E|nsuDFgPLIb&<+zv2=rDU59^e({h&_5YN?LdN!lC#M<r<WUaQdCFEF5@)|h%L`NX#qu>)FT1`Q(p9mzu)7!Lc2&1#9_x0q##8;TLt`h)v6NB|!Uk{w{e{)Ft^!*anuiW(q!vZZE!1A9>A51GP9sqH3_=45d8;RHaO"
        b"Oow5xNqyhVdeC}j$>#IIvK@y7a8I4ZqRUO#Bd##F=rzR%Y5H2Si<;-mlW{gmJ<|(!#-WkGH2}w*_FTZ>-gos^1VBKEttGO?X1LUSJTvkTgB<9eD0yPbe`<fzz;Ty+cVMKwtmKi!8QyFMSlp02xOE}KNzKDdwa+NIofhH|Vi)DQ(3uc@|E13VW57$*gJ?T5rqBo3FjgL8S%2LkngVEUJiC&Zy@;gSaMuHZ93$^1*t=jVM(qO`Q>*Jm+K+jO0FAz?49KUT5i&h(RFTW3A-5k32}H<$&nqiKE!x4LUw)aU{L^i+#0xDl!qKsMzHA0))p`2k`F0Eq70#L*Y%x~f83pn6|5?)aFCb54f9h~^ec0B|8g&=KX8YXI3co*q1)=?PQajJC<7RZ>0ek}0;fX_JP2THTzVYMVn6Gnn"
        b"#JFsda9;X1MQ{S$Q1)ff(LCVN{OZlnBq0HXL|Eus;Irzo$DA%4vt?65v%PjuZu9JAjKDw*OjBY91wk)pebnDM{T|J)+a_=#$d=A_=1?xNB&Ml~|Hyt5o_&0IwD291cM6;o?VU*hv6+6AQpR<$SI7<6y3v*W1Iy!HkxSN^tNzs3YxrX6=jCdY8Sz-4feHNSLewskH6~Y15!||v<8(~OOO6!yT!^n(V%)}1Zp)jf2RSWE8fJRXW5A>vtHCtsJ7#t5dUyMH#FgZUo`JuqfaqO0LTpr<byYJR0<`2frP>JYQirD~p*$)t_&*j{Q%r%v-Y{9SD?d=6Kgo`AB29iF;t11_hNioVGQ44({fq2Wx92Sql&_J8=OobpfyZD(gVU3czs8eLgHe}*f=32;zHWYZwJ*CGD5$=*uow8>"
        b"e>ijd2k#utX}T!~_#{%qR;#~JC(F}vRan)q<XLBTdB2e4b}T$&QtgeF?%RLc?e{smR~mHMNZuC@A7^{pTM*PtMf0uLC^hP3)(^ED?q13s<-+IuwrqHG`~gX=K#rVAk1IvhUSsGx;;}8-*fjPfD?|UlQnv?{xNlVJVkY}^>GMOm!uEVw%=XdQ6GqVN@|QHKCtI}C_7>z)kV_HA!RF0d=k#W2WG>Ai68!MY#<ZnVs6st>dcy^3#{d8Td)YGkb(s-C00GhysKx;R@@@scvBYQl0ssI200dcD"
    ),
    5: b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k-~gZiE&u=kfIp!S8`+M|t5qd6)*C12es!WMH3r#@OOy^T(1Km}AP3&Mw<3^AW;w(F00000^=>NPBEi3c00By&0RR91lq_wSvBYQl0ssI200dcD",
    6: b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k-~cfI4*&oG0E+_ZLF6CuA@x60#6SQ5{bwbo)Wy<>00Ap9!Wki+AGY&-0RR9100dcD",
}


class Routed(GridPoint):
    """A suggested choice of marks and cuts, verified on every terminal interval."""

    def test(self, f, l, h):
        M, u, v, d, e, a = self.data(f, l, h)
        W = tuple(x[f] for x in self.W)
        U, V = Envelope(u), Envelope(v)
        k = self.route
        P = M[int(k > 0)]
        A, p = P
        C = cap(d, e, hi(a, (A + 2) // 3))
        q0 = ~self.B.feasible[f] | (d + e + a < A)
        X, Y = (np.stack(z) for z in zip(*M[1:]))
        m = np.arange(len(f))

        def get(j):
            return X[j, m], Y[j, m]

        tag = self.pick[f]
        Q = get(tag // 4 + (k > 0))
        T = get(tag % 4 + (k > 0))
        mode = self.B.mode
        g = orient(Q, T, U, C, mode)
        safe = (g < INF) & (g * (A - Q[0]) <= (Q[1] - p) * S)
        cut = (*Q, lo(12 * S, g))
        r = lo(upper(P, Q), upper(P, T))
        R = M[0]
        if k == 0:
            w = orient(R, W, V, C, mode)
            safe &= (w < INF) & (-w <= r)
            return q0 | (safe & orient(R, Q, U, C, mode, cut, Capped(V, R, hi(-12 * S, -w))))
        Z = A, -p
        z = upper(Z, R)
        low = None
        if k == 2:
            t = orient(R, W, V, C, mode)
            safe &= (t < INF) & (t * (A - ROOT) <= p * S)
            low = (*R, lo(t, 12 * S))
            z = lo(z, upper(Z, W))
        w = orient(Z, R, V, C, mode, low)
        b = orient(P, Q, U, C, mode, cut)
        return q0 | (safe & (b <= r) & (w <= z) & (b + w < 0) & (-r <= z))


TAG9 = {
    3: (
        b"{Wp48S^xk9=GL@E0stWa761SMbT8$j;A>h8|6Kq8Z~g!OqqqM@K1daEIbl(_k|^e*h6nlX<Q{_4FU2}M0ZXxd$%=|iFQX0Ff2QM#-d3FcuHe=J&;b04Qq{92UyT}Gu&C7NrJ`)GDHor<v}@000#ZIg-RilYvC0m8u1~IH=oDK|5P8xq6HTK<#w|#Tn>fC9ar6LO)C;San1PoJJf4COW3C%jv7XkQF!i%vXcOH5yUI2sa8)^(ScOUBB8x3bSO$j>nAwVd;=R8|&#`k{J{G<RrSfQ=*heenO8X{W@`MG>tk<`Xol@QKv{#&dfoIv!HHO&{-D#-)h7%rh6dPEK)4F9-B_!%nOnA2%{Lh3^pShKe-lON#a7OShk_`XHG+cN)2219Lw2<py#JN<@41tTTp1^eWNoanb+3<u%"
        b"5#f$HD8pg9HhMO*)GHh+NHXA9TDHMw5Q+mj=u4i+r!Ga=!Xp{QWJJDnzx)F8RUBTeO}N#h3X~KFLy`wTrL;_?-H{DkAbmZR;ZKegKbA0VPny{A@9j4M>(;;%zhpOlrNN1)&=^lM>UnGt<gG_m)5nCs_Ld_G+$^SI%5Xu2NI%RS_P!|wg-bCkL%~#W+=C22Q-0SoACe3nbOsOXgC^%VC1RE9mBBiRG$y3pw=;SQdIl6CksJD-Q^?m9yP#ocq@R<YUsqxd&m?<RAek`>wnT!;0>8bd!C$$yz`tgLNUmH?ueBN7My0#YS)JB{K3OoD^@rvx!KPEBT_zziW!$CmOZLP(gNmv{G)w-KOfflLFmf3=;^!D!$qeH!;3!o{Mzipj=gMuoU{3kI8@98EY9d2F>Zj`HeDP}eOyWmI"
        b"1YDxmRzAg;!*yp){8EL$qM#ypNMvg9i1<wR0OW3=E*z<#pGMY@75>yL7aJ{_JFcEd$O?Cjjx^RtoJ_USX?))oYt;=+zhsxu@#3H-1Da)u;Br0;Rj=3pJ+Jk+p2<SH*SuyiO2qe#b936@y}7FXdyl5KcGi3N@{NGC(LC@b=%a2~DO`#Uz8L4S2=-f+QF%3=R!n<!MobdTa$%NrM$N9KA_XQ<mny42jB1FrrSEHGHgHGF+S#g3ZckdDS3WcliW}DEe6b|pLSbDoA4Nj3-Y83iy+mb{n(VF~zZMD%Duy$W=!VUMwc0CqYln?jk#vDsbX(jNLKtrbuOXX_%Q<dOQG?KC?Z7^@F-pF|=`w_<Qy-odcUB8aj%k=}JzV1Pdzr=r*gjkuTx8X6E3nPV9~+1)*|PMvP5?RhkP}L}"
        b"NFlvpL!F#MEEV0y;`~W|Ok$rv?%UEyr;3q~&B5FGPhv;~v@tK77OpQc+C$U5K*1RlCKX{u(NfxU!jjwLHzXkBNpzWMfI+IK-6{7I3pI?$L?y{FmM%Vr0b<v5PZDsmeiWiLssV7}c;_5JcMNKNfK3#9GkVAN*PekrKIEF#@v714AtXMa6g?v|$Sk8Z<+~b1r+t>huIfC5WtS)<lt!!J`DyXAoK+;DhYD2_-(6`@Zzs~-a7kF73H<|(E%iZX3SuUXlr2F9rq%>}J!(Qk7{E8)($%j=2*?d*&<fTasK&QZ#`<Q-W9h<Crx)nu9>;rod^tUhvfs4dV)8KHL4ywdnjIM3LV+2MFPcbtB$!GDmZ`%F9IaV`cz7%i-$hAF5;Mz_(u|s?tjSm=d&ZEHv{z3}CBkMypeCG{YmsiF"
        b"Y+jL8kcjB8ar`1r?dj;s8A61yNAn7&JO5g~kkvHX_PneSBdR`P+_h+COOn6G%L>g2gc{q*Lb^)<c<lM-7hi%Vm|?w>)E^jvEcv7K(=<l>0RU_i0U+f6XYv*ueIGS&FNtocKnp^(p}<tj&B1&e8y2(n$`H&Dyf`q1OPJqxIwhq@IWn!vdwU@Jms}LXa~*+4W|o{YLx`%mWIJ0HQ*UMSL>VxKy@2+=&x1_}-SDUEXcUCducyo${#9>vzFw#iD!`t`UVc5C1!5l!dhn^=klH9CiuA+kP<Wsh=!F^b_vf{T_&n^^h^J47Ds;uR_)W`kgddl+AmYnFP}nD+d3!T5OFl(7ES+qBYX}r5GK!c_np&`|<=+0~83hclYc6G`A&H@9q6);zf)&N#7FNTd>}tR?MS;WVnnC3C@`D@x"
        b"+kR5CA)KR0TacQTf8=0bSAuZ(Av_cZj=#VtEh*=_D!X`zkDMK;C{JCG+tZ<L$*l_zF6jW3WI|-vTvzqJBk%I_)1Z<&Yg~DRk}^!@1GP|ClJjA5uGrN?M+`a6?u!(Q7m`~cnk$Ebu}7=ERFWt-{FBa(^%jU%FyLq4^od|jgVi4$vS~UDCO4_bLOHMvy}}MwsYvJk(za%~?!@6vcz2Z|9a!o5L~2P0@eBEOt*)9gPK}z5tPGP)hA;sK#62G+89_1zbBJrVg;70c%dN}gb<H>f*{ub-e=J1W9;%C=3B8MPw}w1er4fW{K~A<VLt;Y~XaFOeb3_o_swIzV>M=WMSRp)?35wD!yI|+I0v9~XNQs&LjnK<6;$PrtSYw+$(&-pd|C>H`x2v1~$0W<(|M<c@c5~J4MKN$+n8qSx"
        b"Y!Nlf<(y%dlk-baBTJ_PcBf^GVmY50yu;|!ZNu|=I@nv4{&b5^Cp3VxxZ3u+G|Tp;Ze<=S_-ytnAp~FheQ|t+4~Z&YxzMJyJj4B^fq5<y8;7b&b!kll&b~z{xch=dauIa!qKd$_kuh=I<Os}{)QPRCSd<L%De`JO`mN<wu3UcEOGWQ)zo9O9ikM7k&80`Z3+>wf{nyh2KeD?`AL2G=Fn*;W1V+nHxZ+5RB$nobR*0X+!_~ZPL_cDK3&Em|Hqu+@x~&|u-qraVQqb|R=GFC22lLw?h>c{EWUa^vrt^C?I{P(pebcVzfc}@ulPS4-+GAKkBO0(=WU3+3Aa$*x9x&<0oYWlm_>W9O_=0Sn$d~ltX5Q^uFB*)ey_-YN5G6B~6E$v7BQzI5JuhA$eq7vt1s?cQ<uSn6`lv5j"
        b"J`7k?0sdZ)*Jx8jJhc20iD>Q*Vv)Gll9PT{O+p%rk<<HWtRSQPvW(%Pe;^@rqVx>FYQwoI1?)5SsUuq{4WWB?@=7CCR8AV_)G<Jo<5uWS&x0B`=LwIlmj?j7o3-}M8R>cwml^@pPJmxAveVYrkBlsN7k|QR`L3sdMsPOYIjj!0kCcRViDkkN6rJNB?4N)TxHAPGWf=8bV68wBD;GLs=gIp-z}57dW?akF>~S#YP3XIlip8^byN<JP4r~^0Q4H35`E}Gbw*;r+ZJSfBJ<G?WSSqS=xL;;l8`e~!<`I<%qVZh(no@A&c$gK5ERG4L#n`cP;DR30ulhx1&6A^nt}rrp-a*Eg{KG~x;%srr+oL77liif>yN>7V5vilroCO(_mvFLEmyL$;wbP+EP2*5v!C(EibVZ@l0@)Z<"
        b";H59Mx~tgH*MUK7(}RuhgKS__mMqi;-e(M_);Lp;nzbLTz6R*k(aIJT!;w!30ZYwhBf0TwwKYoLUs@9F?aG`@&APj}Ph4;{iQ<plsSYd!Yh8knZ)qb-isgVzRq>V{{0=Mv9P4+v&C^ipv6yf0f#P3>S8lt})#W}29i*We-9o4-gIN56!*7s{js1(N2nWqSA)TFMzcwTsyJG6)Fkybku~aj`t~d|8I0kbhpMe$B_$gGIQLcT~Y@wI259OyA>3M5)vlw(>l2EsTnQQ`d%+_Z4@>w>CTpY!SRq!jri7K-1$40<9us<6|?+jpKuD&>DsNkb|o~eHp+H52Ygvr*F1Ry&7lwC6%_&+pLNX$Z4znfdMs4SfRr|Uj|ycVYdF|rvlKw*&(_F(`)8Bs)_X^Bi3#i|PXZ8Nx0PT8I5"
        b"J(`=1?Q#pQ?X{Iug==-JN_KE>J5euQRLw&zpbJ+hJ8)g2;;=9RWXmdIj`Yi_vaf_G2v+f6RPIeh%3*5?l?R1$BA9lx`_NeQP!vRQqj50xsk&U2MA#dGbpyE|elFrL^COjPZb^Nm8$3uCC15`c`2na;jfK{}kh2ubm`FeiW9JGhE74#i0)Rr1NmSnJ>3yvGv@)hwy9}ckcB(is$&i4hE4fkI<&FoCHZ<04=4c(0mpvug_iG447p3wH<wXhGauaPK43_%$VQf|n;;{~udz;MdTg{HU?##5v2jfyYX{3bNH+MZgPJCpD<=bi6v?m|$sO}x*k{V6a166EwHTp#Gm!YEntguXgd;|y#k0yMi^pxRHIa|f4m;^zj?SZ&gCNtiAEE$`t$Das*;qAAKXVV^y!0zYAPWRhvIM;Ck"
        b">~Qp}>x?Sa1H6=*@*RN_ZSlk1m3`W`^3CU80sb!YpAx>SZ-@W@M`0kuVkm)}00EmC+tvX9CHwCGvBYQl0ssI200dcD"
    ),
    4: (
        b"{Wp48S^xk9=GL@E0stWa761SMbT8$j;4z~GI$Zz&Z~g!OqqqM@K1daEIbl(_k|^e*h6nlX<Q{_4FU2}M0VearU!)T7qlKr?2Rab$_rt29z6aqsSE~m7@kglhw>B+W(9UdUh7&sr-Qz^_^`_xltL{#m^XR*4sXcl6Jsw%MWm<2Qhgr0ieKyh&t;Ij?S;h>vm@_#C%qaUu_h844yL0|j{R)^;)ltzsZbazI@*|tncI^f(87C1O7C{;*Z6b!)HLgD5;|VofX_RJL*#_66!sBNkoj{&krWqmgVpmz^6Z5&eNj-j9S=V{)t&holCk}Q0$ZRdJ=c~eCPiT=&@7&F3H+0zsic##c%eLzkCq`E6%%SBZw0O<*5I!0Z?I7-7sf)Z&o>xk|1dtPk=D>3l3M3O2OY_<7XRVh1ocQmT"
        b"i@^F+Af<8~^BKEDt{Ys4fFkW*(N@kNSw+>I*q&{d=}xJW!%X$#<WNQ48F<=V?ZfJfT2YIa-Lq5Y)CvnrvK0|XT&`VUi_7SD5r)DDq?88=6iCTQ0^T4l=PzyG2o+5<my{#o*R@|sJdbB2%9hX6sPOkx4ISI0A&xLp76UIhF~|N;nuLLebzXXKg;VpH^~d|QDmdMBNk|tnXcQ^xqTbiZfu|fOT|-yNh-<)3CYU{=yW5%Pzs1i{7T^9J2+q6qmHV<7WwRS$272-uy-{bz;g8Yi`&n>$bikn=9>B%khkh{A+NuPRJ886g&}B&iLIL`Xq}ZDSRA_jeYNi02xuKR`HHiMK+Cd*8izK?QtqeyZzSgiUDv*dw)GA?2re3WI$dq^5v4Du^KCreHdi-KCe8`)ZH*{#O6DmxuCQPX_"
        b"mBz@s{4U*u9zN<YN+90RcMcvY@n2gQ>hYc7?T59IYGh0Xnk*w*)jkx3@PfO-<x$c;szij7OHXtWGJT4|h`BK{cgKaT<+*+<o2@Q$myeKaBKR}8C%-F&5cn)zezz*n?L#C2Q$>=*!#f40HyB$`f2F`CF?&Vd%-6oIMIPfKQ>A30<(H<@mGH~~y3DbtyQR|=9;B^p%9~r-eGw!JUgI*RBB+jIOH=!Zy)U0p>{Ihnc1|aV2z(S)&_U1k=uP*-)PdSvLu|w?Uh3%1<aKl>;F(%_#<KTx#GZ&+5>e4bgb%nlkUCj)%GTI^T_r$^y}xP6N;37?#NAVJwtVW&X^u+sAcbe#k~>)52bSbjro+<+yR5oPDot{9p8v>(<blCvncbD*iP`^NNPM%p4Ktp-Qc{tH3OEr!;fejT#j~7S"
        b"VSEE7$R&KpjuV;;#ZgosQY>&wJb3X1N(EQt5&8!m3;>{@%Q%E6T0PyL>Z}&u@E-VPAHf`nV<P15Hiz|a3juGCc>09LF}P_@bJ5V!k~cM;ZCn<gX0p)zA(OyFg$=7l+tLJ;@F0d;j3xlOB5w<O85PfO4KZv-?=BQRB#_!>FDg%bha@M-zcd`g#p^_bI~1WJZdVTx^}4G=v=d>eco%7HP!0VG)r+4T+mhrE9_k2f9XKQ)$rH0meCN?`Jf>HM?T3zZ=7VW|5N9Irekp$sTs~9laOL@f7WEjZ%*WB|^m=(DTbE!3AqC4qXpnIajKv>eWkLq~tY6!u&X$Uzh_1(p^b0?;)5#9a!yFADIe60edK(pd+6lf7-yzR7naMonw1rTn_ky(HpRB)i(P9T3*HH1E(+;(|tekm1O%Gp0"
        b"!4}-Hg9>HMyiWaY6V5n4k5(#|^dI%9qP!j)K%&k}hox@F<DzL@AOHXWv=8hACSR*)00Gttq+<X8Wyl)EvBYQl0ssI200dcD"
    ),
    5: b"{Wp48S^xk9=GL@E0stWa761SMbT8$j-~eU-23-IEZl*<G00000kzBL;tkedz00AOr@CV{lAGY&-0RR9100dcD",
    6: b"{Wp48S^xk9=GL@E0stWa761SMbT8$j-~cfI23-IEZahZ_00000;C!@zXJ>fn00AO0i=yLCAGY&-0RR9100dcD",
}


def replay9(n, buf, verbose=False):
    st = perf_counter()
    if n == 2:
        run(9, 2, buf, Simple)
        return
    g = Lift(9, n)
    g.checks = 2
    l, r, z, depth = getangles(g, buf)
    calls = 0
    tag = np.frombuffer(lzma.decompress(base64.b85decode(TAG9[n])), np.uint8)
    check(len(tag) == len(z))
    groups = {}
    key = np.stack([z, depth], axis=1)
    for k, d in np.unique(key, axis=0):
        at = np.flatnonzero((z == k) & (depth == d))
        cls, mm, opt, force, mode, steps, j = instruction(g, int(k), int(d))
        if cls in {GridPoint, Strong}:
            opt = 0
        for code in np.unique(tag[at]):
            i = at[tag[at] == code]
            if code:
                check(cls is Strong and code // 16 <= 2)
                groups.setdefault((j, Routed, int(code // 16), 0, mode, steps), []).append((mm, i))
            else:
                groups.setdefault((j, cls, opt, force, mode, steps), []).append((mm, i))
    for (j, cls, opt, force, mode, steps), chunks in groups.items():
        fine(j)
        g.mode = mode
        g.force = force
        g.opt = opt
        ind = np.hstack([i for m, i in chunks])
        codes = np.hstack([np.full(len(i), m, np.int64) for m, i in chunks])
        block = (1200, 750, 360)[j]
        tc = 0
        for b in range(0, len(ind), block):
            ix = ind[b : b + block]
            m = codes[b : b + block]
            L, R = l[:, ix], r[:, ix]
            g.init(L, R)
            if (m < 0).any():
                m = np.where(m < 0, tune(g, np.where(m == -1, 1, m)), m)
            check((m >= 0) & (m <= 380))
            t = cls(g, m, (L[2], R[2]), (L[3], R[3]))
            if cls is Routed:
                t.route = opt
                t.pick = tag[ix] % 16
            q, count = t.walk2(np.arange(len(ix)), steps)
            if not q.all():
                i = ix[~q][0]
                raise ArithmeticError((n, int(z[i]), int(depth[i]), l[:, i], r[:, i]))
            tc += count
        calls += tc
        if verbose:
            print(
                " part",
                j,
                cls.__name__,
                opt,
                steps,
                len(ind),
                tc,
                round(perf_counter() - st, 2),
                flush=True,
            )
    print(
        "Stage",
        n,
        "target",
        g.target,
        "angular leaves",
        len(z),
        "depth",
        int(depth.max()),
        "interval tests",
        calls,
        "seconds",
        round(perf_counter() - st, 2),
        flush=True,
    )


# Eight and three
def local_line(phi, z, n, L, U):
    p, q = phi
    theta = np.stack((p, q))
    c, y = (cosine(theta), sine(theta))
    r = norm_power(n, theta, z, False) - up((q - p) ** 2, K + 2)

    def f(x):
        a = r * S - c * x - 2 * np.abs(x)
        return (a // hi(S // 9, y + np.where(a >= 0, 2, -2))).min(axis=0)

    a, b = (f(L), f(U))
    ok = (y > S // 8).all(axis=0) & (U >= L)
    d = np.where(U - L < S // 1024, 0, (a - b) * S // hi(1, U - L))
    alpha = lo(a + (d * L >> K), b + (d * U >> K))
    ok &= (np.abs(d) <= 4 * S) & (np.abs(alpha) <= 4 * S)
    return (np.where(ok, alpha, -S), np.where(ok, d, 0))


def optimize(n, knots, A, D, L, U):
    al, de, l, h = (a[None, None, :] / S for a in [A, D, L, U])
    w = np.arange(int(n == 3), 9, dtype=float)[:, None, None] / 8.0
    i = knots[None, :, None] / S
    best = -1000000.0
    T = 0.5
    V = 0.5
    P = 1.0
    X = 0.3

    def trial(t, v=0.5):
        nonlocal T, V, P, X, best
        t = np.clip(t, 1 / 32, 31 / 32)
        v = np.clip(v, 1 / 32, 31 / 32)
        z = 1 + w * (2 * t - 1)
        if n == 3:
            H = 4 * t * (1 - t)
            k = z
            c2 = w * w * (1 + i * i)
            M = 0.25 - H * al * al
            B = t + H * al * de
            base = z * al + w * i / 2
        else:
            H = 16 * t * (1 - t) * v * (1 - v)
            k = 2 * z * v
            c2 = (1 + i * i) * (w * w + z * z / (4 * t * (1 - t)))
            M = 0.25 / (1 - t) - H * al * al
            B = 2 * t * v + H * al * de
            base = k * al + w * i / 2 + z * i / (4 * (1 - t))
        a = k * (i - de)
        C = H * (1 + de**2)
        b = B / C
        g = hi(0.0, M + B * b)
        x = lo(h, hi(l, b - a * np.sqrt(g / (C * (a * a + C * c2)))))
        o = M + x * (2 * B - C * x)
        p = np.clip(0.5 * np.sqrt(c2 / hi(1e-06, o)), 1 / 64, 64.0)
        f = base + a * x - p * o - c2 / (4 * p)
        sel = f > best
        best = hi(f, best)
        T = np.where(sel, t, T)
        P = np.where(sel, p, P)
        V = np.where(sel, v, V)
        X = np.where(sel, x, X)

    if n == 3:
        for i0 in range(1, 8):
            trial(i0 / 8)
    else:
        for i0 in (2, 4, 6):
            for j0 in (2, 4, 6):
                trial(i0 / 8, j0 / 8)
    for d in (1 / 8, 1 / 16, 1 / 32, 1 / 64, 1 / 128):
        r = T
        s = V
        trial(r - d, s)
        trial(r + d, s)
        if n == 4:
            trial(T, s - d)
            trial(T, s + d)

    def iround(x, f=1):
        return np.rint(x * (S // f)).astype(np.int64) * f

    return (iround(T, S // 128), iround(V, S // 128), iround(P), iround(X), iround(np.clip(al - de * X, 0.0, 1.5)))


def lens(n, knots, A, D, L, U):
    t, v, p, x, y = optimize(n, knots, A, D, L, U)
    check((t >= S // 32) & (t <= 31 * S // 32) & (t % (S // 128) == 0))
    check((v >= S // 32) & (v <= 31 * S // 32) & (v % (S // 128) == 0))
    check((p >= S // 64) & (p <= 64 * S) & (x >= 0) & (x <= S) & (y >= 0) & (y <= 2 * S))
    check((np.abs(A) <= 4 * S) & (np.abs(D) <= 4 * S) & (L >= 0) & (U <= S) & (L <= U))
    i = knots[None, :, None]
    check((i >= -S // 2) & (i <= 2 * S))
    w = np.arange(int(n == 3), 9, dtype=np.int64)[:, None, None] * (S // 8)
    z = S + (w * (2 * t - S) >> K)
    H = 4 * t * (S - t) >> K
    const = i * w >> K + 1
    w2 = w * w >> K + 2
    if n == 3:
        k = z
        c = w2
        dx = 2 * t
        M = S // 4
    else:
        k = 2 * z * v >> K
        const = const + z * i // (4 * (S - t))
        c = w2 - -z * z // (4 * H)
        H = H * (4 * v * (S - v) >> K) >> K
        dx = 4 * t * v >> K
        M = -(-S * S // (4 * (S - t)))
    const = const + c * (S + up(i * i)) * -1 // p

    def line(a):
        e = A - up(D * a)
        q = 2 * x * a + 2 * y * e - x * x - y * y >> K
        o = M + up(dx * a) - (H * q >> K)
        return const + (k * (e + (i * a >> K)) - p * o >> K)

    return hi(-260 * S, lo(line(L), line(U)))


def filllens(j, n, A, D, L, U):
    use = np.flatnonzero((j[:, 0] >= -S // 2) & (j[:, 0] <= 2 * S))
    if not len(use):
        return []
    ans = np.full((8 + int(n == 4), len(j), len(A)), -12 * S, np.int64)
    for i in range(0, len(A), 90):
        sl = slice(i, i + 90)
        ans[:, use, sl] = lens(n, j[use, 0], A[sl], D[sl], L[sl], U[sl])
    return list(ans)


class Double(Point):
    def __init__(self, B, mm, theta, w):
        super().__init__(B, mm, theta, w)
        self.H = np.stack([self.H, self.N[0, 0]])
        self.A = self.N[0, 1:].reshape((2, len(JJ), 1, -1))
        if B.h == 8:
            self.pen2 = self.F.mixed(self.m, np.r_[JJ, -JJ] * (S // J0))
            self.j2 = self.F.joint(self.m)[0][0]

    def data(self, f, l, h):
        M, u, v, d, e, a = Solo.data(self, f, l[0], h[0])
        last = terminal(self.A[:, :, :, f], l[1], h[1]).reshape(u.shape[0] * 2, -1)
        z = self.N[1:, 0, f]
        q = self.N[1:, 1:, f]
        x2 = z[0]
        prev = q[0]
        if self.B.h == 8:
            y = lo.reduce(self.j2[:, f] - (l[1] * WEIGHT[:, None] >> 4), axis=0)
            x2 = hi(z[1], lo(x2, y))
            pen = lo.reduce(self.pen2[:, :, f] - (l[1] * PEN[:, None, None] >> 4), axis=0)
            prev = hi(q[1], lo(prev, pen))
        y, z0 = np.split(hi(last, prev), 2)
        levels = np.sort(np.stack([d, e, a, h[1], x2, z[1]]), axis=0)[-1:-4:-1]
        return (M, hi(u, y), hi(v, z0), *levels)

    def walk2(self, f, depth):
        k = len(self.H[0])
        h = self.H[:, f].copy()
        l = np.full_like(h, -3 * S)
        cnt = np.zeros(k, np.int64)
        ok = np.zeros(k, bool)
        ok[f] = True
        work = 0
        for d in range(depth + 1):
            z = ~self.test(f, l, h)
            cnt += np.bincount(f, minlength=k)
            work += len(f)
            if not z.any():
                break
            ok[f[z & ((cnt[f] > 410) | (d == depth))]] = False
            z &= ok[f]
            if not z.any():
                break
            f = f[z]
            l = l[:, z]
            h = h[:, z]
            w = lo((h - l) // 2, np.asarray([S // 26, S // 22])[:, None])
            b = w[0] * 4 < w[1] * 3
            i = np.stack([~b, b])
            f = np.tile(f, 2)
            v = h - w * i
            l, h = (np.hstack([np.where(i, v, l), l]), np.hstack([h, v]))
        return (ok, work)


class Close(GridPoint):
    def test(self, f, l, h):
        M, u, v, d, e, a = self.data(f, l, h)
        B = self.B
        R, P, Q = (M[0], M[B.i], M[B.opt])
        U, V = (Envelope(u), Envelope(v))
        C = cap(d, e, hi(a, (hi(ROOT, P[0]) + 2) // 3))
        good = (d + e + a < hi(ROOT, P[0])) | ~B.feasible[f]
        g = orient(P, Q, U, C, B.mode)
        use = (g < INF) & (g * (ROOT - P[0]) <= P[1] * S)
        return good | use & orient(R, P, U, C, B.mode, (*P, lo(12 * S, g)), V)


class Two(Double):
    test = Strong.test


class TwoLite(Double):
    test = Lite.test


B8 = [0, 0, 12, 23, 36, 101]


class Eight(Gen):
    def initial(self):
        return (np.zeros((4, 1), np.int64), np.array([PI, 13 * S // 10 + 1, HALF, S])[:, None])

    def back(self, j):
        h = self.h
        self.h = 11
        x = PathTest.back(self, j)
        self.h = h
        return x

    def custom(self, l, r):
        PathTest.init(self, l, r)
        j = np.r_[np.arange(-48, -4, 2) * 8, np.arange(-32, 81) * 4, np.arange(84, 193, 6) * 4, S * 0 + 768][:, None] * (S // 128)
        j = np.unique(j)[:, None]
        j = np.vstack([np.array([[-6 * S]]), j])
        J = np.broadcast_to(j, (len(j), len(l[0])))
        H = [J, -((J + 2) // 3)]
        c0, c1 = self.c
        rhi = self.rad[0]
        rlo = norm_power(self.n, r[0], r[1], False)
        xhi = up((c0 + 2) * np.where(c0 >= -2, rhi, rlo))
        xlo = (c1 - 2) * np.where(c1 >= 2, rlo, rhi) >> K
        ylo = rlo * hi(0, lo(*self.y) - 2) >> K
        H.append(ylo + (j * np.where(j >= 0, xlo, xhi) >> K))
        for mask, x, X, y, Y, m in self.arc:
            h = []
            for a in range(0, len(l[0]), 160):
                sl = slice(a, a + 160)
                h.append((y[:, sl] + (j[:, None] * np.where(j[:, None] >= 0, x[:, sl], X[:, sl]) >> K)).min(axis=1))
            H.append(np.hstack(h))
        A, D = segment((l[0], r[0]), r[1], self.n)
        H.extend(list(combos(j, A, D, self.n)))
        if self.n in (3, 4):
            mask, x, X, *_ = self.arc[0]
            L = hi(self.limits[self.n - 1] * S // 100, np.where(mask, x, S).min(axis=0))
            U = lo(S, np.where(mask, X, 0).max(axis=0))
            self.feasible &= L <= U
            L, U = (np.clip(L, 0, S), np.clip(hi(L, U), 0, S))
            A, D = local_line((l[0], r[0]), r[1], self.n, L, U)
            H.extend(filllens(j, self.n, A, D, L, U))
        H.extend((y + (j * x >> K) for x, y in self.landmarks))
        H = [hi(-260 * S, h) for h in H]
        self.landmarks = pack(H, j, self.count)

    def __init__(self, n):
        super().__init__(8, n, B8)
        self.split_weight = (100, 64, 5, 4)
        self.moves = [112, 192, 87, 136, 68, 230, 0, 152, 100, 270]
        self.start = self.base = len(self.moves)
        if n == 3:
            self.plan = [
                (LowCut, 80, 3),
                (LowCut, 96, 3),
                (LowCut, 64, 3),
                (LowCut, 108, 3),
                (LowCut, 118, 4),
                (Lite, 92, 3),
                (LowCut, 75, 2),
                (Lite, 128, 3),
                (Lite, 106, 3),
                (Lite, 70, 3),
                (Lite, 96, 2),
                (Lite, 111, 4),
                (TwoLite, 96, 3),
                (TwoLite, 112, 3),
                (TwoLite, 128, 3),
                (TwoLite, 86, 3),
                (TwoLite, 136, 4),
                (TwoLite, 107, 4),
                (Strong, 106, 4),
                (Two, 118, 4),
                (Two, 96, 3),
                (Two, 128, 4),
                (Two, 82, 2),
                (TwoLite, 104, 3),
                (TwoLite, 116, 3),
                (TwoLite, 94, 3),
                (TwoLite, 126, 3),
                (TwoLite, 83, 3),
                (TwoLite, 109, 3),
                (TwoLite, 99, 3),
                (TwoLite, 137, 3),
                (TwoLite, 76, 3),
                (TwoLite, 144, 3),
                (TwoLite, 90, 3),
                (TwoLite, 120, 3),
                (TwoLite, 112, 3),
                (TwoLite, 101, 3),
                (TwoLite, 87, 3),
                (TwoLite, 132, 3),
                (TwoLite, 107, 3),
                (TwoLite, 96, 3),
                (Two, 104, 3),
                (Two, 116, 3),
                (Two, 94, 3),
                (Two, 126, 3),
                (Two, 83, 3),
                (Two, 109, 3),
                (Two, 99, 3),
                (Two, 137, 3),
                (Two, 76, 3),
                (Two, 144, 3),
                (Two, 90, 3),
                (Two, 120, 3),
                (Two, 112, 3),
                (Two, 101, 3),
                (Two, 87, 3),
                (Two, 132, 3),
                (Two, 107, 3),
                (Two, 96, 3),
            ]
        elif n == 4:
            self.plan = [
                (LowCut, 108, 3),
                (LowCut, 90, 3),
                (LowCut, 128, 3),
                (LowCut, 75, 3),
                (LowCut, 150, 3),
                (Lite, 96, 3),
                (Close, 160, 4),
                (Lite, 128, 3),
                (Lite, 108, 3),
                (LowCut, 105, 4),
                (Lite, 96, 2),
                (Lite, 170, 4),
                (TwoLite, 128, 3),
                (TwoLite, 108, 3),
                (TwoLite, 150, 3),
                (TwoLite, 96, 3),
                (TwoLite, 170, 3),
                (TwoLite, 117, 4),
                (Strong, 128, 4),
                (Two, 108, 3),
                (Two, 118, 4),
                (Two, 150, 4),
                (Two, 96, 2),
                (Two, 108, 3),
                (Two, 96, 3),
                (Two, 118, 3),
                (Two, 128, 3),
                (Two, 85, 3),
                (Two, 149, 3),
                (Two, 139, 3),
                (Two, 160, 3),
                (Two, 103, 3),
                (Two, 170, 3),
                (Two, 75, 3),
            ]
        else:
            self.plan = self.access = [96, 75, 108, 80, 87, 64, 118, 55, 100, 128] if n == 2 else [128, 107, 117, 138, 96, 152, 90]

    def split(self, l, r):
        self.depth = getattr(self, "depth", 0) + 1
        if self.n in (3, 4):
            if self.depth >= 18:
                self.split_weight = (100, 64, 18, 18)
            if self.n == 3 and self.depth >= 24:
                self.split_weight = (100, 65, 41, 68)
        elif self.depth >= 19:
            self.split_weight = (100, 64, 20, 20)
        return super().split(l, r)


def crop(q, f):
    g = copy.copy(q)
    g.l = q.l[:, f]
    g.feasible = q.feasible[f]
    g.c = tuple((x[f] for x in q.c))
    g.y = tuple((x[f] for x in q.y))
    g.rad = [x[f] for x in q.rad]
    g.err = q.err[f]
    g.arc = [tuple((x[:, f] for x in row)) for row in q.arc]
    g.landmarks = [(x[f], y[f]) for x, y in q.landmarks]
    return g


def wide(g, l, r, z):
    f = np.flatnonzero(z > g.base)
    a = np.vstack([l[:2, f], r[:2, f]])
    b, ind, ix = np.unique(a, axis=1, return_index=True, return_inverse=True)
    label = np.zeros(len(z), np.int64)
    label[f] = ix.ravel()
    f = f[ind]
    if len(f):
        g.custom(l[:, f], r[:, f])
    return label


def control8(g, k, d):
    if k >= 90:
        check(g.n == 3 and k < 130)
        j, v = divmod(k - 90, 20)
        return (
            TwoLite,
            [104, 116, 94, 126, 83, 109, 99, 137, 112, 121, 90, 132, 107, 101, 96, 114, 124, 80, 88, 144][v],
            0,
            1,
            (12, 5, 5) if j else (10, 4, 4),
            20,
            1 + j,
            True,
        )
    if k <= g.base:
        return (GridPoint, g.moves[k - 1], 4, 0, (5, 2, 2), 0, 0, False)
    i = k - g.base - 1
    if g.n in (2, 5):
        return (GridPoint, g.access[i], 4, 0, (6, 3, 3), 16, 0, False)
    cls, m, opt = g.plan[i]
    if cls in (Strong, Two):
        opt = 0
    return (cls, m, opt, i >= 6, (5, 2, 2) if i < 6 else (6, 3, 3) if i < 12 else (7, 3, 3), 14 if i < 6 else 19, int(d >= 22), True)


def samearm(f, l, h):
    j = np.lexsort((h, l, f))
    w = np.r_[True, (np.diff(f[j]) != 0) | (np.diff(l[j]) != 0) | (np.diff(h[j]) != 0)]
    k = np.empty_like(f)
    k[j] = np.cumsum(w) - 1
    return (j[w], k)


def shared(t, f, l, h):
    """Reuse identical input triples separately on each arm."""
    i, k = samearm(f, l[0], h[0])
    _, u, v, d, e, a = Solo.data(t, f[i], l[0, i], h[0, i])
    r, b = samearm(f, l[1], h[1])
    j = f[r]
    s = l[1, r]
    last = terminal(t.A[:, :, :, j], s, h[1, r]).reshape(u.shape[0] * 2, -1)
    z = t.N[1:, 0, j]
    q = t.N[1:, 1:, j]
    y = lo.reduce(t.j2[:, j] - (s * WEIGHT[:, None] >> 4), axis=0)
    x2 = hi(z[1], lo(z[0], y))
    pen = lo.reduce(t.pen2[:, :, j] - (s * PEN[:, None, None] >> 4), axis=0)
    prev = hi(q[1], lo(q[0], pen))
    y, z0 = np.split(hi(last, prev), 2)
    levels = np.sort(np.stack([d[k], e[k], a[k], h[1], x2[b], z[1, b]]), axis=0)[-1:-4:-1]
    M = [(ROOT, 0)] + [(x[f], y[f]) for x, y in t.M[1:]]
    return (M, hi(u[:, k], y[:, b]), hi(v[:, k], z0[:, b]), *levels)


class Repeated(Envelope):
    """Reuse the very same interval and scale on a fixed set of support rows."""

    def __init__(self, H, brief):
        super().__init__(H, brief)
        self.memo = {}
        self.at = 0

    def pair(self, t, u, v, k, r):
        i = self.at
        self.at += 1
        key = (u, v, k, r)
        if i in self.memo:
            old, answer = self.memo[i]
            if all(x is y or np.array_equal(x, y) for x, y in zip(key, old)):
                return answer
        result = super().pair(t, u, v, k, r)
        self.memo[i] = key, result
        return result


def tunable(M, W, u, v, d, e, a, mode, opt, brief):
    R, Q = M[0], M[1]
    C = cap(d, e, hi(a, (ROOT + 2) // 3))
    U, V = Repeated(u, brief), Repeated(v, brief)
    w = orient(R, W, V, C, mode)
    use = (w < INF) & (-w * (ROOT - Q[0]) <= Q[1] * S)
    g = INF
    for i in opt:
        T = M[i]
        U.at = 0
        t = orient(Q, T, U, C, mode)
        g = lo(g, np.where(-w * (ROOT - T[0]) <= T[1] * S, t, INF))
    use &= (g < INF) & (g * (ROOT - Q[0]) <= Q[1] * S)
    U.at = 0
    V.at = 1 + mode[0]
    return (d + e + a < ROOT) | use & orient(R, Q, U, C, mode, (*Q, lo(12 * S, g)), Capped(V, R, hi(-12 * S, -w)))


def verify_grid(t, depth):
    """Use both terminals. Retry whole cells if a subdivision was unhelpful."""
    group = np.arange(t.H.shape[1])
    cost = 0
    template = [
        1,
        2,
        3,
        4,
        5,
        6,
        8,
        9,
        10,
        16,
        17,
        19,
        20,
        21,
        32,
        33,
        34,
        35,
        38,
        40,
        41,
        42,
        65,
        67,
        68,
        69,
        70,
        71,
        80,
        81,
        137,
        139,
        140,
        142,
        160,
        162,
    ]
    options = (t.B.opt,) if t.B.opt else (3, 4, 2)
    for attempt in range(2):
        f = group
        h = t.H[:, f]
        l = np.full_like(h, -3 * S)
        path = np.ones(len(f), np.int64)
        failed = np.zeros(t.H.shape[1], bool)
        count = np.zeros_like(failed, np.int64)
        for d in range(depth + 1):
            z = np.isin(path, template) if not attempt else np.zeros(len(f), bool)
            need = np.flatnonzero(~z)
            cost += len(need)
            for k in range(0, len(need), 3300):
                p = need[k : k + 3300]
                i = f[p]
                M, u, v, x, y, b = shared(t, i, l[:, p], h[:, p])
                W = tuple((j[i] for j in t.W))
                z[p] = ~(tunable(M, W, u, v, x, y, b, t.B.mode, options, not attempt) | ~t.B.feasible[i])
            if not z.any():
                break
            count += np.bincount(f, minlength=len(count))
            failed[f[z & ((count[f] > 760) | (d == depth))]] = True
            z &= ~failed[f]
            if not z.any():
                break
            f = f[z]
            l = l[:, z]
            h = h[:, z]
            path = path[z] * 2
            w = lo((h - l) // 2, np.asarray([S // 26, S // 22])[:, None])
            b = w[0] * 4 < w[1] * 3
            i = np.stack([~b, b])
            f = np.repeat(f, 2)
            v = h - w * i
            path = np.stack((path, path + 1), axis=1).reshape(-1)
            l, h = [np.stack((a, b), axis=-1).reshape(2, -1) for a, b in [(np.where(i, v, l), l), (h, v)]]
        group = np.flatnonzero(failed)
        if not len(group):
            break
    if len(group):
        check(bool(t.B.opt))
        ok, tests = t.walk2(group, depth)
        check(ok[group])
        cost += tests
    return cost


def brisk8(n, buf, verbose=False):
    st = perf_counter()
    g = Eight(n)
    g.checks = 2
    g.i = 2
    l, r, z, depth = getangles(g, buf)
    calls = 0
    groups = {}
    key = np.stack([z, depth], axis=1)
    for k, d in np.unique(key, axis=0):
        at = np.flatnonzero((z == k) & (depth == d))
        cls, mm, opt, force, mode, steps, j, mag = control8(g, int(k), int(d))
        if n == 3 and int(k) >= 34:
            steps = 20
        groups.setdefault((j, cls, opt, force, mode, steps, mag), []).append((mm, at))
    if n in (3, 4):
        label = wide(g, l, r, z)
        if verbose:
            print("unique", label.max() + 1, "setup", round(perf_counter() - st, 2), flush=True)
    for (j, cls, opt, force, mode, steps, mag), chunks in groups.items():
        fine(j)
        g.mode = mode
        g.force = force
        g.opt = opt
        ind = np.hstack([i for m, i in chunks])
        codes = np.hstack([np.full(len(i), m, np.int64) for m, i in chunks])
        block = 2600 if not j else 1550 if j == 1 else 730
        tc = 0
        ti = 0
        tm = 0
        for b in range(0, len(ind), block):
            ix = ind[b : b + block]
            m = codes[b : b + block]
            L, R = (l[:, ix], r[:, ix])
            now = perf_counter()
            if mag:
                a = crop(g, label[ix])
            else:
                a = copy.copy(g)
                Gen.init(a, L, R)
            ti += perf_counter() - now
            check((m >= 0) & (m <= 380))
            t = cls(a, m, (L[2], R[2]), (L[3], R[3]))
            tm += perf_counter() - now
            if cls is TwoLite:
                count = verify_grid(t, steps)
                tc += count
                continue
            q, count = t.walk2(np.arange(len(ix)), steps)
            if not q.all():
                i = ix[~q][0]
                raise ArithmeticError((n, int(z[i]), int(depth[i]), l[:, i], r[:, i]))
            tc += count
        calls += tc
        if verbose:
            print(
                " part",
                j,
                cls.__name__,
                opt,
                steps,
                len(ind),
                tc,
                "init",
                round(ti, 2),
                "setup",
                round(tm - ti, 2),
                "total",
                round(perf_counter() - st, 2),
                flush=True,
            )
    print(
        "Stage",
        n,
        "target",
        g.target,
        "angular leaves",
        len(z),
        "depth",
        int(depth.max()),
        "interval tests",
        calls,
        "seconds",
        round(perf_counter() - st, 2),
        flush=True,
    )


H8 = {
    2: (
        b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k;0<U21poj5Y@TZniu;E?e!TLbhO`OJ(a-#QixwN8K742DGcCIcZ5LkA%Uh)j=!;uRSJI1jQ(ZPWvDy~Q-s=9`PzMfWsD8us*Cztu=YoA9i0)c+y2!?hGt_e?dLbWY+-EqH*}#4JiKK!erYuxya%?AYE$m_5D<iS3TYEUFM2dah36AW@3niB|S|Qc`(~}A0Yr0poI#NzH8j>YA?UrYv&t1GN2?&4z{<OZ*MbxKm!@KI=(=%=~-e`Sy<jE;K4}V=0H<eg4LTX1k{sF4kqNewu<fJDT+V@L|OK&<#0{<PqhqgQJHf%dP7k7sz?$G&3UD6swp^(;`O~gCBww1w0000009{S&~7s;uk00E%_=^6k4;%yVrvBYQl0ssI200dcD"
    ),
    3: (
        b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k;sX~)xc~qFYBH1{kXr%BULKnAvt4O)vo<FtaUy)*Q|iECFyOR0p@sufmuQ0TUj$bsfY!NAL|Je3u^C^#2<^64=hb3R{p8%`^?xZ0Z~CgKWa$CY$9W)*Frb398)r43X)hkk1hSn$lZ?5~VnCX!+~#7qbby4Bi{u`kcCnKYV8MzWQ-MC}A3a^u&f9E2Toe@b|6#;J81t+T;P)GA36w)k#nbtZg!&pu#p^VGJ;7B>&HC9#HPSne0!(>}yL4=)(yOm?CJfhtkW`RoyZJF}6RI6b3AG>eVfKQ!pZoy_sX%f+at30%P|$jgZrWsMUHWKmn8=}R9@_ts%BHB^)BDBwm<GBtquk={1D=)<<ngsIVm>!6wnczM-vYy#%ekjSeuI_@6<7VS"
        b"m=I$RqJ8H;1;Ex&Bog&jH~lK4=skEX(MP&vt=%SQf+HbUMcujyi*n&mnTDm&_YX69NbxN)gmacyyYFHk{hMy&CE6*zy1HBFIsQCzSPX93Oig<QIr@UQ<^hdJzWy<7zgjdudfeEsfX+HBetLq67_3=Jv^R^-&kEvZVvj{Au#8D1MO=h2pG$ZX-(K$Qn^V)IYuIg%B~9Zi#@R&5Wt@k@M}9!Di)Uqh^$(#4w}4#d>@oAf#wwFq=t=i)NbYbzRYx;d8Z{h93R-L%G2<br@%9ZVsCF?{;%cqz_T5l0%ei8peWB`Wr~{H4Q&_h1w#klq6qw~C1HBPy^H>)lM%?z%U^4MKTf3eQyL&RFMYy9uNkb)SuMi`P<>>kDBL2j)OLyJEv5o3Uf!FjEd4CyFWZhl~OK_)DFC3w2<<w8&"
        b"Q8pYh{|<*z;Dxp7MMmVNIv5=pN9DTbukVTV_rF_F6msAI5(wm4F%(+{Z#o3xdAzlK7YPWfP{=A@UlDBnG4vlp9(E1FpLo<k*vcB%_N$R$;^Vc##ZtodUHZ9F1gng#;d(uT8Mk<5Zn_kX8FCDrqNb_MlH8<@T$6crB9LG^QLS%)hQH=DPk1^4Wk6LW4wk6OMolGjQib?nI9SXsPNMjQ#C{;XM$vddW%&BE$Vko+rJXinwa0Y~upwtv?lLknsD1<nPTa87PSFexh~v$QmIj^`K(hP0S6e?V-w}G3xnvM?J_~dJF;nQV!ap1299bEY^{JI2&GY79ono|XT^cj9PgjT1pe?3Ws;LKU?(s!S`BgsUw^o})OL5r22AFo^SM%|w6k!O;{Ln9)oyrBK3X?8%;FRXgde$Xqy2Q(-"
        b"MNwSLH3@y?oSxkCEF`H(1O_UgG97zepMX_>y~tMon1JnTOo8&6R#)MPEw&;h-MOm)CYW5@`hGM*ap9TOBo{Yr{rZYX)8`DU+HEo{r5$XkDmhI0LD|Pp?4c=6+-nV6j?l+H039}H<>x3}{jBmkJHhV>in@i10l;Y*aj|KsR?nH!xz%h2g$$AA6VJJE$0U=Z9B;t47Ews+9LB6QadNvyBR0s%t>b=%^W}zj;nh%Qy)-j#(c3y4cpoFTHwHcVZ(Y-96Yzc}po_&<BS}_~C%XU8f5sHHBacM<Le(WHLVR9SbbWf%Qfe6eh(y;pzY_ZFRr9a^lHluU;h-{n>Bi0HVP<|?qaRzwcH2xbwi?$!D0_@vZOWRISZfM2xq4|N>HAV~nE(6j9ilGuH9G-~1WdN_$r50v@63lA-SVad"
        b"Z0EugU{S^_Uo6vX+BL=#cofCLj4(5?F_HB01_M$-BQZ6kqOX8M`0JYQ6>u9P1n6f#EQ?%cZu5pus7(D^#1{sr_bYNfc*MfP-Fz@08G>}<#J_9{F1sbR<hl8sZDAMz@R$j559DZOC`{fT;Y3m)N&O{TUGOt)1_xfvHvY9_Oh&<28wv=hp((K&1vfdAj-}*}s<4K@UTo0YbWP?LI!)oxVD>iBi75?5z;{~TRVGZhy2J8AAJ!=wrf|SiT!e#QkCBkTY(T~PNiBUU?j;YCI;_<|UxNAf7_$S*Kctu~dzS1@pkN9mBM#Y2ahOn&N=BrdvYsHTwv;ZwuO#TQaNO+{DRyMH*#{{op!UCdqwFHh@*pGp^4Ps2+yK+G1z#)Na|}e;AHsKft0{tMwBs;@&_Jl<+rWIUU-4Obn)$b|"
        b"jvIaL#Z&f(pVn6i-vo4S3EAb3#LkE6Kd|NpFOS3*u!>6z*5+%V!4q2qG2&t0yW?-y0|u?xh_w0vEC!#J39><{mn}i0LN3c%CAvo1wrrFS?Ed~Vqau1FD&YVdCvb=*#UR?P&Ywh`S#=|ubEcMvn5qDrX<GZcgsY98gmRga0Wy(uA$IC7)BKuVV$wr``)_}R!Dh0L7ibg*G8INg(03<otjSpseFfx2uWuYhOK{qzKE-wQFDo<!X7rYf4ch6QvSw%3u!g{5ua@^P_|Uud;l!ADcR0iv3Es<F)g+y?s_1m_cY5$;X2dsLTMmZQK6O%)B|fi|d*32hM(xN3t$tx~ZLy*+Q(zwAS|Cm-_O;ytyGP-=tkArzxfBrW(V`SB^X?c|LXH`2@xW@%Qz7stkf#*u>4VS$y!Q4IlxKQI"
        b"tn;k=Y89A)>HHV8Om`H-G5J)%cXe(#9C*Khz(r8CPxfqChs31U*x^!;<+0@rnZxDAC8BC_2VUk6ygwX!1&Ok$z;PHZbNP2oXTZ>ls0ds~g!pK7N-?p`J+KJ{tIZ#J4NDh7wS~`mr`8Z9Y;esY3!H_PauA#y<S)KqFeRMVp-X1fA_Jbp{vPY7S|oM4gIikfQ`Y_&<56a=s8c4z_tP#AWxO^?f=nR4MONqV1ph7<6uFmu>tH{yyl^O1{|P#qU@4fq#?A{|#ipz-Pgd#zgVDxGUhF#h1w|bkml$|r?gpd(2Dc%A>pE{SqU25)A3wcUS(6mE^fkLpDo1WfMb+5}0uk<a(s-x|kQRs;wQudaTB|}VipMKwCd>P9m1HF{B~^4&vl-&MR-b6B*&a7VS8<Wp!*klur@VdE8S(AN"
        b"CD&5Xw?9k0E&hfYg8c{GX*~G83JIPSKXsbCY#+i>^lN+wGe`PHcJ{_Us~Bjf{$5g^*~0|Q@Ze>_xv7~ZD+(o_Pg=qJL=z+i^?KYNM2tmW)cLhWZgKn}>Hwx&PZC)E`V6Q9R=eCLG8a;VS#a;hb=_DynHo`S!Fs?y1(2LqVY1iB#zc-O2AfDP@Q_fh0OFJ;pG^wbBD8YiSMPi6tSksy=@_&f-Ee`x7_R6F@@VQ}1EA(Z;>d6`{S#M$%siT7jsrTq$E$M(iGhd@zO7mgPVG%P&aaIg1P*Zkw=a@)pKoaQs*EVlwJ&cywhSAIhu(4{%M`yV4!m|!n0w?X7hPMUH%tI^&rQ^{wa01u_NDEDe>BN1btk9m#}m}-LMit*KF)btGU(5VlO*Uz+F*DZRKic_9U+zG00eLw8TG5O"
        b"<D{n?p55N^<Y^YE@twu}w-CAt#1144CVN(m3aX4xfcm20Z!fPEG&cGsP!8w&T8Wz>z&%>zjJoi47l3}zeuxP~4t>k;AED>ZC32zup?lYX-44>3d{A==w`pLZ?)k#P10Hm$8t!N?&c|$ua%?lhKNB&nSdZ_B2Za8%ypo-PY%U@MYJPegtP|kf0ZJYhez|=DSKMr&Q|}@M{Ch_Se<sNUAi>3Akx1^x&V5DiAg|zOPuBrS)*KKgT6A>Al9<LojM3Be29twMkwmtv%2w40^qfqRcY$`ICP<1~TXw}?AA4|rfw?KOCtafi4@(S+&*i-TC~IQeC++4GApuoI$)pG#tbm5*i~RnQLaxxGzL~A~Zb~It56P>}TTY0u_%${_HxqXiPP_+JVDe75taliQy(6j&AK;mg<mp)tJR~WT"
        b"59_i6Zw?rR84^t)PMJJ-{0I4ltUy=hpTZ$|3mkh=UR}6<oGfD+AIbFlF7_)_Ar@aU(8q&SgjWopATBp${orC$ZOsbAyEbvoB#3#^9~Z{R(i?UGJL1hR*JR}I=KpqoV*}G@Yy$!>UEz+y{<4<Ns`}Jii)k1ySA|kkGsJc*sxOb0<J4naf4c^jhSsQZVNjETX8=Uj43BNsvt7aO;Y14a8qHNzzU27i$nWz8Tlfz=(HCVn_Una1T35^zE*7Ln-On-@UYDv})7TdRhfh^(Ru!cW=|APV`C`O*Uc5nCK@rcy$UyUjwV$_&KQ>dzT&?r@VfZYuxO92ZBGG1{@T_SXYhE?;I7v%ke3akw$9)_{hJC5i?L3m@7)0NRP4Tal%}?t_bjcH0T|WUtgZaD!7HFavkhCLPwqC$u%sI>n"
        b"8&rm4+)sZc^2g~yiuS_%zZ`J9aU?30u{9mku_%`N;TGgt?o-0Ja6kmGos7NeON;~fgiR~05!T;RAi|dSearXw1v6!NkWU7tNRqjgO9EXfF8rTB{5tM^#o#OuT7r#Pv`dE5N)r9<>>7IbGeESTmZe($>(7SOVzWxtF#N7)9?*@BDOXE=4{>@FY2B@V`AEH;gml<$m%~7DXgMu)A{@=-*!m>ST=j#*>|XRwkjX3u)(Y{y1)!jClBq8pFa{Qc*xDw-MG+FN0iAYdyVY=%+y5)C^lHd6LHwlboC@P1ohIg2G)Mj!Bqo0_v*S;zgjCCKtQEnLdH-#E>BO{&u7&GY7@nQUxh{4ZhvY28^Hml$|L^oWG*64G*m+ytOQ))FNEccfTNlG&Pb_cECOXLe@{WSNh(d)DhuoJS4-IpS"
        b"RW<2!6us7;wV+T!Wf{1o&#*S$q{wlg;@FET0LU@7M$&$lNNa3JZ-WNc^1>@;Q;u%tWu5+;Sr>5EjGudF^4(HQAS(#T5F@C4B$%Hf5^{6E8HV}wO)&C~m9kB#ekhlfA;~`sb^NJhgFeb6;SM)W&N-51HiK`X;M)0P73Sp@7;fni6P3BM>&w@toha{9Bdp?cBXQUuBqx0?fMbL)O8jE=ffDIoQL%Bg1SjCW4tG<aHenK!y$x!gLrZl~+bD=R(0(p8$5_UAtrG}Ejgu0>HOHQAfYdQQzAe?fD3nd>yf>xxl#UOyX}LVshb>MJU~)u;2yxb=*mpoKzF*F_AbA#+;pB9+<04ydVID93)qEk~v&9xT|Mwh+W6rDNeO@-&_t<)woZuC$Jpx0II30$f#8b|%N$y)Bv1j0Nzs(4D"
        b"y2tXiWu^{U@*DoG20JzehAIaRlxPM@+xyjzphEl49A27};LV%+%al=gIKj4bngKWxb%eyY2QMr!X|0*EpG?UuDC`bWojA#zF@B~n_(R#IkF9a;Naex$m3CE4hqLD%!-19*tu_jjpMO!hC&(usKSf6^o4k7G^eoI$YT-p*LDyU{LUG$pJC&QfKdaAZ;%wL=)<gi08?|Q5TC4*kg}R|M{^s>jN7l&#4Oa2_o_BH>mo5iA&0(O?RxWxWl{Nc?g@?k0KwRMJ^C~Ko=S^cNcZ3iJH{DHy*Ky8s0r~AC%H&T*@As_^@i1rTz1r`+!yfSbi~|wzUhRun>zp}9GnZoP2pLiAXEqafokaX4`(x48vh^$zwx_3hjs?h%ZnOqrO*2Z|sPYI&C&8wVmRQxnl#ixF`LY|4zqjpAfc>Mi"
        b"@t{Ho?SvU&j$cdhl1xiM>|uuy7CT0MAN>lcu_A&vd_vL<h|On|WQ&w)f3m!?vH$rxk7&)`(<e!9*3eyKSIYBM>|zc<QA%#0<y99|C=j#QI+Pd_x-|50+Su;N1%Gp?j{2Y_p6a9o9q+d;fLC^^Kf-K8|4R{aIKCUph`S3?hTDk92|W+>DKN^3>a#!U9xu)}XoK`fzaXROa8*1v25v+%e?EwPL|WkN7IMTwFef}CZxhIDV_74HALKa+_yJIJ;rl^S+Q;iK3dZlPSK6y1m7h9a1o8v@;2k>t*Aa;b?T$hIm_?k}U<)mj8zkwbnS(kdLDFVVeaAts%H5CFuPgDVsnxz|3)xv!m%V?2utOm;W;Xe^4ZO>Pa9PMVJK{xjU`e})llRFrZtPKM8^zFCHfCsDb%(7<p&Pdsmmu$~"
        b"WRh(x@h@0Pvrg=^k`TX*L?m0nT(9y>K;D&Jpn+!g9E5xTI41<gU3a?~-L%=;udtfm8>t3tqO89;fQ3T9qELVXF%Oz=OIZx@A^a2oJG-P^4DwTMzHcQABQFJ2-^w`?4)i);B}??ZbN5_{LAdY~Qr<6a-<mK3x<oyUN*>;jlCN}8LbelP96?#=Qd=D_mQkv9)VB*<H$ZyO8OA0YP{Rw_<c@EkE6~nTitk9qKi4uS0IcTbz;p{^Ad?Zfg*06k;FI%0VHcya=1`aO^~b`Ajt(54EP#M=qn-rE11R*lK7qYSoD7K`v@$@07??YDN$7=)GGK)nJ8W{3UtdH!tO@A2tx~Hcd)r->-g&~_FTBAo%TtQRk}!s7jfvM;q`740{_a3aZF59mfDJKppLrQ9uLcc>p5eP3uJVTQ+~58w"
        b"XZdd%fpJHF70VMH3qljmV_B#;WCjv2bzQc48uK@_RMmOxhRc*HUcngUgr206`88+&=e6bJp}QeCn#j$%;&7Jh@P{9OBJv&pMK0<)Ug5iFR55==ZPx!xtW4y}e~T^5YX4oasCoM*J&kAy1_4>wK~lLDY~}HXhyQiW_DaSd&Gps~Q;XnPN4pR>L#K0BJXZwm^>d;w8K|IA8U4>5InqQ*C>pn+rZ(?3v)xrJv`eU`AD}cVljyHzCCtJDiEU0q2en=zV(%V8m-+_dcRAvE*-p~Dk1~!NXg4*`9XMxH7t^Su!4Tg|^dx<xAWdfR+Ok&R(DmkQ8p!Q%*SJuH?&;mL16-C+Wqbd8^C`UwyjO~JNR(#@oG9t@oN`hN^ya=+m%{0L7*1FY;wgjf2dp0JDR-fJ46ooI^d=gLhccJe"
        b"ndx376FKlrD(Y@c#a&+>7-$o`&gJkV7VwiDmA=4zxxxh9Nq;u&W!WadO*_~nolXIW$K>?I`R)q7-ZG4t4~<tvg||s-Y1N03Cgn^q!2iVTe!6$Qky#drE1Xq|D+;5F8aW1aL7ABA44Lq=hhB#G!999YZ4PRIj|6Fl<q4wT{VVMeHO_+5C)q8!Zg=qmk09=?+6Y!Cnqxah025Tz-7<N(1p{{a{3t<>38SO4(%<h*?_c6Z{z$vI7<Rp2(nAD9DjoaYll8MQJ6^a_&Kdy_jn)aPC!U7ao}=CBUAg#eMRX68Ndh9yaKtemx&;i2n_-x_DanZ_f5LTlpO?EIOiSW4%GBn)?w!qpR-oI1fYTl#df7^1p{Yv-T5G^E6)J)jU@v%!m@d#xzv!jJ@_w#H??bRE+MZ_6)+e;FUQsiE"
        b"Evh1n)5dpX2lNsY>Q2!}ZZ~BhJHf#HKP7+i`MEPaD?lyo{2~|iOa{D=q1iC?Y}>s^t)I>{E0>TG>&EDF%F6^*O6!1Ox9>6faiO!Q-Sk`9ZU`*_P%Bf%h=RT(P)-{<D#hIY?!ohfR-Vp~-^ULqMsP(h;|(kz5=W!;M{op^i#JI1wRm-&|Cro`-T;)!dv`_ph60*I%!us@u4uVMJ?>ySuqO8~qwNr`F*b+)i*=B7sH7O4J5j&8UfhIgH}P{yBicXX(pBe|JT+vBjUGtIEw`P@C2;)r!M%+lLN2usP_8X8qF}2L#Fkto8IruLK-;bxZUuUv+`>TE{gCrKI7VPYeP}*B3CM;EC)QrgHBy2Y+1(nAoe37_+r8I0`jHwVBN@x-jFmbFq?S}1+}en*`@c54dwgUCXqHs-aX}{c"
        b"U*U5AeKzG<xmLKW(nC?8L4I@l=0+5hIK^H-;X#Q@btnt!3<0$Y{FB{)HXUIPm$Jih>HMj;zRnug`xhG}<E%M6%*kf!AQS;3u1>Sx=2!TfVxGb-tJZ(G^i&Q<4tP))@evY${>!1HT5K;pa!F0#y?`V_-YkPuGq=m0rxH}fRn^#t{!E9*f<q{RK@g_Bv;IRs16f7-4_+`T6+LYx&i+Z1kKJ!(vu0gpG^)0};XLZIX9jN@O<8E}e~t&tgw7z{>$IU)k-tCaW$9(fBOF~S<WG2P?jXzSSn(J7_n1a~uUT%6S1B_7Q5^R|I{l<?vB5wH2<{_1VhNL_kk`xdCI}U$*jRq){xs*gdB~pu&;QDjxe*S9)27VB&;r+qR#eqwo>aylrg5q*U&d@xasBY;qqa{jimstp)GAjC_b8jB"
        b"%fWJCmlUuiqt8fLKCdm`OEz@57bwGn?JgR>47_;~h2@jyxF(xRH?)FeNHz4T?{XCY-ziL+1XHn>A8gh|f3CSKCv|fp+jENG;MoD37v<15mvP%*0N8E(Le;&RgDY1A2WB~*DfATE`h^7~|K!j#n!xnTX2e8HgsU3tEUNn#mc@PazgZZVOu-+%w+wpHiph8I%c$3LEPzqD)T&cMG}Bffb>Wl}p@qehVkZhLbpfW9Ui-1~*$V3zbdwQDb<0E6)Aj4Ap9)tP770B)f0~zd@^Hk0&~uLQsU1!)8Bmk7+k#!#P8-c1PF#yUL?YJpvjZF?o#Vb1wI3oeW}||0F|qGC)r`XL$?No=JE<q9C*hx|g=4*Yo@m@C$xWx4Fpl_J&9S!Q2=dd3+5)`qgmJRH&_$X)F6#O>d~=s_kO<AK"
        b"pMUXGq5Qt=w&BwohXlOa4vp14vem5wO)-JqjQPS0Rm!2Pq1wVC!nLQ3Wcss&H7ZAk2R@s%KhuNTou}RyFp5@}V(7C0LsqU<#8dE7a=dT=h9l#C>e;=Y9*b#T#N}C{Y@$Yyg&%XZ;K8UitC8R*P3shaeTZ2%q_AjYuj~^cPn<>8Msh?87S)Vk*uC3qOoV&IxctCg3_4UW8BFz*F<a(E5vD-MXFakEng%jxi3VK(CW*%v*NGR=xJlofDolyB?Jw={+IGPnTuP$9)<0EphDQ~O3yGh(5Kq|p87`1{_KRVuyoGoB`{ll)#z2~;o&t=ugXhZ)=O=ZJ#Uf#TPsY1+?fRt4Mwv_ha+veX=~Obpa?&@GbK9d;H|3F*BopqOcgIj40dc<~NWEJPRif=G#nUPM(j~NM62BXpgweNU"
        b"^tGJImt=IHpZ6h-X6}^QT**a`wf3)3rAg$IB&6uh5n2%`#!i=@MW|q|^5mq2eh})C8g>>&L5F;Ie!Q#^0%XX6<iSeGW`GzINz^%qrTMUdX|%<y66`4u7~XeS(349FP6EV<%hc^z`1E=LqP@Pc+FWG|cTb7}AUCGOW8TBoJ?jkL!Z9lmkx02s6~*e~BA(n;75j<m_I$NIvS&uDf+GJaY*K79mQJ6?xY%|^CNTeSBe};u3X^Z{jZO%!!p=Z{C;voXR6cBY9mZHULT+RfyThM<<~q}`S_|~}>GM~L9W|sO_KzB%hOw)0a@iWl*{K8TfhrB_VweWoWr2+U4WWVCe)tA@Mp=gYLQn0IH_06#gsA6~XTXdj5G@@?F2kZFM80!E6Yhl3Q@#;{>DQX(CKIGqlp85s$r&LIb2I{}"
        b"xg=n^d!YqVUo}KaYB(}3gUj?G3osQh#}c1*ql};dU$o1G4THIsNUwm@bcqGXR5x2SQ#n-3G-#y9xSnQQn_YS?fQX}iRxq!;xX!s$AS7xA@{h=JIJ%VUz7s*zT}CSm-t13uv)iWhOy0;2<RH;~yN!+3U=dM_#g^)cHz>8n8iGHf?SO(AWhfUO{CF+Vf;J2WePv0qK|?3#@!b2s`iZu!`k0p`eh1|14GMT!$^C*acH9x}9jssxm^O3hCT^*mKKhhWn^Wjn3topG9Hq7V)M~p;GfZHG;L#j&9J&(k0TVC%TTS?ikI<B~R?zR>`r(iayucB1QI7A;ZmGcI@pt@eJ?pAb!6MfZ@5DVRInZT<>MHe*Yx%bz=4NBH*i;sK$WRtuDw<;rxD<hIE)^tO`d&V}!WEI+<z!ees7q{2"
        b"4!E2kJr=w|6wdo6fU@Gh6}9a@<`CvTFO4?7oQ9ZTs~#1$DyYt&KbV3saLi&DzmTRj5kVm}0@FBbfH|rW_JZW<FRb;>mmM1oMri(wnv|U_cKi7x4I6H%e=LtJ#B7#zr$pDN@wIrwOpZyHAjG2w*Q|)d{UX%W0SQNZl6s7rwEL<=`Of2X#4!%9&0YE^U81Qu2B(k1(a-0bCWn^$O00H3Is+*HCsPf8YP-03(>)Zb8<yol41>=X$ARQ3X0Qh+G-+p0Mm6IWeL6;BL06zG*EM5Ucg*&Y0PiT;IacxD<}tOs_W(~bByulKvrHXG22ptmIS`+&7%5r`Bfs?d*Ii~V=>a2aw?>U%CAI|2i0}|+$dgs4k%6Hn>)<-=vwnOeBGg3yDowkNaW#&pXNuXN=NhmON=(tab{x=*C(rv|"
        b"{<N}X`ah;KPA-xq(ApnG0DE-)otpLxyc#Wd+g+hog3mjMqZ4Oe{;oQ?8_Iu{2OSn{3VqM*Z_&|;mFKk(G+(D}`CO~rDcUILH}S3jP0Xw^08|`fiOpv!|96+^c7;a(4u@<iev1Pt`XO&6vlKe;Fy|Hh2;PJ5BspRIwNzCUfZB5;`ER_4y1-;-QVd`si8tc+SL2dZwtXalfMC5bQW81Qg_X~<DTygi=goi*nFja>X#5Bt3ltojUJ9XpM|Q->{DS?H1*&a|8%36hW5slZ1bmXo&5tv(&Vfg{oqyCBLKz0=k@3y%w*fN#@4lrccTQ%=>&6O`dzdT3f2dNL0mhIzY?X$W24L)KB6>b0wlZg;`?uC@K~H<oxckx_<?em|EVM#f@Jo&zGY7sADYLNB#&x*!Q>S*>I+ZX?3qo2t"
        b"3{yIM57;ma*mIBf#3zMMoMm2)rKC!|!!coa8fqP00u9?MmctoXoi+b!lm7R#8B9^fL#g2?XXV|G#NAMe1<Eg_46d#5Gq+A9Pli=AU5D#jZE<Me?~*cn5-ZI+kecTP&i*hEsPR?-yNlJ$A<W}XB)yyrL5qdx$IHb@ESC3h5jKa*cRu>NUB8EeXpEj<-(-^Ro`uGhV<YS2<;i2O4E(`Q3^|?GT9_+2ALTg4K^Yyw{y2fhJUw|0{7CPhfkDt|ZhrvI5wDA^9ax#xLON?6F~SbUSglm8paK=}YJ|~`$CTBRP>#PEQmTOgZ^HP<sB`XJ<8c!L3q#-JLoRB$6M=RnZorqX2-85S{FJ}HrguRbU-s~sJFOcn1+;}2kLOm{@iJ*EEulG>gYj5hReaNRY>Pq@>Yg{H2;DY$cX)Pv"
        b"W{Lvks8yfQIIsXO?M&XylV7`H|7Gml>j_mcfZ5LlOKs+3oiaCPt^?|{fje9-Z7W5NE^yzGPqT4UlLZO8W~0qA1-EM$YruTEQ)<CH1cE{0yss%^^kpT)O!89ctmW!E>E_uIw=`>9GQTAZ2l9$2zxr*<;m%y3$O!%Xi>1-9p6fqc;f$;HwcX(Z5wmL$QQRr}aXR+iUb%w_zfLEJ+nX2rc?tVp3SWO=Qw!R$V7&mkHYliM7uK1KfRXRmV2r%5y{j~6D)V3B`e0pIRcgfaO&|&Vkhn>13C9HOXI&@=t-Nv2Q65X)lA3{NfuOr1(!PjOLAT?PFy^D_E#0#2b1lBh??7fsQ5zqccM58k$+XDuw%m?2WKOdwP#T`}Tu~IpDva9?CJBx{_PBANa|RUhLwFw;LpJ}2;x|gPi2DuO"
        b"s7D(Nt3)KiW-e+l-tj*Eus^^zRI}<m&4yPMlS)N?$yAz|ic@|r2Wn78PH11Ko`Lkq4j9bN#7F$wNjAca=Sc@=yV=gb4hoj>IeZ?OT)vsl6@mx>OSK3~hRDSBz3g$KG<<Y|A{qsCulf1d7WAj>PvhZX&6bVpvNLXT53c%48wxppqTmSZl*54ll^$!rcZIR7Kj-gw8>-;JICo+Q(lqz26DTV$J?@uUR(Zsx@6WqG0r+#dZ6x(om+ztpGV>QMlO0AqpjN=a5>6{Ar&p9|x#IUWy^20%XZL|^0g7k2hc+7x3?=V&)r&z5AO{<Q#uBnqw(*lXLyR(wT&!5_6vX2WG)V4TAIO`-ZJ?WloFlI*ZX87b*?RBVuB3O_#p60B<?Oqm)G7Q*YE;vdt%)*AdIMM$QDO);pz(mO8o(rh"
        b"hDh=iS3TdURa*r6dDaBBOTSU&VALB~dXs5MHh7O`cnLMOLGL++E}tm=Y8&p_ZF#eN8O@800(Fq-QZ37qYh!Jc+yM{Gwa^$Qu#+5?P-33E+^B$38~LsW!n;`WqI5iZB_KG~^doEyqSJ!WeQTlHa7AB|IX)NJ00jxfO5?MQsRCt#{+D(!T%w<oE&geJt@OW>HUTnte+-O=bl_?;=0*SA0MwMcYw2`xHyqPGqn{!xJck_p$v8)ZgP~7Aq+FT@UmD&B&LF&+2J$i`FM#?G{&`LYsm_ineT)$sFmyTh-I6R8fMvY>nz)}IK*&I7_~dXcRgomkQlg-9-n^*Hshj$}?pz={SO=c<+Ha?79{W?JYq@kM@J-@~4?N{iE+63otHUF2%cts-j7z9ws+7+Qj~vW9a#i5@#a*)a)39D3"
        b"R32)>ISLf%ZuhJx3d;JMJRr~)LPhonmPlwz|KQqX2W7?Q0&86|GNn@kRzvCu3yg)UGjSHY-$o%mlRh(KE!ds>_A!Nh>d0P*ny(j+D!n^Ieyvvzj>kjs5&H5Ur4qwByuA?&N&OEeGaHC5bmX%&7r=-OPuKV@wYZz6g*abEIUx3?zaaoRr4PW%8a^kcIFCO>N*vsC9lT&sT_4WwHCUL|Jv%ovVa8Os273u&oB(I#0gz$T!=h-%BkN~y)*e2@ZP64JOh?99ZCyeA?dD3~b44WVFS;XJbm?VR0wB>74c+yAlUFltzmr=(*D1fHm;%XkpFV)p&>Y7%4A{`OGKpY}O*clOK&wx6vq|OkmRr`8+?B&}oBB@5cEo-xH`|%3heGlHzQf1D&IiU9yxm|<n!xuOu!}MrczY%0TsAF1"
        b"?94le^^gz|mm)B!KmU+N72Mg&ga7v<A`RQ?M<o7eBD;CtsY}R*EbS^NS?nEr^Ar1ioZ=3$=^y_Ojv8<)d(*4$J(UG=9ufU)lcl+pcF(3C?i|H@-1W+<I(u%Sj0Zr)s$bPOT67MxiIP&?=3#n}(N5{hS+JB0wT00fny*7#9Sf*WSB45*qf|zAX4a2HselqxlhW`!b&zUI0NDWB!R6`sNd9J7JdzPh332M9_9C)?L2y;6n=c5!?{jde@f6Ty9?QiYSKyV;w<u*G5>v{YF=??tY|Bo~oX28>0dF-hx5ijC5qGyR&8iL&2*MbnPIZJo0dCCf)|m4Q!LUb{52M5us<d<FM;~qY(eVO(8`5M{qV36e#oKT%b&*#3wK$Jw$fe1ZJ2oTJCTC#rtDj=1@M%d<W#oN)-!2mKs1c2o"
        b"O2iOR=$?DT8a>@8>kHI`{@0`QMb{m3aqa8BzEq8D%jZaae0=1n*od1%#;qNGn16;&K4*XYkyu#5;5Cw5UjqpxYJCO&^y~^9i%o+!7+Eo1e+#_Rjp1>65nC71d<Tz}Tao$tI0}B{?Kja1X<tn8xMB3}v88ewey{XfvDwF4;4i+=G6J+xo@}?3=FsXFzHM@<BVs4x!&w=3Blv!iAW>L64w~5#3x0f`!K95M<|Hb7hJW+d$G4RF^UU{Ba>?NyK@-l1KJEi<f&?@~lu`^%soG}vg5P=F>J|MP774#y$prGg|C(7zR`d~i-%wu$z~`DQEsjfLV$mMli%&JZ27dqWfr44eY(n*t$~}3MN&j2x&h^d8QCi%wViNN?mm?x0G4SF=d_16()9P9(18nVQ_ujX~X8C8_6->Ed<W2db"
        b"VwniAs~0$(t!9a;s{Y;2T*0x#Jy-330ET4GLyo&EFFR7*lsc**q_}&AB`koRR6A8nT^vhOCH@J36WJ+G0v1}fTs!qxHaO)f<_}=djyo(3%`{VSY)3awUj6<QoGMu&Z;`t_PxaArG@t0M>xLVEq#)F}0kp&c^v}&R{i*L{9xC?0OmBa~o;KT_VbN#7f_>gt9pL0cxCc?q>J?EyRPcwmaSzbx-b+aK9v4<@zT1xRYM$N`V;F32@A-delZY{>7~_05{xG)94D@Ty<fRjhT=f!q0PwHz;$sL!PqH<wh=FvRTi`0IPzSsZj|0zh%xHn1VX9<?iv*LC1vWJbu;_jNF2o-VTmNg+i^1(z$M8FqHZ^u4sKmhdxu016q=y#}MNT}`bu?$iSN{gPYy(XS=S`egt;#d22FpLZsgHdo"
        b"I2P%Wv^dLdBo0cz^Vi3LFLhhVgN`E{zU2vPoT&51#aZqCLy$D#B;DTY!S*Y_HeDE9fnduq#Gk1RF`dTMv^19X^zo33qvzcGWN)71G3m3*GPM6tlkIK=+(r0$^OBr>o&Um{qY`R}c~vOu%9}APb9=>DC(o(@HPh0eLo?P}Jl(Q_unQFtmP-i&4dU`>-U!7$JE>bv=Ze}6OwP&%Q&a(Q(u80R$J^0J1i`eJC-h#)!S9p^s80~V1(9(!bk7S>Sj3$?RgidDQPQQFqed69&Z&hdBZ3s0mWRtETv4?Gff#|c+PTGiu+vm<*(fWd+>IEl5Ji<rvy^~*XE#z(2{8h3bfJ+#b83#K2348!1wwe&%*ELPRF!-WpAR;hMcgfKU;ZGCVje+hodKn(+7Nigsfyld8^olw(7-&nKdKzi"
        b"k8ZKG+y{A6O{(`hTvi4=rp&va5EsC_qdAQd=a_we^phioSTsoPYA4BmcRZ9$_&3Bu@t6DV5(sE97$FguBdm4r&!HEJe&?rfX>#2JaM8R9QqFr5U*%V1;GNDJQcyd|v6=^o^I*g7-3j9SFZf43?-hE}<<Ui`#{{O8fxw1#mjdB2BfaI8Pv)(JIMIo4-dALB`7(jE$$F7k0VeJ_me&CBXml49-OsjQb#a;HQH0gWU#!OvmXQD^^^)ZPDT?p*B)zOka|A8|E{;Ir=ympB^~@tUB)3pXo@P}j_>s^H)vvHS4LwZ=glES(E43&*`Er7z;~B!epgbRn_|fHnu!7I?eeI1lk@*EC$@A<QPasLcO3JHGYK#d0)CB9h^e2GXg*e;;N*s6ad>mt}sZ*!;Z3`M|rqD$tN`Aoaey;}_"
        b"v048|Lc>6;RD0L-V@h%t`QA;M;ME+WWL1{YBy-IhgO-yC1g5d(-51|&LB$9rh}Y3}V_M~Sm$8FL%fHa$ukNNQ{%(3G;qgbmM9U+X#fxZ#)W0F$YiyH{yp`S(Odj45UB>v+yQVR&@&gZ@YtWum=qNvK_nyH;)z-hSpnZVK>-ONVc}G3?*LO3NQb4kdz<gu_B0yIpQb)-~g<cCqVmJw4<~`OpzQMb~5gdQgCjJ{YX%DALnowsR$m)J`6CgS07?gX8_3J)4Agui?_r%spOt<1XojUo=lz=$}h#JKe2BXZ;P&3B$?gA4C!@}`ha)chQuj*U^GV<_8`b)wHsAiBi?B0D^x}Iy>E2!j+!8e6G;bry<hS5qHO!HY<y3DR3+*KnXECR6Q+)6ot*I3It25d{D+C?6#-2&3iHZRn;"
        b"6$OE3Dz#%50;VZO$P5yGvxu)AY(2Yc$MEE}X~-vCJ&(y!ONoc+Y@cUl7$Wtc1*W%I@uMz5YtO~!r({JaR2{cS`RyATU&vpcv$80aE-AakR7ZxkhISO|k9o@J4j!C6;D~3m@&?r=#x%aX<uIZoV8V9|H+rxwONyWx*0!zhfwQqdUBT5*!*H<8sp*1Oyw1a3CZ8eFRJ+(4mbM@g-gc?Eyt-vCdcRfB#nsy-qOm7HLI)ZmCY8F%jZ`Nq<<D(Rk6jp+bA2SsbtAQLFdJoaJ`TlJ+4h3x|LcWb>fIxQwp(h#7ht0-!q>&S)6o(t>i<E2V&YSoX-`Ge;6JZ~TTDO6XPxF@;sTJ+9Cd!)y5D9dE`&QmJrj;}b*X(gREuQQ8f_Wo(f_}`M9j%#*!^Cj?&_L=qWUKolfi2oEsjvq"
        b"k<!lBW%QSs_70_%yV*{R5O3B|@^yjFiM66ICEpBLu}7{g*r3K9&@o{Et)B%}6FM?uSruI8L%{lZ`(!OmGD>_H%HA2%edi3reOe+T>tFQ9^YuVl$O-?tc9fxBH2%{(x2&LOPb6&W-jN`-Va(l<Uhe6}?He&~%y(R^HQN8)Q#yL593x%$C(TS|Q^z&CrY%8^Xx*~2WGm|j$W}`1CQK^f%i--OT@{>lYJJ?9(kzR)ThgEu{OP$j(-2Y{VWcoNqdT+Q4U2nxepoYAjd(DYR;4L0^`i(GF@8A%>6Q0G!@pG>j=u1a$|;K)+Gu;wn$ZH(O62QGgITda|F6wS*_!aNi?tMesFYH1cHTq3gYm9z-j(jGLrBVp513zRFVr+eKT4&J#YdWs%5|XCiijeF(z*C6!>dX~6hHcurgC`i"
        b"nQU&{7^0HC{0vzlA0a;ZhTNWgYjYyo!iGdWXT0`q5*vp^6^`;za#HC4KP*UO+x-1<b30;fkf{tzE;xfye8Pyq{%M!W+G)6<L~hJuUzW++GCN3f*}Qa^6G3a!1F3hgUHa9u2o4$Eq^0ged^FlvKqQIuh7y<zhJZ}^mH6^ONpa~-&zV8Y-If~(A{Jsrr9ANjP45uEUKU_4ol0{Q@O`~Vw+UcJyG(SlF^Hx`tW`}52Jiv*tgAC9Q>?I$B*tXh*sz#h?*O2ol7PXL#2N8K)|Tjc@`EcSAoT!Bm*CJ4JmyKD_zW4p>!tx0-^ruZHl}aqJgg7V(gG$7UW2e*Y$Ugw7erFREiXmxL`Hs8#EgQBixgTQzmEIYXJHx4yNgeWuvr;Z!`m)DPl~P82Se(PGtAY=Ik!b97(|S7UYL>s"
        b"@OmE!-{dl3^Z|E3g|W?Ului_$t1P6JHuTFa4Jg{QH>lq#+U7wG9@qKgX2(TYOx7v9-)mHyNeD*>(M!I|lO`P$+&1?A^cfxyrU8CR!gSqq-%KiI)fh)^N+y1CG#K~;Au))G%JZ6O+WrZPd+!y1Ar!n1j)3iWuNg-c)V$Z4R_w1N?IkbKF+mG{&{KS4KKyWTmlwg~!$mufG4UEu1zo)=7aq}+A|Dd6D@6*4PXdi*WDhS8Z?SqdtQ?^djlCiNGab-%AVOG1IjO(YI~F7lvg%Ok<Ry>2lTR9s#%iPm3xc!`9la~s673^1)+|xl496{82p`yJz}Cep%_@XEDGSU(BBj5I<PdVsm`x4)Jl?XiyrfQ{?llh&X!Il@dF<{U%zHHSV@jdbBvU7bYDwLzkWhHqyP~OTeo|XqSx8p&"
        b"ISq7$N%n2Hm31B8({shVPFaVF`<!MfZ}*@??*Gwt_ZWSW?jqY-&jpk0R~AkO!!BA1!)>t57B8@%K63V9sNgv~NW-H9S3bz#J{W&4$McNa)%cO`+c&Mx!NOt~D*nsa+e-XrQ6vnhpv9&rWIjt6O;@pS^Nq6}X<quTC7*6x6aru)QGMJ;mN%LtbXcI8jD*n2TdOD3GAi9{+IrS?Dhz@8@OcHtPNcaz6Xv-kP7yI%I`LeC)TtNBP6kBR$Cv>?p<)ih>E&@=Ph3M_lv()X@lgFTWy56c&E(7ksvoPCj!@*=8Taqc;^KoqKCR4OvaKn)`Xh?=k;Rm;wg?G##mM##YG9sFvs25ic4^YBCgHU*9sgtCpm${T_+w~ctXFFvG1m=30qF!Xl*TXY%{*2><|RP^N+NJas%1Z&OvV6O"
        b"k!7|LU1kli?hc`Vfc4v<>o;}}&uV+uC=t{IMLat~fP3*r5C@!nT4oKdt1>{tiR^_(MYdp+AxH?CdrSs7KI{G(DL(PsKRG<DFv8H%vm5D_A|$qPua1L5aL3M{v!@v3#sDOJ`btiQj$h^3dNL*jX8`3uK;f%lZ~bdyR0|GX4%j9tttivNK<g4ta>FhEk5V>ejDi9H$HkrrhruNw#sS1kKdG}sn%I{Knb>Q^4*I&*J>S@vQ5Bf=obRaqq^Qt_H6!Y+?}VF_o7WEfvYUd*-umRt=cWd5e{V!_(+0S2efQ{L$(Fu-&z?ObqzWF)t2kbZ?+r3UnCIgw<sw#blJvwsZ1G>5%wHdECR)caTbFlBCwYgUyu0j`T}#71Z#_E09e6)4rtmd@WcWw+VRj4UDqu0y6ei6s{Jn7L3S&c#"
        b"p{X}fq7kCc{b`j=nF*BrxZiJYIS<NJdIL(gc~&FgpgFopq&l$xhR$Jal-K#3#3q^qNqztHGH{`=a5p=l2kB_SG`@!B{Q4dLKhYNWkE?0g>YRMdH*$l?Ih#S9?aI28lCc#~etW)s@`I1a)LoO9TY$ZbkaRVmcMHKT8pl-h_EAjSWS?-H#Ca+Riu|u<6^=c2E{p<brsUMZ{#Y}C$8A48*)}>mm;YP?uyDganXVewPwVq{dXX+<mWjN<<foNiotN{;2bb12mp1kd&(1%cHcoM*=}JYRs(_aC`c-7D6R_qO1y@Za66gKq>8T;D6UU%W-r8#Ehy-r@WG;BLl)lp|i1`6Ds|Bfyc|n`rTdx=+d0j^7rTgM}#j4z*BynuEanB%tC{I6NuGL1@RI2BWp8%6TKn@yS$SBFnqNh6<"
        b"qiKwQj3@@I*$OE3aux^^n8c9uepRe%(Zbb@$WvV!&5Ub;aisx@hkbU|4ImN3cRW1rc6dRK^tNCcuC?1_Ib)85c17)VWx2t3@K9mUuIuX<wE?F~{@Y6wQsKw+6(ps7RX04syWoBoB{o%DCNEc&=NPUnJ1$G`&Oy<GBzBq7=tcriddS(Ogx6^a#5-`Z66_P>Xhjk>e(O{JE`X$ynwB$G{1tLSxlcT_Q=Sf@j#ro8eZFO-PRF{!i~QG;(BI)r2bwL)o&uSE9FA%LkO(HS+rh=&9BAdM$MY7jN1!%={$DLi=<q>u<$X3($*3Bh{tPwo;|+WR&&_1^8yDc{aWOYjdTAopm6^=?Zkq*N^+I)*)ZPHHxj|xsG;osOF97`>45^jOc^IpbJ~z@tbk7X+Vc_p4<*^xy1DhyQOn$Yq"
        b"<qf;UP{~#ad$IbPf_EXqY?%E8=81z4PMe>xEf~Kecr=MkM~yAlHX?$p-nhkh`JBZeAQli8<F#176S^uSsRegL%VRhlTp9z&Yi_c~bWI?#vJ!h%SS?cp{TqKY9-CtP_=k@Gmg0;mBOy@AO?44W$Za0q#GZ@4bgt8Fg6)!GVr~;vO~-w*>Z`N6DYEGyiojc?f)m3=hq*73ksvRHI%=PvO!_>)R-@u2gtwxOa%)vPhZs}Qa_Y$1@64dM>}G^x%k^=?&%V~)$R{gNmU>H-PD5P7&!cc*01qc}qO}t~_!;x=?GWmrzPGNYT8rvBUm^+aaz>wsMkTpggCVY=HL`uYrWf6T?3J4py`Kq{hdq<nrzR_MiEIq`sgOwW)MX2AO!ka`<+mtw62DE%JO{94eeDB`W?z7iwX{)r$>v8C"
        b"B1{-r?yL81b)`hO2`Thwc$9!R!QL+?whI8kg=b9&%u8sY5I48&9K?Rp5%_?eA8a%%!4F9+w4vnJhT-YsTQ}{B=|BEg$`>6vA0QPIpuvBWwV?#gDvQNh-r-Z6nVY-$;cna}Q?<0|O3LpF{f;&K^S($BpSwQkeGH3wbLW@70926?Lvj}pINpi(@4UY@9479sNRrVHoM1<-c@zXt)&{$OjJIfb#7VMS+OX)lot!FObt%Nd&o#*@wd>*DDEH4)=~w*mQK;$Em>9V{&Q3i(9zwuf4e;vF5D{1+_!b<j>)MDS9$aFbj<3*_q6}A$&}(st4SNPNeDCrAHaIq~;Mn25^I)Y8r~NrcN&N1kN1GzdFJkA{@zuLIf5^#mh>B<>=`p5|8Gj8z#1_OKRGpPzvFww9!cil?n<-H1($o?$"
        b"1u*7>ovPOj`o@{ZKNQMW8xzdW6KM`_cii^72^6R=X7vl+KxG1G74Q;!0RXYl`tB{{MrM?l5&wa#xdG>?9#Enc0-@u^s(%KFZ5KRjpGoy>BAw_&LbNkc{Luipq6Yy<DxrC;p7Rwr)y-)(Sl@OPLS$3m1O(=Ie#=v9IlSge;m^V69W^zmrrD!);${EgJV~1oi)y7ju?ZC*EkP>1u;UYW`WV8NBv}^2#OwFOq1I0Z>w@>r(;Voi^NDm5wEJLw+wEQ!+hUUmzc2A(z1<d6Kc4_KV>DsM$Z(-ZlsHm=h9<T6ewxINx&cH%G5t3c%Mz)%dvUfA*}7?bq2{U8u$@n`u8?-i3jS5j65_D}FL<S&+}mZgrO47nVeObc-+!T;cM4Ehvx-?Rw_nc0#zYdE&^`iQRG^^sP4-?n))Vd3"
        b"p`758BDsBF#c2*n<tzTh&oP+N?|nml_>D^RQv$TXoBpei$Z^3e`{cIS*z6X4SY=-R)1xQAI&itU!9VIP5x0E*CUfi4`v8U~pLWU`C-%yUrPOV2A~0KEQR|;nFl$EC-u)ag0t=)t<O>~nCr91p-IjdJ%}Ow#o1v-a8ukG2-<b|z*s3Qm9i~O&jwJEx`7HQ11a<MoQB5%o2QK4+!{v~5#XJQdKrZ+P&?kDke2ed=K%(|q=ar;aTlUoTBCHgH<xhLcp+@$RO@{<qng~8xBye9KvzJIvP(ioOGPO_>{gA*q%p<VH!JPHrgY9c+DFFCas_3(;9V!aJ!1sOB2x1@JZsRLFc|yDd$d`(vote%J^hmeK{QACK$Ua1hzDhe$2}Pd;NmD8IAzvJw@IW>*!}AX~4y>w}E{tQdI_{_D"
        b"CUXalV&ixCn2Em(ObKu-E^kWmQvDj3o_#LznY2wSo{#TLuNFBa%95H+fYfGF01DwB{V`;2?-hl+9HNvd#xdlOZqu~|ibq3xT!9FL@L~dEo8vX<e8EqKDqYKj-N#oiTh{cM+KRH!cq^nGFzOip1(2*VrRlsHAPhm#heBN`^AW%A1=!CzMlsg9$1D{CMaGBKHritvA`BnsSxh0cb^8v2xzwurBr27m><4|0OgUGhyZYZpfZw%Zc+{MDlAt^%BII5as@a}QioRqlpk&3aaL1ZYHn8Y|(mU(a<;x}uSQGLw-{U&FsZyU;f;T*%yx|(qQ>YnRo*A}^8REoGQnB+T1o!$k9G;;R*-V+okl$IOWEB*_dFyC({$Ujzh=`0`V)PJK9Z_ociLSJgHyCJ=em9Y=p4%vLEaZ#53ZYPb"
        b"Fh`&E;3cCO&jb#ymu>Rr9^H7*f70ueNBFj*Db9cq;)CnLfV5PAqk1Ag>6$e<TsQm^%R_L+?TtF?1yH#RsRIMNrEahSL5WrJHz|9^QjH@|D_I|C0)TT&w%yud*!|FVcnT@qny5M~+{G!Z-k5yy>`^EiQOpO2hnm)gZ4*!0vQnyAW;PU{n<^7E?dx}>SR{r{(fxZYs;+@n#HblB2v}(OnnPt70@I3qb1<F9!lrnI(S8&BG@{TF)fcx@Uh8K0CYO_Z`lPxX7m`0xE~!XRjXNA~=<VZRN1+@c`&L0~fEe=D%Y~4{2p7q!EvMO5mW-c$;At?jxO8r(rGX4RPe`ak+avIunNN$^0Xww@_cYYAe~AljOn6PqWnmDpN*?6O<s|*8-@2`*)=MR3kwS+wd<A^G)dG-28b%HpPPOg6"
        b"-3t<$yY>1dKlLSlh_oM~1d8LtUCj~$(;OmBK$5xP)2XnQ5<ot2ymX^BB$f!3%up1Y!|rUTDt6wHv<gOwlIefJiCnuzeISZTZkNZ-v_~S=B-0DGM|gtY=&U##j2wKm?r3YIKPy}2a5<!A&i8>vlWZsc^!6sLuh){3o~Xvf<kwYm2t&+-0Wlt21w9|>n>!1?z<Y8|(T8rFGHN{yx{48yO5&N5zI^g8NXUaE)aiOgYwSdCgBD|q)8e_uu9dDq_%pMVfH>6>TLoRRnbZ;U{yyh=Mln<W?`Rf&gMEgj3{<zXk7OKy{QPHi$L%kbC~wd>9c-S<Qn$ixj;NNOP>K?-TnrzQV5Y{WPA`TBN6)(&0>~ft2Lr>RKgD%%A0CH`_~f5~rkH5KlScPDUQ(f#p!1?iSA(U}!m~PBA|R?6"
        b"Ht0}r_8dFdF~y{zc{#8~8IHEcLTfqJT)KemEvOA5q=fi$^d(WbWp9S_*<X!V_E>Wy5Nfz!+KspR`%928yQJ(yK<qV=qNt>vQUWms7$`XIXBb}|BUS^DHj9w@l1(?gZ!D8N*hM&GkPBPO;x)OhC>m9H=OW~i>aDkp1&8*I{OH9r&_k~PO8mQ(&xUYGxE2_z{Tg?ww06hrvrpJNg}FxHw?HCgxYnjdAJf<72k}baXdogTgtr3O6ejG`(+#&c*LPEnIY(ei0!!f3uwA=h#T3O3WeJ$1Wp|;g9j4p{KDq8oIKP0Y!%%ZhO{fa)2G*!{O(4XI;uQbE5L!lrha6cA;HEz$G6K$5Pz7CWi#VmZT?CMS3Qrz+#AyW4jw}P>K?NJd7Ej8q!A;2|8o|UBMy&`*I)%<$h_)vTX__--"
        b"ECD<^EIg1U_;wsm_tW0PMlVi*409B1HaG_hN<~l#J5qL6U#T*3dJLd{<{M!bhQ>F<DW#zdvLM}*|4Wy}BDn0+RD`<)s*AWFWs+tnreIu>N^BPGlE-p+IV7(=Zd7@kds75h9QWhJ81qA5TwPFUfCm+MIW0Vli6@`;ExSWFL^|&Eyr+IRayHh7)tAl{D<MBGi?T4c{hc^Ijo*PQO7V7VsJ|1`ujYOypL|$#GpAbzk?W$rh!WfygO>)z_`w0d=wdH#9&178sC4Qb*&QYV7_idJ5w;~`wa~FQ4?^Kq)rqeGLISAN|32y<da|)ip!<0PS{Z2bJ#RxOdon{*GC7FUXIBy{bJjO>b#SVO27W_2r1?lIYmql(>EV&qyX$5O3gIO6!qxND%9eGDBytp=m;GWHYmKxPXkpCc4c)@V"
        b"(he;Q$H$c|?NF)EVFX}1k7(G<3L>-u9#@-viRhg*XD!lc%TvAAUey!H1kdPxV`ZcQmzxL?7O6=J;`|fPEsu(|rBaRfxw@E84H-;lnM%|G<2luexotILcVDM-QG7o)@^7iT9i6&e0axe?Jm1#_GPzt0ln{|K!Q{3tVGqwkPfL=@z_K5GRFPGfxp+JY(t*auAjsQZV!|*E^4M?yYF$yRWpGI~e)QD;X8lz9O0Cbe%zPt=4R<TbF&>Z4fl5GrMU&HsNRvY{zynqai}PyQDw0VE2OxevpQH3J`XFJ9ui5sM13IE>EFkVER~aZF6Kr-TqxjZB;LPIvbrG(@AOr=Nk(<}b+eoULIHss7f_7%~XM~NNG6SU<QB|(7K7w`9^J-Z8?slX~?$HP%{3)EYvue7&VeDWF@D@(^a{ZOX"
        b")CDa!W6Nqy@a7*J`8a2*N{LvOxK6y8qJse|2G@{n5Hed6$XUP>I8)-mSQrmv;{e4Dn18-9Yw>P*ex=t-TIXwkPSyj&ooOhT%qq*&>6Cr`Z{<O8xM9+ugadB~eyR_1cR2)C<XGx2Cyei4IN@AL7!w0vcQJfJs!SEz_6}m-lI!}7><ZJ}k5F@sD~0&v?e$aTB~+Nw%tOvMlv?n#%DRyTDH)qg=r6+=u!W+@ozgpE7iZEDf3A<T;mqnWQ7@~OOcFE6gC8aOI;PO_Ja4Ub*PasDAVzM7-rnn8nS~-eOwwJU8hN{1a4UjJ;1UPk6IcaY$?q|a+Kvd_f^>U)+y>xPV&;|PxYL90WOBY8Y1c~TGJx2x4yjY?3w-<tbf5Z;#KI{>e}-;_?~Iw}E<e=gT{%^-JGzpCqpZJo*dkWK"
        b"n({@#54N1<-L@EOL*d%IDlffR&C;1Z)SVdF^N*LQX*`gExkR|5F`ZFn$Spxo9awz5E!5miID1G)8-#!?nD3WchUAp6$8!ql6|Tm{66MfJ=Ff)u!p*`Vy7ut|)}~Bp)fF7=)nA#wOH1UOGQ_inp%~yURP9oRA;|~023P2s00000q0{iMmb4TQ00GsH0hope&_}MCvBYQl0ssI200dcD"
    ),
    4: (
        b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k;Vs%2LI3~&YBI*2B<_4*IY)H5pDx{6g6&HcuIj!+KkRd^tt9Y3{a7<+Sb%u2lcMtZw3mGt^a*R4P|YBo!a3VhC{3;%OCEJPG&3d3qvQDRI{~dD4|cv3Qm}6N<6~y%`fQ7|ut3a#C^y$Q+j4`^+t?$9>aAnyTQ2rm#2)Xoq=I2?5Mf4gXzbod@x4UGl1n5sLfo9;VqvVGg)^FYq+4Hoz;tHxMolgvIFwLBThxP`6gEq4F~>FZ09=x!lWYVyK^3$ARR?c=;CYS+!FZsqabcCCoG`P%->fIUULG0;rm9*5O^qa^C3|rwJ{5Kbkv%w=j8{}|u<zp1J@2q_gVBNP)3lu>Uh^?r5J!|oEs7}eg9l7;EfxF_v2s!ciow@L(Ok8iV_(U%"
        b"`A9g*dVC=g90N)RBKyG9#k(IG)WUF1h0n%e-1wr8XyQ=RPCF1R%wWAz8s-DRbny<b{5^ebU9Gde+RG3yClC5d91m8UN+o5++a*w%xHUI8S4j8*H)90!``L-OX>|q~V^`}0o?H+3t2rn^nsZ-Ke)KZ0TLfiyG6c0EG2fZ%Khc_Afd2?^kkvQOuDWepvn<a$(<%Y%wS&HEO-YW`>V4g*3qMze#~c7%x7FXimd*tu;Ud9Dv?lbvCUq0Rl>?L`mH@jIzd|}q)Z?1JW(BdXwLqQ@KR>|eb&>D`|9V{Q1p^{?+yyEcsGxtI?{lLKcHWOkxb{o$LU3tlwqK&0pWwpUakIJbI+;6$R$0yGIorbc8scW{qB|lkn;{eIBCJd2hJD9A#nFlN#1~=EdoJKvrx)171PH;>(NiB}^3uCr"
        b"^#3`rjXV1ImD9?ws<9NbB;&qhT4?sOZZRd5UVIlx^=`)i{p6;5Wujp-Mj9!8M){nvrxDu1R@<w#eKe7c%Kdm#;6T+i<CtekI2@Hw)x_JaYG&X&Hs4i<PvM#Fj&g*IK|PafK;rViFDxe!9q2uANA}7JdewW!Q@a&Gz++);Z{WRvT5*5{GK#oRC}JWK6V10b*7DaIZ?@n!6zQrz@f}B(v7{w5t9fYKZhaAAP9|wvkWc*&`>>uiNVBf+^tS~XL*X^6n%UC%O>J~BCTr-@qUPWoGQgwE@m)#w3O9BKEO9Ng@%sPYLr0{^ro?W(TxzHn+Z}}gO^+UVl7G7tXu%)4AOK6=0ft!m9zX+Jwb;$aK!0mN!Ea-btG1I(ka16bP^gCv8Wyb0_T^Bz2ci?l1p(&jZiu-9DkIA|K}n%r"
        b"(ky*4+3oI{%jQgWPGd*4LG(l=@B(zYF2CKOmR6k<9(;L-+#SA{{;boDY^rb;43Guas(O32$+kr3|E0$@#69i|pF!6|wf>0*bBCDeLah9x+hoM&>Pj}9AubN`rMrbrd5x!VkT$X$2nUFfs~wq8pTa08@o;juKrl?S@JudaP?UVfOe(U3c?_pzB;yt6)E8ehmC5T?`gD@@(D--Jz3b$g@Ba_x&Zve&j_5L#fnu*{WsF-Xjh*q4yI0e>r7b(rAW;Caw<2R;$TcE+oWp1EO4`x#hCLoZA%){G@D%{h`Suy0m^7xJMLN7ith0-QwJ0YlaQi8s2t~_w_&+w6oIBXnTaIEgPRK$-X&)+Gcl}!PWu=0ABl>O0vB(xoh~9$c?beNu@dq^sqaeUm8V)%f9tDp9+y+aZ7KE&??7aOn"
        b"Y3hEOtR3$53Bd#l1DnhwL;mmCGV%v5GH(bL<!MGRRB*uu6w&9I-ZW3GGj@@fd_B!)t^G$zF4L#P-iPc&U_HNF#!TdsAkPWh<aY~0SuH9Ys4s-7pm(V=p+i1z>A7*0jA*vF<s{=ahu1Ax(FW6x{+HiRK9EL5R-RR55cSm5&qS$J*D(A1bMyH$oMxtUaVwWZl{#!zN}t)v#c&+DuTeGhvj{DfiYYy+GP-(}wZfrJ6-Qw;w$Nw>;wkt#E+)Y58VsnkcUTPfal$8>&BhP>RMYGvsnYhDgR{hrZd9#%@oZ)S0c&raGEatzdf4<C!3i{!Vvs2O4409~2oNw^J-=!N2Ox+f3lnN@RI5JrAXXTkE8DgEu=n_>jZcQ4CsOW*D+&eey*+Q^L}Nu_Ndz(DTevETS`&av_A#@#vdN4)"
        b")>K>TGwCMTg3=v?FyIlQUI!c01hv=p7)x*K!5bbKc}(R63&BfchQ@86HUx>+ZL>W3K7hnyGT5Feu3Io4QSTYRR6tm*27^-xBZ3{5Tfs-O9^>TNgsSL~!kPj5i-jb40A+282X#EAITxUR$>LQwVeBTiR5NEsm?U~zBGm4La4?V!zkOI;{(ZzphlY^UqMv}0ovXqsseGQPrzk$o>G~y335B=0F*)hhH@;4BSAl8!k&j8tG*gRepYK3trm|DSR|kd`GRgn!u9W|%#S^28&2>Ue2&n1TYigExU-FXGS7(*-#7`|DF+P1iW4G8~py{}&Y*6$a;_jrU++kgGaLeG9yI{Bs|Ll>xd0DW*mVq{=0wiVa-8tTP7>zFyqc<b5A=>vuyg&It03Lg|9@riVdPX}lNv9ruhaC)%!Zv79"
        b"TqVdJ=o$(UJ?d|*^{Z+<I0vXn8_7+3B|$pHylT>6vUk8d<XA+m3Y2@i4y9dkFro6ov|C5PNWEOi*CwhjwB$W=Ini;oVGlNzprvG!X#7G}Z!Ri{{0f4u9Kxnp?feRfN&HN@8LWgiy5%Tku5srPGHTPPsLXprg?A$V*$PbbHVw7WIO8#IHj}X9qfWHem55#1ICwwD39LV(;`H^kLC0;#{y=MhQ@qgZuxRG&F}3dWjS5J5Iuolb4&3}CdsaKAK#`L`L~C1X?Pii3V}ShW@!82F`yxL)fbrOrQ>-Gbku22L%{O@i*VeOKFx%=w`E0d#S0dN3#ZZpZ-dFa_r^u8T%ly`+R$)YES8`PG;Fbd3`BdLsP1M*~zK63yV8XX)D?Ls-)bh)^qLhPWQ$&zMG9ody#{GQvGteCK^8zy@"
        b"HrP#ywF35cC}?VB%(@gmUXoX4K@qM#t?BfofhZ^``l;n&Owh&+DGr3hI;>|_1nZv<C)B<ucS!!EemzV&sW2acYD9CGO>LdU!v-@pN)68nsB1C25`mzgtymns4PMk}I{ARW)=6TSwf{T0l(r*NM5w1Uakd1c0I%`=&~S&&#%bwYK|ShSnj6+HI)2((!-ZfZ)kpad#X)_{Apgvsd`_${*m>zqQcnh0^rF{+Zh3XC4cE3LYTk&I_Y&AU{~JjNa!eb+Y7SplY1hUIZ6>Sh3NTI)8XM!hX`7c=;%Y{(zrN%>Io7{Y3W(1*%BWS4W}$P9V(}|>NF}pPiplD$c*4PEuYJIGJZC;2N)|XL^|`08?NGP@P*aQ<$IvJbtP+N@Q-9JJ7+BzxxMrLRRJ6JGH*VrY_e7K*ijA8)YR7|_"
        b"BJ<}kWqNOaN-$-~yLwK%rrKfL$|u*A)B#&G8rZ4iB&aX~O`m_YbKa<fPyiPQ(k~R@gSppKuAD{H8~e2#(1j$bGIf=$iz&AP@n);>HA8GWeEpXThUp^K3|*3TdC=$&8G`z6vR}d!(H+1#L}=E|k|z#(W?Q=u^~p?`aH=s!JekQ$2U+koCIlUq!pjRDXxumDN2eGdEtf7m4DXTQe}+vx`BU`F>%vE;WdSeCJMQAHO|c8wh$M*69vjs|!{I?lS(F&VYQw*<y8tR6{djW*>mO>H12c0ddaY}9@G_5@df6WY>B=69m(mMUUQEQY+we?iU}p?YvtuWZxVSd0K8g%uRTEzl>+clCAI1tI*Z=D-r?S3X9kFo}@gPTF)Dd=#+RpB@6Pqb%YX|y?FZ?4Q=ui<!EJxrr>o1IT;Jng3"
        b"z0dRjCZMCcU%XmJi-<NmaBWxG>Hg>i#5TOngHR0t6O*qLQj(h*Ef?lnUow1(J)Kh^V?3C6hPa|iE~Q;K=<bTTIl#3Iwu3ZF=UEUVU7a}eaeq*7=H++HTq(F+n_Z`3S&h`^WO7jTxZmcrU^T9KAZY&d5dAo&Y_OEia>{jQ0OKX|hynl~fyT$z>d&Ek>v)_OTF{ygr4@Cy>~;rb^qDf0!=PmXde8Ct)oGWm8?;2y2J0DStqR8s@Rhn|Jep>ynSI}H^Mq?d5R7iNYVdVCaxAa4cn47Dz}oVsZ_-jF8mcchr|goTq_!(mw}}ak++*jB=el>{ivm}Hxa#nMdR@CS4-2qI`I_F0-f)ZnaJrQz13O<FapduB@%Uy~0t^C^77n;nDL94!t{;GT)C*Coh`~S1+CLUiw9Dq^m<1r|"
        b"#z%JVq?mn7w-xspJ={&L*Np!(*HV9I6v&{rLHR@-bIkj$#vrZACMJ4zMQswpBR#M|^*t9)U-Zo13vaVe8u!Pm?jLn>jQ}(I)8Kbv1*FFW`ITOecA@)9tvj~dTC|v7<_DBoyt8@oyae}D8HTamR?2V(xxp7-%Xq8jjefdzd_UUm75%I?Zq6%MYKynp?o;A-RRR9gRlHnROpXtTvMNt)(!nIg6vkHAM!D@j6aOf>@t+~a`9n5+yK*XLlYQBLZ3v39Y>Cx`r}(}Fv*S+KhB9pFDhtN5J%=FX7(y(1I|FU_^4lteT<){n2Mj>MV!JMU6X2~ex!b5%^qc%7v%xP__1Sb%;%ZW-H)p#k3VQGJI-J~)iF4&lcDNCxjvZ+<mVVsz@iiq@GS>+LkT%X%Wf6MJSIzHhWw#}<2gvlQ"
        b"#zdBq7kAAgqean-9Yzm-Q}m2O=?<5DoQ7*4u26Xm%2vvnq}?q(v~zHo2u#J3dQHqfXNF*nCl0LgTLDOVWv7@}GhzaQRtKJJjn<izT(jshsXJ{M{ucx;>Y<CgFsai{TZXS$jZS2fipdf@rGVd3YTsqr4SM~#Es=GBo<7c>pu(Rg2Q6>+hxB^29kNVxvW?`$i2lc8^MwxgMGjovsmpwG6Rx+H3mfJ7NIZjWgl}?&3gP3g0+wh&RibE%Hp%`~Zo?90(VwFPxG%2kOaVd1UjIV2Qs&B)5aK_baK!(Tz6wV<)4_%=f5^-Yh-iyJ%zhDXK!!AiW?|13dOQ{k^*a^L#|wFka6Gn{{AJ+DmC5<kWJqZIfy+_+W`=2SVse1K20Cz_sXrna2hd4ZND^CCFs>)fYOmoRH%7CwXa<90"
        b"q~@v_26A5bSz7FS#>TQd{9z40;6$@qTFXs!A#!0DOnG*>=@lmA4z<7r1({7>h(X#C2k5scp8>zTdudqOj4oh;cUaC6@=NfN*;@XUCD9$kj3?Vc#)*q3WVl^CoDR;G=Bwo~RYhz?K!_20^YhuGW_pGQgp1Bh1cc{`?t{gYTouUrqIL2$x#cpgK%aySINmngB;zqms9&33jsmhgC<G4m560M+gx-g1<c^^zF+|b}`TAK`99ncgmg&l=P54~41b7sMc6mnUngy_8HL^Q#(%HpP+9#2__m(jhEAt8hA6#IYh=_A3UC%sB&M;1LCZ))<kndAMDHSH-MA9j8%`rabP7%E=gZyIXuYKWgmyH;%olO}o7e8Pw`mTj42@4?J{U~&mJlIW%A7$M_?7+|)xr5tN6)J|_SbCS6lS;NV"
        b"muNAFk_dUfCluP;N>%o1(gM`m$Ezq5QupeH8Uu)pSh76DSB!=k!2agBHT-e04BpJ1B{%rP35KzcHogs3r9aYh{W`&%)<=Oqj?umKdXpWYR78#^30ziH3oqnM%%rGiLkApYTc5&zcRJAaU9GpRExO0Q1D(P$y557$Mgu9*(pr=LytVcY;1$10hP>qo(|G;xC0}=gEr|%Y97~AiqAL%3-NYlITO>wxs^uyarpIsqu|>^BpPJ~HmRtfi+x}Trsiv~QRVw9IIMS8I%v8SI*237rJw<zlumUgQF2b~8XgJ=|Vr`ed3$uMlnp)U7kW%ET2vNKG{N0S8;PNF>*v@fT!a4kg&X@q9rPPNSU*}Ensav<?6JSh<r#LfOMMnHYDv6U@LJg{}Wb0S^l0~H4s`L=wb<grHm1heDZI+xe"
        b"iGq`xcEYLy+}E-)i@|gG!!JY4Z&bddq=GD=gQC|#BT0SQhJw0;2Gv;5lM@TNHzmA;sGV=tH<tr(PBterm&u)V7iM31sHBl{9Z}jjeg6L)tK2(0g05n#vt2WGSnCYJ6vnb87iI7n(rapAOqW9iRf<r`=Q!4aDmr;Y4Dtqp+HLD(S@Gvt5<mC*8{D>#jsx(MuOeAMQXDYp$CG7zDWyoNrS!FBgIac(+9JwaV^aK5Np3g6u*8pDQ0o5-FrtkBw^e8F6D;S2M#^a0oB+wC@tEi6Nvh3_u#`e6&rECrPEVyRk56EhiQO0?;sqq8(oFhnHpUw*LH>?O>Q2>}TLXDm`Ts9$8_3VC0bFro48kx#6TD`vT~#N9Foa7>TG|Tm!^KUsIk7i8BXECcQ)d7^tquK&MZUV-iRpcQEON)@"
        b"HY?)SjYgbXCa0dI%%bUierM^CRT+XNvE)Ql)#*qmhqgO}bs{-+*Kw({?qBpJn}2$w`z1M3;7AHixapgVqf;9F&5|K;A7QUlfi`sri<%ABkfDbe+H-l(OnDVRv|dm2kn2R@gFI4V)=m7Q)MN*Z3yv-N%=F`?r{hu=IRBcD$!gc|yYqK5gX}@Q7%_ZSV7YYC;N`bdUc|s%XE{i|MOV9Q{f&Z=Sh{lU-D2509Z#EX0(cyv(TE>H|F~`k7bxS0F2)}AQYlbq>3@vXcjFI?3@V{b5&38Rc;g-N<?qfFrE~^3rnnrYz@3~uAQm1Nsd3VNUzi|a_y5)h7k#YvJY&Cvdi9VA+|Q!68YX3)&6tO<_{}_Uk_kHu5LjY0El!x83}0xZovFb`hr3AxSn$?Ey%R1ZPJ@^vHi6?)AtY|_"
        b"6|rt`u6HA7XZ$M4gC#1`bJbjSUzqdr_to}ce5RHcSb4n^U6<7q?)^!5Ai0O<;~j9Z3}{GsT5Jvn?eN(=>6yaq5d~r#QqnnoEGQVzH%8eE%UbmocqvG*ugzj!=-IgcIbYnv^Y+?U9hrYU?(!w1$6r~+20N7YVY)Z74XUln2&LLZ*8{RwpZc=|_FLtsRD6Xv(dWI8U;9axJ~BD2OHIc{Yo7Ty*}<GYe=Cc307y&9`o!|Nl+y90bzEWXs4M^`mmCi0>3tu&XbOnX*i>);Xy;f@9A3~~Id>qlR^|%a;;s_Ly%s2J?AIOj!%ruFz~5tN)u(B=58E%LD3A1sqKazg1z-<l_PjQRp8qiiD#$TpvrCp;Ri`L?p{J>U!YvhwInjMuK)k|F0sPZ~qdwK#P>zRq+bu6mN+UYNFJi`@"
        b"Cb&6g*F4+!&BRrr8B_|qa@QwGn?q&J$PaKThon+KTsy*-a@N4QeR)IZ-qAfxZtgMS&C{!M{BskVLA|6NCt2Rpx5*<Q+P_RF@shXGGZ1#X3(H1p&RCjA-5QzzDv5f>v!AS46r1IL)R%yV#L5gxZ=i>d#8^PfL5C?l&#jocnH6%l@HOUUA^8g(Q8vOl@w}6dAXFVow-_{%q!l1%x(&yf(}<6%>~lbBm(WOb=?$?SbJ&1!S`HRo_$VPil8}wqvo>N-|D3nxJ(quO!_8|*>kqonXt?8W|L-HoAuZ}0&L0~$y|#8kiP{!v2~+BV!EH&~E?O~MTchH1x%oE(h?Ccjfd_LNG?=7MN)KCbN5G>%%5OtKxLGsr3DDT~0VU0sA<2{<yL|?c!?VrRUTK82fu!c&1L{AXZ%i^Ot;XIk"
        b"Y?KQ;B~MMA5Dg}K`+rW0!@?noBN~7flY`t)&>X+=mv^FokHZ=WarvAIiAn(Ch&4JO9JE8FKHyD@5Xq?6BnCYAFXqC3Y%5^Eq!lYv>uFfXY-?;AxckdFgfXk_j?XM$)*a8#GS_<PK;6=)=1b%7+=cF{J*J)NjSs_v!4zZ_>@0NE*Lk|o#vcXvzZE?*JNWrANXpMvR(lw|IVnO(F7B-_b3!~s_wNmiFd8>lzG=qmU9tYaZR6(<*{E{x^}b9Covb8L{LtSzj(A`t5fOav*Kv24On*}8HS#uVzW%s7v~^!|9C7cEc(iGHfz=X+695pa>SP5*dX*%DVP((PEC2uif-w4ik-+ow00G`G+uH;HNid~evBYQl0ssI200dcD"
    ),
    5: b"{Wp48S^xk9=GL@E0stWa5C8xGsBn&k;19<D!vFvP={Ss`UAgvYu2ZoKYRR+i1T05o#E^X;hKPu0du4(HRrk_UL@c`2lp0iU5dn7Ux($n)wAC$R)PR2H8RMSJZMt1K82-AKYZ9J_=Y`3BY02W)3Py2QzS?X0Q-i#?+!^E?@DJcILq=fxriOtbvyC!Ma%``u<Hya(+X>$Umd_J3Ii9B`V3dWby4y#^>eT~7jD;}Y1pvAcxhp|0Ud^n__}Gb}bV1#8kHWMOJKYO(RpEAmk+e|2F`~RUi2wiqg<eL*fz>G%00G|t$R7XzGjZOzvBYQl0ssI200dcD",
}


# Verify all cases in diameter order. Every stage checks its own subdivision.
def verify_all():
    start = perf_counter()

    def report(s):
        print(s, "at", round(perf_counter() - start, 1), "seconds", flush=True)

    supporting_estimates()
    earlier_result()
    report("Earlier bounds and fourteen-vertex example")
    reduced_nine()
    report("Diameter nine")
    narrow_angle(6)
    narrow_angle(6, True)
    narrow_angle(7)
    runsection(Fine(5, 0, 0), H500a)
    runsection(Fine(6, 0, 0), H600a)
    runsection(Fine(7, 0, 1), H701a)
    runsection(High(), Hhigh)
    print("All checks passed for the three arm pairs.")
    verify_late_ten()
    report("Diameter ten")
    verify67(6, INPUT6)
    verify67(7, INPUT7)
    verify(HIGH)
    report("First two placements on a path of eleven edges")
    PEN[-1] = 144
    verify_chain()
    report("Two longest arms")
    for n in range(2, 7):
        replay9(n, H9[n])
    report("Nine and two")
    check(set(H8) == {2, 3, 4, 5})
    for n in range(2, 6):
        brisk8(n, H8[n])
    report("Eight and three")


if __name__ == "__main__":
    verify_all()
    print(json.dumps({"interval": ["13", "14"]}))
