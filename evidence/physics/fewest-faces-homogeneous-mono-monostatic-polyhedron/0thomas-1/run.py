# SPDX-License-Identifier: Apache-2.0
"""Homogeneous mono-monostatic solids. Proofs and credit in README.md.

New work here includes the rational solids, their verification, the
robustness bounds, rotation, reflection, aligned equilibria, area and
logarithmic estimates, and the antipodal paths argument. Independent
of all the approximations made in finding the solids.

Lower certificate adapted under Apache-2.0 from open-math-agents PR
300179 (ilyaVozniy, 2e16d3e226e069e6664f6099ffb658cf5ee5dba5)
and PR 329611 (Cameron-Lyons, c2bffe20f3f351b00e83fd826ae261e8cb7bf03c,
itself adapting rongou PR 296967, e5b3296d4986e6a4150ae6ee5fe62ec9d06252a5).
Retains the accelerated arm checks and all twelve-label path checks.
Caches repeated fixed-ray upper bounds in verify_paths12() and inlines
two maximum comparisons. Stops testing bins when the common bound
already suffices. Uses per-box subsets of optional multipliers.
Retunes subdivision counts in dual records 53-55. Simplifies repeated
powers and fixed positive denominator ceilings. Reuses common()
on thirteen labels and the tree generator on fourteen. Replaces
all upper certificates. The historical notes retained below concern
the earlier work. The section transfers in section_tables adapt
angle_tables of PR 300179, with a prescribed first step, two cuts
and a terminal estimate.
"""

# Geometry of the explicit rational solids.
from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt, lcm


def require_solid(condition, explanation):
    if not condition:
        raise ArithmeticError(explanation)


def inner(a, b):
    return sum(a[i]*b[i] for i in range(3))


def exterior(a, b):
    return (a[1]*b[2]-a[2]*b[1],
            a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0])


def determinant(a, b, c):
    return inner(a, exterior(b, c))


def canonical(x, y, z, d):
    require_solid(d != 0, "zero denominator")
    g = gcd(x, y, z, d)*(1 if d > 0 else -1)
    return (x//g, y//g, z//g, d//g)


def plane(a, b, c):
    xyz = zip(exterior(b, c), exterior(c, a), exterior(a, b))
    return canonical(*(a[3]*i+b[3]*j+c[3]*k for i,j,k in xyz),
                     determinant(a, b, c))


def polygon(links, corners):
    require_solid(all(len(links[v]) == 2 for v in corners), "degree in a face")
    start = min(corners)
    path = [start, links[start][0]]
    while len(path) <= len(corners):
        i, j = links[path[-1]]
        v = j if i == path[-2] else i
        if v == start:
            break
        path.append(v)
    require_solid(len(path) == len(corners) and set(path) == corners, "cycle")
    return path


def solid_hull(points, hints):
    V = [canonical(*v) for v in points]
    require_solid(len(set(V)) == len(V), "duplicate point")
    A = []
    F = []
    for hint in hints:
        require_solid(len(hint) >= 3 and all(0 <= k < len(V) for k in hint), "indices")
        a = plane(*(V[k] for k in hint[:3]))
        slack = [a[3]*v[3]-inner(a,v) for v in V]
        require_solid(min(slack) == 0 and max(slack) > 0, "support")
        f = {k for k,t in enumerate(slack) if t == 0}
        require_solid(f == set(hint) and len(f) == len(hint), "face incidence")
        A.append(a)
        F.append(f)
    require_solid(len(set(A)) == len(A), "duplicate plane")
    for k in range(len(V)):
        inc = [a for a,f in zip(A,F) if k in f]
        require_solid(any(determinant(*t) for t in combinations(inc,3)), "extreme point")

    # Intersections of pairs of the supporting facets give actual edges.
    E = {}
    adj = [defaultdict(list) for _ in A]
    for i,j in combinations(range(len(A)),2):
        common_vertices = sorted(F[i] & F[j])
        require_solid(len(common_vertices) <= 2, "facet intersection")
        if len(common_vertices) == 2:
            p,q = common_vertices
            require_solid((p,q) not in E, "edge multiplicity")
            E[p,q] = (i,j)
            for s in (i,j):
                adj[s][p].append(q)
                adj[s][q].append(p)
    cycles = [polygon(links, f) for links,f in zip(adj,F)]
    require_solid(len(A)+len(V) == len(E)+2, "Euler relation")
    return V, A, E, cycles


def volume_center(V, cycles, raw=False):
    terms = []
    for c in cycles:
        for i,j in zip(c[1:],c[2:]):
            p,q,r = V[c[0]], V[i], V[j]
            a,b,d = p[3], q[3], r[3]
            v = abs(determinant(p,q,r))
            require_solid(v != 0, "flat triangle")
            s = [p[k]*b*d+q[k]*a*d+r[k]*a*b for k in range(3)]
            terms.append((v,a*b*d,s))
    den = lcm(*(t for v,t,p in terms))**2
    moment = [0]*3
    mass = 0
    for v,t,p in terms:
        s = (den//(t*t))*v
        mass += s*t
        for k in range(3):
            moment[k] += s*p[k]
    require_solid(mass > 0, "positive volume")
    if raw:
        return (*moment, 4*mass)
    return canonical(*moment, 4*mass)


def equilibria(V, A, E, G, comparisons=None):
    h = [a[3]*G[3]-inner(a,G) for a in A]
    require_solid(min(h) > 0, "centroid interior")
    stable = set(range(len(A)))
    unstable = set(range(len(V)))
    saddles = 0
    for (p,q),(i,j) in E.items():
        a,b = A[i], A[j]
        f = h[i]*inner(a,b)-h[j]*inner(a,a)
        g = h[j]*inner(a,b)-h[i]*inner(b,b)
        v,w = V[p], V[q]
        d = [v[3]*w[k]-w[3]*v[k] for k in range(3)]
        t = inner(d,v)*G[3]-inner(d,G)*v[3]
        u = inner(d,G)*w[3]-inner(d,w)*G[3]
        require_solid(f and g and t and u, "zero comparison")
        if comparisons is not None:
            comparisons[p,q,i,j] = (f > 0, g > 0, t > 0, u > 0)
        if f > 0:
            stable.discard(i)
        if g > 0:
            stable.discard(j)
        if t > 0:
            unstable.discard(p)
        if u > 0:
            unstable.discard(q)
        if max(f,g,t,u) < 0:
            saddles += 1
    require_solid((len(stable),len(unstable),saddles) == (1,1,0), "equilibria")
    i, p = stable.pop(), unstable.pop()
    a, v = A[i], V[p]
    d = [v[k]*G[3]-G[k]*v[3] for k in range(3)]
    ratio = isqrt(10**12*inner(d,d)*inner(a,a)//(v[3]*h[i])**2)
    return i, p, ratio


def determinant_records(n, m, D, lines):
    # The supplemental data optionally share fixed determinants.
    faces = [tuple(map(int,next(lines).split())) for _ in range(n)]
    adjacent = [[] for _ in range(n+m)]
    for i,face in enumerate(faces):
        for k in face:
            require_solid(0 <= k < m, "reference")
            adjacent[i].append(n+k)
            adjacent[n+k].append(i)
    coords = [None]*(n+m)
    for _ in range(n+m):
        i,*terms = map(int,next(lines).split())
        require_solid(0 <= i < n+m and coords[i] is None, "index")
        args = [coords[j] for j in adjacent[i] if coords[j] is not None]
        for j,t in zip(terms[::2],terms[1::2],strict=True):
            require_solid(0 <= j < 3, "coordinate")
            p = [0,0,0,t]
            p[j] = D
            args.append(p)
        coords[i] = plane(*args)
    return coords[n:],faces


def solid_records():
    import base64, lzma
    data = base64.b85decode(b"".join(POINTS.split()))
    lines = iter(lzma.decompress(data,memlimit=64*1024**2).splitlines())
    for line in lines:
        n,m,*scale = map(int,line.split())
        if scale:
            require_solid(n >= 111 and len(scale) == 1, "supplemental data")
            yield determinant_records(n,m,scale[0],lines)
        else:
            vertices = [tuple(map(int,next(lines).split())) for _ in range(m)]
            faces = [tuple(map(int,next(lines).split())) for _ in range(n)]
            yield vertices,faces


def right_angle(V,A,E,cycles,stable,tip,move=25,K=10**5):
    """Pass through a right angle by changing the offset of one facet."""
    F = list(A)
    a = F[move]
    F[move] = canonical(*(K*x for x in a[:3]),(K+1)*a[3])
    W = V[:]
    for j in cycles[move]:
        W[j] = plane(*(F[i] for i,f in enumerate(cycles) if j in f))
    _,B,edges,_ = solid_hull(W,cycles)
    require_solid(B==F and edges==E, "sliding face support")

    def sample(k):
        X = []
        for v,w in zip(V,W):
            d = lcm(v[3],w[3])
            x = [(4-k)*(d//v[3])*v[i]+k*(d//w[3])*w[i] for i in range(3)]
            X.append((*x,4*d))
        G = volume_center(X,cycles,raw=True)
        H = [4*K*(a[3]*G[3]-inner(a,G)) for a in A]
        H[move] += k*A[move][3]*G[3]
        tests = []
        for (u,v),(i,j) in E.items():
            d = [V[u][3]*V[v][l]-V[v][3]*V[u][l] for l in range(3)]
            for p in (X[u],X[v]):
                tests.append(inner(d,p)*G[3]-inner(d,G)*p[3])
            for s,t in ((i,j),(j,i)):
                tests.append(H[s]*inner(A[s],A[t])-H[t]*inner(A[s],A[s]))
        p = X[tip]
        e = A[stable]
        return tests,inner(p,e)*G[3]-inner(G,e)*p[3]

    rows,axis = zip(*(sample(k) for k in range(5)))
    # Thirty-six times the Bernstein coefficients on [0,1].
    def coeff(a,b,c,d,e):
        return [36*a,3*(-13*a+48*b-36*c+16*d-3*e),
                2*(13*a-64*b+120*c-64*d+13*e),
                3*(-3*a+16*b-36*c+48*d-13*e),36*e]
    for values in zip(*rows,strict=True):
        vals = coeff(*values)
        require_solid(min(vals)>0 or max(vals)<0,"sliding face sign")
    vals = coeff(*axis)
    require_solid(axis[0]<0<axis[-1] and all(x<y for x,y in zip(vals,vals[1:])),
                  "right angle crossing")
    print("Right angle attained at 128 faces",flush=True)


def contact_cosine(V,A,G,stable,tip):
    a,p = A[stable],V[tip]
    d = [p[k]*G[3]-G[k]*p[3] for k in range(3)]
    y = 10**9*inner(d,a)
    z = inner(d,d)*inner(a,a)
    return isqrt(y*y//z) if y>=0 else -1-isqrt((y*y-1)//z)


def upper_bound():
    values = []
    groups = {}
    angles = {}
    for points,faces in solid_records():
        V,A,E,cycles = solid_hull(points,faces)
        G = volume_center(V,cycles)
        signs = {}
        result = equilibria(V,A,E,G,signs)
        key = len(A),len(V)
        cosine = contact_cosine(V,A,G,*result[:2])
        angles.setdefault(key,[]).append(cosine)
        if key == (128,251):
            right_angle(V,A,E,cycles,*result[:2])
        previous = groups.setdefault(key,(faces,signs))
        require_solid(previous[0] == faces, "identical incidences")
        if key == (176,346):
            require_solid(previous[1] == signs, "identical comparisons at 176 faces")
        row = (len(A),len(V),len(E),*result,*tolerances(V,A,E,cycles,G,result[0]),
               *metric_thresholds(V,A,E,G,result[0]))
        values.append(row)
        print("Verified F V E S-index U-index floor(10^6 R/r) center-ppm density-ppm affine-ppm joint-ppm", *row, flush=True)
    require_solid(tuple(values) == EXPECTED, "summary table")
    for key,billions in [((128,251),-8),((129,253),-14120522),
                         ((136,268),359003177),((144,281),-105345831),
                         ((184,364),-214954040)]:
        require_solid(billions in angles[key],"equilibrium directions")
        print("Equilibrium cosine rounded down in billionths",key,billions)
    return min(n for n,*_ in values)


# Guaranteed changes of the center of mass and of the density.
def raw_second_moment(V, cycles, T):
    B = [[0]*3 for _ in range(3)]
    mass = count = 0
    for face in cycles:
        for i,j in zip(face[1:],face[2:]):
            a,b,c = V[face[0]], V[i], V[j]
            t = a[3]*b[3]*c[3]
            v = T*abs(determinant(a,b,c))
            points = [[(t//p[3])*p[k] for k in range(3)] for p in (a,b,c)]
            points.append(list(map(sum,zip(*points))))
            mass += v//t
            count += 1
            for k in range(3):
                for l in range(3):
                    B[k][l] += v*sum(p[k]*p[l] for p in points)//(20*t**3)
    require_solid(mass > 0, "positive lower volume estimate")
    return mass, count, B


def linear_tests(V, A, E, G):
    for (p,q),(i,j) in E.items():
        v,w = V[p],V[q]
        d = [v[3]*w[k]-w[3]*v[k] for k in range(3)]
        for x in v,w:
            yield inner(d,x), [-x[3]*z for z in d]
        # A face foot can reach this side only if the line foot is in the side.
        t = inner(d,v)*G[3]-inner(d,G)*v[3]
        u = inner(d,G)*w[3]-inner(d,w)*G[3]
        if max(t,u) > 0:
            continue
        for a,b in [(A[i], A[j]), (A[j], A[i])]:
            ab, aa = inner(a,b), inner(a,a)
            yield a[3]*ab-b[3]*aa, [aa*b[k]-ab*a[k] for k in range(3)]


def absolute_bounds(values, pieces, L):
    # Four times the mean absolute value, in units L/(4T).
    lo = high = 0
    for i,j,k,w in pieces:
        a,b,c,d = values[-1],values[i]+1,values[j]+2,values[k]+3
        if min(a,b,c,d) >= 0 or max(a,b,c,d) <= 0:
            s = abs(a+b+c+d)
            n = 0
        else:
            s = 0
            for x,y,z,t in ((a,b,c,d),(b,c,d,a),(c,d,a,b),(d,a,b,c)):
                if x > 0:
                    s += x**4//((x-y)*(x-z)*(x-t))
            s = 2*s-(a+b+c+d)
            n = 8
        lo += w*max(0,s-16)
        high += (w+1)*(s+16+n)
    return lo*L, high*L


def tolerances(V, A, E, cycles, G, stable):
    T = 10**20
    mass, count, B = raw_second_moment(V, cycles, T)
    C = [T*x//G[3] for x in G[:3]]
    a = A[stable]
    high = T*a[3]-inner(a,C)+sum(map(abs,a[:3]))
    lower = T*a[3]-inner(a,C)-sum(map(abs,a[:3]))
    require_solid(lower > 0, "inner radius")
    geom = gtop = dtop = dens = 10**6
    possible = []
    for h,n in linear_tests(V,A,E,G):
        L = sum(map(abs,n))
        low = abs(T*h+inner(n,C))-L
        require_solid(low > 0, "affine sign enclosure")
        Q = sum(x*inner(n,row) for x,row in zip(n,B)) + count*L*L
        require_solid(Q > 0, "second moment")
        geom = min(geom, isqrt(10**12*low**2*inner(a,a)//(high**2*inner(n,n))))
        gtop = min(gtop, isqrt(10**12*(low+2*L)**2*inner(a,a)//(lower**2*inner(n,n))))
        D = low**2*mass
        possible.append((isqrt(10**12*D//(D+T*T*Q)),low,h,n))

    pieces = []
    for face in cycles:
        for i,j in zip(face[1:],face[2:]):
            p,q,r = V[face[0]], V[i], V[j]
            v = T*abs(determinant(p,q,r))//(p[3]*q[3]*r[3])
            pieces.append((face[0],i,j,v))
    for d,low,h,n in sorted(possible):
        if d >= dens:
            break
        L = sum(map(abs,n))
        values = [4*((T*(h*p[3]+inner(n,p)))//(L*p[3])) for p in V]
        values.append(4*(T*h//L))
        x,y = absolute_bounds(values,pieces,L)
        dens = min(dens, 16*10**6*low*mass//y)
        if x > 0:
            dtop = min(dtop, 16*10**6*(low+2*L)*(mass+count)//x)
    require_solid(gtop == geom and dtop == dens and max(geom,dens) < 10**6, "critical tolerances")
    return geom,dens


# Simultaneous changes in metric and center. Coefficients in units 1/T.
def contact_pairs(V, A, E, G, stable):
    T = 10**20
    C = [T*x//G[3] for x in G[:3]]
    H = [T*a[3]-inner(a,C) for a in A]
    radius = [isqrt(h*h//inner(a,a)) for a,h in zip(A,H)]
    require_solid(min(H) > 0 and min(radius) > 3, "positive distances")
    pairs = []
    for (p,q),(i,j) in E.items():
        v,w = V[p],V[q]
        d = [v[3]*w[k]-w[3]*v[k] for k in range(3)]
        for x in (v,w):
            r = [T*x[k]-x[3]*C[k] for k in range(3)]
            s = exterior(d,r)
            den = inner(d,d)*x[3]**2
            pairs.append((isqrt(inner(d,r)**2//den), isqrt(inner(s,s)//den)))
        t = inner(d,v)*G[3]-inner(d,G)*v[3]
        u = inner(d,G)*w[3]-inner(d,w)*G[3]
        if max(t,u) > 0:
            continue
        for k,l in ((i,j),(j,i)):
            a,b = A[k],A[l]
            aa,ab = inner(a,a),inner(a,b)
            den = aa*(aa*inner(b,b)-ab*ab)
            pairs.append((isqrt((H[k]*ab-H[l]*aa)**2//den), radius[k]))
    return pairs,radius[stable]


def metric_thresholds(V, A, E, G, stable):
    pairs,r = contact_pairs(V,A,E,G,stable)
    M = 10**6

    def safe(j, joint, error):
        k = M+j
        a = 2*k*M*M
        b = (k*k-M*M)*M
        c = (k*k+M*M)*j*joint
        limit = c*r+error*(a+b+c)
        return all(a*x-b*y > limit for x,y in pairs)

    result = []
    for joint in (0,1):
        lo,hi = 0,M
        while hi-lo > 1:
            mid = (lo+hi)//2
            if safe(mid,joint,3):
                lo = mid
            else:
                hi = mid
        require_solid(hi < M and safe(lo,joint,3) and not safe(hi,joint,-3),
                      "metric threshold enclosure")
        result.append(lo)
    return tuple(result)


"""Concentric radius test on residual blocker trees."""
def radius_test(forest, T=2536, levy=113000, start=800, faces=13):
    from functools import cache
    from fractions import Fraction as R
    from math import isqrt
    import numpy as np

    # q is the scale of areas and angles. No floating estimate is trusted.
    q = 10**7
    m = 65536
    if not (0 < start < T <= 2536 and 0 <= levy <= q and faces in (13,14)):
        raise ArithmeticError("grid")
    def ceildiv(a, b):
        return -((-a)//b)

    def root(n):
        if not (np.all(n >= 0) and np.all(n <= 2**62)):
            raise ArithmeticError("square root range")
        g = np.sqrt(n).astype(np.int64)
        if not (np.all(g >= 0) and np.all(g <= 2**31)):
            raise ArithmeticError("square root candidate")
        g = g-(g*g > n)
        if not (np.all(g*g <= n) and np.all((g+1)*(g+1) > n)):
            raise ArithmeticError("square root")
        return g

    # Integer enclosures of atan(i/m), using one half-angle reduction.
    i = np.arange(m+1, dtype=np.int64)
    r = root((m*m+i*i)*2048**2)
    lo = i*2048*q//(2048*m+r+1)
    hi = ceildiv(i*2048*q, 2048*m+r)
    small = lo.copy()
    big = hi.copy()
    lower = upper = 0
    for d in range(1,21,2):
        if d % 4 == 1:
            upper = upper+ceildiv(2*big,d)
            lower = lower+2*small//d
        else:
            if d < 19:
                upper = upper-2*small//d
            lower = lower-ceildiv(2*big,d)
        small = small*lo//q*lo//q
        big = ceildiv(ceildiv(big*hi,q)*hi,q)
    pi_lo, pi_hi = 4*int(lower[-1]), 4*int(upper[-1])
    if not (31415000 < pi_lo <= pi_hi < 31417000):
        raise ArithmeticError("arctangent")

    def angle(a, b):
        # Upper bound on atan2(a,b) for nonnegative inputs.
        d = np.maximum(a,b)
        if not (np.all(d > 0) and np.all(d < 2**45) and np.all(np.minimum(a,b) >= 0)):
            raise ArithmeticError("atan2 range")
        n = m*np.minimum(a,b)
        return np.where(a <= b,upper[ceildiv(n,d)],pi_hi//2-lower[n//d])

    # The two monotonic runs on a leaf. roots[h]/10^6 bounds 1/sqrt(c_h).
    roots = [0]
    c = R(1,3)
    for h in range(1,faces-1):
        roots.append(isqrt(10**12*c.denominator//c.numerator)+1)
        p = 1/(1+6*c)
        z = isqrt(10**24*p.numerator//p.denominator)+1
        c = R(10**12-z,3*10**12)
    inv_b = {k:max((roots[u]+roots[k-u])**2 for u in range(k+1))
             for k in range(2,faces-1)}

    def strip(j, h, k):
        if j == T:
            return -k*levy
        n = 10*T
        u,v,w = 10*(j-1),10*j,10*j+h*(T-j)
        def f(a):
            return a*(n*n-a*a)
        a,b = min(f(u),f(v)),min(f(u),f(w))
        # The harmonic mean 2*a*b/(a+b) bounds a secant slope, times n^3.
        num = 2*q*q*(h*(T-j))**3*inv_b[k]*(a+b)
        return isqrt(num//(27*a*b*10**12))+1-k*levy

    j = np.arange(start+1,T+1, dtype=np.int64)[None,:]
    widths = (2,3,4)
    charges = {h:{k:np.array([strip(v,h,k) for v in range(start+1,T+1)],dtype=np.int64)
                  for k in inv_b} for h in widths}
    gain = np.empty((T-start,T-start),dtype=np.int64)
    leaf = np.empty(T-start,dtype=np.int64)
    for p in range(start,T,64):
        stop = min(p+64,T)
        i = np.arange(p,stop,dtype=np.int64)[:,None]
        # y=i/T lower end for the parent, x=j/T upper end for the child.
        a = root(np.maximum(1,j*j-i*i)*2**36)
        b = root((T*T-j*j)*2**36)
        delta = angle(T*(a+1),i*b)
        gamma = angle(b+1,a)
        slope = (2*128*i*b)//(j*(a+1))
        add = np.maximum(0,pi_hi- q*slope//128)
        D = 2*delta+ceildiv(2*i*gamma-j*pi_lo+add,T)
        D = np.where(j>i,D,-100*q)
        gain[p-start:stop-start] = D
        # Integrate the ideal crescent in each strip using two trapezoids.
        values = {}
        for h in widths:
            def arcsine(r):
                u = r*(T-j)*i
                w = 20*j+r*(T-j)
                v = ((20*T)**2-w*w)*((j-1)**2-i*i)-u*u
                return v>0,angle(u,root(np.maximum(1,v)))
            ok,alpha = arcsine(2*h)
            ok2,beta = arcsine(h)
            strip_area = h*(T-j)*(2*pi_lo-alpha-2*beta)//(20*T)
            values[h] = np.where(ok & ok2,strip_area,-10*q)
        discount = 10*q
        for k in inv_b:
            loss = k*levy
            for h in widths:
                loss = np.maximum(loss,values[h]-charges[h][k])
            discount = np.minimum(discount,loss)
        leaf[p-start:stop-start] = np.maximum(-2*levy,(D-discount).max(axis=1))

    @cache
    def leaves(g):
        return sum(leaves(k) for k in g) if g else 1

    @cache
    def inner(g):
        return sum(bound(k) for k in g)

    @cache
    def bound(g):
        if not g:
            return leaf
        return np.maximum(-2*levy*leaves(g),(gain+inner(g)).max(axis=1))

    def ordinary(t):
        k = leaves(t)
        edges = k*(k-1)//2 if k <= 3 else 3*k-6
        budget = min(2*faces-5+edges,(faces-2)*k,3*faces-12+2*k)
        return int(inner(t)[0])+levy*budget

    def lens(i, j, P, X):
        # Thresholds P/T (parent), X/T (child), cosine i/j.
        # The cap difference grows with separation up to the stated limit.
        h = T*T*(j*j-i*i)-(P*P+X*X)*j*j+2*i*j*P*X
        base = root(np.maximum(1,h)*4096)
        def atan2(u, v, b):
            acute = angle((v+1)*b,np.abs(u)*64)
            # For a negative cosine, add an acute angle to pi/2.
            alt = pi_hi//2+angle(np.maximum(0,-u)*64,v*b)
            return np.where(u>=0,acute,alt)
        alpha = atan2(j*X-i*P,base,1)
        chi = atan2(j*P-i*X,base,1)
        gamma = atan2(T*T*i-j*P*X,base,T)
        area = 2*gamma+ceildiv(2*(P*alpha+X*(chi-pi_lo)),T)
        disjoint = T*T*i < j*P*X
        easy = ceildiv(2*pi_hi*np.where(disjoint,T-X,np.maximum(0,P-X)),T)
        return np.where(h>0,area,easy)

    limit = (2*(T+start)*pi_lo)//T
    pending = {i:t for i,t in forest if ordinary(t)>=limit}
    if faces==14:
        return list(pending.items())
    # At any branch with two nonleaf children, enlarge its auxiliary
    # cap. The alternative keeps the incoming bounds at descendants.
    d = 12*T//100
    step_out = np.empty_like(gain)
    step_in = np.empty_like(gain)
    for pos in range(start,T,48):
        stop = min(T,pos+48)
        i = np.arange(pos,stop,dtype=np.int64)[:,None]
        step_out[pos-start:stop-start] = np.where(j>i,lens(i,j,i-d,j-1),-100*q)
        step_in[pos-start:stop-start] = np.where(j>i,lens(i,j,i,j-1-d),-100*q)

    @cache
    def improved(t):
        if not t:
            return leaf
        cells = gain+sum(improved(g) for g in t)
        if sum(bool(g) for g in t)>=2:
            value = sum(leaf if not s else np.maximum(-2*levy*leaves(s),
                        (step_out+inner(s)).max(axis=1)) for s in t)
            cells = np.minimum(cells,step_in+value)
        return np.maximum(-2*levy*leaves(t),cells.max(axis=1))

    left = []
    for i,t in pending.items():
        better = ordinary(t)+sum(int(improved(g)[0])-int(bound(g)[0]) for g in t)
        if better>=limit:
            left.append((i,t))
    print("Spherical coverage",len(forest),len(pending),len(left),flush=True)
    if len(left)!=17:
        raise ArithmeticError("coverage survivors")
    section_pressure(left,angle,root,pi_lo,pi_hi)


def section_pressure(forest, angle, root, pi_lo, pi_hi):
    # Polar plane distance p/60 to (p+1)/60, axial cosine b/N to (b+1)/N.
    from fractions import Fraction as R
    from math import isqrt
    from functools import cache
    import numpy as np
    N, B, Q = 45, 20000, 10**7
    F = B*B

    def up(a,b):
        return -((-a)//b)

    def depth_gate(p,k):
        lo,hi = 0,10**11
        while hi-lo>1:
            j = (lo+hi)//2
            if (p+1)*j**k <= 60*10**(11*k):
                lo = j
            else:
                hi = j
        x = R(lo,10**11)
        # Check that k arccos(x) < pi before using Chebyshev.
        a,b = 1,x
        for _ in range(1,k):
            a,b = b,2*x*b-a
        a,s = 0,1
        for _ in range(1,k):
            a,s = s,2*x*s-a
            if s<=0:
                return -N
        return (b*N).__ceil__()

    def stored(p,b,c,k):
        def axis(x):
            z = isqrt(x*x*B*B//(4*N*N-3*x*x))
            return z if x>=0 else -z-1
        v = min(c,max(b,R(-96*N,p)))
        h2 = (B*(N*p+72*v))**2/(72**2*(4*N*N-3*R(v)**2))
        if N*p+72*v<=0:
            raise ArithmeticError("ellipsoid origin")
        h = min(B,isqrt(h2.__floor__()))
        if not 0<h<=B:
            raise ArithmeticError("cap threshold")
        return (p,b,c,k,h,max(-B,axis(b)),min(B,-axis(-c)))

    data = [stored(60,N,N,0)]
    for p in range(60,192):
        gates = [depth_gate(p,k) for k in range(1,9)]
        for b in range(-N,N):
            k = next((h for h,a in enumerate(gates,1) if b+1>=a),9)
            if k<=8:
                data.append(stored(p,b,b+1,k))
    P,L,U,depth,H,Z,W = np.array(data,dtype=np.int64).T
    if len(P)>13000:
        raise ArithmeticError("moment grid")
    def cap(h,v):
        x,z = R(int(h),B),R(int(v),B)
        return (1-x)**2*(2+x)/3-z*(1-x*x)**2/4
    lower = np.array([int(pi_lo*cap(x,w)) for x,w in zip(H,W)],dtype=np.int64)
    upper = np.array([int(pi_hi*cap(x,z))+1 for x,z in zip(H,Z)],dtype=np.int64)

    def separation(a,b,p,q):
        # Minimum over the four sides of the axial rectangle.
        def side(x,y,z):
            w = np.where(x*q<p*y,y,z)
            A = 4*N*N-3*x*x
            c = root(A*(4*N*N-3*w*w)*10**8)
            num = 4*N*N*p-3*q*x*w
            val = num*(B*10000)//(q*(c+(num>=0)))
            interior = (p*y<=q*x)&(q*x<=p*z)
            st = np.maximum(0,4*N*N*p*p-3*x*x*q*q)
            return np.where(interior,root(F*st//(A*q*q)),val)
        t = np.minimum(side(L[a],L[b],U[b]),side(U[a],L[b],U[b]))
        t = np.minimum(t,side(L[b],L[a],U[a]))
        return np.maximum(-B,np.minimum(t,side(U[b],L[a],U[a])))

    def arc(x,y,t,z,w):
        # The cap planes cross in the interior of the ball.
        S = F-t*t
        u,v = t*x-B*y,B*x-t*y
        D = S*(F-x*x)-u*u
        d = root(D)
        def ang(j):
            return np.where(j>=0,angle(d+1,np.abs(j)),pi_hi//2+angle(np.maximum(0,-j),d))
        def disk(j,r):
            lo,hi = pi_lo-ang(-j),ang(j)
            wl = ((j*d+np.minimum(j,0))//S)*Q//F
            wh = up(up(j*d+np.maximum(j,0),S)*Q,F)
            sl,sh = r*lo//F-wh,up(r*hi,F)-wl
            k = (3*r+2*(D//S))*Q//F
            pl = (r*lo//F)*r//(2*F)-up(np.maximum(wh*k,wh*(k+2)),6*Q)
            ph = up(up(r*hi,F)*r,2*F)-np.minimum(wl*k,wl*(k+2))//(6*Q)
            return lo,hi,sl,sh,pl,ph
        al,_,sl,_,pl,ph = disk(u,F-x*x)
        _,bh,_,th,rl,rh = disk(v,F-y*y)
        g = pi_lo-ang(B*t-x*y)
        area = 2*(pi_hi-g)-2*((x*al-y*bh)//B)
        vol = up(area-(x*sl-y*th)//B,3)
        mass = vol+up(np.maximum(w*rl,w*rh)-np.minimum(z*pl,z*ph),2*B)
        return vol,mass

    def bounds(p,c):
        # p = parent index, c = child. Height and cosine units are B.
        k = P[p]
        m = P[c]+1
        t = separation(p,c,k,m)
        x,y = H[c],H[p]
        # At coincident axes the caps are nested.
        nested = np.where(x<y,upper[c]-lower[p],0)
        h = (F-x*x)*(F-y*y)-(B*t-x*y)**2
        gain = np.where(B*t<x*y,upper[c],nested)
        I = np.flatnonzero(h>0)
        if len(I):
            i,j = p[I],c[I]
            a,b,d = x[I],y[I],t[I]
            vol,mass = arc(a,b,d,Z[j],W[i])
            r,s = B*a-d*b,B*b-d*a
            test = np.maximum(Z[j]*r,W[j]*r)+np.maximum(Z[i]*s,W[i]*s)
            loss = np.where(test<=B*(F-d*d),mass,2*vol)
            gain[I] = np.minimum(upper[j],np.maximum(nested[I],loss))
        if gain.min(initial=0)<0:
            raise ArithmeticError("negative volume")
        return gain

    take = np.flatnonzero(depth<8)
    M = np.full((len(take),len(P)),-10**9,dtype=np.int32)
    for n in range(0,len(take),40):
        a = take[n:n+40,None]
        x = np.where(L[a]>U,L[a],U[a])
        y = np.where(L[a]>U,U,L)
        numerator = P[a]*N*N-(P+1)*x*y
        gap = (L[a]>U)|(U[a]<L)
        allowed = (P[a]<=P)&(~gap|(numerator<=0)|
                     (numerator**2<=(P+1)**2*(N*N-x*x)*(N*N-y*y)))
        allowed[:,0] = False
        tile = M[n:n+40]
        tile[allowed] = 0
        rows,cols = np.where(allowed & (H<B))
        tile[rows,cols] = upper[cols]
        need = H[a[rows,0]]<B
        p,c = a[rows[need],0],cols[need]
        tile[rows[need],c] = bounds(p,c)

    @cache
    def pressure(g,k):
        if k>8:
            raise ArithmeticError("moment depth")
        S = sum((pressure(a,k+1) for a in g),start=np.zeros(len(P),dtype=np.int64))
        S[depth>k] = -10**9
        out = np.zeros(len(P),dtype=np.int64)
        ids = np.flatnonzero(depth[take]<k)
        for i in range(0,len(ids),40):
            j = ids[i:i+40]
            out[take[j]] = np.maximum(0,(M[j]+S).max(axis=1))
        return out

    used,idx = max((sum(int(pressure(g,1)[0]) for g in t),i) for i,t in forest)
    negative = R(72,25)**2*(R(4,3)-R(used,pi_lo))
    positive = R(963,1000)*((R(317,100)*R(22,23))**2/2-R(1,4)+R(2,69))
    print("Opposite moments",len(forest),len(P),idx,used,negative,positive,flush=True)
    if negative<=positive:
        raise ArithmeticError("moment comparison")


"""Finite shape test via a decreasing angular threshold function."""
def polar_kernel():
    from fractions import Fraction
    from math import factorial
    M = 1024
    S = 10**15
    a = 3141592653589793
    b = a+1
    # pi strictly between a/S and b/S (independent Machin check).
    def A(q):
        return sum(Fraction((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(13))
    alpha = 16*A(5)-4*A(239)
    if not (a < S*(alpha-Fraction(16,27*5**27))
            and S*(alpha+Fraction(4,27*239**27)) < b):
        raise ArithmeticError("pi")
    s = []
    for j in range(M+1):
        x = Fraction(b*j,2*M*S)
        u = sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(9))
        s.append(1+int(S*(u+Fraction(1,3*M*M)+Fraction(1,S))))
    # Convex function of the slope ratio. Values rounded upwards.
    K = [max(h-i*j*a//(2*M*M) for j,h in enumerate(s))
         for i in range(M+1)]
    K[M] = 0
    return K


def split_depths(target):
    # Runs of bisection depths for consecutive cells, left to right.
    runs = {
        19: (
            (4, 1), (5, 1), (6, 1), (7, 3), (8, 6), (9, 14), (10, 40), (9, 46),
            (8, 8), (7, 4), (6, 2), (5, 3), (3, 2), (2, 1),
        ),
        34: (
            (5, 1), (6, 1), (7, 3), (8, 4), (9, 7), (10, 120), (9, 17), (8, 6),
            (7, 3), (6, 3), (5, 1), (4, 2), (2, 2),
        ),
        42: (
            (5, 1), (6, 1), (7, 1), (8, 4), (9, 6), (10, 13), (11, 44), (10, 95),
            (9, 13), (8, 6), (7, 3), (6, 2), (5, 2), (4, 2), (1, 1),
        ),
        80: (
            (6, 1), (7, 1), (8, 3), (9, 4), (10, 6), (11, 152), (10, 46), (9, 8),
            (8, 5), (7, 2), (6, 2), (5, 2), (4, 1), (3, 1), (1, 1),
        ),
        111: (
            (6, 1), (8, 2), (9, 3), (10, 4), (11, 7), (12, 12), (13, 24), (14, 438),
            (13, 499), (12, 39), (11, 16), (10, 9), (9, 6), (8, 3), (7, 3), (6, 1),
            (5, 1), (4, 2), (3, 1), (1, 1),
        ),
        218: (
            (7, 1), (8, 1), (9, 1), (10, 3), (11, 5), (12, 8), (13, 14), (14, 26),
            (15, 332), (14, 582), (13, 257), (12, 25), (11, 12), (10, 6), (9, 5), (8, 3),
            (7, 2), (6, 2), (5, 2), (3, 2), (1, 1),
        ),
        126: (
            (6, 1), (8, 1), (9, 4), (10, 4), (11, 13), (12, 30), (11, 98), (10, 47),
            (9, 7), (8, 5), (7, 2), (6, 2), (5, 1), (4, 2), (3, 1), (1, 1),
        ),
        248: (
            (7, 1), (9, 2), (10, 3), (11, 5), (12, 19), (13, 6), (12, 96), (11, 90),
            (10, 18), (9, 5), (8, 4), (7, 3), (6, 2), (4, 1), (2, 1), (1, 1),
        ),
        300: (
            (8, 2), (9, 1), (10, 2), (11, 5), (12, 11), (13, 62), (12, 98), (11, 77),
            (10, 14), (9, 5), (8, 4), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1),
            (1, 1),
        ),
        596: (
            (8, 1), (10, 2), (11, 3), (12, 5), (13, 78), (12, 84), (11, 53), (10, 8),
            (9, 5), (8, 3), (7, 2), (6, 1), (5, 2), (4, 1), (2, 1), (1, 1),
        ),
        746: (
            (9, 1), (10, 2), (11, 3), (12, 5), (13, 84), (12, 93), (11, 41), (10, 9),
            (9, 5), (8, 2), (7, 3), (6, 1), (5, 2), (4, 1), (2, 1), (1, 1),
        ),
        1488: (
            (10, 2), (11, 1), (12, 2), (13, 6), (14, 76), (13, 66), (12, 67), (11, 31),
            (10, 7), (9, 4), (8, 2), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1),
            (1, 1),
        ),
        1001: (
            (9, 1), (10, 1), (11, 2), (12, 3), (13, 5), (14, 9), (15, 17), (16, 316),
            (15, 52), (16, 74), (15, 180), (14, 323), (13, 116), (12, 14), (11, 8), (10, 6),
            (9, 2), (8, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1),
        ),
        1998: (
            (10, 1), (11, 1), (12, 3), (13, 3), (14, 6), (15, 9), (16, 20), (17, 186),
            (16, 363), (17, 14), (16, 3), (15, 77), (16, 30), (15, 224), (14, 274), (13, 27),
            (12, 11), (11, 6), (10, 5), (9, 2), (8, 2), (7, 2), (6, 1), (5, 1),
            (3, 1), (2, 1), (1, 1),
        ),
        2220: (
            (10, 1), (11, 1), (12, 2), (13, 4), (14, 7), (15, 40), (14, 75), (13, 67),
            (12, 67), (11, 18), (10, 5), (9, 4), (8, 2), (7, 2), (6, 1), (5, 1),
            (3, 1), (2, 1), (1, 1),
        ),
        4436: (
            (11, 1), (12, 1), (13, 3), (14, 4), (15, 10), (16, 30), (15, 73), (14, 71),
            (13, 73), (12, 46), (11, 7), (10, 5), (9, 3), (8, 1), (7, 2), (5, 2),
            (3, 1), (2, 1), (1, 1),
        ),
        5587: (
            (11, 1), (12, 1), (13, 1), (14, 3), (15, 6), (16, 13), (17, 50), (16, 124),
            (15, 127), (14, 128), (13, 84), (12, 9), (11, 5), (10, 3), (9, 3), (8, 2),
            (7, 2), (5, 2), (3, 1), (2, 1), (1, 1),
        ),
        11170: (
            (12, 1), (13, 1), (14, 2), (15, 3), (16, 6), (17, 16), (18, 30), (17, 127),
            (16, 263), (15, 59), (14, 122), (13, 38), (12, 7), (11, 4), (10, 4), (9, 2),
            (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1),
        ),
        13312: (
            (12, 1), (14, 2), (15, 4), (16, 6), (17, 74), (16, 79), (15, 79), (14, 76),
            (13, 67), (12, 8), (11, 4), (10, 4), (9, 1), (8, 1), (7, 2), (6, 1),
            (4, 1), (3, 1), (2, 1), (1, 1),
        ),
        26620: (
            (13, 1), (15, 3), (16, 3), (17, 6), (18, 66), (17, 77), (16, 91), (15, 37),
            (16, 32), (15, 18), (14, 83), (13, 28), (12, 6), (11, 4), (10, 3), (9, 2),
            (8, 2), (6, 2), (4, 1), (3, 1), (2, 1), (1, 1),
        ),
        91810: (
            (15, 2), (16, 1), (17, 2), (18, 4), (19, 7), (20, 162), (19, 156), (18, 154),
            (17, 148), (16, 136), (15, 111), (14, 13), (13, 6), (12, 4), (11, 3), (10, 2),
            (9, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1),
        ),
        183616: (
            (16, 1), (17, 2), (18, 2), (19, 4), (20, 8), (21, 84), (20, 102), (19, 104),
            (18, 106), (17, 102), (16, 95), (15, 65), (14, 12), (13, 5), (12, 4), (11, 3),
            (10, 1), (9, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1),
            (1, 1),
        ),
        1399600: (
            (18, 1), (19, 1), (20, 1), (21, 4), (22, 5), (23, 10), (24, 136), (23, 180),
            (22, 166), (21, 190), (20, 187), (19, 175), (18, 155), (17, 125), (16, 12), (15, 7),
            (14, 5), (13, 2), (12, 3), (11, 2), (10, 1), (9, 1), (7, 1), (6, 1),
            (5, 1), (4, 1), (3, 1), (2, 1), (1, 1),
        ),
        2799196: (
            (19, 1), (20, 1), (21, 2), (22, 2), (23, 6), (24, 12), (25, 134), (24, 177),
            (23, 178), (22, 180), (21, 181), (20, 197), (19, 158), (18, 227), (17, 16), (16, 10),
            (15, 7), (14, 3), (13, 2), (12, 2), (11, 2), (9, 2), (7, 1), (6, 1),
            (5, 1), (4, 1), (3, 1), (2, 1), (1, 1),
        ),
    }
    for d,count in runs[target]:
        for i in range(count):
            yield d


def potential_bound(knots, K, target, required, div):
    from bisect import bisect_right
    from math import isqrt, factorial
    from fractions import Fraction as R
    S = 10**15
    M = len(K)-1
    a = 3141592653589793
    W = [1000*row[0] for row in knots]
    Z = [1000*row[1] for row in knots]
    required *= 1000
    if not (target >= 2 and W[0] == 0 and Z[0] == S and Z[-1] == -S
            and W[-1] < 2*S and div in (1,2,3,4,6,8)):
        raise ArithmeticError("potential endpoints")
    for j,(w,v) in enumerate(zip(W,W[1:])):
        if not (v > w and Z[j] >= Z[j+1]):
            raise ArithmeticError("threshold order")
        t = R(w+v,2*S) if j else 0
        e = sum((-t)**i/factorial(i) for i in range(20))
        for x,y in zip(W[j:j+2],Z[j:j+2]):
            if 1+t-R(x,S) < 0 or y > S*e*(1+t-R(x,S)):
                raise ArithmeticError("threshold above exponential")
    mean = sum((v-w)*(2*S+p+x) for w,v,p,x in zip(W,W[1:],Z,Z[1:]))
    def ordinate(t):
        j = min(len(W)-2,bisect_right(W,t)-1)
        return Z[j]+(Z[j+1]-Z[j])*(t-W[j])//(W[j+1]-W[j])

    def edge(theta, d):
        if d >= W[-1]:
            return 0
        stop = W[-1]-d
        B = sorted(set([w for w in W if w <= stop]+[w-d for w in W if w >= d]))
        y = ordinate(0)
        p = ordinate(d)
        w = total = 0
        for start,end in zip(B,B[1:]):
            for h in range(1,div+1):
                u = start+(end-start)*h//div
                if u == w:
                    continue
                x,q = ordinate(u),ordinate(u+d)
                r = min(S-1,max(1-S,(x+y+p+q)//4))
                b = isqrt(S*S-r*r)
                for v,f in ((y,p),(x,q)):
                    n = 2*S*S-r*(v+f)+2*max(0,-r)
                    A = ((n+2*b-1)//(2*b))*theta
                    D = max(0,v-f-1)*S
                    if D < A:
                        i,l = divmod(D*M,A)
                        total += (u-w)*((A-l)*K[i]+l*K[i+1])
                y,p,w = x,q,u
        return total

    # Areas here are in units of 1/(4*a*S^3).
    budget = (mean-4*S*required)*a*S//(target-1)
    if not budget > 0:
        raise ArithmeticError("invalid cost budget")
    intervals = [(0,1570796326794897,0)]
    for depth in split_depths(target):
        lo,hi,j = intervals.pop()
        while j < depth:
            mid = (lo+hi)//2
            j += 1
            intervals.append((mid,hi,j))
            hi = mid
        v = lo*lo//S
        d = v//2+v*v//(12*S)+v**3//(45*S*S)+17*v**4//(2520*S**3)
        if d >= W[-1] or 2*(W[-1]-d)*hi*S*S <= budget:
            continue
        if edge(hi,d) > budget:
            raise ArithmeticError(("edge cost",target,lo,hi))
    if intervals:
        raise ArithmeticError("incomplete subdivision")
    return R(mean,4*S*S), R(budget,4*a*S**3)


def shape_table():
    """Lower bounds given the concentric radius ratio."""
    from fractions import Fraction as R
    from functools import cache

    @cache
    def unit(a):
        if not 1 <= a <= 2:
            raise ArithmeticError("log reduction")
        z = (a-1)/(a+1)
        p, total = z, R(0)
        for k in range(1,57,2):
            total += 2*p/k
            p *= z*z
        return total, total+2*p/(57*(1-z*z))

    @cache
    def loglo(a):
        if a <= 0:
            raise ArithmeticError("log argument")
        b, n = R(a), 0
        while b < 1:
            b *= 2
            n -= 1
        while b >= 2:
            b /= 2
            n += 1
        return unit(b)[0]+n*unit(R(2))[n < 0]

    def loghi(a):
        return -loglo(1/R(a))

    lookup = polar_kernel()
    costs = []
    for k,required,div,points in thresholds():
        costs.append(potential_bound(points,lookup,k,required,div))

    def deficit(k):
        return max(avg-(k-1)*cost for avg,cost in costs)

    rows = (
        (24000, 15), (20000, 21), (18000, 26), (15000, 43),
        (13000, 78), (12500, 97), (12263, 112), (12000, 132),
        (11500, 181), (11000, 301), (10800, 411), (10600, 550),
        (10500, 739), (10400, 1001), (10395, 1015), (10300, 1445),
        (10250, 1780), (10200, 2431), (10100, 5705), (10050, 13412),
        (10010, 94253), (10001, 1401041),
    )
    for u,n in rows:
        lhs = deficit(n-1)+deficit(2*n-6)
        w = R(4,n)
        lhs += R(2,3)*(-loghi(1-w)/w-1)
        if lhs <= loghi(R(u,10000)):
            raise ArithmeticError(("log support test",u,n))
    print("Radius ratio and required faces",list(rows))


def thresholds():
    # Construction size, requested mean, subdivisions, piecewise linear threshold.
    # Both coordinates of each knot and the requested mean use scale 10^12.
    yield 19, 387050593673, 1, (
        (0, 1000000000000), (33384428979, 966615571021), (66389452486, 935637526256),
        (99008412477, 905613308308), (131234329894, 876897161528), (163059878719, 849431610862),
        (194477357048, 823162172881), (225478654701, 798037216166), (256055216840, 774007831246),
        (286198002938, 751027709887), (315897440307, 729053033592), (345143371239, 708042371274),
        (373924992577, 687956586151), (402230786292, 668758752073), (430048439263, 650414079610),
        (457364750031, 632889852467), (484165519687, 616155375009), (510435423272, 561653586168),
        (536157857012, 498160661986), (561314755255, 417340921817), (585886368990, 328456608406),
        (609850994984, 226923851902), (633184640538, 125771710503), (655860602910, 21717895450),
        (677848933482, -82640239180), (699115742960, -185849782358), (719622281792, -290406391045),
        (739323693546, -384001733414), (758167275904, -482893987769), (776089969342, -572719726984),
        (793014571529, -639332335026), (808843710547, -718667316570), (823449532080, -783878807019),
        (836654187899, -822875192592), (848186881376, -859898729310), (857560583911, -882200159529),
        (863279688274, -1000000000000),
    )
    yield 34, 263026188865, 1, (
        (0, 1000000000000), (21409834777, 978590165223), (42576352274, 958263244519),
        (63495282607, 938426852127), (84162150022, 919232762548), (104572256256, 900662491477),
        (124720661986, 882698355340), (144602166056, 865323455255), (164211282146, 848521663317),
        (183542212458, 832277611413), (202588817911, 816576682782), (221344584246, 801405006624),
        (239802583269, 786749456120), (257955428328, 772597650331), (275795222873, 758937960559),
        (293313500650, 742912158615), (310501155727, 696451853322), (327348360024, 640915358731),
        (343844465343, 572396376214), (359977885964, 494102528697), (375735956608, 412508531701),
        (391104758733, 324571016741), (406068905532, 232195822859), (420611272217, 134468419912),
        (434712652381, 31951472705), (448351312411, -71953945841), (461502401757, -176500239145),
        (474137153449, -280879416254), (486221768859, -378605462047), (497715807158, -476158307292),
        (508569757564, -557511835277), (518721174300, -643757789804), (528088062857, -701214769518),
        (536556367035, -770629621499), (543952421705, -809659100084), (549963889586, -835537986007),
        (553631619819, -1000000000000),
    )
    yield 42, 228986496218, 1, (
        (0, 1000000000000), (18634503814, 981365496186), (37057231272, 963579851353),
        (55264465991, 946195419125), (73252312402, 929328495129), (91016681274, 912966251911),
        (108553273562, 897096410841), (125857562328, 881707236538), (142924772438, 866787533072),
        (159749857656, 852326642160), (176327474703, 838314443570), (192651953753, 824741358038),
        (208717264708, 811598353048), (224516978439, 798876951962), (240044222014, 786569247029),
        (255291626651, 757832043530), (270251266808, 710551149401), (284914588408, 652322724810),
        (299272323564, 582279353616), (313314388401, 507581797568), (327029759425, 426818410580),
        (340406322336, 340036638852), (353430684902, 246333621380), (366087942199, 146569722051),
        (378361377523, 42833630270), (390232074565, -64183345823), (401678404119, -171580973781),
        (412675328245, -277938233479), (423193429590, -380398512822), (433197509619, -477337262452),
        (442644475574, -566369834811), (451479976448, -646401522716), (459632646581, -715797668975),
        (467003214740, -774527470571), (473440527797, -821934079414), (478672736374, -851741465278),
        (481865023177, -1000000000000),
    )
    yield 80, 147712731903, 1, (
        (0, 1000000000000), (11493977515, 988506022485), (22857328923, 977386084957),
        (34087761918, 966471386051), (45182873666, 955807908643), (56140141883, 945392395217),
        (66956914867, 935221767676), (77630400353, 925293132535), (88157652981, 915603787147),
        (98535560174, 906151227093), (108760826137, 896933154965), (118829953656, 887947490755),
        (128739223295, 879192384139), (138484669494, 870666229015), (148062052949, 848122660092),
        (157466828509, 813048680629), (166694107610, 768350134863), (175738613997, 717493000223),
        (184594631130, 661197793891), (193255939159, 597909832928), (201715738665, 526004679945),
        (209966557407, 446063293797), (218000134902, 357940017246), (225807277621, 262456318238),
        (233377674507, 160565176838), (240699657762, 53784355776), (247759886241, -55978111199),
        (254542916253, -166448310775), (261030602835, -275169365497), (267201235123, -379632293606),
        (273028233006, -477474850404), (278478072153, -566642372175), (283506733401, -645443274940),
        (288052985103, -712579418093), (292023594263, -767873012221), (295250881039, -807557297173),
        (297219920467, -1000000000000),
    )
    yield 111, 118492892428, 2, (
        (0, 1000000000000), (5553130669, 994446869331), (11067426828, 988989825811),
        (16542473830, 983589909240), (21977845011, 978258289010), (27373101106, 972994600385),
        (32727789639, 967798494576), (38041444262, 962669639141), (43313584050, 957607718419),
        (48543712747, 952612434002), (53731317957, 947683505249), (58875870267, 942820669859),
        (63976822318, 938023684473), (69033607787, 933292325356), (74045640302, 928626389125),
        (79012312258, 924025693553), (83932993539, 919490078452), (88807030133, 915019406634),
        (93633742621, 910613564965), (98412424534, 906272465535), (103142340559, 901996046930),
        (107822724572, 893267549534), (112452777486, 878798477401), (117031664883, 861209240259),
        (121558514399, 840403364388), (126032412841, 816308494844), (130452402986, 791040349666),
        (134817480026, 763676551511), (139126587593, 733863665004), (143378613326, 701517280644),
        (147572383874, 666242369362), (151706659271, 627490925552), (155780126562, 585839383335),
        (159791392551, 540812252490), (163738975518, 492390495877), (167621295691, 440812082416),
        (171436664247, 385961389278), (175183270522, 328104605014), (178859167045, 267459350787),
        (182462251900, 204316810736), (185990247773, 139050585996), (189440676845, 72073100083),
        (192810830413, 3879126479), (196097731741, -64992342976), (199298090076, -133955286141),
        (202408242967, -202405004851), (205424082770, -269722036024), (208340961353, -335279448284),
        (211153563967, -398483012239), (213855738266, -458781101158), (216440255791, -515648860365),
        (218898467527, -568646587100), (221219784680, -617385739597), (223390852072, -661522171705),
        (225394133667, -700919934969), (227205236446, -734921527961), (228787018925, -763909873860),
        (230072682023, -785078040656), (230857093669, -1000000000000),
    )
    yield 218, 73387471334, 2, (
        (0, 1000000000000), (3336256970, 996663743030), (6649182613, 993371509939),
        (9938527815, 990109355578), (13204036240, 986881437738), (16445443983, 983687750767),
        (19662479202, 980528296746), (22854861721, 977403085807), (26022302605, 974312136477),
        (29164503709, 971255476038), (32281157191, 968233140921), (35371944987, 965245177138),
        (38436538249, 962291640732), (41474596738, 959372598278), (44485768167, 956488127423),
        (47469687494, 953638317463), (50425976153, 950823269983), (53354241221, 948043099540),
        (56254074511, 945297934421), (59125051585, 942097254353), (61966730675, 933314025783),
        (64778651502, 922543822745), (67560333985, 909352903863), (70311276813, 894020603939),
        (73030955883, 877697984203), (75718822556, 859621686864), (78374301746, 839625948208),
        (80996789774, 817344811751), (83585651987, 792327529988), (86140220092, 764647678762),
        (88659789152, 734069166995), (91143614210, 700160229686), (93590906458, 663003924668),
        (96000828881, 622379805604), (98372491277, 578233576444), (100704944538, 530500834190),
        (102997174038, 479201780186), (105248091951, 424384802527), (107456528259, 366206205760),
        (109621220156, 304862960186), (111740799457, 240670490466), (113813777517, 174030275264),
        (115838526978, 105378051807), (117813259452, 35261550441), (119735997892, -35734603827),
        (121604541940, -106951842530), (123416423771, -177728172033), (125168850840, -247342789894),
        (126858630107, -315110213124), (128482065315, -380353319150), (130034813687, -442441535236),
        (131511678995, -500748885450), (132906299614, -554824275206), (134210651906, -604106254689),
        (135414200424, -648291315686), (136502290122, -686867046165), (137452606823, -719468675332),
        (138225018410, -744780171270), (138696283895, -1000000000000),
    )
    yield 126, 107370399307, 1, (
        (0, 1000000000000), (8170889565, 991829110435), (16248919067, 983874335493),
        (24232458938, 976050992697), (32119801043, 968383010635), (39909152329, 960869422122),
        (47598627744, 953509359787), (55186242307, 946302061441), (62669902210, 939246876209),
        (70047394769, 932343271572), (77316377056, 925590841452), (84474362955, 918989315541),
        (91518708377, 912538570086), (98446594268, 900285581867), (105255006973, 875018904528),
        (111940715414, 842141884198), (118500244387, 804044455871), (124929843084, 760813687897),
        (131225447708, 710973751035), (137382636662, 652835761839), (143396576346, 586454394051),
        (149261954861, 511287914037), (154972899958, 427325783840), (160522876099, 334910565036),
        (165904553316, 234854649800), (171109637152, 128665942200), (176128643596, 18113249381),
        (180950593968, -94547488240), (185562589295, -206766938005), (189949195665, -315891183789),
        (194091517688, -419293259505), (197965723442, -514493723108), (201540520388, -599535225349),
        (204772379903, -672563294371), (207595024102, -732736047110), (209889251997, -778079775462),
        (211289011453, -1000000000000),
    )
    yield 248, 65957715962, 1, (
        (0, 1000000000000), (4986265307, 995013734693), (9915862988, 990130124496),
        (14787798604, 985318075743), (19601029770, 980586977170), (24354462279, 975936953819),
        (29046945781, 971368183821), (33677268950, 966880902378), (38244154042, 962475406271),
        (42746250773, 958152058948), (47182129377, 953911296325), (51550272707, 949533664380),
        (55849067215, 933554410885), (60076792580, 912245626605), (64231609727, 886579673443),
        (68311546897, 856265353323), (72314483357, 818872268984), (76238130185, 773584764534),
        (80080007458, 719102445272), (83837416909, 653912818698), (87507408844, 577568077732),
        (91086741690, 489352424971), (94571831921, 389493313957), (97958691243, 278406156634),
        (101242846559, 157576148716), (104419236197, 29124429625), (107482072563, -103841133374),
        (110424655945, -237694898154), (113239114777, -368349002862), (115916030550, -492168669795),
        (118443872400, -604862686391), (120808096955, -702600268774), (122989608019, -784525356593),
        (124961842358, -914811452755), (126684354054, -1000000000000), (128084400997, -1000000000000),
        (128938600771, -1000000000000),
    )
    yield 300, 57502428702, 1, (
        (0, 1000000000000), (4236446934, 995763553066), (8424747735, 991608463626),
        (12564057506, 987512422833), (16653490610, 983482353469), (20692117385, 979518495730),
        (24678960468, 975621134323), (28612990686, 971790601971), (32493122438, 968027283369),
        (36318208494, 964331619651), (40087034088, 960704113475), (43798310219, 957145334815),
        (47450665979, 944164171821), (51042639743, 926451032992), (54572668988, 904874484427),
        (58039078466, 879321082783), (61440066349, 847930379030), (64773687917, 809773802298),
        (68037836171, 763813742512), (71230218599, 708510468205), (74348329073, 643374442187),
        (77389413478, 567631175346), (80350427166, 480926707674), (83227981588, 383479930250),
        (86018276300, 275904662936), (88717010787, 159784649441), (91319267774, 37200815138),
        (93819355030, -89106947667), (96210584688, -215838346316), (98484954566, -339053599141),
        (100632667774, -455149489411), (102641367923, -562330789383), (104494830443, -654710367150),
        (106170486590, -733514572066), (107633972575, -795024330040), (108823485009, -999999999981),
        (109549232996, -1000000000000),
    )
    yield 596, 32358230612, 1, (
        (0, 1000000000000), (2079765819, 997920234181), (4135895633, 995872118765),
        (6167974662, 993850494903), (8175568130, 991857260900), (10158219642, 989892714091),
        (12115449391, 987957173783), (14046752132, 986050983144), (15951594921, 984174511309),
        (17829414555, 982328155768), (19679614681, 980512345058), (21501562497, 977692747814),
        (23294584996, 970196812553), (25057964633, 960440013287), (26790934331, 948763274819),
        (28492671673, 934463082278), (30162292103, 916627177227), (31798840913, 894702183295),
        (33401283732, 867535234758), (34968495114, 834519959680), (36499244746, 794763404180),
        (37992180570, 747425000927), (39445807903, 691812015960), (40858463231, 627332688405),
        (42228280829, 553703239693), (43553149482, 471031765806), (44830655188, 379792953776),
        (46058003506, 281144149811), (47231911214, 176638109572), (48348449862, 68608163953),
        (49402809939, -40428108808), (50388925421, -147383677802), (51298831306, -249043059403),
        (52121448096, -407677984885), (52839905845, -730819155221), (53423863898, -1000000000000),
        (53780149691, -1000000000000),
    )
    yield 746, 29129400839, 2, (
        (0, 1000000000000), (2244726847, 997755273151), (4463942950, 995545392307),
        (6657200629, 993364311695), (8824030622, 991214204718), (10963940336, 989095378035),
        (13076411905, 987008161963), (15160900012, 984952912490), (17216829438, 982930013558),
        (19243592312, 980939879576), (21240544976, 975017773654), (23207004441, 964765570950),
        (25142244315, 951925387054), (27045490140, 935497136684), (28915913998, 914167840534),
        (30752628240, 886134934018), (32554678148, 850171937110), (34321033292, 804488898770),
        (36050577255, 747217424770), (37742095325, 676538214832), (39394259604, 590793765475),
        (41005610793, 488810465793), (42574535655, 370213883671), (44099238730, 235754412354),
        (45577706311, 87612355697), (47007659725, -70221458658), (48386493501, -232528472308),
        (49711191549, -393529347030), (50978210231, -544615500855), (52183309505, -677416843007),
        (53321298384, -841325301147), (54385629703, -999999999326), (55367706699, -1000000000000),
        (56255571082, -1000000000000), (57031014828, -1000000000000), (57661290749, -1000000000000),
        (58045836105, -1000000000000),
    )
    yield 1488, 17249234955, 2, (
        (0, 1000000000000), (1230697623, 998769302377), (2447408683, 997555399109),
        (3649887735, 996356584850), (4837877501, 995173630546), (6011107911, 994006751557),
        (7169295038, 992856176510), (8312139906, 991722148438), (9439327145, 990604926072),
        (10550523482, 989504785288), (11645376026, 986110376242), (12723510317, 980334040983),
        (13784528104, 973141228254), (14828004782, 963900705267), (15853486434, 951765306075),
        (16860486396, 935755483358), (17848481234, 915035950480), (18816906003, 888428049867),
        (19765148612, 854628988898), (20692543084, 812202776249), (21598361381, 759660976037),
        (22481803427, 695503326193), (23341984745, 618489502308), (24177920954, 527721413960),
        (24988508015, 422952194376), (25772496619, 304819562585), (26528458286, 175024666156),
        (27254739410, 36442209024), (27949397151, -106974003593), (28610106856, -250305634895),
        (29234022505, -388371935259), (29817554539, -516738555178), (30355989684, -628962299229),
        (30842771666, -723331141457), (31267917727, -800181390895), (31613473837, -999999999823),
        (31824305304, -1000000000000),
    )
    yield 1001, 23555668274, 2, (
        (0, 1000000000000), (1020737950, 998979262050), (2034337609, 997967602047),
        (3040722761, 996963769294), (4039814979, 995968209784), (5031533520, 994980981079),
        (6015795213, 994002143042), (6992514337, 993031757952), (7961602493, 992069890622),
        (8922968462, 991116608539), (9876518057, 990171981998), (10822153968, 989236084253),
        (11759775582, 988308991685), (12689278801, 987390783973), (13610555842, 986481544287),
        (14523495020, 985581359492), (15427980512, 984445597029), (16323892100, 981286312263),
        (17211104900, 977355762655), (18089489053, 972439157307), (18958909399, 966987764180),
        (19819225114, 960769205321), (20670289315, 953588814511), (21511948626, 945185059154),
        (22344042695, 935428863988), (23166403665, 924082552171), (23978855586, 910976774536),
        (24781213761, 895856991108), (25573284015, 878491215589), (26354861883, 858551259143),
        (27125731687, 835827976642), (27885665506, 810032612283), (28634422000, 780885536573),
        (29371745082, 748130707519), (30097362393, 711511680850), (30810983550, 670797018394),
        (31512298126, 625817251563), (32200973296, 576450070397), (32876651090, 522632592844),
        (33538945148, 464406133929), (34187436871, 401897080889), (34821670802, 335355243802),
        (35441149048, 265143108120), (36045324444, 191750559445), (36633592108, 115794417774),
        (37205278833, 37992905710), (37759629580, -40819324419), (38295789963, -119739772408),
        (38812783060, -197811525031), (39309477991, -274068480697), (39784546070, -347551301112),
        (40236397496, -417355655697), (40663085908, -482538777289), (41062156453, -542547787310),
        (41430385776, -596393190318), (41763290123, -643534920225), (42054042403, -1000000000000),
        (42290364073, -1000000000000), (42434549179, -1000000000000),
    )
    yield 1998, 13870108718, 2, (
        (0, 1000000000000), (594819964, 999405180036), (1185480195, 998815178642),
        (1771936278, 998229589750), (2354142512, 997648584029), (2932051844, 997072200788),
        (3505615809, 996500480702), (4074784453, 995933465879), (4639506262, 995371199935),
        (5199728081, 994813728069), (5755395024, 994261097152), (6306450385, 993713355810),
        (6852835531, 993170554532), (7394489804, 992632745763), (7931350393, 992099984026),
        (8463352215, 991292015174), (8990427776, 989414063647), (9512507022, 986906480061),
        (10029517177, 983882775351), (10541382569, 980464580163), (11048024434, 976484208274),
        (11549360710, 971780126799), (12045305804, 966176539015), (12535770336, 959583585673),
        (13020660865, 951792562199), (13499879574, 942664344825), (13973323931, 931907419219),
        (14440886307, 919354238470), (14902453549, 904737471376), (15357906508, 887795943204),
        (15807119501, 868239173196), (16249959710, 845762593012), (16686286497, 820055280272),
        (17115950634, 790797331987), (17538793405, 757679454360), (17954645594, 720406073013),
        (18363326304, 678715949955), (18764641588, 632391697343), (19158382843, 581283315024),
        (19544324924, 525320406143), (19922223897, 464538359491), (20291814353, 399088770774),
        (20652806151, 329262645232), (21004880440, 255485446458), (21347684732, 178348673006),
        (21680826728, 98567791506), (22003866438, 17011425647), (22316305982, -65343509789),
        (22617576074, -147453166894), (22907017709, -228194312480), (23183856615, -306484565460),
        (23447166360, -381205703427), (23695812730, -451362605614), (23928365196, -516125258483),
        (24142945395, -574345110896), (24336940486, -625380336439), (24506372083, -1000000000000),
        (24644085046, -1000000000000), (24728106787, -1000000000000),
    )
    yield 2220, 12667358828, 2, (
        (0, 1000000000000), (899177879, 999100822121), (1788136832, 998213362298),
        (2666697530, 997336758694), (3534672001, 996471473730), (4391862923, 995617675733),
        (5238062855, 994775542810), (6073053356, 993945263710), (6896604009, 993127038767),
        (7708471316, 992193484483), (8508397446, 988685673949), (9296108812, 984045372199),
        (10071314440, 978117161189), (10833704102, 970348597951), (11582946158, 959825607604),
        (12318685037, 945940829603), (13040538307, 927721863688), (13748093203, 904065655409),
        (14440902519, 873675409726), (15118479674, 835077178599), (15780292746, 786692144731),
        (16425757181, 726932717245), (17054226756, 654302973774), (17664982260, 567673263735),
        (18257217055, 466467140757), (18830018364, 350956952927), (19382342506, 222514907203),
        (19912981315, 83794055227), (20420515304, -61317425089), (20903246025, -207938379546),
        (21359094106, -350488820722), (21785436928, -484272576722), (22178830855, -602141533597),
        (22534485715, -701817880926), (22845107857, -818489797362), (23097579630, -1000000000000),
        (23251618272, -1000000000000),
    )
    yield 4436, 7374088757, 2, (
        (0, 1000000000000), (519950003, 999480049997), (1033990908, 998966510475),
        (1542019017, 998459137066), (2043925636, 997958130327), (2539596663, 997463594746),
        (3028912145, 996975640538), (3511745768, 996494384155), (3987964295, 996019948834),
        (4457426922, 994797422568), (4919984558, 992307384314), (5375479001, 989109639576),
        (5823741995, 984879293241), (6264594152, 978982085365), (6697843700, 970990518189),
        (7123285030, 960211370268), (7540697000, 945808014359), (7949840929, 926747989555),
        (8350458220, 901775743433), (8742267507, 869443023017), (9124961207, 828097594995),
        (9498201299, 775988697781), (9861614107, 711363642938), (10214783745, 632650677237),
        (10557243775, 538763015554), (10888466384, 429337146577), (11207848061, 305105254482),
        (11514690185, 168132193310), (11808171937, 21932148882), (12087311189, -128624512960),
        (12350905542, -277720983837), (12597438465, -419608726714), (12824918676, -547822247848),
        (13030576255, -656700971187), (13210193645, -811420608281), (13356185559, -1000000000000),
        (13445258471, -1000000000000),
    )
    yield 5587, 6209845714, 2, (
        (0, 1000000000000), (432636504, 999567363496), (860356205, 999139990943),
        (1283072820, 998717727655), (1700695905, 998300727691), (2113130522, 997889079345),
        (2520276859, 997482875700), (2922029815, 997082215039), (3318278526, 996687201311),
        (3708905833, 995754271198), (4093787682, 993733790771), (4472792437, 991123888486),
        (4845780096, 987710767921), (5212601396, 982958662847), (5573096767, 976529609258),
        (5927095130, 967865532310), (6274412476, 956304340432), (6614850207, 941011369711),
        (6948193150, 920975521799), (7274207188, 895005584887), (7592636389, 861735477900),
        (7903199496, 819666767044), (8205585583, 767240615606), (8499448602, 702964602796),
        (8784400442, 625587311993), (9060001924, 534360388361), (9325750883, 429222729960),
        (9581066016, 311162605076), (9825264339, 182308246477), (10057528651, 45989788918),
        (10276858469, -93298104208), (10481991927, -230376377939), (10671272132, -359782529675),
        (10842394308, -476687922564), (10991849138, -575174897494), (11113325108, -651632435657),
        (11187440299, -1000000000000),
    )
    yield 11170, 3562118235, 2, (
        (0, 1000000000000), (248142076, 999751857924), (493464080, 999506650133),
        (735916526, 999264346851), (975447537, 999025020891), (1212002661, 998788724530),
        (1445524651, 998555512809), (1675953225, 998325443773), (1903224795, 998060454501),
        (2127272165, 997024560233), (2348024182, 995624128690), (2565405346, 993772938472),
        (2779335357, 991113705452), (2989728604, 987404894622), (3196493565, 982251785960),
        (3399532115, 975157463860), (3598738715, 965475766736), (3793999458, 952382900964),
        (3985190930, 934851985750), (4172178850, 911632918920), (4354816428, 881247346289),
        (4532942345, 842012233167), (4706378268, 792109312659), (4874925718, 729706542742),
        (5038362091, 653159284283), (5196435492, 561271346374), (5348857902, 453654201545),
        (5495295908, 331038019175), (5635357781, 195545873244), (5768574807, 50885846507),
        (5894373152, -97873416444), (6012029063, -244646125377), (6120592216, -383235041897),
        (6218740689, -507373631237), (6304461685, -610690331752), (6374135184, -1000000000000),
        (6416644536, -1000000000000),
    )
    yield 13312, 3081649138, 2, (
        (0, 1000000000000), (215365905, 999784634095), (428284232, 999571801803),
        (638712029, 999361486372), (846604274, 999153748596), (1051913705, 998948634098),
        (1254590638, 998746190903), (1454582752, 998546469648), (1651834859, 998289365316),
        (1846288640, 997364645882), (2037882338, 996126281105), (2226550426, 994470592011),
        (2412223212, 992084335355), (2594826391, 988750348416), (2774280532, 984105877855),
        (2950500470, 977695565958), (3123394606, 968922401096), (3292864078, 957022395235),
        (3458801774, 941043087333), (3621091151, 919811043706), (3779604805, 891929463628),
        (3934202728, 855796814012), (4084730140, 809647924478), (4231014779, 751679907420),
        (4372863445, 680201575783), (4510057515, 593917059487), (4642347011, 492199153538),
        (4769442562, 375440667743), (4891004179, 245380481079), (5006625060, 105222861059),
        (5115807166, -40380221615), (5217922343, -185658327872), (5312145790, -324308960286),
        (5397330193, -450593861468), (5471728619, -557380743777), (5532199203, -640336254463),
        (5569093651, -1000000000000),
    )
    yield 26620, 1749912280, 2, (
        (0, 1000000000000), (122646132, 999877353868), (243898422, 999756129481),
        (363732411, 999636331937), (482122458, 999517991993), (599041650, 999401136031),
        (714461692, 999285791810), (828352790, 999171988579), (940683514, 998802679699),
        (1051420652, 998132146817), (1160529037, 997231876816), (1267971351, 995889003929),
        (1373707907, 993943537724), (1477696389, 991134214321), (1579891564, 987113736332),
        (1680244931, 981406683928), (1778704328, 973380711441), (1875213454, 962197764493),
        (1969711311, 946779214012), (2062131531, 925759844782), (2152401560, 897463680248),
        (2240441667, 859911062419), (2326163708, 810862894036), (2409469583, 747958497271),
        (2490249269, 668951531454), (2568378265, 572053847274), (2643714215, 456420040835),
        (2716092327, 322638510576), (2785318987, 173189032897), (2851162528, 12676547523),
        (2913339329, -152350864979), (2971491669, -314501693579), (3025149844, -465758575652),
        (3073660482, -594671532774), (3116028745, -701347501332), (3150465409, -1000000000000),
        (3171475983, -1000000000000),
    )
    yield 91810, 652403827, 3, (
        (0, 1000000000000), (53482000, 999946518000), (106356190, 999893649116),
        (158611905, 999841400331), (210237964, 999789783801), (261222631, 999738811159),
        (311553567, 999688494644), (361217780, 999588171429), (410201565, 999315564807),
        (458490439, 998934929928), (506069066, 998345970478), (552921174, 997451990924),
        (599029456, 996101293916), (644375459, 994079716468), (688939460, 991079156240),
        (732700308, 986665006464), (775635257, 980232154241), (817719756, 970951166738),
        (858927206, 957706096518), (899228666, 939030799799), (938592497, 913046390676),
        (976983932, 877430065469), (1014364533, 829442092894), (1050691523, 766046486275),
        (1085916923, 684186288357), (1119986444, 581233819656), (1152838008, 455688162014),
        (1184399755, 307919419648), (1214587255, 140925655202), (1243299488, -39257996472),
        (1270412774, -223835194998), (1295771123, -403112756549), (1319169712, -565393919032),
        (1340323628, -700004179030), (1358799053, -805179370417), (1373815765, -1000000000000),
    )
    yield 183616, 353473579, 3, (
        (0, 1000000000000), (24847520, 999975152480), (49412655, 999950588490),
        (73690449, 999926312192), (97675707, 999902328991), (121362977, 999878644317),
        (144746526, 999855263880), (167820318, 999770522534), (190577986, 999623984950),
        (213012802, 999393856201), (235117639, 999033597906), (256884939, 998468737166),
        (278306660, 997593127622), (299374230, 996246745128), (320078484, 994194859712),
        (340409597, 991096170265), (360357000, 986461850135), (379909288, 979600689875),
        (399054102, 969554900666), (417777998, 955028775674), (436066274, 934290393292),
        (453902779, 905126714181), (471269655, 864804145606), (488147028, 810123571582),
        (504512606, 737632423630), (520341168, 643993050006), (535603871, 526739949873),
        (550267331, 384981735092), (564292321, 220840055013), (577631908, 39557469755),
        (590228631, -152805896408), (602010018, -341015981861), (612880907, -515979435069),
        (622708931, -661608162768), (631292539, -776626089711), (638269242, -1000000000000),
    )
    yield 1399600, 64017799, 3, (
        (0, 1000000000000), (5405035, 999994594965), (10748643, 999989251411),
        (16029746, 999983970378), (21247214, 999978753008), (26399862, 999973600483),
        (31486441, 999961899711), (36505640, 999931446592), (41456073, 999882158526),
        (46336277, 999799334052), (51144701, 999661279439), (55879701, 999433118736),
        (60539528, 999059600068), (65122317, 998453605741), (69626075, 997479797746),
        (74048664, 995930751976), (78387785, 993491514624), (82640958, 989692775485),
        (86805494, 983844528765), (90878468, 974952866239), (94856682, 961615191567),
        (98736624, 941908754627), (102514408, 913276572019), (106185711, 872469065446),
        (109745685, 815576134259), (113188842, 738306704112), (116508910, 636526421359),
        (119698625, 507219259778), (122749455, 349750411835), (125651190, 167241895390),
        (128391332, -32557436269), (130954115, -237552050583), (133318839, -435228127916),
        (135456711, -605031480778), (137323887, -740302611043), (138841516, -1000000000000),
    )
    yield 2799196, 35123861, 3, (
        (0, 1000000000000), (2983229, 999997016771), (5932554, 999994067462),
        (8847381, 999991152657), (11727086, 999988272981), (14571013, 999985429092),
        (17378476, 999976127338), (20148748, 999956087092), (22881066, 999922705197),
        (25574623, 999864771169), (28228561, 999765677280), (30841974, 999597628815),
        (33413897, 999315313332), (35943300, 998845657522), (38429082, 998071962628),
        (40870065, 996810942120), (43264978, 994777376603), (45612454, 991534377519),
        (47911008, 986425518304), (50159026, 978479795964), (52354743, 966294573802),
        (54496219, 947888242479), (56581311, 920578422767), (58607632, 880837186022),
        (60572507, 824328482586), (62472907, 746135209690), (64305369, 641369519939),
        (66065885, 506291857099), (67749746, 339897667749), (69351316, 145637848685),
        (70863696, -67419386457), (72278186, -285086805008), (73583361, -492058532571),
        (74763328, -665606852947), (75793888, -799904334980), (76631521, -1000000000000),
    )


def half_turn(pi_low, pi_high, series):
    """Exclude at most 20 nonaxial face orbits under a half-turn."""
    from bisect import bisect_left
    from fractions import Fraction

    T = 10**8
    pi_low = (pi_low*10**13//1)*Fraction(1,10**13)
    pi_high = -((-pi_high*10**13)//1)*Fraction(1,10**13)
    def up(x):
        return -((-x*T)//1)
    def down(x):
        return (x*T)//1

    # Angle and coefficients in units of 1/T.
    lower, upper, grid = [], [], []
    for i in range(65):
        x,y = pi_low*i/128,pi_high*i/128
        lower.append((down(x),max(0,down(series(y,0,10)))))
        grid.append(down(x*series(y,1,10)))
        if i < 64:
            c = series(y,0,10)
            if c <= 0:
                raise ArithmeticError("half-turn cosine")
            upper.append((up(y*series(y,1,11)/c),up((64-i)*pi_high/128)))

    M = 36
    samples, end = {},{}
    for j in range(2,38):
        end[j] = up(series(pi_low/(2*j),0,11)**j)
        samples[j] = []
        for i in range(M+1):
            x,y = pi_low*i/(2*M),pi_high*i/(2*M)
            sn = x*series(y,1,10)
            cs = max(0,series(y,0,10))
            d = series(x/j,0,11)**j
            samples[j].append((down(sn/d),down(cs/d)))

    def profile(j,b,tip):
        pts = [(b*z//T,b*x//T) for z,x in samples[j]]
        if tip > pts[-1][0]:
            pts.append((tip,0))
        if (pts[0][0] != 0 or pts[-1] != (tip,0) or
                any(a[0]>=c[0] for a,c in zip(pts,pts[1:]))):
            raise ArithmeticError("profile nodes")
        out = []
        for z,x in pts:
            while len(out) >= 2:
                (s,a),(t,c) = out[-2:]
                if (x-c)*(t-s) < (c-a)*(z-t):
                    break
                out.pop()
            out.append((z,x))
        return out

    def chord_values(P,L):
        i = 0
        for z in L:
            while P[i+1][0] < z:
                i += 1
            (s,a),(t,b) = P[i:i+2]
            yield (a*(t-z)+b*(z-s))//(t-s)

    def gain(l,m,b,tip):
        f = profile(l,T,tip)
        g = profile(m,b,tip)
        Z = sorted({z for z,x in f+g})
        vals = zip(Z,chord_values(f,Z),chord_values(g,Z))
        z,a,c = next(vals)
        total = sq = 0
        for w,b,d in vals:
            L = (3*z+w)*a+(z+w)*b
            H = (z+w)*a+(z+3*w)*b
            ff = L*a+H*b
            sq += (w-z)*ff
            fg = L*c+H*d
            i = min(64,bisect_left(grid,ff*T//max(fg,1)))
            total += (w-z)*max(u*ff+v*fg for u,v in lower[max(i-1,0):i+1])
            z,a,c = w,b,d
        delta = max(0,3*tail(l,tip)*T**3-sq)
        return total+128*T*delta//100

    # Piecewise growth estimates on the meridians.
    import numpy as np
    M = 960
    vals = []
    for j in range(M//2+1):
        x,y = pi_low*j/M,pi_high*j/M
        s = down(x*series(y,1,10))
        if up(y*series(x,1,11))>s+2:
            raise ArithmeticError("meridian trigonometry")
        vals.append(s)
    vals += vals[-2::-1]
    sn = np.array(vals[:-1]+[-s for s in vals[:-1]],dtype=np.int64)
    cs = np.roll(sn,-M//2)
    a = np.arange(M+1)[:,None]
    d = a.T-a
    c24 = 3*(3*T+4*cs[d]+cs[(2*d)%(2*M)])
    q24 = (4*(sn[d]+sn[(2*d)%(2*M)])*sn[a]
           +3*(T-cs[(2*d)%(2*M)])*cs[a])

    def grid_bound(j,initial,stop,sign,start=0):
        # C * previous + sign * Q, allowing ties between successive nodes.
        A = c24[start:stop+1,start:stop+1]
        B = q24[start:stop+1,start:stop+1]*sign
        valid = d[start:stop+1,start:stop+1]>=0
        y = initial
        for k in range(1,j+1):
            tmp = (A*(y if k==1 else y[:,None])+B)//(24*T)+10
            y = tmp[0] if k==1 else np.where(valid,tmp,-3*T).max(axis=0)
            if y.min() < -2*T or y.max() > 2*T:
                raise ArithmeticError("meridian range")
            yield int(y[-1])+up(12*k*(pi_high/(2*M))**2)

    # Integral to pi/3 plus 3/20 of the fourth power of the radius there.
    anchor = {}
    trial = {5:11873, 6:11337, 7:10969, 8:10701, 9:10497, 10:10337,
             11:10207, 12:10099, 13:10010, 14:9933}
    for l,num in trial.items():
        score = num*(T//10000)
        if list(grid_bound(l,score,2*M//3,-1))[-1] > 3*T//20:
            raise ArithmeticError(("negative meridian bound", l))
        radius = down(1/series(pi_low/(3*l),0,11)**l)
        anchor[l] = score,radius

    def tail(l,tip):
        if l not in anchor:
            return 0
        score,radius = anchor[l]
        # Lower bound for J(q,R) - (3/20) q^4 at the two endpoints.
        def payment(q):
            return ((q*q*tip*(T*tip+2*86602540*q))//(12*T**4)
                    + ((-3*q**4)//(20*T**3)))
        return score+min(payment(min(tip,radius)),payment(tip))

    inner = dict(enumerate(grid_bound(19,T//4,M,1),1))
    outer = dict(enumerate(grid_bound(37,0,M,1,M//2),1))

    def band(ids,use_arc):
        P,Q = zip(*(upper[i] for i in ids))
        if list(P)!=sorted(P):
            raise ArithmeticError("band order")
        N = len(P)
        q = min(Q) if use_arc else 0
        weights = [x-q for x in Q]
        def linear(X):
            return sum((2*i+1)*v for i,v in enumerate(X))
        return N,sum(P),linear(P),q,sum(weights),linear(weights)

    bands = [band([i+t for i in [32,32,33,34,35,36,37,39,41,43,45,48]],u)
             for t in (0,-2,2,-4,4) for u in (True,False)]

    def comparison(k,h,c,r,data):
        n,P,U,q,W,Z = data
        # Maximize (C+A*y-B*y^2)/D for 0 <= y <= r^2 in integer units.
        D = 4*h*n*n
        A = 8*h*n*W*c*c
        B = h*(4*U-3*n*P)+4*(h+1)*Z-q*D
        C = 4*h*n*P*inner[k]*T**3 - ((-q*D*c**4*outer[h])//T)
        if B>0 and A<=2*B*r*r:
            return -((-(4*B*C+A*A))//(4*B*D))
        return -((-(C+A*r*r-B*r**4))//D)

    def exclude(k,h,b,c):
        l, m = 21-k,39-h
        tip = max(samples[l][-1][0],b*samples[m][-1][0]//T)
        r = min(end[k],-((-c*end[h])//T))
        if tip > 3*r:
            return
        if not (h*c*c >= (h+1)*r*r):
            raise ArithmeticError("positive envelope")
        ff = -((-k*T**4)//(k+2))
        gg = 2*c*c*r*r-((h+1)*r**4)//h
        limit = min(p*ff+q*gg for p,q in upper)
        need = gain(l,m,b,tip)
        if need > 3*limit:
            return
        if any(3*comparison(k,h,c,r,data) < need for data in bands):
            return
        if c-b <= 1:
            raise ArithmeticError(("half-turn",k,h,b,c))
        d = (b+c)//2
        exclude(k,h,b,d)
        exclude(k,h,d,c)

    for k in range(2,20):
        for h in range(2,38):
            exclude(k,h,T,3*T)
    print("Rotation order 2 requires at least 43 faces")


def aligned_slices(pi_low, pi_high, series, mode, n=96):
    """Two nested sections of a solid with collinear equilibria."""
    from math import isqrt
    from fractions import Fraction as R
    from functools import cache
    import numpy as np
    # Length, angle/area, and integral weight units.
    T, A, W = 5000, 100000, 120000
    D = (R(57,20), R(113,40), R(69,25))[mode]
    L, H = D.numerator,D.denominator

    def up(x):
        return -((-x)//1)

    def cuts(x):
        return x*x/2+2*x**3/(3*D)+x**4/(4*D*D)

    def down(x):
        return D**2*(x*x/2-2*x**3/3+x**4/4)

    h = [R(i,n) for i in range(n+1)]
    a = np.array([W*(cuts(v)-cuts(u))//1 for u,v in zip(h,h[1:])],dtype=np.int64)
    b = np.array([W*(down(v)-down(u))//1 for u,v in zip(h,h[1:])],dtype=np.int64)
    gap = up(W*(cuts(R(1))-down(R(1))))
    if not (0 < gap < W and a.min() >= 0 and b.min() >= 0 and
            max(a.sum(),b.sum())<=W):
        raise ArithmeticError("section weights")

    if int((a+1).sum())>W:
        raise ArithmeticError("upper weights")
    M = 48
    pi0, pi1 = pi_low*A//1, up(pi_high*A)
    arcs, tans, cosines, sines = [], [], [], []
    for i in range(M+1):
        x,y = pi_low*i/(2*M),pi_high*i/(2*M)
        c = series(y,0,10)
        if i<M:
            if c<=0:
                raise ArithmeticError("sector tangent")
            tans.append(up(A*y*series(y,1,11)/c))
        arcs.append(x*A//1)
        cosines.append(max(0,c*A//1))
        sines.append(x*series(y,1,10)*A//1)
    if max(tans)>40*A or pi1>4*A:
        raise ArithmeticError("sector range")
    alpha,tau,cs,sn = (np.array(s,dtype=np.int64) for s in (arcs,tans,cosines,sines))

    # Choice of angle only. Every angle is valid.
    def nearest(u,v):
        x = u*A//np.maximum(1,v)
        j = np.searchsorted(sn,x).clip(1,M)
        return j-(sn[j]-x>x-sn[j-1])

    def segment(p,w):
        k = np.minimum(M-1,M-nearest(w,p))
        return np.maximum(0,(alpha[k]*p*p-tau[k]*w*w)//(T*T))

    @cache
    def heights(d,k,positive):
        # d is a lower or upper bound on the central radius in units 1/T.
        # The signed value -1 uses just radial monotonicity.
        factor = int(k>0)
        k = abs(k)
        P = []
        for i in range(n):
            if positive:
                v = (k*n*n*d*d-(k+factor)*T*T*i*i)*L**2
                v = isqrt(max(0,v)//(k*(L*n+H*i)**2))+1
            else:
                v = k*(H*n*d)**2-(k-factor)*(L*i*T)**2
                if L*i*T>H*n*d:
                    v = 0
                v = isqrt(max(0,v)//(k*(H*(n-i))**2))
                v = min(v,9*T)
            P.append(v)
        p = np.array(P,dtype=np.int64)
        if not positive:
            p = np.maximum.accumulate(p)
        if p.min()<0 or p.max()>(3*T+1 if positive else 9*T):
            raise ArithmeticError("section profile")
        return p

    tested = 0
    def box(d,e,g,h,k,l):
        nonlocal tested
        g,e = max(g,d),min(e,h)
        if g>h or d>e:
            return
        tested += 1
        P,G = heights(e,k,True),heights(h,hmax,True)
        p,u = heights(d,l,False),heights(g,mmax,False)
        upper = -((-pi1*G*G)//(T*T))-segment(G,P)
        j = nearest(p,u)
        lower = ((pi0//2+alpha[j])*p*p+cs[j]*p*u)//(T*T)
        if min(lower.min(),upper.min())<0 or max(lower.max(),upper.max())>400*A:
            raise ArithmeticError("disk and hull areas")
        if lower@b > upper@(a+1):
            return
        # The input disk and spike can both be shrunk for this estimate.
        G0 = G[:,None]
        m = np.minimum(p,G0)
        dd = np.maximum(0,u*u-m*m)
        v = np.sqrt(dd).astype(np.int64)+1
        if not np.all((v>=1)&(v<=10*T)&(v*v>=dd)):
            raise ArithmeticError("triangle width")
        tri = A*m*np.maximum(0,u-G0)**2//(T*T*v)
        extra = np.maximum(tri,segment(p,P[:,None]))
        extra = np.maximum(extra,lower-upper[:,None])
        if (extra.min()<0 or extra.max()>400*A or upper.min()<0 or upper.max()>400*A):
            raise ArithmeticError("section areas")
        if a@extra@b > gap*(upper@(a+1)):
            return
        if max(e-d,h-g)<=1:
            raise ArithmeticError(("aligned sections",k,d,e,g,h))
        if e-d>=h-g:
            mid = (d+e)//2
            box(d,mid,g,h,k,l)
            box(mid,e,g,h,k,l)
        else:
            mid = (g+h)//2
            box(d,e,g,mid,k,l)
            box(d,e,mid,h,k,l)

    def cos_bound(j):
        return series(pi_low/(2*j),0,11)**j

    if mode==0:
        hmax = mmax = -1
        box(T,3*T,T,3*T,-1,-1)
    elif mode==2:
        for i,j in [(2,5),(6,7),(8,9),(10,13)]:
            minimum = (T/cos_bound(5))//1
            for v,hmax in [(2,4),(5,7),(8,11),(12,16),(17,21)]:
                mmax = 23-v
                maximum = up(T*R(113,40)*cos_bound(mmax))
                box(minimum,maximum,minimum,maximum,j,15-i)
    else:
        hmax = mmax = 21
        for i,j in [(2,8),(9,10),(11,13)]:
            minimum = (T/cos_bound(j))//1
            box(minimum,3*T,minimum,3*T,j,15-i)
    print("Aligned section boxes",D,tested,flush=True)


def aligned_trees(trees, parents):
    """Spherical covering test at fourteen faces, given aligned_slices."""
    from functools import cache

    @cache
    def shape(t):
        # Height and undirected diameter, counting edges.
        children = [shape(c) for c in t]
        a,b = sorted([u+1 for u,v in children]+[0,0],reverse=True)[:2]
        return a,max([a+b]+[v for u,v in children])

    def deep(p):
        d = [0]
        for j in p[1:]:
            d.append(1+d[j])
        return [i for i,h in enumerate(d) if h>=5],d

    first = []
    for i,t in enumerate(trees(14)):
        if shape(t)[1]<9:
            continue
        p = parents(t)
        ids,d = deep(p)
        if len(ids)<3 or len({p[j] for j in ids})==1:
            continue
        if len(ids)==3 and any(all(i==j or p[i]==j or p[j]==i for j in ids) for i in ids):
            continue
        first.append((i,t))

    if len(trees(14))!=32973 or len(first)!=4531:
        raise ArithmeticError("aligned tree enumeration")
    counts = [len(first)]
    for T,a in [(452,160),(1356,480),(552,200),(1656,600)]:
        first = radius_test(first,T,start=a,faces=14)
        counts.append(len(first))
        if T==1356:
            for i,t in first:
                p = parents(t)
                ids,d = deep(p)
                if len(ids)==3:
                    continue
                at_five = [j for j in ids if d[j]==5]
                if not (len(ids)==4 and len(at_five)==2 and len({p[j] for j in at_five})==1):
                    raise ArithmeticError("transverse radius cases")
    if first:
        raise ArithmeticError("aligned trees remain")
    print("Aligned tree counts", counts,flush=True)


def rotation_limit():
    """Lower Riemann sums for the four limiting meridian weights."""
    from math import isqrt
    from fractions import Fraction as R
    r = [0,20,37,53,69,78,87,100]
    t = [453,514,589,702,847,991,998]
    v = [439,485,546,638,761,918,999]
    cuts = list(zip(t, v, r, r[1:]))
    if (r != sorted(r) or min(t+v) <= 0 or max(t+v) >= 1000 or
            t != sorted(t) or v != sorted(v)):
        raise ArithmeticError("limiting weights")
    d = sum(R(h-l,100)*(R(2*x+y,2000)-1) for x,y,l,h in cuts)
    D = sum(R((200-l-h)*(h-l),20000)*R(2*x**3+y**3,6*10**9)
            for x,y,l,h in cuts)

    def integral(w):
        m = 500
        total = 0
        # The average over [z,1] has the same monotonicity as w.
        indices = range(m) if w == sorted(w) else range(1,m+1)
        if w != sorted(w) and w != sorted(w, reverse=True):
            raise ArithmeticError("monotonicity")
        for i in indices:
            if i == m:
                a = R(w[-1],2000)
            else:
                z = R(i*i,m*m)
                a = sum(b*max(0,R(h,100)-max(z,R(l,100)))
                        for b,l,h in zip(w,r,r[1:]))/(1-z)/2000
            total += isqrt(int(a*10**12))
        return R(total,m*10**6)

    a = integral([2*x for x in t])
    b = integral([2000-x for x in v])
    c = integral([2000-2*x for x in t])
    e = integral(v)
    J = (a+b)**2 + (c+e)**2/2
    if not (d == R(7,200000) and D == R(2085337059861,40000000000000)
            and J > R(33446,10000) > 64*D):
        raise ArithmeticError("limiting comparison")
    print("Rotation orders tending to infinity: liminf F/q^3 >= 64/pi^2")


def rotation_table():
    """Lower bounds given a proper rotation of order q or higher."""
    from math import factorial
    from fractions import Fraction as R

    # Order, excluded number of face orbits, sector parameters in thousandths.
    rows = [
        (3, 43, [494, 535, 608, 707, 841, 932, 985],
          [476, 505, 558, 597, 597, 597, 597]),
        (4, 88, [473, 517, 594, 693, 824, 923, 985],
          [458, 489, 547, 611, 688, 774, 965]),
        (5, 146, [468, 512, 592, 690, 819, 919, 985],
          [453, 485, 546, 614, 713, 827, 965]),
        (6, 216, [466, 511, 593, 692, 819, 920, 985],
          [452, 485, 546, 618, 714, 821, 923]),
        (7, 299, [460, 504, 586, 682, 814, 921, 985],
          [449, 481, 545, 617, 729, 834, 918]),
        (8, 394, [462, 506, 587, 685, 821, 932, 985],
          [446, 479, 543, 617, 714, 827, 893]),
        (9, 503, [461, 505, 587, 681, 821, 936, 985],
          [448, 480, 543, 620, 722, 805, 894]),
        (10, 625, [458, 503, 585, 678, 813, 936, 985],
          [445, 477, 542, 620, 740, 831, 911]),
        (11, 759, [459, 503, 586, 680, 811, 941, 985],
          [445, 477, 544, 616, 735, 826, 904]),
        (12, 907, [449, 487, 569, 678, 821, 940, 985],
          [439, 455, 524, 667, 787, 871, 947]),
        (16, 1624, [441, 482, 585, 680, 803, 928, 984],
          [435, 470, 528, 670, 793, 870, 944]),
        (24, 3676, [450, 494, 576, 670, 795, 944, 985],
          [437, 469, 533, 663, 781, 859, 934]),
    ]

    def atan_sum(x, terms):
        return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(terms))

    pi_low = 16*atan_sum(R(1,5),12)-4*atan_sum(R(1,239),5)
    pi_high = 16*atan_sum(R(1,5),13)-4*atan_sum(R(1,239),4)

    def series(x, offset, terms):
        return sum((-1)**i*x**(2*i)/factorial(2*i+offset) for i in range(terms))

    T = 10**16
    C = [0,T//3]
    for j in range(2, 2*max(row[1] for row in rows)+1):
        a = (T+C[-1])**3
        C.append(T*(a-T**3)//(3*a))

    def sector(q, j, k):
        t, v = R(j,1000), R(k,1000)
        x, y = t*pi_high/q, v*pi_low/q
        z = 2*v*pi_high/q
        if not (q >= 3 and 0 < t < 1 and 0 < v < 1 and 4*v <= q and
                0 < x < 2 and 0 < y < 2 and 0 < z < 2):
            raise ArithmeticError("rotation parameters")
        if min(series(x,0,10),series(y,0,10)) <= 0:
            raise ArithmeticError("cosine")
        f = t*series(x,1,11)/series(x,0,10)
        a = 1-v+v*series(y,1,10)/(2*series(y,0,11))
        b = v*series(z,1,10)/2
        if q == 3:
            b = min(b, series(2*pi_high/3,1,10)-a/4)
        return -((-f*T)//1), int((1-t)*T), (a*T)//1, (b*T)//1

    from math import isqrt
    from bisect import bisect_right
    S = 10**8
    if T != S*S:
        raise ArithmeticError("scales")
    knots = [0,26,43,58,70,80,87]
    m = 2048

    def wmean(coeff, X, positive, inner):
        # Linear interpolation at knots in hundredths. Integrate exactly
        # on [X*x^2,X] before rounding the average's square root.
        increasing = (positive == inner)
        if min(coeff) <= 0 or list(coeff) != sorted(coeff, reverse=not increasing):
            raise ArithmeticError("area weights")
        if not positive and X != 1:
            raise ArithmeticError("negative scale")
        U, V = 100*X.numerator*m*m, X.denominator*m*m
        tail = [0]*len(knots)
        tail[-1] = 2*coeff[-1]*(U-knots[-1]*V)
        for i in reversed(range(len(knots)-1)):
            tail[i] = tail[i+1]+(coeff[i]+coeff[i+1])*(knots[i+1]-knots[i])*V

        def segment(u):
            i = bisect_right(knots,u//V)-1
            if i+1 == len(knots):
                return coeff[i],1,coeff[i],1
            p = knots[i]*V
            h = knots[i+1]*V
            d = h-p
            a = coeff[i]*(h-u)+coeff[i+1]*(u-p)
            z = tail[i+1]*d+(h-u)*(a+coeff[i+1]*d)
            return z, 2*(U-u)*d, a, d

        low = []
        high = []
        prev = segment(0)
        step = 100*X.numerator
        for j in range(m):
            cur = segment(step*(j+1)**2)
            v,w,c,d = prev
            a,b = cur[:2]
            s,t = isqrt(v//w),isqrt(a//b)
            low.append(min(s,t))
            high.append(max(s,t)+1)
            prev = cur
        L = sum(low)//m
        # Upper bound on the loss from using actual, instead of unit,
        # squared radius in the positive moment.
        total = sum(high)
        acc = M = 0
        for j in range(m):
            prefix = acc+high[j]
            i,r = (prefix,j+1) if increasing and j+1 < m else (acc,j)
            if not positive:
                if step*j*j < V*knots[-1]:
                    ind = j+1 if increasing else j
                    y,t = segment(step*ind*ind)[2:]
                    if (m+j)*low[j]**3*(m-r)*t < 2*(j+1)*y*(total-i):
                        raise ArithmeticError(("tail estimate",inner,j))
                acc = prefix
                continue
            num = (total-i)*(total+prefix)
            den = (m-r)*(m+j)*low[j]**2
            M = max(M, -((-num*S)//den))
            acc = prefix
        return (L,M) if positive else L

    def weighted(n, a, b, inner):
        # p and M bound the power and the normalized tail quotient.
        p = R(2)
        for i in range(len(knots)-1):
            w = R(knots[i+1],knots[i+1]-knots[i])
            if inner:
                p = max(p, 2+w*R(a[i+1]-a[i],a[i+1]),
                        2+(w-1)*R(a[i+1]-a[i],a[i]))
                if 2*b[i+1] < w*(b[i]-b[i+1]):
                    raise ArithmeticError("negative weight decay")
        Lminus = wmean(b,R(1),False,inner)

        # Baseline: integral of (b-a)(X-s) over [0,X], at scale T.
        w = [y-x for x,y in zip(a,b)]
        z,d,h = R(w[-1],2),0,0
        for i,(l,r) in enumerate(zip(knots,knots[1:])):
            u = w[i]-w[-1]
            v = w[i+1]-w[-1]
            d += R((r-l)*(u+v),200)
            h -= R((r-l)*((2*l+r)*u+(l+2*r)*v),60000)

        # A box [lo,hi] uses the positive weight at hi.
        best = None
        for lo,hi in boxes:
            if inner:
                lo = hi = R(1)
            L,M = wmean(a,hi,True,inner)
            pm = -((-p*M)//1)
            add = min(
                L*L*S//(k*S+pm) + 2*C[n+2-k]*Lminus*Lminus//T
                for k in range(2,n+1)
            )
            Q = z+add
            # Minimize Q*X^2+d*X+h exactly.
            v0 = min((Q*lo+d)*lo+h, (Q*hi+d)*hi+h)
            if Q > 0 and 2*Q*lo < -d < 2*Q*hi:
                v0 = min(v0,h-d*d/(4*Q))
            if best is None or v0 < best:
                best = v0
            if inner:
                break
        return best

    rotation_limit()
    for mode in range(3):
        aligned_slices(pi_low, pi_high, series, mode)
    half_turn(pi_low, pi_high, series)
    for q,n,t,v in rows:
        # X <= sec^2(pi/q), or the coarser 4 for q=3.
        c = series(pi_high/q,0,10)
        if c <= 0:
            raise ArithmeticError("secant")
        last = min(4,-((-10**6/(c*c))//1)*R(1,10**6))
        G = min(last-1, R(5 if q==3 else 3,q*q))
        partition = [1+i*G/20 for i in range(21)]
        while partition[-1] < last:
            partition.append(min(last,2*partition[-1]-1))
        boxes = list(zip(partition,partition[1:]))
        af,ag,bf,bg = zip(*(sector(q,j,k) for j,k in zip(t,v)))
        gap = weighted(n,af,bf,True)+weighted(2*n-1,ag,bg,False)
        if gap <= 0:
            raise ArithmeticError(("weighted estimate",q))
        print("Rotation order",q,"requires at least",1+q*(n+1),"faces")


# Central sections, using the transfer arithmetic of #300179.
def section_tables(p, num, den, L=10**11,keep=False):
    from bisect import bisect_right
    N=4*p
    D=2*p
    quad=[(i,p) for i in range(p)]+[(p,p-i) for i in range(p)]
    half=quad+[(v,-u) for u,v in quad]+[(0,-p)]
    rays=[(-u,v) for u,v in half[:0:-1]]+half
    data=[(u,v,u*u+v*v) for u,v in rays]
    extra=(115*L+8*p*p-1)//(8*p*p)
    prefix=[0]
    for (u,v,S),(w,x,T) in zip(data[N:-1],data[N+1:]):
        z=v*w-u*x
        t=u*w+v*x
        P=3*t**3
        h=((P//t-z*z)*z*S*T+P*(u*v*T-w*x*S))
        prefix.append(prefix[-1]+L*h//(2*P*S*T))
    cache={}
    storage={}
    coeff=[None]*(2*N+1)
    def row(j):
        if coeff[j] is not None:
            return coeff[j]
        w,x,T=data[j]
        mult=8*L if j<=N else -L
        out=[]
        for i in range(max(0,j-D),j+1):
            u,v,S=data[i]
            e=u*w+v*x
            g=v*w-u*x
            z=e*u
            y=w*S
            E=e**4
            a=3*S*E
            h=mult*e*g*(z*z+z*y+y*y)
            b=S**3
            if i<N<j and e:
                if v<=0:
                    raise ArithmeticError()
                a*=v
                h=h*v-9*L*E*u**3
                b*=v
            out.append((a,h,b))
        coeff[j]=out
        return out
    def costs(a,g,steps):
        if not (0<=a<=N and 0<=g<=a and g<D and steps>=1):
            raise ArithmeticError()
        if a==0:
            return 0,[0]*(steps+1)
        start=N-a
        cut=start+g
        if (a,g) in cache:
            lam,V,res=cache[a,g]
        else:
            A,H,_=row(cut)[start-max(0,cut-D)]
            if A<=0 or not 0<=H<=12*L*A:
                raise ArithmeticError('cut cost')
            lower=H//A
            lam=(H+A-1)//A
            V=[0]*(2*N+1)
            for j in range(cut,start+D+1):
                A,H,b=row(j)[start-max(0,j-D)]
                q=3*b*data[j][2]**2
                V[j]=max(0,(H-A*lower+q-1)//q)
            if keep:storage[a,1]=V
            res=[0,bisect_right(prefix,min(v+w for v,w in zip(V[N:],prefix)))]
        for k in range(len(res),steps+1):
            B=[0]*(2*N+1)
            stack=[(cut,2*N,cut,2*N)]
            while stack:
                lo,hi,beg,end=stack.pop()
                if lo>hi:
                    continue
                j=(lo+hi)//2
                imax=-1
                P=-1
                Q=1
                offset=max(0,j-D)
                r=max(beg,offset)
                t=min(end,j)
                block=row(j)
                for i,(A,H,b) in enumerate(block[r-offset:t-offset+1],r):
                    h=A*V[i]+H
                    if h*Q>=P*b:
                        imax=i
                        P=h
                        Q=b
                if P<0 or imax<0:
                    raise ArithmeticError('transfer')
                q=3*Q*data[j][2]**2
                B[j]=(P+q-1)//q+extra
                stack.append((lo,j-1,beg,imax))
                stack.append((j+1,hi,imax,end))
            V=B
            if keep:storage[a,k]=V
            cost=min(v+w for v,w in zip(V[N:],prefix))
            res.append(bisect_right(prefix,cost))
        cache[a,g]=(lam,V,res)
        return lam,res
    def pays(d,lam,b0,b1):
        if not (0<=d<=b0<=b1<=N):
            return False
        if lam==0:
            return True
        u,v=half[b0]
        a,k=half[d]
        z=u*k-v*a
        q=u*a+v*k
        if q<=0 or not 0<z*den<=num*q:
            return False
        c=den*q+num*z
        j=z*(num*num+den*den)**2*L
        k=3*den**3*c**3*lam
        for w,x in (half[b0],half[b1]):
            Z=den*(w*q-x*z)
            Y=w*c
            if j*(Z*Z+Z*Y+Y*Y)<=k*(w*w+x*x):
                return False
        return True
    def paid_all(d,lam,b0,b1):
        if pays(d,lam,b0,b1):
            return True
        return (b1>b0 and all(pays(d,lam,i,i+1) for i in range(b0,b1)))
    def direction(a,b):
        u,v=half[a]
        w,x=half[b]
        return (int(a+b>N),u*x+v*w,v*x-u*w)
    def leq(r,s):
        i,y,x=r
        j,v,u=s
        if i!=j:
            return i<j
        if not i and y==v==0:
            return x>=u
        return x*v>=y*u
    if keep:return costs,row,half,data,storage
    return costs,paid_all,direction,leq,cache,half


def section_check(p, num, den, total, certificate):
    costs,pays,direction,leq,cache,_=section_tables(p,num,den)
    N=4*p
    if len(certificate)!=total//2:
        raise ArithmeticError('number of splits')
    count=0
    for m,steps in enumerate(certificate,1):
        reach=direction(0,0)
        for a,b0,b1,g,h in steps:
            if not (0<=b0<=b1<=N and leq(direction(a,b0),reach)):
                raise ArithmeticError('angle gap')
            if total==13 and (g or h):
                raise ArithmeticError('unexpected terminal cap')
            for tilt,cut,parts,x,y in ((a,g,m,b0,b1),(N-a,h,total-m,N-b1,N-b0)):
                lam,d=costs(tilt,cut,parts)
                if not pays(d[parts],lam,x,y):
                    raise ArithmeticError('terminal comparison')
            reach=direction(a,b1)
            count+=1
        if not leq(direction(N,N),reach):
            raise ArithmeticError('incomplete cover')
    return count

def central_sections():
    # Up to twelve sides. No condition on the ratio.
    a=section_check(210,14,5,13,[
        [
            (0, 0, 260, 0, 0), (52, 88, 252, 0, 0), (105, 121, 243, 0, 0),
            (210, 106, 225, 0, 0), (420, 1, 254, 0, 0), (630, 1, 448, 0, 0),
            (840, 1, 840, 0, 0),
        ],
        [
            (0, 0, 305, 0, 0), (52, 99, 299, 0, 0), (105, 169, 293, 0, 0),
            (157, 202, 286, 0, 0), (210, 213, 280, 0, 0), (262, 213, 275, 0, 0),
            (315, 202, 272, 0, 0), (367, 183, 275, 0, 0), (420, 159, 293, 0, 0),
            (525, 126, 370, 0, 0), (630, 122, 453, 0, 0), (840, 122, 840, 0, 0),
        ],
        [
            (0, 0, 341, 0, 0), (52, 104, 337, 0, 0), (105, 195, 331, 0, 0),
            (157, 251, 326, 0, 0), (210, 273, 321, 0, 0), (236, 279, 319, 0, 0),
            (262, 284, 317, 0, 0), (288, 287, 315, 0, 0), (315, 288, 313, 0, 0),
            (328, 287, 313, 0, 0), (341, 286, 313, 0, 0), (354, 285, 313, 0, 0),
            (367, 283, 314, 0, 0), (393, 277, 317, 0, 0), (420, 270, 324, 0, 0),
            (446, 262, 335, 0, 0), (472, 254, 349, 0, 0), (525, 238, 385, 0, 0),
            (630, 219, 460, 0, 0), (840, 214, 840, 0, 0),
        ],
        [
            (0, 0, 373, 0, 0), (105, 213, 365, 0, 0), (157, 277, 360, 0, 0),
            (210, 305, 356, 0, 0), (262, 322, 352, 0, 0), (288, 328, 350, 0, 0),
            (301, 330, 349, 0, 0), (315, 333, 348, 0, 0), (328, 334, 348, 0, 0),
            (341, 335, 347, 0, 0), (347, 335, 347, 0, 0), (354, 335, 347, 0, 0),
            (360, 336, 347, 0, 0), (367, 335, 347, 0, 0), (373, 335, 347, 0, 0),
            (380, 335, 347, 0, 0), (386, 335, 348, 0, 0), (393, 334, 348, 0, 0),
            (406, 333, 350, 0, 0), (420, 331, 353, 0, 0), (433, 329, 356, 0, 0),
            (446, 326, 360, 0, 0), (472, 322, 371, 0, 0), (525, 312, 399, 0, 0),
            (630, 299, 467, 0, 0), (735, 289, 593, 0, 0), (840, 288, 840, 0, 0),
        ],
        [
            (0, 0, 404, 0, 0), (105, 224, 396, 0, 0), (157, 294, 392, 0, 0),
            (210, 327, 388, 0, 0), (262, 347, 384, 0, 0), (288, 356, 382, 0, 0),
            (301, 360, 381, 0, 0), (315, 363, 380, 0, 0), (328, 366, 379, 0, 0),
            (334, 367, 379, 0, 0), (341, 369, 378, 0, 0), (347, 369, 378, 0, 0),
            (354, 370, 378, 0, 0), (360, 371, 377, 0, 0), (363, 371, 377, 0, 0),
            (367, 372, 377, 0, 0), (370, 372, 377, 0, 0), (373, 372, 377, 0, 0),
            (376, 372, 377, 0, 0), (380, 372, 377, 0, 0), (383, 372, 377, 0, 0),
            (386, 373, 377, 0, 0), (389, 373, 377, 0, 0), (391, 373, 377, 0, 0),
            (393, 373, 378, 0, 0), (396, 373, 378, 0, 0), (399, 373, 378, 0, 0),
            (402, 373, 378, 0, 0), (406, 372, 378, 0, 0), (409, 372, 379, 0, 0),
            (413, 372, 379, 0, 0), (416, 372, 379, 0, 0), (420, 372, 380, 0, 0),
            (426, 371, 381, 0, 0), (433, 371, 382, 0, 0), (439, 370, 383, 0, 0),
            (446, 370, 385, 0, 0), (459, 368, 388, 0, 0), (472, 366, 392, 0, 0),
            (498, 363, 402, 0, 0), (525, 359, 415, 0, 0), (577, 353, 444, 0, 0),
            (735, 340, 597, 0, 0), (840, 336, 840, 0, 0),
        ],
        [
            (0, 0, 435, 0, 0), (105, 232, 427, 0, 0), (210, 342, 419, 0, 0),
            (262, 367, 416, 0, 0), (288, 378, 413, 0, 0), (315, 387, 411, 0, 0),
            (328, 391, 410, 0, 0), (341, 395, 409, 0, 0), (347, 396, 408, 0, 0),
            (354, 398, 408, 0, 0), (360, 399, 407, 0, 0), (367, 400, 407, 0, 0),
            (373, 401, 407, 0, 0), (376, 402, 407, 0, 0), (380, 402, 406, 0, 0),
            (383, 402, 406, 0, 0), (386, 403, 406, 0, 0), (389, 403, 406, 0, 0),
            (391, 403, 406, 0, 0), (394, 403, 406, 0, 0), (396, 404, 406, 0, 0),
            (397, 404, 406, 0, 0), (399, 404, 406, 0, 0), (400, 404, 406, 0, 0),
            (402, 404, 406, 0, 0), (404, 404, 406, 0, 0), (406, 404, 406, 0, 0),
            (407, 404, 406, 0, 0), (408, 404, 406, 0, 0), (409, 404, 406, 0, 0),
            (410, 404, 406, 0, 0), (411, 404, 406, 0, 0), (412, 404, 406, 0, 0),
            (413, 404, 407, 0, 0), (414, 404, 407, 0, 0), (416, 404, 407, 0, 0),
            (418, 404, 407, 0, 0), (420, 404, 407, 0, 0), (421, 404, 407, 0, 0),
            (423, 404, 407, 0, 0), (424, 404, 407, 0, 0), (426, 404, 407, 0, 0),
            (427, 404, 407, 0, 0), (429, 404, 408, 0, 0), (431, 404, 408, 0, 0),
            (433, 404, 408, 0, 0), (436, 404, 408, 0, 0), (439, 404, 409, 0, 0),
            (442, 404, 409, 0, 0), (446, 404, 410, 0, 0), (452, 403, 411, 0, 0),
            (459, 403, 412, 0, 0), (465, 402, 413, 0, 0), (472, 402, 415, 0, 0),
            (485, 401, 418, 0, 0), (498, 399, 423, 0, 0), (525, 397, 433, 0, 0),
            (577, 391, 457, 0, 0), (630, 387, 485, 0, 0), (735, 380, 601, 0, 0),
            (840, 373, 840, 0, 0),
        ],
    ])
    # Thirteen sides with squared radius ratio >= 1 + (8/3)^2.
    b=section_check(144,8,3,14,[
        [
            (0, 0, 135, 0, 0), (72, 42, 119, 72, 0), (108, 64, 111, 101, 0),
            (144, 73, 106, 0, 0), (216, 45, 100, 0, 0), (288, 1, 139, 0, 0),
            (360, 1, 235, 0, 0), (576, 1, 576, 0, 0),
        ],
        [
            (0, 0, 178, 0, 0), (72, 42, 166, 72, 0), (144, 87, 154, 130, 0),
            (162, 102, 152, 130, 0), (180, 120, 149, 130, 0), (189, 129, 148, 130, 0),
            (193, 133, 148, 115, 0), (198, 137, 148, 101, 0), (202, 139, 148, 86, 43),
            (207, 140, 149, 43, 43), (211, 140, 149, 0, 43), (216, 139, 151, 0, 43),
            (225, 136, 155, 0, 43), (234, 133, 160, 0, 43), (252, 125, 177, 0, 58),
            (288, 109, 233, 0, 72), (360, 87, 304, 0, 72), (576, 84, 576, 0, 0),
        ],
        [
            (0, 0, 209, 0, 0), (72, 43, 200, 72, 0), (144, 87, 192, 130, 0),
            (180, 127, 188, 130, 0), (198, 153, 187, 130, 0), (207, 165, 188, 130, 43),
            (216, 175, 189, 130, 43), (220, 178, 190, 130, 43), (225, 183, 190, 130, 43),
            (227, 185, 191, 115, 43), (229, 187, 192, 101, 43), (231, 188, 192, 115, 43),
            (232, 189, 193, 101, 43), (233, 190, 193, 86, 43), (234, 191, 194, 58, 43),
            (236, 191, 194, 86, 43), (237, 192, 195, 72, 43), (238, 192, 195, 72, 43),
            (239, 193, 196, 43, 43), (241, 193, 197, 43, 43), (243, 194, 198, 43, 58),
            (245, 194, 200, 43, 58), (247, 194, 201, 43, 58), (252, 194, 205, 0, 58),
            (261, 192, 214, 0, 72), (270, 190, 225, 0, 72), (288, 185, 258, 0, 115),
            (360, 164, 343, 0, 115), (576, 147, 576, 0, 0),
        ],
        [
            (0, 0, 234, 0, 0), (72, 44, 227, 72, 0), (144, 87, 220, 130, 0),
            (198, 163, 216, 130, 0), (216, 187, 216, 130, 43), (225, 196, 217, 130, 43),
            (234, 205, 219, 130, 58), (238, 209, 220, 130, 58), (243, 213, 222, 130, 58),
            (247, 217, 224, 115, 58), (249, 219, 225, 101, 58), (252, 221, 226, 101, 58),
            (254, 222, 227, 86, 58), (256, 223, 229, 72, 72), (258, 224, 230, 86, 58),
            (261, 225, 233, 72, 72), (265, 227, 236, 43, 72), (270, 228, 241, 43, 86),
            (279, 228, 252, 0, 86), (288, 227, 265, 0, 101), (324, 221, 316, 0, 130),
            (432, 205, 487, 0, 130), (576, 198, 576, 0, 0),
        ],
        [
            (0, 0, 256, 0, 0), (144, 87, 244, 130, 0), (180, 134, 241, 130, 0),
            (216, 195, 239, 130, 0), (234, 215, 240, 130, 43), (243, 224, 242, 130, 43),
            (252, 232, 245, 130, 58), (256, 236, 246, 115, 58), (261, 240, 249, 115, 72),
            (265, 244, 252, 86, 72), (267, 245, 253, 86, 72), (270, 247, 255, 72, 86),
            (274, 249, 258, 72, 86), (279, 251, 263, 58, 86), (288, 253, 274, 43, 101),
            (306, 254, 299, 0, 130), (360, 247, 364, 0, 130), (432, 239, 488, 0, 130),
            (576, 230, 576, 0, 0),
        ],
        [
            (0, 0, 277, 0, 0), (144, 88, 266, 130, 0), (216, 201, 260, 130, 0),
            (234, 222, 260, 130, 43), (252, 240, 262, 130, 58), (261, 249, 265, 130, 58),
            (265, 253, 266, 130, 58), (270, 258, 269, 115, 72), (274, 262, 271, 101, 72),
            (279, 265, 275, 86, 86), (283, 268, 278, 72, 86), (288, 270, 283, 86, 101),
            (297, 273, 292, 58, 101), (306, 276, 304, 43, 130), (324, 276, 324, 0, 130),
            (360, 272, 367, 0, 130), (432, 266, 488, 0, 130), (576, 256, 576, 0, 0),
        ],
        [
            (0, 0, 298, 0, 0), (144, 88, 287, 130, 0), (216, 206, 282, 130, 0),
            (252, 246, 280, 130, 43), (261, 256, 282, 130, 58), (270, 266, 284, 115, 58),
            (279, 275, 287, 101, 72), (283, 279, 290, 101, 86), (288, 283, 293, 86, 86),
            (292, 286, 296, 86, 101), (297, 289, 301, 72, 101), (306, 292, 310, 58, 115),
            (315, 294, 320, 58, 130), (324, 296, 330, 43, 130), (360, 294, 370, 0, 130),
            (432, 289, 488, 0, 130), (576, 278, 576, 0, 0),
        ],
    ])
    print("Central section covers",a,b,flush=True)


def marked_tables(p,L=10**11,sub=12):
    from bisect import bisect_right,bisect_left
    if p<160:
        raise ArithmeticError('angular relaxation')
    N=4*p
    costs,regular,half,data,storage=section_tables(p,8,3,keep=True)
    rays=[(u*(sub-i)+w*i,v*(sub-i)+x*i)
          for (u,v),(w,x) in zip(half,half[1:]) for i in range(sub)]
    rays.append((0,-p*sub))
    partial=[0]
    for (u,v),(w,x) in zip(rays,rays[1:]):
        z=v*w-u*x
        t=u*w+v*x
        S=u*u+v*v
        T=w*w+x*x
        P=3*t**3
        h=(P//t-z*z)*z*S*T+P*(u*v*T-w*x*S)
        partial.append(partial[-1]+L*h//(2*P*S*T))
    if any(v<w for w,v in zip(partial,partial[1:])):
        raise ArithmeticError('integral')
    Q=N*sub
    prefix=partial[::sub]
    extra=(115*L+8*p*p-1)//(8*p*p)
    penalty=(145*L+8*p*p-1)//(8*p*p)
    # rightmost possible earlier origin, relaxed by two angular cells
    stop=[]
    lo=0
    for j,(w,x,T) in enumerate(data):
        while lo<=j:
            u,v,_=data[lo]
            e=u*w+v*x
            g=v*w-u*x
            if j-lo<2*p and 20*g<19*e:
                break
            lo+=1
        stop.append(lo-1)
    coeff=[None]*(2*N+1)
    def shifted(j):
        if coeff[j] is not None:
            return coeff[j]
        w,x,T=data[j]
        mult=8*L if j<=N else -L
        out=[]
        for i in range(max(0,j-2*p),j+1):
            u,v,S=data[i]
            e=u*w+v*x
            g=v*w-u*x
            k=25*e-7*g
            if k<=0:
                continue
            z=k*u
            y=25*w*S
            E=k**4
            a=3*S*E
            h=25*mult*k*g*(z*z+z*y+y*y)
            b=S**3*25**4
            if i<N<j:
                d=25*v+7*u
                if d<=0:
                    raise ArithmeticError()
                a*=d
                h=h*d-225*L*E*u**3
                b*=d
            out.append((a,h,b))
        coeff[j]=out
        return out
    def advance(V,start,mode):
        # 0 ordinary, 1 long, 2 shifted
        B=[0]*(2*N+1)
        if mode==1:
            beg=bisect_left(stop,start)
        else:
            beg=start
        if mode==2:
            get=shifted
            error=penalty
        else:
            get=regular
            error=extra
        stack=[(beg,2*N,start,2*N)]
        while stack:
            lo,hi,beg,end=stack.pop()
            if lo>hi:
                continue
            j=(lo+hi)//2
            block=get(j)
            offset=j+1-len(block)
            r=max(beg,offset)
            t=min(end,stop[j] if mode==1 else j)
            if r>t:
                raise ArithmeticError('empty interval')
            imax=t
            P=0
            Q=1
            for i,(A,H,b) in enumerate(block[r-offset:t-offset+1],r):
                h=A*V[i]+H
                if h>0 and h*Q>=P*b:
                    imax=i
                    P=h
                    Q=b
            q=3*Q*data[j][2]**2
            B[j]=(P+q-1)//q+error
            stack.append((lo,j-1,beg,imax))
            stack.append((j+1,hi,imax,end))
        return B
    def limit(V):
        return bisect_right(partial,min(v+w for v,w in zip(V[N:],prefix)))
    cache={}
    def test(a,j,special):
        if not (0<=a<=N and j>=1):
            raise ArithmeticError()
        if a==0:
            return 0
        costs(a,0,max(1,j-special))
        if not special:
            return limit(storage[a,j])
        start=N-a
        leg=bisect_left(stop,start)
        k,Y,bounds=cache.get(a,(1,None,[0,0]))
        while k<j:
            k+=1
            if k==2:
                W=storage[a,1]
                Z=W
            else:
                W=advance(storage[a,k-2],start,1)
                Z=advance(Y,start,0)
            B=advance(W,leg,2)
            Y=list(map(max,B,Z,storage[a,k-1]))
            bounds.append(limit(Y))
        cache[a]=(k,Y,bounds)
        return bounds[j]
    def direction(a,b):
        u,v=half[a]
        w,x=rays[b]
        return (int(sub*a+b>Q),u*x+v*w,v*x-u*w)
    def leq(r,s):
        i,y,x=r
        j,v,u=s
        if i!=j:
            return i<j
        if not i and y==v==0:
            return x>=u
        return x*v>=y*u
    return test,direction,leq,Q,cache


def section_lifts():
    p=220
    N=4*p
    test,direction,leq,Q,_=marked_tables(p)
    tilts=[
        [
            0, 55, 110, 165, 220, 275, 330, 385, 440, 550, 660, 880,
        ],
        [
            0, 55, 110, 165, 220, 247, 275, 302, 316, 330, 343, 357, 371, 385, 412,
            440, 495, 550, 660, 880,
        ],
        [
            0, 110, 165, 220, 247, 275, 302, 316, 330, 343, 350, 357, 364, 371, 378,
            385, 391, 398, 405, 412, 419, 426, 440, 453, 467, 495, 550, 660, 880,
        ],
        [
            0, 110, 165, 220, 275, 302, 316, 330, 343, 357, 364, 371, 378, 381, 385,
            388, 391, 394, 398, 401, 403, 405, 408, 410, 412, 415, 417, 419, 422, 426,
            429, 433, 436, 440, 446, 453, 460, 467, 481, 495, 522, 550, 605, 770, 880,
        ],
        [
            0, 110, 165, 220, 275, 302, 316, 330, 343, 350, 357, 364, 371, 378, 385,
            391, 394, 398, 401, 405, 408, 410, 412, 415, 417, 419, 420, 422, 424, 426,
            427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441,
            442, 443, 444, 445, 446, 447, 449, 451, 453, 454, 456, 458, 460, 463, 467,
            470, 474, 477, 481, 488, 495, 508, 522, 550, 605, 660, 770, 880,
        ],
        [
            0, 110, 220, 275, 302, 330, 343, 357, 364, 371, 378, 385, 391, 394, 398,
            401, 405, 408, 412, 415, 417, 419, 422, 424, 426, 429, 431, 433, 436, 438,
            440, 441, 443, 444, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456,
            457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471,
            472, 473, 474, 475, 477, 479, 481, 482, 484, 486, 488, 491, 495, 498, 501,
            508, 515, 522, 536, 550, 577, 605, 660, 770, 880,
        ],
        [
            0, 110, 220, 275, 330, 357, 371, 385, 391, 398, 405, 412, 415, 419, 422,
            426, 429, 433, 436, 438, 440, 443, 446, 449, 451, 453, 456, 458, 460, 463,
            465, 467, 470, 472, 475, 477, 479, 481, 482, 484, 486, 488, 489, 491, 493,
            495, 496, 498, 501, 504, 506, 508, 511, 515, 518, 522, 529, 536, 543, 550,
            563, 577, 605, 660, 715, 770, 880,
        ],
        [
            0, 110, 275, 330, 357, 385, 398, 412, 419, 426, 433, 440, 446, 453, 456,
            460, 463, 467, 470, 474, 477, 481, 484, 488, 491, 495, 498, 501, 504, 508,
            511, 515, 518, 522, 525, 529, 532, 536, 543, 550, 556, 563, 577, 591, 605,
            632, 660, 715, 770, 880,
        ],
        [
            0, 110, 220, 330, 385, 412, 426, 440, 453, 467, 474, 481, 488, 495, 501,
            508, 515, 522, 529, 536, 543, 550, 556, 563, 577, 591, 605, 632, 660, 715,
            770, 880,
        ],
        [
            0, 220, 330, 385, 440, 467, 495, 508, 522, 536, 550, 563, 577, 591, 605,
            632, 660, 687, 715, 770, 825, 880,
        ],
        [
            0, 220, 330, 440, 495, 550, 577, 605, 660, 715, 770, 825, 880,
        ],
        [
            0, 220, 440, 550, 660, 770, 825, 880,
        ],
    ]
    if len(tilts)!=12:
        raise ArithmeticError('marked arc counts')
    count=0
    for m,steps in enumerate(tilts,2):
        reach=direction(0,0)
        for a in steps:
            b=test(a,m,True)
            y=test(N-a,14-m,False)
            if b+y>Q or not leq(direction(a,b),reach):
                raise ArithmeticError('marked angle gap')
            reach=direction(a,Q-y)
            count+=1
        if not leq(direction(N,Q),reach):
            raise ArithmeticError('marked arc not covered')
    print("Section lifts",count,flush=True)


def wide_solid():
    """Exact section integrals and chords in the upper bound for R/r."""
    from fractions import Fraction as Q
    from math import isqrt

    n = 4096
    M = 10**13
    h = Q(147,400)
    tilt = Q(9,200)
    g = tilt/(1-3*tilt)
    loss = 4*tilt*(g**2/3+g**3/6)
    # Round up the last admissible negative height for each transverse offset.
    end = []
    m = 0
    for j in range(n,-1,-1):
        while m < n:
            x = h*m/n
            if (j*(1+x))**2 > n*n*(1 if 2*m < n else 1-Q(m*m,n*n)):
                break
            m += 1
        end.append(h*m/n)
    end.reverse()

    def margin(i):
        y = Q(i,n)
        t = end[min(abs(i),abs(i+1))]
        z = tilt*y
        c = max(Q(0),z/(1-z))
        def G(s):
            return s*s/2+2*s**3/3+s**4/4-z*((1+s)**4-1)/4
        low = Q(1,12) + z/4 - loss - G(t) + G(c)
        return low*(2*n-2*i-1)/(n*n)

    total = 0
    for i in range(n-1,-n-1,-1):
        total += margin(i)*M//1
        if i<=0 and total<=0:
            raise ArithmeticError(("solid path",i,total))

    n = 2048
    c = Q(683,2000)
    lam = Q(7,200)
    t = lam/(1-3*lam)
    loss = 36*lam*t*t+8*(1+t)*lam*t*t/6
    D = c*c/2+2*c**3/3+c**4/4-Q(1,12)
    G = (D+loss)/(lam*Q(4,3)**4/4)
    total = 0
    for i in range(n):
        z = Q(i,n)
        w = min((1-z/4)/(1-z),Q(isqrt(M*M*(n+i)//(n-i)),M))
        bound = 4*(w-1)**2/(9*(1+G)*(2*w-1+G))
        total += z*(1-z-1/Q(n))**2*bound*M//n
    if total<=D*M:
        raise ArithmeticError("polar path")

    sa,ca = Q(132,493),Q(475,493)
    omega = Q(143,100)
    coslo = 1-omega**2/2+omega**4/24-omega**6/720
    if not (sa*sa+ca*ca==1 and ca/2-sa>Q(21,100)
            and coslo*Q(43,2)*h*ca > 1):
        raise ArithmeticError("contact angles")

    def reach(j):
        a = omega**2/(2*j)
        return (1+a+a**2/2)/3

    for f,R in [(0,Q(114,5)),(28,Q(45,2)),(18,Q(22)),(13,Q(43,2))]:
        X = R*h
        Y = c
        if f:
            y = reach(f)
            d = X*ca*y
            if not (d < 3 and (d**2/9-y*y)>4*(3-d)**2):
                raise ArithmeticError(("terminal segment",f))
            Y = reach(f-1)
        d = X*ca*Y
        a = d/(1+d)
        b = 4*a/3
        k = 2*X*sa/(R+9)
        if not (0<b<1 and 0<k<1 and 8-12*a+(1-k)*b**3<0):
            raise ArithmeticError(("chord projection",f))
        print("Strict radius ratio upper bound",R,"at face budget", f or "unlimited")


# Inherited lower certificate
# Incorporated from PR #298245 at 0f44dd6509b6271673bcdafa22bd6456d3c34f64, Apache-2.0.
# This version retains the twelve-label argument and Reshetov witness,
# accelerates sector and dual replay, and omits optional prior checks.
# New: four long-branch profiles and peak_check exclude tree 8951.
# Adds a lower certificate for the sharp section with thirteen prescribed normal directions.
# Other additions start at "Further results for thirteen faces" below.
# Earlier adaptation notices follow.
# Modified from PR #298088 (f71bc70a8daca94fc01ad74d2b3b63fb929b169b).
# Add ancestor radius tests and joined_paths for thirteen labels.
# Local modification of rongou PR #296906 (68c9e0b583e04075f1e8e98725dd719457bdf815),
# Apache-2.0. Retain the inherited checks. Add angular_history, probe, further
# and refine for extra exact tests of marked paths on thirteen labels.
"""Homogeneous monostable polyhedra. See README.md for proofs.

Adapted from PR #287308, commit 226a54c50e389d6e18e93dc790a9f2e14a65a8b4,
in lefttosolve2/open-math-agents under Apache-2.0. This revision keeps the
unrestricted lower verification and changes the Reshetov check. It
adds thirteen-label crossing profiles, a separate last test of their
unresolved boxes, coupled_routes, and a 257-face quarter-turn witness.
Uses shared face clipping and omits unrelated checks and timings.

Earlier adaptation notice from PR #287308 follows.

The twelve-label verification, including numerical choices, is adapted from
Gavin Lewis, PR #273321, commit 830c0d1f52b862ca7a6e2f8fbe07cece83f9a9d5
in open-math-agents, under Apache-2.0. Changes here specialize arithmetic and
caches, use shared exclusions on twelve and thirteen labels, retain only the
necessary numerical records, extend record 20 for additional siblings
and replace the fourteen-face check. New computations are described separately.
"""

# Adapted from Gavin Lewis, PR 273321 at 830c0d1f, Apache-2.0.
# Modified for lower exclusions only, capping decompression memory.
from functools import lru_cache, cache
from math import acos, cos, isqrt
import base64, lzma
from fractions import Fraction

import json

def unpack18(data):
    # Only compressed data is stored. The proof checks use the decoded integers.
    return lzma.decompress(base64.b85decode(''.join(data.split())),memlimit=67200000)


S = 2**24
P = 4096

@cache
def point(i):
  # Half-angle parametrization of the upper semicircle.
  a = i if i <= P else 2*P-i
  return ((P*P-a*a)*(1 if i <= P else-1),2*P*a, P*P+a*a)

@cache
def cheb(k):
  # T and derivative as tuples of polynomial coefficients.
  f, g = [1], [0,1]
  for i in range(1, k):
    f, g = (
      g,
      [-f[0]]+[2*g[j-1]-(f[j] if j < len(f) else 0) for j in range(1, len(g)+1)],
    )
  return g, [j*y for j, y in enumerate(g) if j > 0]

@cache
def line(k, j):
  if k == 1:
    return (0, S)
  w = Fraction(j,1024)
  f, g = cheb(k)
  # cos(pi/k) < w <= 1, checked using the signs of derivative polynomials.
  if not (
    2 <= k <= 10
    and w <= 1
    and all(sum(v*w**i for i, v in enumerate(cheb(h)[1])) > 0 for h in range(2, k+1))
  ):
    raise ArithmeticError("invalid tangency")
  a = sum(v*w**i for i, v in enumerate(f))
  b = sum(v*w**i for i, v in enumerate(g))
  y = k*w**(k-1)/b
  x = w**k-a*y
  return int(x*S)+2, int(y*S)

def tangent(k, f, r):
  if k == 1:
    return 0, S
  if f < -r: f = -r
  if f > r: f = r
  index = int(1024*cos(acos(f/r)/k)+0.5)
  minimum = (0,0,1,513,725,829,887,923,947,963,974)[k]
  return line(k,minimum if index < minimum else index)

def low(L, z, x):
  (a, b, c), (d, e, f) = L
  if L[0] != L[1] and z*b >= x*a and z*e <= x*d:
    return-isqrt(z*z+x*x)-1
  first = (z*a+x*b)//c
  second = (z*d+x*e)//f
  return first if first < second else second

def high(L, z, x):
  (a,b,c),(d,e,f) = L
  if L[0] != L[1] and z*b <= x*a and z*e >= x*d:
    return isqrt(z*z+x*x)+1
  first = (-z*a-x*b)//c
  second = (-z*d-x*e)//f
  return-first if first < second else-second

class Arm:
  def __init__(self, angles, q, n, mult=1, extra=0):
    self.mult = mult
    self.extra = extra
    self.t, self.d = angles
    self.q = q
    self.n = n
    self.delta = (point(0), self.d[1])
    self.co = high(self.t, S,0)+high(self.d, S,0)
    self.cm = low(self.d, S,0)
    self.dm = high(self.d, S,0)

  @lru_cache(maxsize=130000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    low1 = (z+low(self.delta, f, -isqrt(r*r-f*f)-1))//2
    low2 = 0
    if f > 0:
      lo = min((c*S//u+self.cm)*((c*z+s*a)//u) for c, s, u in self.t)
      low2 = max(0, lo//(2*S))
    if not full:
      return low1, low2
    hi1 = (z+high(self.delta, g, isqrt(r*r-g*g)+1)+1)//2

    def top(k):
      if k == 1 and g <= 0:
        return 0
      A, B = tangent(k, (f+g)//2, r)
      # S r T_k((v.b)/r) <= A r + B (v.b).
      # AM-GM, with a freely chosen multiplier beta > 0.
      v = max(0, A*r+B*g)
      u = self.co*v//(2*S*S)+1
      beta = max(1, v*S//max(1, self.co))
      l = max(0, high(self.t, z*B+beta, b*B)+beta*self.dm//S+1+A*r)
      return min(u, l*l//(8*beta*S)+1)

    U = top(self.n-1)
    V = top(self.n-2) if self.n >= 3 else-r
    if self.mult == 0:
      W = top(self.n-3) if self.n > 3 else-r
    elif self.mult == 1:
      W = V
    elif self.mult == 2:
      W = V
      V = U
    else:
      V = W = U
    return low1, low2, hi1, U, V, W

@cache
def free_suffix(n, z, r):
  if n < 1:
    return-r
  A, B = tangent(n+1, z, r)
  return (A*r+B*z)//S+1

@cache
def rays(n, tilt, d):
  # positive and negative coordinate heights h=±H.
  out = []
  for i in range(-n, n+1):
    H = (n-abs(i))*S
    x = S*i
    z = H-tilt*i*(S//16)
    y = z*d//16
    out.append((z, x, y, isqrt(x*x+y*y+z*z)+1, H))
  return tuple(out)

@lru_cache(maxsize=60000)
def value(u, v, a, b):
  C = u*b
  D = v*a
  den = a*b
  return ((C*(C+D)+D*D)<<96)//(den*den*den)

@cache
def fan_table(n):
  # All determinants of the integer rays in one test fan.
  T = [n-abs(i-n) for i in range(2*n+1)]
  K = [i-n for i in range(len(T))]
  table = [[T[i]*K[j]-K[i]*T[j] for j in range(len(T))] for i in range(len(T))]
  return table, [u*S for u in T]

def improve(H,E,n,base,stop):
  # Same two half-fans as the endpoint interpolation in the earlier verifier.
  # Accumulate nonnegative contributions from distant cells first.
  ii=[i for i in range(2*n+1) if E[i]<H[i]]
  if len(ii)<=1:return 0
  l,r=ii[0],ii[-1]
  L,R=max(0,l-1),min(2*n,r+1)
  mid=(l+r)//2
  C,A=fan_table(n)
  best=stop
  for i in (mid,*range(mid-1,l-1,-1),*range(mid+1,r+1)):
    loss=0
    for sgn in ((1,-1)if 2*i<L+R else (-1,1)):
      if sgn==1:
        if R-i<2:continue
        point,inc,h=R,-1,i+1
      else:
        if i-L<2:continue
        point,inc,h=L,1,i-1
      c=C[i]
      a=H[i]*sgn;b=H[h]*sgn
      prev=None
      diff=False
      for j in range(point,i,inc):
        cur=H[j]
        if E[j]<cur:
          t=(a*C[j][h]+b*c[j]+n-1)//n
          if t<cur:cur=E[j]if t<E[j]else t
        change=cur!=H[j]
        if prev is not None and (diff or change):
          z=value(A[j-inc],A[j],prev,cur)-base[j if inc<0 else j-1]-1
          if z>0:
            loss+=z
            if loss>=best:break
        diff=change;prev=cur
      if loss>=best:break
    if loss<best:
      if loss==0:return 0
      best=loss
  return best


@lru_cache(maxsize=8192)
def arm(t, d, q, n, m, e):
  return Arm((t, d), q, n, m, e)

@cache
def double(i):
  c, s, r = point(i)
  return c*c-s*s,2*c*s, r*r

DIR = [(x, y) for x in (0,2, -2,4, -4,8, -8,16, -16,32, -32) for y in (0, -2, -6, -16, -40)]
SECT = [
  (0,0,0,12),
  (1,7,1,12),
  (-1, -7,1,12),
  (0,0,2,12),
  (0,0,1,12),
  (1,4,1,12),
  (-1, -4,1,12),
  (0,3,0,12),
  (0, -3,0,12),
  (0,3,1,12),
  (0, -3,1,12),
  (0,0,3,12),
  (1,2,1,12),
  (-1, -2,1,12),
  (0, -1,3,12),
  (0,1,3,12),
  (0,0,4,20),
  (0, -2,4,20),
  (0,2,4,20),
  (0,0,2,20),
  (0, -2,2,20),
  (0,2,2,20),
  (1,9,1,20),
  (-1, -9,1,20),
]
BOX = ((0,2*P),)*4+((0, P),)

class Third:
  def __init__(self, t, d, q, n, m, e):
    self.t = t
    self.radius = d
    self.q = q
    self.n = n
    self.extra = e
    self.mult = m

  @lru_cache(maxsize=80000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    lo = max(0, f*self.radius[0]//S)
    if not full:
      return 0, lo

    def top(k):
      if k == 1 and g <= 0:
        return 0
      A, B = tangent(k, (f+g)//2, r)
      return self.radius[1]*max(0, A*r+B*g)//(S*S)+1

    U = top(self.n-2)
    V = top(self.n-3)
    W = top(self.n-4) if self.n > 4 else-r
    if self.mult > 0:
      W = V
    if self.mult > 1:
      V = U
    if self.mult > 2:
      W = U
    return 0, lo,0, U, V, W

@lru_cache(maxsize=8192)
def third(t, d, q, n, m, e):
  return Third(t, d, q, n, m, e)

def skip(m, b):
  n, o, p, r, e, shared = m
  if shared:
    raise ArithmeticError("unexpected descriptor")
  return (
    (n == o and p == r and b[0][0] > b[1][1])
    or b[0][0]+b[2][0] >= 2*P
    or b[1][0]+b[3][0] >= 2*P
  )

def children(b, i):
  lo, hi = b[i]
  mid = (lo+hi)//2
  if mid == lo:
    raise ValueError("empty split")
  return [b[:i]+((x, y),)+b[i+1 :] for x, y in ((lo, mid), (mid, hi))]

@cache
def suffix11(n, z, r):
  if n >= 0:
    return free_suffix(n, z, r)
  return max(
    0,
    free_suffix(-1-n, z, r),
    max(z, (3*z+1)//2)+2*(isqrt(r*r-z*z)+1),
  )

def support11(A, B, kind, suffix=suffix11):
  for x, y in kind:
    z = -S
    x *= S//8
    y *= S//8
    r = isqrt(z*z+x*x+y*y)+1
    F = A.bounds(z, x, y, r, True)
    G = B.bounds(z, -x, y, r, True)
    h = sorted(F[2:]+G[2:]+(suffix(A.extra, z, r),)*3)[-8:]
    l = max(S, -F[2], -G[2])
    if 6*(h[7]+h[6])+3*h[5] < 5*l:
      return True
  return False

# Both signs of each sector ray share an angular calculation.
# Each output row holds the two lower bounds on the positive side,
# the corresponding two on the negative side and three upper bounds
# on that side. The third-largest bound is not used by a section test.
@lru_cache(maxsize=5000)
def paired(A,n,tilt,d,sign):
  fan=rays(n,tilt,d)
  result=[]
  if type(A) is Arm:
    t,q=A.t,A.q
    cm,dm,co=A.cm,A.dm,A.co
    dn=A.n
    two=2*S
    (c,s,u),(h,o,v)=t
    dc=c*S//u+cm
    dh=h*S//v+cm
    def top(k):
      if k==1 and g<=0:return 0
      T,B=tangent(k,(f+g)//2,r)
      a=T*r
      e=max(0,a+B*g)
      u0=co*e//(2*S*S)+1
      beta=max(1,e*S//max(1,co))
      m=max(0,high(t,z*B+beta,b*B)+beta*dm//S+1+a)
      return min(u0,m*m//(8*beta*S)+1)
    for h0,x0,y0,r,_ in fan:
      z,x,y=-h0,sign*x0,-y0
      a=low(q,x,y)
      b=high(q,x,y)
      f=max(-r,low(t,z,a))
      g=min(r,high(t,z,b))
      neg=(z+low(A.delta,f,-isqrt(r*r-f*f)-1))//2
      upper=(z+high(A.delta,g,isqrt(r*r-g*g)+1)+1)//2
      pos2=neg2=0
      if f>0:neg2=max(0,min(dc*((c*z+s*a)//u),dh*((h*z+o*a)//v))//two)
      if g<0:pos2=max(0,min(dc*((-c*z-s*b)//u),dh*((-h*z-o*b)//v))//two)
      U=top(dn-1)
      V=U if A.mult>=2 else top(dn-2) if dn>=3 else -r
      result.append((-upper,pos2,neg,neg2,upper,U,V))
  elif type(A) is Third:
    t,q=A.t,A.q
    l,m=A.radius
    dn=A.n
    for h0,x0,y0,r,_ in fan:
      z,x,y=-h0,sign*x0,-y0
      f=max(-r,low(t,z,low(q,x,y)))
      g=min(r,high(t,z,high(q,x,y)))
      mid=(f+g)//2
      c,b=tangent(dn-2,mid,r)
      U=m*max(0,c*r+b*g)//(S*S)+1
      if A.mult>1:V=U
      else:
        c,b=tangent(dn-3,mid,r)
        V=m*max(0,c*r+b*g)//(S*S)+1
      result.append((0,max(0,-g*l//S),0,max(0,f*l//S),0,U,V))
  else:
    for z,x,y,r,_ in fan:
      lo=A.bounds(z,-sign*x,y,r)
      hi=A.bounds(-z,sign*x,-y,r,True)
      result.append(lo+hi[:5])
  return result

@cache
def fan_support(n,tilt,d,suffix,extra):
  return [(z,-z//3,h,max(1,-z,suffix(extra,-z,r))) for z,x,y,r,h in rays(n,tilt,d)]

def test11(A,B,d,n=12,tilt=0,suffix=suffix11):
  H,F,G=[],[],[]
  prev=None
  u=p=0
  for P,Q,(z,minus,h,bg) in zip(paired(A,n,tilt,d,-1),paired(B,n,tilt,d,1),fan_support(n,tilt,d,suffix,A.extra)):
    L=(z,P[0],P[1],Q[0],Q[1],minus,P[2]//3,P[3]//3,Q[2]//3,Q[3]//3)
    if prev:
      v=None
      front=back=0
      for a,b in zip(prev,L):
        if a>0 and b>0 and (a>front or b>back):
          w=value(u,h,a,b)+1
          if v is None or w<v:
            v,front,back=w,a,b
      if v is None:return False
      p+=v
    prev=L
    u=h
    R=max(bg,P[4],P[6],Q[4],Q[6])
    X=R if R>P[5] else P[5]
    Y=R if R>Q[5] else Q[5]
    F.append(X)
    G.append(Y)
    H.append(X if X>Y else Y)
  _,height=fan_table(n)
  base=[value(height[i],height[i+1],H[i],H[i+1]) for i in range(2*n)]
  v=sum(base)
  if v>8*p:return True
  if v<6*p:return False
  v+=improve(H,F,n,base,8*p-v+1)
  return v>8*p or v+improve(H,G,n,base,8*p-v+1)>8*p

DIR11 = DIR.copy()
SECT11 = SECT.copy()
SECT11.extend([(s, k*s, d,12) for s in (-1,1) for d in [3,1] for k in [3,5,1]])
DIR11.extend([(x, y) for x in (-1,0,1, -2,2, -3,3) for y in (-1, -2, -3, -4, -5,0) if (x, y) not in DIR11])
SECT11.extend([(s, k*s, d,20) for s in (-1,1) for d in [3,1] for k in [3,5,2]])
SECT11.extend([(0, k,3,20) for k in [-1,1]])

def decision(data, b, weights=(20,20,10,10,14)):
  # In regular subdivisions zero always bisects the weighted widest interval.
  return next(data) or max(range(5), key=lambda i: weights[i]*(b[i][1]-b[i][0]))

class Residual11:
  def __init__(self, n):
    self.n = n

  def bounds(self, z, x, y, r, full=False):
    if not full:
      return 0,0
    v = free_suffix(self.n, z, r)
    return 0,0,0, v, v, v

def replay_single11(code, data):
  m, j, k, e, cut = code
  B = Residual11(j)

  def rec(b, low_angle):
    t = (point(b[0][0]), point(b[0][1]))
    d, D = b[2]
    if low_angle:
      l = d*S//(2*P)
      u = min(D*S//(2*P), free_suffix(2, high(t, S,0), S))
      if b[0][0] > cut:
        c, s, r = point(cut)
        u = min(u, (high(t, c*S, s*S)+r-1)//r)
      if l > u:
        return
      A = third(t, (l, u), (point(0),)*2, m, k, e)
    else:
      if b[0][0]+d >= 2*P:
        return
      A = arm(t, (point(d), point(D)), (point(0),)*2, m, k, e)
    x = next(data)
    if x < 5:
      for ch in children(b, x):
        rec(ch, low_angle)
    else:
      x -= 5
      if x < len(DIR11):
        ok = support11(A, B, [DIR11[x]])
      else:
        _, tilt, _, n = SECT11[x-len(DIR11)]
        ok = test11(A, B,0, n, tilt)
      if not ok:
        raise ArithmeticError("failed single-anchor bound")

  rec(((cut,2*P),)+BOX[1:], False)
  if m == 6 and cut:
    rec(BOX, True)
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def verify11():
  if 6*free_suffix(6, -S, S) > 3*S:
    raise ArithmeticError("invalid axial limit")
  if free_suffix(6, -S, isqrt(2*S*S)+1) > S:
    raise ArithmeticError("invalid transverse limit")
  if (3*free_suffix(6, -3*S,5*S))**2 > 5*(5*S)**2:
    raise ArithmeticError("invalid norm limit")
  if set(SINGLE11) != {
    (6,3,3, -4,768),
    (8,2,3,2,2048),
  }:
    raise ArithmeticError("missing one-anchor proof")
  for m, data in SINGLE11.items():
    replay_single11(m, iter(chunks[data]))

SINGLE11 = {
  (6,3,3, -4,768): 2,
  (8,2,3,2,2048): 3,
}

@cache
def suffixX(n, z, r):
  if n == -7:  # Record 25 also allows leaves at depth three beside the anchor.
    return max(free_suffix(2,z,r),radius12(2,3,768,z,r))
  if n >= 0:
    return free_suffix(n, z, r)
  g = isqrt(r*r-z*z)+1
  if n == -2:
    return (max(100*z,145*z)+120*g+99)//100
  if n == -6:
    d = max(100*z,130*z)+83*g
    return (max(0,1000*d,65*(1184*r+1000*z+632*g))+99999)//100000
  raise ArithmeticError("bad support")

@cache
def limit12(b, cut, k):
  i, h = b[0]
  t = (point(i), point(h))
  u = min(S*b[2][1]//(2*P), free_suffix(k-1, high(t, S,0), S))
  if i > cut:
    c, s, r = point(cut)
    v = (high(t, c*S, s*S)+r-1)//r
    if high(t, S,0) <= low((double(cut),)*2, S,0):
      v = v*free_suffix(k-2, c*S//r+1, S)//S+1
    u = min(u, v)
  return u

def drop12(m, b, prev, k):
  if not prev:
    return skip(m, b)
  return b[1][0]+b[3][0] >= 2*P or limit12(b, prev, k) < S*b[2][0]//(2*P)

def check12(m, b, idx, prev, k):
  m, j, first, second, e, shared = m
  t, u, r, s, q = [(point(i), point(l)) for i, l in b]
  i, l = b[-1]
  first_arm = third if prev else arm
  if prev:
    r = (S*b[2][0]//(2*P), limit12(b, prev, k))
    m = m-k+3
  if 0 <= idx < len(DIR11):
    A = first_arm(t, r, q, m, first, e)
    B = arm(u, s, q, j, second, e)
    return support11(A, B, [DIR11[idx]], suffix=suffixX)
  ref, tilt, which, n = SECT11[idx-len(DIR11)]
  d = (8*(i+l)+P//2)//P
  dd = [d,0, d+d//2,2, d+1][which]
  if ref:
    zero = (point(0), point(0))
    opp = (double(i), double(l))
    A = first_arm(t, r, zero if ref > 0 else opp, m, first, e)
    B = arm(u, s, opp if ref > 0 else zero, j, second, e)
  else:
    A = first_arm(t, r, q, m, first, e)
    B = arm(u, s, q, j, second, e)
  return test11(A, B, dd, n=n, tilt=tilt, suffix=suffixX)

def replay12(m, start, prev, k, data):
  def rec(b):
    if drop12(m, b, prev, k):
      return
    x = decision(data, b)
    if x < 5:
      for child in children(b, x):
        rec(child)
    elif not check12(m, b, x-5, prev, k):
      # Refine the first polar angle once where the stronger record needs it.
      if m[4] != -7 or not all(check12(m,c,x-5,prev,k) for c in children(b,0)):
        raise ArithmeticError("unproved branch")

  rec(((start,2*P),)+BOX[1:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

@cache
def radius12(k, d, w, z, r):
  if k == 0:
    return free_suffix(d, z, r)
  f = min(r, high((point(0), point(w)), z, isqrt(r*r-z*z)+1))
  if d == k:
    return max(0, f)
  return min(free_suffix(d, z, r), free_suffix(d-k, f, r))

class Gap12:
  def __init__(self, key):
    self.key = key

  def bounds(self, z, x, y, r, full=False):
    if not full:
      return 0,0
    q = []
    for k, d, w, s in self.key:
      q.extend([radius12(k, d, w, z, r)]*s)
      if s < 3:
        q.extend([radius12(k, d-1, w, z, r)]*(3-s))
    return (0,0,0)+tuple(sorted(q, reverse=True)[:3])

def replay_gap12(spec, data):
  m, k, mult, start, end, res, extra = spec
  if extra in (-7,-8):
    B = Gap8(res,extra)
    extra = 0
  else:
    B = Gap12(res)

  def rec(b):
    t = tuple(point(i) for i in b[0])
    r, R = b[2]
    if k == 2:
      if b[0][0]+r >= 2*P:
        return
      A = arm(t, (point(r), point(R)), (point(0),)*2, m, mult, extra)
    else:
      l = S*r//(2*P)
      u = min(S*R//(2*P), high(t, S,0)) if k == 1 else limit12(b, end, k)
      if u < l:
        return
      A = third(t, (l, u), (point(0),)*2, m-k+3, mult, extra)
    x = next(data)
    if x < 5:
      for p in children(b, x):
        rec(p)
      return
    x -= 5
    if x < len(DIR11):
      ok = support11(A, B, [DIR11[x]], suffix=suffixX)
    else:
      _, tilt, _, n = SECT11[x-len(DIR11)]
      ok = test11(A, B,0, n, tilt, suffix=suffixX)
    if not ok:
      raise ArithmeticError("failed path test")

  rec(((start,2*P),)+BOX[1:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def facts12():
  def require(t):
    if not t:
      raise ArithmeticError("insufficient projection bound")

  def opposite(h, i, n):
    c, s, r = point(i)
    require(300*free_suffix(h, -c*S, r*S) <= n*S*r)

  def axial(h):
    return Fraction(free_suffix(h, -S, S), S)

  def ratios(i, sec, tan):
    c, s, r = point(i)
    require(c > 0 and r*1000 <= sec*c and s*1000 <= tan*c)

  opposite(5,1088,166)
  opposite(6,1472,194)
  opposite(6,1184,185)
  opposite(4,768,134)
  ratios(1088,1153,580)
  ratios(1472,1297,826)
  ratios(1184,1184,632)
  ratios(768,1073,390)
  require(3*axial(5) <= Fraction(127,100) and 3*axial(6) <= Fraction(145,100))
  require(12*axial(4)+3*axial(3) < 5)
  require(3*(2*axial(6)+2*axial(5)+axial(4)) <= 5*Fraction(130,100))
  require(3*(2*axial(5)+2*axial(4)+axial(3)) <= 5*Fraction(108,100))

def read12(encoded):
  return iter(chunks[encoded])

def verify12():
  facts12()
  for spec, data in GAP12.items():
    replay_gap12(spec, read12(data))
  for spec, data in PAIR12.items():
    m, start, prev = spec
    replay12(m, start, prev,3 if prev else 2, read12(data))

GAP12 = {
  (7,1,3,1472,0, ((0,1,0,3),),0): 9,
  (7,1,0,1184,0, ((0,1,0,3),),0): 10,
  (7,2,0,896,0, ((0,2,0,3),),0): 12,
  (7,2,3,1088,0, ((0,3,0,1),),0): 13,
  (7,2,0,1088,0, ((0,3,0,2),),0): 14,
  (7,3,0,768,1088, ((0,3,0,2),),0): 15,
  (7,3,0,768,896, ((2,4,896,2), (0,2,0,3)),0): 16,
  (7,3,3,768,1088, ((0,3,0,1), (2,3,1088,3)),0): 17,
  (7,4,3,0,768, ((0,3,0,3), (2,4,1088,3), (3,5,768,3)),0): 18,
  (6,2,0,640,0, ((0,3,0,1),), -6): 19,
  (6,3,0,0,640, ((0,3,0,1), (2,3,640,3)), -6): 20,
}

PAIR12 = {
  ((6,4,1,3,2,0),0,0): 23,
  ((6,4,3,3,2,0),768,0): 24,
  ((6,4,3,3, -7,0),0,768): 25,
  ((6,4,0,0, -2,0),0,0): 27,
}

class ReducedArm:
  def __init__(self, t, d, q, m, k, e):
    self.t = t
    self.d = d
    self.q = q
    self.extra = e
    self.m = m
    self.k = k

  @lru_cache(maxsize=50000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    c, s, v = point(944)
    C, D = self.d
    L = 0
    if f > 0:
      h = min((c*u+s*w)*(z*u+a*w)//(n*n) for u, w, n in self.t)
      L = max(0, h*C*(v+c)//(2*v*v*S))
    if not full:
      return 0, L
    M = high(self.t, c*S, s*S)//v+1

    def upper(k):
      A, B = tangent(k, (f+g)//2, r)
      V = max(0, A*r+B*g)
      beta = max(1, V*S//max(M,1))
      X = max(
        0,
        A*r+high(self.t, v*z*B+beta*c, v*b*B+beta*s)//v+1,
      )
      j = min(M*V//S+1, X*X//(4*beta)+1)
      return D*(v+c)*j//(2*v*S*S)+1

    return 0, L,0, upper(self.m-2), upper(self.m-3), upper(self.m-4)

@lru_cache(maxsize=1024)
def reduced(t, d, q, m, k, e):
  return ReducedArm(t, d, q, m, k, e)

def skip74(b, beta):
  if not beta:
    return drop12((7,4,0,0,2,0), b,944,3)
  a = point(b[0][0])
  c, s, v = point(944)
  return b[1][0]+b[3][0] >= 2*P or a[0]*c+a[1]*s <= 0

SECT74 = SECT11+[(0, t,0,25) for t in range(-1,6)]

def check74(b, idx, beta):
  t, u, r, s, q = [(point(i), point(l)) for i, l in b]
  i, l = b[-1]
  left = reduced if beta else third
  r = (S*b[2][0]//(2*P), S*b[2][1]//(2*P) if beta else limit12(b,944,3))
  if 0 <= idx < len(DIR11):
    return support11(left(t, r, q,7,0,2), arm(u, s, q,4,0,2), [DIR11[idx]], suffix=suffixX)
  ref, tilt, which, n = SECT74[idx-len(DIR11)]
  d = (8*(i+l)+P//2)//P
  dd = [d,0, d+d//2,2, d+1][which]
  zero = (point(0), point(0))
  opp = (double(i), double(l))
  A = left(t, r, q if not ref else zero if ref > 0 else opp,7,0,2)
  B = arm(u, s, q if not ref else opp if ref > 0 else zero,4,0,2)
  return test11(A, B, dd, n=n, tilt=tilt, suffix=suffixX)

def replay74(data):
  c, s, v = point(944)
  l, r, n = point(1664)
  if min(l, c*P-s*944) <= 0 or l*l*v*v*(P*P+944**2) > n*n*(c*P-s*944)**2:
    raise ArithmeticError("angle threshold")

  def rec(b, beta):
    if skip74(b, beta):
      return
    x = decision(data, b, (18,18,30,13,8))
    if x < 5:
      for child in children(b, x):
        rec(child, beta)
    elif not check74(b, x-5, beta):
      raise ArithmeticError("unproved 7+4 branch")

  rec(((0,1664),)+BOX[1:], False)
  rec(((1664,2*P),)+BOX[1:], True)
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def replay47(data):
  spec = (4,7,0,0,2,0)

  def rec(b):
    if drop12(spec, b,580,3):
      return
    x = decision(data, b)
    if x < 5:
      for child in children(b, x):
        rec(child)
    elif not check12(spec, b, x-5,580,3):
      raise ArithmeticError("unproved 4+7 branch")

  rec((BOX[0], (944,2*P))+BOX[2:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def verify_cut12():
  replay12((6,5,0,0,2,0),0,672,3, read12(LOW12[65]))
  replay12((5,6,0,0,2,0),0,672,3, read12(LOW12[56]))
  replay47(read12(LOW12[47]))
  replay74(read12(LOW12[74]))

LOW12 = {
  65: 32,
  56: 33,
  47: 34,
  74: 35,
}

class Gap8(Gap12):
  def __init__(self, res, code):
    super().__init__(res)
    self.coeff = {-7: (148,125), -8: (160,150)}[code]

  def bounds(self, z, x, y, r, full=False):
    if not full:
      return 0,0
    h, k = self.coeff
    g = isqrt(r*r-z*z)+1
    D = max(0, max(100*z, h*z)+k*g)//100+1
    q = super().bounds(z, x, y, r, True)
    return (0,0,0)+tuple(sorted(q[3:]+(D,)*3, reverse=True)[:3])

def region8():
  return ((700,2*P), (1610,2*P))+BOX[2:]

def zone8(b):
  a, u, d, v, q = (x[1] for x in b)
  return (
    b[1][0] >= (1740 if q > 500 else 1610)
    and q <= 864
    and max(a, u) <= 3584
    and max(d, v) <= 1408
    and a+d <= 4320
    and u+v <= (4140 if q >= 640 else 4224)
  )

# Third anchor of the long arm, after a small second angle.
def outer8(z, r):
  c, s, v = point(1610)
  return z <= 0 or z*z*v*v*(P*P+1610**2) <= r*r*(P*c-1610*s)**2

@cache
def size8(a):
  u, w, n = a
  c, s, v = point(1610)
  if outer8(u, n):
    h = max(0, (v+c)*(c*u+s*w)*S//(2*v*v*n))
    return h, h+1
  j = int(S*cos(acos(u/n)/3))
  while (4*j*j*j-3*j*S*S)*n > u*S**3:
    j -= 1
  if 2*j < S:
    raise ArithmeticError("third angle")
  return j**3//(S*S), free_suffix(2, (u*S+n-1)//n, S)

@lru_cache(maxsize=50000)
def cap8(t, z, b, r, L):
  c, s, v = point(1610)
  u, w, n = t
  value = r
  for f in (1,2,3,5,8,16):
    g = f*r//2
    Z = z+(g*u+n-1)//n
    X2 = r*r-z*z+(g*g*w*w+2*g*w*b*n+n*n-1)//(n*n)
    U = isqrt(Z*Z+X2)+1
    if outer8(Z, U):
      h = max(0, (v+c)*(Z*c+(isqrt(U*U-Z*Z)+1)*s)//(2*v*v)+1)
    else:
      h = free_suffix(2, Z, U)
    value = min(value, h-g*L//S)
  return value

class Anchor8:
  def __init__(self, t, d, q):
    self.t, self.d, self.q = t, d, q
    self.extra = 1
    u, w, n = t[0]
    c, s, v = point(1610)
    self.M = size8(t[0])[1]
    self.minrad = d[0]*size8(t[1])[0]//S
    self.L = (
      d[0]*(v+c)*(c*u+s*w)//(2*v*v*n) if u*v < c*n and 20*d[0] > 13*S else 0
    )
    if outer8(u, n):
      # Numerator of the upper radial function, scaled by 2v².
      self.line = (0, (v+c)*c, (v+c)*s,2*v*v)
    else:
      A, B = tangent(3, high(t, S,0), S)
      self.line = (A, B,0, S)

  @lru_cache(maxsize=50000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    C, D = self.d
    H = 0
    if f > 0:
      h = min(size8(p)[0]*((z*p[0]+a*p[1])//p[2]) for p in self.t)
      H = max(0, h*C//(S*S))
    d = self.minrad

    def sphere(h):
      if h*S >= d*r:
        return r
      return (h*d+isqrt((r*r-h*h)*(S*S-d*d))+S)//S

    L = -sphere(-f)
    u, w, n = self.t[0]
    if self.L and 20*(z*u+a*w) > r*n:
      L = max(L, -cap8(self.t[0], -z, -a, r, self.L))
    if not full:
      return L, H
    V = min(free_suffix(2, z, r), sphere(g))
    if self.L and 20*V > r:
      # Upper horizontal component b, matching the fixed lower angle.
      V = min(V, cap8(self.t[0], z, b, r, self.L))
    M = self.M

    def upper(k):
      A, B = tangent(k, (f+g)//2, r)
      W = max(0, A*r+B*g)
      beta = max(1, W*S//M)
      U, X, Y, T = self.line
      h = max(
        0,
        A*r+(beta*U+high(self.t, T*z*B+beta*X, T*b*B+beta*Y))//T+1,
      )
      j = min(M*W//S+1, h*h//(4*beta)+1)
      return D*j//(S*S)+1

    return L, H, V, upper(6), upper(5), upper(4)

@lru_cache(maxsize=1024)
def anchor8(t, d, q):
  return Anchor8(t, d, q)

def low_skip8(b):
  u, w, n = point(b[0][0])
  c, s, v = point(1610)
  return b[1][0]+b[3][0] >= 2*P or u*c+w*s <= 0

def low_check8(b, idx):
  t, u, r, s, q = [(point(i), point(l)) for i, l in b]
  i, l = b[-1]
  r = tuple(S*h//(2*P) for h in b[2])
  if 0 <= idx < len(DIR11):
    return support11(anchor8(t, r, q), arm(u, s, q,3,0,1), [DIR11[idx]], suffix=suffixX)
  ref, tilt, which, n = SECT11[idx-len(DIR11)]
  d = (8*(i+l)+P//2)//P
  dd = [d,0, d+d//2,2, d+1][which]
  zero = (point(0), point(0))
  opp = (double(i), double(l))
  A = anchor8(t, r, q if not ref else zero if ref > 0 else opp)
  B = arm(u, s, q if not ref else opp if ref > 0 else zero,3,0,1)
  return test11(A, B, dd, n=n, tilt=tilt, suffix=suffixX)

def facts8():
  c, s, v = point(1610)
  if P*c <= 1610*s:
    raise ArithmeticError("cut angle")
  u, w, n = point(1490)
  A, B, C = [free_suffix(i, -S, S) for i in (7,6,5)]
  if 300*(2*A+2*B+C) > 5*148*S or 148*w > 125*u:
    raise ArithmeticError("simple projection")
  u, w, n = point(1600)
  if 300*A > 160*S or 160*w > 150*u:
    raise ArithmeticError("shared projection")

def replay8(higher, data):
  m = (3,8,0,0,1,0)

  def rec(b):
    if higher:
      if zone8(b) or skip(m, b):
        return
    elif low_skip8(b):
      return
    x = next(data)
    if x < 5:
      for c in children(b, x):
        rec(c)
    elif 160 <= x < 165:
      i = x-160
      pivot = next(data)+256*next(data)
      l, h = b[i]
      if not l < pivot < h:
        raise ArithmeticError("empty angle split")
      rec(b[:i]+((l, pivot),)+b[i+1 :])
      rec(b[:i]+((pivot, h),)+b[i+1 :])
    else:
      ok = check12(m, b, x-5,0,2) if higher else low_check8(b, x-5)
      if not ok:
        raise ArithmeticError("unproved angular sector")

  rec(region8() if higher else ((1088,2*P), (700,2*P))+BOX[2:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def verify8():
  facts8()
  for spec, data in PATH8.items():
    replay_gap12(spec, read12(data))
  for higher in (False, True):
    replay8(higher, read12(DUAL8[higher]))

PATH8 = {
  (8,1,0,1490,0, ((0,1,0,3),),0): 36,
  (8,1,3,1600,0, ((0,1,0,3),),0): 37,
  (7,2,0,1110,0, ((0,3,0,1),), -7): 38,
  (7,3,0,768,1110, ((0,3,0,1),), -7): 39,
  (7,4,0,0,768, ((0,3,0,3),), -7): 40,
  (7,2,3,1200,0, ((0,2,0,3),), -8): 41,
  (7,3,3,768,1200, ((0,2,0,3), (2,3,1200,3)), -8): 42,
  (7,4,3,0,768, ((0,3,0,3), (3,4,768,3)), -8): 43,
  (8,2,0,1336,0, ((2,3,700,1), (0,2,0,3)),0): 44,
  (8,3,0,1120,1336, ((2,3,700,1), (0,2,0,3)),0): 45,
  (8,4,0,768,1120, ((2,3,700,1), (0,2,0,3), (2,3,1336,3)),0): 46,
  (8,5,0,0,768, ((0,3,0,3), (3,4,1120,3)),0): 47,
  (8,4,0,768,1088, ((0,3,0,1), (2,3,1610,3)),0): 48,
}

DUAL8 = {
  False: 49,
  True: 50,
}

def zone(p, b):
  a, u, d, v, q = (x[1] for x in b)
  r = b[1][0]
  return (
    r >= ((1312 if q > 600 else 1088) if p == 4 else (888 if q > 600 else 672))
    and q <= (1088 if p == 4 else 1216)
    and a <= (3500 if p == 4 else 3584)
    and u <= 3584
    and max(d, v) <= 1408
    and a+d <= 4320
    and u+v <= 4224
  )

def region(p):
  return (((580 if p == 4 else 672),2*P), ((944 if p == 4 else 672),2*P))+BOX[2:]

def fringe(p, obs):
  # An arbitrary number of further direct children of the root.
  m = (p,11-p,0,0,1,0)
  repairs=[0,0,0]
  def check_box(b,j,depth=0):
    if skip(m,b) or check12(m,b,j,0,2):return True
    if depth==0:repairs[0]+=1
    if depth>=5:
      repairs[1]+=1
      return check12(m,b,96,0,2)
    repairs[2]+=1
    k=max(range(5),key=lambda l:(20,20,10,10,14)[l]*(b[l][1]-b[l][0]))
    return all(check_box(c,j,depth+1) for c in children(b,k))

  def rec(b):
    if zone(p, b) or skip(m, b):
      return
    code = next(obs)
    if code < 5:
      for c in children(b, code):
        rec(c)
    elif 160 <= code < 165:
      i = code-160
      pivot = next(obs)+256*next(obs)
      l, h = b[i]
      if not l < pivot < h:
        raise ArithmeticError("invalid boundary split")
      rec(b[:i]+((l, pivot),)+b[i+1 :])
      rec(b[:i]+((pivot, h),)+b[i+1 :])
    elif not check_box(b,code-5):
      raise ArithmeticError(("unproved edge", p, b))

  rec(region(p))
  print("Additional root children: fringe",p,repairs,flush=True)
  if next(obs, None) is not None:
    raise ArithmeticError("unused boundary")

# Dual baseline data (free integer choices, all scales explained below).
from fractions import Fraction as Rat
from math import atan, isqrt, sin, cos

QQ = 10**7
AA = 10**8
BASIS = {
  5: (
    -463735,
    (
      (-6835264,4967976),
      (-3696794,6621279),
      (-646996,6772502),
      (1998728,5743766),
      (3892880,3806506),
    ),
    (
      (-7007369, -4254396),
      (-4054455, -6250762),
      (-1193330, -6876025),
      (1407985, -6420324),
      (3446666, -5089478),
      (4706734, -3063272),
    ),
  ),
  4: (
    -1419814,
    (
      (-6564298,5681005),
      (-3151960,6870944),
      (117549,6346334),
      (2714406,4549141),
    ),
    (
      (-7092412, -3534134),
      (-4255421, -5817040),
      (-1533616, -6798426),
      (977775, -6785555),
      (3055719, -5924047),
      (4505296, -4387152),
      (5166406, -2298493),
    ),
  ),
}
BASIS[3] = (
  -2461104,
  ((-6128350,6379270), (-2300603,6840701), (1120472,5312838)),
  (
    (-7104361, -2787143),
    (-4328413, -5344798),
    (-1704334, -6625441),
    (711372, -6966953),
    (2773324, -6489693),
    (4299917, -5328037),
    (5171734, -3628967),
    (5252001, -1487643),
  ),
)

def demand(b):
  if not b:
    raise ArithmeticError("failed dual geometry check")

def updiv(a, b):
  return-((-a)//b)

def raybox(a, b):
  return (point(a), point(b))

def baseline(p, i, W, n):
  # Return polygonal boundary of the unit sublevel, clipped to u>=0.
  _, f, g = BASIS[p]
  demand(p in (3,4,5) and len(f) == p and len(g) == 11-p)
  forms = [
    (0,70*QQ),
    (0, -70*QQ),
    tuple((a+b)*100 for a, b in zip(f[-1], g[-1])),
  ]
  for j, r in enumerate((f, g)):
    w = W if i == j else 84
    demand(w >= 84)
    forms.extend(((a+c)*w, (b+d)*w) for (a, b), (c, d) in zip(r, r[1:]))
  forms = sorted(set(forms), key=lambda r: (r[1], -r[0]))
  out = []
  for a, b in forms:
    if out and out[-1][1] == b:
      continue
    while len(out) >= 2:
      l, x = out[-2]
      m, y = out[-1]
      if (l-m)*(b-y) < (m-a)*(y-x):
        break
      out.pop()
    out.append((a, b))
  K = 200*QQ
  pt = [(Rat(0), Rat(K, out[0][1]))]
  for (a, b), (c, d) in zip(out, out[1:]):
    det = a*d-b*c
    demand(det > 0)
    pt.append((Rat((d-b)*K, det), Rat((a-c)*K, det)))
  pt.append((Rat(0), Rat(K, out[-1][1])))
  for u, x in pt:
    demand(max(a*u+b*x for a, b in forms) == K and u >= 0)
  # The common baseline already dominates the root on the negative half.
  demand(abs(BASIS[p][0]) < QQ//4)
  return [
    (u+(v-u)*j/n, x+(y-x)*j/n) for (u, x), (v, y) in zip(pt, pt[1:]) for j in range(n)
  ]+pt[-1:]

def weights(T):
  z = []
  for (a, x), (b, y) in zip(T, T[1:]):
    D = (a*y-b*x)/12
    d = 2*a*b
    demand(D > 0)
    z.append((D*(3*a*a+d+b*b), D*(a*a+d+3*b*b)))
  return z

def ff(x):
  return (x.numerator*AA)//x.denominator

from bisect import bisect_right

class Chords:
  def __init__(self,V,n):
    self.V=V
    self.n=n
    self.memo={}
    demand((len(V)-1)%n==0)

  def table(self,i,m):
    key=i,m
    if key in self.memo:return self.memo[key]
    u,x,d=self.V[i]
    v,y,e=self.V[m]
    h=u*y-v*x
    demand(h>0)
    out=[]
    for a,b,f in self.V[m+1:]:
      den=(u*b-a*x)*e
      if i==0 and a==0 and u==0 and x*b<0:
        demand(m+1+len(out)==len(self.V)-1)
        # The two horizontal endpoint rays are opposite and cannot both be active.
        break
      demand(den>0)
      num=h*f+(v*b-a*y)*d
      q=num*AA//den
      demand(not out or out[-1]<=q)
      out.append(q)
    self.memo[key]=out
    return out

  def intervals(self,ids,upper):
    # A nonempty run of active knots contains a vertex of the unsubdivided polygon.
    n=self.n
    end=ids[-1]
    for i in ids:
      start=(i+n-1)//n*n
      if start>end:break
      j=end
      for m in range(start,end+1,n):
        if m>j:break
        cap=upper.get(m,0)
        if cap<AA:
          j=m-1
          break
        if m>i and m<j:
          j=min(j,m+bisect_right(self.table(i,m),cap))
      if j>=start:
        yield i,start,j


chords={}
from math import gcd,lcm

def primitive(u,x,d):
  g=gcd(u,x,d)
  return u//g,x//g,d//g

def integral(a,b):
  # Homogeneous (u,x,d) means (u/d,x/d).
  # Both weights have the same denominator 12*(d*e)^3.
  u,x,d=a
  v,y,e=b
  h=u*y-v*x
  demand(h>0)
  A,B=u*e,v*d
  q=A*A+B*B+2*A*B
  return h*(q+2*A*A),h*(q+2*B*B),12*(d*e)**3

@cache
def factors(p,i,W,n):
  V=[]
  for u,x in baseline(p,i,W,n):
    d=lcm(u.denominator,x.denominator)
    V.append((u.numerator*(d//u.denominator),x.numerator*(d//x.denominator),d))
  chords[p,i,W,n]=Chords(V,n)
  coeff=[integral(a,b) for a,b in zip(V,V[1:])]
  I=sum(Rat(q+r,d) for q,r,d in coeff)
  L=[(0,1)]+[(4*r,d) for q,r,d in coeff]
  R=[(4*q,d) for q,r,d in coeff]+[(0,1)]
  rows=[]
  fac=100*QQ
  for a,b in BASIS[p][1+i]:
    T=[primitive(u*fac,x*fac,max(d*fac,(a*u+b*x)*W)) for u,x,d in V]
    U=X=C=0
    D=1
    before=[]
    after=[]
    for j,(u,x,d) in enumerate(V):
      l,h=L[j]
      g,k=R[j]
      # U/D, X/D, C/D are the exact running sums.
      t=D*h*d
      before.append((AA*(l*u*D-U*h*d)//t, AA*(l*x*D-X*h*d)//t, AA*(-l*D-C*h)//(D*h)+5))
      t=D*k*d
      after.append((AA*(g*u*D+U*k*d)//t, AA*(g*x*D+X*k*d)//t, AA*(-g*D+C*k)//(D*k)+5))
      if j==len(coeff):break
      q,r,f=integral(T[j],T[j+1])
      w,y,e=T[j]
      z,bx,m=T[j+1]
      aa,bb,cc=coeff[j]
      F=f*e*m
      u1=4*(q*w*m+r*z*e)
      x1=4*(q*y*m+r*bx*e)
      c1=-5*(q+r)*e*m
      G=lcm(F,cc)
      k=G//F
      u1*=k
      x1*=k
      c1=c1*k+(aa+bb)*(G//cc)
      h=gcd(D,G)
      l=D//h
      k=G//h
      U=U*k+u1*l
      X=X*k+x1*l
      C=C*k+c1*l
      D*=k
      h=gcd(U,X,C,D)
      U//=h
      X//=h
      C//=h
      D//=h
    rows.append((before,after))
  return ff(I),[(AA*u//d,AA*x//d) for u,x,d in V],rows

def lift(u, x, t, d):
  # Common integer projection coordinates in units of AA^{-1}.
  z = -u*QQ-t*x
  return z//QQ, x, z*d//(QQ*QQ)

def active(b, q, s, t, d, V, n, stride):
  l, h, u, v = b
  T = raybox(l, h)
  rr = high(T, S,0)+high(raybox(u, u), S,0)
  J = [[] for _ in range(n)]
  peaks = [{} for _ in range(n)]
  for j, (a, g) in enumerate(V):
    z, x, y = lift(a, g, t, d)
    R = isqrt(z*z+x*x+y*y)+1
    f = high(T, z, high(q, x*s, y))
    if (z+R) >= 2*(AA-9):
      J[0].append(j)
      if j%stride==0:peaks[0][j]=(z+R)//2+9
    for k in range(1, n):
      A, B = tangent(k, f, R)
      val = max(0, A*R+B*f)
      if val*rr >= 2*(AA-9)*S*S:
        J[k].append(j)
        if j%stride==0:peaks[k][j]=val*rr//(2*S*S)+9
  return J,peaks

@lru_cache(maxsize=1)
def projection_table(t,d,q,s):
  # Reuse the projected vectors throughout one side of one angle cell.
  return {}

def charges(p, i, b, q, d, W, n):
  t = BASIS[p][0]
  s = 1-2*i
  l, h, u, v = b
  th, di = raybox(l, h), raybox(u, v)
  I, V, rows = factors(p, i, W, n)
  idx,peaks = active(b, q, s, t, d, V, len(rows),n)
  polygon=chords[p,i,W,n]
  result = [-I]*4

  # Scaled upper cosines for both values at each boundary
  def cs(idx):
    c, r, m = point(idx)
    return updiv(c*S, m)

  D0, D1 = cs(u), cs(v)
  c0, c1 = cs(l), cs(h)
  f0, g0, w0 = th[0]
  f1, g1, w1 = th[1]
  tc = point((l+h)//2)
  projections = projection_table(t,d,q,s)
  if len(projections)>150000:
    projections.clear()
  T2 = (h-l)**2
  D2 = (v-u)**2
  for k, ids in enumerate(idx):
    if not ids:
      continue
    first, last = rows[k]
    keep=set(ids)
    a0 = a1 = a2 = a3 = 0
    for ix,left,right in polygon.intervals(ids,peaks[k]):
      u0, x0, z0 = first[ix]
      for j in range(left,right+1):
        if j not in keep:continue
        u1, x1, z1 = last[j]
        key = (u0+u1, x0+x1)
        entry = projections.get(key)
        if entry is None:
          z,x,y = lift(key[0],key[1],t,d)
          R = isqrt(z*z+x*x+y*y)+1
          Y = high(q,s*x,y)
          projections[key] = z,R,Y
        else:
          z,R,Y = entry
        C = z0+z1+3
        if k == 0:
          a0 = max(a0, C+(z+R+1)//2)
          continue
        f = (tc[0]*z+tc[1]*Y)//tc[2]
        A, B = tangent(k, f, R)
        VR = A*R
        # A,B and the following affine upper support values carry factor S.
        j0 = -((-f0*z-g0*Y)//w0)
        j1 = -((-f1*z-g1*Y)//w1)
        H0 = VR+B*j0
        H1 = VR+B*j1
        if H0 < 0: H0 = 0
        if H1 < 0: H1 = 0
        if th[0] != th[1] and z*g0 <= Y*f0 and z*g1 >= Y*f1:
          F = isqrt(z*z+Y*Y)+1
        else:
          F = j1 if j1 > j0 else j0
          if F < 0: F = 0
        G = high(th, Y, -z)
        if G < 0: G = 0
        H = VR+B*F
        E = H+2*B*(F+G)
        # 4*P*P*S = 2^50, 2*S*S = 2^49.
        C += ((E*T2+H*D2)>>50)+2
        b0 = C+((H0*(c0+D0))>>49)
        b1 = C+((H0*(c0+D1))>>49)
        b2 = C+((H1*(c1+D0))>>49)
        b3 = C+((H1*(c1+D1))>>49)
        if b0 > a0: a0 = b0
        if b1 > a1: a1 = b1
        if b2 > a2: a2 = b2
        if b3 > a3: a3 = b3
    if not k:
      a1 = a2 = a3 = a0
    mult = 2 if p == 3 and i == 1 and k == 0 else 1
    result = [a+mult*b for a, b in zip(result, (a0, a1, a2, a3))]
  return result

def cap_positive(p, i, b, q, d, angles):
  t = BASIS[p][0]
  s = 1-2*i
  l, h, u, v = b
  corners = [(point(a), point(c)) for a in (l, h) for c in (u, v)]
  # Consecutive rays and one fixed majorization choice per sector.
  rays = [(1,0)]+angles+[(-s*t, QQ)]
  Y = [0]*4
  last = None
  for j, (jz, jx) in enumerate(rays):
    z, x, y = QQ*jz, QQ*jx, d*jz
    H = z+t*s*jx
    if H < 0 or x < 0:
      return None
    R = isqrt(z*z+x*x+y*y)+1
    A = low(q, x, y)
    demand(z*z+A*A <= R*R)
    data = []
    for (ct, st, nt), (cd, sd, nd) in corners:
      f = (z*ct+A*st)//nt
      g = (f*cd-(isqrt(max(0, R*R-f*f))+1)*sd)//nd if f > 0 else-R
      V = (z+g)//2 if g >= 0 else 0
      W = (f*(ct*nd+cd*nt))//(2*nt*nd) if f > 0 else 0
      data.append((z, V, W))
    if last is not None:
      U, X, m = last
      D = U*x-X*H
      if D <= 0:
        return None
      idx = (
        0
        if j == 1
        else 2
        if j == len(rays)-1 and not (p == 3 and i == 0 and len(angles) > 1 and h > 3190)
        else 1
      )
      for k in range(4):
        a, bb = m[k][idx], data[k][idx]
        if min(a, bb) <= 0:
          return None
        e, f = U*bb, H*a
        Y[k] += updiv(8*AA*D*(e*e+e*f+f*f),3*(a*bb)**3)
    last = (H, x, data)
  return Y

def probes(p, i, b, q, d):
  # These choices affect tightness only. Signs and ordering are checked.
  l, h, u, v = b
  a = atan(l/P)+atan(h/P)
  e = atan(u/P)+atan(v/P)
  if a > e:
    a0 = (a+e)/2
    if p == 3 and i == 0 and h > 3190:
      a = min(a,1.30)
    yield [
      (
        round(QQ*cos(a0+(a-a0)*j/4)),
        round(QQ*sin(a0+(a-a0)*j/4)),
      )
      for j in range(5)
    ]
  sn, cs = sin(a), cos(a)
  w0 = (2/(cs+cos(e))-cs-d/QQ*sn*sin(q))/(sn*cos(q))
  if w0 > 0:
    yield [(QQ, max(1, round(QQ*w0)))]

def capcost(p, i, b, c, e, w, n):
  q = raybox(c, e)
  qa = atan(c/P)+atan(e/P)
  d = round(0.65*qa*QQ)
  demand(0 <= d <= QQ)
  marks = charges(p, i, b, q, d, w, n)
  score = None
  for angles in probes(p, i, b, qa, d):
    z = cap_positive(p, i, b, q, d, angles)
    if z:
      m = max(x+y for x, y in zip(z, marks))
      score = m if score is None else min(score, m)
  if score is None:
    raise ArithmeticError("invalid probes")
  return score

def rectcap(p, i, c, box):
  l, h, u, v = box
  if p == 3:
    l = max(l, (1610 if c < 500 else 1740) if i else 700)
    maxsum = 4320 if not i else (4224 if c < 640 else 4140)
    h = min(h,3584, maxsum-u)
    v = min(v,1408, maxsum-l)
    if h >= l and v >= u:
      return l, h, u, v
    return None
  threshold = (1312 if c >= 600 else 1088) if p == 4 else (888 if c >= 600 else 672)
  l = max(l, threshold if i else (580 if p == 4 else 672))
  h = min(h, (3500 if p == 4 and not i else 3584),4320-96*i-u)
  v = min(v,1408,4320-96*i-l)
  if h >= l and v >= u:
    return l, h, u, v

def subdual(box, axis):
  a, r, b, s = box
  if axis == 0:
    t = (a+r)//2
    demand(a < t < r)
    return ((a, t, b, s), (t, r, b, s))
  t = (b+s)//2
  demand(b < t < s)
  return ((a, r, b, t), (a, r, t, s))

def qcuts(p):
  if p == 3:
    return [0,64,128,192,256,320,384,448,500,568,640,712,784,864]
  return [0,64,128,192,256,320,384,448,512,600,680,760,840,920,1000]+(
    [1088,1152,1216] if p == 5 else [1044,1088]
  )

def dualbound(p, i, c, e, tree):
  def rec(box):
    b = rectcap(p, i, c, box)
    if b is None:
      return-10000*AA
    k = next(tree)
    if k < 2:
      return max(rec(child) for child in subdual(box, k))
    k -= 2
    w = 84+2*(k%16)
    n = (1,2,3,4,5,6,7,8,9,10,11,12,14,16,18,20)[k//16]
    demand(n > 0)
    if p==4 and i==0:
      w=max(w,88)
      if c==1044 and e==1088 and b==(3072,3296,1024,1248):
        return max(capcost(p,i,child,c,e,w,8) for child in subdual(b,0))
    return capcost(p, i, b, c, e, w, n)

  return rec((0,4096,0,2048))

def jointcheck(p, stream):
  markers = qcuts(p)
  if p == 3:
    demand(markers[0] == 0 and markers[-1] == 864 and 500 in markers and 640 in markers)
  else:
    demand(markers[0] == 0 and markers[-1] == (1088 if p == 4 else 1216) and 600 in markers)
  demand(2*P == 8192 and len(BASIS[p][1]) == p and len(BASIS[p][2]) == 11-p)
  base = factors(p,0,84,1)[0]+1
  for c, e in zip(markers, markers[1:]):
    demand(e > c)
    scores = [dualbound(p, i, c, e, stream) for i in range(2)]
    if base+sum(scores) >= 0:
      raise ArithmeticError(("unsupported rectangle", p, c, e, scores))
  if next(stream, None) is not None:
    raise ArithmeticError("unused dual tree")

def checkdual():
  # On C_0=1 bound the projection of the entire ball with diameter [0,e].
  # It suffices to check this convex bound at the vertices, even at |d|=1.
  for p in (4,5):
    for w in range(88 if p==4 else 84,115,2):
      for u,x in baseline(p,0,w,1):
        z=-u-x*BASIS[p][0]/QQ
        demand(z<=2 and x*x+z*z+4*z<=4)
  for p in (4,5):
    fringe(p, iter(chunks[BROAD[p]]))
  for p in (3,4,5):
    jointcheck(p, iter(chunks[FOCUS[p]]))

BROAD = {
  4: 51,
  5: 52,
}
FOCUS = {
  3: 53,
  4: 54,
  5: 55,
}

def verify_paths12(debug=False):
  """Check the twelfth layer of rooted blocker trees."""
  from functools import cache
  from math import isqrt
  from fractions import Fraction
  from collections import defaultdict
  from itertools import chain

  S = 1<<22
  S6, S7 = S**6, S**7
  P = 4096

  @cache
  def trees(n):
    out = []

    def rec(v, lo, m):
      if m == 0:
        out.append(v)
        return
      for j in range(lo, m+1):
        for t in trees(j):
          if v and j == lo and t < v[-1]:
            continue
          rec(v+(t,), j, m-j)

    rec((),1, n-1)
    return tuple(sorted(out))

  def parents(T):
    p = [-1]

    def rec(t, i):
      for v in t:
        k = len(p)
        p.append(i)
        rec(v, k)

    rec(T,0)
    return p

  def lab(p, j):
    dep = [0]
    for u in p[1:]:
      dep.append(dep[u]+1)
    s = {0}
    while j:
      s.add(j)
      j = p[j]

    def tag(i):
      j = i
      while j not in s:
        j = p[j]
      return dep[j], dep[i]-dep[j]

    return tuple(sorted(map(tag, range(len(p)))))

  @cache
  def point(i):
    a = i if i <= P else 2*P-i
    return ((P*P-a*a)*(1 if i <= P else-1),2*P*a, P*P+a*a)

  def low(L, z, x):
    (a, b, c), (d, e, f) = L
    if z*b >= x*a and z*e <= x*d:
      return-isqrt(z*z+x*x)-1
    p = (z*a+x*b)//c
    q = (z*d+x*e)//f
    return p if p < q else q

  def high(L, z, x):
    return-low(L, -z, -x)

  def cheb(k, q):
    d = [Fraction(0), Fraction(1)]
    for j in range(1, k+1):
      d.append(2*q*d[-1]-d[-2])
    if not min(d[1 : k+1]) > 0:
      raise ArithmeticError("bad angle")
    return d

  @cache
  def line(k, j):
    q = Fraction(j,512)
    if not 0 < q <= 1:
      raise ArithmeticError("bad cosine")
    d = cheb(k, q)
    b = q**(k-1)/d[k]
    a = q**k-(d[k+1]-q*d[k])*b
    return int(a*S)+2, int(b*S)

  @cache
  def first_q(k, m):
    # For q=j/m, use only values with a positive Chebyshev sequence up to k.
    for j in range(1, m+1):
      a, b = 0,1
      for _ in range(2, k+1):
        a, b = b,2*j*b-m*m*a
        if b <= 0:
          break
      else:
        return j
    raise ArithmeticError("empty angle range")

  @cache
  def normal(k, s):
    # Binary search near cos(arccos(s/4096)/k). Every returned line
    # is independently validated by the strict positivity check in cheb.
    low = first_q(k,512)
    high = 512
    while low < high:
      m = (low+high)//2
      a, b = 1, m
      for _ in range(2, k+1):
        a, b = b,2*m*b-512**2*a
      if 4096*b < s*512**k:
        low = m+1
      else:
        high = m
    return line(k, low)

  def upper(k, t, u):
    if k == 1:
      return max(0, u)
    if t <= 0:
      return 0
    if u > t: u = t
    if u < -t: u = -t
    A, B = normal(k, ((u<<12)+(t>>1))//t)
    val = ((A*t+B*u)>>22)+1
    return val if val>0 else 0

  # These occurrences are the same fixed ray for many angle boxes.
  root_cap = lru_cache(maxsize=60000)(upper)

  @cache
  def green(k, j):
    q = Fraction(j,256)
    d = cheb(k, q)

    def floor(x):
      return (x*S).__floor__()

    E = (floor(d[k-1]), floor(2/q**k), floor(-d[k+1]/q**(2*k)))
    balls = []
    for i in range(1, k):
      balls.append(
        (
          floor(q**i*d[k-i]/d[k]),
          floor(q**(i-k)*d[i]/d[k]),
          1+floor(q**(2*i)*d[i]*d[k-i]/d[k]**2),
        )
      )
    return E, balls

  @cache
  def nodes(k):
    return tuple(range(first_q(k,256)+1,257,5))+(256,)

  def upper_quad(a, b, c, l, h):
    val = max(b*l*S+c*l*l, b*h*S+c*h*h)
    if c < 0 and 2*c*l+b*S >= 0 >= 2*c*h+b*S:
      val = b*b*S*S//(-4*c)
    return a+val//(S*S)+7

  class Bounds:
    def __init__(self, k, box, level):
      l, h, r, t = box
      self.k = k
      self.box = box
      self.ang = [point(l), point(h)]
      self.valid = True
      self.memo = {}
      self.rop = {}
      self.lens = [[] for _ in range(k+1)]
      co = high(self.ang, S,0)
      if upper(k, S, co) < r:
        self.valid = False
        return
      self.xhi = co*(t if co >= 0 else r)//S+1
      self.rmax = [S]*(k+1)
      self.rmax[k] = t
      for j in nodes(k):
        (a, b, c), balls = green(k, j)
        val = upper_quad(a, b*co//S+1, c, r, t)
        if val < 0:
          self.valid = False
          return
        for i, (A, B, C) in enumerate(balls,1):
          R = isqrt(C*val)+4
          M = isqrt(A*A+2*A*B*self.xhi//S+(B*t//S+1)**2+2)+1+R
          self.rmax[i] = min(self.rmax[i], M)
          self.lens[i].append((A, B, R))
      if level < 3:
        for i in range(1, k):
          self.lens[i] = sorted(self.lens[i], key=lambda v: v[2])[:4]+self.lens[i][-1:]

    def chain(self, z, x):
      rr = isqrt((z*z+x*x)*S*S)+1
      hi = [S*z]
      lo = [S*z]
      k = self.k
      u = high(self.ang, z*S, x*S)
      v = low(self.ang, z*S, x*S)
      r, t = self.box[-2:]
      b = u*(t if u > 0 else r)//S+1
      a = v*(r if v > 0 else t)//S
      for j in range(1, k):
        cap = root_cap(j+1, rr, z*S)
        q, h = cap, None
        for A, B, R in self.lens[j]:
          p0, p1 = A*z, R*rr
          l = p0+((B*a-p1)>>22)
          v = p0+((B*b+p1)>>22)+1
          if h is None or l > h: h = l
          if v < q: q = v
        hi.append(q)
        lo.append(h)
      hi.append(b)
      lo.append(a)
      return lo, hi, rr

    def vect(self, z, x):
      if (z, x) not in self.memo:
        self.memo[z, x] = self.chain(z, x)
      return self.memo[z, x]

    def values(self, z, x, labels):
      lo, hi, rr = self.vect(z, x)
      cache = self.rop.setdefault((z, x), {})

      def bound(i, j):
        if j == 0:
          return hi[i]
        if (i, j) not in cache:
          v = root_cap(j+i+1, rr, hi[0])
          if i:
            v = min(v, upper(j+1, rr*self.rmax[i]//S+1, hi[i]))
          cache[i, j] = v
        return cache[i, j]

      return {c: bound(*c) for c in labels}

    def lower(self, z, x):
      lo, hi, _ = self.vect(z, x)
      return lo+[-h//3 for h in hi]

  def captest(B, groups, rays):
    labels = set(a for g in groups for a in g)
    for z, x in rays:
      m = max(B.lower(-z, -x))
      h = B.values(z, x, labels)

      def keep(g):
        a, b, c = sorted((h[i] for i in g))[-3:]
        return (a+2*b+2*c)*3 >= 5*m

      groups = [g for g in groups if keep(g)]
      if not groups:
        break
    return groups

  def value(u, v, a, b):
    C = u*b
    D = v*a
    return (C*C+C*D+D*D)*S6//((a*b)**3)

  @cache
  def shorten(g):
    return tuple(
      sorted(
        a
        for a in set(g)
        if not any(b != a and b[0] <= a[0] and sum(b) >= sum(a) and b[1] > 0 for b in g)
      )
    )

  @cache
  def rays(n, tilt):
    return tuple((16*(n-abs(i))-tilt*i,16*i,16*(n-abs(i))) for i in range(-n, n+1))

  def test(B, groups, n, tilt):
    C = rays(n, tilt)
    last = None
    v = 0
    p = 0
    for z, x, u in C:
      lo = B.lower(z, x)
      if last is not None:
        v = min((value(u, v, a, b)+1 for a, b in zip(lo, last) if a > 0 and b > 0), default=None)
        if v is None:
          return groups
        p += v
      last = lo
      v = u
    gs = defaultdict(list)
    for g in groups:
      gs[shorten(g)].append(g)
    labels = set(a for g in gs for a in g)
    H = [B.values(-z, -x, labels) for z, x, _ in C]
    rem = []
    for sub, G in gs.items():
      m = [max(1, max(h[a] for a in sub)) for h in H]
      v = sum(value(r[2], s[2], a, b) for r, s, a, b in zip(C, C[1:], m, m[1:]))
      if v <= 8*p:
        rem.extend(G)
    return rem

  # Initial centered bins
  main = [
    (-1,0),
    (-4, -1),
    (-2, -1),
    (-1, -1),
    (-1, -2),
    (-1, -4),
    (0, -1),
    (1, -4),
    (1, -2),
    (1, -1),
    (-8,1),
    (-4,1),
    (-2,1),
  ]
  more = [(-8, x) for x in range(-19,21,2)]+[(x, -8) for x in range(-6,9,2)]

  @cache
  def gap(a, b, c, d):
    if a > d:
      a, b, c, d = c, d, a, b
    if b >= c:
      return S
    x, y, z = point(b)
    u, v, w = point(c)
    return (S*(x*u+y*v))//(z*w)+1

  @cache
  def reaches(r, box):
    a, b, c, d = box
    return 3*upper(r+1, d, d*gap(a, b,2*P,2*P)//S+1) >= S

  start = (0,2*P, S//3, S)

  def children(box):
    a, b, c, d = box
    if (b-a)*S > P*(d-c)*3//2:
      m = (a+b)//2
      return ((a, m, c, d), (m, b, c, d))
    m = (c+d)//2
    return ((a, b, c, m), (a, b, m, d))

  class Crossing(Bounds):
    def __init__(self, k, b, cuts):
      l, h, r, t = b
      c = low((point(l), point(h)), S,0)
      self.valid = False
      if c*(r if c > 0 else t) > cuts[k]*S:
        return
      if c > 0:
        t = min(t, cuts[k]*S//c+1)
      t = min(t, upper(k, S, high((point(l), point(h)), S,0)))
      if t < r:
        return
      super().__init__(k, (l, h, r, t),1)
      if not self.valid:
        return
      self.slow = max(0, low(self.ang,0, S))
      self.shigh = high(self.ang,0, S)
      self.r = r
      self.I = [(i, k-i, self.rmax[i], cuts[i], isqrt(S*S-cuts[i]**2)+1) for i in range(1, k)]
      for z, x in [(1,0), (0,1)]:
        lo, hi, _ = self.vect(z, x)
        if any(a > b for a, b in zip(lo, hi)):
          self.valid = False
          return

    def chain(self, z, x):
      lo, hi, rr = super().chain(z, x)
      g = low(self.ang, -abs(x)*S, (z if x >= 0 else-z)*S)
      for i, h, m, u, t in self.I:
        y = min(t, m)*abs(x)
        lo[i] = max(lo[i], min(z*u, z*m)-y)
        hi[i] = min(hi[i], max(z*u, z*m)+y)
        N = min(g*u, g*m)+(h*self.r-(h-1)*m)*abs(x)*S
        if N > 0 or self.slow or (N == 0 and x == 0):
          w = N//(self.shigh if N >= 0 else self.slow)
          if x >= 0:
            lo[i] = max(lo[i], w)
          else:
            hi[i] = min(hi[i], -w)
      return lo, hi, rr

  @cache
  def arcs(i, c):
    ans = []
    for a in range(0, P, P//80):
      b = min(P, a+P//80)
      L = (point(a), point(b))
      z = high(L, S,0)
      m = min(S, upper(i, S, z))
      if m*z < c*S:
        continue
      ans.append((m, L))
    return ans

  @cache
  def off(i, j, c, z, x):
    norm = isqrt((z*z+x*x)*S*S)+1
    return max(
      (upper(j+1, norm, high(L, z*S, abs(x)*S))*m//S+1 for m, L in arcs(i, c)), default=0
    )

  class Grouped(Crossing):
    def __init__(self, k, b, cut):
      self.cut = cut
      super().__init__(k, b, cut)

    def values(self, z, x, labels):
      h = super().values(z, x, labels)
      for i, j in labels:
        if 0 < i < self.k and j > 0:
          h[i, j] = min(h[i, j], off(i, j, self.cut[i], z, x))
      return h

  def tailcap(B, groups):
    k = B.k
    r, t = B.box[2:]
    c = low(B.ang, S,0)
    L = max(S, c*S//t)
    hi = {}
    for i, j in set(chain.from_iterable(groups)):
      if i == k:
        v = upper(j+1, S, -S)
      else:
        h = k-i
        m = B.rmax[i]
        u = (h-1)*m-h*r if i else-c
        v = min(upper(j+1, m, u), upper(i+j+1, S, -c))
        v = v*S//r+1
      hi[i, j] = v

    def keep(g):
      a, b, c = sorted(hi[p] for p in g)[-3:]
      return 3*(a+2*b+2*c) >= 5*L

    return [g for g in groups if keep(g)]

  # Unsigned little-endian data: witness multipliers, instruction table and stream.
  import struct

  raw = chunks[-1]
  TEMPLATES = {}
  cursor = 0
  for k in range(2,8):
    count = raw[cursor]
    cursor += 1
    row = struct.Struct("<" + str(3*k-2) + "H")
    TEMPLATES[k] = list(row.iter_unpack(raw[cursor : cursor+count*row.size]))
    cursor += count*row.size
  length = raw[cursor]
  table = struct.unpack_from("<" + str(length) + "H", raw, cursor+1)
  data = (table[i] for i in raw[cursor+1+length*2 :])
  from fractions import Fraction as Fr

  def inverse(X):
    n = len(X)
    M = [list(map(Fr, row))+[Fr(i == j) for i in range(n)] for j, row in enumerate(X)]
    for j in range(n):
      p = M[j][j]
      if p <= 0:
        raise ArithmeticError("not positive definite")
      U = [v/p for v in M[j]]
      for i in range(n):
        q = M[i][j]
        M[i] = [a-q*b for a, b in zip(M[i], U)] if i != j else U
    return [row[n:] for row in M]

  @cache
  def lengths(k, cuts):
    out = []
    g = 10**10
    for row in TEMPLATES[k]:
      a = list(map(Fr, row[:k]))
      nu = list(map(Fr, row[k : 2*k-1]))
      t = row[2*k-1 :]
      l = [Fr(v, sum(t)) for v in t]
      if min(a+nu+l) < 0:
        raise ArithmeticError("negative multiplier")
      U = inverse(
        [
          [a[i] if i == j else-a[max(i, j)]/2 if abs(i-j) == 1 else 0 for j in range(k-1)]
          for i in range(k-1)
        ]
      )
      A = nu.copy()
      A[0] += a[0]
      B = [Fr(0)]*(k-1)
      B[-1] = a[-1]

      def dot(x, y):
        return sum(u*v*U[i][j] for i, u in enumerate(x) for j, v in enumerate(y))

      V = dot(l, l)
      α = dot(A, l)/2
      β = dot(B, l)/2
      C = V*(dot(A, A)/4-sum(v*p for v, p in zip(nu, cuts[1:k]))/S)
      D = V*dot(A, B)/2
      E = V*(dot(B, B)/4-a[-1])
      out.append(tuple(v*g//1 for v in (α, β, C, D, E)))
    return tuple(out)

  class Extended(Grouped):
    def __init__(self, k, b, cuts):
      super().__init__(k, b, cuts)
      if not self.valid:
        return
      self.ext = []
      self.extension_cache = {}
      if not selected or k not in TEMPLATES:
        return
      r, t = self.box[2:]
      cen = (r+t)//2
      a, c, f = point((self.box[0]+self.box[1])//2)
      x = cen*a//f
      g = 10**10
      for index, (A, B, C, D, E) in enumerate(lengths(k, tuple(cuts))):
        if not (selected >> index) & 1: continue
        N = C+(D*x)//S+E*cen*cen//S**2
        rho = isqrt(max(g*g//1000000, N*g))
        # Affine upper bound on the radius by AM-GM.
        d = D*g//(2*rho)
        e = E*g//(2*rho)
        h = ((C+4)*g+rho*rho)//(2*rho)+8
        self.ext.append((A, B, d, e, h))

    def extra(self, z, x):
      if (z,x) in self.extension_cache:
        return self.extension_cache[z,x]
      norm = isqrt((z*z+x*x)*S*S)+1
      g = 10**10
      r, t = self.box[2:]
      lo = []
      for A, B, d, e, h in self.ext:
        w = low(self.ang, (B*z)*S-d*norm, B*x*S)
        u = e*norm
        p = w<<22
        v, vt = (p-u*r)*r, (p-u*t)*t
        if vt < v: v = vt
        if u < 0 and 2*u*t <= p <= 2*u*r:
          v = p*p//(4*u)
        lo.append(((A*z<<22)+(v>>44)-h*norm)//g)
      self.extension_cache[z,x] = lo
      return lo

    def lower(self, z, x):
      h = super().lower(z, x)
      if self.ext:
        h.extend(self.extra(z, x))
      return h

  def apex(u, v, a, b, d):
    A = u*b
    B = v*a
    return (A*A+A*B+B*B)*S6*d//((a*b)**3)+1

  def above(H, G, u, v):
    # Upper convex envelope of linear endpoint lower bounds.
    a = max(H)
    d = max(G)
    if a <= 0 or d <= 0:
      return None
    i = H.index(a)
    j = G.index(d)
    if G[i] == d:
      return value(u, v, a, d)+1
    g = G[i]
    h = H[j]
    hull = []
    for p, q in sorted(((l, r) for l, r in zip(H, G) if l >= h and r >= g), reverse=True):
      if hull and q <= hull[-1][1]:
        continue
      while len(hull) >= 2:
        (x, y), (z, t) = hull[-2:]
        if (x-z)*(q-t) < (z-p)*(t-y):
          break
        hull.pop()
      hull.append((p, q))
    l, r = 1,0
    u0 = u
    z0 = a
    s = 0
    for (a, b), (c, e) in zip(hull, hull[1:]):
      L = e-b
      R = a-c
      z = a*e-b*c
      U = u*L+v*R
      if z <= 0:
        return None
      s += apex(u0, U, z0, z, l*R-r*L)
      l, r, u0, z0 = L, R, U, z
    return s+apex(u0, v, z0, d, l)

  def pair(n, H, E, P, C, target):
    L = len(H)
    ds = [0]*L
    v = 0
    for j in range(L-1):
      a = H[j]
      b = H[j+1]
      A = C[j][2]*b
      B = C[j+1][2]*a
      den = (a*b)**3
      v += (A*A+A*B+B*B)*S6//den
      square = (A+B)**2
      ds[j] += (square+2*A*A)*S7//(a*den)
      ds[j+1] += (square+2*B*B)*S7//(b*den)
    if v > target:
      return v, v
    t = [n-abs(j-n) for j in range(L)]
    X, Y = P
    U = [0]
    V = [0]
    best = 0
    # Trim ends with no possible gain over the baseline.
    candidates = []
    x = y = T = 0
    for j in range(L):
      du, dv = U[-1], V[-1]
      useX = X[j] > E[j] and ds[j] > 0
      useY = Y[j] > E[j] and ds[j] > 0
      if useX or useY:
        candidates.append((j, x, y, T, useX, useY))
      x += ds[j]*t[j]
      y += ds[j]*(j-n)
      T += ds[j]*E[j]
      if useX or useY:
        i = max(0, j-1)
        for l, x0, y0, T0, firstX, firstY in reversed(candidates):
          if not (useX and firstX or useY and firstY):
            continue
          f = x-x0
          g = y-y0
          while i > 0 and t[i]*g < (i-n)*f:
            i -= 1
          a = f*(i+1-n)-t[i+1]*g
          b = t[i]*g-(i-n)*f
          if a < 0 or b < 0:
            raise ArithmeticError("ray ordering")
          if useX and firstX:
            gx = (a*X[i]+b*X[i+1]+n-1)//n-(T-T0)
            if gx > du: du = gx
            if gx+V[l] > best: best = gx+V[l]
          if useY and firstY:
            gy = (a*Y[i]+b*Y[i+1]+n-1)//n-(T-T0)
            if gy > dv: dv = gy
            if gy+U[l] > best: best = gy+U[l]
      U.append(du)
      V.append(dv)
    return v, v+max(0, sum(s*(h-e) for s, h, e in zip(ds, H, E))-best)//S

  class Sharp(Extended):
    def __init__(self, k, b, cuts, I=None, angles=None):
      super().__init__(k, b, cuts)
      if not self.valid:
        return
      self.extraoff = {}
      self.prefix = {}
      for i in range(1, k) if I is None else I:
        bins = []
        h = k-i
        rr = self.r
        lo, hi, _ = self.vect(1,0)
        xl, xu, _ = self.vect(0,1)
        c = high(self.ang, S,0)
        step = S//(128 if k == 5 and angles is not None and angles[2] == S*50//100 else 32)
        for t in range(S, max(0, rr-step), -step):
          v = t-step
          if v > self.rmax[i] or t < rr:
            continue
          t = min(t, self.rmax[i])
          z = max(lo[i], v*(i*v-(i-1)*S)//S)
          if angles is not None and i >= 2:
            z = max(z, v*angles[i]//S)
          Z = min(hi[i], t)
          if z > Z:
            continue
          X = max(xl[i], -isqrt(t*t-z*z)-1)
          # lower cos from tangent family
          u = h*rr-(h-1)*t
          if h > 2:
            for s in (-3800, -2180, -440,950,2450):
              A, D = normal(h, s)
              u = max(u, (rr*S-A*t)//D)
          Y = u*S-max(z*c, Z*c)
          if self.slow or Y > 0:
            X = max(X, Y//(self.shigh if Y >= 0 else self.slow))
          H = min(xu[i], isqrt(t*t-z*z)+1)
          if X <= H:
            bins.append((t, z, Z, X, H))
        if not bins:
          self.valid = False
          return
        self.prefix[i] = bins

    def values(self, z, x, labels):
      raw = super().values(z, x, labels)
      for i, j in labels:
        if j > 0 and i in self.prefix:
          key = (z, x, i, j)
          if key not in self.extraoff:
            rr = self.vect(z, x)[-1]
            # Once the bin bound is no tighter than the common one,
            # keep the latter. Cache no bound if some bins are untested.
            ordinary = raw[i,j]
            most = 0
            for R, l, Z, L, H in self.prefix[i]:
              v = upper(j+1, R*rr//S+1, z*(Z if z >= 0 else l)+x*(H if x >= 0 else L))
              if v > most:
                most = v
                if most >= ordinary:
                  most = None
                  break
            self.extraoff[key] = most
          if self.extraoff[key] is not None:
            raw[i, j] = min(self.extraoff[key], raw[i, j])
      return raw

  def set_angles(cuts, b, k):
    c = low((point(b[0]), point(b[1])), S,0)
    if c > cuts[k]:
      return None
    return cuts[:2]+tuple(v*(8*b[2]//S)//8 for v in cuts[2:k])+(S,)

  def set_B(k, b, cuts, cls, groups):
    slices = set_angles(cuts, b, k)
    if slices is None:
      return None
    if cls == 1:
      return Grouped(k, b, slices)
    J = set(i for g in groups for i, j in g if 0 < i < k and j > 0)
    return Sharp(k, b, slices, J, cuts)

  @cache
  def choices(g):
    k = max(i for i, j in g)
    Q = max(g, key=lambda v: (sum(v), v[1]))
    R = max((v for v in g if v[0] < k and v[1] > 0 and v != Q), key=lambda v: (v[1], sum(v)), default=None)
    if R is None:
      return keys(g)
    L = list(g)
    L.remove(Q)
    L.remove(R)
    return (Q, R), shorten(tuple(L))

  @cache
  def keys(g):
    a = list(g)
    Q = []
    for j in range(2):
      h = max(a, key=lambda v: (sum(v), v[1]))
      Q.append(h)
      a.remove(h)
    return tuple(Q), shorten(tuple(a))

  def plus(B, n, t):
    C = rays(n, t)
    last = None
    v = 0
    p = 0
    for z, x, u in C:
      lo = B.lower(z, x)
      if last is not None:
        best = above(last, lo, v, u)
        if best is None:
          return 0
        p += best
      last = lo
      v = u
    return p

  def pair_bound(B, g, n, t, p, select):
    C = rays(n, t)
    H = []
    X = []
    Y = []
    E = []
    (q, r), bg = select(g)
    for z, x, u in C:
      h = B.values(-z, -x, bg+(q, r))
      e = max(1, max(h[a] for a in bg))
      E.append(e)
      X.append(h[q])
      Y.append(h[r])
      H.append(max(e, h[q], h[r]))
    V, U = pair(n, H, E, (X, Y), C,8*p)
    if V <= 0:
      return False
    W = min(U-V, V*3//5)
    val = V*(4*V)**4//(4*V-W)**4
    return val > 8*p

  def grouped(B, gs, n, t, select=keys):
    p = plus(B, n, t)
    if p <= 0:
      return gs
    out = []
    tested = {}
    for g in gs:
      q = select(g)
      if q not in tested:
        tested[q] = pair_bound(B, g, n, t, p, select)
      if not tested[q]:
        out.append(g)
    return out

  def stage_tests(m, k, d):
    t = {11: {2: 6,3: 8,4: 11,5: 12,6: 9,7: 7},10: {2: 6,3: 7,4: 7,5: 5,6: 4}}.get(m, {}).get(
      k,5 if k == 2 else 6
    )
    n = (
      12
      if d <= 12
      else 15
      if d <= 14
      else 20
      if d <= 15
      else 23
      if d <= 16
      else 26
      if d <= 17
      else 34
      if d <= 19
      else 42
    )
    return [(n, t), (n, t+1 if d >= 18 else t-2), (n, t+2), (n, t+4), (n, t-4)]

  def check_code(B, groups, m, k, d, j):
    if j == 0:
      return captest(B, groups, main)
    if j == 1:
      return captest(B, groups, more)
    if j <= 7:
      n, t = [(8,7), (10,3), (10,11), (14,5), (14,9), (14,15)][j-2]
      return test(B, groups, n, t)
    n, t = stage_tests(m, k, d)[j-8]
    return grouped(B, groups, n, t)

  def make_B(k, b, cuts, cls, groups):
    if cls == 1:
      return Grouped(k, b, cuts)
    if cls == 2:
      return Extended(k, b, cuts)
    J = set(i for g in groups for i, j in g if 0 < i < k and j > 0)
    return Sharp(k, b, cuts, J)

  @cache
  def earlier(cuts, d, k):
    for i in range(2, k):
      success = False
      for c in range(cuts[i], S, S//128):
        v = upper(i, S, min(c+S//128, S))
        if 3*upper(d-i+1, v, -c*v//S+1) >= S:
          success = True
          break
      if not success:
        return False
    return True

  def addon(B, groups, m, k, d, j):
    if j < 8:
      return check_code(B, groups, m, k, d, j)
    n = 12 if d <= 11 else 15 if d <= 13 else 18 if d <= 14 else 22 if d <= 16 else 26
    t = [3,5,2,4,7][j-8]
    return grouped(B, groups, n, t, choices)

  def collect12():
    groups = defaultdict(dict)
    if len(trees(12)) != 4766:
      raise ArithmeticError("twelfth tree count")
    initial_count = arm_count = deep_count = 0
    for idx, t in enumerate(trees(12)):
      p = parents(t)
      paths = [[]]
      for j, u in enumerate(p[1:],1):
        paths.append(paths[u]+[j])
      h = list(map(len, paths))
      m = max(h)
      if idx in (4309,4601):
        mode = 2
      elif idx in (1677,3151,1782,3253):
        mode = 1
      elif m >= 9 or idx in (
        285,
        508,
        630,
        685,
        706,
        713,
        716,
        717,
        889,
        1097,
        1216,
        1268,
        1289,
        1296,
        1299,
        1300,
        1529,
        1576,
        1596,
        1603,
        1606,
        1607,
        1721,
        1740,
        1747,
        1750,
        1751,
        1797,
        1803,
        1806,
        1807,
        1818,
        1824,
        1827,
        1828,
        1832,
        1834,
        1835,
        1837,
        1838,
        2064,
        2186,
        2241,
        2262,
        2269,
        2272,
        2273,
        2417,
        3289,
        4705,
      ):
        mode = 0
      else:
        if common(p):
          initial_count += 1
        elif tuple(p[1:]) in (
          (0,0,2,3,2,5,6,7,8,9,10),  # 3+8 with a shared first edge and a leaf
          (0,1,2,0,4,5,6,7,8,9,10),  # 3+8
          (0,1,2,3,0,5,6,7,8,9,10),  # 4+7
          (0,1,2,3,4,0,6,7,8,9,10),  # 5+6
        ):
          arm_count += 1
        else:
          raise ArithmeticError(("uncovered short tree", idx, p))
        continue
      deep_count += 1
      trunk = max(paths, key=len)
      for path in paths:
        d = len(path)
        if 3*upper(d+1, S, -S) < S:
          continue
        if d < 4:
          raise ArithmeticError("short mark")
        if mode == 2:
          nums = (50,62,74,87,98,100) if path[-1] in trunk else (59,70,100)
        elif mode == 1:
          nums = (57,67,79,90,100)
        elif m == 11:
          nums = (13,4,6,10,14,15,15,15,15,15)
        elif m == 10 and h.count(m) > 1:
          nums = (18,9,21,38,55,70,85,100)
        elif m == 10:
          nums = (20,20,34,52,68,83,100)
        elif m == 9:
          nums = (29,40,65,79,100)
        else:
          nums = (36,55,75,100)
        cuts = tuple(S*u//100 for u in (100,10)+nums)
        if len(cuts) <= d and cuts[-1] < S:
          raise ArithmeticError("insufficient thresholds")
        for k, v in enumerate(path,1):
          if 2 <= k < len(cuts) and (mode != 2 or earlier(cuts, d, k)):
            g = lab(p, v)
            row = groups[mode, m, k, cuts]
            row[g] = max(d, row.get(g,0))
    print("Twelve labels, common, special and path checks", initial_count, arm_count, deep_count)
    print("Twelve labels, profiles and groups", sum(map(len, groups.values())), len(groups))
    if (initial_count, arm_count, deep_count) != (4644,4,118):
      raise ArithmeticError("unexpected distribution of twelve-label trees")
    return groups

  # A subset of the available multiplier rows can suffice in each box.
  # These masks only select witnesses. All bounds are computed here.
  import base64, lzma
  compressed = b"""
    {Wp48S^xk9=GL@E0stWa761SMbT8$j;C!1S9$f$u0z8B8=tdjSlXk&ggM7|Lb$ST<S4o6SMjzP0UP|%uEe@)lYk<b1UT*_WQ@)WE
    8b84R%|KN^Ui|3KMKZjwWx|R8QS2tw`Jm<1MV$TY$;N`SQ6eT#$;-YZ>!Akbgx(@1lcwrdfydfpsG&z~)HNThr>lr_0KNa3I<<G1
    i^BfKvB~4YjtZBD(M@dywQ;dNtwg&CAx{3GoV1d+5l~|=2=|s#Lw%={Q|gqBy}r-9Iq1?y==d%Fu3N0HFGDyQzbP`>03m;`>#6fM
    &v(hXQc~1>LcKjr_Ek$?vE4O6WmMu+Z2Un7#2_guq}9Zv^Noi}AW7VTU%vrCawGta%Q^ZhirZ+;=6BpTDxDB4RCw9HEC1<#f1E@}
    6YVo8b{te$s$y|MDJvSRBy!T!z%JUhHt*mKKoMbwWSSOKvX>dkMdvC7Wd|aITQ7cT##88+s98&DE%4G@U_1>o-6{UXNgjPQ3qzY3
    nk8=Hpl)kTFqJ4v;l$eM;=cn8J%8_CcsG!5HmHACtCj}9P!K)%e;ph11P^vF{@ZYH50%yB5GQnNFxS*GOytJ?-Nz(0;FhvaH!1QU
    6Bq;AKkp=~7^~YjDe!QX#aRNMcgY}VIE%G;lM-if>0~E_`Sz|7{0THbn4Om#p+X@W1f8-Lyb2Lf?BuJ9fF&A-8+mt0o-JAc1!tSW
    O(DUvUfQHSMBGh?sLxd<m~?4ZjBLhTJf{BnsY9UHk0mEq$>WTLK&t8UxR5a_#U%}8xYrh3lJ#41ju%!%MXf4#2jAV+hqYVU_;asm
    fHyV7&fS3}UUXs1$EYQih>X9GLW$v)Rc*GZd^X4+xu%u^lltt5#Y~Rx>WLJWyOkgu1@;7-iO|A+MHMAmvi1rVV))KZ%qYZbS}36Z
    0Bk&Pz~&qFD*sxRDq9tiq0X;A32b9(WhWs{GGc9O?m)v{jzHx*5=X2D5&<5C=#hG@zIJLF$Ib!n_$ntcvRPe=G*G(EmExUE|DAB~
    o;cTzF#Wtg*$iZ+|CUcIiU^BTP3}b!qaBD-CLLuZP-&tE5cQ5pMU=a}`umo7*o(QnYOkv^C$&+1XPO$9j&gklt&SVLxYvdL#Pxz@
    06-PVer!28&T|%8!4Oh*jA`!wP0y6;9bc!LY4Kb?nx1#e(w5x{DfUrQBKNZ#(PDa1Vm|mOpB^U3h%0Jz1yDq8?DtSF%~EoTqk-*t
    u|NPdQ30~cLL+(|aOqoe1l%o9auNNNXkmX!(ZjHg_E2rgUqY4DIKQjkQc*jp#!zqw@Y2ugqxZuq1wZxi=t>zylx4Pq=KE-T6EA+z
    4b6r-tc~RR5ief@?;#NuSsmT<l_uX=FJ|WcG>hvp9yk1~uptojsmB(sml2rSRAh5I)jJ+XM)X#_$Q>QD`6l!qPXXA;;T+^zZx_|;
    e?>x+I)IHc#P?fnX?Z1YGv1ED`)-M1>RF2k*C>WKyI&0R`auk`scu#Am1Ho!UKV39w_f?J2@6fbwTtLmwgppVV>~8TEkUZ5=Mq{2
    klg%62|p%b8+?onr6;XO+mMAWLa(;ohyH2UmQ$S>gO*T`5VwqJ#y7g5LubUgD;d5wX8q{I6Sag)>{z<=^F+mO&aCvoXE5SydwTOF
    f9)4E$`NSm?8<=81U(YEPa5DI<IN$Btct2HlVd1%_^JE&9GBH`h>9tHpIpm5Egn+=1J64t>&EIX?3n8)p5TJ0jAvz`VTkq%do|nC
    2D{CF2*IwhiADqv4Z2Q+UXTjtp%^InnUup-U@PP4e5=1gEm<=+c;Ru_f2sRTOU9m}&id)mIe}gwNo%QG<nb;JWX`RT2PXpEv@jYS
    jo#IQ{el4Y(5fmrMCT>J?IGB~G9g`6NWy8@b|n?3V#&kSowq@wJC~#)kx4&!8Yp@x7d>XuIk;?5fLGuFtc9>#KffoOaO`UwK3&(g
    C<PrXoIeFu6z$fv&{|AJeCrHBXVT%;yJ!jD5QN*`<C=n{xf!d71+HLBL)@0!r;)ZVvAH|t_vuCb=n*n8&HXFcJlH<9RT=hb6h;to
    &@fFJdn<XgO#oWgC-821l04YZCLmHbNw+?u(`qi#&NJN@4O;4^G=q}a-B`Sh&YhpfgP`4>7`-QGE?}MNOn_tNPTtP$IoktzJMn*I
    CG4OGwUEJAIUTc=^OVu=qxN?nj@r1T!Lrn0Xs%}5)X2dTW_WrH))hMlPE{?jV89WV4r>|AZ_KeNWjtZ}UMVaF;Ge32<%ZY8xpy#z
    Y>P3}He1(bPcirTAZ&@_FK5PpUS+kmUP@COUDhn5`0&>UZh&xnj6bM?)V8jLYknAoGk`yxmckuCn&axpH1?W7EtMJxu_A&+iiW^P
    YEeR>_Fa*TLn4lzdZ0iuuF&0VznTpH??G^a)?q)7e#w&E`|0Pw+=Nu$2Y+*Kz0wCbrbEewgbkpp>%bFxp>G$0{K$NurNO8oCoq_M
    ?*}ON2;ULvlh0FJyIcS_jMSML`<2xqx3=#?rpE`9+oqG~_2$f1pR2Jci6oxe{?Tyg(}frV!<2$3A;FDC@Fb1PeQWbgE0^@gn~&KP
    =<0=*P?K?_q?gdK#+0bnqIK|s-}<0lqAa!C(1N-cb&eso&=VHPSF?++?_hvCtTlHo@kvmK&q71i!)496WN!P+*f&{8;jB*e@}>0h
    q^@RrGbV%0c#yrX`s1|1tRyUo8rDJ$#3&0cRyS*lDz*!eEm|p2C|Z^O(!&7pKqB?^oQxRoCXBRcgVVcSuVq0*S}y6csrYwUF2U>o
    T9qak+UTqi^wgk;d~8F0J=+fP1m|UCH-hIkmsHC;4Q=11W~EbS0Ut7=Td*FXQ&5Z(PUTr`_}!~Eqs>-U$=z?<_c{5*J+2wEGXE5U
    SiQ5!ShArM3PvvKTq%*o0xoBKgcrE=8|Y+XG4<h_xaEZ0C+w$%wB=#<_sPuDZJoR^gG-=$9U1j5@~mJZ+*Z;<QOLk@8zy)*U!&Ul
    JC1EkUeyWaMSpSXm}RThsW@{cWFXoUwiw4SH__?MnVQaMxEC}2+A0@SQepOn{8rBxGQehYvA&UsDq3K}MUW*IBtQeAVPs1_S9o2J
    mAbU=o~J-xz^rcwcG3T8um~U;g(9&MhMb2DQ?~-QyEv+?b`(Hw{|b@sbjbq~8J`w`IFuAUw^VpkkGVW|<v+AHzS_j{F`}rP?S@0%
    CzvFm6He}zyNa*A%jRR%vb1467sTP#%1&d>$n1>OICrSL?Ms{?7M5~-z^v5Js`XbCIhSe0IpqNAX>Om5j`dNtG)o(TRo@+|f1gm+
    -;M1mPhuT_QYBHH{dS*(<X-%<$Dp3Gskpj2`k&qpsPGW0grNS&F03H;`Dz&aArG2gWgmL~JY^Jq)|7C?clV6U?4eqwc~_>)lT$Ts
    <*5G=cF!l#`m<g9(`;Oz_f68b2j?3}1CdV)qfB5s=zR1x<SW-L*^~tx6y>teR?-!3oMS!0Z6FDiRpDx6OQo?^4Q)HJsQZzE-G6Z*
    `sJ3@lw&GTvL;s?&4U2W>U3vo3Ldk<({W!GnTAQ$hkHmC(1a(=1KM;!I&9Y1^pjub3Mk-N|64E+R|OGbe?VsIljYN>tG4b|QX(@%
    vB#>6w{bsj#tDh)x9)~4rM&GMI7N4cUgIOCtlTw)>%zX<$y&6=T`B)qkX=vPQg*K2cvn}VF1}^`2{@bG9NE>tn#FzMEAQ1D$r<<l
    DV>42#Zijbj^9cYbVwKSGgp3H=yAm5Tcn3|*=KowgCcG2XE3jHkB?<5KzXk)Ox;mVwp?Q?8v?Ch#QKobM4Pm4U()t*o0lu8+_5|6
    M60rzOn-S01%9#3PT~MNa;f}n^-~ucry_HGo0{wp9p@oedMO&mwe`WzU7_DKFp4(3U)ik5L5RNg(ZEmzK)&qrkY!(>aFg~>B~cE?
    ?!hvx&uDyr|E_|)2`f#6jVy|+ZGT&jbi086{Sw*4lf7l1G`JaYU=AYC^gxXQvWy0~9|3|<#F+-IjAdW_vu6Z+SYcI{7fqzB8bm-1
    tg2>hQwCoLQaU{%Eh%F+xe-P=TDr10)8|K>f-`xGbU@2?o~Q1hZ`@m!%x`^~gcP_ZOLQMWT;(zv3mbxc_Y>Gdv*-mxXHq8vb1y(=
    Jv{Jk*1p4lwLX0Z1;`jSoS=0vjYVrce{vLs8tzwS_Ml_x$@$?7`WQuEC*RenwqcXi@5bDJ#z@r%nA>=xRtew?d*Z&2CQEwk7xddM
    S0|I<ucaC#wn>TcKn4kcFb}pTuvs+|E4@I#foL#pBap#DEut!rrE5fD6D&N#5a5n`E_)YOJ7bf5ar)~9a)XogB%3~^9rFGcn`TVw
    pa2VxQoc~%4xiZdBiA26Sga8Ek&H_XEy2Gq8hmFG8|WjVe4{JM#Q03XZfnMYI=21{T6}&F**x7~7qly?tjE;rnXMDE_lPAs>4Z`1
    mJ|r`WMTs<`LOT0#}EPd6MEbiNPafk{Mnm<4Kp=E+tpC*LU9{`!&K+X-z_QG!$vWm!e^yuDVQA}v9&URuU|N~d6x^we&`y}I;dnJ
    a7#>jM*nK$EeA8WB@m_Uq?#&lsNL1BQon@ULTFxALotn(GrbFII>^=u-wX35gl^tHB0tWVB?;3#JQ_DoaG19;;FrB{`Lg{f1NKEw
    0I*cK(ysokQJT8mg19`~1J<?CCs3gu?j94O4MM$oqopdFVb;!~9!KOY&JZK$)-?3QX1WGX-J(ul!niO0bOZyHL~~Gbj~P8+GK3SW
    F3fAzv(h*A`qA&?U<ld^LJzgT(K<<nDt4fue`}s_!KNcz_H85RNAk$_Lmyps$d}R#yp#jb3Z1=-ZzilU32`I|?!x8hTfWAqR8>@p
    Ed`ceTB1Tl<FY{p(`$`2H1p#2irK+sq;Jo$rc~f6P*nDKn2ZCs8Z;y4m4Di^QQU6H#o#|qe8_`>>}7w0teTEEoo;a5u@tzfl9-6D
    4`Y=4-sL!6wHHx)>ylzkbfQ$55ZGRXF0^0OF4?nw%Pqz{gLE_%(^0IMjD>qrTEQ51M}!{Mp)-zhf*Z4fX>rPx<vS`&-_rUFyh(v)
    q@!~YN2Jp<a>~HG<o!NXK?I&_Kj4s;4gGZsgAm6NQmA5GPjqGezczhil5%CCO^lUl4&Ho8Zkt+KHI?-GtOnQhKFObOxZ$qcoqmU+
    QPhGWjbD!(NQax!!Cx8G%Q<qCZ1iT~{}P<Fq#fs7DyunXvNK>*M&)d>N)f5Ld|s)>G9Dg_6W&8Mz!y1wBc?`=Yh`#ZlISA%#hZqx
    sDr|;*U+;gKq5{X7=v}Q^XavdSY8ib+fDF2eMEC|Tcwqda=+yeXz+(Q%<^%{=~S^d*+08LyA|G<tLo0K6YIi7=K_)I@>~GP7gP#o
    W1`GI85{x-2oe<9gIq==9<M`Kk~K5sCF6x9jq}lZb{mrGAt$~YzjIqdSQk%ML2V2BxJ&khPa%|w%zfejTBha`wSVG4gQ|uLLZW@E
    KaHU_7n~8rQ)nv>Ez8>R9XvqrEHsHZ&56;flI!Or-WYd&+t;yMV!=jsYgB^u$}x*$U+RhHOzHV4lXVhQNoicX{KqevsZ;{8bs|J7
    hMrd=KGS=hLX*LsJDkNqbuH_70o%0>RiHjRNH4N|2^`dq7dbpF{GY2B?TdfdpzYneS1AF;K-Ems$j_WNX1c{x?Xd3<Ge8+V7I`?%
    mE0#uNDfXcy82c4lG_hB|9Ha&E=3O43+(~0V8*@Sl;U$gD}qZmDK*m<jh<=)9v%m|1#--j{3&v^BydsN=U;#5sjzb?)R|h^$pQ8`
    gRHJW&ACf$qYGPYFhhKlgL4_t2+2dns}Pw-W(R*nu)7os`auSON>%IC^RmQ4VIv`3<jg@3rw5$Z@58~@bJ%cV3G73rWbHIJm|iOy
    9MYX>@oJAVXk<EmXm>H=@rZh@KomZ&tnH<02#a=kzcd6(GQ?DMf5swzb%@n!-&ILffb!3mIl}|mKjTK+CJ^8g?K||--wc*=AP#o5
    ;ujml#KF&Y;rX+GG485K;qtmH6>k{s?JSX<_A<hyi!O!S(3pM4jbs;SMU_nkCWSlhL>t?dY3oa_BbgH)75$le5Zr_E*6Niv7%|32
    -#t<_EDeEyf@P)t;7BPnq$o_{gh>tROJGvIkmUeV917NFgp&q1)RB*lrU}#6#Z{Z4Wr)_o5x*Srh5Po>B{EL(m`5NPmk3N9Yht0D
    8sdE%gL4{Rp&@Y+XOPNt7#9XsQ0bW!MjPdlY%e#F>BGd0^~R{2t+i-u6v{qRRpoLcW1FrrxckWX?N+XK`g;O=7bvJw0#b0$J8+`l
    bVN|eK0~xwbux*2NMJc?J%UNUmTLVE`QrpjpR&0}n9rdMzRy>xc&=AxC{Wc97SbFO_cL3Un}M7^U#BF6UC5%ng_bq(CH=~RCLvjo
    Icp*@K?1Zq#vA&N!YD0^7Z-DlQLh$2osYC;Ic+HarJ~%03m9n%RRv6$2dNx9w38&L@YR|J$z#Jnk|2`jF9Zl&WZYXV+SS(y4vFq6
    oOyxS<<4sT)8a|GR8Xv-zL(amw^D;H9Op4HpHD{^#yU|xGVAS#B;9Ms@@b`kJ3PlFaFHIkE_+*c7PBjrcM;(#(Ow=XiMCOjm;+nX
    Cy{dF(AMHwbI1>R|L0<JzGf|{uA*0Y_jyLVt7f7_YJ)B{mvkOgdJElPuPV$zxLq*zc|{#rSZtD}(6s~*vj<7G1!A!8+1`)=8=vsL
    qZ0WHTrlGyIC4EQK5V=7>ZZZJ?^6uS7R<yt6?98UqUj6e{(N^NkixKe5(!>$u~i`924ZfUDgI-KW||@~CbcgCE&&p};<4xqPBr`q
    #5K{#rON3>1>d4=6@(g6g{I5@<ZdO_4qvotfxPEJU|kPydrWm$j{_?+rB=~zd+winBpZH`<FbTV`|rhNLhANM43j4CTNbvjGa&)`
    fxEWmwt*Vg=CdTY)XA?;8v?^}<dsbkzSa@9hBY06$A24`7PMcpVRsnXhBNtuq$&9nKaHpEYwT2+b7Qwzm0)a=0fEcG!b6famdT@5
    1S|}(y}841N!SZZn^LMR<*K)qUGGEM-E-9z>~IZ7$jzbCF-gqxzSYDsRWzD{#t(zETjWUIi7^jsR#-mts(;>i|038jQ6OS1(FtjM
    ETcbN0v+T^Iwp?}NsK?l0%Bm++{#v*2Jz9IM;^h=kuC=_8Ce`Kz02JxY2Fsf@AW>(9Pi~w?DKO=%my-2|H_zF;`@h7R1JT!^mm|;
    ak;?yczSGL52F{{hByI|cGu#>46x~^%>Q=7lJWB>;C`mqh@0*OKo8u|3T)x_ii%O7&BKK^O~rv-dm@cs0Z<Y(*|@EQ4)Jm{dEC-`
    HdAhp+rXdHKSWyr&7bt1aXZ@*HufqGI?17$dZk|j%>`SVMIx0%CL?T|;sQnq+`)7NNDr-89tZ3p-L8RP-k%gu@8zGv-SMIH4^Roh
    3}<;Z<JCMd^qZd9G^Nbirzh75y5_>Gl(g@|$a5#fm&~uR`{j$1x;o16vO}P?^t=(~&fxQ9PD~x2L^wy#clweS>|jjYiY-ZS=;}fx
    L4~_iL^89k5ZJl{<?9_P%8qP!DZguUrRrDGmf8}8{dBRVF`W5|`dD#u)h9s2NREAHe19{(+1nqpDBIKZVu=42Ot(E{yIabcNwW{<
    W(aKVM06aT3(QBZutu-1*P?wN9IFb4e!CpBor$uIdz*S)|7g)ab}eeyg={ytA3a`1q3xMf3t{-C1_^pzv2r7bl(!yQZVY#8(QOiA
    TKF6Fx9R|-L0Z!hg3y$HaiXV#z)L-B7%nTJNICrE|5zVC*+Uuoi~94CWplcJB%jEmM9e`N_g~$|iSg-cqO4<o&FIrY+*jkCMnq1T
    Ys*YaQIp*rR5V?>umGM%?EifZ=_Va<(_}LDr5M?n6vH^dd0jYB45J`N`b1Mp!w!Q2+&%?6<uYE)aoK~BPjV4wB>d_V3b#lCYL-p?
    F8MzMeYaob6mRA|B;a-lhASHa5<S>tCx@o8?J<a=H55RU7R{dOlOc9S{zt#qC9`P5W&zhgc{sq!OKg{Pi}QOCMQ_6I)Dv4>6Vfe4
    vMaAWgfXC_dltnk#30{G9K^VXOg6}1e1UMMR{tEd(H>R&eC6>0l8`%R!BH?Yj%XBe77b9W5eOZ_?N9nv-&fC8E<7x7FTo2BlC4(j
    cVVKOOOf0|EW}slLOcId4wAgW;I)hXi_a=M(ZYRjKZC-yy%ru`n}OXLqa=M{>w{38i&!De{J5lOoAi3Og*YA@*ZO>Y%wtIJAfn$l
    u_qr?D^V<BS`9xG)V2UAaysC(D(L#q2QQUYz}i1yCwTpA-7n?5k$k42_!e#d?sB%IN+3lU%Jqw(UE4c1Y5FFoM5zaV%}2=90Poxo
    pH;&~wvZhz1`2h6j&cP7>XXs9BQ`vfeR)yqE3oxh$X;LRs_2A<u=EGpG8BYGg&r5&zn_S)eWsV}YL?7~LIc8UTknsT462zWOB6o}
    wXm|Wn8sU|`eK)XTFgy9{j}OW)WEwZv_I!pfhh?m={Y+>Em8|!DX=#BA&KcXF}<!b-*{K6LZbe=QgNa?YYk`M>(WDwLc~?tkra|q
    xe<Bp@JJ0}c#bN6aRGQ9Py4Khsd;7hg<2~7njv32MNaU-dwMk=+J!0pj(E^=S)fY$r<>ASxaSldG!z3sf|nCS3aIFOQ0nb{ZWHu5
    -Un0S0(gJAvLNgTrLB!>zEVretvham!8|b8MH|Abw{*PoZI`jeCyhp|-1>lSTXq)d({76i4Vqp~z!ZJQsA>l?Z;CZ&?basiwYKx{
    #En7P>jmQ`%dYi`Lq!wv{0MaqY6rTP0G0;KI}uq_7{C1&G}_ImCJ`+mc7eUgMt25={s6e4od$RWw6QwcviR9!gpv70(hcaL@hULj
    )RtTLT74K}I4gxeIqNAZ-TE)-sB=$fndmRlJ^~B&nwH#U%tyZ>%B&A@OkS1FzYItWi>?)GUu?#x<mqi0N`oFCT!Ihd7G;VGIdq#T
    Xae!pc+l_p?kg|HNRl*f&YUk2b|MRSe}gKkLX0a%sMgWCTe8Q~5&XM%WMi?EP?;v>UNla#R&RXzbp9SII@D~zAW4&3+JYTsrsk)H
    P*~oYuz15<cl!CC+9Drd?(IZNa2>0|4r`<t&sU6I;wY?$Qkj+B>kg9?jd|)+43jH<(#Nf(GU6JPdvzpDF_Jaw?V){KssFLF;4t-Q
    c;&%~T2-?=;%sw7kg4g+RDa$Q!o;_RBAJQ)DGPA!#}Vi^LY^kB28e=Tt2^~DDOLNzJ<|8;2GE$Hr|o4adJ?y)DIJS4;7*XgEiKQb
    TyHurZ0!~Eds$MMI2jSGK?aJ3yK=Y-4}2*+f0=<fGKJJ~JoZix5+*-8zsn*xH`@4AkhrRaf;p(~Xpm>7D;`>PF`96ED&&7w3+_bX
    &6n6*4!FU1m9KG_zqv(nO%m}Oh08&?FMKNkc7~^i|83$P6bF@|Qi5{`Vl34zxe^wdbqicY#R^{G$?2NAAwmDJ@j%4Zo;F}=1TD6P
    s@bAZ&wb5;y|RhO28R7UQ}%N*{x@>);`*G(A|z_>JLBCcYSFf8bKxsYYoD-at2ct~;G@~U;obA4>9ZC;`s!bQaLiR4`kY7c%`(8U
    (RQht#8?WCgByo!1r{vkU7pI=?qKWChB{dd^QGlbbKf?5(EG5QT!;Iehx7TxpOQT9?X0}hXDIS7Vmya<+f-kWW~Io3<f2YL40*O_
    zN+AiIpys_>=eq(HUc);oX?PnEy(BfHtcaL&<H&$2Q*itDLK#ytVwIGsF8v)pNREZf_9?Vd~Yjd_daq^0lQSGvsHUr`Alj8RE4Qm
    ;cq@wZ6W8%fiu0m9rHXK5FOQ1Yfpy4S;r&m!XC!npkH7G?B)3+f@3jkYN=yP0Zqp(ZR#5aW-?!++-7ikkA!@cO^iJUEOCIc4F6Zb
    yJcISCWTbS#c9&iw2=D;4_hwD3-X;m9{-4b8ya3VA|C*P_O|EfWQ-pMY0PN)AI(ct-kyS0i*~aF(BBcbFi}q<RP&VlEK3nrx77QG
    y)EM8n6QsQ(3D6=#9DInIpO40ZrnCud5EpcW<0Y6(#aS#e`xL{G$c->OBP*A_k9D7mOYTXLKCu2c#C_e1N0FH_@t$G=XTcRRJ_D-
    Bzg}(ajn4`m^-^#@hnbc^bEhJ76MJtQeQr6LcHi2s3L*FwK*9u6$^Ur=^-$^^`kpsY7Z8Fg)giP`5m*k!!)IY`2?Rp{}dpJRR6r-
    O|+F!b;kTdx{W#l{jC&<kq>x@AhhxglywIw1&BkefA2*`Tj+DdoGO+vDSe|EY?_<Pp$)={M5SMMcvzo>vOw8*HJNVHSzBcydu!IU
    %^;I6+1l;BJ4N4Q)lFkE7D?!z)nve6AE_OPnTN~5QxrcXN<6c<z!u}$>htM~^Q)%wL<yw;MThkJzo+QlDNX&8FYfwSU6fe@d`F7N
    X|-0{L;1XeXx4)R)W{~xr1rVcuMOl!RQYUqIJ|@r&t|vh+y0=#Y7DI@CDOg(F}qigOfWjSx9aw&m!sg=Bgsog^Q?I_hXiQ;L!a#*
    ;HCj`S!>F>-@MBj7+@i)nyOZ;y=hQ-FXE_WJ{60gcwfI7kfTmwk)WV1K%zx^M|%6Vz*K~hdshh#_q_flE;1=vXdPA%=ilyL>1nvp
    2Kj1Z2ET-Rn++t^M_p`b(=ATbWeF`wEHSg<M9gxTt0+Jt3JV*r2PllPX&F?9zkV-(T;pO)QB;SKDSkR-^5|ZWLyz%^2dbR3(k@Qw
    !nvme2@wL!PDJ;dr`oEX0qWSbp$VhKrAd{~r^c_kA`YvZ0?Z!#@}@&j#qMCY!h&2{SdEMAAX+KG>6yiE{a(D&A&?OZVpsBw2HXWk
    c#A|LZ%hp3TL1F3I~E~%JuNH_60H&(>sLYfsic$D_@i95*nXzr0B>HG1m+WW^RYJU0G2dX)yhI{=jkXq#j<*JSW02Qy2*^Y&MxIW
    TcZmS4*|m+8+fU}P)*WfVQH#7%5>9ze{|d@1QPvyu#6BZw;(G!Ix3D&YV@a2)YW$${CeVd+I37A$3CI98}2`n?mww=OE5*&Bj>lh
    cHrcK_f(T)kg8D>rU4h(Rwx3K>3-!)c}mUSnqaJ!dqOJ#&Ed@__NTwteKFWEfuwM2VIe9!pRCV|ykAozCX~}9NwmjrEwT-}TYVmf
    vhhKc&S=qLxykF4`{_iq#+whl0(5}iP4tioKx^OJ=>>o}U^gPI*3{IG;5=ztXC<*($TzADyQ)u+HQ9KyA21K$5T?IvS|Z%wI$)(j
    y;&t6cDbt4hGSHLK(n`%{n$+0^Z@@O+6(8x7fqpkvfLee-m`;2+Ecf8OmEWYulnPTQx1k4xNKjrPv0ZwjmRzMDkZ77y=lFDFZpPu
    3heIF9+cLsSvf-T9DKk2sGRbR**Wdk?Xq;a8vhjWy&5?fo01Y3(3nP%yz5oHV4O>GQlKkArvjN1RngQAMnku=dK#M2;0)QyI{44u
    8EzTe%oc)`#LUBJWqo_>s$Rh~(24S+#VR*NC8p5Aj`1*v=Cwg8wYo*BXOw5RGx}vvrFLli>FJ(i?RkX>O-dL&^XK?&N?}BNVINJ8
    SjFCUK%P>nE5m6Ly$xi8c2`Q?=hZdpZwyM0x??vH1O&@Am(beobKr;NW_}1uxe(BPMEq*j`0V;Q5dZ)HNUUXVd*}j300Fv2ocRF&
    C2lYKvBYQl0ssI200dcD
  """
  masks = struct.iter_unpack("<I", lzma.decompress(base64.b85decode(b"".join(compressed.split()))))
  selected = 0

  def check_row(mode, m, k, cuts, row):
    make = set_B if mode else make_B
    apply = addon if mode == 2 else check_code

    def rec(box, d, gs):
      nonlocal selected
      gs = [g for g in gs if reaches(row[g]-k, box)]
      if not gs:
        return
      token = next(data)
      cls = token & 3
      selected = next(masks)[0] if token & 32768 else 0
      if cls:
        B = make(k, box, cuts, cls, gs)
        if B is None or not B.valid:
          return
        gs = tailcap(B, gs)
        if not gs:
          return
        for j in range(13):
          if (token>>(j+2)) & 1:
            gs = apply(B, gs, m, k, d, j)
            if not gs:
              return
      if d >= 23:
        raise ArithmeticError(("unresolved path", mode, m, k, box))
      for child in children(box):
        rec(child, d+1, gs)

    rec(start,0, list(row))

  checked_groups = collect12()
  for (mode, m, k, cuts), row in sorted(checked_groups.items()):
    if debug:
      import time

      start_time = time.process_time()
    check_row(mode, m, k, cuts, row)
    if debug:
      print("path12", mode, m, k, len(row), round(time.process_time()-start_time,2), flush=True)
  if next(masks,None) is not None:
    raise ArithmeticError("unused mask")
  if next(data, None) is not None:
    raise ArithmeticError("unused path instructions")
  print("All twelve-label path tests passed.", flush=True)
  aligned_trees(trees, parents)
  if len(trees(13)) != 12486:
    raise ArithmeticError("thirteen-label enumeration")
  return [(i,t) for i,t in enumerate(trees(13)) if not common(parents(t))]

def certificates():
  # Numeric choices only. Each record begins with its two-byte length.
  raw = lzma.decompress(base64.b85decode(b"".join(ARCHIVE.split())), memlimit=64*1024**2)
  pos = 0
  while pos < len(raw):
    size = int.from_bytes(raw[pos : pos+2], "big")
    pos += 2
    yield raw[pos : pos+size]
    pos += size
  if pos != len(raw):
    raise ArithmeticError("incomplete certificate")

ARCHIVE = b"""
{Wp48S^xk9=GL@E0stWa761SMbT8$j<HOzW{#^h7Xnv#ZhkD97efh``f!>ZE=5?tc&2AnR9<Y&I@2ePiWEnHUWI+B6wWypy;~gUhETCqM|6qNp*ghCX
wKx~=>@BIgXNO3JTDtRM5<3_Ww`t?9OSjH(OS)FubDN^niJ2ar&md^a)rdy&h{*fsTJ>PV*e@#82qeecr!4XJ9Zt?kTAC}moh*J*o~M;hb)ToL^~vR_
LnmpUsx8y4YC|U4zs*Q6Bu^OgamXm_VYa29aF{+z+26zvb-Vkyg+gt$Em$lhD=3VjpNe3mHXa92T_5)3RHc^GoXndk>V0?0vAO*Y)Q=@Vy6g?;%vvo=
Ob2nL&4*)B@mWES(_DBgGp(7B?zXV{Fi9Y(tE@FLFDEU+=Pi8HkSpc=b3{n<2rjsCUB5|A2F9pJ1D}>~C<k-oq6~^P`D5My4SYlk^ZkSbt;WPb8%b(p
lJ64enE?Y7)8M``>CyUcO2Rn+EUKtitrr=t#YBx@u<k9l0Y~y3zIRu<u8?Kw@0vI0jt$F)sz9O`d5@&f5Zz9IUB8_ak9H^^2@r-MVB;tVh&1n<P3YA2
)i}(7pm3YI`MF|vPx-Oh*5G~L_|Wp}+^CAvGMJofcKWK~U8^#d5-H%Av4lporFL)eu<fDweppRZ*I9%v#QK_F@P;TjC$5;BZueD%wQzErmV~UOHjxJU
d#&XvcSarS_s^YR{$bz_&;IqT_I(u=hLGk7u$IO02*J0-7+vvbXf7D)%+<n<VSF)}u`3o5Um?f`uI!*Un_2F#bvEjgqcQON))|j`g@g~{P!=}QJN2T5
%~_%JR7tCgJnF&7oU+mgv$a?qm$4UzM%K$j&)CnZkHjWnHvLfHKF<mDGAH$Vnm;zYWO$)FB_Cd^<i`6%824fz(n{v*wvBaTjO=H~&OzrIg;Yg}jF7B>
^1u=4j`9sGR%O;;BG>=`3i>BT=`c$Z6Yr~vFfLCsy*CS*e^FXmWzn1wJE=e*fUuta&1z~LQI>B97Y)Fdi#)Yc$(Tf3g{jZvCu!vIDM7k31075iw9(ZW
+pk0_!hqY4#5y5E6EcK=mG6r(nRGLB>9?EF9e$F2`bVG+fF{j+3v7)16p)TjS5mnDVJJrzOp1Fg#$YWYokow#uWyxEy`OpdC6C}@w#Lnt!4UER00e#E
tHEv|?Q#+SBY!I0(ptkrmC2O0c$`*TK<9C)v_QKcb|U#9&5k=E#7&#{>sV;z2^gW1+&#sYp0WbLhl^%oGe~EoWi-gYhXWKlIKN&f%bcV2EPKyN0}{WE
L3XP&8Tje<OM{m%fLFq#xSx0uxXUUBfVm5ho0n|$V{3;S<%Wh65AZAsFqW{=u<FV!_YG#KE0PLA6Qa0NR{%+5@?zPdBxwlYtIdi>awUM!u$CIa`a<T9
{-FbxD!)2fBkDOUiQ2HT#P8*b<HM9Kl&Q8CX8D(kQ@rvckA8E|5k&7JJWgIAgf<Rjde38ly7)M0B7P;<MZ|Sa^u{NzhV^ZReRlNkNCLO11ogr|B70q`
od+19CQTLxe#^)qY<6wjf{eDwGzAh8z@>*HIBsn6g54RrhN=zQgk=TyNo?+a)IVsd8G<22H12s$6r^NOgo=A4?A3i`ggw|mAjg324Bs0gsVq=_k^N0T
7~)nbQP<Yn!DEHEhUaks#8LD|xFtzNYz+{ZXmU3^y=fq%i4@mjXmsG*2+_(aLzdwY7)PTB8t8=Rqx_>yieY7-wKO$+oebd8b4kUS9|pd!jV$Ds!2Y^_
oNVQUG9Fy~b8*h68Sjzp-1A?B^||AIf1z2H=!aEDU?fhz`x*x1y^pOsV=<J=xiov<0Z;Dj;rL6I|6`<-d;4tpz1U2ewB&VFPWsc{0?ofgN%5JJO=>sL
?R>Gv^sb~_R0O5}O*1|w&%W#m;nikr8o`cx&R3s`72qfNy$sh7U=M;MS-uSiHazrGQW*OVoIEHN16DbASb{WzoFo^<Jf*nlX7=!Z8+5IR;PY~(-$?tZ
(zJu2ewofhi=aupToi644SAq6_V~C~0mg@-6fqJgtUePlzk62f<|&7CrARZf|L43Hc`i{9ErkC{r;C_PXJL}#RPMR>lm#tO_aU1t;NZZOzGN3Jjwr^L
qHg6vPJshld{4=I_h{geCnN*@6(_v#MU+^PFn$>U`+}%l<hASMiUvVPaj<N4qC)$+1i<TAdn@J&9V7O_#aF)k=VWNci^GNCig3J|=`xpNX*G%QhHj_%
%Sk-oH!N>+&7KG=F54=iC$ZwDGD~^Bx&@_+iqez|XBC@c@-2(F#Rc7<ObX=a7E5jA!yCH${}d(P2EU$C6NS3uEVDS_1Utxf!f;|8s1g)r{=XHSqsiCN
N?S05t<F@>iBZSY1&0Hz8|_3oyR)8R7K54S`o<r5cA8Ju+s|Ly8w=G@U+>g@_n7t>?L~2Z(B_Vj9_F<zMg{mX4$(UX_L!Kkj&)Fw3avS^P=V{~3kV~-
zUjZT|K4!RF|IY-pB?;>M6^Dh#YvpyO0#|!B3pCz#|J`4Jx~yTwOxjwLCG5q8tVfsyf`dr$AJZK--W!Ay$jO4!ll3vDy3LuC~<s3qS?LzF?o&MJHJ|f
VP5ka-K1NfDB!C}4BA`4BZ=qBJPd{qR7yLILukXdm1*DF3ahN>ZbRMvbq+Q{zq!$BHu`n!<}m7*92z_C4dWi)Koh8>SxQcZVQX3T%SLP=q2-<N(k#?h
KF*^A50ULs%%cYwBuO96*ndwQ`@`LKS#kWgNTSZIM3k+;hmlg4FG#m%@Qv4bzt#v(OxSa7t?SIpQD`kg9Yf54ycBdDa1jV%#U|g+Xb4soYG5dwpjNA#
c+Fl-=UT<-7N2r17TV&-gb#;l6SHX&Ydu(Wos5InY()-;q&sVe5Rki%v4M><-L+v;Q#`_*GT1F5-vH^w(@Uer4V~b3%O<MNX3G_;-Z3zRlZdJ!*51JF
(^%JMsWIC2K&=Z<y6_1MOQX7iY~12}e^2Ib2!q3SASKm(acZ_&y&3Wf4|2;-zh6GA2jZz<vdFY4t*K5pO{9Z*JCZ8)UM~b9FmaO>gW;hE)^qOzkI!ne
i;d^0lw*U{3Pbkcx^60LEz@eI)q4H)@clluAyMkvU7FSIHeM{^Usa<6JMq9jCDakz$Pqye8u;mF;}j*~w3vf*O@uFP(qiIh-4#}n;r~te(o$80-P>5Q
r{}O-sa;shTyq;8f)ec{|8(N_+rVFhBVufYtfV7P_d%dE%L6WKV@oJVi$uo@;woZ7{n9_qMMd-VIF52PYuicgnV?3mLt+m>xUvg05=KJI3XNd=OZqpE
9)_ibXeYh8<a(-mrCxe%<qz&iFMPI7Ilhpl0LbgpDQTk{<7%+Aj(&glUFWooaYWkzW~2{<*4b)7!IHB%F1xM8xl?l(NYj$yf6><XfpNF}@y~M|)LlTs
XmlJfw2O>H1Ai4!)Ho>>*LgMIKbv2YWtM$NRqYhpm%o6$R%nj5(dn<H)f2-=7_AFv3MlSCR(@ZM69ySKpryehu(nf)Z=yiiA108JwDH;2xJ{05NvvLQ
x;7i{7T<nnM*UZ(Qf&TBXTM)2nNCz$*}K_<2%SL)bhX~Z!5ZNeAwX(BT5^U9Z~n=>j1TY^Zl6d2V>&eyRnlAVfWh{Va{H(OnzWM;9y8Jqc1fZJXS~ZS
%(T$nBao>scGg;!$TI&X2%_@NiK{6o$nwN8KBRm+WurwImh4GUx46PSZ=bv(bnRX3+4Mgt>hRmCk*2B+b9~hHD!o;=4Nh=B$Ndd*VN&(3qeS7R_x=Ld
8B@p#lM8!~naKTUl~~*qE;r%BcEl`I35Q#2G}jPfTb`Rpj<zN~mH-13C~+U6EYtG@u#v1}@3W6Ux~1o+m>D9@-#EjtxJ(LY{QuAkN<mHfWG;8~8gK?|
o6N7NHVt#fH}uc4D!$dty0zTV6=E@&#B2QB5Oz`y<lMP<-rMfCaRZ^P=@FZXS@9YBbjzq;8NIrzX4$i{40N%LF(@?7<xdRK243FK@zYkKo9Y^z?s&@Y
Yz+(?cpe0X&k&Y%-*r9_&`Tu0g^-s>pQCEgrGbW7R?JxOld@1dX0%f+Rfeyk(*H6wdXS3DaRSqNe|4k^LCowFyCrI%()gj`UwRU;AwUvTu-l1CCmocT
*#|z9nU&D$thgD@LyD@TqFpKyN;3Hs_Qjvp3|sIsA52@#T(02uUD83cgFz^@Y>n{IRukNNfmhgYBN)Lg55OGRkaN`)(hZcWItg11pi=(m*dpn?lhLG~
7}N2J(M>S4#y%lDcDU0Ri<5N32j_)k)rarwkz<2aAiy`MGf%YTZ!|Mn;v_gsjI`%dYu6GHk(p^$kbl{i6534$TL!6y9n|9Esk`(2_HTQoUDhnKiXn*w
*o?5y3G8okZyZ;BhsnGQ_w?foG+5Vv(WBy8iyM~~);5V^l|b<g8kN<0u@W9!55BMJKW70<6K6r(VHQbh8$v{HglMBrJdiXnIU34$psYEl@~xPHxbZPq
rT@x;iionm^y7gxxjVVkX7j2xcqw8s_KGZhaaYQy;JWT^{>UhkFPl<J?L6X`s1+cMSqc?kP>N!o+m<%eyDE}1sZN4l%ozwLE!DX<6EhEl`WMoD-^_68
wlF?IIOnKbb30(vr_xM=x}!`tZjT|X5Nk5$=r)<h+dz;$p&G+OtCWlJ8w3jm-q>VQ@CB`d_vfE0g4{yfO@pjVq#uKLtphaaBvF5UTiJYujaVzw4*M4r
^@poaCgK&HKEH$yFp-3r?+bW3L0Ik!Ra-!Aqd|oJwiYoV=~%VkQI(4r?#nz9tm6EW(^$pY#Gomr6l)yOm<&Ve{O$hA-M=pB?eDLeknr-e7OD-mt$guV
A}+EDx(QkFvKqII#~&X{$x_yCF>SI`GF0Jdgj>vCf@J8hG^F{Vf?q>M_Z&5AW#$xRKdvb;d`TJoD|a=xfg6645XBCN3GjVDo37JL`RZ96G_qzd7V$8F
-4c@qQ>wh~nqUc|Xl#_yjgs&J?nR*T^3*0mUv?fF^&NHi7%jPAN!W@s1wm1@=VM5#(kzB2O_N$KYW)GeFD*wvBD@?&;->dF0dAngnQa`g^rpl~8T9dz
6Y*TiMI0!XqJOwaQ$6Vf_H^d@{p=I8+-Y(S(PD|pwPP6F)DGS4EzZ7;!MbL9s+j7a!~cIN;mO3{<GfUmGh(nMw4*yq!)1vzOq(?co9C`fJ|uI9lHpiv
NyIM{8+RKtc*X<mMXppx%C7SRuacU3N*|_Xf&u1nDB(vuj~6_sdbZiB941ujrU1yYI0Q#Kr1r@=uZrcw9A0F>5lMqdvrRqvtH!b9z>(M3(|*yb;)G5E
BSfF9q?hp*!hA)SRDdDEbh68^Q4vpUmJM_#zTjvuZdzeXgk_wTqsOLYjlK-&zAAart>e501cqP8qeqwX{24r>ibqKk%?UQp&WBe}FN-x%U!`H%K4O?{
C!^jX`AR=5md%X3yYZW34H(8j7%qG71!4NE5cLRM1;`~EAE4tz=6t4>bRn-&y<5UgV13P8KFz#Ag0)Mo!ifhhPjYKP!G{;D+M=Qyd7Y1ANSS)aogVUj
|8q;@DzhaxFCMo1-H}ER>4OPMm%heQfZGmey`*~~>LQwo#p$S<`ujfA#PjS3MpVm}yl9oh3@y*A0p4Xq$HowG(40w_wi8slUH?aL0e--`_N|JvtyC(d
j6Ra-gtWZEksqE(tCplgh^N@upJ;%>c{$%8jw#4dp~$SC|5sZ3$er-=x*&&>sQ59@i*rt2)T!#;FyS{lnn0qG0On&4&=$KO2(E*bVy(?zXmY-Q?S_RP
r$bR5astV8Jk|}i1lkS?JvgCzfq0}h$9t~zvTs1%`)sb?EPs|H@owmBbSHNX1e%7`DqyLN9`r^oV5F*X$*7|@u8|tLL7rSKORNa<%Bk3*37`}W6({7O
$6IX|>0+w=^>?u16TuTDi?L8x(m@<El4ztH%p2l4uXsDWF|WX`=yzjBQ}CICL|{=zk|Js(c?Vf1(Dm4$Sma48j^Lpg3_Z&#uM|e3XeQPSDnoUn@rxMM
9>BVaI<h^AHWq)C^Svog+zj$5jm@VabZLQwA#Nt!nQg{h!766IhiEO7xsI#@O%~749Q{Cwi?yz;IvE+FfREUkj#(s(<9HaMuSJP`*`5E~4-KZ#ZWp{d
gQ^AJWEX|NH`}j!kuu2&5&VVty;1ov`ex<xwODulUJ55W5T{w0H$!>7Dw7rA!3$0_1Z4;E;*%-#aJqbs3)W^EI7UC}W4mWIsuvF;Sc4qp&h2X8Y|zo?
n`Uc*zh%Ma#j3jjG1Jc;uiUu_IjTM2u2nX7;gmqi*VE+#3HVWrhb26uCaq6xkj;9&Cx@q_$ai1ZDpn3~rD_F7Ks${}NL|gJvUBd)Il{um5#~sRvf`if
3<Qzapy1+bJj=tzx>Xp-R>#ygzlAm_bRIU-!#tKCOh{$Z;2K#-3iY7)GFo18=VnXo%?}k$3D1cOh+tdzj)r%0Z`~$1S_<)V_Rk$?O&F+hB+m2$-KH;F
R4IJD-C5?UwhGCvo02U6Oet3$=S@9US^%a9g{4`jwp-Ag&98Nw+!|kl0T!&eUMPGUJVNe9@cvq}bB$*1w3qDtCCy73I*IT-xI3B_wK90M&s_jr4En5p
KZU*R*bdnIPUI9k!;=6h{&iU8Zy!S&%GpM*^QK`GZTb(Fve-$<z*Mmp4y`CjAzHkBS*{Q+UEiq=e*IJm^^(vXk!3AbT!FoupdG~!r$9N%^rUH#?ay95
rb%=BcH53EP>NawS*hlHB8?huUcvi-Xr$&NzE?<{Iw90}Y#rrY`V+5K<#_spptd<?W=K5_dFlIxvL&p^6<iKe-@S<FsQ^&?89bNzvgcV{hUeP6Pa?m7
QzI{d24tFM#iG9h<dxbOn_inilRM<iP~;X6sN$t@O;murhXF)}qyS#ovm`&mPq+VVI<3b&i8TKkQ;P4^&$5FqY=A=n6<Tv_>LV5qaSuM9731BLhU4fP
c(BMIHPf6Tw^}u@`Tg9!N5u9e6oEL4_<CK`_0p_yZileeyP8p&64*<82D~{9z~(6Lb?3x<i5+tkHjJvFLOkeGA#2Op+S+GaLLsy&7(ecOKRGpD5@6(N
Gee!MV0%A)J+$|Bl`9uDd&Q-@+bjc;fg&mVV&L8QsN|z>JAWLI_?7v@0El|wX)*G^+gQ(46Nz6l=u1eP2G9QGq0FJAgY$*rlud7Podj`}gXI$j{%O=-
+mEIFP;<H&b4H7fuB|%=!AjpVZ12!PLPb-N7cB5Y#Q?OxkYhb%#Qf=|L6sJc(OP^4Bh$P&bB+6O0+ak*Sb<Ml!Wf<>Ir4h73<tWAW3~YE)ot^_MCoGg
!Bd;?d57_(xEtv_2_jlAjz}X>zJlrAlni$J8+kZwLFgdjBg2D(7jPW6CA~m_<$&`$kLf4ykWIXzg0fNe$MA-g_8x<&ZYX8*DaB2I-D?w9yaLp^3|yiV
03v+IZ6!#HTB-O5bu_yQ!Bf|VU?m|)82Qe{!bHj9*1TCao?cmXwK}uY=YA=uz46)NzGF$V4GIp36!CKuhsl^w<k>gYEvMx@sfT32=U09{%&4m45slKa
N6B;11@|ftBqa;xxBNji@OZmWaUf1Qn^kiXD3#H^$tT7)Tvf+k==(;^850}KPw;k~#PDtT-x<V}kqSz}UW^K>sZigWla-;&;rvt%^!>ShOts7RzZ1jd
$RAH{X!awZY1Gq%5M>%<Yw?amuZl8`jn_}><NutRV10En*98#h$oFVcNfXhTazR!DEV^~z>H!U1ytM5W!O~P9o^~)lbfy2BdN{k}z_12(Kd!!n>Cpu_
j>m1HRDo?@pQ`p)koJO}AlJZ<72m!^8+L~ijSl%vvZ@3-1v0@K!VCDmZm;lcOkc(-&8O^ysRPBLf=p$L2!HLX_Aki?AR;8<cm-uxA`hf7#&2XMr<+ec
V91%lO|S-OgN!7lBe10dAWHM7GCj)*{_97wji=eW)16sF@cqa)s>B2F`PqJ_0(62Sf9?Y(AOP9Su@E0qs0bWT)NkFZ>`@t?UDKFWT@N_D+Z~6c2e$@E
E*FNc69GNkcool#yvbjkAvLpEc7(kcD!*v#hhQ{EN?vh`C3YXeBPAejpQclbhe0Vl<}p#}Z^XI1v9Thp6nsFQafkYfigKPGFrRT$yLs82{Q+|WMUQ#k
Hpi~oYDCfLaAx82R98Yjcst#+-B#1-wIYn{kL1%vI|eXnelvg!+y$PpOcqD>3L(GX7+V4TT4e`@V<<o=U(=r|;)|*75J|pvWs%xW7THh@4}`{DAD(bX
R@&HrfgNTlH((-Mk+JLQ+EV`YzfbRJ6>i8#WMA|eU3)FBf^n{2hr2}s?hvc0>m#=Q1k8jgARv+Wbpg1EB_C0$14c16sEu}5V;?rAdM?j!7voOeiYVxZ
VxaR>6SmS!C(b9g(a5_K0pgZ5v{5ni*=#Amr!uDAh};ai30$(ciMC9SePs8a>~uWnF?#w99<`2_R^qe<^cNZ>+FG~M3PPvTh*Y9Ha85MyL|IfMYB(8W
Pr8TKASaFakgd5e+W7r}QbYlEkkrcj{rViFTIaBgPle<b(d`j`4}pjqy!GS&jT-5!JJ!ZEur|##e!&$VF--MJ8HSRmvg3nBoh-8~aNR_6Ici{SV)49G
(9Hfy$*x{d6|}cr0klQm5MTirF&Ycx(n@wUS(YW6Z8vnLNS~|UTj%%@U&~>#m)ygAZB}JGZVIMCg-=O;bD92$0E8^jgsY92XhlsT-L?7_7WrGpj~Rg(
%6>8}CF^mPi{<dxz1=3Q6`eUT(FX<nog(}RcmWi9O#v22xblqS>`BEQ(v^Onvcq{HjQ_cQll#54!jNHCPq;x)5FAgjVm2`pD=Jh-X&-T=$vIO2`d;D8
kT6ZXii^?CKVFKKk-tr08e*fv&vOXxx|-y0mrR4Y4j_Ni3<vULt6(*5^1sv-YK0x60yLBSB-iWs)!w=UH$Nizd{;7#&k}A*cZ)$DKKbN3ub=@wPB=Wz
x-}iL;^Q=_mADPcV(f8YE({d2bHmMM{t7a&Im)p}@?u;>F>XQaPu{ep>6j|S5yrW>bD+aJyeV9b_0G6AlHP3Mm3pHSXI&ROf@W9M0AKHTi{6R|BebIF
#%uD|Ca_4-JmYE0do50}ddjd272wYWU%cj&fsM1=k0msXe2q&rH{wAx+^HH<xm#(kT|H2(acwO@2Wh;9s>^VEHwkz#_C4wNa%ZKF8^hi>t4zA}2#9`=
e*qlGX-}j0-e;H|f)R`$&SGc(m0S~5woDlr8ac*#g{<Gggd9G_TK-ufIz<rJoln;!g#OI`z~#gvRn`!#`vu9)5@=#HIBszE=*pQui*HzpO?eUe#$X9G
D`8_4$?lK3u~D@s$ciWXk74dhqW1-Y{;@z=o_A;g&UA&LapAK%&;z#gdX&CP;wGOp@&rcVBKO^77x>j}W3xuyKOXor04W$~fR8Yj`vx&qpOD*kl&k-P
&_Q?=$(yGP3Bz9hxOBwZa4+O((@7v~Sr;|-XErgkB&9^BgA0t_rR@@Fr?@%SEdsXx<x|;ZT^djns%LA=6%Y2o%L#Az{)9gwN;@4qqRh`BrD6?G(5)2`
3-N~Wmd`o$#{GRi9CXDHm0mX&UBv*qo2+jdKm0bi`a}NC**`J&HvJt?jT)lS?!*SQcjVN@H251!W(CNNGC$0^Z6lN7sL*%`|EIpJp>XpF7L?(mWIlxi
NJoXq2oEd`gqUZkwD`QNRgar;`NAD^OEMc-M<TvZs@dvXf|KSghyYzCh{J=8B0NUEm%Hr^C!<EQBTR8>#QEh8Gy6M6E^O#W;ePD0mJ|R>`cwwLzIGli
tnhrl_$?XN@e77s?-C0Dmg|L~i@`*IIL%;7|HpJKN3gq&=Hd0>*%C_fjHu;?PW(7gTN*<gOA;o9XC3kciLB762YYX&7%`9s`Z4E6`j}itt7rqWz)gJT
{O2_Zu<&fl<G`5iIBon6_j<^Pg!5pWcyip@1~ji5mpP(Dz~4iiiuO03n~z3EZu!ykg0UIY0uu>~+MctYOx@7o_je{O88+$tuklE7QL^!|6XCwTk@{N(
o<tYf4!jte3Mpqu_NYy!j_)^OGuREHS9Xqdi>EbMX1V;4Eys1!VDw&qXD`;uFQU5W23+%)%-cqV&`JrI5XzwLG8?Vql}%d-8(*els>LlfaXGo*TWW}k
c3sd^VG*>6nwJk093W(L>6vYB?SgY<ZtlfPBW$0#0T5r4p^)du^3|=;<PsyoOc*11JhH)I(ze$~eC{FtFCNIam`@baOSrS(3h}LIKv40T0J_C6k;KB4
^fz@Ea4u#jkMiTIMrXuTP@uBnJRF^&5M$c_y|@knTeEtwduxg@NXzp-*xPP%BifKf!HWp1`fTXW`DIaes;z=YVnoO3(8!$gi1OGks?C9&Z~CxJ7jBna
?+>yUuhT}2hyZ&DT%3)j2i4O=#SywMU-rKh+DkLBAL}ajSPN|-KG~COj4RzT0nOfJ)(g)3`F85T@<Ya?cT2V@JSZziIV$d9t0b{62wo7tW*$;%{&Yb-
X;K4Fo)`@eDYbX=pOg!gToEe~j6G|vmBYDJ$pe^?D%*tGXXwi$ZWb@})4RGR^b`6?`h@`!G$gu&A`fNZf;gQ8$3nNc#d?FBeC}+3!vlU`@7B?-@+REZ
z1)Is!8vp)?pr_@DxCsMi#Bfgqyz%no59Hmn63-er$8}?{W?FQh3EHc=*NFmz#a|Bir?(*79)3~@<;)DCe8$muc6cBRE)SjPz1tM&x2`-oa2vhYQ<g!
*{n9bgAk5tBq{D2WGu;SkpS5X=MH>!h7=IFLKqf=@w<zf)Ni5)$~MRut^rz|k+F6_!O_Ff!v`)#3k#r@9tk~dBET{Mp>yA1C`S8UelH%N{YGHe5%*z<
gL4TK+$a&u%>=I@m2q>J#Uk8~s&Up0VZnpnoO~tSGFu|N$@1koeG`4|;x>Yq-`C;YD`^hRZ~?CFi5NCPpX?Fm(RTBePZovF0C!5I<rP86R{45Ramn@9
4^Tio3Az7;qN2`9?NeO{s$fqVyV96+G2|SxDRz$m1;d&u<Z_|@zg__i@zDJvKZJG~IShSJFm!ZK1he?4#PCfO)yyN*enG+2kC42e#LcLzy4bMK2M2Lw
#Qsrzs+E&{0}|MZ`g(LJT@&7z`?#&*%np7hiD>OHpizf9A|p3AZ^yzVAx;Vl1MRW<B`X}H3yviP)`OB4SQL7r^jLPmY#6z0w+ih$=yR&-B+g`c{9PVV
gt)41RG%FYn*V*K`+!h=oFQ)MmXg8c*Qq;xm@gNxzVvS1mRD+~7;B7?K!}difrsW_Vw6-KarU<O;d&ZB3!s?5V^1Mh!K4;)fKDws#m9M5&+7R&58In3
(m`rnm`g^=ovT|TA<E8mbe>e!Z1AAaWuJ958H(I8H5<o%Z9)u2bQwD+)k+j*Fjpo`+Utr6yEN#2N#!Y$t9@<fr=G|M_qv77xPrxaro^$M6BPRq|D%^j
U*=DAzlq4;#m%(AUJa)!ca<cIvdtT*HGgm)H6KWk4)2jysET{{jL6nNiS9<=|1>NFh=KU`Sxu7RarK<m<mjTQspf4LdLbZ)K?E0va>bS4{Ih?w_@n^<
VCL;ajJ~y%^=tvII#u20x`_kGMXF%s3-lN%*fZPm5S(rGF!i$~{ctniQE_%73r_Xe%j?MTHjjzRATd2|<H(aF(da=0r!z4c{jLp@51}s3@Ttv`vylMJ
#v_sQ2vC^r0QkTQE<vx!-eASC4`}%<#*7Sbok+rNW<5vl%*8~%KfSEOZkk;Hzb`9!hv@k26(#M0aP3K}?m8Y>?hg0jUqY;*M+Ej~=XXl-oQ>RN`Uq&j
CDMcM$EUi=XF02UAZ85G5CP3!cG350O8?5~b*N3B8jwjpd#m42K{hS#srVM*wmhb!>yV%PGEytZ;c*t=3pJ)<z#;^Rwn<|ZJa7rIle#w7Ov%C>Ruzw^
at&zW#rB+IKCQc&!ikBnF&=fx+hP>@);{mX({JogH0cYruFAM~1)dXBPa#hfV29r_!Yi*>5+-v}GH}t?+Kj^Kxb-ITKd2ijRgac9J1RVDngTssZz14b
z0+&>IGHy~FrctR@^nco$zH`DbL-&3T!;!0^~58Py03#4ao!ar1Mt}Y68)sSz|ZfXe&|b)z@R$Yc4XNjQ8)!9MD8l!!=k-=Q&_<_{AV3^4jj*#nQX0r
M|Hwon(xdkot3nVv4+!ulK-|(`S_V&te3;#QhnX=Cr#IJfNtB-q+vMrv_K5C<K#lt=^{;~NJ7|5Re4?O#h~sOHxGM}EP_)aMxu$j-Grsuxn^~w>b4Pp
Z=SZi#Kns0pP41-pqca2A$0}4VFBi4uMhVzF6=zHw(^R}nyg2S+A~t8%I&3s`EHJ80A_>6A&4IbrD2vHTW;c9w=sWY?S~%_dfRd|?AHAtS>JZUi>5c#
=40YNe}LtB<tQG>^K#W#VS5-mcrOnW`i0DOkSB_>fHdoI=F$=COE01=hd1rbcDN>NhY68Iz{{hw0(_3%XIN2stRxFLr)Z+MuI$dnzuPF*-yfo7=YY_>
&ZYR)h(P1xM?WCB&g}s`$X3Xm3>2X&0o1!%=ns!0zT%m5s?V#vH7XBGkYJ}akcrAP=H6Gs_=MN^1`&4MLeXcCEUA-)94->t272AS@rI$i`7;^HBKF-V
e{yD;#QTe%4If<tXRzMHM40oNy;w?WeAlIf)4o%MJjm@&&)u4c4`gfnQj7g>{@5#K(z>(svFlNK=F;Ba8w{M}G-VKU>ou$>ix!iDTIp~MGEkVv7b}<a
&S+Bmc5R^SZckd?HLr*4&jeQcBdzjJ>=zSTnQm^`UFQsv8{r`;-Peg{?cj?dt1Fj_k2UpM`LvQF4grFQ^w$;WY!^E%6KzL2_4<}&P#@2l0IIL8)DRaR
kLyBlHd&8?a5jkwSgUdXYp8h7L#bFKOK+pKp9?8FCLyHfHBO601p`bVadj6<Tg-ivf5X5SWHbBvqkO6b2fi(6iG9dcJP^`Gb@7THJio0LIn=pHC%rOv
?jrh`u-gxWP=<mj+d6{~_zJ}-*Wsdfu^uL!8Rs~h*#~V8t6X*amIrt{#A*6;Xs~hWmN^V(HO>x6!UEj;-%v%(Y+$yMdU~Q2j2e%<X+BfFNN4e+Jci{I
HL95~$mOnODx|;b*wm?V)VRHqetKE9B#5$)QMsVxmo4cmMGTr@i~4D%4aAbviUk1Fi!t;s!^JU4_7iPwJSb22v+)MrAUW6~?<p+8e5yfDzN-K}Wa{AH
X|x5<>;93SFEAm1=(@c>iAM!;)<^JJh&QsYICyZ4EVYX@C>L}Fm272|_Z&pTLwS$`OiEbPC&P)U#L!--gX(p<71LE!ZM&8gb)dvI!W;+IvH3JK(2GsV
3tFRPKx3RON2XtGVMVTwNjjCBzhz7ji=sg+wSywA9s4hG?IOy4NOaJu_i^LDn&Msvbq5tvWU^^)O<I7JN+0=m0-$B}#28~1bSIx3&BX~8Owx*VF^bap
v%@moX~9ZVZML|oKe<W@D>J@Iumw0SMrQmr<cPxiAdB}Yxx^fd%3nks*}TwrOS--TAm@uQs<-|I0H~#j``7XEZhcCqJ<&WwDUuVXjBsl0bWAX>5+D2F
!4kj%gmQtc%l69BUEzkrPIt7IVp@p{YuJS%d`5{I32e@_L5h-}x{;eg1Lb!xr%0?kFt%YMG_L20G4pLnq{AIo$wZcWu0Ya_y&|v)HbKRTc8+=A0O7aR
5z`VE{yG!dlmu74HG<wPuCZ7h3iT3I5S0+w<66m3=zEbX3)S^=r&Rc%_cXBAYRSb!Gg~&{|4Euywgz>rj_{Xvg|tNLb*F%8is#SP!IsGY_uv+NPDarn
@WB&dCL<DuojQVULm6}*Nd$656oIVI-cT4qrY&&))vvdizIhrz$Py~05aXtz58G^JEE)^&oz6JfB0d}G{g;tRJET+^8%)KLv^Uv$MG)@i;J~dZezjLS
dF$<0-cW<-ZrH1u$EkBkc~(BX>}Y)<Q4Cg9*(Xcli-%MR*21u7d+5C$l^ODR`nX%2FqQXNs6sWWg<lv0ac*W2>S{Bs)be&WFl>;5tjKr#vP(q>MgZ!y
1n@4Uv$?{PW(PTNx<1L#Ic6=#N^o^9$I7EB3?58_AC@Exz%sJP>tYDMr~KK>%=|KQ!+H{;IcZ2$Eoo}qtD*Fl^8O?7S(hg+<mi!j(kgPC!~Z0U^Cj!4
P0!QwC*%SCIynV>E{q<)mq7-PEiQp-9{p`SlqF>vyaLX5jS6bz*VUR$gn+PyJ3N)BAISiwsr!QNiJc5&jBoj~ZoiJ`kwM-nk2sPr;tSS~F7|(a_;hQ&
{*tO|hnEn}7kC;<ymNZVZks<@#>zRxH4QQwxpqIxgXKDE`xM@O!sSHJ&t@UtN2zHIBp%q0CnD$t5yNEd|0I{p+Axy}9uzc%(kTAQ={UGLnItmxvxzlJ
24&6;b}5Leib-vZ!v|Ahi^7yfdN<%@L};$krM$4Nsb159gTR-^aBH@{yCC!&_M5S$R%o0aW5wWfkD{@KF)^v=Nwn&g$~`=ZfRouc1}uRV`pH3UJggDb
)SI}CqNnO&>#aa2ur)9pL-PkNNSpuIf!I;6Vp@fF*9c4r>Wddp_rK;JfOV^&UO*r+ArFo2sjkmIl??=41;O)Q?Nbqbpwo~k)b}1M>xV&uSGn8wsd9im
bFQ0t(&ARkdF}IGRiz0L58F<q2BVHOcpT-3w$coeG}iy9W{$7)kiZ^}X{IhYiC8c6(r%p^&yFrjdevA{Gk=(Utzy8OuXC;;QX9QukjJkBF{}moZ$z%B
Wveq}sx8rIrY*$Z1SA@8aE#)nQjm;LhY2TaQ}m%E{tXy8sDz9PbCNP^ireZS|Mu{+!;?v0(16}G?VsL2re%&BR-Xhm=r4Jo+voef`PSpzvz$iyky<K9
<!Cr^4vcn~_Cp{VJN+TdP^E++JP$i{t=@!PQb?cn3PY=6-+FW&;fC-_q+OEFO3WyXtjAq!K5{|*oVcEHRxt9?cn))lRPz>D9a>|zH?*jFJnrF<P7!B!
Va$sFO%DSxW+Z^QW0W#kwBxRtg%8s%diA~9i~#&|9ee%ygq<IAe1P6n5hs-|)Kb(ew_zO{W`yC68ow}Q$qK|6or%Y|I&zz$le<hWt?7D5+-^{jr5Gk%
e*24G&M-yh$A5G|DxyT0ExK|XV+B~)S>VQ%tsEtYGHo)lIL%uh-55ld77T9^x83S5PaK?XDowy?>{))zL4}L~Ok_sW*h@3pVsitI541PyV3WV++}rKK
rzPUyZ_GCGJ!?oQl6zCFaSUQcj)^`I?3nMceTG2=(hLX9KZ0(TW@db{Il6_mo#2T=KYRZULr3t<AWa0lrl_=lRK~KjA`*vL|BCatl33QPk<gCpT`#vS
ue{-P96#1pWxT4w3B~xawSbXbejy^lYn=HKQB=>*=d<qi^Jnp5pt{R->Aj{A9Ay1jDedOF!3-Ca+h@FK&pBXD8*B84O?1imn#E*vrl6u%(GeL+F(7O<
UvWBmqzq>4%O|Dtqc;*$CWrU&k>-%dlIi}ADo@tIFS$sbMVZ^E@WwOld4{CFY}6{4+K6$sXl38FzesgXkAnsWab&wzg(URt?x*3<+cb08Nu+^SSTst-
&S`X)I`u@k3dqudR>6g%())hZXy7Zt4i}|l(L%WQ1#eE#MoS+L6m3jUh-@*2@aeEgs07u!Q@rrWyHB{yW{os(;h%yzQOEp6`&;(5H_3S^X1*C}$RJaD
y}Q0jy}5@qRX+T6_0+H;18k$4akWa`(Edo)bf}hAe>Y6R$3@+0rJP*0Q&%MkAREteqJoxQZojes4S!o~$H2w)wny{y{GvqJKz07s;caiHQNb6gk*9-v
aHjBs_=}+zg{JCxte-bw9%Kaz7N^mbD1+{G=tE4v>KOD{3_68L5eH@SvlgHsI%!@C8Gwd$(3p^|AgQ@wt<?jjPYOpay$_1!lsh%;&yVGrUGAxs4`yTk
H*?b?0Y^?3L1nq?M|^%+vO}Ineil>t#5n04us^o);VKRXXE=_JtBjROu-u&7P(L~d+huk$dZSiC*UywF|E1#}YNarbvun7Q4|}E^pf(X8yV3jA#N|r_
Qy$;OP4B3IP|O_sDUE;qWt2xhU#ZdUGRFp}tO<Uw@HyyDw5}I7;aRk^5=I<rT0Lhq)TCmh8uLvt7bd96cHe(FC*lq4@qA(AVHQGZJDoAgI~X|k?|~B3
u+x}UMTAk#88({CsuKK=`gxk^9Ynv)Ht$n{=I15x0xcr~&Y10k8&VRWZVEoN!HFHbe$j*^Sf%<KxsIkAD5?U(i)u_%55R>izs}<jvO;Pk2xl9?Bd4rv
mK}ab^y>aIHf8n3#PrY62){H`A}~1|)F}X)c&~iJ37gVc!wUZXd_RZTwyDZ_UnqyvY&IIO-k8tQps*zDN@O-IMw`-kZ@sG!*a>tSn5sG!2-xtmlL$tm
ZOe5CNqY$(+7oP2QC{q&mUFy(m7Ivc*&`(uRi($Arx3TT^w`)EuxL3M$@YET+F^g<U>ss;&8cV}ipq49l~OmgN`|6BeTn__pupu4Yel|^%c*^gF@BGK
%&MdLxPd*-f7@Q#urOISSth9y0A-?Br-o?IRnT$J=)TW*j&D+&NY-mrZaNv2EML;iaXT#{JC<E>rF|}#A^Nv$f<Tw-MA=L5_t<*_OjM${m5pZ<zTLjh
g-Mc3&*?;QUONTRp{6x9wO7+uY<^^$L7nXk#qjv5wEBy5wI-?RZ4GNiAODcho}kLXj$n?npdOR-XF~;{*p(X9HJ=&5D|-Q>!$+bFqA;@Gsse2sxj;dG
BJB;%C%?J#IQkqr+Zg%uh!Zm2Fv*x}3W&nEB@Cs8!#$KW6~qD2dz-Y*K?p3YvZtzsV!k6kpSehsH_Oyyg8CCuBd&+Z6EFCaS<@!!w{q7|y+Gn1<%Phr
$<0tZO^4LLa^mY%>uEK(913qvmb<`aKo9JD_6KHc7MtijS*uKz1E^<=JV^CsxY_`=Or3D?$)NMiRi%V?hf10Cxn42i@}!Y>AOx^KLP`cbQ}yD2)%!m;
qEpn>TFL~b><Cz3PiF0cQLCf2pU>W@t|5xn0SU`Q!f8Cq{zUrFzM8Si$xTs}J9I<DL~WY4OI7Snu^T#md!3O31=0o9$7m_@Vdr{<ZWGz@zGw#@+k6zz
)`Qw6gQ8JgF8dJBV`}W@t#$~I*8of`L$*frvj0j>_Sfh@ELGMr5X94%H@d-124DZdx~#_DG62AN!k*V45ChNK+#;GU$6>j>`v8v?xYdv`g3%v=9XF_+
F@s_SavEZ$kaCG~tWE0l`R#16Y>nR&ww}FZ_K6)moN8p=KbC&ZL@B={FAolU)&op2_UgyAbb(d9u!{)d7{M)kLQP@Aze~8X?6<;gF~XcnOxACfFyb$K
7sm(!suaxoA7M@?Jz!8Rn7lW5pSOR3I>Ydd`WX@=+r5+=A9%N(Y;s4cyE1m{9{`@ttUdcCm>q%iT7LBG9Cnm;(fg(jeSXoco>r(aZb#A&bb>EBx!VB$
b50t$hS@h@lWJJ6vjFE2Ry60jkndBb{2n<C*8`X-*JG5D{=w!L#CiqMmY*ZsM9KdMAQ3@D#o~_IRYjpaHt{fKrNd6kFK~T(i|UXv4OzFg>EtHBqS8=|
(qNUXHZ#676H|-mcr?Nni0K%w(MO#j73=QK1{y;MysiW`b(-zk^leRUr*U1c*pTu*Z{Gq#jX!+-Nb5~hld(RE%ED`4F4%rz>V59>C9#dcPqnm3J3xo1
B2jG7#b6~X{Z~1D?${GYCY}ZfV?@cwBS#7ws};`)A*uKXTuKCyFB@C#KW?r5+b&Zs4rL;S3vgh3q6=gTf@Ag+J8R{%#gjGOwRK<+H=Z2ZF*OQ_ubVkJ
8W8A@IWN;7*VhN1{d2vNs5r3Kk%_~<j@ACHv!1((=`t!hZ)+`o&Q{|@A5FER{6{?VZq~Kh{`H#RMLv2KuAN%t(+m!f#w8{yMdJ1=buT$BRrNE2u;K^4
68Hc#Q_ImWbDE1Vu?FXMVGmem1Il5^Tsf4m%7F<Azh(e{ZxETeaf3F71J$CmW)o=Drv!kbYY0d)>Ml8l`?}Q9lyvviaz)w<TyT88b;XTI<!yVvIf5)t
pA^pPNyxCj6z?mca91K^o*`U1`i4&6H*!0RcM77K*#=1?!4(xKU$I_(q9Duw5?BI+SQR5cK!6T6T=6W!Q_L>+hwfxIlt00-gR~X7a%tBSPTPXnZCt<$
T896%1#55)^o{&N_3P1@v?n6F^E|wdJCgGf?xFkU2hZ=MJi9Qu?1mp<P>3OcA$F2JjsKX4TV^2v=WL6-0myOgo5dA^;4TpkeTwQ7ymSj?8YHl0p#+|@
6Hcl3g50wB{)0u)Qu5g=!`}o-6Zz(ol{YcId0~$vt79QJiCK5ab*5QvT3V&OQ?#fLc=~PTeBLTor$Y|)i}unPLD_zb{)GQ`0pT{@=&}K013ErbRR}Op
?;_b$L(Nq(B`l4yE*wQod$a54WelbSTTMC}Aq6G^#?I?->dJeiyGGD(*mq8WiU7zq1LE)yoS1LGP|}X!h6n<LB!9D}HG38&9@Q?lqKd(%K$4J067Y75
uWKznWV+w=PmB)x+LLlXZ&vqLX?FWzi0%NDhryfZ1?Z%M7td`-nHw_k6O+OO@DI(DaDSdIa8R}s`{LgWom7U%(s=Q9XS9eG^oA2IWU^yA8d>qK6aiyZ
$(16!e(s%o0I%t9KK~j&-I6ULw9P;r-Ik~Ci)vyrdtaF>Ppg&=Toq^u6%v3uYJu{mdm#_5!ZIov0x?iq`ZQM+qi+}MsqNFhGuY6bv_gjgy{gK_s%-jm
ZGX6ZqtA#BSQuydz^J)%(6dGP1blqcNTEqx=vA+wq&owHU#9BG;vX$Xox!Zi?A}pSI2<2~Tv$)^(U^v7J-1A@^P^@|^jy;S8wQ8_nL<VnvrF(yDx|ld
QIe}h1zfBp%$!Xx@dbSL*GdLM8~z@w79K?;{A?OAu+s>gqQezuoU;M5IA19llQ&)@E+ThasVbsro@DGpRcr7<Pz*FtaXKe>k~IM_Dy5_q3Z-Sy?>@hb
p{OOB?gV4vbKhC&VdGq^`$A<-8UjwbjJL-~zBSeK&J^4XjG|9yJ7SN9H19gz$W13#{MEh-{jh^11tm<#OhDs`AXAmYe0jB*1OKBzYm7#R+TE*=@CWRg
V5yo8sig>3g&hpcp;hZ+FNskkGAvnZc=<u|mv7<>9s8t{DZ1YT@;a`UGQ>P&%iuigt~(FlC^Pe3CWoq<VS?8g%D@|394-$r%13ljiFswqMOS{rKkj0!
5iCV%QVe6pDFcTItpC6s;?GaQ2x$Hf`1MM3&v*<#$^z%Wqn~$tpWtyx3<+VYZqwihJhN4L#Zm8FC%0lpr&?%tkhqn6_s5*j$&V^!>Bj=4^tu&Iq{Qev
d$yt-i=eKndv2ea5G-SB-}tjuk}WT0YXuWV?y)?M-6*BT8h7wmpc?SJOjwM-Px$HHa*-VV_4Wq$1=jWOlx_x)SSU~g@qU%U0I6dARrH#0UiVC$wFPXB
qY{+iqM!Q&Og|XCRLUGH2b^k%g|T{j<1#!KTIpK!q~ZFyL^H#ku^ndr)*1Wyi)gL#8Ym4tWa;&g29v-A{FTf4`SKxCTWbPFD5y01wzLH(I=uA*R2q9!
*k<h8Ou)?>r%l~h{aF3>A^+K`DZh*HTF0VC!%Ng`=wf6j5UHaGPzsYF{1AT9oUe{iqQPZ`PpfOr=yqTC%QeOr`hpx1uIb>&`qgloZaCeul$0@UjH6c<
#;(_gL3>Z*_``K}!7~7Saq8IkHzi7jnl<Mal-J!^VUYP#EOv^JOg%{F{tTcCg^D@Zou563qT=e|Fn)84=C4L&bFaT-9jc_0(s*<`-SuDQ$(}-anj<D}
lswZ@I`FV`%JJ?ywHavwW`@M1Aes3#;7_IlwNZ&7W1ygf_FH^E+J-rV3$$BJ<U^vgj>9*o00C}b@-R+}jD6+b1XQ%CmOgs$*pt8)gZ4?wL<;7PNDHip
LW=Q(+ZJWA%TKpTUx?D95h^r^*|gPVoNOtldouYa^H{q}wRnOX8%r2A0yN#6_MjfumJes+w^=Zs&ASn7JR6~pnTg&l6cz~&E!cuVGi<+3o50L&BEeOl
o1*C#{!pT`XUOOU)wcyV7P_u%^>q2ZpeG3T@YJD1TJ0G<g^3ATF`)3x8VBi?8zYK_9(uT1^+a!GwYdpI<~K!jMp@TNyDiLl`*2rqS1m=vrcIXx<uQEf
NdTC898;rhGIQyrV8TLw!bkZ<o>?6P2gii4aenW-6!#KNl=Z0)Yab@9E%w9#s3y_K0M#hjas7&E&0KklR?pHX4KtOBUdqds_HC6>*^6rT>7#~VfIUXk
`l6#OP>h)i$d0Mk@HR<7Co+7#>(Qbsr6Y%io;)wUT+ppit`qT><IzwA`XQE2Ox0e2WZlb!d=}i7!wxxk75HaV%&8X4>$Ii9t^4d4<!EX17O)6b$g0E)
z{CZ=aV?StYhB|IYk#Q#N#sYk1NsZ?>%y?Q<z){9?B75J%T*W+noO?8<b~^(#+rm@<toHu<xYYMEv(6XgT)FH9WkwuF5H&*-c-6}gj@srE=&Tq>yg$q
uS`!+EwHCmKy<d+dKha$-Q4lf)u{FNzJ4>|0Cr!J1Fb+O2gp*}BcLJ{Wc#b3s@XTD`+_Um^0v0&$XZ?^1Sj+EK7G&xe9Qi5&h2fPQ6(A~BG15G9p2Sr
T4j~mUu%IyMT6cIP`Uq+6C9g(w(Ct665cn2k;C|NZ>MWEC`{Cro!|6`yR~7ece??mekPM@xRcc)^7o#?^_$VRqPgx}lmo~9A^0V6pj-@v&bckN)GMKl
<Y?5h7Zp_#W*4Qb^=bem1Q28by_fIX*2Zsd&P&z!s5~$eLZaj)sdBs+hYFa#5I*7Y<=gU4V=%OLfM<a~vT!c7fRt}0^kToIfr{@b^qzu}qd{_AI2|`E
M?Ah9k*LMO|45|H0T&-l+<sm5TO2n2OkOG5Y@7WXIASi5aa97IvpV%W7QVYPM*ciz^>3(4v)6*Dke|OCw=7AjSFTL8mKbw`-A)-|!+&T@<fkZ6r`8Vh
wfKCVs39teVsAodhlsJSx=vf>8yD1DshtL?1oqw<PZt<6tq+;6rG5sfjO46sOH96fk^AHL1YX2jSc)erHR8BvPR2NNZ-2Mz>=Dk4XXf@%eKA*Y3kB~x
%<q_l-TmK|Wcnhx1gG!y58#3LNvq_}T}Xwty@mUA0RQh5l}?+^SoXO*OU4A0)l<t>=H(CGGZ#a95R#l=WX$JJaFG-2i#F}{1-lGnl%!qv8A^>98$cIl
V;jt^kqRS;4}>;|(av6rT00-bu0JakqRo6Gtz?*X#wc~!Xzn0aV^yoF(vRPL!@66B_5%zmJ^{%OS7}K}_NI(*^-fV-OPqOKoQV2A=r5y;C$a44<TI{H
rNS@*Qa7?TM&PK+GDB&mLwmvF16O9D*|aVfqX|NdBDDcyTE|4XBiKtXP0Lo;K2N1YcZkh9e>>Uv8z4+}i1HCGL)!qLWKl9N+_ML2uPJUN$b8Ak&d7;E
n_nVo!UNf^BQ?1K2NsfAY(2Fg*ywY&U}<Larhc$~TaJDCP89Lm+`@D8$g&aS**&dGq=Ai~$a0C>PW%oXM9Q-2@qL>SzGeKG7RgAB_)=KE<_3OUUR7X|
hVeMIo8r&JMb1$KfS32)#i9Jmhuj-R{LD$2Df%!V#(N-Khv#;HKOHahlrdpd4#g4-e5JE={Hv@X8+q;c5EiafNuWw#{z|_3MnH7hoGs$AX|$hDn$i)H
oqU=Bn0u__hJ+<ss);b!JT^1WC?U8<L#wA@{55Tz5+!_oRELEm^X;qJp>0F>dzwYgU@xI$1LEa^#ftf1R5Lms^CpWQ0^(ww*q^>v>5zDv(Khw}gYtSH
2%jINSvu@}MWn*bmuwiNK?%wr4VDR>E{vt}nm}v@xejO{>ePT5Ww~aXMeveOEsLdDW4KBiSPB8J=`g>J50rz@hs_TMLMEeJ64M4xr*nzC&{!Yw(rQsv
@dHPJYIBE;>dFrihH6>U;Ahg)@mO)vT;ZcIB}UdNo-i@{i2AE0qD?DjqIQOLyGL^o?C<@j9up+llC5TT2}8ZIE)T(Bx<@otLnR5LjiCiRtxGXI(^0(=
?N|jWNCdaeTH6LtPnjW;<>1>iF<&Vwv2cVMROMlR@jQVD8G$;&Do!kDFg&9R%}&Juo@k4@0o=??#HcB;9crJEd;uNdD^mPcIY2S;hM0@_tk7Q}SlLts
7D_l<82>Y_^?<<PR2HL1PK^E+L-e{#nF07bph3VMgG5e1JxeQ?rQ~=B*f)}tm*<!@%(B!N9-kWcf5UVub~T<D%JFo~!wQG>1g?Lpv%$kqfAF5*MpRqc
*PH0ENQ2`Z@p)cc8dcoOD=K_wVWFq>5wMI=q@)giqk)1|^Rqd>a@qcYm+?d@SdVkNiFc8hv@&BFOn|q*k>J|+(rx0Su#A%^edG{rPCG{G;5)B78UQVq
?SBWk5Cm!VgqaF(!2fAD76AwFH%J5t>R(*LVeVuvX(kAYDPrCGI8V!?_2{;~WYhu<hA>t=c-A^E^Lm=YmY%lcyUIG}Rdj@eyHtABu?EpYkfQXCr&cs<
zuw{FPc>r$-kEIqdg&wpws>tO+#;KufG%$$N)Q;4a<#6?cq;~VEH8=?MNr1g$rnI<7pPy3xS<E!u7;j?qCwEqPoqFWR~t1m#s(eowf4+F!6iu_Dg|`n
ZwME_$vr2Uc9`Tt4CZ}rPy1KkvITS_4Jmt(`_|)cuIdluVCIP5G`r$KahYiH<)r&Twt3hzV{b(9WV+2g$h_Tz!=)L*WqhyAU!wlVO7Cl>w`mZv^%Xd<
A)b*-aytBn^Jy2`Fp(6h5p*<KN*5bBpdxO+Lc_~R3|OWN1uyCI?<(JNOh(5?8{p>Lx_mS{Wa8w)K@i$l>TPPzxIIt!iHLVR6#$C)<0Iqv@2dGa;{<Ze
Wfkek9#xIf5vvvVOgBm`U_h|+7Nx(rd#@<*t@Wh<<HMrr$jM%1{Y!dgU;GTsMs!uPYgzTGI+1;O_BYpI8|tQQKQ%*B{Q~4CMenF8-S{cRkPpyuwnlR1
!4B{~2UI3=fx~0)^dF?+u#6qh-v*!9{E`$Qy`$={Si&zS38aKS%abiBB3UVAPk7oFE~Yy+)!&4rBK6MEmJZb)U@Dq0gkQ9c+?AM8y~I=e?*m?8R+-cv
&{LldkVNbQTz=k~^*ybuhJzJQCV<7jnEmpq^_<VPR}(zhGWWOp>Kbunedm2uhq^)c2+i{>XQt&an&*pD@B=ADsvWX?|9M-(yCaA@`ghJFalio;-mDs#
gaN5GVXG2Py?OyZakcqL3|>}vW9GtsR$UQ-&T?xv@R(boI}jyLDgB5D$f%DAO<Ux?F^tYkqd$qd-+ZLw8Y1)XDTL?Ft+NKYZ#CO<rqtD&9ZZuX+BND9
%_gE}m2ygNn<;-Aoq;-fHroSOcB0*j^hR?i^X0=kD|3_9Cf$U^9122@ZP}s#CQ47rQ_JjYp0%E3=B?z?C#EI5P>Wlv%g{m~DFeSRx3&Tb$*51KMY^#H
7zP^dyY7{(Wut>=LCO{0NqO+IRk>k)Fwf4W57gp%NMnJgoqcDz6O9#~JRx46s!dFUP7Z(jE{nKyfs~>#RG7A#h}_v_jnM{fd|(0QG*~F>`a6XN^n^Q^
vjmlzml7x%DUfP0JKE_|aeVWrJ{xw5qS?3vwBQS=mlt4ll3Y~gp&);Z@eW4o=z|d`99%1Y<@lVu{dk1nc%gfLb&EbyETCog>z$2SJ?U+c1Os4GFKg<x
$BgvBRm3dC_`@1wbMj=EKNF|6+?5_eE!6q`6`zU4Vj?$`EPKhcys(?zgx7@9(ww6W1Nx8(>#!I1GA+!Zbou7HAdX74gHR%piy{-1ih+E0r*qZ|gAdVb
KaJVGRq;9voCWN}JWd||;Em7NY6H;?>UWB=?Ij0ncGx(V&pboxXO~c<24Hv+n|8wP#h$yE1=X4K>mHto9s?o6UbZ>YKCh9NEEbwmikI4CUfG^R#_=zw
#5?F1%97<F!Sk$PdaV8t!51Q6fX@Z`jK9j{iwHv}x82hAkI7vwe?i#a(s|k?QB@2W3j_bJ)>M-7ta4sHoL94ge-ufM+*R_9W5{S~YgIIu#uhb8;oS5~
P2r^FUe9SbDY5d6OS==lD)$&4?fYGdJU~PoPw~=Ft=mMlm2Jh#V@HaB5VuVV48=<;Pib-cE-i9@H6^^0e*4gV*TZO;-w4T83ECcQ8t36_lv#bh3}ysY
9O{G1KyhBShumnL%D#fEu=*t@aBX!C>JVbfw$l|`nLS-n>9r0)V@YVo{a~uSYLw^9s3F^PZYFS>WgrT!>)UKh;pqhdZ#U-Vq#o_42B>+!5XzwyZk4*9
-fYjDtNg7gJM<E6CR0(qB(;pYZ0~K==$R|m3QC&z2cKV+x`%oa(q>AhWEIiKjX3T2CIS^F|J^?wUG0gI#24SYWi#fH8>jq;$Q(ALW<)E(mDA7L`kp_z
iUO9hCFE~g+fb(bqpRddr1INHJx#4a4l#!~Ch^X8vbB01!V+We9|v9x{FWU;iARQ9g{PG8c~`G(LadQw{uDpn<?9&ly_E(6wbg*`(~k8D?SW*Xj{k=_
7c~ZbC36I-|0__?;b_W!uggHYTC5E{%4RqYF}k=UWNd!S#KuHZ9Y0!aUQEapf$U`-#J~b(T~rEbszc7aysN$(lv=?lEqU)3Eq#f#?>MV`A@@AX=_8lC
!^|bQC+f8~@2xcIb|GEwoFww<-w*mP*)n{i4?EpU2N7+!-CRZ*)8AH|^yJYqEPv?&4``)ueq_08P@S)=<6W_*o^Nyf<`y5Xa4;C=M%{eZ`oT>s^2AO<
BkNj%zdUM*R`ifRW=MiH7gCvpcml6>-0<kx1QnQh*h&I@;49ycTmG;fC_QGtS0(e%9v(yH*>a5ck`-z{QE9zZI`-N>Z?Lrm{*Ljr4)=2Zfj1LEpd%y=
neey9YTpV7h2Ds)ng2I)a1gzlHtozUDRH2#Hvw@tziuYG`XbH~N)6|7-KKf1^GkH=B|TFKYy;4o=E*2-M%ON}YqHOgsnX`Jf!rP7O!9uJ<x>#%T@;rN
g?K*Xkn+LY(;ya;%T5hR(9P^O?0wv?F~D;A5(`)9-YB#qa~$wpjir6=6gE`)J{k1Ojax4XVFiz|Lk2}oDcDIhFs#+wr@{Kl{r1U#iY8gmgkej{Z2_ix
fSE(;7&o04zoV-_hsp`Z_6U8`t;5A0CprPARRlj2XMokmnN2s;AW^Dpu@)+H+N$m<zJ0@ognrI4*)J5aw~>gYvfaNp%1KDjE;I<=jRJa{<Ui<R2^LQK
8v5is)Cm|`fr66nPfx{@p`I(Bhm$qcKP1JT^KNp3OD7-_Lu49R=tYK!*Q1j|IKV;*&g`Zf9>BEBd(UecoI;;0yUS4X#(k{!n{*cUEApB3z&vf{uW?m5
#IJkD*4AK6F{PM+f=<j0;=QQ^ML~>Oev|eKeH0RS_dK+})|RaPG(aNA-Q|<gdFlu<_p%PjO;g5rN5Eb`^GC@w0NqR_2OpOFd-(6IIS^2Fk&k23KzCph
Fj9Q9Z7cT6rc|iU7NB!sQg8SH?gDi<ZNZ$xIIoOMtCne<E#2XF<}NNkQFdBv2~ebwR)el$RywL{@nx>YrbF0z+O&o?kK}SWXw2RzCq0iVh-jT{C1xQQ
6wW%OVeJ8JF~rOD;f}6Mi7ky++(NS9c-n3O7qYmC7X%8DCKGMbxBV>or}=9^C`o$a!RCxop04kVy<px)MFyI=N71LPJ!2WH9r~(_$k^cCB#9ttCDb%X
1DqBfOMC1xnjZny0^(?GUAa?W$fkp7gTmY0iI0x0_T3JcvNsU$A5p1NU4=6U|8==HDA8|dyQ*1piQVxx4ZXi%1_DDM@?HaQN%Lq-pvaIU?nki*;0m}n
3Q^`Xx0L@Ehi<|q77gB>AayguDw~$`25D?0N9JZ5Lh<O`QLYl-%xW2{*^4@V=70Q9IT(L6BP-_tzqvg!N~vRd9|h4Hdn??$;<~W%7yP}fG2}MUFbGD_
#cg^^)+A4zlg_Pk-Q=#M$nz5Q15;fd4VC-&?Jr(^lHwr{*<o-q!Toh~f872++twxc048sPwb?1ZsJy=_*K+L<?q{BI$-Wm}bh$XP16p%GVDI5APg3`K
on1!y0@7UqTP~xt(8i#pxJ*<5fcxQ!KWw|$vua@YGiL^rRFnI=I&+n-nHc?qjTHGB?$dl%$(%#K{>qA?<EU@F&pQ++YmmaGuv^du+wN$&y-!@k@JRxZ
z3*KDkRGhn<z3#Otr8CP0u^=szY4hI-PAvCgnDVP+q(xzU_=52Ap{eX;}%YxvD5J?Ms#$5*R8<jgh;pf?}I};Pm^JvUDQ4vTjCe>7=@J0%XCXEj5jnD
R_WPgs_miQqdBs(T+Dy=7#LhOVpNnLMmQ^Ha2<RBr6=Ma7>)oQEM^cOwKn#Yph8dq`)=`!eH|7vp8op@Wmfyz)QL09*x}tbZnly7bb8|h(g79^Ep(wb
wh;X_jg{;7d8)6q7gE_@bzFPK&RuLc)#6*St^%oG%$1?VFm~pWJb%t@+--u`{P?$@9OeOL)1UM5<PL_dwQSQq_T5wXHZ4!;`huyaqcEDtL8NQOAi#2?
7|{MB<B~0$$#S3{Nx!5l<!dju_i(sejjjJD{|EcZL@ql}Cl)u6v_nsRCKgPBiv<?~%6*e_w7E!aB)JR)dtDs3Ybl1_`-P(1Az~v@Nfy_^R~vX<8T)J#
P^n4w(d93feVQwSOgz{tLo7D`V^C*wJdKV|r``&>CtJUMGD6OA0o7LjzEUXJjh>TgN97O~leyFh$e$s-RNl?UVkdkd?x{Uult>8a!mbk{N#Xeyj|uw2
5w7&st}jrci4!xlB|s4~>lzhtX3%1G@>GyRCZZ|G>W+~2-$=oBHgqe|Z9iaV3xsix99g={gNC>KNwdW9&fih?ZviAPSe1Ol3Vxg@Y9BbP+K+%r)G5^w
%ooldFo00P+d&$%v$jbB(CMd1qZi;q6GRrjvCnOhS`wH5dglj&vTuj;CeA^sH_BtcXJrDkJF8CF3p<M?fl=2WSjo4JoTb)>YG9w`L+_*{JuDA`!@`_J
S!4GTG@g|oDtC-PSG@Ap`Wi4l+<l09wf?WN*H5;WLP;pX$m(B8Nx$uUD!U(gbMdLUc>8T*Wj3i+qJ>QJJaBrWZv-qIkRH0-gq7t+cPR&r(Y&WOgwVy=
c^iWH854vxm5Kwajy0&wl{t3In@}bas;h^pUL}AHj%P!L6V+=2pop5AxhsA7-P#(@z`>Yd$9M0nvb=iAl6TO1R!#~$_&R1sd~nFr9-GU94G;jPUS~-P
&pdVhmiG$k&|DuAd;rs_aM0be(iiEtGfsG<Y}OdzZQmbdP9$Ai*qb*0xLk``LAlcrbcv&G6mkB+HYN4S*KvqOzy97RxPNWIyYCv@(B#{Ng)ZQt{as(S
JWHjvg~~kSTHms!IUeTAJ=FO*GmSU7rk9xg_k$j}O&(sMW@O?yO%T0Mb1REv(W(5Msf$l8yqr7c!bRrJOMzzB8L?;+-A8uZlPK%z!pd79L#>qvCCunk
)U17PAscWaj$o)sR0I`LlDUGPkZ93E0=<ZcIJcii7UBmDNbq=g5U3OXVi#IRP15yeFUXO?iPg?`*Pdf7|KBHQ_i(Z}d@$obH!`%gQ`JGYKM)|#+;7w$
S5Qx%`v|8tsU$ieAb0V?R4*#XHcE<+)8X;cQ_tXP9vl!X>{D2Simysw1r7Swxd~q>jVpgn&$6_plr=dPVL+O6kwJ95{_x16KP<W_YB6-Df1o0TL>%Yb
CI7)k9Z4|M-zaIo9ZYsBThV!v;kIFHtjx7M@so9(aO-%1bQ|kDgj=j#hgFi?fY;LWu#nB1S=3Ux4g6M>nuk|A2VkLQp!qKCta=kLXFc!0YK8Cn1it#9
25j2N_&OX4yVU&Imyn;U`vTiuK{;w>sPgJ(rqCJV&<ayx6C-1Gp!)e0%=2|>haCzp2E3L(eUAU3*{^ZyI7BG5a@{q|?}#MQxy7>po=SI^vLj2OCB(ei
4k$-v8h!c1!}|1nZ)=koXU%Z*Gp3cIAQpLG{r}WI>=I<3ONZxizD4X3$0T5eeoPk|225r3tiK<-b`=u+ZPgdNOM^hP3JSDI2!8ID7h~Vv#N=v8bQHJT
P)xTS;FFP&o2mE?r=c05!LGpGG2dvo6&8dkyzaMztBGn_{We1X&GlaPyh?%g-m%VvbwY@T&1*&jfmBHSv3?7X^4A1YtSZ5v4&z<g%AZh4W;T5F$;tNb
Qp%f@$j&(uR^M9Y`47tjC>0ESO@ual!o>7#NdP)3^Y}U5##Z5w9Pi9CqF#inFVTdYtNC8diScwO=i2N;INk0GJK@vm&G_{bw$x$I*R;O*C*p%&zJ#tT
71p;x<7Sq#Y2`1&%ec*}z>e3EV6cK1f2M{ytufd}aysKy1LbWuiTgz-uCY!Y-&T$V;HO5@&}#UQORWdv$}MgjQtx>RhalaID9iILf%14fju#U*aSqry
YcDlbYJ$OI7t{f?Q+!ipboUwq^H!`L-Mm4Nzm^j5*xUSedgSeB3~-sYV4i3sPwinAaY19hxZ&F2J@>J`6!dITKN^EkbV$Wmw-)6-G(^A9*`C;D<<dV8
8`&ynn%z=ooH5;;YP$_rbZ9VU_u$AP-^b29NirBxGK0i#{HAPMZ<j#i!CRXAB;LB7icU9vU{b7wcIp!@i&W8SfQO3{l$`$#Q*HMO{ait`H}juqEribR
<rCEiye!QX@VfC8FPHfQ^NYGeSJ!G2kLe=Cd8F;QrGT;1>n^YcSr)x9Tg4;;%c<e7b9w-XaO38E%~5G5&dobR<?S?aCJHBTF>K4rhA&})z?D^#fzu-X
EeB&&I9MEFFs>!SW|DR_B7r%~j1U(u3}*Bripn_aQho9wkfk%BTCdxP)ysEyvEJi{KQ9v7DoW)^HU9p+5T7j|KkgE<Wn546Bxgc{CyxUU4##lke;}5H
xX6?61ZkD88;tmr{PZvgF~1r-M$mjA509&8pA7Bqjd5Q8;*+`f0N0%n&O5iEj2ZgCYca19ncg<4R}AbhG5|=h-1u6fK>CCL1EE1j2#_kXBJKsbRMT64
3i6U6FN$#@FYeB(%bfF|>$O`LDIw>90M3t}+!9g0^Xb|V#E}FlFkCCr{}VSg*VAvf(#|HGau~3PdK3K%#|YosQ4HGjq9s}<Y}sLaLY^h{H=N$>DSgLO
5Be4uY$xsR*HNT{wL_5`8uk%i-_!Qq=UXo19F@$TiXlbNEz!08Qh1D<SRH!#TydN1^?`trK+#7)(lqjH1g=nx0x-LGvZ7OxkYl7Q#vyP`E~yUvyg%&x
{_XbFucEO*KZ`t-3Q={_LW^DRTiTcFSogRwSmd%PheY`c{fcm8K^E%3{z8+;^M5+4@1LZRQz$eh4ptBMO*?=Jw##tzAd~YIix_E~>l7bE!G6Fxxs(f)
h|+4PLHO6B-U{dH`X6MYMtu=kVw;JP&#5II{aIA=N@B;Agm{e&X)l9WIf#nEL$yut$h-|uhubUfI9)WQb~#t|7UO7P0<*9~Vv4+zjdc2GAGB~=S0TgC
1APl3wp?d*6l2&IND8MSX_ky7$<DM@rXvB>lzWOUEX5bIY;T<0n7mDaRF6RtbNKbA`PE)5JP*Ex$T4)1z^qQj8#<IgdGBIP%QVia5_xFS?%F^`H$lOM
sCrZv?vl<|ndZT67v?ROa;JAICK41HUd+CQsUgcR29Pcrr`u}YZ$F%-vuTY7e|$)i4Gb!x2s8}jJlcr)`9>4>gzV}%tM;nlpmxVhLnh%<W=)REhEtf;
3&=Cv9onkByC*SQPB=|o5GvVk&`702o<|qxC!89CUQD^QxN@HB=_4z;{2F?ZFS=}^Sa^R)iwO*T^f@YVHhvM`1=cmKpPxM7vJPuF7Z6-M@P6rR-?(Cz
iP15CpbgB&Ff@ES@_@eTBTF7N^@rMV{_Kp$Ji7&fT!^QXo_<>e=pz_>Nv}E>pt4pH(0Lt>R=$tsW#i}-H-;k^KRR1-P`X7lYSXCs6?fabUwAas8G%G1
VG1MWptb^VeALZUD*WHTzL1~S9QAbmi<7&l<O%U&%8)4b9z%>0$Jj*@;44@H*r4PvL25oE>E-CY@1bh+M)!c@=pZyJV?ZqKgloW9a9a>x5-W#L1}$2x
ST<MCQ~CuoyyNY<yA)n3mn-~fk;t6T7@D9>dVf0HN+&39?88>d$7mzr8xH-WGR9N`6M5eD>Pz-%|6UdB61GMCQYM(G+OS`gI?|`RJ9T~zUwVwTG$#u0
d9$cmpM~&)cy6nYPypQSZa%6o2MPD&#d(P`GkZ(RC}7$nzonjlKQZNg62Epwn_<M0vzx3<rtIN#OiABd3%W>Vw+sS8dPu{&Ykdhyes^TL9dV{__ArVc
HKXM|fG#enUXU`|D9d&|iZwzk%)2O}l~%^Iu@|mWNrrk&7@tVdT&&gSv-51}(5dgHH1d#Jr9e|OsOW7k+H}CKY^(}YTEGvB%P~WE?gw$u34XGR)rMAT
0hK5U4+yl__yUAsfgKlFUdj_n%}j7z<%2d4HR;@sc!%#|!_g?@4?ja7W%TxU)xf}^v8g6zl?$e3Am13>k$jf`eO&T=M-4N^*HEX{Z1tgEMWY_frHs}d
O1zyS2g^3X=;Lv^^@J}@M%ZkDOeU2a@-#_gD2K#AOU5g{o&Sipm~(s&IeFNWBL%~|3&#hnI?q-HT_=JPF2;#jXwsCrk#Zf|>Nt3IZD6ZPy;e4=9FnG=
)AM1B>YX#hu%l!m#50SFHW>ef9%69dQ_ZoG{%ai+T!p8_C<1uP`3MLdMyoeL-j15)YLv0n1`c7y1RGR%Iyr6*!U|uEt1cPtEm0{&2PL}wxs$2IyS_Vu
xqP`wB{?2-aO<uGc@pPc;_o;`uGiT{RLri^h5h$KVUrEI*kO6BNT74h(ltU^ctyd-+W7Rl51?um!Df|1&aGMTFPbEGI%tulAh6TS)rb7(NMa6k#vWVR
Lhq@Xq0Vr|m+-+40&X;-nAjjyeo6D|)@OXB@&Zg&Nx7V{#s9!MNsfhErh7>G$mTn;-It;8ACw~Ow#-IX&gYFUn7qgBE|zL5Syi4W3dxfxn@MvqzC~?p
HhNiVFy6!t{(FW-?0`?{J9SYCS-H5dbl(wGAfwXQ-zcqj#C;4>Dhh1_DzF>lHixLxHy^$(rF-$Th2>yNKzWao@-t5FQ)kMWht10o)F}Jbe9tP<=K{VX
Nz`n*aYE?U^#M3XUfEb&8M%mJ+Srt4eHglYorih}Q>ARPu?1Z(9gJi?sJbkj_xmIBicW2+yk6pq&S`^en5gAFF7pJvyxm#sC=<L<XXL?Hw>P6omGP}m
S<)?z=xSr)w^r2BkbF63WwcNJg`u&Ay|?pA%C!$CIEB$S=3Y50PYXbgmwasNp;R7R047s<?V>`A+2%<36Q<?r>i_l0(~Q*erj2&8r;tXjF>@FCVu!mM
tUFv}m<Q$!GoLuCkgMOM@wCQnNJHShx=)xaW^=v#M*jp#<?&w|H7^j~_m56rZ&^A}`}8k-eokAF<m?OGFyk3M;ofxvjaVum%xZ1Y**1~;-w5Z@aP)^Y
^qY;CA)~W&0_Z&^{75bXZiNfN<kbjDazyEMdZzM88Gd!X^{}Hdx5CoSpXW%>fJ~yo@qi@S)B|YpFS(`+YxO^4*`xHp6qAHlhjud0&CFfz$}7eN17zvU
%MobfE23ccB#%|d!(yq?>WMv&@fGfEaluRiH4SyIRT5YQKXA7eGl5~r{g(q)jmJ9gPi9?Ui_C97La>vr_kX-`{ZKa4Rari!%;qs6;(%)eGSlG@-1vsQ
$cR3w9ov`Seqt=@(_<Ke4E!}Kio(6<UQ;MVb0-4Akft1ZOXJG&F2Ib0xDaY7+ZwyLeoby4-eY@c208Yctm4+e8(gigMooZ_9~m1<hq7)nNj7?Y$+5;q
%$dz+D4U61(rFK7Q1}jF@hK|o=v6|F6o||e<Mjl4Awxu6>kRf9tzg0t@7~##jEG6WCC%Q@e-8JHIDy;>@%Y+<+|l4kt6Z;}UgH@EW;{u9M-3b3Mru59
br&;}r@&<k1eB8r3)bDpJ-ll(VCw`}76W1eY_?;1qD-dl$QiP!yuccqy+^=(bMtGI5xoL_nD;sg?<|S#jNBIfv?liRyB2G(A#**dz&w*pHR$QM403dg
zt~OzBlD<no)!&F6A-!E*I8g6q)d-Y48n?Xcy-zXf93rUp(gmkH+Ke=LIO5JWetO<LLd@jqoI;(-5aGZhp9Lauw-J8lqby{+kEmviEq9Y7A5oolzTg<
RUhk}@yWL5I7R_!D`}<s(g4<(P!x}RC|qzs3G%4UkB_iF__LXGeWx=xOyv;f2lIx(PuykBxx!Ns^%$a?#~|=n#FEAwzP*!^G-zFi7+~125co7D+3o!W
iRm9}UPYp<ZX4UiadJ+T2$)a5b52mnTindZBT<4WQcV)6cd|`#DR`@sszV{O{2-I`hMMZ?aCr4?v8Dy1olST+>4gJqv}Kj{1d%};XhG#1?5wqxnj(-C
2%2$S$0)cRGmn@RnaO_kH02vihWq7!F2SG}07k>L;R#X8z2l2XY%>jjKgz&%ra|xIs#uyt63ZCa8;T{MCGSWLyuXgxKz&v6MqUa^QE_m__9blA?&fV6
G*;15H}MKBfe;ZKBZ9l80OQ^g%X9QI>*=+~=u!@B6>nM_R)$H|a1nYqDXJEyiMMBV`@wiqEgJ3o5Q%?#U|Hq&P(^t8Zx+7sO|mAF4LWF79b%i)hbtGo
wO_{i*W2oZ9-+MFsEKL}iv&W>ZeJk_ZdJB4NxM@mv}*jWPRbixeeyxI?*L?<T!gw`z|VGjF(JPp#YZ7_e3W5R;GxLb3@y^v_f^Ppvr^s7l5li7z?Z_(
PTEXNGyo4Qq<Nt<qxOjdNg#xu+>(0lrdgxY&mMntE{pW!3Ovu}ptEb4N{h2exv6sUwA&Oh7an<()Cl6fC$^&m%U>l-jAd}KHv(lR`n3TO@>OUd(X42{
Eyzqd+zY>;mxlha&BdEOSLWA&;Iz`7ZAfM2OiNG?19+P=mh1<9%YqzTn-YL)5+Oj$hU;FMFkOa8uO0kY9(`h|L})$RN1x9W=0fJtKR<Qbw!mw)`HRmn
^xV!ZUG6PG_qnAmYhF2f2N+O&u<m9;JwjLpX_Svp{hQJH0d#W?`|!cz#`MJ0TrNy$Ttn@W!^V6Iw3fG#OU-7CDfS8k;uFqe89gF#DtkNOm%73AkqiE<
%rqmYmP^wy%p0(J&0ZfYVVl>y{6oTnGhQV3Hwvgr`)&P^0t?Yx{1QsUk3XsrB5yf^#46CV;iSJ8<1|>gyvBLVz;PB@F%cwgDPC@wVpF3tZ|gnriv!t|
q0xrBNMHqcwd1m<$iA2~ySggg0*xILlGPL~8kPr!Gtz;Xg(<)}|FBy|p^7Hb<gD~1+Ej#?+B1?QbZNVR_dA$iHl3BQ8yHu`Z}Wz4^8>NCi>6X?=@;sG
cIhr8*P3`&dNPZi4H7V<ai>Jei+g9iqdnlwDvC>Z&j4+`5>)133^26hIVgF>LURDD>DR#+j|pl5(eUb=*`dpfwd*asQH0~hc3h*QUaDHUV5Q$@k)+zn
d9(eni9t6M%Zr2k^W4)?s9i34B;Ar@bS&lLjHh#{c8M+`Z;i^BVw8}}=?MNk83~aCkIz0jW0;-Z=EZK>B6(PHf>%S{FNh0`D|y&0BL(hCBw5*h(zBAr
zWGe6FaWWCJ#aNP-L~lrJwSAy)h(*f#;pRQ`~6U3=A@Hd+;YXspf;2}ra{pKtr7pnGsy>52$yR-Y1X<jOxi|@l8Ag$wi<Ls#mCqQF>M@R?L$A#7iQb@
dHYYBA*Vl}fBO+(dnAOsFpBd!vQkh~K-z`Fk1euQStmrLX2pe>|Ed}gqIaTeX|{`}d;D2e@GOrPo^b&eLl4N|AcP>C2vz>U3_t;|`E1F=a9CIJP1Is%
6G@-i#5-ShE%mPd_}qZJTRd0$mR{+d3cKo~^~g41E`)mEH_pE<ec9_op$h{4qnd9<C^q-}xH6Rz2$|U6&q+V7c%Crx&|kxEW^(FC&l`zlQdOchGG|jG
erfKe8GdBGFoeb-zCxU3P^6gk@$edKtsm&=wskHG+V1Evtse>YGjtKt`g4#3Rf!B%QfobWO<{Bq6$Q0?VPgGmL;3vh>MskQeMefxo|*w<U&1d{py>;~
-W^Uqy*yL;XZ<hlz8jkEkVQ8l&pe!e7s1Fsq6(~oZPXJorm%zI60-S|0&ErI<}Bi=MT{nOdxf*zN26U@te5tP;aY(0bq&8*y6uoPeirm9Sb+XvSJ`jQ
5O7FC8oh=&oU62ydI*r40xYsd*p6Dgzh;Lp{|$o)<Ncqm??44{i2}3Mm^C@$IBx&Jjx6UDhVPw>Mqx%9BB|b!4~rAd=Er^lYbZnv>j-`--wNbNoVFnO
6;MP7)Dazlc$&UUY32>Nxrwj?oQkAg!-6x(7%j27E9^|RWAu_~lqL6<MpxhrPYdrz6x(J^rzxjJ`BtGt<BAHWmVZc`G2Dycz|EHCMY02&7Ygn2i5Oe}
%&yGC8W2VGYC@nef?M^Ba8Bfg^{9#`I#6rcM*905eT|URvS&vRsQbo<rQpFi0;RtP{xRjc40ufAeV?`zuD0k{G*QBho~euZn3%x?#iOA)J1Ru8P11)b
pYh)isSrBad`gKjj68{+SyXZLrdZq-sLs3D!j{#pv%`$@G<X5s{Zsz6J_o&&#|tTwJ#TLxh-9Z8{Grb~c0u9u1C0Que&mC)Mri1s0xJb_-)I~{S!qw`
;zGx5q_!TEDljse3Zvbn%|J+c2kB2EW$OI6PMQXj3C$zvW&_I$7p)@uYjtj;duNKRA5d^T5Z3S2I``YXJD{PhZp9$W72c$`;-Cv3O<=>^U5vTMNXOF0
ff0`W6jvu?QbNo6d2V2nJI;d2Nw~5_h^EO|83|<HSYig_xl3FvyVcaXwCyvupt3_mh+^Jr&2{u_kMTT4b`4+6T1F3Y{L+h`m%hMR=YsD&RTERoxa?5r
ldtRGBGcqIU0UGU`FKlW{n%Uy)bGpTCPE~Q*gdA~!<N#LM!6f{a^v8QKgLnTmdsd@zF8nUA&FJ>#kMRlHIQX31Sg9O>uE~`BSy3mttze)lr5D|zUz|P
tag^LBYfEgVtKHQ$+fxUZHNQ{1RZ~II->RQozAEh!lo#%GaY*qUWf$cvchq@u!*bs*g3WbxluraGr*Cu^C@s5*4^<F1z9KuUZPTNx!kxk?x{3Uye+qv
bUR}W+COmX%4r!_F15?O$}3H4UL7;<*I$q6acbu$0zpA56J1nPNPN~4y7&E)ot4Qmbz{!K_i?m-&nH&OpYb*s0Gt<VXLgZ6FoE7rTl5&g(qro0UvQ+D
!1sZ|mjGtiW<Xg9lD1pvASNi8jg-0A8?TK+B-nL>kNRswk0L92ig9|ECx+`~qJOVdtbkQNa*jjHcxFQd4r1!Z?_(M*q53Z5hVY*PDfo4ZIkoQM-q;fp
Sd;bPpEgfgU^*5ASzUOM!OV0j<E?<JC7pM3LT;|o(3`nFT&UafFV)jUj%jFgsJ@#OFi3>2o_k^iENiIa09X@a)ynpH5CH~8fF6ibFs&sf$Dj~s85XS$
r0=&OK-clIcE9Uiw7A40I>tn-?jWAnK~$k8x7@y2gQ2N4t((1I)PTJf*^ep`U~n@%!0;SIA!~YYHG&!kz$1kbhKykGw?M8a$*qo}kMp_}%9YbfJE!Zi
IK1rw{xP~frU8RPsMJx?B1?1%U(;ebBe{@<x5t3I+UKNS`PSeo!k`9-;G2rVN)(BZxF~WGeJ4W7Wkg!NaJ*zCk<lH3<<HSpF^GWl0|iJcPzmIL@KFvZ
gdr@4uZAs%6NzQ1v}uDWpMo4s!8$11?UhbRr7yTgakQ>HmN1V<TOj^&KTI~hLj46&y?S6j<$tr+1hY2AjapnH5A;BIgdaq|DqfsJCsiI3!{hjp)aHPy
3NzXI%%>Luf`I98@Mj35W{(q0WA%IlgNDg#wx05QRR8v4fh;FdcW|RhEi>vvzB0Z~XD?=h<eb)ZA_PIhL~n5}DX7V^$q5#Hn@0N}zcT`;S%2d6&&4Bg
R5`e~k=ICv7eSUOM-!hEe=^*5Ue{IBMRFH~St8}jM{v&-qoSC5ruS<gen}v(!^!2N!WKlwyOp21;@+Y}No6@LZ#svAQ@}I&Ww9s<*nYC~%hrWH-2n{&
w8&tBb!*wX^t)(OIc7^9{YU;PD*8>~%tqdhsO7#JjG3^=P8Kr+dE#zbh@_HZ(xvEM0E7{2B)ym5cAbEVZ7j&(n1s@*1O60s9Vzmv^{UA90lv_r6fp7|
Ll5Q}C(rC~wWzCgrrmXp9ZM{+pSyi4fZA6wBYc4LA+KvagNL<UjRRBj<E-V0zHM4PpIlAWa*=X|JDTkC#X%nAX_7x!%UKv1D48lPCWvg5QnnCqZ)qWh
doTP4W>jPlmxx6?T4$gl)$Gla2}9~v(q~}JV?*~h0smKqiBigjLbzQ=zGYu>(R<#F+<}O623&0DU(2lo%F<3aUB$CeU_E8udNQdTqg)WM?Q(YXpLjt(
ZHmXy8CSc(W`{~7=!-XuHo7hiNpAh_te69^Uid%oFVJrhV)Xy~#!UNomgO;uY;sF1u_0zdbE&a>!l;vZB+IfJ3ynI#!hH0*6;$fYc^ixNXpm(r86ion
2p9@*v$+MjCN(yquUX%)h1wA?$O^?0?7!hsXaZ)*C}9P)b)8q>NUpf$e&|T=oCejony{f2xaDBGC`X`&7Se6t+ZPod-SX^KL>X1**OBYhbf8E+wM7o$
>bDpJ&boEV$qH(aP;gKbt(t1X1F5*i%V%xcky4!6HqYyviCHyp&UC|eB&v!FeXr5-bs0~WCB4w`Ow*}O1x3nH9_i7c8`=@*T^~jDgyk7?iW!qeB+=G3
8TJBoZQ6_ycu&Ds2xj^=-!?W7Aqp(A*|6`)Uh%er{IW$j3og+Fwj-5qW?Da5GC4~c+dF)ZGP`w>TAB$OPo1HQndO}vGcSZ)kn~Q))gd#xx1%Yl#0c_4
CJ;)a<ew$tYu=3k?F#Z=`rAmA#GjWNEhN}{V)Z5_Vdu8()#fHecSg3f`N?0@zLaharxkw1Ei9E6k~Do5DpGZqkq?0t9R2<}V|Qm%h$H@rpodEDazCXK
*tsEvX~v2jZF2O&@}w*r_)AnbedD4p1a^_4#&seY7}Ox80I$F?{(!r~V*;vdE~dNVUvpEOQigWcBTE6{EZ*qW9E>;qAipFD5Ihr5)Kit`>kU97-}?cw
I#xfG-ITu8Yg1v{cRQcP^<{2Jygr}n;f*%a<RKcF(LkGOao3r0=GM;%q{i?1H?E!A#t*JenY#~qwU01k-S}IRtI)g_E%ExBOh#RO(>?!S6X$`*Dck76
1i4ReCfS1g?)IqHmb8)KR{w2xwS%kJr$&>+mDzB+n(#i|HLo%hF5T4pYiy!ZsqKV`K{8?Ghh>sosI{G}%?f}5y89hGq5{OxxBav-!ST&C-rp2H789c^
6eD|?Du1y(Nh_Y1=kZYhCd>b%&epd$a8vKJl|}@ak}zOXCX%Z|ZdPWW6Ae6{p~?TW2INbVolD|t+k%9cHhcL>x2_je)SLV53Z1PfKcK%wW0g|%<{0iP
eF+()R}dSP$ONfgWrA)QY_JW9ZN?3HTOJ4-2Uf8}L=OFo@4T_sx3AhAZJ6-6es*&V9;z7>f}6}51&7HAxo<r{V*|q+IOPo^TQIfXj|{T3zMW1qDxYxg
n>-NwU-EK?%63w*BJl<>ryYt1KDY9m9}u-G-V`rvsh0i1IPHtXv1eUD7)$CDo?(IWV_Mj;b3>B}M;nMmNNg9@=2LURUfQ#gUKQ>-JcXR<E-_}4S+Y_J
L8A1A|0}+qiv#G$BmC?#HKESzY*04+SpF)B?%k^4(L<*6Y@epXM8Xb*Lu;HO&mD|@ZamsnZK5y$r?kixyV~Ba>>X~yU#%5C^WJjO*5o-0Ix$&5p%}&e
SuML3lbcV0itFxsw2+n|@z{I-UFAhv`>j-1mvqr&g=ab_jvok;(D>kGDe1Ka|5w`n1G&D86ZWB8%A;3w6htz|uZH!mc4c}=rvW@sHL!@^s3g8VY)jsu
I4oUgumiwMp+YQMRd&$=TYtcRuZr8NF^-bpV>*7a-6E6vx*xK2{;r%4P!*-VhmswW5l|K#wVmZ5QLjBT?hhA)nf45jg2>feN$9;xAysMHi)7H*fSD*>
oxMbluS`JJtj<@TMEgiZ4<+y$j~Y#GjorK*ZVY&x5`lyHQaH>lI|$T;wP$fKs{Yua`IxoSev5K2wB|z<IrMuHo`^IqF+bMcnxiR7C^+>NjJyvqZ2O0^
XK}io-Wfqeb?>xuk1;S1xfr^lsX5`V&J^{B5*x8oREPz<T&l~<VP2l$pj;71`EhMcK{=dL<a#<tD{0Cy-1k03?cB92<~@FZQ08-Ax#i1J;LO6oQHw2W
vjSInd;^=+@Bw5}TZUCGR)di!-HyT~#^t_Zs6u!B!vaFX=6&n=4_@ZQ;-u7PMlr+BeO6uA4}4XIGB<W=`1(_G<XO2z8^&IOtMd3Qs1>R>uL3Ezh6g0r
eagp~7ptvWRN#ZNL_-uCoKE#1<ux>oQ-LPx0@GXoG%(EDx7dg{U6zBRbZYQ9SK28E_w9*r9@rwP=C62f_wndi)1-OeRXBT+_fKZA-xIYe(U~FQt(%NV
=O#rXb2ma1Hh#ABG%g$n?6BAhK*xO-Hc!bTe)>8Gob?6?lwHB|T)r-TDBjfFgAC&nngNP^QtxAgy(Xph8M(o{v|SxVOqt!#tmmW-bF>m(YNZ-xBTV@r
^5d4$&`g<MEcJBDacmT4WknT;Kaf`@cf#(-kfO(505<$;p*S3U)iDNP2dM}j;mjY?=nV#uq6)Q1vn_pn4rk=~V+FJ{>|P#6w41!l^8_i-mQFmf+307*
&Ja~sYJE0>p#ZsP(bhP?*f&jPEMhf;5tK`W%^OTKQ$6c8!R^wo75Kz9u|hLSRfng72CCvn#lBNMNNU97b0SrHD<QZ-qDNEiN(C1e!Ge}mjU*b1D`Pqk
0Ot0wb2?(#Cs}?VJt%xTQHYi8F+nJ~71b1;&g_PG;=#*&`t!e!Z9Tl|CWqz1XjgP69sRSl;o6EY#@*4|VxQ}i%8pR9{*gT#AX2p3DD|B|VtLMk{i1=u
fn=^~HC=EcyA-DdUp!VKJ==0aWMB^4(i}0>4s}cE2gsJK@h9?6wm(&>xW;=1i5Tm#Ql6wGNHmPsEXlr(TcYfo1nte3AX)iE@+AA~+hxw97?)r~nU#|2
lZv`p&Pj1LXS5WQ!@1Twq$a3_<9p;njeWuEqZJpz*;IsNKxS#&I}9t&`7TFU)j?>})A!;}Z!mrsjY?SO$ZD#f7JCX2AFF!9x$ShFu*t6Mo*7|<$@$jW
x<0Tjz8UCxKnF>n^*z+2qDK<rfCv<C=#v`U+2jU8>APp`sbuK=R_L2_*~J~zg~uMCs0zoZiY(4%Vf9^e5w9B9HLG8BvWIP~Z`@leprb^07U))x$kI<Z
6=ZOK?1~rmsT29vk~kVE;D~a(->Fq>Kv(8dMFi6iqWy<`FzKSHdqRc&d8f|%9Pr=e@3c8s7UN!QL7BR-<$^_bPuWH5*T`d>P&M;YVhS5Fotp`K35t#5
Y130B++je=;5^k(ICH%J#e3F2<RToOEs<do|E$<Al1F|IvuVX7MWk_N{KiM0VC4XLt@%U*=&EjF3}OJSp_a=3Om4gw9fG+tHUmJZHWbvS^=FnSLan4{
ImrBP9=55VDr_RS9al;xgg)iEJm}F_<1>C{mvVmC`qN~d^W~Yq-gaWG7M#=}B|CV_2SS3X{BZ@YyU;&d<DVpJt0X#$$&Qp~=82xktF$TxSkhv2HA}U=
9*J2w&T<RjP0#>-9uwJBpX`3#x&v?U2-<<f;I6`%>rQ}pLbsKves_D>u&zGg#nE)?eH#EwSBzE^?2qCuyB)pi>{*e+|9S)vX3^(=Q}{5O)7Sb|##8M~
v>j%Jirlg>L@)W=l`d^|Ey4@NOKHxis(h`Duo#eD;bO4Oo!CXgzvBf5%-czX4VR}zyDHT_up@9URW|yFbe+VsxwF|7AO7?$)&yqt1*sS52r_$taFfi3
7f!}&VYc@u9lJ&>is0hintMVAUh<mE`_(23(BSpAP~JtV2v9z>71fT)**yP@yj>=s(?l}-qR+fUZ$O-=6QOKk>%5Cyo*e-3oV|ZYavHL57JBu#<nlX)
1DtZ=A!iEu3E(2tsG|A)B6~*w3nI?yp?)e1*`wkCj5yvzXHoah6WX?SZ$;EB*vg1`{2~NjYM3>sKAsPZ*EJWI@VI68X(QBTW-l58hpgKe@Xp^8Vw87e
9PCN(vAy`_`aVT~WlODn3L1{vEKUh{g5hag^K#I^wRVho0tyNF+mWxX$%WqhE{rdNo~A%i5z;mn3(1%AHF*$}rs<<)I-4{$fYTKdvRfPwVyh@U;ISUy
DALd`erSq2Cu`npGTtSowSxrjV5~R~&qKf$3pex*jr#P85EH;SRx{9Bv~<tVGGHWgS0GKQ_-i`PrL_B><s#oyY|1S))qE+=^hkqs2er>5zSCT^`QjAI
kc9P0Fl_b|f4}zYlqo&Wg7cFJjPtrZzY0GoqR|CWQ@2giBfP{+AGH#nt3mh!RO-SS$@Lf7_~dgvCrK0pOq90R!(O}6pcP*~20Y%y_8AM`cqSurWfF^^
gLeb+dkEzZ64ea5Zra2Xmc<;NtuaL^A7=1NwgyC>%Hb#16zX}3`f-!Al`0cHqlf*=R2A3dQZROZr~258h>WlfOV{2ef<5q*eRK}bw4pdbD_CthhxWg8
V;y^_i;xq?lSOIo&;E1_m@3)xoEFb72SsEim_lf)cJ(1$<0@A{_3PM?*6F~f<u6ZGbpC7JDCRe(YdGEl`HJtLLsFhR)Ch8Dz9$Y<8m@?{z_>K8vrN;i
A@BB&ntT5ZRX9Z?tnx{!4<Z%{?pzMvh^5$GJ6Ck}WnXH+Fg}fkEPjo{q8)CYQsC^53)qQWI>BPjn#OCEJRW1c{*bE};@VXWcv+^}pTW|K53~$;?%zJV
w)9AI*0m)y8$IrVPS>W1;NQ;zvW@YxGQVO#2@;|`Mb|&3nL*`i+S;rVPl>6CF_{}}H;)Rw{vkqAxxt}@URUCO-jYZgif;abRsf%mVV+ra3MtLq(ET?(
C&;@!nC;t|$zF~oNLoC^*A{D@AyZ25!-je`olcO^iIcb|u{f8K?2`cHKMa_VM4q6*htb@=yF^3@4CPd|BF5(hFoG5ot|#>0gE7tqG-L0FzX!0uY~b*9
H6rrga9#}8rY4w0ar<m0)yh5&f50QaY6zHjfN%1!HMMKD_rP;HssF!+n<lNf{V6;nQ@pcIT`xXVt#cC`NY+4mvFKeV^Zg)Sn=q7xPSz7Mk1uzs6i!>f
<9uq=B_q2($m9&acE_~^<-nXeCh1!UH#h?6X~>)IHp?Xh%;eNILvBgy?%5O=K-F@7D9IY-VPwSy#*ss3;i$K^`Eo0Y#U)EBKEP}=d>no!N(fvy2v`kv
nG>k%-}}6Ezu(!U{mM3r!&?f%GCc7wGc1tFs!~9XZTA^X>4L01`IOzAiCK?B%xB}uS#0LdE8fz<OsF_Uw2Gm+c9LMhSqF!{j#=bCwsLxcb27R?*VwAg
b7EGGpoIS7eQUKq2Sk)k9SYBvX})krjfy_&f<*F#z;i0?po+xh@lVOp9CB@JhMjq-_{v)Z7iWLdha)LqfdR_j1FZpfai_L`T^=|692D;Lr<y<W{E$eM
CRd41vJF4C^g`bH&&Lp7X2b~O9L*?|1qKs#aBIyE>(p4RdWNIVf!mm^YmE_?tOlJ)L3wDNkYI9Q1#Pd`ZM`3(m52#jd!~CnUuD|uD$lW1YfBgF{$En#
2u`bMuTRFxOWcJa1HC@Bd;(i@%A#skXkmo$3@4~hiI$jj<@1gtkMV$p(BpeU4@^7N2fSsEX=NiJ1Zbw?+Jn<-z{+ckEv?LJ55fq*Aw*hk&%^AR6d-W6
PQ;M)^lXCG7h-ivR2H9nmk&)!V>=lV!wLcV`Xn2ZKdwmd^@M6XCPg3hV-Cc1^VV<9u6+CGynAaC_;oG8D(K{eeLo9tvQHB;wKE@It+xOJ-nuNk1RSds
oV~k;?^L&=XQ6s1nqKZpNQ;9YyX34RuFc=s#S%u>q8DDoQa|XNhHYRYjUdP<U&iUM%NBet^t-@-Nz@@4q57~qQo$M+QPCwvf1tlU%iL|QGf|VeIIdWg
ImNi^k4F`ir$b5WKQ0!;T3JSH9C`w&CY!{=;9;RCG}jbq7<Ri<u+4ur<*lz=*@uy~=Z@Ln^K>>rwFqr5j^N6^EXZ;BrsMr8n8uHfC(MqdWFg2)M}C!}
Hza*m|EMT#%DX$p&~40-x%{vkZ_SGEOD7)O|MO41!I=<d`)DvIewoSjaMrHFuy)wx`R|r4Tl72<W53qZiR(Ju*LjAJ_PoqyoGT8lFNhV&GPzfm`T^e+
26p^=6TAE$T<!qqxHuJuI)oGxEdm>;ktepApitCJT_Zkrb8{T#iJb%5?i-B-PMV35WX=BeY}SKCz3YZF(9F}6;op7jv+>zwcRgjqKV*UvUr_fPfQfI|
1Sro*2N^AKt7ArGn)^i~awGX|?y#sxk81l@)AAm&%Fb>6t61!GiA^1JTj`Api({pd8~{K?U?zDtp8f%6E9}>6p4hX$tH-4BMm9P7IY#Pz7439Upza;H
;Q4y2^tcgAl(CjXfi~XI|FR=4-H%ZkMWW9SZ}fm@(zh_^AgVThH?kXEUbjitOoxj@<&3gg&e6x8vy~pdh$~R`bU$E4B<STN;!C*No*Ck_o1ik$dJEBH
Z)Fs-5tmX@vK{f>0aNaR5Z7hyY!KBiCNGTi7$y$-b19*!&k;;vE$J^^igIqclDa&iagkpo^v63}oiNot+QMxZMX}|HXP5r)^g2Qq3U=8a6aTf<m+V;x
xO4XIvTD=wauI|cE>wlUWdC-aIdMD*1AIC1X=_W42i@`HcRfeNl^X(Wxq2rQS(+mNjvr^J27E+S_-C4F^I2YGfi8e#L0qs)Qf3)jA{6E$<%h%rXJ?f7
a+x`WH^k69g)3liD`_`_Qx$EA(J@(?X&e&6#!S@Xnm4^j*?i&0jmT~h$pF)E!ri{qoR)uTV#9`7QskMH!Bu1X+N%w9lHM4=UaNEI^D%*8$j#ThC5z=B
To5ayWyYGPA`O&pb(byeO@~tn2{@g{<~R9!{)v%@=XEXQ%;_8S^T!_25Em-J<=frg^_n!sZCh?7yf7<^>#6AJX7zT({ytaHg;M-Di3p>a3$4a=HWnhc
z9<kB@NgJdAAJNOWG5l3YgKjXqf#pES_aL%R7N=|R;`t4#@Cj_3Ngu0q2@uf@WX;awJ78j0PVvyn2%}o9UT->wU8sB^VKi6F|r?}lKnR@W!!%v*GtdZ
F7(Ow=dSGRTp+9L6&YnI8z^TR@!j<<1_Y3C6NAX9G~bJ=oux_NxPIU*cf6GwA6I%rsrT74p$dPVr5vY4HPqC@1VNdOWdQlOO*wnCDG7d5OF4L5p6Lf1
Pq+RU`BCuWNQ*-Al`fu)_;iRX*&BK=TxVpoL4yA7FpZ~p^R!aQ-5)9XyP&VylQ8T;6bV1j5n-Wp;c7xOloYJ55-W@tLYq<fMdFW`?Z8n|3&>wW(3I~Q
<pHJfowWTu=9S8vOL=|}&}D{AEIb62U+j#WV3^m}rqEYJf>{q~MA*F<*S!SC$RU0+F9OQ8h@GWB?xd)OdsgSGcg~fDza_um5l$n)xFeRcM@__*IH#)C
%%(2E3Patq?9Uda(%K<gT?!GKOdb?4Q|`GBAs_OKUNm3{KIA4#NU&t+6=T`am>YnEbHK*ID;u<fpg-<ld-xuu49u8h+aL_543=W&#SiBWj+1y#&Tg4x
I$F&9nj|nSsKNx%Gkjp{4^%$04QjGJQ#f+AfZu;0c*U2aZiZ&tBAnAyFHCE}dUDt&3FJmG`yQ~lgJ|jjtv^PHSU@U_#~<zUCCvI6eEvc~jAA>i)}YN@
NJP4=tK0R!GWL6|ih>QX%U(HyKtkLR>UHUwB>D!^!iaaq-*^7Jgwsdxa~oAAqH0r_z0v*iPq_giL$q1(y^k23i45@FcoOrV*<#toIcw2S2B=5m#b*v~
Ww~E_%rJsL;UZMa<wMU{SJSMKr;O|LcF0{KNOD2U=s5rz)nyB=<YX3zj771dOsbD_PGacUfTz>S=qsuBsX+A@gu0J8UlXT&^UeHSlB{Kxi$}L|PIm=J
tLrs1Ax7QDXz$MHWu9E*qX~<$rPHAOYUIKfG-d1{lb1Tp@%WhdLq5F|U~`-RT(zEKj-uXa<BVL3@$w@H21o6jd5=Txn-~Ei=_Hdo?Zbn!#Gn=(u;bRV
8YptKyqcY`)6pnMWvty0^mdQ>6n)S!Q_*Sgr{iOu#BsbLZrtGlh>^?q#Q01<VEXb&kB-ICkJ5io2Ft5W{7>kf#8MDWiQi&v^*jQPI6?({xhc$Rai@}I
U=$d2;`C{vi6x2_Q6#mX^ranV-dth2?Zo|37Bgk+P{CE+VK7|x>d9nFka=dmgF@{x74yui_vsv>gQa%4wFOf)Y2_D*5^WAEvv@<%qRYowEQ@H98338f
mPTKtDH3DUFl|N0i|{uaSnkUBq3#0n)N~yoz4*W^*-U)~*S5rW7_;|#o=Vf{*UniMLEnd(I7pYqWZJDD`pVw^$-vYbX*B=anJ2%rn3B}c=o?HAVLAou
S~RR!r8<%RZs0z2hDOjC`TS(>ab@~T&QSf<`mWG;C%sEjrRSuXiPPAl@V_?o8fOJz)4Z}+<_A6-fp4|$|HWCqX$f!*dKAHpj`@Z+w7)dp#e#-ZnyXp%
d=<h1XDc5|$rRZZodm{5q3}Yv_u?gD2Ul8TNzYtbqgiM=md4()E3n80#EwxBt&`GUp#{Mlw?Szy#bqWcg-4gXYm}f(>)?8L61$^t<K0YZyt8Hm2}$un
B5`7q0!?VPvv<^tizna_G6K$o)r7dq_rhF4MfZXEYw#bSmn<Wo>u44zQ?eHiCZ&PPqYrzhQA~9BvZK%ylcFpt@#DxcL0Pg`%Q&PVS<zRWCqlCXfP#54
5~e*f4Now`_G3xN2*}fC&}SQ-j3@MwrKjB_8p%R+A{Xw^`{bYq{!v|Q_XlRe1~U>v;0*z2J#&7Q{ey@xI^P!Z)}55@CP}O2X#qq`!M$R7W9WV<jA<ts
6$9%w`1^ggord?we6SgE70F_=J#kh&^xyA&DM|APC4zOz9MDIgs&-LbGjYBriRRApS4}Q5h{8C5NqSpKApjt@A7NztVQnZ68e6qaUgc%buV%eYB-sFe
|KfiB18<Yn7ROur!XjHQQAS-jUGEv;Apd|XQ)A#6m@IEgl>}2Ng$y4(<A>x)w|Kb+=w3kM&}r+}Yun1K=dES|9CoQcj7^Aw^m#MR8zlv-0LQCz!JT$G
Pt8sx`M65$(qcnrZ)zY;N?nx)q@rc?V2xx(3FqJ^_+IP(gKIE~%fEz@N#3271X@q+KmS<M<8pbgLRRC5WF42orYUrWjL9p^<)I^;SRS=>u_O4d=pWov
1kljk`KKqE(5VNRUcm^Rz97>ARmLF(qrPidY{rf5q@OO<^$(d}Cv%h(4t=e73Z?@LR8%Lo^J5d+;JMy$uq?dGtn!))r58&xB%=I5Y67A+`cB4q!;9<e
q#f&dl<fwODgkm~!j1G^wu|%7;Pp_kSkWYjv!aJhkI@%7CLh1gsqv|sy}r|lyKhi&+D2rZh_nhhyRc>k`<i%GB5DFjUmCL%98OslIRe7tD1y=HTP7?h
xK2m4zGZEtaP|L+@tl%})|kz^K7LKmUG9)kmi4|qThm$4s);-kOA8yl-~#KrUgE#^=3eTB(aVG>6eKnY)v0{h?#Te$+qzjan8?NM*lb3R+u+x^(}ss8
*J%#U$}E^tCv0&B$G+|dnsUV^qMYiUG6s(hwB-&D4?_<+HR2Doz?F<}&X9k@1tQo)hSZ~Bx17}mc!H_Sf0;<m79haHA#vK_fa}J@{rKy>!h$XEFctZi
kjFQ0|0?EfUb9|W6e=^Ygr<?SISRFg)_}RAZY2tPHS*VK0~%OzE;*3vPR5WW%f_8bM&;Cw9{w;ywxx`IZ%67sgv!=XPva?$TBkZEejO1u=+<g@g#}FR
qDp%ex^KDiYkx;UM;t&;SN{Bg+Os`c)6_;uGfgJ_X4tK^OMYdap%_{S8$C+*E^CfT&TeY&@}pe3hRa%{BESPU#bhq46b=<>G9cs>coC=dfH(Ghg%ke7
`1D2$`Pd0FU2hsX>}Le5YYl)MA{#Yxt9^&N-gLAwasT#8(ovNhJWaQyj5z+Z$ET1aLm`ZfohxMxXYom)H)~98U05K979_fDo?zItpCAo~5go4w!_x2P
pu)^=h^zEMTo$GW5Lb#l5UKZJbB>PMiMEbdo-cr%vF;?1_wwfTj_%)TrLXvD5B+OA$7%u06gtMiai8|>3qyLdZrMqw2B7D2(dxEOY{K*DA1=n&8Pp6S
-z4~;0PyWdZvX9P^+e%BUXfg|4o0FmTXJR?GBamss%XG_&BP!*=<SoK!5<C!vV9_#?92A10GUoz!cB$1Bn6`_Q&NYq(&F=aKh#wQbG<rb+?tIe(%kmp
1DLCzZOr~y2BN!;;GuW0aH3aEVWjiJ`As_dgRX38si@srFSsC%+akRz&XpNwc(BnwI<+VL7=agau3ULFT40XwXLDQ&X#){P)~Ovbj41W6CP>>0YKET`
lSrnWZ)G)Ip6yO2`id<8&^|E#nM$XfPwZP9+7+E0XdlVyRLbgu2$!nj5#qn^(seJ7X}O3>B8d$b44y{LUgQPjxA-0wtvY`{@kR)YNX>V_ro;+H_ujK-
p;rkBlCN&&7?b5u3ABe!8oCgU-pCAZf+Chdu%{?*aGA3V%)XYZU{S-P*OJq|7`a<@lDL@@x0r($=6oNqXw~tMIS7XT7Fqe0j2q7UXxRyem&%aDLM9Y;
ox}!rG_H^t>s@03pEUe0{%3w@yNq1>Rw~1)=`7x5zpvzMmyXkoWTN(!8N<sqYArj(&-4qeM&elriaVXhd6JV!GR1uWyq`|P_by%>cEtHIsw6V^=lU56
1eQxV%^KYX+UVlkQyovIcZFhIVW@)@HWS3;(uC=~BFj!<z1VuuRGiBaXn(zIMQk*!YGZu1=2`ys%$8#ZN(I8o??_0YZYf}XBjc-YYgl9_iz7<P?b4jn
_&y3^<8{p>U*VBmCo%wmylO{0mGpsNp?Iqs`$z7SWjDV(IB6l+?HDW{e2+JS0AFL3t=BiD$%#AcbF{aAf~oA#I2_3p#sV#6CF>|-fx2G)u7|kFkYr`Q
V*QQ|uo__FEX0>x?e@eQv6l4&*(4~@-?|mFY3V_Zq-|g2=P}7GZs+$JT;!E8C)?y5|7iC;I(|n1l=nUsFWgd|BVA&*1{XOro!cu8R-M|0<gVOxdf1Np
gG(7;knUZ98cF__`!A4pIPnEg^-ccn^P63pFNZ@dqc6h3`V36egR<)qgA_{&%TV&V6G9G?8GyLl$m;8;-SgjjEOfn$D}6h9h`CTshvQ~vI}@u?&W;SS
Kq`K4IPYK;T&MSDVEa1-+K$zD0mAV)x@v43Fp65FV}<QJWK17@8_oXh&!W&`s|(J@L&*IUZv5!t$E&7%2IC9D^ZX%PvtAw<Yr;YzhF9rze1cl3ry|;Z
>NBbqx$z7C*Uu)z1naL|(HK2|L|}Po-)Hg2{EPJ}1&*`q5owksV2Dw!(*>b58z<`1ylKO1VONWy7{=`7nzXqWXWX9`j?<jEG9v-_^GA<YH5=QXE>4hL
%6kCkDL(tF3n!@4aF_vsA3N%)E!ELg@Wia<S4|Ue0F*O4>SE`{CRIt?<B%O$JCY{+=4%{0uQ+2sk#bs3gy*7mGxelP!M9;w?X8F)Z^_dOe$`X|n$7xq
Chh)4GqGq{v^11X=%+YJj~rfGbm4HgY2d$eRYZd}OG~qE{uyZM(NU87pIR(IOTY9X1a|P165#w|0JW2ZSB40Y-*YxzTF}cwUE5B0uz)2xVDe^ta^<cZ
97i9+kt;(yKW8sUWD0JmWoPCgk0@2KZVDf=B^vcFOM>_(pcwAF<hX)eBwK%T$lt1j6l3(z6IOgw`kx^WreAlj5(@(wqiSGqes04AUFH3}rve)B8qZ*F
)0^pINgnOwKFhGlyrF!;^~9UfYf8FZ<~{$hde1fxI>*wPk}l6h?F)b<SJcMTt+b)r*9!c|dpu$ndf!Y&e_R^agdJ14SR3HJrp7bLrG-1nDQut-Es*b-
K(3HBT1o-qhq~AsuXAfi5xlGqB5edh0It;`!Jmiti*+xVb;M<OFEb=h{~HTgO;t&}KY-OZncBd)X3W_Vy%a&kRA}0LD8qq8=J_BOI27>QC2*L%lSJ+0
t4IE?De{#Fhoy)$$NLN}sY+q%bDtYD5p+GwITMR~dY;pSP30>!@(JIbEg{GbGl+T(vM@!zGzK;r{r4cq<u@H3F<HRmef>D-TKUdn#f{EjwvkNVAeSSN
DYGUjIgp&M#|}(kTn|8&N(4kd=Qh^jCadTB!4To?+4p2&V<uH`L0oA}VB*g(V0wTnBnMhG)uGu6j$6E=wek)JzLY55nt$*zlW+Dnejvp?=US{jR?)}$
`Sf5|cB<6fQn^r5!=)se1wx<Zo>(?hW}`SID=BYD(Nk_}Fk!CAMw+WEQfCa2n^L1K?LjiX^Gu7QsXp?Z&T9%cxK6$&qdjsT_?KlN|2aoWmSFf@Grn92
KfOhqW0#cr&AK(~{ROHRxOpLJ@*ZA~;I~T@$YmjN+nzxz5WJVwH2!GOMB?^}*s|rr(kHL^$AAyl7wzWpck3n&XKV?%x#_^vbR;Yoa@Mip6wfAPGYUEg
dO(*Noh%a&**>8|CrJebde*_=1rrS0;NOZwLFd<>A~*@e)^O6;^`Gnq%Ss94lc^|~x5T%bdfT5^BjRyaWdFV{izZ{&T-0@1y2vo{APNVgt;14C)9yw#
$mL&sQT6>Gd1*hui9Y$uVZ0#3X%&Yw@DrRWGqxPD4%^;Dy^?a`gvcN6c6$dT7crj37`4UJ5GZtIc>7iZazMp`f?}=j^^bjMfH(J8Bo9p4_Syx<IQwA&
Ble{Yf;<s{<`KGI4Gqs}e*@mjIFTf%gf@q$QlzpV1HpOFg~CC_Hs_Du89@AsA;>DAA%X|t|D%p5Jw3*^`LsE>a3}U8ZD!-(cBR2OS>~BXot2BMCB-K^
tgh&_wl3}@%C|%4<rGmr`9I4yRF^7Rz=n|df0;L$yPAL&WeN?$PCG>PNyNML9`XxAMkZ#iF-}nouGHn)6ofUkxFFdMNH$&@veuwIBS_~Cy@(H@6<1Ze
;v}y<&0L9JqYq}C&JD32BTnbB`{k~wM(+1qs9UMzpotnR!gqdW*GZo(7Tn)z62bO;YQ?P(%lPtAYp$Wns38ChC;mB7uHq>xvJDD~Qk8KWeVtqe$SrVS
Fqx8Gw5W#YcmJc~Hv(xDZJGR{hT9#KIwo4aQbps5MH)}qwf9+m_}RWHp1)Cb(Ow|_-JQG;CSon!KpXguo8E<^)Q+t^jG3Jc+6O{QE={_J<pS)ok);4Y
3t>nqb@t9Avw|YuBpwap<}X1ZJswQ$)!bNT3!QWhNgn`>T|sb<2LslZbCk`;<4}GbkF`n^Ypz;{MH=^0VSH!O==@>#_?UUU>?dj`G$>%7{Er48YJ`*n
iQS0MONL}+j#gwE75U~}YuD=&>K%r#a02TxslrVx-@`ebArvc+%}TkPrmAa96EBb<{XEI7_Wu14dlm2E?8b<YA{|D>Ggmo9;oz`(2<Mfs{7RS{QPhcU
J0G`+Eo9d+?8wKDuHbcdaK;x)+@<bzs%3g2z+v6(>Ift}{?_C%>DorwQ{6aXPLhh>|I4KazE%Mx8f^f0t31gpoz!Uim?EkqsM3vJ*<q_kWM#Xk(q7Yp
1)4z8iizYQ$m|bC&8yf@Z5+IrI~!yost5D9Xr4TnLz<bv2yu;Au&|9xe1E=&v%HIz@OlqV|CSskSYLpZv;%Hbn(?eTpJUSz04Y9q?P<Z+@%J`|>7;|k
IWG|zWk0&LvTo4AV-M`f%Lwor7Hi(w@fjlhG@I9fW5p{xLCmFM{(`uLIuHIcmLsJ~3*?09uV(4ZBeh*xD>)^Aw<tT|$1a05#5c~|*{Rhe4?E1})ilT;
C;TF$Cdf=%Z|u;mp14gk%3We=_$3l%%y;!u;?EB*@C?!oLZMW$KmJ5ok`85H=FtNlCHCg=q}+-!iD5cOt}WQRm0%UQ<-2&;NNY}%itl0=dn<q8f%9|L
*X5gh|Ku8LP&D^C0iAJ+6n^QNzSp{_D(y%F&7KED31mA64v4}Wr;t^wc3^3x5iK%eR%jMk4W+&4V6hmO8lEDNnwKK^D(DCc50Ss6%;E8c`HD##xhC@#
r!APLe3_;Qw+#!I9e&H_daJn9DZ7#}5T>@AE=BF$*z(V-)z{ffz=_Y6MZ7~ApZO{s&2Zp;2ZV8G#_RFkv~bt~(?ub65uF48{`9W0+>rNb-(`YY|5Ita
MuR=Z?&sM+j|;dmmg^iQwb>LIR_<+_?CZC%PG0mkz``T>SPaii`$Z*Hq)hDQp?E4AvbU*VJI}v3vVB0M7|{Jf9ebx~Yz9vOE_ILFSsEhui<jtS0(cv%
^sPH)zL8-}*<;Ug#I2^rOusP__hw)hjtB~|0P5|IkfwC-H&AgdsiK2~*wSXDR#&@bfF;$y>SxGQYWttC*ln4^J+mFE{&y%|_U93kj%(e5-5Z#gj%3_}
QC*g^h4o>UbJt~h0a?}ZnbfmRPu@UD2Oya(-{4XuqyClE+%blqts_hCSbNnAmWBq=Ne#kB{@K10SyB-p39&)1OjYE-lJWh@Q6p<1(fi>FowANiYU<-+
t2}kb-nfVS`tydySj|wF?xrsDmA3lTYWZ*_b5P8~h(%>h_D3}7s-RQE<2rgRwy5#J66!hHp2*bjtc&ZDQ>rE?U`!vrJd=e7l(Qt&-lL#uf<^L@!||(~
gA8B1!Q9)1gUJTgH~AZS0n)i^O?}}|(BcYf7fY56U&PkA9T-={R(Ae0a3YUj6<I0-Ix<M#(304v<`Q-qn>p(XQp1WVZ&<U2Fmbq(Q#(zB8NmSxm}Krf
*2@WG<z@8jMOm8dX*B55K{Gw7<0`4Td7eC{09H|vO{TxFSMe&w;Sz=dU)1$$03#VX@+tv`h1}MF`sSxP7)0LwgwY5({R0FvDmkTdQghqjo<OLRxdb9>
A}AVe`Dnb*&5#l(NLse>4qqb_45Qbx&x1OWaX7gp+BUy8av}o6)0Srtw*W(sj(!TV8%EpgRAPm*<tQAYm1{sJSg^Qop7Ox>eo<7gIlSCeb$7Xw6!PUv
)ZwN&Crzu|+8yPUVm|aoqnY~~yrKwZYGCL#1nQN!<!5P%r(Ph$J0=PK1}L7#)pHkKd;JsnJUT2yi>OX6-g(;t8~@$QkUvrfUgWp-mwQdviZA1r6q@Ng
zXvyi8jc{bj$=4TNUS|AYXKzrc*@U!?~U?h0Q^rP6#$0t2Sx$kjoItfa2~g0pcVuQ+~WGctQf8noRl5$difd>cNJDMP8&iv@6NJLO|5Jf$ol$6^FN-X
*K$zxo1M%Z1(IFQoy_VYcIKirL67r~NJ}t>-k53l@-;eAy|h@O5^=j*C@*HURR)<0?jcr}6<W7kWzdnnHgw|mhdXES%%(-8nUT!-vQecNS3<w-Ka2e5
Jk>Vhqlu$dly*5OiVOaNFl*b3!u`>L{_(K3p8Gc|n*PHNn(Dj>eJ0_Mp6Ou=)8~0j9OZy@hW@Lm{ZcH#mf6kncvW>`3~qhG?uX8-5WA`a6oHF;^mCC!
;5Su;KGs@6y@n;n{7b%_O72q0Z>)OJ8fs`bSzRCZH2^^#=WGAs^F8Xur|GNnazRv(CePy!y8K0`@fTM9_8E7V%s>YXy&n4SjZ8PL_MS+n7hraeT6_qL
Y_WoZD?`Cj<MwV?qRIiNa3n}@xan4=!MDygHKc?1EL4e3nn5dHyZmg)pekPEcKmvKl*~wa)^RuI#6PgtV`Y8&w6Z|Sy(DnPqXaM)wegfnA#LbhT3QhA
=fF7ES_HEnL}uBX<0<3<Z|pQ5@)Tyi^%R)+Oz*lwJ(?9KLb0*_k)Wyj8V7EUC$Z>7{@I21b^Mc#gbH{SVoVV$m`UKj$Q$<F!8XK4DoTQnyxa56TJ+Om
hB`bPjCI)|ug}vaAE9ZzQcDJC^M{4YN>+^v^iV0AHvRL(C->K$cy*__1(B2_LWfpMOPKTE%;I?X{NClv*sA&R`H$m0Um7DWC-PSZ60#m}_rALqU+(QR
%IlMV$&7ikMMNBE&-uFRoya*<+T9$7pGeu>-+3KXS+p1RF5c0SykARe0wWpxiLoa89%4vjvI1Bdmm;9z;TL_OnL4?+aa$oK{mxIm{V7!`vtf|%!Hb5V
MZkDlDPr!_=jdNL!ngk2Bf={o)CMU4sly^8Xrl7tzEy{t!jH256^1NdjqQo!=sIgBE5E2FU1P=^$JVi62O4pMko<|Eh^o;$Bk=|kMe64Ar<Ox3jt&qh
3CByZ$y7AGHh*2+N9}Uog%oeH;mvTkqU2<Gh1iRQT7!r?bpD|ATMdN!Mb>P6`v%oWzhQEp-7qPJf`yJq&R0J8UNQ229$B$&+DR`;-JENl5E`IyXte{O
acf;NNqdS&VuQ1-z+&fZp|ap2lNEQbSg0XtZnHMdZ!ZgV8v}4e8BZ>2)vWe-HrAb*LFBFH3}A+eJj`qCh4*0Sx+aJ&78_rvj}lS$zjV{R1kCf^KTlt!
lOTR+ZKF~K^IA{s0L&PspC8o%uL})|Yvf@1)mwT|nE2}1j~*_P`Ju@Rr}_tW1TSN@I8#0?v&GET@MK<y-=(+OB1)g-gmNA8&A?9bN_H^$)rtIfcyI5B
*&<V97hGgauW!%zo88on!bQ|EFE%?qV;oP_J%aZ*1~$n7Nm8?i5hXIYG26j3Ck6<UhRROgp~7CoHnb*PCQWgA7K3OvI+gRr6HLU{68n^rB_;uu2D8TM
n}CVU6Lbugs4EQ*937CJ%8w!9OiZ1uJ_@$xOFnb1+3FTjTN+d{t9b`za7XqQL=1#N8K8{3O-_sOswV@_@XYcZKG-3)t<SwNVQcGsuLIon^LK6*;1USz
QeK}PHz?O=gCXADw#{K`)a_hGjnDum(#*O>PYk!7LBgc!a{azSrq^)+-3%wM(`%Se^%Yur7}dSadrg{!Z6ROzKfnA{AwCtiMDN3qeP}3+IO~C?yAc78
@4m&cJPTBCVbgagSK{}csFhiT-&8jhF4sHyz&U2aizIXO7}@scm2-d{LUg~XiBgc^WrGA2qhP&RQ$AcYYNsAyYi!0q^r}$})e_6Txr1M9;#kxitsJHe
YcjgMf=`Ps0F=`Gp>pYK*N@H;gH!J#(=BbC`gFke`<Ogsrn?tT*<<hWVb9cp9|E2vLp*#UecVb&pG0lM`{r)d`O&_U{Q^@JGLJ>o%ACB6`amFWMnT9v
E=O*#zs`5D`PXFjcvl*<kW-FoL3dw0mgV<u8`PrlEShEe3((~V5zc@t;_B6+{?fpyOe8Fp9CQ$+L#^e>g6xmI^Vo!Em?l$_l{G{QwJGd^XDZ;uigdgI
N;oFyf~b@Nyi0DJ>X&8h-7?9YkjZ;d@d8VG;V5g7Z$hmQ!7e)q3ut1g1oWr*qz4zyfm|GTh@uY%U<hL{!VFJLu|bU1-rQ`K21B$0WKUk#9TVEfom}lr
SG>G8O0(EdC3!UBk`FNOtCWL6kb0Mr*q{TF^)Vcd+>SsyWcdwlh*2i78iBKeyBEo0dK4=jU;ZBa``O1#pYv;)<dG_A{Qnl7-0#*<K(#k4!Cy>I>YlwU
6;o`Ajf<Fgc)5Vu?y`S2q+GO;WFY~>=V~ANY?Y#?tQ$@{8K9_7C-A=0vPvyJVyHB3cm$VyaUZbrW6MJJREYeUx+)vg*~8BoK0!VGxiikB!^3d(hRUG1
@EB{5f^u6AHw)P1xcI~l)gK}xc|UTeNB)Z^TFk#IEGo0>SJjXTt2Y`>KMSw)8MZx<I66?h-SP8K;Kv>$T;J(^jp}qv*@uycyfBWNsY!w~@VaRJo7@N8
&{A%bgq3me%@EWTS&#rr+)T+(MM-Lvc}wg@3w+EDVagwy6Ip`*H<0E2b~i8GAk-UDvB&A5S&s9?$q>s#yWHLW<D~h}iJncQPjk~J_#=ryEopX_97Oi9
GHQ}c;C$1`Uni<B*l|D`Og${Qy0;Yl9wJYi%lb~9(i(JE=>zS3ZHfRmkVv`k;0M8K4i@>(|Cuu@BNKU%w44lfAW7O!;E~rOH%-6>&bVwsZjub-;z(x%
rmPSKBKr{Do6)4%=-DhN=E_I?oD#M8M3ks+ByyldHRr{W|0SB$bRTFC3Cho(5F$mK=H*Nk;_K&QB!8khy*DBk->5rt*diTE5t3K9Tv-w`Ptf~t;u~%x
b#}8BUF#LhWY2px3NJydY{tp=ib~v+Xjg3O@_hFYLa46VI}B|F*>HKvwr1%c%!RFqEwwEb%>QC#dxw+fC8e@te>b5J8Ek8*T3UL5e(5(?uFIKy1&Wq-
F?*%MR6o9eTGgTZBi8)jxsy_s0NLW;0eE0<>D0OYj<IjcNlDwApe|hDH$X@@j+|d}&!W$y18)}6h@}v@L2-=XDnmVD`HhL4iroHiYsO3o=csgEoMUAS
C^dD!&7Q{TVYJBhfPPBdk@=@L;;61%t#w$hnsnKa?Mo_)*^3PB(KiG))Lx6LVJM7bzHpy+-Cfug6BzEGWQXo(;`;J3r#1ox1wq(n#-sx~YKVIP&xevx
#t%B`T%0dT-9n<so)A!_I>eOOi+@0}Eqam6e60<9hNA$GovX`nROJ^O#MxUeAKo9t0M#0142h3J&Q#(}WB?SbI!?3#(vU1dOYRLMo<t(14W9^Cja1>G
nPkKjomXX|2Jx)yM(U1+dF4uD-t3hGIGW{E;C70JOL?AU3vwW<KSc2`OL}xRjggz1_|LR!65nFNT_cAtR_cHz0(`XdAc{xSr_HocYQS-tE_iZAjpV75
ScOj_PZ0-{?m28P9#UMn@Zyg6@cB%TA*5>&06YzHwcH}Ih+f*bfJaD2q>}7cP!leMBT=Z$_eTkE4?nn`FBWa=@dc*Wq>1+{kVF`4B#(>)gm6D<b@{L3
q$!l9qlELVt?-~Wn)tJu#TDq(MQbH*+)xr!m`JP7J37&R_WGDH+|IO6R5MjKW1Iet9U|pX)?9k%*|Ct|>#C=B@3d+fj#kWC$0HX<icODjlw~e+X}%&S
GZ|D++~00V7}MS(-F|u#wgtu1g?F#+-V7nm8-w9eBR)9sBl*ZABRy=fb&FaYl5ho^CYYTQQT4u+k7c1O3m1)pCNQ|I-KgakAvK;E0L+s<|As*gMjFHh
moY6SZ_G^wH?S%+UTGfB6y*{qX;5>-8_lNO5Oa{lrlzyiG#4<5jd5|tJ#c(@lHgX%;ZIT}1?E-qP>PKgL8qRMFi(D!P0w_0V(5>~CNZNKUVLsu%Mb|v
Np?bu$adk@o<rYmtqW+S)SR;($?U*4L<>AZ?H4u|Xf;uw2CI60SqE5}pR_%`MuZIytQx4L_f2N8BsCbIrP`F|o7rgk-18YNRA10d-)N=kFV4LIsjF;j
UFMgBoN|bco~ou8j?aGvJZFofbE$o=-0oBJ@5=tfC6qm*_rDqpu+upRdD8DPAP{Be8^f*hXW>nU;VuS(W=%l_E!cl!bQZhdI8}9n<z1Hn?hl**=)$AY
cI<q{_)OdIU=IiHUN+I3b#6-hA~3MokCE(oce~Ru=8M;#jV)U~B^e@5<rx|lx#V-!&Z>b0pO#8wXXfSZ?>Xcm8t8_iN-B;?y{D*mT&wh!_Tofq$0TW_
<vQVbc*7?|Bx@3-^*4#|wc($`@5_>pr<&H`3=V2SR=@>Wq;;)a=E;D?H%CB1>X$`?Dq;X)VwDbS;7m4?dgVmGKL&D?_6QwH)^E)&e%)^?=nzBUdToxx
{Wd18QKJO_+3Dka)0SxS>H}x|59zue`fG!k)w7E^X4?2Ug)2sj3Cqf@2C|t~<p?5dN4&U==hQx-l8nW8-^sWuD9L{<3rWcvS0~g~n_m9=AK$mQ#1u}&
Uv4I207KK*{q_))&~qRE_`IoR<7jl%Z6{jockbzE8;Tn}2m9q*rrhwR=%dDM-$1%&^8fb^jD`@Q-rqIVKb!sLiHsfj%k|-QAQlC@AW)~!mHR;E@T>G!
I@s)S{>v7V>rNN2a!Qwl4^!Z+iF3z)NkoZeu`KM2osDKnwcH(PSw{KhqO^|X`&uht!qJI@S{V}D$hTn+RA|0-79}ydwcNG-LOW4I(bC^N-Q4=(?rxnV
2V887C$xj+9q3omb{s)#vjAjF%eEURk5nL0Rh11IUD&xpvl-d`z&6F;Al|a#LLzy8BHmL^G2_!a$t$*bWi=)KO;-4ks{F}Y{A2!oL*~Fst+|0sG)s%v
GB^?O>|Rp;4b)1F?qTWftr@$g;FnD`mH+%XSXIb)6WtD6MLOU$2WL1oGcyDTvoV^NM|B1UG?z=MzD)nx-?y=>xjZH(x!wt>t7AwBmsgHeuZQp3P|8>G
*L$1IL_!g&pi&cm2phk*^{||aOQA@xKM_la;RBI&LPxn*IkclV6en;t4Ny@XYCcmtQ3YWoIBIIn6rghPbnCngi$016iK50}=CpsVn(4KGVMs3Md%fv*
{%EOD0K>&xATk~5ifRppxuxlT=VM$Nw9ISpyGWp{(F;v58DB1RX5-NAN5VhGvtFb`2!Jz+sppFebbJwZ&o5w`wt2`z7!-XXlG&SRg|nY50!_gs!!A@n
?n9M!a|4p|vQ5uuEhI*v`(AVv^G0@Yt5hmbUBqSZ2#|VEQ}f92*nL2N|7Qdl?xQ5W;D1}3J)C>w%#Szf;q%IlD?8;QL1a{*vrK8fOuSiGq0YdesEXB<
A#b;ej*Kr+OA-{cZ*$HHT-oFMI@I8V{b^&qOjC`~0eTlNB%a#{DIFhZ%vHA^5FJ|}6fX6OS5u<F2y8p|OM%M_(!^GU(?p{dLF99<i*RY%F@fLG>Ye8k
Gx_=v5BpJ%xi$U=F=LnSSGq(oZMClb>KCFA?TRmlng<UHyJ*~Nu+mc8s64t<wB1mi7K`T_iEj#3F!Af+^Wq@fR^cviDxDWBM3i5Jz)b@th4EsLq^;hE
&)0TNt?QOD&8cO4NYK(pRWuN-!rfK!m;Y4TLxg3fUc$x9_df)-{i=j4q8~Qx8%fTa2zQHcU1#kwR4@-(5m~jD4A{p3U@$pCr+))eK`Y=~V-jvSE+iG7
_E&nt;a|PHA*q$2{pOsAN`SDTwqz$0L&(y@fA?8NS8gwm)l2WP(dTy{e4IGfK;38er`$}LsbT6Bk|U|Vs${!Cz7?eIUzn^($-%mxVA$V&E3>#qXWEs?
{vlVg)k!te<@h(%oVDLNmFRJezKtur$x8EkQ%`oj+roOy-fkx|%m=-weGfUum3J7ZCW~;|5!ACS(Ga^XQr;&@o#CHm&durUY)fv$`=($pIj*+Xs`!li
>)`y`aK!h;APaI>30{kJ4j5fBU}{P-rdeJJORgVc*WN)QNUrclxxqR?zz2v;*U^PXA{=Fy<S5JlDr>Q+hILufa;|8<u3j?Oi{2g>Cq4_EJc*!3jVbnh
3JPI5s%MfKXw}pE1A|1sKw;)4w9^3bj=@P%BYv2t5SCA=uWZ4XrYb8|rOC?yOd77%Z|X4bbFU|Yr=3hlRDymXNu)_GcIqX<=cN7S?vyF~7?8$&-Cu>=
o<MHjMlA?)F%F<D;G0EiaE9`d9#OIa)?%nq?V_v)Mx7Lh*pg=RTtlUvY3T8~$&EVA^bf(lBg*B;<XLObSw&H$<9CP1D^z>34qgY0Tm~8DcFCYR;||g?
qxK)iW$bukWx-Rt*m*OaPDkkYg;a;aS<Q;m1=-2b9-X<H8skz-aH%Ggu^w2Te4_#Wy&zT#eOh*`lC*P0-)lWJwIcv-+=;UDOP*aWiMma6S{-_j$uhrM
k8}%L3Zb7rj)?x*WE46~KbEj4wjSi1m<htQutI#rnF(#CjblGV1MmZGwY`O_B6YtcE?DS=?OU@a?*hhx6*+htKqpi1qAVDyy$+iA6v!mnf)hw@*O%1X
X`wmqr!}VSTtBl%)-N2uYJ0iu%FDX;L)oBI7Pxeo9mo0@T-ibw^A5eiJHX89efU)iU(%~1<J+nd;meXJtSM@nJ$QT$ZA%#INTa!JhzFxKr!b3te|5~#
OhBU+3a3wohIv7Hk(**zqR#x(h3DR{;vXB7=r&$yGuY~Bp3AyP22{XoBL`U7ZPz>7WRvhIZRR-HiY5FZV@PWunGI_?tbtn%e#g2Ka=GBc9;yn}%J(Zu
=G-St-@$OolbXaxdfXEy#vf~g3Nvgu^(J;Ud-yV43b&lU|J|&re*@fXV+b_OzToyC@f_>w3z9xN^{}z3C1{m1shpDhUv_3LCzN8EE-M(82h#K1P|pSb
Au2JXDV{b9`!s2mg_SLe0LpgA@n%*7fXS;%NPTn;NFOVVD0m3bf#_Fp;6%H|%tCCYD^m=st0Bsw&(D1Pv)Corx$4Wy9s&EAvMLMpI#kuYTUbJ2bW`yC
k}Y#&(Y<XgUe|{X2U7yEe7pVZc#b6wTJwY1uv__$UxCCnw+($6xf}N|RQTL>Ikc73^}W>2#k-?@w{qwCDAaJx45A)z!mZ5_Kzcj>k?om3Y5zc4_PfB%
-Qc)k7K|@Ut9B71btmq~UB6s{LQc0z7!mJW7fi!|#D@G*fN0-?Nx>w`6bx;%&PRKLGStQ^lZz(zP$b+BBgOFtazjd>^a3krcqpQ3JIzffxq<uwuie0a
!fbk?q7r?$aH(Ar${N%c3TxVlSeFV7TuPFtQjl?hQCg*K?r#)3Jl=N`<n0A>U=m1fweQCGzaCwB^}GOLR!hYrbEn+O<c?P|gAUGe)cO@w6<8Z-sVZko
*iC7OSKq68rB2@cicfBV-221!(4a*??0ai4dy%K;pmhh;EUG*W9`X2eD^If3x|JC0zlO`%=jy^Sps2H*mSZBiFOIqLS4u2QrI2<9q;x8x8i`i3WjTJ@
Q|`qmvldGFQeK5_Hp@_Z=~$?LZ&es^Vi{%H2>-Oci`Yd2rWen%Q&Yk21pDm#fFd(>k$3<r{5f@b;b$Ey2ogyYc6zAYU8l>7-cQvyv(tEjJMN)qv`?=@
9eD=dv+;?+nc^f(7SO?JQI9_pxs>P!-cHSJ)PjXkVq7a4PyfdxT?_btb{f1nUb=B4sR%UV*xK-P&rq`Y8_z=mU?n_~6vCGh?zMv8DwAy}!a+tR)hS9W
Ez)rK#812x*=i#~{~xiZ5W;2%N3t|Bjt@8J&ff5stHKmWRe1{7L%OZ->#HJP^jo`~wM6Bdd4Cxp^kk$rO{&@pP%#DrVW7jD*3wn2;(dCa4vevZe&;7=
JK`t|K7@UEc+5Jp@_R5bXHTJ`@KWd;_lKsUEspTEGiVPS1r$#JN*AVa4X2sdC$z$l6gzubn+f&B-RIgDS@ZfB>cewg>*gjPxZ0>}a?Fgz?0K0#t#4(!
?!8eqS{?D}Ntn)kMHWYQ5HM|leTAdM71?%hvq7k9oJ8^b3ipi2P~0NLzl4^lqSA6d3OwWa?ttV2e6X1HLaS^jP6W$iAxi+5POCTYu1w8tL1?v}Ja$pC
B+G$>wXS<5!{27j<-M)#8GEv$1crz;*XHdKn*t*Fa?;@BXlh3yMz=SMiYRz7=Z>()-{#EY;oH5XFt~%&!Xp#~$0~M*Tbc2S%j1d`9ouKksxcyu-+<$E
a72tL6I9DTg|CcKe(>4Q!onWo+REE25)L^R53NXTb0Eu^P*Am4_lKtERcW;&)=s<x>66P!&FZr{`IwV;V>VJ@L-y+1`4imx?)O`mYItYzE$@D+GtliV
WuEeF#jN3%|2N@J0w^Jv4_!Oz<63yH4k-!?L>b<@dC8o}YdcK`)ULrT{E-19e;W;=Ox<_bI7Y-fk;TS)29S`qc;H2+LlHy(Ihz2>Z|gv4rsTK>@*o{$
LcOU=K%8{xE%}p<WHgM%V^p=zo^!Xi4o)oQF+`M1+(HnSB%K66*}ShOzC1bcMb#BQL(W`LS`4~mbq9W45}zjMTHcWuoD7PrVl;(r1xhX)$L^vyR7^5S
#8SS>j2O4ypp$Idzn`&*j4$lX((u;pXxhGiCeeqow!vR54ubqaSIy*HLtwwgo~^zm7;S&Nf14cAX4oUyH|zw|xmJnCUu?%=I}zbiS>FQUHq`{0L}Ole
__f034d*Z0lT9=v(4UXC1~rx!Z@es)?Az^hUHmgT4tn%d9bnCL5}L>9Gw7g1MvTNkLXIaY>p5pc`Gj0iXja@)^5!KWE0@91mofkudGsB>p)dU};mBD4
%nwUqI`t&~*v$uStYPPq-aatXGcIAb91MifL<ozT!v=}<0a=h~zk9Y#JQ=N4f(ZV9r#`IUsLR7-`!04L0)8&)779h`F*8Se;a>S}2CzTFu3(5%ExFo2
W^^`>gz&%U;)fcQ%axV;dhWU@W`LVqPTcySWf6A4wKtHGufL{@)AYf;Diy`#knWjW&6qnOEEO-)?M+$gsSyk&MpFb-!h*g9GATh9hdwsS5YLHdu==*~
o5y9a!d2L7Tf}W~O95XHffRUD<gyfzwH<}4NDb#%>u9(^fA#k_O8Qaq(VXiq7g}EXy8#^YJE^0Qr@b@~`EdC}oqSQEl#i$rtHnKLnh-zB?lAV`W&sxH
8xJae`EQJ5%KS!rKgwq>wCOnn1xke1yLqa9<*VhZGPc6TkUT_&ZA8d1s1L1Wj^U;&8C2&CcdR_)8li(5{o`wDzND%?a}ciZnP3^K>p53F-)n)yEA5(d
!mqz<@>y?jLw=0?;)I2fMASN6@WBlZAv2|!rYl5Qt+Ms?Ih*@~O>JWUS!?z#)^Ig1sM$QfuB!pcjE<$ZNFS0<wElIi-y^Y@63(XjdX*)fD4%6eu144-
^;9EU|Bbm7hUn-eG;2JGmZ)>p;@vF%o`aY}3xZ14<VBxX=bo^N`UI3+D{UE(&`RRb+Wdbb=LkxqoP`@>G&It@{z~2KUr*m>l`1C~y^_mlU{Mtw;m`o_
d@NI%ft7BBxq;>nj*Ddr);9`3gMzIxr(y6E2sgdgRudR@5RAio4|}iG?L)=EMQFcTLV0XLHT*E$_aw2<Q5$GjiE-Fod9@*R$2Ci?8xB_62SA_;xCp|%
rEQ9r3I;RAD)^H#nAJv$u@~FtxGT^(0N5Pr;V~H=?DZ)Q-WR)$>B=A%l|V^udeB9nG4{dmE2Zn6ZJ}F+vcm`gGTxWYkHD&3@vY|kk)J`x+We6?+>rr|
o6ed>r9-QqhxZ>Gojb1=C~vKwS2H$Pr*zN8pZruE*_dsy-ngzN1$;Q_;q`b$K(!9j3azckWGEN3d%sI|Bt}yYElAu>+f@g0SDWz5s3f@)Z!R|RiCUHu
{gdA|?{kqTLN$e63oiuSE8y^(u7#|S4*fkRo<BA3&d3Q{w1atx@(~@MXo9BnL8-tYNgves8}ybfKbuDTyV(N4iV+yOn}>2oXKj|VY}7_8stgAiXys!6
_sH9Qf!4%P{&@C!oHT|of#=!~6xlWNwG}RyN_H$fq2!qCvyl>~YsS@R99`mAfzS6i1s>3D{dC8}bB?d+t&ni<%LG!sJFc1e;$%}*Rs8~o`wXrHU#b!j
;u-i9M{SJ<V?`VSw5({5e%%bFq^jPmzZ|2$A;@f6S8jQhheCHdaJ>jBT(Y`37}PZk9O_;EIPyXyl;p_yr%mrTiBGGy+>X5W!K7{<ObvW*rMBD+1NtA~
6>ZpmU<FtfU+X&}q5o6nc|}4=*$=wzUmb2Eq3L086bH)~0P@fN{?PS&k3&@np&D4M)+#G2aYE{k#|HhQF?0vF!vBQgI3lPf-Y0HtYp(1<1XB+OA8*tz
%JnYeN3cDjB=ifixNjc4hCtX?ezR-TtMC!Y-LJS?GXo~{Xgy#AFAn|F5eBk~oihwZKl0*O0BV(7!^^P6q8xp+sh=+nk>k-$IYVp36z3>*LnMWx_wP4l
R$(mC6DdGYoHF2bAI3FvzH(XmEaa2tNCnAhXJO+w&Sx~2=qUE50vVD%rO2n(U@VHn>gbzQJ3`o(niON7cmv^Q8-?mgWv@)PMuxeooXyV}w`WE|T&dpE
>$L*-@7-Ls#1Js=fwz;;IPY>F1IhT@n;<cL|6{;Mud{|_Harq4pG-X5oW`ZOG1w-XkMA!-ftlC&n!57hGn_5Fo&cv`A+28lon~5tkD_0gf~y7<=*}>k
EvL^iTj)>dHcU$FBN{<F<hRPOQ3x&Qgf#ni+|eyvHumbey+0edxbcY~#pnvkr5!1TBQ!LSx-e2#`|`-O*lkCU{H_N!Mv?HA)o|70gwLuasHy@m$ZYLV
apJ*|5)yxol~*1zBevwypdve(Q?CV;WpX4#<D10D3ScmP+!muh*%{Icb*<=MnbXK|5GWR?rlTFnRKg3>t7Zhb+Cwrfm`?6TUbd=CBy#RZrQSpn5cg__
Vc+s?_gE{+t^n>)v#2V@20|O*o-_6n$lfrmOP09LyPH7WO>4Lm%jL0}l8UW!w4ks53Da4pR>W6HP$a=)?t8|HF`F!rvcs`es3_?vth1Y-<O?<Ecrl6G
pAdApo2u0jEn%$sK*PDz4jXpuv!A81SO{ku&@1ID^-TNK8?qkhAW**vSoa!AD1*$0m(#XwynLr)zs=&K1LB9tk@*B4?gjGItQj&DIsLnINiS~_(|zR~
&<1jg{laYHK(kybT;jkd_`a3a{(c;R=pri(#QdldK_KL)>mnDUt(AgoIxT!7A@1#+mMMh}Q_Tj*TlJipVx;i^Ov%tz6&gYOn&96{QgI&fEdmvwdQ7HH
8b8Xf@>kDZ*8%OzN1_At&p+_DR;V&LJ`PHrIVeLIYGV5PocIQ*VtP$T%kaLa=y|S_?h|#8hRfb+?;{8Vy;;;r$RQ|Uj*9+>t2WEc?6mhp+t;mk)O1ZH
JWA=q=n-CXivzyLk!>^G!YKIHlLfE>w6y-eUH4GFS@tjO!xABVtq+31QC7Zf`sGAV+0KRtOxsu$PXx3?30oH+pO+|lcxE%BR$@J{|KEB3Rc+E1`XS+7
I}_fnrIEgP#dmC9I{b~w&=>JNccZe`-HW<OmtP!M!D*c+S^^Jn52CpxZ*IS6yRnx}S==HOQy#P)Uu`XGAW#*l!v!068O<L!Nom}Lu@(S25P&#zoH{gG
Gk|0=`SVM>@gqWA>r9+-HJQvva`dM!SB{MN!k;q+_w-`nVd5=ETAZ$SP`XUwoff(v0i9{dP7{S7MPi>{02DP?B__JUR1}f)O+>AFj+A%*lg;?P6r&C<
(VZf2b<NO6)pRhBY+j>61urV!pyX>+v$t8Jkt(Un{>R)EC(dLCifB@`e<nFG>9wrh$o_1$3!yfJ@;_<|k^$E>XFmE02LZ}V$%4E;_bMRPJ%h&8_7@#U
kffe!|AoM8&h}sJsOgZ0EJyd;8f&>*6TU`6i$|&+wx<G-j>9xCiR*F_xUC?W4p$Pr(cCyjKv|f{`T*%&&=}A|+Zjgo0;?V;udMx&^cS1(C1XdL=9h)s
JYrPI(fSFK=rlK`+5COaXymSTz=mc%xQxYRW4u;=-c^JI1Y)hBvk3jf_|6n&OLm`c<QbbrhAT4F%Q`geDNm54h#<f)NCKzqQ&>a69cA>#NsH^)EXiM@
=K(4&<Uz7v<a9}n{B||X+x~KmNeFT)Z{D#e28x}4rVWQv$}%h&l*NZs%I6ddQyeaic1Gj-x&AJuq@ax<dP&K_q-_uRAvDJG8z0dY{t&ID7br$0`0Om^
i5NN?oRr;*X$+fmckVQVq0LU45bIWO2+N}R?=PW*c57u?N_#mEM-8=+8Ajz2>A;hQ3shQ-f6cMCw$_pb452q=UMjbZjWQ{%6<wl+RO>~%%fH_rIMOiN
vQa~n@C5-;#-+(^)(*15o2qXIYVfq^73jZgXW5)42>5$x2x5kwW%}}n_;1>oRG{U1U4Az-iVHiVAwzFYHX;`ZJg8*P^I2+BivFs^-Xb4K`17YZk0B|(
wezQQ$OJy<rwxZ7(%X0}#Qd6l8}*g8Ht+R*Bhvn0YAikZ5CF&SrT<jp{w-6`-d+GTgcXHhop!Lur#t`hZH&EJEaGij5N^ZynPlJ@soxdO&H^M8-MsX_
a4oozQ4E%`x<Rc2G9&<G8<9~io*^3#o7_xt-a`Xi6h$~yQ&#T2Db3p>f&)tVq>BSR_m%POP|}UoNIyhD{7<8tgvHoBDvjr5mR~gLb5unb=vGKGQRp6^
^`YP3f$!$HQ#O*^OiZvy&^Gx}Q>=hB{WtO5WF2_EeDq(llmdS^n?Oou&7S}~q4WC-GoELUFAL;LU-aid?nnc_zj))J^nwymMUyhQ^S;~Cgw@5Mnzl21
_KD5=rv_q44mN7IPueP^)A{q!aQj*h&&SOhZv2ssZ=1zK0wkumy<@`IXex6XJQkS#?@pa~$Q3+@H%mmYtIKPr);_dAoFu2R@w*x=tXRwfTGGf4*^Gr&
EE2$;!BBl3%z6%@Ct;zbJ3TN0>-fWRpx7{Fq2^?erZ!jt<IIJmp|UJ>4D3jQ#<s7wJqVD`5Uqda9ASE#IG#x>DWFZcbEbJRW6dCOQr#a)Gu2pEZ~r-S
Ip=|3mQL?k*_39c69*=WHsWKLI!~{7(kI(&Ip%=6dx!y>1`EufW7ZzxzX}>Azt3XpvFQOhAw6)hynx!>^rcdG`%U>uw@pMoN)&xDm{<^V`jF$2B;65{
>EAK)&~!RF`+~}<B(Z;ZN-cP-*@2=EvbI9Geo4zRkj*X%o-{aFH2;=pEm?WC30a}sPyZ`p;{Y55rc}gjG>m_~W(KEb0A5w9zIv&VQL%yo-%d?-<&Q~;
b0W<^){wd}c9erw@@XiKGzWMT`xc7b%E8Lw03FEb4WM%oq(Qg|ie^fadur-Pi!Jvq4`d%)6+BqTe}i(6*mRHKy7?+cakNWSGMxfyg#cWpo$-h^AV3=|
j)7QEC<`)?#AlK|gT6A<SmbRJJz65Bs<`Y?*O~g9mu8Y5^OaBy9_Iqc5F<*ZG)#`I5ypkum<-Bfd+7NNd5ARnxEFS$*j(@4(B+mXn>LBn#=6*SDBt&5
wS@%zgYC;wg(km%F~g9=;q;QjhIiRDpNXM`zv<zZN*}B4TzU}DQS>I5CD>EYd)M-*n-5oLgHQ0K+b>KMS$X^Wi3abaIik=cM<hsSVXOv+A9ab_{V@5H
^Q@?N!=p9JDW-LQr2DX5YHe%Uu+IaQ6UXHJQ*A-Lr+~}0K%V!Rf$lsfoQ@&60n?gGN>5lkE9)s;bZCpzTG~9f%LQLd`kVsQmhN2?6;#GxqrZ{<`vMP5
aArW`BdKXZN!h)<Dl^FXC^LkrA*_s%dCyvaO&@dky{U}n#CldrOK9$C_~)&TLmSRMF!3N=t%83JF!7rS#EoF!D7n*Oj%RFoKL<$1M#)sOK-Cj)eU!@L
u*E5&+D$E^+J;DJc4hj4%}zJ|%vxk9)`>f#K$R^gLPiqwgk<qQLengtJtm!eL$4jH)>OPoiy&B^!f#M2&638mNdoSpNw3x1_g@ZSfMHAjfJ@_kHGsK+
`oI6zQ6sWh7)066$51XK<{wy?OXIV_KbsG-BWH0B7##?=Zlf##@y*2>oT!1JSH=L%!4wPs-f+4^45TZ$iMg(6clv1F@HI`beGr;_H#*FGBx3VAJ&~HK
1I=WOSL&uThH&PI{edpS-p>;(Nsne1{?W28Gc<aS<!R_%E~-MncRARfrGrV5nJA|`Yn#gS%s)OF1e9_+0509e>Qk43R=T90S7g>0(=$+8_ttZ-AK7Cw
)ek~LThjSd`qUh}3FK!I>TQsc<c`F-c`Tki+hlVX=Aebr?Icov-D#zsyRv_m8zu&OjpsGQ@(Q7?=JtZf5m9`qM<5qo9r#9dwmeT#vGdvFZwJlG7BEKE
;}*EVkbjIbMJ5D*o6pY9EAwYz4n^3C(RsR|EBkY?vf3g*OJa~<D0aJWsb1*epfIt7BBIwP<n-Q^!bohR^)7zFFj)k6<p$TB=6|Z_tcBKS9dnt<dEfTP
LHN899UBE?mE0O$oxA7!D|m9aXOh)7?)Uv^n2<aT7L-e$abTK1JUCu@l>Fqwz*U>nYdB0+iW%g=-U86Y6#Sh&!FElLVEjnucxiKz9H<qIL###KRtJ#8
iG&UsSBQ4Yzv0k>5s42l^GmBg*iM*^S^RwCqXYl{cmp=aH%-}NFsea?2~TKvD})Qu#h&=Ep8Ic}+DY=JP+eT=uU#k_co`Ep?uom3{IkYJLMBQ}f5x<#
MKNH9v;7=4Lnn?)<J_$QQ&(LcEg)=?lr@V5_uMK9iByH3jAS2hsZ2B3yVqMgrF9)iJ_2l>Zo@1HLkkjCb9=-qp@tTi$k(}vZat0o194v9sDAdvraLRl
Qs3sy2av;fFAN=;EDe&}7FbSO#ewmTH1sFy-u8Rqs+zlhG35hM^ds0SyTzve!oN6NItFy0+hysvlg9!YT(6M#p-PKMOZXzS=*yf%xoG{tt;|rraN{hj
=D3rq`HK>qd@9373!(BFD;i6c2WTS|@>KE){#=AqL0GN0=@JMa(OWnh%dkPpO79JWr#?&zvKWSNTA2&AZKo`Ylh=~6gjK<~7)gFAR~JMBNT3<EzVILR
ply0iW($Cyy_CuILMd*GD*uKS5G!OOn}dLrNolc<FLR?CTF`r7bza$IvzhQYN!x*=cQIMB2Q2$Fh4LK{*6j%GUGZ~$gMFdd=L+z+&&?L-K$EzqS)n7-
Lk~2kYZ7Omn?wOcL$<4dr1@`k#ZsCrXOJ1S<wn2AfRN`+U{b>8Mfb`>1`X8rA57Kk<+C)0Eo!Za0fh><1M`nNIo8E4Zc`Ztd5n-I7r&dCz`5ly_fzlP
Dcr>==&!E&j4ff&pl}OrzQtd6UUe8B;$N3B#=WIkE170%=mMvkWohQCOR^*a_DvV!Q&{ezmBUxe#^{fNO&E55aI}T6)UCZ`XIF^Xfxh0AX%kvDjQ<=F
MOGKLyzi?%TCu%LN32>JqM8>r1-1uTf6Yq0xj5fRA<~A`ZcyGQCMN)R@c7mxMTWX4{55_XgU4WK2Jdqx2IU3A51^$9qA-%)zM?%YM!hTz<$pYg@J$9i
hmM*ZE@ot#1M#6A#}r--2%>!Ci(DKZ)JK}pXG7fnx>Z9fJ3WV(%YGdjfl`m6{LT%&Vzx0-ET_*-MVy$1XtBbdF1oHQyMpAiQhD(?t>0OD7q<im&M-LE
7yTLhK9?+2a)f&JoXIN^6NcH|klT;!j2(#WWSc+`jpyrtTI;=z1wtFpbXJZA+A$Px?YMQMghF4`X|z*5{?$?><AVLn*%!eO=<U4ripKp6$_d;5L{RF~
8-skdprUgVH|)`xC7NcfbnPPpZ!i*$b7<zmSj=<d8@{c8s>qGqBkZKz6Q!cyF*eJ-MU;I@DOP3gh>MKL{v+VeGm#F(r_S*yuJ2=7Y+es5Ii)gLe1Te`
|BCi@sYGJ#VV0)+H3K=gH5bbg9px4HSIAv)TEB2O=D^lRxTCe8NiffwhnMu8wV~`uXkzltiMoNy<1;ukt)NDUo7{Qr2LXX+tff*dmme_X^HFdvI5RGq
4lHmqo+woGT6Qz`!v6HIAi==qx1nU>JilOnf5DQK3LMoi(v@+iEs)cSMOTaXR;HzH5(p4Br|b(w`F5OhdVVoFCKlo(A3(vQwvrDz@7r1=8m)^9=(qTm
PcS!9OTnwDw7H5v)wv54*CsoJ#Hwsn`;}VzPNnkWN*N%fvg_~o53?Rtm3#1PK=~%deVMaSPz|x-0N3P;8c->P?2EaUn5#Mhj(7#`eR(qzJC^b81Y{rz
7B+ubwW_CtOv#1C_<^o#>rd^Kg(!uXBlix^4i6kyYeJx-T9qc%SCxfWa)H@w3(|+76rNuyk6r|93{|@77wFRuSfYl6)rNFTZGc-jE5&k7Kw-83l9zpj
^640#MuQI#?MR58ab;8>XS@qhH_f@1=87a*lGNE;D&tGKKc_5(3)>VVtKYKM!xtZY>3cP4rlR1~cnoy4?98b4_QTjrrq=7*X_w(<60IxAn#mZR9{RE_
pEVxjCN@X(lLg9U3M`3MSikS|B|)?__&x$$Y|*A0X7|KzRDgg7Gn5HdTB{E@4`bK^@koZ=(pFA10K&6t-l=S~^w=_g{?3SN#_<Rv+jO!X<mf&b0eAL&
!{n2G1+=SD)s4)3dtQlI{*`UFu{JngwM<NSm^Pd2W3!`!I}vvMV60f}16YTyQhqJT;Pb~))X4OXkssun)(j}4$TJ1PnFj!lM>PE5H>H+H0d^KRC4jS;
@nDj^BuS_UYynOk(?n#JZ*QW^DpD3q_OBlO6(?8#+)Vc=aMkM1f-zy`FE0BY+Sd{`27fl86!)V&7nu=Zf`l&1DZt1i?z681pn{N<9|doz$?!1HW}M^O
$0pCuc7EZv-nweGs4u47yqIGLLb&RBO=9UlJtZA`%KOD9i7@8#@or)Wo)B^O^k>jXE&TXQSyL+ku$6dEuj>4NX4!G<^u})UXD|k8qMm{-sryND@1S$0
`QnG`+vr7Kd704U{X{I-Zd%}CP6B$N=6f};N5Do6K%Sjmy23q~S}?4s&E3PBT&F2{<*}3{=4FrWQ2cetghxNzN5i7Dex{(*dVUBXVZX5olaJdrHurW$
F`!6z_fi$QwST1R<)3qPQU<M4a0-0)mGb3N%-n550&fesZdFB2?aY!R#uyZ?=ZY!3MTU7Egi#|e;vx$Bc5hudUTa9UH{_r<UXDcRe$X_!Ml4pvp2XP`
dg!FJv3XjS7ZQ2a{9!b$K-<?RB=dh2@Q@5yan|SQDxtkd+56HRB^k40&-)wTiX;D}Nb)*smZ$p5WSfn4mf21OJ~DEXCwoJ2w(j{2M(Y((6!ap+HO25i
9meda|GTAr%dSJt5QMrVCtlIfcRh8CHtE6PRaF?)9L4l-k1EB5FPg6e8TjBrlD*H9UzES4#SdFfnb*nW&W`6)v$zCxS({?{;O7njeWG4S9s@+FRme{?
($<f77N-H|eLJ96Z9nHPM79x=q4#OcBwG#DIwwK8cT`J-5K&l<9DZ7~V_&;_Z#`V+FOCtQLJ)^$^7QIF8m^0i?@xclLMm^?s<}hJG>3`N)+W8U@TiWn
WM6?zvoX{hgxn#@Bqj)4nVZ2t^|La+0<`f`#hx7x8I{M2#)q~MpR}p8_{ACU{MZrt5kEOVQ?2eSwI+|>0$7kM(PH!z3*|s;-s-`B@DNhfBe`>OQ3=ME
lYCRwcc}5PZ`h^XTY^GNA6B*SsQiddN9AJi6WtRrG2`s81e8uC6Ny%*rD>*7LoQ)Z<ms;PflZ?dmfqYdAD2{zTt-3$GF0mQ7Fu%}Xa1~nkIEPUG6FNU
C(EC|B07tmy{8QQ#zyTdZ+JA!k52AzV)^@0yp$^^$?5LyP6+C%A;@?X*Y%=eS0ep1A7f5nG4fWF0)%xC5Tp$1S(iA^2u5d@H{bIRE#A`UuzT8pFH_`=
q(c_iF$26rGs`QYwk6AyKJ!~W_#p}HD7lF4^6X)<IJ}`=qv>0loZ>|v=ibJw>KjH?q_uwdqY<SsL*}~mTac6pTB`UZhY$a;GKE;bD1oAT+}hySN1e;j
<gXm1J6JfT8BAemI;SeV=TpjKHPrSV;rgg4tvmlpq^#mLB8-hSInf^|h~QNVYp}1+qMIkt&Mtpad%y*m@(aBA6{FQoQHVO1^Uv#hn&aKul{a`ZK-fkI
PknY_&(NgEkFq9S#C$7%E0-Lj`&<fHgU^|=PKKU`!oh;V+y6Sa^j)S5a>&5*w(fQf@Sy_!9-Gj6Tr&VxK1Vs#OZm9qhTow}Bh_r3(5w_bf5r$dLi+z9
b$QLMHZVYsSR0?`J8jykp}FQn#oV|BN5DPq1O|?a;b9B;1eg#>k+DIpr27sWNXrUqPsbQ#RyAq{(@UHflvdb5mjbNw)kwyH*PZLmov#LSGq@7c9|dq<
t@2;n^j;-f7rAsa<{DRHLCHv77P4u1Is(F-dq`?`xg(2f`ex)lewjEv7<#YU#PbJFzz^g_)bwuLNfI!Cp_+H5M{)WO)G<ZB$jMgH^<_}8ir12GvDQ+i
$EA}UjLo<gY5#-Dysnl%XA_R>*!R1Ln1-Ytj)TBKa`Af?n$py7F0O<^%Wobfm3}Pdp~}`!=r}dP@*^1VZB#FzZO4of1;+=o_f&6l<Knci)LKsXvo3UG
sB`6Yw=*H*Rn0)Z*5#t-xzyx3EmpF04K2Z??MRg|l!!Q!af=wG3_xc>=NK->a&9JtS)MgAZ2ioVfBsRlD!M_0G?<UBSpqkKTwZ(nLveMQ*j8K!$4(k5
L~8wx?ba~38a}b24l6n=>H<54p2E6v@HbqL#A97D37WUA*lxM>@lZ;ZN8uy2k&O}@-+}u;M}BN65UUygt(gxk)8Oarux}G_t=wr_zv4#--m^&3m>dmZ
rWIhhZ74NX`=}4f{|)9KTc*D|P`kfh+DM`o|Dj@!YQ2>up`q3DCT(9ye&GX?1KXYOp`<vu0v=3*<p<1u;4|>98q=5@ZJ$1yx(vgX4zCNCP=<<r41;yD
2;#S6j~tTkO_TP@$fvg)Hwb&mzaVC&d}Mc;LVEv(JL-TfjFx91KNG{V-)%g?FCyrgKQIyor0xF})k`H$Kw_MLfETV_s8oknOg7w<!fm1F<CEj+#|0X|
qu2Z!*&=V|TuXO;daA$}KF|10kU4M}MYEABNQ8tv?{p}Ksf7kXCG+O{oW#hTpNiyQ>zuVQkJOOO^a#;smQlMZIeyiM%y7n?JgV^#QZMm#4s4k*Jmp>J
uh?Q38i|MtKokNd#DpD_spqA<!nix50A#kbaTyM&n1Vv>u1b*qXyK$j>4W2u2s~e{BXChmS_3##*toZJgb{F>tVoR;M_47W!F|S2jiu{e&%`q4x@I-M
ju!7oKfdF1mAT(kd_E(@eF>8hG{FMue{T=bY;+2;T^IiII~QGtd5b02NJC9PQ#o^Ox{%Q_BBmNjUU@h0K9}3o5CPX5n2acm(0}A&WVhWOq$`hdo86IV
&!f=m(K`k_9kzVK7Wr{;?(&oBjyL-dgWb9I;h^k`6|7sW(Y!BVv@XUQjF%l4GLo>E{+ZGPM#u8izu>MQr7}*s!^9-_BGA>TLLq1D>ar{;@fI(QLE&Li
UX;tL$O(A|KrG*mhuuwwC(;OffWs}Or$*u$?jML#)~~s!zN*5?uTq?1AntMY=QR}x1ollv@yZ%uW>T2^1&~s|kNr-2-fnUEY#62`1W^E0K+7%u+hRF&
z2dVXPkK9OnDy#mR>w;J1y%ZSPC}9#lwnU5MLA$fJkR_S4~5RT0&VSF>ms1^b!nqf(U;RaRW+H#;MJt%TKqb3(L)h85<lU_g_{FvzaaSI2J5S$N$W76
^6TQyZgCn>s90K^;2mX~mhHtHj5jiwmxvz0ytVR$!=zMI$M*~4fVqjt{n{L;8}zI<!rI7}1ISq%JsSA@neo3ji?v*QDYjh<1@SaW>_6`6^2dc?*EBzG
xo%OWy9Ts52JmBU5-5*0s}zj}4{Ee!QvDWNL7OH7kfbLe#{L4|hz=@u<6tRB!v2CYZMlp=GeLyt^9Nype6=I~&L+|&7n>KPq0eyy1r4OaLfn_9NL9<#
mTT0HSg{F;DjwU-)O#De2VPXFcY4@^R58Cj5!52${-pp<VwT1=TX{C#@xrye2P(7PkXK}~XTAdmK+XE+$6VSk=Nv^ehETPNq?d5*{n%D-d;OnFi}wiW
Jqi+;hCP-|DfsQfp|oYLGf}KcJ{pgH9lrV2bet?(Y5<zB+N;n@iW&_zPU&#516$Jp#S_V7T4+~!=F#4J=6vaj+Kr+lZk{*hL0p)sq$ew4aUh8s^e@gs
XHL3F!76M-JH*5v<3XsSbLcuRv~spbvt}h-Bz|>BgpZ7SVpK@cEW`+^+fxeTsXqY!{j&cr5kn|?cCM+yqU0wGn`gDzlCb{2D18)IQu1r$9Uncr^IoMN
3#OK@0(Dq7mBfW|`%8s$4%p5hO^?M05bTlg@*wRBWsA%C@r;491Rze;G?q9>?+iDO2l%dtK;?QUd}^{v0o`|JY=*cio|SVrBD0Pg&*xj$^*Ksn(S4aR
H!ne9-8I*_UN-N^Oo(amD3@Y`ZcV<8T_p>b1-;Da!_K8rhHF<cd!WZwEP(8-pl*60DQ?T^Sg>?m#acZLs4SUt0a)K+Nwu|!=`3Zn+m!wctwGczjwVUX
CQaEM0lUj4hSf+){Zyd9I|VO#9d4Hv`?BZrAGZp?Ppd4M$^!HJ!(&TrdgtM1;S=eOVN)W%ZrZw|6-Ar*SHM5T9`uHhz?NnPFXaFvY7%)e{<ZRwLFsaF
^bnL;xbvZzu(K$`g8Ho>a?XN(el*m{DP%8wK)<5{UacZZNz8xhOl+H}ZKuh?sQW<}{G&irjn@~`0Jssn**q3EtgD2T8ba1&UmDcCCWJ5p1BGM(<1pAU
F*XuiYkdqX_@e9KQ~{F;khz&G)E%knk#;>Z>m^Ib1CTc12VutG(&jl$s}6_^i)e2aq-=c&Ds(xbC*Qh|%6w&(fuRMKGo(qtJ~BZ})81vs;TC!Oa<0$<
fG}&o=^-yO?DyNyyw@&yfcN9`;=&VVkf3>t#CdvchX}{jy@+`iA*hrgU*$Y*bOsfjLDHxuq>yDl`%00yE-<36u9wKr$QNjt6lvf>)k?&5=S|=9R0c-O
D)XZVuBQz;vs;I7dDwa>5=VRQy4tnz6ZPVQ)4u#|`_a#%!WEgKWh1Chxe|reI_HeQLY%Rw?@*yh&w;hEo!cvHwHy~^2Vauwne2P*_O03Y^f*zXs%28b
B3FP&i}~@%S!boN$<AH2+<*3w0dpe^o}qmZ2b2qN`+aMW;4zCH@uj>Dg|m0$?cLaij2E6Zfurv0oW2>R0mqiz`(#&l%&@(-vcr<C%tCAU7=^CD%k>;g
1GU%fH!!5M278xIrd#8i^gRslEuT-YK<QnCr}KtK#=XB5nE0Ew(;ilfv=l5ZXx4aNv0K>(E_`(4fJ?8e2I}%3N(7JdgT%25QbIUs@hChEY;V<n%i4wU
;*90&s`{?_pbEo4V<poX`@l)lu$)VkX!T<3o!4~r8TU^Zj_Xs7`J78lD$;z$xrd2G2_)xam(4mP^Gb`U)KKW9Kt-H?G6u;qx%(oVQUsuUd3pA^>fAQG
>|$n1J@Y;WyKbo8>U7J4E4nNPosmQ2NL<r`E1VM*pBfQt+9NC&e&@9|+FTK+<n?${k^*h&<R0!_bIe%sg<4J)+K6LjoL_-|*vE}|F<Z~~CBgijxSKkm
xiemVo-1Zd$8Eib$0-SaG_`6q*dH2hd3Kj*zp*4-ooHI8XjvWzlQfUh^`ydKTowoGxg0VZITX)0Kcb@g9&GV6*R~;~TftCDb61sa6#5Gl%E`t}lgLw!
^^hMpd)ATAA&xadW-L7f-1l543?FF@3c64yW-!U<vh1^bsaFmfVADB<SfH2m?J`uj$v@gJy~8|K6xETC`UG9h_6VcCo9#w}-S8|hZ1coBm`U)q_vvDo
S<!yun=Ljc*GSTxQ4U#npTg&RXXa?{0x5HZGR^*zcda$%Kir~pEiM;LekIb(K6%Ox-hUgVo(a~URoQI01FYiRiD}t+2lVbxpI|;0&|Gd!Twd}!Q9@1e
{!Vt^1>}BZ5A-9x0L%9U^oN9<bBDWt_tPz>M2h^w{tD(N!ly##EJ_~OZLXfIdcX7%=w~g~=>t=uRtfq0Eoy9FGvq)v-%Tvv41d*W7X1oy$aD+5D~$EA
4<$c-vd4M3#k=GGqVa&}AJUw-f(4P50!X}u_W7s-#?7!D%0VV^>ViN{<4GkscuZxyxPjcsz`CJj&D7HL{E0UC^yyXT_+>GB(H5I)?Fzn`f6xjoOYu>}
HgX|lV()(+q7|5IF6fyl9Kq#yH!p&5w<jM8K4#kNOf0*)ga7UgG(|<1=0a6xdF*s-DqLSq^5!oj1C(;%N0ONd3Ey>mPBTLP4tBT4N^KM67Ql}?>#$|J
5-%;|?$ktf5&;ECu>=4&*!EGfv{+AedsDN+lJ4<8@5!*FOtD`-4F2!#4ko=s>rWI;^)TIGb~HnmGlri`;t=TgAB}f$WhR@6)+gK=&)gwE5?8F9csE4r
sv)<|9cS~L+=vL~1UZg`XlXbY^uZ{nn<`Boi0P<^CBx3G7VBm@ijhA3RqKyDdLtm3BYGQjtZCD&#b;6wnCOPT@Sz)&s!~v@o>sp`n?!rrjBTA>`1J-3
DXfkFe?ThbOPiH$<aPg*rs7c|FGLSrHM%bkyOmG?tkDsZMGeuA{NKY`bJo|!mpaRn_^})Y;}w=%M0!){kCs$&H*H0;0lVf!B+OUxfDzA<h)eK>Bk--p
<8+6P$b7y<nF$)jAS_-&cL<q^R<oq%HX_xtW6KJKBA<qPBj{R-q!0bC=t7%-$q%bTQo2cm8-{Qjh3=Tb#&^0WWNjY^`?cO4d>!@xCep=&CmaCeCIZ}A
S0n5KfE)(!xL;UgQSEwuHehT*mvg)+Luf8g4;F;W<0G`&g@wNQH641B0h|MBLVCM23TV-Ov0^|^Gc{c6tG4#@DMoPGP8#N>LVjdsWNgIB6VaVdcS|;r
RUH`7Xp<D38L=!Pl%Ix@sXH8>M?AGAuyY?hoAV|_E`;2nb9b@a)_-ioV@swUM?Fn6J3JfrM6$iGk5qr~aR@<5bT6Y$;v7}ym9%lyMsa65@t~+K6|n^S
*_2lZicTl!Z%UDR=1OH!Z|j$Kp2`#}&G^{28}ZU-O&kSIU5rLC*9Vi`%vj~F&saX6z15qn%}ZDBiH1SRz}Ed0*A$B*IJNDj{(l&lxlaw$W6YX-SK;^6
!0TPRxa2wxjX5>d;eta%gW|c*l?<Zq#`LCgWbj?%gjAoe0=gx!9>%I7*H0qwLb-}qv``Qnd2(ToZ_$Vr%e$*8t1b1tggI!vcCN8-&{0mnPq=>ZSJw){
DD9Rl(2RX6%=xOEgnixUEJd3`x}@&xqhO>qi+mHG-PF%vHz=JgE#+|IPb5UJ3O1g<Q%Q;F-(^gh^>z7#?`m~P3||}rA`4W`1ugZNtwek=@Fy&+QIR;a
!Wc>2?uyu+O~fvW;|PtSt_X2$d4l`cF|c(2o2;T4f->;hP#FJ>Rsw@94~aaM5!~2N4Rso*Jk`@jurKKfozNmX?HEwhjYn&eUfBtL^f**oum0|QYh(BG
Zx$`^d>cy-ba4>I$%Jhj8(lXx8VBP~>8xH`r`C3{nWE{jA^%pi`F%Ts*0qYhyO|#yKBv+SWjhhjM1WnibWkh0I)5&}iJzh%6P)L!wj(3}k>WYZ<5O~Y
-zxJg4RO9D+_-pA7RsXjDL2Gby8gP!gz>Mw(bcfg*=@PThxlBB{vEjv8xYSTQkO)7(L-t)p2Y3Ir#G!aS3C))8KTm1LL{&8g`0o3o_vX!h+E`Q{C3h2
rES|ofzuaFHb&#yt_=9kMJ&z;eGO3u^Jg2&Fs0Ed1&d(NXCOI?s=DiSXkpyV5YT(QfOSzk0YOx^;YaIA;d(3wORI-GmKu%mlyt<4%*D1S5kGT(6z4Pg
*3Sb_TSOl<DW4m@D*FkFJwgu`<$X!-g`^xYiL%o|>_|d~`A=ZL<pd~#-lMms_)t%(u4@Um8JV!s+g!iI*|H@~ev&z}XeZo_g<J6Cz1L5ffSXHlLLk8z
nM8qq10TT#mBP;#5-#H^<-e#C!qo~`IrVt8qYiPH`x3k>v|)JL4Hl6E4@g8DvYA}K*{lm$cUsD~3Y5#mhDLop*bYvHJnCyZ$|w$~?@4cWZxNWqOq-Wz
<U(iN1*lE8Edt-5et)5Y)PuHh!hb!WHS8F>^rh}t`s8w$N%2_dgElPR#c`-4s)aU9djV>ybkKsgC^pNc%V))}I|c^89JvG_HB|YaOSk}eP-vXE)R(lo
IF@p#T5&}7RNcpL0!iChJZB{;xEjh8eIm@yABm*szh^&dAYnTzJa|f#y67N@oBA7_^6hl~t*g-8FU1t#hds%RC_|buxh>z!@QH-&PEa1{g&3>m|LYvx
peHNE@-ZuSF)kV*b>qr&Gb7=NH%;`BC7LZ}t1jBEC*LuA8G63;97so=SPM|k)e}jzECVwSNvnm=M$2>4L#K&_N^I9vFE*6GK$)q&29O}ZR)kQI_&xQO
9i=p+|Ia9QfJlgE`)>yn4WS17@Z(}ILOg)Y-#61L^Lam=fe$33Zs$rMJvqUSJyFN8z=fzNJycnppasCwo}vb%fH#$|5S*#&s6s_fL%s+qpB0jLOW!yl
u5o6ch!$mpv3-aK1;k9+nK!}p4WM-V*`N~vhx;{t^se&wL}UfoCuqq|!!22b^7q7e{;=TNg*+#n22GqgsZcif_mwX{eJDzRCzkDS$0Goi)Y>ZinpK|8
Mtuhh>g6rum3d{=ixGv$HNeGtOnEn__lPxhy>9aze;!NIP4>~XgDDpyCD0%GtPry5Coz5lOqmH^^K!nJ?PucZpQLMHxJr$9<@eQpFSth(lhsOLH9bv;
Ky?`sv55BP{v>#uC7EgSY>&pM)480*rJszt&cF_`9u4O)Q!%~ZvBu0qhSoYi;M>>|R$IUp{dP8ddwKffwJ=@?E~LmNRu_V;k_Hk-j%rUyZy6dA;dQ_(
2Jg2%-X0i&K6JA!$;cfp95@{DxT$l&>DnGbC56GOFfSYrY}X~PM?51{=51|cD+0W(!sleOFhGr0xTJ&r1(g#8Wv=k^Cce2nyG+FfGm!BWFUa!JAnVEt
Kw_jVJL+Q8Q<=rJlN)V#!z`nTeMlm}x{|hnsiwdoyyYfT{kSOnK?kzrQ}>8x;>~0|7mH->P^~WRq$!DR<e)fx&yWF;Z)^LFS@3X!1o9O7(WE5CHW-yp
hz2kd#dRVSb3#3iL?;`tBt84(a9&K_Gj?No1R7_dl);y1c6iLiPs%ohz#7_i)27wOqp3)rY}J^3oWs7t9Iy?@oBoP8H=EjjU}XOUw>zRr!LV!J2B7mA
oUfH-VW8Dpdb7ke_oC;5=iE?1wLEg?1@698t%JFiYX^0@-#G+<7-Na6w#Mb`<~s&n$u9*DQ)rgW`;BvMuK^7$_-#>DZped2kvaKW>ex0Q!F(_nI|&Y2
es=;cGhzJJPdrf1T({zjwNxxjE3)KuTxn;jS%}l76jXH)iU?DwSNljxO8>TP+G?O3vp^L3ZdcsOTy}9WhWOp(S0dZU&<h<+)Zgee*kp_308m{zknAZy
4-L#sLl?T@J{C~5GMQg<#euCyvtx|s^pk4KzI@Vm``_R*9ii?{@9lGwE69?-0X(?5lQ4{a$;za3P+p9NhL*FodbIt<&}Dex&x+D^Je9kVOG~(c<l&)$
F|~m#fz>3D8KyBY^FzZdm~mF+t6dLUc#J@KoT!rdx*<QEA_r_Egx!}+5FvXPtCBNu-DOMd*v!s%IW17sc!L^3+;q%@u<yA9c@OZ@Fl}waS{HFgU&E2o
1&{>ZP`u_6>{p&Nwsf}c2<)K}<xRPM;35lG+Z!}5P+rs_RPC(J`lQ?Jp`Lk`)kK-{_Nmyvkib5Nsb6Zq9wAT6Yy~8KyNQ#rl(PX9GhsrnfErWkaTCg?
Vom}Lm60n_ieGo@qfF97I(ME*5K@^6C6H;22~=FP8QGBOkj_Xg4<7*U!o+Xn!rpfFMC`e~vV`wjsI?C*s`Z1;`X;p$a#035d!JR8P|bw-=n6+1Q#kEo
J{)JVLZ_JZ!-|k`=gc_9RYj<1ACX?AIJIa=O_hhq=xJ2_kv5evu8+P9>&p~*1!%+Kcj5J#?H|@O&{8Sck6JcSTs$yNj6G=mzNnK|N2B%fWZlua&HB`%
yMA7Lq{0s*=-p0avsU9dg;Tm&7qk`9>|y_H&$YPRkQu5UKu~6F*V6TJUesn;D^7;xzh$?FXesK+EDsFCca7Hs$=Wz3G8Q6@8NBZ)F*qs@k_+w~Y?h>b
^Ii_lnk0Awn1ZLP!I|>D1qvwUGw_Ws_o#G0*HsIM!vRw3gz(HMJS2FqOg0j_w*6anhV@6evp!6mu?}U9dkizQiVHc~+@RRYYO0awXH!;&N(0muz-AzE
gZf9D=%ejbWX*e9V1V*|)prY7C6m@^B8f^!^Wtu>BsVFj!#)~%f)Bwg?}48BP$x1|?dEi`p>%bFzBbJHbk8_FS2g5_nVSRe&7!b1<5}xnO<H`4sV?)@
0-`c{FSHQ^2a=0KH@!Qm)mQ+QTk;ZtmXrVTUL%TexVov>x>kq~Lc8XU2|k;R!UBi*?)PFh&KIc2m6~`5Q|FL<D}taGp*O!|CXPsV^LYH`-Y6Y$tS2c|
GV*$$@*;9ma6yfwEULE4h+F>otYC_1gjNV)BX$zbveNV183cWMiJD3kFp2kw`JATDF6X&j@h8hB>Iv$x$pHEht%FYd$7oVxL8h3U&LWOwW{n_mZ`U`R
uON&lOa^`mPBRl5J`p-6gO(xgvZnv=;DsWhQ`5stnuf4zW4%Kk6)_pq%AbFeQ_Y@8^PLu)$l+M>^M>-=RuQ}#ptsBf@I}xUV+m`R`_eA;tyX23?k-!K
<z}poiHVQQ{4{vJ$zX&5X_-X2pub2W95!<7%XstGXwOreA~6s(f8oAQ4^qhFYM+Nj>Z?Z@hgi=LZecLGSg(hY4;rg3Xdo{FR#Z96%^EelJ(q)t4Z4EN
XWmaNKSp?%Cbh|7D1)gg?xwb3bvaJ8s~p2THy*$NbM8s6UUQ)f=<Pd1yc<h+4jHkw;ZnPn?EVTmHjLPpa+ssCz1@^*Mq*DnDmh^&*amAb8A6RoPf^{d
C!(GPoqpi_>sEH*j6T)Huwk=kpD$|QjRmk^fRCf;jwV9t;mqdA0{VI1x$V_J+wX{@n(R4Q!h$p>scR0`k|<&}0@Co-bputsKo*zQ!R-DNNzbOeOTN|V
GjpcBhrauLbY<T-5cQ6=baAT#9SICml}nVcCKZ|kWg5Q{DI7&?2g58QFyK|~iIxj{=DgQk1s!slM*k4!kC{^%8rTUf{8USwmN&!Q1-cvy?hLULy2-)9
ejJ#cYqsT!dt5vGM8p1@2C7iXR3WLl-vb0n@~{*wrK)<aw-xuCa>wy)*tQj^jpXfP%gZ@x1d%Y<Ox97BiKXw$x!<2-D`ZpS<7#^5Wjw2UP+CT|Oq!VA
wYfhVVj&~~=wG?zqJYrCGQ$8eF;xb$HVT+r=;9Ift|5eSs#a7jou{Tfr7Qbwfjj*1@5g6$7P?Y#E)Kjg?2F#YU;DG@#+%t;)ZV=W41imVv4-mPSe#UF
SW#hd5V(0e(Dr>_q#8Mr0;d~6NqFMyhytpog`+FbpQ{taoe&P0ZR$u&ZWArZRspB4(~i}EDZxWGzliV39DcWsqbdsCuI6$~?hKjF`yWnwI_JQMj3ON_
N}+L2f2IjUwVN(o-~4|h>Yl(k8WE`oc7eCPKNzhFH~ZRtFpFO`Bj3w#(|M~iazaLl!SKeii7xTF^dmP2kSAdi!<d`#x6R7)!+3i<;r*2Au@-l6yTmRD
Z3H2hR_dN)G_r4F(ThD>nqraijIE(-n@5k7E;M12GctRacP~VSD6zfEo-esc@3^C^%ob|BiTA#XE(GH8?^vkyAE_|~A~EtGo^!A;P%W~TC7`LnAl|=>
DF3~s!Tc#|MlRsV`?#!!WTLrz06s#<9dg`&Gw;ryZ45iw%J$FqMN6s>w(iZxepoo1ii&2~v>mcjob^FRmhAq%qGh;@Mx9V9DhRnCg)BNMNS8%gqn9%A
&yUC$j_uK-Tjsc3AbF8*YeoJ`qGg_VCylW1KQ~(YEBvI=tFL(%FpYv7?H!deZU$zMuo;JvcqY@ooqXRaZ&M4WJB4RI|28b{6{@b_R$}$zSi=zbB|t^L
G?10=66HZBk#&S#p{_)KS8fRb0%d`0)jaS&`o_7dxrNfhUL=5x7w@3tO(Dy%`DHXHMat}yS0hiI`TgAvdl$7PRdP$B;3t>T2-lix>U<C-i$QmiopdN3
iIyw5F8^*V!+RaVvFo5pkITTTU(f#EQS@2B^l!LBPZIQScH9<!{Z_{~qoHbFf3E#IAw5#SD!4A~8)Cim<$5KQ$e}{F$M*%trL`eMu^gRa(Li{ETaDz(
)`olx0NHXuUAt*7E(H#yE-dMaP)45fwxRH%AbgW_){r_M@AKb&dzN<?B<ObpWH_Ib<?F3TXHYts=YMR>osR*!JAxXmEW0|OM{(5WHp>MlyLX4cVtzeE
Sj8pE*`yV6Crnr%E?zB}L`5*HH|izs{1itF?sv!ZeLSiHk;h*1v!TSA-$CrHV|7eCh_A%wS^!(}v6uqzb7*PpBDa49ZwFRdB}}K4^YC`3H#l8yaD<Aj
gpA6+b25I5X#NM@F%9ev-FA?wD~4c7W8EcAn5dsCsjAD}mLkP$r(CstwRfo^;rqeRBNvqj-2G&YQ_}vbL_+u%#}X+1DC$3)TyG*K_0G;Mt+IxpyX0d&
kcZ#e&HZsx28H-DoGkYZI@5&t`0{}Z3nxYrU<zMmiUp=aYgU2e1%CjKmN~G$H0DU<oKgGD(Y^ej0C|4Cmoxvx?Yb?x3eqkPS0$sljJ6vJxtSv0tD5vI
_F1!-?&d$?!MhgZVx7H$3#Ur0@N~GW7$>JVw+&UQ2Hov#Lu*7F!2`=8IGA#&^{xuzNl1@{8-j&S1|KVo(HQEU{;!^f=}3R7J!7^*-RiZ(eD#&ra~P4b
IPQ~xnCQmwqTI3rg*!R%C(%`Pz(-<wevU-LllN=j<vy#)`FlyDfN1od`Jf7GJ{oYN-JPbpXri|51XSaA3q;}aM9s~n=;jq~@1JPu<X@dJZh4Fx%ugFm
c9!|C94T*^$ZA;8Wc%Y!l>w8z`_~OxVl{sUl$ER4>Zn@cG1+rFiMq8P{fd^%=Kyel)Gr4_qP>)hY(NM-*A1OILiEmhbXVmnQOWu+S%F`Uk1sMRAl%YE
a}(TY{ZHt8<vD}EUC<clZ+n<$--TDg6A^XWg5mKr?UC{Y-zZ6eOv3Tv^I7mi&f)~=XcT<ur0_<Hpg&XSSJ+}5UlApQlQGq1M)4x-H0nGZ$4jRM24N))
FPbPCtI5MCZ>G`ZrU{vLl@Yfqig7gIOeyt~HAwfR#`v&nAx>lM5Z>27S7j+IHbmkK-FGWO+eC-<E1BuDYTzRTJ+J|oDdSyhKJTOQM>Hgj#_vTnR+i#>
@<QXE0+;wb0&Yy@WBw?E<V`fjd~b{H!#_Awlr`T8xTn(%vTq^K0VlS;_fLNs^lprgo(HyibZp6ezp7y;UGPV%zY+6j$qou7ZeM9jva!&7^s{MO<QsZF
R-h%s7GuoB<aUGTRPQYVnWD14T_*)nrY#3?Q)PLe@eYW;3;&z%qjM;tk|O?M5W(!fojaJJnFA@dFv6JfCE5z<%g-I+EVP#{8DxN};9aQF^9G=}hEW>j
9awjc@I}cOBN>RkZu@8)sNPtw^r)7{DAd+3D=TC~(n8%z00yzZ>zPA2-il*V<98wvBM*lOS9Jv5f<9c9curOOzeCB6%M%{}X3OMp%p3EFN5W~8A{i9T
5N)BciLZiN27jlkla{J3RN^kuZg(r#h2Fo~TlO%WMgo%|c+BSZXrW>h^588$=%GRT=~fW#!YEUFh6KxJ!zY|Z2qP7x*8c0MqiE=<nzHw3m<34l?>2%P
5AYd7+Pl90)+2Q}f<ve)yH|=M%;>YMa1xU(c}qj<v$5=U>KD#*N)@2fAq5C}B1BtX_TbqW0B6XJ#JKEee}zj9y^W~6HWzy&MxrxdngFi^8}8v>vS_r@
30i<8P;%3n%~5E7ND5Z(`Z%tu5~C7Vqf7=hO!$&z**l9Vx7hK;J|MAG=!um2<$eVGouqnbZo89y&)>8y2V{5whxJS64XSa6Fa)DgT23Qc$X#)N8@fI5
S9y2?tQi<j7))JM;^D)ejiLNTq8#$UaU<;7J5tTl0D&*6r0wW6c8>BV;G#cwH6-DOdSL@ep{F19h&m-{lZr9|4Ew)C6Fl4wUk!GAd}@jK>|?#I0YBSj
YZ`rlew~RcYfnE8XJj%63!O?a{Om?Mzq|8WM#$p9QL)xrj3qc2^S3CB9twQ#K;PPSv~bY1CT$f{NfiK-kx%P1AtaCs#?ZLsQ2GG9RLv7&22m@QOB9Zu
&%uy;=+rDB#IGHByOPJter@%V#JXEt!LusLz3$x}OS9wc3EPnd95sr=%@*}U*4p6TK0s2%P5RHXoj3IkbR1ZE{DQgw$ksr|q36#lbw(;nliuu|3Sqlu
fn(3!r8wK@3RFEKR<otGGCl(!iwZebPq2EMWUCI2DHcl$XC>-VxMs}V{UW|xceWYIY!4ofmd#y$P`ZedOL8NsH(7xMP6X3yCzDm0lODpY>ocBx1){O1
K5TosKZMrn*ZClJ(03Sy-soCVWf7JHAkDRdEd-oRGKGT(QT$sbLF{!s^Qifc==E%5>^E}gXkjjWY*C5;@s$DsV$Ry$p342bavtZ3)pK^ESCtp!e4XjG
bY&YP!7Vf_o`wHS(vodSyQ@E6v)w@9a18XSQdqj|V_y}zCdv)nDf~{v4W&gmwD)0i;*?iJMTR?KkStxkFRRI?i4#b@OFq^=Vhu13-5g;Nr2NI=S1xJ~
Q9)r_^s>Y!xs63|nVIreBLI>nv(D5H>%cGjbqw`<YuO;@;E<>iw!oF_`pAbQCR$)(Vw-x|@$3{kLB`0xNiIE-EUKR;vItim0~5I!Q69cC#*iSQIxEt&
Eppu_9cQbia?xc-&&#>tgxrzDCrUb6G`j?R8{dU_enJ-Js*w|GJ^3*QLyo60Uuw#T5}i<fhD%;Pc%zV+INY;bT5pEOTS(~n425?E$^XK!DzwNMZ^t{T
xHneYS4AoCi0iZ&1R$^)X+j#aM+Az(=bZb(Ky@cg_BX|1H^9W=+9CgES767fMdDYbcfLgtzW+t_>GoIWQJN|siGR1B-)x@nwEn3hb;_ezk6|-pOo)Yr
>=KKReJ7nFRNy08FKZRpy5?2M`nD~PPR8=Vg6s8C(xtBv-p`k8s~;o3^bN<yeTfvU)lSpBi*f^-ttK;H^85ijM}MTL%JTJyKJ)@XO`{I3Rb(ax=~lpV
%r!m#SW4lR3=2|NQcw_BW6!V(6ae5+;jYlE_c3AcN^sxcYj`+i;n}dnvDIpw2MGZm*~2i@R4F{=tq9ar$FIPWKJ#35vzXN)ZsnBmaM7z&qIp9cvS8uz
*iA!0k)~mokf7<Jt)tj^x8<7S;P4WyS@`JA!!d6TC8iei7Z2L+fB{So8r|9wGqb|)CwhgW7++o>L?4>^1~*sk4ST{v!1;k0t2kYWB4(<yAx=?1MKOBs
CSvM<jlZ}&#uZc)MlPbIfCb^X8-5I3jI&b}H?$KVueu@&v6&u=8cn8pfl|kR6JwMbau1dZsaCrza%X-NmSismeO7&2?2exag^GI2JK{QNj<p$=!0dg<
pGQ$HE`aT!yj9xdEmLn5j;j~u3aP>q+*}2HDr_8$@n!?_*~qr9_Ito==r@+=!aQji%ITWdwZ~R!oqFCXwx}2>%S3KdUg8{Vi6nb)g`f&S3ljDxoT-;~
Z|G=`<dp9d5R#2TjLX+T2XVHAq&D3wQz94acxNZoK<6xxw^2PN*{ku!Jl{g-u>2Qz*w`&3RL4paz_y4@)zxQ}$zJb)`R7n)rpwh%S5^S1iCwCgM=o~H
SJ^HsxU8T>;O=t|>+d?HO!?D{ESxk_*pSYlVUkrc1j<ocsu0~5*1$<N?IGSv%(MtLQ?HUqOKDf%Ae$NV>P*nfO5TqKj*9V<)%Kf8i!s|F1fb3xJEXOM
?Cy|#e5ZGnDX(y8BBO!?+y#VB$p@iRo<b0T%i4$N4a5?WpEwVPhR=CYDDZhcNaQKmI+A~D>wjjJ0k=mj9!OUu2KUg}4@dh8c*hBSipW@O2FYsblU#%T
LfU!ugg2IaHB_DqEm&KYGMj&Tyo8I1#-^%AIX_K#d1jaDi2=w$lo3;OFSMFk!)KWGZ!2jfGll0bP#Dg~5VP#iq<7Wn+ZK~A!-Z38Ui6WNj|Ogz1V=+y
BKbq%{I;WIa#5=R(Ff|KcU49E=$iEfyV1-0#D*pQaW^cdq~JTCbBYR^ddJ;NKf(+YkOjm?V$_}cyqZjXXj}FZ2H2OtoO(5&SNbGjFW_q7bKGJ@N50*p
fkxsm<%MvjC{xWfK{#5LNF}L-gqlV$f~B2tYf&fk(}=`OUBoVBAyK;)0iTq5Ou1}Wj3X=R4GppnoOYY4qf>>O0a!WF4~p?m3XzIA#=-)=iW}Zpc@zVG
xbqTq_K|dz+6yCQV0O_`diBR(n;hlqYZk;>z}d3@b;O-s{CR<`(p6_<FQ9IU9L|83<LKCZCO^?y49K#!Vs(S9l>x*VRCX+RAPUI-F-KqFI6{@<oJ(#C
5nJ!nFvWb1KoOs73T~L2ee|ChZt(;LEFXV#tYv|Dnq6R^mZk1E`~a=oga|^=5xP#OfhfU@6E<f%hg}9eS?O+y&gj2>oTne#f=bmtBcVekuQ}|OGDso`
ha;=9sLp0eoKl}-i%dT4OLu=IN}LZ@2BmSBf*?1jQqf8V=98hFdV0cEsnCg?MAyg0gz4XCmxsoRL^7y+TW8MY7^ym9;2e&9FGR5fCeX$Ucx@vd5sZb8
xS7e5lC4eEy;LJU3ZiYt6Uv0+JX$nFo!&C$bJo22n2m|hM8VK*c&WBy?8(gW&EF}aQ3vy=<<Aj)Gbud-i9ATB{tuHW6*keViy?(HrNyL9q;;-slG#am
c=^3LzB%PuP5EZgV_U)xz6jWN^<IMWBU|eNjqE>}9EqU}n%LrWJ$E&8end`f$c3yT6qASFoIbXB9FNVy@$+QC-ty&18d!?$fC!u;^3}oP8SHDEofpJT
ZOlkc!56*W?Gk_iC=HkX@tJ7Sqwp=%h0#$2sJE!@cClf70yhFCRJ<uMBlN3fG>z5&KD6ZeJCEJY?bsH`j}|Yz3$%#rs5(p0W0oA`hucG0i0e+LqAV^s
zg-h5Z~s()1pjQ7hg)Q9#<)!Cm0I$bXTn{8App5o@UFpJAOqyfZ;h3b09OzV$QDR9&f}u~Yl?gvXzhh`ZN7y!!Zuo0Ct7d)0boe6$Q>Jhu%f`)xq%`7
q){|lpC<XZV%x6Xvh5xEQ0mC9z^E~-5?a#YXe5oZ5G9Iv)S_tNFA!t{TXuLkL`T()@aXrTecqh=aVIT_{#qHEP(rq4#Hr_b2(n06KTbdom{Llf8Dg@p
A!)&ol3>XXD#}LXlU!<&UCj@jR39-FmXR|KZMU!9<|h9HFnn_by5JOo_=}h|#(A9&c|b^byW!cG-wGpc>Px-E_!oxaHGY|Z*$HH)t~|x52xxS&29<Rf
$QxohYK@nN+5SxJtr&Yp{n+rf(g#!J$jqp3lNA`k;u|SlBIDx=xEG}-1{uycc!N6{e$ik|z`)Yd>epXZ1kE~bd8#(Lt)!5|ACsoAk9XbTVs)(v4}~t{
*_KFmtl)6do<fO?3YY@hqOsgzJE;P-!7QE_V&#D!N-ATU6;1iRU1Gu&Gb^I$biJ5IdNsBJfv8QwFp1btHuemQhFK`7qSMEd&Bk{OFW{WsjvLLExl;(5
{<)wJACCty@haa7Ge#oH-@7LoCAyO9sKIdK#xZk$o5fbv?f=6IdrJaL!Lk1_EM9BP9*BKxTWAVAdI%klM7&*@HeZY<Nt_d3s{AU5n!%ayT(A3LL~O4B
>jk$NRDJQ5IERZh;;tBWfL7NL1=-N@ESw${j7-gpy>#ac#Ze*6Vj+xvjT%$?CHrPQITjzT#PerruTrmoUd@9RE_a^pWvp(_8&RhJe1}0wni`<|Eog#_
TR>hiENHu>{RBbNgx|EAguGox58jdf=-^R0#;D#J`4eErxfWFUAw9g18HbTdGW137%w?UZ-}vviogL?*4*wagu-VVCmd4|?5~#aZ+9Lpqir;^2HIO-)
-YVC`@!IYzd+?T9xA)1@S{OC&B%nFF=OsdPMIj2ru+=)IYEVEkc;#F;<NZUJIQ#@fqzE<z$`yvC%5V$@k#ymi69zO4>P2mvP_hrcWGYPlP&ghCwFU^`
w`h*iXc03^`Ic(k)g``V#d~`tUr)9&_<^^Ig;wEkBA}(L(k^8-r|=aPV?%{$ox+U_b>$4Bky%C&);{ncJsxZ1M_IV_xCQO-xoU1os|{cc19(OZN_h@1
-|xN6`tt0uVTV8of5O`3Wln-2=uXoiibk=mlBPNRgN7Q%u|~K$z3S*Mxg$;iZ|U-!0t$d%Dqw-2@Q-vche%*M?$b*`{GheB1tf!>l^m6Ayc7r#Q=sW7
Y5Y|jCt>rV7_|zTp!u0)dn`n0n&rzOD8L0p@^d!dA8jBWeNvD?3@1jlM$%5)@EkkGia`h2P|{_>oO0Q(gR(+K2JVF)T{*-R)^!RyAOV@&z^qM#@VZ~0
Z-1h*{m>e?(Wn8l4~P-Np@~%dh<8v?E}~-69z87@6-85zS-y9onbBALKO~9NK7=h2z1c-rRvZ7Z)iY;%$X>}2#UiDG8-XlKql%L}O)g?8nbApb<uEyk
xd9%ZA<_I3k%{B@Z#k0F&a|gyu7qV?lcdjGe9#+GwO<R?)l#;9_rKMk85i69#i5*e_l`I)h7P#Riat4WrO5jPSGHLC>0>}eMh>mXXCQgDO$hD3fGlyr
RKRN<g888&#XGb<(QkuibnDQecU}r)_pA2s4-a~G!!4^_a<pf_5gtFTUVq-?^cX1{Q0m(|XVz7Pmh+d_-UnSAxjkPNi}ewaF(|P5*ZXan!Sdh`lGI$c
UDum{s#pIigF-6CWMQG<wFBGwE^)VK<s>oCj>fAEdd3ICyE!-HSAcHjqoBA0#{6eA0`SfO66q`=1IL*mzt5zqChO=g>3)L=Yipp6f9Y>G4h34bixxia
I|zwmKX;(*xab$5IIi{HeF;na+BwOY+5#zeC7upbj8&56Ihn?C{=uTpTiP?Zi#dR3TF)f-Q5qwZx<Q}cx{w(+u*0~SedL7P?C(vJ{@<yz)Z){x@winx
xt@#u(IiOs4|#b>5GYS5s9&Ljk(Yg{M^u@}(D1BU+N#kI^Osoikt#D`_Y@GHjE>0!An+N&l4VzovgVr2#v_1fMCF}JV}rb&1y}XQd)0vDPqG1CoqRoN
e8x<fIh}2QpgPG=k}H!GkU2fnyQcd~0>8P34)g;KzuC&SJNR^YOsvglt1(M{h=nCINm*Q3)yauf8fw$|fTlvK$Tm8*<mb=#FVA_T|Et6xG}H^5hweXL
@!ZOWU%uLW57~p%49dc!&UzqvpUe+>QXk9FGx3rsb7L=cl1i}#1IYg^MFAuKR(FK3R5Qp&h)PdwV{$4w7C=hG>Z(M91V%luYiNZT$uB<lb6Vy@L@L^7
CR{h^n4?212o9-7lr1EVFKAG38Gmco8`sA_v%!YV^YhCj<ERp@cZ?^In~6vGVMyx)5ij-X9g$7W3a<;p<<aT2)tTybAFG5CPZ^bjSS<-9MYB88m9lTD
YWz%JoK>`=#wD!FBPMtt9UhkK2gZ$D-HV1SzJToXI3=%qcpxZ8n4MO4C_GiNmmnCnrqI)&Wdr%bdbNHcy47EQ91>aiga0NOtvomeGvaE4tt-AN80DQ*
+qY#BU2-I5xs-WPwr^_zVt(Da2OBLJhs*@3>F)zgumX4fuk=tOrR}XShf&MZL6i-KT-romsgGt}A!*{yIv7jcxu^bByef5{jVhFC=a!(HHYC~vcNXH0
y~DIZ$w&UB)Sm@>gvtynbFJy7Hhr%nj%RHt>nqS8iQ(m`v5AE!&aW@I2}%J90MVn)#!%WTDIWtE7WtRjJR^!Cr#)u`n_;$zB{?XI0ry1sBiF^Av#aAl
Vy^V5CAs}ke3rK#Yshfot!rY@Jb!5w?2gSEB<3gv=}@2u+r9Xx*kqCI95mH{x8lxbz7V9O1WDX6;CRGMvox6Z1MOJfIqlr+<;hQ_Hi{-~#S9n=x*^fI
q*ugw8$UK+9@Jv?TS6t7PgBk;tQXDTk67eqso>iQq7|#tHg>2$-xHB?*8EG0DDwT=N$jE3IFevs_SLEYuj%H1#q2J3xAX{^XvA{c7w(OsKH_3M8(e3?
eJ=RaYwJ*9%2p2$oBT0*&p|k!(;vD(+O-D=2kP`Duh-yqgt86@h0QmmcXV1rli7zl^}XQm4BK=^$qe^yusd312o1yi1>i^fMtHFMMB2@PBAcqWDbBuR
ts%=2mc>FYpgtoI16_jMTM`T>ERc3eay`CBlc-54s36!}%%hC@r^G8$0Mcqqcx(ZTc&LMhS}^X7C`TP!@L9JwXqx1z@}xh^*Y_rmSXTq<(mDnX?0dvX
31+Fc7to@wbPs&1PLhQJto@+_fdt%RbOl{qM^%>2rB!L9SYhk#!c2K*6<1Gx&F^1$sA8(s@ZVDvpn|q#-Sw@N<13jo+so^RJxf5iTpxCc&*Y@-)XBIP
i8$Fu2Ht{c*aiy57X|xg%(8_u_aj6Sw>a|i>|qAX&)zgL+-9d&a;9M;ob5C7Wk{PE6l=8wmvc6&OXK-~WLba4(z3-%iJStbB%vLjG%@?ImP0m|Xj--K
*ol!aSBHu4AUxQYt&#G(q7I!|@8tr|RTrrehGeT_Ex+pZUmQNP34_dnq5Bh)WFcNe*$=jaOAR}g%BL1LI0k;8*R+}tghST0l@KM6Ebb(qO=^r{bRaCt
NxS_0;BKtsJ1ga-eOUv-!&&AKt>zZk)ee}_P=qU+8YHDN8(GO@M@ZoF;)r*vxFE?fH>Gg^y}M-tk^rM^-${8VQ{@Zxyd%Zv#H*)slrGCY8%v~;(P>Td
1_cpi;o&R<A!TRInP?KJ?uE-R$$|ot5M}wSD$&O6y*3cm+4X2FxR%VnxajNFrRBaAOuf)t75TJX4O~3=73m}UYfQVc6+SDfZrW2GfTKiKW!j~ErW3P9
8ZygxRl|i&@@{YZ+9yC9$0pX$s)w;Ed{W`V+B}qr$sRR-joXG;wCLDyL&Q-g4Iyx?Jqaxkh3YIOhtq{oQmRHzIvO%3(9)sh0r%D#&+d{ITsuHH#o8*T
HN{0Gq=QYxWy2U^KhfUl#<wePV$hse@`aZ%S{KQ}V%5UZ&l?s4wQ~0g4>g2~OFO)%!gn`5PH@UwHTXWrr7Wy6s#_#%iV=tbp`SB8XP{G>2F4B9oJ`$L
QS!SnTzh;D2y!ABQVTc0sXqW!^SGGNR*&T|htRBoAU~o|df#s|uy>O|iaVh1lHu$Wk}6d}A_&e=iY?@l%bNBeg@RuSTS92q%WZW2NltRBZouZm^tOi{
$p+3*Tj^SK8s~abdOt=D(%E{o@*5xm84+dAxUz{ku>@NK_QACe5?2?cADw)YFaVBr$8S>c;8EDdmDT9r6(ja0M1dSNg{M%VUCBOUG(?S9TNJ(-jJDBz
JsoD+rYGVv!|p%5t&)Ae9id$5p!ktR2->s)!bt}Wvh!?_{;-ag`ska{EHUL#m5^|U7W(I%1MBx-&|5Q&Vv;FHLWYYN!x;Y3Nr+&9jWFqn=?FP|K(sna
(_iNXj5F}QeQpNI&C(lXs^tYP`H8QAKP7Tlh<K#Roi68^s?dG7>nMuS!8Ap*l)jtsspe5O!BrOC&xh5Gr?{X2l<>tBJ!#CxPycKwr|b=YcKYDgP?PFJ
-Jf!1nJkh$O9*}WT8uG~WP0n5qL)*{p=jFdUhn%&8xb`L1fxEe70x2cL6U2(2V^!^-}B0pN;_7RDI|MO5I83-tm}VA9<r<a|M5osVH~W1O+C#Qz+OK5
LdkRW?X7H~kXgPY>?p9uFc+pF#nQMOD(mgO+ZGhHmE#=j-V;%I30_|cOhcA%3;h|_mhU%{-PZ1Q;|S7D`a_|&t0#P3#7Nekq2neor&#9tWtPQpm>B=s
D02$^xZM^K3Ct>$WreyOzPPbN(fdvn1{^x@C<Jt(!TGe><@DtF0dUf|BEn|Gl8mmJ0{iT&p9UVgBVQp{NVmldQdr2(ICZ=A_dEg+8g=l%uiT3I!PaCN
>NCg{CO3)$;q7a=h4`VaD0a2e%vwy9qH8OoJGUWpp=0dY;53g59l296^kl?|0)-E<ZL>)QZVc1E1W<!@$SPT!VqO-dB|2_1QZ`l9dgj)dVTBKVc_2?!
+9qpVsyN1i$NXUJ3ScaXXph7aG#OI!$!N~aZ{SqK!DM}#dKsVPw8<!WYl;$A{}_?6Tw(Q@P1`~RE$IY#L?STZ1gJTo*J#$4CDojNrS&8=&ggPmi|v>{
ys*a|-;pbji7zW9gEz0xwn#b5>C^2$ABEJBCoDL=xNYr}l^Mu8HIl2@gv2E5DpGjXT~Nvs1td|Ikr-2kj*VO+44-h~P9{$$7yxBDhZ+b-i(WTLVbjMy
lp|KZYa0U0K9?_UMyCe?%U>PJI{{~nJF8L?q)kX+2@oVRv`E+la_enTkVSyx3Q@U(V?)W$&AT2vGhP}@96fik;<3KRRN2#e&@*3vMcoh*m6NhUBZtvh
9v^xQcyRMR$R|5+=&<W7Se4S~64Nrd!fzrLH7=+H?0hh<vj(Rc`xF4gy<v6WkcE_h`+ooqP<;<F*&E8WRun2@-!>XX!*WIMT=^@bg{Ee+jg>$soTs@C
DuU<XO^|W|t*PL6U|4{LyaTuW@X+BR?f40C{!ekPEE}MidPIDcS3lxVpgoH7EnVm^?4!9&FgMu+i*T&Df@~&H-WnK42~4<(^QsIU{Q#XfzB<et1xm>c
$#O?+Atg9L8tqjPN{i8yxtm=Dl<2<wOpz)dmxLKpR;rFuMR?N<?Z}gz;0;B$uuDj{8YskNCJBa^V7oAU&5)@J_*#QN{FDJQWxG9&DV{H<Wtl}0fz0M8
l}*fjakF9Pc5_SGF}O5L9%Gfn(waN>{cYeLW7wJ{z|nC}vwe9mEKOv0$ldThV_WylDnBf+GAT&E!ojGC8Tw`Be;GR;U9T<AXqL41M6i7$a->%Yb^Hh*
;H4&oCY-0)qS}m;O$Jvnn~xPIn8ZYS>cy_1|0(S|&-ws`vn{t>>7>v{wWyyVGcZ(pdcfn17X@q-_Dv;PHu`{2>3}qsoA#g5fHuZ6#3mKMNUJJ(+MQkW
P~&bP><0R|GL9Wt^QK&ByADUl5Bl&(Hu~B7N>3Oplq5k1^Td;FdqoXW_BtPpSLvh|HLi7G(1!mz6TbeNc+U}&Q!G9dVLFl-h_GNDol@H~$ZB~A@?1!-
!`J2gM8lkV)D!2w#QR=$v2`U11vU<DYYLpVq|#?XziJ`r`Nb0);{7)|gm5ss=_d92QVs2d?<-1wb^&-y-_a3yPEjglSOCbvR*H#b?>IADS^#>4ZK~)%
2NCX_MTjc(U))z=u*LU`O!n?k!BT*t*@8AKT<ucL2u$D)OWp|-OEIL7BmV!RH6H%1=1~^p(Z|CDGR1V^Bnf;$!*y)%%h*YfB6POpv4sZr;<C1tQXHQY
mv#AYl?W78>-?gTQ{MnfeD~?v@X)Ab_~na0cQZx_ZwT}qhW5BcV2;z>iU*_(GZOE;M2`zke@EB|kLkt@gP^3t(hm<&Q;y0$V8CKQgn{q)ml83(fg(cq
2O{LPww4f+os#`E?$eANxZw%=hE^|UiEiHRJikrO(h1m7B8z^liS@s!O1iBi8QE*$&CEXwI;7*wN~)n_*#Gzyty)3P!x1$^z_=v?ih-E2bc7}M8163P
d@ohnauNd@3kl(I*2B2>;7;A?{vVGgDCi{{Q8ayzEZse4Iq_A6F9{rvFYv11*{yslJpV$-Jd_aI%~{x0IDtEh-k&q|QI-sksdThy#y?`KoUS^2JI~>X
(kL~%$KKv6P(DJ{+t~T%ZH4Li6X0E_ps^qo>NM!PJU%sohIp7!lAiSKo}w(jxRLhcx_FybV&`%`<NV^~;*kGVEV;QQr0$>O+41tAfPAm-ZEXr({%2oJ
j>Q;!7~-1%*=(zt;wZ8$Rep<9a!gY7>dea&0RUN&pTgVRDRYw-6I2y_;<MHe-_>9I_;I4?fGS^=uyk+rJoxYeR>$P!%o|h5*fKc>D{0bJf#b=p@no3`
QeGY>`%DK=)HHX~$~Vog3C<VPjX8HWE69FwBqJo4^aHZX<(c+C5^aeM*zXIoC$std1Y5dLSnn+2V*UVoiRV~lGWWMkX1mynaATbVr=SM~EVI+DoVqfc
Kq-9s!UT>774aBoDqpZ!0NGt!P%(6l?*L+);XMISC9WU%DVbh`TH=ICXp;`6jC>wIBzGs<UV4R){viMPkwa^wP0?|)P;nkoHs$$~uMPV;SzpgkYZp{r
wE0c2li>eK5#%VBLGL87KTd{W%&Uz!iEwwfOv+`_auVz|QX>#2;1PUQ8Ny2%gN$-gj%2=o9D?%3gIP*t_ZI20NTzv_G)~(qN&k?z#9XH0?rI8*M3$%}
h1Z$E35`7k2y8N^)w=pm;{HL1UH6^OcgYE5g(|q6H?TwI6TzlmeI;Q_NJI+M4r;;kp0tGU84HU<Zc1F&%#ouJNcqd+)R6%$jkxusonciQ<7o~d81H{Q
M4i9s0pZtHQH>Z&8+<>zi_Po<<P;2tY0qeOASABtpES%<!mgfCS8k_BxX@#BZ0NX0poZJU+Bdnsf3OTuQjP%7K~}vK^Q2kAK(?Y6PvMUy*XN6(Be3$=
0w{gj!>Fab*(-C{1xe71k6%DbeF8O`(AEKs+OybajvNOBn34?op%<XT79^2bTk^jFkgJQL;SJ&;7M+^r!!%Ua*LoJl?pikAthXgZjQ7QfwK_<xUL|+q
B#j=V5$r$A+c(;oB7MwxfNuMw-TT#pcC7ee0<1Vd4u!F_>f6}FV}0Z+^$JEZ@%)K5-<Ln9BHHXBVGrwYQ*h!Z6B0wRW!ACjBG`T0+@7Ht)Bd1uUcMI`
5)D#WPx-twTzjf4{$U6qVMMbD6DqZ|JoibJAQ7tm?pH(4Th0pKnC?H-!gsBV)Z2!dRD@GEZ&0E|#$}Cfs|l|v%dJil?rA$tN?$X}E=b#7IW*Y8e1yav
Fpv8@<t&u4H?f*otcbcAdtp<+B5d8#<>qptvv_|j1PIk$F%y;Q=Mu(wQKJmVvvrK!mV0V)M9iEYh`d@+`@32`rDFd;s!i2Dtv^lC&&<ufHGB*`DNHm?
81?(zEWPr*^Gk+iJ=5qD(8nBu6dN-(=AlZ&aGj$>x6TkFem-+LHn=t$s2z=5D3x36+%U&eMAT~<l&UCysr9B+&PqEr`q!AKGwijP#+i4G0q4F<pN*(^
@sZjKaQuSd|NN!#rZlzyPcNFTn3i={*GSiW5!0Wrp}Z@N_S>JBBp)&Ysq{7^G!KJAfV~LOFESGJES&M2aqKHjyPe&3d(iD-62H5L2ldj#Y9X_ZP{Ghr
AAF*to+im5WP<VGOa>Ro%2$i<9K3nItJIV1pw!p=2UGHvjmzb^u(3-|L8@7B`-1IswadmRT}jkUoh%8g83RV@t8U?Xrpi}g;mBhmk$+-}ZLxe{15|l%
YI<D@cl&2c<HStwc>24y{{@D<i$!3Cq;#hiX0b<KyKrheqhNeAR3$I2a8)GF5=hr-T43JNtC$6KG<(Fk$xg%Z8~Uc#_L`s@%tt>@>(+1DK$%3R%5dMG
YRCODGanun(Nt#3-<q4u60K1(N%*r#Hkk@iNgqqOrhS^z%S`xyu>gr@R~7h8^A62!dlc`mqWD;Fu!ch1r4?^M>?I{*gvY0vS+vcJXtbL-41F3(ssw!7
L>SaYC5jp-z^=N*FIjTQZ`lHShgK)XaC-J@?Ja`z8)uz#uyTLxyi#}`mj8QObfTPh<Q;G?P%F4Z_2*Wq?)&6nnQm~+uJ;~-xf5m(XAzn}haspGh!)xh
@V$P>PSyPW`8^d8VYjp%7to2#o;`pIW5Nf84hTQt(FzR_9)J1=<Y6GSvYnUIWB}4*bjs8E6EzqI4Q!vZhb_FHt-W+Qu<K8z<SIq=3%0h?K)Dy@SEZ1I
Gy1yxK=VdGFbAdK)4P4L23jQK+UdTeG%<VT0bye*D<iQIFRXE`b+u4K$IVC}hPbgGhf)Njq=X&W5aOUS?V#^+K;v8BWXzD&oA#5sv*Ly|QKRUWOIJe1
n{*P&0VcG?QoA-WB5@wuC*5ipra{@U&VNJd1OWr+XS!x8_xPV0ExUit5K5(<M+;T^yQ&qZuju5jl+m<QeqLOuq+WP(+LRFEFNU&^6^T;-Fh9qb+1muh
gbJQxHp|*IT{Jd{MCRw(6Nl?B&;PUvu3UDP@;<rh_rd5Z*r!hzI*~6IUn6X)8Y&Mn2P<#D1<B!=8}dVN3PCc(<CvNX7?cE;tKGivcZ(u^F{Ntr2$oVf
n{Ua=r2QjGzJa`e2V70pH=3Gm0s+`Qff$T0vOziT!L+fH_v|-qwr?g$00VLswpVXlqwl(ua(Pe;SEYPy<LrtA^`VPhJbrO$`u0L};e4JxaM$^yAD~&h
@!js6t_*TpTFQ%S>`X{j`C^Y3brC`)<#Jx1%LP|HV(MxzbXH_;M$;M-84zq>W&7R9zTHm4V7?uYidVRgH(I0B2TCPj=$0XT1|V3s+y2dfebVCAMidrg
7?aAsEyB<Qdclg-QIjHAA}UR49?IV13izvu=z+_*9d~jC`QfMJ2i#mri$H^ZJTS9o6)Mpa+)b?#%xRQwQ!8DHhNxm8eD<q6xZ@F+t-?DX@8_WfF~s++
-wsyjC7=S%YFvD-hBNT|HjmaT9Aq=O;+X5+%v}S*RKj$>B?85V@jGOh8Zwe1tQ45&q!8PS=jjyfBWk(^>QPlm(DPP{3ko&5wxJj%?BOEwxNgMw+*>)$
*EFxTr(^tkI8j0FfTd@@_DdHuXb4Zlc=|52I(4YqKp3!MvT`I+uF~=f`lM#6Eu@q?R}r!4NaTg|VM0Mhe!0%SX~o5ckB^Qk8N`@NQ+75TSkAYR-GhGl
<h;GBNtYzCot$fP{y%68+eBB#=w@2L3dmnKEz;FSVl)h=;uu{<U|lY2=DLI7D3FVR9)4B$BO6?jg1fen2YlrKd(Qp)@SSF|l|jBk!n5bfTdTH5u!{sE
AwK)1lY|Y(RvPJa3FAwd5$SpB^XDSD%+Ji-J<T7kt!oT<E*J51LBy42273j9yDtOR#vPf4A=@QZq{*^@c+j{E{&grR8l7|?h~ODRO#-43Q-f6H?X*mZ
@8`=D*B#b`@mF+k?K8`w7wB3o?|)YQ(n1ryb#(%hr4HO^*u9UNQtSU8{UE>&95?8~DtxHdX~F=mqkVL^#&}gG!g(+NkYw`I!$V=(z_yhXmXnHv+`r48
KyNY*GskoY)+mt^Di#QGv;xg7Wt)A(7v_SYpR^PCL_$o$H(VAuJEJv~j@%}my=rC~kJpBXlyrb}MLKFXcD0uP(6u*N5&f%Vz21f-o8d0+)*32{d#~*v
(JPFXI_5ViNJ08Z;c3s78(D*hkT@;l(f-}^=oCA}Vr=`M2v=7>b~ok{I$IOR2D9s0SQWs7(pld<6X4#qp4w_>YfT5cq17>_!v-jvDV^!aW}AX8P4k_R
dV)q{NP%t?Es=OcOi3f?4rVeAUv~=M-;YqA<%wvsK2#PD+cFSRPtuwrX_@KdHCZ-cvE8@915hI-lGey7e1AiJ$?XL&*M4uEY(D4G9($8<_$2&wj{~U*
ZWOf8_bJKqakgFDT+|ACu<{cB0=4r~OUfwHQ%F^BEhp2@NwW9g?(OGT>bMhRPqxA2%p7*)m~qCfkG)u&Iylu&zOjCZds57AK9gd<0~n}Ba_?n|0r>QR
vYB|CqZ?7OeMz^mcXX~7`dd7}am_PGLbK5}mjQH!S{b%(*CjA$?;{LBZ7Ef56#z3bPTHvc0(Sc-v^43EK{`}1y6P^4vy*i+Vqg&TVjBT<dd`})OCdrr
w+h^FCiFoy22iEiC4c`v8aK}g%oUj|@J#W1-h9)?p;0Df6&nKaoCMjZ#?%TTMg|?msNBQD^SRBw(ZEhzmTYsWXQuo&iCy-fQJl%#^*hX&tKMuPYoo3o
t`l&3FNhCNx>R1RSu3+LlpjT(+!?E9Ie^d$I7j7)ue=b3|DLCVNHPEbkrWMcDR?@^00HC01fi)CvJBLzvBYQl0ssI200dcD
"""

chunks = list(certificates())
if len(chunks) != 57 or {i for i,x in enumerate(chunks) if x} != {
    2,3,9,10,27,*range(12,21),*range(23,26),*range(32,57)}:
  raise ArithmeticError("missing numerical records")

def diameter_nine():
  """Exclude height <= 4 or undirected diameter <= 8, for any number of labels."""
  from functools import cache
  from math import isqrt

  U = 15*2**18

  def ceildiv(a, b):
    return-((-a)//b)

  def check(ok):
    if not ok:
      raise ArithmeticError("diameter bound failed")

  def upper4(r, f):
    """Upper bound for r T_4(f/r)."""
    check(r >= abs(f))
    return (3*r+f+2*(isqrt(2*r*(r+f))+1)+7)//8

  def upper3(r, f):
    a,b = 4096,8192
    while a < b:
      y = (a+b)//2
      if y*(4*y*y-3*8192**2)*r >= f*8192**3:
        b = y
      else:
        a = y+1
    return ceildiv(b**3*r,8192**3)

  @cache
  def upper(k, c):
    """Upper bound for U T_k(c/U), using Chebyshev polynomials."""
    check(abs(c) <= U)
    start = {5:809017,6:866026,7:900969,8:923880}
    a,b = ceildiv(start[k]*U,10**6),U
    while a < b:
      y = (a+b)//2
      x,w = 1,y
      for _ in range(1, k):
        x,w = w,2*y*w-x*U**2
      if w >= c*U**(k-1):
        b = y
      else:
        a = y+1
    return ceildiv(b**k, U**(k-1))

  @cache
  def fan(n, k=5):
    """Integer rays, upper length and upper support from the younger label."""
    rows = []
    for sign in (-1,1):
      for i in range(-n,n):
        z,x = -sign*i,sign*(n-abs(i))
        t = isqrt((z*z+x*x)*U**2)
        r = t+1
        c = ceildiv(z*U**2, r if z < 0 else t)
        rows.append((z,x,r,ceildiv(r*upper(k,c),U)))
    return rows

  def fan_sum(rows, n):
    """Lower bound for 12 U times the negative second moment."""
    total = 0
    scale = U**3*n
    a,u = rows[-1]
    for b,v in rows:
      if u >= 0 and v >= 0:
        s,t = u*b,v*a
        total += (s*s+s*t+t*t)*scale//(a*b)**3
      a,u = b,v
    return total

  @cache
  def cs(t):
    norm = U*U+t*t
    return U*(U*U-t*t)//norm,2*t*U*U//norm

  def angles(lo, hi):
    c0,s0 = cs(lo)
    c1,s1 = cs(hi)
    return c1,c0+1,min(s0,s1),U if lo <= U <= hi else max(s0,s1)+1

  def paircheck(k, n):
    """k = 1,2,3,4 for (B,C), (A,B), (A,C), (v,E) respectively."""
    m = 8 if k == 1 else 6 if k == 4 else 7
    rays = fan(n,m)

    def visit(lo, hi, rl, rh):
      cL,cH,sL,sH = angles(lo,hi)
      rl = max(rl, U+lo*lo//U)
      if k != 3:
        if cH <= 0:
          return 0
        rl = max(rl, U*U//cH)
      rh = min(rh,3*upper(m,-cL))
      if rl > rh:
        return 0
      if k == 4 and 2*rh*sH <= U**2: return 0
      if k == 1 and rh*sH <= U**2:
        return 0
      if k == 2 and rh*sH*25 <= 18*U**2:
        return 0
      if (k == 3 and rh*sH*5 <= 4*U**2
          and rh*cH*5 <= 8*U**2 and rl*cL*25 >= 21*U**2):
        return 0
      a = min(24,max(16,(12*U+11*((lo+hi)//2)+U//2)//U))
      rows = []
      for z,x,r,h in rays:
        f = min(r, max(z*cL,z*cH)+max(x*sL,x*sH))
        if k >= 3:
          cap = upper3(r,f)
        elif k == 2:
          g = max(abs(x*c-z*s) for c in (cL,cH) for s in (sL,sH))
          cap = max(f+g,ceildiv(8*f,5)+g,ceildiv(r+f,2))
        else:
          cap = max(f,0)
        bound = ceildiv(rh*cap,U)
        height = -ceildiv((32-a)*z*U+a*ceildiv(max(rh*f,rl*f),U),32)
        rows.append((max(h,bound),height))
      if fan_sum(rows,n)*a*(32-a)*sL*rl > 8*32**2*U**3:
        return 1
      check(max(hi-lo,rh-rl) > 1)
      if rh-rl > 2*(hi-lo) or hi-lo <= 1:
        mid = (rl+rh)//2
        return visit(lo,hi,rl,mid)+visit(lo,hi,mid,rh)
      mid = (lo+hi)//2
      return visit(lo,mid,rl,rh)+visit(mid,hi,rl,rh)

    return visit(0,3*U//2,U,3*U)

  def outer(D, F):
    """Bound for the last three groups, with any common scale."""
    g = D if F >= 0 else isqrt(D*D-F*F)+1
    return max((max(84*F,160*F)+80*g+99)//100,
           (max(1250*D+1000*F,1620*D+1450*F)+720*g+1999)//2000)

  def controls():
    check(1000*upper3((isqrt(5*U*U)+2)//2,-U)<277*U)
    check(1000*upper(6,-U)<422*U and 1000*upper(5,-U)<347*U)
    check(3*upper(8,-U)*5 < 8*U)
    check(3*upper(7,-U)*20 < 29*U)
    check(3*upper(5,-U)*25 < 26*U)
    # Tilt by 2/25 relative to -A/|A|.  Bound the W group by cos(alpha).
    D = ceildiv(251*U,250)
    check(3*outer(D,-U) < U)
    for i in range(2048):
      x,y = i*U//2048,(i+1)*U//2048
      f = -x-2*isqrt(U*U-y*y)//25
      check(3*y*upper4(D,f) < U**2)
    # Nearly axial bounds relative to -v.
    check(3*outer(ceildiv(1040*U,1000),-U) < U)
    check(3*upper4(ceildiv(1037*U,1000),-U) < U)
    for j in (1,2):
      check(3*(25-2*j*j)*(5+j)**2 < 4*5**4)

  def near_axis():
    """First-child test on the plane spanned by v and the child."""
    n = 80
    R = ceildiv(26*U,25)
    lines = []
    for o in (-1,1):
      for k in (-1,1):
        rows = []
        for z,x,r,h in fan(n):
          if z > 0:
            continue
          F = R*z+ceildiv(R*abs(x)*282*(o*x >= 0),1000)
          D = ceildiv(R*1040*r,1000*U)
          G = R*z+ceildiv(R*abs(x)*274*(k*x >= 0),1000)
          W = ceildiv(R*1037*r,1000*U)
          rows.append((z,x,max(h,outer(D,F),upper4(W,G))))
        lines.append(rows)

    def visit(a, b, data):
      rL = 4*U**3//(3*(U+b)**2)
      cL = U-ceildiv(2*b*b,U)
      rH = U-2*a*a//U
      if rL > rH:
        return 0
      sL = 2*a*isqrt(U*U-a*a)//U
      sH = ceildiv(2*b*(isqrt(U*U-b*b)+1),U)
      qL,qH = rL*sL//U,ceildiv(rH*sH,U)
      pL = rL*cL//U
      for j in (35,32,40,30,44,37,42):
        rows = [(bound,-ceildiv(z*((100-j)*U+j*pL)+j*x*(qH if x >= 0 else qL),100))
            for z,x,bound in data]
        if fan_sum(rows,n)*qL*j*(100-j) > 8*100**2*U**2:
          return 1
      check(b-a > 1)
      m = (a+b)//2
      return visit(a,m,data)+visit(m,b,data)

    return tuple(visit(U//5,2*U//5,data) for data in lines)

  @cache
  def radius_bound(cL, sH):
    t = min(U,-cL+ceildiv(2*sH,25))
    if t < 0:
      t = ceildiv(t*250,251)
    return ceildiv(753*upper(5,t),250)

  def main_boxes():
    n = 12
    rays = fan(n)
    tally = [0]*4
    u5 = upper(5,-U)

    def visit(lo, hi, rl, rh, ul, uh, bl, bh):
      cL,cH,sL,sH = angles(lo,hi)
      rl = max(rl,U+lo*lo//U)
      rh = min(rh,radius_bound(cL,sH))
      if rl > rh:
        return
      pl = min(rl*cL,rh*cL)//U
      ph = ceildiv(max(rl*cH,rh*cH),U)
      ql,qh = rl*sL//U,ceildiv(rh*sH,U)

      # (2u-p)^2 + (2b-q)^2 <= R^2.
      uh = min(uh,(rh+ph)//2+1)
      e = max(0,2*ul-ph,pl-2*uh)
      if ul > uh or e > rh:
        return
      d = isqrt(rh*rh-e*e)+1
      bl = max(bl,(ql-d)//2)
      bh = min(bh,(qh+d)//2+1)
      f = max(0,2*bl-qh,ql-2*bh)
      if bl > bh or f > rh:
        return
      uh = min(uh,(ph+isqrt(rh*rh-f*f))//2+1)
      if ul > uh:
        return
      if sH*1000 <= cL*282 and bh*1000 <= ul*274:
        tally[0] += 1
        return

      # Lower bound for |W|^2-pu, then signed transverse projections.
      m = max(ul,min(uh,ph//2))
      H = m*m-ph*m-1+bl*bl
      if H > bh*qh:
        return
      wr = min(rh,isqrt(uh*uh+bh*bh)+1)
      if ul > wr or pl > rh:
        return
      mW = isqrt(U*U+(bh*U//ul+1)**2)+1
      if 3*max(ceildiv(uh*upper4(mW,-U),U),ceildiv(rh*outer(U,-cL),U),u5) < max(ul,pl):
        tally[1] += 1
        return

      # Try the two planes, starting with the larger determinant bound.
      small = min(hi-lo,rh-rl,uh-ul,bh-bl) < U//64
      for mode in ((1,0) if bl > ql else (0,1)):
        low = ql if mode == 0 else bl
        if low < U//5 or (not small and 4*low < 3*max(ql,bl)):
          continue
        if mode == 0:
          L = max(-bh,H//(qh if H >= 0 else ql))
          a = min(24,max(16,(13*U+11*((lo+hi)//2)+U//2)//U))
        else:
          K = max(-qh,H//(bh if H >= 0 else bl))
          kL = max(-sH,K*U//(rh if K > 0 else rl))
          a = min(23,16+7*bl//(2*ul))
        rows = []
        for z,x,r,h in rays:
          if mode == 0:
            f = (cH if z >= 0 else cL)*z+(sH if x >= 0 else sL)*x
            F = (f*(rh if f >= 0 else rl)+U-1)//U
            height = (-(32-a)*z*U-a*F)//32
            if height < 0:
              rows.append((1,-1))
              continue
            G = (uh if z >= 0 else ul)*z+(bh if x >= 0 else L)*x
            g = max((cH if x >= 0 else cL)*x-(sL if z >= 0 else sH)*z,
                -(cL if x >= 0 else cH)*x+(sH if z >= 0 else sL)*z)
            C = max((84 if f < 0 else 160)*f+80*g,0)
            B = max(1250*r+1000*f,1620*r+1450*f)+720*g
            o = (max(20*C,B)*rh+2000*U-1)//(2000*U)
          else:
            G = (uh if z >= 0 else ul)*z+(bh if x >= 0 else bl)*x
            height = (-(32-a)*z*U-a*G)//32
            if height < 0:
              rows.append((1,-1))
              continue
            F = (cH if z >= 0 else cL)*z+(sH if x >= 0 else kL)*x
            if F < -r:
              return
            o = (rh*outer(r,F)+U-1)//U
          W = (wr*r+U-1)//U
          if G < -W:
            return
          rows.append((max(h,o,upper4(W,min(W,G))),height))

        # Cut a smaller triangle off the positive moment bound using W.
        reduced = U
        if mode == 0 and L > 0 and ph < U:
          alpha = uh-(pl*L//qh if pl > 0 else pl*bh//ql)
          excess = ul-U+L*(U-ph)//qh
          X = min(U,excess*(32-a)*U//(32*alpha)) if alpha > 0 else U
          Y = min(U,excess*a*ql//(32*bh))
          reduced -= X*Y*(6*U**2-4*U*(X+Y)+X*X+X*Y+Y*Y)//U**3
        if fan_sum(rows,n)*a*(32-a)*low > 8*32**2*U*reduced:
          tally[2+mode] += 1
          return

      lengths = [3*(hi-lo),rh-rl,uh-ul,bh-bl]
      i = lengths.index(max(lengths))
      args = [lo,hi,rl,rh,ul,uh,bl,bh]
      check(args[2*i+1]-args[2*i] > 1)
      m = (args[2*i]+args[2*i+1])//2
      left,right = args.copy(),args.copy()
      left[2*i+1] = right[2*i] = m
      visit(*left)
      visit(*right)

    visit(0,3*U//2,U,4*U,U,4*U,0,4*U)
    return tuple(tally)

  def stem5(second=False):
    """Original root at most three steps above a height-five subtree."""
    n = 32
    rays = fan(n,6)
    check(3*upper3(U,-4*U//5) < U)
    check(3*upper(6,-U)*100 < 127*U)

    def visit(lo, hi, rl, rh):
      cL,cH,sL,sH = angles(lo,hi)
      if second:
        if cH <= 0:
          return 0
        rl = max(rl,U**2//cH)
        rh = min(rh,ceildiv(139*U,100))
      else:
        rl = max(rl,U**2//upper3(U,min(U,cH)))
        rh = min(rh,3*upper(6,-cL))
      if rl > rh:
        return 0
      if rh*sH*100 <= 55*U**2 and (second or (
          rl*cL*100 >= 85*U**2 and rh*cH*100 <= 155*U**2)):
        return 0
      ph = ceildiv(max(rh*cH,rl*cH),U)
      qh = ceildiv(rh*sH,U)
      dL = -rh
      if second:
        pass
      elif ph*100 < 84*U:
        disc = 10000*qh**2-4*84*U*(84*U-100*ph)
        if disc < 0:
          return 0
        dL = (100*qh-isqrt(disc)-1)//168
      else:
        ql = rl*sL//U
        j = 100*ph
        phi = U*(j-84*U) if j < 168*U else ceildiv(j*j,336)
        dL = (100*ql-isqrt(10000*ql**2+4*84*phi)-1)//168
      a = min(24,max(16,(12*U+11*((lo+hi)//2)+U//2)//U))
      rows = []
      for z,x,r,h in rays:
        f = min(r,max(z*cL,z*cH)+max(x*sL,x*sH))
        wt = max(U*z,rh*z)+abs(x)*(isqrt(rh*rh-U*U)+1)
        if x < 0:
          wt = min(wt,max(U*z,rh*z)+x*dL)
        if second:
          side = ceildiv(max(102*r+85*z*U,139*r+127*z*U)+55*abs(x)*U,200)
        else:
          side = ceildiv(rh*r+wt*U,2*U)
        bound = max(side,ceildiv(rh*(r+f),2*U))
        height = -ceildiv((32-a)*z*U+a*ceildiv(max(rh*f,rl*f),U),32)
        rows.append((max(h,bound),height))
      if fan_sum(rows,n)*a*(32-a)*sL*rl > 8*32**2*U**3:
        return 1
      check(max(hi-lo,rh-rl) > 1)
      if rh-rl > 2*(hi-lo) or hi-lo <= 1:
        mid = (rl+rh)//2
        return visit(lo,hi,rl,mid)+visit(lo,hi,mid,rh)
      mid = (lo+hi)//2
      return visit(lo,mid,rl,rh)+visit(mid,hi,rl,rh)

    return visit(0,3*U,U,3*U)

  def single5(extra=False,n=20, pieces=512):
    """At height five the deepest vertices need two depth-two ancestors."""
    # D=(-1, .7) controls the clipped support at rays close to -e.
    r = isqrt(149*U**2)+1
    check(1000*ceildiv(r*upper(6,ceildiv(-10*U**2,r)),U) <= 7042*U)

    def from_child(k,z,x,r):
      # For P, -L in the first projection, P+(11/5)L <= 6/5.
      value = 0
      for i in range(pieces):
        a,b = i*U//pieces,ceildiv((i+1)*U,pieces)
        j = max(a,min(U//2,b))
        L = min(isqrt(j*(U-j))+1,ceildiv(6*U-5*a,11))
        F = max(z*a,z*b)-x*L
        D = ceildiv(r*(isqrt(b*U)+1),U)
        F = min(D,F)
        if k == 4:
          h = upper4(D,F)
        else:
          h = ceildiv(D*upper(5,ceildiv(F*U,D)),U)
        value = max(value,h)
      return value

    @cache
    def lines(depth,high):
      data = []
      for z,x,r,h in fan(n):
        if not high and x < 0:
          h = min(h,from_child(4,z,x,r))
        if depth == 4:
          a = ceildiv(r*upper(6,ceildiv(z*U**2,r if z<0 else r-1)),U)
          if 10*abs(x) <= -7*z:
            a = min(a,ceildiv(U*(546*abs(x)-322*z),1000))
          if not high and x < 0:
            a = min(a,from_child(5,z,x,r))
          h = max(h,a)
        h = max(h,ceildiv(max(102*r+85*z*U,139*r+127*z*U)+55*abs(x)*U,200),
             ceildiv(max(100*z,139*z)*U+97*abs(x)*U,100))
        Q=50 if (x>0 and extra) or (x<0 and high and not extra) else 10
        for p in range(100,114):
          R=ceildiv(isqrt(((p+1)**2+2500)*r*r)+1,100)
          F=ceildiv((max(z*p,z*(p+1))+Q*abs(x))*U,100)
          h=max(h,upper3(R,min(R,F)))
        data.append((z,x,r,h))
      return data

    def visit(depth,high,lo,hi,rl,rh):
      cL,cH,sL,sH = angles(lo,hi)
      cH = min(U,cH)
      cap = upper4(U,-cL) if depth == 5 else upper3(U,-cL)
      rl = max(rl,161*U**2//(500*cap) if depth == 5 else U**2//(3*cap))
      rh = min(rh,(U+cH)//2)
      if rl > rh:
        return 0
      pl = min(rl*cL,rh*cL)//U
      ql,qh = rl*sL//U,ceildiv(rh*sH,U)
      rows = []
      for z,x,r,h in lines(depth,high):
        f = (cH if z>=0 else cL)*z+(sH if x>=0 else sL)*x
        F = ceildiv(f*(rh if f>=0 else rl),U)
        if depth == 5:
          h = max(h,ceildiv(rh*upper4(r,min(r,f)),U))
        rows.append((z,F,h))

      # Lower estimates for the parent corner intercepts divided by
      # 1-lambda and lambda respectively.
      A = B = 0
      if rl > cH:
        eta = 2*rl-cH
        top = min(U,2*rh-cL)
        H = isqrt(U**2-eta**2)+1
        J = isqrt(U**2-top**2)
        if H < sL:
          den = sH*top+max(cH*H,cH*J)
          A = U-ceildiv(cH*U,rl if cH>=0 else rh)
          B = U*(rl-cH)*(sL-H)//den
      choices = (4,6,3,7,5,8,2,9) if high else (10,9,11,12,8,13,14,15,16)
      for a in choices:
        def cut(A,B):
          X=min(U,(32-a)*A//32)
          Y=min(U,a*B//32)
          return U-X*Y*(6*U**2-4*U*(X+Y)+X*X+X*Y+Y*Y)//U**3
        red=cut(A,B)
        if extra:
          ph=ceildiv(max(rh*cH,rl*cH),U)
          red=min(red,cut(min(U,U*(U-ph)//max(1,10*qh-pl)),U-ph))
        if high:
          d = max(0,((32-a)*5*U+a*(5*pl-11*qh))//160)
          red -= (32-a)*2000*d**3//(32*2187*U**2)
        score = fan_sum([(h,(-(32-a)*z*U-a*F)//32) for z,F,h in rows],n)
        if score*a*(32-a)*ql > 8*32**2*U*red:
          return 1
      check(max(hi-lo,rh-rl) > 1)
      if rh-rl > 2*(hi-lo) or hi-lo<=1:
        m = (rl+rh)//2
        return visit(depth,high,lo,hi,rl,m)+visit(depth,high,lo,hi,m,rh)
      m = (lo+hi)//2
      return visit(depth,high,lo,m,rl,rh)+visit(depth,high,m,hi,rl,rh)

    return tuple(visit(d,h,0,3*U//2,U//4,U) for d in (4,5) for h in (False,True))

  def two5(n=26,pieces=512):
    # Lower and upper M times 1000, hundredths of opposite and same-side
    # height slopes, hundredths of the B budget.
    cases=[(322,335,14,18,900),(335,350,14,20,900),(350,362,14,22,900),
         (362,375,16,22,875),(375,390,16,24,835),(390,403,18,28,791),
         (403,410,18,28,776),(410,415,18,28,763),(415,418,18,28,751),
         (418,420,18,30,744),(420,422,18,30,737)]
    rays,base=[],[]
    for i in range(-n,n+1):
      z,x=i,n-abs(i)
      r=isqrt((z*z+x*x)*U**2)+1
      g=139*r+U*max(100*z,127*z)
      base.append(max(upper4(r,z*U),ceildiv(U*(max(85*z,127*z)+55*x),100),
              ceildiv(g+20*x*U,200)))
      rays.append((z,x,r,max(base[-1],ceildiv(g+55*x*U,200))))
    def case(low,high,D,E,C):
      l=low*U//1000
      m=ceildiv(high*U,1000)
      def smax(p):
        return min((U+isqrt(U*(U+8*p))+1)//4,24*m-p-isqrt(512*m*m-64*m*p))
      weak=base.copy()
      strong=[h for z,x,r,h in rays]
      for i in range(pieces):
        a=9*U*i//(8*pieces)-U//8
        b=ceildiv(9*U*(i+1),8*pieces)-U//8
        s=smax(b)
        t=s*s-max(0,a,-b)**2
        if t<0:
          continue
        q=isqrt(t)+1
        for j,(z,x,r,h) in enumerate(rays):
          if z>=1:
            break
          r0=(s*r+U-1)//U
          p=a*z if z<0 else b*z
          weak[j]=max(weak[j],upper4(r0,min(r0,p)))
          strong[j]=max(strong[j],upper4(r0,min(r0,p+q*x)))
      weak[0]=strong[0]=n*m
      def negative(h,d):
        return fan_sum([(a,(-U*(100*z+d*x))//100)
                for a,(z,x,r,_) in zip(h,rays)],n)//8
      full=[max(a,h) for a,(_,_,_,h) in zip(weak,rays)]
      side=negative(strong,E)+negative(full,-E)
      allB=[a if z<=0 else max(a,r) for a,(z,x,r,h) in zip(strong,rays)]
      check(negative(allB,-D)+2000*U//(D*(D+20))>ceildiv(C*U,100))
      countA=countB=0
      def testB(a,b,u,v):
        nonlocal countB
        countB+=1
        s=smax(b)
        t=s*s-max(0,a,-b)**2
        if u*u>t:
          return
        v=min(v,isqrt(t)+1)
        cap=[]
        for j,(z,x,r,h) in enumerate(rays):
          y=(s*r+U-1)//U
          f=(a if z<0 else b)*z+v*x
          cap.append(max(weak[j],upper4(y,min(y,f))))
        cap[0]=n*m
        val=negative(cap,-D)
        K=D*a+100*u
        if K>D*U:
          val+=U*(K-D*U)**4//(10000*D*K*u**3)
        if 100*val>C*U:
          return
        if max(b-a,v-u)<2:
          raise ArithmeticError(('B',high,a,u,val))
        if b-a>v-u:
          w=(a+b)//2
          testB(a,w,u,v)
          testB(w,b,u,v)
        else:
          w=(u+v)//2
          testB(a,b,u,w)
          testB(a,b,w,v)
      def testA(a,b,i,j):
        nonlocal countA
        countA+=1
        cl,ch,sl,sh=angles(a,b)
        ch=min(U,ch)
        rl=max((cl+U-j)//2,l*U//upper4(U,-cl))
        rh=min((ch+U-i+1)//2,ceildiv(m*U,upper4(U,-ch)-2))
        if rl>rh:
          return
        pl=min(rl*cl,rh*cl)//U
        ph=ceildiv(max(rl*ch,rh*ch),U)
        ql=rl*sl//U
        qh=ceildiv(rh*sh,U)
        A=B=0
        if rl>ch and j<U:
          H=isqrt(j*(2*U-j))+1
          J=isqrt(i*(2*U-i))
          den=sh*(U-i)+max(ch*H,ch*J)
          if H<sl and den>0:
            A=U-ceildiv(ch*U,rl if ch>=0 else rh)
            B=U*(rl-ch)*(sl-H)//den
        def pos(d):
          if ql<=0 or 100*ql<=d*ph:
            return 1000000*U
          X=min(U,A*(100*ql-d*ph)//(100*ql+d*(U-ph)))
          Y=d*min(B,U,U-ph)*U//(100*qh+d*(U-pl))
          red=U-X*Y*(6*U**2-4*U*(X+Y)+X*X+X*Y+Y*Y)//U**3
          return max(ceildiv(red*(100*ql+d*(U-p))**4,10000*d*ql**3*(100*ql-d*p)) for p in (pl,ph))
        if pos(E)<side:
          cap=[]
          for k,(z,x,r,h) in enumerate(rays):
            w=(ch if z>=0 else cl)*z+sh*x
            cap.append(max(full[k],ceildiv(rh*upper4(r,min(r,w)),U)))
          cap[0]=n*m
          if pos(D)<negative(cap,D)+C*U//100:
            return
        if max(b-a,j-i)<2:
          raise ArithmeticError(('A',high,a,i))
        if 2*(b-a)>j-i and b-a>=2:
          w=(a+b)//2
          testA(a,w,i,j)
          testA(w,b,i,j)
        else:
          w=(i+j)//2
          testA(a,b,i,w)
          testA(a,b,w,j)
      testB(-U//8,U,0,U)
      testA(0,3*U//2,0,2*U)
      return countA,countB
    return tuple(case(*q) for q in cases)

  controls()
  pairs = paircheck(1,32),paircheck(2,64),paircheck(3,48),paircheck(4,32)
  return pairs,near_axis(),main_boxes(),(stem5(),stem5(True))+single5()+single5(True),two5()

def common(parent, siblings=False):
  """Apply the diameter theorem and the verified arm descriptors of PR #273321."""
  if len(parent) not in (12,13) or parent[0] != -1:
    raise ArithmeticError("expected twelve or thirteen labels")
  paths = [()]
  for i, p in enumerate(parent[1:],1):
    if not 0 <= p < i:
      raise ArithmeticError("parents must precede children")
    paths.append(paths[p]+(i,))
  h = max(map(len, paths))

  def branch(a, ps):
    return [()]+[p[p.index(a)+1:] for p in ps if a in p and p[-1] != a]

  def distance(p, q):
    common = 0
    for a,b in zip(p,q):
      if a != b:
        break
      common += 1
    return len(p)+len(q)-2*common

  if h > 8:
    return False
  if all(distance(p,q) <= 8 for j,p in enumerate(paths) for q in paths[:j]):
    return True

  # Height five after changing coordinates by at most three edges.
  # Off this stem and its terminal subtree allow children of the root
  # and direct children of the last ancestor.
  deep = [p for p in paths if len(p)==h]
  stem = deep[0][:h-5]
  if len({p[:h-3] for p in deep})==1 and all(
      len(p)<=1+(siblings and h==6 and len(deep)==1) or
      p[:h-5]==stem or p==stem[:len(p)] or
      (len(p)==len(stem) and p[:-1]==stem[:-1]) for p in paths):
    return True
  if h<=7 and all(p[:h-5]==stem or p==stem[:len(p)] or
        (siblings and len(p)==len(stem) and p[:-1]==stem[:-1]) for p in paths):
    if len({p[:h-3] for p in paths if len(p)>=h-1})<=2:
      return True

  def fits(lengths, bound):
    return (max(lengths)<=bound and lengths.count(bound)<=1 and
        sum(v>=bound-1 for v in lengths)<=2)

  def paired(ps,j,k):
    if max(map(len,ps))>6:
      return False
    for a in ps:
      if len(a)!=2:
        continue
      A=[p for p in ps if a[-1] in p]
      if k==1 and sum(len(p)==6 for p in A)>1:
        continue
      if k==3 and len({p[2] for p in A if len(p)>(3 if siblings else 2)})!=1:
        continue
      if not k and not fits(list(map(len,A)),6):
        continue
      # Record 20 with the extra depth-three group validated.
      if j==3 and len({p[2] for p in A if len(p)>3})!=1:
        continue
      for b in ps:
        if len(b)!=2 or a==b:
          continue
        B=[len(p) for p in ps if b[-1] in p]
        if max(B)>j or (not k and not fits(B,j)):
          continue
        if all(len(p)<=(2 if k else 0) or p==a[:-1] or p==b[:-1]
             or a[-1] in p or b[-1] in p for p in ps):
          return True
    return False

  # Records 2,3.
  ps=paths
  for shifts in range(3):
    if max(map(len,ps))<=6 and len({p[2] for p in ps if len(p)>3})==1:
      return True
    first=[p[-1] for p in ps if len(p)==1]
    if len(first)!=1 or shifts==2:
      break
    ps=branch(first[0],ps)

  # PATH8 entries 36 through 43 with one first child.
  if h==8:
    if sum(len(p)==1 for p in paths)!=1:
      return False
    ps=branch(next(p[0] for p in paths if p),paths)
    for t in ps:
      if len(t)==7:
        x,y,z=([len(p) for p in ps if a not in p] for a in t[1:4])
        if max(x)<=2 and max(y)<=3 and max(z)<=4:
          return True
        if fits(list(map(len,ps)),7) and max(y)<=3 and y.count(3)<=1 and max(z)<=3:
          return True
    return False

  # Records 23-25 and 12-20,27.
  if paired(paths,4,1) or paired(paths,4,3):
    return True
  d=list(map(len,paths))
  for t in paths:
    if len(t)==7:
      x,y,z=([len(p) for p in paths if a not in p] for a in t[1:4])
      if max(z)>5:
        continue
      if max(x)<=3 and x.count(3)<=1 and max(y)<=3:
        return True
      if fits(d,7):
        if max(y)<=3 and y.count(3)<=2:
          return True
        if max(x)<=2 and max(y)<=4 and y.count(4)<=2:
          return True
    elif len(t)==1:
      r=max(len(p) for p in paths if t[-1] not in p)
      if r<=1:
        ps=branch(t[-1],paths)
        if (r==0 and paired(ps,4,0)) or paired(ps,3,0):
          return True
  return False




# Explicit rational solids and expected summaries
EXPECTED = (
    (111, 176, 285, 10, 26, 3042696, 2, 2, 1, 0),
    (111, 218, 327, 10, 27, 3035266, 69, 142, 36, 23),
    (111, 218, 327, 10, 27, 3035271, 82, 133, 39, 27),
    (111, 218, 327, 10, 27, 3035243, 68, 103, 56, 30),
    (111, 218, 327, 10, 27, 3035245, 75, 106, 50, 34),
    (112, 160, 270, 10, 159, 3083728, 22, 32, 10, 7),
    (112, 220, 330, 10, 29, 3034482, 401, 824, 209, 137),
    (112, 220, 330, 10, 29, 3034357, 395, 594, 324, 178),
    (112, 220, 330, 10, 29, 3034377, 437, 616, 289, 197),
    (113, 150, 261, 0, 2, 3045892, 12, 17, 8, 5),
    (113, 222, 333, 10, 28, 3044670, 711, 1462, 371, 244),
    (113, 222, 333, 10, 28, 3044445, 700, 1053, 574, 315),
    (113, 222, 333, 10, 28, 3044459, 774, 1092, 512, 348),
    (114, 148, 260, 0, 2, 3053700, 0, 0, 0, 0),
    (115, 147, 260, 0, 2, 3055550, 62, 100, 40, 26),
    (116, 144, 258, 0, 2, 3046094, 11, 18, 8, 4),
    (117, 142, 257, 10, 134, 3105491, 5, 9, 4, 2),
    (118, 140, 256, 10, 134, 3103647, 49, 74, 36, 20),
    (118, 232, 348, 10, 29, 3005574, 2496, 3223, 1183, 805),
    (119, 139, 256, 10, 134, 3099255, 72, 117, 37, 24),
    (120, 138, 256, 10, 134, 3095771, 26, 46, 19, 11),
    (120, 236, 354, 10, 29, 3032173, 2583, 5303, 1340, 882),
    (121, 137, 256, 10, 131, 3101339, 56, 97, 41, 24),
    (122, 136, 256, 10, 131, 3100922, 3, 6, 2, 1),
    (125, 135, 258, 10, 131, 3086411, 3, 6, 2, 1),
    (127, 134, 259, 10, 130, 3096387, 10, 18, 7, 4),
    (128, 132, 258, 0, 112, 3009889, 89, 135, 64, 37),
    (128, 251, 377, 10, 29, 2566155, 5, 9, 1, 1),
    (129, 131, 258, 0, 112, 3016929, 41, 68, 30, 17),
    (129, 253, 380, 10, 29, 2565202, 0, 0, 0, 0),
    (129, 254, 381, 10, 28, 3045895, 4943, 10118, 2553, 1683),
    (129, 254, 381, 10, 28, 3045541, 4929, 7191, 3963, 2196),
    (129, 254, 381, 10, 28, 3044756, 5429, 7508, 3540, 2420),
    (131, 130, 259, 0, 112, 3012584, 7, 13, 5, 3),
    (133, 129, 260, 0, 112, 3001234, 8, 11, 6, 3),
    (136, 268, 402, 10, 26, 1984010, 85, 174, 51, 32),
    (138, 128, 264, 10, 124, 3085015, 71, 121, 48, 30),
    (140, 127, 265, 10, 123, 3087128, 20, 28, 10, 6),
    (141, 125, 264, 10, 121, 3101967, 17, 29, 12, 7),
    (144, 124, 266, 10, 120, 3079515, 85, 127, 62, 36),
    (144, 281, 423, 10, 29, 3045862, 10002, 14088, 4602, 3150),
    (144, 281, 423, 10, 29, 3046361, 8106, 11593, 6407, 3576),
    (144, 281, 423, 10, 29, 3045379, 8841, 12103, 5227, 3927),
    (144, 281, 423, 10, 29, 2607596, 0, 0, 0, 0),
    (145, 123, 266, 10, 119, 3079966, 6, 10, 4, 2),
    (147, 122, 267, 10, 118, 3075642, 34, 56, 24, 14),
    (152, 121, 271, 10, 117, 3104026, 68, 97, 49, 29),
    (153, 117, 268, 7, 110, 3082062, 86, 143, 62, 36),
    (155, 116, 269, 7, 110, 3067815, 8, 14, 4, 2),
    (158, 115, 271, 7, 107, 3083586, 14, 28, 10, 6),
    (168, 114, 280, 6, 105, 3075832, 68, 115, 35, 23),
    (176, 346, 520, 10, 29, 4036695, 26, 37, 12, 9),
    (176, 346, 520, 10, 29, 1987121, 11, 21, 5, 3),
    (176, 346, 520, 10, 29, 3020955, 13613, 27762, 7049, 4640),
    (176, 346, 520, 10, 29, 3027092, 13693, 19455, 10783, 6025),
    (176, 346, 520, 10, 29, 3019487, 14944, 20427, 9706, 6630),
    (184, 364, 546, 10, 29, 3011247, 14701, 30006, 7643, 5024),
    (184, 364, 546, 10, 29, 3026715, 14708, 20932, 11572, 6467),
    (184, 364, 546, 10, 29, 3015076, 16087, 22070, 10456, 7137),
    (184, 364, 546, 10, 29, 2702404, 0, 0, 0, 0),
)

POINTS = b"""
{Wp48S^xk9=GL@E0stWa761SMbT8$j<06{x{#^hV=mZ8Mq{!;ftJFrK$Mo^wq~vwd;HR^6u=EP1f#qR2iv9AHG5z3hc(3|Ohp8fbYwX&+5ko
^M#tU9J$_otsiYgp3???c*pb#pYls!;beTjA(0c3}lC};tktzOc)Q=9t2QjmiQ!f!bqflaHAx(LB4)I1crknLq$9pcrc2X%s{8Eb$Jyambxk
gmeL$-*TU4Qz;ixUMX>OgJs^De5uxH=%WM<7~m=ff$aetpi5V>NbO9n#S8~u~q`ul7!@WkH7t#C<m*nq&tbzCWzjiFG8Q8alOcu%79>a?GB^
36kX1#9~oE0G?ABOSThoD!V@vku))Y#5@7v%0WZtWfmi~l6E}2QRd=mW-6??a&CaYAIP2=KR^e@AADkD8PgB4jdy29+sm+#+bH1ix+IwA5Ot
eV)C{~2eI%5w?-Dw9%WxoOt4v%{*yZz5&RERiOXmo2Wc)iK+x9y1Sc1Eufb#+HoGaXLdw5kwfkX2`h_;_-@5q-oZ>$#fo+e*6=oOK&w>fN3(
s)<1D3gwiUFJRz%8s?W_r=eaW*xRmaTgA#fHy)+6--@dOLnGG8V+&>_TkqSmvNVlh!eGow9+P!|IXUz<3Xuh_==j4);E!CZ>ZSmOM0$s9DEj
F@R{l&t40DeXDmK?yLSbx-KHg;0jUsrm$X9I&6}n1Vv-VULr6)9#cl+CuJ#<dY)GFzbyRvU;At<(OW-zOa5{~buas#4^D3Rbl|2o|zQp3USF
0$QvZc>dQCiJ=LtaE?1WaIR|Uedjnka$!0#ZF*I?PpGx!`noX*#9l{xvs*?PR}d4X2c3<(Rk>Nl4>UIH3Bu{n?`eJzJTik`k#ykPjJ2AvR;F
{gF5H}CbxBdH27UAEFri3zbu<$w9)Qz8Xn4UXP$|9Ivr-P#;b%uN4~veE|!b>F=}b@79_4M7Yj0Bf7~tc8)r^ZCz`yJJk#LNXD0+3(ItCPOV
O9_XWNXEb$@HTCcFc6eK~WFZYnBD7P#TxLfVCdcG*ccuuOGhRQcPR1HKLhfWpN%;=l-Wb@6BG^j*UCR^D)UR|e7I0Y)1ju19Jfawm9MDaeU+
TCgDw1D{x(_tw2T>PAob)Xkei--TeGl<)}sjPb+67;b4L;BOtN^+PRwmADt^6#bXvEK$!jbaV5{KmPeds`v*Pcb(@NbQLYb3VR%RX`m_sCH8
T)@xB(#r!&ADd3o>FDAWRMvmbz7svs6n$BK@&Tk@9HdW)WDM}QAh*NQ`K@HfBklY#z`^o*5pC!5pl;49M27Hed&$>|p}LKKiA#u%t_*0ZYy1
t`Tmp(v^5k-;>~-H03~ChW_f-udLR3g)RJX#v=yjGwJxB2kWV<-dB=Fr+NdSad{);SyBOP5~U#6PCT6d#b@uBbRY?Wrpc6h#va(E90(T#c=6
JI2iKUk5$XS1M@=2HUdnh{O1I0m!~+#`nwzO)@M()>u0`ai1ZCq%Mmj9S!kwJ1YP_AXwe&Yb5y9q8TBB8p#OtjS5!8DW!CD*jfc~VOb1q1@O
eaRp)g-=NLwb%1Ou5X1h-X4k36N%+iNQ5!oSF*?NfDZ8+6%llc~jb<5|aUv&%>L^8VosYzt`t9vVWNp2jH4)dZwkt3$1K#qZcDv<5RLli=pQ
+++Q6X6)SDLOoSjsTT@kO#)3f0&&!$t=aq(t;2iX&eg5-$HuL=1E6x5{b}n!#tzid*rk~AffE;+XnT6a3T@rzT)yK9Aipslg>a@qH%=@4MBt
2SB($bcJcD}zKh7ZQ!%|zV9iJ3(6s?^E2m4RPVo5Q>*+JX(1Z!a|mGhVNuC#Khshme$kw~6i57Zoo)`P}Lr*-rc3f8{{z^%2YRzzo%WZ_lYB
J{a_xC`XAJENC^m9_#<)Bz+Q;Iu(0u@kEv`Q>4@Ka8IQih)hpfGBe)C4S#a?MWWv!Fx?JJ!7DqK4+ea28?+z(d-yrvOJf($lEbhG@6MDe3#S
}MZjgQ;lUhx=eVd=TuJJZhDHQ;SC8O4+K=mGE!&V!Yc>~0H(KjchdkZZcV#<*m1eeP-ePH;XJxigANWfXPqduIzev~&)-z><{J9NQiUswD44
_F1xw<1(uwRy(5j4Q<IP=FrnS{R<vxy2=Y;GtW*Y(u~k_b<&Mo^mY^$3=<+fKy@Lt4x<G7&MTo<KmoHC}Ct-;yUE@h+=&^91;g-;og1aop6n
4zZ^2<-cM3T}L&~{{SzvF#_({pYpm{+C|V&<!A4}fO=E<N<Ae*zL(K=(l|=OH5KVUht;PG7S|vi#4fZ)lSC@?6_b^>UP5fjqy)=onsr6K8Zx
2a)|A?%J~vu=!8|(TWbCl`(yhezb_9ii+(BY`Ef|{Mgj=PsKqoR|_z9cIVFU;R1HbQd|Jec?*J<l_tw)c!GwxGxT)=H`mG1x|ZM6DMYXB3vn
;sBczt@L?Y;}{HzN=frDA%m#<ZvC}W{s?_m%v!?kMFH_n8t{HKNA|q&^0VWWVt@NXVHLJ{8*MWo1z;%C`w9HHZqhGe%&EW@9w;8ak@G<*1T)
lpZj}7DPh)w|3r!T)d`cOBAE4>G6PTdxf#QfxPhJ#E;Qi!h4{tJtme9Z0jpDE`IsIhNxiNPS4dB!Nz7f^1EXyWVyDM7I#KxP3U<@ZG0&D8=S
xkT*)stbp@fcSVg7@@ryPoh=;(JVQz2b87Kuk$jsZy+Q5#a9@;#xMfkEni19QP7cd+Eb*u_#|nG#q3j@>L(zz^`%$xr762)N9HS4qwa+}DO@
<=mn7rIQ|``?s-3#|K-jt205I2sF)<n2dwkz8>{3R|j-DzRYUf+NC}yLX_Z`&d=*jCy?CIha$sJK>Ex~C!#_533<zdNW+e@jmi}`ORrjjMlC
{TJ5o>0(WC&pWPXd@OR|ezi<DkBUMRns^j}<SG*uknYQ#)ss|T}z7Y+CqcX0#cS;EmhvUkh#*24Tf{^iMvCSka`a^*pO!!}LiYB_kXx(5u8h
PTn*vzY`r>_kt(5~SJUiRs10EZWdE1^0pL5okA)!gb-Fe7)eY^2srMt)5vL{wn@dSpEEaSXF*Vmq9u!2yw&twiVpS&C04$NqphQm|_=Bx>%S
+4v@eeY}@^3hxN@w*4+ErRxPfa!f~Q3j6Q3?k3CZzu(&y3XSrHS&o4xjP=JE<y9pZViQ8J_1V&;pYSXjHAG!H?twyGy5c63Nq<KRo&^4Ny+W
cIj&Z9|qjtd=_hXfsSvN+eo$dEaIn&WFcAwJR_3Ns0G&mD{_V#(lXu{}Q;K8pkM0oT90RLIAidivs_-!oaLz$QWRdFAcp%$z1UAyvtiIq4do
&i9<+T$({HZ7s#4ZKCk%<8ULK;hwNs@qm##2z?pXB7&-@Zrw<#6_Bej4^IBf>UN4HYqgqTrIuWKj$f|V0vh5auuZb<Mfy)9afQI%AYzSa9~>
h#Ll!MxINy(A6q|9<lpnO4s$}0fWwU{*-eQV%<J;#)%GkFY_j}?Z8#@gRq+3Jhh}Q=Uvba^xa*XxV$OMk>&hYm{EoYVV=sQ<b#x7V+J*Q<d-
D2a>p_m}aSLGTueP}wT%23N9rv0GI>&$R2+f?>ZQ8Xt<K1L$SK`0r6XJYlG`bJQyJ_6Fzs%Eq>RXEB^I(jWGMgu76KcaZzTwr@4J#J^31aWN
>|0F6Hr$5HGeg&#91u(DSOxQzI{rF8~M(dw>j_cnGd)}pfD6;UCF?z%F{s*TL$2Ph<mAwkCCghkMl#hQ$6jopsA-j4o7uh!Eq+ppVe4}x<6o
$M`$fc=bZCh&ss$N@?FaN?pA#S@3l(Ks8b~Xv?&82SJIE$=h2xNTCs$X?6)2?<rpI1k#jveb#Xrn^o)?cNlv%lf%`ipi`PzDoqq~BQjm9GKo
D}VS>szh$F&mnCb=q-T}D(EigwO1Y2=dfL10X7l;D7-gYzhw^8+l5G>rBOGJcX_Ic{<_yYMJ8GtzoZjI5*y&Q@-Wpm$EX%gK3--@Q^GW4(RH
cCgP!~VNsz733EajMmZS{TF~;SVw8h)1el)$`jjiw=n_=kN%Hye#(7Vvx!EM}w<2<$#TEJay7w9B{W5f4z0+E~5Y|l6eF{s=WL;e9nr|gUSC
ao3`?Si)M1P-y)ifL)SgOvPE6&g>c#bX3lc{UPmiX=@VA=8Mf^_>2yhn)JNiNUJ)sqtV*hcG0`K9z3#pg9%{a~B>AXK>#B^6y?ul!0=4K@9%
~p&MbQ_tN)n5h5Bnh<LWzcWU=ehbGxpKZSKRl*R;2U|_qlH-=?yi)H2g(LIDtaQzDHvf9HVB$z^ZIiIP80qT%Mn!Zy-39}dx`@%9U(-YI1E>
!2k`ADygxwuQdrW*NUdaX1c#*%tQ(UdzpsRG-9enjCrH1RfVm;t#CTK<*%Io?P2RE|c?j)J(RPpVgfr>Wq+D}a}4BamCgj0}UR(^uwgp?c3;
wUDp$N>OIMO`>P4e7fpm&sG{@b^%}VP^qU9`vt^MO7jTr8o=;%99@d2mS|{yaJ8RqVXeXszoA5>r0+9J4H?}XGTX>`u^K2loA1;8z#YEUeyn
)u8lb5(w}|G53i1e9;TX`kh+zM}#@_;$z%gy<*`ebSj}$B4ah){8p8B-H*@TpQPTMuil2*bRy3n4|>;dYv+Nvyn0*DM<xo`S-#4|kXdyoOmf
I8g;i$k*!gGI|pMJ}}+A^)k45i-IUHDuUgoy0!&hPf`h^+6s4k#C~wq+#h?+`?V!5K%NyEVdV->s({;N)n>H>4`8%L9-!Y4G?!IC!UD=u0=|
IZIaz1Q_33*dLnNrekh^n-%@fFL3<KYs}5#CNuuatF<bk0EGg+sMH27hpZ!MgCc^Q?b_U@@;-`d=N${aBU!ZzBZk86Neqji|<2hefFXFTX*0
baHxV`=vSROA(;bp#E#Xug2fR()S=z9u{6@7Xm^P)r0ieCbS5B5<>C|c#PqVnpMwho~kf`cneWfh_Bv2_w3VPEQ{z#<Gq#Z3C{bvNC^$_*(H
?@1AQsUr!DXpI4%%93;yY(Gbjb)lyrDRRS$c>D<#8Z^!&55B(tR%`>T*ci>^;0=#-&hw<IE2wWA@tVsnH`cNZA`W@c+MX?tC7w>CMG7&`HYu
$~@Ogu>up6aur$D0X#dFXM_@menGckM*3q3E~hfspYS`SU^>gGGk;1PI1cnGHY1jlgxKucbb+}lv!#0d;hgu)F_gTInp<sr<umVe3GMI(bg=
^>dqm)zr|3OQ1A{=$0@$+1R3uxoBbh4=@IZ1UzXHa93(fGCjtT?2+N>cvvU(FLe@<8}Wi)%O&aGoWpvUY7{I?q}O8Na##d9}@xb4Ty>SLUxf
Sa#zNU?kg0m4V|TEP6)~aroSe7ssX(}%Pn)W9a8v+&HoP=iFRieYv`;VcYzy!BWmz&9@CYx&zhlCkc@hHd66E~xq+u6=_yK#q)#l2mQ;<7wP
a6nRU~6Vr7mJCkkg5bIo*;&-!&h)6Dr3)XXcfNok+teJ%|l^A=uJ#%AQ5tK8vVV0G3jREi81$6hnQF#Hy?;^}Br4$dxHtt$BU{AN~seAvypV
?Jzz}nec+=-ruA_)4K$sB}s-iU8H3Ndb;hojb+&{=H_yj(Z)Cz^?*P}G<|8<wEt`-SzT{Uxd<F5AvEkGdlcLt7wsUIp_K4Jg7UZb6)JfR*w9
NzyQ)V&2BH|v1hT<hs_)9&qbvq<D=%j{-(bzh-08+MKs4BR-amPHCFK7<w2a~QtHSeI$5YH@$log*5~`d@tw#T&+Mn-0!F`JhE_0UOBUL<IJ
3V448I{-wFOqy~+^ACT8k6fQltiRjB7Go<x?r|%dIAaJ_)HD}wpZO`K-??%sp5=G^AI0>ao}dm`?1%8k60O<g1SklLU1kKm|9&sPJmzY6SCH
}V)R%^n-f9(2hL={ZCh>x54|t;nT*5}!yMd>vr&l;r;bZ0LStnj48mxXEuD)ui(}c)QwAXy26lVbqK4xA#8!<;=E|xT!Dq3}i6G84?@G``JN
m?MZ|h1VGNl+qV?h92C1;hGXTm@D0sg1)B}X%)acuZ*@XSE%FB$Q?0&uCW_(Ueb@Hi6ezqCis;2LWV83;>d_NOVXCHtPoKmHqHd6Amx;i`uR
O+Gg6q6Q?i=50lr%FG2r2_L-v46Z6~%Fx$(x|$!Qz@<_~@zwwjtZ_qG%js>R2>OdDi8?mr6<e_24%Tvur$Jv24;;uERlARN5^oUlGnxP4X5(
ln^Mtp>;Vj_R`{<I!yT0WK3~qUClYm4kx^zLfhL^#eU#hM)F?{+mKg!e+Kzd&5^`4`AwbYA>an>B$EPnk*f{MV%o%pcU9$5Gafn}|hOSdOu6
6FiPe4notD^dIq+&o;kUMOJ9&dY8-=Gv^YyxiJ0;P|UMr9;(^KX}(VNo|xlJw2|l2CpC8<>NY50z2y9=@NT(uE|huBHlA5sNQPs$oq1Bc5WZ
0IS@k_z;aZ<oGegLhA54Meszp&RZBpJ1;bJaX*pJi>7YOrT9~tBrCw5uDs~(Uk8~T#5Y)5bd0}vS5E_QcBe0erF_m>t!o`wrL{lZ4!|IQ1av
`WL7^;Od8AQSq+i|AnZQcdc5gj+kNPV!$VUlhPujTXppLPtvGm}V+DZgdEI?5O9S^;}0PF5odwVWEr6Mq<`v*_Ve8S1fFG@*2Y_0dze_ph@P
?w9k%GG6}_67leQTonda=v9+iKMg;fX^H!#q@l6)2YvT;p@r=KU}U*RrO2578mK1{z4nB8MLuh9`yu2aPPDwwnLx$_W%7ci`U%gbF&{b_fgV
?VB{-->l8`uw+NtzGBuF*(RM72}KA{&L&Xo;vt@FjtT5DbX?yaV|OV4w-uuEO;3lt_^2bgH6)}Jl!MUwx%3(_d{@%nq8J-v5E@@S3n)W|Ny{
R|?9Z|?!>YPe9=ROlg-zbkV%c>uyTG}mw!E{7!1!H%Lih6?Q0PN2ZKE5hbW93WBJa_pv=^yotVdgtHvY+}cN!wa0cd=7sZk%?nX%!&x4dnYb
yG5JQ+!uNVWbZgEy9uEo`N%LL8y1K_dL;MH#>Ae{VAh!<)UF&<iHX)-uM#6|Q)uUrd(Xm3|g^oGyVqF|qGsl}3M309M#!e%gdt+(d@|PRZvh
yTlxhzv0BQh1eFg2fs(w$`|TXa5qC<64u|7}Tb7rSKt{h6zZI$6;-W69q+A_Pk2%ZSaPXze08&tTuSSDrn6bn+mRZM~$s-{^giJbsn8iSrj#
Nq4HP?z!p}LOvB-7Sz_ALy`Jz(}kQ$+qcw>6Y}~n&%*ai7jp0DpKR%bIT0R0?p}L5EVfM5DaWSbfjq?CQZxpDCjU`durLa<1JX|IhcF78@?f
$3?;8Bw&tu7WugA_XN!oQxHl^vIM#Vi8Z#6LXe)fff4#$X=4;S`YW|%5upXJc>-Ho1u$oj=#jMkl+MuM8xE9c%$Qk4^`i;Kca>|%{TOcASbZ
y4;3P9DE`Rgw?Yn=0Be`_IE5w4v1|Qul+8g|FHs$4lx&c$JuVrt$6{TG_2Ei8qbv1~RT1smc9BmwZ~wo*ot!f_=y}ojb=!h2(s$#rX8p^3I>
;5|ax2SEiBJ)ZKm{n2{rw>wj&LCC--Y*N80->NCMyEtfteAnR)IAh{wsrVsC@a1Jy81-0txTy8-snH&tbxY+KqCP+D4yz+@7oLRgDPS(#<ap
W<9Z8p6K@HyG6={4)a%KH;3uFCok$0*qPL!csLO%DN%nxy>7`QLcD2DN~y9}A27{tRSR>+G8#%r!IzJi`^AwkOYQB2U;M?-o_Rl2S=b0s{<p
QndU2ZJY-A^q*BF#Ry0vdiSR7IvTLn_{GXEu{yKO!9OKa*8(A$_nI>v&$K5<c66dS^Y_tF-*$JE<M7dL`LlJ49?f5_T+{K-v;`j|y;HLH<4B
rsbhB4oVta<oF~H4AR3a7g&0x>CJcZ?Pnz^)~)Q`-0V7Pqd!3}Vef(^(8f?O&?c+z>68?1&|kR=XlQ=>gZ69-^pO02_p`AA7jQXv@Jp&Lpgm
aL)w*e*x9SYn@m%^I!cnfCCd<P}EpX0_g0jpX3{plm~Px)jXzH2=m+H9l}S@R+#zb0$QN_2i&LdPH=a5LK3=r?ou;CUOB73?0|>x2aWmVC_7
OQHvFV4&_d2Qa<COueX+qhX11$mjYjgXee>un?oW^9TQ`4wbNid&BYYdmEq<Cs=B)1cG9LD3^*;VXd~7LHiokJI6tNyYl?#B8n3-sGg;jz?$
}Ljj`Xgc0i}kUA38<L0hoGy%XRbe?H9CTBn2JTK18ZCl%*MrvHi9I^d!NGBfCRmd->-YrX8*<*TakN68{6@YUy`lIzXF$f^-}!?<N$ODprQP
w7PnVBJtu;<u)GG&2V*;L;{c3n0gBbx9N@zJm_JCcb)L~4wMc<@G5+p&*Oj907sgOAqjBs!$*R5W!;6X>2h$xwre^4NV2D#BB~UJ4qG}VHvI
(2$*J`08OKIrP9^0f%j!*vZwNpBxytx5!T{+G&T?Jg#MGFk;Y>$W5}WL5zH(x^GIzeOB9eJ0WX)a<PV)?2T03pG4XoqvXzaU>NuVRO+Lx2Dq
TVTMNC{F9cxbW4<&euY*xi=zZX?uW(p)-!#;B%u1628m!Y=UC=mdW7WNjR9a>35Z-x-L#wuS&pH~ez?#L0n8Iv~Ovy-&Kd0B9CHN+`F@Pqb7
=ltF3OXUdcXY)2x#5#wRE;meM_Q|&IyX91usv1mxixha&3e02qQhjiVTkt<4G)0evF&<47@kHMWn+SZ9nq;g3)kq6cg@uc+20^$jikRMz|(t
O4LNvTmIA`h5%nd`wS%518)e!1M_yetE!)Bb);d*JRbE9hQ*oIJgHy<#SpYT*ltX7)-iCQ@JR@ERhnBf5<W+>~|Fb&9l$d!A6u8~Wac{FBk&
+qv9ahI$*(4g#Bs_%L4AGG#EjDW5{gwtkK4yZU-LbEDtF0`&x^1GD(drxSd>Ru0aGbM`GXV|p!Vm!k~~;sBof0-VTPv%+8SnMu(t6%B%%ONz
G<G8qNm6c+H`wjU%SaI;{{V!^TEA{Ndwvt1)$iiblS=>)a+y<o4kL6{I`j=PlcQwTqqN1p98!tVNBfbwm9>Ktyo?6GTjGmy3`1YXVR;16M{A
httSkCJMPdAq{keuc&*+z@ZNsy=P6{%-Q?CSM=2;vj;#H4%D+4?23r4K1IP3&=riQaVV{Gasd6U<HHUBD*q;cVJu!n@INqs!U5VlZA5KJ>73
VVQyl0T4OKtSRtH+LKGV!$!n8WwV7hgNPcVsZ-<(j3xmHKG^r&bc+1#kE0_4imN=}h>+VJqu@Au-%<cNfHxeydQA-EbOfS$q(fA=7w4>Jlad
Tnt)%8(mMu2bfoy9q#f_p#|6v(d-K=nZG`>L-9eb{|(y#>AIFxKlZHVee7%+FO*!_XXKu1yO~j=_vQAc;Ls;fdk2)O*DcQ=U7JLmf$FewgBq
v>d^K-=uORmZ!!8ZzgVEEdNyS3wQnx<WSBhF{90%o>oJGlM8|?(8zg3PmMKSR#fOQ-n`D++=H|7vm}S8hJvuD87wAKKSPBHIqVA;Y@+Brd;L
QwvoQX_3$S`I9$7?Y@p&jM(D`iP*ssu%N8t>Z0P1^Q>(;W`V$N}7d1;%_@DVs04+f_%O;#rJ?XS%W`Ayk2!Rv8Psf6})wkr0R{9`o$HPZ2vV
t;}Sw!*?{jlYoNw5V#kCE%UtIm$DU5~{QtleuzIoRKAgXYJn914Hj0))>M^gGun0JP%>6AP+aY3?jRjV1q{sHD^qOxD^4rW${(@DhGtg)Q@0
>BVd8ESdDP1F8S%MSf`5+PqM=={0|H%*zv8GjKz&$rIVUT&uci-J9VT$1d^Fuhtn5B+<?po-5-IyTB0#Ycw0{MHL@mTnUUVC%x{B6vlgOy)z
}+@)hqjiO;^WS_aDwK`MhQmKKs3h1t#l<3lLu$GWWA^1=_KV6aRg1L?-xnaM7)OkY<<)t;}Q!c9^GK`4-_{&9<?&lWik27YdaFDz%J@WPPXT
PZmDf1}0h8)rMO!lcNI9sJ**%2gWLQSKB7#t9ZdvbXx9IL=mbi-uc{Fe9_2gtW~r`hCDtYIO2j!9Fi3pxxuj?8-h3y65VJ_v_qxYn1KA`8@w
c4fCdx*3Gy@?pO3K9(<B};P@GVJKczSwe~j{xt^4;o3u|LE*Rb~EVGot=awWR`a>f#L5u}qy^}usFYHG3wEgA2@NafVGw7z5vRL%JFlN<B@y
Xjh@^|PiTv_+xFZlYu-wWkN^6r#|pV-Khx6C6@?VC^zv(VVDC%9}|S;ID%ZQ!o1){=iNChqNgWxcjjh{nCSACOB`Ldfr3+Yi^4)=j?eWn^)-
!{D3IKY)0=<{4#jNfzcgv!KIVuMW#$V=0HX;hkt!`B?))~Z+ARKj`_}w0{>Ad9xL6Wo*R^Gc`i{;Jv4d<O?}$2Y42$*d%%4!h&>Rl2gLl9j$
yAfuwAsX!u1#?q2YFhd;#E^Gh`ZMS7MvK9W9lKYs|HoqtKs2p;WSc#59=={GTzmk`kfddh1@;S39~Hurug22y&+X1C=EuUM!@Y#(j2M1<^4G
><9Z|w??w>3c$qaUQqfskewj&9^g0DFxh1Rde-e<AgBFvr!AuAslVvAlolE2*+v-%Bi->hY=)Ypys@S%`Nn8pqbj_5kmVN8eU6a#>EymKWra
U?#c4?^9fKc`q>-*PL;)taF7rvU;ARFtL5?$G3xa=P#&BV=q1AnVDSl1W!0ckuxl@JP0Yn{0aa@a_deF&-(15%G+x-w^m0Go_CW*rPbQdHgU
cjgG_?=teT)BvB_nA<B^kA7;hs>n<zQIbncq5Y4KSWJ9#N=ap8La2H)!jsmS6S^#&7tfSjzzsmk77ta79!7uy?}u5*D$_3w*5UusMB=+A8k@
QaZ8jPmt9#Uw3eTH+c7u}F`mWMGXY&E@@#r@!WMP5D5u5$*pZ#YBEj8o{OHuA+j(vK@D!AS{YWGDa!6oQ+B8pXDLJQ9J1(aXIZDFmqBG5RyQ
;?>Yp&_=v555J({cs|;rh9E=W4`5#*N~&7+RL)ed8L6&g$0$dIuD%hz*v?Vy*T;XV4HGb4(i(E+Ltw8hew1GidUxsOaSd89Jcw68IlDL~1;e
o3rlEqMaHkbJI>5Pj~;pN=l~9mh4j}swK@oxf^6*gUL^DI64{6i=bWrN3*pEkch2slj<Qc?)6!w>1%b?i~yO1y(8Nayk}bV00&)4kNfb@8VZ
k~S?#yTSY>X1<FGjz@RP=o8ou`KLt=T(&D%{Wy5Kb%e5bw%96Y6F!r(fhe*~LBgFHkTn)FGaVBmRN>95M((mXnSuiJmX<;3%hbf*R06HjG(e
B1cB&%V&F)HJ};!&kpOYLt9%M2Tpo<C80II$@Q65&x`6TxGud5QcJg|0J9^GU=qajf6^#3k9UpE0%RCuh=TdRUP$`clX+R?r299@#QFZC>)#
lXys+xmOulDLVt8+4bJx-usxS9j>GcGCFlL8lm7OJvT0i0@QAJ2webUARDT6@3VGH|?8ik^V<s~6JX1YDFcg2nI$e{2{Uz5uE~RQuf3XJD)|
`s8@RCaf%j_+Q=ueKH(F}9T#4ejAA3wZr1la&1Jy#EcZDRcakD=P1Ln8MdzS{%}*<oCk<<uPFMye2DIMS5U%Oo@w{u(1Hv@ebY{ZAo|vY7g5
`vMgTf(PW)>j;nmI$Qa#CF}Aj%${@^8lk<2S_N7>lDFwrEo%BE?o}Azenx{k3>?<Qot#@p(F8?<{kd@8u`<AR)C=Kdi=LbMS@c~&A;%!zJ%h
bfphKYwhp%<QBog~Qm%5k5+&(polkC~qac466J!HRrNf|C^yZ&7N77<$mDP#YJ=nnX$pn$-7(z+GG66S9jL|tMMiJAuEM326J${H-#bc5}wJ
+Con&T{4JFENLKs%L(sQK~`o4FLhc3b$|@Gt=@9`rFoCdZ0{g<%yD!iB2M)s9-KpSarkgQNYBHr{<<)bRu~f(sjr+7_P;}f&xy%;v>p<bZ5y
B%2-2b3F3xySy_G?O5Jmxpg>CoQ_;?+`U87J<5`g<BAJn`VN$MAR>Y)!flC=|IX5C-+|?@8Um3!QiGks|THu}$xWmnLj8!H+hR`-WI%jt>iD
nC?Edyw4r)%sF!%S1+FqDNgWwgl%OE;V4rV-LdLh{MFPu5SKi0z#Hol2R7(N#^s?{Y{Ay{F0eNtVk~K{w8yfKHRGydY4Jo^D9tbM4?87FI)O
nl7pkoZiD-L2@!c;W6dnO!3A&zYZw6M3#t(P<1`fR;tbPp6jw<GM@3fIoBYVH{ILU-x!FED%TQzSdSb%ib1_4oI7(eCxKk+3&G|p=agmpsls
(PyzEk)Wq|=|m)-@3Er`f`V}9!xz}fO9-Gn8D41dr%LD;inQ?$vcd&YB~{BK-@m^Eu&lpl8O{09-WWIuz4t#Y*egWyC$J>^iVw2BRL-bTF^!
!$MNJv@83Nh^!li=Y3BFK%uPcEQW@Ti^U?R-^TOZ5oY@91W;=^)03?%OIpWs!&Q~w>Q3!xx#dBW(CX+a^M+ZazgnA*enb2V%2Bd{482XqqX}
sh898lhR#?u$R-LSTZpCWg2J5hWl^)aCZ_eN1S?naLsWii3qEIFsvtY+;Wb+3^)Yq;U0aFXLaxR15eD(sOG%{LUUkdBl)Wn3L2vQ$8=Ut>>D
Ww`*|(*gp+aYVZUD#%D{?*_GHt&8uMzl6>f&B;uZIXf2(l7)`TII*!Uy*_2)8&DUozJEWg$UO|1a`3!>7?_@zy_&)0#`usc2Qn?%WGpsP-N;
YN4yujT{79l4p!2qv?WXkKgv9G838nm+6F~@tQ24iefhe`PY|~i_X2DYfNHhl2_DKu(5BlNTY*yCAuVZ@xr-QM#g^i3?va*Fd?>^jjuj4*i%
US6in*71DmSnZ7Tolaku;*!Epi@C@C^bj{HoJtc##8BAmk|#eau4{4CuoAsQbAvbO?%&FUA(azgp>?vHODMfj93BCGygZwh3~9KAE>wCMaBa
+AFp(;XqVJ7I8<V0HIF0l?j2tVj9mAE~Stfs<Q6c}tWGbl#1{5fEy4$lZ|U`COPFI$R%#0<-q}gxF0;<AtQxieM$>cQ|}EGPGo^V|$(PlG^_
EC+O2MMCL{vz#u<J?m)HL@8U$?=*zgJp@vn(GNJNDKOqJULjQ{*vc_XUvTzq~eJ@0a+B6Q!6^hm<*>QC05~lLuuijO>EIXe{3L18s*>(w|A0
nd{jo6isrBz=jLU-gro*I0~sr+hH@kF~X1TvSCN(UdHk#97B?-d}rg{9@r*SfuAr(t7me|sN!k>CiT6Ofz<<6>VUPh^^tb7&TQym-zsSR}S8
D~V49+(JRgTW5U>oQ`QA0HC(`XWo^_q1@l5O2jAdk}aq>+HoyS>SCsxBO(@3G4l{srvAS3)Bu_ACa%1Ytmx{f{j37w1HTTQyY>fGDMU}^Yvn
IX)ED+~kcU|SeeUsT%WM+ei*D;AY1LR@3VU*-cL+Zq);eTa7B}KjSO*{lEzZpb(e1MmB~<YQ-QGWIh<5?_->>1Y)+NU_fdde2A{<q|@#88w@
z4)h_hRC6OE-o^^4H*toHSdQz+2}6n+GVpNCQxu6|C-Lt0=FKE6|)|6@E$eDL-h@R(zy&$oa<U-wmVdFUCAE7`NJw+Nnelm&Co|m!d>va_%y
8K5LJL|Gbg}<!T=KgC`<zRxHLhz^#6f`4u`D9grw^FzzFzlJLX$APoufCCApjah88eIw%_ljdB4BD^j&>HaHaf#Q5roVWaY=87QygSqTO)fE
++!2lj8mtRl(ip&8Y&4bsw?GegmEUQ++$%6txc%x6T#!IT^W4+ZLI7}dtlA!2$OM=+i(Sd9<5$4;4TFy+hlM0p@LTIa`7&etrnGJ7kQNPC(w
gX!F(b!WZVWOM2}XHShw(?EJPKmjbZUQ=QVsaIWFh1yB;yg;IBKBWyfJ8f5KL9y5XkPVrHT$e?ta`a?b&$AQ%-;VC8ocHH|c|u9epmj%7a-J
so@e(@rk!eNlnMi|7|HMYG2bQ2j_`yZKpRIx)`yt|n37!MXtoCE~tx&CucMm*|`Z8OJZ&!8Dh*n4PK0omS;QZhmaKw@qmDEI{@rNZNoNM<e7
>T0yez6V_x(Jzqe0-%Ebt!Ips(=`M<<5hhSt@(91SRcPVr7(1SJbfKyJ~_CmZQ(HntiAqePU&iA-x0GzhNdp5Ka<Qn@$nicA>Iwg&JRy+RL2
3Mi@y_N}V#QtVp%zHb}Jo)*KAxYbv8DWuP=~JAjVZK$wnca0(;yz2{G@E6O_ADx9yspA!sraK>t#JW5Hd!t{#JA}ETH5w0<vn&I3shILU_Zv
hy#lV1Y8aKi%VCxBaVSlr|>AFJe5&UevoXEw6C#6sryidB7%AEV>*EL)i_y0fOl&+Yyb<2)3glg4~C@8u$6(WCZOoRkrpqP&cfa(b8c$9RtY
Mm`zoHn|qt|40QmIWuuQfDu=kHGQmIMvMIIap{}bogSJd;@RZKkz~_8d+V1m2tmKgwp?pkeuvxHh|10lng&<aapXOR|82aomd`n~I&Cknaqk
+>WKI+Svo-_fsNWFp$2eGjk<pAvwjA2cy`XQfd|Y1su+(6i`}bmj+6v%OOOUdNQea~DFAq#s6)2oO>!x>(k-7gTF{h}!7cmobV3C%fgU4#(q
7f~bWUG?&nle=cA(n|Y5R%*+G5=ii=bb}e&fbKz-wXdUm<S_z^nYR1{UP9BX(jmK)T@O#jqX=zhxCh+*Xx6bB(p!i8abitbtSf$U(<ms_h#s
^?!|YZAaldcbzqoMLR=?rVyEPY)tX`@q6)N%qvzi@Yall}I&HWG6@sbdMlv4Ho899DG{$zNRm3)Wcp>EWIF_am>@4KUM1Yhn{`3Bp$z(OmYk
s4h?MiZ}Hp$ZEx|69sr`p-an!ArbQ<)H^b5-kyi|9E#_PIB$skGqqFW6k|02L)K1Hy~P3jiNG3og~AN0E^kW7&YQ)?P)o2@@FEn)q57Vr{^2
$*9i?+g_ee(KseVaG5yhzcpIC1+bFUu)3ZsH~T{ne*OxZygHFPaI$YuGehHeAk_UCmQ;l_!TYrrm*|mT2TPi(!O;9JS$-25>{2Um7JP=oJ2u
w3LvMn@&#{S0xQZ~T{~)%*UM5B~K(vqM(i5@Ji7tbcWAVyj4z2r;w_+ZJ6JL$yqA3<;X%|zs2Sm6APm@hA7+OL>&^6aI@D_P#<yRj0%iM^QY
UN&=m^pp|7uXsG@xOybUbz6RJc}2OJVSZ?Cj2+V`1xtrp2K$x|I|TmQ^WbDrib~5&I3PQ0A{}D>ASa^G_&=fi8G(ZW?!Htxy1>I{1XEQ*6>I
-T&^l}P=UhEbm1gq+kid9!p55TZEDU+gWzA!T#2;p_d}(<3r#>zx6<YFssHBAoi!Zqt}yarauHSDsCsBJ9D#39GZDJ~!5`nMHp<zPit{d{xM
p3KJu_%ojw9amO4`KDR-0Mv2rn+MZm6`mpNo((=D`KmewfyPDfdaZ`d-G7BHa&^6DH^Av3Wos)sC+T8gTeupx_HAYVo9M5|$qMa1M&jml^bs
jesb2mV5>QP{EWWh$#?&&3bPcx!O-9-+{tvc7=>@uerd9wchyqGc~8iUrn)#znCKLvhD@Q*?N&^)@iL`cwZOnwn2uSf>^Y!5=O=~YDBw18$^
)LiOk2S4nx;1YJ5N@DXH4x7RFdQdC}kVd00O`+qC~-=LTuo!qcWX7rs!^*8T!|s{%;8X*E3C(~eo~G3BViPg3O9kd`9EY5XD2gMOQ?!U@`kS
fG<5E@J6p$g>(IXn@-1u-d|k+>l|RZ5oDU;YwghTG`k1vcMdcV1mV22LARLk5RLXBR9HkZa&_?mIF<4OSt<lrRGrJLzqhV9M>QHxk@Dd4>pv
8@<2~PQTo|6q3?`Q_j>I(QL@GMUBm=%y;j>x5#vfvG>}PXQ*!nxOi^n%#G)*~moRW;I4Ig)r8!l`g&j0|4D@^6oD=wriJyT0)P_^dS9Unm?0
OhA=0<f&`ksgg2h~-UzF(cB`aW!gg@OG33Fv|(&f};>as0p&Q%$UL5Aq$3x8sKJ&BbTD4jW1N$!-o}+*71s`5cm)U#RB*P5L324?_%45qO>n
mI-q$`s`91KV@zN*=91$-AN%srMg846=Na;nAZrQ8cfB%_JJ#n<3Rba(&&eA<d&(FThd(~48{*G>`_0}rh%CGq1uXxA>C`cwPp)CDX2L3Jlm
Df6V9QS6qsC71{Qtcm~C1FYY4>DP&lul3&AV_`mWoqzM+=)x7oXNmQ!j*ZTt{c29|r5)=B7JGM~$_QDqfeIRoUq&6lKCd>EMDkDg*3zKw*@v
0wVW>cYZMbgEx@o@p&T+M1+%M`Wlskf7k#JHyhkG@Y8Zxk;l?I>+64*+Yc%gcnLdja6{SC>fqN$M4?`I*4+3d}2uYwu@$TmRiWz4+K$zQOG5
mbo`gzqzh3QH|_&CS3Jq4{c81k!zGt4>lMGjZ$OqiVZ_NUfO^iQ+}?&JRkzYqT5Na-zmz|vpxZys=|iENIxq1k7_`DbAQAut$8t2NO3lP6u|
$iTo=&)=VGn>JP)Q<{5&E!?k36}$73-S0Osu+gKf56UE1n#5?`cQw1xyQ1fxMLP87)6dE>2K~qjOIO%r8SaZc?7he!4ienf%hXPjk&_p^xs_
Tk}8<?{R=>omZH;d|`2py$lZNzYa42M}wIX;F)K8#`<$T`UqHw#tZ=cH?CQh7l1?wH^cud#><fU!DOH`&Jc1q6cxJ!=6Nx;#O#|bQ0&a&@G!
6+VV4OSKWTTk1df9=?n+)%n%qv4XB<jRsr*kmvRRQ`^WtzXw}y7O_;VxBm<<ZaHS2X;X0i*TCGKcxJtgm_qV{Cj-ij)NR1%r57OQRan?x<5X
FYPEGq31H3q^X~5_pbhOgJuoWy&5@#U9I3eP>bnecdDsStPpgN2z~5UE*wKSC!jrimPvtZ5LGoF^<WCFh1JH?SgPXyiA((kOj@cDY`H1ADLA
wg_g`CYn%~LKj4nlUAF@c4791re!(y4#=q?~l3?NtKdQKU0uqvyUzSEXC&`Sb+rC0ToqbXPr#U5ra;$iP$egBy_TGNm^&~;zl*ZM_>4P}lk|
g0ZrdL1OXzt#qr4IzX&7aQ`UE{KRDUPCj8j|AGHmW&-e5L33FW6s#w|9#vd)Fq>lK2ixwd%nK@grj)cwwYysA}p<WXW<T;Dh!sSED*IJLH7p
d5)>&IOlGZMUePX8&59)ruAWxTDu*xE{!u;&uj6>Fq4ObPDXyGNG3H&HoP(-2=;?SqGmD`y%Dcf7zf@cKs8;bsby$$1iML{PCRLO$kVa92H=
vs$2Ru}5TLh-ey4u~&fCOFo{gV-vTJmtuG5P1=G&tc>&XA=A(aLIe6JJlw>PQc*}+?^f=D^rRf-sCaJAutEHBMgW~Aj3@@9x=XI8!qZ345YH
JwBiM&_}Y_*(}(ry)XH>>u@3gZFKfGDag<Bmrpi=s4`o<Lg^xg{go2dHt9bkuKrUPz^L=-jb#PQd~R3XdmWHB8Ut{u0L$0MzKL)Q8$UdsOLV
HMhvxjM?Q27Fdh{e|3a6X6-x(T8hLFl<t~Y0r3uE}SOeqMBC?8Eo^!|wxoh|(gOX9m{cyBN1|R2`e1|1pZlEt3TXd{CT-eb`#uFYTgLpdQ;g
Bt3I?j9vH}bnxpDw$cE9(R}rse16W)4RIHy}=I2SlJh=5=t<V7A`{6X^&Cebl5olx~vV=L1`C#lY}Q)rQ|@K%FAEZ?Wh4{vp0%ewpNMU0+v6
_o*hH>}<@FP9o^66t4{L?Ei*1EuDwQ-$f2=Xy~?R-Pk`Sc?NC4(J2ETaB^i~bYhV2V)tc5Y8mFTU8EO`d6u+?0mIT0Ht850K^;TGV#AnWIW%
<2Z%19y^;}OS0L*i5s9m5qj_huVPCiQkN{%!JC2-=XRkZE}ikQeI9XX0c(aWH3b7+?Ho+A_4`!=A;aBwV|N<*B@K~AyO4I$2i5@Tc_NWR$xp
XG*TDWDCi?8m~F0YCz=WwSD*M+LH~m$<POMc=^r&dMSp=$&c$9;5b0ppgnsQ(vr;Up`ubx#<ygjI>hCIQZ|5+KbFd59whhm7VurS#+%=FSuA
@;@(75{@7plm$)KB<}lyzF%gBzAx(&LtKM5vY%ArFNKM_swX3Tt`Fp2Y`Yl}o4>E<RQ&_>M@Z&2bnw%azY<TbWWd2WM7~uqE*+MP8HrlT~Ff
pv-W+M=@7V-g8gO88y9M06dl{`|_?b^qprJWkk7x**GsaTVH$iXpo*Pf2$&wlg7b4!_<65j=9jaj*}d>r{p!EHZQ(tmxCgIKFJKw*%8kxf(P
pVj)#U$X%(KdPrSXD+xWqhWOoG7@S(t)I-yYAZ`+-zl;NF4nAx<`8pEAH;fy*!tVu)+HsW%1&)_&Y)z4F$rfn`_5#AfAwPpj<E6zOfLh^$j+
so5WD_`lu)I7hdJS9dfVM*0J0h+BOGmgq0+5T(78ZViK%M-rU>)a*|YIpU@Qb)NOi2H%tyZ5(SH9$l?xj&DE$cvKA=e?T`J`8U>l@y>cvdV)
iksYdwecWXG#e^1fsvD8dd$cUo2-b=E3qzk_C-mjc#0~)*C6!qqFUQ#%f_^Qgonal$ES4J-Iv|ciD<=_<r6ec)(`#MfIYPhscs#*=HLPmR3i
UQSZ%hOV_q!yF!|Uj6tUt5TPBT-2q^QB(Gtc{;gQbxQLl-{;%kZfA2nAi5Q2^rK8tgyyYDtSL1V1_Qcf93fgy<Dkhp$gzR+RtgMaNHL?{hsG
S0-9B=kd%-rSzsYbVlg6yQ90nReQ;Z7TfTyUEt27s_{V}rCLVAyDarjC(;u#w1IojBVtPYX|EQMP+~p`%U1V@9p(S^76`tw|zqjN-5N5<z{M
TA}12rWl#>b7L`03~2cBIw0z0p-OEHRmdmKs#^};usqyuQH^luF}iCZsG9r{Lhwe9Z81BhYh=nXH~tZ{1pNK1DydMDY>RkX4F+yt2S;Xrvtr
+ud9QVnxgsy%7vFc$l~%r?`FxCrhz!OGMIr}l;(1_AwJq*u_ts|Kbeiqar25I*@Pd=O*52u8ceKOa_q*f6yy1|HfBpbw#Bs9eCa^cgs56xxL
10^GWS4}&Ny5J@OjW98&0G73JX2hbW#Oz_OP=f->g^6tPov^M9UMc6Pr_X#6AaUPt-hgf9M0x9r;w(wO&jMrO6<@ftmJRp<pYw^dEd~g$Ow3
lyo{bDUNJpZa*$?PB?kku!>BJ;^6=(I)gvL;bd9rq8HC=GtoMe6eJvo=Zr|93xGIdW%&^NRWYcG_2%w;#S+5K=y7pD>!$+w`TWW??PNo9S4b
DB{#oW<p$z9Y*G*EF?ST`#%B*^p&OB8H56dX2eM;L+O>9^nPmHY1*q`w5M1NVB6Hz1gjSc|&QfMQ17Say&O3?&5VMtF_WXhadH9US2aLvxpT
Ay>8GzP9HeN94jOG#?}R@tt)up?2xvu1GmwcP!c#2Bb{d0*+frtQevfK7ak1!1sC2<~oZL?3g%XePyhJ(zD|u7MLD<^c}_Q9;3G+Qc<x6kwn
1%)VPMa_p84uWYC8Abo{(CcHMQc73P2#ACytj_Ro&?3LX2;oNCXO(Ym2ACL?Y-d;$9NUO`XeE6k65*Y5y1kXLBjq?NeeuiHP^G5rmkx9#sD@
Q`NPVQi}8oazPWrr9v#h|i-)a52XcNt#1Y>?Tez)7*KJ_QT&RhyFz#d)6aNnHY~EgT9esM(3+W@?Cy;uDGN}OiUMEKb&fxk(1@eF8Zet5)oi
&SN+eRn1|a5BfCK+cNwM)^~uo))jmL;6{jfmF=3zI^8UyaLGAFxRCeP7i7Y<wQ!5eH|MKv{{Q<1cM$~fuAb#$}=a~5DG4WkTf0>17ITx>QjG
<|0^(yekd9mGQ_u-l{SAJG(miK0l62so3^HJEFg7>SdczKSN#(8w=?mgxfvy6&soeOf^ya8+vogi8&?IE&HoTO8a)rqj$m628C&PnK*b+zG_
5)3_tG)S1>pA@o(RR%27qOt_|AJ~I?kg04x!^d0S<;uO(PRKf8a%6b6#P>eaED^tCS8j0jS;L&B1FNvYc&2Y-9v)J)o2AwZoc0>wP2r5;3Un
=FOt>IS6sCq(#_5Rj@XV^7^14nn<0D>;Wn0KDx?EAolaY=Yo_{a?DRJ27XSv6eVPnBkY_XvA6e{@|<c+?`8MI}qF7sGSpd?YrzYoMF2g?!*d
)2&+K@dRN5@?R(g9~Qk;$~!7n!o52?w8N;is8?9w7dTzW*<IOeX6|u@SyuAwVJIV=E0e!rQcCtXvb|7L~{|fIWlmK#}`2X4H+FNhGYOGd4?1
CUwy(`L~k7`JZKwm_DR-{n?+0N8XB5Z1X_wJs@>bI{tH?;W0sWT6~L?BBX$j(IQEr`dC8Xp-qogL7H;-yF?X1|VWvxsMiv=d0Xw+crP^i^M(
weeKi(}KKOv9n#IMZ=I9C?}<(PnCm8k5eDt@C#B_;@qdmu~SAzJTc{JG!=0&3~j#M{ig^3hYwX|xZhYLiH%%k6jAj(=BV%}X#7Jk38Lto*9T
en9}0gGn_>aVQK@%Hv-__^9P}fu9b;qk<1<E~bP3^)O`@n>ZiY5S&_2%X6>ZXI_+Tel5g1g6PQu+YcLEklTd6uzb~*#{r&9R-qt{egoM2!Yy
5M{o#>SJyk(EThEh<9nE>Z+{JO5(RueZwz~|vp19^`i#)U!ZE7D`{)GtXn&-78Ucv%nI*dk9R@p^-pXyIZrjXe&w-+0{cg?hwHs6<-34{6Dm
Ck(!ieKsv#fH;4hqLpE7Q_^?xdYR06h2DWyAEKvKW4%adndx)QeAC*rf$IQ9VLQdrhV?RLg`k&AY`aB`h<lBKLKDqUSf@D8^DW1t`yUz-uFE
zZ+A!k^>lrYoH2^>eCz94aw{qb`kOZPuoxJp9Kz@(act{5(R?1Oee)g+rRc6juQrEWro*~<EVWMYiUk!*Qx{d9)o1Yo0~idH2GkwG+!KbPAM
bkaSpmdfIOT*y<K#pE=3qi1*D|o%P(BoN6M{-LtJWFl$TQaucB~TP4VT%+HBH}i23A-xfD<p~+IHLIK7s!2Czm0~5^9HE8X8k)AfTpQlz9Ux
RPA6Xg@%d|C%Q(hDnoLYvW}j~*B(kV%CvB?V~DuqI{!5bT*WIaLT|g3KbdBL=>J4}ZSarY;vM)mMxh~JjcMpZaEN1g?E7I3CF7H$p!R0{E-4
g)tpP9~r;*ayc*DG50Swv_rjyYY00C*@py>~aR`*D^Vr`fLvYzhBGKelM*Tmj)Ag5ze+W2~Up2UOBY|a-SIJmf4IHVFi5Od!j3fv4#gs)C$q
wz)rit7DPL*R_1o;D`?+z0875dIp%N+|qgh<NH$?4+D_&jGHlXvDziy0Ecx5=9mb>`nHP-YT;I%>m@>q3j8&5sZQ4NzRYrz`CxLICMh_<DV~
^A7!(kg1xKVrJ94Zsb736vYr|bwLjfb<CSauIHb_eB^o!eh_l;dCY4>>nIDXqnQX5u-1bw#L%ZcI^Qf)AWN?Pb(+V_P<>+irR1E$GjdFZY22
t)FA3D><eRGFOFb+I;`lFdqtc2_7!)N4Um(+nZQh6iL3>b20eQw(K&3f+M`#4E%V7K+PL=LLic(D&zFMPGdyEVbifnBfPRre92JPWI2uXJeI
-O1%V0iqz$s^Da1Kd6HkF|AVIMz<_7T07yk@7|!_q=i<@cBFvX=M@znB1^u-xaxl|w9)1X0vT39!6%xuW{A;blP)V)R?A~nzw@>C5W?vrBG}
E~Guim%f;`d#T_z}3(>5NktqGl~j4HPR(1j@a2yE!Z>LflW9Fg0WN3%SIxF}j7q-4L<&m_);F_8h^it_O#8flNh>@1!Qjq`v8dd+l`hUgcXN
;pe=U(vlH-t$C~8wRUr*~4~wEqR>>hvdYl{nxU|=E7!tM&AZlikM2<Nh@I@&h-IpDO%Wqi83QdI-17ByaXxJM1plZd;*Un`0^Y{LUL!6YlQ@
}tZ*y%*v`k8<T*lA4x9^AXFno_oGv}Gy!rYpb45uBNg}*S_Usd|$9khfu;uUvfQwG8%`prYB<PyuOKfVu)~b8UvoA+7BW>kZD3lt%s+t`h-I
*2zTB~O}B#G7@{7W@$q&A2*?jk<afdx@UkEp`7BqGl4UCrsaan`XG;j=w+EtpjwRaGG^20KPIL1ksSz@rDh3*V~JtQVYSYms1sq=tTQXr*)d
wvpF%&t|}sgW2#lM4ewAMTp6<qNj<`Gk*|Ly${D{Z+w(wNa>Z;9?L;j_NzO=v^r%M?v32>aCBWVsqxg+J2|{5y9s0kRu5p_a4)|#2_~*$Rz-
^csp2*|vu~h>B9wxFP;_7DJ>rN{h2gN*mSe+Ip6S>RrUx;2?+Shf+hV)X0PJK0LsT@`(8><VACJ0CXUB@SXyQmXJbh29PurM|7po*1r-CX#$
^eOd6=$9=5aG0BiQG#YG44vnMSayPL`tpm2zF6G_2ug;06z;}?5DmLsZ2zE?S$^|IZ)4)b=2Gqri7FCW}sKT=o|lf_j^7Bual`%z_F}qz9Ow
46dZklyJsd9yU9FBJDJunHybk8iqbu6MW|d>0K~4)^1Bru9|qD@qPa~Ig34F@t4xq6tH+I)&lgrBID)Gi1hn30nhmGbVL)cc@lUj4=fe$}4_
NmfM6VlqBu>-@2O$^&{v|djmbtO{l#_>dNCd*~jz4#FWHJAqvSLc5rhvp3rwO*=KqQ(mOMh(h`cFVBjO-UiE6h<qD@pyeTSwtSj=RoCg)DB4
(}0yzrvz=N!gA?%*w9A>!L;fC_%+%Ams40w20?^#-j`FX(lef3^UlJhN8?~s6o|Uat8g&mxV`9T2nMdl=edwgV~C9up~DJEw<H-;$&?B&)!2
3a>XCT331_|V)cW|*=z?1>Rvzg(Ag(DgNMu*!160&9Z<a=SY6IZ(H0#d9neRbp)10BRVx+h`N$lx|RMOTB-&Cg;jO0clE_v%H*`cS>6)ZtSB
FIhHRmB!0<ZIwpza=Pdq?C6MjSB=Rq7BIndUHGfgJ~<JhA8-X67)CXEx6%0AVMPg`KFK?$ng9K6c;_R(0KiMZ%R)4sO}A^%kl}gjh0byAa|n
^DAAT`_tpSMP&%OTCi)+^Ae4V9=M0fIR69eyt!)!?B%x#|h+c*A{Z#GPl;^1ybCG8_<G#9ET*8QZ;m+Q6W=mK>vSdQ9!KCOq2@pBgD<U3-uU
1r|iy9OQwRd4`mYGNJ-@-jd#}TH6(ZYuSl(W3MQFb-Nh2<S@l(9ceNjo>iz=Ewj1K2R&_H*n0C#D%~{t@>meNt@?DPiqGzA-QijL-w*L>9T>
^CW{dSoP7V!)qsR+bIP2=q0o`H-Y!6u|xD<E$=NQ!W{w7U}P$!x0;Md8C42o*8D6XqZxTS*306^*wHZY&?^?rDH1vt-hh!j^`8akC5LBcXnj
JeT|68|WKJiD+jSb|H1uBQfNn{SWSPI7ZApk<YqmVUr#JLw*oGw&+RZz5{**hB_%Kqu`&AE~D_!s_h`4gOIEvGi*CCUq|Lk^O$k!j+X#nr6W
j!u2u2axm)kbRk`#x*lD)Us~{;LE^N_O)H^?|=HFftT#^K}#DZcj42G#ezV92PTG8;CgtXyQjsC+mb#ew|D#U-NKUpmK1`@I@g;in(f>`CA}
s4Q}{so^J!CkP+(krx?<gAwyq+fwogae7)h~QwP|?Sx*PrWgc);)4ND?mkbJpCFIz)ptH5=f*`ZSV{JRT)2`Gk7Bq44LfqZh6iWVJZH+7y&~
NH_%($6DF6TJXY(O*$Xx;w0g46>lQK~1mnM9|poja_kV8dS3t1ip#DZ-6CwNh_HIgJ{F)N#k(Vcng9JH`U8sxiY@flkToZdnn?W5UImZC($L
liViErQv~61mh9P6PfRsUF*?<&Pvze%?<de>I^p)Q&T=%bQz7idxTKn`S~m{;1r9_Sc^S+NlXVEfh>l2qTSGx?bX!DtR(eQETSn1;8t$vNt$
}DbS|kjveq*e5V=2D0nshobFsd^WXdHn0Els_Blq}u2YYs!x&jbhm}}$G(!;E^{+A9r<9}SU{Fl(B2%mEsgSiVumfBtx8B6ml8I9U}Om{FWh
bx#(9cl0-0!Y{|S_<w_502r4H6;oTp75|(FXd%21FDgw4ufPdsb56>OOvnW#V5hDO$uC_9@wY%Mvg)Rl{TZ7VM3f;yw!=n`%PPHKC!}r=V#k
Jo5T>(Od5miGU67M9TH-63>j@UMc?p<umy7~JxD<eADhP<F%;jfKL9@ZH0h-qW9uwH;^uOS)}=txi^5y59b-qwzBDHY$Dc%^sme|Ro<U${xE
%8j4zA9Eo0l0;Y*le@9Tgzy?sT=f1ptX{^WwQ*{wZ1vdC;}vH2h9V@xl7l7i6omb4!v)FAiwnXLEWsL$4zCBu6EmKrR{MOj*(Q&p*ak%7FNz
vFbOVMxdAwO=$Gc*P-Ddl>QlgFk9fw7KC?Hc$WW;+)QgDP0-jU@K4;eBq_!LZz&;mpby@v{=qAKL%0l#XH)Xsw7(ZI00Q5MXr2Xu8b0Ghb%{
cMniZyLn>8>6mxCJWaznhZEM#`c1ld`n>`P2b%=bU_A|qQJ9aaH<U|^22a^vb(vi*Lg<l2rBb7~>rv%G(APpaP5O`BDP96k&F$+BhYiznl4K
}ebIAW??i=Q~wW`8;W{=I~F<<WpTJ8*l2Ra8~Rk<%g5}{$^wht{|RvjsGAt|KUy~nm4!o)qnuydl&#HjN#$D`l2Zf3FrY$(y^bl8DkBGGv-J
C%Q8n+sY*JMUH%8DV=lt7n6`cRAuzT5Fzb$VhUyvbR!!U1j*^id2*h?GKE2)9Hnd~2YXLX)-HG{#O<SK-Lam|@c2TXv^y4OplaxNMBaO^pDv
dKrX4ImTD^WtOM+D@ctOP8OpmgBg*qGGPvFGuHXW-$dTJgyr+ipcagpZTDGhDP#YDy`XbfdRJ6?neXYIqqOu}hkQe>zRJe`DT1YD6=uYO}x7
{6;@bYe3DXtd!^kJ!q;-9VydN+*%iTS1F?+p66ItUZUnWYBOKeQtT^9;UW}Ud_!8|i^L4ZccnP4Ib?=?^Rw_l?=nZpJ}3}m;d{{W<)Uw9<dY
7Os_#B7bK{N}TQJj&1OafZDrNA$Kvn4|JAfuRJgd})RAZ2VjvkYhSWnWGvyQ%89?UQ`bgKVuaFja$mg%+hv(aPB{4pPdtBP=T{W`I;zR_WRr
{Oh59~193;f>SB@(wdkCjsicRQ1?-dcMvPlEq+A?1FXeeg;e;s>*L4c-(&ChA)0Ma9vD)G$Eo%#a_(;G^^ObnZTuww=_3DWOu^A)*I;?v0-U
$kTCgs8UcBazIG$sB7{drCUeb4+-kolwG7!<3I@%v2yS{HUbJ9b$aJ%`mS0Y18c6IsAqOp@_9<-;sGEf7ELVc(p|V7w(w(@1tktpso^v547>
WE@fs&?D8Ru+C6utOF<<eezeJ-8s?#`+ZNbqZeW_}kHRilvp1Y)sWW(1PFf)lvE!yU!Q4ZDqHH%TE%>`tyQjz|r9C);d$Y1P~7MB9rUUCF}E
19z1$<^|<4XsOrQ`5D`V@!vZaUU^CXrR`V-@xYznB-(UODz1Hy2n}=t15(suaVAxinfNVTs--dMb0CtN5U|FOlqe1;gE&xk1L%4YPe>#%6qe
^)$geBwv6t@|8iH=k3b=eeC|$W4&0)M793<#H!vc|rZhV@tXp$SN4uyrPinY$ZY>BOX;9XhFSpASOw#gMPEdExOaC$|1hn5IlhF3SgQK%1_@
6}gBTN649ih#xdsA=^C3D*zR;DC~XeDf7g?85c`Vh;O<kV5Q}@P&PXRF)`Y%B@0PSEfHrj&f^52WTMVPXO~%(O*a3i(-GHeb^Un*qte;NG84
yiS2qk1GLhadro!|qs+8J@%Y{CML+<f8j$&J3|e~c^%C#C*s3r_T$tDl7*m~-wd+rO!wM8f$bP4>Q&DHmnOw}zXr6y!A;@tQj6ymYo&~scqr
=e-(+<$urz<kTL9R{HtH0u=CJjLnEZ93_*0Q^0Y7zeR_e=7s_7<syYOp>j!DAK=&X4+H%8pQOJ{gXtRgQS}VFb3L%1fOkZ)>iRlJ}ITXoBHq
X^ShKr;zf{;fem^Ja3X4B~Bj2I?8i<d~CG7>JFVev|ytlsJdy!8ePU#6F?6#vyR254qR~{8MNxBi#`|^66|bNI&3>Kb-jzOC1fvw;>D`6a;d
4gtUIi}1qk5>pwd7(atmhiP@clnMKn86Scf=I*lu52ucW7g372%Q6ldpZoTme?g?y2F@y;+T_fI_*gb!1FuU)g@E;PPGstrmo(j<|(tqMWCw
IF6P-pub+6(TsyPMfhFR=!4rBwC(k+%jp$pVo(VoV;RYY8?GC>QUHw!IqFTubx)87xbKSxOGhz5cVwU==4SM7McTW**<L2uA>;XST`B#Qc5q
*&HsWAbzFz(3bGfvLf0wsFR8{ww4n^w{Tk~0a!$#Fu@r*n(h)Ot!9Tp$+lMo}R4E!E;7Bh@;%+)im*bfrRZB6Nil}g!8Mp?%)X3tf0}ZJIXq
8rb(gl<KYGqr=O@Q3vwXe+<v8{g(urCuX86*sL#;bZkQ&T8o+Y%C1NNBp$1Y};fqAJd*&xZ&8l2^;0{1YwBeE)1hP`y%tRs$D4L3)c$nB7;7
+-TB8V@wKXl_&>|y&xjTUM9@LPLKj1Gd$w)d2+2&@i#tH^F)+?)}t|E?a9b1^^Z2V`H#?^{%ocle)n7f*r#BB_sS1PGlJpYT{>WNg8J&&?B$
+y$VJD!Z0WR#XS%6@g_=~zb*pAD!RWaB_&X-(!#0|k8PwH=V~0@NAB^g~^|s|~lb*GnZ*Q<}FMY^6A|0aM93IU8tHT%8Mq<3MF5tS2tty3b6
dLYCQug*z`|$s?7vH&ij(wFrp1DPLRYz?TL(}OewrS{#ebXoB2D%M=g!B2c;ZRxU(*z$I#b_6EF5jBBKiZ7_Jw1mxL~kcgd~UpDBCMUsoJ@h
|UGiV|woia~Is8)u9sK=9Jm8kK)9!(c8AO~ak74NhGub;RBtxx!?F@FdIqh@ER9Fcqu#bJA-JyViJ3rOc+JIWZ-9ck@>IOeApIhI-9q-F&(g
>$h$2r}$<E><w#(hM4gJjyMj0E8irXg-)`UbI#@yiA!Ic#9cqv{_dUcUhHwsGT3PtspxR~B!e#n8;j?bo^*_u>X)f)iS6__xTpoBBi9&Gy&B
Q`$!puHFjZk~&Djaz%3JZBMi3`$uE@#b(8@`m!RxIu=2fDV^2gVtIin*9ja1uc8)N>AY@>+=k(2i47dm82J4(5Mcl?&QD?P)&Au6wXg2m^rw
9cuxu7!Z+kn3QRS97*(Pxx%D@3d=~TDewE2$8dJPq<4f7Y$?(;cw8+-v7M0uXb$pZ^fIKb&iQIH$>j_Cm0n0!FsvdwOm_-m|Ve7V{98U4C8^
4+M0@-pQ&phbMsumNR?MKASPff5F1xSAJm-M+{rO$mVNI4?thh<+|`z|!#IYd9z_b_rA~@%~|B2(sh{?9Jp#b7hKi^l4prKM3i{!e(7tE&oM
MWeeFTC8rjtUJBQfbyHQ$`;vk89XMZD0NB?nYU!v2W*T&Y{jiYUB}g6cEGmz>av01*m|Sb~9c!Kv)y~t18RF~<qJ=!3EwD;C372<YGDyG=80
-`C2W`f6PJ0J#TU@Ls(w0iMX967FXWKei4%yo;rWh+(&W6m`z<0k*36<u}(adIChy&9VkB0RmJ?DV(nwhe3ub(<p;_#~@-c#U}&H^7T&Oyf^
a`={v|F2_SVIPDQY|p^3dht8~&C9i~0X^A(s;q@e*E$#Z<d1bFubdCBm`FdcT+lPr6AQ8EN7|9H#;evVsxfMzSq2SopxIL8y+;7cCXoa5a=z
gIcX?KSyvjY-YZGzMO<lXA>32$4?Jvm6L)kA9x{h!oLpP~M3{n-odRv&&HaEG_gu!{M&8!**+<I0p0A@be;jH^xp=OUZZwi&k0mGjP-lXgl7
6)+@LzhnY8;i6h^4C^bxk-~C+&KTB2^bxaF(jsEOPlBRU6=TbO$-3htG*12Zz2~uK#wHgVMncd$6CbY{p+}r&z?YPp8^sR9Ea4HShom-%+Yv
}>u_S1-EC1VL3%6%u3VBNg)Tm$x8Sak`c4rH=?DqV0e&Bz*$EDPAZD_*2O3a1N_qx!hgayif;m*w`dlAUQChbOLX<FGD|LBRrY-%f(ac3=fJ
)?twgw8&5n-!+z!BJh%zTny^ywZKDTSNm(8+57|EZBnn5K#lZ4}Cs*H(EOKc?Cz?TfqUG3H74`NvRa&>cC$HZ03zN~4;h0>1g)QkmkA6DA!%
0$E6e7lw>wn$&n!W;?DlE+i%#)fd!OqoJ|y#D!N&<8fB<lFp<A-nf}(|HTB(1qW}J3g5&FZEM^V^Go<_nUIE~gDu?EARJvMut?I}BO@MIfg8
yX%*Fz)hJ0!_LDR19I4U3eN@Pg(Acr=VGDNC9zQh1EvAobfs)Xh?gP)dFRb#$smm+L6hEX5uMc3L>P8)}Tx#f}%;+ubvv#F4Hw8Ki9Ub5xQ+
Afs7)w3M)&DiJ`nitGGnWc)r)BVp+FqS-aI<>h*Ll%An6V9ypg6gp1p}5b6{rm6_!q6BOy6*M{Dd@0v(UjK-H|?|a?mowCvy5{F*VKCGsyE*
(f8cyGruQEOwk)gv>o~Z+oy0aa1TE*Mh|))YUwz*b@v0x+>#ar=KA_%($%`bFM4rYAR|Z&23bEOw>_SYhtKR09`KGk|gm)WC>T6-QF7e6BUn
wtb_D(m}eq4um`*#`Uma04JfaNhx`&T~x(u}zJzUFf6lDcvMUs($QW@Th7?AA4X(dw{}`XIo4?Q<rdx(B2pT^cN=_H|iXlIymb2{7r~i$}O#
bPx@&Q^%cRFI)Z#r>)xWgQ>)G`Me=Su~ks^V88GOFm5CP`6qA^km=fZj3fw0wf5WO&0r2sv+wIBPS;Yp2fMyZF!hHaD#{?3Fq$eV9Vc>R(}H
2O;hhUmb*1m`7P0XI)R5*1`X$}mQ+f6_1Cy@-V)|c7|6cd1FI6EhQY41hMf47^WOc=(gIxoII4=~*QO(Tt&tbl%Xk8QaV?>LmE}ajwsk*e(y
S*2y<D?T8ASDeD_vA{@k4)sW!Vq|1Po$~F`A1r&>)=jZ4TM2uxFt5mTb@u`O9F*~gQ*2utE#|y*D-L92-rWUOo=~j_?ZF4*G@iiHR@0P<{}{
==L0CI_g;$o2)Nm!{vQ`%hft0)c6H0JA5TrPaV{Rv*2~85m9GQCfzXMnL~!jfu@-tsGpABd)tk3rx@HLynMRXlZ?Oe3W!um3D%GRzv39<#Ed
S5-=8J08PMCP$_=S<JK?y6(U`i<b#v+Sgf10Y9ET(@r<qU0-Bx$JQY!^oNnO`xGpjMACbu5UyUjX&-CQl+ZRUTl480ZQ9If+-<JqEJEJr1#6
)Mi(*rv*{t(~V-PlHt4LIhY+ynna)gzzFu<NHQ9CP4Re4(o^9J{L}?DWS$lktdhtiEH3mtYPfY0$bQZM96P%um1fAe&Bu%F+1>C)OOfQRj>X
U4998kDo)-`qEY1q<G#n=}(T|}Ii|~q|Xv(ExI$%Q1Suqw*KBGVo4N7U0GF|Ol``f%`Ba!E`hOLj3`@6V6{To}kNnX!y@&zfXCL)YpPzFJiM
@yifC~u_!8&{P{r0nf~UG~Rui0Cj}gDf()YmvbWJ@3ZE4Y<lUNY|8i^s-o>^8fasD9~{$=jji8McG0#%;Uls7;&tW7{b>A1I~q?8()-CJR**
nHuLEs>96)JDIxacyP{S<Y;(+4nWt9NfF69*rCJH7>I7|qYAM!IBJB==WSLT&L$<!TDo<L)9k}jUBrGl3USk#3q?fT+2V;>gB00ot-Zp;q1-
&Ehw`PwApK8R0M51xXN@kG;_5D-SsYTPQN~hQNPST?EU>T87jdSQq9)p0HoG@zN1c%bvG*7gy=PK{7NotPN(6Mxsi|c`{=1a3hDvF=5iRi<0
e#o8Qtq~c@grxDT<vGOMNbDvNrZ;T{YFz7FN){|DBT61&S6ZxVJeIUJ4@lPPt_NZa1&X~aipS|HrkHR+=|FWF{qUxFMOW20m{{+4l3PZ2NKM
H_5q_}FN+c8^)?B2(NooglA{f)t@1XPgj%tFqIRwq}vI>>E)+k^TsL}1t9vLVkq!dxpM!}*4_))9|yz_{?w|Sx?5nLDT+(GK#h(M~9bgt~sh
A8Ja77kPZilqbn3_gHvG3dzu1TSdGTC+UNJ{9u;(l5yxEV12y$tW6j9`bd&&~d@uLZd`XC{CROA`AlJPtFM&o#nFgkZb-=rNKZ|{;*)>bLXl
@(%b9t=L9?%3MVE_B$z0s;mEr8CB8smWhLB#Y{Il~2XwQ}!^Cu1(@8`QR$f0g!M@P^lZGW(PW3NJr<&NjOCob}L%*;%>GinU>VIMj{9H?ktA
hH^QmRG7guzs3SYPRouC&;5frh560Valw^RU07KPpwh`t}U*K#}!A0F_qSfrLq@sGIhQu3jZTe-B1lcI8iVI0aKt+01|=Cj`r9)uZ4lIezjP
HbhzQvVmI$+8k*3|82OuyOV+m7sBN~@*(x^K*_OWly;hoQRbFyHZwRu_TUvSC}&t7Xg;d2qHVY4j?#Q9KgX29pe*W?r*+ZpA{wZb?&csMQ>q
IwCz|jHRpSCzo^*NBfAaXmnB@X?EBYNS%T!fB6o`2Hj+b4U#u+w@_fMsnbWY45>lSSfa8I;CC$_~DV%&!0u(8P4ZG|kbM<vxfX(t@}lCekU-
l#CzRXLw&B^Fb~v}l?mY@By4-fN)S)WjU`J+^q8Oqf$P>@{HoY`e9RlSMV9lf*g-GWpC#Flr`vk14Ch_%0}?(O`Z)jwO~H3=u`D8TKET#f2$
nk0f2ulLG$my5pm0^(o`JNj%k`H8*$h9_pOe3EN4g8bY9eE9ReJN!=>esAKCaeHaO0ta=cwN>!#oaU4H<3us{EH;`Q>%N|lQV;-ZRs-_hG@@
~+_4a4<`8D>?HJ<8FYJH>2WgHC#_4f;PVkL(8wT<`g-Lc1$Tf<S2w)(#Hdk;)Vc$3f;96BqabJKn&wE%~ykKx^4-v%XH#Lp?SBM24yeU_c_U
f4BM^6WulwnQD^tjwx^50;U}ChMBnhw~xA1(WDWvDgY*{gxcg#z3*t~`4QlFejOh3hOR(jofl>5yjNiQbVItC=yp--f*&#kuJ6TuNvciRo<|
Y>)vdwvJyAL2N&*WhKTiK<vUvc+ydHAPS-)Mi)xVCjRC*DRMKyHU5}%<IzK$lGHL9hQe(>o2DL5r$iCYBv1+WABiE}?)3nN?Ucw!LRdNMIL!
BpPN&_YfLS7_8uiVSTxGR`(+Up|j^+Gfp?X#Y0Y4s`);59WD(eu2A9<-B0BLvzhKm|9gQ^V4xyk3cDTc*NZw{WISvlXp9X<a+?UN<=U-UaLl
Qo_aJTC(R7w3DJX-la!Rk65~f@93>wZ_$mU<^hYWREUkJlS{<$J!J0{#&@phfr0eBlwYDJDD}wgOVL9hFe)2Gm1}=W4Z9-R0ZTbGSRSmzxe=
&G+o&1tCPdogY!C7~zn_+Z(9nXniR_B}^2|LLd;jGAe4^XVX9ugk7Uy0{|rj8Jwrq4wt3)JzW-e2V#%9a3rU_&4PZv)w%<(hw<!&niB`BgHL
K2Nu%fjl)5)23S*$aYOF?^1lW#5YIaA8p(>!-FkbKZC5A4IDmoGYdc8BJa_@BDNmQ`04i9)oX5YRrBA9JCSy>c+M#(s*)j~vD`xY?yd2+vuW
Ve(Yh*7-$j-=YgD^`)j5w3!LFHK@toO$QgQDV-Lh#f-|9EWd}Y=s4rTZx>VL%lfo~Yr%_|i6I<&0Q1geECb9|s`B(~q!T94pGJxp>nJHP*#K
~TktXqn;l=$O8ffa>KWuN%f3^(hPpsr0pN*hI|TjwG^v^247kCl@33%fGM~WcfI}lpf4|yv?qpIHE)6v9{>5PSZmddfh0qkiVkCt?(SlWAu1
SP2{dYsQAl10{YI01|<Uk#}>fQFcFYL#R+Q{D*zJjEdsulBj!S$mS?H;Pc#Cl?VX)OOb8=f=$>y_IyZi~*53cV(`AIm9$AMlIc*>c5au1D9G
&GEE)#md;!VJZP+5QfBf+^`pJgG4A=-y}QZvc0-v5K%dLvruAS3*I9NSOPjrhn3<?1}-Ve%00L{6k;b_BgMN}uq@;Fe`8l!=@naU=AFY&4m+
)dRB?FEXkqHrZ3_&N4<XQSoB49Z4&F`v5S<SOq%$ev;-$rXPlyYf0qG<JvkCts_nQ6onASRX^xA?#JM@`{TOP!4#d>JK{OJK{I;wQk8YT3_c
e2moE%JfZQUO+%TtKw>;dQ-leOYyq%a1N>MbLsa^h1I5aI$g6qDT=`$zO9jtBnq`=T!08sQf3nNFAKwXyzyxo`ACZ7`$qi(a<;<Q>@3j%QgN
}4x*h*Ly7W$LrF`4r~ABE}%EB1>q2<s55bHW<cjF6=TMEb`QOT)>3Q>=rPK)0G@*Z}Y>s13)og?kJU2y!M#&Zh1;ckhj&XL}}8zZoW7*reXp
158P3BbaLV`3FAb&n4PuvOs)hZ>=-&a9m3uY3h-|*GhMtwS&$A2IPzVzN3!NWP-Zt!Zq-D_lar^G{F-EixK`Wbu38T_N5Ji*=EYD$ZJR#x50
I}eZR%kx=qizI|H)cU3&f)HhVA33Jodt6IdATj1PrpPXJ)vP-brami(5P(I>v?dS>Jq`Z-NOS=bks6b^bN0U|}sdJ!Iu&W!D^+x@#JHA!G^f
haEb+kHvPTwc<_;(NHkE!rdYpAUFKwQpbuAmr@4G9Z2l$Efv~_urtgR%*d=vy2P6~4BH+s!Soc+y0XhpCOq5X8cO^#^@b-?m$?{eY)K1ZgKf
3d_q4@lf>4&$kV~|}$UG|y1mR}o?Ygfy?W%PrAjatR{ZyK0534^qn_|YUS3>S%jGJj)Oz6$LVskQdbxf_T#=m*nQN|<<mDqeIs2D}|Id{dFT
LtAKuz`+Xas>b1aw>Xc|EzXxm06_v2-cyY=RW{PlQtYNONQvNIJXy2Vqx`%ncp7UaBDS9ck<%7s``~lml1z&l`xlAuw*jrM*|9w$%^W9GOTu
Ig}cIH$sSuBVYunFsiIFDIZr=&46i_Zc=#n%T{!H)1?gV02-FX$Rhn<etOc)^6lta=l+<yrSEr8vk&*TTw9kIPBjC>{e38Ohfzo3!lI^)PC7
TDJL5UQg!4R)%GGG7y`;Iimpp2`H!T_gtg?fbH@@UlC;K8hl)foPO?nOUq4*1!=e)vc0%I1_pzpl{o`rRfLxYIhNDJELKCBPS8S>GG_r%-Am
>-@L6*R7{b8F~Jr*=TKaw<$tknY|S}QOU#$-pOQc#*l@>&Uo(zg?9}EU8Yz}X{i-%`pD7ql26PeMTy&W_47<Hzpo)nC|-B{9mmm0+Uc+Mz^=
D|i@R3C%I){rXJMoz5ZJEQ{g6`q*DlMhSokG>9jy;8_aW+E?tK?uF8Hq3eotGdFTpUq3t&6`2t<)I_S(nKpb`ATC$^X`vnd>$F3OtbH!5B<4
tb#<3pk+CmMnYAE-IL=3BNux6)q*gA^t>4y-b%KT3@jsOUD~O6{_Nj#Qyg*`p1{uys9i*1_k^jOpWCt@oO;e#Kt<q6mVU$mEmHW%_YP%`GPg
Lb|J+F#P;%(!R7nK9jzP#%Kv{L1FpONKAxB*LbI4~Il+b{{S~|c+9?qtW?CI;Ma^LgS`iowcdU(aaG?r<vSBxyc8AQQa23g6wd5_!&d{H6Su
&^~)<RZ2an4Y*683j*9!E3fV-fw92Xe|4Y*dW(!ui68=E}88qXNZ2XerY>F+<9KkFF%#fhmKI^T(k%E831;MCeTAY{!<lyN&j@ke}lhUgT0(
ukpFoe?7Ydfk8Z1agImi%C!(XN#**=U8MEP>6@}y(xpYE+L{(bU-DTR_tBqm9N&3f&B?)15sdIRlG&f3Y1E(UuKtd>|HOc0vr-1}3&C@zUZK
x#HN32jS8a2y$2*?-R3DNLIY)@+-a&6?v|BXrY2_?-_XYz>ZN&aJ)7SL1Mdi8K7nG-DDd*&1VK%dtOxN}ywmz5GL#w7}@$;~O4j3B6CvUa|l
SV1?PhTH$lt_Zpr<lWb;(<|JzGaZyE{jU<KAr4f>}4sEgsM&KqDIjQ#huA59G2jn!njb-Ny4uY0!qVk9BxHnX-C5N_wGZMctEx?LL*am$ELi
I$p?!OTk8s?NB_SZHDvnlyIT9vMWZB4v+Ov=MXB@J!EJ=$eSE5`S{jqO@`)<Y?n1L63*VbSdb;B{<g8q1HW}PIO%$nsBSqWOy{%^kgIG6{aK
xhM62snM^W#kd>3tIMaC~*=-)7p}eP>j5cET6{!U)B^_)8ZY4mQHivI+_!fHAOI;M@koF+-93U;I~=;*>4QaFZZ|A)V&0Dz=X7gHn!E?wTj8
bWn3yU~XaW)9doCJScT#RLnHHYH$wL+`3B73Qjk0*2LD<p0nf1b#(j<SQquAAE(LFr>j`uy(%RYXMU)tXX%$>J3=bezx8B3sSSyWpq(((5mn
^xrRWIaH(fU=cjpCgqPbh%M+Yy-uKYQ0q=>DZ+xT(%g8^_-i;FmtNPggMaN^ZA-k+j^Ee2XGQ0px$0K+9#eR@gNuN&M{ZPA&4%^y3X*^TY%E
v$Xzan~VvmMX^h`C;RMmbP8Mf5-w&r1u~O*yhxo`eHccP+|uK%qiO+rvmsUzS2JmFK`u~-lZL`NB%T<UdZG>WrhX3Vs$@F2ML0OcKwP<(hxa
A(>?c=1$(UJ-J8dlrK4CFVaI_;-26~Ti>c;tVPWtz%*wWE;?pE^FXF9CG02xr5az_L!GYNU7QPQQg-^G$jj)<y7joYy2eSWnbdv9EgQ^=|K_
{FoQqi$@*whDZ8>A{c6-4xSQuqQ%(1*ne#hFTDJhP-%xLos&47~6GaZ;Q7h_=#qzjg)D?i9S|XQW3M6X+-<JziXy>>T&~5C9QZJ2a;L+^*!A
{vxCxS<U+cbZFyoRfzauo^(Vq^(L4mkU-*2sS#wXF%4JvQ=q^@kB%hY#mpKXA(TMz9jAp{hMWrr?}f!YfZ|PHmWtZBC%<4VCD>uTu-APqSb+
3g1XR0GxSU4Zc_>rw3A>rhsCJStFrQwF^lD-AttZ+r6Om*Ja*vb}l2W^LXW!NYZR3Znpu<NJg=R)5si!>TpZlT9s>kwdn{P#%>PPxf6wN9gF
;=+`45rDa!zX|!hCAgQvhyg<J;N?ZC37rgjX1-#zSJ7=G~>Mx*-vIXeUx&=$zLg;gdiE~kPxKijjctrVHWd(mO-?g11^=N^%HzQUs>jI9L|0
t>|#vc*$bw@D?KT=)p^(+wQd*kiZ2g9oE=tc2tLoEHE`)TNsTC*1%vBFi%hH%vGU-qeq-weF-Y<Dyb&^NUc|`uJCoeJSaz^CO`)cd%1g7^nZ
{=A88Q#z(N0CLn`yz!AOxRPLTUBi%ONeJ>S;W+UUch3c%{_NUM&cPx{(-BFeZZgc#F?d78vz-;?qDhWk_S=6W&@vqqCX_L^L)091zPR>g(|c
>fvo3rf7|~MUAoJiZ(9cf;Jz?gECSPzGt1pwA52^5Z3tt(EyqZVvoONm5EfW2V44A9<mqbFVj1D<A5C-o);m}mMB<VwKcIm)GAK!lfzSd`)_
UZph5QUJu9T}X$*=)Yfi|Kq5UAnAz2urM99k#vrSP-_j$^db^6wdxfnxAQc8z|aqfAT^q2c;>02;!I!{0oP%zg9k<RBZ*@8Blcs&?%Cn_50i
iuAWa8%eANI-t0!Oi~MuWXb}Fc*`Qr}z+y6^F4Eb55u`q{{YuZ~JcfLyN8rZ<9PtpL=5a!v<gOYcfWqqNP#D6(uX@j%@VOYr-zBA5U3^vb4)
s#Y(Ay?0!mcBv{P);~L>JIg7W)Ff_Z;Key2GIk#0A1TI<6UJasrS&hc1;cRF#7kEsm9?SDY5<g>ut0gJD)-B@h_Mv9`YuJPZLK5y{4y_7E7P
gE;uX^k^(8MaW&JD{xnZ7CY+&q{bIoC6jq3jm)#|fqf^3_B{2h>?77X*uH&Lqx^(#eh!FN;#lD_$pzUSe_vIBWayf4mf&D?s6@$cf?tcjv+~
#fw2-Eu~my><TT5f!&A{oGi+?=F2+q1Sz^RjU@^L{#B_fHc$}eh_sPeymEr8NKvkH3Rej)*obz0L*53ZS2U3VOsrwtZjjQfu?Mat^_&@$hQ;
1RlIv>?qMfs$v<I?dcyPLz*~A?aWymW#KhH`HAk302HCypd#`XF?%?AXPv&n`K<ifcH$<rK81evKrOU#1dPFvJMW59dw9@1_BhBAX*?zSD>-
6(kdc7K@dYiW$2a9z_QM|A;7#6p(ZvPSxqg9D+k2s$#m;9=NfOeQbTu979Jftv+EDO{l5bD2~o!EB*W*|ey70<z`W7t$YZG*nC)p)-MP-J!m
<5G?85=Zf)_)P>tS${@bF4x|tdLB|a2h#g7jo?L4rJ(EiL0m#i<>U`H#9}^sLACHg|5_0%Fw(0zBA4>U%^GIN(*KrsbcF!kjV>c`s@!O*$2>
Pn=?kUAVWMUgG3w?pi?-u!Ul(yHna+^rnAb7<b`QYtrM|8hOfC^{ruvHs$U7`ieZ3c@{^6D3%mQT-{)A%>f*b~|K4o~7{J|b5&cu8ZIry}q_
kpo;!{F;S30?4U#On@~Qk@3$ATVs=N!SOn|yjfs-O&0yhep{Df2+~4?-v+|Vzem_~hU9cFH#ol?B?Xia1c&Uk(ABfN-ACWy<_jfhLwHm(_Lt
m}yt^}{!PqlhgBXmv+f66|(kVwjN>@>0yt)l-M3;*7Swxvlb0+kn!MFWCp4qXkLxXp%8wI^Aw}W8qRF%;R+kC|VRcHJEaQVOCYC~V%=(834x
Tt`<6hx-FGzV1F{}s<d6WeH#P(8`GKXTulI3(tB;xF;mbJ}8U6($*di+#hKA%)N_VgTou_GkPQ6#NOf;^F~L&j+lc*onUEgUJBn9~dG}A?Wp
X^yzixZPer_KtJbjYW}gw&SI~L`>q$;-d>|0l$xyK2SmS__Fyobt&*Ni!I@E0hNc^fv*lqczKVq3x<rB)h8*ZG;*2jxV8PZB{-Ie<h*<2q@u
AN>^2C&H`#X?pLP@n>L14IW(&}gA6O4qYKRT|;2w|f4ATd?e-=(U0$k(aOe70zEK#Km=+;z?Y8X!pP;c!PwqoS791PtC2oi;|;nvD)^1Uj85
g1EXQ7vZ+QOjq8ZR7U%j*WzQM{NC#?hSs{4zy|OAgaI4!cV1g3IfNg}6qgywKU*frwbn^8|AG%Q)>uCJWsIFGRgj18q&``T`CAiTp$#KH-Dj
t|93xEjhnk8iQVSMWdMFHS=^IDYf8^=}S<efyDpuqk&+*pF0zZbC>k^L9X4c7~^f3HJmPb`)*`7sVAmkwBoYpt~2d^3);`1btkEy18+UQ-}(
JEYvU;^fyGu;_e(+=IGN$J+fdzJ+VE&TfZdY)qlT&w&k6f9!sP_fnd3pCW|lr(DgaFm>ZSiPL$1#Y<!LKV2-iZ*T>>9<G;Qy1G7w|m3cx@4E
6&V4~-|D3H(>*!ZS3FkkC(Mu|9xP){C_%?t4tO^08B<cs70S%~e*wtDeOp~babv+J#05%1U=aQv*&t20SdM)>-CbO)2;7B+yKP$nSwXiVT)3
nezP@0T)j%c=LlsIj8SwszO1{D(0<m>NJc%gvC3t|7d@<@_FEaPI{`|#uIMl*&Yqqh<*bhS|MrGTNbn8FD<C@#%S>tiPF@P(>|fTI=&8{?<j
b?{OZISzl{E57*}nuJl6Zka2z&9NK5ym84DRXH6U$B|BTIcHEX`g}>)wW<IJ*m%J7s#R*{1IiRF-sD~PnBu+6;v;-K30e}k4JU$jPla!sIpp
QCmKy97xNet=PbK<f!Gh%^6#xQ7NT)5?A=(I_5pwiOXjIH6r4d1amf|Ts0A09MY<CkI*wp&CNq|m_`%)DWl_6C7+{t^lRE=E@4gyXntAiw?)
;j%q`1pg$Yz$7`xC$%ZE1=1zsX3R0QxE)yBGk(L*e@V9B{E&68SQ@MiuG?6m)o?n!AF8vb;m)I-K9V722Qv@?3pe$q5ku8)b7B5{?(@m`I6?
mFH-&p99mLHV_Qha$=gdOZds#WSem9R_M!=5<=Bl*rg?jFFIVW;6aWeS@~@^E<Xqp8+z&5}wQ3`6XXU)CQ8P1OtmtoT;`ib**w&j2gsDwPDi
1+a%QI2%Av)`Mnd*r1SCC|WS!A)`?9L&5M~I~bbJ(#MjQh2LnHhKqDuj+JCaf9_LB{L4eHj8KuuJiiE?^0Qf}~1JplzHS5>A3ddZmTaBWw>w
hC%LOX|7LPuI<ob)mMhSB~=~G;Mv#e)69bUj{z^CN76A@I$AkI-vAMDqIT7im{;g=(AC)=J27mY(ed;FT&S=b%0p^5ZJ5z2fPNKs7jfMB3-E
S?O-`BknSQotF3g<bCvO7eh#}iP4CU68JmBo!m_Fe2q65j+<`#y5VYX)Ugor-ce>jlAq`L+-uA1}7?81UetFO54*a{x*a(1$boqC?K7PQrgi
~G)kJ>iF#a^>%8eN4?Hcjz!TZ}r%spjnnTlvQgD=a94`JFAITn)r<cvrm&B?kdd;GDOcLK0yDL%X=+!9I)J^B312Q>Nh>+z|O$<&`bRbTp}S
3Xx;uBC8=Tp5-=fWoaL+)oBrR71%W5rM?wJI@d$#SOkwr8^0}SiYa~B)8fCE=_?-D2m;P=T_rvV$;E*ds;1RngV=?tl;2M_frKxu5HebjYV1
&H2{hN>DQTY;?kt6iEs|JApdAFtZ8^A(tfdM9`SS)_!9oNhrzp;l*O4|W*KAn-fa@Um>m|MVAgV#A~tb>@Dj)@1h1vdpNC@xe3l~V=&-sw^P
x65o>+{<vE!`0b91tUH#r(6R@;ZA&$Lp`IW{b3nin1(y+pQ(J}B%sO&#u*zjj$9h2OA-STdj5@CFFMT=mJE(h3$jyiiDO6hSy7zi74y++_DT
j{_Nwlqs_k1?q}v__3Qec1+|*b~X*D6%+B+;{LlANBz<#r)e&oKJK};L7->e+2a>OF0T)H7$vrJiOi8)HZysjXPb|xNYU^Fi^-Qa6#aAZY_F
d!;4r0$14J);sz8gOA-g(gqXrKJLud6MRa6<$e;KEX7_Ss<}Jmycsmw$Wy^RU2M2Hm6{+@kP!&U^?yk&cM0hn+j4*#I{CP<O7YGg68(NYh0I
F^~$qC7C_QBk)e3TI-pmvZk~IA#a`}irXZ<-eJAwAp>txSZRAH{+Pnl0O*1VZ+lzD4{dzZjOy_fXCHqCSG}u2$c^1KUXc`0Mt5~N`8|jcBAR
8soRjUiy_1uRi%h64<_Tw!L&we=TDjUAP0$?gKksx5@2!Xm2I5!56+S}s;M_Q82dDTPNTsibm(O5Cy`~OgIYYu$`6+B1*2k+*X<yb_vzdLqs
tz9hIQQ|QX&?AqJZme!Xpw|%GMmf1IKSQV6LIQ(Sozw(N($&{m(0OZ~5_S;gO{Q^A-r88DjpI5dLG+Uk7n~h-55rBaI7b^Q0T4o}N}e}NS2=
=;XU8AEHRT_3iLquW_x<Ft(eJna#5^zXQ{>5EdV5^qg7!7j@!iamlHc2rWIKjnkSsh(EHWq+;nl&nEsQr!?G#Mx>UcVaXA0e;r*oTjX6XwlN
e)efwiyX*t|*?1|54&{GKbLs8dQlrLO^-CXn4X&TEWW;<4V<=*6}R46v8%VNbOgnBkjJ6ycX#u-VBgWfeaLaZEBo}`lyfqdHO_RM1D6F@O6h
uWCv&p8M7<lC({H3j`baJA)KZr$tEfzGeEq-H>KyxqXR25H~t-TjM4^rH9xZ^VOiOpzV~`pnZyJf${mfqu92|utgjnU42wQ=6{n?uX3~c+<p
arggBJmADg1M4W*EJ{=J`3}WgiXoUqE-0v~{Cule9t8MlQq-@lB7kE?vYt{D$fLS{1&Ubzx(Oh_Q4}8H`_ezm88%LqP^Huq{^GX75-&oRNIt
rch_At8h~qMtj)e-WJ6L04ytmvJQ^&w&{L(HGs=M3THq-+!f$(2eWq$#@NV}fZOA0O_~R@0A8xmOpn@&HHHI|?+9UBjbSJ3zu#RMc5yN;cfN
IzeQ{*oG;33lYEg4Do0S&}1)ZUuiw~;{qwXKG&e04h*!8x$8{T3vPr|MWPJv*E4RDGJ@_=}V6%CG*Ues={1ws*(dJG@N2vS9JXgSqp1Rzs1y
y#fxV~)-&cKgL{Q^cDf3)MP4O8?_`C>i}6qsAE;J==k>-7gn^+YN#P0<|Enn1wSJqVeq#o0U|M?eVx*|Hc-km&KG*y7Q>WB5yWS=t`}|NWh|
Cp0B^iLwm3!1n>q>Im|sd9vA`*@-DK*mNe+f$V}Ax4Pb79xX#S9<4182D(c~MLU;(yMsZ^*lA%?h{v6|)(!9_CD&kXhqGS&&)%M94xeKtVZx
iyDzLhiBHu~IXn3RYPtMyPGu;?DXGIUIzT}ccD9`c8jOw8Ga?Ix=e@6r#PU0{Q}zkbW{(Hc;rBYs@ao<6R>X?d(akH6pP{hmz4F-Kzvmy9-{
OqxECq2LMDo-UB2mj9tGS^0_FtcMbmR1gdG_uTIkt#FB+A|2(^+G=K?<D!86-Qanzne+7d|Jr;Ep%0AU*gjMn-2r>2LEb7KbO@4$#X7r*NVG
EC%uxim_Qhv+{hzG|KhbrLVxIbddi?#g6YBFeqf}YelZ!svqb!2k=`p~|c@LGTTj;DGf1BcM`|qGx?r{Q4lt`fs*S}QKDib&A%)M2F)ex$Qy
9veUqzTSD*|;NcZ_g-@zdW(9-Ac0W)cHs-jv=C~eWu}h>KJat{xMB<Ztr|<_Z@K7z|?+9M{-E2BSuj})+Wto@kQP4bAuE9;4Ts;l22>7UFOQ
yx|Qrhe4{0#TP|I?if`ShRZ71=3?hbMxBC{0XMgY1dz3`*L@o;dZMBJI%|hd(XF!9^Y3B!KE|joWuHtF?zoGy3`W){uL|oGRNW7Y2Wn5%2-a
{I6Byp(|yla_M^PP6o<VS<YS$`#*OA6ZPsWf7HAAUp0tmJbGS_aVR%z!6q{r|HBBxA21WSZ>J7^nU@HMj4$tq64$(w)pKOr}^({Dua=a=9zt
7aZZ!@&3o74Dp{B#mv*>tEuDSFY?(~3FYnG&TGh_Ql*IGt+Q9$us!Q5VtMuXLR7~brti14;L}Jx^qot%@jlN6rPu~VkI4_PqwOqAt$|>2a>e
Q)$h8~D(u^$o%ZZam2hg=FA7i9V@lR%3D-<kMGPS0KsvF~_<ZCm2y*oMxA=Vyu97~QNfVjv}%M3tRGul9_AOe*JVjqyN#R6sE*C_wyF?<`-*
`fG<$OLn@^GvO{)*`O2BF(&#3X<_@x1=7<<0n`*pCm2)A*NG|B}pYZNBumrDlP&*aX|;JD>N9GEY+*kPeAzz4ocu(*6+)O90UAPyUaitzKDc
EoNR&|qTsHV8SfJg+06HK5v>SMKyC!c5rg)8&c#kAr1JkjTx*R-KU{c?df%t~?@7^t{HDUB>tAd|i&j_`%wdV};~`e^Ber9(ww;^I3wx3^0q
?cdY&^_N!ITtvpmHs!t!xqAvCadkQVZWxzk^^tEu*J}%_c|_9^T#rJLG-d%*JzGX73IE5lIg4d%+ta#@$ScA(R-PqQavNX%B`H!R-5s;wPSg
Q$EXv?+#jBkP@7t4-uV`%sb|M`p#KWun>SiN^t+qe%|oYqjf|TAx=x`FRI`wxqoTqL<8AGE3{2uK}{lk(Kd4&kIvZptlk+K5)j)q#W)iMi)F
I--c~TzPlE5d-&t<WLW#DYhRtCbGZcu%HOvhoa}vJ5W4po!$RL;FLMEwpz{S(-O3m896np|sl@ZpTtIA2~QS5FDZ*8MhWt)5i4xaBX&Jo}i@
R^!6LeFAdKHk<HO#fz)AuREnon<9|D#L0Z-@%&z4+w@-nhd1js62f$wCYOcAbY6-TRC=anqz^uCV=3M{DWq4ec#5%RT0aEGKBT!;P^+IZPWO
LgHU_lJPkCYue#Kh<Mx4*z7aO>{jc|8Iu$!Du_F(1;@5mqV&EgX`TsnY0P2`fe^3uCgyOdi;MHAlzEo+c?mss-_G~?LO0%MAoI&&j@~3#bz%
g(~37a<3Sf#7-f!h0zy98KZJp78_`QP(#k=$^f`tTxp^wFg2u7h0i!@bkn2)2LIQVeSdk8qh%eCd3gN7$?F=vkt*d3ETL?cmUHL_(#A${ZSP
uzqX%s>P_`i{tw3AF^ufcO~hYlY!guSn$rf+=3oQLfkzz&@l$DeoQ$bqMS7Uj)*h{JxzRP3uh*LTC`L<kLjq^?bk}}FE61rdJUFRiPa^>-lV
EcbifYrLdBB?;1fM34r*2=%)Ou94~fD0ih#XaxrT>kg0e6_cT>@}p5-Y7eC%h_h+36pGj;CmpI_!E4NYI&N-VPZJC|N=(*C1l5LD<DCmRY{q
Bu19bNGE^0jH1imtE81=ie?q34Souh71Qq5%MQ7a@-JHo0p19GLg~C#=<IB#EUtO8M0jFZvL_Kq4$t*J4L|&ty>7!n<S$@PcOzwmO)Ono0&X
nA=#p7vpc&+C}igNRscQJ8r@rcrIgG+Voh>Wb_y5_04*QOaI|E<o5g39iQ;&@<EuA3Be017|C9{MLhnpu<;vIVAi-c7dD(mWOI8Sb=JN^o%c
4*U_Xy*QT>w|IUsg*5m-31h(EVP_I7@mBLOvz9E%)Z%rx)N={hBA@pU}=Y;Y`*;!^0~kBf*%gUG;svul>GCTn*P(X1p9uOUHeN_t(T~DV**C
_0Z`|`m~Zu%;?-^tB+zD)~O2YhTusuZ1Y18TlH@4LdZClAH)HM*V)9{rHWlaH>P(|NS{SQ+OZy|cxaX^{djshwk0e9B8Ay<K7z=P8nD7PJUQ
Z2RC7`Gr&tJuvDh--NyMDmL(lt{uqApvFi(Mlz`yj^+VY4|nUDM~D0ko9=S_1mO2b7m7)Tk#?bvkLvJmGlP5Xs)u<si{3E`p6UzErkr{%EJa
PuyHAVd>~+mO*$>2hcF32i^}<{rD!q|>ZTbW}h;CKGtitd7&QR$ja@JjF9g)ij$qF6GQDi>G%>|A=&NerD=F@ehM)afTj4m9e4sFy+M@j$jt
|ec#@4GGI@DY+~KapbU>xEEco7dvwd)dh^5i`DjUrCt%oUt!4QPcLz>$bN9P+3S?|An4&am3R1z!C>M}`n9*?-8jkcN!7^;gx1e-wEo~Z7n$
VcSASrL~-272{;oW0Pd&{-gUH$MVsnaE<DR)~~OJUq^RfNgLf!vKRpQ)7+Z%AL^8Wt4#z+(1LTPDMJQ%h27s(YWA2FU1ci_7G<oACa>x;_KC
&!1A8u_jJ;xzvvJgjN6vMlRxgCfoQ)kJ6m{UmN($&M3MEp#dhJkBxrpDHXBdJ>vV<xrA_oAiz!NHhq@iAm(A(P;UA%Xn4@~@qR*1Pnr`aMK`
4dc^9apFG+5P#=<iT^X~l<qJD^O8Fn>EiI4|cKgU@w-ZBM(g<e1R>OY^-JOUIIEYdV}7=Vo~dJX**qC@*rQ63gfcU_jAB>d8v5JAadC!kgDY
BTJf$xjOhRuYB{-=Ff&+nigGpp`8h>Lhp+d(HQXP2X(*ZHRtaa0%sh+250?P2zU`il4LLFrGqpc3JX2`>xMjS)DD1#d4xsHw}rVffal_N8+h
2!rc+9?;wGcvU|YuA|vv5?P!G7loPpu(Z!~WJBv)4je6?xDhgn}3~T44qZ78Fu<vxhT4ninVsT*uq^+R!2}S(w$m5jEjd6s)7A?HacaT-BZ{
Rf}f-uiRv=rY~UZbfx$BTQltG+#e(euCa=*Lj<gVsSCLECaK4x%Eevk*8MO)fP2gJ%VlOm&1{O!^1<VtH%0E>7PV4{}_?rBs<GB)PH1sSoUf
QZqEIo1UfRvk8Qb<HC1ZkfFhhS$MWH9hT2!#v;nsyeN-9&--9|orX335j^3Q21O^U@6MN*qW^C4MU_y42t#vOp-W;kVscPzxJF_q#3*jJffQ
qgzZ#T%)#6e<l~4oB2XHyV_2ia4#Z$O##rPKB6NURXhXP*wW!<KNIrEmcYDY+@>~fhLW*YTrNt1OlvUiA0+WZeoR`>xDKDJkouYMP~A*=Tn)
e`5F0C7i?XHcZ0=gZir!tb1w%?%S0L?rWN1(8?#U{@-b03*Y#8G%Y^Npy3~IAU>e>6k8|=2*|+3$-t?ZzU?oWKwrW?+QyK2<DH;<sXX~cy%L
rnj7*MzDDy2W=R<RbmqEi%%9ItcXyzykoi$a*7AapWV3;T<3<0mc90efz+Jw{;@CDpp5B?N7oH2OY`GFS5qklr=^6lsJrr^8-PO_*P>?=z^^
#j4yWF#iW(d;IZ8xH$fi+lz$>!DvYd?!Y;ebBPE&H+2z)g~vXg-^u7-$~77O4J9yDBmVK;^UK+D;TssMI#hb}O+hbh*m%Ob}zp)^KYvi&}a(
wq$D!i9@h#IGW?JD141bQswNqw11DSJ#GO0>~mAnMcFs@!HpU?61WJJr!dMq(GXj-<pVh|BpxU@de>{Ru43DP__?0FPYr`{i=iZ_Uw!yZ3?P
9*+@!_JGh}5+-c+j$lcASN6HuF*1&4XoKnqn7;+@OiG<v?9j`{Ku@{_mTpH-@Y37Pp0x8+h!pQ?qZX9v*W?F1jYd^1t()C-wcWpI{JYk<8P0
{Bo`IA>nbw{D56(E7%Xz@!&Q_s3KUmw*AE+5Pme+TvAHmje=QM5~E%fK8=2pyCt^Z7YB-h}c5$=89k>F2uGl6;2&dToJWOh}av=f{V>H<O2+
;CBVoVb}c1&_36RiJdE}zxaC9QPQ*Qb_nI(6q!sXT)7=5&_%-;;E2a~ta?S*U^wIh=MgaaT6}_kk?W|pV1o^#Q6=K(DRt_NTV=?8$_6}+QkG
i#ki5al<*$)v5u+7U;P=4+N?FYy}uUlt{4ehIQnkYV+Ime+$@b>YqG<BO~2_y{9cFBcKaz<E*^<fyNc7Vq@mAUA2QgbCUTE(&I5Z$l>N4G;k
L6+{i$m_6<;9yv{s)rK8%V|~uLV6vR$g*NEwFVT#iX4)ZPN_!MkFXOHLvW-?lz=I4kYo1@qhY>bdapCLafhSGkq_o8B<5#766bThUU;X6yYc
~xqN>DKr-s!;5wyNH5x}VY(USQ@CqplBG(TA{TL*91*UmxCl^DJYIlwa>3Ur9o4d%WXm>$b2^yfEW1#WQ;$RF&+aC5*r(lD(zo==lM>X<OQa
WHH119v;tSpCYeD+Gx%d|3mBEnQ<g*GUN*d9ySqcgZuw{_plly<#b?AR~4mazt6R?FZb05AURlU<c!-I6a%T6|-X5YD*Ea@iPqVlXdU3)k~C
{R2Ogn!AdZ2;p^p=kT^v5dn~shwSKawDA!o8L}8X?tlPzpRvN3%0;RK@rd%OqCpasc&xu~UD<%F1ARSOB%gm-^WkG*Ah-_RJkC>P$JX*k&vW
A6wCMr1GIEhz?+F3u0mAt?{a(S(<+ls<!J3KOaSl>9rS=)6jsZlpNe*Hw37-Z~0K90S@moVkx(N@fBiGy5R5u3V6^A6ztXXwn}TSYq=RJ~)S
rc9<fu@P%K1I%2#(<@szPM7|)O+(rWtEVwD+0vaUXL|&~-ex-02ucLCE>4X&^ESVTk?7;~Ng9CrTX`Mj#6zIwGSte&0(7r8n-F(agoY^#RzM
KtAyD3j!Ok5W1ZCiX*rr~L1_0;0^BhA=fhSR;ncjE*YgmN;;PW@jrM0m+{ERYX1SwT!$jN4j?zws`cSZ0&#|*EM(vqVQWz{YKb4#OPTnp;PA
E33l9d|E5xm4?I!lV=|Nj*iO%Ri+CaPidt;g@HKa*%OYT(kG@I^I~5eUFF8L?HfJ<Pn{r^6;>}4I^1ea{!c^=Oz?mLCE@!;>6O_x0CnI6mnq
xFs>tonlIoS{!|-l_*`Tm<Nl4$4TjkGCvRd0l{>0zmX#4Vk9JQd!#(;Bjp38P`Kyd|hhJ=ZOwOv_|GiC{i;^kj{Yf-O_w%es+Xg~0XpX%Zs;
u@az!5s}$?mBRox|F-GAvf0m;MzgcGd6WJ_?~>Dz7Wl<$YJJq1{)O7Lk0t3`+Gcd&m#<Ai!}B*kSdYS~V_4r_KWtdIwwH*55i|g#s%|mk^%?
w3}*!ytU-Ge=@REV39sjlTqx?=FnNB92P3{f^_+)5+ZEeA8DsDX8ixqmK6z{*i@s2SRD;RO$l<@HI!2(yJuP2rw%NdTi?uPFOzE;FiRY2e1n
uKen}@gxsdZHvfXz%r9!!0r!bAFz_je~YarJmIE(lG;}HY0dry+|)iavIK&&blWebn8jQ*QZg4H)CUWQmZ9=@x68(DQA0*n*a#pP37vvh(<A
WXdH40q^BztJeuAJ*R6V^?VaR_)$kZ?G)qRVIgzQGpLYNTwz?>C-KiG6jZ0Fsej&B~jk84Uo}~F7!~!5#)b;e-@W+i@}XU*fh~r2UX2&>9-V
-+rLRtFDx2Yi_dOFML;%eLEK*RL|Mb};Yd;_F_v#;2O>w0Sv8V$M^5bE%a!AdR<QKlHsJ|C*wd;$!{R!m2Ic@Ls-a~&u1I0#aC7Wk&!OYdb>
*s=;6&n2z!#^!9^YXhR9;y#v!R@ZB;R`{!mhj-lo=m6ru-z&S)~W6>Df_cNG_s%LJvnC@FRit{_?>CP!P(#!3LGxBe}2>7{_l2WO{y@5_OLu
xj5d0{s;_;`}_Sh+PTWVN<i|xpf#T!7tE^FiOBKc@UXg6Z4FpZ6sfCem_dO@cWJarmA#`%&Dxh96S9;iRO7XNCq<d-9Yv3hnm`@Tm<KKI(%z
K`X4E+B?V_i(+w*Kjur=>(4*8CKl)ACRM@By+2Tg$zjaVz1F88lA#zzDe<}wrSx(u9}Ro$t_z@JyyYi`NgejnCTY%IDtQpI@dtU_E6v5%-UL
meKoRs@AjSq-&G;U|1#7Sf%huQAiUziOs-fL`aQ`D5?8o=<%Zp+W<|pkMKmt^nvmPp3mJtDriB<q>7SM%Q+5dHTa}Ku(yn(6c4@GCh22LZaA
2pm1&q#tl<&n^{c9p{j-hRJ>aCNAH;;*={|sc;~#}+2iRo<NYK&1m$^~2&bWQ<Go2<y7kL~i)2wpNX8o;m1As5ieX(|#1W#zzEGiPewJ{Y{!
YkJy!k7&h5vHil3<^*Nu|`LssYw+y(uSvczYBLIBX$U`Wv>Ki0~T$9j`0-1-+L4?0C<3r^HIW&(|NEt^K6_;R(<r&#MNoS%*N~F`tw)Vw-F*
`*8PMH+Pf#=^o;GJ;+h<&g$QzRgm?DHma_e(S8b40J>iHBy{$L&)^Mu&Wf%Yg|N}w#pjaE12UV7{+dq{1P<CZL=iwaT&0w%sqGsfXrGV}sLn
S?Te;j&IS(Rga5J=2fO*v8RFy4Wr5GEf=whN|n5V<#1az2RNz~((&z{*pdU~}+UdA7-ra%ZZnv(qt=hS)tGh}?D9UMa9rW@PbX54!DqSvv=%
k6xKz!0>#EM@&7)#R>g?IF>5wtH|r4h%Q@(ySPD%ei7YR}%c*v*Y{gww<&I(4>AdAWe)n-nWVp4cG>7owZs!M}UQkw;RxxaS*a4-!SHogNN1
={PRo0;Sd+pX=HsoXn4t~zrp9}`D{w4K<jkvsZFt2c~D*$wLF34u#NuPF&FI}BVuTr+g|@dhCDpkpUIX0@sP8^BFA^HFTTV45!=#4!zn{sU5
0^Oy&rig3lcP1(kt(z9jY1KPjTDCZw7mBuE`(QGnJ-$c-HtFT>_QThV~zOunmw4Gtl7m1Lhx+h@aXnqmyJh2`bAV<}6$J&=D%e^X?RtA$Xf!
^6C#5SKE?sVx5AU@F|AX<Sa?KG|;Gj%)89kRN^bgw5kMeduGkTo1h#%8Ik5~i>#KGU_piAJ7KtYel#cfSP?OrDV+<0woN8@ZfeKnIwcKEwJN
w9y#jL-Bs{wFJ&L(Qh-2UUKBWY%7ZtOe=-{*x!TAFTP9r1aSBK^^Zn8pjChKK{-T{dL=6(1*xcs0Q`i{ZKbFibSR{kFZZ5=_uX@#afpv#g0c
>$px;Jp)N%1Eiropu)`>C(rRg!(9Z0tf!CafmP)K)mOg?YqK|aBO^U6^m6}M1Ebg)oyB72tt?(&I;mh>KI<gFDOp>H0Qe)RT*AGN19V#o*o!
xJ2MSihcB)yE88K^S?PhUbnoD>n##q3y&BlWh)SK}$RK!02f^EFO1q&&pcBqj(!uO9EWz54-EzeJZ1Xd1Hi8H1nf|uamUpf=Tu}hl5w=E`Fr
S1r@mQEQN{dfAm=T4N=4vtpOdZPo64x@5EIu@aVODDE;Qr@u<!R&_i-o3DFGGI8q2Y*UsFZKbE)3a0j5@T246x+_q&50qqd(ahG%F^AS{4f0
b=G5cE+F3WdBt_lH2xLHc;xLDYZ)pQ`}&E=@94Td(ve_GSc-a-2xo(f6XfVNO#1RQsB@DnXK{ZkngQ8rfzasyF^**0QTBl=OOnH3)VJ1JUtw
Hk(A2}pds+fTYOI$@fNjfDdZ<Tg?vB;tKA>(i^zQX34WR7<OaGT7UBGSxe%$1Dt@UaA(}nnIwEb4UNyt=HI}D_F88Qe|OFSCu-AXaDEt!%nY
<R6)9}SUYQ^4W7Sf>ld%514^X&VM?X%tZR@|R;K{fvy!HOYoNlEZ`?7rGP;eABxhMSFcwOPXsUq8y|Y8+#QmOF)63&f7+P*5e-1HI|$mXepy
SQ73<j8Ns53J{a0Y^97=mmC<qRR{6^a{Fa%nYQ3fqpeZ0jmZ_@=9D_}52uw#6Ds_v0`)vb5s89liqSYGb-44k=Scj|H3NfA^5&BwOw@5N7!u
(@H)=HQyX${2v_z9T6njl9rW<_VE5e-TcueT*xos~rne%D!6A>~Ii+jU#lJS{{-|1aqkf9(B85Ljdw4%tTT<h_EI3@Ruact_ho&_NXw-kAmZ
#nkFCz%cMj@)u=DRHS_zNXQ>WDx0BUpqVPWSp{MMMV|H#elSt{9s3U`-oTyh^9f-GeF;{d5~R&glFHK+@7Wf34%Ad{ocQulG-F(V+rcR|y)9
+-bvu^_Q{8ReDjQfJPed!x#N6>jrz<-f+%^pbMtpdEwhaRs7Uzulk#hxQo%rUh9wQCqdseQlm5K)#9&0xuIjtW6>zCjW^5k>t1U&{ihCF>m)
U^H0=XojiRmn!4RRZ+qZHmyhEDV_DG;q?N$<Y|!x>B7T6pjtA;5j^P?kQ*Hcut_XUP%A9BJ}(-IosNIjBC)KZD-$FR!Qf=*HFt#SR<MCfTW0
c_ms}58~o9dapzZvWV#{oTL!tU*)FF($4bfwY<8IHvFc~k><dVUd*btbAkesXU1Czc{}o}F{F9GY^2LJ4-zZ#xl`l54oCT=p;7ClROlaG{v~
LY|CcR{9tprLJEO|a5B{i=+HVP*E^&Kf#I&i#ckVn$I@ew~f%jBQCU<nPbB)iV7z4IFlR;{qUCfZ3lGYAwL?zI|ennZuTw@mLw+$+J}%Yeih
EygZ=U%HeF8s6vVf46o+9wvch715MCXe3i*tuK}pl%G89ND$~EP%x}qX<QI<bF+`Bn&k1gscSethA;hkD(UzQ)svnwj*yr@oeYdV>d)89xmM
!}4}~R)#Psq}bSTje3C@C^5u*=UMQcn&?q2iC0#Ig$)-T(Lf1)^<bzS4O5XFO~r&_iD4PP%jm`lt!LV*F0=Yw@K165hR`wk#VR6S%5xx&O{#
ZSX$t?fu`+gg^@>!Qs}vZzhKR@uS)0S&C@K|3rP00hrahX5V~rEIRqbGWoOCf%L8^mPHEVEcFcf5pUT8V=WiueBEhkau*%{H{r?-9)RSQm|g
ofa3GB6OH`@Q-5)m<wrPwHiv>=dxV_uBbpwgXsMh@gBU%I*Lm@6d73w}aX>`KLP{bE4(gwzd!R&D2pH_)T779#SU?lJrzKdTYSeXdI0ily9d
bO&D~o<T)iJwTcd`FK`g+I&nCo1ER(@`}P3$Dloxvx<eEGkw(vdgS5z2D~SE(f`FBOk+cZ%iu`{U}=8b^>HaNx8?IacDAXtiqVL6GE!p}}3|
#8^XLM$kA`Hcc-a;LIJR<@9a;wdp^D;+~a5OdB%nV!Ijt16w&Ii`POlkKf!A=MW)WKQq0W0M{isq`uY)M!0wbI}=9LZe6aW=6LjIG)(FmDmQ
A(xIY>!l=K(cau#~K6-i35kj=O5Rk?1-!(MEtMB{H*AUmDsyx3EWaJY?5z5$@!oUJf$zfoO(hA+(I%E>50xa2V!Lc2V~{7WX^)_s6YfyEiu%
%|uGef;r6QxL<SltD(p!Tq*JL{DnK?TDJFfXBs2ampwPdA&Ed0k9a7v71JPy*^GXpGcO#1<yqaCBS_V_|h?TmhsV-;X0^dG(L}0UV-2AHa-D
LadMOr1<{JnJyHcd#r!W-bxfT7awMR~tjS%mfrM$}Hb=2eRWm=+U6Dq!X_D8PG5FI(vD4QOYEzSDg)OJ@OCfrxvA45((^`(w8-OZI`<W>=%=
LUFzFmh&9UL_3n?3&0e$!l2IbrwM*aE)q29`F+?>q+fHZc}?Y9Y=L|B}OBsVgK+L!}ujk@?L7;^08i|27(cYJ6<v#E@gnUb<=Boi=eQEa%to
B$<f-(Or9&@q)BM17R_4J6IZy52P(y`nM(*^7@&ZL1J(KWF3UqSEtRk-!rkO`!GQo2}sLN&l56f_3XQGB>167b3OeCSt@s)uNRD2S`*p)P#6
mPJ^hwtJSzB#xgYyaeS8H{ksuEt`N%fo{U|lHg}r=nR5sXIGX-X0L<CSe&f2rg?Zj{Be5$bJ4&08+>(e%|Ro^Kw@hM)=fbJw-P${}J*+~Hye
s5*jaR;wZsUc`teYRwQ1b!v;hH^_O<hIPHdpB${e7M8}9%LMw$bn3XJ`lxZOOlccx+c<3gq4ZS8|6C*V})A*VfDzArk8k{qaRos^F3vwcMIN
CC=lODj|a-&-u)^GjbnEca~GG9*)$x^VHSpxojs)gp}oX8(PJaWn(g?6Bs3<#Kwy)<=i|tlz7Wo9K-kpD(6W|O8D}7a=&~2P4rSwj*yWCz(l
<H%CBNfSS*!*~nJcXVE0H5HB2v=Iz95Ih#~FtG*3;cMlf0Da-Ls+H$Vbia?TXOvB~8kWNnvV5EyMrd^rC5%Xob5>@OT^JLI>Ep`|TZIXT7Za
ZXDjoho;E^Yx132I0A?Jl-XvawY+=7V2;9MaEwLxZ!}88qCv!GPdHaWnXohgul=ZUG8+s;MV-30hwlGT(Z?QFFDiSm>PPgB@PKO^$oh^mSai
W#9O`8ai9}P^0gq<JZ0!e<>hPLQ93OL4VHa`tq1b+<p_dTl#3%SXhxX1}F4aUjvs@CPfPaaWr*QV>XE5d@J+vD%DI!JO>q0cy#Y3(a(7G9!0
d6}>0l_Bj8%MLAr8=)FI4xq^(W<2rFmxt1YKE-C<z)b63{vv-oBOyFlxnpZZ3-EYHlrF1gqb4cB?*37EQ2cpCl2m&x)>``SP-1qAW13Df)Lw
TC|eFCwl7qs^_6^i4kS)e@IvpQGzs9;CRYw}np;YKsaX|HTE&E;P~>O1#BPip@#RHdnFV8XajlgmqmC@)pC&c?Dih)xGK2X0kbCQ&HupdV`E
6*)b7wCr<&&JtXZkb}jXZ2e;M~`&{rs4=a$+E^cNuu81|&8rNTE%2)K@`H;Yp1~at}}-am;l{8LpL#Jx!PfU0q$&z>nHWQ?~|7+{g9yfru9I
9R4P;=@f1*1?p>CDw`w}g~BRUEiD4q0#TtSAULu9K4Hu>Ec*rn{wnVn^Q`w`%^&@}Ka^1J^#o@$nUB5|EPf*1t-q=};WMkbpc5KpXNzlO(%U
Sy3E&efo^5^fIp2BtF&caC{rJjwc=ld|Zi{C$*N!*Jk62z-;UNPY9NkMe7S%=h-Ge}04ewRn5|^0t)D~RYK#xeYbfhm)g&F?m=D7VHOvtC8%
q#;tOlp7>d6)$Qdu0kI;!G`yx8$m?6w(7e!g8j)*nwi-B;Q6u9A}VBA4*uoNj`@5l6hd!7OgUQKBQERrc=7`^x&~1Cjn<d3-ErP!W|mWNW<K
k&vKT)RuV|MRRv2x-_y69|K3t{rTw6=%qMR6BKFdndC+HgM+c(i&4iNXt-rpNfX*%TI7KVT_yLN1#^aT5dEWYmRwZ9*k6whjPI@`)zBK1lqK
5ggPkrY8I=B_L5nJ{mi;Nq?H2^R2zw6Xz)*tc%!p=@hUGOWGy>dQv$#el20C|f@>gmU~YfJByz39_tJs$CLb-gE01&hXB%E53lB{a<y#fQaX
D3mW{uiv~A(F$_gi1bWhj!~IhEKpmoI5Bk@k10E5$SZh2lPt8lsNl`tpO*N+)^v0?EN{~8pohgi7lDvwQNd{N@)2i}ds{^vyF@bM*%r2A_@;
|tboi!vC3gREG*#PiO}_(ooDdw?z?!q&lOM&#UCrA?8$Q%K<QeFBLVIVasYM0o?3%d79rf6fS^kJe2%{-4m$E%diLPQV-Z9N!cPJU2J{5KRl
~z4<RAXP)V#!w$c<!(bH!TWF9WLR%C<<363ebX-GH(*d3?KH&sNJKb-uoqLs_z4O!Qu-1{Sh%2W74yThp?mw<5MX)FT4Y!fme5~XlvPkv}6S
KGXlmAQzq`6cda!DfNpepcKf2ODq9shYyfQ$VbZ5mDrW~-U%5Kw%I-&30=~bA8zaGz6Ox$h`Rk)EFg7%m+(H-$22|(oggK=(o5~_-PIg<X(=
zeU_y|K7i-V?%>`Tr6hYMI`7?L={@bF5>K|*L^tUW~hcoivsUV0V$>kpw9?ooI&X$3yudqmr5PPnPb1pmpwERV%s)-*g45j6A21ooVNCOD*>
;DAI**OC6hMK%iER~&s~rr6*cA&`Z2Wq|(|djssB0S=k{oQ}!v24FZU<HbZ_1$jP5Rkc14MO8AaV7agutj`N0mNm31D2A6|hNf7Cp77`wv(G
SQK~`9(fzW-PvaQi5lf&}K%<3b%xED@($I1RuyCj3@8DTQUGexn!&=VbcY{{mTLKD#^KgNcAs-cJtU?H9$X$OxQi30}2pr3@)=^lD)n3&%_p
>p3UNdc&!0Jvg86B5!acf=Vw$O5~y%oXN2I60C`U)i{Lb0JOP`K8vWN+zhn4_(~xVwg_iTz@1%#=fHa@#%Iu1`_W=FI<q)Oh6>ha}*C-H35b
z`bk-^-2RkLS<?dkq!mx78T17Z#YFegXkIPN)+(vl;|*6iuM<@5oFVz8Z-UCdNAQSMHPD#2ZQzlk41n57hI{6P(%F(?{;TvEv^56*(tgg%tP
gG53)PBg)WUe4#~TG5jCScJ*Q@4Uc#vn|X}^Awn#5RR&?h4Y7*t?*J?j|5Z@B=En1%=&dE(9K(;Oy)lTy*O@G9P-9?ROD+zf6mOW0q32P(3)
)o^=y0qp~o{~*UQ78c*FrggCM2n=L&&+DVVSEbg4Xd9f*((g+-<YK`-K!wuy9M{N9gDeLOizpcj;K^eOG&VdPEh$hS!YVi(_3T0o-NvoE_Uu
sI4r4FRnH-lXdTU(TYD^Sg-7aB<k+*>VBMIXF;?qr=qj|ROT>5M)4LvCX3aKi+$#I&+NWUUS_@H8!zqA98NM`Ys&P?4eumK3vG@nk07@0JnS
hqeUbZV>j_B4uGq)x@_8(Dqf)N<kO&u03p9cbO8Yo(+?mO|)Pk(j~F%c9&7DI>zYuJlBkiWf~$=T<VDQE{q`2ihsWdibSNJ}^C%m!<NlyjUh
KIwtk?d$R)tVVhWq26JIv{mSRk!m`Z&{)~n!-;yAg_AZSa0r7ljF_gdE_Z>A({P!79#QFm;ej`oTQhfTlHXoqsx^+v-mHq0JtBFG2wiG1}$k
IftB7HZdF{0j}*unkqFxH06_q(()uZx(*0NQkjEl@^j+af9r6OnAz#9fZ=>nc#?R`BHL0*i_-T)j>REl+u)UY=3b3Ap8BfQ%7v3eO6fI^Lc4
cl2RnpLRfo*+CCpAo!38&n$EAOhBF@6R@0A)3f-(Xi_xCAQMP^nf0mW6$(DlPms?z`wMUd+bvc>S;Z<`M>Zsx=sLEgJLm!C!!K+<o&`fxQ#K
|9H>rh`<HU#}CWrN=4EMlAny!NXHt$m=9-c(|iMN=7ZMDUaVsxVYY{z>s`>%&-@T*GhPGevJX(4ey5IFMU^5X}g$M&U^QuX9cDddJTjz|TM!
|K4I?~QRlDv}hCV~1`mu=zwS<WX&XD!IoYZgOpgDfTiQpOL&J#^#T%g8%;9jnlA@D)u!g>o8Oz-=evlU3*GNKj0Vq{afKV5DIG{?U62QCoB=
YVHssn{!La{>lDYrhNIa-AM}jTM=HN_|GA60XTKNLVE`Fjk1-g=QFcqLPuu(X(37MW?D6qq^xvZ4s9W-SmfheI>dAI*?Wc>Jgp?=opOr2wq)
%lcxc+f&S6$Wi{axB4pWf3d;dakYMZJt#!i?IsR~hGx9NbbHiG%qiTaNox2+!NVeq2P>xGCf8BAM(tpQ6mhv&*{Y1D1$Mn;H95{)x7|0{~B{
;_ja7Ex>SY@(qE-^_bTjs`s=CHkh%={6wZ}o%CS9Pw~a4*3NkcJIT!Wbyd?R!i$*Q_9H;^R-t~hnz&u|hIT@S^$GmKFjWg1Y|1!9k3YKEe56
kqdPF_P8L0%hbujWv(k_w2n5vI`9;{NexHA?kF|G8aAL>z%a}}v~lSc)+N&0Yo{;II7MHPN!BimwfE`L-XoxKEEMD84fJz{5^aWHPGbb4fQJ
&;Yqpb@4o`#KLx*m~hI+@FOW6tZ6*DxL(0=ZHL@Y?@4eg`f|S@+#i8#Ugq-Rg0Qu)HW1b-%T>n46%^EpM?1}p=ZLLaF?%4DImIquGegCb=@a
cBUh|<?z%{8$NPd6UGHW2e^xXTgKU44sI6crFB<3J^OSuZlkUKoVY~@tqK&*u<}hy!>AywUV%g!3ZHP~s#$-#~m0-bPPdN#m(`20@KDSMW1C
{#dH)rusK)WI1Lfnd>%1nt%TQK#8%#SeuY!$(I+7Xkw!VFzG?ZL6Jv{hT~9juSZjATAnKW*ankhbDJ>yde;`)_yk>@nPB6$02EE`BYsq&dzf
;<BBg%3`zhS1Sw-o9&Yx=NnSI66-a<(Uj_u=ZhI9giWqQl=DyJ`Gl5LTaK65Wjes+idtS(&x+?!Dug(}bw38O>H~$13u{%>U<U}j_4_z(Gs^
RiID_Q7ReM^pHAD#^lnDEy%Y&OKSwH<InLuOO%n5b`khx?T7For-uy(INiAtKQEoWs~eC0Ho15lWQ&kWl7k;d(W3wvo=L183SsWYem@tZhkr
g$m+S;s&{Gcp|0{pMDAvYu!yT1P<hIoyzi=rq{KYyz07AVoG<Xrm5WKMqFy-$Lbu^Eb~d)ZD6mQ?jth^chr4ie$LQNki8&#ZFnXp59dnPF0`
e7Ug=hQDe*>{;FSpJ(mDsCBlBIkU=Oa?06>pi8g8X8Ct<z2Z)kdnvmW2rO}z~^zfF*pMKeD-@)mr(B!H+^%mB4JE)nksfo836C%k@RcL;lq%
kPrHX<RB2krLSt-C2AYjT71=M-}llRPoGPMqa<3q%OJ1|9&o>ER`*E`9_mO(utW&VdzyhG(V*4e-4+A^V7?mZGK=9nW+PvR-`)BwY^gsz(DB
{MBkrpJTWq_Qyv23kln$fa_m8Y6baFS24J-tz_Whw=5Ekr}!)(7~%OT-q8V1#rb7PY*a_d#gPrZI|%2iMx0O4q_+h=ayEL4Ax<6RNHmnA3?9
g4SPH)9q{>@hJ>f=tOYpn<!xyY(v0RLR^v?4qJwzh%MV&0|3_^{1s{L;M3^lU#EhBmLP(?iZTksbCLMtU$|1F?r8LOWJ{lGOjw%~EQYLlvzN
qJc9UbE;~(KSFf=ZIbqcoq<Fk>L6s&cNnp|FTM77%F2{h3FcoBN;D|sQZ|>KSI}sHPzct+r9Z1+gd&L`f&Z26?Vm2*BK|KPGLcYY1kzw7#M=
#nje)jA;z&aLmTB=M~r#Gu4}W-$eFNZtgs;NMa4_Y1J^Qj^src~{Emw3>1%Xn5PC)2hS*<3Qboe0doe0jg(R<N_UFzBgPfiI(d+Q*F$yu41r
0;+IkTT%u@ZIPL`BmpL+}g%8bURHOe~}2p1?A`GZM9ixC4ry=k4#|;(gBus@F3T#M=tk!OSZ|d|l5@FDHzGxj@8e7j(^eB5sp+$SB7I!ZP^X
6i7<x1FZ}2UqQ|D#o31?@%j4P*RuR7%AQ#+uK02{28$+@(<WrNtIJKbN`(nAnInGlmnBB4?WVyfTm?-@m2vvanKID5R<W#FwP7G+&^6H2WWG
9tc5ujr>377Kbjb^GH(5497M<xowQG!y6eb=iQm5!0Sy-Dcb>tX*1zz-l#aqoCGBdEHNOsG6N(ie_!$T2%8L6!sdfSwKdhQz*ougHda&UNu{
-*-?0iB&?rR}bP4C@6UJ=x0<IQs;UKqdw!6?)oLiylQ`no`V&4f->urG&jbIquaTB}rhN=<}V!>y5>a9&o$imUU}zQ`$v4StYV(G<u0xtjlx
9eZTcduE!&!Bf1+f=;dya65nqf4(74=+g(WvgW5gV;mJg)>ZD@ri=HEK$K%y2OmGCJy31mvg(RXvZQ)aYHa%B=54mZ2B-|;F4cv$QOaU;&Lc
uH9d(qd!xRAD*Y|FNgq}x+|2(Fi56}UYer*<Aoh}7T|4RB2VO4#MC@l0*QNQz<BDSO&CO}VTOZ4P<f{(9kj?0-V{D8rhh;BTybGq9%XGr+dE
!>tL?@G3Kw>xz^o7IS;4!M!ZfB1p7Ou_jO*mR?4Wy~+Jj^7?8)1f3Zn<h~!=$9Pb+1~@?Unm{xYtOw)m)cY2v-8AKJ$gR~#-P4@jZ$n~xT1&
Yn+CIr9Txmp58vw2zjQR6+M^wshGR#)Ec66P=ogBz_?1qFpNGK6umZ-^&IJbDf7|7o??#aZ!QHYK~Nk(m|P;ndMcy=}U@<5U>$xTlFfb?<Le
;x^#%fr5LN!vNuiyx=f*d^$Ecwz{T{)zat7y~ULy(`XY&8SmY%zsqS)skR2N~YHNyTLMiMzZ>}WDrjQ<L);a5_F)UR9d2?Hux$U?mmg%M<3v
Kg;zXNF5ms%`ZT?*sa95NFU6UW)CRwNceiTX0SLsdFeA`4J=IcIGG68pmF2dz0(%BPWRnNT4XzDiXiWu!lLwQUo>Dij?#a<fclXD9R}w`^KP
$oC;DDRC`(j31we59afNbZ`slRU6BHqlz7&T+>xHn>aiHyun#}m%lKcU5E+yP|^)@V6<Mtpu@syI(6I-3b*8_z+P)zvxGc>Wn9#`qm%bU-?z
n{>3(N-k0;uGo%~KjUHW>wiKV{2A0IcTlcpyyk$9F1_<byf?N#o;SmX!RDq>N}{WCDIsV>ud8-CFXoL^H#;<3gtiu5=cxkkI1uP)KS!maV6O
~9#q0KD>vsL|w5N<iD|H!U#m|3~-qavx&>8_L*6Jr1UahV&sT*G(J-syyeqk*`Jn5#?H(_JWiASdEszUay1n|X4(zUHa#;{w<+>;(7Xyx<U-
vPzl38sfQ6;*gNFf?WrCW9#5?z@rE0e}tMrbser_WMA5URECcT7)gujYli1JSx!ma0L>}2T$>}71klKBj<o3MRrRAa=wN|Q<g}f7PoU40DVo
maLth{X+6G{Ro|fzrr})TM*(?}tlwdZM|#_^`WFspVbLqLe%Etcp(J@YVZkyh&Lyf@OOHSIbPkleiwEvu=TMoa4&PiNbV}$FoH9jg+PHRV{=
MnQVy5ImMS75#q3<dW=h$A_#0+8=ja&_*rUk^$+UTV;kUZX|oVUauo`W#Aws1K}&j;`%YF9{Ylq|X$3O<*!!{S2(4nc2*G{ff(Y-zH!Thm1k
b<lru(>-FE<vS%k=DusJXlXFbBs%Ske*X}|$=b>qaVr`mKLtzQ_LL}*nIv-thnb4pofYX4&1o@!VZ*PsDC5OdnN6SXJa4XH)?m!1{6E^sL6(
RmqA0_-Nt+eN!2!}U%PD2uf4iWie7p^K<7h{2x}-0<aU{HNA$@h-)z2Y_rqiQa0#>v!#1GMzqhZ$gM4u*0Q%mP>3<G^=c|~3MKbq~cs$EeQQ
jy_=+=Q`^E1eGjF;r3rd+I+8iNvG+1;*%lBX!%@1$zd5ZDV&VeG+QQm(OMr36S%V^LT_JX4DG+CRZ-SjRUNHE(0y3g!nVriK%@9q=h@i1ly|
|^*4>=zsN)}19<7JC>Jd}X|+ueyF}SeDx%ogWM6AA-+h!X0HUNVRxM&}`-FTff#*nSyht|g1P{^DcNKdPU7Tj_uf8gzp+-~E`<&5Tqx8eGv2
uCrUT(LYnxlt49DE(gH+sEvF?TDw!Qyo`tH>^6GnD;Ru}<(-f+>wHWh#%4M1_(Z@w5xum=CoKj~J$S^n*vSU3Rwzhr<y|x6<Xpt@~!+H8nhs
9SLwhVZWy8Re4z+DrICS-qSe8WnC*8#<>3nh+Amj>0Hm=#svdK`p7JQ(jVm$k&wufF+d6Ji^tJUH@prKw8nG26b2_3Z-?4HDbiIZGTT(in+U
{OGhBE#_@}om?x-4ywS&#EWLl;{k?<fOwC%h+fe49N*sg&`#@>=D6Y!k%E=0`$s|5X&#6!EV_zb%K=$pvNy*fN+RUr7r&({x$HC70uS4aG-D
@>HG&(TueND9h`nKyztV+vqB6M5lkPmxi`lfsg_`$r+G&>~=((k<<C7J6nDVWqZdv2W0OwY=tTugU)zhC-e*wP7Q3`aGKVc!g*pTT4RK-F<N
3@!7nryIer(HjsjGCejyIWWX9(OHCJ+F+OZyFTX?{b}HP)E8Y0O1n+Ni^ZVk9CeVrz1%;^gkum3(7&tPS@sv!995l&<5nKbt?fFk}I1w?&il
!+t-WnnjIf1E3VT4U7L)wvoYn2>46QJO9YMo_+7((#G+Pju#5bfi6c^R-1#E|kMtN{b_He4KgCP=UNaxF5J4UuHiA2F>68mn9ug$ODiZ+R?T
Z`J48oi`fyJ%KT_zp-WzUNNl5TaA+@K#3YX@*kU#Y)3;;L%k6@y*=4q=-|fRJ$b!M17R{Nl_Qo>vMUunW;Bbs#d~=>&yyu+o76QbGmq=z^4y
Tr^sBD*?|n}%d)x%4)QAPfw9|t(77L^0XOS6M+_%;wYXi@wAY5&P4KseO8+<;}OKN?dreP_QyPQn)QF7&5DomZoI|x_*GU)!)J21POfRIu4G
<&FO+r+~k$16(!Q$#j_K6^7Wo~R4|44C~x1M8f-9WOt_g{<*1B;$1_$4Al}l;rH~C~tm+XCOqAa{nz59bm|*VJX?S7jWAdW^R5K&bprI<h#M
g8$%dEW8QfRq~OUbb^P7JhQ~GE3BO3VBveh3G1f-qVH4#I$S3do<-Arn3<Xk+zYA^iowcM89KvokAo<_ka0Y0pj&wY4=i<;j2><WT*93cXAq
E-%W?{V|ZaKgv%eyfi%KB^vJB@>rY7#*gue!Is-z@@nu<9})a?Fq?F%%I<2^l}n1gA7`|JH0DflykxbT=zz<GG(9SHwf+Ts*19Z%&4<BvZwA
MkqWKYb$0j@!R8Ag*5B{$LM3IkRE|ei5tmq`!r1F6b{$Hs&S+lTyDMp>nSlH$^-a}V`NzLMes()<Jg2bE;BJI3pZ*tt1mif?{T@)f6qfsCey
}yH+;c0jD)o5!g9I6j`;x}$NpfYjgd8?o-ZIwz^+o|8rCD{blrCwKEjW8_HmafamYHYA{$nP5pqfgne>RZsJO+}5iuLE7LWUAGM`hJD$=3NS
X3(945>ucNE#9H&5u@USNgVIuIjUxqh}K7yTRz|sxs?&-?cW_KIlA*h_}aRz_P?3;X|;A1TW`AUsKpm-9O!q*QAH$)6g!woZNQ4OMuZ3S$-h
ziKD&q*$a&ZTc`Zs{7TxoBH(R%{XoO?2R~9n;I(ZAvYFELq!>7vcnikL^S4xC!HhR2a1yeBZ_V2*#~Ew5oBVIp=uM2V#A*YHo+0F#I1B>`PW
)l5lu#OoyDOo6Ml3yk@UK|6#ySfB4a+8{xy`eXnD6uds-!SB0)ty-JgD&fl_eq%TQcO3cnQbPym0Qbay;K6H67W_q@{G^`B$bd1*@TXaPKP2
)@1l03V-MBKu*m(X6{qcXfduBzMNupJA6zFN*S7zR7YJ6E&%pEa9VkKD^@#r7}HS@So@Gs5$Nm&NffZ`S@V>fC&C84Zr&4&jkp1ATR1mZM;`
GuK;@i9pEYgx79Z3MhxxT&TWZ9t%OyL0?q~It_DYHwEEdB<Ff0bfpgNn<_H3%M%IToAd_Ie#q%J5uGuSB0T5ld72eOu+Zw<oc<nE>zcf)hVF
5u^-lL}l-`F1>0f-d5s?Y4oysPH^$@<(6tnUSvM`za3*63o6lwYLB&CX98}u@sDO<$yDO=H?)$4ddjv)*4<<S=ZohJll&zz1(`$A+9Lr09IV
{{S&}=xn}Yb?Bg87g~TBH&Fg`1RBsB-WU?d3s(M{!_7hQ@P=(yf_2$JHEL<y$j0kLAFpq`%;e<hNS{Zwf5DVW#$V<(ofH>F`x<FxFoBkPt<W
91b_MU-(wSMXW>4_ePx$Q!Y0Dar77tq9TcQbb&=*)u%`wJhQ1`UH5B3%-mR_5*zRp|_MoCX6g{Y3RVuYBIBpChjIQUInwSeFUA#212AmMi1D
_aHzSf4g9JJd6WT`J5Si99|2{EtxbCs0dpcbf|K-6jv^Gj-FB(=qL9(z(o+2n4%fF0~eWyj$PLdTW0EqvXT?oR8agm^aVI+2}f?F_Q*4J{te
E+A?UBA+^Nk~+=P`ujY)d19O?6zYTJZPG(&0QFn4vLG)dOMaKH^El_2D77GK9R>rT@vL<3+hvu<ln?D|vIV)T#T5Y_-1-nu#j@jq=;&3;QFK
LxD1f#?HxpYbfpIs<)`FXe+Y`FRJQJ{WN<3>9YeSsc6usdy6Fik>3n(D&AEnsk2H&5AL71lSeSxUH5rcU<`f$ynH}H<RW3Zsl)SgZw(HZ56;
6?4mirA`!8tlFAI*C{09eBhYipan#E+w+zQ+s~25!vrfH=F)VSmu|Zy>qiy+EkY7_Z0<b&?u}%mC9=4>=fP&7P^Dt+kRX?^%68Hs4C>LI)@D
)`BHFLJG6q#?i68fX8s%fAz%Nj>Ey4)xLj@LMx{#zd<z&NHz1rLIX+Dr^<J{ExsOd0t0ghatKI9fXmwA@t6-*PPNJRuDOYsZy^GdVzh;T4>s
v`EkiK;=ec9ajSrW{M5<7>lG)5iPqYS#VhV#~$^953KdSC(N#W%WxK}JW4jn>`{Qfi-YDBzgT}uN9Bfhe~IRB8A>0JRN9%69)8r`#yzDC6+a
zp5$}ORC9AZ-UlJ@{oGF*HGK~yuQ41uvRAet6exAw#cnzwc--*9WY|`Lg{$aqw3!s?YmMIPQ?76+Y>AQ)(t;dJYndG`5CCe7CKypVKb-h|@L
)AyG*2Wm>8o$BA^H+6L0iAOH2wGVlp6Qg)?D>Or%EBdyu$APJ=6}RI6(ig)97~b9poB$ZtjrOZrNGKYJP42P9FC_<$box)hQKyKWU%jL{j4e
ZQ@CO+c5d>I2$HkBmb{8NP>a~-!(u0y;YR)GK7(Q)jZyY=I0-!RFhy+(JICHlH9$b3tJo|s)YCn~LXWP_kb7t~g^CDjXb_2k$uP=ihyl)$=B
vf~XX~hm%tWWxa$wDou2dh-b^_49N03D8XvI5QY)PhVysPyb+r06rxQY6zT;*ov`S1=^i4T~CXDRUVUT!yUr<D;C56_0ya=m$GF`Mqbp_IBT
AK^6!J<oJU7cFeZmD|MB#bj6?gvn1oP<o?V03sE0i11%)Pz=YtVyBz>DFP9M^G+&%<XwHQWGaNNlI1ZD)|=$$znv<WT|%Nk2Qf0+2}RCQHTe
0dh}LyO|M$w<<-TaW=QPRr;x%ybQR)Vhl}7BbHfL$@K9AAkFmMqfL#P8Ty|z!ijfV`080TlF4NHJ(kU?6E-g64DR6DJJ;rrD!oE5iyn7CL>s
o!bc2pC8$^>YvN!mp@pI7i^lv-q?Gz9$b@we!FF^zZ2;r>Twc83k_1VN{V_^??pTvNNQmwyk2r*wtkZg_*IDB6)<>f%UIu^{c~`*p@OW9y)?
cl_*-%jaQNfdyq~Q9U_4z>AA$Xh2jd_BV<t78yg=fIZ}<c8Q325@4R>2iAaGVfC=O8QTti#9bCN{@dv}1qIMk^b+T1=Q|nF9#gwFG<p2rcgI
&_0E0Y_~u6!}^s%Q+J2v=h!9T*9IC*mi>hn}aibnYM00_-kkOsDgJdVr8OZ+1c&{|oI!-_IZ@0%R-S%tldQvV($a?>z_*?XyxR(P(S-vJthX
VsWRP-pj_r!?Sd}FD#^ZfW`3Lgp|9#om!Ya;3P)dLA&!5PzZ^w7O&~P+lKiag0?5N5yyI&qT20_pzf5(%8rg9Xs6Y86g_BMZyUq=8v69kGag
JEtgLslOxljZ0+2Z7w9Jy00J$wY^@UlsOzz?L;Co$5_sl@MgOj+;LmsMTXe?lR9bsJ;r+ui@h13-0htkr?Z3uV-sRc6amD8pJn(+9n;E90!7
3%g<|3m=IbeZ(UMZ9|?wEZO0HEJ)j=S*C+b6-)>5rMjC{SDwH@Ct`Sg!qZr&U1?i>rYZo@&wDN_%vGAyy!Jav>_d$56NaTgiR&65M5a;M5lV
v35Gr9ha|v4EpKNdA9%Y``uP>se>fC?mj%IUrSOOnPe9mY3S-kD;QGGNkdLG6U`CmEGp$&EC<e{ngqxxh?H^2;y5nU?G{tWTqAB*z$QY|V1a
u82!m%zHqtL1s97T}*QoLhi0&i)jGfJ>68%)vgR}g<d+7!Osg(yW`_t{+htunT+a+H^pg7tKQ{>x_!R9wCgFj<!IW7|#hJdCx4l8iV-0ng72
jL{G$U~9%onfn)ndhV<_&wWo0?Xno(h5dw^INZ7V;=xKI_{NIDx0TTK%$D}+6&ye-7SmA+iPg#r*#&a$%=Q`IX!d?Vwl%POjMcMD!n<dt-@T
v|7KDCLx6>j8I(-KAXI)=*osfpK_yLrsN5=#=Z=U#x%a=s+GIBoN{$;~-Op4c0)Diq^<5=JK&6ch=HROstWE-K~ql$<hxDyWUdPMg;Zs(t~R
-h4hxJS(Jc&DJ+x;lC%37L~n1o_Nc*Guic%Vxqc0xovM5@J=kdG6ZQ0mQV@0F+{nSY^oWFd)LC!ct{8jcz#X*Bu0P)I2L<dftk~(8FB8LUkj
7P`{I|25$(S`@qgsy%xdoI-h_-mj#A3X9d-De`#t#g?VgE6QFkwuh_}(cY6|oBwH5j?H{H<PI2~X2g=OgeQRA%6okh6A8+M>_5^<+2O47$g?
aY1QH|ocfQ!;Oe2vxYWs!u;BVDayxd$OqBNc+rTV;yDJ9UdM*@ZV_l^e%>q#*<2hj%V!w@-w{M^bdZ>HV$yKV1hDICeM34Ujes!3K+tx%`|;
Qa`q(-~u{k!6>w|a1L&KwGY^y;V^=D91UR6j685H(dcosVmMc15&QzSqSk&*aY+004Ib-eyaG%`;T-rIe`rYi6TKGv_}5mywU}`?ZmXN#M{t
anqy5v8j#_%z95qY9)5yt|H}H7=wKsb`de;~aTgIo6&rObahG;<#!HMtyg>Nrrup2N|-<0GkYnK?|3J||mtSDv8;GXJ-YL{{gF1{YYzuI5#`
Yv2^Qo@gA6;pyxB0sfU6zUzqZX38G?#$Fk(@`Xrm?<1sW$>tRTs#7&@GH(yJ&5@@pBPisU6{j$S_ByanPupI-f3ZE|HL^JXSN7CC?pQ7#2k#
g;Jq?Vn{6SFb#KtzzUdHKymQ%g{bV^sch45wTBaeQP3X%LDkd}DCAvf`6_C9fY*_u=B!{jfFI?1AC2&nAMwRPKX~y|cRI|-9uCNy#t!Td{5(
nZht-s|&^LW?UL9w}M*g4uz$<txF%@{w+KjA|mxaRTx-<F&VcdX6h%^^DxvB!_$a~+q^%RGPgL~ca5x-$aYCqkOyEB1C&*g&6$!yNpAGzy}0
>Q28U@eyeeSYvk_Y|6QWvaa^dgqCTgP^vhpZH>Ta$vMw6@apNFwoLg#6sA;tFG|cF=t7sDRzMVy%Jl)bf}gQJI#@mDd2cO>mtTsR(~Wha{2k
~(tEK{^7J^{$f~Lwh3lqxTPjdp2q-H>9@tk;uv?wtA@TX1rytmkIk-@nit<*#@m`){eUGwaEJw{;dUeHrB=7PXyQ-8M{g|Hh2D%Z9(KZ2G9N
F0b#3Gw@2*ld|}Y83Gf!ekjsZ#n^nSOFv+70Ka?J!X6qZaXu|8^}Bhls2Lb-K{rEXL>Rh1}H_nUg-FnIAhHxMy^INQR5lK{@szcpx-xIksE=
j_fsu1Pv;#a7)vxXFe}H|E&wb{1mWA>?tFG#!0QI(L*81Qzb?fqa~>=z_|!`ld_iaVU50hmN`6FHxVi20Aaie6*|?2l(%Dj4+7Gdu(m{c=3!
&_9KUm~e>=K@v1m-nVeUwQnD_sL?&rIGj_}K0d*5OQ8I24o_>+CgOb0{!R!fIZ-hbc@0w&$ThrmjAH1Zl6c_rY<|mPBAgXrR5dM{-<ODZ7_7
15EuXHfr<h-*drH`kOiiQasNwb+r=2xex87Om+cF^@<C(vbLocfi<1O9Lc^~NNhYl*qLU_M4wNOPV}W4vk4eqcPhH~wvXP;?Q~Y;_>S;Xp{$
(c1c)=mj<MXJ$42H>9_$rTBb?3ekp>Y!?a(!4g7T=scBo?pL=1p|@o>CTEq_3AN4%P)PZe2f3A4P^i{pdK)ZZ!n8C$(7he+RSo#YK@@bUZ%b
}UdJ5J^NsFVOSrrP-i&q04>W!f|Y`Bb>at;LQ>g;#leli7@c?6mXiYps)&t!Tcs))?H$+f@(0J#YfQ|eG~(CUG)pP*E*NOWD7HzXkPp$w9+Z
5)*68eM(JM@2Dg!*PnlMyQV3ihs`rM4Y7ZH>_Q3N568){<1Bl6uO$EJ*<rn;f8kZmBzo`LRUkK!@ge0q|O0>O1Lq^Q9!HvH`>a!Vf*12XE4H
ojJMm)Vl=@U{LwAmis;O#+^%IxuD42bG)PL}Rpu=Ubn$$*@K6>adomLIs`JW0gu0&IL0II~|E+=r-BHa!Lm16byTQ;tVl?j`qI(T%$k+ciiv
b`eD!{u5Gcp}(({{A<G{H0lUt8YJAD+9799MgviGQ1_2I%$E0OOO_1BS$DUP`~|8EZU8XP3QY{T);=c2S~IW<G4zo=DyV5Xs^|kW<u6QY<;H
BMNp&^j`VWsRQ@gAW@=o949_m)+d=298JPtjrd{w-sYz_Shgbk|c0Y!kOH9n$<4`{nNPIkFnMY{oFv?f?%+I`%-_>bRZ;m55wiJcxC)7usl^
;(E~zvxwo&86WfQa+ZdYNZMvc8jEVVN2ICKG^OR`JwVXcp!<eH9^tBF=y`%pY^a!46}#hw7O{-Ulu6kzm|@gzW@cW<TUQ?60JoygiT727mi>
*LA*KrfvU1lU^$*42(7?h%UezX#qmOq4uxtA2O#}s?IdR~5%A2V#mzE*Dfo*9&52?W24LJUp)K2SV6s0q15=3PV=fJ)HcfE(zUiDCV%~8oie
Q9wJ#EWzQ+Wj2&^#n#B5|UbrZj>l(D@@!6jH<Fb9B(c#7Tf78=aZyUM3(nXgOJ&Bd6YC!sv-sLy^eyAhMRJ1ve>`>6F9R2ttHYqU0&MOsl86
gb#!rBBu8jj6G=D4F4->v*@<e5&{Z>MY>}G$^$?WHQd16+8pc`SVsgnJSaGWiQ!4+s(RAE$SdvW^fP6DehD_==E)Kh%U$06@^ncjj(oyFcC2
M&!wkFEL+3)&{+`(3;G4MwD07*uH1r>_#t=L0I#0cx?d+z5^R-kWe0?&DVA%9^dpvQ~73SX&VU!=LWXiV;{-suED0CB`Gf}eC9Jm2Srp>!Uc
26ddZq0k@Bg55yD(pbd+E=uxgfI6xBI)Ve9%|nU3aT(C#FO(bfWO+8rD!F_OH4Pao=uGTx3aJ=qy?D7%u+a1Fd1)(WtvJ6KCH+0*{pe8NnDq
J?!DnXBwWhstGSchbQNT_BOfGX0X+jivX@4Ovo+?<>nDk96Y$W467$i{kuVAwVOQI=ae?u3d@<L_I|aW(oHuJR{h~KW$Wq&`JD3_n9XhkS^x
Nh)`GDfNHt<fo?{RghA+l}}1#Qmb9Nk6$nPhhbMXH@12~Q$;$=k`^`hJW9YTsSDEVcd})Y4wOTC$5iwC%0~Wa-a|9Gp1}gwI=%?6oqaIWyw(
SD~n8)t2AaZHE-{jo@Dk%b6Gd<D&7;t<7nHjm2ML-#UM!cAw%U8wIjMHt7YFPZ@GNnoy9*G3TkUnmcU2xlOm~*jjU+e8}<MW3ren9txYAGv3
BS5^&Fuby2lOPRwy07({aXD%zapCACh?LiO51?{7g7`oT%v+1y@!)#j|!Sjsg?J+3>@A`n)B!RmE<lL7ZkqBYdl5MPWM031bG%~3alUJavmN
Q3aHsqtu_jDc*vOxIsNJUPE6A3ae`tb5w>!DtQ>lW^01M^5@xJr#k4xuZQQ*pc@yv$sa~y^#|J{~zx3ViaVb2K}KpCGnnkCXZmq<4nbFLqGZ
;GIgL!OBvbca^=M71B!L_4cIoaE1(*%0!KzIlr#Tz<_2TV^tpj$<@YqFW2vk2=4{pNzqPgMxT<+fK0?sKm9p!aov2fDFa9TnPk;K9Y^r7#Nx
(er$3&Uq&i-*Z%oI6{opKbLG>UzW=6=vpV>rSok(Yo)5RMQ?*WE@J`v(k|=#M#Ft{P1`o*T3FxtrYOlRI_9fIM_=$-jA$y)%^2i!64`%iC+v
ub$j$<T{7$`1AUhH<njU3a5RGA$HbjyXXbvuB>4$`&xicF-M%?2D`Tcb%>aNd(+w5O0Av-A+xJ8ZjQ%F7GCZAY6;R9d`G4pe`jp9f!M2&>vk
}4KiMZNVfMeu`|b4@bQhhoMS8zf4p*vNJFwY7Pfk&OOxkppM79cQWMqSh{wOs%;A+2SBAxS*KH+K2?H<8qSeTSfGIY^y#ZmUmeI#lYUfUJxT
=>|<EF<pxZ@N9;ynUb&cixl5Y;2O=9fxu?e@Ai^a!R+L!AWN+wXQ=56U8ql?M9KnVpDQb7-+8MU|&LdxPqQbyDgLgt#<TFvCp=9jZz(72^<q
yzti2^1H!f2Zc$sx%|`iDy+E@z-V*U)<o=WCDdB{CppJz$Yx?KektBgVplTXK2|YRYDVUUnzOYu<W;H7@DpPf3Zw(w@U1CH-FsD*av>`!ya&
B0=zuYe6DjiyH1(ft~sF|IcX6LuJmAuleq7QjG)t))Eo;Jc`BW6@?i+W(a#>8BH*|RLi|ARyRvkGxNxV*;#(oZ{pQ0pb;=*$K*r9t;rt3q2o
`FXUbzw8iFw@IZPP+bl2#vG?~IZIE|Gl?ek2CaFY+d%%&ma`X~^c{_9PjlM%Qr;FX&$|6-ZCU|<KX`hmKY`>@D_Y7h(Vyky$)}H?0BKt{ECT
C&t6Zngs<P~i^nxdcVshFl!GO0xji?JNn^eF=3m3Z-_%fyz#!plZyZuQ<vXI2+406B*fVRibEl71aW=S2<3+I5fFm0M~a)CT+4G`OR=+!e5=
)*@%)0YkB&Sbe&t}+jc?6Ob|dU_|ucRu?Pu;DB#SobLJynPt{a5iy<mCA_z3$Av<L#(iwI%S}~rm177jN@>Qw4U319`4(QXjdA-b8?7U2>?2
;;_iV#bF*KQBbzm7-mB9P)vrK_0A6=%xE-<!<Ff=GWh~=?7-1u<49Al!3kXI*8QYL6TsejHxAL|F#5)<pPGb5x<o=I^<PIXcfq0=eB^g0dxI
>2nyE&aZTK{z8U%rQ0nY}$cM<EgxUj`-PWH4cFu;l(>Bf*6c6+>gk=Q?p64@!)!<FQuvgv^5ARC|C6;<b+^1Z#4V17%!e@zsPT6Ihlm#BB^q
geMf8EE*s0KSNZ(SO1bWUkd(6n=3_{@^nGuqm9Y_S-YZit*m|GFA{&fBtkl2ICwHobPw{npPO^Yo@oW7qgUY&2`Jm)bGA?Cg=#%?Mh5M>?8j
K8m9-IDFftwC<2H0r<y^V)4&z6#cmc03ekO)umC$Fb8NRPK2~PA{VO?tc3Qf-I+`dimcLSKMFu}b+pz&<!GHYpF1#^K%50uv%%%9jIJViM_4
rk85sOv0WNaY{IpG8q>SA^fYn#$gp`>r@o$oDAcS819INsZk4WpNf7hg(+7=!NMK@d}U~EApOcXDzYTGjw~~L{;TY9t9F!i=k>k4ECAq0W$$
V%q}c-L}B8iDjg5Kqsn?sKI<p_sUOlb7o&hn1jL6j?=s&u$qq`pauH29;CT?{W~TgRD*?rQRn=91aSD5B1z;LTurwsvntYha%lyIio;m3h&5
(iq$_>_-2C)mg2(+l;Tt{-m)4u8P04lTKO~5fxS(7H?=P0=6TQ{JefE78)S7yGR1PsWm+hHrDzD^8%q2SUS>mAAV&1p!gUg*8f)6CP{!Qx*l
YMg(jQ9_V-li93pwHi=u?OT!%^8UhrAsW+6KG*;GpvVxO=^23gR(x~+;>6A;A`yYzX_ea^VX!A^t32vkX=q6pC+*v;_qUqsO%@KEct7ScjEc
(4T|A4}Tbv~V(_ULQ+BCCGb#AZf7zZkV139llafLDQ^1inY?xb#LNS3PGq+YDR<!lf2{Ae8oCzbetSVfr0UP~k=bw~H98E0)Z5;6|#vSvY4h
~$5{Yr>Mgg-^In(sH`-hY?p)9Fgd%LJ$qMX=V6SD`lplE8jo4H~P4q#DqTdcc`!1=eXRNqfOC_uT)hU8l>?OU(yiLU4Q!Nv6I_w&3kEd<Q6g
Adf(}0yQq|x{aPs;>JrOlDJF$|(7-q<WUB}r!`y?~3r$FEVnyPnKiAo$D|H>3*z~$o_H>z*jGWLt)bEH^)%+Cok&=?MeEGcB9ZEk5kPb-zS@
3tcLU_c1G5Q55WoE+JP^sRHHKgV57+L+neQ%$HcSM)emURM4@`2>d_>tV$7SPHl3;=^SJ4L`d7cua01G1L-tf@=-gR0P?!>@?5Q}j<A9eUYm
1KT-OV9xYEy!Em@)6wEL_Mmp(_IU(M3#K8hS_<rbcs{U$+_nbUv-1b#kHls!J`Y2PWpwS#a-xDDXtYnaq`hbbXuQ>Om_M&0HhmK)RwTO=IC6
%D;T9GVe`hG5r9)0fF|J!PpQ_Z(SSZ*Bm)$1+5ta^9i1eB+d#4yj&0^Xd2yH($Z0m5ktW@_V*;i|aiEO7C7W0GBh-#{k-u|cUZx5e5zds})i
AO=T9Q-BYTF>^FLAe$F)@QDFM&Lgs3Qu`xAG1S$DA07B8b%!v=a+qYyt@x-Z>+HAT}C%X(`X&cqQO>(2Zyvr=ce*h4UN7xkWIyR-X)^;Z{m0
cHny5BVZ^PIc{V^fqkj-a5g>S-QYvLb^r@*(r?%FWwKzzIg-r^$RV(_cPr6j60qqspvAplp>OiU^)=NdKxG!6z^yE&U?9l3$-0d0FV=uEBM%
Y`G){og_VTL^McEXE$O>YT!X$p#waqumtIS`^gO$)G8h;MgbUs(X+u>iuzK*Fk;-B+&)y`!_Jo24$XGNaHSR4A+D3_-*(mAEXi@9q-`{GSNy
TE}u$7BARy^sUna?a0&pGs9NeQS8!U<gO!hzisi-5}--#ZVF<y&l^GxOvj~V*h5wQs5H4$BLu%K*72hllztGEm_AR@Jl*nF<Jx@+5>enf-@_
4>)h($NXX^oxbCg38kz@e{#`VjYD64IRqJ~uv3Yy+b{30ze1{{|T7U6TQC|$!nT11wVws-L=JoMY@=E0@a6>JcJtBew51*|3Vc7A#W*l_l%I
rvMZD2mo!&tf)3f7b4coo$DRiM~iA|K3oeXg6mMnZd49M&h5&5(yS)NG#v%uwUGV5LY&1X!W^@o9y6L642$5H^W*Egiugb4GRUXyjwjcUANP
)#2Hby^eR37A0j4d)cZALICTrD|5RQ8Q&c8XTo4mc#(qm{P&{>fA1TK&l4whr3Z~Uaog@4@Mx;V7<fTgyd*<^m#7AB@#9Z(4<*%2<D@Hadp7
#?^$hL+Z-<W1b=X<~jNNPkI7Cj>y;WVNRgIYVn?tvz+!PTZAePA9sL}t0X*y#N}eOEO`{+iB(c&<%<<bL)M*Z!5~Z~D^%h^WOpb7=vp0~)vp
DPYU5ppTyKxaE+F=6eyD9%@mBXQXI-`0e_NoBkwGKOSB)2Y0z>e8y0zz|YK%z$1&$k9N-|=NgM(;~FQsA8WF5V1T%0Of!c_c6j^~;?UK$OhR
^zA=9y?9$f**NN&g{RS!X6i*tuSdd0j}tJ5~BQ4QAo_}zVdbNuX?2vv67B3<#9Yopdlzyz&3x*3UavC9|p&UNc~t2T3*!3Ec4lUCyza4Q9B_
eD6~s+hv(XMp_&HF!=}UCk$^4kW!0y3Hdd?73o1xm4Z_7VA6bJ5Gu}J?Sir#RZC3kFs%f8X}eFc*$Y8vfu@*u<`Ve)vhg?!6Crh<C)O~w4@k
JX55AWxCoJ(AB{OJ84e$iZccU#E`C)3s!RW?fL+P8CJPqAvBjR~F+tJQk-dtWm(i2E6oIi?105TJhU!~K$A2G#<6X{r7bWTgSEYtp@64H8fj
CeF$!DE*jy&0sUb;|&dB0|$HeR|Y>?)DB%v@kUmxidwA^b6F+81kRMWtG?Ex(rX^ZSx>@*w?%wk~$I_1~e)j{X?d2{~A8(85nI!K@NeQvoGx
V0C7C0>~F=PZ`!^RFC>;-_~887rNL#4Ca1IuXFJHrk%SX?4zS&M-m-M(*iXnMP13{mOG7`_&^^z(H89se1lZUy|nBZ#XF?OU)OtLK+fwt-|R
9JQG?{1Cl&0do8jRL(KslBVwWq46bQ#V>m9supEmYDUbQ}#ouA5Mz_}VWMw`8iIQ~%%{vK|p-&}HRjE+vm%k~7vFUMKFdj^ly$~$)lV&f%=E
th;WVZ!7%3kO8Qb48d%vkwry_6}aEl`-f502APWN%$g+HmTDv#*+g+{j|tcw9ypmTl7TWxw6T_qD89xOPOZiHJ7EF9n9;lB0XK}NyegCa~|r
7b6QSjkNMR2<V_4beohTi8x!8pqxuJ)>AprM-c7B)TB0xLM-i-^$J0WJLo$WiZtNHkTp=y%FUl%cZrkvjKQT&&QCM9Sr~|5Cc8qx-+?PfKR5
QMc9Qrx^Q6l`XZ6%yJzf73P*Z}O`3#Yfv&t6Z3UASUt;xq%yopB;OgSC@@x*{sRNI(DQ+EM43qlF@lk1bHQD^UJwUM};?(bY>|=O)bdO+Fct
;d|{P&~v8a7!IqLq)OK<a=tfNElm(*X%P1rJ%bV&0%mav5+T;N9<_hqdl8+^T~(pUmhfeIig$dscaswFt+9}8PD!7H<ycPcnJcUdwe~M_CMi
5;jqKtnZ%2xdTj)Bq%#RUW)%)dsJ685YlSCxugz05?+y)o{#^9wOC74Cc@u>@u-fqtOb|1}XV=Cn>cMgYAKO+Ljh4JGuBXtJWti(soz(Yqm#
^c9S=+k>OgsYeRCW1e?)#x~n_Aq0bo$|0=r5FYjd4f8~k<YaeG6I>XtjI#{AAp2z9Y_JlIz`RK6L}tR0V`=jUlp{Yv8*}xva}qM(qZb0rHk1
>7gUgF)bL;Yo^_in?mwVNxutF0L>vx8GI^wNzbk#^85(TWwe#F`9>oP2$c#@AWA1FJ^+pP#5w1CNX1_jyM~_Yr^;Y+#=#N-O%apG}b;$e}YV
Qjr3QLAt!vjoIe~d4JUfAu5oEx1UYNy@xB+~v;X6G6NAbEuutH{_&@1$JX38?#=Q$njPH7zseGTv~)(W^7f&=-5Hl@9;djcl8FK?2xw$R6^I
+Xh}KnhXH@Amepnw$EdC$(Q(@I(<rI<FJw{O1P5w+eH3&ZWH)nhpEIY^M$`$sMzo`_WA<yH&tx!bN>gvQ1V*k__rF^gZS=+{rK2~dFJ)GnJm
2(M~z1=TOYGRC3sn;d@0DCo%Z1P0bba;tr#_RrBbsLe5-dj0AhNFuH(j`lgo%o0=C1TDwdsYT}Cuvf|b16Y(P;PX@B#11528AiobaoD0K{Eh
E65Vd{IIcmKvKjv@z&Gu8>MP0#tieMu+#1;>|HxJ8)tcpERZ-!Dm2Y{y6@t!Mb>~-C-YT_4(l7#SjEqGROzVLE4p7B#B?)J9v9w!HF3jxoC-
W!8<vaFg-wE$E_DvKV3EkN`8D}2z?0&QOwCFP&{6JnAH6ViaM@R(hx7m14Ymlmvj`Za<i+8sQR2KJ-2Ckj(llvQd&AAkJuuq`l>H(GVJ+UAx
qi(z(YO<*B&e3bo=Xmp1Eky_V&@kybTsE9pzJglXBE<!XO1b%Pd@N9!qp$eO+02fsR4A=#$(buJ8}1;qI-GbF4<=))BQGkqk~FN2`8R(wVOL
2AtU1XLwe}il#&8V7cF7F0^*{iI`O%`GJC*^!a1%7ehAHd~r|Mr0NWt*T0Nhq7Cd@z3kvqZ8)0@!13RcafPPk45x58!n@;Kf8T^?*7addvn&
jgg<jNbU3>wXIotKbi#SE<Y3{0>5y4YbCX(~oqq;(EKmqbqmjDJhA>e{`RK;M_*H3^OleWZEp%zoM66VTHa*@%}I)M9IXUEt`r^)-*Eg@Tp^
^MJJzJqqMd7TV@He5;nuzp2{W+m+l)lz9gapCZq5*PF~=7vO$a^jS{R;lqPc0}!Y*=QOt;m1+`*R#aQ=jmvQQ$rTEeomR5HC*h@c#xE5<rm@
V9h+1Rf|fr=+}4jgRtdH{!b0U4d^hLGj|<J^fs7;mF69#F+;Fr)f9$2Z5r4>=?tcHt+<I3zV6cc@FMH)Q%Ua~)^(~3Rg%b{Oko+Hi)n(01tb
lX=yxN`_rsT_%Akyx8wNFL)SH)#YT+uW<M0&Lttv}pm+t9vM1sy7){qgS&npkO-pKEwUa-SV&5=qCiPSJn$>biJT9{SU$W-Bq%WbMgBU=~~d
k9e1gSVAO}O;EK>#fED%LT5~z^r?CjsDwl|c&h?R7Jh&~ahq9@Mru&pS9%d7tx|LUB7X05Z<>95M6lC=9HVk+U16MWK>DY6;z+3Qe_cZh+jC
n)zGslrrv;C2xrVzcvIfQrYdqFGAuv<UF`ODdGHNI*95cNL*pqY_;L9*mgDkTu6^W@mN6`GFsw<Z$`m+s$AC#2CgRlbI8pqyk->la+(w70ZV
*faG+)I)mG@|165<oeAscp|9$=Ouc61oftnHvm&^0vj&dvnCn$ZgMG7$LWuNs7Hr$x0(Z&fWHc!>{cY6*yz4xGGDOIW(1+HgmeSN(Zn+&EmI
NDl|hO&fqwMAx*D#Bw~9(p<DA)eI3|`rP*1~NWn7ds}{ivBz5YyB5q0@WZa#VZ&My=9qDT9Q#q<gJ%d!x<Sjrh$L`^7!b`U=WwV6lY!UGdRx
6_3PL;yofM`t9!>lfCoYrgZDETE&nTG^tLWKJ6hwddl9p{nZt?MJk5J=zB2PstGx-~>(6~=-e;D_wMkf{DMh1c;dV3ipedWPP+q85g)E4B%G
D^z~YgjNF*)1=_;<+d)Xg=I~(^z006%-Z<pf`Hb)k#~H+8Xm|3^&N$lN)}`n*Xt0}Bcj*(upe+Rr&*CmQ?)2lI>m^#{~C*%->C~+v^ior5bT
>qs!_4%*zv=l;(OvK)0r;qz$uC!a^A=TynxJB5+nEK?=q+Hu`^7vH3N`^aP?8k_YQp6?5Lg-sH>WwA$H^PGpHT9`iWqjNB=n|(vd(EPQC~tV
>U!uJ!NqJ+{{|B#*G*3g)|+FhLH)t{~)e@_?6Gf!epXd{VA90n=M!xLaE08Aq?PUT8~xrc)>^9tjePkhG}#@(ftk>B<vcDb@&hPER-K-(@|M
JK9|tus0Jq-e=j052xW3CcrjO0qlq~h!dH?Cq*5vA;Bfh*B6q`x|8Jhjm>T6lekMPVd|HHp1KE~M9EA|}!BAr++2o3U#no66Wn8#kp<^Q#uA
}5CG#5_6wDMt7cx2cz4A_w=`c<cYbKU!h{s$yYqO4xixY^=CspwM`Je+NO`6z~RV4R=1yY40xlL*qUere^8bP9~U7q#ZD)ixdsM1XLCYp(>f
ZZQ}R#x6~hBc_n!E$1&QkO9n!OZt9?iO?Z$hQ_|*7B0h}H!Mm}Kak9KY&-L1u%s6{5=h6G=Ni~7cVeFPtFCjX(v<jb5~n<uXb*Tb3;PT^g<j
n7%!xILBjIuWavE24TvpUQjEG%iE8Jgd=r7DPK)yE^dGZum+`7!LYo~Jsw-{@-1wG7;TSwWQelTqzfOTpi?bhoP*@GoNWD)16))_g!2{%8Py
0Y6!_xtYy`)4!7rBe{Uch#hA0H9xbLtTi74?9Pb68BNO+ubK|RRw{&?ja~ICp_;WuFbONPu~W4GM<|Q{@aTlY_@V3&^Q7u8Kf54M#9gW%ska
jV-yDyeD?tP6#W8{y_~bKm~sK~(6t!2d@7IsyT;&0`V4}aC_>I;){~>2=Yj5COES{Z!O=KYoB+<57rX|GZVN2k32^{MiDmc8Hh=dlta3ayu+
g?()J`H;)f%*1xeC-Usgy<!;$huX26lW7=8H&GumzG|iY+i<)KaMb1OY%24LNRLg&|wxmcsfT^!HZ!NV8}uHd${gK!JqBny}}!L>5<cRS}?@
M<a4jhJZ?gp$Kb-e?9m)nbgV!`m(La3%xvvx8+FCIJoQjUO%^PzMg6HF~K`vg(TvEMvJPGmeR2Um*ECJBjDD)!up2$6(xSZ=>Le@d+NIz|J|
O@^%y82X`T<qX`caNUSU*PZN+Uow>Rr3W8^WYi*$1bD4b)tl`K+EW@~Op+v+rN(UeOvSEcak>_7=T{n9#WIm7b25W_S3$|Pt5#ElP0V}r5at
6Ax&LMQ()>DX~bD1KtOle>38Mp_<%M1?j%Mg{B(v$+78ljkbJlF24n%8gRMXQnh#7Qr{3R5mdt8@wg*n(?iJDiY(HE)x_$`2Hf1@>(->vFcA
e<u%Yt`~EU!erD?l52u}&&q(>p`7iHQei+TVx6tyhl5L6j0LoDK*-rl$rAb)<uD=w;%E0sSGl{@Is2q&iDzr~H^F@<%#4@w<1s>ItqhPYfTJ
Pm|(D$3x2pnwK^cV#g;tHf1Y#r3&zPAV_t~CKt?20`z&|rJNV!-Td7Hyvl&FbNUm~20%eQ%H}JFwvPcl7e)E1lboLg?Lovw>X_<s${u$CkD@
IJNRz8P1LsfML?6W1<-1`!Uer#ZTWSw0}Li*sXV&WH*IZoxys$R4g_<g5!a9`oQOn{PuChgbj+7$@aeA0-aQfFe?kFHZt7@i+%oS_G$O-z$T
#Y-t^DO%$sL`gqd!{<3**~kwXe#-3Cdef`suk&KvSR?<Gu$&*-1T*cjxupEm-#g~^M|;^BvLp|GJb7#&NA7+2>#Ho#L26E;%V%CxVbU0!{Oc
08EMDO{Xqu|EqtQD9pcdi9}kR?L%X$p8(2ZvPiT@EC69?*RxKFyYAC^`v9x|4|GKT;Aym?EJFu78#M9kWy(ej5uf{PPNBpR*+ufIOk)F|62D
>0Tx0rH@yN0NK*?fM{T1H+w0uGFZb<_lRmbnqo%^+iP80(oktGx+NxJ_%&F#$FKzqha#EWz*MNFM?YSA9jT2s8afp$v)ym|C3j08RyZq}+P%
H~Pin9+`Zy<sYb(O+ges-C1Sq_(8D!BQi5GuuraYt;m3TL#(6XTz#43*pNS#(5d+|R5V(G0p2kkg&Opd78MMTA5UKrsJ+i1n=Rzf;;@1r(5%
j7A~H-C?MBn&;}6r-7o)mbK&yLMoSkuvPVVR7~7c$%NLjSR-xi-n?TC7NYYEm}HAo5$?c5ZyTMJ$%nc+<(4@D`l&q5lq3^ZHZp0`REpo8g17
G@2#+?K$4BGiqy@!^IS8(j2YxitHf<OeG3A$QqbYPmf^9%OLItbQ&{Qo;$3pX%ou@tq$~YKVj3RUcWmg&Jzk_ayr4`uXL63~N>g^wSmN3Dxc
B|98>98w|O?$onANNr))3FSbZv-hyG|t6JyO%RrVexL84D>*s95yXJGX)i3TskGD8sDCSpf9+I?ba~>Sd}KYQBwyQ3SuFbe(nRifeb-942a2
4Tw`%;U=mu>tO*R`9mbQ2B1Q+)-hqY0&(Y^}$(pu1yNGTRb^dQB<(rcbw*V9k^c7AQf^A~f{WX6b+uw1T==0_yZPgixENn#ty!s`Hq{t4Pa|
J~yB!T?R;R@S7&0^rOE;8?3BuGO&pi>W*mRss;S{-+W1R4MB#8<|OGuaklykQ>NuL&w@x%%>tWvg2_ks2zG7dkj}IV_y+rhYpht0(f9lAe&g
ggtMj5k2NUIinWj{FNZpf)jm;0}@(N-ec6q8aHs8AI>!}4U+dwq-_%+zSAbbJCa3_p$gPa_T?78=u~iO(i{gd-DWrE<Ti%c7B0moC1d0mzGL
Czpz~TiP#NFM{98B5g~WJ~+czn*<4iIlu+xyTWf0IQkt$#Vb^NTokYD+(#q3gLA1|g~6a915&LkmCZ`x(jgE|y!8LQtG=pD3utRu7YaMd^F=
5CBqO6Fe_yvS79SBhSKSAV3p@8Qz!iNcvcC$;>hHQz3KG}LiUa?ZkOYyO&vjX-A-DPbf3oMLh}oW{_yD$~15^kgl#VL4BaJ~%t`^>FLo2q>L
q;8>UNqgh(>VT?CBApH-W?r9bRk+j-<J-FHRpcI5gQCjo|O*@MGOfNG!G7kUSN!)fyl+VK4g0i_5u&{Ag%C|1Ixiif+9}KgWx*~xKZ4x8xny
z$?;78(xdcnEhn|TM?-wGx)^b*N#MwR;E2+q5tur;J%<VDTKti%I6!W8QR$?=)yoYM1*<pa??KLUW0Vpbys<1kGo<$cQ~u{7I={Bh95T*Fo9
%V(4&+gnn*xn0PaBOzcZx^)5-iwpu1mx2KQ8^ZQxs5#4dgBGK4VxAQB8W?)w0{91f2AWQaN(6T#H8Z}&hEpLAo8e^yGjsT$0jDy@r@5h_Ak-
vHO3<@nH<fBjr@^R<00D;HN8l-9a&WSi4FWg{{sAU>SO|(u4<mLV2ro_sH@^VdJ8rYLWRbg>#x?V~utOe;k@gR^N+IBpuo`MIl`Uvq>%Q<A^
l~Ud7DZdYTTDB2zOuxDk`%34IN)R1%-P><Z*+$0LB?j&1?&w(6!TSM*#Taf*Y{LpSgXMNlFWv1-n$YRaXK=nD4bRjP{iyF;rZ)xYr`D{;!0E
SVRSQQVL}C743nUIXY)${HeX+FSX|e@b$vAuRFP&Wgv=Q2suy)C%>ORjj?xWF1jw6amUed%7P{r%|GmEy{+uKnFId+Ic0nE)PSS24(n}TwQj
K<038}b8QTz@c5u75{POzk^9cA~!l!9M3q<!N|7FeTEDjAe_Uhh_&;NsB(azih=a;3G39<f>B&0dn!D6G?`^OV*N&Y>PKQJF=ml6n9mE7%Xw
JQQ8z$PsF(^(mzTTW7mBO(g6k0ww4;Omqb)|Lz|~T`rO5Je$*F{iu@LI;B^HiKjNvm{6xQ$pS+f<~@Q2J~;uSmk47T&VG)9`0j=%MK2!qGx5
JKEcJMORpxH)tUsm9SMC$?Gp!J@x!PXoGs3@!sM6mqY28KEPvUgp(Own7$q&Kudit|7CowKRW1O$>;(|-Xe@b+FYvL1Rz_NX>qZRWe{Mtz`V
R>-ut9NO|DaLH%jqA1KDyW|=y^I!QB$`W8zbGRVKN}#w5YJSDM`>#3=R&rvEYmw!3<{acFFpm`l?1O9kldESYM~nAwiWVcIzAcJ(cI=JAj;z
oxV3>fl3%I<+}_rc8aVSSZZ-39zPBo`CJ=!OQfWmPOEj1DVcI<JxJ`R8U%oY+I^0n=Zw)SOAqYGhD=rmRPw<m(wU@1V{99B<rzZN`w2U1;#h
TK2n*NfVdkeL#6cS@l&WJzr*W}*wJ2?xpA)iHFAB~=d%{PZ~>v7z8|HyI73O;zIbqUi(+kv@fRQ7n8t!1$bRjt@0aF@KvVout#Dj55X0{}k$
bD7m$>Y~EjL-aGrWHEcbEP{<R=RjIVbp+Pdo5~GWFO&@pNr1~9dq0qUe6W!Zy{xc-b^t03{kS%l$T>8Sl;Zw*IeY^74AxK0%Q}Xs@z$s4F;P
{x(hq+c$WV$p?$dvdv9bm(kcf@<QC_g7{bx^uc$oL+Kj;uwr*p%gmtiEB+GmMfOFxd)S1Id}Yzgd6N*TU;CtUfDMIP0fNRenHFRMLzT?_~ku
NfIRSf@Lnx7V%Wx=XY#+?aki!#2yd7o*3ZI_*)8Qz}Y0_74JMryzIT+-U6<(K8dLOzIAKEX&MkETcV`m;aOxbL|O=j>(r`(skKOcoDVICBa$
^jBJO1!B1W&oE_gzZ}Pc-Nnw(1kH}<MO*t5~!nqm;P;d_WS4yU^Ib{yiIiHi2m=H)B1=VI6KkUGnP1>tPd!=kk3+P<4f5PMR{IAwNSzb3bI1
Y-_-9^>e3_|{5neJyqqN4f2b`cJ3uuJ{`Er3ApFA)JG%*BCR=5QmQz_71~-wg+%P?4BLBpzNFkog?3zm+>ocf<*5Cwm*uIIMea^QsUySMS~W
(NO3__RLb)5T_R`BS-`frFP;+GzvKm6{j1}xY7%#C`|n?(&a1JJpfM>Y8<R$phAH{#d73NR7&~KmmLGV0rqu;Y7VR7)0UO#IZyo|4NtCrXIi
E5PpAb6ReVBmH;jCbJ3&jf5pyYih8zvy>i9+O=Qg`fPOI=WR*s^$+wVi{H%wCm<3+5>wc=)&E^X^Xs)J^neIYi{9m#cTy~dJGRG?1v>Jye*4
ilH4iKo_(+yIYLIO{Enqx0nCfI!M6Hr+H8z?_#ky9iCVemR!4Z|T9ix2_x`3HO=U*yT_Wt<i+Fn_8;RiTVbZ5*C4Q(vNd+@$Zrv8Hr)KNc(j
@B}8jqGnI*%(Hc(8j!l=8uCAD5D2-}TFZ`grkk~g(`Gj;j<=E+7Odq!F&C%ZXqelRjq^xG^k>WGr*O?erDjT+g0FcP|HR;*{rFIfY3g%QZB<
9yWv_(I63AJvd&6UF2m`76DXMx;*R~~X>8W%H5&Un8Un}j-#C0V)kNx{A~jc&TTuq&g%09tBeGAHkS8~krl$$e*FA<kw1<lWS{8A^>w*vZ^k
_C%speF39h7Ih#2O*t7OHg%kBL@ak)h+=BzbV-GT+<o?4dF)Pc=Em>LmF)hiWKASN>c$=g7Gzu?B(Q{dGY7$S&AQcqsjg2B^{dTC8VPoJk62
^RfX~EGd=xUKrq5*U&ojt79lb8(7Pw*oeY2K~=MzA83_r0kyo0(l@BRSvwwkZ|r237OsLuMeA!VPT^R@kf1-}q*+!WVF%7P$%(`IqlB3m6i%
i-fZ+Jd%GLA5A(M*EjaG~JSmoyjD8bl37d9!n?BWRw+`1ATaoU&?fU9|DT+J!VBZym4gMVo8yOzOfwM2r(A`VR?jz?JeC$bHTp)e3D+6UY(L
2s46N$M4R?TnLP5Qm;6myb1lnb^}&#QU<%IM^J30C+$<I0E!<g=yNZbg?Z?J=bt1m<W%&wD9c^+X`N2dlCuqSQUoHUcm(3b)j;zT8ACK8+GT
Q(HWWI{D3$%&@ma5aK?C8;N8|XoGfSUUR#0?$?4;$$rIXxOcaw&4+wVhmaJYkBw@>6{=VuRPes2@gdNcVple`{XYN2J|fH6SIH<s|K;Ay*|V
LIz`2@dIbzQXl;pyUQ{?<R@0KwV)Pk>xYMTIwB9a@7iW*?Ma@aK3~8yQp17dp{L)sCDE2{2JJZNTj$bo*xP4f-29+lf=RX+aG!*yyv)@;EY{
2wB>bdQy^%nAdeH&3gWtS0^NI0*anPI7@Ad3hCaMUNbdaGJ7=L8H*8-?zR)+utwbfpkI^t6cPR~;T)C+(kNqLIzBNn_IY*BY4);rUyFr)FXY
w`S6{F3-@1;{MLoNA!YpXj&!Kwij6q?5gKL8nAwq|Fe(m-lM~S;u2(LJv=&414&xo`mSj(G1H+ml^|G0M+e+(xFOt9_hViYDoBe_M3S5V$fK
%-qkSazxR7F=TZPz){!~c-oktbSX|r#_(gjn+GDWz{y-z2z`x}D0Et}tbc98zsp;5|c$L(fqNhEv)(Dt%tErC;CW0&Njj)(2oc4^&=RxSxIq
NH8i^e&GGPgFX|7+NOoSW|<))1=iO+AQFw5aY(KYDk=ia)7+Fo@~UG_!%)xxEkCR)v*A>(l_eiWiyW+KEjTjp0$8(H;th&tpI>KrqObeqd?j
a~gKn>tlSNRY<Eth{q{j=iNON_uu3Rfg85n(ZJO{Z%~;X-IN74T~93zJ?=6~JP>o`uVY@`)ugYRWS@ezUGpXT0eH^j7EBmK+~~;{394JIp!6
1HsQ#=275ejH-k~tkcHYTTZSQWmm%rQxdt+WM9ep_BU!pV^;TkX<J2=cDtm6W80gGuZUcBtP%DItGUQwP^4(kt;>YbFXR@`ooTGhefZzKigV
PsWG+n<_O1`Cc0<iE`6?A4TjR!2TWHT>tCfXUKS0j;)W$z!tXddDX)yw4k?*zNp#+EpqLeKe)pp&6R0ETgD)wg*vYLl^)5&5$Y#Ya9z77d|N
TE2flOSsic>aJ<7WS=k0XV$yxexfZU*9(ka&Y8LB}2NSDMGCsQzZELyJ^oO^>_cJ`IMV0%RBMax2!G<ho(Wf^>f9~Ff-a=@dLqw=PL*cL)Ss
CZpu08Be2a-VHVU5tywd6ZP;#NN)RI%U~Jff@Ic%91nHgSnr$j7&b|C$!v6B8KkJ*b38*hDHUi8d|nY!BIKrap-YfBrd9`zgU0t|pW`u>4SN
Z(jR{wFjcVom!k%1|*?PBF&$*8&SpHyPRaRwp;bFgKaCEQo!vZGF?t;J)DM_O6rd_75J%1)YaVhLrSKTq~cjFvU13?sgPR|VN8@Jlqhdspuh
cAN|F~Rk+g7pVW8K2MNiZfz~w#8-v_n)Ly5>BHb2=RnGvH(gFp~Lr9N2qWWb@Yn|5!X&pFkn0u%EJV#`a9EB;}fAgZp13z7eDe|Ch}7OU`*m
_RdDItT5NZ$SD%{%JNO)--?YO))&A259bUjS3z>3cpr1jgPCDfSTgCefmra=k^(@K7@8RCXEywZ_e0NPa8$wnjeD2C-QEeUD^MJP@m<p@IzZ
C-Jw2PQPC1HWX*es<rZ<`;9JTp4}iB$tF_Yksl^gJ^?gz!XY7S)IkK*OTb!9{21sg14-N?o&^@Mz-LWmdv#X9t2DZB38~&2KImYGejf=y!CJ
Ti1DmpIIT7&&i=#h%tB*+#;*toZ*f&JxTh~A~HTOl-F;P?Sa3uke@vI#pu?K@mcx(+XRWC+3Ln#wMM7Wht9U-jb0Y_c#Ujw6ovjbQnULA0#E
MutdgJjbS;!q&6cNhuq4x}faWj`Wl=L9_$Yv}XM?TjzE7f2ji6O6rT6c&ij{N2WezbYPP(wEfmE#NKtc(4DT?Tfr!m0GMQEcml!x2M;|)%%&
KAS9>{t6|QB=_)g&fLSc}Rexq;568!eIZE$KJ0wqI5T)u3j;=_eg@NGtr%@<3vnX%<#sL&6&bX5aCaTaAk+X*tJLAg~^W^OxiHoeyaodHYKd
?8vAxUA@g_{=J_D`$1-ub6=dj_LWaU!onX;iZ*FU$EW*>a+STKBK>d5O$Ruir!dDpeB})F1B(-2mYx5`LYzMpMFyvcet7?Y{wk<*&;rf?ia~
<xJ#gS!im98I05_Bzp1L7Sq%Qh@H(M?DOYg7Q6cGnR}nj8tbS|9lpob5a_smnE`Q3|%L#b*9h&O$VKR3njM|`mKb=?&rQ3p($VUpGu<N?|Op
Ov2x<^lU!X!|v8;?|x_kS%ZHQn!Iu>@!^SssH8t{hC}`k<HmFC^d}O`Pd}Ovt%nl;p<m(&n05vX4g@vBaCbfQI}(H|;$6yyE3itgG&YO`Qlf
mhSKLQr1^2+dQEUrySQh26!{KhG^VBKl%a{jbEGgLRWjc4Ql#Y@yO2<kZ`2bNT>bI0JTO9^UT#3I~+{1%z(d{&O?`1SOqBRF6K!mtwQ810(B
TCLk8Oe{?;A=gx5zCY~tteQIz4CT5Km(2N6K(DEhL;lz2an{t$~1YF^f7U4b_!tzg^OFO1g4<|0g7b0fh4;o?kpD@2|iccN(q<noqiY{2Afe
rk5}CIS+RJQ(`<fwed|IdqJNSFUfy{}-G{OfVHPEjCvhe>LRgvCjQIA}9eZgtVKW`s9)laj}HuQ-2p%KXtI;fIrB<pg@#vT|q{Hwf>p5o}c(
s0Ic^LcW7$1W0{fc$3Ur4;T%QFd89iP0tD#LMu;4iM0c`LJsW%siCFlB-6TTG4R)#{pd~mqw7Aey&F`evFzP}MDkBl8kP_a@^yrbj415DzPY
OQ|Xg?_##DqXbg#~u;qcXJAX95)^3{%KiJ2Z=a;^AWM@7I~2Zjn#NHOh$h=VOLZx8#^-nq(SADKh?yUQG`D!4l+{t)3=3{!Tkx3zvU;!XgYU
GXSg%WIu9?MTRgVR>(^^8VATy!>&Yt7o!Cvb}mD`MnI)EFHi~N|3NjTd*BOAyMCRd1T!kp#zsYFC<HT{d2;BsJ#B(|hN`BI-Qg@ewwMt%5($
6R`w9{ocwOt=+tL`Gztsk^iI@VHu#on>D``n+veFu<a5JwL!<#!=s_$Ks_@-Y5PKq(Z1y145UTU`FDWAin`a^4*ER?OCYJ6OBEX0O_8swjZ{
bbCj2XaNj{vK8_eP7YD*SuJPS;0Ywo$X7S>A~#Hjnz}U|HU2g^{y&pi3%U4r%2>8!(d13FuCavXIghE+Z!`8()1yBf{kSCU0H7M=sE!C4zt1
<+m}*%YU;%AP<r?j<Q(w8HNt<?cH154OHZNA-;cH6aRDrJO0!cRwuY|9I|RP+Rd+Q9MIn_mC*jy*<FbM6peW*7?`D1`a10odZH%Tlo`wxT@y
)aI=_(-VeyR@Bw$BJP=&6-;NTU*>4%VF4T5VpNCT%etIeh*^>k|D(H0Qc!E<Ei<QoTv1IeOF;n)S!STy+BmvT@5t@?xJ$r&(D7g|6#)|0*^b
Ll8y5gvelu#cQ6Ab9jdVIR0`X7vcSyQ?&qk&>&`D<F?Jz=z;n|TmzN%1M&99;XQxUJRBfh6^~6E@#b24aWWk3%BHoLHkk(d7A!h3RNSL?DyW
X4-?n&v{`pA0CM4&pX(aF%!-xs%rbMg&bhyX-%JT)aB!fS48w?LL+3)S6bHq{I2}dQpU5w%wm^BOMiobc-%_~hdsYN(`KsgUieLzAil0v$mE
xn(n?D4$!N2w-&t-C$)`&G|h8XRWeVVUjZH=%C=13TDl6>?Js^y>c!tHPHM?8dU0)2jB;tGGG##Hf1$Ikw?7tBnDgtk1QT8ez$qk*pFw*%#F
II>es7veam$swqh7@DjKE7H3O}`;}IaeHO!MmpLF{Db&xURmf_#avTvC^Fx09fuS1mI-0w~U6Le&{r>vcTK?`8`jR<&D*(+a%zfEnU=d1E-D
o*kM4|<RDROz*0MM8<^M^*_Ff%g2^s&77K9|UCi(N;1P&;v|HkVC#=pWy{B53`^Xk&uVP|DY3Q^Bz|5LFaLOb^12o%YKnr}pupGx<guLFrFA
0PhdSS3Ww#gxBH!wPCPlrJ5nYtjR4>yda<SME1&v=QU$P_}gps>&f?V+Y9Gt1qEl#nw`s4u-S>1#0m%D(!9oJgkLHuKLDV`(dixrlZq>vH{T
R(|FZ33Jr5bn;ugKZgPYRIBtXcd0;VV(*R7BWKx*L*G}4*1t!wxfMJe-?K;8O5*eMHv%Ae{D=}+uY+Elxd{Z3}A13HZs8h&FvMWuFPCDUdFz
p}jIr=IPKMVvWvUN$f&()G?a`6YwGGQzY5yY(_5ul?#QhIWo$KuQESm08Gn-nQJ|5bWI$T8U?&J__Lkz8RT`uhV-^R`nye&dS+CJSlfaXm0Q
u6i3g_3BRM7jpWv;#;TDha9_VdpMRz~e~nIr2@O+sl9vvv#>xt%lM?6@^Q#*u1cRU_WlOhg^`QlqpH-a?AQeh(q&r*A0jbvn@Dz-y8;Iwwpx
|P~(Ik}Ru0^q4RK1Lf3*5>WiO>^8TM>38H*^Gc=vBj@#5^7mkRUh;+PDRW*175b?S4(CN~t--ee4F|AifBblMi{%KN_pTXuN(LsAYpLRh=Dv
zs!{0!yFe-G;;}9Xab7KQWI<iTG}zU7tVx%AHhZwPdJFuWJw|&&;OK?0BlkPYY866>cNH1vA}#QWW3i6haRx5YC9UMBK&_|LKAF_6<yAg0cl
9Mi}pnePKniF`b6Ja@Q}okj@cY*5E!eYAu~e~DXtQ!^v41%D={*@<K{=UK7;sKL~}#QmfMxs*+@J%(apUWHnIgGA1&rg?cD=4j*}CR7Y^ez9
-s@}?nRacg}%8+?CU4DCod4C`D23}*55oX8U)<#2!5&$_Y#;+mBEgvRJWFn!23AeSf{Q5c&_twYSo;x?~r?UJOK;>4Yc(@<+-azE(2!gZiA(
Qcy6sD0mI*65j~%yUiqMdSDQu5J$TC#`AgNs+iD~O3%y<RFb6*wMJS!@a^axz5}E_R&b!Tg5xRnDf7(%x78Nk>7e>QB>H#z23OblC7Nd=Pj}
HuB<3=9OQjb)^G9C&75INg)-{eeU#5b=0w#G&nY;l865IgxZVBvd^0B!aCE`jI$Js1ca8Gd28{-Y+^CFZppMpvIAEhP9`>fTO9WMj5Rrdxwh
)`qA>vr;UzWjz`(_yd<*B5P3VG$@4lwnOolwOdRndYv-19fBwa0G(V9)WvSB%bo?jWhCEjEd!c({#|NNPJ}UU-b6E=$$-BU>f`N8H+_@-LAG
e<B6!tfA4#*umB0kx*Q9@Y7L3siZiN1&D`>CPh2v=pXEUIc)Jf_eC~<~z%EUVKR<0^wfq{4@<OuOX+Yzk7yr?;n2S&fro5{2homDI%%igPG)
`l8m2WnJ%o<^YlMls_k4z(qN5`ml(N_7mBt?SGxCekzu+nAff%qq@l9oB-RZ>3Qi_>hCHQ_U3Aqz^U!EW@Sb+!TlOL5SXG;rl?Njfy3le@YV
9LGa5wmD^#-)oo=Z+)1k9*na@54gL}Zn1~*vhe{cIW+vMJ@m?0En8BT$!WVdkB$Y~B6hB(&?|0idO!kMvqY@Vj`%8dM-clg#kW`r@2T9MWJz
DVOnZ>wg5Uqwe-6`7`jYnTSE1!`AR<$?`?NWuC?#Bhq5p0MmAH(ZZwgUc$Ul}y0%kCA7KLmc1f9;TPEnt(AM`FXU0MoIy<ghH)*yquBLoxE;
Sq*gX)t_(R*fTikOwqT+E3Hu!IzA*;JO1q}6-Q4C1;Q{8cXD%2TwiZ=DeYe&i;=4&OH#gII71>f-X4xs6sBV3p6bjC3`oeEHctMIOesou^?D
XSM1}pYGvLFTY6FPFO~3~LDXietPII^VT;1!Ab+};M)`5_(pp3m+Aa8Ub)omar45Lcqh%DCtzkLL@bH5Sj`HoVBm+JvLAI{@`!4ty|e*2n9&
&eI<X-3KFwHtJR3p%J>L}5dh+{jIA;uVxt$aq!pSI1&tXTdAd8+{~bspqVlfGjaR#5I_SO%R(pXpe8dx=!Bhe&^pMSpypaKKh@0*0J#h?a&E
wMG&R&kiEfs)rZGoPycx=7oV5`Zry6#;7IQ)`Igcw<RtkHYsRW(5pSBQ-!Uo+C6Wq;Y-ixO!jq9^BOZ>d&QrOos8A0WCyzLo1tDGh+T5B)5r
gkx{V$D~!p3ZpIr34k@1Ba9JF-KpGkh(S-5dQ6y>wh3r1epmE$B6-<(=L#cOCV=M^$#YWxl~qTGwn>?zP`zUzJF#^zQvS-$`E2_+f7UfkVd4
Zq*CZRG&Ts+Wt>dz`T;LmG8DZs8#FpX+^WxaCDfdP_&jm1!TprVksaR(=9x^ti}dVhw~2$o9h^9MPB3Xlq(4hBsga~Xl;YPk2i34;0d8@$fL
TFCf@74bT5u9&4w6ViO*gYL%NIzf4>8Y@cQP!cCDQR77JmG<mYRhyB<u%NmXMAFu(ZL#`6VQFV}p=nR8B+*X-Bw`ExPYF`TavRDJCElMxRD4
f*mNFSUI-!Kl&7nHn>Qj^`J@a5i0*KK}7*3H(4|W6}`7o{Iy5f$LZI+qDGCudAbGBQ__3G1&8$wH3{ZL%pkVfc)CwmS@B1tBxqM^k22ddIS}
XV^4xi;G1Z1u;=U3m?<FVUS+{!_3tSl_1KOBW~n)oKW2_1LHz_~AI(9sx8ds_1H*Oua%hs@PY|3p(RqQcuu0kAzcw0pr82`_*8aA;rud6AJK
ovTw}f<40SLK}>Ln?*?B%89%bj2hBtf|%X=H~YK3><Q>{*VKe9?1MOJ0ik#6{QPbej2tHZ@t>s!l|THwCgCUCAKZzIl@4-mC%WtU9Ys!0lW6
mN2q{)j<0y73j4DMBvj+BAtYyZ067&80<YQelRRYbPt{S<2aOuprT*r!zF-znjsK%+j!}-{@+N@`8gDlO0dv|eiE(eNHH|NSSPAjfd@64UZP
5wKLphJ>>qn%ep@Y)Ao5j~abhOyhv!@1R{_Z4ueqX{2p#$t)3#mv5aDd7fRY)iEwwcu@K5&wCN6)P>B}%Ud=QlkRetS^bzMO}u?Ds|ELWY30
b>$i&Dkc|rLC^@AubtRtr+J>fbWlXs10hOw`p-OIGv6wnE?4qre=0$yktt$1QP!sf_!0JphFr58r~wJ%Ic=E-Z9ssQH<_lu6Rd+#O<=Q&P>Z
Ir`-#%`U7Tp>Y-5P$xwKtQuXljpKKLtDI9Jfmg(yB*{RiN8mYK3e6gfH!@Nv(v#qQC3((gGURST*Xwp)QgZgM-v)jDD_+v?Ol&jxlov%0Zp4
*##B5I$q)Vrj%=k@ZP@!O)|{%L_#5%^h`nX&+ve15J#<DkUks{Wesm@~uAMU}6rxNPOh8x7~Zi7w~L;o>HrrNI+<VyHQFCZHbb;lpWZ0yFpl
uT;|=2kA+x!wOb57YGC}S7HZPu)j3ok@{Ra{-fjv`f)%=C^JpC$NI3xOJiWGZ5??8`q~F_+z7k)HI6B5r{~A)(5GBmV!tSQH6yCk$Rj=0E+n
^jk!*3fjMVKY#p4yYHcCPb(2Iwqhhdn@DyDfojU66#sr$1Ky3!IfW{P*PISgn*W8W1qj*ZhlwLyZvyY~-!RPx8PfA{{)A5nRZo_F$l9BlRMj
mgpW%C|pgF~t|+tJ+cEgfrI51Pc|I5EVH^o7@+O<>o&#hU58PA4g{qid8mt3O;m;ODs%3w)v|H$v;*hb+3|pIsGM$!(BeGu&MJZyA2?E+*7H
L`ikg!w9CWiGxjHWBP`2Yq<G%A&{GoLar^$JWlodIfk;ns#Q~7UO}R4I?DbS|Jz&pv@;7<raQfPJ#Rf%c$x8==%o%S)SMDRTj0;N6W@k^{31
q0Gz&)h?NF!%(?^p}V#C54bUnxSc_DHHi`upn%%E>dlKu6L=)9nssCQl%2xY{9giqrMV`BDPswvh?<4D4zs)jl6=2s~rKmvlOMHK&8)2i=2+
Ti6+*BBZ8Mz`-#(T!a`*g)229eUjSo%HLPB1fir5Cx;`og=m!sVP*Zg(soV6+jH#V0LRv@(DRLJ0}9HaGI-pm5N4MjsJGLBQvw5Uz<ltmemc
g`1sO-YGkiEXkjxo}713YnpCA0suXg4??2K>-3LsI>IV%6aGTse8q$8qWW}L!loNo?qdP+WfEhR|I7PSyeCcjOZpOB&jzXZwNbto6HzU8LR_
B<_Sw0_A}1gv(SXrCYY2L)ctX$zG5!wOm6wG5BeMDK}x@>#SyCIXmiH3OsqeV4KAuaitsI>JUVh%rgs>&!KhZWd>nTN#TAD46MMhZz9lBbUG
~lA$mEW$L6cR?k}wS;OWx#v*9v#c`>XNEDjg!0lw9)Vig9&Y3u&eitYOeLnQRw-Bdw^PnYwkSU540EzDP)}9)(DnGKCV#xIdqspsEss(t9%L
p}CF&tyfG5??Cs5Mye%N-cG$)s)17A?Z4D#MhYA;)?C&32DH%9N(T%qxme*<1*%8n@m-&L}r)sXeYH<F2I*EJmL9a*VasUf-5HftMn8n+c9x
M0j58ftFs0v_J!1xwuFvV-D35d=M2wqqw14mxjCwWGy@T%PwgBGIm}cK#+Rg`x<B%HnJN%O@-$S5Z~|R8xa{T#CjnW&APe_xgbiA7L?dXY0W
Y@irhNPN_q-ZA|%z^at-F99203;Ru)NpvQZYY1c?#p%KK($cP40bE!_o+@*a{gwDs<jSEtrBfSG?7)npiX{4N+v9#ioG;d&O`)YDAC;I|v6%
k{X{m0e;-(V&gsnIpa@kDlCCveee~zc09BtG;1HUl$OyvnNBU)lAB50IKfIw?dr!DfHRQbSp%4LRce^HYv7<n{sTnLjFh>?)kE1uU9&fsm!<
(MmJzl-vfb%q^13f4T4VhB`CmD&MGKU<9u$3NM}Sqdpge^XIN4@3`bvRhbuy}QAt8}3$uFhD)eZ@nwX#vNm*%n<K>l5qq;$QvfOnxLf;e#W{
sr}z`1+At%Sc6uf}^?jC5|g?xc7She0R<OL)8CZle(~sMRII_|U2+1q2?}{Bx@T>p)xHQ)V_47aR<3*^Y6y@+_YZ!XMQ;V1<==%p-PGOqX~5
zGJ<<0QDFG@!67dCh7<oy^>6xpCosb`mIi&>BhQdw3uzm$4g6%huow&qSu~Ai_j$lJ=Owl@m;UCAr%4`^U4^@a@P=skv~mL=EKh58k%hy@B{
E4VB-uw^Dnm+ib53Rh~2}mN?3Iyr{&GoPT^-+p(l_GW6Aaf&G_<6V8LB+1yw|C$WaaWhk$(@XS8@Q=PtV*{6SX+@XF;lle(-crl>sJ-5Hf+t
>XutMiOF35^VwrlNxh{N=g)50diZWe?3b_Q3U7{LR4S9+2qc9pynhUc<WEUW-o(9ewzQN6qb3p>EN@t#MNWtVxmdo#&QtMhna0``=gw)=c!t
GTHpv_UW~<-?T4^|3iZ>EzN;9IMJ?wEOGlwKnZoCGNK_lo`0NW!JDdwB{99=VA}C!g1X|XXqF+3?-*y*?$9<cuGmTtxMk$J&<-dOG{vNnDQ+
zbkG-Szq7Pkc7|0%zMMDCeyHPW@%T?q1+XuBhYRb7{9I{qvyOfvk^1);YSS+zCR?E*$c?rGI4PEL!1wiB&OGU|;gd=M1sSOou5M>$8pxotO9
P&(411vNt@5Z|2>U9t6!(Vv!eumf&MGLcem|LE?M!VmhJGbrlrfBeXC^gLF^v>uN^$O%w5m}X)EH2hqUUKBsCTkM^+)dx)PL0^cXccY7r#gS
q{U-6{$8|GQJq-3wGEz&x*%<QdS^HlfM+>PG4a4%~s|G&J=C)Ve2POUWR&_r3#bUWc;IiYnkU7;i;gy>Q(2s^R{&ZSZK;}YC0j{65<IY@GGf
7ctXv#|LO)xOUEOX(eP$d;U0(`=g#(}4njoJg<jRI}Bne1OO@MbNY5%2Fku3kM3H?u*!1Ku_{3n*|HK3R5sL@@rF9A={+e48D3nzv6b!hJKR
%7NcEGydskV?BvbT4|@A7HL-E2l3V@?bdp4~>68NkL>Sce1p|$|IBhIpf6L)1lwys}V}-|VFvE|z$`@ij4ew<V8nIttPW?aW@2isIv_tOc0F
nO0sV24_!M4%!ZVC=y`Kf|ohYp1Fj<bk@)nfZnui6(MB|x}_#XhZz5E=v{&^B;hK;;UzE;eKRmTvO&TSQ_)K{mOC@h6P*5oCUh`tRlYM#8Sx
5w<a*omY#=JOz#tt#Bt{pV*9CtZvn=h#a&pwrso&%zY>wLMCWS*LChipOuV;|9C<sz9bkqGM1-L(eR#+@6$htw4Dd%L@I@X&tn5IkazBpNX9
eiWcx|v0e_UlCheql=w77mGfei03)(wyBUB~;st)!YCznzkdOG*S!qCErh`uwB@q#;{jn1UAMxGz4#i8?e=P;b8L+7YnofxwWxqq_6rkr_)Q
X|h;x;!GoJ0ghW-~eH9Uh!%PJomU#2j{i{^>agC{K$mF&|@%7#Ka&=z@jv@Fff~=U|5=Hv&vuM<3j@{d4@<LdnMYh91e=<DLPm_3Zia>sY*}
W;*FXqP}Big&)+~-{@Nb805dvU#s0aqfLB`D>04)0iz}>2=SP3_y7TPm)HsF0N_@K#<fO_bg9%DdY_eqI7=5RG(pXE*AXfLe2pr@|>r4qjd<
gw{%zZ})p=;EQ4)(4XH_o#$_C?DTAGajqRnfMaTl=1P5Xd`C2YykMjYN2|ekgNrJ#P&hgIKBAIx-OR6m{g|6XR5cGJ1e~lER0pjEIlIzU%(k
t2Z3Nxcbw#skoEhqj!Ple)Tm%dn=0`I9-%AlVbYydu9b!l0gyO`w>cruL@HAC;h+ZVt_Eu?Y?OF@Kzr|wG$+49+9bU)AS$!3y!D7(MkZs;6g
!T)fp$BiC&Kd&;0%TM|YSoJnKPi>D}Sg4z!y-wS@|+skn|vQ@Q##tor6Q&P~FRW`NaA>HJB-^MXi_g?1lo?Tt}1=oS^%$hh>zl~pHo9-yH10
w+4|2_{1EGy0vURR_}!;EK&Ew%<&BW&_N}sNUi3jbSEuXNR@8l>r=Za0zHVKcn3JbZRP1wpAWY#&snijuaatpVA*ll3b(^iqdV#akwD@b#{}
<7i=$}a4pC3Dh$AC@xVESac8&u8D-8#KP0wv+biDCCioVD!0iq0KL@vu22VB(wpJ^9zM&LVebS*OMy~;Rqg<MR(e$QKc^+jv&!V(@8Xz{NQB
FraFkwV6EneSC;1E>%2_}}i!mB(i>bzQsZ`ovuxcfS0V@q@?Kd7rW-R;E6m&3sr9dhw>!o}M~IhbMUv!VcJ>DEzh9{gW8;f+A4TtTKrAyDgL
rPgX#(jY@}=;YYC;kW#s;9p7MAeF`Jo?^zJMnE?7b+n(X-4kZ2J=f9R+Qe_jE~0e2?=etpY>o=7;)aske>(x?h=SBa$neD6r__?Fxdo?B)dv
V7nRp-Nn}KWvv`v~v7ck+1PX{<PRupgzQZm7nllPA#qIEX+<mAFkOQzM&&=$RjWuIFA?}R}VYkZk``_2>9W#h4`alXmmcbfl)I(HKKz*^qhl
mqdT&vQuet)1jr?>xI`JNAhD=%3D%Hn;ZC`uea4Iqq;duR}0ZVz#9O?0b6h_Q+IlIXHbt-zeJ!<I&?2XATW25@#QiD8!Mxk7Zm^!d*6O>Dk2
sBS~U2(=EVu{`|sL_}o+NtOUaVgl%iCi?s0Atb`E^22TeFibo+XT1o1JSmvhN>uPw?&rQ9hTlBpv>-0Z4%8H|U<C(JWmaFglo^TjeGlMd4o3
GWbZ&aeF)vFTVN>G>GG3;r)yy$*U0a6$lvNsC$QH^CG$f%|*4$Dd!F@r>_s@_@XvDV>=@8t2Nb22TisO%gFEu4()?XIlqCAcfxr@U|G{1%7v
Yle=UfbHiT?HVb355Wb#kJUG#+6!I;=StfhcN#X)Z5#>v5EEdks|#61(v`ON_63ux5hvLJ#bgwy#`3MhsHq219c9L-=u`kevQto5hidT0Ls)
w5MTE=tsO-gk*rR&_S@eUq8{$D{hkcN=JP(OJL+g=PhOWdh43XI}Xk356Vv=o`r1Lvu2_~eFC$0d-NdO+cdxUebTO)F&?eJf-K#vK>x=7<N8
xTKv+7!m0mP0u(KT(cXc3o(5k|z6ui-lndn@=G>NY_k4+4&BBd10^#*?5x_G(r8HroWw_E9?t{Gu}$*b?WfplYSsW<-(Ed<}UG_c{V{dn<(9
ZDilxgm<X*h!CUMpq=Dui5JuL<!z8(tHPB<R<d$Ofc-84}zO=Kib-E%yo^lI#!X<3J(XS(Foalk*#`*wPr5q(T5SS6yVKhNUk}ldMPd%t<V1
?ElBCih#iJ03?TPT%-=Ui(^bj*g~AxSUtr6<(GnTde;4qXFnjn|2Ys*wMk1wzApYs&W&UU*3F-_ffjD6XMqQQ-aEUWlLsi7KXhnr15b>@;RY
Ci(&*_l1FX3?rwAZeE<Eb+mQr90dU;QZ=V$Lh0)`=P7tjkXB<pz2t@t=5**4UES_G>EN9D#X43T?bz~0PP6Kb-3}>!Gagi<7*FBcanv)!Z#D
k>;n%wn0c<qhVtwc-90HdH)Om7*ZxsHo^r(pe!Z;Orc*HHu1Cot?!76F7{@{j!*@=av1Ielv@1H!hK5ki8Jn+eot)AF}mK!hr92~HWRbUu4{
DCC&CJ%uH?rs9^ImpZM2ty#ze49I7!IuoN`H&EbDPnd@YUY@j##d8zPg!VWId-PLH4&K4bb1%1a#7*BQpQcq6M?|~@@YUhPnV3Z`Wsgms%iR
u*RoJ!A;7Z&mIV%O4cMZL&d-DH)KTVqAc@TSD#EMq37!C*l_)@lE&|>$GTDba>GJ4`81Xp*FnM<n9lW7nG{Lr}vq}krukLgY_`J}V2k9D=^K
SFyjm-RN>JFRH!0vk$SM<Wb<Jt$DPnK$vbzY=F#Wuk2aEVoAq5{L4jRxW{t$gjcOrxkbakI~6N}va$Vu4v@Iipq@3x(U8Dz+F-UaOM@acn*X
;FBv!L?UyTr#lk1HG>4aZ>NFqlT!_yyx!M>WX!f?);D9dRG9PxO!xzY8M}wVM#444Vk&cnmK!eyD2t&z?2yGVA?98OIeQVZv+0wZdd(^*39{
3;iNJiGnj|`*O4}ecDUK@U6&#_A_hbLHTuSeVar0E%FFo{90>@d*kG}LTD0KU?AUaX_#Do4vsz@t30%M&N%c8&d(JTHi|M=C~-d^Eu7+OnUN
PT{b<%u47j3w@L3(_b}*f$j&9R?^AkI-@s6bwE278#M>ABc$>goM_JLHt^!F?rnM&qaru?hT-`!)ahsL62?Y3UW+b05aRZx(nkZqN!PRgZ2U
Zl=kF<Iz`aM5kucG2DY9JFas>oWK0s6ZHD5mu|w~GXP$5ydiTo{fxYz_bkvkav8ubhuynZ6L0#JV<?Tjza&;-W|H0*x7KW*6wDK5_$cr*Fkq
{Mok%rRwMc=xIg0+J@#T$1e_VzGSv}mq2ME~`?QlHZvc95@1UZ1_5(`I20<38)3LKd)g8qwp)CTb3LmdX6rvz?b1G}Zb35s*kABT`|GXyG`w
%owEbz5=F2lc)b=QUpi5zq`tWsg7d~SjyZia0h{UK`yOUm%*2@IB^XQt=p8E{!lkOT9O|UY=k!169SYBEsx#X9n-6f&$E#u;P^7wYe%UTGr@
zKkEo9HqYlIhFsZG|ly;T;#4Al0Nu6|AP!Q>zgNa(K(zT?Km)Z4}dK~QJvfO28@Y&O7;CVuTz?oT0C1p`Zw#nN_%aQg-z3iffZ-ieMG}l(um
GXPjX9evc(uob}1gT$bzIb!+KI;PaU)0D&|Ll?FBml0^I2+o7O&D}-YL0j!FR-2M8DyG;`ipCJiwT+y2fCuSQ2Co9t6~k4l*2=gX0gCt)dPw
R-~VvfwqItZqqeJxUxy`|@t;C!@Fjgqra%akAs;vYWSlWLhC16K|5;p(Ko$@__Ro4xWz29R9unGZM|TO^qh*bBybi+ji4P>bjg%eWR06-lOm
7b^3}tVPHl7g^^>kz=#S_D&0!5WooDvK6Q<Y2!!nRjPv*Dsnc#t(fTRkQ3jcE|$G0f4fIx*U3eROKqCRHeR<xN(qjyU$(Hs1~FpazE~Yi<)h
$v*n6vJBB_wT>yB^m%4XXx`japw(nB*lwXWV&o1%k_irhACJig1&V<wKXsXa5xEJd7x~>a$77Z_wt4iMvoU$N!n~IKGDDPV#L=d^w$E2qsj%
IaPNOxov;@*Jx+uMKI-G<ESSYHULEQYwsZns%QhlSm6DMQ$6<RXZ@$UH66-ZfFKs#NDmAXfl;V)(ZISTBf{xB7gTM8t)G0rSn@qk?5pY-zm<
54SaYEfke*qMa6P1OX@S!V>mSZlauzCg&7<2qtDAa%k<xDwy1T%LPBGncHy4eA?2Vfx;^$$9=sjU^}x-bLV~ArYf;d-CnOfIugPexcv6WbE5
Z5{ly%F*qIu{<3r`g#Vi5H?fZs8@93<ei!*Nhsdq3(CfCismhAYtKlV#w97KiBWs0rhT7<W*Q}>2&+{k<+df&o!vG_52{`R|;sL$aoy|N-n?
9ff#(*IVBxE%Iv5J{8tM_U0$P5<CVM=tl!{-V4><5T^wu#8JS-bCl3xA<Ix!P75vrOOW5$_Me;z6K<``7qR=`v6Mc>b33_|f^8VW|WWYF3Xf
D{+O@(dd?r|E;lvOXD#2V3KBp`4vi<`?O!Bvbyr`t;?btCqV@4Ip=zl^+w+(WJ&`A)(6MKPLPr6nn@8~9>*6AV!vcqU~?uR)*J0=krvm)>13
yvLfR?4sjeC(i>=Jwpt8B@6<a+GzXsRJG%CB^tFQvq2dhb$8Kz@kmZ{z-gcV*4oR;x*VL9DEOk^n-sPjX_S02;;b4V1kB#B|D#?oGRn$4Dww
AZ4K0=a=?!xf(GDH);PGqXn5l-!b9u668|#MF6E+va*bV>va?IYBtI9pG~1PE&Te*PkcGKV<J>F@<4=t*_!x$aDF|Qt|)k=WBq(#Z0&q$9{|
wXvhTvih+YsdcxVk+lfvUHlmtO1JAE0>ATbAM*p9G_F{)<QKBz&p&ev<L4!HXcJB{6fXJ3VoB`f2Zk|@MdRGi&PM+E8ni>+<4rdML4|0jV5Z
d&AGn!%ARd-#8139@DCUjLtB{ezeI1f++lt};R5l;Di2Kbdx7c5i89lE+=$wInxD341DQRi;zp|3N~$DKqHGCW3c6Y1aAGum$-j&?idGy!#m
BMdbO^b)GA2k*wr3Z?)at<&NpsHI03FJ>DKGD*L)j$`B&w1X0)agckTLH^?|G8TnV+3+Y$qE`m&zJHE%MS^dUfwm<5%r|eq907-QFy)i|TZ|
NvWGoQ?i3vKHr_-u9P6suxhX%}Bf~_2lZNL9y+JpWmJ#)~jhrV)G*0I$=UE-Ju7ciF}<;Z~JP;eu_e(8E<U0SZ}JU?DG1HXS<xB}{6O_NQ2W
-gl`E&ud7^cLHwD8P}dzK}gR0;cgwQ1*TF_|be)_b*SAAEiZW{<ypGa>s7qGQW*l`HRn>zCSjZoMETr>Hv(6oeAm+CAG)slSrF#cv<*@oZ2j
9#T^~+>DnM*2-Xbs`xg=rA=|R|*Pk;7jHKq{!}wUXP_i*LPvG5_iYUqlV0bs(K8(xH5(z*-MN&qbimO4}z{IhKs&br}?2Y2<GQ+1+sohxu(a
s|fO>D7Ky<+X^o4APYC)UsOpniAM<VOCtG>5D3?YFiB9@`vWS%DptS6Jx$b|e^`$`V62xA2=LA+sQRq0mPPu?Cks$haS!#cmfYa)A}J3An$0
F5^v)>sjV?x9=R1v{{ZD6s;u7aLqH64j|$Ua;L~m{=CV^eBMPrA5`+zCxhkhZhZCHKF(gs)K%mx@LjTvR)@KxRAyd<N4-RNrhM17-?O;74J%
!G>^CH+sjWeUqzpz(kp+=#z3A%m77bnjuD|%_OG|$^O1Xe^Z`?FgqKDmd*UivZGw2I1W}b6%w^IvUy7YDPK5A@O!3OCT$X?wvV>XCcMXQqGg
zlD_s{7-M0r8u4kYm)}iWEJyrql_|4ux@HSu-2ftCXFz*p3tv3Gh{(3SHht$9&6~Z#_oshLaI$q38u0?-dy_lv5i5DIHB(m^k*S#Pc*9-bes
A9UyQ^V^yP;wXVf!9A>Zd@?Y($C&Dy=<5f0h$1ESO-Oob`QgxL1f&h+T&tAwO)OlKx(~nL>u-G?>ywyV~-8wG7u~Nl3`1%higyf1trb-AMl3
<JMYJTZWzQP?5Y8W!<$e6^X77%vfn^1U(uQuzEql8S|aypI>QpV5QF6qKGa*+cEZ*u?VCa^)k+F9;_Q-<bO&tGl+{ZBhCSgSth2V`4WTWI|p
wt}}h^`{tJ*kJ0wR=>kP&75oU#$Z)0I8R@`K+9%WPR<KCQCOejQ!5SPotMlI9X4Ywr{h6hKb_{=qlO=SxQgpmh6K?5^{y0Jz@$qH&&kdYDCB
kmUbEhZ<@{E`iQJ<cCq%ONPW*nkPuy1E2I*a&w91BPZFVaE%B@UbQD;%<=&$b#{SP{0wP+p{3}B?#i0Lb^H!kwnQ*qBkNYdClZ^z{_gb5->B
Iy8{-hlkh0Z9qxc;*V(h+=c5QxEZh#g!<q?<xJbkEZLkt1Fv>awkl2Sb$a6xoth*{y`OH1Pz>JOFe*f%41=o-6Te;9YxSKqU+FD|7g&xRt3M
38dcgdy(=md(fyMRp3I=`<xqaLoeuxIG32)Ny!<)=RxP9u4El!yoMF-5HWZ*e0E7Bg_|Bc-wS{&)66ph!gn06fD|Q)#6CmTs04$!n))7T0rw
xZoCx+XO+nw2d_w+GudG7Q8+sF9FLGG@@iV>hEoCT*FkUcDkm|B{k4}Wnu#-12d@xkP4%cSCxX7L*(uxtz21iRWI@;~^9(DfG<-EmrSZ`Siq
A!e5oMY={m>NKf|65SV<VZY#r&KT<SfTUMViUZ~WK%B-Ge!+|~QL)&VZo0|O2d?{U9HJp5ACW0-ftH0PAq;=Z5k9JZHC&9;x&bUspK)T51cU
@aK>2cGeY&GiP<K|^UX?P<JB^yzTc3PY;z|U3QFjTMA}GjerY+2S5_zrrMFP)UUy)pOz{&JK@vy8h&za%C_oY=*^Nb!ivQTbEfK!He@6Uk`f
1X6erDq?8eK&U@W8aVX>A^HGzr*3cD__aH*J;xsC_<VRf3g??DJCc=&n&uV)8nN1(5r7$C>IlR`JiUwbKE#}TqMof2CRPbB0he~A}BI43Xd>
BTo<-8AHcOTk5JU~#~JQTbr0F}94x>3(Snn#E$vmsZK%qcoGExg3$tL{5c!1>#=Sw9VYh!WdN7DUgPTShv>prVA5TLE;Wz+R?EZL7#5z$Y0B
;V=?#d$1gegMUe(>NccJRi4)WJe<J<d|jia#Cf0V9klp1T8nPSa#H$Lgxthc|iYhJji7ik6vf;wrpNi01N+L2-^NN%JE%3K2<5Jv^hIC13;%
cYV<OLwh3`UuFB&VgSc8SEtqg2fM32%OX70KQDN1o)54gi4RnRuq!q_Sl`2E>WK0c=NDL+R|Ce^^USdVzL>~{=#SLpl=V2Mr=b@+(+J=Qv*K
>pqm|!yDq2WMEcK;t1hQexWTU5@Ckv-GcNvQpSQQOp0g7`oKLB9(C5a=l<JxUKkXyc^8CL~)Y4TAW)fJdWe@hfQiiP%$_$o*b&3f$ZAP&jr+
U5N}EqJP?XyEB9h^D5qkX-Pb=W(u{R89g+o3)Xr?))qX=hA&&N7l1FCAwsHV<?3dvQl!%;e?QGkZC&D3Au#jA(X{pfRp^JQ^EmrbeU#LKhu<
vGlaM&8`2P5(X7Pw(VrpyWBM%_$OH%P!XK{#;diF5KwFgAGE7`{Xl!6jZa#vfP2nf5NRxhI&KNEh&EOqfX`8Re|D&M8B8|WpC4za=o=Q2DDf
RNziH8PW4947h?xgZ2MxHX6Ka(LZjK_?UBz)O(jUCAUX`9xd2CZJa*+dZYRJk}ihRtaY=tc^RodF}o=`p3TE2oK00ZTARR6}B;c#d!nMFC04
-5(8<15zU>e+=~;6`zZEZc%;23Y-pq)#H`;3(fri%I>ZOk|`9O+iMR$_G$+2K(8qwz>+MF+^OEul`=C&;Y&+X0Y9P}Ob@<IB;^eeY+DeCt#%
|iccIx39~xTMSAzlNS7VCO0w{=ZAD63FpB)i{N%FEvvg9e3jBb9l7zPGNMzEh2-3*x*XLw0Do<?Zv2aiYxB2s@{<V5J*6V+6qfm~|RLhVQl?
S){I$?}uiDuQbCo{?Fvt=-6k-XhCE383FGtM_KQN%bsNx{nk7S(N|7C)^?&!@zteA^GH8K8;AZH-@S@b->Gsx74YLI!3h@vufb3u)T8D<4;U
x=7EwKB<ag{nQcJTi#OLGJ^dR$ES!vr4h>>ZdNX+0sNTb;w<1yKhpDyOM#n3z8?MZvnZ#;D_EB3*QwXqFau@qtLLoyiJD#@R>0=2{!r#!zL3
O(h9oKxUX*g(O0OVbtT<X)WEJkEuv|t#HksGh0xRidc!PpCl^k10+3Av8N{%hfx%ASfeXzFeTAso_T>&6oN&PtPjt}hix+t4|q7G9m-wnEvt
t@mU63cg~%t0h;W;4n{&B?O||VkiqI1YynIG#GZ^45VLcRh6$xgA!`PLRT6R$18UkKY~M5B{g;t5ja@07o!HDZJbe<R~WU6pR#T=H}!HA<rz
tb+YqdTpgJPl0*UATP*Fg4dQh>n)|^vQ-ob27T*Rb1XWSxU>nRT?>BCSxk6gWTrx)uoVsTV_IdC^JiA1-H^z9>$S;g*hg3Q96Gw?ogWRgKWV
S};>gdr=yOS{beK-j2elCHg}MSAc~#h2=^{ALF|0z1C~C&k-Cv`{a>8<W1*1V2EAgk`O<Ldw`m9xk?-h}N1Tl&Uiwf0(=KHkcYx(__(=We2+
wjH+^n@qQ537gzgxl&3qCM=uf}_lZ~@TZS>#Jc_GcB!(~O&_6ZCmpoBluW&%fMU5%|OBRP+M_5$)AKq*r&&!0MNDC*ay@y9C^{J?)3sAY%?0
7c0xEtj&K({7RcC}o7nUYRbt^TimOk`<10zy517kR-`kW9bY4gV-Vr_l(Dk?e-m^y%odcz2%!eh1FHr9-fwMJa`6(8`SV;YXQ_#ogv>MJ)6K
|9_JU-e=_k0xkLgzS%Fb>DzT@IswYa8a7+l))4`5jz@0WWjf&*N2qcVXAuXDUg5>e8mY}C_WWkZ^9;(40->hvkp$<gIeUQJMO-FP$(siznp<
;xDY^0#_>pW3hf;>kQ8#zO0FYi0ZCisy(usMB&~Xf4;W<oC4f)L68J-+vN47$e&jBpC8&G&;J`m=&k?O>*wF=-UDpRb1{j1~nSU+^pHXPOps
-Nv0_!#nPLgLsPeky)4gGli%l_)rji-H2qf7HZ_EX@;YcY0vm<|D<l#eq68as0c4$UgLFY3{=k5ZHr9Fb(+GXjH&(wR899_EfGpB!nMdmd_e
1+|uw`Rj4)M+-Ak~+b1!eX$+bLh6s~b(mj%$70B||+a_<SMW$hA{}y<O$lOgy_M|bVRyC%5S-g>Do=@XJXVNX(@woYDyaUtp6#*I}uGV}(qp
Pm}9SLwYPGu<s;|=dWyPrw?^+}nE4(pJlWAiyc4=gI1fV6>nFJ0N#oPy<AcJ1&j=P%`$8h;~6*-jtha9oWd;QU+#z?pfHvzLClM+oji0pr7x
^rqSgcalXqV*?`e`<$Z?@)pr`W(yH7D~$^1i;c*9UO6}B(=dpm;=UiQR<KW90F*I4#|%jiA_3sLw5Ep84!-m4*8}ZIssQ&-?};VmaTFDkiP&
g)CqM^>SggeYVH!R9NS;$$brn2bo%-TQeH{a`(T!6YA-Aq~X@4Z6YxR3kpxg2_s0lbLFHdrWW1r36xgotYsehzN4JcJ;4L)$hoQMkaOmfp_0
OzE#9&To^-#B304k!BPub;Cj=R()twoT@BQ|9};-zJ6BkJ2*#U0_PAu4tY#m|QXXTYA-PvQcQKDf%I`X!(;5B`1Q0ck>k53g9b?pwUdnEU2(
7Rx~D>&ze(m%eO4&>^kq4sj&NCVS~F-pt1ByM1%K2uPF>Ox+XS$09@K|ZV8PI6Vd?da~R*pB@v)3c^8+&AvmE_DgVX6kd??h8$Ae4u9O)5Fv
H~`rWmDRqj_uhOBVtm3VATD?Vl3A%H_S>pNM<l;jCbQdp>$;FErVH$(3+U<XcMJ$HAxRJ?6tQ&NVd^shJeM>4_j|4xkPr)Y!!t#|~n8K=r2J
7X+HyRd(AphU%w&S2gP9B%M^)-IR?JeThS|+j_bg9v`i%PKh4z<~Rr=DeyEcOqBJiY<WhTvs8lSysR@>DoqX{P7!{bL0T$|+L`9*khR7P{<b
XJ8W90Q=m+F);jN7ACTTz759Ao*wllOT_C=IG4a;GV2up3>ifW2uN|kvrKMCTKVj0?JX+D2~l7CL2RcTdCxfyi_*;idEyN~m%Z&He)C!UuIv
#^0K510+<?$ULJsa^ZO(rWckyF0x5cj3b8ef^N4x(i~Kx|$`zX*Qqs$0;J4%x`QpGGZ!ei)pY_O<3XUkqd`)%bZaR6!A^teTJ{5k+1}5>RvH
uLDWHVe1lbInrGS}E;Z!B+&eHel!O=>V4pBlQ<g6-d?DzUSdcp1Au5A$Vc$BeBmMi8+m@7Oqz9TVnV4)bdc;y95dF_bA2R56ByrC{w`Ev}i;
kU5H}<&fe;J!k4~1HYgn(nGv}23JUpPM1{Eb$jX+sy`evJH`7(Zs_z(>ycDqJSWi30lEEf~|sm9}jwbRD-vcQy$}SV3!DbG62p)!t9ON>2gQ
*pc-%1@a78%M|Vu2Ey1LiSKPZvsBLczi_p_6`h)zmE$^_$L#{l+wEOez789P&I{cG-p&O}k6`!B*c}@&(KN0HDa#7?K;EBP+-dy~A1>d6pc<
;mrJ498yW8lDitk4Z`BuZX=!Qk<5-J%EvIP*;h7<8;4l^fgBSN<MUu=}8sgY|ZqAtI+;26id+e_WO{N1>u3a6?%17kaT4a}R;pz0oY4nr>1&
T3+oy~mICnSG_OTvPn3`9Fpdzy7`ZvW>0mjeUSSt_>>_h{c)E&g!&VUEs0)($|Xvg51${urN}>PBB_Sl9)_)tIYLM{qD^cuHq`M)--gp*cyC
?V^I`kY%@fEL09?Xp%~zMRgm<Tu6VAUkgLXCMYr_e_y2KFwy~GuV)~oEJf&hLD|3jZ19&E%UlUSsIC601L_$d6wEQoQ?`Cl5$OHmy>%vofQJ
XjUR2l*){9y3iA+{Bk7eO^?;r=3IW)apnMAxYUi`n<RK%Jct{TO&d4ZH4jzeFsv^@&U}<1nBKRx;fP_W0g0FLzKvV!VZt#{-#Bzq0O06O{4}
fA5xnp2HDR{H4;mJ3=3}efoLr*1%z<MeC2VEN7$z*QW#aKji)shU&p$J%6p)87`dJ;U0lgs3^OhC+`pquY<u6bn=X;XmVHVse1QYN3tnFvv>
h?I4)^fOkS=fwgKC(7N{38^yX2bk|`Qra#>34uh`j2JSgx;1u)DC`1qgYL^^=1=WL%^=fP^ia~J(q|6LBs8i!@YT|-j+^)1~#GN8|LV?yKV7
AVGD(!bsEXr?ep@$8Q?@mp(PirDo<D6MtpdkrPHJfh@F?~dfE^h=oJ&T>%sX*hr}Qvt4BeK&iBK;<n7PB^8)22;pU2X6KS{3Vg323(;5VT|(
voH5QW<HvAt7Rh$2&WON*qOk_>oq7h5`puV7<^w`~AWzxU$H3G6CsYsi*=ixi4t*&^W@nakVO1)f!^A)|@4PkKXkj7rSuXoUu06Qtyq4PcWK
{_wo}mdWWjs<EybY_LGtuS!!=qQJ!B^qp+DCLjIwmNCV5qa$X{r93(?015wWkt<O~i}E*&{}kkG+#0VOhBzdAg(neGUF%R*-H_zcvP)Kub`a
F98e23+Kd^#CH(eCb-xBFMod~R5tgn=2uvC+dSzgmHuZzO-*Alw)6mJRWg4*S#d|LAHb+?SsCytp6DcXuE(!SN5OvMw-zCB0oT!dD}M*v3b&
+xW-zjx1f<!#WSz?JjA~c9lpxk&q#vV2#Zf}B<#;rI1HlLoqd)5uCQC*$9_c0a04J1T`|X_lNpd_A31klv*Ia73(Nk4Lu?geWbq<T7j!!`gK
%+wkANlzAPTa6%0H_59LDzfF&D3R7tKGm=EYo<6-&slcS^N50*(b@QL>Fqz<wGtw!sYs^W??ay2c6yfy0-bM*=`0KZIl@)vf)ROx8EDp%WLe
$zKHZdzYD->i^Ez1vw&VKA!i0TOfqCqc+-B9CfJ%@vgEEE%g6(WISzs7BexTsFDPHn125gV>*CW7kJEb9K@Z}J%VbQ6T_NuEn1c1t!XIfGo?
?u^TpVa*k|Re>GfBmoe`^sb0!?MSD;YpV70p@YQrPMvFd9ZQ^g^MesY)n72l!1OwUAT8ASE?J+8fzzZ~*18(}6t~UOSJN8?+mu2=I3WV&&Am
?4%VXm$mZ$oF52cMhk~JTT0zg|J*>MTyaq$fet|>t^}^=W5Oo}v{@GtZ#A=r1PH%M<?HFV1CQ8YY2_VRP;k*xtE?XX7=$dCgh0_?n1!B{K4E
#(ERkf_6YUsC!(T!!TN51%&J`5fBus^xKb2IN<%<O*1<54&a~)WLXCx=;5n~cv0c$Y6d{8?eS#%xis+iA@DwoO~<7&y9-vXkfpupSe7fHj`_
=&7n!?vUWi>+7Sf3;~Ffpp)VV$;JanD-rfbygNVFbeP__^^;;fzP|v|H+GPY1>U6c1u$>tBt|1y8n&a(ye5hHDuA>8ug9t=V$Sb<}X-{gfb%
o1V2VUk>b4Wo7x0zKj#3Fu+vA+E%dA9b&j?wKs5=3>;vz#_XVZFe(fPK8@>EF-a6_3|AB(#4B`cVr+B)zsGDufi<*LOR7TozY$s(I*2UJ+%j
(y&#7VT|!*`M#z^d4bUY)!Qr)m$Hu#xcBLrF!p;Q>E91@@LFlKToOp!mzvF0rp~TN&UJ2Kf;N2p*27@8c8Kp|eCbKa9RIuG+Ioc%Ypf6a3C<
Xb8PS&uFSKqF-nAx|im(s|E>X>4j!YEhN*&c?)*$a(B`~!vtA4Q;hQ|)dmE1ytwhCDD3JC0;Qn2eMf3Lb)hosj}${PC!{_|ys1iD3keq;z~v
FIKt@hF6U!<b%({^$NByViyJphjmdf5@7=?b=rjT$I)qtzizN$%j-suMsNy*KnU&WE`xah4kNy;8bg}D2*aCZ7eN4i8`(oKBIqy9>|T@8iU_
yJ+^XlsY|)BE~_$^3wt(E^uN1~wcx{8B#A1}I@~7<`O!DVwP+gTQs!@$WVv<#r}=42%|F_&#f*v3DmCORJdz2f64p1Obob$F6Njbp;_?C{hU
O5ZK%xf;{x}rQ$+<t$;vnrM*eJo`#fNic>n^ILe*7_BMK5FHL&;IAoDy?QfkA>G}x8R8k<471SbK`xlwWbSx3cLASB;p$GJ<8+}Pd<7SIqS$
)RrzgsQ&DT^6B(2aGN7bA+{#i&4PIjq_ml`cb2Sq8F4)v=-y9;2H2HvtQ2+g0}+`7?MqRnlpp?n;D7T<1bCoa7Yv#{PvV<q=-pNjr~(HU5BR
txbmUY^}ps9=BqAdh;*47o&GmkuN&mH<eSreUAuQf#krO?`hoF3hJp~7;%rnix_jUZC=-2P<d{x=4_f#)Vnsg3BUq}+3QHOw*@s`x+MP1sOS
+(Iw0hwb8Dp7L-PwAd*tnDKOuKRm4Ha1FE;SMhCKg36LmN&=^|vhGK-B!$!s_q=9OD%9fdI}QV1LZV5FmqNNtX3-nty-?i<BGS35wHHiZkQA
L1Kx1t=&0i^~rR=^uBboJqNB_6i7FzamDG_9<lsp@)BPQMsr`9n9{&!irGBS0W>_jM0Y913Ic6Vyh}25>lop(A6UP$qId!TY6qwYR0tCtR!Y
rFCK*1A9ER9cb+&;ApO$z%L+4#)%X`D_^bfWb0)<+%(>)e%rBA!7oWm}Z~gkG#meX!Xmxr^Yj<j|A?4kZF-E(~6|@jgM?P#tdX`f%boP_?@<
44E95_Ut&}iBC$Rr9?@}=>2IGDnB;by*%{8KOp{es3<S>Sv=Exz@^_g~rl#vV&#<?tL1uX&GoLZdjJJ3Hb>mKInavr_8Be({Od)vC?m?_63!
bB_1%`E|TdygHo=rg30sn@j%-gKwuO`db>yjD8!Sou|kL$|oM0)LPZ#{|$`)#mItC;h&q5_F6xwI$7!duM~j(*2iQiD;V=>>8CXRBKF_ph*`
%n`ePYU{*kYMQ2$U8+~nMHJnQ*AZ>07@r(We=BkRd{pEqmUAl}CZH|pp|3l%a_)<rc9wj8;>*m?Evmi3dPOi2-3NIj4HKsYz2@QOwwP5q{`Z
I<j1VC<t-lJWFoIm$E8Z%u_6Bp88gfT{_+85Zw!T-UYRpJPn&$yC#1I)@ga6FQn@3dD|w43jymkXmHH=iC{2iqw#h#NMlyN&kDHP)-W~u|EH
szDskDP^qA|_ZVvy8d{AVNwX%}?fenRy&sS#NOddiXRQ_@fChR~Mg}j+q>feHb(l_l4G+oofS(n%(gG6=qNHb0u>U<3(zTODLq*UNa96&iWi
TJ-hjC2j&r=i?#6$ITDj$<Yo4c^HB$ELr+t=Par;Q|UE<yqIhQdE&n=YoEc?&^hpX$DYw2k!*eH=sRQ1?JhJ$R|Pb&eFiTTdHeXeu}9!o$}v
%%ZE5n-lSd9tuXWt^ozH&mu|$wwdxY9J3uC()&|>=LKrNP6&apzFuNGjxK}*OLxLD!{M45tXxJRSoq!A-dMA-A(eF7-2i?$un#eX5zpcM{Nv
jIzt3?NhEICLFuvms+vy_Oc|U3UBFlr$fj{g8235ZCRi$v7@y3oz7k^=@)q6_jwC_;Tx(2t8csZT+3TZf%X+rVr%uyGF<a??i0|58_&>c_#?
F7C}_{G)v=pVi&$(ieoV17n^%@y5Az^-L@2NWxb)t!<OuSx)kC%^;TYDJUCjD6zL5De3(GY);*ZC=&`0ge*=<7R*0$dBo`P!8*7aZi;O_#1)
C7%XMj`DR=0?6Ra2R=HHi`0sp`-HN}lMV&4oiUZd2nu@}d57{LB5^lKQbKFBy<>O7;oct{BwUDGmj2YFN@We0EnXQYoG5k&}Y(h_fSsd&Z&v
}xYX^-Z57A|(vU&%r(9eZY3Y<PTk9VZw|(+d$!!A|3tv%RyotT^yJwWq18gqH0;+Xdo2V@xTB`<8(2Q_snm=E|g#GNKCb5JOdMQ=_9$?v^&>
*<j!SM;i{03jOb1Do0x_XmGdp&Y0Z8-nt<L0@T=CLt#7MC)CPzwuX&8IWIawD)$}8daCc(i+RF1b|ioaxNBW8HybIFaA~%UW=_P*80~uKlu+
#fy6GknV5kXAoky)QsH+^Lm+R!-C&<Cd*SZ4^B0Uj1BH%2t8Ua^@711@aUXFs1U?^ZFCW>18`k+-Gf)r3ycXzz6irqmS*m&w1U&*#HD3!`jZ
D`u4%iz(`E2%W)ptq94Ar`Y6RAL6TVS!HL$<kOQd!w^D%nm0XRa)XB)?=e{SNv4mpc1OW5iLF9jB@i6RLmMrkOA(RNZ4D2`7n+?SX<*{MpS@
a`BUWA{DU`T_repnj2ir|*!W)JQ2gUhB5U_6Sk_L+3v=#79ONJOJgTcue6gZ;TIkQDUK`u}&-L1#F(rXTHmCEIdL!biDYg!-mn;i2!Xn5^GL
j|1uH<1%;_W^s8usL??J_McNW@eQ^ZK+|^%sS~88v=yJ%dqiugY;RM~Q?gr})rQTQ=<bmf~(1kew2=dB3w8{H}Lh6mD4iWT@KCJH5*ldAdWj
0l{JJ#gva85ijYdHSKHH2Bjs2*LFy1w?^DT-IO1G%$H^$B92#0RGrZA2x{DCd>O1(u0nltG`<j4rV?mv0VblfZGr;iVCg7c@#Bc4R;!Cg)F;
Wqye*UMQ2xQW^Lr=Y+P!E;hcmG>&$kV~TzV;Cv}NfB#h)yPew<{!NVYG5KDg;P7~%T9@l7podUJ<7k5)tHH{4GCWNU1Gq=myFm5)qgIZ&T{g
6reVQ{x#OxAI014w**Hd%}755M5qTONRb{3-{d#rRlR$+KY~T`9RBh%8jqw+9b{>sHDxW&z%ebaAu5+q`|u4?4K=V;B{mV(bcs{0Sz;DqbM%
xZfiu#Wv#M1PgL4^5w5oph`y|3o!+4(PT5K)MI3!KJA%0_#ZR-fx=<%9h?KfSHP=;6H0JBxprLe#3fsFu-Bq8WLfRh3V29bapUT`Bn*nNV_7
}tTPQ}BedZdW8<hcM$U06m0IN9ngV31R(1N5YzpcbK@>)x;8(&6ay&X_(q7@q%TiV&!;+i&-NtccoXSd6pIGGUb6+Di^<P$8kMT@dm{5kY%U
r}OopIzFx=Qc5f%;9kscp)Bn)W^kvoImav`s_yX>M;U0aQ*P`|#t+glZs21qw+k_&`*<Jg$ll%N2s8jt4jn+$Pv@uKWX;VaDx!4zvUPCH3`6
w4&;dM2j{_+s8Wn4x9m1c+9iPY;l!b=Y=|$H%2t+(NR9@`E9Vk-9`a~@u@!ElUo{YG|ivqm=0a|_tLYFk`sI}>zVvk#DfnN*$$2LzrRpgU=G
E<%|4o?RS{giHyxhNbk#hMsFjsuUvyR%(;d(Ue!H5y@x&LnnA^7qhagH+vc!kJJDXbiP7ivCHvU#9eyzj|7pwXnK>Nn}ThubDOwA(o3w^zfn
z4}zB{V*1E)jM#Xt|6&am*^st<(9qY8aail?YDLLhwMjLpNg^4N!%$^>EP#F)NLBBwGEd4I`uJs(f{Whi+Zjk?=ROnxZb(xw80i<21@_M9I$
FH-&lH|lTJcpJz<1#+1u%quEpft(xZ#AA-Tga=edCAfl_4wqLs5rV7|>3PchIRYc{Zoe%0uG0*A!qxWBjv+@;O2SacdKT<JBrQ%daDapxtK>
6SGsJSY>L*s-1H;cP*SD>BvGu-CQ<$on;a;VqNaz8|q+?{#%%+yw`>Var#MZnM##;&1`Kl`v4#h8=F=PYd)CxdZmCv>~iB6jv?l~0s}(-q3`
B+h1E4sF9#7*g#?{}8@onI(CLCWe$F47gI!aEmCx+}DENl4DiYHUlM4uNh(Ij4)_}EEA4iLDtU8szX-@@RK|8|m7H>J&l(Kvm%GycMH!fL;+
oFBQYtA1wv;d?{wK=u{WqUD*ZzcMlDD4x%qLe5cB(4(I`(kgAr}D=vP72|Sf$6>_<G9(8eB7K^+>v#p&0!qRNeQ`(!7pr4Hdu%N*n7O5ls$_
lpzKx}kp@-QMc!}a5PN|{A+1;Y2O>v)qeIc*U@Awhd!@JlS?l=Nt~<g}QhrLj49pkq6{I*Mu?_#<R3ugt#KSmAQ1=e=Q;%1^KOY?H8E~+_fj
t>!{WV{$`x}$X$c^sFzt_@@d}WK@qi>9+jtc$ni-weh73K>p-=*X>9EwzyMP2o?v1s>BwF?OrpDb@vd@vbuB$_RY{!GJAR05wndY62dDG}B}
OGOh2DE@5KB_Wka1gykMOKWUA>;b`+^B8juogX#wIXP7XCTbimb=NnRrOc(SBUY!~JSoxzL<_*z@%O89_QS`EPia-lL*UpxG#p!d<4ft~@Ct
xtfK7A+fFYl60!lyVHwkwpm7dUt<jy5_hWSf6zbDzwLGR639~;^(-uJ(_-TcR(cwaeJK&ZdDGGA=R9EK<&*Vjq@H+xo$1IXneHzgsep3XAsu
d?x!b=y~n)=22jxhHGgygSN7oZODWMf8O((UXt2lAhHY&>7VD@xaIx^Ks@TAIP6Pc6H^o^03LQD;oW1w~WY`g{T>q3v^Sfryf=lNE`|0hp6W
Go*W4HPV>SZ`*yWevr7?2-~vO0r97W@>(=GN_Yj!fm~;Sm<9VRD=u-UcO13kXqAm4|JKER!5?#fo^rfvq(X^I5c@a<w?3^Aq468Y8bkock>$
8q@P(|<dSsl3*qr$WPHV7<!di6N}re*@;sRCl2!!6Yf*&$-YNgH@d-(%|?Z_ZJ#CHp$HSaIrO13$>W<(ciN<DP8ox0ru5#hTb6vzu`xbn}pH
_;<NQ10|Hud`8l0o*G+EKoINh_l}Dj%Ik7U<TY<a`bRhr2zwWx@t^Ck4Y?O6>=bYasZNA*&Bi7iW^Xy&3B+&13hC!@+{N3tH>)2i^u!kR4e~
ozG4x-q3C_cZ16WI+C|o*klb%Tme9OJ~pnin-4a6$QdwOB_32eZpQ}Sp$YxRMOA(iCed8@Xawt}JjXdn7W76UFE*oM3pG(Ig3nK?ayN8)|R>
f;LhC)sV`y&9TS^5w$Z)qqFy92JosSNAULDuNWhV!?0E4;u!}f{`66?WK>%uPPpz@Ue|ryW-2~+BF*Sv_-pBjew<5gdHhXBt?A`gPMtRnDZH
6jh1EdHf<6)?gKheq?{<noNIS)W5$4}I=!3<P#VGCF66&rRtkla)IZ54z!mCe_AAinOaP&<celiDZ>&qe$<lmg%~2sEkCsYzVmQeqN*$Iu<r
&(gsXsEcgg(di!BbB%Pkb2!=-Ax;nv`e8=Qwa-FCML_7EUrN0hm`Cfk}-4B}1;=SCth;`DVO7GPaYV%nQUV%h!{EF)8^((Ruz2eiW_P+a?$?
*goYQ*LKtdI$*(_tEG;EK$61pV(50caR-zQDm!GjzjF-|eUUq>!bLM6YO240&dh%rw*JYRCU<TPkgulmNstWEh#I{^&|Jj$SSvrMf9CSrEG2
>CZy!YC<<7v`>l9E%T1IIXm+^hY9DV*Bo)}r4OMt6O?F<v(u8eJ<h-bZ1DE-lD+S+o61x?G}{uHpM;Dc9t0JUZa2A?jWE&jWErOOSUKZZ|Yj
A~A4o`BWk%R}9#ckSEnlU8b-E4Q(ZSH9u2;J$#_W5@R{)5Uqs)iaGXkPO+!WwY1CHZ-2A2h-W=ZP@XJ#peA<UymkNDORM-@fvu_x~361^0~N
CHL0Sq?9K7pMDm^Nr2q#9*C%ZvYH_M!!_TWwwd;)??5D9JUcTF#;?_T$f6~wEy>i$@XQz-w!;kJC^d|&<5w5rr1dwlUThIKz7C1bnsC780TX
(5+`5-&JSLf^`s7w=*2Hjm!D(BK;$_R|Th_60nqm_vPt;GVO;zcW8>cam`Bfb}h?qVIpAiMzK@+1=`C~-%KV2CGk-jGc>!($z<e4?MlB_I%S
5wV{o;$}czhHCd+cVEJFJ`v+h^l+Sr9$0nD4J>F+EuU?i^lte`*pZ-4v5KO2z@2{9F5+>yW3qFc>l<MAQkxUkD@0ojEe}oxpYh(HiO-iKAG7
%iWy)c>+8FsuxF8RHGgbG8b==MQIWz~1_=v1~r3<vN&C~e2+5A&!U*Lo}7EHYdvZIYIfvc)@z~VZJ2^Uug9VkWog1Kkec228@7DvBN$&6iEx
EbQ+gU14~kBR|mXg*&A)S7O76Z^e@0f71c*#Q7(2g=|#11TU%A_!s3O6f_k8um9ViRsyp6@RS0gsLG=*YEVo$LzPs@=W6pehoQS%{r)N{~Ud
_Kqa}Mz=(E7wB8h{!+7_83{vjG{)U@FM5!@*4?HDG2tsEbuDGCUi@&(wX&>#+Jn9)W^kohCNVo(psZ~m_wVE2D=PKxQZ!7no^?14#$*xIIXp
4+@qqxjIr%6Z=C`;BYhsSebNa@>4>pX{5n00Ob&NTq0`APjhTYa^XmU5QPf5=y7CE;f23F&>0oDrJ^2Amh@XhBfJNQtcW&k+*&SqY64*3<8W
pgxOU&&7W1thntHvaBeK<tlxf@i!BXL9C(#3^0gbZYE95sOjHe`T_P3j6tTK4H<|WF$|%pm5YiRGwMm^kwwT5T9Q+8#4Fa^H7mUQ?K8wR{LO
Gc`DcsbO!GJ!OVjt`-}W;7=zgDR>4-~)W8S)Rj(IHsYvWq8W(WQ6FYOLEmQWy{=L#$ry)hlaOWm7}xMrYUb0>Jr^@`b>+mzE8%FE*@jMgcpB
ZEYC)p0BPL<piVXy}dDQv4P*Nf_mfnB;owYw2dV3_Y10!}Zw*Edr8R^$*<^dpE%QZ9M;88~HTtzfO>Dgyjg$RyBx7ez%7YOE~^6J2MTt|Nhr
=O#&O|h8HOizvkaMnF`U4@Iffr01DqJKQ)bXEq@@+>7(gaUCS9nlV+PXjE!mJ<_|@PzOvibk1qbHVYqn=HE2!p&lAeAq~+k&$H(XzHG(K3O$
x-(yYCs;*vGDhhtH{xM(GaoeFfSEeL;O9%is9UvNDt1YVw8%Jx|91O{{;nqK#JJD!Q!Uvr$VPgpXI!Ho%4m2#?I+>wLA#(H&VIs-sY9)1VO8
b)dE}Vo6goEYSjP3Ez<rwAn`-X6LB%H2p=<xVJ{u{EN{s&JnZ%QN_9eTfg<Nuv_Ngxd?hwS7eY$aUv9WQa`jd5-oLx_<uBt4`s$=;!Rvn;_J
~Qit3o{(~Vr_ojyJ)H;9wo=KNI5L4IE9AQ{CHRopHs305WvcB@`Ii(H;_;Inz`E}dvVQmv18Py9HsqC-6xHSfSJj)lv(SX-3XW?+xoh~IbQ)
?x`NUiH#xSw0#o$>c$uz|%{f|JQn>d@#B7S9;1&F#_S_;{870HA3#vq7U69WnCxDIrVNjHA@`9MVLb&f4rI91YIIm>{u;xYIG*(jpwS;HL$N
pLZ>VS_pofp3H*_bO5l0o5e?7G#oFFpqwtvtW5Gs3CP0LFc0QMmt?QAkYhmCWmLE8V+}O$GcO;I|if$#VcwZZ+3j0RC0Q##Ry)J{-26f`n^&
@h}HJng{rTGTfbxD#qNHpSWbDG-0=G})4^*K!kCK^BGfXe8^)^}lbT*^Q?NPUy6qtV3WOmT3`IrnM%`oINcyoyZ2;3)LDtVe!?X7OCP<$yYY
6%#bVZ<6mYJEDDIHr;+_vawLD#-HfJ=resu34S;!VQ-`vX1Gu>jNLup9dex=TsxLepf_&u59pTyS%hI(7B$P4*h~&@M?I!7O-eT+nG@BjiRv
(6TTL=*txmFs?fZZz_AFZuyHhrU4pxMo36^vqMQR$2*@+gFa_4jB*<1}7$q_-nY$JLs5=%S3D5a=1Bv}t_$eR*Jip-PV{O~Mnf6@F+psr?IR
3<E8!_6inALzHybB4%^eKK|;)PFZ@4+Ev80CDx4t`;mwnGk~<M#hjixTN*%u~9Leix}{S^aF7vuGwu^xEG%J$FmXraoHXb0bTE<rHbhyF&5M
dTf$E100g?Za`DG7!5^Vq!4ipUY8~ktk<GsLp^7N}o<FV1(yGub8oLiz$;TxGCtZVabb;>zQ^N_ez=Bmkv%#mJmnn1#^yJA&6B_Cx9v?f5-?
4cMc+RZ(xGXHVG&ky|57&!?)Ua}uaiy=`&ekOTK4HUAixI>eNQJ+BW4#^gYGqKJs88DmL+d(e5?OJ3+@P`*>VH``iVqEQJX_0^%4S>m{&_VW
$<sIbFTsOQd_1@IE?RHkJkzn|KDBMGX1O?lg-I>$qYTEwICX=GY_ns#iqgdw0EJ3$SQbWhjysPL*I<D>o4S~FhowbhUt}II*aPqkV;j-T%&V
!U&_3&xM5R3@F(iAYg1e%h%VS0D-y1l497R+@g~G7Fo(eDx0m<Rr#<BPBTa?T2nDv&e-xu?$i8itcKNrY;N0e9&0%a}RSQZr%zW|4xOtICsF
qmYxEOAqH60i&2rrE7?zSu6m5hT&Am`~xQgLvDl#SXM0(0y(6uEu>>%bj~%%vbp7jIWNuk0{=yI2Xp-Uk(bEEeJ>`_w!uLvG1hBaM~F@X|#s
gUqdQrpAApIC(rd1uGuB`%QbZ2QFH<Dtiw@&s;bF_Q6p8)=R66tFsCUX+GrK*SEZmFS_!90dpxN1wo)az@q^$=HjSY+#|Uqf24cvZgV8&&KZ
i>052#UJc<(dMoIrU>>aJ-18jU2C!J_o(JS$>~CU%uKHhgHzsC`d3qFt`AjVvq_I916(Jav=Lrvd<!nNIaPIW|xl=*TqOrhEn@sc%!i$uX$N
V)5WV2bqR$Jr>{;;f=$~C?eV1Hd?Gf<6L{*tV(TI=**7Ad3fAq8a`yfCB?|hj1bbtM)$m;eEYN>NaiBgRUmExnA`S(<--d(p2m$<MU$gbK;E
QfjvHeFX4+Z=m_>u)7j!IQlIU`IT*+P?pW!;8ga+-%!<is}T+aHp?SF*WcZ0sF4gE^~N#7ox9t9h|x^&t37Z0quBbN$~=y_OlwJ=dl12A_&<
Z|VBwEZgRxgLm#0wnKEG8#f9%Kxk*Ol=kSvFEAsy+Ahl)q7llbo`s5!3UksU0lX$HtT>^7fm8;0SRuogA{vJS(*A(YR-;^#~JRy&`T*7i1A|
w&YYlBD>!!)gH#53#hPaxFTuL#t<wG#i&TdU*64#=2}>to@R@FCDl1;T=*G#05H*ZR=aS(1mwFmtd`$wi<D+;2ab~(tE@D0pc(0`+$L6r<tq
fxT9<p6mD}{Yj)r(E_T5iPW6|FHFqeoEy-Dxy7ru$n|TK8A=t1DwwHvv1jLcNfSF`zZ#Xt%(&wT~od5c{upQKwG5iM&!+ZF(9J0aikwsGe^v
_%#yQ@Luv#^fj_S4AN*oAxdser8+u!_y^?WNHCGDzF?8(vkJ->N}7D_HQYSYK$gQ>e5M-_)!|d#^gKb!TSE0e`SC#Ir05Me4f^A?o>MlOfXC
rxAXS+CuiHEo<*E)g<2xPVA6t<;KC+QRCGB-8{OVT3^AjnLj8TJ$VFl>4V(V)#2g7Oe%aPajKTE1usB3;67w*{9GOtYSyZWu}3Zc9TGu`r3t
XE9sJ3?-xcJhR}8*;<oyjHk<RT<67jUg<gD??=NrppJ~V6$^hxmmDM1Lw@uP|`?Ip1P`5zpdF*?>BtOvvThcCxW_pV`!Gt-$~R}`Px>tgOEw
b?t}ZjVi~A=&YZhJHe0=(#sqRA?xU0Nj4h4Y@TpIi{ngdX?UW!hR(ILPkKREUVz!&xViDHHR5?xV&KJp3rpKDfrC}M1)G44M*AkoL1Kt@XrO
@L0xQDkaXdsE@AssKxLl;65UG7*mi{Of2LBiz_a0T157<nm)=ovr;9S^72EocT20{?K7F9nOmWMjq2@N%I@T19+GIEbD)ZO&w>H?r{`b4c!d
-jTP75#1}sqPAS$ISoY)W&SyMKZ#$1R_$hY-YDxv2Xr;<Z!{TY^N;7~l@I<GVmIYv0KfP*ShTm*J6dW+M4~22TwQB=CC~%K>qRk}b&sMGkWP
qdKKu=az#EXeE}Qi%fM4%0YbO5D?1;<h%5^=sTYM^{spY9#M)>?~cVi%iSFt!P4504BMEJ03qKhUPsD2O`^5iOuG11e%@}wqKDVdY<#PzT7=
Yr&*I4FH$rF{?}Ov)g@%o&(5i8ph`Z&E_6vT}`Y1HHbpQyxg6cpzAhQP5G9dnm{9HWrNl7H^4Jk@3cUV8WGCHTUgam*eDADDIVgWb6|G?SU#
-kYI+*<}JTO-XTTTq)xVd04P(#1mitrRePQYMbeNLoZY{gK(R<%H^~z3+;C;|?ys~vH62)SImnU1x3LVpaJ_7gXVW=o>wHcCE1M=AEfyd)fr
|hhZDaDox&XT%;{z`>;SJtG)G{7oCH^uZ#-SMp_63E63k7{BsWc$cYr}bGnO%xx81@3hnubQVJ9bLbij6I-p!ecD2>(HFE$$Z5ATyL2unzGG
oxR$p5FHOygxH@1$m^MoMXK@*mOgfk_jDVS23qRBeB9Ml?RvzGpPT?NVv{t354z^wCgO&I0Wj`KV{U#^+wY2Aq&G+<rYTvAJAj4pb?^bIiD^
dNUmUw~^+k^+SHcYMg+8PI4RnFYW1-m-cPIhS<?(RN`bL%n(!+9(gXWpp=cj=ERg+sZu^E)oo)<Z*LK>+tO;gNFQL88<W0*CALu2Dw^r?sSN
KCb$QWUwsg)uG=WBIcxTMfNI!M<9F_(h`qBuWu?=;52U@F;oFFk9YfJz$Ft8wGWH*3cRBL|I+d2O9JI?cV0Ht{i>-m;`ZN>3m%_*c31Jnc^T
ihre)_H==?`euUT|b#Gi)P?urB`+*1O7bk2)M^v$_$-+mZwajR*Qg+lxm@1%NTY-{UNI%h#U^9=mvs{pOoeg^nSz{nP0*)}mB2;;K{-15+*K
YY^7EcP&9O(Sgs1}ZSPLCaQCslw*28uWNOPxYD5mvq<%N^V6Qof0bQ}|>LDgfmx!+sI6<*MKA5T#@9EdFW_!z5<*@9Wi9HtV<z82061w*AlY
0Msl%;vXq?OS2kLjg?>}-IHUUK196iC`pVh;^9T49lA5>GU6^6$3zny_$oeHJw*LgT5h_<>&FJ<T5Hee9;-_FvYZSyR%E)V%~8NV0_;s!3Oo
eX?|p#dL;Bxlrs(w3BWA216RSa1m#O2^v85q%hDnaTBOZU>s=w2nBR%dG?9x6>qw=*$D1%3FUSzYjNS4lwQB$g__Lm{}I2pL~b=JB&P|}7bd
!nKxbU8=x%i)&;!ONuueoGXkv(__C(dH95u{hudEs<AuDR-AAB9i%dI!y0nhoqc88t}<C-TVmdQ*^a{XbNJ0ZHwaA1Z%Z*YnVao{USsFPKH&
XALSm)s?B?|Ay@4Z-Z1SJnRpXNC9*WRebgz^Z$K1lYHYispJLGgj7JCTIXeo2t%)j;K@sDhiVsx?ZKia6_<@nlu7;cR48zjLbkWa*nN*tjAl
0dkPNSfrv9Z9yZpJIk(LFarPrytJynrnXTUQ83P)y|IIl;dvdVi0{h||sXuA6Kf`L>>Kws&V4MnG<+3B<Us$imNb{67Y$W?wn;VOSv#A8s8P
>h8&U?TekiWr4$s=qq|C41RP9d<c9%K`ROgW~HkA&D3u<20IVw&}oMVnx$u<^tb^Eg!Le=uOzINa=1-z(!Qe50<GmcSpNcI4Z;b$vIEhh3%=
x+|2!cJi{3`EKoEa-*fGm9(kvt$n635`60Ao{hcE&_z0N&w3KwW-iA&V|I#sVpQ0~=bTF1FRD}Xytj=$%qOHD{k?%!ymEza)s37>3hrMdW)(
X~F;zvKvjcl${8Px)-Xuj6H;v5tFXJd<<NaA<qwMQbVhtv}nzqRyM6QrMx6YY-L=#hovNVj){7sc$8MmikzW6KfR%4?(S^!|E^tv9OqbIX~@
{k|1?*=1w7LAhVO>DEGR7vHu_v;Zf)+$6J|v<v2}J7ziG(Z);^HQBK*1W}u~TXD+dM!@nya#u<2PEvpt6a?;ZRYFHmGEgunJ{IZ)9gkB3jvb
vxICD94NXRTHaQQLZJz4Q{@87xy_*+)Ff2FLNY_T!Iua%Kkdk+~?y(3o{?3`D*~A9f0);4=xY<v4+v)_Z)uVMlbOb_DarP{B_n2K4ID6O(7v
$vTE@TZ4iSqI0x(5ORDXIh!6#hu-Jzry;bmv<Q8okc9CevaAj*!<+!mB2cUPYxvXvHtmA0xkV!Y1OW89_0>{=%vUsHrLKkU$;&}%W28%wpfK
Je=~|xzka9#n10ohT!6L|9Or3V4no}2b^0r8f)TV8uP=&*W%GwACYt?DzyO|vbLmp$=!YLs#6{j@~(^Jv^hJPCK2FQ_MyQXU;SC^(lfbQ&9R
fa$YArLr_83C=Pud5odcjRW4EfNPCIOnY%f)+>f-H?8~*eGM;sR|n$^*TAnWPd^jIBH3Lcw9vwyFgZt$(59wmA<CRs|ZNq10=Cr1zTRLi?aV
!!J1<Deb4;sa=2a4+y?8Zuh~$1i+P$WM-o7pLVF`_u7+Y=NI4djCk;{i{TA36q+aWzU@V~}+{(B-`{k<D^Pk?BKev1LQl(9E$GSI91r{!qX`
gdhhnq3zFh{1M1Thk|2U8dRkO8WHJ&<EJ;9QYH2B!qwy{zZ8JUbkMcvpjhZ<NJ^epj;cnC*wNPdq<)7=&55NEy-#ugFqS$D*li{~gljyAE`N
Vj|I-j?V%XR*+fnLGxqGdmB^6$O2MCvkmNogmbk;>S4#1VZPUSBOXVN1X-4pMpQI1ikdTwpl2I#TlNsv7nw=arqG|vVQ-q!p(c{X?`tkU^EN
29!5%O7pX7D|=$0Xl)7hM>Z{b!X0&lqD?o};*FBdSOk8ExId;OPN0lxoTfyL9kLSrFsb7{C&;Iz~zMAxAGyIYXaH-X52e<ACtCmLUop<Ux<4
8Bt3#aV>qS5Zli^%|?5S@-kqBF($9@(hK<Rh`~4ii!q0VC@MQw=HlMG)DU{F8UL{3pyLZUWAba8+1%&rR)2eK9Rm`@sAsZ5CgGK4my)f=KJf
OF*PJl)rG_rsOJh{^CU?=q5$#%LOO27VYAM;7!WySZ5*{3+|QLuiKVN{LZ`)MNZJwH<f7V!7VFt*i1v(>l6D{(+ejebo<fE9)<MUqQ^aGG-q
58%sPeKnlwY{nmulVs??L)BQdq}w#Ra+E0(m--?RyLA<$vzkbu(vB(qzY0Q5ELsX4Nu+rui8SW%6y>hMa8(k%UtvN{#GqnwJ4a&=ylo)Zlz6
#w$=>7UI`cFtGe;Ugl}T?m%-umtyQk!LP)qb62^^LDc9CQwf5G>T;Z~Gp{f8TgwPG0jBr9A}{jBHPc{A0NjrDXEUp9s-dY0u%8JuF&<RIYP!
?eEkcko6^jmNH_bMbek>uTKN!}Q;mQ<%IN3Dr&z2amo|EUs{KNgPv09kfmADqe^{OG?f=YH9rTdD;DB^>>=3R5G*q3Z0kw&fecPl^zEyD|*U
W(lWNz}#>t?irK;Ak2SGnq$U$ru@wQI>sp<|<2?>|9S@{_y7rU1%A0Q!?#_<qbYNx&SHh=9XlNR^eG`hT>HM8p1~cl2mC{cLNpDaS>?9zIzc
wwxHD*MqG>MbW?sGlByv}%>`)`MJGIKy~Zh!Esd9-x*zV<>J21Y>ojATHtg64y0u46shV5YtPgq8=E_F2c^v=4X+L%H5=1{FQ>_pV2x;l@!V
r&$nhnt7Dl(R8OG+U2phf7YBD^1{kaw**K&vY>H=IIhv2hC4<+$E&wW|L-X~(a;m-3{}fh;5`fw=`cUJ0zPH_Nt$b>lD3ksh8H4#^5vb|AD<
&$bb1o@^2nGGZ$4wL?XSO|s-vS+Il)MVBn7XHRw&2wC}2y@86S0QEA6CWhUjO66`%C=d%13ZHOdTn)(b;&POjy18*9n5NB;^qh%?Cx!W{a!N
NhF-d`4S}^Db*Jq6vlHaXj6u-B(nHBfyjUQs1(0duT4OAaWc$O(oijlSWB#7dKKbRCBS5&4sVT4sBP-8uVUsyl{U?tK=TwqaZAP~@?H*GMEw
*nnSb+;gypuq~_h61ep)w`2Q%wMU*kUEb)TFpTTYtwH~fCx?U;r^rW>0K9rlWG+{CqytGiajJUWHkTf5WqAZNaB`Yimx6P;&aMZaVwZkYCRj
dXugQ8dlj;0Krrp*^*~+v9xYfxgsHPV3oJWz+!nVZd2COqcT<=G8bu~B7}Ta{aZSAt6t8_iVQMMtt&)bGpRJEbGf=prx9E3eq2E2~PWpK-QA
<>ZQe<2y^4o}R+6(1oS~XEkP(Fe93TuAyXKY>&D@OMcpki6j>hi&m&lu2@Q%wZI9-q7kMv1#N{gW}NExT-;Ji`aO(*Xu}vc+G3mlZIoz*`Z3
^O*eQxh?;7-?;kT0$*r0F%4dxu%A763+qm|*AFMX0}m3Wi#J$613b!aZl_lgH{sa`r~8x}S+qs$6PVPeAR2DXp8)WrWH{2L(M?8XVJL7z5g0
A|rtQEGQMMkgUKa48{#qwhR<vG6_IS}vm}*!%nfVgHm~DQmEa6UCp!L;6o0KP+jk?O39fA#mJMMy3khSwpW%V3)ppZ$7Vo&Z#exE1eFB>oz9
+?_88|Z3Kxve|vCpSOu2~m;&8XO@F^3ir+`?P4VG8UA3<-V01zjj_ry1uEUNEEJz1|M&Ryn(@K7i8LqY|1UMscbAZ%Lad1HYiv?I&sw1yFJ#
gu)iRsJ8oCHh9yur=qS}S{P9hl$V~J|hgd@$gg*8zJ?sogZggyL@>=7H+pt+V-&ocnu%mCHSO?m6luSwVZvhQ?)Al9YWYRQqPrJ|2-^-lekb
PoHxM3Bem0Svx5-aV{#1+9<ust3=pb+|h;`Os*F(gONQfzNYCE`3w_%;?FVRnU+(r-<O;=F@Q8F_`i=0Q}n;n;v%nW5n?)786O^+Ry3_Cm+`
2)Idg;M}HXW<TtQJ(_3n8&C+>1o;(|4a2)QTgu#bJcFfR^`JjK^yc$@e3m6%8M|1qKp!eG=yvVSPFt`vY^_qPAy3jVN9<St)dRy@2gnzBb69
(W+Pk6UuKfMQaL*)?J(^EI1_&)N@FH%pw_6Xo$LOvgnWCr>1cG%H_1a|{Rr-&Rv|rf>m}pjn^kSRL`Ko=sIQ!pU_(23*xLat8&us?k?9ZqyT
?{gr`hFE;Jf*=B>e>j;rSceFez}=2vcb<o8#MnzMh}hF!p1+v`vT(p90eU^Yjw2Lu&VhU%IX-_Toa?fW7Q8pOG*889JfTYD7l;(U*?yWF5^M
l5L4MF6DpH=okzLl3@oP(Mat5rsr9BK0}EAR*vtJK!QU}|F#Te4>%$vy4CNu|YL$V&k)z>-$P#xn`DvHGa09BUrnjskvB`>4H6W@;|0d5wI$
D<({z{OubtVUjiktX;E%lPOcxf7|prBF6s)3p}<Av)tY&P10GTmSwqen7X-k{fAEmR&_EOUHUeAwo*-7+=iP%;m6-ERn1^zvmFJ--#>%myR{
23L4)%qxpNb^lIyw(O*jLX?;{!Iy3__lU;5f$N_Cj&5fj*0)U_pZ35F+WQkY(}JB=Jv>37{isXy8r6%$<e($B5pZl9&=RM7G-<HPY%^h6%gs
DNX0{zU7**9!|7)*tL&?Sy8ZzCNld{Ovq(=@}aYojt{zQoLveql$8fi#dTL?g64zSl(X3vQ7_S*Lk<n&JI@Y!+|J9r7GCcS;Eg>ehE!Pkx22
*SBzfOhF8wMVn|<}@sh&@f|cUwy$_zWn7pP}!K5ycGVN=dDsq(bYNl*uC7M@MuBa0R8=GyY+bj(|yf>ud;++z7nM81>bTEcZU;4ttg8YYDl5
4QhxrxjQ-XxZ!kMg0X4!1eXyF+Y=5&}pE%MRg)-Z%6F4?TFK`=yKe0!vkXcoW_6el}Nb&&S+XwZ1h;n<d_%p)s;Eur~8N>J#2;lpTJt{3Rg#
fTdoT&R?<uYueHknN3g(diJ>Pu8Fg0w|V%^8EWaKqyxfHzo1D=_pTU5Mg!V;WWnZjS}Jn>q!jc=U=^`n5D#hU^|2(l=W{y&F8?k#R3GC=TjD
2C0ON@bY0+7diZY>IDX}i*W0ACu#hvVF%<+SJ2Wf*{+dD(CO#K_}8C~Zl3M-&1SR4Jq|bcX`$}H56z{L%19Kg;OHDBE@or<Tt%ewM^;jMrOi
XPw;B+4TG22Z)zykbR-FFNQ3o)abs&$U=GioW<c;9k&(URyX(DnxdX1YyIogYc;Yp4LYERlmd<&f4nv7nk{BFp;KB2qj%^48zzxPgl2<av)%
hEXBoBXXFkg4JmZ>0DY!I-y~-4>|Uhi=7CIqe#Wen3^HScw(G!7mXSvGcHXo_O8j<O5aHIBB!1mM;nRrnz#)tDTM<KnCoJ6+ovk(GUQ%AEd|
Q21OR*nXeQ1eJ}&(mi+j<)TXeh+@o9cOhz|y`8wWaUzXSF<{z_qjUW6Sk_7V`B=Nc9GX%#N+EGP%!`I0H$Tca`GFJb{1`MXY4QZ>jIWj=s>Z
;@mzk5*-tGvUdL9rmDiqpfnY3mS0nEI8i9%dJvPSQ>Hu;xyQzn!8?qBX1FNL5X(#&F5!zogXp?;VFXz$ls>QpiF8g<k&TKqFlDQf7$zgqk31
_)_T5IXx)aB)i$LewR=lBEh)gVHvM$rS_=oW;Oegm+k7W`>YGW!tIYw*-JrS(1we^m%^cY!vXPB6^s}!47xBxj#3S&REp^9V3ccg4P|ZXV3X
`nDAgTn%CLyC)V6xthfPPI?L+}2VV~AHJn+`uc{qwJ^`Tbf$UMVZ{#+cfYpqI)aT=d-^Ce$aLo1unT#$gaG?x)}i;37wtlQ-EoH|&BwUwEGE
}IE<rrR3E@k<dD9O@&3wSHya=KGh@1Oih!qa3;c8@#m2u>OU-#-<O1;9*fuwiny6tlRny9f`iG9GsdT-2woNt9dRh5OBmeg>Z2c!`^3NLz@4
{{&)#h&qm+T2f4hu9CjhV0e^-R0-g4s1T3q{RJ2Ks)jmCuc?*%KTS#X_57mBCe4m-*;7?PI7qad~tFx4x3>kr@sYSJ-&IyfKcx3P9r|CtKi{
AFAD6&<4Y}w|ts`O_L6LWyMK)hg9>o329Sv3*C)sa1MxuOWpmn}F08_3>OTxSz;`Hm&jx=zs^6e#+RAdoquT2!K4&E<!#GV5OX+?W6|cNk6F
*TY+7SJ|nI><UyrW#!~zRafZrQ1x+_$MOT}$JK8}xHrMlXqqi>)n_h_H73O#0Z{Zj*I?;>nb8tBNexK<Tl>LL3MGNS`<&mlfxPj9ckHCF#3O
!Md##SXL&8V?%qqeLUJy75Qwx+r)ZO^2cJl=b*`WNSz%|P%f9-KtDteGb`W2Gx7B#S%8DKAmC;`KuBTarm+4d{}>u@puUhs8>N2u0#7PAgk7
p1CuM`whdt$eANd^jvNL_V5(-^3MEkQfmSw_xegjg-?J0*oUSP=CwZB<g7bX8XS+H#4;8UoRcsKs@JN&A#%wPI95bXT*~J(g@ryb#HmLTmPn
>{fCxSv5Gw;K7K^O5e9025Vwxd)(!JxY5ilpg}TDZ-YEQ+p;xnNa}~+Wh+vMk7L~-C+H3te7@<lQ>);}M+}fllgTEHlk!8w6<Z%e0<fnHG9M
P=_U7cTvN1@EjR4f6QG(w00;3AwyHrbB1Rl=+7=7nZ?Ol6xY8rkq|2<iXG2$KI%Jw;eEkO&&i91qY=rPf+IOoe&{&LBB$n;|m#O07uEEBj26
odf=?hT5@P-#?^ghp&G7k94fEKDxQnb)~Vhd(X78gP><}OSr`}3p0{<P_OaUv{%aAM2<0`e*+xIfnFK`Z2WKTUN$9)z`6YN-u@wE<(ayD<7L
HNvOSP!_@$3di0WG*>@&z@36RD=?}mY?gSc{V5av|O;rN_ihlZX_UmTzCqZ7*F?KqkQ`bdCN<(BP<Oi5@BU)OVL!$UKoWG$JtKIMJ@D$?v`z
x&t~waNPq>@c6$XdyY8z>#XD>+=}Qw#(X|>&tCnNNNNEDuchuT+fl4l)J)_{L!sI_W&>mwG=o2+c5EYb!v?KRBJv837U0$e1l<_nfEbY7oWQ
8P(dc83gW7C>ExV~>9Xk2Ryt1tOJ*Y|r2aG=Qs7yTte>imWV?ifmDOL^mX3!J=UkvopUnI=$bnbFf3{tqXzZFYZ&Lv`<q1h&4RK@JlP*tP>W
8Oik}VgQ(FzSt?8Hzgs~7_jux0*`vH!??Hif_a<3>UPjmXrk-p>gZF)UQ^BNiQ4ZZW+Xhz3|I?U{YKPOVtrHjGOH#HG`u+<5%kVBsKCfr!CC
M-z>GaAW5uQd$`?k{JiEf~6~xSwDCa+`o3wIB#}S`u}}e`X-l@+`BLaX&>DC9=0mb=Dm(o9C%VL9^MgY_?9={IpYnMAqUq)1P_QxvAU6jiKw
cN##@bbi_}4*p(hG|t6R8YNP|s3HrBBy!|?_5J=YEQm>`<IQdZy(0o%&k=vwtpXcx#T;XT`O5tNLFo=J&oI85FNgh0YGO!czd!;Ws2^JB1F4
-`VcihhNlmHjas5zd@zza|d*|GxmDHNjnFL*vmf4A>lHoW;y6DqO`MDSx!b5@hEY`SUYV>esnj^RHJRUKuZ5_B5$fCR}pWOx<^eQ54Q7HJq7
<|Lo{9k@ZQ%YHsgbE3!4G3UkOND)T+2&*KW54j8B>S#=^`(jaW2t&iQmX0_0^<MjVjAw^qrgLYF}y(F2y+D{vW%nwOEeXykU$y;V^DH%s~Tk
0g|woyt(Ln+&CNbF55+BJ8eF=b#GBM9B=(Z04466?`NYU7O$eY5_z<V=2=D4oXz7}4(g9;0w^VXJQr!`N4gRruV>A&tf&Pq!k&A1QV%{u(kx
5L;K)GP4pU{fuD<fa(mTyWBw%diJ2xqgh6FaiMp2<=tH~c*T*w3w-E!PZz1Si*g^4D(pj@8Y~XLghwmae;jCA_{1z3$ibVV_m^TbDaY$hgP|
K7Go$t3xQ<3YPr%uF$UP@E%B`^O1mud~9ZlNm;muqh<w=_9#7=&&=AJGQL`NQ*S1o2JBifnr3cy2vvpyGcFaS=Z6!kv|o_I<}X*SpZE~F9!{
c#99R1zjd1M9+^iq&3(zKA-;pZwwQ!?!30Txa@`KZ$i(A@`+0al$I7!3H4d^I}}%tAoM5F<a08!vGKvM+>G#)&OfW-@XNe+2`WE!_C_flQZr
$zhyF;<|?$@`CO`S&Rsa?N@jrX>KvAUMng^~&A`{^efs}fnbZYgVK^O=R#~rOQ2N2dB<}kCi<5mzyxhPOgQ(@265(RBp<a4<VhyFp^CgO}`O
HigR;>Or3)nnM2sbj!GfZHnSn0FnBU-G*W$Aqdi1$FOFh-D$SvcxYJqrJMn?3O{(^6NnT$x1hIzNRh4N(aZ#)@lDbcIKp@2=>wD)-=a(U$OA
JQRGZ9Vy$LxQ6{~n`A$Wl^04NgmGL~ZwedPPpiL7J?x4as9|HF3>E7m+f8rV0`SlTWs$rL3RHr*4a91~iwyG!7+oT6Lm)89cM|6_8w-py$vn
!so}Ha;|44oews+RQgWzhO_UcrcM`=wVFVmF)t)a0*3TIOkSh*Cg=EalTWyX&`IsxAwEqhW5<W}OzQ7niHq$VH<OufbaY>jBsV+Gq4tZHf@7
#P`6zB<?zuh(F`&qWpV6?)x8Ut$1iKBgyrMS3-0Z<q5NmF+sD6G~*qbUr)QfU1(JLmr3AcMpNGS&_9<JG95rSL_Z14otFMqjSoaNx&0q5u-O
}c9Dhms_p11B-@)dLvp6hoX2$hSkmxamf!da!S=^I)iJ(aa1?%9!xn=s<M-shEqu=YFBrLJNO+^hpzlynh(?~BFWp)}y(-?CC7JV69U^&f<?
)FA#@{k1MRah~<*tk2q6Z5_Wk><WP%3d&6{lJznaSYWRhZy$UecJ1yv?()fPj(8l(L;HzO0unfXZ<OJid41cgo2h$4@XdJQ9=*i=}u%5o_{C
mBHcWm2q3TZ!8yn2vV@lSc*rYkTilF#Mdj;d^cta9YMWFR<k&5H_8!6bKQ~##>zfeMtN;{UL`+0I1Mw#o^@{*FF<PN6-oN?PGYsh)3p{iQI2
*P^n1-V+Ycdmu^+o976W_(pCOgt93}_E&tn*}W$KE6)YLJ|UZRXvA#>qsUG)Q}<J+igYXKHrmJkMGX#OZN>B<amL%SC5csA);UT2(ohO2E0O
1`#OmaDaWGb*h2uNJR>LdjWAUww$J*5WROYAC&FbJo?fYr#13t1&#8dzM&uUbl;_Ejr+k`qd3u?i=^v2qVPhi>3>uvc^x3f437(o-X6=XY&q
fzMz_fb@-+oq<wM#Y9YtKwWjra1eI-PObXfE|BSFR+gU<{MM*H*SDR<d{z`wnw|dMq<u_`kW)l8=_P%MWS*6w<bhCk&?GB;$APYCoNGYJzB{
Pn2E3?=6Kc|(ITz&i05jtEr;yH<jnP8Y^C%0bP=jc%eD^01{rSEwa#E!N8DGIFOYnl2+BJ<aicXvAg$PV6g9eTe1%SF;fb!C)j59HVYd+RV-
VFLpEK(Pft2nJFXYv!z0i}>?2JUh~0Qq-Zdrsnx9tV^8OjQ+MT?{3vEL?*i5r5|QhL=ftCOyYJnkEWfLTED_!SJ;XbodNU8qZ9jv+%^z@ha4
ZWl1`@+qmdoH4E#%IOAr{Ov4{2q<U<!dSEu<;r)vS~iJ$Sp;o5tl3(svJ{>x_|@PzOtDF)l#KVikW*bV+cC%?06L<ieR!$(kTn&UTm+>J&T$
C&JKP_mRhN1hAI%6Qm3z;P3+zusYbQY_o$iTRS%#z>qXM$yiJLF9rtRj0xbI2z3qh#Kj$zrnOcNO!vkMsO+esZbTIa_*Yu!tgBXHq3qeJfa#
X0o_T8hI+KXq<d-i$gNxiiMmWtva!}R8oEF!EV)B#W>pqv{#)vAsu@WDqGqErO=PpG@=5jTsU_BvI$Q%_p@MVP5kdTkdale3N+f?l`MDuUgq
CEejD#J;C0#@ObN2vn()4|v?c0-7u{PQ2p6(y^ZKxd!14~#8oNlGG0@@3coCHn;Jgt03xw%jNhSN0xh%;6D<N*t&k7bzCo{y^62oh3zy+DeT
t`*|hft=X#3=-!V%mCMrUgKbX*3H}_a>s`OmcD-&?X>6ct4fY8#g|OjY{9JSN&bmYvL$x&we7xo1W73OlcFfrFDo<2Z@Od%crfLmcC&I4Czo
0Qr)be8L}7G=-E{Ph%~LYEISxKqLR%k?jXqRC(XCM`ub$XQh+hn3+Vp5KPqaz%_a%(#SRWg=*;RWkk`^rYL{_#`TB#es6M2JLlHLbVmM65!S
A7a4GD@5~9EB$yUc*zF!7y$(Y8|UpFN^VTOxzzcN}ajBz%M2bOlCeH%{6P<*4Ln;p52Dv?6gAsz?5A@wjt@=!sUY2X>jCDt5T)J?V0wMKV_H
nF7MW$k=^4;)9cvMg_2mC1mnS)85a<&b&TSa{mUu@c&5Q&Hg0uWi0XL(@0N-oQ6YtX_xL#zAMH3*?!RXDrzCSUuQI+Y>L~LxB7A3lVtV?vtl
{IWHP9~N#!b(Jn2fwa+g8Qw{TpX$2c%@r!d@ogOuxx+6oMj6z`Y#F>EcOdBbIp_8E~@po#iD4A)%QDURmfvzXr_f4h%YucpkG+X8DJ3wH|LO
IVBY2_g6+W<qsb4Pp&M52vad(D?>U!(?IAY_U;ZJ^RZ3&{tX0fJSPnF&p>%v$7V@YKxJKMXNMj5d%2%F+jb1&iwWHR5HSfl0(|lxb8_JHNVo
Ka`*$R!$UY*TMX+f#azP76ik|_PE=<XX3c&6TvupFsQ&ejej!HnE`|q|xej}c>$04C6oUly=j1%AlBz6pNi1iv+mXJ|10aPMevpdS0o~i<B`
^1?kjahV&I`KLuz<``V_bXfTd?A<U&QPG1f(yT5n_~$QxQN_EUR1Gp5g%B*@CAIi8f&~SAo1iwH#k@maw~@7r}pEyu8kMjbBbo!k(^h8537A
`%!vwl2SMN_UdS`s7wPU$m+(`dOvQYIR)P__;PUR*A`CA)zaXrg^BR=W;VK+VFB*p4sUjl4&&Jt(^mx>@F<z;6A;--QSO40@5FxT>#~KS^;%
7mnuVZRsz6X~GZ>d<(=>9CHPH+-<DjiA^GAs+8Y)UW4H}#mp?ht5igZSwZLnqV}D@(d!S9F9ZSfIooEmfTLBh+);!lCJno75+3!!{8AVyPRY
kgP&pk|mu!;htwDzc(B1+nOnM^`ZGH;uuej9Anborn3njzLp%!SD*8#-w34<($ds6hX0OzI>783Sk;bm)ed@?WPSYdU0@AcnAqo@PIhbN363
42x4d&tbl;1iXQ!`|vKiS*`&HHq%02&1+Lq*{CcmI!3bxL!$0lMs1B_6&=arDF7iX#_D%2-Lc^p-nnAe$ekOpHlw*ff@Az3B*MRzB5H=P}eP
)7wJN~VC0rtlTueHSb*Qo8w6M5hpZ@w)@ox^R1K$AAJG$%7r~QU|a~X3^Gg`&+AAi)?VLrGbxuW%I~uF5uQn#fERVXVAf<zjzepEoK+sY-!2
Aq3*9x=X@-D?NLKOv+mbK|5$^$@6A3?d<}lWl&SNt3I*p$PJUy8aP6hDntc$4o0C!1%lvl#H0^kTCU3b_Y1@_wGeJ1v09-?PLycBmx;6au{L
r9NLRocqwy|Y`<g(XaA(s|~4}_$}|5nzDxaILYyvIg|2{pi_i9A9xU<$z(?vM~0rb@^@y|g16Y%vskr!Sty8<9UHLRv12vqEWBdOkwR{vo=M
pvfFR1v=;l4fxDzTyyQD416)0VRh6&<9`n(OvEqVoVJV_sa72c0jkV;fQ5&@GCV!Q@cQZ;KFErbhp*HQ4M8owALnzJJK52&&_Rx1gQ}r72K*
3-#Y(piIM)>qd-Pv5=$96q-*PDl5u$Vhd*t+G2wMmKy)w_E2C1<@%1CYtgt-d<lfxV<6c?rHuIUbSXO%;7jc40EW6!4qKxWmg8B(MxNUd0((
x>PJNK0pqfheGyZe3GZBV?a2ZdnpwbEy}eIB#2}A05dh(NTP!OqCtrkdO?0(tcsq-CG6!^%ij<{8z9(8;ja8vjQrl>CnHyqP3^GXQyG-nQbB
-eeG#bZkFXV5@23=^LK24jW-pp@dUVNv1MG^U&ofkvqj^MfbnyIe(4nv%V8N!04%3A+lN;tGRO^pA=sXx(XMd{BB)DQ=gOvLr`hEC9(BMSSa
;D%5A-k$z8O#&pvqVkbOZqKlj*>-C}1GC;3u^6@6pT>5rg?P1MT0NqJ$4Z7Lt9DGH(RLS!!8!?S-nnpQ$gfJggn*4@<LfM~bENNqk)EBL@92
SdiPQT9ER#W1+t3{2!`ocE$QG_qKIvS>k9$DyM9${gB$Uj{{Ah>w!p-sfEh@%=VMiyBC5uO^Fd0qcKXkX@3nkJ-p4_r2Vva#!Q6?jo}7U8A9
5fWK<r0{{GK^=0&fBwxiS*{Mk3Jw-bj^Jgc1f7xY*3=`L4QvNNd-Xj!3i`dsekx1ejx_u2Nib5Q?L6XQjy%40l{RF=<&##LT-UldFLM=(Kyd
CC7t%Dity%Ol{gSs@M+loc==dy9$+OC%JXp9<Pq&LzJYzfz;aR^*~_IyQ4`^oRDezlc0{)5I#w$-^m{cK0aI*yyp44~!6K9d<l9t&R)olX#g
0c^SXh(~PTrsYoGT^_V$f5j+KYV_wT;9TwBjB4s|=6k)*)Zb5lW$@w^tO9Wj1pdG*#Du`ZmEZ-4WtC90G-%k60LB~7{Awac~QYwV!F;9A=)_
z8PJT6yXK1U<g$5bA-A=W(V1s8EMn8Qd3v&6&r`<7Iha>dcX^EwGVxXW~ADXk4$e7aH4rxsvuwVOxrnMR42y`Clnz>C?2R{Fk1SdQt~=#1dd
RO%ku8r32|(C@XOhlE`qN0rCO$Ax{0jwHtK)a)^4M?jU~ndc*YlUP|~JjFoQDQ9m|WcS~@r2`3^(4eYA=-utJSsxVy_lxhKHWv!lIskd4EqN
_be`DtK>q@Hjp?1a|U1F&oKpr~SPNZ4n5;ArdyI@qUry&=TMf-d;O~q-DL!WUa8V8dnqOXEA7Mpgwm4#f;K|ZXVlEjTmLq$EmUb_F;>T`s3h
-uS{Lpz)kOSyLkdn!$LrNB@b&F)>crncrZSr|AXot2(#t`1vmsIT3Hj|-~;uW^nTk%~W{SK%*muUhj-iR}A&^TF0pfdO`##a{u$goBBkchkk
5vY<9H2rfABjaWz{6H%@%Y3GH#Z^D7;h?*ng!wHWih&>WCED>Ha(ym9Y8&=cpQr}F@PppXIQL_@CSz!@{b?ir>cGr+lWbEbq{&NEx{Zh2S=P
EIzp5H%55to{~GLnVSIuBbd;zB~nB<`<ZWy%JmddStYGe|L)*$seMM@X+yYC15nRkqp=)fIr|oy5FV2$X7Huh5WjV>DmCN%fS9ox_7ieh9r|
h1Sqw9nn1oMdDa5v9>n-vH8)uJ}KtXA&lV~U8)n})@XnQGL4mUDOIbxH;tX-Ze{Xm)nme{o5Ge2W*B%ouN&H8Ea+cOO)+qGDkp7o<vf@cwS%
13(300kes&1rn!f|32Trr3YsMRoG<QpUAT)g3k_7HUO1T8*5b4#a(6zN%J$+K7OAG2Y$M=5G<FZq=FBc;9%r7>M&0l<nE6-J6$`3w!f5Cd~!
sl920u_v!g6lY{hgGDpMUN|yon4mM4#1X{#?ur0vmR&)BMa%O1%qeCD;D?BgHl0RzTS_d<TY;tfvg&5P+HnH<2@U#m5dUKRJ^v&ZB5LX-vou
t*8bHX7`;73trl7=0oL#38|L{t$4u|;N0i!m>tBjM<pf`2&Q?tcRMS<ct6i2aLhf|X9}fmw`C(LKYh|avm+N8@Q;z(>ob!QmX3d8WCq8^ZFf
}7yha<DkU$;%*aDlZHK_LAcWlV-U)QhaxlWJ)9A5wJo44uJWlM%%d;S3)~RaY$t9nS~b!!AP~vHsXG1KMB8M?7r!R)K+-kP87<mI-;%y|s_^
qD2VE1oD$(57SZxnA7nwJohwtcRIc)tg67eLF&?YsHeQr-CX=4NJHUyKz7B2r?oBjdo6-CNI@p$!ifr~@jTjz2|I)Q`5cZ;T^w!my1{<6<R*
^;$}M-^*EoQEYo&eE1SiFE(M?Q|jvkrYb2+|rhXf3|3rcXKd9*cA(E+iusGS`)_?mgUMn9wCojd5=Bt~(ccN?jLMl0LpTxg<7j9LFk9%|bwy
I;XqIiN<9#_a5;i0b9N>IJNrA<Z!hJz5EY%i)?#)`2OWADX{14de5i1KW+l+4co=`Rw6h|2nPPy|_4YJK9vnzq&%Z&rg-cKZ%DGR5xGY*185
Zz1M4-@-Scn$$#>oyWZHTVN)lJ3W0-{frI1=#~4+{&=%3DoO<mq6KMFnLwkRXAXV*2$stRwc0CVRp$*Sh&WRc<v<D(s3rTXl9J=Z!sIK^ToU
W*6ctIrD*1n{L1vG#G@M+<WBe0gFN5!3I{|KUA@<<I?^p-i|+)<--ed<m9ds~<@#NRb)8Sz!baZziH7S3?YIYV+DaD2?99KQeHA=N~z!dg8P
E*CmXJ3xZvT{1b^iM5+%il-~<`Y;hee36}#SZs={8=1u7LhL2`dsT^C-j*IjamVL$rr3$_QAHal(cpaR;tL;1&}A`ob5Lu#BOk_q6XPWhj}4
eO%Kq(J2KaD4N=3C+iz>~c0TYACPgrJ<HGQ4Z3aIOI`ynU@-*<K=a%=$~(9P%?^v1SQ2jnT^cO-|CH1EjRDk}0B*S1=pp&Hc{;*bb={SlW>C
!sdHfM0yJ1&RQu{7Mm81+y^VP0tvNPceF~qaP+=(sWgnMz1XG4}e|sS=uV?l$A|ZpHu?@SaL6KFyIk+Ewzc|9S%fH1<y~E&bPd;Jt?S~_cqE
SXR6=PQgMzOFtr|A*iD$I*L9h)%f?3*0j6)WqAb|#*+_9u#Z`s9b;W%WZ@YW_R_fU@3Eb$^Jb`9cej!G{$2v_+L-{p^$Ghd%9{8JT=>$p%(b
WryR&|dMs$_<22K@&jYk<iKSY?7g7@_U81Fc5fzW~7{Ml@;%0Zgkrww*%Dhq>j#iwP-M0uX^VBZSQWWs66Pk=vOC+Z}7}X<lyD6=zcw9F+c-
q0$9gLJT`1B1xG6K5XGA@oE}h;_*1)^Z*SNTT#)uo2kDL2_f&if`N4Axd-j&G6Ey}Ky6@mSm5=|$;_}dT9zImNOAX#hi2CW)G_CwF>{(3xPV
d*^=sr{R}x)c|C8_;&F)hdY1Ell*tfveK9dL`KWtwZ>`GC4u~&a1GA>`V2*vo#rYvRlpF~T(F_Apq`!Cx+m1T?9@waXGZ710S$V&N^2Eb3Q`
`u*sE=(z>W3*f<J?P^gW?yU~8s!Y*KaLV(3k0mT9Dy*u9SKT8^i~YO9L9|^QsVxlkuaZ0W7vz8|4+Q4)z#wT+Rr2-HaT!=kyadk0iDNZ3hNt
}cu8n!t#gktZCT;Q2|!VVOXBeP@C8ll5UGJRYw>68r=HVaysbSM60@OI=ov%F@EwufAnE}}=^!_gDJ}05)vCx~q~sMW->zd1=%LJd_itd~)?
o1E#L!T@0%U5fk0D!G3mpEdkV2(h21_3Vd0G-XyQToodaNAGG|Kljp@Z33=cpsIDoUA-tm2jBS(R=5V-HlUx{#I9Pb;YQ=qsGUdv9cDrky3N
f|tWYW0+BxA=CuRms%m<(flI;1eYZI<40%AraJr7>&UQa5{h>{6&qxrG+@PQtU^18*7u2q?~Tc|gRw_wf-kzr69e^eyT7t_M?x&?ujXCJ$5E
O&sThk~4rV;=23x?N^F$%uv`mz3yu!8@6Ojq2KoeLgNwf~IuYtpfbWEAgbXAl0*T1*m@v)lqtocCxmylnPL<`~;jY6J#V}*&}LF%!8u}(y8H
nE|nSXvj}<C<d;B@n7YXJ2kgn5yyhc+=P1>wt?PtUVN`=V(~Gi+?8vIOFiW5gccY|6n-?XWo?sJrIy|ace*&q9>&6$kO)$X?#`#A?b+c{8|X
54M6*ty5bH~msv%2+CO$1+$_Xrw_mU~o${&q__e;St7Fanya+DRz`}!SU8`fm?=H+e)C+t>xn~6V*V?Cv7m6IH5v!b{Ghuv1E!qD0A{9}2`K
b#%AEsD8<2ppw<C0MnvKF5<<3%#?mo6KU(2**kdvp~xL$*_Ov9}Q=AYg>+nR#g9+Jj$)_q+hfA$XZvxs^~OCd=?A$ApYWur9cfo`#FSsZM&`
pxj=XKJ_GL6{NNAS&`st9>5w@9O^5+6Xh(NcMJ~p1bRKO9J#H2CU>Xi+I#*?09`hpyPzP`AlzDZ$Fsv%dA(Ss*!k$67rSmG74;tq3w~d)vQP
}*)`u8iTxe=P2ji|s`5HEV8WyHkT#cXFi6D*?^3f1>2BJOApS#ObgF?f|8F`2;CjEiRAad=EJ`{~D(7`pyzEjfUSxL3EF=gkf)?)EMV9imB@
&d>=&gR6~JxFNQUULjM*WkLf$HVL`k*|sw%62^^&WRWPNK*b-meP;m-C+j<8b7w>-;Yyr0;1{C(b)Kk99hP%OD>J}D8@ns+oS;))f5gjUSE{
KS$*f~4pCS=Qw-^Au7HjEcfszOEQ7*ugq}{v_FNZl^-ePobUqZ>2hy0-%>fcenAwoua7`E;ioB7OAaa`<Cf*H)y2nk(-TyUzq%vxjnhQyIf5
GBU3!rAmrXXh%>Hkfd$3wuoY{#cEZO_;=*2Y!voxk43+k~AmtqrCz5iOlD&#~uL2C^C|Sw+bI;|q1ka1e${_NnsJAgC&Lpk)Wdi$p)A6=OmW
@kpG!R8M49Dkj$RgXXGoKTxGzurTGX0bw{Toi>^A3nf)^S@3B8Dbs#Hkq=eG^#1ukW4DOatPq4f+O1zs7zP!*1PX*n*@P9}8t9GRL|GDr`-H
GuIfTE<e_D4Ot*4OQW<LDzZw^WCvi7;F6>D}Tg1sz=IF&eE3r1s4&5SxahM4G~yUdfp&Yqey3N#L>L;Q#~4;a|DMJOzBd~6Z!uwMAu2|k0e9
q^MRXbSX1Kv>E6{9Qua<%A9=6^T!UNYg}b4;bV4#jE-@do}p~mn=W4T10K=tdqT2&>*37@TTD3Wf^vW1*%$2dBE`2<KA>*flYAB{a^>@|6T@
)ig`a^YP#-&Z*k!bM70>&&)+v)1iPqTT$+M=2Q{%8>GbP`Gu%Y;Bh#**Sbe+}lXFd@x8sqQdYF)|u%MWeq`dpM3O=w<5FGgpdA+nByR?YaE5
8TY<ppR_Izp)nkrM;yc$Xx-sR(my-u<^n5;pxJ0w5Y3Y`xu|SoZ1DdZ(7`JqBC>y<kd`v^s_y_mXcECSIT;a6p5vlu>TVwFg*@Urt<$4D!QN
9##T$$E*NYdaJ=eqy@I2AbS(tT4i)R5`_*{kZsA|d2Z(Dp)72qicyk<wj<AZHU<=h8bP`^#4cT5z+9HIQ<uoW!-srMClE_PJB>dwmo|zbNPk
#I<K;Jx3a8mCC5HA<d_m~uVVRA=wh^k|#vZZQnenZqVay5mJO$Qjy;C{C`zofzg<ZU!g{P_G7QjSVAjIk&RO_d#;r5MJ)G;pBrM2g((aj7v=
<)4|*%&p&u2WsRv`&|AXJH5Ck#I-0!slO_2z78S&919@3txbS7`ci%<RCai;RUuHuxunluc*!C|NW#JOfz0i%EJuVGR-@%f0eVZUdWoYkr<W
7<bi_UAl@?8L;JyDT)RrrAXJW+ag1&oZZ1B=hS86+w9b_Z3=~%qm|PRx&@QH&dv?};hRO=;91*fnyYigv)wa;@b-Zik)SqY8OhJPrQmJzX4L
&NIZbH&ilWarK=?A7a3pN0DDxFkDTHFzmLD*qUY(6-S7-AlX3awC)B%*iVdqg@@8Rk<fcGmDa;eg<^dysy|k2l|I)EJi2rC<gVXTk$JJv<ti
JegfpeB8Lv*g5LY4q)?bMabI7qz}v~t~!Zibe7v(Nph>mbd9r7$aH&^bxsq^8p<NoA@hbcfVJ(vwl~%wha@{-g}X*gn@Sw9<RPd-^Yuo?Sq)
ms-(XUY{7G0GTBoeYD@7%p@KGdRO#bklJe$97NY1ykw2|YS1%Quc-#0oh^cBy4O{#BGSd-z**x3;M`qmSFRydHD$2gH8RTt`(yYwBU6ofJ@d
r@&(0iPMft9y)@dy5ok*h&;H(lEPa=~pyGw&jV7->SlZAHa?uaCrb;up|+|VX9Ed$A-s%vAAOwIYCT^bX8B-fiIW;J;p+b$R2l+46{y`UKx9
i!z!WQ>_2Mw7Q#BRKyWWAQFkDy^`~HaOw1w6UI4+95O)Nf*bWkBz}@uTZh9aV^+-4DLG-Wy{e&|@^Ua*$x4Bl^V`uxiFpOn9mKXPTBSlRyIF
LEwp{3EHHDb9=yNSH&V=xR};h1XncY`x%6=!dz2Ov(^t0zTGLmB#S)d9fhsRU>Jn>!%{zN2aqwLr4RfnFXuZXHti@X79L?DC&C9}#4Ia*KPy
C>?_oNW~o@sz43OQLWr<bfXh&RutS#2Vp3=YvW@nk#%<jl91T7uWz%BF8qW@w+LIsf|K*Z-~IHDJbE@_y$wY?+Z)+n6Ox}>D`y4fgVn5(`3V
$|PR^tel6lmMK6GnM>IAE?7N%T|gUmy{!*};TE}oBPc63=KCaX{sAIp<Ia9uvGyrN}>43pp{=aaZT<i~moUZ}Z}ZguB~Qgce%<uj#LIDT2;#
XP2QN$PB?{jwp#a2tex$F4;Xj<Hw@!3nlDGh9_5E1zwk$>=OrhLsF{!Y)ew0)&Scuxk7W&9L`pKh=aupHz@98&2v>Bo=lKiVu}r-2MQPkx{|
~-?qVUp%!PBmffvn5+dFH6{c0oy(N`+eDG>HMI=jp8c(L_&ibr<-7z$Ar%}6vCF>9`Rqm=NjN=~Tc3PyBB);o_w}hKvqP55yS4qE#OpMXHvV
`Q1O)h=3+3zohL*WUYN&<cx07^CJ@UKoOO7S`*C?G!Z`4Z35Wf6bN3;>7FY!ifL+|~UNqCa?pC(8^oh$Cd4w28hyr#e1$#Qj3&hSbr8$#Eue
!rYAQCo=&f1~;O#S3smjWq>3C>@&@{67q|5QYezo<g}=qOb<LA8<u8*3uZC3Lx)K7Xm_XWOJ9_8FYL)s3&#n9rg0#N)$5>*vo1p^(>f=mkHx
JT;=4i}g1FFxn5Im9;rGf~Tu20%MN1b?HyGN7csVmJ@tqm3OX<*hqGem^5I5*0KuDF|1M@kYnOSzdF?tz3PiWy4e{Nr3eE75rF}=sOsLE}s6
LL7_K+TXW{4YA(p_Mss_oD2~3*c;ycVZ%wou)D=FG8=_Os`yNrH9|kAe#eHdgi^loX8+V)ZL1y^&QGfb<(;R?KJX3bIOF56A-hbW*weT)9tW
&`ABtev{AP96Eb$1$HlY;wdA_Wy(+GRQ5l~QOGk_?D9$A0Vk?_(*9K_KpjhmtV~yQ*6j;8z^as8f-jzd69a>#qBHv^BI=QsUSN_iEhK=6!*J
(=!{!}w<g2dNgRZ~D`F~ao7$nUIf_E2j=EDy{)%}ThsBe4l(o{#U_ffGdWSR~rt+#wM}>E^5gd@4ij_n4xR{rI`cY-*#MxLlDpc(d;0VsmuV
A2(<$@CE>y9t$yiwiK0K?qIw*`d6`~_;;3KE_q}qvL1RAM3jD|y#*7=#0vNC_{)wv{4{6ZD$x3oy$!p!{n{dS;aTaf#N+Nk-?ilZvj6+08^N
NjF@)(?_a7*+U(al~(y0YKfIXlv(`OwC>Tf}%%^5(cGCo7M;2#7HD)OdstJ^%B<QmSp9eGj+Xqo+iQi36gfgd99m^Z-5dgo`-*etY_SHwD4Y
9^8+N}E78#El~Ix7<_=*>o&1K7L}S^?s5(N2Bh<WE2{FDK_najQ=`uaS?(=%UhY29?t0*m3Zparsn2Eef#KzP)a3$X#yA4N%QM4?Wi}@6{#x
!@8{Oy3Bo0-G5-I@N7C>0r8WFH4@sQM<^N&+J-g7?LW{&4v2lOzOP8`Do284046eNV1En6RC8ezLjU-FJK+*7XVtw#Db@UXzxS=$jHx+5Ey*
IG5n2#P7bR2xT7xp1J$*!P6kJPAj4iG{RLw6DJr4fciGX`Q4Uj9ZYYex5N?Iu}Cq=rOGJ#VM!5cy4%4l*YN9w7OehL4u8TXU(ukYO)F7@E(~
t^C@MH;cuBWBo%Qf$Tm#u2?)@+>oAChqK;pDSd)Od*bx>g_`SG`v`vRCNxB!qD?;CJaMyaJ#c(O#55l7DA@+Nv90I41S`f<=|9Sd!hxyI!3+
lYFI`pH`^voO^lh$?vU_L|D%{n_kJGcVb)Od@t!hHL>Z8u@m6oq6?-u@>kVzPtE+08>#aebKCn|NyXbaem7C4`@g|;WqRw1MV@<Omv?yGNso
WNMl(Ipm_V5gqUb@MS5IE@&X1gv$BNA7eamfLA_w9Zbv*{j(hox3GK>6c20XEaZ4@$Fm-QBo_;1S>%04ucM{7q-w1l?gZw!=`y=*o_xBUA`6
4BrNk`*PK_s67kP6(?`!rjEO!|WfF)!k$fVQply=3MTCc>Epp*Ce?S>93$$LAux*c<;50;P3zs@I$m^Q>wwq;3wd5;)9ci+2s-8l<7HPx7-7
u%3g{LbBVLvLM{B_=s`tHgds++YX_Z@L)ybxT=WUn+t$a~G1f=~?3zmy2WTByxhW5K3(_x%hN#`q6AXccJ@PjHlv(<XeMJ}?sDcN+2{zCJ0)
2#cG2G(f@k&~!fz>szLZIbb*qx?PQMG$gHU(&5@C$iAw$|H_$<$feiWnlcvnJT37nomkC^DLlOb-uSb%BchVUqtkLT($`>op-mlV>EHE!a*>
l}w%hA_r(HBoZQsZ8pbIMF@^3FJyRE^gs9_^cF~FysgasNom*%x!d3tLprrBl7?BAT8dJKbv9yiB~*$EFTuj*x~D9_B}aneYX8ndj^s%ntFx
%wCGGThnXY%vw}Z@PC0a`TV7@8^9ufGMgFGu=3g4Y=Dd@A4VbqPpRIgW<>c@f5$pLD%w&!jetJxFb!pYL0{DehOFu9^dKr>F7e@r2l{#0T_v
DHILA&VpLaXj0t-iO?jUZgd?>UGs<Q9XlEp0OB7YK)?lT2OFjh6G`n)J58K2bAb&(z@dm<{B>_ypQ&7|d1`(QIp=HRKRPvw>8cHQqH2kJhkW
dO?N3|5Mm+BewgmC28#FDp<*o^4-*;!ZuT)hvZd;u5~^5E&z$G3NAlYl*bgFXLgTAQHy>4xDWf_9)=mdVbnX#4z(7hT-5C#vy+v&W|V4*ddg
=c0sYv*K}p-8v|5PScXpVMfTGWma-Xqw?0Bk*BV^A-<Yb%~YgPRzn$wtF-<Ye(zAz-PrQe!=($-1~{|Dl8H>ET_;9OEZyF;5y+3}<XVb>LC0
JWrQE>9@|sk-!4nr#?8$h_-_9ig6wCf@O$7~A8odz{rd0**EcYMKqPO#A+M(k*6VlY>Cc!6aiysXm#EV2&4K2Dq@itY0wz{qq1BxRc!^Rx75
ljSU$ZnFhbWb)sqQSlw-ZHMp@NgGJN13-^>{QsBG#84R93Eg#GZIpHJ^I$cTJWxE!w!S$nahT<Bx*|;KW5Wq=eIG;Jqim<gB?sm#zcT*K*~!
nb;B@VFrp>cbiL5Xk>%?;b-YT)doP%hvw3$E5q#(>gU(WB%*e^}2qGO3wkOM&URy-6BBGl3h?r36MEC!N1jW_PM|hMY17E#n8PGNhBu;*iQM
-!8d~TX<@vO(X-#-s}?-v+WwQw-Sh_qMaBuib#g{D`EfX0=tV~#bk7ID^K#6$`Dx?b%mG9DfIR(DIYMBy-rvLhk+Lcy%)d1Z|sPBWz?tG6~8
*MDWwhKR!(c`md2E51*=u0>VnR3o_f7*$rv7NVt*dyC60Dz@g>8T^i5=zg4j2OI$y@kT5U80vu=`3ZMA1PYE!kWI<c5-!R;ca_qcAH-P2ea9
wac@?o?GN65hZ~VxYhak?Lp!Wd2Dsx`qEYAFrvm}9_Bwf=3G<I|xh|hJ!JrYKb><3pV_%zfuF&JY8dL<S!*l$Rw=oCr>0JqIP*YxKtX(EBG*
A-s*djj^?ZqKR_h7*){RZ+E*O|1jT?OL2dNr!}q=_ZA1GF8K++wef4`d%;<l+`mlQ{~;0lZuI5$x0y&QzNsj?Grwkc>|RmYeu>|YE$kMju0p
5>VG|OQNR$hpN*WF3g@QB+I)Rk7@&eX@nOM01DwV{w?Pkkg7TtgQ1bF}mS<IeNWE}ZCh}tfrg_HWypm`~ta#6{Yw?o{Ix8vk;cAA$MfY$A8<
B-6<#9>>ADg`>BZu?8@Ob`Hoq`E=JPzP}GS2B1zl0(5TGN4`IRXz>y)N|tckoXVTckTahWhBDHNkU%`xs*T0TIO(uP9npMi@zfGBiWaRa(X&
ekU()I=G#&oPx!j5<3_0J@NQHZ-E88&PP%Tc#lFt?mK2L&rfaI*;Wc9lM||I%i;&v01-54e{e>=b;Zr+Ev{k{G8~tPV~zI;`gB_erC3Iv#1(
scD9KSFq%P`)jZsZ8bf7HOu3Rnp!cz3jKjV^B+X8AVh6RskEFQ{C`I@m}KX?wGYFGogvvvr;yoSityO@SIf3{V&_#EGRe;?C<XBV1>iX)sN;
SMg}q#if@qc}(T&~LFmP+0>toBlKzlisuaH3zJs`pq^Rs7qmvrwkJ<b-tJWzb4mWY8uzp!S!9fbtm`rLR$)I!H1R$=Q`)dO&UG1jS3GDQo;(
_F}&Lq`T=UrR_gq<?W&Lj`~uecUO^huTRxi<s&b?y3Z?;0BP6zck}5K9rl9NIkjA5!4~Q?`z>__$M)+<}LUliWa^nxr<p_(F@7n@cel@lB{A
YpztaaG*9wqGp&h^j38PPj81|k9!?J+sU#>?so6{l(^2Hi8n528@`hkIVv8Ubl`F}?uu9xbN@Bcn|4hW6o8XmzShn)oOOKswc=(7o{#khFZL
n%WQQ6j?b^n8#UWwVAgz+<h5eW1z>)jR%k!2=YiJZ?gw2_vP*oP97=mg9=;Hk5n_Qq~70^(mhKwPOCRnQ_&^+nLdkrDnv<4CC~zoDqdq!&sH
5L6*l5m$89Mh-M^|Evt0JVdwMnzfP%uZK>~kh0J)4thi2*!S-3Ct%Yb+ZwoZ`UvR7hA1n0-L$7?CgB@?`c455-}<!^Qw#K~ob8S5J)H&o#R&
|@-vd?jfWn1m{bcFMXfzh+$`iYf*Bi0>rQw~o#D=1}GF$v=TrXjTv%(PngR=QhXxJaEv#9JrP-d-~C8K-;QnB}`vZ(yFolQLK=4)qrj%XGV^
-AcqL+sc^-a@FljkAVXr)KVx&oa_uA=J}kHpCnEG>UAMUGBNh0SZblR_dTIR2ly9r#c1a@2!$0fI<cvfvq0of{=4-vB9LzI0%kSNhkos|Hf;
5L}wW@OQZxQVEud<4X@h37e7Vgl9*OhUO7FBJ#>^1isl~kfUZ*yKy9MkzJkp>l_PuW5&zZfk|6Xyp>ZMGB{mGj@lq;wp_I_y*#g^BJ1&kmOo
sMF$Oga>^qd@;VigYhe@Xa22t!1kQ^F^rmp6cz*&ai+~KPMts&)3Obl1ycX!kbC{OHWG0sW2U)wAqk>4+&`G1JL~h%Ea3zn4Huk^v_(eTH;Z
T_Y*Al3p_67F-Yb;U-lb#YmPD%0+xP9KZGDkr*TK52K)A3J4d5J<Bs+y2DHE3_p<z%QP;8n5lLlOkC;`wLkWnrqx76X!czLo14vF8y5;<FOa
wSqT3N1z?qZgUP6fAu^Sq?Mg<P;ij_4t3wxKux<4(2Ai>{IdGyP7^9d-QYepgU<nTK_I`CZ1?;xRJxNv<*BmptnNfHu6HBu6}k$Xa_A3msG-
p?<eIi^rZ7|Q+kDk7WkYC^L=jNT`xuyy~q&nh5;xhV8?RNATC`INy2>lR;1_I34<P`wStZe0KFlC=I$=}bP|SCTG~Md>hVmcvo{vMPg|=+eL
9*_&9McTREx1OS%cYizI99-9V$><ydhzWwlNpA>y)9v=JG&x;7)QV@VBIL@PUe#e=5BNl<6cgm-?sfc@#GNHBx!swph4L3LQ^D9g!Vm_gED&
7ia2*85gW2F6et-A@7LWQEBI%`SYlD6CHFtiZm~t?6I+JbKt_tg~|3grs=egc8Dl$vw@^H;3pliQfYQhht}shx$&|RjwF{|T$ZgrmVy>tg(G
i#sOF-jS8LrNx)T*d`U}@rt7NBDj{QX%P0CbYmno=NURS`8FaZ|Y_IcvmT&wR!r&bfbP}<s#tGxgUk9^NlMlx}v(|O?o<y+7)$8w%E1}-e;p
XxR|SeS~`JjOP2M~8Oh>2~5k7$VOCK4WF@uOV%I<5$m&aJ4}|%;4?=^WtL4_{J)Z<+VtTc;iciOsItypOA4)Y7w-g77ciGI~Ym$H?20LENO|
Pz7D*ni5Y3eM0gTU9r1S7K3(e31CleQ!23bs&l+I@#grL=eCYx|SUmo%+v^1jIP+8MViH{x(<VF?-b1veZRM;y@t2Uu`N|4ceF-)3tWI^AAR
_gS;UJ+xP}BSmi2A;bxyk8H=N@_<`OSVUXV54^d}6(<_b~59;+P|LpS}SW1%0h2)WclX=?jFKb?n!;sDxiOa{C^K!n&2jHejaW`1qifP)Xp5
8GUN7_&#z=GRwuU<SU3m9%tx`e)7yPm}0O#)Qyq0KsOQ2^BPGY@<Lk2bk--3R@8Vyk>5J5wJns}Kg?LWtU@s=w0AIF$`mqY651RPWGn%3nH;
Z{SiZL3Wme7M;DF2rFBI}|(+kCelvVb@DxMjI><+yQUUL>rdWcQb09Gbq6t-Y*Wqe3;cN_-PYl<~y#vL?)7*MMN#M@gkI<?cUoB<u^;z3|}u
R~^j(crbo6z(EQfumJ(t)G!S-v|T|=l!EVu^FS{wiwMhWe^%S={V8&ZrxzdY%0IJjVmCmazxel5CS0WKHa?IyV1kj_Ikn#ql9*ir;U@#k&?X
U4+M@qO6kNb%WCjnG=cMUScAW1zqB-8;nfDj($Cm3>2@Ov;;OhC-KMPwyWI(DKyNt6NxfE+S|y=+5Mp9YUf&qoReHNC`*^GQUQbmF4L-%#Qc
rryjGJI;Lb<au*cOp(#~e#J?Eu|UhM0;xF_cAvtI5wOS&QblS-69}?oA~CU@BoH6QMmgQA0e2r1;hhe?9P-Cc9-lM0s}*t^RG>iHIemT<NC0
DOjfywMW7qs>#(C*6VrD7DQVb>mOOqg`AUSL7HVRD&(zpQhJYUZVA<{Hv1ffjn#l+JyTa_=7*Ig>cW(Md5rOgZ8gUlcmG1FL_B+WM8}!1Glo
CKz%Wk5@-lX$DE5S&*lUEqEylbE%mnkn%j@Hbt}O=RH*%zYkktqrqm5D>ym6|jHkt&Vj(^in$1hZ_2b+k`zzDw!u;>Gw?7u#k{H^NjRv}VyT
IqP5$^R3{@4~R?LhXuZH!C)saV(I33#Q1Pe)c>NR<l`{{D+Kp^Pz<QJyt0I1tToO4afR4Zp~|}OcJe=av?NU7>V*1eybvv>pKcO8}C-!?R41
`K<7?Q_!P!6>QwqmKal|2RSk$P`TFP^R_ht5C^3oXT{=6=h?1xVEe&=DMwEj92oOYT6j*mrJqUHe%~8*;v7q4&3&=^Kgif6#q)RqttQbr3m(
o3<_R|=If(KC`v|o(j7_)>Ha^@`YL?6*B5>E(`>%8_fSDBn}N=ry`Lfo@{#sSNB2u1E^61;_oL3?QY=wg+^>n9&UGcx9;qE`BmjaxdC22;it
&8_=9Bk1ran5VN|-F!);D*=vovN=zFCOhha57Q0I)!M(oy4QTYB7vh2h7mDtul+r&O%dU~i8MRJW$m1S)m}ZmHTFQ<MyaEJ=QhO2nLwN8O*w
RJIaku2nL$~;c?(M$=E6b9m*RdYnqgaZ&Tp8JIqK+CK_*cZxC3dq9x~)#D*jk--La};FAPo1T(Ny4S1IvJeA;{U<ok${&|lq|W-2Fzn5n!Y3
y^o&Kzj7m_IRi?weo^3r5cG8JzcVjM0y4!j+W9I|F#*Uy^Z%}n+ihcfk?DACk2HkDF}!Fu0k4$hJ7fPcO^5PpM~xk$GG?zPKH%#Y@+gkou>)
~PG=DUK|ToCC8<S6F}DWhbnVP^>X2_@i&xKC{^co1D-lG|9Da&p+TrgV$zgDEm)MO|Jk3>_>%DoXqzGTSQc!WgmW`T6h37eaE}`()N`7z5kD
1ynA!m6>EQHxVSy2<=0pmZ19o?PBIud3R)r0+jqoxP#g^IucZq2oC>E(xhs-g@q?o7zC%dilhXeo20W1IL1uQyr<O6m8WIu+7;jlSCAhXTtd
^wb_5Ki9e7$ybCEn~R{JhOW9F5U0<Y_&}gUg>^hjB=X=w;j6+&G~+_&KsH_Jq%w-^hV4jZ+=^TYkIu@7X!%gQosp7@OG!`wAb#Rt_eov%?e#
oC)$<Glahk|Dgc(b8a5DoRUEjia%yiDuPZnxe$DfMX>hz8BapuI#P$^&Wq4<4dTXVM3Fk=?o@}V<^Ez2<N5NR|&Uk@^ViZv2Kfsewj#w`x%U
<hIZ0T30iI0uKLFDw)m77BFCD-m523GBz<!ohU<4LFyQDcw>G1!j8@Vs@inb=*9;0gmCfvRweN>A&2}eA!01-1ybccVoxg%1WmM_e$Br?wqe
25g41_JV2{W^*AlV%_%U&20Q%#9+R_Hd#>KpgBxPb6t{fIwVa%X-M+mqL07n~nP(cw1ESXHo*d_wck!%=jP;z3lqLbDQE*?QUv9dw_M$dBi+
IhcnLNtJFM|&hU1KiuZzcGcTR@dGt&4dM-8aRPP(XQm0eW^}XE>4vzP7W(@fY!%v?*YCsR7llMHNwyk+(b0%>o+h?k>}=!eDwU#`N7-&j@N$
DXvO|if?!du{ouXTNwRHDHupKfDBZAof#S{0F=WOU4>&$v=LkvnkEV(u2bPc5g!?vXc;V`Av3=zK`o(WSbd!p67VQ(soX4Gf#s-HDT#z|h_+
`*9?sJW%F816D}F3V|NBqCa%=QWfjWec16JAvnK7MN74dX9RR7jg*d8VMl4=#Sc%W10Z)XyQv#UUl3cz0DareU?#g>KGBgOc<%i98O@~~Si%
8~uw<gcH8tTDeJnVl`1<W}z&Ywwnt*b#`<M4yRCdIWPmLHDhu3`N@ns-KthAeS#%);g|RMCL=61greXDBi!Q-~oXCh5oR1OjR>;kR4Os9w@s
p3i{xh6%TKj(Z9o%cy(WfD9i>%=L8e}ZMeSTO{vxfSf(E?2(sO@i>u|;Iz=DUz@`M$!xXf1ElJ>Vll=9qV4dN3py5Sng&G}FU9+`FSSS>-n)
mT{OXc$nFafoy*|YV=zwd?kjD^DFQjdFOoyZOuqw;3TIP|#Dw)cs>zyX&r`KC9tM?!TY9ZTRb07k1fdd1~P&w?3=q~E*x5IO90H+IfF4$vJ#
E+`ml-@D|BG?BorYRo2&xKITX5WGu@UBS)I>HYT;&N36<-k`%s<RGG7=#%_a=l@qn;$a0%**s??uP-r7?p3GH9mV9tRMuX(91$-^Dg9BgW{C
&09~iP+Be)EN@fW7r{rsEx#ja?R#{avR`tj@J<~IQOykESRQDb~jY}ySL-y#5?_jD?K@T+!@8S|4A`tnCskRm8eNd0>l27s9&q3J`b17N(6?
+R<{<g%S)mQiKZ4|co4-tl>tfx_ia{Dr_H_5d!CeXHmWbW5uow3s~*sW%&{v5gS2%{KFpF*N{xC-T_oF_gCVO3Ma#qA3)}L}s11sI^x4vZ%r
BvODEljTT*uZ~EgJsHgnt>7I$6_vP0i@ATB-Hts-BBZE@SmWy_vw0tRO1K#H<77xI*;!xC6Noj{mfOT)mn>TkW-XhGpSkfGj_Rbgfc&RO^b3
GdAl+d!BxAKw_d~+g^|A1OvqlFx#$FJFk9T#g^xm$@q0J}wX8;8$H)FT3=^s&cq<@?huj$qs^YOsQ1J2{YWW8YN~0M`jjd!f4eAZWz-zPO_d
S-eeaDKNz+gw73bi{U!WC&I?3>-E?YE}~La_{V5n6T&Ll45}G7NS;c9god(Wq`A*@v8IgD{LU$mq6>uTqD#9fvBeWEDFtYss7Ow0M~CD)4iO
}0No={9&_GFNuWtsk-x%RyA*vqcx`&=sHMr0~GW;mIw8rijz_u$dnJP@rL=A3Ga=rVho`?vOYh<6IzImUx^ohQQK&%XMp4O|V9pI;P1oN~-#
-XX|o{K7sgu3lhN26ZTm^E{<VOUCEyW|JJ^hPbiZt{2p=#IHc^R;yn`V^18tC@6g2KI+7nGZ@Exalwm$MK`({J#tL^;CGVu0g8cv6KR)BBBB
{5B$Sv%`w6LpEAZujBp2ax(QJu?2~vh;$4zNvOT~Yc-`cMSfgjk1Gky&xK~X9a!JpH)U$i0r+^hf!r&)n1&KCOqxDA9hXzuh_$Sbw=5o2Xlb
>{6Opu~dn~fR)_=DirCF_~M)rC<rRSX5qI~wZ+JopSIWkpWvFfZHzL3&RkDukLNK#zGIljr0!u|O5bHu)k&;}c+GSWnO$$@7kPoIr%Ta#$D5
^83e{xt_C!2^(FNlnlDadPYsY8u9AIwji^P-5r^QgRDSk;BgSn$?H1>redU5c+6QuFRLd?JnXc)`YPA~G)(#%QOdQav!!T)9rCdySC@Y|H%#
5xoH+V7E85&7G6Z@E6c0wJ^JMeft1>Lj7|#E^f%n34pLhaxQF>_qEk?63mKg`$=ErLTA%cU%;6VElhA|I%ZqxO9o%WDGj)dn`F{p)Y&Q5=rl
kykOTluO{+2o@ERSb>HyqX(8I)~pqoWQv(`<B!>!*>G|c!zai$*qg-cHB<7sCiqr@N|4aD=@LCSmNDACu~afY}sm|2had58z&?uvCeTpJgf3
yHx?B~A{pBiG6_G>R!)nPq<{HLN1U}3fjq{Y7f&c^JSn9^Unil|$gdZ-kP5T<Trycm4bYs?Tgo<)Mx&Y(bSTXTZh07SfvIt>(%|6$;KEAJG<
Ylj%~e_h0l+rVbI|`jG1oy~EE=T1JmlZz^w8-pVAXWPyfl$y+vr=Pk)9LDTOJ;so?6;uusK%Avu^fv6gB&AJCvs@{oFIu2XOSA815gfUJ)pw
n?q%uv2Wud=!e&q?rIzyqy~^84&bK!Nd@{4NOqg19j^U(3?>|fkbvRb5)IGd!gC&@&)9@gKCAwz|K3l>v3cd@v6eKcVoWo_wnDcDI@IR^R*{
N&B}1aGHr-5egty}@llJ4B9=o~LIRh3+3lf|a4m!A-BI5(O8_DR3`iP1I|4*SxO2`g7RC@&_fae9#HsB)yqYk@)3b!Rm*d%a$Mt<A<x+wiMb
}3ZhaaTK{e<}O!%|6Y*qP!?=nRyyg7D@V}jTrCK%n6Tr+3VS{;ncq@IL2Y>X@k|wES?%c`)J(OoCx@T-;WkWs8j$*jv!DzCjZYig~{yx1mt4
Xp3WRq+WW1ZTR+Ju)^Xn9p?T=~Jx^3^&QCcNpOXzwdH)>_q~@jkF`GbAcfOgkP%$9xG+MXrhV-3Mb?zGViv$kaNul@aFpjsUeW4o$7Qtz%JM
RAXcq6-wk+@~ZG>o~MTseT8joZ7%8**7f8IQ}}hP1l~b7)K3o2-b)Z;|{sd4e)6SO`jKNc>Wj!e~3`joLyIX5d~NZTn*nro+M%u1_<t36_>i
87Yly?Ma=-Hg8z1`xrQFZ=ld}|J!x6W#GUvP6@bJ-eBG~ast)CDNkBm8H?&4z2kyp!s5Ge3w8E)@zSb77<bR}F0jF2c<hZFXJgH^<r%JMPKj
rGSs>TJt=8th+KX_jvj90(EUP|}d|I~uhI7eh2vC8kWK>U5P`>~c&c8wR@2xmPY95l*qJ4|+5<E5FVX!$oGmX*N4={Z~)z;ayU5d4oSt@@*w
-tVT2V@vEKSRh1dCgGUOecvvkzJ$4kByQTsD%pg^=W3-A9Vj!M2a-&Fb@vbA>f_cEBJy%$uX-ck45KFr;`xT$(Gxzt7<fA;@9HfK=W{-paFL
clH;x?sWb;Nmf^~w8GT<I2U&HD>E{~>4$wU)?YFjomr_PeJEJDh_eCr<06)yIdrul@E4Mkn!XBHTb!*xi6wzcYFA9m^r(HVn##(8goyzuHd9
A#?=Znb>{i_OODcYSD-CayJRMi|&wGOR;Ob!3le-=se+)cWB{sZ)V<&=G~s}W`eLnVoz?p8WdkX8ljnYv3l!lNWm$O(C<KWSsMi!u90<bm2G
wSBA=38Y*5Knq4mM@Zd77O?lHDN>%!)^EeBW<Y;qhs>Lpn}GG^lIaQC3|9fg=JOm)J8(f*i#`>6*Svm`c;J1U9*HB_QgS!=tu|#z%3s^nwz%
+S$vak3nHG6)%P#^kYZjCqfozcu&5VXT*eYtu@~WAb-<sW3b!CS;<E%f4g;FbdZS{OEj})%gR&lD&6(ABEDL#v@79=&pZG`@R5E~8MLT7$|!
OE`zE_Pe^VhKcpGP#ef#oZRvtCIdJwu7w!RfhW2*f<YL+ib7@40g$ARwu_Pa%)7}#nUbcdiHq_9QedE8xw*tZfS{Vh5}+V5EC~G8kKcfclKt
lA?TP3|K_P}cv51=3xuH8u+iHX`7#cC0`pD`pzRxGU<DDS%006R#4WXczVQoBx!0yqGIowyRY3z+R45e`>QQ(v&%~YokqS$7ZS9x!$0WKclM
f%QQ7|E9#=FOSwUGV4E`SEmPy{Q3FuRu*J^(8zsMyZgwoGov+8q*BD^FT;_B;LO!wXIiVpaL~d6cSWdu2YB-Gmq50yO&+U*nM=r{T`&72$pq
K2cJ45IwP+8#9aT56n{!xaRtbxVN$kZ8&}Mf*}V-*M&R|=&jwY&`Jx^rmRYBIm=B;15C_FjGk{xpM`1q4rur~r%?LBf<+)*zcu@Pbpsmv`5E
+sh|<Y=kW@<JZR{R;@R`D7VGlt3>g2(3MSy7PN9g(A*_-sS;PBj#rjL3CH^5H_-|H^ayMxV8X6931l{^~#=0VocBxLlJ<>-U4<Ps2=+S&t%C
TC$=c6Tr|>9nd43fL-D+=(@Ko|c^J;)y3zCdCzG%%(>FJxZY@*Fh@@R$w*Q)tuos^I)9Lm#aJz$JWhWItW{MtBW1V3}5K+^bCmpgl#i~<A!&
ORi`rW=<xEb@b`n#u)#KxKN&t=^IWAen3W|s$6iDk>r9EG0O5F?9h8Bc+tNO3DmWG6j&byjlZRo(g5{ZV@SV{nLMtJkx8hJC6V<@os#{zh-0
yS~Z97ApnH-FhOB3c(k&@RymPPyRKU8NM(ts;CZo{Jz5ngofA0CQj98R9J4r#Ituy`W{Y<?m6_uSr^gmU7ejI9tx35x7X9rDlIgDbqHCOwp!
WYuCe;ttbfRk3SK$=s^wdz9|ht>Wm8*~aq-*xJd(_u>cuQATWjGD04*xPW$7*AsMrB=}5mcVIz`i8^mQjS8~WNamj~;q>DNl-pP5+3DOXk>|
_5hH!2WI;fO$ZoSzM+bZhHpsMFer^H#+_YKjzvq6x9WH7Gu;^jq2wB01LH%FGT?Zbt<5Y9PN4JsOr(GD^_Thyy9Y&)DInp9btv0Q4xUmcAZ&
bj8pkH`aF9Q34li|S2$u4LD4?W;KG^lGcRg+?0oZj0R{#wOLoeh-CgGdHCGmDl+_OKnKNip{|TI{X|{w-sszD*=!IRLlH}<#xW-tsXW1H$?k
l+0&bLv!>fqaxk$=XSYQWo$Wz01_JIR%p)GJlTc6nZgVR>91%(^&g0>z!1X@n7_#Mpw@J~KgY$P1T{T3>9B`~rkF4jbG<iW@X|r*{#SS#3rD
|gU(7)@^)5nTjBjED3zy@CWN|8@xx1$FwU+O0baL8#yD)w9An;Y{1*5{8(L}ze|-{X^*zq^9HFHyd*-IlL&W9W^z<Qc3p_N>PGMSZ}}+J*92
3q_c`^ADCw-q^qGp{u4<>w);bZTKHaRBwh>)lICKc)5K;Pop32@ptMz+Px~x;2&45krZFs(DzKAp5t)F028g~^U8+n!tRiQN~+nZn=p*kTHk
3iyXQFK>ju`+IuDniDD8`tkFT%$srqX%gkBL#+<L~nEZT90crJeOl2u>fHp;l~?d8p=#7M(KR1;hy4?9!age7~FLGf>U#zQNaRD-AP2it<3S
`8PBD9eum13TOsVCT!|>lec8!{9cjN3GH#J#q!9N!Og#|1S?4i2(o%r<qc?C-4Wdi+wfzB=zR#WfVaV`M)r81p_q<r~7JU<Xd<GT1$j!HP)Z
^RR!WevCK;Fn|}}{gCy|L8A(in;0JaEN~j_qsm%MXfF;{0>a=2Aw))qAmRzv0fQI63F?bmlYLGA2_8>^2$Q{9-A_>Z*9siREW;Pq&fWk@+bj
!Lg>2c!nfG@B2NTwF}3D#qe2TNkdpz1pU=v-7&GTg2Eb9bS9EQPo(-IJS(fCALV$Wf=>U*|BL;$M7NR;kIu{^F($Jz7QO(mW2I<?PSPc;XyY
xRA#lpG~)Zmq!~?80fJ|t;nIH@){MkdlhU5DKEA@mpDY@dV{!P6s&NXe+lw0@w|Tf`Wx=jP03r7+&zl8He6W0MAP#8@EkLYT|y`>&;6PpDG_
Cola(*`jM*Kim_@x~A7m`cE0Y2h_IuWzT=uTRrVB@pSK(*PoS5n(ob*ex(oPOX5soe7OJj*wH!*6nbyR>_h6U*17X=aBW8{g-71wIbdPDd?S
IxjyDG9Js;zx-aw0E-|eK$WPo!mKTD^Puemg7&NC(v!>E_Qlc<AtI#e>4hoy<QrmYi%O*V`nuG!&)ggofQ+3ZePk!1dcjA9&~qhXqa-H7@>A
PeO-)hu1&9y+ZZME9sZL%y^Io3CCt3gn^-mFf3p*3t-H1bGw6M?EH@;5qV+A<eW&CVe|Wc4o-=<_e|eXO31}2T>kUV^F`U4f!N%Z*(tdtY4W
xmVpTf0W-?<m!nw&FJKTt0~662e$^twnIP4D9|g;heh;rK$h5Gw3f130={mG~{mj~&0TC3D{1(QFeA5(K8)gPB@BLS`Af9X{4Guk(P$*r)i$
og`6Fcl>HpSiS(&rrv0_#FAI!d(xT2C*|L@E|~-%ygvY#Vj^e+<0Q($yjI_{;^3HDpK18y0LunslT<#Yn0qa%9PhV!ocIVb=?$(KJ=n4ro~`
E9YFVeSFOMYwt8m$!3ANF`tPg2dYfSdi9ECQ|=kaVyXkHaA{!N|Lpv_QTU)~5_(a7M=rlZ<iHKjwE{kF%_mS)6ym~>jz62N^D9rLU%=Z>{kN
ZfZcza{$aQbWr*&+@;_W5>{YDc6#8P5G6yP2)BbK<L8%_?5YTkE$_NzPJl$>8T}%m1ksLhLu)!_`SB90i~-oQYn){TOuQvB9*I!^ej3OM)-T
RiLMnL`@{;I05rxr3two^hXkY&8`S+Ci!q+h$Xm({{ly<Q3+^%!SrfQEU7UH<GkapahL@OCt<5vDfTY{)++5`X#pVbaB6gunwr5OwrR~yG$M
_tXy*dDm_<<i3;W~t~Nvl2OZAare(~P*RZ{yYem^8+^3yM5A8V|NT;=yxl;gJ|Fv=18zNv3umw-C6#Ch;?Wok%Xq-HUzjQ&NO&jJlb2m7dZP
DAni3OX3?fWoIh+GS;MHGxVMv0Z}Wgy4>gZWPX+KTdaCIa78{872IpW1KG?J^iq?F+HxS<*{&R35(0ORxsYnXOyx@YYe;@cLJL4Jy&)uTYUs
3*bo*PJr5@55l>w0df>7@n4fX4E>u-prBUdydw9k|Mn2?+&%-x#PH;VMvWR}X8`r`2U?T8GPHaFIdg3zEQ;kZCqOArzsm}JikSt^ct$oM|0R
PPQAXF^lpkS1Y9=s)ab9ENE9@tT;{heJicQtR1?i<o{4;<9HXesoVv(NE25Azw;PUWRu6zVlC^27}+;cj_N<@4Fw;K}pe8SHsZ0a(ig-t~8p
yG~6<ikmyCk`9R1-KPxay()&b>-`V{yEr!`!tbPtIVVVSr<h~XI4^|iFJao#a%X7TMLYXVl`{et}<^12~la2!u+xy=^%+xC9-m923hax%kwq
PdaXGe=y__z@Hmh?HLS>a5RxY#hcHp;=+5ZcQS=w~jR&mKo=`&^f6U1ceMMh3#R?$~CG?qRA38Vu=Ah>Ye&09qNELf#zxlKZ8s@4Z*5rMZ~v
kDgSc8;Zwd4?d|X8oWes)yD)k!7^N|XI%y<d;+?fGs5%_c+eart91e1o_7Z(P5C6@0b-GB*W`ibpR|Ts>K0P?Pm`Q$%t~~ag|Q#TOZl4|+Q`
bIA7L{G1vzuY^HEXFJQQz7sOH<YuDw?_qfj_hvxXXZJpv=A_5su#Kt|{8AVYVkwBnyWOcSKTZZ=*v7nAz}O90RH0<fn!6p5_OAq<P<6fBnk&
_Vz%sF3^lk|E>F%chTG6X}*APsO+B3ipcyZ!qWDo`VS?`sC8QGMB}~A=liu{={zJGDUU&mESawvdd<BJSAtws$hRM{VHVr{$AB{{hR6}NYZN
xS|RG_*Y;z?>LrqJP}yBVP=O^%tHs&!&L8CJ_sQb3YUg>s<O{1Oz7B$i;~I<UOmn876WIF_Punw87C`=E#?kUmPqG7r4(L7L3+Z(k8e>tOTR
Jg>>4n(&sI))Lb|ytn?paoxgcT3~K4#|{I&RqAe4M5lIO)+62R7QxdGy5!>*TTMTjqat3=Gt~G8^O%eE<e}nbE-?%j@1v8=0>=QO1)~v>iR#
O8+Po#Ue-^yA*T;-JE5*{cd}02@{U5jkYyUy^)UjDXYvEl$WeyI|@g&Togu=V33qnGioZr1R76r)(kZTzXlc1!%DP=QT_OmvNq1bTzYd6W+7
mrM4oga{g2eD8*Vqw0USrua0Mmin)4<o)m4f7+Jh>^<#_mGIjaXimNRIE%k9)ym4-V3zFXY=fhG9G1FB__M>3MCMF2KuOBO+PqU@j^P~3;mO
!%r&z%EhPH)cYn6QgZ}8I(_F7#b1eN_yXwJ0Z~nyX6gB*4yj_zr-(W<417|eHu)Tq1*9za=owarBDmGb;=mYlfYAE3F2e!f_s%lGvss!TRA8
FbQB5Q4?YH)6OGOKNYc4*`fW-q2*rx`FXHzD45mR)1f~zT3Ki_Pn4i~7j)8bJB2P+KE*;xAt2}SvP=L1YZtod1V3>h(7^XwjIjPR-K>h=c)2
+?JGvh^3shOj?^N*m}YKNr7ji@=&8F{b5wBcI88|CYfy&t34(+i-qcIT;jvlhyuZgVAt@ATSNyUK50VBYs$coU;E#1IByR|b`#%!2tGo5Q~@
6+7+U3}EQMxTt)5;zVN6*gzu^{3Ak3su8R$t4v5qO3-NS!boMdJ(3wM4SmCX23LN{a)X4<W%t>o<5(}OC)0e4V<-2nr~l+6h!7HB-h<kp9Jb
HAG&eceY^D@#zn<N9PELS&@Cj?EYl5gekl}ay+(*8zO6zb>98-d`pl?(13eQ2c1#+_>i*>{*CI`9ze_&72n0`*RhNt;-cQngnb^NIggPTOo2
{?(55nLtMPNNA7+r@$5=H+J+nIQb2Jh#BPndHf03H6o(GNF`!naz{=Uool8L(#^3kZu`a?(o&tHeK$;DFu~5O{y;hOb7>xAz@{fP1;M%t|v4
#)!QPn>pQ=0_CIr`*vRCg>)cF63U0Y06S!%*+ZyE7&swJFT1;G*t1V~wsyk1omK*#R@4(0BPul!_4xafS@`N(Ym$bd2xwMVHz`EEVa?^qJmK
I14TT1G3yT-I@Afnk38N?#%im{GsEW*6_gYlze+Ydh33|vh9lVLX<paukiGsiPK!NS@(T<2srf}Osn<?{NZsjSCTw}mTF7lKsf{`T4XtpdXj
IYmXTIa7+mHdG=)*7Sx*uCrVhLQYj<^z%#P;_u1#T&T>gg=86M^_j?c%OJ7f|4@`xMe+bDcnj9&GABN_X8fPeU1un9qY?($EG)-=E*p&hv$0
CES7w6p;Dbp>Qqn*uFijHtz>_-RXxp{k#SlyP(;^G5uQ-3?9DH8*ZQ1RCv&_Usb<8RX9034un<q!K24+&fdOJo~Ktby8Q$+K6<6Pfxf4``@)
Cd$q7LqHng~y^>O6Ic+UM0a=-91;>V;Pp6Yca@63*(K5`P^a@@n(u4L9@B*E0|wV>$SaVS5Vp|72sa<FWXkswO$k+6mC6&SmVbD#sz-=XG+f
Gvp}pN%Kb<>N>(6~gCYwrRzqNYqokO?A+!3%Nnd1N<LnXDV?}j<%`*hJ@Dt=g7ko~knZ$P#z#AuZyr^IytUI>{%b*NHe)XAY3Q6JmQBEi8TH
!x0R@Iz470^{cLa1^%;35a;*H-h|6llgXm=(jo3g`#}S|S5}sJoANDV&vSOQ{4<4E#K%d#+-3C%OQ~E?MPm8G=w{j?T&B??&n_-g4uFbPxDv
(uB-@dka(|j_xZyrSL8NB277^$V8L#?tPR$TU$w#b?<YOJ5r!fc2+1hCIh>bN3X~8A0TQsjpvI&LF4N}A4bn`71n9fl-i@XSure$^_lUj(RB
=*IRxIZv}7udY)x{T5BO>)94_3pEQ+H~0>jV3(%x$Zo6G<IaMQ=`5g_zO&}^a^1g(k}fa}uo#Ql2!$MZs|%gtoON1F?#jrswcm;kT2gO_}%r
usMMHp4^KZ2SID9jg^zN1Cal-w8&8!7)6vR`9LUSS*3KKX0HU3QVFT4ajVP3U)fHg9o0zz~deb?4>T++yRyQZgdhJQ##WO!u>p8SzcVxH_Ym
2m;=-_6CT7mDQW7KBfGifY@)?Rdr9=uB{$?OAp^C{^ZH26dq5rg1-I@B&1Y~&V3L*%hhcm7_voB9%C1Z>*^YFN*@|g~B^0M^ICRX^cscYIWz
^kRZlML0Fa(Te<K&nG*2bHjm+&<i@};8_49tk(u34d5Pst0w1?G1HlyYQ4F}j=#p#xn$<)NTR3&92m$Mxg#gP@;vLQN2ZwU41Rc2D6BQqV?G
r=@>7WU+wT$EnZNn|beGoKFM8*5rzu4l3%}B|+`j^|%P{Ai{|wdj!h9Uk5c=a(9sKBFMYBO9@^M`2y<UbF8PCOr2OoEkh6RaNUORBi1W4+h`
DHvq5O_K9)x+3%_~gV1LOl;n(AgbUxN<kUpCD9$X*9!d!XnyLteZu}bbR%uBdkMax>UluHCLyk{^e{G#?h8|p@oo?^S65#`@#ChT@3s(kGT%
()EVe?A}&0V-i4gIN5ndf}$SLY5^*5CaLW8iWR?UYFQwKhUToW?Nn1GSME9^%TB9lwhiZy<+Rtovnv%vA(r)J)bSj{#x+YUpB)%II)~EjReO
=dr*U=(2UlQxyR9WcvaG1)H+opZ;XCGU~K8xJjA^gOoEHjE|SRxy1+fVNqmN$sk&>IE=&_3M{9+7)bqM%d4zqqB>xjH9^bz*!isXgc~UHE(I
vF$7eA)qZzrb5OOYVEHCj<D1O49C>cJC@p!qv3g=`!Bd$fXY`I3|7Ckkf^XG_k+EG$|TA_?*7oN$P2WOQrAVIoOMff2}90CHom?jn;WCmhN+
L1*QnGPR8E6eWQKTa3toDne3epm60){tXquvK~nupS_+T`~+YU{YC<Qw|Aj#>)|#L>P~_|Pb~2lPjos}u{nV6&MOPYhds=LT0FLQHZHV|*9q
FhJHI?JUbumP>9pBCg*(*4-iUJf0>^m{6bbhQsQAV{Sv}ucTD#N6!u09P1}QG|051%?4Y!r<v0SQ3ZPu4N?Xzwk7R-}!?%$>jjDQ<V2b2*pj
WZuuO70}y<R0Igufr=&Q;bT?%G+tKO8BV*7{kyT->1!J5L3wbq)BC8l@0?GM;y-J)Zo4R1CN2Y81U#g#2-(Dqz5;ik|yh+`)lW!ghdh;c^?O
Ycm$NaNYf`@=XwftYAKbCk#jhu-B3CF96140mqWzj+zHTXi5jMuEDm<3(tKtrNJkzBV$fPqE*CzKPjqY~@MV(doq*30ri6rFcx^^-4v-`dE+
q5KhEibNW}Ek{!(Ii`yt(TwP@@Xtci@AgnDozP4Zxw%7NB2y`Mk5ZxpZmvtfR#@VWoA*c3YwVh+VXfl@hT90PMQ1NqxwAZ_@8AZC*l;{+}3~
S`(nj4hwFUY<0Hl5$u67*nTsKisk&L2}2yz=SJ{so_|Pf0cXLjP~#5~^5jz9X+jsih+B;XLE9_S;j*Ia3&*3&5MZ><lHIsY=sKu-%fGf>YiL
=tJ?11apCg^>I00RtUh$KXQMLqc$9_hM8sdSeSt`IlV`Jw$5-xtt(O^2eou02B(QrNNQnY#nrK9SQXrle4yY(E=ka*p9u(W^rr1i{KeRlMy!
zWDGa=A^!+V_8$-xd1M2rYpXpyZ8=kDf7om3ihrIHdbm8p!mfySRLV3uAbtu4ZsQ>$6#AF<i31XjzbK*0(IP?(Oon=Qx}EozVe_94%_&#hDG
`(DKcNA*TcbPTBO}G#SzPHA1PtZNNY*1?4*D_+UG3L}a`X-yOBL6XWWgsdi{teV`ZGe6-;~Xwu}mLnk)_YF{+Q5+FHKxMq#YUA{?B_`?Z-p4
b?Y#aUS6i`A4wr5{|Ev$>jOqU}^jjAtYX=IMG*VEJRz^0<L6)Cwvqo^RU3L(G;Gjm93;`%D$CWAS-HV;3k*8tjVC3j|QPX3?Rgr9Wlqj-9@D
>z^2luvW*d-x@-Z;y)On;0vk$(>}Qm%wF9^M716u!6}K?A<UoM-Y&N`bV0|dHLRF~25-#|M9^E9dC%tcrmB7x#>V%bk=5`R&DhwFq#1NQNQV
_^G_^@G+;TtW^#nLqgv=9$aGM(3AB#CqTPVN*%heS^s?QO@=F~Kj{)A4(UM-yDFE<LQ*>Q3~Bt3D4OTva?T@nR2W-wCbCWG~HekN&Idob6ha
f<<&auY?DH7D$AW?XQOKVb)Og+OUM56m70kb<YCpYx@DqW1h)qUf#)w>vH<zi}n@p_A(KB?s@7&-PGYz9=QA$f`;ts^O9)6Df#FEUqe|mNOX
llEydBUE_$(#BbpN7S^ub^+y+1^K+X#E;3D;{#k5sVfLmaeUkEG1hEaSYoqk{$bW!?5H}?!6c0LkzAY;>_3Byh^|t||r4`WVfFr9e@p&6yMY
Q&b6cOwpB(c_v&yxYHV2<w>o=8lQ)KCno@{Zs=tM>zCe^(ojlbx;V)aKb`AO+eGA}DMf<ZTI)7dy-#O!TF&3Jq5E+0Z64c%0w{Mh9v4yY_{P
nGwUWL+5&>Ip~28XoaSi6{RP(<M=nmdplTR5Rijg-YU?Uc7hxu)9S!E7DM*IItxt-d;KuRRjL~nDDF&710!Uh`!n32{zkzKj}24O+*Pz7Sm|
EEM|TGDAb7hQ?g(1jNs0x%h^lV-MHA>`Y~EybAw}0^Qm-o+tfB8I3EGP;ttsC`J!j=J_TkTdAZ@iR{HQtpb--X{&@@KUM&}n_0?KCE<`)#~?
7#`|fAg-Vs2|V1bYmT)IKpU&B46=uYZ?)u%~d-^SR-9lEIsQqq!4^5AYizPf8wdz_rJh8A@&(dZ&j=i8GYs4@maME9<?Bg#_;qk`{H|!qs^~
3FzJ>ornl$bGdvjo;7JnF%5te^qqUHpd*Le$^wvyevmcv;I)T#JWcl?t8tX}z2&*59<n}Yfd+}?k<H&FAcYxkJ0?A}jOIA*-drtx)OiGv*Gu
zZkN5q>vW8r;A?{%+&o0w_eQ5!d$1V(PQz6<OIG22+z6w>HFQ8i%9O<XS<%iRpdU9kW<J+iBg!H)HR{oeEPBr1P*Uj~aCNeHY4t7Nf;JI2`B
jrerMcJVdgUTycZ=QtF5<dJG~;)Tf~$v$1qIyDC^mO=8Dt?o|Z7+9I+i~R`R917Y7(IwV2%Fo7Aa3!OrUg1c_lCS6P9AS76SZZ4S$<%f%VI*
w+bLU7hvvy<E<61@bZ$;Y}F0)BzQI}Fgss7vjXGlCEk_<qCSLAd4Dt<_fIwa0!#M(qKHkirZHz)6W1f}n=ht3D<RfQPPKFAKK2q%w9TQ|U8Y
OU4Gp>)GJ)16X&4yG<kz1(|Mcj?|xvXb7y*SPY#aqYa&BTL0$)=12uJ#EnSxX(v&iOxv+s-`Lu=|Rs;V1uj1JF^f`cdWD$(eV4NBmUOfQw(E
u3u3X0vFgDmbZ<Mq-*Jp1ajk%YWe=ar^npJMuA+=VCu`&VbW1Pp*6s~b;od235Va%|eIg_yN})N-tJc9C&v6RcKDILZqv+R0)D3@Z?`Sr9^Y
LRMYW1qsX61c1(*o6feHgXaLw(G@ZYapC!Av^?{@52+(Yw+FeC7@Ru)2l{2rWmeC1ff#xeI4Ctyv}lwDW}hKnUR9g#AFZs#!ouT??dIBX7tM
=#9KrUe%I2&umm4Lwkip>uwdu5U?=7_+xT{zCiVz@mvjBvQ`_UsYe`r3x5+7xPCGV*=JDl+#+~KqoE#^WwJIj{T$$R{2JBFcjYKcH|$=ET{7
r2CLrv-KB}o^YW&ik{#<1wSlJ*D>D?xO99f`<yp*d91MgH;-%Gb6rgdm}e=YuntfSLYfb=)kQH{YrC@itNM&ZYH_owvc5UbP8LP)y5h3MRaq
6d3J&}1wf?Q^7|xf~W2{t@oSvn2HUSbH0HLBJGh_KHe=S$5%Pu9l3t6navtl(}rQKTh4+*a+m?2=y`qA9H7O2$0bTJ098XAH6N7<wb`7<OT*
Oi8<1%H{)(Q2fi26c22{JhRg`fjfZYqj_?6k4sStOBpJI=t?`N&m$gm+E>9yhVNiS`G>2i;{2qhv7p!JX2EAxGncElSPwt06a)azgfYbgPIu
}zB!3t|bZIi0yP_iQMuk`<nBh6=yw3}l|Gwtm%u>v2C<wK7^WNcZycWpe;x;*7r<YTDrsHpo0acm(SY1W_|2yjRtdE#*c?B5{{r?$&y=p$lt
3BlV;0H5H%Jc}zMnpM#a`y8q&IeqslZg3kdWanijydQ}b>*?RrRngo?!*E1(U9?I)6;m8=ID@v=@UTQ&VXdWGU^MFOHWSwWzk_-2N58bti4`
(B<YTXD)B>zEy&Ig#V<zChhkwa83jndAJd(~MlrYr_>=9Jul8y|IbZX-^j5oHS^gPW@q`U9i7Tzp1IExF6M>o|lbB4kiEs#l*LS$G<;QT&Ov
Y<rh%8&XPAVUoKEGN8sIVYk*C*Qpos4MS4t#^RtCI0_7a?z{4`c&W&B*%Gy3tp9hnew_;t5Og9=!x8FhKt8YgM3o_?ty=QJ<z_Cg^HDsD<%X
DVPRdp2N#yrQ#di!t+ru6<IbG$3EvL~v`2C0cj0(XJ)RRK(FHno&uy3I`8fW6^z=UH2kjg~12SD;VW(p=%L>?_CWFRsz!`Xfqff##{58=$4)
#YZ0{k&m==U)4X8rGD!G>wY=opQGI37pst8@GL;}ORzXAm3rIaMQ1V1*$azl~Yj2UQ6W#sS4w4R6p<Hjx$x8I?M+KDNbu^s!Nx)FfBzej{|X
{a5TAt?v;I%0NG|^rmUE*w2os%z9hku(lJ~<-SJ%(zI<*lm;_Ud`Y2BIQX~yjaP7%jgCzf28_1#h^SwOAveaU7gV|3SXW-lm_62cA9Z8Ya5{
Uof2`o9ulNQo9Mi+d(u2EM*J<heQ@p&VR(Ifcd^bJJvY`4P6GT*Bayo6_3nMQqV?62pbIhK$QSflM{TnG(C|~a@5O}zaf)xO(6%WhU`}wh>8
;myh5>fyT0P1T)QpFy8__{2xwmIu6{Gck4n{Fcb8XB3sZXhZTqdD*Ar>6NC{CSqOZB0fiJL@s)HK+sp0&H?P1HJNMzwU%NnM>=%n;-S?ie}2
>S~-d}-^v3U?w8+^r%7@*Fp=iJ-Qu$SQug%K)lzu#hzeP@Au=E3zbf<DjPS(@s}XCV(4!GneM^Ahwm1KU|D49yur~r}ETIUqP4Ii7`#-C|n)
a>09mMjWs7})r@l%6Y1q)>>zkcN!>dPIDHMXdQ*|3F-D5FY%Wy))5<>Q9kqKV#ICs>=p#tb7yFd{w?R88pq%?r?3ITOSKav`F}OtCQTv%>?-
u~BlEN6pRFU_6gUdn|->4c1fC>wmx)@@^p}_ny-gT|=iZ^;AaX33d^sMB-=F0GB}$3Y{9m6L@uA^CPk#t4c(A-rAx6Qiz74-BypEg*O>+7G*
prqFqK=w7WnN8+q}5;EpP(8v#$Ld}rX!vH%DGb>6u4^3>wHBz__Zka_25S(sKi<Z6_+h*uTY3QK@Z7cO#<%JXkv7f)GP*AbR!MIpu?H{?yFq
+CjK-POe-&+lI#U?Ir`yN|q9(B}mN%3g}l1mac`B|2pl6;5qI$6cH|`j*zMnyhiOb$=I6jMw07#%#MKWfwv=yO&69YG7*c&vF+Z`fK>8bm2E
3s~~wCX6n^x+B<PtXHUP9%xb-Djcij?Wfvp|mk>vS)kxcvN>TTXpB?GGbV1KPEXXbt#^M{b?S6^)hNDvTkHHPhQSPlRT(6H-Xj|V6@lEq3oY
+-uZdZ}K<K7?>8+?5$+4wP1b?euY*A}oqy9L)90GikQiu8ws4lXI(3x4$paKaIcn%~&ME_ndYg_r?1`hxdRs`}f9X<{!O{rmRtwNWN4MO0n2
sFr6v#~stwDohb?-AZMusrD5=)icjuzx6|*`Q$+JnJZNq2qaZNd5gY)KFQrY$1-;uz{!t)o~lP(d)I-4sy)P^CPdjDWA>bvcc@DJ2?{O||KC
v?iBJ6sbvIj(GdNRC1pi2}02P83fiW4$tM-``Z6d@kDw%W5+Q5xcL@?F|Z^!(`>r}y5fhy&X<i|Fpk6Iusqu1d2vtn-4dQU?5=C!85>*L8w$
&v%K1<+GuNmI>-5H6?fX3wZQhGGTA@oeA?^2=R4E~|KG5d`C%MPo{(#nd-wSQn}ZuN=hP*LB=G`YsTuV1kUK1rz&mJi$6C<}p$pp>L;v0W;y
P9;``{;t?0!gt1dsSscfrj=%THvqrE&^g%w^htJ30Bc1k%RXxt3hov3^8%T+NaH=;946}hm(fl%+%cGH9C1d=An7?7nv=wzWbIs@XQGddJ0d
zfhwDw|;`RpMg0l>w$7MYsXB=VMb;jESrDOU^$ucVru1sK+ys>M*m8lO3awlbZqE{q)-C`B6DNav!3E5KZbQR@?YDR``VgySC*p1TAQXLtyx
tyDm7!<Qo4Q)W6Z!;mTq$OIe93Ha*xYNsa_y^yyyks>w1Z%^T07lQ!*w(h(QdVz0f`X((4rvoqHgw;E<`Dx3~IArrY@B79esIt;7nOFnfv9K
v?_+F-f2pV*XW9sEks;A7NQ`mDk>^@{OKLF!LOb_kzR+n-Dr_r=GNvBOiiOI_}QcO4yB%19m!&lt$9H;oBv^FNb8{c|%4;C~}Ii}wCkgnsIo
y`)lMH(T(J@9pTkPgIhC`05#eB<P#Wp8dYxpNVo2@*~s4BVx0%o@%*TRjj82)vUnl@K-t>(q&@6St~WNE|ODLLcQ%-G%TmRZn`gh}8~_;_R1
VEEs+#OQW5<&w0C8=01u$<V^HW<q{y3Xs;tfzEMG|G%Sc)9?t0W8{In1a$G>4NoyQ$|Jxz*%&fdzbB)y>gw*JVU;{eW@|V(I`r|kSqCN-RDW
-5%=;jqZ)}r*W_%Za;Rc5rb0DddMw_)8|V9oEzg!^@eqN=0b3J<Wf;$g#4XuCTueRKzdpPS_U0+7{^JIK7mMqPC|fS0p}OjBPoFtR`wMc0^#
HH-VFiFzt=$34*cSW11q9^~Pg@>$w&6kFe+j3xPJ6z7qZ!V(>(_uOE{pcUA6uVFM@=Z6WoU^u)G4@~xp{vZjGz!=V2Lb(&YESYGbi3VJbU;_
mEzSk5F+}_5ST~X<tyYUEgE@7yNrk?L?Ng+6}C_pbBcLTQkFze@gW$nKoOiUypASL_=X>fn)?M_-sf=p$BW}!-EteNX4!u47lG^*D(%U-3I6
=r#RZC<uN<U3uVQN0eb_5R@QDX)I>CE%Pv)E`7Vo$9hYLrBCX7BkL$S3WD+6m$k>^I@Rbh+hPmhQ*ZuE&L1XGIsO0;`-)=H97XnWovT|8p6w
w%Dvi;Md}bs<fV7e`qt8;Fd5PFH~Px-@6xF$Aita(r9hiDYu*p=DKB%d`NsvFP03?!a0vIu7+W25v!ssMHhC*Zodp{loHYX(Xbq}3!Swl5Sa
+q9%72lgtURyM)aBQ2&A?C8v<o$*f-F^Pk|*&}Ydi8nk<j}{11?&OFMIbh76VX}5fI9xwTIBYBwwuyQ4ddRB}uz3D>(6P45_p<BBik*u@b|z
Y|9WC?fEYR$KjX!Up(9%TNXic6(xwPRMLI;CnEQ!H`d$~O{74H!0_Ik;6Gs7`RHbPLZ<6Tdu{2C@$3vk3+{~ytF1grICej|v`Lh$qHGk2o>1
_dA&6D~)w=C&PHMz}aLX)`<q|WOp&}AT`rMW>4WF#G5->79f#}7%fo6F_Ey(9QfP&LV!4DPA<+fa=F>rN{m^IB{aRY^Mb#}+S0hMh!f_TF}d
~@vZWFmloshM3_uib?)YR|0(0S5L$D3LmBXN><#!SY4d9XBb$Ox?r277O%a3?uo%(mKiaTOMl3GmU}0Rn684Xr}8KE)C#C+%n4WT&~~mxyxu
@hF<XrTdgJSjd`xRnYC-~gM@D$dX3TEgjNLo9aXQKX$^PQOAvDODFR=Adc#EQGQL5O7=o_}k8y}!X-&ppkY$>GuDr-YEZ4E<1DAJoS!54VIv
+%vACyDEAGVJA6#X+ppAg{l#z)2kne3O+zt}<f9|j9kV(y!K(q_VoBf_Cjsv*Ske;6aRNIfXUE;=A=_f~3H{z*hz;kw<FA<QzNHdDaA)!fdo
PDaQnxH?AFiB(hMZnGVtAMJeB(n%BnkS1hegY6;0M*kO!S*te~C)%B$-g|j$U%Ga}Taz*#>07Si8a(^!8*zQu(3GQqcR$gx-QCBwfe$>FWAV
0X0;ma?^8)_|XB_#&fdU+7JYS{j`2SK!mj(?1{9G9lwH=w>4&jb=h&{kQQaozcVF0(Lsf4Ybj}%^w4e42LG;S&M9`B+(g<6-?y6PusWS%+FW
cF<GH7r{V5$K-XoEDD&fvX#{{6jw!BA7QhBA*te<K?K#<`DjK<yGY&)<TUNO8(R;LV(ZYD9iv3XZ!AqHa_{_lB9wPrn%oKk|6=LvKT$91(Op
KC#UQ8ebmf2(w^ZU>Og2(+bN0XY{p&p6NK7LkT*uGyMlS(@~5@clm^Oz{S>$}kTpBW%+*3nLg^h5T!_MW8LYhtrR|B4Dfs8KEKGa5cUg|m(A
E@Z^qQeZnl&`D!TU}910$;!ykauX@IjM6rJUOe!p+&=uwoV89MiFK#FaCEo`!Khj#m8DN&l03Z8(`twkr@2Pen7eRwQR>r99jl|63?Xbe3&4
NW7apOK;?n+5ANjV+%=zvDMOs-9Q@@kmM`)jX8R9E5736d^fSzU=O|#!l@!w0e}JvxbimX!4zpE_28gI(u7F^l{0%<u0W5&y-Y$UiDG7skcj
V#uFEaCmhRyb^bshm-f_6dJT*<Rx3V}f!79UIo;fFJo1qM-7_~1B?@PoeQfDeq|31dpaBCUSE;J?VCN|!7_3MVyVAHTEZ(eT+d&TLjGLj(;^
1VDWOjr0Oc$8cg{jF)uDs~{acSpI;?HLm{&L8!cuVSn2l5ojddI#b(`_?@f&BuwcQaBwt6S%c~U{1Y@%{tKv4SZm%%}l^T`{=a)>UZg@-aA2
U0CKMaC^S>K$^+WbS;H?cd+@rR9JB6!VQ@4|wwi<#BCA$?`V#$(A5fo&t3j(urrM6edTvM1KmQPyj$hFU?Ne7>j3B}Fio+?*k0R_vrihNGCC
?l2QD438tn(8dpy?kDC%U%IvCaYofigAn;U{yWAjdvi;S}>x%hTV~?%0eJEeLh)+9Kl2Tfhk{(45s9rPURcInxsx&w~ExnV~81mYMzLb+`i7
G_px)!7_;&DSUGYw8qrsy8ECDDT$Z>f9B<XMG)RMx0ZusDKl#5qoxOQX_BB%Czoe*0}7J3h?3u)&RK4tT%@hdF-EcB0Je!$1@hohFOm+L7iE
1Gks;)5_P^bB+^+2*9cW)s3+H!iCuRAC7{0Y>+&^J$Of$2noB(H%yj1^&rKRA`gz~9~vj+2R6p|j{S*y6|XQAFatI*afHgiE>h(59SD-DK5Y
@Jd%G$jFMTal%rIGZ{G!kqbOnfoV^WBr7wd@sX-`c!}{a5(|d#wKU5YW6AgxAxD^!0<rX#k$9u&420|0i1LP;D<~F;R47<F2vF$nn&;|IzYB
Ys*|a|oeaY;)L%Z<7OyGBdPef^n!m4GUY<#psulqHms86(h4uMigfXnsqR2epU+15Hn4_)m)K0wI3V*jqusUco>xG4LEx(T_v#9<j`r1uQax
QiRo;G+-8|~l#NkEF6WQ_M&&RMoWDA?%NmbnS{1)Yr3ZEQfwoF4u*A#_0bUmSOztz&&<+P}@m9YV9mZSvlz9kKlebTZd$B#(aN_ob9t^otPC
zdR~2c)#^XEO7rtzeWs{gqh~$4V!S^zk0gn5H}a-e%*{HmH;|7LNx4+ZDN0tP+wBo7){9|uDBelRf%=s!f4na*Z!|rY6J4lq>gsD$_aTZb`|
>t&}bdXcV1eeq0LRw@eN`y&mV)ozfz7{1-D5T2lHN{49TT>Cc54I(QuOaUI;Qawrjl}2*Q;TR4HhB6w$-ASqHkHES=*>1`>#0NPc<7$ODlMk
~JSI_|W;70dvAm)p%$@=9OL;HC1d)91NyYE8Jw@t?t(QPaZc_opyd|jYaYfZw#cl{H2Kkk9&*|G+!3=GZcGB)f^`*m#<&WB{2!dlV}vfw<yP
`3*v5)=>qC}JS?t~VwxXmhy}b!@33x+mjw4>7!bp`T>&}orHfGCY*-wnd6F@HAKWR<C1DslLc}>5VPYtsBfFcH2s*MsEqtU>S0$sZ^}&mqr1
awT2(paVkG!G@VsOmr-u;W#>US6Dd%Ivrwj<^$&3grZd|Ey+l<Ec32pn8^<yAo7ID_Kb65+Qzo6_7_#v~4s=<?_q^xqv4gK2bruCzUQe$9m4
mWaoW@YDbABznZF$o&5dH4UCUHs7~J{2^&+?K>#s!lH|E<^mN97*2j%KqI;5s#51X5FIs4yXBF8{^jf~s6`iyR)F>={@2rP8HzTTgIOApdJg
~K6=0JO6W&izzvNvKhN9R;Sr+~23pZg9!012%r~p3D*Fj8Asc1=7cl?PNDnvMeA9CfnmQJR^vn<3m2x7}F_BNCkMgtfZdPFOS!nGSJ#=b9AU
R(8~+xf%UCTio89H$4DqSbaOKC`v{SX!MUPH}*=b5!=C?WK~A7gXY|v;62@tyA#>`}Dk{wLDu2WV(oZ<+SYs1(5+`?;iWygRZ(Ajkvfev&aE
(mhvbTWDeQ7Nd_6=fI~U*`8rHA;_pmt<oN7Rgf-9bw~eZDNI$rW1OM~ZhHF6?3R2b*KB^lJvq(3$%qdNX?!!hBc_U5cv*0+tFo${^*~F}wjQ
Iu4?|Dg?58^@7e6N>05%ug$f)ex^jeo~J^wy^6GXrWLJP*&E1>5Tf*4zc%NQT#N-`b;oo?@m0q$@Q!S}y!{hQ{_4pb>t|*G=p`XUy;aSGb53
K=Z@AVp?QwfZx|0mCT#1nsCis7NsNd=s|F*bT=*B{IWsxDwK)$B3p^VA9_D+Dj|-jp(R$^vnBPv;ul0&d@9*+z=WWH{0$dNJhs6u5U64H)E=
?`j8M)17AH-??kV&0#8aIb*uNUMOkrcz^F$D8PtPXLI3oC%HOs8d3V0Y>4U93d!*2C50O#u&zRyahPT#rw@2c#$We0`J!vyzL!%;AQo8pU>T
Yy1~j)bj?g-wZYQZ6-Oh9=cJ4%gXC1$SJl=8~uuz^^+WvF}3B;jv18x*}_>fME*2W43F)Uy_gUTe5Myr*;Av&|=18`hv|ALBp~7daeg;PW8j
`9*XBM;njAoYg8dKKB|jPRnd`aohY&GNDMj2*2~Q@xdwTO004<pRYeR_4=ykuXzOLD5VvTVQ{*6)?_FaVYnm80nUUi&^b%l-7K88JghUsVsr
asZcAOxD(4y2oC`dIw$e&60P0PHD7%_B1-Rn@gjQ3l7;3Wp^bRY$A(?dBJI}BYc91h5C7NvPc^%HD~iX~s`Zi&kWjQ_8hT<Z^6f$$jVnmX&y
_NSRK6WdNK;=vn0E)p{xJGO(fVa*JC%8*=m36@nHSM(t9ej8gX#Kzc@?=DE0oZy_SL5C;^-CfoRUrC(j!P|3y%!dJCz05~H_EL57;exUOph}
c+#1A`MVco_n_4T1A-lm_l@F)T(bG;!+0Fukp=QWSi9R~xzl8o}Y-VmABSt-3m?-K(l3h?XfcZ>Tq{9`zWMgevw=Pi~oL)#AT-WD<03^+--J
u{xQYX?=XfR%IcT{5#qkB{PH|6aQ2J0~$sgZ@`5h}&N2&0ORN_;LX>%H4Z&e+@g>^ui6Zcs|WiO^Z1|Ow4)T)QGL!Y^DyZB{WlNM%ee~IaE3
icg1i(sMLmk0f%t-nx2ee@IW0y=K250y()LsNTikyI-)gwmsL+jE!7TXU;0f*t?@14{edRs=k^xD=SY?V`^CXZ5aE+z2I#^P^LWK;+*wRIlG
HdS-4}R85!1%hx_A4+RnR8tPV8jF(f5}W;^+gG>~YRv>T`ZNX*po2?4D#EO4+6%r&A2vbMu?mD$|C+Kr=JOn6$Y@fWdTHNP%2}J`wXHl3#;`
2hqHS+X#LHtq6tbP6gJfy;?WGvl`bRfj+ZbCb^tvSn5bdU4r|Z_T}JLl9Hxb-jJZfoU-8(re=heTfKT_MQYowHqm05UWbP?mAD6g?6ei~|F0
|`<$cVdr?ijfw-+jPwzdUH;r~KDBL|Z>iUS2j;<x^81Oy1SV(gR9bI{F9;_?MM3%rjf>-;)y0!CN;`{NAb@z|`w^v!br6?I`&Tn>?gPJ8QJ_
Bi*LZ9&lJ$V1{y;y@B=rOPbZn|mgy4OioNAfPomv_uJ9fmE)#-yFj69!7~cN?ssqNt%c6Rbb8Y7ryQmqTCI{y=`I30#a_APgKMv86~Vbbp$1
mbz6oXCGV#4`f2PF%QW+uu_#p%N`;{pVM9AfcI9mAvRR{4NB(4&zQQq-=-2BiV;)|nE>+PC)&{txh&Tp^b?=qL!zS?VNZAi^$hd1XuzXF$U=
8VrjWi@XZG4*WL4eHsY;<rqt1F%@t&11l$eF$D=xKpNkz!i>n=rVt?`oBm5VN3KnX%z$I9E5*!U-_-Y1Bv==3sH+A&;(9ZPY<2u#&R%_-%I!
X%e`EZ|An$s2NlMBLZ=p;#(+HsbevV?~aGmyVgJ$IYk?oUdp{@O&T|5MqPi0=6H&f(hEwWPD!^3>r=3hEdBkOBtfd94Qu?MZvW|QOY}O9THq
H$SS93@E_VdIn+YAZYZ#r!y5PPI^Y{^Mp{QC~j4KF)Vtgm29U3Sos2;nnAy&k3$k}QR9)5`lXfvbv*cmSh@O}P`&k8O1G$kKf$huc4@){~>x
HbF*c$LcgEqmmR8_JY9J(SC~0Zx*&Jk9C#EDngoMR(-?3F$#;XT7uSK%az-O#K$SiQE(W?xYNrjXZ~gA1{UsBvkjO%d2{ui?59spq^VRxS{K
y)0$iWexUH=b@k9UH`1`utoZELppATJqMiE2?tV0y)!{aJFntPSRMSjbfk~ik5C0|^8VaGo0e2ZP)XG1(XGhJSqNvXr<`)j`-8h8m8i&BJx5
F0y(<37M{W2o+UOgn5C3cUg5F;+b*yHUAHWjznoymoBNclbu`H*&q>kxls-K@yN2hopT*y6c6NLhM!8uxNoKvMzK3SoYui-V2{Q9jD7S5v{L
y*{QUr)4{!0D(b74~D1KJ!QVBPHH&S4pxiL6TAa*C-;Qi9~gZlVxyRX4Q^*lKoEKZ%7(;-4ixvX?8V^_c}iAQw{1$w^!o~_vxYTt0PjBRk%j
Qkt4xR5>WLLq(={y;Pc2cw1gl=s4ne#PN982c{ypu%T8E@Qm~TWCX`=Y``*u*sUZFYI(dhP{(6vWb?lYUSCO0*&$1MK@cbR~kr;XvVGdht8W
``dA49m^KQ@$u?ka{&=v7Ma?sRdUjR!6O#ITO~9(#P3Td~=VO@tm?^IVJ3sfJc^b_yJFM;`lPE)Nr1WI_-5h6J<Cn#X$uzZ{Mgrv0aQa{?;f
mo3*t2c+1h@c@D@#ahgWQA3^k3H%AyRi2_dK`+3AffkD8qr2hLOzd8<~ye`7Dy1QSq(akq}M|I0XlX{(xob(;?uO!p>GReqW$fAJep%%e3ft
a?E<??GHG;_}D5S4)9(+2CUfYY1DVFXH$Jce7JTG7O;WCS+-O_SE?VI;LTJ9u8@=JsZ1T7&X7?TmGn3vG2d#f}QO`W-9A<jr?kFc=A=$stIg
8gSL2k&MFTixT@M1kJ7}TIGQ;BEi#;4(w(0jQ5}r*B6nxs}MBkhFaCdbesws?YX<Pm1`R)A-A7W=H}m315o3vB$a}|pF`RCX*7tGAa0V2?}e
^fWvmWgKns%obS-E=i&wT0^bMyjkjP_8Pfj;Fi^e~(*EB9pQ<ba5z-MmElSydiINBbak<L2t5)C-eb;la86uXYJ(bAD_)YyXH`w6r7^8IIxY
Gv3DyxfI;^p&TTd=jYOZhM>R&>*8xbI^VuehO$U7GSYTqKiL)=63CHJ^1)u_G1yY+dCYm0Te9l0T_w%bpu>eC-n&2n7xb#DO6I+%#rjuw@I_
pp|YaA=LdHpFAAn;nm2L6BTJTR)RORA+ho0E#i@8Lc;kcWEZVEjDWWHkZ~GG8mYEcG>MS)4Vh$4lXxG^uqHlOOcF3g?E6MntlhOP&lm(eRJo
3PGw<$EwTY-@jJ>Ld+2W2Z2Hl2+|s5iNFvj^aSi0UB9$@d#C70WDE7rCeuSqDI-r=K(|Ia{7`F^#WL!PVtZ7-^%S^Nt17z%A(d)+}B^D+ge}
D|o{D@xN;=yp;v;Xw-tGg)b%ldu}yIxF%f@GatgD03VL#u9e*|dQ-;`4!;K6IxZuHApT>n#NL&Kfn1D3IJ|<8{>fsA0h&RRx|eLE_+B)Q&em
C=SZhk^o|Ji)e)5^0u2QCBysN%tItGY}LY(NT%;BGb9$^)EKlA*u;dHU|;UTu3cI{){qVh-NP-TWsqOR1^n^XG_2)^=UWd_$uti>QM8797Yy
Nk8f=RFC?%*rXqP9M(v<nJA-6rvoQFZ9mmHpv15M(PJbpb8F1|8ZJ+i8^zJ(zj!gB|qByp#VeK7Sk}lK_y*jEbF_++zn7*x|J1C9a4v&D#7Q
7FECfB9@Hh4%QXjs8`oOg7fED~(qxdlNK%ABZ;HXe2eER6r8kBWA$90`e_&&I-}mCwJUl$W?U){9$d$(x_ZSM?N8rbF9M6<)$&-M%_r!gZa!
ld7-TQkPbDH6y@=9gWs|oP@NW`1nj~*@G{VD`rk$6OWF5KK!>r{kD;p~lsKCo&MKQYo5sTWMEd3&Q@!72QJ_d0?nwpZclX-=RN-RI<Lx(^7{
5hSXH4jT1hS>uC-vHi1ES(;^LzZb!g${zv~QdzkxJS{6@UQ6fkOpH?JOuCMeYQ3fT`AUUP=Erae!|RqMR!l%$Ku@tpY;5H;ykt%V2w%DqL=F
Vx$}QIai&k{rK|Y0tP)|^vLJBG|{iF6f3#KrWn~b825#pt{CiG91ti|W%k`BPDaJX^uS?CjFXnZD`0fiN4x<+L8k+56yN#&sx+WY+;QyO)5B
{j+`PNog0piG6ukhj%d%H@Ya^`gME*Tp_nn9)R^{Mu+xyAt2OH9IuTOxgX4u%05$OaXdGoa{#?$*b=_sY<ZruDlLcay@uAs80=S*T>6h+|Kt
Ua~3Bd7cNKf1<+=dq|BbBR?pJrE~f0d<Hasd#TKZJb_qP1sF_Sl17^zZ5<@3AD$X=$i?`ztGn;l=5xH7Et8e5i4q~@s@vSFdoV<yB-0_fUn`
czWz87TMl2o>Zgm9X}snuXV065QAF3QaR|0Rq*T{ZMwBUX7vU$Gu^zV<2^v9=pmfbE3)Z2%0j`Ll;ogGYufVW3B9f2hsdlJi(e^D^BIk2+0_
FBfWH6y0mI5*wWaCzXV`y3f8ecKgjy66ra@zw(k$jpl(lVr4H>H!2WAx@D8>7(Cn8r>gKwv((qeko9$VOWmRip(s`6i)48)Hsi)(_h%j3oyg
oSamBZ;rifMh^pQUwy-BA)?>Er0QN>hvCc#UhL;?Yoh3$T}<yCdenSk(3%WSdGu8_5KXb%o)fsuCSOGhBN(b4N)Cr5eKkO(}8SXd<c51Oe6I
naDsQ9ZL*S@Nq^5_CLnS#H^M1x>{2MG5J}aRhHAJ;_QaE@tkov?YW+6^Op)2?&7T1*SB~3GFgUzM-KbyZDzYeOVdmaB=*Y<ys0NM1FN=@T|v
8vv^`?pCpO*(3h47^kN3V_o5aLukZi@uTpx13*zG4j^Ue}Xuwyw-~fKGl~k$?;oirpdH6YDRZ0umNV+TR@U6fo+9~%~WtOmDv`^puQj{s08I
{*J=I3~fNr5?u6`t4F#a?^U4vr3zl29_}H&io92gQnNdL^0Y2&MH&yL;&;#HSpO3KFz3ipP%C1E!yiTeh#zmw1E)T^{Vj)*}@{5n`T$ShmFy
@yA2ve1@1_ofC&hIr)-o=wuHg!)A?B!)w8TCBescRausRwJP(hcJ&m0Y=LmIsDp`jtH*kMK~R<mBl>eXmetUb4^8MA@9tx1>`rao`4R*yr}&
+FDkVKe1S>wp?T4~@@6IO?%V>X)(FjkBFeRdet-VW^2Ob0rg^9fV!A<Qc<GTzR!JWO532NZpOJelmgS9AT$K8R5Ju6cJ-wrC?cf>f4aZ1MxZ
flyS@Z=Z8bW+e>AyY`8cN`5{S!NcV;JDq!l8Mios!UaIjcM*op$cP5OVD$Lt|FkT(&g$(JoiI#C<uQ+>Vs6$F4oKZQF;&-YBkqexO*T_z+Cr
ZVEK7AM)&X1Mhn@$N*zUHkbu9^qR|A|4>`vleA-#pghvqW|6qwevq5&fqiWFEA}_n;w?Iv1aPLUrx@>(^;;6WE(007=b=&&Y>xx;9!aA-ABT
3D@Ib}@x%7_3klP++fcF*vE*!CVUo0qHfoCyE|VdJ}=5)IjH{8j7Ji$xO;AAjZ19o;U_h@1#_hK?uw%Qn6O-+|{eOZlkK=bD|Z;*zo7ptnvp
dw1$SVm?Cx)p&;|+HjZd!agj!E0iSk2ge@BjVJ79NEzwM$$|zBuI?)R2On_kJFfJ{DIH09>xs7{*2Onw2$*2}m^OFp{KJ&)YPi1Bk)lW15xJ
ZCY#HCs`%}FDc<{0g)-)GjK(56hX5FcI1$cinY#nwx?l(^fg}Y3Dew8q@nyVMR8ok51`ZzE&+EMxtowtf$?*o0*0*>WK3Dh0@e81$2rP~;aM
vLn1^dD`+40#!XZELt9LB03h9%O1+CMiOf72QWAAa<Yn27R312VbLX0x{<@=Y8rBotxmlIHCrW*qFt|nG~fN>=GJcqG-~U8+i^<;a%B<TY`l
sq0X&-l)YS6?>+IqA?vCQ&RN0&`YmBA+<u{%iRr;e`2U0{bH5<&`EG0?KPmI%W5>_jFyp1xT?~x3xGn5%nZ>Y@wzXInnXFV01#ZeqBJaoN>l
Uc<dvx#fN%+D6WJB#XwJQn9wXD}@lp-0X+oB<c=XC?>(gP~Wq7Tn1BsG9z$ZNf|zyN(72V!*&SBUl^5J*3$pSP8R?U#<_9A^~%;dRo!dZ-}8
4??XRbN1clvq&wqw98z6O&^<jcfQQ9&VyzSJE)`*`%s`>P(?GZsMw6DGTLU*pt!22xVVuiS!5i(jcMi|>~*d+;P36|iYAI&&3+}}d&#~(Et5
D15l)K+yea27IG=S@OqlNDvTwb7c|W5wY*h-{C%}QX;|VyVrVIa%)$2suMi66&?Xr#NYA&wH>QycUK%mHly5Ky($Jxm=`d}N6^N`0nX`9}6T
Q;k)Lkeyo#jKA2a^C5$BRHcgdqFpqR^iqY0ec&9B13mDSF9}In_<XzDVa=AA~tL{gx5)S;OZ{wCzH#<d-Ke9nyPr-puvjTE)8Ii7Vm;Av-xR
#WyWMLj=`JsPO$V~;2yt#+^{Ztipnm-JzGVE$DDt6EQX%1^IH$1w7J$*K_Us9p-efVx?K}Bp(OMq{1MNwexh(2%BzEw&HopAiaVhKFF?c`4_
>|y@;J_1XN`RaB((HP&8nN3*^saGP43%R9Lt5MAf`2oLm+5+k)*KDlxirqWWnGj%D~<_Z@O&%OB!`%2Wfcg_>cA$CbFMS`SWwsjKvzKo_UZ#
U=Nqzja0;v0ne;IwgqJZN(!GOGRVSnR0LHP;tf5;U^w3S_))8ehIX0b&KF-VqLX+Ep;IjZ%=jtNk6>-d4umQR=x96IB?Fx?a1vr~(p`UCjCk
<eR~Q4|$H^rH3mI{CLmO5(bf!GRc{qD0kZ5sCf0UCocSZA?jPq?4MYvW?Z=zs72$&?VFFOrzaxlPyCIaU9n%ViY@9^G4bLd`Un|L-fGbS|ss
HtB83f6r-txy*lcw|vDIyAsD_9<oixs3(5NWFNONRr`x-C|bKsF7gVB1pJGfSdg)UA*u9zH~1dq?}uvgkNdEGldjmmo@%sfPPZF?ven(ESD^
c7ajsjc9DvuS1JHNGyHcL7%59~)*MeT1;xc>PkoJZ@JNh|)eu7^xG?u}>^*+-n6c8GrlV$8-wF)fUIuGV)JN`~gAHLi4pi}$QBUcOXDw?~;Z
D|K+NQ11zm2p*WWY4k3NJ5m2G<;gU7|u#6zkMD$_RdBy~|kf^$##zM_yJzYa*(^HDMiWa?BzozBvVXrQoFWz#8>xwLIw?KddfY1+ZT@I`Fd;
O!Y_*QFiD91LjQj?B1n&UuX4|0(WMU9N8KyMzc>Zm?Y#TM#1Vo+EweB9gNqOubVo4{%RR14-aE7_kF{RbJx%VSp4vb?rl}o10lh`h1A?tU8N
MRJjPH;B#)(AN$DfTgqr2$L~D4U$9%o+=o!){8qurxyhDm@ubd!%KVDnqh9wppTvat~aK83<#+1LGK9sP_b1ePmt=Z?_ga>pqvZ3ND9v)d2R
6b4u$jaC^Mtd&Ba(1dX6uJ+cVYl5<sQ8yWeVs()`QbzGe5ll@H?ketDUrz4tH+S<rQQJ$Stxg1Q5XGZVLz&UwT5BT$yRN$3F~sI<iEH|AcSa
?hm`|U?e{CQ1z$_6$T!}(++<&}^(knTlpqB8XUAg`Mp;3w4IW(EINZA@=H*Si05c~VEm8fzMGEvh^b9{b#zk&8iCLvs|3`5~?S?V5Y->jGiD
yT1S^#iPmDP-nP{6Q+-@g)8ogNVGaS7`@M<#HNhJRde@6$S_6zkuWAF_EZS-=mTVbx0amHj}B&xl}$RT;q#1zh%+tyw7*d~*T&9b!>?iEV&i
WXfJdq1mA0DZ+oRPJww6P8;MH1{|}SXM?4a5~uyQS_yr`I@sqbQ0^ZD->=R^W6Kvf5FT}C*E-UDZ<gY$0BjL$(bzTprUlzPg8Se6LT-!wG@)
zH)jyvqg+9D1h)X)2bR}^fN(3;{(a7k6RI#}?h>h5;vkH%8I(La>6HU$IAjX#sf6!Gap){z<DeyWL1&0bp@G!=AZXc*%^0a88#ac5zWl{Tg9
O!|-!44*5G`eMX&LJNuq(gpD{JkO~!!=IaiJ)_lr~UzYim=cA<t@>$K={>0*r--@A?Z&qi*yj4_rfJKlFiqTgxAqHtx<BoNdrKXRXeF76D``
u<^TLZ6F1_a@|wCRnoDHa7I#8{GCo<k>&lTY=}cB8X4-a6mQ_AiYL)>ME%!a)^+Zto>xQ^w9>G8P(i+gWihr}=29^F@j#NM%(_(?~KPoMN9u
iJA9{o`O;<)EgUV#-eU-ImV4gLmuNJ$R`8Jtg}y|WrOOWMTfK{g0iG+fhl@i)0rx{3+_UGi73^`rM?%abYC`vDgfY8M6+1a{BHIL90$1IpDP
XMx>!i#Qr{uMo!A!6G{#rNhh%BsJqsvq+kT|K)s%?S|d#a}&TLIoDIZPKH$$R!c@kX1cY*r}S)5?n>PK*I#~rdB#An88yuPzdjDyq6R;*&sH
TAdVE||odadp?9sXR4hh}UjJ*%-E>}X-1Y{mT*QgJA%p;T%DJ7AhRifM?k#F<ANn0pn3(Ls~dnGPY1Pa0L+Zd@`Tj}yMEWag}scoT?8Ab<Vr
5S^JGO_3hR2TOZT9V!_ji=<o)K!Bk9iK&2y1{5oTJKh1=Aivu?Ub8nzd(wd+1zCeBAb}=Li^C7Z&b)P2yUglOUL=_V%IiZlyPFAw@0?>V8VG
6hI@{a&T&b2;!3U^ji(LTfy3f@&a!H^tkq&;GP4;~mic^km%aq~>i0gfe?AkZ(Jpufb5l!an14Iu5IsZS8SCWuL}fz34M=8UjS_sT?8IW55Q
X2yeVBM5s~zdyFLtmgZb$VwjCiFUCAGTL?%o@Tz$^-%T0gmlI-zSba%47n`(|aW_WNdYF;owjB4SOMlP9Tjtks_c4Kx<2U<c#0AL8iaGFJY7
K0gP0{E@88(YD%m%DgrCUDg2`1lbHKkas0y!kvlZg^DIGpNu0{H(~PfxfxU<QHY42iA$rIvEEPZx44iSAo1uA>TPHRB|GLkBE_n*H=L=Ac#M
C~S*I##uilZNP0fYDGBLetCNhgc-KKLQ1X0H}VW$pfK}{*;($(>vj^eZ9FZOP|z0bhZv+F9snY5ccHaY`FfB7atH}WXs)t>uo0-pv1*5+WWt
a>nPQFqI@hph$iS<zT>&wbF8`l1H;Eta6SmuHMyp^bL1Z>IZ1v%8eG<PC|>ZOTeJwASSD1xdRolONkSH2r7;oQ-u6rpU6pO=OvlsWyB5Ej&M
1Kt<{S&w{;5%MX^LJ=!dYb}A>0hez3l89nVPFyKB7k6;H0P5;Nla0}j2K0=i*!Kh7X_MDaH0>w$8gyy%nJNNoE^yx&Ldk9EPeB4ZY&N>8uQ1
*KI6)mL^+lNpeIly*)|4g(%kzfY6T6DNAdg(+a;`VYeH`*8XNCtPH-S}mfmJ(O;6wt-o93LwFoG-Y~M#duFXVh0~ke_dR*%4S7p)gk`hF%>L
2Y0J<+)pPuoeWCOi)N!fO1qL&2EcSZ)nSo9RPgwfB7o&zqBxW|9N*=QtM}<b1M^-<xd_pMIjWRnf!_<EB+`<07^3R4Kz|d#CNeGP4=(kW>`=
OQ_#uqh7DU<1kP0n}1RtHcLVMwHvyl&U3WA9~H`&bor%J6UMq=orO!PM{HXJJqKx6*kv+PCDf((>Gw;R#vZ|7n{!+a0sTm!AOP;|>Ory0K(0
{@9)6+7O;DsQ#Ak<GEyK-@v$*$2!|NJ^hmje=p_upOVh#vD4vT`K&{!h>Mh+Gw-`>$=$?Z=*h^I0Dt5uh@O&>gN8`WM<i1AznIuh!1r|WL84
(oBG$Q;{yTOh=O?F!pw95&?R7n5c!ULq-2=OeVij_{c22)M`z6T{<}0D2o)ayyf&DB>R;AUYV*mh14>vQEJk!Lckw~^7%~BcI$FbcPf33r<z
)?>xx0-og8X*8&`V-?>2GQj?!r7dqec$uz>Z$HAue+}Y5O7sy-}4h2g)v-U%RHNV_RUWRI?HNZjruBfunB$?DobJeCd<pbGPHQ^-?N3cmCn=
mIXbl$UT5fjJ-Y|TrfemZH;SmPg6D`Db`+P{UQDFg+OH^Xqwo1!z#;bg8{(#my_szgP*a#lO(~<lY?Tb*79r42mmb1*So?(YE}*zs=~_L<>>
lkYgN;R<aGT`4b%c|8anSPd}Sqs0pn;<*RetGtm7!KwMbR^7O<C~fE{NilPHJ$Jw~gbx%g{Sd{Wnmg?w!pJnXX<3zAjHB<c($viLtO7e@rVM
$;BsCw|LhPQmuvSaC->P7-O>guW!13*VP}Q5JyLS{n{fjNCN>on|6!c6Y43(WwJ;BTS-n5_Jih4w(@?MRVaY(efG5A*Ze2<i)$`r+|uZ!FyE
)bo!tt&37Z#sNT*3$tMj_#K3MTX>|8w>hq?>ik;_^xl|~8f9CWvY!#426kO~yp*1Whvvk88C^AK{8#k(p`n&6}ox)F>7(7}U0l-N%w7GzNh^
Ra)-YCQ`6&Edfw|d>|FuFMfK6*PE^5zZj*uxD6R%?s*0gMpRd{nQZOxQ&CgnB3zg?3FnJQ>2&L*|_(d@kX>X;{!^y}ZEilMoJ2XQsnUs^xEF
K{c~J%L+63&T~Q~9NlUPRC@q10WKV~d|WMJN3c3rAmnrk=bEZ)u?)}8$x9O`kyKh#gBwvW@n<mN8PaTctmpr`v5vOh!rjESnPNNK)~?%R=`8
4$J1ttLmz?={mE=n~Pv7|=03HlZta6nHve^j0lB<WHH_%l!-}|*1emC19YYzCM@^*%Qq)um!@J`?UwEJkraJXp(+h$-adQ9UtCf?KHr)*r%8
ZHfd7t1b4Z~c5BjnRb(Pqw_n01d0|y7aaFcSm_JNMMZVocex`m9J&H<3)-T)zraVDL(vo3pkLUVpP4X?BaGsnpkDK8#+;&VCTH7wN%5psT$D
Ki*J<a#o`>XKC+pyzzX!xI}7^YC3R=7H~##iQG|-QDjJafKd$Vuh?qmugDzzNWJLcHeyC#i00Hok2({TBMU-`xvBYQl0ssI200dcD
"""


def run():
    high = upper_bound()
    shape_table()
    wide_solid()
    rotation_table()
    central_sections()
    section_lifts()
    print("Height and diameter",diameter_nine(),flush=True)
    verify11()
    verify12()
    verify_cut12()
    verify8()
    checkdual()
    remaining = verify_paths12()
    if len(remaining) != 514:
        raise ArithmeticError("residual tree count")
    radius_test(remaining)
    print(json.dumps({"interval":["13",str(high)]}))


if __name__ == "__main__":
    run()
