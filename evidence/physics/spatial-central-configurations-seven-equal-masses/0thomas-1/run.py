"""Seven equal masses. Checker for a finite cover of the two shape charts.

The proof data are included at the end of the file. The decoder uses only
the indexed, fixed-depth maps specified by those data. Its outputs are
proposals. All geometric decisions are checked separately, including every
vertex or control. See README.md for the proof and numerical error bounds.
"""

import base64
import io
import itertools
import lzma
import os
import struct
from collections import Counter
from fractions import Fraction, Fraction as F
from functools import reduce
from itertools import product, combinations
from math import gcd, isqrt
from time import perf_counter

if not __debug__:
	raise RuntimeError("Run without -O. The checks use assertions.")
for name in ["OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"]:
	os.environ[name] = "1"
# Use the same numerical kernels for decoding the data on x86-64 AVX2/FMA
# machines. The proof tests use error bounds independent of this choice.
os.environ["OPENBLAS_CORETYPE"] = "Haswell"
import numpy as np  # noqa: E402

assert np.dtype(int).itemsize >= 8 and np.dtype(float).itemsize == 8
assert np.finfo(float).eps == 2.0**-52

# 1. Exact a priori estimates and the matching identity.
def matches(t=tuple(range(7))):
	if len(t) == 1:
		yield t
		return
	if not t:
		yield ()
		return
	for i in range(1, len(t)):
		for s in matches(t[1:i] + t[i + 1 :]):
			yield (t[0], t[i]) + s
	if len(t) % 2:
		for s in matches(t[1:]):
			yield s + (t[0],)

def minor(a, u, v):
	return sum(
		a[u[0]][v[j]]
		* (
			a[u[1]][v[(j + 1) % 3]]*a[u[2]][v[(j + 2) % 3]]
			- a[u[1]][v[(j + 2) % 3]]*a[u[2]][v[(j + 1) % 3]]
		)
		for j in range(3)
	)

def prechecks():
	y = [F(j, 10**6) for j in [-2254546, -1412919, -686944, 0, 686944, 1412919, 2254546]]
	for k in range(1, 7):
		assert sum(y[k:]) > sum(1/(u - v) ** 2 for u in y[k:] for v in y[:k])
	d = F(6048, 10000)
	assert (5/d**2 - d)/3 > sum(y[4:])
	assert d**3 > 7*F(315, 1000) ** 3 and (2*y[-1]) ** 3 < 7*F(236, 100) ** 3
	assert sum(z*z for z in y) ** 3 < 49*F(413, 100) ** 3
	assert F(413, 100)*F(24, 1000) < F(315, 1000) ** 2
	# Cauchy-Binet coefficients of the 105 determinants.
	cols = list(combinations(range(6), 3))
	D = []
	for p in matches():
		a = [[int(p[2*i] == j) - int(p[2*i + 1] == j) for j in range(6)] for i in range(3)]
		D.append([minor(a, (0, 1, 2), v) for v in cols])
	assert len(D) == 105
	j = [[7*int(x == y) - 1 for x in range(6)] for y in range(6)]
	for i, u in enumerate(cols):
		for k, v in enumerate(cols):
			assert 343*sum(r[i]*r[k] for r in D) == 42*minor(j, u, v)

# 2. Twenty disjoint contractions. Each input seed is divided by 10^40.
B = 10**40

def unpack_roots(raw):
	assert len(raw) == 420*18
	values = [int.from_bytes(raw[i : i + 17], "little")*(-1) ** raw[i + 17] for i in range(0, len(raw), 18)]
	return [values[i : i + 21] for i in range(0, len(values), 21)]


ROOTS = []

def norm2(a):
	return sum(int(x) ** 2 for x in a.flat)

def dotdist(a):
	return np.array([sum(v*v for v in x - y) for x, y in itertools.combinations(a, 2)], dtype=object)

def certify(rr):
	# All decisive tests are over integers. K scaled by B, F/J enclosed
	# respectively in units B^-2 and B^-1.
	X = np.array(rr, dtype=object).reshape(7, 3)
	I = np.eye(3, dtype=object)
	A = np.array([[[0, -z, y], [z, 0, -x], [-y, x, 0]] for x, y, z in X], dtype=object).reshape(21, 3)
	F = 7*X*B
	J = np.zeros((24, 24), dtype=object)
	J[:21, :21] = 7*B*np.eye(21, dtype=object)
	J[:21, 21:] = A
	J[21:, :21] = A.T
	for i, j in itertools.combinations(range(7), 2):
		v = X[i] - X[j]
		d = v@v
		assert (46*B) ** 2 < d*10000 < (2*B) ** 2*10000
		w = isqrt(B**8 // d**3)
		F[i] -= w*v
		F[j] += w*v
		M = -I*w + 3*w*np.outer(v, v) // d
		for a, b, sign in ((i, i, 1), (i, j, -1), (j, i, -1), (j, j, 1)):
			J[3*a : 3*a + 3, 3*b : 3*b + 3] += sign*M
	# Every error from replacing inverse cubes by w/B is < 1/B.
	# Per pair the derivative matrix error has operator norm < 5/B.
	# Each edge incidence matrix has norm sqrt(2).
	# F error in Euclidean norm <= 21 sqrt(2)*2/B.
	assert norm2(F) < (400*B) ** 2
	K = np.vectorize(lambda x: round(x*B), otypes=[object])(np.linalg.inv(J.astype(float)/B))
	assert norm2(K) < (20*B) ** 2
	assert norm2(B**2*np.eye(24, dtype=object) - K@J)*10**12 < B**4
	# Smallest singular values of X (after centering) and A exceed 1/2.
	for T, m in ((A, B), (7*X - X.sum(axis=0), 7*B)):
		C = 4*T.T@T - I*m*m
		assert C[0, 0] > 0 and C[0, 0]*C[1, 1] > C[0, 1] ** 2
		assert (
			sum(
				C[0, k]*(C[1, (k + 1) % 3]*C[2, (k + 2) % 3] - C[1, (k + 2) % 3]*C[2, (k + 1) % 3])
				for k in range(3)
			)
			> 0
		)
	return sum(dotdist(X))

def verify_local():
	s = [certify(rr) for rr in ROOTS]
	# The sum of squared distances is 7 times the centered inertia.
	assert len(s) == 20 and all(x*100000 + B*B < y*100000 for x, y in zip(s, s[1:]))
	return s

# 3. Local separating faces. Entries of the chart bases use denominator 21.
REPS = [
	(int(w[:2]), int(w[2]), tuple(map(int, w[3:])))
	for w in """
0013142065 0114102356 0213041652 0300321564 0405061423 0510312456
0610215463 0710415263 0710415623 0710451263 0710451623 0714015263
0714015623 0714051263 0714051623 0815402631 0914051236 0914023516
1004016325 1100135462 1100135642 1100153462 1100153642 1101035462
1101035642 1101053462 1101053642 1201034625 1303512460 1411523064
1512645013 1610251346 1705243016 1705243106 1800314562 1900216345
""".split()
]

WIDTHS = [
	1,
	2,
	3,
	12,
	18,
	6,
	3,
	7,
	7,
	7,
	7,
	7,
	7,
	7,
	7,
	8,
	7,
	7,
	21,
	20,
	20,
	20,
	20,
	20,
	20,
	20,
	20,
	9,
	20,
	6,
	1,
	1,
	8,
	8,
	19,
	7,
]

T = 10**26
pairs = list(itertools.combinations(range(7), 2))

# Raw chart matrices as integers, with denominator 21.
def bases():
	I = np.eye(3, dtype=int)
	P = np.vstack([(I[:, None, :]*np.array([1, -1])[None, :, None]).reshape(6, 3), [0, 0, 0]])
	R = np.vstack([np.repeat(I, 2, axis=0), [0, 0, 0]])*7 - 2
	D = np.zeros((9, 3, 3), dtype=int)
	for i in range(3):
		j, k = (i + 1) % 3, (i + 2) % 3
		D[i, i, i] = 7
		D[i + 3, i, i] = 12
		D[i + 3, i, j] = D[i + 3, i, k] = -9
		D[i + 6, i, j] = 21
		D[i + 6, i, k] = -21
	U = np.concatenate([R[None]*3, P@D])
	V = np.concatenate([21*P[None], -((R@(I + 2)) // 7)@D.swapaxes(1, 2)])
	return U, V


UV = bases()

def coeff(flip):
	U, V = UV[flip], UV[1 - flip]
	# The first six rows of Y,Z are variables. Use minus their sum for row 6.
	W = np.vstack([np.eye(6, dtype=int), -np.ones((1, 6), dtype=int)])
	Y = W@np.eye(18, dtype=int).reshape(18, 6, 3)
	i, j = np.array(pairs).T
	V = V[:, None]
	U = U[:, None]
	a = -np.sum(V[:, :, i]*Y[:, j] + V[:, :, j]*Y[:, i], axis=-1)
	b = np.sum((U[:, :, i] - U[:, :, j])*(Y[:, i] - Y[:, j]), axis=-1)
	return a.swapaxes(1, 2).astype(object), b.swapaxes(1, 2).astype(object)


AB = tuple(coeff(f) for f in (0, 1))

def adj(m):
	# Each column of the adjugate is a cross product of two rows.
	return np.array(
		[
			[
				m[(i + 1) % 3, (j + 1) % 3]*m[(i + 2) % 3, (j + 2) % 3]
				- m[(i + 1) % 3, (j + 2) % 3]*m[(i + 2) % 3, (j + 1) % 3]
				for i in range(3)
			]
			for j in range(3)
		],
		dtype=object,
	)

def inf(a):
	return abs(a).sum(axis=-1).max()

def root_data(k, f, p):
	assert sorted(p) == list(range(7))
	q = np.array(ROOTS[k], dtype=object).reshape(7, 3)[list(p)]
	A = q[:6:2] - q[1:6:2]
	L = q[:6:2] + q[1:6:2]
	C, D = (-L, A) if f else (A, L - 2*q[6])
	J = adj(D)
	d = (J@D)[0, 0]
	assert d != 0 and (J@D == d*np.eye(3, dtype=object)).all()
	assert inf(J)*B < 20*abs(d) and inf(C) < 10*B
	s = (C@J)*T // d
	if f:
		s = s.T
	z = np.diag(s) + 2*s.sum(-1)
	diag = np.diag(s)
	u = (3*diag - s.sum(-1)) // 2 - z // 3
	v = (s[[0, 1, 2], [1, 2, 0]] - s[[0, 1, 2], [2, 0, 1]]) // 2
	t = np.r_[z, u, v]
	assert abs(t).max() < 2*T
	dd = dotdist(q)
	x = dd*T // B**2
	w = np.array([isqrt(T*T*B**6 // j**3) - T for j in dd], dtype=object)
	h = np.array([isqrt(9*T*T*B**10 // (4*j**5)) for j in dd], dtype=object)
	assert x.min() > T // 5 and x.max() < 4*T and h.max() < 90*T
	return t, x, w, h

def tof(z, d=T):
	return np.asarray(z, dtype=float)/float(d)

def ints(z):
	return np.vectorize(lambda x: round(float(x)*T), otypes=[object])(z)

def ab0(t, a):
	return (np.r_[T, t]@a.reshape(10, -1)).reshape(21, 18)

def propose(f, t, x, w, h):
	a, b = AB[f]
	c = tof(ab0(t, a), 21*T)
	d = tof(ab0(t, b), 21*T)
	xf, wf, hf = map(tof, (x, w, h))
	G = np.column_stack([xf@tof(a[1:], 21), wf@tof(b[1:], 21)])
	j = np.block([[c, -hf[:, None]*d], [G]])
	ji = np.linalg.pinv(j)
	# The base point has zero chart gradient.
	p0 = np.r_[np.linalg.lstsq(c, wf, rcond=None)[0], np.linalg.lstsq(d, xf, rcond=None)[0]]
	p0 -= ji[:, 21:]@(G@p0)
	direc = ji[:, 21:].T
	direc = np.vstack([direc, -direc])
	db = direc[:, 18:]@d.T
	H = 2.36**2
	W = 2.36 ** (-3) - 1
	admiss = np.minimum(0.79*xf, (H - xf)*(wf - W)/((W - wf) + (H - xf)*hf))
	alpha = 0.77/np.max((-db)/admiss, axis=1)
	return p0 + alpha[:, None]*direc

def corrected(f, t, x, w, h):
	a, b = AB[f]
	A = ab0(t, a)
	D = ab0(t, b)
	# Impose a - h b = w - h x, all rounded inputs real multiples of 1/T.
	M = np.column_stack([A*T, -h[:, None]*D])
	v = 21*(w*T - h*x)
	R = ints(np.linalg.pinv(tof(M, 21*T*T)))
	assert inf(R) < 150*T
	assert 10**8*inf(M@R - 21*T**3*np.eye(21, dtype=object)) < 21*T**3
	p = ints(propose(f, t, x, w, h))
	for _ in range(3):
		r = T*v[:, None] - M@p.T
		p += ((R@r) // (21*T**3)).T
	assert abs(p).max() < 50*T
	assert abs(T*v[:, None] - M@p.T).max()*10**21 < 21*T**3
	assert abs(A).max() < 21*20*T and abs(D).max() < 21*20*T
	assert max(abs(a).max(), abs(b).max()) <= 6*21
	return p

def verify_one(record, num):
	k, f, perm = record
	t, x, w, h = root_data(k, f, perm)
	p = corrected(f, t, x, w, h)
	a, b = AB[f]
	A = np.concatenate([ab0(t, a)[None], a[1:]*T])
	D = np.concatenate([ab0(t, b)[None], b[1:]*T])
	a0 = (A@p[:, :18].T).transpose(2, 0, 1)
	b0 = (D@p[:, 18:].T).transpose(2, 0, 1)
	return check_faces(t, x, w, h, num, a0, b0, T)

# 4. The separating inequalities on every face.
def check_faces(t, x, w, h, num, aa, bb, T):
	# aa and bb are linear parameter coefficients, including the term
	# at the center t. Their exact common denominator is 21 T^2.
	den = 21*T**2
	assert max(abs(aa).max(), abs(bb).max()) <= 256*den
	Hx = Fraction(59**2, 25**2)
	W = Fraction(25**3, 59**3) - 1
	for face in bb:
		for xx, ww, hh, b in zip(x, w, h, face[0]):
			X, V, F = Fraction(xx, T), Fraction(ww, T), Fraction(hh, T)
			B = Fraction(b, den)
			gap = (Hx - X)*(V - W) + (B - X)*(W - V + (Hx - X)*F)
			assert 10000*(B - X/5) > 1 and 10000*gap > 1
	r = [1700*num]*3 + [1080*num]*3 + [700*num]*3
	assert min(r) > 0 and max(r) <= 100000
	radii = np.array(r, dtype=object)
	bits = 2*((np.arange(512)[:, None] >> np.arange(9)) & 1) - 1
	# Every corner on each of the 18 faces.
	offset = np.array([bits[bits[:, j % 9] == (1 if j < 9 else -1)] for j in range(18)], dtype=object)*radii

	# The signs and widths are exact at this point. Use a single outward
	# allowance for the vertex arguments and the analytical correction.
	shift = offset.astype(float)*1.0e-6

	def coeff(u):
		z = u.astype(float)/float(den)
		return z[:, None, 0] + shift@z[:, 1:]

	c = 1.0 + coeff(aa)
	b = coeff(bb)
	assert max(np.abs(c).max(), np.abs(b).max()) <= 255.0
	lo = rigorous_low(c, b).sum(2)
	assert lo.shape == (18, 256)
	return float(lo.min()) - 3.0e-8, t, radii

# 5. Exact domain polynomials. Matrix maps for the 21 edges.
Q = 2**22
D = 10584

def det(c):
	a, b, d = c
	return sum(a[i]*(b[(i + 1) % 3]*d[(i + 2) % 3] - b[(i + 2) % 3]*d[(i + 1) % 3]) for i in range(3))

def allpoly(bases):
	# Index i selects one of 1, z, u, v for each pair, in base 4.
	out = []
	for base in bases:
		for p in matches():
			# Form the numerator of all the half-difference determinants.
			# Finite differences are exact because of separate affinity by row.
			pieces = []
			for g in base.tolist():
				pieces.append([[a - b for a, b in zip(g[p[i]], g[p[i + 1]])] for i in (0, 2, 4)])
			values = []
			for j in range(64):
				mon = [(j >> (2*k)) & 3 for k in range(3)]
				ix = [0] + [1 + k + 3*(t - 1) for k, t in enumerate(mon) if t]
				v = det([[sum(pieces[h][k][l] for h in ix) for l in range(3)] for k in range(3)])
				assert v*D % 42**3 == 0
				values.append(v*D // 42**3)
			for s in (1, 4, 16):
				for i in range(64):
					values[i] -= int(bool(i & (3*s)))*values[i & ~(3*s)]
			assert max(map(abs, values)) <= 8*D
			out.append(values)
	assert len(out) == 210 and out[105] == [D] + [0]*63
	return out


M = 2*Q
DD = D*M**3
D7 = isqrt(DD**2 // 7) + 1
# Reorder the 512 vertices in groups of three bits belonging to a row.
SIGNS = np.array(list(itertools.product([-1, 1], repeat=3)), dtype=np.int64)
SS = np.stack([SIGNS[j] for j in np.array(list(itertools.product(range(8), repeat=3))).T], axis=-1).reshape(
	512, 9
)
EDGES = np.array(list(itertools.combinations(range(7), 2)))
I, J = EDGES.T
# coefficients of c - 1 and b in the first six rows of Y,Z
L = np.vstack([np.eye(6, dtype=np.int64), -np.ones((1, 6), dtype=np.int64)])

# 6. The second set of coordinates and outward box reductions.
def diag(UV):
	co = np.array(UV)
	a = co[:, 1:4].copy()
	b = co[:, 4:7].copy()
	c = co[:, 7:10].copy()
	assert not np.any(b % 3) and not np.any((b + c) % 2)
	co[:, 1:4] = a - b // 3
	co[:, 4:7] = (b + c) // 2
	co[:, 7:10] = (b - c) // 2
	return co

def collapse(l, h):
	a = l.copy()
	b = h.copy()
	for i in range(3):
		j = i + 3
		k = i + 6
		a[j] = (3*(l[j] + l[k]) - 2*h[i]) // 6
		b[j] = -((2*l[i] - 3*(h[j] + h[k])) // 6)
		a[k] = (l[j] - h[k]) // 2
		b[k] = -((l[k] - h[j]) // 2)
	return a, b

def contract(l, u, Q=2**22):
	u[1] = min(u[0], u[1])
	u[2] = min(u[1], u[2])
	l[1] = max(l[2], l[1])
	l[0] = max(l[0], l[1])
	if not all(a <= b for a, b in zip(l, u)):
		return False
	r = 14168*Q
	for _ in range(2):
		for i in range(3):
			for j, k, h in [(3 + i, 6 + i, 6 + (i + 2) % 3), (6 + i, 3 + i, 3 + (i + 1) % 3)]:
				w = 2*Q - max(0, l[h], -u[h])
				l[j] = max(l[j], -w, (l[i] - 3*Q) // 2)
				u[j] = min(u[j], w, -((-u[i] - 3*Q) // 2))
				l[i] = max(l[i], 2*l[j] - 3*Q)
				u[i] = min(u[i], 2*u[j] + 3*Q)
				l[j] = max(l[j], (6000*l[k] + 3000*l[i] - r) // 8000)
				u[j] = min(u[j], -((-6000*u[k] - 3000*u[i] - r) // 8000))
				l[k] = max(l[k], (8000*l[j] - 3000*u[i] - r) // 6000)
				u[k] = min(u[k], -((-8000*u[j] + 3000*l[i] - r) // 6000))
				l[i] = max(l[i], (8000*l[j] - 6000*u[k] - r) // 3000)
				u[i] = min(u[i], -((-8000*u[j] + 6000*l[k] - r) // 3000))
				if l[j] > u[j] or l[k] > u[k] or l[i] > u[i]:
					return False
	return True

def terms(k, co):
	v = np.zeros(64)
	if k >= 420:
		i = k - 420
		v[4**i] = -1
		v[4 ** (i + 1)] = 1
	else:
		v = co[k % 210]*(1.0 if k < 210 else -1.0)/D
		v[0] -= float(D7/DD) if k % 210 < 105 else 1.0
	return v

# Variables in this file are used by the assembled checker.
CHARTS = np.stack([UV, diag(UV)])
FULL_OPS = []
CODES = []
for ib, basis in enumerate(CHARTS):
	va = basis[1 - ib][:, I]
	vb = basis[1 - ib][:, J]
	a = -(np.einsum("ned,ek->nekd", va, L[J]) + np.einsum("ned,ek->nekd", vb, L[I]))
	b = np.einsum("ned,ek->nekd", basis[ib][:, I] - basis[ib][:, J], L[I] - L[J])
	FULL_OPS.append(np.stack([a.reshape(210, 18), b.reshape(210, 18)]))
	rows = np.zeros((2, 9, 3), dtype=int)
	for r in range(2):
		for i, arr in enumerate(basis[r, 1:]):
			v = arr[np.argmax(np.abs(arr).max(axis=1))]
			v = v // reduce(gcd, v.tolist())
			assert (np.cross(arr, v[None]) == 0).all() and np.max(np.abs(v)) <= 7
			rows[r, i] = v
	CODES.append({"kern": rows})
FULL_OPS = np.stack(FULL_OPS)
assert np.max(np.abs(FULL_OPS).sum(axis=-1)) < 512
assert np.max(np.abs(CHARTS)) <= 21
POLYS = [np.array(allpoly(basis), dtype=object) for basis in CHARTS]
POWERS = np.array([2.5 ** sum(bool((i >> j) & 3) for j in (0, 2, 4)) for i in range(64)])
CHART_TERMS = [np.array([terms(k, poly.astype(float)) for k in range(422)]) for poly in POLYS]
for coefficient_array in CHART_TERMS:
	assert np.max(np.abs(coefficient_array)@POWERS) < 80.0

def simple(l, h):
	h[1] = min(h[0], h[1])
	h[2] = min(h[1], h[2])
	l[1] = max(l[1], l[2])
	l[0] = max(l[0], l[1])
	for i in range(3):
		q = max(0, 3*l[3 + i] + l[i], -3*h[3 + i] - h[i])
		r = max(0, l[6 + i], -h[6 + i])
		h[3 + i] = min(h[3 + i], 2*Q - r - l[i] // 3)
		l[3 + i] = max(l[3 + i], -2*Q + r - (h[i] + 2) // 3)
		h[6 + i] = min(h[6 + i], 2*Q - q // 3)
		l[6 + i] = max(l[6 + i], q // 3 - 2*Q)
	return all(a <= b for a, b in zip(l, h))

def restrict(l, h):
	if not simple(l, h):
		return False
	for _ in range(2):
		for i in range(3):
			j = i + 3
			k = i + 6
			for a, b, d, r in [(6, 1, 6, 9*Q), (750, 875, 5250, 5313*Q)]:
				w = max(0, l[k], -h[k])
				t = max(0, a*l[j] - b*h[i], b*l[i] - a*h[j])
				R = r - d*w
				l[j] = max(l[j], (b*l[i] - R) // a)
				h[j] = min(h[j], -((-b*h[i] - R) // a))
				l[k] = max(l[k], (t - r) // d)
				h[k] = min(h[k], -((t - r) // d))
				l[i] = max(l[i], (a*l[j] - R) // b)
				h[i] = min(h[i], -((-a*h[j] - R) // b))
				if l[i] > h[i] or l[j] > h[j] or l[k] > h[k]:
					return False
			for s in (-1, 1):
				u = (i + 1 + (s == 1)) % 3
				v = u + 3
				y = u + 6
				low, high = (l[y], h[y]) if s > 0 else (-h[y], -l[y])
				w = max(0, l[u] + 3*(l[v] - high), -h[u] + 3*(low - h[v]))
				r = 6*Q - w
				low, high = (l[k], h[k]) if s > 0 else (-h[k], -l[k])
				X = (-r - h[i]) // 3
				Y = -((l[i] - r) // 3)
				l[j] = max(l[j], X - high)
				h[j] = min(h[j], Y - low)
				lo, hi = X - h[j], Y - l[j]
				l[k] = max(l[k], lo if s > 0 else -hi)
				h[k] = min(h[k], hi if s > 0 else -lo)
				if l[j] > h[j] or l[k] > h[k]:
					return False
	return True

def trim(l, h, coef, k, op):
	# Three exact tensor contractions. Each monomial uses at most one
	# variable in any particular group, so this substitution is exact.
	c = coef[k].copy().reshape(4, 4, 4)
	for i in range(3):
		a = np.eye(4, dtype=object)
		a[0, 0] = M
		for j in range(3):
			a[0, j + 1] = h[i + 3*j] + l[i + 3*j]
			a[j + 1, j + 1] = h[i + 3*j] - l[i + 3*j]
		c = (a@c.reshape(16, 4).T).reshape(4, 4, 4)
	p = c.reshape(-1)
	if p[0] < 0:
		p = -p
	rem = (D7 if k < 105 else DD) - p[0] + sum(map(abs, p[1:]))
	if rem < 0:
		return False
	for i in range(9):
		g = p[(1 + i // 3)*4 ** (i % 3)]
		if abs(2*g) > rem:
			w = -(rem*(l[i] - h[i]) // abs(2*g))
			if g > 0:
				h[i] = l[i] + w
			else:
				l[i] = h[i] - w
	return contract(l, h) if op else restrict(l, h)

def rowchecks(poly):
	assert 7*377965**2 > 10**12
	# Sign-average all row orientations except one, preserving absolute bound.
	for i in range(3):
		q = poly[:, [4**i, 2*4**i, 3*4**i]]
		for sign in (-1, 1):
			for z0, u0, v0, r in [(-1, 6, 6*sign, 9), (-875, 750, 5250*sign, 5313)]:
				# Check both signs via abs(constant +/- linear).
				for sigma in (-1, 1):
					good = 0
					for j, row in enumerate(q.tolist()):
						fac = row[2]*v0*sigma
						if not fac:
							continue
						if row[0]*v0 != row[2]*z0 or row[1]*v0 != row[2]*u0:
							continue
						den = 10**6
						rhs = (377965 if j < 105 else den)*D - den*(1 if fac > 0 else -1)*poly[j, 0]
						if rhs*abs(v0) <= abs(row[2])*r*den:
							good += 1
					assert good, (i, z0, u0, v0, sigma)
		basis = np.eye(64, dtype=int)
		for s in (-1, 1):
			j = (i + 1 + (s == 1)) % 3

			def line(k, f):
				return np.array([1, 3, 3*f])@basis[[4**k, 2*4**k, 3*4**k]]

			for sign in (-1, 1):
				g = (line(i, s) + sign*line(j, -s))*D
				rows = poly[105:]*6
				assert ((rows == g).all(-1) | (rows == -g).all(-1)).any()

def close_pair(l, h, f, i, j, k):
	assert i < j < 7 and max(map(abs, k)) <= 5*Q
	t = -(CHARTS[f, 1 - f]@k)
	t[0, i] += 21*Q
	t[0, j] -= 21*Q
	c = np.array(h) + l
	d = np.array(h) - l
	z = np.r_[M, c]@t + SS@(d[:, None]*t[1:])
	# All matrix products so far are exact signed 64-bit integers.
	t = z.astype(object)
	return int(np.max((t*t).sum(axis=1)))*125 < 3*(21*Q*M) ** 2

# 7. Scalar lower bounds for the two global tests.
def small_table(bits=11):
	# Grid on [2^-7, 2^21] with 2^bits subdivisions per binade.
	J = 1 << bits
	scale = 128*J
	off = (1023 - 7)*J
	i = np.arange(off, (1023 + 21)*J + 1, dtype=np.int64)
	x = (i << (52 - bits)).view(np.float64)
	# Choose any positive tangent radii at most sqrt(5).
	u = x - 1/32
	z = np.full_like(x, 5.0)
	l = np.zeros_like(x)
	for _ in range(49):
		a = (l + z)*0.5
		m = (2*u*a*a*np.sqrt(a) + a) < 3
		l = np.where(m, a, l)
		z = np.where(m, z, a)
	R = 1 << 30
	S = 1 << 38
	p = np.minimum(isqrt(5*R**2), np.rint(np.sqrt(z)*R).astype(np.int64))
	values = []
	for i, r in enumerate(p.tolist()):
		assert 0 < r and r*r <= 5*R*R
		j, k = divmod(i, J)
		U = ((J + k) << j) - scale // 32
		assert x[i]*scale == U + scale // 32
		# Exact (downwards) tangent intercept and derivative in units 1/S.
		y = (5*R**2 - 3*r*r)*R*S // (2*r**3)
		g = (2*r**5*U + (r*r - 3*R**2)*R**3*scale)*S // (2*r**5*scale)
		y += min(0, 5*g)
		assert abs(y) < 2**53
		values.append(y)
	y = np.array(values, dtype=float)/S
	a = np.diff(y)/np.diff(x)
	b = y[:-1] - a*x[:-1]
	assert (np.abs(a) <= 5.001).all() and (np.abs(b) < 6500.0).all()
	assert np.abs(a*x[1:]).max() < 9000.0
	return a, b

class Table:
	def __init__(self, n=11):
		self.step = 52 - n
		self.base = (1023 - 7) << n
		self.a, self.d = small_table(n)

def rigorous_low(c, b):
	# Slower direct tangent test when interpolation has too little slack.
	l, h = 0.315, 2.36
	a, d = l*l, h*h
	r = 0.86
	for _ in range(18):
		# Determine a small bracket for the first stationary point.
		if _ == 0:
			lo = np.full_like(c, l)
			hi = np.full_like(c, h)
		r = (lo + hi)*0.5
		v = r*r
		m = (v < 5*b) & ((2*c*v*r + 1)*v < 3*b)
		lo = np.where(m, r, lo)
		hi = np.where(m, hi, r)
	r = (lo + hi)*0.5
	for i in range(3):
		z = r*r
		q = c*r*z
		st = ((1 + 2*q)*z - 3*b)/np.maximum(0.00001, (2 + 10*q)*r)
		r = np.clip(r - st, lo, hi)
	r = np.minimum(r, np.sqrt(np.maximum(0.301**2, 5*b - 1.0e-9)))
	# If the stationary root does not exist in the convex range, take
	# the largest radius in that range just as in the direct test.
	rr = np.minimum(h, np.sqrt(np.maximum(0.301**2, 5*b - 1.0e-9)))
	r = np.where((1 + 2*c*rr**3)*rr**2 < 3*b, rr, r)
	z = r*r
	assert (r > 0.30).all() and (r < 2.37).all()
	assert ((b <= 0.019844999) | (z < 5*b - 1.0e-11)).all()
	slope = c + (z - 3*b)/(2*z*z*r)
	vals = c*z + (b - z)/(r*z) - b + np.minimum((a - z)*slope, (np.minimum(d, 5*b) - z)*slope)
	end = np.minimum(c*a + (b - a)/(a*l) - b, c*d + (b - d)/(d*h) - b)
	return np.maximum(-11000.0, np.where(b <= 0.019844999, end, np.minimum(vals, end)) - 2.0e-8)


L2 = 63**2/200**2
H2 = 59**2/25**2

def lb2(c, b, table):
	bp = np.maximum(0.019, b)
	v = np.sqrt(bp)
	y = c*(bp*v) + 1/32
	k = (y.view("i8") >> table.step) - table.base
	e = np.take(table.a, k, mode="clip")*y + np.take(table.d, k, mode="clip")
	e = e/v - b
	l = c*L2 + (200**3/63**3 - 1)*b - 200/63
	h = c*H2 + (25**3/59**3 - 1)*b - 25/59
	ignore = (
		(b <= 0.019844999)
		| (y < 0.013)
		| (c*(2*63**5/200**5) + L2 - 3*b > 1.0e-10)
		| ((b > 1.113920001) & (c*(2*59**5/25**5) + H2 - 3*b < -1.0e-10))
	)
	return np.maximum(-11000.0, np.minimum(h, np.where(ignore, l, np.minimum(l, e))) - 2.0e-8)

def lower2(cf, gam, ct, tab, step=2, precise=True):
	out = []
	for j in range(0, len(cf), step):
		s = slice(j, j + step)
		v = (Tpose(cf[s])@FT.T)*(1.0/gam[s, None, :])
		assert abs(v).max() < 254
		c = v[:, :21] + 1
		b = v[:, 21:]
		w = lb2(c, b, tab)
		score = w.sum(1)*gam[s] + ct[s]
		if precise and score.min() <= 1.0e-6:
			q = score < 2.0e-6
			score[q] = rigorous_low(Tpose(c)[q], Tpose(b)[q]).sum(1)*gam[s][q] + ct[s][q]
		out.append(score.min(1) - 1.0e-6)
	return np.concatenate(out)

# 8. The 1,728 Bernstein controls. Table rows are exact integers.
ROW, POS = np.tril_indices(10, -1)
assert np.all(ROW[:1] == 1)

def make_grid():
	# Order is independent of the order of proposal generation.
	sig = np.array(list(product(*([[-1.0, 1.0, 0.0]]*3 + [[-1.0, 1.0]]*6))))
	base = np.column_stack([np.ones(len(sig)), sig])
	ft = np.column_stack([base, base[:, ROW[POS > 0]]*base[:, POS[POS > 0]], 2*sig[:, :3] ** 2 - 1.0])
	# indices v and w of the product controls over ordered pairs
	# v and w agree on the unraised axes. Use one's opposite on a raised midpoint.
	pairs = np.array(list(product([0, 1], repeat=3)))[:, ::-1]
	ix1 = (
		np.where(sig[:, :3, None] < 0, 0, np.where(sig[:, :3, None] > 0, 1, pairs.T))
		* (1 << np.arange(3))[None, :, None]
	).sum(1)
	ix2 = ix1 ^ ((sig[:, :3] == 0)@(1 << np.arange(3)))[:, None]
	return ft, ix1, ix2


FT, IX1, IX2 = make_grid()
WID = 1 << 35

bits = np.array(list(product([-1, 1], repeat=9)))
# G mixture matrix for each degree-two triple
MIX = np.zeros((27, 8, 8))
for i, (l, r) in enumerate(zip(IX1[::64], IX2[::64])):
	for a, b in zip(l, r):
		MIX[i, a, b] += 0.125

BOTH = np.stack([UV, diag(UV)])/21.0
FRAMES = BOTH[np.arange(2)[:, None], np.array([[0, 1], [1, 0]])]

def frame(t, h, f):
	nt = len(t)
	v = FRAMES[f]
	c = np.column_stack([np.ones(nt), t])
	u = np.einsum("bk,brkij->brij", c, v)
	g = np.linalg.inv(Tpose(np.linalg.cholesky(Tpose(u)@u)))
	u0 = u@g
	der = (v[:, :, 1:]@g[:, :, None])*h[:, None, :, None, None]
	eu = E@u0[:, 0]
	m = (eu*eu).sum(-1)
	score = ((E@der[:, 0]) ** 2).sum(-1)@((m + 0.04) ** -2)[:, :, None]
	return (
		np.concatenate([u0[:, :, None], der], axis=2),
		np.argsort(-np.rint(score[..., 0]*1.0e8), kind="stable"),
		g,
	)

def ordered(a):
	return np.hstack([a[:, :3], np.sort(a[:, 3:])])

def selrow(x, j):
	return x[np.arange(len(x))[:, None], j]

def cubeval(x, h, y):
	# y n x nc x 64. Contract one group at a time
	n = len(x)
	k = y.shape[1]
	d = y.reshape(n, -1, 4)
	for j in range(3):
		q = x[:, None, j::3] + SIGNS*h[:, None, j::3]
		mat = np.concatenate([np.ones((*q.shape[:2], 1)), q], axis=-1)
		if j == 0:
			d = (d@Tpose(mat)).reshape(n, k*4, 4, 8)
		elif j == 1:
			d = (Tpose(d)@Tpose(mat[:, None])).reshape(n, k, 4, 64)
		else:
			d = (mat[:, None]@d).reshape(n, k, 512)
	return d.reshape(n, k, 8, 8, 8).transpose(0, 1, 2, 4, 3).reshape(n, k, 512)

def monom(t):
	w = t.reshape(-1, 3, 3).transpose(0, 2, 1)
	z = np.concatenate([np.ones((len(t), 3, 1)), w], 2)
	return np.einsum("bi,bj,bk->bkji", z[:, 0], z[:, 1], z[:, 2]).reshape(len(t), 64)

def choose(x, h, pc, w, nc=28, cutoff=0.4):
	n = len(x)
	p = pc[:210].copy()
	p[:, 0] += np.where(np.arange(210) < 105, 1.0/np.sqrt(7.0), 1.0)
	p[:105] *= np.sqrt(7.0)
	v = monom(x)@p.T
	v[:, 105] = 0.0
	sg = np.where(v < 0.0, np.arange(210) + 210, np.arange(210))
	vmax = np.abs(v)
	# sorting comes first
	sk = x[:, :2] - h[:, :2] < x[:, 1:3] + h[:, 1:3] - 1.0e-10
	r = np.argsort(-np.rint(vmax*1.0e9), axis=1, kind="stable")[:, :nc]
	raw = selrow(sg, r)
	scores = selrow(vmax, r)
	cut = cubeval(x, h, pc[raw])
	valid = (scores >= np.maximum(cutoff, 1.0 - 4.0*w)) & (np.max(cut, axis=2) > 1.0e-10)
	m = np.hstack([sk, valid])
	idx = np.argsort(~m, axis=1, kind="stable")[:, :12]
	num = np.minimum(12, m.sum(1))
	ids = np.column_stack([np.broadcast_to([420, 421], (n, 2)), raw])
	pick = selrow(ids, idx)
	pick[np.arange(12)[None, :] >= num[:, None]] = 0
	return pick, num


JWEIGHT = 1 << np.array([2, 5, 8, 1, 4, 7, 0, 3, 6])

def penalties(x, h, pc, axes, ids):
	n = len(x)
	assert np.all(np.sort(axes, axis=1) == np.arange(9)) and ids.shape == (len(x), 12)
	assert ids.min() >= 0 and ids.max() < 422
	co = cubeval(x, h, pc[ids])
	bit = JWEIGHT[axes]
	s0 = ((np.arange(8)[:, None] >> np.arange(3)) & 1)@bit[:, :3].T
	s1 = ((np.arange(64)[:, None] >> np.arange(5, -1, -1)) & 1)@bit[:, 3:].T
	ix = s0.T[:, :, None] + s1.T[:, None, :]
	return np.take_along_axis(Tpose(co), ix.reshape(n, 512, 1), axis=1).reshape(n, 8, 64, 12)

def penalty_scores(mul, vert):
	# mul n,8,12, vert n,8,64,12
	z = vert.reshape(len(mul), 512, 12)@Tpose(mul)
	return (
		MIX.reshape(27, 64)@z.reshape(len(mul), 8, 64, 8).transpose(0, 1, 3, 2).reshape(len(mul), 64, 64)
	).reshape(len(mul), 1728)

# 9. Polynomial multiplication and the independent final acceptance tests.
def Tpose(x):
	return x.swapaxes(-1, -2)


e, f = np.triu_indices(7, 1)
E = np.eye(7)[e] - np.eye(7)[f]

CC_A = ROW[POS > 0]
CC_B = POS[POS > 0]
I0 = np.arange(10)
r1 = np.r_[0, np.arange(1, 10), CC_A, 1, 2, 3]
r2 = np.r_[0, np.zeros(9, dtype=int), CC_B, 1, 2, 3]
assert len(r1) == 49
# sparse map to and from (10,10) block
ii = np.full((10, 10), 49, dtype=int)
ii[r1, r2] = ii[r2, r1] = np.arange(len(r1))

zrow = (r1*10 + r2)[:, None] + np.arange(2)*100
zcol = (r1 + r2*10)[:, None] + np.arange(2)*100
fj = zrow.ravel().astype(np.intp)
fl = zcol.ravel().astype(np.intp)
zr = (ii.ravel()[None, :]*2 + np.arange(2)[:, None]).ravel()
# gradient at the 6 absent diagonal terms must project to zero.
inj = np.minimum(zr, 98).astype(np.intp)

def pick(a, ix, axis=1):
	return np.take(a, ix, axis=axis, mode="clip")

def dyadic(opt, g, pr, p, ax):
	# projected in permuted order
	n = len(p)
	v = p[:, :360].reshape(n, 2, 10, 6, 3)@pr
	raw = ((NORMAL[:6]@v)@Tpose(g[:, ::-1])[:, :, None])*np.array([1.0, 0.36])[None, :, None, None, None]
	assert np.abs(raw).max() < 1990.0
	z = np.rint(WID*raw).astype(np.int64)
	sub = z[:, :, 4:]
	r = CODES[opt]["kern"][np.array([1 - opt, opt])[None, :, None], ax[:, None, 3:]]
	d = np.argmax(np.abs(r), axis=-1)
	m = np.take_along_axis(r, d[:, :, :, None], -1)
	sub[:] = np.rint(sub/m[:, :, :, None, :]).astype(np.int64)*m[:, :, :, None, :]
	u = (sub*r[:, :, :, None, :]).sum(-1) // m
	sub -= u[..., None]*(np.arange(3) == d[..., None])[..., None, :]
	assert np.max(np.abs(z)) < 512*WID
	assert not ((sub*r[:, :, :, None, :]).sum(-1)).any()
	return z.reshape(n, 2, 10, 18)

def rows49(q):
	b = len(q)
	a = pick(q, fj) + pick(q, fl)
	y = a.reshape(b, 49, 42)
	y[:, 0] *= 0.5
	y[:, 46:] *= 0.5
	return y

def linear2(z, opt, x, h, ax):
	# Scale 2^35 supports exact integer products in binary64.
	n = len(z)
	ops = FULL_OPS[opt].astype(float)
	assert np.max(np.abs(ops).sum(-1)) < 512
	w = (z.astype(float)@Tpose(ops)).reshape(n, 2, 10, 10, 21)/(21*WID)
	assert abs(w).max() < 128.0
	center = w[:, :, :, 0] + np.einsum("bi,bkjie->bkje", x, w[:, :, :, 1:])
	w[:, :, :, 1:] *= h[:, None, None, :, None]
	w[:, :, :, 0] = center
	w[:, :, :, 1:] = np.take_along_axis(w[:, :, :, 1:], ax[:, None, None, :, None], axis=3)
	assert np.max(np.abs(w[:, :, np.arange(4, 10), np.arange(4, 10)])) == 0.0
	y = rows49(w.reshape(n, 200, 21))

	effect = np.max(np.abs(y).sum(axis=1))
	assert effect < 150
	return y

def check_field(m, p, tab, step=1, precise=True):
	opt = m.f
	g = m.rot
	pr = m.pr0
	ax = m.ax
	x = m.x
	h = m.h
	p = p.astype(float)
	z = dyadic(opt, g, pr, p, ax)
	cf = linear2(z, opt, x, h, ax)
	a = p[:, 405:].reshape(-1, 8, 12)
	raw = (a + np.sqrt(0.01 + a*a))*(m.mul[:, None, :]*0.5)
	assert np.min(raw) >= 0 and raw.sum(2).max() < 2000
	ct = penalty_scores(raw, m.vert)
	gam = np.maximum(0.2, 1.0 + (0.056*p[:, 360:405])@FT[:, 1:46].T)
	assert gam.max() < 8
	return lower2(cf, gam, ct, tab, step, precise)

def verify_small(m, p, tab):
	opt = m.opt
	n = m.n
	x, h = m.d["x"], m.d["h"]
	w = p[:, :36].reshape(n, 2, 6, 3)
	y = (NORMAL[:6]@w)@Tpose(m.g[:, ::-1])
	y[:, 1] *= 0.36
	ok = np.max(np.abs(y), axis=(1, 2, 3)) < 511.0
	raw = m.gmul*p[:, 36:]
	ok &= (np.min(raw, axis=1) >= 0) & (np.sum(raw, axis=1) < 1800)
	assert ok.all()
	z = np.rint(WID*y).reshape(n, 2, 1, 18)
	ops = FULL_OPS[opt].astype(float)
	assert np.max(np.abs(ops).sum(-1)) < 512
	a = (z@Tpose(ops)).reshape(n, 2, 10, 21)/(21*WID)
	ok &= np.max(np.abs(a), axis=(1, 2, 3)) < 1500.0
	a[:, :, 0] += np.einsum("bi,bkie->bke", x, a[:, :, 1:])
	a[:, :, 1:] *= h[:, None, :, None]
	u = KGR@a
	ok &= np.max(abs(u), axis=(1, 2, 3)) < 254.0
	assert ok.all()
	c = u[:, 0] + 1.0
	b = u[:, 1]
	ct = (m.vert@raw[:, :, None])[:, :, 0]
	scores = lb2(c, b, tab).sum(2) + ct
	if scores.min() <= 0.000001:
		bnd = scores < 0.000002
		scores[bnd] = rigorous_low(c[bnd], b[bnd]).sum(1) + ct[bnd]
	return np.where(ok, scores.min(1) - 2.0e-7, -1.0e8)

# 10. Coverage, exact containment, and proof of near-collision exclusions.
EDGE_SIDE = (np.arange(512)[:, None] & JWEIGHT) > 0
SIDE_SIGN = 2*EDGE_SIDE.astype("f4") - 1

def squeeze(d, op):
	x, h, pc, ids = [d[k] for k in ("x", "h", "pc", "ids")]
	assert len(x) == len(ids)
	assert np.min(ids) >= 0 and np.max(ids) < 422
	g = cubeval(x, h, pc[ids]) - 1.0e-10
	good = (g <= 0).astype("f4")
	assert np.isfinite(g).all()
	count = good.sum(-1, keepdims=True)
	mask = good@SIDE_SIGN
	r = np.zeros((len(x), 9, 2))
	p, b, k = np.nonzero((np.abs(mask) == count) & (count > 0))
	if len(p):
		side = (mask[p, b, k] < 0).astype(int)
		lower = ~Tpose(EDGE_SIDE[:, k])
		val = g[p, b]
		v = val[lower].reshape(-1, 256)
		w = val[~lower].reshape(-1, 256)
		a = np.where(side[:, None], w, v)
		z = np.where(side[:, None], v, w)
		assert np.min(a) > 0
		ratio = np.where(z <= 0.0, a/np.maximum(a - z, 1.0e-30), 1.0)
		s = np.min(ratio, axis=1)
		np.maximum.at(r, (p, k, side), s)
	l = ((x - h)*Q).astype(np.int64)
	u = ((x + h)*Q).astype(np.int64)
	assert r.min() >= 0 and r.max() <= 1.000000001
	amount = np.floor(np.maximum(0.0, r - 1.0e-10)*(u - l)[:, :, None]).astype(np.int64)
	ll = (l + amount[:, :, 0]).tolist()
	uu = (u - amount[:, :, 1]).tolist()
	for j in range(len(x)):
		if not (contract(ll[j], uu[j]) if op else restrict(ll[j], uu[j])):
			# Reverting an intersection only enlarges the box.
			ll[j] = l[j].tolist()
			uu[j] = u[j].tolist()
	assert np.all(l <= ll) and np.all(u >= uu)
	l = np.array(ll)
	u = np.array(uu)
	assert np.all(l <= u)
	return (l + u)/(2*Q), (u - l)/(2*Q)

def squeeze_steps(q, opt, k):
	for _ in range(k):
		x, h = squeeze(q, opt)
		q = make(x, h, opt, q["pc"])
	return q

def intervals(boxes):
	l, h = np.array(boxes, dtype=np.int64).transpose(1, 0, 2)
	assert (l <= h).all() and np.max(abs(l)) <= 5*Q // 2 and np.max(abs(h)) <= 5*Q // 2
	return (l + h)/M, (h - l)/M

def pairtest(op, boxes):
	for j in range(0, len(boxes), 256):
		block = boxes[j : j + 256]
		x, h = intervals(block)
		uv, ix, g = frame(x, h, np.full(len(x), op))
		best = np.argmin(np.round(np.sum((E@uv[:, 0, 0]) ** 2, axis=-1), 10), axis=1)
		first = e[best]
		second = f[best]
		a = uv[np.arange(len(x)), 1, 0, first] - uv[np.arange(len(x)), 1, 0, second]
		y = np.rint(Q*(g[:, 1]@a[:, :, None])[:, :, 0])
		assert np.max(np.abs(y)) <= 5*Q
		for (l, r), i, k, t in zip(block, first, second, y.astype(np.int64)):
			assert close_pair(l, r, op, int(i), int(k), t)

# 11. Decoder inputs. These are numerical proposals only.
normal = NORMAL = np.array(
	[
		[0.7071067811865475, 0.0, 0.0, 0.5604916014285065, -0.14661517975804098, -0.14661517975804103],
		[-0.7071067811865475, 0.0, 0.0, 0.5604916014285065, -0.14661517975804098, -0.14661517975804103],
		[0.0, 0.7071067811865475, 0.0, -0.14661517975804098, 0.5604916014285064, -0.14661517975804106],
		[0.0, -0.7071067811865475, 0.0, -0.14661517975804098, 0.5604916014285064, -0.14661517975804106],
		[0.0, 0.0, 0.7071067811865475, -0.14661517975804098, -0.14661517975804106, 0.5604916014285066],
		[0.0, 0.0, -0.7071067811865475, -0.14661517975804098, -0.14661517975804106, 0.5604916014285066],
		[0.0, 0.0, 0.0, -0.5345224838248489, -0.5345224838248489, -0.5345224838248489],
	]
)
se = np.eye(3)[np.triu_indices(3)[0], :, None]*np.eye(3)[np.triu_indices(3)[1], None, :]
se = se + se.swapaxes(-1, -2)

def lengths(U):
	EU = E@U
	return ((EU[..., :, None, :, None]*EU[..., :, None, None, :])*se).sum(axis=(-2, -1))

def stress(w):
	return E.T@(w[..., None]*E)

def metric(U, maxsteps=12):
	l = lengths(U)
	y0 = np.array([0.5, 0, 0, 0.5, 0, 0.5])
	x = l@y0
	y = np.broadcast_to(y0, x.shape[:-1] + (6,)).copy()
	LT = l.swapaxes(-1, -2)
	for it in range(maxsteps):
		g = x ** (-1.5)
		r = LT@(g - 1)[..., None]
		H = LT@((1.5*g/x)[..., None]*l)
		step = np.linalg.solve(H, r)[..., 0]
		u = (l@step[..., None])[..., 0]
		rel = u/x
		patch = np.maximum(1, np.maximum(-2*rel.min(axis=-1), 0.6*rel.max(axis=-1)))[..., None]
		y += step/patch
		x = (l@y[..., None])[..., 0]
		if np.max(np.abs(rel)) < 1e-10:
			break
	return x, (y[..., None, None]*se).sum(-3)

def sort_uv(uv, ax):
	return np.concatenate(
		[uv[:, :, :1], np.take_along_axis(uv[:, :, 1:], ax[:, None, :, None, None], axis=2)], axis=2
	)

def projections(uv, k=3, r=0.4):
	a = uv[:, ::-1]
	gram = Tpose(a)@a
	ss = np.trace(gram, axis1=-1, axis2=-2)[:, :, :, None, None]
	q = -gram/np.maximum(ss, 1.0e-40)
	q[:, :, : k + 1] = 0.0
	q += np.eye(3)
	q[:, :, 1:] *= np.minimum(r, 3.0*np.sqrt(ss[:, :, 1:]))
	return q

def operators(uv, sz=0.36):
	u, v = uv[:, 0], uv[:, 1]
	a = -(v[:, :, e, None, :]*normal[f, :, None] + v[:, :, f, None, :]*normal[e, :, None])
	b = (E@u)[:, :, :, None, :]*((E@normal)*sz)[:, :, None]
	return np.stack((a, b), axis=1).reshape(len(uv), 2, 210, 18)

def take(t, axes):
	return np.take_along_axis(t, axes, axis=1)

def permute_p(p, ax):
	p = p.copy()
	j1 = np.arange(360).reshape(2, 10, 18)
	j = np.concatenate([np.zeros((len(p), 1), dtype=int), ax + 1], axis=1)
	p[:, :360] = p[np.arange(len(p))[:, None, None, None], j1[:, j, :].transpose(1, 0, 2, 3)].reshape(
		len(p), 360
	)
	p[:, 360:369] = take(p[:, 360:369], ax)
	return p

def scalar_tab():
	x = np.arange((127 - 10)*256, (127 + 26)*256, dtype=np.int32)
	y = ((x << 15) + 16384).view("f4").astype(float) - 1/32
	l = np.zeros_like(y)
	h = np.full_like(y, 5.0)
	for k in range(50):
		m = (l + h)*0.5
		a = m*(1.0 + 2*y*m*np.sqrt(m)) < 3.0
		l = np.where(a, m, l)
		h = np.where(a, h, m)
	return np.maximum(l, 1.0e-8)


DT = scalar_tab()
L = 0.315**2
H = 2.36**2

def features(d):
	t, h, flip = d["x"], d["h"], d["f"]
	uv, ax, g = d["basis"]
	u = uv[:, 0, 0]
	v = uv[:, 1, 0]
	rho = ((E@u) ** 2).sum(-1)
	w = (rho + 0.15) ** -1.5 - 1.0
	s = stress(w)
	z = s@v - 0.5*v@(Tpose(v)@s@v)
	cp = np.concatenate([normal.T@z, normal.T@u/0.36], axis=1).reshape(len(t), 36)
	order = d["ix"]
	promoted = (np.argsort(order, axis=-1) < 3).astype(float)
	cols = np.column_stack(
		[
			t,
			h,
			np.log(h + 0.01),
			flip,
			promoted,
			rho,
			np.log(0.04 + rho),
			w,
			cp,
			uv[:, :, 0].reshape(len(t), 42),
		]
	)
	powers = d["pc"][d["ids"]]
	# Values of the cuts and possible normalized proximity to a cut.
	a = t.reshape(-1, 3, 3).transpose(0, 2, 1)
	a = np.concatenate([np.ones((len(a), 3, 1)), a], 2)
	mono = np.einsum("bi,bj,bk->bkji", a[:, 0], a[:, 1], a[:, 2]).reshape(len(t), 64)
	level = (powers@mono[:, :, None])[:, :, 0]
	level *= np.where((d["ids"] < 420) & (d["ids"] % 210 < 105), np.sqrt(7.0), 1.0)
	level = np.where(np.arange(12)[None, :] < d["length"][:, None], level, -0.75)
	return np.column_stack([cols, level])

def recover(q, ax):
	z = permute_p(q, ax)
	a = np.zeros((len(q), 9, 9), dtype=q.dtype)
	i = CC_A - 1
	j = CC_B - 1
	a[:, i, j] = a[:, j, i] = q[:, 369:405]
	z[:, 369:405] = a[np.arange(len(q))[:, None], ax[:, i], ax[:, j]]
	return z

def make(x, h, opt, pc, nc=24):
	f = np.full(len(x), opt)
	uv, axes, g = frame(x, h, f)
	w = np.sqrt(((Tpose(uv[:, 1, 0])[:, None]@uv[:, 0, 1:]) ** 2).sum((1, 2, 3))/9.0)[:, None]
	ix = ordered(axes)
	ids, num = choose(x, h, pc, w, nc)
	return dict(f=f, x=x, h=h, ix=ix, ids=ids, length=num, pc=pc, basis=(uv, axes, g))

def unpack(param, hist, values):
	f = io.BytesIO(param)
	sizes = [190]
	while k := f.read(1)[0]:
		sizes.append(k)
	sizes.append(501)
	n = sum(i*j for i, j in zip(sizes, sizes[1:]))
	w = io.BytesIO(mixed_symbols(hist, values, n).astype("u1").tobytes())

	def half(k):
		return np.frombuffer(f.read(2*k), "<f2").astype("f4")

	pp = []
	stat = dict(xm=half(190), xs=half(190), ym=0.0, ys=1.0)
	for i, k in zip(sizes, sizes[1:]):
		step = half(k)
		a = np.frombuffer(w.read(i*k), "i1").reshape(i, k)*step
		pp.extend([a.astype(float), half(k)])
	assert not f.read(1) and not w.read(1)
	return pp, stat

def table_noise():
	u = np.arange(8*16*1728, dtype=np.int64)
	t = ((u*207179 + 8907) % 786433) ** 2 % 786433
	u = ((t*154815 + 57439) % 786433) ** 2 % 786433
	return np.log(786433.0/(u + 0.5)).reshape(8, 16, 1728).astype("f4")


WAVES = table_noise()

def mapping(net, d):
	coeff, stat = net
	x = (features(d) - stat["xm"])/stat["xs"]
	pp = coeff
	for j in range(0, len(pp), 2):
		x = x@pp[j] + pp[j + 1]
		if j + 2 < len(pp):
			x = x/(1.0 + np.exp(-np.clip(x, -30.0, 30.0)))
	y = x*stat["ys"] + stat["ym"]
	return recover((np.rint(y*32768)/32768.0).astype("f4"), d["ix"])

# 12. Fixed transforms for coefficient decoding.
def fw(p, at, pr):
	b = len(p)
	z = p[:, :360].reshape(b, 2, 10, 6, 3)@pr
	q = (z.reshape(b, 2, 10, 18)@at).reshape(b, 200, 21)
	y = rows49(q)
	w = np.empty((b, 49, 43), dtype=y.dtype)
	w[:, :, :42] = y
	w[:, 0, -1] = 1.0
	w[:, 1:46, -1] = 0.056*p[:, 360:405]
	w[:, 46:, -1] = 0.0
	return w

def bw(d, ab, pr):
	n = len(d)
	m = np.empty((n, 99, 21), dtype=d.dtype)
	m[:, :98] = d[:, :, :42].reshape(n, 98, 21)
	m[:, 98] = 0.0
	z = pick(m, inj).reshape(n, 2, 10, 210)
	return ((z@ab).reshape(n, 2, 10, 6, 3)@pr).reshape(n, 360)

def ap2(y, tb, need_gradient=True):
	rho = y[:, 42:]
	rr = np.maximum(rho, 0.2)
	a = y[:, :42]
	if need_gradient:
		a *= 1.0/rr
	else:
		a /= rr
	c = a[:, :21]
	c += 1.0
	b = a[:, 21:]
	bp = np.maximum(b, 0.016)
	v = np.sqrt(bp)
	v *= bp
	v *= c
	v += 1/32
	np.maximum(v, 0.001, out=v)
	ix = v.view("i4")
	ix >>= 15
	ix -= 29952
	x = tb.take(ix, mode="clip")
	x *= bp
	np.clip(x, L, H, out=x)
	w = np.sqrt(x)
	w *= x
	np.divide(1.0, w, out=w)
	w -= 1.0
	u = b - x
	u *= w
	u += c*x
	u -= x
	high = c*H + (H**-1.5 - 1)*b
	high -= H**-0.5
	if not need_gradient:
		np.minimum(u, high, out=u)
		return rr[:, 0]*u.sum(1) - 5.0*(rho[:, 0] - rr[:, 0]) ** 2
	bad = high < u
	x = np.where(bad, H, x)
	w = np.where(bad, H**-1.5 - 1, w)
	np.minimum(high, u, out=u)
	score = rr[:, 0]*u.sum(1) - 5.0*(rho[:, 0] - rr[:, 0]) ** 2
	grad = np.where(rho[:, 0] >= 0.2, -np.einsum("ijk,ijk->ik", w, x), -10.0*(rho[:, 0] - 0.2))
	return score, x, w, grad

def sym(b, x):
	return np.einsum("bi,bi->b", b, x)[:, None]

def leng(x):
	return np.sqrt(sym(x, x))

class Turbo:
	def select(self, ix):
		self.ft = self.F[ix].transpose(0, 2, 1).copy()
		e = self.vs[np.arange(self.n)[:, None], ix % 64]
		self.gn = (self.Fmix[ix // 64]@e).reshape(self.n, len(ix[0]), 96)
		self.gt = Tpose(self.gn)

	def full(self, p):
		n = self.n
		part = self.sub8
		cf = fw(p, self.at, self.pr)
		q = p[:, 405:]
		lm = (q + np.sqrt(q*q + 0.01))*0.5
		z = self.verts.reshape(n, 512, 12)@Tpose(lm.reshape(n, 8, 12))
		cuts = (self.mixer@z.reshape(n, 8, 64, 8).transpose(0, 1, 3, 2).reshape(n, 64, 64)).reshape(n, 1728)
		for j in range(0, n, part):
			v = Tpose(cf[j : j + part])@self.F.T
			cuts[j : j + part] += ap2(v, self.tb, False)

		return cuts

def packmodel(q, opt):
	x, h, f, ix, ids, pc = [q[k] for k in ("x", "h", "f", "ix", "ids", "pc")]
	uv, ax, g = q["basis"]
	uv = sort_uv(uv, ix)
	m = Turbo()
	m.n = len(x)
	m.f = opt
	m.ax = ix
	m.h = h
	m.x = x
	m.uv = uv
	m.rot = g
	m.id = ids
	m.pr0 = projections(uv, 3, 0.4)
	m.pr = m.pr0.astype("f4")
	m.ab = operators(uv, 0.36).astype("f4")
	m.at = Tpose(m.ab).copy()
	m.F = FT.astype("f4")
	m.Fmix = MIX.astype("f4")
	m.mixer = m.Fmix.reshape(27, 64)
	w = np.sqrt(((Tpose(uv[:, 1, 0])[:, None]@uv[:, 0, 1:]) ** 2).sum((1, 2, 3))/9.0)[:, None]
	m.scale = np.clip(60.0*w**2, 1.0e-6, 1.0).astype("f4")
	m.vert = penalties(x, h, pc, ix, ids)
	m.mul = np.where((ids < 420) & (ids % 210 < 105), 6.9*np.sqrt(7.0), 6.9)*(
		np.arange(12)[None, :] < q["length"][:, None]
	)
	m.verts = (m.vert*m.mul[:, None, None, :]).astype("f4")
	m.vs = m.verts.transpose(0, 2, 1, 3)
	m.tb = DT.astype("f4")
	m.sub8 = 3
	m.p0 = m.F
	return m

class FastPre:
	def __init__(self, m, base=0.2, blend=0.8, expon=1.0, fl=0.22, sz=0.36):
		n = m.n
		a, b = m.ab.reshape(n, 2, 10, 21, 18).transpose(1, 0, 2, 3, 4)
		u = m.uv[:, 0, 0]
		x = E@u
		x = (x*x).sum(-1)
		x = np.clip(x, fl, 2.0)
		h = 1.5*x**-2.5
		v = np.sqrt(h)[:, :, None]
		J = np.concatenate([a[:, 0]/v, -b[:, 0]*v], axis=2)
		mat = Tpose(J)@J
		y = np.concatenate(
			[
				(Tpose(a[:, 1:])@x[:, None, :, None])[:, :, :, 0],
				(Tpose(b[:, 1:])@(x**-1.5 - 1)[:, None, :, None])[:, :, :, 0],
			],
			axis=-1,
		)
		mat += blend*Tpose(y)@y
		mat += np.eye(36)*base
		self.mat = np.linalg.inv(mat).astype(m.p0.dtype)

	def mult(self, g):
		z = g[:, :360].reshape(len(g), 2, 10, 18)
		c = z.transpose(0, 2, 1, 3).reshape(len(g), 10, 36)
		return (c@self.mat).reshape(len(g), 10, 2, 18).transpose(0, 2, 1, 3).reshape(len(g), 360)

def stepmap(s, y, k, g, alpha, prec, ordinary):
	v = -g
	a = []
	for a0, b0, r in reversed(list(zip(s, y, k))):
		q = sym(v, a0)*r
		v -= q*b0
		a.append(q)
	if ordinary:
		v = (prec@v[:, :, None])[:, :, 0]*alpha
	else:
		v[:, :360] = prec.mult(v)
		v *= alpha
	for a0, b0, r, q in zip(s, y, k, reversed(a)):
		v += a0*(q - r*sym(v, b0))
	return v

# 13. A specified layer schedule, with no numerical acceptance or retry in the decoder.
STAGES = [
	[(64, 8), (48, 6)],
	[(136, 11), (80, 9), (56, 7)],
	[(224, 13), (136, 11), (80, 9), (56, 7), (48, 6)],
	[(336, 18), (216, 13), (136, 11), (96, 9), (72, 8), (64, 7)],
	[(496, 26), (304, 18), (176, 14), (136, 12), (104, 10), (88, 9), (80, 8), (80, 8)],
	[(640, 35), (400, 24), (300, 20), (216, 16), (176, 14), (144, 13), (120, 12), (112, 10), (112, 10)],
	[
		(704, 49),
		(488, 38),
		(344, 28),
		(272, 24),
		(216, 22),
		(200, 20),
		(192, 18),
		(176, 17),
		(160, 16),
		(152, 16),
	],
	[(104, 9), (64, 7), (48, 6)],
	[(176, 12), (104, 10), (72, 8), (48, 6)],
	[(240, 14), (136, 10), (88, 8), (56, 7), (56, 6)],
	[
		(640, 52),
		(488, 44),
		(384, 40),
		(328, 32),
		(304, 30),
		(240, 25),
		(232, 24),
		(216, 22),
		(200, 20),
		(192, 20),
		(168, 20),
	],
	[
		(896, 78),
		(608, 60),
		(480, 48),
		(408, 41),
		(344, 39),
		(328, 35),
		(312, 32),
		(296, 31),
		(280, 30),
		(264, 29),
		(248, 28),
		(232, 27),
		(216, 26),
		(200, 25),
		(184, 24),
	],
	[(144, 7), (80, 6), (56, 5)],
	[(256, 9), (144, 8), (80, 7), (56, 6)],
	[(370, 13), (224, 11), (136, 10), (88, 8), (64, 7), (56, 6)],
	[(640, 21), (392, 16), (248, 14), (168, 12), (136, 11), (128, 10), (112, 9), (96, 8)],
]

def fixed(seed):
	a = seed % 4
	return dict(
		seed=seed,
		aug=(0.27, 0.45, 0.18, 0.33)[a],
		eps=(0.014, 0.01, 0.025, 0.02)[a],
		cush=(0.063, 0.044, 0.095, 0.075)[a],
		lr=(0.91, 0.85, 0.96, 0.8)[a],
		bet=(1.0, 0.84, 0.85, 1.05)[a],
		mem=(8, 9, 10, 7)[a],
		hold=(0.45, 0.15, 0.65, 0.3)[a],
	)

def upgrade(axes, ix):
	n = len(axes)
	table = np.array([[0, 1, 2], [0, 1, 3], [0, 2, 3], [0, 1, 4], [1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 1, 6]])
	a = axes[np.arange(n)[:, None], table[ix]]
	other = np.argsort(np.any(a[:, :, None] == np.arange(9)[None, None, :], axis=1), axis=1, kind="stable")[
		:, :6
	]
	return np.column_stack([a, other])

def adapt(q, axis=0):
	if not np.any(axis):
		return q
	v = q["basis"][1]
	return q | dict(ix=upgrade(v, axis))

def int_to_route(v):
	return (v // 16 % 16, v // 256 % 8, v % 16, v // 2048)

def bs_for(pr):
	K = STAGES[pr][0][0]
	return 12 if K >= 480 else 14 if K >= 216 else 22

def grad(m, p, margin):
	cf = fw(p, m.at, m.pr)
	ab = Tpose(cf)@m.ft
	q = p[:, 405:]
	r = np.sqrt(q*q + 0.01)
	lm = (q + r)*0.5
	cuts = (m.gn@lm[:, :, None])[:, :, 0]
	fb, x, w, gam = ap2(ab, m.tb)
	fb += cuts
	a = np.minimum(fb - margin, 0.0)
	z = a
	ab[:, :21] = x*z[:, None]
	ab[:, 21:42] = w*z[:, None]
	ab[:, 42] = gam*z
	d = m.ft@Tpose(ab)
	g = np.empty_like(p)
	g[:, :360] = bw(d, m.ab, m.pr)
	g[:, 360:405] = 0.056*d[:, 1:46, 42]
	g[:, 405:] = lm/r*(m.gt@z[:, :, None])[:, :, 0]
	return sym(a, z), g

# Fixed residual updates for both types of numerical field.
def decode_field(m, p0, pc, steps, lr, mem, cush, aug, eps, seed, bet, hold, ordinary=False):
	if not steps:
		return p0
	if ordinary:
		start, tiny, damp, limit, floor, up, down = 0.35, 1.0e-21, 1.0e-7, 1.0e-26, 1.0e-28, 10.0, 0.004
		bounds = (1.0e-12, 1.0e6)
		q0, sc0 = 0.00001, 0.002
	else:
		start, tiny, damp, limit, floor, up, down = 0.012, 1.0e-13, 0.002**2, 1.0e-14, 1.0e-16, 9.0, 0.002
		bounds = (1.0e-10, 15.0)
		q0, sc0 = 0.02, 0.01
	p = p0.copy()
	q = m.full(p)
	sg, yg, kg = [], [], []
	alpha = np.full_like(m.scale, start)
	prev = step = g0 = None
	row = np.arange(m.n)[:, None]
	for epoch, (K, it) in enumerate(steps):
		viol = np.maximum(q0, -q.min(1, keepdims=True))
		part = np.maximum(viol*aug, m.scale*sc0)
		a = q + part*WAVES[seed, epoch, : q.shape[1]]
		if prev is not None and hold:
			a[row, prev] -= part*hold
		ix = np.argpartition(a, K, axis=1)[:, :K].copy()
		ix.sort(axis=-1)
		prev = ix
		m.select(ix)
		margin = np.minimum(m.scale*2.0, m.scale*eps + viol*cush)
		dm = 0.9*np.maximum(0.3, np.sqrt(viol)) if ordinary else 1.2*np.sqrt(viol)
		for j in range(it):
			v, g = m.grad0(p, margin) if ordinary else grad(m, p, margin)
			if j:
				dy = g - g0
				dt = sym(step, dy)
				if ordinary:
					normy = sym(dy, (pc@dy[:, :, None])[:, :, 0])
				else:
					normy = sym(dy[:, :360], pc.mult(dy)) + sym(dy[:, 360:], dy[:, 360:])
				mask = (dt > tiny) & (dt*dt > damp*sym(step, step)*normy)
				sg.append(step)
				yg.append(dy)
				kg.append(mask/np.maximum(limit, dt))
				if len(sg) > mem:
					sg.pop(0)
					yg.pop(0)
					kg.pop(0)
				af = np.where(mask, np.clip(dt/np.maximum(normy, floor), *bounds), alpha)
				alpha = np.clip(af, down*alpha, up*alpha)
			d = stepmap(sg, yg, kg, g, alpha, pc, ordinary)
			factor = np.minimum(1.0, v*bet/np.maximum(-sym(g, d), 1.0e-26 if ordinary else 1.0e-16))
			clip = np.minimum(factor, dm/np.maximum(leng(d), 1.0e-18 if ordinary else 1.0e-9))
			step = d*(lr*clip)
			p += step
			g0 = g
		if epoch + 1 < len(steps):
			q = m.full(p)
	return p

def flow(m, steps, K, init, reg, v, **args):
	m.prep(base=reg, v=v)
	q = decode_field(m, m.initial(init), m.mat, [(K, c) for c in steps], **args, ordinary=True, mem=8, bet=0.85)
	return m.coeff(q)

# 14. The short constant-field decoder.
KGR = np.column_stack([np.ones(512), bits])

class Ord:
	def __init__(self, d):
		uv, self.axes, self.g = frame(d["x"], d["h"], d["f"])
		self.uv = uv
		self.n = len(uv)
		self.ab = operators(uv)
		self.width = np.sqrt(((Tpose(uv[:, 1, 0])[:, None]@uv[:, 0, 1:]) ** 2).sum((1, 2, 3))/9.0)[:, None]
		self.scale = np.clip(60.0*self.width**2, 1.0e-6, 1.0)

class Minor(Ord):
	def __init__(self, d, op):
		super().__init__(d)
		self.opt = op
		self.d = d
		self.ids, self.num = choose(d["x"], d["h"], d["pc"], self.width, 24)
		self.gmul = np.where((self.ids < 420) & (self.ids % 210 < 105), 3.0*np.sqrt(7.0), 3.0)*(
			np.arange(12)[None, :] < self.num[:, None]
		)
		vv = penalties(d["x"], d["h"], d["pc"], np.broadcast_to(np.arange(9), (len(self.gmul), 9)), self.ids)
		# penalty axis order is raised bit permutations; map to plain array order.
		i = (bits[:, :3].astype(int) + 1) // 2@np.array([1, 2, 4])
		self.vert = vv.reshape(-1, 512, 12)[:, 64*i + np.arange(512) % 64]
		self.mult = self.vert*self.gmul[:, None, :]
		n = self.n
		uv = self.uv
		u, v = uv[:, 0, 0], uv[:, 1, 0]
		x, mm = metric(u, 12)
		w = x**-1.5 - 1.0
		h = 1.5*x**-2.5
		a, b = self.ab.reshape(n, 2, 10, 21, 18).transpose(1, 0, 2, 3, 4)
		S = stress(w)
		y = S@v - 0.5*v@(Tpose(v)@S@v)
		z = u@mm
		p0 = (normal.T@np.stack([y, z/0.36], axis=1)).reshape(n, 36)
		self.p0 = p0
		self.xy = x
		self.w = w
		self.h = h
		self.a = a
		self.b = b

	def direct(self, overshoot=0.72, target=1.0, balance=1.0, cpower=1.0, scale=1.0):
		a, b = self.a, self.b
		x, w, h = self.xy, self.w, self.h
		if not hasattr(self, "direction"):
			H = 2.36**2
			W = H**-1.5 - 1
			self.slack = np.maximum(
				0.00001, np.minimum(0.79*x, (H - x)*(w - W)/np.maximum(0.0001, (W - w) + (H - x)*h))
			)
			j = np.concatenate([a[:, 0], -h[:, :, None]*b[:, 0]], 2)
			gx = (Tpose(a)@x[:, None, :, None])[:, :, :, 0]
			gw = (Tpose(b)@w[:, None, :, None])[:, :, :, 0]
			G = np.concatenate([gx, gw], axis=2)
			ji = np.linalg.pinv(np.concatenate([j, G[:, 1:]], axis=1))
			self.direction = Tpose(ji[:, :, 21:]).copy()
			self.co = (G[:, :1]@Tpose(self.direction))[:, 0]
			self.cu = Tpose(self.mult)@KGR/512.0
		co = self.co
		axis = np.eye(9)*np.sign(co[:, :, None])
		GG = np.concatenate([axis, -self.cu[:, :, 1:]], axis=1)
		val = (GG@co[:, :, None])[:, :, 0]
		val[:, :9] -= target
		val[:, 9:] += self.cu[:, :, 0]
		v = GG@self.direction
		diff = v[:, :, 18:]@Tpose(b[:, 0])
		sc = -diff/self.slack[:, None, :]
		den = np.maximum(0.00001, sc.max(2) ** 2)
		den[:, 9:] += scale**2
		val[:, 9:] *= balance
		q = np.maximum(val, 0.0) ** cpower/den
		q[:, :9] += 1.0e-6*np.maximum(np.abs(co), 0.001)/den[:, :9]
		y = (q[:, None]@v)[:, 0]
		r = (b[:, 0]@y[:, 18:, None])[:, :, 0]
		step = overshoot/np.maximum(np.max(-r/self.slack, axis=1), 1.0e-20)
		p = self.p0 + y*step[:, None]
		z = q[:, 9:]*step[:, None]
		return np.column_stack([p, z])

def ap(c, b):
	bp = np.maximum(b, 0.016)
	v = np.maximum(c*(bp*np.sqrt(bp)) + 1/32, 0.001)
	ii = (v.view("i8") >> 44) - 259328
	t = np.take(DT, ii, mode="clip")
	h = (v - 1/32)*t*np.sqrt(t)
	z = t + (3.0 - (1.0 + 2.0*h)*t)/np.maximum(0.05, 1.0 + 5.0*h)
	x = np.clip(np.minimum(5.0, z)*bp, L, H)
	w = 1.0/(x*np.sqrt(x)) - 1.0
	z = (b - x)*w + c*x - x
	f = c*H + (H**-1.5 - 1)*b - H**-0.5
	bad = f < z
	return np.minimum(z, f), np.where(bad, H, x), np.where(bad, H**-1.5 - 1, w)

class Box(Minor):
	def __init__(self, q, opt):
		super().__init__(q, opt)
		self.at = Tpose(self.ab).copy()

	def initial(self, mode=0, lim=15.0):
		if mode == 1:
			pw = self.direct(overshoot=0.55, balance=1.0, target=1.0)
			w = np.clip(pw[:, 36:], 0.008, 20.0)
			p = pw[:, :36]
			bad = (np.abs(p).max(1) > 100.0) | (self.xy.min(1) < 0.15) | (self.xy.max(1) > 5.0)
			p[bad] = self.p0[bad]
			w[bad] = 0.05
		else:
			p = self.p0.copy()
			w = np.full((self.n, 12), 0.05)
		sh = np.minimum(1.0, lim/np.maximum(np.linalg.norm(p[:, :18], axis=1), 1.0e-6))
		alt = np.column_stack([np.zeros((self.n, 18)), (normal.T@self.uv[:, 0, 0]).reshape(-1, 18)/0.36])
		return np.column_stack([alt + (p - alt)*sh[:, None], w - 0.0025/w])

	def coeff(self, p):
		t = p[:, 36:]
		return np.column_stack([p[:, :36], 0.5*(t + np.sqrt(0.01 + t*t))])

	def full(self, p):
		y = self.coeff(p)
		z = (p[:, :36].reshape(-1, 2, 1, 18)@self.at).reshape(-1, 2, 10, 21)
		v = Tpose(z)@KGR.T
		c, b = v[:, 0] + 1.0, v[:, 1]
		m = ap(c, b)[0].sum(1) + (self.mult@y[:, 36:, None])[:, :, 0]
		return m

	def select(self, ix):
		self.ft = KGR[ix]
		self.ct = self.mult[np.arange(self.n)[:, None], ix]

	def grad0(self, p, margin):
		a = p[:, 36:]
		r = np.sqrt(0.01 + a*a)
		q = (a + r)*0.5
		z = (p[:, :36].reshape(-1, 2, 1, 18)@self.at).reshape(-1, 2, 10, 21)
		v = Tpose(z)@Tpose(self.ft)[:, None]
		raw, x, w = ap(v[:, 0] + 1.0, v[:, 1])
		f = raw.sum(1) + (self.ct@q[:, :, None])[:, :, 0]
		e = np.minimum(f - margin, 0.0)
		value = sym(e, e)
		X = np.stack([x, w], axis=1)*e[:, None, None, :]
		y = (Tpose(self.ft)[:, None]@Tpose(X)).reshape(-1, 2, 1, 210)
		g = np.empty_like(p)
		g[:, :36] = (y@self.ab).reshape(-1, 36)
		g[:, 36:] = (Tpose(self.ct)@e[:, :, None])[:, :, 0]*(q/r)
		return value, g

	def prep(self, base=0.1, fl=0.16, ex=1.0, exact=1.0, v=0.5):
		x = np.clip(self.xy, fl, 3.8) if exact else np.clip(((E@self.uv[:, 0, 0]) ** 2).sum(-1), fl, 2.0)
		u = np.sqrt(1.5*x**-2.5)[:, :, None]
		q = np.concatenate([self.a[:, 0]/u, -self.b[:, 0]*u], 2)
		H = Tpose(q)@q
		mat = np.linalg.inv(H + np.eye(36)*base)
		self.mat = np.zeros((self.n, 48, 48))
		self.mat[:, :36, :36] = mat
		self.mat[:, 36:, 36:] = np.eye(12)*v

def optarg(k):
	seed = k % 8
	return dict(
		seed=seed,
		reg=(0.08, 0.32, 0.018, 0.5, 0.05, 0.002, 0.2, 0.1)[seed],
		K=(24, 32, 40, 32, 56, 40, 48, 64)[seed],
		lr=(0.89, 0.8, 0.9, 0.86, 0.75, 0.91, 0.92, 0.78)[seed],
		init=int(k < 8),
		hold=0.35,
		eps=(0.01, 0.003, 0.035, 0.01)[seed % 4],
		cush=(0.12, 0.08, 0.23, 0.055)[seed % 4],
		aug=(0.23, 0.42, 0.18, 0.33)[seed % 4],
		v=(0.5, 1.5, 0.1, 3.0)[seed % 4],
	)

def caps(k):
	return (
		[12, 12, 16, 16, 18, 18, 20, 20, 24, 24, 32, 32]
		if k % 4 == 0
		else [16, 18, 22, 22, 26, 32, 36, 36, 40, 44, 48, 48]
	)

# 15. Checking all leaves and reporting the enclosure.
def local_checks():
	prechecks()
	verify_local()
	assert len(REPS) == len(WIDTHS) == 36
	zones = []
	for rec, num in zip(REPS, WIDTHS):
		assert 0 <= rec[0] < 20 and rec[1] in (0, 1)
		m, t, h = verify_one(rec, num)
		assert m > 1.0e-6
		assert len(t) == len(h) == 9 and all(v > 0 for v in h)
		zones.append((rec[0], rec[1], t, h))
	rowchecks(POLYS[0])
	return zones

def groups(codes):
	for k in np.unique(codes):
		yield int(k), np.flatnonzero(codes == k)

# Signed codes retain the same batch partition with either kernel.
def ordinary_check(op, boxes, codes, extra, tab):
	replacement = codes < 0
	assert len(boxes) == len(codes) and replacement.sum() == len(extra)
	ordinal = np.cumsum(replacement) - 1
	low = 1.0e10
	for k, ix in groups(np.where(replacement, -2 - codes, codes)):
		for j in range(0, len(ix), 36):
			ids = ix[j : j + 36]
			x, h = intervals([boxes[i] for i in ids])
			d = dict(x=x, h=h, f=np.full(len(x), op), pc=CHART_TERMS[op])
			m = Box(d, op)
			if k == -1:
				p = np.zeros((len(ids), 48))
			elif k == 0:
				p = m.direct(overshoot=0.64, target=1.0, balance=0.4)
			else:
				sd, c = divmod(k - 1, 16)
				assert k > 0 and c <= len(caps(sd))
				p = flow(m, caps(sd)[:c], **optarg(sd))
			sub = replacement[ids]
			p[sub] = extra[ordinal[ids[sub]]]/2.0**26
			out = verify_small(m, p, tab)
			assert out.shape == ids.shape and (out > 0).all(), (op, k, ids, out)
			low = min(low, out.min())
	return low

def mixed_check(op, boxes, codes, tab, net):
	assert len(codes) == len(boxes)
	low = 1.0e10
	for k, ix in groups(codes):
		repeat, route = divmod(k, 16384)
		assert 0 <= repeat <= 1
		pr, sd, lev, up = int_to_route(route)
		assert 0 <= up < 8 and lev <= len(STAGES[pr])
		bs = bs_for(pr)
		for j in range(0, len(ix), bs):
			ids = ix[j : j + bs]
			x, h = intervals([boxes[i] for i in ids])
			d = make(x, h, op, CHART_TERMS[op], 24)
			d = adapt(squeeze_steps(d, op, repeat), up)
			p0 = mapping(net, d)
			m = packmodel(d, op)
			pc = FastPre(m) if lev else None
			p = decode_field(m, p0, pc, STAGES[pr][:lev], **fixed(sd))
			out = check_field(m, p, tab)
			assert out.shape == ids.shape and (out > 0).all(), (op, k, ids, out)
			low = min(low, out.min())
	return low


from bisect import bisect_right
from hashlib import sha256

class Symbols:
	def __init__(self, data):
		self.state = int.from_bytes(data[:4], "little")
		self.data = iter(data[4:])

	def read(self, cdf):
		x = self.state & 4095
		j = bisect_right(cdf, x)
		lo = cdf[j - 1] if j else 0
		n = (cdf[j] - lo)*(self.state >> 12) + x - lo
		while n < 2**23:
			n = 256*n + next(self.data)
		self.state = n
		return j

	def finish(self):
		assert self.state == 2**23 and next(self.data, None) is None

# Predict coding probabilities, not inclusion or exclusion.
def forecast(p, x, h):
	v = np.abs(monom(x)@p.T)
	i, k = np.nonzero(v > 1.0 + 1.0e-11)
	n = len(i)
	q = p[k].reshape(n, 4, 4, 4)
	for j in range(3):
		a = np.zeros((n, 4, 4))
		a[:, 0, 0] = 1.0
		a[:, 0, 1:] = x[i, j::3]
		a[:, 1:, 1:] = h[i, j::3, None]*np.eye(3)
		q = (a@Tpose(q.reshape(n, 16, 4))).reshape(n, 4, 4, 4)
	q = np.abs(q.reshape(n, 64))
	r = 1.0 - q[:, 0] + q[:, 1:].sum(1)
	delta = q[:, [1, 4, 16, 2, 8, 32, 3, 12, 48]]
	frac = np.maximum(0.0, 1.0 - r[:, None]/np.maximum(2.0*delta, 1.0e-8)).sum(1)
	sc = np.zeros_like(v)
	sc[i, k] = np.rint(np.minimum(2.0, frac)*1.0e7)
	return (
		np.searchsorted([1, 400000, 1000000, 10000000], sc.max(1), side="right"),
		sc.argmax(1),
		v.max(1),
		(v > 1.0 + 1.0e-11).sum(1),
	)

def weights(data, width=12):
	f = io.BytesIO(data)

	def layer(n, k):
		return np.frombuffer(f.read(2*n*k), "<f2").astype(float).reshape(n, k)

	a = [(layer(n, width), layer(1, width), layer(width, k), layer(1, k)) for n, k in [(14, 1), (15, 3)]]
	assert not f.read(1)
	return a

def frequencies(net, x, h, o, v, nv):
	n = len(x)
	uv, _, _ = frame(x, h, np.full(n, o))
	u, vv = uv[:, 0, 0], uv[:, 1, 0]
	eu = E@u
	e2 = (eu*eu).sum(2)
	scales = np.sqrt(np.repeat([[1/3, 6/7, 2], [3/7, 5/7, 5/7]][o], 3))
	w = h*scales
	width = np.log2(np.maximum(np.linalg.norm(w, axis=1)/3.0, 1.0e-10))
	ordinary = width < np.log2(0.049)
	j = np.rint(e2*1.0e10).argmin(1)
	ev = (E@vv)[np.arange(n), j]
	grad = uv[:, 1, 1:]@ev[:, None, :, None]
	tmp = (grad*grad).sum((2, 3))
	gu = E@uv[:, 0, 1:]
	delta = (gu*gu).sum(-1)
	prod = (gu*eu[:, None]).sum(-1)

	def norm(w):
		return w/np.maximum(np.abs(w).max(1, keepdims=True), 1.0e-20)

	a = norm((delta*((e2 + 0.04) ** -2)[:, None]).sum(2))
	b = norm(np.abs((prod*((e2 + 0.15) ** -1.5 - 1.0)[:, None]).sum(2)))
	g = np.stack([norm(w), norm(tmp), a, b], axis=2)
	s = np.column_stack(
		[
			np.full(n, o),
			width.clip(-9.0, -1.0),
			ordinary,
			np.log2(np.maximum(e2.min(1), 0.0001)).clip(-10.0, 10.0),
			np.log2(np.maximum(tmp.max(1), 1.0e-10)).clip(-20.0, 8.0),
			v.clip(0.0, 3.0),
			np.log(1.0 + nv),
		]
	)
	m = np.eye(3)[np.arange(9) // 3]
	z = np.concatenate([g, np.broadcast_to(m, (n, 9, 3)), np.broadcast_to(s[:, None, :], (n, 9, 7))], 2)
	t = np.column_stack([s, g.mean(1), g.std(1)])

	def scores(x, op):
		p, q, r, b = net[op]
		a = x@p + q
		return (a/(1.0 + np.exp(-a.clip(-30.0, 30.0))))@r + b

	y = np.column_stack([scores(z, 0).reshape(n, 9), scores(t, 1)])
	z = np.rint((y - y.max(1, keepdims=True))*4.0).clip(-60.0, 0.0)
	u = np.rint(np.exp(z*0.25)*1.0e7).cumsum(1)
	cdf = np.rint((4096 - 12)*u/u[:, -1:]) + np.arange(1, 13)
	return cdf.astype(int).tolist(), ordinary.tolist()

# Cumulative frequencies of no cut, a prescribed trim, a determinant
# exclusion, or one of these two with a separate literal index.
CUT_CDF = [
	[4091, 4092, 4093, 4095, 4096],
	[3950, 4085, 4086, 4095, 4096],
	[162, 4020, 4021, 4095, 4096],
	[234, 3973, 3974, 4095, 4096],
	[31, 2717, 3340, 3904, 4096],
]

# Read the fixed split and leaf symbols in breadth-first order. The
# frequencies have no authority over the geometry. Every branch is either
# split, removed by a proved inequality, or passed to a leaf check.
def cover(op, net, src, literal, zones):
	p = POLYS[op].astype(float)/D
	p[:105] *= np.sqrt(7.0)
	p[105] = 0.0
	if op:
		level = [([0]*3 + [-3*Q // 2]*6, [Q]*3 + [2*Q]*6, 1)]
	else:
		level = [([0]*3 + [-5*Q // 2]*3 + [-2*Q]*3, [Q]*3 + [5*Q // 2]*3 + [2*Q]*3, 1)]
	raw = {}
	roots = set()
	counts = Counter()
	force = {13: [], 16: []}
	separate = []
	intersect = contract if op else restrict
	for depth in range(241):
		if not level:
			break
		todo = []
		counts["nodes"] += len(level)
		for l, h, j in level:
			raw[j] = bytearray()
			if intersect(l, h):
				todo.append((l, h, j))
			else:
				counts["simple"] += 1
				raw[j].append(9)
		level = []
		# Up to six determinant restrictions before decoding the next symbol.
		for t in range(7):
			more = []
			for i in range(0, len(todo), 256):
				rows = todo[i : i + 256]
				x, h = intervals([(l, u) for l, u, j in rows])
				k0, k1, v, nv = forecast(p, x, h)
				active = []
				for r, (l, u, j) in enumerate(rows):
					tag = src.read(CUT_CDF[k0[r]]) if t < 6 else 0
					if tag == 0:
						active.append(r)
						continue
					k = next(literal) if tag >= 3 else int(k1[r])
					assert k < 210
					keep = tag % 2
					raw[j].extend([14 if keep else 10, k])
					assert trim(l, u, POLYS[op], k, op) == bool(keep)
					if keep:
						more.append((l, u, j))
						counts["trim"] += 1
					else:
						counts["determinant"] += 1
				if not active:
					continue
				cd, ord0 = frequencies(net, x[active], h[active], op, v[active], nv[active])
				for r, f, o in zip(active, cd, ord0):
					l, u, j = rows[r]
					tag = src.read(f)
					if tag < 9:
						raw[j].append(tag)
						a = u.copy()
						b = l.copy()
						a[tag] = b[tag] = (l[tag] + u[tag]) // 2
						assert l[tag] < a[tag] < u[tag]
						level.extend([(l, a, 2*j), (b, u, 2*j + 1)])
					elif tag == 9:
						kind = 13 if o and src.read([4007, 4096]) == 0 else 16
						raw[j].append(kind)
						force[kind].append((j, l, u))
						counts["ordinary" if kind == 13 else "mixed"] += 1
					elif tag == 10:
						raw[j].append(11)
						separate.append((l, u))
						counts["separation"] += 1
					else:
						assert tag == 11
						index = next(literal)
						raw[j].extend([12, index])
						k, b, c, w = zones[index]
						assert b == op
						if op:
							l, u = collapse(l, u)
						assert all(
							(T*a - Q*y)*10**6 >= -T*Q*d and (T*z - Q*y)*10**6 <= T*Q*d
							for a, z, y, d in zip(l, u, c, w)
						)
						roots.add(k)
						counts["local"] += 1
			todo = more
	assert not todo and not level
	src.finish()
	assert next(literal, None) is None
	leaves = sum(counts[k] for k in ("simple", "determinant", "local", "separation", "mixed", "ordinary"))
	assert 2*leaves == counts["nodes"] + 1

	# In left-to-right order, check data integrity and attach the fields.
	def key(j):
		return j << (241 - j.bit_length()), j

	data = b"".join(raw[j] for j in sorted(raw, key=key))
	assert sha256(data).hexdigest() == TREE_HASH[op]

	def boxes(kind):
		return [(l, u) for j, l, u in sorted(force[kind], key=lambda t: key(t[0]))]

	pairtest(op, separate)
	print("Chart", op, dict(counts), "depth", depth - 1, flush=True)
	return leaves, roots, boxes(13), boxes(16)


TREE_HASH = [
	"391de20614ced6cc3941cb29e9a7672464161a8895612810f09f1fb2bd8d32ac",
	"331b4820cbeb9d2baef530777743b77b235bb12916bce8e2c63bc3352463faa8",
]

def mixed_symbols(hist, data, n):
	tags, counts = np.frombuffer(hist, "<u2").reshape(-1, 2).T
	assert counts.sum() == n
	z = np.rint((4096 - len(tags))*counts.cumsum()/n) + np.arange(1, len(tags) + 1)
	cdf = z.astype(int).tolist()
	stream = Symbols(data)
	ix = [stream.read(cdf) for _ in range(n)]
	stream.finish()
	assert np.array_equal(np.bincount(ix, minlength=len(tags)), counts)
	return tags[ix]

def proof(encoded):

	t0 = perf_counter()
	stream = io.BytesIO(lzma.decompress(base64.b85decode(encoded)))

	def record():
		(n,) = struct.unpack("<I", stream.read(4))
		v = stream.read(n)
		assert len(v) == n
		return v

	ROOTS[:] = unpack_roots(record())
	stats = weights(record())
	net = unpack(record(), record(), record())
	tab = Table()
	zones = local_checks()
	print("Verified 20 distinct roots and 36 neighborhoods.", flush=True)
	count = 0
	roots = set()
	for op in range(2):
		leaves, seen, small, mixed = cover(op, stats, Symbols(record()), iter(record()), zones)
		count += leaves
		roots.update(seen)

		a = np.frombuffer(record(), "<i2")
		extra = np.frombuffer(record(), "<i4").reshape(-1, 48)
		b = mixed_symbols(record(), record(), len(mixed))
		sm = ordinary_check(op, small, a, extra, tab)
		mm = mixed_check(op, mixed, b, tab, net)
		print("Minimum margins", sm, mm, "elapsed", round(perf_counter() - t0, 1), flush=True)
	assert not stream.read(1)
	assert roots == set(range(20))
	print("Checked", count, "leaves.")
	print('{"interval": ["20", "20"]}')


CERTIFICATE=b"""
{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;S5Oc|6Kq?2Rs-IJRYT0j|LegDWM_#I#~1pn?%Dg+Z@>{%r3^H1^Ae{3bx$zYx%MYwL$*me*q7u4j`dq$#-`$<mL
D4C*o)xvavbDZBFXB@1qw9vXXU`Wr-y`y;n=z40&b7R<5yafgR-dH#H^=eoz1=A*BHy!~RoJY3`d)K?uQ}Pw>WkFjvizv{Pdm^Q$`sg<9xcrY%V+;F2dQj
ipznlr$pvLJqjtQi~=J`I7n4&8Z$FdNr^3=v$eaO^7ap+Q`}Fa@+?Q2iAK80l{4T4z-#l7XgE;sC#R1%fJBq_tbuFCgaS-lpxG_miaG}__UL5C&8}m(G+%
W!QtU5qO$d19fqITICoUBBuM@f7dSboO;QcLV3dtsDVuN2HTq(7)%nQ#<hB(OtwiS_QuZD%B>vp`LTf3lz;Npg1y<(M8cULTdG7F+Xyj{bsjP~8uGNj;^M
+?mI0hEMDu#s34^W{0#83J2wGnxtCI>q6c=F7P6y|5I7UN_7s2?W%CNt{w)h4)FdfxtmXJxVlvx;PY$+cGwb!st4!tk4c`fPd;Y(HjVXt_8te3h0Yx&=%6
`0JX1Zy<C|*LX=$cXD6j_l;t3-BjXH_fF7JNTUO(UBST~Ub<iJomo*jo@PPB(sy}ltXEh5G-8JN4Q{(?z601``t*oI_qLgPj5#Kl&V%^a=U~)Qq1_7tuc{
g(m!E3$<yogH8+<-yn&4a$jX8WbQb8~o3ZW5T9y~c%dpIJJ4}DGzQW5?S`ED{6QpT{jrZZK%Arip5<g08S3Q_T#VuD}mTd=#at2WYR4yXBsUKV)7LPX%N8
pNBd0K8J~h-rqh4J{Y`l1IGVPbl0x13;^XsA5U6*-P&@T6eg^7XEikc-R+51xy?4Gfa1Q>O6ZoG{?$O)T%_<yVj4(Sjpi)^XCKr+Jz8~JVtFV@y*N_eO!#
xBGUFh>3a_Je^p?fU(SIn7Gvz77Q@A$#uz~!wnbX!-Wb9f4JLfH*=7tvXM!9w{RSo4Y_}R@rv}|O?;<&4dhqm>9Mpd6mvyT_Ze4iXQf5=LVQinA!v|;An}
EJTO^{e5@}*ZC7uM~IY>(i4vX{?OGO`!eqPxXw#1T3bZXeYm36S5#*g)9iypFE^Jau$uQC#?opugtkcFQ%^8T0KvQ!sZD-J!O_D+^_Wai;3oqUY)Ypbmw<
9&wC8q`8kJhoTBk+=Edj8b&8_2M7wF4v<qL9*T+1tqh$uwFws5FQIAefUeYRH5){LpXN`?4FG;#F3quA2r;NaKL&QLO4MPO8@I4Jtx@TLV62tJKBz9{m<^
b!?Oi(4^Ojzk+Mtf#>D_O}A0q**fmp^rmVO~#FK&A0kD54-wTR>NkM{=n9ifhyaaf^1lw7*k%r$$+_sPHjO)7@%z4~agdPI3{o>8dEB20F*va9ZaB!6Z~k
p49)QoNTy(fh5x@$aptv8N4SE@HqD)QIvgZK#;2y1W|pi5>O~S@FC+%vZXYUejvqloj+`WzseBY2PNl(eLt_mXhE1Um7dg>#k+AlkPEo+3&+{(yxt0*hq#
U@df;f8Rx02trVFpA%zOKF7;Z&A*WlNTiy~MUyZUYb0S|X4yOLWoyrNT*5!5?s%<5z8SHdEs1#P&^FK4RNMD^Z@)wfMl#24j_nW2%y9q)qb#ca*hB%nD6I
?CFh1Ehl2UHRxl9rJ=j7;pz0IflG;q{th5@2d?!CYq9+$PMXk7g{|{9Tx$%cvSk@sfxHVdUX8N4AyNnkTi|4VX<Jvid{;?6=I)gIl+^3}>t$K6A>8;NxsP
c)%~HfJ1T^DN7EwpwQ-_xhE+X@O5@hVK((1*8HkMaRX-Q%#{nl41SL)Yodn>KbJpgX)YBcj3<jWSIep<rMuhq@Yi}hYw|yn@dbP1hNl3Wx8Dmv?L!pKO2B
3AV<2&LL`+22h9%L{C{|~Ffdp2O`9esjEjwEQB6sh3k)$PtP<i7_5#im`tP^<7tv|*d-001DxcO;Y-#V5*s4jjhT!a!EEWo1$YK1XKM2G*KiC;K~6SJ%=H
$AB*?6P{VuXs>f_`UL!<C-^x7<z|G=t#Z&{EK#^xsM#q;hZ#AMzyTFrC9)1T7h*2C##;xf81~r$ia38x&AnJFiP~$8oA9ojLRXVJdw)$Sn33+qaB8POA$r
nu@NxD3hC!hoH@IF=*zBo?VE#5p`0up-E=QTVUw;Z;uOvx`Yt5^mEySoSGi3QI`3tXdSI-f!{197;hTmsgW9MF5uRPvO?kcGArA$ydH}LIYm|Zs8;inb`)
7Ssp+iRrgKr1Izk*IPS$_ep_$$2NfS5XIqyw$g4mJNdg#oc+RYA=7q?CRjy$vq2*KF4{50O!OQro$kh5;2}k$}u<T3E1Olq)UmJ3z%^tasV|lF_00iy!|Q
(}#uVsdmDwKgs4UgQTwQ`mtu}4flT$sh{D|<gGrAc({eKO)p47u+SB;eRoNNUxV%1|3@yqJp8xd>kj>@*3%!+<hDE~#xWy`kwLG$0vF&}+sDH;x~<=Mld=
u6Xp;>|VF~CQO~s!miIo8ZktlRXz-&4hWxN6mDj|&4TPp=>g1Gz#j~`|AN51HVFCS&niS(s8c~Z;DaK_tgZMh2%xsAywe;{+SZcYs!c%4p(TKl1YiNSx3g
Q!(_iWcTK;ttRAT-W;J7m`p>r9O3e(@do|A3yiX$T<m?CL1PgIZ0t&(}i&*HQVw}qi<hw1XGruGq4vl^l(YGZjjhWPlG|o$%%ks)i2q<qHV*$bEWtPvSB7
v5c_=x`9j1=E6ZOIe{$U96iSP&#XIftpH$kf3x6U;y*R={ZYY)>7GEhV(w{ypqa4LoQ-n2HGVD#;Kbc1l8(-`IugjoK#R$+vb2O=Wm|9%z*GFtXTsVDMrb
kj-5~y^hKm4I~jCvz3Hkv89oHl6aSEDDfRHM~L)!a-6jIYMDz=0CQngb+pKL|x)@Zv}tDNDJ(I5e1bD><WPXc#@^!l)Pj`WA-V3AC*XgS+T-U#Bp{Th;pZ
0>RJ_Dt6F>QUYzI$Pl166H4&m`~vR7VO+9j-spufX)erWz&H2pxiOJ+p->pb;mb5%$r@RV<X=oehyG*(D{Tep^IE~WRj<+9<r+kQ3@M$tSQk!je4g73Ic;
%a3lLV_uG)cDJ=vv{<EIuB_b*Xd%``(**_N9K#Nek}t3s?q4gXgi0&}Ph7fjlVoym*$3e|~uQW!cqYqamq(hT!r;izwjzs|WSlG@<}8T84<r=vrfZPFuby
9n9(YxXu4e-|-2Gj$<FK%NApyh)hvMj^kXB}$Y;^JM4<O7%84KupFh0<Soy!+V58IY+i;qRMvGkgM>s-`R-d*SjyQA!8>wd{tK#-PfkA#U2c(mwG-3yu!t
KG-MyRX1UKnvgY=eqm(f$5n!v7V^UH=o2*<wdmA%1aIV}MVdj>*Pi+^>JMIWTu~zT-3;@xoHhJoz@u8GHfuR$x@W8f~J{PDes7dc#*<k+B!#g9VPjGg0dW
bmqdd#V2nIQo3c-gGdQH%#IAnO(7@(D3bm8H9H3&i9*?nj!e_6dDQaIat%BEU~G3<4p!jn&x*i#iJ=4~xy-M-{nOl0IkV5a+S7dNB>cSj|*6s>~?SE_B+M
t$-6+N_W_HaR%sskhP2xWvK|_M<nb9u9UfPr&rw!zlHOb*7R7xr9y$2e$?H_lHhHoO!i&yRw(_r*D2Y{cFEU`1L<M$Z5(L%I6EQn`^AD`+K|O=p3dW^Pp*
_bBUBf=foln-mhQi}+aW)@VmT&hV4R|jPyvvpby$0Wyl8jxFsBa;-T%|sLOSUy>c^p7AQ{I`LO(zelhI>h@|u~cd;v5w1dvqMRO)Ojs_pm2H0Rc;Nft6Qq
<G~0OUfP~opK%zs%Svm3CSh57b&n&TQcaKIBSlKZs}7Ox3Dhj`V%%A-xhZPLe7q+joKqNLy8_5(g?L2)S~Ymxjx4`e<aq&VNLL8`4aAQ)vddNTIV>9RiS~
{8*PJ!z@977*6JT-D1S+kdTDcMT=qd%UDWAf)&;wBZKS5{cTu)AL@6W1d@m2kD=G~>-o>>$&^R5)Aym1@Zlas8v~ux^{QOVwog+~6nxSNWAYgw&7_x>m?+
M`-rOXXt2;W<5Kh~xw!(W%KYE3{Vy|0f8z6$XcWkgRov&a=m4dtbXG<3P@>S~GX*>4Xa!zT>HB6*8OHwlDlMSsNSV9bX65t|cZ=f!$kv_kKpt{$DS5t(QE
J#(WCZUA-9Y@KN~g|Hy$^b7k^kWnC^CF}H<*-Knu?nhJINzyBFY)*!7)h&Hl!guXeX7Pd`TfG!!$eC<oW%3;9xJ^f)=B}#rDR=X&UGb2AwdC|*w(&t5i3P
FP@K1BZWD`L<|3hE#OIsN`By$LoNFGfQTnR`6!k;M<OcVo4oM)xvPLPLmuokQtS5v04HQSlJTOFX?rmei=nMzF4NmJ$sXMj$>PoVw)6N?wwD-Eplvrl1qF
G_k#yjx%PH4?1jUCdHlxOVOhwX51e<KF5JLAmuv^xM9(hBipB+%ofR*Hwusf4XF51f)~!{0{CBUCgS<Q=`&VWjkB@!Dt-@bd(Ukv$dgytw*Pq|9dzkDsg1
F3CwCmFT~!OvWR1V@<FqU5S=q7dQCw|JU=<U9Amd}54E;NGE=9x?s{GMaqohF#SIZDkC>5ENnBL*WoK0NhZKOw(k3*PxaMAHs?_~;uR>as3Y}LMS1)Up+;
Ap<{pB~?O5=JinI(T+uFW%p(eVnhc8~`HXp_~e*-+wwwhIt}hVpxU<zNBq(BcIJ)RQ11hC&w3b(%dSA9W5Dzr53sOwQk8B$=9p>6qkNGbB6FEx$o7#ng-z
Fzqg6<qP?@I6Tciv=&+d3(1tlG4&Ov11(=Q%F;+K0rx+nQiSaf>60_6298|*ob)|Q=ykvo1kBMYie{%kP&~#~wm1P*rVz9RciyJ7{!{xDlm1eby(zI>aj?
4T5`k%{r8HYmaDfE@I-$Ye6`I$(0ln(S<;-kWov|*~5<U9lD}+J#c(LogMfcD7Q>xp45%_r{c6gh(59JD(i#N9&%+?K`A`Diw>@Rgv2>&Pt>9i${#cVk&k
Qo!{y)YaTat@&=`{B@-=4oOXfH?(HQ=_jjgG%$q?2a<pFroG8p))pg2tKORU8;jsc=<S6@BJ`2DA@YTywFO$@WKVqn1SJ(aEAQ0Q&AXM4;7*gVENnMsT1q
2?ViGYgi*wVeQ43?=}6pQ^`iIOiidvo&RZ(im2z<-aSmlYb6C5CQH8q}%t7N&mTgmlDV2Rr8a;v8-yaJK*T>`!^{53c#PF?f!=F4G^CQ|sWi@bCZ&8I?bj
ZdV#1hAD2puwrnPIA>!;7|^d7gGku7iXJ<0{fxymjXngdVg1Rh9XRC?)EP3-cycZHsZ2kR{3RTzEJFxYgY5>!=R%MnL#>&LF$HtndX(F}_%58F@cT0%Y9E
=Tgo8L%h9;MQhaw2O61cUIVn!*<@_;z*;*WBGq>#vg4RQeh2{2g`@5`a#Au!7bbJs666YuKtimwB*-z>{SNyZN}kQmx+pc<U-IE~{?GpOB^Adt`Ur2ce)W
-b(&`w7ikMhBT*{gXHSQ1aS7wukWu@)88#rDIN<D0(Yl#!I>WBTl-=9kGl#oBXpf%`FXtMN_{l_7K{lcBqbKlzwfV)!Q_m`Qe(u|Lr{AWR?8TVoYpN4~e%
&;?T&*L$K*$B@zF&=7_NEke#h)@Jlx~DVGvuFYJ@fBIRiQ73!4MuDlX0Q4YO@$Pu%b67xI}5wUmJOwztwpQ)^(MA~mAB9O^kz#{w_5Zv*?BIFlDwkbqXMH
KfJbfEGyIjd1I9*iYg2p)?YQh;yXgWwblqzavw<}RLz1C*)axGHP*Zn|PnJ_}Z%vf0jh|^NtH~focGw?L%!xC8xs*q{N#$(EeJ_kMol#p~aKX3YbylVoW<
M)4m<S`ku2RM{re?Ukqhn0pqgD0Eygo|&?`EIcbFNlr*ck<16+5JEl+P=I7KPbXT8*3$b$2*0%uYFtkvIry8~&K!mR|z~u4oABzp(1K%}g1Mb?5O$Mn9gP
kkSL?LHb?*A09b>9*l9bQ^xU!Jv!FMMz%hEiS~@mSVAZbbwI;?oNSLpK5uZvzf8SrrZfi$%HMKUV5+u8C5sp^(F+LA`^FeUrY+-z(&aWcKW3HBuhX!aMKv
&2$$hb(Lh6qwtl9X&7vY}AZ3&q3MsUD2+uWBIHrNBQxp_BEN->Ii>d%tCEQ|jyWzGveTa(0ypQE0=e1f8lo<}T-^@fpy$@hd>{}X6b%pR}E3Q@`f6<TPfP
;Z>Sff4i!t1(zJ{^!Z+9HH+1TZ~j1J4>oSrOS>XvU!K{r^n)5ic9QyLD`L!{F!+d12lytt|bujR78cW=1{9@w@{qR_>3*Sye!lA*Dq+bL?->KrVP)VW-jT
FzG7D`rs8=3VQ(e}?BXEp;5;@FSkfe0^L~49Ne_FyP#3yNN&3Qk{qRN;jtg`E)48TbH7D$k8wRnITz!eKAKM5OCM9|qzKlQ#_?ai&GgV*@%!dGt+o<P4>g
GYZVJyw+=>#CIEK)8+FS4-QcKlwHN|Pjvg(-JXdo6o9;DwAk*q?Z8qwbM1Er)ISdqS>Fl^cg2@&$mu*BtZWznW_img_YK<4O9@(CRuC@54EnAtAk?!T>o0
!l#XvG}Zx(Pp93Tug`^J&u75n#mW30%@_|H@og_x(SQr2caMH;%H^hUsAf)w%Q%X*_-Cp1Wffuld4<Q~?k4*$LN!=%!KDK_zTYK3i5pfp<e%`+(a1-M2fm
Jq3HVYe!xmE$x578obn(D-iW0L6KhDilU{IEh@Cfgx7^r?35cneG$(X3cC+w`Nd#9J}SkQt^ZFue-+wz{FTAV|gn^q!S(teCYvxFM=Q$zFLP5Jl!ax>?<y
%5QU5lHDP;uox{p+M@|{2EQaluk+8l4m&=L(-%@ZZt!)R{S0-Fe+q3j%NVdWsKZuE2VLlrV@Rs{1B-9mUH-k)ZwhZ<Pb2H{CXap?;1~Me`L0^$&9cgMZ#!
}GMw3)_3lrQm((L@@RcSufUlS_@@dm^Bh={LgYa-4pMJ>Gm<rM%LNwF;xU|RNP{lzX01^=)|Hd<ob(#iSmV`xM3aGiA9%%`%E0QXftrCH5)b&44U&=9su3
&=$aUio0?!Qd#a9>H+(4J8&y>|s^r<C&KnZHoo3E`Vr%8{mC#Vq-Uflt;sh9}ltiX?g;p<qoy+lGS1BUhf*L8PpXG6IhDAMgTFxsMLy2*ibJ4-l)go$t1M
OGBmgJCZ)+L)QV#sooN#t+I896@MJ<=R)4u2V#Hl*R7r~QdfR@aazbzcL&DLu6`Oy#K)EoUVV;tzq8+YB=NH|dv3aB{py%!tl$!MiM-yIaFz`m&Tbc{$m5
DyA(;nEsGv<T2Rv4;*`Jq`ZrqNId>M&(Ez@hH7|ZReF3s%|l9A&l=6fxC>ZRwzqaK~#eNT8jc|e@k3>Zrw*D@_G2t+K_>23uDFVTHz1K+EsPunfKM@$eux
vm<SKlB{=P?}R!XyNQke5ipZV`Jb9z;xAs!o=ltWp~0%`n-UlC!9Dtp9NB0#KkaJHAm~kMx(+5M(ve{gg0bF@>3#Yn=13FQ{?@9zZf>|H4hD%Ib3MyU;8F
m`=Yv<0eK@a%-|szdhyyV?ynvyX$K%!fQDd!tEE=cElfdk_pGn91qfQF7eZ!_evQ5&pJE1c%c9z}ZSQzfhF||vQiYD8wV#d4k)>S0zXpUT{&vu0=%(rcUb
kov6^MpcJrh*`+yM^c6h#Q5Wrr#_UybTwd@pbe@T`BBUpKLrrP2DweDXA5AxF@nIn%RIR$;18=%6$k0@a?se*<Zc9h!)H<2*BZAE#<m;ux#Vn{d7ihVKSt
_^~6<dKHI&P~Jc!Rz%C*EC-7;!UGG1@DOiI+PI6F)=9NA@csKC1QJ$BL$5BP(iz~*dlT6S9NYrm_&VIbl=AK`m5(p3NESG!VPT0c$6JP)0}t-=D8)mPVv@
q~ph{MxSls>-XD4nFu-x~>_eg*DI5$v=yvWy6%YLqU<IVWoFjBlxp@)`nnX3Z{OLEhB+RzuO+Jzc9&<e!usrpT6Q(L4;!H3u;@<zt<eG%#+J@U%>iA9~jB
!W&UB}Tf`OoS-V-x9HjY3Dge-p1fO#<m$j{!=BnJ5OkRD(UWsEow5*cF&FITz9DuVYm+5uHFz1#d2}A(ACCpqVtL0wa+Jy10kjxkc<@wF~Jfq@0QQTO6nW
mK2T&KGBD%kq*#84KQVo^!;+UjJj>8U#~Gmm@Idx&suyOu8CT6qeQL}5^3j;jVZrYXDa$9*#dK}))pf8NQc=HP@<wpD7d?0tYaC%uE2i6$lPkK?1B6wvEc
=EBfz#jHO+5IH>R0r^5lYFo>i_?WG%#UQ?dKbD$;njjCLyxjKtDOu(FNaymW5yv^6)3Vi;Ai=NfqS0LEdaeWtCIB)lL-N<(eAH)d(Eic7r1W!E$G(eodgQ
Dkxo-49mj%L|{`%aQT<R4C&07>4#%tB|A+D2%*(q)RKt$Q@pc-ye>3rBaES)|H4D<?#-H&o@Fgv-S>&HlNg>DdD!(}v?K6Q_y(!uyXsC)AICs!7BiicCuN
~jFOb_iHEm1w4)oFrKx4H31Blp55`LxGfrrSVqe3{AXo!Y}pv)$y-ckc~fKr1sYOHbaRQn3p9zF?)ar%j2F|qL9x_zUtiQ$m?c_}?Dd)b<3$gO;Yoe5I>%
p=_EZSgwvyjaUVQ;f0Txmd6(BMbn!L45o#76b2ST5J`#3_3m{-8-+GlF?FXxA>ynCOT!M&sbO=a-+6VE|n)fX=Mw@Qe%m>^itSOw^(Pm&~nq}EGtC5;x#o
fOARdZDGN^jUF9;@v_8$9Ufgr1;R$YE`7TbTZDVy3s*fp{hq|u|;#@L9CV4~-z6lRxKyd^OG@?X-4CkQ;{Lo-(rIF20H%>_ZyZu1vz&*7jU<y(KIU)Tm0B
P{ZY6rL3pFOSgH<fA5Aq<YfwuB06|5!=%c0dYgtff0jdsX{yGbV3Hg!|bUf5Pndz~SX|-7?Q2jt%MT;c+x=vXKSUv5$a@Ll_l@lWod?G7ku;aJN+sc*!+n
lcWus=t6j|v6*_zH11OBYR$L9E1AYTs#<>#C$j0?7J2O5=4Ggse;*D_5W-D?cgx7R&TqZxZ<IX!!5eb#%7-4gom4$SdT!COH(!>Efu8&^UOKAdY~$j&(;7
A%!8L?)>>}bHO}M((3v{His<q}vW>|Ol|0O!yiz8$8M8Z(CeO>f)`=z$K+VhNPh8X*DzU<9!b5*RM%cyLGy=tTp95R=2QqD_GG(n+ktq4XRm4BTw>P(WTE
>%Y(?RZ<29#IL)VU?!Q7D^cxR)p8%ceEN)68<TF3%ZE(^I8j`x)aK`%t7yhZ};|o>d7f^Cs)Fi5JFw~4o`Ir!Z*SvShEJ%Vrc1X@A)#?wPQ{6E9`v-Tb%$
ewrbA-uJBt0%0pA7>;dBOFE_P^+?Ldbk9sXCCE!b$RCbio8}bV3v27TQtoUD5nL3Y`8Yy0#&~<sAT?Ba{UH^z9Zasw>U;TweJ<2UWMsrmfW=!1pm|KV9K{
E#uA@kwyLYOG|UBPYq2PrDbmTXF`Cob2LTwD@<I~uI)8%^7M#<RY<9fR}DQVs&(DzR<!U+5ia^mOqQXkF&ggteSS#u7e3CfR&}IVbYK5Rr>%JP<Lww3dMY
Fgb68S3~>%m5G8y7w~kc44(6_ts)!UucPp9-*Ezs%&KRhZ#dW#w*3_U9$~vHIr6{4Fyaia(;Wm%8``QSn)5+$FJcrkS-rLNhP#-DR$%YPFbVi5N3-uO+sD
|Z`LZhL;+BQ=)JC7F{s`bd0kZ1=<Ro+SS(jwg6@1|H^Imhmx0tUt-;BWie}_w~N7V{~z|pM=L@2phG<y47r$g(>IA=<ZMqu0a>uE2wJOccBi7bRZOkd^!a
JvT;9vf5pk*<wHSdq1%a22>dSzIpXe&;`<J=l`m_m{`cTi68BnpO+A?zhV7ntumCJ0mlxw&P%ENs{x%exuy&4Mt5mD=yPd;^)7s#rI7s-sM6x^*U1y1OhZ
mAJyvQfNbM#nsjVUad{PFz|F<Atu|e3*-w?UHl@nIZjWHSPr1tTpDM(fB)K%)&EO0e-nq(*oVxU8JLacX@ZsD6JSB99W@C4W;7jM$v(L`Ov)xU>>E7qdUV
{(~In~-5i_+US=fn|V$;`%l!U3n#<@XRg)R^zJ!u1y{O;nYKJ^2NaN`@<gkR$p3N%BT&LVnp11AXSL{2-*<I8mHngx-9T{O~Vvt5nr#wEN1SevBG+NlwIq
5;ECx6FO`T3L2cQYR+i}CsXvX!riAN8!9+8I49*(m10#?3bdF%VVt!MW_5TVxc+Gq=MChaVEC9aQ?G+@&Ogjr>Ne1usR4*z%4~u!?$J%_v<uvXd&3quN^z
B;<fm-cTPm$IK8pwsr@iG%gM`t|V7>iXI-US}&?uZv^nKDo9QYVLy-&KFzf|X+)v3o<refpJVcr1y1g9WKWwxOxtC&&n1*-sm8pon}w!-N`9Pr#*>qC)9m
lN@IF?Uf|OPT+~o_m&Zx}04?iB>^WB58jT?_^&!vUZVNr4@ksm=_UU0qp+6ZcKX`DK!bHfKvG54QWVO9PvE^7e0bl;AD7O-qtkw1rDs#A`|2y*lx%;dxWE
G=D?0~I+9|lR9+?6Mh6uaNxAq%kqQ|e5ye&$U_pF9`qzKNfh}_au3<#RNjpb@q6ru|xD%;tPyt|I#&HV5%)rx9kZ5OufgVv`jT~#er^!r1wGYU45v_vuZQ
D=H5f=IKf@C+>aWx{RTBLyu|I>a$cD#P>lwRQchyao2QbH`aW+9lH2ZqK~&<_;QM8&+5lj7shC-%BQoi{$2WR`qVBXzTmfUa2jLC+TE$@wm4ECW&(j0xJT
Tt<Yu>4KcU3~RW0Q_0LO59woFoez8_kv0x6)K%CJHC3@h9SVoWZ4U+<Z_Ls(XqcJ-l;4~Tf<K~e@$zLlMT`XA?;8>uY~!Y~2<yoS-0u#%8Dr0X5z-7*atl
atOYkD!Q{5wLYv+betWDO6)!COJC8&XxY(?8qh^SQ;G^S2U>BlpB?}ppCF1T!~v#u~5#B4}3Snj;NjYO6$7GNx<>5fi;Fx{O}{>BwmdX<Afp_Z?yLr4b)^
=0gO-}cpQq6?4}pxTGkG*k0hr}s-~gA{hL!bi(HHt<Gj7bky=!*^!8^|^JZt62>Z^N62yTSs*=ezLSAy`cL0$r3)J`b{#B^V2aPKG%t5M<LEgTPzU{^fih
Y<4Gm*&60Eup~(D<f8g7A2dl7Dz~{6dR+qZ*oV+|Ub*vx(tNRa|BCwJ(5_G((vTw||x)k4N;n*g{INNcp=Y4K@7GJ3{Y~L>I{fjFR)wJsSBK;5?lV0uJI$
Vp#o}@mwfd0jQtJS>_sO+XkCc7%w_BaoWwBwtbjYrZ=z|ED;v$b0#$ss*GB~K<t^qt0*tMi@Mmulbh0}EoFcHVeqkrhT$JL`xyV5WLkbF0&hWDr7S(3XeR
Fw@m*ZZGIla4^qs>d93lG*b2z$U%)P0Lc1{1zJz-n<rZ2yXvn@AOiWqPy$I|>2IEz6Dd*fh_8i+WgCl7)#82GP>Iit8BpGN^Da=v>ol1DLoEcGlf(5rrl?
RvH@oSQ3UWI?t*h>gTe?n|+0DH}RmG%H_8{QWZI<8#0QGWY(V~F$M|WXBi^mzIkIs?wQ0Pyx(kjQ+l!?$GWrRkCMK`}y=`88mV3gyL*P#3UM#Y3myOtDn+
gN!7h!ysf8-&Lo1D^e(2GKN_UdO|I?Z)VocQ0^9?~?JYS8D}8w<^5yv^F&`38=4UobScA4z*hMXhW~%(Og9_ot7<?7GLb&Tw2@)YOn1!R;*T>`z{+pPLy<
JN%XfO;SF&tZ-wi6@~7Z|P;oBD=H8ECu`z4ZKuhdIRBYl<v<Sr<U8D)<j?FSX2iiE1FnNz0aorK|0L8k|<+{gG+EQl)S+ttXAs33v%!G5#o0mPTw(RM5{V
<h9%*-VRnrE>WS|xk@b7A#NUAMB*Uj+0B!wNHQ;|UGp+HweAP{EX8mhFFXOwxArMnq|bR$dlAxW$R<4wjw_eE{YviBn1JKUhbr*wt27c|&X7rVBcajKok_
mCFKu(+$RmF6sf5B(Eaxrxv{W#B@MwO;i4AagYNT&e)*sFncRNh0YA7IJ7aqoK?@h#;w9M-p)~*1&EZla{+G~|7<Kst)GGKg+ck>vFhG<yqDQ`A<+OQKxb
~AxDNUO=K(>3dOM0q;_47W^TdA)@9sEyQ`>;Ae7YjKhEb~J=^~9XUJ7Lwezd>Sf8-QrBDI92VSf38`)1%36MkX+$ee373_8h3eHy;V(+@eE^OP=mNv9?>k
d}3dQl}oj#>(kB@KFd}sjF9!Khr#oS!2++n;?ykX(2^?f2{mK;Z1eQV*!eMxZGnAOrlG{lFgY&!WTr#+kC{=Qx(@A^0qR!ih=!NYLiNw*Q?{%dNsS2*|5=
k|J%vQ9y8KdLXJ>#A33g{6Ccj^@MA!3DNOCxE7XmF9`GJ;g+H#H{&OFyiJA>I=I3Vng^+Yn8T1>9%r<#5%!acWjpmdZ1Wt*|WAy${8o@SAqY!)Sb&$=HtY
H1cIFwQbn^O7gm1`VCF**<2bzI_>!;A4&E6CxByM9lgsewP^A$S&QS$&rFevL!HmgqT@#P`4UhIT-yMfP+|f)K(LQJ-Da?spTkQ#a28Dj69~Ux<&_X^4*b
MnB`+kTRxtV;TQYR8vY<G91(sb$WvML5Bm~HSRB{Y=8;WX6ubEK1#~QikFc3A`72OMvvw~>G<D?D6P#hUK!hv6ZGcs{&@UF>Z2xVG@(Wk`2`OorC4nY7|@
KNm8=~UfnH>j-bcmf_61n_PLplRSVfGdVE%PK@ozP8#-MdM1|gCX!21vxZPZ9`TCgpOBs9JN)SqHSNM3D0pY(56=Wo$ZXZtrojxI-`_N#t(%-jrJt#~x=V
Utt8OFa^@KB<z)Hz6F!&#E6VZ95-HrjCqa7yPpV`Fl6W&9zE<kxhrikMT@RZ<nksXvDlwfI`L`t4e9riV}6lnKiA~csF)2q>TJi7wvU<Gd_riOOZC3{zc1
lPcWy-?F{)D=mZnk%0X8=)i3VWo;P%<fg}8B-&P!)RVIGx^+`Tu*l$~)0=4n?j!ottS@xhdTgUBTMOc_Mw>&op(ygrdOW^=n-H3h_m@(w^&r=99jWm)4uz
JRS;IKBFUc_$>H}S`IRP~>=kluwniU>y!NfO;m^WLn959x!47>Yz~6j(pWk;`x)EYRsx@(O+1V*fS@?%-k5VoNO{q1rBB3{v2ZY8LkXF4it_`{3<v*oD~E
6}PUe_7!2h;5*9?;QE<og8{+m&C>SC;Se%mQyD4!W#lPXq<WIQT<#*UvMSnGGEQ9%POC52tW@G~=$@k)_>d=S&6=tO|G}#=2g$X0z4~@wyEt9}Res5BnOR
oQ_X|Ko@DK&{scD>NM-wjntbVeDTw4t!Lu;kI079(qw{zkop1@ba&)-DZff@Fsb`{K%5vZdk51{^-#p2UECY+Pl8VbS7DG;gTD_^Z;-SW*qsPtIrCQm0|(
C9N#%gE*KdTDGel@7=)<5y?r4fbxsd8mC|s~mjwLZiCiel~Qp(5vX&jgDHzYj1uo8#xt?|EG|eZl7tOV9ch>${b<-;UPvDOlSU12tUC$3XkyU-}T6ad)Fn
jjhMY&*8_#5iXm<ivv%r%bk#Y@XIONd1IAYU8#;&B&T_CyKm10E3|&F-U$fjNz^Vk<3kbuI->~dBaNM4KBXvxHbVZRwFmY`UrUMqBdBcvYV8UMTlhBreK(
7OBFYSY0hp6T>(FrZ75R`}_67%n%W7n!tx7N@lZWyz{SQ99V>i1SqVta7!g<4V=NI{#u>mDLo>Ru@};i}KU<kc%uM70wYU?{ksbxY#9%Z_B+6yaJm9DW!(
Fvp<CR*cSMQ3>sK$hXu=xS>?SEkp@Njoe@EVgiJx#99b;BbJWd;j=o<p;_HO_&(xh$oi(5WeNc>=AbVXK7?i9_tYP0sP_3T3s}&Y!yzV($#;Fhi}+712L|
e%-Jc^1rELAn`(hzX%@R8ik{&j-)F{v}R&_1t>I{)ipnV$e)_%zK@4);v0_<E>VP-fGoyokjz{WzB04r*rrAQiP?s6O;OKPnh2y>4lz5Iawh`uuJ+{pxSu
M7TY4U}Fi(Uj#WhVLt(_fx^sb}A}^+v4rzm||NwADn&(`Iq7!;D()E3(L=IsiZy(X%dBnVl0vgGz+1^X3$kHWM<jy{CS}}b1sm6QD--|yjrhKvU<+dIX{G
Yq-nsHW&{M7IpX<lXdn&cS>8b3J>pVBxoR%d4q}n?-$Z%H?7(Wb<GQaZio|}$KV?)E#}fs0DA*9INMwVkjE*vZEz+t64}j|(pTC#Wo9YeDNe(;LDow$OD&
;|bw7N|&EpZ3Q!eWQl#D*r9Ly3Um{5?&cI!FvQg`fSj7|E;Hncotc8Qf3mPOfW(KOuqw$~Ga$(?KH_CKtftdB$x|j(dof{CClJbv8#k4__u<yM_C44{KQ`
mvr$q_2>d&m|f3-g1Bgz5bo1yGjF<y_c1`>`*9Y1IHWuA=-2Z2^f1TibmHl_4(E{PW-D{ih(Rs#AgSxyTOF_Zq*!Bu&_;zC@G=5b2LHXs+x*<NfCO_^c8l
#2aD5KAK%zC?lMkL7LZjead*rBb0RAho5WLuWJ}W`$<D20QHgN<FjVr+K=)C`=8bmO=2PnGFO*M$?)icWaXWbT%R3F1TnYSj0_K>w{6uHGEGmyXIq~T~0R
(^G*$42r&gU8ebz||r(RZ}4r>@j}gKTcTSH~b?yiu_Q=>G$qw4{qczhM^=*?ZU;Fjja>EJZ>F$KotrCAQ1Xb>Rlfj=(xgoq8CcW(^$kNQWcR1BB!XH10*|
t<T49dq-daBz2KkOP9>J3@HX=VjgcuYGyx}r2*|vDU?7!M-giz9jAz?5WbnYHKjc~9j{jf0gs&a(&QYGwM?^WR2-X^R`N`{zU7vOUjV7$gtk<#e?Xhc3u!
V{D^D3TGU}=EaPQDJfFC6>cnAvb8Nr=*O&xo!8vE*wbUQwZasc4|F`k0bVI*I>fmgX`t>=v9fmY_OpA%#|?haAfw+<3VAO$18+z`UH(Nv$%z-iDYWOy;&E
Y>&1?Bk@03!Y)vu1bIR8#oAnWPnIoYB$Lr7o7@0Ufd9mHPd8Ke3k_8+8<^M{ln)KI%^E5!t<g#tVuC;HSpo6?AS2#p1@>T=!lHv2o=x7Ki&zMDY3U3Z<b5
O4sdQCT4apHgmb;E^lKpPA%YHcUxvxa;7Jgmdp^ey7+ijlp64T{2aiccAtOVKl?<6#8mmLcw_yNfpAbNBLi>t>;$2<Y5tz=0v@AFSqhE>gas^q5q(M0(1*
(&Pc&{Z&L;E=8U-+%7iOZ$&vZ8K11WkQBKp`+y>T*;}lOg9oGbAhfZBY7Ot^#Cr*T)KZjUT!*haA?N>yg8~#H9}m2&>BrmgYMB?R_*Zj91L5EU*+fj{Ak4
Ku}{{H;LA`%E|RIuA<&{WR*@Lk0M{LuMK}#i`Wy{rMOQ>|q37)7Blz3V4Rhl2H~xaT!tGd**P_|(pah1s))`5>#R?7?_mC1MP36z15ivJ9qr`>r!9|8~L&
vjZx>^Br$cuo^iHBmqs<hmg&6yF9A#0W<1fvy@1#8I1E{<m0;umSRRdm+a`Tud`2(6dc2KGnZ#G2aW)(Z5&!~thBLvB-browLtS1Q1VBE6||(QxE0gFwyG
5T<gjCAGR%i~lS287{t%+?sUo>0e^>3Fl*;1Cf$gBCXUPq!IXYEi$s7f>N)!o@^I;=feQ=WftYF{h0p;$UF@=F&dYdUL?RlWaw%by_BXe+k<E?q2JB|H&S
dWwi-ksjWvADtdJR%+^6DL<4Uj;p@kag)ba2C{yhf}@HM}lGn}}_zfug_a9<tt#Z>|LrcEZbVo)J-g0TU#6HaatU=o7^w8!3IA)xigzOg(fYE!we_f0G&(
vi{`8JGW|Ie@V7ZoW8OfNP046K0-W-Wq_eXZ$jD6yG2MA1hmtx8?~Ct?LcS#t_CT+d|p&rjesFtppXv;%hs0OQT+j2C5;CnVwu&-#>9FLlk1<2U^uJ8FqY
>JC_8`%Kcr89Bn%phf~5jEJO1Lju9aN0lW-t?RqH~)JyWmHbdZO?lERtB!JZP4<CT{t`@nf_5w(g^nT(qr4cJ%^w!VU>AVY8{oJQL$C;-g*=eD<N`$qe;7
yU%JoCzwH)b<h+*oSFvqk7Oi#0x6n-cv5a+r#lY%%U5nf~3$7_c0b;kd86GUZ52uhL!s(DO&74jn`2$EcrF?8J4RL*2F|CKSAbyN~vrvjSdHXh9Xxsu0kH
$!g`B7%@b9Nr(f_?*FGLyJfuXc}sO6?2Mt%&Y0yG0F!*b;1vA$bfQR#$=x%igItHr|Acg^xvJY-bU1O`wlt|0@B=u;2LDkyfTE9dA^M{5pkma`Jyl~!c0l
e8PeU21xR8TGuo55U>5}1#tB`9}mC3|T124cfJWC8IiTun&g}2yPsZbFdz)8wN&KnG1qS_`0;^yIYhuW`+gPKkL+aT(%n@;oCPSy*2*##d(>o-JC1Z$s)U
9o5k`0S57vGC^;Nu}7;eFYBMFAJ>aN>=Ce@ie08W&H8_>u<utPlh<9bQwf1Nv6Q-1(l6?O<VqpKc@WPp;5cH{X#qU&<y_-ge)NU68HDfAShCB%mV47vFEc
S+Emoi4IHx;ee&@#J{jKpvqpb)BsRY;$Ea32Q~PzY#f*HV1s>HaE$v?W0(sjY!A?CI2hLprpSY_yX8rMaQ9+;&zHCZXLNO~lX{pwri>zPS`RxnLnV%_JuT
OW`x5?UeqrugpES0OGZ1jVLpT#e1E8*zqHc0AEd{xqkGgDH6F1FVJ;SQ=2`!>Q39vzA1b}ZCy;2(K6CRi<sHqKfRM27Oz!slSf$=!&Qk=(s2Dvx*<s|dme
^w6;I8F65mo4XzQY(a7%LMLi*0!-UXbR9})U+4s=ovjCiTOQzmg0;7hIfwu0FPSqEBQ`9)PQ8$Q+qRjIIO&oj>317pFM69*$LF?+glSuJNP#MW(8<hvQbI
I~H@wS^C7&sk-e5B|U#jlN^;d%h5nh(ITOv(*m3?i}^-9LgWuAOPrIQxmJqRak+q6xRo~TTsHo!)>LM<N|Z|MP;L!bFu0CYlN2gg|lq(sD1hmX%{wkOzDG
DD#irJB&Z4zCNqa*t7JF_N(8ym)S;CJ?tUR^jZKE4aAHaTn`ZX|keJA>@qP)s42-2yQpR1auP@cchVJN{&w-E6=3({ki@9SY?3yuy=07@BDe6-{b$Kf#Kf
u*?yAj+Lh;VFC)S3*aS=PdSS<$lTJFBvwJ2B%3hVUcaj}4`P!sBs)JX3WLl-jyy!Nag2O<KUxg9c*S1<SAM)Z+>2qzPzbZUd8qL8*eP5ZabvmLl87f|><K
v&8ZtzFHmTbmLcS^GyF;rb{i%QV$emmteU@(<gxjS7}8($`^pa`1F71FB#mHD1HC_zY>Nlt48lk&e~XqlCOu{u25rO#d7IMMA=8}G`C`R+xq;<2Ga=Jo7H
{v`2oxd1A-fY#6DP2kCuX~4o~K=kTKAY^~_ZAI2syda^SivBVZZsxu@73+wFb~BGJ3&(Y)Td$i#z>bSG)%Ez6`E@q9*Ow;JJxNxlw8=2VCHJ6zP6tgqr4Z
>yCK-p%2!ST`c)Rvg8D<h^B$)RI?>pGda5X;RxSYV?oURE>V}2&C5@>{Bt026&G$hJzD9W_F17Cz*`XoHf;}0y^FpQYkI7zMXOhSZm++oDA)zCS`b#>*}t
l-5TAk1(@?fM~IQg#mS$=KB)!1`|Wab^I-@zDfqXcVMwoXdhz@>bZ?ax*>sZ!{6M6W1Bf*Zj{^w2m4}25>g$kx7sQmBqE!f?+X7-UTNz$k7^PPNUaHgEvd
bdJcaZl&>!dl?i+#opZ>$xoFsCb#SN4?t3a+8$4y9)|iQ1HzeBEEkYr$mn2tH8DoweAUDpF4EXgs4C^yc@y)kTU}k)<X8v;T)yFkP2ac1{rg0KVa{sgSf8
TwW{GiW~A`UYJ+;5tQ^|~e@Odj3sNjv?^91YNZQ6s{VxWsLd^S1FLb*!6T9_4)sQefB=fDM@SPi_a4*fj@)vWt(>L$2%L(<6+cI>uLyy*qa2U60D4^rGzP
arE&Ut+f^)5bycBUdB}5dBT}%^a0*s^V5|fAfwTxgeciuwf?J`ko7Q^z>Kl5l@ioE(E+!twTUDsin)W80<$aI8{Em>Pasd#ynrigiMD1#^?iq>UbfZ?-5E
#dtB&pbxlHxTG^CRE2GmyH>4wdDbfG*41`b+tTUO~F(>*Ns^dP=fwATR9rCL=kqXqc)gZ00v$hxj@ujRI)yUo-%RS(#<Ityn0-i$$iSnsKk{@wAG4&d{6k
yw$|^Fg4jBNTQ6vWx-RVjhR@ieAi7Jts%WMg47Q7YolU)NiZ*N;lR->l7R@1&+`Vz<h^OU1z1$nDmTNEHErR7}{?CKc6S2dN?Zc*IbwRv-?@JS2WMTYI_0
cj|JQeW2PW0&_Zt5hm0EnRr>p~aKRz#8-5Kf%zhdQ2-pn6iky(kbQO_X5wxdRar%j^lZ+JMDyN66h9jbSVcZ{x92cMKP&z9kKb>Z2a-+s(cu-CU|Ml#mRE
q&qb6of#T#^8=gOjAt<WC%7!jTaOrM8$)Jp+F&Ir0P~<t$rC7xOQ=%$31+SC^F!o0JiUU!3R2JwD6QRAYomtI+jQVVQ>K#*oUwk@!Wyexp{2SChi_#O|ga
Q*tvv{w<0fsQ<YlYEG7L?mLC&U{+1w`P4nWsy!H;Uz{FGCVpaKTI)#<0Il7-_XR`OO?qK1;Oe=^tSK<1E51<e**I@wS7gmZS;XME;`Ijpc*F|>WBW=-9c#
~pXi|5Jj`SGl$)w~GD!do@Icj>;45-b|JU2N^xrCGC*ZEdvCNJPuYZ0Dj;DTQGLU;cJeRcxk|9ePjAnccjgUnZ>SlAJbT_v?v%Wf^(!@@-R5Jk($G2Vh)i
M`{?s+05oF_((8KcO1q^f3(gTYgafU%&=ux=7KGV-(^H3u?k&Gxg<JSN+Yp?w2x0xdg19>ltnkU!ID_pGvcMctW8$aSUme`+Z6W71-FqucF8=EO!v@6R45
rXe=?C;FrB@R=6UfG<KHY60V_j$Oq`d(va$~51xp-gcw+VtGzcux%Clj<@hLO8te3#L{~${IcQ`AvcuZB%T_da{@sy^JQ$xqPYDPY2+r_^#TpZ<;P0OuN}
iNO%My4b7P&$<jfAYziXhhnSX6)IMxDu%3b<OMO1j-cl><rfMrK&}G+dEd*!5AIx09s-z}+34%|+0se2vW~H|Z@d$2I-#4dI*vasrJz4{P7aKI3cBz|ddX
SNE=>wsw{t{Hu&TKxCpMd%dN<aTzs3WDj0fHYn$88c(&8|BNnCJ4Y}Z4$}KLAZ5s$^8OOd4^4+i0x{j7`z?J0PlGS*U~hQ<m9k!<_ufMxjxUY$)HAd2cy|
wTjTRsGQV7M<kK~`A*&<#?k=icZf%N4SAK{>KaJ6jbu%y><AQaWT;~qnx?n-T9BIw8svgVIM&S2U+n!2=fKD&tyQ7_y9_<joHbJF`hDm0V5wqk?9)J5FUg
R^o;7Sizj!RM4NuuIwyM~r{2b>lVMM-HEq^<8&+%FfI`vwslQGYtWDBTH-0n3Xv^8ql+KVW~m}ev+CE64Dl-o`%S#w#94ITFMN9-3o9=jm0#vX=4Im?UqB
?d+&J;O8&jw$d;Uu{$%=~c8TTiv$Ke!bk2NscQKoQY%yPy`X*X%6XOsJO6^!fVU><za~B3`ePMul`EJe4(=k?#0&zz)LdZ)81BZn=k`TN0IBdL|(@WJ?z7
9NrUNEYH_41Gc)Y{&}0xhBzz0mH#`vj+YgZ!VFvE4u`SRX`W!l2-~we$lbBTVp=N&FwUH*Eo}BS8ITkMC^v)%nfB;6FYTNVfFry0T2Z1Q>g-3srgv^8hs6
#+)y@6LwpTOdUxGZIDz^&~W<1Mx9Np&SHJw#+>G~;JQLXNt_gz_1ySb5;Yep6UqAWhmx(a?*FT(XOx)UK)b!!<vH+ItJKZ0v{@d0V5k5dKI{gkUlfQF0wT
mEd$p2Cfhk*cg<z4{>wra(F!|HakkX<hW@MERO%g^EY!dDng?<68{Wqc*@|n)815TCU?vgbTIkbI+vDGYr9^fUcJo2G=QtwxHM^ezHf{tHLlh^Lmm2d1>Q
OR~W!ZQs*IDh9@Dv3;rds6HP2<xth8a4_hX)-&Z?}>mFh!-B7vnM7}F7bdA<jrwg0iHC$0u8<_$u)P$=2Tg(=FeAORAiXYn90MdeSYEZQZt@_!`9Twr1u`
lckU%wXt+zO@it3+!o%i&W1kW@3igIg4i=Uf<Ocen=<aJLHs7wwT7EXNQUKojEv0@BFuGh%^IE=aKF7d7egyz&{KrrZ9922SM~m;G<}#3m52Fde;Gkjqy!
-p7C^Ean;fKSC)w%8U@;q3@huQSs>%j6Ae<LkN2jT|<t7=rt*`01+Ri@a`o^;R?IkIaiQ{eJ9raFXYt-$ywGBE4idsNUY^?$jDcRI440g=;);+;1jb&oxb
$};91YGyuSj@$=GN{5`snysW3$0S3;FcB9{t!g~L0RcE!`3I+ksX|&$IsoikA(Ai8tjLna2O`gPn<G;1qMTS|xATG#O*{p-7JvCxKSk~R5!VG(+@^<JMJx
K!1eJy8Hm?9`1MU^Y>>jh<7;X7hrj9=s+TYEwKn;pG{83XuLa;6A_2`$-tLatQslk8<!Aw)#_tm(~0Bh)AF_&@D29G+v0v36Si3x?E=!onwRo#1067L0Oi
NUW1UjM(0=B_!WHOVi>AtC>hputRutn)T4SXC3Fyzqh0eyR<$+~|8T5ea?(uQUT;PSccVVB~<viXzR=|2<{JEt&ejdg8>Tbr~H2chQIDZR=&j=9bx0H5;J
S#@t3`V%(Hiv?~+e|4&{p^kzVVIUV&M2xh+Y7;O!%pTJO*(`CUca$Dn9e%1^P6-jhHlP<>%Z9<ir1m&l6AuPX)YalbQ4#kdeD6PgFeEXrQ$$XP~Uv1PUi<
-N1U(s#qxvE9k>)VU+L>XFpj7psbqhPuilc$DL#TxEhi=9Jd!TV7DqT3ZVkoY8}!&J~1lh_QB$7NY_d3<6iguQr?{bpPFR^u!$9^p&l9+j1SK>7T}LlV?1
!vGd6Iy&1_BjoESJMo<{zqy5hFk3gUqCA}jjP`F(1RAdc_w^m*tCWIV9ne(3CTRk#Gbl;7@*QWe#=xkyxpA}H#Ulc^FH1=cb27i&_004rrzKaYli|Q=qz;
MjAM0?DNdcA41Eq?+H-sH2l;~^>nh}2{62GHbuJ}yl68FL)p+ncIrytQbjzBQ5p>@*w&oGB|C2Rtj2bM$1RRTxx8mK;d`O^hARWcoLGm!bJ3V8l2{eWq5B
okdv&ns9wJ{VZ7jkFLn2XZr+PDYymhnUz&G_mm@_)$apOJq{3GpH52_vww+Dph6dK_#Sv-|mN~{{Y}yCd!MGkR=`y68*XtH}toGwP}3d6zBxE672fQC@K)
rwH7G8F=cYKnPI(hZkbW|R`4Esu&qsXR4eO{T*cL1af9%*v`Z;?9F1)AW&dw-N<xyjI7te_6_#<|G5wY5KqFP*(6U?p24PHt(M>fSxp!o9Xs{PDGY&lJ=F
@-(%(yV%jI+3@63gMU4p*A~l-A=#-`{BXeBH;XkbjtIuT_Ke-{UmHKlrqnvSZL;{y0sE=_OCTz?05Ht!2=<33<?PPt1HRi2uJ;u&NI^?`QL>VlRr`E7gGJ
EP7V|_k@dzzV_ax1E<N?T)F&x;~0~#rKyO&f*c}wfb-1Dk!wNH45a3-h)|Zfy|71py46c}(g|`(<m3jqJlg&DHo?kr?4hA>sl30u$DXe{zUYZ@-k{-dPd3
I#eUc3j(K(c=&VdTO7;LNL1Bhu}{3>M?ut%h8U_@MRo1(MLqaZTNTUmrO+ut-{{G79XNgyBNOUc>z#RHhDb$J&E&4)o>#HLJoA&pwrtQ2T>+ZDmIwkRPVC
ta=*Ldm-~PxP>IRc5MG*7)8^GAsz)?k-JpqLMibGvsm^rA-S<@vuUxa|Ng9U)}t3HBI0No}thwX39D)dA4ap8K9wl>vs6Q-|2IgcUUd;T3qKiyhqjGbkAu
bu-}oF+Pi)CPVdtNbp^<#y$htS#mV?03o13g6g4;lD$M?gwfvzDw7q|Ycyv+gLN`>!a>PUlAn#g3Gsm?lrrwaj0mDJuZ%Iz&cnhmRJ0^F}=p+2oAZ?n`04
%?~{#q`28$^EbJ$15N5*1P_%>ASZMkH~wQG{^GL~$I|1iH{6-Y73CINl!x4C45EP9UqpYDuqX8wH=H#?0CogTy$eBD;WksDPVG2OS4#n@)7=I6!Y!N7f%Z
TGIvu(o5E2D3nK$!$qHBhjVdeIV2^4mc>AAz*B;gIIfb<u_&xRIY=BIo!Eo!L#nsngIp@u#RZlqKDJ3hY2>^6+tSzs<So&5zi$}5Et4c)2$T;p2*zGOi9h
;+bvAF5)Yktv&-bRM(mPgKE`qTO{#!}c#soCmG7XB8AsX#a6^Z8nUZ(k9K&?#KL1yxkTf~0x#34|~G|shmOER;ukjLl(7C+ndow*b2Il(;jV!XsL$OqAdt
Ww*bxY15|q7Tw=fqdJns+{*I{Jv(<X=}U`EgB0X7{AARbJ=zR_zt7bR7;AK2@g)_TCl=DbN2pb&3_`9GE0U($g{vSI#-uNFh=la2&F&NfjRnDU2YR0JFv~
OKa7W${6)MI9Ja>EVW`hiC^9pnkIANFunDXMY#PyIo;f`Imni~##RnK9`O`RIi2?A`&b(YX<`yZxIy4Mkf0hNszL&V8(vcv8IZCS-fdf}_R3DcTbMz+xiq
{g30#$(yPfELQK$;zuRgWx?rUov`?Q3R*BW<0GVNYrRm3p#d#8w{Rf70}j@0~)<3$~<~xwj>hWd_}-dQP?1690}16lt-nbG}wvM+?I$0uX#8zLVf51jisM
kC;0<(DG;^V77Kk`e2OZpJe9YVNx#TwuyrAffVsO*HdIW5GBUS3(?sK)QNn4pMy7}NLhRVp8`hErH+gRa-bTX#0HeX32ChKUH@c{l7r&;Qk+2IeoQA#VJ~
Dj=CbURl?7!Fp)h~?W5=>k3lC<-?Rsl3SMw*p@tO`7D-5ZZKjGdxD1x3_mLuB50y)drv!|z#8NelXSH4VWPeOJoGBan4lknjZXbf!u(u>9G|I0SVEuG})G
>_Hq7rg^=SnYO*LmG}TlrcaNE_mGIaipSAXw!S%q2!ox&R-`yyRX^+)Ju7xwXbC%eC=bukw)!~f(7og5b23iEAb!?tjYBF7AQFGx_5aS2`%&Q3m>fvyZR$
%2_71wsGjC?0qfBzt4w=>!C~e+j!;bQ|Me4v4v&5{{Pz!2=?_(*S3F?4t2{O@kPI9*jo|hkfjAhVxyfo^0|z^VKQdBV`OuL^20`o-%6wwz7#1tJ9GQ98GR
HhyBOdVH@mw@#gI?o&&b-P5ZXrQUNY~?8%YTa;AoV<RC~yDmYBbaP$q)ZvE)u#40b}$F*1U<6)6mfK@D8lPka$iH+}8+Exy+0V)A#a9)ea5-I_tjQqRC#g
pR^ufYG8J88{NVw9&x-@ZDlTvsSfaiXp-i{bS|?Mo#{qd?6Hb{9_-11lZ#bM8pkkW9ECWr6H8U0I#QX@9*$%3-RMBnjfD>?1XKX<iXi(KURp^au;!IJ@LB
fC<BU%ad`@1I$Rf9E!^aMTkM`9>#b-P|8Nmp<)yYlR)~`>#3*)^b-o{WM05c>~e)@2_9)H!$yTwmKbe1Td@;fj5ACGQh2%_w$T=e@ZEzS{26PtShWKv1S8
0~!?(jn7RREtUWi^3pZ>_!$tFmnX%kl5FfLJYe10)iB!NX^|=DIf{AM_ySny2@&e7n1hwlJf9-=f<z5`WCY%%(c)_L??*P+I2?AsOt5?7u*VA1f%~OL48s
`d_H=`X2A4op$@Fa2h;s(;Ts&43T?b|$Sd+gi8tm+CWB!^N-S3(syXy~va?AFe1cYAt-;WiH~`ltAEC{hbm-j9SU3N_w}a+HN7V^(jysVn*EQId$Hh*ZK<
~7W-R}Yt5s0$!Iz8!@1AyAAP`z^0FSLlic@6Uz&q@O5CKgOIjae?r*XMuQP~c%FWOR?ccb&#cqn<-?V&R!iB<{>rGZLcm9utwZI!R@Uw>=IAy-W5z3<jjx
WhxF2u9T+E3brZ01sazL7>_zop*}kJR+1qG91}(}S-GrVM^5Jcdsuuxmk-pG<k0N$!~6B28*dq9wY!WNaj?p<H{<`FsUP6Y4Lk#%QV9AJbx=QGixP{2?Sq
h<xv!<=HrAwZT-kHv#@)(8W$nH4%sqzvw|qJ6YWXGo=`cpuZH&Ip!lI2?6PUbvqHttiv7o1x%k&^f=hR-^PGa%zh5Gqz)5pXoDb_7%DNBUneu>36_J2TeN
VW%H3@{3EVQzrPbgz=gsB5vd&cRfV-pQ_{>Y#&-9Z1&h(!uJVf0#Vpmh4yg$L}e`ep7R{21aFc%{$-$a-{oKMy!<-TR9^p=Km-+rD+Sz9de(y-v&kr!rG-
&IG6wuS-V<cGgOU&PVpMW)aaw{BqJFyo|RUm$|!ooVVmg`r{N4Os%<<bHj6?EI`u@nKNOV`@my<?pOUleoqb&8?Vwn~P8e92E&(Xoo6VGtgceQ#2nZx5HA
aVbBBW{T3Jo4dZ@?R@&81w6v<j)1d{vIFzL-9f;QR0lh&PGfRsQ-=_qy#0&d_hq0l+_;v=nf8;D)Cm<C%g5yUAeYibvX&Uc+b5jUFzkz&_FHvXER^dh;RX
KWprw5~%RYKxJjAnrGpw;jwHSS<a86zOvjfx&?B){X({OqFk#AD8QgZI1~3sMwEIl#(A<#(vHE);f{RO!0PuJzIeS$LS)p27nnHXb8WYH6W1$;?p?(`@se
8{vsnW8z;C-uH-05tB5qJy?j83{5K89imRA~H8erj^%g~AJIq|70;nSkfTgqcLvRQidDk@8~%2=)}V|POPSZp_)%pxon{jzW)MG3d;MN4DFaXh1shCEff=
tK0rv30A!0q$I#3<bv$s1z#FMUyliuWMi^Qnf%!jk&D5JOBnaYTOe^mu(h9g|L0Wf8vq)P{x$_kojJ<GjRB?;R|sjR0Psrqbo4tF!P~zpdb?UVO)nS8<BW
qFoyQ<K#fk^g&%|b6}^PplRopHJ$c*pby$VaogY`4-}TG6tuI3>s&fZsy(JFI?3`$)xp@Uah;D7xD2UCtxSn$UY{W;kSdhr#sDJ{GTmyPz7nt<H_)gK|ZC
xsG#b;&fZrGyo85u_&pecK~2FN(6a*3$)BB0Z$TfKT?XJ$`-3Bs~qMih)%s}%AawEs*Lic8Y1d;J~=X{$$mQ01S&fhVAO|6YddCGDrzPg+Z`ke8<Dn9?01
Y$&UAyTv^F%Y#Y8NOC7ITac(r<IDyJu^3MWEaLfPnxF3#udLR30)&-sdEA)d#jhBUrFCSH$~8Yp3)t}$5_8Hp2si#e|5u7D$;xGV8t+s)+0eq3MU|>tS&w
R>_0pcy5@3T|PXJ(M4Mj#S$@*(bJbo*7<lGdSQa};%#kJ9Eq7t*&!aAU7^#CDM6fU{5A13;$ipkR_1{-y!h>u-h6~}_YYQ+x&{qIE4c+=v>g{<;QJhn2`V
mD7dSjk8Uzb07pTpxu>#yyZ{(CIPaC%l3CcAxqDf_$60z#N=m#O0oz@aJ1X2zlyOKNj}!7aZx<|7mYbC6ot!=K&{6h)Lnl1U|#d(We99O&~OX8r0^7GvNj
nB&4dP<2(fEE58wdd3E0sz*j$kXRdKG;}rp-GXfo4qIMn0OX+pU_ZSz1mJU2g9&%tzLcdoas99H;@KJUnE-2a<O<Q`Kwdl1MwH#T=<!(FWnRTq%9+oVu*9
BVSIZ_J<EgngY%0M2aYE#qsF*qntbSl7!2&MZZ*!_yuV4!ab=#q`fU0C35QooeVRBy>g;!oxfJV!qWLr@Dck~%RpaE(}>22(KWjHA^Ox^sb7=@7~IWG*4p
d4+Fo;6)N{u)cIO?+SYcwT*u8u3P*ycr7^LuH}DEHl{R?Rb5nZS{4LA#n!i`^MoH;?NmN6LTj;;_yumVs*xBSM`2{yU*n?ww?;9ex`AQOzNV(I6mRNFLZ@
2~A4#kr_y=xi1)^^uFpdIkfq~@2?BP*ZevF1qd!;&eJ_nxwj^clq1i>F8<S7feaXP!~M|Sirm!aw2fUnjQPPmq4S-P?dKMC)-o@CWpGx>h4YgQM`ciH@!N
&=<8H4vQRoR^OOVkZY}p8MxnU%l2R2}fQjf`dB3RA|fdtHft3S+#_4wB~5^V2iJ>Zm#XoGN=Cxj+>lC3*M+QCPO(e6WBiz*iY~)^@Y#9Vi7U~l5Gw0<96Z
U{eJvhCWK7y=2JrTbk7${U~%MqdAHekRI#^0#C$MS$|bh2%VftY9e(~l1*7o6VG@py%nafEEkHTsiQgV-cpxDAAI%|ChRp(z+alqD0$N<w@HS4MoqUzQOE
IORkP=AHxRL&<<Kz@@xW~W_C3vKu8y(awOx@s6ZTCdM6&ErD=b9w6_dP2bJKHbd(=de6SIDNYCB30*a!(rr<ux}IK0!EmcnSkAnTbA|L9M0D@xe=67%39l
S-4VDLol7Ksb{6;0FMlRQ*x0YS*7|Y8;P)3;bY{+xqhRLXpoD?1wUX2I4}rcD$g~v#Nqa3L2-f-O5PL_-jXTw@_4bT1vrrYEQbA`46$>sp+*Zjgd;*mt~W
JC02pQ~n^QM}vgrjN`blt4sjtwn$MbKQp<R{MJ*igWPxxtRWBDrIR7*>dM4cv*>V)ExCF$UL=~u{gQr@Z@nMm!gvR`E}3wJC;x-c<W4!gxkRzd#9HfW1YI
6^YsH*)&cMCCu&-bZUSWSabxW?UEd%8=E%Jx?{z;N7|TbabmWX2e-IHskEnaed9|97a|%UHbr?&dtEGD<L8zdKU@W5DVWnBI^zsoZ}cDdM@97_+8eIo1lf
M@(X&@1dCp<b-f!cMI}9_tn)hmdgw$dSa?nMWjW<a)2G=yr?l!tzJHCi>A<Jy@UOh2yBDbQ2S1$|JFI8^^z-T*+Xe~C!l|e@Ej07kg?iL@(?vU9fIqL6Al
+|8x5Gs2m+SMma}%2~?;7sNIdK3eia<XNDg%529Q0aE4N~hjcAl)^UB+cV=sYD(1TGNpXAmRcy;~Qc<*<TW)58WRJc5@aq3f)RHDp)RkP8AoAvybvE}Gb0
r5X6)=`1^_#1S)go^mZ<7b<opu>4!qf2x)0P`{Ors+fD_M$m;czW0{FzVd|@z{E|sluY1nqrT~85yCq*sgq^OuV(CI#tuda2E!l5rem-(vhFdYx1b2ONw}
2`0cYm_2X~Z~8Sc#{qf$j5uQ7yw`F4~R<*vM1V#LVod$^tEJiFfwn-UkyAIAashS>f;8u-Jw!JIE3@8E33m{m+g(?BAs6Qm__m|TA?L7MRY>sh*A7x!Uc#
4_k%#mmr*z@>k*QNI-VR8$ZvCH*PBqhP3TA|nqz1tA_C+Mcz3DQo7==EvQVGY!=mq)lhg4Q#*Z?jC8A-%{+0r@qr+8|<E6T(?_vy_N({C8&NvL%S%ChjuK
xVY@Z<;Z$fCBbQ~8>pM#XbNn~Nn;juNpwaS0bCJW$dO^`o?^;i<GN6EG)`Am{I5Kxk{CS&sG(mzZgSQv&s}bE+^q^=iY31v18p3=SYps6i01w@e8ZULZpw
gmt#VB~nIIN({lqH7KpYNiyDWNMQmxnUF;SeFp8lJa5Vj|8jOGB+BNX5K7I8rocA<&`$5j`|gUzs)gKc<mpBeXO=HpX)T(}FQTzLlr1HLWQfYaCO8nL-0(
I?XR{k0zUUMU_{`XW00QDf&@1*E`Ris`3Ma2ZZ7XSFtJWb<8+>L<tOd+Ku$<uG)2M=e#i#Vf^1rjJYpLlHk&OKmGW?YzSEO_aSk*;xl_5t%R?mzL_GC_zc
zYLMJh|5jHxb^+6i#jac_!ezJ;(0w-FC`)T)FOIngt$0rWg>hylKulm7J0m$PT-ezwEc@ZlWHYewY5qi69@5#icRlKViHD`ZN4y#{5j|?*??H6k)LBfgs1
Gx4Q!hWp!ZrE-V9bohZaiYL;%nqM+n2HhkL4idDIaniJjFEJ^?$Gs+!Iiya7?Z3Z3Y}!cD$*h|INLp(cqFygj;`^-WuDkJEIK}L`eQT6=PCS>dRpr>Ic%*
?Bb&UWBJy7MQyGP<#bZ7?n(g3LCrBULa@r6ZZ?90Tnx^%|;fntjpZggs#Ktb|^&;=xvlY4ol4$ExHJ#7-L^U3=#d6rudgTTxJ+HKDF6@iKJ=?=9tRv)`E-
WSZ)P>_g;C^jtZ(Dt!5rxwH(_@CuAMjNN+=mF$q|0dl#Oe6zOF?kc1#Y5si}s+|^W`n?=uNyzX@`>2HM-RF01s^my``09UbJG8?W6JC=S|<Lz1B-(nOhNC
&*S+K@=7oMO+5V;Ot-81GJ5LW+^wP=+T}Yffe4o@Axn^Iqa)u@CC+)-#+lCAl$H0l{Nc9s&rY*QVptI9?jr<)I;rR?a~fWU0O9k$XyCcAt_#=$@YJl8uS>
;RNnSa<VmM}`uJ(BeU+hbu0{XrW@}koqBb_WUMlax7Gle4!jE3@80p@tF?OvBTv8O|^%Dj4M9Qf^<AfH&|tL4~PcWNmBAlu#w$S}A}g3KL$_Z$ne%r-;_)
4%B_H#oYejc1h_j;HuHvEGnVH2bfBvur3|80kJ4-CipUOb5?m3JiwWD#z?_aMiknn2Ht0;;_IwHQ0P3iu>p);ACsJ2G@P|9UJZfKZ-wC?zgsLpB8F4u;$J
ABY@^DpilS%Fv=5P`_(jJgb$<Jt8il`u~$)$6$-(Ur+Z}8_;Bgb6aca}`Sc<^?wg;4<tl<Y#}fus|4@Cb*TaCtO^`c53U>^KOrl1br>T^(;2=FlXKd;zT5
Psbn=um9F@(4iq!XAaGFF3`#DuzBSZ_ElO`7i9p*nH+^L^QBV{l!kLy@pWG8`Fu_ZnEp_6Fp@ZqH^9A{0RaGU4))iyz~UTS>0g5M$Y)SJ3rb@h-QLPBNsS
X$qiO(hJ|L0J8}xtqpR};qEowOb1>8?gf6Ufogy^7}BMH*@!^_9*uMSB%y4ozS~ycx5={HvnYiM`6lFx?dW)0o)6z7|6@HSQ6;+#kSfgBsA)x}mOrg1ST<
8~?#a8$4cKP%4c6b#v2dgY9$%oFcpYYkb=9d##$R#Etbj@HDZDyG*naFjWSv(1u7s<W?N8h@Ri1OofO9?b0t5`_u5MmgvTyCf##!3E)}I;#Se6C2IWaUU)
6U;R6bhjBWX}~Fn_l!$@xUThsxSrD9yUxzh;q1Uw9)dK57HL!;LjJheGJct>EwKcf=zaN!Juby1natH-_VH!ConR}VmGx|Ww@2aV>61zb!j(YTg?DaoP94
sZotxSDP0=vAQBMv5LiQbT{#P8?d$^I-$bi|*18;v#-7qtY9?y6=J8oa4l#*c!ObB*&MiF>R7|d`fgconTsJ2N1#swk6a_tgJ@^GR8ZIGn{Mk<Jp=KzA<W
fbGaldW6A-&04W?+|C;cz+gvyl72XE?{-Ki_x|&A1Cd90fSiN9bC4t)~v;+o%pfOBde5*z00|$we^rcp{BEr#Gapdu8@G@VhD#j0p>35b*$onD5}sp+^ho
a<aCzp_)+#mhjXmTOl-Y>Lrf0p5Ev`rpiHUzQiP>Xu)1}avp*{m(lVP$}UPC2HkZcp5@k3#(p$!(HZ5RGY5GH;i@KDVMCvke095yPd_H6lXGzkxIeFjF~O
{F-U_>P<$dV%k?BwmRS*w3C=-H$YBc!J;AyTBt6sB3hWDQ%rq<i^C7Qg<hw0P^3fpiRH+2_{j00P&{C2($somj>RO*V+qp}J+&D-sh3fQOP3CS>!w#5Jpz
ng<R+*=!`OJ?S8>D5Ii3cwosPQgL7hRxpWD+@}^QBkc$t*;PJhlN^qZztxZm9^-sNZW+I)_Lw+PE(Kgf^ArX6*ClT?hR*S9ZDBj^YuLO)+Oz61_~gOuP$#
D)ifIF9>z^sDKE#pd&Slfh`JsSUFxy`QotBA698_hZ^_Q*Tfb&ZuX2@dek;*MiE4$}7+<k+r*pK0K)RzPrU)6>C8Ai`Pv{V~QYXcWNwU6N1`2Uhc<Um9hN
l`3TrE%9^f*z^Tlm<56v0$HyeGE6V=p7fsFT0udx<HB);nyca_Rtv@ykQCklkBCfO6F@4`gr6$R1sQd8TF<EeBe2_e~`!ZmVQMah6UQwz)h&r{3SyYgD@o
_p^yxg^P?7RYbN3)es>SZY5v9j;zmGkT!9L+?#!ej(h@VWzV<Q{(Hl~X;FX@?<NP%D<_vhmL)DJMC4L^vAm&A`$pQv3tMw&N$V$s8864XB_+5$<92TySCn
58<&ab+I?Pv^-7xcNd<nMSPL#h}_~(QE3nEN8cTtW|vO#lSC(e5roG_@Je%d>?=tA0|atIWOSwPhbwSlk7q^L6#&Da#lAweT40n{gU=D<fO@N~2b1Jo4-x
*jQ3vO_BnPiX@9X4G>SOt%g2UO?!f=EL#$%zu_iZQWdGK$yRu8ryYfs+b4!AJ;hl2+AL>2_9}>z1`}kKU}d04IfB@qNVfML_rj0o1eOM6<*{{-n1&P^_I%
&HKFt&@!#>;>|yzeyt0F#j0UvF?dC`O0ChXauo7(@21c4@hya;93hKNsV2{aeyK05L<4D|JkA}>LudEirLCKuMU@Vu6Gu){yA<!k}4e?i7q-C7REz0D0c~
lEOEAckd)m12g>cnX8Cd**r`gS@O;H$&+#AS3HMcpv_)13_;Puuk4RcGJX4^0|JBT*OE9=&M0+|FiZf)E5-d@<Aag5y6w6JCJQWh{Xl3cxE{uEH^I`T}K@
Sg?9U1Kze(2bhP4;AqxobLrU%9Yh8S5f*shcmhBsW0OwJj%<E|drRKcm7&+zTqv0^f(6j$-;}JL@w_X|L@|Mp)JXaScN!7ZqAF}m#7#R~PJ06v3%0SW%M*
U<^J<yye+iI<P)m4^ur`&q5nhO_FQk`oa@Y3YUD@kRJhI@*MXUq=+m}KJu7iP&F<i78M(lpswud;Y^ds5vaF7de^?F&!U6CFNJ2lh-3TSzO+rW`n!Fp)GS
7C4zLMC|cyJXrG33SzrqB1=oq3tEM0XbGne&SkBcGXe4H`ecOB#^%@4Ljua0!5-<f&%`7Pp`ZlPh<bGky~u!ceWbfH;C3QfYQ7P5luJLfksVwML~0E{lWx
LO$Vv%am<9LbTu~#zA>U+B8wiwqPbl@Cj}3l`}FW^Z@h;C<Ia~e>}Gz{xcsq76H2ns)foKjTyOxj@&l}|&-8XGF#xz`n`1lOq)OJ}-``Bm(X*Db%C~9Kdc
g8F14hl%DWu73cN-%9J+tNOl~Ya=e$WgQot`|Pf)%V3gr$#RRM^gV44%oF&Dqnd6FHoqOL&w9DuAF;g6GWL;78}S8$GY~7fXX@;|L<+2U39iP4sm6)(*CI
tOZkk>&aRIwqnF-o>O}6P4yEL!Qm?w_?%ER$N6a4^2Ipe!{=bCz_-<jPE>R8bzDh{Hygw|<GQT^b>Cg+yBnW+!s-;a!-T1yY=T^;pX3XM{6e(@xj8$Swu}
?6Umtgbb}U<#K^E@*Bo*9xjAU7|(Jcr8lQafi-X2MGKS*?IuEaSQPOx&cgNIyYD2LN*ZvcCKu?JNNxiHN*^|BADVfVyn3FMCHKMOjd6%~HR<AwTGtTno$$
(4vRn}}1$;?cZL*pV~yOXz$Ll`j>DN6QGxr!CM4Zd0<~yxj`+$ULJGztx2@eIuGTc#wnox`wDUKpP}W4Ayq+4InYv@q7zB;FAhq>CC==?m<y4c5w?~0&SK
2{*Nv4qY@>S(IaQ<G`mq+t<SXIs2k{inVvA^8{S9Lbt6YME-wRwGX59@o1soor&A|@zo>7_<AaJ^yzwY|pYO-tC4GM5(IuA;SOUj&G#bihkd5VM_-uiSM5
Agkg_u`-iIgBiQwzLY#k61qPp(g^o%K&^%j}r6YP#c0Oe@|bRhQ|K9?!Yb^)gDbhYCd};w_v9R3bVrg2c@=gAV)=Fdj!^d7%Ngd8O3VzhwPTeBB|qA=CEq
;!~l6H=PMpCWFs({?`&PcDScnDsBeS-%NpB&YruAEYS2(jku|a;pvL@6<8Cx?7$H&Hk+r-KxkRJRUcekyv=m3cB!RK;||jB{ggrY5BdZ0=4W4bjJbar+{!
$j3xuvAL9dVN{9xZM6DNYj=@rGuN3#%Wpmmrg^mGzj?bpDqb}Et+AGKUV{X%<}XTHZ%puYA%<5inv*2d@v{-hp0-Q%k4lYm%$rw#X`!}wlM?O;hkM9Qqeo
@`PJE)?;2w)<r~Q~2&|&6QeV%G{!5D^H~Q8AQf`&>VMzn-FFBQ;^G<)RpXH=ik%xU-tHXP;0Ju!1I*y`$=@Sr<=<e|BjQwX!`?^Pt4W_V+18+Dce&SfAOw
@|K~gPt1dh!1`p>9P{BbAWr>nia=aW;I-?8-&MqP6t6QeM+qE2`WHJ<fU`@UMr%BIP`md)tgiSGb-de@u#<EL04qUL~3|04Yi<`;557M8dn+Nn&xD1xMB5
~-}a&Xm1WAlgMKygViE%LdDSknkdv9e=zsAGSz+2WLR8jyRx6MS>1*PM(b{U-j?f00y1*?NpY1s+dOPE^ESYOF$sPrR|p-&c#1Syif<Uwi$ph3NWMRiVlG
3zbu|!veYnEqT`udu!2&2}huccw@GNIy=@AI@w>(B{L1;NH{mf5N{i@Ms!gqAeM1W0T{lwlbpuie0Gh@Fl_$V7yx8{Zs&;%wlu}s`G0t^Min#YeGhY<f2w
^!U7id&G;G^NMqnuo;4yT?G&k%CNND1BeLu}Fza6mD0YYMMjz7BKTS|2K2n94Z|I;feI4PSFTKVKv&kaaHOy)(>7|$ta1^yW4*Vqwj`bBE{<$9m5??uYW{
(PFarJGI5Hdrz|4m22^HJ**1-Z=Z@KMIVT>Is9L%>GlGeomW;mXpn|KHX<!K))4V2+n*S-h_xpDRFgpq|4DL{m%=pP&tE&rdgd)qG;j~?a!(b=-J1n)R;P
l=OGN|&r<CAwL@Ccnke}K*(SEu9DA+*K@)F@g`M&UNJT7sf>3jFE^tG$XXSkfJdOrqInA0_6u!_Y`CS5EP{dhGrBilgIMt@k7ulua{TjaK1i6svvymZa1@
ogMcAKJ6#fs%#nOq$)@_GRAtmTD8%7i`h;9^>?<LxNC4q>7&rb(d(xrtRzVO8sVbYFzIf<S%!-BT2>18VUUe?l$4g^gG>z***e?CCG__M|It-b_f~&J_JA
7{Cn}l_mN}N$&l*JbSen#i(FVS4XFiHb-5zKD;nRXTx8{8(=rfU%Daj9|PRZ&!)JD?TjT~=?{$nrGU5KZ+}OhF%ULpUNff3K98MD=^)RqGpR5BVX|f&OVv
Hgb@Ceg3pqD6T;j_CrKOC>kUb-8g@shPh9<(;l|%UU(z^=eDNOQBSV%_nzPbeW7A*m6K7TBVsR!*7HX{|$Br51d96q{H#I@NKd&T9?ta-umic2+UoHboOS
M$W@6Bca0lbM(M#xYQqyklo5+xq8+n$<d-0#(Qo#`PnnIVI<PtIAPVK)hhpPd_I*;KkU^$wzcOB9G=jy}UDLTHd2Dr_K0dE(+Ti_i89GA5U*avuK-n;`c;
OGbh6toOfsJz(1e%cdwci7+Hv1HX4bZNyQw+*b(j$aU^r2=&Mt<Z54T(kg&aOhJ-_LIAK=s+>9@m)*#012Tz9L6jQfzQFq+SHQGY;lETzOipSdkuIKt%&U
p+?A;MhSB<xbm#>UUIN&$wu)~}H+@HdC(nAb}p;>EgQMHu$Y0piZNC>HFdu~s7#FOwN=5t0;N<L#6yqRNs($28<oS9Qtc9$?6>?UamGMm-wDgM5!U!{P+M
G`}IOzKuG2-UG0X4!{r19Q!dpns*-GjLN~h)c$t`$&4gy75P|>Md>gFIGQEVryz_*BNcvKGu@m3-2NG*&eGdID6GQJ<b;K)^TZ0q=GOb%Yb3aNcjug@%pj
EDRzYc8MU}C*mxV@V`*|P^RQ<fj6g2!uqLeZ5D+O!Jc#>3W{@C#{f?ODbPY4Z%gIo$m$FMd|rLS3vCsJ#PelyK;1eFPBFbiEMCoh9p`>fgO@BjJ8m6YvCs
1-MRa-Gn@S(Rt&Af!dKX|-OTg9$n5BSyH;BG``^+!I!2TRU;;@9%<Eb}>-5ouL0g;px5u3cri4ALB~Eq-iqcbq~3l@wG}#8pA2|?{vSj2E$dUm(f*0pKd+
k;_^9q5HMU}MJqMM&my>wasw`dKgi{xMPT7CT@g2k2WEE%lJ4HQc+hsZs|Hr&?$F!vgwN8scYU?jsMbMrkfYNuTbkZIPju}3x5#?SU+4{s8wa$6_WCpT`4
ji8UOk7tj4IARbL)U3S=x6}r%#e?22WL%_DID6e4L&Td}Me4QDsLaSPm+aAmlRMWkQzNL|`&0d4)uv9rS>EuOr~3A4o*<j@mw8w9y|+N`T;7zNC@rkz$DU
9zPTewSB=wEOQfL7f8#_-beh#5YR<UNF0_8)+B)2cOy2wJMZ~{-A}4UC%gTf|3GmaKQ6{QDBuTHKkPNFiP5^QaOF67Gjis$&-t2kW+Z+%^$}4kBt8V&;Ta
(jfv3~~Bg;4wo@(f3pth5V0im*It?HTJ;|E9d5yQ0MmN2R%Y1-^PDeYM<7=CJp#4x6ODR@pcE;^JIh<O0Z-8hwE0oYqyQjAhjt){JQzQ|p(^cGIl`k_wg7
GqjmIY1*InL}smU?$NoAO0VB1o1H~NYr?#PrZ+@agTmdbq#<EmIP)ODVBS94;uLL6V_;i-m^5>s$DHV$L2`d{N)5S1AMC2{2x>^)@LSiJ8@^Z6mJzianm-
~spCr2N-f#mOP6B?`3h_wQ*2$k2Vy1pMa=_<I3~ERbcAJ@*6Y>$T{1c}LNXHaqT|$*XzLrsW<jdNvvKh@=SHFBP!clv0}W@ZTtdWxSe{V;oU`E#IS3srP0
=TE;vZHKqR7Q`*BxC{;)=`L5THe8QgN{l`JcipRMjHTt4`qK#0AOhJikrkrWB@=GJX__+}ToD?&n<m<@W=d+u=jJcky@8f%*wWqf!bxY@llPD>>{+v0}#B
hB@5W8q;}BN9EV)#kCvIqQch>uI5=dC4l=ZCQ`C`c>sEtxC@jV*zO_3wjuw~s0A(kQdgC9t~!yUcHceF|H562stjZByzc9=5&5KOpPHx<B7B26k+enW($I
n=<80!-i(hN0DonZL!@nCVg)rWFppESchIc!lC@r2d%8mlBsU4O+l8StJ<`%O7Q1b=XPnir;0CoD`aC>M`EwK4n>TT0Z;24PAH6RULO6(>y2440mE>S~+Z
zmcIJ8TR*8^I(8^1zH@E|d^|y6SKe>h!ndpjqXUOx54d?(U)ibeQqsUsfxYH5c-p!=*ZfR&xWiAxPLDVnn8355I&0hWR6p+5^#EemM*GPjzKldILTGRH3+
X^_S{ywVUkwdjff!F{-BeN2Jle7r7s^K^9#AJYpDd$M=A9wul^YO5Y3%hZdZ%%8a}1{mBcghC-K#ZRA-~*+Xh@MfjGx$i3oCtHSFos$#WX+7Bc&IuZODcv
Nd^>Fo-5{v#zILd|k%@I%`tr_3k9>QKIA16q=-ri4S=5Yr)D?9YCLDMB_MyktjbKs<=C=LuumBIBR3Uv<gVlGA8vfrz3o*oQ|O-G`}TD#rr;`_L5w`j9K^
m=Ck3a_!$-`MohbZYmpvyWb`zZ)r#_KWDkB$8a2ey;WTx^qU3Ys_wPzr&Z>l2_$xUjL9Bxi?W}Q0Gz56nBD*QfNd=R@l+U56aqsngBMFCtFRtSNnXn3rvO
Kbg^Le0Om>oEw@?c`)DEZFm7xbtrF;<a5*PS<Y_PqBr97qkgt~RIaH@=}dks`bAEq0k;Irj*<N|6C?!r-^tY?=C;>yP}j`kPp!*2#~-v{3X=}c!5d*hCSN
57Z>s{Swl!uw@^5Ss*3a_8Rmz$>8D_U4>9nt1l92p5yC9C5laf(^bKt3e|ew)9;Bml*zZt0+MxSj{z8FY%C{=5v4$2t*O5taQSFG2*45lIahtoI0%`oPR+
Es~Xor>)h}RIGy0H=MhMfv_Rt;%qoG0qZ<3%<JsYxm=H=ijBZa(=AsG~8Z$zCLt^AG9Eo#3dYE6gXo+bgm3@GN%XZwc^_m=*F+d&o=Sen>!Hlo2VkXFq8=
9TvN$Mwum@#qjN%KhGMmsu1vpIo6F}^YMk#7E8X^$F!3b(o(p>Y>z{Thdku~R<Bi@Z9sBB2SYY-RmyFSHaYdc-w!7cQn+70p^tRY?sWj_f1EGRXVl4v^i%
P<KC?%x6>z%}hLYn>tBBLNuLNhQ377GlTlIJ8!zrPWSGwF`HX&x>Gs-@Wc7Edfv*13<)T}?$!JuyQqS+zoGB*3Qp58zXC6rj!HH861?d%&e)V#-p~zCW09
nd(TYXNlpP?HO2c_TAL95T2VdDrb?_@)m0%F)yHXe<k8+F(LZ&W5w%)pi^e|u)yjy?^*cbBFg}#a`k^<;IZKF%5Q_63*SofYbGx|i=UP+4iM}pAAQkbH`+
4dgN@}#mqbDP)=!C!C*k3zN&E*{7R6?Dfy@K+h213o3qdcd>m!qT3~A1iz3=?SFVMC&W|7uWf#M%B_3^@hxTWb^<Sx@EwM5FLl_#ulq;sPJg1wu>1vkeos
iUSmR#+0p#oLm+}1t|&U?Ec}XBV!8zb#&5`F)9#vdL0V~J>iFiiH9REF34aZ4p$x|_WCZ<BB5%=4Bavr|MWqfp4o*L_Nm^PSED_wL#y~GGRkP$xgtCqX;J
GOgB^;ribzGiwIjk*Y6QdWlPdcd9mgy&^QzX0b$sgyG+T;m&)Z@ma5K~r{KAl5iK;&*yY~*-Tz{?2{<wV0{)bN%D+SX`1TS3+Q-~r*UviYsO9gyW0x1J4e
Z#)I*HlM7V$#l2Oi#sya1j4>GeCk@L3p?j-piTTqJ^@MobWgVo!C`-$qTO6)8uA~$Q?*PHA<^lu5I&y#wyO+*vNcQ0=p086^#?vhmA{Q#L%Xqt4@1--anH
l)`dxSBQ)XS7hdDiw6mKZYwBz0R-_7v1O%E5`Nl=9)8Oe#vqtNm=&iS4=-^%Hpm|NYUz3m0RxZ?;lIJgiH&Sa5MyB9z9uPf_}`E-iF8islqCujZ+u-~Zu4
cm%bSMtW9w@}}}u@lCpC#av^mk1Tu;7Ycq9x)}uv~{Im!-cO)t7Xx9Dh<M=w}j;IHX6WxP@y7nTt-d8_4p@&>s?V*m(!t(hPinNpv1NUWiuqah^hqsLbU}
G$;V-c258eYIpav8ZUY2{>S4%Q9X$m7phhe{OmWrw6#w7&ou6C}zU<$aIdAO$O90*7_s>VXX~zHrhX=EjY)@D=Sku;W6&m(3iQg=!70Y2#ByMU=9)G(^MZ
(0KX#-JAMO~5hN}XLex~3QTJd@6lAolw0r6c@@4D37hjH!$_5xEK_jDc+Bns(f&N=Pd$@?4T|6^X@nYBVK92Bu;sPQ{(1P5vTEIR<3ZL6OM7=Ui)CHWDA2
9ZOup`?P~ZWcSw$B(1EBrcpd{b}E6yeC>BIz{kR!PQ?t<6<-;#47H&KkTyG+&~Ymi6HKs@v0DMuUY>@O+~MUGR^Zj>QZMjA`TS1a|3^*qf|d~C5{9)U=Xr
m+I2pHAmh<|@ySuG05jNty*D)G1;s?U%>5+e0k#<By>*zsio^XN7je^i-H~su!DqmWzMQ@FbJrjYo1@aLNbJxcdHG!n7&kzZF7R$@S2FnO#Bqi{>NVDz>0
q2jrV=_Y$E&5#Qg;3!g&oGCT<R1AgYY2j$U9D|}>{490q4P^wuKtXR;j$u9Db*v(t8C?j>_HS;lZFK2vx&XMpmN^yZk&BrFtE#>&B^KmZ_f~>hZTd?AK9b
joWew=C#gQ-XbrgLFzhs@C0|p#2P>GFwqSlA7`Wu*;aO|wAz@ghpp}LFw{M~<`VDq8e0a#?*FQI<v|6HE5?rIw(NDRu3)-q1?<A{28~(AD-!8PlAdb!DCW
YuI{lf})3k=fibff_KP_?PbUoyh&;}n{PU?1POZt0$}Aair-AMQB#MGew*jL11<6F7&N*slIM=8mh(B*uRDg5TwUWvR)VEIAN<c$sG2*=tBgET?bKdk=J<
_tyL9*z%$<ZW^Q1@F8CDxxQh+VNrZ?Nm=hJJtN}e{hn!&3PD4S0dqI4Xu@{LdbKS(=&q`VO7O?o_!x1?YoL&@vxJ5y{T<dSqiJM{_-HkK*E6PoP$rT6DS@
m>Di(_0EQiv%klLw`CnAWxzD}C&RX~GHPY$~Ppu%<SJ`fOCW6l{Q)#&mEJY``5YETW^RR?)CpJ%!g7!+c$>Z{a*wpg00&(8%#8CxCe!X^6i;VsrX-2K3ZK
9hF29+1T6tNd|GiHV7iu&gfzeok`aypty}1H`2f=x+ZP#8VqiG*aKCW0VeB4c(IPV;ANQd0HnjUV9?6mP~1jsG7oVV#5!3;GBSLHd5*Kyu?KcY#jbN86_V
|{M*k}mSMjj%S~J|rBWaQ0|KkA+}^O7ZW_wkXXol^_BZLzu@DjJGFEj&F~MF!;1w{}k&b<bP-inGa_d}L_*uYpD2g!?v3p%JYXZ5CKom7Fhz5;3yxozu8F
ST0)_fq$;O4IoM>8)|e*sRev=iT8(vdbN^zA_V21K}o))-4z#vf=gI45n0)M31`qygo>7FHNI_Q;X~G!9K_U$c*p5ze#uXeh{u@}dda*4*rgPjfJD;j2^e
SG0tdDHtw(Xh0au*x0B)+obd@o0waYHv}yeiJsLD{lDSSC`Q<I?K~MX=<OLm0SWk+FtXpICHR@g)j(7`Xo6=3N)Uh!JA`afAy6)B-B>oJlGdRTOw)7brnW
9CL$`yAv~n3`zj6a8rzs^61m}+rp(@m6)2FKPOr+oToA52%%umwQZYV1+5KrOK<R{F$?WZ5>->0i5C*rrv15^!Yvz0Ys{X(9&Zn3Q_1AfL$q6n!xICZ-jL
DSTH+H`(L_k|fyuCWCksc~0UU-5?F|7H?5^eSGVF{m-oJ)=&tnrnP=W}Wm_mJ+E=Tca*qZ_X(!r*mWD4U21bm^5D#VDI3RjW690fxQZG*9>~NstVZMsIf@
}RDSmwGazFm3kDC$-<8-bDVWx4m!Cd=!KO`;<-YlPQl43NH&zuAP}=!TBIHLxvjJ-DbcAt9HACg9-L3{W(=~DCi?X1Ei3H(K-NHP59`}Fbkd~;VKAdjz$!
Lb7K6#5k(|Y5Jr%x>vCf<YxWI<=@n%2Wk`8tHF+=AxXCV9oK3lvSRbfl%de@}>5qNAKcq?;|C)m;2%RvI&im+w(;FE<~NFA6~#7Ynrpz$8Ab@i(Zp6cD2*
r#S<m1jaW}VG3i|Ue&4RfCDxajUy)gpw7Yz8GFhRk-@>pjUmWHupm-UM)qKY=(j`rvIcc6C0*2MpUfzw{~1FL^H7LKslN`jt@vA?rLuEFF1zMqX@UgpQ$L
a%k*3yel^86K^TWo}n2tdxu1Sl$<6QRe6;#4GhDAVPxfasrzw64XypOyx_>^$7=x}Kv3-Wi$UN;L?+N4(^zhs|S%+i=V8*8rWhH}xA-6GFG#B(w1ecYdr;
mLz0b%LLMahBOGn9o-vIs(lwZPwSkG_r_>IqqOe2S#Nsd?6VzqG3U`!GS61y~}FFZO7SOU$_y&ByUbO@!*@zGK0)a6C9QFa93uBDYdIwnAA~;QAOrzQreJ
bjv@RMcu<n{gcAmvCYu3SzNvfN>%PoswlH8+M-2RP7a)}$ojSVC6hA>HmDO-?$4gw`CUE$f?%GGo;qxdVdunL2NRAx>DNP5`J0?h1NJ79gs26#xS#T3eaw
ZyH)7bjGZ$6X<OetIO(IU#(X=BbJAh`aIL4bGpc@0bH!ch>VG>FLQ=V6pC%hB7Uu9k}gQ4nnQ6!SAz7ZLmey=6PQ7|<EjP>eq<p!cM#h7SH4I`suDs`uxj
xwIiUdWkUl?ub`ys#Q^9yG7_~B+ZRK5qw}`&6G|J?lH;4^#mDPvkuB%mO}!)(pSO6gD2#e?vlifMPI)dyi5xpJgipud2n!e0BQ4M=d5}W{3C;&&{)6;X1x
h}3nejr6zoE|oxgDP=-HHb<h?}szqXAJ>!Wj44n4hP4W{K1e@kIpdzO-zx^7Q2S)TU>E!}%L+W~xFX~O6HysuL6Kb&A;X&(eY7IAhVew3^8i*t6F?ppU7n
R+R9qN$aA)Z7QfqUD8XSs;?jdYMz7cKD^wXxwB?k?|x!?}f{L%>D6tBgATc@jJcPK;3b{d}JTYwf!~MwNVfI&27Kd9rCl+F}g(V(vM4YT7cd<wKlCl`=7g
uSfC#=k$g^QyPT$lr3^wt_cJEnU<;uROZZ-;@cnq+l|B(z$$su<$#@gj81SyZ3!1DK?N6bb$!g!!!N4)Pm{-alw)!T$-vV(|Hq>`-iA{2n<TjbR=%nthTK
bQ_E#S^n@ZN=Q5x)bI4OP}NVZ~62JexFZDjIl3iiDepjXC`3ej1Hn{{;SWubT-MU@o*G=nonpE?*xE)-PkI!DV>ApSCmN(!}8yzjBak9<@%s>+|GX5ZE4w
8n<dl?=vQR5qn%DkN_odkFA;ZcUCL<`1d`hE8%vI8(M4O@U9D&;rJd2B~G!AQ{zHEDapk=AEtc@hbk*VG+}E^R_Q?jBr2`Rl%+-COI)=M*beHe#718l%}h
%wo&8w4B9v5VTt64r>VY!ri=TZ!2#Cm=N^Yq&yKad#Z^YgwUZmj<YfFBLZoqZ`L*9S)67AcV)wflJD%^GAe*ecpoMBQU%d0L;Npd3>v?_&JNHs+bT(u(5k
*I`xW?NqkM2aa?9#8*8n(MM>5KUiFG8z8)15Q~4<Hdy-d(JY594HsDigN_#$SG?Y=q@oubm$AFXP@G4?@TQRP%nO)4UmPs&c0d_!8ku0wDn2vFDTAS2Wyk
6ZC%2kU#(SQ5(&mIdHXLg5@(etB2k?bW&(7!P>K}gZ;fWzrlQ&d*QzDE8~v!&%Ed$aw~W_cT79cV$9PK>M)2R2J$267_*c<_FK*dnb?Rh!Fz=PGQ9&<QdH
_Z9N)r`zM_*_KF??4up6rh-D8oJ1sGPLHWYq*j>brmg>G>Q!a|a3!DHse#NFDExT-F$bFS^z!?HJqO`br_Z-y-X$a3gsxr2dV)ALI0BcJ-)nDiZG}?9ic+
lFV{f>UHFvgVkq~9iE_i(UG78&SfWH6x8Wc>%dx`MF~LowHG5bQ@<iT@Esx4wth5+o>SaAe4OfU4CZOzSxv7yNl|+O77j07dA6xTLN$arNg`z;3@#}Y)EK
@vj+47g5n7MFEcvY(@v^%L>V;GGf+S1?iR~w&A<(^IdjZvI1F~l0Yo6>AR4~NY>g<|IBeZ8i@pM=pz&(MbzUUSC_X*JE9%|Ai7h&wu_=N(xyjoRQurSCr!
DXi&O6$K#g<ag}U!I<Ku5DOIi2bF8T}ie534nl9;6!E^$FU?q(pNdUd>`iNr7<DRAfpQf2R$1(IB0t;4DE}i@|%q8t+FxD1In~h)w*#Y&*sX0;!Xxi9(Z~
0;Kx$;s}7NOJxPdNvEkg1JKR&9^>>8bSqp0WH;A9mWI`g={y(1xgC~V&$yafF$W!WVR)gFCT0p?fbseoWRkFE1JNv9_iqUWa(nuplFNqXz-6jsb=m*>0vJ
*bQl*V-4ujt{yuBDm1Sq`X_lFwmyjHu{7$)B@fYg|KB+sq{%x(0`x-tT)ZZ*z&%0;pJu4KgVI>~CgA`9d|r?Y}x^Vry&o`D=8d2Y%p^4!*e;&@laDLj-f?
!k@RFqj1V1u<aV5r{zX*0F3b3bbv9*q7OQddAvG3KX$@o@W#Gv9HAI>A`oc9j_4YL-`P4`_|6!7-h8vGup6PjuJTERsba1mj7N@(Ycjrw?s>M#M)D~%PWp
}Y_rg^RjihDJnn?0*0(<s@9^Yn^b7wIMt2%;4WYylu^9aPD{V<v%In?bD$F{l#wcBt-I~dPu2T|`SA^UM5C?j<q&ddu7Ra*TygqAQ`A}uU<V2it^Tl0CcO
U7R@G%wrDTZlA5<vibezj`?tM_)liLh9}^9zYfwXv5i<m6|xwi=H;`OP7+<Sny_OrQ!;JNzhPDg0X!ML>N<_$c%TA6m++vzT@8hyg;zm#<rUr1j|zOLl@7
E=*F|tlDr6MmQ{*GiPKhAb1{!`$rs|}O96ZdS&MDKI>Mgd;1r$`3)&0aKO7`ERrl`NbX7h{gQ{W-UVTa?X0ps77J&Q4E#y04AJ`0#Nhq%<rh_G5{;UlfkT
uM#Xs{&_J1XwVcT}+scXeK7b5K)Q`q+%kE4M`JAuctTZ4|df{9hGolvn%hi*FwSb_fXqqKDVzk0#ciqud0baLyS7?&B{hXy?f%1Ymm5DZ8_}KttiNhgf7g
Mxn^uV4RytoW`l0d%{Q=e#%R$1d?2!ruOst6b4aDCuPE9{P2LF`{+H}jMk9Te<iEs`rqOYX`1B`L*}2_FMP%T(mO1Yr#1@9bvE3uIhM_H!vDSl?*>6<P^_
sW8q^nNqlOdaq5QXVQbNM`?8#fV)4hqwm#5gNYG;;D9I=G`kT0H0*~$ZJ;V>07i}a+>$TAZhELDN5gvitqRxKVKl&BXLXaf)L*+>og0nTz((p%pf(#Lh?f
j_Dv-)6}#Ly{`;nJT@_$1O~7{SZf#fwp5f!epcn#5U>G$<Qty%D7E_c`+}_Z=HGWnaj`m%xiNk1_-^qWGkBLUEp<!5I307(Cw11zSmn;TC{_TS68QvXsoS
^Qw%RavS(V62eqY3lX}N4F`-uh#i-#~0<)=*hS5TqMRgNOm=+B~z#>3etQom)VEnMfaS~d*PO>sMQYw<_b((n~EK<jbyHMAhECVUms0DqT$YHQZQHm}LVj
tpSULF0Q#QF0eP^mkv-wYwqi4|D`M{l2Pf#qrQu&AO&cIJnCZJ80#R1K$|QR?NYZEx&a#l%Sv1{UICn+(RfRof)SaZXp-zcIs*Ayg%=ZaGs3Y7S~g9i`<C
HLdo?mf*VigXAmYp?6et0ksF9)>8^i+GOoN#5YmCr)oqeqjZiFQ6#SOqXp(Rg+A%;kygas<o&PIB7$1LHYd7o+cc940$RNk9gu>jd4+5)EvpH!S`PNOxMy
}q({P%`X?m{j{N_+gWtLO8E1~-Ac00c_6$yBJjEgF$$M{e_4(Nk|U=rrvL1oBL-!VjJRG`lC93O7bAn|#&y?6Qg%t0<eR8BZ#0^#A!BmF*D)@M<s@r15s5
@Y|*$)BmcP$si*>|=j^U^A3#7bRj2Nd1_|-y+?pn%8vzj#eTml->ST57g6hgdd;DXHbp-`LLp}plRbt-01j*uH|vPFg+KPl!G$Wk##deR%Aq^dOWK`o}l;
m9Qm=T+R#COeDJAF8|FAjH~_k8>hc27w#R8Br%xWTtsFZw4c04%2$lO`xnZT7Oio7(jNE%QMIDa@#~8$WP&5)2AUXLaqugbY8xEtF`zt)UPE(#c{ONr$k@
DB-J%pcDLG4GqW1rL$MoPHX`BbS|qsb#89#JM5$5%aY)w_38^bCTE7?Uj069+e@e&kahz;rYMvs|4KW$Qsc&brA-F0mw=7WWsxGJ`qyIrrJdcsDF3+%&Z8
l)#tROV&;LdK+;lztkO)q!#{<e;lhUS7yp2opw;=AVE=y15)xvJRJOoN#mQXj$mwJ=LgEI762BxV|_e!WdzSJQqq)3^e_5h8ewInT<m^UK2Wf?n8VSLu4!
ih^w!D)e$Ix~9B*qzdRXPEo1!3T2jjWS1c5VQzh5ES1<yBzK2n9-zBVSZI-=JZqY3Tpq7#!9jf0HfYN;c*FOu95Ra^t**^dpUKLlC+!IU;=$QZr?yIv5Eu
{=q=;HFuT-8*B0361EKGrGR$9uW|~H?E9k5cAlfyWXai!NI{YG}h13Utef!tG?p7x>OWE<`XknZpa@8(vvBhvAIE0sr=D0d-Qp`t4JkLe_SbIuDdLNY1or
kJ11<xY^FyQlBf!6NQh<$ME)G%lC6sE>NFZ??8$oZ_zBh)B}tw`ZTxy{ty$?P7N@zMv*t+H?3m&p$XHJN$Yt~h3ovP2`wh@Hh{;E@)iwUHpb1j;3lBU~Hg
m}aHA(lxpj|atmP+?R{PKFOlVoYlMN9X8s=aqa{u2%)!c;bOFspB=3MN&1jvxnvYP3Xe>FFir%Q<|XQU_$L{Dz$mrMSd>L^@9lpL~kS4hvRgyZu~1S13AI
kb*lf?$&90R@#Do<tZG@qapbAj~*R!v8^A7YXe;R=&;sbaAiw4M^=JzNU2#iaI%Rqo5Ev;E$kPlvC`N4LxKJM@uxQf?6GHW&L`1ZU><dJ-X$=_8H5X0{wR
nC52`Ecf)h_bO-&D3`|9Ra;Z=(QhN_kXhNex(h8kfw7xha%Sf!JqOs**j9_90vNPwJRrOiaZwp(8p#QgB=DUTxzp-^)o(n6j!ICc?YJSJ~Gdm>DQu4J64w
Sj+L02IrZ4HfWq64&=o^mGqax5<p^Tx%BQ9i|A+A=D>-Ux@t6N$QvnIT)POI4aggxTeBh4dY(CXDZOdVHxU4X0f|B$P@hA2^~@qI5Wy18$kt5d8G-Vk1zI
~pv4xq^bNhKFGCe%zDO`4&%7zJ4`35J8C7QD4Pip9SfF};E%xux6`ck5^g~gI)bofO!9mEd1<TPWV{b<sX1;nV8qF#;UC00zIh@v-r|~OpI;qm@-^+WsWF
r&6l0n$-e}dj!*OP7tk>n6Ih-bM5f~CRu7f*&UTfK=|eIW7766+=v0_9N`7G?Ve1z3rOczu|COlSv5_&<!}$=NCmi}dV$=&dk-izjX~Eh#)k;Rh9X&V(u%
hPkVtH8t>5`w`@R!Sg=8j!QRD=kj)ri-d~_%>{5&6g#Mtq8i1tbj~g27C&1EQ&U*lrSdvzy7p35gmPL)4xP>>5;tuiDoJ3zJ%JG-Tx0`yb85o1H;Ou>wl%
mdsTW@Lzf5RHPL4cZkC{KeOe=&CpM!psFTisdP@<GsgBn9;C!NQ!XwhY5)a(dGdd$nVw%8YI7|EU@3@7518jp}~IeZcKg4rwUrs3G&r!~RKRuf)X4HLZPN
9V>4CM%09D;96<5drIq`e9=`b#fwEb&=r+X}bR9mP5jW=k}@g3VXtV8xi?G80RMPf7tv}O&XndQ2xm$lPKK0iQM>{;Chu7RxK(~O*et!woN|&XP{80V@ZW
vas0et`c~9rG;PSDX?A|4JZYr?#^gQjyrtGEg}#QWAunI28Kg<`(J(=oAf%23ML%2JTjG=?qhK3y=p}L10ojhZCj>C75TCmzkl+LeP#)PhK(z&hhJ+5KiF
r}~!2YwX2xXMQ#F@gWJAC)hpg8$CL^|wuUGa}IXPM9C1^Ci%s#O>gw1L80BHSj+s}u4-eg8SZL!VTb9Ta(;=gMn&K5Gy@BE<%X@b9PwX_0d4hMvuqMY~no
#o}1kz|4Ph1(}($?k?mpi**dns~mDX{$cI#4LcWDT(2p%8WOGAU5KQ^^Y*iE0^|OR|Hkf<<C;f@fP1%N+kMs2*Yg|y+`v_oC&-sP-2)B0^0H{rz6(J+z`W
k80D7kItl2M5{U1%G5CC_R0S3nU;XY?TX|;D#F$CI(=RnQ^$&IQWN3p1)xo7Of+GqKVqT<f3*i&6Daz^t@M>7Hx4u*FgXg59^>v_{nEvjo+M#&`>Yrh@wU
LhdPBB~8Qj#sHSWGtwomb84BtkI8{fK+g^)|^<enSrK5WxNV8W6n#7j9&7#+3yd=8c8Rj&tgb}79iA1$=dtCNXWy<BpUUEpF5up0JT8^+-{%h3QCi<_`w6
0!kB9*SLQ|EYkd<k@k*f~JkDRuL0t%VYKkP^ZiB#0Ps370tLx6$2X?j?wT3;5ZX=Me-%pX<BKY%dT~YmCXMQoAxz6mhU3J~0a003&>{{fQeJQ*cCNY~qcq
nB22C0`i-6D2E&C00^I)a!C+-pIMzNxT@f(cOJ&4L^Tr^B9W0IrB_98#D1W7Z&j;9JUs60M}BRMhNg!@qKzekvRGUj^3GqwqZqJ|!<3$L|UpP~6NyW0xnH
FLOvI^T$?z&#a14Y&M(19Ad0=FiUYNy}t3p#H8x3zobePRF+U``2L;;Hko;);EJ>;Gu?@qMsh}nM=A+C&XuYBD8+hyxATYMIsbpXRWSr1U`0K=52|FRjI4
igkCxKNH5jSK&E*vpO@<c}!EH+wzqS)Tc8X9V(@`Y-C;u(|W)SLU_iNvuaO2)h_OiQW+cMt$$&@DaR`->nSyO9NAw!C5gY6B3;y<R$thwN8lkhP`0IWj#<
haU<*)iW1WMMYG>m!*BX;_K`4ilVMS)i5KN^c2|H>}U%7D*`XH;_yem@J7Ek?Y(DIw?C@eZ2_xI(buPnDW#UK8pbH13LDuG@ohj!a%`4By#hO6XF?jt1K7
ph2<P<&Qc601H%A}AF=rUvMWthOgHxp<dbvT1i*#K!+I?F1Mc@72?&im2tfk3d&WiHUb0*;v=YvP;fW{`XKRq7@6tnW5@$VZiJ2Lq>>&9+>f%8<FbM^y)8
Hyva%NaP3JL5WT8)Gpa<v6&%z1}<)20>)zTpz3;9d4VA>xU$J?>ohI@>d=l6^tpsj3gjQ5QO6Xzg3I`o>|q8%k?9)<Ew@*)UD7E17@TR!#%(k5+CXl;5-q
>nLn&Gdi(aiQj+cCwX*_u0oY2Am$P=YRQOztR<QYrVWE1%m6eiQK?>9s6TB8(3wI18VJD~fQI`0^CY^0r(E!g-Ug2!u(2iK^KE?$lMmb5d{KZp)aNX+Zu6
{BZFH$$+LC9l276#}?WPyW(2s_=nyiWRfKgxUd<s-;zC*=+Ls^40{Xo#EGI*^Z8(m-0e2NL*_FlN#ZkE*@n02Lt(F*j2Z7CKmoAgH3Q4D4MI<_ri5+FCP@
DM8f*mOja&QG&1BzqGZ$}aWEf>@7`$2X`u!^ZNriT|pQ7@3>caigKZod4iqLGLx-DCKhyAH!w)G7Q_#dCg=EEV?gbWwo-A?&sbgd1(<m>v>x4{5h+5w}#F
<$tmDx6_;MGC}cYx(2TT}JJss)9Er7h-|MUBnrQqEQXA{8m*}zrc|rmc+Taf!Kh`R$@$E!Jf_uS*Ds7*oRb<*G4))45YYY}jx8qbkAmR7O-obVflI*bshn
RKLuB9SUHIbXXfgo^4Wh!lh*{|-sW^(aH8fnLN$!#3dE(t(ufcpW5X~sZDUzkPn?(ABjX}5$C(H~bQ(lksy(GYu@a1U82;t90`f?e2{{U!p<4or;G-{sI*
D7UqjJ$tfAL5IEXP7rIF_3-#%*-_f_$Lp&sOPRKx1iU1O^swpCN)li!p#BrFm=M{Qhm7ivk!+c?bunK<o_R%uGD5xx3;z;ON2L_UETSNL^?E~s(-WPe5{E
z&E76L@Rci+u?{!Uu#eSPfog+?3(iq&Uwh0~Ly;6+b62pCAirq0mBHz&4&=NZVj1M<^l>SmD<o9yO%>eH`n1Yoy4n=+t&pxLH?hCH7R;7S+Y(|8i2=(%!R
+@#1mXlS<SyydvRB4X<*~^mA5GHyj`xBq+x+ag2S*IpEacQnKd}x72dQw4Cf4-Uguuc<jZ57BF_VhhBK@&m6+V&!~A5JY}DGp=ba%x>$tpzbmdH9e9=R#*
y_i@l{^%Yak8~hZd?c$U;kn45R7K&fz1VyCpaUN@Trv3aR%5FN6zw+EI&TC_p)-bj5mg63{oX1=@t-YQg=o~I<@p4xT*hyEbMl(c5OCeGs^u`1l*xco*U+
u9SnMCn&(w3TkjqnSXiF7lMhG9Z2vdo}PlKMKEZeu)ALRx_`NUiKNUsO+ho!93w6fY2^z$o*lTq;>Obe4SRZ`*2?5yR+MNai)%+8~}+RF0)hMfN9`Jl=lf
P8c!?WBW+2cX7CZQz}hs)J`wVA(Qj)1Xq$4z0sYJ9`iF5vj+0)jwl5}6GT`Q3k=1oo)O}Y3wh{`4!hyYZ$3a0%1`R!s8qDwecr3$$t*dHC%}Neni()oYIs
>Il4Ag(0qjqxP;jc)XsDA=J;X(?g+Q3(3k<juU{cE%TY~1CFvs2+b90tPZk@9&u~7Q?-p4|nP@<!nLPCD`323P)g$1aM(%DN4y(B#&venUKen&b2`-x!$N
MNPvAY@A}SkI9Oe6ZXhP{RBp(cJ#6Iex$G<J@~ItlZJ6V>XP|QoYQnaLIcxsL!EALpqP6EA)^e*TjiWFBW5*)Pruy`_nYa&;--4xpiaas5Vf(m7(KS@5#M
06iy}dYA#jVjso+0ZCIn~@L+4X$?wIV$jK5WMON~+RS|G+mO+BoPJfE%BY?qV@+N${03PV>?Y{c}p}}rnoM4H%<?F3EV7MgFAi0;Bp{U7EFEu?fZG{Ze#O
bO?fr$JCOlSTNA_A?xzjTJT_46bXE9NNjjnEj5cuHcJc<Du&EnQ2!Km18^g0H9Jj65e-kVaFm$#T#ttE5v=>R&0gY~SSjzm8Ojz4iZ<i<Y(vK!wZc<DLYY
sH~Lg;QBx>#kid*@sKJ;H2Zz8esSJvP>TZdW?YgV7zs$n;M6Mxu-g8r)os0QW)S-Vi{w{zI_e7(Rc8~y$P7W?g0G*Aaen%}(tTJ_o?Z9+wMa=L8%K0K@o0
G~lcRv3D8s|f=*QI?LFfK9ig9p1IKvBEGIb)VEs?|v)Dth{Y|;<z1Q)TFSuZ5?1rGTs61_HObzm450|Z64O$*Ef@<@?%(ep*V5oaEV-BNvcwOJR|cOZ3yR
0oZ9;N;6)d<vZrt?sz2zv=#-vJJ@jh$bYhLTO){HwlNdR2?ORH-WTt3cf7XNzANd__}k#OBW|)CF#U~3ntF@{OKfjfa9r!X~40g@~~uM1h1Rn9r`kJ{VJ}
wQkf@8b^&|Qsd{4P0bZCz!%`bvJ6xxgNsRH?IGQ2d*<`^aIt{ynSr^{ni4$GMOU5y!BV6SPbMuMzbLrXuqAe87ur~H)gD}`fvb-5amUZ6KTV@wek}N`m{w
a=7(x$*d7HO2cT9Pkh9f@n;N7dF%SIpla@OE`XAwqSy4RLcOYZ6TGRcxjZmWy6m*Kud`uBYpJ{owWKU^hM?#@UAE$KproWm0JBx_K*uv><A@K^vrlIv1Vr
ag<xWcnp}eqzP!T((VXeQi-d#Fv<R<x|x+IB5{uznw@tps$h-eYD(Cmwzk&=J<k&dhq8dtv0<;6VadO<wxCYzafS4adwLSI!}X9+a~cQ&Fsh2%*wXYf$-W
xzc{3(~dezZ`(sRDJZe-6rpy*THAMGCS^;khNXCs<T&B<&ah4nUIAatyC>PFrbySC1Mhp=lpyUjNyz8)GUX2?ffH$7CuO07i2!jGL^-%sIYoa}Zx`i)&M3
JnUkkrY{|qc>S`6Vt)!yV{x2ia6tL>5w~VIE=L;LmTL1z9@aBjG4T-wSZc84@=XoG(M@mO|>@iF$;Wozc3g|s7fy(SUj}Srq<keJ%!oAIV{u3LP`ekBBc*
`aSm~qq!)QdiHC_kOvlRhaw<WWN?h<99O)2=EdWXp5+Y-w&ibz=c}DK-dI)FLT968$&)RxE;O8aNZ*eK<T}6sIwIfC;6Q?^Tm~jSAXr!nm^STY5a4&BSVD
qER?vG7;I7`p@iz*oF_gzKm+Csv+Dzuq(E?zJPV6cZzf~!^qr0JpVUM-F<?sqfU8P-s6yuScn2SXBWj-tS1zxfs_FEk)ETl?4wha2=UopjxK^}JBrR)eKA
)=)buGH6(%)^n>tF(}eUcpM>dUip4|j~k2_QhML~I(M;WIG$6>e1iS48V2KV7)b#D4#ORmEi+3?bN*JI9MmyFnZ2bgpKW+08IWc!P)$d(hjW7t+ON0s5?P
C=Y9s!C8X%P2V7V$OhGy;n!`p5Bl0s)QI`${8HsOR#{e8*!_CWhWO^2(xZV9?mS+KGjLLhGYEloWMSk&j{)ze*y%?0rU=)taTt59<}n-qJF1<h&;v-gjl-
pCVQM<z6my5Oyrphl3PmT$=$SFYtI6)#`R{luM=cxEMR)@1`5P{(iS;=7tJ?1hxk_Qb`xFK=2Wn2-J$hsL-YL{k73=vUxeh*6N#B0~V~6?FYtVcBq|i$b^
yvov?TUJYfPU%5C#;A1ltA6yS^XG$ikJ+;~7HPRQ}FJcP*tLI{CRSq~#OHy?#C?<Ygm9owuq2>HRp?)N@l5&kov?VSG%MBUdM%PeKgu)5Kww9|X@TJ#L?a
y89MCCdnB_$$f+r$11wC>fwj-iymC-^lsYGs;}n#9m13Eh0kWvu0;&5y;GxTN*&Xg^A1^B%HqJaCa+T<|j1s*?<s;AX9`p-^6kl_!*mNk`1FlQ3?$K`|rq
ZkLsLPhVZMmgIB}IDq`P*^Km!6;rq%ME5_$kxi(-TQzc7<607If8xu4i7q}Z;Kfv8bSCUN=^HaD{B(yUi>$gSQv5<x#n_X6Z1ue%A*fkC+8F0zh{1lqNJV
SiOL=q053&Wrq>%V6_c0<(a8wa~<*->q*-w6)U6fwn`H~?{U(ZmuEa49OkI-g-LJX@-6>B+YKLxlbNiaO!fCU3f`KFLu=!GgYTZx*7X_HzBuT3mr<P~%GP
W#c~{$DtD!mq+{d65=q2-g<5wJK<**$VresJMzULY~0?q4W2<i68{MDb{KW#eaJ}tltByRw`q>5?UL%T7tx?7#_Id#wf=q-`M=mhN9Cew%fW_hh5GvIeeB
6E}+#K4vVlru!fs63F##~3qQ<HP2*rFv!%ACD=)JS)xp0@KMylSfy=@&$c5GZuZR<b{L5VtqD%+N^b-BRP;B_@qo0#L@}tSG?E=0WlCDu(W3WLyZhd#sT3
>|v<Am9+Zs+V184@;fozwnh8fssWB^iMGpz5axDb7mpz-ZG(=W7^pyp5*}By0L{YGjig3<JCgS_L*Zz09&;^UmBtP2sb1J-*9AdHWuuXy{TF=rc}L_M3K*
od+YBc&(+hye80JAwsP*WciXdry|O^?bVM-DUl=jb+Il<XaQ}W5B4)e(U=?otPO}QbRhDTSkP`cno1Z3SZI2&>G%SR*|1$6Nh>TTu*uG5C%zHuq&7Obe(w
J&C+Phyov5gC7YE{`@NYu6sE@0IclyHn%E^EGgyfH?o=p?!e9_y$PxAU8w&0+2nuMbBEAT7-aPXrP9%@N~prA+Z&=Po^?bb>{p!ly9OgpA!*UhRgKit8`c
Y4gWjcEZx?Q`Za2W?lxstSbj?gxt3y5al~Go=Tj1E;;38~W4yo{P%w&sp<F`V_B9s_xhO5Dr^Rjl;dAlY|!;@XUrN%FDCjvb3|nF4chF^=K>W&!a1}D8J@
?N&uqgV|)SG?)@ei%*1n$!AF7oUsw^N<`)H@F*{T8{#wMFmm3fj2p=K9P%uIAD2dERF*3}Fdr;L59$RS1q93}h7|N{2ltA@n0?9?Gj4a;<_-~pYpm7sHO9
TR0%q@w4`gjGf;Lm3H4<{EL4?-}b3oiTdrA17$-DUl|8gaITS^ED2txen<R;ES&+^M?uZ!YE~6M$O_dTSpn2ZG(;26CqnUyTh;y=a!d$5T9#)@)08(*o_K
PY*)lmH=?Yt=iZ`?TDvtzB9%;$SBF}0?)WDyxxwmwe(Rtof)3u>PC^Xf`wzZgYL*otRL3Ivzw)6a@mjpsF+$5Cu?*HC~d#X<mhYmZTBa2s6+h{(OtH&=KI
`~0*z8#XQ9A#8MSvQ%d@E+)?sIkp4ZWfTI)BMaNCExDx9M{+bNc~TJ~58Az1UVDDyAH#;W^DD}W*qIU(Eddyq$zSv1DK^+8R{%pq>DQZ`XQx=YEsi0%Eb*
dErD6dJbd;*=Yw=N%`@&U94Tc1dKJn9HvhWHNpBPdQXiJ)x{x;OQ<nb+^?J6A7nu@)`=gqkxY&l}X6=E)&|$4z{V{N?D0+Mu&8*mg1!MLwX}#@0X|4ARUf
{#VVcgjcL+ENwFv87N)9zRvybzI06Q%5ODd$;slq=U`0ui+bU|5QtiU%xj3#0S3!C^arWn@W#sv0GNLm-@I$nff7N@l-bugwXHnvaiVW={8(H}E?3knU<p
)Uq?+2yq@eJK4A7RgL%`Ud;OkZ3}q7N3A0t*4IAW%2;+d(w7Xc_)~t-cY}XGLf=<H{${GyT`|<v2oTD^g+DPC0{fkn}deNZjhtUjD{o9?0LfAjPDbPxb05
Lo`^$F)D}5`w|MiE*h@Q|11#TPmZEY`2I>;=GN68g<u1WU(!bWa3W}*lLdLJ!y53W1$wgN(zG)LN5jf(dAWNL&!QpOmu7JAPkRf9o}-qnp7O-Ta+hI^mzi
uiv<3ru{`bL@CcZ2e+qb6X-Y@Vb_yy1=MMJ8aZ=b)in$x(dB}?4L_9vZ;)x_C;-w<hB6b}wJQqP?d!SQyZP$kRAAr06mjIr(q9N7^+{wg>Cm`K%JOT=Sbr
o+?F0>q<aG|dJ@tDO3u>KC`cxQ){M$OoajNjNHvip$-Z?*AdSkBq(d0y-9rb^0YNrzcMuyhJ<Q>!PS+f2yRO<Cj*w%Hj!TdpsdI!x8@2h)(eX)?^YSUxCc
16Z^YXn?Hj0OUG#e)&Y$$gs%Pm^sn~3*+1x#XMH`~g{-&l#9gfs2ipyzgC$>VG0y6M{^e}X%-l1X0mzDT0iV!Af5Q{q31pi|B;IK?CGf!2-@WZDliJJt9$
#cb+ej*OD1<u;b|q>rhDyXH^s2Fu=`Yn)w=lKJ+nM;7l-Tl)2L8=bAItIW4fSs;8gXt2D2tJ54#L;tHoIo>56_^*ip_vskC2Zzp7leY?H`YX`23HMXLx~v
$gs|xk5!9-sw~N5OCU;B+b|#_##(dKA7wDe7AKo7Zn6OxkG|m%V9tlFy!rVQtr}lp$LFA95by4oiOnb#rqK*sbds=lG%Zg}x3jY$Oi9g@jWNS@B=czdv<^
{iSc$mI<Bq@W9;O_qDg=lmT;K(Anp4ZGe?VR%Mh)89?Y)*zM<mWrBh^z`RK|<RR4hj-i(om)ZB+!Sark6fPAHZGJppC79@z5WRS#{5(_dt}svR=d1XiRQ#
X7!q%#SO?R+QpP0(jwgXAOu2e1ol160wTcIh^0+MLJL(po^*+H3-RfvmFRd&a5E(L^dZ~&n>Ghh3THz>HE8PeQm^1;xtkr;vfi$smB`$A2B-(qDW{qFw@v
5OnuQf3L~!k79VdiW9&%~-J)JXh*o;+ehnS{eUa#|O_n#syBWyD9|Hnylv?Dpl!i0S+)_etnWRnSTH0Vj5ywqI4VneCy1XHl<otCSH?>E<)RQg^17qc1Az
GrlH0GjIKz`5AsNcLq27)cCMysiic;erb_B`ITYbHiBz{&dv?y0u1wJRZGY(SY$?Hul1IM=q6nMV|v%8FGr@~x1tpI8|}m0S_exbrO!4as5BHq=!_fQ)3T
9^Cb!lSj(`b{_=T{yfpZWD>~2|1^Vy+_fBOk)Ki*i!*Nx8hRBpY$5w@x0F1D&{qr^h9gSZ9($GX7MbCq-F^6`$Ue!Y`@|oYMh`m1mG_MCX)MEG3=-D>Yal
`r`30qFJlVqRzA)zpGr^()n$MGXcACaav3Il%tS#bOK3<E7*G&T8|L)LuxIMnmxs<v&k-N?IU#G?r@osvsNDiBmm$QSVH<NWH+jM3zeqHC>kzKb1_pt6rr
$b!$>+T8M+YLRKQkk4cpdTrKdv$&Od*X%e5J(>l)CARQ%29XkwA^(%M5MOVi=0PPdQY5(Fm+)vtwiX&&nC(dqN`;_s212#LvYSoeOZze#*J`F_*yAQIgL3
u+WRPJuJ4GY1k~k}%Ru=-)q4xG&=P>uWRmb^cQ*dd-+45wg7GI}BVTm>$nWlTuz2(wJ3<z)2cQD=dDY#Y{5(EO)@|#Z+>_v%u!Y<_p|gStx5KNQIy-}Tz7
V%I%iP&~xP=_WT?nZ(w=H2#t<g=SFsP<QJJP#YNcHj_Zu5oGI-h1lqHObW$>PB4(d|AW9`CVEL%-vYk*=jsatt@Ox@f)|mTDPZJW8o#aAmc*$4(lo_FP<R
FGJLa*(n~XIV|fABZFk%P*`O7r5BtF8xgxd<xbvu3UzockLjkctM~<vC=WiRdPB3?#V3Xqd3=CQ$tt_II=MXll%L9m+W08o2!XSVNS(MK2Y~JLa0D*COO?
*VcBD{SE|Yn!EQA(?xiVlOu&K&$taf67{gM|~xJ{xBpY??L#TaLz_WXwhB$xnjmjt?RIW{~Y*x?NOvap7tdcw5>PVE+WA_Ll%lUovfe@RlVwV1qx<eyiWX
u4OgJVLWz8{KIe3Y@`ls4b-%4<@`sVGsTMCHEJ9RJMt}BVfyKD^d(ZCCvsl)+=1nZ`EJy8L)UX<>}}Vv9lCN#l{wD)}bZd>!?>Xr=)SKVmcs!YCB49em>~
4_dU>Arj*$`QSD{Q?}P)HR83_E{ZX|`^h0EeyWaA05LUq}NIAbAA)ovqB&?3JPlOYYp*c@uRS54RquLezWH46YO|oov^RUD^r6DgCEWR$+8?l#(4^5nEZL
k9Z+(c89)S4^w*|DZH1Zxx*l8mXVt-)hW`i$;1H(DmB=-C*dd%vha)`Z1In)j04m!hNBzK;|5Rxj1K2Jx43@MQnyywGkHb>Ce2ltOPp2bQSGBLTF~E*WW&
D|5MKZy4bPwZ|gVK{<+u9oiwkSPAKGU~)gg6aH!2=D`m5IML9}gAaTt$3D!ZMYL0(I3w6dt(AU|^~^ilEqP>~I0w1tRONu2RgD>|7X8b^e^x|?{@^Bn_2w
@JIrg|J@qZXrvoB5?0=?)`S+diCD~m@eIFC50lnV%Cq<|s`avbmkYBfFw-*w+Aw9Is>GD7;A&v1cS4g@B0o#ZHWN*z8HirkXc8WDT2r>8{t3v7uuj2f?y)
-3g9N<-L8?UrIELFC2DsQ8RoWq3)%k5ndNM9J~Ga7v1b)L+dZ5;%By@ervG@;07B0obpc1s_#~h|y$xpc}ye+3usU0Gxa~H36`d=}?{_`Yj$Q)=nl$8%Oe
>9u;&GVMuE4oeiz4$a`0J=mcg;^fx_Nr3BAxZgcAKP8wS;jJr7Wb|J2M`di;qJMG3qvdq&iY<dH6Jkcx`Y{snA3<mu(FO2Kkzu5!8OME1*9H#rD6kG|-@p
4PvD0^KE;+adKgHs1FBZUgP6usqDE?%v9S=^<?^us64iQdXia&)e#7_*G&0C%(g$4m|i3Jq#pw`b&oioeWD7K0+562P4SY<&xufCnOQe#)Usn$=8f6J>|G
#1_8X-B#HTg@)V6K>RmB5Oq9w7D(Km+Xb3L3>{ecq`bYXkQV+it5OnIea4d;gU_l%5Knirtk|Hm4!M(Rfai~qA|;Z*xpj0E({V=7?_xw_WH;2#L1Ljm0hM
C9Q$_Q=LPk{!D({C_MNhRRXHBNTPTDonyg|q!Qf3Fcc=7=Mc_8-UMLL`+B{2oK+G9m4Y72zLv|VAg+&4r*l>tVnHp%iE6(oXjLm|%E87frFKrSkqTL41bR
xy*_hTY2Pp0I>ZhAeCWsSB64`aAtWt{QQlAFz@C_w3<H3@`nG0FREH5)dr@^^=Og7T0UfB^$R|2W1fU=)*S|0-K2;(5XN9w(%L@%aQC(uLD%Gc-L$kh3T<
cM%;+?)$_iqZCm;?2YM;8_N`W$w+_0ReOxq>{JSz7?vRMFC+>x&fP{#6{(4_duB;YV3-3l@`Ee>H8WQ?J{<kqA<suHJ3b7!>TpFwY)XoV6K_OjkHXAsG2d
~mFgk`A-p;kWX`>2W@7YBNgXfZjOkx66Xd38ik+A->xDY4~hp;bG1XX>u`Nm=%*cvobT@K2I_icNTtoTm&3_jOX>;ei>1PkFCbBccr{u9x+_%5lr@lP91H
t!EqzgN{O=K!$a))_LZVf&n-LjxAL2ni_JKZT1n%JI-g@6%oD~?nL&=c;&jXZ$<x(Jujy5bE#6oD8cqA`CyAbibz33Ij5(#eLJ&%;O8_5YWO;BLg~pcp`L
4scBPZ0*auI#LsuSs9%OvKx5|?IpU7re!EF-}v#>As>NgH)L&rk<H7u8W7X54KYAoz&o29GsD)`{nk2aH|Irr_Di+zD#tz@28!rd#LKZDnm>d8EP=e`f1g
uNf;A81eww7;3q+GCcq`wqV$C%rxP5rGL9tzW3t7)GGQm&@6D`4(n`=mp-@Z6S%h+zuJT_ZV+AyLJi4{H-~)?@~*$#6dCQgDkg|n(Y7i2oGrma_qSW-vc+
5?N~MiKG$tQxUb_C<3hEIp10+gD6{Dbrm2PK)GXWEg&v9bJaGCIvU_SD`(uI=DfQLYTFn_!-6+>YHU-k*Qu8k|Jiem;5__?Xv%$l4uPB&-)3B>mG*_rlD-
M$T_w$az+w5r4pbHX+NKBAX5gM=x%d;p8*Hig1gtnxZw48U&__7|cVefXDM#Pd-_B~KkC1eQ1s(EWe_D@kzO^2jE1E@qXStw|<p7mWVSrogg#4q|!XrUa=
&ywE=$O2E{)6AVkb4*sJSkji2#n5{75~B&KeMQ1KpAz*VB_hplcy|R>89=C`fCa#0zJM7<uSdI8Q@iP4jHnd#eQOSb=HGx$-b%OgN6j>+vO$tLH`*jn#yl
v<g<BBH!X!!VE@~QOEdxO%%qfn}_pTDP%RT!&_7AS|g87A`Sd=myqq}!U`aqLfGny4i{j!|LJWXdi^A%y*z5-N)$*wAsce8)}-;&TR(#Nq}B!=fAjPO<A!
|S!ob-kOGj>_7J1BdPl3t*ygx@-<B;Wauiw9G+=F5uJgk~=LAZUm~se)lLxqd{W3K=7VOA)T7lWPr;Ic{?2KJCWabWzn*0y}^$M38SzwzKH0Ie#2<VJCg<
U2fg36AY~`_W=#4v{NaTQ#mzK!Ct}2)KW(JvMrdmP)LFw)1EXtA6}t1|$|_zYQPOqCbD^X4`~Zq7wY8G<&b^{QFzp?YGA^`X8gT12G*#;1h_gD`>nCE34%
uoGM3?0H)`_|@5X>J|E7hD<kYpUMZlUOyxKLDqm!my4Rr`HHW%DorB-m5M)zI4PYwx#bw0F;j9BI>+&1!?LjHoPS<RMAeOaP6FZQ21-vSfPPC>zJES@ipe
7w*XLr)Sb)OpzpUxL`B$=m^_J^{0V!kfe@Nr>OVf!-+tk_$MDlS_Yq-wa5?IIghuZ8o+wc$=e{7#+viVJI%yom1gYDA9azWYg-gh3=F;0V0E|x*bnla7dS
v}wHH0B)C@)O`4GdIwxAzO<cb!J6;~i&ino*G)ExeH-OXrtSfc~damuY5XkkbPoJ6BjSC%1a9z{WHW;vjNQq>q!MWO_L$QG>oDJ&ax;oG2P==!`~jP(-XY
XVDS>0mN#qWKI7b-?o7DcAhYHr+{NM@9K8UyY?ZOEA~Y)9@UWIZk=jHqSzs&#(_QZXyj)^d3oUDR?*bo9zr4=w`UH6KNYjJzo}+$AD%@7Fa5~OkCefgPd=
^K8WH$0Z|1!LpON*Oh3HFneKf<vxu#@oi^h0Sa|dpcoYcgq3I3wg7M!iWk|PUx7?wT!UpeQD<Fe+LQ<1`{x3pr@LSbE;+WeIX22(-@=%RYNPZxRlrb(k&U
R=4&EO&`eA0#>*1(qUL*(Rq#Y!R=Gax2Jxq&XslRpXeb!Hlqt9QxsH5vcH%MuyCR#Dqazdvw2N9jvKoJ95wYZpi~7K;`I$ciOpF7kY0T|q?>1;3WIawDRn
-`fL{2cRP=`Y78eiPN)-nC61boocZ`4PUeRU{X~u$-UeD0(H<S^A?S!G5hSaTEklXbJ)3WG!m20T58Ql=uG@)D8xb4eBzE+!LT?>0s~g|fx7>d$x4EXz8V
bi-8DjBe%b<-6UoG`#Gx7l{?TK2hYsCN`NIVl3z%WU{UYf;mToWl@36YozG%UJQ77!eO0{3ISTJWhwfH~_`z1?HoqHt`=gVKDz@?wcqEBgkzM?NfsA6qqy
}$p&+5?xiF7$2f+6)wVW$DMVcd3NU*gmGlRwH<_7fW!m<JvY*L`zZeAko2<e|fRpP#pd36NuZbt?)#xu{3FyiGd5Yk$lNS)8re0Kw;rID^4QA@CV7{O=&(
iv=jf4bM{rY5(QYXUi(Bkn~gSpMW|I|QKnsuA)m}MNXo9=lJC@R?rhuBnB8)TM-M7UO5p?DsUA-+Y6Q*-klh4sip)z(*7vqd4M^18IBcU&9V6_niOH6$?q
2%QV~Y}&qddCrr6F$9cvuZ5&bF7<)K&!Q#e62A0iCUIo5CUIqY}%{TZR?#DMndLio3~{gV+G>tCB6+O{`nfGhe!wAe-t?nm~Dk``Gl;i=H+J6#Rt**3iYn
5H;Gn3bq7dyimVa4Tydn%?HHjY5V(jfM+1Xx$DVj*3W9M$KF;Xp<l+?Okl>;@}(RgdNn=Cq@U5}3&K@fAp7EGjTva?HwvrY=8E>A2;~m;x)|*Ge*BJ*#d1
R|Saq+A#~sP3Do;aO#YFKaZ*~cvi4Qq&1*L3_Y$hwEUVVI+8f|(Zjnt^_)G!KT(7lintzRIKN)plK5CC%!uH>{eWf{+$@JsUH0<@kLSp?^EZ3=O=BtzbIt
KoGR3_wpyT=#H}lls%LQ?32Rf2ZMqMrfNw9-1A@H+Vxrf7s*O{>Y<1*=xvCHO*Bg<=I`iLjqjSax}TUb~R6(CbgqoI<A}b8F{QsCivzzy1G>n-X?+kvXYp
$SS4n&6On}syV!#^T*I!?P)g#VkZu@u<HdKHR0UKjJNFs{ZYkl{E4fp8;>jd3Tsw<fOhaox1n6u2EI8T7Z=s$1WS*2|41rK`l*5dYb3OH|dB{KoF^fG*I^
R6Bi&JCnx5%b7d-;<4s)bh?qwgb1;?HZbNGJ3!N@E{os7HH8t91q`#8|4~Ww_2>r7SlW(%rlEuL*w2^c`>dZjJyv2~7qd;&)r~zz(ezBDo`oVD7phsZb@D
;^=4<#RvA$LCP_=Or1bSgt9b0QlzL^Br5a%Nl>0mVE_Nl11lRFLdKO7j`I4#A{#PK2K#S4a2(X~#Oc4jbd*-$n50s1hd*?wLFr?<#2KPxK$#a|eCXW3aWr
4-?Qya7Z`)*0x}{rrKSJgM=GMHNZK0t-g<K(S?v;RGT_e0sHq@r9_qSmgzxGB*RIJ(v+}pVhXcgvN^PaN>0jZ8cj3C6<{1!9Fqy28#L|HKMxm7{EK-sKoB
ow$Dd-AJHUns`(OTzIHtN&P6Qy+W>d?%v+nVP}2PX;L|@r_iP2u0ZAbnEs;_F_P{P3-lJ{uTZ%^^V7Fr_*mcH)W+I(0SDPT59i#u5RduGWewh)P!(|^29W
+?;Rga;V}I>!RPRgb*g{sU(YLJEiW<Jlv<4BT_)A|lo@Fe4y$p#L>F4y*Z%;cl6cxgJO5uh9%27#?`#E^OQVljnJ{e>6IO7l!KrI=_nJYCB24Uw)A5otq8
??prp`QNFb$8SaLxs`y+>YW5<lX$ij4r^F$9&#Q;tK?sRCnqoO%p$0~HMN4GJ(pwO{{b?r_6NH6*^Ni6!PAqgiPsLEqtQ@7sO3V|a47Lc8u*-Y6LsA$o|u
woc}<*Pb<qYcScYG1N|(vnf3gy<~UH39h6mlv&XFac4$Gy+2LQ?@GVKDf7;EY<WDt4Us|uyii4oKrOh9$L#+cJ;ekl8%{VL?}TcX^#k)D?Qf*s>!-sgajF
BA$*c){h31$Sv#bfzeRZPobypy|`VyoYT(j%s_BFb-v68LHW7<mtPAff;n`yuS#5mU#%+R!*Bv>FuHh8iq^-pqJ`f1Mj7?#op1j-Dles+|InexU#Z!Z&|n
qcN=IC3_GN3#TR3q`OZLQB603sSaF*}AZKbx1<spsIQQAIh`SHd}1(5iD%2OzZ_tH>Of!TMZx4D7iad#0%L;W_Kf#VeWN<$Au`VlKrsfSiOG?><@*|G7Ms
oQ>t?DXuZcpI>MwWvSwFau+A*u2lY#a5C<lUrTV1~ykzA&nmRbo%Ma=eBcy+CL7`1NB81t6JdOs<sHk;q++UjU|904!F8VP%{azl*`}V8rtC+ZRGz`V42&
I3%g4_`?8^>6ZqAR>Jsg;(bm>dk7RrB_Bv%Rc9L5D-`lt5~*N03!+eG!!X8v;Z4?0((?ZzqUF0S21T78rLhTOV>)YWeJ2Lzs9RLNEy^<aiby=7Vj{8F-uE
IY1b)gpNOrrr#|j9zXse<LzWZ(7TF{7Jk{c6<#=%f}Tgc#ZN*?)48YAM?NS8%J*Q$C~>D0if@vYpcBJ{6mse?+VVTPZss%hYIPDuU7a>K8r6>;82!*T$^>
k2Wh9xsAUG)V@EdZc6mJmGKr-Uxxh9|WlS!|1r50;8AODYVP7Kp+A^^<W$BsnnC{HTl5^{;}+UZN$WCxvAffV4<sLn^%CIzJaqq*r!*{UMoIN^Nuc_05aw
_2_U>(DJKl<EZQGIqF<9GiSqwrQ}^!?lhWNTi4S!?AaLae_qaIoCMUCVb7lu)fH!H%~2jM?&PSCktHu8-oo;w#qH-?4iZ5Rw57Nz^pqgUg4MB!y7HNRQy&
XGu<BeBwXxim4z4JU`xH}#WIr9+<|wzJ!STj;gnHt;6(}#eU&)4+?O}9g{-zWD4*-Y;=);t1nJjCD_{nsmf-#UM8BD^Ik0DR))BN;#0^qNU}6iS*saYO=h
TKgw8U0B#8-%C-}q!(HIkNxo@(is+LE{^&3cPDs7|^~<qT@V0^i2jy~Yavr@RZNBGVs>*Up!ySQmT5>|&XPCn+7HE$`>NLPVRV=_sIJHkVy3fdufMbpD#@
_C*u6Ys8p+reP~gPYa!sGL2AnEBUg=B@AG>K>@7tT~)nb?gSHu<lhy7c>rxC(9#M8qCIRn)h|>{CSGLSVKzEzxeib#)pFXCG}i^WnH$6g>NM42qNL@l1EW
4JQ{R$L?NVyIVqZ)d#Hkvcnu&4LxH}B%Kz|KX+i<QAjAtK#Q%g<<md2kX<0=1r3Bbnn@337j^EN|yXkc~GpWLSx{G~8DG)-OLQ;_h&k~LWsC$;)v*&_E@_
}W~SZCOdM-K}3g*2O<=H${_UZ&XptR3FKuQLH2ZUD4tqKXZ|!n*371bhC4o_}<T~&h&u~Jz(C(1=7Fa2D9nokp8@h@4MdBAh5w&v**kuX>ed3%5T%5aTM!
UdvBP5!ggSlQeuju6)|y}hD^W86SSn*hk)TV)O<b}a(TA*oHkl-x#a#S2OJi}BIoaE89DHKGq`ug$hQ(HvjxfCL-nMP<`d0mlGR%7SJL!F;*U!8j!cTJDd
AtI0mI*R!R5H(g`Q~2`d-}KzuVuG5|}lirFx|G=0Rr&4794dlT(;O;D{JUQ6l*3sIvQ_ln5lUF})dH!fpI%GY+1-7pF{Em;q-*;}3^9Y-=+SovfmFQzz{t
MI$T=kpY8xVb|yiEu!E3g?tj|ilL$(L)7}RIy=sT`!+1p(|?}C-N=*6jC*>xcLAi%B=(4t?RAxDgs&93dz-KAXao*Vsl8vKjTucWDxE`Xxe-3=(Q|Wib~a
o5M<=o}W9K`!^tzZNf?HKgGBP-vYTSyGT%a^#z~%E1SGtMj^S6Z5EuyisgETal8tDaks~$BEM9w1H0iQ}w#Z9`Q^AW#Oz3X30`2}uNk#>|3Tol!Prg>4R3
XE+ey%r(`MACHr;Do`_dQeDd5eTLIS+zBr2zg-FZp6+4(Qc-L8JZ#|B5VacMZK1~ET!O2E=WTV2&s`7bm;MUR_-n(c9FSVL7?^9K?=@c$E}I~tL8l}tTtH
-(-$s}3V0Nhml5h)1$haO;)~=jK|9zXFcEXly3}?{fYdWR_-ePsGA1e9Vqc{1^b*3SwaUOKG#8p_Aa?E5IBDmx-dpK9_8hdS4PR9|P-I}0TJUsQ1ZjhM(i
k1C7==qcb+Yu0QHNLPvuI~ts%)bS2QR8=t+@f{0@b>qIGWAIfCm&Ab~9h1iTqZ~l75t^?cl*lcE27uW><l*A)G8Da_L$`z9Q}iG#9VTgzGt!H&1kZE3|*9
i~UG=1*OCQ$HWI*D1!(eS1*bj_{zfXN#u#J6qteFyy^POAH*5XZx2y|{ioM7mS+3wdkkGuroU$Flp$Ld=UykO5d26gyck{uXJ7Cmch=G<YPtx3aF39$L;q
-^JzF8Xz+?Q*3z$a`3)a+%I%|h*<Q0<**a(w4D6#=4`f*Kx)9l)G)1v(~X&fpu^NnsnSr^ls5mRNZEPB3q^aIrcG!PK{#2A0(Cg9hx3FlUylLgTIX|+)*0
v7I)rFM%!2RM@%K|K!6zo;a7B5bZ5dK-%~HWRp`{N57#Zale_488{`L2k7ZV<6FqXmW?Mma!5GYgwY$wR2(M#U_S*q3M4O^35*@INE@KW`TBoQwy!KyHx_
Cm3`POOAbmt&vP<XQJ4iP|2$_3^&$dJpfOMrX+<Gw6j17Rfw6G%TAKq|b&Teb1TJVO2d)x8oNs|)>1$~M;mM?cxtcqQ4_tGgzSvN_K_rF9(Zi~h_u7C5s}
@Z!lANCaPOPj<2K_Zq5HWDjxpAD{;UdM9n)V+}pqe3OOUaz@?K4z<JAOb{p+xCNR?jgxP+)##?=(9(D+Nx8a~_sOz7Pd-bB;;UEI<ONNT2D_hJbdE5+hRs
)$y9$K~qc%sWb`7$2-(#e0<)G6brB?g7up``+V^08sqEqzu<~wAng2>plC9ygJw1zFKC;O0h5<?Lg{aX0hFkqds*wO>M;tW+pZ~|H(davjmM|k2GZV&*)3
o#npWx0LPVa3_Fbd&0B5dAb!VZLk$nf@1bvj~F2#a~dE7wSRQSA0_N1YPZyHL4qjFmFFHkI--JgXf1iTm>VEIV={;nZmw@$(mj0kPb>kH_8OIdWouz`rBH
twFrdYRNX)#cH9?ddjOXep|46@ByGMRHEMzwnqr@Uk5~LXMARNL(Fstq`S7BPE31E4h8M)v&fo^@=&gl;oOR=butECo^JEju#uun#rhv?zuiMiYalYztl=
X>5|woIDTXL)10{maf~3{DTDQxkGbez*cteX)ZY#OqxJvYNgZk8CU!#jcr{A7m}+B7v}k;%Ra83vgO+hPhEKJ0gZ2m`GY9g(j&ko!X;gPl6cufV8+1)?*8
n45;gC2UEUvf`ao81pdT2v!%?C`8TU($Lp{;S8j--Jr8m%4y^cUxaAnk1rLk6c*@bm%FZAVcPS%K1FanhPbPQMDF;yJDB)qZR?Hz+P_8Y)~LqI=Ar3{9r(
`sn0-*WzfxOa+kv{f@>)FF-(AuGT>?0EHO4d=lrMpX4sh!BxwZu1NO_#87z|GS$iFj5;2#Zw5u(lvGpz#L5VKu&NV;SUvZkQy%9M<*)+%WaP6su3A|L-I%
SA8<oIsldm2x^%3uiJ*^R~UOd}u!|U2^fm-`Xu!{n0f{3O2-$b-_SOwe0`ZHixI<Gh+;e9-+>N85<4dGVA)&BAnIFj*%tlgjE1!NT4C8y$q?yg4v&k{HVU
>tO8&9>X}3qFAf{;gV&yQ`l{Ulg9IeVSNmT^|Q@<37zCNwvE(r^xUi8@TYEv}5Q&D%BvPygh6Vm9!a&;~wS9g*_gK7-XxQwp1+SF)WY`r|XC;jV2;rQozw
%g?B#bs1h4e1JQ%{CyH}W*ZIdMBwEh3PApNKew)9K22?Rw%H=h28bg+RwI@D#mH#-DRi|+9{|rGl?q=3Iu9crqC;h#~n<JIUO11Ok4=9k8)+K9BUU%us<V
FMJUe_HfR_8}kMB5BAOpemKuuDr7gEk|O`^r-n0WCr4fICQDKwCqdlz(s<;$@l7j~P+#dBwgBGq#QO2E_%Ooy7Tj<=u!Yk4qM;vAaX<A5NYr%f+L#cJ;Q9
R58qZwMG~8drYGlePxG1`#b$`pln|5=9}R=ljtlty$Nm_2BCs{0w4{xOe}y()_!fD$NYUm?m(PR3l5Tks5gz=#eGK&mI;C#y^p&FU4H3{^L!&&wZk-q!l3
KClEFeRe?moQ7Rh}$)d=pdNQ!G6*-e~(#c0|zLM(JAc_S45lUxtyPhSyj*u<yxSiC-%kgZ-0(iEdx@x8C*G3<&xvQ<V4iir6z3pI7H@H0Vx_|MBTS}h^|i
<flDx21hHyC@LX!|QZp+6hFQa^N(X4rQ$XEvt%^a{p;dN8sjr&>1yYDb0g`{9dun=iBH`<?ZM);5Ii3evpB_u|q*<*i1rHl47_5v^F5Tz;()8e4TuT42-9
w7l^Zj=7WNW+}gQ8^HJwWBw?C)x_gtzv^6^$>A^wes#}@ZJ6zywGBlkAMNrt$1eK9M!NOG~GPdhzXM$*xK*(J?3thC@((DZJ)n2j~mf8xu>C_j-TdiHTVR
u>V>J}$z?VVzqwH%fUB@|<^(_0bxL3tEYcHlRHNyD87pKJ4Pw`SAqLLBvE#WQ#UmX_VNAvDJ6?Batu4!n|g{GFbKN2P>w+$1VaD@1Q2AF(^ZNPYPGn%J$<
TAVfWY4Hj&;kQpGiE!imdbM=pcvmw$OEIMa1X=`G)C4@>YKv9t2V!j00Y@+2t1CKc{)$*IA0S;$5*b#c4bdb+0)vwbZ{zvt`Ev7xT=EC~`*wL^{7Ao{A?=
?$^GCd!!WlMpNrstaZVz<>pU#>31Rg)&o|6GSnuokmOFC2%TZ`_ZMDq<>`OnDc8x0@OcI#iSDK1Iu9rz-tfy$aBdSIzPc%gUtgdR~=l)@M!?{v4HS=?=!!
mnD#n_y`BOu;NCRj3LW-!_hhTHgMqyxDivO*DH51r^gr#F47k`ACb_?bGs_s3~`yzz=-(krxSi|FGhN?dur@Ek+p&v}tzOJ5wGKu~L6xix928mObH^D$pf
RJ}_U~Uh7)}kz(I?%I0!k<y!{N$NV^m%BU~vjdU3y91=#W?$F;~y3vARfEc>!CD!fnq*hL5Z&-3X6WOQxj5S3Kw3GSezKL7{Eb<VTu{FF?0x{j?ttX74jq
p)*m-BkxNnm=POn-{ZXc6vyNZjr_30Or@V((;766pvaeAr)4zFqzP>>hnkfB0aiJ~A4#_>uH6nb{4;NW=+)im?)B@l0ImMslR;y=!!lF;lcbmfIfPO{#7+
Y$&#IW41397NeQ$e^s%NwS*Jtq6Aj-GE$5%7#RYol@N5<T_XBB)k7L#Ok2&{b!f50Yn({)-nyW!O6~O$Cg-WsGZ%T(xeX<SwE?`GX)Et3!u0r2kRr<L%m#
5Ra3kg+#@`xtDKot)m}tq1H0Vn0@J0JvWJg1_W<fOZj(<fzsojhI3oRmM9vDj;&!UGr(D>S>sMYqYH4o|-2FM`_n63&jdt5sok50%@Zq7^%7_;HYoV;g3C
)qrO2`hNTx<HNRmO<9L$*{xe%9Goa(T~w6WixxP%-R{Q8;ii>6$>-rs!Pa(TT%%@ROW{RPBl8$kU&PtrE3MeUt%F4nuSVR47%zH+6|KL>FJ#8d#@6)O~v=
5aKKc~N>>+~9o1%3clYB+*~tw7%5H#2dO3-};MQ|vKziCWwv3$Ni_Av!0y{Hz6$KqxYA;5YoxkJ>8saQDxoz>S_|1~bz2ECH;u6qRSQgtbJE4*)-9+&0{*
wA8?>Co1cUOQEK2Oj$Yzm%>^YEa}Pf8+4Nkml2U;e38dgL+*cHxnGfP0j1Peg{p51${%o6yM$DT;k*WOj|jyHrEul>$xG84X1&QRQFm3><%=Z|F#-oB)$T
skA)S@;~oLg7X=>8^{0b2rR1m(Dq9g@Zj0DiIN6xO)9ip=qZR|>L0n#JskpF>q(QvUkj3a(CH=$ywyOopE9~>@RCXXB#V_|{g!sI6H5k!-O)KSO@J0NRv1
P_ZuTC%8g!Gxm>t3={dNACYAEJDtX(GI#U7a9hU-HUd=aO11m_>hZU532MRg7*!7arbaXyvOpg~b<vQ_GePNpuM{WQF;Vc=x;dJu<}DYWKVz=ifnfbKCeb
MGX48?~;JkeuCzjofGf1=wvKVo!1e=CcxV)y9A%{V|9$fUQuIr%a}s=uyT~(iHX~=iJ5l9UZjZw|mZm)7`D?8+OaD$xSGpu@dTOK@=D7PCv`$Ja>RvMh5r
-wuJHvg~FJ5keh4){Jtf(n>l;E6nq)CN8Ypl$hZ}yOD5F4K+wHaG?U8VQsq!BC}moBJ24yev%CrR38+64GF30;v)MJHa@9ur?@M$UUVA@KCK14Q{0vQup`
a4xAkAq%quANigF0A6#TEQt_^oE_hpc|qVK98CN`|qI<S8a*j=ytd{e+BzX-3NCsyN4^T-C)^Zn)J2ds<W31}4#q-?NzH{&y3o)pg{0AlN*+P=DIaE~1UF
ssz-=5tNu?Jpj7#>ESTo`g%>bRJR^gd8z@cjxoOLfFDnSS~FNC9Gb{(IBYHsh<Y4sf?uWEHnV;GwGo>x!FaTTv0>lFqCOc38y@mMGS)<yQCY~f$eP;XK-G
+3=D?tZc9Ofv8MW9nAzT51U?MW(-yyHsKiyJ)#w?V2!3iQ3yav!TAS3O?vF&L7zy&8k=zTBN>T+f)FBSA4S-W29?YD3q>EKiJDmUj?cXc0#J%zu&3C@q%M
Vk^6ZXE!-&1W!a+uQ$7q%&SO4+z!Xxq+-R2)1$}>Q)B8OPgH-7!D}?oE?p5O01JwH@Lq9m*0zd1dfsd-?_8A*0o$6E<Vqy3S}#YH+u8skbd!2@{&tcm?`0
%T$L8pE<;cS8PKW6Z=Y8=9qN8o(1$pl{#{w5`fyqZ(FJVlXuSl&;zBqI<8_HXH47k{&upOnY6)M5lFeUfCe;NmE1vF;<*sipE(oo4Y5i5v8;}}}r58HH?4
ZL>V!Iq*@g?%aS%4E|X0NlwKA0-Hju>k7*B}*NwT*2e5Vb);SOQH)lJtk%Hk)}5@2vSOrcg%5(hC<TTCt!UpW8D5%W*fp_z>;y_{UVHq|WDr@%KQzu=xIl
VX&0PHuOrRW5WoMloej%Jqg_AI`mh_0n(Kwdr2d*1Kdb4&n&DnGO@IV7ej1W<SK7^_-Uq%{9Q{9s)Amm2dapQ!z!*w#w*QHmRL=Ao*Do6ojntkD>{MSLa}
oYU?US)hv4Oxsj!8XgECL{02MU9@E#V?9_9-_#n~j?%(vCz<aPq!CZ2mfIoYC@d@f%$s(7L6U;Csx$*ca+0JURlshCE0a2FrJlF<|Ekt&uvUfC)hAZ>A68
d_jS`8HX2LN=_bZzyQz<nM3DAl0aw?<mwTkCh3L!gS8&e-Ac6?|cyvXf5s-n|)@?DlDSU)luz=B})%{(iaiUyVNhvIgo}h-#u<aCoQ*HPIUxF(K7;}^>Y4
Prdn83JF^`V136Pz6%MkdFi0*rQEvQNzAYS6jsblSZ*vH7Ij}T1!>Pd4lRbo6WvLuOr&>x;+dcT)=WPi<s?9!9XrU!3V`rvXA9pPy+^69CWim%uWd3VFfR
1e=Ni$7$u;aK9AkXsJ1SOiC_L-dD+=pc*&45l7pbWHmiKc>Pj9h4Wd0CWAw*$RjTB?SGiALI`MG<FY=YJiyTJ(V@kaNZaAVC|X5q3*`Dl-gEdiGHDN~8b^
e}f}2EWhBH#rnLkKAXJ6cJD5EpVJ6n;dH&~;`hngOsM%_MwpiQ2OBR528KItysL}6s5Riof5CweWlQKiH6-z|yQHKXRiRA-5z9o6FVLOGNUp+3BtNO@?&Z
Z~U50xEObBZ5g6CCwOv0+*l~KlMZoBXLLk(0{C7x=MysW*DP_(uM%rJ>Ta3APD-OcmE?|W5^Z=1Cy`x1Y~61IN-9!*$kHN}+7u++E?C@Ks6o#0?qnD9GgD
njrOqiCeVd*BmJp_7{;?=kkBFBB5DN1b9?mGe5iH;_2D(7B%AR;_1*YG&44b53S<$Cd&&KrER<vFc~X9r84BB*?&^Q&k3YZLvO2SH`sX70S2Y<j6I0`e#U
QbA><Sf@{-m-GNI(B}NkwN|XFxSlrV+Hcwm4sRP<pPaFh1&SWLb6DZ6Q`Z}5HCdN;2-LfD{Yzgo1nR{QY$A=4NY#Nc_$}T*3lx|*Lq<9O9{(^kg>HN|Z1B
v^rMB-@1^b+hMioJIp`sfO#CNmO<4+g6YNF-G9_z?f0cjknjS7ll(j6mc^`oYcCF=DVwo{A5G)#8JJYv=pzZ1N=(<443Vg5j(JN-~afFt*w%3N^ZAGVlnt
qnc$+z{`;&vC5rK?FOG0|8>eSk8SOHh<As+rD0YLBV#+8j2AS<^;+&~M~)_iNeOChS&|Na5YxKC8^X!uXmyNSDR#?1E7Lb^Wd;(80#d81o)ODZpsXY$p93
iWHQ=zPLD7PtblrbNXO(&m*bfnYhd@W^<c81(oFyARyv>2LxtPOTdV;h}Z6`vBP%^(IrGElC-skn_4C@>4Pvt~E8~Ri#jqT*Z^1^rOXf4>mA0s>Yg|Rmqh
My*iQA#)`BJj)oQ#;gmxH0LxJ&4sd3USQrS{Y`Ox0(+A#^zBK49738I^U6myhaol8s=lPoq?tj!>K89`*n!zfg)?{NRP6>eYhMOmaFE*Dh#nWslz$X;}gf
#CI5(6F0S*^ruJFCV<$lqIN1zlo(eUxK4um<cezfu0l9&LDk1TU*%kyRgSsMXg3+J(U#P6o^8pVUqP_p!=T5gXiy5u=`!IHH91`9x=wCiu0=MO1a#b|WVt
@hB!BQMDLXm>v8bCB(3cmGZG`x^=hKhX&EX7?7HmfYb+x2G+qY}O$-K0ec=WCw!#C<2CTv6Nnc!oR-Kq6W)CulU)J~a}%58j2>Q7TZt_n<jZcsNIbTNn(u
%PtodpZT@R)f8(Ur;(tBZ*EFFS1mCK)PMuaA3M=<9xl-*6<PuHobiX3t>!Q=VsD*DK7+5;u-}?%l@QsHsp0mUi)K$q%GlH}fpSPJZlc;BO(Z&-b!E&VY2z
<oe`+%0+IFeZN4HS#-5Jc58n{V{3w9hPE>EynbZuhI?z!+n0B!~SezVA6nhfjc=2hiZW>UE;d(lCyJ20IRtvg*!Qv=dW9Eq@#IXi>O$z(`xowa9itfMj&s
q8zmN`Q-hxx~K>NZTpOYRf<0(M_q{<AY<VdB@sO(2w9_ienxGyl2Ou$pGr&`g^E65VYmuC78@8<+2wKyBfPQ^4taGc%G%S!J6)6Bn*J4-1HySQPQl3s28$
(jF)D|$!AGKQDEXds16S?3frt;flmY0FRZCKbf)O#JR}&G;1hH+n@74?1JCo6qD<y4`m%sN+g$%=b;LcP=4^)|5J6I%v2H@Vi<aF2j5lY2!9o=uz=JOhc7
3n4-c?XCxqAta-BagiMj;JgAuk+*c#@(vuNZ?oX3!EH#l-E78vr68+QgN?p#><WAJP03Jx=XJ=B8dq=k)jo0&+$&)E-@9)1V~Sg+zSBD_$NMj)^@Hkx6XD
aE6Ik_$g4Ba|A{y_colU(7$E=Sg8XHw3gr#D@djJaQVL}p9Vc_+WT;%I;HhTv|JCYqF5Uf-;wvXi$oHo@lI)y#$#7=pkRo7T-tNQ^Emx%Uy^7AT&|dJz2j
}f*twQVhJUdEK`WbxmChF!ax1Nwx1ljZ*C8$bjsPX#+~?p=z377e(u|pimw!w?%=Q?KeL3rHKQu^~6<UnaF`{&U&AAeWK|Lf)ma+LsjG`vAWk67rT$8jVf
KKXJf+`4I$Xj1$RJrpiKx`MWDHsY2`J@>eM*?x#Cd<9^zXL5rUBkRH;YxiD<j(ZWbT~E4$|&dHIm*#%TEN-Vtlc385FsynTA$PHE(^Un{pPn~-X9TSPEGo
8Dupc8@v{A51)9SGC-2DJiOtQ}D@+dz4b=2&0F;@(pmRYVZmk_kdLVe3jXTROxc3L%TyTt=;<j^kMcXu`LNEts?|B}Q_D&cItMe0lD0>&JraeqK0q4e)#>
)eBD`;Jjf7PdIf2<)V{MzQlU2*qsx_!`d<?h*$ni5I*e4?WZEV<|UVM6=5hDB-kD$&F(!u)os54zgLr&~K&4{M$>a9`vo+}#?EM<=`Xl+vY_9f~W}=cQDB
aaE;ZQYTl3!8ye|aaj})p?`1g%12g_BI<i*n45blv@x$g@9kvnO`idzC&o>+xZy5lYX%J*+8n;EbPes&ws^pe)O(hU5Q*=mzYDg1vl$r_xDN%+Z0&7s%(W
LorWXaB_mgGPvTfL>4jbU`*w;wI=WhC+RbW`o<dJ@(6k)j2cj9&*H3u>42X40`*_!<?1)v9U-Ur&0waR-XFV`(A)qzlqm6a7Oci}=R0$I8;b#qUQFdrW#f
(5q{y_j=AJqyI?0^T?WTkUbfHA==Yf0etc=Jx7tf%Qz?C;#T=TBs9KMp2=>hWzs{D6Kji5Xwv`g=MlNQ4kAUZ8Q=*oOU@>mxv?n_PGF%oud6jl7|AK&SWC
Zmhyvnc)T5g6Z?7$h%nU1lVl~@?b+Df75XmfyXklwBLTz+xp27f@zQ42bYd3`J0?^V%#}iNX**)}oi;BG_W+w_&GIAo%&nk>esi{O_og4|fHOC{J7dyik7
Dofob%AIF_g7Cq;2klJLGCxcmZmqQ$Oc#lj%W6eB8gMQrsQJ$$+<Kn|fG=k<$oVy@5WI@7u@dVp$klA6sIDoah!&?3J2w>p}5i3j}6d8mhQ(VL^8$pJP!w
$<N&aJDy(Ym+lafZPZ2M_b7=>nENwg@!?G>;*i#{(KV2*)kR+9qW6)qvzyezg${-Vt&-DdG6`J<8mbNU)Nx!3i<2zzkJ@7^tCBw(g(3~t`y#DS%4f(#+vc
RVU~-)TXPE%J(~>rL=+5u0-E}juaXrR1`9)+1`+tN9?@NWX=EQ;3Vil^uLsgP}d(_nd(G^YAZH)V!ye6BZvrsT`u`%c%Y!@r^Tr60ZllVa}zcM$;blwjj4
sO)sW^c_{zQp>?OjL?tC)XUs*k=4nYUtRcJQA8u$iPkfrwXiSL6@9^_B*oji<b3+le3gj>F#_B><GdBZT<;h(Am2dGL%Zq=a_kn+c3#~)l<N|=0FfgWd-(
p;KfaP^$f)!^Z7eVQ8@6>s?OD=8m;80cp5hySmHULe#aCy84m7_lg9glZ!t8#bZmQ~34X$dITQuJejT}y&?qYV$8h1XH^awg5L8~N@;|c_27WwV;R#%9_^
9LGxw#$>Ohku2R`*!O`)WbF%3B+;Yrs4F83|L2%zf{1w~Mdxqzz4NA`<8VeTd-Zdf^J)D4wulM`%FKK~%b~+B017BT{fh)NOzU5Xy+9=Tu;naAtDlcBFrZ
K4Gq}JZ&^TN-Yru^JmO0cJp7h>T7V<i9vrH0j--qgS76&2d%dZQHex5k12@2OJ9fNVI;(dIM(@5#Cq)D(y=#W7->VWAHjBN=Q9(M1|46sQf4Qd8;#4#5>4
3O3hnQ!VUOIuG6GmdpEoUZ^Euz$%Eg}yd-Q(`I%+$F)TOE6L@q56?&4)Xxkzd;6K6}7I<Sso0aA=-)X3IpIOwi?`ruernoJ!fy=1123I$89Ab)W@(ymzxg
|qVCKzOxMxX~a87CM{szbIQI+yfSqGVu04Hevl6IxDJ!wVViGi&QY4QeNN<_sJiM*yiYN6$DA248!gOV~NZhcD8J9I<p-r6(Z=v;e+odPRh!$;4i<#EJd7
+rwBMoONV*P`PV1&2LBAT;(I@n=;MR&$m9vd6;B!>BN+H6$)vY?qqj9-uV}5KyLQgaBI;B<H5J;3sn|3${o;-&G2HL?y8c{Nxhe2PFH$G@(^eMHD2Nt0I$
G59lOk<LI75LD_Ra^%&YN&fKH@QJ39FK*EE1^Uz$v&BtuJjh5|O#u+;B<7$Kblmx+npg0X%B<WM1;t>NGeC{in-Js526%wFj@T1l@DQ=0U0qH=ASP6~Y~$
54py2q)~Cychd5OWx%?qHjZ1gMU$?4egGeBRIVyq^n>)3BS;$ce%bJ0R?LPR!|^C+Y8N`!JAnz7mbKJB4q$$<6+AlFT(c%>kWt-xHSrE6DZ7y$EQyd~O!W
p1VxzgM0!|pV8+Eu9HRa+aAMZLyj%Sg33fs~1X(~J1Swiw6LnOcY;~*VAVu_NcTSF@Q`#1Roq0N4&d~a}|0F?>Nn^QV_eaSAmP=Z?O4gjllhU1&xbcZ}b*
nGgbmzyj*H>VM8IQP~k@})Daozf_t_x>F9V$UI6rIv~uD~O5BORdXduw=>P^VRzYoUot}SI|*2bZpU#@bRQ8E=DgisbKo6EzB!==T)!YW9-a`txAyi&Ha*
4=)icpjx*$rlOIqaT${D4ZS-{WjX|)EqS1MQE`i*c<!{hIs$Vo4h|3-?(Amge{p8`hj1N8<C<UwJ>Y<I8lFpRjLqUg@HZjNw=bl>W4bDqD-dglZxqVJ3bd
m#>J*pvwgsbJ+2PtS%iNt-LcI#xoGLK-iKBZXW$2ADHb<sH2!24haR!5TvLS<JqPYN1pQl3lZ(4F77&0`zp0wT$(cOFWj`n8bn;ZZGl0l2NhSltuIAK9tS
j~RDVAxM#7&s)=pwA-S)%jy?bu!iA>bBh$hv!8rcw)j&iF$@DbvP2b9UMLCL=pE3w{5olH$ovjMi9#rK)ne>hPn94&2s2$U+P6{d&5OEP)(6+XI!^=HLzB
DMlO*T^8=?{yJ@m-Kny6k+2&5+^b_p?#Z2flQ>fvDMD#>MGZIOSxgSQq$8g%GXWfbEJNJCVI<vp`A-t}{07Pvv9uq&ixeVt5xsw{?w<|QjLP(GMv0-{}%1
P^WVacnpUJ4OdbL_7`?hqGdf;821X$4jEN1H1~2+-8_={K3hXSw@A6zTnpxf7Q>Bk1@vDUqY$g$d)}5yEx1)0k%|=kFbvDup;rg&`t}Pp?wu2|MiF&GXe4
-CIW<Z6OBRbHbf}#Bd@Ev)$nv%(X}jFK|e9#0UleholRaFp7u~GnGlg5FwJ65v8T@Xy)ue_RV)teuP7Nsx6ov<u!FhnBTg>VpQ6Haodm3DWU>%urp&6mcL
+sLA!D$~RoRdpI|MnRQ;`5<488Wvgjyka8$M?*ZptyM&9Q;}=W)%bt_fZaPT~}`+R6X4aDXHhUy&_UU-C4P59h#q7tST$l63P=ER=+Lueya?hf<wC8s29M
lI&y_<q7tULJP1tcx17Mxh5Z8*AvLJ*wRyK_X}{lwwNe2i$V@tb~rHEN3L(`OK`F9GYICZGy}fLLmnAd%MSXmhz*?N6Lhy{-xUQ`O?B~!7*j3D7cLarx%8
WrH6*ptBs*9TAP7#<ytm?-F?tTs-AA=l&Odyl{rl6s*UWF0)tuWRUy@<xrz$183p<MlBh9vJKuCrZfK+B_{?&}e<5mrhfJtSLLUQ{gRbl3nvvdfiFKS%yw
B(z}I6XRc0XERgzQz?UZ@QNC*pFkDB6UaU7T)=?SOoZ`n=cG}bci<<dce!E^Q6XO9kf$>sPzGQJpqx3oJm}`6k<fn5eZ&!PYlo^nP;+?kE2yC?qgBUc7(l
^8yr1ZU{gMhrD>cZV=bl`5FkI5-c$P(*ilr$_%go<Lbf&2xbaiaW(T%?u|7)DayOkEZ312@$Y{6`OF=;%!S<>ggTty;9P#kny0vw@U`os&bJ0Y1W))TQCh
eoD$fqfsvZZML2(86pIl|9x78M2ol;-j^2~*X&RaHOa`;_9;veqPKx^N4?zh_(6X=9G}`pA4Nz}%PsA$S%o(L)(OSGym#B%}&v1+MOZIJJTjnwOe#YTFzw
)Kdumn&_4}!eihQa@H@qGJ?v*>b~P5^nHUTph7p)uL#V!E~ZU_Wf?6w<U0U+UCY19h7~OFPd6v;uJBhi!~Y)-dfG)FTu)(4FRH(}j}K*({M!fP%~$LvyW8
N~vw-uq0n8|k_z@u+i2PTlK|Ouujr18gTbA@VmN`$)MtSTH3P&)h4%Beg;lc^5amQnPN<ziWpc}WKoW%q%G9p?5)<J!3IJ_`Kl`9bW{Zm>>BTC9Cx5o3LE
3HtCH3jvRrK2?ke(LX;)c;D#EZ+Xr6;<C4r4!|Yk)MFWxz|${#F<T$;mTr%U&PCxEO@?eN)(+hJ;M}RLHuU6HfUxC?x$4kjzW-5fe8M7xT!>$=4yx5Od1c
ZASEPEwJvNi)$Xh7$AQT@;v*-8NfiQ<Lt{IILANvIsYf5pe#&MVcA>upK{s2;&|g|g1{S?9<YEFSz4(e6)p0_o6EXwUr&gI{9$KTLg7F1aLs=9`SN^21w%
{jB&M-x)TU6yjs&%1txx1>k*OWz<ZFfvzSsvQ5Wq=fnhsVc<ptJ_&7W>YFiVzz>L4BbSAi)zMn-hcNI!l#m4*WU!fSUAPBr*63Qx?7}7F<;DS9!Q*MB`yn
+a`G)SR}d{Nih~n>HA;8drhn`vY3uq6M8$ynh!$}5la^fCkD(h*K3r|v`6Th^6rA`qxluJ4pI>_IBCk)p@~O<t%ynQ{<~<a6G-bU?5tJY2eo8xc4Xs&k9~
wuHARLX#Mi?lsdY&wP?-`jTSZ_t-cW5)SLaXkB;reywmu8!K+Y)&3&C=UUOR{42KsvI9pxXExsuV!EzT^2(^-ig9hGaSW{mmt<Aq+q_kELBS{qC053y3*p
|i`DzJff_Q)3L<Qnj{)2{j3)&14@aoAyPLc#Jd)3h5)afN$o>Uxz0V-okllAO|~-EFgypzmNyo-a!%rJHcv@ySad_S>Zosz-ZSwN|RLJ7M;u+eXu+-mNAw
6(r3$e;+A7e7vnXvF;UZdid?vnq(bj2#X50b{s@LiBJyTzP>r)(YwXG82ZZG4aEz6YW5FM8;T9Wl(T~=IYP_s}4*1135TU8pUbZo-Sd<YGQzgH`@5%<Zd-
o_RSsPY(P$>N=FCU)Z#%FFdc~D=|dc>Ir|BXljWF`}&(s(~%mNMJrR5V2KD~bq}=7rg0P1D)3vPc-)0nS1ST3ZwUV=6MP4(r`$i{B2t_D(Ym_*@Iq!URrv
MhmuYU8!tt@_DjU^)MrtQwsSr3d1LR8a9}u*ofMiFZB-*!HpWy9FJ6_dQ1IY@@QWvg-QOdUwNUFnNsm$nV%Gf;AMcP=Q(Ly{lephh+a{iZTh6kwg8u6WGH
DAK5_*NBL<Er7NH5x<bPlOI7RzPmmeGAhY5Y(W5&%s<HiXo9sQ}Sp-SDW6ZvA_O$Bo3abennsLk~%od4fxn)rDKD8F=QI!?3OltP#2bk#BRcs&#kh(`)`v
{3JUR2nX+g3{yEr~S!;uL67mYj4L09tZJTH|{Ds8)!AaQn#Qgvk~Ww!%#}!xca$I9_obY&o!jNaS1wMmM8>seC5Z}xx=g74{`#mqENYsk7TY;pXRRpI7tZ
8yn-dvmosoVWA^Tw;E_m}*O1T&;GiteLR8=;zfYZ!B(i*`8on^V9k|lJYQ31*=-FMx$xlpWL@EVQ|7%dw-GOX*#~Ec6`O|Fq4RLb23p(Uc?2`iemGvB#yH
w1y`AgZha$<EF!F81f9$ixxYq5~hOn#bvA=7)q9NWes>Jj%sTTa5|3IBs^D`)J*SZ<2bWF1k>R{)h_V{;^kUSG3hIFD0!G@Sklsp6;Mc&?7PO-oZLBG*su
8B!FUY_4Phc?irIP!S_nDE6AQ4im@0kKp?>zea!{?9j3V(5~`@&4gKzJeVq|95_4c5711ZCzjtBj<1Zhay*n|+XVaIAq9<{-S)gBWsuWK?-1x!8qbeF397
fOh1)<G(QHZ3zM6B1`GPFuT5?Wp(tcaYd@R;8#>5If(#SAt(Iiao$tIyM^Q(tL$>I>CnZMO*1UpYR@qpIov+7<7?dU7HC+~D*-MPK9uoo~|3(efnn}7FTl
(tiFf2Djb-YOwfvU!J_{Hx8viae~s$Rq)EPgE;0Pqu-ZjxkRD+Dw)c?7zX!99^2;annE8NtO?EH`Oq+Ns*RN0zF_*-v?tDdo*rSPDUY<;UZY4zHWgW-#It
92#g32Y5Cn&o``kdT?J416Q>)bW1Vin5a>;)MWh!PcB@h=S=br33qA=iA@t5*PC@MfSfV^98hk>0$4qkWz@c<mRxSZb2XOVnUej1sqPOb~l(M@d#_OL3F5
E0;j9}%`|6zP`h&+rIC>tE(mCW)47M>9iM{c4do1DBXMFNOmAa7C#>Na=+J{*+Wid}bjJz)whVn|ER3Vr$s!xonk6_quPI-sFjVZ}@f?p$*Z<1d25t6;_<
s2+7Si~~}MWs%SxA&Pt89?S*o9CI90-&Kxd3h}L`K#3R5zP<isyg7I$&AoD#mQomFY6R(Dbfd;TH?J!-(vXtQ8uzMDdUTg3M#CM^YmqXQ&7u>$qUBQT{DN
?s^jQ&OT)Ssbvllm5siBK<+X*w0a)R`pPdm})ED~UpjGY`RkEHpOp`+HzZC%gwWtxT>bsP<+vMFVp`t`}F1Bt1X?f&6~J@m`Ulv+oTQVM=ImpQQS8C<QH!
Lr_}?^torQgF4y&Ge&f7CM2ZX4yHrlBwmTa5+31jbYP6vi|j&L&5hSw@6~qMbQS-UER*H#oqGJs%XVq>u!2zId@Yo(XQzOjGI_wOH^h=ZfFhM2Qah<){LC
tw)MkiqL$vEF{R%d-ibuLhM~Gw<Cid%oFzvhmZ)D1Lc%)Ck2|oemQ`BxHB(8SI`UB|IE}D7515F!j5xX8Uk335di-jRi}H>%KmawY_tRc51V$hF;St`CTw
hdY@YMC}_3E@|(%h!bIsHklr$eXw7d#5RvpqlN$J9>>ahiF)+77LyQ&B<H1Z3<cJ=6+l%#NIcZ^XL;sLjE@XU^HX4<&PpU3wF+xmzW4+@_tW!UTB0POH?P
1@v&lrYoPGczb@u!B3!BaLhKacw4!s`Z+GC!8teESdYuhX6a6bN;YW$j%*QBp?<{u)nu{}SY6hR2JUz+#cglrfs5L)H3*X&PeT#sj!0g)zXBw=B?5r9i0e
<a;G++MCp^z~)l{Zn#yT1lL30Farsy)>sHbP2*nV9s8$#%pnO_dcW9H}H$wpRnds>~TN@0Srm$>*2`A6{re)=kns;B=A`wkUm_=*@1<xJfpAi_>UZN}{QZ
x(NmcIaJkvyqhYOZJm$XQK!30#C6qKpL7eIiMkYT=-&h!udyv-2B<pKs;!RM_yYDjCzt1|CkY;kE;P9MQGP)os-8YU0^+OY>OP6r07UYuo9)6Ho8WJW#qV
YK!SM8@E0UvXTTlJ(hTs<O%L%gzt_Q7GY;|}6$4OL?~E{S&*cn8gw;+qLY0W)0rxuGiq0a}$SIK^fD2Q3CozeSzNTlZ?R-*3`JpEh{6c{qMGm}Y_wXfVbx
G>~V`XYWX3`I+R<`kJee6K8>a3-bnAy$>oCX3N%7e#;ytDn5p4<zeB4fq~HRRoF)NipImNxJo%Otx$Dk%st2F7hB<^YC4$KXWr_e0efY-WMh27=m#`kFcP
e3~ROm&3=&{qcF5NfB%I7%B5U){qkB{bx*sC0TvsGUvY%U9cR$VrPRh)mjVYwYk7@Rhfj81=0Y0=6fmh-|J+6u4;Rduhk3k1+rMZ&*^RnhQm)HNz@+bAWG
3GwkRm+>YB|X{zr@t546XWc|{@KsS-BrEOzDU0`i-BN=7f+o>Yxy@mnB$<T}VA@Rwt|B!X%|@nwhd{>xRLMF4NAOCSg|>d}0Tfks$sS_`R9tPM#SRRF$;L
w;KirSyH}F*7m_?enMPRafw;@0o7cz(s4*!i6?Y+UO2LOwK;K9WJ|uc+P4v7B}J$Rftbn`Ijo5a*<xdOjb$CyYDM*HZF{OP#K@Ah$J{U0Ldy!)6rrocb#8
0Tz$n=q&HLvr%5K`c=FE|tn3P|E#yp_YT?QzCAL*!lE{kjmNSt{Bm@1815!2w-+zCw&lbM59p_Iie&pBdMRF;9%qK!?Wfb=V#Ologe%JX>d1b!VX-#LYkV
##2I2YrqXp&`wkV2F)D_a26BR1#E!4GZWAFj4Gn(MxXBu(U(qwe{9{)E4XJh8Y=1|K%;sGYAf+P`G8_o<X57V%E#R>{w==75+E_#S?2Tebs2j*-Qg?d!!c
Te#Mi3#MWr<LBDO!Akq2*u7JQOgv=U@?L$jRSxg^^}ioAPOTn8@qyIY-zzo;LB-hha`}*WUYBCkYh9}68BJHpmAkXiKB7GvjR}cRY3j+eH%(4h2_ncj4Nr
;DE1Y)rd|Wf+MJ`;@F1!wqa+)`^yV!GN$s#-z$W!zmooMff8=)1M{<N>$qku;Lw7U!BdC5Ly3xO}nBF~8VL4AJ2PEJwmukERDj7@TN+q|lLB1*P?9J+5E#
qCb@ePP@=vgl^JHk|@P9?&fTRk1Mr;hESHu#y{Z_NBt&ti^#rz@ND1>XGIh-P{erV*GP<NSAgs+X)$g;2r?IAnKW?X|qo|ppX(hFvnv>ulWgzZH<{a7MIR
Rd~x$32dDft6wyFGbD}&gLs(^*`{b5%Uw2t;>e5z7g&V!!q0XeQvq8F-JhIM<ZTaCNRSe5IoFpx7eNOr1IaYIbg$Mk87M$}<FY=}(fJv?o>T*sW$TS1NIe
O*#ih2nwl*!&jc2pJLLrYKg6iOv?btQ8gSJM&<w{$zm0zsbxz&Z~1-lBm>OmG=uf-AEHCpQ&5lV5M>2_Z9RV>(;%SP0G6pjC}~dB7i7JEg)9#|=%ivL&sL
P7q7Svba=#7;e<|N&*gxWPM&<w(BA*BY?3hF?`s%_aE~T_UjYGqoDQtNZ31}s(PUqN%`qTL3+ZuRnXbKN;x>g==m;S+o{BDjsK7EI|wD;ix0hzy=tMU3*t
{Or=lXzgk(H}kp60?3EPB@P`)*Urp8ig<gxeTYIZcjBr}8BUaduaAR7`e_^c~CFH!`U%NNkltpm<~U7Op7@slN2F&4FxDrkGq|4i>?IuSLB`Q|QR1IfnKV
W1Z{2fquV4)Up*pjz*{QR9q5!$ptMljX9A)!cp)ke0qI@1h^GUQ=D(%LA!V!Q}|B_qME7FUK=HLf{5;XPj2(9GpX$vnA_+Jjzn<7iw2!C#AScFdbS6OV_o
l-+Qv8yizz5KsA&@FkPv5HT7~CIv+qA8&1vxLdnWL44Hh+=?HXv=~prf!S#-Mtv8X<T)#&E2js`OIEfFh+xH~YUk3KL3Uu70)LSY$bVLG?_|Qoy5kT+s3o
lW1%T`=fnIF5rX=~)Bq?WaveOHWQb@1+YE@6Dj#eW9Nf_l;OBbll4*(fw6&rI&;8@{izp61yfRSBf(voD`I&8;t7D+@9m0Ne$e>%$>Ub9RnBEPp=cH|FJ<
>l||Mk;_a#%s@uo(QfX&R_ABLPAhvX)0lHdomoT_+(1q@x?a6pj9y1`#yf?Q2d_M5VAt&jbgT=ncCn5VC(p_WmgQSKpH%3W;Yj{Nn~b>tLeP{Qo!l@jMZs
p~=NID@Y%5e6W<6xMxB!64qO6tx)XTo{hrkfMEK@46kr4@;AL7;1TS1cArr9(x5onk{YAzo(?VF-pvkpuuH-C63iYYIL=)jnOU5v`?J*&hRWvq*q*u`Tl7
lqdSb(wY@dRAZY-)}Vc?+8|*?)L?(FA0Pu^ax0ps@)DaphM4zF@I$fZT4ZS@C&R5aTEtNdEZ?9n2?uZ&u<K}?}05MS0QyQcJNZ&9M2x9>3C>+%iC`h5ngy
8Up|o$6yKM`Bn=f`@TZ}tNhW+OH~ifT&R@z0Q%vmEE}>X&{-|^G7bUGOg{?I-_i%KADl6+HX83bs49>m8bMz@s^^2}sNS_?c(d6vx6t$t~K=Zo$GE@Vws-
d|}uJ83!&xjyDWGh-L%^oQsA=wKc*EnhfNKOHJv_cSvo4PnQNPyZ=zA&`hV|LP|*&EY`NKDQAR%#iks*-zu^WLEm_Kl9b?!~5VWCHppdKmw?Uu8ij;uY3c
>4p|*onT~pA8sO`EFz%{)N`D6^{y)V0YsO!I=+VUZEZj5A(<&H6ns;E*$rRyeP3ifI1ZvB_dk2J6t#xj-P!ezwULZSDVqfO{orqi>lE^G4SgnIW!3V)GNE
6vGo9^aCji8uZFeV_4PN6~_-Omk{7FsBp=z8SFSkkwE~0o>&~Y#?X^Q8EQN-_tMxl`@?CXlQOxGr4^Uhwd)TjH`Vljj3K8>+DG(-g>)JD<@`*dMT6Zx=d5
M_C=i8W-)`{g)EOt2_Pi3`_Aqo149(}cd$DYMnj;j_6U)#E;b17((Vk?jAgIeMY5A@%)HW6+*rZf(0m&ou)+vx<nHKa>3030$D`4$T2OvS6PoT|r|PAv-1
u7s|WsfdZw*u0jc59GGb~5@VAAfZ}@s0e4G+_MRrG`#j&D)0(W^LOPBet^AEda4hDI%SlO7?oj;A@V^^1*y?i<d1Na<uRgc}(d|nepyz8&rz4C~o2}eGlL
Oj+n4dabAbo6s^brmOYXl)@S#bkjp{=nMUQGD_%*R$7-Z7Aw)h|4|iljqQ$XEc?{prbt2dvq9xoKg#tPAE3fi$aO(`Q$>l|i^hvGO`Xh}EIQ`%LE!7~vew
IGA@p<Vob<Ymmotdf^KV)dN_9L6?KDCa}Z8)jyiR&ruRafB{Mr6CxpjMwFTTi(KjEOt;307lG$d9;WM@c6E2`p2bS5=U}1RhzpzZU!)o@@~>ZwZwyn2Xuw
ch(1oFvD1W*5@20hn0%a*PmPHcG{E_F&(e6vT{OV8bj_M4=9jiy9tCW=J+?`~EnBa+LqamPT^)-$)w{u!gp!_Em+!w?WA>-3WdQ~qcHbZS`J;oHZgr!8bg
0gODch?sY<6cWN{SU`Zc1>b<Ik<czZ1_oysR58)7Ch>cjjzkW*aVzC;|djP->UAYKt{(1)fvn#ArtrN;-LW^?x;tj5reW5$}~X$TP#(*eW!l<TELts*T}|
h1(dD6J#K>mt&u(*6{|V?xk17xdAITd&P{!DG@%|azum?I{flt?14jKXZmCOR4#iHkoPNW${Xm1i6h$HrK3ydNgNC^_^v1}Y_#Z)zF?LzvDMb^o-CI5EQ?
hsdFe`56mfOyK{izbS%eQjLE2BGSIL(no0ucz7TxlRGa!(;crRtg)J6(<CaEy!RM==JnU1fAIOR|V4@UGMiwr{!I)H@*G__G6bZAW6S%fzq)DC-ox055OV
Nm#>OdSR8TT2W{G*5YyHwrK$o_nCOunrODo=()o1jHMhd5|-eK!WVn4svn({F>Ba~^Vij;ezy<-{0HrazI4Bz;4p!(?l)OC7)m}=-#Df;ns~|O;y;$NRlg
{|s@FH!W>MP~Bz3+>xehA~E{$lf0v;d!>;^*_|H`w&K9E^zndyW+AGfvg<LNX3Uz{u$X+J@-X*+!zI|qJw6|WQ<=}cWwFN{0YU=wwJJS{-~tfZzu7xn*HI
7*f2D3s$X{pQa1P?k4ehrDg}jwEm9BMcbsm=78vYU;BstxZ`<*8E~!dTYY{W69Cnx12S^v|r7axvi^5`3-jMX%pZOr0N%7U7rRuboKeRRkT~f^r5rRwXTz
ViOtn5GG)I&ex6auv0J3!+z26ws-gLfDU?x6_rGH#FNdkkPk$T-I<#*?TNw3D5bVcIj<U9Fi(d#GOGF@*j)9P?kZgr8LzsTiQ_yc&R2-M96Yzq>;vR;qr0
!&w7(+9miv?%n#e!g;q<IFd+@kLFDmSnfw|zz+4<3OgCwqV{=!6^j&e;S4(>~yIA1u@WUT<wiYa{oR=&t1NE=TsT*kmLiB}QUN+Rzpo8gA&h(Aa8;gLE&<
iiYjRqiOs4`OR-kL*whBE;7~_^a;=u_;h={O1oF()jrFjzCmuSn!d^j8IyH-Qkq#kjR0M_kSWX)-k7@KV7}vw`ib6X?Z0jsqKa0{p8bap#}F_Z_mew0(I0
8Eqls|u)aM`Xcyeuwa_l^%ay^{!NQDwJrqQyF&4Va)cL&0LqaCLA{wJs>tF!%?Nes4^_F9<0iKty)_3-7<5<=Nq8%SlXrS1z;ja2l9ZfrUJ&ka+m;6Rm@w
*1ABvi=W)NzVSQ;1dl4&ca6tN)$?6D{4*maI;A~*27z@o>BtR61PSw)b=x)`lq<Sf!hJto?pAD>_V3}Ll@4C;0ODRTtUbb`m48N9Z<=xfxB{Wn54+GU+Nv
0VR;W+5Y~56nxORV0zC2ARKf0{%}>D%Rw2x`B$t80i63A<(?UGdvitXs#-S<z*#Zij@xgWP^d5h=Q<Z{N4=5B7t@pi>pj8}Fz)(<xXcGt!pcxwom1ehxcc
TKRDDQ_bAeKwjL3l%`{82U@{u^GEbYR{aEPFi6Y_8FgXlv>bjsoSPTA`Osr3f|7yk)Zlsko?mM|XL2CUkrHu2)fC%A|id@9;^yfWW>Yk=;h8lahWQHMw`F
2wJ}H-1cyvEpbApFKiVur&6d@KYd-^?J8Urmo#>lE{Y{lbv}7N2_E8kx!rgGV1NUDgdnT6>F;+j-ifhIB_6GpJLaIBCs8i(K6VG_uo2?n#SPe~?&{{wvL4
rRbnCam!W?ANRWZwa(9;w$eP<!yB_kdrv+JzfS1zW}J+d8APmS@4zC{|_eabc0=Vk4Tl>Al7N}f*i9L2$Nxy*`XX>v&o`7Q7>hMFK`-NQ+%n43+E`JcMC2
WNTCqz%bYxQBLUT&fRt^=Poi4>UhO?c}7M4R;~8OjK?u<uAP0<tsP0>eUL0&V%`cBsls+*nUfR<FW#vTcTpe{|08AR%$J&DKwSj3>fB-n}3@-PQByQ?zE2
D%F}DSz-E;{^8$BI`G)w<uFMdu=1p6AcBKNMpg_`3QXpSjUmYWCz7UDF_P;!;zg-}^@Z)^%8s;}`>!txxV1_D@tp6j6cT@kqD8L}68D8qXfD%viI;3N9h0
93pR9}f68Vm&~7YHW8QN={(^NLiTzyXq*du6D??+C7?YVm~N$0W-ei_i}6#Ys2=Z#^AWLW^1Br&eVDu<uP^PbXqJ=g`)6?y1{eE-B=6^kfIRdf)@_ayL>y
mfaSnVCp&A?D8ZUHpGhqVdLCeMp^K2j_E}L)(3CbYC<d70|q(q4J+HrE=>Gyw^CLRh?=q7Mbn>@s*2k=lB_P_xBL38Z^(H;&BA-YRxvC^U87x-0=2Wyi?0
~EMd^?$sL5UMs)0h_pg`qRX`vI_Yh6)j&u$e%&kt?(kOM?H9#%%JmV!Fa^`(j7w%qR#i0RtyS<4?anaX%!lHR>Vl~N+(bIG?8{v7WWn*jIqfQ++&K-GHp&
(MnUp%75I-4hf8S)bn}V}=VJe031PJ!%pq4O&DNNb;^8z(COQXPE?V3+>OfvFv>}j=)bbV9D-ab^$v(nr55{8xWh9^<MP-t)7=bIH)4r4?Lha*B!hRY^p}
KB8SR#RE(SB_b&yZzd<h6()i;V<d~pa@vh!UY!Tl9X7q90Wpunt;Hm`YXS-eG5@-B@ERN}EBBaL~qAb=i{%4>q@H7w1pKT=r)i5bS)cmFEjP7qQu-Qi1(i
UM~khC6}e-@PVoOvI`iOaNaxv7*OlV~PppcE4#KGE(vbl!1#k&VA)p(1goyZ4s|w8LONqPS1s0cC{u)`xj^6+#`Tsmf{e=Pmj_BLKLA=|RCv(-S{D{#d=)
3bMq!h_}D2T3rDl@g}2v@B%lvEg^?Kp?j<j;|Bf`QQO9R!of=1ZTc&s-?jZNbB}-Hxx*&(dIaM3?dZvL*&Fl6USXnGjkp1|`U8g+JC2p4J5@*o0Iuw)nuo
_2p+lT8g@cD&DRz*=1)v3Du1?Nsw{BmYMN!Ql!(w}DfE-bi<qA>U^b2SWp)}>Pvr-RQ%K*=RlA8D=!EP&E{TjKXyDVQwL=S$6B};K)*1}%w;Pq5GeKEXV4
eJ67^x#5|mZn9<X&-OOq)hEwG*n%ox)4%2WQVnfeErn?Cth&9J3oGLlUX<H0Ihw;cDj)Xz8eh{|Els@d|2hcVpApDv82X|LXKm5kvsPeyC%(9F*;6Bye3{
Vn3;5B<oL3qd}5<OE<1#=kuqu|ve~*RTMusPtF!hRwB1ZwIT{0X7%M$O8=sx#mMgfUBaC-~X=B<XccqacDL&_>u5iPqGq9$8l=E~t2Gq%#b`XNj+uZoO7@
39e-ARI9ZLrkLPXZ+U!H2?d;)Q*wjFvv?7L9zU8O38{>yl1{jNG`Z{e$dNs?`+RQS57prM)F_+)pFOa!$`aJ~+8P32p@!mNz}$%2^x!Zfw-Q+^^t6Cou*a
j}CqG>(`MzM6t2^Xt^0r<i>az*4+p%@V`Ue1~rC?_Zhal=}CG{XDs{u>MES-aLpS$kexrTo6UY@>M^D>7Rt<z9s7G$8ZFP!2}J4JefxHtb83K0p|<bj++B
8>(EzM3il-a?C3nIm>Hlrt6~xD)Dgo%{@6Vg((c%2he?rsgOJ_PkfTd)+Ll`z9W9yl}NP8U`0jSlq%0x->Al>7?7~-WlDI%I<Jg8`BXGN?}=SH{Nd3Q#@b
iMMS!_AV6^sv7`2<XjO&>Dx^5?28EVY~o@g|Gni6i!e)TN_HEZwAN{aFkKB5EB^2LyNHJDZS2|ogY_4=%2>$;F#3bRHc}S|7(f3=rv&7s#Q&`oWO}-Nc&t
(2K$gT!ILB7E*3-4N*~nuraq0&>E0F>qJI*D=n9S)8p34;C75$eLIf`2P=Li&$B5bN1JcJ~0%B1L{HesPOh^K5n>B5b3=LgMXV9vC)ZWi8Mgxm)5g`ofeC
=-trwj>x+`&f`<{NgBfm^srYpGzmNJ3Z@K?YZ^-!Ua&Vu5H*QLOPmUF62bk;1zFXLbbbp&KUp6AM<MdDI$m<wVRlmhKNAbJNvxG-w@&GJqR8nVI}j%DnKx
5nuKDp6aDFJ8rJyCltFykp&2K`zJiN1iEjz$`HClL)2A-bh?U<&6=MGP6%Ng$~eYKFPS$}?;SEZ6p}s^Qjlkc8|p9$-mhG6d?8_`hiW=hHv_~>yR$|#eh0
V2b9lEdhpF3KQ#ncfx<kG-2SFt3MNqX0Du`Hz4;qDk%B+%1HtuMfyQd<p?M;CAd_~{jtFTV4r)hzrt+^Ze%S$`lz%&k0noyTUKLO39zBFh=@G1qRA3;ou3
6v<Oc+et1M`d!{ym}@2DRce5lIa9GP=*Lxz+|ARr1FL1DU><e=!NcGi0O}SvSKsmXmNyBo@w8J3b`I6)og|EV=nIK`m;%g4j;sd&_b7#fxM4sYntG{+H^}
hec9G*{G~jIr)v^}Gd-#hEPw;f5uKrD$>V|==irnSlBo7MXqFUeSOdyM4{(d+@{*QFSLqiT_HSICbd2UclpA_=Ps{)B)qIY{sXENe!_)KH#WlGDXQ2u*O5
zOPpj?0=z9^=_7rC!qSBeAI1nC0hH?PCgzkl^n$UncdLoLP9R#@+b+8_?bU2uV+qZ=&bW7>rBq_;-|4%UggINKcd@V0Il;?b6bR$y5!_K+N6Wo)!Vv|Bq_
f(oBTn!B8I*XdxkjlN;7v7P%|J}X5yBQcgJ-)8Somnh%6i__EJrC8kk#p<Lf0|9WqACOT!5~_VPH@p~0EQu46Oh9mao2ZJ}<_VtyX)lShGc!7DE52MQoet
pjFb4?CPM?TqX%y<fMw~P=OLeK6x=SyeUX?`r%7{p|s9#vk)F>@c>2$6=%n9pyM@6Wl^3Bd4b*TRFGdU1w&$%$u`aqrlojpC=Zs_d36;^NzH4@dX$T6Jc!
jl;2r2*)iiH{(|$)1LP!Zwe9{d1A_1p@4!PCd_k<<jd>7j@(8h(NEzg=<G7L7Oj2^C$Qws5|5j%R;Ynh&-<ULEcP1_y6}f9%t6oslhN6Y)!<C>|bbGeAbS
@yNzV_ijGGBer9vs>6$1`|LM-{Re9z%H2w2e83B5pJ+Co*%o(K?^t=G>;5l(^$@*yNIAyK92j8WLAc~}wB~g7|6v6PYReU8J6KTiyH)cilNs^2J(TSak>Q
`-y)K>zi9Z7q44l2zNYE*j^gEvPPF4YPCZTU>yet%7I`hk>V{6GfAlSM~Q17QbWG2r}Eh;CtT7ZUz*A)2MEKa-}GBGXMn|EHwZ$9P*On}*9mt6=NXI*jrd
J{YxRvz1S?2y9!-Q3)cTWBciZNYpvR-d-W`v@BLKFf4`4|G>Ijfo<34&ldO=H;-b-;_eTTjw;i?@nnidGhc6R4{0I0J(M$m%U4GIOAsCvf;X3>s^5BtP@&
P2x7a@DrX>1s9`+Qj&?E9x0HSF&37YY=#Az=)z#{Ue^G>jiBHL|Xyvw~a9gU%Av6kN_W2)oC8?QK$n<t|P6+4-5Ov1mlDgk$iCd{V(dYVr8r7}d)HSp_cf
NoZ@a=JW6V)WfISq+epbStPOCKYG;EuC(R$1OPlJ5YTj^WKf(*XWaJkPQqK&-Y_3E2E}Vb=!Lw>S!JtCYgqc8sHu5V~3})_aQIWc=NcAPemrt8o9+_0A)J
^OU{!q+M#vPHMLzRZ3qiRd<O{jeXqkEU1+#x$B!y($ld%olz-5TLtE^cQ4yr1fc2U+ChXL#l?@5#3m@e%pm%5y^<#%UcJ?-`0elbrx)FJ|NMKgKNMop?&z
ER71!z|%!nmbF(5h*BFX2h^`q56Lr}7KqfJ8*Km(Ogzu$>?C`?>()MNTvgw{NZ&PKY#+;{V~2oi+{y4HK)z(r%|4E*VF6vJvO%4;7sp?F)}OXNH$TTq}hx
GbG?kFf5W)KVkP!voI_tPwQa6uCk3cLKN)K9-leCQ~*^R8zOH>ZwhyxB(3{38kYtZ$a)*rPO#hcob(-=dQLFBC_6KF1%LrAp~1@`P-Jt@l3RLYTPU!xdb8
65OhF@X?Qm|Zol6@x+YU2)+CBM_5}zS(vSs!JR;%opt8y=(8v!_H>(1pYI5_;v(lh3nr?N|n3ZI#J2g*328{bL<jwRra?ICPm;cXah@A6hrd)v;c*T9|}z
$3ao|Eb>-#U%qMHMj`$IG%Uqlu<LVqKIgHh=pBSpVg_EN#yebM;VX`@n*r#j$G=JC@H=gMz<(qqLYB#h5x;QM@I-PDb|&1q1Pu7&&3`<yN5Y!VYP0HYnE@
}TxX*2@Po)1no0ZaV+=wxw8ML#=;iOGEPimw2p7PzgZ1An+?)Tw`6J)b?YcY@Ubers^ge@?#(}<gj|ye0p9`7XXhaD^P}+<A(}jAVSmG!MfYH(kmiSone-
}KVC`6KjouO)T>3lh|vaqI=UT~vzYbeWmhG%B(_E_KY)dt~KhN4LcN)x#vGR^VhB^)u((CP!Eg10u7?b}u@RH%xu9X9PSe}gQUQNYu-y~LkThD;3hQ!+2L
{iDr40sEZ0IFp8C&pf=O9pMzX&u8eufpl$|vLTyo-(5PKZW<lw0(jk#>_L!Ze%;W9`0Aev^fHz_yf{vr*S}Op9yj?5SMiV*$d1zQ-YQ4<ToJ{jN5$9gO??
xEv&D^NlO`q+LQuTgtqQcXd;3~^iF{u3DX`Jk!lo0vEu=T8ja3$s4T@ltXy}(}#tVLd8fm%kR9F^oV`BNtpf#3-%$RK3xO1Yzl8kM*`yY4Q6hNU@9;S}Io
&k_9Fd$FxT=S_Gz}bH2m$CvzJ%S)@IbB6%@42$dlVN_(bikfm+j1v@0b6~A#HIGd<U|SJbPHC|48ttq!N;NFGyPm}{t8!gnBK+9u^ZAxH#^B^;;IoMzI4_
O?nUk1GVyMp=z1jPT1RGLR<5WU(Ey+-w)hyW$8uoSl<Af050=~k5dydy1@~{$x*i_PghRuq`5|Gp-W_^_h`RTH+{NcoEZRCMa0$WHg!kl1Oe3j+OYb?*G!
^L<wuW#X<QQtt?Z~R|EI<8D{$82~?deA9-vA^gxWX$5d0c){9_$-!+zX;j3YrB(?iME-Xax>F?F+;;*J7;Mw1KxK!$@(Lmcm~)wd<pW_T>m$=d*Lgi459k
t&}WsVP>i58h5*xmN=@#+%htBkwD?LcPwm+hX~NK3D4Kd7cep^g44Rx;k~7c{X#dK^q@iAOZBb0gL0J8V508Zsdi22x1Vzi>b7{W6E9QSY6Sb3k;px67RR
d3sG$juoT{0!Ti58*dZVeVw65)og2iy%BdOh_DG*4F+JY&-UX4(tBX;8GlZA0IEkB=vDG$6JC3{25H8%LXnFf8z#cwl6Kk!v{CHuxI9`Y2)>K?+EmL-7ZG
cmml6!W}4xYGub81{|hxN*z))!nu!ZJ9+Ra<)1H6GKnLIjf|T8te$M@1+W!dE^y0|9bl2?DkpHOjP~xE}>F6YFn}H@Urn+mkM@dE+m$8b8O)c+=4gMZ6JU
7#6YI>%<JESUM8Z`S0TrcJNuLGr*t)P_EZiWM;8<+;s(4cqICE^d}6r+BPN{Iu0oZqBb1%Mo>Iv=#m4<Csj(hP+DKs$#Ku}7Wft9*7xy^kHcF_OLAEC*vZ
mVeMipHhSuI*xp#;<G+qxm*aJ7w$7WRJ(0r2xdeBjau0pL@1);>lkAJ|hKay@yfIw9zWEr*4Mj*wgJS}O^x5?_u;>+36l!$9%h<|8B`E98?dBQ%^O9scNb
&BUv;Bo6^23wg6_i%8<wJ-liM1dY#kOqH8#d;;H9qA~lAgsz0*R{_RXc56VfiJ${^h+&w<neUpeWCcr+h*hPD*)bo+2G{<FGijRxtWVCtVqTx{PnSKmxr5
Vq<u2_cZ3hIK$kX)!Eu~(zO*|U|S#}p1gP&V-^RW;2eI9|g@r(q!cx~#yZn}2?D;BGj+3tw9654ojJ}yLBdjIUjHVTz7lO=C|N&|M<;0v#e4c{oIqlwUk%
szcif^tzKbeP3V#Halu(l9{53r|AHZiW&#xEaQOs|dn>1E4CIckj^Vc#&@ISsX*|f5JHzE+eI&*$_YmCY31FP@ysr{V^*{fpA#shzZI6qOQEj5D=Ty0fRg
C#CuS3`URdROu&IKkDl+a<HkGk(5ROdZ8>m$10oST?&-4xNEX2AiCJ|Gx@(tQaCGKnE(vdj<N4#=9XR;7xaes3L2^~9jk4UT<^0iF+_hQZgFIHP$z7+16G
r%}*At&pSQcGWbhGxEHYMi=_8nSOMrPrvOWb`kWSC=|4a?=`5YxhfB08twr!wkQ(`aO1^sp=bHPQOTzKfbgO)oeTZZs&lwg@O#%X{Et|0#fX-i&N<S)_k+
su+G2pQEgv*xQ(&T$X7&V=_xhW{kbEj#5LV+Q{ZHt>B_T3)IXbPn|P~&}?nf)-%k@Kr6v4Ptx*}dJ>8O=g<1rO``xw{opJmaE}@dA?)CQ0ET`Y=5XdSaZ3
jXl}N%tUK&V_i#rcNThQE!GQk7v0<(SF-E%(Xqk0aI=#2)#0F~TPs%B%Hyn$OcUg{+?Bj}ETU*Mvnb%34*+#Fc~>ol80=<CNnr^f7NJ&t~l$~DDxV6Upf!
yVZuj~7>%yMS87?pSAacOqU~&~&fKzFL}M5JnzL_<Hj8^}!R>;yY)gr)laZg@_!T$;C_&+zVC3ny&SlGk%MM(<xdm5yN0)c0*8wsg6MC(3$HbNA@uXy#(E
lcfo*)$7>Y@V68gP<gU5qitQVN=x-_Nw>d9_gpXF#j#a2lct)kuobGU}K48UEpDHVRbe{KY8^opsEW#f$pjQ2oBIe;P`P1qvRx!ncT&PI#BGgmrs#T8qBp
5FBx3f^ea)BgCFNx^4@9O?F^G0igh-@CO7w|a!l9nF<u@G}xB0mds&@2q)w<xaYS#~#O?VL2Z{o|})<lxAsXwMtrYT1`rQy=3D;y`bW_2*yVa>Wv_o|e5g
Vu3%wMb$J}kb9p7P1l=Vzo}ndIUgnv1!4GoEQK$LJ6QJ8A7}LJAbC}Srzg;3DL#bEpT?#*i3OoZRt$D4ZOi8(itht=sx-NPgCimB^Bx7+PZ`V|EqvEp&!S
cN!M}Q+pna?BxrwrD<6OcU>Fls@YEp>k!mfPTT%Ty;Y#J+A8ZRA;wPN2#Vp5A^)qRLKcMP7wfB9?>YB$Z@UWT4VDv0f?@PYLsi@EACH3?r73z^!^28Jj`_
H|Bph1Q<qQMCfJ&suW{iEorE*O2}EA~SJ0&zO+n3}|h+rw53&!OtwbOO5S)WftkEE7A!=#Btd7E!5XSCjt+JtrO-!Isn{2>rl0~$<z3tv*9MF0&!xqOd=D
OChuy#A>0%z$G~pMM5iX4p8}GsQb;ROxPGwH3am!ZT@tLiVbZdc0-LRv*1WuAODQRQq1;7CR)TI5V2>LzvkZk`&~#lJKlvVhA~vS>=8F8}<V*`R>`7-sSS
1j%)w)xU)Ee7BU3jh76~h@YNXFj4sH)ib#h86L^9wf4D+B-V@s*5ZlsFINeGtU%MB8!%nL^=0Ks_jX)ryBNUCBu!Qwoxq?NY$45C1jWH^tGZzc|bMQou^#
0v+KgRd?z8?<rd@^=2OuXZpAo&>a82WC)Y>Q-2L)i^At0-bZGQurV}3WwpS6p~r!r1^TB}cxelbjD+4wlA31C2F+V-;OR}Kk_=#mzJk@Xtg|jk`fc{3Ccb
-Lg-8i`J?SeGSskU(VYyto+jMY6DP_K=J4^6ffXx~CnZih<NRDM=#O(t&I)T5_Fx}K1qvHxUC+7!sa814mbuw8_T?qu?k@M*ktUK<YCphBSC7wwvw0=`QD
Mg=vH<I#erSt;?L%GBEQd7EcbDrBe#$fO2Vz*XC+5kDV=nqp`SgXEM;6rYzS6Djug@c%0VD5_}>@u7dfDC6?T8wswbr?w4s@n#@S{fan({ZCesl1@;*#Ec
x6R+v_E5Aqf{a!5|Q?Qw*Mb!^JBW&;kHG1aBdLKSZ39&-=r93O=KB~@8Z3TUPXHp)u`4?{`o`vbLBqkSGv@Jw-J&>5wZ9CcGC>3u+v1$1G13L(zNYXM~9V
7XEu8-Cb?ZrMcE3rOtgz@`uD{z^i$Q#K23P}fv3nK7LMyOpl4p%0JX=8m{L%aIOv+7-&r=Po{km+R%u6wACHZhG)ShWWtLp0i*yc*1o9!jVu@{)TH7V`tj
Ybda2R$Mi4>PQD1BKQ)#)&lKkN-E`UM_{hoGU{4*_vL6o!2RruY+#tN?tdICTE$srp}{>=p*QqA2f%)9yS~MppqAV`mF|W-$^r>4XhE0Uy^J~FAZ8O!KkG
#HS%Zc@i(ZuFN-YlgH1J~7J7dJ7A=i|>CfGgrOTbfA{l8dVrL8EAlJ*bQ`<aZ6DD^rZ#XUDYzq2DpVhW^E`Vk%e;gfi}paIFmMZdzWgM-LxOm)%wXN}Li4
%G^4x`U-^p^Xj|wRQguqo+KDML4#VzR%<2if1mXfRqDvN!z*HDfLy4!(-XEK1qs!<=YgN{8W=`28pXGmk4sgb<P8-#_jn?j0c!OH4GRboN{Df8$pzLSbPO
lhl@U6C5DI+<VcCzd;WT9aCn9ZW+1)}V=ts`(6G)7k?cj9C8c2VP{$HEkfuteqtm!eXkloOahPHNJP9Z~;2E6-3x0&7XcHvYL$ER%xZrc>Fe7=ksa@>;Bf
Qt{H88=3%8@U3oc-8ZT|>6o)pT$xb&|Q1Z`^PBUW)I}BhMgaU8r6^{{NmS7=S$NBX-LX)1D`3Al8zu@J5T(`Q4N}B>_T~e5u!KeX97RH~f!oA-m}T*1e2y
ku)p7gF1j#!NUNQ0c(*%7ISdMs7B!h#0x#lBt_9xdJB<-$}fVQK>V*(4=XzdKV?aLd08vaXdzojO1_`s@p(&&nH-$<;U~(BAG^KGkk3<X<y*{0bpJSX$zn
AeFjS#)5Exf-boE!;1o$qSk>M{mjX<tSZ_}ImC;hCF_98-%nOlgVlP4yUn;obJf!&48MLVr!r@S&mzLm{WSvZIHJOkzu6dv!1LViyZP9b4#b3-JWnd*DFT
trB;xeXR~tGF<n%02|<GG_Wy0dvGOO$NiIU%nm!oTtaJGHIS@P)02d+@rxNCti16Z4-PX&@MNgb;a`(A;2ie3FBX64If$+JRb4#;H(01*Hqzs$pkFWw|^n
8s=)oZfyznNUimN$jdkpKGv#%STo~k?Xt(^Lf39LkvQ0c|yw!cDpKTRBx}|%QI(r6|lPG(5_c&~fg@0y+iK-E~mP`_ljb_anL0Ac?%u5%1Vwj1-!#d^BEp
16lzQ<V25YDAW6yDu;olY{FI;^#i+IBd6xpNS^9y^fZJe42$c`5|%j-GIsRe>!FZE9NiGfPWb9!3UQ<<wm&n;sLQfZb$B#)wNrKQ(JMrnfphiWswOX<aHR
M*#f1c1htcqM3BykzD1l(#QTjLMzAbaO+btoMxNF9ltFa#+#D(1E=bzX7%1^L31s+2tLRp=2>p2x>cDfh@e3zN$O^6L|vf2*BroOi_y~Pbd|<<hJ+gmc!J
yLaQ4yF9$AgVo%;IpK_qHet&3#0<szGv&eNWZB!t}KLJWhW>A2ftoFWye2AYU4jT;ariwkvAYez7}zZdANEs;E=Cfx&bvZP~MR9tfcp3^Ozl@<-?t5Vqad
P{*5mDu=7mEG{#ayl4@ZLkf+W-wJcl``$W8mzN=mihX_RlHZVM;_a8wz!gug@I_wY?)_;bSN>|z&Uer>Y`Q0ntBlUxtb-;W#!bKiePx++J8kZ#ol{9{9zN
M(`tm!rxR8jgVN1NFWqfnJ+m%Cu1SqvY59jhE>AXRVUBvZY%P<D3G7i{qBpEcsh>AaNTV}Ysnzm?X(Pk69?tphbM0q-YpdsGuGYjtn|xq$2TGCdDq?G&I$
CCRU4Tq!G#s0%`Ngx-d#YZO7V`vA{cKgER%s$Apuy!Zhh{g84*4EH01U)SM%zf5@i#(S`LQSZdBG{QSW(lKtOAyN65E0<bdRlPh%+&9McpgHmT0m6Abz@)
4@05ZgZoLNIJ#;FEigT5)N3_7V;7!PHlO-tQn4iXG90NoTDDt_q@n@lDg{0#<zg>bA7qx7^Yb`y@k7);`b}#s%rsW~CzUnRq5^+8v@CN@8=5qp)j9|Hk+W
6%_Er>TP)KxkmS-f*ZTdy55-YG@AB32{A|hDd?TT=Sug=rm$LRc47*_df`1T6EJe)W0VXC!uGlewFUjWIn{c7?j{sj0!99eMoQtN5_Ij8Hef8RuoWSrK*P
Gk5f<DD!D?Upz?yZ*WO0NP?6NNp5p@ZMK>mBi}j^)6V>ss7fxs`VZe*cRt>k>=|6+ACCs9gxAEYgpd@?et(&jO~?n=mANcR_W>(fCHdPH`D#QZ`w<{@4io
SUrPSB^kP?q-G)M~DG+TNs-mcd6GVXVSmagd=b{?}e<9pF-fTZMIGxo%jze!P@ArY*KAy19I1b!O{TM~GRYkjP6&~Gat}MVbrsUSEA=^PqC<-=JBwthv+)
AJ3s=Kc)2z21<mFgx9F9)za=`GU9nqhW{sfARcXC_Xw+3M35=Tum{x4R^SA}L4B<sCBMoWT#YP4WFr;$oYM4=?m3iO(x7^HbJrAP3gnOnY8z9Gy{LZkC$R
nTtSDGss};qEsGgxAkWsfn13X-~%k7X!AAqZ=1x&4M@qT5hT3#-L`7<Y(H=M_&3HrWsD*0e!t`}Um-Ci55xl#Kl-gAUL{>%l!YhBn^}8U9*T}#FIu7*;BH
bpbpm8a9t2x+<K`Sou;_J#lSpJ{a4Lc^`c?b!nL>9}0@6h8!(Wa1-&zJE+9_$P*Se$Q56q2VN=P4*fABnYM!nyD1*>xuqw9kIiz_MlMMQ>yyQ2>$n-Z;e$
Ppom*};eadNwPKC{wfQqGV``@^4guG&E|5er9M8PAR0J25O7RA5PJe9pu<Qy^0<J%;d}og9ODuF~LK*nq14;*dW=ly%dtk^1HPOE2>831tPM1o~r5Z>Cp)
7c#|f-WaJnWDw|j$aB8(DpLkBE7rVCJc&)5L#0Rx8xgIgpZ+i){D*&uNgIMN+aK_xGS#`{G_K6{MA|VKn4o6TxM;n2Zrk#mx%JHhjgk~!;tSYeTB7gSYn<
RDW);(?qm->y06i{`>lY2t14E+ay?fy(sbRruX%?9y`rOY0k;}9vmHp%R;!ji30B-LiK(_X98LwU0{F8);~7USszOPRq85P&;%X3J0oJ&;69s^Ut3v+Q<L
Y|p&-T3NP2R`r|&0DTri+f-U3(>XHB3!-#FQ?STf&bT@Rs^)Cb$$gB{0P?+*awJS7h2%dk=vgK{;tJ@`cS%L1oO;@UVy|Iu8q0@~_i8Ai8Ru{}Uyq5eDCf
g9>141h0{%4@^#lvX*yi9x=0Oygbu7V@4WgaA3Jg6F_*PXf1~>obP^R_1x`>caY#hant4qlXTLE=zi-;}siTmQ<xGZw))r+O{^B&udWTuv<<bJyKDC6Tfe
ZVw3m$v~(kY8jP^en6KxA_oIF9|4wkET`2*ilZoz5*F8BmxqHgLRFBr2$zT@Y_fu`5vP+%WMgoE?Ak#QomY)fiPdJj;xBX6>wSkk}4*Sd^?;4b4?f@nd~q
1QHDVfaxK8V#>Cs3Ef#<gRI^k9mO`AIU-xi{_u^NF(Ej0(E%y)ITGGKBfMXgH=BHG3BI~weJJ<Grb;yxKx#e673ZvocL*l#$!2U59H^C;9GO&W&N2uKDRX
ty2)kCtO2Hiw$Zdu+Xmc?%AuJ83#IkAgu^lD`kOA&!1-s~0i9I5=%ZhpFwmuaI#b4%a9XyceG)sJDGYchkP6y;@CKX^tYBlZ?Wl~dIP(Zbu0U|8h=>}<rV
PUtXeZ?*WY`wSkt*nc^*iu8;9GV^ZHAYa>^=J62_j5>7N6+(P9ao!sw<)}xkHLTYEbTbocr~im&p42qN$o!t9F!N{^8J5{e{{tGKuRk5UPmgp@8SpX4o%>
k-6X8r-NS*N!n<DA3g;($j4F?H^hEtS(i$(}{`E*p~)8FLTRTaNp>#J0|6}r_9ZG@cLk7bdeUxl!~qX)VJxsi*^^bT*>tRL_|df^xymIw^gb7!1Bgl%>v>
$L-U{PhTs#I#|KL!-LbToY8EJmbo8THJGCQ>g#%0aqW^apmBT*|a|H#zJo)$>`qn9a(|&=4;2ggQ7phI7d!qD<&(qGbPh&a8A1+JdN}qNm9H~Fn^8Q6L*X
@B?rzXquD+;%b?9;yP<bdB%#3OG~Xw6ZO^_yKY|oS5f{vR9o{ecwcthJvm5oy{_HBMfvX(sw?!iVMQi04Z={We7_7Mq<Q3)tQs@Ii#i2%Xq#KEELYtj{gZ
$`Z)B};U>e0T{qy_MnxaW9{l84-j*N-^rIQt`zr_}t5u8bbHz0gZ<GI$AXC*joXrZKX6cJCE@oqfcve;Sr{Hy{Q5pBq)Ab~DsVk!}uN76<d^UVTj>%gl7U
3u<@`5Y4PFYAYaJR5nEr^c2#O(B1Pte1cAL;>pD{cP;h%hwKu{a$||!f-?v>CAxQ19Vy>Qg9JJ?0WcM{-a8y}j=pd%ix@V(*XOk##I%2=C%*A39I~wFqmY
60ZXPW)+IAh2WnvcvQlP_mmJBf+S_QJ-4_-}GK*S%n$r~1OI!@8tF0e!K6NpZMElR1IIO+9jOs2ez-eUSnUO-;Mg1r(9Y!arE^By=<&^uy$48Sz&&c3fj0
1Lf}s<U65J@9vxq0(8yR#!+;6Piz{wrumyWrUO1baOB4yqEjWxY4nr$85q*5nLbhyy67nfh7|*gn0hFDAD*>3MgnCf)>^?Da?YtTZG1<;-c#(T%`jyE$6}
GX~pg^ZC;BMI8>Uc65a}&#>k|*b6<~rR?sIy!MGrrVLxwP15NzUu)O+kik8qdrcv?%j<w=LSWO`F%P!8PA15*zO@60jHTL|OUp6`D>AFMgHvcs80V%@sIn
lBr@}PT~8g$l{CK)p!Vg0Tf&S$2pH3aA&#7%p%(<G{T{N!<or7hGtsqHKc+bh4kS48}tnA8vl)1V#(RA3>6g9C%7@<taux-uk_Bi-sf-STEa`kK;K^EaSn
_NtE~LTWwrzI+*Y{dHKh(VW!A)%9GzBo?@l3`b{cFP<y^7j=Fj;efsCdkSCBd9k|2foeOoY=QH2^-GCQ!_r!poLPZ<mmLbGpy;_~4-gVKnY-^V!mh_yx^c
sPTVGBoTUEo;<~Fhn^ocXffu~#*__Tb?0L<o_<ahzjbXOb=kMu#oUu_R!2)G3^I2TVG3WI)}t;8yc9_-u32UMYqqT?F**pA`CQ<%Q{!woAOm;Q9`%YY~w0
`k)F#v!nOU4=_F_@8<kiX9hOO976JsLy*@vRxY4^D8qy`Xw*N=kv|_0?(i2C^GK@O@1aq(Ic;Ss)#^wmC=QFufb`C&;zBkI)&DMQOA(q_3sl0ue;0T^4@O
jZ11EN?z@XSkc5}5Z9>2Q%Jn#=lXCZNl`IrzEPRTSB%<ks>jRzp1le_LlU<MLH81S^|K6(P<@y4aWyXLP?;j+rDTc#TtbmLzrDuPOuqy8xy)z4pDzmq;I?
H7Uv>fE)vF$axFjD7eVhIyU$h(+q&>daEmgBlN$c{hkk}i|{IOAqG5gs?K&Rw~DC7AvrZ^W=d#GI*Bo7e96m_6wMj{8e7LFkGwL1nH3z1K!;AZ|t3m}vu4
f@>^|*R4rz)b$%2Atq^)p3YqP2=>^SsWXbB4;>w02FENCB2`(e94^dw{kn`sztjG0O!lNED~0`<d-Q@R9tx_T+tapRh7g49Se!@!@VEt5NRrCNeZV)^MUS
22RT~Ku7(4gkdgnXQzWC5LMMuD_K0GudX#p=NW##m2(zv?SV`<n@=*o7#_CQt0BSidafWJEzZT}Qa7uX`%mil89jsuI}97oVEmrQdl4}E%n!tb3GYOuAFa
&W!uA%3wV&**m)lI<XS+^2<XxaZJVNkJOh0JSypBS|?s`WK1OhRZ>OSNI%fW|=5iCYJUzG*k*d0}IgH!|yhI)>jVhQIqP$>nvlQ*wi*}-a=56ZpJ}c2yHm
i6B+RM+vHHA0j&c$nc&F-HmMgJ3gAk;UN5Ls{purp8eW=jCKKA#Ut=JimK6g%4x|07z)vssdicNxfN|aV%Q8Y*TqHwi-2KJbK&>oIUaDbqY1Kti+f_W>qc
j88zzb?=y5<QXz%kvz8K$9DBqO)r-U@uFHoL`DYW%u0O~-5pAYiuJ!&>7@=Knlyat>R~07ReN+wlaV|8Zp_Eh_Kllv-VOq!96`uEHpz@mAcSf0n*JBAIti
X~&h6F~^$8lezse>NSeC61s2bRhHD+d&!fvw}SkZ9Ly&^5H7QqDGI}K1afxP?aJEmT?Plx7ir)FjGebmJYGA-|DW#zPS8N9?ofwFZ55m0Rv^5wHWLioMDI
55zM2P#AO1QOGltCxg1ZP=PshB;e<KV+JI)iu&e$QRXQK7vWf{<f%G2A2_3EXD3GV=S%JcKX5D`m|2J=Qi-zriT67&y)blNRShP!*;v>M5$zSZ<Pz6JhP;
vG=GpuILLB)icA>oy}g3`Hz_$_#u#L-TED%==`V?|IaLa>51$DNMd&fdR%hlFNf4zs;Z3xDHtGMCF`AE?G6i#PNcAvFn$dFELKwx^|Mj86=UKyOt)Uzi&l
}<-b{cls!$;8aZ%!3%8B+*VSF>-56@Nl^}(x8(F!+=Rjyi6?o<+G)RK0>;1P{4Qbc&QB(aj&E)#~RVDQRN$T$5AWphd*sRFY%f@9P0oeJEuLlmnYZ&|~Y7
VpVp$|T-Ucq=4i#w!v`%eGS&|e7Uw_ste=nBIXE9puqMJ%uEOYK9Xzn&C#MTmiGBkIV}<r(<qWlHi(b#a&vsCQEJ<M^ZxAF8YMICzs}4tc+ErUC4Ysnu1j
loWvcxG+J0+bTEX;3S8%Gd1)2`;O{Dyw7xyQW7(NN<4vsvu79fFp+DdndxI68voq1Hp@RG|5Ot{50S^_!}^c$NC)zR|0_3uUtPf{u@|qlulp7_GixF9dHV
f}Zl=}QLq|@EkM3Y?MvT-eOY)h9$ibdX<GCuh5}WG{P&&#MGDQygN#6DTbvQf{<X8-L2_3qvyIuF$E|gOZP<;<I^CY<dm=4#sq81Z$eSWy^vrLJtA_XB9$
}EpU%0RWI4|<mwtB^&HGR;X3ajBdh3p`F${2V_L9qjIF|MZxgsR-oW>Z(w;sGl8OQ(?NJSE3lA#s~fPn19>WIyRSv8QSZ~BoNCQjZ;j+Li9RdT;FIp-3O?
{-lYK$JYkY{erf88jYY~D#L_K$A6g+l201*|Fi)9Qq4zMap8>x3JToJky})5tJVtH)G7$?FQwL0*t}BSV!y=*X*m@*3kKf6)sNCd1AlDMuZCB4F;z{&L!9
z>3zl%+#uW9_@sYhV%6K<qA${N_VaMUso3PgLD<HQJNQ89!XX152*8%bT2{Wco}L-FZENut=k()@=nzuYWW01p4}G7A{ACErZE#tJ)k&MW`Q`l6-5>x_{j
+IRaKuljF_9X1c%otCry#R^8GxvLGuzm8kz@GRmRX&G)`|Jn<ak53mAoqYg-*#w&@GdFX@uSFNT5Bsfk3N&)RVg(A<&0%z)qCMp{$%QS(Tn-KkB6_1)>9-
*MzEH)>`&7ZJgK3$2J*;}dBxwu*XIn+qDAG5J=jL%TcWfuPS|A{-#o#d!TQDa(`1m;(LK&F|%bCWnB3*0<2GZ0r{W$ms_RiwpC#r2Fhzd|X*gCTmj_rqD`
{Yrs;i7n<ab?Safr~VbrRD2Nq7dl;1d|>r9s~foLCL}hv?o$Y=h_q9s0SRO^p?1vAh-4J&Nbw)UsJ$8)-4GDg9~^pr8igoJb80kYW!vZ{&xv?2wBO9UoY?
4cz(4>1ZLk*Wy}S5Q49gRF&+-rwWnVA)LNJo|KU(QFh1$e%P22n*=C^lFwT3hB?=Uzm<{%^2u-`2y_VZ9+dXhGeyJUk`%nZ#$pY-lf{n5*9CPOhjwQA=6F
LA*`ACOlfJ1Neq9tg^$Hu5~heLCS;ZIGhkbOm`FrluqPxRmkl%Tc-6hps%mZwZIPexYf&I-zF3HE29yL2E(>BvcGyco=Y$z5Ca?5El=Yqlk%zT^PYF1-?g
YSz{pXw_{5M372<nZKp*02wK7#OhAXv_I>g(USyCK(U3OmErNhI-_$w>`d*#JSz;vFs5)%%0+=}P^oMneX+bWsv`#qJ&HG(wQqEe#2SjVbm$0rDmf~8Q*i
GfdPeV;91-Z>1MM#^+jW85`h#Lb1VVu#sOO>;h}5(4`5eVtgBL+1-X|)n`{9Rg80$AnD0D$Dtm8q)j;0oG*?@cQS~{(>4IMVz9{dTl@0c+U%dp6xk5K|A>
LT&UsKqpb^W7CeJ5CV$rAt}&HArcWR((V<5X=JKFzckU=OrorL-N+^ER=W7H7|1Bjx$?p*yb&ga2ST>{HCR{Dn#cB(-WS73=DpXx9>^NL9ke3{*}2(5S-4
9Z4M$yxW5r^8O8(0wPv*c4bj|ZvLH+4JEG*Bfz0!A0M4j$0|8EIofFxWhyEaEA(yv_Qpmbur(&8BcnXPY6~xw>sDbc*wm}+yMm8aJQ%G&Hc_&wNYmu6+lF
m$uN@gNage5Mex^($uxbrXq!b0epBGEZVJ;5vO@2jzJxbF10-+bAz(@dwEDQXkT24--Ch_yDUwiat8-ue{yG7-wc!IpWutst)t)QbYMhd{v+l_x0G=ig$m
Rx88OXnCYP9$Q6J0vzQKQqo)g>KLAH2Db}|!WbQpNWSB5&fN<h*Q?a`xM`|+VF1LCLhvz)m*>;hnnoMr<K~j7P;s`!Oab;{Nj3oqb;-<cPo|$mO7aKe<D#
&flhb+7RXed@#C~`bNPNbp*=B~TyD@-cvUp*Fbv&Ez6vy4=JDr-oAdc<VE{`&j2nY)G!x!&)jV1~4ChaW2YeYt5$*I-Szcv@7aF9`bXWJrq4>XNHczAN0w
PBR?#Ag&`oUTWRZ_9z#OS;*F1NmfWPs>J^G!Ga|`*e=xZye`$H`aykrCp9^h0D96e)zm1u!n=fA5_jtt5)T7b`h=hdC3?l^u#-`x^ic6)vL>hW7-tPyd6q
TrJiwk@YDofVPj}8EG`W9rVruCd1E}&;?CMhhU-^I0ZF^WkcA&*x%7*ubEE#Q%c4Ks%dxhUpgJM1T*r{-J6YqStoJ~M0(OcbG?FB*1-swDB2v3eEL1_Drt
b0K7)bu}knEzkx50{4ta++@0l>MRD#umq{IQ9qrjv}Tu+&P|xNQ-E^*9C+<2_CSzEOF+D1!X%b%AzuXZ?fD0F}2EzE3b{9d3@3v!sMD)Rh&@{j*7~qx-$$
4H!GQU?fGR+tfjrahuI!{C5VBsTjB|(Ic_;;~ccPPxlJ3XVIsKr}o&_v_%ffIE+8SFnq<zCWHkvgP?z&`0H|(nf3S{F4k&7wvNL|bW`rbku&u;s4<9mWId
7$SH?z3Si&P1T0m`Cgde!K_WPj&;lGtgT>AK;tP+Pi{S%>mYV!Faic!JNfQE2%FoM+%>fv?zNRQ@BzFNM5F*VqDcIk3sPGL_DwS7z7@X#nvvcGiWHrs0{s
NNUdRoXZ&ZOLtObP^O;Bb>7a)~&XMkn3v-=^dng9l)sJl&v3+Sif!gKd$kPcK6F`>j&aOtQiXJeH#mEA|tPxHH+r&oYepV4*SNl_mL{*qSKlc%VM@bR3F~
5fxMuoq+t2a?AhgXprPs-uE9rE>6@rq^x0`^{O9Aihfg(Oi?9>ppowPRr<Z6{(DA2lOc+9p9c|*)&ORf#Qq^ES_k;E41M}X54ce1i?AD|?)E<W0(Titli&
g|?P)yw3>z@8GrV~dO@xR(<Ti>Hj66nC2pGs0Ckw!Fo5G6v}Oou0k6VcPsIS+=quW4#ofp%C4DQ4j}z@XmVPOIoPy1`e#Lx($Od%8q$UlRp=htAiX-wW{K
cdzkS$%t;LH`IG9K8YFW{&X)kkA-$rZXcR=C0@sBAV5?qKWlHXpjoD=xe5E7Xuf44pL_yjZLSuoCm;9ZY!;`fFD?jnXTz+xafo9kQPb1ydl|J@vx1ge>!<
x|8UXmf?z9luW+I_oe5{<X+Ot`Kwh#K^;AG|lauVu-eem-9U{?(=D4$9>se_R#;~LyF-&eP$;iPy3O#ugsHvd^a6^2`+YcNYo2a{*)gbSnTn6(k%SoxuS3
aEq3*2ku}Tv#s)ppOsLma=zo>P3ZiG-tQl&O|8pfi<?mL<jACuY$=A-N<vA3uo$+brDPFFcjTSJz+?_j|?r1*v#67Y}yyTSO4Nf6`j_#vZh%?cm^Q60p1?
(lg_Y~rCcU<3BOnQjFRu0lF7LK_Z~iVV-xHThQ3#zK#6*e|KZMZSaTni4p!oPoUA#`3ldN7{MB-&TMS4%5=1gAW`TdO78)TPH}kIRlxZ+xB6f+1NCCl&(b
0`#Wg+beLyqVJTJVGUB#cAyae`#TqQSuhm*l0emn<91D>^7$0tCn8JI=45FE1k;+kPj<+n3potH;7Qe9Qj(vjT$2y{gXMsD+CGib7j~7z}w=omOQf+HN~9
=R|tHk`azqUB0c<3PbWs9xbFCpSM7B$nFb#w_idL)YJ{oasb}=VI|RBys!!~Yv}XL6lR1(HHYgPF51_mch2%`dPrN=atz@5M)(nefK|9LDgDAtGSB|TyBb
OybhHcvomBI8nT!S7zX#xfOp*K1t=By^)cj)s+Z49kpH$~P34kspf)$5YY6_%FoIo4$F>C}fG$0ttZvH95AhmsySSp_$F~0yt;~o|_#>Vj1wOoI#wOC0nQ
wM1>S)JKLG<uf$<ji1R>ylhr+Row=-=sXx;tK-|AG+4tkW{(a?68u%0U0WNRT2&K><gneMJf9bn;AZinN=T`--yaH@`fa69n~+AW>w9}?1BF-$Q$W}CbN>
JN6l|{g$bTollz*}5Hi#(T8Eegi?(E&Zv32$(N9g&eJZfa1z_9IR>pS@C!DZ^_(V3(ZYCa;RjM=%w27A{3OqKJXTiB@R&-kwJUGr!8nuAS^M)Fs9rXRcmd
;8bk8>`r(-HyvS+h>-)nE-lj^mHpA13@x;Wlrr0G>)~(V%(>^Duat1m8C|yxIt&$EskztwtqY0YkaH6EDMq`w&Y^Uv`t$$LSDol?0{qq3S@nfk5s_=-G~y
EZn^^-FGVXD1q|=q$&m-^gW+CU}Q0XPQ9Cv*oInxD<5@N(zVS1MtI>CEV9<WTkMA0alGyr#{;j~bL860`k(tT4<u(nA-sD31&%Rl!P%=EXyvlajOXNN;g1
7d>vs2gn&-&8r3mhZs6rC;nO+fUrftXdZ2)j?EAR19%T5uJHoypnCkguJu0HrLJDR&TuJLI-y2?~dplq5&JI8D$oJR3DX<+PIjuk;a2o^hMAo^F-cz;Kpf
RQ$GHC9{A1CMHM1zXM$k5+s76nS@*zdhbr6F6>+Jw_w`rR(tDA3Zzl=}coIISY`6AV+kvzFJeI`QE@@z0C*Lm-HEsjt+Ks_;${3?r(peSZL#L-pVAEcbg2
;j@TcB6VLC{DHM42-KLvZI-vyz3{K^GI5Go&9Mk&<gNo#&u&5?f2_DA4K!g0Ws|0pHP0QWP&fI4XAX+h3&{pc`BJgKnQly7PX|Yd%{ErPn9zH}QCB=h~<z
YyYx@zI3z$sHB)8Kqdx?dV1^U6g5Q@Lou`~Y(VLvfo3M%4YIL_X9O=EQz%SfBd_>#(SWyLcFkn>}&p?5$qKpkoM6*z^w^fl-#dkO_sbY89zMsYAr6*7_A-
*l5-VevJlLMe&Zx;;-SuJul&H|3E37`=TPr3`%b;Lj{6PYEM<o@m_lTbw2c`v7FGIssEtMyCUD@5YG#9;$7#*X1{}gLdq6PD#{8>a5~{Dv?g(OeTNZ0oEC
sD48MMtqY-zi#`mXFQA~g)xF-J^(0EqwO_&V<8lyi5o^5dRH#OUX?J`fF3*ZB&IJVPP*pUml3k}uvd9y*8-nI9upo9pfbwRr+emxyJj38FSodJm~6Qc}c>
p_SGHsRL8MY>J&gIe9h=5mF`*<(yrewl48&lu#=cf61Bi42FZz&87jvE<9AEr7U^8^i0?RAavkO0G=VY(VgUkChcr2hDOb7%n_+;{{o1`Rum5xa=8<j83w
_r8423+4D{$wVZJ;aQ3yQTWa=?qJ)H-pDqOlqs#s#3O}s;^}0RWjXlBHWNT(D28K>aUnv!HeX}WH6>F^oD+=S9;y&sL5wLH@8KRcshTX=(8HE{hbs0rm|E
=2tJ!+ScvStvfvN4Q2&VLvvm*V3ZH3V~{ewnq0RI(l5WCO&*t#Y(U5ItnXZCmZw4nP$`hh8+8@%Kp96p}*Ycy9A~4e#>#?BlYsIwi@d*JQcH{N^T06kVtx
tT|4=kI_9a^!bgZDzAcO>2Hum${DX`e`f5PNbp>YVzMT$XIr5YXj(+rR;#h}aHM)94#xk`=GHPifc=`<6>)4w9}NbUk-8oxoFmXhO6om_*164k^xp?DChc
|9#j6B;6z-b%Kf733n~7L)t$={&%r((%>}G>ieD~gvht`h*0-yWbQ1C4r4`$)UTY;M@B3taW-kgh*k8S$}+ymg~h_%TZEuy193nu}P;+EBb5P}%*`1Yql5
xV4$6Vy(%jtj0lc5c2+6zP^66T=ntD07&AcU7b|Mg<^u*ESZMhe-fxB(@M5f?baZzpIBHm1c-XuF*7s=+?Du|8*Q&nm`=}ez}8|U3ss@HzFYY>e9}!TTVr
Eapc(J@JiQlHjOR8T=X@6u^8uNzuhjDl@{apo2ZOkD(l>^3V5%&`ue!Lo#YQhbj<8=QaUzRJuJZK*eGFmnO7+9FoMQS7`=D6;G-3V&r%~EBj@m*XVAl>Wj
s>#DM&bZ*d=*G!SeV(6$}zTfuBm4!8<Vf3c>51?6$Ef*sSN~L8;jRCCH@BzFoqiErtM#7{r5~ygrB45I9Khu#*8iG+HRM4Z}Z+i~A<7=fo_s6twmyQq3R4
tV$n}%WmdJu<MZB+TQJYH%0_=7N0RdsDHa-6(+Nd@OfGssjyIgzBchQIfI#bnFxCBOgz-@mx%U=cf<(oOj+iQvv+*KouVm>oTz=m5F3AYDUlz)kLx2b#Fm
Xh;V5s!k;xoXc<!9*)0ka&p=+Q8Ln!+LgWst#X*h1Qn~@eOJ&7EhlUE8is`OH|hC&Swcp@fUjA0V8g%Gy_Q1>4^tFpJHu=Lc`EaP7dVrf@k&N~dv{dsNt#
7seKYUcHdB=G2qnx)IuuXZq5oS=xbM*-b`J@rEttuG_3EydEQXg`eufG?2N`K`Ng=C`?*iBRw}s{AZGlH>K`gX1tSPp}rlb7CgiFM5{-@flEzW_^^dM!u<
l!SsqzUPqlMM*w&#HOOdXbwr#`SinBMCgT@5{x`QvAp+aimaKBF$B9EBCVc#s?L_)09-&QpeW>ryT(3Pc(i8bh{us;-E1v-!g7bqokT`NX!Ts-lGkl&pOW
<J7<-XuBj6P#Dc<*IIEPAgGfi6J^wQcJT!5O6tW4tA^;mWCxqHNJ8XLk;)PO;v$(a0|cxV*hKWjMSIQQ69&CgE3H#GL|qAPdNNUKb2yPo=&3KI(A!I|i^3
T{k1g7ilH*wpo`R@(JRt<*bs~>ja&XH=S^*td~trT3ITttLH?1WLxdY3^z29k*Du=Dg-zleK5cTwxF5P^Cz?0NJ6W>+KoPl%{gq%<QJ)w{d(vV9CE_}{S3
wk!*wK1;Po&}Xr)RloruTumIEPvL)K^siN)tK-_N?m-lX?Z&a)=|qbO&_R%=38@4J@q$;#^n2X3E3O|dPUe9|e#l0yrvb$OJS)T&^`l2cM51u@}b3Tez@l
vMWKNzQ#A-=HGYJ?#TnD_7s_xDqKP&kb02H5!lTJbbId^04ORn9*urr3eX1F<(NjSh5{M?mUt@D8-JAJ-E=hNDQBPYz0fy!3@E`tbs}HQ6mq3@_(6_Knek
7j@4TwIK|LSSf^TM<x2EXblK-^1K$}ugAO2zY?prFiBV<%iWkRFpOd||`}8x#U@%!P{RNggl>i-}jv`wk0^U=~Is8IB0CX$&IS!63D9dV)hXHml7L$7J#J
cfuLc;2qDO?@dWAweDz!Ut$tpNuDS15<MavEgQIx7k~dN7u3fa!o+0GcK^Ai&{AsQ}mP<Q3ZZTkXbkP2_P`)GO_7B4-oBXAT)-W|%$7`#qHM?F2x7b5;Q(
jH~<{e+=M{ZW!Eb2;|%C>j-YAPBN0FxDW#24Gaa6ybEr-dy2?fBKk<h4=!p2ns(Dg)BgZ)NW-2gJUE9ZH>;e7QC&F+WF06g_oxcpoiPu9Jac@{wBU#L#h%
i6sa=Zs#ueB#NR58~>ql%L(5P5z(LWB89sMZeiO<ABChP-2$Z#?HeZ1+-*OV3wDUd~5juEbn*P;=@IcUCgspOHllE!8^TNKlCdVXv=aYKbQtmrdd=h+7@I
T{F5ANNolyfmifNS^RdNVE6D#M@H#jdkJvod!+$rH@SW2U~`nE9QOELu=@@Jks(q!43g_z-UHhp3NB*q<;z)IE*k0QzErIf$Zb1Sd0O(43J>t@J^)5j4mP
9ACg0rA@l5aTYeRY8VzX_8>kPGlw)R3pH%jAQ~;r`tKH^(#hNPhb)RVcbt$4zL-&E=ZZE9xs|tVsQ6w;vbDS+F#8PS21iB+oh=g_o2PG)JJs0yRRS{!z(~
c~VQ2fRCxE5jYtCq++a<J&Qit;aI&Ypy+D78%VZsu%lxqc0Ixz)Eq>gP0Ju*T|oK<cq99h%u1XJxd9&t#U3a97XKdk6OAAfs)$+)5cM*AP46VDE*d{#7L+
`syvW@3w*lG#~|aX)D}~e0ww@?FD~&8Th#s@Y=f~($Ow)F!Gq3Z*Hp5=SU2{)d=X$Bt!<vmC>~MU|yTS4Tkl)Y#kV|`#$bPK!fR6Ek+j0ZE<43;(vIgk}{
X9H&Ym`!Qd%3=-W0UqN!-`XTOXxitFe%IxCL{#)07S_Eu{(r04+FIW*UZ267QuwJuzS&V^v1>YDM$GE~DxLtcX9Qr~gy>xcVr_QdpHHiDcR{H(x~TOg5J{
cGiaUtTF9Y!ZW4o&3Vr5&>ye(w{!c6<`@x$1C$j-IA2iJq7~`g(GXC@?4P@GmP+gwel5v_Z$!cUM6bN0pFmQR`inEx+9I8DtsQ@My1G7qkRjtGygDi5_y`
?HQpnewhnFcY39bwxigzruhGa<gOaqD{%d$yXk@+f{J)sFqE*&$ey;v-Ez|pLbqY5|++483#~C?_9M9<%26(^P?U9xf3x|Tuy++Ma;<&a^$A{y31@`nllj
b*){T18*Q1{?pfi6Rj3U2i~dZr7>|NKOa{+9VJs(n4VhwvF(tvEl#ZduU6NzrJy*D|fKt;9bdXRPLAY08ko<LR0c{+g_aNJMv^IFAnGTJT1MJ4%rJn9d(g
Q;OIM(ThWMCDynO9f{IC%I52q8<@rp;JK+gk|Dpj(^~N+MM=IZPgiv6mLC1S66fb-&#<@b$A}H^{J`Q+D`$V&8or?hjSCc~`()|K%J(tv%xn2HJG_?@vcK
BA?0OS4jXPuKIT0KhdYnl{Xu!Huu(^!;buShw!?9!u(MBnJR__bOH~X0*?VtPQC&qfGG>oJ?zzeZ#D_6@%O7(s}mNbKV2Z<B+$;If~MeiQB@V=eVP(QZ4W
hH)iS%C&%-ua@9bcon7YEo5(yL29oy9%|VjL?<=Dig3G>>2{Ag_ob%Klc3c{y^;I*gCk~-Id!hQMC52+BH-~vPKRjb{Z~FcShK+9wM3J&<7`M_uc`GgkW>
u;G6S*5e55|GIwOi7PYn8*mC$EUK!^p4gA6g0?!bzfN}G%cSk8iV)Y0;>kjET=!UfF`Y~rYt+d;&nx_Fir7wzG<gV`4rN(b*K+xO>K~X_uL8k8M^`+^Z8Z
S@wDT!8m0o0$05uDr~g<@663!e^QiX%am2oAh1Mh3o5p$AI_<$-8j<Ydp|69jZlZ(}rSQA0edYGSan)LKc}%e|pbZve$ij#tyEOGT+T`j2sP+5q9K*EyvW
PVN#<z${}XIc2W0W4s5(Vs#RnC-`F6*khpM;Vi?>asBKB35_Ng6NI%F!hVy}$t;IplWE-*$Rr@3oQx#slY4i{e<v%|$nLzA^xGPAN*km4FPasUBZMRDN|t
=v?%v#lbp?38pvKf!_~Ff$USIICSq$WJ!sblCTVD;|e_#v-6Fee;XXs=KLMAv~p49HoS!Ne_ZsylsVz9X2Cs~7vAd<VYJUN)6y#gEhJ3QSnDwIWrX+WNyz
9K^vsm1-?=qgL0RuZ<tX_JzzY+fjB2Dm*Oc<H+e=DyN=7*7ORi6!j=)y-lPwOQx6+>k}&se2clZ9PIl33DlrSD#|#>>Vj<u5GxVfeyjCwDmXnTrkEyh@?k
lzY2kEaV?b5J%SK?d!C&43399%ZJ<s+J8>)d<%<Z&Z>e8;JP2MBLS*Lfu~xh3{!Ew<Iz8s7YbAn@tEiO3vepjw+2KoQSl&&ym6GS2wN%E(aIFsPjM8hOg1
c9>EEiL52SRR8D-K&=ez7h<{5bdTcWF+yfH}i^%qpBFQ)Skl>rNMOj}Yv7;2fYVvk(Xtq4PIgT{Z<yU(7*T;0tp!1L)EtP$zW{=6-P%z^;O!?p+)hw=!{#
{=GXWz$^o!(;QIX^ZcaeZ1UFmLRI^&^7m19DVNE~LH5j#9~NrpU9MSF_Pt4Bw4PqHzXqu6Cs>I%_EIr7awYG~D+wmThm4_>E_iw+>J3E0;F7qRQ*CFND)4
oIoLlQR6xIrpwao+8&qQ$Tt<ha?8|;*$h1aTr?B@i&Z<Em*{=ezRo)?gDp;&g!FsnFDl3&tg+T)i={W4ikm~_4+YeI#vQ+PelUiz`JZu5N_j7-<Z7n<d=O
xI&9Y716VeYT%H=bgEd>fW+q`=)a3*>-n?WNjVwQ8<IvesF5XH?m#>_;0uM@MZ4kM30cBJTwBJr&u&V6%&0-xr=DXPf?f^V(J5*6FuO4(@#E)ZWGhu#vxD
NVMHZMqhkU-r4sK#PB$r8nvxK>1MFDqXsHqU`ea7~PDnInRFIQp>;ml%1nfIUyg`d`5d%d5N&Hz0As>^+WAwte$*XNWM5HJF&Eo87R!tRPj2=4Mi!6z}-e
>~tLT(>qu_FWEZcp|}0N5*XsYdpLW%!m?UMrQmwo;<|Fe2^p<VBJR(VqC__rS~&dim02w#))Gqk6bAP3r#YOwD8MM-A<82xODC<Da%rYWWbrTb<ut59=K*
eWKXyx{&@we%X=ctl5{%(Zi&@k>UbDcNu34y02o06}?jH>>W2zYiFfXZI6-SyP2r^j{f7sIO??G$VmsmpR;`!w2i&O_<v@;9r+O{<qR^@@1^_M1m>yXYxK
@m%a3H-`IfazM0Zi%V5T+g_jxmPawZC3Cm_RhIR}XVO6RA`r#nakL|b~@V^|6veo~`WX`&32>H>oyDUVNk%g9w<h0u|>{19g5L4IzVF|8JE_bz&h5>Y5vk
0!zT09KILZ0Ri)cOm)utT!@fnb;TwiCWOPE8~_SGiz^nDz0I5&53qXTmdyeUN-f}^<_D8M<Yr7?I4g1E_xMj$t5La8Zj3U4_D|AIJ)7od!HdrtwOhgbEl%
mZqS@mEnEA)3TnsqFG&$j?2}gZr5IVf{wqG1nZJ0W%K=%AanAq0=%_?055(X)5yd2aMoYF2IygB<i6lF%xbC`4lB4#s^@M*~p5zS~urnZxI@3DU6ib_Z!s
p}V{m-cA`6S(Mvv)CZa~EG<Q-9}>f-$3=7?g2|VWF2po;Y)lY8sjwBPP&&F>pjhu@mr7oZ@Dn{_1Q{Qb0wS?k1L&i|H=S{0o;1;xCP#Kr|VV*?c|(G1;NZ
WX=hr1_rg3U-v)y+GOz*!M?p>sN?Dg8P?m=%fonV@0aKUgtP4^3ILR72%O^GeZbVox=$f71SQM6Xpka7)aq#1irM)$u`0{)Dm9?Ls;kmPT0@jIo22VCuHE
X(kjg8DO$6mEDds<^xBZ4lY?0zry_Z&c^(8D>rwW>3T;^U!T0#BJuxRSh)TMt!e1>1{Qe;}KeF=5Cx>}k{D#3ygim*-$`lIm&rBq4^6Bs7jS|1>K<=!hW$
1QPHv2gt6%bI^thj|6I`<&(O>1uAhRXn8p053Si^h57<@cdsNKs-N#rZ?XY%}>uR7y+a!Ke!0&9x^43CcHc=I-iH5H*hNVW?=o|RmbetPGa*!Ggo(4=YJS
tQSZs9e$(HefRkjZd$gbF6IU7>FJ5T)cL9r7>ihX)vfs$jdMgQK`foNms8&a&_2xcr0(oWlwmJU*vDZRPjW^l|l0}iOij|oh@(ku@LmrVrYj9ET))Jv(R+
S&R(#|7}qNCbnoMV-DtD8Yx^%xu><ay36pM7M_;n03bv2rzR^(3v<RzitIGj&~(NEiUzf(w4}z(SuHz4)zagj?M9I94)eDsn95LLDaHQw)D2Slw5GRcVZ(
(od9q#@o!(uW;x3XW)ciZ$Ou0vrfM2%W5E6!nx_LNZG=W1zVgu$TFnvt^O)kQoWmL+<*VwD2k=PM3pP|nQKCmWmV$5JX2JB@|qHk9TEQy-tkjH8K>Wbb$A
R@vVGYW7Y#r!G?r^vt9g2)SbFe)asz?c3W{qkAc*!$-#8aY+ln!twJNDzg3Kjf=NjJGFfZ=G|J@OdIt>czl$aU^G65Bph}~5<Lsb`+jAtuI?rV$A+h<(U2
3h(y7^n{-K%BVybw)dW7b~Px;k<UZXDib;iYjBa53fKpFp>mQjM#oUp3IwL|Cc{l)7_tA3Jgqp!cC`CHN6&pv|@@amPu(Z7uDboX8TTKa67jM!(NAHEqKt
dNv<{=((>C#w~))B0nn{Gx%=XEbs_e(e0bF}BRfKmT~s=5W{Uvw+2DcEzd!42)Q(@ckUR7w?t{^*nIh$%8*YDl!g?^S?0(zbS02b$IS&mYbulh6huwXfV{
cC<uvZS@!d9NF?b5;LVwYw{mvk?kye+RBk$pjP#7%vIkcuZb-@J35{y>@RNg4J^`kjM_=wYRyElsPc9r}i}Zab}=7-^#@$l{f>=z%H5G$ggaBZ)WQ?C{^B
=Gz}7=&po?s7Qke`8&LgX*+k5Fp7t<_%fo-|CI{2W%#*_4C8LzvUnw1^&fc<?9_nMFpuvgWdD;hyCzQa07$WI^v!&Iifoq!BA$zq9F(wPAZT$A)TIqW2Np
^Mg#-{EFf-jTI{AJ4pe#A;D!jgn_-2wpmmt)9h(^pC+5`n;Wy@~p_LL`4tOtW^U)>r}E%t?46SdJt(%sO=a4E(2h3zPN+<oO6PmDM9{`IrV;NV5sMjG`8l
uiSKTjN{FRadx%`Uxi7a`tuOmGpoxAClZqKy*Ytl1TCc>Oe9Mx{T5fZsT*49@a$BQXm9(Mj$tb@O#kx3adL4L~V#4c+Q_=EM51@$;WH?m{aF6L?wxVpJ`~
I39@I}$qn+8QH=XqG9rV!Iz9&#+-;9iizmP(xoFvb?pu{>OevJdpR_6um#Xg(PB&zBo<+&m0t~t(sd^_AjTmiZbK~rtXwXdpxjI$3`NXsxTzRWcPv+X(IW
mT&P_;;|E!3IE`ehj=(wmHWrQOL`b|(tNPkUZZ%%hyP!xBIpj3Co&betF4T_FpQh<@zV#m4c0#Cl&$&3o-WIN6&=%4z-VH3F`*k(Nd(AiT+LjlPZ!=$=D=
VW7`d-Nn--o<QwPi&YmzUlLoGlR~5Uafo?M@gl$MhQ6rs>^D7S=*ZYh#aPgrMe$iuxTt7HhRO5f`Dv22hdD!C%&TMMG_768T?c4zdj@16DQlirIzDer-OG
xXr=P694kir8_`_XtYD$}Nt-KIZlo=ku9RyMZ=6A$7tNWDLx~WDAEDndS3KYgj)WrwW?kzOx90NA_2efjs1SA<3p5ZoD`Dp_S?WO{G<NUbbM6Ln5vM46}w
tI*DYcaZ++MUqJ<<3%`ft2=)37+d?biF9)T;N{s*<FcX3b|)zs^MA5pU)^e>8#q;Dsxzwx3{6%|NaoZrEX^W2KdHaPq%;06F%jg*3f~3!*HCxJcV?!qkgh
;2L3IZrv`~>$rOmw@FKX5S-VdBCm*RAcrhfvpg6Y|b}p#hA{P)Pwc)Y8EZ#9vE~u3Qg7H8KqZgADQ+AZKaW-WggpNJikxix|WWlI<Vc0LaAq&U41@70KWF
3E2xXc+YaMudn2Ca*BVGd}eaU)0?#LKT%-;upry`~@G19B8&3kF@jrIWkTHHmMoZGBxA<F>>G<rznaWRZ|zOZB{XHICmK=O@A7L=9T4Wmb!It7@~wJz3(d
Y5_tD?4gxaKAn70?EE(c2(rmV<Ru^*7cHxr>0ueYMV}sqm5EmI-Im#V99z!IRa!k8m~nNSm$A~-KZN)*Q9#@)hC~sC-|c(_JDtI_>@~8)HB!TYkLRlz3zf
0Me!td3`{dgFcK}Y024+oFwhScVI`h7QJ~yKf4l#JDXz=<WshY)4DFNElyN#F9;`thu(p!*2yTv<HLRnpIsJap1@IQff3?hf#_5_k>9(0DZPPlN;qLNWh%
1rYBpC!<iWj$8F4<C-^3h1MWRSD2EL|jB$r%|Kjo^|aZ^ZNWXOitQ!CxOGTCJVz>wY4hMUWV$k_Q2E8`WxY?NtdcPVEq;S=3Mh&?@u0Hv`N?>(D!qY>{AW
W%a5*=LoRdK=7lE!77;WT%Uzj=3;LmrqIM5R1UGh;4BUS=<`A!uy~@BAi!UpW;1CtiENZ?yuO^bj%u^w$x?2(*;QXq}T`}~0^L7b{e5j15*Y%HM6`HNd*Z
Sz;K3;vVGUVfuRT|_?(>@~O0&2iHd1<XP<$PQg-t_j(go#6GTN+|jZ?T1Lw)fDr&+x>nVF_HtQN};u0gbo$Z|AU$R9!txPAxYY&_#Kqq~#i|ph+bl%AQ(1
Z6gqtJb#I&3hH7;e)L1wYJcjqYliV^eiEbCmF><Q8NBO^B!VHb%n6(7!Q`8qyUtzBWCX`Qb>k2Gzm`|m*iYMG989e2>P8t<XloJd`w>RS$P0YH+|f+E83u
R;byI7Ggp0|L0Kw#5b1Pm|=T26B+&Y3-DM>Htexihxx!R*ZO|AY{YG<AgxFQGcHGf`NEm8ojWUK7?Ai_&N)}cGg9LdacHvChG2Ndv4UKo8lLd;B~G}S&tp
Lh)jtZS-Clt*523FZXFE_Yka&@6c@>muKkFD)QDZF~;#_L}DuAW(W4cJ~gbd(n81&<WTI8&&mj+KNDocAKGl;fSaWB6n?Jwwx@0qjc$qdnszB`}wb1M>eK
`j;0UuJ|Zk>jnO~&CQiEUF&a~32{I8csil!ker4q%X+?A$_Nc2yYG*4e1H~+Qh!a-fV>sApsgS`1VV*7m^vVjMlnOK_jwLRf@~zQw&LXd~wwz_XN>jdwLf
ZGRDBQt~ZGpxjE$F^K=XUwXV9mR0eg`K?3#EFnx|vkLs^&HZEmh7oO$hQgUEsVEQ7Z7oqUP96;UE6P=>_gA!YTrlJF{)Q&B<Le9}XJczW^dyPoTYcWWd$k
U2n1D8W}EILc)+@koPPbJpjS$FocsS7o5+cKh^jLoure0{xzwu)dvsdsuOqOAhF4)3Tk<|@f&$taUJ2<<A3-;TZf<~<`;v=(%OTL_e3#12qV;D$$z|fvT}
z+dOyRCA40fUEzc?-o^)Qp<LeS#jAW)ZN^qHe01xce2NFLlAY?GZ-{#K@)V}JJ?Tzn}Qm<gUGA0er0xo5Kd%rdoy%UqRZO<7S_H<o-IL5C58Ksjsv^$USi
6kP+k0(hjXd^4pM$G_=ZZ)jb_5C3t7W0ITjrEZqhyO{%taK<m_)-E!E~nWX0tjN9%%$sKqk&c_(Z~s8=p@*nA?mHU@yXS_*@V^PfcBhOEG7{XB>8A_=pUV
-pwKWWa8uke5AHPWB1&VRfSXQa<G;&gI9?|W=amFLSs^i6I6F+D<TIgsw<}Ea4{BIloQ=v5wdT>Q9zZIKH;LbT)k4)CFSTS$nW)I`P(f)+J{hVwV+3f3JG
<H2e;-2jt<!ne2ZN4Kr9vdj3>s+Sc_gy;a6t(B{Uq*lf0!HDDj6s3m$z(iE_uC)PJP~3+xnjf8uAGa9VY!L5sSpbrZXLRM7tz)3Hh=pRO<Do`f)tXf9k(^
tmHO(aTeC(4zDfmC|;+Iqn<SAWkA@*SwUzpm9YH)I4Ob&JE?+oCa`I`Medvx@;wGgLZPqlkdt4VtB;nF8~^v)I~5YZQ$^YJ(r4Qz_QNU7hwUQFW(|y7syH
diUIE3q**b?Oy7e^usqavmQ$64g_h|hMRYo?W0P?H_!UCWRe?)X<Jz}1A4?mZG_^OIBU`eYU^tAWvbG^!b(i3Ktrxa5!#dhQ_wJ`v8!ah*dQ=Zejx2Rth7
>+HV7HuyxYNeniY_n%=0bYkeX%X||*M$Ok>8zJ(Rc=gs^3XEJU>>rULJ8BMpUoWd+PL)2mHL;CqL#BNy2M)GPtTwULV~$ckIoNSVOr!+SU91M9kl^xLW(D
q_#9CKXKBhecvM?mum-OO_@G@~nuZdGsYuR|wvx}k?<qc&1#a5ttl>gKP2GmPiqx7(!d{WSOsr6&u3td%%GR_OaAu0UrCK_fYW5r2e(I|!$4phFI>LayQJ
ZfX%V3m{;ofi;LpI-h*Lr_zqR?c*^O-$!N(E!_TZctgY5Ppvz)Y7-8}vbD=ZJ?j9`+}W^f`z-Ow+f$5Fs8MNdHA=9C7w54&{O%p-BCxC4Xe0x~}q>8@%p*
j?@2pBCWi=Z$J(pS|U6|xRtkBrEK-(_4qO_JAe+Y(-6P|-Ty8%mz&D%{Qa!~6S6)R{fTLH!<~A>kNpW*)D@<C4&7Je*odD$%FvsewmdsEabkG=_BBl4HPa
(MrsfpC8-=#Tl{24F|6yPu=Dn#(WHzE$&@?KTwY%Bu)i^0sk1r@s4H(Ia0d6IsLohdhWVi*7IqAO#$Z=9+XdOMeKN*r~tr)30dB!v!lvVVgTd2To8rw=+7
2|q6?-F6KW}l0v<26UsrTdxHG$qD?&X)mheK+jw_*vsZQlW3YNN!kQ%6%3V@sc`BtO&}a%LH`Ul%7DwE6a}=3b6<S@$l3g;}-jeq6@SG$3xWvI9N%Ub-j?
PVHuSllK9ft6@Zy`ADu03G&}F(5ZWP#0l3nEK6-AHv|!{LgQBDylxZzc%?$!vjvzvZL`GGNjqe}x!R?e<_~JrT=pROk6bCx|S=Q7Gv=`mxgO0dRrLCEzod
Q)5tu**`J2u(-pNu)62Us2w5&UGBzVIO?!s`aVEsv?!%K#NDQ7*00Ql{+5l4w^XxZ9_-A|I?lQ|E_OWl>8U$RrNR?0V)%)Tw3x{Q8`i=}9#L3fXaRDY}W3
=%6r;A21@+NBQJj;+mWh#mPXX4r}BI+X-|EpuzQw%fs%*jF4fc5Bva)osJNh_R3Qtn~8p&0KQYV6e-Ic|Mno>_pt){H8u@tB>+<B8R-u0jMZV~s;D-xef|
R-e8r(rOI+_Om+p&Ob%?$yAr+PhB_4UVkkx7(Tx2d{wBB2@aU{4xKOBJ1#c^#TFPs|b|BZdprns3<YhGx4uHGhYI(*VJbcY1Z^MYAm@j**-a93dWjR=<<+
jf7&$|;$>2(l}V1Edi~SfDI7-+)X?=JT(e3YQ-sZfghoyDsg*^#0m^YY#4P4$q5Aa0~f6r|=@?zSNynrh=KEy`U&e`koP({tD51`&vfLpJeFNB#^!F3Wu`
y7Ju`IWLC&gw^G7*?s~nR`xGEZ<|7eH1s(6Th5~Pk>RTJBX|f#J+mv~f*a8Cax*GfLB*kSp+!}SPJp~70Ok_>0Qm{A$W9UHyL`muaYd!>Jp33!Phha9(A%
v=R?9`6qFp%;zo^ZKtf6PUi=1#vm0BV$pPwLn?li3z0l7Vq6k;}X+{HF8?T$^=BXtcJ(Z=U{H4?cs46BjBn(*@$fstfC7-|!Lc#syhs2slHnqk@d8HfeDv
wg^Fo71W`IoF%Ek&n=Jg3_%BB0`6#yituzzS_}w->7PXlRg)=$L<YG<3^VU&-ZJ%CZY9k!Qs&bQTd|5nO+TpN0L-}|6ctp?!zEL`^ncXt(d~YGquL_sruZ
~|&$YN2MiT`oTTC#OA`yfos@fWq<(B<hNCI%J_8r%^!-q|N8`X3_;*y~mP|1<QsCU9@Bbt$~dYam1@s`7XGo@etP^yy%t8qa0IjqZa%QcPCcNuysPwJ-@L
Nq;L@A5Hy+I=U}Z)`7<hoe1A5uCRd?_zFdrCgY`vl1Z{pl%9LhAL=v<7b>`L*|djco@Zsk$`em7#rDbx(L{+*!tr(gPP*Np)oKW8@B#U3-N~mIQ77;o<C0
-GMXASYgSogPaikQ+HQ4KY`4)M(fO}j;`}ajpr#my%6^8@=1v`4uj=amTjpobaBF%@0Z8VGnxb?U1aX*zv#kWGY`vybM@zO{S#>YkUO><`ZK--Zs#E(8!^
eb*fhjbQAUi$i(RH^IpFdV7v&u#yGtPF+Nxi1)3yY);7Uf5|+d;Th5%0jtzxrKN743BdN2i0xDs8>T+sn(R&^bR=)<eA40=r6R4|#|F^LiR-r_ALe-c+L@
v?{(QrO8t~*V$4pg7)ro<N{CKLJb_Rj$s1?gwRJHmeNb}B2~(W-UU{K1ut;}?sv=T&a{>5VbaF`mWf&@BB1d55ywdwF?RsQA}WTPQFeG(DDdKglV>s5^(0
+@jZ9?E{*1jzSMM}gG)~J?>ZS}+O1XlzR6T~T$NHQD2A%@5{1uA%s=CvQq!CVLkkV0wG8TMTOnw?VFw}tJmTWY&F8#4g8rsN9ET&BB?LB;tvYW#m1AbA19
?oe)vv{(MBV;2bJ0F@kUm5^n+B^QGdftm{$`KBo;_S6y+pqS&DvJcJ*4Z(?BVs8Dk(zUyXn6vWawOiGP%DF33ILQz|0yqTq#U`T4NbG*(IjJbeBrg(Bz(h
Fvbdq~l~5WGj{iH?motm2sK;P?&>%oOo1B75SPPnUbIUYUCZ?fV$q*=3MRxNI3bWgX#c6`g+}dvzaj8VZD$B(krOJllbNZpZP6zxuEq;}M6u7kbwhG4o0i
GzMwo0nyDI`AiG-t+zEJbnxTNQP#T!CNR482^Q+<F=FEQxrd)EUy&IC}2X4W4>LxcmxA*lOBPTl2!xq~gfW00@iP8C;+7f5m!TRItDShl~_dGG{AwcP5o>
r^g7`AztaSNyxa-;sXrjJY9+O<bbu(^D5Y_7SnxNMnzII2iY(X9_d|;exQNO2T_lYz6ZH;zxLM4tiMPG3spCeSsmSa!QME*gsVD1Jw}o*g<NDF3&Xa)g=A
N;Y(PBe)uWbt(+$NNpNGE)JV6N89@|Ecsn3F7S~rfo2A+_<!hr}35EFRogZjgI@4jb>CWQ;YtU?E=nHfM17vj&1$)e^afzHrBuJ0!OoygWd;?$}APwto?f
|BLd6wI)eC&loW!~8e&a@&K$z?B>kFAwF1+0WCefnLgDIZxHI;ftwvpyZ)}iktd!OS9)Jj%7QXG`!@l7D28N9KNn3(+e$y2o}o5esm^m(d=P^`#O_A_4p*
-xi6q`>IqK4Bv{T{dfYSyNtVhVR`GcYeKJ^{GO=pqR@BXBO-@T4q}PIb6LV9U7_?^6cMaJjL3{8tdB#Cn7)n;8g}@}K^^I3DdWb@-SGTnHxn#4qZfHCKk_
gMLQ<yX$7lGBcD4zG;C^9@csN$+oMxCWTLhG!TiS=*2m$(S>r^nXG(ECc1P_n;flnr5%;lCwHA4nPtklLD0B?otrXh|rcc1LGz&#<#9nyQSlSuS687|H~r
w^wB@VEGr*+t|>*3{Fo9!%KND1^!4WBTocLhyNnU*IWgWe2IMDBjX{NW3Z0>Pi)s!#Nw7bjDp)eD#*q5e+XypocBRs9uFsL23xSN1(DFp3=ge;FfB6B)>s
BCOW)oV`aELe+NMG0Et|0E#r-pp*8@HN6Y8s`@NVt|O9^m#_K<LH!YVAQ_py8bT38B=2y@KGab5hq%ViM*XgYw^$kl&d2e^5LfW^93u8lgD2UPwG<0IeVg
-1_*d4U=9pXax<fHu-`*tn(&ZGOzTYuM?;2gx}ymvbK}fVccc5jh*ju<wSza4VyhR^sE*31?zwO{z*^x?Wam`uHPW>M_J1S%LHX``oRn-3Oun9q(wPN-oH
1zo6feR{s?yg3PU$1zk6DFeU~X7bvBrH@WUbILs!Hu)MnhU}`HZE-+@!B>|Oaxb-Hg?SKaPz~6EJ@s}B8Z0>bcyqfOesN+8-ZTe7#`#Ayf%#R(jX8sV7v1
ekd>`tUTFSNO-GR?+(Bf26wSZQ^JcAEcI%V%?|SgCvASdvu`ZhW0XSxw4$d+%_VVAwHZ!I6lZJbsH_$GAqh!FTV4sEYV9pzGF%zfx_81zVmqk?!krp$}dP
i2Y%+!Hz!?&TV}E7tVhS24Qm@8QSL_Uj-{!wFXtyeaeuZb*}Obmv~@oetG0uWlZ!W4J+>1W;c6b;jWHLwdapNL=bBM4V;ux+k7*UfG}XNf>h(U`wD*?V-z
7QU;Zh~NbPD`VCY_MLC6CyyL&X7P;iH0MPvmV+0BD>L&1?5Vb=+G8+Y|N>c5yiAgWSh1SzC1Pjaj_3T&;4I?;_Qk+Te=)g9Fq+R3nds_4^e%&Jb!A05-wd
?dAx%~3P;hON=$ro^Ng;1_YTfyndd6xk(tBmXjO6-3ul>vTn3q~(k2;M|@Og=qC@nPdX_>IY;$#%XcgH6)SfsD(YGr7LO95n~<Hje<Y7M43@&ITw2-R4ay
k(eRS360wpYfP5^9bO3?vBVcYKXtj&!Jq$pVJ1lC?3!D??bM_kL`U*B6G=iF?dFvUWAECL&gM#ihD`wCu8Qipxqv6O_{mMNJmWN<Sk8={zfJ20uRt%q#qZ
jV2<*OWRFLMjzU$tvy2eOs(se;$^OtbMaB?kab<+-r#q5VE_bMV8xrQ|vse8${lYz8~fIJk9iXYiez6wpBfY(ZD@E36+%0~R?F-qCtBgJNh&++$XnXX#2N
qld>fQwhB=6VuRgvh8Zv=}K8-mtyz-aj?ec{%v3-p>yWt80I7<XEzQ6_fTM{v@9ckuy$?P9)QG^g0j0Y&aA1Zk>A27EWRy7NRQ>A3)-lbH#MFmUGDbVYIQ
A;f>dBK$-1iWOz1Ok8*R!?X0c6m>C~TMr8a|I&L>+tm~cGS=SWr6q?9@psnb_o<&$rf6|Qu52iJ&gJ(N<ALekywLPpRVJ%(_+_ydQ>!1xErNZ}khvXXa2E
)u^!6F@6pNrjBGB@7_U;K6p~@KoX^ZjG@(re2}5N>{I;<Gx#Rq6T|-f9V@Wj^x>kV~cbU)FS+m->RV*p$g$<sT&YI6RhPM!!sdRa43}}sq2sG(s*Rz)}6N
VuCGw1ZL5}rm}5}$rbIA-jZfj)h68vf<81(I&|lEWWNio7YtDw?!?Q91>%a~XsHArz&s{n|8D$vm`ek#&Cqo42fQv;#`I8O(Y%c5FHXqMP(5?UG;IvMwFT
_r%+`(uOqzaq}j;Fcw`F@NneQTzzNXOE3f5iax$KyrGvch?oW+4B|ZQ7T1v`1pn?>x4Gud*z%+s{QpzuUYweu}VRdDUFE7;-WPsP*qoy<ppgG=ghlSOG6o
X+vvHC>Gv94O?F)S9*ihCBnpcZukWBHa&2wdth5<mnv%qv-Q~Q{>7>*mL^KrK#v8rZFJ^}^XdNu-m;<rCG$ua%4ao#xfi3Q34z084ai-bG7$&!`gQ9#-`c
G|`f<%o(%^(wDBdTZSbVKKXK44=9G0s8WCH-gk&cuP5-D3w+2YvZbGl5G++40;?J6z2%I1Tv*T`zV9An-4GI9;Gg07a_f%g6?4iLM-hay0y+LP){TtNH++
dPH%cQP&0&v?xmAEL%#2kk-Wihdqs@69kND2e5Eo<4sMt3d}cPG#4#$c(-#YhXbVmeF<F<<hwTdmvgW&_V^v>}r1(>_~u#!x;cHkav!101vf2XjoeJK^7O
T9F<{@d;<=jmvy{&r?uNUfU-U|oCQ*?ow0?piSPzsuYixB;Xl6qL^IQ43r~$kzedZm-t_&`qUt0!U5{N4%wtp0V70K+st;V>*M1H&)|z*X@n)}@d8etQ>3
p1V{!q*r4?WPN<mZW=Y(T0>ObR<2GU^K`E*c_^Z`d=uCE}DjfVzUMvz##+ZwA)pB)f5KWM<tJv>S;^pU^%R9W2k@3t}=PcxLfOhxr(z9qSngPsuT$M~MV>
EbPkclu=|xSM(PX5ovjGg4WN19<hx3zT(x~sTXF7O9U_F{+T$&)7cNwl~ul&n$*OizfJ<>drF)ITS;w4R;$--K<Vqz)gzM0Iz_z}BUulr=vaWzUdF{7zAY
2c(RsL{yIfA5K<pUV8E$!JFGiy?=lQGmi<uifF}(iOw%Qd)O(O=Pe8gL&&&ow}LO%j%{W*Vd>-Oi==!Mv$bw#5yNms4XE;)-Qw?JVRtA@>p0sKoNkO?17W
$=_RU4+X2fZBuPBf<2fhph@_itE>Gh><^~m#o}0|D5QkHYO6t|0!I8!ds^+CHJy{H8Pz}rr+fL*3`!eLw&@h#G~#qGWk(0ZazM_757oxOm^HGha_22>w!4
{%YH7Mek?yo97-AyP~aGAL|bhrpB`<>5F}xN!QP})Y@P!5EGR^9#5ypTy^|=j0?V(0&KYkBY<2LFwPqUzB&4wluw%Nn?C-&E@oTIw2r_EFV1%gdR_q2q50
PAAoK8HbUr2}M=lvK7;4XYSEA}DPd>n^5KOOl1xMU}kA!@<UnQ<g;GFxdE!68Ia9VG`*w+W@Ue6xqgj?l0tb8?m?H+nkIp0YE>RUuJ7hi)(3Yu{1ZKuNQD
ymQI3GL`O$|ABylk;Av8rHbfs(p$$XCEG}glpZoaVcl9{@QA?Rw-A?QFfzns`i!q$<U75SxKF|HVhW0!6z|qflo(ZH^5OldmLH(kc~>^ucMQ|rhA$&#l7c
j(MAuXAm@-v_WgzS$``cOMZ-eVNtkC`q4+8j{#$1WKr_5|_Iba}fyh&}@Ft=FtJhE;l{Ej+Yh>L-9g@9p&Zy6#q_XTN{v>Gr^$9z)K>qlpjYS)Xw=DRa>e
1f-0Ul8RpJJZ_z#Y}*~g}26^#;3ORu)Fi@m;nm1K$3-enY>7^RMwYW%Pb+_>HrZqbnzcsLr2B`%IFwCS*j=d{xmq+{*uJAp6JNe!LsT=ae6s&uqgDTThOl
te&A$J&LzIuOlwZ&a{rSsgcuT{Y*>TYx3JhI{HtgVj}L$qZL#(}CMy`7A`GZ#TAWc(<QEJt9xN96CWRAeX#}K4-k88yvi+i*HqrJu1=<GF!l+@-r3gyku@
tQ#Jb|+w$b=AytqEQ;P-H<e5j^OHCDX%iLHdWBWe$<>;Yz@Iu1C^cMnYRzyDb>nmY^gRnh$LUf96|I0X{+CsGhRzM8a6{N{V_ZwI;_$y4LwP2xEEWfGCgV
KiyE)d{H{|S|rtDHAF5^d<W-RW518_k4Bd!W%u*$r5b7%L;Hvx92bTn%;GMYyyBN-!}GY{V~H>H!BqTht8=>m0SE7(bK%SVx1rodqiY7jYvsXe4SsH|>L$
G%n4S~5TcvS5>iRRg<hSsOFPf}ItltS7e<b5Hf|OA<n5TGkz8P0TGgUzW%lY37Wz27-E1bcR@suyU<Ek;so&8*0ovMLwP%Evv;EG4Kb4w@zD#??E$AYJ36
0a9#&<W*-zf6eX8~rkNXes`R9sfO0qY7_@K-Uvi=<he4iU8GGYLK@jShC5tm-qRztX@lbkO^<6>xtlYmyW^Nk0uyZ*TV{^$h5Ea<P0_wKeW3K)!Y(<FhxL
yX6Q=ELB%Ea#5{^T=UMmtRwUVZ?WDE7r&$-cAG(V{R`7JmQoa2Yv0Rh-wxy<Fz5l8N48=9r`PAcD8E0c-EW<I>7;0cKnk0?;unrK#?X<1-5cJy#)K6hDlX
TZ=s*CVIv`%s$ylle}3JML4mMn`m4dpne!1Awx5()3^8Juz!IocMAEktG+AW}3Qz>#~O85r%;w1&zX<>_#>_MQz*y%(KfGP9|K#oJV6PhoztKgZe^<iVy*
_Z*`FcouPBr#VDj%dXi7L5_z<T@=2IN+sit<p~JFIL|9*@Tz*pLSi?ZGs6G2Y6^r$*IgSCj8)BG3uxi%QA_}ky)^(T#IBR4$XkgwxUl%=105CMQLzfJ2BH
CHQzEhfL+2iUa{=4YqU3R3Sefxb+iHOUx0qW`l#*mv#|;QTedGo4)}4DT%^tatYq}Wf6&I1$7!Z<U&_@tes^xY`A!$mSb|a;whV4Ffs_YVZgVR0ouoXA9k
piY6_iy)*BBD1ICsOQia=5{0$d6F29*l<YG|-@?!0!uGqogcG><S(gky^${J%jtYhw~n?KCNx}7u-K;8wxJSY;n`GWHh)7h(qy|sdtMzmu_ED97sbO6fVJ
4N=PYAmWh><ydcBgf5X7fQ;}tOWnfD5)Nz`|;*sk$Ey#iNfqkoO7`~I1*&R=>ahcJ{<1?!9x_K3Xf{P=H9QI__yYx^lA^6EnjbWg01|{ch+OzynpI|{AKv
Rn&-nPAgNx1{V#8x&t4}jA?wMB{2a$lWs!X(e~bwEXg(5bhno+a@@kuSB5ZTm&l97)d)=}{6n(#RxQ!e685>4EHQUp{s}|E$$VjVSK%bKXkFc_`vJ3FI&2
?k8^7yl-$og=C)%jc;T`zf;}&oZ6WxmDGkv|HVT3fIl*#RFr0vt_UvtcSOib`TWr58~bil;+OT;CRpOA4oH;S@u^Kka(9PRs>(cLs}6VB)1t}W#kcoeMhd
5uX8CBeLsAw?6DNB<V_k(70TGb|6%A($#fYB!H75LdZ~FBsREU@fF2rML-wTZXLWjam9pz|)@s<BzJ?fMdf%L=2#>OXmf^a&(vk>!_(5@9)^`-<;b%mka-
Y9o(sNdc;;B80WUIwiJK2s;F-StUDOX%wrvnfpEY+kSDCS&$uu5D&j<DAtD%bDZFREVB$9{e&B0}V3k@^Raa{(2iiO|6-hBYt8hVJEk7oX>E*v$}x7pA1t
Hq&n)WI&tx_JZ}YG7Id~P6#q<zz6#hyf4gs;>8_p(Xnpuhxx6_ABNyD6QPkKIyC8iz36K}QSyk)LLis=QTU=)qv&ylGbVQP?w7z&c$_;<H3Y*Bp5<ON}gw
r}=z9&3MBWs3E`FIAOD}X4gX>dBn^<uiC+1V4E5XmKoBp>56(L;G_RP<855&lzR{@(BwU|Y>3zjo|+hoqfewpA(VO<MsMG_E_Tx*z1~jqSvlJNk=4cMVQ-
4IOjh808HDyCW?$Ru9xD*!A(=j~<i_dwV~hLrzxE!9fOa@?~<P1W0gLGHa49gXn0tW)Sq8JAN!c)?tt_9dSpl^h!Ey?HLeFeb};ysm)|~!_?zJbGkHW)Fy
0SGLthpkEJw*-~IcX16BQ&*!v?vET%c-;_BC%ngUIpf(D4IKrc5dinrX(1E6+zIIotHZAAbxV&l(imJ!Uq+Bn0ZqH_kS8{dxaUDWixGs5Eh($&de=+vhr=
3`i=csg-M*>?C?iRHTV8;4iI0`@h@gbQHUT%~wMcAWD;92O1a-{hCxBH-n=N1(4SvD0xgVWL(8&)f))<Ic|+k7T20$h|k@IgU+xY&s`Fx1RPTZF)y{{o3^
-At3es9JtMKeaI#BlU$;;dF)19Khq3UdyeVKtgJjWf^w1Z@%CEPYWb(NL}!bL@bXvTVG2u&gdi8dQc}{E9S#~~3;|PD0T3W@l&eG(->wL+i2gwe0{dnGYs
v)mb|H&<2laWm6pdZE?~`*O{Anv2kWP&V%IJ52-#(MD6e{tzE`@x#2d|FS0smVIj>7YQhX4vem&n`HE6t>v)**N(Z6)k1?p7@Uz5KzwIQ87IZRDG57$S8N
BqzmWlxpkJvdZSbf3Bf!pHw_AC4idG3Wuo%Zd+m$l>TGl2EU0L@@Y<hJ$(R7zPraYQzb98z#POuzG^Tu4H`TK`@431y=1X#qtO7L6%|WJIQl_EtZvA5jHn
2U*#Xv#U!_d4SSiAKAFKUGc)Jw#HH$b@E)0Z?BvH=Z9;?>8MGLw*(1cl5?mA_Ik?qept?6>N0y2k)5Fq@urjAW6fwKFRZ-7%W+C|^u)TzL<&!cB>4B078E
SZ{}10r`XC{K(g1#Qf4U|$DgcSf)4d>tUJ>YuVW9K8PA+8CV6e?Kw^*lvd!3I6miTBqf9WTiWDqHBa^ECgT)7M>1{1F#IQO7kbyMI}cD9uyRC)|f`&1EIH
2bkq6!1`GxwExF)}Es!mR!cBbkziJ6mjg?neI%<O~Gtxt6wf9&lWWISGs`(f{%vqRd{0s%2DO#SPL8-$!u;!GQl$jh#jw$mu5fY%0-_t~;bG!%u!Pu(m2?
yd#brKWGWEO#|ceG^dN7?Y%(ua5ppGn?qVR~vFdL|#Zmvg8V2P{>*pw$8nF0Ub0+?esprG<PX>Xc~mhAU*5DT&4GCw1Et1?t|3C!8EbD-W|`WS{sS*l8Zb
wer!htD_xr$04;^ap$E-){?5x8?|f=HoYNGsr2a8g!67Bm%HtEf(NC`%NxJf#Eko!DG2HsABHa{dj;yYPB<-(SVWR=GAx0W-zWA!noA0mYdT#|e|x?_144
d$h23A5*M$t8)Ii0VxE3e{k@Zow$J%G9aFFchnD;t&UF65bVrTB^fuE&mVJ7itvkVu=3|>`*U~68_ZnDGo>(YV*kH@{yIlu@~3Izu2R6}v$;t!Na<^at`p
CrQ@B^Ls~Yn#cc$JEBt3D^WLZUof|jx=GH{6m@R0r47O875pF&!*-bmWPMUFTTm1{|&7Gj3FM(GQu_#bOW;;pIJl<I-WOafp%nhfGNraOV{&=<=zM?K<wC
V94oJ`f<osa3R_ZT&F4A%b`})oBVPAPcE$xt=`Ile1#Eh75v7T?(hKGG3FhOEHvg+$5r*=8uV%B!7^H+E{PVOt*XJ0}zE&L_e0r*?CVYJrw;hPk5UGJ&jV
<ctx~dcb=u3uK44s;!?zo4=I2DhY2l0EJVjcaCi7CKo;3<W_9Lvfdg4etd%~wZLUb~)Rca?W-<`^+gh*flo{<7@Sd-n;Bk|=OX|D}Xe4x~)GR0$mYY|xk^
vv%(7c6j?+`WiA2$?i#3BTZVzeNB<-eO<?5x4<d{qNxM#lw8tx<%8c_2m$8guVO84a&N*%KW85<5c0N=aBce`zO-UP70N6{>K*>{?ro{+fbjM(RWCco<;!
15ENb(BYRg_qRpAY)L8E<U^s&v%`;tO_x}TA(MM-N~Ux<LcDGao3B^n!1gc@{Q<p|tHEqd#isBTu3_laSzS;5kq?06^fJR%g5fX?U5HYw9%TZnsdXo?l5h
3SH!4B=JQUYg)`&?vTm>zhq@0Z(nyA2pd6tVnSass0AF(T2rEKWrPrS1;hidEc{7%#Vs)mmH}m^yK7n>iad&+&7=kwsn6F)1Cu93cfM(zRSgXAVKmq6&^u
KSbL)Hg_4lPX3|Vt6UznbL1c|rJ1~3^XB)`<QyKN*9amLU)BR_^rXbUcCJmMe$C9pHuNj`Q4pgE}=Z?!y0;-7)3+X;F4Z>S{sKLEoGMgEVRnML=WLB_b;V
OY>BGbNoL8ow=Q!XNcJY4_KE3$^HTqiMkgotC}pBl$$*cq(dGz>lz=h8)rrIH9nn}_&JF*uDL$Upp7ce39;sjoh0=r{)ICF{=abr+ZuQhE~qWc$^v$I}vR
ixkn-2+yYGCr{ID(n9Hv$a*HkpsnZ&AzP0wyzc-&ewUNR%58`wrEL#mUq|kJ_DY1IoC`1Sd(KoPY#+6D^hLtl;BLK6^#4#4D7nnETGl0LdG-&o$Q*#jU!G
)z>Kc>&tdAu4Pjk;sM6o>edJo7*hL8R5xeR{dF83JYs*9!&WKA~8qpBWdII)^#YL<nSL8uqt!=k<)(vh9cs7{Ph`CYM}o8I=r#fS+4f37|68lexnkl@YGT
8!8{!(1u@2=3u|&H7%E(k|kr6gg3Rz0-j>1-?)?Ykz(#T_`Px<ig2e@KG`6yCZe#FYd5m(R;9XAX8x1A|y8i8}2=s$v}+1w!*W&^6dx-_-!SuNgqbya1;k
dJ#nM(LhSd}JGV-(g87=zFbzfz<BT#<61xYBN`euVA2&{^Yg`Ai0wzDS`9GiuQ1f@=L$w0Z&`ug~flmPnYs8xGvEGNu%oNgw28~YctI+$|#Cf)CRyB<#OR
j_s>W~^h;b^ckrST+`9GMFav$bUs&*xzx9^+Ew_1}Qz%hJi0#ndYIxpo+Lvpv7s_S{*{j&w#vDpW>;RwQQMe4u0<B(J@ayb-5H-;4UZuGL;So>W(bFbXgW
p~^$Gs+M1+3^4>S_0mZ6TVD;#-DOT;#i4>bGSa0=;eiDM&n&F4#{h(8K~C}cia9hl0WznKfD$Az&O#F*IO$~y%HK}{L9_yW3vs|%K_6<Hu_&CZ?M#gh8D(
Uh@U9k)(S1`t9whho;3jQf&S2szHg$-nxQW(!?TF5!#qwrAWEZ}@pTOB^jeryQ@}tS#pZ^exCQhJc;l+Hgujd2E`1M$sXuNMntgIcI?6q-LOl4AT<cVhMp
MQn-82xMa&_AA9_S?#CBk296XZgXHdSg9msI(W8J6)ZHtp0=yoO-eDlAIbIU@~0B{c~`5meP6S>Z73o=?V&#V=@g;cSXC44tI~{CFEL6^oIUMfk%+|hFPa
hRx?!h=MO2<6}l*Hxh})m@37k}#JkS6!RNXmqus(ujqV3HdXacmQlR*693XKtP9=Dgc2TfgAfX$WMe|4LjHcZq=8&{@)|{Cp#0q3d<aydJ*$I+J$r^90sf
{nPOKf(py1sm83<yN)ezm7laYS$9Y2RxIT^IazW`W;J*yN_Nz#Ps7|BW}pTx0a6KVD$VBiJ?UIumrB!{4_6-bSY(nYXGr96i#T4eTJ7B{(rpKbmr#TlfbZ
a*{VacOx2B(#~dv*^C~R{0b&^rQB_?j52FZ73E-19=C-E7>ep+w`d<iWl`H{6b}rTf!z(}p5)6=*Z1R8hoXN&Gh*Z-LhAjItBsp!F$2tV`OmU|<4Y)`sND
)WO{mr5W+?&0g}au)f09lOVi<kf0kXc#oIV|v#>Rp^M`CvNac(K)aJxyGa0Ctbsu4GUvpb>+BGgvarT?!k$+B1w<1f#($UT8ST7aY48FxQ=zZBv*b-Yp}$
&Kt^X^V=N&%8|Lw2abICwKX|p_t?DPEm_9+&ePFJA4F_b_LxOSPEn<(lo|z`tVw-W_Tuf4x#_DwZvKCAkiV}cHPJg^qKo75(K1uY`Nxz#7DNxv+qMcKA0r
hwn#G`xtaW08x<7xtH7FdrjZ@va9)n?<yzI#wyIO%!2Bs>np#Rcf|80)QEegiL|<-KI*@BqO}uMtXy-M4G3^(^CV;1qO4yPxun`CCn>q3QdpY@S9B0kP4y
EDGT$(t9{Y5RRt{E`Ji4i)$CoEOAC`WeTvk~}GlkZp5_uJMU;dC!@gR`)y)x8t)=GT^aQxG0U0%~snC2y4*INSM><Z68m8#V_^J6L)O?G;_ipl7kQfebp+
6Mus=^28nqBsaD2wLQqIbA`u8z<lUn6}Zp+9u-%RzW;xAw5Kp?fD;F+M+;Ji&U7M<k88Ds&MbT>i$zPh5U<!oO-hAi6arv&RI1r8rOs~W__gM>1`=*;aKi
r;KqqES)*Xg=zMnM)E+tx(;*lK-0V-9xeql01B;ny~zV-fc*DR4!cu327eeQ@CV?=7xS$@NI^gShzD8tcP*I^$u(hI<27C`OOo-RZQ>F|u**vDm_9zr!=t
)8Ek2^6T3O_Mo9z9fjIL6?LGP4QTJUZAg`M*F&!cgp|dICX*Qm=K&2_-kuqIZVEM{8Bkr?940#rCqxH23NvAinTClN&KMN>86?@*w4R^^OO+6oaZx8K)Aa
qmyEcaJPtzLFM`=JTX(B2g+Bc8px|2;1)0IC7`qS2kXQ426L4mh2@3PwzsN_fU+5{Z1JOfMw0G$b1F?y=0tOxe$1ua&tdGBcm*5ymM4y+PFOhkRbu~l?#)
~Gyeh`18p!u4QZDIO2QGBWiLgDvjIeNRiwpm*FRYb$6(N7}wK4-_6CT&8<4X9h}fph6@z|4ebDe~6I0{`$FPI(G&Fg}s}lXes6chd%a%q&HBVapF68q;Y3
_+BKqcCGWaIodYP(AoCx1qi~r(cUw^96x7`1S{17^h=VU)l0VQM(wJbJrr*+A*IgUU0&7&DxmACo1gRY)gaZ)k_&;xnKXQ!J%w_XdS}{QZ%0mVbWOP}I0<
#4v99ZA-{i$sz(4iPNUlAoBe+cp2#!56zzFO;Ws8V<Stt1gOUnrX=OY%jc`;5xAZZFa&QuI(Yo&$P_4kE;IP=3(J=~T2WRORp-n8&(+YD}L3set89WTdue
+5ROrW3CID1J=oB@nK}nS4R^WPZ2PGzj$MQq5!o6FrGc6<x^Ej%cJz4E9~6KJuzVKFiZ;8QTDGg9bXb+Ty3Z)!@}oi-5`Z^71!|Aj7pq7edEJGlDc#*-6^
XjG9lni?o~fY7jiRx=*pywI^uAmK4v%5+g@&G|Rc^=8Mj@Xj&8^qot?l16yBy6!-@05==cL)6J;6jK#a8ifq78!t9|b)t!cA^);UfCyRg^_WoyL01UvTD}
Liyexcg=rv))xGuP#jZEbVhl#Jek7k{)hvzMG&F(2q^DJuWIq!?C>>f1$YS3=hu)rRVkWb`6qCmh0eNl^)ZBJM6_qO@bTHqNYcudI<>#PV1I##EAaHXS-7
!d>g2CRc4}krmGx*+)Ani!u-hRw!lJe*TdLFoeaKA!&7zi57_d)+6L(t6MkC&9-LSxQ0C%>7W9^Zcf>8p?6XIRe`F~`v6BT_yb=_UEv>n8(Ac}AAQteqm4
<Vio4W;3Js4f=n63OMDo~qU-=%9&{6uorb69vqOXrIlQ|s%MOveXyqgm}g$FC~On+#4DCh$B*=#ak9G(%QtlwyY(d9p}eRb}G!(|U}(@Tm#qkTyoN8FDu=
^awOHX>880zMmUA_Qss&7eb|2yl`R<T$W(ihP8bEeuDa8ffQNu^elN!wZ@QAs=vg`Lp4#zSTL+Bq@Rs##Vd0|B%eL<&ay{EZ%=ESd)tx6Rjq7f<laW9@#F
H+P&^GK{Sl@2Zr{!>fcsJE6mX~LlEP^cy{QooMHN^pK~x=MOOr7nN`uZg*gLhPHq-nQp2VKYx@c>Z^Z);Nd+TVqgf=4mPI2u0=oloE+nR|Ebe0`;^+ZQ0X
se*A}Uff0}v7c`p`206!FlRBE){WsQ|a%dIUAU+u+D(lMvcv_ta@A+*^a^G)9DCvD?v!xQ307S;C6{IJ82krnVuHfxIKjxPg!?Vw*3$6S_Nk!ODY6Ii8;H
%Nb3MPlt<Kv?xb>95mt+6yJ*?X-&4=?Twy*)KDpm2=6Eed=n`da;}l)OvBlL_^VL9m}zO826Hr^#cTN%p6j2}vADb$+v#T#qVMH&rdQn6Lz&YT1*qJEW3V
Q)qYq0U35kBLdMXeOQ+6S=kez&Cx_gr*@&RZzwf=sIS?uSM2?3KeO`1d6N6O%V%J=$wyUU`E*ZKtvlGCpfjsG~!JsKg{VJDl`fK@LMOr%!GUa0^Uk;5hNl
z4;g{&=o`-}R!02fJEioHuJxnhj<hR@$?p(p@v(9S0l;;W*rerrg&6z|y-FF}iPF(@%pM>jqt_vRR>={Z*N#ppilHU^sO<HX2vP0aY#<XnptgZB@W>haJ#
2^|tJz%Hrlx9*(g|7ORnGh{z{7^xD~G8n%$u;*7336pt^`ikky@S-x8@(wjPQ%s}Fso?s{%ssJ!;gXhk$ER5pXO@+u*G)7M52>8lvS$*&HF;S$QShZ6twn
KEzrzM$^oUIvGB`YzLH_|~~rY6bqX+#eft=o`T<K`_T)v^_z*>`MIG{~JKK!QC!kr##Pp=tydwrCK9v_EtFkeM2n%>S=p85ty5?w(JijnSa#hJ&R38{Y1Z
m=K+otGL!H?0>y#YJ#?EsKvTgXY(9_r^)&&2ez{Y0E3WIwu3Fn)a)Jytn;aaKw<_|zE0IdhIN4XDCS{*koG$`V<oXHAUXzK#LEL<k`sfv+A@)JiCB+n+2w
IGP7T8-j*W0qCdP6C*79(97m!?UY^MCDqzZC!UUv<#H)|PS>@Qy=Ncot7s1&%)O-L^njhw#2IXBrCgis?&vwXXClOgfOEL0N|F|KlmM-3ZgVB_<Ml^eXB;
w>b5KNo#uUUUTuP30QN5lF^4Up}F3OW^Xl|C3hvk?dTF=ItNF#e+%R*X~gJrlxiP2R){(^>K=fRU+plO2~s)`X@O1%fcg>hPX*Sj3~i%NaOZGXZY3AK*(y
brT<|_ek&gvlp4ezfJR-~gshX@7kW0{1pd+>EjT|)u%5GMLK|xp?Yc6fuh&RCxK@5;;d%QCUvoGXHG>?zz)5~Byq1+KK3^Z`!{Of4alEc%V$~mbq{v3@(H
!f-^10q3yoakW8d!nK#HPP`%QyA>g)rxu1(;F+hwB-hCCuWM)B9sTO)}ByY}H@IA?mqFKmsSYE4r`-I#8bU;1aMMIh)@+zZnil_;$^cMUQ<-0h5j48hAcP
47Bsv5~_^<3PCJCVeaB)zh7T9d>l4FMNEN&)=gH{>$Vi?K(K{jqx!^I)-ek*OBe(3jr9h)c>_fxn2RtE21|BM-2c=8Jto%pk9kISA&YAJHH7DCN#8<+MXN
Y5tI*{PMB7<tiKM8_e~mQKs<LjF5_24}nzIG2XCXzt;9)7}VG;lTAE3<%Trr_CyxD#t!vj$0mI*|-NIX>m+XpRmVil*=*W_|#85p=Sf@L>4B9ftQx)X2bi
vjb2l9vufZ&pRNbUTV4NVA{Q_A%@_x>pJ!(D<4>E4*mcKCcv>07ytEMx68E0&%_R{`Jk#3%VV)Sfm_Zynlj2z25V{n+Yc0sKhR(TXeqb{b#!Mm8RpSV|SQ
!;J1RD2SXTGwH(4}pD2QKX+dIPzP>|yn>~C7vK+D^UV{?+&DvCX7!KPegB{+I?Mzh=fEv@%w|Sy~1Sq7)=mg%**6ckie0lvb(7}U;8b~;X)<}j98^H2!zx
9g(dtGX3tXYwSQRq%Lj~w6&8!lse<*HC4oRWY5-%iR3)3DllsYsO)(FP=rsDe%+tkA-Klb!=Y)iuT!S+U}PpMR$%-y>I?dqrkwr+6{8V8%cJ32ZgWSTk3)
)T#h+R)C2ZI2I36XyO~Oo-e@mWl~-w3nm@V1Dx*g$w3QCUw&vZs@*#5Ym7so<Db}mXBm+R>SCYsqyfC`?;bV3`>y}Vn7s;ZH55{v!y+AWHZY@NO!N@vcF2
3(-GtQ}ZmsH=4d{R~o%69AH!AS^og;4TL$F)<lCN28SY51)AC=+`O%T$Nm#)A@tB~DFuY~5_z@#F}$y(_nGDMXal`%U^rz2U>NfqBu^GMhN<}7_5srUlJy
5HhKeFU9Z48upH`6}Ctea?I$fv^5Z{u!*zc`?+Y=cH#<yakqLQvQxDzSg=@QuDWLS`gjt#ai!cDl`)FNV6#C#k;E=TJDNjs*KCaC77oSgnQio*mWD%%3Yq
LfTiVZsXppt`f=MgZCd`9SCRS^{Ti5ndJCVoI|jp-Hb<2`Ppxy$)goK~XWz?RXYU*gN7?rq5qKPD?#EKUS0lb9PDN1CaBm6d3l{+X(`pBivl|LS<~y(>M9
RqTKNqzNCpnhhbf^o}r=d?j@c7m#A!@N?l7%24zn@BI0MYTL9z;5jbS7#KxfF%d*2)y*b38n10wL9L!^8*Ohl*p5L#KP#;n)^^fBKTkJYJ|*rX+;O0~fZ5
>9{c235bsx`^*K9qAX}jP^Vy=szJ%N=v94uSX*{NAlhwX-TGUc%tJf#KY$%$75|2Cc+KTKN#T<<PtvVkv|)?Ko_2L8UAtIJMBs~hL|+cbeOCSS9bw@LXCq
0(HP#CFw^<0=Ju>4B2ac*%!$`%<rn7q6WWxdO;Nyva9+VK5$o%X)Gz}U6o3lcW89x5WD4#hH6sDMqbV+;n3wi$?H6pUd-ZOPNUP>$EM?TT@rD9>rtGU}Ng
Gug9m{w5}tDnjlqG?C&y-<!T5@aG)grbx$V&to7D76(Ji?P>PtM)twjDS|58Pr%B6QL`~g;L?or?o`;u5eyL+&wb+aX!yb+$3<VjvH`wJ8AJL2q7}&YQO2
6WT5jk(wO>uy8)6j-qP7#&3o!w3@^2ZKdx(bQ(I#1<@TBjliBWei`xhXf%O^@-$41*B&-tKYOh3gEvp0ih6l-M%Cc^jc#X>Gex$x&cGvi%hVj521M!M?A%
Dr2Iwx7Bu)YNX4kj4fH3rT+0^4I5E%n6L`=3ynk?~=~r@GPqwHGbQN^xNzdsI||-$)QeM*A6f{K6EfMrirv&BBjLhrfUS<9daT<+h9}3XY@GTexE=VuKqC
C*f(e@<}psI2N=HW<){7rSo5@&?JL{%V8&nPoVH?3NqNpt5xscoQ8>yu7?pymbnIDf!<A#&t%0q*TOrq=Qon;_$wan4A17QdZe^@GYfBy2)V*tcwp6YnnD
euB62lOt22#PBYspTtmQ92{sTlz<pPKJPC?jxA3YQOT9Y++Mvg<h>KcCM_GWSpO~O1VOoJGDO;5C7?xp>Hp9#sS16U+5I*C>BWa<(<(SOMQcjbHXl)3vtw
)i<tHFOugp$X@bBxZ5MD5&>Vap17XVF#j$w@aUfDfFK&?DV~iZEru*W8G7X%iduo7fl|cYC9SIjeo6Ysz$`I!VTYwNb3?9qC<tQ(`PnI@ZCe5*H}BD{k*p
I8WK^OXQko1&Eo176D1|TR2bE4EoL02t&mG_m!4bL+(@I#nv<x&Bhm2+V1&N%j!Y;b_9nIf;ne%OE1#&nY^0QZ=)7Rb>$B~BPs)g1Um=-2>7sUf4q3Ywa*
D(L%}v<d*{+jYG!BPY1Z(V!OAKdyx*@rJN11i{6|o`~c;wtIR_Y5yjDG(O3_DL(LTLp(LM995HJFQl3$bLCVfM*B$}A_TV4_zFK#3fTd~;a3hpnQK;9O?j
UD1dtS2hY7n70x&MH~Q&!jXYho)<pnrwzuco`y4vJ+H@QV=*!tFU5KuhA>q?-CNDOiaO(H`!c5(L~7nT>8*xm&|+z-R1D<V`~jW6hPHsWLRHzT$uSV5qBk
O(IgEPLgKK;4Mf$d|G11|sTS>0K^f!JSnd_0U%JTH#4cK9hHLvhCopo3o6gHO_;^qZ==cUjEat6fvsX2V5z~&+O3BO?!<O}B+^A<w3iW=T1p%y%wGgNzBi
_>m!8NHM$f1I=xu<Ly1-Hf)rYVI>k08Gw)Dv-Oke263FVOzP^`CP#i!O6o>e$%1HB-(g{t+`fN@Z)()`TZVdmev`>RKK%^vFQloq>!@3=-?2CF)aE4DFYo
mpjY!w&iK_kdwV((xMC%WDY1wUP|I)Sa936z@G0s7NS|Q;(4&lUMBRNLwMRQGlZbxC$`Sv(MF*djm`bnI1!3M<Oi^D$hvi|PrX*oo&_v#ij~p`b;Ch1e=X
9tD<Q#vU?g&_9b9U?!hv}(g(mx)C_Ps=osL)Jol)&|(e3*SK%Kv?R4w8sKkF}G0ER6I&<2Fa(V61#a0^-l5hQ+<^1_WR&HB_EW)(xj1{G+!~=$7n2YR~(W
aGrg~-va7iM*MswWmzLBqmvW?wr??|k<9U$(>~^4RM|@SfzSOmD|tTU5BP0if1YQE+a<@nMEHS3*2L5Crn}F0?&-h)w`sI^1?+Uq5E6ee3<JG&L+YnMN!a
gZ(GsR_ap7>prmL-4m21p<Z(rs;K#qlUb~{_Jmjb@6n=}G5-cKkWN8{l3T=GLApOc(C`UcQr#$_aJU{=!_U77r)4@yk(N}Y5K+r5s7Qfr5>k{R1Pm{30`s
YR?mUc|+HKxy-NgjTll{X2&4QSzxwn9XHnG;^+{PSpX1cOIz~S}k&W2!A9j2J1^OzLXKT1g4Q&=1-UM7SNQMsqPguSMV=z7Bo?c0<nyg$&S01^5)HY%$}K
YBwI|2y^$!we^D^wJ*55Nn|ZYM!>E(t0BroRMVKUQ9*PhJP(9!t_qdV+hxk|7z=<dC-LSw-Az1e_7*j@2w;0)X<dLIJI?|hxB}g(<S3?O`n4)J)g#zj_AW
$hf>Enmx0h3^gN~K@*=LaqS8sWVIUn(o>dRZJKKJ}p78CQ&&c}%VL5#4qrTqECoX1AW?nqPhxNJt2`l(+x}NeU@4Qr}L5#J0V>_ONK+Reg5N^lSt!eZ^cc
nTUiNMHVI3`M2VQm4W!6Y3M9d%8hFYs6V;7kIiN->{f-+RxiAhb$W-in;!Q9chC*s3Nq5Q>V*IPsJYWcwCycDeHK+>LYa>gGEw0%KN+2)_Ui?Z#j7)M=Z;
toPe0U;+c6N6B^*Rj4{8F4@zMHmpcLd31Su2P+b^vR$Iic^`lE3~Q8pjG5-hOUAM!A*DSU?Wxw!0fTz@R1rf|Hqky7|BYh`ljFHv3DMm$i75sc`u==_q|C
eQlYj^iC0dNq!7)^kNuNfaCs8L8PF1FOzZF&OL!^rZM;WBTmk)=?b4+)dbR2`>UR^2?_>6E98d1^pc4H8jHCF?=kg_L80S1^4@%v+XP&kY6v;Qm4kH@4xW
u;&%}tO#@fQ==f_8G-Pi@9U)xJ6B~ZaY-wz@2ytD&-Q+%eYtL(0{Acn9;Dt95s5<A{+V|>Ly0-#ZWEj8aDpQagEb^rGWhn@_5a}|UqWK8Mhb-BC#94u8=o
w2&`BT`+x{ujC4+(Gr*1+GpNDY90yXw8mXg{ki2FWBQb7FZh@j_FfI4W@h)+~#YpHqG&ZIlR;XHA~SLdDm&B~hdg%OYF_ka9ZqvD<&Doq~WrU)u-O=E#Jr
f}?l5seQ$J5l;*8+E3m_8vk_5EcO)fKE6l^+>eldC_pqB(%ha0Z!8X<QZ7{WXt@cP*&+2cyO|y~k|nB}tBm5><|{0ayT4kq=796Xg=HaCs4POTb;#Q-x^$
<BogXGefOd#6Q7xHE?iqmBbC^<J>gb_#;k5Mh!MIoD$2PxJzU*s|L%S_uME`yVV31X<NG$f1G$FQl^i$ZRqzhR7I|`<u^NQ1E#c<XKB$#~O%{}UnZ^acy&
0RRJ*P?t+(x4`Et)si9R%mmR=iw1f==k02EpNzfM{f%BS3s`l%9c$6XvPiAFnUh_x$UGr1Oh4bij{p4^gE{{mm5XZ#nJ(DHaV!){|~Fghk#LBJ(LRTxq43
+@M|SeKO%z_-f?Je(3whZ;uo~bZu*+<D>jRdhqX0d2p)1RrPDNsU+Xj;41A3nehnoDNWE#NL9>n4*VHMGG!&dxeEHn0a?gU~Zk*oW^f}!^yA<X@3}7-=71
ZOUu{2acs{*ioLT|RAC&79ER=GXwBw9loA_n{N&s&ooZ|o}0v|;c8iy{b41!w6og&W)=-1i5w6YS&!(}MS;s2x${yG9a_UlWdk!U%0Z!MKD99H)S0RI^2<
q8Ix7q1R?0<+*3-nqXLWSD)))&k@9XQ3tY)#$%VAOCZXCL}8y=(uM)RVcaqpS9qttyhPtBRoPnCW#<H^=D{0NUvrABVI~wM5&1BuJe>?12ay^7PF&e8yHV
)pbm&N6^-UH5rEF`vb}fj}rVIQ~Y2lyD?dbo{M$okI94Xnriu0l?4vfe%U>)eN$5@kp^cow~g6w}FU7bWdOf2UCi!hgU?N!Z`>`nTh1;&pCZ&=-CKa%*vR
ceYo0u%<xuej7HO9+`^FXlp{dgIzBdF}cQed=xiqnt3uEbfB(^hxXz)jy2l3Jir)aqA;80x}7N{|%oABM~{>2S0GpDEtASZ(_)3>)(uRs<9$oM24^e{;&f
0Tgrj&Vlb$Bl@jk74%MEbLq^_g2cR*E7K1n5Dg`3rWAJp5-@ueUA4Mq-$$zAxV4x+ucS>tFJXS2|D_6S(-FKN41;}3SV^!kQaoM>ZRxMV=oG!JY-){u9C?
Bhu-^out($;j8jCud+m%%*XSVA;^w)kdy*Ua?14KihJ_m$VuZdy~(oapFe=*4;E=fNy8=`15Fm@JL^Rx6EXan5)3Lv7(LhWljB22GQ?)Dh8J&!Q>l`*I_{
KyG|%xQ)|5sm%yqKHRptTXYPWQ^D0YPcOS$<n$^M8(e{U<(00|npqPRQ}OM7OZJ#U)JsWnt!TimwBMZZ&XV31&P}Tz-5n4}wIpzr%2bG>(Q3LXmw7066}_
n;h(N@%ck)!Z%&VpW^ij^ymp&xw4&6uyb>U4S<tSM&6k$G4boG61FGvo)JAh^jVxtNDt9G`)UQUxM4IBa)CI|NFHqeYbxxP=2pu7^|eG?)u#bK@S`ZsiWo
r#YbGgPoMV@c5&4MRRmp5JYH7WC1U_R$hHU8Y(5ZY%t3O6=#eF(VxD;iLmIgzT#}UK__ofAJDb4Jdt++$Zf4ff4GzG@3EGHuoP$)ebA`xpyqCIK5!s3E)3
duo&naRM7^b*X7;iLO5%>>D%Ce{!@bnQjZ9$)jOIVM;Sp$^i1L7q!X>EG$U%<1TLvNZb7{&08e(lCLuiH_JaI$*b7M&>?kg>qo!9?#MCV0dflnVUCT*k8w
DR-j$j{!G%57gpqCSqD(p_)Er-thdb`aG2y|kLGAplqHQ(HS8u}V93mEK2>i8zI(_2h2DexI~K|8{_EE_J?0v~SNuQ$habidMrjcM&<9=IMvWH3KIZM#C{
&av9eFt{Xoa&fyYa<*DrDO)r9X$E<lo)v9pi=E`(uc`x`l#736&%H<t;X2R6v|Oqs6;5<lObbblK=Kn!!jz}#@4C9%C>jS161VGI{xfxk++im+ci!viZVd
@!DM0wjad6GHQkKJ{&uiT2)xn;Gcx3_B_fNlSeLLX4Sg8+dFB$~(wU32{{0&@*EUeuwO>Gd%>a#tR<zPRMpR877(#4Du`w9L9N9@1!{KI{fR?q>!mtL3ny
%<(dNdkNm{F$Y+Wuh@L(liQ_B;tbkR;ya4XZxma;h(j`(z&PAhrFnN6`4cGPZ&BkS%<lK_}W7wguy{CFs$1H4u#3s{AdBQ<_tYtlVd><Fm1@df^esGJgZb
<eE3Z3dqWX?SSh2#V0{JRF1N6&tDx@KXFN(5xP*X&Ww0h*KRD)e+lhYe%ubb|9IDU-scYWI#eztgQJst52uN0*X^JI9jX+sERxco}TF!a;!*R_eqCua1!I
u8RtMc|aCFoUCdulNjIdVaXyG?R`s5$qtky#%wK;?)6pa)+5?3D`_lcB(OLMFvu#<uG(rNiZj4r-)*6*+=9aG3Gty8ONSiiG9%|B(#8@OD57r<iO(Nni}k
fAkj1@ZEn2{4Vwk(xtS~h+89W<LN|lIEsSDx*-Kv>EFv(+;?>tc>GE45Jl1u*$^;|n-BF6c~D298D5m;zL66r;dk$y@?)u;jfb9d#dun>ZVq$Ee6)=-BUZ
<)KZlBRAc=CvvwS0&?92Ksa#6pa300hMiCC{HtCN&Fs;Hp<FZj;N47n}aUkro)c3<UWw;0_J*F6CUXuoq^Qmv>7Yg3bc`q;Xk6sZdFL6{cW1WC;==XBZ*N
yX<tf^=-Re+I6zgvR}wnt*GB-2b*6p;sptyF3$UlPHzVaG%8Z*%Q(@U*j7G4J;`rX=85gSvVD6)<oVPSMw1{RopS{zfk%skVt^a>rVs5%x3ML-gf=OkV`R
&EfN5WSI}I){_C!$6;b%p4L(-~9=`)#>zE?$8GYI%zbz+J&t_uVsM7sj0>M0qVlG4l?g_3v$!{**U;q5@?`UO8`_mDMh`z3=8QY_^Z`(<9QRXr;-h{jvp~
Kl%dQ!eg`>mr_(U95gCn!ULbN0&HfdBvi;-*)dZz);#00FnT2JEc|YP=KKvBYQl0ssI200dcD
""".replace(b"\n", b"")

if __name__ == "__main__":
    proof(CERTIFICATE)
