#!/usr/bin/env python3
"""
Search for curves of degree <= 4 on the perfect-cuboid surface

    S :  a^2+b^2 = e^2,  a^2+c^2 = f^2,  b^2+c^2 = g^2,  a^2+b^2+c^2 = d^2   in P^6,

by reducing modulo p.

Organising principle
--------------------
pi : S -> P^2, (a:...:g) -> (a:b:c) is a finite (Z/2)^4-Galois morphism (sign changes of
d,e,f,g), linear, so a curve C of degree delta maps to a plane curve G of degree m with
delta = m * k, where k = deg(C -> G) = 2^r and r is the F_2-rank of the classes of

    q_e = a^2+b^2,  q_f = a^2+c^2,  q_g = b^2+c^2,  q_d = a^2+b^2+c^2

in k(G)^* / k(G)^{*2}  (G not a component of the branch locus).  Hence for delta <= 4:

  family LINE   : G a line,  r <= 2       -> curves of degree 1, 2, 4
  family CONIC  : G a conic, r <= 1       -> curves of degree 2, 4
  family CUBIC  : G a rational cubic, r=0 -> twisted cubics.  Normal form (proved in the
                  notes): G passes once through each vertex (0:0:1),(0:1:0),(1:0:0), so
                  a = x y A, b = x(x-y) B, c = y(x-y) C with A,B,C linear.
  family QUART  : G a rational quartic, r=0.  a+ib, a-ib have a common square-free part w
                  (deg 0 or 2), so a = w P Q, b = w (m P^2 + Q^2/m)/(2i); the same holds for
                  (a,c) with another factorisation a = w' P' Q'.
  family SIGMA  : elliptic (or rational) quartics spanning a P^3.  The notes show the span
                  contains a coordinate point e_j; j in {d,e,f,g} forces k >= 2 (already in
                  LINE/CONIC), j in {a,b,c} reduces (up to symmetry) to binary quadrics
                  (b,c,d,e,f,g) with g^2=b^2+c^2, d^2=e^2+c^2, f^2=e^2-b^2+c^2 and C : a^2=e^2-b^2.

"Square" always means square up to a scalar over the algebraic closure (all root
multiplicities even), which is the correct test for the splitting of pi^{-1}(G).
Fast filter: a geometric square has constant Legendre symbol on its non-zero F_p-values.
Every filter survivor is re-checked exactly.
"""
import sys
import itertools
from math import log2

import numpy as np
from sympy import GF, Poly, gcd as sgcd, symbols

T = symbols("t")


# ---------------------------------------------------------------- F_p basics
def inv(x, p):
    return pow(x % p, p - 2, p)


def sqrt_table(p):
    s = {}
    for x in range(p):
        s.setdefault(x * x % p, x)
    return s


def chi_table(p):
    c = np.full(p, -1, dtype=np.int8)
    c[0] = 0
    for x in range(1, p):
        c[x * x % p] = 1
    return c


def nonresidue(p):
    return next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)


# ---------------------------------------------------------------- binary forms
# A binary form of degree n is a list of n+1 coefficients f[j] of x^j y^(n-j),
# i.e. the dehomogenisation in t = x/y, low degree first.  Trailing zeros = root at (1:0).
def pmul(f, g, p):
    r = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                r[i + j] = (r[i + j] + a * b) % p
    return r


def plin(pairs, p):
    n = len(pairs[0][1])
    r = [0] * n
    for c, f in pairs:
        assert len(f) == n
        for j in range(n):
            r[j] = (r[j] + c * f[j]) % p
    return r


def geom_square(f, p):
    """True iff the binary form f is a nonzero scalar times a square over F_p-bar."""
    if not any(f):
        return None
    n = len(f) - 1
    k = 0
    while f[n - k] == 0:
        k += 1
    if k % 2:
        return False
    g = f[: n - k + 1]
    d = len(g) - 1
    if d % 2:
        return False
    li = inv(g[-1], p)
    g = [x * li % p for x in g]
    r = d // 2
    h = [0] * (r + 1)
    h[r] = 1
    i2 = inv(2, p)
    for j in range(r - 1, -1, -1):
        s = sum(h[i] * h[r + j - i] for i in range(j + 1, r))
        h[j] = (g[r + j] - s) * i2 % p
    return pmul(h, h, p) == g


def class_rank(forms, p):
    """F_2-rank of the span of the classes of the forms modulo squares (geometric)."""
    if any(not any(f) for f in forms):
        return None
    ker = 1
    for mask in range(1, 1 << len(forms)):
        prod = [1]
        for i, f in enumerate(forms):
            if mask >> i & 1:
                prod = pmul(prod, f, p)
        if geom_square(prod, p):
            ker += 1
    return len(forms) - int(round(log2(ker)))


def to_poly(f, p):
    n = len(f) - 1
    k = 0
    while k <= n and f[n - k] == 0:
        k += 1
    g = f[: n - k + 1]
    return Poly(list(reversed(g)), T, modulus=p), k  # k = multiplicity of root at infinity


def odd_support_degree(forms, p):
    """Number of points of P^1(F_p-bar) where some form has odd multiplicity."""
    lcm = Poly(1, T, modulus=p)
    inf = False
    for f in forms:
        P, k = to_poly(f, p)
        if k % 2:
            inf = True
        _, fac = P.sqf_list()
        for g, e in fac:
            if e % 2:
                lcm = lcm.lcm(g)
    return lcm.degree() + (1 if inf else 0)


def cuboid_forms(a, b, c, p):
    a2, b2, c2 = pmul(a, a, p), pmul(b, b, p), pmul(c, c, p)
    qe = plin([(1, a2), (1, b2)], p)
    qf = plin([(1, a2), (1, c2)], p)
    qg = plin([(1, b2), (1, c2)], p)
    qd = plin([(1, a2), (1, b2), (1, c2)], p)
    return [qe, qf, qg, qd]


def genus_of_cover(r, B):
    # (Z/2)^r cover of P^1 branched (index 2) at B points
    return 1 - 2 ** r + (2 ** (r - 2) * B if r >= 2 else (B // 2 if r == 1 else 0))


def normalize(v, p):
    v = [x % p for x in v]
    for x in reversed(v):
        if x:
            ix = inv(x, p)
            return tuple(y * ix % p for y in v)
    return tuple(v)


def projective_vectors(n, p):
    """Representatives of P^{n-1}(F_p): last nonzero coordinate equal to 1."""
    out = []
    for last in range(n):
        for head in itertools.product(range(p), repeat=last):
            out.append(tuple(head) + (1,) + (0,) * (n - 1 - last))
    return out


# ---------------------------------------------------------------- recognition (for reporting)
def recognizer(p):
    i = sqrt_table(p).get(p - 1)
    s2 = sqrt_table(p).get(2)
    names = {}
    for den in (1, 2, 3, 4):
        for u in range(-4, 5):
            for w in range(-4, 5):
                for z in ((0,) if s2 is None else range(-2, 3)):
                    val = (u + w * i + z * (s2 or 0)) * inv(den, p) % p
                    parts = []
                    if u:
                        parts.append(str(u))
                    if w:
                        parts.append(f"{w}i")
                    if z:
                        parts.append(f"{z}r2")
                    nm = "+".join(parts).replace("+-", "-") or "0"
                    if den > 1:
                        nm = f"({nm})/{den}"
                    cost = abs(u) + abs(w) + 2 * abs(z) + den
                    if val not in names or cost < names[val][0]:
                        names[val] = (cost, nm)
    return lambda x: names.get(x % p, (0, str(x % p)))[1]


# ================================================================ family LINE
def family_lines(p):
    res = []
    for L in projective_vectors(3, p):
        al, be, ga = L
        if al:
            P1, P2 = (-be * inv(al, p) % p, 1, 0), (-ga * inv(al, p) % p, 0, 1)
        elif be:
            P1, P2 = (1, 0, 0), (0, -ga * inv(be, p) % p, 1)
        else:
            P1, P2 = (1, 0, 0), (0, 1, 0)
        a, b, c = [P2[0], P1[0]], [P2[1], P1[1]], [P2[2], P1[2]]
        forms = cuboid_forms(a, b, c, p)
        r = class_rank(forms, p)
        if r is None:
            res.append((L, None, None, None))
            continue
        if r <= 2:
            B = odd_support_degree(forms, p)
            res.append((L, r, 2 ** r, genus_of_cover(r, B)))
    return res


# ================================================================ family CONIC
def conic_param(A, p):
    """Rational parametrisation (a,b,c)(t) of the smooth conic x^T A x = 0 (forms of degree 2)."""
    Q = lambda v: sum(A[i][j] * v[i] * v[j] for i in range(3) for j in range(3)) % p
    Bf = lambda u, v: sum(A[i][j] * u[i] * v[j] for i in range(3) for j in range(3)) % p
    P = next(v for v in projective_vectors(3, p) if Q(v) == 0)
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for U, W in itertools.combinations(basis, 2):
        M = np.array([P, U, W])
        if round(np.linalg.det(M)) % p:
            break
    # X(s,t) = Q(v) P - 2 B(P,v) v,  v = s U + t W   (coefficient lists in t, s = 1)
    qv = [Q(U), 2 * Bf(U, W) % p, Q(W)]
    bv = [Bf(P, U), Bf(P, W)]
    comps = []
    for k in range(3):
        vk = [U[k], W[k]]
        term = [(qv[j] * P[k]) % p for j in range(3)]
        prod = pmul(bv, vk, p)
        comps.append([(term[j] - 2 * prod[j]) % p for j in range(3)])
    return comps


def family_conics(p, batch=20000):
    pts = np.array(projective_vectors(3, p), dtype=np.int64)
    a, b, c = pts[:, 0], pts[:, 1], pts[:, 2]
    chi = chi_table(p)
    qs = [(a * a + b * b) % p, (a * a + c * c) % p, (b * b + c * c) % p, (a * a + b * b + c * c) % p]
    chiq = np.stack([chi[q] for q in qs], axis=1).astype(np.int8)  # N x 4
    masks = list(range(1, 16))
    chisub = np.ones((len(pts), 15), dtype=np.int8)
    for mi, mask in enumerate(masks):
        for i in range(4):
            if mask >> i & 1:
                chisub[:, mi] *= chiq[:, i]
    mon = np.stack([a * a, b * b, c * c, 2 * a * b, 2 * a * c, 2 * b * c], axis=1) % p  # N x 6
    coeffs = projective_vectors(6, p)
    survivors = []
    for s in range(0, len(coeffs), batch):
        C = np.array(coeffs[s : s + batch], dtype=np.int64)  # (A11,A22,A33,A12,A13,A23)
        A11, A22, A33, A12, A13, A23 = C.T
        det = (A11 * (A22 * A33 - A23 * A23) - A12 * (A12 * A33 - A23 * A13) + A13 * (A12 * A23 - A22 * A13)) % p
        C = C[det != 0]
        vals = (C @ mon.T) % p  # B x N
        idx = np.argsort(vals != 0, axis=1, kind="stable")[:, : p + 1]
        S = chisub[idx]  # B x (p+1) x 15
        ok = ~((S == 1).any(axis=1) & (S == -1).any(axis=1))
        cand = np.nonzero(ok.sum(axis=1) >= 7)[0]  # kernel must have >= 8 elements
        for ci in cand:
            A11, A22, A33, A12, A13, A23 = (int(x) for x in C[ci])
            A = [[A11, A12, A13], [A12, A22, A23], [A13, A23, A33]]
            a_, b_, c_ = conic_param(A, p)
            forms = cuboid_forms(a_, b_, c_, p)
            r = class_rank(forms, p)
            if r is not None and r <= 1:
                B = odd_support_degree(forms, p)
                survivors.append((tuple(int(x) for x in C[ci]), r, 2 * 2 ** r, B))
    return survivors


# ================================================================ family CUBIC
def family_cubics(p, chunk_alpha=1):
    pts = [(t, 1) for t in range(p)] + [(1, 0)]
    X = np.array([q[0] for q in pts], dtype=np.int64)
    Y = np.array([q[1] for q in pts], dtype=np.int64)
    chi = chi_table(p)
    lin = np.array([[u, v] for u in range(p) for v in range(p)], dtype=np.int64)  # (coef x, coef y)
    linv = (lin[:, 0:1] * X + lin[:, 1:2] * Y) % p  # p^2 x (p+1)
    fa, fb, fc = (X * Y) % p, (X * (X - Y)) % p, (Y * (X - Y)) % p
    alphas = [(1, v) for v in range(p)] + [(0, 1)]
    survivors = []
    for al in alphas:
        av = (fa * ((al[0] * X + al[1] * Y) % p)) % p  # (p+1)
        bv = (fb[None, :] * linv) % p  # p^2 x (p+1)
        cv = (fc[None, :] * linv) % p
        a2 = av * av % p
        b2 = bv * bv % p
        c2 = cv * cv % p
        # forms indexed [beta, gamma, point]
        qe = (a2[None, :] + b2) % p  # depends on beta only
        qf = (a2[None, :] + c2) % p  # gamma only
        ok_e = ~((chi[qe] == 1).any(1) & (chi[qe] == -1).any(1))
        ok_f = ~((chi[qf] == 1).any(1) & (chi[qf] == -1).any(1))
        Bi = np.nonzero(ok_e)[0]
        Gi = np.nonzero(ok_f)[0]
        if len(Bi) == 0 or len(Gi) == 0:
            continue
        qg = (b2[Bi][:, None, :] + c2[Gi][None, :, :]) % p
        qd = (qg + a2[None, None, :]) % p
        okg = ~((chi[qg] == 1).any(2) & (chi[qg] == -1).any(2))
        okd = ~((chi[qd] == 1).any(2) & (chi[qd] == -1).any(2))
        for i, j in zip(*np.nonzero(okg & okd)):
            be, ga = lin[Bi[i]], lin[Gi[j]]
            A = [al[1], al[0]]  # linear form as list in t: coef y, coef x
            Bl = [int(be[1]), int(be[0])]
            Cl = [int(ga[1]), int(ga[0])]
            a = pmul([0, 1], A, p)  # x*y*A  -> t * A(t) with formal degree 3: x y -> [0,1,0]
            a = pmul([0, 1, 0], A, p)
            b = pmul([0, p - 1, 1], Bl, p)  # x(x-y) = -xy + x^2
            c = pmul([p - 1, 1, 0], Cl, p)  # y(x-y) = -y^2 + xy
            if not (any(a) and any(b) and any(c)):
                continue
            forms = cuboid_forms(a, b, c, p)
            if all(geom_square(f, p) for f in forms):
                M = np.array([a, b, c]) % p
                rank = np.linalg.matrix_rank(M)  # crude but fine for detection
                g = sgcd(sgcd(to_poly(a, p)[0], to_poly(b, p)[0]), to_poly(c, p)[0]).degree()
                survivors.append((al, tuple(be), tuple(ga), int(rank), g))
    return survivors


# ================================================================ family QUART
def factor_form(f, p):
    P, k = to_poly(f, p)
    lc, facs = P.factor_list()
    out = []
    for g, e in facs:
        coeffs = [int(x) % p for x in reversed(g.all_coeffs())]
        out += [coeffs] * e
    out += [[1, 0]] * k  # the linear form y
    return int(lc) % p, out


def prod_forms(fs, p):
    r = [1]
    for f in fs:
        r = pmul(r, f, p)
    return r


def splittings(f, p):
    """All a = w' P' Q' over F_p with (deg w',deg P',deg Q') in {(0,2,2),(2,1,1)}, {P',Q'} unordered."""
    lc, facs = factor_form(f, p)
    seen, out = set(), []
    for assign in itertools.product(range(3), repeat=len(facs)):
        groups = [[facs[i] for i in range(len(facs)) if assign[i] == g] for g in range(3)]
        degs = [sum(len(x) - 1 for x in grp) for grp in groups]
        if tuple(degs) not in ((0, 2, 2), (2, 1, 1)):
            continue
        w, P, Q = (prod_forms(grp, p) for grp in groups)
        if degs[0] == 2:
            w = [x * lc % p for x in w]
        else:
            Q = [x * lc % p for x in Q]
        key = (normalize(w, p), frozenset([normalize(P, p), normalize(Q, p)]))
        if key in seen:
            continue
        seen.add(key)
        out.append((w, P, Q, key))
    return out


def eval_form(f, X, Y, p):
    n = len(f) - 1
    v = np.zeros_like(X)
    for j, cf in enumerate(f):
        if cf:
            v = (v + cf * pow_arr(X, j, p) * pow_arr(Y, n - j, p)) % p
    return v


def pow_arr(A, e, p):
    r = np.ones_like(A)
    for _ in range(e):
        r = r * A % p
    return r


def family_quartics(p):
    sq = sqrt_table(p)
    i = sq[p - 1]
    i2i = inv(2 * i, p)
    nu = nonresidue(p)
    chi = chi_table(p)
    pts = [(t, 1) for t in range(p)] + [(1, 0)]
    X = np.array([q[0] for q in pts], dtype=np.int64)
    Y = np.array([q[1] for q in pts], dtype=np.int64)
    ms = np.arange(1, p, dtype=np.int64)
    minv = np.array([inv(int(m), p) for m in ms], dtype=np.int64)

    outer = []
    quad_reps = [list(v) for v in projective_vectors(3, p)]
    for P in ([0, 0, 1], [0, 1, 0], [(-nu) % p, 0, 1]):
        for Q in quad_reps:
            if normalize(Q, p) == normalize(P, p):
                continue
            outer.append(([1], P, Q))
    for w in quad_reps:
        outer.append((w, [0, 1], [1, 0]))

    survivors = []
    for (w, P, Q) in outer:
        a = prod_forms([w, P, Q], p)
        okey = (normalize(w, p), frozenset([normalize(P, p), normalize(Q, p)]))
        av = eval_form(a, X, Y, p)
        wv, Pv, Qv = (eval_form(f, X, Y, p) for f in (w, P, Q))
        bv = wv[None, :] * ((ms[:, None] * Pv * Pv + minv[:, None] * Qv * Qv) % p) % p * i2i % p  # (p-1) x pts
        for (w2, P2, Q2, key) in splittings(a, p):
            if key == okey:
                continue
            w2v, P2v, Q2v = (eval_form(f, X, Y, p) for f in (w2, P2, Q2))
            cv = w2v[None, :] * ((ms[:, None] * P2v * P2v + minv[:, None] * Q2v * Q2v) % p) % p * i2i % p
            s1 = (bv[:, None, :] ** 2 + cv[None, :, :] ** 2) % p
            s2 = (s1 + (av * av % p)[None, None, :]) % p
            ok1 = ~((chi[s1] == 1).any(2) & (chi[s1] == -1).any(2))
            ok2 = ~((chi[s2] == 1).any(2) & (chi[s2] == -1).any(2))
            for mi, mj in zip(*np.nonzero(ok1 & ok2)):
                m, m2 = int(ms[mi]), int(ms[mj])
                b = pmul(w, plin([(m, pmul(P, P, p)), (inv(m, p), pmul(Q, Q, p))], p), p)
                b = [x * i2i % p for x in b]
                c = pmul(w2, plin([(m2, pmul(P2, P2, p)), (inv(m2, p), pmul(Q2, Q2, p))], p), p)
                c = [x * i2i % p for x in c]
                forms = cuboid_forms(a, b, c, p)
                if not all(geom_square(f, p) for f in forms):
                    continue
                info = quartic_map_info(a, b, c, p)
                survivors.append(((w, P, Q, m), (w2, P2, Q2, m2), info, span_line(a, b, c, p)))
    return survivors


def quartic_map_info(a, b, c, p):
    """(rank of span{a,b,c}, deg gcd, generic fibre size of t -> (a:b:c))."""
    M = [a, b, c]
    rk = Poly_rank(M, p)
    pa, pb, pc = (to_poly(f, p)[0] for f in M)
    g = sgcd(sgcd(pa, pb), pc).degree()
    fib = None
    for t0 in range(p):
        v = [sum(f[j] * pow(t0, j, p) for j in range(len(f))) % p for f in M]
        if any(v):
            k = next(j for j in range(3) if v[j])
            gg = None
            for j in range(3):
                if j == k:
                    continue
                h = plin([(v[k], M[j]), ((-v[j]) % p, M[k])], p)
                hp = to_poly(h, p)[0] if any(h) else None
                if hp is None:
                    continue
                gg = hp if gg is None else sgcd(gg, hp)
            fib = gg.degree() if gg is not None else None
            break
    return rk, g, fib


def span_line(a, b, c, p):
    """If (a,b,c) span a 2-dim space, the line (al:be:ga) with al a + be b + ga c = 0."""
    for v in projective_vectors(3, p):
        if not any(plin([(v[0], a), (v[1], b), (v[2], c)], p)):
            return v
    return None


def Poly_rank(M, p):
    M = [list(r) for r in M]
    rk, col = 0, 0
    rows, cols = len(M), len(M[0])
    for col in range(cols):
        piv = next((r for r in range(rk, rows) if M[r][col] % p), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        ip = inv(M[rk][col], p)
        M[rk] = [x * ip % p for x in M[rk]]
        for r in range(rows):
            if r != rk and M[r][col]:
                f = M[r][col]
                M[r] = [(x - f * y) % p for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk


# ================================================================ family SIGMA
def family_sigma(p):
    sq = sqrt_table(p)
    i = sq[p - 1]
    i2, i2i = inv(2, p), inv(2 * i, p)
    out = []
    for kap in range(1, p):
        b = [x * i2 % p for x in [kap, 0, 1]]  # (x^2 + kap y^2)/2
        c = [x * i2i % p for x in [(-kap) % p, 0, 1]]  # (x^2 - kap y^2)/(2i)
        c2 = pmul(c, c, p)
        divisors = [normalize(c, p)]
        if kap in sq:
            s = sq[kap]
            l1, l2 = [(-s) % p, 1], [s, 1]
            divisors += [tuple(pmul(l1, l1, p)), tuple(pmul(l2, l2, p))]
        for Xd in divisors:
            Xd = list(Xd)
            # c^2 / Xd  (exact division of forms of degree 4 by degree 2)
            q, r = divmod(to_poly(c2, p)[0], to_poly(Xd, p)[0])
            assert r.is_zero
            cof = [int(x) % p for x in reversed(q.all_coeffs())]
            cof = cof + [0] * (3 - len(cof))
            for mu in range(1, p):
                dpe = [mu * x % p for x in Xd]  # d+e
                dme = [inv(mu, p) * x % p for x in cof]  # d-e
                e = [(u - v) * i2 % p for u, v in zip(dpe, dme)]
                d = [(u + v) * i2 % p for u, v in zip(dpe, dme)]
                e2, b2 = pmul(e, e, p), pmul(b, b, p)
                h = plin([(1, e2), (p - 1, b2)], p)  # a^2
                if not any(h):
                    continue
                f2 = plin([(1, h), (1, c2)], p)
                if geom_square(f2, p):
                    B = odd_support_degree([h], p)
                    out.append((kap, tuple(Xd), mu, B, tuple(b), tuple(c), tuple(d), tuple(e)))
    return out


# ================================================================ driver
def main():
    primes = [int(x) for x in sys.argv[1:]] or [13, 17]
    for p in primes:
        assert p % 4 == 1, "use p = 1 mod 4 so that i is in F_p"
        R = recognizer(p)
        print(f"\n==================== p = {p} ====================")
        L = family_lines(p)
        branch = [x for x in L if x[1] is None]
        good = [x for x in L if x[1] is not None]
        print(f"[LINE]  branch lines (G inside branch locus): {len(branch)}")
        by = {}
        for (Lv, r, deg, g) in good:
            by.setdefault((r, deg, g), []).append("[" + ",".join(R(x) for x in Lv) + "]")
        for key in sorted(by):
            r, deg, g = key
            print(f"[LINE]  rank {r} -> {16 // deg} curves of degree {deg}, genus {g}:  "
                  f"{len(by[key])} lines  {by[key][:12]}")
        if p <= 17:
            Cn = family_conics(p)
            print(f"[CONIC] smooth conics with rank <= 1: {len(Cn)}")
            for (A, r, deg, B) in Cn[:20]:
                print(f"        A=(A11,A22,A33,A12,A13,A23)={[R(x) for x in A]} rank {r} -> degree-{deg} curves, odd support {B}")
        if p <= 29:
            Cu = family_cubics(p)
            nondeg = [s for s in Cu if s[3] == 3 and s[4] == 0]
            print(f"[CUBIC] exact survivors: {len(Cu)}, with G a genuine cubic: {len(nondeg)}")
            for s in nondeg[:10]:
                print("        ", s)
        Qu = family_quartics(p)
        gen = [s for s in Qu if s[2][0] == 3 and s[2][1] == 0 and s[2][2] == 1]
        print(f"[QUART] exact survivors: {len(Qu)}; birational onto a plane quartic: {len(gen)}")
        stats = {}
        for s in Qu:
            stats[s[2]] = stats.get(s[2], 0) + 1
        print(f"        (rank, deg gcd, fibre) statistics of survivors: {stats}")
        for s in gen[:10]:
            print("        ", s)
        lines_hit = {}
        for s in Qu:
            if s[2][0] == 2:
                lines_hit[s[3]] = lines_hit.get(s[3], 0) + 1
        print(f"        degenerate survivors lie on the lines: { {'[' + ','.join(R(x) for x in k) + ']': v for k, v in lines_hit.items()} }")
        Sg = family_sigma(p)
        print(f"[SIGMA] survivors: {len(Sg)}; by odd-support size B (B=4 elliptic, 2 rational, 0 split): "
              f"{ {B: sum(1 for s in Sg if s[3] == B) for B in sorted(set(s[3] for s in Sg))} }")
        cls = {}
        for s in Sg:
            kap, Xd, mu, B, b, c, d, e = s
            if not any(d):
                tag = "degenerate (d=0, G in branch conic)"
            else:
                h = plin([(1, pmul(list(e), list(e), p)), (p - 1, pmul(list(b), list(b), p))], p)
                rel = next((v for v in projective_vectors(3, p)
                            if not any(plin([(v[0], h), (v[1], pmul(list(b), list(b), p)), (v[2], pmul(list(c), list(c), p))], p))), None)
                tag = f"B={B}, G in diagonal conic {[R(x) for x in rel]}" if rel else f"B={B}, G not in a diagonal conic"
            cls[tag] = cls.get(tag, 0) + 1
        for tag, n in cls.items():
            print(f"        {n:3d} x {tag}")
        for s in Sg[:0]:
            kap, Xd, mu, B, b, c, d, e = s
            print(f"        kappa={R(kap)} mu={R(mu)} B={B} b={[R(x) for x in b]} c={[R(x) for x in c]} "
                  f"d={[R(x) for x in d]} e={[R(x) for x in e]}")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
