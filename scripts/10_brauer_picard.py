#!/usr/bin/env python3
"""[Session 5, Target 2] Picard lattice, Galois action and algebraic Brauer group of the cuboid
surface S (minimal resolution S~), and of the open surface U = S~ minus the trivial locus abc = 0.

S subset P^6, coordinates (a,b,c,e,f,g,d):  a^2+b^2=e^2, a^2+c^2=f^2, b^2+c^2=g^2, a^2+b^2+c^2=d^2.
(Stoll-Testa: a1,a2,a3 = a,b,c;  b3,b2,b1 = e,f,g;  c = d.)

Steps
  1. Singular locus of S, by an exact case split of the Jacobian (sympy): exactly 48 points, all A1.
  2. The 92 curves (32 conics, 60 genus-1 quartics), each = S cap (linear space), verified on S, smooth,
     of the right degree/genus; 48 exceptional curves E_x.
  3. Intersection matrix of the 140 classes on S~:
        C~^2 = 2g-2-deg C = -4 (adjunction, K_S~ = pi^*O(1)),  E^2 = -2,  E_x.C~ = [x in C] (exact),
        C~.D~ counted over F_p (point enumeration of S(F_p), transversality via Zariski tangent spaces),
     validated by 19 completely split hyperplane sections: pi^*H . X = deg X, (pi^*H)^2 = 16, all 19
     classes equal; repeated at a second prime.
  4. Lambda = Z^140 / numerical kernel: rank, discriminant, Galois action of G = Gal(Q(i,sqrt2)/Q).
  5. H^1(G, Lambda) = Br_1(S~)/Br_0  (and the cyclic subgroups).
  6. U = S~ - D_triv,  D_triv = 24 conics in abc=0 + 48 E_x:  rank of units, Pic(U_bar) = Lambda/<D>
     (rank, torsion = geometric mu_n-covers of U not coming from units), H^1(G, Pic U_bar).
Run: python3 scripts/10_brauer_picard.py
"""
import itertools
import sys
from collections import defaultdict

import numpy as np
import cypari2
import sympy as sp

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
ok = True


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name, flush=True)
    ok &= bool(cond)


I, R2 = sp.I, sp.sqrt(2)
a, b, c, e, f, g, d = V = sp.symbols('a b c e f g d')
IDX = {s: k for k, s in enumerate(V)}
F = [a**2 + b**2 - e**2, a**2 + c**2 - f**2, b**2 + c**2 - g**2, a**2 + b**2 + c**2 - d**2]
J = sp.Matrix([[sp.diff(Fi, v) for v in V] for Fi in F])

# ---------------------------------------------------------------- 1. singular locus
print("== 1. singular locus ==")
# Jacobian rows: grad F1 = 2(a,b,0,-e,0,0,0), F2 = 2(a,0,c,0,-f,0,0), F3 = 2(0,b,c,0,0,-g,0),
# F4 = 2(a,b,c,0,0,0,-d).  Columns e,f,g,d each meet one row only, so a relation sum lam_i grad F_i = 0
# with support Z needs (var_i = 0 for i in Z) and the (a,b,c)-parts {r_i : i in Z} dependent.
lastvar = [e, f, g, d]
abc_rows = [sp.Matrix([[a, b, 0]]), sp.Matrix([[a, 0, c]]), sp.Matrix([[0, b, c]]), sp.Matrix([[a, b, c]])]
sing = set()


def canon_sym(pt):
    pt = [sp.nsimplify(sp.expand(t)) for t in pt]
    for k in (2, 1, 0, 3, 4, 5, 6):
        if pt[k] != 0:
            return tuple(sp.simplify(sp.expand(t / pt[k])) for t in pt)
    raise ValueError


for r in range(1, 5):
    for Z in itertools.combinations(range(4), r):
        M = sp.Matrix.vstack(*[abc_rows[i] for i in Z])
        minors = [M.extract(list(rows), list(cols)).det()
                  for rows in itertools.combinations(range(r), min(r, 3))
                  for cols in itertools.combinations(range(3), min(r, 3))] if r <= 3 else []
        eqs = F + [lastvar[i] for i in Z] + minors
        # projective solutions: dehomogenise on each coordinate chart
        for k in range(7):
            sols = sp.solve(eqs + [V[k] - 1] + [V[j] for j in range(k)], V, dict=True)
            for s in sols:
                pt = [s.get(v, v) for v in V]
                if any(t.free_symbols for t in map(sp.sympify, pt)):
                    print("   positive-dimensional component!", Z, pt)
                    ok = False
                    continue
                sing.add(canon_sym(pt))
sing = sorted(sing, key=str)
check(f"singular locus of S consists of exactly 48 points (found {len(sing)})", len(sing) == 48)
typeI = [x for x in sing if sum(1 for t in x[:3] if t == 0) == 2]
check("24 of type I (over the coordinate points of P^2(a:b:c)), 24 of type II (over (1:±i:0) etc.)",
      len(typeI) == 24)
# A1 check: rank J = 3, lam = left kernel, Hessian of sum lam_i F_i on ker J has rank 3
allA1 = True
for x in sing:
    sub = dict(zip(V, x))
    Jx = J.subs(sub)
    if Jx.rank() != 3:
        allA1 = False; continue
    lam = Jx.T.nullspace()[0]
    H = sum((lam[i] * sp.hessian(F[i], V) for i in range(4)), sp.zeros(7))
    T = sp.Matrix.hstack(*Jx.nullspace())          # 7 x 4, contains x
    if (T.T * H * T).applyfunc(sp.simplify).rank() != 3:
        allA1 = False
check("every singular point is an A1 point (corank-1 Jacobian, nondegenerate tangent cone)", allA1)

# ---------------------------------------------------------------- 2. generators
print("== 2. curves ==")
curves = []          # (name, list of linear forms as sympy exprs, degree, genus, family)
S3 = list(itertools.product((1, -1), repeat=3))
S2 = list(itertools.product((1, -1), repeat=2))
for E1, E2, E3 in S3:
    curves.append((f"A:a=0,e={E1}b,f={E2}c,d={E3}g", [a, e - E1*b, f - E2*c, d - E3*g], 2, 0, "A"))
    curves.append((f"A:b=0,e={E1}a,g={E2}c,d={E3}f", [b, e - E1*a, g - E2*c, d - E3*f], 2, 0, "A"))
    curves.append((f"A:c=0,f={E1}a,g={E2}b,d={E3}e", [c, f - E1*a, g - E2*b, d - E3*e], 2, 0, "A"))
for E1, E2, E3 in S3:
    curves.append((f"B:d=0,e={E1}ic,f={E2}ib,g={E3}ia", [d, e - E1*I*c, f - E2*I*b, g - E3*I*a], 2, 0, "B"))
for E1, E2 in S2:
    curves.append((f"C:e=0,a={E1}ib,d={E2}c", [e, a - E1*I*b, d - E2*c], 4, 1, "C"))
    curves.append((f"C:f=0,a={E1}ic,d={E2}b", [f, a - E1*I*c, d - E2*b], 4, 1, "C"))
    curves.append((f"C:g=0,b={E1}ic,d={E2}a", [g, b - E1*I*c, d - E2*a], 4, 1, "C"))
for E1, E2, E3 in S3:
    curves.append((f"D:a={E1}b,e={E2}r2a,f={E3}g", [a - E1*b, e - E2*R2*a, f - E3*g], 4, 1, "D"))
    curves.append((f"D:a={E1}c,f={E2}r2a,e={E3}g", [a - E1*c, f - E2*R2*a, e - E3*g], 4, 1, "D"))
    curves.append((f"D:b={E1}c,g={E2}r2b,e={E3}f", [b - E1*c, g - E2*R2*b, e - E3*f], 4, 1, "D"))
for E1, E2, E3 in S3:
    curves.append((f"E:a={E1}id,g={E2}r2d,f={E3}ie", [a - E1*I*d, g - E2*R2*d, f - E3*I*e], 4, 1, "E"))
    curves.append((f"E:b={E1}id,f={E2}r2d,g={E3}ie", [b - E1*I*d, f - E2*R2*d, g - E3*I*e], 4, 1, "E"))
    curves.append((f"E:c={E1}id,e={E2}r2d,g={E3}if", [c - E1*I*d, e - E2*R2*d, g - E3*I*f], 4, 1, "E"))
fam = defaultdict(int)
for cv in curves:
    fam[cv[4]] += 1
check(f"92 curves: A 24, B 8, C 12, D 24, E 24  (got {dict(fam)})",
      dict(fam) == {"A": 24, "B": 8, "C": 12, "D": 24, "E": 24})


def coeffs(form):
    return [sp.expand(form).coeff(v) for v in V]


def restrict(forms):
    """Solve the linear forms for some variables; return (free vars, substitution)."""
    sol = sp.solve(forms, V, dict=True)[0]
    free = [v for v in V if v not in sol]
    return free, sol


good_curves = True
for name, forms, deg, genus, _ in curves:
    free, sol = restrict(forms)
    Q = [sp.expand(Fi.subs(sol)) for Fi in F]
    # span of restricted quadrics
    mons = sorted({m for q in Q for m in sp.Poly(q, *free).monoms()}) if any(Q) else []
    Mq = sp.Matrix([[sp.Poly(q, *free).coeff_monomial(m) if q != 0 else 0 for m in mons] for q in Q])
    rk = Mq.rank(simplify=True) if mons else 0
    nf = len(free)
    if genus == 0:
        # P^2, one conic, nondegenerate
        good = nf == 3 and rk == 1
        if good:
            q = next(q for q in Q if q != 0)
            good = sp.simplify(sp.hessian(q, free).det()) != 0
    else:
        # P^3, pencil of two quadrics; smooth iff det(s Q1 + t Q2) has 4 distinct roots on P^1
        good = nf == 4 and rk == 2
        if good:
            basis = [q for q in Q if q != 0][:1]
            for q in Q:
                if q != 0 and sp.simplify(sp.Matrix([[sp.Poly(x, *free).coeff_monomial(m) for m in mons]
                                                      for x in basis + [q]]).rank(simplify=True)) == 2:
                    basis.append(q)
                    break
            s_, t_ = sp.symbols('s_ t_')
            h = sp.expand(sp.hessian(s_*basis[0] + t_*basis[1], free).det())
            # binary quartic form h(s,t), nonzero, squarefree  <=>  4 distinct roots on P^1
            sq = sp.sqf_list(sp.Poly(h, s_, t_, extension=[sp.I, sp.sqrt(2)]))[1] if h != 0 else []
            good = h != 0 and sp.Poly(h, s_, t_).total_degree() == 4 and all(mult == 1 for _, mult in sq)
    if not good:
        print("   bad curve:", name, nf, rk)
        good_curves = False
check("each conic = S cap P^2 is a single smooth conic; each quartic = S cap P^3 is a smooth complete "
      "intersection of two quadrics (genus 1, degree 4)", good_curves)

# exceptional curves
NC, NE = len(curves), len(sing)
N = NC + NE
names = [cv[0] for cv in curves] + ["E" + str(tuple(sing[k])).replace(" ", "") for k in range(NE)]
deg = [cv[2] for cv in curves] + [0] * NE


def on_linear(x, forms):
    return all(sp.simplify(fm.subs(dict(zip(V, x)))) == 0 for fm in forms)


inc = [[on_linear(x, cv[1]) for x in sing] for cv in curves]     # C contains x
print("   number of A1 points on each curve family:",
      {fm: sorted({sum(inc[k]) for k in range(NC) if curves[k][4] == fm}) for fm in "ABCDE"})

# ---------------------------------------------------------------- 3. intersection numbers mod p
print("== 3. intersection matrix ==")


def sqrt_table(p):
    t = -np.ones(p, dtype=np.int64)
    for x in range(p):
        t[x * x % p] = x
    return t


def to_fp(z, p, ip, s2):
    z = sp.expand(z)
    # z = q0 + q1 i + q2 r2 + q3 i r2 with rationals
    q = sp.Poly(z.subs({I: sp.Symbol('II'), R2: sp.Symbol('RR')}), sp.Symbol('II'), sp.Symbol('RR'))
    tot = 0
    for (ei, er), co in q.terms():
        co = sp.Rational(co)
        val = co.p * pow(co.q, -1, p) * pow(ip, ei, p) * pow(s2, er, p)
        tot += val
    return tot % p


def rank_mod(M, p):
    M = [list(map(lambda t: t % p, r)) for r in M]
    rk, cols = 0, len(M[0]) if M else 0
    for col in range(cols):
        piv = next((r for r in range(rk, len(M)) if M[r][col]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][col], -1, p)
        M[rk] = [x * inv % p for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][col]:
                fct = M[r][col]
                M[r] = [(x - fct * y) % p for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk, M[:rk]


def nullspace_mod(M, p):
    rk, Rr = rank_mod(M, p)
    n = len(M[0])
    pivs = [next(k for k in range(n) if row[k]) for row in Rr]
    free = [k for k in range(n) if k not in pivs]
    out = []
    for fk in free:
        v = [0] * n
        v[fk] = 1
        for row, pc in zip(Rr, pivs):
            v[pc] = (-row[fk]) % p
        out.append(v)
    return out


def canon_fp(v, p):
    for k in (2, 1, 0, 3, 4, 5, 6):
        if v[k] % p:
            inv = pow(v[k], -1, p)
            return tuple(x * inv % p for x in v)


def intersection_matrix(p):
    ip = int(sp.sqrt_mod(p - 1, p))
    s2 = int(sp.sqrt_mod(2, p))
    Lfp = [[[to_fp(co, p, ip, s2) for co in coeffs(fm)] for fm in cv[1]] for cv in curves]
    singfp = [canon_fp([to_fp(t, p, ip, s2) for t in x], p) for x in sing]
    singidx = {x: k for k, x in enumerate(singfp)}
    assert len(singidx) == 48
    st = sqrt_table(p)
    # enumerate S(F_p): base points (a:b:c) normalised c=1 | c=0,b=1 | (1:0:0)
    A_, B_ = np.meshgrid(np.arange(p), np.arange(p), indexing='ij')
    bases = [np.stack([A_.ravel(), B_.ravel(), np.ones(p * p, dtype=np.int64)], 1),
             np.stack([np.arange(p), np.ones(p, dtype=np.int64), np.zeros(p, dtype=np.int64)], 1),
             np.array([[1, 0, 0]], dtype=np.int64)]
    pts = []
    for base in bases:
        aa, bb, cc = base[:, 0], base[:, 1], base[:, 2]
        vals = [(aa*aa + bb*bb) % p, (aa*aa + cc*cc) % p, (bb*bb + cc*cc) % p, (aa*aa + bb*bb + cc*cc) % p]
        rts = [st[v] for v in vals]
        good = np.all([r >= 0 for r in rts], axis=0)
        base, rts = base[good], [r[good] for r in rts]
        for sg in itertools.product((1, -1), repeat=4):
            cols = [(sg[k] * rts[k]) % p for k in range(4)]
            pts.append(np.column_stack([base] + cols))
    pts = np.unique(np.vstack(pts), axis=0)        # columns a,b,c,e,f,g,d
    # incidence
    incid = np.zeros((len(pts), NC), dtype=bool)
    for k in range(NC):
        Lk = np.array(Lfp[k], dtype=np.int64)
        incid[:, k] = np.all((pts @ Lk.T) % p == 0, axis=1)
    Gm = np.zeros((N, N), dtype=np.int64)
    tangent_flags = 0
    multi = np.nonzero(incid.sum(1) >= 2)[0]
    for r in multi:
        x = tuple(int(t) for t in pts[r])
        on = list(np.nonzero(incid[r])[0])
        Jx = [[int(to) % p for to in row] for row in
              [[2*x[0], 2*x[1], 0, -2*x[3], 0, 0, 0], [2*x[0], 0, 2*x[2], 0, -2*x[4], 0, 0],
               [0, 2*x[1], 2*x[2], 0, 0, -2*x[5], 0], [2*x[0], 2*x[1], 2*x[2], 0, 0, 0, -2*x[6]]]]
        is_sing = x in singidx
        tang = {}
        for k in on:
            ns = nullspace_mod(Jx + Lfp[k], p)
            assert len(ns) == 2, ("curve not smooth at point?", names[k], x)
            tang[k] = rank_mod(ns, p)[1]
        for i1, i2 in itertools.combinations(on, 2):
            same = tang[i1] == tang[i2]
            if is_sing:
                val = 1 if same else 0
            else:
                val = 1 if not same else 2
                tangent_flags += same
            Gm[i1, i2] += val
            Gm[i2, i1] += val
    for k in range(NC):
        Gm[k, k] = 2 * curves[k][3] - 2 - curves[k][2]
    for j in range(NE):
        Gm[NC + j, NC + j] = -2
        for k in range(NC):
            if inc[k][j]:
                Gm[k, NC + j] = Gm[NC + j, k] = 1
    return Gm, len(pts), tangent_flags, ip, s2


# hyperplane sections
hyper = [a, b, c, d, e, f, g, a - b, a + b, a - c, a + c, b - c, b + c,
         a - I*d, a + I*d, b - I*d, b + I*d, c - I*d, c + I*d]


def in_span(form, forms):
    M1 = sp.Matrix([coeffs(fm) for fm in forms])
    M2 = sp.Matrix([coeffs(fm) for fm in forms + [form]])
    return M1.rank(simplify=True) == M2.rank(simplify=True)


hvecs = []
hyp_ok = True
for h in hyper:
    vec = [0] * N
    comps = [k for k in range(NC) if in_span(h, curves[k][1])]
    for k in comps:
        vec[k] = 1
    if sum(curves[k][2] for k in comps) != 16:
        hyp_ok = False
    for j in range(NE):
        nthru = sum(1 for k in comps if inc[k][j])
        if nthru % 2:
            hyp_ok = False
        vec[NC + j] = nthru // 2
    hvecs.append(vec)
check("each of the 19 hyperplanes a,b,c,d,e,f,g, a±b,a±c,b±c, a±id,b±id,c±id cuts S in listed curves "
      "of total degree 16, with an even number of components through each A1 point", hyp_ok)
check("every one of the 92 curves lies in one of these hyperplanes",
      all(any(hv[k] for hv in hvecs) for k in range(NC)))

results = {}
for p in (1009, 2521):
    Gm, npts, tflags, ip, s2 = intersection_matrix(p)
    results[p] = Gm
    Hv = np.array(hvecs, dtype=np.int64)
    degv = np.array(deg, dtype=np.int64)
    c1 = all(np.array_equal(Gm @ hv, degv) for hv in Hv)
    c2 = all(int(hv @ Gm @ hv) == 16 for hv in Hv)
    print(f"   p = {p}: |S(F_p)| = {npts}, tangential intersections at smooth points: {tflags}")
    check(f"p={p}: pi^*H . X = deg X for all 19 hyperplanes H and all 140 generators X", c1)
    check(f"p={p}: (pi^*H)^2 = 16 for all 19 hyperplanes", c2)
check("intersection matrices at p = 1009 and p = 2521 coincide", np.array_equal(results[1009], results[2521]))
Gm = results[1009]
vals = defaultdict(int)
for i1 in range(NC):
    for i2 in range(i1 + 1, NC):
        vals[(curves[i1][4] + curves[i2][4], int(Gm[i1, i2]))] += 1
print("   distribution of C~.D~ over pairs of families:", dict(sorted(vals.items())))

# ---------------------------------------------------------------- 4. the lattice
print("== 4. lattice ==")
Gp = pari.matrix(N, N, [int(x) for x in Gm.flatten()])
rk = int(pari.matrank(Gp))
check(f"rank of the 140 x 140 intersection matrix is 64 (got {rk})", rk == 64)
# choose 64 independent generators greedily
basis_idx = []
for k in range(N):
    trial = basis_idx + [k]
    sub = pari.matrix(len(trial), len(trial), [int(Gm[i, j]) for i in trial for j in trial])
    if int(pari.matrank(sub)) == len(trial):
        basis_idx = trial
    if len(basis_idx) == 64:
        break
GBB = pari.matrix(64, 64, [int(Gm[i, j]) for i in basis_idx for j in basis_idx])
GBall = pari.matrix(64, N, [int(Gm[i, j]) for i in basis_idx for j in range(N)])
Cco = pari.matsolve(GBB, GBall)                 # 64 x N rational: B-coordinates of all generators
den = int(pari.denominator(Cco))
W = pari.mathnf(Cco * den) / den                # basis of Lambda in B-coordinates (64 x 64)
check("HNF basis has full rank 64", int(pari.matrank(W)) == 64)
GL = pari.mattranspose(W) * GBB * W
disc = int(pari.matdet(GL))
print(f"   discriminant of Lambda = {disc} = {pari.factor(disc)}")
print(f"   signature: {pari.qfsign(GL)}")
Winv = pari.matsolve(W, pari.matid(64))
coordW = Winv * Cco                             # Lambda-coordinates of the 140 generators (integral)
check("all 140 generators have integral Lambda-coordinates", int(pari.denominator(coordW)) == 1)
egd = pari.matsnf(GL)
print(f"   discriminant group (elementary divisors of the Gram matrix): "
      f"{[int(x) for x in egd if int(x) != 1]}")
results_out = {"disc": disc}

# Galois action on generators
p0 = 1009
ip0 = int(sp.sqrt_mod(p0 - 1, p0)); s20 = int(sp.sqrt_mod(2, p0))


def key_forms(forms):
    return tuple(map(tuple, rank_mod([[to_fp(co, p0, ip0, s20) for co in coeffs(fm)] for fm in forms], p0)[1]))


ckey = {key_forms(cv[1]): k for k, cv in enumerate(curves)}
skey = {canon_fp([to_fp(t, p0, ip0, s20) for t in x], p0): j for j, x in enumerate(sing)}
conj = {"sigma": {I: -I}, "tau": {R2: -R2}}
perm = {}
for gname, rule in conj.items():
    pm = []
    for cv in curves:
        forms = [sp.expand(fm.xreplace(rule)) for fm in cv[1]]
        pm.append(ckey[key_forms(forms)])
    for x in sing:
        y = [sp.expand(t.xreplace(rule)) for t in x]
        pm.append(NC + skey[canon_fp([to_fp(t, p0, ip0, s20) for t in y], p0)])
    perm[gname] = pm
    check(f"{gname} permutes the 140 generators and preserves the intersection matrix",
          sorted(pm) == list(range(N)) and all(Gm[pm[i], pm[j]] == Gm[i, j] for i in range(N) for j in range(N)))


def tomat(A):
    A = np.asarray(A, dtype=object)
    return pari.matrix(A.shape[0], A.shape[1], [int(x) for x in A.flatten()])


def tonp(M):
    r, c = int(pari.matsize(M)[0]), int(pari.matsize(M)[1])
    return np.array([[int(M[i, j]) for j in range(c)] for i in range(r)], dtype=object)


coordW_np = tonp(coordW)                         # 64 x 140 integer


def action_matrix(pm):
    """Matrix of the permutation action on Lambda in the HNF basis: solve coordW . P = S . coordW."""
    img = coordW_np[:, pm]                       # column k = coordinates of g(X_k)
    # S . coordW = img; coordW has full row rank 64: S = img . coordW^+ (exact via pari)
    St = pari.matinverseimage(pari.mattranspose(tomat(coordW_np)), pari.mattranspose(tomat(img)))
    return tonp(pari.mattranspose(St))


Ssig = action_matrix(perm["sigma"])
Stau = action_matrix(perm["tau"])
Id = np.identity(64, dtype=object)
GLn = tonp(GL)
check("the action matrices are integral, satisfy S.coord = coord.P, are commuting involutions",
      np.array_equal(Ssig.dot(coordW_np), coordW_np[:, perm["sigma"]])
      and np.array_equal(Stau.dot(coordW_np), coordW_np[:, perm["tau"]])
      and np.array_equal(Ssig.dot(Ssig), Id) and np.array_equal(Stau.dot(Stau), Id)
      and np.array_equal(Ssig.dot(Stau), Stau.dot(Ssig)))
check("the action preserves the Gram matrix",
      np.array_equal(Ssig.T.dot(GLn).dot(Ssig), GLn) and np.array_equal(Stau.T.dot(GLn).dot(Stau), GLn))


def rank_np(A):
    return int(pari.matrank(tomat(A)))


for gname, Sg in (("sigma", Ssig), ("tau", Stau), ("sigma*tau", Ssig.dot(Stau))):
    print(f"   rank of Lambda^<{gname}> = {64 - rank_np(Sg - Id)}")
rkG = 64 - rank_np(np.vstack([Ssig - Id, Stau - Id]))
print(f"   rank of Lambda^G = rank Pic(S~_Q) = {rkG}")
results_out["rkG"] = rkG


# ---------------------------------------------------------------- 5. H^1
def H1(gens, Ib=None):
    """H^1(G, Lambda/<Ib>) for G = (Z/2)^k generated by commuting involutions `gens` (k = 1 or 2),
    acting on Lambda = Z^r; Ib = r x m integer matrix spanning a G-stable sublattice (or None).
    Cocycles are determined by x_g = f(g) for the generators g; the conditions are
    (1+g) x_g = 0 and (1-h) x_g = (1-g) x_h, all modulo <Ib>; coboundaries ((g-1)m)_g + <Ib>^k.
    Returns the elementary divisors != 1 of H^1 (0 would mean a free part)."""
    r = gens[0].shape[0]
    k = len(gens)
    Idr = np.identity(r, dtype=object)
    rows = []
    for i, gi in enumerate(gens):
        row = [np.zeros((r, r), dtype=object)] * k
        row = list(row); row[i] = Idr + gi
        rows.append(np.hstack(row))
    for i, j in itertools.combinations(range(k), 2):
        row = [np.zeros((r, r), dtype=object)] * k
        row = list(row); row[i] = Idr - gens[j]; row[j] = -(Idr - gens[i])
        rows.append(np.hstack(row))
    M = np.vstack(rows)
    nrow_blocks = len(rows)
    m = 0 if Ib is None else Ib.shape[1]
    if m:
        Ibig = np.zeros((r * nrow_blocks, m * nrow_blocks), dtype=object)
        for t in range(nrow_blocks):
            Ibig[t*r:(t+1)*r, t*m:(t+1)*m] = Ib
        K0 = tonp(pari.matkerint(tomat(np.hstack([M, -Ibig]))))[: k * r, :]
        K = tonp(pari.mathnf(tomat(K0)))
    else:
        K = tonp(pari.matkerint(tomat(M)))
    den = [np.vstack([g - Idr for g in gens])]
    if m:
        for t in range(k):
            blk = np.zeros((k * r, m), dtype=object)
            blk[t*r:(t+1)*r, :] = Ib
            den.append(blk)
    Dm = np.hstack(den)
    X = pari.matinverseimage(tomat(K), tomat(Dm))
    assert int(pari.matsize(X)[1]) == Dm.shape[1] and int(pari.denominator(X)) == 1
    snf = [int(x) for x in pari.matsnf(X)]
    snf += [0] * (K.shape[1] - len(snf))
    return sorted(x for x in snf if x != 1)


print("== 5. H^1(G, Pic S~) ==")
h1 = H1([Ssig, Stau])
results_out["H1"] = h1
print(f"   H^1(G, Pic S~_Qbar) elementary divisors: {h1}   (order {int(np.prod(h1)) if h1 else 1})")
check("H^1(G, Pic S~) is finite", 0 not in h1)
for gname, Sg in (("<sigma>  (base field Q(sqrt2))", Ssig), ("<tau>  (base field Q(i))", Stau),
                  ("<sigma tau>  (base field Q(sqrt-2))", Ssig.dot(Stau))):
    print(f"   H^1({gname}, Pic S~) : {H1([Sg])}")

# ---------------------------------------------------------------- 6. U = S~ - D_triv
print("== 6. open surface U = S~ - {abc = 0} ==")
Didx = [k for k in range(NC) if curves[k][4] == "A"] + list(range(NC, N))
check("D_triv has 72 components: 24 conics + 48 exceptional curves (all A1 points lie over abc = 0)",
      len(Didx) == 72 and all(sum(1 for t in x[:3] if t == 0) >= 1 for x in sing))
check("D_triv is Galois stable", all(perm[gn][k] in Didx for gn in perm for k in Didx))
Dnp = coordW_np[:, Didx]
rD = rank_np(Dnp)
print(f"   rank <D_triv> in Pic S~ = {rD};  rank of units O(U_bar)^*/Qbar^* = {72 - rD};  "
      f"rank Pic U_bar = {64 - rD}")
snfD = [int(x) for x in pari.matsnf(tomat(Dnp))]
tors = sorted(x for x in snfD if x not in (0, 1))
print(f"   torsion of Pic(U_bar) = Lambda/<D_triv> : {tors if tors else 'trivial'}")
results_out["picU_tors"] = tors
Ib = tonp(pari.mathnf(tomat(Dnp)))
h1U = H1([Ssig, Stau], Ib)
results_out["H1U"] = h1U
print(f"   H^1(G, Pic U_bar) elementary divisors: {h1U}")
for gname, Sg in (("<sigma>", Ssig), ("<tau>", Stau), ("<sigma tau>", Ssig.dot(Stau))):
    print(f"   H^1({gname}, Pic U_bar) : {H1([Sg], Ib)}")
# units: kernel of Z^72 -> Lambda with the permutation action of G on the 72 components
Kun = tonp(pari.matkerint(tomat(Dnp)))
print(f"   unit lattice O(U_bar)^*/Qbar^* has rank {Kun.shape[1]}")
# explicit 2-torsion of Pic(U_bar): v in Z^72 with sum v_i D_i in 2 Lambda but v not = 0 mod (2, units)
# i.e. the F_2-space { v mod 2 : D.v in 2 Lambda } / { div(u) mod 2 }.  Each class gives a double cover of
# S~ branched exactly along sum_{v_i odd} D_i, i.e. etale over U.
Dm2 = tomat(Dnp)
# solve D.v = 2 x over Z: kernel of [D | -2 I]
Kv = tonp(pari.matkerint(pari.matconcat([Dm2, -2 * pari.matid(64)])))[:72, :]
Vsp = {tuple(int(x) % 2 for x in Kv[:, j]) for j in range(Kv.shape[1])}


def f2_basis(vecs):
    """echelon basis over F2 (dict: leading bit -> fully reduced vector)."""
    piv = {}
    for v in vecs:
        x = v if isinstance(v, int) else int("".join(map(str, v)), 2)
        for lb in sorted(piv, reverse=True):
            if x >> lb & 1:
                x ^= piv[lb]
        if x:
            lb = x.bit_length() - 1
            for k2 in list(piv):
                if piv[k2] >> lb & 1:
                    piv[k2] ^= x
            piv[lb] = x
    return piv


def f2_reduce(x, piv):
    for lb in sorted(piv, reverse=True):
        if x >> lb & 1:
            x ^= piv[lb]
    return x


allp = f2_basis(Vsp)
units_mod2 = {tuple(int(x) % 2 for x in Kun[:, j]) for j in range(Kun.shape[1])}
unip = f2_basis(units_mod2)
rk_all, rk_units = len(allp), len(unip)
print(f"   F2-dim of {{v mod 2 : D.v in 2 Pic}} = {rk_all};  of units mod 2 = {rk_units};  "
      f"quotient = {rk_all - rk_units}  (= dim Pic(U_bar)[2])")
check("H^1_et(U_bar, mu_2) = (units/2) + Pic[2] has F2-dimension 14 + 2 = 16 (branch data count)",
      rk_all == 16 and rk_units == 14 and all(f2_reduce(u, allp) == 0 for u in unip.values()))
# minimal-weight representatives of the 3 nonzero cosets of Pic[2] = (Z/2)^2 modulo unit divisors
Dnames = [names[k] for k in Didx]
allb = list(allp.values())
best = {}
for mask in range(1, 1 << len(allb)):
    x = 0
    for j in range(len(allb)):
        if mask >> j & 1:
            x ^= allb[j]
    key = f2_reduce(x, unip)
    if key == 0:
        continue
    w = bin(x).count("1")
    if key not in best or w < best[key][0]:
        best[key] = (w, x)
check("there are exactly 3 nonzero classes of Pic(U_bar)[2] modulo unit divisors", len(best) == 3)
for key, (w, x) in sorted(best.items(), key=lambda t: t[1][0]):
    bits = bin(x)[2:].zfill(72)
    support = [Dnames[i] for i in range(72) if bits[i] == "1"]
    print(f"   Pic[2] class: minimal odd branch locus has {w} components: {support}")
# odd supports of a basis of the units, for comparison
print("   odd supports of unit divisors (sizes):",
      sorted(sum(int(x) % 2 for x in Kun[:, j]) for j in range(Kun.shape[1])))
# the smooth locus S^sm = S~ - (48 E_x):  Cl(S_bar) = Pic(S^sm_bar) = Lambda / <E_x>;  O(S^sm)^* = constants,
# so H^1_et(S^sm_bar, mu_2) = Cl(S_bar)[2] = quasi-etale double covers of S
print("== 7. smooth locus S^sm = S~ - exceptional curves:  Cl(S_bar) = Lambda/<E_x> ==")
Enp = coordW_np[:, list(range(NC, N))]
check("the 48 E_x are independent in Lambda (rank 48)", rank_np(Enp) == 48)
snfE = [int(x) for x in pari.matsnf(tomat(Enp))]
torsE = sorted(x for x in snfE if x not in (0, 1))
print(f"   Cl(S_bar) = Lambda/<E_x> = Z^{64 - 48} + torsion {torsE if torsE else 'trivial'}")
results_out["ClS_tors"] = torsE
IbE = tonp(pari.mathnf(tomat(Enp)))
h1E = H1([Ssig, Stau], IbE)
results_out["H1ClS"] = h1E
print(f"   H^1(G, Cl(S_bar)) elementary divisors: {h1E}")
print("   results:", results_out)
# ---------------------------------------------------------------- dump for scripts 11, 12
import json, os
dump = {
    "vars": [str(v) for v in V],
    "curves": [{"name": cv[0], "forms": [str(fm) for fm in cv[1]], "deg": cv[2], "genus": cv[3],
                "family": cv[4]} for cv in curves],
    "nodes": [[str(t) for t in x] for x in sing],
    "gram": [[int(x) for x in row] for row in Gm],
    "coordW": [[int(x) for x in row] for row in coordW_np],
    "gramW": [[int(x) for x in row] for row in GLn],
    "sigma": [[int(x) for x in row] for row in Ssig],
    "tau": [[int(x) for x in row] for row in Stau],
    "perm_sigma": [int(x) for x in perm["sigma"]],
    "perm_tau": [int(x) for x in perm["tau"]],
    "D_triv": [int(x) for x in Didx],
}
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "output", "10_lattice_data.json"), "w") as fh:
    json.dump(dump, fh)
print("   wrote output/10_lattice_data.json")
print("ALL PASS" if ok else "SOME FAILED")
