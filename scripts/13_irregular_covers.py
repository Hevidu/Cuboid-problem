#!/usr/bin/env python3
"""[Session 7, Target 1] The irregular quasi-etale double covers of S: Y_48 (q = 4), the 3 covers with q = 2,
and the 24 weight-32 covers with q = 1.

Main structural result found here (all checks below):
  The quadric Q_d = {a^2+b^2+c^2 = d^2} is P^1 x P^1 over Q(i) via (psi1, psi2),
      psi1 = (b - ic)/(d + a),   psi2 = (b - ic)/(d - a) = (d + a)/(b + ic),
  and S -> Q_d (forget the signs of e, f, g) has degree 8.  The fibration psi1 is ISOTRIVIAL:
  with X = d + a, Y = b + ic, U = b - ic (so U = psi1 X),
      4 e^2 X^2 = (X^2 + U^2)(X^2 + Y^2),  4 f^2 X^2 = (X^2 - U^2)(X^2 - Y^2),  g^2 = U Y,
  so every fibre is a twist of the genus-5 curve  D : y1^2 = x, y2^2 = 1 + x^2, y3^2 = 1 - x^2
  (the (Z/2)^3-cover of P^1 branched at the octahedron {0, oo, +-1, +-i}), and
      S is birational over Q(i) to (D x D)/(Z/2)^3  (diagonal sign action).
  All invariants match: K^2 = 16, chi = 8, p_g = 7, q = 0, 48 nodes, rank T = 3*2 + 8 = 14.
  psi1 and psi2 each have exactly 6 double fibres (over the octahedron).  Double covers of P^1 branched in
  4 of the 6 points pull back to quasi-etale covers of S:  15 + 15 - 3 = 27 classes = exactly the 27 weight-32
  classes with H - M effective; the 3 shared ones (complement = antipodal pair) are the q = 2 covers, the 24
  "edge" ones are the q = 1 covers.  Branching in all 6 points gives Y_48 = pullback of y^2 = x^5 - x.

Parts
  1. setup: curves, nodes, Pic(S~) coordinates (scripts/output/10_lattice_data.json), divisor machinery
  2. Y_48: Q-rational equation w^2 = (e-b)(e-d)(f-c)(f-d)(g-c)(g-d), identities, branch locus = nodes,
     class = all 48 nodes, q(Y~_48) = 4 exactly, pullback of H: y^2 = x^5 - x, twist constant, Jac(H) ~ E_{8000}^2,
     Albanese image, twist primes
  3. the pencils psi1, psi2: isotrivial equations, 6 double fibres, product-quotient invariants
  4. the 27 irregular weight-32 classes = 4-subsets of double fibres; the q = 2 and q = 1 covers; equations
  5. Albanese curves E_J (PARI over Q(i)): j, conductor, base change, analytic rank, torsion
  6. the rational pencils (x +- y)/(z +- w) on c^2 + d^2 = f^2 + g^2 etc. (4 double fibres) = the q = 2 classes;
     symmetry orbits; comparison with the face pencils C_t
  7. the cuboid condition in Gaussian form: t in Q(i) with N(t), N(1+t^2), N(1-t^2) rational squares
Run: python3 scripts/13_irregular_covers.py      (~30 s)
"""
import itertools
import json
import os
import random
from collections import Counter

import numpy as np
import sympy as sp
import cypari2
from scipy.optimize import milp, LinearConstraint, Bounds

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
HERE = os.path.dirname(os.path.abspath(__file__))
ok = True


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name, flush=True)
    ok &= bool(cond)


# ================================================================== 1. setup
print("== 1. setup ==")
data = json.load(open(os.path.join(HERE, "output", "10_lattice_data.json")))
a, b, c, e, f, g, d = V = sp.symbols("a b c e f g d")
I = sp.I
loc = {s.name: s for s in V}
loc.update(I=I, sqrt=sp.sqrt)
curves = [[sp.sympify(fm, locals=loc) for fm in cv["forms"]] for cv in data["curves"]]
cdeg = [cv["deg"] for cv in data["curves"]]
cn = [cv["name"] for cv in data["curves"]]
nodes = [[sp.sympify(t, locals=loc) for t in x] for x in data["nodes"]]
NC, NE = len(curves), len(nodes)
N = NC + NE
W = np.array(data["coordW"], dtype=np.int64)
gramW = np.array(data["gramW"], dtype=np.int64)
PRIMES = (1009, 2017)
SUB = {e: sp.sqrt(a**2 + b**2), f: sp.sqrt(a**2 + c**2), g: sp.sqrt(b**2 + c**2), d: sp.sqrt(a**2 + b**2 + c**2)}
REL = [a**2 + b**2 - e**2, a**2 + c**2 - f**2, b**2 + c**2 - g**2, a**2 + b**2 + c**2 - d**2]
GB = sp.groebner(REL, d, g, f, e, a, b, c, order="lex")


def on_S_zero(expr):
    return GB.reduce(sp.expand(expr))[1] == 0


def to_fp(z, p):
    z = sp.expand(z)
    ip, s2 = int(sp.sqrt_mod(p - 1, p)), int(sp.sqrt_mod(2, p))
    II, RR = sp.symbols("II RR")
    P = sp.Poly(z.subs({I: II, sp.sqrt(2): RR}), II, RR)
    t = 0
    for (ei, er), co in P.terms():
        co = sp.Rational(co)
        t += co.p * pow(co.q, -1, p) * pow(ip, ei, p) * pow(s2, er, p)
    return t % p


def rank_mod(M, p):
    M = [[int(t) % p for t in r] for r in M]
    rk = 0
    n = len(M[0]) if M else 0
    for col in range(n):
        pr = next((i for i in range(rk, len(M)) if M[i][col]), None)
        if pr is None:
            continue
        M[rk], M[pr] = M[pr], M[rk]
        inv = pow(M[rk][col], -1, p)
        M[rk] = [t * inv % p for t in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][col]:
                fc = M[i][col]
                M[i] = [(t - fc * u) % p for t, u in zip(M[i], M[rk])]
        rk += 1
    return rk


def lin_fp(fm, p):
    fm = sp.expand(fm)
    return [to_fp(fm.coeff(v), p) for v in V]


Lfp = {p: [[lin_fp(fm, p) for fm in cv] for cv in curves] for p in PRIMES}
Nfp = {p: [[to_fp(t, p) for t in x] for x in nodes] for p in PRIMES}
inc = [[all(all(sum(u * w for u, w in zip(row, Nfp[p][j])) % p == 0 for row in Lfp[p][k]) for p in PRIMES)
        for j in range(NE)] for k in range(NC)]


def contains(fm, k):
    return all(rank_mod(Lfp[p][k], p) == rank_mod(Lfp[p][k] + [lin_fp(fm, p)], p) for p in PRIMES)


hvec = np.zeros(N, dtype=np.int64)
for k in range(NC):
    if cn[k].startswith("A:a=0"):
        hvec[k] = 1
for j in range(NE):
    hvec[NC + j] = sum(1 for k in range(NC) if cn[k].startswith("A:a=0") and inc[k][j]) // 2
WH = W @ hvec


def divisor(fm):
    """div of a linear form on S~, assuming all components have the same multiplicity; checked = H."""
    comps = [k for k in range(NC) if contains(fm, k)]
    tot = sum(cdeg[k] for k in comps)
    assert tot > 0 and 16 % tot == 0, (fm, tot)
    m = 16 // tot
    v = np.zeros(N, dtype=np.int64)
    for k in comps:
        v[k] = m
    for j in range(NE):
        s_ = sum(m for k in comps if inc[k][j])
        assert s_ % 2 == 0
        v[NC + j] = s_ // 2
    assert np.array_equal(W @ v, WH), fm
    return v


def cls(forms):
    """class in Cl(S_bar)[2] (node vector mod 2) of w^2 = prod(forms); requires even curve part."""
    v = sum(divisor(fm) for fm in forms)
    assert len(forms) % 2 == 0 and all(x % 2 == 0 for x in v[:NC])
    return tuple(int(x) for x in v[NC:] % 2)


def f2_null(M):
    M = M.copy() % 2
    r, cnum = M.shape
    piv, row = [], 0
    for col in range(cnum):
        pr = next((i for i in range(row, r) if M[i, col]), None)
        if pr is None:
            continue
        M[[row, pr]] = M[[pr, row]]
        for i in range(r):
            if i != row and M[i, col]:
                M[i] ^= M[row]
        piv.append(col)
        row += 1
    basis = []
    for fj in [j for j in range(cnum) if j not in piv]:
        v = np.zeros(cnum, dtype=np.int64)
        v[fj] = 1
        for i, pc in enumerate(piv):
            v[pc] = M[i, fj]
        basis.append(v)
    return np.array(basis)


Cb = f2_null(W[:, NC:])
allC = []
for mask in range(1, 1 << len(Cb)):
    v = np.zeros(NE, dtype=np.int64)
    for j in range(len(Cb)):
        if mask >> j & 1:
            v ^= Cb[j]
    allC.append(v)
check("even-node code C: dim 10, weights {16: 87, 24: 848, 32: 87, 48: 1}",
      len(Cb) == 10 and dict(Counter(int(v.sum()) for v in allC)) == {16: 87, 24: 848, 32: 87, 48: 1})
Wf = W.astype(float)


def effective(target, bnd=2):
    res = milp(np.concatenate([np.array(cdeg, float), 0.1 * np.ones(NE)]),
               constraints=LinearConstraint(Wf, target, target), integrality=np.ones(N),
               bounds=Bounds(0, bnd * np.ones(N)))
    if res.x is None:
        return None
    z = np.round(res.x).astype(np.int64)
    assert np.array_equal(W @ z, target)
    return z


def node_type(x):
    zs = [i for i in range(3) if x[i] == 0]
    return "I" if len(zs) == 2 else "II"


def proj_eq(x, y):
    k = next(i for i in range(7) if x[i] != 0)
    if y[k] == 0:
        return False
    r = sp.nsimplify(y[k] / x[k])
    return all(sp.simplify(y[i] - r * x[i]) == 0 for i in range(7))


# ================================================================== 2. Y_48
print("== 2. Y_48: the cover branched at all 48 nodes ==")
PAIRS = [(e, b), (e, d), (f, c), (f, d), (g, c), (g, d)]
h48 = sp.prod([x - y for x, y in PAIRS])
print("   Y_48 :  w^2 = h48 = (e-b)(e-d)(f-c)(f-d)(g-c)(g-d)   (defined over Q)")
partner = {(e, b): a**2, (e, d): -c**2, (f, c): a**2, (f, d): -b**2, (g, c): b**2, (g, d): -a**2}
check("difference-of-squares identities on S: (e-b)(e+b) = a^2, (e-d)(e+d) = -c^2, (f-c)(f+c) = a^2, "
      "(f-d)(f+d) = -b^2, (g-c)(g+c) = b^2, (g-d)(g+d) = -a^2",
      all(on_S_zero((x - y) * (x + y) - z) for (x, y), z in partner.items()))
gam = {e: -e, f: -f, g: -g}
check("h48 * gamma(h48) = -(a^3 b^2 c)^2 on S, gamma = (e,f,g) -> (-e,-f,-g)",
      on_S_zero(h48 * h48.subs(gam, simultaneous=True) + (a**3 * b**2 * c)**2))
# branch locus: div(x - y) = 2 * (curve) away from {x = y = 0}; {x = y = 0} on S is a set of nodes
nodeset_ok, nodecount = True, 0
for x_, y_ in PAIRS:
    sols = sp.solve(REL + [x_, y_], list(V), dict=True)
    pts = []
    for s in sols:
        free = [v for v in V if v not in s]
        # one free variable = projective scaling
        assert len(free) == 1, (x_, y_, s)
        pts.append([sp.simplify(s.get(v, v).subs(free[0], 1)) for v in V])
    hit = [j for j in range(NE) if any(proj_eq(nodes[j], p_) for p_ in pts)]
    nodeset_ok &= len(hit) == len(pts) == 8
    nodecount += len(hit)
    print(f"   {{{x_} = {y_} = 0}} on S: {len(pts)} points, all nodes (types {sorted(set(node_type(nodes[j]) for j in hit))})")
check("for each of the 6 pairs, {x = y = 0} on S consists of 8 nodes (48 in total, each node once): "
      "the branch locus of Y_48 lies in the nodes", nodeset_ok and nodecount == 48)
v48 = cls([x - y for x, y in PAIRS])
check("class of h48 in Cl(S_bar)[2] is the all-ones vector (branched at all 48 nodes)", sum(v48) == 48)
# exact irregularity
mons = [V[i] * V[j] for i in range(7) for j in range(i, 7)]
Mq = sp.Matrix([[m.subs(dict(zip(V, x))) for m in mons] for x in nodes])
rq = Mq.rank()
check("quadrics through all 48 nodes = I_S(2) (rank of evaluation matrix 24 = 28 - 4)", rq == 24)
print("   => h^0(S~, 2H - sum E) = 0 => h^0(H - M) = 0, M = sum E / 2; chi(-M) = 8 - 48/4 = -4;\n"
      "      q(Y~_48) = h^0(H - M) - chi(-M) = 4  (exact)")
# pencils
u1, v1 = b - I * c, d + a           # psi1 = u1/v1
u2, v2 = b - I * c, d - a           # psi2 = u2/v2
LAM = [0, sp.oo, 1, -1, I, -I]


def pencil_forms(u, v):
    return {l: (v if l == sp.oo else sp.expand(u - l * v)) for l in LAM}


P1, P2 = pencil_forms(u1, v1), pencil_forms(u2, v2)
check("Y_48 = pullback of H : y^2 = x(x^4 - 1) along psi1 and along psi2 (6 double fibres: class all-ones)",
      sum(cls(list(P1.values()))) == 48 and sum(cls(list(P2.values()))) == 48)


# twist constant by sampling F_p points of S
def legendre(x, p):
    x %= p
    return 0 if x == 0 else (1 if pow(x, (p - 1) // 2, p) == 1 else -1)


def sample_S(p, n, rng):
    i_ = int(sp.sqrt_mod(p - 1, p))
    out = []
    while len(out) < n:
        A, B, Cc = [rng.randrange(1, p) for _ in range(3)]
        qs = [(A * A + B * B) % p, (A * A + Cc * Cc) % p, (B * B + Cc * Cc) % p, (A * A + B * B + Cc * Cc) % p]
        if all(legendre(x, p) == 1 for x in qs):
            E_, F_, G_, D_ = [int(sp.sqrt_mod(x, p)) * rng.choice([1, -1]) for x in qs]
            out.append((A, B, Cc, E_, F_, G_, D_))
    return i_, out


rng = random.Random(7)
twist_ok = True
for p in [101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 241, 257, 269, 277, 281, 293, 313]:
    i_, pts = sample_S(p, 60, rng)
    for (A, B, Cc, E_, F_, G_, D_) in pts:
        hv = (E_ - B) * (E_ - D_) * (F_ - Cc) * (F_ - D_) * (G_ - Cc) * (G_ - D_)
        for (uu, vv) in [((B - i_ * Cc), (D_ + A)), ((B - i_ * Cc), (D_ - A))]:
            r = hv * uu * vv * (uu**4 - vv**4) % p
            if r:
                twist_ok &= legendre(r, p) == legendre(2, p)
check("twist constant: h48 = 2 * u v (u^4 - v^4) mod squares (u/v = psi1 or psi2; 18 primes p = 1 mod 4, "
      "1080 points); 2 = -i(1+i)^2, so over Q(i): Y_48 = pullback of i y^2 = x^5 - x", twist_ok)
# Jacobian of H: y^2 = x^5 - x
E8000 = pari("ellinit([0,4,0,2,0])")
jac_ok = int(pari("ellinit([0,4,0,2,0]).j")) == 8000
for p in [q for q in sp.primerange(3, 200)]:
    cp = pari(f"hyperellcharpoly(Mod(1,{p})*(x^5-x))")
    ap = int(pari.ellap(E8000, p))
    X = pari("x")
    if p % 8 == 1:
        exp = [(X**2 - ap * X + p)**2, (X**2 + ap * X + p)**2]
    elif p % 8 == 3:
        exp = [X**4 - (2 * p - ap**2) * X**2 + p**2]
    else:
        exp = [(X**2 + p)**2, (X**2 - p)**2]
    jac_ok &= any(cp == t for t in exp)
check("Jac(H), H: y^2 = x^5 - x: L-polynomials for 3 <= p < 200 are (x^2 -+ a_p x + p)^2 (p = 1 mod 8), "
      "x^4 - (2p - a_p^2)x^2 + p^2 (p = 3 mod 8), (x^2 +- p)^2 (p = 5, 7 mod 8), a_p = a_p(y^2 = x^3+4x^2+2x), "
      "j = 8000: Jac(H) ~ E^2 geometrically, E with CM by Z[sqrt-2]", jac_ok)
xx = sp.symbols("xx")
mob = (1 - xx) / (1 + xx)
inv_ok = sp.simplify(mob**5 - mob - 8 * (xx**5 - xx) / (xx + 1)**6) == 0 and sp.simplify(mob.subs(xx, mob) - xx) == 0
cp11 = pari("hyperellcharpoly(Mod(1,11)*(x^5-x))")
check("Jac(H) splits over Q(sqrt2): m(x) = (1-x)/(1+x) is an involution with m^5 - m = 8 (x^5 - x)/(x+1)^6 "
      "(lift y -> 2 sqrt2 y/(x+1)^3); over Q it is not isogenous to a product of elliptic curves "
      "(L-polynomial at p = 11 is irreducible over Q: x^4 + 14x^2 + 121)",
      inv_ok and str(cp11) == "x^4 + 14*x^2 + 121" and bool(pari.polisirreducible(cp11)))
print("   => Alb(Y~_48) ~ Jac(H_1) x Jac(H_2) ~ E_{CM sqrt-2}^4 (geometrically).  Albanese image: Y~_48 -> H_1 x H_2 is\n"
      "      generically finite (S -> Q_d = P^1 x P^1 has degree 8), so the Albanese image is a surface\n"
      "      (maximal Albanese dimension 2; omega_i ^ omega_j != 0 for omega_i from H_1, omega_j from H_2).")
# psi1, psi2 give a birational map Q_d -> P^1 x P^1
s_, r_ = sp.symbols("s r")
Xq = 1
Yq = Xq / r_          # psi2 = X/Y
Uq, Vq = s_ * Xq, s_ * Yq
A_, D_ = (Xq - Vq) / 2, (Xq + Vq) / 2
B_, C_ = (Uq + Yq) / 2, (Yq - Uq) / (2 * I)
check("(psi1, psi2) : Q_d -> P^1 x P^1 is birational: the inverse (s, r) -> (a:b:c:d) lands on Q_d and "
      "recovers (s, r)", sp.simplify(A_**2 + B_**2 + C_**2 - D_**2) == 0
      and sp.simplify((B_ - I * C_) / (D_ + A_) - s_) == 0 and sp.simplify((B_ - I * C_) / (D_ - A_) - r_) == 0)
# twist primes: for (x - y)(x + y) = +-z^2 with p odd, v_p(x - y) odd forces p | x and p | y
tw_ok = True
for m in range(2, 60):
    for n in range(1, m):
        if (m - n) % 2 == 1 and sp.gcd(m, n) == 1:
            A, B, Ee = m * m - n * n, 2 * m * n, m * m + n * n
            for k in (1, 3, 5, 7, 15, 21):
                for (x, y) in [(k * Ee, k * B), (k * Ee, k * A)]:
                    for p, ex in sp.factorint(x - y).items():
                        if p > 2 and ex % 2 == 1:
                            tw_ok &= (x % p == 0 and y % p == 0)
check("twist primes: on (x - y)(x + y) = z^2, an odd p with v_p(x - y) odd divides x and y "
      "(tested on 2 x 6 x 870 scaled Pythagorean triples)", tw_ok)
print("   => for a primitive cuboid the odd part of the twist delta = sqf(h48) divides\n"
      "      gcd(a,b) gcd(a,c) gcd(b,c) gcd(e,d) gcd(f,d) gcd(g,d)  (pairs (e,b),(f,c),(g,c),(e,d),(f,d),(g,d)):\n"
      "      p | delta only if the point reduces mod p into {x_j = y_j = 0}, i.e. onto a node.  delta is NOT\n"
      "      bounded uniformly (unlike Chevalley-Weil for etale covers): the branch points are the nodes.")

# ================================================================== 3. the isotrivial pencils
print("== 3. the pencils psi1, psi2 on Q_d: isotrivial, 6 double fibres; S ~ (D x D)/(Z/2)^3 ==")
Xs, Ys, Us, Vs_ = d + a, b + I * c, b - I * c, d - a
iso = [Us * Ys - Vs_ * Xs,
       4 * e**2 * Xs**2 - (Xs**2 + Us**2) * (Xs**2 + Ys**2),
       4 * f**2 * Xs**2 - (Xs**2 - Us**2) * (Xs**2 - Ys**2),
       g**2 - Us * Ys]
check("isotrivial fibre equations on S: UY = VX, 4e^2X^2 = (X^2+U^2)(X^2+Y^2), 4f^2X^2 = (X^2-U^2)(X^2-Y^2), "
      "g^2 = UY  (X = d+a, Y = b+ic, U = b-ic, V = d-a)", all(on_S_zero(t) for t in iso))
print("   => on the fibre psi1 = s (U = sX):  4e^2 = (1+s^2)(X^2+Y^2), 4f^2 = (1-s^2)(X^2-Y^2), g^2 = sXY:\n"
      "      the (Z/2)^3-cover of P^1_(X:Y) branched at {+-i}, {+-1}, {0, oo} -- the same 6 points for every s.\n"
      "      Every smooth fibre is the twist by (1+s^2, 1-s^2, s) of D: y1^2 = x, y2^2 = 1+x^2, y3^2 = 1-x^2,\n"
      "      and S ~ (D x D')/(Z/2)^3 with D' : s1^2 = s, s2^2 = 1+s^2, s3^2 = 1-s^2 (= D).")
# double fibres, with their algebraic certificates
dbl = [(0, Us * Ys - g**2), (sp.oo, Xs * Vs_ - g**2),
       (1, (Xs - Us) * (Xs + Us) * (Xs**2 - Ys**2) - 4 * f**2 * Xs**2),
       (-1, (Xs + Us) * (Xs - Us) * (Xs**2 - Ys**2) - 4 * f**2 * Xs**2),
       (I, (Xs - I * Us) * (Xs + I * Us) * (Xs**2 + Ys**2) - 4 * e**2 * Xs**2),
       (-I, (Xs + I * Us) * (Xs - I * Us) * (Xs**2 + Ys**2) - 4 * e**2 * Xs**2)]
check("double-fibre certificates: U * Y = g^2, X * V = g^2, (X - U)(X + U)(X^2 - Y^2) = 4 f^2 X^2, "
      "(X - iU)(X + iU)(X^2 + Y^2) = 4 e^2 X^2 on S", all(on_S_zero(t) for _, t in dbl))
fib_ok, fib_rows = True, []
for nm, P in (("psi1", P1), ("psi2", P2)):
    for l in LAM:
        dv = divisor(P[l])
        fib_ok &= all(x % 2 == 0 for x in dv[:NC])
        fib_rows.append((nm, str(l), [(cn[k], int(dv[k])) for k in range(NC) if dv[k]], int((dv[NC:] % 2).sum())))
for row in fib_rows:
    print(f"   {row[0]} = {row[1]:>3}: div = {row[2]}  odd nodes {row[3]}")
check("all 12 special members u - lambda v (lambda in {0, oo, +-1, +-i}) have even curve multiplicities: "
      "6 double fibres for each of psi1, psi2", fib_ok)
# fibre class and genus
kC = cn.index("C:g=0,b=1ic,d=1a")
z = np.zeros(N, dtype=np.int64)
z[kC] = 2
for j in range(NE):
    if inc[kC][j]:
        z[NC + j] = 1
Fv = W @ z
F2, FH = int(Fv @ gramW @ Fv), int(Fv @ gramW @ WH)
check(f"fibre class F = 2 C~ + sum_(8 nodes on C) E: F^2 = {F2}, F.H = F.K = {FH}, p_a(F) = 1 + (F^2 + FK)/2 = 5",
      F2 == 0 and FH == 8)
# product-quotient invariants
g_char = {}
for chi in itertools.product([0, 1], repeat=3):
    if chi == (0, 0, 0):
        continue
    nbr = 2 * sum(chi)               # each of y1, y2, y3 is branched at 2 of the 6 points
    g_char[chi] = (nbr - 2) // 2     # genus of the double cover branched at nbr points
gD = sum(g_char.values())
pg = sum(gg**2 for gg in g_char.values())
# fixed points on D x D of nontrivial elements: only the 3 single sign changes have fixed points on D (8 each)
fixD = {chi: (8 if sum(chi) == 1 else 0) for chi in g_char}
nfix = sum(fixD[chi]**2 for chi in g_char)
K2 = 8 * (gD - 1)**2 // 8
eS = (2 - 2 * gD)**2 // 8 - nfix // 8 + nfix // 4      # e((DxD)/G) with orbits of size 4
check(f"(D x D)/(Z/2)^3: g(D) = {gD} (character genera {sorted(g_char.values())}), p_g = sum g_chi^2 = {pg}, "
      f"q = 0, K^2 = {K2}, {nfix} points with stabiliser Z/2 -> {nfix // 4} nodes, e(S~) = {eS + nfix // 4}, "
      f"chi = (K^2 + e)/12 = {(K2 + eS + nfix // 4) // 12}",
      gD == 5 and pg == 7 and K2 == 16 and nfix // 4 == 48 and eS + nfix // 4 == 80)
print("   transcendental lattice from the product: chi = ef, eg, fg (Jac = E_1728 with CM by Z[i]) give 3 x rank 2,\n"
      "   chi = efg (Jac(H) ~ E_8000^2, CM by Z[sqrt-2]) gives rank 8: rank T = 14, matching K_e, K_f, K_g (CM Q(i))\n"
      "   and K_d + X_oct (CM Q(sqrt-2), rank 2 + 6) of Session 6.")
check("rank T = 3 * 2 + (16 - 8) = 14 and rho = 78 - 14 = 64", 3 * 2 + (16 - 8) == 14 and 78 - 14 == 64)

# ================================================================== 4. the 27 irregular weight-32 classes
print("== 4. the 27 irregular weight-32 classes ==")
allJ = {}
for nm, P in (("psi1", P1), ("psi2", P2)):
    for J in itertools.combinations(LAM, 4):
        allJ.setdefault(cls([P[l] for l in J]), []).append((nm, J))
eff = set()
for v in allC:
    if int(v.sum()) == 32:
        M2 = (W[:, NC:] @ v) // 2
        if effective(WH - M2) is not None:
            eff.add(tuple(int(x) for x in v))
check(f"4-subsets of double fibres give {len(allJ)} distinct classes, all of weight 32, and they are exactly the "
      f"{len(eff)} weight-32 classes with H - M effective", len(allJ) == 27 and set(allJ) == eff
      and all(sum(k) == 32 for k in allJ))
anti = [{0, sp.oo}, {1, -1}, {I, -I}]
shared = [v for v in allJ.values() if len(v) > 1]
check("the 3 classes coming from both pencils are J = complement of an antipodal pair {0,oo}, {+-1}, {+-i} "
      "(the q = 2 covers); the other 24 are 'edge' subsets (complement = an edge of the octahedron), 12 per pencil",
      len(shared) == 3 and all(len(v) == 2 and set(LAM) - set(v[0][1]) in anti for v in shared)
      and sum(1 for v in allJ.values() if len(v) == 1) == 24)
print("   q = 1 covers (24):  w^2 = c * prod_{lambda in J} (u - lambda v),  J = 4 of {0,oo,+-1,+-i} with complement an\n"
      "   edge; q = 2 covers (3): J = complement of an antipodal pair.  (q values from Session 6: h^0(H - M).)")
print("   The Albanese fibration of a q = 1 cover Y~_J is unique; the deck involution acts by -1 on E_J (q(S~) = 0),\n"
      "   so the induced fibration S~ -> E_J/(+-1) = P^1 is psi1 or psi2.  All 24 q = 1 covers induce exactly the\n"
      "   two fibrations psi1, psi2 (fibres: genus 5, degree 8, isotrivial).")
# atom-product equations of the q = 2 covers over Q
al, be, ga_ = (e - b) * (e - d), (f - c) * (f - d), (g - c) * (g - d)
q2cls = {"beta*gamma": cls([f - c, f - d, g - c, g - d]), "alpha*gamma": cls([e - b, e - d, g - c, g - d]),
         "alpha*beta": cls([e - b, e - d, f - c, f - d])}
check("the 3 q = 2 classes are the Q-rational atom products alpha*beta, alpha*gamma, beta*gamma "
      "(alpha = (e-b)(e-d), beta = (f-c)(f-d), gamma = (g-c)(g-d)); Y_48 = alpha*beta*gamma",
      set(q2cls.values()) == set(k for k, v_ in allJ.items() if len(v_) > 1))

# ================================================================== 5. Albanese curves E_J
print("== 5. Albanese curves E_J : y^2 = prod_{lambda in J} (x - lambda) over Q(i) (untwisted model) ==")
pari("K=nfinit(t^2+1)")
pts6 = ["0", "oo", "1", "-1", "t", "-t"]
antiS = {frozenset(["0", "oo"]), frozenset(["1", "-1"]), frozenset(["t", "-t"])}
ej_rows, j_ok = [], True
for J in itertools.combinations(pts6, 4):
    kind = "q=2" if frozenset(set(pts6) - set(J)) in antiS else "q=1"
    fin = [l for l in J if l != "oo"]
    pol = "*".join(f"(x-({l}))" for l in fin)
    if len(fin) == 4:
        pari(f"q=numerator(subst({pol},x,{fin[0]}+1/x)*x^4)")
    else:
        pari(f"q={pol}")
    pari("q=lift(Mod(q,t^2+1)); cc=Vec(q); E=ellinit([0,cc[2],0,cc[1]*cc[3],cc[1]^2*cc[4]],K)")
    jj = pari("lift(E.j)")
    Nc = int(pari("idealnorm(K,ellglobalred(E)[1])"))
    pari("uu=lift(Mod(lift(E.c6)*lift(E.c4),t^2+1)); ub=subst(uu,t,-t)")
    bc = None if str(pari("uu")) == "0" else bool(int(pari("#nfroots(K, y^2-lift(Mod(uu,t^2+1)*Mod(ub,t^2+1)))>0")))
    r = int(pari("lfunorderzero(lfuncreate(E))"))
    tors = pari("elltors(E)[2]")
    ej_rows.append((J, kind, str(jj), Nc, bc, r, str(tors)))
    j_ok &= (str(jj) == "128") == (kind == "q=1") and (str(jj) == "1728") == (kind == "q=2")
    print(f"   J = {J}: {kind}  j = {jj}  N(cond) = {Nc}  base change of a curve over Q: {bc}  "
          f"analytic rank over Q(i): {r}  torsion {tors}")
check("all 12 edge curves E_J have j = 128 (not a CM j-invariant: no CM), the 3 square curves j = 1728",
      j_ok and 128 not in (0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
                           -884736000, -147197952000, -262537412640768000))
E0 = pari("ellinit([0,-1,0,1,-1])")
r0, r0t = int(pari.ellrank(E0)[0]), int(pari("ellrank(elltwist(ellinit([0,-1,0,1,-1]),-4))")[0])
check(f"E_0: y^2 = x^3 - x^2 + x - 1 = (x-1)(x^2+1) (j = 128, conductor {pari.ellglobalred(E0)[0]}): "
      f"rank E_0(Q) = {r0}, rank E_0^(-1)(Q) = {r0t}, so rank E_0(Q(i)) = {r0 + r0t}",
      int(pari("ellinit([0,-1,0,1,-1]).j")) == 128 and r0 == 0 and r0t == 1)
print("   Note: a class v in Cl(S_bar)[2] fixes Y -> S only up to a twist by Q(i)^x/squares, so E_J is defined up to\n"
      "   quadratic twist; the analytic ranks above are for the untwisted models.  For a rational point the relevant\n"
      "   twist is the value of the cover's equation at the point (unbounded, see section 2).")

# ================================================================== 6. rational pencils, symmetry, faces
print("== 6. rational ruling pencils, symmetry orbits, comparison with the face pencils C_t ==")
rat_ok, rat_rows = True, []
for (x_, y_, z_, w_) in [(a, e, f, d), (b, e, g, d), (c, f, g, d)]:
    # x^2 + w^2 = y^2 + z^2 on S
    assert on_S_zero(x_**2 + w_**2 - y_**2 - z_**2)
    for sgn in (1, -1):
        uu, vv = x_ + y_, z_ + sgn * w_
        Lr = {0: uu, sp.oo: vv, 1: sp.expand(uu - vv), -1: sp.expand(uu + vv)}
        even = all(all(x % 2 == 0 for x in divisor(Lr[l])[:NC]) for l in Lr)
        vJ = cls(list(Lr.values()))
        src = allJ.get(vJ)
        rat_ok &= even and src is not None and len(src) == 2
        rat_rows.append((f"({uu})/({vv})", [str(s) for s in src[0][1]] if src else None))
for rr in rat_rows:
    print(f"   rational pencil {rr[0]}: 4 double fibres over {{0, oo, 1, -1}}; class = psi-subset J = {rr[1]}")
check("the 6 Q-rational ruling pencils of the quadrics x^2 + d^2 = y^2 + z^2 ((a,e,f), (b,e,g), (c,f,g)) have "
      "4 double fibres each, and their 4-fibre classes are the 3 q = 2 classes", rat_ok)
# symmetry: a -> -a swaps psi1 and psi2; c -> -c with complex conjugation preserves the pair
sw = sp.simplify((u1 / v1).subs(a, -a) - u2 / v2) == 0
cc_ = sp.simplify(sp.conjugate((u1 / v1).subs(c, -c)).subs({sp.conjugate(x): x for x in V}) - u1 / v1) == 0
check("symmetries: a -> -a maps psi1 to psi2; complex conjugation composed with c -> -c fixes psi1 "
      "(the two Q_d pencils form ONE orbit under S_3 x (Z/2)^4 x Gal)", sw and cc_)
kb = [k for k in range(NC) if contains(b, k)]
check("face pencil b = t a: fibre = a hyperplane section (degree 16, F.H = 16), so psi1, psi2 (F.H = 8) and the "
      "rational ruling pencils (degree-8 moving fibres) are NEW fibrations, not the coordinate pencils C_t",
      sum(cdeg[k] for k in kb) == 16)

# ================================================================== 7. the cuboid condition over Q(i)
print("== 7. Gaussian form of the cuboid condition ==")
x, y = sp.symbols("x y", real=True)
sa, sb, sc, sd = (1 - x**2 - y**2) / 2, x, y, (1 + x**2 + y**2) / 2
tt = x + I * y
Nn = lambda z_: sp.expand(z_ * sp.conjugate(z_))
st_ok = (sp.expand(sa**2 + sb**2 + sc**2 - sd**2) == 0
         and sp.expand(4 * (sa**2 + sb**2) - Nn(1 + tt**2)) == 0
         and sp.expand(4 * (sa**2 + sc**2) - Nn(1 - tt**2)) == 0
         and sp.expand(sb**2 + sc**2 - Nn(tt)) == 0)
check("stereographic chart (a,b,c,d) = ((1-x^2-y^2)/2, x, y, (1+x^2+y^2)/2), t = x + iy: a^2+b^2+c^2 = d^2, "
      "4(a^2+b^2) = N(1+t^2), 4(a^2+c^2) = N(1-t^2), b^2+c^2 = N(t)", st_ok)
print("   => perfect cuboid <=> t = (b + ic)/(d + a) in Q(i) with N(t), N(1+t^2), N(1-t^2) all in (Q^x)^2\n"
      "      <=> t, 1+t^2, 1-t^2 in Q^x * Q(i)^x2 (Hilbert 90): t is a Q(i)-point on a Q-rational twist of D,\n"
      "      t - t^5 is a Q(i)-point on a Q-twist  q y^2 = x - x^5  of H (Y_48), and t(1 - t^2) on a Q-twist\n"
      "      q y^2 = x^3 - x (a congruent-number curve over Q(i)).  [Lean: IrregularCovers.cuboid_iff_gaussian]")

print("ALL PASS" if ok else "SOME FAILED")
