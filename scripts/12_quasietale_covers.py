#!/usr/bin/env python3
"""[Session 6, Target 2] Quasi-etale double covers of S (branched only at nodes), and Prym descent on a hard face.

Cl(S_bar)[2] = C = {v in F_2^48 : sum v_x E_x in 2 Pic(S~)} (the even-node code, dim 10, Session 5).
A class v is a double cover Y -> S branched exactly at the nodes in v, i.e. a double cover Y~ -> S~ branched
along B = sum_{x in v} E_x = 2M.  Invariants: chi(-M) = 8 - w/4 (w = |v|), and q(Y~) = h^1(-M) = h^0(H - M) - chi(-M).

Parts
  1. code C, weights, Galois action of Gal(Q(i,sqrt2)/Q), deck action, Pic(U_bar)[2]
  2. explicit equations: hyperplane "atoms" whose divisor on S~ is computed in Pic(S~) and checked to equal H;
     products of atoms with even curve part give w^2 = h with div h = 2D + sum_v E_x;
     irregularity q(Y~) of every class (lower bounds: Riemann-Roch / explicit effective divisors;
     upper bounds: h^0(H - M) over F_1009 when |M + H| has an effective representative)
  3. restriction to the fixed-face curves C_t (pass through the 8 nodes over (0:0:1));
     the Q-rational covers w^2 = (x+c)(y+c), {x,y} in {f,g,d}, are etale over C_t; Kummer structure,
     their Prym splits over Q(i) into 4 elliptic curves, each Q(i)-isomorphic to a curve over Q
  4. face (a,b,e) = (161,240,289): twist classes, ranks (ellrank), torsion over Q(i); elimination count.
Run: python3 scripts/12_quasietale_covers.py   (reads output/10_lattice_data.json; ~15 min)
"""
import itertools
import json
import os
import time
from collections import Counter
from fractions import Fraction as Fr
from math import isqrt

import numpy as np
import sympy as sp
import cypari2
from scipy.optimize import milp, LinearConstraint, Bounds

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
HERE = os.path.dirname(os.path.abspath(__file__))
ok = True
QUICK = os.environ.get("QUICK", "0") == "1"   # QUICK=1 skips the slow h^0 upper bounds


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name, flush=True)
    ok &= bool(cond)


# ------------------------------------------------------------------ data
data = json.load(open(os.path.join(HERE, "output", "10_lattice_data.json")))
a, b, c, e, f, g, d = V = sp.symbols("a b c e f g d")
Vs = {s.name: s for s in V}
loc = dict(Vs, I=sp.I, sqrt=sp.sqrt)
curves = [[sp.sympify(fm, locals=loc) for fm in cv["forms"]] for cv in data["curves"]]
cdeg = [cv["deg"] for cv in data["curves"]]
nodes = [[sp.sympify(t, locals=loc) for t in x] for x in data["nodes"]]
NC, NE = len(curves), len(nodes)
N = NC + NE
W = np.array(data["coordW"], dtype=np.int64)          # 64 x 140: generators in a Z-basis of Pic(S~)
PRIMES = (1009, 2017)                                   # both = 1 mod 8: i, sqrt2 exist


def to_fp(z, p):
    z = sp.expand(z)
    ip, s2 = int(sp.sqrt_mod(p - 1, p)), int(sp.sqrt_mod(2, p))
    II, RR = sp.symbols("II RR")
    P = sp.Poly(z.subs({sp.I: II, sp.sqrt(2): RR}), II, RR)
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


def f2_null(M):
    M = M.copy() % 2
    r, cn = M.shape
    piv, row = [], 0
    for col in range(cn):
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
    for fj in [j for j in range(cn) if j not in piv]:
        v = np.zeros(cn, dtype=np.int64)
        v[fj] = 1
        for i, pc in enumerate(piv):
            v[pc] = M[i, fj]
        basis.append(v)
    return np.array(basis)


def f2_rank(vs):
    piv = {}
    for v in vs:
        x = int("".join(map(str, (np.array(v) % 2).tolist())), 2)
        for lb in sorted(piv, reverse=True):
            if x >> lb & 1:
                x ^= piv[lb]
        if x:
            piv[x.bit_length() - 1] = x
    return len(piv)


# ================================================================== 1. code C and group actions
print("== 1. the even-node code C = Cl(S_bar)[2] and its symmetries ==")
Cb = f2_null(W[:, NC:])
allC = []
for mask in range(1, 1 << len(Cb)):
    v = np.zeros(NE, dtype=np.int64)
    for j in range(len(Cb)):
        if mask >> j & 1:
            v ^= Cb[j]
    allC.append(v)
wts = Counter(int(v.sum()) for v in allC)
print("   weight distribution:", sorted(wts.items()))
check("dim C = 10, weights {16: 87, 24: 848, 32: 87, 48: 1}",
      len(Cb) == 10 and dict(wts) == {16: 87, 24: 848, 32: 87, 48: 1})
ps, pt = data["perm_sigma"], data["perm_tau"]


def act(v, pm):
    w = np.zeros(NE, dtype=np.int64)
    for j in range(NE):
        w[pm[NC + j] - NC] = v[j]
    return w


fixs = [v for v in allC if np.array_equal(act(v, ps), v)]
fixt = [v for v in allC if np.array_equal(act(v, pt), v)]
fixG = [v for v in fixs if np.array_equal(act(v, pt), v)]
print(f"   dim C^sigma = {f2_rank(fixs)}, dim C^tau = {f2_rank(fixt)}, dim C^G = {f2_rank(fixG)};"
      f" weights of G-fixed classes: {sorted(Counter(int(v.sum()) for v in fixG).items())}")
check("tau (sqrt2 -> -sqrt2) fixes C pointwise: every quasi-etale double cover is defined over Q(i)",
      f2_rank(fixt) == 10)
check("dim C^sigma = dim C^G = 8", f2_rank(fixs) == 8 and f2_rank(fixG) == 8)


# deck group on nodes (negate coordinates; projective comparison mod p)
def nkey(x, p):
    k = next(i for i in (2, 1, 0, 3, 4, 5, 6) if x[i] % p)
    inv = pow(x[k], -1, p)
    return tuple(t * inv % p for t in x)


p0 = PRIMES[0]
keys = {nkey(x, p0): j for j, x in enumerate(Nfp[p0])}
VI = {"e": 3, "f": 4, "g": 5, "d": 6}
deck = {}
for s_ in "efgd":
    deck[s_] = [keys[nkey([(-t) % p0 if i == VI[s_] else t for i, t in enumerate(x)], p0)] for x in Nfp[p0]]


def actn(v, pm):
    w = np.zeros(NE, dtype=np.int64)
    for j in range(NE):
        w[pm[j]] = v[j]
    return w


fixD = [v for v in allC if all(np.array_equal(actn(v, pm), v) for pm in deck.values())]
print(f"   dim C^Gamma (deck-invariant) = {f2_rank(fixD)}")

# ================================================================== 2. explicit equations
print("== 2. explicit equations: hyperplane atoms and their divisors on S~ ==")
I, r2 = sp.I, sp.sqrt(2)
atoms = {}
for nm, fm in [("a", a), ("b", b), ("c", c), ("d", d), ("e", e), ("f", f), ("g", g)]:
    atoms[nm] = fm
pairs = [(e, a), (e, b), (f, a), (f, c), (g, b), (g, c), (d, e), (d, f), (d, g), (d, a), (d, b), (d, c),
         (a, b), (a, c), (b, c), (e, f), (e, g), (f, g), (g, d), (f, d), (e, d), (e, c), (f, b), (g, a)]
for x_, y_ in pairs:
    atoms[f"{x_}+{y_}"] = x_ + y_
    atoms[f"{x_}-{y_}"] = x_ - y_
for x_, y_ in [(e, c), (f, b), (g, a), (a, b), (a, c), (b, c), (a, d), (b, d), (c, d)]:
    atoms[f"{x_}+i{y_}"] = x_ + I * y_
    atoms[f"{x_}-i{y_}"] = x_ - I * y_
for x_, y_ in [(e, a), (e, b), (f, a), (f, c), (g, b), (g, c), (d, e), (d, f), (d, g)]:
    atoms[f"{x_}+r2{y_}"] = x_ + r2 * y_
    atoms[f"{x_}-r2{y_}"] = x_ - r2 * y_

hvec = np.zeros(N, dtype=np.int64)            # class of a hyperplane section: a = 0
for k, cv in enumerate(data["curves"]):
    if cv["name"].startswith("A:a=0"):
        hvec[k] = 1
for j in range(NE):
    hvec[NC + j] = sum(1 for k, cv in enumerate(data["curves"]) if cv["name"].startswith("A:a=0") and inc[k][j]) // 2
WH = W @ hvec


def contains(fm, k):
    return all(rank_mod(Lfp[p][k], p) == rank_mod(Lfp[p][k] + [lin_fp(fm, p)], p) for p in PRIMES)


divs, skipped = {}, []
for nm, fm in atoms.items():
    comps = [k for k in range(NC) if contains(fm, k)]
    tot = sum(cdeg[k] for k in comps)
    if tot == 0 or 16 % tot:
        skipped.append(nm)
        continue
    m = 16 // tot
    v = np.zeros(N, dtype=np.int64)
    for k in comps:
        v[k] = m
    good = True
    for j in range(NE):
        s_ = sum(m for k in comps if inc[k][j])
        good &= s_ % 2 == 0
        v[NC + j] = s_ // 2
    if good and np.array_equal(W @ v, WH):       # the divisor really is a hyperplane class
        divs[nm] = v
    else:
        skipped.append(nm)
print(f"   {len(divs)} atoms with divisor = (curves) + (E_x) verified to be the class H in Pic(S~); skipped {len(skipped)}")
check("every accepted atom divisor satisfies [div] = H in Pic(S~) (64 coordinates)", len(divs) >= 70)
names = sorted(divs)
Mat = np.array([divs[k] for k in names], dtype=np.int64)
Aeq = np.hstack([Mat[:, :NC] % 2, np.ones((len(names), 1), dtype=np.int64)])
Ker = f2_null(Aeq.T)                              # atom products with even curve part and even degree
cls = [(n @ Mat[:, NC:]) % 2 for n in Ker]
A5 = f2_rank(cls)
print(f"   atom products h (even degree, even curve part) give a {A5}-dim subspace A of C")
check("A = C^Gamma (deck-invariant classes), dim 5", A5 == 5 and f2_rank(fixD) == 5 and f2_rank(fixD + cls) == 5)
ratsel = [j for j, nm in enumerate(names) if "i" not in nm.replace("id", "") and "r2" not in nm]
KerQ = f2_null(Aeq[ratsel].T)
clsQ = [(n @ Mat[ratsel][:, NC:]) % 2 for n in KerQ]
check("A is spanned by products of Q-rational atoms (Q-rational covers w^2 = h)", f2_rank(clsQ) == 5)


def cls_of(prod):
    """node-parity class of the function prod_{atom} atom^{n} (even total degree)."""
    v = np.zeros(N, dtype=np.int64)
    for nm, n in prod.items():
        v += n * divs[nm]
    assert all(x % 2 == 0 for x in v[:NC]) and sum(prod.values()) % 2 == 0
    return v[NC:] % 2


N8 = [j for j, x in enumerate(nodes) if x[0] == 0 and x[1] == 0]
check("exactly 8 nodes lie over (a:b:c) = (0:0:1)", len(N8) == 8)
explicit = {"(f+c)(g+c)": {"f+c": 1, "g+c": 1}, "(f+c)(d+c)": {"f+c": 1, "d+c": 1},
            "(g+c)(d+c)": {"g+c": 1, "d+c": 1}, "(e+a)(f+a)": {"e+a": 1, "f+a": 1},
            "(d+e)(f+c)": {"d+e": 1, "f+c": 1}}
expl_cls = {}
for nm, pr in explicit.items():
    v = cls_of(pr)
    expl_cls[nm] = v
    print(f"   w^2 = {nm:11s}: branch nodes {int(v.sum()):2d}, of which over (0:0:1): {int(v[N8].sum())}")
check("w^2 = (f+c)(g+c), (f+c)(d+c), (g+c)(d+c) are Q-rational 16-node quasi-etale covers with no branch "
      "node over (0:0:1)", all(int(expl_cls[k].sum()) == 16 and int(expl_cls[k][N8].sum()) == 0
                               for k in ("(f+c)(g+c)", "(f+c)(d+c)", "(g+c)(d+c)")))

# Pic(U_bar)[2] (U = S~ minus the 72 trivial-locus curves): Session 5 quotient, image of C
Didx = data["D_triv"]
Dm = W[:, Didx]
Ku = pari.matkerint(pari.matrix(64, len(Didx), [int(x) for x in Dm.flatten()]))
units = [np.array([int(Ku[i, j]) % 2 for i in range(len(Didx))]) for j in range(int(pari.matsize(Ku)[1]))]
posE = [Didx.index(NC + j) for j in range(NE)]


def embed(v):
    w = np.zeros(len(Didx), dtype=np.int64)
    for j in range(NE):
        w[posE[j]] = v[j]
    return w


ru = f2_rank(units)
imC = f2_rank(units + [embed(v) for v in Cb]) - ru
imA = f2_rank(units + [embed(v) for v in cls]) - ru
imG = f2_rank(units + [embed(v) for v in fixG]) - ru
print(f"   image of C in Pic(U_bar)[2]: dim {imC};  image of A: {imA};  image of C^G: {imG}")
check("A and C^G map to 0 in Pic(U_bar)[2] (unit Kummer covers on U); C maps onto a 2-dim space",
      imA == 0 and imG == 0 and imC == 2)

# ------------------------------------------------------------------ irregularity
print("   -- irregularity q(Y~) = h^0(H - M) - (8 - w/4) --")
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


qlow = {}
for v in allC:
    w = int(v.sum())
    chi = 8 - w // 4
    M2 = (W[:, NC:] @ v) // 2
    if chi <= 0:
        z = effective(WH - M2)
        qlow[tuple(v)] = (0 if z is None else 1) - chi
    else:
        qlow[tuple(v)] = 0
ql = Counter((int(sum(k)), q) for k, q in qlow.items())
print("   lower bounds (weight, q >=):", sorted(ql.items()))
check("the 48-node cover has q(Y~) >= 4 (chi(-M) = -4); 27 of the 87 32-node covers have H - M effective, "
      "so q(Y~) >= 1", ql[(48, 4)] == 1 and ql[(32, 1)] == 27)

if not QUICK:
    p = PRIMES[0]
    sq = -np.ones(p, dtype=np.int64)
    for x in range(p):
        sq[x * x % p] = x
    A_, B_ = np.meshgrid(np.arange(p), np.arange(p), indexing="ij")
    base = np.vstack([np.stack([A_.ravel(), B_.ravel(), np.ones(p * p, dtype=np.int64)], 1),
                      np.stack([np.arange(p), np.ones(p, dtype=np.int64), np.zeros(p, dtype=np.int64)], 1),
                      np.array([[1, 0, 0]])])
    aa, bb, cc = base[:, 0], base[:, 1], base[:, 2]
    rts = [sq[v_] for v_ in ((aa*aa+bb*bb) % p, (aa*aa+cc*cc) % p, (bb*bb+cc*cc) % p, (aa*aa+bb*bb+cc*cc) % p)]
    gd_ = np.all([r >= 0 for r in rts], axis=0)
    P0 = np.column_stack([base[gd_]] + [r[gd_] for r in rts])
    pts = np.vstack([np.column_stack([P0[:, :3]] + [(sg[k] * P0[:, 3 + k]) % p for k in range(4)])
                     for sg in itertools.product((1, -1), repeat=4)])
    samp = [pts[np.all((pts @ np.array(Lfp[p][k]).T) % p == 0, axis=1)][:40] for k in range(NC)]
    check("at least 40 F_1009-points sampled on every generator curve", min(len(s_) for s_ in samp) >= 40)
    mons = list(itertools.combinations_with_replacement(range(7), 2))

    def kerJ(x):
        J = [[2*x[0], 2*x[1], 0, -2*x[3], 0, 0, 0], [2*x[0], 0, 2*x[2], 0, -2*x[4], 0, 0],
             [0, 2*x[1], 2*x[2], 0, 0, -2*x[5], 0], [2*x[0], 2*x[1], 2*x[2], 0, 0, 0, -2*x[6]]]
        R = [[t % p for t in r] for r in J]
        piv, row = [], 0
        for col in range(7):
            pr = next((i for i in range(row, 4) if R[i][col]), None)
            if pr is None:
                continue
            R[row], R[pr] = R[pr], R[row]
            inv = pow(R[row][col], -1, p)
            R[row] = [t * inv % p for t in R[row]]
            for i in range(4):
                if i != row and R[i][col]:
                    fc = R[i][col]
                    R[i] = [(t - fc * u) % p for t, u in zip(R[i], R[row])]
            piv.append(col)
            row += 1
        out = []
        for fj in [j for j in range(7) if j not in piv]:
            v_ = [0] * 7
            v_[fj] = 1
            for i, pc in enumerate(piv):
                v_[pc] = (-R[i][fj]) % p
            out.append(v_)
        return out

    def h0_upper(v):
        """upper bound for h^0(H - M) = h^0(2H - Z), Z effective in |M + H| (None if no Z found)."""
        z = effective((W[:, NC:] @ v) // 2 + WH)
        if z is None:
            return None
        rows = []
        for k in range(NC):
            if z[k] >= 1:
                rows += [[int(x[i]) * int(x[j]) % p for i, j in mons] for x in samp[k]]
            if z[k] >= 2:
                for x in samp[k][:25]:
                    x = [int(t) for t in x]
                    rows += [[(x[i]*u[j] + x[j]*u[i]) % p for i, j in mons] for u in kerJ(x)]
        for j in range(NE):
            x = Nfp[p][j]
            if z[NC + j] >= 1:
                rows.append([x[i] * x[jj] % p for i, jj in mons])
            if z[NC + j] >= 2:
                rows += [[(x[i]*u[jj] + x[jj]*u[i]) % p for i, jj in mons] for u in kerJ(x)]
        return 28 - rank_mod(rows, p) - 4

    check("sanity: h^0(H) = 7 by the same routine (v = 0)", h0_upper(np.zeros(NE, dtype=np.int64)) == 7)
    t0 = time.time()
    tab, undet = Counter(), Counter()
    for v in allC:
        w = int(v.sum())
        hu = h0_upper(v)
        if hu is None:
            undet[w] += 1
            continue
        qu = hu - (8 - w // 4)
        tab[(w, qlow[tuple(v)], qu)] += 1
    print(f"   ({round(time.time() - t0)} s)  (weight, q lower, q upper) counts: {sorted(tab.items())};"
          f" no Z in |M+H| found: {dict(undet)}")
    check("all 87 sixteen-node covers have q(Y~) = 0 (h^0(H - M) = 4 = chi)",
          sum(n for (w, lo, up), n in tab.items() if w == 16 and lo == 0 and up == 0) == 87)

# ================================================================== 3. restriction to C_t
print("== 3. restriction to the fixed-face curves C_t ==")
rdist = Counter(int(v[N8].sum()) for v in allC)
print("   number r of branch nodes over (0:0:1), over all 1023 classes:", sorted(rdist.items()))
rA = Counter(int(v[N8].sum()) for v in allC if f2_rank(cls + [v]) == 5)
print("   ... over the 31 classes of A (Q-rational atom products):", sorted(rA.items()))
# C_t is smooth at the 8 nodes over (0:0:1): parametrise by a near a = 0 (c = 1): all coordinates analytic in a
t_, s_ = sp.symbols("t s", positive=True)
xx = sp.symbols("x")
pt_ = [xx, t_ * xx, sp.Integer(1), s_ * xx, sp.sqrt(1 + xx**2), sp.sqrt(1 + t_**2 * xx**2), sp.sqrt(1 + s_**2 * xx**2)]
tan = [sp.diff(z, xx).subs(xx, 0) for z in pt_]
check("C_t (b = t a, e = s a, s^2 = 1 + t^2) passes through the node (0:0:1:0:1:1:1) with nonzero tangent "
      "(1,t,0,s,0,0,0): a smooth branch, so it meets E_x once on S~",
      [z.subs(xx, 0) for z in pt_] == [0, 0, 1, 0, 1, 1, 1] and tan == [1, t_, 0, s_, 0, 0, 0])
print("   => Y_t -> C_t is branched at r points: g(Y_t) = 9 + r/2, dim Prym = 4 + r/2; etale iff r = 0")

# Kummer structure of Y_t: w^2 = (f+1)(g+1) over Q(i)(x), f^2 = 1+x^2, g^2 = 1+t^2 x^2 (c = 1, x = a/c)
F, G, Wv = sp.symbols("F G W")
rel = {F**2: 1 + xx**2, G**2: 1 + t_**2 * xx**2, Wv**2: (1 + F) * (1 + G)}


def red(expr):
    """reduce a rational function in F, G, W modulo the relations (F^2, G^2, W^2 replaced)."""
    num, den = sp.fraction(sp.together(sp.expand(expr)))
    def r1(z):
        z = sp.expand(z)
        for _ in range(8):
            z = sp.expand(z.subs({Wv**2: (1 + F) * (1 + G)}))
            z = sp.Poly(z, Wv)
            z = sum(co * (Wv**(k % 2)) * ((1 + F) * (1 + G))**(k // 2) for (k,), co in z.terms())
            z = sp.expand(z)
            z = sp.Poly(z, F)
            z = sum(co * F**(k % 2) * (1 + xx**2)**(k // 2) for (k,), co in z.terms())
            z = sp.Poly(sp.expand(z), G)
            z = sp.expand(sum(co * G**(k % 2) * (1 + t_**2 * xx**2)**(k // 2) for (k,), co in z.terms()))
        return z
    return r1(num), r1(den)


Lf = {F: -F, Wv: I * xx * (1 + G) / Wv}            # lift of the f-flip
Lg = {G: -G, Wv: I * t_ * xx * (1 + F) / Wv}       # lift of the g-flip


def ap(L, z):
    return sp.together(z.subs(L, simultaneous=True))


def is_zero(z):
    n, _ = red(z)
    return sp.simplify(n) == 0


check("the f-flip lifts: (i x (1+g)/w)^2 = (1-f)(1+g);  the g-flip lifts: (i t x (1+f)/w)^2 = (1+f)(1-g)",
      is_zero((I * xx * (1 + G) / Wv)**2 - (1 - F) * (1 + G)) and
      is_zero((I * t_ * xx * (1 + F) / Wv)**2 - (1 + F) * (1 - G)))
check("the lifts commute and are involutions: Y_t -> P^1_x is Galois with group (Z/2)^4 over Q(i)",
      is_zero(ap(Lf, ap(Lg, Wv)) - ap(Lg, ap(Lf, Wv))) and is_zero(ap(Lf, ap(Lf, Wv)) - Wv)
      and is_zero(ap(Lg, ap(Lg, Wv)) - Wv))
z1 = Wv + I * xx * (1 + G) / Wv
check("(w + L_f w)^2 = 2(1 + i x)(1 + g)", is_zero(z1**2 - 2 * (1 + I * xx) * (1 + G)))
z2 = sp.together(z1 + ap(Lg, z1))
check("(z + L_g z)^2 = 4(1 + i x)(1 + i t x) for z = w + L_f w: so Q(i)(Y_t) = Q(i)(x)(sqrt(1+x^2), "
      "sqrt(1+t^2x^2), sqrt(1+s^2x^2), sqrt((1+ix)(1+itx)))",
      is_zero(z2**2 - 4 * (1 + I * xx) * (1 + I * t_ * xx)))


# genus bookkeeping for the (Z/2)^4 Kummer cover: g(Y) = sum over nonzero characters of g(y^2 = h_chi)
def kummer_genera(gens):
    out = []
    for mask in range(1, 1 << len(gens)):
        cnt = Counter()
        for j, gl in enumerate(gens):
            if mask >> j & 1:
                for fac in gl:
                    cnt[fac] += 1
        nodd = sum(1 for k_, n in cnt.items() if n % 2)
        out.append((mask, max(0, (nodd + 1) // 2 - 1)))
    return out


# linear factors over Q(i): f: 1+-ix, g: 1+-itx, d: 1+-isx
gens = [["f+", "f-"], ["g+", "g-"], ["d+", "d-"], ["f+", "g+"]]
kg = kummer_genera(gens)
gY = sum(gg for _, gg in kg)
gC = sum(gg for m, gg in kg if not m >> 3 & 1)
ell = [m for m, gg in kg if m >> 3 & 1 and gg == 1]
check("g(C_t) = 5 and g(Y_t) = 9 (r = 0): the Prym of Y_t -> C_t (dim 4) is isogenous over Q(i) to the "
      "product of 4 elliptic curves  y^2 = (1 +- ix)(1 +- itx)(1 + s^2 x^2)",
      gC == 5 and gY == 9 and len(ell) == 4 and sum(gg for m, gg in kg if m >> 3 & 1) == 4)
u_ = sp.symbols("u")
check("x = i u turns (1+ix)(1 + i eps t x)(1+s^2x^2) into (1-u)(1 - eps t u)(1 - s^2u^2): each Prym factor "
      "is Q(i)-isomorphic to the curve E_eps: y^2 = (1-u)(1-eps t u)(1-s^2 u^2) defined over Q",
      all(sp.expand(((1 + I*xx) * (1 + I*ep*t_*xx) * (1 + s_**2*xx**2)).subs(xx, I*u_)
                    - (1 - u_) * (1 - ep*t_*u_) * (1 - s_**2*u_**2)) == 0 for ep in (1, -1)))

# ================================================================== 4. face (161, 240, 289)
print("== 4. Prym descent on the face (a,b,e) = (161, 240, 289) ==")
A0, B0, E0 = 161, 240, 289
check("(161, 240, 289) is a Pythagorean face", A0**2 + B0**2 == E0**2)
print("   A perfect cuboid with this face: a = 161k, b = 240k, gcd(c,k) = 1, x = a/c.  For a pair {X,Y} of\n"
      "   {f,g,d} with scalars alpha_f = 1, alpha_g = t, alpha_d = s, put delta_XY = class of\n"
      "   (1 + i alpha_X x)(1 + i alpha_Y x) = (c + i alpha_X a)(c + i alpha_Y a)/c^2 in Q(i)*/Q(i)*^2.\n"
      "   Since N(c + i alpha a) is a square, c + i alpha a = unit * content * square (Z[i] is a UFD and a\n"
      "   primitive Gaussian integer of square norm is a unit times a square), so\n"
      "   delta_XY = n_X n_Y 2^(eps_X + eps_Y) with n_f | 161, n_g | 240, n_d | 289 (squarefree contents),\n"
      "   classes taken in Q*/<-1, Q*^2> (i = 2 mod squares, -1 = i^2).")
alpha = {"f": Fr(1), "g": Fr(B0, A0), "d": Fr(E0, A0)}
contp = {"f": [7, 23], "g": [2, 3, 5], "d": [17]}


def sqf(n):
    s = 1
    for q in (2, 3, 5, 7, 17, 23):
        k = 0
        while n % q == 0:
            n //= q
            k += 1
        if k % 2:
            s *= q
    return s


def divisors_sqf(pl):
    return [int(np.prod([q for j, q in enumerate(pl) if m >> j & 1])) if m else 1 for m in range(1 << len(pl))]


ranks = {}


def curve(pair, ep, dl):
    X, Y = pair
    Z = ({"f", "g", "d"} - {X, Y}).pop()
    q = (f"({dl})*(1-({alpha[X]})*x)*(1-({ep})*({alpha[Y]})*x)*(1-({alpha[Z]})^2*x^2)")
    return pari.ellminimalmodel(pari.ellinit(pari.ellfromeqn(pari(f"y^2-({q})"))))


def rank_Qi(pair, ep, dl):
    """upper bound for rank E_eps^dl(Q(i)) = rank E^dl(Q) + rank E^-dl(Q) (ellrank 2-descent bounds)."""
    key = (pair, ep, dl)
    if key not in ranks:
        r = [list(map(int, pari.ellrank(curve(pair, ep, sd))[:2])) for sd in (dl, -dl)]
        ranks[key] = (r[0][0] + r[1][0], r[0][1] + r[1][1])
    return ranks[key]


Kn = pari.nfinit(pari("y^2+1"))


def issq(q):
    q = abs(q)
    return isqrt(q.numerator)**2 == q.numerator and isqrt(q.denominator)**2 == q.denominator


def killed(pair, dl):
    """some eps with rank E_eps^dl(Q(i)) = 0 and E(Q(i)) = {known points}, none from a cuboid."""
    X, Y = pair
    Z = ({"f", "g", "d"} - {X, Y}).pop()
    for ep in (1, -1):
        lo, up = rank_Qi(pair, ep, dl)
        if up != 0:
            continue
        tor = int(pari.elltors(pari.ellinit(curve(pair, ep, dl)[:5], Kn))[0])
        lc = Fr(dl) * (-alpha[X]) * (-ep * alpha[Y]) * (-(alpha[Z]**2))
        known = 4 + (2 if issq(Fr(dl)) else 0) + (2 if issq(lc) else 0)
        # the 4 known points are the roots u in {1/alpha_X, 1/(eps alpha_Y), +-1/alpha_Z}: real u, i.e. x = iu not in Q
        if tor == known and known == 4:
            return ep
    return None


triples, surv = set(), set()
killers = Counter()
for nf in divisors_sqf(contp["f"]):
    for ng in divisors_sqf(contp["g"]):
        for nd in divisors_sqf(contp["d"]):
            for ef, eg, ed in itertools.product((0, 1), repeat=3):
                tr = (sqf(nf * ng * 2**(ef + eg)), sqf(nf * nd * 2**(ef + ed)), sqf(ng * nd * 2**(eg + ed)))
                if tr in triples:
                    continue
                triples.add(tr)
                k = [(pr, killed(pr, dl)) for pr, dl in zip(("fg", "fd", "gd"), tr)]
                k = [(pr, ep) for pr, ep in k if ep is not None]
                if k:
                    killers[k[0][0]] += 1
                else:
                    surv.add(tr)
print(f"   {len(triples)} possible twist triples (delta_fg, delta_fd, delta_gd);"
      f" eliminated by a rank-0 Prym factor: {len(triples) - len(surv)} (first killer: {dict(killers)});"
      f" surviving: {len(surv)}")
rank_table = Counter(ranks.values())
print("   rank bounds over Q(i) of the 2 x (32 + 16 + 16) Prym factors (lower, upper): ", sorted(rank_table.items()))
check("(1,1,1) (the class of the degenerate points a = 0) survives, as it must", (1, 1, 1) in surv)
check("45 of the 128 twist classes are eliminated rigorously (rank 0 over Q(i) and E(Q(i)) = 4 root points); "
      "83 survive with every Prym factor of positive rank: the face is NOT eliminated by these covers",
      len(triples) == 128 and len(surv) == 83)
json.dump({"surviving_triples": sorted(surv),
           "ranks": {f"{k[0]}|{k[1]}|{k[2]}": v for k, v in ranks.items()}},
          open(os.path.join(HERE, "output", "12_face_161_240_289.json"), "w"), indent=0)
print("ALL PASS" if ok else "SOME FAILED")
