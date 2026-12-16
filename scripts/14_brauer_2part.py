#!/usr/bin/env python3
"""[Session 7, Target 2] The 2-primary part of Br(S~)/Br_1(S~).

Set-up (S~ is diffeomorphic to a smooth complete intersection, so H^2(S~, Z) is unimodular of rank 78).
Lambda = Pic(S~_Qbar) (rank 64, A_Lambda = (Z/8)^4 (Z/4)^6 (Z/2)^4; the 140 generators span Pic by
Stoll-Testa).  T = Lambda^perp has rank 14, and A_T = A_Lambda(-1) G_Q-equivariantly (2-adic gluing in
H^2(Z_2(1))).  Br(S~_Qbar)[2^oo] = T^dual (x) Q_2/Z_2 (twisted) and Br(S~)/Br_1(S~) embeds into
B := (Br(S~_Qbar)[2^oo])^{G_Q}.

Parts
  1. A_Lambda by Smith normal form; Galois G = Gal(Q(i,sqrt2)/Q) and deck Gamma = (Z/2)^4 on A_Lambda;
     the invariant subgroups A^G, A^Gamma, A^{G x Gamma} (orders and structure).
  2. length(A) = 14 = rank T  =>  T subset 2 T^dual  =>  T/2T = A_T[2] = A_Lambda[2] as Galois modules, so
     G_Q acts on Br(S~_Qbar)[2] = Hom(T/2T, Z/2) through the finite group G:
        Br(S~_Qbar)[2]^{G_Q} = Hom_G(A_Lambda[2], F_2)  (dimension = dim of coinvariants)
  3. Frobenius on the CM pieces T_chi (K_d, K_e, K_f, K_g, X_oct): split/inert table for p < 200 and the exact
     2-adic valuations v_2(2p - t_p); lattice-independent bounds  |ker(1 - F_p) on L (x) Q_2/Z_2| = |det(1 - F_p)|_2^-1.
  4. bounds for B: order (whole T, p = 1 mod 8), exponent (minimal polynomial), exact 2-rank (part 2);
     per-piece bounds; the conditional maximal-order (CM-module) model.
  5. status of a 2-torsion transcendental class (quaternion algebra): not constructed; reason recorded.
Run: python3 scripts/14_brauer_2part.py      (~5 s)
"""
import itertools
import json
import os
from fractions import Fraction

import numpy as np
import sympy as sp
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
HERE = os.path.dirname(os.path.abspath(__file__))
ok = True


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name, flush=True)
    ok &= bool(cond)


data = json.load(open(os.path.join(HERE, "output", "10_lattice_data.json")))
a, b, c, e, f, g, d = V = sp.symbols("a b c e f g d")
Vs = {s.name: s for s in V}
loc = dict(Vs, I=sp.I, sqrt=sp.sqrt)
curves = [[sp.sympify(fm, locals=loc) for fm in cv["forms"]] for cv in data["curves"]]
nodes = [[sp.sympify(t, locals=loc) for t in x] for x in data["nodes"]]
NC, NE = len(curves), len(nodes)
N = NC + NE
coordW = np.array(data["coordW"], dtype=np.int64)
GW = np.array(data["gramW"], dtype=np.int64)
Ssig = np.array(data["sigma"], dtype=np.int64)
Stau = np.array(data["tau"], dtype=np.int64)

# ================================================================== deck group on Lambda
p0 = 1009
ip0, s20 = int(sp.sqrt_mod(p0 - 1, p0)), int(sp.sqrt_mod(2, p0))


def to_fp(z):
    z = sp.expand(z)
    II, RR = sp.symbols("II RR")
    poly = sp.Poly(z.subs({sp.I: II, sp.sqrt(2): RR}), II, RR)
    tot = 0
    for (ei, er), co in poly.terms():
        co = sp.Rational(co)
        tot += co.p * pow(co.q, -1, p0) * pow(ip0, ei, p0) * pow(s20, er, p0)
    return tot % p0


def rref_mod(M):
    M = [[x % p0 for x in r] for r in M]
    rk = 0
    for col in range(len(M[0])):
        piv = next((r for r in range(rk, len(M)) if M[r][col]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][col], -1, p0)
        M[rk] = [x * inv % p0 for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][col]:
                fct = M[r][col]
                M[r] = [(x - fct * y) % p0 for x, y in zip(M[r], M[rk])]
        rk += 1
    return tuple(map(tuple, M[:rk]))


def key_curve(forms):
    return rref_mod([[to_fp(sp.expand(fm).coeff(v)) for v in V] for fm in forms])


def key_node(x):
    v = [to_fp(t) for t in x]
    for kk in (2, 1, 0, 3, 4, 5, 6):
        if v[kk]:
            inv = pow(v[kk], -1, p0)
            return tuple(t * inv % p0 for t in v)


ckey = {key_curve(fs): j for j, fs in enumerate(curves)}
nkey = {key_node(x): j for j, x in enumerate(nodes)}
VIDX = {s.name: j for j, s in enumerate(V)}


def deck_perm(Tg):
    rule = {Vs[x]: -Vs[x] for x in Tg}
    pm = [ckey[key_curve([fm.xreplace(rule) for fm in fs])] for fs in curves]
    flip = {VIDX[x] for x in Tg}
    pm += [NC + nkey[key_node([-t if j in flip else t for j, t in enumerate(xx)])] for xx in nodes]
    return pm


cols = []
for j in range(N):
    trial = cols + [j]
    if int(pari.matrank(pari.matrix(64, len(trial), [int(coordW[i, t]) for i in range(64) for t in trial]))) == len(trial):
        cols = trial
    if len(cols) == 64:
        break
Bm = sp.Matrix(coordW[:, cols])
Bm_inv = Bm.inv()


def perm_matrix(pm):
    img = sp.Matrix(coordW[:, [pm[t] for t in cols]])
    S = img * Bm_inv
    assert all(x.is_integer for x in S)
    S = np.array(S, dtype=np.int64)
    assert np.array_equal(S @ coordW, coordW[:, pm])
    return S


Sdeck = {x: perm_matrix(deck_perm((x,))) for x in "efgd"}
Id64 = np.eye(64, dtype=np.int64)
check("deck generators e, f, g, d act on Lambda (Z-basis) by integral isometries of order 2 commuting with Galois",
      all(np.array_equal(S.T @ GW @ S, GW) and np.array_equal(S @ S, Id64)
          and np.array_equal(S @ Ssig, Ssig @ S) and np.array_equal(S @ Stau, Stau @ S) for S in Sdeck.values()))

# ================================================================== 1. A_Lambda
print("== 1. the discriminant group A_Lambda and its G x Gamma action ==")
Gp = pari.matrix(64, 64, [int(x) for x in GW.flatten()])
U_, V_, D_ = pari.matsnf(Gp, 1)
Dd = [int(D_[i, i]) for i in range(64)]
nt = [i for i in range(64) if Dd[i] != 1]
dl = [Dd[i] for i in nt]
print(f"   A_Lambda = " + " x ".join(f"Z/{x}" for x in sorted(dl, reverse=True)) + f"   (|A| = 2^{sum(int(np.log2(x)) for x in dl)})")
check("A_Lambda = (Z/8)^4 (Z/4)^6 (Z/2)^4", sorted(dl) == [2] * 4 + [4] * 6 + [8] * 4)
Um = sp.Matrix(64, 64, lambda i, j: int(U_[i, j]))
Um_inv = Um.inv()


def on_A(S):
    """action on A = Z^64/G Z^64 in Smith coordinates, restricted to the 14 nontrivial ones.
    y in Lambda^dual, y = G^-1 x;  S y = G^-1 (G S G^-1) x and G S G^-1 = S^-T."""
    assert np.array_equal(S @ S, Id64)          # involution: S^-T = S^T
    M = Um * sp.Matrix(S.T) * Um_inv
    return [[int(M[i, j]) for j in nt] for i in nt]


Agen = {"sigma": on_A(Ssig), "tau": on_A(Stau)}
for x, S in Sdeck.items():
    Agen[x] = on_A(S)
n = len(nt)


def inv_order(gens):
    """|A^H| for H generated by gens: [K : D Z^n], K = {w : (M - 1) w in D Z^n for all M}."""
    rows = []
    m = len(gens)
    for k, M in enumerate(gens):
        for i in range(n):
            row = [M[i][j] - (1 if i == j else 0) for j in range(n)]
            ext = [0] * (n * m)
            ext[k * n + i] = -dl[i]
            rows.append(row + ext)
    Mp = pari.matrix(len(rows), n + n * m, [x for r in rows for x in r])
    ker = pari.matkerint(Mp)
    proj = pari.matrix(n, int(pari.matsize(ker)[1]), [int(ker[i, j]) for i in range(n) for j in range(int(pari.matsize(ker)[1]))])
    H = pari.mathnf(proj)
    detK = abs(int(pari.matdet(H)))
    tot = 1
    for x in dl:
        tot *= x
    quo = pari.matsnf(pari.matsolve(H, pari.matdiagonal(dl)))   # structure of K / D Z^n
    struct = sorted([abs(int(x)) for x in quo if abs(int(x)) != 1], reverse=True)
    return tot // detK, struct


res = {}
for nm, gens in [("G", ["sigma", "tau"]), ("sigma", ["sigma"]), ("tau", ["tau"]),
                 ("Gamma", list("efgd")), ("G x Gamma", ["sigma", "tau"] + list("efgd"))]:
    o, st = inv_order([Agen[x] for x in gens])
    res[nm] = (o, st)
    print(f"   |A_Lambda^{nm}| = {o} = 2^{int(np.log2(o))}   structure {st}")
check("invariant subgroups computed (orders are powers of 2 dividing 2^28)",
      all(o & (o - 1) == 0 and (2**28) % o == 0 for o, _ in res.values()))

# ================================================================== 2. Br[2] and A[2]
print("== 2. Br(S~_Qbar)[2]^{G_Q} = Hom_G(A_Lambda[2], F_2) ==")
# A[2]: basis (d_i/2) e_i; action mod 2
half = [x // 2 for x in dl]


def on_A2(M):
    R = np.zeros((n, n), dtype=np.int64)
    for j in range(n):
        for i in range(n):
            v = (M[i][j] * half[j]) % dl[i]     # i-th coordinate of M (half_j e_j)
            assert v % half[i] == 0
            R[i, j] = (v // half[i]) % 2
    return R


A2 = {x: on_A2(M) for x, M in Agen.items()}


def f2_rank(M):
    M = (np.array(M) % 2).astype(np.int64)
    r = 0
    rows, cs = M.shape
    for col in range(cs):
        pr = next((i for i in range(r, rows) if M[i, col]), None)
        if pr is None:
            continue
        M[[r, pr]] = M[[pr, r]]
        for i in range(rows):
            if i != r and M[i, col]:
                M[i] ^= M[r]
        r += 1
    return r


I14 = np.eye(n, dtype=np.int64)
check("the actions on A[2] (dim 14) are involutions over F_2 and commute",
      all(np.array_equal((A2[x] @ A2[x]) % 2, I14) for x in A2)
      and all(np.array_equal((A2[x] @ A2[y]) % 2, (A2[y] @ A2[x]) % 2) for x in A2 for y in A2))


def inv_dim(names):
    return n - f2_rank(np.vstack([(A2[x] - I14) % 2 for x in names]))


def coinv_dim(names):
    return n - f2_rank(np.hstack([(A2[x] - I14) % 2 for x in names]))


for nm, gens in [("G", ["sigma", "tau"]), ("Gamma", list("efgd")), ("G x Gamma", ["sigma", "tau"] + list("efgd"))]:
    print(f"   dim A[2]^{nm} = {inv_dim(gens)},  dim A[2]_{nm} (coinvariants) = {coinv_dim(gens)}")
r2 = coinv_dim(["sigma", "tau"])
print("   T subset 2 T^dual (length A = rank T = 14) gives T/2T = (1/2 T)/T = A_T[2] = A_Lambda[2] (Galois-equivariant;\n"
      "   the cyclotomic twist is trivial mod 2).  Hence G_Q acts on Br(S~_Qbar)[2] = Hom(T/2T, Z/2) through G and")
check(f"Br(S~_Qbar)[2]^(G_Q) = Hom_G(A_Lambda[2], F_2) has F_2-dimension {r2}; since B[2] = Br(S~_Qbar)[2]^(G_Q), "
      f"the 2-rank of B is exactly {r2} (nonzero, as for any 2-group acting on a nonzero F_2-space)", r2 == 10)
rG = coinv_dim(["sigma", "tau"] + list("efgd"))
print(f"   deck-invariant part: dim Hom_(G x Gamma)(A[2], F_2) = {rG}")

# ================================================================== 3. Frobenius on the CM pieces
print("== 3. Frobenius on T_chi(1): split/inert, v_2(det(1 - F_p)) for p < 200 ==")


def rep2(p, k):
    for y in range(1, int(p**0.5) + 1):
        x2 = p - k * y * y
        if x2 > 0 and sp.sqrt(x2).is_integer:
            return int(sp.sqrt(x2)), y
    return None


def t_Ke(p):               # CM by Q(i): p = x^2 + y^2, x odd: 2(x^2 - y^2); 0 if p = 3 mod 4
    if p % 4 == 3:
        return None
    x, y = rep2(p, 1)
    if x % 2 == 0:
        x, y = y, x
    return 2 * (x * x - y * y)


def t_m2(p, twist):        # CM by Q(sqrt-2): p = x^2 + 2y^2: chi_{-4}(p)^twist 2(x^2 - 2y^2); 0 if p = 5,7 mod 8
    if p % 8 in (5, 7):
        return None
    x, y = rep2(p, 2)
    s = (1 if p % 4 == 1 else -1) if twist else 1
    return s * 2 * (x * x - 2 * y * y)


PIECES = {"K_d": (lambda p: t_m2(p, True), 1), "K_e": (t_Ke, 1), "K_f": (t_Ke, 1), "K_g": (t_Ke, 1),
          "X_oct": (lambda p: t_m2(p, False), 3)}
v2 = lambda n_: sp.multiplicity(2, n_) if n_ else None
table = {}
for p in sp.primerange(3, 200):
    row = {}
    for nm, (fn, mult) in PIECES.items():
        t = fn(p)
        row[nm] = None if t is None else mult * v2(2 * p - t)       # None = inert: eigenvalue p, no information
    table[p] = row
print("     p  p%8   K_d  K_e  K_f  K_g  X_oct   (v_2 of det(1 - F_p | T_chi(1)); '-' = inert, det = 0)")
for p in list(table)[:16]:
    print(f"   {p:4d}  {p % 8}   " + "  ".join(f"{('-' if table[p][k] is None else table[p][k]):>4}" for k in PIECES))
print("   ...")
# Session 6 consistency: P2(t, p) values used there
check("consistency with Session 6 certificates: v_2 P_Kd(3) = 2, v_2 P_Ke(5) = 4, v_2 P_Xoct(3) = 9, v_2 P_Kd(17) = 5",
      table[3]["K_d"] == 2 and table[5]["K_e"] == 4 and table[3]["X_oct"] == 9 and table[17]["K_d"] == 5)
law_ok = True
for p, row in table.items():
    if p % 8 == 3:
        law_ok &= row["K_d"] == 2 and row["X_oct"] == 9 and row["K_e"] is None
    if p % 8 == 5:
        law_ok &= row["K_e"] == 4 and row["K_d"] is None
    if p % 8 == 1:
        law_ok &= row["K_d"] >= 5 and row["K_e"] >= 6 and row["X_oct"] == 3 * row["K_d"]
    if p % 8 == 7:
        law_ok &= row["K_d"] is None and row["K_e"] is None
check("2-adic laws: p = 3 mod 8: v(K_d) = 2 (2p - t = 4x^2), v(X_oct) = 3 x 3 (8y^2, y odd), K_e inert;  "
      "p = 5 mod 8: v(K_e) = 4 (4y^2, y = 2 mod 4), K_d inert;  p = 1 mod 8: v(K_d) >= 5, v(K_e) >= 6;  "
      "p = 7 mod 8: all inert", law_ok)

# ================================================================== 4. bounds for B
print("== 4. bounds for B = (Br(S~_Qbar)[2^oo])^{G_Q}  (contains Br(S~)/Br_1(S~)[2^oo]) ==")
split_all = [p for p in table if all(v is not None for v in table[p].values())]
tot = {p: sum(table[p].values()) for p in split_all}
pmin = min(tot, key=tot.get)
print(f"   whole T: primes split in Q(i) and Q(sqrt-2) (p = 1 mod 8) < 200: {split_all}")
print(f"   v_2 det(1 - F_p | T(1)) = " + ", ".join(f"{p}: {tot[p]}" for p in split_all))
expo = {p: table[p]["K_d"] + table[p]["K_e"] for p in split_all}     # distinct factors: Q(sqrt-2)-type and Q(i)-type
pe = min(expo, key=expo.get)
check(f"order: |B| <= 2^{tot[pmin]} (p = {pmin}); exponent: B is killed by mu_p(1), mu_p = minimal polynomial of F_p/p, "
      f"v_2(mu_p(1)) = v(K_d) + v(K_e) >= {expo[pe]} (p = {pe}): exp(B) | 2^{expo[pe]}",
      tot[pmin] == 38 and expo[pe] == 11)
print(f"   2-rank: rank_2(B) = dim Hom_G(A[2], F_2) = {r2} (part 2)  =>  2^{r2} <= |B| <= 2^38, exp(B) | 2^11")
per = {nm: min(table[p][nm] for p in table if table[p][nm] is not None) for nm in PIECES}
print("   per piece (G_Q-invariants of any Frobenius-stable lattice in T_chi (x) Q_2, lattice-independent):",
      {k: f"<= 2^{v}" for k, v in per.items()})
check("per-piece bounds: K_d <= 2^2 (p = 3), K_e, K_f, K_g <= 2^4 (p = 5), X_oct <= 2^9 (p = 3)",
      per == {"K_d": 2, "K_e": 4, "K_f": 4, "K_g": 4, "X_oct": 9})
# conditional CM-module model for a rank-2 piece with CM by Z[i]: F_p acts by u = pi/pibar, pi primary
O_ok, vmin = True, 99
for p in sp.primerange(5, 200):
    if p % 4 != 1:
        continue
    x, y = rep2(p, 1)
    if x % 2 == 0:
        x, y = y, x
    # pi = x + iy (x odd) gives the eigenvalues pi^2, pibar^2 (t = 2(x^2 - y^2)); u = pi/pibar,
    # 1 - u = (pibar - pi)/pibar = -2iy/pibar, so v_(1+i)(1 - u) = 2 + 2 v_2(y)
    vv = 2 + 2 * sp.multiplicity(2, y)
    O_ok &= (vv == 4) == (p % 8 == 5)
    vmin = min(vmin, vv)
check("CM-module model (K_e as rank-1 Z_2[i]-module, F_p = u_p = pi/pibar): v_(1+i)(1 - u_p) = 4 exactly for p = 5 mod 8, "
      ">= 6 for p = 1 mod 8: the ideal generated by all (1 - u_p) is (1+i)^4 = (4)", O_ok and vmin == 4)
print("   [CONJECTURE / conditional on T_chi (x) Z_2 being a Z_2[CM]-module]  B_e = (O/4)^{c}, O = Z_2[i]:\n"
      "   complex conjugation acts semilinearly; the fixed part of (Z/4)[i] under x -> eps * xbar has order 8 (eps = +-1)\n"
      "   or 4 (eps = +-i).  So |B_e| in {4, 8} per Q(i)-piece; similarly K_d: O/(1 - u_3) with N(1 - u_3) = 2^2.")

# ================================================================== 5. status
print("== 5. a 2-torsion transcendental class? ==")
print("   Br(S~_Qbar)[2]^{G_Q} != 0 (part 2), but Br(S~)/Br_1(S~) = ker(Br(S~_Qbar)^{G_Q} -> H^2(Q, Pic S~_Qbar))\n"
      "   (Hochschild-Serre, H^3(Q, G_m) = 0).  Deciding which classes survive needs the differential d_2 into\n"
      "   H^2(Q, Pic), which is not computed here.  No quaternion algebra was constructed, and the 2-adic\n"
      "   evaluation (Target 2.4) was not attempted.  [OPEN]")
check("summary: B = (Br(S~_Qbar)[2^oo])^(G_Q) has 2-rank exactly 10, 2^10 <= |B| <= 2^38, exponent | 2^11; "
      "Br(S~)/Br_1(S~)[2^oo] is a subgroup of B (not determined)", r2 == 10 and 38 >= r2)
print("ALL PASS" if ok else "SOME FAILED")
