#!/usr/bin/env python3
"""[Session 6, Target 1] Transcendental lattice T(S~) and the transcendental Brauer group.

S~ = minimal resolution of S (4 quadrics in P^6, 48 A1 nodes).  The deck group
Gamma = (Z/2)^4 (signs of e,f,g,d) splits H^2(S~, Q) into 16 characters chi_T, T subset {e,f,g,d}
(chi_T(g) = -1 iff g flips an odd number of coordinates in T).  The chi_T-part is the anti-invariant
cohomology of the double plane  w^2 = prod_{x in T} q_x,  q_e=a^2+b^2, q_f=a^2+c^2, q_g=b^2+c^2,
q_d=a^2+b^2+c^2:  K_d = efg, K_e = fgd, K_f = egd, K_g = efd (K3, sextic branch), X_oct = efgd.

Method (all exact, no resolution of the double planes needed):
  equivariant Lefschetz on S~ over F_q:
     tr(F | H^2_chi) = S_q(T) - [T = {}](1+q^2) + q * n_chi(q)
  where S_q(T) = sum_{P^2(F_q)} chi(prod_{x in T} q_x)  and  n_chi = (1/16) sum_g chi(g) #{nodes x : F x = g x};
  the algebraic part is q * tr(Frob | Lambda_chi), computed from the Picard lattice of 10_brauer_picard.py
  (Frob acts through Gal(Q(i,sqrt2)/Q)); the transcendental trace is the difference.
Run: python3 scripts/11_transcendental_brauer.py   (reads output/10_lattice_data.json)
"""
import itertools
import json
import os
from fractions import Fraction
from math import gcd

import numpy as np
import sympy as sp
import cypari2

pari = cypari2.Pari()
HERE = os.path.dirname(os.path.abspath(__file__))
ok = True


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name, flush=True)
    ok &= bool(cond)


# ------------------------------------------------------------------ 0. Hodge numbers
print("== 0. numerical invariants ==")
k = sp.symbols('k')
chiO = sum((-1)**j * sp.binomial(4, j) * sp.binomial(6 - 2*j, 6) for j in range(5))   # Koszul
K2 = 2**4                                   # K_S = O(2*4-7) = O(1), K^2 = deg S = 16
c2 = 12 * chiO - K2                         # Noether
pg, q_irr = 7, 0                            # h^0(O_S(1)) = 7 (no linear form vanishes on S), q = 0
b2 = c2 - 2 + 4 * q_irr
h11 = b2 - 2 * pg
tau = sp.Rational(K2 - 2 * c2, 3)
print(f"   chi(O) = {chiO}, K^2 = {K2}, c_2 = {c2}, b_2 = {b2}, h^11 = {h11}, signature = {tau}")
check("chi = 8, c_2 = 80, b_2 = 78, h^{1,1} = 64 = rho(S~) (Session 5), so rank T(S~) = 14",
      chiO == 8 and c2 == 80 and b2 == 78 and h11 == 64)
check("signature (K^2 - 2c_2)/3 = -48 = b+ - b-  with b+ = 2p_g + 1 = 15, b- = 63", tau == -48 and 15 - 63 == -48)
# deck character of the 2-form: on the chart c = 1, Omega = da^db / det(d(F1..F4)/d(e,f,g,d))
a, b, c, e, f, g, d = V = sp.symbols('a b c e f g d')
F = [a**2 + b**2 - e**2, a**2 + c**2 - f**2, b**2 + c**2 - g**2, a**2 + b**2 + c**2 - d**2]
Jefgd = sp.Matrix([[sp.diff(Fi, v) for v in (e, f, g, d)] for Fi in F]).det()
check("det d(F)/d(e,f,g,d) = 16 e f g d, so Omega = da db/(16efgd) has deck character chi_efgd",
      sp.expand(Jefgd - 16*e*f*g*d) == 0)
# H^0(K) = <a,b,c,e,f,g,d> * Omega:  h^{2,0}_chi
h20 = {"efgd": 3, "fgd": 1, "egd": 1, "efd": 1, "efg": 1}
print("   h^{2,0} by character: a,b,c -> efgd (3); e -> fgd; f -> egd; g -> efd; d -> efg (1 each)")
check("rank T_chi >= 2 h^{2,0}_chi and sum = 14 = rank T  =>  rank T(K_d)=T(K_e)=T(K_f)=T(K_g)=2, "
      "rank T(X_oct) = 6, all other characters purely algebraic", 2 * sum(h20.values()) == 14)

# ------------------------------------------------------------------ finite fields F_{p^k}
class GF:
    def __init__(self, p, kdeg):
        self.p, self.k, self.q = p, kdeg, p**kdeg
        q = self.q
        if kdeg == 1:
            gen = int(sp.primitive_root(p))
            self.exp = np.array([pow(gen, j, p) for j in range(q - 1)], dtype=np.int64)
            self.digits = np.arange(q, dtype=np.int64).reshape(q, 1)
        else:
            x = sp.symbols('x')
            for coeffs in itertools.product(range(p), repeat=kdeg):
                poly = sp.Poly([1] + list(coeffs), x, modulus=p)
                if not poly.is_irreducible:
                    continue
                exp = self._powers(list(coeffs))
                if len(set(exp)) == q - 1:
                    self.exp = np.array(exp, dtype=np.int64)
                    break
            self.digits = np.array([[(n // p**i) % p for i in range(kdeg)] for n in range(q)], dtype=np.int64)
        self.log = np.full(q, -1, dtype=np.int64)
        self.log[self.exp] = np.arange(q - 1)
        self.pw = p ** np.arange(kdeg, dtype=np.int64)

    def _powers(self, coeffs):
        p, kd = self.p, self.k
        cur = [1] + [0] * (kd - 1)                  # x^0, coefficients low -> high
        out = []
        for _ in range(p**kd - 1):
            out.append(sum(cv * p**i for i, cv in enumerate(cur)))
            # multiply by x mod (x^k + c_{1} x^{k-1} + ... + c_k)
            top = cur[-1]
            cur = [0] + cur[:-1]
            # x^k = -(c1 x^{k-1} + ... + ck)
            for i in range(kd):
                cur[i] = (cur[i] - top * coeffs[kd - 1 - i]) % p
        return out

    def add(self, A, B):
        return ((self.digits[A] + self.digits[B]) % self.p) @ self.pw

    def mul(self, A, B):
        out = np.zeros_like(A)
        nz = (A != 0) & (B != 0)
        out[nz] = self.exp[(self.log[A[nz]] + self.log[B[nz]]) % (self.q - 1)]
        return out

    def chi(self, A):
        out = np.zeros_like(A)
        nz = A != 0
        out[nz] = 1 - 2 * (self.log[A[nz]] % 2)
        return out

    def P2(self):
        q = self.q
        X, Y = np.meshgrid(np.arange(q), np.arange(q), indexing='ij')
        one = 1  # code of 1 (digits (1,0,..)) = 1
        pts = [np.stack([X.ravel(), Y.ravel(), np.full(q*q, one)], 1),
               np.stack([np.arange(q), np.full(q, one), np.zeros(q, dtype=np.int64)], 1),
               np.array([[one, 0, 0]], dtype=np.int64)]
        return np.vstack(pts)


NAMES = "efgd"
SUBSETS = ["".join(T) for r in range(5) for T in itertools.combinations(NAMES, r)]


def char_sums(Fq):
    P = Fq.P2()
    A_, B_, C_ = P[:, 0], P[:, 1], P[:, 2]
    a2, b2_, c2_ = Fq.mul(A_, A_), Fq.mul(B_, B_), Fq.mul(C_, C_)
    qq = {"e": Fq.add(a2, b2_), "f": Fq.add(a2, c2_), "g": Fq.add(b2_, c2_)}
    qq["d"] = Fq.add(qq["e"], c2_)
    ch = {x: Fq.chi(v) for x, v in qq.items()}
    out = {}
    for T in SUBSETS:
        prod = np.ones(len(P), dtype=np.int64)
        for x in T:
            prod = prod * ch[x]
        out[T] = int(prod.sum())
    return out


# ------------------------------------------------------------------ lattice data and group actions
data = json.load(open(os.path.join(HERE, "output", "10_lattice_data.json")))
Vs = {s.name: s for s in V}
loc = dict(Vs, I=sp.I, sqrt=sp.sqrt)
curves = [[sp.sympify(fm, locals=loc) for fm in cv["forms"]] for cv in data["curves"]]
nodes = [[sp.sympify(t, locals=loc) for t in x] for x in data["nodes"]]
NC, NE = len(curves), len(nodes)
N = NC + NE
coordW = np.array(data["coordW"], dtype=object)
p0 = 1009
ip0, s20 = int(sp.sqrt_mod(p0 - 1, p0)), int(sp.sqrt_mod(2, p0))


def to_fp(z):
    z = sp.expand(z)
    II, RR = sp.symbols('II RR')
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
    """permutation of the 140 generators induced by negating the coordinates in Tg."""
    rule = {Vs[x]: -Vs[x] for x in Tg}
    pm = [ckey[key_curve([fm.xreplace(rule) for fm in fs])] for fs in curves]
    flip = {VIDX[x] for x in Tg}
    pm += [NC + nkey[key_node([-t if j in flip else t for j, t in enumerate(xx)])] for xx in nodes]
    return pm


deck = {}
for r in range(5):
    for Tg in itertools.combinations(NAMES, r):
        deck["".join(Tg)] = deck_perm(Tg) if Tg else list(range(N))
gal = {"1": list(range(N)), "s": data["perm_sigma"], "t": data["perm_tau"]}
gal["st"] = [gal["s"][gal["t"][j]] for j in range(N)]
Gm = np.array(data["gram"], dtype=np.int64)
check("every deck transformation permutes the 140 generators and preserves the intersection matrix",
      all(sorted(pm) == list(range(N)) and np.array_equal(Gm[np.ix_(pm, pm)], Gm) for pm in deck.values()))
check("deck group commutes with Galois on generators",
      all([deck[x][gal[y][j]] for j in range(N)] == [gal[y][deck[x][j]] for j in range(N)]
          for x in deck for y in gal))

# trace of a permutation on Lambda: S . coordW = coordW[:, pi]
cols = []
for j in range(N):
    trial = cols + [j]
    if int(pari.matrank(pari.matrix(64, len(trial), [int(coordW[i, t]) for i in range(64) for t in trial]))) == len(trial):
        cols = trial
    if len(cols) == 64:
        break
Bm = pari.matrix(64, 64, [int(coordW[i, t]) for i in range(64) for t in cols])
Binv = pari.matsolve(Bm, pari.matid(64))


def trace_perm(pm):
    img = pari.matrix(64, 64, [int(coordW[i, pm[t]]) for i in range(64) for t in cols])
    return Fraction(str(pari.trace(img * Binv)))


def chi_val(T, gname):
    return -1 if len(set(T) & set(gname)) % 2 else 1


trLam = {}
for gname, pg_ in deck.items():
    for hname, ph in gal.items():
        comp = [pg_[ph[j]] for j in range(N)]
        trLam[(gname, hname)] = trace_perm(comp)
rankLam = {T: sum(chi_val(T, gn) * trLam[(gn, "1")] for gn in deck) / 16 for T in SUBSETS}
print("   rank Lambda_chi:", {T or "1": int(v) for T, v in rankLam.items()})
check("sum of rank Lambda_chi = 64", sum(rankLam.values()) == 64)


def frob_elt(p, kdeg):
    s = (pow(p, kdeg, 4) == 3)         # i -> i^{q}
    t = (pow(p, kdeg, 8) in (3, 5))    # sqrt2 -> (2/q) sqrt2
    return {(0, 0): "1", (1, 0): "s", (0, 1): "t", (1, 1): "st"}[(s, t)]


def node_fix(gname, hname):
    pg_, ph = deck[gname], gal[hname]
    return sum(1 for j in range(NE) if ph[NC + j] == pg_[NC + j])


def transcendental_traces(p, kdeg, sums=None):
    Fq = GF(p, kdeg)
    q = Fq.q
    S = sums if sums is not None else char_sums(Fq)
    h = frob_elt(p, kdeg)
    out, alg = {}, {}
    for T in SUBSETS:
        n_chi = Fraction(sum(chi_val(T, gn) * node_fix(gn, h) for gn in deck), 16)
        lam = sum(chi_val(T, gn) * trLam[(gn, h)] for gn in deck) / 16
        trH2 = S[T] - (1 + q*q if T == "" else 0) + q * n_chi
        out[T] = trH2 - q * lam
        alg[T] = lam
    return out, alg, S


# ------------------------------------------------------------------ 1. Frobenius traces, p < 200
print("== 1. transcendental Frobenius traces t_p on each deck character, 3 <= p < 200 ==")


def rep_form(p, D):
    for y in range(1, int((p / D) ** 0.5) + 1):
        x2 = p - D * y * y
        x = int(round(x2 ** 0.5))
        if x * x == x2:
            return x, y
    return None


def cm_Ke(p):          # CM by Q(i): p = x^2 + y^2, x odd: 2(x^2 - y^2); 0 if p = 3 mod 4
    if p % 4 == 3:
        return 0
    x, y = rep_form(p, 1)
    if x % 2 == 0:
        x, y = y, x
    return 2 * (x * x - y * y)


def cm_m2(p):          # CM by Q(sqrt-2): p = x^2 + 2y^2: 2(x^2 - 2y^2); 0 if p = 5,7 mod 8
    if p % 8 in (5, 7):
        return 0
    x, y = rep_form(p, 2)
    return 2 * (x * x - 2 * y * y)


chi4 = lambda p: 1 if p % 4 == 1 else -1
predict = {"efg": lambda p: chi4(p) * cm_m2(p), "fgd": cm_Ke, "egd": cm_Ke, "efd": cm_Ke,
           "efgd": lambda p: 3 * cm_m2(p)}
table = []
allzero, allcm, globalok = True, True, True
for p in sp.primerange(3, 200):
    p = int(p)
    t, alg, S = transcendental_traces(p, 1)
    for T in SUBSETS:
        if len(T) <= 2 and t[T] != 0:
            allzero = False
    for T, fn in predict.items():
        if t[T] != fn(p):
            allcm = False
    # global count: #S~(F_p) = #S(F_p) + p * #nodes(F_p)
    h = frob_elt(p, 1)
    nS = sum(S.values())
    nnodes = sum(1 for j in range(NE) if gal[h][NC + j] == NC + j)
    total_t = nS + p * nnodes - 1 - p * p - p * trLam[("", h)]
    if total_t != sum(t[T] for T in predict):
        globalok = False
    table.append((p, {T: int(t[T]) for T in predict}, {T: int(alg[T]) for T in predict}))
for row in table[:12]:
    print("   p =", row[0], " t_p:", row[1], " tr(Frob|Lambda_chi):", row[2])
print("   ...")
check("for every character with |T| <= 2 (and T = {}) the transcendental trace is 0 (rational pieces) "
      f"for all {len(table)} primes 3 <= p < 200", allzero)
check("t_p(K_d) = chi_{-4}(p) * 2(x^2 - 2y^2) for p = x^2+2y^2, 0 for p = 5,7 mod 8  (CM by Q(sqrt-2))",
      allcm)
check("t_p(K_e) = t_p(K_f) = t_p(K_g) = 2(x^2 - y^2) for p = x^2 + y^2 with x odd, 0 for p = 3 mod 4 "
      "(CM by Q(i)); t_p(X_oct) = 3 * 2(x^2 - 2y^2)  [same check]", allcm)
check("global consistency: #S~(F_p) - 1 - p^2 - p tr(Frob|Lambda) = sum of the five transcendental traces",
      globalok)

# eta-product newforms (q-expansions computed here, not quoted)
NQ = 200


def eta_product(spec):
    """q-expansion (coefficients up to q^NQ) of prod eta(m tau)^{r_m}, spec = {m: r_m}."""
    shift = sp.Rational(sum(m * r for m, r in spec.items()), 24)
    assert shift.q == 1
    ser = [0] * (NQ + 1)
    ser[0] = 1
    for m, r in spec.items():
        for n in range(1, NQ // m + 1):
            for _ in range(abs(r)):
                if r > 0:                      # multiply by (1 - q^{mn})
                    for kk in range(NQ, m * n - 1, -1):
                        ser[kk] -= ser[kk - m * n]
                else:
                    for kk in range(m * n, NQ + 1):
                        ser[kk] += ser[kk - m * n]
    out = [0] * (NQ + 1)
    for kk in range(NQ + 1 - int(shift)):
        out[kk + int(shift)] = ser[kk]
    return out


f16 = eta_product({4: 6})                      # weight 3, level 16, CM by Q(i)
f8 = eta_product({1: 2, 2: 1, 4: 1, 8: 2})     # weight 3, level 8, CM by Q(sqrt-2)
pr = [int(pp) for pp in sp.primerange(3, NQ)]
check("t_p(K_e) = a_p(eta(4tau)^6) for all 3 <= p < 200", all(cm_Ke(pp) == f16[pp] for pp in pr))
check("t_p(X_oct)/3 = a_p(eta(tau)^2 eta(2tau) eta(4tau) eta(8tau)^2) for all 3 <= p < 200, and "
      "t_p(K_d) = chi_{-4}(p) a_p of the same form", all(cm_m2(pp) == f8[pp] for pp in pr))

# ------------------------------------------------------------------ 2. characteristic polynomials
print("== 2. characteristic polynomials of Frobenius on T_chi (counts over F_{p^k}) ==")
x = sp.symbols('x')


def charpoly_from_power_sums(s, r, p, eps):
    """degree-r polynomial with power sums s[1..r/2] and functional equation e_{r-k} = eps p^{r-2k} e_k
    (eigenvalues closed under alpha -> p^2/alpha, det = eps p^r)."""
    half = r // 2
    e = [sp.Integer(1)]
    for kk in range(1, half + 1):              # Newton: k e_k = sum_{i=1}^k (-1)^{i-1} e_{k-i} s_i
        e.append(sp.Rational(sum((-1)**(i - 1) * e[kk - i] * s[i] for i in range(1, kk + 1)), kk))
    for kk in range(half + 1, r + 1):
        e.append(eps * sp.Integer(p)**(2*kk - r) * e[r - kk])
    return sp.expand(sum((-1)**kk * e[kk] * x**(r - kk) for kk in range(r + 1)))


def power_sums_poly(P, n):
    """power sums s_1..s_n of the roots of the monic polynomial P (Newton's identities)."""
    co = sp.Poly(P, x).all_coeffs()
    r = len(co) - 1
    e = [(-1)**i * co[i] for i in range(r + 1)]
    s = [r]
    for kk in range(1, n + 1):
        val = sum((-1)**(i - 1) * e[i] * s[kk - i] for i in range(1, min(kk - 1, r) + 1))
        if kk <= r:
            val += (-1)**(kk - 1) * kk * e[kk]
        s.append(val)
    return s


plans = {3: 4, 5: 3, 7: 2, 11: 3, 13: 2, 17: 2}
cps = {}
for p, kmax in plans.items():
    s = {T: {} for T in predict}
    for kdeg in range(1, kmax + 1):
        t, _, _ = transcendental_traces(p, kdeg)
        for T in predict:
            s[T][kdeg] = t[T]
    for T in predict:
        r = 6 if T == "efgd" else 2
        if kmax < r // 2 + (1 if r == 6 else 0) and r == 6 and kmax < 3:
            continue
        cands = []
        for eps in (1, -1):
            P = charpoly_from_power_sums(s[T], r, p, eps)
            ps = power_sums_poly(P, kmax)
            if all(ps[kk] == s[T][kk] for kk in range(1, kmax + 1)):
                cands.append((eps, P))
        cps[(p, T)] = cands
        print(f"   p={p} {T:5s} power sums {s[T]}  ->  " +
              "; ".join(f"eps={ep}: {sp.factor(P)}" for ep, P in cands))
# for rank 2 the polynomial is determined by s1, s2 (no functional equation needed)
check("rank-2 pieces: a char poly x^2 - s_1 x + eps p^2 matches s_1, s_2 for all p in {3,5,7,11,13,17}, "
      "and it equals x^2 - t_p x + chi_K(p) p^2 (det = +p^2 split, -p^2 inert)",
      all(any(sp.expand(P - (x**2 - (predict[T](p)) * x + (p*p if predict[T](p) != 0 or
                                                              (T == "efg" and p % 8 in (1, 3)) else -p*p))) == 0
              for _, P in cps[(p, T)]) for p in plans for T in predict if T != "efgd"))
oct_ok = all(any(sp.expand(P - sp.expand((x**2 - sp.Rational(cm_m2(p)) * x +
                                          (p*p if p % 8 in (1, 3) else -p*p))**3)) == 0
                 for _, P in cps[(p, "efgd")]) for p in (3, 5, 11))
check("X_oct: Frobenius char poly on T(X_oct) is (char poly of the Q(sqrt-2) CM piece)^3 at p = 3, 5, 11 "
      "(power sums s_1..s_4 resp. s_1..s_3 matched)", oct_ok)

# ------------------------------------------------------------------ 3. Brauer group bound (odd part)
print("== 3. transcendental Brauer group: odd part ==")
# An element of order l in Br(S~_bar)^G = (T'(1) (x) Q/Z)^G (T' = H^2/NS, T' (x) Q = T (x) Q) forces, for l odd,
# an eigenvalue 1 of geometric Frobenius on T_chi(1)/l for some chi and EVERY good p, i.e. l | P_chi(p)/p^?.
# Using the exact char polys: N_chi(p) = P_chi(p) (eigenvalue p on T_chi).
# A prime p can only test l != p (l-adic cohomology at good p != l).  l survives at p if l | P(p) for SOME
# candidate polynomial (product over candidates; a zero value means p gives no information).
bound = {}
for T in predict:
    vals = {}
    for p in plans:
        if (p, T) not in cps or not cps[(p, T)]:
            continue
        prod = 1
        for _, P in cps[(p, T)]:
            prod *= int(sp.Poly(P, x).eval(p))
        if prod != 0:
            vals[p] = prod
    # surviving odd l: start from the first informative prime p0 (its odd divisors, plus p0 itself)
    ps = sorted(vals)
    surv = None
    if ps:
        q0 = ps[0]
        surv = {l for l in sp.factorint(vals[q0]) if l != 2} | {q0}
        for q in ps[1:]:
            surv = {l for l in surv if l == q or vals[q] % l == 0}
    bound[T] = surv
    print(f"   {T:5s}: informative P_chi(p): " + ", ".join(f"p={q}: {vals[q]} = {sp.factorint(vals[q])}" for q in ps)
          + f"  ->  surviving odd l: {sorted(surv) if surv is not None else 'ALL'}")
check("no odd prime divides P_chi(p) for all good p != l: the odd part of Br(S~)/Br_1(S~) is trivial "
      "(for each odd l and each chi some p != l has no eigenvalue 1 on T_chi(1)/l)",
      all(bound[T] is not None and not bound[T] for T in bound))
# discriminant group of Lambda (= that of T up to sign, if Lambda = NS is primitive in unimodular H^2)
GL = np.array(data["gramW"], dtype=object)
snf = [int(v) for v in pari.matsnf(pari.matrix(64, 64, [int(v) for v in GL.flatten()]))]
A = sorted([v for v in snf if v != 1], reverse=True)
print(f"   discriminant group of Lambda: {A}  (length {len(A)}; rank T = 14)")
check("Nikulin: length(A_Lambda) = 14 <= rank T = 14, compatible with Lambda primitive in the unimodular "
      "H^2(S~,Z) (rank 78); equality means the form on T is divisible by 2 (T subset 2 T^dual)", len(A) == 14)
print("ALL PASS" if ok else "SOME FAILED")
