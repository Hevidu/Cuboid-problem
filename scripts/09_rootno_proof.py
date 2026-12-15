#!/usr/bin/env python3
"""[Session 5, Target 1] Verification of every step in the proof of the root-number laws (L1), (L2').

Notation: (A, B, E) primitive Pythagorean triple, A = m^2-n^2 odd leg, B = 2mn even leg, E = m^2+n^2,
gcd(m,n)=1, m,n of opposite parity, v = v_2(B) >= 2.  The five curves (all with full 2-torsion):
    cfg : x(x+A^2)(x+B^2)      cAd : x(x+A^2)(x+E^2)      cBd : x(x+B^2)(x+E^2)
    fgd : (x+A^2)(x+B^2)(x+E^2)                            all : (x+B^2E^2)(x+A^2E^2)(x+A^2B^2)
(cfd/cgd of 07_rootno_parity.py are cAd/cBd up to the order of the legs; `all` is the Weierstrass
model [0,k2,0,k1k3,k3^2] used there.)

Sections:
  1. symbolic identities (Frey substitution, twists, discriminants, c4, node slopes);
  2. 2-adic congruences on (m, n) mod 64 used in the proof;
  3. Tate's algorithm (elllocalred) at 2 on representatives of every class (m, n) mod 16 and of every
     v_2(B) = 2..9: Kodaira type, conductor exponent, w_2 — compared with the predicted values;
  4. odd primes: predicted (multiplicative, split iff r-s is a square) vs PARI on all faces E <= 3000;
  5. global check of (L1), (L2') from the local factors; parity-forcing test by congruence classes.
Run: python3 scripts/09_rootno_proof.py
"""
from collections import Counter, defaultdict
from math import gcd

import cypari2
from sympy import symbols, expand, factor, simplify, sympify

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
ok = True


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok &= bool(cond)


m, n, x, X, Y, a, b = symbols('m n x X Y a b')
A_, B_, E_ = m**2 - n**2, 2*m*n, m**2 + n**2

# ---------------- 1. symbolic identities ----------------
# Frey substitution: y^2 = x(x-a)(x+b), x = 4X, y = 8Y + 4X  ->  Y^2 + XY = X^3 + ((b-a-1)/4) X^2 - (ab/16) X
y = 8*Y + 4*X
lhs = expand((y**2 - (4*X)*(4*X - a)*(4*X + b))/64)
rhs = expand(Y**2 + X*Y - X**3 - (b - a - 1)/4*X**2 + a*b/16*X)
check("Frey substitution x=4X, y=8Y+4X gives Y^2+XY = X^3+((b-a-1)/4)X^2-(ab/16)X", simplify(lhs - rhs) == 0)
# discriminant and c4 of y^2 = x(x-a)(x+b) and of the Frey model
E0 = pari.ellinit([0, pari('b-a'), 0, pari('-a*b'), 0])
check("Delta(x(x-a)(x+b)) = 16 a^2 b^2 (a+b)^2", pari(E0[11]) == pari('16*a^2*b^2*(a+b)^2'))
check("c4(x(x-a)(x+b)) = 16 (a^2+ab+b^2)", pari(E0[9]) == pari('16*(a^2+a*b+b^2)'))
# Frey data (a, b) for each curve (after a translation x -> x + r), and twists
frey = {
    "cfg": (-A_**2, B_**2, "roots 0,-A^2,-B^2 (no shift)"),
    "cBd": (-E_**2, B_**2, "roots 0,-E^2,-B^2 (no shift)"),
    "all": (E_**2*(B_**2 - A_**2), -B_**4, "shift x -> x - B^2E^2: roots 0, E^2(B^2-A^2), B^4"),
    "cAd~": (-A_**2, -B_**2, "cAd = (-1)-twist of x(x+A^2)(x-B^2)"),
    "fgd~": (B_**2 - A_**2, -B_**2, "fgd = (-1)-twist of x(x-(B^2-A^2))(x-B^2) = cfg shifted"),
}
roots = {"cfg": [0, -A_**2, -B_**2], "cBd": [0, -B_**2, -E_**2], "cAd": [0, -A_**2, -E_**2],
         "fgd": [-A_**2, -B_**2, -E_**2], "all": [-B_**2*E_**2, -A_**2*E_**2, -A_**2*B_**2]}
def same_roots(r1, r2):
    return sorted(map(lambda t: str(expand(t)), r1)) == sorted(map(lambda t: str(expand(t)), r2))
for nm, shift in [("cfg", 0), ("cBd", 0), ("all", B_**2*E_**2)]:
    aa, bb, desc = frey[nm]
    check(f"{nm}: {desc} equals Frey form x(x-a)(x+b) with a={factor(aa)}, b={factor(bb)}",
          same_roots([r + shift for r in roots[nm]], [0, aa, -bb]))
# twists by -1: y^2=f(x) has (-1)-twist y^2 = -f(-x)
for nm, shift in [("cAd", A_**2), ("fgd", A_**2)]:
    aa, bb, desc = frey[nm + "~"]
    tw = [-(0), -aa, bb]             # roots of -f(-x) where f has roots 0, a, -b
    check(f"{nm}: {desc}", same_roots([r + shift for r in roots[nm]], tw))
check("cAd ≅ cBd^(-1): Frey curve x(x+A^2)(x-B^2) of cAd has the roots of cBd shifted by B^2",
      same_roots([r + B_**2 for r in roots["cBd"]], [0, -A_**2, B_**2]))
check("fgd ≅ cfg^(-1): Frey curve of fgd has the roots of cfg shifted by B^2",
      same_roots([r + B_**2 for r in roots["cfg"]], [0, B_**2 - A_**2, B_**2]))
# a + b and discriminant valuations
for nm in ["cfg", "cBd", "all", "cAd~", "fgd~"]:
    aa, bb, _ = frey[nm]
    print(f"   {nm}: a+b = {factor(expand(aa + bb))};  Frey-model Delta = a^2 b^2 (a+b)^2 / 256 = "
          f"{factor(expand(aa**2*bb**2*(aa+bb)**2))}/256")
check("all: a + b = -A^4", expand(frey["all"][0] + frey["all"][1] + A_**4) == 0)

# ---------------- 2. 2-adic congruences ----------------
cls = defaultdict(set)
for mm in range(64):
    for nn in range(64):
        if (mm - nn) % 2 == 0:
            continue
        A, B, E = mm*mm - nn*nn, 2*mm*nn, mm*mm + nn*nn
        if B % 64 == 0:
            continue                       # v_2(B) >= 6 not determined mod 64; covered by v>=3 rows
        v = 0; bb = B
        while bb % 2 == 0:
            bb //= 2; v += 1
        vv = min(v, 3)
        cls[vv].add((A*A % 16, E*E % 16, A % 8 in (1, 7)))
print("   (v_2(B) capped at 3) -> {(A^2 mod 16, E^2 mod 16, A = ±1 mod 8)}:", dict(cls))
check("v_2(B)=2  =>  A^2 ≡ E^2 ≡ 9 (mod 16) and A ≡ ±3 (mod 8), i.e. (2/A) = -1",
      cls[2] == {(9, 9, False)})
check("v_2(B)>=3 =>  A^2 ≡ E^2 ≡ 1 (mod 16) and A ≡ ±1 (mod 8), i.e. (2/A) = +1",
      cls[3] == {(1, 1, True)})
# Frey hypotheses a ≡ -1 (mod 4) [indeed mod 8], 16 | b, and parity of a2 = (b-a-1)/4, a4 = -ab/16
def frey_num(nm, mm, nn):
    sub = {m: mm, n: nn}
    return int(frey[nm][0].subs(sub)), int(frey[nm][1].subs(sub))
par = defaultdict(set)
for mm in range(1, 200):
    for nn in range(1, mm):
        if (mm - nn) % 2 == 0 or gcd(mm, nn) != 1:
            continue
        B = 2*mm*nn; v = 0
        while B % 2 == 0:
            B //= 2; v += 1
        for nm in ["cfg", "cBd", "all", "cAd~", "fgd~"]:
            aa, bb = frey_num(nm, mm, nn)
            a2 = (bb - aa - 1)//4; a4 = -aa*bb//16
            par[(nm, min(v, 3))].add((aa % 8, bb % 16 == 0, (bb - aa - 1) % 4 == 0, a2 % 2, a4 % 2,
                                     (aa*aa + aa*bb + bb*bb) % 2))
print("   (curve, v capped 3) -> {(a mod 8, 16|b, 4|(b-a-1), a2 mod 2, a4 mod 2, c4' mod 2)}:")
for k in sorted(par):
    print("     ", k, sorted(par[k]))
check("Frey hypotheses hold for all five models: a ≡ -1 (mod 8), 16 | b; c4' = a^2+ab+b^2 odd",
      all(all(t[0] == 7 and t[1] and t[2] and t[5] == 1 for t in s) for s in par.values()))
check("a2 even and a4 even for cfg, cBd (v>=3) and all (all v): node at (0,0) with split tangent",
      all(t[3] == 0 and t[4] == 0 for k, s in par.items() for t in s
          if (k[0] in ("cfg", "cBd") and k[1] == 3) or k[0] == "all"))

# ---------------- 3. Tate's algorithm at 2 on every class ----------------
def cubic(r):
    r1, r2, r3 = r
    return [0, -(r1 + r2 + r3), 0, r1*r2 + r1*r3 + r2*r3, -r1*r2*r3]
def curves_num(mm, nn):
    sub = {m: mm, n: nn}
    return {k: cubic([int(sympify(t).subs(sub)) for t in r]) for k, r in roots.items()}
def kod(code):
    code = int(code)
    if code == 1: return "I0"
    if code > 4: return f"I{code-4}"
    if code < -4: return f"I{-code-4}*"
    return {2: "II", 3: "III", 4: "IV", -1: "I0*", -2: "II*", -3: "III*", -4: "IV*"}[code]
def predicted2(nm, v):
    """(Kodaira, f_2, w_2) predicted by the proof."""
    if nm in ("cfg", "cBd"):
        return ("I0", 0, 1) if v == 2 else (f"I{4*v-8}", 1, -1)
    if nm == "all":
        return (f"I{8*v-8}", 1, -1)
    return (None, 4, -1)                      # cAd, fgd: additive (I*_n), w_2 = chi_{-4}(-1) = -1
rows2 = defaultdict(set)
bad = []
reps = 0
for mm0 in range(16):
    for nn0 in range(16):
        if (mm0 - nn0) % 2 == 0:
            continue
        for k in range(4):                     # several representatives per class
            mm, nn = mm0 + 16*(k + 1), nn0 + 16*(2*k + 1)
            if gcd(mm, nn) != 1 or mm == nn:
                continue
            reps += 1
            Bv = 2*mm*nn; v = 0
            while Bv % 2 == 0:
                Bv //= 2; v += 1
            for nm, ai in curves_num(mm, nn).items():
                Ec = pari.ellinit(ai)
                lr = pari.elllocalred(Ec, 2)
                got = (kod(lr[1]), int(lr[0]), int(pari.ellrootno(Ec, 2)))
                rows2[(nm, v)].add(got)
                pk, pf, pw = predicted2(nm, v)
                if (pk is not None and pk != got[0]) or pf != got[1] or pw != got[2]:
                    bad.append((mm, nn, nm, got, (pk, pf, pw)))
# large v_2(B): n = 2^k * odd
for vv in range(2, 10):
    for odd in (1, 3, 5, 7, 9, 11, 13, 15):
        nn = 2**(vv - 1) * odd
        for mm in (nn + 1, nn + 3, 2*nn + 1, 3*nn + 2 if (3*nn + 2) % 2 else 3*nn + 1):
            if gcd(mm, nn) != 1 or (mm - nn) % 2 == 0:
                continue
            reps += 1
            for nm, ai in curves_num(mm, nn).items():
                Ec = pari.ellinit(ai)
                lr = pari.elllocalred(Ec, 2)
                got = (kod(lr[1]), int(lr[0]), int(pari.ellrootno(Ec, 2)))
                rows2[(nm, vv)].add(got)
                pk, pf, pw = predicted2(nm, vv)
                if (pk is not None and pk != got[0]) or pf != got[1] or pw != got[2]:
                    bad.append((mm, nn, nm, got, (pk, pf, pw)))
print(f"   Tate's algorithm at 2 on {reps} representatives (all classes mod 16, v_2(B) = 2..9):")
for k in sorted(rows2):
    print("     ", k, sorted(rows2[k]))
check("2-adic Kodaira type, f_2 and w_2 match the proof on every representative", not bad)
if bad:
    print("   mismatches:", bad[:10])

# ---------------- 4. odd primes ----------------
def faces(emax):
    out = []
    for mm in range(2, 60):
        for nn in range(1, mm):
            if (mm - nn) % 2 == 1 and gcd(mm, nn) == 1 and mm*mm + nn*nn <= emax:
                out.append((mm, nn))
    return out
def legendre(t, l):
    t %= l
    return 0 if t == 0 else (1 if pow(t, (l - 1)//2, l) == 1 else -1)
def predicted_odd(r, l):
    """Odd l: if exactly two roots coincide mod l (node at r0, third root s): multiplicative,
    w = -(r0 - s / l).  If no two coincide: good, w = +1."""
    r = [int(t) for t in r]
    pairs = [(i, j) for i in range(3) for j in range(i + 1, 3) if (r[i] - r[j]) % l == 0]
    if not pairs:
        return ("good", 0, 1)
    assert len(pairs) == 1, "triple root mod l"
    i, j = pairs[0]; k = 3 - i - j
    return ("mult", 1, -legendre(r[i] - r[k], l))
badodd, cnt = [], 0
for (mm, nn) in faces(3000):
    sub = {m: mm, n: nn}
    for nm, r in roots.items():
        rr = [int(sympify(t).subs(sub)) for t in r]
        Ec = pari.ellinit(cubic(rr))
        for l in pari.factor(abs(int(pari.ellglobalred(Ec)[0])))[0]:
            l = int(l)
            if l == 2:
                continue
            cnt += 1
            lr = pari.elllocalred(Ec, l)
            pred = predicted_odd(rr, l)
            got = (int(lr[0]), int(pari.ellrootno(Ec, l)))
            if got != (pred[1], pred[2]) or not kod(lr[1]).startswith("I") or kod(lr[1]).endswith("*"):
                badodd.append((mm, nn, nm, l, got, pred))
check(f"odd l: every bad odd prime of every curve (477 faces, {cnt} cases) is multiplicative (I_n), "
      f"f=1, w_l = -((r0-s)/l)", not badodd)

# node slopes: which r0 - s occurs, by where l divides
slopes = {
    "cfg": {"A": "B^2", "B": "A^2", "B^2-A^2": "-A^2"},
    "cAd": {"A": "E^2", "B": "-A^2", "E": "A^2"},
    "cBd": {"A": "-B^2", "B": "E^2", "E": "B^2"},
    "fgd": {"A": "-B^2", "B": "-A^2", "B^2-A^2": "B^2"},
    "all": {"A": "B^2E^2", "B": "A^2E^2", "E": "A^2B^2", "B^2-A^2": "-B^4"},
}
print("   node data r0 - s mod l (square => split, w=-1; -square => w = -chi_{-4}(l)):")
for k, d in slopes.items():
    print("     ", k, d)

# ---------------- 5. global laws and parity forcing ----------------
def kron2(t):
    return 1 if t % 8 in (1, 7) else -1
def chi4(l):
    return 1 if l % 4 == 1 else -1
from sympy import factorint
L1 = L2 = 0
eps_by_class = defaultdict(set)
F = faces(3000)
for (mm, nn) in F:
    A, B, E = mm*mm - nn*nn, 2*mm*nn, mm*mm + nn*nn
    sub = {m: mm, n: nn}
    eps = {}
    for nm, r in roots.items():
        eps[nm] = int(pari.ellrootno(pari.ellinit(cubic([int(sympify(t).subs(sub)) for t in r]))))
    p1 = kron2(A)
    for l in factorint(A*B*E*abs(B*B - A*A)):
        if l != 2: p1 *= -chi4(l)
    p2 = kron2(A)
    for l in factorint(A*B*abs(B*B - A*A)):
        if l != 2: p2 *= chi4(l)
    L1 += p1 == eps["cAd"]*eps["cBd"]*eps["all"]
    L2 += p2 == eps["cfg"]*eps["fgd"]
    for mod in (16, 32):
        eps_by_class[(mod, mm % mod, nn % mod)].add(tuple(eps[k] for k in ("cfg", "cAd", "cBd", "fgd", "all")))
check(f"(L1) holds on all {len(F)} faces with E <= 3000", L1 == len(F))
check(f"(L2') holds on all {len(F)} faces with E <= 3000", L2 == len(F))
forced = {k: v for k, v in eps_by_class.items() if len(v) == 1 and len([1 for (mm, nn) in F
          if (mm % k[0], nn % k[0]) == k[1:]]) >= 3}
print(f"   classes (m,n) mod 16/32 with >= 3 faces and a constant 5-tuple of root numbers: {len(forced)}")
multi = sum(1 for k, v in eps_by_class.items() if len(v) > 1)
print(f"   classes with more than one 5-tuple: {multi} of {len(eps_by_class)}")
check("no congruence class mod 16 forces all five root numbers (each class with >=3 faces varies)",
      all(not (k[0] == 16 and len(v) == 1) for k, v in forced.items()))
print("ALL PASS" if ok else "SOME FAILED")
raise SystemExit(0 if ok else 1)
