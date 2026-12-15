#!/usr/bin/env python3
"""[Target 3, session 4] High-rank probe on the hard faces (all five quotients of rank >= 1).

For the 46 hard faces of 04_face_survey_E3000.txt:
  * exact rank of E_cfg : Y^2 = X(X+P^2)(X+Q^2) (ellrank lower = upper bound) and saturated
    generators (ellsaturation);
  * for the highest-rank faces, every combination R = n_1 P_1 + ... + n_r P_r + T with |n_i| <= NMAX
    and T torsion; R gives an Euler brick with face (P, Q) iff X(R) = c^2 > 0 and X+P^2, X+Q^2 are
    squares (i.e. R in 2E(Q), up to the torsion translate).  For each brick we test X + E^2 (space
    diagonal) and record how close it is to a square.
Run: python3 scripts/08_high_rank_probe.py [NMAX] [TOP]
"""
import itertools
import sys
from fractions import Fraction
from math import gcd, isqrt, log10

import cypari2

pari = cypari2.Pari()
pari.allocatemem(4 * 10**9)
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5
TOP = int(sys.argv[2]) if len(sys.argv) > 2 else 6

HARD = [(161, 240, 289), (44, 483, 485), (33, 544, 545), (200, 609, 641), (315, 572, 653), (429, 700, 821),
        (287, 816, 865), (45, 1012, 1013), (448, 975, 1073), (517, 1044, 1165), (245, 1188, 1213),
        (140, 1221, 1229), (280, 1209, 1241), (799, 960, 1249), (748, 1035, 1277), (51, 1300, 1301),
        (931, 1020, 1381)]


def load_hard():
    """Read the full list of hard faces from the E<=3000 survey output (fallback: built-in head)."""
    try:
        txt = open("scripts/output/04_face_survey_E3000.txt").read()
        line = [l for l in txt.splitlines() if l.startswith("(c)")][0]
        lst = line.split("all:")[1].strip()
        return [tuple(int(x) for x in t.strip(" ()").split(",")) for t in lst.strip("[]").split("),")]
    except Exception:
        return HARD


def sq(x):
    x = Fraction(x)
    return x >= 0 and isqrt(x.numerator) ** 2 == x.numerator and isqrt(x.denominator) ** 2 == x.denominator


def sqfree_kernel(N):
    """Squarefree part of a positive integer (trial division up to 10^6, rest kept)."""
    N = abs(N)
    if N == 0:
        return 0
    k, p = 1, 2
    while p * p <= N and p < 10**6:
        e = 0
        while N % p == 0:
            N //= p; e += 1
        if e % 2:
            k *= p
        p += 1 if p == 2 else 2
    if N > 1:
        k *= N if isqrt(N) ** 2 != N else 1
    return k


def cubic(r1, r2, r3):
    return [0, -(r1 + r2 + r3), 0, r1 * r2 + r1 * r3 + r2 * r3, -r1 * r2 * r3]


def torsion(E):
    t = pari.elltors(E)
    pts = [[0]]
    for g, o in zip(t[2], [int(x) for x in t[1]]):
        new = []
        for Pt in pts:
            R = Pt
            for _ in range(o):
                new.append(R); R = pari.elladd(E, R, g)
        pts = new
    return pts


def main():
    hard = load_hard()
    print(f"hard faces (all five quotients rank >= 1, E <= 3000): {len(hard)}")
    info = []
    for (P, Q, E) in hard:
        Ec = pari.ellinit(cubic(0, -P * P, -Q * Q))
        r = pari.ellrank(Ec, 3)
        lo, hi = int(r[0]), int(r[1])
        gens = pari.ellsaturation(Ec, r[3], 100) if lo > 0 else []
        info.append(((P, Q, E), lo, hi, Ec, gens))
        print(f"  {(P, Q, E)}: rank E_cfg in [{lo},{hi}]  N = {pari.ellglobalred(Ec)[0]}")
    exact = [x for x in info if x[1] == x[2]]
    print(f"faces with exact rank (lower = upper): {len(exact)}/{len(info)}")
    top = sorted(exact, key=lambda x: (-x[1], x[0][2]))[:TOP]
    print(f"\nprobing the top {len(top)} faces by rank, |n_i| <= {NMAX}:")
    summary = []
    for (P, Q, E), rk, _, Ec, gens in top:
        gens = list(gens)
        print(f"\n face {(P, Q, E)}  rank {rk}  generators (saturated):")
        for g in gens:
            print("    ", g, " canonical height", pari.ellheight(Ec, g))
        T = torsion(Ec)
        bricks, tested = [], 0
        rng = range(-NMAX, NMAX + 1)
        for ns in itertools.product(rng, repeat=len(gens)):
            if all(v == 0 for v in ns):
                continue
            base = [0]
            for nv, g in zip(ns, gens):
                base = pari.elladd(Ec, base, pari.ellmul(Ec, g, nv))
            for t in T:
                R = pari.elladd(Ec, base, t)
                if len(R) == 1:
                    continue
                tested += 1
                X = Fraction(str(R[0]))
                if X > 0 and sq(X) and sq(X + P * P) and sq(X + Q * Q):
                    D2 = X + E * E
                    num, den = D2.numerator, D2.denominator
                    hit = sq(D2)
                    ker = sqfree_kernel(num) * sqfree_kernel(den)
                    c = Fraction(isqrt(X.numerator), isqrt(X.denominator))
                    rel = abs(float(D2) ** 0.5 - round(float(D2) ** 0.5 * den) / den) if not hit else 0.0
                    bricks.append((ns, c, hit, ker, len(str(num))))
        # dedupe bricks by c
        seen = {}
        for b in bricks:
            seen.setdefault(abs(b[1]), b)
        bricks = sorted(seen.values(), key=lambda b: (len(str(b[1].denominator)), b[3]))
        hits = [b for b in bricks if b[2]]
        print(f"   points tested: {tested}; distinct Euler bricks (c>0) found: {len(bricks)}; perfect: {len(hits)}")
        for ns, c, hit, ker, ln in bricks[:6]:
            cc = str(c) if len(str(c)) < 70 else f"{str(c)[:30]}...({len(str(c.numerator))}/{len(str(c.denominator))} digits)"
            print(f"     n={ns}: c = {cc}; X+E^2 square? {hit}; log10 squarefree kernel of X+E^2 = {log10(ker):.1f} (digits of num = {ln})")
        summary.append(((P, Q, E), rk, len(bricks), len(hits),
                        min((log10(b[3]) / max(1, b[4]) for b in bricks), default=None)))
    print("\nSUMMARY (face, rank, #bricks, #perfect, min log10(kernel)/digits [1.0 = no structure])")
    for s in summary:
        print("  ", s)


if __name__ == "__main__":
    main()
