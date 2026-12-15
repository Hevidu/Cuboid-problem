#!/usr/bin/env python3
"""
[Target 2] Survey of all primitive Pythagorean faces (P, Q, E), E <= EMAX.

Any primitive Pythagorean triple can be the (a, b) face of a perfect cuboid (up to scaling), so for
each face we compute the five elliptic quotients of the fixed-face curve C_t (t = Q/P), see
scripts/03_elliptic_quotients.py:
    E_cfg : Y^2 = X (X+P^2)(X+Q^2)        E_cfd : Y^2 = X (X+P^2)(X+E^2)   (= E_{P,E})
    E_cgd : Y^2 = X (X+Q^2)(X+E^2)  (= E_{Q,E})
    E_fgd : Y^2 = (X+P^2)(X+Q^2)(X+E^2)   E_all : Y^2 = X (X+P^2)(X+Q^2)(X+E^2)
A face is KILLED if some quotient has rank 0 and none of its (finitely many) torsion points gives
X = c^2 > 0 with X+P^2, X+Q^2, X+E^2 squares (those that apply to that quotient).

Rank certification:
  * rank 0  : PARI ellrank upper bound 0 (2-descent, unconditional)  [tag "2d"].
  * rank >=1: ellrank lower bound >= 1 (an explicit point of infinite order)  [tag "pt"].
  * otherwise undetermined  [tag "?[lo,hi]"]  (Sha[2] obstructs the 2-descent); such faces are
    counted as neither killed nor hard.
"""
import sys
from fractions import Fraction
from math import gcd, isqrt

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
EMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 250


def faces(emax):
    out = []
    m = 2
    while m * m + 1 <= emax:
        for n in range(1, m):
            if (m - n) % 2 == 1 and gcd(m, n) == 1 and m * m + n * n <= emax:
                P, Q = m * m - n * n, 2 * m * n
                P, Q = min(P, Q), max(P, Q)
                out.append((P, Q, m * m + n * n))
        m += 1
    return sorted(out, key=lambda f: (f[2], f[0]))


def is_sq(x):
    x = Fraction(x)
    return x >= 0 and isqrt(x.numerator) ** 2 == x.numerator and isqrt(x.denominator) ** 2 == x.denominator


def cubic(r1, r2, r3):
    return [0, -(r1 + r2 + r3), 0, r1 * r2 + r1 * r3 + r2 * r3, -r1 * r2 * r3]


def torsion_points(E):
    tors = pari.elltors(E)
    grid = [[0]]
    for gen, n in zip(tors[2], [int(o) for o in tors[1]]):
        new = []
        for Pt in grid:
            R = Pt
            for _ in range(n):
                new.append(R)
                R = pari.elladd(E, R, gen)
        grid = new
    return grid


def rank_info(E):
    """Certified information only: returns (rank or None, tag)."""
    for effort in (0, 2):
        r = pari.ellrank(E, effort)
        lo, hi = int(r[0]), int(r[1])
        if hi == 0:
            return 0, "2d"
        if lo >= 1:
            return lo, "pt"
    return None, f"?[{lo},{hi}]"


def survey():
    rows = []
    for (P, Q, E) in faces(EMAX):
        P2, Q2, E2 = P * P, Q * Q, E * E
        k3, k2, k1 = P2 * Q2 * E2, P2 * Q2 + P2 * E2 + Q2 * E2, P2 + Q2 + E2
        curves = {
            "cfg": (cubic(0, -P2, -Q2), lambda x: x),
            "cfd": (cubic(0, -P2, -E2), lambda x: x),
            "cgd": (cubic(0, -Q2, -E2), lambda x: x),
            "fgd": (cubic(-P2, -Q2, -E2), lambda x: x),
            "all": ([0, k2, 0, k1 * k3, k3 * k3], lambda V: None if V == 0 else Fraction(k3) / V),
        }
        res = {}
        killers = []
        for name, (ai, Xmap) in curves.items():
            Ec = pari.ellinit(ai)
            rk, tag = rank_info(Ec)
            res[name] = (rk, tag, int(pari.ellglobalred(Ec)[0]))
            if rk == 0:
                ok = True
                for Pt in torsion_points(Ec):
                    if len(Pt) == 1:
                        continue
                    X = Xmap(Fraction(str(Pt[0])))
                    if X is not None and X > 0 and all(is_sq(X + s) for s in (0, P2, Q2, E2)):
                        ok = False
                if ok:
                    killers.append(name)
        rows.append(((P, Q, E), res, killers))
    return rows


def main():
    rows = survey()
    n = len(rows)
    killed = [r for r in rows if r[2]]
    print(f"primitive faces with E <= {EMAX}: {n}")
    print(f"{'face':>16} | {'cfg':>8} {'cfd':>8} {'cgd':>8} {'fgd':>8} {'all':>8} | killed by")
    for (f, res, kill) in rows:
        cells = " ".join((f"{res[k][0]}({res[k][1]})" if res[k][0] is not None else res[k][1]).rjust(8)
                         for k in ("cfg", "cfd", "cgd", "fgd", "all"))
        print(f"{str(f):>16} | {cells} | {','.join(kill) or '-'}")
    print(f"\n(a) killed by a rank-0 quotient: {len(killed)}/{n} = {100.0 * len(killed) / n:.1f}%")
    pe = [r for r in rows if r[1]["cfd"][0] == 0 or r[1]["cgd"][0] == 0]
    if pe:
        f, res, _ = pe[0]
        which = [(k, res[k][2]) for k in ("cfd", "cgd") if res[k][0] == 0]
        print(f"(b) smallest face with a rank-0 E_(leg,E): {f}; rank-0 leg curves (name, conductor): {which}")
    hard = [r for r in rows if all(r[1][k][0] is not None and r[1][k][0] >= 1 for k in r[1])]
    undet = [r[0] for r in rows if not r[2] and r not in hard]
    print(f"faces neither killed nor certified hard (undetermined ranks): {len(undet)} {undet[:10]}")
    print(f"(c) faces with ALL five quotients of rank >= 1: {len(hard)}; smallest: "
          f"{hard[0][0] if hard else None}; all: {[h[0] for h in hard]}")
    print("all rank claims are certified by 2-descent bounds (no analytic input).")


if __name__ == "__main__":
    main()
