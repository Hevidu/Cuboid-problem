#!/usr/bin/env python3
"""
[Phase 2.2] Elliptic quotients of the fixed-face curves C_t, t = q/p, for the four smallest
Euler-brick faces (p, q, e) with p^2 + q^2 = e^2.

Scale a perfect cuboid with a face similar to (p,q) so that a = p, b = q; then c is rational and
    f^2 = c^2 + p^2,  g^2 = c^2 + q^2,  d^2 = c^2 + e^2.
C_t -> P^1, X = c^2, is a (Z/2)^4 cover (signs of c,f,g,d).  Its 15 quadratic subcovers are
y^2 = prod_{i in S} (X - r_i), r in {0, -p^2, -q^2, -e^2}; the genus-1 ones (|S| = 3, 4) give five
maps C_t -> E (the Jacobian of C_t is isogenous to their product, cf. 02_fixed_face_jacobian.py):
    E_cfg : Y^2 = X (X+p^2)(X+q^2)          Y = c f g
    E_cfd : Y^2 = X (X+p^2)(X+e^2)          Y = c f d
    E_cgd : Y^2 = X (X+q^2)(X+e^2)          Y = c g d
    E_fgd : Y^2 = (X+p^2)(X+q^2)(X+e^2)     Y = f g d
    E_all : Y^2 = X (X+p^2)(X+q^2)(X+e^2)   Y = c f g d;  with v = 1/X, Z = Y/X^2:
            Z^2 = (1+p^2 v)(1+q^2 v)(1+e^2 v), integral model W^2 = V^3 + k2 V^2 + k1 k3 V + k3^2,
            v = V/k3, W = k3 Z.
A perfect cuboid gives a rational point on every E with X = c^2 > 0 and X+p^2, X+q^2, X+e^2 squares.
If E(Q) is finite (rank 0), it suffices to inspect the torsion points.
Ranks: PARI ellrank (2-descent: lower and upper bounds, upper bound unconditional) and
ellanalyticrank (numerical L-value).
"""
from fractions import Fraction
from math import isqrt
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)

FACES = [(44, 117, 125), (240, 252, 348), (140, 480, 500), (85, 132, 157)]


def is_rat_square(x):
    x = Fraction(x)
    if x < 0:
        return False
    return isqrt(x.numerator) ** 2 == x.numerator and isqrt(x.denominator) ** 2 == x.denominator


def cubic_model(r1, r2, r3):
    """Y^2 = (X-r1)(X-r2)(X-r3) -> [a1,a2,a3,a4,a6]."""
    a2 = -(r1 + r2 + r3)
    a4 = r1 * r2 + r1 * r3 + r2 * r3
    a6 = -r1 * r2 * r3
    return [0, a2, 0, a4, a6]


def torsion_points(E):
    tors = pari.elltors(E)
    gens = tors[2]
    pts = [[0]]
    if len(gens) == 0:
        return pts
    orders = [int(o) for o in tors[1]]
    grid = [[0]]
    for gen, n in zip(gens, orders):
        new = []
        for P in grid:
            Q = P
            for k in range(n):
                new.append(Q)
                Q = pari.elladd(E, Q, gen)
        grid = new
    return grid


def x_of(P):
    return None if len(P) == 1 else Fraction(str(P[0]))


def check_X(X, p, q, e):
    """X = c^2 coming from a genuine perfect cuboid?"""
    return X is not None and X > 0 and all(is_rat_square(X + s) for s in (0, p * p, q * q, e * e))


def main():
    for (p, q, e) in FACES:
        assert p * p + q * q == e * e
        P2, Q2, E2 = p * p, q * q, e * e
        k3, k2, k1 = P2 * Q2 * E2, P2 * Q2 + P2 * E2 + Q2 * E2, P2 + Q2 + E2
        curves = {
            "E_cfg": (cubic_model(0, -P2, -Q2), lambda V: V),
            "E_cfd": (cubic_model(0, -P2, -E2), lambda V: V),
            "E_cgd": (cubic_model(0, -Q2, -E2), lambda V: V),
            "E_fgd": (cubic_model(-P2, -Q2, -E2), lambda V: V),
            "E_all": ([0, k2, 0, k1 * k3, k3 * k3], lambda V: None if V == 0 else Fraction(k3) / V),
        }
        print(f"\n=== face (a,b) = ({p},{q}), e = {e}, t = {Fraction(q, p)} ===")
        for name, (ai, Xmap) in curves.items():
            E = pari.ellinit(ai)
            Emin = pari.ellminimalmodel(E)
            cond = pari.ellglobalred(E)[0]
            jinv = E[12]
            r = pari.ellrank(E)
            lo, hi = int(r[0]), int(r[1])
            an = pari.ellanalyticrank(E)
            tors = pari.elltors(E)
            line = (f"{name}: conductor {cond}, j = {jinv}, ellrank bounds [{lo},{hi}], "
                    f"analytic rank {int(an[0])}, torsion {tors[1]}")
            if hi == 0:
                bad = []
                for P in torsion_points(E):
                    X = x_of(P)
                    Xc = None if X is None else Xmap(X)
                    if check_X(Xc, p, q, e):
                        bad.append(P)
                tx = sorted({str(x_of(P)) for P in torsion_points(E) if len(P) > 1})
                line += (f"  -> RANK 0 (2-descent); {len(torsion_points(E))} torsion points, "
                         f"affine X-coords {tx}; none gives a cuboid: {not bad}")
            elif lo > 0:
                gens = r[3]
                line += f"  -> rank >= {lo}; generators found: {[list(map(str, g)) for g in gens][:2]}"
            print(line)


# Lean hypothesis `Cuboid.MWHyp P E` (lean/Cuboid/FixedFace.lean): rational points of
# Y^2 = X(X+P^2)(X+E^2) have X in {0, -P^2, -E^2, PE, -PE}.  Check it matches PARI exactly.
LEAN_MW = [(44, 125), (252, 348), (140, 500), (132, 157)]


def check_lean_hypotheses():
    for P, E in LEAN_MW:
        Ec = pari.ellinit(cubic_model(0, -P * P, -E * E))
        r = pari.ellrank(Ec)
        an = int(pari.ellanalyticrank(Ec)[0])
        xs = {x_of(Q) for Q in torsion_points(Ec) if len(Q) > 1}
        expected = {Fraction(v) for v in (0, -P * P, -E * E, P * E, -P * E)}
        print(f"MWHyp {P} {E}: ellrank bounds [{r[0]},{r[1]}], analytic rank {an}, "
              f"torsion {pari.elltors(Ec)[1]}, torsion X-set == Lean list: {xs == expected}")
        assert int(r[1]) == 0 and an == 0 and xs == expected


def verify_maps():
    """Symbolic check that (X, Y) = (c^2, c f g) etc. land on the curves (with a=p, b=q)."""
    from sympy import symbols, expand
    p, q, c = symbols("p q c")
    f2, g2, d2, e2 = c**2 + p**2, c**2 + q**2, c**2 + p**2 + q**2, p**2 + q**2
    X = c**2
    checks = {
        "E_cfg": (X * f2 * g2, X * (X + p**2) * (X + q**2)),
        "E_cfd": (X * f2 * d2, X * (X + p**2) * (X + e2)),
        "E_cgd": (X * g2 * d2, X * (X + q**2) * (X + e2)),
        "E_fgd": (f2 * g2 * d2, (X + p**2) * (X + q**2) * (X + e2)),
        "E_all": (X * f2 * g2 * d2, X * (X + p**2) * (X + q**2) * (X + e2)),
    }
    for k, (lhs, rhs) in checks.items():
        print(f"map C_t -> {k}: Y^2 - RHS == 0 :", expand(lhs - rhs) == 0)


if __name__ == "__main__":
    verify_maps()
    check_lean_hypotheses()
    main()
