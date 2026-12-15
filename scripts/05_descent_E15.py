"""Target 3: elementary descent for E_{4,5}: Y^2 = X(X+16)(X+25) (face 3:4:5, leg 4).

Checks every algebraic identity used in lean/Cuboid/Descent.lean and computes the 2-descent
data (classes, Jacobians) recorded in progress.md.  Run: python3 scripts/05_descent_E15.py
"""
from math import gcd, isqrt
from sympy import symbols, expand, factor, simplify, Rational
import cypari2

pari = cypari2.Pari()
w, F, D, s, m, n, M, N = symbols('w F D s m n M N')
ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok &= bool(cond)

# 1. curve data
E45 = pari.ellinit([0, 41, 0, 400, 0])
E14 = pari.ellinit([0, 17, 0, 16, 0])
for name, E in [("E45: X(X+16)(X+25)", E45), ("E14: X(X+1)(X+16)", E14)]:
    print(name, "conductor", pari.ellglobalred(E)[0], "ellrank", pari.ellrank(E),
          "torsion", pari.elltors(E)[1])
check("E45, E14 isogenous (same conductor 15, same a_p for p<200)",
      all(pari.ellap(E45, p) == pari.ellap(E14, p) for p in pari.primes(46)))

# 2. torsion classes delta(T) = (X, X+16) mod squares for E45
def sqf(x):
    x = Rational(x); sgn = -1 if x < 0 else 1
    a, b = abs(x.p), x.q
    r = a * b
    out = 1; p = 2
    while p * p <= r:
        while r % (p * p) == 0: r //= p * p
        if r % p == 0: out *= p; r //= p
        p += 1
    return sgn * out * r
tors = {0: (sqf(16*25), sqf(16)), -16: (sqf(-16), sqf(-16*9)), -25: (sqf(-25), sqf(-9)),
        20: (sqf(20), sqf(36)), -20: (sqf(-20), sqf(-4))}
print("delta(T):", tors)
check("delta(T) = {(1,1),(-1,-1),(5,1),(-5,-1)}",
      set(tors.values()) == {(1, 1), (-1, -1), (5, 1), (-5, -1)})

# 3. step 1: s = (F+w)/4, w = 2(s^2-1)/s, (D s)^2 = (4s^2+1)(s^2+4)
wexpr = 2*(s**2 - 1)/s
check("w^2+16 = (2(s^2+1)/s)^2", simplify(wexpr**2 + 16 - (2*(s**2+1)/s)**2) == 0)
check("s^2 (w^2+25) = (4s^2+1)(s^2+4)", expand(s**2*(wexpr**2 + 25)) .equals(expand((4*s**2+1)*(s**2+4))))
check("(F+w)(F-w) = 16 and F+w = 4s => w = 2(s - 1/s)",
      simplify((4*s - 16/(4*s))/2 - wexpr) == 0)
# gcd step
x = 4*m**2 + n**2; y = m**2 + 4*n**2
check("4y - x = 15 n^2", expand(4*y - x - 15*n**2) == 0)
check("4x - y = 15 m^2", expand(4*x - y - 15*m**2) == 0)
check("squares mod 3: 4a^2+b^2 = 0 mod 3 => a = b = 0 mod 3",
      all((a % 3 == 0 and b % 3 == 0) for a in range(3) for b in range(3) if (4*a*a + b*b) % 3 == 0))
# brute force: classes of coprime (m, n) with (4m^2+n^2)(m^2+4n^2) square
classes = set()
for a in range(0, 400):
    for b in range(0, 400):
        if gcd(a, b) != 1: continue
        P = (4*a*a + b*b) * (a*a + 4*b*b)
        if isqrt(P)**2 == P:
            classes.add((a, b))
print("coprime (m,n), m,n < 400, with (4m^2+n^2)(m^2+4n^2) square:", sorted(classes))
check("only trivial (m,n) in {(0,1),(1,0),(1,1)} up to 400",
      classes <= {(0, 1), (1, 0), (1, 1)})

# 4. class I: 4m^2+n^2 = A^2, m^2+4n^2 = B^2; m = 2m' gives n^2+(4m')^2 = A^2, n^2 + m'^2 = (B/2)^2
mp = symbols('mp')
check("class I with m = 2m': 4m^2+n^2 = n^2 + 16 m'^2", expand(4*(2*mp)**2 + n**2 - (n**2 + 16*mp**2)) == 0)
check("class I with m = 2m': m^2+4n^2 = 4(m'^2 + n^2)", expand((2*mp)**2 + 4*n**2 - 4*(mp**2 + n**2)) == 0)
check("both odd impossible: 4a^2+b^2 mod 8 = 5 for a,b odd",
      all((4*a*a + b*b) % 8 == 5 for a in range(1, 8, 2) for b in range(1, 8, 2)))
check("squares mod 8 are 0,1,4", {(a*a) % 8 for a in range(8)} == {0, 1, 4})

# 5. Jacobians of the remaining homogeneous spaces (via the Weierstrass model of
#    u^2 + a = alpha * square, b u^2 + 1 = alpha * square in X = u^2 coordinates)
#    D_I : u^2+4 = A^2, 4u^2+1 = B^2   (u = n/m)  ->  with v = 2u: v^2+16, v^2+1 squares: F_{1,4}
#    D_II: u^2+4 = 5A^2, 4u^2+1 = 5B^2
X = symbols('X')
xx = 4*X
check("X(X+4)(4X+1) = x(x+1)(x+16)/16 with x = 4X  (so D_I, D_II -> E14: (4uAB)^2 resp. (4uAB*5)^2)",
      expand(X*(X+4)*(4*X+1) - xx*(xx+1)*(xx+16)/16) == 0)
small = [(a, b) for a in range(1, 300) for b in range(1, 300) if gcd(a, b) == 1
         and (4*a*a + b*b) % 5 == 0 and (a*a + 4*b*b) % 5 == 0
         and isqrt((4*a*a + b*b)//5)**2 == (4*a*a + b*b)//5
         and isqrt((a*a + 4*b*b)//5)**2 == (a*a + 4*b*b)//5]
print("D_II coprime solutions with m,n < 300:", small)
check("D_II has only m = n = 1 below 300", small == [(1, 1)])

# 6. the return map F14 -> E45 found by pencil analysis (logged as next step)
A_, B_ = symbols('A B')
# (4n)^2 + A^2 = 9 m^2, (4n)^2 + B^2 = 25 m^2  ->  u'' = 16 n / A on F45
u2 = 16*n/A_
e1 = expand((u2**2 + 16)*A_**2 - 16*(16*n**2 + A_**2))
e2 = expand((u2**2 + 25)*A_**2 - (256*n**2 + 25*A_**2))
check("return map: u''^2+16 = 16(16n^2+A^2)/A^2", e1 == 0)
check("return map: 256 n^2 + 25 A^2 = 9 B^2 when A^2 = 9m^2-16n^2, B^2 = 25m^2-16n^2",
      expand(256*n**2 + 25*(9*m**2 - 16*n**2) - 9*(25*m**2 - 16*n**2)) == 0)

print("ALL PASS" if ok else "SOME FAILED")
raise SystemExit(0 if ok else 1)
