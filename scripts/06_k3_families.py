"""Euler-brick K3 surface K, the involution iota, and the (dual) Saunderson families.

Checks every identity used in lean/Cuboid/Families.lean and computes the Jacobian splitting
and elliptic-quotient ranks recorded in progress.md.  Run: python3 scripts/06_k3_families.py
"""
from fractions import Fraction as Fr
from math import gcd, isqrt
from sympy import symbols, expand, factor, cancel, sqrt, Poly, degree, LC, fraction, prod, solve, Eq, Rational, simplify
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
m, n, t, s, z, w, u, v = symbols('m n t s z w u v')
ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name); ok &= bool(cond)

# ---------- 1. Saunderson family and iota ----------
P, Qp, R = m**2 - n**2, 2*m*n, m**2 + n**2          # u, v, w of the Pythagorean triple
a = P*(4*Qp**2 - R**2); b = Qp*(4*P**2 - R**2); c = 4*P*Qp*R
e = R**3; f = P*(m**4 + 18*m**2*n**2 + n**4); g = Qp*(5*m**4 - 6*m**2*n**2 + 5*n**4)
check("Saunderson: a^2+b^2 = e^2", expand(a**2 + b**2 - e**2) == 0)
check("Saunderson: a^2+c^2 = f^2", expand(a**2 + c**2 - f**2) == 0)
check("Saunderson: b^2+c^2 = g^2", expand(b**2 + c**2 - g**2) == 0)
X, Y = m**2 - n**2, m*n
quartS = X**4 + 72*X**2*Y**2 + 16*Y**4
check("Saunderson: a^2+b^2+c^2 = (m^2+n^2)^2 (X^4+72X^2Y^2+16Y^4), X=m^2-n^2, Y=mn",
      expand(a**2 + b**2 + c**2 - R**2*quartS) == 0)
A, B, C = b*c, a*c, a*b                                 # iota
check("iota: (bc)^2+(ac)^2 = (c e)^2 etc. (dual brick is an Euler brick)",
      expand(A**2 + B**2 - (c*e)**2) == 0 and expand(A**2 + C**2 - (b*f)**2) == 0
      and expand(B**2 + C**2 - (a*g)**2) == 0)
check("iota∘iota = abc·id", all(expand(x - a*b*c*y) == 0 for x, y in zip((B*C, A*C, A*B), (a, b, c))))
Q1 = m**4 - 4*m**3*n + 6*m**2*n**2 + 12*m*n**3 + 5*n**4
Q2 = m**4 + 4*m**3*n + 6*m**2*n**2 - 12*m*n**3 + 5*n**4
Q3 = 5*m**4 - 12*m**3*n + 6*m**2*n**2 + 4*m*n**3 + n**4
Q4 = 5*m**4 + 12*m**3*n + 6*m**2*n**2 - 4*m*n**3 + n**4
check("dual: A^2+B^2+C^2 = 4 m^2 n^2 (m^2-n^2)^2 Q1 Q2 Q3 Q4",
      expand(A**2 + B**2 + C**2 - 4*m**2*n**2*(m**2 - n**2)**2*Q1*Q2*Q3*Q4) == 0)
U, V = m**2 + n**2, m**2 + 2*m*n - n**2
check("dual: Q1 Q2 Q3 Q4 = (U^4+4V^4)(17U^4-16U^2V^2+4V^4), U=m^2+n^2, V=m^2+2mn-n^2",
      expand((U**4 + 4*V**4)*(17*U**4 - 16*U**2*V**2 + 4*V**4) - Q1*Q2*Q3*Q4) == 0)
check("iota does not preserve the diagonal: Saunderson diag octic ≠ dual octic up to squares",
      factor(quartS) != factor(Q1*Q2*Q3*Q4))

# ---------- 2. genus and Jacobian splitting ----------
FS = expand(quartS.subs({m: t, n: 1}))
FD = expand((Q1*Q2*Q3*Q4).subs({m: t, n: 1}))
print("F_S(t) =", factor(FS), "  (deg 8, squarefree -> genus 3)")
print("F_D(t) =", factor(FD), "  (deg 16, squarefree -> genus 7)")
check("F_S, F_D squarefree", Poly(FS, t).sqf_part().degree() == 8 and Poly(FD, t).sqf_part().degree() == 16)
tau = (t + 1)/(t - 1)
for nm, F, d in [("F_S", FS, 8), ("F_D", FD, 16)]:
    check(nm + " invariant under t->-t, t->1/t, t->(t+1)/(t-1) (D4 symmetry of the brick)",
          expand(F.subs(t, -t) - F) == 0 and expand(F.subs(t, 1/t)*t**d - F) == 0
          and simplify(cancel(F.subs(t, tau)*(t - 1)**d/F) - 2**(d//2)) == 0)

def ell(h, var):
    E = pari.ellminimalmodel(pari.ellinit(pari.ellfromeqn(pari('y^2') - pari(str(expand(h)).replace('**', '^')).subst(str(var), 'x'))))
    return E
def report(nm, h, var):
    E = ell(h, var)
    rk = pari.ellrank(E)
    print(f"   {nm}: [a1..a6]={list(E[:5])} N={pari.ellglobalred(E)[0]} rank in [{rk[0]},{rk[1]}] tors={pari.elltors(E)[1]}")
    return E, rk

# quotient by tau: w = (t^2+1)/(t-1), Y = y/(t-1)^(d/4); then w -> -w/(w+1) becomes u -> -u with u = w/(w+2)
def in_w(Rf, deg):
    W = (t**2 + 1)/(t - 1); Pw = 0; rem = cancel(Rf)
    for k in range(deg, -1, -1):
        num, den = fraction(cancel(rem))
        if num == 0: break
        if degree(num, t) - degree(den, t) < k: continue
        cc = LC(Poly(num, t))/LC(Poly(den, t)); Pw += cc*w**k; rem = cancel(rem - cc*W**k)
    assert simplify(rem) == 0
    return expand(Pw)
results = {}
for nm, F, d in [("Saunderson", FS, 8), ("dual", FD, 16)]:
    print(nm + ":")
    Pw = in_w(F/(t - 1)**(d//2), d//2)
    for lift, base in [("C/tau", Pw), ("C/(tau·iota)", expand(Pw*(w**2 - 4*w - 4)))]:
        dg = degree(base, w); dg += dg % 2
        Ru = expand(cancel(base.subs(w, 2*u/(1 - u))*(1 - u)**dg))
        assert expand(Ru.subs(u, -u) - Ru) == 0
        fv = expand(Ru.subs(u, sqrt(v)))
        for q, h in [("y^2=f(v)", fv), ("y^2=v f(v)", expand(v*fv))]:
            gen = (degree(h, v) - 1)//2
            print(f"  {lift} {q}: genus {gen}: {factor(h)}")
            if gen == 1:
                results[(nm, lift, q)] = report("E", h, v)
ES = results[("Saunderson", "C/(tau·iota)", "y^2=f(v)")]
ED = results[("dual", "C/tau", "y^2=f(v)")]
check("Saunderson has a rank-0 elliptic quotient (2-descent bound 0), conductor 80",
      ES[1][1] == 0 and pari.ellglobalred(ES[0])[0] == 80)
check("dual Saunderson has a rank-0 elliptic quotient Y^2=(v^2+4)(17v^2-16v+4), conductor 80",
      ED[1][1] == 0 and pari.ellglobalred(ED[0])[0] == 80)
# Weierstrass form used in Lean for the Saunderson quartic: x = (X/Y)^2 on y^2 = x(x^2+72x+16)
E80 = pari.ellinit([0, 72, 0, 16, 0])
print("E_S: y^2 = x(x^2+72x+16): N =", pari.ellglobalred(E80)[0], "rank", pari.ellrank(E80)[:2], "tors", pari.elltors(E80))
check("E_S rank 0 and torsion {O,(0,0),(-4,±32)} (so x=r^2 forces r=0)",
      pari.ellrank(E80)[1] == 0 and pari.elltors(E80)[0] == 4)
EDw = pari.ellinit(pari.ellfromeqn(pari('y^2-(x^2+4)*(17*x^2-16*x+4)')))
check("Q_D Jacobian: rank 0, #E(Q) = 4", pari.ellrank(EDw)[1] == 0 and pari.elltors(EDw)[0] == 4)

# ---------- 3. rational points of Q_D and pull-back ----------
def issq(q):
    return q >= 0 and isqrt(q.numerator)**2 == q.numerator and isqrt(q.denominator)**2 == q.denominator
pts = sorted({Fr(p, q) for p in range(-400, 401) for q in range(1, 401) if gcd(p, q) == 1
              and issq((Fr(p, q)**2 + 4)*(17*Fr(p, q)**2 - 16*Fr(p, q) + 4))})
print("Q_D affine points v (height<=400):", pts, " (v=inf impossible: 17 not a square)")
check("Q_D(Q) = {v=0 (Y=±4), v=1 (Y=±5)}: 4 points = #E_D(Q), hence all of Q_D(Q)", pts == [0, 1])
uu = (t**2 + 1)/(t**2 + 2*t - 1)
pull = {p: solve(Eq(uu**2, Rational(p.numerator, p.denominator)), t) for p in pts}
print("pull-backs t:", pull)
check("pull-backs are degenerate: t in {0,±1,(inf)} or non-real",
      set(pull[Fr(1)]) == {-1, 0, 1} and all(not x.is_real for x in pull[Fr(0)]))

# ---------- 4. brute-force sanity ----------
cnt = 0
for mm in range(1, 120):
    for nn in range(1, mm):
        if gcd(mm, nn) != 1: continue
        for val in (quartS.subs({m: mm, n: nn}), (Q1*Q2*Q3*Q4).subs({m: mm, n: nn})):
            val = int(val)
            if isqrt(val)**2 == val: cnt += 1
check("no Saunderson / dual-Saunderson perfect cuboid for 0<n<m<120", cnt == 0)
print("ALL PASS" if ok else "SOME FAILED")
raise SystemExit(0 if ok else 1)
