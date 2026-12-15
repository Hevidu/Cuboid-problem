#!/usr/bin/env python3
"""
[Phase 1.3] S ⊂ P^6 contains no lines over Q-bar  (exact Groebner-basis certificate over Q).

Reduction (each step checked below):
  (R1) S ∩ {a=b=c=0} = ∅: with a=b=c=0 the equations give e^2=f^2=g^2=d^2=0.
  (R2) So for a line L = P(W), W ⊂ Q-bar^7 of dim 2, the projection W -> (a,b,c) is injective.
       Choose a basis of W whose (a,b,c)-parts form a 2x3 matrix in reduced row echelon form.
       Pivot columns (1,2): (a,b,c) = (s, t, al*s + be*t)
                     (1,3): (a,b,c) = (s, ga*s, t)
                     (2,3): (a,b,c) = (0, s, t)
       and d,e,f,g are arbitrary linear forms in (s,t).
  (R3) L ⊂ S  <=>  the four quadrics vanish identically in (s,t): 12 polynomial equations.
By the Nullstellensatz, 1 ∈ ideal  <=>  no solution over Q-bar.
"""
from sympy import symbols, groebner, expand, Poly

s, t = symbols("s t")
al, be, ga = symbols("alpha beta gamma")
d0, d1, e0, e1, f0, f1, g0, g1 = symbols("d0 d1 e0 e1 f0 f1 g0 g1")
d, e, f, g = d0*s + d1*t, e0*s + e1*t, f0*s + f1*t, g0*s + g1*t

# (R1)
a_, b_, c_, dd, ee, ff, gg = symbols("a b c d e f g")
eqs0 = [a_**2 + b_**2 - ee**2, a_**2 + c_**2 - ff**2, b_**2 + c_**2 - gg**2, a_**2 + b_**2 + c_**2 - dd**2]
sub0 = {a_: 0, b_: 0, c_: 0}
print("(R1) restricted to a=b=c=0:", [expand(q.subs(sub0)) for q in eqs0], " -> forces d=e=f=g=0")

cases = {
    "pivots (1,2)": ((s, t, al*s + be*t), [al, be]),
    "pivots (1,3)": ((s, ga*s, t), [ga]),
    "pivots (2,3)": ((0, s, t), []),
}
allok = True
for name, ((a, b, c), params) in cases.items():
    quads = [a**2 + b**2 - e**2, a**2 + c**2 - f**2, b**2 + c**2 - g**2, a**2 + b**2 + c**2 - d**2]
    eqs = []
    for q in quads:
        P = Poly(expand(q), s, t)
        eqs += [cf for cf in P.coeffs()]
    gens = params + [d0, d1, e0, e1, f0, f1, g0, g1]
    G = groebner(eqs, *gens, order="grevlex", domain="QQ")
    ok = list(G.exprs) == [1]
    allok &= ok
    print(f"{name}: {len(eqs)} equations in {len(gens)} unknowns, reduced Groebner basis = {list(G.exprs)[:3]}  -> {'NO LINE' if ok else 'LINES EXIST'}")

# The Lagrange identity used in the Lean proof (lean/Cuboid/Basic.lean, `no_lines`)
pa, pb, qa, qb = symbols("pa pb qa qb")
lag = expand((pa*qb - pb*qa)**2 - ((pa**2 + pb**2)*(qa**2 + qb**2) - (pa*qa + pb*qb)**2))
print("Lagrange identity (pa qb - pb qa)^2 = (pa^2+pb^2)(qa^2+qb^2) - (pa qa+pb qb)^2 :", lag == 0)
print("RESULT:", "S contains no lines over Q-bar" if allok and lag == 0 else "FAILED")
