# Curves of degree ≤ 4 on the perfect-cuboid surface (mod-p search)

S ⊂ P⁶ is cut out by a²+b²=e², a²+c²=f², b²+c²=g², a²+b²+c²=d². It is a smooth complete
intersection of four quadrics, with degree 16. Script: `search_curves_fp.py`. Log: `search_log.txt`.

## The ansatz (why the families below cover every curve of degree ≤ 4)

* π : S → P², (a:…:g) ↦ (a:b:c), is linear and finite (S misses a=b=c=0). It is Galois with group
  (ℤ/2)⁴, acting by the signs of d, e, f, g. A curve C of degree δ maps to Γ = π(C) of degree m,
  with δ = m·k and k = 2^r. Here r is the F₂-rank of the classes of q_e=a²+b², q_f=a²+c²,
  q_g=b²+c², q_d=a²+b²+c² in k(Γ)*/k(Γ)*², valid when Γ is not a branch component.
  The branch components are the lines a=±ib, a=±ic, b=±ic and the conic a²+b²+c²=0.
* Degree 3: an elliptic cubic is planar. Then all four quadrics vanish on its plane, so the plane
  would lie in S, which is impossible. So C is a rational cubic with k=1. Over the
  parametrisation, a+ib and a−ib share an odd-degree square-free part. Degree 3 would force
  a ∝ b, so the part is a single point over the vertex (0:0:1). This gives the normal form
  **a = xyA, b = x(x−y)B, c = y(x−y)C** with A, B, C linear.
* Degree 4 with k=1 and genus 0: **a = wPQ, b = w(mP²+Q²/m)/2i**, with deg w ∈ {0,2}. The same
  holds for c, using another factorisation a = w′P′Q′.
* Degree 4 spanning a P³ (every elliptic quartic, and rational quartics in P³): a pencil of the
  quadric system vanishes on the P³. Each member then has rank ≤ 6, and since the discriminant
  is 7 hyperplanes, the pencil lies in one of them. A totally isotropic 4-space then contains the
  coordinate point e_j. If j ∈ {d,e,f,g}, σ_j preserves C, so k ≥ 2 and C is already in the
  LINE/CONIC families. If j ∈ {a,b,c} (take j=a up to symmetry), C is a double cover of a conic
  of binary quadrics (b,c,d,e,f,g) with g²=b²+c², d²=e²+c², f²=e²−b²+c², and C : a² = e²−b².

| family | Γ | condition | possible C |
|---|---|---|---|
| LINE  | line   | r ≤ 2 | degree 1, 2, 4 |
| CONIC | conic  | r ≤ 1 | degree 2, 4 |
| CUBIC | rational cubic | r = 0, normal form | twisted cubics |
| QUART | rational quartic | r = 0, normal form | rational quartics |
| SIGMA | — | j=a reduction | quartics spanning P³ |

"Square" means a square over F̄_p up to a scalar (all root multiplicities even). A Legendre-symbol
filter runs first, then every survivor is checked exactly.

## Results (p = 13, 17, 29, 37, 41; CONIC only p ≤ 17, CUBIC only p ≤ 29), identical for every p

**Survivors**, each verified symbolically over ℚ̄:

1. **24 conics** over a=0, b=0, c=0, for example {a=0, e=±b, f=±c, d=±g, b²+c²=g²}. This is the
   trivial degenerate family (one edge zero).
2. **24 elliptic quartics** over the lines a=±b, a=±c, b=±c, for example
   {a=b, e=√2·a, f=g, f²=a²+c², d²=2a²+c²}. They have real points, but they are defined only over
   ℚ(√2). A rational point needs e/a = √2, so a=0.
3. **24 elliptic quartics** over the conics a²+2b²+c²=0 (and its permutations), for example
   {a²+2b²+c²=0, d=ib, f=i√2·b, g=ie, e²=a²+b²}. Γ has **no real points**.
4. Inside the branch locus there are also the 8 conics {d=0, a²+b²+c²=0, e=±ic, f=±ib, g=±ia}
   (non-real), and genus-1 quartics with e=0 over the lines a=±ib. The latter are derived by
   hand, not by the search.

**Filtered out (no survivors for any p):** lines on S; conics other than those above;
twisted cubics; rational quartics birational onto a plane quartic; σ-type quartics other than
families 3 and 4.

None of the surviving curves contains a rational point with all coordinates nonzero.

## Caveats (not a proof)

* The search finds curves whose data are F_p-rational. A curve defined over a number field L
  appears only for primes that split completely in L. Agreement across p ≡ 1 and p ≡ 5 (mod 8)
  is strong evidence for small L, but not a proof for large L.
* A curve over ℚ̄ reduces mod p to a 1-cycle of the same degree, which may be reducible.
  Absence mod p rules out a family only if no degeneration into the listed curves occurs.
  That case is not excluded here.
* QUART assumes the factorisations a = wPQ are defined over F_p. CONIC covers only p ≤ 17.
* The structural reductions above are short arguments written up here, not checked by computer.
