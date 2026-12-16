# The irregular quasi-étale covers of S: Y₄₈ and the weight-32 covers (Session 7, Target 1)

Script: `scripts/13_irregular_covers.py` (ALL PASS, about 20 s; output in `scripts/output/13_irregular_covers.txt`).
Lean: `lean/Cuboid/IrregularCovers.lean` (0 sorry, standard axioms only).

## Main structural fact: S is a product-quotient over ℚ(i)

`[COMPUTED]`, with the identities `[PROVED & VERIFIED (LEAN)]`.

The quadric Q_d = {a² + b² + c² = d²} is ℙ¹ × ℙ¹ over ℚ(i), via the two ruling maps

    ψ₁ = (b − ic)/(d + a),    ψ₂ = (b − ic)/(d − a) = (d + a)/(b + ic).

S → Q_d forgets the signs of e, f, g, so it has degree 8. Put X = d+a, Y = b+ic, U = b−ic, V = d−a. Then on S
(`IrregularCovers.isotrivial_fibre`):

    UY = VX,   4e²X² = (X²+U²)(X²+Y²),   4f²X² = (X²−U²)(X²−Y²),   g² = UY.

Fix the fibre ψ₁ = s, i.e. U = sX. It is the (ℤ/2)³-cover of ℙ¹_{(X:Y)} given by

    4e² = (1+s²)(X²+Y²),   4f² = (1−s²)(X²−Y²),   g² = sXY.

It is branched at {±i}, {±1}, {0, ∞}, the same six points for every s. So **ψ₁ is isotrivial**. Every smooth
fibre is a twist of the genus-5 curve

    D :  y₁² = x,  y₂² = 1 + x²,  y₃² = 1 − x²,

the (ℤ/2)³-cover of ℙ¹ branched at the octahedron {0, ∞, ±1, ±i}. The base of ψ₁ carries the same structure, so

    S is birational over ℚ(i) to (D × D)/(ℤ/2)³   (diagonal sign action).

**Checks.**

| invariant | value | how it arises |
|---|---|---|
| character genera of D | {0, 0, 0, 1, 1, 1, 2}, so g(D) = 5 | — |
| p_g | 7 | Σ g_χ² |
| q | 0 | — |
| K² | 16 | 8(g−1)²/8 |
| points of D × D with stabiliser ℤ/2 | 192 | 3 · 8², from the single sign changes |
| nodes | **48** | 192 / 4 |
| e(S̃) | 80 | — |
| χ | 8 | — |

These all match S̃.

**Transcendental lattice.**
- The characters ef, eg, fg each have Jacobian E₁₇₂₈ (CM by ℤ[i]) and contribute 3 × rank 2.
- The character efg has Jacobian Jac(H) ~ E₈₀₀₀² (CM by ℤ[√−2]) and contributes rank 8.
- Total rank T = 14. This agrees with the Session 6 pieces K_e, K_f, K_g (CM ℚ(i)) and K_d ⊕ X_oct (CM ℚ(√−2)).
- The product structure explains every CM factor found in Session 6.

**Gaussian form** (`IrregularCovers.cuboid_iff_gaussian`, `[PROVED & VERIFIED (LEAN)]`). A primitive perfect cuboid
exists iff some t = x + iy ∈ ℚ(i) satisfies all of:
- x, y > 0 and |t| < 1;
- N(t) = x² + y² is a rational square;
- N(1 + t²) = (1 + x² − y²)² + (2xy)² is a rational square;
- N(1 − t²) = (1 − x² + y²)² + (2xy)² is a rational square.

The point is t = (b + ic)/(d + a), and the reverse direction uses the stereographic chart.

By Hilbert 90, the three norm conditions mean that t, 1 + t² and 1 − t² all lie in ℚ^× · ℚ(i)^{×2}. So a cuboid
is a ℚ(i)-point t on a **ℚ-rational twist of D**. In particular it gives ℚ(i)-points on:
- q y² = x − x⁵, a twist of H (this is Y₄₈);
- q y² = x³ − x, a congruent-number twist.

Both have q ∈ ℚ^×. The twists are unbounded (see the twist primes below).

## Y₄₈: the cover branched at all 48 nodes

- **Equation over ℚ:** w² = h₄₈ = (e − b)(e − d)(f − c)(f − d)(g − c)(g − d). `[COMPUTED]`
  - Its class is the all-ones vector of Cl(S̄)[2].
  - A ℚ(i)-variant is (e−b)(e−ic)(f−c)(f−ib)(g−c)(g−ia).
- **Partner identities** (`y48_factor_identities`), on S:
  - (e−b)(e+b) = a², (e−d)(e+d) = −c²;
  - (f−c)(f+c) = a², (f−d)(f+d) = −b²;
  - (g−c)(g+c) = b², (g−d)(g+d) = −a².
- **Norm identity:** h₄₈ · γ(h₄₈) = −(a³b²c)², where γ = (e,f,g) ↦ (−e,−f,−g) (`y48_gamma`).
- **Branch locus:**
  - div(x − y) is even away from {x = y = 0}.
  - {x = y = 0} ∩ S is 8 nodes for each of the 6 pairs, and the 6 sets together are all 48 nodes, each exactly once. The script checks this with `sp.solve`.
  - Lean has `node_of_e_b`, …, `node_of_g_d`.
- **q(Ỹ₄₈) = 4 exactly.** `[COMPUTED]`
  - The quadrics through all 48 nodes are exactly I_S(2): the evaluation matrix has rank 24 = 28 − 4.
  - So h⁰(2H − ΣE) = 0, hence h⁰(H − M) = 0.
  - Therefore q = h⁰(H − M) − χ(−M) = 0 − (8 − 12) = 4.
- **Pullback structure.** `[COMPUTED]`
  - Y₄₈ is the pullback of H : y² = x(x⁴ − 1) along ψ₁, and also along ψ₂.
  - The 6 double fibres of each pencil give the all-ones class.
  - The twist constant is 2 (≡ i in ℚ(i)^×/□): h₄₈ ≡ 2·uv(u⁴ − v⁴) mod squares. This was found by Legendre
    sampling of 1080 points over 18 primes.
- **Albanese.** `[COMPUTED]`
  - Alb(Ỹ₄₈) ~ Jac(H₁) × Jac(H₂) ~ E₈₀₀₀⁴ geometrically. E₈₀₀₀ is y² = x³ + 4x² + 2x, with CM by ℤ[√−2].
  - The L-polynomials of H for p < 200 are:
    - (x² ∓ a_p x + p)² for p ≡ 1 (8);
    - x⁴ − (2p − a_p²)x² + p² for p ≡ 3 (8);
    - (x² ± p)² for p ≡ 5, 7 (8).
  - Jac(H) splits over ℚ(√2): the involution x ↦ (1 − x)/(1 + x) lifts with the constant 2√2. Over ℚ, Jac(H) is
    not a product of elliptic curves.
  - The Albanese image is a surface (maximal Albanese dimension), because (ψ₁, ψ₂) is birational onto ℙ¹ × ℙ¹.
- **Twist primes** (`twist_prime_dvd`, `[PROVED & VERIFIED (LEAN)]`).
  - Suppose (x−y)(x+y) = z² and v_p(x − y) is odd for an odd prime p. Then p | x and p | y.
  - So for a primitive cuboid, the odd part of δ = sqf(h₄₈) divides
    gcd(a,b) · gcd(a,c) · gcd(b,c) · gcd(e,d) · gcd(f,d) · gcd(g,d).
  - That is, p | δ only if the point reduces onto a node mod p.
  - δ is **not bounded**: the cover is branched, so Chevalley–Weil does not apply.

## The 27 irregular weight-32 classes `[COMPUTED]`

- **Double fibres.** ψ₁ and ψ₂ each have exactly six double fibres, over {0, ∞, ±1, ±i}.
  - All 12 special members have even curve multiplicities.
  - Lean `pencil_double_fibres` gives each as factor · cofactor = square: U·Y = g², X·V = g²,
    (X∓U)(X±U)(X²−Y²) = (2fX)², (X∓iU)(X±iU)(X²+Y²) = (2eX)².
- **Fibre class.** F = 2C̃ + ΣE has F² = 0 and F·H = 8, so p_a = 5.
- **The classes.** Double covers of ℙ¹ branched at 4 of the 6 points pull back to quasi-étale covers. They give
  15 + 15 − 3 = **27** classes. These are exactly the 27 weight-32 classes with H − M effective (MILP).
- **q = 2 (3 covers).**
  - J is the complement of an antipodal pair: {0,∞}, {±1} or {±i}.
  - These are the ℚ-rational atom products αβ, αγ, βγ, where α = (e−b)(e−d), β = (f−c)(f−d), γ = (g−c)(g−d).
    Note Y₄₈ = αβγ.
  - Session 6 gave 1 ≤ q ≤ 2. Now q = 2 exactly: Ỹ → E_J^{ψ₁} × E_J^{ψ₂} is dominant.
  - The Albanese is E × E′ with j = 1728.
  - The same 3 classes also come from the six **ℚ-rational** ruling pencils of x² + d² = y² + z², namely
    (a,e,f), (b,e,g), (c,f,g): (a ± e)/(f ± d), (b ± e)/(g ± d), (c ± f)/(g ± d). Each has 4 double fibres,
    over {0, ∞, ±1}.
  - At a rational point, λ = (c+f)/(g+d) ∈ ℚ gives a point on the congruent-number curve δy² = x³ − x.
- **q = 1 (24 covers).**
  - J is an "edge" 4-subset (its complement is an edge of the octahedron); there are 12 per pencil.
  - Equation: w² = c₀ ∏_{λ∈J}(U − λX).
  - The Albanese fibration of Ỹ_J is unique and the deck involution acts by −1 on E_J. So every q = 1 cover
    induces ψ₁ or ψ₂: **exactly two fibrations, forming one orbit** under S₃ × (ℤ/2)⁴ × Gal (a ↦ −a swaps them).
  - The fibres have genus 5 and degree 8 and are isotrivial.
  - Both fibrations are **new**: the face pencils C_t have F·H = 16.
- **Albanese curves E_J** (PARI over ℚ(i), untwisted models y² = ∏_{λ∈J}(x − λ)):
  - All 12 edge curves have **j = 128**, which is not a CM j-invariant. N(cond) = 2⁹ or 2¹⁰.
  - 8 are ℚ(i)-isomorphic to base changes from ℚ. The base curve E₀ : y² = (x − 1)(x² + 1) has conductor 128,
    rank E₀(ℚ) = 0 and rank E₀^{(−1)}(ℚ) = 1.
  - The analytic ranks over ℚ(i) are 0 for 6 models and 1 for 6 models. Torsion is (ℤ/2)².
  - The three q = 2 curves have j = 1728 and rank 0.
  - Note: v ∈ Cl(S̄)[2] fixes E_J only up to a ℚ(i)-quadratic twist. At a rational point the twist is the value
    of the equation, which is unbounded.

## Dead ends and status

- `[DEAD END for finiteness]` Every irregular cover found is branched at nodes. The twists δ are unbounded, so no
  finite descent follows.
  - The cuboid becomes a ℚ(i)-point on some member of an infinite family of twists D_q (or H_q, or E_q).
  - This is the classical Gaussian-integer form of the problem in a new geometric dress.
- `[OPEN]` These remain undecided:
  - the 60 weight-32 classes with H − M not shown effective;
  - the 400 undetermined weight-24 classes.
- `[NEXT]` For a fixed face, D_q has bounded q (the face fixes the primes), and Jac(D) splits into CM curves over
  ℚ(i). So elliptic Chabauty on E_q(ℚ(i)) with x = t ∈ ℚ(i) is the natural follow-up for the open face
  (161, 240, 289).
