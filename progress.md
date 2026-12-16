# Progress log — Perfect Cuboid workspace

Labels: `[PROVED & VERIFIED (LEAN)]`, `[COMPUTED / EMPIRICAL (PYTHON)]`, `[CONJECTURE]`,
`[IN PROGRESS - SORRY]`.

Environment notes: Lean 4.36.0 toolchain installed from GitHub releases because
release.lean-lang.org is blocked. Mathlib v4.36.0 comes from the cache.mathlib.org prebuilt cache.
`lake build` takes ≈15 s. PARI/GP is used through `cypari2` (pip). `scripts/check_axioms.lean`
prints the axioms of the main theorems; run it with `cd lean && lake env lean ../scripts/check_axioms.lean`.

---

## 2026-12-15 — Session 1: low-degree curves on S over F_p (Target 4)

Files: `curves/search_curves_fp.py`, `curves/RESULTS.md`, `curves/search_log.txt`.

* `[COMPUTED / EMPIRICAL (PYTHON)]` Ansatz: π : S → ℙ²_{(a:b:c)} is a finite (ℤ/2)⁴-cover.
  A curve of degree δ ≤ 4 has image Γ of degree m with δ = m·2^r, where r is the rank of the
  classes of q_e, q_f, q_g, q_d in k(Γ)*/k(Γ)*². Families searched: LINE, CONIC, CUBIC (vertex
  normal form), QUART (wPQ normal form), SIGMA (elliptic quartics via the coordinate-point
  argument).
* Survivors, identical for p = 13, 17, 29, 37, 41 (CONIC only p ≤ 17, CUBIC only p ≤ 29):
  1. 24 conics over abc = 0 (trivial, one edge zero);
  2. 24 genus-1 quartics over a = ±b, a = ±c, b = ±c (defined over ℚ(√2));
  3. 24 genus-1 quartics over a²+2b²+c² = 0 and permutations (no real points);
  4. branch-locus curves: 8 conics with d = 0, and quartics with e = 0 over a = ±ib.
  No other lines, conics, twisted cubics or rational quartics were found.
* Caveats: the search only sees curves whose data are F_p-rational. Degenerations mod p are not
  excluded. The structural reductions behind the families are written up but not machine-checked.

---

## 2026-12-15 — Session 2, Phase 1: Lean foundation, survivors in char 0, no lines

Goal: set up Lean and Mathlib; prove the survivors have no nontrivial rational points; prove S
has no lines over ℚ̄.

Files: `lean/lakefile.toml`, `lean/Cuboid/Basic.lean`, `lean/Cuboid/NoLines.lean`,
`scripts/01_no_lines_groebner.py`, `scripts/check_axioms.lean`.
`lake build`: success, 0 warnings, no `sorry`/`admit`/`axiom`. The axioms used are only `propext`,
`Classical.choice`, `Quot.sound`.

* `[PROVED & VERIFIED (LEAN)]` `Cuboid.surviving_families_no_rational_points`: a point of S(ℚ)
  with a, b, c ≠ 0 satisfies abc ≠ 0, a ≠ ±b, a ≠ ±c, b ≠ ±c, a²+2b²+c² ≠ 0, 2a²+b²+c² ≠ 0 and
  a²+b²+2c² ≠ 0. So it lies on none of the 72 surviving curves, each of which lies over one of
  these plane curves Γ. Ingredients:
  - `family2`: a = ±b forces e² = 2a², so a = 0. This uses `rat_sq_ne_two`, derived from
    Mathlib's `irrational_sqrt_two`.
  - `family3`: positivity.
  - Corollary for integer cuboids: `PerfectCuboid.not_on_surviving_families`.
* `[PROVED & VERIFIED (LEAN)]` `Cuboid.no_lines`: over any field with 2 ≠ 0, if the plane
  spanned by p, q ∈ K⁷ lies in the cone over S, then p and q are dependent. **S contains no lines
  over ℚ̄.** Proof: by the Lagrange identity the three 2×2 minors of the (a,b,c)-parts vanish;
  a nontrivial combination then has a = b = c = 0 and is forced to be 0.
* `[COMPUTED / EMPIRICAL (PYTHON)]`, an exact certificate: `scripts/01_no_lines_groebner.py`.
  Each reduced-row-echelon case of a line gives a reduced Gröbner basis {1} over ℚ, so there are
  no ℚ̄-solutions by the Nullstellensatz. This agrees with the Lean proof.
* (Superseded in Session 3: both directions of the Target 1 equivalence are now proved.)
* Dead end / environment: release.lean-lang.org is blocked (worked around via GitHub releases).
  cache.mathlib.org was blocked at first and then allowed.

---

## 2026-12-15 — Session 2, Phase 2: fixed-face curves C_t (Targets 2 & 3)

Goal: find the singular values of t for C_t ⊂ ℙ⁴; find the elliptic quotients and their ranks
for the four smallest Euler-brick faces.

Files: `scripts/02_fixed_face_jacobian.py`, `scripts/03_elliptic_quotients.py` (outputs in
`scripts/output/`), `lean/Cuboid/FixedFace.lean`.
`lake build`: success, 0 warnings, no `sorry`/`admit`/`axiom`. The axioms used are only `propext`,
`Classical.choice`, `Quot.sound`.

### Target 2: singular fibres
* `[COMPUTED / EMPIRICAL (PYTHON)]`, exact over ℚ: C_t = {a²+c²=f², t²a²+c²=g², (1+t²)a²+c²=d²}.
  A lex Gröbner elimination of ⟨Q, all 10 maximal Jacobian minors⟩ in each chart gives
  **singular values t ∈ {0, ±1, ±i}**, i.e. t²(t²−1)(t²+1) = 0. An explicit singular point is
  verified for each. The only positive rational singular value is t = 1, the square face, which is
  already excluded since e = √2·a.
* `[COMPUTED / EMPIRICAL (PYTHON)]` A smooth C_t has genus 5. This follows from Riemann–Hurwitz for
  the (ℤ/2)⁴-cover C_t → ℙ¹, w = c²/a², which is branched at the 5 points w ∈ {0, −1, −t², −1−t², ∞}
  (distinct iff t ∉ {0, ±1, ±i}). It is cross-checked against the sum of the genera of the 15
  quadratic subcovers, which is 5.
* `[PROVED & VERIFIED (LEAN)]` `Cuboid.fixedFace_smooth`: over any field with 2 ≠ 0, if
  t(1−t²)(1+t²) ≠ 0, a point of the cone over C_t at which all 3×3 minors of the Jacobian
  (`jacFF`, written with Mathlib `Matrix.det`) vanish is 0. So C_t is smooth for generic t.
  The converse (singularity at t ∈ {0, ±1, ±i}) is only computed in Python.

### Target 3: elliptic quotients (t = 117/44, 21/20, 24/7, 132/85)
Scale so that a = p and b = q (face legs) and e is the face diagonal. The 15 quadratic subcovers
of C_t → ℙ¹_X (X = c²) give exactly 5 genus-1 quotients, and J(C_t) ~ E_cfg × E_cfd × E_cgd × E_fgd × E_all:
`E_cfg: Y²=X(X+p²)(X+q²)`, `E_cfd: Y²=X(X+p²)(X+e²)`, `E_cgd: Y²=X(X+q²)(X+e²)`,
`E_fgd: Y²=(X+p²)(X+q²)(X+e²)`, `E_all: Y²=X(X+p²)(X+q²)(X+e²)`.
The maps (X,Y) = (c², cfg) etc. are verified symbolically. There are no genus-2 quotients among the
quadratic subcovers.

`[COMPUTED / EMPIRICAL (PYTHON+PARI)]` Ranks come from PARI `ellrank`, a 2-descent with an
unconditional upper bound, and `ellanalyticrank`; the two agree everywhere:

| face (a,b,e) | E_cfg | E_cfd | E_cgd | E_fgd | E_all |
|---|---|---|---|---|---|
| (44,117,125)  | 1 | **0** (N=2145) | 1 | 2 | 1 |
| (240,252,348) | 1 | 1 | **0** (N=48720) | 2 | 1 |
| (140,480,500) | 1 | **0** (N=1680) | **0** (N=210) | 2 | **0** |
| (85,132,157)  | 1 | 1 | **0** (N=440385) | 1 | 1 |

Every face has a rank-0 quotient E_{P,E}: Y² = X(X+P²)(X+E²), with P a leg and E the diagonal.
Its torsion is ℤ/4 × ℤ/2, with affine X-coordinates {0, −P², −E², ±PE}. A cuboid would give
X = c² > 0, so X = PE; but PE ∈ {5500, 87696, 70000, 20724} is never a square.

* `[PROVED & VERIFIED (LEAN)]`, conditional on the Mordell–Weil hypothesis:
  - `Cuboid.no_cuboid_of_MW` and `Cuboid.no_cuboid_face`: if every rational point of
    Y²=X(X+P²)(X+E²) has X ∈ {0, −P², −E², ±PE} (`MWHyp P E`) and PE is not a square, then no
    perfect cuboid has an (a,b) face of shape P:Q (either orientation).
  - Instances: `no_cuboid_face_44_117`, `_240_252`, `_140_480`, `_85_132`.
  `MWHyp` is an explicit theorem hypothesis, not an axiom. It is **not** proved in Lean, because
  Mordell–Weil and 2-descent are not available in Mathlib.
* `[COMPUTED / EMPIRICAL (PYTHON+PARI)]` `MWHyp 44 125`, `MWHyp 252 348`, `MWHyp 140 500` and
  `MWHyp 132 157` hold: rank 0 (2-descent upper bound 0 and analytic rank 0), and the torsion
  X-set equals the Lean list. This is asserted in `check_lean_hypotheses()`.
* **Conclusion** `[COMPUTED (PARI) + PROVED (LEAN) reduction]`: no perfect cuboid has a face similar
  to 44×117, 240×252, 140×480 or 85×132. By the symmetry of the equations this holds for any of
  its three faces.

### Dead ends / limits
* The rank-0 step relies on PARI. A Lean proof would need a formal 2-descent: an injective map
  E(ℚ)/2E(ℚ) → (ℚ*/ℚ*²)², local insolubility of the other homogeneous spaces, and Mordell–Weil
  finiteness. None of this is in Mathlib.
* Quotients of positive rank (E_cfg, E_fgd, …) give nothing on their own. Chabauty on C_t (genus 5)
  would need rank J(C_t) < 5, and here it is 1+0+1+2+1 = 5 for (44,117): not applicable.

### Next steps
1. Survey more Euler-brick faces automatically. Is there a face with *no* rank-0 quotient? Such
   faces are the only ones not settled by this method.
2. Formalise Target 1, the integer ↔ rational-sphere equivalence, in Lean.
3. Investigate whether an elementary descent proving `MWHyp` for a single curve could be written
   in Lean via explicit homogeneous-space congruence obstructions.

---

## 2026-12-15 — Session 3: `pe_not_square`, Target 1 finished, face survey, descent for (3,4,5)

Files: `lean/Cuboid/RightTriangle.lean` (new), `lean/Cuboid/Basic.lean`,
`lean/Cuboid/FixedFace.lean`, `lean/Cuboid/Descent.lean` (new), `scripts/04_face_survey.py`,
`scripts/05_descent_E15.py`, `scripts/check_axioms.lean`; outputs in `scripts/output/`.
`lake build`: success, 0 warnings, no `sorry`/`admit`/`axiom` in `lean/`.
`cd lean && lake env lean ../scripts/check_axioms.lean`: all 26 listed theorems use only
`propext`, `Classical.choice`, `Quot.sound`.

### Target 1a — universal non-square lemma
* `[PROVED & VERIFIED (LEAN)]` `Cuboid.FRT.not_fermat_right_triangle`: `x⁴ − y⁴ = z²` over ℤ
  forces `y = 0` or `z = 0` (Fermat's right triangle theorem). Mathlib only has `a⁴ + b⁴ ≠ c²`,
  which is a different curve (conductor 64 vs 32). The proof is a minimal-counterexample descent
  modelled on Mathlib's `Fermat42`. Take a minimal `|x|` with `gcd(x,y) = 1`; then `(y², z, x²)`
  is a primitive Pythagorean triple.
  - `y` odd: `m⁴ − n⁴ = (xy)²` with `m < x`.
  - `y` even: `x² = t⁴ + 4s⁴`, and classifying `(t², 2s², x)` gives `t² = α⁴ − β⁴` with
    `α < x` (`descent_aux`).
* `[PROVED & VERIFIED (LEAN)]` `Cuboid.pe_not_square_prim` and `Cuboid.pe_not_square`: for
  *every* Pythagorean triple `P² + Q² = E²` of positive integers (primitive or not), `P·E` is
  not the square of a rational. Proof: divide by `gcd(P,Q)`. Then `gcd(p,e) = 1` gives `p = u²`,
  `e = v²`, so `v⁴ − u⁴ = q²`.
* `no_cuboid_face` now takes only `hP, hQ, hPQE, hMW`. The `m, m², (m+1)²` bracketing hypotheses
  are gone, and the four instances were updated. New in `FixedFace.lean`:
  - `no_cuboid_face_of`: a face `P:Q` is excluded as soon as `w² + P², w² + E² ∈ ℚ²` forces
    `w = 0`.
  - `face_of_MW`: `MWHyp` together with `pe_not_square` implies that hypothesis.

### Target 1b — sphere ⇔ primitive cuboid
* `[PROVED & VERIFIED (LEAN)]` in `Basic.lean`:
  - `PerfectCuboid.Primitive` means `gcd(a,b,c) = 1`.
  - `OnSphere x y z` means `x,y,z > 0`, `x²+y²+z² = 1` and `1−x², 1−y², 1−z² ∈ ℚ²`.
  - `PerfectCuboid.onSphere`: a cuboid gives `(a/d, b/d, c/d)`, with `1−x² = (g/d)²` etc.
  - `exists_primitive_of_nat`: divides any integer cuboid by `G = gcd(a,b,c)`. It uses
    `G² ∣ e² ⇒ G ∣ e` and `gcd(Ga',Gb',Gc') = G·gcd(a',b',c')`.
  - `OnSphere.exists_cuboid`: a sphere point gives a primitive cuboid with `x = a/d`,
    `y = b/d`, `z = c/d`. Clear denominators by `N = den x·den y·den z`; integrality of the
    diagonals comes from `Rat.isSquare_natCast_iff`.
  - `exists_primitive_iff_onSphere`: a primitive perfect cuboid exists ⇔ `OnSphere` has a
    rational point.

### Target 2 — automated face survey (`scripts/04_face_survey.py`, cypari2)
All primitive faces `(P,Q,E)`, `P<Q`, are generated from `(m,n)`. For each face the five
quotients `E_cfg, E_cfd, E_cgd, E_fgd, E_all` are built. A rank is accepted only when it is
certified by PARI `ellrank`: upper bound 0 from 2-descent, or lower bound ≥ 1 from an explicit
point. `ellanalyticrank` overflowed the PARI stack for large conductors, so no analytic input is
used. A face is "killed" if some rank-0 quotient has no torsion point with `X = c² > 0` making all
the needed factors squares.

* `[COMPUTED / EMPIRICAL (PYTHON+PARI)]` For **E ≤ 250**: 39 primitive faces.
  - (a) **39/39 = 100 %** are killed by a rank-0 quotient.
  - (b) The smallest face with a rank-0 `E_{leg,E}` is **(3,4,5)**: `E_cfd` (leg 3) has
    `N = 240` and `E_cgd` (leg 4) has **`N = 15`**. The ranks for (3,4,5) are
    cfg 0, cfd 0, cgd 0, fgd 1, all 0.
  - (c) **No** face with E ≤ 250 has all five ranks ≥ 1.
  Output: `scripts/output/04_face_survey.txt`.
* `[COMPUTED / EMPIRICAL (PYTHON+PARI)]` For **E ≤ 3000**: 477 faces.
  - 406 (85.1 %) are killed.
  - 25 have an undetermined rank (2-descent gap, e.g. (48,575,577), (105,608,617)).
  - 46 have all five quotients of certified rank ≥ 1. The **first genuinely hard face is
    (161,240,289)**, then (44,483,485), (33,544,545), (200,609,641), …
  Output: `scripts/output/04_face_survey_E3000.txt`.

### Target 3 — elementary descent for the face (3,4,5), leg 4: `E₄₅ : Y² = X(X+16)(X+25)`, N = 15
Verified by `scripts/05_descent_E15.py` (18 checks, all pass):
* rank 0, torsion ℤ/4×ℤ/2
* `δ(T) = {(1,1),(−1,−1),(5,1),(−5,−1)}`
* `E₁₄ : Y² = X(X+1)(X+16)` is isogenous (also N = 15, same `a_p`)
* every identity below

The face problem (`w² + 16`, `w² + 25` both rational squares) is exactly the class-(1,1)
homogeneous space of `E₄₅`. Local conditions on the other classes cannot help with it, so the
descent has to work on this class.

* `[PROVED & VERIFIED (LEAN)]` `Descent.face45_quartic`: `s = (F+w)/4` gives `w = 2(s²−1)/s` and
  `(Ds)² = (4s²+1)(s²+4)`. With `s = ±M/N` in lowest terms, `(4M²+N²)(M²+4N²)` is a square, with
  `M, N > 0` and `M ≠ N`.
* `[PROVED & VERIFIED (LEAN)]` `Descent.quartic_classes`: `gcd ∣ 15`, from `4y − x = 15N²` and
  `4x − y = 15M²`. The classes 3 and 15 are ruled out mod 3 (`three_dvd_of_dvd`). So either
  - (I) `4M²+N² = A², M²+4N² = B²`, or
  - (II) `4M²+N² = 5A², M²+4N² = 5B²`.
* `[PROVED & VERIFIED (LEAN)]` `Descent.classI_trivial`: in (I), `M, N` cannot both be odd
  (mod 8, `not_both_odd`). With `M = 2M'`, `t = N/M'` satisfies `t²+1 = □` and `t²+16 = □`, which
  is the face problem of `E₁₄`.
* `[PROVED & VERIFIED (LEAN)]` `Descent.face45_of_descent` and
  `Descent.no_cuboid_face_3_4_of_descent`: **no perfect cuboid has a 3:4 face**, given two
  hypotheses:
  - `h14`: `t²+1, t²+16 ∈ ℚ² ⇒ t = 0`;
  - `hII`: coprime solutions of (II) have `M = N`.

  Also `Descent.h14_of_MW : MWHyp 1 4 → h14` (the torsion point `X = 4` would need `5 ∈ ℚ²`).
* **Wall (logged as required)** `[IN PROGRESS — the remaining homogeneous spaces]`. The proof
  is not unconditional. The remaining spaces are two 2-coverings of the isogenous curve
  `E₁₄ : Y² = X(X+1)(X+16)` (both have Jacobian `E₁₄`, via `x = 4u²`):
  - `F₁₄ : t² + 1 = □, t² + 16 = □` (class (1,1); trivial points `t = 0, ∞`);
  - `D_II : u² + 4 = 5□, 4u² + 1 = 5□` (`u = N/M`; trivial points `u = ±1`).

  `[COMPUTED / EMPIRICAL (PYTHON)]` Neither has a nontrivial point with numerators and
  denominators below 300 or 400.
  What remains is to close the loop. The pencil of quadrics of `F₁₄` has a member whose
  parametrisation gives the fully split quartic `(3m−4n)(3m+4n)(5m−4n)(5m+4n) = □` (classes
  `δ ∈ ±{1,2}`). The class `δ = 1`, `(4n)² + A² = (3m)²`, `(4n)² + B² = (5m)²`, maps back to
  `F₄₅` by `w'' = 16n/A` (identity checked in the script). Heights along the loop are
  `H(w'') ≈ H(w)^{1/4}`. A complete unconditional proof therefore needs:
  - (i) the same treatment of `D_II` and of the classes `δ = −1, ±2`;
  - (ii) a strict height inequality at each step.

  That is a finite, Fermat-style minimal-counterexample argument, like `RightTriangle.lean` but
  with roughly 4–6 linked homogeneous spaces. It is not done yet.

### Next steps
1. Close the descent loop for (3,4,5). Work out the classes `δ ∈ {−1, ±2}` of the `F₁₄` quartic
   and the analogous step for `D_II` (Python first). Then formalise them as a single strong
   induction on `max(M,N)` over the union of the homogeneous spaces. This would make
   `no_cuboid_face_3_4` unconditional.
2. Tighten the 25 undetermined faces with `ellrank` at higher effort, or with 4-descent.
3. Study the first hard face (161,240,289): all five quotients have rank ≥ 1. Look at the genus-5
   curve C_t directly (Chabauty needs rank J < 5; check the actual sum of ranks).

---

## 2026-12-15 — Session 4: K3 quotient, infinite Euler-brick families, root-number laws, high-rank probe

Files: `scripts/06_k3_families.py`, `scripts/07_rootno_parity.py`, `scripts/08_high_rank_probe.py`
(outputs in `scripts/output/`), `lean/Cuboid/Families.lean` (new), `scripts/check_axioms.lean`.
`lake build`: success, 0 warnings, no `sorry`/`admit`/`axiom`. `check_axioms.lean`: all 35
theorems use only standard axioms (`propext`, `Classical.choice`, `Quot.sound`; three of the
pure identities use only `propext`, `Quot.sound`).

### 1. The Euler-brick K3 `K` and the (dual) Saunderson families
(`06_k3_families.py`, 22 checks, all pass)
* `[COMPUTED (SYMPY)]` Facts about `ι : (a,b,c) ↦ (bc, ac, ab)`:
  - It maps Euler bricks to Euler bricks: `(bc)² + (ac)² = (ce)²`, etc.
  - `ι∘ι = abc·id`.
  - It does **not** preserve `d² = a²+b²+c²`; the two diagonal curves below are different.
* **Saunderson** `(u(4v²−w²), v(4u²−w²), 4uvw)` with `(u,v,w) = (m²−n², 2mn, m²+n²)`:
  - `[PROVED & VERIFIED (LEAN)]` `Families.saunderson_euler`, and `saunderson_diag`:
    `A²+B²+C² = (m²+n²)² · (X⁴ + 72X²Y² + 16Y⁴)` with `X = m²−n²`, `Y = mn`.
  - `[COMPUTED]` The diagonal curve `C_S : y² = t⁸+68t⁶−122t⁴+68t²+1` has genus 3. The brick's
    D4 symmetry (`t ↦ −t, 1/t, (t+1)/(t−1)`) splits `J(C_S) ~ E₁₆₀² × E₈₀`. `E₁₆₀` has rank 1;
    `E₈₀` has **rank 0** (certified by the 2-descent bound) and torsion ℤ/4. In Weierstrass form
    the quartic is `E_S : y² = x(x²+72x+16)` with `x = (X/Y)²`, and `E_S(ℚ) = {O, (0,0), (−4,±32)}`.
* **Dual Saunderson** `ι(A,B,C) = (BC, AC, AB)`:
  - `[PROVED & VERIFIED (LEAN)]` `dual_euler`, and `dual_diag`:
    `diag² = (2mn(m²−n²))² · (U⁴+4V⁴)(17U⁴−16U²V²+4V⁴)` with `U = m²+n²`,
    `V = m²+2mn−n²`. This is the product of the four quartics `Q₁Q₂Q₃Q₄`.
  - `[COMPUTED]` The diagonal curve `C_D` has degree 16, so genus 7.
    - Quotient by `⟨t↦−t, t↦1/t⟩`: `y² = g(z)`, an elliptic curve of conductor 136 and rank 1.
      The other three pieces, each of genus 2, are `y² = (z²−4)g(z)`, `y² = (z±2)g(z)`.
    - Frobenius char-polys: `H₃ : y² = (z−2)g(z)` splits over ℚ into two elliptic curves.
      `H₁ ~ H₂` has an irreducible char-poly at `p = 7`, so it is not ℚ-split.
    - Quotient by the second Klein group `⟨τ: t↦(t+1)/(t−1), t↦−1/t⟩` gives
      **`Q_D : Y² = (v²+4)(17v²−16v+4)`**. Its Jacobian has conductor 80, **rank 0** and
      `#E(ℚ) = 4`.
    - `Q_D(ℚ) = {v=0 (Y=±4), v=1 (Y=±5)}`: four points, so these are all of them. They pull back
      to `t ∈ {0, ±1, ∞}` (degenerate) and `t = ±i`.
* `[PROVED & VERIFIED (LEAN)]`, conditional on explicit statements about the rank-0 quotients:
  - `Families.saunderson_no_cuboid` / `saunderson_not_perfect`: given `QuarticS`
    (`X⁴+72X²Y²+16Y⁴ = Z² ⇒ XY = 0`), every Saunderson brick with an integral space diagonal is
    degenerate (`C = 0`). This also holds for any perfect cuboid proportional to one, with the
    edges in any order. `quarticS_of_MW : MWS → QuarticS`, where `MWS` states
    `E_S(ℚ)_aff ⊂ {x=0, x=−4}`.
  - `Families.dual_no_cuboid` / `dual_not_perfect`: the same for the dual family, given
    `QuarticD` (`Q_D(ℚ)` has `v ∈ {0,1}`).
  - `[COMPUTED (PARI)]` `MWS` and `QuarticD` hold (rank 0 from the 2-descent upper bound, plus the
    torsion and point counts above).
  - **Conclusion `[COMPUTED (PARI) + PROVED (LEAN) reduction]`: neither Saunderson's family nor
    the dual Saunderson family contains a perfect cuboid.** A brute-force check over
    `0 < n < m < 120` agrees.
* **Candidate unconditional theorem `[CONJECTURE → next step]`**: prove `QuarticS` in Lean by a
  Fermat descent, as was done for `x⁴−y⁴=z²`.
  - The 2-isogeny pair `E_S : x(x²+72x+16)` and `E_S' : x(x²−144x+5120)` both have rank 0. The
    descent images are `α(E_S) = {±1}` and `α'(E_S') = {1,5}`, so each descent step keeps only
    one nontrivial class, exactly as in the right-triangle proof.
  - `X` even reduces to `X'⁴ + 18X'²Y² + Y⁴ = Z'²`, i.e. `(X'²+Y²)² + (4X'Y)² = Z'²`
    (`E : x(x²+18x+1)`, conductor 80, rank 0). There, `X', Y` both odd is impossible, by parity
    of the Pythagorean parametrisation.
  - This is the most promising route to an **unconditional** "infinite family with no perfect
    cuboid" theorem.
* Not attempted: further rational or elliptic curves on `K` from its other elliptic fibrations;
  only the D4-quotients of the two families were analysed.

### 2. Root numbers across all 477 faces (`07_rootno_parity.py`)
* `[COMPUTED (PARI)]` `ε(cfd)ε(cgd)ε(all) = +1` is **false** in general: it is +1 for 241 faces
  and −1 for 236.
* `[COMPUTED (PARI), exact on 477/477 faces]` The products obey two laws. Here `P_odd` is the odd
  leg and `(2/·)` is the Kronecker symbol:
  - **(L1)** `ε(cfd)ε(cgd)ε(all) = (2/P_odd) · ∏_{ℓ odd, ℓ | PQE(Q²−P²)} (−χ₋₄(ℓ))`.
  - **(L2')** `ε(cfg)ε(fgd) = (2/P_odd) · ∏_{ℓ odd, ℓ | PQ(Q²−P²)} χ₋₄(ℓ)`.
    Here `E_fgd ≅ E_cfg ⊗ χ₋₄` (`ellisisom`, 477/477), so `ε(cfg)ε(fgd) = −1` is not universal
    either (245/477).
* Local explanation. The per-curve `w_ℓ` table in the output agrees with every case below.
  - `w_∞ = −1` for each curve.
  - For `E_{A,B} : Y² = X(X+A²)(X+B²)` with `A²+C² = B²` and odd `ℓ`:
    - `ℓ | AB`: the reduction is a node with tangent slopes `±B` or `±C`, so it is split and
      `w_ℓ = −1`.
    - `ℓ | C`: the node has slopes `±√(−A²)`, so `w_ℓ = −χ₋₄(ℓ)`.
    - The same rule gives `E_cfg` (`w_ℓ = −1` at `ℓ | PQ`, `−χ₋₄(ℓ)` at `ℓ | Q²−P²`), and the
      twist multiplies by `χ₋₄(ℓ)` for `E_fgd`.
  - `E_all` has `w_ℓ = −1` at `ℓ | PQE` and `−χ₋₄(ℓ)` at `ℓ | Q²−P²`. This is empirical, from the
    Jacobian model.
  - At `ℓ = 2`, the product `w₂(cfd)w₂(cgd)w₂(all) = −(2/P_odd)` and `w₂(cfg)w₂(fgd) = (2/P_odd)`.
    Both depend only on `P_odd mod 8`. This is empirical: Tate's algorithm at 2 was not done by
    hand.
  - (L1) is then `(−1)³ · (−(2/P_odd)) · ∏(−χ₋₄(ℓ))`.
* Consequence (under the parity conjecture): `rank(cfd)+rank(cgd)+rank(all)` and
  `rank(cfg)+rank(fgd)` have parities given by explicit congruences on `(p, q, e)`. There is no
  universal parity obstruction.

### 3. High-rank probe (`08_high_rank_probe.py`, |nᵢ| ≤ 5)
* `[COMPUTED (PARI)]` All 46 hard faces have an exact `rank E_cfg` (`ellrank` lower = upper):
  23 have rank 1, 21 rank 2 and 2 rank 3. The rank-3 faces are **(741,1540,1709)** and
  **(1357,1476,2005)**. Saturated generators and heights are in the output.
* Top 6 faces (two of rank 3, four of rank 2): every `Σ nᵢPᵢ + T` with `|nᵢ| ≤ 5`, `T` torsion
  (10640 points for rank 3, 960 for rank 2).
  - Euler bricks (`X = c²` with `X+P²`, `X+Q²` squares) arise only from even combinations
    (`2E(ℚ)`), as the 2-descent predicts: 124 distinct bricks per rank-3 face, 24 per rank-2 face.
  - **No perfect cuboid.** There are no near misses either: the squarefree kernel of `X+E²` has
    `log₁₀` between 0.61 and 0.91 times the number of digits of its numerator.
* Dead end: small Mordell–Weil combinations on high-rank faces show no structure toward a perfect
  cuboid. This probe gives no evidence for a counterexample.

### Next steps
1. Prove `QuarticS` (and `x⁴+18x²y²+y⁴=z²`) unconditionally by a Fermat descent in Lean. That
   would make `saunderson_no_cuboid` an unconditional theorem about an infinite family.
2. Do the same for `Q_D` (conductor 80, `E(ℚ) ≅ (ℤ/2)²`) to make the dual family unconditional.
3. Prove the local root-number laws (L1)/(L2') by hand at odd `ℓ` (Tate's algorithm) and at 2.
4. Close the 3:4:5 descent loop (Session 3 next step 1).

---

## Session 5 (2026-12-15): rigorous root-number laws; Picard lattice and Brauer group of S̃

### Target 1. Proof of (L1) and (L2') (`09_rootno_proof.py`, `docs/root_number_laws.md`)
* `[PROVED (pen-and-paper, every algebraic step script-verified; not Lean)]` Both laws hold for every
  primitive face. 21/21 checks pass. Mathlib has no root numbers, so this cannot be formalized now.
  The proof quotes two standard facts:
  - (R1) `w = −1` at ∞ and for split multiplicative reduction; `w = +1` for non-split multiplicative
    reduction and for good reduction.
  - (R2) (Rohrlich) `w(E⊗ψ) = ψ(−1)` when `E` is semistable at `p` and `ψ` is a ramified quadratic
    character.
* Odd `ℓ`. `A`, `B`, `E` and `B²−A²` are pairwise coprime away from 2, so at a bad odd `ℓ` exactly two
  roots collide. The reduction is therefore multiplicative, and `w_ℓ = −((r₀−s)/ℓ)`. The table of
  `r₀−s` values is in the doc. Checked against PARI on 16 475 (curve, ℓ) cases with 0 mismatches.
* `ℓ = 2`, with `v = v₂(B)`.
  - The Frey substitution `x = 4X`, `y = 8Y+4X` (symbolically verified) puts **cfg** `(a,b) = (−A², B²)`,
    **cBd** `(−E², B²)` and **all** (after `x ↦ x − B²E²`) `(E²(B²−A²), −B⁴)` in semistable form at 2:
    - cfg and cBd: good reduction for `v = 2`; split `I_{4v−8}` for `v ≥ 3`. The split condition is
      `a₂` even, which holds because `A² ≡ E² ≡ 1 (16)`.
    - all: split `I_{8v−8}` for every `v`.
  - `cAd ≅ cBd ⊗ χ₋₄` and `fgd ≅ cfg ⊗ χ₋₄` (explicit translations verified). (R2) then gives `w₂ = −1`;
    the reduction is `I*_{4v−8}` with `f₂ = 4`.
  - Tate's algorithm (`elllocalred`) agrees on 654 representatives, covering all classes `(m,n)` mod 16
    and `v = 2..9`.
  - So `w₂(cAd)w₂(cBd)w₂(all) = −(2/A)` and `w₂(cfg)w₂(fgd) = (2/A)`. This proves (L1) and (L2').
* Correction to Session 4: the PARI Kodaira code `n+4` means `I_n`. The 2-adic types are
  `I_{4(v−2)}`, `I*_{4(v−2)}` and `I_{8(v−1)}`, not the codes misread earlier.
* Parity forcing. **No** congruence class of `(m,n)` mod 16 or mod 32 (among those with ≥ 3 faces with
  `E ≤ 3000`) has a constant 5-tuple of root numbers (0 classes). The odd-prime factors depend on the
  factorizations of `A`, `B`, `E` and `B²−A²`. Dead end: root numbers alone give no congruence family
  on which all five quotients have even analytic rank.

### Target 2. Picard lattice and algebraic Brauer group (`10_brauer_picard.py`, `notes/brauer_picard.md`)
All `[COMPUTED (sympy/PARI, exact)]`, ALL PASS, about 15 min runtime.
* **Singularities.** S is **not smooth**, contrary to CLAUDE.md: it has exactly 48 A1 points, found by an
  exact Jacobian case split.
  - 24 lie over the coordinate points of ℙ²(a:b:c).
  - 24 lie over (1:±i:0), (1:0:±i), (0:1:±i).
  - All 48 lie over abc = 0.
* **Generators.** 140 classes on S̃: 24 + 8 conics, 12 + 24 + 24 smooth genus-1 quartics, and 48 E_x. Each
  curve is S ∩ (linear space); its smoothness, degree and genus were verified.
* **Intersection matrix.**
  - Self-intersections: C̃² = −4 (adjunction) and E² = −2. E·C̃ was checked exactly.
  - C̃·D̃ was counted on S(𝔽_p) with tangent-space transversality, at p = 1009 and 2521 (identical results).
  - Validated by 19 completely split hyperplane sections: π*H·X = deg X for all generators, and H² = 16.
* **Λ = Pic(S̃_ℚ̄).**
  - Rank 64, signature (1,63), **discriminant −2²⁸**, discriminant group (ℤ/8)⁴(ℤ/4)⁶(ℤ/2)⁴.
  - The rank and discriminant match Stoll–Testa. That the 140 classes generate Pic is taken from them, not
    re-proved.
  - Invariant ranks: Λ^σ = 49, Λ^τ = 60, Λ^στ = 47, **Pic(S̃_ℚ) = Λ^G = 46**.
* **Br₁(S̃)/Br₀ = H¹(G, Λ) = 0.** The same holds over ℚ(√2), ℚ(i) and ℚ(√−2). There is no algebraic
  Brauer–Manin obstruction. Dead end; only Br(S̃)/Br₁ remains (not computed).
* **U = S̃ ∖ {abc = 0}.** D_triv = 24 conics + 48 E_x.
  - Rank of ⟨D⟩ = 58, so the units have rank **14**.
  - **Pic(Ū) ≅ ℤ⁶ ⊕ (ℤ/2)²**.
  - **H¹(G, Pic Ū) ≅ (ℤ/2)⁹**; over the quadratic subfields (ℤ/2)⁴ for ⟨σ⟩ and (ℤ/2)⁶ for ⟨τ⟩ and ⟨στ⟩.
  - dim H¹_ét(Ū, μ₂) = 14 (units) + 2 (Pic[2]) = 16.
* **Even sets of nodes.** Cl(S̄) = Λ/⟨E_x⟩ ≅ ℤ¹⁶ ⊕ **(ℤ/2)¹⁰**, and H¹(G, Cl S̄) ≅ (ℤ/2)¹⁷.
  - So S has a (ℤ/2)¹⁰ family of quasi-étale double covers.
  - Each nonzero class of Pic(Ū)[2] is represented by a set of 16 nodes. The other 8 dimensions become
    unit Kummer covers on U.
* **Obstruction question.** Br₁(S̃) is trivial, so every nonconstant class in Br₁(U) is ramified along D. This
  includes the (ℤ/2)⁹ classes and the algebras (unit, constant). By Harari's formal lemma such classes cannot
  empty U(𝔸)^B, and torsor descent on U reduces to Br₁(U) (Harari–Skorobogatov). **Dead end as an
  obstruction.** The covers still serve as descent maps for searches.

### Next steps
1. Write explicit equations for the quasi-étale double covers of S attached to the even 16-node sets.
   Find their elliptic or genus-2 fibrations and test them for rank-0 fibres over the face parameter t.
2. Transcendental Brauer group of S̃: H² of the transcendental lattice, of rank b₂ − 64. This needs b₂(S̃),
   which in turn needs the Hodge numbers of the complete intersection.
3. The carried-over Lean targets: `QuarticS` by Fermat descent, `Q_D`, and the 3:4:5 descent loop.

## Session 6 (2026-12-15): transcendental lattice and odd Brauer group; quasi-étale covers and Prym descent

* **CLAUDE.md fixed.** S has exactly 48 A1 nodes, all over abc = 0. Work happens on S̃ (K² = 16, p_g = 7, q = 0,
  ρ = 64, disc −2²⁸). Upstream's "Mandatory Lean 4 Policy" was merged from main.
* **Lean this session (`lake build` OK, 18268 jobs; `check_axioms.lean` shows only propext, Classical.choice,
  Quot.sound; 0 sorry/admit/axiom):**
  - `Cuboid/Nodes.lean` `[PROVED & VERIFIED (LEAN)]`
    - `singular_abc_eq_zero`: over a field of characteristic ≠ 2, every singular point of S has abc = 0.
    - `node_typeI_singular`, `node_typeII_singular`.
  - `Cuboid/Covers.lean` `[PROVED & VERIFIED (LEAN)]`
    - `chi_OS` (χ = 8) and the Noether/Betti/signature numerics.
    - `deck_orthogonality`: character orthogonality for (ℤ/2)ⁿ.
    - The Kummer identities and the flip lifts on w² = d+e, which anticommute.
    - `Yt_lift_f`, `Yt_kummer_half`, `prym_factor_over_Q`.
    - The odd-Brauer arithmetic certificate `odd_brauer_certificate`.
    - `brauer_odd_trivial`, conditional on the explicit hypothesis `BrauerOddHyp`.

### Target 1 (`11_transcendental_brauer.py`, ALL PASS; `notes/transcendental_brauer.md`)
* `[COMPUTED]` Invariants and rank split.
  - χ = 8, c₂ = 80, b₂ = 78, h^{1,1} = 64, rank T = 14.
  - The (ℤ/2)⁴ eigenspace split is T = T(K_d) ⊕ T(K_e) ⊕ T(K_f) ⊕ T(K_g) ⊕ T(X_oct), with ranks 2+2+2+2+6.
  - The ranks are forced by H^{2,0} by character, since Ω has character efgd.
* `[COMPUTED]` Frobenius traces for all 45 primes p < 200, from equivariant Lefschetz with exact Λ_χ traces:
  - K_d: CM by ℚ(√−2), trace χ₋₄(p)·2(x²−2y²).
  - K_e = K_f = K_g: CM by ℚ(i), a_p(η(4τ)⁶).
  - X_oct: 3 × a_p(η(τ)²η(2τ)η(4τ)η(8τ)²), i.e. three copies of the ℚ(√−2) form. The characteristic polynomial
    (CM)³ is confirmed at p = 3, 5, 11.
  - Characters with |T| ≤ 2 are purely algebraic. rank Λ_χ table: {1:10, e,f,g:6, d:4, ef,eg,fg:4,
    ed,fd,gd:2, efg:4, efd,egd,fgd:2, efgd:4}.
* **Odd part of Br(S̃)/Br₁(S̃) is trivial.** The arithmetic certificate is `[PROVED & VERIFIED (LEAN)]`. The
  Galois-cohomological step is the explicit hypothesis `BrauerOddHyp`.
  - The values P_χ(p) at p ∈ {3, 5, 11, 13, 17} leave no odd ℓ.
  - Bug fixed in the script: the first version let the prime p exclude ℓ = p.
* **2-part: OPEN.** length A_Λ = 14 = rank T, so the form on T is divisible by 2. No explicit transcendental
  quaternion algebra was found, so Target 1.4 (local invariant at 2) was not reached.

### Target 2 (`12_quasietale_covers.py`; `notes/quasietale_covers.md`)
* `[COMPUTED]` Galois structure of C = Cl(S̄)[2] (dim 10).
  - τ fixes C, so every quasi-étale double cover is defined over ℚ(i).
  - dim C^σ = dim C^G = 8.
  - A := span of the ℚ-rational atom products = C^Γ (dim 5). It maps to 0 in Pic(Ū)[2] ≅ (ℤ/2)², and so
    does C^G.
  - Explicit ℚ-rational 16-node covers: w² = (f+c)(g+c), (f+c)(d+c), (g+c)(d+c), (d+e)(f+c), (e+a)(f+a).
    The atom divisors were checked to equal H in Pic(S̃).
* `[COMPUTED]` q(Ỹ).
  - 16-node covers: q = 0 (all 87).
  - 24-node covers: q = 0 for 448; the other 400 are undetermined (no Z ∈ |M+H| found).
  - 32-node covers: **q = 1 exactly for 24** and 1 ≤ q ≤ 2 for 3 (H − M is effective, χ(−M) = 0, F₁₀₀₉
    upper bound); 60 are undetermined.
  - The 48-node cover: **q ≥ 4**.
  - Dead end/bug: a first h⁰ routine based on cubics (Z ∈ |M+2H|) violates Riemann–Roch on 61 weight-24
    classes. It is discarded; only the j = 1 route (quadrics) is used.
* `[COMPUTED]` C_t meets only the 8 nodes over (0:0:1), each transversally on S̃.
  - The number r of branch nodes on C_t is distributed {0: 63, 4: 896, 8: 64}.
  - The three covers w² = (x+c)(y+c) are étale on C_t. g(Y_t) = 9, and Y_t/ℙ¹ is (ℤ/2)⁴ over ℚ(i).
  - The Prym splits into 4 elliptic curves. Via x = iu each is ℚ(i)-isomorphic to
    E_±: y² = (1−u)(1∓tu)(1−s²u²) **over ℚ**.
* `[COMPUTED]` **Face (161, 240, 289).**
  - The content lemma in ℤ[i] gives 128 twist triples.
  - For each δ, ellrank was run on E_±^{±δ}.
  - **45 triples are eliminated**: rank 0 over ℚ(i), and E(ℚ(i)) consists only of the 4 root points.
  - **83 survive**, with positive rank everywhere. **The face is NOT eliminated. Dead end for pure rank-0
    descent**; the surviving ranks over ℚ(i) are mostly 1–4.

### Next steps
1. Elliptic Chabauty (x ∈ ℚ ⊂ ℚ(i)) on the surviving classes whose rank over ℚ(i) is 1, plus local
   solvability of the twisted covers at 2, 3, 5, 7, 17 and 23. Together these could finish the face (161, 240, 289).
2. The 2-primary transcendental Brauer group. This needs the discriminant form of T, i.e. the gluing of
   Λ ⊕ T in the unimodular H².
3. Albanese of the 48-node cover (q ≥ 4): identify the abelian variety, probably built from the CM elliptic
   curves, and check whether its map gives a new descent.
4. Repair the cubic h⁰ routine (Z ∈ |M + 2H|) to settle q for all 1023 classes.

## Session 7 (2026-12-16): irregular quasi-étale covers (Y₄₈, q = 1, 2) and the 2-primary Brauer group

* **Lean this session (`lake build` OK, 18272 jobs, 0 warnings; `check_axioms.lean` has 81 entries, all
  standard axioms (propext, Classical.choice, Quot.sound); 0 sorry/admit/axiom):**
  - `Cuboid/IrregularCovers.lean` `[PROVED & VERIFIED (LEAN)]`
    - Y₄₈: `y48_factor_identities`, `y48_gamma` (h·γh = −(a³b²c)²).
    - Branch locus in the nodes: `node_of_e_b` … `node_of_g_d`, `eq_zero_of_sub_add`.
    - Twist primes: `even_padicValInt_of_mul_eq_sq`, `twist_prime_dvd`.
    - Pencils: `isotrivial_fibre` (the isotrivial equations of the ψ₁ pencil) and `pencil_double_fibres` (its
      six double fibres as factor · cofactor = square).
    - **`cuboid_iff_gaussian`**: a primitive cuboid exists ⇔ some t = x + iy ∈ ℚ(i) with x, y > 0, |t| < 1 has
      N(t), N(1+t²) and N(1−t²) all rational squares. Also `stereo_identities`, `gaussCond_of_cuboid`,
      `GaussCond.onSphere`.
  - `Cuboid/Brauer2.lean` `[PROVED & VERIFIED (LEAN)]`
    - CM trace identities.
    - 2-adic laws mod 8: `kd_three_mod_eight`, `ke_five_mod_eight`, `kd_one_mod_eight`, `ke_one_mod_eight`.
    - Certificates: `cert_p3`, `cert_p5`, `cert_p17`, `PT17_eq` (2³⁸·17⁷), `muT17_eq` (2¹¹·17²).
    - `brauer_2part_bound` (|B| ∣ 2³⁸, exp ∣ 2¹¹), conditional on the explicit hypothesis `Brauer2Hyp`.
    - `piece_bounds` (2², 2⁴, 2⁹).

### Target 1 (`13_irregular_covers.py`, ALL PASS (27 checks), ~20 s; `notes/irregular_covers.md`)
* `[COMPUTED]` **S ≃ (D × D)/(ℤ/2)³ over ℚ(i).**
  - D : y₁² = x, y₂² = 1 + x², y₃² = 1 − x² is the octahedral genus-5 curve.
  - The two rulings ψ₁ = (b−ic)/(d+a) and ψ₂ = (b−ic)/(d−a) of Q_d ≅ ℙ¹×ℙ¹ are isotrivial genus-5
    fibrations (degree 8, F² = 0) with 6 double fibres over {0, ∞, ±1, ±i}.
  - Checks: K² = 16, p_g = Σg_χ² = 7, q = 0; 192 points with stabiliser ℤ/2 give 48 nodes; e = 80; rank T =
    3·2 + 8 = 14.
  - This explains every CM factor of Session 6: ℚ(i) from E₁₇₂₈ and ℚ(√−2) from Jac(y² = x⁵ − x).
* `[COMPUTED]` **Y₄₈.**
  - Equation over ℚ: w² = (e−b)(e−d)(f−c)(f−d)(g−c)(g−d). The branch locus is exactly the 48 nodes (6 × 8).
  - **q(Ỹ₄₈) = 4 exactly**, since the quadrics through the 48 nodes are just I_S(2) (rank 24).
  - Y₄₈ is the pullback of H : y² = x⁵ − x along ψ₁ and ψ₂, with twist constant 2 ≡ i.
  - Alb ~ E₈₀₀₀⁴ geometrically (CM ℤ[√−2]) and has maximal Albanese dimension.
  - Jac(H) splits over ℚ(√2) but not over ℚ (the p = 11 L-polynomial is irreducible).
  - Odd twist primes divide gcd(a,b)gcd(a,c)gcd(b,c)gcd(e,d)gcd(f,d)gcd(g,d). They are unbounded.
* `[COMPUTED]` **The 27 irregular weight-32 classes.** They are the 4-subsets of the 6 double fibres of ψ₁, ψ₂,
  giving 15 + 15 − 3. These equal the MILP-effective set exactly.
  - **q = 2 (3 covers).** J is the complement of an antipodal pair. They are the ℚ-rational αβ, αγ, βγ, where
    α = (e−b)(e−d) etc. They also arise from the 6 ℚ-rational ruling pencils (a±e)/(f±d), (b±e)/(g±d), (c±f)/(g±d)
    (4 double fibres each). Albanese E₁₇₂₈ × E′. q = 2 is now exact.
  - **q = 1 (24 covers).** J is an "edge" subset. They induce exactly the 2 fibrations ψ₁, ψ₂, which form 1 orbit
    under the symmetries. Both are new (face pencils have F·H = 16).
  - E_J has **j = 128** (no CM) and N(cond) = 2⁹ or 2¹⁰. 8 of the 12 are base changes of twists of
    E₀ = y² = (x−1)(x²+1) (conductor 128, rank_ℚ 0, rank of the −1 twist 1). Analytic rank over ℚ(i) is 0 for
    6 untwisted models and 1 for 6.
* **Dead end for finiteness.** All irregular covers are branched at nodes, so the twists are unbounded (no
  Chevalley–Weil). The covers give a cuboid ↔ ℚ(i)-point on some ℚ-twist of D (Gaussian form), not a finite
  set of descents.

### Target 2 (`14_brauer_2part.py`, ALL PASS, ~5 s; `notes/brauer_2part.md`)
* `[COMPUTED]` A_Λ = (ℤ/8)⁴(ℤ/4)⁶(ℤ/2)⁴.
  - Invariants: |A^G| = 2¹⁴ ([8,4,4,4,2⁵]), |A^Γ| = 2⁸, |A^{G×Γ}| = 2⁷.
  - The deck group acts by integral isometries commuting with Galois.
* `[COMPUTED]` (modulo Λ = Pic, from Stoll–Testa): T ⊂ 2T^∨, so T/2T ≅ A_Λ[2] Galois-equivariantly. Hence
  **Br(S̃_ℚ̄)[2]^{G_ℚ} = Hom_G(A_Λ[2], 𝔽₂) ≅ (ℤ/2)¹⁰**, and B = (Br S̃_ℚ̄[2^∞])^{G_ℚ} has 2-rank exactly 10.
* `[COMPUTED]` 2-adic Frobenius law for p < 200:
  - p ≡ 3 (8): K_d v = 2, X_oct v = 9.
  - p ≡ 5 (8): K_e v = 4.
  - p ≡ 1 (8): v(K_d) ≥ 5, v(K_e) ≥ 6.
  - Inert primes give no information.
* Lattice-independent bounds:
  - per piece: K_d ≤ 2², K_e, K_f, K_g ≤ 2⁴, X_oct ≤ 2⁹;
  - **2¹⁰ ≤ |B| ≤ 2³⁸ (p = 17), exp B ∣ 2¹¹**.
* `[CONJECTURE]` In the maximal-order CM-module model, each ℚ(i)-piece contributes order 4 or 8.
* `[OPEN]` Whether any class of B lies in Br(S̃), which needs d₂ : B → H²(ℚ, Pic). No quaternion algebra was
  built and the 2-adic evaluation was not reached.

### Next steps
1. Use the product-quotient model.
   - Br(D × D) transcendental classes come from Hom(Jac D, Jac D). Make B explicit, compute d₂, and construct
     2-torsion quaternion algebras.
   - Jac D ~ E₁₇₂₈³ × E₈₀₀₀² geometrically.
2. Fixed-face descent via D_q: on a fixed face the twist q is bounded.
   - Combine with the Session 6 face (161, 240, 289): run elliptic Chabauty on E_q(ℚ(i)) with x = t.
3. Decide the 60 + 400 undetermined irregularities (weight-32 and weight-24 classes).
