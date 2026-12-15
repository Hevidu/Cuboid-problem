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
