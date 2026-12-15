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
* Not yet done: the integer ↔ rational-sphere equivalence of Target 1. Only the direction
  "cuboid ⇒ point of S(ℚ)" (`PerfectCuboid.onS`) is formalised.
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
