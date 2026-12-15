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
