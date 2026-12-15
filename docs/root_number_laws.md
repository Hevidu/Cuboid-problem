# Root-number laws (L1) and (L2') for the five elliptic quotients of a fixed face

Session 5, Target 1. Each step below is checked by `scripts/09_rootno_proof.py`. Its output is in `scripts/output/09_rootno_proof.txt` (21 checks, ALL PASS).

**Status.** `[PROVED (pen-and-paper, every algebraic step script-verified)]`. This is *not* a Lean proof: Mathlib has no root numbers. The proof uses two standard facts from the theory of local root numbers, quoted in §0. Everything else is elementary algebra and congruences. Each such step is verified symbolically, or exhaustively over residue classes, by the script.

## Setup

Let (A, B, E) be a primitive Pythagorean triple:
- A = m² − n² is the odd leg, B = 2mn the even leg, E = m² + n²;
- gcd(m, n) = 1 and m ≢ n (mod 2);
- v := v₂(B) ≥ 2.

The five quotient curves (all with full rational 2-torsion) are:

| name | model | roots |
|---|---|---|
| cfg | x(x+A²)(x+B²) | 0, −A², −B² |
| cAd | x(x+A²)(x+E²) | 0, −A², −E² |
| cBd | x(x+B²)(x+E²) | 0, −B², −E² |
| fgd | (x+A²)(x+B²)(x+E²) | −A², −B², −E² |
| all | (x+B²E²)(x+A²E²)(x+A²B²) | −B²E², −A²E², −A²B² |

In `07_rootno_parity.py` the legs are ordered by size (P < Q), so cfd and cgd are cAd and cBd in some order. Both laws below are symmetric in cAd ↔ cBd, so the ordering does not matter.

**Theorem.** Write χ = χ₋₄ for the nontrivial character mod 4, and (2/A) for the Kronecker symbol.

- **(L1)** ε(cAd) ε(cBd) ε(all) = (2/A) · ∏_{ℓ odd, ℓ | ABE(B²−A²)} (−χ(ℓ)).
- **(L2')** ε(cfg) ε(fgd) = (2/A) · ∏_{ℓ odd, ℓ | AB(B²−A²)} χ(ℓ).

Here (2/A) = −1 iff v = 2. By the parity conjecture, the left-hand sides are (−1) raised to the sum of the ranks.

## 0. Quoted facts on local root numbers

- **(R1)** At every prime: w_∞ = −1. Good reduction gives w = +1. Split multiplicative reduction gives w = −1, and non-split multiplicative gives w = +1.
- **(R2)** (Rohrlich 1993, Thm. 2 and Prop. 3; see also Dokchitser–Dokchitser, *Root numbers of elliptic curves in residue characteristic 2*, §3.) Let E/ℚ_p have good or multiplicative reduction and let ψ be a *ramified* quadratic character. Then w(E ⊗ ψ) = ψ(−1).

We also use the standard fact that w = ∏_v w_v. The global root number of each twist is computed by PARI only as an independent cross-check.

## 1. Odd primes

**1a. Which roots collide.** The pairwise differences of the roots are, up to sign:
- cfg: A², B², B²−A²;
- cAd: A², E², B²;
- cBd: B², E², A²;
- fgd: B²−A², B², A² (shifted);
- all: E²(B²−A²), B²(E²−A²) = B⁴, A²(E²−B²) = A⁴ (each up to unit multiples of these).

The four numbers A, B, E, B²−A² are pairwise coprime away from 2:
- A, B, E are pairwise coprime because the triple is primitive;
- B²−A² ≡ 2B² (mod E) and B²−A² ≡ B² (mod A), etc.

So for each odd ℓ dividing the discriminant, **exactly two** roots coincide mod ℓ. Then c₄ is an ℓ-unit and the reduction is multiplicative (I_n). The script also asserts "exactly one colliding pair" on all 16 475 (curve, ℓ) cases.

**1b. Split or non-split.** Reduce y² = (x − r₀)²(x − s). The node at r₀ has tangents y = ±√(r₀ − s)(x − r₀). It is split iff r₀ − s is a square mod ℓ, so w_ℓ = −(r₀ − s / ℓ). The script checks this on every bad odd prime of every curve for the 477 faces with E ≤ 3000 (16 475 cases, 0 mismatches).

The values of r₀ − s mod ℓ are:

| ℓ divides | cfg | cAd | cBd | fgd | all |
|---|---|---|---|---|---|
| A | B² | E² | −B² | −B² | B²E² |
| B | A² | −A² | E² | −A² | A²E² |
| E | — | A² | B² | — | A²B² |
| B²−A² | −A² | — | — | B² | −B⁴ |

A square gives w_ℓ = −1, and minus a square gives w_ℓ = −χ(ℓ). Every ℓ | E is ≡ 1 (mod 4), since E is a sum of two coprime squares, so on those primes χ(ℓ) = 1.

**1c. Products.**
- For cAd·cBd·all, the local product at ℓ is:
  - ℓ | A: (−1)(−χ)(−1) = −χ(ℓ);
  - ℓ | B: (−χ)(−1)(−1) = −χ(ℓ);
  - ℓ | E: (−1)³ = −1 = −χ(ℓ);
  - ℓ | B²−A²: (+1)(+1)(−χ) = −χ(ℓ).
- For cfg·fgd, the local product at ℓ is:
  - ℓ | A: (−1)(−χ) = χ(ℓ);
  - ℓ | B: (−1)(−χ) = χ(ℓ);
  - ℓ | B²−A²: (−χ)(−1) = χ(ℓ).

## 2. The prime 2

**2a. Congruences** (exhaustive mod 64):
- v = 2 ⇒ A² ≡ E² ≡ 9 (mod 16) and A ≡ ±3 (mod 8);
- v ≥ 3 ⇒ A² ≡ E² ≡ 1 (mod 16) and A ≡ ±1 (mod 8).

So (2/A) = −1 ⇔ v = 2.

**2b. Frey models.** Let y² = x(x − a)(x + b) with a ≡ −1 (mod 4) and 16 | b. The substitution x = 4X, y = 8Y + 4X gives the integral model

  Y² + XY = X³ + ((b − a − 1)/4) X² − (ab/16) X, with Δ = a²b²(a+b)²/2⁸ and c₄ = a² + ab + b² (odd).

So the reduction at 2 is semistable:
- good if v₂(Δ) = 0;
- otherwise multiplicative I_{v₂(Δ)}, with node at (0,0).

Mod 2 the model is Y² + XY = X³ + a₂X² + a₄X. When a₄ is even the node is at (0,0) with tangent cone Y² + XY + a₂X² ≡ 0. It is split iff that quadratic factors over 𝔽₂, i.e. iff a₂ is even.

Three of the curves are Frey curves after a translation:

| curve | translation | (a, b) | a + b | v₂(Δ_min) |
|---|---|---|---|---|
| cfg | none | (−A², B²) | B² − A² | 4v − 8 |
| cBd | none | (−E², B²) | −A² | 4v − 8 |
| all | x ↦ x − B²E² | (E²(B²−A²), −B⁴) | −A⁴ | 8v − 8 |

For all five Frey models a ≡ −1 (mod 8) and 16 | b; the script checks this exhaustively on all faces with m < 200.

The resulting reduction at 2:
- **cfg, cBd.**
  - v = 2: good reduction, w₂ = +1.
  - v ≥ 3: I_{4v−8}. Here a₂ = (B² + A² − 1)/4, resp. (B² + E² − 1)/4, which is even because A² ≡ E² ≡ 1 (mod 16), and a₄ is even. So the reduction is split and w₂ = −1.
- **all.** I_{8v−8} for every v ≥ 2. The script verifies that a₂ and a₄ are even in every case, so the reduction is split and w₂ = −1.

**2c. Twists.**
- **cAd.** It is the (−1)-twist of the Frey curve x(x + A²)(x − B²), with (a, b) = (−A², −B²). That curve is cBd translated by B². So cAd ≅ cBd ⊗ χ.
- **fgd.** Translating by A² and then twisting by −1 gives the roots 0, B²−A², B², which are the roots of cfg translated by B². So fgd ≅ cfg ⊗ χ.

cfg and cBd are semistable at 2 by 2b, and χ = χ₋₄ is ramified at 2. So (R2) gives w₂(cAd) = w₂(fgd) = χ(−1) = −1. The reduction type is additive I*_{4v−8} with f₂ = 4 = 2·a(χ).

**2d. Comparison with Tate's algorithm.** PARI's `elllocalred` was run at 2 on 654 representatives covering every class (m, n) mod 16, and v = 2, …, 9. The predicted (Kodaira type, f₂, w₂) matched in every case:

| curve | v = 2 | v ≥ 3 |
|---|---|---|
| cfg | I₀, f=0, w=+1 | I_{4v−8}, f=1, w=−1 |
| cBd | I₀, f=0, w=+1 | I_{4v−8}, f=1, w=−1 |
| cAd | I*₄, f=4, w=−1 | I*_{4v−8}, f=4, w=−1 |
| fgd | I*₄, f=4, w=−1 | I*_{4v−8}, f=4, w=−1 |
| all | I₈, f=1, w=−1 | I_{8v−8}, f=1, w=−1 |

So w₂(cBd) = w₂(cfg) = −(2/A), w₂(cAd) = w₂(fgd) = −1 and w₂(all) = −1. Hence:
- w₂(cAd) w₂(cBd) w₂(all) = −(2/A);
- w₂(cfg) w₂(fgd) = (2/A).

## 3. Assembly

- **(L1):** ε = w_∞³ · w₂-part · odd part = (−1)³ · (−(2/A)) · ∏(−χ(ℓ)) = (2/A) ∏(−χ(ℓ)).
- **(L2'):** ε = (−1)² · (2/A) · ∏ χ(ℓ). ∎

Both laws were also checked against PARI's `ellrootno` on all 477 faces with E ≤ 3000, with 477/477 agreement each.

## 4. Can a congruence class force the parities?

No. Every root number ε(·) contains a product of local factors at the odd primes dividing A, B, E or B²−A². These are not determined by any congruence condition on (m, n). For example, χ(ℓ) for ℓ | A depends on how A factors.

Empirically, consider the classes (m, n) mod 16 and mod 32 that contain at least 3 faces with E ≤ 3000. None of them has a constant 5-tuple (ε(cfg), ε(cAd), ε(cBd), ε(fgd), ε(all)): **0 forced classes**.

Only the 2-adic factors are congruence-determined, and they are the content of §2. The laws therefore do not give a congruence family on which all five quotients have even rank, which is what a rank-0 or Chabauty attack would need. `[COMPUTED / EMPIRICAL (PYTHON)]` for the class count; the "no" is structural.
