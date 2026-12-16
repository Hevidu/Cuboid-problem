# Transcendental lattice of S̃ and the odd transcendental Brauer group (Session 6)

Script: `scripts/11_transcendental_brauer.py` (ALL PASS; output in `scripts/output/11_transcendental_brauer.txt`).
Lean: `lean/Cuboid/Covers.lean`, sections 1, 2 and 5.

## Invariants  `[PROVED & VERIFIED (LEAN)]` numerics, `[COMPUTED]` geometry
- Koszul complex of four quadrics in ℙ⁶: χ(O_S) = Σ_j (−1)^j C(4,j) χ(O_ℙ⁶(−2j)) = 1 + 7 = **8** (`Covers.chi_OS`).
- K_{S̃} = π*O(1), so K² = 16. Noether gives c₂ = 80. With q = 0 this gives b₂ = 78 and p_g = 7, so h^{1,1} = 64 = ρ (Session 5) and **rank T = 14**. Signature (16 − 160)/3 = −48.
- The Jacobian of (F₁..F₄) with respect to (e,f,g,d) has determinant 16efgd, so Ω = da∧db/(16efgd) has deck character χ_efgd.
  - H^{2,0} by character: the linear forms a, b, c go to efgd (3 forms); e goes to fgd, f to egd, g to efd, d to efg (1 form each).
  - Since rank T_χ ≥ 2h^{2,0}_χ and the total is 14, the transcendental ranks are exactly:

| piece | character | double plane | rank T | CM field | Frobenius trace |
|---|---|---|---|---|---|
| K_d | efg | w² = q_e q_f q_g | 2 | ℚ(√−2) | χ₋₄(p)·2(x²−2y²), p = x²+2y² |
| K_e, K_f, K_g | fgd, egd, efd | w² = q_f q_g q_d etc. | 2 each | ℚ(i) | 2(x²−y²), p = x²+y², x odd = a_p(η(4τ)⁶) |
| X_oct | efgd | w² = q_e q_f q_g q_d | 6 | ℚ(√−2) | 3·a_p(η(τ)²η(2τ)η(4τ)η(8τ)²) |

- All other characters are purely algebraic. Their transcendental trace is 0 for all 45 primes 3 ≤ p < 200.
- The equivariant Lefschetz formula uses character orthogonality for (ℤ/2)⁴ (`Covers.deck_orthogonality`): S_q(T) = Σ_{ℙ²(𝔽_q)} χ(∏_{x∈T} q_x), plus the node term and the permutation trace of Frobenius on Λ_χ.

## Characteristic polynomials (counts over 𝔽_{p^k})  `[COMPUTED]`
- **Rank-2 pieces.** The polynomial is x² − t_p x + χ_K(p)p², confirmed from s₁ and s₂ for p ∈ {3, 5, 7, 11, 13, 17}.
- **X_oct.** The polynomial is (CM piece)³, confirmed from s₁..s₄ at p = 3 and s₁..s₃ at p = 5 and 11. At p = 5 and 11 the sign ε of the functional equation is not decided, so the Brauer bound uses the product over both candidates.

## Odd part of Br(S̃)/Br₁(S̃) = (T'(1) ⊗ ℚ/ℤ)^{G_ℚ}
**Result.** The odd part is trivial. The arithmetic certificate is `[PROVED & VERIFIED (LEAN)]`; the step from it to Br is an explicit hypothesis.
- An invariant element of odd order ℓ forces an eigenvalue p of Frobenius on T_χ mod ℓ, i.e. ℓ | P_χ(p), at every good p ≠ ℓ. The deck decomposition is integral away from 2.
- Certificates (`Covers.Pval_factorizations`, `Covers.odd_brauer_certificate`):

| piece | P_χ(p) values | odd ℓ excluded |
|---|---|---|
| K_d | P(3) = 2²·3, P(17) = 2⁵·17 | ℓ ≠ 3 by p = 3; ℓ = 3 by p = 17 |
| K_e | P(5) = 2⁴·5, P(13) = 2⁴·13 | ℓ ≠ 5 by p = 5; ℓ = 5 by p = 13 |
| X_oct | P(3) = 2⁹·3³; product of both candidates at 11 = −2¹¹·7·11⁶·461 | ℓ ≠ 3 by p = 3; ℓ = 3 by p = 11 |

- The Galois-cohomological step from these values to Br is the explicit `Prop` hypothesis `Covers.BrauerOddHyp`. `Covers.brauer_odd_trivial` derives the conclusion from it.
- *Correction:* the first version of the script removed the p-part of P(p) and then let p exclude ℓ = p. Tests at p are valid only for ℓ ≠ p. The repaired script adds p = 17 for K_d and the ε-ambiguous p = 11 for X_oct, which together cover ℓ = 3.

## 2-part  [OPEN]
- Nikulin: the length of A_Λ = (ℤ/8)⁴(ℤ/4)⁶(ℤ/2)⁴ is 14 = rank T. This is compatible with Λ being primitive in the unimodular H²(S̃, ℤ), and then the form on T is divisible by 2.
- The 2-primary invariants (T^∨/T)^{G} were not determined.
- No explicit transcendental quaternion algebra was constructed, so Target 1.4 (the 2-adic evaluation) was not reached.
