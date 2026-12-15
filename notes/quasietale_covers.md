# Quasi-étale double covers of S and Prym descent on the face (161, 240, 289) (Session 6)

Script: `scripts/12_quasietale_covers.py` (output in `scripts/output/12_quasietale_covers.txt`; twist data in
`scripts/output/12_face_161_240_289.json`). Lean: `lean/Cuboid/Nodes.lean`, and `lean/Cuboid/Covers.lean` sections 3, 4 and 4b.

## The code C = Cl(S̄)[2]  `[COMPUTED]`
- **Basics.** dim C = 10. Weight distribution {16: 87, 24: 848, 32: 87, 48: 1}.
- **Field of definition.** τ (√2 ↦ −√2) fixes C pointwise, so **every quasi-étale double cover is defined over ℚ(i)**. Moreover dim C^σ = dim C^G = 8; there are 39 G-fixed 16-node classes.
- **Explicit equations.** 79 hyperplane "atoms" (e.g. e+a, f+c, d+e, a+ib, e+√2a) have divisor = (curves) + (E_x). Each was checked to be the class H in Pic(S̃).
  - Atom products with even curve part span a 5-dim subspace A of C. Then **A = C^Γ** (deck-invariant classes), spanned by ℚ-rational atoms.
  - A maps to 0 in Pic(Ū)[2]; these are unit Kummer covers on U. C^G also maps to 0.
  - C surjects onto Pic(Ū)[2] ≅ (ℤ/2)²; none of its 3 nonzero classes has a G-fixed lift.
- **Examples:** w² = (f+c)(g+c), (f+c)(d+c), (g+c)(d+c), (d+e)(f+c) and (e+a)(f+a) are ℚ-rational 16-node covers.
- **Identities.** `[PROVED & VERIFIED (LEAN)]` `Covers.sq_e_add_a_add_ib`, `Covers.sq_d_add_e_add_ic`, `Covers.lift_e_flip`, `Covers.lift_d_flip`, `Covers.flip_lifts_anticommute`.
  - (e+a+ib)² = 2(e+a)(a+ib) and (d+e+ic)² = 2(d+e)(e+ic).
  - On w² = d+e the lifts of the e- and d-flips anticommute, so that Galois closure over ℙ² is non-abelian.
- **Nodes.** `[PROVED & VERIFIED (LEAN)]` Every singular point of S has abc = 0 (`Nodes.singular_abc_eq_zero`), and the two node families are singular (`Nodes.node_typeI_singular`, `Nodes.node_typeII_singular`).

## Irregularity q(Ỹ) = h⁰(H − M) − (8 − w/4)  `[COMPUTED]`
- **Lower bounds.** These come from Riemann–Roch (h² = h⁰(M) = 0) and from explicit effective representatives of H − M found by MILP and checked in Pic.
  - **The 48-node cover has q ≥ 4**, since χ(−M) = −4.
  - **27 of the 87 thirty-two-node covers have q ≥ 1**: H − M is effective and χ = 0.
- **Upper bounds.** These are F₁₀₀₉ interpolation bounds for h⁰(2H − Z), Z ∈ |M + H|, available when such a Z is found by MILP. Final table (weight: result):
  - 16: **q = 0** (all 87).
  - 24: q = 0 (448); undetermined (400).
  - 32: **q = 1** (24); 1 ≤ q ≤ 2 (3); undetermined (60).
  - 48: q ≥ 4.
  - A first attempt with Z ∈ |M + 2H| (cubics) gave values *below* the Riemann–Roch bound for 61 weight-24 classes. That route is buggy and is not used.

## Restriction to the fixed-face curve C_t  `[COMPUTED]`
- **Which nodes meet C_t.** C_t (b = ta, e = sa) passes through the 8 nodes over (0:0:1) on a smooth branch, so C̃_t·E_x = 1. It meets no other node.
  - For a class v, Y_t → C̃_t is branched at r = |v ∩ N₈| points, so g(Y_t) = 9 + r/2.
  - Distribution of r over C: {0: 63, 4: 896, 8: 64}. Over A: {0: 15, 8: 16}.
- **The ℚ-rational étale covers.** w² = (f+c)(g+c) (and the fd and gd analogues) restrict to étale double covers of C_t of genus 9.
  - The f-flip lifts to w ↦ ix(1+g)/w, and the g-flip lifts similarly. The lifts commute, so Y_t → ℙ¹ is (ℤ/2)⁴-Galois over ℚ(i).
  - ℚ(i)(Y_t) = ℚ(i)(x)(√(1+x²), √(1+t²x²), √(1+s²x²), √((1+ix)(1+itx))).
  - The identity behind this is `[PROVED & VERIFIED (LEAN)]` (`Covers.Yt_lift_f`, `Covers.Yt_kummer_half`); the full Kummer statement is `[COMPUTED]`.
- **Prym splitting.** Prym(Y_t/C_t) ~ ∏_{ε,ε'} {y² = (1+εix)(1+ε'itx)(1+s²x²)}, four elliptic curves over ℚ(i).
  - The substitution x = iu (`Covers.prym_factor_over_Q`) makes each one ℚ(i)-isomorphic to E_±: y² = (1−u)(1∓tu)(1−s²u²), **defined over ℚ**.
  - Hence rank E^δ(ℚ(i)) = rank E^δ(ℚ) + rank E^{−δ}(ℚ) for δ ∈ ℚ*.

## Descent on (a, b, e) = (161, 240, 289)  `[COMPUTED]`
- **Twist classes.** Write a = 161k, b = 240k, gcd(c,k) = 1 and x = a/c.
  - c + iαa has square norm. In ℤ[i], a primitive element of square norm is a unit times a square, so c + iαa = unit · content · square.
  - Hence δ_XY ≡ n_X n_Y 2^{ε_X+ε_Y}, with contents n_f | 161, n_g | 240 and n_d | 289, in ℚ*/⟨−1, ℚ*²⟩.
  - This gives **128 twist triples** (δ_fg, δ_fd, δ_gd).
- **Twists scanned.** 2 signs × (32 + 16 + 16) twists, each checked with `ellrank` over ℚ for both ±δ.
- **Eliminated.** A twist triple is eliminated when some Prym factor E_±^δ has rank 0 over ℚ(i) and E(ℚ(i))_tors consists only of the 4 root points (real u, so x = iu ∉ ℚ).
  - This happens for **45 of the 128 triples**: δ_fg ∈ {15, 21, 23, 46, 115}, δ_fd = 782, δ_gd ∈ {3, 6, 255}.
- **Survivors.** **83 triples survive**, including (1,1,1), the class of the degenerate points a = 0. For each survivor, every Prym factor of all three covers has positive rank over ℚ(i).
- **Verdict.** Face (161, 240, 289) is **not** eliminated. These 16-node covers reduce, for each twist, to elliptic curves over ℚ(i) with x restricted to ℚ.
- **Possible next step.** The surviving classes have rank 1 over ℚ(i) = [ℚ(i):ℚ] − 1. That is exactly the setting for elliptic Chabauty with x ∈ ℚ. Local solvability of the twisted covers at 2, 3, 5, 7, 17 and 23 was also not imposed and may cut the 83 classes down further.
