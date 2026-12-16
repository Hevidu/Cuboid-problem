module

public import Cuboid.Covers

/-!
# Session 7, Target 2: the 2-primary part of `Br(S̃)/Br₁(S̃)`

Computations: `scripts/14_brauer_2part.py`.

`B := (Br(S̃_ℚ̄)[2^∞])^{G_ℚ}` contains `Br(S̃)/Br₁(S̃)[2^∞]`.  For a Frobenius `F_p` at a good odd prime `p`
and any Frobenius-stable `ℤ₂`-lattice `L` in `T ⊗ ℚ₂`, the kernel of `1 - F_p` on `L ⊗ ℚ₂/ℤ₂` has order
`|det(1 - F_p | T(1))|₂⁻¹`.  On a rank-2 CM piece with trace `t`, that determinant is
`P2 t p / p² = (2p - t)/p`.

1. `kd_identities`, `ke_identity`, `P2_eq`: the trace identities
   `2p ± 2(x² - 2y²) ∈ {4x², 8y²}` and `2p - 2(x² - y²) = 4y²`.
2. `kd_three_mod_eight`, `ke_five_mod_eight`, `kd_one_mod_eight`, `ke_one_mod_eight`: the 2-adic laws
   * `p ≡ 3 (8)`: `v₂(K_d) = 2` and `v₂(X_oct copy) = 3`;
   * `p ≡ 5 (8)`: `v₂(K_e) = 4`;
   * `p ≡ 1 (8)`: `v₂(K_d) ≥ 5` and `v₂(K_e) ≥ 6`.
3. `cert_p3`, `cert_p5`, `cert_p17`: the per-piece split-prime certificates (powers of 2 times powers of `p`).
4. `brauer_2part_bound`: under the explicit Galois-cohomological hypothesis `Brauer2Hyp`, `|B| ∣ 2³⁸` and
   `exp(B) ∣ 2¹¹` (prime `p = 17`, where every piece splits).  The per-piece bounds `piece_bounds` are
   `K_d ≤ 2²`, `K_e ≤ 2⁴` and `X_oct ≤ 2⁹`.
   The 2-rank of `B` is exactly 10 (`Br(S̃_ℚ̄)[2]^{G_ℚ} = Hom_G(A_Λ[2], 𝔽₂)`).  This is computed in the script.
-/

@[expose] public section

namespace Cuboid

namespace Brauer2

open Covers

/-! ## 1. CM trace identities -/

/-- `ℚ(√-2)` pieces: `p = x² + 2y²` and trace `±2(x² - 2y²)`. -/
theorem kd_identities (x y : ℤ) :
    2 * (x ^ 2 + 2 * y ^ 2) + 2 * (x ^ 2 - 2 * y ^ 2) = 4 * x ^ 2 ∧
      2 * (x ^ 2 + 2 * y ^ 2) - 2 * (x ^ 2 - 2 * y ^ 2) = 8 * y ^ 2 :=
  ⟨by ring, by ring⟩

/-- `ℚ(i)` pieces: `p = x² + y²` and trace `2(x² - y²)`. -/
theorem ke_identity (x y : ℤ) : 2 * (x ^ 2 + y ^ 2) - 2 * (x ^ 2 - y ^ 2) = 4 * y ^ 2 := by ring

theorem P2_eq (t p : ℤ) : P2 t p = p * (2 * p - t) := by unfold P2; ring

/-! ## 2. The 2-adic laws -/

private theorem modEq8 (x y : ℤ) (k : ℤ) :
    (x ^ 2 + k * y ^ 2) % 8 = ((x % 8) ^ 2 + k * (y % 8) ^ 2) % 8 :=
  (((Int.mod_modEq x 8).pow 2).add (((Int.mod_modEq y 8).pow 2).mul_left k)).symm

private theorem mul_sq_mod (c n m y : ℤ) (hm : c * n = m) :
    (c * y ^ 2) % m = (c * (y % n) ^ 2) % m := by
  subst hm
  exact (((Int.mod_modEq y n).pow 2).mul_left' (c := c)).symm

/-- `p = x² + 2y² ≡ 3 (mod 8)`: `x, y` odd.  So `2p + 2(x² - 2y²) = 4x²` has `v₂ = 2` (the `K_d` piece), and
`2p - 2(x² - 2y²) = 8y²` has `v₂ = 3` (each copy in `X_oct`). -/
theorem kd_three_mod_eight {x y : ℤ} (h : (x ^ 2 + 2 * y ^ 2) % 8 = 3) :
    (4 * x ^ 2) % 8 = 4 ∧ (8 * y ^ 2) % 16 = 8 := by
  rw [modEq8 x y 2] at h
  rw [mul_sq_mod 4 2 8 x (by norm_num), mul_sq_mod 8 2 16 y (by norm_num)]
  have hx2 : x % 2 = x % 8 % 2 := (Int.emod_emod_of_dvd x (by norm_num)).symm
  have hy2 : y % 2 = y % 8 % 2 := (Int.emod_emod_of_dvd y (by norm_num)).symm
  rw [hx2, hy2]
  have hx0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
  have hx1 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
  have hy0 : 0 ≤ y % 8 := Int.emod_nonneg y (by norm_num)
  have hy1 : y % 8 < 8 := Int.emod_lt_of_pos y (by norm_num)
  generalize x % 8 = r at *
  generalize y % 8 = s at *
  interval_cases r <;> interval_cases s <;> (revert h; norm_num)

/-- `p = x² + y² ≡ 5 (mod 8)` with `x` odd: `y ≡ 2 (mod 4)`, so `2p - 2(x² - y²) = 4y² ≡ 16 (mod 32)`
(`v₂ = 4`, the `K_e` piece). -/
theorem ke_five_mod_eight {x y : ℤ} (hx : x % 2 = 1) (h : (x ^ 2 + 1 * y ^ 2) % 8 = 5) :
    (4 * y ^ 2) % 32 = 16 := by
  rw [modEq8 x y 1] at h
  rw [mul_sq_mod 4 8 32 y (by norm_num)]
  have hx2 : x % 2 = x % 8 % 2 := (Int.emod_emod_of_dvd x (by norm_num)).symm
  rw [hx2] at hx
  have hx0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
  have hx1 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
  have hy0 : 0 ≤ y % 8 := Int.emod_nonneg y (by norm_num)
  have hy1 : y % 8 < 8 := Int.emod_lt_of_pos y (by norm_num)
  generalize x % 8 = r at *
  generalize y % 8 = s at *
  interval_cases r <;> interval_cases s <;> (revert h hx; norm_num)

/-- `p = x² + 2y² ≡ 1 (mod 8)`: `y` even, so `8y² ≡ 0 (mod 32)` (`v₂ ≥ 5` for `K_d` and each `X_oct` copy). -/
theorem kd_one_mod_eight {x y : ℤ} (h : (x ^ 2 + 2 * y ^ 2) % 8 = 1) : (8 * y ^ 2) % 32 = 0 := by
  rw [modEq8 x y 2] at h
  rw [mul_sq_mod 8 4 32 y (by norm_num)]
  have hy4 : y % 4 = y % 8 % 4 := (Int.emod_emod_of_dvd y (by norm_num)).symm
  rw [hy4]
  have hx0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
  have hx1 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
  have hy0 : 0 ≤ y % 8 := Int.emod_nonneg y (by norm_num)
  have hy1 : y % 8 < 8 := Int.emod_lt_of_pos y (by norm_num)
  generalize x % 8 = r at *
  generalize y % 8 = s at *
  interval_cases r <;> interval_cases s <;> (revert h; norm_num)

/-- `p = x² + y² ≡ 1 (mod 8)` with `x` odd: `4 ∣ y`, so `4y² ≡ 0 (mod 64)` (`v₂ ≥ 6` for `K_e`). -/
theorem ke_one_mod_eight {x y : ℤ} (hx : x % 2 = 1) (h : (x ^ 2 + 1 * y ^ 2) % 8 = 1) :
    (4 * y ^ 2) % 64 = 0 := by
  rw [modEq8 x y 1] at h
  rw [mul_sq_mod 4 16 64 y (by norm_num)]
  have hx2 : x % 2 = x % 8 % 2 := (Int.emod_emod_of_dvd x (by norm_num)).symm
  rw [hx2] at hx
  have hy16 : (y % 16) % 8 = y % 8 := Int.emod_emod_of_dvd y (by norm_num)
  have hx0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
  have hx1 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
  have hy0 : 0 ≤ y % 16 := Int.emod_nonneg y (by norm_num)
  have hy1 : y % 16 < 16 := Int.emod_lt_of_pos y (by norm_num)
  rw [← hy16] at h
  generalize x % 8 = r at *
  generalize y % 16 = s at *
  interval_cases r <;> interval_cases s <;> (revert h hx; norm_num)

/-! ## 3. Split-prime certificates -/

/-- `p = 3 = 1² + 2·1²`: `K_d` has trace `2` and `X_oct` trace `-2` per copy. -/
theorem cert_p3 : P2 2 3 = 2 ^ 2 * 3 ∧ P2 (-2) 3 ^ 3 = 2 ^ 9 * 3 ^ 3 := by norm_num [P2]

/-- `p = 5 = 1² + 2²`: `K_e` (and `K_f`, `K_g`) has trace `-6`. -/
theorem cert_p5 : P2 (-6) 5 = 2 ^ 4 * 5 := by norm_num [P2]

/-- `p = 17 = 3² + 2·2² = 1² + 4²` splits in `ℚ(i)` and `ℚ(√-2)`.  `K_d` and the three `X_oct` copies have
trace `2`, and `K_e`, `K_f`, `K_g` have trace `-30`. -/
theorem cert_p17 : P2 2 17 = 2 ^ 5 * 17 ∧ P2 (-30) 17 = 2 ^ 6 * 17 := by norm_num [P2]

/-- `P_T(17) = det(17 - F_17 | T)`: four `ℚ(√-2)`-type factors and three `ℚ(i)`-type factors. -/
def PT17 : ℤ := P2 2 17 ^ 4 * P2 (-30) 17 ^ 3

/-- The value of the minimal polynomial: the distinct factors once each. -/
def muT17 : ℤ := P2 2 17 * P2 (-30) 17

theorem PT17_eq : PT17 = 2 ^ 38 * 17 ^ 7 := by norm_num [PT17, P2]

theorem muT17_eq : muT17 = 2 ^ 11 * 17 ^ 2 := by norm_num [muT17, P2]

/-! ## 4. Conditional bound -/

/-- A power of `2` dividing `2^a · m` with `m` odd divides `2^a`. -/
theorem two_pow_dvd_of_dvd_mul_odd {k a : ℕ} {m : ℤ} (hm : Odd m) (h : (2 : ℤ) ^ k ∣ 2 ^ a * m) :
    2 ^ k ∣ 2 ^ a := by
  have hc : IsCoprime ((2 : ℤ) ^ k) m := by
    apply IsCoprime.pow_left
    obtain ⟨j, rfl⟩ := hm
    exact ⟨-j, 1, by ring⟩
  have := hc.dvd_of_dvd_mul_right h
  exact_mod_cast this

/-- Explicit hypothesis carrying the Galois-cohomological step (not in Mathlib).
`ordB` and `expB` are the order and the exponent of `B = (Br(S̃_ℚ̄)[2^∞])^{G_ℚ}`.  For the good prime
`p = 17`, the invariants are killed by `det(1 - F_17)` (order) and by `μ(1)` for the minimal polynomial `μ`
(exponent; Frobenius acts semisimply on the CM pieces).  Up to the `17`-adic unit `17^k`, these are
`PT17` and `muT17`. -/
structure Brauer2Hyp (ordB expB : ℕ) : Prop where
  ord_pow : ∃ k, ordB = 2 ^ k
  exp_pow : ∃ k, expB = 2 ^ k
  ord_dvd : (ordB : ℤ) ∣ PT17
  exp_dvd : (expB : ℤ) ∣ muT17

/-- **2-primary bound.**  Under `Brauer2Hyp`, `|B| ∣ 2³⁸` and `exp(B) ∣ 2¹¹`.  So
`Br(S̃)/Br₁(S̃)[2^∞]`, a subgroup of `B`, has order at most `2³⁸` and exponent at most `2¹¹`. -/
theorem brauer_2part_bound {ordB expB : ℕ} (H : Brauer2Hyp ordB expB) :
    ordB ∣ 2 ^ 38 ∧ expB ∣ 2 ^ 11 := by
  obtain ⟨k, hk⟩ := H.ord_pow
  obtain ⟨l, hl⟩ := H.exp_pow
  have h1 := H.ord_dvd
  have h2 := H.exp_dvd
  rw [PT17_eq, hk] at h1
  rw [muT17_eq, hl] at h2
  push_cast at h1 h2
  refine ⟨hk ▸ two_pow_dvd_of_dvd_mul_odd (m := 17 ^ 7) (by decide) h1,
    hl ▸ two_pow_dvd_of_dvd_mul_odd (m := 17 ^ 2) (by decide) h2⟩

/-- Per-piece version.  For a single CM piece, the invariants of any Frobenius-stable lattice have order
dividing the 2-part of `P_χ(p)` for any split good `p`.  This gives `K_d ≤ 2²` (`p = 3`), `K_e ≤ 2⁴`
(`p = 5`) and `X_oct ≤ 2⁹` (`p = 3`). -/
theorem piece_bounds {od oe oo : ℕ} (hd : ∃ k, od = 2 ^ k) (he : ∃ k, oe = 2 ^ k) (ho : ∃ k, oo = 2 ^ k)
    (hd' : (od : ℤ) ∣ P2 2 3) (he' : (oe : ℤ) ∣ P2 (-6) 5) (ho' : (oo : ℤ) ∣ P2 (-2) 3 ^ 3) :
    od ∣ 2 ^ 2 ∧ oe ∣ 2 ^ 4 ∧ oo ∣ 2 ^ 9 := by
  obtain ⟨k1, rfl⟩ := hd
  obtain ⟨k2, rfl⟩ := he
  obtain ⟨k3, rfl⟩ := ho
  rw [cert_p3.1] at hd'
  rw [cert_p5] at he'
  rw [cert_p3.2] at ho'
  push_cast at hd' he' ho'
  exact ⟨two_pow_dvd_of_dvd_mul_odd (m := 3) (by decide) hd',
    two_pow_dvd_of_dvd_mul_odd (m := 5) (by decide) he',
    two_pow_dvd_of_dvd_mul_odd (m := 3 ^ 3) (by decide) ho'⟩

end Brauer2

end Cuboid

end
