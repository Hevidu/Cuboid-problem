module

public import Mathlib

/-!
# Session 6: algebraic certificates behind the transcendental-lattice and double-cover computations

All statements here are elementary identities; the heavy computations they support are in
`scripts/11_transcendental_brauer.py` and `scripts/12_quasietale_covers.py`.

1. `chi_OS`, `noether_c2`, … : the numerical invariants of the resolution `S̃`
   (`χ(O) = 8`, `c₂ = 80`, `b₂ = 78`, `h^{1,1} = 64`, signature `-48`), from the Koszul complex
   of the complete intersection of four quadrics in `ℙ⁶` and Noether's formula.
2. `deck_orthogonality` : character orthogonality for the deck group `(ℤ/2)ⁿ`.  It is the identity
   used to split the point count of `S` over a point of `ℙ²` into the double planes
   `w² = ∏_{x ∈ T} q_x`:  `∑_{s ∈ {±1}ⁿ} χ_T(s) ∏ᵢ (1 + sᵢ cᵢ) = 2ⁿ ∏_{i ∈ T} cᵢ`.
3. `sq_e_add_a_add_ib`, `sq_d_add_e_add_ic` : `(e + a + ib)² = 2(e + a)(a + ib)` on `e² = a² + b²`,
   and `(d + e + ic)² = 2(d + e)(e + ic)` on `d² = e² + c²`.  They show `a + ib ≡ 2(e + a)` and
   `e + ic ≡ 2(d + e)` modulo squares, which identifies the Kummer double covers.
4. `flip_lifts_anticommute` : the double cover `w² = d + e` of `S`.  The flips `e ↦ -e` and
   `d ↦ -d` lift to `w ↦ c/w` and `w ↦ ic/w`.  The lifts anticommute (their commutator is
   `w ↦ -w`), so the Galois closure of `Y → ℙ²` is non-abelian.
5. `odd_brauer_certificate` : the arithmetic certificate behind "the odd part of
   `Br(S̃)/Br₁(S̃)` is trivial" (the gcd of the values `P_χ(p)` has no odd prime factor).
   The Galois-cohomological step from the gcd to `Br` is recorded as the explicit hypothesis
   `BrauerOddHyp`.
-/

@[expose] public section

namespace Cuboid

namespace Covers

/-! ## 1. Numerical invariants -/

/-- Hilbert polynomial of `ℙ⁶`: `χ(O_{ℙ⁶}(k)) = (k+1)⋯(k+6)/720`. -/
def hilbP6 (k : ℚ) : ℚ := (k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6) / 720

/-- Koszul resolution of four quadrics: `χ(O_S) = ∑ⱼ (-1)ʲ C(4,j) χ(O_{ℙ⁶}(-2j)) = 8`. -/
theorem chi_OS :
    hilbP6 0 - 4 * hilbP6 (-2) + 6 * hilbP6 (-4) - 4 * hilbP6 (-6) + hilbP6 (-8) = 8 := by
  norm_num [hilbP6]

/-- Noether: `12 χ = K² + c₂` with `K² = 16` (`K = O(2·4 - 7) = O(1)`, `deg S = 16`). -/
theorem noether_c2 : (12 * 8 - 16 : ℤ) = 80 := by norm_num

/-- `b₂ = c₂ - 2 + 4q = 78`, `h^{1,1} = b₂ - 2 p_g = 64` (`q = 0`, `p_g = χ - 1 = 7`). -/
theorem betti_hodge : (80 - 2 : ℤ) = 78 ∧ (78 - 2 * 7 : ℤ) = 64 ∧ (8 - 1 : ℤ) = 7 := by norm_num

/-- Signature `(K² - 2c₂)/3 = -48`, and `ρ = h^{1,1} = 64` leaves `rank T = 78 - 64 = 14`. -/
theorem signature_rankT : ((16 : ℤ) - 2 * 80) = 3 * (-48) ∧ (78 - 64 : ℤ) = 14 := by norm_num

/-- `rank T = 14` splits as `2 + 2 + 2 + 2 + 6` (`K_d, K_e, K_f, K_g`, double octic). -/
theorem rankT_split : (2 + 2 + 2 + 2 + 6 : ℕ) = 14 := by norm_num

/-! ## 2. Deck-group character orthogonality -/

/-- `±1` attached to a Boolean. -/
def sgn {R : Type*} [CommRing R] (b : Bool) : R := if b then -1 else 1

/-- One coordinate: `∑_{s = ±1} s^{[i ∈ T]} (1 + s c) = 2 c^{[i ∈ T]}`. -/
theorem deck_one {R : Type*} [CommRing R] (inT : Prop) [Decidable inT] (c : R) :
    ∑ b : Bool, (if inT then sgn b else 1) * (1 + sgn b * c) = 2 * (if inT then c else 1) := by
  split_ifs <;> simp [sgn] <;> ring

/-- **Character orthogonality for `(ℤ/2)ⁿ`**:
`∑_{s ∈ {±1}ⁿ} χ_T(s) ∏ᵢ (1 + sᵢ cᵢ) = 2ⁿ ∏_{i ∈ T} cᵢ`. -/
theorem deck_orthogonality {R : Type*} [CommRing R] {n : ℕ} (T : Finset (Fin n)) (c : Fin n → R) :
    ∑ s : Fin n → Bool, ∏ i, ((if i ∈ T then sgn (s i) else 1) * (1 + sgn (s i) * c i)) =
      2 ^ n * ∏ i ∈ T, c i := by
  rw [← Fintype.prod_sum (fun i b => (if i ∈ T then sgn b else 1) * (1 + sgn b * c i))]
  simp_rw [deck_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite_mem, Finset.univ_inter]

/-! ## 3. Kummer identities -/

variable {K : Type*} [Field K]

/-- `(e + a + ib)² = 2(e + a)(a + ib)` when `e² = a² + b²`, `i² = -1`. -/
theorem sq_e_add_a_add_ib {a b e i : K} (hi : i ^ 2 = -1) (he : e ^ 2 = a ^ 2 + b ^ 2) :
    (e + a + i * b) ^ 2 = 2 * (e + a) * (a + i * b) := by
  linear_combination (b ^ 2) * hi + he

/-- `(d + e + ic)² = 2(d + e)(e + ic)` when `d² = e² + c²`, `i² = -1`. -/
theorem sq_d_add_e_add_ic {c d e i : K} (hi : i ^ 2 = -1) (hd : d ^ 2 = e ^ 2 + c ^ 2) :
    (d + e + i * c) ^ 2 = 2 * (d + e) * (e + i * c) := by
  linear_combination (c ^ 2) * hi + hd

/-- `(d + e)(d - e) = c²` on `S` (`d² - e² = c²`). -/
theorem d_add_e_mul_d_sub_e {c d e : K} (hd : d ^ 2 = e ^ 2 + c ^ 2) :
    (d + e) * (d - e) = c ^ 2 := by linear_combination hd

/-! ## 4. Lifting the deck flips to `w² = d + e` -/

/-- The flip `e ↦ -e` turns `d + e` into `d - e`; `w' = c / w` satisfies `w'² = d - e`. -/
theorem lift_e_flip {c d e w : K} (hd : d ^ 2 = e ^ 2 + c ^ 2) (hw : w ^ 2 = d + e) (hw0 : w ≠ 0) :
    (c / w) ^ 2 = d - e := by
  have hde : d + e ≠ 0 := by rw [← hw]; exact pow_ne_zero 2 hw0
  rw [div_pow, hw, div_eq_iff hde]
  linear_combination -hd

/-- The flip `d ↦ -d` turns `d + e` into `e - d`; `w' = ic / w` satisfies `w'² = e - d`. -/
theorem lift_d_flip {c d e i w : K} (hi : i ^ 2 = -1) (hd : d ^ 2 = e ^ 2 + c ^ 2)
    (hw : w ^ 2 = d + e) (hw0 : w ≠ 0) : (i * c / w) ^ 2 = -d + e := by
  have hde : d + e ≠ 0 := by rw [← hw]; exact pow_ne_zero 2 hw0
  rw [div_pow, hw, div_eq_iff hde, mul_pow, hi]
  linear_combination hd

/-- **The lifts anticommute.** Applying `w ↦ ic/w` and then `w ↦ c/w` gives `-iw`; the other
order gives `iw`.  So the commutator is the covering involution `w ↦ -w`. -/
theorem flip_lifts_anticommute {c i w : K} (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) (hc : c ≠ 0)
    (hw0 : w ≠ 0) :
    c / (i * c / w) = -(i * w) ∧ i * c / (c / w) = i * w ∧
      c / (i * c / w) = -(i * c / (c / w)) ∧ c / (i * c / w) ≠ i * c / (c / w) := by
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  have h1 : c / (i * c / w) = -(i * w) := by
    rw [div_eq_iff (div_ne_zero (mul_ne_zero hi0 hc) hw0), mul_div_assoc', eq_div_iff hw0]
    linear_combination (c * w) * hi
  have h2' : i * c / (c / w) = i * w := by field_simp
  refine ⟨h1, h2', by rw [h1, h2'], ?_⟩
  rw [h1, h2']
  intro h
  have : 2 * (i * w) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h | h
  · exact h2 h
  · exact mul_ne_zero hi0 hw0 h

/-! ## 4b. The étale double cover `w² = (1 + f)(1 + g)` of the fixed-face curve `C_t`

Affine coordinates `c = 1`, `x = a/c`: `f² = 1 + x²`, `g² = 1 + t²x²`.  The cover `w² = (1+f)(1+g)` is the
restriction of the ℚ-rational 16-node cover `w² = (f + c)(g + c)` of `S`. -/

/-- The `f`-flip lifts to `w ↦ i x (1 + g)/w`. -/
theorem Yt_lift_f {x f g w i : K} (hi : i ^ 2 = -1) (hf : f ^ 2 = 1 + x ^ 2)
    (hw : w ^ 2 = (1 + f) * (1 + g)) (hw0 : w ≠ 0) :
    (i * x * (1 + g) / w) ^ 2 = (1 - f) * (1 + g) := by
  have h1 : (1 + f) * (1 + g) ≠ 0 := by rw [← hw]; exact pow_ne_zero 2 hw0
  have hf0 : 1 + f ≠ 0 := left_ne_zero_of_mul h1
  have hg0 : 1 + g ≠ 0 := right_ne_zero_of_mul h1
  rw [div_pow, hw, div_eq_iff h1]
  have : (i * x * (1 + g)) ^ 2 = -(x ^ 2) * (1 + g) ^ 2 := by
    rw [mul_pow, mul_pow, hi]; ring
  rw [this]
  linear_combination ((1 + g) ^ 2) * hf

/-- `(w + L_f w)² = 2(1 + i x)(1 + g)`: half of the Kummer generator `√((1 + ix)(1 + itx))`. -/
theorem Yt_kummer_half {x f g w i : K} (hi : i ^ 2 = -1) (hf : f ^ 2 = 1 + x ^ 2)
    (hw : w ^ 2 = (1 + f) * (1 + g)) (hw0 : w ≠ 0) :
    (w + i * x * (1 + g) / w) ^ 2 = 2 * (1 + i * x) * (1 + g) := by
  have hL := Yt_lift_f hi hf hw hw0
  have hcross : w * (i * x * (1 + g) / w) = i * x * (1 + g) := by field_simp
  have : (w + i * x * (1 + g) / w) ^ 2 =
      w ^ 2 + 2 * (w * (i * x * (1 + g) / w)) + (i * x * (1 + g) / w) ^ 2 := by ring
  rw [this, hcross, hL, hw]
  ring

/-- The substitution `x = i u` identifies each Prym factor `y² = (1 + ix)(1 + iεtx)(1 + s²x²)` with the
curve `y² = (1 - u)(1 - εtu)(1 - s²u²)`, which is defined over `ℚ`. -/
theorem prym_factor_over_Q {i u t s ε : K} (hi : i ^ 2 = -1) :
    (1 + i * (i * u)) * (1 + i * ε * t * (i * u)) * (1 + s ^ 2 * (i * u) ^ 2) =
      (1 - u) * (1 - ε * t * u) * (1 - s ^ 2 * u ^ 2) := by
  have h : ∀ z : K, i * (i * z) = -z := fun z => by linear_combination z * hi
  have h2 : (i * u) ^ 2 = -(u ^ 2) := by rw [mul_pow, hi]; ring
  rw [h, h2]
  have : i * ε * t * (i * u) = -(ε * t * u) := by linear_combination (ε * t * u) * hi
  rw [this]
  ring

/-! ## 5. Odd part of the transcendental Brauer group -/

/-- Value at `x = p` of `x² - t x + p²`, the characteristic polynomial of geometric Frobenius on a
rank-2 piece of `T` with split prime `p`.  An invariant element of order `ℓ` in `T_χ(1)/ℓ` (for a
good prime `p ≠ ℓ`) forces an eigenvalue `p` of Frobenius mod `ℓ`, so `ℓ ∣ P_χ(p)`. -/
def P2 (t p : ℤ) : ℤ := p ^ 2 - t * p + p ^ 2

/-- The three kinds of transcendental piece: `K_d` (CM by `ℚ(√-2)`), `K_e ≅ K_f ≅ K_g`
(CM by `ℚ(i)`), and the rank-6 piece of the double octic. -/
inductive Piece | Kd | Ke | Xoct
  deriving DecidableEq

/-- Second candidate for the rank-6 characteristic polynomial at `p = 11` (sign `ε = -1` in the
functional equation; `s₁, s₂, s₃` do not decide `ε`), evaluated at `x = 11`. -/
def R11 : ℤ := 11 ^ 6 - 42 * 11 ^ 5 + 951 * 11 ^ 4 - 12908 * 11 ^ 3 - 115071 * 11 ^ 2 + 614922 * 11 - 1771561

/-- The values computed in `scripts/11_transcendental_brauer.py`.  When `s₁, …, s_k` leave more than
one candidate polynomial, this is the product over the candidates (`ℓ` must then not divide any of them):
* `K_d`: `p = 3` (`t = 2`), `p = 17` (`t = 2`);
* `K_e`: `p = 5` (`t = -6`), `p = 13` (`t = 10`);
* `X_oct`: `p = 3`, char poly `(x² + 2x + 9)³`; `p = 11`, candidates `(x² - 14x + 121)³` and `R11`. -/
def Pval : Piece → ℕ → ℤ
  | .Kd, 3 => P2 2 3
  | .Kd, 17 => P2 2 17
  | .Ke, 5 => P2 (-6) 5
  | .Ke, 13 => P2 10 13
  | .Xoct, 3 => P2 (-2) 3 ^ 3
  | .Xoct, 11 => P2 14 11 ^ 3 * R11
  | _, _ => 0

/-- Explicit hypothesis carrying the Galois-cohomological step (not in Mathlib):
if, for every piece `χ` and every odd prime `ℓ`, some good odd prime `p ≠ ℓ` has `ℓ ∤ P_χ(p)`, then the
odd part of `Br(S̃)/Br₁(S̃) = (T^∨ ⊗ ℚ/ℤ)^{G_ℚ}` vanishes.  The input is the content of
`Br(S̃_ℚ̄) = T'(1) ⊗ ℚ/ℤ`, plus the integrality of the `(ℤ/2)⁴` deck decomposition away from 2,
plus the Weil conjectures for the Frobenius action.  `oddTrivial` is the abstract conclusion. -/
structure BrauerOddHyp (oddTrivial : Prop) : Prop where
  step : (∀ χ : Piece, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ ℓ ∧ ¬ (ℓ : ℤ) ∣ Pval χ p) → oddTrivial

/-- An odd prime `ℓ ≠ q` does not divide `± 2ᵃ qᵇ`. -/
theorem not_dvd_two_pow_mul_pow {ℓ q a b : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (hq : q.Prime)
    (hlq : ℓ ≠ q) : ¬ (ℓ : ℤ) ∣ (2 ^ a * q ^ b : ℕ) := by
  intro h
  have h' : ℓ ∣ 2 ^ a * q ^ b := by exact_mod_cast h
  rcases (Nat.Prime.dvd_mul hℓ).mp h' with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h))
  · exact hlq ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp (hℓ.dvd_of_dvd_pow h))

/-- The factorizations of the values `P_χ(p)`. -/
theorem Pval_factorizations :
    Pval .Kd 3 = (2 ^ 2 * 3 ^ 1 : ℕ) ∧ Pval .Kd 17 = (2 ^ 5 * 17 ^ 1 : ℕ) ∧
    Pval .Ke 5 = (2 ^ 4 * 5 ^ 1 : ℕ) ∧ Pval .Ke 13 = (2 ^ 4 * 13 ^ 1 : ℕ) ∧
    Pval .Xoct 3 = (2 ^ 9 * 3 ^ 3 : ℕ) ∧ Pval .Xoct 11 = -(2 ^ 11 * 7 * 11 ^ 6 * 461 : ℤ) := by
  norm_num [Pval, P2, R11]

/-- **Arithmetic certificate**: for each piece and each odd prime `ℓ` there is a good odd prime
`p ≠ ℓ` with `ℓ ∤ P_χ(p)`. -/
theorem odd_brauer_certificate (χ : Piece) (ℓ : ℕ) (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ ℓ ∧ ¬ (ℓ : ℤ) ∣ Pval χ p := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := Pval_factorizations
  cases χ with
  | Kd =>
    by_cases h3 : ℓ = 3
    · subst h3
      exact ⟨17, by norm_num, by norm_num, by norm_num,
        by rw [f2]; exact not_dvd_two_pow_mul_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num, by norm_num, Ne.symm h3,
        by rw [f1]; exact not_dvd_two_pow_mul_pow hℓ h2 (by norm_num) h3⟩
  | Ke =>
    by_cases h5 : ℓ = 5
    · subst h5
      exact ⟨13, by norm_num, by norm_num, by norm_num,
        by rw [f4]; exact not_dvd_two_pow_mul_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨5, by norm_num, by norm_num, Ne.symm h5,
        by rw [f3]; exact not_dvd_two_pow_mul_pow hℓ h2 (by norm_num) h5⟩
  | Xoct =>
    by_cases h3 : ℓ = 3
    · subst h3
      exact ⟨11, by norm_num, by norm_num, by norm_num, by rw [f6]; decide⟩
    · exact ⟨3, by norm_num, by norm_num, Ne.symm h3,
        by rw [f5]; exact not_dvd_two_pow_mul_pow hℓ h2 (by norm_num) h3⟩

/-- **The odd part of `Br(S̃)/Br₁(S̃)` is trivial**, given the Galois-cohomological step
`BrauerOddHyp`. -/
theorem brauer_odd_trivial {oddTrivial : Prop} (H : BrauerOddHyp oddTrivial) : oddTrivial :=
  H.step odd_brauer_certificate

end Covers

end Cuboid
