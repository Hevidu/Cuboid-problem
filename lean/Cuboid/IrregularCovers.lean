module

public import Cuboid.Basic

/-!
# Session 7, Target 1: the irregular quasi-étale double covers of `S`

Computations: `scripts/13_irregular_covers.py`.  The Lean side certifies the algebra.

1. **`Y₄₈`** (the double cover branched at all 48 nodes, `q(Ỹ₄₈) = 4`) has the `ℚ`-rational equation
   `w² = h₄₈ = (e - b)(e - d)(f - c)(f - d)(g - c)(g - d)`.
   * `y48_factor_identities`: each factor has a "partner" with `(x - y)(x + y) = ± z²` on `S`.
     So `div(x - y)` is even away from `{x = y = 0}`.
   * `y48_gamma`: `h₄₈ · γ(h₄₈) = -(a³b²c)²`, where `γ = (e, f, g) ↦ (-e, -f, -g)`.
   * `node_of_e_b` … `node_of_g_d`: `{x = y = 0} ∩ S` consists of nodes (types I and II).
     Hence the branch locus of `Y₄₈` lies in the 48 nodes.
   * `twist_prime_dvd`: if `(x - y)(x + y) = z²` and an odd prime `p` has odd `v_p(x - y)`,
     then `p ∣ x` and `p ∣ y`.  This controls which primes can divide the twist `δ`.
2. **The isotrivial pencils** `ψ₁ = (b - ic)/(d + a)` and `ψ₂ = (b - ic)/(d - a)` on
   `Q_d = {a² + b² + c² = d²}`.
   * `isotrivial_fibre`: with `X = d + a`, `Y = b + ic`, `U = b - ic`, `V = d - a`, we have
     `UY = VX`, `4e²X² = (X² + U²)(X² + Y²)`, `4f²X² = (X² - U²)(X² - Y²)` and `g² = UY`.
     So every fibre `U = sX` is a twist of one fixed genus-5 curve `D`, and
     `S ~ (D × D)/(ℤ/2)³`.
   * `pencil_double_fibres`: the six double fibres `ψ₁ ∈ {0, ∞, ±1, ±i}`, each written as
     (factor) · (cofactor) = (square).
   A `q = 1` cover is `w² = ∏_{λ ∈ J} (U - λX)` for a 4-subset `J` of these six values.
3. **Gaussian form of the cuboid condition** (`cuboid_iff_gaussian`): a primitive perfect cuboid
   exists iff there are rationals `x, y > 0` with `x² + y² < 1` such that
   `x² + y²`, `(1 + x² - y²)² + (2xy)²` and `(1 - x² + y²)² + (2xy)²` are all squares.
   With `t = x + iy`, these are `N(t)`, `N(1 + t²)` and `N(1 - t²)`.
-/

@[expose] public section

namespace Cuboid

namespace IrregularCovers

/-! ## 1. `Y₄₈` -/

/-- The equation of `Y₄₈`. -/
def h48 {R : Type*} [CommRing R] (b c d e f g : R) : R :=
  (e - b) * (e - d) * (f - c) * (f - d) * (g - c) * (g - d)

theorem y48_factor_identities {R : Type*} [CommRing R] {a b c d e f g : R}
    (h : OnS a b c d e f g) :
    (e - b) * (e + b) = a ^ 2 ∧ (e - d) * (e + d) = -c ^ 2 ∧ (f - c) * (f + c) = a ^ 2 ∧
      (f - d) * (f + d) = -b ^ 2 ∧ (g - c) * (g + c) = b ^ 2 ∧ (g - d) * (g + d) = -a ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -h1
  · linear_combination h4 - h1
  · linear_combination -h2
  · linear_combination h4 - h2
  · linear_combination -h3
  · linear_combination h4 - h3

/-- `h₄₈ · γ(h₄₈) = -(a³b²c)²`.  So the norm of `h₄₈` to the `γ`-quotient is minus a square. -/
theorem y48_gamma {R : Type*} [CommRing R] {a b c d e f g : R} (h : OnS a b c d e f g) :
    h48 b c d e f g * h48 b c d (-e) (-f) (-g) = -(a ^ 3 * b ^ 2 * c) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have k1 : b ^ 2 - e ^ 2 = -a ^ 2 := by linear_combination h1
  have k2 : d ^ 2 - e ^ 2 = c ^ 2 := by linear_combination h1 - h4
  have k3 : c ^ 2 - f ^ 2 = -a ^ 2 := by linear_combination h2
  have k4 : d ^ 2 - f ^ 2 = b ^ 2 := by linear_combination h2 - h4
  have k5 : c ^ 2 - g ^ 2 = -b ^ 2 := by linear_combination h3
  have k6 : d ^ 2 - g ^ 2 = a ^ 2 := by linear_combination h3 - h4
  calc h48 b c d e f g * h48 b c d (-e) (-f) (-g)
      = (b ^ 2 - e ^ 2) * (d ^ 2 - e ^ 2) * (c ^ 2 - f ^ 2) * (d ^ 2 - f ^ 2) *
          (c ^ 2 - g ^ 2) * (d ^ 2 - g ^ 2) := by unfold h48; ring
    _ = -(a ^ 3 * b ^ 2 * c) ^ 2 := by rw [k1, k2, k3, k4, k5, k6]; ring

/-- In characteristic `≠ 2`, the common zeros of `x - y` and `x + y` are `x = y = 0`. -/
theorem eq_zero_of_sub_add {K : Type*} [Field K] [NeZero (2 : K)] {x y : K}
    (h1 : x - y = 0) (h2 : x + y = 0) : x = 0 ∧ y = 0 := by
  have hx : (2 : K) * x = 0 := by linear_combination h1 + h2
  have hx' : x = 0 := (mul_eq_zero.mp hx).resolve_left (NeZero.ne 2)
  exact ⟨hx', by linear_combination h2 - hx'⟩

/-- `{e = b = 0} ∩ S`: the 8 type-I nodes `(0 : 0 : c : 0 : ±c : ±c : ±c)`. -/
theorem node_of_e_b {K : Type*} [Field K] {a b c d e f g : K} (h : OnS a b c d e f g)
    (he : e = 0) (hb : b = 0) : a = 0 ∧ f ^ 2 = c ^ 2 ∧ g ^ 2 = c ^ 2 ∧ d ^ 2 = c ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst he hb
  have ha : a = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination h1)
  subst ha
  exact ⟨rfl, by linear_combination -h2, by linear_combination -h3, by linear_combination -h4⟩

/-- `{e = d = 0} ∩ S`: the 8 type-II nodes `(a : ±ia : 0 : 0 : ±a : ±ia : 0)`. -/
theorem node_of_e_d {K : Type*} [Field K] {a b c d e f g : K} (h : OnS a b c d e f g)
    (he : e = 0) (hd : d = 0) : c = 0 ∧ a ^ 2 + b ^ 2 = 0 ∧ f ^ 2 = a ^ 2 ∧ g ^ 2 = b ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst he hd
  have hc : c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination h4 - h1)
  subst hc
  exact ⟨rfl, by linear_combination h1, by linear_combination -h2, by linear_combination -h3⟩

/-- `{f = c = 0} ∩ S`: type-I nodes over `(0 : 1 : 0)`. -/
theorem node_of_f_c {K : Type*} [Field K] {a b c d e f g : K} (h : OnS a b c d e f g)
    (hf : f = 0) (hc : c = 0) : a = 0 ∧ e ^ 2 = b ^ 2 ∧ g ^ 2 = b ^ 2 ∧ d ^ 2 = b ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst hf hc
  have ha : a = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination h2)
  subst ha
  exact ⟨rfl, by linear_combination -h1, by linear_combination -h3, by linear_combination -h4⟩

/-- `{f = d = 0} ∩ S`: type-II nodes over `(1 : 0 : ±i)`. -/
theorem node_of_f_d {K : Type*} [Field K] {a b c d e f g : K} (h : OnS a b c d e f g)
    (hf : f = 0) (hd : d = 0) : b = 0 ∧ a ^ 2 + c ^ 2 = 0 ∧ e ^ 2 = a ^ 2 ∧ g ^ 2 = c ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst hf hd
  have hb : b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination h4 - h2)
  subst hb
  exact ⟨rfl, by linear_combination h2, by linear_combination -h1, by linear_combination -h3⟩

/-- `{g = c = 0} ∩ S`: type-I nodes over `(1 : 0 : 0)`. -/
theorem node_of_g_c {K : Type*} [Field K] {a b c d e f g : K} (h : OnS a b c d e f g)
    (hg : g = 0) (hc : c = 0) : b = 0 ∧ e ^ 2 = a ^ 2 ∧ f ^ 2 = a ^ 2 ∧ d ^ 2 = a ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst hg hc
  have hb : b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination h3)
  subst hb
  exact ⟨rfl, by linear_combination -h1, by linear_combination -h2, by linear_combination -h4⟩

/-- `{g = d = 0} ∩ S`: type-II nodes over `(0 : 1 : ±i)`. -/
theorem node_of_g_d {K : Type*} [Field K] {a b c d e f g : K} (h : OnS a b c d e f g)
    (hg : g = 0) (hd : d = 0) : a = 0 ∧ b ^ 2 + c ^ 2 = 0 ∧ e ^ 2 = b ^ 2 ∧ f ^ 2 = c ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst hg hd
  have ha : a = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination h4 - h3)
  subst ha
  exact ⟨rfl, by linear_combination h3, by linear_combination -h1, by linear_combination -h2⟩

/-- If `u · w = z²` and the prime `p` does not divide `w`, then `v_p(u)` is even. -/
theorem even_padicValInt_of_mul_eq_sq {p : ℕ} [hp : Fact p.Prime] {u w z : ℤ} (hu : u ≠ 0)
    (hw : ¬ (p : ℤ) ∣ w) (h : u * w = z ^ 2) : Even (padicValInt p u) := by
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (dvd_zero _)
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_eq_zero] at h
    tauto
  have e1 : padicValInt p (u * w) = padicValInt p u + padicValInt p w := padicValInt.mul hu hw0
  have e2 : padicValInt p w = 0 := padicValInt.eq_zero_of_not_dvd hw
  have e3 : padicValInt p (z ^ 2) = padicValInt p z + padicValInt p z := by
    rw [sq]; exact padicValInt.mul hz0 hz0
  rw [h, e2, e3] at e1
  exact ⟨padicValInt p z, by omega⟩

/-- **Twist primes.**  If `(x - y)(x + y) = z²` and an odd prime `p` has odd `v_p(x - y)`, then
`p ∣ x` and `p ∣ y`.  Applied to the six factors of `h₄₈`: an odd prime divides the twist `δ` of `Y₄₈`
at a primitive cuboid only if the point reduces mod `p` onto `{x = y = 0}`, i.e. onto a node. -/
theorem twist_prime_dvd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {x y z : ℤ} (hxy : x - y ≠ 0)
    (h : (x - y) * (x + y) = z ^ 2) (hodd : Odd (padicValInt p (x - y))) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have h1 : (p : ℤ) ∣ x + y := by
    by_contra hn
    exact (Nat.not_even_iff_odd.mpr hodd) (even_padicValInt_of_mul_eq_sq hxy hn h)
  have h2 : (p : ℤ) ∣ x - y := by
    by_contra hn
    have : padicValInt p (x - y) = 0 := padicValInt.eq_zero_of_not_dvd hn
    rw [this] at hodd
    exact absurd hodd (by decide)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have h2x : (p : ℤ) ∣ 2 * x := by
    have := dvd_add h1 h2
    rwa [show x + y + (x - y) = 2 * x by ring] at this
  have hx : (p : ℤ) ∣ x := by
    rcases hpz.dvd_or_dvd h2x with h | h
    · exfalso
      have h' : p ∣ 2 := by exact_mod_cast h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')
    · exact h
  refine ⟨hx, ?_⟩
  have := dvd_sub hx h2
  rwa [show x - (x - y) = y by ring] at this

/-! ## 2. The isotrivial pencils on `Q_d` -/

/-- **Isotrivial fibre equations.**  Put `X = d + a`, `Y = b + ic`, `U = b - ic`, `V = d - a`.
On the fibre `ψ₁ = U/X = s` they read `4e² = (1 + s²)(X² + Y²)`, `4f² = (1 - s²)(X² - Y²)` and
`g² = sXY`: a `(ℤ/2)³`-cover of `ℙ¹_{(X:Y)}` branched at the fixed six points
`{±i, ±1, 0, ∞}`, twisted by `(1 + s², 1 - s², s)`. -/
theorem isotrivial_fibre {R : Type*} [CommRing R] (i : R) (hi : i ^ 2 = -1) {a b c d e f g : R}
    (h : OnS a b c d e f g) :
    (b - i * c) * (b + i * c) = (d - a) * (d + a) ∧
      4 * e ^ 2 * (d + a) ^ 2 = ((d + a) ^ 2 + (b - i * c) ^ 2) * ((d + a) ^ 2 + (b + i * c) ^ 2) ∧
      4 * f ^ 2 * (d + a) ^ 2 = ((d + a) ^ 2 - (b - i * c) ^ 2) * ((d + a) ^ 2 - (b + i * c) ^ 2) ∧
      g ^ 2 = (b - i * c) * (b + i * c) := by
  obtain ⟨hab, hac, hbc, habc⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination habc - c ^ 2 * hi
  · linear_combination (-4 * (a + d) ^ 2) * hab
      + (3 * a ^ 2 + 4 * a * d - b ^ 2 + 2 * c ^ 2 * i ^ 2 + c ^ 2 + d ^ 2) * habc
      + (-c ^ 2 * (4 * a ^ 2 + 4 * a * d + c ^ 2 * i ^ 2 + c ^ 2)) * hi
  · linear_combination (-4 * (a + d) ^ 2) * hac
      + (3 * a ^ 2 + 4 * a * d - b ^ 2 - 2 * c ^ 2 * i ^ 2 - 3 * c ^ 2 + d ^ 2) * habc
      + (c ^ 2 * (4 * a ^ 2 + 4 * a * d + 4 * b ^ 2 - c ^ 2 * i ^ 2 + 3 * c ^ 2)) * hi
  · linear_combination -hbc + c ^ 2 * hi

/-- **The six double fibres of `ψ₁ = U/X`**, each as factor · cofactor = square:
`ψ₁ = 0`: `U · Y = g²`; `ψ₁ = ∞`: `X · V = g²`;
`ψ₁ = ±1`: `(X ∓ U) · (X ± U)(X² - Y²) = (2fX)²`; `ψ₁ = ±i`: `(X ∓ iU) · (X ± iU)(X² + Y²) = (2eX)²`.
The pencil members are `U - λX`, with `U ∓ X = ∓(X ∓ U)` and `U ∓ iX = ∓i(X ± iU)`.
The cofactor does not vanish identically on the fibre curve, so every fibre over
`{0, ∞, ±1, ±i}` is double.  A double cover of the base `ℙ¹` branched in four of these six points
therefore pulls back to a cover of `S` branched only at nodes.  These are the 24 `q = 1` covers
and the 3 `q = 2` covers. -/
theorem pencil_double_fibres {R : Type*} [CommRing R] (i : R) (hi : i ^ 2 = -1)
    {a b c d e f g : R} (h : OnS a b c d e f g) :
    (b - i * c) * (b + i * c) = g ^ 2 ∧ (d + a) * (d - a) = g ^ 2 ∧
      ((d + a) - (b - i * c)) * (((d + a) + (b - i * c)) * ((d + a) ^ 2 - (b + i * c) ^ 2)) =
        (2 * f * (d + a)) ^ 2 ∧
      ((d + a) + (b - i * c)) * (((d + a) - (b - i * c)) * ((d + a) ^ 2 - (b + i * c) ^ 2)) =
        (2 * f * (d + a)) ^ 2 ∧
      ((d + a) - i * (b - i * c)) * (((d + a) + i * (b - i * c)) * ((d + a) ^ 2 + (b + i * c) ^ 2)) =
        (2 * e * (d + a)) ^ 2 ∧
      ((d + a) + i * (b - i * c)) * (((d + a) - i * (b - i * c)) * ((d + a) ^ 2 + (b + i * c) ^ 2)) =
        (2 * e * (d + a)) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := isotrivial_fibre i hi h
  obtain ⟨hab, hac, hbc, habc⟩ := h
  refine ⟨h4.symm, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h1.symm.trans h4.symm
  · linear_combination -h3
  · linear_combination -h3
  · linear_combination -h2 - (b - i * c) ^ 2 * ((d + a) ^ 2 + (b + i * c) ^ 2) * hi
  · linear_combination -h2 - (b - i * c) ^ 2 * ((d + a) ^ 2 + (b + i * c) ^ 2) * hi

/-! ## 3. Gaussian form of the cuboid condition -/

/-- The stereographic chart of `a² + b² + c² = d²` and the three remaining conditions.
With `t = x + iy`, `N(t) = x² + y²`, `N(1 + t²) = (1 + x² - y²)² + (2xy)²` and
`N(1 - t²) = (1 - x² + y²)² + (2xy)²`. -/
theorem stereo_identities {K : Type*} [Field K] [CharZero K] (x y : K) :
    ((1 - x ^ 2 - y ^ 2) / 2) ^ 2 + x ^ 2 + y ^ 2 = ((1 + x ^ 2 + y ^ 2) / 2) ^ 2 ∧
      4 * (((1 - x ^ 2 - y ^ 2) / 2) ^ 2 + x ^ 2) = (1 + x ^ 2 - y ^ 2) ^ 2 + (2 * x * y) ^ 2 ∧
      4 * (((1 - x ^ 2 - y ^ 2) / 2) ^ 2 + y ^ 2) = (1 - x ^ 2 + y ^ 2) ^ 2 + (2 * x * y) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The Gaussian cuboid condition on `t = x + iy ∈ ℚ(i)`. -/
def GaussCond (x y : ℚ) : Prop :=
  0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 < 1 ∧ IsSquare (x ^ 2 + y ^ 2) ∧
    IsSquare ((1 + x ^ 2 - y ^ 2) ^ 2 + (2 * x * y) ^ 2) ∧
      IsSquare ((1 - x ^ 2 + y ^ 2) ^ 2 + (2 * x * y) ^ 2)

/-- A perfect cuboid gives `t = (b + ic)/(d + a)` satisfying the Gaussian condition. -/
theorem gaussCond_of_cuboid (C : PerfectCuboid) :
    GaussCond ((C.b : ℚ) / (C.d + C.a)) ((C.c : ℚ) / (C.d + C.a)) := by
  obtain ⟨hab, hac, hbc, habc⟩ := C.onS
  have ha : (0 : ℚ) < C.a := by exact_mod_cast C.a_pos
  have hb : (0 : ℚ) < C.b := by exact_mod_cast C.b_pos
  have hc : (0 : ℚ) < C.c := by exact_mod_cast C.c_pos
  have hd : (0 : ℚ) < C.d := by exact_mod_cast C.d_pos
  have hs : (0 : ℚ) < C.d + C.a := by linarith
  have hs0 : (C.d + C.a : ℚ) ≠ 0 := hs.ne'
  refine ⟨by positivity, by positivity, ?_, ⟨(C.g : ℚ) / (C.d + C.a), ?_⟩,
    ⟨2 * (C.e : ℚ) / (C.d + C.a), ?_⟩, ⟨2 * (C.f : ℚ) / (C.d + C.a), ?_⟩⟩
  · rw [div_pow, div_pow, ← add_div, div_lt_one (by positivity)]
    nlinarith
  · field_simp; linear_combination hbc
  · have key : (((C.d : ℚ) + C.a) ^ 2 + C.b ^ 2 - C.c ^ 2) ^ 2 + (2 * C.b * C.c) ^ 2 =
        (2 * C.e * (C.d + C.a)) ^ 2 := by
      linear_combination (4 * ((C.a : ℚ) + C.d) ^ 2) * hab
        + (-3 * (C.a : ℚ) ^ 2 - 4 * C.a * C.d + C.b ^ 2 + C.c ^ 2 - C.d ^ 2) * habc
    field_simp
    linear_combination key
  · have key : (((C.d : ℚ) + C.a) ^ 2 - C.b ^ 2 + C.c ^ 2) ^ 2 + (2 * C.b * C.c) ^ 2 =
        (2 * C.f * (C.d + C.a)) ^ 2 := by
      linear_combination (4 * ((C.a : ℚ) + C.d) ^ 2) * hac
        + (-3 * (C.a : ℚ) ^ 2 - 4 * C.a * C.d + C.b ^ 2 + C.c ^ 2 - C.d ^ 2) * habc
    field_simp
    linear_combination key

/-- The Gaussian condition gives a point of `OnSphere`, namely `(a/d, b/d, c/d)` in the
stereographic chart. -/
theorem GaussCond.onSphere {x y : ℚ} (h : GaussCond x y) :
    OnSphere ((1 - x ^ 2 - y ^ 2) / (1 + x ^ 2 + y ^ 2)) (2 * x / (1 + x ^ 2 + y ^ 2))
      (2 * y / (1 + x ^ 2 + y ^ 2)) := by
  obtain ⟨hx, hy, hlt, ⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨r3, hr3⟩⟩ := h
  have hD : (0 : ℚ) < 1 + x ^ 2 + y ^ 2 := by positivity
  have hD0 : (1 + x ^ 2 + y ^ 2 : ℚ) ≠ 0 := hD.ne'
  refine ⟨div_pos (by linarith) hD, by positivity, by positivity, ?_,
    ⟨2 * r1 / (1 + x ^ 2 + y ^ 2), ?_⟩, ⟨r3 / (1 + x ^ 2 + y ^ 2), ?_⟩,
    ⟨r2 / (1 + x ^ 2 + y ^ 2), ?_⟩⟩
  · field_simp; ring
  · field_simp; linear_combination 4 * hr1
  · field_simp; linear_combination hr3
  · field_simp; linear_combination hr2

/-- **Gaussian form of the perfect cuboid problem.**  A primitive perfect cuboid exists iff some
`t = x + iy ∈ ℚ(i)` with `x, y > 0` and `|t| < 1` has `N(t)`, `N(1 + t²)` and `N(1 - t²)` all rational
squares.  Equivalently, `t`, `1 + t²` and `1 - t²` all lie in `ℚ^× · ℚ(i)^{×2}`.  Then `t` is a
`ℚ(i)`-point on a `ℚ`-rational twist of the genus-5 curve `D : y₁² = x, y₂² = 1 + x², y₃² = 1 - x²`,
which is the fibre of the isotrivial pencil `ψ₁`. -/
theorem cuboid_iff_gaussian :
    (∃ C : PerfectCuboid, C.Primitive) ↔ ∃ x y : ℚ, GaussCond x y := by
  constructor
  · rintro ⟨C, -⟩
    exact ⟨_, _, gaussCond_of_cuboid C⟩
  · rintro ⟨x, y, h⟩
    exact exists_primitive_iff_onSphere.mpr ⟨_, _, _, h.onSphere⟩

end IrregularCovers

end Cuboid

end
