module

public import Mathlib

/-!
# Perfect cuboids: basic definitions and the surviving low-degree curve families

* `PerfectCuboid` : positive integer edges with integral face and space diagonals.
* `OnS` : the affine cone over the surface `S ⊂ ℙ⁶`.
* `surviving_families_no_rational_points` : a rational point of `S` with `a b c ≠ 0` lies
  on none of the 72 curves of degree ≤ 4 found in `curves/RESULTS.md`.  Each of those curves
  lies over one of the plane curves `Γ ⊂ ℙ²_{(a:b:c)}`
    `abc = 0`,  `a = ±b, a = ±c, b = ±c`,  `a²+2b²+c² = 0, 2a²+b²+c² = 0, a²+b²+2c² = 0`,
  so it suffices to show that such a point does not lie over any of these `Γ`.
-/

@[expose] public section

namespace Cuboid

/-- A perfect cuboid. -/
structure PerfectCuboid where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  hab : a ^ 2 + b ^ 2 = e ^ 2
  hac : a ^ 2 + c ^ 2 = f ^ 2
  hbc : b ^ 2 + c ^ 2 = g ^ 2
  habc : a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2

/-- The affine cone over the perfect cuboid surface `S ⊂ ℙ⁶`. -/
def OnS {K : Type*} [CommRing K] (a b c d e f g : K) : Prop :=
  a ^ 2 + b ^ 2 = e ^ 2 ∧ a ^ 2 + c ^ 2 = f ^ 2 ∧ b ^ 2 + c ^ 2 = g ^ 2 ∧
    a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2

/-- A perfect cuboid is a rational point of `S`. -/
theorem PerfectCuboid.onS (C : PerfectCuboid) :
    OnS (C.a : ℚ) C.b C.c C.d C.e C.f C.g :=
  ⟨by exact_mod_cast C.hab, by exact_mod_cast C.hac, by exact_mod_cast C.hbc,
    by exact_mod_cast C.habc⟩

/-- `2` is not the square of a rational number. -/
theorem rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  have h' : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast h
  exact irrational_sqrt_two ⟨|q|, by rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h']⟩

/-- Over `ℚ`, `y² = 2x²` forces `x = 0`. -/
theorem eq_zero_of_sq_eq_two_mul_sq {x y : ℚ} (h : y ^ 2 = 2 * x ^ 2) : x = 0 := by
  by_contra hx
  apply rat_sq_ne_two (y / x)
  rw [div_pow, h]
  field_simp

/-- **Family 1** (24 conics over `abc = 0`): trivially no point with `a, b, c ≠ 0`. -/
theorem family1 {a b c : ℚ} (h : a * b * c = 0) : ¬ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) := by
  rintro ⟨ha, hb, hc⟩
  exact mul_ne_zero (mul_ne_zero ha hb) hc h

/-- **Family 2** (24 quartics over `a = ±b`, `a = ±c`, `b = ±c`, defined over `ℚ(√2)`):
a rational point of `S` over one of these lines has a zero edge. -/
theorem family2 {a b c d e f g : ℚ} (hS : OnS a b c d e f g) :
    ((a = b ∨ a = -b) → a = 0) ∧ ((a = c ∨ a = -c) → a = 0) ∧ ((b = c ∨ b = -c) → b = 0) := by
  obtain ⟨he, hf, hg, -⟩ := hS
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h)
    · exact eq_zero_of_sq_eq_two_mul_sq (y := e) (by linear_combination -he - (a + b) * h)
    · exact eq_zero_of_sq_eq_two_mul_sq (y := e) (by linear_combination -he + (b - a) * h)
  · rintro (h | h)
    · exact eq_zero_of_sq_eq_two_mul_sq (y := f) (by linear_combination -hf - (a + c) * h)
    · exact eq_zero_of_sq_eq_two_mul_sq (y := f) (by linear_combination -hf + (c - a) * h)
  · rintro (h | h)
    · exact eq_zero_of_sq_eq_two_mul_sq (y := g) (by linear_combination -hg - (b + c) * h)
    · exact eq_zero_of_sq_eq_two_mul_sq (y := g) (by linear_combination -hg + (c - b) * h)

/-- **Family 3** (24 quartics over `a²+2b²+c² = 0` and permutations): these conics have no
nonzero rational (indeed real) points. -/
theorem family3 {a b c : ℚ} :
    (a ^ 2 + 2 * b ^ 2 + c ^ 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) ∧
    (2 * a ^ 2 + b ^ 2 + c ^ 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) ∧
    (a ^ 2 + b ^ 2 + 2 * c ^ 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · refine ⟨?_, ?_, ?_⟩ <;>
    · apply pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- **Main theorem of Phase 1.2.**  A rational point of `S` with `a, b, c ≠ 0` lies over none
of the plane curves underlying the three surviving families, hence on none of the 72 curves. -/
theorem surviving_families_no_rational_points {a b c d e f g : ℚ} (hS : OnS a b c d e f g)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a * b * c ≠ 0 ∧
    (a ≠ b ∧ a ≠ -b ∧ a ≠ c ∧ a ≠ -c ∧ b ≠ c ∧ b ≠ -c) ∧
    (a ^ 2 + 2 * b ^ 2 + c ^ 2 ≠ 0 ∧ 2 * a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 ∧
      a ^ 2 + b ^ 2 + 2 * c ^ 2 ≠ 0) := by
  obtain ⟨h2ab, h2ac, h2bc⟩ := family2 hS
  obtain ⟨h3a, h3b, h3c⟩ := family3 (a := a) (b := b) (c := c)
  refine ⟨mul_ne_zero (mul_ne_zero ha hb) hc, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact fun h => ha (h2ab (Or.inl h))
  · exact fun h => ha (h2ab (Or.inr h))
  · exact fun h => ha (h2ac (Or.inl h))
  · exact fun h => ha (h2ac (Or.inr h))
  · exact fun h => hb (h2bc (Or.inl h))
  · exact fun h => hb (h2bc (Or.inr h))
  · exact fun h => ha (h3a h).1
  · exact fun h => ha (h3b h).1
  · exact fun h => ha (h3c h).1

/-- Corollary for integer cuboids. -/
theorem PerfectCuboid.not_on_surviving_families (C : PerfectCuboid) :
    let a : ℚ := C.a; let b : ℚ := C.b; let c : ℚ := C.c
    a ≠ b ∧ a ≠ -b ∧ a ≠ c ∧ a ≠ -c ∧ b ≠ c ∧ b ≠ -c ∧
      a ^ 2 + 2 * b ^ 2 + c ^ 2 ≠ 0 ∧ 2 * a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 ∧
      a ^ 2 + b ^ 2 + 2 * c ^ 2 ≠ 0 := by
  intro a b c
  have ha : a ≠ 0 := by have := C.a_pos; positivity
  have hb : b ≠ 0 := by have := C.b_pos; positivity
  have hc : c ≠ 0 := by have := C.c_pos; positivity
  obtain ⟨-, ⟨h1, h2, h3, h4, h5, h6⟩, ⟨h7, h8, h9⟩⟩ :=
    surviving_families_no_rational_points C.onS ha hb hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

section Sphere

/-! ### Target 1: primitive perfect cuboids ↔ rational sphere points

A perfect cuboid `(a, b, c; d)` gives the point `(x, y, z) = (a/d, b/d, c/d)` of the unit sphere with
`1 - x² = (g/d)²`, `1 - y² = (f/d)²`, `1 - z² = (e/d)²`.  Conversely every such rational point
comes from a unique primitive cuboid. -/

/-- A cuboid is primitive if `gcd(a, b, c) = 1`. -/
def PerfectCuboid.Primitive (C : PerfectCuboid) : Prop := Nat.gcd (Nat.gcd C.a C.b) C.c = 1

/-- Positive rational points of the unit sphere with `1 - x², 1 - y², 1 - z²` all squares. -/
def OnSphere (x y z : ℚ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧
    IsSquare (1 - x ^ 2) ∧ IsSquare (1 - y ^ 2) ∧ IsSquare (1 - z ^ 2)

theorem PerfectCuboid.d_pos (C : PerfectCuboid) : 0 < C.d := by
  have h := C.habc
  have ha := C.a_pos
  rcases Nat.eq_zero_or_pos C.d with h0 | h0
  · rw [h0] at h; simp at h; omega
  · exact h0

/-- **Cuboid ⇒ sphere point.** -/
theorem PerfectCuboid.onSphere (C : PerfectCuboid) :
    OnSphere ((C.a : ℚ) / C.d) ((C.b : ℚ) / C.d) ((C.c : ℚ) / C.d) := by
  obtain ⟨he, hf, hg, hd⟩ := C.onS
  have hd0 : (0 : ℚ) < C.d := by exact_mod_cast C.d_pos
  have ha : (0 : ℚ) < C.a := by exact_mod_cast C.a_pos
  have hb : (0 : ℚ) < C.b := by exact_mod_cast C.b_pos
  have hc : (0 : ℚ) < C.c := by exact_mod_cast C.c_pos
  refine ⟨by positivity, by positivity, by positivity, ?_, ⟨(C.g : ℚ) / C.d, ?_⟩,
    ⟨(C.f : ℚ) / C.d, ?_⟩, ⟨(C.e : ℚ) / C.d, ?_⟩⟩
  · field_simp; linear_combination hd
  · field_simp; linear_combination hg - hd
  · field_simp; linear_combination hf - hd
  · field_simp; linear_combination he - hd

/-- Dividing a (not necessarily primitive) integer cuboid by `gcd(a, b, c)`. -/
theorem exists_primitive_of_nat {a b c d e f g : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ^ 2 + b ^ 2 = e ^ 2) (hac : a ^ 2 + c ^ 2 = f ^ 2) (hbc : b ^ 2 + c ^ 2 = g ^ 2)
    (habc : a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2) :
    ∃ C : PerfectCuboid, C.Primitive ∧ ∃ G : ℕ, 0 < G ∧
      a = G * C.a ∧ b = G * C.b ∧ c = G * C.c ∧ d = G * C.d := by
  set G := Nat.gcd (Nat.gcd a b) c with hG
  have hG0 : 0 < G := Nat.gcd_pos_of_pos_right _ hc
  obtain ⟨a', ha'⟩ : G ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  obtain ⟨b', hb'⟩ : G ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨c', hc'⟩ : G ∣ c := Nat.gcd_dvd_right _ _
  have dvd2 : ∀ {u n : ℕ}, u ^ 2 = G ^ 2 * n → G ∣ u := fun {u n} h => by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, h]; exact Dvd.intro n rfl
  obtain ⟨e', he'⟩ := dvd2 (u := e) (n := a' ^ 2 + b' ^ 2) (by rw [← hab, ha', hb']; ring)
  obtain ⟨f', hf'⟩ := dvd2 (u := f) (n := a' ^ 2 + c' ^ 2) (by rw [← hac, ha', hc']; ring)
  obtain ⟨g', hg'⟩ := dvd2 (u := g) (n := b' ^ 2 + c' ^ 2) (by rw [← hbc, hb', hc']; ring)
  obtain ⟨d', hd'⟩ := dvd2 (u := d) (n := a' ^ 2 + b' ^ 2 + c' ^ 2)
    (by rw [← habc, ha', hb', hc']; ring)
  have hG2 : 0 < G ^ 2 := by positivity
  have cancel : ∀ {u v : ℕ}, G ^ 2 * u = G ^ 2 * v → u = v :=
    fun h => Nat.eq_of_mul_eq_mul_left hG2 h
  have pos : ∀ {u v : ℕ}, 0 < u → u = G * v → 0 < v := fun {u v} hu huv => by
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · rw [h0] at huv; omega
    · exact h0
  refine ⟨⟨a', b', c', d', e', f', g', pos ha ha', pos hb hb', pos hc hc',
    cancel (by rw [ha', hb', he'] at hab; linear_combination hab),
    cancel (by rw [ha', hc', hf'] at hac; linear_combination hac),
    cancel (by rw [hb', hc', hg'] at hbc; linear_combination hbc),
    cancel (by rw [ha', hb', hc', hd'] at habc; linear_combination habc)⟩, ?_,
    G, hG0, ha', hb', hc', hd'⟩
  show Nat.gcd (Nat.gcd a' b') c' = 1
  have h1 : G = G * Nat.gcd (Nat.gcd a' b') c' := by
    conv_lhs => rw [hG, ha', hb', hc', Nat.gcd_mul_left, Nat.gcd_mul_left]
  have h2 : G * Nat.gcd (Nat.gcd a' b') c' = G * 1 := by rw [← h1, mul_one]
  exact Nat.eq_of_mul_eq_mul_left hG0 h2

/-- A rational number whose square is a natural number `n` gives a natural square root. -/
theorem nat_sq_of_rat_sq {n : ℕ} {s : ℚ} (h : (n : ℚ) = s * s) : ∃ m : ℕ, n = m ^ 2 := by
  obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.mp ⟨s, h⟩
  exact ⟨m, by rw [hm, sq]⟩

/-- **Sphere point ⇒ primitive cuboid** (the remaining direction of Target 1). -/
theorem OnSphere.exists_cuboid {x y z : ℚ} (h : OnSphere x y z) :
    ∃ C : PerfectCuboid, C.Primitive ∧
      x = (C.a : ℚ) / C.d ∧ y = (C.b : ℚ) / C.d ∧ z = (C.c : ℚ) / C.d := by
  obtain ⟨hx, hy, hz, hsum, ⟨sx, hsx⟩, ⟨sy, hsy⟩, ⟨sz, hsz⟩⟩ := h
  obtain ⟨nx, hnx⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hx.le)
  obtain ⟨ny, hny⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hy.le)
  obtain ⟨nz, hnz⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hz.le)
  have pos : ∀ {q : ℚ} {n : ℕ}, 0 < q → q.num = n → 0 < n := fun {q n} hq hn => by
    have := Rat.num_pos.mpr hq; rw [hn] at this; exact_mod_cast this
  set N : ℕ := x.den * y.den * z.den with hN
  set a0 : ℕ := nx * y.den * z.den
  set b0 : ℕ := x.den * ny * z.den
  set c0 : ℕ := x.den * y.den * nz
  have hN0 : (N : ℚ) ≠ 0 := by positivity
  have hxa : (a0 : ℚ) = x * N := by
    have h' : x * x.den = (nx : ℚ) := by
      have := Rat.mul_den_eq_num x; rw [hnx] at this; exact_mod_cast this
    simp only [a0, hN]; push_cast; rw [← h']; ring
  have hyb : (b0 : ℚ) = y * N := by
    have h' : y * y.den = (ny : ℚ) := by
      have := Rat.mul_den_eq_num y; rw [hny] at this; exact_mod_cast this
    simp only [b0, hN]; push_cast; rw [← h']; ring
  have hzc : (c0 : ℚ) = z * N := by
    have h' : z * z.den = (nz : ℚ) := by
      have := Rat.mul_den_eq_num z; rw [hnz] at this; exact_mod_cast this
    simp only [c0, hN]; push_cast; rw [← h']; ring
  obtain ⟨e0, he0⟩ := nat_sq_of_rat_sq (n := a0 ^ 2 + b0 ^ 2) (s := sz * N)
    (by push_cast; rw [hxa, hyb]; linear_combination (N : ℚ) ^ 2 * hsz + (N : ℚ) ^ 2 * hsum)
  obtain ⟨f0, hf0⟩ := nat_sq_of_rat_sq (n := a0 ^ 2 + c0 ^ 2) (s := sy * N)
    (by push_cast; rw [hxa, hzc]; linear_combination (N : ℚ) ^ 2 * hsy + (N : ℚ) ^ 2 * hsum)
  obtain ⟨g0, hg0⟩ := nat_sq_of_rat_sq (n := b0 ^ 2 + c0 ^ 2) (s := sx * N)
    (by push_cast; rw [hyb, hzc]; linear_combination (N : ℚ) ^ 2 * hsx + (N : ℚ) ^ 2 * hsum)
  have hd0 : a0 ^ 2 + b0 ^ 2 + c0 ^ 2 = N ^ 2 := by
    have : ((a0 ^ 2 + b0 ^ 2 + c0 ^ 2 : ℕ) : ℚ) = ((N ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [hxa, hyb, hzc]; linear_combination (N : ℚ) ^ 2 * hsum
    exact_mod_cast this
  obtain ⟨C, hC, G, hG, ha, hb, hc, hd⟩ := exists_primitive_of_nat
    (Nat.mul_pos (Nat.mul_pos (pos hx hnx) y.den_pos) z.den_pos)
    (Nat.mul_pos (Nat.mul_pos x.den_pos (pos hy hny)) z.den_pos)
    (Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) (pos hz hnz))
    he0 hf0 hg0 hd0
  have hG' : (G : ℚ) ≠ 0 := by exact_mod_cast hG.ne'
  have hCd : (C.d : ℚ) ≠ 0 := by exact_mod_cast C.d_pos.ne'
  have hNd : (N : ℚ) = G * C.d := by exact_mod_cast hd
  have key : ∀ {q : ℚ} {u v : ℕ}, (u : ℚ) = q * N → u = G * v → q = v / C.d :=
    fun {q u v} hu huv => by
      have h1 : (u : ℚ) = G * v := by exact_mod_cast huv
      rw [eq_div_iff hCd]
      apply mul_left_cancel₀ hG'
      linear_combination h1 - hu - q * hNd
  exact ⟨C, hC, key hxa ha, key hyb hb, key hzc hc⟩

/-- **Target 1.** A primitive perfect cuboid exists iff `OnSphere` has a rational point. -/
theorem exists_primitive_iff_onSphere :
    (∃ C : PerfectCuboid, C.Primitive) ↔ ∃ x y z : ℚ, OnSphere x y z :=
  ⟨fun ⟨C, _⟩ => ⟨_, _, _, C.onSphere⟩,
    fun ⟨_, _, _, h⟩ => let ⟨C, hC, _⟩ := h.exists_cuboid; ⟨C, hC⟩⟩

end Sphere

end Cuboid

end
