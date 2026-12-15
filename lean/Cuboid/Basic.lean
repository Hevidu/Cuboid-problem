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

end Cuboid

end
