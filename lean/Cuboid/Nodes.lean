module

public import Mathlib

/-!
# The singular points of the cuboid surface lie over `abc = 0`

`S ⊂ ℙ⁶` is cut out by
`F₁ = a² + b² - e²`, `F₂ = a² + c² - f²`, `F₃ = b² + c² - g²`, `F₄ = a² + b² + c² - d²`.
A point of `S` is singular iff the four gradients are linearly dependent, i.e. there is
`λ ≠ 0` with `∑ λᵢ ∇Fᵢ = 0`.  Up to the common factor 2, the gradients are
`∇F₁ = (a, b, 0, -e, 0, 0, 0)`, `∇F₂ = (a, 0, c, 0, -f, 0, 0)`,
`∇F₃ = (0, b, c, 0, 0, -g, 0)`, `∇F₄ = (a, b, c, 0, 0, 0, -d)` in the order `(a,b,c,e,f,g,d)`.

* `singular_abc_eq_zero` : over a field of characteristic `≠ 2`, every singular point of `S`
  has `abc = 0`.  So all singular points lie over the trivial (degenerate-cuboid) locus.
* `node_typeI_singular`, `node_typeII_singular` : the two explicit families of singular points.
  Type I: `(0:0:1:0:f:g:d)` with `f² = g² = d² = 1`.  Type II: `(1:i:0:0:f:g:0)` with
  `i² = -1`, `f² = 1`, `g² = -1`.  Their images under the coordinate permutations give the
  48 nodes of `scripts/10_brauer_picard.py`.
-/

@[expose] public section

namespace Cuboid

namespace Nodes

variable {K : Type*} [Field K]

/-- The four quadrics of `S`. -/
def OnS (a b c e f g d : K) : Prop :=
  a ^ 2 + b ^ 2 = e ^ 2 ∧ a ^ 2 + c ^ 2 = f ^ 2 ∧ b ^ 2 + c ^ 2 = g ^ 2 ∧ a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2

/-- `∑ λᵢ ∇Fᵢ = 0`, coordinate by coordinate (the factor 2 is dropped). -/
def GradRel (l₁ l₂ l₃ l₄ a b c e f g d : K) : Prop :=
  (l₁ + l₂ + l₄) * a = 0 ∧ (l₁ + l₃ + l₄) * b = 0 ∧ (l₂ + l₃ + l₄) * c = 0 ∧
  l₁ * e = 0 ∧ l₂ * f = 0 ∧ l₃ * g = 0 ∧ l₄ * d = 0

/-- A point of `S` is singular if some nonzero `λ` gives a gradient relation. -/
def Singular (a b c e f g d : K) : Prop :=
  OnS a b c e f g d ∧ ∃ l₁ l₂ l₃ l₄ : K, (l₁ ≠ 0 ∨ l₂ ≠ 0 ∨ l₃ ≠ 0 ∨ l₄ ≠ 0) ∧
    GradRel l₁ l₂ l₃ l₄ a b c e f g d

/-- **All singular points of `S` lie over `abc = 0`** (characteristic `≠ 2`). -/
theorem singular_abc_eq_zero (h2 : (2 : K) ≠ 0) {a b c e f g d : K}
    (hs : Singular a b c e f g d) : a * b * c = 0 := by
  obtain ⟨⟨h1, h2', h3, h4⟩, l₁, l₂, l₃, l₄, hne, ha, hb, hc, he, hf, hg, hd⟩ := hs
  by_contra habc
  have a0 : a ≠ 0 := fun h => habc (by simp [h])
  have b0 : b ≠ 0 := fun h => habc (by simp [h])
  have c0 : c ≠ 0 := fun h => habc (by simp [h])
  have ea : l₁ + l₂ + l₄ = 0 := (mul_eq_zero.mp ha).resolve_right a0
  have eb : l₁ + l₃ + l₄ = 0 := (mul_eq_zero.mp hb).resolve_right b0
  have ec : l₂ + l₃ + l₄ = 0 := (mul_eq_zero.mp hc).resolve_right c0
  -- l₁ = l₂ = l₃ = μ, l₄ = -2μ
  have h12 : l₂ = l₃ := by linear_combination ea - eb
  have h13 : l₁ = l₃ := by linear_combination eb - ec + ea - eb
  have h4' : l₄ = -2 * l₃ := by linear_combination ec - h12
  -- if l₃ = 0 then all λ vanish
  by_cases hl : l₃ = 0
  · exfalso
    rcases hne with h | h | h | h
    · exact h (by rw [h13, hl])
    · exact h (by rw [h12, hl])
    · exact h hl
    · exact h (by rw [h4', hl]; ring)
  · have e0 : e = 0 := (mul_eq_zero.mp he).resolve_left (by rw [h13]; exact hl)
    have f0 : f = 0 := (mul_eq_zero.mp hf).resolve_left (by rw [h12]; exact hl)
    have g0 : g = 0 := (mul_eq_zero.mp hg).resolve_left hl
    have d0 : d = 0 := (mul_eq_zero.mp hd).resolve_left (by
      rw [h4']; exact mul_ne_zero (neg_ne_zero.mpr h2) hl)
    subst e0 f0 g0 d0
    have : 2 * c ^ 2 = 0 := by linear_combination h2' + h3 - h1
    have : c ^ 2 = 0 := (mul_eq_zero.mp this).resolve_left h2
    exact c0 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)

/-- Type I nodes `(0:0:1:0:f:g:d)`, `f² = g² = d² = 1`, are singular points of `S`. -/
theorem node_typeI_singular {f g d : K} (hf : f ^ 2 = 1) (hg : g ^ 2 = 1) (hd : d ^ 2 = 1) :
    Singular 0 0 1 0 f g d :=
  ⟨⟨by ring, by rw [hf]; ring, by rw [hg]; ring, by rw [hd]; ring⟩,
    1, 0, 0, 0, Or.inl one_ne_zero, by simp [GradRel]⟩

/-- Type II nodes `(1:i:0:0:f:g:0)`, `i² = -1`, `f² = 1`, `g² = -1`, are singular points of `S`. -/
theorem node_typeII_singular {i f g : K} (hi : i ^ 2 = -1) (hf : f ^ 2 = 1) (hg : g ^ 2 = -1) :
    Singular 1 i 0 0 f g 0 :=
  ⟨⟨by rw [hi]; ring, by rw [hf]; ring, by rw [hi, hg]; ring, by rw [hi]; ring⟩,
    1, 0, 0, -1, Or.inl one_ne_zero, by simp [GradRel]⟩

end Nodes

end Cuboid
