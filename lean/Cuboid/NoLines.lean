module

public import Cuboid.Basic

/-!
# The perfect cuboid surface contains no lines

Over any field `K` with `2 ≠ 0` (in particular over `ℚ̄` or `ℂ`): if every linear combination
`s • p + t • q` of two vectors `p q ∈ K⁷` lies on the affine cone over `S`, then `p` and `q`
are linearly dependent.  Hence `S ⊂ ℙ⁶` contains no line.

Proof idea (cf. `scripts/01_no_lines_groebner.py`, which also gives a Gröbner certificate):
the plane `⟨p, q⟩` is totally isotropic for `a²+b²-e²`, so by the Lagrange identity
`(pa qb - pb qa)² = (pa²+pb²)(qa²+qb²) - (pa qa + pb qb)² = pe² qe² - (pe qe)² = 0`;
likewise for the pairs `(a,c)` and `(b,c)`.  So the `(a,b,c)`-parts of `p, q` are dependent,
some nontrivial combination `r` has `ra = rb = rc = 0`, and then the equations force `r = 0`.
-/

@[expose] public section

namespace Cuboid

/-- A vector of `K⁷`, coordinates `(a,b,c,d,e,f,g)`. -/
structure P7 (K : Type*) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  g : K

variable {K : Type*} [Field K]

/-- `p` lies on the affine cone over `S`. -/
def P7.OnS (p : P7 K) : Prop := Cuboid.OnS p.a p.b p.c p.d p.e p.f p.g

/-- The linear combination `s • p + t • q`. -/
def P7.comb (s t : K) (p q : P7 K) : P7 K :=
  ⟨s * p.a + t * q.a, s * p.b + t * q.b, s * p.c + t * q.c, s * p.d + t * q.d,
    s * p.e + t * q.e, s * p.f + t * q.f, s * p.g + t * q.g⟩

/-- All coordinates vanish. -/
def P7.IsZero (p : P7 K) : Prop :=
  p.a = 0 ∧ p.b = 0 ∧ p.c = 0 ∧ p.d = 0 ∧ p.e = 0 ∧ p.f = 0 ∧ p.g = 0

/-- Polarisation: isotropy of `p`, `q`, `p + q` gives the bilinear relation. -/
theorem polar (h2 : (2 : K) ≠ 0) {x₁ y₁ z₁ x₂ y₂ z₂ : K} (h₁ : x₁ ^ 2 + y₁ ^ 2 = z₁ ^ 2)
    (h₂ : x₂ ^ 2 + y₂ ^ 2 = z₂ ^ 2) (h₃ : (x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2 = (z₁ + z₂) ^ 2) :
    x₁ * x₂ + y₁ * y₂ = z₁ * z₂ := by
  have h : 2 * (x₁ * x₂ + y₁ * y₂ - z₁ * z₂) = 0 := by linear_combination h₃ - h₁ - h₂
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h h2
  · linear_combination h

/-- Lagrange identity: on a totally isotropic plane of `x² + y² - z²` the `(x,y)`-minor vanishes. -/
theorem minor_eq_zero {x₁ y₁ z₁ x₂ y₂ z₂ : K} (h₁ : x₁ ^ 2 + y₁ ^ 2 = z₁ ^ 2)
    (h₂ : x₂ ^ 2 + y₂ ^ 2 = z₂ ^ 2) (hp : x₁ * x₂ + y₁ * y₂ = z₁ * z₂) :
    x₁ * y₂ - y₁ * x₂ = 0 := by
  have h : (x₁ * y₂ - y₁ * x₂) ^ 2 = 0 := by
    linear_combination (x₂ ^ 2 + y₂ ^ 2) * h₁ + z₁ ^ 2 * h₂ - (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) * hp
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h

/-- A point of the cone with `a = b = c = 0` is zero. -/
theorem isZero_of_abc {r : P7 K} (hr : r.OnS) (ha : r.a = 0) (hb : r.b = 0) (hc : r.c = 0) :
    r.IsZero := by
  obtain ⟨he, hf, hg, hd⟩ := hr
  simp only [ha, hb, hc] at he hf hg hd
  refine ⟨ha, hb, hc, ?_, ?_, ?_, ?_⟩ <;>
    apply pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
  · linear_combination -hd
  · linear_combination -he
  · linear_combination -hf
  · linear_combination -hg

/-- **No lines on `S`.**  If the whole plane spanned by `p, q` lies on the cone over `S`,
then `p, q` are linearly dependent. -/
theorem no_lines (h2 : (2 : K) ≠ 0) (p q : P7 K) (hL : ∀ s t : K, (P7.comb s t p q).OnS) :
    ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ (P7.comb s t p q).IsZero := by
  have h10 := hL 1 0
  have h01 := hL 0 1
  have h11 := hL 1 1
  simp only [P7.OnS, P7.comb, Cuboid.OnS, one_mul, zero_mul, add_zero, zero_add] at h10 h01 h11
  obtain ⟨pe, pf, pg, pd⟩ := h10
  obtain ⟨qe, qf, qg, qd⟩ := h01
  obtain ⟨se, sf, sg, -⟩ := h11
  -- vanishing of the three 2×2 minors of the (a,b,c)-parts
  have mab := minor_eq_zero pe qe (polar h2 pe qe se)
  have mac := minor_eq_zero pf qf (polar h2 pf qf sf)
  have mbc := minor_eq_zero pg qg (polar h2 pg qg sg)
  by_cases ha : p.a = 0
  · by_cases hb : p.b = 0
    · by_cases hc : p.c = 0
      · -- p itself is zero
        refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
        apply isZero_of_abc (hL 1 0) <;> simp [P7.comb, ha, hb, hc]
      · refine ⟨-q.c, p.c, Or.inr hc, ?_⟩
        apply isZero_of_abc (hL _ _) <;> simp only [P7.comb]
        · linear_combination -mac
        · linear_combination -mbc
        · ring
    · refine ⟨-q.b, p.b, Or.inr hb, ?_⟩
      apply isZero_of_abc (hL _ _) <;> simp only [P7.comb]
      · linear_combination -mab
      · ring
      · linear_combination mbc
  · refine ⟨-q.a, p.a, Or.inr ha, ?_⟩
    apply isZero_of_abc (hL _ _) <;> simp only [P7.comb]
    · ring
    · linear_combination mab
    · linear_combination mac

/-- Statement over `ℚ̄`-style fields of characteristic zero. -/
theorem no_lines_charZero [CharZero K] (p q : P7 K) (hL : ∀ s t : K, (P7.comb s t p q).OnS) :
    ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ (P7.comb s t p q).IsZero :=
  no_lines two_ne_zero p q hL

end Cuboid

end
