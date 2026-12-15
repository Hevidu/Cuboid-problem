module

public import Mathlib

/-!
# Fermat's right triangle theorem: `x⁴ - y⁴ = z²` has no solutions with `y z ≠ 0`

Mathlib proves `a⁴ + b⁴ ≠ c²` (`not_fermat_42`), which lives on a different elliptic curve
(conductor 64), so it does not give this result. We prove `x⁴ - y⁴ = z²` by an infinite descent
on `|x|`, following the structure of Mathlib's `Fermat42`.

For a minimal solution with `gcd(x, y) = 1`, `(y², z, x²)` is a primitive Pythagorean triple.
* `y` odd: `y² = m² - n²`, `x² = m² + n²`, so `m⁴ - n⁴ = (xy)²` with `m < x`.
* `y` even: `y² = 2mn`, `x² = m² + n²`. Then `{m, n} = {2s², t²}`, so `x² = t⁴ + 4s⁴`.
  Classifying `(t², 2s², x)` gives `t² = α⁴ - β⁴` with `|α| < x` (`descent_aux`).
-/

@[expose] public section

namespace Cuboid

namespace FRT

/-- A nontrivial solution of `x⁴ - y⁴ = z²`. -/
def Sol (x y z : ℤ) : Prop := y ≠ 0 ∧ z ≠ 0 ∧ x ^ 4 - y ^ 4 = z ^ 2

/-- A solution with minimal `|x|`. -/
def Minimal (x y z : ℤ) : Prop := Sol x y z ∧ ∀ x1 y1 z1 : ℤ, Sol x1 y1 z1 → x.natAbs ≤ x1.natAbs

theorem ne_zero_x {x y z : ℤ} (h : Sol x y z) : x ≠ 0 := by
  rintro rfl
  obtain ⟨hy, -, heq⟩ := h
  have : 0 < y ^ 4 := by positivity
  nlinarith [sq_nonneg z]

theorem exists_minimal {x y z : ℤ} (h : Sol x y z) : ∃ x0 y0 z0, Minimal x0 y0 z0 := by
  classical
  let S : Set ℕ := { n | ∃ s : ℤ × ℤ × ℤ, Sol s.1 s.2.1 s.2.2 ∧ n = Int.natAbs s.1 }
  have S_nonempty : S.Nonempty := ⟨x.natAbs, ⟨(x, y, z), h, rfl⟩⟩
  obtain ⟨s0, hs0, hs1⟩ := Nat.find_spec S_nonempty
  refine ⟨s0.1, s0.2.1, s0.2.2, hs0, fun x1 y1 z1 h1 => ?_⟩
  rw [← hs1]
  exact Nat.find_min' S_nonempty ⟨(x1, y1, z1), h1, rfl⟩

theorem coprime_of_minimal {x y z : ℤ} (h : Minimal x y z) : Int.gcd x y = 1 := by
  by_contra hxy
  obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hxy
  obtain ⟨x1, rfl⟩ := Int.natCast_dvd.mpr hpx
  obtain ⟨y1, rfl⟩ := Int.natCast_dvd.mpr hpy
  obtain ⟨hy, hz, heq⟩ := h.1
  have hpz : (p : ℤ) ^ 2 ∣ z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← heq]
    exact Dvd.intro (x1 ^ 4 - y1 ^ 4) (by ring)
  obtain ⟨z1, rfl⟩ := hpz
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hf : Sol x1 y1 z1 := by
    refine ⟨right_ne_zero_of_mul hy, right_ne_zero_of_mul hz, ?_⟩
    apply (mul_right_inj' (pow_ne_zero 4 hp0)).mp
    linear_combination heq
  have hx1 : x1 ≠ 0 := ne_zero_x hf
  apply Nat.le_lt_asymm (h.2 _ _ _ hf)
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact lt_mul_of_one_lt_left (Int.natAbs_pos.2 hx1) hp.one_lt

/-- Second descent step: from `x² = t⁴ + 4 s⁴` (primitive, `t` odd) get a smaller solution. -/
theorem descent_aux {x t s : ℤ} (hx : 0 < x) (hs : s ≠ 0) (ht : t ^ 2 % 2 = 1)
    (hg : Int.gcd (t ^ 2) (2 * s ^ 2) = 1) (h : x ^ 2 = t ^ 4 + 4 * s ^ 4) :
    ∃ a b c, Sol a b c ∧ a.natAbs < x.natAbs := by
  have hpt : PythagoreanTriple (t ^ 2) (2 * s ^ 2) x := by
    delta PythagoreanTriple; linear_combination -h
  obtain ⟨p, q, h1, h2, h3, h4, -, h6⟩ := hpt.coprime_classification' hg ht hx
  have hpq : p * q = s ^ 2 := by linarith
  have hs2 : 0 < s ^ 2 := by positivity
  have hp : 0 < p := by
    rcases h6.lt_or_eq with h | h
    · exact h
    · rw [← h] at hpq; linarith
  have hq : 0 < q := by
    by_contra hq; push Not at hq
    nlinarith
  obtain ⟨α, hα⟩ := Int.sq_of_gcd_eq_one h4 hpq
  replace hα : p = α ^ 2 := by
    rcases hα with hα | hα
    · exact hα
    · nlinarith [sq_nonneg α]
  rw [mul_comm] at hpq
  obtain ⟨β, hβ⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact h4) hpq
  replace hβ : q = β ^ 2 := by
    rcases hβ with hβ | hβ
    · exact hβ
    · nlinarith [sq_nonneg β]
  refine ⟨α, β, t, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro rfl; simp at hβ; linarith
  · rintro rfl; simp at ht
  · rw [h1, hα, hβ]; ring
  · have key : (α.natAbs : ℤ) < (x.natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg hx.le]
      calc (α.natAbs : ℤ) ≤ α ^ 2 := Int.natAbs_le_self_sq α
        _ = p := hα.symm
        _ < x := by rw [h3]; nlinarith
    exact_mod_cast key

theorem not_minimal {x y z : ℤ} (h : Minimal x y z) (hx : 0 < x) : False := by
  have hcop : Int.gcd x y = 1 := coprime_of_minimal h
  obtain ⟨⟨hy, hz0, heq⟩, hmin⟩ := h
  have hyz : Int.gcd (y ^ 2) z = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    have h1 : IsCoprime (y ^ 4) (x ^ 4) :=
      (IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr hcop)).symm
    have h2 : IsCoprime (y ^ 4) (x ^ 4 + y ^ 4 * (-1)) := h1.add_mul_left_right (-1)
    have h3 : IsCoprime ((y ^ 2) ^ 2) (z ^ 2) := by
      rw [← heq]; convert h2 using 1 <;> ring
    exact (IsCoprime.pow_iff two_pos two_pos).mp h3
  have hx2 : 0 < x ^ 2 := by positivity
  rcases Int.emod_two_eq_zero_or_one y with hpar | hpar
  · -- y even
    have hzodd : z % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one z with hz2 | hz2
      · exfalso
        have h2 : (2 : ℤ) ∣ (Int.gcd (y ^ 2) z : ℤ) :=
          Int.dvd_coe_gcd (dvd_pow (Int.dvd_of_emod_eq_zero hpar) two_ne_zero)
            (Int.dvd_of_emod_eq_zero hz2)
        rw [hyz] at h2; revert h2; decide
      · exact hz2
    have hpt : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
      delta PythagoreanTriple; linear_combination -heq
    obtain ⟨m, n, h1, h2, h3, h4, h5, h6⟩ :=
      hpt.coprime_classification' (by rw [Int.gcd_comm]; exact hyz) hzodd hx2
    obtain ⟨w, rfl⟩ := Int.dvd_of_emod_eq_zero hpar
    have hw : w ≠ 0 := by rintro rfl; simp at hy
    have hmn : m * n = 2 * w ^ 2 := by linarith
    have hw2 : 0 < w ^ 2 := by positivity
    have hm : 0 < m := by
      rcases h6.lt_or_eq with h | h
      · exact h
      · rw [← h] at hmn; linarith
    have hn : 0 < n := by
      by_contra hn; push Not at hn; nlinarith
    rcases h5 with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩
    · -- m = 2 m', m' = s², n = t², x² = t⁴ + 4 s⁴
      obtain ⟨m', rfl⟩ := Int.dvd_of_emod_eq_zero hm2
      have hm'n : m' * n = w ^ 2 := by linarith
      have hg' : Int.gcd m' n = 1 := by
        apply Int.isCoprime_iff_gcd_eq_one.mp
        exact (Int.isCoprime_iff_gcd_eq_one.mpr h4).of_mul_left_right
      have hm' : 0 < m' := by linarith
      obtain ⟨s, hs⟩ := Int.sq_of_gcd_eq_one hg' hm'n
      replace hs : m' = s ^ 2 := by
        rcases hs with hs | hs
        · exact hs
        · nlinarith [sq_nonneg s]
      rw [mul_comm] at hm'n
      obtain ⟨t, ht⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact hg') hm'n
      replace ht : n = t ^ 2 := by
        rcases ht with ht | ht
        · exact ht
        · nlinarith [sq_nonneg t]
      have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
      obtain ⟨a, b, c, habc, hlt⟩ := descent_aux (x := x) (t := t) (s := s) hx hs0
        (by rw [← ht]; exact hn2) (by rw [← ht, ← hs, Int.gcd_comm]; exact h4)
        (by rw [h3, hs, ht]; ring)
      exact Nat.lt_le_asymm hlt (hmin a b c habc)
    · -- n = 2 n', m = s², n' = t², x² = s⁴ + 4 t⁴
      obtain ⟨n', rfl⟩ := Int.dvd_of_emod_eq_zero hn2
      have hmn' : m * n' = w ^ 2 := by linarith
      have hg' : Int.gcd m n' = 1 := by
        apply Int.isCoprime_iff_gcd_eq_one.mp
        exact (Int.isCoprime_iff_gcd_eq_one.mpr h4).of_mul_right_right
      have hn' : 0 < n' := by linarith
      obtain ⟨s, hs⟩ := Int.sq_of_gcd_eq_one hg' hmn'
      replace hs : m = s ^ 2 := by
        rcases hs with hs | hs
        · exact hs
        · nlinarith [sq_nonneg s]
      rw [mul_comm] at hmn'
      obtain ⟨t, ht⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact hg') hmn'
      replace ht : n' = t ^ 2 := by
        rcases ht with ht | ht
        · exact ht
        · nlinarith [sq_nonneg t]
      have ht0 : t ≠ 0 := by rintro rfl; simp at ht; linarith
      obtain ⟨a, b, c, habc, hlt⟩ := descent_aux (x := x) (t := s) (s := t) hx ht0
        (by rw [← hs]; exact hm2) (by rw [← hs, ← ht]; exact h4)
        (by rw [h3, hs, ht]; ring)
      exact Nat.lt_le_asymm hlt (hmin a b c habc)
  · -- y odd: y² = m² - n², x² = m² + n², new solution (m, n, x y)
    have hy2 : y ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hpar]; decide
    have hpt : PythagoreanTriple (y ^ 2) z (x ^ 2) := by
      delta PythagoreanTriple; linear_combination -heq
    obtain ⟨m, n, h1, h2, h3, -, -, h6⟩ := hpt.coprime_classification' hyz hy2 hx2
    have hn : n ≠ 0 := by rintro rfl; simp at h2; exact hz0 h2
    have hsol : Sol m n (x * y) := by
      refine ⟨hn, mul_ne_zero hx.ne' hy, ?_⟩
      linear_combination (-(m ^ 2 + n ^ 2)) * h1 - y ^ 2 * h3
    have hlt : m.natAbs < x.natAbs := by
      have key : (m.natAbs : ℤ) < (x.natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg hx.le, Int.natAbs_of_nonneg h6]
        have : m ^ 2 < x ^ 2 := by rw [h3]; have := pow_pos (abs_pos.2 hn) 2; nlinarith [sq_abs n]
        nlinarith
      exact_mod_cast key
    exact Nat.lt_le_asymm hlt (hmin m n (x * y) hsol)

/-- **Fermat's right triangle theorem.** `x⁴ - y⁴ = z²` forces `y = 0` or `z = 0`. -/
theorem not_fermat_right_triangle {x y z : ℤ} (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro h
  obtain ⟨x0, y0, z0, hm⟩ := exists_minimal ⟨hy, hz, h⟩
  have hx0 : x0 ≠ 0 := ne_zero_x hm.1
  have e1 : ((x0.natAbs : ℤ)) ^ 4 = x0 ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Int.natAbs_sq, ← pow_mul]
  have hm' : Minimal (x0.natAbs : ℤ) y0 z0 := by
    refine ⟨⟨hm.1.1, hm.1.2.1, by rw [e1]; exact hm.1.2.2⟩, fun a b c hs => ?_⟩
    simpa [Int.natAbs_abs] using hm.2 a b c hs
  exact not_minimal hm' (by exact_mod_cast Int.natAbs_pos.mpr hx0)

end FRT

end Cuboid

namespace Cuboid

/-- **Primitive case.** If `p² + q² = e²` with `gcd(p, q) = 1`, `p, e > 0`, `q ≠ 0`, then
`p·e` is not a square: otherwise `p = u²`, `e = v²` (as `gcd(p, e) = 1`) and
`v⁴ - u⁴ = q²`, contradicting Fermat's right triangle theorem. -/
theorem pe_not_square_prim {p q e : ℤ} (hp : 0 < p) (hq : q ≠ 0) (he : 0 < e)
    (h : p ^ 2 + q ^ 2 = e ^ 2) (hcop : Int.gcd p q = 1) : ¬ ∃ s, p * e = s ^ 2 := by
  rintro ⟨s, hs⟩
  have hpe : Int.gcd p e = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    have h1 : IsCoprime p (q ^ 2) := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow_right
    have h2 : IsCoprime p (q ^ 2 + p * p) := h1.add_mul_left_right p
    have h3 : IsCoprime p (e ^ 2) := by rw [← h]; convert h2 using 1; ring
    exact IsCoprime.of_isCoprime_of_dvd_right h3 (dvd_pow_self e two_ne_zero)
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one hpe hs
  replace hu : p = u ^ 2 := by
    rcases hu with hu | hu
    · exact hu
    · nlinarith [sq_nonneg u]
  rw [mul_comm] at hs
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact hpe) hs
  replace hv : e = v ^ 2 := by
    rcases hv with hv | hv
    · exact hv
    · nlinarith [sq_nonneg v]
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; omega
  exact FRT.not_fermat_right_triangle (x := v) hu0 hq (by rw [hu, hv] at h; linear_combination -h)

/-- **`pe_not_square`.** For any Pythagorean triple `P² + Q² = E²` of positive integers
(primitive or not), `P·E` is not the square of a rational number. -/
theorem pe_not_square {P Q E : ℕ} (hP : 0 < P) (hQ : 0 < Q) (h : P ^ 2 + Q ^ 2 = E ^ 2)
    (w : ℚ) : w ^ 2 ≠ (P : ℚ) * E := by
  intro hw
  have hsq : IsSquare ((P * E : ℕ) : ℚ) := ⟨w, by push_cast; rw [← hw]; ring⟩
  obtain ⟨r, hr⟩ := Rat.isSquare_natCast_iff.mp hsq
  obtain ⟨p, q, hpq, hPg, hQg⟩ := Nat.exists_coprime P Q
  set g := Nat.gcd P Q with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left Q hP
  have hgE : g ∣ E := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← h, hPg, hQg]
    exact Dvd.intro (p ^ 2 + q ^ 2) (by ring)
  obtain ⟨e, rfl⟩ := hgE
  have hpqe : p ^ 2 + q ^ 2 = e ^ 2 := by
    have : g ^ 2 * (p ^ 2 + q ^ 2) = g ^ 2 * e ^ 2 := by
      rw [hPg, hQg] at h; linear_combination h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hgr : g ∣ r := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero]
    exact Dvd.intro (p * e) (by rw [sq r, ← hr, hPg]; ring)
  obtain ⟨s, rfl⟩ := hgr
  have hpes : p * e = s * s := by
    have : g * g * (p * e) = g * g * (s * s) := by rw [hPg] at hr; linear_combination hr
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hp : 0 < p := by rcases Nat.eq_zero_or_pos p with h0 | h0
                        · rw [h0] at hPg; omega
                        · exact h0
  have hq : 0 < q := by rcases Nat.eq_zero_or_pos q with h0 | h0
                        · rw [h0] at hQg; omega
                        · exact h0
  have he : 0 < e := by nlinarith
  apply pe_not_square_prim (p := (p : ℤ)) (q := (q : ℤ)) (e := (e : ℤ)) (by exact_mod_cast hp)
    (by exact_mod_cast hq.ne') (by exact_mod_cast he) (by exact_mod_cast hpqe)
    (by rw [Int.gcd_natCast_natCast]; exact hpq)
  exact ⟨s, by rw [sq]; exact_mod_cast hpes⟩

end Cuboid

end
