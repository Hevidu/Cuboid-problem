module

public import Cuboid.FixedFace

/-!
# Target 3: an elementary descent for the face `3 : 4 : 5` (curve `E₄₅`, conductor 15)

The face problem for the leg `P = 4` and the diagonal `E = 5` asks for rational `w ≠ 0` with
`w² + 16` and `w² + 25` both squares.  This is the class-`(1,1)` 2-covering of
`E₄₅ : Y² = X (X + 16)(X + 25)` (`X = w²`).  We do the first descent step by hand, in Lean.

1. `face45_quartic` : `s = (F + w)/4` gives `w = 2(s² - 1)/s` and `(D s)² = (4s² + 1)(s² + 4)`.
   With `s = ±M/N` in lowest terms, `(4M² + N²)(M² + 4N²)` is a square, `M, N > 0`, `M ≠ N`.
2. `quartic_classes` : `gcd(4M²+N², M²+4N²) ∣ 15` (from `4y - x = 15N²`, `4x - y = 15M²`).
   A factor `3` forces `3 ∣ M, N` (squares mod 3).  So either
   * (I)  `4M² + N² = A²`, `M² + 4N² = B²`, or
   * (II) `4M² + N² = 5A²`, `M² + 4N² = 5B²`.
3. `classI_trivial` : (I) with `gcd(M, N) = 1` has one of `M, N` even (mod 8), and then gives a
   point of the face problem `t² + 1 = □`, `t² + 16 = □` for the isogenous curve
   `E₁₄ : Y² = X (X + 1)(X + 16)` (also conductor 15).

So the face `3 : 4` is reduced to two homogeneous spaces of `E₁₄`: the class-`(1,1)` covering
`F₁₄` (hypothesis `h14`) and the covering `D_II` (hypothesis `hII`).  These are the
remaining homogeneous spaces; see `progress.md`.  All algebra is checked in
`scripts/05_descent_E15.py`.
-/

@[expose] public section

namespace Cuboid

namespace Descent

/-- **Step 1.** A nontrivial point of the face problem for `(4, 5)` gives coprime positive
`M ≠ N` with `(4M² + N²)(M² + 4N²)` a perfect square. -/
theorem face45_quartic {w F D : ℚ} (hw : w ≠ 0) (hF : w ^ 2 + 16 = F ^ 2)
    (hD : w ^ 2 + 25 = D ^ 2) :
    ∃ M N r : ℕ, Nat.Coprime M N ∧ 0 < M ∧ 0 < N ∧ M ≠ N ∧
      (4 * M ^ 2 + N ^ 2) * (M ^ 2 + 4 * N ^ 2) = r ^ 2 := by
  set s : ℚ := (F + w) / 4 with hs
  have hws : w * s = 2 * (s ^ 2 - 1) := by rw [hs]; linear_combination (1 / 8 : ℚ) * hF
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0] at hws
    have : F = -w := by linarith
    rw [this] at hF; linarith
  have hs1 : s ^ 2 ≠ 1 := by
    intro h1; rw [h1, sub_self, mul_zero] at hws
    exact mul_ne_zero hw hs0 hws
  have key : (D * s) ^ 2 = (4 * s ^ 2 + 1) * (s ^ 2 + 4) := by
    linear_combination (-s ^ 2) * hD + (w * s + 2 * (s ^ 2 - 1)) * hws
  set M : ℕ := s.num.natAbs
  set N : ℕ := s.den
  have hN : (N : ℚ) ≠ 0 := by positivity
  have hM2 : (M : ℚ) ^ 2 = s ^ 2 * N ^ 2 := by
    have h1 : s * N = s.num := Rat.mul_den_eq_num s
    have h2 : (M : ℚ) = |(s.num : ℚ)| := by simp [M, Nat.cast_natAbs]
    rw [h2, sq_abs, ← h1]; ring
  obtain ⟨r, hr⟩ := nat_sq_of_rat_sq (n := (4 * M ^ 2 + N ^ 2) * (M ^ 2 + 4 * N ^ 2))
    (s := D * s * N ^ 2) (by push_cast; rw [hM2]; linear_combination (-(N : ℚ) ^ 4) * key)
  refine ⟨M, N, r, s.reduced, ?_, s.den_pos, ?_, hr⟩
  · exact Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hs0)
  · intro hMN
    apply hs1
    have : s ^ 2 * N ^ 2 = 1 * N ^ 2 := by rw [← hM2, hMN, one_mul]
    exact mul_right_cancel₀ (pow_ne_zero 2 hN) this

/-- In `ℕ`, coprime factors of a square are squares. -/
theorem sq_of_coprime_mul {x y r : ℕ} (h : Nat.Coprime x y) (hxy : x * y = r ^ 2) :
    ∃ a b : ℕ, x = a ^ 2 ∧ y = b ^ 2 := by
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) hxy
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr (Nat.Coprime.symm h))
    (by rw [mul_comm]; exact hxy)
  exact ⟨a, b, ha, hb⟩

/-- Squares mod 3: `3 ∣ 4M² + N²` forces `3 ∣ M` and `3 ∣ N`. -/
theorem three_dvd_of_dvd {M N : ℕ} (h : 3 ∣ 4 * M ^ 2 + N ^ 2) : 3 ∣ M ∧ 3 ∣ N := by
  have key : ∀ m, m < 3 → ∀ n, n < 3 → (4 * m ^ 2 + n ^ 2) % 3 = 0 → m = 0 ∧ n = 0 := by
    decide
  have h' : (4 * (M % 3) ^ 2 + (N % 3) ^ 2) % 3 = 0 := by
    have e : (4 * (M % 3) ^ 2 + (N % 3) ^ 2) % 3 = (4 * M ^ 2 + N ^ 2) % 3 := by
      simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    rw [e]; exact Nat.mod_eq_zero_of_dvd h
  obtain ⟨h1, h2⟩ := key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h'
  exact ⟨Nat.dvd_of_mod_eq_zero h1, Nat.dvd_of_mod_eq_zero h2⟩

/-- **Step 2.** The two surviving classes. -/
theorem quartic_classes {M N r : ℕ} (hcop : Nat.Coprime M N)
    (h : (4 * M ^ 2 + N ^ 2) * (M ^ 2 + 4 * N ^ 2) = r ^ 2) :
    (∃ A B : ℕ, 4 * M ^ 2 + N ^ 2 = A ^ 2 ∧ M ^ 2 + 4 * N ^ 2 = B ^ 2) ∨
    (∃ A B : ℕ, 4 * M ^ 2 + N ^ 2 = 5 * A ^ 2 ∧ M ^ 2 + 4 * N ^ 2 = 5 * B ^ 2) := by
  set x := 4 * M ^ 2 + N ^ 2 with hx
  set y := M ^ 2 + 4 * N ^ 2 with hy
  set g := Nat.gcd x y with hg
  have hgx : g ∣ x := Nat.gcd_dvd_left x y
  have hgy : g ∣ y := Nat.gcd_dvd_right x y
  have hg15 : g ∣ 15 := by
    have h1 : g ∣ 15 * N ^ 2 :=
      (Nat.dvd_add_right hgx).mp (by rw [show x + 15 * N ^ 2 = 4 * y by omega]; exact hgy.mul_left 4)
    have h2 : g ∣ 15 * M ^ 2 :=
      (Nat.dvd_add_right hgy).mp (by rw [show y + 15 * M ^ 2 = 4 * x by omega]; exact hgx.mul_left 4)
    have h3 : Nat.gcd (15 * M ^ 2) (15 * N ^ 2) = 15 := by
      rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one (Nat.Coprime.pow 2 2 hcop), mul_one]
    rw [← h3]; exact Nat.dvd_gcd h2 h1
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg15 (by norm_num)
  have hg3 : ¬ 3 ∣ g := by
    intro h3
    obtain ⟨hM, hN⟩ := three_dvd_of_dvd (h3.trans hgx)
    have := Nat.dvd_gcd hM hN
    rw [hcop.gcd_eq_one] at this
    omega
  have hgcases : g = 1 ∨ g = 5 := by
    have hmem : g ∈ Nat.divisors 15 := Nat.mem_divisors.mpr ⟨hg15, by norm_num⟩
    have : Nat.divisors 15 = {1, 3, 5, 15} := by decide
    rw [this] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact Or.inl h
    · exfalso; apply hg3; rw [h]
    · exact Or.inr h
    · exfalso; apply hg3; rw [h]; norm_num
  obtain ⟨x', hx'⟩ := hgx
  obtain ⟨y', hy'⟩ := hgy
  have hcop' : Nat.Coprime x' y' := by
    have := Nat.coprime_div_gcd_div_gcd (m := x) (n := y) hg0
    rwa [← hg, hx', hy', Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  have hgr : g ∣ r := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← h, hx', hy']
    exact Dvd.intro (x' * y') (by ring)
  obtain ⟨r', hr'⟩ := hgr
  have hxy' : x' * y' = r' ^ 2 := by
    have : g ^ 2 * (x' * y') = g ^ 2 * r' ^ 2 := by
      rw [hx', hy', hr'] at h; linear_combination h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  obtain ⟨a, b, ha, hb⟩ := sq_of_coprime_mul hcop' hxy'
  rcases hgcases with h1 | h5
  · left; exact ⟨a, b, by rw [hx', h1, ha, one_mul], by rw [hy', h1, hb, one_mul]⟩
  · right; exact ⟨a, b, by rw [hx', h5, ha], by rw [hy', h5, hb]⟩

/-- `4M² + N² = A²` is impossible with `M, N` both odd (`5` is not a square mod 8). -/
theorem not_both_odd {M N A : ℕ} (hM : M % 2 = 1) (hN : N % 2 = 1)
    (h : 4 * M ^ 2 + N ^ 2 = A ^ 2) : False := by
  have key : ∀ m, m < 8 → ∀ n, n < 8 → ∀ a, a < 8 → m % 2 = 1 → n % 2 = 1 →
      (4 * m ^ 2 + n ^ 2) % 8 ≠ a ^ 2 % 8 := by decide
  apply key (M % 8) (Nat.mod_lt _ (by norm_num)) (N % 8) (Nat.mod_lt _ (by norm_num))
    (A % 8) (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)
  have e1 : (4 * (M % 8) ^ 2 + (N % 8) ^ 2) % 8 = (4 * M ^ 2 + N ^ 2) % 8 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have e2 : (A % 8) ^ 2 % 8 = A ^ 2 % 8 := by simp [Nat.pow_mod]
  rw [e1, e2, h]

/-- **Step 3.** Class (I) reduces to the face problem of `E₁₄ : Y² = X(X+1)(X+16)`. -/
theorem classI_trivial
    (h14 : ∀ t F D : ℚ, t ^ 2 + 1 = F ^ 2 → t ^ 2 + 16 = D ^ 2 → t = 0)
    {M N A B : ℕ} (hcop : Nat.Coprime M N) (hA : 4 * M ^ 2 + N ^ 2 = A ^ 2)
    (hB : M ^ 2 + 4 * N ^ 2 = B ^ 2) : M = 0 ∨ N = 0 := by
  rcases Nat.even_or_odd M with ⟨M', hM'⟩ | hMo
  · -- M = 2M' : t = N / M'
    left
    by_contra hM0
    have hM'0 : (M' : ℚ) ≠ 0 := by
      have : M' ≠ 0 := by omega
      exact_mod_cast this
    have hN0 : N ≠ 0 := by
      intro hN0; rw [hN0, Nat.coprime_zero_right] at hcop; omega
    have hAq : (A : ℚ) ^ 2 = 16 * (M' : ℚ) ^ 2 + (N : ℚ) ^ 2 := by
      have : A ^ 2 = 16 * M' ^ 2 + N ^ 2 := by rw [← hA, hM']; ring
      exact_mod_cast this
    have hBq : (B : ℚ) ^ 2 = 4 * (M' : ℚ) ^ 2 + 4 * (N : ℚ) ^ 2 := by
      have : B ^ 2 = 4 * M' ^ 2 + 4 * N ^ 2 := by rw [← hB, hM']; ring
      exact_mod_cast this
    have := h14 ((N : ℚ) / M') ((B : ℚ) / (2 * M')) ((A : ℚ) / M')
      (by field_simp; linear_combination -hBq) (by field_simp; linear_combination -hAq)
    exact hN0 (by exact_mod_cast (div_eq_zero_iff.mp this).resolve_right hM'0)
  · rcases Nat.even_or_odd N with ⟨N', hN'⟩ | hNo
    · -- N = 2N' : t = M / N'
      right
      by_contra hN0
      have hN'0 : (N' : ℚ) ≠ 0 := by
        have : N' ≠ 0 := by omega
        exact_mod_cast this
      have hM0 : M ≠ 0 := by
        intro hM0; rw [hM0, Nat.coprime_zero_left] at hcop; omega
      have hAq : (A : ℚ) ^ 2 = 4 * (M : ℚ) ^ 2 + 4 * (N' : ℚ) ^ 2 := by
        have : A ^ 2 = 4 * M ^ 2 + 4 * N' ^ 2 := by rw [← hA, hN']; ring
        exact_mod_cast this
      have hBq : (B : ℚ) ^ 2 = (M : ℚ) ^ 2 + 16 * (N' : ℚ) ^ 2 := by
        have : B ^ 2 = M ^ 2 + 16 * N' ^ 2 := by rw [← hB, hN']; ring
        exact_mod_cast this
      have := h14 ((M : ℚ) / N') ((A : ℚ) / (2 * N')) ((B : ℚ) / N')
        (by field_simp; linear_combination -hAq) (by field_simp; linear_combination -hBq)
      exact hM0 (by exact_mod_cast (div_eq_zero_iff.mp this).resolve_right hN'0)
    · exact (not_both_odd (Nat.odd_iff.mp hMo) (Nat.odd_iff.mp hNo) hA).elim

/-- **Descent theorem for the face `(4, 5)`.**  If the face problem of the isogenous curve `E₁₄`
has only `t = 0` (`h14`) and the homogeneous space `D_II` has only the points `M = N` (`hII`), then
`w² + 16` and `w² + 25` are both rational squares only for `w = 0`. -/
theorem face45_of_descent
    (h14 : ∀ t F D : ℚ, t ^ 2 + 1 = F ^ 2 → t ^ 2 + 16 = D ^ 2 → t = 0)
    (hII : ∀ M N A B : ℕ, Nat.Coprime M N → 4 * M ^ 2 + N ^ 2 = 5 * A ^ 2 →
      M ^ 2 + 4 * N ^ 2 = 5 * B ^ 2 → M = N)
    (w F D : ℚ) (hF : w ^ 2 + 16 = F ^ 2) (hD : w ^ 2 + 25 = D ^ 2) : w = 0 := by
  by_contra hw
  obtain ⟨M, N, r, hcop, hM, hN, hMN, hr⟩ := face45_quartic hw hF hD
  rcases quartic_classes hcop hr with ⟨A, B, hA, hB⟩ | ⟨A, B, hA, hB⟩
  · rcases classI_trivial h14 hcop hA hB with h | h <;> omega
  · exact hMN (hII M N A B hcop hA hB)

/-- **Face `3 : 4 : 5` (leg 4), conditional on the two homogeneous spaces of `E₁₄`.** -/
theorem no_cuboid_face_3_4_of_descent
    (h14 : ∀ t F D : ℚ, t ^ 2 + 1 = F ^ 2 → t ^ 2 + 16 = D ^ 2 → t = 0)
    (hII : ∀ M N A B : ℕ, Nat.Coprime M N → 4 * M ^ 2 + N ^ 2 = 5 * A ^ 2 →
      M ^ 2 + 4 * N ^ 2 = 5 * B ^ 2 → M = N)
    (C : PerfectCuboid) : 3 * C.a ≠ 4 * C.b ∧ 3 * C.b ≠ 4 * C.a :=
  no_cuboid_face_of 4 3 5 (by norm_num) (by norm_num)
    (fun w F D hF hD => face45_of_descent h14 hII w F D (by push_cast at hF; linear_combination hF)
      (by push_cast at hD; linear_combination hD)) C

/-- `h14` follows from the Mordell–Weil hypothesis for `E₁₄` (rank 0, torsion `ℤ/4 × ℤ/2`):
the torsion point `X = 4 = 2²` would need `2² + 1 = 5` to be a square. -/
theorem h14_of_MW (hMW : MWHyp 1 4) (t F D : ℚ) (hF : t ^ 2 + 1 = F ^ 2)
    (hD : t ^ 2 + 16 = D ^ 2) : t = 0 := by
  have hcurve : (t * F * D) ^ 2 = t ^ 2 * (t ^ 2 + 1 ^ 2) * (t ^ 2 + 4 ^ 2) := by
    rw [mul_pow, mul_pow, ← hF, ← hD]; ring
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  rcases hMW _ _ hcurve with h | h | h | h | h
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  · nlinarith
  · nlinarith
  · exfalso
    have : F ^ 2 = 5 := by rw [← hF]; linarith
    obtain ⟨r, hr⟩ := Rat.isSquare_natCast_iff.mp (⟨F, by rw [← sq, this]; norm_num⟩ :
      IsSquare ((5 : ℕ) : ℚ))
    have : r ≤ 2 := by nlinarith
    interval_cases r <;> omega
  · nlinarith

end Descent

end Cuboid

end
