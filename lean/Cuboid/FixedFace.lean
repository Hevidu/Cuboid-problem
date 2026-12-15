module

public import Cuboid.Basic
public import Cuboid.RightTriangle

/-!
# Fixed-face curves `C_t ⊂ ℙ⁴` and their rank-0 elliptic quotients

Fix the face ratio `t = b/a`.  The remaining equations are the three quadrics in `(a:c:f:g:d)`
  `Q₁ = a² + c² - f²`, `Q₂ = t²a² + c² - g²`, `Q₃ = (1+t²)a² + c² - d²`.

* `fixedFace_smooth` : if `t(1-t²)(1+t²) ≠ 0` (and `2 ≠ 0`), every point of the cone over `C_t`
  at which all 3×3 minors of the Jacobian vanish is `0`; i.e. `C_t` is smooth.
  (`scripts/02_fixed_face_jacobian.py` shows the singular values are exactly `t ∈ {0, ±1, ±i}`
  and exhibits a singular point for each.)

* `no_cuboid_of_MW` : the reduction from a perfect cuboid to a rational point on
  `E_{P,E} : Y² = X (X + P²)(X + E²)`, where `P` is a leg and `E` the diagonal of the fixed face.
  If the rational points of `E_{P,E}` have `X ∈ {0, -P², -E², PE, -PE}` (this is what
  `rank E(ℚ) = 0`, `E(ℚ)_tors ≅ ℤ/4 × ℤ/2` gives, cf. `scripts/03_elliptic_quotients.py`) and `PE`
  is not a rational square, then no perfect cuboid has such a face.  For a Pythagorean face the
  non-square condition always holds (`pe_not_square`, via Fermat's right triangle theorem), so
  `no_cuboid_face` needs only the Mordell–Weil hypothesis.
  The Mordell–Weil input is an explicit **hypothesis** (`hMW`), computed with PARI/GP, and is
  not proved in Lean.
-/

@[expose] public section

namespace Cuboid

open Matrix

/-- Jacobian of `(Q₁, Q₂, Q₃)` with respect to `(a, c, f, g, d)`. -/
def jacFF {K : Type*} [CommRing K] (t a c f g d : K) : Matrix (Fin 3) (Fin 5) K :=
  !![2 * a, 2 * c, -2 * f, 0, 0;
     2 * t ^ 2 * a, 2 * c, 0, -2 * g, 0;
     2 * (1 + t ^ 2) * a, 2 * c, 0, 0, -2 * d]

section Smooth

variable {K : Type*} [Field K]

theorem minor_acf (t a c f g d : K) :
    ((jacFF t a c f g d).submatrix id (![0, 1, 2] : Fin 3 → Fin 5)).det = 8 * (a * c * f) := by
  simp [jacFF, Matrix.det_fin_three]; ring

theorem minor_acg (t a c f g d : K) :
    ((jacFF t a c f g d).submatrix id (![0, 1, 3] : Fin 3 → Fin 5)).det
      = (-8 * t ^ 2) * (a * c * g) := by
  simp [jacFF, Matrix.det_fin_three]; ring

theorem minor_afg (t a c f g d : K) :
    ((jacFF t a c f g d).submatrix id (![0, 2, 3] : Fin 3 → Fin 5)).det
      = (8 * (1 + t ^ 2)) * (a * f * g) := by
  simp [jacFF, Matrix.det_fin_three]; ring

theorem minor_cfg (t a c f g d : K) :
    ((jacFF t a c f g d).submatrix id (![1, 2, 3] : Fin 3 → Fin 5)).det = 8 * (c * f * g) := by
  simp [jacFF, Matrix.det_fin_three]; ring

private theorem sq_eq_zero {x : K} (h : x ^ 2 = 0) : x = 0 :=
  pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h

/-- **Smoothness of `C_t` for `t(1-t²)(1+t²) ≠ 0`.** -/
theorem fixedFace_smooth (h2 : (2 : K) ≠ 0) {t : K} (ht0 : t ≠ 0) (ht1 : 1 - t ^ 2 ≠ 0)
    (ht2 : 1 + t ^ 2 ≠ 0) {a c f g d : K} (h₁ : a ^ 2 + c ^ 2 = f ^ 2)
    (h₂ : t ^ 2 * a ^ 2 + c ^ 2 = g ^ 2) (h₃ : (1 + t ^ 2) * a ^ 2 + c ^ 2 = d ^ 2)
    (hsing : ∀ σ : Fin 3 → Fin 5, ((jacFF t a c f g d).submatrix id σ).det = 0) :
    a = 0 ∧ c = 0 ∧ f = 0 ∧ g = 0 ∧ d = 0 := by
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have pacf : a * c * f = 0 := by
    have := hsing ![0, 1, 2]; rw [minor_acf] at this
    exact (mul_eq_zero.1 this).resolve_left h8
  have pacg : a * c * g = 0 := by
    have := hsing ![0, 1, 3]; rw [minor_acg] at this
    exact (mul_eq_zero.1 this).resolve_left
      (mul_ne_zero (neg_ne_zero.2 h8) (pow_ne_zero 2 ht0))
  have pafg : a * f * g = 0 := by
    have := hsing ![0, 2, 3]; rw [minor_afg] at this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h8 ht2)
  have pcfg : c * f * g = 0 := by
    have := hsing ![1, 2, 3]; rw [minor_cfg] at this
    exact (mul_eq_zero.1 this).resolve_left h8
  by_cases ha : a = 0
  · subst ha
    by_cases hc : c = 0
    · subst hc
      refine ⟨rfl, rfl, sq_eq_zero ?_, sq_eq_zero ?_, sq_eq_zero ?_⟩
      · linear_combination -h₁
      · linear_combination -h₂
      · linear_combination -h₃
    · exfalso
      have hf : f ≠ 0 := by
        rintro rfl; exact hc (sq_eq_zero (by linear_combination h₁))
      have hg : g ≠ 0 := by
        rintro rfl; exact hc (sq_eq_zero (by linear_combination h₂))
      exact mul_ne_zero (mul_ne_zero hc hf) hg pcfg
  · exfalso
    by_cases hc : c = 0
    · subst hc
      have hf : f ≠ 0 := by
        rintro rfl; exact ha (sq_eq_zero (by linear_combination h₁))
      have hg : g ≠ 0 := by
        rintro rfl
        have : t ^ 2 * a ^ 2 = 0 := by linear_combination h₂
        exact ha (sq_eq_zero ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 ht0)))
      exact mul_ne_zero (mul_ne_zero ha hf) hg pafg
    · have hf : f = 0 := (mul_eq_zero.1 pacf).resolve_left (mul_ne_zero ha hc)
      have hg : g = 0 := (mul_eq_zero.1 pacg).resolve_left (mul_ne_zero ha hc)
      subst hf hg
      have : (1 - t ^ 2) * a ^ 2 = 0 := by linear_combination h₁ - h₂
      exact ha (sq_eq_zero ((mul_eq_zero.1 this).resolve_left ht1))

end Smooth

section Quotients

/-- A positive rational is not a square if the natural number `n` lies strictly between
consecutive squares. -/
theorem rat_sq_ne_nat {n m : ℕ} (hlo : m ^ 2 < n) (hhi : n < (m + 1) ^ 2) (w : ℚ) :
    w ^ 2 ≠ (n : ℚ) := by
  intro h
  have hsq : IsSquare (n : ℚ) := ⟨w, by rw [← h]; ring⟩
  obtain ⟨r, hr⟩ := Rat.isSquare_natCast_iff.mp hsq
  exact Nat.not_exists_sq' hlo hhi ⟨r, by rw [hr]; ring⟩

/-- **Reduction to an elliptic quotient.**  Let a face have leg `P·k` and diagonal `E·k`
(`k ≠ 0`), and let the third edge be `z ≠ 0`, with `z² + (Pk)² = F²` (the second face
diagonal) and `z² + (Ek)² = D²` (the space diagonal).  Then `X = (z/k)²`,
`Y = (z/k)(F/k)(D/k)` is a rational point of `Y² = X(X+P²)(X+E²)` with `X > 0`.  Under the
Mordell–Weil hypothesis `hMW` this is impossible when `PE` is not a square. -/
theorem no_cuboid_of_MW (P E : ℕ) (hns : ∀ w : ℚ, w ^ 2 ≠ (P : ℚ) * E)
    (hMW : ∀ X Y : ℚ, Y ^ 2 = X * (X + (P : ℚ) ^ 2) * (X + (E : ℚ) ^ 2) →
      X = 0 ∨ X = -(P : ℚ) ^ 2 ∨ X = -(E : ℚ) ^ 2 ∨ X = (P : ℚ) * E ∨ X = -((P : ℚ) * E))
    {k z F D : ℚ} (hk : k ≠ 0) (hz : z ≠ 0) (hF : z ^ 2 + ((P : ℚ) * k) ^ 2 = F ^ 2)
    (hD : z ^ 2 + ((E : ℚ) * k) ^ 2 = D ^ 2) : False := by
  set w := z / k with hw
  have hF' : (F / k) ^ 2 = w ^ 2 + (P : ℚ) ^ 2 := by
    rw [hw, div_pow, div_pow, ← hF]; field_simp
  have hD' : (D / k) ^ 2 = w ^ 2 + (E : ℚ) ^ 2 := by
    rw [hw, div_pow, div_pow, ← hD]; field_simp
  have hcurve : (w * (F / k) * (D / k)) ^ 2 = w ^ 2 * (w ^ 2 + (P : ℚ) ^ 2) * (w ^ 2 + (E : ℚ) ^ 2) := by
    rw [mul_pow, mul_pow, hF', hD']
  have hw0 : w ≠ 0 := div_ne_zero hz hk
  have hwpos : 0 < w ^ 2 := by positivity
  rcases hMW _ _ hcurve with h | h | h | h | h
  · exact absurd h hwpos.ne'
  · nlinarith [sq_nonneg (P : ℚ)]
  · nlinarith [sq_nonneg (E : ℚ)]
  · exact hns w h
  · have : (0 : ℚ) ≤ (P : ℚ) * E := by positivity
    linarith

/-- **Face reduction.**  If `w² + P²` and `w² + E²` are rational squares only for `w = 0`, and
`P² + Q² = E²`, then no perfect cuboid has an `(a,b)` face of shape `P : Q` (in either
orientation).  By the symmetry of the cuboid equations the same applies to the faces `(a,c)` and
`(b,c)`. -/
theorem no_cuboid_face_of (P Q E : ℕ) (hP : 0 < P) (hPQE : P ^ 2 + Q ^ 2 = E ^ 2)
    (hface : ∀ w F D : ℚ, w ^ 2 + (P : ℚ) ^ 2 = F ^ 2 → w ^ 2 + (E : ℚ) ^ 2 = D ^ 2 → w = 0)
    (C : PerfectCuboid) : Q * C.a ≠ P * C.b ∧ Q * C.b ≠ P * C.a := by
  obtain ⟨-, hf, hg, hd⟩ := C.onS
  have hP' : (P : ℚ) ≠ 0 := by positivity
  have hE : (E : ℚ) ^ 2 = (P : ℚ) ^ 2 + (Q : ℚ) ^ 2 := by exact_mod_cast hPQE.symm
  have ha : (C.a : ℚ) ≠ 0 := by have := C.a_pos; positivity
  have hb : (C.b : ℚ) ≠ 0 := by have := C.b_pos; positivity
  have hc : (C.c : ℚ) ≠ 0 := by have := C.c_pos; positivity
  constructor
  · intro h
    have h' : (Q : ℚ) * C.a = P * C.b := by exact_mod_cast h
    have := hface ((C.c : ℚ) * P / C.a) ((C.f : ℚ) * P / C.a) ((C.d : ℚ) * P / C.a)
      (by field_simp; linear_combination hf)
      (by field_simp
          linear_combination (P : ℚ) ^ 2 * hd + (C.a : ℚ) ^ 2 * hE + ((Q : ℚ) * C.a + P * C.b) * h')
    exact hc (by simpa [hP', ha] using this)
  · intro h
    have h' : (Q : ℚ) * C.b = P * C.a := by exact_mod_cast h
    have := hface ((C.c : ℚ) * P / C.b) ((C.g : ℚ) * P / C.b) ((C.d : ℚ) * P / C.b)
      (by field_simp; linear_combination hg)
      (by field_simp
          linear_combination (P : ℚ) ^ 2 * hd + (C.b : ℚ) ^ 2 * hE + ((Q : ℚ) * C.b + P * C.a) * h')
    exact hc (by simpa [hP', hb] using this)

/-- The Mordell–Weil hypothesis plus `PE ∉ ℚ²` gives the face hypothesis of `no_cuboid_face_of`. -/
theorem face_of_MW (P E : ℕ) (hns : ∀ w : ℚ, w ^ 2 ≠ (P : ℚ) * E)
    (hMW : ∀ X Y : ℚ, Y ^ 2 = X * (X + (P : ℚ) ^ 2) * (X + (E : ℚ) ^ 2) →
      X = 0 ∨ X = -(P : ℚ) ^ 2 ∨ X = -(E : ℚ) ^ 2 ∨ X = (P : ℚ) * E ∨ X = -((P : ℚ) * E))
    (w F D : ℚ) (hF : w ^ 2 + (P : ℚ) ^ 2 = F ^ 2) (hD : w ^ 2 + (E : ℚ) ^ 2 = D ^ 2) : w = 0 := by
  by_contra hw
  exact no_cuboid_of_MW P E hns hMW (k := 1) (z := w) (F := F) (D := D) one_ne_zero hw
    (by rw [mul_one]; exact hF) (by rw [mul_one]; exact hD)

/-- **Face corollary.**  Let `P, Q, E` be a Pythagorean triple (`P² + Q² = E²`) such that
the rational points of `Y² = X(X+P²)(X+E²)` have `X ∈ {0, -P², -E², ±PE}`.  (`PE` is never a
rational square, by `pe_not_square`.)  Then no perfect cuboid has an `(a,b)` face of shape `P : Q`
(in either orientation). -/
theorem no_cuboid_face (P Q E : ℕ) (hP : 0 < P) (hQ : 0 < Q) (hPQE : P ^ 2 + Q ^ 2 = E ^ 2)
    (hMW : ∀ X Y : ℚ, Y ^ 2 = X * (X + (P : ℚ) ^ 2) * (X + (E : ℚ) ^ 2) →
      X = 0 ∨ X = -(P : ℚ) ^ 2 ∨ X = -(E : ℚ) ^ 2 ∨ X = (P : ℚ) * E ∨ X = -((P : ℚ) * E))
    (C : PerfectCuboid) : Q * C.a ≠ P * C.b ∧ Q * C.b ≠ P * C.a :=
  no_cuboid_face_of P Q E hP hPQE (face_of_MW P E (pe_not_square hP hQ hPQE) hMW) C

/-- The Mordell–Weil hypothesis for `Y² = X(X+P²)(X+E²)` (rank 0, torsion `ℤ/4 × ℤ/2`). -/
def MWHyp (P E : ℚ) : Prop :=
  ∀ X Y : ℚ, Y ^ 2 = X * (X + P ^ 2) * (X + E ^ 2) →
    X = 0 ∨ X = -P ^ 2 ∨ X = -E ^ 2 ∨ X = P * E ∨ X = -(P * E)

/-- Face `44 : 117` (diagonal `125`); curve conductor 2145. -/
theorem no_cuboid_face_44_117 (hMW : MWHyp 44 125) (C : PerfectCuboid) :
    117 * C.a ≠ 44 * C.b ∧ 117 * C.b ≠ 44 * C.a :=
  no_cuboid_face 44 117 125 (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; exact hMW) C

/-- Face `240 : 252` (diagonal `348`), using the leg `252`; curve conductor 48720. -/
theorem no_cuboid_face_240_252 (hMW : MWHyp 252 348) (C : PerfectCuboid) :
    240 * C.a ≠ 252 * C.b ∧ 240 * C.b ≠ 252 * C.a :=
  no_cuboid_face 252 240 348 (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; exact hMW) C

/-- Face `140 : 480` (diagonal `500`), using the leg `140`; curve conductor 1680. -/
theorem no_cuboid_face_140_480 (hMW : MWHyp 140 500) (C : PerfectCuboid) :
    480 * C.a ≠ 140 * C.b ∧ 480 * C.b ≠ 140 * C.a :=
  no_cuboid_face 140 480 500 (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; exact hMW) C

/-- Face `85 : 132` (diagonal `157`), using the leg `132`; curve conductor 440385. -/
theorem no_cuboid_face_85_132 (hMW : MWHyp 132 157) (C : PerfectCuboid) :
    85 * C.a ≠ 132 * C.b ∧ 85 * C.b ≠ 132 * C.a :=
  no_cuboid_face 132 85 157 (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; exact hMW) C

end Quotients

end Cuboid

end
