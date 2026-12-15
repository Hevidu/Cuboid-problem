module

public import Cuboid.Basic

/-!
# Infinite one-parameter families of Euler bricks on the K3 surface `K`

`K : a² + b² = e², a² + c² = f², b² + c² = g²` (dropping `d² = a² + b² + c²`).

* **Saunderson's family** (Pythagorean triple `(m² - n², 2mn, m² + n²)`):
  `A = u(4v² - w²)`, `B = v(4u² - w²)`, `C = 4uvw`.
  `saunderson_euler`, and `saunderson_diag` : `A² + B² + C² = (m² + n²)² · (X⁴ + 72X²Y² + 16Y⁴)` with
  `X = m² - n²`, `Y = mn`.
* **The dual family** `ι(A, B, C) = (BC, AC, AB)`, where `ι : (a,b,c) ↦ (bc, ac, ab)` is the
  involution of `K`.  `dual_diag` : the diagonal condition becomes
  `(2mn(m² - n²))² · (U⁴ + 4V⁴)(17U⁴ - 16U²V² + 4V⁴)` with `U = m² + n²`, `V = m² + 2mn - n²`.

`scripts/06_k3_families.py` shows that both diagonal curves (genus 3 and genus 7) have a rank-0
elliptic quotient of conductor 80.  Here we prove in Lean that **the families contain no perfect
cuboid**, conditional on explicit statements about those rank-0 quotients:
* `QuarticS` : `X⁴ + 72X²Y² + 16Y⁴ = Z²` forces `XY = 0`; it follows (`quarticS_of_MW`) from the
  Mordell–Weil statement `MWS` for `E_S : y² = x(x² + 72x + 16)` (rank 0, `E_S(ℚ) ≅ ℤ/4`).
* `QuarticD` : the rational points of `Y² = (v² + 4)(17v² - 16v + 4)` have `v ∈ {0, 1}`
  (rank-0 Jacobian with `#E(ℚ) = 4` and the four points `v = 0, 1`).
-/

@[expose] public section

namespace Cuboid

namespace Families

/-- Saunderson's brick, edge `A`. -/
def sA (m n : ℤ) : ℤ := (m ^ 2 - n ^ 2) * (4 * (2 * m * n) ^ 2 - (m ^ 2 + n ^ 2) ^ 2)
/-- Saunderson's brick, edge `B`. -/
def sB (m n : ℤ) : ℤ := (2 * m * n) * (4 * (m ^ 2 - n ^ 2) ^ 2 - (m ^ 2 + n ^ 2) ^ 2)
/-- Saunderson's brick, edge `C`. -/
def sC (m n : ℤ) : ℤ := 4 * (m ^ 2 - n ^ 2) * (2 * m * n) * (m ^ 2 + n ^ 2)

/-- Saunderson's bricks are Euler bricks. -/
theorem saunderson_euler (m n : ℤ) :
    sA m n ^ 2 + sB m n ^ 2 = ((m ^ 2 + n ^ 2) ^ 3) ^ 2 ∧
    sA m n ^ 2 + sC m n ^ 2 = ((m ^ 2 - n ^ 2) * (m ^ 4 + 18 * m ^ 2 * n ^ 2 + n ^ 4)) ^ 2 ∧
    sB m n ^ 2 + sC m n ^ 2 = ((2 * m * n) * (5 * m ^ 4 - 6 * m ^ 2 * n ^ 2 + 5 * n ^ 4)) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sA, sB, sC] <;> ring

/-- The space diagonal of Saunderson's brick. -/
theorem saunderson_diag (m n : ℤ) :
    sA m n ^ 2 + sB m n ^ 2 + sC m n ^ 2 = (m ^ 2 + n ^ 2) ^ 2 *
      ((m ^ 2 - n ^ 2) ^ 4 + 72 * (m ^ 2 - n ^ 2) ^ 2 * (m * n) ^ 2 + 16 * (m * n) ^ 4) := by
  simp only [sA, sB, sC]; ring

/-- The quartic `X⁴ + 72X²Y² + 16Y⁴ = Z²` has only the trivial solutions. -/
def QuarticS : Prop :=
  ∀ X Y Z : ℤ, X ^ 4 + 72 * X ^ 2 * Y ^ 2 + 16 * Y ^ 4 = Z ^ 2 → X = 0 ∨ Y = 0

/-- Mordell–Weil statement for `E_S : y² = x(x² + 72x + 16)` (conductor 80): `E_S(ℚ) = ℤ/4`, with
affine points `(0, 0)` and `(-4, ±32)`. -/
def MWS : Prop := ∀ x y : ℚ, y ^ 2 = x * (x ^ 2 + 72 * x + 16) → x = 0 ∨ x = -4

theorem quarticS_of_MW (h : MWS) : QuarticS := by
  intro X Y Z hXYZ
  by_cases hY : Y = 0
  · exact Or.inr hY
  left
  have hYq : (Y : ℚ) ≠ 0 := by exact_mod_cast hY
  have hq : ((X : ℚ) ^ 4 + 72 * X ^ 2 * Y ^ 2 + 16 * Y ^ 4) = (Z : ℚ) ^ 2 := by exact_mod_cast hXYZ
  have hc : ((X : ℚ) / Y * (Z / Y ^ 2)) ^ 2 =
      ((X : ℚ) / Y) ^ 2 * ((((X : ℚ) / Y) ^ 2) ^ 2 + 72 * ((X : ℚ) / Y) ^ 2 + 16) := by
    field_simp; linear_combination (X : ℚ) ^ 2 * hq.symm
  rcases h _ _ hc with h0 | h4
  · have : (X : ℚ) / Y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    exact_mod_cast (div_eq_zero_iff.mp this).resolve_right hYq
  · nlinarith [sq_nonneg ((X : ℚ) / Y)]

/-- `sC = 8 · (mn) · ((m² - n²)(m² + n²))`. -/
theorem sC_eq (m n : ℤ) : sC m n = 8 * (m * n) * ((m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2)) := by
  simp only [sC]; ring

/-- **Saunderson's family contains no perfect cuboid** (given `QuarticS`): if the space diagonal
of a Saunderson brick is an integer, the brick is degenerate (`C = 0`). -/
theorem saunderson_no_cuboid (hQ : QuarticS) (m n d : ℤ)
    (hd : sA m n ^ 2 + sB m n ^ 2 + sC m n ^ 2 = d ^ 2) : sC m n = 0 := by
  rw [saunderson_diag] at hd
  by_cases h0 : m ^ 2 + n ^ 2 = 0
  · rw [sC_eq, h0]; ring
  have hdvd : m ^ 2 + n ^ 2 ∣ d := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hd]; exact Dvd.intro _ rfl
  obtain ⟨Z, rfl⟩ := hdvd
  have hZ : (m ^ 2 - n ^ 2) ^ 4 + 72 * (m ^ 2 - n ^ 2) ^ 2 * (m * n) ^ 2 + 16 * (m * n) ^ 4 =
      Z ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h0); linear_combination hd
  rcases hQ _ _ _ hZ with h | h
  · rw [sC_eq, h]; ring
  · rw [sC_eq, h]; ring

/-- Corollary for perfect cuboids: no perfect cuboid is proportional (in any order of the edges)
to a nondegenerate Saunderson brick. -/
theorem saunderson_not_perfect (hQ : QuarticS) (C : PerfectCuboid) (k m n : ℤ)
    (h : (C.a : ℤ) ^ 2 + (C.b : ℤ) ^ 2 + (C.c : ℤ) ^ 2 =
      k ^ 2 * (sA m n ^ 2 + sB m n ^ 2 + sC m n ^ 2)) : sC m n = 0 := by
  have hd : (C.a : ℤ) ^ 2 + (C.b : ℤ) ^ 2 + (C.c : ℤ) ^ 2 = (C.d : ℤ) ^ 2 := by
    exact_mod_cast C.habc
  have hk : k ≠ 0 := by
    rintro rfl
    have := C.a_pos
    have : (0 : ℤ) < (C.a : ℤ) ^ 2 := by positivity
    nlinarith [sq_nonneg (C.b : ℤ), sq_nonneg (C.c : ℤ)]
  have hdvd : k ∣ (C.d : ℤ) := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hd, h]; exact Dvd.intro _ rfl
  obtain ⟨d', hd'⟩ := hdvd
  apply saunderson_no_cuboid hQ m n d'
  apply mul_left_cancel₀ (pow_ne_zero 2 hk)
  rw [← h, hd, hd']; ring

/-! ### The dual Saunderson family `ι(A, B, C) = (BC, AC, AB)` -/

/-- Dual brick edges. -/
def dA (m n : ℤ) : ℤ := sB m n * sC m n
def dB (m n : ℤ) : ℤ := sA m n * sC m n
def dC (m n : ℤ) : ℤ := sA m n * sB m n

/-- The dual bricks are Euler bricks (`ι` preserves `K`). -/
theorem dual_euler (m n : ℤ) :
    dA m n ^ 2 + dB m n ^ 2 = (sC m n * (m ^ 2 + n ^ 2) ^ 3) ^ 2 ∧
    dA m n ^ 2 + dC m n ^ 2 =
      (sB m n * ((m ^ 2 - n ^ 2) * (m ^ 4 + 18 * m ^ 2 * n ^ 2 + n ^ 4))) ^ 2 ∧
    dB m n ^ 2 + dC m n ^ 2 =
      (sA m n * ((2 * m * n) * (5 * m ^ 4 - 6 * m ^ 2 * n ^ 2 + 5 * n ^ 4))) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := saunderson_euler m n
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dA, dB, dC]
  · linear_combination sC m n ^ 2 * h1
  · linear_combination sB m n ^ 2 * h2
  · linear_combination sA m n ^ 2 * h3

/-- The space diagonal of the dual brick. -/
theorem dual_diag (m n : ℤ) :
    dA m n ^ 2 + dB m n ^ 2 + dC m n ^ 2 = (2 * m * n * (m ^ 2 - n ^ 2)) ^ 2 *
      (((m ^ 2 + n ^ 2) ^ 4 + 4 * (m ^ 2 + 2 * m * n - n ^ 2) ^ 4) *
        (17 * (m ^ 2 + n ^ 2) ^ 4 - 16 * (m ^ 2 + n ^ 2) ^ 2 * (m ^ 2 + 2 * m * n - n ^ 2) ^ 2 +
          4 * (m ^ 2 + 2 * m * n - n ^ 2) ^ 4)) := by
  simp only [dA, dB, dC, sA, sB, sC]; ring

/-- The rational points of `Y² = (v² + 4)(17v² - 16v + 4)` have `v ∈ {0, 1}`. -/
def QuarticD : Prop :=
  ∀ v Y : ℚ, Y ^ 2 = (v ^ 2 + 4) * (17 * v ^ 2 - 16 * v + 4) → v = 0 ∨ v = 1

/-- **The dual Saunderson family contains no perfect cuboid** (given `QuarticD`). -/
theorem dual_no_cuboid (hQ : QuarticD) (m n d : ℤ)
    (hd : dA m n ^ 2 + dB m n ^ 2 + dC m n ^ 2 = d ^ 2) : sC m n = 0 := by
  set K := 2 * m * n * (m ^ 2 - n ^ 2) with hK
  have hsC : sC m n = 4 * K * (m ^ 2 + n ^ 2) := by rw [sC_eq, hK]; ring
  by_cases hK0 : K = 0
  · rw [hsC, hK0]; ring
  exfalso
  set U := m ^ 2 + n ^ 2 with hU
  set V := m ^ 2 + 2 * m * n - n ^ 2 with hV
  rw [dual_diag] at hd
  have hmn : m ≠ 0 ∧ n ≠ 0 := by
    constructor <;> rintro rfl <;> simp [hK] at hK0
  have hVq : (V : ℚ) ≠ 0 := by
    intro hV0
    have h2 : ((m : ℚ) + n) ^ 2 = 2 * (n : ℚ) ^ 2 := by
      have : (V : ℚ) = (m : ℚ) ^ 2 + 2 * m * n - n ^ 2 := by simp [hV]
      linear_combination (-1 : ℚ) * (hV0.symm.trans this)
    exact hmn.2 (by exact_mod_cast eq_zero_of_sq_eq_two_mul_sq h2)
  have hKq : (K : ℚ) ≠ 0 := by exact_mod_cast hK0
  have hdq : (d : ℚ) ^ 2 = (K : ℚ) ^ 2 * (((U : ℚ) ^ 4 + 4 * (V : ℚ) ^ 4) *
      (17 * (U : ℚ) ^ 4 - 16 * (U : ℚ) ^ 2 * (V : ℚ) ^ 2 + 4 * (V : ℚ) ^ 4)) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hd
    push_cast at this ⊢
    rw [hK, hU, hV]; push_cast; linear_combination -this
  have hpt : ((d : ℚ) / (K * V ^ 4)) ^ 2 = (((U : ℚ) ^ 2 / V ^ 2) ^ 2 + 4) *
      (17 * ((U : ℚ) ^ 2 / V ^ 2) ^ 2 - 16 * ((U : ℚ) ^ 2 / V ^ 2) + 4) := by
    field_simp; linear_combination hdq
  rcases hQ _ _ hpt with h0 | h1
  · have hU0 : (U : ℚ) = 0 := by
      have := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hVq)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have : (U : ℚ) = (m : ℚ) ^ 2 + (n : ℚ) ^ 2 := by simp [hU]
    have hm : (m : ℚ) ≠ 0 := by exact_mod_cast hmn.1
    have : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
    nlinarith [sq_nonneg (n : ℚ)]
  · have hUV : (U : ℚ) ^ 2 = (V : ℚ) ^ 2 := by
      field_simp at h1; linear_combination h1
    have hprod : (K : ℚ) ^ 2 = 0 := by
      have e1 : (U : ℚ) = (m : ℚ) ^ 2 + (n : ℚ) ^ 2 := by simp [hU]
      have e2 : (V : ℚ) = (m : ℚ) ^ 2 + 2 * m * n - n ^ 2 := by simp [hV]
      have e3 : (K : ℚ) = 2 * m * n * ((m : ℚ) ^ 2 - n ^ 2) := by simp [hK]
      rw [e1, e2] at hUV; rw [e3]
      linear_combination (-(m : ℚ) * n * ((m : ℚ) ^ 2 - n ^ 2)) * hUV
    exact hKq (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hprod)

/-- Corollary: no perfect cuboid is proportional (in any order) to a nondegenerate dual
Saunderson brick. -/
theorem dual_not_perfect (hQ : QuarticD) (C : PerfectCuboid) (k m n : ℤ)
    (h : (C.a : ℤ) ^ 2 + (C.b : ℤ) ^ 2 + (C.c : ℤ) ^ 2 =
      k ^ 2 * (dA m n ^ 2 + dB m n ^ 2 + dC m n ^ 2)) : sC m n = 0 := by
  have hd : (C.a : ℤ) ^ 2 + (C.b : ℤ) ^ 2 + (C.c : ℤ) ^ 2 = (C.d : ℤ) ^ 2 := by
    exact_mod_cast C.habc
  have hk : k ≠ 0 := by
    rintro rfl
    have := C.a_pos
    have : (0 : ℤ) < (C.a : ℤ) ^ 2 := by positivity
    nlinarith [sq_nonneg (C.b : ℤ), sq_nonneg (C.c : ℤ)]
  have hdvd : k ∣ (C.d : ℤ) := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hd, h]; exact Dvd.intro _ rfl
  obtain ⟨d', hd'⟩ := hdvd
  apply dual_no_cuboid hQ m n d'
  apply mul_left_cancel₀ (pow_ne_zero 2 hk)
  rw [← h, hd, hd']; ring

end Families

end Cuboid

end
