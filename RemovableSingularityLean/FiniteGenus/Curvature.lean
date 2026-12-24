/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.Saddles
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvature and the Jacobian in a principal frame

Pointwise matrix calculations for §2 and §3. The geometric choice of
frame, stationarity, ellipticity and the bounds on the derivatives of the direction
map remain inputs.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- §2, the identity for any symmetric square root `R` of `P`. -/
theorem det_identity_of_stationarity (A P R : Mat₂) {H₀ : ℝ}
    (hA : A.transpose = A) (hR : R.transpose = R) (hroot : R * R = P)
    (htrace : (P * A).trace = -H₀) :
    2 * P.det * A.det = H₀ ^ 2 - ∑ i, ∑ j, (R * A * R) i j ^ 2 := by
  let S := R * A * R
  have hsym : S.transpose = S := by
    simp only [S, Matrix.transpose_mul, hA, hR, Matrix.mul_assoc]
  have hentry : S 1 0 = S 0 1 := congrArg (fun T : Mat₂ => T 0 1) hsym
  have htr : S.trace = -H₀ := by
    rw [show S = R * A * R from rfl, Matrix.trace_mul_cycle, hroot, htrace]
  have hdet : S.det = P.det * A.det := by
    rw [← hroot]
    simp only [S, Matrix.det_mul]
    ring
  change 2 * P.det * A.det = H₀ ^ 2 - ∑ i, ∑ j, S i j ^ 2
  rw [mul_assoc, ← hdet, ← neg_sq H₀, ← htr]
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Fin.sum_univ_two, hentry]
  ring

private theorem principal_product_le {p q a b m M H H₀ : ℝ} (hm : 0 < m)
    (hp : m ≤ p) (hp' : p ≤ M) (hq : m ≤ q) (hq' : q ≤ M)
    (htrace : p * a + q * b = -H₀) (hH : |H₀| ≤ H) :
    a * b ≤ H ^ 2 / (2 * m ^ 2) - m / (2 * M) * (a ^ 2 + b ^ 2) := by
  have hp₀ := hm.trans_le hp
  have hq₀ := hm.trans_le hq
  have hid : 2 * (a * b) = H₀ ^ 2 / (p * q) - (p / q * a ^ 2 + q / p * b ^ 2) := by
    rw [← neg_sq H₀, ← htrace]
    field_simp
    ring
  have hh : H₀ ^ 2 / (p * q) ≤ H ^ 2 / m ^ 2 :=
    div_le_div₀ (sq_nonneg _) (sq_le_sq.mpr (hH.trans (le_abs_self _))) (pow_pos hm _)
      (by rw [sq]; exact mul_le_mul hp hq hm.le hp₀.le)
  have ha := mul_le_mul_of_nonneg_right (div_le_div₀ hp₀.le hp hq₀ hq') (sq_nonneg a)
  have hb := mul_le_mul_of_nonneg_right (div_le_div₀ hq₀.le hq hp₀ hp') (sq_nonneg b)
  rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
  linarith only [hid, hh, ha, hb]

/-- §2. In a principal frame the diagonal entries of `A` are the two
principal curvatures. Only the diagonal entries of `P` enter the trace, even when
`P` has nonzero off-diagonal entries. -/
theorem det_le_of_stationarity (A P : Mat₂) {m M H H₀ : ℝ}
    (h₀₁ : A 0 1 = 0) (h₁₀ : A 1 0 = 0) (hm : 0 < m)
    (hp : m ≤ P 0 0) (hp' : P 0 0 ≤ M) (hq : m ≤ P 1 1) (hq' : P 1 1 ≤ M)
    (htrace : P 0 0 * A 0 0 + P 1 1 * A 1 1 = -H₀) (hH : |H₀| ≤ H) :
    A.det ≤ H ^ 2 / (2 * m ^ 2) - m / (2 * M) * (∑ i, ∑ j, A i j ^ 2) := by
  simp only [Matrix.det_fin_two, Fin.sum_univ_two, h₀₁, h₁₀, zero_mul,
    sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add]
  exact principal_product_le hm hp hp' hq hq' htrace hH

/-- §3. In principal tangent coordinates, `B = Dₓ E` and `C = Dξ E`.
All constants in the lower bound depend only on `m, M, H, δ, L`. -/
theorem jacobian_lower_bound_of_stationarity (A P B C : Mat₂) {m M H H₀ δ L : ℝ}
    (h₀₁ : A 0 1 = 0) (h₁₀ : A 1 0 = 0) (hm : 0 < m)
    (hp : m ≤ P 0 0) (hp' : P 0 0 ≤ M) (hq : m ≤ P 1 1) (hq' : P 1 1 ≤ M)
    (htrace : P 0 0 * A 0 0 + P 1 1 * A 1 1 = -H₀) (hH : |H₀| ≤ H)
    (hδ : 0 < δ) (hangular : δ ≤ |C.det|) (hposition : (∑ i, ∑ j, (C⁻¹ * B) i j ^ 2) ≤ L) :
    let c := m / (2 * M)
    δ * c / 2 * (∑ i, ∑ j, A i j ^ 2) -
      δ * (H ^ 2 / (2 * m ^ 2) + (1 / 2 + 1 / (2 * c)) * L) ≤ |(B + C * A).det| := by
  have hc : 0 < m / (2 * M) := div_pos hm (mul_pos two_pos (hm.trans_le (hp.trans hp')))
  exact jacobian_lower_bound A B C hc hδ
    (det_le_of_stationarity A P h₀₁ h₁₀ hm hp hp' hq hq' htrace hH) hangular hposition

end RemovableSingularityLean.FiniteGenus

end
