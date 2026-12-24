/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogInterpolate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Absorbing the logarithmic tilt error

§4. Young's inequality uses only half of the recovered
curvature term. The constant is chosen independently of η and the shift.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

theorem tube_log_absorb {C K m : ℝ} (hC : 0 < C) (hK : 0 < K) (hm : 0 < m) :
    ∃ B : ℝ, 0 < B ∧ ∀ {η s u D : ℝ}, η ∈ Icc (0 : ℝ) 1 → 0 < s →
      u ∈ Icc (0 : ℝ) 2 → u ^ 2 ≤ K * s → 0 ≤ D →
      η * (C * u * (1 + (D + u)) * (D + u)) ≤
        m * η ^ 2 * D ^ 2 + B * s * (1 + D ^ 2) := by
  refine ⟨(C ^ 2 / (4 * m) * 8 + 5 * C) * K,by positivity,?_⟩
  intro η s u D hη hs hu hku hD
  have he := hη.1
  have hu₀ := hu.1
  have h₀ : (1 + (D + u)) * (D + u) ≤ (1 + 2 * D) * D + 5 * u := by
    linarith only [sq_nonneg (D - u),mul_le_mul_of_nonneg_left hu.2 hu₀]
  have h₁ := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ η * C * u)
  have h₂ : η * C * u * ((1 + 2 * D) * D) ≤
      m * η ^ 2 * D ^ 2 + C ^ 2 / (4 * m) * (u ^ 2 * (1 + 2 * D) ^ 2) := by
    field_simp
    linarith only [sq_nonneg (2 * m * η * D - C * u * (1 + 2 * D))]
  have h₃ : (1 + 2 * D) ^ 2 ≤ 8 * (1 + D ^ 2) := by nlinarith [sq_nonneg (2 * D - 1)]
  have h₄ := mul_le_mul_of_nonneg_left
    (mul_le_mul hku h₃ (sq_nonneg _) (by positivity))
    (by positivity : 0 ≤ C ^ 2 / (4 * m))
  have h₅ := mul_le_mul_of_nonneg_left
    (mul_le_mul hη.2 hku (sq_nonneg _) zero_le_one) hC.le
  linarith only [h₁,h₂,h₄,h₅,show 0 ≤ C * K * s * D ^ 2 by positivity]

end RemovableSingularityLean.OneSidedCurvature
