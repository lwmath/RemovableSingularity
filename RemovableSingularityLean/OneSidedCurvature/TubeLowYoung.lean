/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Absorption in the height test

§4. Retain the ramp slope r on both terms of the
Young inequality. This also handles the slab test q = -h and r = 1.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

theorem tube_low_young {c C s r f z G q d v u : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hr' : r ≤ 1) (hf : 0 ≤ f) (hG : 0 ≤ G)
    (hq : |q| ≤ s * r) (hd : |d| ≤ C * (f + s))
    (hv : |v| ≤ C * f * G) (hu : c * f ^ 2 ≤ u) :
    c / 2 * r * (z ^ 2 * f ^ 2) +
      (z ^ 2 * q * d + (2 * z * v * q - z ^ 2 * r * u)) ≤
      (C + 4 * C ^ 2 / c) * s ^ 2 * (z ^ 2 + G ^ 2) := by
  have ha : z ^ 2 * q * d ≤ z ^ 2 * (s*r) * (C * (f+s)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z)]
    gcongr
  have hb : 2 * z * v * q ≤ 2 * |z| * (C * f * G) * (s*r) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
  have h₁ : z ^ 2 * (s*r) * (C * (f+s)) + 2 * |z| * (C * f * G) * (s*r) ≤
      c / 2 * r * (z ^ 2 * f ^ 2) +
        r * ((C + 4 * C ^ 2 / c) * s ^ 2 * (z ^ 2 + G ^ 2)) := by
    apply le_of_mul_le_mul_left _ hc
    rw [← sq_abs z]
    have he : c * (4 * C ^ 2 / c) = 4 * C ^ 2 := mul_div_cancel₀ _ hc.ne'
    linear_combination
      r / 4 * sq_nonneg (c * |z| * f - 2 * C * s * |z|) +
      r / 4 * sq_nonneg (c * |z| * f - 4 * C * s * G) +
      3 * r * C ^ 2 * s ^ 2 * sq_nonneg |z| + r * c * C * s ^ 2 * sq_nonneg G -
      r * s ^ 2 * (|z| ^ 2 + G ^ 2) * he
  have h₂ := mul_le_of_le_one_left
    (by positivity : 0 ≤ (C + 4 * C ^ 2 / c) * s ^ 2 * (z ^ 2 + G ^ 2)) hr'
  linear_combination ha + hb + h₁ + h₂ + z ^ 2 * r * hu

end RemovableSingularityLean.OneSidedCurvature
