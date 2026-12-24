/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Absorbing the radial derivative term

§5. The square of the shifted coefficient and the
two error terms consume at most fifteen copies of the nonnegative
radial weight. Complete the square to absorb the mixed term.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

theorem flux_young {s H u U K E : ℝ} (hs : 0 < s) (hH : 0 ≤ H) (hu : |u| ≤ 6 / s)
    (he : U = u + H * s) (hl : 0 ≤ U) (hh : U ≤ 8 / s) (hE : |E| ≤ 8 * H) (f g : ℝ) :
    f ^ 2 * (|u| / s + u ^ 2) + 16 * (2 * f * g * U + f ^ 2 * (-K - U / s + E)) ≤
      256 * g ^ 2 + (16 * |K| + 136 * H) * f ^ 2 := by
  have ha : |u| ≤ U + H * s := by
    rw [← sub_eq_iff_eq_add.mpr he]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hl, abs_of_nonneg (mul_nonneg hH hs.le)])
  have hb : |u| / s ≤ U / s + H := by
    simpa only [add_div, mul_div_cancel_right₀ _ hs.ne'] using div_le_div_of_nonneg_right ha hs.le
  have hu' : u ^ 2 ≤ 6 * (|u| / s) := by
    rw [← sq_abs, sq, ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hU : U ^ 2 ≤ 8 * (U / s) := by
    rw [sq, ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hh hl
  have hc : |u| / s + u ^ 2 + U ^ 2 + 16 * (-K - U / s + E) ≤ 16 * |K| + 136 * H := by
    linarith only [hu', hU, hb, hH, div_nonneg hl hs.le, neg_le_abs K, (abs_le.mp hE).2]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg f), sq_nonneg (f * U - 16 * g)]

end RemovableSingularityLean.IntrinsicFlux
