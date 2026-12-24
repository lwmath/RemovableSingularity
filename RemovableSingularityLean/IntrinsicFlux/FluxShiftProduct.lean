/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Basic.ENNReal.Inv
import Mathlib.Algebra.Order.Ring.Basic

/-!
# Squared error in the shift estimate

§5. The comparison of products uses only monotonicity
and distributivity, so the error term may be infinite.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open scoped ENNReal

theorem flux_shift_square {a b : ℝ≥0∞} : (a+b)^2 ≤ 2*a^2 + 2*b^2 := by
  cases a with
  | top => simp
  | coe a =>
    cases b with
    | top => simp
    | coe b =>
      rw [← mul_add]
      exact ENNReal.coe_le_coe.mpr (add_sq_le (a := a) (b := b))

theorem flux_shift_product {a b d h C s : ℝ≥0∞} (hab : a ≤ b + d) (hh : h ≤ C / s) :
    a*h ≤ b*h + C*(d/s) := by
  refine (mul_le_mul_left hab h).trans ?_
  rw [add_mul]
  refine add_le_add le_rfl ((mul_le_mul_right hh d).trans_eq ?_)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_left_comm]

end RemovableSingularityLean.IntrinsicFlux
