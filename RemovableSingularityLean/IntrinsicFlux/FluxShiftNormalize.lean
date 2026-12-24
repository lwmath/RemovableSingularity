/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Normalizing the shift parameter

§5. On positive levels the substitution from the unit
interval cancels the radial denominator. At level zero the original
interval is empty.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped Real ENNReal

theorem flux_shift_normalize (h : ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ t in Ioc (0:ℝ) (2*π*r), h t) / ENNReal.ofReal r ≤
      ENNReal.ofReal (2*π) * ∫⁻ u in Ioc (0:ℝ) 1, h (u*(2*π*r)) := by
  rcases hr.eq_or_lt with he | hr
  · subst r
    simp
  have hp := mul_pos (mul_pos two_pos Real.pi_pos) hr
  have hi : (fun u => u*(2*π*r)) '' Ioc (0:ℝ) 1 = Ioc 0 (2*π*r) := by
    rw [image_mul_right_Ioc _ _ hp,zero_mul,one_mul]
  have hj : InjOn (fun u => u*(2*π*r)) (Ioc (0:ℝ) 1) :=
    fun _ _ _ _ he => mul_right_cancel₀ hp.ne' he
  have hd (u : ℝ) : HasDerivAt (fun v => v*(2*π*r)) (2*π*r) u := by
    simpa only [one_mul] using (hasDerivAt_id' u).mul_const (2*π*r)
  rw [← hi,lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => 2*π*r)
    measurableSet_Ioc (fun u _ => (hd u).hasDerivWithinAt) hj,abs_of_pos hp,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul' hr.le,
    mul_right_comm _ (ENNReal.ofReal r),
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top]

end RemovableSingularityLean.IntrinsicFlux
