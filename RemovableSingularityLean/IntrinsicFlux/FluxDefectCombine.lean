/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import RemovableSingularityLean.IntrinsicFlux.FluxShiftProduct
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Combining the two contributions to the defect

§5. Discard the truncation on the first contribution
and retain it on the second. Measurability of the second square
suffices to separate the two integrals.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open MeasureTheory
open scoped ENNReal

theorem flux_defect_combine {μ : Measure E3} {a s J I : E3 → ℝ≥0∞} {A B : ℝ≥0∞}
    (hm : AEMeasurable (fun x => (a x * min 1 (J x) / s x)^2) μ)
    (hi : (∫⁻ x, (a x * (I x / s x))^2 ∂μ) ≤ A)
    (hj : (∫⁻ x, (a x * min 1 (J x) / s x)^2 ∂μ) ≤ B) :
    (∫⁻ x, (a x * min 1 (I x + J x) / s x)^2 ∂μ) ≤ 2*A + 2*B := by
  calc
    _ ≤ ∫⁻ x, 2*(a x * (I x / s x))^2 + 2*(a x * min 1 (J x) / s x)^2 ∂μ := by
      refine lintegral_mono fun x => ?_
      have he : min 1 (I x + J x) ≤ I x + min 1 (J x) := by
        rcases le_total 1 (J x) with h|h
        · rw [min_eq_left h]
          exact (min_le_left _ _).trans le_add_self
        rw [min_eq_right h]
        exact min_le_right _ _
      refine (ENNReal.pow_le_pow_left (ENNReal.div_le_div_right (mul_le_mul_right he (a x))
        (s x))).trans ?_
      rw [mul_add,ENNReal.add_div,mul_div_assoc]
      exact flux_shift_square
    _ ≤ _ := by
      rw [lintegral_add_right' _ (hm.const_mul 2),lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        lintegral_const_mul'' _ hm]
      exact add_le_add (mul_le_mul_right hi _) (mul_le_mul_right hj _)

end RemovableSingularityLean.IntrinsicFlux
