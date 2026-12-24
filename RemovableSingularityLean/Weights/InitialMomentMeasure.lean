/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialMeasure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

/-!
# Weighted moments with respect to radial area

§6. The radial density combines with the weight
before integration, leaving the normalization outside the integral.
The moment factor need not be measurable.
-/

public section

namespace RemovableSingularityLean.Weights

open MeasureTheory
open scoped ENNReal

local notation "E" => ENNReal.ofReal

theorem initial_moment_measure {A S : Set E3} {α ε M : ℝ} (hm : MeasurableSet A)
    (hn : ∀ x ∈ A, 0 < ‖x‖) (f : E3 → ℝ≥0∞) :
    (∫⁻ x in A, E (initialWeight S α ε M x) * f x ∂radialMeasure) =
      E ((initialMass S α ε M)⁻¹) *
        (∫⁻ x in A, E (initialKernel α ε M x) * f x ∂surfaceMeasure E3) := by
  have hd : Measurable (fun x : E3 => E (‖x‖ ^ (-2 : ℝ))) :=
    (measurable_norm.pow_const (-2 : ℝ)).ennreal_ofReal
  rw [radialMeasure, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hd _ hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  have he : ‖x‖ ^ (-2 : ℝ) * initialWeight S α ε M x =
      (initialMass S α ε M)⁻¹ * initialKernel α ε M x := by
    rw [initialWeight, initialKernel, sub_eq_add_neg, Real.rpow_add (hn x hx)]
    ring
  rw [Pi.mul_apply, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) _),
    ← ENNReal.ofReal_mul' (initial_kernel_nonneg α ε M x), he]

end RemovableSingularityLean.Weights
