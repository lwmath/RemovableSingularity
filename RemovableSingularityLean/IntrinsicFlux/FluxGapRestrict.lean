/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Restricting the logarithmic gap estimate

The tested height agrees with the original weight on the selected set.
Integrability of the two densities on the larger patch suffices to
restrict the nonnegative integral and convert the real inequality.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry
open scoped ENNReal

local notation "E" => ENNReal.ofReal

theorem flux_gap_restrict {Y U : Set E3} {w : E3 → E3} {f φ R : E3 → ℝ} {C : ℝ}
    (hY : Y ⊆ U) (he : ∀ p ∈ Y, φ p = f p) (hR : ∀ p ∈ U, 0 ≤ R p) (hc : 0 ≤ C)
    (hiR : IntegrableOn R U (surfaceMeasure E3))
    (hiZ : IntegrableOn (fun y => φ y ^ 2 * ‖gapLogGradient U w y‖ ^ 2) U (surfaceMeasure E3))
    (h : (∫ y in U, φ y ^ 2 * ‖gapLogGradient U w y‖ ^ 2 ∂surfaceMeasure E3) ≤
      C * ∫ y in U, R y ∂surfaceMeasure E3) :
    (∫⁻ y in Y, (E |f y| * E ‖gapLogGradient U w y‖)^2 ∂surfaceMeasure E3) ≤
      E C * ∫⁻ y in U, E (R y) ∂surfaceMeasure E3 := by
  have hR' : 0 ≤ᵐ[(surfaceMeasure E3).restrict U] R :=
    (ae_restrict_iff₀ (nullMeasurableSet_le aemeasurable_const hiR.aemeasurable)).mpr
      (ae_of_all _ hR)
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_eq_lintegral_ofReal hiZ
    (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    ENNReal.ofReal_mul hc,ofReal_integral_eq_lintegral_ofReal hiR hR'] at h'
  refine le_trans ?_ ((lintegral_mono_set hY).trans h')
  refine setLIntegral_mono_ae ((hiZ.mono_set hY).aemeasurable.ennreal_ofReal)
    (ae_of_all _ fun y hy => ?_)
  rw [he y hy,mul_pow,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,
    ← ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_mul (sq_nonneg _)]

end RemovableSingularityLean.IntrinsicFlux
