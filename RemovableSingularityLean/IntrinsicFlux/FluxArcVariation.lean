/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Variation on an arclength interval

§5. Absolute continuity gives the increment as an
integral of the derivative. Its almost everywhere bound in the
open interval suffices for the estimate on the half-open interval.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped NNReal ENNReal

theorem flux_arc_variation {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ} {M : ℝ≥0}
    (hf : LipschitzOnWith M f (Icc u v)) {w : ℝ → ℝ≥0∞}
    (hw : ∀ᵐ t ∂volume, t ∈ Ioo u v → ENNReal.ofReal |deriv f t| ≤ w t) :
    ENNReal.ofReal |f v - f u| ≤ ∫⁻ t in Ioc u v, w t := by
  rw [← uIcc_of_le huv] at hf
  rw [← hf.absolutelyContinuousOnInterval.integral_deriv_eq_sub,
    intervalIntegral.integral_of_le huv,← Real.norm_eq_abs,ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,ae_restrict_iff' measurableSet_Ioo]
  simpa only [← ofReal_norm,Real.norm_eq_abs] using hw

end RemovableSingularityLean.IntrinsicFlux
