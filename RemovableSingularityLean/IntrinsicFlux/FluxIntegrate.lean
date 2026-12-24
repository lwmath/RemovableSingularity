/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith

/-!
# Integrating the flux along a closed ray segment

§5. A Lipschitz flux is absolutely continuous, so its
almost-everywhere derivative recovers the endpoint difference. The
nonnegative terminal value leaves only the initial trace.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped NNReal

theorem flux_integrate {a b : ℝ} {Y A B : ℝ → ℝ} {L : ℝ≥0}
    (hab : a ≤ b) (hY : LipschitzOnWith L Y (Icc a b))
    (hA : IntervalIntegrable A volume a b) (hB : IntervalIntegrable B volume a b)
    (hpos : 0 ≤ Y b)
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b), A t + 16 * deriv Y t ≤ B t) :
    (∫ t in a..b, A t) ≤ 16 * Y a + ∫ t in a..b, B t := by
  have hc : AbsolutelyContinuousOnInterval Y a b :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rw [uIcc_of_le hab]; exact hY)
  have hd := hc.intervalIntegrable_deriv.const_mul 16
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at h
  have he := intervalIntegral.integral_mono_ae_restrict hab (hA.add hd) hB h
  rw [intervalIntegral.integral_add hA hd,intervalIntegral.integral_const_mul,
    hc.integral_deriv_eq_sub] at he
  linarith only [he,hpos]

end RemovableSingularityLean.IntrinsicFlux
