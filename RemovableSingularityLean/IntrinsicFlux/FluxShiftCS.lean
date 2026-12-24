/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Cauchy–Schwarz for normalized displacements

§5. The constant function one has unit second moment
on the half-open unit interval. The estimate permits infinite moments.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

theorem flux_shift_cs {h : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioc (0 : ℝ) 1))) :
    (∫⁻ u in Ioc (0 : ℝ) 1, h u)^2 ≤ ∫⁻ u in Ioc (0 : ℝ) 1, (h u)^2 := by
  have hc : (∫⁻ u in Ioc (0 : ℝ) 1, h u) ≤
      (∫⁻ u in Ioc (0 : ℝ) 1, (h u)^2) ^ (1 / (2 : ℝ)) := by
    simpa [Real.volume_Ioc,ENNReal.rpow_two] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hh
        (g := fun _ => 1) aemeasurable_const
  refine (pow_le_pow_left₀ zero_le hc 2).trans_eq ?_
  rw [← ENNReal.rpow_two,← ENNReal.rpow_mul,one_div,inv_mul_cancel₀ two_ne_zero,ENNReal.rpow_one]

end RemovableSingularityLean.IntrinsicFlux
