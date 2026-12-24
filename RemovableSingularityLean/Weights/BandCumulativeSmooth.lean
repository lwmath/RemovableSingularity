/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OrderedLine.Crossing
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous differentiability of the cumulative kernel

The cumulative kernel differs from the primitive based at zero by
a constant, so its derivative is the original continuous kernel.
-/

public section

namespace RemovableSingularityLean.Weights

open MeasureTheory OrderedLine

theorem band_cumulative_smooth {k : ℝ → ℝ} (hk : Continuous k) (hi : Integrable k) :
    ContDiff ℝ 1 (cumulative k) := by
  have he : cumulative k = fun u => (∫ v in (0 : ℝ)..u, k v) + cumulative k 0 :=
    funext fun _ => sub_eq_iff_eq_add.mp
      (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
  have hd (u : ℝ) : HasDerivAt (cumulative k) (k u) u := by
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable (a := 0) (b := u))
      hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).add_const _
  refine contDiff_one_iff_deriv.mpr ⟨fun u => (hd u).differentiableAt, ?_⟩
  rwa [show deriv (cumulative k) = k from funext fun u => (hd u).deriv]

end RemovableSingularityLean.Weights
