/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OrderedLine.Crossing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum

/-!
# Reflection of the bias interval

The two orientations give the same integral against the normalized
bias measure. Reflection about the midpoint interchanges the endpoints.
-/

public section

namespace RemovableSingularityLean.Weights

open Set OrderedLine MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem band_bias_reflect (f : ℝ → E) (b : Prop) [Decidable b] :
    (∫ u : Bias, f (if b then (u : ℝ) else 1 - (u : ℝ)) ∂biasMeasure) =
      (2:ℝ) • ∫ v in Ioc (1/4 : ℝ) (3/4), f v := by
  rw [biasMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    integral_subtype_comap measurableSet_Icc (fun z => f (if b then z else 1 - z)),
    integral_Icc_eq_integral_Ioc]
  by_cases hb : b
  · simp only [ite_eq_left hb]
  simp only [ite_eq_right hb]
  have h : (1 / 4 : ℝ) ≤ 3 / 4 := by norm_num
  rw [← intervalIntegral.integral_of_le h, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_sub_left]
  norm_num

end RemovableSingularityLean.Weights
