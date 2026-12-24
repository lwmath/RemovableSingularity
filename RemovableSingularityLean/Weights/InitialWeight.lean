/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialScales
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# The initial density on a logarithmic band

§6. The band parameter b pads each end by b units of log radius.
The normalization is always taken at b = 0. The kernel includes the factor
r⁻² that converts surface area to the measure used for the weights.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

@[expose] noncomputable def logRadius (x : E3) : ℝ := -log ‖x‖

@[expose] noncomputable def initialBand (M b : ℝ) : Set E3 :=
  {x | 0 < ‖x‖ ∧ M/2 - b < logRadius x ∧ logRadius x < 3*M/2 + b}

@[expose] noncomputable def initialProfile (ε M : ℝ) (x : E3) : ℝ :=
  exp (-ε * √(1 + (logRadius x - M) ^ 2))

@[expose] noncomputable def initialKernel (α ε M : ℝ) (x : E3) : ℝ :=
  ‖x‖ ^ (α - 2) * initialProfile ε M x

@[expose] noncomputable def initialMass (S : Set E3) (α ε M : ℝ) : ℝ :=
  ∫ x in S ∩ initialBand M 0, initialKernel α ε M x ∂surfaceMeasure E3

@[expose] noncomputable def initialWeight (S : Set E3) (α ε M : ℝ) (x : E3) : ℝ :=
  (initialMass S α ε M)⁻¹ * ‖x‖ ^ α * initialProfile ε M x

theorem initial_band_measurable (M b : ℝ) : MeasurableSet (initialBand M b) := by
  have ht : Measurable logRadius := measurable_norm.log.neg
  exact (measurableSet_lt measurable_const measurable_norm).inter
    ((measurableSet_lt measurable_const ht).inter (measurableSet_lt ht measurable_const))

theorem initial_kernel_measurable (α ε M : ℝ) : Measurable (initialKernel α ε M) := by
  have ht : Measurable logRadius := measurable_norm.log.neg
  unfold initialKernel initialProfile
  fun_prop

theorem initial_kernel_nonneg (α ε M : ℝ) (x : E3) : 0 ≤ initialKernel α ε M x :=
  mul_nonneg (rpow_nonneg (norm_nonneg _) _) (exp_pos _).le

end RemovableSingularityLean.Weights
