/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Transferring a coordinate null set to the surface

§2. Planar Hausdorff measure is absolutely continuous with respect to
volume. Mathlib's countable decomposition into Lipschitz pieces carries the
null set through the differentiable parametrization. The surface measure uses
the same Hausdorff dimension, with a constant normalization.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set MeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- A set of zero planar volume in an open chart has image of zero area.
No measurability or injectivity hypothesis is needed. -/
theorem surfaceMeasure_image_null_of_graph {X : Plane → Space} {U A : Set Plane}
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 X U) (ha : A ⊆ U) (hn : (volume : Measure Plane) A = 0) :
    surfaceMeasure Space (X '' A) = 0 := by
  let _ : (μH[2] : Measure Plane).IsAddHaarMeasure := by
    simpa using (isAddHaarMeasure_hausdorffMeasure (E := Plane))
  have hm : μH[2] A = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure (μH[2] : Measure Plane) volume hn
  have hd : DifferentiableOn ℝ X A := fun x hx =>
    ((hf.contDiffAt (ho.mem_nhds (ha hx))).differentiableAt one_ne_zero).differentiableWithinAt
  rw [surfaceMeasure, smul_apply, hd.hausdorffMeasure_image_eq_zero zero_le_two hm,
    smul_zero]

end RemovableSingularityLean.LocalGeometry
