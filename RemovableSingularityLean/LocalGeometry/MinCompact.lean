/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphConnection
public import Mathlib.Analysis.ODE.Basic

/-!
# Endpoint data of bounded graph rays

§2 of `p:flow`. We retain the initial direction as well as the length and
endpoint so that compactness can localize a family of segments to a polar chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Length, initial velocity and final position of a unit speed graph geodesic
from `x` of length at most `R`, whose position stays in `K`. -/
@[expose] def graphRayEnds (u : E → ℝ) (K : Set E) (x : E) (R : ℝ) : Set (ℝ × E × E) :=
  {p | p.1 ∈ Icc 0 R ∧ ∃ z : ℝ → E × E,
    (z 0).1 = x ∧ (z 0).2 = p.2.1 ∧ (z p.1).1 = p.2.2 ∧
    IsIntegralCurveOn z (fun _ => graphSpray u) (Icc 0 p.1) ∧
    (∀ t ∈ Icc 0 p.1, (z t).1 ∈ K) ∧
    (∀ t ∈ Icc 0 p.1, graphMetric (fderiv ℝ u (z t).1) (z t).2 (z t).2 = 1)}

end RemovableSingularityLean.LocalGeometry
