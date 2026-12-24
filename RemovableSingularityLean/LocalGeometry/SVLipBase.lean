/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
public import RemovableSingularityLean.LocalGeometry.JOAreaDual

/-!
# The normal Jacobi form in a regular surface chart

§2. The reciprocal frame converts the differential
of the pulled-back speed into its tangential gradient. The form
includes the area density for integration in the parameter plane.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- Surface gradient in the reciprocal frame. -/
@[expose] noncomputable def svGrad (X : Plane → E3) (u : Plane → ℝ) (x : Plane) :=
  ∑ i, D u x (b i) • joDual X i x

/-- Jacobi density relative to Lebesgue measure in the chart. -/
@[expose] noncomputable def svForm (F : E3 → E3 → ℝ) (X N : Plane → E3)
    (A : Plane → E3 →L[ℝ] E3) (f : Plane → Fin 2 → E3) (u : Plane → ℝ) (x : Plane) :=
  joArea X x * (joP F (X x,N x) (svGrad X u x) (svGrad X u x) -
    joQ F (X x,N x) (f x) (fun i => A x (f x i)) * u x ^ 2)

end RemovableSingularityLean.LocalGeometry
