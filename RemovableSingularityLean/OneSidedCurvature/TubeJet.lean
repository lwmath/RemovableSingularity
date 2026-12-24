/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeReferenceDiv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dependence of the divergence density on the height jet

§4. An affine model for the ambient gradient of height
has the same value and differential at the evaluation point. It gives
exactly the same first variation density.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry FiniteGenus RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff Manifold

local notation "B" => ball (0 : E3) 1
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ


@[expose] noncomputable def tubeGenerator (F : E3 → E3 → ℝ) (x v : E3) : E3 :=
  let n := NormedSpace.normalize v
  (‖v‖ / F x n) • gradient (F x) n

@[expose] noncomputable def tubeJet (F : E3 → E3 → ℝ) (v : E3)
    (L : E3 →L[ℝ] E3) (p : E3 × E3) : ℝ :=
  firstVariationDensity F (fun y => tubeGenerator F y (v + L (y - p.1))) p.1 p.2

end RemovableSingularityLean.OneSidedCurvature
