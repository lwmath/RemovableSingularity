/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphConnection
public import RemovableSingularityLean.LocalGeometry.GraphShape
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The slope vector in the graph metric

For the graph calculation at §2, the vector multiplying the Hessian
in the connection is the negative product of the two normal components.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Metric dual of the slope for the induced graph metric. -/
@[expose] noncomputable def graphRieszRatio (p : E →L[ℝ] ℝ) : E :=
  (1 + ‖p‖ ^ 2)⁻¹ • (InnerProductSpace.toDual ℝ E).symm p

theorem graphConnection_apply (p q : E →L[ℝ] ℝ) (v : E) :
    graphConnection p q v = q v • graphRieszRatio p := rfl

theorem graphRieszRatio_eq_normal (p : E →L[ℝ] ℝ) :
    graphRieszRatio p = -graphNormalVertical p • graphNormalHorizontal p := by
  rw [graphRieszRatio, graphNormalVertical, graphNormalHorizontal, smul_smul, neg_mul_neg,
    ← sq, inv_pow, Real.sq_sqrt (by positivity)]

theorem contDiff_graphRieszRatio :
    ContDiff ℝ ∞ (graphRieszRatio (E := E)) := by
  rw [show graphRieszRatio (E := E) = fun p =>
    -graphNormalVertical p • graphNormalHorizontal p from funext graphRieszRatio_eq_normal]
  exact contDiff_graphNormalVertical.neg.smul contDiff_graphNormalHorizontal

end RemovableSingularityLean.LocalGeometry
