/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.LocalGeometry.TangentNormal

/-!
# A curvature bound for the normal derivative

§5. The tangential projection fixes the unit input.
Either choice of local orientation gives the same norm, so the
Hilbert–Schmidt bound for the base shape applies to the local normal.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

theorem flux_normal_bound {S : Set E3} {g : E3 → ℝ} {x w : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (ht : ⟪gapLocalNormal g x,w⟫ = 0) (hw : ‖w‖ = 1) :
    ‖fderiv ℝ (gapLocalNormal g) x w‖ ≤ gapBaseCurvature S x := by
  let n := gapLocalNormal g x
  have hp : (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ n).smulRight n) w = w := by
    change w - ⟪gapLocalNormal g x,w⟫ • n = w
    rw [ht, zero_smul, sub_zero]
  have h := norm_gapTangentialShape_le S (gapBaseNormal S x) x w
  rw [hw, mul_one] at h
  rcases tube_local_shape hs hx hg with ⟨_,he⟩ | ⟨_,he⟩
  · rw [he, ContinuousLinearMap.comp_apply, hp] at h
    exact h
  rw [he, neg_apply, norm_neg, ContinuousLinearMap.comp_apply, hp] at h
  exact h

end RemovableSingularityLean.IntrinsicFlux
