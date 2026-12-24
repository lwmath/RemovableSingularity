/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassDistances
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabLength

/-!
# Variation of the capped radius on a section

§4. The surface continuity is `mass_radius_continuous`.
On a section, apply the intrinsic Lipschitz bound to the lift of the
segment between the two base points.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_wall_distance {S : Set E3} {p : Plane} {R : ℝ} {u : Plane → E3}
    (d : ℝ) (hm : MapsTo u (ball p R) S)
    (hu : ∀ a ∈ ball p R, ContDiffAt ℝ 2 u a ∧ ‖fderiv ℝ u a‖ ≤ 2)
    {y z : Plane} (hy : y ∈ ball p R) (hz : z ∈ ball p R) :
    |cappedRadius S d (u y) - cappedRadius S d (u z)| ≤ 2 * dist y z := by
  have h := (edist_cappedRadius_le S d (u y) (u z)).trans
    (tube_slab_length (convex_ball p R) hm hu hy hz)
  rwa [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two dist_nonneg)] at h

end RemovableSingularityLean.OneSidedCurvature
