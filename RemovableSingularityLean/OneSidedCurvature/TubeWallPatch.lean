/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRank
public import RemovableSingularityLean.OneSidedCurvature.TubeWallDistance

/-!
# Rank and height on one disk before removal

§4. The rank is computed on S. The length bound
and both height comparisons refer to the same section.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A horizontal section of radius r through x on the original surface. -/
@[expose] def tubeWallPatch (S : Set E3) (e : E3) (P : E3 → Plane) (h : E3 → ℝ)
    (d r C : ℝ) (x : E3) : Prop :=
  tubeRank S e P x < ⊤ ∧ (∀ᶠ z in 𝓝[S] x, tubeRank S e P z = tubeRank S e P x) ∧
  ∃ u : Plane → E3, u (P x) = x ∧
    ∀ y ∈ ball (P x) r, u y ∈ S ∧ P (u y) = y ∧
      u '' ball (P x) r ∈ 𝓝[S] (u y) ∧ ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 ∧
      tubeRank S e P (u y) = tubeRank S e P x ∧
      |cappedRadius S d (u y) - cappedRadius S d x| ≤ 2 * dist y (P x) ∧
      h (u y) ≤ C * h x ∧ h x ≤ C * h (u y)


end RemovableSingularityLean.OneSidedCurvature
