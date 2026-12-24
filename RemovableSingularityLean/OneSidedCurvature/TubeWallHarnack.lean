/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallDensity

/-!
# A planar Harnack comparison for a positive function and its flux

§4. HN-D2 v1 in docs/CLASSICAL-INPUTS.md is the classical
corollary of Gilbarg and Trudinger, Theorem 8.20, used here. The
flux is a covector field and wallDiv is the ordinary Cartesian
divergence. No surface or graph occurs in this premise.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Explicit external input. Compare a positive function to its value
at the center on disks of radius at most one. -/
@[expose] def planarFluxHarnack : Prop :=
  ∀ l₀ K : ℝ, 0 < l₀ → 0 < K →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Plane) (r : ℝ) (g : Plane → ℝ)
      (X : Plane → Plane →L[ℝ] ℝ), r ∈ Ioc (0 : ℝ) 1 →
      (∀ y ∈ closedBall p (4 * r), 0 < g y ∧
        ContDiffAt ℝ 1 g y ∧ ContDiffAt ℝ 1 X y ∧
        ‖X y‖ ≤ K * (|g y| + ‖gradient g y‖) ∧
        l₀ * ‖gradient g y‖ ^ 2 ≤ X y (gradient g y) + K * |g y| * ‖gradient g y‖ ∧
        |wallDiv X y| ≤ K * (|g y| + ‖gradient g y‖)) →
      ∀ y ∈ ball p r, g y ≤ C * g p ∧ g p ≤ C * g y


end RemovableSingularityLean.OneSidedCurvature
