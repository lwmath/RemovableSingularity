/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallDensity

/-!
# A weak Harnack bound on a planar subdisk

§4. WH-D2 v1 in docs/CLASSICAL-INPUTS.md is the local
subdisk consequence of Gilbarg and Trudinger, Theorem 8.18.
The divergence has only a one-sided upper bound.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Explicit external input. The number b bounds the q-th power
from below on the smaller ball. The outer radius R is fixed. -/
@[expose] def planarFluxWeakHarnack : Prop :=
  ∀ l₀ K R : ℝ, 0 < l₀ → 0 < K → 0 < R → ∀ q : ℕ, 1 ≤ q →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Plane) (g : Plane → ℝ)
      (X : Plane → Plane →L[ℝ] ℝ),
      (∀ y ∈ closedBall p (5 * R), 0 < g y ∧
        ContDiffAt ℝ 1 g y ∧ ContDiffAt ℝ 1 X y ∧
        ‖X y‖ ≤ K * (|g y| + ‖gradient g y‖) ∧
        l₀ * ‖gradient g y‖ ^ 2 ≤ X y (gradient g y) + K * |g y| * ‖gradient g y‖ ∧
        wallDiv X y ≤ K * (|g y| + ‖gradient g y‖)) →
      ∀ (z : Plane) (s b : ℝ), 0 < s → 0 < b → ball z s ⊆ ball p (2 * R) →
      (∀ w ∈ ball z s, b ≤ g w ^ q) → ∀ y ∈ ball p R, s ^ 2 * b ≤ C * g y ^ q


end RemovableSingularityLean.OneSidedCurvature
