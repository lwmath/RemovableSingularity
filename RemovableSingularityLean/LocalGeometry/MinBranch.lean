/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinCompact

/-!
# Regular inverse branches before conjugacy

§2. The branch records an initial velocity for each nearby endpoint.
Its uniqueness assertion concerns only rays with nearby parameters. This
is a local property of the exponential map, prior to minimization.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Unit-speed solution of the spray from x to y on [0,T]. The interval
ordering is supplied separately when applying this predicate. -/
@[expose] def IsUnitGraphRay (u : E → ℝ) (U : Set E) (x y : E) (T : ℝ)
    (z : ℝ → E × E) : Prop :=
  (z 0).1 = x ∧ (z T).1 = y ∧
  IsIntegralCurveOn z (fun _ => graphSpray u) (Icc 0 T) ∧
  (∀ t ∈ Icc 0 T, (z t).1 ∈ U) ∧
  ∀ t ∈ Icc 0 T, graphMetric (fderiv ℝ u (z t).1) (z t).2 (z t).2 = 1

/-- Radial and initial velocity coordinates of a local branch based at x.
A second branch elsewhere in the fiber is allowed. -/
@[expose] def HasRegularGraphRays (u : E → ℝ) (U K : Set E) (x : E) (R : ℝ) : Prop :=
  ∀ {T : ℝ} {y : E} {z : ℝ → E × E}, 0 < T → T < R → IsUnitGraphRay u K x y T z →
  ∃ (r : E → ℝ) (v : E → E), r y = T ∧ ContDiffAt ℝ 2 r y ∧ ContDiffAt ℝ 1 v y ∧
    (∀ w, fderiv ℝ r y w = graphMetric (fderiv ℝ u y) (z T).2 w) ∧
    (∀ᶠ q in 𝓝 y, 0 < r q ∧ ∃ c : ℝ → E × E,
      IsUnitGraphRay u U x q (r q) c ∧ (c 0).2 = v q ∧
      ∀ w, fderiv ℝ r q w = graphMetric (fderiv ℝ u q) (c (r q)).2 w) ∧
    ∀ᶠ p in 𝓝 (T, (z 0).2, y), p ∈ graphRayEnds u K x R →
      r p.2.2 = p.1 ∧ v p.2.2 = p.2.1

end RemovableSingularityLean.LocalGeometry
