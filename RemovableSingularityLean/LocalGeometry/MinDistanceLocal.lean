/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius

/-!
# Intrinsic distance in local coordinates

§2. The real-valued distance from a center is taken in the surface
and pulled back to a coordinate domain. On components inaccessible from
the center, the real conversion takes the value zero.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set OneSidedCurvature

/-- The intrinsic distance to `p` in coordinates `X`, with the usual `toReal`
convention for infinite distances. -/
@[expose] noncomputable def chartDistance {E : Type*} (S : Set E3) (p : E3)
    (X : E → E3) (y : E) : ℝ :=
  (intrinsicEDist S p (X y)).toReal

end RemovableSingularityLean.LocalGeometry
