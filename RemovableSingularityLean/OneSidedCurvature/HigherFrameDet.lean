/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Signed determinant of a projected tangent frame

§4. The two planar vectors are columns in the standard
orthonormal basis, in the order of the given tangent frame.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The oriented area of the two ordered coordinate vectors. -/
@[expose] noncomputable def higherFrameDet (v : Fin 2 → Plane) : ℝ :=
  v 0 0 * v 1 1 - v 0 1 * v 1 0

end RemovableSingularityLean.OneSidedCurvature
