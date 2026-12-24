/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
import RemovableSingularityLean.LocalGeometry.JODriftTrace
import RemovableSingularityLean.LocalGeometry.JOJoint
import RemovableSingularityLean.LocalGeometry.JORadial

/-!
# Drift of the anisotropic Jacobi operator

§2. The derivatives in position recover the full mixed
trace since the normal contribution vanishes. The derivatives in the
normal variable give the remaining drift by third derivative symmetry.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ

/-- The drift identity in a tangent orthonormal frame. Differentiating
the full ambient Hessian first makes the contraction valid for every w.
In the Jacobi operator w is the surface gradient. -/
theorem jo_drift {F : E3 → E3 → ℝ} {x n : E3} {e : Fin 2 → E3}
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0)
    (A : Fin 2 → E3) (w : E3) :
    (∑ i, D (joP F) (x, n) (e i, A i) (e i) w) =
      D (joH F) (x, n) (0, w) + ∑ i, D (joP F) (x, n) (0, w) (e i) (A i) := by
  let H := D (D (D (Function.uncurry F))) (x, n)
  have hp (v : E3) : D (joP F) (x, n) (v, 0) v w = H (0, w) (v, 0) (0, v) := by
    rw [joP_deriv hg]
    exact jo_third_cycle hg _ _ _
  have hz : H (0, w) (n, 0) (0, n) = 0 :=
    (hp n).symm.trans (joP_position_radial hg hh hn n w)
  rw [joH_deriv hg, jo_frame_trace hn he ht, hz, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (e i, A i) = (e i, (0 : E3)) + ((0 : E3), A i) by simp,
    map_add, add_apply, add_apply, hp]
  congr 1
  rw [joP_deriv hg, joP_deriv hg]
  exact jo_third_reverse hg _ _ _

end RemovableSingularityLean.LocalGeometry
