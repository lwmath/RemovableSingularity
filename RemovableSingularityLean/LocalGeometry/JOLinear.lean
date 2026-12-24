/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JODerivative
public import RemovableSingularityLean.LocalGeometry.JOShape
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Normal linearization in a moving orthonormal frame

§2. Move the position with normal speed u and use the
normal and shape of the corresponding moving tangent graph. This
pointwise computation does not need the differentiated shape field
of the original surface.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}
variable {e A B : Fin 2 → E3} {g : E3} {u : ℝ}

/-- The negative derivative is the divergence-form Jacobi operator.
Stationarity is needed to set the initial curvature to zero, but the
linearization itself holds without it. -/
theorem jo_linearization
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0)
    (ha : ∀ i, ⟪n, A i⟫ = 0)
    (hs : ∀ i j, ⟪A i, e j⟫ = ⟪A j, e i⟫)
    (hgn : ⟪n, g⟫ = 0) (u : ℝ) (B : Fin 2 → E3) (hb : ∀ i, ⟪n, B i⟫ = 0) :
    HasDerivAt (fun t => joCurvature F (x + t • (u • n), joMotionN n g t)
      (joMotionE n e g t) (joMotionS n e A g B u t)) (-joJacobi F (x,n) e A u g B) 0 := by
  obtain ⟨hN, hE, hS, hN', hE', hS'⟩ := jo_shape_motion hn he ht ha hgn u B hb
  have hx : HasDerivAt (fun t : ℝ => x + t • (u • n)) (u • n) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (u • n)).const_add x
  rw [← jo_normal_derivative_eq hg hh hn he ht ha hs u g B]
  exact jo_curvature_deriv hg (by simp [hN]) hE hS (hx.prodMk hN') hE' hS'

end RemovableSingularityLean.LocalGeometry
