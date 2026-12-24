/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.RemovalCriteria.RadialBarrier
public import RemovableSingularityLean.LocalGeometry.ChartHessian

/-!
# Coefficients of the anisotropic mean curvature

§2. Both coefficients are defined on the full product
space. In particular a horizontal derivative holds the normal fixed.
A tangent tensor is evaluated using its two columns in an orthonormal
frame. The shape convention is the derivative of the normal.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff


/-- The full vertical Hessian, before restricting to tangent vectors. -/
@[expose] noncomputable def joP (F : E3 → E3 → ℝ) (z : E3 × E3) :=
  fderiv ℝ (fderiv ℝ (F z.1)) z.2

/-- The ambient mixed trace H₀. -/
@[expose] noncomputable def joH (F : E3 → E3 → ℝ) (z : E3 × E3) :=
  mixedNormalTrace F z.1 z.2

/-- Anisotropic scalar mean curvature with shape columns A i = dn(e i). -/
@[expose] noncomputable def joCurvature (F : E3 → E3 → ℝ)
    (z : E3 × E3) (e A : Fin 2 → E3) : ℝ :=
  joH F z + ∑ i, joP F z (e i) (A i)

/-- The position derivative with its sign in the negative linearization.
This is also the forcing term for an ambient translation by a. -/
@[expose] noncomputable def joR (F : E3 → E3 → ℝ)
    (z : E3 × E3) (e A : Fin 2 → E3) (a : E3) : ℝ :=
  -(∑ i, fderiv ℝ (joP F) z (a, 0) (e i) (A i)) - fderiv ℝ (joH F) z (a, 0)

/-- Jacobi potential, with the quadratic trace in symmetric shape form. -/
@[expose] noncomputable def joQ (F : E3 → E3 → ℝ)
    (z : E3 × E3) (e A : Fin 2 → E3) : ℝ :=
  (∑ i, joP F z (A i) (A i)) + joR F z e A z.2

/-- Divergence of the flux in an orthonormal tangent frame. Here g is
the surface gradient and B i is its covariant derivative along e i. -/
@[expose] noncomputable def joDiv (F : E3 → E3 → ℝ)
    (z : E3 × E3) (e A : Fin 2 → E3) (g : E3) (B : Fin 2 → E3) : ℝ :=
  (∑ i, fderiv ℝ (joP F) z (e i, A i) (e i) g) + ∑ i, joP F z (e i) (B i)

/-- Divergence form of the normal Jacobi operator. -/
@[expose] noncomputable def joJacobi (F : E3 → E3 → ℝ)
    (z : E3 × E3) (e A : Fin 2 → E3) (u : ℝ) (g : E3) (B : Fin 2 → E3) : ℝ :=
  joDiv F z e A g B + joQ F z e A * u

end RemovableSingularityLean.LocalGeometry
