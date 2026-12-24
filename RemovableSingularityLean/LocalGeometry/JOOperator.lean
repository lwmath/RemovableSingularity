/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOFluxGraph

/-!
# Jacobi operator on a tangent graph

§2. Both sides below use the graph itself. The left
side uses the moving normal and its differential. The right side
takes the trace of the derivative of the tangential flux along
the two graph curves through the base point.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}
variable {f U : E3 → ℝ} {e : Fin 2 → E3}

/-- Linearize the scalar curvature under the vertical graph variation
whose normal speed is U. The base point has zero tangential velocity. -/
theorem jo_graph_operator
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0)
    (hf : ContDiffAt ℝ 2 f 0) (hU : ContDiffAt ℝ 2 U 0)
    (hx : f 0 = 0) (h0 : gradient f 0 = 0)
    (hft : ∀ᶠ y in 𝓝 (0 : E3), ⟪n, gradient f y⟫ = 0)
    (hUt : ∀ᶠ y in 𝓝 (0 : E3), ⟪n, gradient U y⟫ = 0) :
    let E := joMotionE n e (gradient U 0)
    let Z := fun i (s : ℝ) => (x + s • e i + f (s • e i) • n, joGraphN n f (s • e i))
    let flux := fun i s => joFlux F (Z i s) (joSurfaceGrad n f U (s • e i))
    HasDerivAt (fun t =>
      let h := joHeight f U t
      joCurvature F (x + h 0 • n, joGraphN n h 0) (E t) (joGraphColumns n (E t) h))
      (-((∑ i, ⟪e i, deriv (flux i) 0⟫) +
        joQ F (x,n) e (joGraphColumns n e f) * U 0)) 0 := by
  intro E Z flux
  have hd : (∑ i, ⟪e i, deriv (flux i) 0⟫) = joDiv F (x,n) e (joGraphColumns n e f)
      (gradient U 0) (fun i => D (gradient U) 0 (e i)) :=
    jo_graph_divergence hg hh hn ht hf hU hx h0 hUt
  rw [hd]
  exact jo_graph_linearization hg hh hn he ht hf hU hx h0 hft hUt

end RemovableSingularityLean.LocalGeometry
