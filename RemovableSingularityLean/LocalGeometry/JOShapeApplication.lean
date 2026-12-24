/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOShapeGraph
public import RemovableSingularityLean.LocalGeometry.JOLinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Negative linearization along the graph variation

§2. Vary a C² tangent graph by its vertical velocity
corresponding to a specified normal speed. The curvature on the
left uses the perturbed position, oriented graph normal and the
actual differential of that normal on the moving frame.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff


local notation "D" => fderiv ℝ

/-- At the center of a tangent graph, the negative linearization of
anisotropic curvature is the Jacobi operator. The chart and scalar
speed are extended constantly along the original normal. -/
theorem jo_graph_linearization {F : E3 → E3 → ℝ} {x n : E3} {e : Fin 2 → E3}
    {f U : E3 → ℝ} (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hf : ContDiffAt ℝ 2 f 0) (hU : ContDiffAt ℝ 2 U 0)
    (hx : f 0 = 0) (h0 : gradient f 0 = 0)
    (hft : ∀ᶠ y in 𝓝 (0 : E3), ⟪n,gradient f y⟫ = 0)
    (hUt : ∀ᶠ y in 𝓝 (0 : E3), ⟪n,gradient U y⟫ = 0) :
    let E := joMotionE n e (gradient U 0)
    let B := fun i => D (gradient U) 0 (e i)
    HasDerivAt (fun t =>
      let h := joHeight f U t
      joCurvature F (x + h 0 • n, joGraphN n h 0) (E t) (joGraphColumns n (E t) h))
      (-joJacobi F (x,n) e (joGraphColumns n e f) (U 0) (gradient U 0) B) 0 := by
  intro E B
  let A := fun i => -(D (gradient f) 0 (e i))
  have ha (i) : ⟪n,A i⟫ = 0 := by
    unfold A
    rw [inner_neg_right, (jo_horizontal_hessian hf hft).1, neg_zero]
  have hs (i j) : ⟪A i,e j⟫ = ⟪A j,e i⟫ := by
    unfold A
    rw [inner_neg_left, inner_neg_left, jo_grad_inner hf, jo_grad_inner hf,
      hf.isSymmSndFDerivAt (by norm_num) _ _]
  have hb (i) : ⟪n,B i⟫ = 0 := (jo_horizontal_hessian hU hUt).1 _
  rw [jo_graph_columns_zero hn he ht hf h0 hft]
  apply (jo_linearization hg hh hn he ht ha hs hUt.self_of_nhds (U 0) B hb).congr_of_eventuallyEq
  filter_upwards with t
  have hm := jo_motion_data hn he ht hf hU h0 hft hUt t
  have hp : joHeight f U t 0 • n = t • (U 0 • n) := by
    simp [joHeight, joVerticalSpeed, hx, h0, smul_smul]
  dsimp only [E]
  rw [hp, hm.1, hm.2.2.2.2.2]

end RemovableSingularityLean.LocalGeometry
