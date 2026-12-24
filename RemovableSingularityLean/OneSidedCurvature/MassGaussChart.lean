/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassGauss
public import RemovableSingularityLean.OneSidedCurvature.MassFlowChart
public import RemovableSingularityLean.LocalGeometry.GraphShape
import RemovableSingularityLean.LocalGeometry.JOTangent
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The same Gauss curvature in every graph chart

§2 and §4. Lift the upward graph normal and its
derivative by the fixed frame of the chart. The horizontal component
of the derivative is the graph shape endomorphism.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature.MassChart

open Set Filter Topology LocalGeometry
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D₁" => fderiv ℝ

variable {S : Set E3} (c : MassChart S) {a : Plane}

private theorem frame_inner (v w : Plane) (r s : ℝ) :
    ⟪c.i v + r • c.n, c.i w + s • c.n⟫ = ⟪v, w⟫ + r * s := by
  rw [inner_add_left, inner_add_right, inner_add_right, c.i.inner_map_map,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm c.n (c.i v), c.ortho, c.ortho,
    real_inner_self_eq_norm_sq, c.unit, one_pow, mul_one, mul_zero, mul_zero,
    add_zero, zero_add]

/-- At every point in a chart, including points away from its center,
the coefficient in the graph Jacobi equation is the surface curvature. -/
theorem graphGauss_eq (hs : embedded_surface S) (ha : a ∈ c.D) :
    graphGauss (D₁ c.u a) (D₁ (D₁ c.u) a) = massGauss S (c.X a) := by
  have hu := c.graph.2.1.contDiffAt (c.graph.1.mem_nhds ha)
  have hc : ContDiffAt ℝ 2 c.X a :=
    contDiffAt_const.add (c.i.toContinuousLinearMap.contDiff.contDiffAt.add
      (hu.smul contDiffAt_const))
  have hm : ∀ᶠ y in 𝓝 a, c.X y ∈ S :=
    (c.graph.1.eventually_mem ha).mono fun _ hy => c.graph.2.2.2.1 hy
  have hi : Function.Injective (D₁ c.X a) := by
    have h (v w : Plane) : ⟪c.i v, D₁ c.X a w⟫ = ⟪v, w⟫ := by
      rw [X, fderiv_tangentGraph_apply c.o c.i c.n (hu.differentiableAt (by decide)),
        inner_add_right, real_inner_smul_right, real_inner_comm c.n (c.i v), c.ortho,
        mul_zero, add_zero, c.i.inner_map_map]
    intro v w e
    exact ext_inner_left ℝ fun z => by rw [← h, ← h z w, e]
  let N := fun q => c.i (graphNormalHorizontal (D₁ c.u q)) +
    graphNormalVertical (D₁ c.u q) • c.n
  have hn : ‖N a‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, one_pow]
    unfold N
    rw [c.frame_inner, real_inner_self_eq_norm_sq, ← sq, graphNormal_unit]
  have ht : ∀ᶠ q in 𝓝 a, ∀ v, ⟪N q, D₁ c.X q v⟫ = 0 := by
    filter_upwards [hu.eventually (by simp)] with q hq v
    unfold N
    rw [X, fderiv_tangentGraph_apply c.o c.i c.n (hq.differentiableAt (by decide)),
      c.frame_inner, graphNormal_orthogonal]
  let A := graphShape (D₁ c.u a) (D₁ (D₁ c.u) a)
  have hd := hasFDerivAt_graphNormal hu
  have hN : HasFDerivAt N (c.i.toContinuousLinearMap.comp A +
      ((D₁ c.u a).comp A).smulRight c.n) a :=
    (c.i.toContinuousLinearMap.hasFDerivAt.comp a hd.fst).add (hd.snd.smul_const c.n)
  have he (v : Plane) : D₁ c.X a (A v) = D₁ N a v := by
    rw [X, fderiv_tangentGraph_apply c.o c.i c.n (hu.differentiableAt (by decide)), hN.fderiv]
    rfl
  refine (massGauss_eq_det hs hm hc hi hn ht.self_of_nhds (B := A) ?_).symm
  intro v w
  rw [he, jo_shape_entry hc hN.differentiableAt ht]

end RemovableSingularityLean.OneSidedCurvature.MassChart
