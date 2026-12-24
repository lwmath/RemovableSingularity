/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SurfaceGaussRatio
public import RemovableSingularityLean.LocalGeometry.FlowCurvature
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Gauss equation for the graph Jacobi operator

§2. Differentiate normal orthogonality to express the shape
operator through the Hessian. On a surface, applying the shape operator
to both arguments of an alternating form multiplies it by Gauss curvature.
The resulting connection formula includes zero velocity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pair both sides with an arbitrary vector and apply the determinant rule
for alternating two-forms. No independence of the two arguments is needed. -/
private theorem det_smul_pair (hd : Module.finrank ℝ E = 2)
    (A : E →L[ℝ] E) (l : E →L[ℝ] ℝ) (v w : E) :
    A.det • (l v • w - l w • v) = l (A v) • A w - l (A w) • A v := by
  refine ext_inner_left ℝ fun z => ?_
  let B := Module.finBasisOfFinrankEq ℝ E hd
  let L : E →ₗ[ℝ] Fin 2 → ℝ :=
    LinearMap.pi ![l.toLinearMap, (innerSL ℝ z).toLinearMap]
  let F : E [⋀^Fin 2]→ₗ[ℝ] ℝ := Matrix.detRowAlternating.compLinearMap L
  have he (u : Fin 2 → E) : F u = l (u 0) * ⟪z, u 1⟫ - ⟪z, u 0⟫ * l (u 1) := by
    change Matrix.det (Matrix.of fun i => L (u i)) = _
    rw [Matrix.det_fin_two]
    rfl
  have hf : F (A.toLinearMap ∘ ![v, w]) = A.det * F ![v, w] := by
    rw [F.eq_smul_basis_det B, smul_apply, B.det_comp,
      smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  simp only [he, Function.comp_apply, ContinuousLinearMap.coe_coe, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hf
  simp only [real_inner_smul_right, inner_sub_right]
  rw [← mul_comm ⟪z, v⟫, ← mul_comm ⟪z, A v⟫]
  exact hf.symm

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)

theorem graphMetric_graphRieszRatio (p : Dual) (w : E) :
    graphMetric p w (graphRieszRatio p) = p w := by
  let a := (InnerProductSpace.toDual ℝ E).symm p
  have ha : p a = ‖p‖ ^ 2 := by
    calc
      _ = ⟪a, a⟫ := InnerProductSpace.toDual_symm_apply.symm
      _ = _ := by rw [real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  have h : 0 < 1 + ‖p‖ ^ 2 := by positivity
  rw [graphMetric, graphRieszRatio, real_inner_smul_right, real_inner_comm,
    InnerProductSpace.toDual_symm_apply, map_smul, smul_eq_mul, ha]
  field_simp

/-- The second fundamental form with the convention that the shape is `dn`. -/
theorem graphMetric_fderiv_graphNormalHorizontal (p q : Dual) (w : E) :
    graphMetric p (fderiv ℝ graphNormalHorizontal p q) w =
      -graphNormalVertical p * q w := by
  have hx := (contDiff_graphNormalHorizontal.differentiable (by simp) p).hasFDerivAt
  have hz := (contDiff_graphNormalVertical.differentiable (by simp) p).hasFDerivAt
  have hw := hasFDerivAt_const (𝕜 := ℝ) w p
  have hs := (hx.inner ℝ hw).add (hz.mul ((hasFDerivAt_id p).clm_apply hw))
  have he := hs.unique (show HasFDerivAt (fun r : Dual =>
      ⟪graphNormalHorizontal r, w⟫ + graphNormalVertical r * r w) 0 p from
    (hasFDerivAt_const _ _).congr_of_eventuallyEq
      (.of_forall fun r => graphNormal_orthogonal r w))
  have heq := DFunLike.congr_fun he q
  change ⟪graphNormalHorizontal p, (0 : E)⟫ + ⟪fderiv ℝ graphNormalHorizontal p q, w⟫ +
    (graphNormalVertical p * (p 0 + q w) + p w * fderiv ℝ graphNormalVertical p q) = 0 at heq
  rw [inner_zero_right, zero_add, map_zero, zero_add, graphNormal_deriv_tangent] at heq
  rw [graphMetric]
  linarith only [heq]

/-- The covariant derivative of the metric dual of the slope. -/
theorem fderiv_graphRieszRatio_add (p q : Dual) :
    fderiv ℝ graphRieszRatio p q + q (graphRieszRatio p) • graphRieszRatio p =
      -graphNormalVertical p • fderiv ℝ graphNormalHorizontal p q := by
  have he : fderiv ℝ graphNormalVertical p q =
      -graphNormalVertical p * q (graphRieszRatio p) := by
    rw [graphNormal_deriv_tangent, ← graphMetric_graphRieszRatio,
      graphMetric_fderiv_graphNormalHorizontal]
  have hx := contDiff_graphNormalHorizontal.differentiable (by simp) p
  have hz := contDiff_graphNormalVertical.differentiable (by simp) p
  have hd : fderiv ℝ graphRieszRatio p =
      -graphNormalVertical p • fderiv ℝ graphNormalHorizontal p +
        (-fderiv ℝ graphNormalVertical p).smulRight (graphNormalHorizontal p) := by
    rw [show graphRieszRatio (E := E) = fun r =>
      -graphNormalVertical r • graphNormalHorizontal r from funext graphRieszRatio_eq_normal,
      fderiv_fun_smul hz.fun_neg hx, fderiv_fun_neg]
  rw [hd, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply, he,
    graphRieszRatio_eq_normal]
  module

/-- In a graph-orthonormal frame the connection curvature term in the Jacobi
equation is exactly the surface operator with coefficient `det (dn)`. -/
theorem graph_curvature_identity (hd : Module.finrank ℝ E = 2)
    {p : Dual} {H : Hess} {P : E →L[ℝ] E}
    (hH : ∀ a b, H a b = H b a)
    (hp : ∀ a b, graphMetric p (P a) (P b) = ⟪a, b⟫) (v x : E) :
    P (surfaceJacobiOperator (graphGauss p H) (graphFrameInv p P v) x) =
      H v v • (fderiv ℝ graphRieszRatio p (H (P x)) +
        H (P x) (graphRieszRatio p) • graphRieszRatio p) -
      H v (P x) • (fderiv ℝ graphRieszRatio p (H v) +
        H v (graphRieszRatio p) • graphRieszRatio p) := by
  let l := (graphMetricForm p).flip v
  have hl (w : E) : l w = graphMetric p w v := rfl
  have hv : ‖graphFrameInv p P v‖ ^ 2 = l v := by
    rw [← real_inner_self_eq_norm_sq, inner_graphFrameInv, graphFrameInv_right hp, hl]
  have hw : ⟪graphFrameInv p P v, x⟫ = l (P x) := by
    rw [inner_graphFrameInv, hl, graphMetric, graphMetric, real_inner_comm, mul_comm]
  simp only [surfaceJacobiOperator, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply, map_smul, map_sub, hv, hw, graphFrameInv_right hp]
  rw [graphGauss, det_smul_pair hd, hl, hl, graphShape, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, graphMetric_fderiv_graphNormalHorizontal,
    graphMetric_fderiv_graphNormalHorizontal, fderiv_graphRieszRatio_add,
    fderiv_graphRieszRatio_add, hH (P x) v]
  module

end RemovableSingularityLean.LocalGeometry
