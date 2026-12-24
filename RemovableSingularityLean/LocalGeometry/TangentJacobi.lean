/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentDisk
public import RemovableSingularityLean.LocalGeometry.PolarEstimates
import RemovableSingularityLean.LocalGeometry.SurfaceGauss
import Mathlib.Tactic.Linarith

/-!
# Angular Jacobi estimate on the tangent disk

§2. The graph metric dominates the coordinate metric. Pairing the
shape operator with its own image therefore bounds each coordinate column
by the Hessian bound of the disk. Applying the scalar comparison to this
matrix gives a uniform quadratic error along rays in the disk.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The horizontal part of the unit normal has differential of norm at most one. -/
theorem norm_fderiv_graphNormalHorizontal_apply_le (p q : E →L[ℝ] ℝ) :
    ‖fderiv ℝ graphNormalHorizontal p q‖ ≤ ‖q‖ := by
  let v := fderiv ℝ graphNormalHorizontal p q
  have hn : graphNormalVertical p ≤ 1 := by
    have hu := graphNormal_unit p
    exact le_of_sq_le_sq (by linarith only [hu, sq_nonneg ‖graphNormalHorizontal p‖]) zero_le_one
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · exact hv.symm.trans_le (norm_nonneg q)
  have he : ‖v‖ ^ 2 + p v * p v = -graphNormalVertical p * q v := by
    simpa only [graphMetric, real_inner_self_eq_norm_sq, v] using
      graphMetric_fderiv_graphNormalHorizontal p q v
  apply le_of_mul_le_mul_right _ hv
  calc
    ‖v‖ * ‖v‖ ≤ -graphNormalVertical p * q v := by
      rw [← sq, ← he]
      exact le_add_of_nonneg_right (mul_self_nonneg _)
    _ ≤ |-graphNormalVertical p * q v| := le_abs_self _
    _ ≤ ‖q v‖ := by
      rw [abs_mul, abs_neg, abs_of_pos (graphNormalVertical_pos p), Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hn
    _ ≤ ‖q‖ * ‖v‖ := q.le_opNorm _

/-- A Euclidean orthonormal basis suffices for the determinant estimate,
even when the basis is not orthonormal in the graph metric. -/
theorem polarShapeMatrix_sq_sum_le {u : E → ℝ} {a : E} {H : ℝ}
    (b : OrthonormalBasis (Fin 2) ℝ E) (hh : ‖fderiv ℝ (fderiv ℝ u) a‖ ≤ H) :
    ∑ i, ∑ k, polarShapeMatrix u a b.toBasis i k ^ 2 ≤ (2 * H) ^ 2 := by
  have h (i k : Fin 2) : polarShapeMatrix u a b.toBasis i k ^ 2 ≤ H ^ 2 := by
    refine sq_le_sq.mpr (le_trans ?_ (le_abs_self H))
    rw [polarShapeMatrix, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
      b.repr_apply_apply, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.norm_eq_one, one_mul, graphShape, ContinuousLinearMap.comp_apply]
    refine (norm_fderiv_graphNormalHorizontal_apply_le _ _).trans
      (((fderiv ℝ (fderiv ℝ u) a).le_opNorm _).trans ?_)
    rwa [b.norm_eq_one, mul_one]
  simp only [Fin.sum_univ_two]
  linarith only [h 0 0, h 0 1, h 1 0, h 1 1]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- Normalized angular variation along a short ray on the constructed disk. -/
theorem IsTangentGraphDisk.jacobi_ratio {S : Set Space} {x n : Space}
    {i : Plane →ₗᵢ[ℝ] Space} {u : Plane → ℝ} {R H : ℝ}
    {F W : ℝ × ℝ → Plane} {θ t : ℝ} {I : Set ℝ} {j d : ℝ → ℝ} {N : ℝ → Plane}
    (h : IsTangentGraphDisk S x i n u R H) (hray : IsGraphPolarRay u F W θ I j d N)
    (ht : 0 < t) (hs : Icc 0 t ⊆ I) (hm : ∀ s ∈ Icc 0 t, F (s, θ) ∈ ball 0 R)
    (hsmall : t * H ≤ 1 / 4) :
    |j t / t - 1| ≤ (2 * H) ^ 2 * t ^ 2 := by
  obtain ⟨_, _, _, _, _, _, hh, _⟩ := h
  refine hray.ratio_of_shape_bound ht hs ?_ ?_
  · intro s hs'
    exact ⟨_, polarShapeMatrix_sq_sum_le (EuclideanSpace.basisFun (Fin 2) ℝ) (hh _ (hm s hs'))⟩
  have hH := (norm_nonneg (fderiv ℝ (fderiv ℝ u) (F (0, θ)))).trans
    (hh _ (hm _ (left_mem_Icc.mpr ht.le)))
  linarith only [pow_le_pow_left₀ (mul_nonneg ht.le hH) hsmall 2]

end RemovableSingularityLean.LocalGeometry
