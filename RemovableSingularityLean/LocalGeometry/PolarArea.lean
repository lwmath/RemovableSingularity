/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarMetric
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Ring

/-!
# Graph area density in a polar chart

§2. Compute the pullback of the graph metric in the two parameter directions.
The determinant factorization also holds at a singular differential.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Module InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant of the metric of a scalar graph in an orthonormal basis of its base. -/
theorem det_graphMetricForm (b : OrthonormalBasis (Fin 2) ℝ E) (p : E →L[ℝ] ℝ) :
    (LinearMap.BilinForm.toMatrix b.toBasis (graphMetricForm p).toBilinForm).det =
      1 + ‖p‖ ^ 2 := by
  have hp : (p (b 0)) ^ 2 + (p (b 1)) ^ 2 = ‖p‖ ^ 2 := by
    simpa only [Fin.sum_univ_two, toDual_symm_apply, Real.norm_eq_abs, sq_abs,
      LinearIsometryEquiv.norm_map] using b.sum_sq_norm_inner_left ((toDual ℝ E).symm p)
  rw [← hp, Matrix.det_fin_two]
  simp only [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
    graphMetricForm_apply, graphMetric, OrthonormalBasis.coe_toBasis, b.inner_eq_ite,
    ite_true, zero_ne_one, one_ne_zero, ite_false]
  ring

/-- The square root of the polar Gram determinant equals the absolute coordinate
Jacobian times the graph area per unit base area. -/
theorem polarDensity_eq_abs_det_mul (b : OrthonormalBasis (Fin 2) ℝ E)
    (p : E →L[ℝ] ℝ) (L : (ℝ × ℝ) →L[ℝ] E) :
    polarDensity p L =
      |(LinearMap.toMatrix (Basis.finTwoProd ℝ) b.toBasis L.toLinearMap).det| *
        Real.sqrt (1 + ‖p‖ ^ 2) := by
  let c := Basis.finTwoProd ℝ
  let B := (graphMetricForm p).toBilinForm
  have h : polarDensity p L =
      Real.sqrt (LinearMap.BilinForm.toMatrix c (B.comp L.toLinearMap L.toLinearMap)).det := by
    simp only [polarDensity, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, c, LinearMap.BilinForm.toMatrix_apply, Basis.finTwoProd_zero,
      Basis.finTwoProd_one, LinearMap.BilinForm.comp_apply]
    rfl
  rw [h, LinearMap.BilinForm.toMatrix_comp b.toBasis, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_graphMetricForm, mul_right_comm, ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end RemovableSingularityLean.LocalGeometry
