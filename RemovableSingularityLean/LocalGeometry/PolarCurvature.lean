/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarFrame
public import Mathlib.LinearAlgebra.Matrix.Trace
import RemovableSingularityLean.LocalGeometry.SurfaceGauss
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvature ceiling from the stationary trace in a graph frame

§2. Use the discriminant of the weighted shape matrix
to obtain the upper bound needed for comparison, in any orthonormal
tangent frame. This avoids diagonalizing a varying family of matrices.
The stationary trace equation and ellipticity remain explicit inputs.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Only the quadratic form lower bound enters the comparison constant. -/
theorem polar_det_le_of_trace (A P : Mat) {m H : ℝ} (hm : 0 < m)
    (ha : A 1 0 = A 0 1) (hp : P 1 0 = P 0 1)
    (hell : ∀ s t : ℝ, m * (s ^ 2 + t ^ 2) ≤
      P 0 0 * s ^ 2 + 2 * P 0 1 * s * t + P 1 1 * t ^ 2)
    (htr : |(P * A).trace| ≤ H) : A.det ≤ H ^ 2 / (4 * m ^ 2) := by
  have hm₀ : m ≤ P 0 0 := by simpa using hell 1 0
  have hp₀ := hm.trans_le hm₀
  have hdet : m ^ 2 ≤ P.det := by
    have h := hell (P 0 1) (-(P 0 0))
    have h' : m * P 0 0 ≤ P.det := by
      apply le_of_mul_le_mul_left _ hp₀
      rw [Matrix.det_fin_two, hp]
      linarith only [h, mul_nonneg hm.le (sq_nonneg (P 0 1))]
    exact (by rw [sq]; exact mul_le_mul_of_nonneg_left hm₀ hm.le : m ^ 2 ≤ m * P 0 0).trans h'
  have hdisc : P 0 0 ^ 2 * ((P * A).trace ^ 2 - 4 * P.det * A.det) =
      (P 0 0 * (P * A).trace - 2 * P.det * A 1 1) ^ 2 +
        4 * P.det * (P 0 0 * A 0 1 + P 0 1 * A 1 1) ^ 2 := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      hp, ha]
    ring
  have hdis : 0 ≤ (P * A).trace ^ 2 - 4 * P.det * A.det := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hp₀)
    rw [hdisc]
    exact add_nonneg (sq_nonneg _) (mul_nonneg
      (mul_nonneg (by norm_num) ((sq_nonneg m).trans hdet)) (sq_nonneg _))
  apply (le_div_iff₀ (by positivity : 0 < 4 * m ^ 2)).mpr
  rcases le_total A.det 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (sq_nonneg H)
  · have hH := sq_le_sq.mpr (htr.trans (le_abs_self H))
    linarith only [hdis, hH, mul_le_mul_of_nonneg_right hdet h]

/-- Matrix of the actual graph shape operator in a chosen tangent basis. -/
@[expose] noncomputable def polarShapeMatrix (u : E → ℝ) (x : E)
    (b : Module.Basis (Fin 2) ℝ E) : Mat :=
  LinearMap.toMatrix b b
    (graphShape (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x)).toLinearMap

theorem graphGauss_le_of_trace {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (b : Module.Basis (Fin 2) ℝ E)
    (hb : ∀ i v, b.repr v i = graphMetric (fderiv ℝ u x) v (b i))
    (P : Mat) {m H : ℝ} (hm : 0 < m) (hp : P 1 0 = P 0 1)
    (hell : ∀ s t : ℝ, m * (s ^ 2 + t ^ 2) ≤
      P 0 0 * s ^ 2 + 2 * P 0 1 * s * t + P 1 1 * t ^ 2)
    (htr : |(P * polarShapeMatrix u x b).trace| ≤ H) :
    graphGauss (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x) ≤ H ^ 2 / (4 * m ^ 2) := by
  have ha : polarShapeMatrix u x b 1 0 = polarShapeMatrix u x b 0 1 := by
    simp only [polarShapeMatrix, LinearMap.toMatrix_apply, hb, graphShape,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      graphMetric_fderiv_graphNormalHorizontal]
    rw [hu.isSymmSndFDerivAt (by simp) (b 0) (b 1)]
  have h := polar_det_le_of_trace _ P hm ha hp hell htr
  rw [polarShapeMatrix, LinearMap.det_toMatrix] at h
  exact h

end RemovableSingularityLean.LocalGeometry
