/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapNormal
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The normal graph in an orthonormal tangent frame

The determinant and cofactor in `normalL` (§2) give the
coefficients of `gapJet`. The bounds used in §2 hold in any
orthonormal frame. The matrix norm here is the Frobenius norm. In a principal
frame this is the Euclidean norm of the pair of principal curvatures.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Matrix WithLp
open scoped Matrix.Norms.Frobenius

variable (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- The cofactor matrix acting on the tangent plane. Its entries are the
signed minors, i.e. the transpose of the adjugate. -/
@[expose] noncomputable def gapFrameCofactor :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin A.adjugateᵀ).toContinuousLinearMap

/-- In two dimensions the coefficients of the determinant are the trace and determinant. -/
theorem gapFrame_det (z : ℝ) :
    (1 + z • A).det = 1 + z * A.trace + z ^ 2 * A.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

/-- The cofactor is affine in the height even when the matrix is singular. -/
theorem gapFrame_cofactor (z : ℝ) :
    (1 + z • A).adjugateᵀ = 1 + z • A.adjugateᵀ := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.adjugate_fin_two]

/-- The cofactor term in the normal graph acts on the slope as `I + z D`. -/
theorem gapFrame_cofactor_apply (z : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    gapFrameCofactor (1 + z • A) v = v + z • gapFrameCofactor A v := by
  unfold gapFrameCofactor
  rw [gapFrame_cofactor, map_add, map_smul, map_add, map_smul]
  change Matrix.toLpLin 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) v + _ = _
  rw [Matrix.toLpLin_one]
  rfl

/-- The polynomial jet is the position and the area vector of §2
in tangent coordinates. -/
theorem gapJet_eq_of_frame {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (x n : W) (i : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] W)
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    gapJet x n i (gapFrameCofactor A) A.trace A.det p =
      (x + p.1 • n, (1 + p.1 • A).det • n - i (gapFrameCofactor (1 + p.1 • A) p.2)) := by
  rw [gapFrame_det, gapFrame_cofactor_apply]
  rfl

private theorem frame_norm_sq :
    ‖A‖ ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + (A 1 0 ^ 2 + A 1 1 ^ 2) := by
  simp only [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (by positivity)

private theorem frame_cofactor_norm :
    ‖A.adjugateᵀ‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_transpose, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    frame_norm_sq, frame_norm_sq, Matrix.adjugate_fin_two]
  simp
  ring

/-- Operator norm of the cofactor and the scalar coefficient bounds for
the normal graph. No choice or continuity of eigenvectors is needed. -/
theorem gapFrame_bounds :
    ‖gapFrameCofactor A‖ ≤ ‖A‖ ∧ |A.trace| ≤ 2 * ‖A‖ ∧ |A.det| ≤ ‖A‖ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    have h := Matrix.frobenius_norm_mul A.adjugateᵀ (Matrix.replicateCol Unit (ofLp v))
    rw [← Matrix.replicateCol_mulVec, Matrix.frobenius_norm_replicateCol,
      Matrix.frobenius_norm_replicateCol, toLp_ofLp, frame_cofactor_norm] at h
    exact h
  · rw [Matrix.trace_fin_two, two_mul]
    exact (abs_add_le _ _).trans (add_le_add (A.norm_apply_le_frobenius_norm 0 0)
      (A.norm_apply_le_frobenius_norm 1 1))
  · have ha := sq_nonneg ‖A‖
    rw [frame_norm_sq] at ha
    rw [Matrix.det_fin_two, frame_norm_sq, abs_le]
    constructor
    · linarith only [ha, sq_nonneg (A 0 0 + A 1 1), sq_nonneg (A 0 1 - A 1 0)]
    · linarith only [ha, sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]

/-- For a diagonal shape operator the cofactor interchanges the principal curvatures. -/
theorem gapFrame_principal_cofactor (κ v : EuclideanSpace ℝ (Fin 2)) :
    gapFrameCofactor (Matrix.diagonal (ofLp κ)) v = !₂[κ 1 * v 0, κ 0 * v 1] := by
  change Matrix.toLpLin 2 2 (Matrix.diagonal (ofLp κ)).adjugateᵀ v = _
  rw [Matrix.toLpLin_apply, Matrix.adjugate_fin_two]
  ext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Principal frame specialization with the two principal curvatures as input. -/
theorem gapFrame_principal_bounds (κ : EuclideanSpace ℝ (Fin 2)) :
    ‖gapFrameCofactor (Matrix.diagonal (ofLp κ))‖ ≤ ‖κ‖ ∧
      |κ 0 + κ 1| ≤ 2 * ‖κ‖ ∧ |κ 0 * κ 1| ≤ ‖κ‖ ^ 2 := by
  simpa only [Matrix.frobenius_norm_diagonal, toLp_ofLp, Matrix.trace_diagonal,
    Matrix.det_diagonal, Fin.sum_univ_two, Fin.prod_univ_two] using
    gapFrame_bounds (Matrix.diagonal (ofLp κ))

end RemovableSingularityLean.LocalGeometry
