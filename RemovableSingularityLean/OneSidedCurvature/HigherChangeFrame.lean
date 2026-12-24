/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFrame
import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Changing the orthonormal frame

§4. A change of tangent frame acts by orthogonal conjugation
on the restricted Hessian and its positive root. The determinant of the
restricted Hessian therefore depends only on the normal line and the
ambient Hessian.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
variable {n : E3} {e u : Fin 2 → E3} {R : Mat}

private theorem higher_cross_orthogonal (hn : ‖n‖ = 1)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hu : Orthonormal ℝ u) (hv : ∀ i, ⟪n,u i⟫ = 0) :
    let Q : Mat := Matrix.of fun i j => ⟪u i,e j⟫
    Q * Q.transpose = 1 := by
  intro Q
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp hu]
  change ∑ k, ⟪u i,e k⟫ * ⟪u j,e k⟫ = ⟪u i,u j⟫
  calc
    _ = ⟪∑ k, ⟪u i,e k⟫ • e k,u j⟫ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_left, real_inner_comm (u j)]
    _ = _ := by rw [jo_tangent_expansion hn he ht (hv i)]

/-- The transformation law for the actual frame Hessian, in both orientations. -/
theorem higher_hessian_change (hn : ‖n‖ = 1)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hu : Orthonormal ℝ u) (hv : ∀ i, ⟪n,u i⟫ = 0) (g : E3 → ℝ) :
    let Q : Mat := Matrix.of fun i j => ⟪u i,e j⟫
    Q * Q.transpose = 1 ∧ Q.transpose * Q = 1 ∧
      frameHessian g n u = Q * frameHessian g n e * Q.transpose := by
  intro Q
  refine ⟨higher_cross_orthogonal hn he ht hu hv, ?_, ?_⟩
  · have hq : Q.transpose = Matrix.of fun i j => ⟪e i,u j⟫ :=
      Matrix.ext fun i j => real_inner_comm (e i) (u j)
    have h := higher_cross_orthogonal hn hu hv he ht
    dsimp only at h
    rw [← hq, Matrix.transpose_transpose] at h
    exact h
  · ext i j
    let G := fderiv ℝ (fderiv ℝ g) n
    calc
      G (u i) (u j) = G (∑ k, ⟪u i,e k⟫ • e k) (∑ k, ⟪u j,e k⟫ • e k) := by
        rw [jo_tangent_expansion hn he ht (hv i), jo_tangent_expansion hn he ht (hv j)]
      _ = _ := by
        simp only [G, Q, frameHessian, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        ring

theorem higher_det_change (hr : R * R.transpose = 1) (P : Mat) :
    (R * P * R.transpose).det = P.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hr, Matrix.det_one,
    one_mul]

theorem higherRoot_change (hr : R * R.transpose = 1) (hr' : R.transpose * R = 1) (P : Mat) :
    higherRoot (R * P * R.transpose) = R * higherRoot P * R.transpose := by
  rw [higherRoot, Matrix.trace_mul_cycle, hr', one_mul, higher_det_change hr, higherRoot,
    mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, hr]

/-- Conjugate the two inputs and hence the whole trace-free tensor. -/
theorem higherTensor_change (hr : R * R.transpose = 1) (hr' : R.transpose * R = 1)
    (P A : Mat) (h : ℝ) :
    higherTensor (R * P * R.transpose) (R * A * R.transpose) h =
      R * higherTensor P A h * R.transpose := by
  have hm (X Y : Mat) :
      R * X * R.transpose * (R * Y * R.transpose) = R * (X * Y) * R.transpose := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (R * X), hr', mul_one, mul_assoc R X Y]
  rw [higherTensor, higherRoot_change hr hr', hm, hm, higherTensor, mul_add, add_mul,
    mul_smul_comm, mul_one, smul_mul_assoc, hr]

end RemovableSingularityLean.OneSidedCurvature
