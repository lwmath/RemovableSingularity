/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFrame
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Rotation of the two tangent Hessian entries

The angular derivatives of the transverse and mixed entries follow
from the rotation of the frame. The trace and determinant do not
depend on the angle.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open RemovalCriteria

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Transverse entry in the frame rotated through angle t. -/
@[expose] noncomputable def fluxRotD (P : Mat) (t : ℝ) : ℝ :=
  frameQuadratic P (-Real.sin t) (Real.cos t)

/-- Mixed entry of a symmetric form in the rotated frame. -/
@[expose] noncomputable def fluxRotB (P : Mat) (t : ℝ) : ℝ :=
  (P 1 1 - P 0 0) * Real.sin t * Real.cos t + P 0 1 * (Real.cos t ^ 2 - Real.sin t ^ 2)

theorem flux_rotate_frame {P : Mat} (hp : P.IsSymm) (t : ℝ) :
    let d := fluxRotD P t
    let b := fluxRotB P t
    HasDerivAt (fluxRotD P) (-2*b) t ∧ HasDerivAt (fluxRotB P) (2*d - P.trace) t ∧
      (P.trace - d)*d - b^2 = P.det := by
  intro d b
  let c := frameQuadratic P (Real.cos t) (Real.sin t)
  have htr : c + d = P.trace := by
    calc
      c + d = (P 0 0 + P 1 1) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
        simp only [c,d,fluxRotD,frameQuadratic]
        ring
      _ = P.trace := by rw [Real.sin_sq_add_cos_sq,mul_one,Matrix.trace_fin_two]
  have hs := Real.hasDerivAt_sin t
  have hc := Real.hasDerivAt_cos t
  refine ⟨?_,?_,?_⟩
  · have hd := (((hs.neg.pow 2).const_mul (P 0 0)).add
        ((hs.neg.const_mul (P 0 1 + P 1 0)).mul hc)).add ((hc.pow 2).const_mul (P 1 1))
    convert hd using 1
    · rfl
    simp only [b,fluxRotB,hp.apply 0 1,Pi.neg_apply]
    ring
  · have hb := ((hs.const_mul (P 1 1 - P 0 0)).mul hc).add
      (((hc.pow 2).sub (hs.pow 2)).const_mul (P 0 1))
    rw [← htr]
    convert hb using 1
    · rfl
    simp only [c,d,fluxRotD,frameQuadratic,hp.apply 0 1]
    ring
  · rw [← htr,add_sub_cancel_right]
    calc
      c*d - b^2 = P.det * (Real.sin t ^ 2 + Real.cos t ^ 2)^2 := by
        simp only [c,d,b,fluxRotD,fluxRotB,frameQuadratic,Matrix.det_fin_two,hp.apply 0 1]
        ring
      _ = P.det := by rw [Real.sin_sq_add_cos_sq,one_pow,mul_one]

theorem flux_rotate_hessian {g : E3 → ℝ} {n : E3} {e : Fin 2 → E3}
    (hp : (frameHessian g n e).IsSymm) (t : ℝ) :
    let P := frameHessian g n e
    let E := Real.cos t • e 0 + Real.sin t • e 1
    let V := (-Real.sin t) • e 0 + Real.cos t • e 1
    let H := fderiv ℝ (fderiv ℝ g) n
    H V V = fluxRotD P t ∧ H E V = fluxRotB P t := by
  intro P E V H
  have he : H (e 1) (e 0) = H (e 0) (e 1) := hp.apply 0 1
  constructor
  · simp only [P,V,H,fluxRotD,frameQuadratic,frameHessian,Matrix.of_apply,map_add,map_smul,
      add_apply,smul_apply,smul_eq_mul]
    ring
  · simp only [P,E,V,fluxRotB,frameHessian,Matrix.of_apply,map_add,map_smul,
      add_apply,smul_apply,smul_eq_mul,he]
    unfold H
    ring

end RemovableSingularityLean.IntrinsicFlux
