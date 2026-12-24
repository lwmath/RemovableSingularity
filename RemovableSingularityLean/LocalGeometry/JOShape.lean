/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOShapeFrame
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Module

/-!
# Shape derivative in a moving orthonormal frame

§2. The shape vector is the negative graph Hessian
applied to the horizontal input and projected onto the moving
tangent plane, divided by the graph area factor. The projection
also contributes the normal part of the ambient derivative.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff


/-- Extension by zero on the normal of a map on the tangent plane. -/
@[expose] noncomputable def joColumn (e A : Fin 2 → E3) : E3 →L[ℝ] E3 :=
  ∑ j, (toDual ℝ E3 (e j)).smulRight (A j)

theorem jo_column_apply (e A : Fin 2 → E3) (v : E3) :
    joColumn e A v = ∑ j, ⟪v,e j⟫ • A j := by
  simp only [joColumn, sum_apply, ContinuousLinearMap.smulRight_apply, toDual_apply_apply,
    real_inner_comm v]

theorem jo_column_frame {e : Fin 2 → E3} (he : Orthonormal ℝ e) (A : Fin 2 → E3) (i) :
    joColumn e A (e i) = A i := by
  simp [jo_column_apply, orthonormal_iff_ite.mp he, ite_smul]

/-- Negative horizontal Hessian of the moving graph at its center. -/
@[expose] noncomputable def joMotionL (e A B : Fin 2 → E3) (u t : ℝ) : E3 →L[ℝ] E3 :=
  let T := joColumn e A
  T - t • (joColumn e B + u • T.comp T)

/-- Ambient shape columns for the graph in the transported frame. -/
@[expose] noncomputable def joMotionS (n : E3) (e A : Fin 2 → E3) (g : E3)
    (B : Fin 2 → E3) (u t : ℝ) (i : Fin 2) : E3 :=
  let v := joMotionN n g t
  let w := joMotionL e A B u t (joMotionE n e g t i)
  joSlopeScale (t • g) • (w - ⟪v,w⟫ • v)

variable {n g : E3} {e A B : Fin 2 → E3}

private theorem motion_column_deriv (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (g : E3) (A B : Fin 2 → E3) (u : ℝ) (i : Fin 2) :
    HasDerivAt (fun t => joMotionL e A B u t (joMotionE n e g t i))
      (-(B i) - u • joColumn e A (A i)) 0 := by
  let T := joColumn e A
  let M := joColumn e B + u • T.comp T
  have h := jo_frame_deriv hn ht g i
  have hT : T n = 0 := by simp [T, jo_column_apply, ht]
  have h0 := (jo_motion_zero ht g).2
  have hA := (T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h)
  have hM := (M.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h)
  have hd := hA.sub ((hasDerivAt_id' (0 : ℝ)).smul hM)
  convert! hd using 1
  simp [Function.comp_apply, h0, hT, M, T, jo_column_frame he]
  module

private theorem motion_shape_deriv (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (ha : ∀ i, ⟪n,A i⟫ = 0)
    (g : E3) (u : ℝ) (hb : ∀ i, ⟪n,B i⟫ = 0) (i : Fin 2) :
    HasDerivAt (fun t => joMotionS n e A g B u t i)
      (-(B i) - u • (∑ j, ⟪A i,e j⟫ • A j) + ⟪g,A i⟫ • n) 0 := by
  have hW := motion_column_deriv hn he ht g A B u i
  have hv := jo_normal_deriv n g
  have h := (jo_scale_deriv g).smul (hW.sub ((hv.inner ℝ hW).smul hv))
  have h0 := jo_motion_zero ht g
  have h1 : joMotionL e A B u 0 (joMotionE n e g 0 i) = A i := by
    simp [joMotionL, h0.2, jo_column_frame he]
  have h2 : ⟪n,joColumn e A (A i)⟫ = 0 := by
    simp only [jo_column_apply, inner_sum, real_inner_smul_right, ha, mul_zero, Finset.sum_const_zero]
  rw [← jo_column_apply]
  convert! h using 1
  simp [h0.1, h1, joSlopeScale, inner_add_right, inner_neg_right,
    inner_neg_left, real_inner_smul_right, ha, hb, h2, sub_eq_add_neg]

/-- The three simultaneous variation formulas, including the normal
component of the ambient derivative of the shape columns. -/
theorem jo_shape_motion (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (ha : ∀ i, ⟪n,A i⟫ = 0)
    (_hg : ⟪n,g⟫ = 0) (u : ℝ) (B : Fin 2 → E3) (hb : ∀ i, ⟪n,B i⟫ = 0) :
    joMotionN n g 0 = n ∧ joMotionE n e g 0 = e ∧ joMotionS n e A g B u 0 = A ∧
    HasDerivAt (joMotionN n g) (-g) 0 ∧
    (∀ i, HasDerivAt (fun t => joMotionE n e g t i) (⟪g,e i⟫ • n) 0) ∧
    (∀ i, HasDerivAt (fun t => joMotionS n e A g B u t i)
      (-(B i) - u • (∑ j, ⟪A i,e j⟫ • A j) + ⟪g,A i⟫ • n) 0) := by
  obtain ⟨hv, hE⟩ := jo_motion_zero ht g
  refine ⟨hv, hE, ?_, jo_normal_deriv n g, jo_frame_deriv hn ht g,
    motion_shape_deriv hn he ht ha g u hb⟩
  ext1 i
  simp [joMotionS, joMotionL, joSlopeScale, hv, hE, ha, jo_column_frame he]

end RemovableSingularityLean.LocalGeometry
