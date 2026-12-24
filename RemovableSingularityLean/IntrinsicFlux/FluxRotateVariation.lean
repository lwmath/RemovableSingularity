/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRotate
public import RemovableSingularityLean.IntrinsicFlux.FluxLExpansion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rotation of the normal variation

The transverse component of a normal variation in a rotated frame is
the corresponding quadratic form. The determinant variation does not
change under this rotation.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

theorem flux_rotate_oriented {n b : E3} (hn : ‖n‖ = 1) (ho : ⟪n,b⟫ = 0) (t : ℝ) :
    let E := fluxRotate (fluxOrientedFrame n b) t
    E = fluxOrientedFrame n (E 0) := by
  intro E
  funext i
  fin_cases i
  · rfl
  change (-Real.sin t) • b + Real.cos t • tubeCross n b =
    tubeCrossL n (Real.cos t • b + Real.sin t • tubeCross n b)
  rw [map_add,map_smul,map_smul,tubeCrossL_apply,tubeCrossL_apply,tubeCross_cross,ho,
    real_inner_self_eq_norm_sq,hn,one_pow,one_smul,zero_smul,zero_sub,smul_neg,neg_smul,add_comm]

theorem flux_rotate_variation {F : E3 → E3 → ℝ} {x n : E3} {e : Fin 2 → E3}
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hd : 0 < (frameHessian (F x) n e).det) (t : ℝ) (W : E3) :
    let E := fluxRotate e t
    let P := frameHessian (F x) n e
    let Q := frameHessian (F x) n E
    let Y := fluxFrameChange F x n e 0 W
    let Z := fluxFrameChange F x n E 0 W
    Q.det = P.det ∧ fluxDRho Q Z = fluxDRho P Y ∧
      fluxDetChange Q Z = fluxDetChange P Y ∧ Z 1 1 = fluxRotD Y t := by
  intro E P Q Y Z
  obtain ⟨hu,hv⟩ := flux_rotate_ortho he ht t
  have hdet : Q.det = P.det :=
    (higherFiberDet_eq (F x) hn hu hv).symm.trans (higherFiberDet_eq _ hn he ht)
  have hr : fluxDRho Q Z = fluxDRho P Y := flux_rho_frame hn he ht hu hv W
  refine ⟨hdet,hr,?_,?_⟩
  · change fluxDetChange Q Z / (2 * Real.sqrt Q.det) =
      fluxDetChange P Y / (2 * Real.sqrt P.det) at hr
    rw [hdet] at hr
    exact (div_left_inj₀ (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hd).ne')).mp hr
  · simp only [Z,Y,E,fluxRotate,Matrix.cons_val_one,Matrix.cons_val_zero,fluxFrameChange,
      Matrix.of_apply,fluxRotD,frameQuadratic,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring

end RemovableSingularityLean.IntrinsicFlux
