/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.RadialBarrier
public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Tactic.Ring

/-!
# Tangential gradient of the stability test

§3. Split the gradient of the weighted cutoff into its
radial and cutoff terms. Only the radial term needs the contraction
bound for tangent projection.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open InnerProductSpace LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

theorem growth_stable_point {x n : E3} {ζ : E3 → ℝ} (hx : x ≠ 0)
    (hn : ‖n‖ = 1) (hζ : ContDiff ℝ 1 ζ) (s : ℝ) :
    ‖svProj n (gradient (fun y => ‖y‖ ^ (s / 2) * ζ y) x)‖ ^ 2 ≤
      s ^ 2 / 2 * (‖x‖ ^ (s - 2) * ζ x ^ 2) +
      2 * (‖x‖ ^ s * ‖svProj n (gradient ζ x)‖ ^ 2) := by
  let R := (ζ x * (s / 2 * ‖x‖ ^ (s / 2 - 2))) • x
  have hg : gradient (fun y => ‖y‖ ^ (s / 2) * ζ y) x =
      R + ‖x‖ ^ (s / 2) • gradient ζ x := by
    have hd := (hasFDerivAt_radialPower hx (s / 2)).fun_mul
      (hζ.differentiable one_ne_zero x).hasFDerivAt
    unfold radialPower at hd
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left,hd.fderiv]
    simp only [R,add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,
      inner_add_left,real_inner_smul_left,inner_gradient_left]
    ring
  have hp := norm_pos_iff.mpr hx
  have hr : (‖x‖ ^ (s / 2 - 2)) ^ 2 * ‖x‖ ^ 2 = ‖x‖ ^ (s - 2) := by
    rw [pow_two,← Real.rpow_add hp,← Real.rpow_two,← Real.rpow_add hp,
      show s / 2 - 2 + (s / 2 - 2) + 2 = s - 2 by ring]
  rw [hg,map_add]
  refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le).trans ?_
  rw [mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (tube_proj_le hn R) 2) zero_le_two).trans_eq ?_
    unfold R
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← hr]
    ring
  rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,pow_two,← Real.rpow_add hp,
    add_halves]

end RemovableSingularityLean.RemovalCriteria
