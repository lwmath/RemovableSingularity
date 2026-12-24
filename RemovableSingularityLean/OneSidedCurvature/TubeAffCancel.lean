/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffLift
public import RemovableSingularityLean.OneSidedCurvature.TubeAffProduct
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cancellation at the reference normal

§4. The reference flux vanishes on the graph normal.
Its vertical lift recovers the flux exactly at that normal, and
changing only the normal incurs an error linear in the change.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open InnerProductSpace LocalGeometry
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {F : E3 → E3 → ℝ} {e : E3} {lam : ℝ}

/-- The vertical Hessian and the tangent projection both annihilate
the unit normal. -/
theorem tube_aff_radial {x N : E3}
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,N))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hN : ‖N‖ = 1) (a : E3) (c : ℝ) (r : E3) :
    tubeAffZ F (x,N) a c r N = 0 := by
  have hp : svProj N N = 0 := by
    change N - ⟪N,N⟫ • N = 0
    rw [real_inner_self_eq_norm_sq, hN, one_pow, one_smul, sub_self]
  simp only [tubeAffZ, sub_apply, smul_apply, (joP_radial hg hh r).2,
    ContinuousLinearMap.comp_apply, hp, map_zero, smul_zero, sub_zero]

/-- The sum of the three fluxes in chart coordinates is tangential. -/
theorem tube_chart_radial {X N : Plane → E3} {x : Plane}
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ (z : E3) (t : ℝ), F (X x) (t • z) = |t| * F (X x) z)
    (hN : ‖N x‖ = 1) (m : Plane → E3) (t : E3) :
    tubeChartZ F X N m t x (N x) = 0 := by
  simp only [tubeChartZ, sum_apply, tube_aff_radial hg hh hN, Finset.sum_const_zero]

private theorem tube_aff_lift_bound (he : ‖e‖ = 1) (d Y : E3) :
    ‖tubeLiftFlux d e Y‖ ≤ 2 * ‖d‖ * ‖Y‖ := by
  have hd := abs_real_inner_le_norm d e
  rw [he, mul_one] at hd
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he, mul_one, two_mul,
    add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    (abs_real_inner_le_norm d Y)

/-- Exact cancellation at the reference normal and the error for an
arbitrary comparison normal. -/
theorem tube_aff_cancel {W : E3 →L[ℝ] ℝ} {N : E3} (hW : W N = 0)
    (he : ‖e‖ = 1) (hl : lam * ⟪N,e⟫ = 1) (n : E3) :
    let Y := lam • svProj N ((toDual ℝ E3).symm W)
    toDual ℝ E3 (tubeLiftFlux N e Y) = W ∧
      ‖W - toDual ℝ E3 (tubeLiftFlux n e Y)‖ ≤ 2 * ‖n-N‖ * |lam| * ‖W‖ := by
  intro Y
  let V := (toDual ℝ E3).symm W
  have hv : ⟪N,V⟫ = 0 := by
    rw [real_inner_comm]
    exact toDual_symm_apply.trans hW
  have hy : Y = lam • V := by
    change lam • (V - ⟪N,V⟫ • N) = _
    rw [hv, zero_smul, sub_zero]
  have hc : toDual ℝ E3 (tubeLiftFlux N e Y) = W := by
    rw [tubeLiftFlux, hy, real_inner_smul_right, hv, mul_zero, zero_smul, sub_zero,
      smul_smul, mul_comm, hl, one_smul]
    exact (toDual ℝ E3).apply_symm_apply W
  have hd : tubeLiftFlux N e Y - tubeLiftFlux n e Y = tubeLiftFlux (N - n) e Y := by
    simp only [tubeLiftFlux, inner_sub_left, sub_smul]
    abel
  refine ⟨hc,?_⟩
  calc
    _ = ‖tubeLiftFlux (N - n) e Y‖ := by
      rw [← hd, ← (toDual ℝ E3).norm_map _, map_sub, hc]
    _ ≤ 2 * ‖N - n‖ * ‖Y‖ := tube_aff_lift_bound he _ _
    _ = _ := by
      rw [norm_sub_rev, hy, norm_smul, Real.norm_eq_abs, show ‖V‖ = ‖W‖ from
        (toDual ℝ E3).symm.norm_map W, ← mul_assoc]

/-- The scalar lift has the corresponding first-order error. -/
theorem tube_aff_cancel_source {N : E3} (he : ‖e‖ = 1)
    (hl : lam * ⟪N,e⟫ = 1) (n : E3) (g : ℝ) :
    |g - ⟪n,e⟫ * (lam * g)| ≤ ‖n-N‖ * |lam| * |g| := by
  have h : g - ⟪n,e⟫ * (lam * g) = ⟪N - n,e⟫ * lam * g := by
    rw [inner_sub_left, sub_mul, mul_comm ⟪N,e⟫, hl]
    ring
  have hd := abs_real_inner_le_norm (N - n) e
  rw [he, mul_one, norm_sub_rev] at hd
  rw [h, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    (abs_nonneg _)

end RemovableSingularityLean.OneSidedCurvature
