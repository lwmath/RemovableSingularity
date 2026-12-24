/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
public import RemovableSingularityLean.IntrinsicFlux.FluxFrameIdentity
import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The rotated fiber Hessian as an ambient cross product

§5. The Hessian acts on the frame velocity in its second slot.
The Riesz representative may have a normal component, which disappears
after taking the cross product with the unit normal.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open InnerProductSpace LocalGeometry OneSidedCurvature RemovalCriteria
open scoped RealInnerProductSpace

theorem flux_quarter_hessian {x n b : E3} {F : E3 → E3 → ℝ}
    (hn : ‖n‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪n,b⟫ = 0) (w : Fin 2 → ℝ) :
    let e := fluxOrientedFrame n b
    let P := frameHessian (F x) n e
    let W := w 0 • e 0 + w 1 • e 1
    let z := (fluxJP P).mulVec w
    z 0 • e 0 + z 1 • e 1 = tubeCross n ((toDual ℝ E3).symm ((joP F (x,n)).flip W)) := by
  intro e P W z
  let R := (toDual ℝ E3).symm ((joP F (x,n)).flip W)
  have he : Orthonormal ℝ e ∧ ∀ i, ⟪n,e i⟫ = 0 := flux_oriented_frame hn hb ho
  have ht : ⟪n,R - ⟪n,R⟫ • n⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow,
      mul_one, sub_self]
  have hr (i : Fin 2) : ⟪R - ⟪n,R⟫ • n,e i⟫ = P i 0 * w 0 + P i 1 * w 1 := by
    rw [inner_sub_left, real_inner_smul_left, he.2 i, mul_zero, sub_zero]
    unfold R W
    rw [toDual_symm_apply, ContinuousLinearMap.flip_apply, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_comm (w 0), mul_comm (w 1)]
    rfl
  have hc : tubeCrossL n n = 0 := by simp [tubeCrossL_apply, tubeCross]
  have hc₀ : tubeCrossL n (e 0) = e 1 := rfl
  have hc₁ : tubeCrossL n (e 1) = -(e 0) := by
    change tubeCross n (tubeCross n b) = -b
    rw [tubeCross_cross, ho, real_inner_self_eq_norm_sq, hn, one_pow, one_smul,
      zero_smul, zero_sub]
  have hm := congrArg (tubeCrossL n) (jo_tangent_expansion hn he.1 he.2 ht)
  rw [Fin.sum_univ_two, hr, hr, map_add, map_smul, map_smul, hc₀, hc₁, map_sub,
    map_smul, hc, smul_zero, sub_zero, smul_neg, ← neg_smul] at hm
  have hz₀ : z 0 = -(P 1 0 * w 0 + P 1 1 * w 1) := by
    simp [z, fluxJP, dotProduct, Fin.sum_univ_two, add_comm]
  have hz₁ : z 1 = P 0 0 * w 0 + P 0 1 * w 1 := by
    simp [z, fluxJP, dotProduct, Fin.sum_univ_two]
  rw [hz₀, hz₁, add_comm]
  exact hm

end RemovableSingularityLean.IntrinsicFlux
