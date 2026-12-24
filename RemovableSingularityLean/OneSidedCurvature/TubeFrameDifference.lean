/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFrameRoot
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Uniqueness and slope after a change of vertical direction

§6. On the target graph the normal component of a chord
is bounded by the sum of the initial slope and the tilt, times
the length of the chord. Absorb the vertical displacement.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set NormedSpace RemovalCriteria Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_frame_difference {m e : E3} {i j : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} {r : ℝ} (he : ‖e‖ = 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) (hm : ‖m - e‖ ≤ 1 / 32)
    (hv : ∀ z ∈ ball 0 r, ContDiffAt ℝ 2 v z)
    (hd : ∀ z ∈ ball 0 r, ‖fderiv ℝ v z‖ ≤ 1 / 32) :
    let P := j.toContinuousLinearMap.adjoint
    let Z := fun x (t : ℝ) => i x + t • e
    ∀ {x y : Plane} {s t : ℝ},
      P (Z x s) ∈ ball 0 r → P (Z y t) ∈ ball 0 r →
      ⟪m,Z x s⟫ - v (P (Z x s)) = 0 → ⟪m,Z y t⟫ - v (P (Z y t)) = 0 →
      |s - t| ≤ 1 / 12 * ‖x - y‖ := by
  intro P Z x y s t hx hy hs ht
  have h := (convex_ball (0:Plane) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hv z hz).differentiableAt (by decide)) hd hy hx
  rw [Real.norm_eq_abs,← sub_eq_zero.mp hs,← sub_eq_zero.mp ht,← inner_sub_right] at h
  have hp : ‖P (Z x s) - P (Z y t)‖ ≤ ‖Z x s - Z y t‖ := by
    simpa only [P,dist_eq_norm,NNReal.coe_one,one_mul] using
      (white_projection_lipschitz j).dist_le_mul (Z x s) (Z y t)
  have he' (z : Plane) (b : ℝ) : ⟪e,Z z b⟫ = b := by
    unfold Z
    rw [inner_add_right,(hi _).mpr ⟨z,rfl⟩,real_inner_smul_right,
      real_inner_self_eq_norm_sq,he,one_pow,mul_one,zero_add]
  have htilt := (abs_real_inner_le_norm (m - e) (Z x s - Z y t)).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  rw [inner_sub_left,inner_sub_right e,he',he'] at htilt
  have hc : ‖Z x s - Z y t‖ ≤ ‖x - y‖ + |s - t| := by
    unfold Z
    rw [add_sub_add_comm,← map_sub,← sub_smul]
    refine (norm_add_le _ _).trans ?_
    rw [i.norm_map,norm_smul,Real.norm_eq_abs,he,mul_one]
  have hb : |s - t| ≤ 1 / 16 * ‖Z x s - Z y t‖ := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,hp,
      (abs_le.mp htilt).1,(abs_le.mp htilt).2]
  linarith only [hb,hc,norm_nonneg (x - y)]

end RemovableSingularityLean.OneSidedCurvature
