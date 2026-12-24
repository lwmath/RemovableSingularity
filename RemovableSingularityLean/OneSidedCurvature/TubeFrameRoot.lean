/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Intersecting the upper graph in a nearby vertical direction

§6. On the vertical segment through a horizontal point,
the errors from changing the frame and from the slope of the graph
preserve the opposite signs of the defining function at the ends.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_frame_root {m e : E3} {j : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} {r : ℝ} (hr : 0 < r) (he : ‖e‖ = 1)
    (hm : ‖m - e‖ ≤ 1 / 32) (hv0 : v 0 = 0)
    (hv : ∀ z ∈ ball 0 r, ContDiffAt ℝ 2 v z)
    (hd : ∀ z ∈ ball 0 r, ‖fderiv ℝ v z‖ ≤ 1 / 32) :
    let P := j.toContinuousLinearMap.adjoint
    let F := fun w => ⟪m,w⟫ - v (P w)
    ∀ w : E3, ⟪e,w⟫ = 0 → ‖w‖ < r / 4 →
      ∃ t : ℝ, |t| ≤ ‖w‖ ∧ P (w + t • e) ∈ ball 0 r ∧ F (w + t • e) = 0 := by
  intro P F w hw hw'
  let g := fun t : ℝ => w + t • e
  have hP (z : E3) : ‖P z‖ ≤ ‖z‖ := by
    simpa [P] using (white_projection_lipschitz j).dist_le_mul z 0
  have hnorm (t : ℝ) (ht : t ∈ Icc (-‖w‖) ‖w‖) : ‖g t‖ ≤ 2 * ‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,he,mul_one,Real.norm_eq_abs,two_mul]
    exact add_le_add le_rfl (abs_le.mpr ht)
  have hball (t : ℝ) (ht : t ∈ Icc (-‖w‖) ‖w‖) : P (g t) ∈ ball 0 r := by
    rw [mem_ball,dist_zero_right]
    exact ((hP _).trans (hnorm t ht)).trans_lt (by linarith only [hw',hr])
  have herr (t : ℝ) (ht : t ∈ Icc (-‖w‖) ‖w‖) : |F (g t) - t| ≤ ‖w‖ := by
    have H := (convex_ball (0 : Plane) r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hv z hz).differentiableAt (by decide)) hd (mem_ball_self hr) (hball t ht)
    rw [hv0,sub_zero,sub_zero,Real.norm_eq_abs] at H
    have he' : ⟪e,g t⟫ = t := by
      unfold g
      rw [inner_add_right,hw,real_inner_smul_right,real_inner_self_eq_norm_sq,
        he,one_pow,mul_one,zero_add]
    have K := (abs_real_inner_le_norm (m - e) (g t)).trans
      (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    rw [inner_sub_left,he'] at K
    unfold F
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp H).1,(abs_le.mp H).2,(abs_le.mp K).1,
      (abs_le.mp K).2,hP (g t),hnorm t ht,norm_nonneg w]
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hc : ContinuousOn (fun t => F (g t)) (Icc (-‖w‖) ‖w‖) := by
    have hvc : ContinuousOn v (ball 0 r) :=
      fun z hz => (hv z hz).continuousAt.continuousWithinAt
    exact ((innerSL ℝ m).continuous.comp hg).continuousOn.sub
      (hvc.comp (P.continuous.comp hg).continuousOn hball)
  have hle : -‖w‖ ≤ ‖w‖ := neg_le_self (norm_nonneg w)
  have hleft := (abs_le.mp (herr _ (left_mem_Icc.mpr hle))).2
  have hright := (abs_le.mp (herr _ (right_mem_Icc.mpr hle))).1
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hle hc
    (show (0 : ℝ) ∈ Icc (F (g (-‖w‖))) (F (g ‖w‖)) from
      ⟨by linarith only [hleft],by linarith only [hright]⟩)
  exact ⟨t,abs_le.mpr ht,hball t ht,ht'⟩

end RemovableSingularityLean.OneSidedCurvature
