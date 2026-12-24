/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallDifference
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Comparing heights with one fixed horizontal shift

§6. Freeze the horizontal displacement on one
normal ray. Differentiating the shifted difference then costs
only the vertical gradient error and the shift times the
Lipschitz constant of the base gradient.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_normal_shift {u v : Plane → ℝ} {w : Plane} {ε γ : ℝ} (hε : ε ≤ 1 / 4)
    (hw : ‖w‖ ≤ ε) (hu : ∀ z ∈ ball 0 1, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ ball 0 1, ContDiffAt ℝ 2 v z)
    (hl : ∀ z ∈ ball 0 1, ∀ y ∈ ball 0 1, ‖gradient u z - gradient u y‖ ≤ 54 * ‖z - y‖)
    (hs : tubeWallSmall (v - u) (3 / 4) γ ε) :
    ∀ x ∈ ball 0 (1 / 2), ∀ y ∈ ball 0 (1 / 2),
    |(v (x - w) - u x) - (v (y - w) - u y)| ≤ 55 * ε * ‖x - y‖ := by
  let f := fun z => v (z - w) - u z
  have hd (z) (hz : z ∈ ball (0:Plane) (1 / 2)) :
      HasFDerivAt f (fderiv ℝ v (z - w) - fderiv ℝ u z) z ∧
        ‖fderiv ℝ v (z - w) - fderiv ℝ u z‖ ≤ 55 * ε := by
    have hz' : z ∈ ball (0:Plane) 1 := ball_subset_ball (by norm_num) hz
    have ha : z - w ∈ ball (0:Plane) (3 / 4) := mem_ball_zero_iff.mpr
      ((norm_sub_le z w).trans_lt (by linarith only [mem_ball_zero_iff.mp hz,hw,hε]))
    have ha' : z - w ∈ ball (0:Plane) 1 := ball_subset_ball (by norm_num) ha
    have h₁ := (hv _ ha').differentiableAt (by decide)
    have h₂ := (hu _ ha').differentiableAt (by decide)
    refine ⟨?_,?_⟩
    · have h := (h₁.hasFDerivAt.comp z (hasFDerivAt_sub_const w)).sub
        ((hu z hz').differentiableAt (by decide)).hasFDerivAt
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    · have hgap := (hs.1 _ ha).2.1
      rw [fderiv_sub h₁ h₂] at hgap
      have hb := hl _ ha' z hz'
      change ‖(toDual ℝ Plane).symm (fderiv ℝ u (z - w)) -
        (toDual ℝ Plane).symm (fderiv ℝ u z)‖ ≤ _ at hb
      rw [← map_sub,LinearIsometryEquiv.norm_map,sub_right_comm,sub_self,zero_sub,norm_neg] at hb
      exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ u (z - w)) _).trans
        (by linarith only [hgap,hb,hw])
  intro x hx y hy
  have h := (convex_ball (0:Plane) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd z hz).1.differentiableAt)
    (fun z hz => by rw [(hd z hz).1.fderiv]; exact (hd z hz).2) hy hx
  rwa [Real.norm_eq_abs] at h

end RemovableSingularityLean.OneSidedCurvature
