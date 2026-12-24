/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quadratic error at a wall

§4. On the closed ball just reaching the second point the
Hessian bound controls the variation of the derivative. The mean
value inequality applied to the affine remainder gives the claim.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric
open scoped ContDiff

theorem tube_wall_taylor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x y : X} {r H : ℝ} (hy : y ∈ ball x r)
    (hc : ∀ z ∈ ball x r, ContDiffAt ℝ 2 f z)
    (hh : ∀ z ∈ ball x r, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H) :
    |f y - f x - fderiv ℝ f x (y - x)| ≤ H * ‖y - x‖ ^ 2 := by
  have hH : 0 ≤ H := (norm_nonneg (fderiv ℝ (fderiv ℝ f) y)).trans (hh y hy)
  have hs : closedBall x (dist y x) ⊆ ball x r := closedBall_subset_ball (mem_ball.mp hy)
  have hx : x ∈ closedBall x (dist y x) := mem_closedBall_self dist_nonneg
  have hv := convex_closedBall x (dist y x)
  have hd (z) (hz : z ∈ closedBall x (dist y x)) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ H * ‖y - x‖ := by
    refine (hv.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ f)
      (fun a ha => ((hc a (hs ha)).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      (fun a ha => hh a (hs ha)) hx hz).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall, dist_eq_norm] using hz) hH
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  exact hv.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hc z (hs hz)).differentiableAt (by decide)) hd hx (mem_closedBall.mpr le_rfl)

end RemovableSingularityLean.OneSidedCurvature
