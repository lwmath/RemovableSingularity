/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.LocalGeometry.LogGapScaling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform joint Hessian estimates on the annulus

§2. Compare nearby jets in a convex neighborhood
whose normal components stay away from zero. For distant jets the
size bound already gives the Lipschitz estimate.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric

local notation "B" => ball (0 : E3) 1
local notation "W" => Set.prod (closedBall (0 : E3) (1 / 2))
  (closedBall (0 : E3) 2 ⊓ Set.ofPred (fun z : E3 => 1 ≤ ‖z‖))

private theorem jet_hessian_along_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {D : Set E} {C : ℝ} {z w : E}
    (hD : Convex ℝ D) (hw : w ∈ D) (hz : z ∈ D)
    (hc : ∀ u ∈ D, ContDiffAt ℝ 3 f u)
    (hb : ∀ u ∈ D, ‖iteratedFDeriv ℝ 3 f u‖ ≤ C) :
    ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) w‖ ≤ C * ‖z - w‖ := by
  refine hD.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fderiv ℝ (fderiv ℝ f)) ?_ ?_ hw hz
  · intro u hu
    exact (((hc u hu).fderiv_right (m := 2) le_rfl).fderiv_right
      (m := 1) le_rfl).differentiableAt one_ne_zero
  · intro u hu
    have h := hb u hu
    rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one] at h
    exact h

/-- Extend the bounds at unit normals to the joint Hessians at the
unnormalized area vectors of the controlled tangent graphs. -/
theorem graphbound_joint_lipschitz {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hu : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (Function.uncurry F) (x, n)‖ ≤ L ∧
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) :
    let J := fderiv ℝ (fderiv ℝ (Function.uncurry F))
    (∀ z ∈ W, ‖J z‖ ≤ 16 * L) ∧
      ∀ z ∈ W, ∀ w ∈ W, ‖J z - J w‖ ≤ 64 * L * dist z w := by
  intro J
  have hhom (x) (hx : x ∈ B) (n : E3) (t : ℝ) (ht : 0 < t) :
      Function.uncurry F (x, t • n) = t * Function.uncurry F (x, n) := by
    simpa only [Function.uncurry_apply_pair, abs_of_pos ht] using hh x hx n t
  have hpos : closedBall (0 : E3) (1 / 2) ⊆ B := closedBall_subset_ball (by norm_num)
  have hsize (z) (hz : z ∈ W) : ‖J z‖ ≤ 16 * L := by
    have hz' : 1 ≤ ‖z.2‖ := hz.2.2
    exact (gap_derivative_bounds_of_homogeneous isOpen_ball (hpos hz.1) hhom hf
      (hu z.1 (hpos hz.1)) (by linarith : 1 / 2 ≤ ‖z.2‖)
      (mem_closedBall_zero_iff.mp hz.2.1)).2.1
  refine ⟨hsize, ?_⟩
  intro z hz w hw
  by_cases hnear : dist z w ≤ 1 / 2
  · let D := closedBall (0 : E3) (1 / 2) ×ˢ
      (closedBall (0 : E3) 2 ∩ closedBall z.2 (1 / 2))
    have hD : Convex ℝ D :=
      (convex_closedBall _ _).prod ((convex_closedBall _ _).inter (convex_closedBall _ _))
    have hz' : z ∈ D := ⟨hz.1, hz.2.1, mem_closedBall_self (by norm_num)⟩
    have hw' : w ∈ D := by
      refine ⟨hw.1, hw.2.1, mem_closedBall.mpr ?_⟩
      rw [dist_comm, Prod.dist_eq] at hnear
      exact (le_max_right _ _).trans hnear
    have hband (u) (hu' : u ∈ D) : 1 / 2 ≤ ‖u.2‖ := by
      have ha : 1 ≤ ‖z.2‖ := hz.2.2
      have hb := mem_closedBall.mp hu'.2.2
      rw [dist_comm, dist_eq_norm] at hb
      linarith only [ha, hb, norm_sub_norm_le z.2 u.2]
    have hd (u) (hu' : u ∈ D) : ContDiffAt ℝ 3 (Function.uncurry F) u := by
      have hn : u.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hband u hu'))
      exact hf u.1 (hpos hu'.1) u.2 hn
    have hbound (u) (hu' : u ∈ D) : ‖iteratedFDeriv ℝ 3 (Function.uncurry F) u‖ ≤ 16 * L :=
      (gap_derivative_bounds_of_homogeneous isOpen_ball (hpos hu'.1) hhom hf
        (hu u.1 (hpos hu'.1)) (hband u hu') (mem_closedBall_zero_iff.mp hu'.2.1)).2.2
    rw [dist_eq_norm]
    exact (jet_hessian_along_convex hD hw' hz' hd hbound).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hL]) (norm_nonneg _))
  · have hfar := mul_le_mul_of_nonneg_left (le_of_not_ge hnear) hL.le
    exact (norm_sub_le (J z) (J w)).trans (by linarith only [hsize z hz, hsize w hw, hfar])

end RemovableSingularityLean.LocalGeometry
