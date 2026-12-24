/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedPullback
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# The same profile at two ambient scales

§6. In graph units the interior section lies in the
stationary unit ball. At twice this scale the whole profile
fits and the interior estimates apply in its original parameters.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (27 / 32)
local notation "B" => ball (0:E3) 1

theorem tube_fixed_section {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a : ℝ} (ha : 0 < a) (he : ‖e‖ = 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) (hu : tubeWallUnit T c e a i u)
    (hu0 : |u 0| ≤ 1 / 16) (hd : ∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 12) :
    let S := fun b : ℝ => ((fun y : E3 => c + b • y) ⁻¹' T) ∩ B
    let g := fun z => i z + u z • e
    (∀ z ∈ D, g z ∈ S a ∧ g '' D ∈ 𝓝[S a] (g z)) ∧
    tubeWallUnit (S (2 * a)) 0 e (1 / 2) i u := by
  intro S g
  have hb (z) (hz : z ∈ ball (0:Plane) 1) : ‖g z‖ ≤ ‖z‖ + (1 / 16 + 1 / 12 * ‖z‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [i.norm_map,norm_smul,Real.norm_eq_abs,he,mul_one]
    have H := (convex_ball (0:Plane) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hu.1 x hx).differentiableAt (by decide)) hd (mem_ball_self zero_lt_one) hz
    rw [sub_zero,Real.norm_eq_abs] at H
    exact add_le_add le_rfl (by linarith only [abs_sub_abs_le_abs_sub (u z) (u 0),hu0,H])
  constructor
  · have hh (z) (hz : z ∈ D) : ‖(1:ℝ) • g z‖ < 1 := by
      rw [one_smul]
      exact (hb z (ball_subset_ball (by norm_num) hz)).trans_lt
        (by linarith only [mem_ball_zero_iff.mp hz])
    simpa only [one_smul,div_one,S,g] using
      tube_fixed_pullback ha zero_lt_one (by norm_num) he hi hu hh
  have hh (z) (hz : z ∈ ball (0:Plane) 1) : ‖(1 / 2:ℝ) • g z‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)]
    linarith only [hb z hz,mem_ball_zero_iff.mp hz]
  refine ⟨hu.1,hu.2.1,?_⟩
  simpa only [zero_add,show a / (1 / 2) = 2 * a by linarith,S,g] using
    tube_fixed_pullback ha (by norm_num : (0:ℝ) < 1 / 2) le_rfl he hi hu hh

end RemovableSingularityLean.OneSidedCurvature
