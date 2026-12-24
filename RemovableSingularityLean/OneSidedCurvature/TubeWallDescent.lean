/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentScale
import RemovableSingularityLean.OneSidedCurvature.TubeWallTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Descent along a tangent disk above a wall

§4. The graph height is quadratic in the tangent displacement.
The ambient Taylor estimate then gives a lower bound for the affine
height on the tangent plane, with an explicit quadratic error.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_wall_descent {S : Set E3} {x n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {h : E3 → ℝ} {L ρ m : ℝ} (hL : 0 ≤ L) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hg : IsTangentGraphDisk S x i n u (tangentFraction 1 * (ρ / 2)) (8 * (1 / (ρ / 2))))
    (hc : ∀ z ∈ ball x ρ, ContDiffAt ℝ 2 h z)
    (hh : ∀ z ∈ ball x ρ, ‖fderiv ℝ (fderiv ℝ h) z‖ ≤ L)
    (hd : ‖fderiv ℝ h x‖ ≤ 2) (hm : ∀ y ∈ S, y ∈ ball x ρ → m ≤ h y)
    (a : Plane) (ha : ‖a‖ < ρ / 512) :
    m ≤ h x + fderiv ℝ h x (i a) + ((32 + 4 * L) / ρ) * ‖a‖ ^ 2 := by
  obtain ⟨hn, _, hu₀, hdu, hu, _, hhu, _, _, _, hmap, _⟩ := hg
  have ha' : a ∈ ball (0 : Plane) (tangentFraction 1 * (ρ / 2)) := by
    rw [mem_ball_zero_iff, show tangentFraction 1 * (ρ / 2) = ρ / 512 by
      unfold tangentFraction
      ring]
    exact ha
  have hu' : |u a| ≤ 16 / ρ * ‖a‖ ^ 2 := by
    have ht := tube_wall_taylor ha' (fun _ hz => hu.contDiffAt (isOpen_ball.mem_nhds hz)) hhu
    rw [hu₀, hdu, zero_apply, sub_zero, sub_zero, sub_zero,
      show 8 * (1 / (ρ / 2)) = 16 / ρ by ring] at ht
    exact ht
  have hua : |u a| ≤ ‖a‖ := by
    refine hu'.trans ?_
    rw [sq, ← mul_assoc]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [div_mul_eq_mul_div, div_le_one hρ.1]
    linarith only [ha, hρ.1]
  let y := tangentGraph x i n u a
  have hy : y - x = i a + u a • n := add_sub_cancel_left _ _
  have hn' : ‖u a • n‖ = |u a| := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
  have hxy : ‖y - x‖ ≤ 2 * ‖a‖ := by
    rw [hy, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (i.norm_map a).le (hn'.le.trans hua))
  have hyb : y ∈ ball x ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith only [hxy, ha, hρ.1]
  have hlinear := (fderiv ℝ h x).le_of_opNorm_le hd (u a • n)
  rw [hn', Real.norm_eq_abs] at hlinear
  have ht := (abs_le.mp (tube_wall_taylor hyb hc hh)).2
  have hrem : L * ‖y - x‖ ^ 2 ≤ 4 * L / ρ * ‖a‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxy 2) hL).trans ?_
    rw [show L * (2 * ‖a‖) ^ 2 = 4 * L * ‖a‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right
      (le_div_self (mul_nonneg (by norm_num) hL) hρ.1 hρ.2) (sq_nonneg _)
  have ht' := ht.trans hrem
  rw [hy, map_add] at ht'
  rw [add_div, show (32 : ℝ) / ρ = 2 * (16 / ρ) by ring]
  linarith only [hm y (hmap a ha').1 hyb, ht', (abs_le.mp hlinear).2, hu']

end RemovableSingularityLean.OneSidedCurvature
