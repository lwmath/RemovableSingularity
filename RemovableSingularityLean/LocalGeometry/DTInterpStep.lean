/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphShape
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-third power estimate from interpolation

§2. If a slope difference is of size b and its derivative
has a uniform half-Hölder bound, take steps of size b to the power 2/3.
The estimate uses only first derivatives of the slope difference.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => Plane →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- Local interpolation using the distance to the edge of the larger disk. -/
theorem dt_interp_step {r R B H t : ℝ} {F : Plane → Dual} {x : Plane}
    (hB : 0 ≤ B) (hH : 0 ≤ H) (ht : 0 < t) (ht' : t ^ 2 ≤ R - r)
    (hc : ∀ y ∈ ball (0 : Plane) R, DifferentiableAt ℝ F y)
    (hf : ∀ y ∈ ball (0 : Plane) R, ‖F y‖ ≤ B * t ^ 3)
    (hh : ∀ y ∈ ball (0 : Plane) R, ∀ z ∈ ball (0 : Plane) R,
      ‖D F y - D F z‖ ≤ H * dist y z ^ ((1 : ℝ) / 2))
    (hx : x ∈ ball (0 : Plane) r) :
    ‖D F x‖ ≤ (2 * B + H) * t := by
  have ht₂ : 0 < t ^ 2 := by positivity
  have hsub : closedBall x (t ^ 2) ⊆ ball (0 : Plane) R := by
    intro y hy
    exact mem_ball.mpr ((dist_triangle y x 0).trans_lt
      (by linarith only [mem_closedBall.mp hy, mem_ball.mp hx, ht']))
  have hx' := mem_closedBall_self (x := x) ht₂.le
  have hd (z) (hz : z ∈ closedBall x (t ^ 2)) : ‖D F z - D F x‖ ≤ H * t := by
    refine (hh z (hsub hz) x (hsub hx')).trans (mul_le_mul_of_nonneg_left ?_ hH)
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt (mem_closedBall.mp hz)).trans_eq (Real.sqrt_sq ht.le)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  let y := x + t ^ 2 • v
  have hy : y - x = t ^ 2 • v := add_sub_cancel_left x _
  have hn : ‖y - x‖ = t ^ 2 := by
    rw [hy, norm_smul_of_nonneg ht₂.le, hv, mul_one]
  have hy' : y ∈ closedBall x (t ^ 2) :=
    mem_closedBall.mpr (dist_eq_norm y x ▸ hn.le)
  have he := (convex_closedBall x (t ^ 2)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hc z (hsub hz)) hd hx' hy'
  have he' := norm_sub_le (F y - F x) (F y - F x - D F x (y - x))
  rw [sub_sub_cancel, hy, map_smul] at he'
  have hs : ‖t ^ 2 • D F x v‖ = t ^ 2 * ‖D F x v‖ :=
    norm_smul_of_nonneg ht₂.le (D F x v)
  rw [hs] at he'
  rw [hn, hy, map_smul] at he
  apply le_of_mul_le_mul_left _ ht₂
  linarith only [he', he, norm_sub_le (F y) (F x), hf y (hsub hy'), hf x (hsub hx')]

end RemovableSingularityLean.LocalGeometry
