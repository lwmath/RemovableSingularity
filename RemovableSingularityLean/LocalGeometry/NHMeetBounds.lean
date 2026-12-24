/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphShape
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Transversality and comparison with vertical separation

§2. Control any intersection with horizontal coordinate
in the chart. The target slope bound alone gives the upper estimate
for the initial vertical gap.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "U" => ball (0 : Plane) 1
local notation "D" => fderiv ℝ
local notation "Nh" => graphNormalHorizontal
local notation "Nv" => graphNormalVertical

variable {u v : Plane → ℝ} {x : Plane} {s t : ℝ}

theorem nh_normal_bounds (p : Plane →L[ℝ] ℝ) :
    ‖Nh p‖ ≤ 1 ∧ |Nv p| ≤ 1 := by
  have h := graphNormal_unit p
  constructor
  · nlinarith only [h, sq_nonneg (Nv p), sq_nonneg (‖Nh p‖ - 1)]
  · rw [abs_of_pos (graphNormalVertical_pos p)]
    nlinarith only [h, sq_nonneg ‖Nh p‖, sq_nonneg (Nv p - 1)]

theorem nh_vertical_lower {p : Plane →L[ℝ] ℝ} (hp : ‖p‖ ≤ 1 / 4) :
    3 / 4 ≤ Nv p := by
  have h : ‖Nh p‖ ≤ 1 / 4 := by
    rw [graphNormalHorizontal, norm_smul, norm_neg, Real.norm_eq_abs,
      LinearIsometryEquiv.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) (nh_normal_bounds p).2).trans hp
  have hs : ‖Nh p‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h _
  nlinarith only [hs, graphNormal_unit p, graphNormalVertical_pos p]

theorem nh_vertical_transverse {p q : Plane →L[ℝ] ℝ} (hp : ‖p‖ ≤ 1 / 4)
    (hq : ‖q‖ ≤ 1 / 4) :
    1 / 2 ≤ Nv p - q (Nh p) := by
  have hb : |q (Nh p)| ≤ 1 / 4 := by
    rw [← Real.norm_eq_abs]
    exact (q.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (nh_normal_bounds p).1).trans hq)
  linarith only [nh_vertical_lower hp, abs_le.mp hb]

theorem nh_slope_line (N : Plane) (hN : ‖N‖ ≤ 1)
    (hv : ∀ y ∈ U, ContDiffAt ℝ 2 v y) (hdv : ∀ y ∈ U, ‖D v y‖ ≤ 1 / 4)
    (hs : x + s • N ∈ U) (ht : x + t • N ∈ U) :
    |v (x + s • N) - v (x + t • N)| ≤ 1 / 4 * |s - t| := by
  have h := (convex_ball (0 : Plane) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hv y hy).differentiableAt (by decide)) hdv ht hs
  rw [Real.norm_eq_abs, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (abs_nonneg _) hN) (by norm_num))

/-- The given intersection can be far from zero. The upper bound
requires neither smallness nor prior knowledge of a height function. -/
theorem nh_vertical_gap
    (hv : ∀ y ∈ U, ContDiffAt ℝ 2 v y) (hdv : ∀ y ∈ U, ‖D v y‖ ≤ 1 / 4)
    (hx : x ∈ U)
    (hy : x + s • Nh (D u x) ∈ U)
    (he : u x + s * Nv (D u x) = v (x + s • Nh (D u x))) :
    |v x - u x| ≤ 2 * |s| := by
  have h := nh_slope_line (Nh (D u x)) (nh_normal_bounds _).1 hv hdv hy
    (t := 0) (by simpa using hx)
  rw [zero_smul, add_zero, sub_zero, ← he, abs_sub_comm] at h
  have h' : |s * Nv (D u x)| ≤ |s| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (nh_normal_bounds _).2
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h, abs_le.mp h', abs_nonneg s]

end RemovableSingularityLean.LocalGeometry
