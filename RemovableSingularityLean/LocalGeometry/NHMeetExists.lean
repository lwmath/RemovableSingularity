/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHMeetBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Existence and uniqueness of the signed normal intersection

§2. On the full interval where the foot lies in the
chart, the signed difference increases at a uniform linear rate.
The shorter interval needed for existence stays inside the disk.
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

private theorem nh_meet_step {p : Plane →L[ℝ] ℝ} (hp : ‖p‖ ≤ 1 / 4)
    (hv : ∀ y ∈ U, ContDiffAt ℝ 2 v y) (hdv : ∀ y ∈ U, ‖D v y‖ ≤ 1 / 4)
    (hs : x + s • Nh p ∈ U) (ht : x + t • Nh p ∈ U) (hst : s ≤ t) (b : ℝ) :
    (b + s * Nv p - v (x + s • Nh p)) + (t - s) / 2 ≤
      b + t * Nv p - v (x + t • Nh p) := by
  have h := nh_slope_line (Nh p) (nh_normal_bounds _).1 hv hdv ht hs
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h
  linarith only [abs_le.mp h, mul_le_mul_of_nonneg_left (nh_vertical_lower hp) (sub_nonneg.mpr hst)]

theorem nh_meet_unique (hdu : ‖D u x‖ ≤ 1 / 4)
    (hv : ∀ y ∈ U, ContDiffAt ℝ 2 v y) (hdv : ∀ y ∈ U, ‖D v y‖ ≤ 1 / 4)
    (hy : x + s • Nh (D u x) ∈ U)
    (he : u x + s * Nv (D u x) = v (x + s • Nh (D u x)))
    (hz : x + t • Nh (D u x) ∈ U)
    (hf : u x + t * Nv (D u x) = v (x + t • Nh (D u x))) : s = t := by
  rcases le_total s t with hst | hst
  · have h := nh_meet_step hdu hv hdv hy hz hst (u x)
    rw [he, hf, sub_self, sub_self] at h
    linarith
  · have h := nh_meet_step hdu hv hdv hz hy hst (u x)
    rw [he, hf, sub_self, sub_self] at h
    linarith

theorem nh_meet_exists {r : ℝ} (hr : r < 1) (hx : x ∈ ball 0 r) (hdu : ‖D u x‖ ≤ 1 / 4)
    (hv : ∀ y ∈ U, ContDiffAt ℝ 2 v y) (hdv : ∀ y ∈ U, ‖D v y‖ ≤ 1 / 4)
    (hg : |v x - u x| ≤ (1 - r) / 8) :
    ∃ s : ℝ, x + s • Nh (D u x) ∈ U ∧
      u x + s * Nv (D u x) = v (x + s • Nh (D u x)) ∧ |s| ≤ 2 * |v x - u x| := by
  let p := D u x
  let R := 2 * |v x - u x|
  have hR : 0 ≤ R := mul_nonneg zero_le_two (abs_nonneg _)
  have hle := neg_le_self hR
  have h₀ : x + (0 : ℝ) • Nh p ∈ U := by
    simpa using (ball_subset_ball hr.le hx : x ∈ U)
  have hmem (s) (hs : s ∈ Icc (-R) R) : x + s • Nh p ∈ U := by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hb := (mul_le_of_le_one_right (abs_nonneg s)
      (nh_normal_bounds p).1).trans (abs_le.mpr hs)
    unfold R at hb
    linarith only [hr, mem_ball_zero_iff.mp hx, hb, hg]
  let f := fun s : ℝ => u x + s * Nv p - v (x + s • Nh p)
  have hc : ContinuousOn f (Icc (-R) R) := by
    intro s hs
    exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).sub
      ((hv _ (hmem s hs)).continuousAt.comp (f := fun t : ℝ => x + t • Nh p)
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const)))).continuousWithinAt
  have hl := nh_meet_step hdu hv hdv (hmem _ (left_mem_Icc.mpr hle)) h₀
    (neg_nonpos.mpr hR) (u x)
  have hu := nh_meet_step hdu hv hdv h₀ (hmem _ (right_mem_Icc.mpr hle)) hR (u x)
  simp only [zero_mul, add_zero, zero_smul] at hl hu
  have hb : (0 : ℝ) ∈ Icc (f (-R)) (f R) := by
    unfold f p R
    unfold R at hl hu
    constructor <;> linarith only [hl, hu, le_abs_self (v x - u x), neg_le_abs (v x - u x)]
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hle hc hb
  exact ⟨s, hmem s hs, sub_eq_zero.mp he, abs_le.mpr hs⟩

end RemovableSingularityLean.LocalGeometry
