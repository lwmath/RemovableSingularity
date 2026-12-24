/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBallArea
import RemovableSingularityLean.RemovalCriteria.WhiteDilationGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Slab area comparison at the base disk scale

§4. Translate the base disk to the origin and retain its
quadratic area scaling. The common patch weight then gives a cost
proportional to the square of the ratio of the two radii.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal

private theorem tube_slab_disk_area (p : Plane) {R : ℝ} (hR : 0 < R) :
    surfaceMeasure Plane (ball p R) = E (R ^ 2) * surfaceMeasure Plane (ball 0 1) := by
  have he : ball p R = IsometryEquiv.addRight p '' ball (0 : Plane) R := by
    rw [IsometryEquiv.image_ball]
    change ball p R = ball ((0 : Plane) + p) R
    rw [zero_add]
  calc
    surfaceMeasure Plane (ball p R) = surfaceMeasure Plane (ball 0 R) := by
      rw [he, surfaceMeasure, smul_apply, smul_apply, IsometryEquiv.hausdorffMeasure_image]
    _ = _ := by simpa only [one_mul] using tube_ball_dilation hR 1

theorem tube_slab_cost_scale {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ {p : Plane} {D : Set Plane} {R t : ℝ} {M V W : ℝ≥0∞},
      D ⊆ ball p R → t ∈ Ioc (0 : ℝ) R → M ≤ W + V →
      W * E (c * (t / 1024) ^ 2) ≤ 4 * (V * surfaceMeasure Plane D) →
      M ≤ E (B * R ^ 2 / t ^ 2) * V := by
  let A := (surfaceMeasure Plane).real (ball 0 1)
  have ha : 0 < A := white_disk_area_pos zero_lt_one
  have he : E A = surfaceMeasure Plane (ball 0 1) := by
    have hu : surfaceMeasure Plane (ball 0 1) ≠ ⊤ := by
      intro h
      rw [show A = (surfaceMeasure Plane (ball 0 1)).toReal from rfl, h, ENNReal.toReal_top] at ha
      exact lt_irrefl _ ha
    exact ENNReal.ofReal_toReal hu
  let B := (4 * A + c) * 1024 ^ 2 / c
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, ?_⟩
  intro p D R t M V W hd ht₀ hm hw
  obtain ⟨ht,htr⟩ := ht₀
  have hR := ht.trans_le htr
  let k := c * (t / 1024) ^ 2
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ R ^ 2 * c := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [ht, htr]) 2) hc.le
  have h₁ : W * E k ≤ E (R ^ 2 * (4 * A)) * V := by
    refine hw.trans ((mul_le_mul_right (mul_le_mul_right (measure_mono hd) _) _).trans_eq ?_)
    rw [tube_slab_disk_area p hR, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), he, ENNReal.ofReal_ofNat]
    rw [mul_left_comm 4 V, mul_left_comm 4, mul_comm V]
  have h₂ : V * E k ≤ E (R ^ 2 * c) * V := by
    rw [mul_comm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hk') _
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top).mp
  refine (mul_le_mul_left hm _).trans ?_
  rw [add_mul]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← add_mul, mul_right_comm (E (B * R ^ 2 / t ^ 2)),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ B * R ^ 2 / t ^ 2)]
  have heq : R ^ 2 * (4 * A) + R ^ 2 * c = B * R ^ 2 / t ^ 2 * k := by
    rw [← mul_add]
    unfold B k
    field_simp
  rw [heq]

theorem tube_slab_cost {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ {D : Set Plane} {t : ℝ} {M V W : ℝ≥0∞},
      D ⊆ ball 0 1 → t ∈ Ioc (0 : ℝ) 1 → M ≤ W + V →
      W * E (c * (t / 1024) ^ 2) ≤ 4 * (V * surfaceMeasure Plane D) →
      M ≤ E (B / t ^ 2) * V := by
  obtain ⟨B,hB,h⟩ := tube_slab_cost_scale hc
  refine ⟨B,hB,?_⟩
  intro D t M V W hd ht hm hw
  simpa only [one_pow,mul_one] using h hd ht hm hw


end RemovableSingularityLean.OneSidedCurvature
