/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogLocal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cost of the radial contraction in the logarithmic test

§4. The discrepancy between the radial gradient and
the logarithmic derivative is uniformly bounded. Choose the fraction
of the coercive trace before the exponent increment.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_log_radial {l K C ξ : ℝ} (hl : 0 < l) (hK : 0 < K) (hC : 0 < C) (hξ : 0 < ξ) :
    ∃ α R : ℝ, α ∈ Ioc (0 : ℝ) 1 ∧ 0 < R ∧
    ∀ {η f H s X : ℝ} {Y T : E3}, η ∈ Ioo (0 : ℝ) 1 → 0 < s →
      l * f ^ 2 + H ^ 2 ≤ s → X ≤ K * ‖Y‖ ^ 2 →
      ‖T - (2 : ℝ) • Y‖ ≤ C * (f + H) ^ 2 →
      2 * α * η ^ 2 * X / s ^ 2 ≤ ξ * η ^ 2 * ‖(2 * s)⁻¹ • T‖ ^ 2 + R := by
  let α := min 1 (ξ / (4 * K))
  let B₀ := C * (2 * (1 / l + 1))
  have hα : 0 < α := by unfold α; positivity
  have hB : 0 < B₀ := by unfold B₀; positivity
  refine ⟨α,ξ * B₀ ^ 2,⟨hα,min_le_left _ _⟩,by positivity,?_⟩
  intro η f H s X Y T hη hs hlow hx h
  have hc : 4 * α * K ≤ ξ := by
    rw [mul_comm (4:ℝ) α,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he : (f + H) ^ 2 ≤ 2 * (1 / l + 1) * s := by
    have hh : f ^ 2 ≤ 1 / l * s := by
      rw [one_div,← div_eq_inv_mul,le_div_iff₀' hl]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans hlow
    have hh' : H ^ 2 ≤ s := (le_add_of_nonneg_left (by positivity : 0 ≤ l * f ^ 2)).trans hlow
    linarith only [hh,hh',sq_nonneg (f - H)]
  have hy : 2 * ‖Y‖ ≤ B₀ * s + ‖T‖ := by
    rw [← Real.norm_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),← norm_smul]
    refine (norm_le_norm_sub_add _ T).trans (add_le_add_left ?_ _)
    rw [norm_sub_rev]
    exact h.trans ((mul_le_mul_of_nonneg_left he hC.le).trans_eq (mul_assoc _ _ _).symm)
  have h₂ : 2 * ‖Y‖ ^ 2 ≤ B₀ ^ 2 * s ^ 2 + ‖T‖ ^ 2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hy 2,sq_nonneg (B₀ * s - ‖T‖)]
  have hm := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4 * α * K * η ^ 2)
  have hb := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ η ^ 2 * (B₀ ^ 2 * s ^ 2 + ‖T‖ ^ 2))
  have ht := mul_le_mul_of_nonneg_right (pow_le_one₀ hη.1.le hη.2.le (n := 2))
    (by positivity : 0 ≤ ξ * B₀ ^ 2 * s ^ 2)
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp
  linarith only [hm,hb,ht,mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ α * η ^ 2),show 0 ≤ ξ * B₀ ^ 2 * s ^ 2 by positivity]

end RemovableSingularityLean.OneSidedCurvature
