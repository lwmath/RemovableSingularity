/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Comparing curvature weights at one point

§5. Subtract the same constant from the test on each
patch. When the curvature supremum exceeds four, keep its product
with the squared constant separate from the oscillation term.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry
open scoped ENNReal

variable {S : Set E3} {f s : E3 → ℝ} {x : E3} {r c u : ℝ}

local notation "E" => ENNReal.ofReal
local notation "M" => fluxCurvatureStar S s u x
local notation "A" => gapBaseCurvature S x

private theorem flux_weight_twice (v : ℝ) : 2 * E v = E (2 * v) := by
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem flux_weight_constant (ha : A ^ 2 ≤ r⁻¹ ^ 2) :
    E (c ^ 2) * E (A ^ 2) ≤
      2 * (fluxEnergy S f x + E (r⁻¹ ^ 2) * E ((f x - c) ^ 2)) := by
  rw [fluxEnergy, ← ENNReal.ofReal_mul (sq_nonneg c),
    ← ENNReal.ofReal_mul (sq_nonneg r⁻¹), ← ENNReal.ofReal_add (by positivity) (by positivity),
    flux_weight_twice]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (f x - c)),
    sq_nonneg (A * (2 * f x - c)), sq_nonneg (f x), sq_nonneg ‖gapBaseGradient S f x‖]

theorem flux_weight_point (hm : 0 ≤ M) (hb : M ^ 2 ≤ r⁻¹ ^ 2) {C : ℝ≥0∞}
    (h : M ≤ 4 ∨ 2 * E (c ^ 2) * E (M ^ 2) ≤ C) :
    fluxStarEnergy S s f u x ≤
      16 * (fluxEnergy S f x + E (r⁻¹ ^ 2) * E ((f x - c) ^ 2)) + C := by
  rw [fluxStarEnergy, fluxEnergy, ← ENNReal.ofReal_mul (sq_nonneg r⁻¹),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (16 : ℝ≥0∞) = E 16 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  rcases h with h | h
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_add_right le_rfl)
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm h 2) (sq_nonneg (f x)),
      sq_nonneg ‖gapBaseGradient S f x‖, sq_nonneg (A * f x), sq_nonneg (r⁻¹ * (f x - c))]
  · refine le_trans ?_ (add_le_add le_rfl h)
    rw [flux_weight_twice, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (f x - c)),
      sq_nonneg (M * (f x - 2 * c)), sq_nonneg ‖gapBaseGradient S f x‖, sq_nonneg (f x),
      sq_nonneg (A * f x), sq_nonneg (r⁻¹ * (f x - c))]

end RemovableSingularityLean.IntrinsicFlux
