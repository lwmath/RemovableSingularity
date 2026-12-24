/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancelling the scale in a weighted moment estimate

The pointwise comparison bounds the weighted moment by twice the
integral of the error. All divisions involve only positive real
scalars, so the estimate also applies to infinite integrals.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem flux_weight_cancel {Y : Set E3} {g A : E3 → ℝ≥0∞} {r c B M : ℝ}
    (hr : 0 < r) (hB : 0 < B) (hhi : E (B * (4 * r * M)^2) ≤ ∫⁻ y in Y, A y ∂μ)
    (hlo : ∀ y ∈ Y, E (c^2) * A y ≤ 2 * g y) (hY : MeasurableSet Y) :
    2 * E (c^2) * E (M^2) ≤ E (1 / (B * r^2)) * ∫⁻ y in Y, g y ∂μ := by
  have hw : E (c^2) * E (B * (4 * r * M)^2) ≤ 2 * ∫⁻ y in Y, g y ∂μ := by
    refine (mul_le_mul_of_nonneg_left hhi zero_le).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    exact setLIntegral_mono' hY hlo
  let d := 1 / (2 * B * r^2)
  have hd : 0 ≤ d := by unfold d; positivity
  have h₂ : E 2 = 2 := by norm_num
  have he : E d * 2 = E (1 / (B * r^2)) := by
    rw [← h₂, ← ENNReal.ofReal_mul hd]
    congr 1
    unfold d
    field_simp
  have hm : 2 * E (M^2) ≤ E d * E (B * (4 * r * M)^2) := by
    rw [← h₂, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ← ENNReal.ofReal_mul hd]
    apply ENNReal.ofReal_le_ofReal
    calc
      2 * M^2 ≤ 8 * M^2 := by linarith only [sq_nonneg M]
      _ = d * (B * (4 * r * M)^2) := by unfold d; field_simp; ring
  rw [mul_comm 2 (E (c^2)), mul_assoc, ← he, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hm zero_le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hw zero_le

end RemovableSingularityLean.IntrinsicFlux
