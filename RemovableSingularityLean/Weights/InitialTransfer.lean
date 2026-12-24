/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialSum
public import RemovableSingularityLean.Weights.InitialMomentMeasure
import Mathlib.Tactic.Ring

/-!
# Inverse moment transfer to the radial probability measure

§6. The normalization is the same on both regions. No
measurability of the moment factor is used in this transfer.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

open Metric
local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "E" => ENNReal.ofReal

theorem initial_transfer {S A B : Set E3} {α ε C ρ : ℝ} (hm : MeasurableSet S)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (ha : α ∈ Icc (0:ℝ) 1) (he : ε ∈ Icc (0:ℝ) 1) (M : ℝ) (f : E3 → ℝ≥0∞)
    (hA : ∀ x ∈ A, 0 < ‖x‖ ∧ ‖x‖ ≤ 1 ∧ ‖x‖ ≤ ρ)
    (hB : ∀ x ∈ B, 0 < ‖x‖)
    (hwide : ∀ j, (A ∩ growthAnnulus j).Nonempty → initialWide j ⊆ B)
    (h : ∀ j, growthRadius j / 2 ≤ ρ →
      (∫⁻ x in S ∩ growthAnnulus j, f x ∂μ) ≤ E C * μ (S ∩ initialWide j)) :
    (∫⁻ x in S ∩ A, E (initialWeight S α ε M x) * f x ∂radialMeasure) ≤
      (E (exp 10) * E C * E (exp 10) * 4) *
        (∫⁻ x in S ∩ B, E (initialWeight S α ε M x) ∂radialMeasure) := by
  have heq := initial_moment_measure (S := S) (α := α) (ε := ε) (M := M)
    (hm.inter hmB) (fun x hx => hB x hx.2) (fun _ => 1)
  simp only [mul_one] at heq
  rw [heq, initial_moment_measure (hm.inter hmA) (fun x hx => (hA x hx.2).1)]
  refine (mul_le_mul_right (initial_sum hm hmB ha he M f hA hwide h) _).trans_eq ?_
  ac_rfl

end RemovableSingularityLean.Weights
