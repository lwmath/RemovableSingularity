/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSideBias
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Pairing the two orientations of each meeting

§6. Index meetings by the positive label first and
combine the two contributions before restricting to actual switches.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset

theorem band_meeting_reindex (s : Finset ℝ) (G : ℝ → ℝ → ℝ) :
    (∑ y ∈ s with y ≠ 0, ∑ b ∈ bandOpposite s y, G y b) =
      ∑ b ∈ s ×ˢ s with 0 < b.1 ∧ b.2 < 0, (G b.1 b.2 + G b.2 b.1) := by
  rw [filter_product (fun y : ℝ => 0 < y) (fun b : ℝ => b < 0),
    sum_add_distrib, sum_product, sum_product_right]
  simp only [sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases lt_trichotomy y 0 with h | rfl | h
  · simp [bandOpposite, h, h.ne, h.not_gt, sum_filter]
  · simp
  · simp [bandOpposite, h, h.ne', h.not_gt, sum_filter]

end RemovableSingularityLean.Weights
