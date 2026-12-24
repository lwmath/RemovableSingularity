/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSidePieces

/-!
# Positivity of the fixed pre-entry masses
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric OrderedLine MeasureTheory
open scoped Topology

variable {s : Finset ℝ} {a m k : ℝ → ℝ} {y b θ T : ℝ}

theorem band_opposite_subset (s : Finset ℝ) (y : ℝ) : bandOpposite s y ⊆ s := by
  unfold bandOpposite
  split <;> exact Finset.filter_subset _ _

theorem band_side_base_pos (hm : ∀ b ∈ s, 0 < m b) (h0 : (0 : ℝ) ∈ s)
    (hne : y ≠ 0) : 0 < bandSideBase s m y := by
  have hs : bandNearSide s y ⊆ s := by
    unfold bandNearSide
    split <;> exact Finset.filter_subset _ _
  have hz : (0 : ℝ) ∈ bandNearSide s y := by
    rcases hne.lt_or_gt with h|h
    · simp [bandNearSide,h.not_gt,h,h0]
    · simp [bandNearSide,h,h0]
  exact Finset.sum_pos (fun _ hb => hm _ (hs hb)) ⟨0,hz⟩

theorem band_side_prior_pos (hm : ∀ b ∈ s, 0 < m b) (h0 : (0 : ℝ) ∈ s)
    (hne : y ≠ 0) (b : ℝ) : 0 < bandSidePrior s m y b := by
  exact add_pos_of_pos_of_nonneg (band_side_base_pos hm h0 hne)
    (Finset.sum_nonneg fun c hc => (hm c (band_opposite_subset s y (Finset.mem_filter.mp hc).1)).le)

end RemovableSingularityLean.Weights
