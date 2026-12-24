/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import Mathlib.Tactic.Linarith

/-!
# Changing the cap when returning from the normal foot

§6. The distance term and the change in the cap both
enter with constant one. The infimum is taken in the original
surface throughout.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set
open scoped ENNReal NNReal

theorem tube_foot_cap {T : Set E3} {y p : E3} {r R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hd : intrinsicEDist T y p ≤ ENNReal.ofReal δ) (hcap : r ≤ R + δ) :
    cappedRadius T r y ≤ cappedRadius T R p + δ := by
  have hn : 0 ≤ cappedRadius T R p := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg hn hδ),ENNReal.ofReal_add hn hδ,
    ofReal_cappedRadius T R p, min_add,le_min_iff]
  constructor
  · rw [← ENNReal.ofReal_add hR hδ]
    rw [ofReal_cappedRadius]
    exact (min_le_left _ _).trans (ENNReal.ofReal_le_ofReal hcap)
  rw [add_comm,ENNReal.add_iInf₂]
  refine le_iInf₂ fun z hz => ?_
  rw [← add_assoc]
  exact (ofReal_cappedRadius_le hz r y).trans
    (add_le_add_left ((intrinsicEDist_triangle T y p z).trans (add_le_add_left hd _)) _)

end RemovableSingularityLean.OneSidedCurvature
