/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandEntryDrop
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Scaling the frozen fields on a fixed list of labels
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

open Finset
variable {s : Finset ℝ} {a m k : ℝ → ℝ} {θ J L T : ℝ}

variable {B : ℝ} {V Y : ℝ → E3}

theorem band_frozen_interior (h : ∀ y ∈ s, V y = B • Y y) (a m k : ℝ → ℝ) (θ T : ℝ) :
    (∫ u, bandH k θ s a m T V u ∂biasMeasure) =
      B • ∫ u, bandH k θ s a m T Y u ∂biasMeasure := by
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only [bandH,bandInterior]
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have he (r : Finset ℝ) (hr : r ⊆ s) : bandMean r m V = B • bandMean r m Y := by
    have hu : (∑ y ∈ r, m y • V y) = B • ∑ y ∈ r, m y • Y y := by
      rw [Finset.smul_sum]
      exact sum_congr rfl fun y hy => by rw [h _ (hr hy),smul_comm B]
    rw [bandMean,bandMean,hu,smul_comm B]
  dsimp only
  rw [he _ (filter_subset _ _),smul_comm B]

theorem band_frozen_drop (h : ∀ y ∈ s, y ≠ 0 → V y = B • Y y)
    (a m k : ℝ → ℝ) (θ T : ℝ) :
    (∫ u, bandA k θ s 0 a m T V u ∂biasMeasure) =
      B • ∫ u, bandA k θ s 0 a m T Y u ∂biasMeasure := by
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only [bandA,bandBoundary]
  rw [Finset.smul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [h _ (mem_filter.mp hy).1 (mem_filter.mp hy).2.1,smul_comm B]

end RemovableSingularityLean.Weights
