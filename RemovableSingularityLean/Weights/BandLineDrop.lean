/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandEntryDrop
public import RemovableSingularityLean.OrderedLine.PerturbTests

/-!
# The vector boundary term on a moving ordered line

§6. The order used for the mass before an
entry is strict even at a tie.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

open Finset
variable {s : Finset ℝ} {a m k : ℝ → ℝ} {θ J L T : ℝ}

theorem band_line_drop (ha : Set.InjOn a s) (h0 : a 0 = 0) (hz : (0:ℝ) ∈ s)
    (hm : ∀ y ∈ s.image a, 0 < m y) (hk : Continuous k) (hi : Integrable k)
    (θ T : ℝ) (Y : ℝ → E3) :
    (∫ u, bandA k θ s 0 a (m ∘ a) T (Y ∘ a) u ∂biasMeasure) =
      vectorDropAverage (s.image a) m k θ T Y (a 0) := by
  have hx : (0:ℝ) ∈ s.image a := mem_image.mpr ⟨0,hz,h0⟩
  rw [h0,vectorDropAverage]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [bandA,bandBoundary,sum_filter,sum_filter,sum_image ha]
  refine sum_congr rfl fun y hy => ?_
  have hne : a y ≠ 0 ↔ y ≠ 0 := by
    exact ⟨fun h h' => h ((congrArg a h').trans h0),fun h => (ha.ne hy hz h).trans_eq h0⟩
  simp only [hne,Function.comp_apply]
  split
  next h =>
    have he : (∑ z ∈ s with entryTime 0 (a z) u < entryTime 0 (a y) u, m (a z)) =
        ∑ z ∈ preceding (s.image a) 0 (a y) u, m z := by
      rw [preceding,sum_filter,sum_filter,sum_image ha]
    rw [he,integral_entryDensity_eq_massDrop hm hx (mem_image_of_mem a hy)
      (hne.mpr h.1) hk hi θ u,entryMass,add_zero]
    rfl
  rfl

end RemovableSingularityLean.Weights
