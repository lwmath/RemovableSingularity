/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAveragedCoefficients
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Applying a linear map to the fields in the count

§6. Pass a fixed map through both averages.
This applies to raising a covector, changing the scale and
projecting the field to the tangent plane at the center.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m r : ℝ → ℝ} {a : ℝ → ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem band_map [CompleteSpace E] [CompleteSpace F] (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hn : ∀ v, 0 ≤ k v) (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s)
    (ha : Set.InjOn a s) (h0 : a i = 0)
    (L : E →L[ℝ] F) (V : ℝ → E) :
    L (∫ u, bandH k θ s a m T V u ∂biasMeasure) =
      (∫ u, bandH k θ s a m T (fun y => L (V y)) u ∂biasMeasure) ∧
    L (∫ u, bandA k θ s i a m T V u ∂biasMeasure) =
      ∫ u, bandA k θ s i a m T (fun y => L (V y)) u ∂biasMeasure := by
  obtain ⟨hH,hA⟩ := band_coeff_integrable hk hint hs hone hθ ht hn hm hi ha h0 V
  rw [← L.integral_comp_comm hH,← L.integral_comp_comm hA]
  constructor
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    let r := fun y => entryTime 0 (a y) u
    have hr : r i = 0 := by simp only [r,h0,entryTime_self]
    have hv := band_section_mean hk hint hs hone hθ ht hm hi hr V
    unfold bandDensity at hv
    unfold bandH bandInterior
    unfold r at hv
    dsimp only
    rw [← L.integral_comp_comm hv]
    simp only [map_smul,bandMean,map_sum]
  exact integral_congr_ae (Eventually.of_forall fun u => by simp only [bandA,bandBoundary,
    map_sum,map_smul])

end RemovableSingularityLean.Weights
