/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSideBias
public import RemovableSingularityLean.Weights.BandBiasReflect
public import RemovableSingularityLean.Weights.BandClipBias

/-!
# Integrating over the active bias interval

The reflected bias has constant density two. Intersect the open gate
with the bias interval before clipping its endpoints. When the gate
is empty the two clipped endpoints agree.
-/

public section

namespace RemovableSingularityLean.Weights

open Set OrderedLine MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem band_gate_integral (f : ℝ → E) (y l h : ℝ) :
    (∫ u : Bias, if l < bandSideBias y u ∧ bandSideBias y u < h then
      f (bandSideBias y u) else 0 ∂biasMeasure) =
      (2:ℝ) • ∫ v in Ioc (max (1/4) (min (min l h) (3/4))) (max (1/4) (min h (3/4))), f v := by
  have he : Ioo (1/4 : ℝ) (3/4) ∩ Ioo l h =
      Ioo (max (1/4) (min (min l h) (3/4))) (max (1/4) (min h (3/4))) := by
    ext v
    simp only [mem_inter_iff, mem_Ioo, max_lt_iff, lt_max_iff, min_lt_iff, lt_min_iff]
    grind
  have hi : (fun u : Bias => if l < bandSideBias y u ∧ bandSideBias y u < h then
      f (bandSideBias y u) else 0) = fun u => (Ioo l h).indicator f (bandSideBias y u) := by
    funext u
    simp only [Set.indicator, mem_Ioo]
  rw [hi]
  refine (band_bias_reflect ((Ioo l h).indicator f) (0 < y)).trans ?_
  rw [integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Ioo, he,
    integral_Ioc_eq_integral_Ioo]

end RemovableSingularityLean.Weights
