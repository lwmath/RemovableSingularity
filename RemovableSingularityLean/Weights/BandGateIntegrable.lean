/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSideBias
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrability of a gated bias function

Both orientations map the compact bias interval into itself. The gate
restricts the continuous composition to a measurable subset.
-/

public section

namespace RemovableSingularityLean.Weights

open Set OrderedLine MeasureTheory

variable {E : Type*} [NormedAddCommGroup E]

theorem band_gate_integrable {f : ℝ → E} (hf : ContinuousOn f (Icc (1/4:ℝ) (3/4)))
    (y l h : ℝ) :
    Integrable (fun u : Bias => if l < bandSideBias y u ∧ bandSideBias y u < h then
      f (bandSideBias y u) else 0) biasMeasure := by
  have hb : Continuous (bandSideBias y) := by
    unfold bandSideBias
    by_cases hy : 0 < y
    · simp only [ite_eq_left hy]
      exact continuous_subtype_val
    simp only [ite_eq_right hy]
    exact continuous_const.sub continuous_subtype_val
  have hi : Integrable (f ∘ bandSideBias y) biasMeasure :=
    (hf.comp_continuous hb (band_side_range y)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : MeasurableSet (bandSideBias y ⁻¹' Ioo l h) := measurableSet_Ioo.preimage hb.measurable
  have he : (bandSideBias y ⁻¹' Ioo l h).indicator (f ∘ bandSideBias y) =
      fun u => if l < bandSideBias y u ∧ bandSideBias y u < h then
        f (bandSideBias y u) else 0 := by
    funext u
    simp only [Set.indicator, mem_preimage, mem_Ioo, Function.comp_apply]
  rw [← he]
  exact hi.indicator hm

end RemovableSingularityLean.Weights
