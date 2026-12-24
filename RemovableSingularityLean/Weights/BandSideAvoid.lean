/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSideBias
public import RemovableSingularityLean.Foundations.Integrand

/-!
# Almost every oriented bias avoids a prescribed endpoint
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {U : Set E3} {x : E3} {f : E3 → ℝ → ℝ} {a b : E3 → ℝ} {A B : Form}

theorem band_side_avoid (y t : ℝ) :
    ∀ᵐ u ∂biasMeasure, bandSideBias y u ≠ t := by
  have hinj : Function.Injective (bandSideBias y) := by
    intro u v he
    unfold bandSideBias at he
    split at he
    · exact Subtype.ext he
    · exact Subtype.ext (sub_right_injective he)
  have hf : {u : Bias | ¬ bandSideBias y u ≠ t}.Finite := by
    refine Set.Subsingleton.finite fun u hu v hv => ?_
    exact hinj ((not_not.mp hu).trans (not_not.mp hv).symm)
  apply Measure.ae_smul_measure
  rw [ae_iff, Measure.comap_apply _ Subtype.coe_injective
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' _ hf.measurableSet]
  exact (hf.image _).measure_zero _

end RemovableSingularityLean.Weights
