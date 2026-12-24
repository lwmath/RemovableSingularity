/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBiasDerivative
import RemovableSingularityLean.OrderedLine.PerturbLimits
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of the derivative in the bias

§6. Both the weighted mean and the entering masses
are finite sums with measurable comparisons of entry times.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem band_bias_measurable (hk : Continuous k) (hi : Integrable k)
    (θ : ℝ) (s : Finset ℝ) (i : ℝ) (a m : ℝ → ℝ) (T : ℝ) (V D : ℝ → E) :
    StronglyMeasurable (bandDifferential k θ s i a m T V D) := by
  let r := fun y => entryTime 0 (a y)
  have hr (y) : Measurable (r y) := (continuous_entryTime 0 (a y)).measurable
  let U := fun p : Bias × ℝ => s.filter fun y => r y p.1 ≤ p.2
  have hσ : Measurable (fun p => ∑ y ∈ U p, m y) := by
    simp only [U,sum_filter]
    refine Finset.measurable_fun_sum _ fun z _ => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le ((hr z).comp measurable_fst) measurable_snd
  have hv : StronglyMeasurable (fun p => bandMean (U p) m V) := by
    refine hσ.inv.stronglyMeasurable.smul ?_
    simp only [U,sum_filter]
    refine Finset.stronglyMeasurable_fun_sum _ fun z _ => StronglyMeasurable.ite ?_
      stronglyMeasurable_const stronglyMeasurable_const
    exact measurableSet_le ((hr z).comp measurable_fst) measurable_snd
  have hf : Measurable (fun p : Bias × ℝ =>
      k (-log ((∑ y ∈ U p, m y) * p.2 ^ θ)) * (θ / p.2)) :=
    (hk.measurable.comp (hσ.mul (measurable_snd.pow_const θ)).log.neg).mul
      (measurable_const.div measurable_snd)
  have hH : StronglyMeasurable (fun u =>
      bandInterior k θ s (fun y => r y u) m T V) :=
    (hf.stronglyMeasurable.smul hv).integral_prod_right' (ν := volume.restrict (Ioc 0 T))
  refine hH.neg.add (stronglyMeasurable_const.smul ?_)
  change StronglyMeasurable (fun u => bandBoundary k θ s i (fun y => r y u) m T D)
  simp only [bandBoundary,sum_filter]
  refine Finset.stronglyMeasurable_fun_sum _ fun y _ =>
    StronglyMeasurable.ite ((MeasurableSet.const _).inter
      (measurableSet_lt (hr y) measurable_const)) ?_ stronglyMeasurable_const
  have hp : Measurable (fun u => ∑ z ∈ s, if r z u < r y u then m z else 0) :=
    Finset.measurable_fun_sum _ fun z _ => Measurable.ite (measurableSet_lt (hr z) (hr y))
      measurable_const measurable_const
  have hK := (continuous_cumulative hi).measurable
  have ht := (hr y).pow_const θ
  exact ((hK.comp (hp.mul ht).log.neg).sub
    (hK.comp ((hp.add measurable_const).mul ht).log.neg)).stronglyMeasurable.smul
      stronglyMeasurable_const

end RemovableSingularityLean.Weights
