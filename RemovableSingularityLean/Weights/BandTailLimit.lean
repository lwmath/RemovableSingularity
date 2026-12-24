/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandInterior
import RemovableSingularityLean.OrderedLine.PerturbLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuity of the interior terms with fixed labels

§6. Write the tail integral as a difference of cumulative
values. The mass in the weighted mean stays positive near the
base point since the set of labels is nonempty.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real MeasureTheory OrderedLine Finset
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {x : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ T : ℝ} {k : ℝ → ℝ} {s : Finset ℝ} {r : X → ℝ}
    {m : ℝ → X → ℝ} {V : ℝ → X → E}

theorem band_tail_limit (hk : Continuous k) (hint : Integrable k) (ht : 0 < T) (hθ : 0 < θ)
    (hr : ContinuousAt r x) (hr0 : 0 < r x) (hrt : r x < T)
    (hm : ∀ y ∈ s, 0 < m y x) (hc : ∀ y ∈ s, ContinuousAt (m y) x)
    (hv : ∀ y ∈ s, ContinuousAt (V y) x) (hs : s.Nonempty) :
    ContinuousAt (fun z => bandKernelTail k θ (∑ y ∈ s, m y z) (r z) T •
      bandMean s (fun y => m y z) (fun y => V y z)) x := by
  let σ := fun z => ∑ y ∈ s, m y z
  have hp : 0 < σ x := sum_pos hm hs
  have hσ : ContinuousAt σ x := tendsto_finsetSum (f := m) (a := fun y => m y x) s hc
  have harg {t : X → ℝ} (htc : ContinuousAt t x) (htp : 0 < t x) :
      ContinuousAt (fun z => cumulative k (-log (σ z * t z ^ θ))) x :=
    (continuous_cumulative hint).continuousAt.comp
      (((hσ.mul (htc.rpow_const (Or.inr hθ.le))).log (mul_pos hp (rpow_pos_of_pos htp _)).ne').neg)
  have htail : ContinuousAt (fun z => bandKernelTail k θ (σ z) (r z) T) x := by
    refine ((harg hr hr0).sub (harg continuousAt_const ht)).congr ?_
    filter_upwards [hσ.eventually (lt_mem_nhds hp), hr.eventually (Ioo_mem_nhds hr0 hrt)]
      with z hz hz'
    exact (integral_fixed_mass hk hint hz hz'.1 hz'.2.le θ).symm
  have hsum : ContinuousAt (fun z => ∑ y ∈ s, m y z • V y z) x :=
    tendsto_finsetSum (f := fun y z => m y z • V y z) (a := fun y => m y x • V y x) s
      (fun y hy => (hc y hy).smul (hv y hy))
  exact htail.smul ((hσ.inv₀ hp.ne').smul hsum)

theorem band_center_limit {i : ℝ} (hint : Integrable k) (ht : 0 < T)
    (hm : ∀ y ∈ s, 0 < m y x) (hc : ∀ y ∈ s, ContinuousAt (m y) x)
    (hv : ∀ y ∈ s, ContinuousAt (V y) x) (hi : i ∈ s) :
    ContinuousAt (fun z => (1 - cumulative k (-log (m i z * T ^ θ))) • V i z) x := by
  have hlog : ContinuousAt (fun z => -log (m i z * T ^ θ)) x :=
    (((hc i hi).mul continuousAt_const).log
      (mul_pos (hm i hi) (rpow_pos_of_pos ht θ)).ne').neg
  exact (continuousAt_const.sub ((continuous_cumulative hint).continuousAt.comp hlog)).smul
    (hv i hi)

end RemovableSingularityLean.Weights
