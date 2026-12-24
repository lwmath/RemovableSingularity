/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandIntervalSplit
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The interior derivative on a fixed part of the bias interval
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {U : Set E3} {x : E3} {f : E3 → ℝ → ℝ} {a b : E3 → ℝ} {A B : Form}

theorem band_interval_fixed (hU : U ∈ 𝓝 x) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 f.uncurry (U ×ˢ I₀)) {l h : ℝ} (hl : l ∈ I₀) (hh : h ∈ I₀) :
    let df := fun r => fderiv ℝ (fun z => f z r) x
    ContinuousOn df I₀ ∧ HasFDerivAt (fun z => ∫ v in Ioc l h, f z v)
      (∫ v in Ioc l h, df v) x := by
  intro df
  constructor
  · refine (hc.fderiv_left ho (n := 0)).continuousOn.comp
      (f := fun r : ℝ => (x,r)) (continuous_const.prodMk continuous_id).continuousOn ?_
    exact fun _ hr => ⟨mem_of_mem_nhds hU,hr⟩
  · exact hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := f)
      (s := Ioc l h) hU isCompact_Icc measure_Ioc_lt_top.ne
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hl.1 hh.2)) hc

end RemovableSingularityLean.Weights
