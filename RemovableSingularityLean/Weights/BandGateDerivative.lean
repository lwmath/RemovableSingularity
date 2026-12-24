/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelGates
public import RemovableSingularityLean.Weights.BandSideAvoid
public import RemovableSingularityLean.Weights.BandIntervalFixed

/-!
# Derivative at a bias distinct from both endpoints
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {U : Set E3} {x : E3} {f : E3 → ℝ → ℝ} {a b : E3 → ℝ} {A B : Form}

theorem band_gate_derivative (hU : U ∈ 𝓝 x)
    (hc : ContDiffOn ℝ 1 f.uncurry (U ×ˢ I₀))
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (y : ℝ) :
    let df := fun r => fderiv ℝ (fun z => f z r) x
    ∀ᵐ u ∂biasMeasure, HasFDerivAt (fun z => bandGate y (a z) (b z) (f z) u)
      (if a x < bandSideBias y u ∧ bandSideBias y u < b x then df (bandSideBias y u) else 0) x := by
  intro df
  filter_upwards [band_side_avoid y (a x),band_side_avoid y (b x)] with u h₁ h₂
  let v := bandSideBias y u
  have he : ∀ᶠ z in 𝓝 x, a z < v ↔ a x < v := by
    rcases h₁.lt_or_gt with h|h
    · exact (ha.eventually (lt_mem_nhds h)).mono fun _ hz => iff_of_false hz.not_gt h.not_gt
    · exact (ha.eventually (gt_mem_nhds h)).mono fun _ hz => iff_of_true hz h
  have he' : ∀ᶠ z in 𝓝 x, v < b z ↔ v < b x := by
    rcases h₂.lt_or_gt with h|h
    · exact (hb.eventually (lt_mem_nhds h)).mono fun _ hz => iff_of_true hz h
    · exact (hb.eventually (gt_mem_nhds h)).mono fun _ hz => iff_of_false hz.not_gt h.not_gt
  split
  next h =>
    have hd : DifferentiableOn ℝ (fun z => f z v) U :=
      hc.differentiableOn_one.comp (differentiableOn_id.prodMk (differentiableOn_const _))
        (fun _ hz => ⟨hz,band_side_range y u⟩)
    refine ((hd.differentiableAt hU).hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [he,he'] with z hz hz'
    exact ite_eq_left (And.intro (hz.mpr h.1) (hz'.mpr h.2))
  next h =>
    refine (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [he,he'] with z hz hz'
    exact ite_eq_right (fun h' => h ⟨hz.mp h'.1,hz'.mp h'.2⟩)

end RemovableSingularityLean.Weights
