/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSliceDerivative
public import RemovableSingularityLean.Weights.BandLabelEndpoints
import Mathlib.Tactic.NormNum

/-!
# Evaluating the traces at unclipped arguments

The speed vanishes at and outside the two bias endpoints. The
initial interval has a constant lower endpoint.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {U : Set E3} {x : E3} {f : E3 → ℝ → ℝ} {a b : E3 → ℝ} {A B : Form}

theorem band_clip_sample (ha : ContinuousAt a x) (g : ℝ → ℝ) :
    g (bandClipBias a x) • fderiv ℝ (bandClipBias a) x = g (a x) • fderiv ℝ (bandClipBias a) x := by
  rw [band_clip_bias ha]
  split
  next h => rw [bandClipBias,min_eq_left h.2.le,max_eq_right h.1.le]
  · simp

theorem band_trace_initial (hb : ContinuousAt b x) (f : E3 → ℝ → ℝ) :
    bandSliceTrace (fun _ => 0) b f x =
      (2:ℝ) • (f x (b x) • fderiv ℝ (bandClipBias b) x) := by
  unfold bandSliceTrace
  dsimp only
  rw [band_initial_lower,(hasFDerivAt_const (𝕜 := ℝ) (1/4:ℝ) x).fderiv,smul_zero,sub_zero,band_clip_sample hb]

theorem band_trace_change (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hla : DifferentiableAt ℝ (bandClipBias (fun z => min (a z) (b z))) x)
    (hlb : DifferentiableAt ℝ (bandClipBias b) x) (f : E3 → ℝ → ℝ) :
    bandSliceTrace a b f x = if a x < b x then
      (2:ℝ) • (f x (b x) • fderiv ℝ (bandClipBias b) x -
        f x (a x) • fderiv ℝ (bandClipBias a) x) else 0 := by
  split
  next h =>
    have he : bandClipBias (fun z => min (a z) (b z)) =ᶠ[𝓝 x] bandClipBias a := by
      filter_upwards [ha.eventually_lt hb h] with z hz
      simp only [bandClipBias,min_eq_left hz.le]
    unfold bandSliceTrace
    dsimp only
    rw [he.self_of_nhds,he.fderiv_eq,band_clip_sample hb,band_clip_sample ha]
  next h =>
    have he : bandClipBias (fun z => min (a z) (b z)) x = bandClipBias b x := by
      simp only [bandClipBias,min_eq_right (le_of_not_gt h)]
    exact (band_slice_collapsed hla hlb he f).2

end RemovableSingularityLean.Weights
