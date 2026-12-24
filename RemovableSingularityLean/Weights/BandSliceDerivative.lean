/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandIntervalDerivative
public import RemovableSingularityLean.Weights.BandClipBounds
public import RemovableSingularityLean.Weights.BandLabelGates

/-!
# Interior and trace derivatives of one clipped bias integral

§6. The integral carries the density two in the oriented
bias coordinate. Its trace is the upper endpoint contribution
minus the lower endpoint contribution.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {U : Set E3} {x : E3} {f : E3 → ℝ → ℝ} {a b : E3 → ℝ} {A B : Form}

@[expose] noncomputable def bandSliceInterior (a b : E3 → ℝ) (f : E3 → ℝ → ℝ)
    (x : E3) : Form :=
  (2:ℝ) • ∫ v in Ioc (bandClipBias (fun z => min (a z) (b z)) x) (bandClipBias b x),
    fderiv ℝ (fun z => f z v) x

@[expose] noncomputable def bandSliceTrace (a b : E3 → ℝ) (f : E3 → ℝ → ℝ)
    (x : E3) : Form :=
  let l := bandClipBias (fun z => min (a z) (b z))
  let h := bandClipBias b
  (2:ℝ) • (f x (h x) • fderiv ℝ h x - f x (l x) • fderiv ℝ l x)

theorem band_slice_derivative (hU : U ∈ 𝓝 x) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 f.uncurry (U ×ˢ I₀))
    (ha : DifferentiableAt ℝ (bandClipBias (fun z => min (a z) (b z))) x)
    (hb : DifferentiableAt ℝ (bandClipBias b) x) :
    HasFDerivAt (fun z => bandSlice (a z) (b z) (f z))
      (bandSliceInterior a b f x + bandSliceTrace a b f x) x := by
  have hd := band_interval_derivative hU ho hc ha.hasFDerivAt hb.hasFDerivAt
    (band_clip_range _) (band_clip_range _) (band_clip_order a b)
  unfold bandSliceInterior bandSliceTrace
  dsimp only
  rw [← smul_add,← add_sub_assoc]
  exact hd.const_mul (2:ℝ)

theorem band_slice_collapsed (ha : DifferentiableAt ℝ (bandClipBias (fun z => min (a z) (b z))) x)
    (hb : DifferentiableAt ℝ (bandClipBias b) x)
    (he : bandClipBias (fun z => min (a z) (b z)) x = bandClipBias b x) (f : E3 → ℝ → ℝ) :
    bandSliceInterior a b f x = 0 ∧ bandSliceTrace a b f x = 0 := by
  have hv := band_collapsed_velocity (band_clip_order a b) he ha.hasFDerivAt hb.hasFDerivAt
  simp only [bandSliceInterior,bandSliceTrace,he,hv,Ioc_self,Measure.restrict_empty,
    integral_zero_measure,smul_zero,sub_self,and_self]

end RemovableSingularityLean.Weights
