/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandIntervalLip
public import RemovableSingularityLean.Weights.BandSliceUniform
public import RemovableSingularityLean.Weights.BandSliceDerivative

/-!
# Local Lipschitz bound for one clipped slice
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature
open scoped NNReal ContDiff

variable {x : E3} {a b : E3 → ℝ} {f : E3 → ℝ → ℝ} {U : Set E3}

theorem band_slice_lip (hu : U ∈ 𝓝 x) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 f.uncurry (U ×ˢ I₀))
    (ha : ∃ (K : ℝ≥0) (V : Set E3), V ∈ 𝓝 x ∧
      LipschitzOnWith K (bandClipBias (fun z => min (a z) (b z))) V)
    (hb : ∃ (K : ℝ≥0) (V : Set E3), V ∈ 𝓝 x ∧ LipschitzOnWith K (bandClipBias b) V) :
    ∃ (K : ℝ≥0) (V : Set E3), V ∈ 𝓝 x ∧
      LipschitzOnWith K (fun z => bandSlice (a z) (b z) (f z)) V := by
  obtain ⟨K,V,hv,hc',hk,hl⟩ := band_slice_uniform hu ho hc
  obtain ⟨A,R,hr,hr'⟩ := ha
  obtain ⟨B,W,hw,hw'⟩ := hb
  let D := V ∩ (R ∩ W)
  let l := bandClipBias (fun z => min (a z) (b z))
  let h := bandClipBias b
  obtain ⟨L,hL⟩ := band_interval_lip (V := D) (f := f) (a := l) (b := h)
    (fun z hz => hc' z hz.1) (fun z hz => hk z hz.1)
    (fun v hv => (hl v hv).mono inter_subset_left) (hr'.mono (fun _ hz => hz.2.1))
    (hw'.mono (fun _ hz => hz.2.2)) (fun z _ => ⟨band_clip_range _ _,band_clip_range _ _⟩)
  have he (z) : bandSlice (a z) (b z) (f z) =
      (∫ v in l z..h z, f z v) + ∫ v in l z..h z, f z v := by
    rw [← two_mul,intervalIntegral.integral_of_le (show l z ≤ h z from band_clip_order a b z)]
    rfl
  refine ⟨L+L,D,inter_mem hv (inter_mem hr hw),?_⟩
  simp_rw [he]
  exact hL.add hL

end RemovableSingularityLean.Weights
