/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTraceExpand
public import RemovableSingularityLean.Weights.BandStopTrace
public import RemovableSingularityLean.Weights.BandLabelTraces

/-!
# Terminal and strict meeting traces of the label average

§6. In the oriented coordinate the change of a
jump at a meeting occurs at the lower endpoint. Its sign is
therefore negative and the bias density supplies a factor two.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {x : E3} {s : Finset ℝ} {a w : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ T y b : ℝ}

@[expose] noncomputable def bandMeetingTrace (s : Finset ℝ) (a : ℝ → E3 → ℝ)
    (m k : ℝ → ℝ) (θ T y : ℝ) (x : E3) : Form :=
  let r := fun c => a c x
  let l := bandLabelMeet a y
  let h := bandLabelStop a T y
  (-2:ℝ) • ∑ b ∈ bandOpposite s y with l b x < h x,
    bandSideChange s r m k θ y b (l b x) • fderiv ℝ (bandClipBias (l b)) x

theorem band_label_trace_split (ha : ∀ c ∈ s, a c x = c) (h0 : (0 : ℝ) ∈ s)
    (hy : y ∈ s) (hne : y ≠ 0) (hc : ∀ c ∈ s, ContinuousAt (a c) x)
    (ht : 0 < T) (hr : bandLabelRegular s a T y x)
    (w : ℝ → E3 → ℝ) (k : ℝ → ℝ) (θ : ℝ) :
    let m := fun c => w c x
    bandLabelTrace s a w k θ T y x = bandStopTrace s a m k θ T y x +
      bandMeetingTrace s a m k θ T y x := by
  intro m
  obtain ⟨hh,hl⟩ := band_label_endpoints hy ((ha y hy).trans_ne hne) hc T
  let r := fun z c => a c z
  let M := fun z c => w c z
  let g := fun b z => bandSideChange s (r z) (M z) k θ y b
  unfold bandLabelTrace
  dsimp only
  rw [band_trace_expand (g := g) hh hl hr.1 hr.2,smul_sub,sub_eq_add_neg]
  refine congrArg₂ (· + ·) (band_stop_trace ha h0 hy hne hc ht m k θ) ?_
  unfold bandMeetingTrace
  dsimp only
  rw [neg_smul]

end RemovableSingularityLean.Weights
