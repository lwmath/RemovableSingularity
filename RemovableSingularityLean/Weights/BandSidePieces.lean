/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSideMass
public import RemovableSingularityLean.Weights.BandMeetingOrder
public import RemovableSingularityLean.Weights.BandLabelTelescope

/-!
# Changes at the meetings of a single label

The pre-entry mass at each meeting uses a fixed set of labels,
including when heights change but preserve their order.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric OrderedLine MeasureTheory
open scoped Topology

variable {s : Finset ℝ} {a m k : ℝ → ℝ} {y b θ T : ℝ}

@[expose] noncomputable def bandSideBase (s : Finset ℝ) (m : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ b ∈ bandNearSide s y, m b

@[expose] noncomputable def bandSidePrior (s : Finset ℝ) (m : ℝ → ℝ) (y b : ℝ) : ℝ :=
  bandSideBase s m y + ∑ c ∈ bandOpposite s y with |c| < |b|, m c

@[expose] noncomputable def bandSideJump (a m k : ℝ → ℝ) (θ y σ v : ℝ) : ℝ :=
  bandJump k θ σ (m y) (|a y| / (1 - v))

@[expose] noncomputable def bandSideChange (s : Finset ℝ) (a m k : ℝ → ℝ) (θ y b v : ℝ) : ℝ :=
  let σ := bandSidePrior s m y b
  bandSideJump a m k θ y (σ + m b) v - bandSideJump a m k θ y σ v

theorem band_side_pieces (ha : StrictMonoOn a s) (h0 : (0 : ℝ) ∈ s)
    (hz : a 0 = 0) (hy : y ∈ s) (hne : y ≠ 0)
    (m k : ℝ → ℝ) (θ : ℝ) (u : Bias) :
    let v := bandSideBias y u
    let σ := ∑ b ∈ s with entryTime 0 (a b) u < entryTime 0 (a y) u, m b
    bandJump k θ σ (m y) (entryTime 0 (a y) u) =
      bandSideJump a m k θ y (bandSideBase s m y) v +
        ∑ b ∈ bandOpposite s y with bandMeeting a y b < v, bandSideChange s a m k θ y b v := by
  intro v σ
  have he : σ = bandSideBase s m y +
      ∑ b ∈ bandOpposite s y with bandMeeting a y b < v, m b :=
    band_side_mass ha h0 hz hy hne m u
  rw [he,band_side_time ha h0 hz hy hne u]
  refine (band_label_telescope (band_meeting_inj ha h0 hz hy hne) m
    (fun z => bandSideJump a m k θ y z v) (bandSideBase s m y) v).trans ?_
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun b hb => ?_)
  have hf : ((bandOpposite s y).filter fun c => bandMeeting a y c < bandMeeting a y b) =
      (bandOpposite s y).filter fun c => |c| < |b| :=
    Finset.filter_congr fun _ hc => band_meeting_lt ha h0 hz hy hne hc (Finset.mem_filter.mp hb).1
  rw [hf]
  rfl

end RemovableSingularityLean.Weights
