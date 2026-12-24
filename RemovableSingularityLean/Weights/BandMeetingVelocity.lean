/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelEndpoints
public import RemovableSingularityLean.Weights.BandClipBias
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-!
# Opposite velocities of a clipped meeting

The two labels describe the same meeting in opposite bias coordinates.
Near the base point their heights have fixed signs, and reflection
commutes with clipping even at the interval endpoints.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter
open scoped Topology

theorem band_meeting_velocity {a : ℝ → E3 → ℝ} {x : E3} {p q : ℝ}
    (hp : ContinuousAt (a p) x) (hq : ContinuousAt (a q) x)
    (hp' : 0 < a p x) (hq' : a q x < 0) :
    let u := fun z => (0 - a q z) / (a p z - a q z)
    fderiv ℝ (bandClipBias (bandLabelMeet a p q)) x = fderiv ℝ (bandClipBias u) x ∧
      fderiv ℝ (bandClipBias (bandLabelMeet a q p)) x = -fderiv ℝ (bandClipBias u) x := by
  intro u
  have hs := (hp.eventually (lt_mem_nhds hp')).and (hq.eventually (gt_mem_nhds hq'))
  constructor
  · apply EventuallyEq.fderiv_eq
    filter_upwards [hs] with z hz
    simp only [bandClipBias, bandLabelMeet, bandMeeting, abs_of_pos hz.1,
      abs_of_neg hz.2, u, sub_eq_add_neg, zero_add]
  have hclip (r : ℝ) :
      max (1/4) (min (1-r) (3/4)) = 1 - max (1/4) (min r (3/4)) := by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  rw [← fderiv_const_sub (1 : ℝ)]
  apply EventuallyEq.fderiv_eq
  filter_upwards [hs] with z hz
  have he : bandLabelMeet a q p z = 1 - u z := by
    dsimp only [bandLabelMeet, bandMeeting, u]
    rw [abs_of_pos hz.1, abs_of_neg hz.2, add_comm, ← sub_eq_add_neg,
      one_sub_div (sub_pos.mpr (hz.2.trans hz.1)).ne', zero_sub, sub_neg_eq_add, sub_add_cancel]
  rw [bandClipBias, he, bandClipBias, hclip]

end RemovableSingularityLean.Weights
