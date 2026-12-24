/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelEndpoints
public import RemovableSingularityLean.Weights.BandClipBias
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-!
# Velocity of the clipped terminal endpoint

§6. Reflection commutes with clipping on the symmetric bias
interval. The differential therefore changes sign on the negative
side, including at the clipping thresholds.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter
open scoped Topology

theorem band_stop_velocity {a : ℝ → E3 → ℝ} {x : E3} {y : ℝ}
    (ha : ContinuousAt (a y) x) (hay : a y x = y) (hne : y ≠ 0) (T : ℝ) :
    fderiv ℝ (bandClipBias (bandLabelStop a T y)) x =
      (if 0 < y then 1 else -1 : ℝ) • fderiv ℝ (bandClipBias (bandTerminalBias a T y)) x := by
  rcases hne.lt_or_gt with h | h
  · have hclip (r : ℝ) :
        max (1/4) (min (1-r) (3/4)) = 1 - max (1/4) (min r (3/4)) := by
      simp only [max_def, min_def]
      split_ifs <;> linarith
    have he : bandClipBias (bandLabelStop a T y) =ᶠ[𝓝 x]
        fun z => 1 - bandClipBias (bandTerminalBias a T y) z := by
      filter_upwards [ha.eventually (gt_mem_nhds (hay.trans_lt h))] with z hz
      rw [bandClipBias, bandClipBias, bandLabelStop, bandTerminalBias, ite_eq_right h.not_gt,
        abs_of_neg hz, zero_sub, hclip]
    rw [he.fderiv_eq, fderiv_const_sub, ite_eq_right h.not_gt, neg_one_smul]
  rw [ite_eq_left h, one_smul]
  apply EventuallyEq.fderiv_eq
  filter_upwards [ha.eventually (lt_mem_nhds (h.trans_eq hay.symm))] with z hz
  rw [bandClipBias, bandClipBias, bandLabelStop, bandTerminalBias, ite_eq_left h, abs_of_pos hz]

end RemovableSingularityLean.Weights
