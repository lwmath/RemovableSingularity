/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSidePieces
import RemovableSingularityLean.OrderedLine.PerturbLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum

/-!
# Continuity of a jump at fixed preceding mass

§6. Throughout the closed bias interval the entry
time is positive and finite, including at the two endpoints.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real OrderedLine MeasureTheory

theorem band_side_continuous {a m k : ℝ → ℝ} {y σ : ℝ} (hi : Integrable k)
    (hay : a y ≠ 0) (hm : 0 < m y) (hs : 0 < σ) (θ : ℝ) :
    ContinuousOn (bandSideJump a m k θ y σ) (Icc (1/4 : ℝ) (3/4)) := by
  intro v hv
  have hd : 0 < 1 - v := sub_pos.mpr (hv.2.trans_lt (by norm_num))
  have ht : ContinuousAt (fun z => |a y| / (1 - z)) v :=
    continuousAt_const.div (continuousAt_const.sub (continuousAt_id' v)) hd.ne'
  have hp := div_pos (abs_pos.mpr hay) hd
  have hr := ht.rpow_const (p := θ) (Or.inl hp.ne')
  have hc (b : ℝ) (hb : 0 < b) :
      ContinuousAt (fun z => cumulative k (-log (b * (|a y| / (1 - z)) ^ θ))) v :=
    (continuous_cumulative hi).continuousAt.comp
      ((continuousAt_const.mul hr).log (mul_pos hb (rpow_pos_of_pos hp θ)).ne').neg
  exact ((hc σ hs).sub (hc (σ + m y) (add_pos hs hm))).continuousWithinAt

end RemovableSingularityLean.Weights
