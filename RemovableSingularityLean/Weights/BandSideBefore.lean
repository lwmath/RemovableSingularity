/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSideBias
import Mathlib.Tactic.Linarith

/-!
# The exact preceding set in oriented bias coordinates
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric OrderedLine MeasureTheory
open scoped Topology

variable {s : Finset ℝ} {a m k : ℝ → ℝ} {y b θ T : ℝ}

private theorem opposite_entry {X Y v : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hv : 0 < v) (hv' : v < 1) :
    X/v < Y/(1-v) ↔ X/(Y+X) < v := by
  rw [div_lt_div_iff₀ hv (sub_pos.mpr hv'),div_lt_iff₀ (add_pos hy hx)]
  constructor <;> intro h <;> linarith only [h]

theorem band_side_before (ha : StrictMonoOn a s) (h0 : (0 : ℝ) ∈ s)
    (hz : a 0 = 0) (hy : y ∈ s) (hne : y ≠ 0)
    (hb : b ∈ s) (u : Bias) :
    entryTime 0 (a b) u < entryTime 0 (a y) u ↔ b ∈ bandNearSide s y ∨
      b ∈ bandOpposite s y ∧ bandMeeting a y b < bandSideBias y u := by
  have hp := bias_pos u
  have hq := bias_lt_one u
  have ho : 0 < |a y| := abs_pos.mpr ((ha.injOn.ne hy h0 hne).trans_eq hz)
  rw [band_side_time ha h0 hz hy hne]
  rcases lt_trichotomy b 0 with h|h|h
  · have hb' := (ha hb h0 h).trans_eq hz
    rw [band_side_time ha h0 hz hb h.ne]
    rcases hne.lt_or_gt with j|j
    · have hy' := (ha hy h0 j).trans_eq hz
      simp only [bandNearSide,bandOpposite,bandSideBias,j.not_gt,h.not_gt,ite_false,
        Finset.mem_filter,h.le,hb,true_and,and_true,and_false,false_and,or_false,
        sub_sub_cancel,div_lt_div_iff_of_pos_right hp,abs_of_neg hb',abs_of_neg hy',
        neg_lt_neg_iff,ha.lt_iff_lt hy hb]
    · simp only [bandNearSide,bandOpposite,bandSideBias,j,h.not_gt,ite_true,ite_false,
        Finset.mem_filter,h.not_ge,hb,h,true_and,false_and,false_or,sub_sub_cancel]
      exact opposite_entry (abs_pos.mpr hb'.ne) ho hp hq
  · subst b
    rw [hz,entryTime_self]
    have hv : 0 < 1 - bandSideBias y u := by linarith only [(band_side_range y u).2]
    rcases hne.lt_or_gt with j|j <;>
      simp [div_pos ho hv,bandNearSide,j,j.not_gt,h0]
  · have hb' := hz.symm.trans_lt (ha h0 hb h)
    rw [band_side_time ha h0 hz hb h.ne']
    rcases hne.lt_or_gt with j|j
    · simp only [bandNearSide,bandOpposite,bandSideBias,j.not_gt,h,ite_false,ite_true,
        Finset.mem_filter,h.not_ge,hb,true_and,and_false,false_or,sub_sub_cancel]
      have hh := opposite_entry (abs_pos.mpr hb'.ne') ho (sub_pos.mpr hq) (sub_lt_self 1 hp)
      rw [sub_sub_cancel] at hh
      exact hh
    · have hy' := hz.symm.trans_lt (ha h0 hy j)
      simp only [bandNearSide,bandOpposite,bandSideBias,j,h,ite_true,Finset.mem_filter,h.le,
        h.not_gt,hb,true_and,false_and,or_false,div_lt_div_iff_of_pos_right (sub_pos.mpr hq),
        abs_of_pos hb',abs_of_pos hy',ha.lt_iff_lt hb hy]

end RemovableSingularityLean.Weights
