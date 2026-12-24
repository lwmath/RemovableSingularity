/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCoefficients
import Mathlib.Tactic.Linarith

/-!
# Orienting the bias interval from the side of a fixed label

For a negative label reflect the interval. The entry time of the
chosen label then always increases in the oriented variable.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric OrderedLine MeasureTheory
open scoped Topology

variable {s : Finset ℝ} {a m k : ℝ → ℝ} {y b θ T : ℝ}

@[expose] noncomputable def bandSideBias (y : ℝ) (u : Bias) : ℝ :=
  if 0 < y then (u : ℝ) else 1 - (u : ℝ)

@[expose] noncomputable def bandOpposite (s : Finset ℝ) (y : ℝ) : Finset ℝ :=
  if 0 < y then s.filter (fun b => b < 0) else s.filter (fun b => 0 < b)

@[expose] noncomputable def bandNearSide (s : Finset ℝ) (y : ℝ) : Finset ℝ :=
  if 0 < y then s.filter (fun b => 0 ≤ b ∧ b < y)
  else s.filter (fun b => y < b ∧ b ≤ 0)

@[expose] noncomputable def bandMeeting (a : ℝ → ℝ) (y b : ℝ) : ℝ :=
  |a b| / (|a y| + |a b|)

theorem band_side_range (y : ℝ) (u : Bias) : bandSideBias y u ∈ Icc (1/4:ℝ) (3/4) := by
  unfold bandSideBias
  split
  · exact u.property
  · constructor <;> linarith only [u.property.1,u.property.2]

theorem band_side_time (ha : StrictMonoOn a s) (h0 : (0 : ℝ) ∈ s)
    (hz : a 0 = 0) (hy : y ∈ s) (hne : y ≠ 0) (u : Bias) :
    entryTime 0 (a y) u = |a y| / (1 - bandSideBias y u) := by
  rcases hne.lt_or_gt with h|h
  · have hh := (ha hy h0 h).trans_eq hz
    rw [entryTime,ite_eq_right hh.not_gt,bandSideBias,ite_eq_right h.not_gt,abs_of_neg hh,
      sub_sub_cancel,zero_sub]
  · have hh := hz.symm.trans_lt (ha h0 hy h)
    rw [entryTime,ite_eq_left hh,bandSideBias,ite_eq_left h,abs_of_pos hh,sub_zero]

theorem band_side_terminal (ha : StrictMonoOn a s) (h0 : (0 : ℝ) ∈ s)
    (hz : a 0 = 0) (hy : y ∈ s) (hne : y ≠ 0) (ht : 0 < T) (u : Bias) :
    entryTime 0 (a y) u < T ↔ bandSideBias y u < 1 - |a y| / T := by
  have hp : 0 < 1 - bandSideBias y u := by linarith only [(band_side_range y u).2]
  rw [band_side_time ha h0 hz hy hne,div_lt_iff₀ hp,lt_sub_comm,div_lt_iff₀' ht]

end RemovableSingularityLean.Weights
