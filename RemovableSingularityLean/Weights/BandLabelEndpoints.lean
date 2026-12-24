/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelAverage
import Mathlib.Tactic.NormNum

/-!
# The moving upper and lower endpoints for one label

Regularity here only concerns the clipped endpoints at a single
point. Coincidences between meetings and the cutoff are allowed.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {x : E3} {s : Finset ℝ} {a w : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ T y b : ℝ}

@[expose] noncomputable def bandLabelStop (a : ℝ → E3 → ℝ) (T y : ℝ) (z : E3) : ℝ :=
  1 - |a y z| / T

@[expose] noncomputable def bandLabelMeet (a : ℝ → E3 → ℝ) (y b : ℝ) (z : E3) : ℝ :=
  bandMeeting (fun c => a c z) y b

@[expose] def bandLabelRegular (s : Finset ℝ) (a : ℝ → E3 → ℝ) (T y : ℝ) (x : E3) : Prop :=
  let h := bandLabelStop a T y
  DifferentiableAt ℝ (bandClipBias h) x ∧
    ∀ b ∈ bandOpposite s y, DifferentiableAt ℝ
      (bandClipBias (fun z => min (bandLabelMeet a y b z) (h z))) x

theorem band_initial_lower {h : E3 → ℝ} :
    bandClipBias (fun z => min 0 (h z)) = fun _ => 1/4 := by
  funext z
  exact max_eq_left ((min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num)))

theorem band_label_endpoints (hy : y ∈ s) (hay : a y x ≠ 0)
    (ha : ∀ c ∈ s, ContinuousAt (a c) x) (T : ℝ) :
    ContinuousAt (bandLabelStop a T y) x ∧
      ∀ b ∈ bandOpposite s y, ContinuousAt (bandLabelMeet a y b) x := by
  have hc := (ha y hy).abs
  refine ⟨continuousAt_const.sub (hc.div_const T),fun b hb => ?_⟩
  have hd := (ha b (band_opposite_subset s y hb)).abs
  exact hd.div (hc.add hd) (add_pos_of_pos_of_nonneg (abs_pos.mpr hay) (abs_nonneg _)).ne'

end RemovableSingularityLean.Weights
