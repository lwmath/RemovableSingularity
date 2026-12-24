/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandClipBias
import Mathlib.Tactic.NormNum

/-!
# Clipped bounds and the velocity at a collapsed interval

At a point of coincidence, the nonnegative length of a differentiable
moving interval has derivative zero. No choice of order at the tie
is needed.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {U : Set E3} {x : E3} {f : E3 → ℝ → ℝ} {a b : E3 → ℝ} {A B : Form}

theorem band_clip_range (a : E3 → ℝ) (x : E3) : bandClipBias a x ∈ I₀ :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem band_clip_order (a b : E3 → ℝ) (x : E3) :
    bandClipBias (fun z => min (a z) (b z)) x ≤ bandClipBias b x :=
  max_le_max le_rfl (min_le_min (min_le_right _ _) le_rfl)

theorem band_collapsed_velocity (hab : ∀ z, a z ≤ b z) (he : a x = b x)
    (ha : HasFDerivAt a A x) (hb : HasFDerivAt b B x) : B = A := by
  have hm : IsLocalMin (fun z => b z - a z) x := by
    refine Eventually.of_forall fun z => ?_
    change b x - a x ≤ b z - a z
    rw [he,sub_self]
    exact sub_nonneg.mpr (hab z)
  exact sub_eq_zero.mp (hm.hasFDerivAt_eq_zero (hb.sub ha))

end RemovableSingularityLean.Weights
