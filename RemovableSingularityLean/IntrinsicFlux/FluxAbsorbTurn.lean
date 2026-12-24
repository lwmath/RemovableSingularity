/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorbing the terminal trace contribution of a turn

Only the trace integral must be finite. Cancel its quarter share
in the nonnegative extended reals, keeping both other costs unrestricted.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open LocalGeometry
open scoped ENNReal

local notation "E" => ENNReal.ofReal

theorem flux_absorb_turn {l x z : ℝ} {J R W : ℝ≥0∞}
    (hl : 0 < l) (hj : J < ⊤)
    (hr : E (svAreaFactor * ((l-l/4)*J.toReal) - x - z) ≤ R)
    (hz : E |z| ≤ W + E (svAreaFactor*l/4)*J) :
    E (svAreaFactor * ((l/2)*J.toReal) - x) ≤ R + W := by
  rcases le_or_gt (svAreaFactor * ((l/2)*J.toReal) - x) 0 with h|h
  · rw [ENNReal.ofReal_of_nonpos h]
    exact zero_le
  let t := svAreaFactor*l/4 * J.toReal
  have hc : 0 ≤ svAreaFactor*l/4 := div_nonneg (mul_pos svAreaFactor_pos hl).le (by norm_num)
  have ht : 0 ≤ t := mul_nonneg hc ENNReal.toReal_nonneg
  have he : E t = E (svAreaFactor*l/4)*J := by
    unfold t
    rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_toReal hj.ne]
  rw [← he] at hz
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := t))).mp
  rw [← ENNReal.ofReal_add h.le ht,add_assoc]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add_le.trans (add_le_add hr hz))
  unfold t
  linarith only [le_abs_self z]

end RemovableSingularityLean.IntrinsicFlux
