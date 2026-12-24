/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Ring

/-!
# Difference of the weighted squares under translation

§5. Expand the difference of the squares about the
destination value. The coefficient error is multiplied by the
square of that same value. All error bounds may be infinite.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open scoped ENNReal
local notation "E" => ENNReal.ofReal

theorem flux_shift_difference {a b p q : ℝ} {D P Q : ℝ≥0∞}
    (ha : E |a-b| ≤ D) (hp : E |q| ≤ P) (hq : E |p-q| ≤ Q) :
    E |a^2*p - b^2*q| ≤ (2 * E |a| * D + D^2) * P + (E |a|)^2 * Q := by
  have hs : E |a^2 - b^2| ≤ 2 * E |a| * D + D^2 := by
    rw [show a^2 - b^2 = 2*a*(a-b) - (a-b)^2 by ring]
    refine ((ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ENNReal.ofReal_add_le).trans ?_
    rw [abs_mul,ENNReal.ofReal_mul (abs_nonneg _),abs_mul,abs_of_pos two_pos,
      ENNReal.ofReal_mul two_pos.le,ENNReal.ofReal_ofNat,abs_pow,
      ENNReal.ofReal_pow (abs_nonneg _)]
    exact add_le_add (mul_le_mul_right ha _) (ENNReal.pow_le_pow_left ha)
  rw [show a^2*p - b^2*q = (a^2 - b^2)*q + a^2*(p-q) by ring]
  refine ((ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ENNReal.ofReal_add_le).trans ?_
  rw [abs_mul,ENNReal.ofReal_mul (abs_nonneg _),abs_mul,ENNReal.ofReal_mul (abs_nonneg _),
    abs_pow,ENNReal.ofReal_pow (abs_nonneg _)]
  exact add_le_add ((mul_le_mul_left hs _).trans (mul_le_mul_right hp _)) (mul_le_mul_right hq _)

end RemovableSingularityLean.IntrinsicFlux
