/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import RemovableSingularityLean.IntrinsicFlux.FluxShiftProduct

/-!
# Squared error at the crossings of a turn

§5. At every crossing with positive weight, the excess
over the common error is bounded by the value at that crossing.
The square of the truncated total weight is bounded both by the
total weight and by one.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open scoped ENNReal

theorem flux_hit_minimum {ι : Type} {a D : ℝ≥0∞} {b y : ι → ℝ≥0∞}
    (h : ∀ i, b i ≠ 0 → a ≤ y i + D) :
    a^2 * (min 1 (∑' i, b i))^2 ≤ 2 * (∑' i, y i ^ 2 * b i) + 2 * D^2 := by
  let m := min 1 (∑' i, b i)
  have hm : m ≤ 1 := min_le_left _ _
  have hs : m^2 ≤ m := by
    rw [sq]
    exact mul_le_of_le_one_left zero_le hm
  have he : (a-D)^2 * m^2 ≤ ∑' i, y i ^ 2 * b i := by
    refine (mul_le_mul_right (hs.trans (min_le_right _ _)) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i => ?_
    by_cases hi : b i = 0
    · rw [hi,mul_zero,mul_zero]
    exact mul_le_mul_left (pow_le_pow_left₀ zero_le (tsub_le_iff_right.mpr (h i hi)) 2) _
  have ha : a^2 ≤ 2 * (a-D)^2 + 2 * D^2 :=
    (pow_le_pow_left₀ zero_le (show a ≤ a-D+D from le_tsub_add) 2).trans flux_shift_square
  refine (mul_le_mul_left ha (m^2)).trans ?_
  rw [add_mul,mul_assoc 2 ((a-D)^2)]
  exact add_le_add (mul_le_mul_right he _) (mul_le_of_le_one_right zero_le (hs.trans hm))

end RemovableSingularityLean.IntrinsicFlux
