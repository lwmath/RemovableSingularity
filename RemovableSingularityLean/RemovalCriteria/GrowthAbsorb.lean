/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorption for small radial exponents

§3. Choosing the exponent so that C s ≤ 1 bounds the
quadratic term in the curvature estimate by half the radial term.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

theorem growth_absorb {C : ℝ} (hC : 0 < C) :
    ∃ s₀ L : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ 0 < L ∧ ∀ s ∈ Set.Ioc 0 s₀,
      ∀ D P G Z H : ℝ, 0 ≤ D → 0 ≤ G → 0 ≤ Z → 0 ≤ H →
        s * D ≤ P + 2 * H → P ≤ C * (s ^ 2 / 2 * D + 2 * G + Z) →
        s * D + P ≤ L * (G + Z + H) := by
  refine ⟨min (1 / 2) (1 / C), 8 * C + 6, by positivity,
    (min_le_left _ _).trans_lt (by norm_num), by positivity, ?_⟩
  intro s hs D P G Z H hD hG hZ hH hd hp
  have hc : s * C ≤ 1 := (le_div_iff₀ hC).mp (hs.2.trans (min_le_right _ _))
  have he := mul_le_mul_of_nonneg_right hc (mul_nonneg hs.1.le hD)
  linarith only [hd, hp, he, hG, hZ, mul_nonneg hC.le hZ, mul_nonneg hC.le hH]

end RemovableSingularityLean.RemovalCriteria
