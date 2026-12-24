/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing the disk area at small scales

Choose the moment order so that the power gain exceeds the area
loss by at least one full power of the radius. The remaining small
factor absorbs the constants uniformly in the two heights.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

theorem tube_wall_hit_scale {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ {b C : ℝ}, 0 < b → 0 < C → ∃ ε ∈ Ioc (0 : ℝ) 1,
      ∀ {ρ u a : ℝ}, ρ ∈ Ioc (0 : ℝ) ε → 0 < u → 0 < a →
        (ρ * b) ^ 2 * (a / 3) ^ q ≤ C * u ^ q → a ≤ (ρ ^ 4) ^ (-δ) * u := by
  obtain ⟨q, hq⟩ := exists_nat_gt (3 / (4 * δ))
  have hq₀ : 0 < q := Nat.cast_pos.mp (lt_trans (by positivity) hq)
  have hgain := (div_lt_iff₀' (by positivity : 0 < 4 * δ)).mp hq
  refine ⟨q, hq₀, ?_⟩
  intro b C hb hC
  refine ⟨min 1 (b ^ 2 / (C * 3 ^ q)), ⟨by positivity, min_le_left _ _⟩, ?_⟩
  intro ρ u a hρ hu ha h
  have hρ₀ := hρ.1
  obtain ⟨hρ₁, hsmall⟩ := le_min_iff.mp hρ.2
  have hp : ρ⁻¹ ≤ ρ ^ 2 * ((ρ ^ 4) ^ (-δ)) ^ q := by
    rw [← Real.rpow_natCast_mul hρ₀.le 4, ← Real.rpow_mul_natCast hρ₀.le,
      ← Real.rpow_two, ← Real.rpow_add hρ₀, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_ge hρ₀ hρ₁
    push_cast
    linarith only [hgain]
  have hc : C * 3 ^ q ≤ b ^ 2 * ρ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀' hρ₀]
    exact (le_div_iff₀ (by positivity)).mp hsmall
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  apply (pow_le_pow_iff_left₀ ha.le (by positivity) hq₀.ne').mp
  apply (mul_le_mul_iff_right₀ (pow_pos (mul_pos hρ₀ hb) 2)).mp
  calc
    _ ≤ C * u ^ q * 3 ^ q := h
    _ = C * 3 ^ q * u ^ q := mul_right_comm _ _ _
    _ ≤ b ^ 2 * (ρ ^ 2 * ((ρ ^ 4) ^ (-δ)) ^ q) * u ^ q :=
      mul_le_mul_of_nonneg_right
        (hc.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))) (pow_pos hu q).le
    _ = _ := by rw [mul_pow, mul_pow]; ring

end RemovableSingularityLean.OneSidedCurvature
