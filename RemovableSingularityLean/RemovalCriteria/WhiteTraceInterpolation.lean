/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Interpolation for the angular boundary data

§3. Combine a fixed local Hölder bound of exponent one half
with a small uniform bound. On longer arcs the uniform bound alone
controls the Hölder quotient of exponent one quarter.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

/-- A single threshold for the uniform norm makes the global
quarter-Hölder seminorm small for every trace with the stated modulus. -/
theorem white_trace_interpolation {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ g : ℝ → ℝ, (∀ t, |g t| ≤ δ) →
      (∀ t s : ℝ, |s - t| < 1 / 64 → |g s - g t| ≤ C * Real.sqrt |s - t|) →
      ∀ t s : ℝ, |g s - g t| ≤ ε * |s - t| ^ (1 / 4 : ℝ) := by
  let δ := min 1 (min (ε / 8) (ε ^ 2 / (2 * (C + 1))))
  have hδ : 0 < δ := by
    unfold δ
    positivity
  have hd : δ ≤ ε / 8 ∧ δ ≤ ε ^ 2 / (2 * (C + 1)) := le_min_iff.mp (min_le_right _ _)
  have hc : 2 * δ * C ≤ ε ^ 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hd.2
    linarith only [h, hδ]
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  intro g hg hm t s
  have hb : |g s - g t| ≤ 2 * δ := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hg s) (hg t))
  have hr := Real.rpow_nonneg (abs_nonneg (s - t)) (1 / 4 : ℝ)
  have hq : (|s - t| ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt |s - t| := by
    rw [← Real.rpow_mul_natCast (abs_nonneg _), Real.sqrt_eq_rpow]
    norm_num
  rcases lt_or_ge |s - t| (1 / 64) with h | h
  · apply le_of_sq_le_sq _ (mul_nonneg hε.le hr)
    rw [mul_pow, hq, sq]
    have hmul := mul_le_mul hb (hm t s h) (abs_nonneg _) (by positivity)
    linarith only [hmul, mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg |s - t|)]
  have hl : 1 / 4 ≤ |s - t| ^ (1 / 4 : ℝ) := by
    apply le_of_sq_le_sq _ hr
    rw [hq]
    exact Real.le_sqrt_of_sq_le ((by norm_num : ((1 / 4 : ℝ) ^ 2) ^ 2 ≤ 1 / 64).trans h)
  linarith only [hb, hd.1, mul_le_mul_of_nonneg_left hl hε.le]

end RemovableSingularityLean.RemovalCriteria