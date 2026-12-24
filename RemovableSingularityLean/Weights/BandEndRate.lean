/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Exponential decay at the ends of the band

§6. Geometric decay bounds the sum of all the preceding scales
and the current scale. The two exponential factors together use at most
half the decay available at the ends.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Finset

variable {δ : ℕ → ℝ} {ε c M : ℝ}

theorem band_level_sum (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (i : ℕ) :
    (∑ l ∈ range i, δ (l+1)) + δ (i+1) ≤ 2 * δ 1 := by
  suffices (∑ l ∈ range i, δ (l+1)) + 2 * δ (i+1) ≤ 2 * δ 1 by
    linarith only [this, hd (i+1)]
  induction i with
  | zero => rw [sum_range_zero, zero_add]
  | succ i ih =>
    rw [sum_range_succ]
    have h := (div_le_iff₀ (hd (i+1))).mp (hstep (i+1) (Nat.succ_pos i))
    linarith only [ih, h, hd (i+1)]

theorem band_end_rate (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4)
    (hsmall : 40 * δ 1 ≤ ε) (hc : 0 ≤ c) (hu : c ≤ 1) (hm : 0 ≤ M) (i : ℕ) :
    exp (c * (∑ l ∈ range (i+1), δ (l+1)) * M) *
      exp ((4/1000) * (δ (i+1) * M)) * exp (-ε * M / 5) ≤ exp (-ε * M / 10) := by
  have hs := band_level_sum hd hstep i
  have hδ : δ (i+1) ≤ 2 * δ 1 :=
    (le_add_of_nonneg_left (sum_nonneg fun l _ => (hd (l+1)).le)).trans hs
  have hsum : c * (∑ l ∈ range (i+1), δ (l+1)) ≤ 2 * δ 1 := by
    rw [sum_range_succ]
    exact (mul_le_mul_of_nonneg_left hs hc).trans
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) (hd 1).le) hu)
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hsum hm, mul_le_mul_of_nonneg_right hδ hm,
    mul_le_mul_of_nonneg_right hsmall hm, mul_nonneg (hd 1).le hm]

end RemovableSingularityLean.Weights
