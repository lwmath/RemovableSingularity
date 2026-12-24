/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic weights for the intrinsic cutoff

§4. A factor of four between consecutive radii leaves disjoint
transition regions. The logarithmic cost grows at most linearly with
the index, so the sum of the weighted costs decays as the reciprocal
of the harmonic sum.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter

@[expose] noncomputable def tubeCutScale (j : ℕ) : ℝ := 2 * 4 ^ j

@[expose] noncomputable def tubeCutSum (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1)

theorem tube_cut_scale (j : ℕ) :
    2 ≤ tubeCutScale j ∧ tubeCutScale (j + 1) = 4 * tubeCutScale j ∧
    1 + Real.log (tubeCutScale (j + 1)) ≤ 8 * ((j : ℝ) + 1) := by
  unfold tubeCutScale
  refine ⟨le_mul_of_one_le_right zero_le_two (one_le_pow₀ (by norm_num)),?_,?_⟩
  · rw [pow_succ]
    ring
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow, Nat.cast_add, Nat.cast_one]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4))
    (by positivity : 0 ≤ (j : ℝ) + 1)
  linarith only [h, Real.log_le_sub_one_of_pos zero_lt_two, Nat.cast_nonneg (α := ℝ) j]

theorem tube_cut_scale_mono : Monotone tubeCutScale := by
  refine monotone_nat_of_le_succ fun j => ?_
  rw [(tube_cut_scale j).2.1]
  linarith only [(tube_cut_scale j).1]

theorem tube_cut_sum_pos {n : ℕ} (hn : 0 < n) : 0 < tubeCutSum n :=
  Finset.sum_pos (fun _ _ => by positivity) (Finset.nonempty_range_iff.mpr hn.ne')

theorem tube_cut_sum_large (A : ℝ) : ∃ n : ℕ, 0 < n ∧ A ≤ tubeCutSum n :=
  ((eventually_gt_atTop (0 : ℕ)).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_ge_atTop A))).exists

theorem tube_cut_sum_cost {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    (∑ j ∈ Finset.range n, (4 * (1 / ((j : ℝ) + 1) / tubeCutSum n / (tubeCutScale j * t))) ^ 2 *
      ((tubeCutScale (j + 1) * t) ^ 2 * (1 + Real.log (tubeCutScale (j + 1))))) ≤
        2048 / tubeCutSum n := by
  have hs := tube_cut_sum_pos hn
  refine le_trans (b := ∑ j ∈ Finset.range n, 2048 / tubeCutSum n ^ 2 * (1 / ((j : ℝ) + 1)))
    (Finset.sum_le_sum fun j _ => ?_) ?_
  · obtain ⟨hj,he,hl⟩ := tube_cut_scale j
    have hp : 0 < tubeCutScale j := zero_lt_two.trans_le hj
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
      (sq_nonneg _)).trans_eq ?_
    rw [he]
    field_simp
    ring
  rw [← Finset.mul_sum]
  change 2048 / tubeCutSum n ^ 2 * tubeCutSum n ≤ 2048 / tubeCutSum n
  exact le_of_eq (by field_simp)

end RemovableSingularityLean.OneSidedCurvature
