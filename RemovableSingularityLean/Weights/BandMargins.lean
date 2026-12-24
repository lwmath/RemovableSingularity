/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Margins for counting all hits on the segment

§6. The count fits in the comparison
length. On every step after the first one the previous cutoff
is smaller than the available margin.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real
open scoped Topology

theorem band_length_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ M : ℝ in atTop, bandLength (δ*M) ≤ 1 / 4 ∧
      bandLength (δ*M) ≤ bandIntermediate (δ*M) := by
  filter_upwards [eventually_ge_atTop (100 / δ)] with M hM
  have H := (div_le_iff₀' hd).mp hM
  rw [band_intermediate,bandLength,exp_le_exp]
  constructor
  · rw [neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [H,add_one_le_exp (1/20 * (δ*M))])
  · linarith only [H]

theorem band_previous_cutoff {δ δ' : ℝ} (hd : 0 < δ) (hd' : 0 < δ')
    (hstep : δ' / δ ≤ 1 / 4) :
    ∀ᶠ M : ℝ in atTop, 2 * bandCutoff (δ*M) ≤ bandCutoff (δ'*M) / 20 := by
  filter_upwards [eventually_ge_atTop (20000 / δ'),eventually_ge_atTop 0] with M hM hm
  have H := (div_le_iff₀' hd').mp hM
  have H' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hstep) hm
  have h : 40 ≤ exp (-(1/1000) * (δ'*M) - -(1/1000) * (δ*M)) :=
    le_trans (by linarith only [H,H']) (add_one_le_exp _)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h
  unfold bandCutoff
  linarith only [h]

end RemovableSingularityLean.Weights
