/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The cost of the lifted endpoint

§6. Multiplying the remaining length by the upper
curvature denominator costs at most 1 + ξ. The same factor in
the speed estimate cancels when the path length is added back.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set
open scoped ENNReal NNReal

theorem tube_band_cost {σ ξ a b t : ℝ} (hσ : 0 < σ) (hξ : 0 < ξ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hbase : σ ≤ (1 + ξ) * t + 1 / (1 + a)) (hupper : b ≤ a + ξ / σ) :
    (1 - ξ) * σ ≤ t + 1 / (1 + b) := by
  let q := σ - (1 + ξ) * t
  have hq : q ≤ 1 / (1 + a) := by unfold q; linarith only [hbase]
  have hq' : q ≤ σ := sub_le_self _ (by positivity)
  have hc : q * (1 + b) ≤ 1 + ξ := by
    rcases le_total q 0 with hn|hn
    · exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans (by positivity)
    have h₁ := (le_div_iff₀ (by positivity : 0 < 1 + a)).mp hq
    have h₂ := mul_le_mul_of_nonneg_left hupper hn
    have h₃ := mul_le_mul_of_nonneg_right hq' (div_pos hξ hσ).le
    rw [mul_div_cancel₀ _ hσ.ne'] at h₃
    linarith only [h₁,h₂,h₃]
  have hd : σ / (1 + ξ) ≤ t + 1 / (1 + b) := by
    have he := (le_div_iff₀ (by positivity : 0 < 1 + b)).mpr hc
    unfold q at he
    rw [div_le_iff₀ (by positivity : 0 < 1 + ξ),add_mul,div_mul_eq_mul_div,one_mul]
    linarith only [he]
  refine le_trans ?_ hd
  rw [le_div_iff₀ (by positivity : 0 < 1 + ξ)]
  linarith only [mul_nonneg (sq_nonneg ξ) hσ.le]

end RemovableSingularityLean.OneSidedCurvature
