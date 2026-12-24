/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gain in the lower growth exponent

§3. After taking logarithms, the fixed multiplicative
constant contributes a term tending to zero. The geometric factor
gives a positive gain on the dyadic scale.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology

theorem growth_gain {a : ℕ → ℝ} {s C c : ℝ} (hs : 0 < s) (hC : 0 < C) (hc : 0 < c)
    (hb : IsBoundedUnder (· ≤ ·) atTop
      (fun j : ℕ => Real.log (1 + a j) / ((j : ℝ) * Real.log 2)))
    (hg : ∀ᶠ j : ℕ in atTop, c * (1 + s / (2 * C)) ^ j ≤
      Real.exp (-s * ((j : ℝ) * Real.log 2)) * a j) :
    s + Real.log (1 + s / (2 * C)) / Real.log 2 ≤
      liminf (fun j : ℕ => Real.log (1 + a j) / ((j : ℝ) * Real.log 2)) atTop := by
  let b := 1 + s / (2 * C)
  have hpos : 0 < b := by unfold b; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L := s + Real.log b / Real.log 2
  have ht : Tendsto (fun j : ℕ => L + (Real.log c / Real.log 2) / j) atTop (𝓝 L) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := L)).add
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log c / Real.log 2))
  refine ht.liminf_eq.symm.trans_le (liminf_le_liminf ?_ ht.isBoundedUnder_ge hb.isCoboundedUnder_ge)
  filter_upwards [hg, eventually_gt_atTop (0 : ℕ)] with j hj hj'
  have hj₀ : 0 < (j : ℝ) := Nat.cast_pos.mpr hj'
  have hp := mul_pos hc (pow_pos hpos j)
  have ha : 0 < a j := pos_of_mul_pos_right (hp.trans_le hj) (Real.exp_pos _).le
  have hh := Real.log_le_log hp hj
  rw [Real.log_mul hc.ne' (pow_pos hpos j).ne', Real.log_pow,
    Real.log_mul (Real.exp_pos _).ne' ha.ne', Real.log_exp] at hh
  calc
    _ = (s * (j * Real.log 2) + j * Real.log b + Real.log c) / (j * Real.log 2) := by
      unfold L
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (mul_pos hj₀ hlog).le
      linarith only [hh, Real.log_le_log ha (le_add_of_nonneg_left zero_le_one)]

end RemovableSingularityLean.RemovalCriteria
