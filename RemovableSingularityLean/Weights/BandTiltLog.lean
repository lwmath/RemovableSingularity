/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic distances on one side of the central line

§6. Use the nearer absolute height and the separation
on this side. No lower bound on either quantity is needed.
-/

public section

namespace RemovableSingularityLean.Weights

open Real


theorem band_tilt_log {a b t u q : ℝ} (ha : 0 < a) (hab : a ≤ b) (htu : t ≤ u)
    (hq : q ≤ 1/2) (ht : |t-a| ≤ q*a)
    (hgap : |(u-t)-(b-a)| ≤ q*(b-a)) :
    |log (u/t)| ≤ 3 * |log (b/a)| := by
  have ht' : a/2 ≤ t := by
    linarith only [(abs_le.mp ht).1,mul_le_mul_of_nonneg_right hq ha.le]
  have ht₀ := (half_pos ha).trans_le ht'
  have hg : u-t ≤ 3/2*(b-a) := by
    linarith only [(abs_le.mp hgap).2,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hab)]
  have hs : 1 ≤ b/a := (one_le_div ha).mpr hab
  have h : u/t ≤ (b/a)^3 := by
    calc
      _ = 1 + (u-t)/t := by rw [sub_div,div_self ht₀.ne'];ring
      _ ≤ 1 + (3/2*(b-a))/(a/2) := by
        have hb := sub_nonneg.mpr hab
        exact add_le_add_right (div_le_div₀ (by positivity) hg (half_pos ha) ht') _
      _ = 1 + 3*(b/a-1) := by
        field_simp
      _ ≤ _ := by
        nlinarith only [mul_nonneg (sq_nonneg (b/a-1)) (show 0 ≤ b/a + 2 by linarith only [hs])]
  have hh := (one_le_div ht₀).mpr htu
  rw [abs_of_nonneg (log_nonneg hh),abs_of_nonneg (log_nonneg hs)]
  have he := log_le_log (zero_lt_one.trans_le hh) h
  rw [log_pow] at he
  norm_num at he
  exact he

end RemovableSingularityLean.Weights
