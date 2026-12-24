/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the logarithmic test weight with the tilt powers

§4. Raise the two bounds for the regularized square
to the exponent η/2. For the upper bounds use first the unit scale,
then the larger of height and tilt. The constants are independent
of both exponents and the argument includes vanishing tilt.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

theorem tube_weight_power {l K : ℝ} (hl : 0 < l) (hK : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {p η f H s : ℝ},
      η ∈ Ioo (0 : ℝ) 1 → f ∈ Icc (0 : ℝ) 1 → H ∈ Ioc (0 : ℝ) 1 →
      l * f ^ 2 + H ^ 2 ≤ s → s ≤ K * f ^ 2 + H ^ 2 →
      let m := H ^ (-(p + η)) * s ^ (η / 2)
      c * (H ^ (-p) * (f / H) ^ (2 + η)) ≤ m * (f / H) ^ 2 ∧
        m ≤ C * H ^ (-(p + η)) ∧ m ≤ C * H ^ (-p) * (1 + (f / H) ^ η) := by
  refine ⟨min l 1,K + 1,lt_min hl zero_lt_one,by positivity,?_⟩
  intro p η f H s hη hf hH hlo hhi m
  have ha : 0 ≤ η / 2 := div_nonneg hη.1.le zero_le_two
  have hb : η / 2 ≤ 1 := by linarith only [hη.2]
  have hs : 0 ≤ s := (add_nonneg (mul_nonneg hl.le (sq_nonneg f)) (sq_nonneg H)).trans hlo
  have hsq (x : ℝ) (hx : 0 ≤ x) : (x ^ 2) ^ (η / 2) = x ^ η := by
    rw [← Real.rpow_two,← Real.rpow_mul hx,show (2 : ℝ) * (η / 2) = η by ring]
  have hlow : min l 1 * f ^ η ≤ s ^ (η / 2) := by
    have hc : 0 ≤ min l 1 := le_min hl.le zero_le_one
    have h : min l 1 ≤ l ^ (η / 2) :=
      (Real.self_le_rpow_of_le_one hc (min_le_right _ _) hb).trans
        (Real.rpow_le_rpow hc (min_le_left _ _) ha)
    have h' := Real.rpow_le_rpow (mul_nonneg hl.le (sq_nonneg f))
      ((le_add_of_nonneg_right (sq_nonneg H)).trans hlo) ha
    rw [Real.mul_rpow hl.le (sq_nonneg f),hsq f hf.1] at h'
    exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hf.1 _)).trans h'
  have hu (x : ℝ) (hfx : f ≤ x) (hHx : H ≤ x) :
      s ^ (η / 2) ≤ (K + 1) * x ^ η := by
    have hx := hf.1.trans hfx
    have h : s ≤ (K + 1) * x ^ 2 := by
      rw [add_mul,one_mul]
      exact hhi.trans (add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hf.1 hfx 2) hK.le) (pow_le_pow_left₀ hH.1.le hHx 2))
    refine (Real.rpow_le_rpow hs h ha).trans ?_
    rw [Real.mul_rpow (by positivity) (sq_nonneg x),hsq x hx]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
      (le_add_of_nonneg_left hK.le) hb) (Real.rpow_nonneg hx _)
  have he : H ^ (-p) * (f / H) ^ η = H ^ (-(p + η)) * f ^ η := by
    rw [Real.div_rpow hf.1 hH.1.le,div_eq_mul_inv,← Real.rpow_neg hH.1.le,
      mul_left_comm,← Real.rpow_add hH.1,show -p + -η = -(p + η) by ring,mul_comm]
  have hp := (Real.rpow_pos_of_pos hH.1 (-(p + η))).le
  refine ⟨?_,?_,?_⟩
  · refine le_trans (b := H ^ (-(p + η)) * (min l 1 * f ^ η) * (f / H) ^ 2) ?_
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hp) (sq_nonneg _))
    rw [Real.rpow_add_of_nonneg (div_nonneg hf.1 hH.1.le) zero_le_two hη.1.le,
      Real.rpow_two,mul_comm ((f / H) ^ 2),← mul_assoc (H ^ (-p)),he]
    exact le_of_eq (by ring)
  · have h := hu 1 hf.2 hH.2
    rw [Real.one_rpow,mul_one] at h
    exact (mul_le_mul_of_nonneg_left h hp).trans_eq (mul_comm _ _)
  have hmax : max f H ^ η ≤ H ^ η + f ^ η := by
    rcases le_total f H with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hf.1 _)
    rw [max_eq_left h]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hH.1.le _)
  have h := (hu _ (le_max_left f H) (le_max_right f H)).trans
    (mul_le_mul_of_nonneg_left hmax (by positivity))
  refine (mul_le_mul_of_nonneg_left h hp).trans_eq ?_
  have hH' : H ^ (-(p + η)) * H ^ η = H ^ (-p) := by
    rw [← Real.rpow_add hH.1,show -(p + η) + η = -p by ring]
  rw [mul_left_comm,mul_add,hH',← he]
  ring

end RemovableSingularityLean.OneSidedCurvature
