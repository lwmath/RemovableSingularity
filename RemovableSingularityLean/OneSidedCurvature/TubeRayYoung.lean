/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A pointwise estimate after the last height crossing

§4. Split at tilt 1/(4R) and use weighted Young in
place of the integral Hölder step. The small tilts account for
at most half the height drop, and η log R ≤ 1 controls the ratio
of the squared tilt to its power 2+η on the remaining set.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


private theorem tube_ray_power {R f η : ℝ} (hR : 2 ≤ R) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hsmall : η * Real.log R ≤ 1) (hf : 1 / (4 * R) ≤ f) :
    f ^ 2 ≤ 4 * Real.exp 1 * f ^ (2 + η) := by
  have hr : 0 < R := by linarith
  have hf' : 0 < f := lt_of_lt_of_le (by positivity) hf
  have h₁ : R ^ η ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hr,mul_comm]
    exact Real.exp_le_exp.mpr hsmall
  have h₂ : (4 : ℝ) ^ η ≤ 4 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hη.2.le)
  have hpow : 1 ≤ 4 * Real.exp 1 * f ^ η := by
    calc
      _ = (4 * R) ^ η * (1 / (4 * R)) ^ η := by
        rw [← Real.mul_rpow (by positivity) (by positivity),mul_one_div,
          div_self (by positivity),Real.one_rpow]
      _ ≤ _ := by
        rw [Real.mul_rpow (by positivity) hr.le]
        exact mul_le_mul (mul_le_mul h₂ h₁ (by positivity) (by positivity))
          (Real.rpow_le_rpow (by positivity) hf hη.1.le) (by positivity) (by positivity)
  rw [Real.rpow_add hf',Real.rpow_two]
  exact (le_mul_of_one_le_left (sq_nonneg f) hpow).trans_eq (by ring)

theorem tube_ray_young {R t η L z x j f : ℝ} (hR : 2 ≤ R) (ht : 0 < t)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : η * Real.log R ≤ 1)
    (hL : 0 < L) (hz : 0 < z) (hx : 0 < x) (hj : L * x / 8 ≤ j) (hf : 0 ≤ f) :
    2 * f ≤ 1 / (2 * R) + t / (4 * z) * x⁻¹ +
      (128 * Real.exp 1 * z / (L * t)) * (f ^ (2 + η) * j) := by
  have hr : 0 < R := by linarith
  have hj' : 0 < j := lt_of_lt_of_le (by positivity) hj
  rcases le_total f (1 / (4 * R)) with ha | ha
  · have hb : 2 * f ≤ 1 / (2 * R) := (mul_le_mul_of_nonneg_left ha zero_le_two).trans_eq
      (by ring)
    exact (hb.trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  have hpow := tube_ray_power hR hη hsmall ha
  have hy : 2 * f ≤ t / (4 * z) * x⁻¹ + 4 * z * x / t * f ^ 2 := by
    field_simp
    linarith only [sq_nonneg (t - 4 * z * x * f)]
  refine hy.trans (add_le_add (le_add_of_nonneg_left (by positivity)) ?_)
  calc
    _ ≤ 4 * z * x / t * (4 * Real.exp 1 * f ^ (2 + η)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (128 * Real.exp 1 * z / (L * t)) * (f ^ (2 + η) * (L * x / 8)) := by
      field_simp
      ring
    _ ≤ _ := by gcongr


end RemovableSingularityLean.OneSidedCurvature
