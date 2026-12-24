/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandEntryDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrating the jump over the fraction of an atom

§6. Substituting the admitted mass q = r m
puts the jump on a fixed unit interval before differentiation.
-/

public section

namespace RemovableSingularityLean.Weights

open Set MeasureTheory

theorem band_fraction_jump {k : ℝ → ℝ} (hk : Continuous k) (hi : Integrable k)
    {σ m t : ℝ} (hs : 0 < σ) (hm : 0 < m) (ht : 0 < t) (θ : ℝ) :
    bandJump k θ σ m t = ∫ r in Ioc (0 : ℝ) 1,
      k (-Real.log ((σ + r*m) * t ^ θ)) * (m / (σ + r*m)) := by
  have he := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun q => k (-Real.log ((σ + q) * t ^ θ)) / (σ + q)) m
  rw [zero_mul, one_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hm.le, smul_eq_mul, ← integral_const_mul] at he
  rw [band_jump_integral hk hi hs hm.le ht θ, ← he]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  rw [← mul_div_assoc, ← mul_div_assoc, mul_comm m]

end RemovableSingularityLean.Weights
