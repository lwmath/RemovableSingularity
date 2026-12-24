/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandJumpBound
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Averaging the boundary estimate in the bias

§6. Integrate the scalar quadratic inequality for the norm of
the boundary term and take its discriminant. This also covers zero
total jump without division by the mass.
-/

public section

namespace RemovableSingularityLean.Weights

open MeasureTheory OrderedLine

theorem band_jump_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Bias → E} {A B : Bias → ℝ} (hY : Integrable Y biasMeasure)
    (hA : Integrable A biasMeasure) (hB : Integrable B biasMeasure)
    (h : ∀ᵐ u ∂biasMeasure, 0 ≤ A u ∧ 0 ≤ B u ∧ ‖Y u‖ ^ 2 ≤ A u * B u)
    (ha : (∫ u, A u ∂biasMeasure) ≤ 1) :
    ‖∫ u, Y u ∂biasMeasure‖ ^ 2 ≤ (∫ u, A u ∂biasMeasure) * (∫ u, B u ∂biasMeasure) ∧
    (∫ u, A u ∂biasMeasure) * (∫ u, B u ∂biasMeasure) ≤ ∫ u, B u ∂biasMeasure := by
  refine ⟨?_, mul_le_of_le_one_left (integral_nonneg_of_ae (h.mono fun _ hu => hu.2.1)) ha⟩
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm Y) 2).trans ?_
  have hq (t : ℝ) : 0 ≤ (∫ u, A u ∂biasMeasure) * (t * t) +
      (-2 * ∫ u, ‖Y u‖ ∂biasMeasure) * t + ∫ u, B u ∂biasMeasure := by
    have hi : (∫ u, 2 * t * ‖Y u‖ ∂biasMeasure) ≤
        ∫ u, t ^ 2 * A u + B u ∂biasMeasure := by
      refine integral_mono_ae (hY.norm.const_mul _) ((hA.const_mul _).add hB) ?_
      filter_upwards [h] with u hu
      rw [mul_assoc]
      refine two_mul_le_add_of_sq_le_mul (mul_nonneg (sq_nonneg _) hu.1) hu.2.1 ?_
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hu.2.2 (sq_nonneg _)
    rw [integral_add (hA.const_mul _) hB, integral_const_mul, integral_const_mul] at hi
    linarith only [hi]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  linarith only [hd]

end RemovableSingularityLean.Weights
