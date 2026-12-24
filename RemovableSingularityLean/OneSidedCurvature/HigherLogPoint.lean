/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Young's inequality for the logarithmic test

§4. The flux term is retained with its sign. After
integration its coefficient multiplies the integral of a divergence,
which vanishes for a compactly supported test.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open scoped RealInnerProductSpace

variable {c C η z v f : ℝ} {Y L G : E3}

private theorem higher_log_cross {d : ℝ} (hd : 0 < d) (hη : 0 < η) (a b : ℝ) :
    2 * a * b ≤ d * η * a ^ 2 + d⁻¹ * η⁻¹ * b ^ 2 := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < d * η)).mp
  field_simp
  nlinarith only [sq_nonneg (d * η * a - b)]

private theorem higher_log_mixed {d : ℝ} (hd : 0 < d) (hη : 0 < η)
    (hz : 0 ≤ z) (hg : ‖Y‖ ≤ C * (‖L‖ + v)) (G : E3) :
    -(2 * z * ⟪Y, G⟫) ≤ d * η * (z ^ 2 * ‖L‖ ^ 2 + z ^ 2 * v ^ 2) +
      (2 * d⁻¹ * C ^ 2) * η⁻¹ * ‖G‖ ^ 2 := by
  have hh : -⟪Y, G⟫ ≤ C * (‖L‖ + v) * ‖G‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _)))
  have ht := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * z)
  linarith only [ht, higher_log_cross hd hη (z * ‖L‖) (C * ‖G‖),
    higher_log_cross hd hη (z * v) (C * ‖G‖)]

private theorem higher_log_coercive (hc : 0 < c) (hC : 0 < C) (hη : 0 < η)
    (hη' : η < 1) (hz : 0 ≤ z) (hp : c * ‖L‖ ^ 2 - C * v ^ 2 ≤ ⟪Y, L⟫)
    (hg : ‖Y‖ ≤ C * (‖L‖ + v)) (hf : -C * v ^ 2 ≤ f) (G : E3) :
    let d := c / 2
    let B := 2 * C + d + 2 * d⁻¹ * C ^ 2
    d * η * z ^ 2 * ‖L‖ ^ 2 ≤ B * v ^ 2 * z ^ 2 + B * η⁻¹ * ‖G‖ ^ 2 +
      (z ^ 2 * f + ⟪Y, (η * z ^ 2) • L + (2 * z) • G⟫) := by
  intro d B
  have hd : 0 < d := half_pos hc
  have hmix := higher_log_mixed hd hη hz hg G
  have hpair := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ η * z ^ 2)
  have hdiv := mul_le_mul_of_nonneg_left hf (sq_nonneg z)
  have hshort := mul_le_mul_of_nonneg_right hη'.le
    (by positivity : 0 ≤ (C + d) * z ^ 2 * v ^ 2)
  have hx : 0 ≤ 2 * d⁻¹ * C ^ 2 * v ^ 2 * z ^ 2 := by positivity
  have hy : 0 ≤ (2 * C + d) * η⁻¹ * ‖G‖ ^ 2 := by positivity
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  unfold B
  rw [show c = 2 * d by unfold d; ring] at hpair
  linarith only [hmix, hpair, hdiv, hshort, hx, hy]

/-- The coefficient of each error term is independent of the exponent,
the flux, the surface and the test function. -/
theorem higher_log_point (hc : 0 < c) (hC : 0 < C) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧ ∀ {η z v f : ℝ} {Y L G : E3}, 0 < η → η < 1 →
      0 ≤ z → 1 ≤ v → c * ‖L‖ ^ 2 - C * v ^ 2 ≤ ⟪Y, L⟫ →
      ‖Y‖ ≤ C * (‖L‖ + v) → -C * v ^ 2 ≤ f →
      η * (v ^ η * z ^ 2 * ‖L‖ ^ 2) ≤
        B * (v ^ (2 + η) * z ^ 2) + B * η⁻¹ * (v ^ η * ‖G‖ ^ 2) +
        a * (v ^ η * (z ^ 2 * f + ⟪Y, (η * z ^ 2) • L + (2 * z) • G⟫)) := by
  let d := c / 2
  let B := 2 * C + d + 2 * d⁻¹ * C ^ 2
  have hd : 0 < d := half_pos hc
  have hB : 0 < B := by unfold B; positivity
  refine ⟨d⁻¹ * B, d⁻¹, by positivity, by positivity, ?_⟩
  intro η z v f Y L G hη hη' hz hv hp hg hf
  have hv₀ := zero_lt_one.trans_le hv
  have h := mul_le_mul_of_nonneg_left (higher_log_coercive hc hC hη hη' hz hp hg hf G)
    (by positivity : 0 ≤ d⁻¹ * v ^ η)
  rw [Real.rpow_add hv₀, Real.rpow_two]
  calc
    _ = d⁻¹ * v ^ η * (d * η * z ^ 2 * ‖L‖ ^ 2) := by field_simp
    _ ≤ _ := h
    _ = _ := by
      change d⁻¹ * v ^ η * (B * v ^ 2 * z ^ 2 + B * η⁻¹ * ‖G‖ ^ 2 + _) = _
      ring

end RemovableSingularityLean.OneSidedCurvature
