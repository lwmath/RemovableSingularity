/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing the wall iteration cost into a power of the scale

§4. The area factor cancels the inverse square of the
radius. The remaining exponent is at least half the tilt gain.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

theorem tube_wall_iter_scale {a c B A p η δ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hB : 0 < B) (hA : 0 < A) (hp : 0 < p) (hη : η ∈ Ioc (0 : ℝ) 1) (hd : 0 < δ)
    (hsmall : p * δ < η / 8) :
    ∃ W : ℝ, 0 < W ∧ ∀ ρ ∈ Ioc (0 : ℝ) 1,
      (a * (B * (ρ ^ 4) ^ (-δ)) ^ p / (c * ρ ^ 2) + 1) * (A * (6 * ρ) ^ (2 + η)) ≤
        W * (ρ ^ 4) ^ (η / 8) := by
  refine ⟨(a * B ^ p / c + 1) * (A * 6 ^ (2 + η)),by positivity,?_⟩
  intro ρ hρ
  have hr := hρ.1
  have hfour (q : ℝ) : (ρ ^ 4) ^ q = ρ ^ (4 * q) := by
    rw [Real.rpow_mul hr.le,← Real.rpow_natCast ρ 4]
    norm_num
  have h₁ : ((ρ ^ 4) ^ (-δ)) ^ p * ρ ^ η ≤ (ρ ^ 4) ^ (η / 8) := by
    rw [hfour,← Real.rpow_mul hr.le,← Real.rpow_add hr,hfour]
    exact Real.rpow_le_rpow_of_exponent_ge hr hρ.2 (by linarith only [hsmall])
  have h₂ : ρ ^ 2 * ρ ^ η ≤ (ρ ^ 4) ^ (η / 8) := by
    rw [← Real.rpow_two,← Real.rpow_add hr,hfour]
    have he : 4 * (η / 8) ≤ 2 := by linarith only [hη.2]
    exact Real.rpow_le_rpow_of_exponent_ge hr hρ.2
      (he.trans (by linarith only [mul_pos hp hd,hsmall]))
  calc
    _ = (a * B ^ p / c * (((ρ ^ 4) ^ (-δ)) ^ p * ρ ^ η) + ρ ^ 2 * ρ ^ η) *
        (A * 6 ^ (2 + η)) := by
      rw [Real.mul_rpow hB.le (by positivity),Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hr.le,
        Real.rpow_add hr,Real.rpow_two]
      field_simp
    _ ≤ (a * B ^ p / c * (ρ ^ 4) ^ (η / 8) + (ρ ^ 4) ^ (η / 8)) *
        (A * 6 ^ (2 + η)) := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂) (by positivity)
    _ = _ := by ring

end RemovableSingularityLean.OneSidedCurvature
