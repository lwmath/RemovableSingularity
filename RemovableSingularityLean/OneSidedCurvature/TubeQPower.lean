/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightPower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cost of the weighted test in the defect estimate

§4. The fourth-power coefficient does not involve the
margin or the exponent increment.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

theorem tube_q_power {p L B : ℝ} (hp : 0 < p) (hL : 0 < L) (hB : 0 < B) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {r η H f h u g : ℝ},
      r ∈ Ioc (0 : ℝ) 1 → η ∈ Ioo (0 : ℝ) 1 → 0 < H → 0 ≤ f →
      0 ≤ h → h ≤ H → 0 ≤ u → u ≤ H ^ (-(p + η) / 2) →
      0 ≤ g → g ≤ H ^ (-(p + η) / 2) * (L / r + 2 * ((p + η) / 2) * (f / H)) →
      B * ((u ^ 2 + g ^ 2) * (f ^ 2 + h ^ 2)) ≤
        c * (H ^ (-(p + η) - 2) * f ^ 4) + A / r ^ 2 * (H ^ (-(p + η)) * (f ^ 2 + H ^ 2)) := by
  let P := p + 1
  have hP : 0 < P := by unfold P; positivity
  refine ⟨B * 2 * P ^ 2,B * (1 + 2 * L ^ 2 + 2 * P ^ 2),by positivity,by positivity,?_⟩
  intro r η H f h u g hr hη hH hf hh hh' hu hu' hg hg'
  have hrp := hr.1
  have hw : (H ^ (-(p + η) / 2)) ^ (2 : ℕ) = H ^ (-(p + η)) := by
    simpa using weight_power_eq hH (by norm_num : (0 : ℝ) < 2) (p + η)
  have hu₂ := (pow_le_pow_left₀ hu hu' 2).trans_eq hw
  have ht : 2 * ((p + η) / 2) ≤ P := by unfold P; linarith [hη.2]
  have hg₂ : g ^ 2 ≤ H ^ (-(p + η)) * (2 * (L / r) ^ 2 + 2 * (P * (f / H)) ^ 2) := by
    have hg₁ := hg'.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ f / H)) (L / r))
      (Real.rpow_nonneg hH.le _))
    refine (pow_le_pow_left₀ hg hg₁ 2).trans ?_
    rw [mul_pow, hw]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hH.le _)
    nlinarith only [sq_nonneg (L / r - P * (f / H))]
  have h₀ := mul_le_mul (add_le_add hu₂ hg₂)
    (add_le_add_right (pow_le_pow_left₀ hh hh' 2) (f ^ 2)) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left h₀ hB.le).trans ?_
  rw [Real.rpow_sub hH,Real.rpow_two]
  have hr₂ : r ^ 2 ≤ 1 := pow_le_one₀ hrp.le hr.2
  have hsmall : (1 + 2 * P ^ 2) * r ^ 2 ≤ 1 + 2 * P ^ 2 :=
    mul_le_of_le_one_right (by positivity) hr₂
  have h1 := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ f ^ 2 + H ^ 2)
  have h3 : 0 ≤ H ^ 2 * (2 * P ^ 2 * r ^ 2 * H ^ 2) := by positivity
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ H ^ 2),h3]

end RemovableSingularityLean.OneSidedCurvature
