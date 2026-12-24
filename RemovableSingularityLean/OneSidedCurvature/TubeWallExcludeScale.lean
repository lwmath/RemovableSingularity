/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exclusion at the final wall scale

§4. Both alternatives give a lower bound for the radius with
exponent max 1 (b / η). The upper bound for its square has strictly
larger exponent, which gives one threshold for both alternatives.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

private theorem tube_wall_exclude_lower {c A b η τ t : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hη : 0 < η) (hτ : 0 < τ) (ht : 0 < t)
    (h : c * t ^ 2 * (4 * t) ^ (-(2 + η)) ≤ A * τ ^ (-b)) :
    (c / (A * 4 ^ (2 + η))) ^ η⁻¹ * τ ^ (b / η) ≤ t := by
  apply (Real.rpow_le_rpow_iff (by positivity) ht.le hη).mp
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_inv_rpow (by positivity) hη.ne',
    ← Real.rpow_mul hτ.le,div_mul_cancel₀ _ hη.ne']
  rw [Real.rpow_neg (by positivity),Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) ht.le,
    Real.rpow_add ht,Real.rpow_two,Real.rpow_neg hτ.le] at h
  field_simp at h ⊢
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

theorem tube_wall_exclude_scale {c C A b p η : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hA : 0 < A) (hb : 0 < b) (hη : 0 < η) (hp : 2 * max 1 (b / η) < p / 2 - b) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ {τ t : ℝ}, τ ∈ Ioc (0 : ℝ) ε → 0 < t →
      c * t ^ 2 ≤ C * τ ^ (p / 2 - b) →
      (τ = 2 * t ∨ c * t ^ 2 * (4 * t) ^ (-(2 + η)) ≤ A * τ ^ (-b)) → False := by
  let r := max 1 (b / η)
  let q := p / 2 - b - 2 * r
  let D := (c / (A * 4 ^ (2 + η))) ^ η⁻¹
  let B := min (1 / 2) D
  have hq : 0 < q := sub_pos.mpr hp
  have hD : 0 < D := by unfold D; positivity
  have hB : 0 < B := lt_min (by norm_num) hD
  let R := (c * B ^ 2 / C) ^ q⁻¹
  have hR : 0 < R := by unfold R; positivity
  refine ⟨min 1 (R / 2),⟨lt_min zero_lt_one (half_pos hR),min_le_left _ _⟩,?_⟩
  intro τ t hτ ht hu h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hτ.2
  have htau := hτ.1
  have hl : B * τ ^ r ≤ t := by
    rcases h with he | he
    · have hpow : τ ^ r ≤ τ := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge htau h₁ (le_max_left 1 (b / η))
      refine (mul_le_mul (min_le_left _ _) hpow (by positivity) (by norm_num)).trans_eq ?_
      rw [he]
      ring
    have hpow : τ ^ r ≤ τ ^ (b / η) :=
      Real.rpow_le_rpow_of_exponent_ge' htau.le h₁ (div_pos hb hη).le (le_max_right _ _)
    exact (mul_le_mul (min_le_right _ _) hpow (by positivity) hD.le).trans
      (tube_wall_exclude_lower hc hA hη htau ht he)
  have he : τ ^ q < c * B ^ 2 / C :=
    (Real.lt_rpow_inv_iff_of_pos htau.le (by positivity) hq).mp (h₂.trans_lt (half_lt_self hR))
  have hs : C * τ ^ (p / 2 - b) < c * (B * τ ^ r) ^ 2 := by
    rw [show p / 2 - b = q + r * 2 by unfold q; ring,Real.rpow_add htau,
      Real.rpow_mul htau.le r,Real.rpow_two,mul_pow,← mul_assoc,← mul_assoc]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀' hC).mp he) (by positivity)
  exact hs.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) hc.le).trans hu)

end RemovableSingularityLean.OneSidedCurvature
