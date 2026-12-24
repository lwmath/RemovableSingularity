/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite iteration of the wall estimate

§4. At each step the exponent increases by γ/2 until
it reaches the exponent of the error term. The factor (C + 1)^j
accounts for both terms at the j-th step.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set
open scoped ENNReal
local notation "E" => ENNReal.ofReal

theorem tube_wall_iterate {γ p b C : ℝ} (hg : 0 < γ) (hp : 0 < p) (hb : 0 < b)
    (hc : 0 < C) {k : ℕ} (hk : p < k * γ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {τ ρ : ℝ}, τ ∈ Ioc (0 : ℝ) 1 → 0 < ρ → ρ ^ 8 = τ →
      ∀ m : ℕ → ℝ≥0∞, m 0 ≤ E (τ ^ (-p)) * E (τ ^ (-b)) →
        (∀ j < k, m (j + 1) ≤ E (C * (ρ ^ 4) ^ γ) * m j +
          E ((ρ ^ 4) ^ (-p)) * E (τ ^ (-b))) →
        m k ≤ E (A * τ ^ (-(p / 2)) * τ ^ (-b)) := by
  refine ⟨(C + 1) ^ k,by positivity,?_⟩
  intro τ ρ hτ hρ he m h₀ hm
  have ht := hτ.1
  have hscale (z : ℝ) : (ρ ^ 4) ^ z = τ ^ (z / 2) := by
    rw [← he,show ρ ^ 8 = (ρ ^ 4) ^ 2 by ring,← Real.rpow_two,
      ← Real.rpow_mul (by positivity),show 2 * (z / 2) = z by ring]
  simp only [hscale,neg_div] at hm
  let U := fun j : ℕ => τ ^ (min (-(p / 2)) ((j : ℝ) * γ / 2 - p))
  have hpos (j) : 0 < U j := Real.rpow_pos_of_pos ht _
  have hstep (j : ℕ) : C * τ ^ (γ / 2) * ((C + 1) ^ j * U j) + τ ^ (-(p / 2)) ≤
      (C + 1) ^ (j + 1) * U (j + 1) := by
    have hu : τ ^ (γ / 2) * U j ≤ U (j + 1) := by
      unfold U
      rw [← Real.rpow_add ht]
      apply Real.rpow_le_rpow_of_exponent_ge ht hτ.2
      rw [add_min,Nat.cast_succ]
      exact min_le_min (le_add_of_nonneg_left (half_pos hg).le) (by linarith)
    have hv : τ ^ (-(p / 2)) ≤ U (j + 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht hτ.2 (min_le_left _ _)
    have hw : 1 ≤ (C + 1) ^ j := one_le_pow₀ (le_add_of_nonneg_left hc.le)
    calc
      _ = C * (C + 1) ^ j * (τ ^ (γ / 2) * U j) + 1 * τ ^ (-(p / 2)) := by ring
      _ ≤ C * (C + 1) ^ j * U (j + 1) + (C + 1) ^ j * U (j + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
          (mul_le_mul hw hv (by positivity) (by positivity))
      _ = _ := by ring
  have hbound (j : ℕ) (hj : j ≤ k) :
      m j ≤ E ((C + 1) ^ j * U j) * E (τ ^ (-b)) := by
    induction j with
    | zero =>
      have hz : U 0 = τ ^ (-p) := by
        simp only [U,Nat.cast_zero,zero_mul,zero_div,zero_sub,min_eq_right
          (by linarith only [hp] : -p ≤ -(p / 2))]
      rwa [hz,pow_zero,one_mul]
    | succ j ih =>
      have hu := hpos j
      have ih' := ih (Nat.le_of_succ_le hj)
      refine (hm j hj).trans ((add_le_add_left (mul_le_mul_right ih' _) _).trans ?_)
      rw [← mul_assoc,← add_mul,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hstep j)) _
  have hu : U k = τ ^ (-(p / 2)) := by
    unfold U
    rw [min_eq_left (by linarith only [hk])]
  have hweight := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht hτ.2 (neg_nonpos.mpr hb.le)
  rw [ENNReal.ofReal_mul' (zero_le_one.trans hweight),← hu]
  exact hbound k le_rfl

end RemovableSingularityLean.OneSidedCurvature
