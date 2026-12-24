/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandExponent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accumulated gradient error

§6. Add the remaining radial exponent with coefficient C + 1
to the budget. The term from the loss of exponent then cancels at each
step, leaving only the geometric factor and the uniform error.
-/

public section

namespace RemovableSingularityLean.Weights

open Real

@[expose] noncomputable def bandBudget (α c C ε ρ : ℝ) : ℕ → ℝ
  | 0 => ε
  | i + 1 => (1 + 2 * c) * bandBudget α c C ε ρ i + (C + 1) * c * bandExponent α c i + c * ρ

variable {α c C ε ρ : ℝ} (ha : 0 < α) (hc : 0 ≤ c) (hu : c < 1)
  (hC : 0 ≤ C) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)

include ha hc hu hC hε hρ

theorem band_budget_nonneg (i : ℕ) : 0 ≤ bandBudget α c C ε ρ i := by
  induction i with
  | zero => exact hε
  | succ i ih =>
    have h : 0 < bandExponent α c i := mul_pos ha (pow_pos (sub_pos.mpr hu) _)
    rw [bandBudget]
    positivity

theorem band_budget_bound {i N : ℕ} (hi : i ≤ N) :
    bandBudget α c C ε ρ i ≤ exp (2 * N * c) * (ε + (C + 1) * α + N * c * ρ) := by
  let H := fun j => bandBudget α c C ε ρ j + (C + 1) * bandExponent α c j
  have hp (j : ℕ) : 0 ≤ (C + 1) * bandExponent α c j :=
    mul_nonneg (by positivity) (mul_pos ha (pow_pos (sub_pos.mpr hu) _)).le
  have hstep (j : ℕ) : H (j + 1) ≤ exp (2 * c) * H j + c * ρ := by
    have he : 1 + 2 * c ≤ exp (2 * c) := by rw [add_comm]; exact add_one_le_exp _
    have h1 : 1 ≤ exp (2 * c) := one_le_exp_iff.mpr (by positivity)
    calc
      H (j + 1) = (1 + 2 * c) * bandBudget α c C ε ρ j +
          (C + 1) * bandExponent α c j + c * ρ := by
        unfold H
        rw [bandBudget,band_exponent_step]
        ring
      _ ≤ exp (2 * c) * H j + c * ρ := by
        unfold H
        rw [mul_add]
        exact add_le_add_left (add_le_add
          (mul_le_mul_of_nonneg_right he (band_budget_nonneg ha hc hu hC hε hρ j))
          (le_mul_of_one_le_left (hp j) h1)) _
  have hsum (j : ℕ) : H j ≤ exp (2 * j * c) * (ε + (C + 1) * α + j * c * ρ) := by
    induction j with
    | zero => simp [H,bandBudget,bandExponent]
    | succ j ih =>
      have he : 1 ≤ exp (2 * (↑j + 1) * c) := one_le_exp_iff.mpr (by positivity)
      refine (hstep j).trans ?_
      rw [Nat.cast_succ,show ε + (C + 1) * α + (↑j + 1) * c * ρ =
        (ε + (C + 1) * α + ↑j * c * ρ) + c * ρ by ring,mul_add (exp (2 * (↑j + 1) * c))]
      refine add_le_add ?_ (le_mul_of_one_le_left (mul_nonneg hc hρ) he)
      rw [show 2 * (↑j + 1) * c = 2 * c + 2 * ↑j * c by ring,exp_add,
        mul_assoc (exp (2 * c)) (exp (2 * ↑j * c))]
      exact mul_le_mul_of_nonneg_left ih (exp_pos _).le
  have hi' : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
  refine (le_add_of_nonneg_right (hp i)).trans ((hsum i).trans ?_)
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi' zero_le_two) hc))
    (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi' hc) hρ) _)
    (by positivity) (exp_pos _).le

end RemovableSingularityLean.Weights
