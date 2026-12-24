/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Codazzi cancellation for the centered tensor

§4. In an orthonormal frame take components of the
covariant derivatives of the three factors of BAB. The derivative
of the shape form itself cancels, regardless of its size.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Matrix

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ

variable {B A : Mat} {M V : ℝ}

@[expose] noncomputable def higherTensorDeriv (B A dB dA : Mat) (dh : ℝ) : Mat :=
  dB * A * B + B * dA * B + B * A * dB + (dh / 2) • (1 : Mat)

private theorem higher_triple_bound {a b c : ℝ} {P Q R : Mat}
    (hP : ∀ i j, |P i j| ≤ a) (hQ : ∀ i j, |Q i j| ≤ b)
    (hR : ∀ i j, |R i j| ≤ c) (i j : Fin 2) :
    |(P * Q * R) i j| ≤ 4 * a * b * c := by
  have he (k m : Fin 2) : |P i k * Q k m * R m j| ≤ a * b * c := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hP i k) (hQ k m) (abs_nonneg _) ((abs_nonneg _).trans (hP i k)))
      (hR m j) (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans (hP i k)) ((abs_nonneg _).trans (hQ k m)))
  simp only [Matrix.mul_apply, Fin.sum_univ_two, add_mul]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (he 0 0) (he 1 0)))
    ((abs_add_le _ _).trans (add_le_add (he 0 1) (he 1 1)))).trans_eq (by ring))

private theorem higher_remainder {dA dB : Mat} {dh : ℝ}
    (hm : 0 ≤ M) (hv : 1 ≤ V) (hb : ∀ i j, |B i j| ≤ M)
    (ha : ∀ i j, |A i j| ≤ M * V)
    (hd : ∀ i j, |dB i j| ≤ M * V) (hh : |dh| ≤ M * V) (i j : Fin 2) :
    |higherTensorDeriv B A dB dA dh i j - (B * dA * B) i j| ≤
      (8 * M^3 + M) * V^2 := by
  have hh' : |((dh / 2) • (1 : Mat)) i j| ≤ M * V^2 := by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hv' := mul_le_mul_of_nonneg_left (show V ≤ V^2 by nlinarith only [hv]) hm
    split <;> simp only [mul_one, mul_zero, abs_zero, abs_div, abs_of_pos (zero_lt_two : (0:ℝ) < 2)] <;>
      linarith only [hh, hv', abs_nonneg dh]
  simp only [higherTensorDeriv, Matrix.add_apply]
  rw [show ∀ x y z w : ℝ, x + y + z + w - y = x + z + w from fun _ _ _ _ => by ring]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (higher_triple_bound hd ha hb i j)
      (higher_triple_bound hb ha hd i j))) hh').trans_eq (by ring))

private theorem higher_codazzi_swap (dA : Fin 2 → Mat)
    (hc : ∀ i j k, dA i j k = dA j i k) (i j k : Fin 2) :
    (B *ᵥ fun m => (B * dA m * B) j k) i =
      (B *ᵥ fun m => (B * dA m * B) i k) j := by
  simp only [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hc 0 1]
  ring

private theorem higher_contracted_error (hm : 0 ≤ M) (hv : 1 ≤ V)
    (hb : ∀ i j, |B i j| ≤ M) (ha : ∀ i j, |A i j| ≤ M * V)
    (dA dB : Fin 2 → Mat) (dh : Vec)
    (hd : ∀ i j k, |dB i j k| ≤ M * V) (hh : ∀ i, |dh i| ≤ M * V) (i j k : Fin 2) :
    |(B *ᵥ fun m => higherTensorDeriv B A (dB m) (dA m) (dh m) j k) i -
      (B *ᵥ fun m => (B * dA m * B) j k) i| ≤ 2 * M * (8 * M^3 + M) * V^2 := by
  rw [← Pi.sub_apply, ← mulVec_sub]
  have he (m : Fin 2) := mul_le_mul (hb i m)
    (higher_remainder (dA := dA m) hm hv hb ha (hd m) (hh m) j k) (abs_nonneg _) hm
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (he 0) (he 1)).trans_eq (by ring)

/-- Components X,Y refer to covariant derivatives of a,b. The three
tensor bounds use one common constant, independent of the derivatives
of the shape operator. -/
theorem higher_codazzi_error {P : Mat} (hm : 0 ≤ M) (hv : 1 ≤ V)
    (hb : ∀ i j, |higherRoot P i j| ≤ M) (ha : ∀ i j, |A i j| ≤ M * V)
    (dA dB : Fin 2 → Mat) (dh X Y : Vec)
    (hd : ∀ i j k, |dB i j k| ≤ M * V) (hh : ∀ i, |dh i| ≤ M * V)
    (hc : ∀ i j k, dA i j k = dA j i k)
    (ht : ∀ m, higherTensorDeriv (higherRoot P) A (dB m) (dA m) (dh m) =
      !![X m, Y m; Y m, -X m]) :
    higherSq (higherDefect P X Y) ≤ 2 * (4 * M * (8 * M^3 + M))^2 * V^4 := by
  let R := higherRoot P
  have he (k : Fin 2) :
      |(R *ᵥ fun m => (!![X m, Y m; Y m, -X m] : Mat) 0 k) 1 -
        (R *ᵥ fun m => (!![X m, Y m; Y m, -X m] : Mat) 1 k) 0| ≤
          4 * M * (8 * M^3 + M) * V^2 := by
    have h₁ := higher_contracted_error hm hv hb ha dA dB dh hd hh 1 0 k
    have h₂ := higher_contracted_error hm hv hb ha dA dB dh hd hh 0 1 k
    simp only [ht] at h₁ h₂
    rw [higher_codazzi_swap dA hc 1 0 k] at h₁
    exact (abs_sub_le _ _ _).trans ((add_le_add h₁
      ((abs_sub_comm _ _).le.trans h₂)).trans_eq (by ring))
  have h₁ : |higherDefect P X Y 1| ≤ 4 * M * (8 * M^3 + M) * V^2 := by
    simpa [higherDefect, R, mulVec, vecMul, dotProduct, Fin.sum_univ_two] using he 0
  have h₀ : |higherDefect P X Y 0| ≤ 4 * M * (8 * M^3 + M) * V^2 := by
    simpa [higherDefect, R, mulVec, vecMul, dotProduct, Fin.sum_univ_two, mul_neg,
      sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using he 1
  unfold higherSq
  exact (add_le_add (sq_le_sq.mpr (h₀.trans (le_abs_self _)))
    (sq_le_sq.mpr (h₁.trans (le_abs_self _)))).trans_eq (by ring)

end RemovableSingularityLean.OneSidedCurvature
