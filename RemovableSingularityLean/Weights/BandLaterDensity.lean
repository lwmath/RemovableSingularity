/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandIterate
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Freezing all later factors on one vertical fiber

§6. Keep the actual normalizers in the fiber measure.
The exact exponential identity also applies on the face strip,
where only a one-sided estimate is available for the current count.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Finset

variable {S : Set E3} {α ε M J c : ℝ} {k : ℝ → ℝ} {δ : ℕ → ℝ} {i j : ℕ}

private theorem band_later_product (hij : i ≤ j) (x : E3) :
    let U := bandIterate S α ε M δ k J c
    let Φ := fun l => countPhi S (U l) k (bandExponent α c l) (δ (l+1)*M) J
    let Z := fun l => countNormalizer (countCore S M δ (l+1)) (U l) (Φ l) c
    U j x = U i x * (∏ l ∈ Ico i j, Z l) * exp (c * ∑ l ∈ Ico i j, Φ l x) := by
  intro U Φ Z
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hstep : U (j+1) x = Z j * (U j x * exp (c * Φ j x)) := by
      unfold U
      rw [bandIterate]
      rfl
    rw [hstep,prod_Ico_succ_top hj,sum_Ico_succ_top hj,mul_add,exp_add,ih]
    ring

theorem band_later_density (hij : i < j) (x y : E3) (v : ℝ) :
    let U := bandIterate S α ε M δ k J c
    let Φ := fun l => countPhi S (U l) k (bandExponent α c l) (δ (l+1)*M) J
    let Z := fun l => countNormalizer (countCore S M δ (l+1)) (U l) (Φ l) c
    let T := fun z => ∑ l ∈ Ico (i+1) j, Φ l z
    U i x * exp (c*v) * ((∏ l ∈ Ico i j, Z l) * exp (c*T y)) =
      U j x * exp (c*(v-Φ i x) + c*(T y - T x)) := by
  intro U Φ Z T
  have H : U j x = U i x * (∏ l ∈ Ico i j, Z l) * exp (c * ∑ l ∈ Ico i j, Φ l x) :=
    band_later_product hij.le x
  rw [sum_eq_sum_Ico_succ_bot hij] at H
  rw [H,mul_assoc (U i x * _),← exp_add]
  rw [show c*(Φ i x + T x) + (c*(v-Φ i x) + c*(T y - T x)) = c*v + c*T y by ring,
    exp_add]
  ring

end RemovableSingularityLean.Weights
