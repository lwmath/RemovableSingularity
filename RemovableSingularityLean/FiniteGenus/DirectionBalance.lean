/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error terms in the comparison of stationary graphs

At a positive contact of size m the variation of the principal matrix
is multiplied by a small Hessian, and that of the right side by a small
scale. The resulting errors cannot balance the strict elliptic trace.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Hess" => (Plane →L[ℝ] Plane →L[ℝ] ℝ)

theorem direction_balance {A B : Fin 2 → Fin 2 → ℝ} {D E : Hess} {l C m δ h : ℝ}
    (hl : 0 < l) (hC : 0 < C) (hm : 0 < m) (hδ : δ * C ≤ l / 2)
    (hs : |h| ≤ δ) (hE : ‖E‖ ≤ δ)
    (hAB : ∀ j k, |A j k - B j k| ≤ C * m)
    (he : |(∑ j, ∑ k, A j k * D (e j) (e k)) - ∑ j, ∑ k, B j k * E (e j) (e k)| ≤
      |h| * (C * m))
    (ht : (∑ j, ∑ k, A j k * (D - E) (e j) (e k)) ≤ -(4 * m * l)) :
    False := by
  have hc : δ * (C * m) ≤ l / 2 * m := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ hm.le
  have he' := (abs_le.mp he).1
  have hf := (mul_le_mul_of_nonneg_right hs (mul_pos hC hm).le).trans hc
  have herr (j k) : (A j k - B j k) * E (e j) (e k) ≤ l / 2 * m := by
    have h : |E (e j) (e k)| ≤ δ := by
      rw [← Real.norm_eq_abs]
      simpa using (E (e j)).le_of_opNorm_le (E.le_of_opNorm_le hE (e j)) (e k)
    apply (le_abs_self _).trans
    rw [abs_mul, mul_comm]
    exact (mul_le_mul h (hAB j k) (abs_nonneg _) ((abs_nonneg _).trans h)).trans hc
  simp only [Fin.sum_univ_two, sub_apply] at he' ht
  linarith only [ht, he', hf, herr 0 0, herr 0 1, herr 1 0, herr 1 1, mul_pos hm hl]

end RemovableSingularityLean.FiniteGenus
