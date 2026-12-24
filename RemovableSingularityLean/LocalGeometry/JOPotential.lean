/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOEstimates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First- and zeroth-order coefficient estimates

§2. The squared norm is the sum of the
squared lengths of the two shape columns. Absorb the horizontal
term with half of the ellipticity constant.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}
variable {e A : Fin 2 → E3} {l L : ℝ}

/-- The horizontal forcing at fixed normal grows at most linearly
in the lengths of the two shape columns. -/
theorem joR_bound (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (h₃ : ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L)
    (he : Orthonormal ℝ e) (A : Fin 2 → E3) (a : E3) :
    |joR F (x, n) e A a| ≤ L * ‖a‖ * ((∑ i, ‖A i‖) + 3) := by
  unfold joR
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, mul_add, mul_comm _ (3 : ℝ), Finset.mul_sum]
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_) ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    simpa [Prod.norm_def, he.1 i] using joP_deriv_bound hg h₃ (a, 0) (e i) (A i)
  · simpa [Prod.norm_def] using joH_deriv_bound hg h₃ (a, 0)

/-- Growth of the first-order coefficient in the expanded operator. -/
theorem jo_drift_bound (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (h₃ : ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) (hL : 0 ≤ L)
    (he : Orthonormal ℝ e) (A : Fin 2 → E3) (w : E3) :
    |∑ i, D (joP F) (x, n) (e i, A i) (e i) w| ≤
      L * (2 + ∑ i, ‖A i‖) * ‖w‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, L * (1 + ‖A i‖) * ‖w‖ := by
      refine Finset.sum_le_sum fun i _ => (joP_deriv_bound hg h₃ _ _ _).trans ?_
      rw [Prod.norm_def, he.1, mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (max_le (by simp) (by linarith)) hL) (norm_nonneg w)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]; simp

/-- Two-sided bounds for the potential, with explicit constants depending
only on the unit-normal derivative bounds and tangential ellipticity. -/
theorem joQ_bounds (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (h₂ : ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L)
    (h₃ : ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L)
    (hl : 0 < l) (hel : ∀ v, ⟪n, v⟫ = 0 → l * ‖v‖ ^ 2 ≤ joP F (x, n) v v)
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ha : ∀ i, ⟪n, A i⟫ = 0) :
    let S := ∑ i, ‖A i‖ ^ 2
    l / 2 * S - (L ^ 2 / l + 3 * L) ≤ joQ F (x, n) e A ∧
      joQ F (x, n) e A ≤ 4 * L * (1 + S) := by
  intro S
  have hL : 0 ≤ L := (norm_nonneg _).trans h₂
  have hR := joR_bound hg h₃ he A n
  rw [hn, mul_one] at hR
  have hlow (i : Fin 2) :
      l / 2 * ‖A i‖ ^ 2 - L ^ 2 / (2 * l) ≤ joP F (x,n) (A i) (A i) - L * ‖A i‖ := by
    have hh : L * ‖A i‖ ≤ l / 2 * ‖A i‖ ^ 2 + L ^ 2 / (2 * l) := by
      rw [add_comm _ (L ^ 2 / (2 * l)), ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (l * ‖A i‖ - L)]
    linarith only [hel (A i) (ha i), hh]
  have hupp (i : Fin 2) :
      joP F (x,n) (A i) (A i) + L * ‖A i‖ ≤ 2 * L * ‖A i‖ ^ 2 + L / 2 := by
    have h := le_trans (le_abs_self _) (joP_bound hg h₂ (A i) (A i))
    nlinarith only [h, mul_nonneg hL (sq_nonneg (‖A i‖ - 1)), mul_nonneg hL (sq_nonneg ‖A i‖)]
  have heq : L ^ 2 / l = 2 * (L ^ 2 / (2 * l)) := by field_simp
  have hs : 0 ≤ L * S := mul_nonneg hL (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold joQ
  simp only [S, Fin.sum_univ_two] at hR hs ⊢
  constructor
  · linarith only [hlow 0, hlow 1, (abs_le.mp hR).1, heq]
  · linarith only [hupp 0, hupp 1, (abs_le.mp hR).2, hs]

end RemovableSingularityLean.LocalGeometry
