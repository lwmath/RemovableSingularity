/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOJoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounds on the ambient coefficients of the Jacobi operator

§2. These bounds use just the prescribed norms at the
given unit normal. No compactness constant depending on F enters.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}
variable {L : ℝ}

private theorem jo_prod_left (v : E3) : ‖(v, (0 : E3))‖ = ‖v‖ := by
  simp [Prod.norm_def]

private theorem jo_prod_right (v : E3) : ‖((0 : E3), v)‖ = ‖v‖ := by
  simp [Prod.norm_def]

theorem joP_bound (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (h₂ : ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L) (v w : E3) :
    |joP F (x, n) v w| ≤ L * ‖v‖ * ‖w‖ := by
  have h := chart_vertical_hessian (hg.of_le (by decide)) v w
  have h' := (D (D (Function.uncurry F)) (x, n) (0, v)).le_of_opNorm_le
    ((D (D (Function.uncurry F)) (x, n)).le_of_opNorm_le h₂ (0, v)) (0, w)
  rwa [Real.norm_eq_abs, jo_prod_right, jo_prod_right, ← h] at h'

theorem joH_bound (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (h₂ : ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L) : |joH F (x, n)| ≤ 3 * L := by
  rw [joH_joint (hg.of_le (by decide))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, L := by
      refine Finset.sum_le_sum fun i _ => ?_
      let J := D (D (Function.uncurry F)) (x, n)
      have h := (J (b₃ i, 0)).le_of_opNorm_le (J.le_of_opNorm_le h₂ (b₃ i, 0)) (0, b₃ i)
      rwa [Real.norm_eq_abs, jo_prod_left, jo_prod_right, (b₃).orthonormal.1 i,
        mul_one, mul_one] at h
    _ = _ := by simp

private theorem jo_third_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V → ℝ} {z : V} (h : ‖iteratedFDeriv ℝ 3 G z‖ ≤ L) (a b c : V) :
    |D (D (D G)) z a b c| ≤ L * ‖a‖ * ‖b‖ * ‖c‖ := by
  have ha := (iteratedFDeriv ℝ 3 G z).le_opNorm ![a, b, c]
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply, Real.norm_eq_abs,
    Fin.prod_univ_three] at ha
  change |D (D (D G)) z a b c| ≤ ‖iteratedFDeriv ℝ 3 G z‖ * (‖a‖ * ‖b‖ * ‖c‖) at ha
  refine ha.trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)

theorem joP_deriv_bound (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (h₃ : ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) (d : E3 × E3) (v w : E3) :
    |D (joP F) (x, n) d v w| ≤ L * ‖d‖ * ‖v‖ * ‖w‖ := by
  rw [joP_deriv hg]
  simpa only [jo_prod_right] using jo_third_bound h₃ d (0, v) (0, w)

theorem joH_deriv_bound (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (h₃ : ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) (d : E3 × E3) :
    |D (joH F) (x, n) d| ≤ 3 * (L * ‖d‖) := by
  rw [joH_deriv hg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, L * ‖d‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [jo_prod_left, jo_prod_right, (b₃).orthonormal.1 i, mul_one] using
        jo_third_bound h₃ d (b₃ i, 0) (0, b₃ i)
    _ = _ := by simp

end RemovableSingularityLean.LocalGeometry
