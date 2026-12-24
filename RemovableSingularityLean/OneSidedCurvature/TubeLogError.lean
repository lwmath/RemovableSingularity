/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One component of the logarithmic Jacobi test

§4. Separate the principal contraction from the derivative
of the metric, the corrected source, the potential and the flux.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_log_error {K s u d b v q g : ℝ} {P : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    {X W V : E3} {R : E3 →L[ℝ] ℝ}
    (hK : 0 < K) (hs : 0 < s) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (hku : u ^ 2 ≤ K * s) (hp : ‖P‖ ≤ K)
    (hx : ‖X‖ ≤ K * (d + u)) (hw : ‖W‖ ≤ K * (d + u) / s)
    (he : ‖W - V‖ ≤ K * u / s)
    (hb : |b| ≤ K * u) (hv : |v| ≤ u) (hr : ‖R‖ ≤ K * u)
    (hg : |g| ≤ K * (d + u)) (hq : |q| ≤ K * (1 + d ^ 2)) :
    P X V - ((K ^ 3 + 2 * K ^ 2) * (d + u) * u / s + K ^ 3 * (1 + d ^ 2)) ≤
      P X W - q * v * (b / s) - R W + g * (b / s) := by
  have h₁ : |P X (W - V)| ≤ K * (K * (d + u)) * (K * u / s) := by
    rw [← Real.norm_eq_abs]
    have h := (P.le_of_opNorm_le hp _).trans (mul_le_mul_of_nonneg_left hx hK.le)
    exact ((P X).le_of_opNorm_le h _).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h₂ : |R W| ≤ K * u * (K * (d + u) / s) := by
    rw [← Real.norm_eq_abs]
    exact (R.le_of_opNorm_le hr W).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have h₃ : |g * (b / s)| ≤ K * (d + u) * (K * u / s) := by
    rw [abs_mul,abs_div,abs_of_pos hs]
    exact mul_le_mul hg (div_le_div_of_nonneg_right hb hs.le) (by positivity) (by positivity)
  have h₄ : |q * v * (b / s)| ≤ K ^ 3 * (1 + d ^ 2) := by
    rw [abs_mul,abs_mul,abs_div,abs_of_pos hs]
    have he' : u * (K * u / s) ≤ K ^ 2 := by
      rw [← mul_div_assoc,div_le_iff₀ hs]
      linarith only [mul_le_mul_of_nonneg_left hku hK.le]
    refine (mul_le_mul (mul_le_mul hq hv (abs_nonneg _) (by positivity))
      (div_le_div_of_nonneg_right hb hs.le) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ K * (1 + d ^ 2))).trans_eq (by ring)
  rw [map_sub] at h₁
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  simp only [div_eq_mul_inv] at h₄
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₄).2]

end RemovableSingularityLean.OneSidedCurvature
