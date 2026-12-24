/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The flux of the logarithmic component tests

§4. Replacing the radial derivative by the derivative
of the full logarithmic weight costs a uniformly bounded field.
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

theorem tube_log_flux {K s u : ℝ} {Y T : E3} {b : Fin 3 → ℝ}
    {P : E3 →L[ℝ] E3 →L[ℝ] ℝ} {R : Fin 3 → E3 →L[ℝ] ℝ}
    (hK : 0 < K) (hs : 0 < s) (hu : 0 ≤ u) (hku : u ^ 2 ≤ K * s)
    (hp : ‖P‖ ≤ K) (ht : ‖T - (2 : ℝ) • Y‖ ≤ K * u ^ 2)
    (hb : ∀ i, |b i| ≤ K * u) (hr : ∀ i, ‖R i‖ ≤ K * u) (V : E3) :
    let a := (2 * s)⁻¹ • T
    |P (s⁻¹ • Y) V - (∑ i, b i / s * R i V) - P a V| ≤ 4 * K ^ 3 * ‖V‖ := by
  intro a
  have he : ‖a - s⁻¹ • Y‖ ≤ K ^ 2 := by
    have hh : a - s⁻¹ • Y = (2 * s)⁻¹ • (T - (2 : ℝ) • Y) := by
      unfold a
      rw [smul_sub,smul_smul,show (2 * s)⁻¹ * 2 = s⁻¹ by field_simp]
    rw [hh,norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    linarith only [ht,mul_le_mul_of_nonneg_left hku hK.le,show 0 ≤ K ^ 2 * s by positivity]
  have h₁ : |P (s⁻¹ • Y) V - P a V| ≤ K ^ 3 * ‖V‖ := by
    rw [abs_sub_comm,← sub_apply,← map_sub,← Real.norm_eq_abs]
    have hh := (P.le_of_opNorm_le hp _).trans (mul_le_mul_of_nonneg_left he hK.le)
    exact ((P _).le_of_opNorm_le hh V).trans_eq (by ring)
  have h₂ (i : Fin 3) : |b i / s * R i V| ≤ K ^ 3 * ‖V‖ := by
    rw [abs_mul,abs_div,abs_of_pos hs,← Real.norm_eq_abs (R i V)]
    refine (mul_le_mul (div_le_div_of_nonneg_right (hb i) hs.le) ((R i).le_of_opNorm_le (hr i) _)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_right hku (by positivity : 0 ≤ K ^ 2 * ‖V‖)]
  have h₃ : |∑ i, b i / s * R i V| ≤ 3 * (K ^ 3 * ‖V‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₂ i)
  rw [sub_right_comm]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))

end RemovableSingularityLean.OneSidedCurvature
