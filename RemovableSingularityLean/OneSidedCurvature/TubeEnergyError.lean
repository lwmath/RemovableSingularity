/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeEnergyCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the three affine errors

§4. Apply the corrected flux and source estimates to
ζ² vᵢ. Keep the one term linear in the shape difference separate
until the comparison with the angular energy.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_energy_error {C L f h d v : ℝ} {X : E3} {R : E3 →L[ℝ] ℝ} {g : ℝ}
    (hC : 0 < C) (hL : 0 ≤ L) (hf : 0 ≤ f) (hd : 0 ≤ d)
    (hv : |v| ≤ f) (hx : ‖X‖ ≤ d + 6 * L * f)
    (hr : ‖R‖ ≤ C * (f + |h|)) (hg : |g| ≤ C * (d + f + |h|))
    (z : ℝ) (G : E3) :
    R (z ^ 2 • X + (2 * z * v) • G) - g * (z ^ 2 * v) ≤
      C * (f + |h|) * (2 * z ^ 2 * d + (6 * L + 2) * (z ^ 2 + ‖G‖ ^ 2) * (f + |h|)) := by
  let T := z ^ 2 • X + (2 * z * v) • G
  have ha : ‖T‖ ≤ z ^ 2 * (d + 6 * L * f) + (z ^ 2 + ‖G‖ ^ 2) * f := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg z)]
      gcongr
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [mul_right_comm _ |v|]
    have h' : 2 * |z| * ‖G‖ ≤ z ^ 2 + ‖G‖ ^ 2 := by
      nlinarith only [sq_nonneg (|z| - ‖G‖),sq_abs z]
    exact mul_le_mul h' hv (abs_nonneg _) (by positivity)
  have h₁ : |R T| ≤ C * (f + |h|) * (z ^ 2 * (d + 6*L*f) + (z ^ 2 + ‖G‖ ^ 2) * f) := by
    rw [← Real.norm_eq_abs]
    exact (R.le_of_opNorm_le hr T).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  have h₂ : |g * (z ^ 2 * v)| ≤ C * (d + f + |h|) * (z ^ 2 * f) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg z)]
    gcongr
  refine (le_abs_self _).trans ((abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_))
  let m := f + |h|
  have hm : f ≤ m := le_add_of_nonneg_right (abs_nonneg _)
  have h₃ : 0 ≤ m := hf.trans hm
  calc
    _ ≤ C * m * (z ^ 2 * (d + 6*L*m) + (z ^ 2 + ‖G‖ ^ 2) * m) +
        C * (d + f + |h|) * (z ^ 2 * m) := by
      gcongr
    _ = C * m * (2 * z ^ 2 * d + (6 * L + 2) * (z ^ 2 + ‖G‖ ^ 2) * m) -
        C * m ^ 2 * (6 * L + 1) * ‖G‖ ^ 2 := by unfold m; ring
    _ ≤ _ := sub_le_self _ (by positivity)

end RemovableSingularityLean.OneSidedCurvature
