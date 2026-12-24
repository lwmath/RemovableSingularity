/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection of the shape difference

§4. In both slots the full surface shape is unchanged.
Only the bounded reference shape contributes to the error.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry FiniteGenus RemovalCriteria Metric
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ

theorem tube_projection {A T : E3 →L[ℝ] E3} {n N : E3}
    (hn : ‖n‖ = 1) (ha : A n = 0) (ha' : ∀ v, ⟪n,A v⟫ = 0)
    (ht : T N = 0) (ht' : ∀ v, ⟪N,T v⟫ = 0) :
    let B := ((svProj n).comp (A - T)).comp (svProj n)
    ‖B - (A - T)‖ ≤ 2 * ‖T‖ * ‖n - N‖ := by
  intro B
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let w := svProj n v
  have he : T n = T (n - N) := by rw [map_sub,ht,sub_zero]
  have h₁ : ‖T v - T w‖ ≤ ‖T‖ * ‖n - N‖ * ‖v‖ := by
    change ‖T v - T (v - ⟪n,v⟫ • n)‖ ≤ _
    rw [map_sub, map_smul, sub_sub_cancel,he,norm_smul,Real.norm_eq_abs,mul_comm]
    have hb := abs_real_inner_le_norm n v
    rw [hn,one_mul] at hb
    exact mul_le_mul (T.le_opNorm _) hb (abs_nonneg _) (by positivity)
  have h₂ : ‖T w - svProj n (T w)‖ ≤ ‖T‖ * ‖n - N‖ * ‖v‖ := by
    change ‖T w - (T w - ⟪n,T w⟫ • n)‖ ≤ _
    have ho : ⟪n,T w⟫ = ⟪n-N,T w⟫ := by rw [inner_sub_left,ht',sub_zero]
    rw [sub_sub_cancel,norm_smul,hn,mul_one,Real.norm_eq_abs,ho]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm ‖T‖,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (tube_proj_le hn v) (norm_nonneg _))) (norm_nonneg _)
  have hA : svProj n (A w) = A v := by
    change A w - ⟪n,A w⟫ • n = _
    rw [ha',zero_smul,sub_zero]
    change A (v - ⟪n,v⟫ • n) = _
    rw [map_sub,map_smul,ha,smul_zero,sub_zero]
  change ‖svProj n (A w - T w) - (A v - T v)‖ ≤ _
  rw [map_sub,hA,show A v - svProj n (T w) - (A v - T v) =
    (T v - T w) + (T w - svProj n (T w)) by abel]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end RemovableSingularityLean.OneSidedCurvature
