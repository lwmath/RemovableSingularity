/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapePair
import RemovableSingularityLean.OneSidedCurvature.TubeNormalHSDiff
import Mathlib.Tactic.Linarith

/-!
# Two-sided comparison of the norms of the second fundamental forms

§2 and §6. An operator bound after choosing the signs gives
a Hilbert–Schmidt comparison in both directions. Each shape operator
is extended by zero in its own normal direction.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open RemovalCriteria Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem tube_shape_distance {T : Set E3} {c y : E3} {δ : ℝ} (hδ : 0 ≤ δ) :
    let B := fun z => gapTangentialShape T (gapBaseNormal T z) z
    ∀ S U : E3 →L[ℝ] E3, (S = B c ∨ S = -B c) → (U = B y ∨ U = -B y) →
    ‖U - S‖ ≤ δ →
    (‖B y - B c‖ ≤ δ ∨ ‖B y + B c‖ ≤ δ) ∧
      |gapBaseCurvature T y - gapBaseCurvature T c| ≤ 2 * δ := by
  intro B S U hS hU h
  constructor
  · rcases hS with rfl | rfl <;> rcases hU with rfl | rfl
    · exact Or.inl h
    · right
      rwa [← neg_add',norm_neg] at h
    · right
      rwa [sub_neg_eq_add] at h
    · left
      rwa [neg_sub_neg,norm_sub_rev] at h
  let L := fun V : E3 →L[ℝ] E3 => Real.sqrt (∑ j : Fin 3, ‖V (b₃ j)‖ ^ 2)
  have heq {V : E3 →L[ℝ] E3} {z : E3} (hv : V = B z ∨ V = -B z) :
      gapBaseCurvature T z = L V := by
    change L (B z) = L V
    rcases hv with rfl | rfl
    · rfl
    · simp only [L,neg_apply,norm_neg]
  have hle (A F : E3 →L[ℝ] E3) (ha : ‖A - F‖ ≤ δ) : L A ≤ L F + 2 * δ := by
    apply tube_normal_hs_diff hδ
    intro j
    have H := (A - F).le_of_opNorm_le ha (b₃ j)
    rw [sub_apply,(b₃).orthonormal.1 j,mul_one] at H
    exact H
  rw [heq hU,heq hS,abs_le]
  constructor <;> linarith only [hle U S h,hle S U (by rwa [norm_sub_rev])]

end RemovableSingularityLean.OneSidedCurvature
