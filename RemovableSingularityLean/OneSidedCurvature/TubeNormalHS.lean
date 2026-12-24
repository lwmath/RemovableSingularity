/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Tactic.Linarith

/-!
# Projection on the domain of the shape operator

§6. Right composition with the tangent
projection removes the squared norm of the normal column from
the squared Hilbert–Schmidt norm.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry
open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem tube_normal_hs (A : E3 →L[ℝ] E3) {n : E3} (hn : ‖n‖ = 1) :
    (∑ j : Fin 3, ‖A (svProj n (b₃ j))‖ ^ 2) ≤ ∑ j : Fin 3, ‖A (b₃ j)‖ ^ 2 := by
  have hcross : ∑ j : Fin 3, ⟪A (b₃ j),⟪n,b₃ j⟫ • A n⟫ = ‖A n‖ ^ 2 := by
    simp_rw [real_inner_smul_right,← real_inner_comm n,← real_inner_smul_left,
      ← sum_inner,← map_smul,← map_sum,(b₃).sum_repr',real_inner_self_eq_norm_sq]
  have hsq : ∑ j : Fin 3, ‖⟪n,b₃ j⟫ • A n‖ ^ 2 = ‖A n‖ ^ 2 := by
    simp_rw [norm_smul,mul_pow]
    rw [← Finset.sum_mul,(b₃).sum_sq_norm_inner_left,hn,one_pow,one_mul]
  change (∑ j : Fin 3, ‖A (b₃ j - ⟪n,b₃ j⟫ • n)‖ ^ 2) ≤ _
  simp_rw [map_sub,map_smul,norm_sub_sq_real]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hcross,hsq]
  linarith only [sq_nonneg ‖A n‖]

end RemovableSingularityLean.OneSidedCurvature
