/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Symmetry of the projected shape difference

§4. The ambient shape is the Hessian on two projected
arguments divided by the gradient length. This gives symmetry also
for the difference projected to the surface plane.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry FiniteGenus RemovalCriteria Metric
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ

theorem tube_proj_inner (n v w : E3) : ⟪svProj n v,w⟫ = ⟪v,svProj n w⟫ := by
  change ⟪v - ⟪n,v⟫ • n,w⟫ = ⟪v,w - ⟪n,w⟫ • n⟫
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm n v,mul_comm]

theorem tube_proj_tangent {n : E3} (hn : ‖n‖ = 1) (v : E3) : ⟪n,svProj n v⟫ = 0 := by
  rw [← tube_proj_inner]
  change ⟪n - ⟪n,n⟫ • n,v⟫ = 0
  rw [real_inner_self_eq_norm_sq,hn,one_pow,one_smul,sub_self,inner_zero_left]

theorem tube_shape_symmetric {h : E3 → ℝ} {x : E3} (hc : ContDiffAt ℝ 2 h x)
    (hp : gradient h x ≠ 0) :
    let N := leafNormal h
    let A := (D N x).comp (svProj (N x))
    ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫ := by
  intro N A v w
  have he (v w : E3) : ‖gradient h x‖ * ⟪A v,w⟫ =
      D (D h) x (svProj (N x) v) (svProj (N x) w) := by
    rw [← real_inner_smul_left]
    change ⟪‖gradient h x‖ • D (leafNormal h) x _,w⟫ = _
    rw [(tube_shape_formula hc hp).2.2, tube_proj_inner, jo_grad_inner hc]
    rfl
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hp)
  rw [real_inner_comm (A w) v,he,he]
  exact hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) _ _

theorem tube_project_symmetric {n : E3} {A R : E3 →L[ℝ] E3}
    (hn : ‖n‖ = 1) (hA : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫)
    (hR : ∀ v w, ⟪R v,w⟫ = ⟪v,R w⟫) :
    let B := ((svProj n).comp (A - R)).comp (svProj n)
    B n = 0 ∧ (∀ t, ⟪n,B t⟫ = 0) ∧ ∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫ := by
  intro B
  refine ⟨?_,fun t => tube_proj_tangent hn _,?_⟩
  · have he : svProj n n = 0 := by
      change n - ⟪n,n⟫ • n = 0
      rw [real_inner_self_eq_norm_sq,hn,one_pow,one_smul,sub_self]
    simp [B,he]
  intro v w
  simp only [B,ContinuousLinearMap.comp_apply,sub_apply]
  rw [tube_proj_inner,← tube_proj_inner n v,inner_sub_left,inner_sub_right,hA,hR]

end RemovableSingularityLean.OneSidedCurvature
