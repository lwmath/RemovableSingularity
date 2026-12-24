/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogBJet
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First jet of the regularized squared tilt

§4. Only the tangential derivative of the height is
small. Project before bounding the derivative of the height square.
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

theorem tube_log_sjet {x : E3} {g H : E3 → ℝ} {v : E3 → E3} {A : E3 → E3 →L[ℝ] E3}
    {K : ℝ} (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (hv : DifferentiableAt ℝ v x) (hA : DifferentiableAt ℝ A x)
    (hsym : ∀ a b, ⟪A x a,b⟫ = ⟪a,A x b⟫) (hK : ‖D A x‖ ≤ K)
    (hh : DifferentiableAt ℝ H x) (hp : 0 ≤ H x)
    (hH : ‖gapBaseGradient S H x‖ ≤ 2 * ‖v x‖) :
    let s := fun y => ⟪A y (v y),v y⟫ + H y ^ 2
    let G := (svProj (leafNormal g x)).comp (ContinuousLinearMap.adjoint (D v x))
    ‖gapBaseGradient S s x - (2 : ℝ) • G (A x (v x))‖ ≤ (K + 2) * (‖v x‖ + H x) ^ 2 := by
  intro s G
  let q := fun y => ⟪A y (v y),v y⟫
  have hq : DifferentiableAt ℝ q x := (hA.clm_apply hv).inner ℝ hv
  have hd : DifferentiableAt ℝ s x := hq.add (hh.pow 2)
  have he : gradient s x = gradient q x + (2 * H x) • gradient H x := by
    have h : s = q + H * H := by ext y; simp [s,q,sq]
    rw [h,gradient,gradient,gradient,fderiv_add hq (hh.mul hh),fderiv_mul hh hh,
      map_add,map_add,map_smul,mul_smul,two_smul]
  have he' : gapBaseGradient S s x =
      gapBaseGradient S q x + (2 * H x) • gapBaseGradient S H x := by
    rw [higher_gradient_local hs hx hg hd,higher_gradient_local hs hx hg hq,
      higher_gradient_local hs hx hg hh,he]
    exact (svProj (leafNormal g x)).map_add _ _ |>.trans
      (congrArg (_ + ·) ((svProj (leafNormal g x)).map_smul (2 * H x) _))
  rw [he',add_sub_right_comm]
  have hk := (norm_nonneg _).trans hK
  have h₁ := tube_log_square_jet hs hx hg hv hA hsym hK
  have h₂ : ‖(2 * H x) • gapBaseGradient S H x‖ ≤ 2 * H x * (2 * ‖v x‖) := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hH (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ : K * ‖v x‖ ^ 2 ≤ K * (‖v x‖ + H x) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right hp) _) hk
  linarith only [h₃,sq_nonneg ‖v x‖,sq_nonneg (H x)]

end RemovableSingularityLean.OneSidedCurvature
