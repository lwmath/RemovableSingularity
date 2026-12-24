/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAngularGradient
public import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First derivatives of the metric contractions

§4. Differentiating the reference metric contributes
one power of the tilt for the components and two for the square.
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

variable {x : E3} {g H : E3 → ℝ} {v : E3 → E3} {A : E3 → E3 →L[ℝ] E3}
    {K : ℝ} (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (hv : DifferentiableAt ℝ v x) (hA : DifferentiableAt ℝ A x)
    (hsym : ∀ a b, ⟪A x a,b⟫ = ⟪a,A x b⟫) (hK : ‖D A x‖ ≤ K)

private theorem tube_log_dual {u : E3} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, |⟪u,z⟫| ≤ C * ‖z‖) : ‖u‖ ≤ C := by
  rcases (norm_nonneg u).eq_or_lt with he|he
  · exact he.symm.trans_le hc
  apply le_of_mul_le_mul_right _ he
  have he' := h u
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg ‖u‖),sq] at he'
  exact he'

include hs hx hg hv hA hsym hK in
theorem tube_log_bjet (t : E3) (ht : ‖t‖ = 1) :
    let b := fun y => ⟪t,A y (v y)⟫
    let G := (svProj (leafNormal g x)).comp (ContinuousLinearMap.adjoint (D v x))
    ‖gapBaseGradient S b x - G (A x t)‖ ≤ K * ‖v x‖ := by
  intro b G
  let n := leafNormal g x
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have hk := (norm_nonneg _).trans hK
  have ht' : DifferentiableAt ℝ (fun _ : E3 => t) x := differentiableAt_const t
  have hb : DifferentiableAt ℝ b x := ht'.inner ℝ (hA.clm_apply hv)
  rw [higher_gradient_local hs hx hg hb]
  change ‖svProj n (gradient b x) - svProj n ((D v x).adjoint (A x t))‖ ≤ _
  rw [← map_sub]
  refine (tube_proj_le hn _).trans (tube_log_dual (by positivity) ?_)
  intro z
  have he : ⟪gradient b x - (D v x).adjoint (A x t),z⟫ = ⟪t,D A x z (v x)⟫ := by
    rw [inner_sub_left,inner_gradient_left,ContinuousLinearMap.adjoint_inner_left,hsym]
    unfold b
    rw [fderiv_inner_apply ℝ ht' (hA.clm_apply hv),fderiv_const_apply,zero_apply,
      inner_zero_left,add_zero,fderiv_clm_apply hA hv,add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,inner_add_right,
      add_sub_cancel_left]
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [ht,one_mul,mul_right_comm]
  exact (D A x z).le_of_opNorm_le ((D A x).le_of_opNorm_le hK z) _

include hs hx hg hv hA hsym hK in
theorem tube_log_square_jet :
    let q := fun y => ⟪A y (v y),v y⟫
    let G := (svProj (leafNormal g x)).comp (ContinuousLinearMap.adjoint (D v x))
    ‖gapBaseGradient S q x - (2 : ℝ) • G (A x (v x))‖ ≤ K * ‖v x‖ ^ 2 := by
  intro q G
  let n := leafNormal g x
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have hk := (norm_nonneg _).trans hK
  have hq : DifferentiableAt ℝ q x := (hA.clm_apply hv).inner ℝ hv
  rw [higher_gradient_local hs hx hg hq]
  change ‖svProj n (gradient q x) - (2 : ℝ) • svProj n ((D v x).adjoint (A x (v x)))‖ ≤ _
  rw [← map_smul,← map_sub]
  refine (tube_proj_le hn _).trans (tube_log_dual (by positivity) ?_)
  intro z
  have he : ⟪gradient q x - (2 : ℝ) • (D v x).adjoint (A x (v x)),z⟫ =
      ⟪D A x z (v x),v x⟫ := by
    rw [inner_sub_left,inner_gradient_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]
    unfold q
    rw [fderiv_inner_apply ℝ (hA.clm_apply hv) hv,fderiv_clm_apply hA hv,add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,inner_add_left,
      hsym (D v x z),real_inner_comm (D v x z)]
    ring
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
    ((D A x z).le_of_opNorm_le ((D A x).le_of_opNorm_le hK z) _) (norm_nonneg _)).trans_eq ?_)
  ring

end RemovableSingularityLean.OneSidedCurvature
