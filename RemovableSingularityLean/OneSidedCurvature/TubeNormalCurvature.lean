/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalCenter
public import RemovableSingularityLean.OneSidedCurvature.TubeWallDifference
import RemovableSingularityLean.OneSidedCurvature.TubeNormalHSDiff
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Tactic.Positivity

/-!
# Curvature cost of a normal step

§6. Recenter so that the normal pair is at
the common horizontal parameter zero. Only the upper estimate for
the second curvature is needed in the reciprocal radius argument.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_normal_curvature {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v : Plane → ℝ} {a γ ε : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u)
    (hv : tubeWallUnit T c e a i v) (hu0 : u 0 = 0) (hd0 : D u 0 = 0)
    (hε : 0 < ε) (hs : tubeWallSmall (v - u) (1 / 2) γ ε) :
    gapBaseCurvature T (c + a • (i 0 + v 0 • e)) ≤ gapBaseCurvature T c + 2 * (ε / a) := by
  obtain ⟨A,hA,hup,_⟩ := tube_normal_center hT ha he hi hv
  obtain ⟨B,hB,_,hlo⟩ := tube_normal_center hT ha he hi hu
  have hb := hlo hd0
  simp only [map_zero,hu0,zero_smul,add_zero,smul_zero] at hb
  rw [hb]
  refine hup.trans (tube_normal_hs_diff (by positivity) ?_)
  have h0 : (0:Plane) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hgap := (hs.1 0 (mem_ball_self (by norm_num))).2.2
  have hh : D (v - u) =ᶠ[𝓝 0] D v - D u := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact fderiv_sub ((hv.1 _ hz).differentiableAt (by decide))
      ((hu.1 _ hz).differentiableAt (by decide))
  rw [hh.fderiv_eq,fderiv_sub
    (((hv.1 _ h0).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
    (((hu.1 _ h0).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)] at hgap
  intro j
  let P := i.toContinuousLinearMap.adjoint
  have hp : ‖P (b₃ j)‖ ≤ 1 := by
    simpa [P] using (white_projection_lipschitz i).dist_le_mul (b₃ j) 0
  rw [hA,hB,neg_sub_neg,norm_sub_rev,← map_sub,i.norm_map,← map_sub,
    LinearIsometryEquiv.norm_map]
  let H := D (D v) 0 - D (D u) 0
  change ‖H (a⁻¹ • P (b₃ j))‖ ≤ _
  refine (H.le_of_opNorm_le hgap _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hp) hε.le

end RemovableSingularityLean.OneSidedCurvature
