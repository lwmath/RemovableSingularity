/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapeAligned
public import RemovableSingularityLean.OneSidedCurvature.TubeWallDifference
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing shape operators at a normal pair

§2 and §6. In the common frame the horizontal Hessians
are close. The tangent projections are exact at the base, and at
the target the error is controlled by its small central slope.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open RemovalCriteria Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem tube_shape_pair {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v : Plane → ℝ} {a γ ε K : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u) (hv : tubeWallUnit T c e a i v)
    (hu0 : u 0 = 0) (hd0 : D u 0 = 0)
    (hε : ε ∈ Ioc (0:ℝ) 1) (hb : ‖D (D u) 0‖ ≤ K)
    (hs : tubeWallSmall (v - u) (3 / 4) γ ε) :
    let y := c + a • (i 0 + v 0 • e)
    let B := fun z => gapTangentialShape T (gapBaseNormal T z) z
    ∃ S U : E3 →L[ℝ] E3,
      (S = B c ∨ S = -B c) ∧ (U = B y ∨ U = -B y) ∧
      ‖U - S‖ ≤ (1 + 5 * (K + 1)) * (ε / a) := by
  intro y B
  have h0 : (0:Plane) ∈ ball 0 1 := mem_ball_self zero_lt_one
  obtain ⟨_,hg,hgap⟩ := hs.1 0 (mem_ball_self (by norm_num))
  rw [fderiv_sub ((hv.1 0 h0).differentiableAt (by decide))
    ((hu.1 0 h0).differentiableAt (by decide)),hd0,sub_zero] at hg
  have hh : D (v - u) =ᶠ[𝓝 0] D v - D u := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact fderiv_sub ((hv.1 z hz).differentiableAt (by decide))
      ((hu.1 z hz).differentiableAt (by decide))
  rw [hh.fderiv_eq,fderiv_sub
    (((hv.1 0 h0).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
    (((hu.1 0 h0).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)] at hgap
  have hb' : ‖D (D v) 0‖ ≤ K + 1 := by
    linarith only [norm_le_norm_sub_add (D (D v) 0) (D (D u) 0),hgap,hb,hε.2]
  obtain ⟨A,S,hA,hS,hSA⟩ := tube_shape_aligned hT ha he hi hu
    (by rw [hd0,norm_zero] : ‖D u 0‖ ≤ 0) hb
  obtain ⟨F,U,hF,hU,hUF⟩ := tube_shape_aligned hT ha he hi hv hg hb'
  simp only [map_zero,hu0,zero_smul,add_zero,smul_zero] at hS
  have hSA' : S = A := sub_eq_zero.mp (norm_le_zero_iff.mp
    (hSA.trans (by simp)))
  refine ⟨S,U,hS,hU,?_⟩
  have hε' := hε.1
  have hFA : ‖F - A‖ ≤ ε / a := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
    intro w hw
    let P := i.toContinuousLinearMap.adjoint
    have hp : ‖P w‖ ≤ 1 := by
      simpa [P,hw] using (white_projection_lipschitz i).dist_le_mul w 0
    rw [sub_apply,hF,hA,neg_sub_neg,norm_sub_rev,← map_sub,i.norm_map,
      ← map_sub,LinearIsometryEquiv.norm_map]
    let H := D (D v) 0 - D (D u) 0
    change ‖H (a⁻¹ • P w)‖ ≤ _
    refine (H.le_of_opNorm_le hgap _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hp) hε'.le
  rw [hSA']
  refine (norm_sub_le_norm_sub_add_norm_sub U F A).trans ((add_le_add hUF hFA).trans ?_)
  exact le_of_eq (by ring)

end RemovableSingularityLean.OneSidedCurvature
