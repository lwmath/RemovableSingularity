/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalDirection
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalLifts
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Normal foot of an ambient point on a graph

§6. At an interior minimum of squared distance, the displacement
is orthogonal to the graph tangents. Unless the displacement vanishes,
it gives a positive step along one of the two unit normals.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric InnerProductSpace LocalGeometry NormedSpace RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_ambient_minimum {T : Set E3} {c e y : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u) {x : Plane} (hx : x ∈ ball 0 1) :
    let g := fun z => c + a • (i z + u z • e)
    IsLocalMin (fun z => ‖g z - y‖ ^ 2) x →
      g x = y ∨ tubeNormalStep T ‖g x - y‖ (g x) y := by
  intro g hm
  by_cases hy : g x = y
  · exact Or.inl hy
  right
  let n := g x - y
  let N := e - i (gradient u x)
  have hn : n ≠ 0 := sub_ne_zero.mpr hy
  have hd := ((i.toContinuousLinearMap.hasFDerivAt.add
    (((hu.1 x hx).differentiableAt (by decide)).hasFDerivAt.smul_const e)).const_smul a).const_add c
  have hz := hm.hasFDerivAt_eq_zero (hd.sub_const y).norm_sq
  rw [two_smul] at hz
  have hP : i.toContinuousLinearMap.adjoint n = (-⟪n,e⟫) • gradient u x := by
    apply ext_inner_right ℝ
    intro w
    have H := DFunLike.congr_fun hz w
    let W := i w + fderiv ℝ u x w • e
    change ⟪n,a • W⟫ + ⟪n,a • W⟫ = 0 at H
    rw [real_inner_smul_right] at H
    have ho : ⟪n,W⟫ = 0 := (mul_eq_zero.mp (show a * ⟪n,W⟫ = 0 by
      linarith only [H])).resolve_left ha.ne'
    unfold W at ho
    rw [inner_add_right,real_inner_smul_right] at ho
    rw [ContinuousLinearMap.adjoint_inner_left,real_inner_smul_left,inner_gradient_left]
    change ⟪n,i w⟫ = _
    linarith only [ho]
  have hline : n = ⟪n,e⟫ • N := by
    have H := white_projection_split he hi n
    rw [hP,map_smul,neg_smul,real_inner_comm n e] at H
    unfold N
    rw [smul_sub,sub_eq_add_neg,H,add_sub_cancel]
  have hk : ⟪n,e⟫ ≠ 0 := by
    intro h
    rw [h,zero_smul] at hline
    exact hn hline
  refine ⟨-normalize n,?_,‖n‖,⟨norm_pos_iff.mpr hn,le_rfl⟩,?_⟩
  · have hdir := (tube_normal_direction hT ha he hi hu hx).2.2
    rw [hline]
    rcases hk.lt_or_gt with h|h
    · rw [normalize_smul_of_neg h,neg_neg]
      exact hdir
    rw [normalize_smul_of_pos h]
    exact hdir.elim (fun h => Or.inr (congrArg Neg.neg h))
      (fun h => Or.inl ((congrArg Neg.neg h).trans (neg_neg _)))
  rw [smul_neg,norm_smul_normalize,show n = g x - y from rfl,neg_sub,add_sub_cancel]

end RemovableSingularityLean.OneSidedCurvature
