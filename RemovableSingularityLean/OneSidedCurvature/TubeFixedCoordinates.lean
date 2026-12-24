/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedShift
import RemovableSingularityLean.OneSidedCurvature.TubeNormalCover
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Projection onto a fixed interior disk

§6. Bound the differential of the displacement using its
Lipschitz constant. The same projection is one-to-one and covers
a fixed neighborhood of the origin.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1 / 2)

theorem tube_fixed_coordinates {e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u H : Plane → ℝ} {K ε : ℝ} (hε : 0 < ε)
    (hu : ∀ x ∈ D, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ D, ‖gradient u x‖ ≤ 1)
    (hb : ∀ x ∈ D, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K)
    (hn : ∀ x ∈ D, 1 ≤ ‖e - i (gradient u x)‖)
    (hH : ∀ x ∈ D, ContDiffAt ℝ 1 H x ∧ 0 < H x ∧ H x ≤ ε ∧ ‖fderiv ℝ H x‖ ≤ ε)
    (hK : 0 ≤ K) (hsmall : (1 + 2 * K) * ε ≤ 1 / 2) (hd0 : fderiv ℝ u 0 = 0) :
    let N := fun x => e - i (gradient u x)
    let s := fun x => H x / ‖N x‖
    let P := fun x => x - s x • gradient u x
    P 0 = 0 ∧ InjOn P D ∧ ball 0 (1 / 8) ⊆ P '' D ∧
    ∀ x ∈ D, P x ∈ ball 0 1 ∧ ContDiffAt ℝ 1 s x ∧ ContDiffAt ℝ 1 P x ∧
      ‖fderiv ℝ P x - ContinuousLinearMap.id ℝ Plane‖ ≤ (1 + 2 * K) * ε := by
  intro N s P
  let w := fun x => s x • gradient u x
  have hw : w 0 = 0 := by simp [w,gradient,hd0]
  have hl := tube_fixed_shift hε hu hp hb hn hH
  have hl' (x) (hx : x ∈ D) (y) (hy : y ∈ D) : ‖w x - w y‖ ≤ 1 / 2 * ‖x - y‖ :=
    (hl x hx y hy).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  obtain ⟨hinj,hcov⟩ := tube_normal_cover hw hl'
  refine ⟨sub_eq_zero.mpr hw.symm,hinj,hcov,?_⟩
  intro x hx
  have hg : ContDiffAt ℝ 1 (gradient u) x :=
    (toDual ℝ Plane).symm.toContinuousLinearMap.contDiff.contDiffAt.comp x
      ((hu x hx).fderiv_right (m := 1) le_rfl)
  have hN : ContDiffAt ℝ 1 N x := contDiffAt_const.sub
    (i.toContinuousLinearMap.contDiff.contDiffAt.comp x hg)
  have hpos : 0 < ‖N x‖ := zero_lt_one.trans_le (hn x hx)
  have hs : ContDiffAt ℝ 1 s x := (hH x hx).1.div
    (hN.norm ℝ (norm_pos_iff.mp hpos)) hpos.ne'
  have hw' : ContDiffAt ℝ 1 w x := hs.smul hg
  refine ⟨?_,hs,contDiffAt_id.sub hw',?_⟩
  · have H := hl' x hx 0 (mem_ball_self (by norm_num))
    rw [hw,sub_zero,sub_zero] at H
    exact mem_ball_zero_iff.mpr ((norm_sub_le x (w x)).trans_lt
      (by linarith only [H,mem_ball_zero_iff.mp hx]))
  have hLip : LipschitzOnWith ⟨(1 + 2 * K) * ε,by positivity⟩ w D := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz y hy => ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact hl z hz y hy
  change ‖fderiv ℝ (id - w) x - ContinuousLinearMap.id ℝ Plane‖ ≤ _
  rw [fderiv_sub (differentiableAt_id) (hw'.differentiableAt one_ne_zero),
    fderiv_id,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) hLip

end RemovableSingularityLean.OneSidedCurvature
