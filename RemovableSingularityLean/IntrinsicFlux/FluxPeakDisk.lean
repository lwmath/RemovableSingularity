/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeakGraph
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing a disk near a large Hessian

§5. Weight the graph Hessian by the distance to the rim
of a smaller disk. The new radius times the peak Hessian norm controls
the original radius times the Hessian norm at the center.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem flux_peak_disk {u : Plane → ℝ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ y ∈ ball 0 R, ContDiffAt ℝ 2 u y) (h0 : 0 < ‖D (D u) 0‖) :
    ∃ (x : Plane) (r : ℝ), 0 < r ∧ r ≤ R ∧ ‖D (D u) 0‖ ≤ ‖D (D u) x‖ ∧
      R * ‖D (D u) 0‖ ≤ 4 * (r * ‖D (D u) x‖) ∧
      ∀ y ∈ ball x r, y ∈ ball 0 R ∧ ‖D (D u) y‖ ≤ 2 * ‖D (D u) x‖ := by
  let W := closedBall (0 : Plane) (R/2)
  let H := fun y => ‖D (D u) y‖
  have hh : ContinuousOn H W := by
    intro y hy
    have h := hc y (closedBall_subset_ball (half_lt_self hR) hy)
    exact ((h.fderiv_right (m := 1) (by decide)).fderiv_right
      (m := 0) (by decide)).continuousAt.norm.continuousWithinAt
  have hz : (0 : Plane) ∈ W := mem_closedBall_self (half_pos hR).le
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall (0 : Plane) (R/2)).exists_isMaxOn
    ⟨0,hz⟩ ((continuousOn_const.sub continuous_norm.continuousOn).mul hh :
      ContinuousOn (fun y => (R/2 - ‖y‖) * H y) W)
  have he : R/2 * H 0 ≤ (R/2 - ‖x‖) * H x := by
    have h : (R/2 - ‖(0:Plane)‖) * H 0 ≤ (R/2 - ‖x‖) * H x := hmax hz
    simpa only [norm_zero,sub_zero] using h
  have hpos : 0 < R/2 - ‖x‖ := by
    by_contra! h
    exact (mul_pos (half_pos hR) h0).not_ge (he.trans
      (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)))
  let r := (R/2 - ‖x‖)/2
  have hr : 0 < r := half_pos hpos
  have hr' : r ≤ R := by unfold r; linarith only [norm_nonneg x,hR]
  have hbase : H 0 ≤ H x := by
    apply le_of_mul_le_mul_left _ (half_pos hR)
    exact he.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (norm_nonneg _)) (norm_nonneg _))
  refine ⟨x,r,hr,hr',hbase,?_,?_⟩
  · change R * H 0 ≤ 4 * (r * H x)
    unfold r
    linarith only [he]
  intro y hy
  have hy' := mem_ball.mp hy
  rw [dist_eq_norm] at hy'
  have hdist : r ≤ R/2 - ‖y‖ := by
    have h := norm_add_le (y-x) x
    rw [sub_add_cancel] at h
    unfold r at hy' ⊢
    linarith only [h,hy']
  have hyW : y ∈ W := mem_closedBall_zero_iff.mpr (by linarith only [hr,hdist])
  refine ⟨closedBall_subset_ball (half_lt_self hR) hyW,?_⟩
  apply le_of_mul_le_mul_left _ hr
  have hu : r * H y ≤ (R/2 - ‖x‖) * H x :=
    (mul_le_mul_of_nonneg_right hdist (norm_nonneg _)).trans (hmax hyW)
  change r * H y ≤ r * (2 * H x)
  unfold r at hu ⊢
  linarith only [hu]

end RemovableSingularityLean.IntrinsicFlux
