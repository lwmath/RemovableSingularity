/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

/-!
# An interior disk covered by the horizontal projection

§6. Invert x ↦ x − w(x) by contraction on a
closed disk strictly inside the domain of the correspondence.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set
open scoped NNReal ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_normal_cover {w : Plane → Plane} (h0 : w 0 = 0)
    (hl : ∀ x ∈ ball 0 (1 / 2), ∀ y ∈ ball 0 (1 / 2),
      ‖w x - w y‖ ≤ 1 / 2 * ‖x - y‖) :
    InjOn (fun x => x - w x) (ball 0 (1 / 2)) ∧
    ball (0:Plane) (1 / 8) ⊆ (fun x => x - w x) '' ball 0 (1 / 2) := by
  constructor
  · intro x hx y hy he
    have hh := hl x hx y hy
    have heq : x - y = w x - w y := by
      change x - w x = y - w y at he
      apply sub_eq_zero.mp
      rw [sub_sub_sub_comm,he,sub_self]
    rw [← heq] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hh,norm_nonneg (x - y)]))
  intro y hy
  let D := closedBall (0:Plane) (1 / 4)
  have hD : D ⊆ ball 0 (1 / 2) := closedBall_subset_ball (by norm_num)
  have hzero : (0:Plane) ∈ D := mem_closedBall_self (by norm_num)
  let f := fun x => y + w x
  have hm : MapsTo f D D := by
    intro x hx
    have h := hl x (hD hx) 0 (hD hzero)
    rw [h0,sub_zero,sub_zero] at h
    have hx' : ‖x‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp hx
    exact mem_closedBall_zero_iff.mpr ((norm_add_le y (w x)).trans
      (by linarith only [h,hx',mem_ball_zero_iff.mp hy]))
  have hc : ContractingWith (1 / 2 : ℝ≥0) (hm.restrict f D D) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    change dist (y + w x.val) (y + w z.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.val z.val
    rw [dist_add_left,dist_eq_norm,dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact hl _ (hD x.property) _ (hD z.property)
  obtain ⟨x,hx,hfx,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc hzero (edist_ne_top _ _)
  exact ⟨x,hD hx,sub_eq_iff_eq_add.mpr hfx.symm⟩

end RemovableSingularityLean.OneSidedCurvature
