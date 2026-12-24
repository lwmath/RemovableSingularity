/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCAtlas
import Mathlib.Tactic.NormNum

/-!
# Relatively compact windows for chart variations

§2. The inverse image of the half-radius ball has
compact closure in the chosen manifold window. Its chart image has
compact closure in the open unit ball.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  {x : N} {W : Set N}

/-- Choose a chart and an interior variation window admissible in both
the manifold and its Euclidean coordinates. -/
theorem nc_chart_window (ho : IsOpen W) (hx : x ∈ W) :
    ∃ (e : OpenPartialHomeomorph N E3) (U : Set N),
      e ∈ IsManifold.maximalAtlas I₃ ∞ N ∧
      x ∈ e.source ∧ e x = 0 ∧ closedBall (0 : E3) 1 ⊆ e.target ∧
      e.symm '' closedBall (0 : E3) 1 ⊆ W ∧
      IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ W ∩ e.source ∧
      closure (e '' U) ⊆ ball (0 : E3) 1 ∧ IsCompact (closure (e '' U)) ∧ IsOpen (e '' U) := by
  obtain ⟨e,he,hx',hz,ht,hw⟩ := nc_atlas ho hx
  let V := ball (0 : E3) (1 / 2)
  let C := closedBall (0 : E3) (1 / 2)
  let U := e.symm '' V
  have hc : IsCompact C := isCompact_closedBall _ _
  have hvc : V ⊆ C := ball_subset_closedBall
  have hb : C ⊆ ball (0 : E3) 1 := closedBall_subset_ball (by norm_num)
  have hc' := hb.trans ball_subset_closedBall
  have hct := hc'.trans ht
  have hkc : IsCompact (e.symm '' C) :=
    hc.image_of_continuousOn (e.symm.continuousOn.mono hct)
  have hcl : closure U ⊆ e.symm '' C := closure_minimal (image_mono hvc) hkc.isClosed
  have hu : closure U ⊆ W ∩ e.source := by
    refine hcl.trans (subset_inter ((image_mono hc').trans hw) ?_)
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (hct hy)
  have hec : closure (e '' U) ⊆ C := by
    apply closure_minimal _ hc.isClosed
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rw [e.right_inv (hct (hvc hy))]
    exact hvc hy
  have hU : IsOpen U := e.isOpen_image_symm_of_subset_target isOpen_ball (hvc.trans hct)
  refine ⟨e,U,he,hx',hz,ht,hw,hU,?_,hkc.of_isClosed_subset isClosed_closure hcl,hu,
    hec.trans hb,hc.of_isClosed_subset isClosed_closure hec,
    e.isOpen_image_of_subset_source hU (subset_closure.trans (hu.trans inter_subset_right))⟩
  exact ⟨e x, by rw [hz]; exact mem_ball_self (by norm_num), e.left_inv hx'⟩

end RemovableSingularityLean.LocalGeometry
