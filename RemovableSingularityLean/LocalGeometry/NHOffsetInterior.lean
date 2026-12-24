/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHOffsetLp
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Lᵖ bound for a moving difference on an open disk

§2. Continuity of the shift is needed only on the source
disk. Its image lies in a fixed larger closed disk in the chart,
where the Hessian is continuous and bounded.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
open scoped ENNReal

theorem nh_offset_interior {F : Type*} [NormedAddCommGroup F] {r R K M p : ℝ} {n : ℕ}
    (hp : 0 < p) (hpn : p ≤ n) (hrR : r < R) (hR : R < 1) (hK : 0 < K) (hM : 0 < M) :
    ∃ J : ℝ, 0 < J ∧ ∀ (H : Plane → F) (g : Plane → Plane) (b : ℝ),
      ContinuousOn H (ball 0 1) → 0 < b →
      (∀ x ∈ ball (0 : Plane) r, x + g x ∈ ball 0 R) →
      LipschitzOnWith 2 (fun x => x + g x) (ball 0 r) →
      (∫ x in ball 0 r, ‖H (x + g x) - H x‖ ^ n) ≤ M * (K * b) ^ n →
      let μ := volume.restrict (ball (0 : Plane) r)
      let f := fun x => H (x + g x) - H x
      MemLp f (ENNReal.ofReal p) μ ∧ lpNorm f (ENNReal.ofReal p) μ ≤ J * b := by
  let μ := volume.restrict (ball (0 : Plane) r)
  let A := M ^ (n : ℝ)⁻¹ * μ.real univ ^ (1 / p - 1 / (n : ℝ))
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * K + 1, by positivity, ?_⟩
  intro H g b hc hb hmem hl hm _ f
  have hs : ball (0 : Plane) r ⊆ ball 0 R := ball_subset_ball hrR.le
  have hcl := hc.mono (closedBall_subset_ball hR)
  have hf : ContinuousOn f (ball 0 r) :=
    (hcl.comp hl.continuousOn (fun x hx => ball_subset_closedBall (hmem x hx))).sub
      (hcl.mono (hs.trans ball_subset_closedBall))
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hcl
  have hf' : ∃ W : ℝ, ∀ x ∈ ball (0 : Plane) r, ‖f x‖ ≤ W := by
    refine ⟨B + B, fun x hx => ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add (hB _ (ball_subset_closedBall (hmem x hx)))
      (hB _ (ball_subset_closedBall (hs hx))))
  obtain ⟨h₁, h₂⟩ := nh_offset_lp hp hpn (mul_pos hK hb) hM.le hf hf' hm
  refine ⟨h₁, h₂.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le

end RemovableSingularityLean.LocalGeometry
