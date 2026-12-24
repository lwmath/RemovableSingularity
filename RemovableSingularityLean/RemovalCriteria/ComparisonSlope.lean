/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonDirichlet
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.DenseEmbedding

/-!
# Spatial variation of a comparison disk

§3. The continuous representative of the gradient bounds
the slope in the open disk. Both endpoints may approach the boundary
by continuity of the height on the closed disk.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open MeasureTheory Metric Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "B" => ball (0 : Plane) 1
local notation "L" => Lp ℝ 4 diskVolume

variable {u : C(K, ℝ)} {g : C(K, Plane)} {W : Fin 2 → Fin 2 → L}

/-- In the interior the gradient representative gives the classical
gradient and its norm is the operator norm of the differential. -/
theorem diskJet.gradient (hj : diskJet u g W) (x : K) (hx : ‖x.val‖ < 1) :
    gradient (diskValue u) x.val = g x ∧ ‖fderiv ℝ (diskValue u) x.val‖ = ‖g x‖ := by
  have hg : HasGradientAt (diskValue u) (g x) x.val := hj.1 x hx
  exact ⟨hg.gradient, by rw [(hj.1 x hx).fderiv, innerSL_apply_norm]⟩

/-- The uniform gradient bound controls the height difference between
any two points of the closed disk. -/
theorem diskJet.slope (hj : diskJet u g W) (x y : K) :
    |u x - u y| ≤ ‖g‖ * dist x y := by
  have hd : DenseRange (Set.inclusion (show B ⊆ K from ball_subset_closedBall)) := by
    rw [denseRange_inclusion_iff, closure_ball _ one_ne_zero]
  refine hd.induction_on₂ (p := fun v w => |u v - u w| ≤ ‖g‖ * dist v w) ?_ ?_ x y
  · exact isClosed_le ((u.continuous.comp continuous_fst).sub
      (u.continuous.comp continuous_snd)).abs (continuous_const.mul continuous_dist)
  intro v w
  have hdiff (z : Plane) (hz : z ∈ B) : DifferentiableAt ℝ (diskValue u) z :=
    (hj.1 ⟨z, ball_subset_closedBall hz⟩ (mem_ball_zero_iff.mp hz)).differentiableAt
  have hbound (z : Plane) (hz : z ∈ B) : ‖fderiv ℝ (diskValue u) z‖ ≤ ‖g‖ :=
    (hj.gradient ⟨z, ball_subset_closedBall hz⟩ (mem_ball_zero_iff.mp hz)).2.le.trans
      (g.norm_coe_le_norm _)
  have h := (convex_ball (0 : Plane) 1).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound w.property v.property
  rw [Real.norm_eq_abs, ← dist_eq_norm] at h
  simp only [diskValue, dite_eq_left (ball_subset_closedBall v.property),
    dite_eq_left (ball_subset_closedBall w.property)] at h
  exact h

end RemovableSingularityLean.RemovalCriteria
