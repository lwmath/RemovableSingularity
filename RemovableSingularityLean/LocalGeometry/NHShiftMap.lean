/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHBound
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-!
# Bi-Lipschitz bounds for the horizontal displacement

§2. The same constants control every intermediate
map along the straight segment from the base to the target.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {g : E → E} {U : Set E} {r R L τ : ℝ}

/-- The whole displaced segment lies in the disk of the target graph. -/
theorem nh_shift_mem (hr : r ≤ R)
    (hi : ∀ x ∈ ball (0 : E) r, x + g x ∈ ball 0 R)
    (ht : τ ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ∈ ball (0 : E) r) :
    x + τ • g x ∈ ball 0 R := by
  have h := (convex_ball (0 : E) R) (ball_subset_ball hr hx) (hi x hx)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 τ)
  rwa [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at h

/-- Two-sided bounds preserve the dependence on the displacement Lipschitz constant. -/
theorem nh_shift_dist (hl : ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ L * dist x y)
    (ht : τ ∈ Icc (0 : ℝ) 1) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    (1-L) * dist x y ≤ dist (x + τ • g x) (y + τ • g y) ∧
    dist (x + τ • g x) (y + τ • g y) ≤ (1+L) * dist x y := by
  let z := τ • (g x - g y)
  have hz : ‖z‖ ≤ L * dist x y := by
    unfold z
    rw [norm_smul_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hl x hx y hy)
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_comm, ← smul_sub]
  rw [dist_eq_norm] at hz
  change (1-L) * ‖x-y‖ ≤ ‖x-y + z‖ ∧ ‖x-y + z‖ ≤ (1+L) * ‖x-y‖
  have hd := norm_sub_le (x-y + z) z
  rw [add_sub_cancel_right] at hd
  constructor
  · linarith only [hd,hz]
  · linarith only [norm_add_le (x-y) z,hz]

/-- At small height every intermediate shift and its inverse on the
image have Lipschitz constant at most two. -/
theorem nh_shift_bilip (hL : L ≤ 1 / 2)
    (hl : ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ L * dist x y) (ht : τ ∈ Icc (0 : ℝ) 1) :
    LipschitzOnWith 2 (fun x => x + τ • g x) U ∧
    AntilipschitzWith 2 (fun x : U => (x : E) + τ • g x) := by
  constructor
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [NNReal.coe_two]
    exact (nh_shift_dist hl ht hx hy).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  · refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [NNReal.coe_two, Subtype.dist_eq]
    have h := (mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1-L by linarith)
      dist_nonneg).trans (nh_shift_dist hl ht x.2 y.2).1
    linarith only [h]

end RemovableSingularityLean.LocalGeometry
