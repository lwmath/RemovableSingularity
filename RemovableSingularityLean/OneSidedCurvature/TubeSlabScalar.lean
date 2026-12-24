/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Scalar graphs on the unit disk

Rescale the base disk and take the vertical coordinate of a section.
The two scaling factors cancel in the Lipschitz bound, and the graph
has the same image as the original section.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Topology RemovalCriteria
open scoped NNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_slab_scalar {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {R : ℝ} {e : E3} {S : Set E3}
    {u : Plane → E3} (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) (hR : 0 < R) :
    let P := i.toContinuousLinearMap.adjoint
    let D := ball p R
    (∀ y ∈ D, u y ∈ S ∧ P (u y) = y ∧ ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 ∧
      u '' D ∈ 𝓝[S] (u y)) →
    ∃ v : Plane → ℝ,
      let g := fun y => i p + R • (i y + v y • e)
      (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 v y) ∧
      (∀ y ∈ ball 0 1, ‖fderiv ℝ v y‖ ≤ 2) ∧
      (∀ y ∈ ball 0 1, g y ∈ S ∧ g '' ball 0 1 ∈ 𝓝[S] (g y)) ∧
      (∀ y ∈ ball 0 1, g y = u (p + R • y)) := by
  intro P D hu
  let a := fun y : Plane => p + R • y
  let v := fun y => R⁻¹ * ⟪e, u (a y)⟫
  have ha : MapsTo a (ball 0 1) D := by
    intro y hy
    change dist (p + R • y) p < R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hy)
  have hl : LipschitzOnWith 2 u D := by
    refine (convex_ball p R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy => (hu y hy).2.2.1.differentiableAt (by decide)) ?_
    intro y hy
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat]
    exact (hu y hy).2.2.2.1
  have hv : LipschitzOnWith 2 v (ball 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have hb := hl.dist_le_mul _ (ha hy) _ (ha hz)
    unfold a at hb
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hR.le, mul_left_comm] at hb
    unfold v
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hR), ← inner_sub_right,
      inv_mul_le_iff₀ hR]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he, one_mul, ← dist_eq_norm]
    exact hb
  refine ⟨v, ?_⟩
  intro g
  have hg (y) (hy : y ∈ ball (0 : Plane) 1) : g y = u (a y) := by
    have h := white_projection_split he hi (u (a y))
    rw [(hu _ (ha hy)).2.1] at h
    have h' : i (a y) = i p + R • i y := by rw [show a y = p + R • y from rfl, map_add, map_smul]
    unfold g v
    rw [smul_add, ← add_assoc, ← h', h, smul_smul, ← mul_assoc, mul_inv_cancel₀ hR.ne',
      one_mul, sub_add_cancel]
  refine ⟨?_, ?_, ?_, hg⟩
  · intro y hy
    have hca : ContDiffAt ℝ 2 a y := contDiffAt_const.add (contDiffAt_id.const_smul _)
    have hcu := (hu _ (ha hy)).2.2.1.comp y hca
    exact contDiffAt_const.mul (contDiffAt_const.inner ℝ hcu)
  · intro y hy
    simpa only [NNReal.coe_ofNat] using norm_fderiv_le_of_lipschitzOn ℝ
      (isOpen_ball.mem_nhds hy) hv
  intro y hy
  rw [hg y hy]
  refine ⟨(hu _ (ha hy)).1, Filter.mem_of_superset (hu _ (ha hy)).2.2.2.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : R⁻¹ • (z - p) ∈ ball (0 : Plane) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le,
      ← dist_eq_norm, inv_mul_lt_iff₀ hR, mul_one]
    exact hz
  refine ⟨_, hz', ?_⟩
  rw [hg _ hz']
  unfold a
  rw [smul_inv_smul₀ hR.ne', add_sub_cancel]

end RemovableSingularityLean.OneSidedCurvature
