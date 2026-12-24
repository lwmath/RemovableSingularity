/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-!
# A uniform cutoff for the planar interior estimate

§2. The same unit bump is used on every concentric pair
of disks, so the first derivative costs a fixed multiple of 1/s.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Metric Set
open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Cutoffs inside the double disk with a common rescaled derivative bound. -/
theorem graphbound_cutoff :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x : Plane) (s : ℝ), 0 < s →
      ∃ η : Plane → ℝ, ContDiff ℝ 1 η ∧ tsupport η ⊆ ball x (2 * s) ∧
        (∀ y ∈ ball x s, η y = 1) ∧ (∀ y, |η y| ≤ 1) ∧ (∀ y, 0 ≤ η y) ∧
        ∀ y, ‖fderiv ℝ η y‖ ≤ L / s := by
  let β : ContDiffBump (0 : Plane) := ⟨1, 3 / 2, zero_lt_one, by norm_num⟩
  have hc : ContDiff ℝ 1 β := β.contDiff
  obtain ⟨L, hL⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv one_ne_zero)
  refine ⟨L, (norm_nonneg _).trans (hL 0), fun x s hs => ?_⟩
  let b : ContDiffBump x := ⟨s, 3 / 2 * s, hs, by linarith⟩
  refine ⟨b, b.contDiff, ?_, fun _ hy => b.one_of_mem_closedBall (ball_subset_closedBall hy),
    fun _ => (abs_of_nonneg b.nonneg).trans_le b.le_one, b.nonneg', ?_⟩
  · rw [b.tsupport_eq]
    exact closedBall_subset_ball (show 3 / 2 * s < 2 * s by linarith)
  · let T := s⁻¹ • ContinuousLinearMap.id ℝ Plane
    have he : (b : Plane → ℝ) = fun z => (β ∘ T) (z - x) := by
      funext z
      rw [b.apply, Function.comp_apply, β.apply, sub_zero, show b.rOut / b.rIn =
        β.rOut / β.rIn by simp only [b, β, mul_div_cancel_right₀ _ hs.ne', div_one]]
      simp only [β, T, inv_one, one_smul]
      rfl
    intro y
    rw [he]
    simp only [sub_eq_add_neg]
    rw [fderiv_comp_add_right,
      fderiv_comp _ (hc.differentiable one_ne_zero _) T.differentiableAt, T.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hT : ‖T‖ = s⁻¹ := by
      rw [show T = s⁻¹ • ContinuousLinearMap.id ℝ Plane from rfl, norm_smul, norm_inv,
        Real.norm_of_nonneg hs.le, ContinuousLinearMap.norm_id, mul_one]
    rw [hT, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hL _) (inv_nonneg.mpr hs.le)

end RemovableSingularityLean.LocalGeometry
