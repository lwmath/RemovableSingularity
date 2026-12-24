/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalDirection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Horizontal displacement in the fixed projection

§6. Divide the signed length by the norm of the graph
normal. This introduces at most one extra factor of the base
Hessian bound into the Lipschitz estimate.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1 / 2)

theorem tube_fixed_shift {e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u H : Plane → ℝ} {K ε : ℝ} (hε : 0 < ε)
    (hu : ∀ x ∈ D, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ D, ‖gradient u x‖ ≤ 1)
    (hb : ∀ x ∈ D, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K)
    (hn : ∀ x ∈ D, 1 ≤ ‖e - i (gradient u x)‖)
    (hH : ∀ x ∈ D, ContDiffAt ℝ 1 H x ∧ 0 < H x ∧ H x ≤ ε ∧ ‖fderiv ℝ H x‖ ≤ ε) :
    let N := fun x => e - i (gradient u x)
    let s := fun x => H x / ‖N x‖
    let w := fun x => s x • gradient u x
    ∀ x ∈ D, ∀ y ∈ D, ‖w x - w y‖ ≤ (1 + 2 * K) * ε * ‖x - y‖ := by
  intro N s w x hx y hy
  have hs (z) (hz : z ∈ D) : 0 < s z ∧ s z ≤ ε ∧ s z * ‖N z‖ = H z := by
    have HN : 0 < ‖N z‖ := zero_lt_one.trans_le (hn z hz)
    exact ⟨div_pos (hH z hz).2.1 HN,
      (div_le_self (hH z hz).2.1.le (hn z hz)).trans (hH z hz).2.2.1,
      div_mul_cancel₀ _ HN.ne'⟩
  have hg : ‖gradient u x - gradient u y‖ ≤ K * ‖x - y‖ := by
    rw [gradient,gradient,← map_sub,(toDual ℝ Plane).symm.norm_map]
    exact (convex_ball (0:Plane) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hu z hz).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      hb hy hx
  have hN : |‖N x‖ - ‖N y‖| ≤ K * ‖x - y‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    unfold N
    rw [sub_sub_sub_cancel_left,← map_sub,i.norm_map,norm_sub_rev]
    exact hg
  have hL := (convex_ball (0:Plane) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((hH z hz).1.differentiableAt one_ne_zero))
    (fun z hz => (hH z hz).2.2.2) hy hx
  rw [Real.norm_eq_abs] at hL
  have hdiff : |s x - s y| ≤ ε * ‖x - y‖ + ε * (K * ‖x - y‖) := by
    refine (le_mul_of_one_le_right (abs_nonneg _) (hn x hx)).trans ?_
    change |s x - s y| * ‖N x‖ ≤ _
    rw [← abs_of_nonneg (norm_nonneg (N x)),← abs_mul,
      sub_mul,(hs x hx).2.2]
    have heq : H x - s y * ‖N x‖ = H x - H y - s y * (‖N x‖ - ‖N y‖) := by
      rw [mul_sub,(hs y hy).2.2,sub_sub_sub_cancel_right]
    rw [heq]
    refine (abs_sub _ _).trans (add_le_add hL ?_)
    rw [abs_mul,abs_of_pos (hs y hy).1]
    exact mul_le_mul (hs y hy).2.1 hN (abs_nonneg _) hε.le
  have heq : w x - w y = s x • (gradient u x - gradient u y) +
      (s x - s y) • gradient u y := by
    rw [smul_sub,sub_smul,sub_add_sub_cancel]
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (hs x hx).1.le,Real.norm_eq_abs]
  have h₁ := mul_le_mul (hs x hx).2.1 hg (norm_nonneg _) hε.le
  have h₂ := mul_le_of_le_one_right (abs_nonneg (s x - s y)) (hp y hy)
  linarith only [h₁,h₂,hdiff]

end RemovableSingularityLean.OneSidedCurvature
