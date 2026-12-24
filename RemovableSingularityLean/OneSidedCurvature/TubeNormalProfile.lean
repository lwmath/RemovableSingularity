/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalHeight
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalLipschitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Size and first derivative of the normal height

§2 and §6. On the half disk the height is comparable to
the vertical gap, with equality at the center. A small vertical gap
in the wall norm controls the derivative of this same height.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1 / 2)

theorem tube_normal_profile {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v : Plane → ℝ} {a : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u) (hv : tubeWallUnit T c e a i v)
    (hp : ∀ z ∈ ball 0 1, ‖gradient u z‖ ≤ 1 / 4)
    (hl : ∀ z ∈ ball 0 1, ∀ y ∈ ball 0 1, ‖gradient u z - gradient u y‖ ≤ 54 * ‖z - y‖)
    (hu0 : u 0 = 0) (hd0 : fderiv ℝ u 0 = 0)
    (hgap : ∀ z ∈ D, v z - u z ∈ Ioc (0:ℝ) (1 / 4)) :
    let g := fun x => c + a • (i x + u x • e)
    let N := fun x => e - i (gradient u x)
    ∃ H : Plane → ℝ, H 0 = v 0 ∧
      (∀ x ∈ D, ContDiffAt ℝ 1 H x ∧
        H x ∈ Icc ((v x - u x) / 2) (6 * (v x - u x)) ∧
        (normalize (N x) = gapBaseNormal T (g x) (g x) ∨
          normalize (N x) = -gapBaseNormal T (g x) (g x)) ∧
        g x + (a * H x) • normalize (N x) ∈ T) ∧
      ∀ {ε γ : ℝ}, ε ∈ Ioc (0:ℝ) (1 / 4) → tubeWallSmall (v - u) (3 / 4) γ ε →
        ∀ x ∈ D, ‖fderiv ℝ H x‖ ≤ 786 * ε := by
  intro g N
  obtain ⟨t,ht⟩ := tube_normal_height hT ha he hi hu hv hp hgap
  let H := fun x => t x * ‖N x‖
  have hsub : D ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  refine ⟨H,?_,?_,?_⟩
  · have h := (ht 0 (mem_ball_self (by norm_num))).2.2.1
    have hg : gradient u 0 = 0 := by simp [gradient,hd0]
    simpa only [H,N,hg,smul_zero,sub_zero,hu0,zero_add,map_zero,he,mul_one] using h.symm
  · intro x hx
    obtain ⟨htx,hball,hroot,_,hc,hbound,hdir,hmem⟩ := ht x hx
    refine ⟨hc,⟨?_,hbound.2⟩,hdir,hmem⟩
    have hn : 1 ≤ ‖N x‖ := (tube_normal_direction hT ha he hi hu (hsub hx)).1
    have hb := (convex_ball (0:Plane) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hv.1 z hz).differentiableAt (by decide)) hv.2.1 hball (hsub hx)
    rw [hroot,sub_sub_cancel,norm_smul,Real.norm_of_nonneg htx.1.le,Real.norm_eq_abs] at hb
    unfold H
    linarith only [(abs_le.mp hb).2,htx.1,mul_le_mul_of_nonneg_left (hp _ (hsub hx)) htx.1.le,
      mul_le_mul_of_nonneg_left hn htx.1.le]
  intro ε γ hε hs x hx
  have hb (z) (hz : z ∈ D) : t z ∈ Ioc (0:ℝ) (2 * ε) := by
    have h := (hs.1 z (ball_subset_ball (by norm_num) hz)).1
    exact ⟨(ht z hz).1.1,(ht z hz).1.2.trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) zero_le_two)⟩
  have hnorm (z) (hz : z ∈ D) : H z = ‖t z • e - i (t z • gradient u z)‖ := by
    rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (ht z hz).1.1.le]
  have hLip : LipschitzOnWith ⟨786 * ε,by have := hε.1; positivity⟩ H D := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz y hy => ?_
    obtain ⟨h₁,h₂⟩ := tube_normal_lipschitz hε.2 hu.1 hv.1 hv.2.1 hp hl hs hz hy
      (hb z hz) (hb y hy) (ht z hz).2.2.1 (ht y hy).2.2.1
    rw [Real.dist_eq,dist_eq_norm,hnorm z hz,hnorm y hy]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_comm,← sub_smul,← map_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,he,mul_one,i.norm_map]
    change _ ≤ 786 * ε * ‖z - y‖
    linarith only [h₁,h₂]
  exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) hLip

end RemovableSingularityLean.OneSidedCurvature
