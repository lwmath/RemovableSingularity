/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalLipschitz
import RemovableSingularityLean.OneSidedCurvature.TubeNormalRoot

/-!
# The positive intersection on every moving normal

§6. The parameter is the vertical component of
the normal displacement. The scalar solution is unique among
all intersections of the same line with the given graph.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_normal_map {u v : Plane → ℝ} {ε γ : ℝ} (hε : ε ≤ 1 / 4)
    (hu : ∀ z ∈ ball 0 1, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ ball 0 1, ContDiffAt ℝ 2 v z)
    (hd : ∀ z ∈ ball 0 1, ‖fderiv ℝ v z‖ ≤ 2)
    (hp : ∀ z ∈ ball 0 1, ‖gradient u z‖ ≤ 1 / 4)
    (hl : ∀ z ∈ ball 0 1, ∀ y ∈ ball 0 1, ‖gradient u z - gradient u y‖ ≤ 54 * ‖z - y‖)
    (hs : tubeWallSmall (v - u) (3 / 4) γ ε)
    (hg : ∀ z ∈ ball 0 1, 0 < v z - u z) :
    ∃ t : Plane → ℝ,
      let w := fun x => t x • gradient u x
      (∀ x ∈ ball 0 (1 / 2),
        t x ∈ Ioc (0:ℝ) (2 * (v x - u x)) ∧ t x ≤ 2 * ε ∧
        x - w x ∈ ball 0 1 ∧ v (x - w x) = u x + t x ∧
        ∀ s : ℝ, x - s • gradient u x ∈ ball 0 1 →
          v (x - s • gradient u x) = u x + s → s = t x) ∧
      ∀ x ∈ ball 0 (1 / 2), ∀ y ∈ ball 0 (1 / 2),
        |t x - t y| ≤ 542 * ε * ‖x - y‖ ∧
        ‖w x - w y‖ ≤ 244 * ε * ‖x - y‖ := by
  have hsub : ball (0:Plane) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hgap (x) (hx : x ∈ ball (0:Plane) (1 / 2)) : v x - u x ≤ ε :=
    (le_abs_self _).trans (hs.1 x (ball_subset_ball (by norm_num) hx)).1
  have h (x) (hx : x ∈ ball (0:Plane) (1 / 2)) :=
    tube_normal_root hx (hp _ (hsub hx)) hv hd
      (b := u x) ⟨hg x (hsub hx),(hgap x hx).trans hε⟩
  choose! t ht hball hroot huniq using h
  have hbound (x) (hx : x ∈ ball (0:Plane) (1 / 2)) : t x ≤ 2 * ε :=
    (ht x hx).2.trans (mul_le_mul_of_nonneg_left (hgap x hx) zero_le_two)
  refine ⟨t,fun x hx => ⟨ht x hx,hbound x hx,hball x hx,hroot x hx,huniq x hx⟩,?_⟩
  intro x hx y hy
  exact tube_normal_lipschitz hε hu hv hd hp hl hs hx hy
    ⟨(ht x hx).1,hbound x hx⟩ ⟨(ht y hy).1,hbound y hy⟩ (hroot x hx) (hroot y hy)

end RemovableSingularityLean.OneSidedCurvature
