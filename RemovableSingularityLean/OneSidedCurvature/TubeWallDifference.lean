/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior
import RemovableSingularityLean.OneSidedCurvature.TubeWallInterpolate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# Interior comparison of two normalized graph jets

§4. Use a larger Hölder exponent for the two separate
Hessians, then interpolate their difference on a smaller disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The gap and both derivatives are small, with a small Hölder
seminorm of the second derivative in the same disk units. -/
@[expose] def tubeWallSmall (g : Plane → ℝ) (r γ ε : ℝ) : Prop :=
  let T := fderiv ℝ (fderiv ℝ g)
  (∀ x ∈ ball 0 r, |g x| ≤ ε ∧ ‖fderiv ℝ g x‖ ≤ ε ∧ ‖T x‖ ≤ ε) ∧
  ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, ‖T x - T y‖ ≤ ε * dist x y ^ γ

theorem tube_wall_difference {r R α γ C ε : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (hg : 0 < γ) (ha : γ < α) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u v : Plane → ℝ},
      (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 u y) → (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 v y) →
      tubeWallBounds u R α C → tubeWallBounds v R α C →
      (∀ y ∈ ball 0 1, |u y - v y| ≤ δ) → tubeWallSmall (u - v) r γ ε := by
  obtain ⟨δ,hδ,h⟩ := tube_wall_interpolate hr hrR hg ha (add_nonneg hC hC) hε
  refine ⟨δ,hδ,?_⟩
  intro u v hu hv hb hc hgap
  let T := fun f : Plane → ℝ => fderiv ℝ (fderiv ℝ f)
  have heq (x) (hx : x ∈ ball (0 : Plane) 1) : T (u - v) x = T u x - T v x := by
    have he : fderiv ℝ (u - v) =ᶠ[𝓝 x] fderiv ℝ u - fderiv ℝ v := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact fderiv_sub ((hu y hy).differentiableAt (by decide)) ((hv y hy).differentiableAt (by decide))
    exact he.fderiv_eq.trans (fderiv_sub
      (((hu x hx).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      (((hv x hx).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero))
  have hsub : ball (0 : Plane) R ⊆ ball 0 1 := ball_subset_ball hR.le
  apply h
  · intro x hx
    refine ⟨(hu _ (hsub hx)).sub (hv _ (hsub hx)),hgap _ (hsub hx),?_⟩
    change ‖T (u - v) x‖ ≤ _
    rw [heq x (hsub hx)]
    exact (norm_sub_le (T u x) (T v x)).trans (add_le_add (hb.1 x hx) (hc.1 x hx))
  · intro x hx y hy
    change ‖T (u - v) x - T (u - v) y‖ ≤ _
    rw [heq x (hsub hx),heq y (hsub hy),add_mul,
      show T u x - T v x - (T u y - T v y) = (T u x - T u y) - (T v x - T v y) by abel]
    exact (norm_sub_le (T u x - T u y) (T v x - T v y)).trans (add_le_add (hb.2 x hx y hy) (hc.2 x hx y hy))


end RemovableSingularityLean.OneSidedCurvature
