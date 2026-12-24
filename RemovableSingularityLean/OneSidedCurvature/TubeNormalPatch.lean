/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalMetric
public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalMap

/-!
# A positive normal correspondence between the two physical graphs

§6. Use the same intersection for the height, the
horizontal shift and the chord bound. The parameter t is the
vertical component in graph units, with normal vector e − i(∇u).
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

@[expose] def tubeNormalPatch (T : Set E3) (c e : E3) (a : ℝ)
    (i : Plane →ₗᵢ[ℝ] E3) (u v : Plane → ℝ) (ε : ℝ) : Prop :=
  let g := fun x => c + a • (i x + u x • e)
  ∃ t : Plane → ℝ,
    let w := fun x => t x • gradient u x
    let h := fun x => c + a • (i (x - w x) + v (x - w x) • e)
    (∀ x ∈ ball 0 (1 / 2),
      t x ∈ Ioc (0:ℝ) (2 * (v x - u x)) ∧ t x ≤ 2 * ε ∧
      x - w x ∈ ball 0 1 ∧ v (x - w x) = u x + t x ∧ h x ∈ T ∧
      h x = g x + (a * t x) • (e - i (gradient u x)) ∧
      (∀ p : Plane, ⟪e - i (gradient u x),i p + fderiv ℝ u x p • e⟫ = 0) ∧
      ∀ s : ℝ, x - s • gradient u x ∈ ball 0 1 →
        v (x - s • gradient u x) = u x + s → s = t x) ∧
    ∀ x ∈ ball 0 (1 / 2), ∀ y ∈ ball 0 (1 / 2),
      |t x - t y| ≤ 542 * ε * ‖x - y‖ ∧ ‖w x - w y‖ ≤ 244 * ε * ‖x - y‖ ∧
      |dist (h x) (h y) - dist (g x) (g y)| ≤ 786 * ε * dist (g x) (g y)

theorem tube_normal_patch {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v : Plane → ℝ} {a ε γ : ℝ} (ha : 0 < a) (hε : ε ∈ Ioc (0:ℝ) (1 / 4))
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u) (hv : tubeWallUnit T c e a i v)
    (hp : ∀ z ∈ ball 0 1, ‖gradient u z‖ ≤ 1 / 4)
    (hl : ∀ z ∈ ball 0 1, ∀ y ∈ ball 0 1, ‖gradient u z - gradient u y‖ ≤ 54 * ‖z - y‖)
    (hs : tubeWallSmall (v - u) (3 / 4) γ ε)
    (hg : ∀ z ∈ ball 0 1, 0 < v z - u z) : tubeNormalPatch T c e a i u v ε := by
  obtain ⟨t,ht,hlip⟩ := tube_normal_map hε.2 hu.1 hv.1 hv.2.1 hp hl hs hg
  obtain ⟨hn,hm⟩ := tube_normal_metric (c := c) (u := u) (v := v) (t := t) ha hε.1.le
    he hi (fun x hx => (ht x hx).2.2.2.1) hlip
  refine ⟨t,?_,?_⟩
  · intro x hx
    obtain ⟨hpos,hb,hx',hval,huq⟩ := ht x hx
    exact ⟨hpos,hb,hx',hval,(hv.2.2 _ hx').1,(hn x hx).1,(hn x hx).2,huq⟩
  · intro x hx y hy
    exact ⟨(hlip x hx y hy).1,(hlip x hx y hy).2,hm x hx y hy⟩

end RemovableSingularityLean.OneSidedCurvature
