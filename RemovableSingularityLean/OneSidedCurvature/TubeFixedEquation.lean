/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedSection
public import RemovableSingularityLean.OneSidedCurvature.HigherGraphEquation
import RemovableSingularityLean.LocalGeometry.SLFlux

/-!
# Scalar Euler equation of each fixed profile

§2 and §6. Work in the doubled ambient ball so
that the equation holds on the full planar unit disk, with graph
scale one half. Retain the equivalent divergence identity.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0:E3) 1

theorem tube_fixed_equation {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a : ℝ} (ha : 0 < a) (he : ‖e‖ = 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) (hu : tubeWallUnit T c e a i u)
    (hu0 : |u 0| ≤ 1 / 16) (hd : ∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 12) :
    let S := ((fun y : E3 => c + (2 * a) • y) ⁻¹' T) ∩ B
    embedded_surface S → stationary F S B →
    let G := fun p : Plane × ℝ × Plane =>
      F (0 + (1 / 2:ℝ) • (i p.1 + p.2.1 • e)) (e - i p.2.2)
    let J := fun y => (y,u y,gradient u y)
    (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 u y) ∧
    (∀ y ∈ ball 0 1, ‖fderiv ℝ u y‖ ≤ 1 / 4) ∧
    (∀ y ∈ ball 0 1, 0 + (1 / 2:ℝ) • (i y + u y • e) ∈ B) ∧
    ∀ y ∈ ball 0 1, (∑ k, fderiv ℝ (fun z => fderiv ℝ G (J z) (0,0,basis k)) y (basis k)) =
      fderiv ℝ G (J y) (0,1,0) := by
  intro S hs hstat G J
  have hSB : S ⊆ B := inter_subset_right
  have hst := massStationary.of_open isOpen_ball hSB hstat
  have hgraph := (tube_fixed_section ha he hi hu hu0 hd).2
  have hpos := fun y hy => hSB (hgraph.2.2 y hy).1
  have hi' := fun z => (hi _).mpr ⟨z,rfl⟩
  have h := higher_graph_equation hl hb hh hf hs hst (by norm_num : (0:ℝ) < 1 / 2)
    he hi' hu.1 hpos hgraph.2.2
  refine ⟨hu.1,fun y hy => (hd y hy).trans (by norm_num),hpos,?_⟩
  intro y hy
  exact (graphbound_density_equation hh hf he hi' (hu.1 y hy) (hpos y hy)).mpr (h y hy)

end RemovableSingularityLean.OneSidedCurvature
