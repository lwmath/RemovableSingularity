/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeCenterBounds
public import RemovableSingularityLean.OneSidedCurvature.MassStationary
import RemovableSingularityLean.IntrinsicFlux.FluxPatchModulus

/-!
# Uniform curvature persistence inside a selected ball

§4. Apply the normalized graph modulus to the common
bounds on the two coefficients and use the same intrinsic core
radius throughout the family.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "W" => Set.prod K
  (closedBall (0 : E3) 2 ⊓ Set.ofPred (fun z : E3 => 1 ≤ ‖z‖))

theorem tube_center_core {l R : ℝ} (hl : 0 < l) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
      tubeChordBounds F R →
      ∀ {S K₀ : Set E3} {p : E3},
        let Q := gapBaseCurvature S p
        embedded_surface S → massStationary F S → p ∈ S → ‖p‖ < 1 / 4 → 4 < Q →
        IsCompact K₀ → K₀ ⊆ S →
        (∀ x ∈ S, intrinsicEDist S p x ≤ ENNReal.ofReal (1 / (8 * Q)) →
          x ∈ K₀ ∧ gapBaseCurvature S x ≤ 2 * Q) →
        ∀ x ∈ S, intrinsicEDist S p x ≤ ENNReal.ofReal (c / Q) →
          Q / 2 ≤ gapBaseCurvature S x := by
  obtain ⟨C,_,hmod⟩ := IntrinsicFlux.flux_patch_modulus hl (le_max_left 1 (4 * (48 * R)))
  obtain ⟨c,hc,hc',hcore⟩ := mass_core_of_modulus C
  refine ⟨c,hc,hc',?_⟩
  intro F hb hh hf hell hjet
  obtain ⟨hsize,hlip⟩ := tube_center_bounds hR hh hf hjet
  exact hcore hl hb hh hf (hmod hh hf hsize hlip hell)

end RemovableSingularityLean.OneSidedCurvature
