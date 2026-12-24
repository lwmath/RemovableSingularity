/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapMixedConstants
public import RemovableSingularityLean.LocalGeometry.LogGapVectorEstimate

/-!
# Logarithmic sheet-gap estimate

Local theorem for the Euclidean chart convention of §2 and the comparison of §2. The base is the open surface
patch U and d is its normal displacement. The regular base equations
encode the two-dimensional embedded geometry in this chart. The
quotient test uses the positive locus. The curvature on every
component, including coincident components, is that of the base.

The positive radius ρ fixes the interior margin 2ρ. The same parameter
l controls comparability, horizontal and vertical derivatives, and
transverse ellipticity. The proof does not need the value bounds.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- Logarithmic sheet-gap estimate. The constants are
uniform over integrands, surfaces, graph displacements and cutoffs
with the stated common bounds and margin. -/
theorem gaplemma {ρ l : ℝ} (hρ : 0 < ρ) (hl : 0 < l) (_hl₁ : l ≤ 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (G : Space × Space → ℝ) (V : Set Space),
      IsOpen V →
      (∀ y z : Space, ∀ t : ℝ, G (y, t • z) = |t| * G (y, z)) →
      (∀ y ∈ V, ∀ z : Space, z ≠ 0 → ContDiffAt ℝ 3 G (y, z)) →
      (∀ y ∈ V, ∀ n : Space, ‖n‖ = 1 →
        (l ≤ G (y, n) ∧ G (y, n) ≤ l⁻¹) ∧
        mixed_derivatives_bounded (N := Space) (fun u v => G (u, v)) y n l⁻¹ ∧
        ∀ w : Space, ⟪n, w⟫ = 0 →
          l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => G (y, z))) n w w) →
    ∀ (B Ω U : Set Space) (d : Space → Space),
      let h := fun y => ‖d y‖
      stationary (fun y v => G (y, v)) B Ω → U ⊆ B → (∀ p ∈ U, Ω ∈ 𝓝 p) →
      (∀ p ∈ U, ball p (2 * ρ) ⊆ V) → ContDiffOn ℝ 1 d U →
      (∀ p ∈ U, ∃ f : Space → ℝ, defines_surface_at 2 f U p ∧
        ∀ v, fderiv ℝ f p v = 0 → ⟪d p, v⟫ = 0) →
      (∀ x : U, (∀ y ∈ connectedComponent x, h y = 0) ∨ ∀ y ∈ connectedComponent x, 0 < h y) →
      (∀ p ∈ U, ∃ T Λ : Set Space, stationary (fun y v => G (y, v)) T Λ ∧
        Λ ∈ 𝓝 (p + d p) ∧ ∀ᶠ y in 𝓝[U] p, y + d y ∈ T) →
      (∀ y ∈ U, h y * (1 + gapBaseCurvature U y) + ‖gapBaseGradient U h y‖ ≤ ε) →
      ∀ φ : Space → ℝ, (∃ J, LipschitzOnWith J φ U) → HasCompactSupport (U.domRestrict φ) →
        let D := fun y => ‖gapBaseGradient U φ y‖ ^ 2 + (1 + gapBaseCurvature U y ^ 2) * φ y ^ 2
        let W := fun y => φ y ^ 2 * ‖gapLogGradient U d y‖ ^ 2
        IntegrableOn D U (surfaceMeasure Space) ∧ IntegrableOn W U (surfaceMeasure Space) ∧
        (∫ y in U, W y ∂surfaceMeasure Space) ≤ C * ∫ y in U, D y ∂surfaceMeasure Space := by
  obtain ⟨ε, C, hε, _, hC, hbound⟩ := exists_gap_mixed_constants hρ hl
  refine ⟨ε, C, hε, hC, ?_⟩
  intro G V hv hg hreg hu B Ω U d h hB hsub hΩ hball hd hn hcomp ht hb φ hφ hc
  refine gap_vector_estimate hn hcomp hd.continuousOn ?_
  refine hbound G V hv hg hreg (fun y hy n hunit => (hu y hy n hunit).2) U d hball hd hn
    hcomp ?_ ?_ φ hφ hc
  · intro p hp
    obtain ⟨T, Λ, hT, hΛ, hgraph⟩ := ht p hp.1
    exact ⟨B, T, Ω, Λ, hsub, hB, hT, hΩ p hp.1, hΛ,
      hgraph.filter_mono (nhdsWithin_mono p gapPositive_subset)⟩
  · intro y hy
    rw [(gap_field_identities hn hcomp hd.continuousOn hy).1]
    exact hb y hy

end RemovableSingularityLean.LocalGeometry
