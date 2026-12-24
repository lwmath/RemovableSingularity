/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapUniformConstants
public import RemovableSingularityLean.LocalGeometry.LogGapMixedSymmetry
public import RemovableSingularityLean.LocalGeometry.ChartHorizontalReverse
import RemovableSingularityLean.LocalGeometry.ChartHessian

/-!
# Common constants from the horizontal and vertical bounds

§1 and §2. The position and normal variables here
belong to Euclidean space. Pass from the nine independently tested
mixed derivatives to joint operator norms, and restrict the joint
Hessian to its vertical slots.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

/-- Only the common ellipticity bound and interior margin enter the
choice of constants. The order-zero value bounds are unnecessary here. -/
theorem exists_gap_mixed_constants {ρ l : ℝ} (hρ : 0 < ρ) (hl : 0 < l) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ ρ ∧ 0 < C ∧
    ∀ (G : Space × Space → ℝ) (V : Set Space),
      IsOpen V →
      (∀ y z : Space, ∀ t : ℝ, G (y, t • z) = |t| * G (y, z)) →
      (∀ y ∈ V, ∀ z : Space, z ≠ 0 → ContDiffAt ℝ 3 G (y, z)) →
      (∀ y ∈ V, ∀ n : Space, ‖n‖ = 1 →
        mixed_derivatives_bounded (N := Space) (fun u v => G (u, v)) y n l⁻¹ ∧
        ∀ w : Space, ⟪n, w⟫ = 0 →
          l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => G (y, z))) n w w) →
    ∀ (U : Set Space) (d : Space → Space),
      let S := gapPositive U d
      (∀ p ∈ U, ball p (2 * ρ) ⊆ V) → ContDiffOn ℝ 1 d U →
      (∀ p ∈ U, ∃ f : Space → ℝ, defines_surface_at 2 f U p ∧
        ∀ v, fderiv ℝ f p v = 0 → ⟪d p, v⟫ = 0) →
      (∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨ ∀ y ∈ connectedComponent x, 0 < ‖d y‖) →
      (∀ p ∈ S, ∃ B T Ω Λ : Set Space, U ⊆ B ∧
        stationary (fun y v => G (y, v)) B Ω ∧ stationary (fun y v => G (y, v)) T Λ ∧
        Ω ∈ 𝓝 p ∧ Λ ∈ 𝓝 (p + d p) ∧ ∀ᶠ y in 𝓝[S] p, y + d y ∈ T) →
      (∀ y ∈ U, ‖d y‖ * (1 + gapTangentialCurvature U d y) +
        ‖gapTangentialGradient U (NormedSpace.normalize (d y)) (fun z => ‖d z‖) y‖ ≤ ε) →
      ∀ φ : Space → ℝ, (∃ J, LipschitzOnWith J φ U) → HasCompactSupport (U.domRestrict φ) →
        IntegrableOn (gapGeometricEnergy U φ) U (surfaceMeasure Space) ∧
        IntegrableOn (S.indicator (gapLogEnergy S d φ)) U (surfaceMeasure Space) ∧
        (∫ y in U, S.indicator (gapLogEnergy S d φ) y ∂surfaceMeasure Space) ≤
          C * ∫ y in U, gapGeometricEnergy U φ y ∂surfaceMeasure Space := by
  obtain ⟨ε, C, hε, hερ, hC, h⟩ :=
    exists_gap_uniform_constants hρ hl (show 0 < 8 * l⁻¹ by positivity)
  refine ⟨ε, C, hε, hερ, hC, ?_⟩
  intro G V hv hg hreg hu
  refine h G V hv hg hreg ?_ ?_
  · intro y hy n hn
    have hc := hreg y hy n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
    exact gap_joint_bounds_of_ordered_mixed hc (inv_nonneg.mpr hl.le)
      (ordered_mixed_of_mixed_derivatives_bounded hc (hu y hy n hn).1)
  · intro y hy n hn w hw
    have hc := hreg y hy n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
    rw [← chart_vertical_hessian (hc.of_le (by decide))]
    exact (hu y hy n hn).2 w hw

end RemovableSingularityLean.LocalGeometry
