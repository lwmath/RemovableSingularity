/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartPositiveEstimate
public import RemovableSingularityLean.LocalGeometry.LogGapGeometricComponents

/-!
# Chart comparison including coincident components

Implementation of the surface assembly in §2, using the
coordinate convention of §2. The local stationarity input
for comparison sheets is used only at positive heights. The right-hand
energy always uses the geometry of the base.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter Manifold MeasureTheory Metric
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {k : Set E3} {ρ : ℝ}

/-- The two integrability conclusions and the estimate on the whole
base. Constants are chosen on the compact ambient chart, before any
surface, displacement or cutoff. -/
theorem exists_chart_component_estimate
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hG : elliptic_integrand G)
    (hk : IsCompact k) (hsub : k ⊆ e.target) (hρ : 0 < ρ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ ρ ∧ 0 < C ∧
    ∀ (B Ω : Set N) (U : Set E3) (d : E3 → E3),
      let S := gapPositive U d
      stationary G B Ω → U ⊆ e '' (B ∩ e.source) → (∀ p ∈ U, Ω ∈ 𝓝 (e.symm p)) →
      (∀ p ∈ U, ball p (2 * ρ) ⊆ k) → ContDiffOn ℝ 1 d U →
      (∀ p ∈ U, ∃ f : E3 → ℝ, defines_surface_at 2 f U p ∧
        ∀ v, fderiv ℝ f p v = 0 → ⟪d p, v⟫ = 0) →
      (∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨ ∀ y ∈ connectedComponent x, 0 < ‖d y‖) →
      (∀ p ∈ S, ∃ T Λ : Set N, stationary G T Λ ∧ Λ ∈ 𝓝 (e.symm (p + d p)) ∧
        ∀ᶠ y in 𝓝[S] p, y + d y ∈ e '' (T ∩ e.source)) →
      (∀ y ∈ U, ‖d y‖ * (1 + gapTangentialCurvature U d y) +
        ‖gapTangentialGradient U (NormedSpace.normalize (d y)) (fun z => ‖d z‖) y‖ ≤ ε) →
      ∀ φ : E3 → ℝ, (∃ J, LipschitzOnWith J φ U) → HasCompactSupport (U.domRestrict φ) →
        IntegrableOn (gapGeometricEnergy U φ) U (surfaceMeasure E3) ∧
        IntegrableOn (S.indicator (gapLogEnergy S d φ)) U (surfaceMeasure E3) ∧
        (∫ y in U, S.indicator (gapLogEnergy S d φ) y ∂surfaceMeasure E3) ≤
          C * ∫ y in U, gapGeometricEnergy U φ y ∂surfaceMeasure E3 := by
  obtain ⟨ε, C, hε, hερ, hC, hpos⟩ := exists_chart_positive_estimate he hG hk hsub hρ
  refine ⟨ε, C, hε, hερ, hC, ?_⟩
  rintro B Ω U d S hB hU hΩ hball hd hn hcomp ht hb φ ⟨J, hφ⟩ hc
  obtain ⟨hf, hs⟩ := gap_positive_data hn hcomp hb
  refine gap_geometric_components hn hcomp hd.continuousOn hC.le hφ hc ?_
  intro hφ' hc'
  exact (hpos B Ω S d hB (gapPositive_subset.trans hU)
    (fun p hp => hΩ p hp.1) (fun p hp => hball p hp.1) (hd.mono gapPositive_subset)
    (fun p hp => norm_pos_iff.mp hp.2) hf ht hs φ ⟨J, hφ'⟩ hc').2

end RemovableSingularityLean.LocalGeometry
