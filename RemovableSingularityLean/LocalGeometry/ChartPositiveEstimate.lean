/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartStationary
public import RemovableSingularityLean.LocalGeometry.ChartBounds
public import RemovableSingularityLean.LocalGeometry.LogGapPositiveEstimate
public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# A uniform estimate on the positive locus in an ambient chart

§2. The graph and its normal displacement are
specified after the coordinate change. The stationarity inputs remain
Riemannian. The comparison sheet may be given only locally, so it can
depend on the point.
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

/-- Compact chart and interior margin first, then the stationary
surfaces, displacement and test. In particular the estimate does not
depend on the number of positive components. -/
theorem exists_chart_positive_estimate
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hG : elliptic_integrand G)
    (hk : IsCompact k) (hsub : k ⊆ e.target) (hρ : 0 < ρ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ ρ ∧ 0 < C ∧
    ∀ (B Ω : Set N) (S : Set E3) (d : E3 → E3),
      stationary G B Ω → S ⊆ e '' (B ∩ e.source) → (∀ p ∈ S, Ω ∈ 𝓝 (e.symm p)) →
      (∀ p ∈ S, ball p (2 * ρ) ⊆ k) → ContDiffOn ℝ 1 d S → (∀ p ∈ S, d p ≠ 0) →
      (∀ p ∈ S, ∃ f : E3 → ℝ, defines_surface_at 2 f S p ∧
        ∀ᶠ y in 𝓝[S] p, ∀ v, fderiv ℝ f y v = 0 → ⟪d y, v⟫ = 0) →
      (∀ p ∈ S, ∃ T Λ : Set N, stationary G T Λ ∧ Λ ∈ 𝓝 (e.symm (p + d p)) ∧
        ∀ᶠ y in 𝓝[S] p, y + d y ∈ e '' (T ∩ e.source)) →
      (∀ y ∈ S, ‖d y‖ * (1 + gapTangentialCurvature S d y) +
        ‖gapTangentialGradient S (NormedSpace.normalize (d y)) (fun z => ‖d z‖) y‖ ≤ ε) →
      ∀ φ : E3 → ℝ, (∃ J, LipschitzOnWith J φ S) → HasCompactSupport (S.domRestrict φ) →
        IntegrableOn (gapCutoffEnergy S d φ) S (surfaceMeasure E3) ∧
        IntegrableOn (gapLogEnergy S d φ) S (surfaceMeasure E3) ∧
        (∫ y in S, gapLogEnergy S d φ y ∂surfaceMeasure E3) ≤
          C * ∫ y in S, gapCutoffEnergy S d φ y ∂surfaceMeasure E3 := by
  have he' := contMDiffOn_of_mem_maximalAtlas he
  have hs' := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨m, L, hm, hL, hu⟩ := chartIntegrand_bounds he' hs' hG hk hsub
  obtain ⟨ε, hε, hερ, hε', hsmall⟩ := exists_gap_threshold hρ hm hL
  refine ⟨ε, gapAbsorption m L, hε, hερ, gapAbsorption_pos hm hL, ?_⟩
  rintro B Ω S d hB hS hΩ hball hd hp hf ht hb φ ⟨J, hφ⟩ hc
  have hs : embedded_surface S := fun p h => (hf p h).imp fun _ h' => h'.1
  refine gap_positive_estimate (G := chartIntegrand e G) (U := interior k)
    (chartIntegrand_smul e hG) isOpen_interior
    (fun _ ha _ hv => contDiffAt_chartIntegrand he' hs' hG (hsub (interior_subset ha)) hv)
    (fun y ha v hv => (hu y (interior_subset ha) v hv).2.1)
    (fun y ha v hv => (hu y (interior_subset ha) v hv).2.2)
    hm hL hε' hsmall hρ hερ (fun p h => interior_maximal (hball p h) isOpen_ball)
    (measurableSet_gap_surface hs) hd hp ?_ hb hφ hc
  intro p h
  obtain ⟨f, hf', hn⟩ := hf p h
  obtain ⟨T, Λ, hT, hΛ, hg⟩ := ht p h
  have hp' : p ∈ e.target := hsub (hball p h (mem_ball_self (by positivity)))
  have ht' : p + d p ∈ e.target := by
    obtain ⟨x, hx, heq⟩ := hg.self_of_nhdsWithin h
    exact heq ▸ e.map_source hx.2
  refine ⟨_, _, _, _, f, hS, hf', hn, hg, chart_stationary he hG hB,
    chart_stationary he hG hT, ?_, ?_⟩
  · rw [e.image_source_inter_eq']
    exact inter_mem (e.open_target.mem_nhds hp')
      ((e.continuousAt_symm hp').preimage_mem_nhds (hΩ p h))
  · rw [e.image_source_inter_eq']
    exact inter_mem (e.open_target.mem_nhds ht') ((e.continuousAt_symm ht').preimage_mem_nhds hΛ)

end RemovableSingularityLean.LocalGeometry
