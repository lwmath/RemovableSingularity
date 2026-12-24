/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapPositiveEstimate
public import RemovableSingularityLean.LocalGeometry.LogGapGeometricComponents

/-!
# Quantitative assembly in a Euclidean chart

§2. The numerical data are an interior radius and bounds on
the joint Euclidean derivatives and the transverse Hessian. They are
specified before the integrand, open chart, base and comparison sheets.
This is the uniform implication used after a coordinate change.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

/-- The constants work simultaneously for all integrands satisfying
the same numerical bounds, including across different surfaces. -/
theorem exists_gap_uniform_constants {ρ m L : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hL : 0 < L) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ ρ ∧ 0 < C ∧
    ∀ (G : Space × Space → ℝ) (V : Set Space),
      IsOpen V →
      (∀ y z : Space, ∀ t : ℝ, G (y, t • z) = |t| * G (y, z)) →
      (∀ y ∈ V, ∀ z : Space, z ≠ 0 → ContDiffAt ℝ 3 G (y, z)) →
      (∀ y ∈ V, ∀ n : Space, ‖n‖ = 1 →
        ‖fderiv ℝ G (y, n)‖ ≤ L ∧
        ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ G) (y, n)) ≤ L ∧
        ‖iteratedFDeriv ℝ 3 G (y, n)‖ ≤ L) →
      (∀ y ∈ V, ∀ n : Space, ‖n‖ = 1 → ∀ w : Space, ⟪n, w⟫ = 0 →
        m * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) (y, n) (0, w) (0, w)) →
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
  obtain ⟨ε, hε, hερ, hε', hsmall⟩ := exists_gap_threshold hρ hm hL
  refine ⟨ε, gapAbsorption m L, hε, hερ, gapAbsorption_pos hm hL, ?_⟩
  rintro G V hV hg hreg hunit hell U d S hball hd hn hcomp ht hb φ ⟨J, hφ⟩ hc
  obtain ⟨hf, hs⟩ := gap_positive_data hn hcomp hb
  have hS : embedded_surface S := fun p hp => (hf p hp).imp fun _ h => h.1
  refine gap_geometric_components hn hcomp hd.continuousOn (gapAbsorption_pos hm hL).le hφ hc ?_
  intro hφ' hc'
  refine (gap_positive_estimate (S := S) (d := d) hg hV hreg hunit hell hm hL hε' hsmall hρ hερ
    (fun p hp => hball p hp.1) (measurableSet_gap_surface hS) (hd.mono gapPositive_subset)
    (fun p hp => norm_pos_iff.mp hp.2) ?_ hs hφ' hc').2
  intro p hp
  obtain ⟨B, T, Ω, Λ, hB, hstat, hstat', hΩ, hΛ, hgraph⟩ := ht p hp
  obtain ⟨f, hf', hnormal⟩ := hf p hp
  exact ⟨B, T, Ω, Λ, f, gapPositive_subset.trans hB, hf', hnormal, hgraph,
    hstat, hstat', hΩ, hΛ⟩

end RemovableSingularityLean.LocalGeometry
