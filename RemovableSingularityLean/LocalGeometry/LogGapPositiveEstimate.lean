/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceMember
public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceAbsorption
public import RemovableSingularityLean.LocalGeometry.LogGapPatchEstimate

/-!
# Integrating over all positive components

§2 on the positive locus. The base and comparison surfaces
used to supply the local stationarity equations may vary with the point.
Their chart bounds must be uniform. No single global parametrization or
uniform tubular neighborhood is assumed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {S U : Set Space}
  {d : Space → Space} {G : Space × Space → ℝ} {m L ε ρ : ℝ}

/-- A single integral estimate, with the original surface measure and
no contribution from derivatives of a partition of unity. -/
theorem gap_positive_estimate
    (hg : ∀ (y v : Space) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hU : IsOpen U)
    (hreg : ∀ y ∈ U, ∀ r : Space, r ≠ 0 → ContDiffAt ℝ 3 G (y, r))
    (hunit : ∀ y ∈ U, ∀ r : Space, ‖r‖ = 1 → ‖fderiv ℝ G (y, r)‖ ≤ L ∧
      ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ G) (y, r)) ≤ L ∧
      ‖iteratedFDeriv ℝ 3 G (y, r)‖ ≤ L)
    (hell : ∀ y ∈ U, ∀ r : Space, ‖r‖ = 1 → ∀ u : Space, ⟪r, u⟫ = 0 →
      m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) (y, r) (0, u) (0, u))
    (hm : 0 < m) (hL : 0 < L)
    (hε' : ε ≤ 1 / 10) (hε : 16 * L * (5 * ε) ≤ m / 2)
    (hρ : 0 < ρ) (hερ : ε ≤ ρ) (hball : ∀ p ∈ S, ball p (2 * ρ) ⊆ U)
    (hs : MeasurableSet S) (hd : ContDiffOn ℝ 1 d S) (hp : ∀ y ∈ S, d y ≠ 0)
    (hloc : ∀ p ∈ S, ∃ (B T Ω Λ : Set Space) (f : Space → ℝ), S ⊆ B ∧
      defines_surface_at 2 f S p ∧
      (∀ᶠ y in 𝓝[S] p, ∀ v, fderiv ℝ f y v = 0 → ⟪d y, v⟫ = 0) ∧
      (∀ᶠ y in 𝓝[S] p, y + d y ∈ T) ∧
      stationary (fun y v => G (y, v)) B Ω ∧ stationary (fun y v => G (y, v)) T Λ ∧
      Ω ∈ 𝓝 p ∧ Λ ∈ 𝓝 (p + d p))
    (hb : ∀ y ∈ S, ‖d y‖ * (1 + gapTangentialCurvature S d y) +
      ‖gapTangentialGradient S (NormedSpace.normalize (d y)) (fun z => ‖d z‖) y‖ ≤ ε)
    {K : ℝ≥0} {φ : Space → ℝ} (hφ : LipschitzOnWith K φ S)
    (hc : HasCompactSupport (S.domRestrict φ)) :
    IntegrableOn (gapCutoffEnergy S d φ) S (surfaceMeasure Space) ∧
    IntegrableOn (gapLogEnergy S d φ) S (surfaceMeasure Space) ∧
    (∫ y in S, gapLogEnergy S d φ y ∂surfaceMeasure Space) ≤
      gapAbsorption m L * ∫ y in S, gapCutoffEnergy S d φ y ∂surfaceMeasure Space := by
  classical
  choose B T Ω Λ f hsub hf hn ht hB hT hΩ hΛ using fun p : S => hloc p p.property
  have H (p : S) := exists_gap_surface_member (hB p) (hT p) hg hU hreg hunit hell hm hL
    hε' hε hρ hερ (hball p p.property) (hsub p) (hf p) p.property (hd p p.property)
    (hp p p.property) (hn p) (ht p) (hΩ p) (hΛ p) hb
  have hlip : LocallyLipschitzOn S (fun y => ‖d y‖) :=
    fun p h => (H ⟨p, h⟩).1
  obtain ⟨hqc, J, hq⟩ := gap_test_admissible (s := S) (Subset.refl S)
    (by rw [sdiff_self]; exact isOpen_empty) hφ hc hlip (fun y hy => norm_pos_iff.mpr (hp y hy))
  choose O ho hO hweak hsum hlocal using fun p => (H p).2
  have hcov : S ⊆ ⋃ j, O j := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hO ⟨y, hy⟩⟩
  have hv := gap_surface_glue (d := d) (F := gapSurfaceVariation G S d) ho hcov hweak
    (fun u η ψ hη hψ heq => ae_restrict_of_open_cover ho hcov
      (fun j => hsum j u η ψ hη hψ heq)) hq hqc
  have hi := integrableOn_gap_surface_of_cover hs ho hcov hc
    (fun j => (hlocal j φ ⟨K, hφ⟩).1)
  exact ⟨hi.2, hi.1, gap_surface_absorption (m := m / 8) (L := 1024 * L) (G := G)
    (by positivity) hi hv (ae_restrict_of_open_cover ho hcov
      (fun j => (hlocal j φ ⟨K, hφ⟩).2))⟩

end RemovableSingularityLean.LocalGeometry
