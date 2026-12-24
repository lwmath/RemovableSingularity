/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapComponents
import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceChart

/-!
# Topology of the comparison domain

§2. The images of small closed disks form
preconnected compact neighborhoods in a regular surface. This gives
local connectedness and a countable compact cover. On the positive
components, the original local equations still define the surface.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {U : Set Space}

private theorem exists_compact_preconnected_surface_nhds (hU : embedded_surface U)
    (x : U) {V : Set U} (hV : V ∈ 𝓝 x) :
    ∃ K ∈ 𝓝 x, K ⊆ V ∧ IsCompact K ∧ IsPreconnected K := by
  obtain ⟨O, hO, hOV⟩ := (mem_nhds_subtype U x V).mp hV
  obtain ⟨f, hf⟩ := hU x x.property
  obtain ⟨X, s, _, hs, hs₀, hX₀, hc, _, hX, _, _, hcov⟩ :=
    exists_gap_surface_chart hf x.property
  have hs' := hs.mem_nhds hs₀
  have ht := hc.continuousOn.continuousAt hs'
  have hpre : X ⁻¹' O ∈ 𝓝 0 := ht.preimage_mem_nhds (by rwa [hX₀])
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hs' hpre)
  let D := closedBall (0 : Plane) r
  have hc' : ContinuousOn X D := hc.continuousOn.mono (hball.trans inter_subset_left)
  have he : (Subtype.val : U → Space) '' (Subtype.val ⁻¹' (X '' D)) = X '' D := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨X a, hX (hball ha).1⟩, rfl⟩
  refine ⟨Subtype.val ⁻¹' (X '' D), preimage_coe_mem_nhds_subtype.mpr
    (hcov D (closedBall_mem_nhds _ hr)), ?_, ?_, ?_⟩
  · apply Subset.trans _ hOV
    exact preimage_mono (image_subset_iff.mpr (hball.trans inter_subset_right))
  · rw [Subtype.isCompact_iff, he]
    exact (isCompact_closedBall _ _).image_of_continuousOn hc'
  · rw [← IsInducing.subtypeVal.isPreconnected_image, he]
    exact (convex_closedBall _ _).isPreconnected.image X hc'

/-- The comparison surface has a basis of preconnected neighborhoods. -/
theorem locallyConnectedSpace_gap_surface (hU : embedded_surface U) :
    LocallyConnectedSpace U := by
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun x V hV => ?_
  obtain ⟨K, hK, hKV, _, hconn⟩ := exists_compact_preconnected_surface_nhds hU x hV
  exact ⟨K, hK, hconn, hKV⟩

/-- Each surface neighborhood contains a compact surface neighborhood. -/
theorem locallyCompactSpace_gap_surface (hU : embedded_surface U) : LocallyCompactSpace U := by
  refine ⟨fun x V hV => ?_⟩
  obtain ⟨K, hK, hKV, hc, _⟩ := exists_compact_preconnected_surface_nhds hU x hV
  exact ⟨K, hK, hKV, hc⟩

/-- Local compactness and second countability give a countable union of
compact subsets of the ambient Euclidean space. -/
theorem measurableSet_gap_surface (hU : embedded_surface U) : MeasurableSet U := by
  let := locallyCompactSpace_gap_surface hU
  obtain ⟨K, hK, hcov⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : SigmaCompactSpace U)
  rw [← hcov]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- Restricting to positive components preserves the regular local equations. -/
theorem embedded_surface_gapPositive {d : Space → Space} (hU : embedded_surface U)
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖) :
    embedded_surface (gapPositive U d) := by
  let := locallyConnectedSpace_gap_surface hU
  intro y hy
  obtain ⟨f, hf⟩ := hU y hy.1
  exact ⟨f, hf.congr (gapPositive_eventuallyEq hcomp hy).symm⟩

end RemovableSingularityLean.LocalGeometry
