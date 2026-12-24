/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Extension
public import RemovableSingularityLean.Foundations.Integrand
import RemovableSingularityLean.LocalGeometry.ChartDensity
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Components meeting a compact variation window

§1 and §8. A proper embedded surface may have
arbitrarily many components. A given compact window meets only finitely many.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Bundle Set Filter Manifold LocalGeometry
open scoped Topology ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  {S V K : Set N}

/-- The entire surface near a given point lies in its own component. -/
theorem surface_component_nhds (hs : embedded_surface S) {x : N} (hx : x ∈ S) :
    connectedComponentIn S x ∈ 𝓝[S] x := by
  let e := chartAt E3 x
  have hm : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas x
  have he := contMDiffOn_of_mem_maximalAtlas hm
  have hi := contMDiffOn_symm_of_mem_maximalAtlas hm
  have hx' : x ∈ e.source := mem_chart_source E3 x
  let A := e '' (S ∩ e.source)
  have hy : e x ∈ A := ⟨x, ⟨hx, hx'⟩, rfl⟩
  have hA : embedded_surface A := by
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    obtain ⟨f, hf⟩ := hs z hz
    have hg : defines_surface_at 2 f S (e.symm (e z)) := by rwa [e.left_inv hz']
    exact ⟨_, defines_surface_at_chart he hi (e.map_source hz') hg⟩
  have : LocallyConnectedSpace A := locallyConnectedSpace_gap_surface hA
  have hn : connectedComponentIn A (e x) ∈ 𝓝[A] (e x) := by
    have ht : (Subtype.val : A → E3) ⁻¹' connectedComponentIn A (e x) ∈ 𝓝 (⟨e x, hy⟩ : A) := by
      rw [connectedComponentIn_eq_image hy, Subtype.val_injective.preimage_image]
      exact isOpen_connectedComponent.mem_nhds mem_connectedComponent
    exact preimage_coe_mem_nhds_subtype.mp ht
  have hAt : A ⊆ e.target := (image_mono inter_subset_right).trans e.mapsTo.image_subset
  have hback : e.symm '' A ⊆ S := by
    rintro _ ⟨_, ⟨z, ⟨hz, hz'⟩, rfl⟩, rfl⟩
    rwa [e.left_inv hz']
  have hcomp := (e.symm.continuousOn.mono hAt).image_connectedComponentIn_subset hy
  rw [e.left_inv hx'] at hcomp
  obtain ⟨U, hu, hyU, hU⟩ := mem_nhdsWithin.mp hn
  have hpre := (e.continuousAt hx').preimage_mem_nhds (hu.mem_nhds hyU)
  refine mem_of_superset (inter_mem_nhdsWithin S (inter_mem (e.open_source.mem_nhds hx') hpre)) ?_
  rintro z ⟨hz, hz', hzt⟩
  exact connectedComponentIn_mono x hback (hcomp
    ⟨e z, hU ⟨hzt, ⟨z, ⟨hz, hz'⟩, rfl⟩⟩, e.left_inv hz'⟩)

/-- Count the global components that meet K, without any condition on its boundary. -/
theorem finite_components_meeting_compact (hs : embedded_surface S)
    (hp : proper_in S V) (hk : IsCompact K) (hv : K ⊆ V) :
    (connectedComponentIn S '' (S ∩ K)).Finite := by
  have hK := hp.isCompact_inter hk hv
  obtain ⟨I, _, hI⟩ := hK.elim_nhdsWithin_subcover (connectedComponentIn S)
    (fun x hx => nhdsWithin_mono x inter_subset_left (surface_component_nhds hs hx.1))
  refine (I.finite_toSet.image (connectedComponentIn S)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (hI hx)
  exact ⟨z, hz, connectedComponentIn_eq hzx⟩

end RemovableSingularityLean.RemovalCriteria
