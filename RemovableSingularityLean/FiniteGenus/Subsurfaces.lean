/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.Foundations.Extension
public import RemovableSingularityLean.Foundations.Genus

/-!
# Compact components of the annular cuts

§3. A regular annular truncation may have several components.
Each component is a compact subsurface. Hence one can localize the paths
and thin collars on a single component. For compact superlevels the
original genus hypothesis bounds the sum over all their components.
-/

public section

open Set Metric Topology

namespace RemovableSingularityLean.FiniteGenus

variable {N : Type*} [TopologicalSpace N] [T2Space N] {D S K : Set N}

/-- Identify the components of a compact cut as subsurfaces in the
original genus definition. Only the cut is required to be compact. -/
theorem compact_subsurface_of_component (hs : D ⊆ S) (hc : IsCompact D)
    (ht : Nonempty (ChartedSpace (EuclideanHalfSpace 2) D)) (x : D) :
    compact_subsurface (Subtype.val '' connectedComponent x) S := by
  let : ChartedSpace (EuclideanHalfSpace 2) D := ht.some
  have : LocallyConnectedSpace D := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) D
  have : CompactSpace D := isCompact_iff_compactSpace.mp hc
  let C := Subtype.val '' connectedComponent x
  have hd : C ⊆ D := image_subset_iff.mpr (fun z _ => z.property)
  have he : range (inclusion hd) = connectedComponent x := by
    rw [range_inclusion]
    ext y
    exact ⟨fun ⟨z, hz, h⟩ => (Subtype.ext h : z = y) ▸ hz, fun h => ⟨y, h, rfl⟩⟩
  have ho : IsOpenEmbedding (inclusion hd) :=
    ⟨IsEmbedding.inclusion hd, he.symm ▸ isOpen_connectedComponent⟩
  have : Nonempty C := ⟨⟨x, x, mem_connectedComponent, rfl⟩⟩
  let : ChartedSpace D C := ho.singletonChartedSpace
  exact ⟨hd.trans hs, isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn, inferInstance,
    ⟨ChartedSpace.comp (EuclideanHalfSpace 2) D C⟩⟩

/-- A connected compact set in a regular annulus needs just one of
its components. -/
theorem subsurface_in_cut (hs : D ⊆ S) (hc : IsCompact D)
    (ht : Nonempty (ChartedSpace (EuclideanHalfSpace 2) D))
    (hk : K ⊆ D) (hh : IsConnected K) :
    ∃ C, compact_subsurface C S ∧ K ⊆ C := by
  obtain ⟨x, hx⟩ := hh.nonempty
  refine ⟨connectedComponentIn D x, ?_, hh.isPreconnected.subset_connectedComponentIn hx hk⟩
  rw [connectedComponentIn_eq_image (hk hx)]
  exact compact_subsurface_of_component hs hc ht _

/-- Each component is counted once, including when the cut is empty. -/
@[expose] def cut_piece (D : Set N) (j : ConnectedComponents D) : Set N :=
  Subtype.val '' ((ConnectedComponents.mk : D → ConnectedComponents D) ⁻¹' {j})

/-- The cut genera of *all* components of a compact cut have bounded sum.
The statement includes the finiteness of the component index type. -/
theorem genus_of_compact_cut {g₀ : ℕ} (hg : genus_sum_le S g₀)
    (hs : D ⊆ S) (hc : IsCompact D)
    (ht : Nonempty (ChartedSpace (EuclideanHalfSpace 2) D)) :
    ∃ (_ : Fintype (ConnectedComponents D)) (g : ConnectedComponents D → ℕ),
      (∀ j, is_cut_genus (cut_piece D j) (g j)) ∧ ∑ j, g j ≤ g₀ := by
  classical
  let : ChartedSpace (EuclideanHalfSpace 2) D := ht.some
  have : LocallyConnectedSpace D := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) D
  have : CompactSpace D := isCompact_iff_compactSpace.mp hc
  let _ := Fintype.ofFinite (ConnectedComponents D)
  have hC (j) : compact_subsurface (cut_piece D j) S := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe j
    rw [cut_piece, connectedComponents_preimage_singleton]
    exact compact_subsurface_of_component hs hc ht x
  have hd : Pairwise fun i j => Disjoint (cut_piece D i) (cut_piece D j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have h : y = x := Subtype.ext he
    subst y
    exact hij ((mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy))
  choose g h using fun j => (hg.exists_cut_genus (hC j)).exists
  exact ⟨inferInstance, g, h, hg.sum_le _ g hC hd (fun j => (h j).1)⟩

/-- Take the inner radius below the minimum distance on K, then use
properness and the regular annular chart structure to produce a compact
connected subsurface. There is no assumption of a connected truncation. -/
theorem annular_subsurface_exhaustion {X : Type*} [MetricSpace X] [ProperSpace X]
    {M : Set X} {p : X} {R ρ : ℝ} (h : proper_in M (ball p ρ \ {p})) (hR : R < ρ)
    (hreg : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2)
        (M ∩ (closedBall p R \ ball p r) : Set X))) :
    ∀ K ⊆ M ∩ closedBall p R, IsCompact K → IsConnected K →
      ∃ C, compact_subsurface C (M ∩ closedBall p R) ∧ K ⊆ C := by
  intro K hk hc hh
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hh.nonempty
    (continuous_id.dist (continuous_const (y := p))).continuousOn
  have hx' : x ≠ p := (h.1 (hk hx).1).2
  obtain ⟨r, hr, hxr, hchart⟩ := hreg _ (dist_pos.mpr hx')
  refine subsurface_in_cut (D := M ∩ (closedBall p R \ ball p r)) (fun _ hz => ⟨hz.1, hz.2.1⟩)
    (h.isCompact_inter_annulus hr hR) hchart ?_ hh
  intro y hy
  exact ⟨(hk hy).1, (hk hy).2, fun hball =>
    (hxr.trans_le (hmin hy)).not_ge (mem_ball.mp hball).le⟩

end RemovableSingularityLean.FiniteGenus
