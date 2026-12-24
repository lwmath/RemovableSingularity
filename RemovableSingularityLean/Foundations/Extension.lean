/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace

/-!
# Proper inclusion and extension at the puncture

For the surfaces of §1, properness can be tested on the inclusion into the
punctured open set. This gives compact surface pieces in the closed annuli of §3. For the disk argument of §2 we also need compact inverse images
of individual connected components. The local embeddedness conclusion of §3
suffices for embeddedness throughout the original open set, even when the surface
is disconnected.
-/

public section

open Set Topology Filter

namespace RemovableSingularityLean

section Properness

variable {X : Type*} [TopologicalSpace X] {S U V K : Set X}

/-- Relative closedness in the ambient space agrees with closedness in the subtype. -/
theorem proper_in_iff_isClosed (h : S ⊆ U) :
    proper_in S U ↔ IsClosed ((Subtype.val : U → X) ⁻¹' S) := by
  rw [IsInducing.subtypeVal.isClosed_iff', Subtype.image_preimage_val,
    inter_eq_self_of_subset_right h]
  exact ⟨fun hs x hx => hs.2 ⟨hx, x.property⟩,
    fun hc => ⟨h, fun x hx => hc ⟨x, hx.2⟩ hx.1⟩⟩

/-- The witness gives both containment and the map between the actual subspaces. -/
theorem proper_in_iff_isProperMap :
    proper_in S U ↔ ∃ h : S ⊆ U, IsProperMap (Set.inclusion h) := by
  constructor
  · intro hs
    exact ⟨hs.1, (IsClosedEmbedding.inclusion hs.1
      ((proper_in_iff_isClosed hs.1).mp hs)).isProperMap⟩
  · rintro ⟨h, hp⟩
    apply (proper_in_iff_isClosed h).mpr
    have hc := hp.isClosed_range
    rw [Set.range_inclusion] at hc
    exact hc

/-- A restriction to any smaller ambient set is proper there. -/
theorem proper_in.inter (h : proper_in S U) (hv : V ⊆ U) : proper_in (S ∩ V) V := by
  refine ⟨inter_subset_right, fun x hx => ⟨h.2 ⟨?_, hv hx.2⟩, hx.2⟩⟩
  exact closure_mono inter_subset_left hx.1

/-- Localize in the smaller set while keeping the puncture in the excluded set. -/
theorem proper_in.inter_punctured {p : X} (h : proper_in S (U \ {p})) (hv : V ⊆ U) :
    proper_in (S ∩ V) (V \ {p}) := by
  have he : S ∩ V = S ∩ (V \ {p}) :=
    Subset.antisymm (fun _ hx => ⟨hx.1, hx.2, (h.1 hx.1).2⟩) (fun _ hx => ⟨hx.1, hx.2.1⟩)
  rw [he]
  exact h.inter (sdiff_subset_sdiff_left hv)

/-- Each component remains proper, regardless of the total number of components. -/
theorem proper_in.component {x : X} (h : proper_in S U) (hx : x ∈ S) :
    proper_in (connectedComponentIn S x) U := by
  have hs := connectedComponentIn_subset S x
  have hc : proper_in (connectedComponentIn S x) S := by
    rw [proper_in_iff_isClosed hs, connectedComponentIn_eq_image hx,
      Subtype.val_injective.preimage_image]
    exact isClosed_connectedComponent
  exact ⟨hs.trans h.1, fun _ hy => hc.2 ⟨hy.1, h.2 ⟨closure_mono hs hy.1, hy.2⟩⟩⟩

/-- Apply this to a component and a spanning disk in the punctured ball at §2.
Only continuity on the compact parameter domain is needed for compactness. -/
theorem proper_in.isCompact_preimage_inter {Y : Type*} [TopologicalSpace Y]
    {D : Set Y} {f : Y → X} (h : proper_in S U) (hd : IsCompact D)
    (hf : ContinuousOn f D) (hu : MapsTo f D U) : IsCompact (f ⁻¹' S ∩ D) := by
  have he : f ⁻¹' S ∩ D = f ⁻¹' closure S ∩ D :=
    Subset.antisymm (fun _ hx => ⟨subset_closure hx.1, hx.2⟩)
      (fun _ hx => ⟨h.2 ⟨hx.1, hu hx.2⟩, hx.2⟩)
  obtain ⟨C, hc, hC⟩ := continuousOn_iff_isClosed.mp hf _ (isClosed_closure (s := S))
  rw [he, hC]
  exact hd.inter_left hc

/-- A compact window contained in the domain cuts out a compact surface piece. -/
theorem proper_in.isCompact_inter (h : proper_in S U) (hk : IsCompact K) (hu : K ⊆ U) :
    IsCompact (S ∩ K) :=
  h.isCompact_preimage_inter (f := id) hk continuousOn_id (fun _ hx => hu hx)

/-- The compact-window criterion also suffices in metrizable or locally compact
Hausdorff domains, including the punctured domains of both theorems. -/
theorem proper_in_iff_isCompact_inter [T2Space X] [CompactlyCoherentSpace U] :
    proper_in S U ↔ S ⊆ U ∧ ∀ K ⊆ U, IsCompact K → IsCompact (S ∩ K) := by
  refine ⟨fun hs => ⟨hs.1, fun _ hu hk => hs.isCompact_inter hk hu⟩, ?_⟩
  rintro ⟨h, hc⟩
  rw [proper_in_iff_isClosed h, CompactlyCoherentSpace.isClosed_iff]
  intro K hk
  let i : K → X := fun x => x.val.val
  have hi : Continuous i := continuous_subtype_val.comp continuous_subtype_val
  have he : i ⁻¹' (S ∩ (Subtype.val '' K)) = i ⁻¹' S :=
    Subset.antisymm (fun _ hx => hx.1) (fun x hx => ⟨hx, x.val, x.property, rfl⟩)
  have hu : Subtype.val '' K ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  exact he ▸ (hc _ hu (hk.image continuous_subtype_val)).isClosed.preimage hi

end Properness

/-- The compactness step for a closed annulus in a punctured ball (§3).
Finiteness of its area additionally requires local area bounds. -/
theorem proper_in.isCompact_inter_annulus {X : Type*} [MetricSpace X] [ProperSpace X]
    {S : Set X} {p : X} {r R ρ : ℝ} (h : proper_in S (Metric.ball p ρ \ {p}))
    (hr : 0 < r) (hR : R < ρ) :
    IsCompact (S ∩ (Metric.closedBall p R \ Metric.ball p r)) := by
  apply h.isCompact_inter ((isCompact_closedBall _ _).diff Metric.isOpen_ball)
  rintro x ⟨hx, hn⟩
  refine ⟨Metric.closedBall_subset_ball hR hx, ?_⟩
  rintro rfl
  exact hn (Metric.mem_ball_self hr)

section Extension

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E N] {S U V : Set N} {p : N}

/-- The same regular equation defines either of two sets agreeing near the point. -/
theorem defines_surface_at.congr {k : ℕ} {f : N → ℝ} (h : defines_surface_at k f S p)
    (he : S =ᶠ[𝓝 p] V) : defines_surface_at k f V p := by
  refine ⟨h.1, h.2.1, ?_⟩
  filter_upwards [h.2.2, he.mem_iff] with y hy hey
  exact hey.symm.trans hy

/-- After adjoining the puncture, only its own regular equation remains to be checked. -/
theorem embedded_surface.insert_iff (hs : embedded_surface S) :
    embedded_surface (insert p S) ↔ ∃ f : N → ℝ, defines_surface_at 2 f (insert p S) p := by
  refine ⟨fun h => h p (mem_insert _ _), ?_⟩
  intro hp x hx
  by_cases he : x = p
  · exact he.symm ▸ hp
  obtain ⟨f, hf⟩ := hs x (Or.resolve_left hx he)
  refine ⟨f, hf.congr (eventuallyEqSet_iff.mpr ?_)⟩
  filter_upwards [isOpen_compl_singleton.mem_nhds he] with y hy
  exact ⟨Or.inr, fun h => Or.resolve_left h hy⟩

/-- The embeddedness conclusion of either root is equivalent to embeddedness of
the extension from §3 on any open neighborhood of the puncture. -/
theorem embedded_surface.closure_inter_iff (hs : embedded_surface S)
    (h : proper_in S (U \ {p})) (hp : p ∈ U) (ha : p ∈ closure S)
    (hv : IsOpen V) (hpv : p ∈ V) :
    embedded_surface (closure S ∩ U) ↔ embedded_surface (insert p S ∩ V) := by
  rw [closure_inter_eq_insert h hp ha]
  refine ⟨fun he => he.inter_open hv, fun he => hs.insert_iff.mpr ?_⟩
  obtain ⟨f, hf⟩ := he p ⟨mem_insert _ _, hpv⟩
  refine ⟨f, hf.congr (inter_eventuallyEqSet_left.mpr ?_)⟩
  filter_upwards [hv.mem_nhds hpv] with y hy
  exact fun _ => hy

/-- Shrinking the ambient open set before taking the relative closure gives the
same embeddedness test. This uses properness of the entire restricted surface. -/
theorem embedded_surface.closure_inter_iff_restrict (hs : embedded_surface S)
    (h : proper_in S (U \ {p})) (ha : p ∈ closure S)
    (hv : IsOpen V) (hpv : p ∈ V) (hu : V ⊆ U) :
    embedded_surface (closure S ∩ U) ↔ embedded_surface (closure (S ∩ V) ∩ V) := by
  rw [hs.closure_inter_iff h (hu hpv) ha hv hpv, insert_inter_of_mem hpv,
    closure_inter_eq_insert (h.inter_punctured hu) hpv (hv.closure_inter ⟨ha, hpv⟩)]

end Extension

end RemovableSingularityLean
