/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.Regions

/-!
# Boundary components of a compact superlevel

§3. The components meeting the original boundary each carry a
maximum along that boundary. Only the other components need to be counted
by the interior level circles.
-/

public section

open Set Filter Topology

namespace RemovableSingularityLean.FiniteGenus

variable {X ι : Type*} [TopologicalSpace X] {u : X → ℝ} {Γ V B : Set X} {t : ℝ}

/-- The part of one component of the new boundary lying on Γ has
a point of maximal height. That point is a local maximum on Γ since
nearby points of Γ outside the new boundary have height below t. -/
theorem boundary_component_maximum [LocallyConnectedSpace V] (hc : IsCompact V)
    (hu : Continuous u) (hΓ : IsClosed Γ)
    (htrace : ∀ z ∈ Γ, z ∈ V ↔ t ≤ u z) {x : X} (hx : x ∈ V)
    (hmeet : (connectedComponentIn V x ∩ Γ).Nonempty) :
    ∃ z ∈ connectedComponentIn V x, z ∈ Γ ∧ IsLocalMaxOn u Γ z := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp hc
  rw [connectedComponentIn_eq_image hx] at hmeet ⊢
  let D := connectedComponent (⟨x, hx⟩ : V)
  have hcD : IsCompact (Subtype.val '' D) :=
    isClosed_connectedComponent.isCompact.image continuous_subtype_val
  obtain ⟨z, ⟨hz, hzΓ⟩, hmax⟩ :=
    (hcD.inter_right hΓ).exists_isMaxOn hmeet hu.continuousOn
  have hzo : z ∈ V := (image_subset_iff.mpr (fun y _ => y.property) :
    Subtype.val '' D ⊆ V) hz
  have hzt : t ≤ u z := (htrace z hzΓ).mp hzo
  obtain ⟨U, huO, heq⟩ := isOpen_induced_iff.mp (show IsOpen D from isOpen_connectedComponent)
  have hzu : z ∈ U := by
    obtain ⟨w, hw, rfl⟩ := hz
    exact show w ∈ Subtype.val ⁻¹' U from heq.symm ▸ hw
  refine ⟨z, hz, hzΓ, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (huO.mem_nhds hzu), self_mem_nhdsWithin]
    with y hy hyΓ
  by_cases h : t ≤ u y
  · let w : V := ⟨y, (htrace y hyΓ).mpr h⟩
    exact hmax (show y ∈ (Subtype.val '' D) ∩ Γ from
      ⟨⟨w, heq.subset (show w ∈ Subtype.val ⁻¹' U from hy), rfl⟩, hyΓ⟩)
  · exact (lt_of_not_ge h).le.trans hzt

/-- Count the actual boundary components. The description of the
components disjoint from Γ is supplied by the regular level set. -/
theorem count_boundary_components [Finite ι] [LocallyConnectedSpace V]
    (hc : IsCompact V) (hu : Continuous u) (hΓ : IsClosed Γ)
    (htrace : ∀ z ∈ Γ, z ∈ V ↔ t ≤ u z) (hB : B.Finite)
    (hcrit : ∀ z ∈ Γ, IsLocalMaxOn u Γ z → z ∈ B)
    (circles : ι → Set X)
    (hcircles : ∀ x ∈ V, Disjoint (connectedComponentIn V x) Γ →
      ∃ i, circles i = connectedComponentIn V x) :
    (connectedComponentIn V '' V).Finite ∧
      (connectedComponentIn V '' V).ncard ≤ Nat.card ι + B.ncard := by
  have hsub : connectedComponentIn V '' V ⊆
      circles '' univ ∪ connectedComponentIn V '' B := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : Disjoint (connectedComponentIn V x) Γ
    · obtain ⟨i, hi⟩ := hcircles x hx h
      exact .inl ⟨i, mem_univ _, hi⟩
    obtain ⟨z, hz, hzΓ, hm⟩ := boundary_component_maximum hc hu hΓ htrace hx
      (not_disjoint_iff_nonempty_inter.mp h)
    exact .inr ⟨z, hcrit z hzΓ hm, (connectedComponentIn_eq hz).symm⟩
  have hf := (finite_univ.image circles).union (hB.image (connectedComponentIn V))
  refine ⟨hf.subset hsub, (ncard_le_ncard hsub hf).trans ((ncard_union_le _ _).trans ?_)⟩
  rw [← ncard_univ]
  exact Nat.add_le_add (ncard_image_le finite_univ) (ncard_image_le hB)

end RemovableSingularityLean.FiniteGenus
