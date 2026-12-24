/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.Foundations.Genus

/-!
# Transporting cut genus in a coordinate neighborhood

§1 and §2. A homeomorphism carries an annular system
to one of the same size, with homeomorphic complements of the cores.
A family of compact subsurfaces can therefore be pulled back without
changing the genus budget used in §3.
-/

public section

open Set Topology

namespace RemovableSingularityLean

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  {C S : Set N} {D T : Set M} {k g₀ : ℕ}

/-- Transport the annuli and their simultaneous nonseparation. -/
theorem has_handle_system.homeomorph (h : has_handle_system C k) (e : C ≃ₜ D) :
    has_handle_system D k := by
  obtain ⟨A, hA, hd, hc⟩ := h
  refine ⟨fun i => e ∘ A i, fun i => e.isOpenEmbedding.comp (hA i), ?_, ?_⟩
  · intro i j hij
    rw [range_comp, range_comp]
    exact (disjoint_image_iff e.injective).mpr (hd hij)
  · have h' := e.isConnected_image.mpr hc
    rw [e.image_compl, image_iUnion] at h'
    simp_rw [← range_comp] at h'
    exact h'

theorem has_handle_system_iff_homeomorph (e : C ≃ₜ D) :
    has_handle_system C k ↔ has_handle_system D k :=
  ⟨fun h => h.homeomorph e, fun h => h.homeomorph e.symm⟩

/-- The maximal realized size is intrinsic to the topological subspace. -/
theorem is_cut_genus_iff_homeomorph (e : C ≃ₜ D) :
    is_cut_genus C k ↔ is_cut_genus D k := by
  simp only [is_cut_genus, has_handle_system_iff_homeomorph e]

/-- A compact subsurface homeomorphic to a subset of a second
space gives a compact subsurface there, using the transported atlas. -/
theorem compact_subsurface.homeomorph (h : compact_subsurface C S) (e : C ≃ₜ D)
    (hD : D ⊆ T) : compact_subsurface D T := by
  obtain ⟨_, hc, hh, h₂, ⟨hchart⟩⟩ := h
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let : T2Space C := h₂
  let : ChartedSpace (EuclideanHalfSpace 2) C := hchart
  refine ⟨hD, isCompact_iff_compactSpace.mpr e.compactSpace, ?_, e.t2Space, ⟨e.chartedSpace⟩⟩
  exact isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mp
    (isConnected_iff_connectedSpace.mp hh))

/-- The uniform cut bound descends through a topological embedding
of subspaces. All components of the family use the same embedding. -/
theorem genus_sum_le.of_embedding (h : genus_sum_le S g₀) {f : T → S}
    (hf : IsEmbedding f) : genus_sum_le T g₀ := by
  intro n F g hF hd hg
  let φ (i : Fin n) : F i → N := Subtype.val ∘ f ∘ inclusion (hF i).1
  have he (i : Fin n) : IsEmbedding (φ i) :=
    IsEmbedding.subtypeVal.comp (hf.comp (IsEmbedding.inclusion (hF i).1))
  let e (i : Fin n) := (he i).toHomeomorph
  refine h n (fun i => range (φ i)) g (fun i => (hF i).homeomorph (e i) ?_)
    ?_ (fun i => (hg i).homeomorph (e i))
  · rintro _ ⟨a, rfl⟩
    exact (f (inclusion (hF i).1 a)).property
  · intro i j hij
    refine disjoint_range_iff.mpr fun a b hab => ?_
    have heq : inclusion (hF i).1 a = inclusion (hF j).1 b :=
      hf.injective (Subtype.ext hab)
    have heq' : (a : M) = (b : M) := congrArg Subtype.val heq
    exact disjoint_left.mp (hd hij) a.property (heq'.symm ▸ b.property)

theorem genus_sum_le_iff_homeomorph (e : S ≃ₜ T) :
    genus_sum_le S g₀ ↔ genus_sum_le T g₀ :=
  ⟨fun h => h.of_embedding e.symm.isEmbedding, fun h => h.of_embedding e.isEmbedding⟩

theorem finite_genus_iff_homeomorph (e : S ≃ₜ T) : finite_genus S ↔ finite_genus T :=
  exists_congr fun _ => genus_sum_le_iff_homeomorph e

/-- A fixed bound persists under restriction, with no change of witness. -/
theorem genus_sum_le.mono (h : genus_sum_le S g₀) (hC : C ⊆ S) : genus_sum_le C g₀ :=
  h.of_embedding (IsEmbedding.inclusion hC)

/-- An open partial homeomorphism preserves the same genus bound
on every subset of its source, including nonopen and punctured subsets. -/
theorem genus_sum_le_image_iff (e : OpenPartialHomeomorph N M) (hS : S ⊆ e.source) :
    genus_sum_le (e '' S) g₀ ↔ genus_sum_le S g₀ :=
  (genus_sum_le_iff_homeomorph (e.homeomorphOfImageSubsetSource hS rfl)).symm

theorem finite_genus_image_iff (e : OpenPartialHomeomorph N M) (hS : S ⊆ e.source) :
    finite_genus (e '' S) ↔ finite_genus S :=
  (finite_genus_iff_homeomorph (e.homeomorphOfImageSubsetSource hS rfl)).symm

theorem genus_sum_le.image (h : genus_sum_le S g₀) (e : OpenPartialHomeomorph N M)
    (hS : S ⊆ e.source) : genus_sum_le (e '' S) g₀ :=
  (genus_sum_le_image_iff e hS).mpr h

theorem finite_genus.image (h : finite_genus S) (e : OpenPartialHomeomorph N M)
    (hS : S ⊆ e.source) : finite_genus (e '' S) :=
  (finite_genus_image_iff e hS).mpr h

end RemovableSingularityLean

end
