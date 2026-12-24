/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.CircleCount
public import RemovableSingularityLean.FiniteGenus.Regions
public import RemovableSingularityLean.FiniteGenus.Subsurfaces

/-!
# From boundary critical points to the number of level circles

§3. Count the components on the compact window with the
puncture removed, then apply the genus bound on the actual punctured
surface in its original ambient space.
-/

public section

open Set Metric Topology

namespace RemovableSingularityLean.FiniteGenus

variable {N X ι : Type*} [TopologicalSpace X]

/-- Passing between a cut on the punctured surface and its realization
in the compact window preserves components. -/
theorem components_in_window {Y : Type*} [TopologicalSpace Y] {f : Y → X}
    (hf : IsEmbedding f) (W : Set Y) :
    Set.image f '' (connectedComponentIn W '' W) =
      connectedComponentIn (f '' W) '' (f '' W) := by
  have he (x : Y) (hx : x ∈ W) :
      f '' connectedComponentIn W x = connectedComponentIn (f '' W) (f x) := by
    refine Subset.antisymm (hf.continuous.continuousOn.image_connectedComponentIn_subset hx) ?_
    let C := connectedComponentIn (f '' W) (f x)
    have hc : C ⊆ range f :=
      (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
    have hp : IsPreconnected (f ⁻¹' C) := by
      apply hf.isInducing.isPreconnected_image.mp
      rw [image_preimage_eq_of_subset hc]
      exact isPreconnected_connectedComponentIn
    have hsub : f ⁻¹' C ⊆ W :=
      (preimage_mono (connectedComponentIn_subset _ _)).trans
        (hf.injective.preimage_image W).subset
    have hx' : x ∈ f ⁻¹' C := mem_connectedComponentIn (mem_image_of_mem f hx)
    exact (image_preimage_eq_of_subset hc).symm.subset.trans
      (image_mono (hp.subset_connectedComponentIn hx' hsub))
  ext c
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, mem_image_of_mem f hx, (he x hx).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, he x hx⟩

local notation "Band" => Ioo (-1 : ℝ) 1
local notation "mid" => (Subtype.mk 0 (And.intro neg_one_lt_zero zero_lt_one) : Band)

variable [T1Space X] [CompactSpace X] [Finite ι] {p : X} {Γ B : Set X}
    {u : X → ℝ} {t : ℝ} {g₀ : ℕ}

/-- The regular cut on a punctured surface. The interior level arcs
are retained. The only sets removed from the surface are the annular
cores, which are required to lie in the prescribed level. -/
theorem level_circle_count [TopologicalSpace N] [T2Space N] {S : Set N}
    [LocallyPathConnectedSpace S] (hg : genus_sum_le S g₀)
    (hex : ∀ K ⊆ S, IsCompact K → IsConnected K → ∃ C, compact_subsurface C S ∧ K ⊆ C)
    {f : S → X} (hf : IsEmbedding f) (hwin : range f = {p}ᶜ)
    {e : ι → Circle × Band → S}
    (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hlevel : ∀ i z, u (f (e i (z, mid))) = t)
    (hu : Continuous u) (ht : 0 < t)
    (hmax : ∀ z ≠ p, z ∉ Γ → ¬ IsLocalMax u z)
    (hmin : ∀ z ≠ p, z ∉ Γ → ¬ IsLocalMin u z)
    (hslide : ∀ V : Set X, IsOpen V → p ∉ V → Disjoint V Γ → p ∈ closure V →
      ∀ a : ℝ, 0 < a → ∃ z ∈ frontier V, z ≠ p ∧ u z < a)
    (hΓ : IsClosed Γ) (hp : p ∉ Γ) (hB : B.Finite)
    (hcrit : ∀ z ∈ Γ, IsLocalMaxOn u Γ z ∨ IsLocalMinOn u Γ z → z ∈ B)
    (hreg : t ∉ u '' B) :
    Nat.card ι ≤ g₀ + B.ncard := by
  let W := (⋃ i, range fun z : Circle => e i (z, mid))ᶜ
  have hw : IsOpen W :=
    (isCompact_iUnion (fun i => isCompact_range
      ((he i).continuous.comp (continuous_id.prodMk continuous_const)))).isClosed.isOpen_compl
  have hopen : IsOpenEmbedding f := ⟨hf, by rw [hwin]; exact isClosed_singleton.isOpen_compl⟩
  have : LocallyPathConnectedSpace (range f) := hf.toHomeomorph.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ({p}ᶜ : Set X) := by rw [← hwin]; infer_instance
  have hpp : p ∉ f '' W := by
    intro hx
    exact (hwin ▸ image_subset_range f W hx : p ∈ ({p}ᶜ : Set X)) rfl
  have hsub : {z | z ≠ p ∧ u z ≠ t} ⊆ f '' W := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨x, rfl⟩ := hwin.symm.subset (show z ∈ ({p}ᶜ : Set X) from hz)
    refine ⟨x, ?_, rfl⟩
    intro hn
    obtain ⟨i, w, rfl⟩ := mem_iUnion.mp hn
    exact hz' (hlevel i w)
  obtain ⟨hfin, hcount⟩ := cut_components_le_boundary_count hu ht hmax hmin hslide hΓ hp
    hB hcrit hreg (hopen.isOpenMap _ hw) hpp hsub
  rw [← components_in_window hf] at hfin hcount
  rw [ncard_image_of_injective _ hf.injective.image_injective] at hcount
  exact circle_count_of_pieces hg hex he hd
    ⟨Finite.of_finite_image hfin hf.injective.image_injective.injOn, hcount⟩

end RemovableSingularityLean.FiniteGenus
