/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Points lying on sections over the whole disk

A section through a given point recovers all nearby points in the
projection domain by the local inverse property. The union of the
images of such sections is therefore relatively open and measurable.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Points on continuous sections of the projection over all of the base set. -/
@[expose] def tubeSlabWhole (G : Set E3) (P : E3 → Plane) (D : Set Plane) : Set E3 :=
  {x | P x ∈ D ∧ ∃ u : Plane → E3, u (P x) = x ∧ ContinuousOn u D ∧
    ∀ y ∈ D, u y ∈ G ∧ P (u y) = y}

variable {G : Set E3} {P : E3 → Plane} {D : Set Plane}

theorem tube_slab_whole (hp : Continuous P) (ho : IsOpen D)
    (hloc : ∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z) :
    tubeSlabWhole G P D ⊆ G ∧ ∀ x ∈ tubeSlabWhole G P D, tubeSlabWhole G P D ∈ 𝓝[G] x := by
  have hsub : tubeSlabWhole G P D ⊆ G := by
    rintro x ⟨hx, u, he, _, hm⟩
    exact he ▸ (hm _ hx).1
  refine ⟨hsub, ?_⟩
  intro x hx
  obtain ⟨g, hg⟩ := hloc x (hsub hx)
  obtain ⟨hx, u, he, hu, hm⟩ := hx
  have ht : Tendsto P (𝓝[G] x) (𝓝[D] (P x)) := by
    rw [ho.nhdsWithin_eq hx]
    exact (hp.tendsto x).mono_left nhdsWithin_le_nhds
  have huG : MapsTo u D G := fun _ hy => (hm _ hy).1
  have hl : Tendsto (u ∘ P) (𝓝[G] x) (𝓝[G] x) := by
    have h := ((hu _ hx).tendsto_nhdsWithin huG).comp ht
    rwa [he] at h
  filter_upwards [hg, hl.eventually hg, ht.eventually self_mem_nhdsWithin] with z hz hz' hP
  refine ⟨hP, u, ?_, hu, hm⟩
  exact hz'.symm.trans ((congrArg g (hm _ hP).2).trans hz)

theorem tube_slab_whole_measurable (hp : Continuous P) (ho : IsOpen D)
    (hloc : ∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z)
    (hm : MeasurableSet G) : MeasurableSet (tubeSlabWhole G P D) := by
  obtain ⟨hsub, hopen⟩ := tube_slab_whole hp ho hloc
  let U := {x | x ∈ G → x ∈ tubeSlabWhole G P D}
  have he : tubeSlabWhole G P D = G ∩ interior U := by
    refine Subset.antisymm (fun x hx => ⟨hsub hx, mem_interior_iff_mem_nhds.mpr ?_⟩)
      (fun x hx => (show x ∈ U from interior_subset hx.2) hx.1)
    exact mem_nhdsWithin_iff_eventually.mp (hopen x hx)
  rw [he]
  exact hm.inter isOpen_interior.measurableSet

end RemovableSingularityLean.OneSidedCurvature
