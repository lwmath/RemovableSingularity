/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCover
import RemovableSingularityLean.OneSidedCurvature.MassDistances

/-!
# Relative boundary of the region outside the cores

§5. Finiteness of the centers makes the exterior
relatively open. At a boundary point continuity preserves all the weak
distance inequalities, and at least one must be an equality.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S P : Set E3} {d k : ℝ}

theorem flux_omega_open (hs : embedded_surface S) (hP : P.Finite) :
    IsOpen (((↑) : S → E3) ⁻¹' fluxOmega S P d k) := by
  have he : ((↑) : S → E3) ⁻¹' fluxOmega S P d k =
      ⋂ p ∈ P, {x : S | E (k * R S d p / 20) < D S p x} := by
    ext x
    rw [mem_iInter₂]
    exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
  rw [he]
  exact hP.isOpen_biInter fun p _ =>
    isOpen_lt continuous_const (continuousOn_iff_continuous_domRestrict.mp
      (mass_distance_continuous hs p))

theorem flux_boundary_iff (hs : embedded_surface S) (hP : P.Finite) {x : S} :
    x ∈ frontier (((↑) : S → E3) ⁻¹' fluxOmega S P d k) ↔
      (x : E3) ∈ closure (fluxOmega S P d k) ∧ (x : E3) ∉ fluxOmega S P d k := by
  have hsub : fluxOmega S P d k ⊆ S := fun _ h => h.1
  rw [(flux_omega_open hs hP).frontier_eq, mem_sdiff, closure_subtype,
    Subtype.image_preimage_coe, inter_eq_self_of_subset_right hsub]
  rfl

theorem flux_boundary_distance (hs : embedded_surface S) (hP : P.Finite) {x : S}
    (hx : x ∈ frontier (((↑) : S → E3) ⁻¹' fluxOmega S P d k)) :
    ∃ p ∈ P, D S p x = E (k * R S d p / 20) := by
  obtain ⟨hc, hn⟩ := (flux_boundary_iff hs hP).mp hx
  by_contra h
  refine hn ⟨x.property, fun p hp => ?_⟩
  have hle : E (k * R S d p / 20) ≤ D S p x :=
    ContinuousWithinAt.closure_le hc continuousWithinAt_const
      ((mass_distance_continuous hs p x x.property).mono fun _ hy => hy.1)
      (fun _ hy => (hy.2 p hp).le)
  exact hle.lt_of_ne fun he => h ⟨p, hp, he.symm⟩

end RemovableSingularityLean.IntrinsicFlux
