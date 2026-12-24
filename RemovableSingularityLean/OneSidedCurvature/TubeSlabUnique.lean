/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen

/-!
# Uniqueness of continuous sections on convex overlaps

§4. Near a point of agreement, the same local inverse
recovers both sections from the projection. Thus the agreement set is
open in the overlap, and continuity makes it closed.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_slab_unique {G : Set E3} {P : E3 → Plane} {D : Set Plane}
    {u v : Plane → E3} {x : Plane}
    (hloc : ∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z)
    (hc : Convex ℝ D) (hu : ContinuousOn u D) (hv : ContinuousOn v D)
    (hum : ∀ y ∈ D, u y ∈ G ∧ P (u y) = y) (hvm : ∀ y ∈ D, v y ∈ G ∧ P (v y) = y)
    (hx : x ∈ D) (he : u x = v x) : Set.EqOn u v D := by
  let A := {y : D | u y = v y}
  have hcu := continuousOn_iff_continuous_domRestrict.mp hu
  have hcv := continuousOn_iff_continuous_domRestrict.mp hv
  have hA : IsClopen A := by
    refine ⟨isClosed_eq hcu hcv, isOpen_iff_mem_nhds.mpr ?_⟩
    intro y hy
    obtain ⟨g, hg⟩ := hloc _ (hum y y.property).1
    have hg' : ∀ᶠ z in 𝓝[G] (v y), g (P z) = z := (show u y = v y from hy) ▸ hg
    have htu : Tendsto (D.domRestrict u) (𝓝 y) (𝓝[G] (u y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcu.continuousAt,
        Eventually.of_forall fun a => (hum a a.property).1⟩
    have htv : Tendsto (D.domRestrict v) (𝓝 y) (𝓝[G] (v y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcv.continuousAt,
        Eventually.of_forall fun a => (hvm a a.property).1⟩
    filter_upwards [htu.eventually hg, htv.eventually hg'] with a ha hb
    have hp := (hum a a.property).2.trans (hvm a a.property).2.symm
    exact ha.symm.trans ((congrArg g hp).trans hb)
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  have hall := hA.eq_univ ⟨⟨x, hx⟩, he⟩
  intro y hy
  exact show (⟨y, hy⟩ : D) ∈ A from hall.symm ▸ mem_univ _

end RemovableSingularityLean.OneSidedCurvature
