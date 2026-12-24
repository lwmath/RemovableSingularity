/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxIncoming
import RemovableSingularityLean.IntrinsicFlux.FluxVelocity

/-!
# Active branches are exactly the incoming directions

§5. The velocity of any incoming unit geodesic occurs
among the active gradients, since a single profile agrees with the
shifted time along a sequence approaching the endpoint from below.
Conversely an active branch supplies its geodesic.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "G" => gapBaseGradient

theorem flux_active {S P : Set E3} {x : E3} {C : Set (E3 → ℝ)} {d k : ℝ}
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k) (hPS : P ⊆ S)
    (hC : C.Finite) (ha : ∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y)
    (hm : ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
      ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖G S u y‖ = 1 ∧ fluxRadius S P d k y ≤ u y) :
    ∀ᶠ y in 𝓝[S] x, ∀ v, v ∈ fluxIncoming S (fluxRadius S P d k) y ↔
      ∃ u ∈ C, fluxRadius S P d k y = u y ∧ G S u y = v := by
  have he : ∀ᶠ y in 𝓝[S] x, ∀ u ∈ C, ∃ p ∈ P, fluxArrival S d k p u y := by
    refine (eventually_all_finite hC).mpr ?_
    intro u hu
    obtain ⟨p,hp,h⟩ := ha u hu
    exact h.mono fun _ hy => ⟨p,hp,hy⟩
  filter_upwards [self_mem_nhdsWithin,hm,he,eventually_eventually_nhdsWithin.mpr hm]
    with y hy hm' he' hm'' v
  constructor
  · rintro ⟨γ,V,h0,rfl,hγ,hleft⟩
    obtain ⟨_,hv,hder,_⟩ := hγ.self_of_nhds
    refine flux_velocity hs hy hder hv h0 ?_ hC ?_ (hm''.mono fun _ h => h.1)
    · exact ((hγ.filter_mono nhdsWithin_le_nhds).and hleft).mono fun _ h => ⟨h.1.1,h.2⟩
    intro u hu
    obtain ⟨hc,hn,_⟩ := hm'.2 u hu
    exact ⟨hc.differentiableAt (by decide),hn⟩
  · rintro ⟨u,hu,h,rfl⟩
    obtain ⟨p,hp,harr⟩ := he' u hu
    exact flux_arrival_incoming hs hd hk hp (hPS hp) harr h

end RemovableSingularityLean.IntrinsicFlux
