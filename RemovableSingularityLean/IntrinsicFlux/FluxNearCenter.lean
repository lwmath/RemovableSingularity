/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArrivalCenter

/-!
# The center of a locally minimizing branch

§5. The value and terminal velocity determine the center
at the base point. Applying the arrival bound to the singleton center
then identifies its cost with the envelope throughout the neighborhood.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

theorem flux_near_center {S P U : Set E3} {p x : E3} {u v : E3 → ℝ} {d k : ℝ}
    (hs : embedded_surface S) (hprop : proper_in S U) (ho : IsOpen U) (hPS : P ⊆ S)
    (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hp : p ∈ P) (hx : x ∈ S) (hu : fluxArrival S d k p u x)
    (hv : ∃ q ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k q v y)
    (he : u x = v x) (hg : gapBaseGradient S u x = gapBaseGradient S v x)
    (hr : ∀ᶠ y in 𝓝[S] x, fluxRadius S P d k y = v y) :
    ∀ᶠ y in 𝓝[S] x, fluxEnvelope S P d k y = fluxCost S d k p y ∧
      fluxEnvelope S P d k y < ⊤ := by
  obtain ⟨q, hq, hv⟩ := hv
  have hpq := flux_arrival_center hs hprop ho hPS hd hk hsep hp hq hu
    (hv.self_of_nhdsWithin hx) he hg
  subst q
  filter_upwards [hv, hr] with y hy hval
  have hcost : fluxCost S d k p y ≤ E (v y) := by
    simpa only [fluxEnvelope, iInf_singleton] using
      (flux_arrival_bound hs hd hk (mem_singleton p) (hPS hp) hy).1
  have hl : fluxEnvelope S P d k y ≤ fluxCost S d k p y := iInf₂_le p hp
  have hf := (hl.trans hcost).trans_lt ENNReal.ofReal_lt_top
  rw [← hval, fluxRadius, ENNReal.ofReal_toReal hf.ne] at hcost
  exact ⟨le_antisymm hl hcost, hf⟩

end RemovableSingularityLean.IntrinsicFlux
