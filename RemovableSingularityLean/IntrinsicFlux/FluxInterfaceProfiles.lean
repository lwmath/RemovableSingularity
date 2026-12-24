/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxInterfaceCenter
public import RemovableSingularityLean.IntrinsicFlux.FluxActive
import RemovableSingularityLean.IntrinsicFlux.FluxArc
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset

/-!
# All incoming directions and the exceptional vertices

§5. The local finite minimum gives finitely many incoming
directions at each tie and an actual geodesic realizing each direction.
The points with at least three such directions form a countable set.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

theorem flux_interface_profiles {S P V : Set E3} {d k : ℝ}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hmin : ∀ x ∈ S ∩ V, x ∉ P →
          ∃ C : Set (E3 → ℝ), C.Finite ∧ C.Nonempty ∧
            (∀ u ∈ C, ∀ v ∈ C, u x = v x → gapBaseGradient S u x = gapBaseGradient S v x → u = v) ∧
            (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
            ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
              ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1 ∧
                fluxRadius S P d k y ≤ u y) :
    let s := fluxRadius S P d k
    let I := fluxInterface S s ∩ V
    {x ∈ I | fluxVertex S s x}.Countable ∧
    ∀ x ∈ I, (fluxIncoming S s x).Finite ∧
      (∀ w ∈ fluxIncoming S s x, ∃ p ∈ P, ∃ u : E3 → ℝ, fluxArrival S d k p u x ∧
        s x = u x ∧ gapBaseGradient S u x = w) ∧
      (¬ fluxVertex S s x →
        ∃ γ : ℝ → E3, γ 0 = x ∧ ContDiffAt ℝ 2 γ 0 ∧ deriv γ 0 ≠ 0 ∧
          ContDiffAt ℝ 2 (s ∘ γ) 0 ∧
          (∀ᶠ t in 𝓝 0, γ t ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ t)) ∧
          ∃ z : E3 → ℝ, Continuous z ∧ z x = 0 ∧ (∀ᶠ t in 𝓝 0, z (γ t) = t) ∧
            ∀ᶠ y in 𝓝[fluxInterface S s] x, γ (z y) = y) := by
  intro s I
  have hn (x) (hx : x ∈ I) := hmin x ⟨hx.1.1,hx.2⟩
    (flux_interface_not_center hs hPS hd hk hsep hx.1)
  constructor
  · let W := {x ∈ I | fluxVertex S s x}
    refine (IsLindelof.of_coe (s := W)).countable_of_isDiscrete (IsDiscrete.of_nhdsWithin ?_)
    intro x hx
    obtain ⟨C,hC,_,hu,ha,hm⟩ := hn x hx.1
    have hact := flux_active hs hd hk hPS hC ha hm
    have he := flux_isolated hs hx.1.1.1 hC hu hm hact
    have hsub : W ⊆ S := fun _ h => h.1.1.1
    refine le_pure_iff.mpr ?_
    filter_upwards [self_mem_nhdsWithin,he.filter_mono (nhdsWithin_mono x hsub)] with y hy h
    exact h hy.2
  intro x hx
  obtain ⟨C,hC,_,hu,ha,hm⟩ := hn x hx
  have hact := flux_active hs hd hk hPS hC ha hm
  have he := hact.self_of_nhdsWithin hx.1.1
  refine ⟨(hC.image (fun u => gapBaseGradient S u x)).subset ?_,?_,
    flux_arc hs hx.1.1 hC hu hm hact hx.1⟩
  · intro w hw
    obtain ⟨u,h,_,heq⟩ := (he w).mp hw
    exact ⟨u,h,heq⟩
  intro w hw
  obtain ⟨u,h,he',heq⟩ := (he w).mp hw
  obtain ⟨p,hp,harr⟩ := ha u h
  exact ⟨p,hp,u,harr.self_of_nhdsWithin hx.1.1,he',heq⟩

end RemovableSingularityLean.IntrinsicFlux
