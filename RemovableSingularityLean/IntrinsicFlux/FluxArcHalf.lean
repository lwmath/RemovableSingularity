/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenSum
import RemovableSingularityLean.IntrinsicFlux.FluxFanNormal

/-!
# Location of the closed level arcs

§5. The two endpoints and the interior points have
the same polar time. The fan estimate places all of them in the
closed ball of radius one half.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria

local notation "Q" => ℝ × ℝ

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}

theorem flux_arc_half {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (r : ℝ) (i : ↥(fluxContributing S P V d k) × ℕ) (hl : 0 < L i r) :
    ∀ t ∈ Icc 0 (L i r), g i (r,t) ∈ S ∩ closedBall (0 : E3) (1/2) := by
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨_,_,δ,hδ,_,_,_,hA,h0,_⟩ := (hfan i.1 i.1.property).1
  have hp : ‖(i.1 : E3)‖ < 1/4 := mem_ball_zero_iff.mp (hK (hPK i.1.property.1).2)
  obtain ⟨_,hc,hd⟩ := ((ha.2 i.1).2 r).2.2.1 i.2
  obtain ⟨_,_,_,_,ht,_,h₀,h₁⟩ := hc hl
  have hm {x : E3} {θ : ℝ} (he : x = (A i.1 (r-k*cappedRadius S d i.1/20,θ)).1) :
      x ∈ S ∩ closedBall (0 : E3) (1/2) := by
    rw [he]
    exact (flux_fan_normal (q := (r-k*cappedRadius S d i.1/20,θ)) hs hν hδ hd' hp hA
      (fun z => congrArg Prod.fst (h0 z)) ht).1
  intro t h
  rcases h.1.eq_or_lt with he|hu
  · rw [← he]
    exact hm h₀
  rcases h.2.eq_or_lt with he|hv
  · rw [he]
    exact hm h₁
  exact hm (hd t ⟨hu,hv⟩).2.1

end RemovableSingularityLean.IntrinsicFlux
