/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSheetHeight
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Tactic.Linarith

/-!
# Coincident sheets agree locally

§5. If the chosen intersection is the base point,
nearby base points themselves remain in the terminal uniqueness
ball. The same normal lines therefore give zero displacement.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => intrinsicEDist


variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {Y : Set E3} {ν : E3 → E3} {F : ℝ → E3 → E3 → Prop} {D₁ : E3 → ℝ≥0∞}
    {δ c b : ℝ}

theorem flux_sheet_zero (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc (0:ℝ) (1/8)) (hsmall : 3*b ≤ δ)
    (hc : 3*b ≤ c) {f : E3 → ℝ} (hf : FluxSheetHeight S Y ν (fluxRadius S P d k) F b f)
    {p : E3} (hp : p ∈ fluxTurnDomain S Y (fluxRadius S P d k) b) (hz : f p = 0) :
    ∀ᶠ z in 𝓝[S] p, f z = 0 := by
  obtain ⟨hp,x,hx,hd⟩ := hp
  let r := fluxRadius S P d k x
  let y := fluxShiftPoint F (2*π*r,x)
  have hh (z) (hz : z ∈ S) (hdz : D S x z < E (b*r)) : FluxLands S ν y z r (f z) := by
    obtain ⟨h₁,h₂,_⟩ := hf z hz x hx hdz
    exact flux_turn_lands hY hδ hb hsmall hc hx hx hdz hdz (f z) h₁ h₂
  have he : D S y p < E ((1/512*r)/4) := by
    simpa only [hz,zero_smul,add_zero] using (hh p hp hd).2
  filter_upwards [self_mem_nhdsWithin,
    (mass_distance_continuous hs x p hp).eventually (gt_mem_nhds hd),
    (mass_distance_continuous hs y p hp).eventually (gt_mem_nhds he)] with z hz h₁ h₂
  refine (flux_turn_hit hs hsel hK hν hY hδ hb hsmall hx hz h₁).2 _ _ (hh z hz h₁) ?_
  simpa only [FluxLands,zero_smul,add_zero] using And.intro hz h₂

end RemovableSingularityLean.IntrinsicFlux
