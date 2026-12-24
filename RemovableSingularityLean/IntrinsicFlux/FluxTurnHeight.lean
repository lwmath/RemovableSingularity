/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHeightCenter
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnNormalComponent
import RemovableSingularityLean.IntrinsicFlux.FluxStarBounds
import RemovableSingularityLean.IntrinsicFlux.FluxHeightSquare
import Mathlib.Tactic.Linarith

/-!
# Sharp height after a full turn

§5. The actual return supplies the normal
component estimate. Compare its curvature integral with the
weight used for both directions of the shift estimate.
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
local notation "D" => fderiv ℝ

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}

variable {K Y : Set E3} {H δ c₁ b₁ u : ℝ} {D₁ : E3 → ℝ≥0∞} {B : Set ℝ} {ψ : E3 → ℝ}

theorem flux_turn_height (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hd' : d ≤ 1/8) (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (hb : FluxShiftLevels L g B)
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) (FluxShiftRel L g B) D₁ δ c₁)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb₁ : 0 < b₁)
    (hu : u ∈ Ioc (0:ℝ) (1/4)) (hsmall : 24*δ ≤ u)
    (hψ : FluxSheetHeight S Y ν (fluxRadius S P d k) (FluxShiftRel L g B) b₁ ψ)
    {x : E3} (hx : x ∈ Y) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    let y := fluxShiftPoint F (2*π*s x,x)
    let w := ψ x • ν x
    let I := fluxShiftIntegral F s (fun z => E (gapBaseCurvature S z)) x
    let J := fluxShiftIntegral F s (fun z => E (1 + gapBaseCurvature S z)) x
    let M := fluxCurvatureStar S s u
    let P₀ := fluxShiftPull F s (fun r => 2*π*r) (fun z => E (M z)) x
    E ‖w‖ ≤ E (32*s x)*I + E (576*(s x)^2*(D₁ x).toReal^2*M y) ∧
      ∀ a₀ : ℝ≥0∞, a₀^2*((E ‖w‖ / (E (s x))^2)^2 + (E (M y))^2) ≤
        (2*(E 32)^2)*(a₀^2*(J / E (s x))^2) + (2*(E 576)^2+1)*(a₀^2*P₀^2) := by
  intro F s y w I J M P₀
  obtain ⟨_,hy,_,hr,hxy,hD,_⟩ := hY.1 x hx
  have hh := (flux_height_center hs hsel hK hν hY hδ hb₁ hu hsmall hψ hx).2
    (flux_turn_normal_component hs hd' hK hν hsel ha hb hxy)
  refine ⟨hh,fun a₀ => ?_⟩
  have he : P₀ = E (M y) := indicator_of_mem
    (show (2*π*s x,x) ∈ fluxShiftDomain F from ⟨_,hxy⟩) _
  rw [he]
  have ht := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hD.le).trans_eq
    (ENNReal.toReal_ofReal hδ.1.le)
  refine flux_height_square hr ⟨ENNReal.toReal_nonneg,by linarith only [ht,hδ.2]⟩
    (flux_star_bounds hs hsel hu hy).1 ?_ hh
  apply lintegral_mono
  intro t
  simp only [fluxShiftPull,F]
  by_cases hm : (t,x) ∈ fluxShiftDomain (FluxShiftRel L g B)
  · rw [indicator_of_mem hm,indicator_of_mem hm]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  simp only [indicator_of_notMem hm,le_refl]

end RemovableSingularityLean.IntrinsicFlux
