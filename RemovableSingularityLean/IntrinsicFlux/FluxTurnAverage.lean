/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnPairDeviation
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnPairIntegrable
public import RemovableSingularityLean.IntrinsicFlux.FluxAverageFubini
public import RemovableSingularityLean.IntrinsicFlux.FluxBackwardIntegral
import Mathlib.Tactic.Linarith

/-!
# Replacing the signed angular integral by the normal increment

§5, turn-average. Choose the admissible levels
before the covector. The coefficient uses just the value and
first derivative bounds of the covector and numerical constants.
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

theorem flux_turn_average {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {f : E3 → ℝ} (hl : LocallyLipschitzOn S f)
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    ∃ B, FluxShiftAvailable V d L g B ∧
      (∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r) ∧
      ∀ {β : E3 × E3 → Cov} {L₀ : ℝ}, 0 ≤ L₀ → ContDiff ℝ ∞ β →
      (∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖D β p‖ ≤ L₀) →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖β p‖ ≤ M) →
      let F := FluxShiftRel L g B
      let s := fluxRadius S P d k
      let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
      let c₀ := E (2*π)
      let C := 2 * (c₀^2 + 1) * (2 + (E 8)^2 * c₀^2)
      let C₁ := E M + E L₀ + 9 * E M * c₀^2 + E L₀ * C
      let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
      Integrable (fluxSurfaceTurn S ν β s f) μ ∧ Integrable (fluxTurnEndpoint F ν β s f) μ ∧
        E |(∫ y, fluxSurfaceTurn S ν β s f y ∂μ) - ∫ x, fluxTurnEndpoint F ν β s f x ∂μ| ≤
          C₁ * W ∧ C₁ * W < ⊤ := by
  have hb' (x) (hx : x ∈ S) (hne : f x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hf x hx hne)
  have hcopy := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hcopy
  obtain ⟨_,_,hlip,hcomp,_⟩ := htest hl hb'
  obtain ⟨B,hb,hbound⟩ := flux_arc_bound hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha hlip
  refine ⟨B,hb,hbound,?_⟩
  intro β L₀ hL hβ hD M hM hval F s μ c₀ C C₁ W
  have : SigmaFinite μ := flux_shift_sigma hs hproper ho d k
  obtain ⟨N,v,hfield⟩ := flux_normal_turn hs hd' hK hν hsel ha hb hd hf
  change FluxTurnFields S (fluxOmega S P d k) ν s f F N v at hfield
  obtain ⟨hi,hY,hprod⟩ := flux_turn_pair_integrable hs hproper ho hν hsel ha hb hfield hd hf
    hM hval hl hβ.continuous
  obtain ⟨hbound',hfin⟩ := flux_backward_integral hs hproper ho hsel ha hb hd hlip hcomp
    hf hbound M L₀
  refine ⟨hi,And.imp_right (fun h => ⟨h,hfin⟩) ?_⟩
  refine flux_average_fubini (Y := fluxShiftPairing F s (fluxTurnPair S f N v β)) hi hprod
    (flux_turn_pair_identity hs hsel ha hb hfield β).2 ?_
  intro u hu
  exact (flux_turn_pair_deviation hs hd' hK hν hsel ha hL hβ hD hM hval hb hd hf hbound
    hfield hl hu hi (hY u hu)).trans hbound'

end RemovableSingularityLean.IntrinsicFlux
