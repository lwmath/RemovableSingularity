/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnEnds
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnBad
import Mathlib.Tactic.Linarith

/-!
# A common family of terminal sheets to compare

§5. The set carrying the estimates for overlapping
starts has the same discarded weight as in the turn estimate.
No further exceptional starts are needed for the normal increment
or for intrinsic proximity of the returns.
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

theorem flux_turn_endpoints {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    let w := fluxHitJump A T ε b c L g
    ∃ J : E3 → ℝ≥0∞, Measurable J ∧
      (∀ i r x, x ∈ Ioo 0 (L i r) → J (g i (r,x)) =
        fluxShiftCost (fun j => L j r) (FluxArcNext L g r) (2*π*r) (w r) i x) ∧
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
        ∀ {B : Set ℝ}, FluxShiftAvailable V d L g B →
        (∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r) →
        let D₁ := fluxTurnDefect S s (FluxShiftRel L g B) J
        let J₀ := fluxTraceSum Z A T (fun x => f x ^ 2 / s x)
        let c₀ := E (2*π)
        let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
        let C₀ := 2 * (c₀^2 + 1) * (2 * (D₀ + 1) + (E 14)^2 * c₀^2)
        let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
        let R := (2*C₀ + 4*c₀^2)*W + (4*E svAreaFactor*c₀)*J₀
        ∀ δ ∈ Ioc (0:ℝ) (1/512), ∀ a₀ : ℝ, 0 < a₀ →
        let L₀ := E 16 * (E svAreaFactor * J₀ + W) + E (2 * (40/(k*d))^2) * W + (E δ)⁻¹^2 * R
        let F := FluxShiftRel L g B
        let c := (min (min a₀ (1/32)) (δ^2/185))^2
        AEMeasurable (fun x => (E |f x| * D₁ x / E (s x))^2) μ ∧
        (∫⁻ x, (E |f x| * D₁ x / E (s x))^2 ∂μ) ≤ R ∧
        c ∈ Ioc (0:ℝ) a₀ ∧ ∃ Y : Set E3, MeasurableSet Y ∧
          (∫⁻ x in Yᶜ, E (f x ^ 2 / s x ^ 2) ∂μ) ≤ L₀ ∧ L₀ < ⊤ ∧
          (∀ x ∈ Y, x ∈ fluxOmega S P d k ∧ x ∈ closure {z ∈ S | f z ≠ 0} ∧
            x ∉ fluxInterface S s) ∧ FluxTurnEnds S V Y ν s F D₁ δ c := by
  intro Z s μ w
  obtain ⟨J,hJ,hval,hbad⟩ := flux_turn_bad hs hproper ho hd hd' hk hK hsel hν
    hG hsmall hGauss ha
  refine ⟨J,hJ,hval,?_⟩
  intro f hl hf B hb hbound D₁ J₀ c₀ D₀ C₀ W R δ hδ a₀ ha₀ L₀ F c'
  obtain ⟨hDm,hDr,hc,Y,hm,hw,hfin,hy⟩ := hbad hl hf hb hbound δ
    ⟨hδ.1,by linarith only [hδ.2]⟩ a₀ ha₀
  refine ⟨hDm,hDr,hc,Y,hm,hw,hfin,?_,flux_turn_ends hs hd hsel ha hd' hK hν hb.1 hδ ?_⟩
  · intro x hx
    obtain ⟨h₁,h₂,h₃,_⟩ := hy x hx
    exact ⟨h₁,h₂,h₃⟩
  intro x hx
  obtain ⟨_,_,hn,he,hr,hD,hnear,hF,hpos,hcirc⟩ := hy x hx
  exact ⟨hn,he,hr,hD,hnear,hF,hpos,fun t ht => (hcirc t ht).2⟩

end RemovableSingularityLean.IntrinsicFlux
