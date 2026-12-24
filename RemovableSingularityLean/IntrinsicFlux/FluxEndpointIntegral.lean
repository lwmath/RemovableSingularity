/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxGoodIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxBadIntegral
import Mathlib.Tactic.Ring

/-!
# Endpoint integral with adjustable interface coefficient

§5. Split at the same measurable set used to
select the graph. The three costs multiplied by η are the
defect, the logarithmic energy and the discarded weight.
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

theorem flux_endpoint_integral (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hd' : d ≤ 1/8) (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (hb : FluxShiftAvailable V d L g B)
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) (FluxShiftRel L g B) D₁ δ c₁)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb₁ : 0 < b₁)
    (hu : u ∈ Ioc (0:ℝ) (1/4)) (hsmall : 24*δ ≤ u)
    (hψ : FluxSheetHeight S Y ν (fluxRadius S P d k) (FluxShiftRel L g B) b₁ ψ)
    (hmeas : MeasurableSet Y) (hsub : Y ⊆ fluxOmega S P d k)
    {U : Set E3} (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) {f : E3 → ℝ} (hl : ∃ M, LipschitzOnWith M f S)
    (hc : HasCompactSupport (S.domRestrict f))
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r)
    (hbδ : 3*b₁ ≤ δ) (hbc : 3*b₁ ≤ c₁) (hbmax : b₁ ≤ 1/8)
    {β : E3 × E3 → Cov} {m η : ℝ} (hm : 0 ≤ m) (hη : 0 < η)
    (hβ : ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖β p‖ ≤ m) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    let w := fun p => ψ p • ν p
    let Z := gapLogGradient (fluxTurnDomain S Y s b₁) w
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    let V₁ := fun x => (E |f x| * D₁ x / E (s x))^2
    let V₂ := fun x => (E |f x| * E ‖Z x‖)^2
    let c₀ := E (2*π)
    let C₁ := 2 * (c₀^2 + 1) * (2 + (E 8)^2 * c₀^2)
    let C₂ := 2 * (c₀^2 + 1) * (1 + (E 8)^2 * c₀^2)
    let W := ∫⁻ x in S, fluxEnergy S f x ∂surfaceMeasure E3
    let W₁ := ∫⁻ x in S, fluxStarEnergy S s f u x ∂surfaceMeasure E3
    let H₀ := (2*(E 32)^2)*(C₁ * W) + (2*(E 576)^2+1)*(C₂ * W₁)
    ∀ {R R₁ L₀ : ℝ≥0∞}, AEMeasurable V₁ μ → (∫⁻ x, V₁ x ∂μ) ≤ R →
      (∫⁻ x in Y, V₂ x ∂surfaceMeasure E3) ≤ R₁ →
      (∫⁻ x in Yᶜ, E (f x ^ 2 / s x ^ 2) ∂μ) ≤ L₀ →
      (∫⁻ x, E |fluxTurnEndpoint F ν β s f x| ∂μ) ≤
        E η * (R + R₁ + L₀) + E ((24*m)^2 / (4*η)) * (H₀ + C₁ * W) := by
  intro F s w Z μ V₁ V₂ c₀ C₁ C₂ W W₁ H₀ R R₁ L₀ hm₁ h₁ h₂ hbad
  have hgood := flux_good_integral hs hsel hK hν hd' ha hb hY hδ hb₁ hu hsmall hψ hmeas hsub
    hp ho hd hl hc hf hbound hbδ hbc hbmax hm hη hβ hm₁ h₁ h₂
  have hrest := flux_bad_integral hs hsel hK hν hd' ha hb hp ho hd hl hc hf hbound hm hη hβ Y hbad
  have he : μ.restrict Y = (surfaceMeasure E3).restrict Y := by
    unfold μ
    rw [Measure.restrict_restrict hmeas,inter_eq_self_of_subset_left hsub]
  rw [← lintegral_add_compl _ hmeas,he]
  refine (add_le_add hgood hrest).trans_eq ?_
  rw [mul_add _ (R+R₁) L₀,mul_add _ H₀,add_add_add_comm]

end RemovableSingularityLean.IntrinsicFlux
