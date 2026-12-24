/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxGoodEndpoint
public import RemovableSingularityLean.IntrinsicFlux.FluxHeightMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Integral of the endpoint cost over good starts

§5. Apply Young's inequality before integrating,
keeping an adjustable coefficient on both terms that can
depend on the interface flux.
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

theorem flux_good_integral (hs : embedded_surface S)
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
    ∀ {R R₁ : ℝ≥0∞}, AEMeasurable V₁ μ → (∫⁻ x, V₁ x ∂μ) ≤ R →
      (∫⁻ x in Y, V₂ x ∂surfaceMeasure E3) ≤ R₁ →
      (∫⁻ x in Y, E |fluxTurnEndpoint F ν β s f x| ∂surfaceMeasure E3) ≤
        E η * (R + R₁) + E ((24*m)^2 / (4*η)) * H₀ := by
  intro F s w Z μ V₁ V₂ c₀ C₁ C₂ W W₁ H₀ R R₁ hm₁ h₁ h₂
  let y := fun x => fluxShiftPoint F (2*π*s x,x)
  let M := fluxCurvatureStar S s u
  let v := fun x => (E |f x|)^2 * ((E ‖w x‖ / (E (s x))^2)^2 + (E (M (y x)))^2)
  have hv : AEMeasurable v ((surfaceMeasure E3).restrict Y) :=
    flux_height_measurable hs hsel hK hν hd' ha hb hY hδ hb₁ hu hsmall hψ hmeas hsub
      hp ho hd hl hc hf hbound hbδ hbc hbmax
  have hm' := hm₁.mono_measure (Measure.restrict_mono hsub le_rfl)
  calc
    _ ≤ ∫⁻ x in Y, E η * (V₁ x + V₂ x) + E ((24*m)^2 / (4*η))*v x ∂surfaceMeasure E3 :=
      setLIntegral_mono' hmeas fun x hx => flux_good_endpoint hs hsel hK hν hY hδ
        ⟨hb₁,hbmax⟩ hbδ hbc hu hsmall hψ hm hη hβ f hx
    _ ≤ _ := by
      rw [lintegral_add_right' _ (hv.const_mul _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left' hm',lintegral_const_mul'' _ hv]
      exact add_le_add (mul_le_mul_right (add_le_add ((lintegral_mono_set hsub).trans h₁) h₂) _)
        (mul_le_mul_right (flux_turn_height_integral hs hsel hK hν hd' ha hb hY hδ hb₁ hu hsmall
          hψ hmeas hsub hp ho hd hl hc hf hbound) _)

end RemovableSingularityLean.IntrinsicFlux
