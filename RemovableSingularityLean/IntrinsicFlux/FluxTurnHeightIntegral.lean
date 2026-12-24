/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnHeight
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnLogNormal
public import RemovableSingularityLean.IntrinsicFlux.FluxStarShift
import RemovableSingularityLean.IntrinsicFlux.FluxStarShiftMeasurable
import RemovableSingularityLean.IntrinsicFlux.FluxCurvatureShift
import Mathlib.Tactic.Finiteness

/-!
# Integrated height and terminal curvature

§5. Apply the two shift estimates on the full
exterior and the projection estimate on the good starts. The
moving supremum energy remains explicit until the local curvature
comparison is supplied.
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

theorem flux_turn_height_integral (hs : embedded_surface S)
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
    (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    let y := fun x => fluxShiftPoint F (2*π*s x,x)
    let w := fun x => ψ x • ν x
    let M := fluxCurvatureStar S s u
    let c₀ := E (2*π)
    let C₁ := 2 * (c₀^2 + 1) * (2 + (E 8)^2 * c₀^2)
    let C₂ := 2 * (c₀^2 + 1) * (1 + (E 8)^2 * c₀^2)
    (∫⁻ x in Y, (E |f x|)^2 * ((E ‖w x‖ / (E (s x))^2)^2 + (E (M (y x)))^2)
      ∂surfaceMeasure E3) ≤
      (2*(E 32)^2)*(C₁ * ∫⁻ x in S, fluxEnergy S f x ∂surfaceMeasure E3) +
      (2*(E 576)^2+1)*(C₂ * ∫⁻ x in S, fluxStarEnergy S s f u x ∂surfaceMeasure E3) := by
  intro F s y w M c₀ C₁ C₂
  let Ω := fluxOmega S P d k
  let J := fluxShiftIntegral F s (fun z => E (1 + gapBaseCurvature S z))
  let v := fun x => (E |f x|)^2 * (J x / E (s x))^2
  let z := fun x => (E |f x|)^2 * (fluxShiftPull F s (fun r => 2*π*r) (fun p => E (M p)) x)^2
  have hm : AEMeasurable z ((surfaceMeasure E3).restrict Ω) :=
    flux_star_shift_measurable hs hp ho hsel ha hb hd hl hc hf hu
  have hv : (∫⁻ x in Ω, v x ∂surfaceMeasure E3) ≤
      C₁ * ∫⁻ x in S, fluxEnergy S f x ∂surfaceMeasure E3 := by
    refine le_trans ?_ (((flux_curvature_shift hs hp ho hsel ha hb hd hl hc hf hbound).2.2 F
      (Or.inl rfl)).2)
    exact lintegral_mono fun _ => mul_le_mul_right le_self_add _
  calc
    _ ≤ ∫⁻ x in Y, (2*(E 32)^2)*v x + (2*(E 576)^2+1)*z x ∂surfaceMeasure E3 :=
      setLIntegral_mono' hmeas fun x hx =>
        (flux_turn_height hs hsel hK hν hd' ha hb.1 hY hδ hb₁ hu hsmall hψ hx).2 _
    _ ≤ ∫⁻ x in Ω, (2*(E 32)^2)*v x + (2*(E 576)^2+1)*z x ∂surfaceMeasure E3 :=
      lintegral_mono_set hsub
    _ ≤ _ := by
      rw [lintegral_add_right' _ (hm.const_mul _),lintegral_const_mul' _ _ (by finiteness),
        lintegral_const_mul'' _ hm]
      exact add_le_add (mul_le_mul_right hv _) (mul_le_mul_right
        (flux_star_shift hs hp ho hsel ha hb hd hl hc hf hbound hu) _)

end RemovableSingularityLean.IntrinsicFlux
