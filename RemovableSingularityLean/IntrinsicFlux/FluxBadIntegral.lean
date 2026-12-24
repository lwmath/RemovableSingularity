/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxBadEndpoint
import RemovableSingularityLean.IntrinsicFlux.FluxHeightMeasurable
import RemovableSingularityLean.IntrinsicFlux.FluxCurvatureShift
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity

/-!
# Integral of the endpoint cost over discarded starts

§5. The coefficient on the discarded weight
is arbitrary. The shifted curvature term costs only the ordinary
energy, using the same regular levels as on the good set.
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

theorem flux_bad_integral (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hd' : d ≤ 1/8) (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (hb : FluxShiftAvailable V d L g B)
    {U : Set E3} (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) {f : E3 → ℝ} (hl : ∃ M, LipschitzOnWith M f S)
    (hc : HasCompactSupport (S.domRestrict f))
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r)
    {β : E3 × E3 → Cov} {m η : ℝ} (hm : 0 ≤ m) (hη : 0 < η)
    (hβ : ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖β p‖ ≤ m) (Y : Set E3) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    let c₀ := E (2*π)
    let C₁ := 2 * (c₀^2 + 1) * (2 + (E 8)^2 * c₀^2)
    let W := ∫⁻ x in S, fluxEnergy S f x ∂surfaceMeasure E3
    ∀ {L₀ : ℝ≥0∞}, (∫⁻ x in Yᶜ, E (f x ^ 2 / s x ^ 2) ∂μ) ≤ L₀ →
      (∫⁻ x in Yᶜ, E |fluxTurnEndpoint F ν β s f x| ∂μ) ≤
        E η * L₀ + E ((24*m)^2 / (4*η)) * (C₁ * W) := by
  intro F s μ c₀ C₁ W L₀ hbad
  let v := fun x => E (f x ^ 2 / s x ^ 2)
  let J := fluxShiftIntegral F s (fun z => E (1 + gapBaseCurvature S z))
  let w := fun x => (E |f x|)^2 * (J x / E (s x))^2
  have hv : AEMeasurable v (μ.restrict Yᶜ) := (flux_discard_measurable hs hsel hl).restrict
  have hw : (∫⁻ x, w x ∂μ) ≤ C₁ * W := by
    refine le_trans ?_ (((flux_curvature_shift hs hp ho hsel ha hb hd hl hc hf hbound).2.2 F
      (Or.inl rfl)).2)
    exact lintegral_mono fun _ => mul_le_mul_right le_self_add _
  have hx : ∀ᵐ x ∂μ.restrict Yᶜ, x ∈ S := ae_restrict_of_ae
    ((ae_restrict_mem (measurableSet_fluxOmega hs hsel.1)).mono fun _ h => h.1)
  have hf' : ∀ x ∈ S, f x ≠ 0 → x ∈ V :=
    fun x hx hn => hf x hx hn (mem_closedBall_self (by positivity))
  calc
    _ ≤ ∫⁻ x in Yᶜ, E η * v x + E ((24*m)^2 / (4*η))*w x ∂μ :=
      lintegral_mono_ae (hx.mono fun _ h =>
        flux_bad_endpoint hs hsel hK hν hd' ha hb.1 hm hη hβ hf' h)
    _ ≤ _ := by
      rw [lintegral_add_left' (hv.const_mul _),lintegral_const_mul'' _ hv,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add (mul_le_mul_right hbad _) (mul_le_mul_right
        ((lintegral_mono_set (subset_univ _)).trans (by rw [setLIntegral_univ]; exact hw)) _)

end RemovableSingularityLean.IntrinsicFlux
