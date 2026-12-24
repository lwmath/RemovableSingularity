/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxBackwardError
public import RemovableSingularityLean.IntrinsicFlux.FluxBackCurvatureMeasurable
import RemovableSingularityLean.IntrinsicFlux.FluxEnergyFinite
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Ring

/-!
# Uniform integral bound for the backward error

§5. The measurable terms can be separated on
either side of the gradient term. Each numerical coefficient is
independent of the displacement, the surface and the test.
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


theorem flux_backward_integral {U K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hp : proper_in S U) (ho : IsOpen U)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    (hd : 0 < d) {f : E3 → ℝ} (hl : ∃ M, LipschitzOnWith M f S)
    (hc : HasCompactSupport (S.domRestrict f))
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r)
    (M L₀ : ℝ) :
    let G := fun t x y => FluxShiftRel L g B t y x
    let s := fluxRadius S P d k
    let c₀ := E (2*π)
    let C := 2 * (c₀^2 + 1) * (2 + (E 8)^2 * c₀^2)
    let C₁ := E M + E L₀ + 9 * E M * c₀^2 + E L₀ * C
    let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
    (∫⁻ y in fluxOmega S P d k, fluxBackwardError G S s f M L₀ y ∂surfaceMeasure E3) ≤ C₁ * W ∧
      C₁ * W < ⊤ := by
  intro G s c₀ C C₁ W
  let Ω := fluxOmega S P d k
  let μ := (surfaceMeasure E3).restrict Ω
  let D₀ := fluxShiftIntegral G s (fun x => E ‖gapBaseGradient S f x‖)
  let J := fluxShiftIntegral G s (fun x => E (1 + gapBaseCurvature S x))
  let Y := fun x => (E |f x| * (J x / E (s x)))^2
  obtain ⟨hm,hW⟩ := flux_energy_finite hs hl hc
  have hΩ : Ω ⊆ S := fun _ h => h.1
  have he : AEMeasurable (fluxEnergy S f) μ :=
    hm.mono_measure (Measure.restrict_mono hΩ le_rfl)
  have he' : (∫⁻ x, fluxEnergy S f x ∂μ) ≤ W := lintegral_mono_set hΩ
  have hy : AEMeasurable Y μ := flux_back_curvature_measurable hs hsel ha hb.1
    hl.choose_spec.continuousOn
  obtain ⟨_,_,hshift⟩ := flux_curvature_shift hs hp ho hsel ha hb hd hl hc hf hbound
  obtain ⟨hD,hJ⟩ := hshift G (Or.inr (mem_singleton _))
  have hY : (∫⁻ x, Y x ∂μ) ≤ C * W := by
    refine le_trans (lintegral_mono ?_) hJ
    intro x
    dsimp only [Y]
    rw [mul_pow]
    exact mul_le_mul_right (le_add_of_nonneg_right zero_le) _
  have h₁ : AEMeasurable (fun x => (E M + E L₀) * fluxEnergy S f x) μ :=
    aemeasurable_const.mul he
  have h₂ : AEMeasurable (fun x => E L₀ * Y x) μ := aemeasurable_const.mul hy
  have h₃ : 9 * E M ≠ ⊤ := by finiteness
  refine ⟨?_,ENNReal.mul_lt_top (by unfold C₁ C c₀; finiteness) hW⟩
  change (∫⁻ x, (E M + E L₀) * fluxEnergy S f x + (9 * E M) * (D₀ x / E (s x))^2 +
      E L₀ * Y x ∂μ) ≤ _
  rw [lintegral_add_right' _ h₂,lintegral_add_left' h₁,lintegral_const_mul'' _ he,
    lintegral_const_mul' _ _ h₃,lintegral_const_mul'' _ hy]
  refine (add_le_add (add_le_add (mul_le_mul_right he' _) (mul_le_mul_right hD _))
    (mul_le_mul_right hY _)).trans_eq ?_
  unfold C₁ C c₀ W
  ring

end RemovableSingularityLean.IntrinsicFlux
