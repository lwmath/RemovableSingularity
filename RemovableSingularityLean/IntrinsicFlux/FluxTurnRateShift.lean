/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnRateIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnRateSize
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnRateMoment
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnWeighted
import RemovableSingularityLean.IntrinsicFlux.FluxTurnMoment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The continuous part of the one-turn defect

§5. Translate the sum of the radial and curvature
errors. The moment constant is retained explicitly before any
choice of scale.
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

theorem flux_turn_rate_shift {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {ν : E3 → E3}
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    {f : E3 → ℝ} (hl : LocallyLipschitzOn S f)
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    let I := fluxShiftIntegral F s (fluxTurnRate S s)
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    let c₀ := E (2*π)
    let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
    let C₀ := 2 * (c₀^2 + 1) * (2 * (D₀ + 1) + (E 14)^2 * c₀^2)
    let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
    AEMeasurable I μ ∧ (∫⁻ x, (E |f x| * (I x / E (s x)))^2 ∂μ) ≤ C₀ * W := by
  intro s F I μ c₀ D₀ C₀ W
  have hb' (x) (hx : x ∈ S) (hne : f x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hf x hx hne)
  have hcopy := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hcopy
  obtain ⟨_,_,hlip,hcomp,_⟩ := htest hl hb'
  obtain ⟨he,hI⟩ := flux_turn_rate_integral hs hproper ho hd hd' hk hK hsel hG hsmall hGauss ha hb.1
  have hm := flux_turn_rate_measurable hs hproper ho hd hd' hk hK hsel hG hsmall hGauss
  have hsize := flux_turn_rate_size hs hproper ho hd hd' hk hK hsel hG hsmall hGauss
  have h := flux_turn_weighted hs hproper ho hsel ha hb hd hlip hcomp hf hbound hm
    (C := E 14) ENNReal.ofReal_ne_top (fun x _ => hsize x) F (Or.inl rfl)
  have h₁ := flux_turn_rate_moment hsel hl hb'
  have h₂ := (flux_turn_moment S V (fluxOmega S P d k) f (fun _ hx => hx.1)).2
  refine ⟨hI,le_trans ?_ (h.trans ((mul_le_mul_right (add_le_add h₁
    (mul_le_mul_right (mul_le_mul_right h₂ _) _)) _).trans_eq ?_))⟩
  · unfold I F s
    rw [he]
    refine lintegral_mono fun x => ?_
    dsimp only
    rw [mul_pow]
    exact mul_le_mul_right (le_add_of_nonneg_right zero_le) _
  unfold C₀ D₀ c₀ W
  ring

end RemovableSingularityLean.IntrinsicFlux
