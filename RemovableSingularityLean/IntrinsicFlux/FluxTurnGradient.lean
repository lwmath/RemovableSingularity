/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftMargin
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftGradient

/-!
# The gradient estimate along one turn

§5, first inequality. Both directions use the actual
tangential gradient in the arclength integral. The measurable majorant
with the same second moment is used only in the proof.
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


theorem flux_turn_gradient {U K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hp : proper_in S U) (ho : IsOpen U)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    (hd : 0 < d) {f : E3 → ℝ} (hl : ∃ M, LipschitzOnWith M f S)
    (hc : HasCompactSupport (S.domRestrict f))
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    let W := fun x => E ‖gapBaseGradient S f x‖
    ∀ R ∈ ({F,fun t x y => F t y x} : Set (ℝ → E3 → E3 → Prop)),
      (∫⁻ x in fluxOmega S P d k, (fluxShiftIntegral R s W x / E (s x))^2 ∂surfaceMeasure E3) ≤
        E (2*π)^2 * ∫⁻ x in S, (W x)^2 ∂surfaceMeasure E3 := by
  intro s F W R hR
  obtain ⟨w,hm,he,hw,hc',_⟩ := flux_shift_gradient_weight hs hl hc
  have hb' (x) (hx : x ∈ S) (h : w x ≠ 0) :=
    flux_shift_margin_one hd hsel hf x (hc' x h) hx
  have hmean := (flux_shift_second hs hp ho hsel ha hb hm hb' R hR).2.1
  obtain ⟨hf',hg'⟩ := flux_shift_maps hsel ha hb.1
  have hmap : FluxShiftMap R ∧ ∀ t x y, R t x y → y ∈ S := by
    rcases hR with rfl | h
    · exact ⟨hf',fun _ _ _ h => (flux_shift_points ha h).2.1.1⟩
    rw [mem_singleton_iff.mp h]
    exact ⟨hg',fun _ _ _ h => (flux_shift_points ha h).1.1⟩
  have hΩ : fluxOmega S P d k ⊆ S := fun _ h => h.1
  refine (flux_shift_integral_le (s := s) (fun _ => ENNReal.toReal_nonneg)
    hmap.1 hmap.2 hw).trans (mul_le_mul_right (hmean.trans ?_) _)
  refine (lintegral_mono_set hΩ).trans (le_of_eq (lintegral_congr_ae ?_))
  exact he.mono fun x h => congrArg (fun z : ℝ≥0∞ => z^2) h

end RemovableSingularityLean.IntrinsicFlux
