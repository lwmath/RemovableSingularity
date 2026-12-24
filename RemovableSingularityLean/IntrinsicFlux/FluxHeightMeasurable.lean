/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnHeightIntegral
import RemovableSingularityLean.IntrinsicFlux.FluxSheetEstimate

/-!
# Measurability of the height and discarded mass terms

§5. The graph height is continuous on the good starts.
The full turn exists there, so the weighted pullback gives the
terminal curvature term on the same restricted measure.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open MeasureTheory Metric Filter Topology
open scoped ENNReal Real

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}

variable {K Y : Set E3} {H δ c₁ b₁ u : ℝ} {D₁ : E3 → ℝ≥0∞} {B : Set ℝ} {ψ : E3 → ℝ}

theorem flux_discard_measurable (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ} (hl : ∃ L, LipschitzOnWith L f S) :
    AEMeasurable (fun x => E (f x ^ 2 / fluxRadius S P d k x ^ 2))
      ((surfaceMeasure E3).restrict (fluxOmega S P d k)) := by
  have hsub : fluxOmega S P d k ⊆ S := fun _ hx => hx.1
  have hf : AEMeasurable f ((surfaceMeasure E3).restrict (fluxOmega S P d k)) :=
    (hl.choose_spec.continuousOn.mono hsub).aemeasurable (measurableSet_fluxOmega hs hsel.1)
  have hr := flux_shift_radius_measurable hs hsel.1 d k
  exact ((hf.pow_const 2).div (hr.pow_const 2)).ennreal_ofReal

theorem flux_height_measurable (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (_hd' : d ≤ 1/8) (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (hb : FluxShiftAvailable V d L g B)
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) (FluxShiftRel L g B) D₁ δ c₁)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb₁ : 0 < b₁)
    (hu : u ∈ Ioc (0:ℝ) (1/4)) (_hsmall : 24*δ ≤ u)
    (hψ : FluxSheetHeight S Y ν (fluxRadius S P d k) (FluxShiftRel L g B) b₁ ψ)
    (hmeas : MeasurableSet Y) (hsub : Y ⊆ fluxOmega S P d k)
    {U : Set E3} (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) {f : E3 → ℝ} (hl : ∃ M, LipschitzOnWith M f S)
    (hc : HasCompactSupport (S.domRestrict f))
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (_hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r)
    (hbδ : 3*b₁ ≤ δ) (hbc : 3*b₁ ≤ c₁) (hbmax : b₁ ≤ 1/8) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    let y := fun x => fluxShiftPoint F (2*π*s x,x)
    let w := fun x => ψ x • ν x
    let M := fluxCurvatureStar S s u
    AEMeasurable (fun x => (E |f x|)^2 * ((E ‖w x‖ / (E (s x))^2)^2 + (E (M (y x)))^2))
      ((surfaceMeasure E3).restrict Y) := by
  intro F s y w M
  let μ := (surfaceMeasure E3).restrict Y
  let z := fun x => (E |f x|)^2 * (fluxShiftPull F s (fun r => 2*π*r) (fun p => E (M p)) x)^2
  have hμ : μ ≤ (surfaceMeasure E3).restrict (fluxOmega S P d k) :=
    Measure.restrict_mono hsub le_rfl
  have hz : AEMeasurable z μ :=
    (flux_star_shift_measurable hs hp ho hsel ha hb hd hl hc hf hu).mono_measure hμ
  have hsY : Y ⊆ S := fun _ hx => (hsub hx).1
  have hfm : AEMeasurable (fun x => E |f x|) μ :=
    ((hl.choose_spec.continuousOn.abs.mono hsY).aemeasurable hmeas).ennreal_ofReal
  have hw : ContinuousOn (fun x => ‖w x‖) Y := by
    intro x hx
    have h := flux_sheet_estimate hs hsel hK hν hY hδ ⟨hb₁,hbmax⟩ hbδ hbc hψ
      (flux_turn_domain_mem hY hb₁ hx)
    exact h.2.1.continuousWithinAt.mono hsY
  have hw' : AEMeasurable (fun x => E ‖w x‖) μ :=
    (hw.aemeasurable hmeas).ennreal_ofReal
  have hr := (flux_shift_radius_measurable hs hsel.1 d k).mono_measure hμ
  have h₁ := (hfm.pow_const 2).mul ((hw'.div (hr.ennreal_ofReal.pow_const 2)).pow_const 2)
  refine (h₁.add hz).congr ?_
  filter_upwards [ae_restrict_mem hmeas] with x hx
  obtain ⟨_,_,_,_,hxy,_⟩ := hY.1 x hx
  have he : fluxShiftPull F s (fun r => 2*π*r) (fun p => E (M p)) x = E (M (y x)) :=
    indicator_of_mem (show (2*π*s x,x) ∈ fluxShiftDomain F from ⟨_,hxy⟩) _
  rw [mul_add,← he]
  rfl

end RemovableSingularityLean.IntrinsicFlux
