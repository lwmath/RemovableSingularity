/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnGradient
import RemovableSingularityLean.IntrinsicFlux.FluxShiftIntegralMeasurable
import RemovableSingularityLean.IntrinsicFlux.FluxOpenAE

/-!
# A measurable upper bound for the gradient error at a crossing

§5. Integrate the supported gradient majorant along
the forward turn. Pointwise domination holds at every available
target, and the normalized second moment is controlled by the
energy of the original test.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open MeasureTheory Metric
open scoped Real ENNReal

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}

theorem flux_hit_gradient {U K : Set E3} {H : ℝ} (hs : embedded_surface S)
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
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    ∃ D₀ : E3 → ℝ≥0∞, AEMeasurable D₀ μ ∧ (∀ x, fluxShiftIntegral F s W x ≤ D₀ x) ∧
      (∫⁻ x, (D₀ x / E (s x))^2 ∂μ) ≤ E (2*π)^2 * ∫⁻ x in S, fluxEnergy S f x ∂surfaceMeasure E3 := by
  intro s F W μ
  obtain ⟨w,hm,_,hw,hK,henergy⟩ := flux_shift_gradient_weight hs hl hc
  have hmap : FluxShiftMap F := (flux_shift_maps hsel ha hb.1).1
  have htarget (t x y) (h : F t x y) : y ∈ S := (flux_shift_points ha h).2.1.1
  have hs' : AEMeasurable s μ := flux_shift_radius_measurable hs hsel.1 d k
  refine ⟨fluxShiftIntegral F s w,flux_shift_integral_measurable hs' hmap hm,?_,?_⟩
  · intro x
    apply lintegral_mono
    intro t
    change (fluxShiftDomain F).indicator (W ∘ fluxShiftPoint F) (t,x) ≤
      (fluxShiftDomain F).indicator (w ∘ fluxShiftPoint F) (t,x)
    by_cases h : (t,x) ∈ fluxShiftDomain F
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact hw _ (htarget t x _ ((hmap.2.2.1 _ _ _).mpr ⟨h,rfl⟩))
    rw [indicator_of_notMem h,indicator_of_notMem h]
  have hbuf (x) (hx : x ∈ S) (h : w x ≠ 0) := flux_shift_margin_one hd hsel hf x (hK x h) hx
  have hmean := (flux_shift_second hs hp ho hsel ha hb hm hbuf F (Or.inl rfl)).2.1
  have hΩ : fluxOmega S P d k ⊆ S := fun _ h => h.1
  refine (flux_shift_integral_le (s := s) (w := w) (v := w) (fun _ => ENNReal.toReal_nonneg)
    hmap htarget (fun _ _ => le_rfl)).trans (mul_le_mul_right (hmean.trans ?_) _)
  exact (lintegral_mono_set hΩ).trans henergy

end RemovableSingularityLean.IntrinsicFlux
