/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftTransport
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Signed change of variables for a partial level translation

§5. The signed densities vanish off the available
domain and range. The same change of variables for their absolute
values transfers integrability before taking positive and negative parts.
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


theorem flux_shift_signed (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (hP : P.Finite) {B : Set ℝ} (hb : FluxShiftLevels L g B)
    {t : ℝ → ℝ} (ht : ∀ r, 0 ≤ r → 0 ≤ t r)
    {f w : E3 → ℝ}
    (hbf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (hbw : ∀ x ∈ S, w x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (hf : IntegrableOn f (fluxOmega S P d k) (surfaceMeasure E3))
    (hw : AEMeasurable w ((surfaceMeasure E3).restrict (fluxOmega S P d k))) :
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    let s := fluxRadius S P d k
    let F := fun x => FluxShiftRel L g B (t (s x)) x
    (∀ x ∈ fluxOmega S P d k, f x ≠ 0 → ∃ y, F x y) →
    (∀ x y, F x y → f x = w y) →
    (∀ y ∈ fluxOmega S P d k, w y ≠ 0 → ∃ x, F x y) →
    Integrable w μ ∧ (∫ x, f x ∂μ) = ∫ y, w y ∂μ := by
  intro μ s F hc he hc'
  have h (u : ℝ → ℝ≥0∞) (hu : Measurable u) (hz : u 0 = 0) :
      (∫⁻ x, u (f x) ∂μ) = ∫⁻ y, u (w y) ∂μ := by
    have hn (a) (ha : u a ≠ 0) : a ≠ 0 := fun h => ha ((congrArg u h).trans hz)
    exact flux_shift_area ha hP hb ht (f := u ∘ f) (w := u ∘ w)
      (fun x hx h => hbf x hx (hn _ h)) (fun y hy h => hbw y hy (hn _ h))
      (hu.comp_aemeasurable hf.aemeasurable) (hu.comp_aemeasurable hw)
      (fun x hx h => hc x hx (hn _ h)) (fun x y h => congrArg u (he x y h))
      (fun y hy h => hc' y hy (hn _ h))
  have hi : Integrable w μ := by
    refine ⟨hw.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [← h (fun x => ‖x‖ₑ) measurable_id.eNorm (by simp)]
    exact hf.hasFiniteIntegral
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    h E measurable_id.ennreal_ofReal ENNReal.ofReal_zero,
    h (fun x => E (-x)) measurable_id.neg.ennreal_ofReal (by simp)]

end RemovableSingularityLean.IntrinsicFlux
