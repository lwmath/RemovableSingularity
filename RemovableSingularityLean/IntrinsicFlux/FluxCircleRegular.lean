/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftOnSupport
import RemovableSingularityLean.IntrinsicFlux.FluxShiftMargin

/-!
# Regular levels at almost every starting point

The indicator of the exceptional radii is pulled back only near
the support, where the open arcs cover the relevant part of each
level up to null sets.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory OneSidedCurvature
open scoped Real ENNReal

local notation "Q" => ℝ × ℝ

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}

theorem flux_circle_regular {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (hd : 0 < d) {f : E3 → ℝ} (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    {Q₀ : ℝ → Prop} (hq : ∀ᵐ r : ℝ, Q₀ r) :
    ∀ᵐ x ∂(surfaceMeasure E3).restrict (fluxOmega S P d k),
      x ∈ closure {y ∈ S | f y ≠ 0} → Q₀ (fluxRadius S P d k x) := by
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hq)
  let C := closure {y ∈ S | f y ≠ 0}
  let s := fluxRadius S P d k
  let U := N.indicator (fun _ => (1 : ℝ≥0∞))
  let w := C.indicator (U ∘ s)
  have he (x) : w x ≠ 0 ↔ x ∈ C ∧ s x ∈ N := by
    by_cases h : x ∈ C <;> simp [w,U,Set.indicator,h]
  have hw : AEMeasurable w ((surfaceMeasure E3).restrict (fluxOmega S P d k)) := by
    have hu : Measurable U := measurable_const.indicator hm
    exact (hu.comp_aemeasurable (flux_shift_radius_measurable hs hsel.1 d k)).indicator
      isClosed_closure.measurableSet
  have hzero : ∀ᵐ x ∂(surfaceMeasure E3).restrict (fluxOmega S P d k), w x = 0 := by
    refine flux_open_ae_zero ha ?_ hw ?_
    · intro x hx hne
      refine (closedBall_subset_closedBall (le_add_of_nonneg_left ?_)).trans
        (flux_shift_margin_one hd hsel hf x ((he x).mp hne).1 hx)
      exact mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) ENNReal.toReal_nonneg
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with r hr i
    filter_upwards with u hu
    have hrad : s (g i (r,u)) = r := ((((ha.2 i.1).2 r).2.2.1 i.2).2.2 u hu).2.2.2.1
    by_contra hne
    exact hr (hrad ▸ ((he _).mp hne).2)
  filter_upwards [hzero] with x hx hC
  by_contra hnot
  exact (he x).mpr ⟨hC,hN hnot⟩ hx

end RemovableSingularityLean.IntrinsicFlux
