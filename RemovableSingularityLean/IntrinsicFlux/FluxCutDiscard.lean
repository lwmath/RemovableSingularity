/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum

/-!
# Discarded mass on the whole surface

§5. The discarded exterior and the union of closed cores cover
all discarded starts. The core energy bound applies to any test.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

theorem flux_cut_discard {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hsel : FluxTurnSelection S V K H d k P A T)
    {Y : Set E3} (hY : MeasurableSet Y) {f : E3 → ℝ} {L : ℝ≥0∞}
    (hbad : (∫⁻ x in Yᶜ, E (f x ^ 2 / fluxRadius S P d k x ^ 2)
      ∂(surfaceMeasure E3).restrict (fluxOmega S P d k)) ≤ L) :
    let s := fluxRadius S P d k
    let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
    (∫⁻ x in Yᶜ, E (f x ^ 2 / s x ^ 2) ∂(surfaceMeasure E3).restrict S) ≤
      L + E (2 * (40/(k*d))^2) * W := by
  intro s W
  let Ω := fluxOmega S P d k
  have hcov : Yᶜ ∩ S ⊆ (Yᶜ ∩ Ω) ∪ (S \ Ω) := by
    intro x hx
    by_cases h : x ∈ Ω
    · exact Or.inl ⟨hx.1,h⟩
    exact Or.inr ⟨hx.2,h⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hcore,_⟩ := hsel
  rw [Measure.restrict_restrict hY.compl] at hbad ⊢
  exact (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans
    (add_le_add hbad ((hcore f).trans (mul_le_mul_right (lintegral_mono_set sdiff_subset) _))))

end RemovableSingularityLean.IntrinsicFlux
