/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Real integrals for the two radius weights

§5. The finite family of centers gives a measurable
envelope on the entire surface. Its real value is nonnegative, so
the two finite nonnegative integrals give ordinary integrable weights.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem flux_real_weights {S V K P : Set E3} {H d k : ℝ}
    {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ} (htest : LocallyLipschitzOn S f)
    (hm : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let s := fluxRadius S P d k
    IntegrableOn (fun x => f x ^ 2 / s x) S μ ∧
    IntegrableOn (fun x => (f x / s x) ^ 2) S μ ∧
    (∫⁻ y in S, E (f y ^ 2 / s y) ∂μ).toReal = (∫ y in S, f y ^ 2 / s y ∂μ) ∧
    (∫⁻ y in S, E ((f y / s y) ^ 2) ∂μ).toReal = (∫ y in S, (f y / s y) ^ 2 ∂μ) := by
  intro s
  obtain ⟨hP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ht⟩ := hsel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₂, h₁, _⟩ := ht htest hm
  let ν := (μ).restrict S
  have hS := measurableSet_gap_surface hs
  have hf : AEMeasurable f ν := htest.continuousOn.aemeasurable hS
  have hr : AEMeasurable s ν := by
    have hc (p) : AEMeasurable (fluxCost S d k p) ν :=
      aemeasurable_const.add ((mass_distance_continuous hs p).aemeasurable hS)
    exact (AEMeasurable.biInf P hP.countable (fun p _ => hc p)).ennreal_toReal
  have ha := ((hf.pow_const 2).div hr).aestronglyMeasurable
  have hb := ((hf.div hr).pow_const 2).aestronglyMeasurable
  have h₁' : 0 ≤ᵐ[ν] (fun y => f y ^ 2 / s y) :=
    ae_of_all _ fun y => div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have h₂' : 0 ≤ᵐ[ν] (fun y => (f y / s y) ^ 2) := ae_of_all _ fun y => sq_nonneg _
  exact ⟨⟨ha, (hasFiniteIntegral_iff_ofReal h₁').mpr h₁⟩,
    ⟨hb, (hasFiniteIntegral_iff_ofReal h₂').mpr h₂⟩,
    (integral_eq_lintegral_of_nonneg_ae h₁' ha).symm,
    (integral_eq_lintegral_of_nonneg_ae h₂' hb).symm⟩

end RemovableSingularityLean.IntrinsicFlux
