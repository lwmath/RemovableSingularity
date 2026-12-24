/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusError
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-!
# Real integrals in the radius estimate

§5. Both densities are integrable before the
comparison is expressed with real integrals.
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

local notation "μ" => surfaceMeasure E3

/-- Ordinary energy density appearing in the turning and radius bounds. -/
@[expose] noncomputable def fluxOrdinaryEnergy (S : Set E3) (f : E3 → ℝ) (x : E3) : ℝ :=
  ‖gapBaseGradient S f x‖ ^ 2 + (1 + gapBaseCurvature S x ^ 2) * f x ^ 2

theorem flux_radius_real {S : Set E3} {f : E3 → ℝ} {w : E3 → ℝ} {B : ℝ≥0∞}
    (hB : B < ⊤) (hm : AEMeasurable (fluxEnergy S f) ((surfaceMeasure E3).restrict S))
    (hf : (∫⁻ y in S, fluxEnergy S f y ∂μ) < ⊤)
    (hw : AEMeasurable w ((surfaceMeasure E3).restrict S)) (hn : ∀ x, 0 ≤ w x)
    (he : (∫⁻ x in S, E (w x) ∂μ) ≤ B * (∫⁻ y in S, fluxEnergy S f y ∂μ)) :
    IntegrableOn w S μ ∧ IntegrableOn (fluxOrdinaryEnergy S f) S μ ∧
      (∫ x in S, w x ∂μ) ≤ B.toReal * (∫ x in S, fluxOrdinaryEnergy S f x ∂μ) := by
  let m := (surfaceMeasure E3).restrict S
  have hw' : 0 ≤ᵐ[m] w := ae_of_all _ hn
  have hy (x) : 0 ≤ fluxOrdinaryEnergy S f x := by unfold fluxOrdinaryEnergy; positivity
  have hy' : 0 ≤ᵐ[m] fluxOrdinaryEnergy S f := ae_of_all _ hy
  have hme : AEMeasurable (fluxOrdinaryEnergy S f) m := by
    refine hm.ennreal_toReal.congr (ae_of_all _ fun x => ?_)
    exact ENNReal.toReal_ofReal (hy x)
  have hfin := ENNReal.mul_lt_top hB hf
  refine ⟨⟨hw.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hw').mpr
    (he.trans_lt hfin)⟩,⟨hme.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hy').mpr hf⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hw' hw.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hy' hme.aestronglyMeasurable,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfin.ne he
end RemovableSingularityLean.IntrinsicFlux
