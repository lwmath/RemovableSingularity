/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVArea
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Pulling an almost everywhere measurable weight back to a fan

§5. Apply the area formula to a measurable null set
containing the exceptional points of a representative. Positivity
of the angular density makes its preimage null in parameter measure.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem flux_level_null {I : Set Q} {X : Q → E3} {Ω : Set E3} {j : Q → ℝ}
    (hi : MeasurableSet I) (hc : ContinuousOn X I) (hm : MapsTo X I Ω)
    (hj : Measurable j) (hp : ∀ q ∈ I, 0 < j q)
    (ha : ∀ u : E3 → ℝ≥0∞, (∫⁻ y in X '' I, u y ∂μ) =
      E svAreaFactor * ∫⁻ q in I, u (X q) * E (j q))
    {w : E3 → ℝ≥0∞} (hw : AEMeasurable w ((μ).restrict Ω)) :
    AEMeasurable (w ∘ X) (volume.restrict I) := by
  obtain ⟨g,hg,he⟩ := hw.mono_measure (Measure.restrict_mono hm.image_subset le_rfl)
  obtain ⟨N,hN,hmN,hzN⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let u := N.indicator (fun _ => (1 : ℝ≥0∞))
  have hu : Measurable u := measurable_const.indicator hmN
  have hz : (∫⁻ y in X '' I, u y ∂μ) = 0 := by
    unfold u
    rw [lintegral_indicator hmN,setLIntegral_one,hzN]
  rw [ha u] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_left (ENNReal.ofReal_pos.mpr svAreaFactor_pos).ne'
  have huX : AEMeasurable (fun q => u (X q) * E (j q)) (volume.restrict I) :=
    (hu.comp_aemeasurable (hc.aemeasurable hi)).mul hj.ennreal_ofReal.aemeasurable
  refine (hg.comp_aemeasurable (hc.aemeasurable hi)).congr ?_
  filter_upwards [ae_restrict_mem hi,(lintegral_eq_zero_iff' huX).mp hzero] with q hq h
  change g (X q) = w (X q)
  by_contra hne
  have hn : X q ∈ N := hN (Ne.symm hne)
  change u (X q) * E (j q) = 0 at h
  rw [show u (X q) = 1 from indicator_of_mem hn _,one_mul] at h
  exact (ENNReal.ofReal_pos.mpr (hp q hq)).ne' h

end RemovableSingularityLean.IntrinsicFlux
