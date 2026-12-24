/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

/-!
# Integration of the signed comparison for the weight

Move the negative part of the integrable majorant to the left.
Its lower integral agrees with that of the positive part and is
finite. Only these two parts need to be almost everywhere measurable.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem tube_weight_integral {M : Set E3} {J I R : E3 → ℝ}
    (hi : IntegrableOn J M μ) (hz : (∫ x in M, J x ∂μ) = 0)
    (hn : ∀ᵐ x ∂(μ).restrict M, 0 ≤ I x)
    (h : ∀ᵐ x ∂(μ).restrict M, I x - R x ≤ J x) :
    (∫⁻ x in M, E (I x) ∂μ) ≤ ∫⁻ x in M, E (R x) ∂μ := by
  have hfin {f : E3 → ℝ} (hf : IntegrableOn f M μ) : (∫⁻ x in M, E (f x) ∂μ) ≠ ⊤ := by
    refine (lt_of_le_of_lt (lintegral_mono fun x => ?_)
      ((hasFiniteIntegral_iff_norm f).mp hf.hasFiniteIntegral)).ne
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
  have he : (∫⁻ x in M, E (J x) ∂μ) = ∫⁻ x in M, E ((-J) x) ∂μ := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi] at hz
    exact (ENNReal.toReal_eq_toReal_iff' (hfin hi) (hfin hi.neg)).mp (sub_eq_zero.mp hz)
  have hp := hi.aestronglyMeasurable.aemeasurable
  apply (ENNReal.add_le_add_iff_left (hfin hi)).mp
  rw [← lintegral_add_left' hp.ennreal_ofReal (fun x => E (R x)), he,
    ← lintegral_add_left' hp.neg.ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [hn,h] with x hx hle
  simp only [Pi.neg_apply]
  rcases le_total 0 (J x) with hj | hj
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hj), zero_add]
    exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp hle)).trans ENNReal.ofReal_add_le
  rw [← ENNReal.ofReal_add (neg_nonneg.mpr hj) hx, ENNReal.ofReal_of_nonpos hj, zero_add]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hle])

end RemovableSingularityLean.OneSidedCurvature
