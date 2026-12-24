/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandNormalize
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Positivity of the count normalizer

The upper bound on the potential gives an integrable majorant for the raw
weight. Its support contains the entire region of positive radial measure.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real MeasureTheory

theorem band_positive {R : Set E3} {W Φ : E3 → ℝ} {c L : ℝ}
    (hm : MeasurableSet R) (hvol : radialMeasure R ≠ 0) (hc : 0 ≤ c)
    (hw : ∀ x ∈ R, 0 < W x) (hi : IntegrableOn W R radialMeasure)
    (hphi : ContinuousOn Φ R) (hb : ∀ x ∈ R, Φ x ≤ L) :
    0 < countNormalizer R W Φ c ∧ IntegrableOn (countWeight R W Φ c) R radialMeasure ∧
      (∫ x in R, countWeight R W Φ c x ∂radialMeasure) = 1 := by
  have hp (x) (hx : x ∈ R) : 0 < countRaw W Φ c x := mul_pos (hw x hx) (exp_pos _)
  have hr : IntegrableOn (countRaw W Φ c) R radialMeasure := by
    refine (hi.mul_const (exp (c * L))).mono'
      (hi.aestronglyMeasurable.mul (continuous_exp.comp_aestronglyMeasurable
        ((hphi.aestronglyMeasurable hm).const_mul c))) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_of_nonneg (hp x hx).le]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hb x hx) hc)) (hw x hx).le
  have hpos : 0 < ∫ x in R, countRaw W Φ c x ∂radialMeasure := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hr).mpr ?_
    · filter_upwards [ae_restrict_mem hm] with x hx
      exact (hp x hx).le
    · exact (pos_of_ne_zero hvol).trans_le (measure_mono fun x hx => ⟨(hp x hx).ne', hx⟩)
  refine ⟨inv_pos.mpr hpos, hr.const_mul (countNormalizer R W Φ c), ?_⟩
  unfold countWeight
  rw [integral_const_mul, countNormalizer, inv_mul_cancel₀ hpos.ne']

end RemovableSingularityLean.Weights
