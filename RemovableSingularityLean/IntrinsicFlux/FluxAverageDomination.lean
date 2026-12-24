/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrable averages under a common bound

§5. Apply Tonelli to the norm of the translated
function. Each time slice is bounded in integral by the same
number, and the time interval has mass one.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

theorem flux_average_domination {μ : Measure E3} [SigmaFinite μ]
    {Y : ℝ → E3 → ℝ} {a : E3 → ℝ} {w : E3 → ℝ≥0∞}
    (ha : AEMeasurable a μ)
    (hY : AEMeasurable (fun z : E3 × ℝ => Y z.2 z.1) (μ.prod (volume.restrict (Ioc (0:ℝ) 1))))
    (hm : ∀ u, AEMeasurable (Y u) μ) (hw : (∫⁻ x, w x ∂μ) < ⊤)
    (hh : ∀ᵐ x ∂μ, ENNReal.ofReal |a x| ≤ w x ∧
      ∀ u ∈ Ioc (0:ℝ) 1, ENNReal.ofReal |Y u x| ≤ w x) :
    Integrable a μ ∧ (∀ u ∈ Ioc (0:ℝ) 1, Integrable (Y u) μ) ∧
      Integrable (fun z : E3 × ℝ => Y z.2 z.1) (μ.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  have hs (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
      (∫⁻ x, ENNReal.ofReal ‖Y u x‖ ∂μ) ≤ ∫⁻ x, w x ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hh] with x hx
    simpa only [Real.norm_eq_abs] using hx.2 u hu
  refine ⟨⟨ha.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩,
    fun u hu => ⟨(hm u).aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr
      ((hs u hu).trans_lt hw)⟩,hY.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_) hw
    filter_upwards [hh] with x hx
    simpa only [Real.norm_eq_abs] using hx.1
  rw [lintegral_prod_symm _ hY.norm.ennreal_ofReal]
  refine lt_of_le_of_lt (b := ∫⁻ _ in Ioc (0:ℝ) 1, (∫⁻ x, w x ∂μ)) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hs u hu
  simpa only [setLIntegral_const,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one,mul_one] using hw

end RemovableSingularityLean.IntrinsicFlux
