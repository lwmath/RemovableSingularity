/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging the scalar error over a turn

§5. Fubini expresses the total error as the integral
of the errors at fixed times. Their common bound integrates over
an interval of measure one.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

theorem flux_average_fubini {μ : Measure E3} [SigmaFinite μ]
    {Y : ℝ → E3 → ℝ} {a b : E3 → ℝ} {C : ℝ≥0∞}
    (ha : Integrable a μ)
    (hY : Integrable (fun z : E3 × ℝ => Y z.2 z.1) (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))))
    (hb : ∀ᵐ x ∂μ, (∫ u in Ioc (0 : ℝ) 1, Y u x) = b x)
    (hC : ∀ u ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal |(∫ x, a x ∂μ) - ∫ x, Y u x ∂μ| ≤ C) :
    Integrable b μ ∧ ENNReal.ofReal |(∫ x, a x ∂μ) - ∫ x, b x ∂μ| ≤ C := by
  have hm : (fun x => ∫ u in Ioc (0 : ℝ) 1, Y u x) =ᵐ[μ] b := hb
  refine ⟨hY.integral_prod_left.congr hm,?_⟩
  have he : (∫ x, b x ∂μ) = ∫ u in Ioc (0 : ℝ) 1, ∫ x, Y u x ∂μ :=
    (integral_congr_ae hm.symm).trans (integral_integral_swap (f := fun x u => Y u x) hY)
  have hi : Integrable (fun _ : ℝ => ∫ x, a x ∂μ) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (ha.comp_fst (volume.restrict (Ioc (0 : ℝ) 1))).integral_prod_right
  have hd : (∫ u in Ioc (0 : ℝ) 1, (∫ x, a x ∂μ) - ∫ x, Y u x ∂μ) =
      (∫ x, a x ∂μ) - ∫ x, b x ∂μ := by
    rw [integral_sub hi hY.integral_prod_right,he,setIntegral_const,
      Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_smul]
  rw [← hd,← Real.norm_eq_abs,ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc
    _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, C := by
      refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
      simpa only [← ofReal_norm,Real.norm_eq_abs] using hC u hu
    _ = _ := by rw [setLIntegral_const,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one,mul_one]

end RemovableSingularityLean.IntrinsicFlux
