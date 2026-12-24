/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayMoments
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.NormNum

/-!
# The integral error from approximating the angular covectors

§5. Apply Cauchy–Schwarz on the surface and absorb the
square of the curvature factor into the energy. The nonnegative
integral formulation allows either factor to be infinite.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped ENNReal

local notation "E" => ENNReal.ofReal

theorem flux_sigma_integral {S : Set E3} {s f : E3 → ℝ} (hs : embedded_surface S)
    (hf : ContinuousOn f S)
    (hm : AEMeasurable (fun x => f x / s x) ((surfaceMeasure E3).restrict S)) :
    (∫⁻ x in S, E (|f x / s x| * (|f x| * gapBaseCurvature S x)) ∂surfaceMeasure E3) ≤
      (∫⁻ x in S, fluxEnergy S f x ∂surfaceMeasure E3) ^ (1 / (2 : ℝ)) *
        (∫⁻ x in S, E ((f x / s x)^2) ∂surfaceMeasure E3) ^ (1 / (2 : ℝ)) := by
  let μ := (surfaceMeasure E3).restrict S
  let a := fun x => E (|f x| * gapBaseCurvature S x)
  let b := fun x => E |f x / s x|
  have ha : AEMeasurable a μ :=
    ((hf.abs.mul (continuousOn_gapBaseCurvature hs)).aemeasurable
      (measurableSet_gap_surface hs)).ennreal_ofReal
  have hb : AEMeasurable b μ := (continuous_abs.measurable.comp_aemeasurable hm).ennreal_ofReal
  have ha₂ (x) : a x ^ (2 : ℝ) ≤ fluxEnergy S f x := by
    unfold a fluxEnergy
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (mul_nonneg (abs_nonneg _)
      (gapBaseCurvature_nonneg S x)), mul_pow, sq_abs, mul_comm (f x ^ 2)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)).trans
      (le_add_of_nonneg_left (sq_nonneg _)))
  have hb₂ (x) : b x ^ (2 : ℝ) = E ((f x / s x)^2) := by
    unfold b
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hb
  simp only [hb₂] at h
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    rfl
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (lintegral_mono ha₂) (by norm_num)) _

end RemovableSingularityLean.IntrinsicFlux
