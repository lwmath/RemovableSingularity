/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cancellation of the patch radius

§5. The reference-value error costs the area of the
patch, and the oscillation costs the square of the radius. Each
factor cancels its own inverse square before summing.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal NNReal RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "D" => intrinsicEDist

local notation "ω" => surfaceMeasure Plane (ball 0 1)

theorem flux_weight_integral {Y J : Set E3} {W Z v : E3 → ℝ≥0∞} {B r : ℝ}
    (hr : 0 < r) (hb : 0 < B) (hJ : J ⊆ Y)
    (hm : AEMeasurable W ((μ).restrict Y)) (hv' : AEMeasurable v ((μ).restrict Y))
    (ha : μ Y ≤ E (4 * (16 * r)^2) * ω)
    (hv : (∫⁻ y in Y, v y ∂μ) ≤ E (256 * (16 * r)^2) * ∫⁻ y in Y, W y ∂μ)
    (h : let g := fun y => W y + E (r⁻¹ ^ 2) * v y
         ∀ y ∈ J, Z y ≤ 16 * g y + E (1 / (B * r^2)) * ∫⁻ z in Y, g z ∂μ) :
    (∫⁻ y in J, Z y ∂μ) ≤ (16 + E (4 * 16^2 / B) * ω) *
      (1 + E (256 * 16^2)) * ∫⁻ y in Y, W y ∂μ := by
  let g := fun y => W y + E (r⁻¹ ^ 2) * v y
  let I := ∫⁻ y in Y, g y ∂μ
  have hi : I ≤ (1 + E (256 * 16^2)) * ∫⁻ y in Y, W y ∂μ := by
    unfold I g
    rw [lintegral_add_left' hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      add_mul,one_mul]
    refine add_le_add le_rfl ((mul_le_mul_right hv _).trans_eq ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  have hscale : E (1 / (B * r^2)) * I * μ Y ≤ E (4 * 16^2 / B) * ω * I := by
    refine (mul_le_mul_right ha _).trans_eq ?_
    have he : E (1 / (B * r^2)) * E (4 * (16 * r)^2) = E (4 * 16^2 / B) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    rw [← he]
    ring
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hi _)
  let Z' := fun y => 16 * g y + E (1 / (B * r^2)) * I
  have ht : (∫⁻ y in J, Z y ∂μ) ≤ ∫⁻ y in Y, Z' y ∂μ := by
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono hJ le_rfl) (le_refl Z'))
    have hz : AEMeasurable Z' ((μ).restrict Y) :=
      (aemeasurable_const.mul (hm.add (aemeasurable_const.mul hv'))).add aemeasurable_const
    exact setLIntegral_mono_ae (hz.mono_measure (Measure.restrict_mono hJ le_rfl))
      (ae_of_all _ fun y hy => h y hy)
  refine ht.trans ?_
  unfold Z'
  rw [lintegral_add_right _ measurable_const,lintegral_const_mul' _ _ (by norm_num),
    lintegral_const,Measure.restrict_apply_univ,add_mul]
  exact add_le_add le_rfl hscale

end RemovableSingularityLean.IntrinsicFlux
